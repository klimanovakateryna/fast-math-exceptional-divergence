#include <cstdio>
#include <cmath>
#include <random>
// #include <algorithm>
#include <cuda_profiler_api.h> 
#include "ulp_err.h"

const int N = 1 << 16;

__device__ float ex0(float u, float v, float T) {
	float t1 = 331.4f + (0.6f * T);
	return (-t1 * v) / ((t1 + u) * (t1 + u));
}

double ex2(double u, double v, double T) {
	double t1 = 331.4 + (0.6 * T);
	return (-t1 * v) / ((t1 + u) * (t1 + u));
}

__global__ void doppler1(float* u, float* v, float* T, float* C, int N){
	int tid = threadIdx.x + blockIdx.x * blockDim.x;

	if (tid < N){
		C[tid] = ex0(u[tid], v[tid], T[tid]);
	}
}

__global__ void doppler1_speed(float* u, float* v, float* T, float* C){
	int tid = threadIdx.x + blockIdx.x * blockDim.x;
	float tot = 0.0f;

	if (tid < N){
		float u2 = u[tid];
		float v2 = v[tid];
		float T2 = T[tid];

		for(int i = 0; i < 10000; i++){
			// for dead code elim prevention
			tot += ex0(u2, v2, T2);
			u2 += 0.001f;
			T2 += 0.001f;
		}

		// store to global memory
		C[tid] = tot;
	}
}


int main(){
	int device;
	cudaGetDevice(&device);
	cudaDeviceProp prop;
	cudaGetDeviceProperties(&prop, device);

	printf("GPU: %s\n", prop.name);

	float *u, *v, *T, *C;

	cudaMallocManaged(&u, N*sizeof(float));
	cudaMallocManaged(&v, N*sizeof(float));
	cudaMallocManaged(&T, N*sizeof(float));
	cudaMallocManaged(&C, N*sizeof(float));
	
	// ref: https://www.fluentcpp.com/2019/05/24/how-to-fill-a-cpp-collection-with-random-values/
	std::mt19937 random_engine(1);
	std::uniform_real_distribution<float> u_range(-100.0f, 100.0f);
	std::uniform_real_distribution<float> v_range(20.0f, 20000.0f);
	std::uniform_real_distribution<float> T_range(-30.0f, 50.0f);

	// (and (<= -100 u 100) (<= 20 v 20000) (<= -30 T 50)) (preconditions)
	for (int i = 0; i < N; i++){
		u[i] = u_range(random_engine);
		v[i] = v_range(random_engine);
		T[i] = T_range(random_engine);
	}

	doppler1<<<(N + 255) / 256, 256>>>(u, v, T, C, N);
	cudaDeviceSynchronize();

	double max_ulp = 0;
	double sum_ulps = 0;
	double mean_ulp = 0;
	double sum_squared_ulps = 0;

	// in-range ulp
	for (int i = 0; i < N; i++){
		float actual_res = C[i];

		double expected_res = ex2(u[i], v[i], T[i]);
		double ulp = ulp_error(actual_res, expected_res);

		sum_ulps += ulp;
		sum_squared_ulps += ulp * ulp;
		// the max error seen so far across the in-range values
		max_ulp = fmax(max_ulp, ulp);
	}

	mean_ulp = sum_ulps / N;
	double var = sum_squared_ulps / N - mean_ulp * mean_ulp;
	double std_ulp = sqrt(fmax(0.0, var));

	printf("\nRandom inputs within benchmark range\n");

	printf("\nULP error\n");
	printf("max:  %f\n", max_ulp);
	printf("mean: %f\n", mean_ulp);
	printf("std:  %f\n", std_ulp);


	// warm up for timing
	for (int i = 0; i < 100; i++){
		doppler1_speed<<<(N + 255) / 256, 256>>>(u, v, T, C);
	}

	cudaDeviceSynchronize();

	// --- speed measurement

	const int RUNS = 100;

	cudaProfilerStart();

	for(int i = 0; i < RUNS; i++){
		doppler1_speed<<<(N + 255) / 256, 256>>>(u, v, T, C);
	}

	cudaDeviceSynchronize();
	cudaProfilerStop();

	cudaFree(u);
	cudaFree(v);
	cudaFree(T);
	cudaFree(C);

	return 0;
}