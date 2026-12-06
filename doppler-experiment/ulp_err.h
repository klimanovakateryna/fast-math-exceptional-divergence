#include <cmath>

//ref: https://learn.arm.com/learning-paths/servers-and-cloud-computing/multi-accuracy-libamath/ulp-error/
double ulp_error(float actual_res, double expected_res) {
    float expected_res_fl = (float) expected_res;
    if ((expected_res == (double)expected_res_fl && actual_res == expected_res_fl)) return 0.0;
    
    double ulp = (double)nextafterf(fabsf(expected_res_fl), INFINITY) - (double)fabsf(expected_res_fl);
    double exp_rounderr = (expected_res - (double)expected_res_fl) / ulp;
    double diff = (double)actual_res - (double)expected_res_fl;

    return fabs(diff/ulp-exp_rounderr);
}
