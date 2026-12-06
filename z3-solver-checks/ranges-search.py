from z3 import *

# https://cvc5.github.io/tutorials/beginners/theories.html
# https://smt-lib.org/theories-FloatingPoint.shtml

fp32 = Float32()

d1,d2, d3, a,b,c = FPs("d1 d2 d3 a b c", Float32())
rm = RoundNearestTiesToEven()

sign, exp, mant = BitVec("a_sign", 1), BitVec("a_exp", 8),  BitVec("a_mant", 23)
a  = fpFP(sign, exp, mant)
unbiased_exp_a = BV2Int(exp) - 127

sign_b, exp_b, mant_b = BitVec("b_sign", 1), BitVec("b_exp", 8), BitVec("b_mant", 23)
b = fpFP(sign_b, exp_b, mant_b)
unbiased_exp_b = BV2Int(exp_b) - 127

sign_c, exp_c, mant_c = BitVec("c_sign", 1), BitVec("c_exp", 8), BitVec("c_mant", 23)
c = fpFP(sign_c, exp_c, mant_c)
unbiased_exp_c = BV2Int(exp_c) - 127

exp_sum = unbiased_exp_a + unbiased_exp_b

case_a = Or(And(exp_sum == 127, unbiased_exp_c <= 127), 
            And(exp_sum == 128, unbiased_exp_c >= 103, unbiased_exp_c <= 127))

case_b = Or(And(unbiased_exp_c == 127, exp_sum >= 101, exp_sum <= 127),
            And(unbiased_exp_c >= 103, unbiased_exp_c <= 126,
                exp_sum >= 125, exp_sum <= 127))

unsafe = Or(case_a, case_b)

#pt a): behavior over finite inputs

# case 1: finite a, b, c: d2 = inf, d3 = finite
s = Solver()

s.add(Not(Or(fpIsInf(a), fpIsNaN(a)))) # finite check
s.add(Not(Or(fpIsInf(b), fpIsNaN(b)))) # finite check
s.add(Not(Or(fpIsInf(c), fpIsNaN(c)))) # finite check
s.add(exp != 0, exp_b != 0, exp_c != 0)

# сase 1: finite a, b, c: d2 (no fusion) = inf, d3 (fma) = finite
#fpMul(rm,a,b,ctx = None)		
s.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s.add(fpIsInf(d2)) #d2 is Inf
s.add(Not(Or(fpIsInf(d3), fpIsNaN(d3)))) # finite check
s.add(Not(unsafe))

print(" ")
print("case 1: d2 = inf, d3 = finite")
print(s.check())
if s.check() != unsat: 
    print(s.model())
