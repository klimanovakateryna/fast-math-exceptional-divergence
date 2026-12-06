from z3 import *

# https://cvc5.github.io/tutorials/beginners/theories.html
# https://smt-lib.org/theories-FloatingPoint.shtml

fp32 = Float32()

d1,d2, d3, a,b,c = FPs("d1 d2 d3 a b c", Float32())

rm = RoundNearestTiesToEven()

#pt a): behavior over finite inputs

# case 1: finite a, b, c: d2 = inf, d3 = finite
s = Solver()

s.add(Not(Or(fpIsInf(a), fpIsNaN(a)))) # finite check
s.add(Not(Or(fpIsInf(b), fpIsNaN(b)))) # finite check
s.add(Not(Or(fpIsInf(c), fpIsNaN(c)))) # finite check


# case 1: finite a, b, c: d2 (no fusion) = inf, d3 (fma) = finite	
s.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s.add(fpIsInf(d2)) #d2 is Inf
s.add(Not(Or(fpIsInf(d3), fpIsNaN(d3)))) # finite check

print(" ")
print("case 1: d2 = inf, d3 = finite")
print(s.check())
if s.check() != unsat: 
    print(s.model())

    
#case 2: finite a, b, c: d2 = finite, d3 = inf
s2 = Solver()

s2.add(Not(Or(fpIsInf(a), fpIsNaN(a)))) # finite check
s2.add(Not(Or(fpIsInf(b), fpIsNaN(b)))) # finite check
s2.add(Not(Or(fpIsInf(c), fpIsNaN(c)))) # finite check

s2.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s2.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s2.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s2.add(fpIsInf(d3)) # d3 is inf
s2.add(Not(Or(fpIsInf(d2), fpIsNaN(d2)))) #d2 is finite

print(" ")
print("case 2: d2 = finite, d3 = inf")
print(s2.check())
if s2.check() != unsat: 
    print(s2.model())

# pt b): exception generation behavior
# q: can finite inputs generate an exceptional value Inf/NaN in d2 or d3?

# case 3: finite a, b, c: d2 = NaN or d3 = NaN? (expect unsat)
s3 = Solver()

s3.add(Not(Or(fpIsInf(a), fpIsNaN(a)))) # finite check
s3.add(Not(Or(fpIsInf(b), fpIsNaN(b)))) # finite check
s3.add(Not(Or(fpIsInf(c), fpIsNaN(c)))) # finite check

s3.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s3.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s3.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s3.add(Or(fpIsNaN(d2), fpIsNaN(d3))) # d2 = NaN or d3 = NaN

print(" ")
print("case 3: finite a,b,c, d2 = NaN or d3 = NaN")
print(s3.check())
if s3.check() != unsat:
    print(s3.model())

# case 4: finite a, b, c: d2 = Inf, d3 = Inf? (expect sat)
s4 = Solver()

s4.add(Not(Or(fpIsInf(a), fpIsNaN(a)))) # finite check
s4.add(Not(Or(fpIsInf(b), fpIsNaN(b)))) # finite check
s4.add(Not(Or(fpIsInf(c), fpIsNaN(c)))) # finite check

s4.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s4.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s4.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s4.add(fpIsInf(d2)) # d2 = Inf
s4.add(fpIsInf(d3)) # d3 = Inf

print(" ")
print("case 4: finite a,b,c, d2 = Inf, d3 = Inf")
print(s4.check())
if s4.check() != unsat:
    print(s4.model())
    
#pt c): exceptional value propagation behavior 

#case 5: Inf a, finite b, c: d2 = Inf, d3 = Inf
s5 = Solver()

s5.add(fpIsInf(a)) # a = Inf
s5.add(Not(Or(fpIsInf(b), fpIsNaN(b)))) # finite check
s5.add(Not(Or(fpIsInf(c), fpIsNaN(c)))) # finite check

s5.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s5.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s5.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s5.add(fpIsInf(d2), fpIsInf(d3)) 

print(" ")
print("case 5: a=inf, b,c = finite, d2 = Inf, d3 = Inf")
print(s5.check())
if s5.check() != unsat: 
    print(s5.model())
    
#case 6: finite a, finite b, inf c: d2 = Inf, d3 = Inf
s6 = Solver()

s6.add(fpIsInf(c)) # c = Inf
s6.add(Not(Or(fpIsInf(b), fpIsNaN(b)))) # finite check
s6.add(Not(Or(fpIsInf(a), fpIsNaN(a)))) # finite check

s6.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s6.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s6.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s6.add(fpIsInf(d2), fpIsInf(d3)) 

print(" ")
print("case 6: a,b = finite, c = inf, d2 = Inf, d3 = Inf")
print(s6.check())
if s6.check() != unsat: 
    print(s6.model())
    
#case 7: a=Inf, b=0, c=finite: d2=NaN, d3=NaN (Inf*0)+c
s7 = Solver()

s7.add(fpIsInf(a)) # a = Inf
s7.add(Not(Or(fpIsInf(c), fpIsNaN(c)))) # finite check
s7.add(fpIsZero(b)) # b = 0

s7.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s7.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s7.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s7.add(fpIsNaN(d2), fpIsNaN(d3)) 

print(" ")
print("case 7: a = inf, b = 0, c = finite, d2 = Nan, d3 = Nan")
print(s7.check())
if s7.check() != unsat: 
    print(s7.model())

#case 8: a = +Inf, b=pos finite, c=-inf (Inf*finite-Inf)= (Inf-Inf)
s8 = Solver()

s8.add(fpIsInf(a)) # a = Inf
s8.add(fpIsPositive(a)) # a = +Inf
s8.add(Not(Or(fpIsInf(b), fpIsNaN(b))))  # finite check
s8.add(Not(fpIsZero(b)), fpIsPositive(b)) # b>0
s8.add(fpIsInf(c), fpIsNegative(c))   

s8.add(d1 == fpMul(rm, a, b)) # d1 = a*b = +Inf
s8.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c = +Inf-Inf
s8.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s8.add(fpIsNaN(d2), fpIsNaN(d3))

print(" ")
print("case 8: a = +inf, b = pos finite, c = -inf, d2 = NaN, d3 = NaN")
print(s8.check())
if s8.check() != unsat: 
    print(s8.model())
    
#case 9: (+inf - inf) a=+finite, b=-finite, c=+inf
# no fusion = NaN, fused = +Inf
s9 = Solver()

# a = +finite
s9.add(Not(Or(fpIsInf(a), fpIsNaN(a))))
s9.add(fpIsPositive(a)) 

 # b = -finite
s9.add(Not(Or(fpIsInf(b), fpIsNaN(b)))) 
s9.add(fpIsNegative(b)) 

# c= +inf 
s9.add(fpIsInf(c)) 
s9.add(fpIsPositive(c))

s9.add(d1 == fpMul(rm, a, b)) # d1 = a*b = -Inf (overflows in sat model)
s9.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c = -Inf+Inf = NaN
s9.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)= -finite + inf = inf

s9.add(fpIsNaN(d2), fpIsInf(d3))

print(" ")
print("case 9: a=+finite, b=-finite, c=+inf, d2 = NaN, d3 = inf")
print(s9.check())
if s9.check() != unsat: 
    print(s9.model())

# case 10: at least one of a,b,c = inf, no NaN: d2 = finite or d3 = finite
s10 = Solver()

s10.add(Or(fpIsInf(a), fpIsInf(b), fpIsInf(c))) # any input = Inf
s10.add(Not(Or(fpIsNaN(a), fpIsNaN(b), fpIsNaN(c)))) # no NaN input

s10.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s10.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s10.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s10.add(Or(Not(Or(fpIsInf(d2), fpIsNaN(d2))), Not(Or(fpIsInf(d3), fpIsNaN(d3))))) # d2 or d3 finite

print(" ")
print("case 10: at least one of a,b,c = inf, no NaN: d2 = finite or d3 = finite")
print(s10.check())
if s10.check() != unsat:
    print(s10.model())

# case 11: at least one of a,b,c = NaN
# d2 = NaN, d3 = NaN (NaN should always propagate)
s11 = Solver()

s11.add(Or(fpIsNaN(a),fpIsNaN(b),fpIsNaN(c)))

s11.add(d1 == fpMul(rm, a, b)) # d1 = a*b = NaN
s11.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c = NaN
s11.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)= NaN

s11.add(Not(And(fpIsNaN(d2), fpIsNaN(d3))))

print(" ")
print("case 11: at least one of a,b,c = NaN, d2 = NaN, d3 = NaN ")
print(s11.check())
if s11.check() != unsat:
    print(s11.model())

# pt d): suppression behavior

# case 12: any a,b,c, d2 = NaN, d3 = finite
s12 = Solver()

s12.add(d1 == fpMul(rm, a, b))     # d1 = a*b
s12.add(d2 == fpAdd(rm, d1, c))    # d2 = d1+c
s12.add(d3 == fpFMA(rm, a, b, c))  # d3 = fma(a,b,c)

s12.add(fpIsNaN(d2)) # d2 = NaN
s12.add(Not(Or(fpIsInf(d3), fpIsNaN(d3)))) # d3 finite

print(" ")
print("case 12: any a,b,c, d2 = NaN, d3 = finite")
print(s12.check())
if s12.check() != unsat:
    print(s12.model())
    
# case 13: any a,b,c, d3 = NaN, d2 = finite
s13 = Solver()

s13.add(d1 == fpMul(rm, a, b)) # d1 = a*b
s13.add(d2 == fpAdd(rm, d1, c)) # d2 = d1+c
s13.add(d3 == fpFMA(rm, a, b, c)) # d3 = fma(a,b,c)

s13.add(Not(Or(fpIsInf(d2), fpIsNaN(d2)))) # d2 = finite
s13.add(fpIsNaN(d3)) # d3 = NaN

print(" ")
print("case 13: any a,b,c, d3 = NaN, d2 = finite")
print(s13.check())
if s13.check() != unsat:
    print(s13.model())