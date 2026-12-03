import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.LeanModel.MulDiv
import FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeDispatch
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Real
import FloatLib.Floats.Formats.BinaryInterchange.Transcendentals.CorrectlyRounded.Proof
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int

open FloatLib.Floats FloatLib.Rounding
open Formats.BinaryInterchange Formats.Flocq
open Model Model.Transcendentals.CorrectlyRounded
open ExecFloat.Binary

--remove formatting warnings
set_option linter.style.emptyLine false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-- IEEE round-to-nearest ties-to-even rounding mode -/
def rm : IEEERoundingMode := .nearest

-- overflow threshold
-- not representable in binary b/c lies between the largest finite and 2^128

def overflow_threshold : ℝ := 2^128 - 2^103

/-- Largest finite binary32 value -/
def nmax : ℝ := 2^128 - 2^104

/-- Bounds on magnitude of some value |x| of binary32 -/
def fp_exp_bounds (e : ℤ) (x : ℝ) : Prop := 2^e ≤ |x| ∧ |x| ≤ (2 - 2^(-23 : ℤ)) * 2^e


-- def product_exp_bounds (e_a e_b : ℤ) (a b : ℝ) : Prop :=
--   2^(e_a + e_b) ≤ |a*b| ∧ |a*b| < 2^(e_a + e_b + 2)

/-- Bounds on the magnitude of the product |a*b| -/
def fp_exp_product_bounds (e_a e_b : ℤ) (a b : ℝ) : Prop :=
  2^(e_a + e_b) ≤ |a*b| ∧ |a*b| ≤ (2-2^(-23 : ℤ))^2 * 2^(e_a + e_b)

/-- Map each binary32 float to ℝ -/
noncomputable def fp32toReal (f : Binary32) : ℝ :=
   ExecFloat.Binary.toReal f

----------------------------------------------------------------------------
-- Case A

/-- Hyp: a,b,c = finite, a*b = overflows, fma(a,b,c) = finite -/
def cs_a (a b c : Binary32) : Prop :=
  ExecFloat.Binary.isFinite a = true ∧
  ExecFloat.Binary.isFinite b = true ∧
  ExecFloat.Binary.isFinite c = true ∧
  ExecFloat.Binary.isInf (a*b) = true ∧
  ExecFloat.Binary.isFinite (ExecFloat.Binary.fma a b c) = true

-- |a*b| overflows when ≥ overflow_threshold, |a*b+c| stays finite when ≤ overflow_threshold

#check ExecFloat.Proof.mul_eq_spec
#check ExecFloat.Proof.mul_notation_eq_spec

/-- Lower bound Ω ≥ |a*b| -/
theorem cs_a_product_lb (a b c : Binary32) (hyp : cs_a a b c) :
  |fp32toReal a * fp32toReal b| ≥ overflow_threshold := by

  have a_finite := hyp.1
  have b_finite := hyp.2.1
  have product_inf := hyp.2.2.2.1

  -- if |a*b| ≥ overflow_threshold, then rounding to binary32 should produce +-inf

  -- convert (a*b) toModel
  unfold ExecFloat.Binary.isInf at product_inf

  -- exec multiplication of Float Lib
  rw [ExecFloat.Binary.toModel_hMul a b ] at product_inf

  -- assume |a*b| < overflow_threshold
  by_contra! hbelow
  obtain ⟨dyadic_a, ha⟩ := Formats.BinaryInterchange.Model.exists_toDyadic?_of_isFinite a_finite
  obtain ⟨dyadic_b, hb⟩ := Formats.BinaryInterchange.Model.exists_toDyadic?_of_isFinite b_finite

  simp only [fp32toReal, ExecFloat.Binary.toReal,
    Formats.BinaryInterchange.Model.toReal_eq, ha, hb] at hbelow

  suffices hfinite : Formats.BinaryInterchange.Model.isInf ((ExecFloat.Binary.toModel a).mul (ExecFloat.Binary.toModel b)) = false by
    rw [hfinite] at product_inf
    contradiction

  rw [Formats.BinaryInterchange.Model.Proof.mul_eq_spec]
  simp only [Formats.BinaryInterchange.Model.Spec.mul, ha, hb]
  -- contradiction: exact product is below overflow threshold. Goal: show that rounding this product cannot give infinity

  -- Binary32 uses the IEEE exceptional-value encoding
  have hIEEE754 : FloatFormat.binary32.isIEEE = true := by decide
  apply isInf_eq_false_of_isFinite_eq_true

  /- Multiplication rule: at least one input is zero (the returned zero is finite) and
  both inputs are nonzero (their rounded product is finite using hbelow) -/
  split
  exact isFinite_eq_true_of_isZero_eq_true _ (isZero_zero _ _)

  rename_i hn
  -- a ≠ 0, b ≠ 0
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn

  -- ma x 2^ea, mb x 2^eb, (ma x mb) x 2^(ea+eb). ea+eb is at most binary32 target exponent
  have hA := toModel_eq_finite_of_ieeeToDyadic?_eq_some
    (ExecFloat.Binary.toModel a) dyadic_a.negative dyadic_a.significand
    dyadic_a.exponent hn.1 (by simpa [toDyadic?, hIEEE754] using ha)

  have hB := toModel_eq_finite_of_ieeeToDyadic?_eq_some
    (ExecFloat.Binary.toModel b) dyadic_b.negative dyadic_b.significand
    dyadic_b.exponent hn.2 (by simpa [toDyadic?, hIEEE754] using hb)

  have hle := add_le_targetExponent_totalExponent_mul FloatFormat.binary32.toModel
    (Nat.pos_of_ne_zero hn.1) (Nat.pos_of_ne_zero hn.2)
    (le_targetExponent_totalExponent_of_toModel_eq_finite (ExecFloat.Binary.toModel a) hA)
    (le_targetExponent_totalExponent_of_toModel_eq_finite (ExecFloat.Binary.toModel b) hB)

  -- round the exact product to binary32 and show the result is finite
  change (roundDyadic FloatFormat.binary32 _).isFinite = true

  #check roundDyadic

  -- show that IEEE rounding of this product gives a finite result
  rw[roundDyadic, ite_eq_left hIEEE754]

  -- round the exact product, pack it into binary32 with ofModel, and show the result is finite
  unfold ieeeRoundDyadic

  #check roundWithAccuracy_exact_eq_round_of_le_targetExponent
  /- if the exact magnitude is below the IEEE format's overflow threshold and the rounding routine's inputs satisfy
  its conditions, the rounded result is finite-/
  #check isFinite_ofModel_roundWithAccuracy_of_lt_overflow

  -- replaces round w/ roundwithAccuracy in goal
  rw [← roundWithAccuracy_exact_eq_round_of_le_targetExponent FloatFormat.binary32.toModel _ _ _ hle]

  -- apply FloatLib's overflow theorem
  apply isFinite_ofModel_roundWithAccuracy_of_lt_overflow FloatFormat.binary32 hIEEE754 _ _ _ .exact ((dyadic_a.significand : ℝ) * dyadic_b.significand)
  · simp [accuracyRepresents]
  · exact hle

  --- goal 3: (ma * mb) * 2^(ea + eb) < 2^128 - 2^103
  -- hbelow : |dyadic_a.toReal * dyadic_b.toReal| < overflow_threshold
  rw[abs_mul] at hbelow
  -- |a| * |b| as (ma * 2^ea) * (mb * 2^eb)
  rw[Dyadic.abs_toReal, Dyadic.abs_toReal] at hbelow

  --2^(ea + eb) as 2^ea * 2^eb in the goal
  rw[bpow.add_exp]

  change _ < (2 : ℝ) ^ (128 : ℤ) - (2 : ℝ) ^ (103 : ℤ)

  norm_num [overflow_threshold] at hbelow ⊢

  -- (ma * mb) * (2^ea * 2^eb) = (ma * 2^ea) * (mb * 2^eb)
  apply lt_of_eq_of_lt ?_ hbelow
  ac_rfl



/-- Triangle inequality |a*b| ≤ |a*b + c| + |c| -/
lemma prod_triangle_ineq (a b c : ℝ) : |a*b| ≤ |a * b + c| + |c| := by
    have tr := abs_sub (a*b+c) c
    have c_cancel : (a*b+c) - c = a * b := by ring
    rw [c_cancel] at tr
    exact tr


/-- Upper bound |a*b + c| < Ω from finite fma -/
theorem cs_a_fma_bound (a b c : Binary32) (hyp: cs_a a b c) :
  |fp32toReal a * fp32toReal b + fp32toReal c| < overflow_threshold := by
    -- fma result is finite
    have fma_finite := hyp.2.2.2.2
    have hfma := toReal_fma_eq_roundAt fma_finite

    -- |a*b + c| < FloatLib’s binary32 overflow threshold
    have hfma_bound_overflow := abs_lt_overflowThreshold_of_toReal_eq_roundAt FloatFormat.isIEEE_binary32 fma_finite hfma

    -- |a*b + c| < 2^(emax + 1) - 2^(emax - fracWidth - 1)
    rw [cast_overflowThreshold] at hfma_bound_overflow

    simp only [bpow_binaryRadix] at hfma_bound_overflow
    norm_num [show FloatFormat.binary32.maxNormalExponent = 127 by decide,
            show FloatFormat.binary32.fracWidth = 23 by decide] at hfma_bound_overflow

    norm_num [overflow_threshold]
    exact hfma_bound_overflow


/-- Upper bound |a*b| < Ω + nmax from finite fma -/
theorem cs_a_product_ub (a b c : Binary32) (hyp: cs_a a b c) :
  |fp32toReal a * fp32toReal b| < overflow_threshold + nmax := by

  -- |a*b+c| < overflow_threshold, |c| ≤ nmax
  -- rcases hyp.2 with ⟨_, fma_finite, _, _, c_nmax⟩

  -- By triangle inequality |a*b| ≤ |a * b + c| + |c|, where |a * b + c| < overflow threshold
  -- and |c| <= nmax, so |a*b| < overflow_threshold + nmax
  -- have := prod_triangle_ineq (fp32toReal a) (fp32toReal b) (fp32toReal c)

  -- -- proves the upper bound of |a*b| with triangle_ineq and fma_finite, c_nmax
  -- linarith

  have c_finite := hyp.2.2.1

  --|fp32toReal c| ≤ nmax
  -- |c| ≤ M
  have hc := abs_toReal_le_posMaxFinite_of_isFinite c_finite
  -- M = nmax
  have hmax : (Model.posMaxFinite FloatFormat.binary32).toReal = nmax := by
    rw [@toReal_posMaxFinite_of_eq FloatFormat.binary32 (2^24 - 1) 104 (by decide) (by decide)]
    norm_num [nmax]

  have c_nmax : |fp32toReal c| ≤ nmax := hc.trans hmax.le

  have hfma_bound := cs_a_fma_bound a b c hyp

  -- |a*b| ≤ |a*b + c| + |c|
  have htriangle := prod_triangle_ineq (fp32toReal a) (fp32toReal b) (fp32toReal c)
  -- |a*b + c| + |c| < overflow_threshold + nmax
  apply lt_of_le_of_lt htriangle

  -- add hfma_bound_overflow (|a*b + c| < overflow_threshold) and c_nmax (|c| ≤ nmax)
  exact add_lt_add_of_lt_of_le hfma_bound c_nmax



  -- A finite value is at most the largest finite value in magnitude
  -- #check abs_toReal_le_posMaxFinite_of_isFinite

  -- rewrites the largest finite positive value of a float format as m * 2^e once supply and verify its significand m and exponent e
  -- #check toReal_posMaxFinite_of_eq

  -- -- if fma result is finite, its real value equals a*b+c rounded once
  -- #check toReal_fma_eq_roundAt

  -- --  A finite value that is the rounding of `y` has `|y|` below the overflow threshold
  -- #check abs_lt_overflowThreshold_of_toReal_eq_roundAt
  -- #check cast_overflowThreshold
  -- #check prod_triangle_ineq


/-- Lower bound |c| > |a*b| − Ω from finite fma -/
theorem cs_a_c_lb (a b c : Binary32) (hyp: cs_a a b c ) :
  |fp32toReal c| > |fp32toReal a * fp32toReal b| - overflow_threshold := by
  -- -- |a*b+c| < overflow_threshold
  -- rcases hyp.2 with ⟨_, fma_finite, _, _, c_nmax⟩

  -- -- |a * b| ≤ |a*b+c| + |c|
  -- have := prod_triangle_ineq (fp32toReal a) (fp32toReal b) (fp32toReal c)

  -- -- |c| > |a*b| - overflow_threshold
  -- linarith

  -- |a*b + c| < overflow_threshold
  have hfma_bound := cs_a_fma_bound a b c hyp

  -- |a*b| ≤ |a*b + c| + |c|
  have htriangle := prod_triangle_ineq (fp32toReal a) (fp32toReal b) (fp32toReal c)

  linarith


/-- Bounds on the exponent sum 127 ≤ e_a + e_b ≤ 128 -/
theorem cs_a_exponents_product_lb (a b c: Binary32) (e_a e_b : ℤ) (hyp: cs_a a b c )
  (ab_bounds : fp_exp_product_bounds e_a e_b (fp32toReal a) (fp32toReal b)) :
  127 ≤ e_a + e_b  ∧ e_a + e_b < 129 := by

  -- extract lower and upper bounds on magnitude of product |a*b| from conditions in cs_a
  -- |a*b| > overflow_threshold
  -- |a*b| < overflow_threshold + nmax
  have product_lb := cs_a_product_lb a b c hyp
  have product_ub := cs_a_product_ub a b c hyp

  -- bounds on the magnitude of |a*b| based on the exponents
  -- 2^(e_a + e_b) ≤ |a*b| ∧ |a*b| ≤ (2-2^(-23 : ℤ))^2 * 2^(e_a + e_b)
  -- product_exp_lb: 2^(e_a + e_b) ≤ |a*b|
  -- product_exp_ub: |a*b| ≤ (2 - 2^(-23))² * 2^(e_a + e_b)
  rcases ab_bounds with ⟨product_exp_lb, product_exp_ub⟩

  -- LOWER EXPONENT BOUND
  -- pf by contradiction for e_a + e_b ≥ 127:
  -- |a*b| ≥ overflow_threshold and and |a*b| ≤ (2 - 2^(-23))² * 2^(e_a + e_b)
  -- overflow_threshold ≤ (2 - 2^(-23))² * 2^(e_a + e_b)
  have exp_lb : e_a+e_b ≥ 127 := by
    by_contra contd

    -- suppose e_a + e_b ≤ 126
    -- then |a*b| < threshold
    have exp_otherwise :  e_a + e_b ≤ 126 := by omega

    -- assume sum of exponents is at most 126
    have : (2 : ℝ)^(e_a + e_b) ≤ 2^(126 : ℤ) := by
       apply zpow_le_zpow_right₀
       · norm_num
       · exact exp_otherwise

    -- [1] |a*b| ≤ (2 - 2^-23)^2 * 2^126
    have : |fp32toReal a * fp32toReal b| ≤ (2 - 2^(-23 : ℤ))^2 * 2^(126 : ℤ) := by
      calc
      |fp32toReal a * fp32toReal b| ≤ (2 - 2^(-23 : ℤ))^2 * 2^(e_a + e_b) := product_exp_ub
      -- since e_a + e_b ≤ 126, replace the power with 2^126
      _ ≤ (2 - 2^(-23 : ℤ))^2 * 2^(126 : ℤ) := by
      -- so
        gcongr

    -- [2] (2 - 2^-23)^2 * 2^126 < overflow_threshold
    have : (2 - 2^(-23 : ℤ))^2 * 2^(126 : ℤ) < overflow_threshold := by
      -- direct comparison with overflow_threshold
      norm_num [overflow_threshold]

    -- |a*b|  ≤  overflow_threshold [1] and [2]
    have contradiction : |fp32toReal a * fp32toReal b| < overflow_threshold := by
      linarith -- combines inequalities

    linarith

  -- UPPER EXPONENT BOUND
  have exp_ub : e_a + e_b < 129 := by
    have : (2 : ℝ)^(e_a + e_b) < 2^(129 : ℤ) := by
      calc
        (2 : ℝ)^(e_a + e_b) ≤ |fp32toReal a * fp32toReal b| := product_exp_lb
        _ < overflow_threshold + nmax := product_ub
        overflow_threshold + nmax < 2^(129 : ℤ) := by
         norm_num [overflow_threshold, nmax]

    exact (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).1 this

  exact ⟨exp_lb, exp_ub⟩



/-- Lower bound e(c) ≥ 103 when e(a) + e(b) = 128 -/
theorem cs_a_exp_c_lb_103 (a b c : Binary32) (e_a e_b e_c : ℤ) (hyp : cs_a a b c) (hexp_sum : e_a + e_b = 128)
    (ab_bounds : fp_exp_product_bounds e_a e_b (fp32toReal a) (fp32toReal b)) (c_bounds : fp_exp_bounds e_c (fp32toReal c)) :
      103 ≤ e_c := by

  -- 2^128 ≤ |p|, and |p| - Ω < |c|
   have hp := ab_bounds.1
   rw [hexp_sum] at hp
   have := cs_a_c_lb a b c hyp

  -- 2^103 < |c| < 2^(e_c + 1), so 103 < e_c + 1, hence 103 ≤ e_c
   suffices 103 < e_c + 1 by omega
   apply (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).1
   calc
      (2 : ℝ) ^ (103 : ℤ) < |fp32toReal c| := by
        norm_num [overflow_threshold] at hp this ⊢
        -- |fp32toReal c| < 2 ^ (e_c + 1)
        linarith
      _ < 2 ^ (e_c + 1) := by
        have hc := c_bounds.2
        apply lt_of_le_of_lt hc
        rw [zpow_add₀ two_ne_zero e_c 1, zpow_one, mul_comm ((2 : ℝ)^e_c) 2]
        exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)


----------------------------------------------------------------------------
-- Case B

/- Hyp: a,b,c are finite, a*b is finite, (a*b)+c overflows, and fma(a,b,c) is finite -/
def cs_b (a b c : Binary32) : Prop :=
  ExecFloat.Binary.isFinite a = true ∧
  ExecFloat.Binary.isFinite b = true ∧
  ExecFloat.Binary.isFinite c = true ∧
  ExecFloat.Binary.isFinite (a * b) = true ∧
  ExecFloat.Binary.isInf ((a * b)+c) = true ∧
  ExecFloat.Binary.isFinite (ExecFloat.Binary.fma a b c) = true

-- Rounding a nonnegative certified real below the overflow threshold
-- `2^(maxNormal + 1) - 2^(maxNormal - fracWidth - 1)` never overflows
#check isFinite_ofModel_roundWithAccuracy_of_lt_overflow
#check totalExponent_decreaseExponent

/-- Lower bound |q| ≥ Ω − |c| -/
theorem cs_b_q_lb (a b c : Binary32) (hyp : cs_b a b c) : overflow_threshold - |fp32toReal c| ≤ |fp32toReal (a*b)| := by
  let q : Binary32 := a * b
  have c_finite       := hyp.2.2.1
  have product_finite := hyp.2.2.2.1
  have sum_inf        := hyp.2.2.2.2.1

  have sum_lb : overflow_threshold ≤ |fp32toReal (a * b) + fp32toReal c| := by

    --assume |fp32toReal (a * b) + fp32toReal c| < overflow_threshold
    by_contra! hbelow
    unfold ExecFloat.Binary.isInf at sum_inf
    rw [ExecFloat.Binary.toModel_hAdd (a*b) c] at sum_inf

    -- dyadic representation = decodes fp32 value into an exact integer x pow of two
    -- dyadic alliws to add q and c exactly, and then reason about what happens when fp32 rounds the sum
    obtain ⟨dq, hq⟩ := Model.exists_toDyadic?_of_isFinite product_finite
    obtain ⟨dc, hc⟩ := Model.exists_toDyadic?_of_isFinite c_finite
    -- rewrite hbelow with dyadic representations
    -- |dq.toReal + dc.toReal| < overflow_threshold
    simp only [fp32toReal, ExecFloat.Binary.toReal,  Model.toReal_eq,  hq, hc] at hbelow

    -- it is suffices to prove that FP32 sum has isInf = false
    suffices hfinite : Formats.BinaryInterchange.Model.isInf
        ((ExecFloat.Binary.toModel (a * b)).add (ExecFloat.Binary.toModel c)) = false by
      rw [hfinite] at sum_inf
      contradiction

    rw [Model.Proof.add_eq_spec]
    simp only [Model.Spec.add, hq, hc]
    rw [← Dyadic.toReal_addDyadic] at hbelow

    -- Binary32 uses the IEEE exceptional-value encoding
    have hIEEE754 : FloatFormat.binary32.isIEEE = true := by decide
    -- changes the goal to prove that rounded sum is finite
    apply isInf_eq_false_of_isFinite_eq_true

        -- round the exact product to binary32 and show the result is finite
    change (roundDyadic FloatFormat.binary32 _).isFinite = true

    -- show that IEEE rounding of this product gives a finite result
    rw[roundDyadic, ite_eq_left hIEEE754]

    -- round the exact product, pack it into binary32 with ofModel, and show the result is finite
    unfold ieeeRoundDyadic

    -- for totalExponent_decreaseExponent
    by_cases hzero : (addDyadic dq dc).significand = 0
    · rw [hzero]
      rw [round_exact_zero]
      exact isFinite_ofModel_zero FloatFormat.binary32 hIEEE754 _

    unfold Float.Model.UnpackedFloat.round

    -- apply FloatLib's overflow theorem
    -- Rounding a nonnegative certified real below the overflow threshold `2^(maxNormal + 1) - 2^(maxNormal - fracWidth - 1)` never overflows,
    apply isFinite_ofModel_roundWithAccuracy_of_lt_overflow
    · exact hIEEE754
    · rfl
    -- exponent bound
    -- htot = shifting the number doesn't move its leading bit
    · have htot := totalExponent_decreaseExponent (addDyadic dq dc).significand (addDyadic dq dc).exponent (FloatFormat.binary32.toModel.targetExponent (Float.Model.totalExponent (addDyadic dq dc).significand (addDyadic dq dc).exponent)) hzero
      -- mantissa shifted left by s, exponent e - s
      simp only [Float.Model.UnpackedFloat.decreaseExponent] at htot ⊢
      rw [htot]
      omega

    -- magnitude bound = shifting the mantissa bits doesn't change the value
    -- goal: shifted mantissa x 2^(exponent) is below the binary32 threshold ((m <<< s) × 2^(e − s) < 2^(127 + 1) − 2^(127 − 23 − 1))

    -- rw hbelow as mantissa x 2^(exponent)
    · rw [Dyadic.abs_toReal] at hbelow

    --(m <<< s) × 2^(e − s) = m × 2^e
    -- hshiftedexp = (e − T).toNat (shifted amount)

      -- (m <<< s) × 2^(e − s) = m × 2^e, exact q + c before rounding
      calc _ = ((addDyadic dq dc).significand : ℝ) * bpow FloatLib.Numerics.binaryRadix (addDyadic dq dc).exponent := by
              -- ↑m × 2^s × 2^(e − ↑s) = ↑m × 2^e
              push_cast [Nat.shiftLeft_eq, bpow_binaryRadix]
              -- 2^s × 2^(e − s) = 2^(s + (e − s)), so ↑m × 2^(↑s + (e − ↑s)) = ↑m × 2^e
              rw [mul_assoc, ←zpow_natCast, ←zpow_add₀ two_ne_zero]
              simp

      -- m × 2^e < threshold, so q+c < threshold
      _ < _ := by change _ < (2 : ℝ) ^ (128 : ℤ) - (2 : ℝ) ^ (103 : ℤ)
                  norm_num [overflow_threshold] at hbelow ⊢
                  exact hbelow

  have htriangle := abs_add_le (fp32toReal (a * b)) (fp32toReal c)
  linarith

/-- Lower bound |c|≥ Ω − |q| -/
theorem cs_b_c_lb (a b c : Binary32) (hyp : cs_b a b c) :
  overflow_threshold - |fp32toReal (a * b)| ≤ |fp32toReal c| := by
    linarith [cs_b_q_lb a b c hyp]


/-- Upper bound |n|≤nmax for any binary32 -/
lemma fin_binary32_lq_nmax (n : Binary32) (hn : ExecFloat.Binary.isFinite n = true) :
  |fp32toReal n| ≤ nmax := by
  -- |n| ≤ posMaxFinite
  have hn1 := abs_toReal_le_posMaxFinite_of_isFinite hn

  -- posMaxFinite = nmax
  have hmax : (Model.posMaxFinite FloatFormat.binary32).toReal = nmax := by
    rw [@toReal_posMaxFinite_of_eq FloatFormat.binary32 (2^24 - 1) 104 (by decide) (by decide)]
    norm_num [nmax]

  -- |n| ≤ posMaxFinite = nmax
  exact hn1.trans hmax.le



/-- Lower bound |q|≥2^103 for the rounded product q -/
theorem cs_b_q_lb_103 (a b c : Binary32) (hyp : cs_b a b c) : (2 : ℝ) ^ 103 ≤ |fp32toReal (a * b)| := by

  -- overflow_threshold − |c| ≤ |q|
  have hq := cs_b_q_lb a b c hyp

  -- |c| ≤ nmax, same as cs_a_product_ub
  have c_nmax := fin_binary32_lq_nmax c hyp.2.2.1

  norm_num [overflow_threshold, nmax] at hq c_nmax ⊢
  linarith


/-- Lower bound |q|≥2^127 for the rounded product q when e(c) ≤ 126 -/
theorem cs_b_q_lb_127 (a b c : Binary32) (e_c : ℤ) (hyp : cs_b a b c) (hexpc : e_c ≤ 126) (c_bounds : fp_exp_bounds e_c (fp32toReal c))
      : |fp32toReal (a * b)| ≥ (2 : ℝ) ^ 127 := by

      -- overflow_threshold − |c| ≤ |q|
      have hq := cs_b_q_lb a b c hyp

        -- 2^e_c ≤ 2^126
      have : (2 : ℝ)^(e_c) ≤ 2^(126 : ℤ) := by
        apply zpow_le_zpow_right₀
        · norm_num
        · exact hexpc

      have hc := c_bounds.2

      -- |q| ≥ overflow_threshold − |c| ≥ (2^128 − 2^103) − (2^127 − 2^103) = 2^127
      norm_num [overflow_threshold] at hq hc this ⊢
      linarith


/-- Lower bound e(c) ≥ 103 from |c| ≥ Ω − nmax = 2^103 -/
theorem cs_b_exp_c_lb_103 (a b c : Binary32) (e_c : ℤ) (hyp : cs_b a b c)
(c_bounds : fp_exp_bounds e_c (fp32toReal c)) :
    103 ≤ e_c := by

    -- Ω - |q| ≤ |c|, and |q| ≤ nmax.
    have hc := cs_b_c_lb a b c hyp
    have hroundedq := fin_binary32_lq_nmax (a * b) hyp.2.2.2.1

    -- |c| ≥ Ω - |q| ≥ Ω - nmax = 2^103
    -- 2^103 < |c| < 2^(e_c + 1), so 103 < e_c + 1, hence 103 ≤ e_c
    suffices 103 < e_c + 1 by omega
    apply (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).1
    calc
      -- |c| ≥ Ω - |q| ≥ Ω - nmax = 2^103
      (2 : ℝ) ^ (103 : ℤ) = overflow_threshold - nmax := by norm_num [overflow_threshold, nmax]
      _ ≤ overflow_threshold - |fp32toReal (a * b)| := sub_le_sub_left hroundedq overflow_threshold
      _ ≤ |fp32toReal c| := hc
      _ < 2 ^ (e_c + 1) := by
        have hc := c_bounds.2
        apply lt_of_le_of_lt hc
        rw [zpow_add₀ two_ne_zero e_c 1, zpow_one, mul_comm ((2 : ℝ)^e_c) 2]
        exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)


-- Bounds on exponents


/-- e(q) ≤ e(p) + 1, where p = a*b is the unrounded product and q = rm(p) -/
theorem cs_b_rounding_bound (a b : Binary32) (hfinite : ExecFloat.Binary.isFinite (a * b) = true)
(hq : fp32toReal (a * b) ≠ 0) : magnitude FloatLib.Numerics.binaryRadix (fp32toReal (a * b))  ≤
  magnitude FloatLib.Numerics.binaryRadix (fp32toReal a * fp32toReal b) + 1 := by

  let p := fp32toReal a * fp32toReal b
  let q := fp32toReal (a * b)

  -- q = roundAt p
  have hq1 : q = Model.roundAt FloatFormat.binary32 (fp32toReal a * fp32toReal b) :=
    toReal_mul_eq_roundAt hfinite

  -- |roundAt p − p| ≤ 2^(−(23 + 1)) · |p| + 2^(−149 − 1)
  have rounderr : |q - p| ≤ |p| := by
    rw [hq1]
    simpa only [Model.roundAt, p, zero_sub, abs_neg] using ((round_nearestEven_point (β := FloatLib.Numerics.binaryRadix) (fexp := fexpOf FloatFormat.binary32) p).2 0 generic_format_zero)

  have htriangle : |q| - |p| ≤ |q - p| := abs_sub_abs_le_abs_sub q p

  have : |q| ≤ 2 * |p| := by
    linarith

  have pnonzero : p ≠ 0 := by
   -- if q ≠ 0, then p ≠ 0
    contrapose! hq
    change q = 0
    rw [hq1]
    change Model.roundAt FloatFormat.binary32 p = 0
    simp [hq]

    -- e(q) ≤ e(2p) = e(p) + 1
  calc
    magnitude FloatLib.Numerics.binaryRadix q ≤ magnitude FloatLib.Numerics.binaryRadix (p * bpow FloatLib.Numerics.binaryRadix 1) := by
      apply magnitude_mono_abs FloatLib.Numerics.binaryRadix hq
      simpa [bpow_binaryRadix, abs_mul, mul_comm] using this
    _ = magnitude FloatLib.Numerics.binaryRadix p + 1 := magnitude_mul_bpow FloatLib.Numerics.binaryRadix p 1 pnonzero


-- Flocq magnitude p ≤ e_a + e_b + 2
/-- e(p)≤e(a)+e(b)+1 -/
lemma p_leq_a_b (a b : Binary32) (e_a e_b : ℤ)
  (ab_bounds : fp_exp_product_bounds e_a e_b (fp32toReal a) (fp32toReal b))
  : magnitude FloatLib.Numerics.binaryRadix (fp32toReal a * fp32toReal b)
      ≤ e_a+e_b+2 := by
      have : (0 : ℝ) < 2^(e_a + e_b) := zpow_pos (by norm_num) (e_a + e_b)
      have : fp32toReal a * fp32toReal b ≠ 0 := by
          apply abs_pos.mp
          exact lt_of_lt_of_le this ab_bounds.1

      apply magnitude_le_of_abs_lt_bpow FloatLib.Numerics.binaryRadix (fp32toReal a * fp32toReal b) (e_a + e_b + 2) this

      -- |p| < 2^(e_a + e_b + 2)
      apply lt_of_le_of_lt ab_bounds.2
      rw [bpow_binaryRadix]

      -- (2 - 2^(-23))^2 * 2^(e_a + e_b) < 2^2 * 2^(e_a + e_b)
      rw [add_comm (e_a + e_b) 2, zpow_add₀ two_ne_zero 2 (e_a + e_b)]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)


/-- Lower bound e(a)+e(b) ≥ 101 when e(c) = 127 -/
theorem cs_b_exp_lb_101 (a b c : Binary32) (e_a e_b e_c: ℤ) (hyp : cs_b a b c) (hexpc : e_c = 127)
  (c_bounds : fp_exp_bounds e_c (fp32toReal c))
  (ab_bounds : fp_exp_product_bounds e_a e_b (fp32toReal a) (fp32toReal b)) :
    e_a + e_b ≥ 101 := by

  let p := fp32toReal a * fp32toReal b
  let q := fp32toReal (a * b)

  -- 2^103 ≤ |q|
  have hq_bound : bpow FloatLib.Numerics.binaryRadix 103 ≤ |q| := by
    have hc := c_bounds.2
    rw [hexpc] at hc
    have hq := cs_b_q_lb a b c hyp
    norm_num [bpow_binaryRadix, overflow_threshold, q] at hc hq ⊢
    linarith

  -- 0 < 2^103 ≤ |q|, so q ≠ 0
  have hq_nonzero : q ≠ 0 := by
    apply abs_pos.mp
    calc
      0 < bpow FloatLib.Numerics.binaryRadix 103 := by
        norm_num [bpow_binaryRadix]
      _ ≤ |q| := hq_bound

    -- e(q) ≥ 103 since |q| ≥ 2^103
    -- floq's magnitude is e(q) + 1
  have hq_magnitude : magnitude FloatLib.Numerics.binaryRadix q > 103 := by
      have := abs_lt_bpow_magnitude FloatLib.Numerics.binaryRadix q
      have := lt_of_le_of_lt hq_bound this
      rw [bpow_lt_bpow_iff] at this
      exact this

  linarith[cs_b_rounding_bound a b hyp.2.2.2.1 hq_nonzero, p_leq_a_b a b e_a e_b ab_bounds]


/-- Lower bound e(a) + e(b) ≥ 125 when e(c) ≤ 126 -/
theorem cs_b_exp_lb_125 (a b c : Binary32) (e_a e_b e_c: ℤ) (hyp : cs_b a b c) (hexpc : e_c ≤ 126) (c_bounds : fp_exp_bounds e_c (fp32toReal c)) (ab_bounds : fp_exp_product_bounds e_a e_b (fp32toReal a) (fp32toReal b)) :
  e_a + e_b ≥ 125 := by

  let p := fp32toReal a * fp32toReal b
  let q := fp32toReal (a * b)

  -- e(c) ≤ 126, so |c| ≤ (2 - 2^(-23)) * 2^126 = 2^127 - 2^103
  have hc_bound : bpow FloatLib.Numerics.binaryRadix 127 ≤ |q| := by
    have hc := c_bounds.2
    have he : (2 : ℝ)^e_c ≤ 2^(126 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hexpc
    have hq := cs_b_q_lb a b c hyp
    norm_num [bpow_binaryRadix, overflow_threshold, q] at hc he hq ⊢
    linarith

  -- |q| ≥ Ω - |c| ≥ (2^128 - 2^103) - (2^127 - 2^103) = 2^127
  have hq_bound : bpow FloatLib.Numerics.binaryRadix 127 ≤ |q| := by
    have hq := cs_b_q_lb a b c hyp
    norm_num [bpow_binaryRadix, overflow_threshold, q] at hc_bound hq ⊢
    linarith

  -- q is finite binary32 and |q| ≥ 2^127, so e(q) = 127
  have hq_nonzero : q ≠ 0 := by
    apply abs_pos.mp
    calc
      0 < bpow FloatLib.Numerics.binaryRadix 127 := by
        norm_num [bpow_binaryRadix]
      _ ≤ |q| := hq_bound

  -- 2^127 ≤ |q| < 2^(magnitude q), so magnitude q > 127.
  have hq_magnitude : magnitude FloatLib.Numerics.binaryRadix q > 127 := by
      have := abs_lt_bpow_magnitude FloatLib.Numerics.binaryRadix q
      have := lt_of_le_of_lt hq_bound this
      rw [bpow_lt_bpow_iff] at this
      exact this

  -- rounding gives e(q) ≤ e(p) + 1, so e(p) ≥ 126
  -- magnitude FloatLib.Numerics.binaryRadix q ≤ magnitude FloatLib.Numerics.binaryRadix p + 1
  have := cs_b_rounding_bound a b hyp.2.2.2.1 hq_nonzero

  -- the exact product satisfies e(p) ≤ e(a) + e(b) + 1, so e(a) + e(b) ≥ 125.
  have := p_leq_a_b a b e_a e_b ab_bounds
  linarith


/-- Upper bound e(a) + e(b) ≤ 127, since 2^(e_a+e_b) ≤ |p| < Ω < 2^128 -/
theorem cs_b_exp_ub_127 (a b c : Binary32) (e_a e_b : ℤ) (hyp : cs_b a b c) (ab_bounds : fp_exp_product_bounds e_a e_b (fp32toReal a) (fp32toReal b)) :
    e_a + e_b ≤ 127 := by
    let p := fp32toReal a * fp32toReal b
    let q := fp32toReal (a * b)

    -- q is finite
    have hfinite := hyp.2.2.2.1
    -- |p| < overflow_threshold < 2^128, so e(p) ≤ 127

    -- q = roundAt binary32 p
    have hqmul := toReal_mul_eq_roundAt hfinite

    -- |p| < overflow_threshold
    have hp := abs_lt_overflowThreshold_of_toReal_eq_roundAt
        FloatFormat.isIEEE_binary32 hfinite hqmul

    -- cast threshold to binary32 in hp
    rw [cast_overflowThreshold] at hp
    norm_num [bpow_binaryRadix,
    show FloatFormat.binary32.maxNormalExponent = 127 by decide,
    show FloatFormat.binary32.fracWidth = 23 by decide] at hp

    -- since  e_a + e_b is an int, showing it is < 128 gives ≤ 127
    suffices e_a + e_b < 128 by omega

    -- since 2>1, it suffices to show 2^(e_a + e_b) < 2^128
    apply (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).1

    -- since 2^(e_a + e_b) ≤ |p|, |p| < 2^128 at goal
    apply lt_of_le_of_lt ab_bounds.1

    -- |p| < 2^128
    calc
      |p| < overflow_threshold := by
        norm_num [overflow_threshold]
        simpa only [p, fp32toReal, abs_mul] using hp
      _ < (2 : ℝ) ^ (128 : ℤ) := by norm_num [overflow_threshold]

#min_imports
