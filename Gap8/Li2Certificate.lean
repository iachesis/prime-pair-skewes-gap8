import Gap8.Li2Analysis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Floor.Ring

namespace Gap8

open Finset Set

/-- The logarithm series cutoff: the final included index is `j = 12`. -/
def logSeriesK : ℕ := 12

/-- `Finset.range logSeriesTerms` therefore contains exactly indices `0, ..., 12`. -/
def logSeriesTerms : ℕ := 13

theorem logSeriesTerms_eq_K_add_one : logSeriesTerms = logSeriesK + 1 := by
  rfl

theorem logSeriesTerms_card : (Finset.range logSeriesTerms).card = 13 := by
  norm_num [logSeriesTerms]

/-- Exact rational partial sum of the atanh/logarithm series. -/
def logSeriesRat (n : ℕ) (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, z ^ (2 * j + 1) / (2 * j + 1)

/-- Exact rational remainder majorant from the pinned mathlib theorem. -/
def logRemainderRat (n : ℕ) (z : ℚ) : ℚ :=
  z ^ (2 * n + 1) / (1 - z ^ 2)

/-- Project lower expression for `log ((1+z)/(1-z))`. -/
def logLowerRat (n : ℕ) (z : ℚ) : ℚ :=
  2 * logSeriesRat n z

/-- Project upper expression for `log ((1+z)/(1-z))`. -/
def logUpperRat (n : ℕ) (z : ℚ) : ℚ :=
  2 * (logSeriesRat n z + logRemainderRat n z)

private theorem cast_logSeriesRat (n : ℕ) (z : ℚ) :
    ((logSeriesRat n z : ℚ) : ℝ) =
      ∑ j ∈ Finset.range n, (z : ℝ) ^ (2 * j + 1) / (2 * j + 1) := by
  simp [logSeriesRat]

private theorem cast_logRemainderRat (n : ℕ) (z : ℚ) :
    ((logRemainderRat n z : ℚ) : ℝ) =
      (z : ℝ) ^ (2 * n + 1) / (1 - (z : ℝ) ^ 2) := by
  norm_num [logRemainderRat]

/-- Thin project wrapper around the two pinned mathlib logarithm-remainder theorems. -/
theorem log_div_bounds_of_nonneg_lt_one {n : ℕ} {z : ℚ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ((logLowerRat n z : ℚ) : ℝ) ≤ Real.log ((1 + (z : ℝ)) / (1 - (z : ℝ))) ∧
      Real.log ((1 + (z : ℝ)) / (1 - (z : ℝ))) ≤ ((logUpperRat n z : ℚ) : ℝ) := by
  have hz0r : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
  have hz1r : (z : ℝ) < 1 := by exact_mod_cast hz1
  have hlo := Real.sum_range_le_log_div hz0r hz1r n
  have hrem := Real.sum_range_sub_log_div_le (x := (z : ℝ))
    (by simpa [abs_of_nonneg hz0r]) n
  have hdiff :
      1 / 2 * Real.log ((1 + (z : ℝ)) / (1 - (z : ℝ))) -
          (∑ j ∈ Finset.range n, (z : ℝ) ^ (2 * j + 1) / (2 * j + 1)) ≤
        (z : ℝ) ^ (2 * n + 1) / (1 - (z : ℝ) ^ 2) := by
    calc
      _ ≤ |1 / 2 * Real.log ((1 + (z : ℝ)) / (1 - (z : ℝ))) -
          (∑ j ∈ Finset.range n, (z : ℝ) ^ (2 * j + 1) / (2 * j + 1))| :=
        le_abs_self _
      _ ≤ _ := by simpa [abs_of_nonneg hz0r] using hrem
  simp only [logLowerRat, logUpperRat, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add,
    cast_logSeriesRat, cast_logRemainderRat]
  constructor <;> linarith

/-- The algebraic atanh substitution used for every reduced ratio. -/
theorem atanhRatio_substitution {r : ℚ} (hr : 0 < r) :
    (1 + (((r - 1) / (r + 1) : ℚ) : ℝ)) /
        (1 - (((r - 1) / (r + 1) : ℚ) : ℝ)) = (r : ℝ) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  norm_num
  field_simp
  ring

theorem atanhRatio_nonneg {r : ℚ} (hr : 1 ≤ r) : 0 ≤ (r - 1) / (r + 1) := by
  positivity

theorem atanhRatio_lt_one {r : ℚ} (hr : 1 ≤ r) : (r - 1) / (r + 1) < 1 := by
  have : 0 < r + 1 := by linarith
  apply (div_lt_one this).mpr
  linarith

theorem atanhRatio_le_one_third {r : ℚ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (r - 1) / (r + 1) ≤ 1 / 3 := by
  have hrp : 0 < r + 1 := by linarith
  apply (div_le_iff₀ hrp).mpr
  linarith

/-- Exact rational lower/upper expressions around `Real.log r` for the project range. -/
theorem log_ratio_bounds {n : ℕ} {r : ℚ} (hr1 : 1 ≤ r) (_hr2 : r ≤ 2) :
    ((logLowerRat n ((r - 1) / (r + 1)) : ℚ) : ℝ) ≤ Real.log (r : ℝ) ∧
      Real.log (r : ℝ) ≤ ((logUpperRat n ((r - 1) / (r + 1)) : ℚ) : ℝ) := by
  have hz := log_div_bounds_of_nonneg_lt_one
    (n := n) (z := (r - 1) / (r + 1)) (atanhRatio_nonneg hr1) (atanhRatio_lt_one hr1)
  rw [atanhRatio_substitution (by linarith)] at hz
  exact hz

/-- Exact rational value represented by the range-reduction pair `(m, r)`. -/
def rangeReducedValue (m : ℕ) (r : ℚ) : ℚ :=
  2 ^ m * r

/-- Exact mathematical range-reduction witness used by later grid-node evaluators. -/
structure RationalLogReduction where
  m : ℕ
  r : ℚ
  one_le_r : 1 ≤ r
  r_lt_two : r < 2

def RationalLogReduction.value (red : RationalLogReduction) : ℚ :=
  rangeReducedValue red.m red.r

/-- Soundness of exact range reduction, with positivity/nonzero obligations explicit. -/
theorem log_rangeReduction_sound {m : ℕ} {r : ℚ} (hr : 0 < r) :
    Real.log ((rangeReducedValue m r : ℚ) : ℝ) =
      (m : ℝ) * Real.log 2 + Real.log (r : ℝ) := by
  have htwo : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrr : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [rangeReducedValue]
  norm_num only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  rw [Real.log_mul htwo hrr, Real.log_pow]

theorem RationalLogReduction.log_sound (red : RationalLogReduction) :
    Real.log (red.value : ℝ) =
      (red.m : ℝ) * Real.log 2 + Real.log (red.r : ℝ) :=
  log_rangeReduction_sound (lt_of_lt_of_le zero_lt_one red.one_le_r)

/-- The fixed fractional precision for every Li₂ certificate endpoint. -/
def li2Bits : ℕ := 128

def ratDyadicScale (B : ℕ) : ℚ := 2 ^ B

/-- Exact floor-based rational-to-dyadic outward rounding. -/
def ratRoundDown (B : ℕ) (q : ℚ) : ℚ :=
  (⌊q * ratDyadicScale B⌋ : ℚ) / ratDyadicScale B

/-- Exact ceiling-based rational-to-dyadic outward rounding. -/
def ratRoundUp (B : ℕ) (q : ℚ) : ℚ :=
  (⌈q * ratDyadicScale B⌉ : ℚ) / ratDyadicScale B

theorem ratDyadicScale_pos (B : ℕ) : 0 < ratDyadicScale B := by
  unfold ratDyadicScale
  exact pow_pos (by norm_num) _

theorem ratRoundDown_le (B : ℕ) (q : ℚ) : ratRoundDown B q ≤ q := by
  apply (div_le_iff₀ (ratDyadicScale_pos B)).mpr
  simpa [ratRoundDown] using (Int.floor_le (q * ratDyadicScale B))

theorem le_ratRoundUp (B : ℕ) (q : ℚ) : q ≤ ratRoundUp B q := by
  apply (le_div_iff₀ (ratDyadicScale_pos B)).mpr
  simpa [ratRoundUp] using (Int.le_ceil (q * ratDyadicScale B))

/-- A deliberately small positive rational interval, not a general interval-arithmetic library. -/
structure PositiveRatInterval where
  lo : ℚ
  hi : ℚ
deriving DecidableEq, Repr

def positiveIntervalAdd (x y : PositiveRatInterval) : PositiveRatInterval :=
  ⟨ratRoundDown li2Bits (x.lo + y.lo), ratRoundUp li2Bits (x.hi + y.hi)⟩

def positiveIntervalMul (x y : PositiveRatInterval) : PositiveRatInterval :=
  ⟨ratRoundDown li2Bits (x.lo * y.lo), ratRoundUp li2Bits (x.hi * y.hi)⟩

def positiveIntervalReciprocal (x : PositiveRatInterval) : PositiveRatInterval :=
  ⟨ratRoundDown li2Bits (1 / x.hi), ratRoundUp li2Bits (1 / x.lo)⟩

def positiveIntervalReciprocalSquare (x : PositiveRatInterval) : PositiveRatInterval :=
  ⟨ratRoundDown li2Bits (1 / x.hi ^ 2), ratRoundUp li2Bits (1 / x.lo ^ 2)⟩

def positiveIntervalScale (c : ℚ) (x : PositiveRatInterval) : PositiveRatInterval :=
  ⟨ratRoundDown li2Bits (c * x.lo), ratRoundUp li2Bits (c * x.hi)⟩

def PositiveRatInterval.Contains (i : PositiveRatInterval) (x : ℝ) : Prop :=
  (i.lo : ℝ) ≤ x ∧ x ≤ (i.hi : ℝ)

theorem ratRoundDown_cast_le (B : ℕ) (q : ℚ) :
    ((ratRoundDown B q : ℚ) : ℝ) ≤ (q : ℝ) := by
  exact_mod_cast ratRoundDown_le B q

theorem cast_le_ratRoundUp (B : ℕ) (q : ℚ) :
    (q : ℝ) ≤ ((ratRoundUp B q : ℚ) : ℝ) := by
  exact_mod_cast le_ratRoundUp B q

theorem positive_add_bounds {x y xlo xhi ylo yhi : ℝ}
    (hx : xlo ≤ x ∧ x ≤ xhi) (hy : ylo ≤ y ∧ y ≤ yhi) :
    xlo + ylo ≤ x + y ∧ x + y ≤ xhi + yhi := by
  constructor <;> linarith

theorem positive_mul_bounds {x y xlo xhi ylo yhi : ℝ}
    (hxlo : 0 ≤ xlo) (hylo : 0 ≤ ylo)
    (hx : xlo ≤ x ∧ x ≤ xhi) (hy : ylo ≤ y ∧ y ≤ yhi) :
    xlo * ylo ≤ x * y ∧ x * y ≤ xhi * yhi := by
  constructor
  · exact mul_le_mul hx.1 hy.1 hylo (hxlo.trans hx.1)
  · exact mul_le_mul hx.2 hy.2 (hylo.trans hy.1) ((hxlo.trans hx.1).trans hx.2)

theorem positive_reciprocal_bounds {x lo hi : ℝ} (hlo : 0 < lo)
    (hx : lo ≤ x ∧ x ≤ hi) :
    1 / hi ≤ 1 / x ∧ 1 / x ≤ 1 / lo := by
  have hxpos : 0 < x := hlo.trans_le hx.1
  have hhipos : 0 < hi := hxpos.trans_le hx.2
  constructor
  · exact one_div_le_one_div_of_le hxpos hx.2
  · exact one_div_le_one_div_of_le hlo hx.1

theorem reciprocal_square_bounds {x lo hi : ℝ} (hlo : 0 < lo)
    (hx : lo ≤ x ∧ x ≤ hi) :
    1 / hi ^ 2 ≤ 1 / x ^ 2 ∧ 1 / x ^ 2 ≤ 1 / lo ^ 2 := by
  have hxpos : 0 < x := hlo.trans_le hx.1
  have hhipos : 0 < hi := hxpos.trans_le hx.2
  constructor <;> apply one_div_le_one_div_of_le <;> nlinarith

theorem positiveIntervalAdd_sound {i j : PositiveRatInterval} {x y : ℝ}
    (hx : i.Contains x) (hy : j.Contains y) :
    (positiveIntervalAdd i j).Contains (x + y) := by
  have hbase := positive_add_bounds hx hy
  have hlo := ratRoundDown_cast_le li2Bits (i.lo + j.lo)
  have hhi := cast_le_ratRoundUp li2Bits (i.hi + j.hi)
  norm_num only [Rat.cast_add] at hlo hhi
  exact ⟨hlo.trans hbase.1, hbase.2.trans hhi⟩

theorem positiveIntervalMul_sound {i j : PositiveRatInterval} {x y : ℝ}
    (hi0 : 0 ≤ i.lo) (hj0 : 0 ≤ j.lo) (hx : i.Contains x) (hy : j.Contains y) :
    (positiveIntervalMul i j).Contains (x * y) := by
  have hbase := positive_mul_bounds (by exact_mod_cast hi0) (by exact_mod_cast hj0) hx hy
  have hlo := ratRoundDown_cast_le li2Bits (i.lo * j.lo)
  have hhi := cast_le_ratRoundUp li2Bits (i.hi * j.hi)
  norm_num only [Rat.cast_mul] at hlo hhi
  exact ⟨hlo.trans hbase.1, hbase.2.trans hhi⟩

theorem positiveIntervalReciprocal_sound {i : PositiveRatInterval} {x : ℝ}
    (hi0 : 0 < i.lo) (hx : i.Contains x) :
    (positiveIntervalReciprocal i).Contains (1 / x) := by
  have hbase := positive_reciprocal_bounds (by exact_mod_cast hi0) hx
  have hlo := ratRoundDown_cast_le li2Bits (1 / i.hi)
  have hhi := cast_le_ratRoundUp li2Bits (1 / i.lo)
  norm_num only [Rat.cast_div, Rat.cast_one] at hlo hhi
  exact ⟨hlo.trans hbase.1, hbase.2.trans hhi⟩

theorem positiveIntervalReciprocalSquare_sound {i : PositiveRatInterval} {x : ℝ}
    (hi0 : 0 < i.lo) (hx : i.Contains x) :
    (positiveIntervalReciprocalSquare i).Contains (1 / x ^ 2) := by
  have hbase := reciprocal_square_bounds (by exact_mod_cast hi0) hx
  have hlo := ratRoundDown_cast_le li2Bits (1 / i.hi ^ 2)
  have hhi := cast_le_ratRoundUp li2Bits (1 / i.lo ^ 2)
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_one] at hlo hhi
  exact ⟨hlo.trans hbase.1, hbase.2.trans hhi⟩

theorem positiveIntervalScale_sound {c : ℚ} {i : PositiveRatInterval} {x : ℝ}
    (hc : 0 ≤ c) (hx : i.Contains x) :
    (positiveIntervalScale c i).Contains ((c : ℝ) * x) := by
  have hbase : (c : ℝ) * (i.lo : ℝ) ≤ (c : ℝ) * x ∧
      (c : ℝ) * x ≤ (c : ℝ) * (i.hi : ℝ) :=
    ⟨mul_le_mul_of_nonneg_left hx.1 (by exact_mod_cast hc),
      mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast hc)⟩
  have hlo := ratRoundDown_cast_le li2Bits (c * i.lo)
  have hhi := cast_le_ratRoundUp li2Bits (c * i.hi)
  norm_num only [Rat.cast_mul] at hlo hhi
  exact ⟨hlo.trans hbase.1, hbase.2.trans hhi⟩

/-- Generic range-reduced log-node soundness before final dyadic rounding. -/
theorem logNode_bounds {m : ℕ} {r lo2 hi2 lor hir : ℚ} (hr : 0 < r)
    (h2 : (lo2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (hi2 : ℝ))
    (hR : (lor : ℝ) ≤ Real.log (r : ℝ) ∧ Real.log (r : ℝ) ≤ (hir : ℝ)) :
    ((m * lo2 + lor : ℚ) : ℝ) ≤ Real.log ((rangeReducedValue m r : ℚ) : ℝ) ∧
      Real.log ((rangeReducedValue m r : ℚ) : ℝ) ≤ ((m * hi2 + hir : ℚ) : ℝ) := by
  rw [log_rangeReduction_sound hr]
  norm_num only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg m)) hR.1
  · exact add_le_add (mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg m)) hR.2

/-- Generic B=128 outward-rounded log-node soundness. -/
theorem roundedLogNode_bounds {m : ℕ} {r lo2 hi2 lor hir : ℚ} (hr : 0 < r)
    (h2 : (lo2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (hi2 : ℝ))
    (hR : (lor : ℝ) ≤ Real.log (r : ℝ) ∧ Real.log (r : ℝ) ≤ (hir : ℝ)) :
    ((ratRoundDown li2Bits (m * lo2 + lor) : ℚ) : ℝ) ≤
        Real.log ((rangeReducedValue m r : ℚ) : ℝ) ∧
      Real.log ((rangeReducedValue m r : ℚ) : ℝ) ≤
        ((ratRoundUp li2Bits (m * hi2 + hir) : ℚ) : ℝ) := by
  have h := logNode_bounds (m := m) hr h2 hR
  have hlo := ratRoundDown_le li2Bits (m * lo2 + lor)
  have hhi := le_ratRoundUp li2Bits (m * hi2 + hir)
  have hlor : ((ratRoundDown li2Bits (m * lo2 + lor) : ℚ) : ℝ) ≤
      ((m * lo2 + lor : ℚ) : ℝ) := by exact_mod_cast hlo
  have hhir : ((m * hi2 + hir : ℚ) : ℝ) ≤
      ((ratRoundUp li2Bits (m * hi2 + hir) : ℚ) : ℝ) := by exact_mod_cast hhi
  exact ⟨hlor.trans h.1, h.2.trans hhir⟩

/-- Correct reciprocal direction from a positive log interval to the integrand. -/
theorem integrand_bounds_of_log_bounds {t lo hi : ℝ} (hlo : 0 < lo)
    (hlog : lo ≤ Real.log t ∧ Real.log t ≤ hi) :
    1 / hi ^ 2 ≤ li2Integrand t ∧ li2Integrand t ≤ 1 / lo ^ 2 := by
  simpa [li2Integrand] using reciprocal_square_bounds hlo hlog

/-- Generic B=128 integrand-node soundness from rational log endpoints. -/
theorem roundedIntegrandNode_bounds {t : ℝ} {lo hi : ℚ} (hlo : 0 < lo)
    (hlog : (lo : ℝ) ≤ Real.log t ∧ Real.log t ≤ (hi : ℝ)) :
    ((ratRoundDown li2Bits (1 / hi ^ 2) : ℚ) : ℝ) ≤ li2Integrand t ∧
      li2Integrand t ≤ ((ratRoundUp li2Bits (1 / lo ^ 2) : ℚ) : ℝ) := by
  have hbase := integrand_bounds_of_log_bounds (by exact_mod_cast hlo) hlog
  have hloRound := ratRoundDown_le li2Bits (1 / hi ^ 2)
  have hhiRound := le_ratRoundUp li2Bits (1 / lo ^ 2)
  have hlor : ((ratRoundDown li2Bits (1 / hi ^ 2) : ℚ) : ℝ) ≤
      (((1 / hi ^ 2 : ℚ) : ℚ) : ℝ) := by exact_mod_cast hloRound
  have hhir : (((1 / lo ^ 2 : ℚ) : ℚ) : ℝ) ≤
      ((ratRoundUp li2Bits (1 / lo ^ 2) : ℚ) : ℝ) := by exact_mod_cast hhiRound
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_one] at hlor hhir
  exact ⟨hlor.trans hbase.1, hbase.2.trans hhir⟩

/-! ### Concrete first `h = 1/8` cell -/

/-- A natural numerator interpreted at the fixed `2^128` scale. -/
def dyadic128 (n : ℕ) : ℚ := n / 2 ^ li2Bits

def log2SeriesLo : ℚ := logLowerRat logSeriesTerms (1 / 3)
def log2SeriesHi : ℚ := logUpperRat logSeriesTerms (1 / 3)

theorem log2_series_bounds :
    (log2SeriesLo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2SeriesHi : ℝ) := by
  have h := log_ratio_bounds (n := logSeriesTerms) (r := (2 : ℚ))
    (by norm_num) (by norm_num)
  norm_num [log2SeriesLo, log2SeriesHi] at h ⊢
  exact h

def firstLeftLogLo : ℚ := dyadic128 235865763225509607047989103137087341383
def firstLeftLogHi : ℚ := dyadic128 235865763225610010370755544275304402234
def firstMidLogLo : ℚ := dyadic128 246336816070715761716888843693583196918
def firstMidLogHi : ℚ := dyadic128 246336816070816165039655284831800257769
def firstRightLogLo : ℚ := dyadic128 256495253030892819029830985862630226912
def firstRightLogHi : ℚ := dyadic128 256495253030993222352597427000847287763

theorem firstLeft_range_reduction : rangeReducedValue 1 1 = 2 := by
  norm_num [rangeReducedValue]

theorem firstMid_range_reduction : rangeReducedValue 1 (33 / 32) = 33 / 16 := by
  norm_num [rangeReducedValue]

theorem firstRight_range_reduction : rangeReducedValue 1 (17 / 16) = 17 / 8 := by
  norm_num [rangeReducedValue]

private theorem concrete_log_bound
    (r target lo hi : ℚ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (htarget : rangeReducedValue 1 r = target)
    (hlo : ratRoundDown li2Bits
        (log2SeriesLo + logLowerRat logSeriesTerms ((r - 1) / (r + 1))) = lo)
    (hhi : ratRoundUp li2Bits
        (log2SeriesHi + logUpperRat logSeriesTerms ((r - 1) / (r + 1))) = hi) :
    (lo : ℝ) ≤ Real.log (target : ℝ) ∧ Real.log (target : ℝ) ≤ (hi : ℝ) := by
  have hrb := log_ratio_bounds (n := logSeriesTerms) hr1 hr2
  have h := roundedLogNode_bounds (m := 1) (r := r)
    (lo2 := log2SeriesLo) (hi2 := log2SeriesHi)
    (lor := logLowerRat logSeriesTerms ((r - 1) / (r + 1)))
    (hir := logUpperRat logSeriesTerms ((r - 1) / (r + 1)))
    (by linarith) log2_series_bounds hrb
  norm_num only [Nat.cast_one, one_mul] at h
  rw [hlo, hhi, htarget] at h
  exact h

/-- The left node `2` checked through range reduction, 13 series terms, and B=128 rounding. -/
theorem firstLeft_log_bounds :
    (firstLeftLogLo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (firstLeftLogHi : ℝ) := by
  have h := concrete_log_bound (r := 1) (target := 2) (lo := firstLeftLogLo)
    (hi := firstLeftLogHi) (by norm_num) (by norm_num) firstLeft_range_reduction
    (by norm_num [firstLeftLogLo, dyadic128, log2SeriesLo, logSeriesTerms,
      logLowerRat, logSeriesRat, li2Bits, ratRoundDown, ratDyadicScale])
    (by norm_num [firstLeftLogHi, dyadic128, log2SeriesHi, logSeriesTerms,
      logUpperRat, logLowerRat, logSeriesRat, logRemainderRat, li2Bits,
      ratRoundUp, ratDyadicScale])
  norm_num at h ⊢
  exact h

/-- The midpoint `33/16` checked through its exact reduced ratio `33/32`. -/
theorem firstMid_log_bounds :
    (firstMidLogLo : ℝ) ≤ Real.log ((33 : ℝ) / 16) ∧
      Real.log ((33 : ℝ) / 16) ≤ (firstMidLogHi : ℝ) := by
  have h := concrete_log_bound (r := 33 / 32) (target := 33 / 16) (lo := firstMidLogLo)
    (hi := firstMidLogHi) (by norm_num) (by norm_num) firstMid_range_reduction
    (by norm_num [firstMidLogLo, dyadic128, log2SeriesLo, logSeriesTerms,
      logLowerRat, logSeriesRat, li2Bits, ratRoundDown, ratDyadicScale])
    (by norm_num [firstMidLogHi, dyadic128, log2SeriesHi, logSeriesTerms,
      logUpperRat, logLowerRat, logSeriesRat, logRemainderRat, li2Bits,
      ratRoundUp, ratDyadicScale])
  norm_num at h ⊢
  exact h

/-- The right node `17/8` checked through its exact reduced ratio `17/16`. -/
theorem firstRight_log_bounds :
    (firstRightLogLo : ℝ) ≤ Real.log ((17 : ℝ) / 8) ∧
      Real.log ((17 : ℝ) / 8) ≤ (firstRightLogHi : ℝ) := by
  have h := concrete_log_bound (r := 17 / 16) (target := 17 / 8) (lo := firstRightLogLo)
    (hi := firstRightLogHi) (by norm_num) (by norm_num) firstRight_range_reduction
    (by norm_num [firstRightLogLo, dyadic128, log2SeriesLo, logSeriesTerms,
      logLowerRat, logSeriesRat, li2Bits, ratRoundDown, ratDyadicScale])
    (by norm_num [firstRightLogHi, dyadic128, log2SeriesHi, logSeriesTerms,
      logUpperRat, logLowerRat, logSeriesRat, logRemainderRat, li2Bits,
      ratRoundUp, ratDyadicScale])
  norm_num at h ⊢
  exact h

/-- Named exact B=128 lower and upper bounds for `Real.log 2`. -/
theorem log2_dyadic_bounds :
    (dyadic128 235865763225509607047989103137087341383 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (dyadic128 235865763225610010370755544275304402234 : ℝ) :=
  firstLeft_log_bounds

def firstLeftIntegrandLo : ℚ := dyadic128 708253163291829196718835574787872350950
def firstLeftIntegrandHi : ℚ := dyadic128 708253163292432175039910252341317279324
def firstMidIntegrandLo : ℚ := dyadic128 649321356583779484518375980554782327275
def firstMidIntegrandHi : ℚ := dyadic128 649321356584308792502331758473140805099
def firstRightIntegrandLo : ℚ := dyadic128 598907388624606834872394775657192165782
def firstRightIntegrandHi : ℚ := dyadic128 598907388625075711322440048887400710083

private theorem concrete_integrand_bound (t lo hi logLo logHi : ℚ)
    (hlogLo : 0 < logLo)
    (hlog : (logLo : ℝ) ≤ Real.log (t : ℝ) ∧ Real.log (t : ℝ) ≤ (logHi : ℝ))
    (hlo : ratRoundDown li2Bits (1 / logHi ^ 2) = lo)
    (hhi : ratRoundUp li2Bits (1 / logLo ^ 2) = hi) :
    (lo : ℝ) ≤ li2Integrand (t : ℝ) ∧ li2Integrand (t : ℝ) ≤ (hi : ℝ) := by
  have h := roundedIntegrandNode_bounds (t := (t : ℝ)) hlogLo hlog
  rw [hlo, hhi] at h
  exact h

theorem firstLeft_integrand_bounds :
    (firstLeftIntegrandLo : ℝ) ≤ li2Integrand 2 ∧
      li2Integrand 2 ≤ (firstLeftIntegrandHi : ℝ) := by
  have h := concrete_integrand_bound (t := 2) (lo := firstLeftIntegrandLo)
    (hi := firstLeftIntegrandHi) (logLo := firstLeftLogLo) (logHi := firstLeftLogHi)
    (by norm_num [firstLeftLogLo, dyadic128, li2Bits]) firstLeft_log_bounds
    (by norm_num [firstLeftIntegrandLo, firstLeftLogHi, dyadic128, li2Bits,
      ratRoundDown, ratDyadicScale])
    (by norm_num [firstLeftIntegrandHi, firstLeftLogLo, dyadic128, li2Bits,
      ratRoundUp, ratDyadicScale])
  norm_num at h ⊢
  exact h

theorem firstMid_integrand_bounds :
    (firstMidIntegrandLo : ℝ) ≤ li2Integrand ((33 : ℝ) / 16) ∧
      li2Integrand ((33 : ℝ) / 16) ≤ (firstMidIntegrandHi : ℝ) := by
  have h := concrete_integrand_bound (t := 33 / 16) (lo := firstMidIntegrandLo)
    (hi := firstMidIntegrandHi) (logLo := firstMidLogLo) (logHi := firstMidLogHi)
    (by norm_num [firstMidLogLo, dyadic128, li2Bits]) (by
      have hlog := firstMid_log_bounds
      norm_num at hlog ⊢
      exact hlog)
    (by norm_num [firstMidIntegrandLo, firstMidLogHi, dyadic128, li2Bits,
      ratRoundDown, ratDyadicScale])
    (by norm_num [firstMidIntegrandHi, firstMidLogLo, dyadic128, li2Bits,
      ratRoundUp, ratDyadicScale])
  norm_num at h ⊢
  exact h

theorem firstRight_integrand_bounds :
    (firstRightIntegrandLo : ℝ) ≤ li2Integrand ((17 : ℝ) / 8) ∧
      li2Integrand ((17 : ℝ) / 8) ≤ (firstRightIntegrandHi : ℝ) := by
  have h := concrete_integrand_bound (t := 17 / 8) (lo := firstRightIntegrandLo)
    (hi := firstRightIntegrandHi) (logLo := firstRightLogLo) (logHi := firstRightLogHi)
    (by norm_num [firstRightLogLo, dyadic128, li2Bits]) (by
      have hlog := firstRight_log_bounds
      norm_num at hlog ⊢
      exact hlog)
    (by norm_num [firstRightIntegrandLo, firstRightLogHi, dyadic128, li2Bits,
      ratRoundDown, ratDyadicScale])
    (by norm_num [firstRightIntegrandHi, firstRightLogLo, dyadic128, li2Bits,
      ratRoundUp, ratDyadicScale])
  norm_num at h ⊢
  exact h

def firstCellLo : ℚ := dyadic128 81165169572972435564796997569347790909
def firstCellHi : ℚ := dyadic128 81697534494844242897646893826794874338

/-- Complete checked enclosure for the first future scanner cell `[2, 17/8]`. -/
theorem firstCell_integral_enclosure :
    (firstCellLo : ℝ) ≤ ∫ t in (2 : ℝ)..(17 / 8), li2Integrand t ∧
      (∫ t in (2 : ℝ)..(17 / 8), li2Integrand t) ≤ (firstCellHi : ℝ) := by
  have hcell := li2Integrand_oneCell_enclosure (a := (2 : ℝ)) (b := 17 / 8)
    (by norm_num) (by norm_num)
  norm_num at hcell
  have hloNumeric : (firstCellLo : ℝ) ≤ (1 / 8 : ℝ) * (firstMidIntegrandLo : ℝ) := by
    norm_num [firstCellLo, firstMidIntegrandLo, dyadic128, li2Bits]
  have hhiNumeric : (1 / 16 : ℝ) *
      ((firstLeftIntegrandHi : ℝ) + firstRightIntegrandHi) ≤ (firstCellHi : ℝ) := by
    norm_num [firstCellHi, firstLeftIntegrandHi, firstRightIntegrandHi,
      dyadic128, li2Bits]
  constructor
  · calc
      (firstCellLo : ℝ) ≤ (1 / 8 : ℝ) * (firstMidIntegrandLo : ℝ) := hloNumeric
      _ ≤ (1 / 8 : ℝ) * li2Integrand (33 / 16) := by
        gcongr
        exact firstMid_integrand_bounds.1
      _ ≤ ∫ t in (2 : ℝ)..(17 / 8), li2Integrand t := hcell.1
  · calc
      (∫ t in (2 : ℝ)..(17 / 8), li2Integrand t) ≤
          (1 / 16 : ℝ) * (li2Integrand 2 + li2Integrand (17 / 8)) := hcell.2
      _ ≤ (1 / 16 : ℝ) *
          ((firstLeftIntegrandHi : ℝ) + firstRightIntegrandHi) := by
        gcongr
        · exact firstLeft_integrand_bounds.2
        · exact firstRight_integrand_bounds.2
      _ ≤ (firstCellHi : ℝ) := hhiNumeric

end Gap8
