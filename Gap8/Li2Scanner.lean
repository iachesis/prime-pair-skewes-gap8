import Gap8.Li2Certificate
import Gap8.FinitePrefix
import Gap8.Generated.Li2SnapshotData
import Mathlib.Data.Nat.Log

namespace Gap8

open MeasureTheory Set
open scoped Interval

/-- The fixed mesh denominator: `h = 1 / 8`. -/
def meshDen : ℕ := 8

/-- The common exact grid denominator for left, midpoint, and right nodes. -/
def meshHalfDen : ℕ := 16

/-- The inclusive lower endpoint of the complete scanner. -/
def scannerStart : ℕ := 2

/-- The inclusive upper endpoint of the complete scanner. -/
def scannerEnd : ℕ := 42743

/-- The exact number of `1/8` cells from `2` to `42743`. -/
def scannerCellCount : ℕ := meshDen * (scannerEnd - scannerStart)

theorem scannerCellCount_eq_341928 : scannerCellCount = 341928 := by
  norm_num [scannerCellCount, meshDen, scannerEnd, scannerStart]

/-- The exact rational interpretation of a numerator at denominator `16`. -/
def scannerGridValue (n : ℕ) : ℚ := n / meshHalfDen

def scannerLeftNum (i : ℕ) : ℕ := 32 + 2 * i
def scannerMidNum (i : ℕ) : ℕ := 33 + 2 * i
def scannerRightNum (i : ℕ) : ℕ := 34 + 2 * i

def scannerLeft (i : ℕ) : ℚ := scannerGridValue (scannerLeftNum i)
def scannerMid (i : ℕ) : ℚ := scannerGridValue (scannerMidNum i)
def scannerRight (i : ℕ) : ℚ := scannerGridValue (scannerRightNum i)

theorem scannerLeft_eq_two_add (i : ℕ) :
    scannerLeft i = 2 + i / meshDen := by
  norm_num [scannerLeft, scannerGridValue, scannerLeftNum, meshHalfDen, meshDen]
  ring

theorem scannerLeft_two_le (i : ℕ) : (2 : ℚ) ≤ scannerLeft i := by
  rw [scannerLeft_eq_two_add]
  exact le_add_of_nonneg_right (by positivity)

theorem scannerLeft_le_right (i : ℕ) : scannerLeft i ≤ scannerRight i := by
  unfold scannerLeft scannerRight scannerGridValue scannerLeftNum scannerRightNum meshHalfDen
  norm_num
  linarith

theorem scannerRight_sub_left (i : ℕ) : scannerRight i - scannerLeft i = 1 / meshDen := by
  norm_num [scannerLeft, scannerRight, scannerGridValue, scannerLeftNum,
    scannerRightNum, meshHalfDen, meshDen]
  ring

theorem scannerMid_eq_average (i : ℕ) :
    scannerMid i = (scannerLeft i + scannerRight i) / 2 := by
  norm_num [scannerLeft, scannerMid, scannerRight, scannerGridValue,
    scannerLeftNum, scannerMidNum, scannerRightNum, meshHalfDen]
  ring

theorem scannerRight_eq_nextLeft (i : ℕ) : scannerRight i = scannerLeft (i + 1) := by
  norm_num [scannerLeft, scannerRight, scannerGridValue, scannerLeftNum,
    scannerRightNum, meshHalfDen]
  ring

theorem scannerEndpoint_eq (k : ℕ) : scannerLeft k = 2 + k / meshDen :=
  scannerLeft_eq_two_add k

theorem scannerEndpoint_final : scannerLeft scannerCellCount = scannerEnd := by
  norm_num [scannerLeft_eq_two_add, scannerCellCount, meshDen, scannerEnd, scannerStart]

/-- The exact positive scanner-node rational associated to a numerator. -/
def scannerNode (n : ℕ) : ℚ := scannerGridValue n

/-- Executable base-two exponent for the denominator-16 scanner representation. -/
def scannerReductionM (n : ℕ) : ℕ := n.log2 - 4

/-- Executable reduced mantissa.  It has denominator the exact power of two `2^log2 n`. -/
def scannerReductionR (n : ℕ) : ℚ := n / 2 ^ n.log2

/-- An executable range-reduction result; proof obligations are supplied by its soundness theorem. -/
structure ExecutableScannerReduction where
  m : ℕ
  r : ℚ
deriving DecidableEq, Repr

def scannerReduce (n : ℕ) : ExecutableScannerReduction :=
  ⟨scannerReductionM n, scannerReductionR n⟩

theorem scannerReductionM_add_four {n : ℕ} (hn : 32 ≤ n) :
    scannerReductionM n + 4 = n.log2 := by
  have hpow : 2 ^ 5 ≤ n := by norm_num at hn ⊢; exact hn
  have hlog : 5 ≤ n.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le Nat.one_lt_two hpow
  simp only [scannerReductionM]
  omega

theorem scannerReductionR_one_le {n : ℕ} (hn : 32 ≤ n) :
    (1 : ℚ) ≤ scannerReductionR n := by
  have hn0 : n ≠ 0 := by omega
  have hpow : 2 ^ n.log2 ≤ n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hn0
  rw [scannerReductionR]
  have hpow' : (2 : ℚ) ^ n.log2 ≤ n := by exact_mod_cast hpow
  apply (le_div_iff₀ (by positivity)).mpr
  simpa using hpow'

theorem scannerReductionR_lt_two {n : ℕ} (_hn : 32 ≤ n) :
    scannerReductionR n < 2 := by
  have hpow : n < 2 ^ (n.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    simpa [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self Nat.one_lt_two n
  rw [scannerReductionR]
  have hpow' : (n : ℚ) < (2 : ℚ) ^ (n.log2 + 1) := by exact_mod_cast hpow
  apply (div_lt_iff₀ (by positivity)).mpr
  norm_num
  simpa [pow_succ, mul_comm] using hpow'

theorem scannerReduce_value {n : ℕ} (hn : 32 ≤ n) :
    rangeReducedValue (scannerReduce n).m (scannerReduce n).r = scannerNode n := by
  have hm := scannerReductionM_add_four hn
  simp only [scannerReduce, scannerReductionM, scannerReductionR, scannerNode,
    scannerGridValue, rangeReducedValue]
  rw [← hm, pow_add]
  norm_num [meshHalfDen]
  field_simp

theorem scannerReduce_one_le {n : ℕ} (hn : 32 ≤ n) : 1 ≤ (scannerReduce n).r :=
  scannerReductionR_one_le hn

theorem scannerReduce_lt_two {n : ℕ} (hn : 32 ≤ n) : (scannerReduce n).r < 2 :=
  scannerReductionR_lt_two hn

theorem scannerReduce_log_sound {n : ℕ} (hn : 32 ≤ n) :
    Real.log ((scannerNode n : ℚ) : ℝ) =
      ((scannerReduce n).m : ℝ) * Real.log 2 + Real.log ((scannerReduce n).r : ℝ) := by
  rw [← scannerReduce_value hn]
  exact log_rangeReduction_sound (lt_of_lt_of_le zero_lt_one (scannerReduce_one_le hn))

theorem scannerNode_ge_two {n : ℕ} (hn : 32 ≤ n) : (2 : ℚ) ≤ scannerNode n := by
  unfold scannerNode scannerGridValue meshHalfDen
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 16)).mpr
  norm_num
  exact_mod_cast hn

/-- The exact lower logarithm expression before the fixed B=128 outward rounding. -/
def scannerLogLowerRaw (n : ℕ) : ℚ :=
  (scannerReduce n).m * log2SeriesLo +
    logLowerRat logSeriesTerms (((scannerReduce n).r - 1) / ((scannerReduce n).r + 1))

/-- The exact upper logarithm expression before the fixed B=128 outward rounding. -/
def scannerLogUpperRaw (n : ℕ) : ℚ :=
  (scannerReduce n).m * log2SeriesHi +
    logUpperRat logSeriesTerms (((scannerReduce n).r - 1) / ((scannerReduce n).r + 1))

def scannerLogInterval (n : ℕ) : PositiveRatInterval :=
  ⟨ratRoundDown li2Bits (scannerLogLowerRaw n),
    ratRoundUp li2Bits (scannerLogUpperRaw n)⟩

theorem scannerLogInterval_bounds {n : ℕ} (hn : 32 ≤ n) :
    (scannerLogInterval n).Contains (Real.log ((scannerNode n : ℚ) : ℝ)) := by
  have hr1 := scannerReduce_one_le hn
  have hr2 : (scannerReduce n).r ≤ 2 := (scannerReduce_lt_two hn).le
  have hrb := log_ratio_bounds (n := logSeriesTerms) hr1 hr2
  have h := roundedLogNode_bounds (m := (scannerReduce n).m) (r := (scannerReduce n).r)
    (lo2 := log2SeriesLo) (hi2 := log2SeriesHi)
    (lor := logLowerRat logSeriesTerms (((scannerReduce n).r - 1) / ((scannerReduce n).r + 1)))
    (hir := logUpperRat logSeriesTerms (((scannerReduce n).r - 1) / ((scannerReduce n).r + 1)))
    (lt_of_lt_of_le zero_lt_one hr1) log2_series_bounds hrb
  simpa only [scannerLogInterval, scannerLogLowerRaw, scannerLogUpperRaw,
    PositiveRatInterval.Contains, scannerReduce] using
    (by rw [scannerReduce_value hn] at h; exact h)

theorem scannerLogInterval_lo_pos {n : ℕ} (hn : 32 ≤ n) : 0 < (scannerLogInterval n).lo := by
  have hm : 1 ≤ (scannerReduce n).m := by
    have hlog : 5 ≤ n.log2 := by
      rw [Nat.log2_eq_log_two]
      apply Nat.le_log_of_pow_le Nat.one_lt_two
      norm_num at hn ⊢
      exact hn
    simp only [scannerReduce, scannerReductionM]
    omega
  have hz : 0 ≤ ((scannerReduce n).r - 1) / ((scannerReduce n).r + 1) :=
    atanhRatio_nonneg (scannerReduce_one_le hn)
  have hseries : 0 ≤
      logLowerRat logSeriesTerms (((scannerReduce n).r - 1) / ((scannerReduce n).r + 1)) := by
    unfold logLowerRat logSeriesRat
    apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro j _
      exact div_nonneg (pow_nonneg hz _) (by positivity)
  have hlog2 : 0 < log2SeriesLo := by
    norm_num [log2SeriesLo, logLowerRat, logSeriesRat, logSeriesTerms]
  have hraw : log2SeriesLo ≤ scannerLogLowerRaw n := by
    unfold scannerLogLowerRaw
    have hm' : (1 : ℚ) ≤ (scannerReduce n).m := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_right hm' hlog2.le]
  change 0 < ratRoundDown li2Bits (scannerLogLowerRaw n)
  unfold ratRoundDown
  apply div_pos
  · have hfloor : 0 < ⌊scannerLogLowerRaw n * ratDyadicScale li2Bits⌋ :=
      Int.floor_pos.mpr (by
      calc
        (1 : ℚ) ≤ log2SeriesLo * ratDyadicScale li2Bits := by
          norm_num [log2SeriesLo, logLowerRat, logSeriesRat, logSeriesTerms,
            ratDyadicScale, li2Bits]
        _ ≤ scannerLogLowerRaw n * ratDyadicScale li2Bits := by
          exact mul_le_mul_of_nonneg_right hraw (ratDyadicScale_pos li2Bits).le)
    exact_mod_cast hfloor
  · exact ratDyadicScale_pos li2Bits

/-- Executable B=128 enclosure of `1 / log(node)^2` for every scanner node. -/
def scannerIntegrandInterval (n : ℕ) : PositiveRatInterval :=
  let logI := scannerLogInterval n
  ⟨ratRoundDown li2Bits (1 / logI.hi ^ 2),
    ratRoundUp li2Bits (1 / logI.lo ^ 2)⟩

theorem scannerIntegrandInterval_bounds {n : ℕ} (hn : 32 ≤ n) :
    (scannerIntegrandInterval n).Contains (li2Integrand ((scannerNode n : ℚ) : ℝ)) := by
  unfold scannerIntegrandInterval
  exact roundedIntegrandNode_bounds (scannerLogInterval_lo_pos hn)
    (scannerLogInterval_bounds hn)

/-- Deterministic B=128 interval for a scanner cell, using midpoint lower and trapezoid upper. -/
def scannerCellInterval (i : ℕ) : PositiveRatInterval :=
  let leftI := scannerIntegrandInterval (scannerLeftNum i)
  let midI := scannerIntegrandInterval (scannerMidNum i)
  let rightI := scannerIntegrandInterval (scannerRightNum i)
  ⟨ratRoundDown li2Bits ((1 / 8 : ℚ) * midI.lo),
    ratRoundUp li2Bits ((1 / 16 : ℚ) * (leftI.hi + rightI.hi))⟩

theorem scannerLeftNum_ge_32 (i : ℕ) : 32 ≤ scannerLeftNum i := by
  unfold scannerLeftNum
  omega

theorem scannerMidNum_ge_32 (i : ℕ) : 32 ≤ scannerMidNum i := by
  unfold scannerMidNum
  omega

theorem scannerRightNum_ge_32 (i : ℕ) : 32 ≤ scannerRightNum i := by
  unfold scannerRightNum
  omega

theorem scannerCellInterval_bounds (i : ℕ) :
    (scannerCellInterval i).Contains
      (∫ t in ((scannerLeft i : ℚ) : ℝ)..((scannerRight i : ℚ) : ℝ), li2Integrand t) := by
  have hleft := scannerIntegrandInterval_bounds (scannerLeftNum_ge_32 i)
  have hmid := scannerIntegrandInterval_bounds (scannerMidNum_ge_32 i)
  have hright := scannerIntegrandInterval_bounds (scannerRightNum_ge_32 i)
  have hcell := li2Integrand_oneCell_enclosure
    (a := ((scannerLeft i : ℚ) : ℝ)) (b := ((scannerRight i : ℚ) : ℝ))
    (by exact_mod_cast scannerLeft_two_le i)
    (by exact_mod_cast scannerLeft_le_right i)
  have hwidth : ((scannerRight i : ℚ) : ℝ) - ((scannerLeft i : ℚ) : ℝ) =
      (1 / meshDen : ℚ) := by
    exact_mod_cast scannerRight_sub_left i
  have hmidpoint : (((scannerLeft i : ℚ) : ℝ) + ((scannerRight i : ℚ) : ℝ)) / 2 =
      ((scannerMid i : ℚ) : ℝ) := by
    exact_mod_cast (scannerMid_eq_average i).symm
  rw [hwidth, hmidpoint] at hcell
  unfold scannerCellInterval
  dsimp only
  constructor
  · calc
      ((ratRoundDown li2Bits
          ((1 / 8 : ℚ) * (scannerIntegrandInterval (scannerMidNum i)).lo) : ℚ) : ℝ) ≤
          ((1 / 8 : ℚ) : ℝ) *
            ((scannerIntegrandInterval (scannerMidNum i)).lo : ℚ) :=
        by
          have h := ratRoundDown_cast_le li2Bits
            ((1 / 8 : ℚ) * (scannerIntegrandInterval (scannerMidNum i)).lo)
          norm_num at h ⊢
          exact h
      _ ≤ ((1 / 8 : ℚ) : ℝ) *
          li2Integrand ((scannerMid i : ℚ) : ℝ) := by
        gcongr
        exact hmid.1
      _ ≤ ∫ t in ((scannerLeft i : ℚ) : ℝ)..((scannerRight i : ℚ) : ℝ), li2Integrand t :=
        hcell.1
  · calc
      (∫ t in ((scannerLeft i : ℚ) : ℝ)..((scannerRight i : ℚ) : ℝ), li2Integrand t) ≤
          ((1 / 16 : ℚ) : ℝ) *
            (li2Integrand ((scannerLeft i : ℚ) : ℝ) +
              li2Integrand ((scannerRight i : ℚ) : ℝ)) := by
        convert hcell.2 using 1 <;> norm_num [meshDen]
      _ ≤ ((1 / 16 : ℚ) : ℝ) *
          ((scannerIntegrandInterval (scannerLeftNum i)).hi +
            (scannerIntegrandInterval (scannerRightNum i)).hi) := by
        gcongr
        · exact hleft.2
        · exact hright.2
      _ ≤ ((ratRoundUp li2Bits
          ((1 / 16 : ℚ) *
            ((scannerIntegrandInterval (scannerLeftNum i)).hi +
              (scannerIntegrandInterval (scannerRightNum i)).hi)) : ℚ) : ℝ) :=
        by
          have h := cast_le_ratRoundUp li2Bits
            ((1 / 16 : ℚ) *
              ((scannerIntegrandInterval (scannerLeftNum i)).hi +
                (scannerIntegrandInterval (scannerRightNum i)).hi))
          norm_num at h ⊢
          exact h

/-- The exact zero-length initial cumulative interval at the common B=128 scale. -/
def scannerInitial : PositiveRatInterval := ⟨0, 0⟩

/-- One deterministic cumulative update. -/
def scannerStep (state : PositiveRatInterval) (i : ℕ) : PositiveRatInterval :=
  positiveIntervalAdd state (scannerCellInterval i)

/-- Cumulative interval after exactly `k` cells; this is the semantic reference fold. -/
def scannerPrefix (k : ℕ) : PositiveRatInterval :=
  (List.range k).foldl scannerStep scannerInitial

theorem scannerPrefix_zero : scannerPrefix 0 = scannerInitial := by rfl

theorem scannerPrefix_succ (k : ℕ) :
    scannerPrefix (k + 1) = scannerStep (scannerPrefix k) k := by
  unfold scannerPrefix
  rw [List.range_succ, List.foldl_append]
  rfl

theorem scannerPrefix_sound (k : ℕ) :
    (scannerPrefix k).Contains
      (∫ t in (2 : ℝ)..((scannerLeft k : ℚ) : ℝ), li2Integrand t) := by
  induction k with
  | zero =>
      simp only [scannerPrefix_zero, scannerInitial, PositiveRatInterval.Contains]
      norm_num only [Rat.cast_zero]
      change (0 : ℝ) ≤ ∫ t in (2 : ℝ)..((scannerLeft 0 : ℚ) : ℝ), li2Integrand t ∧
        (∫ t in (2 : ℝ)..((scannerLeft 0 : ℚ) : ℝ), li2Integrand t) ≤ 0
      norm_num [scannerLeft_eq_two_add, li2_two]
  | succ k ih =>
      rw [scannerPrefix_succ]
      have hcell := scannerCellInterval_bounds k
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (li2Integrand_intervalIntegrable (a := (2 : ℝ)) (b := ((scannerLeft k : ℚ) : ℝ))
          (by norm_num)
          (by exact_mod_cast scannerLeft_two_le k))
        (li2Integrand_intervalIntegrable (a := ((scannerLeft k : ℚ) : ℝ))
          (b := ((scannerRight k : ℚ) : ℝ)) (by exact_mod_cast scannerLeft_two_le k)
          (by exact_mod_cast scannerLeft_le_right k))
      rw [← scannerRight_eq_nextLeft k]
      rw [← hadd]
      exact positiveIntervalAdd_sound ih hcell

/-! ### Cached `Nat.fold` segment scanner -/

/-- Small proof-free runtime state for the scanner: cumulative interval and cached left node. -/
structure CachedScannerState where
  cumulative : PositiveRatInterval
  leftNode : PositiveRatInterval
deriving DecidableEq, Repr

/-- Cell contribution using a cached left node; only midpoint and new right nodes are evaluated. -/
def cachedCellInterval (leftNode : PositiveRatInterval) (i : ℕ) : PositiveRatInterval :=
  let midI := scannerIntegrandInterval (scannerMidNum i)
  let rightI := scannerIntegrandInterval (scannerRightNum i)
  ⟨ratRoundDown li2Bits ((1 / 8 : ℚ) * midI.lo),
    ratRoundUp li2Bits ((1 / 16 : ℚ) * (leftNode.hi + rightI.hi))⟩

theorem cachedCellInterval_bounds {leftNode : PositiveRatInterval} {i : ℕ}
    (hleft : leftNode.Contains (li2Integrand ((scannerLeft i : ℚ) : ℝ))) :
    (cachedCellInterval leftNode i).Contains
      (∫ t in ((scannerLeft i : ℚ) : ℝ)..((scannerRight i : ℚ) : ℝ), li2Integrand t) := by
  have hmid := scannerIntegrandInterval_bounds (scannerMidNum_ge_32 i)
  have hright := scannerIntegrandInterval_bounds (scannerRightNum_ge_32 i)
  have hcell := li2Integrand_oneCell_enclosure
    (a := ((scannerLeft i : ℚ) : ℝ)) (b := ((scannerRight i : ℚ) : ℝ))
    (by exact_mod_cast scannerLeft_two_le i)
    (by exact_mod_cast scannerLeft_le_right i)
  have hwidth : ((scannerRight i : ℚ) : ℝ) - ((scannerLeft i : ℚ) : ℝ) =
      (1 / meshDen : ℚ) := by exact_mod_cast scannerRight_sub_left i
  have hmidpoint : (((scannerLeft i : ℚ) : ℝ) + ((scannerRight i : ℚ) : ℝ)) / 2 =
      ((scannerMid i : ℚ) : ℝ) := by exact_mod_cast (scannerMid_eq_average i).symm
  rw [hwidth, hmidpoint] at hcell
  unfold cachedCellInterval
  dsimp only
  constructor
  · calc
      ((ratRoundDown li2Bits
          ((1 / 8 : ℚ) * (scannerIntegrandInterval (scannerMidNum i)).lo) : ℚ) : ℝ) ≤
          ((1 / 8 : ℚ) : ℝ) *
            ((scannerIntegrandInterval (scannerMidNum i)).lo : ℚ) := by
        have h := ratRoundDown_cast_le li2Bits
          ((1 / 8 : ℚ) * (scannerIntegrandInterval (scannerMidNum i)).lo)
        norm_num at h ⊢
        exact h
      _ ≤ ((1 / 8 : ℚ) : ℝ) * li2Integrand ((scannerMid i : ℚ) : ℝ) := by
        gcongr
        exact hmid.1
      _ ≤ ∫ t in ((scannerLeft i : ℚ) : ℝ)..((scannerRight i : ℚ) : ℝ), li2Integrand t :=
        hcell.1
  · calc
      (∫ t in ((scannerLeft i : ℚ) : ℝ)..((scannerRight i : ℚ) : ℝ), li2Integrand t) ≤
          ((1 / 16 : ℚ) : ℝ) *
            (li2Integrand ((scannerLeft i : ℚ) : ℝ) +
              li2Integrand ((scannerRight i : ℚ) : ℝ)) := by
        convert hcell.2 using 1 <;> norm_num [meshDen]
      _ ≤ ((1 / 16 : ℚ) : ℝ) * (leftNode.hi +
          (scannerIntegrandInterval (scannerRightNum i)).hi) := by
        gcongr
        · exact hleft.2
        · exact hright.2
      _ ≤ ((ratRoundUp li2Bits ((1 / 16 : ℚ) * (leftNode.hi +
          (scannerIntegrandInterval (scannerRightNum i)).hi)) : ℚ) : ℝ) := by
        have h := cast_le_ratRoundUp li2Bits ((1 / 16 : ℚ) * (leftNode.hi +
          (scannerIntegrandInterval (scannerRightNum i)).hi))
        norm_num at h ⊢
        exact h

/-- One cached cell update at its absolute cell index. -/
def cachedScannerStep (state : CachedScannerState) (i : ℕ) : CachedScannerState :=
  ⟨positiveIntervalAdd state.cumulative (cachedCellInterval state.leftNode i),
    scannerIntegrandInterval (scannerRightNum i)⟩

/-- Semantic invariant kept outside the executable scanner state. -/
def CachedScannerInvariant (i : ℕ) (state : CachedScannerState) : Prop :=
  state.cumulative.Contains
      (∫ t in (2 : ℝ)..((scannerLeft i : ℚ) : ℝ), li2Integrand t) ∧
    state.leftNode.Contains (li2Integrand ((scannerLeft i : ℚ) : ℝ))

theorem cachedScannerStep_sound {i : ℕ} {state : CachedScannerState}
    (hinv : CachedScannerInvariant i state) :
    CachedScannerInvariant (i + 1) (cachedScannerStep state i) := by
  rcases hinv with ⟨hcumulative, hleft⟩
  have hcell := cachedCellInterval_bounds hleft
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (li2Integrand_intervalIntegrable (a := (2 : ℝ)) (b := ((scannerLeft i : ℚ) : ℝ))
      (by norm_num) (by exact_mod_cast scannerLeft_two_le i))
    (li2Integrand_intervalIntegrable (a := ((scannerLeft i : ℚ) : ℝ))
      (b := ((scannerRight i : ℚ) : ℝ)) (by exact_mod_cast scannerLeft_two_le i)
      (by exact_mod_cast scannerLeft_le_right i))
  unfold CachedScannerInvariant cachedScannerStep
  dsimp only
  constructor
  · rw [← scannerRight_eq_nextLeft i, ← hadd]
    exact positiveIntervalAdd_sound hcumulative hcell
  · rw [← scannerRight_eq_nextLeft i]
    exact scannerIntegrandInterval_bounds (scannerRightNum_ge_32 i)

/-- Exact initial state at cell zero: cumulative integral is zero and the left node is `2`. -/
def cachedScannerInitial : CachedScannerState :=
  ⟨scannerInitial, scannerIntegrandInterval (scannerLeftNum 0)⟩

theorem cachedScannerInitial_sound : CachedScannerInvariant 0 cachedScannerInitial := by
  unfold CachedScannerInvariant cachedScannerInitial scannerInitial
  dsimp only
  constructor
  · unfold PositiveRatInterval.Contains
    norm_num only [Rat.cast_zero]
    change (0 : ℝ) ≤ ∫ t in (2 : ℝ)..((scannerLeft 0 : ℚ) : ℝ), li2Integrand t ∧
      (∫ t in (2 : ℝ)..((scannerLeft 0 : ℚ) : ℝ), li2Integrand t) ≤ 0
    norm_num [scannerLeft_eq_two_add, li2_two]
  · have h := scannerIntegrandInterval_bounds (scannerLeftNum_ge_32 0)
    norm_num [scannerLeft, scannerNode, scannerGridValue, scannerLeftNum, meshHalfDen] at h ⊢
    exact h

/-- Advance `len` cells from `start`, using Lean core's increasing `Nat.fold`. -/
def scanSegment (start len : ℕ) (state : CachedScannerState) : CachedScannerState :=
  Nat.fold len (fun j _ state => cachedScannerStep state (start + j)) state

theorem scanSegment_zero (start : ℕ) (state : CachedScannerState) :
    scanSegment start 0 state = state := by rfl

theorem scanSegment_succ (start len : ℕ) (state : CachedScannerState) :
    scanSegment start (len + 1) state =
      cachedScannerStep (scanSegment start len state) (start + len) := by
  unfold scanSegment
  rw [Nat.fold_succ]

theorem scanSegment_sound {start len : ℕ} {state : CachedScannerState}
    (hinv : CachedScannerInvariant start state) :
    CachedScannerInvariant (start + len) (scanSegment start len state) := by
  induction len generalizing state with
  | zero => simpa [scanSegment_zero] using hinv
  | succ len ih =>
      rw [show start + Nat.succ len = (start + len) + 1 by omega, scanSegment_succ]
      exact cachedScannerStep_sound (ih hinv)

/-! ### Authoritative event targets and one-pass event emission -/

/-- Exact cell-boundary index for an event lower member. -/
def eventCellIndex (p : ℕ) : ℕ := meshDen * (p - scannerStart)

theorem eventCellIndex_endpoint {p : ℕ} (hp : scannerStart ≤ p) :
    scannerLeft (eventCellIndex p) = p := by
  have hp2 : 2 ≤ p := by simpa [scannerStart] using hp
  unfold eventCellIndex scannerLeft scannerGridValue scannerLeftNum meshDen meshHalfDen scannerStart
  change ((32 + 2 * (8 * (p - 2) : ℕ) : ℕ) : ℚ) / 16 = p
  push_cast
  rw [Nat.cast_sub hp2]
  ring

theorem eventCellIndex_le_count {p : ℕ} (hp2 : scannerStart ≤ p) (hpEnd : p ≤ scannerEnd) :
    eventCellIndex p ≤ scannerCellCount := by
  unfold eventCellIndex scannerCellCount meshDen scannerStart scannerEnd at *
  omega

theorem computedEvents_pairwise_lt : List.Pairwise (· < ·) computedEvents := by
  unfold computedEvents
  rw [List.pairwise_filter]
  have rangePairwise : ∀ n : ℕ, List.Pairwise (· < ·) (List.range n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [List.range_succ, List.pairwise_append]
        refine ⟨ih, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact List.mem_range.mp ha
  exact (rangePairwise 42744).imp fun {a b} hab _ _ => hab

theorem computedEvent_ge_two {p : ℕ} (hp : p ∈ computedEvents) : scannerStart ≤ p := by
  have hpair := (mem_computedEvents_iff p).mp hp |>.2
  norm_num [scannerStart]
  exact hpair.1.two_le

theorem computedEvent_le_end {p : ℕ} (hp : p ∈ computedEvents) : p ≤ scannerEnd := by
  have hlt := (mem_computedEvents_iff p).mp hp |>.1
  norm_num [scannerEnd] at hlt ⊢
  omega

/-- Transparent B=128 snapshot row.  Both endpoints use denominator `2^li2Bits`. -/
structure Li2Snapshot where
  eventIndex : ℕ
  lowerMember : ℕ
  li2Lo : ℚ
  li2Hi : ℚ
deriving DecidableEq, Repr

/-- Small proof-free event scanner state: no per-cell trace is retained. -/
structure EventScannerState where
  currentCell : ℕ
  cached : CachedScannerState
  rowsRev : List Li2Snapshot
deriving DecidableEq, Repr

def eventScannerInitial : EventScannerState :=
  ⟨0, cachedScannerInitial, []⟩

def emitSnapshot (eventIndex p : ℕ) (state : EventScannerState) : Li2Snapshot :=
  ⟨eventIndex + 1, p, state.cached.cumulative.lo, state.cached.cumulative.hi⟩

/-- Advance once to one event boundary, then emit that boundary's Li2 interval. -/
def eventScannerStep (eventIndex p : ℕ) (state : EventScannerState) : EventScannerState :=
  let target := eventCellIndex p
  let next := scanSegment state.currentCell (target - state.currentCell) state.cached
  let reached : EventScannerState := ⟨target, next, state.rowsRev⟩
  ⟨target, next, emitSnapshot eventIndex p reached :: state.rowsRev⟩

/-- One pass over the supplied event targets, retaining only 640 rows and one cached cell state. -/
def scanEventTargets : Nat → List ℕ → EventScannerState → EventScannerState
  | _, [], state => state
  | eventIndex, p :: ps, state =>
      scanEventTargets (eventIndex + 1) ps (eventScannerStep eventIndex p state)

def computedEventScan : EventScannerState :=
  scanEventTargets 0 computedEvents eventScannerInitial

def computedLi2Snapshots : List Li2Snapshot := computedEventScan.rowsRev.reverse

/-- Data-only expected rows converted into the transparent scanner row type. -/
def expectedLi2Snapshots : List Li2Snapshot :=
  Generated.expectedLi2SnapshotData.map fun row =>
    ⟨row.1, row.2.1, dyadic128 row.2.2.1, dyadic128 row.2.2.2⟩

/-- Complete closed comparison of all 640 fields against independently emitted data. -/
theorem computedLi2Snapshots_eq_expected : computedLi2Snapshots = expectedLi2Snapshots := by
  native_decide

theorem eventScannerInitial_invariant : CachedScannerInvariant 0 eventScannerInitial.cached :=
  cachedScannerInitial_sound

theorem eventScannerStep_sound {eventIndex p : ℕ} {state : EventScannerState}
    (hcurrent : state.currentCell ≤ eventCellIndex p)
    (hinv : CachedScannerInvariant state.currentCell state.cached) :
    CachedScannerInvariant (eventCellIndex p) (eventScannerStep eventIndex p state).cached := by
  unfold eventScannerStep
  dsimp only
  have hsum : state.currentCell + (eventCellIndex p - state.currentCell) = eventCellIndex p :=
    Nat.add_sub_of_le hcurrent
  have hsegment := scanSegment_sound (start := state.currentCell)
    (len := eventCellIndex p - state.currentCell) (state := state.cached) hinv
  simpa only [hsum] using hsegment

theorem eventScannerStep_row_sound {eventIndex p : ℕ} {state : EventScannerState}
    (hcurrent : state.currentCell ≤ eventCellIndex p)
    (hinv : CachedScannerInvariant state.currentCell state.cached)
    (hp2 : scannerStart ≤ p) :
    let next := eventScannerStep eventIndex p state
    next.cached.cumulative.lo ≤ li2 p ∧ li2 p ≤ next.cached.cumulative.hi := by
  intro next
  have hnext := eventScannerStep_sound (eventIndex := eventIndex) hcurrent hinv
  have hendpoint := eventCellIndex_endpoint hp2
  unfold CachedScannerInvariant at hnext
  rw [hendpoint] at hnext
  unfold PositiveRatInterval.Contains at hnext
  norm_num only [Rat.cast_natCast] at hnext
  change (eventScannerStep eventIndex p state).cached.cumulative.lo ≤ li2 p ∧
    li2 p ≤ (eventScannerStep eventIndex p state).cached.cumulative.hi
  simpa only [li2_eq_integral_li2Integrand] using hnext.1

/-! ### Aggregate event-list invariant -/

/-- The human event indices paired with an event-list suffix. -/
def indexedEventTargets (eventIndex : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | p :: ps => (eventIndex, p) :: indexedEventTargets (eventIndex + 1) ps

/-- The cell boundary reached after processing an event sequence. -/
def eventTargetEndpoint (initialCell : Nat) : List Nat → Nat
  | [] => initialCell
  | p :: ps => eventTargetEndpoint (eventCellIndex p) ps

/-- Semantic content of one transparent snapshot row. -/
def SnapshotRowCorrect (target : Nat × Nat) (row : Li2Snapshot) : Prop :=
  row.eventIndex = target.1 + 1 ∧
    row.lowerMember = target.2 ∧
    (row.li2Lo : ℝ) ≤ li2 row.lowerMember ∧
    li2 row.lowerMember ≤ row.li2Hi

/-- Proof-only invariant for the small event scanner state. -/
def EventScannerAggregateInvariant (initialCell eventIndex : Nat)
    (processed : List Nat) (state : EventScannerState) : Prop :=
  state.currentCell = eventTargetEndpoint initialCell processed ∧
    CachedScannerInvariant state.currentCell state.cached ∧
    List.Forall₂ SnapshotRowCorrect (indexedEventTargets eventIndex processed)
      state.rowsRev.reverse

theorem indexedEventTargets_append_singleton (eventIndex : Nat) (processed : List Nat) (p : Nat) :
    indexedEventTargets eventIndex (processed ++ [p]) =
      indexedEventTargets eventIndex processed ++ [(eventIndex + processed.length, p)] := by
  induction processed generalizing eventIndex with
  | nil => simp [indexedEventTargets]
  | cons q qs ih =>
      simp only [List.cons_append, indexedEventTargets, List.length_cons]
      rw [ih]
      simp [Nat.add_comm, Nat.add_left_comm]

theorem eventTargetEndpoint_append_singleton (initialCell : Nat) (processed : List Nat) (p : Nat) :
    eventTargetEndpoint initialCell (processed ++ [p]) = eventCellIndex p := by
  induction processed generalizing initialCell with
  | nil => simp [eventTargetEndpoint]
  | cons q qs ih => simpa [eventTargetEndpoint] using ih (eventCellIndex q)

theorem forall₂_append_singleton {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ R xs ys) (hxy : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h generalizing x y with
  | nil => exact .cons hxy .nil
  | cons hhead htail ih => exact .cons hhead (ih hxy)

/-- One accepted event preserves the complete semantic state invariant. -/
theorem eventScannerStep_aggregate_preserves {initialCell firstIndex p : Nat}
    {processed : List Nat} {state : EventScannerState}
    (hinv : EventScannerAggregateInvariant initialCell firstIndex processed state)
    (hcurrent : state.currentCell ≤ eventCellIndex p)
    (hp2 : scannerStart ≤ p) :
    EventScannerAggregateInvariant initialCell firstIndex (processed ++ [p])
      (eventScannerStep (firstIndex + processed.length) p state) := by
  rcases hinv with ⟨hcell, hcache, hrows⟩
  unfold EventScannerAggregateInvariant
  refine ⟨?_, eventScannerStep_sound hcurrent hcache, ?_⟩
  · rw [eventTargetEndpoint_append_singleton]
    rfl
  · rw [indexedEventTargets_append_singleton]
    unfold eventScannerStep
    dsimp only
    rw [List.reverse_cons]
    apply forall₂_append_singleton hrows
    refine ⟨by simp [emitSnapshot], by simp [emitSnapshot], ?_⟩
    exact eventScannerStep_row_sound (eventIndex := firstIndex + processed.length) hcurrent hcache hp2

theorem eventTargetIndex_mono {p q : Nat} (hpq : p ≤ q) :
    eventCellIndex p ≤ eventCellIndex q := by
  unfold eventCellIndex
  exact Nat.mul_le_mul_left meshDen (Nat.sub_le_sub_right hpq scannerStart)

theorem eventTargetEndpoint_le_of_pairwise {initialCell p : Nat} (processed : List Nat)
    (hordered : List.Pairwise (· < ·) (processed ++ [p]))
    (haccepted : ∀ q ∈ processed, scannerStart ≤ q)
    (hinitial : initialCell ≤ eventCellIndex p) :
    eventTargetEndpoint initialCell processed ≤ eventCellIndex p := by
  induction processed generalizing initialCell with
  | nil => simpa [eventTargetEndpoint] using hinitial
  | cons q qs ih =>
      have htail : List.Pairwise (· < ·) (qs ++ [p]) := by
        exact (List.pairwise_cons.mp hordered).2
      have hq : scannerStart ≤ q := haccepted q (by simp)
      have hqs : ∀ r ∈ qs, scannerStart ≤ r := by
        intro r hr
        exact haccepted r (by simp [hr])
      rw [eventTargetEndpoint]
      exact ih (initialCell := eventCellIndex q) htail hqs
        (eventTargetIndex_mono (p := q) (q := p) (Nat.le_of_lt
          ((List.pairwise_cons.mp hordered).1 p (by simp))))

/-- Structural induction for any strictly increasing accepted event-list suffix. -/
theorem scanEventTargets_aggregate {initialCell firstIndex : Nat}
    (processed pending : List Nat) {state : EventScannerState}
    (hinv : EventScannerAggregateInvariant initialCell firstIndex processed state)
    (hordered : List.Pairwise (· < ·) (processed ++ pending))
    (haccepted : ∀ p ∈ processed ++ pending, scannerStart ≤ p)
    (hinitial : ∀ p ∈ pending, initialCell ≤ eventCellIndex p) :
    EventScannerAggregateInvariant initialCell firstIndex (processed ++ pending)
      (scanEventTargets (firstIndex + processed.length) pending state) := by
  induction pending generalizing processed state with
  | nil => simpa [scanEventTargets] using hinv
  | cons p ps ih =>
      have hp2 : scannerStart ≤ p := haccepted p (by simp)
      have hpair_step : List.Pairwise (· < ·) (processed ++ [p]) :=
        hordered.sublist (by simp)
      have haccepted_step : ∀ q ∈ processed, scannerStart ≤ q := by
        intro q hq
        exact haccepted q (by simp [hq])
      have hcurrent : state.currentCell ≤ eventCellIndex p := by
        rcases hinv with ⟨hcell, hcache, hrows⟩
        rw [hcell]
        exact eventTargetEndpoint_le_of_pairwise processed hpair_step haccepted_step
          (hinitial p (by simp))
      have hstep := eventScannerStep_aggregate_preserves (firstIndex := firstIndex)
        (processed := processed) hinv hcurrent hp2
      have htailOrder : List.Pairwise (· < ·) ((processed ++ [p]) ++ ps) := by
        simpa [List.append_assoc] using hordered
      have htailAccepted : ∀ q ∈ (processed ++ [p]) ++ ps, scannerStart ≤ q := by
        intro q hq
        exact haccepted q (by simpa [List.append_assoc] using hq)
      have htailInitial : ∀ q ∈ ps, initialCell ≤ eventCellIndex q := by
        intro q hq
        exact hinitial q (by simp [hq])
      simpa [scanEventTargets, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        List.append_assoc] using ih (processed := processed ++ [p]) hstep htailOrder htailAccepted htailInitial

theorem eventScannerInitial_aggregate :
    EventScannerAggregateInvariant 0 0 [] eventScannerInitial := by
  refine ⟨by simp [eventScannerInitial, eventTargetEndpoint], eventScannerInitial_invariant, ?_⟩
  simp [indexedEventTargets, eventScannerInitial]

theorem scanEventTargets_from_initial_aggregate (events : List Nat)
    (hordered : List.Pairwise (· < ·) events)
    (haccepted : ∀ p ∈ events, scannerStart ≤ p) :
    EventScannerAggregateInvariant 0 0 events (scanEventTargets 0 events eventScannerInitial) := by
  apply scanEventTargets_aggregate (initialCell := 0) (firstIndex := 0)
    ([] : List Nat) events eventScannerInitial_aggregate hordered
  · intro p hp
    exact haccepted p hp
  · intro p _
    exact Nat.zero_le _

/-- Complete generic event-list proof, independent of the generated expected table. -/
theorem computedEventScan_aggregate :
    EventScannerAggregateInvariant 0 0 computedEvents computedEventScan := by
  simpa only [computedEventScan] using
    (scanEventTargets_from_initial_aggregate computedEvents computedEvents_pairwise_lt
      fun p hp => computedEvent_ge_two hp)

/-- Rows occur in computed-event order, with their human indices and semantic enclosures. -/
theorem computedEventRows_exact :
    List.Forall₂ SnapshotRowCorrect (indexedEventTargets 0 computedEvents)
      computedLi2Snapshots := by
  rcases computedEventScan_aggregate with ⟨hcell, hcache, hrows⟩
  simpa [computedLi2Snapshots] using hrows

theorem forall₂_snapshot_row_bounds {targets : List (Nat × Nat)} {rows : List Li2Snapshot}
    (hrows : List.Forall₂ SnapshotRowCorrect targets rows) :
    ∀ row ∈ rows, (row.li2Lo : ℝ) ≤ li2 row.lowerMember ∧
      li2 row.lowerMember ≤ row.li2Hi := by
  induction hrows with
  | nil => simp
  | cons hhead htail ih =>
      intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hrow
      · exact hhead.2.2
      · exact ih row hrow

/-- Native-free soundness for every computed scanner snapshot. -/
theorem computedLi2Snapshots_all_sound {row : Li2Snapshot}
    (hrow : row ∈ computedLi2Snapshots) :
    (row.li2Lo : ℝ) ≤ li2 row.lowerMember ∧ li2 row.lowerMember ≤ row.li2Hi :=
  forall₂_snapshot_row_bounds computedEventRows_exact row hrow

theorem indexedEventTargets_length (eventIndex : Nat) (events : List Nat) :
    (indexedEventTargets eventIndex events).length = events.length := by
  induction events generalizing eventIndex with
  | nil => simp [indexedEventTargets]
  | cons p ps ih => simp [indexedEventTargets, ih]

set_option maxRecDepth 10000 in
theorem computedLi2Snapshots_length_eq_640 : computedLi2Snapshots.length = 640 := by
  have hlen := computedEventRows_exact.length_eq
  rw [indexedEventTargets_length, computedEvents_length_eq_640] at hlen
  exact hlen.symm

theorem eventTargetEndpoint_eq_of_getLast?_eq_some {initialCell p : Nat}
    (events : List Nat) (hlast : events.getLast? = some p) :
    eventTargetEndpoint initialCell events = eventCellIndex p := by
  induction events generalizing initialCell p with
  | nil => simp at hlast
  | cons q qs ih =>
      cases qs with
      | nil =>
          have hqp : q = p := Option.some.inj (by simpa using hlast)
          subst p
          simp [eventTargetEndpoint]
      | cons r rs =>
          have htail : (r :: rs).getLast? = some p := by
            simpa only [List.getLast?_cons_cons] using hlast
          simpa [eventTargetEndpoint] using ih (initialCell := eventCellIndex q) htail

theorem computedEventScan_final_currentCell :
    computedEventScan.currentCell = eventCellIndex 42743 := by
  rcases computedEventScan_aggregate with ⟨hcell, hcache, hrows⟩
  rw [hcell]
  apply eventTargetEndpoint_eq_of_getLast?_eq_some computedEvents
  rw [List.getLast?_eq_getElem?, computedEvents_length_eq_640]
  norm_num
  exact computedEvents_getElem_639_eq_42743

/-- All event segments are consecutive, start at cell zero, and finish at the 341928th boundary. -/
theorem computedEventScan_final_currentCell_eq_341928 :
    computedEventScan.currentCell = 341928 := by
  rw [computedEventScan_final_currentCell]
  norm_num [eventCellIndex, meshDen, scannerStart]

def expectedLi2Snapshot639 : Li2Snapshot :=
  ⟨639, 42719,
    dyadic128 164740787607976190539934884503677129495906,
    dyadic128 164742776877697454976931208781735539693820⟩

def expectedLi2Snapshot640 : Li2Snapshot :=
  ⟨640, 42743,
    dyadic128 164812619605286395684635771128452565237279,
    dyadic128 164814608875007738220864071355407300103880⟩

theorem expectedLi2Snapshot639_mem : expectedLi2Snapshot639 ∈ expectedLi2Snapshots := by
  unfold expectedLi2Snapshots expectedLi2Snapshot639
  apply List.mem_map.mpr
  refine ⟨(639, 42719, 164740787607976190539934884503677129495906,
    164742776877697454976931208781735539693820), ?_, rfl⟩
  unfold Generated.expectedLi2SnapshotData
  apply List.mem_append_right
  simp [Generated.expectedLi2SnapshotDataChunk15]

theorem expectedLi2Snapshot640_mem : expectedLi2Snapshot640 ∈ expectedLi2Snapshots := by
  unfold expectedLi2Snapshots expectedLi2Snapshot640
  apply List.mem_map.mpr
  refine ⟨(640, 42743, 164812619605286395684635771128452565237279,
    164814608875007738220864071355407300103880), ?_, rfl⟩
  unfold Generated.expectedLi2SnapshotData
  apply List.mem_append_right
  simp [Generated.expectedLi2SnapshotDataChunk15]

/-- Expected-table soundness transferred only through the complete native equality. -/
theorem expectedLi2Snapshots_all_sound {row : Li2Snapshot}
    (hrow : row ∈ expectedLi2Snapshots) :
    (row.li2Lo : ℝ) ≤ li2 row.lowerMember ∧ li2 row.lowerMember ≤ row.li2Hi := by
  apply computedLi2Snapshots_all_sound
  rw [computedLi2Snapshots_eq_expected]
  exact hrow

theorem li2_42719_enclosure :
    (164740787607976190539934884503677129495906 : ℝ) / 2 ^ li2Bits ≤ li2 42719 ∧
      li2 42719 ≤ (164742776877697454976931208781735539693820 : ℝ) / 2 ^ li2Bits := by
  have h := expectedLi2Snapshots_all_sound expectedLi2Snapshot639_mem
  simpa [expectedLi2Snapshot639, dyadic128] using h

theorem li2_42743_enclosure :
    (164812619605286395684635771128452565237279 : ℝ) / 2 ^ li2Bits ≤ li2 42743 ∧
      li2 42743 ≤ (164814608875007738220864071355407300103880 : ℝ) / 2 ^ li2Bits := by
  have h := expectedLi2Snapshots_all_sound expectedLi2Snapshot640_mem
  simpa [expectedLi2Snapshot640, dyadic128] using h

end Gap8
