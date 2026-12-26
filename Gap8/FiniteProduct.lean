import Gap8.TailBound
import Gap8.Generated.PrefixProductData
import Mathlib.Data.Finset.Sort

namespace Gap8

/-- The fixed inclusive cutoff used for the prefix product. -/
def coefficientCutoff : ℕ := 65536

/-- The fixed number of fractional binary digits used for the prefix product. -/
def coefficientBits : ℕ := 128

/-- The transparent common dyadic denominator `2^128`. -/
def coefficientScale : ℕ := 2 ^ coefficientBits

/-- The exact natural numerator of the normalized factor at an odd prime. -/
def factorNum (q : ℕ) : ℕ := q * (q - 2)

/-- The exact natural denominator of the normalized factor at an odd prime. -/
def factorDen (q : ℕ) : ℕ := (q - 1) ^ 2

/-- Positive natural ceiling division, expressed only with exact natural arithmetic. -/
def ceilDiv (a d : ℕ) : ℕ :=
  a / d + if a % d = 0 then 0 else 1

/-- A positive fixed-scale dyadic interval, represented by its natural numerators. -/
structure DyadicInterval where
  lo : ℕ
  hi : ℕ
deriving DecidableEq, Repr

/-- The exact initial interval `[1, 1]` at the fixed dyadic scale. -/
def initialInterval : DyadicInterval :=
  ⟨coefficientScale, coefficientScale⟩

/-- One outward-rounded multiplication by the normalized factor for `q`. -/
def intervalStep (i : DyadicInterval) (q : ℕ) : DyadicInterval :=
  ⟨(i.lo * factorNum q) / factorDen q,
    ceilDiv (i.hi * factorNum q) (factorDen q)⟩

/-- The internally derived, deterministically increasing list of active odd primes through `N`. -/
def coefficientPrimes (N : ℕ) : List ℕ :=
  ((Nat.primesLE N).filter (fun q => 2 < q)).sort (· ≤ ·)

/-- The executable fixed-scale fold over all and only the active odd primes through `N`. -/
def prefixFold (N : ℕ) : DyadicInterval :=
  (coefficientPrimes N).foldl intervalStep initialInterval

/-- The data-only expected closed output, packaged after import into the interval type. -/
def expectedPrefixInterval : DyadicInterval :=
  ⟨Generated.expectedPrefixLo, Generated.expectedPrefixHi⟩

/-- The exact real factor used in the semantic fold theorem. -/
noncomputable def factorReal (q : ℕ) : ℝ :=
  (factorNum q : ℝ) / (factorDen q : ℝ)

theorem factorDen_pos {q : ℕ} (hq : 2 < q) : 0 < factorDen q := by
  unfold factorDen
  exact pow_pos (Nat.sub_pos_of_lt (by omega)) _

theorem factorNum_pos {q : ℕ} (hq : 2 < q) : 0 < factorNum q := by
  unfold factorNum
  exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hq)

theorem factorReal_pos {q : ℕ} (hq : 2 < q) : 0 < factorReal q := by
  unfold factorReal
  exact div_pos (by exact_mod_cast factorNum_pos hq) (by exact_mod_cast factorDen_pos hq)

theorem factorReal_eq_prefix_factor {q : ℕ} (hq : 2 < q) :
    factorReal q = 1 - 1 / ((q : ℝ) - 1) ^ 2 := by
  rw [prefix_factor_eq_rational hq]
  unfold factorReal factorNum factorDen
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  field_simp
  ring

theorem nat_div_cast_le (a d : ℕ) (_hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  exact Nat.cast_div_le

theorem nat_cast_le_ceilDiv (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (ceilDiv a d : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  have hnat : a ≤ ceilDiv a d * d := by
    unfold ceilDiv
    by_cases hmod : a % d = 0
    · simp only [hmod, ↓reduceIte, add_zero]
      calc
        a = a / d * d + a % d := (Nat.div_add_mod' a d).symm
        _ ≤ a / d * d := by simp [hmod]
    · simp only [hmod, ↓reduceIte]
      have hlt : a % d < d := Nat.mod_lt _ hd
      calc
        a = a / d * d + a % d := (Nat.div_add_mod' a d).symm
        _ ≤ a / d * d + d := Nat.add_le_add_left hlt.le _
        _ = (a / d + 1) * d := by ring
  exact_mod_cast hnat

theorem initialInterval_sound :
    (initialInterval.lo : ℝ) / coefficientScale ≤ 1 ∧
      (1 : ℝ) ≤ (initialInterval.hi : ℝ) / coefficientScale := by
  unfold initialInterval
  have hs : (0 : ℝ) < coefficientScale := by
    unfold coefficientScale coefficientBits
    positivity
  constructor <;> field_simp
  all_goals simp

theorem intervalStep_sound {i : DyadicInterval} {P : ℝ} {q : ℕ}
    (hI : (i.lo : ℝ) / coefficientScale ≤ P ∧ P ≤ (i.hi : ℝ) / coefficientScale)
    (hq : 2 < q) :
    ((intervalStep i q).lo : ℝ) / coefficientScale ≤ P * factorReal q ∧
      P * factorReal q ≤ ((intervalStep i q).hi : ℝ) / coefficientScale := by
  have hs : (0 : ℝ) < coefficientScale := by
    unfold coefficientScale coefficientBits
    positivity
  have hd : 0 < factorDen q := factorDen_pos hq
  have hf : 0 < factorReal q := factorReal_pos hq
  constructor
  · calc
      ((intervalStep i q).lo : ℝ) / coefficientScale =
          (((i.lo * factorNum q) / factorDen q : ℕ) : ℝ) / coefficientScale := rfl
      _ ≤ ((i.lo * factorNum q : ℕ) : ℝ) / (factorDen q : ℝ) /
          coefficientScale :=
        div_le_div_of_nonneg_right (nat_div_cast_le _ _ hd) hs.le
      _ = ((i.lo : ℝ) / coefficientScale) * factorReal q := by
        unfold factorReal
        push_cast
        field_simp
      _ ≤ P * factorReal q := mul_le_mul_of_nonneg_right hI.1 hf.le
  · calc
      P * factorReal q ≤ ((i.hi : ℝ) / coefficientScale) * factorReal q :=
        mul_le_mul_of_nonneg_right hI.2 hf.le
      _ = ((i.hi * factorNum q : ℕ) : ℝ) / (factorDen q : ℝ) /
          coefficientScale := by
        unfold factorReal
        push_cast
        field_simp
      _ ≤ (ceilDiv (i.hi * factorNum q) (factorDen q) : ℝ) /
          coefficientScale :=
        div_le_div_of_nonneg_right (nat_cast_le_ceilDiv _ _ hd) hs.le
      _ = ((intervalStep i q).hi : ℝ) / coefficientScale := rfl

theorem coefficientPrimes_mem {N q : ℕ} (hq : q ∈ coefficientPrimes N) :
    q.Prime ∧ 2 < q ∧ q ≤ N := by
  unfold coefficientPrimes at hq
  have hm : q ∈ (Nat.primesLE N).filter (fun q => 2 < q) := by
    simpa using hq
  rcases Finset.mem_filter.mp hm with ⟨hprime, hgt⟩
  exact ⟨(Nat.mem_primesLE.mp hprime).2, hgt, (Nat.mem_primesLE.mp hprime).1⟩

theorem coefficientPrimes_increasing (N : ℕ) :
    (coefficientPrimes N).SortedLE := by
  exact (Finset.pairwise_sort _ _).sortedLE

theorem foldl_interval_sound (l : List ℕ) (hactive : ∀ q ∈ l, 2 < q)
    {i : DyadicInterval} {P : ℝ}
    (hI : (i.lo : ℝ) / coefficientScale ≤ P ∧ P ≤ (i.hi : ℝ) / coefficientScale) :
    ((l.foldl intervalStep i).lo : ℝ) / coefficientScale ≤
        P * (l.map factorReal).prod ∧
      P * (l.map factorReal).prod ≤
        ((l.foldl intervalStep i).hi : ℝ) / coefficientScale := by
  induction l generalizing i P with
  | nil => simpa using hI
  | cons q l ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have hq : 2 < q := hactive q (by simp)
      have hstep := intervalStep_sound hI hq
      have htail : ∀ r ∈ l, 2 < r := fun r hr => hactive r (by simp [hr])
      have hind := ih htail hstep
      simpa [mul_assoc] using hind

theorem prefixProduct_eq_coefficientPrimes_product (N : ℕ) :
    prefixProduct N = ((coefficientPrimes N).map factorReal).prod := by
  classical
  unfold prefixProduct coefficientPrimes
  rw [← List.prod_toFinset factorReal (Finset.sort_nodup _ _), Finset.sort_toFinset]
  apply Finset.prod_congr rfl
  intro q hq
  exact (factorReal_eq_prefix_factor (Finset.mem_filter.mp hq).2).symm

theorem prefixFold_sound (N : ℕ) :
    ((prefixFold N).lo : ℝ) / coefficientScale ≤ prefixProduct N ∧
      prefixProduct N ≤ ((prefixFold N).hi : ℝ) / coefficientScale := by
  unfold prefixFold
  have hactive : ∀ q ∈ coefficientPrimes N, 2 < q :=
    fun q hq => (coefficientPrimes_mem hq).2.1
  have hfold := foldl_interval_sound (coefficientPrimes N) hactive initialInterval_sound
  rw [prefixProduct_eq_coefficientPrimes_product N]
  simpa using hfold

/-- The data-only active-prime count is independently checked from Lean's primality predicate. -/
theorem coefficientPrimes_65536_length_eq_expected :
    (coefficientPrimes coefficientCutoff).length = Generated.expectedActiveOddPrimeCount := by
  native_decide

/-- The full deterministic outward fold agrees with the untrusted expected endpoint data. -/
theorem prefixFold_65536_eq_expected :
    prefixFold coefficientCutoff = expectedPrefixInterval := by
  native_decide

/-- Concrete exact-real dyadic enclosure for the finite prefix at `N = 65536`. -/
theorem prefixProduct_65536_enclosure :
    (Generated.expectedPrefixLo : ℝ) / coefficientScale ≤ prefixProduct coefficientCutoff ∧
      prefixProduct coefficientCutoff ≤ (Generated.expectedPrefixHi : ℝ) / coefficientScale := by
  have h := prefixFold_sound coefficientCutoff
  rw [prefixFold_65536_eq_expected] at h
  exact h

/-- Concrete exact-real enclosure for `C 8`, using the checked prefix and symbolic tail. -/
theorem C_eight_65536_enclosure :
    2 * ((Generated.expectedPrefixLo : ℝ) / coefficientScale) *
        (1 - 1 / (65535 : ℝ)) ≤ C 8 ∧
      C 8 ≤ 2 * ((Generated.expectedPrefixHi : ℝ) / coefficientScale) := by
  have hprefix := prefixProduct_65536_enclosure
  have hsymbol := C_eight_symbolic_enclosure coefficientCutoff (by
    unfold coefficientCutoff
    norm_num)
  norm_num [coefficientCutoff] at hsymbol
  have htail : (0 : ℝ) ≤ 1 - 1 / (65535 : ℝ) := by norm_num
  constructor
  · calc
      2 * ((Generated.expectedPrefixLo : ℝ) / coefficientScale) *
          (1 - 1 / (65535 : ℝ)) ≤
          2 * prefixProduct coefficientCutoff *
            (1 - 1 / (65535 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprefix.1 (by norm_num)) htail
      _ = 2 * prefixProduct 65536 * ((65534 : ℝ) / 65535) := by
        norm_num [coefficientCutoff]
      _ ≤ C 8 := hsymbol.1
  · calc
      C 8 ≤ 2 * prefixProduct coefficientCutoff := hsymbol.2
      _ ≤ 2 * ((Generated.expectedPrefixHi : ℝ) / coefficientScale) :=
        mul_le_mul_of_nonneg_left hprefix.2 (by norm_num)

end Gap8
