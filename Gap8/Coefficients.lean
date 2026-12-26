import Gap8.Definitions
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace Gap8

/-- The odd primes, used only to present the neutral natural-indexed product. -/
def OddPrime := {q : ℕ // q.Prime ∧ 2 < q}

/-- The neutral natural-indexed factor of the exact twin-prime product. -/
noncomputable def ctpFactor (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then
    1 - 1 / ((n : ℝ) - 1) ^ 2
  else
    1

/-- The exact natural-indexed twin-prime product. -/
noncomputable def Ctp : ℝ :=
  ∏' n : ℕ, ctpFactor n

/-- The additive perturbation of the neutral factor. -/
noncomputable def ctpU (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then
    -1 / ((n : ℝ) - 1) ^ 2
  else
    0

theorem ctpFactor_eq_one_add_ctpU (n : ℕ) : ctpFactor n = 1 + ctpU n := by
  simp only [ctpFactor, ctpU]
  split_ifs <;> ring

theorem ctpFactor_pos (n : ℕ) : 0 < ctpFactor n := by
  unfold ctpFactor
  split_ifs with hn
  · have hn' : 2 < (n : ℝ) := by exact_mod_cast hn.2
    have hbase : 1 < (n : ℝ) - 1 := by linarith
    have hden : 0 < ((n : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hden_gt_one : 1 < ((n : ℝ) - 1) ^ 2 := by nlinarith
    rw [sub_pos]
    exact (div_lt_one₀ hden).mpr hden_gt_one
  · positivity

theorem ctpFactor_lt_one_of_oddPrime {n : ℕ} (hn : n.Prime ∧ 2 < n) :
    ctpFactor n < 1 := by
  rw [ctpFactor, if_pos hn]
  exact sub_lt_self _ (one_div_pos.mpr (sq_pos_of_pos (by
    have hn' : 2 < (n : ℝ) := by exact_mod_cast hn.2
    linarith)))

theorem ctpU_shifted_norm_le (n : ℕ) :
    ‖ctpU (n + 2)‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [Real.norm_eq_abs]
  unfold ctpU
  split_ifs with hn
  · rw [abs_div, abs_neg, abs_one]
    have hnonneg : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [show ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 by push_cast; ring,
      abs_of_nonneg (pow_nonneg hnonneg _)]
  · simp [sq_nonneg]

theorem ctpU_summable_norm : Summable (fun n : ℕ => ‖ctpU n‖) := by
  have hseries : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  have hshifted : Summable (fun n : ℕ => ‖ctpU (n + 2)‖) :=
    hseries.of_norm_bounded (fun n => by simpa using ctpU_shifted_norm_le n)
  exact (summable_nat_add_iff 2).mp hshifted

theorem ctpU_summable : Summable ctpU := by
  exact ctpU_summable_norm.of_norm

theorem ctpFactor_multipliable : Multipliable ctpFactor := by
  rw [show ctpFactor = fun n => 1 + ctpU n from funext ctpFactor_eq_one_add_ctpU]
  exact Real.multipliable_one_add_of_summable ctpU_summable

theorem ctpFactor_ne_zero (n : ℕ) : ctpFactor n ≠ 0 :=
  ne_of_gt (ctpFactor_pos n)

theorem Ctp_ne_zero : Ctp ≠ 0 := by
  rw [Ctp, show ctpFactor = fun n => 1 + ctpU n from funext ctpFactor_eq_one_add_ctpU]
  exact tprod_one_add_ne_zero_of_summable
    (fun n => by simpa [ctpFactor_eq_one_add_ctpU] using ctpFactor_ne_zero n)
    ctpU_summable_norm

theorem Ctp_pos : 0 < Ctp := by
  apply lt_of_le_of_ne
  · rw [Ctp]
    exact tprod_nonneg fun n => (ctpFactor_pos n).le
  · exact Ctp_ne_zero.symm

/-- The natural-indexed product is precisely the product over odd primes. -/
theorem Ctp_eq_oddPrime_tprod :
    Ctp = ∏' q : OddPrime, (1 - 1 / ((q.1 : ℝ) - 1) ^ 2) := by
  let s : Set ℕ := {q | q.Prime ∧ 2 < q}
  let f : ℕ → ℝ := fun q => 1 - 1 / ((q : ℝ) - 1) ^ 2
  have hfactor : ctpFactor = s.mulIndicator f := by
    funext n
    simp only [ctpFactor, s, f, Set.mem_ofPred_eq, Set.mulIndicator_apply]
  have hprod : HasProd (s.mulIndicator f) Ctp := by
    rw [← hfactor, Ctp]
    exact ctpFactor_multipliable.hasProd
  have hsubtype : HasProd (f ∘ Subtype.val : s → ℝ) Ctp :=
    hasProd_subtype_iff_mulIndicator.mpr hprod
  exact hsubtype.tprod_eq.symm

/-- The odd-prime divisors that contribute the finite Hardy--Littlewood correction. -/
def oddPrimeDivisors (h : ℕ) : Finset ℕ :=
  (Nat.primesLE h).filter fun q => 2 < q ∧ q ∣ h

/-- The exact coefficient for a gap. -/
noncomputable def C (h : ℕ) : ℝ :=
  2 * Ctp * ∏ q ∈ oddPrimeDivisors h,
    ((q : ℝ) - 1) / ((q : ℝ) - 2)

/-- The bare integral definition; no analytic facts are asserted here. -/
noncomputable def li2 (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2

/-- The discrepancy at a natural cutoff. -/
noncomputable def D (h n : ℕ) : ℝ :=
  (pairCount h n : ℝ) - C h * li2 n

/-- A positive discrepancy at `s` with no earlier gap-`h` pair having positive discrepancy. -/
def IsFirstCrossing (h s : ℕ) : Prop :=
  Pair h s ∧
  D h s > 0 ∧
  ∀ q < s, Pair h q → D h q ≤ 0

/-- A first crossing together with the inclusive gap-pair count at its lower member. -/
def FirstCrossingWithCount (h s k : ℕ) : Prop :=
  IsFirstCrossing h s ∧ pairCount h s = k

theorem oddPrimeDivisors_eight : oddPrimeDivisors 8 = ∅ := by
  decide

theorem C_eight : C 8 = 2 * Ctp := by
  simp [C, oddPrimeDivisors_eight]

theorem C_eight_pos : 0 < C 8 := by
  rw [C_eight]
  exact mul_pos (by norm_num) Ctp_pos

end Gap8
