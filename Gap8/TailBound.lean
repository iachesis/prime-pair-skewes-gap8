import Gap8.Coefficients
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Gap8

/-- The exact inclusive odd-prime prefix of the twin-prime product. -/
noncomputable def prefixProduct (N : ℕ) : ℝ :=
  ∏ q ∈ (Nat.primesLE N).filter (fun q => 2 < q),
    (1 - 1 / ((q : ℝ) - 1) ^ 2)

/-- The natural-indexed product over the exact tail strictly beyond `N`. -/
noncomputable def tailProduct (N : ℕ) : ℝ :=
  ∏' n : ℕ, ctpFactor (n + (N + 1))

/-- The non-negative defect subtracted from one in the tail factor at `n`. -/
noncomputable def tailDefect (N n : ℕ) : ℝ :=
  if (n + (N + 1)).Prime ∧ 2 < n + (N + 1) then
    1 / (((n + (N + 1) : ℕ) : ℝ) - 1) ^ 2
  else
    0

theorem ctpFactor_le_one (n : ℕ) : ctpFactor n ≤ 1 := by
  unfold ctpFactor
  split_ifs with hn
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

theorem ctpFactor_eq_one_sub_tailDefect (N n : ℕ) :
    ctpFactor (n + (N + 1)) = 1 - tailDefect N n := by
  unfold ctpFactor tailDefect
  split_ifs <;> ring

theorem tailDefect_nonneg (N n : ℕ) : 0 ≤ tailDefect N n := by
  unfold tailDefect
  split_ifs <;> positivity

theorem tailDefect_le_one (N n : ℕ) : tailDefect N n ≤ 1 := by
  unfold tailDefect
  split_ifs with hn
  · have hgt : 1 < (((n + (N + 1) : ℕ) : ℝ) - 1) ^ 2 := by
      have hq : 2 < ((n + (N + 1) : ℕ) : ℝ) := by exact_mod_cast hn.2
      nlinarith [sq_nonneg (((n + (N + 1) : ℕ) : ℝ) - 2)]
    simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hgt.le
  · exact zero_le_one

/-- A finite product of factors in `[0, 1]` dominates one minus their sum. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
      have hx0 : 0 ≤ a x := h0 x (by simp)
      have hx1 : a x ≤ 1 := h1 x (by simp)
      have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (by simp [hi])
      have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => h1 i (by simp [hi])
      have hprod0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
        Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hs1 i hi)
      have hsum0 : 0 ≤ ∑ i ∈ s, a i :=
        Finset.sum_nonneg fun i hi => hs0 i hi
      have hih := ih hs0 hs1
      have hmul := mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hx1)
      calc
        1 - (a x + ∑ i ∈ s, a i) ≤
            (1 - a x) * (1 - ∑ i ∈ s, a i) := by
              nlinarith [mul_nonneg hx0 hsum0]
        _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) := hmul

/-- The elementary inverse-square estimate underlying the symbolic tail bound. -/
theorem inverse_square_le_telescope (m : ℕ) (hm : 2 ≤ m) :
    1 / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hne : (m : ℝ) ≠ 0 := by positivity
  have hsubne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hrewrite :
      1 / ((m : ℝ) - 1) - 1 / (m : ℝ) =
        1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
    field_simp
    ring
  rw [hrewrite]
  apply one_div_le_one_div_of_le
  · exact mul_pos (by linarith) (by linarith)
  · nlinarith

theorem inverse_square_sum_range_le (N k : ℕ) (hN : 2 ≤ N) :
    (∑ i ∈ Finset.range k, 1 / ((i + N : ℕ) : ℝ) ^ 2) ≤
      1 / ((N - 1 : ℕ) : ℝ) - 1 / ((N + k - 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hm : 2 ≤ N + k := by omega
      have hstep := inverse_square_le_telescope (N + k) hm
      have hcast : (((N + k : ℕ) : ℝ) - 1) = ((N + k - 1 : ℕ) : ℝ) := by
        simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ N + k by omega)).symm
      rw [hcast] at hstep
      have hindex : N + Nat.succ k - 1 = N + k := by omega
      rw [hindex]
      calc
        (∑ i ∈ Finset.range k, 1 / ((i + N : ℕ) : ℝ) ^ 2) +
            1 / ((k + N : ℕ) : ℝ) ^ 2
            ≤ (1 / ((N - 1 : ℕ) : ℝ) - 1 / ((N + k - 1 : ℕ) : ℝ)) +
                (1 / ((k + N : ℕ) : ℝ) ^ 2) := by linarith
        _ ≤ 1 / ((N - 1 : ℕ) : ℝ) - 1 / ((N + k : ℕ) : ℝ) := by
          have hadd : k + N = N + k := by omega
          rw [hadd]
          linarith

/-- The all-natural inverse-square tail beginning at `N` is bounded by `1 / (N - 1)`. -/
theorem inverse_square_tail_tsum_le (N : ℕ) (hN : 2 ≤ N) :
    ∑' n : ℕ, 1 / ((n + N : ℕ) : ℝ) ^ 2 ≤ 1 / ((N : ℝ) - 1) := by
  apply Real.tsum_le_of_sum_range_le
  · intro n
    positivity
  · intro k
    calc
      (∑ i ∈ Finset.range k, 1 / ((i + N : ℕ) : ℝ) ^ 2) ≤
          1 / ((N - 1 : ℕ) : ℝ) - 1 / ((N + k - 1 : ℕ) : ℝ) :=
        inverse_square_sum_range_le N k hN
      _ ≤ 1 / ((N - 1 : ℕ) : ℝ) := by
        exact sub_le_self _ (by positivity)
      _ = 1 / ((N : ℝ) - 1) := by
        congr 2
        simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ N by omega))

theorem tailDefect_le_inverse_square (N n : ℕ) :
    tailDefect N n ≤ 1 / ((n + N : ℕ) : ℝ) ^ 2 := by
  unfold tailDefect
  split_ifs with hn
  · have hshift : (((n + (N + 1) : ℕ) : ℝ) - 1) = ((n + N : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hshift]
  · positivity

theorem tailDefect_summable (N : ℕ) : Summable (tailDefect N) := by
  have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))
  have hshifted : Summable (fun n : ℕ => 1 / ((n + N : ℕ) : ℝ) ^ 2) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) N).mpr hbase
  exact hshifted.of_norm_bounded fun n => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (tailDefect_nonneg N n)] using
      tailDefect_le_inverse_square N n

/-- The exact prime-restricted tail defect is at most the elementary inverse-square tail. -/
theorem prime_tail_sum_le (N : ℕ) (hN : 3 ≤ N) :
    ∑' n : ℕ, tailDefect N n ≤ 1 / ((N : ℝ) - 1) := by
  have hshifted : Summable (fun n : ℕ => 1 / ((n + N : ℕ) : ℝ) ^ 2) := by
    have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) N).mpr hbase
  calc
    ∑' n : ℕ, tailDefect N n ≤ ∑' n : ℕ, 1 / ((n + N : ℕ) : ℝ) ^ 2 :=
      (tailDefect_summable N).tsum_le_tsum (tailDefect_le_inverse_square N) hshifted
    _ ≤ 1 / ((N : ℝ) - 1) := inverse_square_tail_tsum_le N (by omega)

theorem tailProduct_multipliable (N : ℕ) :
    Multipliable (fun n : ℕ => ctpFactor (n + (N + 1))) := by
  rw [show (fun n : ℕ => ctpFactor (n + (N + 1))) =
    fun n : ℕ => 1 + ctpU (n + (N + 1)) from
      funext fun n => ctpFactor_eq_one_add_ctpU _]
  have hu : Summable (fun n : ℕ => ctpU (n + (N + 1))) :=
    (summable_nat_add_iff (f := ctpU) (N + 1)).mpr ctpU_summable
  exact Real.multipliable_one_add_of_summable hu

theorem tailProduct_hasProd (N : ℕ) :
    HasProd (fun n : ℕ => ctpFactor (n + (N + 1))) (tailProduct N) := by
  unfold tailProduct
  exact (tailProduct_multipliable N).hasProd

theorem tailProduct_lower (N : ℕ) (hN : 3 ≤ N) :
    1 - 1 / ((N : ℝ) - 1) ≤ tailProduct N := by
  apply le_hasProd_of_le_prod (tailProduct_hasProd N)
  intro s
  have hsum : ∑ n ∈ s, tailDefect N n ≤ 1 / ((N : ℝ) - 1) :=
    ((tailDefect_summable N).sum_le_tsum s (fun n _ => tailDefect_nonneg N n)).trans
      (prime_tail_sum_le N hN)
  have hfinite := one_sub_sum_le_prod_one_sub s (tailDefect N)
    (fun n _ => tailDefect_nonneg N n) (fun n _ => tailDefect_le_one N n)
  calc
    1 - 1 / ((N : ℝ) - 1) ≤ 1 - ∑ n ∈ s, tailDefect N n := by linarith
    _ ≤ ∏ n ∈ s, (1 - tailDefect N n) := hfinite
    _ = ∏ n ∈ s, ctpFactor (n + (N + 1)) := by
      apply Finset.prod_congr rfl
      intro n hn
      rw [ctpFactor_eq_one_sub_tailDefect]

theorem tailProduct_upper (N : ℕ) : tailProduct N ≤ 1 := by
  apply hasProd_le_of_prod_le (tailProduct_hasProd N)
  intro s
  exact Finset.prod_le_one
    (fun n _ => (ctpFactor_pos (n + (N + 1))).le)
    (fun n _ => ctpFactor_le_one (n + (N + 1)))

theorem prefixProduct_eq_range_product (N : ℕ) :
    prefixProduct N = ∏ n ∈ Finset.range (N + 1), ctpFactor n := by
  classical
  unfold prefixProduct
  rw [Nat.primesLE_eq_filter_range]
  simp only [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro n hn
  by_cases hp : n.Prime <;> by_cases h2 : 2 < n <;> simp [ctpFactor, hp, h2]

/-- The active prefix factor has the equivalent rational normalization used by later computation. -/
theorem prefix_factor_eq_rational {q : ℕ} (hq : 2 < q) :
    1 - 1 / ((q : ℝ) - 1) ^ 2 =
      (q : ℝ) * ((q : ℝ) - 2) / ((q : ℝ) - 1) ^ 2 := by
  have hq' : 2 < (q : ℝ) := by exact_mod_cast hq
  have hne : ((q : ℝ) - 1) ≠ 0 := by linarith
  field_simp
  ring

/-- Exact finite-prefix/tail factorization of the infinite product. -/
theorem Ctp_eq_prefix_mul_tail (N : ℕ) :
    Ctp = prefixProduct N * tailProduct N := by
  let s : Finset ℕ := Finset.range (N + 1)
  let t : Set ℕ := (s : Set ℕ)
  have hprefix := s.hasProd ctpFactor
  have htail : HasProd (ctpFactor ∘ Subtype.val : (↥(Set.compl t)) → ℝ)
      (tailProduct N) := by
    dsimp [t, s]
    have hset : Set.compl (↑(Finset.range (N + 1)) : Set ℕ) =
        {n | n ∉ Finset.range (N + 1)} := by
      ext n
      change (n ∉ Finset.range (N + 1)) ↔ (n ∉ Finset.range (N + 1))
      rfl
    rw [hset]
    change HasProd (ctpFactor ∘ Subtype.val : {n : ℕ // n ∉ Finset.range (N + 1)} → ℝ)
      (tailProduct N)
    rw [← (notMemRangeEquiv (N + 1)).symm.hasProd_iff]
    simpa only [Function.comp_def, coe_notMemRangeEquiv_symm] using tailProduct_hasProd N
  have hfull : HasProd ctpFactor ((∏ n ∈ s, ctpFactor n) * tailProduct N) :=
    hprefix.mul_compl htail
  rw [prefixProduct_eq_range_product]
  change (∏' n : ℕ, ctpFactor n) = (∏ n ∈ s, ctpFactor n) * tailProduct N
  exact hfull.tprod_eq

theorem prefixProduct_nonneg (N : ℕ) : 0 ≤ prefixProduct N := by
  rw [prefixProduct_eq_range_product]
  exact Finset.prod_nonneg fun n _ => (ctpFactor_pos n).le

theorem Ctp_prefix_tail_lower (N : ℕ) (hN : 3 ≤ N) :
    prefixProduct N * (1 - 1 / ((N : ℝ) - 1)) ≤ Ctp := by
  rw [Ctp_eq_prefix_mul_tail]
  exact mul_le_mul_of_nonneg_left (tailProduct_lower N hN) (prefixProduct_nonneg N)

theorem Ctp_prefix_tail_upper (N : ℕ) : Ctp ≤ prefixProduct N := by
  rw [Ctp_eq_prefix_mul_tail]
  simpa using mul_le_mul_of_nonneg_left (tailProduct_upper N) (prefixProduct_nonneg N)

/-- The fully symbolic enclosure for the exact gap-eight coefficient. -/
theorem C_eight_symbolic_enclosure (N : ℕ) (hN : 3 ≤ N) :
    2 * prefixProduct N * (1 - 1 / ((N : ℝ) - 1)) ≤ C 8 ∧
      C 8 ≤ 2 * prefixProduct N := by
  constructor
  · rw [C_eight]
    have h := mul_le_mul_of_nonneg_left (Ctp_prefix_tail_lower N hN) (show (0 : ℝ) ≤ 2 by norm_num)
    simpa only [mul_assoc] using h
  · rw [C_eight]
    have h := mul_le_mul_of_nonneg_left (Ctp_prefix_tail_upper N) (show (0 : ℝ) ≤ 2 by norm_num)
    simpa only [mul_assoc] using h

end Gap8
