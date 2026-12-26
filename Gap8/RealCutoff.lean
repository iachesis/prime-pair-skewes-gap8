import Gap8.DiscrepancySigns

namespace Gap8

/-- The finite set of gap-`h` pair lower members at the direct real cutoff `x`.
The natural floor is used only as a finite search bound; membership retains the
authoritative real inequality. -/
noncomputable def realPairSet (h : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter fun p => (p : ℝ) ≤ x ∧ Pair h p

/-- The real-cutoff pair count defined from `realPairSet`. -/
noncomputable def pairCountReal (h : ℕ) (x : ℝ) : ℕ :=
  (realPairSet h x).card

theorem mem_realPairSet_iff {h p : ℕ} {x : ℝ} (_hx : 0 ≤ x) :
    p ∈ realPairSet h x ↔ (p : ℝ) ≤ x ∧ Pair h p := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · rintro ⟨hpx, hpair⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range_succ_iff.mpr (Nat.le_floor hpx), hpx, hpair⟩

/-- The floor identity is derived from the direct real-cutoff definition. -/
theorem pairCountReal_eq_pairCount_floor {h : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    pairCountReal h x = pairCount h ⌊x⌋₊ := by
  unfold pairCountReal realPairSet pairCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  have hple : p ≤ ⌊x⌋₊ := Finset.mem_range_succ_iff.mp hp
  have hpx : (p : ℝ) ≤ x :=
    (Nat.cast_le.mpr hple).trans (Nat.floor_le hx)
  simp [hpx]

/-- A natural cutoff is a special case of the direct real-cutoff count. -/
theorem pairCountReal_nat {h n : ℕ} :
    pairCountReal h (n : ℝ) = pairCount h n := by
  rw [pairCountReal_eq_pairCount_floor (by positivity)]
  norm_num

/-- The direct real-cutoff discrepancy for the inclusive count. -/
noncomputable def DReal (h : ℕ) (x : ℝ) : ℝ :=
  (pairCountReal h x : ℝ) - C h * li2 x

theorem DReal_nat {h n : ℕ} : DReal h (n : ℝ) = D h n := by
  simp [DReal, D, pairCountReal_nat]

/-- If `p` is a greatest pair lower member at or below `x`, the real and
natural counts agree at `p`. -/
theorem pairCountReal_eq_pairCount_of_greatest {h p : ℕ} {x : ℝ}
    (hp : p ∈ realPairSet h x)
    (hgreatest : ∀ q : ℕ, q ∈ realPairSet h x → q ≤ p) :
    pairCountReal h x = pairCount h p := by
  apply congrArg Finset.card
  apply Finset.ext
  intro q
  constructor
  · intro hq
    have hqSem := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range_succ_iff.mpr (hgreatest q hq), hqSem.2⟩
  · intro hq
    rcases Finset.mem_filter.mp hq with ⟨hqle, hqpair⟩
    have hpSem := Finset.mem_filter.mp hp |>.2
    exact (mem_realPairSet_iff (show 0 ≤ x by
      exact le_trans (by positivity : (0 : ℝ) ≤ p) hpSem.1)).mpr
      ⟨(Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hqle)).trans hpSem.1, hqpair⟩

/-- The exact continuous-cutoff predicate for the first crossing. -/
def IsFirstRealCrossing (h s : ℕ) : Prop :=
  Pair h s ∧
  DReal h (s : ℝ) > 0 ∧
  ∀ x : ℝ, 2 ≤ x → x < s → DReal h x ≤ 0

/-- Earlier pair-point nonpositivity suffices for every real cutoff below `s`. -/
theorem pair_point_sufficiency {h s : ℕ}
    (hC : 0 < C h)
    (hpairs : ∀ p < s, Pair h p → D h p ≤ 0) :
    ∀ x : ℝ, 2 ≤ x → x < s → DReal h x ≤ 0 := by
  intro x hx2 hxs
  by_cases hnonempty : (realPairSet h x).Nonempty
  · let p := (realPairSet h x).max' hnonempty
    have hpMem : p ∈ realPairSet h x := Finset.max'_mem _ _
    have hpSem := (mem_realPairSet_iff (by linarith : 0 ≤ x)).mp hpMem
    have hpLtReal : (p : ℝ) < (s : ℝ) := hpSem.1.trans_lt hxs
    have hpLt : p < s := by exact_mod_cast hpLtReal
    have hcount : pairCountReal h x = pairCount h p :=
      pairCountReal_eq_pairCount_of_greatest hpMem (fun q hq => Finset.le_max' _ q hq)
    have hli2 : li2 (p : ℝ) ≤ li2 x :=
      li2_monotoneOn (show (p : ℝ) ∈ Set.Ici 2 by
        change (2 : ℝ) ≤ (p : ℝ)
        exact_mod_cast hpSem.2.1.two_le)
        (show x ∈ Set.Ici 2 from hx2) hpSem.1
    have hbenchmark : C h * li2 (p : ℝ) ≤ C h * li2 x :=
      mul_le_mul_of_nonneg_left hli2 hC.le
    calc
      DReal h x = (pairCount h p : ℝ) - C h * li2 x := by rw [DReal, hcount]
      _ ≤ (pairCount h p : ℝ) - C h * li2 (p : ℝ) := sub_le_sub_left hbenchmark _
      _ = D h p := rfl
      _ ≤ 0 := hpairs p hpLt hpSem.2
  · have hempty : realPairSet h x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    have hcount : pairCountReal h x = 0 := by simp [pairCountReal, hempty]
    rw [DReal, hcount]
    simp only [Nat.cast_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hC.le (li2_nonneg hx2))

/-- The pair-point first-crossing theorem presents as a real-cutoff
first crossing once the coefficient is positive. -/
theorem IsFirstCrossing.toIsFirstRealCrossing {h s : ℕ}
    (hfirst : IsFirstCrossing h s) (hC : 0 < C h) :
    IsFirstRealCrossing h s := by
  refine ⟨hfirst.1, ?_, pair_point_sufficiency hC hfirst.2.2⟩
  rw [DReal_nat]
  exact hfirst.2.1

theorem gap8_first_real_crossing : IsFirstRealCrossing 8 42743 := by
  exact gap8_first_crossing_with_count.1.toIsFirstRealCrossing C_eight_pos

end Gap8
