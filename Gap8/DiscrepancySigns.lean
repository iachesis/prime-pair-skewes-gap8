import Gap8.Li2Scanner
import Gap8.FiniteProduct

namespace Gap8

/-- The transparent `2^128` scale shared by the C8 and Li2 endpoints. -/
def signScale : ℕ := 2 ^ 128

/-- The exact rational lower endpoint of the `C 8` enclosure. -/
def c8LowerRat : ℚ :=
  2 * ((Generated.expectedPrefixLo : ℚ) / signScale) * (1 - 1 / 65535)

/-- The exact rational upper endpoint of the `C 8` enclosure. -/
def c8UpperRat : ℚ :=
  2 * ((Generated.expectedPrefixHi : ℚ) / signScale)

/-- The transparent lower rational endpoint carried by one Li2 snapshot row. -/
def rowLi2Lower (row : Li2Snapshot) : ℚ := row.li2Lo

/-- The transparent upper rational endpoint carried by one Li2 snapshot row. -/
def rowLi2Upper (row : Li2Snapshot) : ℚ := row.li2Hi

/-- The exhaustive gap-8 event prefix ending at an arbitrary inclusive cutoff. -/
def gap8EventsThrough (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun p => decide (Pair 8 p)

theorem gap8EventsThrough_nodup (n : ℕ) : (gap8EventsThrough n).Nodup := by
  unfold gap8EventsThrough
  exact List.Nodup.filter _ List.nodup_range

/-- The finite-set count is the length of the same exhaustive filtered range. -/
theorem pairCount_eq_gap8EventsThrough_length (n : ℕ) :
    pairCount 8 n = (gap8EventsThrough n).length := by
  unfold pairCount
  rw [← List.toFinset_card_of_nodup (gap8EventsThrough_nodup n)]
  simp [gap8EventsThrough, List.toFinset_filter, List.toFinset_range]

theorem computedEvents_nodup : computedEvents.Nodup := by
  unfold computedEvents
  exact List.Nodup.filter _ List.nodup_range

/-- A structural count/index bridge for every member of the exhaustive event list. -/
theorem pairCount_eq_index_succ_of_computedEvents_get {j p : ℕ}
    (hget : computedEvents[j]? = some p) :
    pairCount 8 p = j + 1 := by
  have hj : j < computedEvents.length := (List.getElem?_eq_some_iff.mp hget).choose
  have hjValue : computedEvents[j] = p := (List.getElem?_eq_some_iff.mp hget).choose_spec
  have hpMem : p ∈ computedEvents := by
    rw [← hjValue]
    exact List.getElem_mem hj
  have hpPair : Pair 8 p := (mem_computedEvents_iff p).mp hpMem |>.2
  have hpBound : p < 42744 := (mem_computedEvents_iff p).mp hpMem |>.1
  have hidxLt : computedEvents.idxOf p < computedEvents.length :=
    List.idxOf_lt_length_of_mem hpMem
  have hidxEq : computedEvents.idxOf p = j := by
    apply (List.getElem?_inj hidxLt computedEvents_nodup).mp
    rw [List.getElem?_eq_getElem hidxLt, List.getElem_idxOf hidxLt]
    exact hget.symm
  have hdecomp : computedEvents = gap8EventsThrough p ++
      (List.map (fun x => p + 1 + x) (List.range (42744 - (p + 1)))).filter
        (fun q => decide (Pair 8 q)) := by
    have hsum : p + 1 + (42744 - (p + 1)) = 42744 := by omega
    have hrange : List.range 42744 = List.range (p + 1) ++
        List.map (fun x => p + 1 + x) (List.range (42744 - (p + 1))) := by
      simpa only [hsum] using
        (List.range_add (n := p + 1) (m := 42744 - (p + 1)))
    unfold computedEvents gap8EventsThrough
    rw [hrange, List.filter_append]
  have hpPrefix : p ∈ gap8EventsThrough p := by
    unfold gap8EventsThrough
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    simp [hpPair]
  have hidxPrefix : computedEvents.idxOf p = (gap8EventsThrough p).idxOf p := by
    rw [hdecomp, List.idxOf_append, if_pos hpPrefix]
  have hprefixShape : gap8EventsThrough p =
      ((List.range p).filter fun q => decide (Pair 8 q)) ++ [p] := by
    unfold gap8EventsThrough
    rw [show p + 1 = p.succ by omega, List.range_succ, List.filter_append]
    simp [hpPair]
  have hpNotEarlier : p ∉ (List.range p).filter fun q => decide (Pair 8 q) := by
    intro hpEarlier
    have : p ∈ List.range p := (List.mem_filter.mp hpEarlier).1
    exact (Nat.lt_irrefl p) (List.mem_range.mp this)
  have hidxFinal : (gap8EventsThrough p).idxOf p =
      ((List.range p).filter fun q => decide (Pair 8 q)).length := by
    rw [hprefixShape, List.idxOf_append, if_neg hpNotEarlier]
    simp
  have hlength : (gap8EventsThrough p).length =
      ((List.range p).filter fun q => decide (Pair 8 q)).length + 1 := by
    rw [hprefixShape]
    simp
  rw [pairCount_eq_gap8EventsThrough_length, hlength]
  omega

theorem indexedEventTargets_fst_ge {eventIndex : Nat} {events : List Nat}
    {target : Nat × Nat} (hmem : target ∈ indexedEventTargets eventIndex events) :
    eventIndex ≤ target.1 := by
  induction events generalizing eventIndex with
  | nil => simp [indexedEventTargets] at hmem
  | cons q qs ih =>
      simp only [indexedEventTargets, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · subst target
        exact Nat.le_refl _
      · have hge : eventIndex + 1 ≤ target.1 :=
          ih (eventIndex := eventIndex + 1) htail
        omega

theorem mem_indexedEventTargets_at (eventIndex i p : Nat) (events : List Nat) :
    (eventIndex + i, p) ∈ indexedEventTargets eventIndex events ↔ events[i]? = some p := by
  induction events generalizing eventIndex i p with
  | nil => simp [indexedEventTargets]
  | cons q qs ih =>
      cases i with
      | zero =>
          constructor
          · intro hmem
            simp only [indexedEventTargets, List.mem_cons, Prod.mk.injEq] at hmem
            rcases hmem with hhead | htail
            · simpa [hhead]
            · have hge := indexedEventTargets_fst_ge htail
              omega
          · intro hq
            simp only [List.getElem?_cons_zero] at hq
            change (eventIndex, p) ∈ (eventIndex, q) :: indexedEventTargets (eventIndex + 1) qs
            apply List.mem_cons.mpr
            left
            simp [Option.some.inj hq]
      | succ i =>
          have hne : eventIndex + (i + 1) ≠ eventIndex := by omega
          simp only [indexedEventTargets, List.mem_cons, Prod.mk.injEq, hne, false_and,
            false_or, List.getElem?_cons_succ]
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih (eventIndex + 1) i p

/-- The two identifying fields carried by each transparent integral snapshot row. -/
def snapshotTarget (row : Li2Snapshot) : Nat × Nat :=
  (row.eventIndex, row.lowerMember)

/-- The identifying fields determined by one zero-based authoritative event target. -/
def indexedTargetSnapshot (target : Nat × Nat) : Nat × Nat :=
  (target.1 + 1, target.2)

theorem snapshotTargets_eq_of_forall₂ {targets : List (Nat × Nat)} {rows : List Li2Snapshot}
    (hrows : List.Forall₂ SnapshotRowCorrect targets rows) :
    rows.map snapshotTarget = targets.map indexedTargetSnapshot := by
  induction hrows with
  | nil => rfl
  | cons hhead htail ih =>
      rcases hhead with ⟨hindex, hlower, hlo, hhi⟩
      simp [snapshotTarget, indexedTargetSnapshot, hindex, hlower, ih]

/-- Aggregate alignment plus its checked equality transfers the structural count bridge. -/
theorem expectedLi2Snapshot_pairCount_eq_eventIndex {row : Li2Snapshot}
    (hrow : row ∈ expectedLi2Snapshots) :
    pairCount 8 row.lowerMember = row.eventIndex := by
  have hmap : expectedLi2Snapshots.map snapshotTarget =
      (indexedEventTargets 0 computedEvents).map indexedTargetSnapshot := by
    rw [← computedLi2Snapshots_eq_expected]
    exact snapshotTargets_eq_of_forall₂ computedEventRows_exact
  have hrowTarget : snapshotTarget row ∈ expectedLi2Snapshots.map snapshotTarget :=
    List.mem_map.mpr ⟨row, hrow, rfl⟩
  rw [hmap] at hrowTarget
  rcases List.mem_map.mp hrowTarget with ⟨target, htargetMem, htargetEq⟩
  rcases target with ⟨i, p⟩
  change indexedTargetSnapshot (i, p) = snapshotTarget row at htargetEq
  change (i + 1, p) = (row.eventIndex, row.lowerMember) at htargetEq
  have hindex : i + 1 = row.eventIndex := congrArg Prod.fst htargetEq
  have hlower : p = row.lowerMember := congrArg Prod.snd htargetEq
  have hcomputedGet : computedEvents[i]? = some p := by
    apply (mem_indexedEventTargets_at 0 i p computedEvents).mp
    simpa using htargetMem
  have hcount := pairCount_eq_index_succ_of_computedEvents_get hcomputedGet
  calc
    pairCount 8 row.lowerMember = pairCount 8 p := by rw [hlower]
    _ = i + 1 := hcount
    _ = row.eventIndex := hindex

theorem signScale_eq_coefficientScale : signScale = coefficientScale := by
  norm_num [signScale, coefficientScale, coefficientBits]

theorem signScale_eq_li2Scale : signScale = 2 ^ li2Bits := by
  norm_num [signScale, li2Bits]

theorem c8LowerRat_nonneg : 0 ≤ (c8LowerRat : ℝ) := by
  norm_num [c8LowerRat, signScale, Generated.expectedPrefixLo]

theorem c8UpperRat_nonneg : 0 ≤ (c8UpperRat : ℝ) := by
  norm_num [c8UpperRat, signScale, Generated.expectedPrefixHi]

theorem c8LowerRat_le_C_eight : (c8LowerRat : ℝ) ≤ C 8 := by
  have h := C_eight_65536_enclosure.1
  simpa [c8LowerRat, signScale, coefficientScale, coefficientBits] using h

theorem C_eight_le_c8UpperRat : C 8 ≤ (c8UpperRat : ℝ) := by
  have h := C_eight_65536_enclosure.2
  simpa [c8UpperRat, signScale, coefficientScale, coefficientBits] using h

/-- The 640 input rows, retained as data-only tuples for closed natural arithmetic. -/
def expectedSignInputs : List (Nat × Nat × Nat × Nat) :=
  Generated.expectedLi2SnapshotData

def negativeSignInput (row : Nat × Nat × Nat × Nat) : Bool :=
  row.1 < 640 &&
    row.1 * signScale ^ 2 * 65535 <
      2 * Generated.expectedPrefixLo * 65534 * row.2.2.1

def positiveSignInput (row : Nat × Nat × Nat × Nat) : Bool :=
  row.1 == 640 &&
    2 * Generated.expectedPrefixHi * row.2.2.2 < row.1 * signScale ^ 2

/-- One closed certificate: sequential rows 1..640, 639 strict-negative checks, one positive. -/
def completeSignCheck : Bool :=
  expectedSignInputs.all (fun row =>
    if row.1 < 640 then negativeSignInput row else positiveSignInput row) &&
    (expectedSignInputs.length == 640 &&
      expectedSignInputs.map (fun row => row.1) == List.range' 1 640 1)

/-- Native equality for exact arithmetic over the 640 snapshot rows. -/
theorem completeSignCheck_eq_true : completeSignCheck = true := by
  native_decide

/-- The closed certificate covers exactly event indices `1, ..., 640`. -/
theorem completeSignCheck_coverage :
    expectedSignInputs.length = 640 ∧
      expectedSignInputs.map (fun row => row.1) = List.range' 1 640 1 := by
  have hcert := completeSignCheck_eq_true
  unfold completeSignCheck at hcert
  have hcoverage : (expectedSignInputs.length == 640 &&
      expectedSignInputs.map (fun row => row.1) == List.range' 1 640 1) = true :=
    ((Bool.and_eq_true _ _).mp hcert).2
  simpa using (Bool.and_eq_true _ _).mp hcoverage

theorem negative_margin_of_input {i llo : ℕ}
    (h : i * signScale ^ 2 * 65535 <
      2 * Generated.expectedPrefixLo * 65534 * llo) :
    (i : ℝ) < (c8LowerRat : ℝ) * ((llo : ℝ) / signScale) := by
  have hreal : ((i * signScale ^ 2 * 65535 : ℕ) : ℝ) <
      ((2 * Generated.expectedPrefixLo * 65534 * llo : ℕ) : ℝ) := by
    exact_mod_cast h
  norm_num [c8LowerRat, signScale, Generated.expectedPrefixLo] at hreal ⊢
  field_simp at hreal ⊢
  ring_nf at hreal ⊢
  nlinarith [hreal]

theorem positive_margin_of_input {i lhi : ℕ}
    (h : 2 * Generated.expectedPrefixHi * lhi < i * signScale ^ 2) :
    (c8UpperRat : ℝ) * ((lhi : ℝ) / signScale) < (i : ℝ) := by
  have hreal : ((2 * Generated.expectedPrefixHi * lhi : ℕ) : ℝ) <
      ((i * signScale ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h
  norm_num [c8UpperRat, signScale, Generated.expectedPrefixHi] at hreal ⊢
  field_simp at hreal ⊢
  ring_nf at hreal ⊢
  nlinarith [hreal]

theorem expectedLi2Snapshot_neg_of_index_lt_640 {row : Li2Snapshot}
    (hrow : row ∈ expectedLi2Snapshots) (hindex : row.eventIndex < 640) :
    D 8 row.lowerMember < 0 := by
  have hcert := completeSignCheck_eq_true
  unfold completeSignCheck at hcert
  have hall : expectedSignInputs.all (fun row =>
      if row.1 < 640 then negativeSignInput row else positiveSignInput row) = true :=
    ((Bool.and_eq_true _ _).mp hcert).1
  unfold expectedLi2Snapshots at hrow
  rcases List.mem_map.mp hrow with ⟨raw, hraw, rfl⟩
  rcases raw with ⟨i, p, llo, lhi⟩
  change i < 640 at hindex
  change D 8 p < 0
  have hcheck := List.all_eq_true.mp hall (i, p, llo, lhi) hraw
  simp only [hindex, ↓reduceIte] at hcheck
  simp only [negativeSignInput, Bool.and_eq_true] at hcheck
  have hcount := expectedLi2Snapshot_pairCount_eq_eventIndex
    (show (⟨i, p, dyadic128 llo, dyadic128 lhi⟩ : Li2Snapshot) ∈ expectedLi2Snapshots by
      apply List.mem_map.mpr
      exact ⟨(i, p, llo, lhi), hraw, rfl⟩)
  have hbounds := expectedLi2Snapshots_all_sound
    (show (⟨i, p, dyadic128 llo, dyadic128 lhi⟩ : Li2Snapshot) ∈ expectedLi2Snapshots by
      apply List.mem_map.mpr
      exact ⟨(i, p, llo, lhi), hraw, rfl⟩)
  rw [D, hcount]
  apply sub_neg.mpr
  calc
    (i : ℝ) < (c8LowerRat : ℝ) * ((dyadic128 llo : ℚ) : ℝ) := by
      convert negative_margin_of_input (of_decide_eq_true hcheck.2) using 1 <;>
        norm_num [dyadic128, signScale, li2Bits]
    _ ≤ C 8 * ((dyadic128 llo : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_right c8LowerRat_le_C_eight
        (by
          unfold dyadic128
          positivity)
    _ ≤ C 8 * li2 p := mul_le_mul_of_nonneg_left hbounds.1
      (c8LowerRat_nonneg.trans c8LowerRat_le_C_eight)

/-- Every authoritative row before event 640 has strictly negative discrepancy. -/
theorem earlier_expected_event_discrepancy_neg {row : Li2Snapshot}
    (hrow : row ∈ expectedLi2Snapshots) (hindex : row.eventIndex < 640) :
    D 8 row.lowerMember < 0 :=
  expectedLi2Snapshot_neg_of_index_lt_640 hrow hindex

/-- Lower interval arithmetic turns a strict product margin into a negative discrepancy. -/
theorem discrepancy_neg_of_bounds {p i : ℕ} {cLower lLower : ℝ}
    (hcount : pairCount 8 p = i)
    (hC : cLower ≤ C 8) (hL : lLower ≤ li2 p)
    (hc : 0 ≤ cLower) (hl : 0 ≤ lLower)
    (hmargin : (i : ℝ) < cLower * lLower) :
    D 8 p < 0 := by
  rw [D, hcount]
  apply sub_neg.mpr
  calc
    (i : ℝ) < cLower * lLower := hmargin
    _ ≤ C 8 * lLower := mul_le_mul_of_nonneg_right hC hl
    _ ≤ C 8 * li2 p := mul_le_mul_of_nonneg_left hL (hc.trans hC)

/-- Upper interval arithmetic turns a strict product margin into a positive discrepancy. -/
theorem discrepancy_pos_of_bounds {p i : ℕ} {cUpper lUpper : ℝ}
    (hcount : pairCount 8 p = i)
    (hC : C 8 ≤ cUpper) (hL : li2 p ≤ lUpper)
    (hCnonneg : 0 ≤ C 8) (hli2nonneg : 0 ≤ li2 p)
    (hmargin : cUpper * lUpper < (i : ℝ)) :
    0 < D 8 p := by
  rw [D, hcount]
  apply sub_pos.mpr
  calc
    C 8 * li2 p ≤ cUpper * li2 p := mul_le_mul_of_nonneg_right hC hli2nonneg
    _ ≤ cUpper * lUpper :=
      mul_le_mul_of_nonneg_left hL (hCnonneg.trans hC)
    _ < (i : ℝ) := hmargin

theorem D_8_42719_neg : D 8 42719 < 0 := by
  apply expectedLi2Snapshot_neg_of_index_lt_640 expectedLi2Snapshot639_mem
  norm_num [expectedLi2Snapshot639]

theorem D_8_42743_pos : 0 < D 8 42743 := by
  have hcert := completeSignCheck_eq_true
  unfold completeSignCheck at hcert
  have hall : expectedSignInputs.all (fun row =>
      if row.1 < 640 then negativeSignInput row else positiveSignInput row) = true :=
    ((Bool.and_eq_true _ _).mp hcert).1
  have hrow := expectedLi2Snapshot640_mem
  unfold expectedLi2Snapshots at hrow
  rcases List.mem_map.mp hrow with ⟨raw, hraw, hrawEq⟩
  rcases raw with ⟨i, p, llo, lhi⟩
  have hcheck := List.all_eq_true.mp hall (i, p, llo, lhi) hraw
  have hrawEq' :
      (⟨i, p, dyadic128 llo, dyadic128 lhi⟩ : Li2Snapshot) = expectedLi2Snapshot640 := hrawEq
  injection hrawEq' with hi hp hlo hhi
  norm_num [expectedLi2Snapshot640, dyadic128] at hi hp hlo hhi
  subst i
  subst p
  have hlhi : lhi = 164814608875007738220864071355407300103880 := by
    exact_mod_cast hhi
  subst lhi
  norm_num [positiveSignInput] at hcheck
  apply discrepancy_pos_of_bounds pairCount_8_42743_eq_640 C_eight_le_c8UpperRat
    li2_42743_enclosure.2
    C_eight_pos.le (li2_nonneg (by norm_num))
  convert positive_margin_of_input hcheck using 1 <;>
    norm_num [dyadic128, signScale, li2Bits]

theorem expected_snapshot_exists_of_computed_get {j p : ℕ}
    (hget : computedEvents[j]? = some p) :
    ∃ row ∈ expectedLi2Snapshots, row.eventIndex = j + 1 ∧ row.lowerMember = p := by
  have hmap : expectedLi2Snapshots.map snapshotTarget =
      (indexedEventTargets 0 computedEvents).map indexedTargetSnapshot := by
    rw [← computedLi2Snapshots_eq_expected]
    exact snapshotTargets_eq_of_forall₂ computedEventRows_exact
  have htarget : (j, p) ∈ indexedEventTargets 0 computedEvents := by
    simpa using (mem_indexedEventTargets_at 0 j p computedEvents).mpr hget
  have hmapped : indexedTargetSnapshot (j, p) ∈
      (indexedEventTargets 0 computedEvents).map indexedTargetSnapshot :=
    List.mem_map.mpr ⟨(j, p), htarget, rfl⟩
  rw [← hmap] at hmapped
  rcases List.mem_map.mp hmapped with ⟨row, hrow, hEq⟩
  change snapshotTarget row = indexedTargetSnapshot (j, p) at hEq
  change (row.eventIndex, row.lowerMember) = (j + 1, p) at hEq
  exact ⟨row, hrow, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩

theorem earlier_pair_discrepancy_nonpositive {q : ℕ}
    (hq : q < 42743) (hpair : Pair 8 q) : D 8 q ≤ 0 := by
  have hmem : q ∈ computedEvents :=
    (mem_computedEvents_iff q).mpr ⟨hq.trans (by norm_num), hpair⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjValue⟩
  have hget : computedEvents[j]? = some q := by
    rw [List.getElem?_eq_getElem hj, hjValue]
  rcases expected_snapshot_exists_of_computed_get hget with ⟨row, hrow, hindex, hlower⟩
  have hjlt : j < 639 := by
    have hjle : j ≤ 639 := by
      rw [computedEvents_length_eq_640] at hj
      omega
    by_contra hnot
    have hjEq : j = 639 := by omega
    have hlast : computedEvents[j]? = some 42743 := by
      rw [hjEq]
      exact computedEvents_getElem_639_eq_42743
    have hqEq : q = 42743 := Option.some.inj (hget.symm.trans hlast)
    omega
  have hneg := expectedLi2Snapshot_neg_of_index_lt_640 hrow (by rw [hindex]; omega)
  rw [hlower] at hneg
  exact hneg.le

theorem gap8_first_crossing_with_count : FirstCrossingWithCount 8 42743 640 := by
  refine ⟨?_, pairCount_8_42743_eq_640⟩
  refine ⟨candidatePair, D_8_42743_pos, ?_⟩
  intro q hq hpair
  exact earlier_pair_discrepancy_nonpositive hq hpair

end Gap8
