import Gap8.Definitions
import Gap8.Generated.EventData

namespace Gap8

/-- The authoritative exhaustive finite computation of all gap-8 lower members below 42744. -/
def computedEvents : List ℕ :=
  (List.range 42744).filter fun p => decide (Pair 8 p)

/-- The endpoint is checked by proof-producing primality normalization. -/
theorem candidatePair : Pair 8 42743 := by
  constructor <;> norm_num [Pair]

/-- Audit data is only a candidate certificate; this exhaustive Lean computation checks it. -/
theorem generatedEvents_eq_computed :
    Generated.generatedEvents = computedEvents := by
  native_decide

/-- Membership in the authoritative exhaustive list is exactly the bounded pair predicate. -/
theorem mem_computedEvents_iff (q : ℕ) :
    q ∈ computedEvents ↔ q < 42744 ∧ Pair 8 q := by
  simp [computedEvents]

/-- The checked complete finite prefix has 640 events. -/
theorem computedEvents_length_eq_640 : computedEvents.length = 640 := by
  rw [← generatedEvents_eq_computed]
  native_decide

/-- The penultimate event in the checked complete finite prefix. -/
theorem computedEvents_getElem_638_eq_42719 : computedEvents[638]? = some 42719 := by
  rw [← generatedEvents_eq_computed]
  native_decide

/-- The final event in the checked complete finite prefix. -/
theorem computedEvents_getElem_639_eq_42743 : computedEvents[639]? = some 42743 := by
  rw [← generatedEvents_eq_computed]
  native_decide

/-- The count definition agrees with the exhaustive lower-member list at the final cutoff. -/
theorem pairCount_8_42743_eq_computedEvents_length :
    pairCount 8 42743 = computedEvents.length := by
  native_decide

/-- The complete finite-prefix count at the candidate event, derived from the checked list. -/
theorem pairCount_8_42743_eq_640 : pairCount 8 42743 = 640 := by
  rw [pairCount_8_42743_eq_computedEvents_length, computedEvents_length_eq_640]

/-- The count definition agrees with the exhaustive lower-member list just before the final gap. -/
theorem pairCount_8_42719_eq_639 : pairCount 8 42719 = 639 := by
  native_decide

/-- The candidate certificate has no member in the open interval between its last two events. -/
theorem generatedEvents_between_last_two_eq_nil :
    Generated.generatedEvents.filter (fun p => decide (42719 < p ∧ p < 42743)) = [] := by
  native_decide

/-- There is no gap-8 pair lower member strictly between the final two checked events. -/
theorem no_pair_between_42719_and_42743 :
    ¬ ∃ q, 42719 < q ∧ q < 42743 ∧ Pair 8 q := by
  rintro ⟨q, hLower, hUpper, hPair⟩
  have hMem : q ∈ computedEvents :=
    (mem_computedEvents_iff q).mpr ⟨hUpper.trans (by decide), hPair⟩
  rw [← generatedEvents_eq_computed] at hMem
  have hFiltered :
      q ∈ Generated.generatedEvents.filter (fun p => decide (42719 < p ∧ p < 42743)) :=
    List.mem_filter.mpr ⟨hMem, by simp [hLower, hUpper]⟩
  rw [generatedEvents_between_last_two_eq_nil] at hFiltered
  simp at hFiltered

end Gap8
