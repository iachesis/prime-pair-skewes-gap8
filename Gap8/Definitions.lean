import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime

namespace Gap8

/-- `p` is the lower member of a prime pair separated by `h`. -/
def Pair (h p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + h)

/-- The standard decidable instance inherited from concrete natural primality. -/
instance (h p : ℕ) : Decidable (Pair h p) := by
  unfold Pair
  infer_instance

/-- The number of gap-`h` prime-pair lower members through `n`, inclusive. -/
def pairCount (h n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => Pair h p).card

end Gap8
