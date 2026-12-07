import Mathlib.Tactic.Ring

namespace VerifiedSolidus.PVORMPathBucketStash

/-- A PVORM bucket slot is a real-account flag paired with an integer balance.
Dummy slots may carry ciphertext-shaped garbage; only real slots contribute. -/
def slotVal (r : Bool × ℤ) : ℤ :=
  if r.1 then r.2 else 0

theorem dummy_slot_contributes_zero (garbageBal : ℤ) :
    slotVal (false, garbageBal) = 0 :=
  rfl

theorem real_slot_contributes_balance (b : ℤ) :
    slotVal (true, b) = b :=
  rfl

theorem two_slot_swap_eviction_conserves_sum (r1 r2 : Bool × ℤ) :
    slotVal r1 + slotVal r2 = slotVal r2 + slotVal r1 := by
  ring

theorem four_slot_path_eviction_permutation (a b c d : Bool × ℤ) :
    slotVal a + slotVal b + slotVal c + slotVal d =
      slotVal c + slotVal a + slotVal d + slotVal b := by
  ring

theorem intra_bank_transfer_conserves_pvorm_sum (bS bR v d1 d2 : ℤ) :
    slotVal (true, bS - v) + slotVal (true, bR + v) + slotVal (false, d1) =
      slotVal (true, bS) + slotVal (true, bR) + slotVal (false, d2) := by
  simp only [slotVal, ite_true, ite_false, Bool.false_eq_true]
  ring

end VerifiedSolidus.PVORMPathBucketStash
