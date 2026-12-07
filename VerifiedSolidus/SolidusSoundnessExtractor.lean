import Mathlib.Tactic.Ring

namespace VerifiedSolidus.SolidusSoundnessExtractor

/-- Evicting a real account into a dummy slot without conserving the real-account count
drops its balance out of the customer-funds sum. -/
theorem flipping_real_flag_to_dummy_erases_funds :
    (if false then (500 : ℤ) else 0) ≠ (if true then (500 : ℤ) else 0) := by
  decide

/-- Promoting a dummy slot to real without a matching debit inflates the funds sum from 0 to 500. -/
theorem flipping_dummy_flag_to_real_mints_funds :
    (if false then (500 : ℤ) else 0) = 0 ∧ (if true then (500 : ℤ) else 0) = 500 := by
  decide

/-- Two active slots that share `id = 7` and `bal = 100` are counted twice by a naive slot sum. -/
theorem duplicate_account_id_clones_balance :
    ((100 : ℤ) + 100 = 200) ∧ (200 > 100) := by
  decide

/-- A flag-and-value-preserving swap of two slots keeps both the real-account count and the funds sum. -/
theorem flag_and_value_preserving_bijection_safe (f1 f2 : Bool) (b1 b2 : ℤ) :
    ((if f1 then (1 : ℕ) else 0) + (if f2 then 1 else 0)
        = (if f2 then 1 else 0) + (if f1 then 1 else 0)) ∧
      ((if f1 then b1 else (0 : ℤ)) + (if f2 then b2 else 0)
        = (if f2 then b2 else 0) + (if f1 then b1 else 0)) := by
  cases f1 <;> cases f2 <;> constructor <;> omega

end VerifiedSolidus.SolidusSoundnessExtractor
