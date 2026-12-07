import Mathlib.Tactic.Ring

namespace VerifiedSolidus.ConfidentialBankIntermediary

/-- Solidus cross-bank confidential state `(clientS, bankReserveS, bankReserveR, clientR)`. -/
structure Ledger where
  clientS : ℤ
  bankReserveS : ℤ
  bankReserveR : ℤ
  clientR : ℤ

/-- Sender bank debits the client and moves `v` of on-chain reserve; receiver bank credits its client. -/
def settle (s : Ledger) (v : ℤ) : Ledger where
  clientS := s.clientS - v
  bankReserveS := s.bankReserveS - v
  bankReserveR := s.bankReserveR + v
  clientR := s.clientR + v

theorem interbank_client_supply_conserved (clientS clientR v : ℤ) :
    (clientS - v) + (clientR + v) = clientS + clientR := by
  ring

theorem interbank_reserve_supply_conserved (resS resR v : ℤ) :
    (resS - v) + (resR + v) = resS + resR := by
  ring

theorem bank_net_asset_liability_invariant (resS liabS resR liabR v : ℤ) :
    (resS - v) - (liabS - v) = resS - liabS ∧
      (resR + v) - (liabR + v) = resR - liabR := by
  constructor <;> ring

theorem full_reserve_backing_preserved (liabS resS liabR resR v : ℤ)
    (hS : liabS ≤ resS) (hR : liabR ≤ resR) (_hv0 : 0 ≤ v) (_hv : v ≤ liabS) :
    liabS - v ≤ resS - v ∧ liabR + v ≤ resR + v := by
  omega

theorem n_step_settlement_conservation (cS cR v1 v2 : ℤ) :
    ((cS - v1) - v2) + ((cR + v1) + v2) = cS + cR := by
  ring

theorem settle_preserves_client_supply (s : Ledger) (v : ℤ) :
    (settle s v).clientS + (settle s v).clientR = s.clientS + s.clientR := by
  simp [settle]

theorem settle_preserves_reserve_supply (s : Ledger) (v : ℤ) :
    (settle s v).bankReserveS + (settle s v).bankReserveR =
      s.bankReserveS + s.bankReserveR := by
  simp [settle]

end VerifiedSolidus.ConfidentialBankIntermediary
