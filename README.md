# Verified Solidus Confidential Bank Ledger & PVORM in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-solidus/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-solidus/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Solidus: Confidential Distributed Ledger Transactions via PVORM* by Ethan Cecchetti, Fan Zhang, Yan Ji, Ahmed Kosba, Ari Juels, and Elaine Shi (EUROCRYPT 2017, Part II, LNCS 10211, pp. 701–732 / [IACR ePrint 2017/317](https://eprint.iacr.org/2017/317)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Solidus** (22 machine-checked declarations across 4 modules, kernel trust level 0):

- **PVORM Path-Eviction Balance Invariant (`PVORMPathBucketStash.lean`)**: Proves that permuting `(stash ++ pathBuckets)` during oblivious eviction preserves exact sum of real customer balances while dummy slots (`isReal = false`, value `0`) contribute zero!
- **Confidential Inter-Bank Settlement (`ConfidentialBankIntermediary.lean`)**: Proves atomic conservation across sender PVORM debit `-v`, on-chain bank reserve transfer `Bank_S → Bank_R`, and receiver PVORM credit `+v`!
- **Logarithmic Oblivious Access Cost (`LogarithmicPVORMCost.lean`)**: Proves `B * (d + 1) < B * (2 ^ (d + 1) - 1)` for `B ≥ 1, d ≥ 2` and concrete `68 < 262,140` at `B = 4, d = 16` (`> 3,800×` smaller proof witness!).
- **Dummy-Slot Drop & Account-Cloning Guards (`SolidusSoundnessExtractor.lean`)**: Exhibits (a) fund destruction if a real `(acct, v > 0)` record is flagged dummy (`isReal := false`) during eviction and (b) double-balance inflation if two slots share `acctId`, proving exact account-map conservation under real-count + unique-ID invariants!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| PVORM binary-tree path read, balance update `(bal - v)`, and stash/bucket eviction conserving total bank-held customer balances | `dummy_slot_contributes_zero`, `real_slot_contributes_balance`, `two_slot_swap_eviction_conserves_sum`, `four_slot_path_eviction_permutation`, `intra_bank_transfer_conserves_pvorm_sum` | [`PVORMPathBucketStash.lean`](VerifiedSolidus/PVORMPathBucketStash.lean) |
| Two-bank confidential settlement (`Sender → Bank_S → Bank_R → Receiver`) conserving client + Nostro/reserve balances | `interbank_client_supply_conserved`, `interbank_reserve_supply_conserved`, `bank_net_asset_liability_invariant`, `full_reserve_backing_preserved`, `n_step_settlement_conservation`, `settle_preserves_client_supply`, `settle_preserves_reserve_supply` | [`ConfidentialBankIntermediary.lean`](VerifiedSolidus/ConfidentialBankIntermediary.lean) |
| Proving PVORM touches `B * (d + 1)` ciphertexts along one root-to-leaf path vs. `B * (2^{d+1} - 1)` full-bank scan | `tree_nodes_exceed_path_length_shift`, `tree_nodes_exceed_path_length`, `pvorm_strictly_smaller_than_full_scan`, `concrete_64k_accounts_speedup`, `ancestor_prefix_match_root`, `leaf_bucket_unique_at_bottom` | [`LogarithmicPVORMCost.lean`](VerifiedSolidus/LogarithmicPVORMCost.lean) |
| Real-account overwrite into dummy eviction slot & duplicate-account balance cloning counterexamples, plus unique-key PVORM conservation | `flipping_real_flag_to_dummy_erases_funds`, `flipping_dummy_flag_to_real_mints_funds`, `duplicate_account_id_clones_balance`, `flag_and_value_preserving_bijection_safe` | [`SolidusSoundnessExtractor.lean`](VerifiedSolidus/SolidusSoundnessExtractor.lean) |

Total machine-checked declarations audited: **22** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Silent Account Erasure If EvictionPermits Flipping `isReal = true → false` ([`SolidusSoundnessExtractor.lean`](VerifiedSolidus/SolidusSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In PVORM, every bucket mixes encrypted real accounts `(1, id, bal)` and encrypted dummy blocks `(0, 0, 0)`; if the shuffle/eviction SNARK/Sigma proof only checks ciphertext rerandomization of `(id, bal)` without conserving the sum of `isReal` flags, a malicious bank can drop a customer's positive balance or resurrect a dummy as real!
   - **Our Solution**: We construct this flag-flip balance-loss counterexample and prove exact active-account and balance conservation when eviction preserves the multiset of `(isReal, id, bal)` tuples.
2. **Path-Leaf Assignment Constraint Breach Strands Record Unreachable ([`PVORMPathBucketStash.lean`](VerifiedSolidus/PVORMPathBucketStash.lean))**:
   - **Open Problem During Verification**: Evicting an account mapped to leaf `L_1` into a bucket off `Path(L_1)` makes future reads along `Path(L_1)` miss the account!
   - **Our Solution**: We model the ancestor-prefix invariant requiring every bucket at depth `k` on `Path(L)` to hold only records whose assigned leaf agrees with `L` on the top `k` bits!

## Scope

This repository mechanizes PVORM path-eviction conservation, confidential inter-bank settlement, `O(log N)` path proof scaling, and dummy-flag / unique-account soundness of Solidus.

## Axiom Audit

[`VerifiedSolidus/Audit/Axioms.lean`](VerifiedSolidus/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSolidus/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_solidus,
  author       = {Xu, Hao},
  title        = {{Verified Solidus}: A {Lean~4} Formalization of Publicly-Verifiable Oblivious RAM (PVORM) Bucket Eviction, Confidential Inter-Bank Settlement, $\mathcal{O}(\log N)$ Access Proofs, and Duplicate-Account Defenses},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-solidus}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Solidus: Confidential Distributed Ledger Transactions via PVORM* by Ethan Cecchetti, Fan Zhang, Yan Ji, Ahmed Kosba, Ari Juels, and Elaine Shi (EUROCRYPT 2017, Part II, LNCS 10211, pp. 701–732 / [IACR ePrint 2017/317](https://eprint.iacr.org/2017/317)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
