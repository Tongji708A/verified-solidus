namespace VerifiedSolidus.LogarithmicPVORMCost

/-- Slots touched by one PVORM root-to-leaf path of depth `d` with bucket width `B`. -/
def pvormSlots (B d : Nat) : Nat := B * (d + 1)

/-- Slots touched by a linear scan of every node in a full binary tree of depth `d`. -/
def fullTreeSlots (B d : Nat) : Nat := B * (2 ^ (d + 1) - 1)

/-- `d = 2 + k` form of `tree_nodes_exceed_path_length`, used as the induction carrier. -/
theorem tree_nodes_exceed_path_length_shift (k : Nat) :
    (2 + k) + 1 < 2 ^ ((2 + k) + 1) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt : (2 + k) + 1 + 1 < 2 ^ ((2 + k) + 1) :=
      (Nat.lt_sub_iff_add_lt (a := (2 + k) + 1) (b := 1) (c := 2 ^ ((2 + k) + 1))).mp ih
    apply (Nat.lt_sub_iff_add_lt (a := (2 + (k + 1)) + 1) (b := 1)
      (c := 2 ^ ((2 + (k + 1)) + 1))).mpr
    have hpos : 0 < 2 ^ ((2 + k) + 1) := Nat.two_pow_pos ((2 + k) + 1)
    have hmul : 2 ^ ((2 + k) + 1) * 1 < 2 ^ ((2 + k) + 1) * 2 :=
      Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2) hpos
    have hexp : (2 + (k + 1)) + 1 = ((2 + k) + 1) + 1 := by omega
    calc
      (2 + (k + 1)) + 1 + 1 = ((2 + k) + 2) + 1 := by omega
      _ ≤ 2 ^ ((2 + k) + 1) * 1 := by
        rw [Nat.mul_one]
        exact Nat.succ_le_of_lt hlt
      _ < 2 ^ ((2 + k) + 1) * 2 := hmul
      _ = 2 ^ ((2 + (k + 1)) + 1) := by
        rw [hexp]
        exact (Nat.pow_succ 2 (((2 + k) + 1))).symm

/-- A root-to-leaf path is strictly shorter than the full node set once depth is at least 2. -/
theorem tree_nodes_exceed_path_length (d : Nat) (hd : 2 ≤ d) :
    d + 1 < 2 ^ (d + 1) - 1 := by
  rcases Nat.exists_eq_add_of_le hd with ⟨k, rfl⟩
  exact tree_nodes_exceed_path_length_shift k

/-- For a positive bucket width and depth at least 2, the path proof is smaller than a full scan. -/
theorem pvorm_strictly_smaller_than_full_scan (B d : Nat) (hB : 1 ≤ B) (hd : 2 ≤ d) :
    pvormSlots B d < fullTreeSlots B d := by
  unfold pvormSlots fullTreeSlots
  exact Nat.mul_lt_mul_of_pos_left (tree_nodes_exceed_path_length d hd) hB

/-- Depth 16 and bucket width 4: 68 path slots against 524284 full-tree slots. -/
theorem concrete_64k_accounts_speedup :
    pvormSlots 4 16 < fullTreeSlots 4 16 := by
  decide

/-- Every leaf index below `2 ^ d` falls in the same root bucket. -/
theorem ancestor_prefix_match_root (d leaf leaf' : Nat)
    (h : leaf < 2 ^ d) (h' : leaf' < 2 ^ d) :
    leaf / 2 ^ d = leaf' / 2 ^ d := by
  rw [Nat.div_eq_of_lt h, Nat.div_eq_of_lt h']

/-- The bottom level is the leaf index itself. -/
theorem leaf_bucket_unique_at_bottom (leaf : Nat) :
    leaf / 2 ^ 0 = leaf := by
  simp

end VerifiedSolidus.LogarithmicPVORMCost
