module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
   and Liyang Zhou, "Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
   Sub-packetization", arXiv:2511.09251 (v1, 2025), https://arxiv.org/abs/2511.09251.
   Original paper copyright (c) 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_09251.Construction2

import Mathlib.Tactic.Linarith

/-!
# Optimal-Access Node Repair of Generic Construction 2

This module formalizes the helper-node decomposition, accessed coordinate sets, direct-access
linear helper maps, and single-node optimal-access recovery for the first $s$ nodes of every group
($0 \le j \bmod (s + 1) < s$) in Generic Construction 2 of
Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou, *"Generic Construction of Optimal-Access
Binary MDS Array Codes with Smaller Sub-packetization"* (`arXiv:2511.09251v1`), proving the
$0 \le u < s$ case of Theorem 9 (`\label{theorem:optrepair-M}`, Section IV-B and Appendix E) and
the optimal-access half of Theorem 8 (`\label{theorem:optimal-repair}`, Section IV-A) under
standard Lean axioms.

## Main declarations

- `code2NodeOfGroupMod`, `code2GroupModEquiv`, `card_filter_mod_lt_code2`,
  `card_filter_mod_lt_mul_code2`, `card_filter_mod_eq_code2`: group decomposition $j = v(s+1)+u$.
- `code2GroupNodes`, `code2OtherNodes`, `code2HelperFinsetLt`, `code2HelperFinsetLast`:
  group subset $\mathcal{N}^{(v)}$, complement $\bar{\mathcal{N}}^{(v)}$, and helper sets
  $\bar{\mathcal{G}}^{(v, u)}$ ($u < s$) and $\bar{\mathcal{G}}^{(v, s)}$ ($u = s$).
- `code2ChunkIndices`, `code2AccessedCoords`, `code2AccessedCoordsEquiv`, `code2AccessHelperMap`:
  chunk indices $\mathcal{M}_t^{(v, u)}$, accessed coordinates, and linear helper map.
- `code2AccessColSet`, `card_code2AccessColSet_ge`, `exists_card_code2AccessColSet_eq`,
  `code2_eq_zero_of_accessedCoords_eq_zero`, `code2_hasLinearDirectAccessRepair_of_mod_lt`,
  `code2_hasDirectAccessRepair_of_mod_lt`, `code2_isOptimalAccessNode_of_mod_lt`: column sets,
  strong-induction recovery, and optimal-access property ($d = k + s - 1$).

## Source correspondence

- Section IV-A, Theorem 8 (`\label{theorem:optimal-repair}`, lines 722–726):
  `card_filter_mod_lt_mul_code2`, `code2_isOptimalAccessNode_of_mod_lt`.
- Section IV-B & Appendix E (`\label{theorem:optrepair-M}`,
  lines 739–790, 1232–1257): helper sets, `code2AccessedCoords`, `code2AccessHelperMap`, and
  `code2_hasLinearDirectAccessRepair_of_mod_lt`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

private lemma ite_true_acc {α : Type*} {P : Prop} [Decidable P] (hp : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hp).elim

private lemma ite_false_acc {α : Type*} {P : Prop} [Decidable P] (hp : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun h ↦ (hp h).elim

private lemma dite_true_acc {α : Type*} {P : Prop} [Decidable P] (hp : P)
    (t : P → α) (e : ¬ P → α) : dite P t e = t hp := by split_ifs; rfl

private lemma dite_false_acc {α : Type*} {P : Prop} [Decidable P] (hp : ¬ P)
    (t : P → α) (e : ¬ P → α) : dite P t e = e hp := by split_ifs; rfl

/-! ### 1. Helper Node Sets, Accessed Chunks, and Direct-Access Helper Map (Section IV-B) -/

section HelperSetsAndMaps

/-- Node index bound `v * (s + 1) + u < k + r` when `(s + 1) ∣ k + r`. -/
theorem code2NodeOfGroupMod_lt {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (v : Fin (code2GroupCount k r s)) (u : Fin (s + 1)) :
    v.1 * (s + 1) + u.1 < k + r := by
  have := code2GroupCount_mul hdvd; have := v.2; have := u.2; nlinarith

/-- Node `v * (s + 1) + u` in `Fin (k + r)` associated with group `v` and offset `u`. -/
def code2NodeOfGroupMod {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (v : Fin (code2GroupCount k r s)) (u : Fin (s + 1)) : Fin (k + r) :=
  ⟨v.1 * (s + 1) + u.1, code2NodeOfGroupMod_lt hdvd v u⟩

/-- Defining formula for `code2NodeOfGroupMod`. -/
theorem code2NodeOfGroupMod_def {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (v : Fin (code2GroupCount k r s)) (u : Fin (s + 1)) :
    code2NodeOfGroupMod hdvd v u =
      ⟨v.1 * (s + 1) + u.1, code2NodeOfGroupMod_lt hdvd v u⟩ := by rfl

/-- Underlying natural number of `code2NodeOfGroupMod`. -/
@[simp, grind =]
theorem code2NodeOfGroupMod_val {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (v : Fin (code2GroupCount k r s)) (u : Fin (s + 1)) :
    (code2NodeOfGroupMod hdvd v u).1 = v.1 * (s + 1) + u.1 := by rfl

/-- Dividing `code2NodeOfGroupMod hdvd v u` by `s + 1` recovers `v.1`. -/
theorem code2NodeOfGroupMod_div {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (v : Fin (code2GroupCount k r s)) (u : Fin (s + 1)) :
    (code2NodeOfGroupMod hdvd v u).1 / (s + 1) = v.1 := by
  rw [code2NodeOfGroupMod_val, add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos s),
    Nat.div_eq_of_lt u.2, zero_add]

/-- Remainder of `code2NodeOfGroupMod hdvd v u` modulo `s + 1` equals `u.1`. -/
theorem code2NodeOfGroupMod_mod {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (v : Fin (code2GroupCount k r s)) (u : Fin (s + 1)) :
    (code2NodeOfGroupMod hdvd v u).1 % (s + 1) = u.1 := by
  rw [code2NodeOfGroupMod_val, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]

/-- Equivalence decomposing `Fin (k + r)` into `Fin (code2GroupCount k r s) × Fin (s + 1)`. -/
def code2GroupModEquiv {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) :
    Fin (code2GroupCount k r s) × Fin (s + 1) ≃ Fin (k + r) where
  toFun p := code2NodeOfGroupMod hdvd p.1 p.2
  invFun j := (⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩,
    ⟨j.1 % (s + 1), Nat.mod_lt j.1 (Nat.succ_pos s)⟩)
  left_inv p := by
    ext; exacts [code2NodeOfGroupMod_div hdvd p.1 p.2, code2NodeOfGroupMod_mod hdvd p.1 p.2]
  right_inv j := by ext; rw [code2NodeOfGroupMod_val, mul_comm]; exact Nat.div_add_mod j.1 (s + 1)

/-- Applying `code2GroupModEquiv` returns `code2NodeOfGroupMod`. -/
@[simp, grind =]
theorem code2GroupModEquiv_apply {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (p : Fin (code2GroupCount k r s) × Fin (s + 1)) :
    code2GroupModEquiv hdvd p = code2NodeOfGroupMod hdvd p.1 p.2 := by rfl

private lemma fin_eq_of_div_mod_succ {n s : ℕ} {p q : Fin n}
    (hd : p.1 / (s + 1) = q.1 / (s + 1)) (hm : p.1 % (s + 1) = q.1 % (s + 1)) : p = q :=
  Fin.ext (by rw [← Nat.div_add_mod p.1 (s + 1), ← Nat.div_add_mod q.1 (s + 1), hd, hm])

/-- Number of nodes `j : Fin (k + r)` satisfying `j % (s + 1) < s`. -/
theorem card_filter_mod_lt_code2 {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) :
    (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) < s).card =
      s * code2GroupCount k r s := by
  have hbij : (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) < s).card =
      (Finset.univ : Finset (Fin (code2GroupCount k r s) × Fin s)).card := by
    refine Finset.card_bij
      (fun j hj ↦ (⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩,
        ⟨j.1 % (s + 1), (Finset.mem_filter.mp hj).2⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ fin_eq_of_div_mod_succ
        (congrArg (fun p ↦ p.1.1) h) (congrArg (fun p ↦ p.2.1) h))
      (fun ⟨v, w⟩ _ ↦ ⟨code2NodeOfGroupMod hdvd v w.castSucc,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [code2NodeOfGroupMod_mod, Fin.val_castSucc]; exact w.2⟩,
        by ext; exacts [code2NodeOfGroupMod_div hdvd v w.castSucc,
          (code2NodeOfGroupMod_mod hdvd v w.castSucc).trans (Fin.val_castSucc w)]⟩)
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Scaled identity `|{j : j % (s + 1) < s}| * (s + 1) = s * (k + r)`. -/
theorem card_filter_mod_lt_mul_code2 {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) :
    (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) < s).card * (s + 1) =
      s * (k + r) := by
  rw [card_filter_mod_lt_code2 hdvd, mul_assoc, code2GroupCount_mul hdvd]

/-- Number of group-final nodes `j : Fin (k + r)` with `j % (s + 1) = s`. -/
theorem card_filter_mod_eq_code2 {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) :
    (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) = s).card =
      code2GroupCount k r s := by
  have hcomp : (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) = s) =
      Finset.univ \ (Finset.univ.filter fun j : Fin (k + r) ↦ j.1 % (s + 1) < s) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    have : j.1 % (s + 1) < s + 1 := Nat.mod_lt j.1 (Nat.succ_pos s); omega
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_filter_mod_lt_code2 hdvd, ← code2GroupCount_mul hdvd]
  have : code2GroupCount k r s * (s + 1) =
    s * code2GroupCount k r s + code2GroupCount k r s := by ring
  omega

/-- Subset `{v * (s + 1) + w : 0 ≤ w < s}` of the first `s` nodes in group `j / (s + 1)`. -/
def code2GroupNodes (k r s : ℕ) (j : Fin (k + r)) : Finset (Fin (k + r)) :=
  Finset.univ.filter fun p : Fin (k + r) ↦ p.1 / (s + 1) = j.1 / (s + 1) ∧ p.1 % (s + 1) < s

/-- Defining formula for `code2GroupNodes`. -/
theorem code2GroupNodes_def (k r s : ℕ) (j : Fin (k + r)) :
    code2GroupNodes k r s j = Finset.univ.filter fun p : Fin (k + r) ↦
      p.1 / (s + 1) = j.1 / (s + 1) ∧ p.1 % (s + 1) < s := by rfl

/-- Membership criterion for `code2GroupNodes`. -/
@[simp, grind =]
theorem mem_code2GroupNodes {k r s : ℕ} {j p : Fin (k + r)} :
    p ∈ code2GroupNodes k r s j ↔ p.1 / (s + 1) = j.1 / (s + 1) ∧ p.1 % (s + 1) < s := by
  simp [code2GroupNodes_def]

/-- Characterization of `code2GroupNodes` as `{v * (s + 1) + w : 0 ≤ w < s}`. -/
theorem mem_code2GroupNodes_iff_exists {k r s : ℕ} {j p : Fin (k + r)} :
    p ∈ code2GroupNodes k r s j ↔ ∃ w : Fin s, p.1 = (j.1 / (s + 1)) * (s + 1) + w.1 := by
  rw [mem_code2GroupNodes]
  refine ⟨fun ⟨hd, hm⟩ ↦ ⟨⟨p.1 % (s + 1), hm⟩, by
      rw [← hd, mul_comm]; exact (Nat.div_add_mod p.1 (s + 1)).symm⟩,
    fun ⟨w, hp⟩ ↦ ⟨by rw [hp, add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos s),
        Nat.div_eq_of_lt (Nat.lt_succ_of_lt w.2), zero_add],
      by rw [hp, add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_lt w.2)]; exact w.2⟩⟩

/-- When `(s + 1) ∣ k + r`, `code2GroupNodes k r s j` has cardinality `s`. -/
theorem card_code2GroupNodes {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) :
    (code2GroupNodes k r s j).card = s := by
  have himg : code2GroupNodes k r s j = Finset.univ.image fun w : Fin s ↦
      code2NodeOfGroupMod hdvd ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w.castSucc := by
    ext p; rw [mem_code2GroupNodes_iff_exists, Finset.mem_image]
    exact ⟨fun ⟨w, hp⟩ ↦ ⟨w, Finset.mem_univ w, Fin.ext (by simp [hp])⟩,
      fun ⟨w, _, h⟩ ↦ ⟨w, by simp [← h]⟩⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_fin]
  intro w₁ w₂ heq; have hm := congrArg (fun x : Fin (k + r) ↦ x.1 % (s + 1)) heq
  simp only [code2NodeOfGroupMod_mod, Fin.val_castSucc] at hm; exact Fin.ext hm

/-- Node `j` belongs to `code2GroupNodes k r s j` whenever `j % (s + 1) < s`. -/
theorem mem_code2GroupNodes_self {k r s : ℕ} {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    j ∈ code2GroupNodes k r s j := mem_code2GroupNodes.mpr ⟨rfl, hu⟩

/-- Removing `j` from `code2GroupNodes k r s j` when `j % (s + 1) < s` leaves `s - 1` helpers. -/
theorem card_code2GroupNodes_erase {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) {j : Fin (k + r)}
    (hu : j.1 % (s + 1) < s) : ((code2GroupNodes k r s j).erase j).card = s - 1 := by
  rw [Finset.card_erase_of_mem (mem_code2GroupNodes_self hu), card_code2GroupNodes hdvd j]

/-- Complement node set `Finset.univ \ code2GroupNodes k r s j`. -/
def code2OtherNodes (k r s : ℕ) (j : Fin (k + r)) : Finset (Fin (k + r)) :=
  Finset.univ \ code2GroupNodes k r s j

/-- Defining formula for `code2OtherNodes`. -/
theorem code2OtherNodes_def (k r s : ℕ) (j : Fin (k + r)) :
    code2OtherNodes k r s j = Finset.univ \ code2GroupNodes k r s j := by rfl

/-- Membership criterion for `code2OtherNodes`. -/
@[simp, grind =]
theorem mem_code2OtherNodes {k r s : ℕ} {j p : Fin (k + r)} :
    p ∈ code2OtherNodes k r s j ↔ p ∉ code2GroupNodes k r s j := by simp [code2OtherNodes_def]

/-- `code2OtherNodes` and `code2GroupNodes` are disjoint. -/
theorem disjoint_code2OtherNodes_code2GroupNodes (k r s : ℕ) (j : Fin (k + r)) :
    Disjoint (code2OtherNodes k r s j) (code2GroupNodes k r s j) := Finset.sdiff_disjoint

/-- Any node `q ∈ code2OtherNodes k r s j` with `q % (s + 1) < s` has `q / (s + 1) ≠ j / (s + 1)`.
-/
theorem div_ne_of_mem_code2OtherNodes {k r s : ℕ} {j q : Fin (k + r)}
    (hq : q ∈ code2OtherNodes k r s j) (hq_lt : q.1 % (s + 1) < s) :
    q.1 / (s + 1) ≠ j.1 / (s + 1) :=
  fun hdiv ↦ (mem_code2OtherNodes.mp hq) (mem_code2GroupNodes.mpr ⟨hdiv, hq_lt⟩)

/-- When `(s + 1) ∣ k + r`, `code2OtherNodes k r s j` has cardinality `k + r - s`. -/
theorem card_code2OtherNodes {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) :
    (code2OtherNodes k r s j).card = k + r - s := by
  rw [code2OtherNodes_def, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, card_code2GroupNodes hdvd j]

/-- When `s ≤ r` and `(s + 1) ∣ k + r`, `code2OtherNodes k r s j` has a `k`-element subset. -/
theorem exists_subset_code2OtherNodes_card {k r s : ℕ} (hsr : s ≤ r)
    (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) :
    ∃ G ⊆ code2OtherNodes k r s j, G.card = k :=
  Finset.exists_subset_card_eq (by rw [card_code2OtherNodes hdvd j]; omega)

/-- Helper node set `G ∪ (code2GroupNodes k r s j \ {j})` for repairing `j`
(`j % (s + 1) < s`). -/
def code2HelperFinsetLt (k r s : ℕ) (j : Fin (k + r)) (G : Finset (Fin (k + r))) :
    Finset (Fin (k + r)) := G ∪ (code2GroupNodes k r s j).erase j

/-- Defining formula for `code2HelperFinsetLt`. -/
theorem code2HelperFinsetLt_def (k r s : ℕ) (j : Fin (k + r)) (G : Finset (Fin (k + r))) :
    code2HelperFinsetLt k r s j G = G ∪ (code2GroupNodes k r s j).erase j := by rfl

/-- Membership criterion for `code2HelperFinsetLt`. -/
@[simp, grind =]
theorem mem_code2HelperFinsetLt {k r s : ℕ} {j p : Fin (k + r)} {G : Finset (Fin (k + r))} :
    p ∈ code2HelperFinsetLt k r s j G ↔ p ∈ G ∨ p ∈ (code2GroupNodes k r s j).erase j := by
  rw [code2HelperFinsetLt_def, Finset.mem_union]

/-- Failed node `j` (`j % (s + 1) < s`) is not in `code2HelperFinsetLt k r s j G` when
`G ⊆ code2OtherNodes k r s j`. -/
theorem notMem_code2HelperFinsetLt_self {k r s : ℕ} {j : Fin (k + r)}
    (hu : j.1 % (s + 1) < s) {G : Finset (Fin (k + r))} (hG : G ⊆ code2OtherNodes k r s j) :
    j ∉ code2HelperFinsetLt k r s j G := by
  rw [mem_code2HelperFinsetLt]; rintro (hjG | hjE)
  · exact (mem_code2OtherNodes.mp (hG hjG)) (mem_code2GroupNodes_self hu)
  · exact (Finset.mem_erase.mp hjE).1 rfl

/-- Cardinality `k + s - 1` of `code2HelperFinsetLt` when `j % (s + 1) < s` and `G.card = k`. -/
theorem card_code2HelperFinsetLt {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) {G : Finset (Fin (k + r))}
    (hG : G ⊆ code2OtherNodes k r s j) (hGcard : G.card = k) :
    (code2HelperFinsetLt k r s j G).card = k + s - 1 := by
  have hdisj : Disjoint G ((code2GroupNodes k r s j).erase j) :=
    Disjoint.mono hG (Finset.erase_subset j _) (disjoint_code2OtherNodes_code2GroupNodes k r s j)
  rw [code2HelperFinsetLt_def, Finset.card_union_of_disjoint hdisj, hGcard,
    card_code2GroupNodes_erase hdvd hu]; omega

/-- Set `ncard` version of `card_code2HelperFinsetLt`. -/
theorem ncard_coe_code2HelperFinsetLt {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) {G : Finset (Fin (k + r))}
    (hG : G ⊆ code2OtherNodes k r s j) (hGcard : G.card = k) :
    (↑(code2HelperFinsetLt k r s j G) : Set (Fin (k + r))).ncard = k + s - 1 := by
  rw [Set.ncard_coe_finset, card_code2HelperFinsetLt hdvd hu hG hGcard]

/-- Helper node set `code2OtherNodes k r s j \ {j}` for repairing a group-final node `j`
(`j % (s + 1) = s`). -/
def code2HelperFinsetLast (k r s : ℕ) (j : Fin (k + r)) : Finset (Fin (k + r)) :=
  (code2OtherNodes k r s j).erase j

/-- Defining formula for `code2HelperFinsetLast`. -/
theorem code2HelperFinsetLast_def (k r s : ℕ) (j : Fin (k + r)) :
    code2HelperFinsetLast k r s j = (code2OtherNodes k r s j).erase j := by rfl

/-- Failed node `j` never belongs to `code2HelperFinsetLast k r s j`. -/
@[simp]
theorem notMem_code2HelperFinsetLast_self (k r s : ℕ) (j : Fin (k + r)) :
    j ∉ code2HelperFinsetLast k r s j := by
  rw [code2HelperFinsetLast_def]; exact Finset.notMem_erase j _

/-- When `j % (s + 1) = s`, `code2HelperFinsetLast` consists of nodes with
`p / (s + 1) ≠ j / (s + 1)`. -/
theorem mem_code2HelperFinsetLast_iff {k r s : ℕ} {j p : Fin (k + r)} (hu : j.1 % (s + 1) = s) :
    p ∈ code2HelperFinsetLast k r s j ↔ p.1 / (s + 1) ≠ j.1 / (s + 1) := by
  rw [code2HelperFinsetLast_def, Finset.mem_erase, mem_code2OtherNodes, mem_code2GroupNodes]
  refine ⟨fun ⟨hpj, hnot⟩ hdiv ↦ hpj ?_, fun hne ↦
    ⟨fun hpj ↦ hne (congrArg (fun x : Fin (k + r) ↦ x.1 / (s + 1)) hpj), fun h ↦ hne h.1⟩⟩
  have hlt : p.1 % (s + 1) < s + 1 := Nat.mod_lt p.1 (Nat.succ_pos s)
  have hmod : p.1 % (s + 1) = s := by by_contra hne; exact hnot ⟨hdiv, by omega⟩
  exact fin_eq_of_div_mod_succ hdiv (hmod.trans hu.symm)

/-- Cardinality `k + s - 1` of `code2HelperFinsetLast` when `r = 2 * s` and `j % (s + 1) = s`. -/
theorem card_code2HelperFinsetLast {k r s : ℕ} (hs : 1 ≤ s) (hr : r = 2 * s)
    (hdvd : (s + 1) ∣ k + r) {j : Fin (k + r)} (hu : j.1 % (s + 1) = s) :
    (code2HelperFinsetLast k r s j).card = k + s - 1 := by
  have hj_mem : j ∈ code2OtherNodes k r s j := by
    rw [mem_code2OtherNodes, mem_code2GroupNodes]; omega
  rw [code2HelperFinsetLast_def, Finset.card_erase_of_mem hj_mem,
    card_code2OtherNodes hdvd j]; omega

/-- Set `ncard` version of `card_code2HelperFinsetLast`. -/
theorem ncard_coe_code2HelperFinsetLast {k r s : ℕ} (hs : 1 ≤ s) (hr : r = 2 * s)
    (hdvd : (s + 1) ∣ k + r) {j : Fin (k + r)} (hu : j.1 % (s + 1) = s) :
    (↑(code2HelperFinsetLast k r s j) : Set (Fin (k + r))).ncard = k + s - 1 := by
  rw [Set.ncard_coe_finset, card_code2HelperFinsetLast hs hr hdvd hu]

/-- Chunk indices `a` whose `(j / (s + 1))`-th base-`s` digit equals `j % (s + 1)`. -/
def code2ChunkIndices (k r s : ℕ) (j : Fin (k + r)) : Finset (Fin (code2GridLen k r s)) :=
  Finset.univ.filter fun a ↦ sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1)

/-- Defining formula for `code2ChunkIndices`. -/
theorem code2ChunkIndices_def (k r s : ℕ) (j : Fin (k + r)) :
    code2ChunkIndices k r s j = Finset.univ.filter fun a : Fin (code2GridLen k r s) ↦
      sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1) := by rfl

/-- Membership criterion for `code2ChunkIndices`. -/
@[simp, grind =]
theorem mem_code2ChunkIndices {k r s : ℕ} {j : Fin (k + r)} {a : Fin (code2GridLen k r s)} :
    a ∈ code2ChunkIndices k r s j ↔ sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1) := by
  simp [code2ChunkIndices_def]

/-- Cardinality `s ^ (code2GroupCount k r s - 1)` of `code2ChunkIndices` (`j % (s + 1) < s`). -/
theorem card_code2ChunkIndices {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    (code2ChunkIndices k r s j).card = s ^ (code2GroupCount k r s - 1) :=
  sDigit_filter_card hs ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ ⟨j.1 % (s + 1), hu⟩

/-- When `0 < code2GroupCount k r s`, `s * (code2Subpacket k r s m / s) = code2Subpacket k r s m`.
-/
theorem mul_div_code2Subpacket {k r s : ℕ} (hg : 0 < code2GroupCount k r s) (m : ℕ) :
    s * (code2Subpacket k r s m / s) = code2Subpacket k r s m := by
  refine Nat.mul_div_cancel' ⟨m * s ^ (code2GroupCount k r s - 1), ?_⟩
  have hpow : s ^ code2GroupCount k r s = s * s ^ (code2GroupCount k r s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [code2Subpacket_def, code2GridLen_def, hpow]; ring

/-- Raw subpacket coordinates read from each helper during direct-access repair of `j`
(`j % (s + 1) < s`). -/
def code2AccessedCoords (k r s m : ℕ) (j : Fin (k + r)) : Set (Fin (code2Subpacket k r s m)) :=
  {x | sDigit s ((eBlock m (code2GridLen k r s)).symm x).1.1 (j.1 / (s + 1)) = j.1 % (s + 1)}

/-- Defining formula for `code2AccessedCoords`. -/
theorem code2AccessedCoords_def (k r s m : ℕ) (j : Fin (k + r)) :
    code2AccessedCoords k r s m j = {x | sDigit s ((eBlock m (code2GridLen k r s)).symm x).1.1
      (j.1 / (s + 1)) = j.1 % (s + 1)} := by rfl

/-- Membership criterion for `code2AccessedCoords`. -/
@[simp, grind =]
theorem mem_code2AccessedCoords {k r s m : ℕ} {j : Fin (k + r)}
    {x : Fin (code2Subpacket k r s m)} :
    x ∈ code2AccessedCoords k r s m j ↔
      sDigit s ((eBlock m (code2GridLen k r s)).symm x).1.1 (j.1 / (s + 1)) = j.1 % (s + 1) := by
  rw [code2AccessedCoords_def]; rfl

/-- Flattened coordinate `eBlock m l' (a, p)` lies in `code2AccessedCoords` iff chunk `a` has
`(j / (s + 1))`-th digit `j % (s + 1)`. -/
@[simp]
theorem eBlock_mem_code2AccessedCoords {k r s m : ℕ} {j : Fin (k + r)}
    (a : Fin (code2GridLen k r s)) (p : Fin m) :
    (eBlock m (code2GridLen k r s) (a, p) : Fin (code2Subpacket k r s m)) ∈
        code2AccessedCoords k r s m j ↔ sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1) := by
  rw [code2AccessedCoords_def]
  change sDigit s ((eBlock m (code2GridLen k r s)).symm
      (eBlock m (code2GridLen k r s) (a, p))).1.1 (j.1 / (s + 1)) = j.1 % (s + 1) ↔ _
  rw [(eBlock m (code2GridLen k r s)).symm_apply_apply]

/-- Number of raw symbols accessed per helper node (`j % (s + 1) < s`). -/
theorem card_code2AccessedCoords {k r s m : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    Nat.card (code2AccessedCoords k r s m j) = m * s ^ (code2GroupCount k r s - 1) := by
  let e : code2AccessedCoords k r s m j ≃ code2ChunkIndices k r s j × Fin m :=
    { toFun := fun x ↦ (⟨((eBlock m (code2GridLen k r s)).symm x.1).1,
          mem_code2ChunkIndices.mpr (mem_code2AccessedCoords.mp x.2)⟩,
        ((eBlock m (code2GridLen k r s)).symm x.1).2)
      invFun := fun p ↦ ⟨eBlock m (code2GridLen k r s) (p.1.1, p.2),
        (eBlock_mem_code2AccessedCoords p.1.1 p.2).mpr (mem_code2ChunkIndices.mp p.1.2)⟩
      left_inv := fun x ↦ Subtype.ext ((eBlock m (code2GridLen k r s)).apply_symm_apply x.1)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_eq_fintype_card, Fintype.card_fin, card_code2ChunkIndices hs hdvd hu, mul_comm]

/-- Each helper node accesses `code2Subpacket k r s m / s` symbols (`j % (s + 1) < s`). -/
theorem card_code2AccessedCoords_eq_div {k r s m : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    Nat.card (code2AccessedCoords k r s m j) = code2Subpacket k r s m / s := by
  have hg : 0 < code2GroupCount k r s :=
    lt_of_le_of_lt (Nat.zero_le _) (div_lt_code2GroupCount hdvd j.2)
  have hmul : s * Nat.card (code2AccessedCoords k r s m j) = code2Subpacket k r s m := by
    rw [card_code2AccessedCoords hs hdvd hu, code2Subpacket_def, code2GridLen_def]
    calc s * (m * s ^ (code2GroupCount k r s - 1))
        = m * (s * s ^ (code2GroupCount k r s - 1)) := by ring
      _ = m * s ^ code2GroupCount k r s := by rw [← pow_succ']; congr 2; omega
  exact (Nat.div_eq_of_eq_mul_right hs hmul.symm).symm

/-- Canonical equivalence between `Fin (code2Subpacket k r s m / s)` and
`code2AccessedCoords k r s m j` for `j % (s + 1) < s`. -/
def code2AccessedCoordsEquiv {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (m : ℕ)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    Fin (code2Subpacket k r s m / s) ≃ code2AccessedCoords k r s m j := by
  let Sfin : Finset (Fin (code2Subpacket k r s m)) := Finset.univ.filter fun x ↦
    sDigit s ((eBlock m (code2GridLen k r s)).symm x).1.1 (j.1 / (s + 1)) = j.1 % (s + 1)
  have hcard : Sfin.card = code2Subpacket k r s m / s := by
    have hcoe : (↑Sfin : Set (Fin (code2Subpacket k r s m))) = code2AccessedCoords k r s m j := by
      ext x; simp [Sfin]
    rw [← Set.ncard_coe_finset, hcoe, ← Nat.card_coe_set_eq,
      card_code2AccessedCoords_eq_div hs hdvd hu]
  let oiso := Sfin.orderIsoOfFin hcard
  exact
    { toFun := fun idx ↦
        ⟨(oiso idx).1, mem_code2AccessedCoords.mpr (Finset.mem_filter.mp (oiso idx).2).2⟩
      invFun := fun x ↦
        oiso.symm ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_code2AccessedCoords.mp x.2⟩⟩
      left_inv := fun idx ↦ oiso.symm_apply_apply idx
      right_inv := fun x ↦ Subtype.ext (congrArg (Subtype.val : ↥Sfin → _) (oiso.apply_symm_apply
        ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_code2AccessedCoords.mp x.2⟩⟩)) }

/-- Direct-access `F`-linear helper map projecting `vec` onto `code2AccessedCoords k r s m j`
(`j % (s + 1) < s`). -/
def code2AccessHelperMap (F : Type*) [Semiring F] {k r s : ℕ} (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (m : ℕ) {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    (Fin (code2Subpacket k r s m) → F) →ₗ[F] (Fin (code2Subpacket k r s m / s) → F) where
  toFun vec idx := vec (code2AccessedCoordsEquiv hs hdvd m hu idx).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining formula for `code2AccessHelperMap`. -/
theorem code2AccessHelperMap_def (F : Type*) [Semiring F] {k r s : ℕ} (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (m : ℕ) {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    code2AccessHelperMap F hs hdvd m hu =
      { toFun := fun vec idx ↦ vec (code2AccessedCoordsEquiv hs hdvd m hu idx).1
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl

/-- Coordinatewise evaluation of `code2AccessHelperMap`. -/
@[simp, grind =]
theorem code2AccessHelperMap_apply (F : Type*) [Semiring F] {k r s : ℕ} (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (m : ℕ) {j : Fin (k + r)} (hu : j.1 % (s + 1) < s)
    (vec : Fin (code2Subpacket k r s m) → F) (idx : Fin (code2Subpacket k r s m / s)) :
    code2AccessHelperMap F hs hdvd m hu vec idx =
      vec (code2AccessedCoordsEquiv hs hdvd m hu idx).1 := by rfl

/-- Vanishing characterization of `code2AccessHelperMap`. -/
theorem code2AccessHelperMap_eq_zero_iff {F : Type*} [Semiring F] {k r s : ℕ} (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (m : ℕ) {j : Fin (k + r)} (hu : j.1 % (s + 1) < s)
    (vec : Fin (code2Subpacket k r s m) → F) :
    code2AccessHelperMap F hs hdvd m hu vec = 0 ↔
      ∀ x : code2AccessedCoords k r s m j, vec x.1 = 0 :=
  ⟨fun h x ↦ by simpa using congrFun h ((code2AccessedCoordsEquiv hs hdvd m hu).symm x),
   fun h ↦ funext fun idx ↦ h (code2AccessedCoordsEquiv hs hdvd m hu idx)⟩

end HelperSetsAndMaps

/-! ### 2. Direct-Access Recovery and Optimal-Access Property for `j % (s + 1) < s` -/

section DirectAccessRepair

private def offPsiAccess {F : Type*} [Field F] {m : ℕ}
    (Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (w u : ℕ) : Matrix (Fin m) (Fin m) F :=
  if w < u then Ψ₃ else if w = u then 1 else Ψ₄

private lemma sum_fin_trichotomy_access {M : Type*} [AddCommMonoid M] {s u : ℕ} (hu : u < s)
    (f1 : Fin s → M) (f2 : M) (f3 : Fin s → M) :
    (∑ w : Fin s, if w.1 < u then f1 w else if w.1 = u then f2 else f3 w) =
      (∑ w : Fin s, if w.1 < u then f1 w else 0) + f2 +
      (∑ w : Fin s, if u < w.1 then f3 w else 0) := by
  have hterm : ∀ w : Fin s,
      (if w.1 < u then f1 w else if w.1 = u then f2 else f3 w) =
      (if w.1 < u then f1 w else 0) + (if w = ⟨u, hu⟩ then f2 else 0) +
      (if u < w.1 then f3 w else 0) := by
    intro w; rcases lt_trichotomy w.1 u with hlt | rfl | hgt
    · simp [hlt, show w ≠ ⟨u, hu⟩ from fun h ↦ hlt.ne (congrArg Fin.val h),
        show ¬ u < w.1 by omega]
    · simp
    · simp [show ¬ w.1 < u by omega, show w.1 ≠ u by omega,
        show w ≠ ⟨u, hu⟩ from fun h ↦ hgt.ne' (congrArg Fin.val h), hgt]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def accessNodeRowTerm {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (i : Fin r) (j : Fin (k + r)) (b : Fin (code2GridLen k r s)) : Fin m → F :=
  if hu : j.1 % (s + 1) < s then
    if sDigit s b.1 (j.1 / (s + 1)) = j.1 % (s + 1) then
      (∑ w : Fin s, if w.1 < j.1 % (s + 1) then
        A i ⟨2 * (j.1 / (s + 1)) * s + w.1, code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ *ᵥ
          (Ψ₃ *ᵥ chunk m (code2GridLen k r s) (c j)
            (finReplaceDigit b ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w)) else 0) +
      A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1), code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ *ᵥ
        chunk m (code2GridLen k r s) (c j) b +
      (∑ w : Fin s, if j.1 % (s + 1) < w.1 then
        A i ⟨2 * (j.1 / (s + 1)) * s + w.1, code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩ *ᵥ
          (Ψ₄ *ᵥ chunk m (code2GridLen k r s) (c j)
            (finReplaceDigit b ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩ w)) else 0)
    else
      A i ⟨2 * (j.1 / (s + 1)) * s + j.1 % (s + 1), code2_colIdx_lt_of_lt hdvd hbound j.2 hu⟩ *ᵥ
        ((if sDigit s b.1 (j.1 / (s + 1)) < j.1 % (s + 1) then Ψ₁ else Ψ₂) *ᵥ
          chunk m (code2GridLen k r s) (c j) b)
  else
    A i ⟨2 * (j.1 / (s + 1)) * s + s + sDigit s b.1 (j.1 / (s + 1)),
      code2_last_colIdx_lt_of_lt hdvd hbound j.2 (sDigit_lt hs)⟩ *ᵥ
      chunk m (code2GridLen k r s) (c j) b

private lemma two_mul_s_add_div {v s w : ℕ} (hs : 1 ≤ s) (hw : w < 2 * s) :
    (2 * v * s + w) / (2 * s) = v := by
  rw [show 2 * v * s = v * (2 * s) by ring, add_comm,
    Nat.add_mul_div_right _ _ (by omega : 0 < 2 * s), Nat.div_eq_of_lt hw, zero_add]

private lemma two_mul_s_add_mod {v s w : ℕ} (hw : w < 2 * s) : (2 * v * s + w) % (2 * s) = w := by
  rw [show 2 * v * s = v * (2 * s) by ring, add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hw]

private def gridReplace2 {k r s : ℕ} (hdvd : (s + 1) ∣ k + r) (a : Fin (code2GridLen k r s))
    (p : Fin (k + r)) (w : Fin s) : Fin (code2GridLen k r s) :=
  ⟨replaceDigit s a.1 (p.1 / (s + 1)) w.1,
    replaceDigit_lt a.2 (div_lt_code2GroupCount hdvd p.2) w.2⟩

private lemma gridReplace2_sDigit_self {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (a : Fin (code2GridLen k r s)) (p : Fin (k + r)) (w : Fin s) :
    sDigit s (gridReplace2 hdvd a p w).1 (p.1 / (s + 1)) = w.1 := sDigit_replaceDigit_self w.2

private lemma gridReplace2_sDigit_ne {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (a : Fin (code2GridLen k r s)) (p : Fin (k + r)) {v' : ℕ}
    (hne : v' ≠ p.1 / (s + 1)) (w : Fin s) :
    sDigit s (gridReplace2 hdvd a p w).1 v' = sDigit s a.1 v' := sDigit_replaceDigit_ne hne w.2

/-- Active base-code column-index set at chunk row `a` for failed node `j` (`j % (s + 1) < s`)
and non-helper set `Jset`. -/
def code2AccessColSet (k r s : ℕ) (j : Fin (k + r)) (Jset : Finset (Fin (k + r)))
    (a : Fin (code2GridLen k r s)) : Finset ℕ :=
  (Finset.range s).image (fun w ↦ 2 * (j.1 / (s + 1)) * s + w) ∪ Jset.biUnion fun q ↦
    if q.1 % (s + 1) < s then
      if sDigit s a.1 (q.1 / (s + 1)) = q.1 % (s + 1) then
        (Finset.range s).image (fun w ↦ 2 * (q.1 / (s + 1)) * s + w)
      else {2 * (q.1 / (s + 1)) * s + q.1 % (s + 1)}
    else {2 * (q.1 / (s + 1)) * s + s + sDigit s a.1 (q.1 / (s + 1))}

/-- Defining formula for `code2AccessColSet`. -/
theorem code2AccessColSet_def (k r s : ℕ) (j : Fin (k + r)) (Jset : Finset (Fin (k + r)))
    (a : Fin (code2GridLen k r s)) :
    code2AccessColSet k r s j Jset a =
      (Finset.range s).image (fun w ↦ 2 * (j.1 / (s + 1)) * s + w) ∪ Jset.biUnion fun q ↦
        if q.1 % (s + 1) < s then
          if sDigit s a.1 (q.1 / (s + 1)) = q.1 % (s + 1) then
            (Finset.range s).image (fun w ↦ 2 * (q.1 / (s + 1)) * s + w)
          else {2 * (q.1 / (s + 1)) * s + q.1 % (s + 1)}
        else {2 * (q.1 / (s + 1)) * s + s + sDigit s a.1 (q.1 / (s + 1))} := by rfl

private def evenAccessColSet (k r s : ℕ) (j : Fin (k + r)) (Jset : Finset (Fin (k + r)))
    (a : Fin (code2GridLen k r s)) : Finset ℕ :=
  (Finset.range s).image (fun w ↦ 2 * (j.1 / (s + 1)) * s + w) ∪
    (Jset.filter fun q ↦ q.1 % (s + 1) < s).biUnion fun q ↦
      if sDigit s a.1 (q.1 / (s + 1)) = q.1 % (s + 1) then
        (Finset.range s).image (fun w ↦ 2 * (q.1 / (s + 1)) * s + w)
      else {2 * (q.1 / (s + 1)) * s + q.1 % (s + 1)}

private def oddAccessColSet (k r s : ℕ) (Jset : Finset (Fin (k + r)))
    (a : Fin (code2GridLen k r s)) : Finset ℕ :=
  (Jset.filter fun q ↦ ¬ q.1 % (s + 1) < s).image fun q ↦
    2 * (q.1 / (s + 1)) * s + s + sDigit s a.1 (q.1 / (s + 1))

private lemma col_div_eq {v₁ w₁ v₂ w₂ s : ℕ} (hs : 1 ≤ s) (hw₁ : w₁ < 2 * s) (hw₂ : w₂ < 2 * s)
    (heq : 2 * v₁ * s + w₁ = 2 * v₂ * s + w₂) : v₁ = v₂ := by
  have h := congrArg (· / (2 * s)) heq
  rwa [two_mul_s_add_div hs hw₁, two_mul_s_add_div hs hw₂] at h

private lemma col_mod_eq {v₁ w₁ v₂ w₂ s : ℕ} (hw₁ : w₁ < 2 * s) (hw₂ : w₂ < 2 * s)
    (heq : 2 * v₁ * s + w₁ = 2 * v₂ * s + w₂) : w₁ = w₂ := by
  have h := congrArg (· % (2 * s)) heq; rwa [two_mul_s_add_mod hw₁, two_mul_s_add_mod hw₂] at h

private lemma card_code2AccessColSet_eq_even_add {k r s : ℕ} (hs : 1 ≤ s) (j : Fin (k + r))
    (Jset : Finset (Fin (k + r))) (a : Fin (code2GridLen k r s)) :
    (code2AccessColSet k r s j Jset a).card = (evenAccessColSet k r s j Jset a).card +
      (Jset.filter fun q ↦ ¬ q.1 % (s + 1) < s).card := by
  have hunion : code2AccessColSet k r s j Jset a =
      evenAccessColSet k r s j Jset a ∪ oddAccessColSet k r s Jset a := by
    ext x; simp only [code2AccessColSet_def, evenAccessColSet, oddAccessColSet, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro (hxj | ⟨q, hqJ, hxq⟩)
      · exact Or.inl (Or.inl hxj)
      · by_cases hlt : q.1 % (s + 1) < s
        · rw [ite_true_acc hlt] at hxq; exact Or.inl (Or.inr ⟨q, ⟨hqJ, hlt⟩, hxq⟩)
        · rw [ite_false_acc hlt, Finset.mem_singleton] at hxq
          exact Or.inr ⟨q, ⟨hqJ, hlt⟩, hxq.symm⟩
    · rintro ((hxj | ⟨q, ⟨hqJ, hlt⟩, hxq⟩) | ⟨q, ⟨hqJ, hlt⟩, rfl⟩)
      · exact Or.inl hxj
      · exact Or.inr ⟨q, hqJ, by rwa [ite_true_acc hlt]⟩
      · exact Or.inr ⟨q, hqJ, by rw [ite_false_acc hlt, Finset.mem_singleton]⟩
  have hdisj : Disjoint (evenAccessColSet k r s j Jset a) (oddAccessColSet k r s Jset a) := by
    rw [Finset.disjoint_left]; intro x hxe hxo
    have hlt : x % (2 * s) < s := by
      simp only [evenAccessColSet, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_filter] at hxe
      rcases hxe with ⟨w, hw, rfl⟩ | ⟨q, ⟨_, hq_lt⟩, hxq⟩
      · rw [two_mul_s_add_mod (by omega)]; exact hw
      · split_ifs at hxq
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxq
          rw [two_mul_s_add_mod (by have := Finset.mem_range.mp hw; omega)]
          exact Finset.mem_range.mp hw
        · rw [Finset.mem_singleton] at hxq; subst hxq
          rw [two_mul_s_add_mod (by omega)]; exact hq_lt
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hxo
    have hd := sDigit_lt (a := a.1) (v := q.1 / (s + 1)) hs
    rw [add_assoc, two_mul_s_add_mod (by omega)] at hlt; omega
  have hodd_card :
      (oddAccessColSet k r s Jset a).card = (Jset.filter fun q ↦ ¬ q.1 % (s + 1) < s).card := by
    refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
    have hd₁ := sDigit_lt (a := a.1) (v := q₁.1 / (s + 1)) hs
    have hd₂ := sDigit_lt (a := a.1) (v := q₂.1 / (s + 1)) hs
    have hdiv := col_div_eq hs (w₁ := s + sDigit s a.1 (q₁.1 / (s + 1)))
      (w₂ := s + sDigit s a.1 (q₂.1 / (s + 1))) (by omega) (by omega)
      (by simpa [add_assoc] using heq)
    have hn₁ := (Finset.mem_filter.mp hq₁).2; have hn₂ := (Finset.mem_filter.mp hq₂).2
    have hm₁ : q₁.1 % (s + 1) < s + 1 := Nat.mod_lt q₁.1 (Nat.succ_pos s)
    have hm₂ : q₂.1 % (s + 1) < s + 1 := Nat.mod_lt q₂.1 (Nat.succ_pos s)
    exact fin_eq_of_div_mod_succ hdiv (by omega)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hodd_card]

private lemma card_evenBase_eq {k r s : ℕ} (hs : 1 ≤ s) {j : Fin (k + r)}
    {Jset : Finset (Fin (k + r))} (hJsub : Jset ⊆ code2OtherNodes k r s j) :
    ((Finset.range s).image (fun w ↦ 2 * (j.1 / (s + 1)) * s + w) ∪
      (Jset.filter fun q ↦ q.1 % (s + 1) < s).image
        (fun q ↦ 2 * (q.1 / (s + 1)) * s + q.1 % (s + 1))).card =
      s + (Jset.filter fun q ↦ q.1 % (s + 1) < s).card := by
  have hdisj : Disjoint ((Finset.range s).image fun w ↦ 2 * (j.1 / (s + 1)) * s + w)
      ((Jset.filter fun q ↦ q.1 % (s + 1) < s).image
        fun q ↦ 2 * (q.1 / (s + 1)) * s + q.1 % (s + 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hx2
    obtain ⟨hqJ, hq_lt⟩ := Finset.mem_filter.mp hq
    exact div_ne_of_mem_code2OtherNodes (hJsub hqJ) hq_lt
      (col_div_eq hs (by omega) (by have := Finset.mem_range.mp hw; omega) heq)
  have hinj_q : Set.InjOn (fun q : Fin (k + r) ↦ 2 * (q.1 / (s + 1)) * s + q.1 % (s + 1))
      ↑(Jset.filter fun q ↦ q.1 % (s + 1) < s) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hlt₁ := (Finset.mem_filter.mp hq₁).2; have hlt₂ := (Finset.mem_filter.mp hq₂).2
    exact fin_eq_of_div_mod_succ (col_div_eq hs (by omega) (by omega) heq)
      (col_mod_eq (by omega) (by omega) heq)
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range,
    Finset.card_image_of_injOn hinj_q]

/-- Every row `a` has `r ≤ (code2AccessColSet k r s j Jset a).card` when `Jset` has `r - s`
nodes outside `code2GroupNodes k r s j`. -/
theorem card_code2AccessColSet_ge {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {j : Fin (k + r)}
    {Jset : Finset (Fin (k + r))} (hJsub : Jset ⊆ code2OtherNodes k r s j)
    (hJcard : Jset.card = r - s) (a : Fin (code2GridLen k r s)) :
    r ≤ (code2AccessColSet k r s j Jset a).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Jset)
    (fun q : Fin (k + r) ↦ q.1 % (s + 1) < s)
  have hsub : (Finset.range s).image (fun w ↦ 2 * (j.1 / (s + 1)) * s + w) ∪
      (Jset.filter fun q ↦ q.1 % (s + 1) < s).image
        (fun q ↦ 2 * (q.1 / (s + 1)) * s + q.1 % (s + 1)) ⊆ evenAccessColSet k r s j Jset a := by
    intro x hx; rw [evenAccessColSet, Finset.mem_union]
    rcases Finset.mem_union.mp hx with hxj | hxq
    · exact Or.inl hxj
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hxq
      refine Or.inr (Finset.mem_biUnion.mpr ⟨q, hq, ?_⟩); split_ifs
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Finset.mem_filter.mp hq).2)
      · exact Finset.mem_singleton_self _
  have heven := (card_evenBase_eq hs hJsub).symm.le.trans (Finset.card_le_card hsub)
  rw [card_code2AccessColSet_eq_even_add hs]; omega

private lemma build_sDigit_tuple2 {s : ℕ} (hs : 1 ≤ s) :
    ∀ (t : ℕ) (d : Fin t → Fin s), ∃ a : Fin (s ^ t), ∀ v : Fin t, sDigit s a.1 v.1 = (d v).1
  | 0, _ => ⟨⟨0, by simp⟩, fun v ↦ Fin.elim0 v⟩
  | t + 1, d => by
    obtain ⟨a₀, ha₀⟩ := build_sDigit_tuple2 hs t (fun i ↦ d i.castSucc)
    refine ⟨finReplaceDigit ⟨a₀.1, lt_of_lt_of_le a₀.2 (Nat.pow_le_pow_right hs (Nat.le_succ t))⟩
      (Fin.last t) (d (Fin.last t)), fun v ↦ ?_⟩
    rcases Fin.eq_castSucc_or_eq_last v with ⟨i, rfl⟩ | rfl
    · rw [sDigit_finReplaceDigit_ne _ _ (Fin.val_ne_of_ne (Fin.ne_of_lt i.castSucc_lt_last))]
      exact ha₀ i
    · exact sDigit_finReplaceDigit_self _ _ _

/-- When `j % (s + 1) < s`, some chunk index `a ∈ code2ChunkIndices k r s j` attains minimum
column-set cardinality `(code2AccessColSet k r s j Jset a).card = r`. -/
theorem exists_card_code2AccessColSet_eq {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r)
    (hdvd : (s + 1) ∣ k + r) {j : Fin (k + r)} (hu : j.1 % (s + 1) < s)
    {Jset : Finset (Fin (k + r))} (hJsub : Jset ⊆ code2OtherNodes k r s j)
    (hJcard : Jset.card = r - s) :
    ∃ a ∈ code2ChunkIndices k r s j, (code2AccessColSet k r s j Jset a).card = r := by
  classical
  let d : Fin (code2GroupCount k r s) → Fin s := fun v' ↦
    if v'.1 = j.1 / (s + 1) then ⟨j.1 % (s + 1), hu⟩
    else if h : ∃ w : Fin s, ∀ q ∈ Jset,
        q.1 % (s + 1) < s → q.1 / (s + 1) = v'.1 → q.1 % (s + 1) ≠ w.1 then Classical.choose h
    else ⟨0, hs⟩
  obtain ⟨a₀, ha₀⟩ := build_sDigit_tuple2 hs (code2GroupCount k r s) d
  let a : Fin (code2GridLen k r s) := a₀
  have haj : a ∈ code2ChunkIndices k r s j := by
    rw [mem_code2ChunkIndices]
    simpa [a, d] using ha₀ ⟨j.1 / (s + 1), div_lt_code2GroupCount hdvd j.2⟩
  refine ⟨a, haj, le_antisymm ?_ (card_code2AccessColSet_ge hs hsr hJsub hJcard a)⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := Jset)
    (fun q : Fin (k + r) ↦ q.1 % (s + 1) < s)
  have hsub : evenAccessColSet k r s j Jset a ⊆
      (Finset.range s).image (fun w ↦ 2 * (j.1 / (s + 1)) * s + w) ∪
        (Jset.filter fun q ↦ q.1 % (s + 1) < s).image
          (fun q ↦ 2 * (q.1 / (s + 1)) * s + q.1 % (s + 1)) := by
    intro x hx; rw [evenAccessColSet, Finset.mem_union] at hx
    rcases hx with hxj | hxq
    · exact Finset.mem_union_left _ hxj
    · obtain ⟨q, hqF, hxq⟩ := Finset.mem_biUnion.mp hxq
      obtain ⟨hqJ, hq_lt⟩ := Finset.mem_filter.mp hqF; refine Finset.mem_union_right _ ?_
      split_ifs at hxq with hdig
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxq
        let qv : Fin (code2GroupCount k r s) := ⟨q.1 / (s + 1), div_lt_code2GroupCount hdvd q.2⟩
        have hqv_ne : qv.1 ≠ j.1 / (s + 1) := div_ne_of_mem_code2OtherNodes (hJsub hqJ) hq_lt
        by_cases hex : ∃ w' : Fin s, ∀ q' ∈ Jset,
            q'.1 % (s + 1) < s → q'.1 / (s + 1) = qv.1 → q'.1 % (s + 1) ≠ w'.1
        · exfalso; have hd_eq : d qv = Classical.choose hex := by
            dsimp [d]; rw [ite_false_acc hqv_ne, dite_true_acc hex]
          exact Classical.choose_spec hex q hqJ hq_lt rfl
            (by rw [← hd_eq, ← ha₀ qv]; exact hdig.symm)
        · push Not at hex
          obtain ⟨q', hq'J, hq'_lt, hq'_div, hq'_mod⟩ := hex ⟨w, Finset.mem_range.mp hw⟩
          exact Finset.mem_image.mpr ⟨q', Finset.mem_filter.mpr ⟨hq'J, hq'_lt⟩, by
            dsimp [qv] at hq'_div; rw [hq'_div, hq'_mod]⟩
      · rw [Finset.mem_singleton] at hxq; exact hxq ▸ Finset.mem_image_of_mem _ hqF
  have heven_le := (Finset.card_le_card hsub).trans (card_evenBase_eq hs hJsub).le
  rw [card_code2AccessColSet_eq_even_add hs]; omega

private lemma evenAccessColSet_subset_of_same_div {k r s : ℕ} (j : Fin (k + r))
    (Jset : Finset (Fin (k + r))) {a₁ a₂ : Fin (code2GridLen k r s)} {q : Fin (k + r)}
    (hqJ : q ∈ Jset) (hq_lt : q.1 % (s + 1) < s)
    (hqdig : sDigit s a₂.1 (q.1 / (s + 1)) = q.1 % (s + 1))
    (hsame : ∀ v' ≠ q.1 / (s + 1), sDigit s a₁.1 v' = sDigit s a₂.1 v') :
    evenAccessColSet k r s j Jset a₁ ⊆ evenAccessColSet k r s j Jset a₂ := by
  intro x hx; simp only [evenAccessColSet, Finset.mem_union] at hx ⊢
  rcases hx with hxj | hxp
  · exact Or.inl hxj
  · obtain ⟨p, hpF, hxp⟩ := Finset.mem_biUnion.mp hxp
    obtain ⟨_, hp_lt⟩ := Finset.mem_filter.mp hpF; refine Or.inr (Finset.mem_biUnion.mpr ?_)
    by_cases hpq : p.1 / (s + 1) = q.1 / (s + 1)
    · refine ⟨q, Finset.mem_filter.mpr ⟨hqJ, hq_lt⟩, ?_⟩
      rw [ite_true_acc hqdig]; split_ifs at hxp
      · rwa [hpq] at hxp
      · rw [Finset.mem_singleton] at hxp; subst hxp
        exact hpq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hp_lt)
    · exact ⟨p, hpF, by rwa [hsame (p.1 / (s + 1)) hpq] at hxp⟩

private lemma card_code2AccessColSet_lt_of_notMem {k r s : ℕ} (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) {j : Fin (k + r)} {Jset : Finset (Fin (k + r))}
    (hJsub : Jset ⊆ code2OtherNodes k r s j) {a : Fin (code2GridLen k r s)}
    {q : Fin (k + r)} (hqJ : q ∈ Jset) (hq_lt : q.1 % (s + 1) < s)
    (hdig : sDigit s a.1 (q.1 / (s + 1)) = q.1 % (s + 1)) {w : Fin s}
    (hnot : ∀ q' ∈ Jset,
      q'.1 % (s + 1) < s → q'.1 / (s + 1) = q.1 / (s + 1) → q'.1 % (s + 1) ≠ w.1) :
    (code2AccessColSet k r s j Jset (gridReplace2 hdvd a q w)).card <
      (code2AccessColSet k r s j Jset a).card := by
  rw [card_code2AccessColSet_eq_even_add hs, card_code2AccessColSet_eq_even_add hs]
  refine Nat.add_lt_add_right (Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (evenAccessColSet_subset_of_same_div j Jset hqJ hq_lt hdig fun v' hv' ↦
      gridReplace2_sDigit_ne hdvd a q hv' w)).mpr ⟨2 * (q.1 / (s + 1)) * s + w.1, ?_, ?_⟩)) _
  · rw [evenAccessColSet, Finset.mem_union]
    refine Or.inr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqJ, hq_lt⟩, ?_⟩)
    rw [ite_true_acc hdig]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr w.2)
  · rw [evenAccessColSet, Finset.mem_union]; rintro (hxj | hxp)
    · obtain ⟨w', hw', heq⟩ := Finset.mem_image.mp hxj
      exact div_ne_of_mem_code2OtherNodes (hJsub hqJ) hq_lt (col_div_eq hs (by omega)
        (by have := Finset.mem_range.mp hw'; omega) heq.symm)
    · obtain ⟨p, hpF, hxp⟩ := Finset.mem_biUnion.mp hxp
      obtain ⟨hpJ, hp_lt⟩ := Finset.mem_filter.mp hpF
      by_cases hpq : p.1 / (s + 1) = q.1 / (s + 1)
      · have hpdig_ne : sDigit s (gridReplace2 hdvd a q w).1 (p.1 / (s + 1)) ≠ p.1 % (s + 1) := by
          rw [hpq, gridReplace2_sDigit_self]; exact fun hweq ↦ hnot p hpJ hp_lt hpq hweq.symm
        rw [ite_false_acc hpdig_ne, Finset.mem_singleton] at hxp
        exact hnot p hpJ hp_lt hpq (col_mod_eq (by omega) (by omega) hxp).symm
      · split_ifs at hxp
        · obtain ⟨w', hw', heq⟩ := Finset.mem_image.mp hxp
          exact hpq (col_div_eq hs (by have := Finset.mem_range.mp hw'; omega) (by omega) heq)
        · rw [Finset.mem_singleton] at hxp
          exact hpq (col_div_eq hs (by omega) (by omega) hxp.symm)

private lemma card_code2AccessColSet_eq_of_same_div {k r s : ℕ} (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (j : Fin (k + r)) (Jset : Finset (Fin (k + r)))
    (a : Fin (code2GridLen k r s)) {q p : Fin (k + r)} (hqJ : q ∈ Jset) (hpJ : p ∈ Jset)
    (hq_lt : q.1 % (s + 1) < s) (hp_lt : p.1 % (s + 1) < s) (hpq : p.1 / (s + 1) = q.1 / (s + 1))
    (hpdig : sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1)) :
    (code2AccessColSet k r s j Jset (gridReplace2 hdvd a q ⟨q.1 % (s + 1), hq_lt⟩)).card =
      (code2AccessColSet k r s j Jset a).card := by
  rw [card_code2AccessColSet_eq_even_add hs, card_code2AccessColSet_eq_even_add hs]
  refine congrArg (· + _) (congrArg Finset.card (Finset.Subset.antisymm
    (evenAccessColSet_subset_of_same_div j Jset hpJ hp_lt hpdig fun v' hv' ↦
      gridReplace2_sDigit_ne hdvd a q (fun h ↦ hv' (h.trans hpq.symm)) _)
    (evenAccessColSet_subset_of_same_div j Jset hqJ hq_lt (gridReplace2_sDigit_self hdvd a q _)
      fun v' hv' ↦ (gridReplace2_sDigit_ne hdvd a q hv' _).symm)))

private lemma accessNodeRowTerm_mod_lt_eq_sum {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F) (i : Fin r) {p : Fin (k + r)}
    (hp : p.1 % (s + 1) < s) {a : Fin (code2GridLen k r s)}
    (ha : sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1)) :
    accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i p a =
      ∑ w : Fin s, A i ⟨2 * (p.1 / (s + 1)) * s + w.1, code2_colIdx_lt_of_lt hdvd hbound p.2 w.2⟩
        *ᵥ (offPsiAccess Ψ₃ Ψ₄ w.1 (p.1 % (s + 1)) *ᵥ
          chunk m (code2GridLen k r s) (c p) (gridReplace2 hdvd a p w)) := by
  dsimp only [accessNodeRowTerm]
  rw [dite_true_acc hp, ite_true_acc ha, ← sum_fin_trichotomy_access hp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; dsimp only [offPsiAccess]
  rcases lt_trichotomy w.1 (p.1 % (s + 1)) with hlt | heq | hgt
  · rw [ite_true_acc hlt, ite_true_acc hlt]; rfl
  · have hnot : ¬ w.1 < p.1 % (s + 1) := by omega
    rw [ite_false_acc hnot, ite_true_acc heq, ite_false_acc hnot, ite_true_acc heq,
      Matrix.one_mulVec]
    have hrep : gridReplace2 hdvd a p w = a := Fin.ext (by
      change replaceDigit s a.1 (p.1 / (s + 1)) w.1 = a.1; rw [heq, ← ha, replaceDigit_self])
    rw [hrep]; congr 2; exact Fin.ext (by simp [heq])
  · rw [ite_false_acc (by omega : ¬ w.1 < p.1 % (s + 1)),
      ite_false_acc (by omega : w.1 ≠ p.1 % (s + 1)),
      ite_false_acc (by omega : ¬ w.1 < p.1 % (s + 1)),
      ite_false_acc (by omega : w.1 ≠ p.1 % (s + 1))]; rfl

private lemma accessNodeRowTerm_eq_zero_of_helper {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    {c : Fin (k + r) → Fin (code2Subpacket k r s m) → F} {j t : Fin (k + r)} (htj : t ≠ j)
    (ht_zero : ∀ b ∈ code2ChunkIndices k r s j, chunk m (code2GridLen k r s) (c t) b = 0)
    (i : Fin r) {a : Fin (code2GridLen k r s)} (ha : a ∈ code2ChunkIndices k r s j) :
    accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i t a = 0 := by
  have hadig : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1) := mem_code2ChunkIndices.mp ha
  dsimp only [accessNodeRowTerm]
  by_cases ht_lt : t.1 % (s + 1) < s
  · rw [dite_true_acc ht_lt]
    by_cases htdig : sDigit s a.1 (t.1 / (s + 1)) = t.1 % (s + 1)
    · rw [ite_true_acc htdig]
      have hdiv_ne : t.1 / (s + 1) ≠ j.1 / (s + 1) := fun hdiv ↦
        htj (fin_eq_of_div_mod_succ hdiv (htdig.symm.trans (hdiv ▸ hadig)))
      have hz : ∀ M : Matrix (Fin m) (Fin m) F, ∀ w : Fin s,
          A i ⟨2 * (t.1 / (s + 1)) * s + w.1, code2_colIdx_lt_of_lt hdvd hbound t.2 w.2⟩ *ᵥ
            (M *ᵥ chunk m (code2GridLen k r s) (c t)
              (finReplaceDigit a ⟨t.1 / (s + 1), div_lt_code2GroupCount hdvd t.2⟩ w)) = 0 := by
        intro M w
        have hw_mem : gridReplace2 hdvd a t w ∈ code2ChunkIndices k r s j :=
          mem_code2ChunkIndices.mpr ((gridReplace2_sDigit_ne hdvd a t hdiv_ne.symm w).trans hadig)
        change A i _ *ᵥ (M *ᵥ chunk m (code2GridLen k r s) (c t) (gridReplace2 hdvd a t w)) = 0
        rw [ht_zero _ hw_mem, Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [Finset.sum_eq_zero (fun w _ ↦ by split_ifs <;> [exact hz Ψ₃ w; rfl]),
        Finset.sum_eq_zero (fun w _ ↦ by split_ifs <;> [exact hz Ψ₄ w; rfl]),
        ht_zero a ha, Matrix.mulVec_zero, zero_add, add_zero]
    · rw [ite_false_acc htdig, ht_zero a ha, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · rw [dite_false_acc ht_lt, ht_zero a ha, Matrix.mulVec_zero]

private lemma sum_univ_eq_j_add_helpers2 {M : Type*} [AddCommMonoid M] {k r s : ℕ}
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) {G : Finset (Fin (k + r))}
    (hGsub : G ⊆ code2OtherNodes k r s j) (f : Fin (k + r) → M) :
    (∑ p : Fin (k + r), f p) = f j + (∑ t ∈ code2HelperFinsetLt k r s j G, f t) +
      ∑ q ∈ code2OtherNodes k r s j \ G, f q := by
  set H := code2HelperFinsetLt k r s j G; set Jset := code2OtherNodes k r s j \ G
  have hdisj_jH : Disjoint ({j} : Finset (Fin (k + r))) H :=
    Finset.disjoint_singleton_left.mpr (notMem_code2HelperFinsetLt_self hu hGsub)
  have hdisj_jHJ : Disjoint ({j} ∪ H) Jset := by
    rw [Finset.disjoint_left]; intro p hp1 hpJ; obtain ⟨hpO, hpNG⟩ := Finset.mem_sdiff.mp hpJ
    rcases Finset.mem_union.mp hp1 with hpj | hpH
    · rw [Finset.mem_singleton.mp hpj] at hpO
      exact (mem_code2OtherNodes.mp hpO) (mem_code2GroupNodes_self hu)
    · rcases mem_code2HelperFinsetLt.mp hpH with hpG | hpE
      · exact hpNG hpG
      · exact (mem_code2OtherNodes.mp hpO) (Finset.mem_of_mem_erase hpE)
  have huniv : ({j} ∪ H) ∪ Jset = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hpGrp : p ∈ code2GroupNodes k r s j
    · by_cases hpj : p = j
      · exact Or.inl (Or.inl hpj)
      · exact Or.inl (Or.inr (mem_code2HelperFinsetLt.mpr
          (Or.inr (Finset.mem_erase.mpr ⟨hpj, hpGrp⟩))))
    · by_cases hpG : p ∈ G
      · exact Or.inl (Or.inr (mem_code2HelperFinsetLt.mpr (Or.inl hpG)))
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨mem_code2OtherNodes.mpr hpGrp, hpG⟩)
  rw [← huniv, Finset.sum_union hdisj_jHJ, Finset.sum_union hdisj_jH, Finset.sum_singleton]

private def code2ColOfNonhelper {K k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r) (a : Fin (code2GridLen k r s))
    (q : Fin (k + r)) : Fin (K + r) :=
  if hq : q.1 % (s + 1) < s then
    ⟨2 * (q.1 / (s + 1)) * s + q.1 % (s + 1), code2_colIdx_lt_of_lt hdvd hbound q.2 hq⟩
  else
    ⟨2 * (q.1 / (s + 1)) * s + s + sDigit s a.1 (q.1 / (s + 1)),
      code2_last_colIdx_lt_of_lt hdvd hbound q.2 (sDigit_lt hs)⟩

private def code2NonhelperAggregatedVec {F : Type*} [Field F] {k r s m : ℕ}
    (hdvd : (s + 1) ∣ k + r) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (Jset : Finset (Fin (k + r))) (a : Fin (code2GridLen k r s)) (q : Fin (k + r)) : Fin m → F :=
  if hq : q.1 % (s + 1) < s then
    (if sDigit s a.1 (q.1 / (s + 1)) = q.1 % (s + 1) then 0
     else (if sDigit s a.1 (q.1 / (s + 1)) < q.1 % (s + 1) then Ψ₁ else Ψ₂) *ᵥ
       chunk m (code2GridLen k r s) (c q) a) +
    ∑ p ∈ Jset.filter (fun p ↦ p.1 % (s + 1) < s),
      if sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1) ∧ p.1 / (s + 1) = q.1 / (s + 1) then
        offPsiAccess Ψ₃ Ψ₄ (q.1 % (s + 1)) (p.1 % (s + 1)) *ᵥ
          chunk m (code2GridLen k r s) (c p) (gridReplace2 hdvd a p ⟨q.1 % (s + 1), hq⟩)
      else 0
  else chunk m (code2GridLen k r s) (c q) a

private lemma sum_nonhelpers_code2_eq_aggregated {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code2Subpacket k r s m) → F)
    (Jset : Finset (Fin (k + r))) (a : Fin (code2GridLen k r s))
    (hoff : ∀ p ∈ Jset, p.1 % (s + 1) < s → sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1) →
      ∀ w : Fin s, (∀ q' ∈ Jset, q'.1 % (s + 1) < s → q'.1 / (s + 1) = p.1 / (s + 1) →
        q'.1 % (s + 1) ≠ w.1) →
      chunk m (code2GridLen k r s) (c p) (gridReplace2 hdvd a p w) = 0) (i : Fin r) :
    (∑ p ∈ Jset, accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i p a) =
      ∑ q ∈ Jset, A i (code2ColOfNonhelper hs hdvd hbound a q) *ᵥ
        code2NonhelperAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q := by
  rw [← Finset.sum_filter_add_sum_filter_not Jset (fun p : Fin (k + r) ↦ p.1 % (s + 1) < s),
    ← Finset.sum_filter_add_sum_filter_not Jset (fun q : Fin (k + r) ↦ q.1 % (s + 1) < s)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun q hqF ↦ by
    have hge : ¬ q.1 % (s + 1) < s := (Finset.mem_filter.mp hqF).2
    dsimp only [accessNodeRowTerm, code2ColOfNonhelper, code2NonhelperAggregatedVec]
    rw [dite_false_acc hge, dite_false_acc hge, dite_false_acc hge])
  set Jlt := Jset.filter fun p : Fin (k + r) ↦ p.1 % (s + 1) < s
  let diagV (q : Fin (k + r)) : Fin m → F :=
    (if sDigit s a.1 (q.1 / (s + 1)) < q.1 % (s + 1) then Ψ₁ else Ψ₂) *ᵥ
      chunk m (code2GridLen k r s) (c q) a
  let offV (p q : Fin (k + r)) : Fin m → F :=
    if hq : q.1 % (s + 1) < s then offPsiAccess Ψ₃ Ψ₄ (q.1 % (s + 1)) (p.1 % (s + 1)) *ᵥ
      chunk m (code2GridLen k r s) (c p) (gridReplace2 hdvd a p ⟨q.1 % (s + 1), hq⟩) else 0
  have hp_rw : ∀ p ∈ Jlt, accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i p a =
      ∑ q ∈ Jlt, ((if p = q ∧ sDigit s a.1 (q.1 / (s + 1)) ≠ q.1 % (s + 1) then
          A i (code2ColOfNonhelper hs hdvd hbound a q) *ᵥ diagV q else 0) +
        (if sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1) ∧ p.1 / (s + 1) = q.1 / (s + 1) then
          A i (code2ColOfNonhelper hs hdvd hbound a q) *ᵥ offV p q else 0)) := by
    intro p hpF; obtain ⟨hpJ, hp_lt⟩ := Finset.mem_filter.mp hpF; rw [Finset.sum_add_distrib]
    by_cases hpdig : sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1)
    · rw [accessNodeRowTerm_mod_lt_eq_sum hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i hp_lt hpdig,
        Finset.sum_eq_zero (fun q _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.1 ▸ hpdig) h.2),
        zero_add]
      let g : Fin s → Fin m → F := fun w ↦
        A i ⟨2 * (p.1 / (s + 1)) * s + w.1, code2_colIdx_lt_of_lt hdvd hbound p.2 w.2⟩ *ᵥ
          (offPsiAccess Ψ₃ Ψ₄ w.1 (p.1 % (s + 1)) *ᵥ
            chunk m (code2GridLen k r s) (c p) (gridReplace2 hdvd a p w))
      have hw_split : ∀ w : Fin s, g w = ∑ q ∈ Jlt,
          if p.1 / (s + 1) = q.1 / (s + 1) ∧ w.1 = q.1 % (s + 1) then g w else 0 := by
        intro w; by_cases hex : ∃ q ∈ Jlt, p.1 / (s + 1) = q.1 / (s + 1) ∧ w.1 = q.1 % (s + 1)
        · obtain ⟨q₀, hq₀F, hdiv₀, hmod₀⟩ := hex; symm
          rw [Finset.sum_eq_single q₀
            (fun q _ hqne ↦ ite_eq_right_iff.mpr fun h ↦ absurd
              (fin_eq_of_div_mod_succ (h.1.symm.trans hdiv₀) (h.2.symm.trans hmod₀)) hqne)
            (fun hnot ↦ absurd hq₀F hnot), ite_true_acc ⟨hdiv₀, hmod₀⟩]
        · push Not at hex
          have hg0 : g w = 0 := by
            dsimp only [g]
            rw [hoff p hpJ hp_lt hpdig w fun q' hq'J hq'_lt hdiv hmod ↦
                hex q' (Finset.mem_filter.mpr ⟨hq'J, hq'_lt⟩) hdiv.symm hmod.symm,
              Matrix.mulVec_zero, Matrix.mulVec_zero]
          rw [hg0]; symm; exact Finset.sum_eq_zero fun q hqF ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 (hex q hqF h.1)
      change (∑ w : Fin s, g w) = _
      rw [Finset.sum_congr rfl fun w _ ↦ hw_split w, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hqF ↦ ?_
      have hq_lt : q.1 % (s + 1) < s := (Finset.mem_filter.mp hqF).2
      by_cases hpq : p.1 / (s + 1) = q.1 / (s + 1)
      · rw [ite_true_acc ⟨hpdig, hpq⟩]; let w₀ : Fin s := ⟨q.1 % (s + 1), hq_lt⟩
        rw [Finset.sum_eq_single w₀
          (fun w _ hwne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.2) hwne)
          (fun hnot ↦ absurd (Finset.mem_univ w₀) hnot), ite_true_acc ⟨hpq, rfl⟩]
        have hcol : (⟨2 * (p.1 / (s + 1)) * s + w₀.1,
            code2_colIdx_lt_of_lt hdvd hbound p.2 w₀.2⟩ : Fin (K + r)) =
            code2ColOfNonhelper hs hdvd hbound a q := by
          dsimp only [code2ColOfNonhelper]; rw [dite_true_acc hq_lt]
          exact Fin.ext (by dsimp only [w₀]; rw [hpq])
        dsimp only [g, offV, w₀]; rw [dite_true_acc hq_lt, hcol]
      · rw [ite_false_acc (fun h ↦ hpq h.2)]
        exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hpq
    · dsimp only [accessNodeRowTerm]; rw [dite_true_acc hp_lt, ite_false_acc hpdig]
      have hoff0 : (∑ q ∈ Jlt, if sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1) ∧
          p.1 / (s + 1) = q.1 / (s + 1) then
          A i (code2ColOfNonhelper hs hdvd hbound a q) *ᵥ offV p q else 0) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hpdig
      rw [hoff0, add_zero]; symm
      rw [Finset.sum_eq_single p
        (fun q _ hqp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hqp)
        (fun hnot ↦ absurd hpF hnot), ite_true_acc ⟨rfl, hpdig⟩]
      dsimp only [code2ColOfNonhelper, diagV]; rw [dite_true_acc hp_lt]
  rw [Finset.sum_congr rfl hp_rw, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hqF ↦ ?_
  have hq_lt : q.1 % (s + 1) < s := (Finset.mem_filter.mp hqF).2
  dsimp only [code2NonhelperAggregatedVec]
  rw [Finset.sum_add_distrib, dite_true_acc hq_lt, Matrix.mulVec_add, Matrix.mulVec_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun p _ ↦ by
    dsimp only [offV]; rw [dite_true_acc hq_lt]; split_ifs <;> [rfl; rw [Matrix.mulVec_zero]])
  by_cases hqdig : sDigit s a.1 (q.1 / (s + 1)) = q.1 % (s + 1)
  · rw [ite_true_acc hqdig, Matrix.mulVec_zero]
    exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd hqdig h.2
  · rw [ite_false_acc hqdig, Finset.sum_eq_single q
      (fun p _ hpq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hpq)
      (fun hnot ↦ absurd hqF hnot), ite_true_acc ⟨rfl, hqdig⟩]

private lemma code2_mds_step_at_row {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    {c : Fin (k + r) → Fin (code2Subpacket k r s m) → F}
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) {Jset : Finset (Fin (k + r))}
    (hJsub : Jset ⊆ code2OtherNodes k r s j) (hJcard : Jset.card = r - s)
    {a : Fin (code2GridLen k r s)} (ha : a ∈ code2ChunkIndices k r s j)
    (hrow : ∀ i : Fin r, accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i j a +
      ∑ q ∈ Jset, accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i q a = 0)
    (hoff : ∀ p ∈ Jset, p.1 % (s + 1) < s → sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1) →
      ∀ w : Fin s, (∀ q' ∈ Jset, q'.1 % (s + 1) < s → q'.1 / (s + 1) = p.1 / (s + 1) →
        q'.1 % (s + 1) ≠ w.1) →
      chunk m (code2GridLen k r s) (c p) (gridReplace2 hdvd a p w) = 0) :
    (∀ w : Fin s, chunk m (code2GridLen k r s) (c j) (gridReplace2 hdvd a j w) = 0) ∧
    (∀ q ∈ Jset, code2NonhelperAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q = 0) := by
  have hadig : sDigit s a.1 (j.1 / (s + 1)) = j.1 % (s + 1) := mem_code2ChunkIndices.mp ha
  have hcard_sum : Fintype.card (Fin s ⊕ Jset) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hJcard]; omega
  let eIdx : Fin r ≃ Fin s ⊕ Jset := (Fintype.equivFinOfCardEq hcard_sum).symm
  let col0 : Fin s ⊕ Jset → Fin (K + r) := Sum.elim
    (fun w ↦ ⟨2 * (j.1 / (s + 1)) * s + w.1, code2_colIdx_lt_of_lt hdvd hbound j.2 w.2⟩)
    (fun q ↦ code2ColOfNonhelper hs hdvd hbound a q.1)
  have hcol_lt : ∀ {q : Fin (k + r)} (hq : q.1 % (s + 1) < s),
      (code2ColOfNonhelper hs hdvd hbound a q).1 = 2 * (q.1 / (s + 1)) * s + q.1 % (s + 1) :=
    fun hq ↦ by dsimp only [code2ColOfNonhelper]; rw [dite_true_acc hq]
  have hcol_ge : ∀ {q : Fin (k + r)} (hq : ¬ q.1 % (s + 1) < s),
      (code2ColOfNonhelper hs hdvd hbound a q).1 =
        2 * (q.1 / (s + 1)) * s + s + sDigit s a.1 (q.1 / (s + 1)) :=
    fun hq ↦ by dsimp only [code2ColOfNonhelper]; rw [dite_false_acc hq]
  have hcol_jw : ∀ (w : Fin s) {q : Fin (k + r)}, q ∈ Jset →
      2 * (j.1 / (s + 1)) * s + w.1 ≠ (code2ColOfNonhelper hs hdvd hbound a q).1 := by
    intro w q hq hv
    by_cases hq_lt : q.1 % (s + 1) < s
    · rw [hcol_lt hq_lt] at hv
      exact div_ne_of_mem_code2OtherNodes (hJsub hq) hq_lt (col_div_eq hs (w₁ := w.1)
        (w₂ := q.1 % (s + 1)) (by have := w.2; omega) (by omega) hv).symm
    · rw [hcol_ge hq_lt] at hv; have hmod := congrArg (· % (2 * s)) hv
      have hd := sDigit_lt (a := a.1) (v := q.1 / (s + 1)) hs
      rw [two_mul_s_add_mod (by have := w.2; omega), add_assoc,
        two_mul_s_add_mod (by omega)] at hmod; have := w.2; omega
  have hcol0_inj : Function.Injective col0 := by
    rintro (w₁ | ⟨q₁, hq₁⟩) (w₂ | ⟨q₂, hq₂⟩) heq
    · have hv : 2 * (j.1 / (s + 1)) * s + w₁.1 = 2 * (j.1 / (s + 1)) * s + w₂.1 :=
        congrArg Fin.val heq
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact absurd (congrArg Fin.val heq) (hcol_jw w₁ hq₂)
    · exact absurd (congrArg Fin.val heq).symm (hcol_jw w₂ hq₁)
    · refine congrArg Sum.inr (Subtype.ext ?_)
      have hv : (code2ColOfNonhelper hs hdvd hbound a q₁).1 =
          (code2ColOfNonhelper hs hdvd hbound a q₂).1 := congrArg Fin.val heq
      have hd₁ := sDigit_lt (a := a.1) (v := q₁.1 / (s + 1)) hs
      have hd₂ := sDigit_lt (a := a.1) (v := q₂.1 / (s + 1)) hs
      by_cases hlt₁ : q₁.1 % (s + 1) < s <;> by_cases hlt₂ : q₂.1 % (s + 1) < s
      · rw [hcol_lt hlt₁, hcol_lt hlt₂] at hv
        exact fin_eq_of_div_mod_succ
          (col_div_eq hs (w₁ := q₁.1 % (s + 1)) (w₂ := q₂.1 % (s + 1)) (by omega) (by omega) hv)
          (col_mod_eq (w₁ := q₁.1 % (s + 1)) (w₂ := q₂.1 % (s + 1)) (by omega) (by omega) hv)
      · rw [hcol_lt hlt₁, hcol_ge hlt₂] at hv; have hm := congrArg (· % (2 * s)) hv
        rw [two_mul_s_add_mod (by omega), add_assoc, two_mul_s_add_mod (by omega)] at hm; omega
      · rw [hcol_ge hlt₁, hcol_lt hlt₂] at hv; have hm := congrArg (· % (2 * s)) hv
        rw [add_assoc, two_mul_s_add_mod (by omega), two_mul_s_add_mod (by omega)] at hm; omega
      · rw [hcol_ge hlt₁, hcol_ge hlt₂] at hv
        have hdiv := col_div_eq hs (w₁ := s + sDigit s a.1 (q₁.1 / (s + 1)))
          (w₂ := s + sDigit s a.1 (q₂.1 / (s + 1)))
          (Nat.add_lt_add_left hd₁ s |>.trans_eq (two_mul s).symm)
          (Nat.add_lt_add_left hd₂ s |>.trans_eq (two_mul s).symm)
          (by simpa [add_assoc] using hv)
        have hm₁ : q₁.1 % (s + 1) < s + 1 := Nat.mod_lt q₁.1 (Nat.succ_pos s)
        have hm₂ : q₂.1 % (s + 1) < s + 1 := Nat.mod_lt q₂.1 (Nat.succ_pos s)
        exact fin_eq_of_div_mod_succ hdiv (by omega : q₁.1 % (s + 1) = q₂.1 % (s + 1))
  let jVec : Fin s → Fin m → F := fun w ↦ offPsiAccess Ψ₃ Ψ₄ w.1 (j.1 % (s + 1)) *ᵥ
    chunk m (code2GridLen k r s) (c j) (gridReplace2 hdvd a j w)
  let y0 : Fin s ⊕ Jset → Fin m → F :=
    Sum.elim jVec (fun q ↦ code2NonhelperAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q.1)
  have hsum0 : ∀ i : Fin r, ∑ idx : Fin r, A i (col0 (eIdx idx)) *ᵥ y0 (eIdx idx) = 0 := by
    intro i; rw [Fintype.sum_equiv eIdx _ (fun z ↦ A i (col0 z) *ᵥ y0 z) (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    have hj_term :=
      (accessNodeRowTerm_mod_lt_eq_sum hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i hu hadig).symm
    have hJ_term : (∑ q : Jset, A i (code2ColOfNonhelper hs hdvd hbound a q.1) *ᵥ
        code2NonhelperAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q.1) =
        ∑ q ∈ Jset, accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i q a := by
      rw [Finset.sum_coe_sort Jset (fun q ↦ A i (code2ColOfNonhelper hs hdvd hbound a q) *ᵥ
        code2NonhelperAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q),
        ← sum_nonhelpers_code2_eq_aggregated hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a hoff i]
    exact (congrArg₂ (· + ·) hj_term hJ_term).trans (hrow i)
  have hy0_zero : ∀ z : Fin s ⊕ Jset, y0 z = 0 := fun z ↦ by
    simpa using baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero hA
      (hcol0_inj.comp eIdx.injective) hsum0 (eIdx.symm z)
  have hcard_m : Fintype.card (Fin m) = m := Fintype.card_fin m
  refine ⟨fun w ↦ ?_, fun q hqJ ↦ hy0_zero (Sum.inr ⟨q, hqJ⟩)⟩
  have hjw : jVec w = 0 := hy0_zero (Sum.inl w); dsimp only [jVec, offPsiAccess] at hjw
  rcases lt_trichotomy w.1 (j.1 % (s + 1)) with hlt | heq | hgt
  · rw [ite_true_acc hlt] at hjw; exact mulVec_eq_zero_of_rank_eq (hΨ₃.trans hcard_m.symm) hjw
  · have h1 : ¬ w.1 < j.1 % (s + 1) := by omega
    rwa [ite_false_acc h1, ite_true_acc heq, Matrix.one_mulVec] at hjw
  · rw [ite_false_acc (by omega : ¬ w.1 < j.1 % (s + 1)),
      ite_false_acc (by omega : w.1 ≠ j.1 % (s + 1))] at hjw
    exact mulVec_eq_zero_of_rank_eq (hΨ₄.trans hcard_m.symm) hjw

private lemma eq_zero_of_code2Aggregated_eq_zero {F : Type*} [Field F] {k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {c : Fin (k + r) → Fin (code2Subpacket k r s m) → F}
    {j : Fin (k + r)} {Jset : Finset (Fin (k + r))} (hJsub : Jset ⊆ code2OtherNodes k r s j)
    {a : Fin (code2GridLen k r s)} (ha : a ∈ code2ChunkIndices k r s j)
    (hagg_a : ∀ q ∈ Jset, code2NonhelperAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q = 0)
    (hagg_same : ∀ a' ∈ code2ChunkIndices k r s j,
      (code2AccessColSet k r s j Jset a').card = (code2AccessColSet k r s j Jset a).card →
      ∀ q' ∈ Jset, code2NonhelperAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a' q' = 0) :
    ∀ q ∈ Jset, chunk m (code2GridLen k r s) (c q) a = 0 := by
  have hcard_m : Fintype.card (Fin m) = m := Fintype.card_fin m
  set Jlt := Jset.filter fun p : Fin (k + r) ↦ p.1 % (s + 1) < s
  intro q hqJ; have hbq := hagg_a q hqJ; dsimp only [code2NonhelperAggregatedVec] at hbq
  by_cases hq_lt : q.1 % (s + 1) < s
  · rw [dite_true_acc hq_lt] at hbq; have hqF : q ∈ Jlt := Finset.mem_filter.mpr ⟨hqJ, hq_lt⟩
    by_cases hqdig : sDigit s a.1 (q.1 / (s + 1)) = q.1 % (s + 1)
    · rw [ite_true_acc hqdig, zero_add, Finset.sum_eq_single q (fun p _ hpq ↦ by
          split_ifs with h
          · exact (hpq (fin_eq_of_div_mod_succ h.2 (h.1.symm.trans (h.2 ▸ hqdig)))).elim
          · rfl) (fun hnot ↦ (hnot hqF).elim), ite_true_acc ⟨hqdig, rfl⟩] at hbq
      dsimp only [offPsiAccess] at hbq
      rw [ite_false_acc (lt_irrefl _), ite_true_acc rfl, Matrix.one_mulVec] at hbq
      have hself : gridReplace2 hdvd a q ⟨q.1 % (s + 1), hq_lt⟩ = a := Fin.ext
        (by change replaceDigit s a.1 (q.1 / (s + 1)) (q.1 % (s + 1)) = a.1
            rw [← hqdig, replaceDigit_self])
      rwa [hself] at hbq
    · rw [ite_false_acc hqdig] at hbq
      by_cases hex : ∃ p ∈ Jlt,
          p.1 / (s + 1) = q.1 / (s + 1) ∧ p.1 % (s + 1) = sDigit s a.1 (q.1 / (s + 1))
      · obtain ⟨p, hpF, hpq_div, hp_mod⟩ := hex
        obtain ⟨hpJ, hp_lt⟩ := Finset.mem_filter.mp hpF
        have hpdig : sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1) := by rw [hpq_div, hp_mod]
        set a_q : Fin (code2GridLen k r s) := gridReplace2 hdvd a q ⟨q.1 % (s + 1), hq_lt⟩
        have hrep_eq : gridReplace2 hdvd a p ⟨q.1 % (s + 1), hq_lt⟩ = a_q :=
          Fin.ext (by simp [a_q, gridReplace2, hpq_div])
        have hsum_q : (∑ p' ∈ Jlt, if sDigit s a.1 (p'.1 / (s + 1)) = p'.1 % (s + 1) ∧
            p'.1 / (s + 1) = q.1 / (s + 1) then
              offPsiAccess Ψ₃ Ψ₄ (q.1 % (s + 1)) (p'.1 % (s + 1)) *ᵥ chunk m (code2GridLen k r s)
                (c p') (gridReplace2 hdvd a p' ⟨q.1 % (s + 1), hq_lt⟩) else 0) =
            offPsiAccess Ψ₃ Ψ₄ (q.1 % (s + 1)) (p.1 % (s + 1)) *ᵥ
              chunk m (code2GridLen k r s) (c p) a_q := by
          rw [Finset.sum_eq_single p (fun p' _ hp'p ↦ ite_eq_right_iff.mpr fun h ↦
              absurd (fin_eq_of_div_mod_succ (h.2.trans hpq_div.symm)
                (h.1.symm.trans (h.2 ▸ hp_mod.symm))) hp'p)
            (fun hnot ↦ absurd hpF hnot), ite_true_acc ⟨hpdig, hpq_div⟩, hrep_eq]
        rw [hsum_q] at hbq
        have hbp := hagg_same a_q (mem_code2ChunkIndices.mpr ((gridReplace2_sDigit_ne hdvd a q
          (div_ne_of_mem_code2OtherNodes (hJsub hqJ) hq_lt).symm _).trans
          (mem_code2ChunkIndices.mp ha))) (card_code2AccessColSet_eq_of_same_div
          hs hdvd j Jset a hqJ hpJ hq_lt hp_lt hpq_div hpdig) p hpJ
        dsimp only [code2NonhelperAggregatedVec] at hbp; rw [dite_true_acc hp_lt] at hbp
        have ha_q_qdig : sDigit s a_q.1 (q.1 / (s + 1)) = q.1 % (s + 1) :=
          gridReplace2_sDigit_self hdvd a q _
        have ha_q_pdig : sDigit s a_q.1 (p.1 / (s + 1)) = q.1 % (s + 1) := hpq_div ▸ ha_q_qdig
        have hp_mod_ne_q : p.1 % (s + 1) ≠ q.1 % (s + 1) := hp_mod.trans_ne hqdig
        have ha_q_pne : sDigit s a_q.1 (p.1 / (s + 1)) ≠ p.1 % (s + 1) :=
          ha_q_pdig ▸ hp_mod_ne_q.symm
        have hrep_back : gridReplace2 hdvd a_q q ⟨p.1 % (s + 1), hp_lt⟩ = a := by
          apply Fin.ext
          change replaceDigit s (replaceDigit s a.1 (q.1 / (s + 1)) (q.1 % (s + 1)))
            (q.1 / (s + 1)) (p.1 % (s + 1)) = a.1
          rw [replaceDigit_idem hq_lt, hp_mod, replaceDigit_self]
        have hsum_p : (∑ p' ∈ Jlt, if sDigit s a_q.1 (p'.1 / (s + 1)) = p'.1 % (s + 1) ∧
            p'.1 / (s + 1) = p.1 / (s + 1) then
              offPsiAccess Ψ₃ Ψ₄ (p.1 % (s + 1)) (p'.1 % (s + 1)) *ᵥ chunk m (code2GridLen k r s)
                (c p') (gridReplace2 hdvd a_q p' ⟨p.1 % (s + 1), hp_lt⟩) else 0) =
            offPsiAccess Ψ₃ Ψ₄ (p.1 % (s + 1)) (q.1 % (s + 1)) *ᵥ
              chunk m (code2GridLen k r s) (c q) a := by
          rw [Finset.sum_eq_single q (fun p' _ hp'q ↦ ite_eq_right_iff.mpr fun h ↦
              absurd (fin_eq_of_div_mod_succ (h.2.trans hpq_div)
                (h.1.symm.trans ((h.2.trans hpq_div) ▸ ha_q_qdig))) hp'q)
            (fun hnot ↦ absurd hqF hnot), ite_true_acc ⟨ha_q_qdig, hpq_div.symm⟩, hrep_back]
        rw [ite_false_acc ha_q_pne, hsum_p] at hbp; dsimp only [offPsiAccess] at hbq hbp
        by_cases hlt : sDigit s a.1 (q.1 / (s + 1)) < q.1 % (s + 1)
        · have hp_lt_q : p.1 % (s + 1) < q.1 % (s + 1) := hp_mod.trans_lt hlt
          have hnot_a_q_lt : ¬ sDigit s a_q.1 (p.1 / (s + 1)) < p.1 % (s + 1) := by
            rw [ha_q_pdig]; omega
          rw [ite_true_acc hlt, ite_false_acc (by omega : ¬ q.1 % (s + 1) < p.1 % (s + 1)),
            ite_false_acc hp_mod_ne_q.symm] at hbq
          rw [ite_false_acc hnot_a_q_lt, ite_true_acc hp_lt_q, add_comm] at hbp
          exact (eq_zero_of_psiPair_mulVec hΨpair hbq hbp).1
        · have hq_lt_p : q.1 % (s + 1) < p.1 % (s + 1) := by omega
          have ha_q_lt : sDigit s a_q.1 (p.1 / (s + 1)) < p.1 % (s + 1) :=
            ha_q_pdig.symm ▸ hq_lt_p
          rw [ite_false_acc hlt, ite_true_acc hq_lt_p] at hbq
          rw [ite_true_acc ha_q_lt, ite_false_acc (by omega : ¬ p.1 % (s + 1) < q.1 % (s + 1)),
            ite_false_acc hp_mod_ne_q, add_comm] at hbp
          exact (eq_zero_of_psiPair_mulVec_swap hΨpair hbq hbp).1
      · push Not at hex
        have hsum0 : (∑ p ∈ Jlt, if sDigit s a.1 (p.1 / (s + 1)) = p.1 % (s + 1) ∧
            p.1 / (s + 1) = q.1 / (s + 1) then
            offPsiAccess Ψ₃ Ψ₄ (q.1 % (s + 1)) (p.1 % (s + 1)) *ᵥ chunk m (code2GridLen k r s)
              (c p) (gridReplace2 hdvd a p ⟨q.1 % (s + 1), hq_lt⟩) else 0) = 0 :=
          Finset.sum_eq_zero fun p hpF ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans (by rw [h.2])) (hex p hpF h.2)
        rw [hsum0, add_zero] at hbq
        by_cases hlt : sDigit s a.1 (q.1 / (s + 1)) < q.1 % (s + 1)
        · rw [ite_true_acc hlt] at hbq
          exact mulVec_eq_zero_of_rank_eq (hΨ₁.trans hcard_m.symm) hbq
        · rw [ite_false_acc hlt] at hbq
          exact mulVec_eq_zero_of_rank_eq (hΨ₂.trans hcard_m.symm) hbq
  · rwa [dite_false_acc hq_lt] at hbq

/-- Kernel vanishing lemma for single-node direct-access repair (`j % (s + 1) < s`) in Generic
Construction 2: if `c ∈ code2` vanishes on `code2AccessedCoords k r s m j` at every helper in
`code2HelperFinsetLt k r s j G`, then `c j = 0`. -/
theorem code2_eq_zero_of_accessedCoords_eq_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m)
    (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m) (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) {G : Finset (Fin (k + r))}
    (hGsub : G ⊆ code2OtherNodes k r s j) (hGcard : G.card = k)
    {c : Fin (k + r) → Fin (code2Subpacket k r s m) → F}
    (hc : c ∈ code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)
    (hobs : ∀ (t : (↑(code2HelperFinsetLt k r s j G) : Set (Fin (k + r))))
      (x : code2AccessedCoords k r s m j), c t.1 x.1 = 0) :
    c j = 0 := by
  set Jset : Finset (Fin (k + r)) := code2OtherNodes k r s j \ G
  have hJsub : Jset ⊆ code2OtherNodes k r s j := Finset.sdiff_subset
  have hJcard : Jset.card = r - s := by
    rw [Finset.card_sdiff_of_subset hGsub, card_code2OtherNodes hdvd j, hGcard]; omega
  have hjD : j ∉ code2HelperFinsetLt k r s j G := notMem_code2HelperFinsetLt_self hu hGsub
  have hhelper_chunks : ∀ t ∈ code2HelperFinsetLt k r s j G, ∀ b ∈ code2ChunkIndices k r s j,
      chunk m (code2GridLen k r s) (c t) b = 0 := fun t ht b hb ↦ funext fun p ↦
    (chunk_apply m (code2GridLen k r s) (c t) b p).trans
      (hobs ⟨t, ht⟩ ⟨eBlock m (code2GridLen k r s) (b, p),
        (eBlock_mem_code2AccessedCoords b p).mpr (mem_code2ChunkIndices.mp hb)⟩)
  have hrow_eq : ∀ a ∈ code2ChunkIndices k r s j, ∀ i : Fin r,
      accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i j a +
        ∑ q ∈ Jset, accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i q a = 0 := by
    intro a ha i
    have htotal :
        (∑ p : Fin (k + r), accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i p a) = 0 :=
      code2_blockRow_sum_eq_zero hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ hc i a
    rw [sum_univ_eq_j_add_helpers2 hu hGsub] at htotal
    have hH0 : (∑ t ∈ code2HelperFinsetLt k r s j G,
        accessNodeRowTerm hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i t a) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ accessNodeRowTerm_eq_zero_of_helper hs hdvd hbound
        A Ψ₁ Ψ₂ Ψ₃ Ψ₄ (by rintro rfl; exact hjD ht) (hhelper_chunks t ht) i ha
    rwa [hH0, add_zero] at htotal
  have hind : ∀ (n : ℕ) (a : Fin (code2GridLen k r s)),
      a ∈ code2ChunkIndices k r s j → (code2AccessColSet k r s j Jset a).card = n →
      (∀ w : Fin s, chunk m (code2GridLen k r s) (c j) (gridReplace2 hdvd a j w) = 0) ∧
      (∀ q ∈ Jset, chunk m (code2GridLen k r s) (c q) a = 0) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hmds_n : ∀ a' ∈ code2ChunkIndices k r s j,
          (code2AccessColSet k r s j Jset a').card = n →
          (∀ w : Fin s, chunk m (code2GridLen k r s) (c j) (gridReplace2 hdvd a' j w) = 0) ∧
          (∀ q ∈ Jset, code2NonhelperAggregatedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a' q = 0) := by
        intro a' ha' hcard'
        refine code2_mds_step_at_row hs hsr hdvd hbound hA hΨ₃ hΨ₄ hu hJsub hJcard ha'
          (hrow_eq a' ha') fun p hpJ hp_lt hpdig w hnot ↦ ?_
        set a'' := gridReplace2 hdvd a' p w
        have ha''_mem : a'' ∈ code2ChunkIndices k r s j :=
          mem_code2ChunkIndices.mpr ((gridReplace2_sDigit_ne hdvd a' p
            (div_ne_of_mem_code2OtherNodes (hJsub hpJ) hp_lt).symm w).trans
            (mem_code2ChunkIndices.mp ha'))
        exact (ih _ (hcard' ▸ card_code2AccessColSet_lt_of_notMem hs hdvd hJsub hpJ hp_lt hpdig
          hnot) a'' ha''_mem rfl).2 p hpJ
      intro a ha hcard
      exact ⟨(hmds_n a ha hcard).1,
        eq_zero_of_code2Aggregated_eq_zero hs hdvd hΨ₁ hΨ₂ hΨpair hJsub ha (hmds_n a ha hcard).2
          fun a' ha' hcard_eq ↦ (hmds_n a' ha' (hcard_eq.trans hcard)).2⟩
  ext x; rw [Pi.zero_apply]
  set bp := (eBlock m (code2GridLen k r s)).symm x
  set a : Fin (code2GridLen k r s) := gridReplace2 hdvd bp.1 j ⟨j.1 % (s + 1), hu⟩
  have hb_eq : gridReplace2 hdvd a j ⟨sDigit s bp.1.1 (j.1 / (s + 1)), sDigit_lt hs⟩ = bp.1 := by
    apply Fin.ext
    change replaceDigit s (replaceDigit s bp.1.1 (j.1 / (s + 1)) (j.1 % (s + 1)))
      (j.1 / (s + 1)) (sDigit s bp.1.1 (j.1 / (s + 1))) = bp.1.1
    rw [replaceDigit_idem hu, replaceDigit_self]
  have hb0 : chunk m (code2GridLen k r s) (c j) bp.1 = 0 :=
    hb_eq ▸ (hind _ a (mem_code2ChunkIndices.mpr (gridReplace2_sDigit_self hdvd bp.1 j _))
      rfl).1 ⟨sDigit s bp.1.1 (j.1 / (s + 1)), sDigit_lt hs⟩
  have hbp := (chunk_apply m (code2GridLen k r s) (c j) bp.1 bp.2).symm.trans (congrFun hb0 bp.2)
  exact ((eBlock m (code2GridLen k r s)).apply_symm_apply x) ▸ hbp

/-- Linear direct-access repair of `j` (`j % (s + 1) < s`) from `code2HelperFinsetLt`. -/
theorem code2_hasLinearDirectAccessRepair_of_mod_lt {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m)
    (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m) (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) {G : Finset (Fin (k + r))}
    (hGsub : G ⊆ code2OtherNodes k r s j) (hGcard : G.card = k) :
    HasLinearDirectAccessRepair (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) j
      (↑(code2HelperFinsetLt k r s j G) : Set (Fin (k + r)))
      (fun _ ↦ code2AccessedCoords k r s m j) :=
  hasLinearDirectAccessRepair_of_eq_zero _ j _ (notMem_code2HelperFinsetLt_self hu hGsub) _
    fun _ hc hobs ↦ code2_eq_zero_of_accessedCoords_eq_zero hs hsr hdvd hbound hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair hu hGsub hGcard hc hobs

/-- Nonlinear direct-access repair wrapper for `j % (s + 1) < s` in Generic Construction 2. -/
theorem code2_hasDirectAccessRepair_of_mod_lt {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m)
    (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m) (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) {G : Finset (Fin (k + r))}
    (hGsub : G ⊆ code2OtherNodes k r s j) (hGcard : G.card = k) :
    HasDirectAccessRepair (↑(code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) :
        Set (Fin (k + r) → Fin (code2Subpacket k r s m) → F)) j
      (↑(code2HelperFinsetLt k r s j G) : Set (Fin (k + r)))
      (fun _ ↦ code2AccessedCoords k r s m j) :=
  (code2_hasLinearDirectAccessRepair_of_mod_lt hs hsr hdvd hbound hA
    hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair hu hGsub hGcard).hasDirectAccessRepair

/-- Optimal-access property for node `j` (`j % (s + 1) < s`) with `d = k + s - 1` helpers. -/
theorem code2_isOptimalAccessNode_of_mod_lt {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m)
    (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m) (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {j : Fin (k + r)} (hu : j.1 % (s + 1) < s) :
    IsOptimalAccessNode (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) j := by
  classical
  have hg : 0 < code2GroupCount k r s :=
    lt_of_le_of_lt (Nat.zero_le _) (div_lt_code2GroupCount hdvd j.2)
  have hmul_sub := mul_div_code2Subpacket hg m
  rw [isOptimalAccessNode_def, Fintype.card_fin, Fintype.card_fin,
    show k + s - 1 - k + 1 = s by omega]
  refine ⟨hk, by omega, by omega, ⟨(k + s - 1) * (code2Subpacket k r s m / s), ?_⟩, ?_⟩
  · rw [← mul_left_comm, hmul_sub]
  · obtain ⟨G, hGsub, hGcard⟩ := exists_subset_code2OtherNodes_card hsr hdvd j
    refine ⟨↑(code2HelperFinsetLt k r s j G), fun _ ↦ code2AccessedCoords k r s m j,
      notMem_code2HelperFinsetLt_self hu hGsub,
      ncard_coe_code2HelperFinsetLt hdvd hu hGsub hGcard,
      code2_hasLinearDirectAccessRepair_of_mod_lt hs hsr hdvd hbound hA
        hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair hu hGsub hGcard, ?_⟩
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ncard_coe_code2HelperFinsetLt hdvd hu hGsub hGcard,
      card_code2AccessedCoords_eq_div hs hdvd hu, ← mul_left_comm, hmul_sub]

end DirectAccessRepair

end Papers.arxiv_2511_09251
