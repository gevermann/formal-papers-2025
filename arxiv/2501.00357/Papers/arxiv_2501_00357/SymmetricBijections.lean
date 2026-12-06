module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings",
   arXiv:2501.00357 (v3), https://arxiv.org/abs/2501.00357. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00357.Patterns
import Mathlib.Tactic.FinCases

/-!
# Bijective Joint Equidistributions for Symmetric `(123, 321)` Shading Pairs (`S1`–`S18`)

Bijective joint-equidistribution proofs for symmetric `(123, 321)` mesh-pattern pairs `S1`–`S18`
from Subsections 2.1 and 2.2 of Shuzhen Lv and Philip B. Zhang (`arXiv:2501.00357v3`,
`mesh_pattern_123_321-v3.tex`, lines 471–743):
- Subsection 2.1 (lines 471–510): `complementPerm`, `reversePerm`,
  `isJointEquidistributed_pairS1`..`pairS8`.
- Subsection 2.2 and Figure 2 (lines 512–743): dihedral reductions, mutual exclusivity
  `meshCount_fst_eq_zero_or_snd_eq_zero_symPair_sub2`, `swapMapS9`, `swapMapS11`, `interiorPerm`,
  `swapMapS13`, `swapMapS17`, `isJointEquidistributed_pairS9`..`pairS18`, and
  `isJointEquidistributed_symPair_of_lt_18`.
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-! ### Subsection 2.1: Pairs `S1`–`S8` via Complement or Reverse -/

/-- Host-permutation complement involution `ω ↦ Fin.revPerm * ω` on `Equiv.Perm (Fin n)`. -/
def complementPerm (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm (fun ω : Equiv.Perm (Fin n) ↦ Fin.revPerm * ω) fun ω ↦ by ext x; simp

@[simp, grind =] theorem complementPerm_apply (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    complementPerm n ω = Fin.revPerm * ω := by rfl

theorem complementPerm_involutive (n : ℕ) : Function.Involutive (complementPerm n) :=
  fun ω ↦ by ext x; simp

/-- Host-permutation reverse involution `ω ↦ ω * Fin.revPerm` on `Equiv.Perm (Fin n)`. -/
def reversePerm (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm (fun ω : Equiv.Perm (Fin n) ↦ ω * Fin.revPerm) fun ω ↦ by ext x; simp

@[simp, grind =] theorem reversePerm_apply (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    reversePerm n ω = ω * Fin.revPerm := by rfl

theorem reversePerm_involutive (n : ℕ) : Function.Involutive (reversePerm n) :=
  fun ω ↦ by ext x; simp

/-- Horizontal grid symmetry: `(symPair i).1.reverse = (symPair i).2` for `S1`–`S8`. -/
theorem reverse_fst_symPair_of_lt_eight {i : Fin 22} (hi : i.val < 8) :
    (symPair i).1.reverse = (symPair i).2 := by
  fin_cases i
  all_goals try (dsimp only at hi; omega)
  all_goals exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)

theorem reverse_snd_symPair_of_lt_eight {i : Fin 22} (hi : i.val < 8) :
    (symPair i).2.reverse = (symPair i).1 := by
  rw [← reverse_fst_symPair_of_lt_eight hi, MeshPattern.reverse_reverse]

/-- Vertical grid symmetry: `(symPair i).1.complement = (symPair i).2` for `S1`–`S8`. -/
theorem complement_fst_symPair_of_lt_eight {i : Fin 22} (hi : i.val < 8) :
    (symPair i).1.complement = (symPair i).2 := by
  fin_cases i
  all_goals try (dsimp only at hi; omega)
  all_goals exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)

theorem complement_snd_symPair_of_lt_eight {i : Fin 22} (hi : i.val < 8) :
    (symPair i).2.complement = (symPair i).1 := by
  rw [← complement_fst_symPair_of_lt_eight hi, MeshPattern.complement_complement]

/-- Complement (`Fin.revPerm * ω`) swaps `meshCount` of `(symPair i).1` and `(symPair i).2`
for `S1`–`S8`. -/
theorem meshCount_complementPerm_symPair_of_lt_eight {i : Fin 22} (hi : i.val < 8)
    (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (complementPerm n ω).meshCount (symPair i).1 = ω.meshCount (symPair i).2 ∧
      (complementPerm n ω).meshCount (symPair i).2 = ω.meshCount (symPair i).1 := by
  simp only [complementPerm_apply]
  exact ⟨by conv_lhs => rw [← complement_snd_symPair_of_lt_eight hi]
            exact Equiv.Perm.meshCount_complement (symPair i).2 ω,
    by conv_lhs => rw [← complement_fst_symPair_of_lt_eight hi]
       exact Equiv.Perm.meshCount_complement (symPair i).1 ω⟩

/-- Reverse (`ω * Fin.revPerm`) swaps `meshCount` of `(symPair i).1` and `(symPair i).2`
for `S1`–`S8`. -/
theorem meshCount_reversePerm_symPair_of_lt_eight {i : Fin 22} (hi : i.val < 8)
    (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (reversePerm n ω).meshCount (symPair i).1 = ω.meshCount (symPair i).2 ∧
      (reversePerm n ω).meshCount (symPair i).2 = ω.meshCount (symPair i).1 := by
  simp only [reversePerm_apply]
  exact ⟨by conv_lhs => rw [← reverse_snd_symPair_of_lt_eight hi]
            exact Equiv.Perm.meshCount_reverse (symPair i).2 ω,
    by conv_lhs => rw [← reverse_fst_symPair_of_lt_eight hi]
       exact Equiv.Perm.meshCount_reverse (symPair i).1 ω⟩

/-- Joint equidistribution of `(symPair i).1` and `(symPair i).2` for `S1`–`S8` (`i.val < 8`). -/
theorem isJointEquidistributed_symPair_of_lt_eight {i : Fin 22} (hi : i.val < 8) :
    MeshPattern.IsJointEquidistributed (symPair i).1 (symPair i).2 := by
  rw [← complement_fst_symPair_of_lt_eight hi]
  exact MeshPattern.isJointEquidistributed_complement (symPair i).1

theorem isJointEquidistributed_pairS1 : MeshPattern.IsJointEquidistributed pairS1.1 pairS1.2 :=
  isJointEquidistributed_symPair_of_lt_eight (i := 0) (by decide)
theorem isJointEquidistributed_pairS2 : MeshPattern.IsJointEquidistributed pairS2.1 pairS2.2 :=
  isJointEquidistributed_symPair_of_lt_eight (i := 1) (by decide)
theorem isJointEquidistributed_pairS3 : MeshPattern.IsJointEquidistributed pairS3.1 pairS3.2 :=
  isJointEquidistributed_symPair_of_lt_eight (i := 2) (by decide)
theorem isJointEquidistributed_pairS4 : MeshPattern.IsJointEquidistributed pairS4.1 pairS4.2 :=
  isJointEquidistributed_symPair_of_lt_eight (i := 3) (by decide)
theorem isJointEquidistributed_pairS5 : MeshPattern.IsJointEquidistributed pairS5.1 pairS5.2 :=
  isJointEquidistributed_symPair_of_lt_eight (i := 4) (by decide)
theorem isJointEquidistributed_pairS6 : MeshPattern.IsJointEquidistributed pairS6.1 pairS6.2 :=
  isJointEquidistributed_symPair_of_lt_eight (i := 5) (by decide)
theorem isJointEquidistributed_pairS7 : MeshPattern.IsJointEquidistributed pairS7.1 pairS7.2 :=
  isJointEquidistributed_symPair_of_lt_eight (i := 6) (by decide)
theorem isJointEquidistributed_pairS8 : MeshPattern.IsJointEquidistributed pairS8.1 pairS8.2 :=
  isJointEquidistributed_symPair_of_lt_eight (i := 7) (by decide)

/-! ### Private Length-`3` Mesh, Strip, and Endpoint-Swap Helpers -/

private def embFst {n : ℕ} {boxes : List (ℕ × ℕ)} {hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3}
    {ω : Equiv.Perm (Fin n)} (f : ω.MeshEmbedding (pairOfBoxes boxes hb).1) : Fin 3 ↪o Fin n :=
  f.toOrderEmbedding

private def embSnd {n : ℕ} {boxes : List (ℕ × ℕ)} {hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3}
    {ω : Equiv.Perm (Fin n)} (g : ω.MeshEmbedding (pairOfBoxes boxes hb).2) : Fin 3 ↪o Fin n :=
  g.toOrderEmbedding

private def tripleOrderEmb {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i : Fin 3 ↦ match i.val with | 0 => a | 1 => b | _ => c)
    fun i j hij ↦ by
      have hac := lt_trans hab hbc
      fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> dsimp only at hij ⊢ <;>
        first | exact hab | exact hbc | exact hac | omega

@[simp] private lemma tripleOrderEmb_zero {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    tripleOrderEmb hab hbc 0 = a := rfl
@[simp] private lemma tripleOrderEmb_one {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    tripleOrderEmb hab hbc 1 = b := rfl
@[simp] private lemma tripleOrderEmb_two {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    tripleOrderEmb hab hbc 2 = c := rfl

private lemma mem_map_tripleOrderEmb_iff {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (q : Fin n) :
    q ∈ Finset.univ.map (tripleOrderEmb hab hbc).toEmbedding ↔ q = a ∨ q = b ∨ q = c := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;>
      [exact Or.inl hi.symm; exact Or.inr (Or.inl hi.symm); exact Or.inr (Or.inr hi.symm)]
  · rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

private lemma isOrderIsomorphic_perm123_iff {n : ℕ} (e : Fin 3 ↪o Fin n)
    (ω : Equiv.Perm (Fin n)) :
    IsOrderIsomorphic (fun i ↦ ω (e i)) PatternPerm.perm123.perm ↔
      ω (e 0) < ω (e 1) ∧ ω (e 1) < ω (e 2) := by
  refine ⟨fun h ↦ ⟨(h 0 1).mpr (by decide), (h 1 2).mpr (by decide)⟩, fun ⟨h01, h12⟩ ↦ ?_⟩
  have hs : StrictMono (fun i : Fin 3 ↦ ω (e i)) := fun i j hij ↦ by
    have h02 := lt_trans h01 h12
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> dsimp only at hij ⊢ <;>
      first | exact h01 | exact h12 | exact h02 | omega
  intro i j; rw [hs.lt_iff_lt]; fin_cases i <;> fin_cases j <;> decide

private lemma isOrderIsomorphic_perm321_iff {n : ℕ} (e : Fin 3 ↪o Fin n)
    (ω : Equiv.Perm (Fin n)) :
    IsOrderIsomorphic (fun i ↦ ω (e i)) PatternPerm.perm321.perm ↔
      ω (e 2) < ω (e 1) ∧ ω (e 1) < ω (e 0) := by
  refine ⟨fun h ↦ ⟨(h 2 1).mpr (by decide), (h 1 0).mpr (by decide)⟩, fun ⟨h21, h10⟩ ↦ ?_⟩
  have hs : StrictMono (fun i : Fin 3 ↦ ω (e i.rev)) := fun i j hij ↦ by
    have h20 := lt_trans h21 h10
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> dsimp only at hij ⊢ <;>
      first | exact h21 | exact h10 | exact h20 | omega
  intro i j; have hr := hs.lt_iff_lt (a := i.rev) (b := j.rev); simp only [Fin.rev_rev] at hr
  rw [hr]; fin_cases i <;> fin_cases j <;> decide

private lemma val_meshBoxX_three {n : ℕ} (e : Fin 3 ↪o Fin n) (q : Fin n) :
    (Equiv.Perm.meshBoxX e q).val =
      (if (e 0).val < q.val then 1 else 0) + (if (e 1).val < q.val then 1 else 0) +
        (if (e 2).val < q.val then 1 else 0) := by
  rw [Equiv.Perm.val_meshBoxX, Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.lt_def]

private lemma val_meshBoxY_three {n : ℕ} (e : Fin 3 ↪o Fin n) (ω : Equiv.Perm (Fin n))
    (q : Fin n) :
    (Equiv.Perm.meshBoxY e ω q).val =
      (if (ω (e 0)).val < (ω q).val then 1 else 0) +
        (if (ω (e 1)).val < (ω q).val then 1 else 0) +
        (if (ω (e 2)).val < (ω q).val then 1 else 0) := by
  rw [Equiv.Perm.val_meshBoxY, Finset.card_filter, Fin.sum_univ_three]; simp only [Fin.lt_def]

private lemma notMem_img_three {n : ℕ} (e : Fin 3 ↪o Fin n) (q : Fin n)
    (h0 : e 0 ≠ q) (h1 : e 1 ≠ q) (h2 : e 2 ≠ q) : q ∉ Finset.univ.map e.toEmbedding := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  rintro ⟨i, rfl⟩; fin_cases i <;> [exact h0 rfl; exact h1 rfl; exact h2 rfl]

private lemma box_notMem_fst {n : ℕ} {boxes : List (ℕ × ℕ)} (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3)
    {ω : Equiv.Perm (Fin n)} (f : ω.MeshEmbedding (pairOfBoxes boxes hb).1) (q : Fin n)
    (hq : q ∉ Finset.univ.map (embFst f).toEmbedding) :
    ((Equiv.Perm.meshBoxX (embFst f) q).val, (Equiv.Perm.meshBoxY (embFst f) ω q).val) ∉ boxes :=
  fun hmem ↦ f.avoids_shaded q hq
    ((MeshPattern.mem_shaded_ofBoxes PatternPerm.perm123 boxes hb _).mpr hmem)

private lemma box_notMem_snd {n : ℕ} {boxes : List (ℕ × ℕ)} (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3)
    {ω : Equiv.Perm (Fin n)} (g : ω.MeshEmbedding (pairOfBoxes boxes hb).2) (q : Fin n)
    (hq : q ∉ Finset.univ.map (embSnd g).toEmbedding) :
    ((Equiv.Perm.meshBoxX (embSnd g) q).val, (Equiv.Perm.meshBoxY (embSnd g) ω q).val) ∉ boxes :=
  fun hmem ↦ g.avoids_shaded q hq
    ((MeshPattern.mem_shaded_ofBoxes PatternPerm.perm321 boxes hb _).mpr hmem)

private def mkEmb123 {n : ℕ} {boxes : List (ℕ × ℕ)} (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3)
    {ω : Equiv.Perm (Fin n)} (e : Fin 3 ↪o Fin n) (hiso : ω (e 0) < ω (e 1) ∧ ω (e 1) < ω (e 2))
    (hav : ∀ q : Fin n, q ∉ Finset.univ.map e.toEmbedding →
      ((Equiv.Perm.meshBoxX e q).val, (Equiv.Perm.meshBoxY e ω q).val) ∉ boxes) :
    ω.MeshEmbedding (pairOfBoxes boxes hb).1 where
  toOrderEmbedding := e
  orderIso_values := (isOrderIsomorphic_perm123_iff e ω).mpr hiso
  avoids_shaded q hq hmem :=
    hav q hq ((MeshPattern.mem_shaded_ofBoxes PatternPerm.perm123 boxes hb _).mp hmem)

private def mkEmb321 {n : ℕ} {boxes : List (ℕ × ℕ)} (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3)
    {ω : Equiv.Perm (Fin n)} (e : Fin 3 ↪o Fin n) (hiso : ω (e 2) < ω (e 1) ∧ ω (e 1) < ω (e 0))
    (hav : ∀ q : Fin n, q ∉ Finset.univ.map e.toEmbedding →
      ((Equiv.Perm.meshBoxX e q).val, (Equiv.Perm.meshBoxY e ω q).val) ∉ boxes) :
    ω.MeshEmbedding (pairOfBoxes boxes hb).2 where
  toOrderEmbedding := e
  orderIso_values := (isOrderIsomorphic_perm321_iff e ω).mpr hiso
  avoids_shaded q hq hmem :=
    hav q hq ((MeshPattern.mem_shaded_ofBoxes PatternPerm.perm321 boxes hb _).mp hmem)

private lemma pos_steps_of_avoids {n : ℕ} (hn : 3 ≤ n) {boxes : List (ℕ × ℕ)}
    {ω : Equiv.Perm (Fin n)} (e : Fin 3 ↪o Fin n)
    (hav : ∀ q : Fin n, q ∉ Finset.univ.map e.toEmbedding →
      ((Equiv.Perm.meshBoxX e q).val, (Equiv.Perm.meshBoxY e ω q).val) ∉ boxes) :
    ((∀ y ≤ 3, (0, y) ∈ boxes) → (e 0).val = 0) ∧
    ((∀ y ≤ 3, (1, y) ∈ boxes) → (e 1).val = (e 0).val + 1) ∧
    ((∀ y ≤ 3, (2, y) ∈ boxes) → (e 2).val = (e 1).val + 1) ∧
    ((∀ y ≤ 3, (3, y) ∈ boxes) → (e 2).val = n - 1) := by
  have h01 := Fin.lt_def.mp (e.strictMono (by decide : (0 : Fin 3) < 1))
  have h12 := Fin.lt_def.mp (e.strictMono (by decide : (1 : Fin 3) < 2))
  have h2n := (e 2).isLt
  have step : ∀ (c : ℕ) (hc : ∀ y ≤ 3, (c, y) ∈ boxes) (q : Fin n),
      (e 0).val ≠ q.val → (e 1).val ≠ q.val → (e 2).val ≠ q.val →
      (Equiv.Perm.meshBoxX e q).val = c → False := fun c hc q h0 h1 h2 hx ↦
    hav q (notMem_img_three e q (Fin.ne_of_val_ne h0) (Fin.ne_of_val_ne h1) (Fin.ne_of_val_ne h2))
      (by rw [hx]; exact hc _ (Nat.le_of_lt_succ (Equiv.Perm.meshBoxY e ω q).isLt))
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · by_contra h; exact step 0 hc ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by rw [val_meshBoxX_three]; dsimp only; split_ifs <;> omega)
  · by_contra h; exact step 1 hc ⟨(e 0).val + 1, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      (by rw [val_meshBoxX_three]; dsimp only; split_ifs <;> omega)
  · by_contra h; exact step 2 hc ⟨(e 1).val + 1, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      (by rw [val_meshBoxX_three]; dsimp only; split_ifs <;> omega)
  · by_contra h; exact step 3 hc ⟨n - 1, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
      (by rw [val_meshBoxX_three]; dsimp only; split_ifs <;> omega)

private lemma val_steps_of_avoids {n : ℕ} (hn : 3 ≤ n) {boxes : List (ℕ × ℕ)}
    {ω : Equiv.Perm (Fin n)} (e : Fin 3 ↪o Fin n) (i₀ i₁ i₂ : Fin 3)
    (hperm : ∀ t : Fin 3, t = i₀ ∨ t = i₁ ∨ t = i₂)
    (hv01 : (ω (e i₀)).val < (ω (e i₁)).val) (hv12 : (ω (e i₁)).val < (ω (e i₂)).val)
    (hav : ∀ q : Fin n, q ∉ Finset.univ.map e.toEmbedding →
      ((Equiv.Perm.meshBoxX e q).val, (Equiv.Perm.meshBoxY e ω q).val) ∉ boxes) :
    ((∀ x ≤ 3, (x, 0) ∈ boxes) → (ω (e i₀)).val = 0) ∧
    ((∀ x ≤ 3, (x, 1) ∈ boxes) → (ω (e i₁)).val = (ω (e i₀)).val + 1) ∧
    ((∀ x ≤ 3, (x, 2) ∈ boxes) → (ω (e i₂)).val = (ω (e i₁)).val + 1) ∧
    ((∀ x ≤ 3, (x, 3) ∈ boxes) → (ω (e i₂)).val = n - 1) := by
  have hv2n := (ω (e i₂)).isLt
  have hsum : ∀ q : Fin n, (Equiv.Perm.meshBoxY e ω q).val =
      (if (ω (e i₀)).val < (ω q).val then 1 else 0) +
        (if (ω (e i₁)).val < (ω q).val then 1 else 0) +
        (if (ω (e i₂)).val < (ω q).val then 1 else 0) := fun q ↦ by
    rw [val_meshBoxY_three]
    rcases hperm 0 with h0 | h0 | h0 <;> rcases hperm 1 with h1 | h1 | h1 <;>
      rcases hperm 2 with h2 | h2 | h2 <;> subst_vars <;> omega
  have step : ∀ (r : ℕ) (hr : ∀ x ≤ 3, (x, r) ∈ boxes) (v : Fin n),
      (ω (e i₀)).val ≠ v.val → (ω (e i₁)).val ≠ v.val → (ω (e i₂)).val ≠ v.val →
      (if (ω (e i₀)).val < v.val then 1 else 0) + (if (ω (e i₁)).val < v.val then 1 else 0) +
        (if (ω (e i₂)).val < v.val then 1 else 0) = r → False := fun r hr v h0 h1 h2 hy ↦ by
    let q := ω.symm v; have hq : ω q = v := ω.apply_symm_apply v
    have hne : ∀ t : Fin 3, e t ≠ q := fun t ht ↦ by
      have hv : (ω (e t)).val = v.val := by rw [ht, hq]
      rcases hperm t with rfl | rfl | rfl <;> [exact h0 hv; exact h1 hv; exact h2 hv]
    exact hav q (notMem_img_three e q (hne 0) (hne 1) (hne 2))
      (by rw [hsum q, hq, hy]; exact hr _ (Nat.le_of_lt_succ (Equiv.Perm.meshBoxX e q).isLt))
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩
  · by_contra h; exact step 0 hr ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; split_ifs <;> omega)
  · by_contra h; exact step 1 hr ⟨(ω (e i₀)).val + 1, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; split_ifs <;> omega)
  · by_contra h; exact step 2 hr ⟨(ω (e i₁)).val + 1, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; split_ifs <;> omega)
  · by_contra h; exact step 3 hr ⟨n - 1, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; split_ifs <;> omega)

private lemma perm012 (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> decide
private lemma perm210 (t : Fin 3) : t = 2 ∨ t = 1 ∨ t = 0 := by fin_cases t <;> decide

private lemma apply_mul_swap_endpoints {n : ℕ} (e : Fin 3 ↪o Fin n) (ω : Equiv.Perm (Fin n))
    (i : Fin 3) : (ω * Equiv.swap (e 0) (e 2)) (e i) = ω (e i.rev) := by
  have h01 : e 0 ≠ e 1 := ne_of_lt (e.strictMono (by decide))
  have h12 : e 1 ≠ e 2 := ne_of_lt (e.strictMono (by decide))
  fin_cases i
  · change ω (Equiv.swap (e 0) (e 2) (e 0)) = ω (e 2); rw [Equiv.swap_apply_left]
  · change ω (Equiv.swap (e 0) (e 2) (e 1)) = ω (e 1)
    rw [Equiv.swap_apply_of_ne_of_ne h01.symm h12]
  · change ω (Equiv.swap (e 0) (e 2) (e 2)) = ω (e 0); rw [Equiv.swap_apply_right]

private lemma val_meshBoxY_mul_swap {n : ℕ} (e : Fin 3 ↪o Fin n) (ω : Equiv.Perm (Fin n))
    {q : Fin n} (hq : q ∉ Finset.univ.map e.toEmbedding) :
    (Equiv.Perm.meshBoxY e (ω * Equiv.swap (e 0) (e 2)) q).val =
      (Equiv.Perm.meshBoxY e ω q).val := by
  have hqa : q ≠ e 0 := fun h ↦ hq (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
  have hqc : q ≠ e 2 := fun h ↦ hq (Finset.mem_map.mpr ⟨2, Finset.mem_univ _, h.symm⟩)
  have hωq : (ω * Equiv.swap (e 0) (e 2)) q = ω q :=
    congrArg ω (Equiv.swap_apply_of_ne_of_ne hqa hqc)
  rw [val_meshBoxY_three, val_meshBoxY_three, hωq, apply_mul_swap_endpoints e ω 0,
    apply_mul_swap_endpoints e ω 1, apply_mul_swap_endpoints e ω 2]
  change (if (ω (e 2)).val < (ω q).val then 1 else 0) +
      (if (ω (e 1)).val < (ω q).val then 1 else 0) +
      (if (ω (e 0)).val < (ω q).val then 1 else 0) = _
  omega

private def swapEndpointsToSnd {n : ℕ} {boxes : List (ℕ × ℕ)}
    (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) {ω : Equiv.Perm (Fin n)} {u v : Fin n}
    (f : ω.MeshEmbedding (pairOfBoxes boxes hb).1) (hu : embFst f 0 = u) (hv : embFst f 2 = v) :
    (ω * Equiv.swap u v).MeshEmbedding (pairOfBoxes boxes hb).2 :=
  mkEmb321 hb (embFst f)
    (by
      have h012 := (isOrderIsomorphic_perm123_iff (embFst f) ω).mp f.orderIso_values
      rw [← hu, ← hv, apply_mul_swap_endpoints _ ω 2, apply_mul_swap_endpoints _ ω 1,
        apply_mul_swap_endpoints _ ω 0]; exact h012)
    (fun q hq ↦ by
      rw [← hu, ← hv, val_meshBoxY_mul_swap (embFst f) ω hq]; exact box_notMem_fst hb f q hq)

private def swapEndpointsToFst {n : ℕ} {boxes : List (ℕ × ℕ)}
    (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) {ω : Equiv.Perm (Fin n)} {u v : Fin n}
    (g : ω.MeshEmbedding (pairOfBoxes boxes hb).2) (hu : embSnd g 0 = u) (hv : embSnd g 2 = v) :
    (ω * Equiv.swap u v).MeshEmbedding (pairOfBoxes boxes hb).1 :=
  mkEmb123 hb (embSnd g)
    (by
      have h210 := (isOrderIsomorphic_perm321_iff (embSnd g) ω).mp g.orderIso_values
      rw [← hu, ← hv, apply_mul_swap_endpoints _ ω 0, apply_mul_swap_endpoints _ ω 1,
        apply_mul_swap_endpoints _ ω 2]; exact h210)
    (fun q hq ↦ by
      rw [← hu, ← hv, val_meshBoxY_mul_swap (embSnd g) ω hq]; exact box_notMem_snd hb g q hq)

private lemma meshCount_mul_swap_eq_of_fixed_endpoints {n : ℕ} {boxes : List (ℕ × ℕ)}
    (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) (ω : Equiv.Perm (Fin n)) (u v : Fin n)
    (h1 : ∀ f : ω.MeshEmbedding (pairOfBoxes boxes hb).1, embFst f 0 = u ∧ embFst f 2 = v)
    (h2 : ∀ g : (ω * Equiv.swap u v).MeshEmbedding (pairOfBoxes boxes hb).2,
      embSnd g 0 = u ∧ embSnd g 2 = v) :
    (ω * Equiv.swap u v).meshCount (pairOfBoxes boxes hb).2 =
      ω.meshCount (pairOfBoxes boxes hb).1 := by
  have hinv : (ω * Equiv.swap u v) * Equiv.swap u v = ω := by ext x; simp
  have hle1 : ω.meshCount (pairOfBoxes boxes hb).1 ≤
      (ω * Equiv.swap u v).meshCount (pairOfBoxes boxes hb).2 := by
    rw [Equiv.Perm.meshCount_eq_card, Equiv.Perm.meshCount_eq_card]
    exact Fintype.card_le_of_injective (fun f ↦ swapEndpointsToSnd hb f (h1 f).1 (h1 f).2)
      fun _ _ heq ↦ Equiv.Perm.MeshEmbedding.ext fun i ↦
        congrArg (fun g : (ω * Equiv.swap u v).MeshEmbedding (pairOfBoxes boxes hb).2 ↦ g i) heq
  have hle2 : (ω * Equiv.swap u v).meshCount (pairOfBoxes boxes hb).2 ≤
      ((ω * Equiv.swap u v) * Equiv.swap u v).meshCount (pairOfBoxes boxes hb).1 := by
    rw [Equiv.Perm.meshCount_eq_card, Equiv.Perm.meshCount_eq_card]
    exact Fintype.card_le_of_injective (fun g ↦ swapEndpointsToFst hb g (h2 g).1 (h2 g).2)
      fun _ _ heq ↦ Equiv.Perm.MeshEmbedding.ext fun i ↦
        congrArg (fun f : ((ω * Equiv.swap u v) * Equiv.swap u v).MeshEmbedding
          (pairOfBoxes boxes hb).1 ↦ f i) heq
  rw [hinv] at hle2; exact le_antisymm hle2 hle1

private def swapIf (P : ∀ {n : ℕ}, 3 ≤ n → Equiv.Perm (Fin n) → Prop)
    [∀ {n} (hn : 3 ≤ n) (ω), Decidable (P hn ω)]
    (v : ∀ {n : ℕ}, 3 ≤ n → Fin n) (n : ℕ) (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if hn : 3 ≤ n then if P hn ω then ω * Equiv.swap ⟨0, by omega⟩ (v hn) else ω else ω

private lemma swapIf_involutive (P : ∀ {n : ℕ}, 3 ≤ n → Equiv.Perm (Fin n) → Prop)
    [∀ {n} (hn : 3 ≤ n) (ω), Decidable (P hn ω)] (v : ∀ {n : ℕ}, 3 ≤ n → Fin n)
    (hP : ∀ {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)),
      P hn ω → P hn (ω * Equiv.swap ⟨0, by omega⟩ (v hn)))
    (n : ℕ) : Function.Involutive (swapIf P v n) := fun ω ↦ by
  dsimp only [swapIf]
  by_cases hn : 3 ≤ n
  · simp only [hn, ↓reduceDIte]
    by_cases h : P hn ω <;> [simp only [h, ↓reduceIte, hP hn ω h]; simp only [h, ↓reduceIte]]
    ext x; simp
  · simp only [hn, ↓reduceDIte]

/-! ### Subsection 2.2: Dihedral Reductions and Mutual Exclusivity (`S9`–`S18`) -/

theorem revComplement_pairS9 :
    pairS9.1.revComplement = pairS10.1 ∧ pairS9.2.revComplement = pairS10.2 :=
  ⟨MeshPattern.eq_of_pattern_eq (by decide) (by decide),
    MeshPattern.eq_of_pattern_eq (by decide) (by decide)⟩

theorem sameJointDist_pairS9_pairS10 :
    MeshPattern.SameJointDist pairS9.1 pairS9.2 pairS10.1 pairS10.2 := by
  rw [← revComplement_pairS9.1, ← revComplement_pairS9.2]
  exact MeshPattern.sameJointDist_revComplement pairS9.1 pairS9.2

theorem revComplement_pairS11 :
    pairS11.1.revComplement = pairS12.1 ∧ pairS11.2.revComplement = pairS12.2 :=
  ⟨MeshPattern.eq_of_pattern_eq (by decide) (by decide),
    MeshPattern.eq_of_pattern_eq (by decide) (by decide)⟩

theorem sameJointDist_pairS11_pairS12 :
    MeshPattern.SameJointDist pairS11.1 pairS11.2 pairS12.1 pairS12.2 := by
  rw [← revComplement_pairS11.1, ← revComplement_pairS11.2]
  exact MeshPattern.sameJointDist_revComplement pairS11.1 pairS11.2

theorem complement_and_reverse_pairS13 :
    (pairS13.1.complement = pairS14.2 ∧ pairS13.2.complement = pairS14.1) ∧
      (pairS13.1.reverse = pairS14.2 ∧ pairS13.2.reverse = pairS14.1) :=
  ⟨⟨MeshPattern.eq_of_pattern_eq (by decide) (by decide),
    MeshPattern.eq_of_pattern_eq (by decide) (by decide)⟩,
    ⟨MeshPattern.eq_of_pattern_eq (by decide) (by decide),
      MeshPattern.eq_of_pattern_eq (by decide) (by decide)⟩⟩

theorem sameJointDist_pairS13_pairS14_swap :
    MeshPattern.SameJointDist pairS13.1 pairS13.2 pairS14.2 pairS14.1 := by
  rw [← complement_and_reverse_pairS13.1.1, ← complement_and_reverse_pairS13.1.2]
  exact MeshPattern.sameJointDist_complement pairS13.1 pairS13.2

theorem revComplement_pairS15 :
    pairS15.1.revComplement = pairS16.1 ∧ pairS15.2.revComplement = pairS16.2 :=
  ⟨MeshPattern.eq_of_pattern_eq (by decide) (by decide),
    MeshPattern.eq_of_pattern_eq (by decide) (by decide)⟩

theorem sameJointDist_pairS15_pairS16 :
    MeshPattern.SameJointDist pairS15.1 pairS15.2 pairS16.1 pairS16.2 := by
  rw [← revComplement_pairS15.1, ← revComplement_pairS15.2]
  exact MeshPattern.sameJointDist_revComplement pairS15.1 pairS15.2

theorem revComplement_pairS17 :
    pairS17.1.revComplement = pairS18.1 ∧ pairS17.2.revComplement = pairS18.2 :=
  ⟨MeshPattern.eq_of_pattern_eq (by decide) (by decide),
    MeshPattern.eq_of_pattern_eq (by decide) (by decide)⟩

theorem sameJointDist_pairS17_pairS18 :
    MeshPattern.SameJointDist pairS17.1 pairS17.2 pairS18.1 pairS18.2 := by
  rw [← revComplement_pairS17.1, ← revComplement_pairS17.2]
  exact MeshPattern.sameJointDist_revComplement pairS17.1 pairS17.2

private lemma disj_of_col_zero_and_row_zero {boxes : List (ℕ × ℕ)}
    (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) (hc0 : ∀ y ≤ 3, (0, y) ∈ boxes)
    (hr0 : ∀ x ≤ 3, (x, 0) ∈ boxes) (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount (pairOfBoxes boxes hb).1 = 0 ∨ ω.meshCount (pairOfBoxes boxes hb).2 = 0 := by
  by_contra hboth; push Not at hboth
  rcases Equiv.Perm.meshCount_pos_iff.mp (Nat.pos_of_ne_zero hboth.1) with ⟨f⟩
  rcases Equiv.Perm.meshCount_pos_iff.mp (Nat.pos_of_ne_zero hboth.2) with ⟨g⟩
  have hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh ⟨f⟩
  have hf012 := (isOrderIsomorphic_perm123_iff (embFst f) ω).mp f.orderIso_values
  have hg210 := (isOrderIsomorphic_perm321_iff (embSnd g) ω).mp g.orderIso_values
  have hf0 : (embFst f 0).val = 0 :=
    (pos_steps_of_avoids hn (embFst f) (box_notMem_fst hb f)).1 hc0
  have hωf0 : (ω (embFst f 0)).val = 0 :=
    (val_steps_of_avoids hn (embFst f) 0 1 2 perm012
      (Fin.lt_def.mp hf012.1) (Fin.lt_def.mp hf012.2) (box_notMem_fst hb f)).1 hr0
  have hg0 : embSnd g 0 = embFst f 0 := Fin.ext
    (((pos_steps_of_avoids hn (embSnd g) (box_notMem_snd hb g)).1 hc0).trans hf0.symm)
  have hlt := Fin.lt_def.mp hg210.2
  rw [hg0, hωf0] at hlt; exact Nat.not_lt_zero _ hlt

private lemma disj_of_revComplement {p q : MeshPattern}
    (h : ∀ (n : ℕ) (ω : Equiv.Perm (Fin n)), ω.meshCount p = 0 ∨ ω.meshCount q = 0)
    (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount p.revComplement = 0 ∨ ω.meshCount q.revComplement = 0 := by
  have hω : ω = Fin.revPerm * (Fin.revPerm * ω * Fin.revPerm) * Fin.revPerm := by ext x; simp
  rw [hω, Equiv.Perm.meshCount_revComplement, Equiv.Perm.meshCount_revComplement]; exact h n _

/-- Mutual exclusivity for symmetric pairs `S9`–`S18` (`8 ≤ i < 18`): no host permutation `ω ∈ S_n`
simultaneously contains occurrences of both `(symPair i).1` and `(symPair i).2`. -/
theorem meshCount_fst_eq_zero_or_snd_eq_zero_symPair_sub2 {i : Fin 22}
    (h8 : 8 ≤ i.val) (h18 : i.val < 18) (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount (symPair i).1 = 0 ∨ ω.meshCount (symPair i).2 = 0 := by
  have hS9 : ∀ m (σ : Equiv.Perm (Fin m)),
      σ.meshCount pairS9.1 = 0 ∨ σ.meshCount pairS9.2 = 0 :=
    disj_of_col_zero_and_row_zero (symBoxes_bounds 8) (by decide) (by decide)
  have hS11 : ∀ m (σ : Equiv.Perm (Fin m)),
      σ.meshCount pairS11.1 = 0 ∨ σ.meshCount pairS11.2 = 0 :=
    disj_of_col_zero_and_row_zero (symBoxes_bounds 10) (by decide) (by decide)
  have hS13 : ∀ m (σ : Equiv.Perm (Fin m)),
      σ.meshCount pairS13.1 = 0 ∨ σ.meshCount pairS13.2 = 0 :=
    disj_of_col_zero_and_row_zero (symBoxes_bounds 12) (by decide) (by decide)
  have hS15 : ∀ m (σ : Equiv.Perm (Fin m)),
      σ.meshCount pairS15.1 = 0 ∨ σ.meshCount pairS15.2 = 0 :=
    disj_of_col_zero_and_row_zero (symBoxes_bounds 14) (by decide) (by decide)
  have hS17 : ∀ m (σ : Equiv.Perm (Fin m)),
      σ.meshCount pairS17.1 = 0 ∨ σ.meshCount pairS17.2 = 0 :=
    disj_of_col_zero_and_row_zero (symBoxes_bounds 16) (by decide) (by decide)
  fin_cases i
  all_goals try (dsimp only at h8 h18; omega)
  · exact hS9 n ω
  · change ω.meshCount pairS10.1 = 0 ∨ ω.meshCount pairS10.2 = 0
    rw [← revComplement_pairS9.1, ← revComplement_pairS9.2]; exact disj_of_revComplement hS9 n ω
  · exact hS11 n ω
  · change ω.meshCount pairS12.1 = 0 ∨ ω.meshCount pairS12.2 = 0
    rw [← revComplement_pairS11.1, ← revComplement_pairS11.2]
    exact disj_of_revComplement hS11 n ω
  · exact hS13 n ω
  · change ω.meshCount pairS14.1 = 0 ∨ ω.meshCount pairS14.2 = 0
    have hω : ω = Fin.revPerm * (Fin.revPerm * ω) := by ext x; simp
    rw [← complement_and_reverse_pairS13.1.2, ← complement_and_reverse_pairS13.1.1, hω,
      Equiv.Perm.meshCount_complement, Equiv.Perm.meshCount_complement]
    exact (hS13 n (Fin.revPerm * ω)).symm
  · exact hS15 n ω
  · change ω.meshCount pairS16.1 = 0 ∨ ω.meshCount pairS16.2 = 0
    rw [← revComplement_pairS15.1, ← revComplement_pairS15.2]
    exact disj_of_revComplement hS15 n ω
  · exact hS17 n ω
  · change ω.meshCount pairS18.1 = 0 ∨ ω.meshCount pairS18.2 = 0
    rw [← revComplement_pairS17.1, ← revComplement_pairS17.2]
    exact disj_of_revComplement hS17 n ω

/-! ### Subsection 2.2: Pairs `S9`, `S10`, `S11`, and `S12` -/

private lemma triple_swap_vals {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) (c : Fin n)
    (hc1 : 1 < c.val) :
    let u : Fin n := ⟨0, by omega⟩
    (ω * Equiv.swap u c) u = ω c ∧ (ω * Equiv.swap u c) ⟨1, by omega⟩ = ω ⟨1, by omega⟩ ∧
      (ω * Equiv.swap u c) c = ω u := by
  intro u
  exact ⟨congrArg ω (Equiv.swap_apply_left u c),
    congrArg ω (Equiv.swap_apply_of_ne_of_ne (by simp [u, Fin.ext_iff])
      (Fin.ne_of_val_ne (by dsimp only; omega))),
    congrArg ω (Equiv.swap_apply_right u c)⟩

private lemma unique_triple_counts {boxes : List (ℕ × ℕ)} (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3)
    {n : ℕ} (hn : 3 ≤ n) (c : Fin n) (hc1 : 1 < c.val)
    (hc0 : ∀ y ≤ 3, (0, y) ∈ boxes) (hc1_col : ∀ y ≤ 3, (1, y) ∈ boxes)
    (hr0 : ∀ x ≤ 3, (x, 0) ∈ boxes) (hr1 : ∀ x ≤ 3, (x, 1) ∈ boxes)
    (hpos2 : ∀ (σ : Equiv.Perm (Fin n)) (e : Fin 3 ↪o Fin n),
      (∀ q ∉ Finset.univ.map e.toEmbedding,
        ((Equiv.Perm.meshBoxX e q).val, (Equiv.Perm.meshBoxY e σ q).val) ∉ boxes) →
      (e 1).val = 1 → (e 2).val = c.val)
    (hval2 : ∀ (σ : Equiv.Perm (Fin n)) (f : σ.MeshEmbedding (pairOfBoxes boxes hb).1),
      (σ (embFst f 1)).val = 1 → (σ (embFst f 2)).val = c.val)
    (hav_mk : ∀ (σ : Equiv.Perm (Fin n)),
      (σ ⟨0, by omega⟩).val = 0 → (σ ⟨1, by omega⟩).val = 1 → (σ c).val = c.val →
      ∀ q : Fin n, q ∉ Finset.univ.map (tripleOrderEmb (a := (⟨0, by omega⟩ : Fin n))
          (b := ⟨1, by omega⟩) (c := c) (Fin.lt_def.mpr (by change 0 < 1; omega))
          (Fin.lt_def.mpr hc1)).toEmbedding →
        ((Equiv.Perm.meshBoxX (tripleOrderEmb (a := (⟨0, by omega⟩ : Fin n)) (b := ⟨1, by omega⟩)
            (c := c) (Fin.lt_def.mpr (by change 0 < 1; omega)) (Fin.lt_def.mpr hc1)) q).val,
          (Equiv.Perm.meshBoxY (tripleOrderEmb (a := (⟨0, by omega⟩ : Fin n)) (b := ⟨1, by omega⟩)
            (c := c) (Fin.lt_def.mpr (by change 0 < 1; omega)) (Fin.lt_def.mpr hc1)) σ q).val) ∉
          boxes)
    (ω : Equiv.Perm (Fin n)) :
    (ω.meshCount (pairOfBoxes boxes hb).1 =
      if (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω c).val = c.val then 1
      else 0) ∧
    (ω.meshCount (pairOfBoxes boxes hb).2 =
      if (ω ⟨0, by omega⟩).val = c.val ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω c).val = 0 then 1
      else 0) := by
  have hemb1 : ∀ (σ : Equiv.Perm (Fin n)) (f : σ.MeshEmbedding (pairOfBoxes boxes hb).1),
      embFst f 0 = ⟨0, by omega⟩ ∧ embFst f 1 = ⟨1, by omega⟩ ∧ embFst f 2 = c ∧
        (σ ⟨0, by omega⟩).val = 0 ∧ (σ ⟨1, by omega⟩).val = 1 ∧ (σ c).val = c.val := fun σ f ↦ by
    have hp := pos_steps_of_avoids hn (embFst f) (box_notMem_fst hb f)
    have h012 := (isOrderIsomorphic_perm123_iff (embFst f) σ).mp f.orderIso_values
    have hv := val_steps_of_avoids hn (embFst f) 0 1 2 perm012
      (Fin.lt_def.mp h012.1) (Fin.lt_def.mp h012.2) (box_notMem_fst hb f)
    have hf0 := hp.1 hc0; have hf1 := (hp.2.1 hc1_col).trans (by rw [hf0])
    have hf2 := hpos2 σ (embFst f) (box_notMem_fst hb f) hf1
    have hv0 := hv.1 hr0; have hv1 := (hv.2.1 hr1).trans (by rw [hv0])
    have hv2 := hval2 σ f hv1
    have he0 : embFst f 0 = ⟨0, by omega⟩ := Fin.ext hf0
    have he1 : embFst f 1 = ⟨1, by omega⟩ := Fin.ext hf1
    have he2 : embFst f 2 = c := Fin.ext hf2
    exact ⟨he0, he1, he2, he0 ▸ hv0, he1 ▸ hv1, he2 ▸ hv2⟩
  have hfst : ∀ σ : Equiv.Perm (Fin n), σ.meshCount (pairOfBoxes boxes hb).1 =
      if (σ ⟨0, by omega⟩).val = 0 ∧ (σ ⟨1, by omega⟩).val = 1 ∧ (σ c).val = c.val then 1
      else 0 := fun σ ↦ by
    split_ifs with h
    · let e := tripleOrderEmb (a := (⟨0, by omega⟩ : Fin n)) (b := ⟨1, by omega⟩) (c := c)
        (Fin.lt_def.mpr (by change 0 < 1; omega)) (Fin.lt_def.mpr hc1)
      let f₀ := mkEmb123 hb e
        ⟨Fin.lt_def.mpr (by simp only [e, tripleOrderEmb_zero, tripleOrderEmb_one]; omega),
          Fin.lt_def.mpr (by simp only [e, tripleOrderEmb_one, tripleOrderEmb_two]; omega)⟩
        (hav_mk σ h.1 h.2.1 h.2.2)
      rw [Equiv.Perm.meshCount_eq_card, Fintype.card_eq_one_iff]
      refine ⟨f₀, fun f ↦ Equiv.Perm.MeshEmbedding.ext fun i ↦ ?_⟩
      have hf := hemb1 σ f
      fin_cases i <;> [exact hf.1; exact hf.2.1; exact hf.2.2.1]
    · rw [Equiv.Perm.meshCount_eq_zero_iff, Equiv.Perm.avoidsMesh_iff]
      rintro ⟨f⟩; have hf := hemb1 σ f; exact h ⟨hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  refine ⟨hfst ω, ?_⟩
  let u : Fin n := ⟨0, by omega⟩
  have hswap := meshCount_mul_swap_eq_of_fixed_endpoints hb (ω * Equiv.swap u c) u c
    (fun f ↦ ⟨(hemb1 _ f).1, (hemb1 _ f).2.2.1⟩)
    (fun g ↦ by
      have hp := pos_steps_of_avoids hn (embSnd g) (box_notMem_snd hb g)
      have hf0 := hp.1 hc0; have hf1 := (hp.2.1 hc1_col).trans (by rw [hf0])
      exact ⟨Fin.ext hf0, Fin.ext (hpos2 _ (embSnd g) (box_notMem_snd hb g) hf1)⟩)
  have hinv : (ω * Equiv.swap u c) * Equiv.swap u c = ω := by ext x; simp
  rw [hinv] at hswap; rw [hswap, hfst (ω * Equiv.swap u c)]
  rcases triple_swap_vals hn ω c hc1 with ⟨hu, hm, hv⟩
  rw [show (ω * Equiv.swap u c) ⟨0, by omega⟩ = ω c from hu, hm, hv]
  split_ifs <;> omega

private abbrev condTriple (c : ∀ {n : ℕ}, 3 ≤ n → Fin n) {n : ℕ} (hn : 3 ≤ n)
    (ω : Equiv.Perm (Fin n)) : Prop :=
  ((ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω (c hn)).val = (c hn).val) ∨
    ((ω ⟨0, by omega⟩).val = (c hn).val ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω (c hn)).val = 0)

private lemma condTriple_swap (c : ∀ {n : ℕ}, 3 ≤ n → Fin n)
    (hc1 : ∀ {n : ℕ} (hn : 3 ≤ n), 1 < (c hn).val) {n : ℕ} (hn : 3 ≤ n)
    (ω : Equiv.Perm (Fin n)) (h : condTriple c hn ω) :
    condTriple c hn (ω * Equiv.swap ⟨0, by omega⟩ (c hn)) := by
  rcases triple_swap_vals hn ω (c hn) (hc1 hn) with ⟨hu, hm, hv⟩
  dsimp only [condTriple] at h ⊢; rw [hu, hm, hv]
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    [exact Or.inr ⟨h2, h1, h0⟩; exact Or.inl ⟨h2, h1, h0⟩]

private lemma meshCount_swapIf_condTriple {p q : MeshPattern}
    (hp3 : p.pattern.size = 3) (hq3 : q.pattern.size = 3)
    (c : ∀ {n : ℕ}, 3 ≤ n → Fin n) (hc1 : ∀ {n : ℕ} (hn : 3 ≤ n), 1 < (c hn).val)
    (hfst : ∀ {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)), ω.meshCount p =
      if (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω (c hn)).val = (c hn).val
      then 1 else 0)
    (hsnd : ∀ {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)), ω.meshCount q =
      if (ω ⟨0, by omega⟩).val = (c hn).val ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω (c hn)).val = 0
      then 1 else 0)
    (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (swapIf (condTriple c) c n ω).meshCount p = ω.meshCount q := by
  by_cases hn : 3 ≤ n
  · dsimp only [swapIf]; simp only [hn, ↓reduceDIte]
    by_cases h : condTriple c hn ω
    · simp only [h, ↓reduceIte, hfst hn, hsnd hn]
      rcases triple_swap_vals hn ω (c hn) (hc1 hn) with ⟨hu, hm, hv⟩
      rw [hu, hm, hv]; dsimp only [condTriple] at h
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> (have := hc1 hn; split_ifs <;> omega)
    · simp only [h, ↓reduceIte, hfst hn, hsnd hn]
      have h1 : ¬ ((ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨1, by omega⟩).val = 1 ∧
          (ω (c hn)).val = (c hn).val) := fun hc ↦ h (Or.inl hc)
      have h2 : ¬ ((ω ⟨0, by omega⟩).val = (c hn).val ∧ (ω ⟨1, by omega⟩).val = 1 ∧
          (ω (c hn)).val = 0) := fun hc ↦ h (Or.inr hc)
      simp only [h1, h2, ↓reduceIte]
  · rw [Equiv.Perm.meshCount_eq_zero_of_lt _ _ (by omega),
      Equiv.Perm.meshCount_eq_zero_of_lt _ _ (by omega)]

private lemma pairS9_counts {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) :
    (ω.meshCount pairS9.1 =
      if (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω ⟨2, by omega⟩).val = 2 then 1
      else 0) ∧
    (ω.meshCount pairS9.2 =
      if (ω ⟨0, by omega⟩).val = 2 ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω ⟨2, by omega⟩).val = 0 then 1
      else 0) :=
  unique_triple_counts (symBoxes_bounds 8) hn ⟨2, by omega⟩ (by dsimp only; omega)
    (by decide) (by decide) (by decide) (by decide)
    (fun _ e hav hf1 ↦ ((pos_steps_of_avoids hn e hav).2.2.1 (by decide)).trans (by rw [hf1]))
    (fun σ f hv1 ↦ by
      have h012 := (isOrderIsomorphic_perm123_iff (embFst f) σ).mp f.orderIso_values
      exact ((val_steps_of_avoids hn (embFst f) 0 1 2 perm012 (Fin.lt_def.mp h012.1)
        (Fin.lt_def.mp h012.2) (box_notMem_fst (symBoxes_bounds 8) f)).2.2.1
        (by decide)).trans (by rw [hv1]))
    (fun σ hv0 hv1 hv2 q hq ↦ by
      dsimp only at hv2
      have hq' := (mem_map_tripleOrderEmb_iff _ _ q).not.mp hq; push Not at hq'
      have h0 : q.val ≠ 0 := fun h ↦ hq'.1 (Fin.ext h)
      have h1 : q.val ≠ 1 := fun h ↦ hq'.2.1 (Fin.ext h)
      have h2 : q.val ≠ 2 := fun h ↦ hq'.2.2 (Fin.ext h)
      have hne0 : (σ q).val ≠ 0 := fun h ↦ hq'.1 (σ.injective (Fin.ext (h.trans hv0.symm)))
      have hne1 : (σ q).val ≠ 1 := fun h ↦ hq'.2.1 (σ.injective (Fin.ext (h.trans hv1.symm)))
      have hne2 : (σ q).val ≠ 2 := fun h ↦ hq'.2.2 (σ.injective (Fin.ext (h.trans hv2.symm)))
      convert (by decide : ((3 : ℕ), (3 : ℕ)) ∉ symBoxes 8)
      · rw [val_meshBoxX_three]
        have hqv : ∀ (a : ℕ) (ha : a < n), (⟨a, ha⟩ : Fin n).val = a := fun _ _ ↦ rfl
        simp only [tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two, hqv]
        split_ifs <;> omega
      · rw [val_meshBoxY_three]
        simp only [tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two, hv0, hv1, hv2]
        split_ifs <;> omega)
    ω

/-- Exact occurrence count of `pairS9.1` on `S_n` (`n ≥ 3`): `1` iff `π = 123 π_4 .. π_n`. -/
theorem meshCount_pairS9_fst {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount pairS9.1 =
      if (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω ⟨2, by omega⟩).val = 2 then 1
      else 0 := (pairS9_counts hn ω).1

/-- Exact occurrence count of `pairS9.2` on `S_n` (`n ≥ 3`): `1` iff `π = 321 π_4 .. π_n`. -/
theorem meshCount_pairS9_snd {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount pairS9.2 =
      if (ω ⟨0, by omega⟩).val = 2 ∧ (ω ⟨1, by omega⟩).val = 1 ∧ (ω ⟨2, by omega⟩).val = 0 then 1
      else 0 := (pairS9_counts hn ω).2

/-- Explicit involution on `S_n` exchanging `123 π_4 .. π_n` and `321 π_4 .. π_n` for `pairS9`. -/
def swapMapS9 (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  (swapIf_involutive (condTriple (fun {_} hn ↦ ⟨2, by omega⟩)) (fun {_} hn ↦ ⟨2, by omega⟩)
    (condTriple_swap (fun {_} hn ↦ ⟨2, by omega⟩) (fun _ ↦ by dsimp only; omega)) n).toPerm

/-- `swapMapS9 n` is an involution on `Equiv.Perm (Fin n)`. -/
theorem swapMapS9_involutive (n : ℕ) : Function.Involutive (swapMapS9 n) :=
  swapIf_involutive (condTriple (fun {_} hn ↦ ⟨2, by omega⟩)) (fun {_} hn ↦ ⟨2, by omega⟩)
    (condTriple_swap (fun {_} hn ↦ ⟨2, by omega⟩) (fun _ ↦ by dsimp only; omega)) n

/-- `swapMapS9 n` swaps `meshCount` of `pairS9.1` and `pairS9.2`. -/
theorem meshCount_swapMapS9_fst (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (swapMapS9 n ω).meshCount pairS9.1 = ω.meshCount pairS9.2 :=
  meshCount_swapIf_condTriple rfl rfl (fun {_} hn ↦ ⟨2, by omega⟩)
    (fun _ ↦ by dsimp only; omega) (fun hn σ ↦ meshCount_pairS9_fst hn σ)
    (fun hn σ ↦ meshCount_pairS9_snd hn σ) n ω

/-- Joint equidistribution of symmetric pair `S9`. -/
theorem isJointEquidistributed_pairS9 : MeshPattern.IsJointEquidistributed pairS9.1 pairS9.2 :=
  (MeshPattern.isJointEquidistributed_of_involutive (fun n ω ↦ swapMapS9 n ω)
    swapMapS9_involutive meshCount_swapMapS9_fst).symm

/-- Joint equidistribution of symmetric pair `S10` via reverse-complement from `S9`. -/
theorem isJointEquidistributed_pairS10 : MeshPattern.IsJointEquidistributed pairS10.1 pairS10.2 :=
  sameJointDist_pairS9_pairS10.isJointEquidistributed_iff.mp isJointEquidistributed_pairS9

private lemma pairS11_counts {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) :
    (ω.meshCount pairS11.1 =
      if (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨1, by omega⟩).val = 1 ∧
        (ω ⟨n - 1, by omega⟩).val = n - 1 then 1 else 0) ∧
    (ω.meshCount pairS11.2 =
      if (ω ⟨0, by omega⟩).val = n - 1 ∧ (ω ⟨1, by omega⟩).val = 1 ∧
        (ω ⟨n - 1, by omega⟩).val = 0 then 1 else 0) :=
  unique_triple_counts (symBoxes_bounds 10) hn ⟨n - 1, by omega⟩ (by dsimp only; omega)
    (by decide) (by decide) (by decide) (by decide)
    (fun _ e hav _ ↦ (pos_steps_of_avoids hn e hav).2.2.2 (by decide))
    (fun σ f _ ↦ by
      have h012 := (isOrderIsomorphic_perm123_iff (embFst f) σ).mp f.orderIso_values
      exact (val_steps_of_avoids hn (embFst f) 0 1 2 perm012 (Fin.lt_def.mp h012.1)
        (Fin.lt_def.mp h012.2) (box_notMem_fst (symBoxes_bounds 10) f)).2.2.2 (by decide))
    (fun σ hv0 hv1 hv2 q hq ↦ by
      dsimp only at hv2
      have hq' := (mem_map_tripleOrderEmb_iff _ _ q).not.mp hq; push Not at hq'
      have hql := q.isLt; have hωql := (σ q).isLt
      have h0 : q.val ≠ 0 := fun h ↦ hq'.1 (Fin.ext h)
      have h1 : q.val ≠ 1 := fun h ↦ hq'.2.1 (Fin.ext h)
      have h2 : q.val ≠ n - 1 := fun h ↦ hq'.2.2 (Fin.ext h)
      have hne0 : (σ q).val ≠ 0 := fun h ↦ hq'.1 (σ.injective (Fin.ext (h.trans hv0.symm)))
      have hne1 : (σ q).val ≠ 1 := fun h ↦ hq'.2.1 (σ.injective (Fin.ext (h.trans hv1.symm)))
      have hne2 : (σ q).val ≠ n - 1 := fun h ↦ hq'.2.2 (σ.injective (Fin.ext (h.trans hv2.symm)))
      convert (by decide : ((2 : ℕ), (2 : ℕ)) ∉ symBoxes 10)
      · rw [val_meshBoxX_three]
        have hqv : ∀ (a : ℕ) (ha : a < n), (⟨a, ha⟩ : Fin n).val = a := fun _ _ ↦ rfl
        simp only [tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two, hqv]
        split_ifs <;> omega
      · rw [val_meshBoxY_three]
        simp only [tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two, hv0, hv1, hv2]
        split_ifs <;> omega)
    ω

/-- Exact occurrence count of `pairS11.1` on `S_n` (`n ≥ 3`): `1` iff `π = 1 2 π_3..π_{n-1} n`. -/
theorem meshCount_pairS11_fst {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount pairS11.1 =
      if (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨1, by omega⟩).val = 1 ∧
        (ω ⟨n - 1, by omega⟩).val = n - 1 then 1
      else 0 := (pairS11_counts hn ω).1

/-- Exact occurrence count of `pairS11.2` on `S_n` (`n ≥ 3`): `1` iff `π = n 2 π_3..π_{n-1} 1`. -/
theorem meshCount_pairS11_snd {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount pairS11.2 =
      if (ω ⟨0, by omega⟩).val = n - 1 ∧ (ω ⟨1, by omega⟩).val = 1 ∧
        (ω ⟨n - 1, by omega⟩).val = 0 then 1
      else 0 := (pairS11_counts hn ω).2

/-- Explicit involution on `S_n` exchanging `1 2 π_3..π_{n-1} n` and `n 2 π_3..π_{n-1} 1`. -/
def swapMapS11 (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  (swapIf_involutive (condTriple (fun {m} hm ↦ ⟨m - 1, by omega⟩))
    (fun {m} hm ↦ ⟨m - 1, by omega⟩)
    (condTriple_swap (fun {m} hm ↦ ⟨m - 1, by omega⟩) (fun hm ↦ by dsimp only; omega)) n).toPerm

theorem swapMapS11_involutive (n : ℕ) : Function.Involutive (swapMapS11 n) :=
  swapIf_involutive (condTriple (fun {m} hm ↦ ⟨m - 1, by omega⟩))
    (fun {m} hm ↦ ⟨m - 1, by omega⟩)
    (condTriple_swap (fun {m} hm ↦ ⟨m - 1, by omega⟩) (fun hm ↦ by dsimp only; omega)) n

theorem meshCount_swapMapS11_fst (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (swapMapS11 n ω).meshCount pairS11.1 = ω.meshCount pairS11.2 :=
  meshCount_swapIf_condTriple rfl rfl (fun {m} hm ↦ ⟨m - 1, by omega⟩)
    (fun hm ↦ by dsimp only; omega) (fun hn σ ↦ meshCount_pairS11_fst hn σ)
    (fun hn σ ↦ meshCount_pairS11_snd hn σ) n ω

theorem isJointEquidistributed_pairS11 : MeshPattern.IsJointEquidistributed pairS11.1 pairS11.2 :=
  (MeshPattern.isJointEquidistributed_of_involutive (fun n ω ↦ swapMapS11 n ω)
    swapMapS11_involutive meshCount_swapMapS11_fst).symm

theorem isJointEquidistributed_pairS12 : MeshPattern.IsJointEquidistributed pairS12.1 pairS12.2 :=
  sameJointDist_pairS11_pairS12.isJointEquidistributed_iff.mp isJointEquidistributed_pairS11

/-! ### Subsection 2.2: Pairs `S13`–`S16` and Interior Pattern Reduction -/

private lemma border_endpoints_fst {n : ℕ} (hn : 3 ≤ n) {boxes : List (ℕ × ℕ)}
    (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) (hc0 : ∀ y ≤ 3, (0, y) ∈ boxes)
    (hc3 : ∀ y ≤ 3, (3, y) ∈ boxes) (hr0 : ∀ x ≤ 3, (x, 0) ∈ boxes)
    (hr3 : ∀ x ≤ 3, (x, 3) ∈ boxes)
    {ω : Equiv.Perm (Fin n)} (f : ω.MeshEmbedding (pairOfBoxes boxes hb).1) :
    embFst f 0 = ⟨0, by omega⟩ ∧ embFst f 2 = ⟨n - 1, by omega⟩ ∧
      (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨n - 1, by omega⟩).val = n - 1 := by
  have hp := pos_steps_of_avoids hn (embFst f) (box_notMem_fst hb f)
  have h012 := (isOrderIsomorphic_perm123_iff (embFst f) ω).mp f.orderIso_values
  have hv := val_steps_of_avoids hn (embFst f) 0 1 2 perm012
    (Fin.lt_def.mp h012.1) (Fin.lt_def.mp h012.2) (box_notMem_fst hb f)
  have he0 : embFst f 0 = ⟨0, by omega⟩ := Fin.ext (hp.1 hc0)
  have he2 : embFst f 2 = ⟨n - 1, by omega⟩ := Fin.ext (hp.2.2.2 hc3)
  exact ⟨he0, he2, he0 ▸ hv.1 hr0, he2 ▸ hv.2.2.2 hr3⟩

private lemma border_endpoints_snd {n : ℕ} (hn : 3 ≤ n) {boxes : List (ℕ × ℕ)}
    (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) (hc0 : ∀ y ≤ 3, (0, y) ∈ boxes)
    (hc3 : ∀ y ≤ 3, (3, y) ∈ boxes) (hr0 : ∀ x ≤ 3, (x, 0) ∈ boxes)
    (hr3 : ∀ x ≤ 3, (x, 3) ∈ boxes)
    {ω : Equiv.Perm (Fin n)} (g : ω.MeshEmbedding (pairOfBoxes boxes hb).2) :
    embSnd g 0 = ⟨0, by omega⟩ ∧ embSnd g 2 = ⟨n - 1, by omega⟩ ∧
      (ω ⟨0, by omega⟩).val = n - 1 ∧ (ω ⟨n - 1, by omega⟩).val = 0 := by
  have hp := pos_steps_of_avoids hn (embSnd g) (box_notMem_snd hb g)
  have h210 := (isOrderIsomorphic_perm321_iff (embSnd g) ω).mp g.orderIso_values
  have hv := val_steps_of_avoids hn (embSnd g) 2 1 0 perm210
    (Fin.lt_def.mp h210.1) (Fin.lt_def.mp h210.2) (box_notMem_snd hb g)
  have he0 : embSnd g 0 = ⟨0, by omega⟩ := Fin.ext (hp.1 hc0)
  have he2 : embSnd g 2 = ⟨n - 1, by omega⟩ := Fin.ext (hp.2.2.2 hc3)
  exact ⟨he0, he2, he0 ▸ hv.2.2.2 hr3, he2 ▸ hv.1 hr0⟩

/-- Endpoints and values of every `pairS13.1` occurrence (`n ≥ 3`). -/
theorem meshEmbedding_pairS13_fst_endpoints {n : ℕ} (hn : 3 ≤ n) {ω : Equiv.Perm (Fin n)}
    (f : ω.MeshEmbedding pairS13.1) :
    f (0 : Fin 3) = ⟨0, by omega⟩ ∧ f (2 : Fin 3) = ⟨n - 1, by omega⟩ ∧
      (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨n - 1, by omega⟩).val = n - 1 :=
  border_endpoints_fst hn (symBoxes_bounds 12) (by decide) (by decide) (by decide) (by decide) f

/-- Endpoints and values of every `pairS13.2` occurrence (`n ≥ 3`). -/
theorem meshEmbedding_pairS13_snd_endpoints {n : ℕ} (hn : 3 ≤ n) {ω : Equiv.Perm (Fin n)}
    (f : ω.MeshEmbedding pairS13.2) :
    f (0 : Fin 3) = ⟨0, by omega⟩ ∧ f (2 : Fin 3) = ⟨n - 1, by omega⟩ ∧
      (ω ⟨0, by omega⟩).val = n - 1 ∧ (ω ⟨n - 1, by omega⟩).val = 0 :=
  border_endpoints_snd hn (symBoxes_bounds 12) (by decide) (by decide) (by decide) (by decide) f

/-- Endpoints and values of every `pairS15.1` occurrence (`n ≥ 3`). -/
theorem meshEmbedding_pairS15_fst_endpoints {n : ℕ} (hn : 3 ≤ n) {ω : Equiv.Perm (Fin n)}
    (f : ω.MeshEmbedding pairS15.1) :
    f (0 : Fin 3) = ⟨0, by omega⟩ ∧ f (2 : Fin 3) = ⟨n - 1, by omega⟩ ∧
      (ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨n - 1, by omega⟩).val = n - 1 :=
  border_endpoints_fst hn (symBoxes_bounds 14) (by decide) (by decide) (by decide) (by decide) f

/-- Endpoints and values of every `pairS15.2` occurrence (`n ≥ 3`). -/
theorem meshEmbedding_pairS15_snd_endpoints {n : ℕ} (hn : 3 ≤ n) {ω : Equiv.Perm (Fin n)}
    (f : ω.MeshEmbedding pairS15.2) :
    f (0 : Fin 3) = ⟨0, by omega⟩ ∧ f (2 : Fin 3) = ⟨n - 1, by omega⟩ ∧
      (ω ⟨0, by omega⟩).val = n - 1 ∧ (ω ⟨n - 1, by omega⟩).val = 0 :=
  border_endpoints_snd hn (symBoxes_bounds 14) (by decide) (by decide) (by decide) (by decide) f

private lemma interior_val_bounds {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n))
    (h0 : (ω ⟨0, by omega⟩).val = 0) (hlast : (ω ⟨n - 1, by omega⟩).val = n - 1)
    (i : Fin (n - 2)) :
    0 < (ω ⟨i.val + 1, by omega⟩).val ∧ (ω ⟨i.val + 1, by omega⟩).val < n - 1 := by
  have hne0 : (ω ⟨i.val + 1, by omega⟩).val ≠ 0 := fun h ↦ by
    have := ω.injective (Fin.ext (h.trans h0.symm)); simp [Fin.ext_iff] at this
  have hnel : (ω ⟨i.val + 1, by omega⟩).val ≠ n - 1 := fun h ↦ by
    have := ω.injective (Fin.ext (h.trans hlast.symm)); simp [Fin.ext_iff] at this; omega
  have := (ω ⟨i.val + 1, by omega⟩).isLt; omega

/-- Induced interior permutation on `Fin (n - 2)` restricting `ω ∈ S_n` (`n ≥ 3`, `ω 0 = 0`,
`ω (n - 1) = n - 1`) to interior positions and values `1 .. n - 2`. -/
noncomputable def interiorPerm {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n))
    (h0 : (ω ⟨0, by omega⟩).val = 0) (hlast : (ω ⟨n - 1, by omega⟩).val = n - 1) :
    Equiv.Perm (Fin (n - 2)) :=
  Equiv.ofBijective
    (fun i : Fin (n - 2) ↦ ⟨(ω ⟨i.val + 1, by omega⟩).val - 1,
      by have := interior_val_bounds hn ω h0 hlast i; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j hij ↦ by
      have hi := interior_val_bounds hn ω h0 hlast i
      have hj := interior_val_bounds hn ω h0 hlast j
      have hv := congrArg Fin.val hij; dsimp only at hv
      have hω := ω.injective
        (Fin.ext (show (ω ⟨i.val + 1, _⟩).val = (ω ⟨j.val + 1, _⟩).val by omega))
      exact Fin.ext (by have hω' := congrArg Fin.val hω; dsimp only at hω'; omega))

@[simp] theorem val_interiorPerm_apply {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n))
    (h0 : (ω ⟨0, by omega⟩).val = 0) (hlast : (ω ⟨n - 1, by omega⟩).val = n - 1)
    (i : Fin (n - 2)) :
    (interiorPerm hn ω h0 hlast i).val + 1 = (ω ⟨i.val + 1, by omega⟩).val := by
  have := interior_val_bounds hn ω h0 hlast i
  change (ω ⟨i.val + 1, by omega⟩).val - 1 + 1 = _; omega

private def singleOrderEmb {m : ℕ} (x : Fin m) : Fin 1 ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun _ ↦ x) fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)

@[simp] private lemma singleOrderEmb_zero {m : ℕ} (x : Fin m) : singleOrderEmb x 0 = x := rfl
@[simp] private lemma val_singleOrderEmb_zero {m : ℕ} (x : Fin m) :
    (singleOrderEmb x 0).val = x.val := rfl

private def interiorEmb3 {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 2)) : Fin 3 ↪o Fin n :=
  tripleOrderEmb (a := ⟨0, by omega⟩) (b := ⟨i.val + 1, by omega⟩) (c := ⟨n - 1, by omega⟩)
    (Fin.lt_def.mpr (by change 0 < i.val + 1; omega))
    (Fin.lt_def.mpr (by have := i.isLt; change i.val + 1 < n - 1; omega))

@[simp] private lemma interiorEmb3_zero {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 2)) :
    interiorEmb3 hn i 0 = ⟨0, by omega⟩ := rfl
@[simp] private lemma interiorEmb3_one {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 2)) :
    interiorEmb3 hn i 1 = ⟨i.val + 1, by omega⟩ := rfl
@[simp] private lemma interiorEmb3_two {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 2)) :
    interiorEmb3 hn i 2 = ⟨n - 1, by omega⟩ := rfl
@[simp] private lemma val_interiorEmb3_zero {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 2)) :
    (interiorEmb3 hn i 0).val = 0 := rfl
@[simp] private lemma val_interiorEmb3_one {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 2)) :
    (interiorEmb3 hn i 1).val = i.val + 1 := rfl
@[simp] private lemma val_interiorEmb3_two {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 2)) :
    (interiorEmb3 hn i 2).val = n - 1 := rfl

private def embOne {m : ℕ} {b1 : List (ℕ × ℕ)}
    {hb1 : ∀ b ∈ b1, b.1 ≤ PatternPerm.perm1.size ∧ b.2 ≤ PatternPerm.perm1.size}
    {σ : Equiv.Perm (Fin m)}
    (g : σ.MeshEmbedding (MeshPattern.ofBoxes PatternPerm.perm1 b1 hb1)) : Fin 1 ↪o Fin m :=
  g.toOrderEmbedding

private lemma box_notMem_one {m : ℕ} {b1 : List (ℕ × ℕ)}
    (hb1 : ∀ b ∈ b1, b.1 ≤ PatternPerm.perm1.size ∧ b.2 ≤ PatternPerm.perm1.size)
    {σ : Equiv.Perm (Fin m)}
    (g : σ.MeshEmbedding (MeshPattern.ofBoxes PatternPerm.perm1 b1 hb1)) (r : Fin m)
    (hr : r ∉ Finset.univ.map (embOne g).toEmbedding) :
    ((Equiv.Perm.meshBoxX (embOne g) r).val, (Equiv.Perm.meshBoxY (embOne g) σ r).val) ∉ b1 :=
  fun hmem ↦ g.avoids_shaded r hr
    ((MeshPattern.mem_shaded_ofBoxes PatternPerm.perm1 b1 hb1 _).mpr hmem)

private lemma meshCount_interior_reduction {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n))
    (h0 : (ω ⟨0, by omega⟩).val = 0) (hlast : (ω ⟨n - 1, by omega⟩).val = n - 1)
    {b3 : List (ℕ × ℕ)} (hb3 : ∀ b ∈ b3, b.1 ≤ 3 ∧ b.2 ≤ 3) {b1 : List (ℕ × ℕ)}
    (hb1 : ∀ b ∈ b1, b.1 ≤ PatternPerm.perm1.size ∧ b.2 ≤ PatternPerm.perm1.size)
    (hc0 : ∀ y ≤ 3, (0, y) ∈ b3) (hc3 : ∀ y ≤ 3, (3, y) ∈ b3)
    (hsh_iff : ∀ x y : Fin 2, (x.val + 1, y.val + 1) ∈ b3 ↔ (x.val, y.val) ∈ b1) :
    ω.meshCount (pairOfBoxes b3 hb3).1 =
      (interiorPerm hn ω h0 hlast).meshCount (MeshPattern.ofBoxes PatternPerm.perm1 b1 hb1) := by
  have hshift : ∀ (i r : Fin (n - 2)),
      (Equiv.Perm.meshBoxX (interiorEmb3 hn i) ⟨r.val + 1, by omega⟩).val =
          (Equiv.Perm.meshBoxX (singleOrderEmb i) r).val + 1 ∧
        (Equiv.Perm.meshBoxY (interiorEmb3 hn i) ω ⟨r.val + 1, by omega⟩).val =
          (Equiv.Perm.meshBoxY (singleOrderEmb i) (interiorPerm hn ω h0 hlast) r).val + 1 :=
    fun i r ↦ by
      have hbi := interior_val_bounds hn ω h0 hlast i
      have hbr := interior_val_bounds hn ω h0 hlast r
      have hvi := val_interiorPerm_apply hn ω h0 hlast i
      have hvr := val_interiorPerm_apply hn ω h0 hlast r
      have hrl := r.isLt
      have hqv : ∀ (a : ℕ) (ha : a < n), (⟨a, ha⟩ : Fin n).val = a := fun _ _ ↦ rfl
      refine ⟨?_, ?_⟩
      · rw [val_meshBoxX_three, Equiv.Perm.val_meshBoxX, Finset.card_filter, Fin.sum_univ_one]
        simp only [Fin.lt_def, interiorEmb3_zero, interiorEmb3_one, interiorEmb3_two,
          singleOrderEmb_zero, hqv]
        split_ifs <;> omega
      · rw [val_meshBoxY_three, Equiv.Perm.val_meshBoxY, Finset.card_filter, Fin.sum_univ_one]
        simp only [Fin.lt_def, interiorEmb3_zero, interiorEmb3_one, interiorEmb3_two,
          singleOrderEmb_zero, h0, hlast, ← hvi, ← hvr]
        split_ifs <;> omega
  rw [Equiv.Perm.meshCount_eq_card, Equiv.Perm.meshCount_eq_card]
  refine Fintype.card_congr
    { toFun := fun f ↦
        have hp := pos_steps_of_avoids hn (embFst f) (box_notMem_fst hb3 f)
        have he0 : (embFst f 0).val = 0 := hp.1 hc0
        have he2 : (embFst f 2).val = n - 1 := hp.2.2.2 hc3
        have h01 := Fin.lt_def.mp ((embFst f).strictMono (by decide : (0 : Fin 3) < 1))
        have h12 := Fin.lt_def.mp ((embFst f).strictMono (by decide : (1 : Fin 3) < 2))
        let i : Fin (n - 2) := ⟨(embFst f 1).val - 1, by omega⟩
        { toOrderEmbedding := singleOrderEmb i
          orderIso_values := by
            change ∀ a b : Fin 1, _
            intro a b; fin_cases a; fin_cases b
            exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
          avoids_shaded := fun r hr hmem ↦ by
            have hri : r ≠ i := fun heq ↦
              hr (Finset.mem_map.mpr ⟨(0 : Fin 1), Finset.mem_univ _, heq.symm⟩)
            have hrl := r.isLt
            have hf1 : (embFst f 1).val = i.val + 1 := by dsimp only [i]; omega
            have hf_eq : embFst f = interiorEmb3 hn i := by
              ext k; fin_cases k <;> dsimp only [interiorEmb3, tripleOrderEmb] <;>
                [exact he0; exact hf1; exact he2]
            let q : Fin n := ⟨r.val + 1, by omega⟩
            have hq_not : q ∉ Finset.univ.map (embFst f).toEmbedding :=
              notMem_img_three (embFst f) q (Fin.ne_of_val_ne (by dsimp only [q]; omega))
                (Fin.ne_of_val_ne (by
                  intro h; exact hri (Fin.ext (by dsimp only [q] at h; omega))))
                (Fin.ne_of_val_ne (by dsimp only [q]; omega))
            have hmem1 := (MeshPattern.mem_shaded_ofBoxes PatternPerm.perm1 b1 hb1 _).mp hmem
            let bx : Fin 2 := Equiv.Perm.meshBoxX (singleOrderEmb i) r
            let by_ : Fin 2 := Equiv.Perm.meshBoxY (singleOrderEmb i)
              (interiorPerm hn ω h0 hlast) r
            have hav := box_notMem_fst hb3 f q hq_not
            rw [hf_eq, (hshift i r).1, (hshift i r).2] at hav
            exact hav ((hsh_iff bx by_).mpr hmem1) }
      invFun := fun g ↦
        let i : Fin (n - 2) := embOne g 0
        have hb := interior_val_bounds hn ω h0 hlast i
        mkEmb123 hb3 (interiorEmb3 hn i)
          ⟨Fin.lt_def.mpr (by simp only [interiorEmb3_zero, interiorEmb3_one]; omega),
            Fin.lt_def.mpr (by simp only [interiorEmb3_one, interiorEmb3_two]; omega)⟩
          fun q hq hmem3 ↦ by
            have hq' := (mem_map_tripleOrderEmb_iff _ _ q).not.mp hq; push Not at hq'
            have hql := q.isLt
            have h0q : q.val ≠ 0 := fun h ↦ hq'.1 (Fin.ext h)
            have h1q : q.val ≠ i.val + 1 := fun h ↦ hq'.2.1 (Fin.ext h)
            have h2q : q.val ≠ n - 1 := fun h ↦ hq'.2.2 (Fin.ext h)
            let r : Fin (n - 2) := ⟨q.val - 1, by omega⟩
            have hri : r ≠ i := fun heq ↦
              h1q (by have := congrArg Fin.val heq; dsimp only [r] at this; omega)
            have hqr : (⟨r.val + 1, by omega⟩ : Fin n) = q := Fin.ext (by dsimp only [r]; omega)
            have hg_eq : embOne g = singleOrderEmb i := by ext k; fin_cases k; rfl
            have hr_not : r ∉ Finset.univ.map (embOne g).toEmbedding := by
              simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
              rintro ⟨k, hk⟩; fin_cases k; exact hri hk.symm
            let bx : Fin 2 := Equiv.Perm.meshBoxX (singleOrderEmb i) r
            let by_ : Fin 2 := Equiv.Perm.meshBoxY (singleOrderEmb i)
              (interiorPerm hn ω h0 hlast) r
            rw [← hqr, (hshift i r).1, (hshift i r).2] at hmem3
            have hav1 := box_notMem_one hb1 g r hr_not
            rw [hg_eq] at hav1
            exact hav1 ((hsh_iff bx by_).mp hmem3)
      left_inv := fun f ↦ by
        have hp := pos_steps_of_avoids hn (embFst f) (box_notMem_fst hb3 f)
        have he0 : (embFst f 0).val = 0 := hp.1 hc0
        have he2 : (embFst f 2).val = n - 1 := hp.2.2.2 hc3
        have h01 := Fin.lt_def.mp ((embFst f).strictMono (by decide : (0 : Fin 3) < 1))
        refine Equiv.Perm.MeshEmbedding.ext fun k ↦ Fin.ext ?_
        fin_cases k <;> [exact he0.symm;
          (change (embFst f 1).val - 1 + 1 = (embFst f 1).val; omega); exact he2.symm]
      right_inv := fun g ↦ by
        refine Equiv.Perm.MeshEmbedding.ext fun k ↦ ?_
        let k1 : Fin 1 := k
        have hk1 : k1 = 0 := Subsingleton.elim _ _
        change singleOrderEmb ⟨(embOne g 0).val + 1 - 1, _⟩ k1 = embOne g k1
        rw [hk1, singleOrderEmb_zero]; exact Fin.ext (by dsimp only; omega) }

/-- Interior pattern reduction for `pairS13.1` onto `patOneBoxBoth` in `interiorPerm`. -/
theorem meshCount_pairS13_fst_eq_interiorPerm {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n))
    (h0 : (ω ⟨0, by omega⟩).val = 0) (hlast : (ω ⟨n - 1, by omega⟩).val = n - 1) :
    ω.meshCount pairS13.1 = (interiorPerm hn ω h0 hlast).meshCount patOneBoxBoth :=
  meshCount_interior_reduction hn ω h0 hlast (symBoxes_bounds 12) (by decide) (by decide)
    (by decide) (by decide)

/-- Interior pattern reduction for `pairS15.1` onto `patOneBox00` in `interiorPerm`. -/
theorem meshCount_pairS15_fst_eq_interiorPerm {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n))
    (h0 : (ω ⟨0, by omega⟩).val = 0) (hlast : (ω ⟨n - 1, by omega⟩).val = n - 1) :
    ω.meshCount pairS15.1 = (interiorPerm hn ω h0 hlast).meshCount patOneBox00 :=
  meshCount_interior_reduction hn ω h0 hlast (symBoxes_bounds 14) (by decide) (by decide)
    (by decide) (by decide)

/-- Concrete witness `1234 ∈ S_4` fixing `0` and `3` while avoiding `pairS13.1`. -/
theorem avoidsMesh_pairS13_fst_refl_fin4 :
    ((1 : Equiv.Perm (Fin 4)) 0).val = 0 ∧ ((1 : Equiv.Perm (Fin 4)) 3).val = 3 ∧
      (1 : Equiv.Perm (Fin 4)).AvoidsMesh pairS13.1 := by decide

private abbrev condS13 {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) : Prop :=
  ((ω ⟨0, by omega⟩).val = 0 ∧ (ω ⟨n - 1, by omega⟩).val = n - 1) ∨
    ((ω ⟨0, by omega⟩).val = n - 1 ∧ (ω ⟨n - 1, by omega⟩).val = 0)

private lemma condS13_swap {n : ℕ} (hn : 3 ≤ n) (ω : Equiv.Perm (Fin n)) (h : condS13 hn ω) :
    condS13 hn (ω * Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩) := by
  rcases triple_swap_vals hn ω ⟨n - 1, by omega⟩ (by dsimp only; omega) with ⟨hu, _, hv⟩
  dsimp only [condS13] at h ⊢; rw [hu, hv]
  rcases h with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> [exact Or.inr ⟨h2, h0⟩; exact Or.inl ⟨h2, h0⟩]

/-- Shared involution on `S_n` exchanging `1 π_2..π_{n-1} n` and `n π_2..π_{n-1} 1` for `S13`
and `S15`. -/
def swapMapS13 (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  (swapIf_involutive (@condS13) (fun {m} hm ↦ ⟨m - 1, by omega⟩) (@condS13_swap) n).toPerm

theorem swapMapS13_involutive (n : ℕ) : Function.Involutive (swapMapS13 n) :=
  swapIf_involutive (@condS13) (fun {m} hm ↦ ⟨m - 1, by omega⟩) (@condS13_swap) n

private lemma meshCount_swapMapS13_of_border {boxes : List (ℕ × ℕ)}
    (hb : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) (hc0 : ∀ y ≤ 3, (0, y) ∈ boxes)
    (hc3 : ∀ y ≤ 3, (3, y) ∈ boxes) (hr0 : ∀ x ≤ 3, (x, 0) ∈ boxes)
    (hr3 : ∀ x ≤ 3, (x, 3) ∈ boxes) (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (swapMapS13 n ω).meshCount (pairOfBoxes boxes hb).1 =
      ω.meshCount (pairOfBoxes boxes hb).2 := by
  change (swapIf (@condS13) (fun {m} hm ↦ ⟨m - 1, by omega⟩) n ω).meshCount _ = _
  by_cases hn : 3 ≤ n
  · dsimp only [swapIf]; simp only [hn, ↓reduceDIte]
    by_cases h : condS13 hn ω
    · simp only [h, ↓reduceIte]
      let u : Fin n := ⟨0, by omega⟩; let v : Fin n := ⟨n - 1, by omega⟩
      have hswap := meshCount_mul_swap_eq_of_fixed_endpoints hb (ω * Equiv.swap u v) u v
        (fun f ↦ ⟨(border_endpoints_fst hn hb hc0 hc3 hr0 hr3 f).1,
          (border_endpoints_fst hn hb hc0 hc3 hr0 hr3 f).2.1⟩)
        (fun g ↦ ⟨(border_endpoints_snd hn hb hc0 hc3 hr0 hr3 g).1,
          (border_endpoints_snd hn hb hc0 hc3 hr0 hr3 g).2.1⟩)
      have hinv : (ω * Equiv.swap u v) * Equiv.swap u v = ω := by ext x; simp
      rw [hinv] at hswap; exact hswap.symm
    · simp only [h, ↓reduceIte]
      have h1 : ω.meshCount (pairOfBoxes boxes hb).1 = 0 := by
        rw [Equiv.Perm.meshCount_eq_zero_iff, Equiv.Perm.avoidsMesh_iff]; rintro ⟨f⟩
        have hf := border_endpoints_fst hn hb hc0 hc3 hr0 hr3 f
        exact h (Or.inl ⟨hf.2.2.1, hf.2.2.2⟩)
      have h2 : ω.meshCount (pairOfBoxes boxes hb).2 = 0 := by
        rw [Equiv.Perm.meshCount_eq_zero_iff, Equiv.Perm.avoidsMesh_iff]; rintro ⟨f⟩
        have hf := border_endpoints_snd hn hb hc0 hc3 hr0 hr3 f
        exact h (Or.inr ⟨hf.2.2.1, hf.2.2.2⟩)
      rw [h1, h2]
  · rw [Equiv.Perm.meshCount_eq_zero_of_lt _ _ (by change n < 3; omega),
      Equiv.Perm.meshCount_eq_zero_of_lt _ _ (by change n < 3; omega)]

theorem meshCount_swapMapS13_pairS13_fst (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (swapMapS13 n ω).meshCount pairS13.1 = ω.meshCount pairS13.2 :=
  meshCount_swapMapS13_of_border (symBoxes_bounds 12) (by decide) (by decide) (by decide)
    (by decide) n ω

theorem meshCount_swapMapS13_pairS15_fst (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (swapMapS13 n ω).meshCount pairS15.1 = ω.meshCount pairS15.2 :=
  meshCount_swapMapS13_of_border (symBoxes_bounds 14) (by decide) (by decide) (by decide)
    (by decide) n ω

theorem isJointEquidistributed_pairS13 : MeshPattern.IsJointEquidistributed pairS13.1 pairS13.2 :=
  (MeshPattern.isJointEquidistributed_of_involutive (fun n ω ↦ swapMapS13 n ω)
    swapMapS13_involutive meshCount_swapMapS13_pairS13_fst).symm

theorem sameJointDist_pairS13_pairS14 :
    MeshPattern.SameJointDist pairS13.1 pairS13.2 pairS14.1 pairS14.2 :=
  sameJointDist_pairS13_pairS14_swap.swap_of_isJointEquidistributed isJointEquidistributed_pairS13

theorem isJointEquidistributed_pairS14 : MeshPattern.IsJointEquidistributed pairS14.1 pairS14.2 :=
  sameJointDist_pairS13_pairS14.isJointEquidistributed_iff.mp isJointEquidistributed_pairS13

theorem isJointEquidistributed_pairS15 : MeshPattern.IsJointEquidistributed pairS15.1 pairS15.2 :=
  (MeshPattern.isJointEquidistributed_of_involutive (fun n ω ↦ swapMapS13 n ω)
    swapMapS13_involutive meshCount_swapMapS13_pairS15_fst).symm

theorem isJointEquidistributed_pairS16 : MeshPattern.IsJointEquidistributed pairS16.1 pairS16.2 :=
  sameJointDist_pairS15_pairS16.isJointEquidistributed_iff.mp isJointEquidistributed_pairS15

/-! ### Subsection 2.2: Pairs `S17`, `S18`, and Combined Summary `S1`–`S18` -/

private lemma notMem_of_gt_two {n : ℕ} (e : Fin 3 ↪o Fin n) {p : Fin n} (h : e 2 < p) :
    p ∉ Finset.univ.map e.toEmbedding :=
  notMem_img_three e p
    (ne_of_lt (lt_trans (e.strictMono (by decide : (0 : Fin 3) < 2)) h))
    (ne_of_lt (lt_trans (e.strictMono (by decide : (1 : Fin 3) < 2)) h))
    (ne_of_lt h)

/-- Exact block structure of any `pairS17.1` occurrence `f`: left endpoint `0` with `ω 0 = 0`,
order-cut property `∀ p, p < f 2 ↔ ω p < ω (f 2)`, and fixed-point identity `ω (f 2) = f 2`. -/
theorem meshEmbedding_pairS17_fst_structure {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (f : ω.MeshEmbedding pairS17.1) :
    (f (0 : Fin 3)).val = 0 ∧ (ω (f (0 : Fin 3))).val = 0 ∧
      (∀ p : Fin n, p < f (2 : Fin 3) ↔ ω p < ω (f (2 : Fin 3))) ∧
      ω (f (2 : Fin 3)) = f (2 : Fin 3) := by
  have hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh ⟨f⟩
  let e : Fin 3 ↪o Fin n := embFst f
  change (e 0).val = 0 ∧ (ω (e 0)).val = 0 ∧
    (∀ p : Fin n, p < e 2 ↔ ω p < ω (e 2)) ∧ ω (e 2) = e 2
  have hav := box_notMem_fst (symBoxes_bounds 16) f
  have h012 := (isOrderIsomorphic_perm123_iff e ω).mp f.orderIso_values
  have hp01 := Fin.lt_def.mp (e.strictMono (by decide : (0 : Fin 3) < 1))
  have hp12 := Fin.lt_def.mp (e.strictMono (by decide : (1 : Fin 3) < 2))
  have hv01 := Fin.lt_def.mp h012.1; have hv12 := Fin.lt_def.mp h012.2
  have hf0 : (e 0).val = 0 := (pos_steps_of_avoids hn e hav).1 (by decide)
  have hv0 : (ω (e 0)).val = 0 :=
    (val_steps_of_avoids hn e 0 1 2 perm012 hv01 hv12 hav).1 (by decide)
  have hrow : ∀ x ≤ 2, (x, 3) ∈ symBoxes 16 := by decide
  have hcol : ∀ y ≤ 2, (3, y) ∈ symBoxes 16 := by decide
  have hcut : ∀ p : Fin n, p < e 2 ↔ ω p < ω (e 2) := fun p ↦ by
    refine ⟨fun hlt ↦ ?_, fun hωlt ↦ ?_⟩
    · by_cases hmem : p ∈ Finset.univ.map e.toEmbedding
      · rcases Finset.mem_map.mp hmem with ⟨i, _, rfl⟩
        fin_cases i <;>
          [exact lt_trans h012.1 h012.2; exact h012.2; exact absurd hlt (lt_irrefl _)]
      · by_contra hge
        have hgt : (ω (e 2)).val < (ω p).val := Nat.lt_of_le_of_ne (Fin.le_def.mp (not_lt.mp hge))
          fun h ↦ ne_of_lt hlt (ω.injective (Fin.ext h.symm))
        have hby : (Equiv.Perm.meshBoxY e ω p).val = 3 := by
          rw [val_meshBoxY_three]; split_ifs <;> omega
        have hx2 : (Equiv.Perm.meshBoxX e p).val ≤ 2 := by
          rw [val_meshBoxX_three]; have := Fin.lt_def.mp hlt; split_ifs <;> omega
        exact hav p hmem (by rw [hby]; exact hrow _ hx2)
    · by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact lt_irrefl _ hωlt
      · have hbx : (Equiv.Perm.meshBoxX e p).val = 3 := by
          rw [val_meshBoxX_three]; have := Fin.lt_def.mp hgt; split_ifs <;> omega
        have hy2 : (Equiv.Perm.meshBoxY e ω p).val ≤ 2 := by
          rw [val_meshBoxY_three]; have := Fin.lt_def.mp hωlt; split_ifs <;> omega
        exact hav p (notMem_of_gt_two e hgt) (by rw [hbx]; exact hcol _ hy2)
  have hmap : Finset.map ω.toEmbedding (Finset.Iio (e 2)) = Finset.Iio (ω (e 2)) := by
    ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Iio]
    exact ⟨fun ⟨p, hp, hy⟩ ↦ hy ▸ (hcut p).mp hp,
      fun hy ↦ ⟨ω.symm y, (hcut (ω.symm y)).mpr (by simpa using hy), ω.apply_symm_apply y⟩⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, Fin.card_Iio, Fin.card_Iio] at hcard
  exact ⟨hf0, hv0, hcut, Fin.ext hcard.symm⟩

private lemma meshEmbedding_pairS17_fst_not_lt {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (f g : ω.MeshEmbedding pairS17.1) : ¬ f (2 : Fin 3) < g (2 : Fin 3) := by
  let ef : Fin 3 ↪o Fin n := embFst f
  let eg : Fin 3 ↪o Fin n := embFst g
  change ¬ ef 2 < eg 2; intro hlt
  have hf : (ef 0).val = 0 ∧ (ω (ef 0)).val = 0 ∧
      (∀ p : Fin n, p < ef 2 ↔ ω p < ω (ef 2)) ∧ ω (ef 2) = ef 2 :=
    meshEmbedding_pairS17_fst_structure f
  have hg : (eg 0).val = 0 ∧ (ω (eg 0)).val = 0 ∧
      (∀ p : Fin n, p < eg 2 ↔ ω p < ω (eg 2)) ∧ ω (eg 2) = eg 2 :=
    meshEmbedding_pairS17_fst_structure g
  have havg := box_notMem_fst (symBoxes_bounds 16) g
  have hf012 := (isOrderIsomorphic_perm123_iff ef ω).mp f.orderIso_values
  have hg012 := (isOrderIsomorphic_perm123_iff eg ω).mp g.orderIso_values
  have hfp01 := Fin.lt_def.mp (ef.strictMono (by decide : (0 : Fin 3) < 1))
  have hfp12 := Fin.lt_def.mp (ef.strictMono (by decide : (1 : Fin 3) < 2))
  have hgp01 := Fin.lt_def.mp (eg.strictMono (by decide : (0 : Fin 3) < 1))
  have hgp12 := Fin.lt_def.mp (eg.strictMono (by decide : (1 : Fin 3) < 2))
  have hfv01 := Fin.lt_def.mp hf012.1; have hfv12 := Fin.lt_def.mp hf012.2
  have hgv01 := Fin.lt_def.mp hg012.1; have hgv12 := Fin.lt_def.mp hg012.2
  have hltv := Fin.lt_def.mp hlt; have hf0 := hf.1; have hg0 := hg.1
  have hfv0 := hf.2.1; have hgv0 := hg.2.1
  rcases le_or_gt (ef 2) (eg 1) with hle | hgt
  · have hlev := Fin.le_def.mp hle
    have hωle := Fin.le_def.mp (not_lt.mp ((hf.2.2.1 (eg 1)).not.mp (not_lt.mpr hle)))
    have hnot := notMem_img_three eg (ef 1) (Fin.ne_of_val_ne (by omega))
      (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
    have hbx : (Equiv.Perm.meshBoxX eg (ef 1)).val = 1 := by
      rw [val_meshBoxX_three]; split_ifs <;> omega
    have hby : (Equiv.Perm.meshBoxY eg ω (ef 1)).val = 1 := by
      rw [val_meshBoxY_three]; split_ifs <;> omega
    exact havg (ef 1) hnot (by rw [hbx, hby]; decide)
  · have hgtv := Fin.lt_def.mp hgt
    have hω1 := Fin.lt_def.mp ((hf.2.2.1 (eg 1)).mp hgt)
    have hω2 := Fin.lt_def.mp ((hg.2.2.1 (ef 2)).mp hlt)
    have hnot := notMem_img_three eg (ef 2) (Fin.ne_of_val_ne (by omega))
      (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
    have hbx : (Equiv.Perm.meshBoxX eg (ef 2)).val = 2 := by
      rw [val_meshBoxX_three]; split_ifs <;> omega
    have hby : (Equiv.Perm.meshBoxY eg ω (ef 2)).val = 2 := by
      rw [val_meshBoxY_three]; split_ifs <;> omega
    exact havg (ef 2) hnot (by rw [hbx, hby]; decide)

/-- Uniqueness of the right endpoint `t = f 2` across all `pairS17.1` occurrences in `ω`. -/
theorem meshEmbedding_pairS17_fst_right_unique {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (f g : ω.MeshEmbedding pairS17.1) : f (2 : Fin 3) = g (2 : Fin 3) :=
  le_antisymm (not_lt.mp (meshEmbedding_pairS17_fst_not_lt g f))
    (not_lt.mp (meshEmbedding_pairS17_fst_not_lt f g))

/-- Exact block structure of any `pairS17.2` occurrence `f`: left endpoint `0`, right endpoint
`f 2 = ω.symm 0` (`(ω (f 2)).val = 0`), order-cut `∀ p, p ≤ f 2 ↔ ω p ≤ ω (f 0)`, and
`ω (f 0) = f 2`. -/
theorem meshEmbedding_pairS17_snd_structure {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (f : ω.MeshEmbedding pairS17.2) :
    (f (0 : Fin 3)).val = 0 ∧ (ω (f (2 : Fin 3))).val = 0 ∧
      (∀ p : Fin n, p ≤ f (2 : Fin 3) ↔ ω p ≤ ω (f (0 : Fin 3))) ∧
      ω (f (0 : Fin 3)) = f (2 : Fin 3) := by
  have hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh ⟨f⟩
  let e : Fin 3 ↪o Fin n := embSnd f
  change (e 0).val = 0 ∧ (ω (e 2)).val = 0 ∧
    (∀ p : Fin n, p ≤ e 2 ↔ ω p ≤ ω (e 0)) ∧ ω (e 0) = e 2
  have hav := box_notMem_snd (symBoxes_bounds 16) f
  have h210 := (isOrderIsomorphic_perm321_iff e ω).mp f.orderIso_values
  have hp01 := Fin.lt_def.mp (e.strictMono (by decide : (0 : Fin 3) < 1))
  have hp12 := Fin.lt_def.mp (e.strictMono (by decide : (1 : Fin 3) < 2))
  have hv21 := Fin.lt_def.mp h210.1; have hv10 := Fin.lt_def.mp h210.2
  have hf0 : (e 0).val = 0 := (pos_steps_of_avoids hn e hav).1 (by decide)
  have hv2 : (ω (e 2)).val = 0 :=
    (val_steps_of_avoids hn e 2 1 0 perm210 hv21 hv10 hav).1 (by decide)
  have hrow : ∀ x ≤ 2, (x, 3) ∈ symBoxes 16 := by decide
  have hcol : ∀ y ≤ 2, (3, y) ∈ symBoxes 16 := by decide
  have hcut : ∀ p : Fin n, p ≤ e 2 ↔ ω p ≤ ω (e 0) := fun p ↦ by
    refine ⟨fun hle ↦ ?_, fun hωle ↦ ?_⟩
    · by_cases hmem : p ∈ Finset.univ.map e.toEmbedding
      · rcases Finset.mem_map.mp hmem with ⟨i, _, rfl⟩
        fin_cases i <;> [exact le_rfl; exact le_of_lt h210.2;
          exact le_of_lt (lt_trans h210.1 h210.2)]
      · have hlt : p.val < (e 2).val := Nat.lt_of_le_of_ne (Fin.le_def.mp hle)
          fun h ↦ hmem (Finset.mem_map.mpr ⟨(2 : Fin 3), Finset.mem_univ _, (Fin.ext h).symm⟩)
        by_contra hgt_not
        have hgt := Fin.lt_def.mp (not_le.mp hgt_not)
        have hby : (Equiv.Perm.meshBoxY e ω p).val = 3 := by
          rw [val_meshBoxY_three]; split_ifs <;> omega
        have hx2 : (Equiv.Perm.meshBoxX e p).val ≤ 2 := by
          rw [val_meshBoxX_three]; split_ifs <;> omega
        exact hav p hmem (by rw [hby]; exact hrow _ hx2)
    · by_contra hgt_not
      have hgt := not_le.mp hgt_not
      have hbx : (Equiv.Perm.meshBoxX e p).val = 3 := by
        rw [val_meshBoxX_three]; have := Fin.lt_def.mp hgt; split_ifs <;> omega
      have hy2 : (Equiv.Perm.meshBoxY e ω p).val ≤ 2 := by
        rw [val_meshBoxY_three]; have := Fin.le_def.mp hωle; split_ifs <;> omega
      exact hav p (notMem_of_gt_two e hgt) (by rw [hbx]; exact hcol _ hy2)
  have hmap : Finset.map ω.toEmbedding (Finset.Iic (e 2)) = Finset.Iic (ω (e 0)) := by
    ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Iic]
    exact ⟨fun ⟨p, hp, hy⟩ ↦ hy ▸ (hcut p).mp hp,
      fun hy ↦ ⟨ω.symm y, (hcut (ω.symm y)).mpr (by simpa using hy), ω.apply_symm_apply y⟩⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, Fin.card_Iic, Fin.card_Iic] at hcard
  exact ⟨hf0, hv2, hcut, Fin.ext (Nat.succ.inj hcard.symm)⟩

private def rightEndpointS17 {n : ℕ} (ω : Equiv.Perm (Fin n))
    (h : 0 < ω.meshCount pairS17.1) : Fin n :=
  ((ω.meshEmbeddings pairS17.1).image (fun f ↦ f (2 : Fin 3))).min'
    ((Finset.card_pos.mp h).image _)

private lemma apply_two_eq_rightEndpointS17 {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h : 0 < ω.meshCount pairS17.1) (f : ω.MeshEmbedding pairS17.1) :
    embFst f 2 = rightEndpointS17 ω h := by
  have hmem := Finset.min'_mem ((ω.meshEmbeddings pairS17.1).image (fun g ↦ g (2 : Fin 3)))
    ((Finset.card_pos.mp h).image _)
  rcases Finset.mem_image.mp hmem with ⟨g, _, hg⟩
  exact (meshEmbedding_pairS17_fst_right_unique f g).trans hg

private def swapFunS17 (n : ℕ) (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if hn : 3 ≤ n then
    if h1 : 0 < ω.meshCount pairS17.1 then
      ω * Equiv.swap ⟨0, by omega⟩ (rightEndpointS17 ω h1)
    else if 0 < ω.meshCount pairS17.2 then
      ω * Equiv.swap ⟨0, by omega⟩ (ω.symm ⟨0, by omega⟩)
    else ω
  else ω

private lemma swapFunS17_of_fst {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h1 : 0 < ω.meshCount pairS17.1) :
    have hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh (Equiv.Perm.meshCount_pos_iff.mp h1)
    swapFunS17 n ω = ω * Equiv.swap ⟨0, by omega⟩ (rightEndpointS17 ω h1) := by
  have hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh (Equiv.Perm.meshCount_pos_iff.mp h1)
  simp only [swapFunS17, hn, h1, ↓reduceDIte]

private lemma swapFunS17_of_snd {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h1 : ¬ 0 < ω.meshCount pairS17.1) (h2 : 0 < ω.meshCount pairS17.2) :
    have hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh (Equiv.Perm.meshCount_pos_iff.mp h2)
    swapFunS17 n ω = ω * Equiv.swap ⟨0, by omega⟩ (ω.symm ⟨0, by omega⟩) := by
  have hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh (Equiv.Perm.meshCount_pos_iff.mp h2)
  simp only [swapFunS17, hn, h1, h2, ↓reduceDIte, ↓reduceIte]

private lemma swapFunS17_of_avoids {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h1 : ¬ 0 < ω.meshCount pairS17.1) (h2 : ¬ 0 < ω.meshCount pairS17.2) :
    swapFunS17 n ω = ω := by
  by_cases hn : 3 ≤ n <;> simp only [swapFunS17, hn, h1, h2, ↓reduceDIte, ↓reduceIte]

private lemma swapFunS17_branch_fst {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h1 : 0 < ω.meshCount pairS17.1) :
    let hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh (Equiv.Perm.meshCount_pos_iff.mp h1)
    let u : Fin n := ⟨0, by omega⟩
    let t : Fin n := rightEndpointS17 ω h1
    let ω' := ω * Equiv.swap u t
    ω'.meshCount pairS17.2 = ω.meshCount pairS17.1 ∧
      ω'.meshCount pairS17.1 = 0 ∧ ω'.symm u = t := by
  intro hn u t ω'
  rcases Equiv.Perm.meshCount_pos_iff.mp h1 with ⟨f₀⟩
  have hf₀_str := meshEmbedding_pairS17_fst_structure f₀
  have he0 : f₀ (0 : Fin 3) = u := Fin.ext hf₀_str.1
  have hωu : ω u = u := Fin.ext (show (ω u).val = 0 by rw [← he0]; exact hf₀_str.2.1)
  have hω't : ω' t = u := by change ω (Equiv.swap u t t) = u; rw [Equiv.swap_apply_right, hωu]
  have hsymm : ω'.symm u = t := ω'.injective (by rw [ω'.apply_symm_apply, hω't])
  have hcount : ω'.meshCount pairS17.2 = ω.meshCount pairS17.1 :=
    meshCount_mul_swap_eq_of_fixed_endpoints (symBoxes_bounds 16) ω u t
      (fun f ↦ ⟨Fin.ext (meshEmbedding_pairS17_fst_structure f).1,
        apply_two_eq_rightEndpointS17 h1 f⟩)
      (fun g ↦ by
        have hg := meshEmbedding_pairS17_snd_structure g
        exact ⟨Fin.ext hg.1,
          ω'.injective ((Fin.ext hg.2.1 : ω' (embSnd g 2) = u).trans hω't.symm)⟩)
  have hpos2 : 0 < ω'.meshCount pairS17.2 := hcount.symm ▸ h1
  have hzero1 : ω'.meshCount pairS17.1 = 0 :=
    (meshCount_fst_eq_zero_or_snd_eq_zero_symPair_sub2 (i := 16) (by decide) (by decide) n
      ω').resolve_right (ne_of_gt hpos2)
  exact ⟨hcount, hzero1, hsymm⟩

private lemma swapFunS17_branch_snd {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h2 : 0 < ω.meshCount pairS17.2) :
    let hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh (Equiv.Perm.meshCount_pos_iff.mp h2)
    let u : Fin n := ⟨0, by omega⟩
    let t : Fin n := ω.symm u
    let ω' := ω * Equiv.swap u t
    ∃ h1' : 0 < ω'.meshCount pairS17.1,
      ω'.meshCount pairS17.1 = ω.meshCount pairS17.2 ∧
        ω'.meshCount pairS17.2 = 0 ∧ rightEndpointS17 ω' h1' = t := by
  intro hn u t ω'
  rcases Equiv.Perm.meshCount_pos_iff.mp h2 with ⟨g₀⟩
  have hg₀_str := meshEmbedding_pairS17_snd_structure g₀
  have hg₀_0 : embSnd g₀ 0 = u := Fin.ext hg₀_str.1
  have hg₀_2 : embSnd g₀ 2 = t :=
    ω.injective (by rw [ω.apply_symm_apply]; exact Fin.ext hg₀_str.2.1)
  let f₀ : ω'.MeshEmbedding pairS17.1 := swapEndpointsToFst (symBoxes_bounds 16) g₀ hg₀_0 hg₀_2
  have h1' : 0 < ω'.meshCount pairS17.1 := Equiv.Perm.meshCount_pos_iff.mpr ⟨f₀⟩
  have ht_eq : rightEndpointS17 ω' h1' = t :=
    (apply_two_eq_rightEndpointS17 h1' f₀).symm.trans hg₀_2
  have hinv : ω' * Equiv.swap u t = ω := by ext x; simp [ω']
  have hcount : ω'.meshCount pairS17.1 = ω.meshCount pairS17.2 := by
    have hsw := meshCount_mul_swap_eq_of_fixed_endpoints (symBoxes_bounds 16) ω' u t
      (fun f ↦ ⟨Fin.ext (meshEmbedding_pairS17_fst_structure f).1,
        (apply_two_eq_rightEndpointS17 h1' f).trans ht_eq⟩)
      (fun g ↦ by
        have hg := meshEmbedding_pairS17_snd_structure g
        have hg2 : ω (embSnd g 2) = u :=
          (Equiv.Perm.ext_iff.mp hinv (embSnd g 2)).symm.trans (Fin.ext hg.2.1)
        exact ⟨Fin.ext hg.1, ω.injective (hg2.trans (ω.apply_symm_apply u).symm)⟩)
    rw [hinv] at hsw; exact hsw.symm
  have hzero2 : ω'.meshCount pairS17.2 = 0 :=
    (meshCount_fst_eq_zero_or_snd_eq_zero_symPair_sub2 (i := 16) (by decide) (by decide) n
      ω').resolve_left (ne_of_gt h1')
  exact ⟨h1', hcount, hzero2, ht_eq⟩

private lemma swapFunS17_involutive (n : ℕ) : Function.Involutive (swapFunS17 n) := fun ω ↦ by
  by_cases h1 : 0 < ω.meshCount pairS17.1
  · have hb := swapFunS17_branch_fst h1
    have heq_ω' := swapFunS17_of_fst h1
    have hn1 : ¬ 0 < (swapFunS17 n ω).meshCount pairS17.1 := by rw [heq_ω', hb.2.1]; omega
    have hpos2 : 0 < (swapFunS17 n ω).meshCount pairS17.2 := by rw [heq_ω', hb.1]; exact h1
    rw [swapFunS17_of_snd hn1 hpos2]
    simp only [heq_ω', hb.2.2]; ext x; simp
  · by_cases h2 : 0 < ω.meshCount pairS17.2
    · have hn : 3 ≤ n := Equiv.Perm.size_le_of_containsMesh (Equiv.Perm.meshCount_pos_iff.mp h2)
      rcases swapFunS17_branch_snd h2 with ⟨h1', _, _, ht_eq⟩
      have heq_ω' := swapFunS17_of_snd h1 h2
      have h1'' : 0 < (swapFunS17 n ω).meshCount pairS17.1 := heq_ω' ▸ h1'
      have hre : rightEndpointS17 (swapFunS17 n ω) h1'' = ω.symm ⟨0, by omega⟩ := by
        revert h1''; rw [heq_ω']; intro h1''; exact ht_eq
      calc swapFunS17 n (swapFunS17 n ω)
          = swapFunS17 n ω *
              Equiv.swap ⟨0, by omega⟩ (rightEndpointS17 (swapFunS17 n ω) h1'') :=
            swapFunS17_of_fst h1''
        _ = swapFunS17 n ω * Equiv.swap ⟨0, by omega⟩ (ω.symm ⟨0, by omega⟩) := by rw [hre]
        _ = (ω * Equiv.swap ⟨0, by omega⟩ (ω.symm ⟨0, by omega⟩)) *
              Equiv.swap ⟨0, by omega⟩ (ω.symm ⟨0, by omega⟩) :=
            congrArg (· * Equiv.swap ⟨0, by omega⟩ (ω.symm ⟨0, by omega⟩)) heq_ω'
        _ = ω := by ext x; simp
    · rw [swapFunS17_of_avoids h1 h2, swapFunS17_of_avoids h1 h2]

/-- Explicit involution on `S_n` exchanging `pairS17.1` and `pairS17.2` occurrences via the unique
shared right endpoint `t`. -/
def swapMapS17 (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  (swapFunS17_involutive n).toPerm

theorem swapMapS17_involutive (n : ℕ) : Function.Involutive (swapMapS17 n) :=
  swapFunS17_involutive n

theorem meshCount_swapMapS17_fst (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    (swapMapS17 n ω).meshCount pairS17.1 = ω.meshCount pairS17.2 := by
  change (swapFunS17 n ω).meshCount pairS17.1 = ω.meshCount pairS17.2
  by_cases h1 : 0 < ω.meshCount pairS17.1
  · have hb := swapFunS17_branch_fst h1
    have hz2 : ω.meshCount pairS17.2 = 0 :=
      (meshCount_fst_eq_zero_or_snd_eq_zero_symPair_sub2 (i := 16) (by decide) (by decide) n
        ω).resolve_left (ne_of_gt h1)
    rw [swapFunS17_of_fst h1, hb.2.1, hz2]
  · by_cases h2 : 0 < ω.meshCount pairS17.2
    · rcases swapFunS17_branch_snd h2 with ⟨_, hcount, _, _⟩
      rw [swapFunS17_of_snd h1 h2, hcount]
    · rw [swapFunS17_of_avoids h1 h2]; omega

theorem isJointEquidistributed_pairS17 : MeshPattern.IsJointEquidistributed pairS17.1 pairS17.2 :=
  (MeshPattern.isJointEquidistributed_of_involutive (fun n ω ↦ swapMapS17 n ω)
    swapMapS17_involutive meshCount_swapMapS17_fst).symm

theorem isJointEquidistributed_pairS18 : MeshPattern.IsJointEquidistributed pairS18.1 pairS18.2 :=
  sameJointDist_pairS17_pairS18.isJointEquidistributed_iff.mp isJointEquidistributed_pairS17

/-- Combined Sections 2.1–2.2 theorem: all eighteen symmetric `(123, 321)` pairs `S1`–`S18`
(`i.val < 18`) are jointly equidistributed. -/
theorem isJointEquidistributed_symPair_of_lt_18 (i : Fin 22) (hi : i.val < 18) :
    MeshPattern.IsJointEquidistributed (symPair i).1 (symPair i).2 := by
  fin_cases i
  all_goals try (dsimp only at hi; omega)
  · exact isJointEquidistributed_pairS1
  · exact isJointEquidistributed_pairS2
  · exact isJointEquidistributed_pairS3
  · exact isJointEquidistributed_pairS4
  · exact isJointEquidistributed_pairS5
  · exact isJointEquidistributed_pairS6
  · exact isJointEquidistributed_pairS7
  · exact isJointEquidistributed_pairS8
  · exact isJointEquidistributed_pairS9
  · exact isJointEquidistributed_pairS10
  · exact isJointEquidistributed_pairS11
  · exact isJointEquidistributed_pairS12
  · exact isJointEquidistributed_pairS13
  · exact isJointEquidistributed_pairS14
  · exact isJointEquidistributed_pairS15
  · exact isJointEquidistributed_pairS16
  · exact isJointEquidistributed_pairS17
  · exact isJointEquidistributed_pairS18

end Papers.arxiv_2501_00357

end
