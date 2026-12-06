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
public import Papers.arxiv_2501_00357.Insertion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minus-Antipodal `(123, 321)` Pairs `A33`–`A36`: Five-Term Recurrences and Generating Polynomials

Dihedral reductions, largest-element slot-insertion transitions, three-class recurrences,
auxiliary `H`-elimination, five-term joint recurrence, joint equidistribution, and bivariate and
univariate generating-polynomial recurrences under standard Lean axioms for the minus-antipodal
`(123, 321)` mesh pattern pairs `A33`–`A36` in Shuzhen Lv and Philip B. Zhang, *"Joint
equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings"*
(`arXiv:2501.00357v3`, `mesh_pattern_123_321-v3.tex`).

## Main declarations

- `Papers.arxiv_2501_00357.pairA33_dihedral_orbit`,
  `Papers.arxiv_2501_00357.sameJointDist_pairA33_antiPair_32_to_35`,
  `Papers.arxiv_2501_00357.sameJointDist_antiPair_32_to_35`: dihedral `cr` and `i` orbit
  connecting `pairA33`..`pairA36` (`32 ≤ i.val < 36`).
- `Papers.arxiv_2501_00357.meshCount_insertMax_fst_pairA33`,
  `Papers.arxiv_2501_00357.meshCount_insertMax_snd_pairA33`: exact slot-insertion transitions
  for `pairA33.1` and `pairA33.2`.
- `Papers.arxiv_2501_00357.a33ClassCount1`, `Papers.arxiv_2501_00357.a33ClassCount2`,
  `Papers.arxiv_2501_00357.a33ClassCount3`, `Papers.arxiv_2501_00357.a33AuxH`,
  `Papers.arxiv_2501_00357.a33ClassCount1_rec`, `Papers.arxiv_2501_00357.a33ClassCount2_rec`,
  `Papers.arxiv_2501_00357.a33ClassCount3_rec_nat`,
  `Papers.arxiv_2501_00357.intCast_jointMeshCount_antiPair_32_to_35_rec`: three-class counts,
  auxiliary `H` elimination, and five-term joint recurrence.
- `Papers.arxiv_2501_00357.isJointEquidistributed_pairA33`,
  `Papers.arxiv_2501_00357.isJointEquidistributed_antiPair_32_to_35`,
  `Papers.arxiv_2501_00357.jointPairPoly_antiPair_32_to_35_rec`,
  `Papers.arxiv_2501_00357.univarPoly_antiPair_32_to_35_rec`,
  `Papers.arxiv_2501_00357.intCast_meshCountDist_antiPair_32_to_35_rec`: joint equidistribution
  and bivariate and univariate generating-polynomial and coefficient recurrences.

## Source correspondence

Corresponds to `mesh_pattern_123_321-v3.tex` (`arXiv:2501.00357v3`, lines 1403–1474 and
1507–1510): Theorem 7, Equations (17)–(21), and the `A33`–`A36` half of Corollary 8.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-! ### 1. Dihedral orbit for minus-antipodal pairs `A33`–`A36` -/

/-- Reverse-complement maps `pairA33.1` to `pairA34.1`. -/
@[simp, grind =] theorem revComplement_fst_pairA33 : pairA33.1.revComplement = pairA34.1 :=
  MeshPattern.eq_of_pattern_eq PatternPerm.revComplement_perm123 (by decide)

/-- Reverse-complement maps `pairA33.2` to `pairA34.2`. -/
@[simp, grind =] theorem revComplement_snd_pairA33 : pairA33.2.revComplement = pairA34.2 :=
  MeshPattern.eq_of_pattern_eq PatternPerm.revComplement_perm321 (by decide)

/-- Pattern inversion maps `pairA33.1` to `pairA35.1`. -/
@[simp, grind =] theorem inv_fst_pairA33 : pairA33.1.inv = pairA35.1 :=
  MeshPattern.eq_of_pattern_eq (by decide) (by decide)

/-- Pattern inversion maps `pairA33.2` to `pairA35.2`. -/
@[simp, grind =] theorem inv_snd_pairA33 : pairA33.2.inv = pairA35.2 :=
  MeshPattern.eq_of_pattern_eq (by decide) (by decide)

/-- Reverse-complement maps `pairA35.1` to `pairA36.1`. -/
@[simp, grind =] theorem revComplement_fst_pairA35 : pairA35.1.revComplement = pairA36.1 :=
  MeshPattern.eq_of_pattern_eq PatternPerm.revComplement_perm123 (by decide)

/-- Reverse-complement maps `pairA35.2` to `pairA36.2`. -/
@[simp, grind =] theorem revComplement_snd_pairA35 : pairA35.2.revComplement = pairA36.2 :=
  MeshPattern.eq_of_pattern_eq PatternPerm.revComplement_perm321 (by decide)

/-- Combined dihedral orbit `A33 -cr-> A34` and `A33 -i-> A35 -cr-> A36` on both components. -/
theorem pairA33_dihedral_orbit :
    (pairA33.1.revComplement = pairA34.1 ∧ pairA33.2.revComplement = pairA34.2) ∧
      (pairA33.1.inv = pairA35.1 ∧ pairA33.2.inv = pairA35.2) ∧
      (pairA35.1.revComplement = pairA36.1 ∧ pairA35.2.revComplement = pairA36.2) :=
  ⟨⟨revComplement_fst_pairA33, revComplement_snd_pairA33⟩,
    ⟨inv_fst_pairA33, inv_snd_pairA33⟩,
    ⟨revComplement_fst_pairA35, revComplement_snd_pairA35⟩⟩

/-- Summary-table index permutation fixes all indices `32 ≤ i.val < 36`. -/
theorem table2Perm_eq_self_of_32_le {i : Fin 36} (hi : 32 ≤ i.val) : table2Perm i = i := by
  revert hi; fin_cases i <;> decide

/-- `table2AntiPair` agrees with `antiPair` for all `32 ≤ i.val < 36`. -/
theorem table2AntiPair_eq_antiPair_of_32_le {i : Fin 36} (hi : 32 ≤ i.val) :
    table2AntiPair i = antiPair i := by
  rw [table2AntiPair_def, table2Perm_eq_self_of_32_le hi]

/-- Pairs `pairA33` and `pairA34` share the same joint occurrence distribution. -/
theorem sameJointDist_pairA33_pairA34 :
    MeshPattern.SameJointDist pairA33.1 pairA33.2 pairA34.1 pairA34.2 :=
  revComplement_fst_pairA33 ▸ revComplement_snd_pairA33 ▸
    MeshPattern.sameJointDist_revComplement pairA33.1 pairA33.2

/-- Pairs `pairA33` and `pairA35` share the same joint occurrence distribution. -/
theorem sameJointDist_pairA33_pairA35 :
    MeshPattern.SameJointDist pairA33.1 pairA33.2 pairA35.1 pairA35.2 :=
  inv_fst_pairA33 ▸ inv_snd_pairA33 ▸ MeshPattern.sameJointDist_inv pairA33.1 pairA33.2

/-- Pairs `pairA35` and `pairA36` share the same joint occurrence distribution. -/
theorem sameJointDist_pairA35_pairA36 :
    MeshPattern.SameJointDist pairA35.1 pairA35.2 pairA36.1 pairA36.2 :=
  revComplement_fst_pairA35 ▸ revComplement_snd_pairA35 ▸
    MeshPattern.sameJointDist_revComplement pairA35.1 pairA35.2

/-- Pairs `pairA33` and `pairA36` share the same joint occurrence distribution. -/
theorem sameJointDist_pairA33_pairA36 :
    MeshPattern.SameJointDist pairA33.1 pairA33.2 pairA36.1 pairA36.2 :=
  sameJointDist_pairA33_pairA35.trans sameJointDist_pairA35_pairA36

/-- Every pair `antiPair i` (`32 ≤ i.val < 36`) has the same joint distribution as `pairA33`. -/
theorem sameJointDist_pairA33_antiPair_32_to_35 (i : Fin 36) (hi : 32 ≤ i.val) :
    MeshPattern.SameJointDist pairA33.1 pairA33.2 (antiPair i).1 (antiPair i).2 := by
  have hcases : i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by revert hi; fin_cases i <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact MeshPattern.SameJointDist.refl _ _
  · exact sameJointDist_pairA33_pairA34
  · exact sameJointDist_pairA33_pairA35
  · exact sameJointDist_pairA33_pairA36

/-- Every pair `table2AntiPair i` (`32 ≤ i.val < 36`) has the same joint distribution as
`pairA33`. -/
theorem sameJointDist_pairA33_table2AntiPair_32_to_35 (i : Fin 36) (hi : 32 ≤ i.val) :
    MeshPattern.SameJointDist pairA33.1 pairA33.2 (table2AntiPair i).1 (table2AntiPair i).2 := by
  rw [table2AntiPair_eq_antiPair_of_32_le hi]
  exact sameJointDist_pairA33_antiPair_32_to_35 i hi

/-- Any two pairs among `A33`–`A36` (`32 ≤ i.val, j.val < 36`) share the same joint
distribution. -/
theorem sameJointDist_antiPair_32_to_35 (i j : Fin 36) (hi : 32 ≤ i.val) (hj : 32 ≤ j.val) :
    MeshPattern.SameJointDist (antiPair i).1 (antiPair i).2 (antiPair j).1 (antiPair j).2 :=
  (sameJointDist_pairA33_antiPair_32_to_35 i hi).symm.trans
    (sameJointDist_pairA33_antiPair_32_to_35 j hj)

/-- Any two pairs among `table2AntiPair i` (`32 ≤ i.val, j.val < 36`) share the same joint
distribution. -/
theorem sameJointDist_table2AntiPair_32_to_35 (i j : Fin 36) (hi : 32 ≤ i.val)
    (hj : 32 ≤ j.val) :
    MeshPattern.SameJointDist (table2AntiPair i).1 (table2AntiPair i).2
      (table2AntiPair j).1 (table2AntiPair j).2 := by
  rw [table2AntiPair_eq_antiPair_of_32_le hi, table2AntiPair_eq_antiPair_of_32_le hj]
  exact sameJointDist_antiPair_32_to_35 i j hi hj

/-! ### 2. Exact `insertMax` transitions for `pairA33.1` and `pairA33.2` -/

private abbrev idx0 {p : MeshPattern} (h : p.pattern.size = 3) : Fin p.pattern.size :=
  ⟨0, by omega⟩

private abbrev idx1 {p : MeshPattern} (h : p.pattern.size = 3) : Fin p.pattern.size :=
  ⟨1, by omega⟩

private abbrev idx2 {p : MeshPattern} (h : p.pattern.size = 3) : Fin p.pattern.size :=
  ⟨2, by omega⟩

private lemma idx_cases {p : MeshPattern} (h : p.pattern.size = 3) (t : Fin p.pattern.size) :
    t = idx0 h ∨ t = idx1 h ∨ t = idx2 h := by
  rcases t with ⟨v, hv⟩; simp only [Fin.ext_iff, idx0, idx1, idx2]; omega

private lemma top_row_unshaded_fst_pairA33 :
    ∀ x : Fin (pairA33.1.pattern.size + 1),
      (x, Fin.last pairA33.1.pattern.size) ∉ pairA33.1.shaded := by decide

private lemma top_row_unshaded_snd_pairA33 :
    ∀ x : Fin (pairA33.2.pattern.size + 1),
      (x, Fin.last pairA33.2.pattern.size) ∉ pairA33.2.shaded := by decide

private abbrev IsA33Pat (p : MeshPattern) : Prop :=
  p.pattern.size = 3 ∧
    (∀ x y : Fin (p.pattern.size + 1), x.val = 1 → y.val < 3 → (x, y) ∈ p.shaded) ∧
    (∀ x y : Fin (p.pattern.size + 1), x.val = 3 → y.val < 3 → (x, y) ∈ p.shaded) ∧
    (∀ x y : Fin (p.pattern.size + 1), y.val = 2 → (x, y) ∈ p.shaded) ∧
    ∀ x y : Fin (p.pattern.size + 1), (x.val = 0 ∨ x.val = 2) → y.val ≤ 1 →
      (x, y) ∉ p.shaded

private lemma isA33Pat_fst : IsA33Pat pairA33.1 :=
  ⟨rfl, by decide, by decide, by decide, by decide⟩

private lemma isA33Pat_snd : IsA33Pat pairA33.2 :=
  ⟨rfl, by decide, by decide, by decide, by decide⟩

private lemma new_occ_coords_of_isA33Pat {m : ℕ} {p : MeshPattern} (hR : IsA33Pat p)
    {s : Fin (m + 2)} {π' : Equiv.Perm (Fin (m + 1))}
    (f : Equiv.Perm.MeshEmbedding p (insertMax s π')) (hs : s ∈ f.img) :
    (f (idx1 hR.1)).val = (f (idx0 hR.1)).val + 1 ∧
      f (idx2 hR.1) = Fin.last (m + 1) ∧
      s.succAbove (maxPos π') ∈ f.img := by
  rcases hR with ⟨hsz, hcol1, hcol3, hrow2, _⟩
  have h01 : f (idx0 hsz) < f (idx1 hsz) :=
    f.strictMono (Fin.lt_def.mpr (by dsimp [idx0, idx1]; omega))
  have h12 : f (idx1 hsz) < f (idx2 hsz) :=
    f.strictMono (Fin.lt_def.mpr (by dsimp [idx1, idx2]; omega))
  have hs_range : s ∈ Set.range f.toOrderEmbedding := Equiv.Perm.MeshEmbedding.mem_img.mp hs
  have hadj : (f (idx1 hsz)).val = (f (idx0 hsz)).val + 1 := by
    by_contra hne
    have hlt_val : (f (idx0 hsz)).val + 1 < (f (idx1 hsz)).val := by
      have := Fin.lt_def.mp h01; omega
    let q : Fin (m + 2) := ⟨(f (idx0 hsz)).val + 1, lt_trans hlt_val (f (idx1 hsz)).isLt⟩
    have hq_not : q ∉ f.img := fun hmem ↦ by
      rcases Equiv.Perm.MeshEmbedding.mem_img.mp hmem with ⟨t, ht⟩
      rcases idx_cases hsz t with rfl | rfl | rfl
      · have : (f (idx0 hsz)).val = q.val := congrArg Fin.val ht; dsimp [q] at this; omega
      · have : (f (idx1 hsz)).val = q.val := congrArg Fin.val ht; dsimp [q] at this; omega
      · have hq2 : (f (idx2 hsz)).val = q.val := congrArg Fin.val ht
        have := Fin.lt_def.mp h12; dsimp [q] at hq2; omega
    have hx : (Equiv.Perm.meshBoxX f.toOrderEmbedding q).val = 1 := by
      have hx_eq : Equiv.Perm.meshBoxX f.toOrderEmbedding q = ⟨1, by omega⟩ := by
        rw [Equiv.Perm.meshBoxX_eq_iff]
        refine ⟨fun ⟨t, ht⟩ ht1 ↦ ?_, fun ⟨t, ht⟩ ht1 ↦ ?_⟩
        · obtain rfl : t = 0 := by dsimp at ht1; omega
          exact Fin.lt_def.mpr (Nat.lt_succ_self (f (idx0 hsz)).val)
        · have ht12 : t = 1 ∨ t = 2 := by dsimp at ht1; omega
          rcases ht12 with rfl | rfl
          · exact le_of_lt (Fin.lt_def.mpr hlt_val)
          · exact le_of_lt ((Fin.lt_def.mpr hlt_val).trans h12)
      exact congrArg Fin.val hx_eq
    have hy : (Equiv.Perm.meshBoxY f.toOrderEmbedding (insertMax s π') q).val < 3 := by
      have hlt := Fin.lt_def.mp (meshBoxY_lt_last_of_mem_range π' hs_range q)
      rw [Fin.val_last] at hlt; omega
    have hav := f.meshBox_notMem_shaded hq_not
    rw [Equiv.Perm.meshBox_def] at hav; exact hav (hcol1 _ _ hx hy)
  have hlast : f (idx2 hsz) = Fin.last (m + 1) := by
    by_contra hne
    have hlt_last : f (idx2 hsz) < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last _) hne
    have hq_not : Fin.last (m + 1) ∉ f.img := fun hmem ↦ by
      rcases Equiv.Perm.MeshEmbedding.mem_img.mp hmem with ⟨t, ht⟩
      rcases idx_cases hsz t with rfl | rfl | rfl
      · exact ne_of_lt (h01.trans (h12.trans hlt_last)) ht
      · exact ne_of_lt (h12.trans hlt_last) ht
      · exact hne ht
    have hx : (Equiv.Perm.meshBoxX f.toOrderEmbedding (Fin.last (m + 1))).val = 3 := by
      have hx_eq : Equiv.Perm.meshBoxX f.toOrderEmbedding (Fin.last (m + 1)) = ⟨3, by omega⟩ := by
        rw [Equiv.Perm.meshBoxX_eq_iff]
        refine ⟨fun t _ ↦ ?_, fun ⟨t, ht⟩ ht3 ↦ by dsimp at ht3; omega⟩
        rcases idx_cases hsz t with rfl | rfl | rfl
        · exact h01.trans (h12.trans hlt_last)
        · exact h12.trans hlt_last
        · exact hlt_last
      exact congrArg Fin.val hx_eq
    have hy : (Equiv.Perm.meshBoxY f.toOrderEmbedding (insertMax s π')
        (Fin.last (m + 1))).val < 3 := by
      have hlt := Fin.lt_def.mp (meshBoxY_lt_last_of_mem_range π' hs_range (Fin.last (m + 1)))
      rw [Fin.val_last] at hlt; omega
    have hav := f.meshBox_notMem_shaded hq_not
    rw [Equiv.Perm.meshBox_def] at hav; exact hav (hcol3 _ _ hx hy)
  have hmax_mem : s.succAbove (maxPos π') ∈ f.img := by
    by_contra hq_not
    rcases hs_range with ⟨ts, hts⟩
    have hval_q : insertMax s π' (s.succAbove (maxPos π')) = (Fin.last m).castSucc := by
      rw [insertMax_succAbove, apply_maxPos]
    have hfilter : (Finset.univ.filter fun u : Fin p.pattern.size ↦
        insertMax s π' (f u) < insertMax s π' (s.succAbove (maxPos π'))) =
        Finset.univ.erase ts := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      refine ⟨fun hlt ↦ ⟨fun hu ↦ ?_, trivial⟩, fun ⟨hne, _⟩ ↦ ?_⟩
      · rw [hu, show f ts = s from hts, insertMax_self, hval_q] at hlt
        exact not_lt_of_ge (Fin.le_last _) hlt
      · have hfu_ne_s : f u ≠ s := fun h ↦ hne (f.injective (h.trans hts.symm))
        have hfu_ne_q : f u ≠ s.succAbove (maxPos π') := fun h ↦
          hq_not (Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨u, h⟩)
        have hlt_s : insertMax s π' (f u) < Fin.last (m + 1) := by
          rw [← insertMax_self s π']; exact (insertMax_lt_self_iff π').mpr hfu_ne_s
        have hne_val : insertMax s π' (f u) ≠ (Fin.last m).castSucc := by
          rw [← hval_q]; exact (insertMax s π').injective.ne hfu_ne_q
        rw [hval_q]
        have h1 : (insertMax s π' (f u)).val < m + 1 := Fin.lt_def.mp hlt_s
        have h2 : (insertMax s π' (f u)).val ≠ m := Fin.val_ne_of_ne hne_val
        exact Fin.lt_def.mpr (by change (insertMax s π' (f u)).val < m; omega)
    have hy : (Equiv.Perm.meshBoxY f.toOrderEmbedding (insertMax s π')
        (s.succAbove (maxPos π'))).val = 2 := by
      rw [Equiv.Perm.val_meshBoxY]
      simp_rw [Equiv.Perm.MeshEmbedding.coe_toOrderEmbedding]
      rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ ts), Finset.card_fin, hsz]
    have hav := f.meshBox_notMem_shaded hq_not
    rw [Equiv.Perm.meshBox_def] at hav; exact hav (hrow2 _ _ hy)
  exact ⟨hadj, hlast, hmax_mem⟩

private lemma avoids_shaded_of_adj_and_top_two {m : ℕ} {p : MeshPattern} (hR : IsA33Pat p)
    {s : Fin (m + 2)} {π' : Equiv.Perm (Fin (m + 1))} (e : Fin p.pattern.size ↪o Fin (m + 2))
    (hadj : (e (idx1 hR.1)).val = (e (idx0 hR.1)).val + 1)
    (hlast : e (idx2 hR.1) = Fin.last (m + 1))
    (htop2 : ∃ a b : Fin p.pattern.size, a ≠ b ∧
      insertMax s π' (e a) = Fin.last (m + 1) ∧
      insertMax s π' (e b) = (Fin.last m).castSucc) :
    ∀ q : Fin (m + 2), q ∉ Finset.univ.map e.toEmbedding →
      Equiv.Perm.meshBox e (insertMax s π') q ∉ p.shaded := by
  rcases hR with ⟨hsz, _, _, _, hunsh⟩
  rcases htop2 with ⟨a, b, hab, ha_val, hb_val⟩
  intro q hq
  have hq_ne : ∀ u : Fin p.pattern.size, q ≠ e u := fun u h ↦
    hq (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, h.symm⟩)
  have hx02 : (Equiv.Perm.meshBoxX e q).val = 0 ∨ (Equiv.Perm.meshBoxX e q).val = 2 := by
    have hlt4 : (Equiv.Perm.meshBoxX e q).val < 4 := by
      have := (Equiv.Perm.meshBoxX e q).isLt; omega
    have hx_ne1 : (Equiv.Perm.meshBoxX e q).val ≠ 1 := fun h1 ↦ by
      have h0 : e (idx0 hsz) < q :=
        (Equiv.Perm.lt_iff_val_lt_meshBoxX e q (idx0 hsz)).mpr
          (by change 0 < (Equiv.Perm.meshBoxX e q).val; omega)
      have h1' : q ≤ e (idx1 hsz) := not_lt.mp fun hlt ↦ by
        have := (Equiv.Perm.lt_iff_val_lt_meshBoxX e q (idx1 hsz)).mp hlt
        change 1 < (Equiv.Perm.meshBoxX e q).val at this; omega
      have hlt_q : q < e (idx1 hsz) := lt_of_le_of_ne h1' (hq_ne _)
      have := Fin.lt_def.mp h0; have := Fin.lt_def.mp hlt_q; omega
    have hx_ne3 : (Equiv.Perm.meshBoxX e q).val ≠ 3 := fun h3 ↦ by
      have h2 : e (idx2 hsz) < q :=
        (Equiv.Perm.lt_iff_val_lt_meshBoxX e q (idx2 hsz)).mpr
          (by change 2 < (Equiv.Perm.meshBoxX e q).val; omega)
      rw [hlast] at h2; exact not_lt_of_ge (Fin.le_last q) h2
    omega
  have hy_le1 : (Equiv.Perm.meshBoxY e (insertMax s π') q).val ≤ 1 := by
    rw [Equiv.Perm.val_meshBoxY]
    have hnot_a : a ∉ Finset.univ.filter
        (fun u : Fin p.pattern.size ↦ insertMax s π' (e u) < insertMax s π' q) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha_val]
      exact not_lt_of_ge (Fin.le_last _)
    have hnot_b : b ∉ Finset.univ.filter
        (fun u : Fin p.pattern.size ↦ insertMax s π' (e u) < insertMax s π' q) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb_val]; intro hlt
      have hne_a : insertMax s π' q ≠ Fin.last (m + 1) := by
        rw [← ha_val]; exact (insertMax s π').injective.ne (hq_ne a)
      have := Fin.lt_def.mp hlt; have := Fin.val_ne_of_ne hne_a
      have := (insertMax s π' q).isLt; simp only [Fin.val_castSucc, Fin.val_last] at *; omega
    have hsub : (Finset.univ.filter fun u : Fin p.pattern.size ↦
        insertMax s π' (e u) < insertMax s π' q) ⊆ (Finset.univ.erase a).erase b := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnot_b (h ▸ hu),
        Finset.mem_erase.mpr ⟨fun h ↦ hnot_a (h ▸ hu), Finset.mem_univ u⟩⟩
    have hcard : ((Finset.univ.erase a).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin, hsz]
    exact (Finset.card_le_card hsub).trans_eq hcard
  rw [Equiv.Perm.meshBox_def]; exact hunsh _ _ hx02 hy_le1

/-- Exact `insertMax` transition for `pairA33.1`: inserting the new maximum at slot `s` creates a
new occurrence of `pairA33.1` (`+ 1`) if and only if `s = Fin.last (m + 1)` and `maxPos π' ≠ 0`,
and otherwise leaves the occurrence count unchanged. -/
theorem meshCount_insertMax_fst_pairA33 {m : ℕ} (s : Fin (m + 2))
    (π' : Equiv.Perm (Fin (m + 1))) :
    (insertMax s π').meshCount pairA33.1 =
      π'.meshCount pairA33.1 + if s = Fin.last (m + 1) ∧ maxPos π' ≠ 0 then 1 else 0 := by
  have huniq_coords : ∀ f : Equiv.Perm.MeshEmbedding pairA33.1 (insertMax s π'), s ∈ f.img →
      (s = Fin.last (m + 1) ∧ maxPos π' ≠ 0) ∧
        (f (idx0 isA33Pat_fst.1)).val = (maxPos π').val - 1 ∧
        f (idx1 isA33Pat_fst.1) = (maxPos π').castSucc ∧
        f (idx2 isA33Pat_fst.1) = Fin.last (m + 1) := fun f hs ↦ by
    have hf2_s : f (idx2 isA33Pat_fst.1) = s :=
      meshEmbedding_apply_two_of_mem_img_perm123 rfl f hs
    rcases new_occ_coords_of_isA33Pat isA33Pat_fst f hs with ⟨hadj, hf2_last, hmax_mem⟩
    have hs_last : s = Fin.last (m + 1) := hf2_s.symm.trans hf2_last
    subst hs_last
    have hsucc : (Fin.last (m + 1)).succAbove (maxPos π') = (maxPos π').castSucc := by
      simp
    rw [hsucc] at hmax_mem
    rcases Equiv.Perm.MeshEmbedding.mem_img.mp hmax_mem with ⟨t, ht⟩
    have ht1 : t = idx1 isA33Pat_fst.1 := by
      rcases idx_cases isA33Pat_fst.1 t with rfl | rfl | rfl
      · exfalso
        have hlt : insertMax (Fin.last (m + 1)) π' (f (idx0 isA33Pat_fst.1)) <
            insertMax (Fin.last (m + 1)) π' (f (idx1 isA33Pat_fst.1)) :=
          (f.apply_lt_iff (idx0 isA33Pat_fst.1) (idx1 isA33Pat_fst.1)).mpr (by decide)
        have hf1_lt : f (idx1 isA33Pat_fst.1) < Fin.last (m + 1) :=
          lt_of_lt_of_eq (f.strictMono (Fin.lt_def.mpr (by decide : 1 < 2))) hf2_last
        obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin (m + 1), j₁.castSucc = f (idx1 isA33Pat_fst.1) :=
          ⟨⟨(f (idx1 isA33Pat_fst.1)).val, Fin.lt_def.mp hf1_lt⟩, Fin.ext rfl⟩
        rw [ht, insertMax_last_castSucc, apply_maxPos, ← hj₁, insertMax_last_castSucc,
          Fin.castSucc_lt_castSucc_iff] at hlt
        exact not_lt_of_ge (Fin.le_last (π' j₁)) hlt
      · rfl
      · exact absurd (hf2_last.symm.trans ht) (Fin.castSucc_ne_last _).symm
    subst ht1
    have hmp_ne : maxPos π' ≠ 0 := fun h0 ↦ by
      rw [h0] at ht
      have : (f (idx1 isA33Pat_fst.1)).val = 0 := congrArg Fin.val ht; omega
    have hf0_val : (f (idx0 isA33Pat_fst.1)).val = (maxPos π').val - 1 := by
      have : (f (idx1 isA33Pat_fst.1)).val = (maxPos π').val := congrArg Fin.val ht; omega
    exact ⟨⟨rfl, hmp_ne⟩, hf0_val, ht, hf2_last⟩
  split_ifs with hc
  · rcases hc with ⟨rfl, hmp_ne⟩
    refine meshCount_insertMax_eq_succ_of_top_row_unshaded_of_existsUnique
      top_row_unshaded_fst_pairA33 (Fin.last (m + 1)) π' ?_
    have hmp_pos : 0 < (maxPos π').val := Nat.pos_of_ne_zero fun h ↦ hmp_ne (Fin.ext h)
    let j₀ : Fin (m + 1) := ⟨(maxPos π').val - 1, by have := (maxPos π').isLt; omega⟩
    let e₀ : Fin pairA33.1.pattern.size ↪o Fin (m + 2) :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ if t.val = 0 then j₀.castSucc else if t.val = 1 then (maxPos π').castSucc
          else Fin.last (m + 1))
        fun a b hab ↦ by
          dsimp only
          rcases idx_cases isA33Pat_fst.1 a with rfl | rfl | rfl <;>
            rcases idx_cases isA33Pat_fst.1 b with rfl | rfl | rfl <;>
            try exact absurd (Fin.lt_def.mp hab) (by decide)
          · exact Fin.lt_def.mpr (by dsimp [j₀]; omega)
          · exact Fin.castSucc_lt_last j₀
          · exact Fin.castSucc_lt_last (maxPos π')
    have hj₀_ne : j₀ ≠ maxPos π' := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j₀] at this; omega
    have hmono_val : StrictMono fun t ↦ insertMax (Fin.last (m + 1)) π' (e₀ t) :=
      fun a b hab ↦ by
        rcases idx_cases isA33Pat_fst.1 a with rfl | rfl | rfl <;>
          rcases idx_cases isA33Pat_fst.1 b with rfl | rfl | rfl <;>
          try exact absurd (Fin.lt_def.mp hab) (by decide)
        · change insertMax (Fin.last (m + 1)) π' j₀.castSucc <
            insertMax (Fin.last (m + 1)) π' (maxPos π').castSucc
          rw [insertMax_last_castSucc, insertMax_last_castSucc, Fin.castSucc_lt_castSucc_iff,
            apply_maxPos]
          exact apply_lt_last_of_ne_maxPos hj₀_ne
        · change insertMax (Fin.last (m + 1)) π' j₀.castSucc <
            insertMax (Fin.last (m + 1)) π' (Fin.last (m + 1))
          rw [insertMax_lt_self_iff]; exact Fin.castSucc_ne_last j₀
        · change insertMax (Fin.last (m + 1)) π' (maxPos π').castSucc <
            insertMax (Fin.last (m + 1)) π' (Fin.last (m + 1))
          rw [insertMax_lt_self_iff]; exact Fin.castSucc_ne_last (maxPos π')
    have hiso : IsOrderIsomorphic
        (fun t ↦ insertMax (Fin.last (m + 1)) π' (e₀ t)) pairA33.1.pattern.perm :=
      fun a b ↦ hmono_val.lt_iff_lt.trans Iff.rfl
    have hav : ∀ q : Fin (m + 2), q ∉ Finset.univ.map e₀.toEmbedding →
        Equiv.Perm.meshBox e₀ (insertMax (Fin.last (m + 1)) π') q ∉ pairA33.1.shaded :=
      avoids_shaded_of_adj_and_top_two isA33Pat_fst e₀
        (by change (maxPos π').val = j₀.val + 1; dsimp [j₀]; omega) rfl
        ⟨idx2 isA33Pat_fst.1, idx1 isA33Pat_fst.1, by decide, insertMax_self _ π', by
          change insertMax (Fin.last (m + 1)) π' (maxPos π').castSucc = (Fin.last m).castSucc
          rw [insertMax_last_castSucc, apply_maxPos]⟩
    let f₀ : Equiv.Perm.MeshEmbedding pairA33.1 (insertMax (Fin.last (m + 1)) π') :=
      ⟨e₀, hiso, hav⟩
    refine ⟨f₀, Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨idx2 isA33Pat_fst.1, rfl⟩, fun f hf ↦ ?_⟩
    rcases huniq_coords f hf with ⟨_, hf0, hf1, hf2⟩
    ext t; rcases idx_cases isA33Pat_fst.1 t with rfl | rfl | rfl
    · exact hf0
    · exact congrArg Fin.val hf1
    · exact congrArg Fin.val hf2
  · rw [add_zero]
    exact meshCount_insertMax_eq_of_top_row_unshaded_of_forall_notMem
      top_row_unshaded_fst_pairA33 s π' fun f hf ↦ hc (huniq_coords f hf).1

/-- Exact `insertMax` transition for `pairA33.2`: inserting the new maximum at slot `s` creates a
new occurrence of `pairA33.2` (`+ 1`) if and only if `s = (maxPos π').castSucc` and
`maxPos π' ≠ Fin.last m`, and otherwise leaves the occurrence count unchanged. -/
theorem meshCount_insertMax_snd_pairA33 {m : ℕ} (s : Fin (m + 2))
    (π' : Equiv.Perm (Fin (m + 1))) :
    (insertMax s π').meshCount pairA33.2 =
      π'.meshCount pairA33.2 +
        if s = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0 := by
  have huniq_coords : ∀ f : Equiv.Perm.MeshEmbedding pairA33.2 (insertMax s π'), s ∈ f.img →
      (s = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m) ∧
        f (idx0 isA33Pat_snd.1) = (maxPos π').castSucc ∧
        f (idx1 isA33Pat_snd.1) = (maxPos π').succ ∧
        f (idx2 isA33Pat_snd.1) = Fin.last (m + 1) := fun f hs ↦ by
    have hf0_s : f (idx0 isA33Pat_snd.1) = s :=
      meshEmbedding_apply_zero_of_mem_img_perm321 rfl f hs
    rcases new_occ_coords_of_isA33Pat isA33Pat_snd f hs with ⟨hadj, hf2_last, hmax_mem⟩
    rcases Equiv.Perm.MeshEmbedding.mem_img.mp hmax_mem with ⟨t, ht⟩
    have ht1 : t = idx1 isA33Pat_snd.1 := by
      rcases idx_cases isA33Pat_snd.1 t with rfl | rfl | rfl
      · exact absurd (hf0_s.symm.trans ht).symm (Fin.succAbove_ne s (maxPos π'))
      · rfl
      · exfalso
        have hlt : insertMax s π' (f (idx2 isA33Pat_snd.1)) <
            insertMax s π' (f (idx1 isA33Pat_snd.1)) :=
          (f.apply_lt_iff (idx2 isA33Pat_snd.1) (idx1 isA33Pat_snd.1)).mpr (by decide)
        have hf1_ne : f (idx1 isA33Pat_snd.1) ≠ s := fun h ↦
          absurd (f.injective (h.trans hf0_s.symm)) (by decide)
        have hf1_lt_s : insertMax s π' (f (idx1 isA33Pat_snd.1)) < Fin.last (m + 1) := by
          rw [← insertMax_self s π']; exact (insertMax_lt_self_iff π').mpr hf1_ne
        rw [ht, insertMax_succAbove, apply_maxPos] at hlt
        have hf1_ne_q : insertMax s π' (f (idx1 isA33Pat_snd.1)) ≠ (Fin.last m).castSucc := by
          rw [← apply_maxPos π', ← insertMax_succAbove s π' (maxPos π'), ← ht]
          exact (insertMax s π').injective.ne (f.injective.ne (by decide))
        have := Fin.lt_def.mp hlt; have := Fin.lt_def.mp hf1_lt_s
        have := Fin.val_ne_of_ne hf1_ne_q
        simp only [Fin.val_castSucc, Fin.val_last] at *; omega
    subst ht1
    have hs_lt_f1 : s < s.succAbove (maxPos π') :=
      lt_of_eq_of_lt hf0_s.symm
        (lt_of_lt_of_eq (f.strictMono (Fin.lt_def.mpr (by decide : 0 < 1))) ht)
    have hs_le : s ≤ (maxPos π').castSucc := not_lt.mp fun hlt ↦ by
      rw [Fin.succAbove_of_castSucc_lt s (maxPos π') hlt] at hs_lt_f1
      exact lt_asymm hlt hs_lt_f1
    rw [Fin.succAbove_of_le_castSucc s (maxPos π') hs_le] at ht
    have hs_eq : s = (maxPos π').castSucc := by
      apply Fin.ext
      have h1_val : (f (idx1 isA33Pat_snd.1)).val = (maxPos π').val + 1 := congrArg Fin.val ht
      have h0_val : (f (idx0 isA33Pat_snd.1)).val = s.val := congrArg Fin.val hf0_s
      dsimp; omega
    have hmp_ne : maxPos π' ≠ Fin.last m := fun hlast_mp ↦ by
      have hf1_lt2 : f (idx1 isA33Pat_snd.1) < f (idx2 isA33Pat_snd.1) :=
        f.strictMono (Fin.lt_def.mpr (by decide : 1 < 2))
      rw [ht, hlast_mp, Fin.succ_last, hf2_last] at hf1_lt2
      exact lt_irrefl _ hf1_lt2
    exact ⟨⟨hs_eq, hmp_ne⟩, hf0_s.trans hs_eq, ht, hf2_last⟩
  split_ifs with hc
  · rcases hc with ⟨rfl, hmp_ne⟩
    refine meshCount_insertMax_eq_succ_of_top_row_unshaded_of_existsUnique
      top_row_unshaded_snd_pairA33 (maxPos π').castSucc π' ?_
    have hmp_lt : (maxPos π').val < m :=
      Fin.lt_def.mp (lt_of_le_of_ne (Fin.le_last _) hmp_ne)
    let e₀ : Fin pairA33.2.pattern.size ↪o Fin (m + 2) :=
      OrderEmbedding.ofStrictMono
        (fun t ↦ if t.val = 0 then (maxPos π').castSucc else if t.val = 1 then (maxPos π').succ
          else Fin.last (m + 1))
        fun a b hab ↦ by
          dsimp only
          rcases idx_cases isA33Pat_snd.1 a with rfl | rfl | rfl <;>
            rcases idx_cases isA33Pat_snd.1 b with rfl | rfl | rfl <;>
            try exact absurd (Fin.lt_def.mp hab) (by decide)
          · exact Fin.lt_def.mpr (Nat.lt_succ_self _)
          · exact Fin.castSucc_lt_last (maxPos π')
          · exact Fin.lt_def.mpr (by dsimp; omega)
    have hsucc_mp : ((maxPos π').castSucc).succAbove (maxPos π') = (maxPos π').succ :=
      Fin.succAbove_of_le_castSucc _ _ le_rfl
    have hsucc_last : ((maxPos π').castSucc).succAbove (Fin.last m) = Fin.last (m + 1) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)),
        Fin.succ_last]
    have hanti_val : StrictAnti fun t ↦ insertMax (maxPos π').castSucc π' (e₀ t) :=
      fun a b hab ↦ by
        rcases idx_cases isA33Pat_snd.1 a with rfl | rfl | rfl <;>
          rcases idx_cases isA33Pat_snd.1 b with rfl | rfl | rfl <;>
          try exact absurd (Fin.lt_def.mp hab) (by decide)
        · change insertMax (maxPos π').castSucc π' (maxPos π').succ <
            insertMax (maxPos π').castSucc π' (maxPos π').castSucc
          rw [insertMax_lt_self_iff]; exact (Fin.lt_def.mpr (Nat.lt_succ_self _)).ne'
        · change insertMax (maxPos π').castSucc π' (Fin.last (m + 1)) <
            insertMax (maxPos π').castSucc π' (maxPos π').castSucc
          rw [insertMax_lt_self_iff]; exact (Fin.castSucc_ne_last _).symm
        · change insertMax (maxPos π').castSucc π' (Fin.last (m + 1)) <
            insertMax (maxPos π').castSucc π' (maxPos π').succ
          rw [← hsucc_last, ← hsucc_mp, insertMax_succAbove, insertMax_succAbove,
            Fin.castSucc_lt_castSucc_iff, apply_maxPos]
          exact apply_lt_last_of_ne_maxPos hmp_ne.symm
    have hiso : IsOrderIsomorphic
        (fun t ↦ insertMax (maxPos π').castSucc π' (e₀ t)) pairA33.2.pattern.perm :=
      fun a b ↦ hanti_val.lt_iff_gt.trans (by
        change b < a ↔ Fin.revPerm a < Fin.revPerm b
        rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev])
    have hav : ∀ q : Fin (m + 2), q ∉ Finset.univ.map e₀.toEmbedding →
        Equiv.Perm.meshBox e₀ (insertMax (maxPos π').castSucc π') q ∉ pairA33.2.shaded :=
      avoids_shaded_of_adj_and_top_two isA33Pat_snd e₀ rfl rfl
        ⟨idx0 isA33Pat_snd.1, idx1 isA33Pat_snd.1, by decide, insertMax_self _ π', by
          change insertMax (maxPos π').castSucc π' (maxPos π').succ = (Fin.last m).castSucc
          rw [← hsucc_mp, insertMax_succAbove, apply_maxPos]⟩
    let f₀ : Equiv.Perm.MeshEmbedding pairA33.2 (insertMax (maxPos π').castSucc π') :=
      ⟨e₀, hiso, hav⟩
    refine ⟨f₀, Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨idx0 isA33Pat_snd.1, rfl⟩, fun f hf ↦ ?_⟩
    rcases huniq_coords f hf with ⟨_, hf0, hf1, hf2⟩
    ext t; rcases idx_cases isA33Pat_snd.1 t with rfl | rfl | rfl
    · exact congrArg Fin.val hf0
    · exact congrArg Fin.val hf1
    · exact congrArg Fin.val hf2
  · rw [add_zero]
    exact meshCount_insertMax_eq_of_top_row_unshaded_of_forall_notMem
      top_row_unshaded_snd_pairA33 s π' fun f hf ↦ hc (huniq_coords f hf).1

/-! ### 3. Three-class decomposition, auxiliary `H`, and five-term joint recurrence -/

/-- Number `T^{(1)}_{n,k,ℓ}` of permutations `ω ∈ S_n` with `ω 0 = n - 1` and `(k, ℓ)`
occurrences of `pairA33`. -/
def a33ClassCount1 (n k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ hn : 0 < n, ω ⟨0, hn⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
      ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card

/-- Number `T^{(2)}_{n,k,ℓ}` of permutations `ω ∈ S_n` with `ω (n - 1) = n - 1` and `(k, ℓ)`
occurrences of `pairA33`. -/
def a33ClassCount2 (n k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ hn : 0 < n,
      ω ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
      ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card

/-- Number `T^{(3)}_{n,k,ℓ}` of permutations `ω ∈ S_n` whose maximum `n - 1` lies at an interior
index `0 < i < n - 1` and which have `(k, ℓ)` occurrences of `pairA33`. -/
def a33ClassCount3 (n k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ hn : 0 < n,
      ∃ i : Fin n, i.val ≠ 0 ∧ i.val ≠ n - 1 ∧ ω i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
      ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card

theorem a33ClassCount1_def (n k ℓ : ℕ) : a33ClassCount1 n k ℓ =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ hn : 0 < n, ω ⟨0, hn⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
        ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card := by rfl

theorem a33ClassCount2_def (n k ℓ : ℕ) : a33ClassCount2 n k ℓ =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ hn : 0 < n,
        ω ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
        ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card := by rfl

theorem a33ClassCount3_def (n k ℓ : ℕ) : a33ClassCount3 n k ℓ =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ hn : 0 < n,
        ∃ i : Fin n, i.val ≠ 0 ∧ i.val ≠ n - 1 ∧ ω i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
        ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card := by rfl

private lemma a33ClassCount1_succ_eq (m k ℓ : ℕ) :
    a33ClassCount1 (m + 1) k ℓ =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
        maxPos ω = 0 ∧ ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card := by
  rw [a33ClassCount1_def]
  refine congrArg Finset.card (Finset.filter_congr fun ω _ ↦ and_congr_left fun _ ↦ ?_)
  rw [maxPos_eq_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Nat.succ_pos m, h⟩⟩

private lemma a33ClassCount2_succ_eq (m k ℓ : ℕ) :
    a33ClassCount2 (m + 1) k ℓ =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
        maxPos ω = Fin.last m ∧ ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card := by
  rw [a33ClassCount2_def]
  refine congrArg Finset.card (Finset.filter_congr fun ω _ ↦ and_congr_left fun _ ↦ ?_)
  rw [maxPos_eq_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Nat.succ_pos m, h⟩⟩

private lemma a33ClassCount3_succ_eq (m k ℓ : ℕ) :
    a33ClassCount3 (m + 1) k ℓ =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
        (maxPos ω ≠ 0 ∧ maxPos ω ≠ Fin.last m) ∧
          ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ).card := by
  rw [a33ClassCount3_def]
  refine congrArg Finset.card (Finset.filter_congr fun ω _ ↦ and_congr_left fun _ ↦ ?_)
  refine ⟨fun ⟨_, i, hi0, him, hωi⟩ ↦ ?_, fun ⟨h0, hm⟩ ↦ ?_⟩
  · have hmp : maxPos ω = i := maxPos_eq_iff.mpr hωi
    exact ⟨hmp ▸ fun h ↦ hi0 (congrArg Fin.val h), hmp ▸ fun h ↦ him (congrArg Fin.val h)⟩
  · exact ⟨Nat.succ_pos m, maxPos ω, fun h ↦ h0 (Fin.ext h), fun h ↦ hm (Fin.ext h),
      apply_maxPos ω⟩

private lemma card_filter_split_maxPos {m : ℕ} (hm : 1 ≤ m)
    (Q : Equiv.Perm (Fin (m + 1)) → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card =
      (Finset.univ.filter fun ω ↦ maxPos ω = 0 ∧ Q ω).card +
        (Finset.univ.filter fun ω ↦ maxPos ω = Fin.last m ∧ Q ω).card +
        (Finset.univ.filter fun ω ↦ (maxPos ω ≠ 0 ∧ maxPos ω ≠ Fin.last m) ∧ Q ω).card := by
  let S := Finset.univ.filter Q
  let S' := S.filter fun ω ↦ ¬ maxPos ω = 0
  have h1 : (S.filter fun ω ↦ maxPos ω = 0).card + S'.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun ω ↦ maxPos ω = 0)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := S') (fun ω : Equiv.Perm (Fin (m + 1)) ↦ maxPos ω = Fin.last m)
  have h0_ne_last : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have heq1 : S.filter (fun ω ↦ maxPos ω = 0) =
      Finset.univ.filter (fun ω ↦ maxPos ω = 0 ∧ Q ω) := by
    ext ω; simp [S, and_comm]
  have heq2 : S'.filter (fun ω ↦ maxPos ω = Fin.last m) =
      Finset.univ.filter (fun ω ↦ maxPos ω = Fin.last m ∧ Q ω) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S', S]
    exact ⟨fun ⟨⟨hq, _⟩, hl⟩ ↦ ⟨hl, hq⟩, fun ⟨hl, hq⟩ ↦ ⟨⟨hq, hl ▸ h0_ne_last.symm⟩, hl⟩⟩
  have heq3 : S'.filter (fun ω ↦ ¬ maxPos ω = Fin.last m) =
      Finset.univ.filter (fun ω ↦ (maxPos ω ≠ 0 ∧ maxPos ω ≠ Fin.last m) ∧ Q ω) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S', S, ne_eq]; tauto
  rw [← heq1, ← heq2, ← heq3]
  change S.card = _; omega

/-- Three-class decomposition `T_{n,k,ℓ} = T^{(1)}_{n,k,ℓ} + T^{(2)}_{n,k,ℓ} + T^{(3)}_{n,k,ℓ}`
for `pairA33` (`2 ≤ n`). -/
theorem jointMeshCount_pairA33_eq_sum_classCount {n : ℕ} (hn : 2 ≤ n) (k ℓ : ℕ) :
    MeshPattern.jointMeshCount n pairA33.1 pairA33.2 k ℓ =
      a33ClassCount1 n k ℓ + a33ClassCount2 n k ℓ + a33ClassCount3 n k ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [MeshPattern.jointMeshCount_def, card_filter_split_maxPos (by omega),
    a33ClassCount1_succ_eq, a33ClassCount2_succ_eq, a33ClassCount3_succ_eq]

private lemma filter_shift_snd {α : Type*} (S : Finset α) (a : α → ℕ) (b : α → ℕ) (k ℓ : ℕ) :
    (S.filter fun x ↦ a x = k ∧ b x + 1 = ℓ).card =
      if ℓ = 0 then 0 else (S.filter fun x ↦ a x = k ∧ b x = ℓ - 1).card := by
  split_ifs with hℓ
  · subst hℓ; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, h⟩ ↦
      by omega)
  · refine congrArg Finset.card (Finset.filter_congr fun _ _ ↦ and_congr_right fun _ ↦ ?_); omega

private lemma filter_shift_fst {α : Type*} (S : Finset α) (a : α → ℕ) (b : α → ℕ) (k ℓ : ℕ) :
    (S.filter fun x ↦ a x + 1 = k ∧ b x = ℓ).card =
      if k = 0 then 0 else (S.filter fun x ↦ a x = k - 1 ∧ b x = ℓ).card := by
  split_ifs with hk
  · subst hk; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h, _⟩ ↦
      by omega)
  · refine congrArg Finset.card (Finset.filter_congr fun _ _ ↦ and_congr_left fun _ ↦ ?_); omega

/-- First-slot class recurrence for `a33ClassCount1` (`3 ≤ n`). -/
theorem a33ClassCount1_rec {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    a33ClassCount1 n k ℓ =
      (if ℓ = 0 then 0 else a33ClassCount1 (n - 1) k (ℓ - 1)) +
        a33ClassCount2 (n - 1) k ℓ + a33ClassCount3 (n - 1) k ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  have h0_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  have h0_ne_last_m : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [a33ClassCount1_succ_eq (m + 1) k ℓ,
    card_filter_maxPos_eq (0 : Fin (m + 2))
      (fun ω ↦ ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ),
    card_filter_split_maxPos hm]
  simp only [meshCount_insertMax_fst_pairA33, meshCount_insertMax_snd_pairA33,
    h0_ne_last, false_and, ↓reduceIte, add_zero]
  have hc1 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = 0 ∧
      π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 +
        (if (0 : Fin (m + 2)) = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0) =
          ℓ).card =
      if ℓ = 0 then 0 else a33ClassCount1 (m + 1) k (ℓ - 1) := by
    have heq : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = 0 ∧
        π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 +
          (if (0 : Fin (m + 2)) = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0) =
            ℓ) =
        (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = 0).filter
          (fun π' ↦ π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 + 1 = ℓ) := by
      ext π'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hite : (if (0 : Fin (m + 2)) = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m
          then 1 else 0) = if maxPos π' = 0 then 1 else 0 := by
        split_ifs with ha hb hb
        · rfl
        · exfalso; apply hb; apply Fin.ext
          have := congrArg Fin.val ha.1; dsimp at this; exact this.symm
        · exfalso; apply ha; exact ⟨by rw [hb]; rfl, hb ▸ h0_ne_last_m⟩
        · rfl
      rw [hite]
      exact ⟨fun ⟨h0, hk', hℓ'⟩ ↦
          ⟨h0, hk', by rwa [ite_eq_left_iff.mpr (fun hc ↦ absurd h0 hc)] at hℓ'⟩,
        fun ⟨h0, hk', hℓ'⟩ ↦ ⟨h0, hk', by rwa [ite_eq_left_iff.mpr (fun hc ↦ absurd h0 hc)]⟩⟩
    rw [heq, filter_shift_snd, a33ClassCount1_succ_eq]
    split_ifs with hℓ
    · rfl
    · simp only [Finset.filter_filter]
  have hc2 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = Fin.last m ∧
      π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 +
        (if (0 : Fin (m + 2)) = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0) =
          ℓ).card = a33ClassCount2 (m + 1) k ℓ := by
    rw [a33ClassCount2_succ_eq]
    refine congrArg Finset.card (Finset.filter_congr fun π' _ ↦ ?_)
    have hnot : ∀ hl : maxPos π' = Fin.last m,
        (if (0 : Fin (m + 2)) = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0) =
          0 := fun hl ↦ ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd hl h
    exact ⟨fun ⟨hl, hk', hℓ'⟩ ↦ ⟨hl, hk', by rwa [hnot hl, add_zero] at hℓ'⟩,
      fun ⟨hl, hk', hℓ'⟩ ↦ ⟨hl, hk', by rwa [hnot hl, add_zero]⟩⟩
  have hc3 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
      (maxPos π' ≠ 0 ∧ maxPos π' ≠ Fin.last m) ∧
      π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 +
        (if (0 : Fin (m + 2)) = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0) =
          ℓ).card = a33ClassCount3 (m + 1) k ℓ := by
    rw [a33ClassCount3_succ_eq]
    refine congrArg Finset.card (Finset.filter_congr fun π' _ ↦ ?_)
    have hnot : ∀ h0 : maxPos π' ≠ 0,
        (if (0 : Fin (m + 2)) = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0) =
          0 := fun h0 ↦ ite_eq_right_iff.mpr fun ⟨hc, _⟩ ↦
      absurd (Fin.ext (by have := congrArg Fin.val hc; dsimp at this; exact this.symm)) h0
    exact ⟨fun ⟨⟨h0, hl⟩, hk', hℓ'⟩ ↦ ⟨⟨h0, hl⟩, hk', by rwa [hnot h0, add_zero] at hℓ'⟩,
      fun ⟨⟨h0, hl⟩, hk', hℓ'⟩ ↦ ⟨⟨h0, hl⟩, hk', by rwa [hnot h0, add_zero]⟩⟩
  rw [hc1, hc2, hc3]

/-- Last-slot class recurrence for `a33ClassCount2` (`3 ≤ n`). -/
theorem a33ClassCount2_rec {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    a33ClassCount2 n k ℓ =
      a33ClassCount1 (n - 1) k ℓ +
        (if k = 0 then 0 else a33ClassCount2 (n - 1) (k - 1) ℓ) +
        (if k = 0 then 0 else a33ClassCount3 (n - 1) (k - 1) ℓ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  have hlast_ne_0 : Fin.last m ≠ (0 : Fin (m + 1)) := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [a33ClassCount2_succ_eq (m + 1) k ℓ,
    card_filter_maxPos_eq (Fin.last (m + 1))
      (fun ω ↦ ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ),
    card_filter_split_maxPos hm]
  simp only [meshCount_insertMax_fst_pairA33, meshCount_insertMax_snd_pairA33,
    true_and, (Fin.castSucc_ne_last _).symm, false_and, ↓reduceIte, add_zero]
  have hc1 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = 0 ∧
      π'.meshCount pairA33.1 + (if maxPos π' ≠ 0 then 1 else 0) = k ∧
      π'.meshCount pairA33.2 = ℓ).card = a33ClassCount1 (m + 1) k ℓ := by
    rw [a33ClassCount1_succ_eq]
    refine congrArg Finset.card (Finset.filter_congr fun π' _ ↦ ?_)
    have hzero : ∀ h0 : maxPos π' = 0, (if maxPos π' ≠ 0 then 1 else 0) = 0 :=
      fun h0 ↦ ite_eq_right_iff.mpr fun hne ↦ absurd h0 hne
    exact ⟨fun ⟨h0, hk', hℓ'⟩ ↦ ⟨h0, by rwa [hzero h0, add_zero] at hk', hℓ'⟩,
      fun ⟨h0, hk', hℓ'⟩ ↦ ⟨h0, by rwa [hzero h0, add_zero], hℓ'⟩⟩
  have hc2 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = Fin.last m ∧
      π'.meshCount pairA33.1 + (if maxPos π' ≠ 0 then 1 else 0) = k ∧
      π'.meshCount pairA33.2 = ℓ).card =
      if k = 0 then 0 else a33ClassCount2 (m + 1) (k - 1) ℓ := by
    have heq : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = Fin.last m ∧
        π'.meshCount pairA33.1 + (if maxPos π' ≠ 0 then 1 else 0) = k ∧
        π'.meshCount pairA33.2 = ℓ) =
        (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = Fin.last m).filter
          (fun π' ↦ π'.meshCount pairA33.1 + 1 = k ∧ π'.meshCount pairA33.2 = ℓ) := by
      ext π'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hone : ∀ hl : maxPos π' = Fin.last m, (if maxPos π' ≠ 0 then 1 else 0) = 1 :=
        fun hl ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (hl ▸ hlast_ne_0) hne
      exact ⟨fun ⟨hl, hk', hℓ'⟩ ↦ ⟨hl, by rwa [hone hl] at hk', hℓ'⟩,
        fun ⟨hl, hk', hℓ'⟩ ↦ ⟨hl, by rwa [hone hl], hℓ'⟩⟩
    rw [heq, filter_shift_fst, a33ClassCount2_succ_eq]
    split_ifs with hk
    · rfl
    · simp only [Finset.filter_filter]
  have hc3 : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
      (maxPos π' ≠ 0 ∧ maxPos π' ≠ Fin.last m) ∧
      π'.meshCount pairA33.1 + (if maxPos π' ≠ 0 then 1 else 0) = k ∧
      π'.meshCount pairA33.2 = ℓ).card =
      if k = 0 then 0 else a33ClassCount3 (m + 1) (k - 1) ℓ := by
    have heq : (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
        (maxPos π' ≠ 0 ∧ maxPos π' ≠ Fin.last m) ∧
        π'.meshCount pairA33.1 + (if maxPos π' ≠ 0 then 1 else 0) = k ∧
        π'.meshCount pairA33.2 = ℓ) =
        (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
          maxPos π' ≠ 0 ∧ maxPos π' ≠ Fin.last m).filter
          (fun π' ↦ π'.meshCount pairA33.1 + 1 = k ∧ π'.meshCount pairA33.2 = ℓ) := by
      ext π'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hone : ∀ h0 : maxPos π' ≠ 0, (if maxPos π' ≠ 0 then 1 else 0) = 1 :=
        fun h0 ↦ ite_eq_left_iff.mpr fun hne ↦ absurd h0 hne
      exact ⟨fun ⟨⟨h0, hl⟩, hk', hℓ'⟩ ↦ ⟨⟨h0, hl⟩, by rwa [hone h0] at hk', hℓ'⟩,
        fun ⟨⟨h0, hl⟩, hk', hℓ'⟩ ↦ ⟨⟨h0, hl⟩, by rwa [hone h0], hℓ'⟩⟩
    rw [heq, filter_shift_fst, a33ClassCount3_succ_eq]
    split_ifs with hk
    · rfl
    · simp only [Finset.filter_filter]
  rw [hc1, hc2, hc3]

private abbrev interiorSlots (m : ℕ) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun s : Fin (m + 2) ↦ s ≠ 0 ∧ s ≠ Fin.last (m + 1)

private lemma card_interiorSlots (m : ℕ) : (interiorSlots m).card = m := by
  have hunion : (Finset.univ : Finset (Fin (m + 2))) =
      {0, Fin.last (m + 1)} ∪ interiorSlots m := by
    ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff]; tauto
  have hdisj : Disjoint ({0, Fin.last (m + 1)} : Finset (Fin (m + 2))) (interiorSlots m) :=
    Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
      rcases Finset.mem_insert.mp hs1 with rfl | h
      · exact (Finset.mem_filter.mp hs2).2.1 rfl
      · exact (Finset.mem_filter.mp hs2).2.2 (Finset.mem_singleton.mp h)
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
    Finset.card_pair hne] at hcard
  omega

/-- Interior-slot class recurrence for `a33ClassCount3` in `ℕ` (`3 ≤ n`). -/
theorem a33ClassCount3_rec_nat {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    a33ClassCount3 n k ℓ =
      (n - 2) * MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k ℓ +
        (if ℓ = 0 then 0 else a33ClassCount3 (n - 1) k (ℓ - 1)) -
        a33ClassCount3 (n - 1) k ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  let P (ω : Equiv.Perm (Fin (m + 2))) : Prop :=
    ω.meshCount pairA33.1 = k ∧ ω.meshCount pairA33.2 = ℓ
  have hsum_slots : a33ClassCount3 (m + 2) k ℓ =
      ∑ s ∈ interiorSlots m,
        (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ P (insertMax s π')).card := by
    rw [a33ClassCount3_succ_eq (m + 1) k ℓ,
      Finset.sum_congr rfl fun s _ ↦ (card_filter_maxPos_eq s P).symm, ← Finset.card_biUnion]
    · congr 1; ext ω
      simp only [interiorSlots, P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨⟨h0, hl⟩, hk, hℓ⟩ ↦ ⟨maxPos ω, ⟨h0, hl⟩, rfl, hk, hℓ⟩,
        fun ⟨s, hs, hms, hk, hℓ⟩ ↦ ⟨⟨hms ▸ hs.1, hms ▸ hs.2⟩, hk, hℓ⟩⟩
    · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
  rw [hsum_slots, Finset.sum_congr rfl fun s _ ↦ card_filter_split_maxPos hm _,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum1 : (∑ s ∈ interiorSlots m,
      (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = 0 ∧
        P (insertMax s π')).card) = m * a33ClassCount1 (m + 1) k ℓ := by
    have hconst : ∀ s ∈ interiorSlots m,
        (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = 0 ∧
          P (insertMax s π')).card = a33ClassCount1 (m + 1) k ℓ := fun s hs ↦ by
      rcases (Finset.mem_filter.mp hs).2 with ⟨hs0, hsl⟩
      rw [a33ClassCount1_succ_eq]
      refine congrArg Finset.card (Finset.filter_congr fun π' _ ↦ ?_)
      dsimp [P]; rw [meshCount_insertMax_fst_pairA33, meshCount_insertMax_snd_pairA33]
      simp only [hsl, false_and, ↓reduceIte, add_zero]
      have hne0 : ∀ h0 : maxPos π' = 0,
          (if s = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0) = 0 :=
        fun h0 ↦ ite_eq_right_iff.mpr fun ⟨hc, _⟩ ↦
          absurd (Fin.ext (by have := congrArg Fin.val hc; rw [h0] at this; exact this)) hs0
      exact ⟨fun ⟨h0, hk', hℓ'⟩ ↦ ⟨h0, hk', by rwa [hne0 h0, add_zero] at hℓ'⟩,
        fun ⟨h0, hk', hℓ'⟩ ↦ ⟨h0, hk', by rwa [hne0 h0, add_zero]⟩⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_interiorSlots, smul_eq_mul]
  have hsum2 : (∑ s ∈ interiorSlots m,
      (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = Fin.last m ∧
        P (insertMax s π')).card) = m * a33ClassCount2 (m + 1) k ℓ := by
    have hconst : ∀ s ∈ interiorSlots m,
        (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦ maxPos π' = Fin.last m ∧
          P (insertMax s π')).card = a33ClassCount2 (m + 1) k ℓ := fun s hs ↦ by
      have hsl := (Finset.mem_filter.mp hs).2.2
      rw [a33ClassCount2_succ_eq]
      refine congrArg Finset.card (Finset.filter_congr fun π' _ ↦ ?_)
      dsimp [P]; rw [meshCount_insertMax_fst_pairA33, meshCount_insertMax_snd_pairA33]
      simp only [hsl, false_and, ↓reduceIte, add_zero]
      have hnot : ∀ hl : maxPos π' = Fin.last m,
          (if s = (maxPos π').castSucc ∧ maxPos π' ≠ Fin.last m then 1 else 0) = 0 :=
        fun hl ↦ ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd hl h
      exact ⟨fun ⟨hl, hk', hℓ'⟩ ↦ ⟨hl, hk', by rwa [hnot hl, add_zero] at hℓ'⟩,
        fun ⟨hl, hk', hℓ'⟩ ↦ ⟨hl, hk', by rwa [hnot hl, add_zero]⟩⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_interiorSlots, smul_eq_mul]
  let C3 := Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
    maxPos π' ≠ 0 ∧ maxPos π' ≠ Fin.last m
  have hsum3 : (∑ s ∈ interiorSlots m,
      (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
        (maxPos π' ≠ 0 ∧ maxPos π' ≠ Fin.last m) ∧ P (insertMax s π')).card) =
      (if ℓ = 0 then 0 else a33ClassCount3 (m + 1) k (ℓ - 1)) +
        (m - 1) * a33ClassCount3 (m + 1) k ℓ := by
    have hfilt : ∀ s : Fin (m + 2),
        (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
          (maxPos π' ≠ 0 ∧ maxPos π' ≠ Fin.last m) ∧ P (insertMax s π')).card =
        ∑ π' ∈ C3, if P (insertMax s π') then 1 else 0 := fun s ↦ by
      rw [← Finset.card_filter, Finset.filter_filter]
    simp_rw [hfilt]; rw [Finset.sum_comm]
    have hinner : ∀ π' ∈ C3, (∑ s ∈ interiorSlots m, if P (insertMax s π') then 1 else 0) =
        (if π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 + 1 = ℓ then 1 else 0) +
          (m - 1) * (if π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 = ℓ then 1 else 0) :=
      fun π' hπ' ↦ by
        rcases (Finset.mem_filter.mp hπ').2 with ⟨h0, hl⟩
        let s₀ : Fin (m + 2) := (maxPos π').castSucc
        have hs₀_mem : s₀ ∈ interiorSlots m := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h ↦ h0 (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [s₀] at hv; exact hv)), Fin.castSucc_ne_last _⟩
        rw [← Finset.add_sum_erase _ _ hs₀_mem]
        have h_at_s₀ : (if P (insertMax s₀ π') then 1 else 0) =
            if π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 + 1 = ℓ then 1 else 0 := by
          dsimp [P, s₀]; rw [meshCount_insertMax_fst_pairA33, meshCount_insertMax_snd_pairA33]
          simp [Fin.castSucc_ne_last, hl]
        have h_away : ∀ s ∈ (interiorSlots m).erase s₀,
            (if P (insertMax s π') then 1 else 0) =
              if π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 = ℓ then 1 else 0 :=
          fun s hs ↦ by
            have hs_ne : s ≠ (maxPos π').castSucc := (Finset.mem_erase.mp hs).1
            have hsl : s ≠ Fin.last (m + 1) :=
              (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).2.2
            dsimp [P]; rw [meshCount_insertMax_fst_pairA33, meshCount_insertMax_snd_pairA33]
            simp [hsl, hs_ne]
        rw [h_at_s₀, Finset.sum_congr rfl h_away, Finset.sum_const,
          Finset.card_erase_of_mem hs₀_mem, card_interiorSlots, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.card_filter, ← Finset.card_filter, filter_shift_snd]
    have hc3_eq : ∀ b : ℕ,
        (C3.filter fun π' ↦ π'.meshCount pairA33.1 = k ∧ π'.meshCount pairA33.2 = b).card =
          a33ClassCount3 (m + 1) k b := fun b ↦ by
      rw [a33ClassCount3_succ_eq, Finset.filter_filter]
    rw [hc3_eq]; split_ifs with hℓ
    · rw [hc3_eq]
    · rw [hc3_eq]
  rw [hsum1, hsum2, hsum3]
  have htot := jointMeshCount_pairA33_eq_sum_classCount (n := m + 1) (by omega) k ℓ
  have hm_mul : (m - 1) * a33ClassCount3 (m + 1) k ℓ + a33ClassCount3 (m + 1) k ℓ =
      m * a33ClassCount3 (m + 1) k ℓ := by
    have : m - 1 + 1 = m := by omega
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, this]
  have hdist : m * MeshPattern.jointMeshCount (m + 1) pairA33.1 pairA33.2 k ℓ =
      m * a33ClassCount1 (m + 1) k ℓ + m * a33ClassCount2 (m + 1) k ℓ +
        m * a33ClassCount3 (m + 1) k ℓ := by
    rw [htot, mul_add, mul_add]
  omega

/-- Cast to `ℤ` of the interior-slot class recurrence for `a33ClassCount3` (`3 ≤ n`). -/
theorem intCast_a33ClassCount3_rec {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    (a33ClassCount3 n k ℓ : ℤ) =
      (n - 2 : ℤ) * MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k ℓ +
        (if ℓ = 0 then 0 else (a33ClassCount3 (n - 1) k (ℓ - 1) : ℤ)) -
        a33ClassCount3 (n - 1) k ℓ := by
  have htot := jointMeshCount_pairA33_eq_sum_classCount (n := n - 1) (by omega) k ℓ
  have hle : a33ClassCount3 (n - 1) k ℓ ≤
      (n - 2) * MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k ℓ +
        (if ℓ = 0 then 0 else a33ClassCount3 (n - 1) k (ℓ - 1)) := by
    have h1 : 1 * MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k ℓ ≤
        (n - 2) * MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k ℓ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [a33ClassCount3_rec_nat hn k ℓ, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (by omega : 2 ≤ n)]
  split_ifs <;> simp

/-- Auxiliary linear combination `H_{n,k,ℓ} = T^{(1)}_{n,k-1,ℓ} + T^{(2)}_{n,k,ℓ-1} +
T^{(3)}_{n,k,ℓ}` over `ℤ` (with zero guards at `k = 0` and `ℓ = 0`). -/
def a33AuxH (n k ℓ : ℕ) : ℤ :=
  (if k = 0 then 0 else (a33ClassCount1 n (k - 1) ℓ : ℤ)) +
    (if ℓ = 0 then 0 else (a33ClassCount2 n k (ℓ - 1) : ℤ)) +
    a33ClassCount3 n k ℓ

theorem a33AuxH_def (n k ℓ : ℕ) : a33AuxH n k ℓ =
    (if k = 0 then 0 else (a33ClassCount1 n (k - 1) ℓ : ℤ)) +
      (if ℓ = 0 then 0 else (a33ClassCount2 n k (ℓ - 1) : ℤ)) +
      a33ClassCount3 n k ℓ := by rfl

/-- Expression for `T_{n,k,ℓ}` in terms of `T_{n-1,*,*}` and `a33AuxH (n - 1) k ℓ` (`3 ≤ n`). -/
theorem intCast_jointMeshCount_pairA33_sub_auxH {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    (MeshPattern.jointMeshCount n pairA33.1 pairA33.2 k ℓ : ℤ) =
      (n - 1 : ℤ) * MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k ℓ +
        (if k = 0 then 0 else MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 (k - 1) ℓ) +
        (if ℓ = 0 then 0 else MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k (ℓ - 1)) -
        a33AuxH (n - 1) k ℓ := by
  have htot (a b : ℕ) :
      (MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 a b : ℤ) =
        a33ClassCount1 (n - 1) a b + a33ClassCount2 (n - 1) a b +
          a33ClassCount3 (n - 1) a b := by
    exact_mod_cast jointMeshCount_pairA33_eq_sum_classCount (by omega) a b
  rw [jointMeshCount_pairA33_eq_sum_classCount (by omega) k ℓ, Nat.cast_add, Nat.cast_add,
    a33ClassCount1_rec hn k ℓ, a33ClassCount2_rec hn k ℓ, intCast_a33ClassCount3_rec hn k ℓ,
    a33AuxH_def]
  rcases k with _ | k <;> rcases ℓ with _ | ℓ <;>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_zero,
      htot] <;> ring

/-- Two-level identity `H_{n,k,ℓ} = T_{n,k,ℓ} - T_{n-1,k,ℓ} + T_{n-1,k-1,ℓ-1}` (`3 ≤ n`). -/
theorem a33AuxH_eq_sub_add {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    a33AuxH n k ℓ =
      (MeshPattern.jointMeshCount n pairA33.1 pairA33.2 k ℓ : ℤ) -
        MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k ℓ +
        (if k = 0 ∨ ℓ = 0 then 0
          else MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 (k - 1) (ℓ - 1)) := by
  have htot (a b : ℕ) :
      (MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 a b : ℤ) =
        a33ClassCount1 (n - 1) a b + a33ClassCount2 (n - 1) a b +
          a33ClassCount3 (n - 1) a b := by
    exact_mod_cast jointMeshCount_pairA33_eq_sum_classCount (by omega) a b
  rw [intCast_jointMeshCount_pairA33_sub_auxH hn k ℓ]
  rcases k with _ | k <;> rcases ℓ with _ | ℓ
  · rw [a33AuxH_def, intCast_a33ClassCount3_rec hn, a33AuxH_def]
    simp only [or_self, ↓reduceIte, htot]; ring
  · rw [a33AuxH_def, a33ClassCount2_rec hn, intCast_a33ClassCount3_rec hn, a33AuxH_def]
    simp only [Nat.succ_ne_zero, true_or, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_zero, htot]; ring
  · rw [a33AuxH_def, a33ClassCount1_rec hn, intCast_a33ClassCount3_rec hn, a33AuxH_def]
    simp only [Nat.succ_ne_zero, or_true, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_zero, htot]; ring
  · rw [a33AuxH_def, a33ClassCount1_rec hn, a33ClassCount2_rec hn,
      intCast_a33ClassCount3_rec hn, a33AuxH_def]
    simp only [Nat.succ_ne_zero, or_self, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, htot]
    ring

/-- Exact five-term joint recurrence over `ℤ` for `pairA33` (`4 ≤ n`). -/
theorem intCast_jointMeshCount_pairA33_rec {n : ℕ} (hn : 4 ≤ n) (k ℓ : ℕ) :
    (MeshPattern.jointMeshCount n pairA33.1 pairA33.2 k ℓ : ℤ) =
      (n - 2 : ℤ) * MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k ℓ +
        (if k = 0 then 0 else MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 (k - 1) ℓ) +
        (if ℓ = 0 then 0 else MeshPattern.jointMeshCount (n - 1) pairA33.1 pairA33.2 k (ℓ - 1)) +
        MeshPattern.jointMeshCount (n - 2) pairA33.1 pairA33.2 k ℓ -
        (if k = 0 ∨ ℓ = 0 then 0
          else MeshPattern.jointMeshCount (n - 2) pairA33.1 pairA33.2 (k - 1) (ℓ - 1)) := by
  have h1 := intCast_jointMeshCount_pairA33_sub_auxH (n := n) (by omega) k ℓ
  have h2 := a33AuxH_eq_sub_add (n := n - 1) (by omega) k ℓ
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at h2; rw [h1, h2]; ring

/-- Exact five-term joint recurrence over `ℤ` for every minus-antipodal pair `A33`–`A36`
(`32 ≤ i.val < 36`, `4 ≤ n`). -/
theorem intCast_jointMeshCount_antiPair_32_to_35_rec {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 4 ≤ n) (k ℓ : ℕ) :
    (MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 k ℓ : ℤ) =
      (n - 2 : ℤ) * MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 k ℓ +
        (if k = 0 then 0
          else MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 (k - 1) ℓ) +
        (if ℓ = 0 then 0
          else MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 k (ℓ - 1)) +
        MeshPattern.jointMeshCount (n - 2) (antiPair i).1 (antiPair i).2 k ℓ -
        (if k = 0 ∨ ℓ = 0 then 0
          else MeshPattern.jointMeshCount (n - 2)
            (antiPair i).1 (antiPair i).2 (k - 1) (ℓ - 1)) := by
  have hs := (MeshPattern.sameJointDist_def _ _ _ _).mp
    (sameJointDist_pairA33_antiPair_32_to_35 i hi)
  simp_rw [← hs]; exact intCast_jointMeshCount_pairA33_rec hn k ℓ

/-- Additive `ℕ` form of the five-term recurrence at `(k + 1, ℓ + 1)` (`32 ≤ i.val`, `4 ≤ n`). -/
theorem jointMeshCount_antiPair_32_to_35_succ_succ_add {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 4 ≤ n) (k ℓ : ℕ) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 (k + 1) (ℓ + 1) +
        MeshPattern.jointMeshCount (n - 2) (antiPair i).1 (antiPair i).2 k ℓ =
      (n - 2) * MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 (k + 1) (ℓ + 1) +
        MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 k (ℓ + 1) +
        MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 (k + 1) ℓ +
        MeshPattern.jointMeshCount (n - 2) (antiPair i).1 (antiPair i).2 (k + 1) (ℓ + 1) := by
  have h := intCast_jointMeshCount_antiPair_32_to_35_rec hi hn (k + 1) (ℓ + 1)
  simp only [Nat.succ_ne_zero, or_self, ↓reduceIte, Nat.add_sub_cancel] at h
  apply Nat.cast_inj (R := ℤ) |>.mp
  push_cast [show 2 ≤ n by omega]
  rw [h]; ring

/-- Subtractive `ℕ` form of the five-term recurrence at `(k + 1, ℓ + 1)` (`32 ≤ i.val`,
`4 ≤ n`). -/
theorem jointMeshCount_antiPair_32_to_35_succ_succ {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 4 ≤ n) (k ℓ : ℕ) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 (k + 1) (ℓ + 1) =
      (n - 2) * MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 (k + 1) (ℓ + 1) +
        MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 k (ℓ + 1) +
        MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 (k + 1) ℓ +
        MeshPattern.jointMeshCount (n - 2) (antiPair i).1 (antiPair i).2 (k + 1) (ℓ + 1) -
        MeshPattern.jointMeshCount (n - 2) (antiPair i).1 (antiPair i).2 k ℓ := by
  have h := jointMeshCount_antiPair_32_to_35_succ_succ_add hi hn k ℓ; omega

/-- Avoidance boundary recurrence `T_{n,0,0} = (n - 2) T_{n-1,0,0} + T_{n-2,0,0}` (`32 ≤ i.val`,
`4 ≤ n`). -/
theorem jointMeshCount_antiPair_32_to_35_zero_zero {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 4 ≤ n) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 0 0 =
      (n - 2) * MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 0 0 +
        MeshPattern.jointMeshCount (n - 2) (antiPair i).1 (antiPair i).2 0 0 := by
  have h := intCast_jointMeshCount_antiPair_32_to_35_rec hi hn 0 0
  simp only [or_self, ↓reduceIte, Nat.cast_zero, add_zero, sub_zero] at h
  apply Nat.cast_inj (R := ℤ) |>.mp
  push_cast [show 2 ≤ n by omega]
  exact h

/-- Boundary recurrence at `(k + 1, 0)` for `A33`–`A36` (`32 ≤ i.val`, `4 ≤ n`). -/
theorem jointMeshCount_antiPair_32_to_35_succ_zero {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 (k + 1) 0 =
      (n - 2) * MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 (k + 1) 0 +
        MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 k 0 +
        MeshPattern.jointMeshCount (n - 2) (antiPair i).1 (antiPair i).2 (k + 1) 0 := by
  have h := intCast_jointMeshCount_antiPair_32_to_35_rec hi hn (k + 1) 0
  simp only [Nat.succ_ne_zero, or_true, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_zero,
    add_zero, sub_zero] at h
  apply Nat.cast_inj (R := ℤ) |>.mp
  push_cast [show 2 ≤ n by omega]
  exact h

/-- Boundary recurrence at `(0, ℓ + 1)` for `A33`–`A36` (`32 ≤ i.val`, `4 ≤ n`). -/
theorem jointMeshCount_antiPair_32_to_35_zero_succ {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 4 ≤ n) (ℓ : ℕ) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 0 (ℓ + 1) =
      (n - 2) * MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 0 (ℓ + 1) +
        MeshPattern.jointMeshCount (n - 1) (antiPair i).1 (antiPair i).2 0 ℓ +
        MeshPattern.jointMeshCount (n - 2) (antiPair i).1 (antiPair i).2 0 (ℓ + 1) := by
  have h := intCast_jointMeshCount_antiPair_32_to_35_rec hi hn 0 (ℓ + 1)
  simp only [Nat.succ_ne_zero, true_or, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_zero,
    add_zero, sub_zero] at h
  apply Nat.cast_inj (R := ℤ) |>.mp
  push_cast [show 2 ≤ n by omega]
  exact h

/-- Initial values of `jointMeshCount` at `n = 2` and `n = 3` for `A33`–`A36` (`32 ≤ i.val`). -/
theorem jointMeshCount_antiPair_32_to_35_initial {i : Fin 36} (hi : 32 ≤ i.val) :
    MeshPattern.jointMeshCount 2 (antiPair i).1 (antiPair i).2 0 0 = 2 ∧
      MeshPattern.jointMeshCount 3 (antiPair i).1 (antiPair i).2 0 0 = 4 ∧
      MeshPattern.jointMeshCount 3 (antiPair i).1 (antiPair i).2 1 0 = 1 ∧
      MeshPattern.jointMeshCount 3 (antiPair i).1 (antiPair i).2 0 1 = 1 ∧
      MeshPattern.jointMeshCount 3 (antiPair i).1 (antiPair i).2 1 1 = 0 := by
  have hs := (MeshPattern.sameJointDist_def _ _ _ _).mp
    (sameJointDist_pairA33_antiPair_32_to_35 i hi)
  simp_rw [← hs]
  rcases jointMeshCount_pairA33_small with ⟨h200, h300, h310, h301, h311, _, _⟩
  exact ⟨h200, h300, h310, h301, h311⟩

private lemma meshCount_pairA33_le_sub_two : ∀ {n : ℕ}, 2 ≤ n → ∀ ω : Equiv.Perm (Fin n),
    ω.meshCount pairA33.1 ≤ n - 2 ∧ ω.meshCount pairA33.2 ≤ n - 2
  | 0, hn, _ => absurd hn (by omega)
  | 1, hn, _ => absurd hn (by omega)
  | 2, _, ω => ⟨by simp [ω.meshCount_eq_zero_of_lt pairA33.1 (by decide)],
      by simp [ω.meshCount_eq_zero_of_lt pairA33.2 (by decide)]⟩
  | m + 3, _, ω => by
    have hprev := meshCount_pairA33_le_sub_two (n := m + 2) (by omega) (eraseMax ω)
    have h1 := meshCount_insertMax_fst_pairA33 (maxPos ω) (eraseMax ω)
    have h2 := meshCount_insertMax_snd_pairA33 (maxPos ω) (eraseMax ω)
    rw [insertMax_maxPos_eraseMax] at h1 h2
    split_ifs at h1 h2 <;> omega

private lemma jointMeshCount_pairA33_eq_zero_of_ge {n k ℓ : ℕ} (hn : 2 ≤ n)
    (hge : n - 1 ≤ k ∨ n - 1 ≤ ℓ) :
    MeshPattern.jointMeshCount n pairA33.1 pairA33.2 k ℓ = 0 := by
  rw [MeshPattern.jointMeshCount_def]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ω _ ⟨hk, hℓ⟩ ↦ ?_)
  have hb := meshCount_pairA33_le_sub_two hn ω; omega

/-- Out-of-range vanishing `T_{n,k,ℓ} = 0` whenever `2 ≤ n` and `n - 1 ≤ k ∨ n - 1 ≤ ℓ` for
`A33`–`A36` (`32 ≤ i.val`). -/
theorem jointMeshCount_antiPair_32_to_35_eq_zero_of_ge {i : Fin 36} (hi : 32 ≤ i.val)
    {n k ℓ : ℕ} (hn : 2 ≤ n) (hge : n - 1 ≤ k ∨ n - 1 ≤ ℓ) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 k ℓ = 0 := by
  rw [← (MeshPattern.sameJointDist_def _ _ _ _).mp
    (sameJointDist_pairA33_antiPair_32_to_35 i hi) n k ℓ]
  exact jointMeshCount_pairA33_eq_zero_of_ge hn hge

/-- Every permutation `ω ∈ S_n` (`2 ≤ n`) contains at most `n - 2` occurrences of each pattern in
`antiPair i` (`32 ≤ i.val < 36`). -/
theorem meshCount_antiPair_32_to_35_le_sub_two {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount (antiPair i).1 ≤ n - 2 ∧ ω.meshCount (antiPair i).2 ≤ n - 2 := by
  by_contra hnot
  have hge : n - 1 ≤ ω.meshCount (antiPair i).1 ∨ n - 1 ≤ ω.meshCount (antiPair i).2 := by omega
  have hzero := jointMeshCount_antiPair_32_to_35_eq_zero_of_ge hi hn hge
  rw [MeshPattern.jointMeshCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  exact hzero (Finset.mem_univ ω) ⟨rfl, rfl⟩

/-! ### 4. Joint equidistribution and bivariate and univariate generating polynomials -/

/-- Pair `pairA33` is jointly equidistributed across every symmetric group `S_n`. -/
theorem isJointEquidistributed_pairA33 :
    MeshPattern.IsJointEquidistributed pairA33.1 pairA33.2 := by
  rw [MeshPattern.isJointEquidistributed_def]; intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k ℓ
    by_cases hn4 : 4 ≤ n
    · apply Nat.cast_inj (R := ℤ) |>.mp
      rw [intCast_jointMeshCount_pairA33_rec hn4 k ℓ, intCast_jointMeshCount_pairA33_rec hn4 ℓ k,
        ih (n - 1) (by omega) k ℓ, ih (n - 1) (by omega) (k - 1) ℓ,
        ih (n - 1) (by omega) k (ℓ - 1), ih (n - 2) (by omega) k ℓ,
        ih (n - 2) (by omega) (k - 1) (ℓ - 1)]
      rcases k with _ | k <;> rcases ℓ with _ | ℓ <;>
        simp only [Nat.succ_ne_zero, or_self, or_true, true_or, ↓reduceIte] <;> ring
    · have hcases : n < 3 ∨ n = 3 := by omega
      rcases hcases with hlt3 | rfl
      · rw [MeshPattern.jointMeshCount_def, MeshPattern.jointMeshCount_def]
        refine congrArg Finset.card (Finset.filter_congr fun ω _ ↦ ?_)
        have h1 : ω.meshCount pairA33.1 = 0 :=
          ω.meshCount_eq_zero_of_lt pairA33.1 (by change n < 3; exact hlt3)
        have h2 : ω.meshCount pairA33.2 = 0 :=
          ω.meshCount_eq_zero_of_lt pairA33.2 (by change n < 3; exact hlt3)
        simp [h1, h2, and_comm]
      · by_cases hge : 2 ≤ k ∨ 2 ≤ ℓ
        · rw [jointMeshCount_pairA33_eq_zero_of_ge (by decide) hge,
            jointMeshCount_pairA33_eq_zero_of_ge (by decide) hge.symm]
        · rcases jointMeshCount_pairA33_small with ⟨_, h00, h10, h01, h11, _, _⟩
          have hk01 : k = 0 ∨ k = 1 := by omega
          have hℓ01 : ℓ = 0 ∨ ℓ = 1 := by omega
          rcases hk01 with rfl | rfl <;> rcases hℓ01 with rfl | rfl <;> simp [h10, h01]

/-- Every minus-antipodal pair `antiPair i` (`32 ≤ i.val < 36`, i.e. `A33`–`A36`) is jointly
equidistributed. -/
theorem isJointEquidistributed_antiPair_32_to_35 (i : Fin 36) (hi : 32 ≤ i.val) :
    MeshPattern.IsJointEquidistributed (antiPair i).1 (antiPair i).2 :=
  (sameJointDist_pairA33_antiPair_32_to_35 i hi).isJointEquidistributed_iff.mp
    isJointEquidistributed_pairA33

/-- Every minus-antipodal pair `table2AntiPair i` (`32 ≤ i.val < 36`) is jointly
equidistributed. -/
theorem isJointEquidistributed_table2AntiPair_32_to_35 (i : Fin 36) (hi : 32 ≤ i.val) :
    MeshPattern.IsJointEquidistributed (table2AntiPair i).1 (table2AntiPair i).2 := by
  rw [table2AntiPair_eq_antiPair_of_32_le hi]
  exact isJointEquidistributed_antiPair_32_to_35 i hi

/-- For `2 ≤ n` and `32 ≤ i.val < 36`, the truncated polynomial `jointPairPoly` coincides with
`MeshPattern.jointGenPoly`. -/
theorem jointPairPoly_antiPair_32_to_35_eq_jointGenPoly {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 2 ≤ n) :
    jointPairPoly (antiPair i).1 (antiPair i).2 n =
      MeshPattern.jointGenPoly (antiPair i).1 (antiPair i).2 n :=
  jointPairPoly_eq_jointGenPoly hn (meshCount_antiPair_32_to_35_le_sub_two hi hn)

/-- Initial bivariate generating polynomial `T_2(x, y) = 2` for `A33`–`A36` (`32 ≤ i.val`). -/
theorem jointPairPoly_antiPair_32_to_35_two {i : Fin 36} (_hi : 32 ≤ i.val) :
    jointPairPoly (antiPair i).1 (antiPair i).2 2 = 2 :=
  jointPairPoly_two_eq rfl rfl

/-- Initial bivariate generating polynomial `T_3(x, y) = x + y + 4` for `A33`–`A36`
(`32 ≤ i.val`). -/
theorem jointPairPoly_antiPair_32_to_35_three {i : Fin 36} (hi : 32 ≤ i.val) :
    jointPairPoly (antiPair i).1 (antiPair i).2 3 = MvPolynomial.X 0 + MvPolynomial.X 1 + 4 := by
  rw [← jointPairPoly_eq_of_sameJointDist (sameJointDist_pairA33_antiPair_32_to_35 i hi) 3,
    jointPairPoly_pairA33_three]

/-- Bivariate generating-polynomial recurrence `T_n(x, y) = (n - 2 + x + y) T_{n-1}(x, y) +
(1 - x y) T_{n-2}(x, y)` for `A33`–`A36` (`32 ≤ i.val`, `4 ≤ n`). -/
theorem jointPairPoly_antiPair_32_to_35_rec {i : Fin 36} (hi : 32 ≤ i.val)
    {n : ℕ} (hn : 4 ≤ n) :
    jointPairPoly (antiPair i).1 (antiPair i).2 n =
      (MvPolynomial.C (n - 2 : ℤ) + MvPolynomial.X 0 + MvPolynomial.X 1) *
          jointPairPoly (antiPair i).1 (antiPair i).2 (n - 1) +
        (1 - MvPolynomial.X 0 * MvPolynomial.X 1) *
          jointPairPoly (antiPair i).1 (antiPair i).2 (n - 2) := by
  rw [jointPairPoly_antiPair_32_to_35_eq_jointGenPoly hi (by omega),
    jointPairPoly_antiPair_32_to_35_eq_jointGenPoly hi (by omega),
    jointPairPoly_antiPair_32_to_35_eq_jointGenPoly hi (by omega)]
  have hs01 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have hs10 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  ext d
  simp only [add_mul, sub_mul, one_mul, mul_assoc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul',
    Finsupp.mem_support_iff, ne_eq, MeshPattern.coeff_jointGenPoly]
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hs01, hs10, Nat.sub_zero]
  rw [intCast_jointMeshCount_antiPair_32_to_35_rec hi hn (d 0) (d 1)]
  rcases hd0 : d 0 with _ | k <;> rcases hd1 : d 1 with _ | ℓ <;>
    simp only [Nat.succ_ne_zero, not_true_eq_false, not_false_eq_true, or_self, or_true, true_or,
      ↓reduceIte, Nat.add_sub_cancel] <;> ring

/-- Every individual pattern among the eight components of `A33`–`A36` (`32 ≤ i.val < 36`) is
equidistributed with `pairA33.1`. -/
theorem isEquidistributed_pairA33_fst_antiPair_32_to_35 {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    MeshPattern.IsEquidistributed pairA33.1 p := by
  have h1 := (sameJointDist_pairA33_antiPair_32_to_35 i hi).isEquidistributed_fst
  rcases hp with rfl | rfl
  · exact h1
  · exact h1.trans (isJointEquidistributed_antiPair_32_to_35 i hi).isEquidistributed

/-- For `2 ≤ n` and any component `p` of `A33`–`A36`, `univarPoly p n` equals
`MeshPattern.univarGenPoly p n`. -/
theorem univarPoly_antiPair_32_to_35_eq_univarGenPoly {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) {n : ℕ} (hn : 2 ≤ n) :
    univarPoly p n = MeshPattern.univarGenPoly p n := by
  refine univarPoly_eq_univarGenPoly hn fun ω ↦ ?_
  have hb := meshCount_antiPair_32_to_35_le_sub_two hi hn ω
  rcases hp with rfl | rfl; exacts [hb.1, hb.2]

/-- Initial univariate generating polynomial `T_2(x) = 2` for every component of `A33`–`A36`. -/
theorem univarPoly_antiPair_32_to_35_two {i : Fin 36} (_hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    univarPoly p 2 = 2 := by
  rcases hp with rfl | rfl <;> exact univarPoly_two_eq rfl

/-- Initial univariate generating polynomial `T_3(x) = x + 5` for every component of
`A33`–`A36`. -/
theorem univarPoly_antiPair_32_to_35_three {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    univarPoly p 3 = Polynomial.X + 5 := by
  rw [← univarPoly_eq_of_isEquidistributed
    (isEquidistributed_pairA33_fst_antiPair_32_to_35 hi hp) 3, univarPoly_pairA33_three]

/-- Univariate generating-polynomial recurrence `T_n(x) = (n - 1 + x) T_{n-1}(x) +
(1 - x) T_{n-2}(x)` obtained by evaluating `y = 1` in `jointPairPoly_antiPair_32_to_35_rec`
(`32 ≤ i.val`, `4 ≤ n`). -/
theorem univarPoly_antiPair_32_to_35_rec {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) {n : ℕ} (hn : 4 ≤ n) :
    univarPoly p n =
      (Polynomial.C (n - 1 : ℤ) + Polynomial.X) * univarPoly p (n - 1) +
        (1 - Polynomial.X) * univarPoly p (n - 2) := by
  suffices h1 : univarPoly (antiPair i).1 n =
      (Polynomial.C (n - 1 : ℤ) + Polynomial.X) * univarPoly (antiPair i).1 (n - 1) +
        (1 - Polynomial.X) * univarPoly (antiPair i).1 (n - 2) by
    rcases hp with rfl | rfl
    · exact h1
    · have heq := univarPoly_eq_of_isEquidistributed
        (isJointEquidistributed_antiPair_32_to_35 i hi).isEquidistributed
      rw [← heq n, ← heq (n - 1), ← heq (n - 2)]; exact h1
  have hy := congrArg MeshPattern.evalYOne (jointPairPoly_antiPair_32_to_35_rec hi hn)
  simp only [map_add, map_sub, map_mul, map_one, MeshPattern.evalYOne_C,
    MeshPattern.evalYOne_X_zero, MeshPattern.evalYOne_X_one, mul_one] at hy
  rw [evalYOne_jointPairPoly_eq_univarPoly _ (n := n)
      (fun ω ↦ (meshCount_antiPair_32_to_35_le_sub_two hi (by omega) ω).2),
    evalYOne_jointPairPoly_eq_univarPoly _ (n := n - 1)
      (fun ω ↦ (meshCount_antiPair_32_to_35_le_sub_two hi (by omega) ω).2),
    evalYOne_jointPairPoly_eq_univarPoly _ (n := n - 2)
      (fun ω ↦ (meshCount_antiPair_32_to_35_le_sub_two hi (by omega) ω).2)] at hy
  rw [hy]
  simp only [map_sub, map_one, map_ofNat]
  ring

/-- Univariate initial counts `T_{2,0} = 2`, `T_{3,0} = 5`, `T_{3,1} = 1` for every component of
`A33`–`A36`. -/
theorem meshCountDist_antiPair_32_to_35_initial {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) :
    MeshPattern.meshCountDist 2 p 0 = 2 ∧
      MeshPattern.meshCountDist 3 p 0 = 5 ∧
      MeshPattern.meshCountDist 3 p 1 = 1 := by
  have heq := (MeshPattern.isEquidistributed_def _ _).mp
    (isEquidistributed_pairA33_fst_antiPair_32_to_35 hi hp)
  simp_rw [← heq]
  have h2 : MeshPattern.meshCountDist 2 pairA33.1 0 = 2 := by decide
  rcases jointMeshCount_pairA33_small with ⟨_, _, _, _, _, h30, h31⟩
  exact ⟨h2, h30, h31⟩

/-- Out-of-range vanishing `T_{n,k} = 0` for `2 ≤ n` and `n - 1 ≤ k` on every component of
`A33`–`A36`. -/
theorem meshCountDist_antiPair_32_to_35_eq_zero_of_ge {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2)
    {n k : ℕ} (hn : 2 ≤ n) (hk : n - 1 ≤ k) :
    MeshPattern.meshCountDist n p k = 0 := by
  rw [MeshPattern.meshCountDist_def]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ω _ hω ↦ ?_)
  have hb := meshCount_antiPair_32_to_35_le_sub_two hi hn ω
  rcases hp with rfl | rfl <;> omega

/-- Four-term univariate recurrence `T_{n,k} = (n - 1) T_{n-1,k} + T_{n-1,k-1} + T_{n-2,k} -
T_{n-2,k-1}` over `ℤ` extracted from `univarPoly_antiPair_32_to_35_rec` (`32 ≤ i.val`,
`4 ≤ n`). -/
theorem intCast_meshCountDist_antiPair_32_to_35_rec {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2)
    {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    (MeshPattern.meshCountDist n p k : ℤ) =
      (n - 1 : ℤ) * MeshPattern.meshCountDist (n - 1) p k +
        (if k = 0 then 0 else MeshPattern.meshCountDist (n - 1) p (k - 1)) +
        MeshPattern.meshCountDist (n - 2) p k -
        (if k = 0 then 0 else MeshPattern.meshCountDist (n - 2) p (k - 1)) := by
  have hpoly := univarPoly_antiPair_32_to_35_rec hi hp hn
  rw [univarPoly_antiPair_32_to_35_eq_univarGenPoly hi hp (by omega),
    univarPoly_antiPair_32_to_35_eq_univarGenPoly hi hp (by omega),
    univarPoly_antiPair_32_to_35_eq_univarGenPoly hi hp (by omega)] at hpoly
  have hc := congrArg (fun f : Polynomial ℤ ↦ f.coeff k) hpoly
  cases k with
  | zero =>
    simp only [add_mul, sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, MeshPattern.coeff_univarGenPoly,
      ↓reduceIte, Nat.cast_zero] at hc ⊢
    rw [hc]; ring
  | succ k =>
    simp only [add_mul, sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, MeshPattern.coeff_univarGenPoly,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hc ⊢
    rw [hc]; ring

/-- Univariate avoidance recurrence `T_{n,0} = (n - 1) T_{n-1,0} + T_{n-2,0}` for every component
of `A33`–`A36` (`32 ≤ i.val`, `4 ≤ n`). -/
theorem meshCountDist_antiPair_32_to_35_zero_rec {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2) {n : ℕ} (hn : 4 ≤ n) :
    MeshPattern.meshCountDist n p 0 =
      (n - 1) * MeshPattern.meshCountDist (n - 1) p 0 +
        MeshPattern.meshCountDist (n - 2) p 0 := by
  have h := intCast_meshCountDist_antiPair_32_to_35_rec hi hp hn 0
  simp only [↓reduceIte, Nat.cast_zero, add_zero, sub_zero] at h
  apply Nat.cast_inj (R := ℤ) |>.mp
  push_cast [show 1 ≤ n by omega]
  exact h

/-- Additive `ℕ` form of the four-term univariate recurrence at `k + 1` (`32 ≤ i.val`,
`4 ≤ n`). -/
theorem meshCountDist_antiPair_32_to_35_succ_add {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2)
    {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n p (k + 1) + MeshPattern.meshCountDist (n - 2) p k =
      (n - 1) * MeshPattern.meshCountDist (n - 1) p (k + 1) +
        MeshPattern.meshCountDist (n - 1) p k +
        MeshPattern.meshCountDist (n - 2) p (k + 1) := by
  have h := intCast_meshCountDist_antiPair_32_to_35_rec hi hp hn (k + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
  apply Nat.cast_inj (R := ℤ) |>.mp
  push_cast [show 1 ≤ n by omega]
  rw [h]; ring

/-- Subtractive `ℕ` form of the four-term univariate recurrence at `k + 1` (`32 ≤ i.val`,
`4 ≤ n`). -/
theorem meshCountDist_antiPair_32_to_35_succ_rec {i : Fin 36} (hi : 32 ≤ i.val)
    {p : MeshPattern} (hp : p = (antiPair i).1 ∨ p = (antiPair i).2)
    {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n p (k + 1) =
      (n - 1) * MeshPattern.meshCountDist (n - 1) p (k + 1) +
        MeshPattern.meshCountDist (n - 1) p k +
        MeshPattern.meshCountDist (n - 2) p (k + 1) -
        MeshPattern.meshCountDist (n - 2) p k := by
  have h := meshCountDist_antiPair_32_to_35_succ_add hi hp hn k; omega

end Papers.arxiv_2501_00357
