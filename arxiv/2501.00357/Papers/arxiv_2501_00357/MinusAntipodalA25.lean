module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings",
   arXiv:2501.00357, https://arxiv.org/abs/2501.00357. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00357.Patterns
public import Papers.arxiv_2501_00357.Insertion
import Mathlib.Tactic.FinCases

/-!
# Minus-Antipodal Pairs `A25`–`A32`: Dihedral Orbit and `insertMax` Transitions

Dihedral equidistributions linking the minus-antipodal `(123, 321)` mesh pattern pairs `A25`–`A32`,
together with exact largest-element slot-insertion transition formulas for both components of
`pairA25` from Shuzhen Lv and Philip B. Zhang (`arXiv:2501.00357`, `mesh_pattern_123_321-r2.tex`).

## Main declarations

- `Papers.arxiv_2501_00357.pairA25_dihedral_chains`,
  `Papers.arxiv_2501_00357.sameJointDist_pairA25_or_swap`: dihedral chains linking `A25`–`A32`.
- `Papers.arxiv_2501_00357.top_row_unshaded_pairA25_fst`,
  `Papers.arxiv_2501_00357.top_row_unshaded_pairA25_snd`,
  `Papers.arxiv_2501_00357.meshCount_insertMax_pairA25_fst`,
  `Papers.arxiv_2501_00357.meshCount_insertMax_pairA25_snd`: exact slot-insertion transitions
  for `pairA25.1` and `pairA25.2`.

## Source correspondence

Corresponds to `mesh_pattern_123_321-r2.tex` (`arXiv:2501.00357`,
lines 1353–1386) in the proof of `\label{thm-pairs-A25-32}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-! ### 1. Dihedral orbit for minus-antipodal pairs `A25`–`A32` -/

private lemma sameJointDist_of_complement {p₁ p₂ q₁ q₂ : MeshPattern}
    (h1 : p₁.complement = q₁) (h2 : p₂.complement = q₂) : MeshPattern.SameJointDist p₁ p₂ q₁ q₂ :=
  h1 ▸ h2 ▸ MeshPattern.sameJointDist_complement p₁ p₂
private lemma sameJointDist_of_reverse {p₁ p₂ q₁ q₂ : MeshPattern}
    (h1 : p₁.reverse = q₁) (h2 : p₂.reverse = q₂) : MeshPattern.SameJointDist p₁ p₂ q₁ q₂ :=
  h1 ▸ h2 ▸ MeshPattern.sameJointDist_reverse p₁ p₂
private lemma sameJointDist_of_inv {p₁ p₂ q₁ q₂ : MeshPattern}
    (h1 : p₁.inv = q₁) (h2 : p₂.inv = q₂) : MeshPattern.SameJointDist p₁ p₂ q₁ q₂ :=
  h1 ▸ h2 ▸ MeshPattern.sameJointDist_inv p₁ p₂

/-- Dihedral chains `A25 →r A32 →c A27 →r A28` and `A25 →i A30 →c A29 →r A31 →c A26` linking
`pairA25` to `pairA26`..`pairA32` via `reverse`, `complement`, and `inv`. -/
theorem pairA25_dihedral_chains :
    (pairA25.1.reverse = pairA32.2 ∧ pairA25.2.reverse = pairA32.1) ∧
    (pairA32.2.complement = pairA27.1 ∧ pairA32.1.complement = pairA27.2) ∧
    (pairA27.1.reverse = pairA28.2 ∧ pairA27.2.reverse = pairA28.1) ∧
    (pairA25.1.inv = pairA30.1 ∧ pairA25.2.inv = pairA30.2) ∧
    (pairA30.1.complement = pairA29.2 ∧ pairA30.2.complement = pairA29.1) ∧
    (pairA29.2.reverse = pairA31.1 ∧ pairA29.1.reverse = pairA31.2) ∧
    (pairA31.1.complement = pairA26.2 ∧ pairA31.2.complement = pairA26.1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)

/-- Every pair `antiPair i` in `A25`–`A32` (`24 ≤ i.val < 32`) has the same joint distribution as
`pairA25` up to swapping components. -/
theorem sameJointDist_pairA25_or_swap (i : Fin 36) (hi1 : 24 ≤ i.val) (hi2 : i.val < 32) :
    MeshPattern.SameJointDist pairA25.1 pairA25.2 (antiPair i).1 (antiPair i).2 ∨
      MeshPattern.SameJointDist pairA25.1 pairA25.2 (antiPair i).2 (antiPair i).1 := by
  rcases pairA25_dihedral_chains with
    ⟨⟨h32a, h32b⟩, ⟨h27a, h27b⟩, ⟨h28a, h28b⟩, ⟨h30a, h30b⟩, ⟨h29a, h29b⟩, ⟨h31a, h31b⟩,
     ⟨h26a, h26b⟩⟩
  have h32s := sameJointDist_of_reverse h32a h32b
  have h27 := h32s.trans (sameJointDist_of_complement h27a h27b)
  have h28s := h27.trans (sameJointDist_of_reverse h28a h28b)
  have h30 := sameJointDist_of_inv h30a h30b
  have h29s := h30.trans (sameJointDist_of_complement h29a h29b)
  have h31 := h29s.trans (sameJointDist_of_reverse h31a h31b)
  have h26s := h31.trans (sameJointDist_of_complement h26a h26b)
  (fin_cases i <;> dsimp only at * <;> try omega)
  exacts [Or.inl (MeshPattern.SameJointDist.refl _ _), Or.inr h26s, Or.inl h27, Or.inr h28s,
    Or.inr h29s, Or.inl h30, Or.inl h31, Or.inr h32s]

/-! ### 2. Exact slot-insertion transitions for `pairA25` -/

/-- Every top-row box `(x, 3)` is unshaded in `pairA25.1`. -/
theorem top_row_unshaded_pairA25_fst :
    ∀ x : Fin (pairA25.1.pattern.size + 1),
      (x, Fin.last pairA25.1.pattern.size) ∉ pairA25.1.shaded := fun x ↦
  (mem_shaded_fst_antiPair 24 (x, Fin.last 3)).not.mpr (by fin_cases x <;> decide)

/-- Every top-row box `(x, 3)` is unshaded in `pairA25.2`. -/
theorem top_row_unshaded_pairA25_snd :
    ∀ x : Fin (pairA25.2.pattern.size + 1),
      (x, Fin.last pairA25.2.pattern.size) ∉ pairA25.2.shaded := fun x ↦
  (mem_shaded_snd_antiPair 24 (x, Fin.last 3)).not.mpr (by fin_cases x <;> decide)

private lemma antiBoxes24_col0 {y : ℕ} (hy : y < 3) : (0, y) ∈ antiBoxes 24 := by
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;> decide
private lemma antiBoxes24_col3 {y : ℕ} (hy : y < 3) : (3, y) ∈ antiBoxes 24 := by
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;> decide
private lemma antiBoxes24_col1_pos {y : ℕ} (hy0 : 0 < y) (hy3 : y < 3) :
    (1, y) ∈ antiBoxes 24 := by
  rcases (by omega : y = 1 ∨ y = 2) with rfl | rfl <;> decide
private lemma antiBoxes24_col2 (y : ℕ) : (2, y) ∉ antiBoxes 24 := by
  have h24 : antiBoxes 24 = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2)] :=
    rfl
  rw [h24]; simp
private lemma antiBoxes24_box10 : (1, 0) ∉ antiBoxes 24 := by decide

private lemma meshBox_notMem_pairA25_fst {N : ℕ} (e : Fin pairA25.1.pattern.size ↪o Fin N)
    (ω : Equiv.Perm (Fin N)) (q : Fin N) :
    Equiv.Perm.meshBox e ω q ∉ pairA25.1.shaded ↔
      ((Equiv.Perm.meshBoxX e q).val, (Equiv.Perm.meshBoxY e ω q).val) ∉ antiBoxes 24 := by
  rw [Equiv.Perm.meshBox_def]; exact (mem_shaded_fst_antiPair 24 _).not
private lemma meshBox_notMem_pairA25_snd {N : ℕ} (e : Fin pairA25.2.pattern.size ↪o Fin N)
    (ω : Equiv.Perm (Fin N)) (q : Fin N) :
    Equiv.Perm.meshBox e ω q ∉ pairA25.2.shaded ↔
      ((Equiv.Perm.meshBoxX e q).val, (Equiv.Perm.meshBoxY e ω q).val) ∉ antiBoxes 24 := by
  rw [Equiv.Perm.meshBox_def]; exact (mem_shaded_snd_antiPair 24 _).not

private abbrev i0Fst : Fin pairA25.1.pattern.size := ⟨0, by decide⟩
private abbrev i1Fst : Fin pairA25.1.pattern.size := ⟨1, by decide⟩
private abbrev i2Fst : Fin pairA25.1.pattern.size := ⟨2, by decide⟩
private abbrev i0Snd : Fin pairA25.2.pattern.size := ⟨0, by decide⟩
private abbrev i1Snd : Fin pairA25.2.pattern.size := ⟨1, by decide⟩
private abbrev i2Snd : Fin pairA25.2.pattern.size := ⟨2, by decide⟩

private lemma fin3_cases_fst (t : Fin pairA25.1.pattern.size) :
    t = i0Fst ∨ t = i1Fst ∨ t = i2Fst := by
  rcases t with ⟨v, hv⟩; change v < 3 at hv
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> simp [i0Fst, i1Fst, i2Fst]
private lemma fin3_cases_snd (t : Fin pairA25.2.pattern.size) :
    t = i0Snd ∨ t = i1Snd ∨ t = i2Snd := by
  rcases t with ⟨v, hv⟩; change v < 3 at hv
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> simp [i0Snd, i1Snd, i2Snd]

private def mkFin3OrderEmb {N : ℕ} (a b c : Fin N) (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun i : Fin 3 ↦ match i.val with | 0 => a | 1 => b | _ => c)
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only <;>
        first | exact absurd hij (by decide) | exact hab | exact hbc | exact hab.trans hbc
private def mkOrderEmb3 {k N : ℕ} (hk : k = 3) (a b c : Fin N) (hab : a < b) (hbc : b < c) :
    Fin k ↪o Fin N :=
  (Fin.castOrderIso hk).toOrderEmbedding.trans (mkFin3OrderEmb a b c hab hbc)
@[simp] private lemma mkOrderEmb3_apply_zero {k N : ℕ} (hk : k = 3) (a b c : Fin N) (hab : a < b)
    (hbc : b < c) (h0 : 0 < k) : mkOrderEmb3 hk a b c hab hbc ⟨0, h0⟩ = a := by subst hk; rfl
@[simp] private lemma mkOrderEmb3_apply_one {k N : ℕ} (hk : k = 3) (a b c : Fin N) (hab : a < b)
    (hbc : b < c) (h1 : 1 < k) : mkOrderEmb3 hk a b c hab hbc ⟨1, h1⟩ = b := by subst hk; rfl
@[simp] private lemma mkOrderEmb3_apply_two {k N : ℕ} (hk : k = 3) (a b c : Fin N) (hab : a < b)
    (hbc : b < c) (h2 : 2 < k) : mkOrderEmb3 hk a b c hab hbc ⟨2, h2⟩ = c := by subst hk; rfl

private lemma mem_map_mkOrderEmb3_iff {k N : ℕ} (hk : k = 3) {a b c : Fin N} (hab : a < b)
    (hbc : b < c) (q : Fin N) :
    q ∈ Finset.univ.map (mkOrderEmb3 hk a b c hab hbc).toEmbedding ↔ q = a ∨ q = b ∨ q = c := by
  subst hk; simp only [Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ t : Fin 3, mkFin3OrderEmb a b c hab hbc t = q) ↔ _
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, ?_⟩
  · fin_cases t <;> [exact Or.inl ht.symm; exact Or.inr (Or.inl ht.symm);
      exact Or.inr (Or.inr ht.symm)]
  · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

private lemma val_meshBoxX_eq_zero {k N : ℕ} (hk : k = 3) (e : Fin k ↪o Fin N) {q : Fin N}
    (h0 : 0 < k) (hq : q < e ⟨0, h0⟩) : (Equiv.Perm.meshBoxX e q).val = 0 := by
  subst hk; suffices h : Equiv.Perm.meshBoxX e q = 0 from congrArg Fin.val h
  rw [Equiv.Perm.meshBoxX_eq_iff]; refine ⟨fun t ht ↦ absurd ht (by simp), fun t _ ↦ ?_⟩
  exact le_of_lt (lt_of_lt_of_le hq (e.monotone (Fin.zero_le t)))
private lemma val_meshBoxX_eq_one {k N : ℕ} (hk : k = 3) (e : Fin k ↪o Fin N) {q : Fin N}
    (h0 : 0 < k) (h1 : 1 < k) (hq0 : e ⟨0, h0⟩ < q) (hq1 : q < e ⟨1, h1⟩) :
    (Equiv.Perm.meshBoxX e q).val = 1 := by
  subst hk; suffices h : Equiv.Perm.meshBoxX e q = 1 from congrArg Fin.val h
  rw [Equiv.Perm.meshBoxX_eq_iff]; refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · fin_cases t <;> [exact hq0; exact absurd ht (by decide); exact absurd ht (by decide)]
  · fin_cases t <;> [exact absurd ht (by decide); exact le_of_lt hq1;
      exact le_of_lt (hq1.trans (e.strictMono (by decide : (1 : Fin 3) < 2)))]
private lemma val_meshBoxX_eq_two {k N : ℕ} (hk : k = 3) (e : Fin k ↪o Fin N) {q : Fin N}
    (h1 : 1 < k) (h2 : 2 < k) (hq1 : e ⟨1, h1⟩ < q) (hq2 : q < e ⟨2, h2⟩) :
    (Equiv.Perm.meshBoxX e q).val = 2 := by
  subst hk; suffices h : Equiv.Perm.meshBoxX e q = 2 from congrArg Fin.val h
  rw [Equiv.Perm.meshBoxX_eq_iff]; refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · fin_cases t <;> [exact (e.strictMono (by decide : (0 : Fin 3) < 1)).trans hq1; exact hq1;
      exact absurd ht (by decide)]
  · fin_cases t <;> [exact absurd ht (by decide); exact absurd ht (by decide); exact le_of_lt hq2]
private lemma val_meshBoxX_eq_three {k N : ℕ} (hk : k = 3) (e : Fin k ↪o Fin N) {q : Fin N}
    (h2 : 2 < k) (hq : e ⟨2, h2⟩ < q) : (Equiv.Perm.meshBoxX e q).val = 3 := by
  subst hk; suffices h : Equiv.Perm.meshBoxX e q = 3 from congrArg Fin.val h
  rw [Equiv.Perm.meshBoxX_eq_iff]
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ by fin_cases t <;> exact absurd ht (by decide)⟩
  fin_cases t <;> [exact (e.strictMono (by decide : (0 : Fin 3) < 2)).trans hq;
    exact (e.strictMono (by decide : (1 : Fin 3) < 2)).trans hq; exact hq]
private lemma val_meshBoxY_lt_three {k n : ℕ} (hk : k = 3) {s : Fin (n + 1)}
    (π' : Equiv.Perm (Fin n)) {e : Fin k ↪o Fin (n + 1)} (hs : s ∈ Set.range e)
    (q : Fin (n + 1)) : (Equiv.Perm.meshBoxY e (insertMax s π') q).val < 3 := by
  have h := Fin.lt_def.mp (meshBoxY_lt_last_of_mem_range π' hs q)
  rw [Fin.val_last] at h; exact hk ▸ h

private lemma isOrderIsomorphic_fst_of_lt {α : Type*} [Preorder α]
    {f : Fin pairA25.1.pattern.size → α} (h01 : f i0Fst < f i1Fst) (h12 : f i1Fst < f i2Fst) :
    IsOrderIsomorphic f pairA25.1.pattern.perm :=
  (isOrderIsomorphic_def (f : Fin 3 → α) PatternPerm.perm123.perm).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first | decide | exact absurd h (by decide) | exact h01 | exact h12 | exact h01.trans h12 |
        exact absurd h (lt_irrefl _) | exact absurd h (lt_asymm h01) |
        exact absurd h (lt_asymm h12) | exact absurd h (lt_asymm (h01.trans h12))
private lemma isOrderIsomorphic_snd_of_gt {α : Type*} [Preorder α]
    {f : Fin pairA25.2.pattern.size → α} (h21 : f i2Snd < f i1Snd) (h10 : f i1Snd < f i0Snd) :
    IsOrderIsomorphic f pairA25.2.pattern.perm :=
  (isOrderIsomorphic_def (f : Fin 3 → α) PatternPerm.perm321.perm).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first | decide | exact absurd h (by decide) | exact h21 | exact h10 | exact h21.trans h10 |
        exact absurd h (lt_irrefl _) | exact absurd h (lt_asymm h21) |
        exact absurd h (lt_asymm h10) | exact absurd h (lt_asymm (h21.trans h10))

private lemma size_fst_pairA25 : pairA25.1.pattern.size = 3 := size_pattern_fst_antiPair 24
private lemma size_snd_pairA25 : pairA25.2.pattern.size = 3 := size_pattern_snd_antiPair 24

private lemma meshEmbedding_pairA25_fst_endpoints {d : ℕ} {s : Fin (d + 1 + 1)}
    {π' : Equiv.Perm (Fin (d + 1))}
    (m : Equiv.Perm.MeshEmbedding pairA25.1 (insertMax s π')) (hm : s ∈ m.img) :
    s = Fin.last (d + 1) ∧ m i0Fst = 0 ∧ m i2Fst = Fin.last (d + 1) := by
  have hm2 : m i2Fst = s := meshEmbedding_apply_two_of_mem_img_perm123 rfl m hm
  have hs_range : s ∈ Set.range m.toOrderEmbedding := ⟨i2Fst, hm2⟩
  have hsl : s = Fin.last (d + 1) := by
    by_contra hnel
    have hlt : m i2Fst < Fin.last (d + 1) := lt_of_le_of_ne (Fin.le_last _) (hm2.symm ▸ hnel)
    have hnot : Fin.last (d + 1) ∉ m.img := by
      rw [Equiv.Perm.MeshEmbedding.mem_img]; rintro ⟨t, ht⟩
      rcases fin3_cases_fst t with rfl | rfl | rfl
      · exact ne_of_lt ((m.strictMono (by decide : i0Fst < i2Fst)).trans hlt) ht
      · exact ne_of_lt ((m.strictMono (by decide : i1Fst < i2Fst)).trans hlt) ht
      · exact ne_of_lt hlt ht
    have hx := val_meshBoxX_eq_three size_fst_pairA25 m.toOrderEmbedding (by decide) hlt
    have hav := (meshBox_notMem_pairA25_fst m.toOrderEmbedding (insertMax s π')
      (Fin.last (d + 1))).mp (m.meshBox_notMem_shaded hnot)
    rw [hx] at hav
    exact hav (antiBoxes24_col3
      (val_meshBoxY_lt_three size_fst_pairA25 π' hs_range (Fin.last (d + 1))))
  have hm0 : m i0Fst = 0 := by
    by_contra hne0
    have hpos : (0 : Fin (d + 1 + 1)) < m i0Fst := Fin.pos_iff_ne_zero.mpr hne0
    have hnot : (0 : Fin (d + 1 + 1)) ∉ m.img := by
      rw [Equiv.Perm.MeshEmbedding.mem_img]; rintro ⟨t, ht⟩
      rcases fin3_cases_fst t with rfl | rfl | rfl
      · exact ne_of_gt hpos ht
      · exact ne_of_gt (hpos.trans (m.strictMono (by decide : i0Fst < i1Fst))) ht
      · exact ne_of_gt (hpos.trans (m.strictMono (by decide : i0Fst < i2Fst))) ht
    have hx := val_meshBoxX_eq_zero size_fst_pairA25 m.toOrderEmbedding (by decide) hpos
    have hav := (meshBox_notMem_pairA25_fst m.toOrderEmbedding (insertMax s π') 0).mp
      (m.meshBox_notMem_shaded hnot)
    rw [hx] at hav
    exact hav (antiBoxes24_col0 (val_meshBoxY_lt_three size_fst_pairA25 π' hs_range 0))
  exact ⟨hsl, hm0, hsl ▸ hm2⟩

private lemma meshEmbedding_pairA25_snd_endpoints {d : ℕ} {s : Fin (d + 1 + 1)}
    {π' : Equiv.Perm (Fin (d + 1))}
    (m : Equiv.Perm.MeshEmbedding pairA25.2 (insertMax s π')) (hm : s ∈ m.img) :
    s = 0 ∧ m i0Snd = 0 ∧ m i2Snd = Fin.last (d + 1) := by
  have hm0 : m i0Snd = s := meshEmbedding_apply_zero_of_mem_img_perm321 rfl m hm
  have hs_range : s ∈ Set.range m.toOrderEmbedding := ⟨i0Snd, hm0⟩
  have hs0 : s = 0 := by
    by_contra hne0
    have hpos : (0 : Fin (d + 1 + 1)) < m i0Snd := Fin.pos_iff_ne_zero.mpr (hm0.symm ▸ hne0)
    have hnot : (0 : Fin (d + 1 + 1)) ∉ m.img := by
      rw [Equiv.Perm.MeshEmbedding.mem_img]; rintro ⟨t, ht⟩
      rcases fin3_cases_snd t with rfl | rfl | rfl
      · exact ne_of_gt hpos ht
      · exact ne_of_gt (hpos.trans (m.strictMono (by decide : i0Snd < i1Snd))) ht
      · exact ne_of_gt (hpos.trans (m.strictMono (by decide : i0Snd < i2Snd))) ht
    have hx := val_meshBoxX_eq_zero size_snd_pairA25 m.toOrderEmbedding (by decide) hpos
    have hav := (meshBox_notMem_pairA25_snd m.toOrderEmbedding (insertMax s π') 0).mp
      (m.meshBox_notMem_shaded hnot)
    rw [hx] at hav
    exact hav (antiBoxes24_col0 (val_meshBoxY_lt_three size_snd_pairA25 π' hs_range 0))
  have hm2 : m i2Snd = Fin.last (d + 1) := by
    by_contra hnel
    have hlt : m i2Snd < Fin.last (d + 1) := lt_of_le_of_ne (Fin.le_last _) hnel
    have hnot : Fin.last (d + 1) ∉ m.img := by
      rw [Equiv.Perm.MeshEmbedding.mem_img]; rintro ⟨t, ht⟩
      rcases fin3_cases_snd t with rfl | rfl | rfl
      · exact ne_of_lt ((m.strictMono (by decide : i0Snd < i2Snd)).trans hlt) ht
      · exact ne_of_lt ((m.strictMono (by decide : i1Snd < i2Snd)).trans hlt) ht
      · exact ne_of_lt hlt ht
    have hx := val_meshBoxX_eq_three size_snd_pairA25 m.toOrderEmbedding (by decide) hlt
    have hav := (meshBox_notMem_pairA25_snd m.toOrderEmbedding (insertMax s π')
      (Fin.last (d + 1))).mp (m.meshBox_notMem_shaded hnot)
    rw [hx] at hav
    exact hav (antiBoxes24_col3
      (val_meshBoxY_lt_three size_snd_pairA25 π' hs_range (Fin.last (d + 1))))
  exact ⟨hs0, hs0 ▸ hm0, hm2⟩

/-- Exact `insertMax` transition for `pairA25.1`: inserting `Fin.last (d + 1)` at slot `s` into
`π' : Perm (Fin (d + 1))` creates a unique new occurrence of `pairA25.1` when `s = Fin.last (d + 1)`
and `maxPos π' ≠ 0`, and preserves `meshCount pairA25.1` otherwise. -/
theorem meshCount_insertMax_pairA25_fst {d : ℕ} (s : Fin (d + 2))
    (π' : Equiv.Perm (Fin (d + 1))) :
    (insertMax s π').meshCount pairA25.1 =
      π'.meshCount pairA25.1 + if s = Fin.last (d + 1) ∧ maxPos π' ≠ 0 then 1 else 0 := by
  by_cases hcond : (s : Fin (d + 1 + 1)) = Fin.last (d + 1) ∧ maxPos π' ≠ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; rcases hcond with ⟨hs, hmax⟩; rw [hs]
    refine meshCount_insertMax_eq_succ_of_top_row_unshaded_of_existsUnique
      top_row_unshaded_pairA25_fst (Fin.last (d + 1)) π' ?_
    let S : Finset (Fin (d + 1)) := Finset.univ.filter fun j : Fin (d + 1) ↦ π' 0 < π' j
    have hS : S.Nonempty := ⟨maxPos π', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [apply_maxPos]; exact apply_lt_last_of_ne_maxPos hmax.symm⟩⟩
    let j₀ := S.min' hS
    have hj₀_gt : π' 0 < π' j₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have h01 : (0 : Fin (d + 1 + 1)) < j₀.castSucc := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_castSucc]
      exact Nat.pos_of_ne_zero fun h0 ↦
        absurd (congrArg π' (Fin.ext (show j₀.val = (0 : Fin (d + 1)).val from h0)) ▸ hj₀_gt)
          (lt_irrefl _)
    have h12 : j₀.castSucc < Fin.last (d + 1) := Fin.castSucc_lt_last j₀
    have hω0 : insertMax (Fin.last (d + 1)) π' 0 = (π' 0).castSucc := by
      have h := insertMax_last_castSucc π' 0
      rwa [show (0 : Fin (d + 1)).castSucc = (0 : Fin (d + 1 + 1)) from rfl] at h
    let e₀ := mkOrderEmb3 size_fst_pairA25 0 j₀.castSucc (Fin.last (d + 1)) h01 h12
    let m₀ : Equiv.Perm.MeshEmbedding pairA25.1 (insertMax (Fin.last (d + 1)) π') :=
      { toOrderEmbedding := e₀
        orderIso_values := isOrderIsomorphic_fst_of_lt
          (by change insertMax (Fin.last (d + 1)) π' (e₀ i0Fst) <
                insertMax (Fin.last (d + 1)) π' (e₀ i1Fst)
              dsimp only [e₀]; rw [mkOrderEmb3_apply_zero, mkOrderEmb3_apply_one, hω0,
                insertMax_last_castSucc, Fin.castSucc_lt_castSucc_iff]; exact hj₀_gt)
          (by change insertMax (Fin.last (d + 1)) π' (e₀ i1Fst) <
                insertMax (Fin.last (d + 1)) π' (e₀ i2Fst)
              dsimp only [e₀]; rw [mkOrderEmb3_apply_one, mkOrderEmb3_apply_two,
                insertMax_last_castSucc, insertMax_last_last]; exact Fin.castSucc_lt_last _)
        avoids_shaded := fun q hq ↦ by
          rw [meshBox_notMem_pairA25_fst]; dsimp only [e₀] at hq ⊢
          rw [mem_map_mkOrderEmb3_iff] at hq; push Not at hq
          rcases hq with ⟨hq0, hqj, hql⟩; obtain ⟨u, rfl⟩ := Fin.eq_castSucc_of_ne_last hql
          have huj : u ≠ j₀ := fun h ↦ hqj (congrArg Fin.castSucc h)
          rcases lt_or_gt_of_ne huj with hlt | hgt
          · have hu_lt : π' u < π' 0 := lt_of_le_of_ne
              (not_lt.mp fun hg ↦ not_le_of_gt hlt
                (S.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)))
              fun heq ↦ hq0 (by rw [π'.injective heq]; rfl)
            have hx : (Equiv.Perm.meshBoxX (mkOrderEmb3 size_fst_pairA25 0 j₀.castSucc
                (Fin.last (d + 1)) h01 h12) u.castSucc).val = 1 :=
              val_meshBoxX_eq_one size_fst_pairA25 _ (by decide) (by decide)
                (by rw [mkOrderEmb3_apply_zero]; exact Fin.pos_iff_ne_zero.mpr hq0)
                (by rw [mkOrderEmb3_apply_one]; exact Fin.castSucc_lt_castSucc_iff.mpr hlt)
            have hy : (Equiv.Perm.meshBoxY (mkOrderEmb3 size_fst_pairA25 0 j₀.castSucc
                (Fin.last (d + 1)) h01 h12) (insertMax (Fin.last (d + 1)) π') u.castSucc).val =
                0 := by
              rw [Equiv.Perm.val_meshBoxY, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro t _; rcases fin3_cases_fst t with rfl | rfl | rfl
              · rw [mkOrderEmb3_apply_zero, hω0, insertMax_last_castSucc,
                  Fin.castSucc_lt_castSucc_iff]
                exact not_lt_of_gt hu_lt
              · rw [mkOrderEmb3_apply_one, insertMax_last_castSucc, insertMax_last_castSucc,
                  Fin.castSucc_lt_castSucc_iff]
                exact not_lt_of_gt (hu_lt.trans hj₀_gt)
              · rw [mkOrderEmb3_apply_two, insertMax_last_last, insertMax_last_castSucc]
                exact not_lt_of_gt (Fin.castSucc_lt_last _)
            rw [hx, hy]; exact antiBoxes24_box10
          · have hx : (Equiv.Perm.meshBoxX (mkOrderEmb3 size_fst_pairA25 0 j₀.castSucc
                (Fin.last (d + 1)) h01 h12) u.castSucc).val = 2 :=
              val_meshBoxX_eq_two size_fst_pairA25 _ (by decide) (by decide)
                (by rw [mkOrderEmb3_apply_one]; exact Fin.castSucc_lt_castSucc_iff.mpr hgt)
                (by rw [mkOrderEmb3_apply_two]; exact Fin.castSucc_lt_last u)
            rw [hx]; exact antiBoxes24_col2 _ }
    refine ⟨m₀, Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨i2Fst, mkOrderEmb3_apply_two _ _ _ _ _ _ _⟩,
      fun m hm ↦ ?_⟩
    rcases meshEmbedding_pairA25_fst_endpoints m hm with ⟨_, hm0, hm2⟩
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last
      (ne_of_lt (lt_of_lt_of_eq (m.strictMono (by decide : i1Fst < i2Fst)) hm2))
    have hj' : m i1Fst = j.castSucc := hj.symm
    have h0j : insertMax (Fin.last (d + 1)) π' (m i0Fst) <
        insertMax (Fin.last (d + 1)) π' (m i1Fst) :=
      (m.orderIso_values i0Fst i1Fst).mpr (by decide)
    rw [hm0, hj', hω0, insertMax_last_castSucc, Fin.castSucc_lt_castSucc_iff] at h0j
    have hj_eq : j = j₀ := by
      by_contra hne
      have hj₀_lt : j₀ < j := lt_of_le_of_ne
        (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0j⟩)) (Ne.symm hne)
      have hnot : j₀.castSucc ∉ m.img := by
        rw [Equiv.Perm.MeshEmbedding.mem_img]; rintro ⟨t, ht⟩
        rcases fin3_cases_fst t with rfl | rfl | rfl
        · exact ne_of_lt h01 (hm0.symm.trans ht)
        · exact ne_of_gt hj₀_lt (Fin.castSucc_inj.mp (hj'.symm.trans ht))
        · exact ne_of_gt h12 (hm2.symm.trans ht)
      have hx := val_meshBoxX_eq_one size_fst_pairA25 m.toOrderEmbedding (by decide) (by decide)
        (hm0.symm ▸ h01) (hj'.symm ▸ Fin.castSucc_lt_castSucc_iff.mpr hj₀_lt)
      have hy_pos : 0 < (Equiv.Perm.meshBoxY m.toOrderEmbedding
          (insertMax (Fin.last (d + 1)) π') j₀.castSucc).val := by
        rw [Equiv.Perm.val_meshBoxY, Finset.card_pos]
        exact ⟨i0Fst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change insertMax (Fin.last (d + 1)) π' (m i0Fst) <
            insertMax (Fin.last (d + 1)) π' j₀.castSucc
          rw [hm0, hω0, insertMax_last_castSucc, Fin.castSucc_lt_castSucc_iff]; exact hj₀_gt⟩⟩
      have hav := (meshBox_notMem_pairA25_fst m.toOrderEmbedding
        (insertMax (Fin.last (d + 1)) π') j₀.castSucc).mp (m.meshBox_notMem_shaded hnot)
      rw [hx] at hav
      exact hav (antiBoxes24_col1_pos hy_pos
        (val_meshBoxY_lt_three size_fst_pairA25 π' ⟨i2Fst, hm2⟩ j₀.castSucc))
    apply Equiv.Perm.MeshEmbedding.ext; intro t
    rcases fin3_cases_fst t with rfl | rfl | rfl
    · exact hm0.trans (mkOrderEmb3_apply_zero _ _ _ _ _ _ _).symm
    · exact (hj'.trans (congrArg Fin.castSucc hj_eq)).trans
        (mkOrderEmb3_apply_one _ _ _ _ _ _ _).symm
    · exact hm2.trans (mkOrderEmb3_apply_two _ _ _ _ _ _ _).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, add_zero]
    refine meshCount_insertMax_eq_of_top_row_unshaded_of_forall_notMem
      top_row_unshaded_pairA25_fst (s : Fin (d + 1 + 1)) π' fun m hm ↦ ?_
    rcases meshEmbedding_pairA25_fst_endpoints m hm with ⟨hs, hm0, hm2⟩
    have hπ0 : π' 0 = Fin.last d := maxPos_eq_iff.mp (by by_contra h0; exact hcond ⟨hs, h0⟩)
    subst hs
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last
      (ne_of_lt (lt_of_lt_of_eq (m.strictMono (by decide : i1Fst < i2Fst)) hm2))
    have h01 : insertMax (Fin.last (d + 1)) π' (m i0Fst) <
        insertMax (Fin.last (d + 1)) π' (m i1Fst) :=
      (m.orderIso_values i0Fst i1Fst).mpr (by decide)
    have hω0 : insertMax (Fin.last (d + 1)) π' 0 = (π' 0).castSucc := by
      have h := insertMax_last_castSucc π' 0
      rwa [show (0 : Fin (d + 1)).castSucc = (0 : Fin (d + 1 + 1)) from rfl] at h
    rw [hm0, ← hj, hω0, insertMax_last_castSucc, Fin.castSucc_lt_castSucc_iff, hπ0] at h01
    exact not_lt_of_ge (Fin.le_last (π' j)) h01

/-- Exact `insertMax` transition for `pairA25.2`: inserting `Fin.last (d + 1)` at slot `s` into
`π' : Perm (Fin (d + 1))` creates a unique new occurrence of `pairA25.2` when `s = 0` and
`maxPos π' ≠ Fin.last d`, and preserves `meshCount pairA25.2` otherwise. -/
theorem meshCount_insertMax_pairA25_snd {d : ℕ} (s : Fin (d + 2))
    (π' : Equiv.Perm (Fin (d + 1))) :
    (insertMax s π').meshCount pairA25.2 =
      π'.meshCount pairA25.2 + if s = 0 ∧ maxPos π' ≠ Fin.last d then 1 else 0 := by
  by_cases hcond : (s : Fin (d + 1 + 1)) = 0 ∧ maxPos π' ≠ Fin.last d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; rcases hcond with ⟨hs, hmax⟩; rw [hs]
    refine meshCount_insertMax_eq_succ_of_top_row_unshaded_of_existsUnique
      top_row_unshaded_pairA25_snd 0 π' ?_
    let S' : Finset (Fin (d + 1)) :=
      Finset.univ.filter fun j : Fin (d + 1) ↦ π' (Fin.last d) < π' j
    have hS' : S'.Nonempty := ⟨maxPos π', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [apply_maxPos]; exact apply_lt_last_of_ne_maxPos hmax.symm⟩⟩
    let j₀ := S'.min' hS'
    have hj₀_gt : π' (Fin.last d) < π' j₀ := (Finset.mem_filter.mp (S'.min'_mem hS')).2
    have h01 : (0 : Fin (d + 1 + 1)) < j₀.succ := Fin.succ_pos j₀
    have h12 : j₀.succ < Fin.last (d + 1) := by
      rw [Fin.lt_def, Fin.val_succ, Fin.val_last]
      have hne : j₀ ≠ Fin.last d := fun h ↦ absurd (h ▸ hj₀_gt) (lt_irrefl _)
      have hlt : j₀.val < d := lt_of_le_of_ne (Nat.le_of_lt_succ j₀.isLt) fun h ↦ hne (Fin.ext h)
      omega
    have hω2 : insertMax 0 π' (Fin.last (d + 1)) = (π' (Fin.last d)).castSucc := by
      have h := insertMax_zero_succ π' (Fin.last d)
      rwa [Fin.succ_last] at h
    let e₀ := mkOrderEmb3 size_snd_pairA25 0 j₀.succ (Fin.last (d + 1)) h01 h12
    let m₀ : Equiv.Perm.MeshEmbedding pairA25.2 (insertMax 0 π') :=
      { toOrderEmbedding := e₀
        orderIso_values := isOrderIsomorphic_snd_of_gt
          (by change insertMax 0 π' (e₀ i2Snd) < insertMax 0 π' (e₀ i1Snd)
              dsimp only [e₀]; rw [mkOrderEmb3_apply_two, mkOrderEmb3_apply_one, hω2,
                insertMax_zero_succ, Fin.castSucc_lt_castSucc_iff]; exact hj₀_gt)
          (by change insertMax 0 π' (e₀ i1Snd) < insertMax 0 π' (e₀ i0Snd)
              dsimp only [e₀]; rw [mkOrderEmb3_apply_one, mkOrderEmb3_apply_zero,
                insertMax_zero_succ, insertMax_zero_zero]; exact Fin.castSucc_lt_last _)
        avoids_shaded := fun q hq ↦ by
          rw [meshBox_notMem_pairA25_snd]; dsimp only [e₀] at hq ⊢
          rw [mem_map_mkOrderEmb3_iff] at hq; push Not at hq
          rcases hq with ⟨hq0, hqj, hql⟩; obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero hq0
          have huj : u ≠ j₀ := fun h ↦ hqj (congrArg Fin.succ h)
          rcases lt_or_gt_of_ne huj with hlt | hgt
          · have hu_lt : π' u < π' (Fin.last d) := lt_of_le_of_ne
              (not_lt.mp fun hg ↦ not_le_of_gt hlt
                (S'.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)))
              fun heq ↦ hql (by rw [π'.injective heq, Fin.succ_last])
            have hx : (Equiv.Perm.meshBoxX (mkOrderEmb3 size_snd_pairA25 0 j₀.succ
                (Fin.last (d + 1)) h01 h12) u.succ).val = 1 :=
              val_meshBoxX_eq_one size_snd_pairA25 _ (by decide) (by decide)
                (by rw [mkOrderEmb3_apply_zero]; exact Fin.succ_pos u)
                (by rw [mkOrderEmb3_apply_one]; exact Fin.succ_lt_succ_iff.mpr hlt)
            have hy : (Equiv.Perm.meshBoxY (mkOrderEmb3 size_snd_pairA25 0 j₀.succ
                (Fin.last (d + 1)) h01 h12) (insertMax 0 π') u.succ).val = 0 := by
              rw [Equiv.Perm.val_meshBoxY, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro t _; rcases fin3_cases_snd t with rfl | rfl | rfl
              · rw [mkOrderEmb3_apply_zero, insertMax_zero_zero, insertMax_zero_succ]
                exact not_lt_of_gt (Fin.castSucc_lt_last _)
              · rw [mkOrderEmb3_apply_one, insertMax_zero_succ, insertMax_zero_succ,
                  Fin.castSucc_lt_castSucc_iff]
                exact not_lt_of_gt (hu_lt.trans hj₀_gt)
              · rw [mkOrderEmb3_apply_two, hω2, insertMax_zero_succ, Fin.castSucc_lt_castSucc_iff]
                exact not_lt_of_gt hu_lt
            rw [hx, hy]; exact antiBoxes24_box10
          · have hx : (Equiv.Perm.meshBoxX (mkOrderEmb3 size_snd_pairA25 0 j₀.succ
                (Fin.last (d + 1)) h01 h12) u.succ).val = 2 :=
              val_meshBoxX_eq_two size_snd_pairA25 _ (by decide) (by decide)
                (by rw [mkOrderEmb3_apply_one]; exact Fin.succ_lt_succ_iff.mpr hgt)
                (by rw [mkOrderEmb3_apply_two]; exact lt_of_le_of_ne (Fin.le_last u.succ) hql)
            rw [hx]; exact antiBoxes24_col2 _ }
    refine ⟨m₀, Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨i0Snd, mkOrderEmb3_apply_zero _ _ _ _ _ _ _⟩,
      fun m hm ↦ ?_⟩
    rcases meshEmbedding_pairA25_snd_endpoints m hm with ⟨_, hm0, hm2⟩
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero
      (ne_of_gt (lt_of_eq_of_lt hm0.symm (m.strictMono (by decide : i0Snd < i1Snd))))
    have hj' : m i1Snd = j.succ := hj
    have h21 : insertMax 0 π' (m i2Snd) < insertMax 0 π' (m i1Snd) :=
      (m.orderIso_values i2Snd i1Snd).mpr (by decide)
    rw [hm2, hj', hω2, insertMax_zero_succ, Fin.castSucc_lt_castSucc_iff] at h21
    have hj_eq : j = j₀ := by
      by_contra hne
      have hj₀_lt : j₀ < j := lt_of_le_of_ne
        (S'.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21⟩)) (Ne.symm hne)
      have hnot : j₀.succ ∉ m.img := by
        rw [Equiv.Perm.MeshEmbedding.mem_img]; rintro ⟨t, ht⟩
        rcases fin3_cases_snd t with rfl | rfl | rfl
        · exact ne_of_lt h01 (hm0.symm.trans ht)
        · exact ne_of_gt hj₀_lt (Fin.succ_inj.mp (hj'.symm.trans ht))
        · exact ne_of_gt h12 (hm2.symm.trans ht)
      have hx := val_meshBoxX_eq_one size_snd_pairA25 m.toOrderEmbedding (by decide) (by decide)
        (hm0.symm ▸ h01) (hj'.symm ▸ Fin.succ_lt_succ_iff.mpr hj₀_lt)
      have hy_pos : 0 < (Equiv.Perm.meshBoxY m.toOrderEmbedding (insertMax 0 π') j₀.succ).val := by
        rw [Equiv.Perm.val_meshBoxY, Finset.card_pos]
        exact ⟨i2Snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change insertMax 0 π' (m i2Snd) < insertMax 0 π' j₀.succ
          rw [hm2, hω2, insertMax_zero_succ, Fin.castSucc_lt_castSucc_iff]; exact hj₀_gt⟩⟩
      have hav := (meshBox_notMem_pairA25_snd m.toOrderEmbedding (insertMax 0 π') j₀.succ).mp
        (m.meshBox_notMem_shaded hnot)
      rw [hx] at hav
      exact hav (antiBoxes24_col1_pos hy_pos
        (val_meshBoxY_lt_three size_snd_pairA25 π' ⟨i0Snd, hm0⟩ j₀.succ))
    apply Equiv.Perm.MeshEmbedding.ext; intro t
    rcases fin3_cases_snd t with rfl | rfl | rfl
    · exact hm0.trans (mkOrderEmb3_apply_zero _ _ _ _ _ _ _).symm
    · exact (hj'.trans (congrArg Fin.succ hj_eq)).trans
        (mkOrderEmb3_apply_one _ _ _ _ _ _ _).symm
    · exact hm2.trans (mkOrderEmb3_apply_two _ _ _ _ _ _ _).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, add_zero]
    refine meshCount_insertMax_eq_of_top_row_unshaded_of_forall_notMem
      top_row_unshaded_pairA25_snd (s : Fin (d + 1 + 1)) π' fun m hm ↦ ?_
    rcases meshEmbedding_pairA25_snd_endpoints m hm with ⟨hs, hm0, hm2⟩
    have hπl : π' (Fin.last d) = Fin.last d :=
      maxPos_eq_iff.mp (by by_contra hl; exact hcond ⟨hs, hl⟩)
    subst hs
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero
      (ne_of_gt (lt_of_eq_of_lt hm0.symm (m.strictMono (by decide : i0Snd < i1Snd))))
    have h21 : insertMax 0 π' (m i2Snd) < insertMax 0 π' (m i1Snd) :=
      (m.orderIso_values i2Snd i1Snd).mpr (by decide)
    have hω2 : insertMax 0 π' (Fin.last (d + 1)) = (π' (Fin.last d)).castSucc := by
      have h := insertMax_zero_succ π' (Fin.last d)
      rwa [Fin.succ_last] at h
    rw [hm2, hj, hω2, insertMax_zero_succ, Fin.castSucc_lt_castSucc_iff, hπl] at h21
    exact not_lt_of_ge (Fin.le_last (π' j)) h21

end Papers.arxiv_2501_00357
