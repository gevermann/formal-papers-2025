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
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-!
# Recurrence Relations and Boxed-Corner Wilf-Equivalence for Symmetric `(123, 321)` Mesh Pairs

Largest-element slot-insertion recurrences and dihedral reductions under standard Lean axioms for
the symmetric `(123, 321)` mesh pattern pairs `S19`..`S22` in Shuzhen Lv and Philip B. Zhang,
*"Joint equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal
shadings"* (`arXiv:2501.00357v3`, `mesh_pattern_123_321-v3.tex`).

## Main declarations

- `Papers.arxiv_2501_00357.sameJointDist_pairS19_pairS20`,
  `Papers.arxiv_2501_00357.s19CountDesc`, `Papers.arxiv_2501_00357.s19CountAsc`,
  `Papers.arxiv_2501_00357.jointMeshCount_pairS19_eq_add`,
  `Papers.arxiv_2501_00357.meshCount_insertMax_fst_pairS19`,
  `Papers.arxiv_2501_00357.meshCount_insertMax_snd_pairS19`,
  `Papers.arxiv_2501_00357.s19CountDesc_rec`, `Papers.arxiv_2501_00357.s19CountAsc_rec`,
  `Papers.arxiv_2501_00357.s19Count_initial`, `Papers.arxiv_2501_00357.thm_pairs_S19_S20`.
- `Papers.arxiv_2501_00357.sameJointDist_pairS21_pairS22`,
  `Papers.arxiv_2501_00357.avoidFrom`,
  `Papers.arxiv_2501_00357.avoidFrom_insertMax_fst_pairS21`,
  `Papers.arxiv_2501_00357.avoidFrom_insertMax_snd_pairS21`,
  `Papers.arxiv_2501_00357.s21AvoidDesc1`, `Papers.arxiv_2501_00357.s21AvoidAsc1`,
  `Papers.arxiv_2501_00357.s21AvoidDesc2`, `Papers.arxiv_2501_00357.s21AvoidAsc2`,
  `Papers.arxiv_2501_00357.thm_pairs_S21_S22_wilf`.
- `Papers.arxiv_2501_00357.s21LexFirstSwapStep`, `Papers.arxiv_2501_00357.perm3241`,
  `Papers.arxiv_2501_00357.perm4213`, `Papers.arxiv_2501_00357.perm1243`,
  `Papers.arxiv_2501_00357.s21LexFirstSwapStep_not_injective_fin4`.

## Source correspondence

Corresponds to `mesh_pattern_123_321-v3.tex` (`arXiv:2501.00357v3`):
- Subsection 2.3 (lines 746–954), Theorem 1, and Equations (1)–(3):
  `revComplement_fst_pairS19`..`thm_pairs_S19_S20`.
- Subsection 2.4 (lines 956–1101), Conjecture 2, Theorem 3, and Figure 4:
  `revComplement_fst_pairS21`..`s21LexFirstSwapStep_not_injective_fin4`.

## Formalization Notes

In the proof of Theorem 3 (`mesh_pattern_123_321-v3.tex`, lines 983–1101), the
auxiliary map `f : S_n(q_1) → S_n(q_2)` obtained by repeatedly swapping the first and third
entries of the lexicographically first occurrence of `q_2` is not injective at `n = 4`: both
`3241` and `4213` avoid `q_1` and map in one step to `1243 ∈ S_4(q_2)`
(`s21LexFirstSwapStep_not_injective_fin4`). The Wilf-equivalence statement of
Theorem 3 holds unconditionally and is proved via a right-endpoint threshold
slot-insertion recurrence (`avoidFrom`, `thm_pairs_S21_S22_wilf`).
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-! ### 1. Shared lower-left `3 × 3` shading and initial-pair slot-insertion helpers -/

private lemma val_le_apply_orderEmb {k n : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) :
    i.val ≤ (e i).val := by
  rcases i with ⟨v, hv⟩; induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    have hlt := Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self v) :
      (⟨v, Nat.lt_of_succ_lt hv⟩ : Fin k) < ⟨v + 1, hv⟩))
    have hprev := ih (Nat.lt_of_succ_lt hv); dsimp at hprev ⊢; omega

private def IsBoxedLow3 (p : MeshPattern) : Prop :=
  p.pattern.size = 3 ∧
    (∀ x y : Fin (p.pattern.size + 1), x.val < 3 → y.val < 3 → (x, y) ∈ p.shaded) ∧
    ∀ y : Fin (p.pattern.size + 1), y.val < 3 → (Fin.last p.pattern.size, y) ∉ p.shaded

private lemma mem_img_coords_of_boxedLow3 {n : ℕ} {p : MeshPattern} (hb : IsBoxedLow3 p)
    {s : Fin (n + 1)} {π' : Equiv.Perm (Fin n)}
    (m : Equiv.Perm.MeshEmbedding p (insertMax s π')) (hs : s ∈ m.img) :
    2 ≤ n ∧ (m ⟨0, by have := hb.1; omega⟩).val = 0 ∧ (m ⟨1, by have := hb.1; omega⟩).val = 1 ∧
      (m ⟨2, by have := hb.1; omega⟩).val = 2 := by
  rcases hb with ⟨hp, hlow, _⟩
  have hmem : ∀ q : Fin (n + 1), q < m ⟨2, by omega⟩ → ∃ i, m i = q := fun q hq ↦ by
    apply Equiv.Perm.MeshEmbedding.mem_img.mp; by_contra hnot
    have hx : (Equiv.Perm.meshBoxX m.toOrderEmbedding q).val < 3 := by
      by_contra hxge; exact lt_asymm hq
        ((Equiv.Perm.lt_iff_val_lt_meshBoxX m.toOrderEmbedding q ⟨2, by omega⟩).mpr (by omega))
    have hs_r : s ∈ Set.range m.toOrderEmbedding := Equiv.Perm.MeshEmbedding.mem_img.mp hs
    have hy := Fin.lt_def.mp (meshBoxY_lt_last_of_mem_range π' hs_r q)
    rw [Fin.val_last] at hy; exact m.avoids_shaded q hnot (hlow _ _ hx (by omega))
  have h01 : (m ⟨0, by omega⟩).val < (m ⟨1, by omega⟩).val :=
    Fin.lt_def.mp (m.toOrderEmbedding.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have h12 : (m ⟨1, by omega⟩).val < (m ⟨2, by omega⟩).val :=
    Fin.lt_def.mp (m.toOrderEmbedding.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have hn : 2 ≤ n := by have := (m ⟨2, by omega⟩).isLt; omega
  have hhit : ∀ k : ℕ, k < (m ⟨2, by omega⟩).val →
      (m ⟨0, by omega⟩).val = k ∨ (m ⟨1, by omega⟩).val = k ∨ (m ⟨2, by omega⟩).val = k := by
    intro k hk; have hk' : k < n + 1 := by have := (m ⟨2, by omega⟩).isLt; omega
    rcases hmem ⟨k, hk'⟩ (Fin.lt_def.mpr hk) with ⟨⟨v, hv⟩, h⟩
    have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv3 with rfl | rfl | rfl <;> simp [congrArg Fin.val h]
  have h0 : (m ⟨0, by omega⟩).val = 0 := by
    by_contra hne; rcases hhit 0 (by omega) with h | h | h <;> omega
  have h1 : (m ⟨1, by omega⟩).val = 1 := by
    by_contra hne; rcases hhit 1 (by omega) with h | h | h <;> omega
  have h2 : (m ⟨2, by omega⟩).val = 2 := by
    by_contra hne; rcases hhit 2 (by omega) with h | h | h <;> omega
  exact ⟨hn, h0, h1, h2⟩

private lemma unique_and_last_eq_two_of_mem_img {n : ℕ} {p : MeshPattern} (hb : IsBoxedLow3 p)
    {s : Fin (n + 1)} {π' : Equiv.Perm (Fin n)}
    (m : Equiv.Perm.MeshEmbedding p (insertMax s π')) (hm : s ∈ m.img) :
    (m ⟨p.pattern.size - 1, Nat.sub_lt p.pattern.size_pos Nat.one_pos⟩).val = 2 ∧
      ∀ m' : Equiv.Perm.MeshEmbedding p (insertMax s π'), s ∈ m'.img → m' = m := by
  have hp := hb.1
  rcases mem_img_coords_of_boxedLow3 hb m hm with ⟨_, a0, a1, a2⟩
  refine ⟨(congrArg (fun i ↦ (m i).val) (Fin.ext (by change p.pattern.size - 1 = 2; omega))).trans
    a2, fun m' hm' ↦ ?_⟩
  rcases mem_img_coords_of_boxedLow3 hb m' hm' with ⟨_, b0, b1, b2⟩
  ext ⟨v, hv⟩; have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv3 with rfl | rfl | rfl <;>
    [exact b0.trans a0.symm; exact b1.trans a1.symm; exact b2.trans a2.symm]

private def prefixThreeOrderEmb {k N : ℕ} (hk : k = 3) (hN : 3 ≤ N) : Fin k ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by have := i.isLt; omega⟩) fun _ _ h ↦ h

private lemma avoids_shaded_prefixThree {n : ℕ} {p : MeshPattern} (hb : IsBoxedLow3 p)
    {s : Fin (n + 1)} (hn : 2 ≤ n) (hs : s.val < 3) (π' : Equiv.Perm (Fin n)) (q : Fin (n + 1))
    (hq : q ∉ Finset.univ.map (prefixThreeOrderEmb hb.1 (by omega)).toEmbedding) :
    Equiv.Perm.meshBox (prefixThreeOrderEmb hb.1 (by omega)) (insertMax s π') q ∉ p.shaded := by
  rcases hb with ⟨hp, _, hright⟩
  let e₀ := prefixThreeOrderEmb hp (N := n + 1) (by omega)
  have hq3 : 3 ≤ q.val := by
    by_contra hlt
    exact hq (Finset.mem_map.mpr ⟨⟨q.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  have hx : Equiv.Perm.meshBoxX e₀ q = Fin.last p.pattern.size := by
    rw [Equiv.Perm.meshBoxX_eq_iff]
    exact ⟨fun t _ ↦ Fin.lt_def.mpr (by have := t.isLt; change t.val < q.val; omega),
      fun t ht ↦ absurd ht (not_le_of_gt (by rw [Fin.val_last]; exact t.isLt))⟩
  have hs_r : s ∈ Set.range e₀ := ⟨⟨s.val, by omega⟩, Fin.ext rfl⟩
  have hy_lt := Fin.lt_def.mp (meshBoxY_lt_last_of_mem_range π' hs_r q)
  rw [Fin.val_last] at hy_lt; rw [Equiv.Perm.meshBox_def, hx]
  exact hright _ (by simpa only [e₀, hp] using hy_lt)

private lemma exists_new_perm123_iff {n : ℕ} (hn : 2 ≤ n) {p : MeshPattern}
    (hp : p.pattern = PatternPerm.perm123) (hb : IsBoxedLow3 p)
    (s : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) :
    (∃ m : Equiv.Perm.MeshEmbedding p (insertMax s π'), s ∈ m.img) ↔
      s.val = 2 ∧ π' ⟨0, by omega⟩ < π' ⟨1, hn⟩ := by
  rcases p with ⟨pat, sh⟩; dsimp only at hp; subst hp
  let i₀ : Fin PatternPerm.perm123.size := ⟨0, by decide⟩
  let i₁ : Fin PatternPerm.perm123.size := ⟨1, by decide⟩
  let i₂ : Fin PatternPerm.perm123.size := ⟨2, by decide⟩
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hs, hasc⟩ ↦ ?_⟩
  · have hm2 : m i₂ = s := meshEmbedding_apply_two_of_mem_img_perm123 rfl m hm
    rcases mem_img_coords_of_boxedLow3 hb m hm with ⟨_, h0, h1, h2⟩
    have hs2 : s.val = 2 := hm2 ▸ h2
    have hlt : insertMax s π' (m i₀) < insertMax s π' (m i₁) := (m.apply_lt_iff i₀ i₁).mpr
      (by change PatternPerm.perm123.perm i₀ < PatternPerm.perm123.perm i₁; decide)
    rw [show m i₀ = ⟨0, by omega⟩ from Fin.ext h0, show m i₁ = ⟨1, by omega⟩ from Fin.ext h1,
        insertMax_apply_of_lt π' (x := ⟨0, by omega⟩) (Fin.lt_def.mpr (by dsimp; omega)),
        insertMax_apply_of_lt π' (x := ⟨1, by omega⟩) (Fin.lt_def.mpr (by dsimp; omega)),
        Fin.castSucc_lt_castSucc_iff] at hlt
    exact ⟨hs2, hlt⟩
  · let e₀ := prefixThreeOrderEmb hb.1 (N := n + 1) (by omega)
    have h01 : insertMax s π' (e₀ i₀) < insertMax s π' (e₀ i₁) := by
      rw [insertMax_apply_of_lt π' (Fin.lt_def.mpr (by change 0 < s.val; omega)),
          insertMax_apply_of_lt π' (Fin.lt_def.mpr (by change 1 < s.val; omega))]
      exact Fin.castSucc_lt_castSucc_iff.mpr hasc
    have h12 : insertMax s π' (e₀ i₁) < insertMax s π' (e₀ i₂) := by
      rw [insertMax_apply_of_lt π' (Fin.lt_def.mpr (by change 1 < s.val; omega)),
          show e₀ i₂ = s from Fin.ext (by change 2 = s.val; omega), insertMax_self]
      exact Fin.castSucc_lt_last _
    have hmono : StrictMono (fun i ↦ insertMax s π' (e₀ i)) := fun ⟨a, ha⟩ ⟨b, hb'⟩ hab ↦ by
      have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by
        change a < b at hab; change b < 3 at hb'; omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h01, h12, h01.trans h12]
    exact ⟨⟨e₀, fun _ _ ↦ hmono.lt_iff_lt, avoids_shaded_prefixThree hb hn (by omega) π'⟩,
      Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨i₂, Fin.ext (by change 2 = s.val; omega)⟩⟩

private lemma exists_new_perm321_iff {n : ℕ} (hn : 2 ≤ n) {p : MeshPattern}
    (hp : p.pattern = PatternPerm.perm321) (hb : IsBoxedLow3 p)
    (s : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) :
    (∃ m : Equiv.Perm.MeshEmbedding p (insertMax s π'), s ∈ m.img) ↔
      s.val = 0 ∧ π' ⟨1, hn⟩ < π' ⟨0, by omega⟩ := by
  rcases p with ⟨pat, sh⟩; dsimp only at hp; subst hp
  let i₀ : Fin PatternPerm.perm321.size := ⟨0, by decide⟩
  let i₁ : Fin PatternPerm.perm321.size := ⟨1, by decide⟩
  let i₂ : Fin PatternPerm.perm321.size := ⟨2, by decide⟩
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hs, hdesc⟩ ↦ ?_⟩
  · have hm0 : m i₀ = s := meshEmbedding_apply_zero_of_mem_img_perm321 rfl m hm
    rcases mem_img_coords_of_boxedLow3 hb m hm with ⟨_, h0, h1, h2⟩
    have hs0 : s.val = 0 := hm0 ▸ h0
    have hlt : insertMax s π' (m i₂) < insertMax s π' (m i₁) := (m.apply_lt_iff i₂ i₁).mpr
      (by change PatternPerm.perm321.perm i₂ < PatternPerm.perm321.perm i₁; decide)
    rw [show m i₁ = ⟨1, by omega⟩ from Fin.ext h1, show m i₂ = ⟨2, by omega⟩ from Fin.ext h2,
        insertMax_apply_of_gt π' (x := ⟨1, by omega⟩) (Fin.lt_def.mpr (by dsimp; omega)),
        insertMax_apply_of_gt π' (x := ⟨2, by omega⟩) (Fin.lt_def.mpr (by dsimp; omega)),
        Fin.castSucc_lt_castSucc_iff] at hlt
    exact ⟨hs0, hlt⟩
  · let e₀ := prefixThreeOrderEmb hb.1 (N := n + 1) (by omega)
    have h10 : insertMax s π' (e₀ i₁) < insertMax s π' (e₀ i₀) := by
      rw [insertMax_apply_of_gt π' (Fin.lt_def.mpr (by change s.val < 1; omega)),
          show e₀ i₀ = s from Fin.ext (by change 0 = s.val; omega), insertMax_self]
      exact Fin.castSucc_lt_last _
    have h21 : insertMax s π' (e₀ i₂) < insertMax s π' (e₀ i₁) := by
      rw [insertMax_apply_of_gt π' (Fin.lt_def.mpr (by change s.val < 2; omega)),
          insertMax_apply_of_gt π' (Fin.lt_def.mpr (by change s.val < 1; omega))]
      exact Fin.castSucc_lt_castSucc_iff.mpr hdesc
    have hanti : StrictAnti (fun i ↦ insertMax s π' (e₀ i)) := fun ⟨a, ha⟩ ⟨b, hb'⟩ hab ↦ by
      have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by
        change a < b at hab; change b < 3 at hb'; omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h10, h21, h21.trans h10]
    have hiso : IsOrderIsomorphic (fun i ↦ insertMax s π' (e₀ i)) PatternPerm.perm321.perm :=
      fun i j ↦ hanti.lt_iff_gt.trans (by
        change j < i ↔ Fin.revPerm i < Fin.revPerm j
        rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev])
    exact ⟨⟨e₀, hiso, avoids_shaded_prefixThree hb hn (by omega) π'⟩,
      Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨i₀, Fin.ext (by change 0 = s.val; omega)⟩⟩

private lemma meshCount_insertMax_of_boxedLow3 {n : ℕ} {p : MeshPattern} (hb : IsBoxedLow3 p)
    (htop : ∀ x : Fin (p.pattern.size + 1), (x, Fin.last p.pattern.size) ∉ p.shaded)
    {s : Fin (n + 1)} {π' : Equiv.Perm (Fin n)} {C : Prop} [Decidable C]
    (hiff : (∃ m : Equiv.Perm.MeshEmbedding p (insertMax s π'), s ∈ m.img) ↔ C) :
    (insertMax s π').meshCount p = π'.meshCount p + if C then 1 else 0 := by
  split_ifs with hc
  · rcases hiff.mpr hc with ⟨m₀, hm₀⟩
    exact meshCount_insertMax_eq_succ_of_top_row_unshaded_of_existsUnique htop s π'
      ⟨m₀, hm₀, (unique_and_last_eq_two_of_mem_img hb m₀ hm₀).2⟩
  · rw [add_zero]
    exact meshCount_insertMax_eq_of_top_row_unshaded_of_forall_notMem htop s π'
      fun m hm ↦ hc (hiff.mp ⟨m, hm⟩)

private def initRel (asc : Bool) {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) : Prop :=
  match asc with
  | false => ω ⟨1, hn⟩ < ω ⟨0, by omega⟩
  | true => ω ⟨0, by omega⟩ < ω ⟨1, hn⟩

private instance instDecidableInitRel (asc : Bool) {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    Decidable (initRel asc hn ω) := by cases asc <;> dsimp [initRel] <;> infer_instance

private def countInit (asc : Bool) (n : ℕ) (Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q] : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ∃ h : 2 ≤ n, initRel asc h ω ∧ Q ω).card

private lemma countInit_lt_two (asc : Bool) {n : ℕ} (hn : n < 2) (Q : Equiv.Perm (Fin n) → Prop)
    [DecidablePred Q] : countInit asc n Q = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h, _⟩ ↦ by omega)

private lemma countInit_congr (asc : Bool) {n : ℕ} {Q₁ Q₂ : Equiv.Perm (Fin n) → Prop}
    [DecidablePred Q₁] [DecidablePred Q₂]
    (h : ∀ (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)), initRel asc hn ω → (Q₁ ω ↔ Q₂ ω)) :
    countInit asc n Q₁ = countInit asc n Q₂ :=
  congrArg Finset.card <| Finset.filter_congr fun ω _ ↦
    ⟨fun ⟨hn, hr, hq⟩ ↦ ⟨hn, hr, (h hn ω hr).mp hq⟩,
     fun ⟨hn, hr, hq⟩ ↦ ⟨hn, hr, (h hn ω hr).mpr hq⟩⟩

private lemma countInit_eq_zero (asc : Bool) {n : ℕ} {Q : Equiv.Perm (Fin n) → Prop}
    [DecidablePred Q]
    (h : ∀ (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)), initRel asc hn ω → ¬ Q ω) :
    countInit asc n Q = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ω _ ⟨hn, hr, hq⟩ ↦ h hn ω hr hq)

private lemma card_filter_eq_countInit_add {n : ℕ} (hn : 2 ≤ n)
    (Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card = countInit false n Q + countInit true n Q := by
  let S := Finset.univ.filter Q
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S) (fun ω : Equiv.Perm (Fin n) ↦ ω ⟨0, by omega⟩ < ω ⟨1, hn⟩)
  have h1 : S.filter (fun ω ↦ ω ⟨0, by omega⟩ < ω ⟨1, hn⟩) = Finset.univ.filter
      (fun ω : Equiv.Perm (Fin n) ↦ ∃ h : 2 ≤ n, initRel true h ω ∧ Q ω) := by
    ext ω; simp [S, initRel, hn, and_comm]
  have h2 : S.filter (fun ω ↦ ¬ ω ⟨0, by omega⟩ < ω ⟨1, hn⟩) = Finset.univ.filter
      (fun ω : Equiv.Perm (Fin n) ↦ ∃ h : 2 ≤ n, initRel false h ω ∧ Q ω) := by
    ext ω
    have hne : ω ⟨0, by omega⟩ ≠ ω ⟨1, hn⟩ :=
      ω.injective.ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hiff : ¬ (ω ⟨0, by omega⟩ < ω ⟨1, hn⟩) ↔ ω ⟨1, hn⟩ < ω ⟨0, by omega⟩ :=
      ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne.symm, not_lt_of_gt⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, initRel, exists_prop_of_true hn,
      hiff, and_comm]
  rw [countInit, countInit, ← h1, ← h2, ← hpart, add_comm]

private abbrev tailSlots (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun s : Fin (n + 1) ↦ 3 ≤ s.val

private lemma sum_fin_succ_split_three {n : ℕ} (hn : 2 ≤ n) (f : Fin (n + 1) → ℕ) :
    (∑ s : Fin (n + 1), f s) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      ∑ s ∈ tailSlots n, f s := by
  let s₀ : Fin (n + 1) := ⟨0, by omega⟩; let s₁ : Fin (n + 1) := ⟨1, by omega⟩
  let s₂ : Fin (n + 1) := ⟨2, by omega⟩; let T : Finset (Fin (n + 1)) := {s₀, s₁, s₂}
  have hunion : (Finset.univ : Finset (Fin (n + 1))) = T ∪ tailSlots n := by
    ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff, T, tailSlots, Fin.ext_iff]; dsimp [s₀, s₁, s₂]; omega
  have hdisj : Disjoint T (tailSlots n) := Finset.disjoint_left.mpr fun s hsT hs3 ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff,
      T, tailSlots] at hsT hs3; rcases hsT with h | h | h <;> (dsimp [s₀, s₁, s₂] at h hs3; omega)
  have h012 : s₀ ∉ ({s₁, s₂} : Finset (Fin (n + 1))) := by simp [s₀, s₁, s₂, Fin.ext_iff]
  have h12 : s₁ ≠ s₂ := by simp [s₁, s₂, Fin.ext_iff]
  conv_lhs => rw [hunion]; rw [Finset.sum_union hdisj]; dsimp only [T]
  rw [Finset.sum_insert h012, Finset.sum_pair h12]; dsimp only [s₀, s₁, s₂]; omega

private lemma card_tailSlots {n : ℕ} (hn : 2 ≤ n) : (tailSlots n).card = n - 2 := by
  have h := sum_fin_succ_split_three hn (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

private def slotCard {n : ℕ} (Q : Equiv.Perm (Fin (n + 1)) → Prop) [DecidablePred Q]
    (s : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun π' : Equiv.Perm (Fin n) ↦ Q (insertMax s π')).card

private lemma slotCard_initRel_of_two_le (asc : Bool) {n : ℕ} (hn : 2 ≤ n)
    (P : Equiv.Perm (Fin (n + 1)) → Prop) [DecidablePred P] {s : Fin (n + 1)} (hs : 2 ≤ s.val) :
    slotCard (fun ω ↦ ∃ h : 2 ≤ n + 1, initRel asc h ω ∧ P ω) s =
      countInit asc n (fun π' ↦ P (insertMax s π')) := by
  have hn1 : 2 ≤ n + 1 := by omega
  refine congrArg Finset.card (Finset.filter_congr fun π' _ ↦ ?_)
  have h0 := insertMax_apply_of_lt π' (s := s) (x := ⟨0, by omega⟩)
    (Fin.lt_def.mpr (by dsimp; omega))
  have h1 := insertMax_apply_of_lt π' (s := s) (x := ⟨1, hn1⟩)
    (Fin.lt_def.mpr (by dsimp; omega))
  cases asc <;> simp only [initRel, exists_prop_of_true hn1, exists_prop_of_true hn, h0, h1,
    Fin.castSucc_lt_castSucc_iff]

private lemma countDesc_succ {n : ℕ} (hn : 2 ≤ n)
    (P : Equiv.Perm (Fin (n + 1)) → Prop) [DecidablePred P] :
    countInit false (n + 1) P = countInit false n (fun π' ↦ P (insertMax ⟨0, by omega⟩ π')) +
      countInit true n (fun π' ↦ P (insertMax ⟨0, by omega⟩ π')) +
      countInit false n (fun π' ↦ P (insertMax ⟨2, by omega⟩ π')) +
      ∑ s ∈ tailSlots n, countInit false n (fun π' ↦ P (insertMax s π')) := by
  have hn1 : 2 ≤ n + 1 := by omega
  let g := slotCard fun ω : Equiv.Perm (Fin (n + 1)) ↦ ∃ h : 2 ≤ n + 1, initRel false h ω ∧ P ω
  rw [countInit, card_filter_univ_perm_succ]; change (∑ s, g s) = _
  rw [sum_fin_succ_split_three hn]
  have hs0 : g ⟨0, by omega⟩ = countInit false n (fun π' ↦ P (insertMax ⟨0, by omega⟩ π')) +
      countInit true n (fun π' ↦ P (insertMax ⟨0, by omega⟩ π')) := by
    rw [← card_filter_eq_countInit_add hn]
    refine congrArg Finset.card (Finset.filter_congr fun π' _ ↦ ?_)
    have hlt : insertMax (⟨0, by omega⟩ : Fin (n + 1)) π' ⟨1, hn1⟩ <
        insertMax ⟨0, by omega⟩ π' ⟨0, by omega⟩ := by
      rw [insertMax_self, insertMax_apply_of_gt π' (Fin.lt_def.mpr (by dsimp; omega))]
      exact Fin.castSucc_lt_last _
    simp only [initRel, exists_prop_of_true hn1, hlt, true_and]
  have hs1 : g ⟨1, by omega⟩ = 0 := Finset.card_eq_zero.mpr <|
    Finset.filter_eq_empty_iff.mpr fun π' _ ⟨_, h, _⟩ ↦ by
      dsimp [initRel] at h
      rw [insertMax_self, insertMax_apply_of_lt π' (Fin.lt_def.mpr (by dsimp; omega))] at h
      exact lt_asymm h (Fin.castSucc_lt_last _)
  rw [hs0, hs1]; dsimp only [g]
  rw [slotCard_initRel_of_two_le false hn P (by dsimp; omega),
      Finset.sum_congr rfl fun s hs ↦
        slotCard_initRel_of_two_le false hn P (by have := (Finset.mem_filter.mp hs).2; omega)]
  omega

private lemma countAsc_succ {n : ℕ} (hn : 2 ≤ n)
    (P : Equiv.Perm (Fin (n + 1)) → Prop) [DecidablePred P] :
    countInit true (n + 1) P = countInit false n (fun π' ↦ P (insertMax ⟨1, by omega⟩ π')) +
      countInit true n (fun π' ↦ P (insertMax ⟨1, by omega⟩ π')) +
      countInit true n (fun π' ↦ P (insertMax ⟨2, by omega⟩ π')) +
      ∑ s ∈ tailSlots n, countInit true n (fun π' ↦ P (insertMax s π')) := by
  have hn1 : 2 ≤ n + 1 := by omega
  let g := slotCard fun ω : Equiv.Perm (Fin (n + 1)) ↦ ∃ h : 2 ≤ n + 1, initRel true h ω ∧ P ω
  rw [countInit, card_filter_univ_perm_succ]; change (∑ s, g s) = _
  rw [sum_fin_succ_split_three hn]
  have hs0 : g ⟨0, by omega⟩ = 0 := Finset.card_eq_zero.mpr <|
    Finset.filter_eq_empty_iff.mpr fun π' _ ⟨_, h, _⟩ ↦ by
      dsimp [initRel] at h
      rw [insertMax_self, insertMax_apply_of_gt π' (Fin.lt_def.mpr (by dsimp; omega))] at h
      exact lt_asymm h (Fin.castSucc_lt_last _)
  have hs1 : g ⟨1, by omega⟩ = countInit false n (fun π' ↦ P (insertMax ⟨1, by omega⟩ π')) +
      countInit true n (fun π' ↦ P (insertMax ⟨1, by omega⟩ π')) := by
    rw [← card_filter_eq_countInit_add hn]
    refine congrArg Finset.card (Finset.filter_congr fun π' _ ↦ ?_)
    have hlt : insertMax (⟨1, by omega⟩ : Fin (n + 1)) π' ⟨0, by omega⟩ <
        insertMax ⟨1, by omega⟩ π' ⟨1, hn1⟩ := by
      rw [insertMax_self, insertMax_apply_of_lt π' (Fin.lt_def.mpr (by dsimp; omega))]
      exact Fin.castSucc_lt_last _
    simp only [initRel, exists_prop_of_true hn1, hlt, true_and]
  rw [hs0, hs1]; dsimp only [g]
  rw [slotCard_initRel_of_two_le true hn P (by dsimp; omega),
      Finset.sum_congr rfl fun s hs ↦
        slotCard_initRel_of_two_le true hn P (by have := (Finset.mem_filter.mp hs).2; omega)]
  omega

/-! ### 2. Pairs `S19` and `S20`: refined slot-insertion recurrences and joint equidistribution -/

/-- Reverse-complement takes `pairS19.1` (`(123, {0, 1, 2}²)`) to `pairS20.1`. -/
@[simp, grind =] theorem revComplement_fst_pairS19 : pairS19.1.revComplement = pairS20.1 :=
  MeshPattern.eq_of_pattern_eq PatternPerm.revComplement_perm123 (by decide)
/-- Reverse-complement takes `pairS19.2` (`(321, {0, 1, 2}²)`) to `pairS20.2`. -/
@[simp, grind =] theorem revComplement_snd_pairS19 : pairS19.2.revComplement = pairS20.2 :=
  MeshPattern.eq_of_pattern_eq PatternPerm.revComplement_perm321 (by decide)
/-- Pairs `pairS19` and `pairS20` have identical joint occurrence distributions on every `S_n`. -/
theorem sameJointDist_pairS19_pairS20 :
    MeshPattern.SameJointDist pairS19.1 pairS19.2 pairS20.1 pairS20.2 :=
  revComplement_fst_pairS19 ▸ revComplement_snd_pairS19 ▸
    MeshPattern.sameJointDist_revComplement pairS19.1 pairS19.2

/-- Number `T^{(1)}_{n, k, ℓ}` of `ω ∈ S_n` (`2 ≤ n`) with `ω 1 < ω 0` and `(k, ℓ)`
occurrences of `pairS19`. -/
def s19CountDesc (n k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ h : 2 ≤ n, ω ⟨1, h⟩ < ω ⟨0, by omega⟩ ∧
      ω.meshCount pairS19.1 = k ∧ ω.meshCount pairS19.2 = ℓ).card
/-- Number `T^{(2)}_{n, k, ℓ}` of `ω ∈ S_n` (`2 ≤ n`) with `ω 0 < ω 1` and `(k, ℓ)`
occurrences of `pairS19`. -/
def s19CountAsc (n k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ h : 2 ≤ n, ω ⟨0, by omega⟩ < ω ⟨1, h⟩ ∧
      ω.meshCount pairS19.1 = k ∧ ω.meshCount pairS19.2 = ℓ).card
theorem s19CountDesc_def (n k ℓ : ℕ) : s19CountDesc n k ℓ =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ h : 2 ≤ n, ω ⟨1, h⟩ < ω ⟨0, by omega⟩ ∧
        ω.meshCount pairS19.1 = k ∧ ω.meshCount pairS19.2 = ℓ).card := by rfl
theorem s19CountAsc_def (n k ℓ : ℕ) : s19CountAsc n k ℓ =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ h : 2 ≤ n, ω ⟨0, by omega⟩ < ω ⟨1, h⟩ ∧
        ω.meshCount pairS19.1 = k ∧ ω.meshCount pairS19.2 = ℓ).card := by rfl
/-- Decomposition `T_{n,k,ℓ} = T^{(1)}_{n,k,ℓ} + T^{(2)}_{n,k,ℓ}` (`2 ≤ n`). -/
theorem jointMeshCount_pairS19_eq_add {n : ℕ} (hn : 2 ≤ n) (k ℓ : ℕ) :
    MeshPattern.jointMeshCount n pairS19.1 pairS19.2 k ℓ =
      s19CountDesc n k ℓ + s19CountAsc n k ℓ :=
  card_filter_eq_countInit_add hn _

/-- Exact `insertMax` transition for `pairS19.1` (`2 ≤ n`). -/
theorem meshCount_insertMax_fst_pairS19 {n : ℕ} (hn : 2 ≤ n) (s : Fin (n + 1))
    (π' : Equiv.Perm (Fin n)) :
    (insertMax s π').meshCount pairS19.1 =
      π'.meshCount pairS19.1 + if s.val = 2 ∧ π' ⟨0, by omega⟩ < π' ⟨1, hn⟩ then 1 else 0 :=
  meshCount_insertMax_of_boxedLow3 ⟨rfl, by decide, by decide⟩ (by decide)
    (exists_new_perm123_iff hn rfl ⟨rfl, by decide, by decide⟩ s π')

/-- Exact `insertMax` transition for `pairS19.2` (`2 ≤ n`). -/
theorem meshCount_insertMax_snd_pairS19 {n : ℕ} (hn : 2 ≤ n) (s : Fin (n + 1))
    (π' : Equiv.Perm (Fin n)) :
    (insertMax s π').meshCount pairS19.2 =
      π'.meshCount pairS19.2 + if s.val = 0 ∧ π' ⟨1, hn⟩ < π' ⟨0, by omega⟩ then 1 else 0 :=
  meshCount_insertMax_of_boxedLow3 ⟨rfl, by decide, by decide⟩ (by decide)
    (exists_new_perm321_iff hn rfl ⟨rfl, by decide, by decide⟩ s π')

private lemma add_tailSlots_const {m : ℕ} (hm : 2 ≤ m) (c : ℕ) :
    c + (∑ _ ∈ tailSlots m, c) = (m - 1) * c := by
  rw [Finset.sum_const, card_tailSlots hm, smul_eq_mul]
  have h1 : 1 + (m - 2) = m - 1 := by omega
  rw [← h1, add_mul, one_mul]

/-- Slot-insertion recurrence for `s19CountDesc` (`3 ≤ n`). -/
theorem s19CountDesc_rec {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    s19CountDesc n k ℓ = (n - 2) * s19CountDesc (n - 1) k ℓ +
      (if ℓ = 0 then 0 else s19CountDesc (n - 1) k (ℓ - 1)) + s19CountAsc (n - 1) k ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  let P (ω : Equiv.Perm (Fin (m + 1))) := ω.meshCount pairS19.1 = k ∧ ω.meshCount pairS19.2 = ℓ
  change countInit false (m + 1) P = _; rw [countDesc_succ hm]
  have ht1 : countInit false m (fun π' ↦ P (insertMax ⟨0, by omega⟩ π')) =
      if ℓ = 0 then 0 else s19CountDesc m k (ℓ - 1) := by
    split_ifs with hℓ
    · exact countInit_eq_zero false fun _ π' hd ⟨_, hc2⟩ ↦ by
        dsimp [initRel] at hd; rw [meshCount_insertMax_snd_pairS19 hm, hℓ] at hc2
        dsimp at hc2; simp [hd] at hc2
    · exact countInit_congr false fun _ π' hd ↦ by
        dsimp [initRel] at hd; dsimp [P]
        rw [meshCount_insertMax_fst_pairS19 hm, meshCount_insertMax_snd_pairS19 hm]; dsimp
        simp only [true_and, hd, ↓reduceIte]; omega
  have ht2 : countInit true m (fun π' ↦ P (insertMax ⟨0, by omega⟩ π')) = s19CountAsc m k ℓ :=
    countInit_congr true fun _ π' ha ↦ by
      dsimp [initRel] at ha; dsimp [P]
      rw [meshCount_insertMax_fst_pairS19 hm, meshCount_insertMax_snd_pairS19 hm]; dsimp
      simp [not_lt_of_gt ha]
  have ht_ge2 : ∀ s : Fin (m + 1), 2 ≤ s.val →
      countInit false m (fun π' ↦ P (insertMax s π')) = s19CountDesc m k ℓ := fun s hs ↦
    countInit_congr false fun _ π' hd ↦ by
      dsimp [initRel] at hd; have hs0 : s ≠ 0 := fun h ↦ by subst h; simp at hs
      dsimp [P]; rw [meshCount_insertMax_fst_pairS19 hm, meshCount_insertMax_snd_pairS19 hm]
      simp [hs0, not_lt_of_gt hd]
  rw [ht1, ht2, ht_ge2 ⟨2, by omega⟩ (by dsimp; omega),
      Finset.sum_congr rfl fun s hs ↦ ht_ge2 s (by have := (Finset.mem_filter.mp hs).2; omega)]
  have hmul := add_tailSlots_const hm (s19CountDesc m k ℓ)
  have hsub : m + 1 - 2 = m - 1 := by omega
  simp only [Nat.add_sub_cancel, hsub] at hmul ⊢; omega

/-- Slot-insertion recurrence for `s19CountAsc` (`3 ≤ n`). -/
theorem s19CountAsc_rec {n : ℕ} (hn : 3 ≤ n) (k ℓ : ℕ) :
    s19CountAsc n k ℓ = s19CountDesc (n - 1) k ℓ + (n - 2) * s19CountAsc (n - 1) k ℓ +
      (if k = 0 then 0 else s19CountAsc (n - 1) (k - 1) ℓ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  let P (ω : Equiv.Perm (Fin (m + 1))) := ω.meshCount pairS19.1 = k ∧ ω.meshCount pairS19.2 = ℓ
  change countInit true (m + 1) P = _; rw [countAsc_succ hm]
  have ht1 : countInit false m (fun π' ↦ P (insertMax ⟨1, by omega⟩ π')) = s19CountDesc m k ℓ :=
    countInit_congr false fun _ π' _ ↦ by
      dsimp [P]; simp [meshCount_insertMax_fst_pairS19 hm, meshCount_insertMax_snd_pairS19 hm]
  have ht2 : countInit true m (fun π' ↦ P (insertMax ⟨1, by omega⟩ π')) = s19CountAsc m k ℓ :=
    countInit_congr true fun _ π' _ ↦ by
      dsimp [P]; simp [meshCount_insertMax_fst_pairS19 hm, meshCount_insertMax_snd_pairS19 hm]
  have ht3 : countInit true m (fun π' ↦ P (insertMax ⟨2, by omega⟩ π')) =
      if k = 0 then 0 else s19CountAsc m (k - 1) ℓ := by
    split_ifs with hk
    · exact countInit_eq_zero true fun _ π' ha ⟨hc1, _⟩ ↦ by
        dsimp [initRel] at ha; rw [meshCount_insertMax_fst_pairS19 hm, hk] at hc1
        dsimp at hc1; simp [ha] at hc1
    · exact countInit_congr true fun _ π' ha ↦ by
        dsimp [initRel] at ha; dsimp [P]
        rw [meshCount_insertMax_fst_pairS19 hm, meshCount_insertMax_snd_pairS19 hm]; dsimp
        simp only [true_and, ha, ↓reduceIte]; omega
  have ht4 : ∀ s ∈ tailSlots m,
      countInit true m (fun π' ↦ P (insertMax s π')) = s19CountAsc m k ℓ := fun s hs ↦
    countInit_congr true fun _ π' _ ↦ by
      have hs3 : 3 ≤ s.val := (Finset.mem_filter.mp hs).2
      have hs2 : s.val ≠ 2 := by omega
      have hs0 : s ≠ 0 := fun h ↦ by subst h; simp at hs3
      dsimp [P]; rw [meshCount_insertMax_fst_pairS19 hm, meshCount_insertMax_snd_pairS19 hm]
      simp [hs2, hs0]
  rw [ht1, ht2, ht3, Finset.sum_congr rfl ht4]
  have hmul := add_tailSlots_const hm (s19CountAsc m k ℓ)
  have hsub : m + 1 - 2 = m - 1 := by omega
  simp only [Nat.add_sub_cancel, hsub] at hmul ⊢; omega

/-- Initial values of `s19CountDesc` and `s19CountAsc` at `n = 2` and `n = 3`. -/
theorem s19Count_initial :
    s19CountDesc 2 0 0 = 1 ∧ s19CountAsc 2 0 0 = 1 ∧ s19CountDesc 3 0 1 = 1 ∧
      s19CountAsc 3 1 0 = 1 ∧ s19CountDesc 3 1 0 = 0 ∧ s19CountAsc 3 0 1 = 0 := by decide

private lemma s19Count_two (k ℓ : ℕ) :
    s19CountDesc 2 k ℓ = (if k = 0 ∧ ℓ = 0 then 1 else 0) ∧
      s19CountAsc 2 k ℓ = (if k = 0 ∧ ℓ = 0 then 1 else 0) := by
  by_cases h : k = 0 ∧ ℓ = 0
  · rcases h with ⟨rfl, rfl⟩; simp [s19Count_initial.1, s19Count_initial.2.1]
  · simp only [h, ↓reduceIte]
    exact ⟨countInit_eq_zero false fun _ ω _ ⟨hk, hℓ⟩ ↦ h
        ⟨hk.symm.trans (ω.meshCount_eq_zero_of_lt _ (by decide)),
         hℓ.symm.trans (ω.meshCount_eq_zero_of_lt _ (by decide))⟩,
      countInit_eq_zero true fun _ ω _ ⟨hk, hℓ⟩ ↦ h
        ⟨hk.symm.trans (ω.meshCount_eq_zero_of_lt _ (by decide)),
         hℓ.symm.trans (ω.meshCount_eq_zero_of_lt _ (by decide))⟩⟩

/-- Exchange symmetry `T^{(1)}_{n,k,ℓ} = T^{(2)}_{n,ℓ,k}` for `pairS19`. -/
theorem s19CountDesc_eq_s19CountAsc (n : ℕ) :
    ∀ k ℓ : ℕ, s19CountDesc n k ℓ = s19CountAsc n ℓ k := by
  induction n with
  | zero =>
    exact fun _ _ ↦ (countInit_lt_two false (n := 0) (by omega) _).trans
      (countInit_lt_two true (n := 0) (by omega) _).symm
  | succ m ih =>
    intro k ℓ; rcases lt_trichotomy m 1 with hm | rfl | hm
    · obtain rfl : m = 0 := by omega
      exact (countInit_lt_two false (n := 1) (by omega) _).trans
        (countInit_lt_two true (n := 1) (by omega) _).symm
    · rw [(s19Count_two k ℓ).1, (s19Count_two ℓ k).2]
      by_cases hk : k = 0 <;> by_cases hℓ : ℓ = 0 <;> simp [hk, hℓ]
    · rw [s19CountDesc_rec (n := m + 1) (by omega) k ℓ,
          s19CountAsc_rec (n := m + 1) (by omega) ℓ k]
      have hsub : m + 1 - 2 = m - 1 := by omega
      simp only [Nat.add_sub_cancel, hsub, ih k ℓ, (ih ℓ k).symm]
      by_cases hℓ : ℓ = 0 <;> simp [hℓ, ih] <;> omega

theorem s19CountAsc_eq_s19CountDesc (n k ℓ : ℕ) : s19CountAsc n k ℓ = s19CountDesc n ℓ k :=
  (s19CountDesc_eq_s19CountAsc n ℓ k).symm

/-- Pair `pairS19` (`((123, {0, 1, 2}²), (321, {0, 1, 2}²))`) is jointly equidistributed. -/
theorem isJointEquidistributed_pairS19 :
    MeshPattern.IsJointEquidistributed pairS19.1 pairS19.2 := by
  rw [MeshPattern.isJointEquidistributed_def]; intro n k ℓ
  by_cases hn : 2 ≤ n
  · rw [jointMeshCount_pairS19_eq_add hn k ℓ, jointMeshCount_pairS19_eq_add hn ℓ k,
        s19CountDesc_eq_s19CountAsc n k ℓ, s19CountAsc_eq_s19CountDesc n k ℓ, add_comm]
  · rw [MeshPattern.jointMeshCount_def, MeshPattern.jointMeshCount_def]
    refine congrArg Finset.card (Finset.filter_congr fun ω _ ↦ ?_)
    have h1 : ω.meshCount pairS19.1 = 0 := ω.meshCount_eq_zero_of_lt _ (by change n < 3; omega)
    have h2 : ω.meshCount pairS19.2 = 0 := ω.meshCount_eq_zero_of_lt _ (by change n < 3; omega)
    simp [h1, h2, and_comm]

/-- Pair `pairS20` (`((123, {1, 2, 3}²), (321, {1, 2, 3}²))`) is jointly equidistributed. -/
theorem isJointEquidistributed_pairS20 :
    MeshPattern.IsJointEquidistributed pairS20.1 pairS20.2 :=
  sameJointDist_pairS19_pairS20.isJointEquidistributed_iff.mp isJointEquidistributed_pairS19
/-- Both symmetric mesh pattern pairs `pairS19` and `pairS20` are jointly equidistributed. -/
theorem thm_pairs_S19_S20 :
    MeshPattern.IsJointEquidistributed pairS19.1 pairS19.2 ∧
      MeshPattern.IsJointEquidistributed pairS20.1 pairS20.2 :=
  ⟨isJointEquidistributed_pairS19, isJointEquidistributed_pairS20⟩

/-! ### 3. Pairs `S21` and `S22`: dihedral link and right-endpoint threshold Wilf-equivalence -/

/-- Reverse-complement takes `pairS21.1` (`(123, {0, 1, 2}² ∪ {(3, 3)})`) to `pairS22.1`. -/
@[simp, grind =] theorem revComplement_fst_pairS21 : pairS21.1.revComplement = pairS22.1 :=
  MeshPattern.eq_of_pattern_eq PatternPerm.revComplement_perm123 (by decide)
/-- Reverse-complement takes `pairS21.2` (`(321, {0, 1, 2}² ∪ {(3, 3)})`) to `pairS22.2`. -/
@[simp, grind =] theorem revComplement_snd_pairS21 : pairS21.2.revComplement = pairS22.2 :=
  MeshPattern.eq_of_pattern_eq PatternPerm.revComplement_perm321 (by decide)
/-- Pairs `pairS21` and `pairS22` have identical joint occurrence distributions on every `S_n`. -/
theorem sameJointDist_pairS21_pairS22 :
    MeshPattern.SameJointDist pairS21.1 pairS21.2 pairS22.1 pairS22.2 :=
  revComplement_fst_pairS21 ▸ revComplement_snd_pairS21 ▸
    MeshPattern.sameJointDist_revComplement pairS21.1 pairS21.2
/-- Joint equidistribution of `pairS21` is equivalent to joint equidistribution of `pairS22`. -/
theorem isJointEquidistributed_pairS21_iff_pairS22 :
    MeshPattern.IsJointEquidistributed pairS21.1 pairS21.2 ↔
      MeshPattern.IsJointEquidistributed pairS22.1 pairS22.2 :=
  sameJointDist_pairS21_pairS22.isJointEquidistributed_iff
/-- `pairS21.1` and `pairS22.1` are Wilf-equivalent via reverse-complement. -/
theorem isWilfEquivalent_fst_pairS21_pairS22 :
    MeshPattern.IsWilfEquivalent pairS21.1 pairS22.1 :=
  sameJointDist_pairS21_pairS22.isEquidistributed_fst.isWilfEquivalent
/-- `pairS21.2` and `pairS22.2` are Wilf-equivalent via reverse-complement. -/
theorem isWilfEquivalent_snd_pairS21_pairS22 :
    MeshPattern.IsWilfEquivalent pairS21.2 pairS22.2 :=
  sameJointDist_pairS21_pairS22.isEquidistributed_snd.isWilfEquivalent

/-- Right-endpoint threshold avoidance predicate: every occurrence `m` of `p` in `ω` has rightmost
position `(m ⟨p.pattern.size - 1, _⟩).val < r`. -/
def avoidFrom {n : ℕ} (p : MeshPattern) (r : ℕ) (ω : Equiv.Perm (Fin n)) : Prop :=
  ∀ m ∈ ω.meshEmbeddings p,
    (m ⟨p.pattern.size - 1, Nat.sub_lt p.pattern.size_pos Nat.one_pos⟩).val < r
theorem avoidFrom_def {n : ℕ} (p : MeshPattern) (r : ℕ) (ω : Equiv.Perm (Fin n)) :
    avoidFrom p r ω ↔ ∀ m ∈ ω.meshEmbeddings p,
      (m ⟨p.pattern.size - 1, Nat.sub_lt p.pattern.size_pos Nat.one_pos⟩).val < r := by rfl
instance instDecidableAvoidFrom {n : ℕ} (p : MeshPattern) (r : ℕ) (ω : Equiv.Perm (Fin n)) :
    Decidable (avoidFrom p r ω) := decidable_of_iff _ (avoidFrom_def p r ω).symm
theorem avoidFrom_iff {n : ℕ} (p : MeshPattern) (r : ℕ) (ω : Equiv.Perm (Fin n)) :
    avoidFrom p r ω ↔ ∀ m : Equiv.Perm.MeshEmbedding p ω,
      (m ⟨p.pattern.size - 1, Nat.sub_lt p.pattern.size_pos Nat.one_pos⟩).val < r := by
  simp [avoidFrom_def]
/-- At threshold `r = 0`, `avoidFrom p 0 ω` coincides with `ω.AvoidsMesh p`. -/
@[simp, grind =] theorem avoidFrom_zero_iff {n : ℕ} (p : MeshPattern) (ω : Equiv.Perm (Fin n)) :
    avoidFrom p 0 ω ↔ ω.AvoidsMesh p := by
  rw [avoidFrom_iff, Equiv.Perm.avoidsMesh_iff, Equiv.Perm.containsMesh_def]
  exact ⟨fun h ⟨m⟩ ↦ absurd (h m) (Nat.not_lt_zero _), fun h m ↦ False.elim (h ⟨m⟩)⟩
/-- For any length-`3` mesh pattern `p` and `r ≤ 2`, `avoidFrom p r ω ↔ avoidFrom p 0 ω`. -/
theorem avoidFrom_iff_avoidFrom_zero_of_le_two {n : ℕ} {p : MeshPattern} (hp : p.pattern.size = 3)
    {r : ℕ} (hr : r ≤ 2) (ω : Equiv.Perm (Fin n)) :
    avoidFrom p r ω ↔ avoidFrom p 0 ω := by
  rw [avoidFrom_zero_iff, avoidFrom_iff, Equiv.Perm.avoidsMesh_iff, Equiv.Perm.containsMesh_def]
  refine ⟨fun h ⟨m⟩ ↦ ?_, fun h m ↦ False.elim (h ⟨m⟩)⟩
  have hge := val_le_apply_orderEmb m.toOrderEmbedding
    ⟨p.pattern.size - 1, Nat.sub_lt p.pattern.size_pos Nat.one_pos⟩
  have hlt := h m; dsimp at hge; omega

private lemma avoidFrom_insertMax_of_boxedLow3 {p : MeshPattern} (hb : IsBoxedLow3 p)
    (htop : ∀ x : Fin (p.pattern.size + 1),
      (x, Fin.last p.pattern.size) ∉ p.shaded ↔ x ≠ Fin.last p.pattern.size)
    {n : ℕ} (s : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) (r : ℕ) {C : Prop}
    (hiff : (∃ m : Equiv.Perm.MeshEmbedding p (insertMax s π'), s ∈ m.img) ↔ C) :
    avoidFrom p r (insertMax s π') ↔ avoidFrom p (max s.val (r - 1)) π' ∧ ¬ (C ∧ r ≤ 2) := by
  have hp := hb.1
  let i₂ : Fin p.pattern.size := ⟨p.pattern.size - 1, Nat.sub_lt p.pattern.size_pos Nat.one_pos⟩
  have htop_iff : ∀ e' : Fin p.pattern.size ↪o Fin n,
      (Equiv.Perm.meshBoxX (liftOrderEmb s e') s, Fin.last p.pattern.size) ∉ p.shaded ↔
        s.val ≤ (e' i₂).val := fun e' ↦ by
    rw [htop, ne_eq, meshBoxX_liftOrderEmb_self_eq_last_iff]
    have hall : (∀ t : Fin p.pattern.size, (e' t).castSucc < s) ↔ (e' i₂).castSucc < s :=
      ⟨fun h ↦ h i₂, fun h t ↦ lt_of_le_of_lt
        (Fin.castSucc_le_castSucc_iff.mpr (e'.monotone (Fin.le_iff_val_le_val.mpr
          (by have := t.isLt; dsimp [i₂]; omega)))) h⟩
    rw [hall, Fin.lt_def, Fin.val_castSucc, not_lt]
  have hold : (∃ m : Equiv.Perm.MeshEmbedding p (insertMax s π'), s ∉ m.img ∧ r ≤ (m i₂).val) ↔
      ¬ avoidFrom p (max s.val (r - 1)) π' := by
    rw [avoidFrom_iff]; push Not; refine ⟨fun ⟨m, hnot, hr⟩ ↦ ?_, fun ⟨m', hm'⟩ ↦ ?_⟩
    · have hs_r : s ∉ Set.range m.toOrderEmbedding := fun ⟨t, ht⟩ ↦
        hnot (Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨t, ht⟩)
      let m' := eraseMaxMeshEmbedding m hs_r
      have hs_le : s.val ≤ (m' i₂).val :=
        (htop_iff m'.toOrderEmbedding).mp (meshBox_self_notMem_shaded_of_notMem_range m hs_r)
      have hlift : liftOrderEmb s m'.toOrderEmbedding i₂ = m.toOrderEmbedding i₂ :=
        DFunLike.congr_fun (liftOrderEmb_toOrderEmbedding_eraseMaxMeshEmbedding m hs_r) i₂
      rw [liftOrderEmb_apply, Equiv.Perm.MeshEmbedding.coe_toOrderEmbedding,
          Equiv.Perm.MeshEmbedding.coe_toOrderEmbedding,
          Fin.succAbove_of_le_castSucc s (m' i₂) (Fin.le_iff_val_le_val.mpr hs_le)] at hlift
      have hval : (m i₂).val = (m' i₂).val + 1 := by rw [← hlift, Fin.val_succ]
      exact ⟨m', Nat.max_le.mpr ⟨hs_le, by change r - 1 ≤ (m' i₂).val; omega⟩⟩
    · rcases Nat.max_le.mp hm' with ⟨hs_le, hr_le⟩
      have hsh := (htop_iff m'.toOrderEmbedding).mpr hs_le
      let m := liftMeshEmbedding s m' hsh
      have hval : (m i₂).val = (m' i₂).val + 1 := by
        rw [liftMeshEmbedding_apply,
            Fin.succAbove_of_le_castSucc s (m' i₂) (Fin.le_iff_val_le_val.mpr hs_le), Fin.val_succ]
      have hr' : r - 1 ≤ (m' i₂).val := hr_le
      exact ⟨m, notMem_img_liftMeshEmbedding s m' hsh, by omega⟩
  rw [← not_iff_not]; push Not
  have hsplit : ¬ avoidFrom p r (insertMax s π') ↔
      (∃ m : Equiv.Perm.MeshEmbedding p (insertMax s π'), s ∉ m.img ∧ r ≤ (m i₂).val) ∨
        (∃ m : Equiv.Perm.MeshEmbedding p (insertMax s π'), s ∈ m.img ∧ r ≤ (m i₂).val) := by
    rw [avoidFrom_iff]; push Not
    exact ⟨fun ⟨m, hm⟩ ↦ if hs : s ∈ m.img then Or.inr ⟨m, hs, hm⟩ else Or.inl ⟨m, hs, hm⟩,
      fun h ↦ h.elim (fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩) (fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩)⟩
  rw [hsplit, hold, imp_iff_not_or]
  exact or_congr_right ⟨fun ⟨m, hm, hr⟩ ↦
      ⟨hiff.mp ⟨m, hm⟩, hr.trans_eq (unique_and_last_eq_two_of_mem_img hb m hm).1⟩,
    fun ⟨hc, hr⟩ ↦ let ⟨m, hm⟩ := hiff.mpr hc
      ⟨m, hm, (unique_and_last_eq_two_of_mem_img hb m hm).1.symm ▸ hr⟩⟩

/-- Exact `insertMax` transition for `avoidFrom pairS21.1` (`2 ≤ n`). -/
theorem avoidFrom_insertMax_fst_pairS21 {n : ℕ} (hn : 2 ≤ n) (s : Fin (n + 1))
    (π' : Equiv.Perm (Fin n)) (r : ℕ) :
    avoidFrom pairS21.1 r (insertMax s π') ↔
      avoidFrom pairS21.1 (max s.val (r - 1)) π' ∧
        ¬ (s.val = 2 ∧ π' ⟨0, by omega⟩ < π' ⟨1, hn⟩ ∧ r ≤ 2) := by
  rw [← and_assoc]
  exact avoidFrom_insertMax_of_boxedLow3 ⟨rfl, by decide, by decide⟩ (by decide) s π' r
    (exists_new_perm123_iff hn rfl ⟨rfl, by decide, by decide⟩ s π')

/-- Exact `insertMax` transition for `avoidFrom pairS21.2` (`2 ≤ n`). -/
theorem avoidFrom_insertMax_snd_pairS21 {n : ℕ} (hn : 2 ≤ n) (s : Fin (n + 1))
    (π' : Equiv.Perm (Fin n)) (r : ℕ) :
    avoidFrom pairS21.2 r (insertMax s π') ↔
      avoidFrom pairS21.2 (max s.val (r - 1)) π' ∧
        ¬ (s.val = 0 ∧ π' ⟨1, hn⟩ < π' ⟨0, by omega⟩ ∧ r ≤ 2) := by
  rw [← and_assoc]
  exact avoidFrom_insertMax_of_boxedLow3 ⟨rfl, by decide, by decide⟩ (by decide) s π' r
    (exists_new_perm321_iff hn rfl ⟨rfl, by decide, by decide⟩ s π')

/-- Permutations `ω ∈ S_n` (`2 ≤ n`) with `ω 1 < ω 0` satisfying `avoidFrom pairS21.1 r ω`. -/
def s21AvoidDesc1 (n r : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ h : 2 ≤ n, ω ⟨1, h⟩ < ω ⟨0, by omega⟩ ∧ avoidFrom pairS21.1 r ω).card
/-- Permutations `ω ∈ S_n` (`2 ≤ n`) with `ω 0 < ω 1` satisfying `avoidFrom pairS21.1 r ω`. -/
def s21AvoidAsc1 (n r : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ h : 2 ≤ n, ω ⟨0, by omega⟩ < ω ⟨1, h⟩ ∧ avoidFrom pairS21.1 r ω).card
/-- Permutations `ω ∈ S_n` (`2 ≤ n`) with `ω 1 < ω 0` satisfying `avoidFrom pairS21.2 r ω`. -/
def s21AvoidDesc2 (n r : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ h : 2 ≤ n, ω ⟨1, h⟩ < ω ⟨0, by omega⟩ ∧ avoidFrom pairS21.2 r ω).card
/-- Permutations `ω ∈ S_n` (`2 ≤ n`) with `ω 0 < ω 1` satisfying `avoidFrom pairS21.2 r ω`. -/
def s21AvoidAsc2 (n r : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    ∃ h : 2 ≤ n, ω ⟨0, by omega⟩ < ω ⟨1, h⟩ ∧ avoidFrom pairS21.2 r ω).card
theorem s21AvoidDesc1_def (n r : ℕ) : s21AvoidDesc1 n r =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ h : 2 ≤ n, ω ⟨1, h⟩ < ω ⟨0, by omega⟩ ∧ avoidFrom pairS21.1 r ω).card := by rfl
theorem s21AvoidAsc1_def (n r : ℕ) : s21AvoidAsc1 n r =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ h : 2 ≤ n, ω ⟨0, by omega⟩ < ω ⟨1, h⟩ ∧ avoidFrom pairS21.1 r ω).card := by rfl
theorem s21AvoidDesc2_def (n r : ℕ) : s21AvoidDesc2 n r =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ h : 2 ≤ n, ω ⟨1, h⟩ < ω ⟨0, by omega⟩ ∧ avoidFrom pairS21.2 r ω).card := by rfl
theorem s21AvoidAsc2_def (n r : ℕ) : s21AvoidAsc2 n r =
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      ∃ h : 2 ≤ n, ω ⟨0, by omega⟩ < ω ⟨1, h⟩ ∧ avoidFrom pairS21.2 r ω).card := by rfl

private lemma s21Avoid_le_two_eq_zero (n : ℕ) {r : ℕ} (hr : r ≤ 2) :
    s21AvoidDesc1 n r = s21AvoidDesc1 n 0 ∧ s21AvoidAsc1 n r = s21AvoidAsc1 n 0 ∧
      s21AvoidDesc2 n r = s21AvoidDesc2 n 0 ∧ s21AvoidAsc2 n r = s21AvoidAsc2 n 0 := by
  have h1 := avoidFrom_iff_avoidFrom_zero_of_le_two (n := n) (p := pairS21.1) rfl hr
  have h2 := avoidFrom_iff_avoidFrom_zero_of_le_two (n := n) (p := pairS21.2) rfl hr
  exact ⟨countInit_congr false fun _ ω _ ↦ h1 ω, countInit_congr true fun _ ω _ ↦ h1 ω,
    countInit_congr false fun _ ω _ ↦ h2 ω, countInit_congr true fun _ ω _ ↦ h2 ω⟩

private lemma s21Avoid_two (r : ℕ) :
    s21AvoidDesc1 2 r = 1 ∧ s21AvoidAsc1 2 r = 1 ∧
      s21AvoidDesc2 2 r = 1 ∧ s21AvoidAsc2 2 r = 1 := by
  have ht1 : ∀ ω : Equiv.Perm (Fin 2), avoidFrom pairS21.1 r ω ↔ True := fun ω ↦
    iff_true_intro ((avoidFrom_iff _ _ _).mpr fun m ↦
      False.elim (ω.not_containsMesh_of_lt pairS21.1 (by decide) ⟨m⟩))
  have ht2 : ∀ ω : Equiv.Perm (Fin 2), avoidFrom pairS21.2 r ω ↔ True := fun ω ↦
    iff_true_intro ((avoidFrom_iff _ _ _).mpr fun m ↦
      False.elim (ω.not_containsMesh_of_lt pairS21.2 (by decide) ⟨m⟩))
  simp only [s21AvoidDesc1_def, s21AvoidAsc1_def, s21AvoidDesc2_def, s21AvoidAsc2_def, ht1, ht2]
  decide

/-- Simultaneous exchange symmetry between `(s21AvoidDesc1, s21AvoidAsc1)` and
`(s21AvoidAsc2, s21AvoidDesc2)` for all `n, r : ℕ`. -/
theorem s21AvoidDesc1_eq_s21AvoidAsc2_and_s21AvoidAsc1_eq_s21AvoidDesc2 (n : ℕ) :
    ∀ r : ℕ, s21AvoidDesc1 n r = s21AvoidAsc2 n r ∧ s21AvoidAsc1 n r = s21AvoidDesc2 n r := by
  induction n with
  | zero =>
    exact fun _ ↦ ⟨(countInit_lt_two false (n := 0) (by omega) _).trans
        (countInit_lt_two true (n := 0) (by omega) _).symm,
      (countInit_lt_two true (n := 0) (by omega) _).trans
        (countInit_lt_two false (n := 0) (by omega) _).symm⟩
  | succ m ih =>
    intro r; rcases lt_trichotomy m 1 with hm | rfl | hm
    · obtain rfl : m = 0 := by omega
      exact ⟨(countInit_lt_two false (n := 1) (by omega) _).trans
          (countInit_lt_two true (n := 1) (by omega) _).symm,
        (countInit_lt_two true (n := 1) (by omega) _).trans
          (countInit_lt_two false (n := 1) (by omega) _).symm⟩
    · simp [s21Avoid_two r]
    · have hm2 : 2 ≤ m := by omega
      have hd1_s : ∀ s : Fin (m + 1),
          countInit false m (fun π' ↦ avoidFrom pairS21.1 r (insertMax s π')) =
            s21AvoidDesc1 m (max s.val (r - 1)) := fun s ↦
        countInit_congr false fun _ π' hd ↦ by
          dsimp [initRel] at hd; rw [avoidFrom_insertMax_fst_pairS21 hm2]; simp [not_lt_of_gt hd]
      have ha1_ne2 : ∀ s : Fin (m + 1), s.val ≠ 2 →
          countInit true m (fun π' ↦ avoidFrom pairS21.1 r (insertMax s π')) =
            s21AvoidAsc1 m (max s.val (r - 1)) := fun s hs2 ↦
        countInit_congr true fun _ π' _ ↦ by rw [avoidFrom_insertMax_fst_pairS21 hm2]; simp [hs2]
      have ha2_ne0 : ∀ s : Fin (m + 1), s ≠ 0 →
          countInit true m (fun π' ↦ avoidFrom pairS21.2 r (insertMax s π')) =
            s21AvoidAsc2 m (max s.val (r - 1)) := fun s hs0 ↦
        countInit_congr true fun _ π' _ ↦ by rw [avoidFrom_insertMax_snd_pairS21 hm2]; simp [hs0]
      have hd2_ne0 : ∀ s : Fin (m + 1), s ≠ 0 →
          countInit false m (fun π' ↦ avoidFrom pairS21.2 r (insertMax s π')) =
            s21AvoidDesc2 m (max s.val (r - 1)) := fun s hs0 ↦
        countInit_congr false fun _ π' _ ↦ by rw [avoidFrom_insertMax_snd_pairS21 hm2]; simp [hs0]
      have ha1_2 : countInit true m (fun π' ↦ avoidFrom pairS21.1 r (insertMax ⟨2, by omega⟩ π')) =
          if r ≤ 2 then 0 else s21AvoidAsc1 m (max 2 (r - 1)) := by
        split_ifs with hr
        · exact countInit_eq_zero true fun _ π' ha hav ↦
            ((avoidFrom_insertMax_fst_pairS21 hm2 ⟨2, by omega⟩ π' r).mp hav).2 ⟨rfl, ha, hr⟩
        · exact countInit_congr true fun _ π' _ ↦ by
            rw [avoidFrom_insertMax_fst_pairS21 hm2]; simp [hr]
      have hd2_0 : countInit false m (fun π' ↦ avoidFrom pairS21.2 r (insertMax ⟨0, by omega⟩ π')) =
          if r ≤ 2 then 0 else s21AvoidDesc2 m (r - 1) := by
        split_ifs with hr
        · exact countInit_eq_zero false fun _ π' hd hav ↦
            ((avoidFrom_insertMax_snd_pairS21 hm2 ⟨0, by omega⟩ π' r).mp hav).2 ⟨rfl, hd, hr⟩
        · exact countInit_congr false fun _ π' _ ↦ by
            rw [avoidFrom_insertMax_snd_pairS21 hm2]; simp [hr]
      have ha2_0 : countInit true m (fun π' ↦ avoidFrom pairS21.2 r (insertMax ⟨0, by omega⟩ π')) =
          s21AvoidAsc2 m (r - 1) := countInit_congr true fun _ π' ha ↦ by
        dsimp [initRel] at ha; rw [avoidFrom_insertMax_snd_pairS21 hm2]; simp [not_lt_of_gt ha]
      have hne0 : ∀ s : Fin (m + 1), 1 ≤ s.val → s ≠ 0 := fun s hs h ↦ by subst h; simp at hs
      refine ⟨?_, ?_⟩
      · change countInit false (m + 1) _ = countInit true (m + 1) _
        rw [countDesc_succ hm2, countAsc_succ hm2, hd1_s ⟨0, by omega⟩,
            ha1_ne2 ⟨0, by omega⟩ (by dsimp; omega), hd1_s ⟨2, by omega⟩,
            hd2_ne0 ⟨1, by omega⟩ (hne0 _ (by dsimp; omega)),
            ha2_ne0 ⟨1, by omega⟩ (hne0 _ (by dsimp; omega)),
            ha2_ne0 ⟨2, by omega⟩ (hne0 _ (by dsimp; omega)),
            Finset.sum_congr rfl fun s hs ↦ (hd1_s s).trans ((ih _).1.trans
              (ha2_ne0 s (hne0 s (by have := (Finset.mem_filter.mp hs).2; omega))).symm)]
        simp only [Nat.zero_max]
        by_cases hr : r ≤ 2
        · have e0 := ih 0; have er := s21Avoid_le_two_eq_zero m (show r - 1 ≤ 2 by omega)
          have em1 := s21Avoid_le_two_eq_zero m (show max 1 (r - 1) ≤ 2 by omega)
          have em2 := s21Avoid_le_two_eq_zero m (show max 2 (r - 1) ≤ 2 by omega); omega
        · have hm1_eq : max 1 (r - 1) = r - 1 := by omega
          have hm2_eq : max 2 (r - 1) = r - 1 := by omega
          have er := ih (r - 1); simp only [hm1_eq, hm2_eq]; omega
      · change countInit true (m + 1) _ = countInit false (m + 1) _
        rw [countAsc_succ hm2, countDesc_succ hm2, hd1_s ⟨1, by omega⟩,
            ha1_ne2 ⟨1, by omega⟩ (by dsimp; omega), ha1_2, hd2_0, ha2_0,
            hd2_ne0 ⟨2, by omega⟩ (hne0 _ (by dsimp; omega)),
            Finset.sum_congr rfl fun s hs ↦
              (ha1_ne2 s (by have := (Finset.mem_filter.mp hs).2; omega)).trans ((ih _).2.trans
                (hd2_ne0 s (hne0 s (by have := (Finset.mem_filter.mp hs).2; omega))).symm)]
        by_cases hr : r ≤ 2
        · have e0 := ih 0; have er := s21Avoid_le_two_eq_zero m (show r - 1 ≤ 2 by omega)
          have em1 := s21Avoid_le_two_eq_zero m (show max 1 (r - 1) ≤ 2 by omega)
          have em2 := s21Avoid_le_two_eq_zero m (show max 2 (r - 1) ≤ 2 by omega)
          simp only [hr, ↓reduceIte]; omega
        · have hm1_eq : max 1 (r - 1) = r - 1 := by omega
          have hm2_eq : max 2 (r - 1) = r - 1 := by omega
          have er := ih (r - 1); simp only [hr, ↓reduceIte, hm1_eq, hm2_eq]; omega

/-- Mesh patterns `pairS21.1` and `pairS21.2` are Wilf-equivalent. -/
theorem isWilfEquivalent_pairS21 : MeshPattern.IsWilfEquivalent pairS21.1 pairS21.2 := by
  rw [MeshPattern.isWilfEquivalent_iff_avoidsMesh]; intro n
  by_cases hn : 2 ≤ n
  · simp_rw [← avoidFrom_zero_iff]
    rw [card_filter_eq_countInit_add hn (avoidFrom pairS21.1 0),
        card_filter_eq_countInit_add hn (avoidFrom pairS21.2 0)]
    rcases s21AvoidDesc1_eq_s21AvoidAsc2_and_s21AvoidAsc1_eq_s21AvoidDesc2 n 0 with ⟨h1, h2⟩
    change s21AvoidDesc1 n 0 + s21AvoidAsc1 n 0 = s21AvoidDesc2 n 0 + s21AvoidAsc2 n 0; omega
  · refine congrArg Finset.card (Finset.filter_congr fun ω _ ↦ ?_)
    exact iff_of_true (ω.avoidsMesh_of_lt _ (by change n < 3; omega))
      (ω.avoidsMesh_of_lt _ (by change n < 3; omega))

/-- All four boxed-corner symmetric mesh patterns in `pairS21` and `pairS22` are mutually
Wilf-equivalent. -/
theorem thm_pairs_S21_S22_wilf :
    MeshPattern.IsWilfEquivalent pairS21.1 pairS21.2 ∧
      MeshPattern.IsWilfEquivalent pairS21.1 pairS22.1 ∧
      MeshPattern.IsWilfEquivalent pairS21.1 pairS22.2 ∧
      MeshPattern.IsWilfEquivalent pairS22.1 pairS22.2 :=
  ⟨isWilfEquivalent_pairS21, isWilfEquivalent_fst_pairS21_pairS22,
   isWilfEquivalent_pairS21.trans isWilfEquivalent_snd_pairS21_pairS22,
   isWilfEquivalent_fst_pairS21_pairS22.symm.trans
     (isWilfEquivalent_pairS21.trans isWilfEquivalent_snd_pairS21_pairS22)⟩

/-! ### 4. Counterexample to injectivity of the auxiliary lex-first swap map on `S_4` -/

/-- Single step of the auxiliary lexicographically-first `pairS21.2` swap operation on `S_n`. -/
def s21LexFirstSwapStep {n : ℕ} (ω : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let S : Finset (Fin n ×ₗ Fin n ×ₗ Fin n) := (ω.meshEmbeddings pairS21.2).image fun m ↦
    toLex (m ⟨0, by decide⟩, toLex (m ⟨1, by decide⟩, m ⟨2, by decide⟩))
  if h : S.Nonempty then let t := ofLex (S.min' h); ω * Equiv.swap t.1 (ofLex t.2).2 else ω
theorem s21LexFirstSwapStep_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    s21LexFirstSwapStep ω =
      let S : Finset (Fin n ×ₗ Fin n ×ₗ Fin n) := (ω.meshEmbeddings pairS21.2).image fun m ↦
        toLex (m ⟨0, by decide⟩, toLex (m ⟨1, by decide⟩, m ⟨2, by decide⟩))
      if h : S.Nonempty then let t := ofLex (S.min' h); ω * Equiv.swap t.1 (ofLex t.2).2
      else ω := by rfl

/-- On `pairS21.2`-avoiding permutations, `s21LexFirstSwapStep` is the identity. -/
theorem s21LexFirstSwapStep_of_avoidsMesh {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h : ω.AvoidsMesh pairS21.2) : s21LexFirstSwapStep ω = ω := by
  have hemp : ω.meshEmbeddings pairS21.2 = ∅ :=
    Finset.card_eq_zero.mp (Equiv.Perm.meshCount_eq_zero_iff.mpr h)
  simp [s21LexFirstSwapStep, hemp]

/-- When `m` is lexicographically minimal among all `pairS21.2` occurrences in `ω`,
`s21LexFirstSwapStep ω` swaps the values at positions `m 0` and `m 2`. -/
theorem s21LexFirstSwapStep_eq_of_lex_min {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (m : Equiv.Perm.MeshEmbedding pairS21.2 ω)
    (hmin : ∀ m' : Equiv.Perm.MeshEmbedding pairS21.2 ω,
      m ⟨0, by decide⟩ < m' ⟨0, by decide⟩ ∨ (m ⟨0, by decide⟩ = m' ⟨0, by decide⟩ ∧
        (m ⟨1, by decide⟩ < m' ⟨1, by decide⟩ ∨ (m ⟨1, by decide⟩ = m' ⟨1, by decide⟩ ∧
          m ⟨2, by decide⟩ ≤ m' ⟨2, by decide⟩)))) :
    s21LexFirstSwapStep ω = ω * Equiv.swap (m ⟨0, by decide⟩) (m ⟨2, by decide⟩) := by
  let S : Finset (Fin n ×ₗ Fin n ×ₗ Fin n) := (ω.meshEmbeddings pairS21.2).image fun m' ↦
    toLex (m' ⟨0, by decide⟩, toLex (m' ⟨1, by decide⟩, m' ⟨2, by decide⟩))
  let x₀ : Fin n ×ₗ Fin n ×ₗ Fin n :=
    toLex (m ⟨0, by decide⟩, toLex (m ⟨1, by decide⟩, m ⟨2, by decide⟩))
  have hx₀ : x₀ ∈ S := Finset.mem_image.mpr ⟨m, Equiv.Perm.mem_meshEmbeddings m, rfl⟩
  have hne : S.Nonempty := ⟨x₀, hx₀⟩
  have hmin_eq : S.min' hne = x₀ := by
    refine le_antisymm (Finset.min'_le S x₀ hx₀) (Finset.le_min' S hne x₀ fun y hy ↦ ?_)
    rcases Finset.mem_image.mp hy with ⟨m', _, rfl⟩
    simpa only [x₀, Prod.Lex.toLex_le_toLex] using hmin m'
  change (if h : S.Nonempty then
    ω * Equiv.swap (ofLex (S.min' h)).1 (ofLex (ofLex (S.min' h)).2).2 else ω) = _
  simp only [hne, ↓reduceDIte, hmin_eq]; rfl

/-- The permutation `3241` (`[2, 1, 3, 0]` in `0`-indexed `Equiv.Perm (Fin 4)`). -/
def perm3241 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [3, 2, 4, 1] (by decide) (by decide) (by decide)).perm
/-- The permutation `4213` (`[3, 1, 0, 2]` in `0`-indexed `Equiv.Perm (Fin 4)`). -/
def perm4213 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [4, 2, 1, 3] (by decide) (by decide) (by decide)).perm
/-- The permutation `1243` (`[0, 1, 3, 2]` in `0`-indexed `Equiv.Perm (Fin 4)`). -/
def perm1243 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [1, 2, 4, 3] (by decide) (by decide) (by decide)).perm
theorem perm3241_def : perm3241 =
    (PatternPerm.ofList [3, 2, 4, 1] (by decide) (by decide) (by decide)).perm := by rfl
theorem perm4213_def : perm4213 =
    (PatternPerm.ofList [4, 2, 1, 3] (by decide) (by decide) (by decide)).perm := by rfl
theorem perm1243_def : perm1243 =
    (PatternPerm.ofList [1, 2, 4, 3] (by decide) (by decide) (by decide)).perm := by rfl

/-- Explicit `0`-indexed values `[2, 1, 3, 0]`, `[3, 1, 0, 2]`, and `[0, 1, 3, 2]`. -/
theorem perm3241_perm4213_perm1243_values :
    (perm3241 0 = 2 ∧ perm3241 1 = 1 ∧ perm3241 2 = 3 ∧ perm3241 3 = 0) ∧
      (perm4213 0 = 3 ∧ perm4213 1 = 1 ∧ perm4213 2 = 0 ∧ perm4213 3 = 2) ∧
      (perm1243 0 = 0 ∧ perm1243 1 = 1 ∧ perm1243 2 = 3 ∧ perm1243 3 = 2) := by decide
/-- `s21LexFirstSwapStep` maps `perm3241` in one step to `perm1243`. -/
theorem s21LexFirstSwapStep_perm3241 : s21LexFirstSwapStep perm3241 = perm1243 := by decide
/-- `s21LexFirstSwapStep` maps `perm4213` in one step to `perm1243`. -/
theorem s21LexFirstSwapStep_perm4213 : s21LexFirstSwapStep perm4213 = perm1243 := by decide

/-- Non-injectivity counterexample in `S_4` for the auxiliary iterated `pairS21.2`-swap map:
`perm3241` and `perm4213` are distinct permutations avoiding `pairS21.1` that both map in a
single terminating step under `s21LexFirstSwapStep` to `perm1243`. -/
theorem s21LexFirstSwapStep_not_injective_fin4 :
    perm3241.AvoidsMesh pairS21.1 ∧ perm4213.AvoidsMesh pairS21.1 ∧ perm3241 ≠ perm4213 ∧
      (s21LexFirstSwapStep perm3241).AvoidsMesh pairS21.2 ∧
      (s21LexFirstSwapStep perm4213).AvoidsMesh pairS21.2 ∧
      s21LexFirstSwapStep perm3241 = s21LexFirstSwapStep perm4213 :=
  ⟨by decide, by decide, by decide,
   by rw [s21LexFirstSwapStep_perm3241]; decide,
   by rw [s21LexFirstSwapStep_perm4213]; decide,
   s21LexFirstSwapStep_perm3241.trans s21LexFirstSwapStep_perm4213.symm⟩

end Papers.arxiv_2501_00357
