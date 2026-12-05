module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   accumulate infinitely often", arXiv:2506.03080, https://arxiv.org/abs/2506.03080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03080.Constructions
public import PaperLib.Combinatorics.Hypergraph.Supersaturation

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Part II: `GLZ` Homomorphism Lemma and Turán Density Limit (`arXiv:2506.03080` §3)

Formalization of Section 3, Part II of Conlon–Schülke (`arXiv:2506.03080`), establishing the
`GLZ` family `glzFamily k s = {GLZ^{(k)}(s, i, m) : i ≥ 1, m ≥ 2}`, the dense blow-up plus
pigeonhole and zycle-cycling homomorphism theorem `exists_gluedLadderZycle_isHom_of_dense`, and
the matching upper and lower Turán density bounds showing `turanDensity k (glzFamily k s) = α`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_03080.glzMember`, `glzMember_def`, `glzMember_isIso`
- `Papers.arxiv_2506_03080.glzFamily`, `glzFamily_def`, `mem_glzFamily_iff`,
  `isFree_glzFamily_iff`
- `Papers.arxiv_2506_03080.exists_gluedLadderZycle_isHom_of_dense`
- `Papers.arxiv_2506_03080.exists_singleTuranDensity_gluedLadderZycle_le`
- `Papers.arxiv_2506_03080.singleTuranDensity_uniformGluedLadder_le_gluedLadderZycle`
- `Papers.arxiv_2506_03080.turanDensity_glzFamily_eq`

## Source correspondence

- `main.tex`, Section 3 (`\subsection{Part II}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03080

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### 1. The `GLZ` family -/

section GlzFamily

private lemma isIso_embeds_iff {r : ℕ} {U₁ U₂ V : Type*} [DecidableEq V]
    {F₁ : UniformHypergraph r U₁} {F₂ : UniformHypergraph r U₂} {H : UniformHypergraph r V}
    (hiso : F₁.IsIso F₂) : F₁.Embeds H ↔ F₂.Embeds H := by
  classical
  rcases isIso_iff.mp hiso with ⟨φ⟩
  refine ⟨fun hemb ↦ ?_, fun hemb ↦ ?_⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact (hf.comp φ.symm.isInducedEmbed.isEmbed).embeds
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact (hf.comp φ.isInducedEmbed.isEmbed).embeds

/-- Canonical `Fin n` representative of `gluedLadderZycle k s i m` in the Turán family format. -/
noncomputable def glzMember (k s i m : ℕ) : Σ n : ℕ, UniformHypergraph k (Fin n) :=
  ⟨Fintype.card (GluedLadderZycleVertex k s i m),
    (gluedLadderZycle k s i m).mapEquiv (Fintype.equivFin _)⟩

/-- Definitional unfolding of `glzMember k s i m`. -/
lemma glzMember_def (k s i m : ℕ) :
    glzMember k s i m =
      ⟨Fintype.card (GluedLadderZycleVertex k s i m),
        (gluedLadderZycle k s i m).mapEquiv (Fintype.equivFin _)⟩ := by rfl

/-- `gluedLadderZycle k s i m` is isomorphic to its canonical representative
`(glzMember k s i m).2`. -/
theorem glzMember_isIso (k s i m : ℕ) : (gluedLadderZycle k s i m).IsIso (glzMember k s i m).2 :=
  isIso_iff.mpr ⟨(gluedLadderZycle k s i m).isoMapEquiv (Fintype.equivFin _)⟩

/-- The infinite family `{GLZ^{(k)}(s, i, m) : i ≥ 1, m ≥ 2}` of glued ladder-zycles. -/
noncomputable def glzFamily (k s : ℕ) : Set (Σ n : ℕ, UniformHypergraph k (Fin n)) :=
  {G | ∃ i m : ℕ, 1 ≤ i ∧ 2 ≤ m ∧ G = glzMember k s i m}

/-- Definitional unfolding of `glzFamily k s`. -/
lemma glzFamily_def (k s : ℕ) :
    glzFamily k s = {G | ∃ i m : ℕ, 1 ≤ i ∧ 2 ≤ m ∧ G = glzMember k s i m} := by rfl

/-- Membership characterization for `glzFamily k s`. -/
@[simp, grind =] lemma mem_glzFamily_iff {k s : ℕ}
    {G : Σ n : ℕ, UniformHypergraph k (Fin n)} :
    G ∈ glzFamily k s ↔ ∃ i m : ℕ, 1 ≤ i ∧ 2 ≤ m ∧ G = glzMember k s i m := Iff.rfl

/-- `H` is `(glzFamily k s)`-free if and only if no `gluedLadderZycle k s i m` (`1 ≤ i`, `2 ≤ m`)
embeds into `H`. -/
theorem isFree_glzFamily_iff {k s : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph k V} :
    H.IsFree (glzFamily k s) ↔
      ∀ i m : ℕ, 1 ≤ i → 2 ≤ m → ¬ (gluedLadderZycle k s i m).Embeds H := by
  rw [isFree_iff]
  refine ⟨fun h i m hi hm hemb ↦ ?_, fun h G hG hemb ↦ ?_⟩
  · exact h (glzMember k s i m) (mem_glzFamily_iff.mpr ⟨i, m, hi, hm, rfl⟩)
      ((isIso_embeds_iff (glzMember_isIso k s i m)).mp hemb)
  · rcases mem_glzFamily_iff.mp hG with ⟨i, m, hi, hm, rfl⟩
    exact h i m hi hm ((isIso_embeds_iff (glzMember_isIso k s i m)).mpr hemb)

end GlzFamily

/-! ### 2. Blow-up, pigeonhole, and zycle-cycling homomorphism -/

section HomomorphismLemma

private lemma lt_of_le_of_ratio {k t : ℕ} {α ε : ℝ} (hk : 3 ≤ k) (hα0 : 0 ≤ α) (hε : 0 < ε)
    (ht : k ≤ t) (ht_ratio : α + ε / 2 ≤ (α + ε) * (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k) :
    k < t := by
  by_contra hle
  have htk : t = k := by omega
  rw [htk, sub_self, zero_div, zero_pow (by omega)] at ht_ratio
  linarith

private lemma two_le_choose_pred_of_lt {k t : ℕ} (hk : 3 ≤ k) (hkt : k < t) :
    2 ≤ t.choose (k - 1) := by
  have h1 : (k + 1).choose (k - 1) ≤ t.choose (k - 1) := Nat.choose_le_choose (k - 1) hkt
  have h2 : (k + 1).choose (k - 1) = (k + 1).choose 2 := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1)]
    congr 1; omega
  have h3 : 4 ≤ k + 1 := by omega
  have h4 : (4 : ℕ).choose 2 ≤ (k + 1).choose 2 := Nat.choose_le_choose 2 h3
  have h5 : (4 : ℕ).choose 2 = 6 := by decide
  omega

private lemma two_le_factorial_of_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ≤ n.factorial := by
  calc 2 = (2 : ℕ).factorial := by decide
    _ ≤ n.factorial := Nat.factorial_le hn

private lemma blowup_ratio_choose_le {k t m : ℕ} (ht : k ≤ t) :
    (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k * ((t * m).choose k : ℝ) ≤
      (t.choose k : ℝ) * (m : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hk0 : k = 0 := by omega
    subst hk0; simp
  have ht_ne : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht_pos).ne'
  have hsub_nn : (0 : ℝ) ≤ (t : ℝ) - (k : ℝ) := by
    rw [sub_nonneg]; exact Nat.cast_le.mpr ht
  have hratio_nn : (0 : ℝ) ≤ ((t : ℝ) - (k : ℝ)) / (t : ℝ) :=
    div_nonneg hsub_nn (Nat.cast_nonneg t)
  have h1 : ((t * m).choose k : ℝ) ≤ ((t : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ) := by
    simpa [Nat.cast_mul] using (Nat.choose_le_pow_div k (t * m) : ((t * m).choose k : ℝ) ≤ _)
  have h2 : (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k * ((t * m).choose k : ℝ) ≤
      (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k * (((t : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hratio_nn k)
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have h3 : (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k * (((t : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ)) =
      (((t : ℝ) - (k : ℝ)) ^ k / (k.factorial : ℝ)) * (m : ℝ) ^ k := by
    rw [div_pow, mul_pow]
    field_simp [ht_ne, hfac_ne]
  have hpow_le : ((t : ℝ) - (k : ℝ)) ^ k ≤ ((t + 1 - k : ℕ) : ℝ) ^ k := by
    refine pow_le_pow_left₀ hsub_nn ?_ k
    have hnat : t - k ≤ t + 1 - k := by omega
    rw [← Nat.cast_sub ht]
    exact Nat.cast_le.mpr hnat
  have h4 : ((t : ℝ) - (k : ℝ)) ^ k / (k.factorial : ℝ) ≤ (t.choose k : ℝ) := by
    calc ((t : ℝ) - (k : ℝ)) ^ k / (k.factorial : ℝ)
        ≤ ((t + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ ≤ (t.choose k : ℝ) := Nat.pow_le_choose k t
  have h5 : (((t : ℝ) - (k : ℝ)) ^ k / (k.factorial : ℝ)) * (m : ℝ) ^ k ≤
      (t.choose k : ℝ) * (m : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right h4 (pow_nonneg (Nat.cast_nonneg m) k)
  exact (h2.trans_eq h3).trans h5

private lemma rungImage_card_and_adj_ne {k ℓ : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    {g : ((Fin ℓ × Fin (k - 1)) ⊕ Unit) → V} (hg : (ladder k ℓ).IsHom H g) :
    (∀ i : Fin ℓ, #((ladderRung k ℓ i).image g) = k - 1) ∧
      (∀ i : Fin (ℓ - 1),
        (ladderRung k ℓ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩).image g ≠
          (ladderRung k ℓ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩).image g) := by
  have hrung_card : ∀ i : Fin ℓ, #((ladderRung k ℓ i).image g) = k - 1 := fun i ↦ by
    have he_exists : ∃ e ∈ (ladder k ℓ).edges, ladderRung k ℓ i ⊆ e := by
      by_cases hi : i.1 < ℓ - 1
      · refine ⟨insert (Sum.inl (⟨i.1 + 1, by omega⟩, ⟨0, by omega⟩))
            (ladderRung k ℓ ⟨i.1, by omega⟩), ?_, ?_⟩
        · exact (mem_edges_ladder_iff hk hℓ).mpr (Or.inl ⟨⟨i.1, hi⟩, ⟨0, by omega⟩, rfl⟩)
        · exact subset_insert _ _
      · have hil : i = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ :=
          Fin.ext (by dsimp; have := i.isLt; omega)
        rw [hil]
        exact ⟨insert (Sum.inr ()) (ladderRung k ℓ ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩),
          (mem_edges_ladder_iff hk hℓ).mpr (Or.inr rfl), subset_insert _ _⟩
    rcases he_exists with ⟨e, he, hsub⟩
    have hinj : Set.InjOn g (ladderRung k ℓ i : Set _) :=
      (hg.injOn he).mono (Finset.coe_subset.mpr hsub)
    rw [card_image_of_injOn hinj]
    rw [ladderRung_def, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)]
    simp
  refine ⟨hrung_card, fun i hEq ↦ ?_⟩
  let i₀ : Fin ℓ := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩
  let i₁ : Fin ℓ := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  let next : (Fin ℓ × Fin (k - 1)) ⊕ Unit := Sum.inl (i₁, j₀)
  have he : insert next (ladderRung k ℓ i₀) ∈ (ladder k ℓ).edges :=
    (mem_edges_ladder_iff hk hℓ).mpr (Or.inl ⟨i, j₀, rfl⟩)
  have hnext_not : next ∉ ladderRung k ℓ i₀ := by
    rw [mem_ladderRung_iff]
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hj)).1
    dsimp [i₁, i₀] at hv
    omega
  have hgnext_mem : g next ∈ (ladderRung k ℓ i₁).image g :=
    mem_image_of_mem g (mem_ladderRung_iff.mpr ⟨j₀, rfl⟩)
  rw [← hEq, mem_image] at hgnext_mem
  rcases hgnext_mem with ⟨v, hv, hgv⟩
  have hinj := hg.injOn he
  have hveq : v = next := hinj (mem_coe.mpr (mem_insert_of_mem hv))
    (mem_coe.mpr (mem_insert_self _ _)) hgv
  exact hnext_not (hveq ▸ hv)

private lemma zycle_isHom_of_rung_eq {k ℓ : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    {g : ((Fin ℓ × Fin (k - 1)) ⊕ Unit) → V} (hg : (ladder k ℓ).IsHom H g)
    {i' i : Fin ℓ} (hi : i' < i) (hd2 : 2 ≤ i.1 - i'.1)
    (hS : (ladderRung k ℓ i').image g = (ladderRung k ℓ i).image g) :
    ∃ fZ : (Fin (i.1 - i'.1) × Fin (k - 1)) → V,
      (zycle k (i.1 - i'.1)).IsHom H fZ ∧
      ∀ j : Fin (k - 1), fZ (⟨0, by omega⟩, j) = g (Sum.inl (i', j)) := by
  let d := i.1 - i'.1
  let fZ : (Fin d × Fin (k - 1)) → V := fun (q, j) ↦ g (Sum.inl (⟨i'.1 + q.1, by omega⟩, j))
  refine ⟨fZ, isHom_iff.mpr fun e he ↦ ?_, fun j ↦ ?_⟩
  · rcases (mem_edges_zycle_iff hk (by omega : 2 ≤ d)).mp he with ⟨q, j, rfl⟩
    have hrung_img : (zycleRung k d q).image fZ =
        (ladderRung k ℓ ⟨i'.1 + q.1, by omega⟩).image g := by
      rw [zycleRung_def, ladderRung_def, image_image, image_image]
      exact image_congr fun _ _ ↦ rfl
    rw [image_insert, hrung_img]
    by_cases hq : q.1 + 1 < d
    · have hfst : fZ (⟨(q.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, j) =
          g (Sum.inl (⟨i'.1 + q.1 + 1, by omega⟩, j)) := by
        dsimp only [fZ]
        congr 3
        exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hq]; omega)
      rw [hfst]
      let e₀ := insert (Sum.inl (⟨(i'.1 + q.1) + 1, by omega⟩, j))
        (ladderRung k ℓ ⟨i'.1 + q.1, by omega⟩)
      have he₀ : e₀ ∈ (ladder k ℓ).edges :=
        (mem_edges_ladder_iff hk hℓ).mpr (Or.inl ⟨⟨i'.1 + q.1, by omega⟩, j, rfl⟩)
      simpa [e₀] using (isHom_iff.mp hg) e₀ he₀
    · have hq1 : q.1 + 1 = d := by omega
      have hfst : fZ (⟨(q.1 + 1) % d, Nat.mod_lt _ (by omega)⟩, j) = g (Sum.inl (i', j)) := by
        dsimp only [fZ]
        congr 3
        exact Fin.ext (by dsimp; rw [hq1, Nat.mod_self, add_zero])
      have hmem : g (Sum.inl (i', j)) ∈ (ladderRung k ℓ i).image g := by
        rw [← hS]; exact mem_image_of_mem g (mem_ladderRung_iff.mpr ⟨j, rfl⟩)
      rcases mem_image.mp hmem with ⟨v, hv, hgv⟩
      rcases mem_ladderRung_iff.mp hv with ⟨j', rfl⟩
      rw [hfst, ← hgv]
      have hi_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin ℓ) = i := Fin.ext (by dsimp; omega)
      have hq_eq : (⟨i'.1 + q.1, by omega⟩ : Fin ℓ) = ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hq_eq]
      let e₀ := insert (Sum.inl (⟨(i.1 - 1) + 1, by omega⟩, j'))
        (ladderRung k ℓ ⟨i.1 - 1, by omega⟩)
      have he₀ : e₀ ∈ (ladder k ℓ).edges :=
        (mem_edges_ladder_iff hk hℓ).mpr (Or.inl ⟨⟨i.1 - 1, by omega⟩, j', rfl⟩)
      have hedge := (isHom_iff.mp hg) e₀ he₀
      rwa [image_insert, hi_eq] at hedge
  · rfl

private lemma ladderZycle_isHom_of_zycle {k ℓ L₀ : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) (hL₀ : 2 ≤ L₀)
    {g : ((Fin ℓ × Fin (k - 1)) ⊕ Unit) → V} (hg : (ladder k ℓ).IsHom H g)
    (i' : Fin ℓ) {hZ : (Fin L₀ × Fin (k - 1)) → V} (hhZ : (zycle k L₀).IsHom H hZ)
    (hZ0 : ∀ j : Fin (k - 1), hZ (⟨0, by omega⟩, j) = g (Sum.inl (i', j))) :
    ∃ φ : ((Fin (i'.1 + 1) ⊕ Fin (L₀ - 1)) × Fin (k - 1)) → V,
      (ladderZycle k (i'.1 + 1) L₀).IsHom H φ ∧
      (∀ j : Fin (k - 1), φ (Sum.inl ⟨0, Nat.succ_pos _⟩, j) = g (Sum.inl (⟨0, hℓ⟩, j))) := by
  let m := i'.1 + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  let φ : ((Fin m ⊕ Fin (L₀ - 1)) × Fin (k - 1)) → V
    | (Sum.inl a, j) => g (Sum.inl (⟨a.1, by omega⟩, j))
    | (Sum.inr b, j) => hZ (⟨b.1 + 1, by omega⟩, j)
  refine ⟨φ, isHom_iff.mpr fun e he ↦ ?_, fun _ ↦ rfl⟩
  rcases (mem_edges_ladderZycle_iff hk hm hL₀).mp he with ⟨x, j, rfl⟩
  rw [image_insert]
  cases x with
  | inl a =>
    have hrung : (ladderZycleRung k m L₀ (Sum.inl a)).image φ =
        (ladderRung k ℓ ⟨a.1, by omega⟩).image g := by
      rw [ladderZycleRung_def, ladderRung_def, image_image, image_image]
      exact image_congr fun _ _ ↦ rfl
    by_cases ha : a.1 + 1 < m
    · have hnext : rungNext hm hL₀ (Sum.inl a) = Sum.inl ⟨a.1 + 1, ha⟩ := by
        rw [rungNext_def]; simp [ha]
      rw [hnext, hrung]
      let e₀ := insert (Sum.inl (⟨a.1 + 1, by omega⟩, j)) (ladderRung k ℓ ⟨a.1, by omega⟩)
      have he₀ : e₀ ∈ (ladder k ℓ).edges :=
        (mem_edges_ladder_iff hk hℓ).mpr (Or.inl ⟨⟨a.1, by omega⟩, j, rfl⟩)
      simpa [e₀, φ] using (isHom_iff.mp hg) e₀ he₀
    · have ha_eq : (⟨a.1, by omega⟩ : Fin ℓ) = i' := Fin.ext (by dsimp; omega)
      have hnext : rungNext hm hL₀ (Sum.inl a) = Sum.inr ⟨0, Nat.sub_pos_of_lt hL₀⟩ := by
        rw [rungNext_def]; simp [ha]
      have hrungZ : (ladderRung k ℓ i').image g = (zycleRung k L₀ ⟨0, by omega⟩).image hZ := by
        rw [ladderRung_def, zycleRung_def, image_image, image_image]
        exact image_congr fun c _ ↦ (hZ0 c).symm
      rw [hnext, hrung, ha_eq, hrungZ]
      have h1 : (⟨(0 + 1) % L₀, Nat.mod_lt _ (by omega)⟩ : Fin L₀) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      let e₀ := insert (⟨(0 + 1) % L₀, Nat.mod_lt _ (by omega)⟩, j)
        (zycleRung k L₀ ⟨0, by omega⟩)
      have he₀ : e₀ ∈ (zycle k L₀).edges :=
        (mem_edges_zycle_iff hk hL₀).mpr ⟨⟨0, by omega⟩, j, rfl⟩
      have hedge := (isHom_iff.mp hhZ) e₀ he₀
      simpa [e₀, φ, h1] using hedge
  | inr b =>
    have hrung : (ladderZycleRung k m L₀ (Sum.inr b)).image φ =
        (zycleRung k L₀ ⟨b.1 + 1, by omega⟩).image hZ := by
      rw [ladderZycleRung_def, zycleRung_def, image_image, image_image]
      exact image_congr fun _ _ ↦ rfl
    rw [hrung]
    by_cases hb : b.1 + 1 < L₀ - 1
    · have hnext : rungNext hm hL₀ (Sum.inr b) = Sum.inr ⟨b.1 + 1, hb⟩ := by
        rw [rungNext_def]; simp [hb]
      have hmod : (⟨((b.1 + 1) + 1) % L₀, Nat.mod_lt _ (by omega)⟩ : Fin L₀) =
          ⟨b.1 + 1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      let e₀ := insert (⟨((b.1 + 1) + 1) % L₀, Nat.mod_lt _ (by omega)⟩, j)
        (zycleRung k L₀ ⟨b.1 + 1, by omega⟩)
      have he₀ : e₀ ∈ (zycle k L₀).edges :=
        (mem_edges_zycle_iff hk hL₀).mpr ⟨⟨b.1 + 1, by omega⟩, j, rfl⟩
      have hedge := (isHom_iff.mp hhZ) e₀ he₀
      simpa [e₀, hnext, φ, hmod] using hedge
    · have hnext : rungNext hm hL₀ (Sum.inr b) = Sum.inl ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
        rw [rungNext_def]; simp [hb]
      have h0 : (⟨((b.1 + 1) + 1) % L₀, Nat.mod_lt _ (by omega)⟩ : Fin L₀) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show (b.1 + 1) + 1 = L₀ by omega, Nat.mod_self])
      have hfst : φ (Sum.inl ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, j) = hZ (⟨0, by omega⟩, j) := by
        dsimp [φ]
        have him : (⟨(⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).1, by omega⟩ : Fin ℓ) = i' :=
          Fin.ext (Nat.add_sub_cancel _ 1)
        rw [him]
        exact (hZ0 j).symm
      rw [hnext, hfst]
      let e₀ := insert (⟨((b.1 + 1) + 1) % L₀, Nat.mod_lt _ (by omega)⟩, j)
        (zycleRung k L₀ ⟨b.1 + 1, by omega⟩)
      have he₀ : e₀ ∈ (zycle k L₀).edges :=
        (mem_edges_zycle_iff hk hL₀).mpr ⟨⟨b.1 + 1, by omega⟩, j, rfl⟩
      have hedge := (isHom_iff.mp hhZ) e₀ he₀
      simpa [e₀, h0] using hedge

/-- **Core GLZ homomorphism lemma** (`main.tex` Part II): if
`singleTuranDensity (uniformGluedLadder k s ℓ) < α` for all `ℓ ≥ 1`, `t ≥ k` satisfies the
blow-up ratio bound, and `H` on `Fin t` has at least `(α + ε) * t.choose k` edges, then
`gluedLadderZycle k s (t.choose (k - 1) + 1) (t.choose (k - 1)).factorial` admits a homomorphism
into `H`. -/
theorem exists_gluedLadderZycle_isHom_of_dense {k s t : ℕ} {α ε : ℝ}
    (hk : 3 ≤ k) (hα0 : 0 ≤ α) (hε : 0 < ε)
    (hlt : ∀ ℓ : ℕ, 1 ≤ ℓ → singleTuranDensity (uniformGluedLadder k s ℓ) < α)
    (ht : k ≤ t)
    (ht_ratio : α + ε / 2 ≤ (α + ε) * (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k)
    (H : UniformHypergraph k (Fin t))
    (hH : (α + ε) * (t.choose k : ℝ) ≤ (#H.edges : ℝ)) :
    ∃ φ : GluedLadderZycleVertex k s (t.choose (k - 1) + 1) (t.choose (k - 1)).factorial → Fin t,
      (gluedLadderZycle k s (t.choose (k - 1) + 1) (t.choose (k - 1)).factorial).IsHom H φ := by
  have hkt : k < t := lt_of_le_of_ratio hk hα0 hε ht ht_ratio
  have hchoose2 : 2 ≤ t.choose (k - 1) := two_le_choose_pred_of_lt hk hkt
  let ℓ₀ := t.choose (k - 1) + 1
  let L₀ := (t.choose (k - 1)).factorial
  have hℓ₀ : 1 ≤ ℓ₀ := Nat.succ_pos _
  have hL₀ : 2 ≤ L₀ := two_le_factorial_of_two_le hchoose2
  have hdens_lt : singleTuranDensity (uniformGluedLadder k s ℓ₀) < α + ε / 2 :=
    lt_trans (hlt ℓ₀ hℓ₀) (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_singleTuranNumber_div_choose (uniformGluedLadder k s ℓ₀)).eventually_lt_const
      hdens_lt)
  let m := max N₀ 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have htm_ge : N₀ ≤ t * m := (le_max_left N₀ 1).trans (Nat.le_mul_of_pos_left m (by omega))
  have hkm : k ≤ t * m := ht.trans (Nat.le_mul_of_pos_right t hm1)
  have hchoose_pos : (0 : ℝ) < ((t * m).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
  have hturan_lt : (singleTuranNumber (uniformGluedLadder k s ℓ₀) (t * m) : ℝ) <
      (α + ε / 2) * ((t * m).choose k : ℝ) :=
    (div_lt_iff₀ hchoose_pos).mp (hN₀ (t * m) htm_ge)
  let Hstar := H.uniformBlowup m
  have hHstar_edges : (α + ε / 2) * ((t * m).choose k : ℝ) ≤ (#Hstar.edges : ℝ) := by
    have hcard : (#Hstar.edges : ℝ) = (#H.edges : ℝ) * (m : ℝ) ^ k := by
      exact_mod_cast card_edges_uniformBlowup H m
    rw [hcard]
    calc (α + ε / 2) * ((t * m).choose k : ℝ)
        ≤ ((α + ε) * (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k) * ((t * m).choose k : ℝ) :=
          mul_le_mul_of_nonneg_right ht_ratio (Nat.cast_nonneg _)
      _ = (α + ε) * ((((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k * ((t * m).choose k : ℝ)) := by ring
      _ ≤ (α + ε) * ((t.choose k : ℝ) * (m : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (blowup_ratio_choose_le ht) (by linarith)
      _ = ((α + ε) * (t.choose k : ℝ)) * (m : ℝ) ^ k := by ring
      _ ≤ (#H.edges : ℝ) * (m : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hH (pow_nonneg (Nat.cast_nonneg m) k)
  have hemb : (uniformGluedLadder k s ℓ₀).Embeds Hstar := by
    by_contra hnot
    have hle := card_edges_le_singleTuranNumber_of_fintype hnot
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
    have hleR :
        (#Hstar.edges : ℝ) ≤ (singleTuranNumber (uniformGluedLadder k s ℓ₀) (t * m) : ℝ) :=
      Nat.cast_le.mpr hle
    linarith
  rcases embeds_iff.mp hemb with ⟨ψ, hψ⟩
  let g : GluedLadderVertex k s (fun _ ↦ ℓ₀) → Fin t := Prod.fst ∘ ψ
  have hg_hom : (uniformGluedLadder k s ℓ₀).IsHom H g :=
    (isHom_fst_uniformBlowup H m).comp (isEmbed_iff.mp hψ).2
  let b : Fin s → Fin t := fun x ↦ g (.base x)
  have hex_r : ∀ r : Fin (s.choose 2),
      ∃ h_r : ((Fin ℓ₀ ⊕ Fin (L₀ - 1)) × Fin (k - 1)) → Fin t,
        (ladderZycle k ℓ₀ L₀).IsHom H h_r ∧
        h_r (Sum.inl ⟨0, hℓ₀⟩, ⟨k - 3, by omega⟩) = b (pairEnum s r).1.1 ∧
        h_r (Sum.inl ⟨0, hℓ₀⟩, ⟨k - 2, by omega⟩) = b (pairEnum s r).1.2 := by
    intro r
    let g_r : ((Fin ℓ₀ × Fin (k - 1)) ⊕ Unit) → Fin t :=
      g ∘ ladderEmbed k s (fun _ ↦ ℓ₀) r
    have hmem_r : (ladder k ℓ₀).IsHom (uniformGluedLadder k s ℓ₀)
        (ladderEmbed k s (fun _ ↦ ℓ₀) r) := by
      rw [uniformGluedLadder_def]
      exact (isEmbed_iff.mp (ladderEmbed_isEmbed hk (fun _ ↦ hℓ₀) r)).2
    have hg_r : (ladder k ℓ₀).IsHom H g_r := hg_hom.comp hmem_r
    rcases rungImage_card_and_adj_ne (by omega : 2 ≤ k) hℓ₀ hg_r with ⟨hcard, hadj⟩
    let P : Finset (Finset (Fin t)) := (univ : Finset (Fin t)).powersetCard (k - 1)
    let S : Fin ℓ₀ → Finset (Fin t) := fun a ↦ (ladderRung k ℓ₀ a).image g_r
    have hcard_lt : #P < #(univ : Finset (Fin ℓ₀)) := by
      rw [card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      simp [ℓ₀]
    have hmaps : Set.MapsTo S (univ : Finset (Fin ℓ₀)) P := fun a _ ↦
      mem_powersetCard.mpr ⟨subset_univ _, hcard a⟩
    rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps with
      ⟨a₁, -, a₂, -, hne, hSeq⟩
    have hex_pair : ∃ i' i : Fin ℓ₀, i' < i ∧ S i' = S i := by
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact ⟨a₁, a₂, hlt', hSeq⟩
      · exact ⟨a₂, a₁, hgt', hSeq.symm⟩
    rcases hex_pair with ⟨i', i, hi'i, hS⟩
    have hd2 : 2 ≤ i.1 - i'.1 := by
      by_contra hlt2
      have hi1 : i.1 = i'.1 + 1 := by omega
      have hadj_ne := hadj ⟨i'.1, by omega⟩
      have hleft : (⟨i'.1, by omega⟩ : Fin ℓ₀) = i' := Fin.ext rfl
      have hright : (⟨i'.1 + 1, by omega⟩ : Fin ℓ₀) = i := Fin.ext hi1.symm
      rw [hleft, hright] at hadj_ne
      exact hadj_ne hS
    let d := i.1 - i'.1
    have hdL₀ : d ∣ L₀ := Nat.dvd_factorial (by omega) (by omega)
    rcases zycle_isHom_of_rung_eq (by omega : 2 ≤ k) hℓ₀ hg_r hi'i hd2 hS with ⟨fZ, hfZ_hom, hfZ0⟩
    rcases zycle_isHom_of_dvd (k := k) (d := d) (L := L₀) (by omega : 2 ≤ d) hdL₀ with
      ⟨φZ, hφZ_hom, hφZ0, -⟩
    let hZ : (Fin L₀ × Fin (k - 1)) → Fin t := fZ ∘ φZ
    have hhZ_hom : (zycle k L₀).IsHom H hZ := hfZ_hom.comp hφZ_hom
    have hhZ0 : ∀ j : Fin (k - 1), hZ (⟨0, by omega⟩, j) = g_r (Sum.inl (i', j)) := fun j ↦ by
      dsimp [hZ]; rw [hφZ0 (by omega) j, hfZ0 j]
    rcases ladderZycle_isHom_of_zycle (by omega : 2 ≤ k) hℓ₀ hL₀ hg_r i' hhZ_hom hhZ0 with
      ⟨φLZ, hφLZ_hom, hφLZ0⟩
    rcases ladderZycle_isHom_of_le (k := k) (j := i'.1 + 1) (j' := ℓ₀) (m := L₀)
        (Nat.succ_pos _) (by omega) hL₀ with ⟨ψLZ, hψLZ_hom, hψLZ0, -⟩
    refine ⟨φLZ ∘ ψLZ, hφLZ_hom.comp hψLZ_hom, ?_, ?_⟩
    · dsimp only [Function.comp_apply]
      rw [hψLZ0 ⟨k - 3, by omega⟩, hφLZ0 ⟨k - 3, by omega⟩]
      dsimp only [g_r, Function.comp_apply]
      rw [ladderEmbed_inl_zero_fst rfl rfl]
    · dsimp only [Function.comp_apply]
      rw [hψLZ0 ⟨k - 2, by omega⟩, hφLZ0 ⟨k - 2, by omega⟩]
      dsimp only [g_r, Function.comp_apply]
      rw [ladderEmbed_inl_zero_snd hk rfl rfl]
  choose h hh_hom hh1 hh2 using hex_r
  exact ⟨glueZycleMap hk hℓ₀ b h, glueZycleMap_isHom hk hℓ₀ hL₀ hh1 hh2 hh_hom⟩

end HomomorphismLemma

/-! ### 3. Upper and lower bounds and Turán density limit -/

section LimitTheorem

private lemma exists_t_ratio {k : ℕ} {α ε : ℝ} (hk : 3 ≤ k) (hα0 : 0 ≤ α) (hε : 0 < ε) :
    ∃ t : ℕ, k < t ∧ 2 ≤ (t.choose (k - 1)).factorial ∧
      α + ε / 2 ≤ (α + ε) * (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k := by
  let M : ℕ := Nat.ceil (2 * (α + ε) * (k : ℝ) ^ 2 / ε)
  let t : ℕ := max (k + 1) M
  have hkt : k < t := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
  have hfac : 2 ≤ (t.choose (k - 1)).factorial :=
    two_le_factorial_of_two_le (two_le_choose_pred_of_lt hk hkt)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hαε_pos : 0 < α + ε := by linarith
  have hM_le : (2 * (α + ε) * (k : ℝ) ^ 2 / ε) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hk2_le : (k : ℝ) ^ 2 / (t : ℝ) ≤ ε / (2 * (α + ε)) := by
    rw [div_le_div_iff₀ ht_pos (by positivity)]
    have hmul := (div_le_iff₀ hε).mp hM_le
    linarith
  have hbern : 1 - (k : ℝ) ^ 2 / (t : ℝ) ≤ (((t : ℝ) - (k : ℝ)) / (t : ℝ)) ^ k := by
    have hge : (-2 : ℝ) ≤ -((k : ℝ) / (t : ℝ)) := by
      have hktR : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hkt.le
      have hdiv_le : (k : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_pos).mpr hktR
      linarith
    have hpow := one_add_mul_le_pow hge k
    have hlhs : 1 + (k : ℝ) * (-((k : ℝ) / (t : ℝ))) = 1 - (k : ℝ) ^ 2 / (t : ℝ) := by ring
    have hrhs : 1 + (-((k : ℝ) / (t : ℝ))) = ((t : ℝ) - (k : ℝ)) / (t : ℝ) := by
      field_simp [ht_pos.ne']; ring
    rwa [hlhs, hrhs] at hpow
  have hmul_le : α + ε / 2 ≤ (α + ε) * (1 - (k : ℝ) ^ 2 / (t : ℝ)) := by
    have h1 : α + ε / 2 = (α + ε) * (1 - ε / (2 * (α + ε))) := by
      field_simp [hαε_pos.ne']; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) hαε_pos.le
  exact ⟨t, hkt, hfac, hmul_le.trans (mul_le_mul_of_nonneg_left hbern hαε_pos.le)⟩

private lemma gluedLadderZycle_edges_nonempty {k s i m : ℕ}
    (hk : 3 ≤ k) (hs : 2 ≤ s) (hi : 1 ≤ i) (hm : 2 ≤ m) :
    (gluedLadderZycle k s i m).edges.Nonempty := by
  have hs2 : 0 < s.choose 2 := by
    have h := Nat.choose_le_choose 2 hs
    have h2 : (2 : ℕ).choose 2 = 1 := by decide
    omega
  let r₀ : Fin (s.choose 2) := ⟨0, hs2⟩
  let e₀ := insert (rungNext hi hm (Sum.inl ⟨0, hi⟩), ⟨0, by omega⟩)
    (ladderZycleRung k i m (Sum.inl ⟨0, hi⟩))
  have he₀ : e₀ ∈ (ladderZycle k i m).edges :=
    (mem_edges_ladderZycle_iff (by omega) hi hm).mpr ⟨Sum.inl ⟨0, hi⟩, ⟨0, by omega⟩, rfl⟩
  exact ⟨e₀.image (ladderZycleEmbed k s i m r₀),
    (mem_edges_gluedLadderZycle_iff hk hi hm).mpr ⟨r₀, e₀, he₀, rfl⟩⟩

private lemma homTuranDensity_mono_of_isHom {r : ℕ} {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    [DecidableEq U₂] {F₁ : UniformHypergraph r U₁} {F₂ : UniformHypergraph r U₂} {φ : U₁ → U₂}
    (hφ : F₁.IsHom F₂ φ) : homTuranDensity F₁ ≤ homTuranDensity F₂ := by
  have hnum : ∀ n : ℕ, homTuranNumber F₁ n ≤ homTuranNumber F₂ n := fun n ↦ by
    rw [homTuranNumber_def, homTuranNumber_def, turanNumber_def, turanNumber_def]
    refine Finset.sup_mono fun H hH ↦ ?_
    rw [mem_freeHypergraphs_iff, isFree_homQuotientFamily_iff_isHomFree, isHomFree_iff] at hH ⊢
    intro ψ hψ
    exact hH (ψ ∘ φ) (hψ.comp hφ)
  refine le_of_tendsto_of_tendsto (tendsto_homTuranNumber_div_choose_homTuranDensity F₁)
    (tendsto_homTuranNumber_div_choose_homTuranDensity F₂) ?_
  filter_upwards [eventually_ge_atTop r] with n _
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hnum n)) (Nat.cast_nonneg _)

/-- **Upper bound** (`main.tex` Part II): for every `ε > 0`, there is `t > k` such that
`singleTuranDensity (gluedLadderZycle k s (t.choose (k - 1) + 1) (t.choose (k - 1)).factorial) ≤
α + ε`. -/
theorem exists_singleTuranDensity_gluedLadderZycle_le {k s : ℕ} {α ε : ℝ}
    (hk : 3 ≤ k) (hks : k < s) (hα0 : 0 ≤ α) (hε : 0 < ε)
    (hlt : ∀ ℓ : ℕ, 1 ≤ ℓ → singleTuranDensity (uniformGluedLadder k s ℓ) < α) :
    ∃ t : ℕ, k < t ∧ 2 ≤ (t.choose (k - 1)).factorial ∧
      singleTuranDensity
        (gluedLadderZycle k s (t.choose (k - 1) + 1) (t.choose (k - 1)).factorial) ≤ α + ε := by
  rcases exists_t_ratio hk hα0 hε with ⟨t, hkt, hfac, ht_ratio⟩
  let ℓ₀ := t.choose (k - 1) + 1
  let L₀ := (t.choose (k - 1)).factorial
  let F := gluedLadderZycle k s ℓ₀ L₀
  have hF_ne : F.edges.Nonempty :=
    gluedLadderZycle_edges_nonempty hk (by omega) (Nat.succ_pos _) hfac
  have hempty : F.IsHomFree (empty k (Fin t)) := isHomFree_iff.mpr fun φ hφ ↦
    hF_ne.ne_empty (isHom_empty_right_iff.mp hφ)
  rcases exists_isHomFree_card_edges_eq_homTuranNumber hempty with ⟨H, hHfree, hHcard⟩
  have hH_lt : (#H.edges : ℝ) < (α + ε) * (t.choose k : ℝ) := by
    by_contra hge
    push Not at hge
    obtain ⟨φ, hφ⟩ := exists_gluedLadderZycle_isHom_of_dense hk hα0 hε hlt hkt.le
      ht_ratio H hge
    exact (isHomFree_iff.mp hHfree) φ hφ
  have hchoose_pos : (0 : ℝ) < (t.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkt.le)
  have hdens : singleTuranDensity F ≤ α + ε := by
    rw [← homTuranDensity_eq_singleTuranDensity F]
    calc homTuranDensity F
        ≤ (homTuranNumber F t : ℝ) / (t.choose k : ℝ) :=
          homTuranDensity_le_homTuranNumber_div_choose F hkt.le
      _ = (#H.edges : ℝ) / (t.choose k : ℝ) := by rw [hHcard]
      _ ≤ α + ε := (div_le_iff₀ hchoose_pos).mpr hH_lt.le
  exact ⟨t, hkt, hfac, hdens⟩

/-- **Lower bound per member** (`main.tex` Part II): for `3 ≤ k`, `1 ≤ ℓ`, `1 ≤ i`, `2 ≤ m`,
`singleTuranDensity (uniformGluedLadder k s ℓ) ≤ singleTuranDensity (gluedLadderZycle k s i m)`.
-/
theorem singleTuranDensity_uniformGluedLadder_le_gluedLadderZycle {k s ℓ i m : ℕ}
    (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) (hi : 1 ≤ i) (hm : 2 ≤ m) :
    singleTuranDensity (uniformGluedLadder k s ℓ) ≤
      singleTuranDensity (gluedLadderZycle k s i m) := by
  obtain ⟨φ, hφ⟩ := gluedLadder_isHom_gluedLadderZycle (s := s) hk hℓ hi hm
  rw [← homTuranDensity_eq_singleTuranDensity, ← homTuranDensity_eq_singleTuranDensity]
  exact homTuranDensity_mono_of_isHom hφ

/-- **Main Part II limit identity**: if `singleTuranDensity (uniformGluedLadder k s ℓ) < α` for
all `ℓ ≥ 1` and converges to `α` along `ℓ + 1`, then `turanDensity k (glzFamily k s) = α`. -/
theorem turanDensity_glzFamily_eq {k s : ℕ} {α : ℝ}
    (hk : 3 ≤ k) (hks : k < s) (hα0 : 0 ≤ α)
    (hlt : ∀ ℓ : ℕ, 1 ≤ ℓ → singleTuranDensity (uniformGluedLadder k s ℓ) < α)
    (htend : Filter.Tendsto
      (fun ℓ : ℕ ↦ singleTuranDensity (uniformGluedLadder k s (ℓ + 1)))
      Filter.atTop (nhds α)) :
    turanDensity k (glzFamily k s) = α := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · rcases exists_singleTuranDensity_gluedLadderZycle_le hk hks hα0 hε hlt with
      ⟨t, -, hfac, hdens⟩
    let F := gluedLadderZycle k s (t.choose (k - 1) + 1) (t.choose (k - 1)).factorial
    have hnum_le : ∀ n : ℕ, turanNumber k (glzFamily k s) n ≤ singleTuranNumber F n := fun n ↦ by
      rw [singleTuranNumber_def, turanNumber_def, turanNumber_def]
      refine Finset.sup_mono fun H hH ↦ ?_
      rw [mem_freeHypergraphs_iff] at hH ⊢
      rw [isFree_singletonFamily_iff]
      exact (isFree_glzFamily_iff.mp hH) (t.choose (k - 1) + 1) (t.choose (k - 1)).factorial
        (Nat.succ_pos _) hfac
    have hfam_le : turanDensity k (glzFamily k s) ≤ singleTuranDensity F := by
      refine le_of_tendsto_of_tendsto
        (tendsto_turanNumber_div_choose_turanDensity k (glzFamily k s))
        (tendsto_singleTuranNumber_div_choose F) ?_
      filter_upwards [eventually_ge_atTop k] with n _
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hnum_le n)) (Nat.cast_nonneg _)
    exact hfam_le.trans hdens
  · have hmem_le : ∀ ℓ : ℕ, 1 ≤ ℓ →
        singleTuranDensity (uniformGluedLadder k s ℓ) ≤ turanDensity k (glzFamily k s) := by
      intro ℓ hℓ
      rw [← homTuranDensity_eq_singleTuranDensity]
      have hnum_le : ∀ n : ℕ, homTuranNumber (uniformGluedLadder k s ℓ) n ≤
          turanNumber k (glzFamily k s) n := fun n ↦ by
        rw [homTuranNumber_def, turanNumber_def, turanNumber_def]
        refine Finset.sup_mono fun H hH ↦ ?_
        rw [mem_freeHypergraphs_iff, isFree_homQuotientFamily_iff_isHomFree] at hH
        rw [mem_freeHypergraphs_iff, isFree_glzFamily_iff]
        intro i m hi hm hemb
        rcases embeds_iff.mp hemb with ⟨ψ, hψ⟩
        obtain ⟨φ, hφ⟩ := gluedLadder_isHom_gluedLadderZycle (s := s) hk hℓ hi hm
        exact (isHomFree_iff.mp hH) (ψ ∘ φ) ((isEmbed_iff.mp hψ).2.comp hφ)
      refine le_of_tendsto_of_tendsto
        (tendsto_homTuranNumber_div_choose_homTuranDensity (uniformGluedLadder k s ℓ))
        (tendsto_turanNumber_div_choose_turanDensity k (glzFamily k s)) ?_
      filter_upwards [eventually_ge_atTop k] with n _
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hnum_le n)) (Nat.cast_nonneg _)
    exact le_of_tendsto htend
      (Filter.Eventually.of_forall fun ℓ ↦ hmem_le (ℓ + 1) (Nat.succ_pos _))

end LimitTheorem

end Papers.arxiv_2506_03080
