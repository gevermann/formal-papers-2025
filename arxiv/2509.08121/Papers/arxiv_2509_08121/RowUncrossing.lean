module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Laddha, Madhusudhan Reddy Pittu, "An
   Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality", arXiv:2509.08121
   (v1), https://arxiv.org/abs/2509.08121. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08121.PermanentalInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Row-Uncrossing Inequality for Permanents

This module formalizes the row-uncrossing lemma for non-negative block matrices
(`lem:row-uncrossing-perm` / `eqn:row-uncrossing-perm`) and its $k = 2$ specialization
(`lem:permanent-uncrossing` / `eqn:ineq-1`) from Aditi Laddha and Madhusudhan Reddy Pittu,
*"An Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality"*
(`arXiv:2509.08121v1`).

## Main declarations

* `Papers.«arxiv-2509.08121».rowUncrossing_permanent_le`: row-uncrossing inequality for
  non-negative matrices `B : Matrix (Fin d) (Fin d) ℝ`, `X Y : Matrix (Fin d) (Fin (m + 1)) ℝ`,
  and `W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` at any fixed row `i₀ : Fin (m + 1)`.
* `Papers.«arxiv-2509.08121».rowUncrossing_permanent_le_pos`: equivalent `Fin k` formulation under
  `hk : 1 ≤ k`.
* `Papers.«arxiv-2509.08121».permanent_two_border_mul_le`: the $k = 2$ two-border permanent
  inequality (`lem:permanent-uncrossing`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.08121v1`):

* `\label{lem:row-uncrossing-perm}` / `\label{eqn:row-uncrossing-perm}` (`main.tex:332–464`):
  `rowUncrossing_permanent_le`, `rowUncrossing_permanent_le_pos`.
* `\label{lem:permanent-uncrossing}` / `\label{eqn:ineq-1}` (`main.tex:513–537`):
  `permanent_two_border_mul_le`.
-/

public section

namespace Papers.arxiv_2509_08121

open scoped Matrix

/-! ### 1. Submatrix Equivalences and Entry-Update Expansion -/

section Helpers
private lemma permanent_submatrix_equiv {α β R : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommSemiring R]
    (M : Matrix β β R) (e₁ e₂ : α ≃ β) : (M.submatrix e₁ e₂).permanent = M.permanent := by
  simp only [Matrix.permanent, Matrix.submatrix_apply]
  refine Finset.sum_bij' (fun σ _ ↦ (e₂.symm.trans σ).trans e₁)
    (fun τ _ ↦ (e₂.trans τ).trans e₁.symm) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ by ext i; simp) (fun τ _ ↦ by ext j; simp)
    fun σ _ ↦ Fintype.prod_equiv e₂ (fun i ↦ M (e₁ (σ i)) (e₂ i))
      (fun j ↦ M (e₁ (σ (e₂.symm j))) j) fun i ↦ by simp

private lemma permanent_fromBlocks_finZero_right {d : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) (Y : Matrix (Fin d) (Fin 0) R)
    (X : Matrix (Fin 0) (Fin d) R) (W : Matrix (Fin 0) (Fin 0) R) :
    (Matrix.fromBlocks B Y X W).permanent = B.permanent := by
  let e : Fin d ≃ Fin d ⊕ Fin 0 := ⟨Sum.inl, Sum.elim id Fin.elim0, fun _ ↦ rfl,
    fun x ↦ match x with | Sum.inl _ => rfl | Sum.inr a => a.elim0⟩
  rw [← permanent_submatrix_equiv (Matrix.fromBlocks B Y X W) e e]; congr 1

private def updateEntry {α β R : Type*} [DecidableEq α] [DecidableEq β]
    (W : Matrix α β R) (i₀ : α) (j₀ : β) (v : R) : Matrix α β R :=
  Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then v else W i j
@[simp] private lemma updateEntry_apply {α β R : Type*} [DecidableEq α] [DecidableEq β]
    (W : Matrix α β R) (i₀ : α) (j₀ : β) (v : R) (i : α) (j : β) :
    updateEntry W i₀ j₀ v i j = if i = i₀ ∧ j = j₀ then v else W i j := rfl

private lemma permanent_updateEntry_fin {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p q : Fin (n + 1)) (v : R) :
    (updateEntry M p q v).permanent =
      (updateEntry M p q 0).permanent + v * (M.submatrix p.succAbove q.succAbove).permanent := by
  let Mv := updateEntry M p q v; let M0 := updateEntry M p q 0
  rw [Matrix.permanent, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ q = p)]
  have h0 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ q ≠ p),
      ∏ k, Mv (σ k) k = M0.permanent := by
    rw [Matrix.permanent, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ q = p)]
    have hvan : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ q = p),
        ∏ k, M0 (σ k) k = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ Finset.prod_eq_zero (Finset.mem_univ q) <| by
        rw [(Finset.mem_filter.mp hσ).2]; simp [M0]
    rw [hvan, zero_add]
    exact Finset.sum_congr rfl fun σ hσ ↦ Finset.prod_congr rfl fun k _ ↦ by
      simp only [Mv, M0, updateEntry_apply]
      by_cases h : σ k = p ∧ k = q
      · exact absurd (h.2 ▸ h.1) (Finset.mem_filter.mp hσ).2
      · simp [h]
  have h1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ q = p),
      ∏ k, Mv (σ k) k = v * (M.submatrix p.succAbove q.succAbove).permanent := by
    have hsub : (M.submatrix p.succAbove q.succAbove).permanent = (Mᵀ).permAdj p q :=
      (Matrix.permanent_transpose _).symm.trans (Matrix.permAdj_fin_succ_apply Mᵀ p q).symm
    rw [hsub, Matrix.permAdj_apply_eq_sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q), (Finset.mem_filter.mp hσ).2]
    simp only [Mv, updateEntry_apply, and_self, ↓reduceIte, Matrix.transpose_apply]
    exact congrArg (v * ·) (Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk])
  rw [h0, h1, add_comm]

private lemma natAdd_succAbove {d m : ℕ} (p : Fin (m + 1)) (a : Fin m) :
    (Fin.natAdd d p).succAbove (Fin.natAdd d a) = Fin.natAdd d (p.succAbove a) := by
  ext; simp only [Fin.succAbove]
  split_ifs with h1 h2 h2 <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd] at h1 h2 ⊢ <;> omega
private lemma castAdd_succAbove_natAdd {d m : ℕ} (p : Fin (m + 1)) (r : Fin d) :
    (Fin.natAdd d p).succAbove (Fin.castAdd m r) = Fin.castAdd (m + 1) r := by
  have hlt : (Fin.castAdd m r).castSucc < Fin.natAdd d p := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd]; omega
  ext; simp [Fin.succAbove_of_castSucc_lt _ _ hlt]

private lemma permanent_fromBlocks_updateEntry {d m : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) (Y X : Matrix (Fin d) (Fin (m + 1)) R)
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (α β : Fin (m + 1)) (v : R) :
    (Matrix.fromBlocks B Y Xᵀ (updateEntry W α β v)).permanent =
      (Matrix.fromBlocks B Y Xᵀ (updateEntry W α β 0)).permanent +
        v * (Matrix.fromBlocks B (Y.submatrix id β.succAbove)
          (X.submatrix id α.succAbove)ᵀ (W.submatrix α.succAbove β.succAbove)).permanent := by
  let e1 : Fin d ⊕ Fin (m + 1) ≃ Fin (d + (m + 1)) := finSumFinEquiv
  let e0 : Fin d ⊕ Fin m ≃ Fin (d + m) := finSumFinEquiv
  let M := (Matrix.fromBlocks B Y Xᵀ W).submatrix e1.symm e1.symm
  have hne : ∀ (r : Fin d) (i : Fin (m + 1)), Fin.castAdd (m + 1) r ≠ Fin.natAdd d i :=
    fun r i h ↦ by have := congrArg Fin.val h; simp at this; omega
  have hup (u : R) : Matrix.fromBlocks B Y Xᵀ (updateEntry W α β u) =
      (updateEntry M (Fin.natAdd d α) (Fin.natAdd d β) u).submatrix e1 e1 := by
    ext (r | i) (s | j) <;> simp [M, e1, updateEntry, hne]
  have hsub : Matrix.fromBlocks B (Y.submatrix id β.succAbove)
      (X.submatrix id α.succAbove)ᵀ (W.submatrix α.succAbove β.succAbove) =
      (M.submatrix (Fin.natAdd d α).succAbove (Fin.natAdd d β).succAbove).submatrix e0 e0 := by
    ext (r | a) (s | b) <;> simp [M, e0, e1, castAdd_succAbove_natAdd, natAdd_succAbove]
  rw [hup v, hup 0, hsub, permanent_submatrix_equiv, permanent_submatrix_equiv,
    permanent_submatrix_equiv]
  exact permanent_updateEntry_fin M (Fin.natAdd d α) (Fin.natAdd d β) v
end Helpers

/-! ### 2. The `W = 0` Expansion and Disjoint-Embedding Reduction -/
section ZeroCorner
private abbrev InjFun (d k : ℕ) := { f : Fin k → Fin d // Function.Injective f }
private noncomputable def complFinEquiv {d k : ℕ} {f : Fin k → Fin d} (hf : Function.Injective f) :
    Fin (d - k) ≃ { x : Fin d // x ∉ Set.range f } := by
  classical refine (Fintype.equivFinOfCardEq ?_).symm
  rw [Fintype.card_subtype_compl, Fintype.card_fin,
    ← Fintype.card_congr (Equiv.ofInjective f hf), Fintype.card_fin]
private noncomputable def splitFinEquiv {d k : ℕ} {f : Fin k → Fin d} (hf : Function.Injective f) :
    Fin (d - k) ⊕ Fin k ≃ Fin d :=
  ((Equiv.sumCongr (complFinEquiv hf) (Equiv.ofInjective f hf)).trans
    (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl (Set.range f))
@[simp] private lemma splitFinEquiv_inl {d k : ℕ} {f : Fin k → Fin d} (hf : Function.Injective f)
    (a : Fin (d - k)) : splitFinEquiv hf (Sum.inl a) = (complFinEquiv hf a).1 := rfl
@[simp] private lemma splitFinEquiv_inr {d k : ℕ} {f : Fin k → Fin d} (hf : Function.Injective f)
    (i : Fin k) : splitFinEquiv hf (Sum.inr i) = f i := rfl

private lemma permanent_submatrix_compl_congr {d k : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) {α : Type} [Fintype α] [DecidableEq α]
    {g f : Fin k → Fin d} (hg : Function.Injective g) (hf : Function.Injective f)
    (eG : α ≃ { x : Fin d // x ∉ Set.range g }) (eF : α ≃ { x : Fin d // x ∉ Set.range f }) :
    (B.submatrix (fun a ↦ (eG a).1) (fun a ↦ (eF a).1)).permanent =
      (B.submatrix (fun a ↦ (complFinEquiv hg a).1)
        (fun a ↦ (complFinEquiv hf a).1)).permanent := by
  rw [← permanent_submatrix_equiv (B.submatrix (fun a ↦ (eG a).1) (fun a ↦ (eF a).1))
    ((complFinEquiv hg).trans eG.symm) ((complFinEquiv hf).trans eF.symm)]
  congr 1; ext a b; simp

private noncomputable def glueL {d k : ℕ} (h : InjFun d k) :
    Fin (d - k) ⊕ (Fin k ⊕ Fin k) ≃ Fin d ⊕ Fin k :=
  (Equiv.sumAssoc (Fin (d - k)) (Fin k) (Fin k)).symm.trans
    (Equiv.sumCongr (splitFinEquiv h.2) (Equiv.refl (Fin k)))
@[simp] private lemma glueL_inl {d k : ℕ} (h : InjFun d k) (a : Fin (d - k)) :
    glueL h (Sum.inl a) = Sum.inl (complFinEquiv h.2 a).1 := rfl
@[simp] private lemma glueL_inr_inl {d k : ℕ} (h : InjFun d k) (i : Fin k) :
    glueL h (Sum.inr (Sum.inl i)) = Sum.inl (h.1 i) := rfl
@[simp] private lemma glueL_inr_inr {d k : ℕ} (h : InjFun d k) (j : Fin k) :
    glueL h (Sum.inr (Sum.inr j)) = Sum.inr j := rfl
@[simp] private lemma glueL_symm_inl_compl {d k : ℕ} (h : InjFun d k) (a : Fin (d - k)) :
    (glueL h).symm (Sum.inl (complFinEquiv h.2 a).1) = Sum.inl a := (glueL h).symm_apply_eq.mpr rfl
@[simp] private lemma glueL_symm_inl_img {d k : ℕ} (h : InjFun d k) (i : Fin k) :
    (glueL h).symm (Sum.inl (h.1 i)) = Sum.inr (Sum.inl i) := (glueL h).symm_apply_eq.mpr rfl
@[simp] private lemma glueL_symm_inr {d k : ℕ} (h : InjFun d k) (j : Fin k) :
    (glueL h).symm (Sum.inr j) = Sum.inr (Sum.inr j) := (glueL h).symm_apply_eq.mpr rfl

private noncomputable def gluePerm {d k : ℕ} (f g : InjFun d k)
    (τ : Equiv.Perm (Fin (d - k))) : Equiv.Perm (Fin d ⊕ Fin k) :=
  (glueL f).symm.trans ((Equiv.sumCongr τ (Equiv.sumComm (Fin k) (Fin k))).trans (glueL g))
private lemma gluePerm_inr {d k : ℕ} (f g : InjFun d k) (τ : Equiv.Perm (Fin (d - k)))
    (j : Fin k) : gluePerm f g τ (Sum.inr j) = Sum.inl (g.1 j) := by simp [gluePerm]
private lemma gluePerm_inl_image {d k : ℕ} (f g : InjFun d k) (τ : Equiv.Perm (Fin (d - k)))
    (i : Fin k) : gluePerm f g τ (Sum.inl (f.1 i)) = Sum.inr i := by simp [gluePerm]

private lemma isLeft_exists {α β : Type*} {x : α ⊕ β} (hx : x.isLeft) : ∃ a, x = Sum.inl a := by
  rcases x with a | _; · exact ⟨a, rfl⟩
  · simp at hx
private noncomputable def unGlueMap {d k : ℕ} (e : Fin d ⊕ Fin k ≃ Fin d ⊕ Fin k)
    (he : ∀ j : Fin k, (e (Sum.inr j)).isLeft) : InjFun d k :=
  ⟨fun j ↦ Classical.choose (isLeft_exists (he j)), fun j₁ j₂ h ↦ Sum.inr.inj <| e.injective <| by
    dsimp only at h; rw [Classical.choose_spec (isLeft_exists (he j₁)),
      Classical.choose_spec (isLeft_exists (he j₂)), h]⟩
private lemma unGlueMap_spec {d k : ℕ} (e : Fin d ⊕ Fin k ≃ Fin d ⊕ Fin k)
    (he : ∀ j : Fin k, (e (Sum.inr j)).isLeft) (j : Fin k) :
    e (Sum.inr j) = Sum.inl ((unGlueMap e he).1 j) := Classical.choose_spec (isLeft_exists (he j))
private lemma symm_inr_isLeft {d k : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin k))
    (hσ : ∀ j : Fin k, (σ (Sum.inr j)).isLeft) (i : Fin k) : (σ.symm (Sum.inr i)).isLeft := by
  rcases h : σ.symm (Sum.inr i) with c | j; · rfl
  · have hj : σ (Sum.inr j) = Sum.inr i := by rw [← h, σ.apply_symm_apply]
    have := hσ j; rw [hj] at this; simp at this

private noncomputable def unGlueG {d k : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin k))
    (hσ : ∀ j : Fin k, (σ (Sum.inr j)).isLeft) : InjFun d k := unGlueMap σ hσ
private noncomputable def unGlueF {d k : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin k))
    (hσ : ∀ j : Fin k, (σ (Sum.inr j)).isLeft) : InjFun d k :=
  unGlueMap σ.symm (symm_inr_isLeft σ hσ)
private lemma unGlueG_spec {d k : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin k))
    (hσ : ∀ j : Fin k, (σ (Sum.inr j)).isLeft) (j : Fin k) :
    σ (Sum.inr j) = Sum.inl ((unGlueG σ hσ).1 j) := unGlueMap_spec σ hσ j
private lemma unGlueF_spec {d k : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin k))
    (hσ : ∀ j : Fin k, (σ (Sum.inr j)).isLeft) (i : Fin k) :
    σ (Sum.inl ((unGlueF σ hσ).1 i)) = Sum.inr i := by
  have hs := unGlueMap_spec σ.symm (symm_inr_isLeft σ hσ) i
  change σ.symm (Sum.inr i) = Sum.inl ((unGlueF σ hσ).1 i) at hs; rw [← hs, σ.apply_symm_apply]

private lemma exists_unGluePerm {d k : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin k))
    (hσ : ∀ j : Fin k, (σ (Sum.inr j)).isLeft) (a : Fin (d - k)) :
    ∃ b : Fin (d - k),
      ((glueL (unGlueF σ hσ)).trans (σ.trans (glueL (unGlueG σ hσ)).symm)) (Sum.inl a) =
        Sum.inl b := by
  let f := unGlueF σ hσ; let g := unGlueG σ hσ; let σ' := (glueL f).trans (σ.trans (glueL g).symm)
  rcases h : σ' (Sum.inl a) with b | (i | j)
  · exact ⟨b, rfl⟩
  · have hs : σ (glueL f (Sum.inl a)) = Sum.inl (g.1 i) := by simpa [σ'] using congrArg (glueL g) h
    exact absurd (σ.injective (hs.trans (unGlueG_spec σ hσ i).symm)) (by simp)
  · have hs : σ (glueL f (Sum.inl a)) = Sum.inr j := by simpa [σ'] using congrArg (glueL g) h
    exact absurd ⟨j, (Sum.inl.inj (σ.injective (hs.trans (unGlueF_spec σ hσ j).symm))).symm⟩
      (complFinEquiv f.2 a).2

private noncomputable def unGluePerm {d k : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin k))
    (hσ : ∀ j : Fin k, (σ (Sum.inr j)).isLeft) : Equiv.Perm (Fin (d - k)) :=
  let f := unGlueF σ hσ; let g := unGlueG σ hσ
  let toFun (a : Fin (d - k)) : Fin (d - k) := Classical.choose (exists_unGluePerm σ hσ a)
  Equiv.ofBijective toFun <| (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨fun a₁ a₂ h ↦
    Sum.inl.inj <| (glueL f).injective <| σ.injective <| (glueL g).symm.injective <| by
      have h1 := Classical.choose_spec (exists_unGluePerm σ hσ a₁)
      have h2 := Classical.choose_spec (exists_unGluePerm σ hσ a₂)
      change ((glueL f).trans (σ.trans (glueL g).symm)) (Sum.inl a₁) = Sum.inl (toFun a₁) at h1
      change ((glueL f).trans (σ.trans (glueL g).symm)) (Sum.inl a₂) = Sum.inl (toFun a₂) at h2
      rw [h] at h1; exact h1.trans h2.symm, rfl⟩

private lemma gluePerm_unGlue {d k : ℕ} (σ : Equiv.Perm (Fin d ⊕ Fin k))
    (hσ : ∀ j : Fin k, (σ (Sum.inr j)).isLeft) :
    gluePerm (unGlueF σ hσ) (unGlueG σ hσ) (unGluePerm σ hσ) = σ := by
  let σ' := (glueL (unGlueF σ hσ)).trans (σ.trans (glueL (unGlueG σ hσ)).symm)
  have hmid : Equiv.sumCongr (unGluePerm σ hσ) (Equiv.sumComm (Fin k) (Fin k)) = σ' := by
    ext (a | i | j)
    · exact (Classical.choose_spec (exists_unGluePerm σ hσ a)).symm
    · simp [σ', unGlueF_spec σ hσ i]
    · simp [σ', unGlueG_spec σ hσ j]
  change (glueL (unGlueF σ hσ)).symm.trans
    ((Equiv.sumCongr (unGluePerm σ hσ) (Equiv.sumComm (Fin k) (Fin k))).trans
      (glueL (unGlueG σ hσ))) = σ
  rw [hmid]; ext z; simp [σ']

private lemma unGlue_gluePerm {d k : ℕ} (t : InjFun d k × InjFun d k × Equiv.Perm (Fin (d - k)))
    (h : ∀ j : Fin k, (gluePerm t.1 t.2.1 t.2.2 (Sum.inr j)).isLeft) :
    (unGlueF (gluePerm t.1 t.2.1 t.2.2) h, unGlueG (gluePerm t.1 t.2.1 t.2.2) h,
      unGluePerm (gluePerm t.1 t.2.1 t.2.2) h) = t := by
  rcases t with ⟨f, g, τ⟩
  have hf_eq : unGlueF (gluePerm f g τ) h = f := Subtype.ext <| funext fun i ↦ Sum.inl.inj <|
    (gluePerm f g τ).injective ((unGlueF_spec _ h i).trans (gluePerm_inl_image f g τ i).symm)
  have hg_eq : unGlueG (gluePerm f g τ) h = g := Subtype.ext <| funext fun j ↦ Sum.inl.inj <| by
    rw [← unGlueG_spec (gluePerm f g τ) h j, gluePerm_inr]
  have hfull := gluePerm_unGlue (gluePerm f g τ) h; rw [hf_eq, hg_eq] at hfull
  refine Prod.ext hf_eq (Prod.ext hg_eq <| Equiv.Perm.ext fun a ↦
    Sum.inl.inj (β := Fin k ⊕ Fin k) ?_)
  simpa [gluePerm] using
    congrArg (fun p : Equiv.Perm _ ↦ (glueL g).symm (p (glueL f (Sum.inl a)))) hfull

private lemma permanent_fromBlocks_zero_eq {d k : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) (Y X : Matrix (Fin d) (Fin k) R) :
    (Matrix.fromBlocks B Y Xᵀ (0 : Matrix (Fin k) (Fin k) R)).permanent =
      ∑ f : InjFun d k, ∑ g : InjFun d k,
        (∏ i : Fin k, X (f.1 i) i) * (∏ j : Fin k, Y (g.1 j) j) *
          (B.submatrix (fun a ↦ (complFinEquiv g.2 a).1)
            (fun a ↦ (complFinEquiv f.2 a).1)).permanent := by
  classical
  let M := Matrix.fromBlocks B Y Xᵀ (0 : Matrix (Fin k) (Fin k) R)
  rw [Matrix.permanent, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin d ⊕ Fin k) ↦ ∀ j : Fin k, (σ (Sum.inr j)).isLeft)]
  have hvan : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d ⊕ Fin k) ↦
      ¬ ∀ j : Fin k, (σ (Sum.inr j)).isLeft), ∏ z, M (σ z) z = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      obtain ⟨j, hj⟩ := not_forall.mp (Finset.mem_filter.mp hσ).2
      rcases hσj : σ (Sum.inr j) with r | i
      · rw [hσj] at hj; simp at hj
      · exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) (by rw [hσj]; simp [M])
  rw [hvan, add_zero]
  have hbij : ∑ t : InjFun d k × InjFun d k × Equiv.Perm (Fin (d - k)),
        ∏ z, M (gluePerm t.1 t.2.1 t.2.2 z) z =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d ⊕ Fin k) ↦
        ∀ j : Fin k, (σ (Sum.inr j)).isLeft), ∏ z, M (σ z) z :=
    Finset.sum_bij' (fun t _ ↦ gluePerm t.1 t.2.1 t.2.2)
      (fun σ hσ ↦ (unGlueF σ (Finset.mem_filter.mp hσ).2,
        unGlueG σ (Finset.mem_filter.mp hσ).2, unGluePerm σ (Finset.mem_filter.mp hσ).2))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by rw [gluePerm_inr]; rfl⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun t _ ↦ unGlue_gluePerm t _)
      (fun σ hσ ↦ gluePerm_unGlue σ (Finset.mem_filter.mp hσ).2) (fun _ _ ↦ rfl)
  rw [← hbij, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hterm (τ : Equiv.Perm (Fin (d - k))) : ∏ z : Fin d ⊕ Fin k, M (gluePerm f g τ z) z =
      (∏ i : Fin k, X (f.1 i) i) * (∏ j : Fin k, Y (g.1 j) j) *
        ∏ a : Fin (d - k), B (complFinEquiv g.2 (τ a)).1 (complFinEquiv f.2 a).1 := by
    rw [← Fintype.prod_equiv (glueL f) (fun w ↦ M (gluePerm f g τ (glueL f w)) (glueL f w))
      (fun z ↦ M (gluePerm f g τ z) z) fun _ ↦ rfl, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp_rw [show ∀ a, M (gluePerm f g τ (glueL f (Sum.inl a))) (glueL f (Sum.inl a)) =
        B (complFinEquiv g.2 (τ a)).1 (complFinEquiv f.2 a).1 from fun a ↦ by simp [gluePerm, M],
      show ∀ i, M (gluePerm f g τ (glueL f (Sum.inr (Sum.inl i))))
        (glueL f (Sum.inr (Sum.inl i))) = X (f.1 i) i from fun i ↦ by simp [gluePerm, M],
      show ∀ j, M (gluePerm f g τ (glueL f (Sum.inr (Sum.inr j))))
        (glueL f (Sum.inr (Sum.inr j))) = Y (g.1 j) j from fun j ↦ by simp [gluePerm, M]]
    ring
  simp_rw [hterm, ← Finset.mul_sum]; rfl

private lemma injective_insertNth_iff {m d : ℕ} (p : Fin (m + 1)) (r : Fin d)
    (f₁ : Fin m → Fin d) :
    Function.Injective (p.insertNth r f₁) ↔ Function.Injective f₁ ∧ r ∉ Set.range f₁ := by
  refine ⟨fun h ↦ ⟨by have hc := h.comp p.succAbove_right_injective
                      rwa [Fin.insertNth_comp_succAbove] at hc,
    fun ⟨i, hi⟩ ↦ (p.ne_succAbove i) (h (by simp [hi]))⟩, fun ⟨hf₁, hr⟩ a b hab ↦ ?_⟩
  rcases Fin.eq_self_or_eq_succAbove p a with ha | ⟨i, ha⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove p b with hb | ⟨j, hb⟩
  · rw [ha, hb]
  · rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
    exact absurd ⟨j, hab.symm⟩ hr
  · rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
    exact absurd ⟨i, hab⟩ hr
  · rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hab
    rw [ha, hb, hf₁ hab]

private def insertInjFunEquiv (d m : ℕ) (p : Fin (m + 1)) :
    { q : InjFun d m × Fin d // q.2 ∉ Set.range q.1.1 } ≃ InjFun d (m + 1) where
  toFun q := ⟨p.insertNth q.1.2 q.1.1.1,
    (injective_insertNth_iff p q.1.2 q.1.1.1).mpr ⟨q.1.1.2, q.2⟩⟩
  invFun f := ⟨(⟨f.1 ∘ p.succAbove, f.2.comp p.succAbove_right_injective⟩, f.1 p),
    fun ⟨i, hi⟩ ↦ (p.succAbove_ne i) (f.2 hi)⟩
  left_inv q := Subtype.ext (Prod.ext (Subtype.ext (Fin.insertNth_comp_succAbove p q.1.2 q.1.1.1))
    (Fin.insertNth_apply_same (α := fun _ ↦ Fin d) p q.1.2 q.1.1.1))
  right_inv f := Subtype.ext (Fin.insertNth_self_removeNth p f.1)

private def singleInjEquiv (d : ℕ) : Fin d ≃ InjFun d 1 where
  toFun r := ⟨fun _ ↦ r, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  invFun f := f.1 0
  left_inv _ := rfl
  right_inv f := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])

private noncomputable def complSubSingleEquiv {d m : ℕ} (h : InjFun d (m + 1)) (p : Fin (m + 1))
    (hmd : m + 1 ≤ d) : Fin (d - (m + 1)) ⊕ Fin m ≃
      { x : Fin d // x ∉ Set.range (singleInjEquiv d (h.1 p)).1 } := by
  classical
  let S := { x : Fin d // x ∉ Set.range (singleInjEquiv d (h.1 p)).1 }
  let e : Fin (d - (m + 1)) ⊕ Fin m → S := Sum.elim
    (fun a ↦ ⟨(complFinEquiv h.2 a).1, fun ⟨_, hj⟩ ↦ (complFinEquiv h.2 a).2 ⟨p, hj⟩⟩)
    (fun i ↦ ⟨h.1 (p.succAbove i), fun ⟨_, hj⟩ ↦ (p.succAbove_ne i) (h.2 hj.symm)⟩)
  refine Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨?_, ?_⟩)
  · rintro (a₁ | i₁) (a₂ | i₂) h12; all_goals have hv := congrArg (Subtype.val : S → Fin d) h12
    · exact congrArg Sum.inl ((complFinEquiv h.2).injective (Subtype.ext hv))
    · exact absurd ⟨p.succAbove i₂, hv.symm⟩ (complFinEquiv h.2 a₁).2
    · exact absurd ⟨p.succAbove i₁, hv⟩ (complFinEquiv h.2 a₂).2
    · exact congrArg Sum.inr (p.succAbove_right_injective (h.2 hv))
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, ← Fintype.card_congr (Equiv.ofInjective _ (singleInjEquiv d (h.1 p)).2),
      Fintype.card_fin]; omega

private noncomputable def complRemoveNthEquiv {d m : ℕ} (h : InjFun d (m + 1)) (p : Fin (m + 1))
    (hmd : m + 1 ≤ d) :
    Fin (d - (m + 1)) ⊕ Fin 1 ≃ { x : Fin d // x ∉ Set.range (h.1 ∘ p.succAbove) } := by
  classical
  let S := { x : Fin d // x ∉ Set.range (h.1 ∘ p.succAbove) }
  let e : Fin (d - (m + 1)) ⊕ Fin 1 → S := Sum.elim
    (fun a ↦ ⟨(complFinEquiv h.2 a).1, fun ⟨j, hj⟩ ↦ (complFinEquiv h.2 a).2 ⟨p.succAbove j, hj⟩⟩)
    (fun _ ↦ ⟨h.1 p, fun ⟨j, hj⟩ ↦ (p.ne_succAbove j) (h.2 hj.symm)⟩)
  refine Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨?_, ?_⟩)
  · rintro (a₁ | z₁) (a₂ | z₂) h12; all_goals have hv := congrArg (Subtype.val : S → Fin d) h12
    · exact congrArg Sum.inl ((complFinEquiv h.2).injective (Subtype.ext hv))
    · exact absurd ⟨p, hv.symm⟩ (complFinEquiv h.2 a₁).2
    · exact absurd ⟨p, hv⟩ (complFinEquiv h.2 a₂).2
    · rw [Fin.eq_zero z₁, Fin.eq_zero z₂]
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin,
      ← Fintype.card_congr (Equiv.ofInjective _ (h.2.comp p.succAbove_right_injective)),
      Fintype.card_fin]; omega
end ZeroCorner

/-! ### 3. Main Row-Uncrossing Theorem and Specializations -/

section MainTheorems

private def rowUncrossingRHS {d m : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (X Y : Matrix (Fin d) (Fin (m + 1)) ℝ) (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i₀ : Fin (m + 1)) : ℝ :=
  ∑ j : Fin (m + 1),
    (Matrix.fromBlocks B (Y.submatrix id j.succAbove) (X.submatrix id i₀.succAbove)ᵀ
      (W.submatrix i₀.succAbove j.succAbove)).permanent *
    (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r j)
      (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀) (Matrix.of fun _ _ ↦ W i₀ j)).permanent

private lemma rowUncrossing_zero_step {d m : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (X Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hX : ∀ i j, 0 ≤ X i j) (hY : ∀ i j, 0 ≤ Y i j) (i₀ : Fin (m + 1))
    (ih_d : ∀ d' < d, ∀ (B' : Matrix (Fin d') (Fin d') ℝ)
      (X' Y' : Matrix (Fin d') (Fin (m + 1)) ℝ) (W' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
      (∀ i j, 0 ≤ B' i j) → (∀ i j, 0 ≤ X' i j) → (∀ i j, 0 ≤ Y' i j) → (∀ i j, 0 ≤ W' i j) →
      ∀ i₀' : Fin (m + 1), (Matrix.fromBlocks B' Y' X'ᵀ W').permanent * B'.permanent ≤
        rowUncrossingRHS B' X' Y' W' i₀') :
    (Matrix.fromBlocks B Y Xᵀ (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).permanent * B.permanent ≤
      rowUncrossingRHS B X Y (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i₀ := by
  classical
  let complPerm {k : ℕ} (g f : InjFun d k) : ℝ :=
    (B.submatrix (fun a ↦ (complFinEquiv g.2 a).1) (fun a ↦ (complFinEquiv f.2 a).1)).permanent
  by_cases hmd : m + 1 ≤ d
  · have hL := permanent_fromBlocks_zero_eq B Y X
    let xy (f g : InjFun d (m + 1)) : ℝ :=
      (∏ i : Fin (m + 1), X (f.1 i) i) * (∏ j : Fin (m + 1), Y (g.1 j) j)
    let cp (f g : InjFun d (m + 1)) (t : Fin (m + 1)) : ℝ :=
      complPerm ⟨g.1 ∘ t.succAbove, g.2.comp t.succAbove_right_injective⟩
        ⟨f.1 ∘ i₀.succAbove, f.2.comp i₀.succAbove_right_injective⟩ *
      complPerm (singleInjEquiv d (g.1 t)) (singleInjEquiv d (f.1 i₀))
    have hterm_single (t : Fin (m + 1)) :
        (Matrix.fromBlocks B (Y.submatrix id t.succAbove) (X.submatrix id i₀.succAbove)ᵀ
          (0 : Matrix (Fin m) (Fin m) ℝ)).permanent *
        (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r t)
          (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀) (0 : Matrix (Fin 1) (Fin 1) ℝ)).permanent ≥
          ∑ f : InjFun d (m + 1), ∑ g : InjFun d (m + 1), xy f g * cp f g t := by
      have hR1 := permanent_fromBlocks_zero_eq B (Y.submatrix id t.succAbove)
        (X.submatrix id i₀.succAbove)
      have hR2 := permanent_fromBlocks_zero_eq B (Matrix.replicateCol (Fin 1) fun r ↦ Y r t)
        (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀)ᵀ
      have hR2' : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r t)
          (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀)
          (0 : Matrix (Fin 1) (Fin 1) ℝ)).permanent = ∑ r : Fin d, ∑ c : Fin d,
            X r i₀ * Y c t * complPerm (singleInjEquiv d c) (singleInjEquiv d r) := by
        change (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r t)
          ((Matrix.replicateRow (Fin 1) fun r ↦ X r i₀)ᵀ)ᵀ _).permanent = _
        rw [hR2, ← (singleInjEquiv d).sum_comp]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← (singleInjEquiv d).sum_comp]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Fin.prod_univ_one, Matrix.transpose_apply, Matrix.replicateRow_apply,
          Matrix.replicateCol_apply, singleInjEquiv]; rfl
      rw [hR1, hR2']; simp_rw [Finset.sum_mul, Finset.mul_sum]
      let F (q : (InjFun d m × Fin d) × (InjFun d m × Fin d)) : ℝ :=
        ((∏ i : Fin m, X (q.1.1.1 i) (i₀.succAbove i)) *
          (∏ j : Fin m, Y (q.2.1.1 j) (t.succAbove j)) * complPerm q.2.1 q.1.1) *
        (X q.1.2 i₀ * Y q.2.2 t * complPerm (singleInjEquiv d q.2.2) (singleInjEquiv d q.1.2))
      let P : (InjFun d m × Fin d) × (InjFun d m × Fin d) → Prop :=
        fun q ↦ q.1.2 ∉ Set.range q.1.1.1 ∧ q.2.2 ∉ Set.range q.2.1.1
      have hsub : ∑ q ∈ Finset.univ.filter P, F q ≤ ∑ q, F q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hX _ _)
            (Finset.prod_nonneg fun _ _ ↦ hY _ _)) (permanent_nonneg fun _ _ ↦ hB _ _))
            (mul_nonneg (mul_nonneg (hX _ _) (hY _ _)) (permanent_nonneg fun _ _ ↦ hB _ _))
      have hrearr : ∑ f₁ : InjFun d m, ∑ g₁ : InjFun d m, ∑ r : Fin d, ∑ c : Fin d,
          F ((f₁, r), (g₁, c)) = ∑ q, F q := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      let eX := insertInjFunEquiv d m i₀; let eY := insertInjFunEquiv d m t
      have hbij : ∑ q ∈ Finset.univ.filter P, F q =
          ∑ p : InjFun d (m + 1) × InjFun d (m + 1), xy p.1 p.2 * cp p.1 p.2 t := by
        refine Finset.sum_bij'
          (fun q hq ↦ (eX ⟨q.1, (Finset.mem_filter.mp hq).2.1⟩,
            eY ⟨q.2, (Finset.mem_filter.mp hq).2.2⟩))
          (fun p _ ↦ ((eX.symm p.1).1, (eY.symm p.2).1)) (fun _ _ ↦ Finset.mem_univ _)
          (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eX.symm p.1).2, (eY.symm p.2).2⟩)
          (fun q hq ↦ Prod.ext (congrArg Subtype.val (eX.left_inv
            ⟨q.1, (Finset.mem_filter.mp hq).2.1⟩)) (congrArg Subtype.val
            (eY.left_inv ⟨q.2, (Finset.mem_filter.mp hq).2.2⟩)))
          (fun p _ ↦ Prod.ext (eX.right_inv p.1) (eY.right_inv p.2)) (fun q hq ↦ ?_)
        rcases q with ⟨⟨⟨f₁, hf₁⟩, r⟩, ⟨⟨g₁, hg₁⟩, c⟩⟩
        let f := eX ⟨⟨⟨f₁, hf₁⟩, r⟩, (Finset.mem_filter.mp hq).2.1⟩
        let g := eY ⟨⟨⟨g₁, hg₁⟩, c⟩, (Finset.mem_filter.mp hq).2.2⟩
        have hcompX : f.1 ∘ i₀.succAbove = f₁ := Fin.insertNth_comp_succAbove i₀ r f₁
        have hcompY : g.1 ∘ t.succAbove = g₁ := Fin.insertNth_comp_succAbove t c g₁
        have hptX : f.1 i₀ = r := Fin.insertNth_apply_same (α := fun _ ↦ Fin d) i₀ r f₁
        have hptY : g.1 t = c := Fin.insertNth_apply_same (α := fun _ ↦ Fin d) t c g₁
        have hfx (i : Fin m) : f.1 (i₀.succAbove i) = f₁ i := congrFun hcompX i
        have hgy (j : Fin m) : g.1 (t.succAbove j) = g₁ j := congrFun hcompY j
        have hprodX : ∏ i : Fin (m + 1), X (f.1 i) i =
            X r i₀ * ∏ i : Fin m, X (f₁ i) (i₀.succAbove i) := by
          rw [Fin.prod_univ_succAbove _ i₀, hptX]; simp only [hfx]
        have hprodY : ∏ j : Fin (m + 1), Y (g.1 j) j =
            Y c t * ∏ j : Fin m, Y (g₁ j) (t.succAbove j) := by
          rw [Fin.prod_univ_succAbove _ t, hptY]; simp only [hgy]
        dsimp only [F, xy, cp]; rw [show complPerm ⟨g₁, hg₁⟩ ⟨f₁, hf₁⟩ =
          complPerm ⟨g.1 ∘ t.succAbove, g.2.comp t.succAbove_right_injective⟩
            ⟨f.1 ∘ i₀.succAbove, f.2.comp i₀.succAbove_right_injective⟩ by
              rw [show (⟨g.1 ∘ t.succAbove, _⟩ : InjFun d m) = ⟨g₁, hg₁⟩ from Subtype.ext hcompY,
                show (⟨f.1 ∘ i₀.succAbove, _⟩ : InjFun d m) = ⟨f₁, hf₁⟩ from Subtype.ext hcompX],
          hptX, hptY, hprodX, hprodY]; ring
      rw [Fintype.sum_prod_type] at hbij; exact hbij.symm.le.trans (hsub.trans_eq hrearr.symm)
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hterm_single t
    have hswap : (∑ t : Fin (m + 1), ∑ f : InjFun d (m + 1), ∑ g : InjFun d (m + 1),
        xy f g * cp f g t) =
        ∑ f : InjFun d (m + 1), ∑ g : InjFun d (m + 1), xy f g * ∑ t : Fin (m + 1), cp f g t := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum]
    rw [hswap] at hsum_le; dsimp only [rowUncrossingRHS]
    change _ ≤ ∑ j : Fin (m + 1), (Matrix.fromBlocks B (Y.submatrix id j.succAbove)
        (X.submatrix id i₀.succAbove)ᵀ (0 : Matrix (Fin m) (Fin m) ℝ)).permanent *
      (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r j)
        (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀) (0 : Matrix (Fin 1) (Fin 1) ℝ)).permanent
    rw [hL, Finset.sum_mul]; refine le_trans ?_ hsum_le; refine Finset.sum_le_sum fun f _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun g _ ↦ ?_
    change xy f g * complPerm g f * B.permanent ≤ xy f g * ∑ t : Fin (m + 1), cp f g t
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hX _ _) (Finset.prod_nonneg fun _ _ ↦ hY _ _))
    let B₀ := (B.submatrix (fun a ↦ (complFinEquiv g.2 a).1) (fun a ↦ (complFinEquiv f.2 a).1))ᵀ
    let X₀ := B.submatrix (fun a ↦ (complFinEquiv g.2 a).1) f.1
    let Y₀ := (B.submatrix g.1 (fun a ↦ (complFinEquiv f.2 a).1))ᵀ; let W₀ := (B.submatrix g.1 f.1)ᵀ
    have hIH := ih_d (d - (m + 1)) (by omega) B₀ X₀ Y₀ W₀
      (fun _ _ ↦ hB _ _) (fun _ _ ↦ hB _ _) (fun _ _ ↦ hB _ _) (fun _ _ ↦ hB _ _) i₀
    have hLHS_eq : (Matrix.fromBlocks B₀ Y₀ X₀ᵀ W₀).permanent * B₀.permanent =
        complPerm g f * B.permanent := by
      rw [← Matrix.permanent_transpose (Matrix.fromBlocks B₀ Y₀ X₀ᵀ W₀),
        show (Matrix.fromBlocks B₀ Y₀ X₀ᵀ W₀)ᵀ = B.submatrix (splitFinEquiv g.2) (splitFinEquiv f.2)
          by ext (a | i) (b | j) <;> rfl,
        permanent_submatrix_equiv, Matrix.permanent_transpose, mul_comm]
    rw [hLHS_eq] at hIH; refine le_trans hIH (le_of_eq <| Finset.sum_congr rfl fun t _ ↦ ?_)
    let eG := complSubSingleEquiv g t hmd; let eF := complSubSingleEquiv f i₀ hmd
    let eG' := complRemoveNthEquiv g t hmd; let eF' := complRemoveNthEquiv f i₀ hmd
    have hF1 : (Matrix.fromBlocks B₀ (Y₀.submatrix id t.succAbove)
        (X₀.submatrix id i₀.succAbove)ᵀ (W₀.submatrix i₀.succAbove t.succAbove)).permanent =
        complPerm (singleInjEquiv d (g.1 t)) (singleInjEquiv d (f.1 i₀)) := by
      rw [← Matrix.permanent_transpose, show (Matrix.fromBlocks B₀ (Y₀.submatrix id t.succAbove)
          (X₀.submatrix id i₀.succAbove)ᵀ (W₀.submatrix i₀.succAbove t.succAbove))ᵀ =
          B.submatrix (fun a ↦ (eG a).1) (fun a ↦ (eF a).1) by ext (a | j) (b | i) <;> rfl]
      exact permanent_submatrix_compl_congr B (singleInjEquiv d (g.1 t)).2
        (singleInjEquiv d (f.1 i₀)).2 eG eF
    have hF2 : (Matrix.fromBlocks B₀ (Matrix.replicateCol (Fin 1) fun r ↦ Y₀ r t)
        (Matrix.replicateRow (Fin 1) fun r ↦ X₀ r i₀) (Matrix.of fun _ _ ↦ W₀ i₀ t)).permanent =
        complPerm ⟨g.1 ∘ t.succAbove, g.2.comp t.succAbove_right_injective⟩
          ⟨f.1 ∘ i₀.succAbove, f.2.comp i₀.succAbove_right_injective⟩ := by
      rw [← Matrix.permanent_transpose, show (Matrix.fromBlocks B₀
          (Matrix.replicateCol (Fin 1) fun r ↦ Y₀ r t) (Matrix.replicateRow (Fin 1) fun r ↦ X₀ r i₀)
          (Matrix.of fun _ _ ↦ W₀ i₀ t))ᵀ = B.submatrix (fun a ↦ (eG' a).1) (fun a ↦ (eF' a).1) by
            ext (a | z) (b | w) <;> rfl]
      exact permanent_submatrix_compl_congr B (g.2.comp t.succAbove_right_injective)
        (f.2.comp i₀.succAbove_right_injective) eG' eF'
    dsimp only [cp]; rw [hF1, hF2, mul_comm]
  · have hempty : IsEmpty (InjFun d (m + 1)) := ⟨fun f ↦ by
      have hc := Fintype.card_le_of_injective f.1 f.2; simp only [Fintype.card_fin] at hc; omega⟩
    have hL : (Matrix.fromBlocks B Y Xᵀ
        (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).permanent = 0 := by
      rw [permanent_fromBlocks_zero_eq, Finset.sum_eq_zero]; exact fun f _ ↦ hempty.elim f
    rw [hL, zero_mul]; refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_ <;>
      exact permanent_nonneg fun r s ↦ by
        rcases r with r | r <;> rcases s with s | s <;> simp [hB, hX, hY]

private lemma rowUncrossing_permanent_le_aux :
    ∀ (m d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ)
      (X Y : Matrix (Fin d) (Fin (m + 1)) ℝ) (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
      (∀ i j, 0 ≤ B i j) → (∀ i j, 0 ≤ X i j) → (∀ i j, 0 ≤ Y i j) → (∀ i j, 0 ≤ W i j) →
      ∀ i₀ : Fin (m + 1), (Matrix.fromBlocks B Y Xᵀ W).permanent * B.permanent ≤
        rowUncrossingRHS B X Y W i₀ := by
  intro m; induction m with
  | zero =>
    intro d B X Y W _ _ _ _ i₀; dsimp only [rowUncrossingRHS]; rw [Fin.eq_zero i₀, Fin.sum_univ_one]
    rw [permanent_fromBlocks_finZero_right B _ _ _, show Matrix.fromBlocks B
        (Matrix.replicateCol (Fin 1) fun r ↦ Y r 0) (Matrix.replicateRow (Fin 1) fun r ↦ X r 0)
        (Matrix.of fun _ _ ↦ W 0 0) = Matrix.fromBlocks B Y Xᵀ W by
          ext (r | c) (s | d) <;> simp [Fin.eq_zero], mul_comm]
  | succ m ih_m =>
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      intro B X Y W hB hX hY hW i₀; classical
      let Ws (s : Finset (Fin (m + 2) × Fin (m + 2))) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        Matrix.of fun i j ↦ if (i, j) ∈ s then W i j else 0
      let minorTerm (V : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (j : Fin (m + 2)) : ℝ :=
        (Matrix.fromBlocks B (Y.submatrix id j.succAbove) (X.submatrix id i₀.succAbove)ᵀ
          (V.submatrix i₀.succAbove j.succAbove)).permanent
      let borderTerm (V : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (j : Fin (m + 2)) : ℝ :=
        (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r j)
          (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀) (Matrix.of fun _ _ ↦ V i₀ j)).permanent
      have hWs_ind (s : Finset (Fin (m + 2) × Fin (m + 2))) :
          (Matrix.fromBlocks B Y Xᵀ (Ws s)).permanent * B.permanent ≤
            rowUncrossingRHS B X Y (Ws s) i₀ := by
        induction s using Finset.induction_on with
        | empty =>
          have h0 : Ws ∅ = 0 := by ext i j; simp [Ws]
          simpa [h0] using rowUncrossing_zero_step B X Y hB hX hY i₀ ih_d
        | @insert p s hp ih_s =>
          rcases p with ⟨α, β⟩; let U := updateEntry (Ws s) α β (W α β)
          have hWs_nonneg : ∀ i j, 0 ≤ Ws s i j := fun i j ↦ by
            dsimp [Ws]; split_ifs
            · exact hW i j
            · exact le_rfl
          have hWs_upd : Ws (insert (α, β) s) = U := by
            ext i j; simp only [Ws, U, updateEntry_apply, Matrix.of_apply, Finset.mem_insert,
              Prod.mk.injEq]
            by_cases h : i = α ∧ j = β
            · rcases h with ⟨rfl, rfl⟩; simp
            · simp [h]
          have hWs_upd0 : updateEntry (Ws s) α β 0 = Ws s := by
            ext i j; simp only [Ws, updateEntry_apply, Matrix.of_apply]
            by_cases h : i = α ∧ j = β
            · rcases h with ⟨rfl, rfl⟩; simp [hp]
            · simp [h]
          rw [hWs_upd, permanent_fromBlocks_updateEntry, hWs_upd0, add_mul]
          dsimp [rowUncrossingRHS]
          change _ ≤ ∑ j : Fin (m + 2), minorTerm U j * borderTerm U j
          change _ ≤ ∑ j : Fin (m + 2), minorTerm (Ws s) j * borderTerm (Ws s) j at ih_s
          by_cases hα : α = i₀
          · subst hα
            have hR_term (j : Fin (m + 2)) : minorTerm U j * borderTerm U j =
                minorTerm (Ws s) j * borderTerm (Ws s) j +
                if j = β then W α β * (Matrix.fromBlocks B (Y.submatrix id β.succAbove)
                  (X.submatrix id α.succAbove)ᵀ
                  ((Ws s).submatrix α.succAbove β.succAbove)).permanent * B.permanent else 0 := by
              have hsub : U.submatrix α.succAbove j.succAbove =
                  (Ws s).submatrix α.succAbove j.succAbove := by ext a b; simp [U, Fin.succAbove_ne]
              dsimp only [minorTerm, borderTerm]; rw [hsub]
              by_cases hj : j = β
              · subst hj; simp only [U, ↓reduceIte, updateEntry_apply, and_self]
                have hz : Ws s α j = 0 := by dsimp [Ws]; simp [hp]
                rw [hz, permanent_rankOneBorder_eq_cleared, permanent_rankOneBorder_eq_cleared]
                ring
              · simp [U, hj]
            simp only [hR_term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
            exact add_le_add ih_s (by ring_nf; exact le_rfl)
          · obtain ⟨α', hα'⟩ := Fin.exists_succAbove_eq hα; let i₀' := α'.predAbove i₀
            have hi₀' : α.succAbove i₀' = i₀ := hα' ▸ Fin.succAbove_succAbove_predAbove i₀ α'
            have hcomp_i : α.succAbove ∘ i₀'.succAbove = i₀.succAbove ∘ α'.succAbove :=
              funext fun u ↦ hα' ▸ Fin.succAbove_succAbove_succAbove_predAbove i₀ α' u
            let X' := X.submatrix id α.succAbove; let Y' := Y.submatrix id β.succAbove
            let W' := (Ws s).submatrix α.succAbove β.succAbove
            have hR_term (k : Fin (m + 1)) :
                minorTerm U (β.succAbove k) * borderTerm U (β.succAbove k) =
                  minorTerm (Ws s) (β.succAbove k) * borderTerm (Ws s) (β.succAbove k) +
                  W α β * ((Matrix.fromBlocks B (Y'.submatrix id k.succAbove)
                    (X'.submatrix id i₀'.succAbove)ᵀ
                    (W'.submatrix i₀'.succAbove k.succAbove)).permanent *
                    (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y' r k)
                      (Matrix.replicateRow (Fin 1) fun r ↦ X' r i₀')
                      (Matrix.of fun _ _ ↦ W' i₀' k)).permanent) := by
              let β' := k.predAbove β
              have hβ' : (β.succAbove k).succAbove β' = β := Fin.succAbove_succAbove_predAbove β k
              have hcomp_j : (β.succAbove k).succAbove ∘ β'.succAbove = β.succAbove ∘ k.succAbove :=
                funext fun u ↦ Fin.succAbove_succAbove_succAbove_predAbove β k u
              have h1 (a : Fin (m + 1)) : i₀.succAbove a = α ↔ a = α' := by
                conv_lhs => rhs; rw [← hα']
                exact Fin.succAbove_right_inj
              have h2 (b : Fin (m + 1)) : (β.succAbove k).succAbove b = β ↔ b = β' := by
                conv_lhs => rhs; rw [← hβ']
                exact Fin.succAbove_right_inj
              have hsub_upd : U.submatrix i₀.succAbove (β.succAbove k).succAbove =
                  updateEntry ((Ws s).submatrix i₀.succAbove (β.succAbove k).succAbove)
                    α' β' (W α β) := by ext a b; simp [U, h1 a, h2 b]
              have hsub_upd0 : updateEntry ((Ws s).submatrix i₀.succAbove (β.succAbove k).succAbove)
                  α' β' 0 = (Ws s).submatrix i₀.succAbove (β.succAbove k).succAbove := by
                ext a b; simp only [updateEntry_apply, Matrix.submatrix_apply]
                by_cases h : a = α' ∧ b = β'
                · rcases h with ⟨rfl, rfl⟩; simp [hα', hβ', Ws, hp]
                · simp [h]
              have hup := permanent_fromBlocks_updateEntry B
                (Y.submatrix id (β.succAbove k).succAbove) (X.submatrix id i₀.succAbove)
                ((Ws s).submatrix i₀.succAbove (β.succAbove k).succAbove) α' β' (W α β)
              rw [hsub_upd0] at hup; dsimp only [minorTerm, borderTerm]
              rw [show U i₀ (β.succAbove k) = Ws s i₀ (β.succAbove k) by simp [U, Ne.symm hα],
                hsub_upd, hup, add_mul]; congr 1
              have hWeq : ((Ws s).submatrix i₀.succAbove (β.succAbove k).succAbove).submatrix
                  α'.succAbove β'.succAbove = W'.submatrix i₀'.succAbove k.succAbove :=
                Matrix.ext fun u v ↦ by
                  have hi : i₀.succAbove (α'.succAbove u) = α.succAbove (i₀'.succAbove u) :=
                    (congrFun hcomp_i u).symm
                  have hj : (β.succAbove k).succAbove (β'.succAbove v) =
                      β.succAbove (k.succAbove v) := congrFun hcomp_j v
                  simp only [Matrix.submatrix_apply, W', hi, hj]
              rw [show (Y.submatrix id (β.succAbove k).succAbove).submatrix id β'.succAbove =
                  Y'.submatrix id k.succAbove from
                    Matrix.ext fun r u ↦ congrArg (Y r) (congrFun hcomp_j u),
                show (X.submatrix id i₀.succAbove).submatrix id α'.succAbove =
                  X'.submatrix id i₀'.succAbove from
                    Matrix.ext fun r u ↦ congrArg (X r) (congrFun hcomp_i u).symm,
                hWeq, show (Matrix.replicateCol (Fin 1) fun r ↦ Y r (β.succAbove k)) =
                  Matrix.replicateCol (Fin 1) fun r ↦ Y' r k from rfl,
                show (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀) =
                  Matrix.replicateRow (Fin 1) fun r ↦ X' r i₀' by ext c r; simp [X', hi₀'],
                show (Matrix.of fun (_ _ : Fin 1) ↦ Ws s i₀ (β.succAbove k)) =
                  Matrix.of fun _ _ ↦ W' i₀' k by ext c r; simp [W', hi₀']]; ring
            have hR_β : minorTerm U β * borderTerm U β = minorTerm (Ws s) β * borderTerm (Ws s) β :=
              by dsimp only [minorTerm, borderTerm]
                 rw [show U.submatrix i₀.succAbove β.succAbove =
                   (Ws s).submatrix i₀.succAbove β.succAbove by ext a b; simp [U, Fin.succAbove_ne],
                   show U i₀ β = Ws s i₀ β by simp [U, Ne.symm hα]]
            rw [Fin.sum_univ_succAbove _ β, Finset.sum_congr rfl fun k _ ↦ hR_term k,
              Finset.sum_add_distrib, ← Finset.mul_sum, hR_β, ← add_assoc,
              ← Fin.sum_univ_succAbove (fun j ↦ minorTerm (Ws s) j * borderTerm (Ws s) j) β]
            have hIH_m := ih_m d B X' Y' W' hB (fun _ _ ↦ hX _ _) (fun _ _ ↦ hY _ _)
              (fun _ _ ↦ hWs_nonneg _ _) i₀'
            dsimp only [rowUncrossingRHS] at hIH_m
            linarith [mul_le_mul_of_nonneg_left hIH_m (hW α β)]
      have hfull : Ws Finset.univ = W := by ext i j; simp [Ws]
      simpa [hfull] using hWs_ind Finset.univ

/-- **Row-Uncrossing Inequality**. For non-negative matrices `B ∈ ℝ^{d×d}`, `X, Y ∈ ℝ^{d×(m+1)}`,
`W ∈ ℝ^{(m+1)×(m+1)}` and any index `i₀ : Fin (m + 1)`, expanding row `i₀` of `W` yields an upper
bound on `per([B, Y; Xᵀ, W]) * per(B)`. -/
theorem rowUncrossing_permanent_le {d m : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (X Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hB : ∀ i j, 0 ≤ B i j) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (hW : ∀ i j, 0 ≤ W i j) (i₀ : Fin (m + 1)) :
    (Matrix.fromBlocks B Y Xᵀ W).permanent * B.permanent ≤
      ∑ j : Fin (m + 1),
        (Matrix.fromBlocks B (Y.submatrix id j.succAbove) (X.submatrix id i₀.succAbove)ᵀ
          (W.submatrix i₀.succAbove j.succAbove)).permanent *
        (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r j)
          (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀)
          (Matrix.of fun _ _ ↦ W i₀ j)).permanent :=
  rowUncrossing_permanent_le_aux m d B X Y W hB hX hY hW i₀

/-- Equivalent `Fin k` form of `rowUncrossing_permanent_le` under `hk : 1 ≤ k`. -/
theorem rowUncrossing_permanent_le_pos {d k : ℕ} (hk : 1 ≤ k)
    (B : Matrix (Fin d) (Fin d) ℝ) (X Y : Matrix (Fin d) (Fin k) ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ) (hB : ∀ i j, 0 ≤ B i j) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (hW : ∀ i j, 0 ≤ W i j) (i₀ : Fin k) :
    (Matrix.fromBlocks B Y Xᵀ W).permanent * B.permanent ≤
      ∑ j : Fin k,
        (Matrix.fromBlocks B
          (Y.submatrix id (Fin.cast (Nat.sub_add_cancel hk) ∘
            (j.cast (Nat.sub_add_cancel hk).symm).succAbove))
          (X.submatrix id (Fin.cast (Nat.sub_add_cancel hk) ∘
            (i₀.cast (Nat.sub_add_cancel hk).symm).succAbove))ᵀ
          (W.submatrix
            (Fin.cast (Nat.sub_add_cancel hk) ∘ (i₀.cast (Nat.sub_add_cancel hk).symm).succAbove)
            (Fin.cast (Nat.sub_add_cancel hk) ∘
              (j.cast (Nat.sub_add_cancel hk).symm).succAbove))).permanent *
        (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r j)
          (Matrix.replicateRow (Fin 1) fun r ↦ X r i₀) (Matrix.of fun _ _ ↦ W i₀ j)).permanent := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simpa using rowUncrossing_permanent_le B X Y W hB hX hY hW i₀

/-- **Two-border permanent uncrossing inequality**: specializes `rowUncrossing_permanent_le` to
`m = 1` (`Fin 2`) and `i₀ = 0`. -/
theorem permanent_two_border_mul_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x₁ x₂ y₁ y₂ : Fin d → ℝ) (w₁₁ w₁₂ w₂₁ w₂₂ : ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hx₁ : ∀ i, 0 ≤ x₁ i) (hx₂ : ∀ i, 0 ≤ x₂ i)
    (hy₁ : ∀ i, 0 ≤ y₁ i) (hy₂ : ∀ i, 0 ≤ y₂ i)
    (hw₁₁ : 0 ≤ w₁₁) (hw₁₂ : 0 ≤ w₁₂) (hw₂₁ : 0 ≤ w₂₁) (hw₂₂ : 0 ≤ w₂₂) :
    (Matrix.fromBlocks B
      (Matrix.of fun r (j : Fin 2) ↦ if j = 0 then y₁ r else y₂ r)
      (Matrix.of fun (i : Fin 2) r ↦ if i = 0 then x₁ r else x₂ r)
      (Matrix.of fun (i j : Fin 2) ↦
        if i = 0 then (if j = 0 then w₁₁ else w₁₂) else (if j = 0 then w₂₁ else w₂₂))).permanent *
      B.permanent ≤
      (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y₁)
        (Matrix.replicateRow (Fin 1) x₁) (Matrix.of fun _ _ ↦ w₁₁)).permanent *
      (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y₂)
        (Matrix.replicateRow (Fin 1) x₂) (Matrix.of fun _ _ ↦ w₂₂)).permanent +
      (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y₂)
        (Matrix.replicateRow (Fin 1) x₁) (Matrix.of fun _ _ ↦ w₁₂)).permanent *
      (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) y₁)
        (Matrix.replicateRow (Fin 1) x₂) (Matrix.of fun _ _ ↦ w₂₁)).permanent := by
  let X : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun r i ↦ if i = 0 then x₁ r else x₂ r
  let Y : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun r j ↦ if j = 0 then y₁ r else y₂ r
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then w₁₁ else w₁₂) else (if j = 0 then w₂₁ else w₂₂)
  have hrow := rowUncrossing_permanent_le B X Y W hB
    (fun r i ↦ by fin_cases i <;> simp [X, hx₁, hx₂])
    (fun r j ↦ by fin_cases j <;> simp [Y, hy₁, hy₂])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W, hw₁₁, hw₁₂, hw₂₁, hw₂₂]) 0
  rw [show Xᵀ = Matrix.of fun (i : Fin 2) r ↦ if i = 0 then x₁ r else x₂ r from rfl,
    Fin.sum_univ_two] at hrow
  have hA (j : Fin 2) : Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r j)
      (Matrix.replicateRow (Fin 1) fun r ↦ X r 0) (Matrix.of fun _ _ ↦ W 0 j) =
      Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) (if j = 0 then y₁ else y₂))
        (Matrix.replicateRow (Fin 1) x₁) (Matrix.of fun _ _ ↦ if j = 0 then w₁₁ else w₁₂) := by
    fin_cases j <;> (ext (r | c) (s | k) <;> simp [X, Y, W])
  have hB' (j : Fin 2) : Matrix.fromBlocks B (Y.submatrix id j.succAbove)
      (X.submatrix id (0 : Fin 2).succAbove)ᵀ (W.submatrix (0 : Fin 2).succAbove j.succAbove) =
      Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) (if j = 0 then y₂ else y₁))
        (Matrix.replicateRow (Fin 1) x₂) (Matrix.of fun _ _ ↦ if j = 0 then w₂₂ else w₂₁) := by
    fin_cases j <;> (ext (r | c) (s | k) <;> simp [X, Y, W, Fin.eq_zero])
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [hA 0, hB' 0, hA 1, hB' 1] at hrow; simp only [↓reduceIte, h10] at hrow; linarith

end MainTheorems
end Papers.arxiv_2509_08121
