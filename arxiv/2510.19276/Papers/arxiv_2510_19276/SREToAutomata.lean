module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2510_19276.SubStochastic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# From Stochastic Regular Expressions to Locally Stochastic Automata

Formalization of `lemma: SRE-to-automata` (`main.tex:690-725`) of
*Stochastic Languages at Sub-stochastic Cost* (`arXiv:2510.19276`).

## Main definitions

* `Papers.arxiv_2510_19276.convexWFA`: disjoint-union convex combination of two WFAs.

## Main results

* `convexWFA_spec`: preservation of local stochasticity, spectral radius `< 1`, and convex
  combination semantics.
* `sre_to_automaton` (`lemma: SRE-to-automata`, `main.tex:690-725`): every SRE `r` is realized by
  a normalized locally stochastic WFA with `matrixSpectralRadius W.totalMatrix < 1`.
-/

public section

namespace Papers.arxiv_2510_19276

open Finset Matrix
open scoped BigOperators

/-! ### Lemma `lemma: SRE-to-automata` (`main.tex:690-725`) -/

section SREToAutomata

variable {α : Type*}

private theorem isNormalizedLocallyStochastic_reindex [Fintype α] {Q Q' : Type*}
    [Fintype Q] [Fintype Q'] {W : WFA α Q} (hW : W.IsNormalizedLocallyStochastic) (e : Q ≃ Q') :
    (W.reindex e).IsNormalizedLocallyStochastic := by
  rw [WFA.isNormalizedLocallyStochastic_iff, WFA.isLocallyStochastic_iff] at hW ⊢
  refine ⟨⟨W.reindex_isNonneg hW.1.1 e, fun q' ↦ ?_⟩, ?_⟩
  · have hsum : ∑ a : α, ∑ r' : Q', (W.reindex e).mu a q' r' =
        ∑ a : α, ∑ r : Q, W.mu a (e.symm q') r := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h1 : ∀ r' : Q', (W.reindex e).mu a q' r' = W.mu a (e.symm q') (e.symm r') :=
        fun r' ↦ W.reindex_mu e a q' r'
      simp_rw [h1]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [hsum, W.reindex_gam]
    exact hW.1.2 (e.symm q')
  · simp_rw [W.reindex_lam]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans hW.2

private theorem spectralRadius_lt_one_reindex [Fintype α] {Q Q' : Type*}
    [Fintype Q] [Fintype Q'] {W : WFA α Q}
    (hW : W.IsNonneg) (hr : matrixSpectralRadius W.totalMatrix < 1) (e : Q ≃ Q') :
    matrixSpectralRadius (W.reindex e).totalMatrix < 1 := by
  classical
  have hMnn := W.totalMatrix_nonneg hW
  obtain ⟨hdet, hinv_nn⟩ := (matrixSpectralRadius_lt_one_iff_inv_nonneg hMnn).mp hr
  have hdetU : IsUnit (1 - W.totalMatrix).det := isUnit_iff_ne_zero.mpr hdet
  let U : Matrix Q' Q' ℝ := Matrix.of fun i' j' ↦ (1 - W.totalMatrix)⁻¹ (e.symm i') (e.symm j')
  have hM' : ∀ i' j' : Q', (W.reindex e).totalMatrix i' j' =
      W.totalMatrix (e.symm i') (e.symm j') := fun i' j' ↦ by
    rw [WFA.totalMatrix_apply, WFA.totalMatrix_apply]
    exact Finset.sum_congr rfl fun a _ ↦ W.reindex_mu e a i' j'
  have hprod : (1 - (W.reindex e).totalMatrix) * U = 1 := by
    ext i' j'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ r' : Q', (1 - (W.reindex e).totalMatrix) i' r' * U r' j' =
        (1 - W.totalMatrix) (e.symm i') (e.symm r') *
          (1 - W.totalMatrix)⁻¹ (e.symm r') (e.symm j') := by
      intro r'
      simp only [Matrix.sub_apply, Matrix.one_apply, hM', U, Matrix.of_apply]
      by_cases h : i' = r'
      · subst h; simp
      · simp [h, e.symm.injective.ne h]
    simp_rw [hterm]
    have hsum : ∑ x : Q', (1 - W.totalMatrix) (e.symm i') (e.symm x) *
          (1 - W.totalMatrix)⁻¹ (e.symm x) (e.symm j') =
        ∑ y : Q, (1 - W.totalMatrix) (e.symm i') y *
          (1 - W.totalMatrix)⁻¹ y (e.symm j') :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv (1 - W.totalMatrix) hdetU,
      Matrix.one_apply]
    by_cases h : i' = j'
    · subst h; simp
    · simp [h, e.symm.injective.ne h]
  exact matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg
    ((W.reindex e).totalMatrix_nonneg (W.reindex_isNonneg hW e)) hprod
    (fun i' j' ↦ hinv_nn (e.symm i') (e.symm j'))

private noncomputable def atomWFA [DecidableEq α] (σ : α) : WFA α (Fin 2) where
  lam := ![1, 0]
  mu a := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 ∧ a = σ then 1 else 0
  gam := ![0, 1]

private theorem atomWFA_spec [Fintype α] [DecidableEq α] (σ : α) :
    (atomWFA σ).IsNormalizedLocallyStochastic ∧
    matrixSpectralRadius (atomWFA σ).totalMatrix < 1 ∧
    (atomWFA σ).series = dirac [σ] := by
  have hnn : (atomWFA σ).IsNonneg := by
    rw [WFA.isNonneg_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [atomWFA],
      fun a i j ↦ by dsimp [atomWFA]; split_ifs <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [atomWFA]⟩
  have hloc : (atomWFA σ).IsNormalizedLocallyStochastic := by
    rw [WFA.isNormalizedLocallyStochastic_iff, WFA.isLocallyStochastic_iff]
    refine ⟨⟨hnn, fun i ↦ ?_⟩, by simp [Fin.sum_univ_two, atomWFA]⟩
    fin_cases i
    · change (∑ a : α, ∑ j : Fin 2, (atomWFA σ).mu a 0 j) + (atomWFA σ).gam 0 = 1
      have hsum : ∑ a : α, ∑ j : Fin 2, (atomWFA σ).mu a 0 j = 1 := by
        have hinner : ∀ a : α, ∑ j : Fin 2, (atomWFA σ).mu a 0 j = if a = σ then 1 else 0 := by
          intro a; rw [Fin.sum_univ_two]; simp [atomWFA]
        simp_rw [hinner]
        simp
      rw [hsum]; simp [atomWFA]
    · change (∑ a : α, ∑ j : Fin 2, (atomWFA σ).mu a 1 j) + (atomWFA σ).gam 1 = 1
      have hsum : ∑ a : α, ∑ j : Fin 2, (atomWFA σ).mu a 1 j = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [atomWFA]
      rw [hsum]; simp [atomWFA]
  have hrad : matrixSpectralRadius (atomWFA σ).totalMatrix < 1 := by
    refine matrixSpectralRadius_lt_one_of_pow_rowSum_lt ((atomWFA σ).totalMatrix_nonneg hnn)
      (N := 2) fun i ↦ ?_
    have hM : ∀ r c : Fin 2, (atomWFA σ).totalMatrix r c = if r = 0 ∧ c = 1 then 1 else 0 := by
      intro r c
      rw [WFA.totalMatrix_apply]
      by_cases hrc : r = 0 ∧ c = 1
      · rcases hrc with ⟨rfl, rfl⟩
        simp [atomWFA]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hrc h).elim]
        exact Finset.sum_eq_zero fun a _ ↦ by
          dsimp [atomWFA]
          exact ite_eq_right_iff.mpr fun h ↦ (hrc ⟨h.1, h.2.1⟩).elim
    have hpow : ∀ j : Fin 2, ((atomWFA σ).totalMatrix ^ 2) i j = 0 := fun j ↦ by
      rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hM]
    simp [hpow]
  have hser : (atomWFA σ).series = dirac [σ] := by
    funext w
    cases w with
    | nil =>
      rw [dirac_of_ne (List.cons_ne_nil σ []).symm]
      simp [Cslib.Automata.Weighted.Rep.series, Cslib.Automata.Weighted.Rep.tail,
        dotProduct, Fin.sum_univ_two, atomWFA]
    | cons a w =>
      cases w with
      | nil =>
        by_cases ha : a = σ
        · subst ha
          rw [dirac_self]
          simp [Cslib.Automata.Weighted.Rep.series, Cslib.Automata.Weighted.Rep.tail,
            mulVec, dotProduct, Fin.sum_univ_two, atomWFA]
        · rw [dirac_of_ne (by simp [ha])]
          simp [Cslib.Automata.Weighted.Rep.series, Cslib.Automata.Weighted.Rep.tail,
            mulVec, dotProduct, atomWFA, ha]
      | cons b w =>
        rw [dirac_of_ne (by simp)]
        simp [Cslib.Automata.Weighted.Rep.series, Cslib.Automata.Weighted.Rep.tail,
          mulVec, dotProduct, Fin.sum_univ_two, atomWFA]
  exact ⟨hloc, hrad, hser⟩

/-- Disjoint-union convex combination of two WFAs (`lemma: SRE-to-automata`, `main.tex:704-707`).
-/
def convexWFA {Q₁ Q₂ : Type*} (p : ℝ) (W₁ : WFA α Q₁) (W₂ : WFA α Q₂) :
    WFA α (Q₁ ⊕ Q₂) where
  lam := Sum.elim (fun q₁ ↦ p * W₁.lam q₁) (fun q₂ ↦ (1 - p) * W₂.lam q₂)
  mu a := Matrix.fromBlocks (W₁.mu a) 0 0 (W₂.mu a)
  gam := Sum.elim W₁.gam W₂.gam

/-- Convex combination of normalized locally stochastic WFAs with spectral radius `< 1` preserves
all three properties and realizes `convexComb p W₁.series W₂.series`. -/
theorem convexWFA_spec [Fintype α] {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {W₁ : WFA α Q₁} {W₂ : WFA α Q₂}
    (h₁ : W₁.IsNormalizedLocallyStochastic) (h₂ : W₂.IsNormalizedLocallyStochastic)
    (hr₁ : matrixSpectralRadius W₁.totalMatrix < 1)
    (hr₂ : matrixSpectralRadius W₂.totalMatrix < 1) :
    (convexWFA p W₁ W₂).IsNormalizedLocallyStochastic ∧
    matrixSpectralRadius (convexWFA p W₁ W₂).totalMatrix < 1 ∧
    (convexWFA p W₁ W₂).series = convexComb p W₁.series W₂.series := by
  classical
  rw [WFA.isNormalizedLocallyStochastic_iff, WFA.isLocallyStochastic_iff] at h₁ h₂
  have hW₁ := WFA.isNonneg_iff.mp h₁.1.1
  have hW₂ := WFA.isNonneg_iff.mp h₂.1.1
  have hnn : (convexWFA p W₁ W₂).IsNonneg := by
    rw [WFA.isNonneg_iff]
    refine ⟨fun q ↦ ?_, fun a i j ↦ ?_, fun q ↦ ?_⟩
    · cases q with
      | inl q₁ => exact mul_nonneg hp.1.le (hW₁.1 q₁)
      | inr q₂ => exact mul_nonneg (sub_nonneg.mpr hp.2.le) (hW₂.1 q₂)
    · cases i <;> cases j
      · exact hW₁.2.1 a _ _
      · simp [convexWFA]
      · simp [convexWFA]
      · exact hW₂.2.1 a _ _
    · cases q with
      | inl q₁ => exact hW₁.2.2 q₁
      | inr q₂ => exact hW₂.2.2 q₂
  have hloc : (convexWFA p W₁ W₂).IsNormalizedLocallyStochastic := by
    rw [WFA.isNormalizedLocallyStochastic_iff, WFA.isLocallyStochastic_iff]
    refine ⟨⟨hnn, fun q ↦ ?_⟩, ?_⟩
    · cases q with
      | inl q₁ =>
        have hs : ∑ a : α, ∑ r : Q₁ ⊕ Q₂, (convexWFA p W₁ W₂).mu a (Sum.inl q₁) r =
            ∑ a : α, ∑ r₁ : Q₁, W₁.mu a q₁ r₁ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Fintype.sum_sum_type, convexWFA]
        rw [hs]
        exact h₁.1.2 q₁
      | inr q₂ =>
        have hs : ∑ a : α, ∑ r : Q₁ ⊕ Q₂, (convexWFA p W₁ W₂).mu a (Sum.inr q₂) r =
            ∑ a : α, ∑ r₂ : Q₂, W₂.mu a q₂ r₂ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Fintype.sum_sum_type, convexWFA]
        rw [hs]
        exact h₂.1.2 q₂
    · simp only [Fintype.sum_sum_type, convexWFA, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
        h₁.2, h₂.2]
      ring
  have hrad : matrixSpectralRadius (convexWFA p W₁ W₂).totalMatrix < 1 := by
    have hM₁nn := W₁.totalMatrix_nonneg h₁.1.1
    have hM₂nn := W₂.totalMatrix_nonneg h₂.1.1
    obtain ⟨hdet₁, hinv₁⟩ := (matrixSpectralRadius_lt_one_iff_inv_nonneg hM₁nn).mp hr₁
    obtain ⟨hdet₂, hinv₂⟩ := (matrixSpectralRadius_lt_one_iff_inv_nonneg hM₂nn).mp hr₂
    have hMtot : (convexWFA p W₁ W₂).totalMatrix =
        Matrix.fromBlocks W₁.totalMatrix 0 0 W₂.totalMatrix := by
      ext i j
      rw [WFA.totalMatrix_apply]
      cases i <;> cases j <;> simp [WFA.totalMatrix_apply, convexWFA]
    let U : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) ℝ :=
      Matrix.fromBlocks (1 - W₁.totalMatrix)⁻¹ 0 0 (1 - W₂.totalMatrix)⁻¹
    have hprod : (1 - (convexWFA p W₁ W₂).totalMatrix) * U = 1 := by
      have hsub : 1 - (convexWFA p W₁ W₂).totalMatrix =
          Matrix.fromBlocks (1 - W₁.totalMatrix) 0 0 (1 - W₂.totalMatrix) := by
        rw [hMtot]
        ext i j
        cases i <;> cases j <;> simp [Matrix.one_apply]
      rw [hsub]
      dsimp only [U]
      rw [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₁),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₂)]
      simp [Matrix.fromBlocks_one]
    have hUnn : ∀ i j, 0 ≤ U i j := fun i j ↦ by
      cases i <;> cases j <;> simp [U, hinv₁, hinv₂]
    exact matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg
      ((convexWFA p W₁ W₂).totalMatrix_nonneg hnn) hprod hUnn
  have htail : ∀ (w : List α),
      (∀ q₁ : Q₁, (convexWFA p W₁ W₂).tail w (Sum.inl q₁) = W₁.tail w q₁) ∧
      (∀ q₂ : Q₂, (convexWFA p W₁ W₂).tail w (Sum.inr q₂) = W₂.tail w q₂) := fun w ↦ by
    induction w with
    | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | cons a w ih =>
      refine ⟨fun q₁ ↦ ?_, fun q₂ ↦ ?_⟩
      · rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, ih.1, ih.2]
        simp [convexWFA]
      · rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, ih.1, ih.2]
        simp [convexWFA]
  have hser : (convexWFA p W₁ W₂).series = convexComb p W₁.series W₂.series := by
    funext w
    rw [convexComb_apply]
    simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Fintype.sum_sum_type,
      (htail w).1, (htail w).2]
    simp only [convexWFA, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]
  exact ⟨hloc, hrad, hser⟩

private def prodWFA {Q₁ Q₂ : Type*} [Fintype Q₂] (W₁ : WFA α Q₁) (W₂ : WFA α Q₂) :
    WFA α (Q₁ ⊕ Q₂) where
  lam := Sum.elim W₁.lam (fun _ ↦ 0)
  mu a := Matrix.fromBlocks (W₁.mu a) (Matrix.vecMulVec W₁.gam (W₂.lam ᵥ* W₂.mu a)) 0 (W₂.mu a)
  gam := Sum.elim (fun _ ↦ 0) W₂.gam

private theorem prodWFA_spec [Fintype α] {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    {W₁ : WFA α Q₁} {W₂ : WFA α Q₂}
    (h₁ : W₁.IsNormalizedLocallyStochastic) (h₂ : W₂.IsNormalizedLocallyStochastic)
    (hr₁ : matrixSpectralRadius W₁.totalMatrix < 1)
    (hr₂ : matrixSpectralRadius W₂.totalMatrix < 1)
    (heps₂ : W₂.series [] = 0) :
    (prodWFA W₁ W₂).IsNormalizedLocallyStochastic ∧
    matrixSpectralRadius (prodWFA W₁ W₂).totalMatrix < 1 ∧
    (prodWFA W₁ W₂).series = cauchyProd W₁.series W₂.series := by
  classical
  rw [WFA.isNormalizedLocallyStochastic_iff, WFA.isLocallyStochastic_iff] at h₁ h₂
  have hW₁ := WFA.isNonneg_iff.mp h₁.1.1
  have hW₂ := WFA.isNonneg_iff.mp h₂.1.1
  have hdot₂ : W₂.lam ⬝ᵥ W₂.gam = 0 := heps₂
  have hsum₂ : ∑ a : α, ∑ q₂ : Q₂, (W₂.lam ᵥ* W₂.mu a) q₂ = 1 := by
    have hrew : ∑ a : α, ∑ q₂ : Q₂, (W₂.lam ᵥ* W₂.mu a) q₂ =
        ∑ p₂ : Q₂, W₂.lam p₂ * ∑ a : α, ∑ q₂ : Q₂, W₂.mu a p₂ q₂ := by
      simp only [vecMul, dotProduct]
      calc ∑ a : α, ∑ q₂ : Q₂, ∑ p₂ : Q₂, W₂.lam p₂ * W₂.mu a p₂ q₂
          = ∑ a : α, ∑ p₂ : Q₂, ∑ q₂ : Q₂, W₂.lam p₂ * W₂.mu a p₂ q₂ :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ p₂ : Q₂, ∑ a : α, ∑ q₂ : Q₂, W₂.lam p₂ * W₂.mu a p₂ q₂ := Finset.sum_comm
        _ = ∑ p₂ : Q₂, W₂.lam p₂ * ∑ a : α, ∑ q₂ : Q₂, W₂.mu a p₂ q₂ :=
            Finset.sum_congr rfl fun p₂ _ ↦ by simp_rw [← Finset.mul_sum]
    rw [hrew]
    have h1m : ∀ p₂ : Q₂, ∑ a : α, ∑ q₂ : Q₂, W₂.mu a p₂ q₂ = 1 - W₂.gam p₂ := fun p₂ ↦ by
      linarith [h₂.1.2 p₂]
    simp_rw [h1m, mul_sub, mul_one, Finset.sum_sub_distrib]
    change (∑ p₂ : Q₂, W₂.lam p₂) - W₂.lam ⬝ᵥ W₂.gam = 1
    rw [h₂.2, hdot₂, sub_zero]
  have hnn : (prodWFA W₁ W₂).IsNonneg := by
    rw [WFA.isNonneg_iff]
    refine ⟨fun q ↦ ?_, fun a i j ↦ ?_, fun q ↦ ?_⟩
    · cases q with
      | inl q₁ => exact hW₁.1 q₁
      | inr _ => exact le_rfl
    · cases i <;> cases j
      · exact hW₁.2.1 a _ _
      · dsimp [prodWFA, Matrix.vecMulVec, vecMul, dotProduct]
        exact mul_nonneg (hW₁.2.2 _)
          (Finset.sum_nonneg fun p₂ _ ↦ mul_nonneg (hW₂.1 p₂) (hW₂.2.1 a p₂ _))
      · simp [prodWFA]
      · exact hW₂.2.1 a _ _
    · cases q with
      | inl _ => exact le_rfl
      | inr q₂ => exact hW₂.2.2 q₂
  have hloc : (prodWFA W₁ W₂).IsNormalizedLocallyStochastic := by
    rw [WFA.isNormalizedLocallyStochastic_iff, WFA.isLocallyStochastic_iff]
    refine ⟨⟨hnn, fun q ↦ ?_⟩, ?_⟩
    · cases q with
      | inl q₁ =>
        have hs : ∑ a : α, ∑ r : Q₁ ⊕ Q₂, (prodWFA W₁ W₂).mu a (Sum.inl q₁) r =
            (∑ a : α, ∑ r₁ : Q₁, W₁.mu a q₁ r₁) +
              W₁.gam q₁ * ∑ a : α, ∑ r₂ : Q₂, (W₂.lam ᵥ* W₂.mu a) r₂ := by
          simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, prodWFA,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.vecMulVec_apply]
          congr 1
          simp_rw [← Finset.mul_sum]
        rw [hs, hsum₂, mul_one]
        simpa [prodWFA] using h₁.1.2 q₁
      | inr q₂ =>
        have hs : ∑ a : α, ∑ r : Q₁ ⊕ Q₂, (prodWFA W₁ W₂).mu a (Sum.inr q₂) r =
            ∑ a : α, ∑ r₂ : Q₂, W₂.mu a q₂ r₂ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Fintype.sum_sum_type, prodWFA]
        rw [hs]
        exact h₂.1.2 q₂
    · simp [Fintype.sum_sum_type, prodWFA, h₁.2]
  have hrad : matrixSpectralRadius (prodWFA W₁ W₂).totalMatrix < 1 := by
    have hM₁nn := W₁.totalMatrix_nonneg h₁.1.1
    have hM₂nn := W₂.totalMatrix_nonneg h₂.1.1
    obtain ⟨hdet₁, hinv₁⟩ := (matrixSpectralRadius_lt_one_iff_inv_nonneg hM₁nn).mp hr₁
    obtain ⟨hdet₂, hinv₂⟩ := (matrixSpectralRadius_lt_one_iff_inv_nonneg hM₂nn).mp hr₂
    let B : Matrix Q₁ Q₂ ℝ := Matrix.vecMulVec W₁.gam (W₂.lam ᵥ* W₂.totalMatrix)
    have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
      dsimp only [B, Matrix.vecMulVec_apply, vecMul, dotProduct]
      exact mul_nonneg (hW₁.2.2 i)
        (Finset.sum_nonneg fun p₂ _ ↦ mul_nonneg (hW₂.1 p₂) (hM₂nn p₂ j))
    have hMtot : (prodWFA W₁ W₂).totalMatrix =
        Matrix.fromBlocks W₁.totalMatrix B 0 W₂.totalMatrix := by
      ext i j
      rw [WFA.totalMatrix_apply]
      cases i <;> cases j
      · simp [WFA.totalMatrix_apply, prodWFA]
      · simp only [prodWFA, Matrix.fromBlocks_apply₁₂, Matrix.vecMulVec_apply, B,
          vecMul, dotProduct, WFA.totalMatrix_apply, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        rw [← Finset.mul_sum]
      · simp [prodWFA]
      · simp [WFA.totalMatrix_apply, prodWFA]
    let U₁ := (1 - W₁.totalMatrix)⁻¹
    let U₂ := (1 - W₂.totalMatrix)⁻¹
    let U : Matrix (Q₁ ⊕ Q₂) (Q₁ ⊕ Q₂) ℝ := Matrix.fromBlocks U₁ (U₁ * B * U₂) 0 U₂
    have h1U₁ : (1 - W₁.totalMatrix) * U₁ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₁)
    have h1U₂ : (1 - W₂.totalMatrix) * U₂ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₂)
    have hprod : (1 - (prodWFA W₁ W₂).totalMatrix) * U = 1 := by
      have hsub : 1 - (prodWFA W₁ W₂).totalMatrix =
          Matrix.fromBlocks (1 - W₁.totalMatrix) (-B) 0 (1 - W₂.totalMatrix) := by
        rw [hMtot]
        ext i j
        cases i <;> cases j <;> simp [Matrix.one_apply]
      rw [hsub]
      dsimp only [U]
      rw [Matrix.fromBlocks_multiply]
      have h12 : (1 - W₁.totalMatrix) * (U₁ * B * U₂) + (-B) * U₂ = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1U₁, Matrix.one_mul, Matrix.neg_mul,
          add_neg_cancel]
      rw [h1U₁, h1U₂, h12]
      simp [Matrix.fromBlocks_one]
    have hUnn : ∀ i j, 0 ≤ U i j := fun i j ↦ by
      cases i <;> cases j
      · exact hinv₁ _ _
      · dsimp only [U, Matrix.fromBlocks_apply₁₂]
        simp only [Matrix.mul_apply]
        exact Finset.sum_nonneg fun r₂ _ ↦ mul_nonneg
          (Finset.sum_nonneg fun r₁ _ ↦ mul_nonneg (hinv₁ _ r₁) (hBnn r₁ r₂)) (hinv₂ r₂ _)
      · simp [U]
      · exact hinv₂ _ _
    exact matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg
      ((prodWFA W₁ W₂).totalMatrix_nonneg hnn) hprod hUnn
  have htailR : ∀ (w : List α) (q₂ : Q₂), (prodWFA W₁ W₂).tail w (Sum.inr q₂) = W₂.tail w q₂ := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons a w ih =>
      intro q₂
      rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, ih]
      simp [prodWFA]
  have htailL : ∀ (w : List α) (q₁ : Q₁),
      (prodWFA W₁ W₂).tail w (Sum.inl q₁) =
        ∑ k ∈ Finset.range (w.length + 1), W₁.tail (w.take k) q₁ * W₂.series (w.drop k) := by
    intro w
    induction w with
    | nil =>
      intro q₁
      simp [Cslib.Automata.Weighted.Rep.tail, prodWFA, heps₂]
    | cons a w ih =>
      intro q₁
      rw [Cslib.Automata.Weighted.Rep.tail]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, htailR w, ih]
      simp only [prodWFA, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.vecMulVec_apply]
      have hterm1 : ∑ r₁ : Q₁, W₁.mu a q₁ r₁ *
            ∑ k ∈ Finset.range (w.length + 1), W₁.tail (w.take k) r₁ * W₂.series (w.drop k) =
          ∑ k ∈ Finset.range (w.length + 1),
            W₁.tail (a :: w.take k) q₁ * W₂.series (w.drop k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Cslib.Automata.Weighted.Rep.tail, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      have hterm2 : ∑ r₂ : Q₂, W₁.gam q₁ * (W₂.lam ᵥ* W₂.mu a) r₂ * W₂.tail w r₂ =
          W₁.tail [] q₁ * W₂.series (a :: w) := by
        have hdot : ∑ r₂ : Q₂, (W₂.lam ᵥ* W₂.mu a) r₂ * W₂.tail w r₂ = W₂.series (a :: w) := by
          change (W₂.lam ᵥ* W₂.mu a) ⬝ᵥ W₂.tail w = W₂.lam ⬝ᵥ (W₂.mu a *ᵥ W₂.tail w)
          rw [dotProduct_mulVec]
        calc ∑ r₂ : Q₂, W₁.gam q₁ * (W₂.lam ᵥ* W₂.mu a) r₂ * W₂.tail w r₂
            = W₁.gam q₁ * ∑ r₂ : Q₂, (W₂.lam ᵥ* W₂.mu a) r₂ * W₂.tail w r₂ := by
              simp_rw [mul_assoc, ← Finset.mul_sum]
          _ = W₁.tail [] q₁ * W₂.series (a :: w) := by rw [hdot]; rfl
      rw [hterm1, hterm2, List.length_cons]
      symm
      rw [Finset.sum_range_succ']
      simp [add_comm]
  have hser : (prodWFA W₁ W₂).series = cauchyProd W₁.series W₂.series := by
    funext w
    simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Fintype.sum_sum_type, htailL w]
    simp only [prodWFA, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
      cauchyProd_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm
  exact ⟨hloc, hrad, hser⟩

private def starWFA {Q : Type*} [Fintype Q] (p : ℝ) (W₁ : WFA α Q) : WFA α Q where
  lam := W₁.lam
  mu a := W₁.mu a + (1 - p) • Matrix.vecMulVec W₁.gam (W₁.lam ᵥ* W₁.mu a)
  gam := p • W₁.gam

private theorem starWFA_spec [Fintype α] {Q : Type*} [Fintype Q]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {W₁ : WFA α Q}
    (h₁ : W₁.IsNormalizedLocallyStochastic) (hr₁ : matrixSpectralRadius W₁.totalMatrix < 1)
    (heps₁ : W₁.series [] = 0) :
    (starWFA p W₁).IsNormalizedLocallyStochastic ∧
    matrixSpectralRadius (starWFA p W₁).totalMatrix < 1 ∧
    (starWFA p W₁).series = discountedStar p W₁.series := by
  classical
  have hloc₁ := (WFA.isNormalizedLocallyStochastic_iff.mp h₁).1
  have hlam₁ := (WFA.isNormalizedLocallyStochastic_iff.mp h₁).2
  have hW₁_nn := (WFA.isLocallyStochastic_iff.mp hloc₁).1
  have hW₁_row := (WFA.isLocallyStochastic_iff.mp hloc₁).2
  have hW₁ := WFA.isNonneg_iff.mp hW₁_nn
  have hdot₁ : W₁.lam ⬝ᵥ W₁.gam = 0 := heps₁
  have hsum₁ : ∑ a : α, ∑ q : Q, (W₁.lam ᵥ* W₁.mu a) q = 1 := by
    have hrew : ∑ a : α, ∑ q : Q, (W₁.lam ᵥ* W₁.mu a) q =
        ∑ r : Q, W₁.lam r * ∑ a : α, ∑ q : Q, W₁.mu a r q := by
      simp only [vecMul, dotProduct]
      calc ∑ a : α, ∑ q : Q, ∑ r : Q, W₁.lam r * W₁.mu a r q
          = ∑ a : α, ∑ r : Q, ∑ q : Q, W₁.lam r * W₁.mu a r q :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ r : Q, ∑ a : α, ∑ q : Q, W₁.lam r * W₁.mu a r q := Finset.sum_comm
        _ = ∑ r : Q, W₁.lam r * ∑ a : α, ∑ q : Q, W₁.mu a r q :=
            Finset.sum_congr rfl fun r _ ↦ by simp_rw [← Finset.mul_sum]
    rw [hrew]
    have h1m : ∀ r : Q, ∑ a : α, ∑ q : Q, W₁.mu a r q = 1 - W₁.gam r := fun r ↦ by
      linarith [hW₁_row r]
    simp_rw [h1m, mul_sub, mul_one, Finset.sum_sub_distrib]
    change (∑ r : Q, W₁.lam r) - W₁.lam ⬝ᵥ W₁.gam = 1
    rw [hlam₁, hdot₁, sub_zero]
  have hnn : (starWFA p W₁).IsNonneg := by
    rw [WFA.isNonneg_iff]
    refine ⟨hW₁.1, fun a i j ↦ ?_, fun q ↦ mul_nonneg hp.1.le (hW₁.2.2 q)⟩
    dsimp [starWFA, Matrix.vecMulVec, vecMul, dotProduct]
    exact add_nonneg (hW₁.2.1 a i j) (mul_nonneg (sub_nonneg.mpr hp.2.le)
      (mul_nonneg (hW₁.2.2 i) (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hW₁.1 r) (hW₁.2.1 a r j))))
  have hloc : (starWFA p W₁).IsNormalizedLocallyStochastic := by
    rw [WFA.isNormalizedLocallyStochastic_iff, WFA.isLocallyStochastic_iff]
    refine ⟨⟨hnn, fun q ↦ ?_⟩, hlam₁⟩
    have hs : ∑ a : α, ∑ r : Q, (starWFA p W₁).mu a q r =
        (∑ a : α, ∑ r : Q, W₁.mu a q r) +
          (1 - p) * W₁.gam q * ∑ a : α, ∑ r : Q, (W₁.lam ᵥ* W₁.mu a) r := by
      simp only [starWFA, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      simp_rw [← mul_assoc, ← Finset.mul_sum]
    rw [hs, hsum₁, mul_one]
    change (∑ a : α, ∑ r : Q, W₁.mu a q r) + (1 - p) * W₁.gam q + p * W₁.gam q = 1
    linarith [hW₁_row q]
  have hrad : matrixSpectralRadius (starWFA p W₁).totalMatrix < 1 := by
    have hM₁nn := W₁.totalMatrix_nonneg hW₁_nn
    obtain ⟨hdet₁, hinv₁⟩ := (matrixSpectralRadius_lt_one_iff_inv_nonneg hM₁nn).mp hr₁
    let U₁ : Matrix Q Q ℝ := (1 - W₁.totalMatrix)⁻¹
    have h1U₁ : (1 - W₁.totalMatrix) * U₁ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet₁)
    let v : Q → ℝ := W₁.lam ᵥ* W₁.totalMatrix
    have hv_nn : ∀ q, 0 ≤ v q := fun q ↦
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hW₁.1 r) (hM₁nn r q)
    let ones : Q → ℝ := fun _ ↦ (1 : ℝ)
    have h1M₁_one : (1 - W₁.totalMatrix) *ᵥ ones = W₁.gam := by
      rw [sub_mulVec, one_mulVec]
      ext q
      simp only [Pi.sub_apply, mulVec, dotProduct, ones, mul_one]
      have hrow : ∑ r : Q, W₁.totalMatrix q r = ∑ a : α, ∑ r : Q, W₁.mu a q r := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ W₁.totalMatrix_apply q r
      rw [hrow]; linarith [hW₁_row q]
    have hv1 : v ⬝ᵥ ones = 1 := by
      dsimp only [v]
      rw [← dotProduct_mulVec]
      have hM1 : W₁.totalMatrix *ᵥ ones = fun q ↦ 1 - W₁.gam q := by
        ext q
        have hq := congr_fun h1M₁_one q
        simp only [sub_mulVec, one_mulVec, Pi.sub_apply, ones] at hq
        linarith
      rw [hM1]
      simp only [dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib]
      change (∑ q : Q, W₁.lam q) - W₁.lam ⬝ᵥ W₁.gam = 1
      rw [hlam₁, hdot₁, sub_zero]
    have hMtot : (starWFA p W₁).totalMatrix =
        W₁.totalMatrix + (1 - p) • Matrix.vecMulVec W₁.gam v := by
      ext i j
      rw [WFA.totalMatrix_apply]
      simp only [starWFA, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, Finset.sum_add_distrib, WFA.totalMatrix_apply, v, vecMul, dotProduct]
      congr 1
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_sum]
    let U : Matrix Q Q ℝ := U₁ + ((1 - p) / p) • Matrix.vecMulVec ones (v ᵥ* U₁)
    have hUnn : ∀ i j, 0 ≤ U i j := fun i j ↦ by
      dsimp only [U]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, ones,
        one_mul]
      refine add_nonneg (hinv₁ i j) (mul_nonneg (div_nonneg (sub_nonneg.mpr hp.2.le) hp.1.le) ?_)
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hv_nn r) (hinv₁ r j)
    have hprod : (1 - (starWFA p W₁).totalMatrix) * U = 1 := by
      ext i j
      have hsub : 1 - (starWFA p W₁).totalMatrix =
          (1 - W₁.totalMatrix) - (1 - p) • Matrix.vecMulVec W₁.gam v := by
        rw [hMtot]; abel
      rw [hsub]
      dsimp only [U]
      rw [sub_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, h1U₁]
      have hterm1 : ((1 - W₁.totalMatrix) * Matrix.vecMulVec ones (v ᵥ* U₁)) i j =
          W₁.gam i * (v ᵥ* U₁) j := by
        rw [Matrix.mul_apply]
        simp only [Matrix.vecMulVec_apply, ← mul_assoc]
        rw [← Finset.sum_mul]
        have hq := congr_fun h1M₁_one i
        simp only [mulVec, dotProduct] at hq
        rw [hq]
      have hterm2 : (Matrix.vecMulVec W₁.gam v * U₁) i j = W₁.gam i * (v ᵥ* U₁) j := by
        rw [Matrix.mul_apply]
        simp only [Matrix.vecMulVec_apply, vecMul, dotProduct, mul_assoc, ← Finset.mul_sum]
      have hterm3 : (Matrix.vecMulVec W₁.gam v * Matrix.vecMulVec ones (v ᵥ* U₁)) i j =
          W₁.gam i * (v ᵥ* U₁) j := by
        rw [Matrix.mul_apply]
        simp only [Matrix.vecMulVec_apply]
        have hsum : ∑ r : Q, W₁.gam i * v r * (ones r * (v ᵥ* U₁) j) =
            W₁.gam i * (v ⬝ᵥ ones) * (v ᵥ* U₁) j := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsum, hv1, mul_one]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hterm1, hterm2, hterm3]
      have hpne : p ≠ 0 := hp.1.ne'
      field_simp [hpne]
      ring
    exact matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg
      ((starWFA p W₁).totalMatrix_nonneg hnn) hprod hUnn
  have htail : ∀ (w : List α) (q : Q),
      (starWFA p W₁).tail w q = p * W₁.tail w q +
        (1 - p) * ∑ k ∈ Finset.range (w.length + 1),
          W₁.tail (w.take k) q * discountedStar p W₁.series (w.drop k) := by
    intro w
    induction w with
    | nil =>
      intro q
      simp [Cslib.Automata.Weighted.Rep.tail, starWFA]
    | cons a w ih =>
      intro q
      have hconv : (W₁.lam ᵥ* W₁.mu a) ⬝ᵥ (starWFA p W₁).tail w =
          discountedStar p W₁.series (a :: w) := by
        rw [← dotProduct_mulVec]
        simp only [dotProduct, mulVec, ih]
        have hstep : ∑ r : Q, W₁.lam r * ∑ r' : Q, W₁.mu a r r' *
              (p * W₁.tail w r' + (1 - p) * ∑ k ∈ Finset.range (w.length + 1),
                W₁.tail (w.take k) r' * discountedStar p W₁.series (w.drop k)) =
            p * W₁.series (a :: w) + (1 - p) * ∑ k ∈ Finset.range (w.length + 1),
              W₁.series (a :: w.take k) * discountedStar p W₁.series (w.drop k) := by
          have h1 : ∀ r : Q, ∑ r' : Q, W₁.mu a r r' *
                (p * W₁.tail w r' + (1 - p) * ∑ k ∈ Finset.range (w.length + 1),
                  W₁.tail (w.take k) r' * discountedStar p W₁.series (w.drop k)) =
              p * W₁.tail (a :: w) r + (1 - p) * ∑ k ∈ Finset.range (w.length + 1),
                W₁.tail (a :: w.take k) r * discountedStar p W₁.series (w.drop k) := fun r ↦ by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · simp only [Cslib.Automata.Weighted.Rep.tail, mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r' _ ↦ by ring
            · simp_rw [← mul_assoc, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Cslib.Automata.Weighted.Rep.tail, mulVec, dotProduct, Finset.mul_sum,
                Finset.sum_mul]
              refine Finset.sum_congr rfl fun r' _ ↦ by ring
          simp_rw [h1, mul_add, Finset.sum_add_distrib]
          congr 1
          · simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          · simp_rw [← mul_assoc, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hstep, discountedStar_renewal p heps₁ (a :: w)]
        congr 2
        rw [cauchyProd_apply, List.length_cons]
        symm
        rw [Finset.sum_range_succ']
        simp [heps₁]
      rw [Cslib.Automata.Weighted.Rep.tail]
      have hmu_eq : ∀ r : Q, (starWFA p W₁).mu a q r =
          W₁.mu a q r + (1 - p) * (W₁.gam q * (W₁.lam ᵥ* W₁.mu a) r) := fun _ ↦ rfl
      simp only [mulVec, dotProduct]
      simp_rw [hmu_eq, add_mul, Finset.sum_add_distrib]
      have hterm1 : ∑ r : Q, W₁.mu a q r * (starWFA p W₁).tail w r =
          p * W₁.tail (a :: w) q + (1 - p) * ∑ k ∈ Finset.range (w.length + 1),
            W₁.tail (a :: w.take k) q * discountedStar p W₁.series (w.drop k) := by
        simp_rw [ih, mul_add, Finset.sum_add_distrib]
        congr 1
        · simp only [Cslib.Automata.Weighted.Rep.tail, mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        · simp_rw [← mul_assoc, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Cslib.Automata.Weighted.Rep.tail, mulVec, dotProduct, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hterm2 : ∑ r : Q, (1 - p) * (W₁.gam q * (W₁.lam ᵥ* W₁.mu a) r) *
            (starWFA p W₁).tail w r =
          (1 - p) * (W₁.tail [] q * discountedStar p W₁.series (a :: w)) := by
        calc ∑ r : Q, (1 - p) * (W₁.gam q * (W₁.lam ᵥ* W₁.mu a) r) * (starWFA p W₁).tail w r
            = (1 - p) * (W₁.gam q * ((W₁.lam ᵥ* W₁.mu a) ⬝ᵥ (starWFA p W₁).tail w)) := by
              simp only [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = (1 - p) * (W₁.tail [] q * discountedStar p W₁.series (a :: w)) := by
              rw [hconv]; rfl
      rw [hterm1, hterm2, add_assoc, ← mul_add, List.length_cons]
      congr 2
      symm
      rw [Finset.sum_range_succ']
      simp [add_comm]
  have hser : (starWFA p W₁).series = discountedStar p W₁.series := by
    funext w
    rw [discountedStar_renewal p heps₁ w]
    simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, htail w]
    simp only [starWFA, mul_add, Finset.sum_add_distrib, cauchyProd_apply]
    congr 1
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    · simp_rw [← mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
  exact ⟨hloc, hrad, hser⟩

/-- **Lemma `lemma: SRE-to-automata`** (`main.tex:690-725`): every Stochastic Regular Expression
`r : SRE α` is realized by a finite-state normalized locally stochastic WFA whose combined
transition matrix has spectral radius strictly less than `1`. -/
theorem sre_to_automaton [Fintype α] (r : SRE α) :
    ∃ (n : ℕ) (W : WFA α (Fin n)),
      W.IsNormalizedLocallyStochastic ∧ matrixSpectralRadius W.totalMatrix < 1 ∧
      W.series = r.semantics := by
  classical
  induction r with
  | atom σ =>
    obtain ⟨hloc, hrad, hser⟩ := atomWFA_spec σ
    exact ⟨2, atomWFA σ, hloc, hrad, hser.trans (SRE.semantics_atom σ).symm⟩
  | convex p hp r₁ r₂ ih₁ ih₂ =>
    obtain ⟨n₁, W₁, hloc₁, hrad₁, hser₁⟩ := ih₁
    obtain ⟨n₂, W₂, hloc₂, hrad₂, hser₂⟩ := ih₂
    obtain ⟨hloc, hrad, hser⟩ := convexWFA_spec hp hloc₁ hloc₂ hrad₁ hrad₂
    let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
    have hnn := (WFA.isLocallyStochastic_iff.mp (WFA.isNormalizedLocallyStochastic_iff.mp hloc).1).1
    refine ⟨n₁ + n₂, (convexWFA p W₁ W₂).reindex e,
      isNormalizedLocallyStochastic_reindex hloc e,
      spectralRadius_lt_one_reindex hnn hrad e, ?_⟩
    rw [funext ((convexWFA p W₁ W₂).reindex_series e), hser, hser₁, hser₂, SRE.semantics_convex]
  | prod r₁ r₂ ih₁ ih₂ =>
    obtain ⟨n₁, W₁, hloc₁, hrad₁, hser₁⟩ := ih₁
    obtain ⟨n₂, W₂, hloc₂, hrad₂, hser₂⟩ := ih₂
    have heps₂ : W₂.series [] = 0 := by rw [hser₂]; exact r₂.semantics_nil
    obtain ⟨hloc, hrad, hser⟩ := prodWFA_spec hloc₁ hloc₂ hrad₁ hrad₂ heps₂
    let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
    have hnn := (WFA.isLocallyStochastic_iff.mp (WFA.isNormalizedLocallyStochastic_iff.mp hloc).1).1
    refine ⟨n₁ + n₂, (prodWFA W₁ W₂).reindex e,
      isNormalizedLocallyStochastic_reindex hloc e,
      spectralRadius_lt_one_reindex hnn hrad e, ?_⟩
    rw [funext ((prodWFA W₁ W₂).reindex_series e), hser, hser₁, hser₂, SRE.semantics_prod]
  | star p hp r₁ ih₁ =>
    obtain ⟨n₁, W₁, hloc₁, hrad₁, hser₁⟩ := ih₁
    have heps₁ : W₁.series [] = 0 := by rw [hser₁]; exact r₁.semantics_nil
    obtain ⟨hloc, hrad, hser⟩ := starWFA_spec hp hloc₁ hrad₁ heps₁
    refine ⟨n₁, starWFA p W₁, hloc, hrad, ?_⟩
    rw [hser, hser₁, SRE.semantics_star]

end SREToAutomata


end Papers.arxiv_2510_19276
