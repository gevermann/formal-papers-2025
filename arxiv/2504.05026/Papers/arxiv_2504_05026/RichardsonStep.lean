module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.Expressivity
public import Papers.arxiv_2504_05026.ProjectedRichardson

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Step Projected Richardson CNN State Map

This module formalizes the 9-channel Projected Richardson state step and its fixed-parameter-count
CNN approximation used in the proof of `Theorem \ref{theorem: CNN for richardson}` (`main.tex`
Appendix A) of Martin Eigel, Cosmas Heiß, and Janina E. Schütte, *Multi-level Neural Networks for
high-dimensional parametric obstacle problems* (`arXiv:2504.05026v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `initTriangleLiftLayer` and `eval_initTriangleLiftLayer`: `3 × 3` zero-padded initialization
  layer lifting `(u, κ, f, φ) : GridTensor 4 n n` to the 9-channel state
  `(u, υ₀(κ), …, υ₅(κ), f, φ) : GridTensor 9 n n` (`333` parameters), preserving hypercube bounds
  `inBox M`.
* `richStateStep`, `continuous_richStateStep`, `inBox_richStateStep`, and
  `richStateStep_iter_eq_projectedRichardson`: exact 9-channel state transition whose channel `0`
  reproduces `projectedRichardsonStep (uniformP1StiffnessMatrix κ) ...`.
* `exists_cnn_approx_richStateStep`: single-step CNN approximation with constant parameter count
  `C_step` independent of `ω, M, δ, n`.
-/

public section

open Matrix

namespace Papers.arxiv_2504_05026

/-! ### 1. Initialization Layer and 9-Channel Richardson State Transition -/

section RichStateConstruction

private lemma abs_max_le_max_abs (a b M₁ M₂ : ℝ) (ha : |a| ≤ M₁) (hb : |b| ≤ M₂) :
    |max a b| ≤ max M₁ M₂ := by
  rw [abs_le]
  rw [abs_le] at ha hb
  refine ⟨le_max_iff.mpr (Or.inl (le_trans (neg_le_neg (le_max_left M₁ M₂)) ha.1)),
    max_le (ha.2.trans (le_max_left M₁ M₂)) (hb.2.trans (le_max_right M₁ M₂))⟩

private lemma concat9_zero {n : ℕ} (u : GridTensor 1 n n) (υ : GridTensor 6 n n)
    (f φ : GridTensor 1 n n) (i j : Fin n) :
    (u.concat (υ.concat (f.concat φ))) (0 : Fin 9) i j = u 0 i j := by
  change (u.concat (υ.concat (f.concat φ))) (Fin.castAdd (6 + (1 + 1)) (0 : Fin 1)) i j = u 0 i j
  exact u.concat_inl _ 0 i j

private lemma concat9_mid {n : ℕ} (u : GridTensor 1 n n) (υ : GridTensor 6 n n)
    (f φ : GridTensor 1 n n) (k : Fin 6) (i j : Fin n) :
    (u.concat (υ.concat (f.concat φ))) ⟨k.1 + 1, by omega⟩ i j = υ k i j := by
  have h1 : (⟨k.1 + 1, by omega⟩ : Fin 9) = Fin.natAdd 1 (Fin.castAdd (1 + 1) k) := by
    ext; simp [Fin.natAdd]; omega
  rw [h1, u.concat_inr, υ.concat_inl]

private lemma concat9_seven {n : ℕ} (u : GridTensor 1 n n) (υ : GridTensor 6 n n)
    (f φ : GridTensor 1 n n) (i j : Fin n) :
    (u.concat (υ.concat (f.concat φ))) (7 : Fin 9) i j = f 0 i j := by
  have h1 : (7 : Fin 9) = Fin.natAdd 1 (Fin.natAdd 6 (Fin.castAdd 1 (0 : Fin 1))) := by decide
  rw [h1, u.concat_inr, υ.concat_inr, f.concat_inl]

private lemma concat9_eight {n : ℕ} (u : GridTensor 1 n n) (υ : GridTensor 6 n n)
    (f φ : GridTensor 1 n n) (i j : Fin n) :
    (u.concat (υ.concat (f.concat φ))) (8 : Fin 9) i j = φ 0 i j := by
  have h1 : (8 : Fin 9) = Fin.natAdd 1 (Fin.natAdd 6 (Fin.natAdd 1 (0 : Fin 1))) := by decide
  rw [h1, u.concat_inr, υ.concat_inr, f.concat_inr]

/-- `3 × 3` zero-padded initialization layer lifting `(u, κ, f, φ) : GridTensor 4 n n`
to the 9-channel Richardson state `(u, υ₀(κ), …, υ₅(κ), f, φ) : GridTensor 9 n n`. -/
noncomputable def initTriangleLiftLayer : Conv2DLayer 4 9 3 3 1 1 where
  weight co ci kh kw :=
    if co.1 = 0 then (if ci.1 = 0 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0)
    else if h6 : co.1 ≤ 6 then
      (if ci.1 = 1 then triangleIntegralKernel.weight ⟨co.1 - 1, by have := co.2; omega⟩ 0 kh kw
        else 0)
    else if co.1 = 7 then (if ci.1 = 2 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0)
    else (if ci.1 = 3 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0)
  bias _ := 0

/-- Exact parameter count `333` of `initTriangleLiftLayer`. -/
theorem initTriangleLiftLayer_paramCount :
    initTriangleLiftLayer.paramCount = 333 := by
  simp [Conv2DLayer.paramCount_eq]

private lemma initTriangleLiftLayer_tri_sum {n : ℕ} (x : GridTensor 4 n n)
    (co : Fin 9) (h1 : 1 ≤ co.1) (h6 : co.1 ≤ 6) (i j : Fin n) :
    (∑ ci : Fin 4, ∑ kh : Fin 3, ∑ kw : Fin 3,
      initTriangleLiftLayer.weight co ci kh kw *
        Conv2DLayer.samplePadded 1 1 x ci i.1 kh.1 j.1 kw.1) =
      triangleIntegrals (fun _ a b ↦ x 1 a b) ⟨co.1 - 1, by omega⟩ i j := by
  have hw_eq : ∀ (ci : Fin 4) (kh kw : Fin 3),
      initTriangleLiftLayer.weight co ci kh kw =
        if ci.1 = 1 then triangleIntegralKernel.weight ⟨co.1 - 1, by omega⟩ 0 kh kw else 0 := by
    intro ci kh kw
    simp only [initTriangleLiftLayer, show co.1 ≠ 0 by omega, h6, ↓reduceIte, ↓reduceDIte]
  simp_rw [hw_eq]
  rw [Finset.sum_eq_single (1 : Fin 4)]
  · simp only [Fin.val_one, ↓reduceIte]
    have hbias : triangleIntegralKernel.bias ⟨co.1 - 1, by omega⟩ = 0 := rfl
    rw [triangleIntegrals_def, Conv2DLayer.eval_apply, hbias, zero_add, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun kh _ ↦ Finset.sum_congr rfl fun kw _ ↦ ?_
    rfl
  · intro b _ hne
    have hne' : b.1 ≠ 1 := fun h1' ↦ hne (Fin.ext h1')
    simp [hne']
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma initTriangleLiftLayer_point_sum {n : ℕ} (x : GridTensor 4 n n)
    (co : Fin 9) (ci₀ : Fin 4)
    (hspec : ∀ ci kh kw, initTriangleLiftLayer.weight co ci kh kw =
      if ci.1 = ci₀.1 ∧ kh.1 = 1 ∧ kw.1 = 1 then 1 else 0) (i j : Fin n) :
    (∑ ci : Fin 4, ∑ kh : Fin 3, ∑ kw : Fin 3,
      initTriangleLiftLayer.weight co ci kh kw *
        Conv2DLayer.samplePadded 1 1 x ci i.1 kh.1 j.1 kw.1) =
      x ci₀ i j := by
  simp_rw [hspec]
  rw [Finset.sum_eq_single ci₀, Finset.sum_eq_single (1 : Fin 3),
    Finset.sum_eq_single (1 : Fin 3)]
  · simp [Conv2DLayer.samplePadded_center]
  · intro kw _ hne; have : kw.1 ≠ 1 := fun h ↦ hne (Fin.ext h); simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro kh _ hne; have : kh.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
    exact Finset.sum_eq_zero fun kw _ ↦ by simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro ci _ hne; have : ci.1 ≠ ci₀.1 := fun h ↦ hne (Fin.ext h)
    exact Finset.sum_eq_zero fun kh _ ↦ Finset.sum_eq_zero fun kw _ ↦ by simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Exact output of `initTriangleLiftLayer` on `stack4 u κ f φ`. -/
theorem eval_initTriangleLiftLayer {n : ℕ} (u κ f φ : GridTensor 1 n n) :
    initTriangleLiftLayer.eval (hOut := n) (wOut := n) (stack4 u κ f φ) =
      u.concat ((triangleIntegrals κ).concat (f.concat φ)) := by
  ext co i j
  rw [Conv2DLayer.eval_apply]
  have hbias : initTriangleLiftLayer.bias co = 0 := rfl
  rw [hbias, zero_add]
  have htri_in (k : Fin 6) (h1 : 1 ≤ co.1) (h6 : co.1 ≤ 6) (hk : k.1 = co.1 - 1) :
      (∑ ci : Fin 4, ∑ kh : Fin 3, ∑ kw : Fin 3,
        initTriangleLiftLayer.weight co ci kh kw *
          Conv2DLayer.samplePadded 1 1 (stack4 u κ f φ) ci i.1 kh.1 j.1 kw.1) =
        triangleIntegrals κ k i j := by
    rw [initTriangleLiftLayer_tri_sum (stack4 u κ f φ) co h1 h6 i j]
    have hkeq : (⟨co.1 - 1, by omega⟩ : Fin 6) = k := Fin.ext hk.symm
    have hkap : (fun (_ : Fin 1) a b ↦ stack4 u κ f φ 1 a b) = κ := by
      ext c a b
      have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      exact stack4_apply u κ f φ 1 a b
    rw [hkeq, hkap]
  fin_cases co <;> dsimp only
  · exact (initTriangleLiftLayer_point_sum _ _ 0 (fun _ _ _ ↦ rfl) i j).trans
      ((stack4_apply u κ f φ 0 i j).trans (concat9_zero u (triangleIntegrals κ) f φ i j).symm)
  · exact (htri_in 0 (by decide) (by decide) rfl).trans
      (concat9_mid u (triangleIntegrals κ) f φ 0 i j).symm
  · exact (htri_in 1 (by decide) (by decide) rfl).trans
      (concat9_mid u (triangleIntegrals κ) f φ 1 i j).symm
  · exact (htri_in 2 (by decide) (by decide) rfl).trans
      (concat9_mid u (triangleIntegrals κ) f φ 2 i j).symm
  · exact (htri_in 3 (by decide) (by decide) rfl).trans
      (concat9_mid u (triangleIntegrals κ) f φ 3 i j).symm
  · exact (htri_in 4 (by decide) (by decide) rfl).trans
      (concat9_mid u (triangleIntegrals κ) f φ 4 i j).symm
  · exact (htri_in 5 (by decide) (by decide) rfl).trans
      (concat9_mid u (triangleIntegrals κ) f φ 5 i j).symm
  · exact (initTriangleLiftLayer_point_sum _ _ 2 (fun _ _ _ ↦ rfl) i j).trans
      ((stack4_apply u κ f φ 2 i j).trans (concat9_seven u (triangleIntegrals κ) f φ i j).symm)
  · exact (initTriangleLiftLayer_point_sum _ _ 3 (fun _ _ _ ↦ rfl) i j).trans
      ((stack4_apply u κ f φ 3 i j).trans (concat9_eight u (triangleIntegrals κ) f φ i j).symm)

/-- `initTriangleLiftLayer.eval` preserves compact hypercube membership `inBox M`. -/
theorem inBox_eval_initTriangleLiftLayer {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {x : GridTensor 4 n n} (hx : x.inBox M) :
    (initTriangleLiftLayer.eval (hOut := n) (wOut := n) x).inBox M := by
  intro co i j
  rw [Conv2DLayer.eval_apply]
  have hbias : initTriangleLiftLayer.bias co = 0 := rfl
  rw [hbias, zero_add]
  have htri_in (h1 : 1 ≤ co.1) (h6 : co.1 ≤ 6) :
      |∑ ci : Fin 4, ∑ kh : Fin 3, ∑ kw : Fin 3,
        initTriangleLiftLayer.weight co ci kh kw *
          Conv2DLayer.samplePadded 1 1 x ci i.1 kh.1 j.1 kw.1| ≤ M := by
    rw [initTriangleLiftLayer_tri_sum x co h1 h6 i j]
    exact inBox_triangleIntegrals hM (fun _ a b ↦ hx 1 a b) ⟨co.1 - 1, by omega⟩ i j
  fin_cases co <;> dsimp only
  · rw [initTriangleLiftLayer_point_sum x _ 0 (fun _ _ _ ↦ rfl) i j]
    exact hx 0 i j
  · exact htri_in (by decide) (by decide)
  · exact htri_in (by decide) (by decide)
  · exact htri_in (by decide) (by decide)
  · exact htri_in (by decide) (by decide)
  · exact htri_in (by decide) (by decide)
  · exact htri_in (by decide) (by decide)
  · rw [initTriangleLiftLayer_point_sum x _ 2 (fun _ _ _ ↦ rfl) i j]
    exact hx 2 i j
  · rw [initTriangleLiftLayer_point_sum x _ 3 (fun _ _ _ ↦ rfl) i j]
    exact hx 3 i j

/-- Exact 9-channel Projected Richardson step map on `(u, υ₀, …, υ₅, f, φ)`. -/
noncomputable def richStateStep {n : ℕ} (ω : ℝ) (s : GridTensor 9 n n) : GridTensor 9 n n :=
  let w : GridTensor 7 n n := fun c i j ↦ s ⟨c.1, by omega⟩ i j
  let Au := bilinearStiffnessOp w
  fun c i j ↦
    if c.1 = 0 then max (s 0 i j + ω * (s 7 i j - Au 0 i j)) (s 8 i j)
    else s c i j

/-- Definitional unfolding of `richStateStep`. -/
theorem richStateStep_def {n : ℕ} (ω : ℝ) (s : GridTensor 9 n n) :
    richStateStep ω s = fun c i j ↦
      if c.1 = 0 then max (s 0 i j + ω * (s 7 i j -
        bilinearStiffnessOp (fun k p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j)) (s 8 i j)
      else s c i j := by
  rfl

/-- Continuity of `richStateStep ω` on `GridTensor 9 n n`. -/
theorem continuous_richStateStep {n : ℕ} (ω : ℝ) :
    Continuous (richStateStep (n := n) ω) := by
  refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hs : ∀ k : Fin 9, Continuous fun s : GridTensor 9 n n ↦ s k i j :=
    fun k ↦ (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))
  have hsub : Continuous fun s : GridTensor 9 n n ↦
      (fun (k : Fin 7) (p q : Fin n) ↦ s ⟨k.1, by omega⟩ p q) :=
    continuous_pi fun k ↦ continuous_pi fun p ↦ continuous_pi fun q ↦
      (continuous_apply q).comp
        ((continuous_apply p).comp (continuous_apply (⟨k.1, by omega⟩ : Fin 9)))
  have heval0 : Continuous fun g : GridTensor 1 n n ↦ g 0 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (0 : Fin 1)))
  have hAu : Continuous fun s : GridTensor 9 n n ↦
      bilinearStiffnessOp (n := n) (fun k p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j :=
    heval0.comp ((continuous_bilinearStiffnessOp (n := n)).comp hsub)
  dsimp only [richStateStep]
  split_ifs
  · exact ((hs 0).add (continuous_const.mul ((hs 7).sub hAu))).max (hs 8)
  · exact hs c

/-- Iteration of `richStateStep` on `u₀.concat ((triangleIntegrals κ).concat (f.concat φ))`
reproduces `projectedRichardsonStep (uniformP1StiffnessMatrix κ) ...` in channel `0`. -/
theorem richStateStep_iter_eq_projectedRichardson {n : ℕ} (ω : ℝ)
    (u₀ κ f φ : GridTensor 1 n n) (m : ℕ) :
    let s₀ := u₀.concat ((triangleIntegrals κ).concat (f.concat φ))
    let A := uniformP1StiffnessMatrix κ
    let r := (richStateStep ω)^[m] s₀
    (∀ i j : Fin n, r 0 i j =
      ((fun v ↦ projectedRichardsonStep A (gridToVec f) (gridToVec φ) ω v)^[m]
        (gridToVec u₀)) (finProdFinEquiv (i, j))) ∧
    (∀ k : Fin 6, ∀ i j : Fin n, r ⟨k.1 + 1, by omega⟩ i j = triangleIntegrals κ k i j) ∧
    (∀ i j : Fin n, r 7 i j = f 0 i j) ∧
    (∀ i j : Fin n, r 8 i j = φ 0 i j) := by
  intro s₀ A
  induction m with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun k i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · refine (concat9_zero u₀ (triangleIntegrals κ) f φ i j).trans ?_
      simp only [Function.iterate_zero, id_eq, gridToVec_apply, Equiv.symm_apply_apply]
    · exact concat9_mid u₀ (triangleIntegrals κ) f φ k i j
    · exact concat9_seven u₀ (triangleIntegrals κ) f φ i j
    · exact concat9_eight u₀ (triangleIntegrals κ) f φ i j
  | succ k ih =>
    obtain ⟨ih0, ih_tri, ih7, ih8⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set rk := (richStateStep ω)^[k] s₀
    set vk := (fun v ↦ projectedRichardsonStep A (gridToVec f) (gridToVec φ) ω v)^[k]
      (gridToVec u₀)
    have hwk : (fun (c : Fin 7) (p q : Fin n) ↦ rk ⟨c.1, by omega⟩ p q) =
        (vecToGrid vk).concat (triangleIntegrals κ) := by
      ext c p q
      fin_cases c
      · exact (ih0 p q).trans ((vecToGrid_apply vk 0 p q).trans
          ((vecToGrid vk).concat_inl _ 0 p q).symm)
      · exact (ih_tri 0 p q).trans ((vecToGrid vk).concat_inr _ 0 p q).symm
      · exact (ih_tri 1 p q).trans ((vecToGrid vk).concat_inr _ 1 p q).symm
      · exact (ih_tri 2 p q).trans ((vecToGrid vk).concat_inr _ 2 p q).symm
      · exact (ih_tri 3 p q).trans ((vecToGrid vk).concat_inr _ 3 p q).symm
      · exact (ih_tri 4 p q).trans ((vecToGrid vk).concat_inr _ 4 p q).symm
      · exact (ih_tri 5 p q).trans ((vecToGrid vk).concat_inr _ 5 p q).symm
    have hAu : ∀ i j : Fin n,
        bilinearStiffnessOp (fun (c : Fin 7) (p q : Fin n) ↦ rk ⟨c.1, by omega⟩ p q) 0 i j =
          (A *ᵥ vk) (finProdFinEquiv (i, j)) := by
      intro i j
      rw [hwk, ← isUniformP1Stiffness_uniformP1StiffnessMatrix κ (vecToGrid vk),
        gridToVec_vecToGrid, vecToGrid_apply]
    refine ⟨fun i j ↦ ?_, fun c i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [richStateStep]
      simp only [Fin.val_zero, ↓reduceIte, projectedRichardsonStep_apply, hAu i j, ih0 i j,
        ih7 i j, ih8 i j, gridToVec_apply, Equiv.symm_apply_apply]
    · have hne0 : (⟨c.1 + 1, by omega⟩ : Fin 9).1 ≠ 0 := by simp
      simp only [richStateStep, hne0, ↓reduceIte]
      exact ih_tri c i j
    · simp only [richStateStep]
      exact ih7 i j
    · simp only [richStateStep]
      exact ih8 i j

/-- Single-step radius bound for `richStateStep ω`: maps `inBox M` to
`inBox ((1 + ω + 8 * ω * M) * M)`. -/
theorem inBox_richStateStep {n : ℕ} {ω M : ℝ} (hω : 0 < ω) (hM : 0 < M)
    (s : GridTensor 9 n n) (hs : s.inBox M) :
    (richStateStep ω s).inBox ((1 + ω + 8 * ω * M) * M) := by
  have h1 : 1 ≤ 1 + ω + 8 * ω * M := by nlinarith
  have hw : GridTensor.inBox M (fun (c : Fin 7) (p q : Fin n) ↦ s ⟨c.1, by omega⟩ p q) :=
    fun c p q ↦ hs ⟨c.1, by omega⟩ p q
  have hAu := inBox_bilinearStiffnessOp hM.le hw 0
  intro c i j
  dsimp only [richStateStep]
  by_cases hc0 : c.1 = 0
  · simp only [hc0, ↓reduceIte]
    have hAij : |bilinearStiffnessOp (fun c p q ↦ s ⟨c.1, by omega⟩ p q) 0 i j| ≤ 8 * M ^ 2 :=
      hAu i j
    have hs0 : |s 0 i j| ≤ M := hs 0 i j
    have hs7 : |s 7 i j| ≤ M := hs 7 i j
    have hs8 : |s 8 i j| ≤ M := hs 8 i j
    have hlin : |s 0 i j + ω * (s 7 i j -
        bilinearStiffnessOp (fun c p q ↦ s ⟨c.1, by omega⟩ p q) 0 i j)| ≤
        (1 + ω + 8 * ω * M) * M := by
      calc
        |s 0 i j + ω * (s 7 i j -
            bilinearStiffnessOp (fun c p q ↦ s ⟨c.1, by omega⟩ p q) 0 i j)|
          ≤ |s 0 i j| + |ω * (s 7 i j -
              bilinearStiffnessOp (fun c p q ↦ s ⟨c.1, by omega⟩ p q) 0 i j)| := abs_add_le _ _
        _ = |s 0 i j| + ω * |s 7 i j -
              bilinearStiffnessOp (fun c p q ↦ s ⟨c.1, by omega⟩ p q) 0 i j| := by
              rw [abs_mul, abs_of_pos hω]
        _ ≤ |s 0 i j| + ω * (|s 7 i j| +
              |bilinearStiffnessOp (fun c p q ↦ s ⟨c.1, by omega⟩ p q) 0 i j|) := by
              gcongr; exact abs_sub _ _
        _ ≤ M + ω * (M + 8 * M ^ 2) := by gcongr
        _ = (1 + ω + 8 * ω * M) * M := by ring
    exact (abs_max_le_max_abs _ _ ((1 + ω + 8 * ω * M) * M) M hlin hs8).trans
      (max_le le_rfl (by nlinarith))
  · simp only [hc0, ↓reduceIte]
    exact (hs c i j).trans (by nlinarith)

end RichStateConstruction

/-! ### 2. Single-Step CNN Approximation -/

section RichStepApprox

private def richStage1PreLayer : Conv2DLayer 9 (7 + 9) 1 1 1 0 where
  weight co ci _ _ :=
    if co.1 < 7 then (if ci.1 = co.1 then 1 else 0)
    else (if ci.1 + 7 = co.1 then 1 else 0)
  bias _ := 0

private lemma eval_richStage1PreLayer {n : ℕ} (s : GridTensor 9 n n) :
    richStage1PreLayer.eval (hOut := n) (wOut := n) s =
      GridTensor.concat (fun (c : Fin 7) p q ↦ s ⟨c.1, by omega⟩ p q) s := by
  ext co i j
  have hbias : richStage1PreLayer.bias co = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add]
  refine Fin.addCases (fun c7 ↦ ?_) (fun c9 ↦ ?_) co
  · rw [GridTensor.concat_inl, Finset.sum_eq_single ⟨c7.1, by omega⟩]
    · simp [richStage1PreLayer, c7.2]
    · intro b _ hne
      have h1 : b.1 ≠ c7.1 := fun hb ↦ hne (Fin.ext hb)
      simp [richStage1PreLayer, c7.2, h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [GridTensor.concat_inr, Finset.sum_eq_single c9]
    · have hnot : ¬(7 + c9.1 < 7) := by omega
      simp [richStage1PreLayer, hnot]
      omega
    · intro b _ hne
      have hnot : ¬(7 + c9.1 < 7) := by omega
      have h1 : b.1 + 7 ≠ 7 + c9.1 := fun hb ↦ hne (Fin.ext (by omega))
      simp [richStage1PreLayer, hnot, h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private noncomputable def richStage1Op {n : ℕ} (s : GridTensor 9 n n) :
    GridTensor (1 + 9) n n :=
  (bilinearStiffnessOp (fun (c : Fin 7) p q ↦ s ⟨c.1, by omega⟩ p q)).concat s

private lemma inBox_richStage1Op {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (s : GridTensor 9 n n)
    (hs : s.inBox M) :
    (richStage1Op s).inBox (max M (8 * M ^ 2)) := by
  have hw : GridTensor.inBox M (fun (c : Fin 7) p q ↦ s ⟨c.1, by omega⟩ p q) :=
    fun c p q ↦ hs ⟨c.1, by omega⟩ p q
  exact GridTensor.inBox_concat
    (GridTensor.inBox_mono (le_max_right _ _) (inBox_bilinearStiffnessOp hM hw))
    (GridTensor.inBox_mono (le_max_left _ _) hs)

private noncomputable def richStage2PreLayer (ω : ℝ) :
    Conv2DLayer (1 + 9) ((1 + 1) + 8) 1 1 1 0 where
  weight co ci _ _ :=
    if co.1 = 0 then
      (if ci.1 = 0 then -ω else if ci.1 = 1 then 1 else if ci.1 = 8 then ω else 0)
    else if co.1 = 1 then (if ci.1 = 9 then 1 else 0)
    else (if ci.1 = co.1 then 1 else 0)
  bias _ := 0

private lemma eval_richStage2PreLayer {n : ℕ} (ω : ℝ) (z : GridTensor (1 + 9) n n) :
    (richStage2PreLayer ω).eval (hOut := n) (wOut := n) z =
      GridTensor.concat
        (GridTensor.concat
          (fun (_ : Fin 1) i j ↦ z 1 i j + ω * (z 8 i j - z 0 i j))
          (fun (_ : Fin 1) i j ↦ z 9 i j))
        (fun (k : Fin 8) i j ↦ z ⟨k.1 + 2, by omega⟩ i j) := by
  ext co i j
  have hbias : (richStage2PreLayer ω).bias co = 0 := rfl
  rw [Conv2DLayer.eval_1x1, hbias, zero_add]
  refine Fin.addCases (fun c2 ↦ ?_) (fun c8 ↦ ?_) co
  · refine Fin.addCases (fun c0 ↦ ?_) (fun c1 ↦ ?_) c2
    · have hc0 : c0 = 0 := Subsingleton.elim c0 0
      subst hc0
      rw [GridTensor.concat_inl, GridTensor.concat_inl]
      have hrem : (∑ x : Fin 9, (richStage2PreLayer ω).weight (Fin.castAdd 8 (Fin.castAdd 1 0))
          (Fin.natAdd 1 x) 0 0 * z (Fin.natAdd 1 x) i j) =
          1 * z (1 : Fin 10) i j + ω * z (8 : Fin 10) i j := by
        have hx0 : (∑ x : Fin 9, (richStage2PreLayer ω).weight (Fin.castAdd 8 (Fin.castAdd 1 0))
            (Fin.natAdd 1 x) 0 0 * z (Fin.natAdd 1 x) i j) =
            (∑ x : Fin 9, ((if x = 0 then 1 * z (1 : Fin 10) i j else 0) +
              (if x = 7 then ω * z (8 : Fin 10) i j else 0))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          fin_cases x <;> simp [richStage2PreLayer, Fin.natAdd]
        rw [hx0, Finset.sum_add_distrib]
        simp
      rw [Fin.sum_univ_add (a := 1) (b := 9), Fin.sum_univ_one, hrem]
      have h0 : (richStage2PreLayer ω).weight (Fin.castAdd 8 (Fin.castAdd 1 0))
          (Fin.castAdd 9 0) 0 0 = -ω := rfl
      have hz0 : z (Fin.castAdd 9 0) i j = z 0 i j := rfl
      rw [h0, hz0]
      ring
    · have hc1 : c1 = 0 := Subsingleton.elim c1 0
      subst hc1
      rw [GridTensor.concat_inl, GridTensor.concat_inr, Finset.sum_eq_single (9 : Fin 10)]
      · simp [richStage2PreLayer, Fin.natAdd]
      · intro b _ hne
        have : b.1 ≠ 9 := fun h ↦ hne (Fin.ext h)
        simp [richStage2PreLayer, Fin.natAdd, this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [GridTensor.concat_inr, Finset.sum_eq_single ⟨c8.1 + 2, by omega⟩]
    · simp [richStage2PreLayer, Fin.natAdd, Nat.add_comm]
    · intro b _ hne
      have hb : b.1 ≠ c8.1 + 2 := fun h ↦ hne (Fin.ext h)
      simp [richStage2PreLayer, Fin.natAdd, hb, Nat.add_comm]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private noncomputable def richStage2Op {n : ℕ} (ω : ℝ) (z : GridTensor (1 + 9) n n) :
    GridTensor (1 + 8) n n :=
  GridTensor.concat
    (fun (_ : Fin 1) i j ↦ max (z 1 i j + ω * (z 8 i j - z 0 i j)) (z 9 i j))
    (fun (k : Fin 8) i j ↦ z ⟨k.1 + 2, by omega⟩ i j)

private lemma continuous_richStage2Op {n : ℕ} (ω : ℝ) :
    Continuous (richStage2Op (n := n) ω) := by
  refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hz : ∀ k : Fin 10, Continuous fun z : GridTensor (1 + 9) n n ↦ z k i j :=
    fun k ↦ (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))
  refine Fin.addCases (fun c0 ↦ ?_) (fun c8 ↦ ?_) c
  · simpa [richStage2Op] using ((hz 1).add (continuous_const.mul ((hz 8).sub (hz 0)))).max (hz 9)
  · simpa [richStage2Op] using hz ⟨c8.1 + 2, by omega⟩

private lemma richStage2Op_comp_richStage1Op {n : ℕ} (ω : ℝ) (s : GridTensor 9 n n) :
    (richStage2Op ω (richStage1Op s) : GridTensor 9 n n) = richStateStep ω s := by
  ext c i j
  have hs0 : richStage1Op s 0 i j =
      bilinearStiffnessOp (fun (k : Fin 7) p q ↦ s ⟨k.1, by omega⟩ p q) 0 i j := rfl
  have hs_tail : ∀ k : Fin 9, richStage1Op s ⟨k.1 + 1, by omega⟩ i j = s k i j := by
    intro k
    have hidx : (⟨k.1 + 1, by omega⟩ : Fin 10) = Fin.natAdd 1 k := by
      ext; simp [Fin.natAdd]; omega
    rw [hidx]
    exact (bilinearStiffnessOp _).concat_inr s k i j
  dsimp only [richStateStep]
  by_cases hc0 : c.1 = 0
  · have hc_eq : c = Fin.castAdd 8 (0 : Fin 1) := Fin.ext hc0
    rw [hc_eq, richStage2Op, GridTensor.concat_inl]
    split_ifs with h0
    · have h1 : richStage1Op s 1 i j = s 0 i j := hs_tail 0
      have h8 : richStage1Op s 8 i j = s 7 i j := hs_tail 7
      have h9 : richStage1Op s 9 i j = s 8 i j := hs_tail 8
      rw [hs0, h1, h8, h9]
    · exfalso; exact h0 rfl
  · obtain ⟨k, hk⟩ : ∃ k : Fin 8, c = Fin.natAdd 1 k :=
      ⟨⟨c.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [hk, richStage2Op, GridTensor.concat_inr]
    split_ifs with h0
    · exfalso; simp [Fin.natAdd] at h0
    · have htail := hs_tail ⟨k.1 + 1, by omega⟩
      rw [show (⟨k.1 + 2, by omega⟩ : Fin 10) = ⟨(⟨k.1 + 1, by omega⟩ : Fin 9).1 + 1, by omega⟩ by
        ext; simp]
      rw [htail]
      congr 1
      exact Fin.ext (by simp [Fin.natAdd]; omega)

private lemma richStage1PreLayer_bias_zero (c : Fin (7 + 9)) :
    richStage1PreLayer.bias c = 0 := rfl

private lemma richStage2PreLayer_bias_zero (ω : ℝ) (c : Fin ((1 + 1) + 8)) :
    (richStage2PreLayer ω).bias c = 0 := rfl

/-- Single-step approximation: there exists a constant `C_step : ℕ` (independent of
`ω, M, δ, n`) such that `richStateStep ω` on `[-M, M]^{9 × n × n}` is approximated within `δ`
in `supNorm` by a `Conv2DNet 9 9` with `paramCount ≤ C_step`. -/
theorem exists_cnn_approx_richStateStep {τ : ℝ → ℝ} (hτ : SatisfiesActivationAssump τ) :
    ∃ C_step : ℕ, ∀ (ω : ℝ), 0 < ω → ∀ (M δ : ℝ), 0 < M → 0 < δ → ∀ (n : ℕ),
      ∃ Ψ : Conv2DNet 9 9,
        Ψ.paramCount ≤ C_step ∧
        ∀ s : GridTensor 9 n n, s.inBox M →
          (Ψ.realize τ s - richStateStep ω s).supNorm ≤ δ := by
  obtain ⟨C_stiff, hstiff⟩ := exists_cnn_approx_bilinearStiffness hτ
  let B₁ : ℕ := 9 * (4 * 9 ^ 2 + 3 * 9)
  let Bpar₁ : ℕ := (9 * 16 + C_stiff + B₁ + 10) * (C_stiff + B₁)
  let C₁ : ℕ := 10 * Bpar₁
  let B_id8 : ℕ := 4 * 8 ^ 2 + 3 * 8
  let Bpar₂ : ℕ := (10 + 9 + B_id8 + 2) * (9 + B_id8)
  let C₂ : ℕ := 11 * Bpar₂
  let C_id : ℕ := C₂ + C₁
  refine ⟨C₂ + C_id + C₁, fun ω hω M δ hM hδ n ↦ ?_⟩
  let M₁ : ℝ := max M (8 * M ^ 2)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hM (le_max_left _ _)
  have hf_box : ∀ s : GridTensor 9 n n, s.inBox M → (richStage1Op s).inBox M₁ :=
    fun s hs ↦ inBox_richStage1Op hM.le s hs
  have hf_approx : ∀ ε > 0, ∃ Ψ₁ : Conv2DNet 9 (1 + 9), Ψ₁.paramCount ≤ C₁ ∧
      ∀ s : GridTensor 9 n n, s.inBox M → (Ψ₁.realize τ s - richStage1Op s).supNorm ≤ ε := by
    intro ε hε
    obtain ⟨Ψ_stiff, hsp, hshead, hsd, hsapprox⟩ := hstiff M ε hM hε n
    obtain ⟨Ψ_id₉, hidp, hidpt, hidd, hidapprox⟩ := exists_cnn_approx_id hτ 9 hε
    let Ψ_id9_3x3 := Conv2DNet.toHead3x3 hidpt
    have hid3_head := Conv2DNet.isHead3x3BodyPointwise_toHead3x3 hidpt
    have hd_match : Ψ_stiff.depth = Ψ_id9_3x3.depth := by
      rw [hsd, Conv2DNet.depth_toHead3x3, hidd]
    let Ψ_par := Conv2DNet.parallelHead3x3 hshead hid3_head hd_match
    let Ψ₁ := Conv2DNet.prependRight1x1ZeroBias richStage1PreLayer Ψ_par
    have hΨ₁_param : Ψ₁.paramCount ≤ C₁ := by
      have h2 : Ψ_id9_3x3.paramCount ≤ B₁ :=
        (Conv2DNet.paramCount_toHead3x3_le hidpt).trans (by rw [hidp])
      have hpar_le : Ψ_par.paramCount ≤ Bpar₁ := by
        have h1 := Conv2DNet.paramCount_parallelHead3x3_le hshead hid3_head hd_match
        have hsum : Ψ_stiff.paramCount + Ψ_id9_3x3.paramCount ≤ C_stiff + B₁ := add_le_add hsp h2
        have hmul : 9 * (7 + 9) + Ψ_stiff.paramCount + Ψ_id9_3x3.paramCount + 10 ≤
            9 * 16 + C_stiff + B₁ + 10 := by omega
        exact h1.trans (Nat.mul_le_mul hmul hsum)
      have hpre := Conv2DNet.paramCount_prependRight1x1ZeroBias_le_mul (by omega)
        richStage1PreLayer Ψ_par
      exact hpre.trans (Nat.mul_le_mul_left 10 hpar_le)
    refine ⟨Ψ₁, hΨ₁_param, fun s hs ↦ ?_⟩
    rw [Conv2DNet.realize_prependRight1x1ZeroBias _ _ richStage1PreLayer_bias_zero]
    rw [eval_richStage1PreLayer, Conv2DNet.realize_parallelHead3x3, Conv2DNet.realize_toHead3x3]
    rw [richStage1Op, GridTensor.supNorm_sub_le_iff hε.le]
    intro co i j
    refine Fin.addCases (fun c1 ↦ ?_) (fun c9 ↦ ?_) co
    · rw [GridTensor.concat_inl, GridTensor.concat_inl]
      have hbw : GridTensor.inBox M (fun (c : Fin 7) p q ↦ s ⟨c.1, by omega⟩ p q) :=
        fun c p q ↦ hs ⟨c.1, by omega⟩ p q
      exact (GridTensor.supNorm_sub_le_iff hε.le _ _).mp (hsapprox _ hbw) c1 i j
    · rw [GridTensor.concat_inr, GridTensor.concat_inr]
      exact (GridTensor.supNorm_sub_le_iff hε.le _ _).mp (hidapprox s) c9 i j
  have hg_approx : ∀ ε > 0, ∃ Ψ₂ : Conv2DNet (1 + 9) (1 + 8), Ψ₂.paramCount ≤ C₂ ∧
      ∀ z : GridTensor (1 + 9) n n, z.inBox (M₁ + 1) →
        (Ψ₂.realize τ z - richStage2Op ω z).supNorm ≤ ε := by
    intro ε hε
    let M_in : ℝ := (1 + 2 * ω) * (M₁ + 1) + 1
    have hM_in : 0 < M_in := by positivity
    obtain ⟨Ψ_max, hmp, hmpt, hmd, hmapprox⟩ := exists_cnn_approx_max hτ hε hM_in n
    obtain ⟨Ψ_id₈, hidp, hidpt, hidd, hidapprox⟩ := exists_cnn_approx_id hτ 8 hε
    have hd_match : Ψ_max.depth = Ψ_id₈.depth := by rw [hmd, hidd]
    let Ψ_par := Conv2DNet.parallelPointwise hmpt hidpt hd_match
    let Ψ₂ := Conv2DNet.prependRight1x1ZeroBias (richStage2PreLayer ω) Ψ_par
    have hΨ₂_param : Ψ₂.paramCount ≤ C₂ := by
      have hpar_le : Ψ_par.paramCount ≤ Bpar₂ := by
        have h1 := Conv2DNet.paramCount_parallelPointwise_le hmpt hidpt hd_match
        rw [hmp, hidp] at h1
        exact h1
      have hpre := Conv2DNet.paramCount_prependRight1x1ZeroBias_le_mul (by omega)
        (richStage2PreLayer ω) Ψ_par
      exact hpre.trans (Nat.mul_le_mul_left 11 hpar_le)
    refine ⟨Ψ₂, hΨ₂_param, fun z hz ↦ ?_⟩
    rw [Conv2DNet.realize_prependRight1x1ZeroBias _ _ (richStage2PreLayer_bias_zero ω)]
    rw [eval_richStage2PreLayer, Conv2DNet.realize_parallelPointwise]
    rw [richStage2Op, GridTensor.supNorm_sub_le_iff hε.le]
    intro co i j
    refine Fin.addCases (fun c1 ↦ ?_) (fun c8 ↦ ?_) co
    · rw [GridTensor.concat_inl, GridTensor.concat_inl]
      let u_ch : GridTensor 1 n n := fun _ p q ↦ z 1 p q + ω * (z 8 p q - z 0 p q)
      let v_ch : GridTensor 1 n n := fun _ p q ↦ z 9 p q
      have hu_box : u_ch.inBox M_in := by
        intro _ p q
        have h0 := hz 0 p q
        have h1 := hz 1 p q
        have h8 := hz 8 p q
        dsimp only [u_ch, M_in]
        calc
          |z 1 p q + ω * (z 8 p q - z 0 p q)|
            ≤ |z 1 p q| + |ω * (z 8 p q - z 0 p q)| := abs_add_le _ _
          _ = |z 1 p q| + ω * |z 8 p q - z 0 p q| := by rw [abs_mul, abs_of_pos hω]
          _ ≤ |z 1 p q| + ω * (|z 8 p q| + |z 0 p q|) := by gcongr; exact abs_sub _ _
          _ ≤ (M₁ + 1) + ω * ((M₁ + 1) + (M₁ + 1)) := by gcongr
          _ ≤ (1 + 2 * ω) * (M₁ + 1) + 1 := by linarith
      have hv_box : v_ch.inBox M_in := by
        intro _ p q
        have h9 := hz 9 p q
        dsimp only [v_ch, M_in]
        nlinarith [hM₁_pos, hω]
      exact (GridTensor.supNorm_sub_le_iff hε.le _ _).mp
        (hmapprox u_ch v_ch hu_box hv_box) c1 i j
    · rw [GridTensor.concat_inr, GridTensor.concat_inr]
      exact (GridTensor.supNorm_sub_le_iff hε.le _ _).mp
        (hidapprox (fun k p q ↦ z ⟨k.1 + 2, by omega⟩ p q)) c8 i j
  obtain ⟨Ψ, hΨ_param, hΨ_approx⟩ := exists_cnn_approx_comp_le hτ hM hM₁_pos hf_box
    (continuous_richStage2Op ω).continuousOn hf_approx hg_approx δ hδ
  refine ⟨Ψ, hΨ_param, fun s hs ↦ ?_⟩
  simpa only [richStage2Op_comp_richStage1Op] using hΨ_approx s hs

end RichStepApprox

end Papers.arxiv_2504_05026
