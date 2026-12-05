/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawang Nie, Xindong Tang, Jinling Zhou,
   "Robust Completion for Rank-1 Tensors with Noises", arXiv:2504.00398,
   https://arxiv.org/abs/2504.00398, DOI: https://doi.org/10.1007/s10915-026-03306-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00398.Retrieval
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# KKT Stationarity System and Jacobian Invertibility

Formalizes the first-order Karush–Kuhn–Tucker (KKT) stationarity system and state Jacobian
invertibility for the biquadratic unit-sphere problem in Nie–Tang–Zhou, *Robust Completion for
Rank-1 Tensors with Noises* (`arXiv:2504.00398`, Section 3.1):
1. Partial gradients `gradAF` and `gradBF` of `biquadObj Ω 𝒜`, primal-dual state `KKTState`,
   KKT stationarity-feasibility map `kktMap`, and explicit multiplier selector `kktMultipliers`.
2. Infinite differentiability (`ContDiff ℝ ⊤`) of `kktMap` and `kktMultipliers`.
3. Necessary KKT optimality (`kktMap_eq_zero_of_isBiquadMinimizer`) for unit-sphere minimizers.
4. State Jacobian `kktStateJacobian` at `(aHat, bHat, 0, 0)` and its injectivity
   (`kktStateJacobian_injective`) under `HasFullRankZ Ω aHat bHat cHat`.

## Main declarations

- `gradAF`, `gradBF`, `KKTState`, `kktMap`, `kktMultipliers`.
- `kktMap_rankOneTensor_eq_zero`, `kktMultipliers_rankOneTensor_eq_zero`.
- `contDiff_kktMultipliers`, `contDiff_kktMap`.
- `kktMap_eq_zero_of_isBiquadMinimizer`.
- `kktStateJacobian`, `hasFDerivAt_kktMap_state`, `kktStateJacobian_injective`.

## Source correspondence

Anchored to `main.tex` (`\label{sec:error}`,
lines 939–1004).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_00398

section KKTSystem
variable {n₁ n₂ n₃ : ℕ}

/-- Partial gradient `∇_a F(a, b, 𝒜)` of `biquadObj Ω 𝒜` with respect to `a`. -/
noncomputable def gradAF (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 fun i ↦ ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k,
    2 * phiVal 𝒜 pq.1 pq.2 k a b *
      (𝒜.ofLp (pq.1.1, pq.1.2, k) * b.ofLp pq.2.2 * (Pi.single pq.2.1 (1 : ℝ) : Fin n₁ → ℝ) i -
        𝒜.ofLp (pq.2.1, pq.2.2, k) * b.ofLp pq.1.2 * (Pi.single pq.1.1 (1 : ℝ) : Fin n₁ → ℝ) i)

/-- Partial gradient `∇_b F(a, b, 𝒜)` of `biquadObj Ω 𝒜` with respect to `b`. -/
noncomputable def gradBF (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin n₂) :=
  WithLp.toLp 2 fun j ↦ ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k,
    2 * phiVal 𝒜 pq.1 pq.2 k a b *
      (𝒜.ofLp (pq.1.1, pq.1.2, k) * a.ofLp pq.2.1 * (Pi.single pq.2.2 (1 : ℝ) : Fin n₂ → ℝ) j -
        𝒜.ofLp (pq.2.1, pq.2.2, k) * a.ofLp pq.1.1 * (Pi.single pq.1.2 (1 : ℝ) : Fin n₂ → ℝ) j)

/-- Primal-dual KKT state `(a, b, λ₁, λ₂)` for `\eqref{pri-find-ab}`. -/
abbrev KKTState (n₁ n₂ : ℕ) :=
  EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) × ℝ × ℝ

/-- KKT stationarity and feasibility map `Ψ(𝒜, (a, b, λ₁, λ₂))` (`main.tex` line 965). -/
noncomputable def kktMap (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (x : KKTState n₁ n₂) : KKTState n₁ n₂ :=
  (gradAF Ω 𝒜 x.1 x.2.1 - (2 * x.2.2.1) • x.1,
   gradBF Ω 𝒜 x.1 x.2.1 - (2 * x.2.2.2) • x.2.1,
   1 - ‖x.1‖ ^ 2,
   1 - ‖x.2.1‖ ^ 2)

/-- Explicit multiplier selector `λ(𝒜, a, b) = (½ ⟪∇_a F, a⟫, ½ ⟪∇_b F, b⟫)`. -/
noncomputable def kktMultipliers (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * ⟪gradAF Ω 𝒜 a b, a⟫_ℝ, (1 / 2 : ℝ) * ⟪gradBF Ω 𝒜 a b, b⟫_ℝ)

private theorem gradAF_rankOneTensor_eq_zero (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂))
    (c : EuclideanSpace ℝ (Fin n₃)) :
    gradAF Ω (rankOneTensor a b c) a b = 0 := by
  ext i; simp [gradAF]

private theorem gradBF_rankOneTensor_eq_zero (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂))
    (c : EuclideanSpace ℝ (Fin n₃)) :
    gradBF Ω (rankOneTensor a b c) a b = 0 := by
  ext j; simp [gradBF]

/-- At the noiseless ground truth `(aHat, bHat, 0, 0)`, `kktMap` vanishes. -/
theorem kktMap_rankOneTensor_eq_zero {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)}
    {aHat : EuclideanSpace ℝ (Fin n₁)} {bHat : EuclideanSpace ℝ (Fin n₂)}
    (cHat : EuclideanSpace ℝ (Fin n₃)) (ha : ‖aHat‖ = 1) (hb : ‖bHat‖ = 1) :
    kktMap Ω (rankOneTensor aHat bHat cHat) (aHat, bHat, 0, 0) = 0 := by
  ext <;> simp [kktMap, gradAF_rankOneTensor_eq_zero, gradBF_rankOneTensor_eq_zero, ha, hb]

/-- At the noiseless ground truth `(aHat, bHat)`, `kktMultipliers` equals `(0, 0)`. -/
theorem kktMultipliers_rankOneTensor_eq_zero (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
    (cHat : EuclideanSpace ℝ (Fin n₃)) :
    kktMultipliers Ω (rankOneTensor aHat bHat cHat) aHat bHat = (0, 0) := by
  simp [kktMultipliers, gradAF_rankOneTensor_eq_zero, gradBF_rankOneTensor_eq_zero]

private theorem contDiff_euclideanCoord {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem contDiff_toEuclidean {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℝ) (hf : ∀ i, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x : E ↦ (WithLp.toLp 2 fun i ↦ f i x : EuclideanSpace ℝ ι)) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr hf)

private theorem contDiff_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x : E ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have hstep : (fun x : E ↦ ∑ i ∈ insert a s, f i x) =
        fun x : E ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_inner_euclidean {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ ι} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x : E ↦ ⟪f x, g x⟫_ℝ) := by
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact contDiff_sum_finset Finset.univ _ fun i _ ↦
    ((contDiff_euclideanCoord i).comp hg).mul ((contDiff_euclideanCoord i).comp hf)

private theorem contDiff_phiVal_triple (p q : Fin n₁ × Fin n₂) (k : Fin n₃) :
    ContDiff ℝ ⊤ fun x : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
        EuclideanSpace ℝ (Fin n₂) ↦ phiVal x.1 p q k x.2.1 x.2.2 := by
  simp only [phiVal_def]
  exact (((contDiff_euclideanCoord (p.1, p.2, k)).comp contDiff_fst).mul
      (((contDiff_euclideanCoord q.1).comp (contDiff_fst.comp contDiff_snd)).mul
        ((contDiff_euclideanCoord q.2).comp (contDiff_snd.comp contDiff_snd)))).sub
    (((contDiff_euclideanCoord (q.1, q.2, k)).comp contDiff_fst).mul
      (((contDiff_euclideanCoord p.1).comp (contDiff_fst.comp contDiff_snd)).mul
        ((contDiff_euclideanCoord p.2).comp (contDiff_snd.comp contDiff_snd))))

private theorem contDiff_gradAF (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) :
    ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
        EuclideanSpace ℝ (Fin n₂) ↦ gradAF Ω p.1 p.2.1 p.2.2 := by
  refine contDiff_toEuclidean _ fun i ↦
    contDiff_sum_finset Finset.univ _ fun k _ ↦
      contDiff_sum_finset (sliceOrderedPairs Ω k) _ fun pq _ ↦ ?_
  let t1 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
      EuclideanSpace ℝ (Fin n₂) ↦
      p.1.ofLp (pq.1.1, pq.1.2, k) * p.2.2.ofLp pq.2.2 *
        (Pi.single pq.2.1 (1 : ℝ) : Fin n₁ → ℝ) i :=
    (((contDiff_euclideanCoord (pq.1.1, pq.1.2, k)).comp contDiff_fst).mul
      ((contDiff_euclideanCoord pq.2.2).comp (contDiff_snd.comp contDiff_snd))).mul contDiff_const
  let t2 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
      EuclideanSpace ℝ (Fin n₂) ↦
      p.1.ofLp (pq.2.1, pq.2.2, k) * p.2.2.ofLp pq.1.2 *
        (Pi.single pq.1.1 (1 : ℝ) : Fin n₁ → ℝ) i :=
    (((contDiff_euclideanCoord (pq.2.1, pq.2.2, k)).comp contDiff_fst).mul
      ((contDiff_euclideanCoord pq.1.2).comp (contDiff_snd.comp contDiff_snd))).mul contDiff_const
  exact (contDiff_const.mul (contDiff_phiVal_triple pq.1 pq.2 k)).mul (t1.sub t2)

private theorem contDiff_gradBF (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) :
    ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
        EuclideanSpace ℝ (Fin n₂) ↦ gradBF Ω p.1 p.2.1 p.2.2 := by
  refine contDiff_toEuclidean _ fun j ↦
    contDiff_sum_finset Finset.univ _ fun k _ ↦
      contDiff_sum_finset (sliceOrderedPairs Ω k) _ fun pq _ ↦ ?_
  let t1 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
      EuclideanSpace ℝ (Fin n₂) ↦
      p.1.ofLp (pq.1.1, pq.1.2, k) * p.2.1.ofLp pq.2.1 *
        (Pi.single pq.2.2 (1 : ℝ) : Fin n₂ → ℝ) j :=
    (((contDiff_euclideanCoord (pq.1.1, pq.1.2, k)).comp contDiff_fst).mul
      ((contDiff_euclideanCoord pq.2.1).comp (contDiff_fst.comp contDiff_snd))).mul contDiff_const
  let t2 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
      EuclideanSpace ℝ (Fin n₂) ↦
      p.1.ofLp (pq.2.1, pq.2.2, k) * p.2.1.ofLp pq.1.1 *
        (Pi.single pq.1.2 (1 : ℝ) : Fin n₂ → ℝ) j :=
    (((contDiff_euclideanCoord (pq.2.1, pq.2.2, k)).comp contDiff_fst).mul
      ((contDiff_euclideanCoord pq.1.1).comp (contDiff_fst.comp contDiff_snd))).mul contDiff_const
  exact (contDiff_const.mul (contDiff_phiVal_triple pq.1 pq.2 k)).mul (t1.sub t2)

/-- Smoothness (`ContDiff ℝ ⊤`) of `kktMultipliers Ω`. -/
theorem contDiff_kktMultipliers (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) :
    ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) ×
        EuclideanSpace ℝ (Fin n₂) ↦ kktMultipliers Ω p.1 p.2.1 p.2.2 :=
  (contDiff_const.mul
      (contDiff_inner_euclidean (contDiff_gradAF Ω) (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_const.mul
      (contDiff_inner_euclidean (contDiff_gradBF Ω) (contDiff_snd.comp contDiff_snd)))

/-- Smoothness (`ContDiff ℝ ⊤`) of the KKT map `kktMap Ω`. -/
theorem contDiff_kktMap (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) :
    ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦ kktMap Ω p.1 p.2 := by
  let proj : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ →
      CubicTensor n₁ n₂ n₃ × EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) :=
    fun p ↦ (p.1, p.2.1, p.2.2.1)
  have hproj : ContDiff ℝ ⊤ proj :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have hlam1 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦
      (2 : ℝ) * p.2.2.2.1 :=
    contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hlam2 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦
      (2 : ℝ) * p.2.2.2.2 :=
    contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have h1 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦
      gradAF Ω p.1 p.2.1 p.2.2.1 - (2 * p.2.2.2.1) • p.2.1 :=
    ((contDiff_gradAF Ω).comp hproj).sub (hlam1.smul (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦
      gradBF Ω p.1 p.2.1 p.2.2.1 - (2 * p.2.2.2.2) • p.2.2.1 :=
    ((contDiff_gradBF Ω).comp hproj).sub
      (hlam2.smul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have h3 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦ 1 - ‖p.2.1‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_const.sub
      (contDiff_inner_euclidean (contDiff_fst.comp contDiff_snd) (contDiff_fst.comp contDiff_snd))
  have h4 : ContDiff ℝ ⊤ fun p : CubicTensor n₁ n₂ n₃ × KKTState n₁ n₂ ↦ 1 - ‖p.2.2.1‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_const.sub
      (contDiff_inner_euclidean (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

private theorem hasFDerivAt_phiVal_pair (𝒜 : CubicTensor n₁ n₂ n₃)
    (p q : Fin n₁ × Fin n₂) (k : Fin n₃)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      phiVal 𝒜 p q k x.1 x.2)
      (𝒜.ofLp (p.1, p.2, k) •
          ((b.ofLp q.2 • (EuclideanSpace.proj q.1).comp (ContinuousLinearMap.fst ℝ _ _)) +
            (a.ofLp q.1 • (EuclideanSpace.proj q.2).comp (ContinuousLinearMap.snd ℝ _ _))) -
        𝒜.ofLp (q.1, q.2, k) •
          ((b.ofLp p.2 • (EuclideanSpace.proj p.1).comp (ContinuousLinearMap.fst ℝ _ _)) +
            (a.ofLp p.1 • (EuclideanSpace.proj p.2).comp (ContinuousLinearMap.snd ℝ _ _))))
      (a, b) := by
  let f1 := (EuclideanSpace.proj q.1).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)))
  let g1 := (EuclideanSpace.proj q.2).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)))
  let f2 := (EuclideanSpace.proj p.1).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)))
  let g2 := (EuclideanSpace.proj p.2).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)))
  have ha1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      x.1.ofLp q.1) f1 (a, b) := f1.hasFDerivAt
  have hb1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      x.2.ofLp q.2) g1 (a, b) := g1.hasFDerivAt
  have ha2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      x.1.ofLp p.1) f2 (a, b) := f2.hasFDerivAt
  have hb2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      x.2.ofLp p.2) g2 (a, b) := g2.hasFDerivAt
  simpa only [phiVal_def, add_comm (a.ofLp _ • _)] using
    ((ha1.fun_mul hb1).const_mul (𝒜.ofLp (p.1, p.2, k))).fun_sub
      ((ha2.fun_mul hb2).const_mul (𝒜.ofLp (q.1, q.2, k)))

private theorem hasFDerivAt_biquadObj_pair (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (𝒜 : CubicTensor n₁ n₂ n₃)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      biquadObj Ω 𝒜 x.1 x.2)
      ((innerSL ℝ (gradAF Ω 𝒜 a b)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (innerSL ℝ (gradBF Ω 𝒜 a b)).comp (ContinuousLinearMap.snd ℝ _ _))
      (a, b) := by
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      biquadObj Ω 𝒜 x.1 x.2)
      (∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k,
        (2 * phiVal 𝒜 pq.1 pq.2 k a b) •
          (𝒜.ofLp (pq.1.1, pq.1.2, k) •
              ((b.ofLp pq.2.2 • (EuclideanSpace.proj pq.2.1).comp (ContinuousLinearMap.fst ℝ _ _)) +
                (a.ofLp pq.2.1 •
                  (EuclideanSpace.proj pq.2.2).comp (ContinuousLinearMap.snd ℝ _ _))) -
            𝒜.ofLp (pq.2.1, pq.2.2, k) •
              ((b.ofLp pq.1.2 • (EuclideanSpace.proj pq.1.1).comp (ContinuousLinearMap.fst ℝ _ _)) +
                (a.ofLp pq.1.1 •
                  (EuclideanSpace.proj pq.1.2).comp (ContinuousLinearMap.snd ℝ _ _)))))
      (a, b) := by
    simp only [biquadObj_def, sq]
    refine HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun pq _ ↦ ?_
    simpa only [two_mul, add_smul] using
      (hasFDerivAt_phiVal_pair 𝒜 pq.1 pq.2 k a b).fun_mul
        (hasFDerivAt_phiVal_pair 𝒜 pq.1 pq.2 k a b)
  refine hsum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, sum_apply, smul_apply,
    sub_apply, smul_eq_mul, PiLp.proj_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, gradAF, gradBF, Finset.mul_sum]
  have hu_single (i₀ : Fin n₁) :
      ∑ i : Fin n₁, (Pi.single i₀ (1 : ℝ) : Fin n₁ → ℝ) i * u.ofLp i = u.ofLp i₀ := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp
  have hv_single (j₀ : Fin n₂) :
      ∑ j : Fin n₂, (Pi.single j₀ (1 : ℝ) : Fin n₂ → ℝ) j * v.ofLp j = v.ofLp j₀ := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp
  conv_rhs =>
    arg 1; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs =>
    arg 1; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (u.ofLp _), mul_left_comm (v.ofLp _), ← Finset.mul_sum,
    mul_comm (u.ofLp _), mul_comm (v.ofLp _)]
  simp only [hu_single, hv_single]
  ring

private theorem deriv_eq_zero_of_nonneg_at_zero {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' 0) (hg0 : g 0 = 0) (hnonneg : ∀ t : ℝ, 0 ≤ g t) :
    g' = 0 := by
  have hge : 0 ≤ g' := by
    refine ge_of_tendsto hg.tendsto_slope_zero_right ?_
    refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
    rw [zero_add, hg0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg t)
  have hle : g' ≤ 0 := by
    refine le_of_tendsto hg.tendsto_slope_zero_left ?_
    refine eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ ?_
    rw [zero_add, hg0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.le) (hnonneg t)
  linarith

private theorem inner_gradAF_eq_zero_of_isBiquadMinimizer
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {aStar : EuclideanSpace ℝ (Fin n₁)} {bStar : EuclideanSpace ℝ (Fin n₂)}
    (hmin : IsBiquadMinimizer Ω 𝒜 aStar bStar)
    {u : EuclideanSpace ℝ (Fin n₁)} (hu : ⟪aStar, u⟫_ℝ = 0) :
    ⟪gradAF Ω 𝒜 aStar bStar, u⟫_ℝ = 0 := by
  obtain ⟨hsph, hle⟩ := isBiquadMinimizer_iff.mp hmin
  obtain ⟨ha, hb⟩ := mem_unitSphereProd_iff.mp hsph
  have ha' : ‖aStar‖ = 1 := ha
  have hnorm_sq (t : ℝ) : ‖aStar + t • u‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm aStar u, hu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha']
    simp only [conj_trivial]
    ring
  have hnorm_pos (t : ℝ) : 0 < ‖aStar + t • u‖ := by
    have : 0 < ‖aStar + t • u‖ ^ 2 := by rw [hnorm_sq]; nlinarith [sq_nonneg t, sq_nonneg ‖u‖]
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp this))
  let g : ℝ → ℝ := fun t ↦ biquadObj Ω 𝒜 (aStar + t • u) bStar -
    (1 + t ^ 2 * ‖u‖ ^ 2) * biquadObj Ω 𝒜 aStar bStar
  have hg_nonneg (t : ℝ) : 0 ≤ g t := by
    let γ : EuclideanSpace ℝ (Fin n₁) := ‖aStar + t • u‖⁻¹ • (aStar + t • u)
    have hγ_norm : ‖γ‖ = 1 := by
      simp only [γ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hnorm_pos t).ne']
    have hscale : biquadObj Ω 𝒜 (aStar + t • u) bStar =
        (1 + t ^ 2 * ‖u‖ ^ 2) * biquadObj Ω 𝒜 γ bStar := by
      have h1 := biquadObj_smul_left Ω 𝒜 (aStar + t • u) bStar (‖aStar + t • u‖⁻¹)
      have h2 : (‖aStar + t • u‖⁻¹) ^ 2 * (1 + t ^ 2 * ‖u‖ ^ 2) = 1 := by
        rw [← hnorm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hnorm_pos t).ne')]
      calc biquadObj Ω 𝒜 (aStar + t • u) bStar
        _ = 1 * biquadObj Ω 𝒜 (aStar + t • u) bStar := (one_mul _).symm
        _ = ((‖aStar + t • u‖⁻¹) ^ 2 * (1 + t ^ 2 * ‖u‖ ^ 2)) *
              biquadObj Ω 𝒜 (aStar + t • u) bStar := by rw [h2]
        _ = (1 + t ^ 2 * ‖u‖ ^ 2) *
              ((‖aStar + t • u‖⁻¹) ^ 2 * biquadObj Ω 𝒜 (aStar + t • u) bStar) := by ring
        _ = (1 + t ^ 2 * ‖u‖ ^ 2) * biquadObj Ω 𝒜 γ bStar := by rw [← h1]
    have hmin_γ := hle γ bStar (mem_unitSphereProd_iff.mpr ⟨hγ_norm, hb⟩)
    have hpos_fac : 0 ≤ 1 + t ^ 2 * ‖u‖ ^ 2 := by positivity
    dsimp [g]
    rw [hscale]
    nlinarith
  have hline : HasDerivAt (fun t : ℝ ↦ (aStar + t • u, bStar)) (u, 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ aStar + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add aStar
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) bStar)
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ biquadObj Ω 𝒜 (aStar + t • u) bStar)
      ⟪gradAF Ω 𝒜 aStar bStar, u⟫_ℝ 0 := by
    have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        biquadObj Ω 𝒜 x.1 x.2)
        ((innerSL ℝ (gradAF Ω 𝒜 aStar bStar)).comp (ContinuousLinearMap.fst ℝ _ _) +
          (innerSL ℝ (gradBF Ω 𝒜 aStar bStar)).comp (ContinuousLinearMap.snd ℝ _ _))
        (aStar + (0 : ℝ) • u, bStar) := by
      rw [zero_smul, add_zero]; exact hasFDerivAt_biquadObj_pair Ω 𝒜 aStar bStar
    simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      inner_zero_right, add_zero] using hf0.comp_hasDerivAt (0 : ℝ) hline
  have hquad_deriv : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2 * ‖u‖ ^ 2) * biquadObj Ω 𝒜 aStar bStar)
      0 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      convert (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ)) using 1
      · ext t; simp [sq]
      · simp
    simpa using ((hp.mul_const (‖u‖ ^ 2)).const_add (1 : ℝ)).mul_const
      (biquadObj Ω 𝒜 aStar bStar)
  have hg_deriv : HasDerivAt g ⟪gradAF Ω 𝒜 aStar bStar, u⟫_ℝ 0 := by
    convert hf_deriv.sub hquad_deriv using 1; ring
  exact deriv_eq_zero_of_nonneg_at_zero hg_deriv (by simp [g]) hg_nonneg

private theorem inner_gradBF_eq_zero_of_isBiquadMinimizer
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {aStar : EuclideanSpace ℝ (Fin n₁)} {bStar : EuclideanSpace ℝ (Fin n₂)}
    (hmin : IsBiquadMinimizer Ω 𝒜 aStar bStar)
    {v : EuclideanSpace ℝ (Fin n₂)} (hv : ⟪bStar, v⟫_ℝ = 0) :
    ⟪gradBF Ω 𝒜 aStar bStar, v⟫_ℝ = 0 := by
  obtain ⟨hsph, hle⟩ := isBiquadMinimizer_iff.mp hmin
  obtain ⟨ha, hb⟩ := mem_unitSphereProd_iff.mp hsph
  have hb' : ‖bStar‖ = 1 := hb
  have hnorm_sq (t : ℝ) : ‖bStar + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm bStar v, hv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb']
    simp only [conj_trivial]
    ring
  have hnorm_pos (t : ℝ) : 0 < ‖bStar + t • v‖ := by
    have : 0 < ‖bStar + t • v‖ ^ 2 := by rw [hnorm_sq]; nlinarith [sq_nonneg t, sq_nonneg ‖v‖]
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp this))
  let g : ℝ → ℝ := fun t ↦ biquadObj Ω 𝒜 aStar (bStar + t • v) -
    (1 + t ^ 2 * ‖v‖ ^ 2) * biquadObj Ω 𝒜 aStar bStar
  have hg_nonneg (t : ℝ) : 0 ≤ g t := by
    let γ : EuclideanSpace ℝ (Fin n₂) := ‖bStar + t • v‖⁻¹ • (bStar + t • v)
    have hγ_norm : ‖γ‖ = 1 := by
      simp only [γ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hnorm_pos t).ne']
    have hscale : biquadObj Ω 𝒜 aStar (bStar + t • v) =
        (1 + t ^ 2 * ‖v‖ ^ 2) * biquadObj Ω 𝒜 aStar γ := by
      have h1 := biquadObj_smul_right Ω 𝒜 aStar (bStar + t • v) (‖bStar + t • v‖⁻¹)
      have h2 : (‖bStar + t • v‖⁻¹) ^ 2 * (1 + t ^ 2 * ‖v‖ ^ 2) = 1 := by
        rw [← hnorm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hnorm_pos t).ne')]
      calc biquadObj Ω 𝒜 aStar (bStar + t • v)
        _ = 1 * biquadObj Ω 𝒜 aStar (bStar + t • v) := (one_mul _).symm
        _ = ((‖bStar + t • v‖⁻¹) ^ 2 * (1 + t ^ 2 * ‖v‖ ^ 2)) *
              biquadObj Ω 𝒜 aStar (bStar + t • v) := by rw [h2]
        _ = (1 + t ^ 2 * ‖v‖ ^ 2) *
              ((‖bStar + t • v‖⁻¹) ^ 2 * biquadObj Ω 𝒜 aStar (bStar + t • v)) := by ring
        _ = (1 + t ^ 2 * ‖v‖ ^ 2) * biquadObj Ω 𝒜 aStar γ := by rw [← h1]
    have hmin_γ := hle aStar γ (mem_unitSphereProd_iff.mpr ⟨ha, hγ_norm⟩)
    have hpos_fac : 0 ≤ 1 + t ^ 2 * ‖v‖ ^ 2 := by positivity
    dsimp [g]
    rw [hscale]
    nlinarith
  have hline : HasDerivAt (fun t : ℝ ↦ (aStar, bStar + t • v)) (0, v) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ bStar + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add bStar
    exact (hasDerivAt_const (0 : ℝ) aStar).prodMk h2
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ biquadObj Ω 𝒜 aStar (bStar + t • v))
      ⟪gradBF Ω 𝒜 aStar bStar, v⟫_ℝ 0 := by
    have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        biquadObj Ω 𝒜 x.1 x.2)
        ((innerSL ℝ (gradAF Ω 𝒜 aStar bStar)).comp (ContinuousLinearMap.fst ℝ _ _) +
          (innerSL ℝ (gradBF Ω 𝒜 aStar bStar)).comp (ContinuousLinearMap.snd ℝ _ _))
        (aStar, bStar + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hasFDerivAt_biquadObj_pair Ω 𝒜 aStar bStar
    simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      inner_zero_right, zero_add] using hf0.comp_hasDerivAt (0 : ℝ) hline
  have hquad_deriv : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2 * ‖v‖ ^ 2) * biquadObj Ω 𝒜 aStar bStar)
      0 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      convert (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ)) using 1
      · ext t; simp [sq]
      · simp
    simpa using ((hp.mul_const (‖v‖ ^ 2)).const_add (1 : ℝ)).mul_const
      (biquadObj Ω 𝒜 aStar bStar)
  have hg_deriv : HasDerivAt g ⟪gradBF Ω 𝒜 aStar bStar, v⟫_ℝ 0 := by
    convert hf_deriv.sub hquad_deriv using 1; ring
  exact deriv_eq_zero_of_nonneg_at_zero hg_deriv (by simp [g]) hg_nonneg

/-- Every global minimizer `(a*, b*)` of `\eqref{pri-find-ab}` satisfies the KKT system
`kktMap Ω 𝒜 (a*, b*, λ₁*, λ₂*) = 0` with `kktMultipliers Ω 𝒜 a* b*`. -/
theorem kktMap_eq_zero_of_isBiquadMinimizer
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {aStar : EuclideanSpace ℝ (Fin n₁)} {bStar : EuclideanSpace ℝ (Fin n₂)}
    (hmin : IsBiquadMinimizer Ω 𝒜 aStar bStar) :
    let lam := kktMultipliers Ω 𝒜 aStar bStar
    kktMap Ω 𝒜 (aStar, bStar, lam.1, lam.2) = 0 := by
  intro lam
  obtain ⟨hsph, _⟩ := isBiquadMinimizer_iff.mp hmin
  obtain ⟨ha, hb⟩ := mem_unitSphereProd_iff.mp hsph
  have ha_sq : ⟪aStar, aStar⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hb_sq : ⟪bStar, bStar⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hgradA : gradAF Ω 𝒜 aStar bStar - (2 * lam.1) • aStar = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    let wPerp := w - ⟪aStar, w⟫_ℝ • aStar
    have hwPerp : ⟪aStar, wPerp⟫_ℝ = 0 := by
      simp [wPerp, inner_sub_right, inner_smul_right, ha]
    have hw : w = ⟪aStar, w⟫_ℝ • aStar + wPerp := by simp [wPerp]
    rw [inner_zero_left, hw, inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_gradAF_eq_zero_of_isBiquadMinimizer hmin hwPerp, inner_smul_left,
      inner_smul_left, ha_sq]
    simp only [lam, kktMultipliers, conj_trivial, hwPerp]
    ring
  have hgradB : gradBF Ω 𝒜 aStar bStar - (2 * lam.2) • bStar = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    let wPerp := w - ⟪bStar, w⟫_ℝ • bStar
    have hwPerp : ⟪bStar, wPerp⟫_ℝ = 0 := by
      simp [wPerp, inner_sub_right, inner_smul_right, hb]
    have hw : w = ⟪bStar, w⟫_ℝ • bStar + wPerp := by simp [wPerp]
    rw [inner_zero_left, hw, inner_sub_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_gradBF_eq_zero_of_isBiquadMinimizer hmin hwPerp, inner_smul_left,
      inner_smul_left, hb_sq]
    simp only [lam, kktMultipliers, conj_trivial, hwPerp]
    ring
  ext <;> simp [kktMap, hgradA, hgradB, ha, hb]

/-- Linear map underlying `kktStateJacobian`. -/
noncomputable def kktStateJacobianLinear (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
    (cHat : EuclideanSpace ℝ (Fin n₃)) :
    KKTState n₁ n₂ →ₗ[ℝ] KKTState n₁ n₂ where
  toFun p :=
    let w : Fin n₁ ⊕ Fin n₂ → ℝ := hessianMat Ω aHat bHat cHat *ᵥ Sum.elim p.1.ofLp p.2.1.ofLp
    (WithLp.toLp 2 (w ∘ Sum.inl) - (2 * p.2.2.1) • aHat,
     WithLp.toLp 2 (w ∘ Sum.inr) - (2 * p.2.2.2) • bHat,
     -2 * ⟪aHat, p.1⟫_ℝ,
     -2 * ⟪bHat, p.2.1⟫_ℝ)
  map_add' p q := by
    have hsum : Sum.elim (p.1 + q.1).ofLp (p.2.1 + q.2.1).ofLp =
        Sum.elim p.1.ofLp p.2.1.ofLp + Sum.elim q.1.ofLp q.2.1.ofLp := by
      ext x; rcases x with i | j <;> rfl
    have hmul : hessianMat Ω aHat bHat cHat *ᵥ Sum.elim (p.1 + q.1).ofLp (p.2.1 + q.2.1).ofLp =
        hessianMat Ω aHat bHat cHat *ᵥ Sum.elim p.1.ofLp p.2.1.ofLp +
          hessianMat Ω aHat bHat cHat *ᵥ Sum.elim q.1.ofLp q.2.1.ofLp := by
      rw [hsum, Matrix.mulVec_add]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext i
      change (hessianMat Ω aHat bHat cHat *ᵥ Sum.elim (p.1 + q.1).ofLp (p.2.1 + q.2.1).ofLp)
          (Sum.inl i) - (2 * (p.2.2.1 + q.2.2.1)) * aHat.ofLp i =
        ((hessianMat Ω aHat bHat cHat *ᵥ Sum.elim p.1.ofLp p.2.1.ofLp) (Sum.inl i) -
          (2 * p.2.2.1) * aHat.ofLp i) +
        ((hessianMat Ω aHat bHat cHat *ᵥ Sum.elim q.1.ofLp q.2.1.ofLp) (Sum.inl i) -
          (2 * q.2.2.1) * aHat.ofLp i)
      rw [hmul, Pi.add_apply]; ring
    · ext j
      change (hessianMat Ω aHat bHat cHat *ᵥ Sum.elim (p.1 + q.1).ofLp (p.2.1 + q.2.1).ofLp)
          (Sum.inr j) - (2 * (p.2.2.2 + q.2.2.2)) * bHat.ofLp j =
        ((hessianMat Ω aHat bHat cHat *ᵥ Sum.elim p.1.ofLp p.2.1.ofLp) (Sum.inr j) -
          (2 * p.2.2.2) * bHat.ofLp j) +
        ((hessianMat Ω aHat bHat cHat *ᵥ Sum.elim q.1.ofLp q.2.1.ofLp) (Sum.inr j) -
          (2 * q.2.2.2) * bHat.ofLp j)
      rw [hmul, Pi.add_apply]; ring
    · change -2 * ⟪aHat, p.1 + q.1⟫_ℝ = (-2 * ⟪aHat, p.1⟫_ℝ) + (-2 * ⟪aHat, q.1⟫_ℝ)
      rw [inner_add_right]; ring
    · change -2 * ⟪bHat, p.2.1 + q.2.1⟫_ℝ = (-2 * ⟪bHat, p.2.1⟫_ℝ) + (-2 * ⟪bHat, q.2.1⟫_ℝ)
      rw [inner_add_right]; ring
  map_smul' r p := by
    have hsmul : Sum.elim (r • p.1).ofLp (r • p.2.1).ofLp =
        r • Sum.elim p.1.ofLp p.2.1.ofLp := by
      ext x; rcases x with i | j <;> rfl
    have hmul : hessianMat Ω aHat bHat cHat *ᵥ Sum.elim (r • p.1).ofLp (r • p.2.1).ofLp =
        r • (hessianMat Ω aHat bHat cHat *ᵥ Sum.elim p.1.ofLp p.2.1.ofLp) := by
      rw [hsmul, Matrix.mulVec_smul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext i
      change (hessianMat Ω aHat bHat cHat *ᵥ Sum.elim (r • p.1).ofLp (r • p.2.1).ofLp)
          (Sum.inl i) - (2 * (r * p.2.2.1)) * aHat.ofLp i =
        r * ((hessianMat Ω aHat bHat cHat *ᵥ Sum.elim p.1.ofLp p.2.1.ofLp) (Sum.inl i) -
          (2 * p.2.2.1) * aHat.ofLp i)
      rw [hmul, Pi.smul_apply, smul_eq_mul]; ring
    · ext j
      change (hessianMat Ω aHat bHat cHat *ᵥ Sum.elim (r • p.1).ofLp (r • p.2.1).ofLp)
          (Sum.inr j) - (2 * (r * p.2.2.2)) * bHat.ofLp j =
        r * ((hessianMat Ω aHat bHat cHat *ᵥ Sum.elim p.1.ofLp p.2.1.ofLp) (Sum.inr j) -
          (2 * p.2.2.2) * bHat.ofLp j)
      rw [hmul, Pi.smul_apply, smul_eq_mul]; ring
    · change -2 * ⟪aHat, r • p.1⟫_ℝ = r * (-2 * ⟪aHat, p.1⟫_ℝ)
      rw [inner_smul_right]; ring
    · change -2 * ⟪bHat, r • p.2.1⟫_ℝ = r * (-2 * ⟪bHat, p.2.1⟫_ℝ)
      rw [inner_smul_right]; ring

/-- State Jacobian `J` of `kktMap Ω (rankOneTensor aHat bHat cHat)` at `(aHat, bHat, 0, 0)`
(`main.tex` line 979). -/
noncomputable def kktStateJacobian (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
    (cHat : EuclideanSpace ℝ (Fin n₃)) :
    KKTState n₁ n₂ →L[ℝ] KKTState n₁ n₂ :=
  (kktStateJacobianLinear Ω aHat bHat cHat).toContinuousLinearMap

private noncomputable def zVecSumLinear (aHat : EuclideanSpace ℝ (Fin n₁))
    (bHat : EuclideanSpace ℝ (Fin n₂)) (cHat : EuclideanSpace ℝ (Fin n₃))
    (p q : Fin n₁ × Fin n₂) (k : Fin n₃) : KKTState n₁ n₂ →L[ℝ] ℝ :=
  (1 / √2 : ℝ) •
    ((innerSL ℝ (WithLp.toLp 2 ((zVec aHat bHat cHat p q k).ofLp ∘ Sum.inl))).comp
        (ContinuousLinearMap.fst ℝ _ _) +
      (innerSL ℝ (WithLp.toLp 2 ((zVec aHat bHat cHat p q k).ofLp ∘ Sum.inr))).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

private theorem zVecSumLinear_apply (aHat : EuclideanSpace ℝ (Fin n₁))
    (bHat : EuclideanSpace ℝ (Fin n₂)) (cHat : EuclideanSpace ℝ (Fin n₃))
    (p q : Fin n₁ × Fin n₂) (k : Fin n₃) (x : KKTState n₁ n₂) :
    zVecSumLinear aHat bHat cHat p q k x =
      (1 / √2 : ℝ) *
        ⟪zVec aHat bHat cHat p q k, WithLp.toLp 2 (Sum.elim x.1.ofLp x.2.1.ofLp)⟫_ℝ := by
  simp only [zVecSumLinear, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

/-- Fréchet differentiability of `x ↦ kktMap Ω (rankOneTensor aHat bHat cHat) x` at
`(aHat, bHat, 0, 0)` with derivative `kktStateJacobian Ω aHat bHat cHat`. -/
theorem hasFDerivAt_kktMap_state (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃))
    (aHat : EuclideanSpace ℝ (Fin n₁)) (bHat : EuclideanSpace ℝ (Fin n₂))
    (cHat : EuclideanSpace ℝ (Fin n₃)) :
    HasFDerivAt (fun x : KKTState n₁ n₂ ↦ kktMap Ω (rankOneTensor aHat bHat cHat) x)
      (kktStateJacobian Ω aHat bHat cHat) (aHat, bHat, 0, 0) := by
  let 𝒜Hat := rankOneTensor aHat bHat cHat
  let xHat : KKTState n₁ n₂ := (aHat, bHat, 0, 0)
  have hdphi (p q : Fin n₁ × Fin n₂) (k : Fin n₃) :
      HasFDerivAt (fun x : KKTState n₁ n₂ ↦ phiVal 𝒜Hat p q k x.1 x.2.1)
        (zVecSumLinear aHat bHat cHat p q k) xHat := by
    have hsub : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ (x.1, x.2.1))
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) xHat :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp xHat hasFDerivAt_snd)
    have hpair := (hasFDerivAt_phiVal_pair 𝒜Hat p q k aHat bHat).comp xHat hsub
    refine hpair.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
    rw [zVecSumLinear_apply, inner_zVec_sumElim]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, PiLp.proj_apply, smul_eq_mul, 𝒜Hat, rankOneTensor_apply]
    have h2 : √2 ≠ 0 := by positivity
    field_simp
    ring
  have hnormA : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ 1 - ‖x.1‖ ^ 2)
      ((-2 : ℝ) • (innerSL ℝ aHat).comp (ContinuousLinearMap.fst ℝ _ _)) xHat := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, sq]
    have hsum : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ ∑ i : Fin n₁, x.1.ofLp i * x.1.ofLp i)
        (∑ i : Fin n₁, (2 * aHat.ofLp i) •
          ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _))) xHat := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hi := ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt
        (x := xHat)
      refine (hi.mul hi).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
      simp only [xHat, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', PiLp.proj_apply, smul_eq_mul]
      ring
    refine (hsum.const_sub (1 : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
    simp only [neg_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', innerSL_apply_apply, PiLp.proj_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hnormB : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ 1 - ‖x.2.1‖ ^ 2)
      ((-2 : ℝ) • (innerSL ℝ bHat).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      xHat := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, sq]
    have hsum : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ ∑ j : Fin n₂, x.2.1.ofLp j * x.2.1.ofLp j)
        (∑ j : Fin n₂, (2 * bHat.ofLp j) •
          (((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)).comp
            (ContinuousLinearMap.snd ℝ _ _))) xHat := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hj := (((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt (x := xHat)
      refine (hj.mul hj).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
      simp only [xHat, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul]
      ring
    refine (hsum.const_sub (1 : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
    simp only [neg_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      PiLp.proj_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  let toL2A : (Fin n₁ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n₁) :=
    (WithLp.linearEquiv 2 ℝ (Fin n₁ → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let toL2B : (Fin n₂ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n₂) :=
    (WithLp.linearEquiv 2 ℝ (Fin n₂ → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have htoL2A (f : Fin n₁ → ℝ) (i : Fin n₁) : (toL2A f).ofLp i = f i := rfl
  have htoL2B (f : Fin n₂ → ℝ) (j : Fin n₂) : (toL2B f).ofLp j = f j := rfl
  let dGradACoord (i : Fin n₁) : KKTState n₁ n₂ →L[ℝ] ℝ :=
    ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k,
      (2 * (𝒜Hat.ofLp (pq.1.1, pq.1.2, k) * bHat.ofLp pq.2.2 *
          (Pi.single pq.2.1 (1 : ℝ) : Fin n₁ → ℝ) i -
        𝒜Hat.ofLp (pq.2.1, pq.2.2, k) * bHat.ofLp pq.1.2 *
          (Pi.single pq.1.1 (1 : ℝ) : Fin n₁ → ℝ) i)) •
      zVecSumLinear aHat bHat cHat pq.1 pq.2 k
  have hgradA : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ gradAF Ω 𝒜Hat x.1 x.2.1 - (2 * x.2.2.1) • x.1)
      (toL2A.comp (ContinuousLinearMap.pi dGradACoord) -
        (2 : ℝ) • ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
            aHat)
      xHat := by
    have hcoord (i : Fin n₁) : HasFDerivAt
        (fun x : KKTState n₁ n₂ ↦ (gradAF Ω 𝒜Hat x.1 x.2.1).ofLp i)
        (dGradACoord i) xHat := by
      dsimp only [dGradACoord]
      refine HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        HasFDerivAt.fun_sum fun pq (_ : pq ∈ sliceOrderedPairs Ω k) ↦ ?_
      have hg : HasFDerivAt (fun x : KKTState n₁ n₂ ↦
          𝒜Hat.ofLp (pq.1.1, pq.1.2, k) * x.2.1.ofLp pq.2.2 *
              (Pi.single pq.2.1 (1 : ℝ) : Fin n₁ → ℝ) i -
            𝒜Hat.ofLp (pq.2.1, pq.2.2, k) * x.2.1.ofLp pq.1.2 *
              (Pi.single pq.1.1 (1 : ℝ) : Fin n₁ → ℝ) i)
          ((𝒜Hat.ofLp (pq.1.1, pq.1.2, k) * (Pi.single pq.2.1 (1 : ℝ) : Fin n₁ → ℝ) i) •
              ((EuclideanSpace.proj pq.2.2).comp (ContinuousLinearMap.fst ℝ _ _)).comp
                (ContinuousLinearMap.snd ℝ _ _) -
            (𝒜Hat.ofLp (pq.2.1, pq.2.2, k) * (Pi.single pq.1.1 (1 : ℝ) : Fin n₁ → ℝ) i) •
              ((EuclideanSpace.proj pq.1.2).comp (ContinuousLinearMap.fst ℝ _ _)).comp
                (ContinuousLinearMap.snd ℝ _ _))
          xHat := by
        have hq2 := (((EuclideanSpace.proj pq.2.2).comp (ContinuousLinearMap.fst ℝ _ _)).comp
          (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt (x := xHat) |>.const_mul
          (𝒜Hat.ofLp (pq.1.1, pq.1.2, k)) |>.mul_const ((Pi.single pq.2.1 (1 : ℝ) : Fin n₁ → ℝ) i)
        have hp2 := (((EuclideanSpace.proj pq.1.2).comp (ContinuousLinearMap.fst ℝ _ _)).comp
          (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt (x := xHat) |>.const_mul
          (𝒜Hat.ofLp (pq.2.1, pq.2.2, k)) |>.mul_const ((Pi.single pq.1.1 (1 : ℝ) : Fin n₁ → ℝ) i)
        refine (hq2.sub hp2).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
        simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul]
        ring
      have hprod := ((hdphi pq.1 pq.2 k).const_mul (2 : ℝ)).mul hg
      have hphi0 : phiVal 𝒜Hat pq.1 pq.2 k aHat bHat = 0 := by simp [𝒜Hat]
      refine hprod.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
      simp only [xHat, hphi0, smul_apply, mul_zero, zero_smul, zero_add, smul_eq_mul]
      ring
    have hvec : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ gradAF Ω 𝒜Hat x.1 x.2.1)
        (toL2A.comp (ContinuousLinearMap.pi dGradACoord)) xHat :=
      toL2A.hasFDerivAt.comp xHat (hasFDerivAt_pi.mpr hcoord)
    have hlam : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ (2 * x.2.2.1) • x.1)
        ((2 : ℝ) • ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
            aHat)
        xHat := by
      have hsnd1 : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ x.2)
          (ContinuousLinearMap.snd ℝ _ _) xHat := hasFDerivAt_snd
      have hsnd2 : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ x.2.2)
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) xHat :=
        hasFDerivAt_snd.comp xHat hsnd1
      have h1 := (hasFDerivAt_fst.comp xHat hsnd2).const_mul (2 : ℝ)
      refine (h1.smul hasFDerivAt_fst).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
      simp only [xHat, Function.comp_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smulRight_apply, mul_zero, zero_smul, zero_add, smul_eq_mul, smul_smul]
    exact hvec.sub hlam
  let dGradBCoord (j : Fin n₂) : KKTState n₁ n₂ →L[ℝ] ℝ :=
    ∑ k : Fin n₃, ∑ pq ∈ sliceOrderedPairs Ω k,
      (2 * (𝒜Hat.ofLp (pq.1.1, pq.1.2, k) * aHat.ofLp pq.2.1 *
          (Pi.single pq.2.2 (1 : ℝ) : Fin n₂ → ℝ) j -
        𝒜Hat.ofLp (pq.2.1, pq.2.2, k) * aHat.ofLp pq.1.1 *
          (Pi.single pq.1.2 (1 : ℝ) : Fin n₂ → ℝ) j)) •
      zVecSumLinear aHat bHat cHat pq.1 pq.2 k
  have hgradB : HasFDerivAt
      (fun x : KKTState n₁ n₂ ↦ gradBF Ω 𝒜Hat x.1 x.2.1 - (2 * x.2.2.2) • x.2.1)
      (toL2B.comp (ContinuousLinearMap.pi dGradBCoord) -
        (2 : ℝ) • ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
            bHat)
      xHat := by
    have hcoord (j : Fin n₂) : HasFDerivAt
        (fun x : KKTState n₁ n₂ ↦ (gradBF Ω 𝒜Hat x.1 x.2.1).ofLp j)
        (dGradBCoord j) xHat := by
      dsimp only [dGradBCoord]
      refine HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        HasFDerivAt.fun_sum fun pq (_ : pq ∈ sliceOrderedPairs Ω k) ↦ ?_
      have hg : HasFDerivAt (fun x : KKTState n₁ n₂ ↦
          𝒜Hat.ofLp (pq.1.1, pq.1.2, k) * x.1.ofLp pq.2.1 *
              (Pi.single pq.2.2 (1 : ℝ) : Fin n₂ → ℝ) j -
            𝒜Hat.ofLp (pq.2.1, pq.2.2, k) * x.1.ofLp pq.1.1 *
              (Pi.single pq.1.2 (1 : ℝ) : Fin n₂ → ℝ) j)
          ((𝒜Hat.ofLp (pq.1.1, pq.1.2, k) * (Pi.single pq.2.2 (1 : ℝ) : Fin n₂ → ℝ) j) •
              ((EuclideanSpace.proj pq.2.1).comp (ContinuousLinearMap.fst ℝ _ _)) -
            (𝒜Hat.ofLp (pq.2.1, pq.2.2, k) * (Pi.single pq.1.2 (1 : ℝ) : Fin n₂ → ℝ) j) •
              ((EuclideanSpace.proj pq.1.1).comp (ContinuousLinearMap.fst ℝ _ _)))
          xHat := by
        have hq1 := ((EuclideanSpace.proj pq.2.1).comp
          (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt (x := xHat) |>.const_mul
          (𝒜Hat.ofLp (pq.1.1, pq.1.2, k)) |>.mul_const ((Pi.single pq.2.2 (1 : ℝ) : Fin n₂ → ℝ) j)
        have hp1 := ((EuclideanSpace.proj pq.1.1).comp
          (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt (x := xHat) |>.const_mul
          (𝒜Hat.ofLp (pq.2.1, pq.2.2, k)) |>.mul_const ((Pi.single pq.1.2 (1 : ℝ) : Fin n₂ → ℝ) j)
        refine (hq1.sub hp1).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
        simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', PiLp.proj_apply, smul_eq_mul]
        ring
      have hprod := ((hdphi pq.1 pq.2 k).const_mul (2 : ℝ)).mul hg
      have hphi0 : phiVal 𝒜Hat pq.1 pq.2 k aHat bHat = 0 := by simp [𝒜Hat]
      refine hprod.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
      simp only [xHat, hphi0, smul_apply, mul_zero, zero_smul, zero_add, smul_eq_mul]
      ring
    have hvec : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ gradBF Ω 𝒜Hat x.1 x.2.1)
        (toL2B.comp (ContinuousLinearMap.pi dGradBCoord)) xHat :=
      toL2B.hasFDerivAt.comp xHat (hasFDerivAt_pi.mpr hcoord)
    have hlam : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ (2 * x.2.2.2) • x.2.1)
        ((2 : ℝ) • ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight
            bHat)
        xHat := by
      have hsnd1 : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ x.2)
          (ContinuousLinearMap.snd ℝ _ _) xHat := hasFDerivAt_snd
      have hsnd2 : HasFDerivAt (fun x : KKTState n₁ n₂ ↦ x.2.2)
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) xHat :=
        hasFDerivAt_snd.comp xHat hsnd1
      have h2 := (hasFDerivAt_snd.comp xHat hsnd2).const_mul (2 : ℝ)
      refine (h2.smul (hasFDerivAt_fst.comp xHat hsnd1)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
      simp only [xHat, Function.comp_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, mul_zero, zero_smul,
        zero_add, smul_eq_mul, smul_smul]
    exact hvec.sub hlam
  refine (hgradA.prodMk (hgradB.prodMk (hnormA.prodMk hnormB))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, v, h₁, h₂⟩ ↦ ?_
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ext i
    simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
      PiLp.sub_apply, htoL2A, ContinuousLinearMap.pi_apply, dGradACoord, sum_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, kktStateJacobian,
      LinearMap.coe_toContinuousLinearMap', kktStateJacobianLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp_apply, hessianMat_def, Matrix.mulVec,
      dotProduct, zVecSumLinear_apply, inner_zVec_sumElim, 𝒜Hat, rankOneTensor_apply,
      smul_eq_mul]
    simp_rw [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    have h2 : √2 ≠ 0 := by positivity
    congr 1
    · conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext k; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
      have hdot : ∑ x : Fin n₁ ⊕ Fin n₂,
          (zVec aHat bHat cHat pq.1 pq.2 k).ofLp x * Sum.elim u.ofLp v.ofLp x =
          ⟪zVec aHat bHat cHat pq.1 pq.2 k, WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)⟫_ℝ := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hdot, inner_zVec_sumElim, zVec_apply_inl]
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · rw [smul_smul]
  · ext j
    simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
      PiLp.sub_apply, htoL2B, ContinuousLinearMap.pi_apply, dGradBCoord, sum_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, kktStateJacobian,
      LinearMap.coe_toContinuousLinearMap', kktStateJacobianLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp_apply, hessianMat_def, Matrix.mulVec,
      dotProduct, zVecSumLinear_apply, inner_zVec_sumElim, 𝒜Hat, rankOneTensor_apply,
      smul_eq_mul]
    simp_rw [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    have h2 : √2 ≠ 0 := by positivity
    congr 1
    · conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext k; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
      have hdot : ∑ x : Fin n₁ ⊕ Fin n₂,
          (zVec aHat bHat cHat pq.1 pq.2 k).ofLp x * Sum.elim u.ofLp v.ofLp x =
          ⟪zVec aHat bHat cHat pq.1 pq.2 k, WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)⟫_ℝ := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hdot, inner_zVec_sumElim, zVec_apply_inr]
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    · rw [smul_smul]
  · rfl
  · rfl

/-- Nonsingularity of `kktStateJacobian Ω aHat bHat cHat` whenever `‖aHat‖ = ‖bHat‖ = 1` and
`HasFullRankZ Ω aHat bHat cHat` (`main.tex` lines 986–1003). -/
theorem kktStateJacobian_injective
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {aHat : EuclideanSpace ℝ (Fin n₁)}
    {bHat : EuclideanSpace ℝ (Fin n₂)} {cHat : EuclideanSpace ℝ (Fin n₃)}
    (ha : ‖aHat‖ = 1) (hb : ‖bHat‖ = 1) (hrank : HasFullRankZ Ω aHat bHat cHat) :
    Function.Injective (kktStateJacobian Ω aHat bHat cHat) := by
  have hinj : Function.Injective (kktStateJacobian Ω aHat bHat cHat).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨u, v, h₁, h₂⟩ hp
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, kktStateJacobian,
      LinearMap.coe_toContinuousLinearMap', kktStateJacobianLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.mk_eq_zero] at hp
    rcases hp with ⟨hp1, hp2, hp3, hp4⟩
    have hu_orth : ⟪aHat, u⟫_ℝ = 0 := by linarith
    have hv_orth : ⟪bHat, v⟫_ℝ = 0 := by linarith
    let w : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim u.ofLp v.ofLp
    have hquad : w ⬝ᵥ (hessianMat Ω aHat bHat cHat *ᵥ w) = 0 := by
      have h1 : ⟪WithLp.toLp 2 ((hessianMat Ω aHat bHat cHat *ᵥ w) ∘ Sum.inl), u⟫_ℝ = 0 := by
        rw [sub_eq_zero.mp hp1, inner_smul_left, hu_orth, mul_zero]
      have h2 : ⟪WithLp.toLp 2 ((hessianMat Ω aHat bHat cHat *ᵥ w) ∘ Sum.inr), v⟫_ℝ = 0 := by
        rw [sub_eq_zero.mp hp2, inner_smul_left, hv_orth, mul_zero]
      have hsum : w ⬝ᵥ (hessianMat Ω aHat bHat cHat *ᵥ w) =
          ⟪WithLp.toLp 2 ((hessianMat Ω aHat bHat cHat *ᵥ w) ∘ Sum.inl), u⟫_ℝ +
            ⟪WithLp.toLp 2 ((hessianMat Ω aHat bHat cHat *ᵥ w) ∘ Sum.inr), v⟫_ℝ := by
        simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Function.comp_apply]
      rw [hsum, h1, h2, add_zero]
    rw [hessianMat_dotProduct_mulVec_eq_zero_iff] at hquad
    rw [hasFullRankZ_iff] at hrank
    have huv := hrank u v (fun k pq hpq ↦ by
      have hdot := hquad k pq hpq
      simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial] at hdot ⊢
      refine (congrArg₂ (· + ·) ?_ ?_).symm.trans hdot <;>
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) hu_orth hv_orth
    rcases huv with ⟨rfl, rfl⟩
    have hw0 : hessianMat Ω aHat bHat cHat *ᵥ Sum.elim (0 : EuclideanSpace ℝ (Fin n₁)).ofLp
        (0 : EuclideanSpace ℝ (Fin n₂)).ofLp = 0 := by
      have : Sum.elim (0 : EuclideanSpace ℝ (Fin n₁)).ofLp
          (0 : EuclideanSpace ℝ (Fin n₂)).ofLp = 0 := by
        ext x; rcases x with i | j <;> rfl
      rw [this, Matrix.mulVec_zero]
    rw [hw0] at hp1 hp2
    have hh1 : h₁ = 0 := by
      have : (2 * h₁) • aHat = 0 := by simpa [sub_eq_zero] using hp1.symm
      rcases smul_eq_zero.mp this with h | h
      · linarith
      · simp [h] at ha
    have hh2 : h₂ = 0 := by
      have : (2 * h₂) • bHat = 0 := by simpa [sub_eq_zero] using hp2.symm
      rcases smul_eq_zero.mp this with h | h
      · linarith
      · simp [h] at hb
    simp [hh1, hh2]
  exact hinj

end KKTSystem

end Papers.arxiv_2504_00398
