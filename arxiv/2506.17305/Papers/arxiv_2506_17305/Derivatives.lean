module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova, Julien
   Ugon, "KKT-based optimality conditions for neural network approximation", arXiv:2506.17305,
   https://arxiv.org/abs/2506.17305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17305.Models
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Fréchet Derivatives, Feature Gradients, and Unconditional MFCQ

Formalization of the smooth calculus and Mangasarian–Fromovitz Constraint Qualification (MFCQ)
foundations for Section 3 of Vinesha Peiris, Nadezda Sukhorukova, and Julien Ugon,
*KKT-based optimality conditions for neural network approximation* (`arXiv:2506.17305v1`):

1. **Epigraph constraint Fréchet derivatives & unconditional MFCQ**: explicit Fréchet derivatives
   of the uniform and Manhattan epigraph inequality constraints and unconditional
   `Optimization.NonlinearProgram.HasMFCQ` proofs certified by strict epigraph lifting.
2. **Feature gradients**: parameter-space feature gradients `featureGradNoHidden` and
   `featureGradSingleHidden` appearing in the KKT stationarity systems.
3. **Network Fréchet derivatives, `C^1` regularity, and network MFCQ**: `HasFDerivAt`,
   `fderiv` evaluation formulas, `ContDiffAt ℝ 1` smoothness, and unconditional `HasMFCQ`
   for `uniformNoHiddenNLP`, `uniformSingleHiddenNLP`, `manhattanNoHiddenNLP`, and
   `manhattanSingleHiddenNLP`.

## Main declarations

- `Papers.arxiv_2506_17305.hasFDerivAt_uniformInl`,
  `Papers.arxiv_2506_17305.hasFDerivAt_uniformInr`,
  `Papers.arxiv_2506_17305.hasFDerivAt_manhattanInl`,
  `Papers.arxiv_2506_17305.hasFDerivAt_manhattanInr`,
  `Papers.arxiv_2506_17305.uniformEpigraphNLP_hasMFCQ`,
  `Papers.arxiv_2506_17305.manhattanEpigraphNLP_hasMFCQ`.
- `Papers.arxiv_2506_17305.featureGradNoHidden`,
  `Papers.arxiv_2506_17305.featureGradSingleHidden`.
- `Papers.arxiv_2506_17305.hasFDerivAt_evalNoHidden`,
  `Papers.arxiv_2506_17305.fderiv_evalNoHidden_apply`,
  `Papers.arxiv_2506_17305.hasFDerivAt_evalSingleHidden`,
  `Papers.arxiv_2506_17305.fderiv_evalSingleHidden_apply`,
  `Papers.arxiv_2506_17305.contDiffAt_evalNoHidden`,
  `Papers.arxiv_2506_17305.contDiffAt_evalSingleHidden`.
- `Papers.arxiv_2506_17305.uniformNoHiddenNLP_hasMFCQ`,
  `Papers.arxiv_2506_17305.uniformSingleHiddenNLP_hasMFCQ`,
  `Papers.arxiv_2506_17305.manhattanNoHiddenNLP_hasMFCQ`,
  `Papers.arxiv_2506_17305.manhattanSingleHiddenNLP_hasMFCQ`.

## Source correspondence

- `\label{eq:free_disc_c0nstraints_uniform}` and Section 3.1 MFCQ: `hasFDerivAt_uniformInl`,
  `hasFDerivAt_uniformInr`, `uniformEpigraphNLP_hasMFCQ`, `uniformNoHiddenNLP_hasMFCQ`,
  `uniformSingleHiddenNLP_hasMFCQ`.
- `\label{eq:free_disc_c0nstraints_l11}` and Section 3.2 MFCQ: `hasFDerivAt_manhattanInl`,
  `hasFDerivAt_manhattanInr`, `manhattanEpigraphNLP_hasMFCQ`, `manhattanNoHiddenNLP_hasMFCQ`,
  `manhattanSingleHiddenNLP_hasMFCQ`.
- `\label{eq:KKT1}`, `\label{eq:KKT3hidden}`:
  `featureGradNoHidden`, `featureGradSingleHidden`, `hasFDerivAt_evalNoHidden`,
  `fderiv_evalNoHidden_apply`, `hasFDerivAt_evalSingleHidden`, `fderiv_evalSingleHidden_apply`,
  `contDiffAt_evalNoHidden`, `contDiffAt_evalSingleHidden`.

## Formalization notes

See `Papers/arxiv_2506_17305/README.md` (`## Formalization Notes`) for Section 3 notes.
-/

@[expose] public section

open Filter Set Topology BigOperators
open Optimization

namespace Papers.arxiv_2506_17305

/-! ### 1. Epigraph Constraint Fréchet Derivatives and Unconditional MFCQ -/

section EpigraphDerivatives
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {N : ℕ}

/-- Fréchet derivative of `xz ↦ xz.2 - (F xz.1 i - y i)` at `(x, z)`
when `HasFDerivAt (F · i) F' x`. -/
lemma hasFDerivAt_uniformInl {F : P → Fin N → ℝ} {y : Fin N → ℝ} {x : P} {z : ℝ} {i : Fin N}
    {F' : StrongDual ℝ P} (hF : HasFDerivAt (fun p ↦ F p i) F' x) :
    HasFDerivAt ((uniformEpigraphNLP F y).ineqCon (Sum.inl i))
      (ContinuousLinearMap.snd ℝ P ℝ - F'.comp (ContinuousLinearMap.fst ℝ P ℝ)) (x, z) := by
  have h1 : HasFDerivAt (fun xz : P × ℝ ↦ xz.2) (ContinuousLinearMap.snd ℝ P ℝ) (x, z) :=
    hasFDerivAt_snd
  have hF' : HasFDerivAt (fun p ↦ F p i) F' (Prod.fst (x, z)) := hF
  have h2 : HasFDerivAt (fun xz : P × ℝ ↦ F xz.1 i - y i)
      (F'.comp (ContinuousLinearMap.fst ℝ P ℝ)) (x, z) :=
    (hF'.comp (x, z) hasFDerivAt_fst).sub_const (y i)
  exact h1.sub h2

/-- Fréchet derivative of `xz ↦ xz.2 - (y i - F xz.1 i)` at `(x, z)`
when `HasFDerivAt (F · i) F' x`. -/
lemma hasFDerivAt_uniformInr {F : P → Fin N → ℝ} {y : Fin N → ℝ} {x : P} {z : ℝ} {i : Fin N}
    {F' : StrongDual ℝ P} (hF : HasFDerivAt (fun p ↦ F p i) F' x) :
    HasFDerivAt ((uniformEpigraphNLP F y).ineqCon (Sum.inr i))
      (ContinuousLinearMap.snd ℝ P ℝ + F'.comp (ContinuousLinearMap.fst ℝ P ℝ)) (x, z) := by
  have h1 : HasFDerivAt (fun xz : P × ℝ ↦ xz.2) (ContinuousLinearMap.snd ℝ P ℝ) (x, z) :=
    hasFDerivAt_snd
  have hF' : HasFDerivAt (fun p ↦ F p i) F' (Prod.fst (x, z)) := hF
  have h2 : HasFDerivAt (fun xz : P × ℝ ↦ y i - F xz.1 i)
      (-(F'.comp (ContinuousLinearMap.fst ℝ P ℝ))) (x, z) :=
    (hF'.comp (x, z) hasFDerivAt_fst).const_sub (y i)
  exact (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ by simp [sub_eq_add_neg])

/-- Fréchet derivative of `xz ↦ xz.2 i - (F xz.1 i - y i)` at `(x, z)`
when `HasFDerivAt (F · i) F' x`. -/
lemma hasFDerivAt_manhattanInl {F : P → Fin N → ℝ} {y : Fin N → ℝ} {x : P} {z : Fin N → ℝ}
    {i : Fin N} {F' : StrongDual ℝ P} (hF : HasFDerivAt (fun p ↦ F p i) F' x) :
    HasFDerivAt ((manhattanEpigraphNLP F y).ineqCon (Sum.inl i))
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ P (Fin N → ℝ)) -
        F'.comp (ContinuousLinearMap.fst ℝ P (Fin N → ℝ))) (x, z) := by
  have hp : HasFDerivAt (fun v : Fin N → ℝ ↦ v i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i) (Prod.snd (x, z)) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i).hasFDerivAt
  have h1 : HasFDerivAt (fun xz : P × (Fin N → ℝ) ↦ xz.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ P (Fin N → ℝ))) (x, z) :=
    hp.comp (x, z) hasFDerivAt_snd
  have hF' : HasFDerivAt (fun p ↦ F p i) F' (Prod.fst (x, z)) := hF
  have h2 : HasFDerivAt (fun xz : P × (Fin N → ℝ) ↦ F xz.1 i - y i)
      (F'.comp (ContinuousLinearMap.fst ℝ P (Fin N → ℝ))) (x, z) :=
    (hF'.comp (x, z) hasFDerivAt_fst).sub_const (y i)
  exact h1.sub h2

/-- Fréchet derivative of `xz ↦ xz.2 i - (y i - F xz.1 i)` at `(x, z)`
when `HasFDerivAt (F · i) F' x`. -/
lemma hasFDerivAt_manhattanInr {F : P → Fin N → ℝ} {y : Fin N → ℝ} {x : P} {z : Fin N → ℝ}
    {i : Fin N} {F' : StrongDual ℝ P} (hF : HasFDerivAt (fun p ↦ F p i) F' x) :
    HasFDerivAt ((manhattanEpigraphNLP F y).ineqCon (Sum.inr i))
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ P (Fin N → ℝ)) +
        F'.comp (ContinuousLinearMap.fst ℝ P (Fin N → ℝ))) (x, z) := by
  have hp : HasFDerivAt (fun v : Fin N → ℝ ↦ v i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i) (Prod.snd (x, z)) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i).hasFDerivAt
  have h1 : HasFDerivAt (fun xz : P × (Fin N → ℝ) ↦ xz.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ P (Fin N → ℝ))) (x, z) :=
    hp.comp (x, z) hasFDerivAt_snd
  have hF' : HasFDerivAt (fun p ↦ F p i) F' (Prod.fst (x, z)) := hF
  have h2 : HasFDerivAt (fun xz : P × (Fin N → ℝ) ↦ y i - F xz.1 i)
      (-(F'.comp (ContinuousLinearMap.fst ℝ P (Fin N → ℝ)))) (x, z) :=
    (hF'.comp (x, z) hasFDerivAt_fst).const_sub (y i)
  exact (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ by simp [sub_eq_add_neg])

/-- Unconditional MFCQ for `uniformEpigraphNLP` at every point `(x, z)` where `F · i` is
differentiable at `x`, certified by the strict epigraph-lifting direction `d = (0, 1)`. -/
theorem uniformEpigraphNLP_hasMFCQ (F : P → Fin N → ℝ) (y : Fin N → ℝ) {x : P} (z : ℝ)
    (hF : ∀ i : Fin N, DifferentiableAt ℝ (fun p ↦ F p i) x) :
    (uniformEpigraphNLP F y).HasMFCQ (x, z) := by
  rw [NonlinearProgram.hasMFCQ_iff]
  refine ⟨linearIndependent_empty_type, (0, 1), fun i ↦ isEmptyElim i, ?_⟩
  rintro (i | i) _
  · rw [(hasFDerivAt_uniformInl (hF i).hasFDerivAt).fderiv]
    simp
  · rw [(hasFDerivAt_uniformInr (hF i).hasFDerivAt).fderiv]
    simp

/-- Unconditional MFCQ for `manhattanEpigraphNLP` at every point `(x, z)` where `F · i` is
differentiable at `x`, certified by `d = (0, fun _ ↦ 1)`. -/
theorem manhattanEpigraphNLP_hasMFCQ (F : P → Fin N → ℝ) (y : Fin N → ℝ) {x : P} (z : Fin N → ℝ)
    (hF : ∀ i : Fin N, DifferentiableAt ℝ (fun p ↦ F p i) x) :
    (manhattanEpigraphNLP F y).HasMFCQ (x, z) := by
  rw [NonlinearProgram.hasMFCQ_iff]
  refine ⟨linearIndependent_empty_type, (0, fun _ ↦ 1), fun i ↦ isEmptyElim i, ?_⟩
  rintro (i | i) _
  · rw [(hasFDerivAt_manhattanInl (hF i).hasFDerivAt).fderiv]
    simp
  · rw [(hasFDerivAt_manhattanInr (hF i).hasFDerivAt).fderiv]
    simp

end EpigraphDerivatives

/-! ### 2. Feature Gradients, Network Fréchet Derivatives, and Regularity -/

/-- Feature gradient `(σ'(⟨w, x⟩ + w₀) • x, σ'(⟨w, x⟩ + w₀))` in `Param0 d` corresponding to
`[1; T_i] σ'(w T_i + w₀)` in `\label{eq:KKT1}` and `\label{eq:KKT3}`. -/
def featureGradNoHidden {d : ℕ} (σ' : ℝ → ℝ) (p : Param0 d) (x : Fin d → ℝ) : Param0 d :=
  let s := σ' (affineNoHidden p x)
  (fun k ↦ s * x k, s)

@[simp, grind =]
lemma featureGradNoHidden_fst {d : ℕ} (σ' : ℝ → ℝ) (p : Param0 d) (x : Fin d → ℝ) (k : Fin d) :
    (featureGradNoHidden σ' p x).1 k = σ' (affineNoHidden p x) * x k := rfl

@[simp, grind =]
lemma featureGradNoHidden_snd {d : ℕ} (σ' : ℝ → ℝ) (p : Param0 d) (x : Fin d → ℝ) :
    (featureGradNoHidden σ' p x).2 = σ' (affineNoHidden p x) := rfl

/-- Feature gradient in `Param1 d n` corresponding to
`[a_1 [1; T_i] σ'(w^1 T_i + w₀^1); ...; a_n [1; T_i] σ'(w^n T_i + w₀^n);
  σ(w^1 T_i + w₀^1); ...; σ(w^n T_i + w₀^n)]`
in `\label{eq:KKTsingle}` and `\label{eq:KKT3hidden}`. -/
def featureGradSingleHidden {d n : ℕ} (σ σ' : ℝ → ℝ) (p : Param1 d n) (x : Fin d → ℝ) :
    Param1 d n :=
  ((fun j k ↦ p.2 j * σ' (affineHiddenUnit p j x) * x k,
    fun j ↦ p.2 j * σ' (affineHiddenUnit p j x)),
   fun j ↦ σ (affineHiddenUnit p j x))

@[simp, grind =]
lemma featureGradSingleHidden_fst_fst {d n : ℕ} (σ σ' : ℝ → ℝ) (p : Param1 d n) (x : Fin d → ℝ)
    (j : Fin n) (k : Fin d) :
    (featureGradSingleHidden σ σ' p x).1.1 j k =
      p.2 j * σ' (affineHiddenUnit p j x) * x k := rfl

@[simp, grind =]
lemma featureGradSingleHidden_fst_snd {d n : ℕ} (σ σ' : ℝ → ℝ) (p : Param1 d n) (x : Fin d → ℝ)
    (j : Fin n) :
    (featureGradSingleHidden σ σ' p x).1.2 j = p.2 j * σ' (affineHiddenUnit p j x) := rfl

@[simp, grind =]
lemma featureGradSingleHidden_snd {d n : ℕ} (σ σ' : ℝ → ℝ) (p : Param1 d n) (x : Fin d → ℝ)
    (j : Fin n) :
    (featureGradSingleHidden σ σ' p x).2 j = σ (affineHiddenUnit p j x) := rfl

/-- Fréchet derivative of `p ↦ evalNoHidden σ p x` at `p : Param0 d`. -/
theorem hasFDerivAt_evalNoHidden {d : ℕ} {σ : ℝ → ℝ} {σ' : ℝ} {p : Param0 d} {x : Fin d → ℝ}
    (hσ : HasDerivAt σ σ' (affineNoHidden p x)) :
    HasFDerivAt (fun q : Param0 d ↦ evalNoHidden σ q x)
      (σ' • ((∑ k : Fin d, x k •
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
          (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)) +
        ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ)) p := by
  have hlin : HasFDerivAt (fun q : Param0 d ↦ affineNoHidden q x)
      ((∑ k : Fin d, x k •
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
          (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)) +
        ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ) p := by
    have hsum : HasFDerivAt (fun q : Param0 d ↦ ∑ k : Fin d, q.1 k * x k)
        (∑ k : Fin d, x k •
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
            (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)) p := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hk : HasFDerivAt (fun q : Param0 d ↦ q.1 k)
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
            (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)) p :=
        HasFDerivAt.comp (x := p)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).hasFDerivAt
          hasFDerivAt_fst
      simpa [mul_comm] using hk.mul_const (x k)
    exact hsum.add hasFDerivAt_snd
  have hcomp := HasDerivAt.comp_hasFDerivAt p hσ hlin
  simpa only [Function.comp_def, ← evalNoHidden_apply] using hcomp

/-- Evaluation of `fderiv ℝ (fun q ↦ evalNoHidden σ q x) p` on tangent vector `dp : Param0 d`. -/
theorem fderiv_evalNoHidden_apply {d : ℕ} {σ : ℝ → ℝ} {σ' : ℝ} {p : Param0 d} {x : Fin d → ℝ}
    (hσ : HasDerivAt σ σ' (affineNoHidden p x)) (dp : Param0 d) :
    fderiv ℝ (fun q : Param0 d ↦ evalNoHidden σ q x) p dp =
      σ' * ((∑ k : Fin d, dp.1 k * x k) + dp.2) := by
  rw [(hasFDerivAt_evalNoHidden hσ).fderiv]
  simp only [smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hmul : (∑ k : Fin d, x k * dp.1 k) = ∑ k : Fin d, dp.1 k * x k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hmul]

/-- Fréchet derivative of `p ↦ evalSingleHidden σ p x` at `p : Param1 d n`. -/
theorem hasFDerivAt_evalSingleHidden {d n : ℕ} {σ : ℝ → ℝ} {σ' : Fin n → ℝ} {p : Param1 d n}
    {x : Fin d → ℝ} (hσ : ∀ j : Fin n, HasDerivAt σ (σ' j) (affineHiddenUnit p j x)) :
    HasFDerivAt (fun q : Param1 d n ↦ evalSingleHidden σ q x)
      (∑ j : Fin n,
        (σ (affineHiddenUnit p j x) •
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) (Fin n → ℝ))) +
         (p.2 j * σ' j) •
          ((∑ k : Fin d, x k •
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
              ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
                  (φ := fun _ ↦ (Fin d → ℝ)) j).comp
                ((ContinuousLinearMap.fst ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
                  (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ))
                    (Fin n → ℝ)))))) +
           ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).comp
             ((ContinuousLinearMap.snd ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
               (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ))
                 (Fin n → ℝ))))))) p := by
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have ha : HasFDerivAt (fun q : Param1 d n ↦ q.2 j)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) (Fin n → ℝ))) p :=
    HasFDerivAt.comp (x := p)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).hasFDerivAt
      hasFDerivAt_snd
  have hw1 : HasFDerivAt (fun q : Param1 d n ↦ q.1.1)
      ((ContinuousLinearMap.fst ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) (Fin n → ℝ))) p :=
    HasFDerivAt.comp (x := p) hasFDerivAt_fst hasFDerivAt_fst
  have hw : HasFDerivAt (fun q : Param1 d n ↦ q.1.1 j)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ (Fin d → ℝ)) j).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
          (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) (Fin n → ℝ)))) p :=
    HasFDerivAt.comp (x := p)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ (Fin d → ℝ)) j).hasFDerivAt
      hw1
  have hb1 : HasFDerivAt (fun q : Param1 d n ↦ q.1.2)
      ((ContinuousLinearMap.snd ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) (Fin n → ℝ))) p :=
    HasFDerivAt.comp (x := p) hasFDerivAt_snd hasFDerivAt_fst
  have hb : HasFDerivAt (fun q : Param1 d n ↦ q.1.2 j)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
          (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) (Fin n → ℝ)))) p :=
    HasFDerivAt.comp (x := p)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).hasFDerivAt
      hb1
  have haff : HasFDerivAt (fun q : Param1 d n ↦ affineHiddenUnit q j x)
      ((∑ k : Fin d, x k •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ (Fin d → ℝ)) j).comp
            ((ContinuousLinearMap.fst ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
              (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ))
                (Fin n → ℝ)))))) +
       ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).comp
         ((ContinuousLinearMap.snd ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
           (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ))
             (Fin n → ℝ))))) p := by
    have hsum : HasFDerivAt (fun q : Param1 d n ↦ ∑ k : Fin d, q.1.1 j k * x k)
        (∑ k : Fin d, x k •
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
                (φ := fun _ ↦ (Fin d → ℝ)) j).comp
              ((ContinuousLinearMap.fst ℝ (Fin n → Fin d → ℝ) (Fin n → ℝ)).comp
                (ContinuousLinearMap.fst ℝ ((Fin n → Fin d → ℝ) × (Fin n → ℝ))
                  (Fin n → ℝ)))))) p := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hjk := HasFDerivAt.comp (x := p)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).hasFDerivAt hw
      simpa [mul_comm] using hjk.mul_const (x k)
    exact hsum.add hb
  have hcomp : HasFDerivAt (fun q : Param1 d n ↦ σ (affineHiddenUnit q j x))
      (σ' j • _) p := HasDerivAt.comp_hasFDerivAt p (hσ j) haff
  have hmul := ha.mul hcomp
  exact hmul.congr_fderiv (ContinuousLinearMap.ext fun dp ↦ by simp [smul_eq_mul]; ring)

/-- Evaluation of `fderiv ℝ (fun q ↦ evalSingleHidden σ q x) p` on `dp : Param1 d n`. -/
theorem fderiv_evalSingleHidden_apply {d n : ℕ} {σ : ℝ → ℝ} {σ' : Fin n → ℝ} {p : Param1 d n}
    {x : Fin d → ℝ} (hσ : ∀ j : Fin n, HasDerivAt σ (σ' j) (affineHiddenUnit p j x))
    (dp : Param1 d n) :
    fderiv ℝ (fun q : Param1 d n ↦ evalSingleHidden σ q x) p dp =
      ∑ j : Fin n, (dp.2 j * σ (affineHiddenUnit p j x) +
        p.2 j * σ' j * ((∑ k : Fin d, dp.1.1 j k * x k) + dp.1.2 j)) := by
  rw [(hasFDerivAt_evalSingleHidden hσ).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (∑ k : Fin d, x k * dp.1.1 j k) = ∑ k : Fin d, dp.1.1 j k * x k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hmul]
  ring

/-- `ContDiffAt ℝ 1` of `evalNoHidden σ · x` when `σ` is `C^1` at `affineNoHidden p x`. -/
lemma contDiffAt_evalNoHidden {d : ℕ} {σ : ℝ → ℝ} {p : Param0 d} {x : Fin d → ℝ}
    (hσ : ContDiffAt ℝ 1 σ (affineNoHidden p x)) :
    ContDiffAt ℝ 1 (fun q : Param0 d ↦ evalNoHidden σ q x) p := by
  have hk : ∀ k : Fin d, ContDiff ℝ 1 (fun q : Param0 d ↦ q.1 k) := fun k ↦ by
    simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) k).comp contDiff_fst
  have haff : ContDiff ℝ 1 (fun q : Param0 d ↦ affineNoHidden q x) :=
    (ContDiff.sum fun k _ ↦ (hk k).mul contDiff_const).add contDiff_snd
  exact hσ.comp p haff.contDiffAt

/-- `ContDiffAt ℝ 1` of `evalSingleHidden σ · x` when `σ` is `C^1` at each hidden pre-activation. -/
lemma contDiffAt_evalSingleHidden {d n : ℕ} {σ : ℝ → ℝ} {p : Param1 d n} {x : Fin d → ℝ}
    (hσ : ∀ j : Fin n, ContDiffAt ℝ 1 σ (affineHiddenUnit p j x)) :
    ContDiffAt ℝ 1 (fun q : Param1 d n ↦ evalSingleHidden σ q x) p := by
  refine ContDiffAt.sum fun j _ ↦ ?_
  have ha : ContDiff ℝ 1 (fun q : Param1 d n ↦ q.2 j) := by
    simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_snd
  have hw1 : ContDiff ℝ 1 (fun q : Param1 d n ↦ q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hwj : ContDiff ℝ 1 (fun q : Param1 d n ↦ q.1.1 j) := by
    simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin n ↦ (Fin d → ℝ)) j).comp hw1
  have hwjk : ∀ k : Fin d, ContDiff ℝ 1 (fun q : Param1 d n ↦ q.1.1 j k) := fun k ↦ by
    simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) k).comp hwj
  have hbj : ContDiff ℝ 1 (fun q : Param1 d n ↦ q.1.2 j) := by
    simpa [Function.comp_def] using
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp (contDiff_snd.comp contDiff_fst)
  have haff : ContDiff ℝ 1 (fun q : Param1 d n ↦ affineHiddenUnit q j x) :=
    (ContDiff.sum fun k _ ↦ (hwjk k).mul contDiff_const).add hbj
  exact ha.contDiffAt.mul ((hσ j).comp p haff.contDiffAt)

/-! ### 3. Unconditional MFCQ for Neural Network Epigraph Programs -/

/-- Unconditional MFCQ for `uniformNoHiddenNLP`. -/
theorem uniformNoHiddenNLP_hasMFCQ {d N : ℕ} {σ : ℝ → ℝ} (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) {p : Param0 d} (z : ℝ)
    (hσ : ∀ i : Fin N, DifferentiableAt ℝ σ (affineNoHidden p (T i))) :
    (uniformNoHiddenNLP σ T f).HasMFCQ (p, z) :=
  uniformEpigraphNLP_hasMFCQ _ _ z fun i ↦
    (hasFDerivAt_evalNoHidden (hσ i).hasDerivAt).differentiableAt

/-- Unconditional MFCQ for `uniformSingleHiddenNLP`. -/
theorem uniformSingleHiddenNLP_hasMFCQ {d n N : ℕ} {σ : ℝ → ℝ} (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) {p : Param1 d n} (z : ℝ)
    (hσ : ∀ (i : Fin N) (j : Fin n), DifferentiableAt ℝ σ (affineHiddenUnit p j (T i))) :
    (uniformSingleHiddenNLP σ T f).HasMFCQ (p, z) :=
  uniformEpigraphNLP_hasMFCQ _ _ z fun i ↦
    (hasFDerivAt_evalSingleHidden fun j ↦ (hσ i j).hasDerivAt).differentiableAt

/-- Unconditional MFCQ for `manhattanNoHiddenNLP`. -/
theorem manhattanNoHiddenNLP_hasMFCQ {d N : ℕ} {σ : ℝ → ℝ} (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) {p : Param0 d} (z : Fin N → ℝ)
    (hσ : ∀ i : Fin N, DifferentiableAt ℝ σ (affineNoHidden p (T i))) :
    (manhattanNoHiddenNLP σ T f).HasMFCQ (p, z) :=
  manhattanEpigraphNLP_hasMFCQ _ _ z fun i ↦
    (hasFDerivAt_evalNoHidden (hσ i).hasDerivAt).differentiableAt

/-- Unconditional MFCQ for `manhattanSingleHiddenNLP`. -/
theorem manhattanSingleHiddenNLP_hasMFCQ {d n N : ℕ} {σ : ℝ → ℝ} (T : Fin N → (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) {p : Param1 d n} (z : Fin N → ℝ)
    (hσ : ∀ (i : Fin N) (j : Fin n), DifferentiableAt ℝ σ (affineHiddenUnit p j (T i))) :
    (manhattanSingleHiddenNLP σ T f).HasMFCQ (p, z) :=
  manhattanEpigraphNLP_hasMFCQ _ _ z fun i ↦
    (hasFDerivAt_evalSingleHidden fun j ↦ (hσ i j).hasDerivAt).differentiableAt

end Papers.arxiv_2506_17305
