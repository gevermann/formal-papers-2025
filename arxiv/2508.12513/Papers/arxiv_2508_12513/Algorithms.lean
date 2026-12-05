module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, "Anderson Acceleration For
   Perturbed Newton Methods", arXiv:2508.12513, https://arxiv.org/abs/2508.12513, DOI:
   https://doi.org/10.3934/acse.2025024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.AdaptiveSafeguarding
public import PaperLib.Analysis.Calculus.TwoRegularity.Basic
public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.OperatorErrorBound
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Algorithms and Orthogonal Invariance for Perturbed Newton Methods

Formalizes the standing notation and Algorithms 1–6 of Matt Dallas,
*Anderson Acceleration For Perturbed Newton Methods* (`arXiv:2508.12513`), together with the
SVD-based orthogonal transformation reduction and the special-case identities relating
perturbed Newton methods (pNMs) to classical Newton, inexact Newton, quasi-Newton, and
Levenberg–Marquardt (LM) methods.

## Main declarations

- `errorVec`, `nullSpace`, `rangeSpace`, `orthComplement`: standing spaces and error vector
  $e_k = x_k - x^*$.
- `newtonStep`, `newtonIter`: classical Newton step and iteration (`alg:newt`).
- `pnmUpdateStep`, `pnmIter`, `pnmUpdate_iff`: perturbed Newton step and iteration
  (`alg:pnm`, `eq:pnm_update`, `eq:pnm_step`).
- `exists_svd_orthogonal_pnm_reduction`, `pnmStep_orthogonal_conjugation`,
  `pnmIter_orthogonal_conjugation`: affine/orthogonal SVD reduction of $F(y^*) = 0$ to
  $f(x) = U^T F(Vx)$ with $\mathrm{range} f'(x^*) = (\ker f'(x^*))^\perp$.
- `aaActiveDepth`, `aaResidualDiffCols`, `aaIterateDiffCols`, `IsAndersonDepthMinimizer`,
  `aaDepthStep`, `IsAndersonDepthSequence`, `optimizationGain`, `gammaDepthOne`: depth-$m$
  Anderson acceleration (`alg:anderson`), optimization gain $\theta_{k+1}$, and depth-1 closed-form
  weight.
- `adaptiveGammaSafeguarding`, `adaptiveGammaSafeguardingPow`, `safeguardedStepGain`: adaptive
  $\gamma$-safeguarding (`alg:adapgsg`), its power-$p$ extension, nonpositive/$r=0$ remarks, and
  the safeguarded optimization gain $\tilde{\theta}_{k+1}$.
- `gammaAApNMStep`, `gammaAApNMIter`, `asymptoticGammaAApNMIter`: adaptive $\gamma$-safeguarded
  perturbed Newton method $\gamma\mathrm{AApNM}(m=1, r)$ (`alg:gsgpnm`) and its asymptotic
  $m=1$ regime.
- `lmStepPaper`, `lmIterPaper`, `lmStepPaper_eq_normal_inverse`, `gammaAALMIter`:
  Levenberg–Marquardt step/iteration (`alg:lm`) and adaptive $\gamma$-safeguarded LM trajectory.

## Source correspondence

- Standing notation (Section 1, line 85): `errorVec`, `nullSpace`, `rangeSpace`,
  `orthComplement`.
- Algorithm 1 (`alg:newt`, lines 92–102): `newtonStep`, `newtonIter`.
- Algorithm 2 (`alg:pnm`, lines 113–124; `eq:pnm_update` line 108; `eq:pnm_step` line 131):
  `pnmUpdateStep`, `pnmIter`, `pnmUpdate_iff`.
- SVD orthogonal invariance and pNM special cases (Section 2, lines 128–139):
  `exists_svd_orthogonal_pnm_reduction`, `pnmStep_orthogonal_conjugation`,
  `pnmIter_orthogonal_conjugation`, `opNorm_orthogonal_conj`, `norm_orthogonal_apply`,
  `pnmStep_inexactNewton`, `pnmStep_levenbergMarquardt`, `pnmStep_levenbergMarquardt_of_adjoint`,
  `pnmStep_quasiNewton`, `pnmStep_newton`.
- Algorithm 3 (`alg:anderson`, lines 170–185) and $\theta_{k+1}$ (line 192):
  `IsAndersonDepthMinimizer`, `aaDepthStep`, `IsAndersonDepthSequence`, `optimizationGain`,
  `gammaDepthOne`.
- Algorithm 4 (`alg:adapgsg`, lines 203–216; $r \le 0$ / $r=0$ remark line 201):
  `adaptiveGammaSafeguarding`, `adaptiveGammaSafeguardingPow`,
  `adaptiveGammaSafeguarding_min_eq_of_nonpos`, `adaptiveGammaSafeguarding_zero_param`,
  `safeguardedStepGain`.
- Algorithm 5 (`alg:gsgpnm`, lines 220–232; asymptotic $m=1$ lines 200, 286): `gammaAApNMStep`,
  `gammaAApNMStep_zero_param`, `gammaAApNMIter`, `asymptoticGammaAApNMIter`.
- Algorithm 6 (`alg:lm`, lines 376–386) and Section 4.3 (`line 401`): `lmStepPaper`, `lmIterPaper`,
  `gammaAALMIter`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2508_12513

open Filter Topology FixedPoint PaperLib

section StandingNotation

variable {n : ℕ}

/-- Error vector $e_k := x_k - x^*$ relative to a reference root $x^* \in \mathbb{R}^n$. -/
def errorVec (xStar x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - xStar

theorem errorVec_def (xStar x : EuclideanSpace ℝ (Fin n)) : errorVec xStar x = x - xStar := rfl

@[simp]
theorem errorVec_self (xStar : EuclideanSpace ℝ (Fin n)) : errorVec xStar xStar = 0 :=
  sub_self xStar

/-- Null space $N := \ker f'(x^*)$ of the Fréchet derivative at $x^*$. -/
noncomputable def nullSpace (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (fderiv ℝ f xStar).ker

theorem nullSpace_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : nullSpace f xStar = (fderiv ℝ f xStar).ker := rfl

/-- Range space $R := \mathrm{range} f'(x^*)$ of the Fréchet derivative at $x^*$. -/
noncomputable def rangeSpace (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (fderiv ℝ f xStar).range

theorem rangeSpace_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : rangeSpace f xStar = (fderiv ℝ f xStar).range := rfl

/-- Orthogonal complement $Q := N^\perp$ of a submodule $N \subseteq \mathbb{R}^n$. -/
noncomputable def orthComplement (N : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Nᗮ

theorem orthComplement_def (N : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    orthComplement N = Nᗮ := rfl

end StandingNotation

section NewtonAndPNM

variable {n : ℕ}

/-- Classical Newton update step $w_{k+1} = -f'(x_k)^{-1} f(x_k)$. -/
noncomputable def newtonStep (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  TwoRegularity.pnmStep f 0 0 x

theorem newtonStep_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : newtonStep f x = TwoRegularity.pnmStep f 0 0 x := rfl

@[simp]
theorem newtonStep_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonStep f x = -((fderiv ℝ f x).inverse (f x)) := by
  simp [newtonStep_def, TwoRegularity.pnmStep_apply]

/-- Classical Newton iterate sequence $x_{k+1} = x_k + w_{k+1}$. -/
noncomputable def newtonIter (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => newtonIter f x₀ k + newtonStep f (newtonIter f x₀ k)

@[simp]
theorem newtonIter_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : newtonIter f x₀ 0 = x₀ := rfl

@[simp]
theorem newtonIter_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    newtonIter f x₀ (k + 1) = newtonIter f x₀ k + newtonStep f (newtonIter f x₀ k) := rfl

/-- Perturbed Newton update step $w_{k+1} = -[f'(x_k) + \Omega_k]^{-1}(f(x_k) - \omega_k)$. -/
noncomputable def pnmUpdateStep (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  TwoRegularity.pnmStep f Ω ω x

theorem pnmUpdateStep_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω x : EuclideanSpace ℝ (Fin n)) :
    pnmUpdateStep f Ω ω x = TwoRegularity.pnmStep f Ω ω x := rfl

@[simp]
theorem pnmUpdateStep_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω x : EuclideanSpace ℝ (Fin n)) :
    pnmUpdateStep f Ω ω x = -((fderiv ℝ f x + Ω).inverse (f x - ω)) :=
  TwoRegularity.pnmStep_apply f Ω ω x

/-- Defining linear system $[f'(x) + \Omega] d = -f(x) + \omega$ when $f'(x) + \Omega$ is
invertible. -/
theorem pnmUpdate_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω x d : EuclideanSpace ℝ (Fin n)} (hinv : (fderiv ℝ f x + Ω).IsInvertible) :
    d = pnmUpdateStep f Ω ω x ↔ (fderiv ℝ f x + Ω) d = -f x + ω := by
  rw [pnmUpdateStep_def, TwoRegularity.pnmStep_eq_iff hinv]
  abel_nf

/-- Perturbed Newton iterate sequence for perturbation sequences $\{\Omega_k\}$ and
$\{\omega_k\}$. -/
noncomputable def pnmIter (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => pnmIter f ΩSeq ωSeq x₀ k + pnmUpdateStep f (ΩSeq k) (ωSeq k) (pnmIter f ΩSeq ωSeq x₀ k)

@[simp]
theorem pnmIter_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnmIter f ΩSeq ωSeq x₀ 0 = x₀ := rfl

@[simp]
theorem pnmIter_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnmIter f ΩSeq ωSeq x₀ (k + 1) =
      pnmIter f ΩSeq ωSeq x₀ k + pnmUpdateStep f (ΩSeq k) (ωSeq k) (pnmIter f ΩSeq ωSeq x₀ k) :=
  rfl

/-- Orthogonal transformation $f(x) = U^T F(Vx)$ induced by orthogonal maps $U, V$. -/
noncomputable def orthogonalTransformMap
    (U V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  U.symm (F (V x))

theorem orthogonalTransformMap_def
    (U V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    orthogonalTransformMap U V F = fun x ↦ U.symm (F (V x)) := rfl

@[simp]
theorem orthogonalTransformMap_apply
    (U V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalTransformMap U V F x = U.symm (F (V x)) := rfl

/-- Orthogonal invariance of the pNM update step under $f(x) = U^T F(Vx)$ and $y = Vx$. -/
theorem pnmStep_orthogonal_conjugation
    (U V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω x : EuclideanSpace ℝ (Fin n)) :
    V (x + pnmUpdateStep (orthogonalTransformMap U V F) Ω ω x) =
      V x + pnmUpdateStep F ((U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
        Ω ∘L (V.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        (U ω) (V x) := by
  rw [map_add, pnmUpdateStep_def, orthogonalTransformMap_def,
    TwoRegularity.pnmStep_comp_linearIsometryEquiv, pnmUpdateStep_def]

/-- Orthogonal invariance of the full pNM iterate sequence $y_k = V x_k$ under
$f(x) = U^T F(Vx)$. -/
theorem pnmIter_orthogonal_conjugation
    (U V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    V (pnmIter (orthogonalTransformMap U V F) ΩSeq ωSeq x₀ k) =
      pnmIter F
        (fun i ↦ (U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
          ΩSeq i ∘L (V.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        (fun i ↦ U (ωSeq i)) (V x₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pnmIter_succ, pnmStep_orthogonal_conjugation, ih, pnmIter_succ]

/-- Orthogonal conjugation preserves the operator norm of $\Omega$. -/
theorem opNorm_orthogonal_conj
    (U V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ‖(U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L Ω ∘L
      (V.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ = ‖Ω‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Ω) fun x ↦ ?_
    change ‖U (Ω (V.symm x))‖ ≤ ‖Ω‖ * ‖x‖
    rw [U.norm_map]
    exact (Ω.le_opNorm (V.symm x)).trans_eq (by rw [V.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : Ω x = U.symm (((U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L Ω ∘L
        (V.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) (V x)) := by
      simp
    rw [hx, U.symm.norm_map]
    exact (((U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L Ω ∘L
      (V.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).le_opNorm
      (V x)).trans_eq (by rw [V.norm_map])

/-- Orthogonal maps preserve the Euclidean norm of $\omega$. -/
theorem norm_orthogonal_apply
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n)) :
    ‖U ω‖ = ‖ω‖ :=
  U.norm_map ω

/-- SVD orthogonal reduction: for any $F : \mathbb{R}^n \to \mathbb{R}^n$ and root $y^*$ with
$F(y^*) = 0$, there exist orthogonal maps $U, V$ such that $f(x) = U^T F(Vx)$ has $f(x^*) = 0$ at
$x^* = V^T y^*$ and $\mathrm{range} f'(x^*) = (\ker f'(x^*))^\perp$. -/
theorem exists_svd_orthogonal_pnm_reduction
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {yStar : EuclideanSpace ℝ (Fin n)} (hFy : F yStar = 0) :
    ∃ U V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      let xStar := V.symm yStar
      let f := orthogonalTransformMap U V F
      V xStar = yStar ∧
      f xStar = 0 ∧
      rangeSpace f xStar = orthComplement (nullSpace f xStar) ∧
      ∀ Ω ω x,
        V (x + pnmUpdateStep f Ω ω x) =
          V x + pnmUpdateStep F ((U : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
            Ω ∘L (V.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
            (U ω) (V x) := by
  obtain ⟨U, V, hSVD⟩ := TwoRegularity.exists_svd_orthogonal_reduction F yStar
  refine ⟨U, V, V.apply_symm_apply yStar, ?_, hSVD.2.1,
    fun Ω ω x ↦ pnmStep_orthogonal_conjugation U V F Ω ω x⟩
  simp [orthogonalTransformMap_apply, V.apply_symm_apply, hFy]

/-- Inexact Newton specialization: $\Omega = 0$ yields $-[f'(x)]^{-1}(f(x) - \omega)$. -/
theorem pnmStep_inexactNewton (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ω x : EuclideanSpace ℝ (Fin n)) :
    pnmUpdateStep f 0 ω x = -((fderiv ℝ f x).inverse (f x - ω)) := by
  simp [pnmUpdateStep_apply]

/-- Levenberg–Marquardt specialization: when $f'(x)$ is invertible and $\mu > 0$, setting
$\Omega = \mu f'(x)^{-T}$ and $\omega = 0$ yields the Levenberg–Marquardt update step. -/
theorem pnmStep_levenbergMarquardt {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hJ : (fderiv ℝ f x).IsInvertible) {μ : ℝ} (hμ : 0 < μ) :
    pnmUpdateStep f (μ • (fderiv ℝ f x).adjoint.inverse) 0 x =
      Optimization.levenbergMarquardtStep f μ x := by
  obtain ⟨_, hstep⟩ := Optimization.levenbergMarquardtStep_eq_pnm_of_isInvertible hJ hμ
  rw [pnmUpdateStep_apply, sub_zero, hstep]

/-- Levenberg–Marquardt specialization (adjoint-invertible form): when $f'(x)^T$ is invertible
and $\mu > 0$, setting $\Omega = \mu f'(x)^{-T}$ and $\omega = 0$ yields the Levenberg–Marquardt
update step. -/
theorem pnmStep_levenbergMarquardt_of_adjoint
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hJadj : (fderiv ℝ f x).adjoint.IsInvertible)
    {μ : ℝ} (hμ : 0 < μ) :
    pnmUpdateStep f (μ • (fderiv ℝ f x).adjoint.inverse) 0 x =
      Optimization.levenbergMarquardtStep f μ x := by
  have hJ : (fderiv ℝ f x).IsInvertible := by
    have hadj := hJadj.adjoint
    rwa [ContinuousLinearMap.adjoint_adjoint] at hadj
  exact pnmStep_levenbergMarquardt hJ hμ

/-- Quasi-Newton specialization: setting $\Omega = M - f'(x)$ and $\omega = 0$ yields the
quasi-Newton update step $-M^{-1} f(x)$. -/
theorem pnmStep_quasiNewton (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    pnmUpdateStep f (M - fderiv ℝ f x) 0 x = -(M.inverse (f x)) := by
  rw [pnmUpdateStep_apply, add_sub_cancel, sub_zero]

/-- Classical Newton specialization: setting $\Omega = 0$ and $\omega = 0$ recovers the classical
Newton step. -/
theorem pnmStep_newton (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    pnmUpdateStep f 0 0 x = newtonStep f x := rfl

end NewtonAndPNM

section AndersonAndSafeguarding

variable {n : ℕ}

/-- Active algorithmic depth $m_k := \min(k, m)$ at iteration $k$. -/
def aaActiveDepth (k m : ℕ) : ℕ :=
  min k m

theorem aaActiveDepth_def (k m : ℕ) : aaActiveDepth k m = min k m := rfl

/-- Column $j$ ($0 \le j < m_k$) of the residual-difference matrix
$F_k = \big((w_{k+1} - w_k) \cdots (w_{k-m_k+2} - w_{k-m_k+1})\big)$. -/
def aaResidualDiffCols (w : ℕ → EuclideanSpace ℝ (Fin n)) (k m_k : ℕ) (j : Fin m_k) :
    EuclideanSpace ℝ (Fin n) :=
  w (k + 1 - j.1) - w (k - j.1)

theorem aaResidualDiffCols_def (w : ℕ → EuclideanSpace ℝ (Fin n)) (k m_k : ℕ) (j : Fin m_k) :
    aaResidualDiffCols w k m_k j = w (k + 1 - j.1) - w (k - j.1) := rfl

/-- Column $j$ ($0 \le j < m_k$) of the iterate-difference matrix
$E_k = \big((x_k - x_{k-1}) \cdots (x_{k-m_k+1} - x_{k-m_k})\big)$. -/
def aaIterateDiffCols (x : ℕ → EuclideanSpace ℝ (Fin n)) (k m_k : ℕ) (j : Fin m_k) :
    EuclideanSpace ℝ (Fin n) :=
  x (k - j.1) - x (k - 1 - j.1)

theorem aaIterateDiffCols_def (x : ℕ → EuclideanSpace ℝ (Fin n)) (k m_k : ℕ) (j : Fin m_k) :
    aaIterateDiffCols x k m_k j = x (k - j.1) - x (k - 1 - j.1) := rfl

/-- Linear combination $\sum_{j=0}^{m_k - 1} \gamma_j c_j$ representing $M \gamma$ for a matrix
with columns $c : \mathrm{Fin} m_k \to \mathbb{R}^n$. -/
def aaLinearComb {m_k : ℕ} (cols : Fin m_k → EuclideanSpace ℝ (Fin n))
    (γ : Fin m_k → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m_k, γ j • cols j

theorem aaLinearComb_def {m_k : ℕ} (cols : Fin m_k → EuclideanSpace ℝ (Fin n))
    (γ : Fin m_k → ℝ) : aaLinearComb cols γ = ∑ j : Fin m_k, γ j • cols j := rfl

/-- Least-squares optimality condition $\gamma_{k+1} \in \mathrm{argmin}_{\gamma}
\|w_{k+1} - F_k \gamma\|_2^2$. -/
def IsAndersonDepthMinimizer {m_k : ℕ} (F_cols : Fin m_k → EuclideanSpace ℝ (Fin n))
    (wNext : EuclideanSpace ℝ (Fin n)) (γ : Fin m_k → ℝ) : Prop :=
  ∀ γ' : Fin m_k → ℝ, ‖wNext - aaLinearComb F_cols γ‖ ≤ ‖wNext - aaLinearComb F_cols γ'‖

theorem isAndersonDepthMinimizer_iff {m_k : ℕ} (F_cols : Fin m_k → EuclideanSpace ℝ (Fin n))
    (wNext : EuclideanSpace ℝ (Fin n)) (γ : Fin m_k → ℝ) :
    IsAndersonDepthMinimizer F_cols wNext γ ↔
      ∀ γ' : Fin m_k → ℝ, ‖wNext - aaLinearComb F_cols γ‖ ≤ ‖wNext - aaLinearComb F_cols γ'‖ :=
  Iff.rfl

/-- Anderson acceleration update step
$x_{k+1}^{AA} = x_k + w_{k+1} - (E_k + F_k)\gamma_{k+1}$. -/
def aaDepthStep {m_k : ℕ} (xCurr wNext : EuclideanSpace ℝ (Fin n))
    (E_cols F_cols : Fin m_k → EuclideanSpace ℝ (Fin n))
    (γ : Fin m_k → ℝ) : EuclideanSpace ℝ (Fin n) :=
  xCurr + wNext - (aaLinearComb E_cols γ + aaLinearComb F_cols γ)

theorem aaDepthStep_def {m_k : ℕ} (xCurr wNext : EuclideanSpace ℝ (Fin n))
    (E_cols F_cols : Fin m_k → EuclideanSpace ℝ (Fin n)) (γ : Fin m_k → ℝ) :
    aaDepthStep xCurr wNext E_cols F_cols γ =
      xCurr + wNext - (aaLinearComb E_cols γ + aaLinearComb F_cols γ) := rfl

/-- Optimization gain $\theta_{k+1} := \|w_{k+1} - F_k \gamma_{k+1}\| / \|w_{k+1}\|$. -/
noncomputable def optimizationGain {m_k : ℕ} (F_cols : Fin m_k → EuclideanSpace ℝ (Fin n))
    (wNext : EuclideanSpace ℝ (Fin n)) (γ : Fin m_k → ℝ) : ℝ :=
  ‖wNext - aaLinearComb F_cols γ‖ / ‖wNext‖

theorem optimizationGain_def {m_k : ℕ} (F_cols : Fin m_k → EuclideanSpace ℝ (Fin n))
    (wNext : EuclideanSpace ℝ (Fin n)) (γ : Fin m_k → ℝ) :
    optimizationGain F_cols wNext γ = ‖wNext - aaLinearComb F_cols γ‖ / ‖wNext‖ := rfl

/-- Depth-1 Anderson coefficient
$\gamma_{k+1} = (w_{k+1} - w_k)^T w_{k+1} / \|w_{k+1} - w_k\|_2^2$. -/
noncomputable def gammaDepthOne (wCurr wPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (wCurr - wPrev) wCurr / ‖wCurr - wPrev‖ ^ 2

theorem gammaDepthOne_def (wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    gammaDepthOne wCurr wPrev = inner ℝ (wCurr - wPrev) wCurr / ‖wCurr - wPrev‖ ^ 2 := rfl

/-- Agreement of `gammaDepthOne` with `andersonOneWeight` for the Euclidean inner product form. -/
theorem gammaDepthOne_eq_andersonOneWeight (wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    gammaDepthOne wCurr wPrev =
      andersonOneWeight (innerₗ (EuclideanSpace ℝ (Fin n))) wCurr wPrev := by
  rw [gammaDepthOne_def, andersonOneWeight_def, formNorm_innerₗ]
  have hin : inner ℝ (wCurr - wPrev) wCurr =
      (innerₗ (EuclideanSpace ℝ (Fin n))) wCurr (wCurr - wPrev) :=
    real_inner_comm wCurr (wCurr - wPrev)
  rw [hin]

/-- `gammaDepthOne` solves the depth-1 residual least-squares minimization problem. -/
theorem isAndersonDepthOneMinimizer_gammaDepthOne (wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    IsAndersonDepthMinimizer (fun _ : Fin 1 ↦ wCurr - wPrev) wCurr
      (fun _ ↦ gammaDepthOne wCurr wPrev) := by
  intro γ'
  have hmin := isAndersonMinimizer_andersonOneWeight
    (isInnerProductForm_innerₗ (EuclideanSpace ℝ (Fin n))) wCurr wPrev
  have haff : IsAffineWeight (![1 - γ' 0, γ' 0] : Fin 2 → ℝ) := by
    rw [isAffineWeight_iff, Fin.sum_univ_two]; norm_num
  have hle := hmin.formNorm_le haff
  have hcomb : ∀ c : ℝ,
      affineComb ![wCurr, wPrev] ![1 - c, c] = wCurr - c • (wCurr - wPrev) := fun c ↦ by
    rw [affineComb_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul, one_smul, smul_sub]
    abel
  rw [formNorm_innerₗ, formNorm_innerₗ,
    hcomb (andersonOneWeight (innerₗ (EuclideanSpace ℝ (Fin n))) wCurr wPrev),
    hcomb (γ' 0)] at hle
  simpa only [aaLinearComb_def, Fin.sum_univ_one, gammaDepthOne_eq_andersonOneWeight] using hle

/-- Depth-1 specialization of `aaDepthStep`. -/
theorem aaDepthStep_one_eq (xCurr xPrev wCurr wPrev : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    aaDepthStep xCurr wCurr (fun _ : Fin 1 ↦ xCurr - xPrev) (fun _ : Fin 1 ↦ wCurr - wPrev)
      (fun _ ↦ γ) =
      xCurr + wCurr - γ • (xCurr - xPrev + wCurr - wPrev) := by
  simp only [aaDepthStep_def, aaLinearComb_def, Fin.sum_univ_one, ← smul_add]
  abel_nf

/-- Relation defining an Anderson acceleration AA($m$) trajectory for fixed-point map
$g : \mathbb{R}^n \to \mathbb{R}^n$ with residuals $w_{k+1} = g(x_k) - x_k$. -/
def IsAndersonDepthSequence (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
    match i with
    | 0 => 0
    | j + 1 => g (x j) - x j
  x 1 = x 0 + w 1 ∧
  ∀ k : ℕ, 1 ≤ k →
    let m_k := aaActiveDepth k m
    let F_k := aaResidualDiffCols w k m_k
    let E_k := aaIterateDiffCols x k m_k
    ∃ γ : Fin m_k → ℝ,
      IsAndersonDepthMinimizer F_k (w (k + 1)) γ ∧
      x (k + 1) = aaDepthStep (x k) (w (k + 1)) E_k F_k γ

theorem isAndersonDepthSequence_iff
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (m : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsAndersonDepthSequence g m x ↔
      let w : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
        match i with
        | 0 => 0
        | j + 1 => g (x j) - x j
      x 1 = x 0 + w 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        let m_k := aaActiveDepth k m
        let F_k := aaResidualDiffCols w k m_k
        let E_k := aaIterateDiffCols x k m_k
        ∃ γ : Fin m_k → ℝ,
          IsAndersonDepthMinimizer F_k (w (k + 1)) γ ∧
          x (k + 1) = aaDepthStep (x k) (w (k + 1)) E_k F_k γ :=
  Iff.rfl

/-- Adaptive $\gamma$-safeguarding parameter $\lambda$. -/
noncomputable def adaptiveGammaSafeguarding (γ : ℝ)
    (wCurr wPrev : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  adaptiveGamma r (‖wCurr‖ / ‖wPrev‖) γ

theorem adaptiveGammaSafeguarding_def (γ : ℝ)
    (wCurr wPrev : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    adaptiveGammaSafeguarding γ wCurr wPrev r = adaptiveGamma r (‖wCurr‖ / ‖wPrev‖) γ := rfl

/-- Generalized power-$p$ adaptive $\gamma$-safeguarding parameter with
$\beta_{k+1} = r_{k+1}(\|w_{k+1}\|/\|w_k\|)^{p-1}$. -/
noncomputable def adaptiveGammaSafeguardingPow (p r : ℝ)
    (wCurr wPrev : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : ℝ :=
  adaptiveGammaPow p r (‖wCurr‖ / ‖wPrev‖) γ

theorem adaptiveGammaSafeguardingPow_def (p r : ℝ)
    (wCurr wPrev : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    adaptiveGammaSafeguardingPow p r wCurr wPrev γ =
      adaptiveGammaPow p r (‖wCurr‖ / ‖wPrev‖) γ := rfl

/-- Whenever $\gamma = 0$, adaptive $\gamma$-safeguarding sets $\lambda = 0$. -/
theorem adaptiveGammaSafeguarding_zero (wCurr wPrev : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    adaptiveGammaSafeguarding 0 wCurr wPrev r = 0 := by
  rw [adaptiveGammaSafeguarding_def, adaptiveGamma_zero_right]

/-- Whenever $\gamma \ge 1$, adaptive $\gamma$-safeguarding sets $\lambda = 0$. -/
theorem adaptiveGammaSafeguarding_of_one_le {γ : ℝ} (hγ : 1 ≤ γ)
    (wCurr wPrev : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    adaptiveGammaSafeguarding γ wCurr wPrev r = 0 := by
  rw [adaptiveGammaSafeguarding_def, adaptiveGamma_of_one_le hγ]

/-- Nonpositive threshold identity: whenever $r \le 0$,
$r_{k+1} = \min(\|w_{\mathrm{curr}}\| / \|w_{\mathrm{prev}}\|, r) = r$ at every step. -/
theorem adaptiveGammaSafeguarding_min_eq_of_nonpos {r : ℝ} (hr : r ≤ 0)
    (wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    min (‖wCurr‖ / ‖wPrev‖) r = r :=
  min_eq_right (hr.trans (div_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Setting the safeguarding parameter $r = 0$ forces $\lambda = 0$. -/
theorem adaptiveGammaSafeguarding_zero_param (γ : ℝ)
    (wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    adaptiveGammaSafeguarding γ wCurr wPrev 0 = 0 := by
  rw [adaptiveGammaSafeguarding_def, adaptiveGamma_def, adaptiveGammaPow_def]
  have hmin : min (‖wCurr‖ / ‖wPrev‖) 0 = 0 :=
    min_eq_right (div_nonneg (norm_nonneg _) (norm_nonneg _))
  simp only [hmin, zero_mul]
  by_cases h0 : γ = 0 ∨ 1 ≤ γ
  · simp [h0]
  · have h1mγ : 1 - γ ≠ 0 := sub_ne_zero.mpr (not_le.mp (not_or.mp h0).2).ne'
    have hgt : 0 < |γ| / |1 - γ| := div_pos (abs_pos.mpr (not_or.mp h0).1) (abs_pos.mpr h1mγ)
    simp [h0, hgt]

/-- Safeguarded depth-1 optimization gain $\tilde{\theta}_{k+1} = \|w_{k+1} - \lambda_{k+1}
\gamma_{k+1}(w_{k+1} - w_k)\| / \|w_{k+1}\|$. -/
noncomputable def safeguardedStepGain (r : ℝ)
    (wCurr wPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  safeguardedGain (innerₗ (EuclideanSpace ℝ (Fin n))) wCurr wPrev
    (adaptiveGammaSafeguarding (gammaDepthOne wCurr wPrev) wCurr wPrev r)

@[simp]
theorem safeguardedStepGain_def (r : ℝ) (wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    safeguardedStepGain r wCurr wPrev =
      safeguardedGain (innerₗ (EuclideanSpace ℝ (Fin n))) wCurr wPrev
        (adaptiveGammaSafeguarding (gammaDepthOne wCurr wPrev) wCurr wPrev r) := rfl

/-- Adaptive $\gamma$-safeguarded perturbed Newton update step. -/
noncomputable def gammaAApNMStep (r : ℝ)
    (xCurr xPrev wCurr wPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let γ := gammaDepthOne wCurr wPrev
  let lam := adaptiveGammaSafeguarding γ wCurr wPrev r
  xCurr + wCurr - (lam * γ) • (xCurr - xPrev + wCurr - wPrev)

theorem gammaAApNMStep_def (r : ℝ) (xCurr xPrev wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    gammaAApNMStep r xCurr xPrev wCurr wPrev =
      let γ := gammaDepthOne wCurr wPrev
      let lam := adaptiveGammaSafeguarding γ wCurr wPrev r
      xCurr + wCurr - (lam * γ) • (xCurr - xPrev + wCurr - wPrev) := rfl

/-- Setting $r = 0$ turns off Anderson extrapolation (`gammaAApNMStep 0 = xCurr + wCurr`). -/
theorem gammaAApNMStep_zero_param (xCurr xPrev wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    gammaAApNMStep 0 xCurr xPrev wCurr wPrev = xCurr + wCurr := by
  simp [gammaAApNMStep_def, adaptiveGammaSafeguarding_zero_param]

/-- Power-$p$ adaptive $\gamma$-safeguarded update step. -/
noncomputable def gammaAApNMStepPow (p r : ℝ)
    (xCurr xPrev wCurr wPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let γ := gammaDepthOne wCurr wPrev
  let lam := adaptiveGammaSafeguardingPow p r wCurr wPrev γ
  xCurr + wCurr - (lam * γ) • (xCurr - xPrev + wCurr - wPrev)

theorem gammaAApNMStepPow_def (p r : ℝ) (xCurr xPrev wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    gammaAApNMStepPow p r xCurr xPrev wCurr wPrev =
      let γ := gammaDepthOne wCurr wPrev
      let lam := adaptiveGammaSafeguardingPow p r wCurr wPrev γ
      xCurr + wCurr - (lam * γ) • (xCurr - xPrev + wCurr - wPrev) := rfl

/-- Equivalence between `gammaAApNMStep` and `adaptiveGammaStep` on `EuclideanSpace ℝ (Fin n)`. -/
theorem gammaAApNMStep_eq_adaptiveGammaStep (r : ℝ)
    (xCurr xPrev wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    gammaAApNMStep r xCurr xPrev wCurr wPrev =
      adaptiveGammaStep (innerₗ (EuclideanSpace ℝ (Fin n))) r xCurr xPrev wCurr wPrev := by
  simp only [gammaAApNMStep_def, adaptiveGammaStep_def, adaptiveGammaStepPow_def,
    adaptiveGamma_def, adaptiveGammaSafeguarding_def, gammaDepthOne_eq_andersonOneWeight,
    formNorm_innerₗ]
  congr 2; abel

/-- Equivalence between `gammaAApNMStepPow` and `adaptiveGammaStepPow` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem gammaAApNMStepPow_eq_adaptiveGammaStepPow (p r : ℝ)
    (xCurr xPrev wCurr wPrev : EuclideanSpace ℝ (Fin n)) :
    gammaAApNMStepPow p r xCurr xPrev wCurr wPrev =
      adaptiveGammaStepPow (innerₗ (EuclideanSpace ℝ (Fin n))) p r xCurr xPrev wCurr wPrev := by
  simp only [gammaAApNMStepPow_def, adaptiveGammaStepPow_def, adaptiveGammaSafeguardingPow_def,
    gammaDepthOne_eq_andersonOneWeight, formNorm_innerₗ]
  congr 2; abel

/-- Iterate sequence generated by depth-1 $\gamma$-safeguarded perturbed Newton iteration with
safeguarding parameter $r$. -/
noncomputable def gammaAApNMIter (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | 1 => x₀ + pnmUpdateStep f (ΩSeq 0) (ωSeq 0) x₀
  | k + 2 =>
      let xPrev := gammaAApNMIter f ΩSeq ωSeq r x₀ k
      let xCurr := gammaAApNMIter f ΩSeq ωSeq r x₀ (k + 1)
      let wPrev := pnmUpdateStep f (ΩSeq k) (ωSeq k) xPrev
      let wCurr := pnmUpdateStep f (ΩSeq (k + 1)) (ωSeq (k + 1)) xCurr
      gammaAApNMStep r xCurr xPrev wCurr wPrev

@[simp]
theorem gammaAApNMIter_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gammaAApNMIter f ΩSeq ωSeq r x₀ 0 = x₀ := rfl

@[simp]
theorem gammaAApNMIter_one (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gammaAApNMIter f ΩSeq ωSeq r x₀ 1 = x₀ + pnmUpdateStep f (ΩSeq 0) (ωSeq 0) x₀ := rfl

theorem gammaAApNMIter_succ_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gammaAApNMIter f ΩSeq ωSeq r x₀ (k + 2) =
      gammaAApNMStep r
        (gammaAApNMIter f ΩSeq ωSeq r x₀ (k + 1))
        (gammaAApNMIter f ΩSeq ωSeq r x₀ k)
        (pnmUpdateStep f (ΩSeq (k + 1)) (ωSeq (k + 1))
          (gammaAApNMIter f ΩSeq ωSeq r x₀ (k + 1)))
        (pnmUpdateStep f (ΩSeq k) (ωSeq k) (gammaAApNMIter f ΩSeq ωSeq r x₀ k)) := rfl

/-- Asymptotic depth-1 safeguarded pNM trajectory: follows a preasymptotic sequence `xPre` up to
switch index $K_0$, resets with a pure pNM step $x_{K_0+1} = x_{K_0} + w_{K_0+1}$, and applies
`gammaAApNMStep` for $k \ge K_0 + 1$. -/
noncomputable def asymptoticGammaAApNMIter
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℝ) (K₀ : ℕ)
    (xPre : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if k < K₀ then xPre k
  else gammaAApNMIter f (fun j ↦ ΩSeq (K₀ + j)) (fun j ↦ ωSeq (K₀ + j)) r (xPre K₀) (k - K₀)

theorem asymptoticGammaAApNMIter_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℝ) (K₀ : ℕ)
    (xPre : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    asymptoticGammaAApNMIter f ΩSeq ωSeq r K₀ xPre k =
      if k < K₀ then xPre k
      else gammaAApNMIter f (fun j ↦ ΩSeq (K₀ + j)) (fun j ↦ ωSeq (K₀ + j)) r
        (xPre K₀) (k - K₀) := rfl

theorem asymptoticGammaAApNMIter_shift
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΩSeq : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℝ) (K₀ : ℕ)
    (xPre : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    asymptoticGammaAApNMIter f ΩSeq ωSeq r K₀ xPre (K₀ + j) =
      gammaAApNMIter f (fun i ↦ ΩSeq (K₀ + i)) (fun i ↦ ωSeq (K₀ + i)) r (xPre K₀) j := by
  rw [asymptoticGammaAApNMIter_def, ite_eq_right (by omega), Nat.add_sub_cancel_left]

end AndersonAndSafeguarding

section LevenbergMarquardtAlg

variable {n : ℕ}

/-- Levenberg–Marquardt update step. -/
noncomputable def lmStepPaper (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.levenbergMarquardtStep f μ x

theorem lmStepPaper_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lmStepPaper f μ x = Optimization.levenbergMarquardtStep f μ x := rfl

/-- Explicit normal-equation inverse formula
$w_{k+1} = -(f'(x_k)^T f'(x_k) + \mu_k I)^{-1} f'(x_k)^T f(x_k)$ for $\mu > 0$. -/
theorem lmStepPaper_eq_normal_inverse (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) :
    lmStepPaper f μ x =
      -(((fderiv ℝ f x).adjoint.comp (fderiv ℝ f x) +
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).inverse.comp
        (fderiv ℝ f x).adjoint) (f x) := by
  rw [lmStepPaper_def, Optimization.levenbergMarquardtStep_def,
    Optimization.opLmStep_eq_neg_inverse_comp_adjoint _ hμ]

/-- Levenberg–Marquardt iterate sequence with damping schedule $\{\mu_k\}$. -/
noncomputable def lmIterPaper (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => lmIterPaper f μSeq x₀ k + lmStepPaper f (μSeq k) (lmIterPaper f μSeq x₀ k)

@[simp]
theorem lmIterPaper_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    lmIterPaper f μSeq x₀ 0 = x₀ := rfl

@[simp]
theorem lmIterPaper_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    lmIterPaper f μSeq x₀ (k + 1) =
      lmIterPaper f μSeq x₀ k + lmStepPaper f (μSeq k) (lmIterPaper f μSeq x₀ k) := rfl

/-- Adaptive $\gamma$-safeguarded Levenberg–Marquardt iterate sequence with damping
$\mu_k = \mu_0 \|f(x_k)\|^p$. -/
noncomputable def gammaAALMIter (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ p r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | 1 => x₀ + lmStepPaper f (μ₀ * ‖f x₀‖ ^ p) x₀
  | k + 2 =>
      let xPrev := gammaAALMIter f μ₀ p r x₀ k
      let xCurr := gammaAALMIter f μ₀ p r x₀ (k + 1)
      let wPrev := lmStepPaper f (μ₀ * ‖f xPrev‖ ^ p) xPrev
      let wCurr := lmStepPaper f (μ₀ * ‖f xCurr‖ ^ p) xCurr
      gammaAApNMStep r xCurr xPrev wCurr wPrev

@[simp]
theorem gammaAALMIter_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ p r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gammaAALMIter f μ₀ p r x₀ 0 = x₀ := rfl

@[simp]
theorem gammaAALMIter_one (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ p r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gammaAALMIter f μ₀ p r x₀ 1 = x₀ + lmStepPaper f (μ₀ * ‖f x₀‖ ^ p) x₀ := rfl

theorem gammaAALMIter_succ_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ p r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gammaAALMIter f μ₀ p r x₀ (k + 2) =
      gammaAApNMStep r
        (gammaAALMIter f μ₀ p r x₀ (k + 1))
        (gammaAALMIter f μ₀ p r x₀ k)
        (lmStepPaper f (μ₀ * ‖f (gammaAALMIter f μ₀ p r x₀ (k + 1))‖ ^ p)
          (gammaAALMIter f μ₀ p r x₀ (k + 1)))
        (lmStepPaper f (μ₀ * ‖f (gammaAALMIter f μ₀ p r x₀ k)‖ ^ p)
          (gammaAALMIter f μ₀ p r x₀ k)) := rfl

end LevenbergMarquardtAlg

end Papers.arxiv_2508_12513

end
