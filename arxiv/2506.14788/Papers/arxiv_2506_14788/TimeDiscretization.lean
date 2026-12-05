module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Mamun Miah, Ryuhei Wakida, Masato
   Kimura, "Energy-consistent dynamic fracture phase field models: unilateral constraints and
   finite element simulations", arXiv:2506.14788 (v1), https://arxiv.org/abs/2506.14788.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import Papers.arxiv_2506_14788.ConstitutiveTensors
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Implicit Time Discretization and Weak Formulation for DF-PFM

Formalizes the uniform time-stepping grid, initial step assignment `\eqref{uz0}`, backward
difference extrapolation, and linear implicit weak formulations with Lax--Milgram existence and
uniqueness for the standard dynamic fracture phase field model (Section 4 and Section 4.1 of
Miah, Wakida, and Kimura, `arXiv:2506.14788v1`).

## Main declarations

* `Papers.«arxiv-2506.14788».timeStep`, `Papers.«arxiv-2506.14788».gridTime`,
  `Papers.«arxiv-2506.14788».initialDispOne`, `Papers.«arxiv-2506.14788».extrapolatedDisp`,
  `Papers.«arxiv-2506.14788».IsInAffineDirichletSpace`: uniform time grid `\tau = T / m`,
  initial step `\eqref{uz0}`, backward-difference extrapolation
  `\tilde{u}^{k-1} = 2 u^{k-1} - u^{k-2}`, and affine Dirichlet manifold
  `V(g^k) = H^1_{\Gamma_D}(\Omega; \mathbb{R}^d) + g^k`.
* `Papers.«arxiv-2506.14788».sobolevStrainMatrix`,
  `Papers.«arxiv-2506.14788».integral_norm_sobolevStrainMatrix_sq`: pointwise symmetric strain
  matrix of a Sobolev vector field `u \in H^1(\Omega; \mathbb{R}^d)` and its `L^2` norm identity.
* `Papers.«arxiv-2506.14788».dfpfmStepBilin`, `Papers.«arxiv-2506.14788».IsWeakDFPFMDispStep`,
  `Papers.«arxiv-2506.14788».existsUnique_weakDFPFMDispStep`: weak displacement formulation
  `\eqref{uk}` for the standard DF-PFM and its Lax--Milgram existence and uniqueness.
* `Papers.«arxiv-2506.14788».phaseFieldStepBilin`, `Papers.«arxiv-2506.14788».IsWeakPhaseFieldStep`,
  `Papers.«arxiv-2506.14788».existsUnique_weakPhaseFieldStep`,
  `Papers.«arxiv-2506.14788».irreversiblePhaseUpdate`: weak phase-field step `\eqref{d-DF2}`,
  Lax--Milgram existence and uniqueness, and unilateral irreversibility projection `\eqref{d-DF6}`.

## Source correspondence

* `Wave_NP-F-PFM-arXiv-v3.tex`:
  Section 4 (`\eqref{uz0}`) and Section 4.1 (`\eqref{d-DF}`, `\eqref{uk}`, Lax--Milgram remark,
  weak `\tilde{z}^k` system).

## Formalization notes

None in this module (Section 4.2 discrepancies are formalized in
`UnilateralTimeDiscretization.lean` and disproved in `BenchmarkAndErrata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2506_14788

open Elasticity Matrix MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Time Grid, Initial Data, and Affine Dirichlet Spaces (`\eqref{uz0}`) -/

section TimeGrid

/-- Uniform time increment `\tau = T / m` for `m \ge 2` subintervals on `[0, T]`. -/
noncomputable def timeStep (T : ℝ) (m : ℕ) : ℝ :=
  T / (m : ℝ)

theorem timeStep_def (T : ℝ) (m : ℕ) : timeStep T m = T / (m : ℝ) := rfl

theorem timeStep_pos {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 2 ≤ m) : 0 < timeStep T m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos hT hm0

/-- Discrete time node `t_k = k \tau`. -/
noncomputable def gridTime (T : ℝ) (m k : ℕ) : ℝ :=
  (k : ℝ) * timeStep T m

theorem gridTime_def (T : ℝ) (m k : ℕ) : gridTime T m k = (k : ℝ) * timeStep T m := rfl

@[simp]
theorem gridTime_zero (T : ℝ) (m : ℕ) : gridTime T m 0 = 0 := by
  simp [gridTime_def]

/-- First-step displacement initialization `u^1 = u_0 + \tau v_0` (`\eqref{uz0}`). -/
def initialDispOne {d : ℕ}
    (u0 v0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tau : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u0 x + tau • v0 x

theorem initialDispOne_def {d : ℕ}
    (u0 v0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tau : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    initialDispOne u0 v0 tau x = u0 x + tau • v0 x := rfl

/-- Second-order backward-difference extrapolation `\tilde{u}^{k-1} = 2 u^{k-1} - u^{k-2}`. -/
def extrapolatedDisp {E : Type*} [AddCommGroup E] [Module ℝ E] (uPrev uPrev2 : E) : E :=
  (2 : ℝ) • uPrev - uPrev2

theorem extrapolatedDisp_def {E : Type*} [AddCommGroup E] [Module ℝ E] (uPrev uPrev2 : E) :
    extrapolatedDisp uPrev uPrev2 = (2 : ℝ) • uPrev - uPrev2 := rfl

/-- Membership in the affine Dirichlet space
`V(g^k) = H^1_{\Gamma_D}(\Omega; \mathbb{R}^d) + g^k`. -/
def IsInAffineDirichletSpace {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (gk u : SobolevH1Vec Ω) : Prop :=
  u - gk ∈ mixedDirichletSubmodule hd hLip ΓD

theorem isInAffineDirichletSpace_def {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (gk u : SobolevH1Vec Ω) :
    IsInAffineDirichletSpace hd hLip ΓD gk u =
      (u - gk ∈ mixedDirichletSubmodule hd hLip ΓD) := rfl

@[simp]
theorem isInAffineDirichletSpace_iff {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (gk u : SobolevH1Vec Ω) :
    IsInAffineDirichletSpace hd hLip ΓD gk u ↔
      u - gk ∈ mixedDirichletSubmodule hd hLip ΓD := Iff.rfl

end TimeGrid

/-! ### 2. Sobolev Strain Contraction and `L^2` Pairing Helpers -/

section StrainHelpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise symmetric strain matrix `e[u](x) \in \mathbb{R}^{d \times d}` of a Sobolev vector
field `u \in H^1(\Omega; \mathbb{R}^d)`. -/
noncomputable def sobolevStrainMatrix (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ sobolevSymmStrainL u i j x

theorem sobolevStrainMatrix_apply (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    sobolevStrainMatrix u x i j = sobolevSymmStrainL u i j x := rfl

/-- The pointwise strain matrix `sobolevStrainMatrix u x` is symmetric everywhere. -/
theorem isSymm_sobolevStrainMatrix (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : (sobolevStrainMatrix u x).IsSymm := by
  ext i j
  simp only [transpose_apply, sobolevStrainMatrix_apply, sobolevSymmStrainL_symm]

/-- Almost everywhere on `Ω`,
`sobolevStrainMatrix (u + v) x = sobolevStrainMatrix u x + sobolevStrainMatrix v x`. -/
theorem sobolevStrainMatrix_add_ae (u v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevStrainMatrix (u + v) x = sobolevStrainMatrix u x + sobolevStrainMatrix v x := by
  have hij : ∀ i j : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        sobolevSymmStrainL (u + v) i j x =
          sobolevSymmStrainL u i j x + sobolevSymmStrainL v i j x := fun i j ↦ by
    have h1 : sobolevSymmStrainL (u + v) i j =
        sobolevSymmStrainL u i j + sobolevSymmStrainL v i j := by
      rw [map_add, PiLp.add_apply, PiLp.add_apply]
    rw [h1]
    exact Lp.coeFn_add _ _
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hij i j] with x hx
  ext i j
  exact hx i j

/-- Almost everywhere on `Ω`, `sobolevStrainMatrix (c • u) x = c • sobolevStrainMatrix u x`. -/
theorem sobolevStrainMatrix_smul_ae (c : ℝ) (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevStrainMatrix (c • u) x = c • sobolevStrainMatrix u x := by
  have hij : ∀ i j : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        sobolevSymmStrainL (c • u) i j x = c * sobolevSymmStrainL u i j x := fun i j ↦ by
    have h1 : sobolevSymmStrainL (c • u) i j = c • sobolevSymmStrainL u i j := by
      rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]
    rw [h1]
    exact Lp.coeFn_smul c _
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hij i j] with x hx
  ext i j
  exact hx i j

/-- Pointwise Frobenius norm squared of `sobolevStrainMatrix u x` equals the `L^2`-entry sum. -/
theorem norm_sobolevStrainMatrix_sq (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖sobolevStrainMatrix u x‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevStrainMatrix_apply, sq]

/-- Pointwise trace of `sobolevStrainMatrix u x` agrees a.e. with `sobolevDivL u x`. -/
theorem trace_sobolevStrainMatrix_ae (u : SobolevH1Vec Ω) :
    (fun x ↦ (sobolevStrainMatrix u x).trace) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      sobolevDivL u := by
  have hsum : ∀ i : Fin d,
      (fun x ↦ sobolevSymmStrainL u i i x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ w1pPartialDerivL i (u i) x := fun i ↦ by
    rw [sobolevSymmStrainL_diag]
  have hfin : (fun x ↦ ∑ i : Fin d, sobolevSymmStrainL u i i x) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, w1pPartialDerivL i (u i) x := by
    filter_upwards [ae_all_iff.mpr hsum] with x hx
    exact Finset.sum_congr rfl fun i _ ↦ hx i
  have hdiv : (sobolevDivL u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, w1pPartialDerivL i (u i) x := by
    rw [sobolevDivL_apply]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 _
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (w1pPartialDerivL a (u a)) (∑ i ∈ s, w1pPartialDerivL i (u i)),
        ih] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2]
  filter_upwards [hfin, hdiv] with x hx1 hx2
  simp only [Matrix.trace, Matrix.diag, sobolevStrainMatrix_apply, hx1, hx2]

theorem integral_lp_sq_eq_norm_sq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 μ) :
    ∫ x, (f x) ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq])

/-- Integral of `‖sobolevStrainMatrix u x‖²` over `Ω` equals `‖sobolevSymmStrainL u‖²`. -/
theorem integral_norm_sobolevStrainMatrix_sq (u : SobolevH1Vec Ω) :
    ∫ x, ‖sobolevStrainMatrix u x‖ ^ 2 ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      ‖sobolevSymmStrainL u‖ ^ 2 := by
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun x ↦ (sobolevSymmStrainL u i j x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i j ↦
    ((Lp.memLp (sobolevSymmStrainL u i j)).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  simp_rw [norm_sobolevStrainMatrix_sq]
  rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j,
      PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_lp_sq_eq_norm_sq (sobolevSymmStrainL u i j)

/-- Square-integrability of the pointwise strain Frobenius norm `‖sobolevStrainMatrix u x‖`. -/
theorem memLp_norm_sobolevStrainMatrix (u : SobolevH1Vec Ω) :
    MemLp (fun x ↦ ‖sobolevStrainMatrix u x‖) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖sobolevStrainMatrix u x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have heq : (fun x ↦ ‖sobolevStrainMatrix u x‖) =
        fun x ↦ √(∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2) := by
      ext x
      rw [← norm_sobolevStrainMatrix_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    have hcomp : ∀ i j : Fin d, AEStronglyMeasurable (fun x ↦ sobolevSymmStrainL u i j x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      fun _ _ ↦ Lp.aestronglyMeasurable _
    exact Real.continuous_sqrt.comp_aestronglyMeasurable (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  simp_rw [Real.norm_eq_abs, sq_abs, norm_sobolevStrainMatrix_sq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((Lp.memLp (sobolevSymmStrainL u i j)).norm.integrable_sq).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Cauchy--Schwarz bound on `L²(Ω)` for two `MemLp` real functions. -/
theorem abs_integral_mul_le_of_memLp
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  let fLp : Lp ℝ 2 μ := hf.toLp f
  let gLp : Lp ℝ 2 μ := hg.toLp g
  have hint : ∫ x, f x * g x ∂μ = ⟪fLp, gLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    dsimp only [fLp, gLp]
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnf : ‖fLp‖ = √(∫ x, f x ^ 2 ∂μ) := by
    have h1 : ‖fLp‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
      rw [← integral_lp_sq_eq_norm_sq fLp]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      dsimp only [fLp]; rw [hx]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hng : ‖gLp‖ = √(∫ x, g x ^ 2 ∂μ) := by
    have h1 : ‖gLp‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
      rw [← integral_lp_sq_eq_norm_sq gLp]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      dsimp only [gLp]; rw [hx]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  rw [hint, ← hnf, ← hng]
  exact abs_real_inner_le_norm fLp gLp

/-- The `L^2(Ω)` integral of `‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖` is bounded
by `‖sobolevSymmStrainL u‖ * ‖sobolevSymmStrainL v‖`. -/
theorem integral_mul_norm_sobolevStrainMatrix_le (u v : SobolevH1Vec Ω) :
    ∫ x, ‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
      ‖sobolevSymmStrainL u‖ * ‖sobolevSymmStrainL v‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hnn : 0 ≤ ∫ x, ‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖ ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  have hcs := abs_integral_mul_le_of_memLp
    (memLp_norm_sobolevStrainMatrix u) (memLp_norm_sobolevStrainMatrix v)
  rw [abs_of_nonneg hnn, integral_norm_sobolevStrainMatrix_sq,
    integral_norm_sobolevStrainMatrix_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hcs
  exact hcs

/-- Pointwise Cauchy--Schwarz bound for a fourth-order tensor `C` on matrices. -/
theorem abs_frobenius_inner_applyMatrix_le (C : FourthOrderTensor (Fin d))
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    |⟪applyMatrix C A, B⟫_ℝ| ≤
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, |C i j k l|) * ‖A‖ * ‖B‖ := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hentry : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d), |M i j| ≤ ‖M‖ := fun M i j ↦ by
    have hsq : |M i j| ^ 2 ≤ ‖M‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, sq_abs]
      have h1 : M i j * M i j ≤ ∑ l : Fin d, M i l * M i l :=
        Finset.single_le_sum (f := fun l : Fin d ↦ M i l * M i l) (fun _ _ ↦ mul_self_nonneg _)
          (Finset.mem_univ j)
      have h2 : ∑ l : Fin d, M i l * M i l ≤ ∑ k : Fin d, ∑ l : Fin d, M k l * M k l :=
        Finset.single_le_sum (f := fun k : Fin d ↦ ∑ l : Fin d, M k l * M k l)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      linarith
    nlinarith [abs_nonneg (M i j), norm_nonneg M]
  calc |∑ i : Fin d, ∑ j : Fin d, applyMatrix C A i j * B i j|
      ≤ ∑ i : Fin d, |∑ j : Fin d, applyMatrix C A i j * B i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |applyMatrix C A i j * B i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d,
          (∑ k : Fin d, ∑ l : Fin d, |C i j k l|) * ‖A‖ * ‖B‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, applyMatrix_apply]
        have hCA : |∑ k : Fin d, ∑ l : Fin d, C i j k l * A k l| ≤
            (∑ k : Fin d, ∑ l : Fin d, |C i j k l|) * ‖A‖ := by
          calc |∑ k : Fin d, ∑ l : Fin d, C i j k l * A k l|
              ≤ ∑ k : Fin d, |∑ l : Fin d, C i j k l * A k l| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin d, ∑ l : Fin d, |C i j k l * A k l| :=
                Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin d, ∑ l : Fin d, |C i j k l| * ‖A‖ := by
                refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hentry A k l) (abs_nonneg _)
            _ = (∑ k : Fin d, ∑ l : Fin d, |C i j k l|) * ‖A‖ := by
                simp_rw [← Finset.sum_mul]
        calc |∑ k : Fin d, ∑ l : Fin d, C i j k l * A k l| * |B i j|
            ≤ ((∑ k : Fin d, ∑ l : Fin d, |C i j k l|) * ‖A‖) * ‖B‖ :=
              mul_le_mul hCA (hentry B i j) (abs_nonneg _) (by positivity)
          _ = (∑ k : Fin d, ∑ l : Fin d, |C i j k l|) * ‖A‖ * ‖B‖ := by ring
    _ = (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, |C i j k l|) * ‖A‖ * ‖B‖ := by
        simp_rw [← Finset.sum_mul]

/-- The `L^2(Ω)` integral of `∑ a, W1p.value (u a) x * W1p.value (v a) x` equals
`⟪sobolevH1VecValueL u, sobolevH1VecValueL v⟫_ℝ`. -/
theorem integral_sum_value_mul_eq_inner (u v : SobolevH1Vec Ω) :
    ∫ x, (∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x)
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      ⟪sobolevH1VecValueL u, sobolevH1VecValueL v⟫_ℝ := by
  have hcomp : ∀ a : Fin d,
      Integrable (fun x ↦ W1p.value (u a) x * W1p.value (v a) x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun a ↦
    (Lp.memLp (W1p.value (u a))).integrable_mul (Lp.memLp (W1p.value (v a)))
  rw [integral_finsetSum Finset.univ fun a _ ↦ hcomp a, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sobolevH1VecValueL_apply, sobolevH1VecValueL_apply, W1p.inner_value_eq_setIntegral]

theorem norm_sobolevSymmStrainL_le_self (u : SobolevH1Vec Ω) :
    ‖sobolevSymmStrainL u‖ ≤ ‖u‖ := by
  have hgrad : ‖sobolevGradL u‖ ≤ ‖u‖ :=
    le_of_sq_le_sq (by
      rw [norm_sobolevH1Vec_sq_eq]
      linarith [sq_nonneg ‖sobolevH1VecValueL u‖]) (norm_nonneg u)
  exact (norm_sobolevSymmStrainL_le_norm_sobolevGradL u).trans hgrad

end StrainHelpers

/-! ### 3. Section 4.1: Linear Implicit DF-PFM Time-Step Equations and Lax--Milgram -/

section DFPFMTimeStep

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise bilinear integrand of the DF-PFM displacement step `\eqref{uk}`:
`(1 - z_{k-1}(x))^2 \langle \sigma[u](x), e[v](x) \rangle`
`+ (\rho / \tau^2) \langle u(x), v(x) \rangle`. -/
noncomputable def dfpfmStepIntegrand
    (C : FourthOrderTensor (Fin d))
    (zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau : ℝ)
    (u v : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - zPrev x) ^ 2 * ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ +
    (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x

theorem integrable_dfpfmStepElasticPart
    (C : FourthOrderTensor (Fin d))
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz : ℝ} (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 - zPrev x) ^ 2 ≤ Mz)
    (u v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ (1 - zPrev x) ^ 2 *
        ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let MC : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, |C i j k l|
  have hMC_nn : 0 ≤ MC := by positivity
  have hdom : Integrable (fun x ↦ max Mz 0 *
      (MC * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖))) μ := by
    simpa only [Pi.mul_apply] using
      (((memLp_norm_sobolevStrainMatrix u).integrable_mul
        (memLp_norm_sobolevStrainMatrix v)).const_mul MC).const_mul (max Mz 0)
  have hmeas_el : AEStronglyMeasurable (fun x ↦ (1 - zPrev x) ^ 2 *
      ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ) μ := by
    have hs : ∀ i j : Fin d, AEStronglyMeasurable (fun x ↦ sobolevStrainMatrix u x i j) μ :=
      fun _ _ ↦ Lp.aestronglyMeasurable _
    have hs2 : ∀ i j : Fin d, AEStronglyMeasurable (fun x ↦ sobolevStrainMatrix v x i j) μ :=
      fun _ _ ↦ Lp.aestronglyMeasurable _
    simp only [elasticStress_def, frobenius_real_inner_eq_sum_mul, applyMatrix_apply]
    fun_prop
  refine hdom.mono' hmeas_el ?_
  filter_upwards [hMz] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), elasticStress_def]
  have hca := abs_frobenius_inner_applyMatrix_le C
    (sobolevStrainMatrix u x) (sobolevStrainMatrix v x)
  calc (1 - zPrev x) ^ 2 *
        |⟪applyMatrix C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ|
      ≤ max Mz 0 * (MC * ‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) :=
        mul_le_mul (hx.trans (le_max_left _ _)) hca (abs_nonneg _) (le_max_right _ _)
    _ = max Mz 0 * (MC * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖)) := by ring

theorem integrable_dfpfmStepMassPart (rho tau : ℝ) (u v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (integrable_finsetSum Finset.univ
    (fun a _ ↦
      (Lp.memLp (W1p.value (u a))).integrable_mul (Lp.memLp (W1p.value (v a))))).const_mul _

/-- Integrability of `dfpfmStepIntegrand` whenever `(1 - z_{k-1})^2` is a.e. bounded. -/
theorem integrable_dfpfmStepIntegrand
    (C : FourthOrderTensor (Fin d))
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz : ℝ} (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u v : SobolevH1Vec Ω) :
    Integrable (dfpfmStepIntegrand C zPrev rho tau u v)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (integrable_dfpfmStepElasticPart C hz_meas hMz u v).add (integrable_dfpfmStepMassPart rho tau u v)

theorem frobenius_inner_smul_right_real {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem dfpfmStepIntegrand_add_right_ae
    (C : FourthOrderTensor (Fin d)) (zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau : ℝ) (u v1 v2 : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      dfpfmStepIntegrand C zPrev rho tau u (v1 + v2) x =
        dfpfmStepIntegrand C zPrev rho tau u v1 x +
          dfpfmStepIntegrand C zPrev rho tau u v2 x := by
  have hval : ∀ a : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((v1 + v2) a) x = W1p.value (v1 a) x + W1p.value (v2 a) x := fun a ↦ by
    rw [PiLp.add_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [sobolevStrainMatrix_add_ae v1 v2, ae_all_iff.mpr hval] with x hstr hv
  simp only [dfpfmStepIntegrand, hstr, inner_add_right, hv, mul_add, Finset.sum_add_distrib]
  ring

theorem dfpfmStepIntegrand_smul_right_ae
    (C : FourthOrderTensor (Fin d)) (zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau c : ℝ) (u v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      dfpfmStepIntegrand C zPrev rho tau u (c • v) x =
        c * dfpfmStepIntegrand C zPrev rho tau u v x := by
  have hval : ∀ a : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((c • v) a) x = c * W1p.value (v a) x := fun a ↦ by
    rw [PiLp.smul_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_smul]
    exact Lp.coeFn_smul c _
  filter_upwards [sobolevStrainMatrix_smul_ae c v, ae_all_iff.mpr hval] with x hstr hv
  simp only [dfpfmStepIntegrand, hstr, frobenius_inner_smul_right_real, hv]
  have hsum : (∑ a : Fin d, W1p.value (u a) x * (c * W1p.value (v a) x)) =
      c * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]
  ring

theorem dfpfmStepIntegrand_add_left_ae
    (C : FourthOrderTensor (Fin d)) (zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau : ℝ) (u1 u2 v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      dfpfmStepIntegrand C zPrev rho tau (u1 + u2) v x =
        dfpfmStepIntegrand C zPrev rho tau u1 v x +
          dfpfmStepIntegrand C zPrev rho tau u2 v x := by
  have hval : ∀ a : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((u1 + u2) a) x = W1p.value (u1 a) x + W1p.value (u2 a) x := fun a ↦ by
    rw [PiLp.add_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [sobolevStrainMatrix_add_ae u1 u2, ae_all_iff.mpr hval] with x hstr hv
  have hstress : elasticStress C (sobolevStrainMatrix u1 x + sobolevStrainMatrix u2 x) =
      elasticStress C (sobolevStrainMatrix u1 x) +
        elasticStress C (sobolevStrainMatrix u2 x) := by
    ext i j
    simp only [elasticStress_def, applyMatrix_apply, Matrix.add_apply]
    simp_rw [mul_add, Finset.sum_add_distrib]
  simp only [dfpfmStepIntegrand, hstr, hstress, inner_add_left, hv, add_mul,
    Finset.sum_add_distrib]
  ring

theorem dfpfmStepIntegrand_smul_left_ae
    (C : FourthOrderTensor (Fin d)) (zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau c : ℝ) (u v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      dfpfmStepIntegrand C zPrev rho tau (c • u) v x =
        c * dfpfmStepIntegrand C zPrev rho tau u v x := by
  have hval : ∀ a : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((c • u) a) x = c * W1p.value (u a) x := fun a ↦ by
    rw [PiLp.smul_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_smul]
    exact Lp.coeFn_smul c _
  filter_upwards [sobolevStrainMatrix_smul_ae c u, ae_all_iff.mpr hval] with x hstr hv
  have hstress : elasticStress C (c • sobolevStrainMatrix u x) =
      c • elasticStress C (sobolevStrainMatrix u x) := by
    ext i j
    simp only [elasticStress_def, applyMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [dfpfmStepIntegrand, hstr, hstress, frobenius_inner_smul_left, RCLike.conj_to_real, hv]
  have hsum : (∑ a : Fin d, c * W1p.value (u a) x * W1p.value (v a) x) =
      c * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]
  ring

theorem dfpfmStepIntegral_bound
    (C : FourthOrderTensor (Fin d))
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz : ℝ} (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u v : SobolevH1Vec Ω) :
    ‖∫ x, dfpfmStepIntegrand C zPrev rho tau u v x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))‖ ≤
      (max Mz 0 * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, |C i j k l|) +
        |rho / tau ^ 2|) * ‖u‖ * ‖v‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let MC : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, |C i j k l|
  have hMC_nn : 0 ≤ MC := by positivity
  have hint1 := integrable_dfpfmStepElasticPart C hz_meas hMz u v
  have hint2 := integrable_dfpfmStepMassPart rho tau u v
  have hsplit : ∫ x, dfpfmStepIntegrand C zPrev rho tau u v x ∂μ =
      (∫ x, (1 - zPrev x) ^ 2 *
        ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ ∂μ) +
      ∫ x, (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x ∂μ :=
    integral_add hint1 hint2
  have hb1 : |∫ x, (1 - zPrev x) ^ 2 *
      ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ ∂μ| ≤
      max Mz 0 * MC * ‖u‖ * ‖v‖ := by
    have hmono : |∫ x, (1 - zPrev x) ^ 2 *
        ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ ∂μ| ≤
        ∫ x, max Mz 0 * (MC * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖)) ∂μ := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hint1.abs ?_ ?_)
      · simpa only [Pi.mul_apply] using
          (((memLp_norm_sobolevStrainMatrix u).integrable_mul
            (memLp_norm_sobolevStrainMatrix v)).const_mul MC).const_mul (max Mz 0)
      · filter_upwards [hMz] with x hx
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), elasticStress_def]
        have hca := abs_frobenius_inner_applyMatrix_le C
          (sobolevStrainMatrix u x) (sobolevStrainMatrix v x)
        calc (1 - zPrev x) ^ 2 *
              |⟪applyMatrix C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ|
            ≤ max Mz 0 * (MC * ‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) :=
              mul_le_mul (hx.trans (le_max_left _ _)) hca (abs_nonneg _) (le_max_right _ _)
          _ = max Mz 0 * (MC * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖)) := by ring
    rw [integral_const_mul, integral_const_mul] at hmono
    have hstrain_u : ‖sobolevSymmStrainL u‖ ≤ ‖u‖ := norm_sobolevSymmStrainL_le_self u
    have hstrain_v : ‖sobolevSymmStrainL v‖ ≤ ‖v‖ := norm_sobolevSymmStrainL_le_self v
    calc |∫ x, (1 - zPrev x) ^ 2 *
          ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ ∂μ|
        ≤ max Mz 0 * (MC * ∫ x, ‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖ ∂μ) :=
          hmono
      _ ≤ max Mz 0 * (MC * (‖sobolevSymmStrainL u‖ * ‖sobolevSymmStrainL v‖)) := by
          gcongr
          exact integral_mul_norm_sobolevStrainMatrix_le u v
      _ ≤ max Mz 0 * (MC * (‖u‖ * ‖v‖)) := by gcongr
      _ = max Mz 0 * MC * ‖u‖ * ‖v‖ := by ring
  have hb2 : |∫ x, (rho / tau ^ 2) *
      ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x ∂μ| ≤
      |rho / tau ^ 2| * ‖u‖ * ‖v‖ := by
    rw [integral_const_mul, abs_mul, integral_sum_value_mul_eq_inner]
    calc |rho / tau ^ 2| * |⟪sobolevH1VecValueL u, sobolevH1VecValueL v⟫_ℝ|
        ≤ |rho / tau ^ 2| * (‖sobolevH1VecValueL u‖ * ‖sobolevH1VecValueL v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |rho / tau ^ 2| * (‖u‖ * ‖v‖) := by
          gcongr
          · exact norm_sobolevH1VecValueL_le u
          · exact norm_sobolevH1VecValueL_le v
      _ = |rho / tau ^ 2| * ‖u‖ * ‖v‖ := by ring
  rw [Real.norm_eq_abs, hsplit]
  calc |(∫ x, (1 - zPrev x) ^ 2 *
          ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ ∂μ) +
        ∫ x, (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x ∂μ|
      ≤ |∫ x, (1 - zPrev x) ^ 2 *
          ⟪elasticStress C (sobolevStrainMatrix u x), sobolevStrainMatrix v x⟫_ℝ ∂μ| +
        |∫ x, (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x ∂μ| :=
        abs_add_le _ _
    _ ≤ max Mz 0 * MC * ‖u‖ * ‖v‖ + |rho / tau ^ 2| * ‖u‖ * ‖v‖ := add_le_add hb1 hb2
    _ = (max Mz 0 * MC + |rho / tau ^ 2|) * ‖u‖ * ‖v‖ := by ring

/-- Continuous bilinear form on `H^1(\Omega; \mathbb{R}^d)` for the DF-PFM time-discrete
displacement equation `\eqref{uk}`. -/
noncomputable def dfpfmStepBilin
    (C : FourthOrderTensor (Fin d))
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz : ℝ} (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) : SobolevH1Vec Ω →L[ℝ] SobolevH1Vec Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ∫ x, dfpfmStepIntegrand C zPrev rho tau u v x
              ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
          map_add' := fun v1 v2 ↦
            (integral_congr_ae (dfpfmStepIntegrand_add_right_ae C zPrev rho tau u v1 v2)).trans
              (integral_add
                (integrable_dfpfmStepIntegrand C hz_meas hMz rho tau u v1)
                (integrable_dfpfmStepIntegrand C hz_meas hMz rho tau u v2))
          map_smul' := fun c v ↦
            (integral_congr_ae (dfpfmStepIntegrand_smul_right_ae C zPrev rho tau c u v)).trans
              (integral_const_mul c _) }
      map_add' := fun u1 u2 ↦ LinearMap.ext fun v ↦
        (integral_congr_ae (dfpfmStepIntegrand_add_left_ae C zPrev rho tau u1 u2 v)).trans
          (integral_add
            (integrable_dfpfmStepIntegrand C hz_meas hMz rho tau u1 v)
            (integrable_dfpfmStepIntegrand C hz_meas hMz rho tau u2 v))
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦
        (integral_congr_ae (dfpfmStepIntegrand_smul_left_ae C zPrev rho tau c u v)).trans
          (integral_const_mul c _) }
    (max Mz 0 * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, |C i j k l|) +
      |rho / tau ^ 2|)
    (dfpfmStepIntegral_bound C hz_meas hMz rho tau)

theorem dfpfmStepBilin_apply
    (C : FourthOrderTensor (Fin d))
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz : ℝ} (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u v : SobolevH1Vec Ω) :
    dfpfmStepBilin C hz_meas hMz rho tau u v =
      ∫ x, dfpfmStepIntegrand C zPrev rho tau u v x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl

theorem dfpfmStepBilin_add_left
    (C : FourthOrderTensor (Fin d))
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz : ℝ} (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u1 u2 v : SobolevH1Vec Ω) :
    dfpfmStepBilin C hz_meas hMz rho tau (u1 + u2) v =
      dfpfmStepBilin C hz_meas hMz rho tau u1 v + dfpfmStepBilin C hz_meas hMz rho tau u2 v := by
  rw [dfpfmStepBilin_apply, dfpfmStepBilin_apply, dfpfmStepBilin_apply]
  exact (integral_congr_ae (dfpfmStepIntegrand_add_left_ae C zPrev rho tau u1 u2 v)).trans
    (integral_add
      (integrable_dfpfmStepIntegrand C hz_meas hMz rho tau u1 v)
      (integrable_dfpfmStepIntegrand C hz_meas hMz rho tau u2 v))

theorem dfpfmStepBilin_sub_left
    (C : FourthOrderTensor (Fin d))
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz : ℝ} (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u1 u2 v : SobolevH1Vec Ω) :
    dfpfmStepBilin C hz_meas hMz rho tau (u1 - u2) v =
      dfpfmStepBilin C hz_meas hMz rho tau u1 v - dfpfmStepBilin C hz_meas hMz rho tau u2 v := by
  have h := dfpfmStepBilin_add_left C hz_meas hMz rho tau (u1 - u2) u2 v
  rw [sub_add_cancel] at h
  linarith

/-- Coercivity of `dfpfmStepBilin` restricted to `H^1_{\Gamma_D}(\Omega; \mathbb{R}^d)` via the
clamped first Korn inequality whenever `(1 - z_{k-1})^2 \ge \delta > 0` a.e. and `\rho \ge 0`. -/
theorem isCoercive_dfpfmStepBilin_clamped
    (hd : 0 < d)
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {C : FourthOrderTensor (Fin d)} {cstar : ℝ}
    (hC : IsCoerciveElasticityTensor C cstar)
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz delta : ℝ}
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (hdelta : 0 < delta)
    (hdeg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), delta ≤ (1 - zPrev x) ^ 2)
    {rho : ℝ} (hrho : 0 ≤ rho) (tau : ℝ) :
    IsCoercive ((dfpfmStepBilin C hz_meas hMz rho tau).bilinearComp
      (mixedDirichletSubmodule hd hLip ΓD).subtypeL
      (mixedDirichletSubmodule hd hLip ΓD).subtypeL) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨CK, hCK, hKorn⟩ := korn_first_clamped_inequality hd hLip hconn hΓD_meas hΓD_sub hΓD_pos
  have hcstar : 0 < cstar := hC.1
  refine ⟨delta * cstar * CK, mul_pos (mul_pos hdelta hcstar) hCK, fun v ↦ ?_⟩
  change dfpfmStepBilin C hz_meas hMz rho tau (v : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) ≥ _
  rw [dfpfmStepBilin_apply]
  have hpt : ∀ᵐ x ∂μ,
      delta * cstar * ‖sobolevStrainMatrix (v : SobolevH1Vec Ω) x‖ ^ 2 ≤
        dfpfmStepIntegrand C zPrev rho tau (v : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) x := by
    filter_upwards [hdeg] with x hx
    have hcel : cstar * ‖sobolevStrainMatrix (v : SobolevH1Vec Ω) x‖ ^ 2 ≤
        ⟪elasticStress C (sobolevStrainMatrix (v : SobolevH1Vec Ω) x),
          sobolevStrainMatrix (v : SobolevH1Vec Ω) x⟫_ℝ :=
      hC.2 _ (isSymm_sobolevStrainMatrix (v : SobolevH1Vec Ω) x)
    have hmass : 0 ≤ (rho / tau ^ 2) *
        ∑ a : Fin d,
          W1p.value ((v : SobolevH1Vec Ω) a) x * W1p.value ((v : SobolevH1Vec Ω) a) x := by
      have hsq : 0 ≤ ∑ a : Fin d,
          W1p.value ((v : SobolevH1Vec Ω) a) x * W1p.value ((v : SobolevH1Vec Ω) a) x :=
        Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
      exact mul_nonneg (div_nonneg hrho (sq_nonneg tau)) hsq
    have h1 : delta * cstar * ‖sobolevStrainMatrix (v : SobolevH1Vec Ω) x‖ ^ 2 ≤
        (1 - zPrev x) ^ 2 *
          ⟪elasticStress C (sobolevStrainMatrix (v : SobolevH1Vec Ω) x),
            sobolevStrainMatrix (v : SobolevH1Vec Ω) x⟫_ℝ := by
      calc delta * cstar * ‖sobolevStrainMatrix (v : SobolevH1Vec Ω) x‖ ^ 2
          = delta * (cstar * ‖sobolevStrainMatrix (v : SobolevH1Vec Ω) x‖ ^ 2) := by ring
        _ ≤ (1 - zPrev x) ^ 2 *
              ⟪elasticStress C (sobolevStrainMatrix (v : SobolevH1Vec Ω) x),
                sobolevStrainMatrix (v : SobolevH1Vec Ω) x⟫_ℝ :=
            mul_le_mul hx hcel (mul_nonneg hcstar.le (sq_nonneg _)) (sq_nonneg _)
    simp only [dfpfmStepIntegrand]
    linarith
  have hint_lhs : Integrable (fun x ↦
      delta * cstar * ‖sobolevStrainMatrix (v : SobolevH1Vec Ω) x‖ ^ 2) μ := by
    simp_rw [norm_sobolevStrainMatrix_sq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        ((Lp.memLp (sobolevSymmStrainL (v : SobolevH1Vec Ω) i j)).norm.integrable_sq).congr
          (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])).const_mul _
  have hint_rhs := integrable_dfpfmStepIntegrand C hz_meas hMz rho tau
    (v : SobolevH1Vec Ω) (v : SobolevH1Vec Ω)
  have hmono := integral_mono_ae hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_norm_sobolevStrainMatrix_sq] at hmono
  have hk := hKorn v
  calc delta * cstar * CK * ‖v‖ * ‖v‖
      = delta * cstar * (CK * ‖v‖ ^ 2) := by ring
    _ ≤ delta * cstar * ‖sobolevSymmStrainL (v : SobolevH1Vec Ω)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hk (mul_nonneg hdelta.le hcstar.le)
    _ ≤ ∫ x, dfpfmStepIntegrand C zPrev rho tau
          (v : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) x ∂μ := hmono

/-- Weak formulation `\eqref{uk}` for the DF-PFM displacement `u^k` at step `k \in \{2, \dots, m\}`.
-/
def IsWeakDFPFMDispStep
    (hd : 0 < d)
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau : ℝ)
    (gk uPrev uPrev2 uk : SobolevH1Vec Ω) : Prop :=
  IsInAffineDirichletSpace hd hLip ΓD gk uk ∧
    ∀ v : MixedDirichletH1Vec hd hLip ΓD,
      ∫ x, dfpfmStepIntegrand C zPrev rho tau uk (v : SobolevH1Vec Ω) x
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        (rho / tau ^ 2) *
          ⟪sobolevH1VecValueL (extrapolatedDisp uPrev uPrev2),
            sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ

/-- **Lax--Milgram Existence and Uniqueness for `\eqref{uk}`**: on a connected bounded Lipschitz
domain `\Omega` with positive Dirichlet clamping measure `\sigma_\partial(\Gamma_D) > 0`, coercive
elasticity tensor `C`, non-degenerate previous damage `(1 - z^{k-1})^2 \ge \delta > 0` a.e., and
`\rho \ge 0`, `\tau \ne 0`, there exists a unique weak displacement `u^k \in V(g^k)` solving
`\eqref{uk}`. -/
theorem existsUnique_weakDFPFMDispStep
    (hd : 0 < d)
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {C : FourthOrderTensor (Fin d)} {cstar : ℝ}
    (hC : IsCoerciveElasticityTensor C cstar)
    {zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hz_meas : AEStronglyMeasurable zPrev (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mz delta : ℝ}
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (hdelta : 0 < delta)
    (hdeg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), delta ≤ (1 - zPrev x) ^ 2)
    {rho : ℝ} (hrho : 0 ≤ rho) (tau : ℝ)
    (gk uPrev uPrev2 : SobolevH1Vec Ω) :
    ∃! uk : SobolevH1Vec Ω,
      IsWeakDFPFMDispStep hd hLip ΓD C zPrev rho tau gk uPrev uPrev2 uk := by
  have hB : IsCoercive ((dfpfmStepBilin C hz_meas hMz rho tau).bilinearComp
      (mixedDirichletSubmodule hd hLip ΓD).subtypeL
      (mixedDirichletSubmodule hd hLip ΓD).subtypeL) :=
    isCoercive_dfpfmStepBilin_clamped hd hLip hconn hΓD_meas hΓD_sub hΓD_pos
      hC hz_meas hMz hdelta hdeg hrho tau
  let ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD) :=
    ((rho / tau ^ 2) •
      ((innerSL ℝ (sobolevH1VecValueL (extrapolatedDisp uPrev uPrev2))).comp sobolevH1VecValueL) -
      dfpfmStepBilin C hz_meas hMz rho tau gk).comp
      (mixedDirichletSubmodule hd hLip ΓD).subtypeL
  obtain ⟨w, hw_eq, hw_uniq⟩ := hB.existsUnique_forall_eq ℓ
  refine ⟨(w : SobolevH1Vec Ω) + gk, ⟨?_, fun v ↦ ?_⟩, fun uk ⟨huk_mem, huk_eq⟩ ↦ ?_⟩
  · rw [isInAffineDirichletSpace_iff, add_sub_cancel_right]
    exact w.2
  · have hwv : dfpfmStepBilin C hz_meas hMz rho tau (w : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) =
        ℓ v := hw_eq v
    calc ∫ x, dfpfmStepIntegrand C zPrev rho tau ((w : SobolevH1Vec Ω) + gk)
            (v : SobolevH1Vec Ω) x
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
        = dfpfmStepBilin C hz_meas hMz rho tau
            ((w : SobolevH1Vec Ω) + gk) (v : SobolevH1Vec Ω) := rfl
      _ = dfpfmStepBilin C hz_meas hMz rho tau (w : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) +
            dfpfmStepBilin C hz_meas hMz rho tau gk (v : SobolevH1Vec Ω) :=
          dfpfmStepBilin_add_left C hz_meas hMz rho tau
            (w : SobolevH1Vec Ω) gk (v : SobolevH1Vec Ω)
      _ = ℓ v + dfpfmStepBilin C hz_meas hMz rho tau gk (v : SobolevH1Vec Ω) :=
          congrArg (· + dfpfmStepBilin C hz_meas hMz rho tau gk (v : SobolevH1Vec Ω)) hwv
      _ = (rho / tau ^ 2) *
            ⟪sobolevH1VecValueL (extrapolatedDisp uPrev uPrev2),
              sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ :=
          sub_add_cancel _ _
  · have heq := hw_uniq ⟨uk - gk, huk_mem⟩ fun v ↦ by
      calc ((dfpfmStepBilin C hz_meas hMz rho tau).bilinearComp
            (mixedDirichletSubmodule hd hLip ΓD).subtypeL
            (mixedDirichletSubmodule hd hLip ΓD).subtypeL) ⟨uk - gk, huk_mem⟩ v
          = dfpfmStepBilin C hz_meas hMz rho tau (uk - gk) (v : SobolevH1Vec Ω) := rfl
        _ = dfpfmStepBilin C hz_meas hMz rho tau uk (v : SobolevH1Vec Ω) -
              dfpfmStepBilin C hz_meas hMz rho tau gk (v : SobolevH1Vec Ω) :=
            dfpfmStepBilin_sub_left C hz_meas hMz rho tau uk gk (v : SobolevH1Vec Ω)
        _ = (rho / tau ^ 2) *
              ⟪sobolevH1VecValueL (extrapolatedDisp uPrev uPrev2),
                sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ -
              dfpfmStepBilin C hz_meas hMz rho tau gk (v : SobolevH1Vec Ω) :=
            congrArg (· - dfpfmStepBilin C hz_meas hMz rho tau gk (v : SobolevH1Vec Ω)) (huk_eq v)
        _ = ℓ v := rfl
    have hval : uk - gk = (w : SobolevH1Vec Ω) := congrArg Subtype.val heq
    exact eq_add_of_sub_eq hval

end DFPFMTimeStep

/-! ### 4. Section 4.1: Phase-Field Linear Implicit Step and Irreversibility (`\eqref{d-DF6}`) -/

section PhaseFieldStep

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise bilinear integrand for the linear implicit phase-field equation:
`(\alpha/\tau + \gamma_*(x)/\epsilon + W(x)) \tilde{z}(x) \zeta(x)`
`+ \epsilon \gamma_*(x) \langle \nabla \tilde{z}(x), \nabla \zeta(x) \rangle`. -/
noncomputable def phaseFieldStepIntegrand
    (gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ)
    (alpha tau eps : ℝ)
    (zTilde zeta : W1p volume Ω 2)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (alpha / tau + gammaStar x / eps + Wdrive x) * (W1p.value zTilde x * W1p.value zeta x) +
    eps * gammaStar x * ⟪W1p.gradient zTilde x, W1p.gradient zeta x⟫_ℝ

theorem integrable_phaseFieldValPart
    {gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable gammaStar
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hW_meas : AEStronglyMeasurable Wdrive
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {gammaMax WMax : ℝ}
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |gammaStar x| ≤ gammaMax)
    (hW_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |Wdrive x| ≤ WMax)
    (alpha tau eps : ℝ) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ (alpha / tau + gammaStar x / eps + Wdrive x) *
        (W1p.value u x * W1p.value v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let C0 : ℝ := |alpha / tau| + max gammaMax 0 / |eps| + max WMax 0
  refine (((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))).norm.const_mul
    C0).mono' (by fun_prop) ?_
  filter_upwards [hg_le, hW_le] with x hxg hxW
  rw [Real.norm_eq_abs, abs_mul]
  have hc : |alpha / tau + gammaStar x / eps + Wdrive x| ≤ C0 := by
    dsimp only [C0]
    calc |alpha / tau + gammaStar x / eps + Wdrive x|
        ≤ |alpha / tau + gammaStar x / eps| + |Wdrive x| := abs_add_le _ _
      _ ≤ |alpha / tau| + |gammaStar x| / |eps| + |Wdrive x| := by
          rw [← abs_div]; linarith [abs_add_le (alpha / tau) (gammaStar x / eps)]
      _ ≤ |alpha / tau| + max gammaMax 0 / |eps| + max WMax 0 := by
          gcongr
          · exact hxg.trans (le_max_left _ _)
          · exact hxW.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem integrable_phaseFieldGradPart
    {gammaStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable gammaStar
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {gammaMax : ℝ}
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |gammaStar x| ≤ gammaMax)
    (eps : ℝ) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ eps * gammaStar x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let C1 : ℝ := |eps| * max gammaMax 0
  have hdom : Integrable (fun x ↦ C1 * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [Pi.mul_apply] using
      ((Lp.memLp (W1p.gradient u)).norm.integrable_mul
        (Lp.memLp (W1p.gradient v)).norm).const_mul C1
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [hg_le] with x hxg
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |eps| * |gammaStar x| * |⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ|
      ≤ C1 * |⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hxg.trans (le_max_left _ _)) (abs_nonneg _)) (abs_nonneg _)
    _ ≤ C1 * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)

/-- Integrability of `phaseFieldStepIntegrand` under `L^\infty` bounds on `\gamma_*` and `W`. -/
theorem integrable_phaseFieldStepIntegrand
    {gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable gammaStar
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hW_meas : AEStronglyMeasurable Wdrive
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {gammaMax WMax : ℝ}
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |gammaStar x| ≤ gammaMax)
    (hW_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |Wdrive x| ≤ WMax)
    (alpha tau eps : ℝ) (u v : W1p volume Ω 2) :
    Integrable (phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (integrable_phaseFieldValPart hg_meas hW_meas hg_le hW_le alpha tau eps u v).add
    (integrable_phaseFieldGradPart hg_meas hg_le eps u v)

theorem phaseFieldStepIntegrand_add_right_ae
    (gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ)
    (alpha tau eps : ℝ) (u v1 v2 : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u (v1 + v2) x =
        phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v1 x +
          phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v2 x := by
  have hv_eq : W1p.value (v1 + v2) = W1p.value v1 + W1p.value v2 := by
    rw [← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_add]
  have hg_eq : W1p.gradient (v1 + v2) = W1p.gradient v1 + W1p.gradient v2 := by
    rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, ← W1p.gradientL_apply, map_add]
  filter_upwards [Lp.coeFn_add (W1p.value v1) (W1p.value v2),
    Lp.coeFn_add (W1p.gradient v1) (W1p.gradient v2)] with x hv hg
  simp only [phaseFieldStepIntegrand, hv_eq, hg_eq, hv, hg, Pi.add_apply, inner_add_right]
  ring

theorem phaseFieldStepIntegrand_smul_right_ae
    (gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ)
    (alpha tau eps c : ℝ) (u v : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u (c • v) x =
        c * phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v x := by
  have hv_eq : W1p.value (c • v) = c • W1p.value v := by
    rw [← W1p.valueL_apply, ← W1p.valueL_apply, map_smul]
  have hg_eq : W1p.gradient (c • v) = c • W1p.gradient v := by
    rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, map_smul]
  filter_upwards [Lp.coeFn_smul c (W1p.value v), Lp.coeFn_smul c (W1p.gradient v)] with x hv hg
  simp only [phaseFieldStepIntegrand, hv_eq, hg_eq, hv, hg, Pi.smul_apply, smul_eq_mul,
    inner_smul_right]
  ring

theorem phaseFieldStepIntegrand_add_left_ae
    (gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ)
    (alpha tau eps : ℝ) (u1 u2 v : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps (u1 + u2) v x =
        phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u1 v x +
          phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u2 v x := by
  have hu_eq : W1p.value (u1 + u2) = W1p.value u1 + W1p.value u2 := by
    rw [← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_add]
  have hg_eq : W1p.gradient (u1 + u2) = W1p.gradient u1 + W1p.gradient u2 := by
    rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, ← W1p.gradientL_apply, map_add]
  filter_upwards [Lp.coeFn_add (W1p.value u1) (W1p.value u2),
    Lp.coeFn_add (W1p.gradient u1) (W1p.gradient u2)] with x hu hg
  simp only [phaseFieldStepIntegrand, hu_eq, hg_eq, hu, hg, Pi.add_apply, inner_add_left]
  ring

theorem phaseFieldStepIntegrand_smul_left_ae
    (gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ)
    (alpha tau eps c : ℝ) (u v : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps (c • u) v x =
        c * phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v x := by
  have hu_eq : W1p.value (c • u) = c • W1p.value u := by
    rw [← W1p.valueL_apply, ← W1p.valueL_apply, map_smul]
  have hg_eq : W1p.gradient (c • u) = c • W1p.gradient u := by
    rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, map_smul]
  filter_upwards [Lp.coeFn_smul c (W1p.value u), Lp.coeFn_smul c (W1p.gradient u)] with x hu hg
  simp only [phaseFieldStepIntegrand, hu_eq, hg_eq, hu, hg, Pi.smul_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  ring

theorem phaseFieldStepIntegral_bound
    {gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable gammaStar
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hW_meas : AEStronglyMeasurable Wdrive
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {gammaMax WMax : ℝ}
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |gammaStar x| ≤ gammaMax)
    (hW_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |Wdrive x| ≤ WMax)
    (alpha tau eps : ℝ) (u v : W1p volume Ω 2) :
    ‖∫ x, phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))‖ ≤
      ((|alpha / tau| + max gammaMax 0 / |eps| + max WMax 0) + |eps| * max gammaMax 0) *
        ‖u‖ * ‖v‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let C0 : ℝ := |alpha / tau| + max gammaMax 0 / |eps| + max WMax 0
  let C1 : ℝ := |eps| * max gammaMax 0
  have hval_int := integrable_phaseFieldValPart hg_meas hW_meas hg_le hW_le alpha tau eps u v
  have hgrad_int := integrable_phaseFieldGradPart hg_meas hg_le eps u v
  have hsplit : ∫ x, phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v x ∂μ =
      (∫ x, (alpha / tau + gammaStar x / eps + Wdrive x) *
        (W1p.value u x * W1p.value v x) ∂μ) +
      ∫ x, eps * gammaStar x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ :=
    integral_add hval_int hgrad_int
  have hb1 : |∫ x, (alpha / tau + gammaStar x / eps + Wdrive x) *
      (W1p.value u x * W1p.value v x) ∂μ| ≤ C0 * ‖u‖ * ‖v‖ := by
    have h1 : |∫ x, (alpha / tau + gammaStar x / eps + Wdrive x) *
        (W1p.value u x * W1p.value v x) ∂μ| ≤
        ∫ x, C0 * (‖W1p.value u x‖ * ‖W1p.value v x‖) ∂μ := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hval_int.abs ?_ ?_)
      · simpa only [Pi.mul_apply] using
          (((Lp.memLp (W1p.value u)).norm.integrable_mul
            (Lp.memLp (W1p.value v)).norm).const_mul C0)
      · filter_upwards [hg_le, hW_le] with x hxg hxW
        rw [abs_mul, abs_mul,
          ← Real.norm_eq_abs (W1p.value u x), ← Real.norm_eq_abs (W1p.value v x)]
        have hc : |alpha / tau + gammaStar x / eps + Wdrive x| ≤ C0 := by
          dsimp only [C0]
          calc |alpha / tau + gammaStar x / eps + Wdrive x|
              ≤ |alpha / tau + gammaStar x / eps| + |Wdrive x| := abs_add_le _ _
            _ ≤ |alpha / tau| + |gammaStar x| / |eps| + |Wdrive x| := by
                rw [← abs_div]; linarith [abs_add_le (alpha / tau) (gammaStar x / eps)]
            _ ≤ |alpha / tau| + max gammaMax 0 / |eps| + max WMax 0 := by
                gcongr
                · exact hxg.trans (le_max_left _ _)
                · exact hxW.trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [integral_const_mul] at h1
    have hC0_nn : 0 ≤ C0 := by positivity
    have hcs := abs_integral_mul_le_of_memLp
      (Lp.memLp (W1p.value u)).norm (Lp.memLp (W1p.value v)).norm
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hcs
    have hnu : √(∫ x, ‖W1p.value u x‖ ^ 2 ∂μ) = ‖W1p.value u‖ := by
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [integral_lp_sq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hnv : √(∫ x, ‖W1p.value v x‖ ^ 2 ∂μ) = ‖W1p.value v‖ := by
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [integral_lp_sq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnu, hnv] at hcs
    calc |∫ x, (alpha / tau + gammaStar x / eps + Wdrive x) *
          (W1p.value u x * W1p.value v x) ∂μ|
        ≤ C0 * ∫ x, ‖W1p.value u x‖ * ‖W1p.value v x‖ ∂μ := h1
      _ ≤ C0 * (‖W1p.value u‖ * ‖W1p.value v‖) := mul_le_mul_of_nonneg_left hcs hC0_nn
      _ ≤ C0 * (‖u‖ * ‖v‖) := by
          gcongr
          · exact W1p.norm_value_le u
          · exact W1p.norm_value_le v
      _ = C0 * ‖u‖ * ‖v‖ := by ring
  have hb2 : |∫ x, eps * gammaStar x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ| ≤
      C1 * ‖u‖ * ‖v‖ := by
    have h1 : |∫ x, eps * gammaStar x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ| ≤
        ∫ x, C1 * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) ∂μ := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hgrad_int.abs ?_ ?_)
      · simpa only [Pi.mul_apply] using
          (((Lp.memLp (W1p.gradient u)).norm.integrable_mul
            (Lp.memLp (W1p.gradient v)).norm).const_mul C1)
      · filter_upwards [hg_le] with x hxg
        rw [abs_mul, abs_mul]
        calc |eps| * |gammaStar x| * |⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ|
            ≤ C1 * |⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hxg.trans (le_max_left _ _)) (abs_nonneg _))
                (abs_nonneg _)
          _ ≤ C1 * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    rw [integral_const_mul] at h1
    have hC1_nn : 0 ≤ C1 := by positivity
    have hcs := abs_integral_mul_le_of_memLp
      (Lp.memLp (W1p.gradient u)).norm (Lp.memLp (W1p.gradient v)).norm
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hcs
    have hnu : √(∫ x, ‖W1p.gradient u x‖ ^ 2 ∂μ) = ‖W1p.gradient u‖ := by
      rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, Real.sqrt_sq (norm_nonneg _)]
    have hnv : √(∫ x, ‖W1p.gradient v x‖ ^ 2 ∂μ) = ‖W1p.gradient v‖ := by
      rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnu, hnv] at hcs
    calc |∫ x, eps * gammaStar x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ|
        ≤ C1 * ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ := h1
      _ ≤ C1 * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) := mul_le_mul_of_nonneg_left hcs hC1_nn
      _ ≤ C1 * (‖u‖ * ‖v‖) := by
          gcongr
          · exact W1p.norm_gradient_le u
          · exact W1p.norm_gradient_le v
      _ = C1 * ‖u‖ * ‖v‖ := by ring
  rw [Real.norm_eq_abs, hsplit]
  calc |(∫ x, (alpha / tau + gammaStar x / eps + Wdrive x) *
          (W1p.value u x * W1p.value v x) ∂μ) +
        ∫ x, eps * gammaStar x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ|
      ≤ |∫ x, (alpha / tau + gammaStar x / eps + Wdrive x) *
          (W1p.value u x * W1p.value v x) ∂μ| +
        |∫ x, eps * gammaStar x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ| :=
        abs_add_le _ _
    _ ≤ C0 * ‖u‖ * ‖v‖ + C1 * ‖u‖ * ‖v‖ := add_le_add hb1 hb2
    _ = (C0 + C1) * ‖u‖ * ‖v‖ := by ring

/-- Continuous coercive bilinear form on `H^1(\Omega)` (`W1p volume Ω 2`) for the linear implicit
phase-field step. -/
noncomputable def phaseFieldStepBilin
    {gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable gammaStar
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hW_meas : AEStronglyMeasurable Wdrive
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {gammaMax WMax : ℝ}
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |gammaStar x| ≤ gammaMax)
    (hW_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |Wdrive x| ≤ WMax)
    (alpha tau eps : ℝ) : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ∫ x, phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v x
              ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
          map_add' := fun v1 v2 ↦
            (integral_congr_ae
              (phaseFieldStepIntegrand_add_right_ae gammaStar Wdrive alpha tau eps u v1 v2)).trans
              (integral_add
                (integrable_phaseFieldStepIntegrand hg_meas hW_meas hg_le hW_le alpha tau eps u v1)
                (integrable_phaseFieldStepIntegrand hg_meas hW_meas hg_le hW_le alpha tau eps u v2))
          map_smul' := fun c v ↦
            (integral_congr_ae
              (phaseFieldStepIntegrand_smul_right_ae gammaStar Wdrive alpha tau eps c u v)).trans
              (integral_const_mul c _) }
      map_add' := fun u1 u2 ↦ LinearMap.ext fun v ↦
        (integral_congr_ae
          (phaseFieldStepIntegrand_add_left_ae gammaStar Wdrive alpha tau eps u1 u2 v)).trans
          (integral_add
            (integrable_phaseFieldStepIntegrand hg_meas hW_meas hg_le hW_le alpha tau eps u1 v)
            (integrable_phaseFieldStepIntegrand hg_meas hW_meas hg_le hW_le alpha tau eps u2 v))
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦
        (integral_congr_ae
          (phaseFieldStepIntegrand_smul_left_ae gammaStar Wdrive alpha tau eps c u v)).trans
          (integral_const_mul c _) }
    ((|alpha / tau| + max gammaMax 0 / |eps| + max WMax 0) + |eps| * max gammaMax 0)
    (phaseFieldStepIntegral_bound hg_meas hW_meas hg_le hW_le alpha tau eps)

theorem phaseFieldStepBilin_apply
    {gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable gammaStar
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hW_meas : AEStronglyMeasurable Wdrive
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {gammaMax WMax : ℝ}
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |gammaStar x| ≤ gammaMax)
    (hW_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |Wdrive x| ≤ WMax)
    (alpha tau eps : ℝ) (u v : W1p volume Ω 2) :
    phaseFieldStepBilin hg_meas hW_meas hg_le hW_le alpha tau eps u v =
      ∫ x, phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps u v x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- Coercivity of `phaseFieldStepBilin` on `H^1(\Omega)` whenever `\alpha, \tau, \epsilon > 0`,
`\gamma_* \ge \gamma_0 > 0` a.e., and `W \ge 0` a.e. -/
theorem isCoercive_phaseFieldStepBilin
    {gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable gammaStar
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hW_meas : AEStronglyMeasurable Wdrive
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {gamma0 gammaMax WMax : ℝ}
    (hgamma0 : 0 < gamma0)
    (hg_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), gamma0 ≤ gammaStar x)
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |gammaStar x| ≤ gammaMax)
    (hW_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ Wdrive x)
    (hW_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |Wdrive x| ≤ WMax)
    {alpha tau eps : ℝ} (halpha : 0 < alpha) (htau : 0 < tau) (heps : 0 < eps) :
    IsCoercive (phaseFieldStepBilin hg_meas hW_meas hg_le hW_le alpha tau eps) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let c0 : ℝ := min (alpha / tau + gamma0 / eps) (eps * gamma0)
  have hc0 : 0 < c0 := lt_min (by positivity) (by positivity)
  refine ⟨c0, hc0, fun z ↦ ?_⟩
  rw [phaseFieldStepBilin_apply]
  have hpt : ∀ᵐ x ∂μ,
      c0 * (W1p.value z x ^ 2 + ‖W1p.gradient z x‖ ^ 2) ≤
        phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps z z x := by
    filter_upwards [hg_ge, hW_ge] with x hxg hxW
    have hc_val : c0 ≤ alpha / tau + gammaStar x / eps + Wdrive x :=
      (min_le_left _ _).trans (by
        have : gamma0 / eps ≤ gammaStar x / eps := div_le_div_of_nonneg_right hxg heps.le
        linarith)
    have hc_grad : c0 ≤ eps * gammaStar x :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hxg heps.le)
    simp only [phaseFieldStepIntegrand, real_inner_self_eq_norm_sq, ← sq]
    nlinarith [sq_nonneg (W1p.value z x), sq_nonneg ‖W1p.gradient z x‖]
  have hval_int : Integrable (fun x ↦ W1p.value z x ^ 2) μ :=
    ((Lp.memLp (W1p.value z)).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hgrad_int : Integrable (fun x ↦ ‖W1p.gradient z x‖ ^ 2) μ :=
    ((Lp.memLp (W1p.gradient z)).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hint_lhs : Integrable (fun x ↦ c0 * (W1p.value z x ^ 2 + ‖W1p.gradient z x‖ ^ 2)) μ :=
    (hval_int.add hgrad_int).const_mul c0
  have hint_rhs :=
    integrable_phaseFieldStepIntegrand hg_meas hW_meas hg_le hW_le alpha tau eps z z
  have hmono := integral_mono_ae hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_add hval_int hgrad_int,
    W1p.integral_value_sq_eq_norm_value_sq, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq] at hmono
  calc c0 * ‖z‖ * ‖z‖ = c0 * ‖z‖ ^ 2 := by ring
    _ ≤ ∫ x, phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps z z x ∂μ := hmono

/-- Weak formulation of the intermediate phase-field equation `\tilde{z}^k \in H^1(\Omega)`
(Section 4.1). -/
def IsWeakPhaseFieldStep
    (gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ)
    (alpha tau eps : ℝ)
    (zPrev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (zTilde : W1p volume Ω 2) : Prop :=
  ∀ zeta : W1p volume Ω 2,
    ∫ x, phaseFieldStepIntegrand gammaStar Wdrive alpha tau eps zTilde zeta x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      ∫ x, ((alpha / tau) * zPrev x + Wdrive x) * W1p.value zeta x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- **Lax--Milgram Existence and Uniqueness for `\tilde{z}^k`**: for `\alpha, \tau, \epsilon > 0`,
`0 < \gamma_0 \le \gamma_* \le \gamma_{\max}`, and `0 \le W \le W_{\max}` a.e. on a finite-measure
domain `\Omega`, there exists a unique `\tilde{z}^k \in H^1(\Omega)` solving the weak phase-field
equation. -/
theorem existsUnique_weakPhaseFieldStep
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {gammaStar Wdrive : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : AEStronglyMeasurable gammaStar
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hW_meas : AEStronglyMeasurable Wdrive
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {gamma0 gammaMax WMax : ℝ}
    (hgamma0 : 0 < gamma0)
    (hg_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), gamma0 ≤ gammaStar x)
    (hg_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |gammaStar x| ≤ gammaMax)
    (hW_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ Wdrive x)
    (hW_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |Wdrive x| ≤ WMax)
    {alpha tau eps : ℝ} (halpha : 0 < alpha) (htau : 0 < tau) (heps : 0 < eps)
    (zPrev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! zTilde : W1p volume Ω 2,
      IsWeakPhaseFieldStep gammaStar Wdrive alpha tau eps zPrev zTilde := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  have hW_mem2 : MemLp Wdrive 2 μ := by
    refine MemLp.of_bound hW_meas (max WMax 0) ?_
    filter_upwards [hW_le] with x hx
    rw [Real.norm_eq_abs]
    exact hx.trans (le_max_left _ _)
  let rhsLp : Lp ℝ 2 μ := (alpha / tau) • zPrev + hW_mem2.toLp Wdrive
  let ℓ : StrongDual ℝ (W1p volume Ω 2) := (innerSL ℝ rhsLp).comp W1p.valueL
  have hℓ_apply : ∀ zeta : W1p volume Ω 2,
      ℓ zeta = ∫ x, ((alpha / tau) * zPrev x + Wdrive x) * W1p.value zeta x ∂μ := fun zeta ↦ by
    dsimp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [L2.inner_def, W1p.valueL_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add ((alpha / tau) • zPrev) (hW_mem2.toLp Wdrive),
      Lp.coeFn_smul (alpha / tau) zPrev, hW_mem2.coeFn_toLp] with x hadd hsmul hW
    simp only [rhsLp, hadd, hsmul, hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    ring
  have hB := isCoercive_phaseFieldStepBilin hg_meas hW_meas hgamma0 hg_ge hg_le hW_ge hW_le
    halpha htau heps
  obtain ⟨zTilde, hz_eq, hz_uniq⟩ := hB.existsUnique_forall_eq ℓ
  refine ⟨zTilde, fun zeta ↦ ?_, fun z' hz' ↦ hz_uniq z' fun zeta ↦ ?_⟩
  · rw [← phaseFieldStepBilin_apply hg_meas hW_meas hg_le hW_le, hz_eq zeta, hℓ_apply zeta]
  · rw [phaseFieldStepBilin_apply, hz' zeta, hℓ_apply zeta]

/-- Irreversible damage projection `z^k(x) = \max(\tilde{z}^k(x), z^{k-1}(x))` (`\eqref{d-DF6}`). -/
def irreversiblePhaseUpdate (zTilde zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (zTilde x) (zPrev x)

theorem irreversiblePhaseUpdate_def (zTilde zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    irreversiblePhaseUpdate zTilde zPrev x = max (zTilde x) (zPrev x) := rfl

/-- Monotonicity (crack irreversibility): `z^{k-1}(x) \le z^k(x)`. -/
theorem self_le_irreversiblePhaseUpdate (zTilde zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    zPrev x ≤ irreversiblePhaseUpdate zTilde zPrev x :=
  le_max_right _ _

/-- Upper bound preservation `z^k(x) \le 1` whenever `\tilde{z}^k(x) \le 1` and `z^{k-1}(x) \le 1`.
-/
theorem irreversiblePhaseUpdate_le_one {zTilde zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h1 : zTilde x ≤ 1) (h2 : zPrev x ≤ 1) :
    irreversiblePhaseUpdate zTilde zPrev x ≤ 1 :=
  max_le h1 h2

end PhaseFieldStep

end Papers.arxiv_2506_14788
