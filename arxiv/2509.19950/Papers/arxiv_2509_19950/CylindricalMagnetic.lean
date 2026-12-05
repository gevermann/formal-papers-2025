module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2509_19950.StackelLift

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Cylindrical Separable Magnetic Systems: Domain, Gauge Symplectomorphism, and Case 1

This module formalizes the foundational cylindrical chart constructions, lifted Stäckel
matrices, 4D Riemannian lifted gauge symplectomorphism, and Case 1 (two cyclic coordinates
`φ, z`) of Section 8 of Kubů and Tempesta (`arXiv:2509.19950`) under standard Lean axioms.
Cases 2 and 3 (including the Case 2 gauge-shift erratum disproofs, sharp repair, and Case 3
trajectory-level equivalence) are formalized in `CylindricalMagneticCases`.

## Main declarations

* `cylDomain`, `cylBase₁`, `cylBase₂`, `cylBase₃`, `cylLiftMatrix₁`, `cylLiftMatrix₂`,
  `cylLiftMatrix₃`: open cylindrical chart `{r ≠ 0}`, base 3×3 Stäckel matrices, and 4D lifts.
* `cylGaugeEquiv`, `mpullback_cylGaugeEquiv_stdOmega`, `mpullback_cylGaugeEquiv_paperOmega`:
  4D Riemannian lifted gauge symplectomorphism eliminating `S₂₄(φ)` and `S₃₄(z)`.
* `cylHamiltonians₁`, `cylTildeHamiltonians₁`,
  `poissonBracket_stdOmega_cylTildeHamiltonians₁_zero_H₁`: Case 1 Hamiltonians, modified basis
  `H̃₁ = H₁ + r⁻² H₂² + H₃²`, involution, and non-equivalence.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950v4`): Section `\ref{sec:8}`, `\ref{S3 cyl}`, and Case 1.
-/

public section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2509_19950

/-! ### 0. Internal calculus and Poisson-bracket helpers -/

private def qProjCLM {n : ℕ} (i : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)

private def pProjCLM {n : ℕ} (i : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem contDiff_qCoord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : PhaseSpace n ↦ x.1 i) := (qProjCLM i).contDiff

private theorem contDiff_pCoord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : PhaseSpace n ↦ x.2 i) := (pProjCLM i).contDiff

private theorem differentiableAt_qCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.1 i) x := (qProjCLM i).differentiableAt

private theorem differentiableAt_pCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.2 i) x := (pProjCLM i).differentiableAt

private theorem pderiv_along_eq_deriv {n : ℕ} {F : PhaseSpace n → ℝ} {x v : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ F x v = deriv (fun t : ℝ ↦ F (x + t • v)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  exact (h0.comp_hasDerivAt 0 hline).deriv.symm

private theorem contDiff_of_deriv_eq {Φ s : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : deriv Φ = s) :
    ContDiff ℝ ∞ s := by
  have hd : ContDiff ℝ ∞ (deriv Φ) := by
    simpa [Function.iterate_one] using ContDiff.iterate_deriv 1 hΦ
  rwa [hs] at hd

private theorem contDiff_toLp4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ g₂ g₃ : E → ℝ} (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (h₃ : ContDiff ℝ ∞ g₃) :
    ContDiff ℝ ∞
      (fun x ↦ (WithLp.toLp 2 ![g₀ x, g₁ x, g₂ x, g₃ x] : EuclideanSpace ℝ (Fin 4))) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i <;> [exact h₀; exact h₁; exact h₂; exact h₃]

private theorem hasFDerivAt_toLp4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ g₂ g₃ : E → ℝ} {L₀ L₁ L₂ L₃ : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt g₀ L₀ x) (h₁ : HasFDerivAt g₁ L₁ x)
    (h₂ : HasFDerivAt g₂ L₂ x) (h₃ : HasFDerivAt g₃ L₃ x) :
    HasFDerivAt (fun y ↦ (WithLp.toLp 2 ![g₀ y, g₁ y, g₂ y, g₃ y] : EuclideanSpace ℝ (Fin 4)))
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![L₀, L₁, L₂, L₃])) x := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> [exact h₀; exact h₁; exact h₂; exact h₃]

private theorem poissonBracket_stdOmega_add_left {n : ℕ} {F₁ F₂ G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x)
    (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ F₁ y + F₂ y) G x =
      (stdOmega n).poissonBracket F₁ G x + (stdOmega n).poissonBracket F₂ G x := by
  rw [poissonBracket_stdOmega_eq_sum (hF₁.fun_add hF₂) hG,
    poissonBracket_stdOmega_eq_sum hF₁ hG, poissonBracket_stdOmega_eq_sum hF₂ hG,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderivQ_add i hF₁ hF₂, pderivP_add i hF₁ hF₂]; ring

private theorem poissonBracket_stdOmega_mul_left {n : ℕ} {F₁ F₂ G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x)
    (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ F₁ y * F₂ y) G x =
      F₂ x * (stdOmega n).poissonBracket F₁ G x + F₁ x * (stdOmega n).poissonBracket F₂ G x := by
  rw [poissonBracket_stdOmega_eq_sum (hF₁.fun_mul hF₂) hG,
    poissonBracket_stdOmega_eq_sum hF₁ hG, poissonBracket_stdOmega_eq_sum hF₂ hG,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderivQ_mul i hF₁ hF₂, pderivP_mul i hF₁ hF₂]; ring

private theorem poissonBracket_stdOmega_sq_left {n : ℕ} {F G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ (F y) ^ 2) G x =
      2 * F x * (stdOmega n).poissonBracket F G x := by
  have heq : (fun y ↦ (F y) ^ 2) = fun y ↦ F y * F y := funext fun y ↦ sq (F y)
  rw [heq, poissonBracket_stdOmega_mul_left hF hF hG]; ring

private theorem poissonBracket_stdOmega_q0_fn_left {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ)
    {F : PhaseSpace n → ℝ} {x : PhaseSpace n} (hg : DifferentiableAt ℝ g (x.1 ⟨0, hn⟩))
    (hF : DifferentiableAt ℝ F x) (hF_p0 : pderivP ⟨0, hn⟩ F x = 0) :
    (stdOmega n).poissonBracket (fun y ↦ g (y.1 ⟨0, hn⟩)) F x = 0 := by
  have hg' : DifferentiableAt ℝ (fun y : PhaseSpace n ↦ g (y.1 ⟨0, hn⟩)) x :=
    hg.comp x (differentiableAt_qCoord ⟨0, hn⟩ x)
  rw [poissonBracket_stdOmega_eq_sum hg' hF]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hp0 : pderivP μ (fun y : PhaseSpace n ↦ g (y.1 ⟨0, hn⟩)) x = 0 :=
    pderivP_eq_zero_of_const_along fun t ↦ by simp [pBasisVec_def]
  rw [hp0, zero_mul, sub_zero]
  by_cases hμ : μ = ⟨0, hn⟩
  · subst hμ; rw [hF_p0, mul_zero]
  · have hq0 : pderivQ μ (fun y : PhaseSpace n ↦ g (y.1 ⟨0, hn⟩)) x = 0 :=
      pderivQ_eq_zero_of_const_along fun t ↦ by simp [qBasisVec_def, Ne.symm hμ]
    rw [hq0, zero_mul]

private theorem diffAt_inv_rSq (x : PhaseSpace 4) (hr : x.1 0 ≠ 0) :
    DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ ((y.1 0) ^ 2)⁻¹) x :=
  ((differentiableAt_qCoord 0 x).fun_pow 2).inv (pow_ne_zero 2 hr)

private theorem poissonBracket_stdOmega_inv_rSq_left {F : PhaseSpace 4 → ℝ} {x : PhaseSpace 4}
    (hx : x.1 0 ≠ 0) (hF : DifferentiableAt ℝ F x) :
    (stdOmega 4).poissonBracket (fun y ↦ ((y.1 0) ^ 2)⁻¹) F x =
      -2 * (x.1 0)⁻¹ ^ 3 * pderivP 0 F x := by
  let R : PhaseSpace 4 → ℝ := fun y ↦ ((y.1 0) ^ 2)⁻¹
  have hR : DifferentiableAt ℝ R x := diffAt_inv_rSq x hx
  rw [poissonBracket_stdOmega_eq_sum hR hF]
  have hq_rest : ∀ μ : Fin 4, μ ≠ 0 → pderivQ μ R x = 0 := fun μ hμ ↦
    pderivQ_eq_zero_of_const_along fun t ↦ by simp [R, qBasisVec_def, Ne.symm hμ]
  have hp_all : ∀ μ : Fin 4, pderivP μ R x = 0 := fun μ ↦
    pderivP_eq_zero_of_const_along fun t ↦ by simp [R, pBasisVec_def]
  have hq0 : pderivQ 0 R x = -2 * (x.1 0)⁻¹ ^ 3 := by
    have hd : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-2 * (x.1 0)⁻¹ ^ 3) (x.1 0) := by
      convert HasDerivAt.inv (hasDerivAt_pow 2 (x.1 0)) (pow_ne_zero 2 hx) using 1
      field_simp [hx]; ring
    rw [pderivQ_def, pderiv_along_eq_deriv hR]
    have hray : (fun t : ℝ ↦ R (x + t • qBasisVec 0)) = fun t ↦ ((x.1 0 + t) ^ 2)⁻¹ := by
      funext t; simp [R, qBasisVec_def]
    have hline : HasDerivAt (fun t : ℝ ↦ x.1 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x.1 0)
    have h0 : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-2 * (x.1 0)⁻¹ ^ 3) (x.1 0 + 0) := by
      simpa using hd
    have hcmp : HasDerivAt (fun t : ℝ ↦ ((x.1 0 + t) ^ 2)⁻¹) (-2 * (x.1 0)⁻¹ ^ 3) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ ((x.1 0 + t) ^ 2)⁻¹)
          ((-2 * (x.1 0)⁻¹ ^ 3) * 1) 0 := h0.comp (0 : ℝ) hline
      rwa [mul_one] at hc
    rw [hray]; exact hcmp.deriv
  rw [Fin.sum_univ_four, hq0, hq_rest 1 (by decide), hq_rest 2 (by decide), hq_rest 3 (by decide),
    hp_all 0, hp_all 1, hp_all 2, hp_all 3]
  ring

private theorem poissonBracket_stdOmega_add_inv_rSq_sq {H : Fin 4 → PhaseSpace 4 → ℝ}
    {x : PhaseSpace 4} (hx : x.1 0 ≠ 0) (hH : ∀ k, DifferentiableAt ℝ (H k) x)
    {G : PhaseSpace 4 → ℝ} (hG : DifferentiableAt ℝ G x)
    (hR_pb : (stdOmega 4).poissonBracket (fun y ↦ ((y.1 0) ^ 2)⁻¹) G x = 0)
    (hpb0 : (stdOmega 4).poissonBracket (H 0) G x = 0)
    (hpb1 : (stdOmega 4).poissonBracket (H 1) G x = 0) :
    (stdOmega 4).poissonBracket (fun y ↦ H 0 y + ((y.1 0) ^ 2)⁻¹ * (H 1 y) ^ 2) G x = 0 := by
  have hR : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ ((y.1 0) ^ 2)⁻¹) x := diffAt_inv_rSq x hx
  rw [poissonBracket_stdOmega_add_left (hH 0) (hR.fun_mul ((hH 1).fun_pow 2)) hG,
    poissonBracket_stdOmega_mul_left hR ((hH 1).fun_pow 2) hG,
    poissonBracket_stdOmega_sq_left (hH 1) hG, hpb0, hR_pb, hpb1]
  ring

private theorem poissonBracket_stdOmega_fin4_modified {F : PhaseSpace 4 → Fin 4 → ℝ}
    {H₀' : PhaseSpace 4 → ℝ} {H : Fin 4 → PhaseSpace 4 → ℝ} {x : PhaseSpace 4}
    (hF0 : (fun y ↦ F y 0) = H₀') (hFk : ∀ k : Fin 3, (fun y ↦ F y k.succ) = H k.succ)
    (h0k : ∀ k : Fin 3, (stdOmega 4).poissonBracket H₀' (H k.succ) x = 0)
    (hpb : ∀ i j, (stdOmega 4).poissonBracket (H i) (H j) x = 0) (a b : Fin 4) :
    (stdOmega 4).poissonBracket (fun y ↦ F y a) (fun y ↦ F y b) x = 0 := by
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rw [hF0]; exact (stdOmega 4).poissonBracket_self _ x
    | succ b' => rw [hF0, hFk b']; exact h0k b'
  | succ a' =>
    cases b using Fin.cases with
    | zero =>
      rw [hFk a', hF0, ← TauCeti.SmoothTwoForm.neg_poissonBracket, h0k a', neg_zero]
    | succ b' => rw [hFk a', hFk b']; exact hpb _ _

/-! ### 1. Cylindrical domain, base matrices `S₁, S₂, S₃`, and lifted matrices -/

/-- Open coordinate chart `r ≠ 0` of cylindrical extended phase space `PhaseSpace 4`, with
coordinates `(r, φ, z, u)` and conjugate momenta `(p_r, p_φ, p_z, p_u)`. -/
def cylDomain : TopologicalSpace.Opens (PhaseSpace 4) :=
  ⟨{x : PhaseSpace 4 | x.1 0 ≠ 0},
    isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst)⟩

/-- Membership characterization for `cylDomain`. -/
@[simp] theorem mem_cylDomain_iff (x : PhaseSpace 4) : x ∈ cylDomain ↔ x.1 0 ≠ 0 := by rfl

/-- Case 1 base 3×3 Stäckel matrix `S₁(r)` from `\eqref{S3 cyl}`. -/
def cylBase₁ (f V₁ : ℝ → ℝ) (y : PhaseSpace 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -f (y.1 0) / (y.1 0) ^ 2, -V₁ (y.1 0); 0, 1, 0; 0, 0, 1]

/-- Unfolding lemma for `cylBase₁`. -/
theorem cylBase₁_def (f V₁ : ℝ → ℝ) (y : PhaseSpace 3) :
    cylBase₁ f V₁ y = !![1, -f (y.1 0) / (y.1 0) ^ 2, -V₁ (y.1 0); 0, 1, 0; 0, 0, 1] := by rfl

/-- Case 2 base 3×3 Stäckel matrix `S₂(r, z)` from `\eqref{S3 cyl}`. -/
def cylBase₂ (V₁ V₃ : ℝ → ℝ) (y : PhaseSpace 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, -V₁ (y.1 0) / (y.1 0) ^ 2; 0, 0, 1; 0, 1, -V₃ (y.1 2)]

/-- Unfolding lemma for `cylBase₂`. -/
theorem cylBase₂_def (V₁ V₃ : ℝ → ℝ) (y : PhaseSpace 3) :
    cylBase₂ V₁ V₃ y = !![1, -1, -V₁ (y.1 0) / (y.1 0) ^ 2; 0, 0, 1; 0, 1, -V₃ (y.1 2)] := by rfl

/-- Case 3 base 3×3 Stäckel matrix `S₃(r, φ)` from `\eqref{S3 cyl}`. -/
def cylBase₃ (V₁ V₂ : ℝ → ℝ) (y : PhaseSpace 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -(1 / (y.1 0) ^ 2), -V₁ (y.1 0); 0, 1, -V₂ (y.1 1); 0, 0, 1]

/-- Unfolding lemma for `cylBase₃`. -/
theorem cylBase₃_def (V₁ V₂ : ℝ → ℝ) (y : PhaseSpace 3) :
    cylBase₃ V₁ V₂ y = !![1, -(1 / (y.1 0) ^ 2), -V₁ (y.1 0); 0, 1, -V₂ (y.1 1); 0, 0, 1] := by
  rfl

/-- `cylBase₁` is configuration row-separated. -/
theorem isConfigRowSeparated_cylBase₁ (f V₁ : ℝ → ℝ) : IsConfigRowSeparated (cylBase₁ f V₁) := by
  rw [isConfigRowSeparated_iff]; intro i j y z hq
  fin_cases i <;> fin_cases j <;> simp_all [cylBase₁_def]

/-- `cylBase₂` is configuration row-separated. -/
theorem isConfigRowSeparated_cylBase₂ (V₁ V₃ : ℝ → ℝ) :
    IsConfigRowSeparated (cylBase₂ V₁ V₃) := by
  rw [isConfigRowSeparated_iff]; intro i j y z hq
  fin_cases i <;> fin_cases j <;> simp_all [cylBase₂_def]

/-- `cylBase₃` is configuration row-separated. -/
theorem isConfigRowSeparated_cylBase₃ (V₁ V₂ : ℝ → ℝ) :
    IsConfigRowSeparated (cylBase₃ V₁ V₂) := by
  rw [isConfigRowSeparated_iff]; intro i j y z hq
  fin_cases i <;> fin_cases j <;> simp_all [cylBase₃_def]

/-- Determinant of `cylBase₁` equals `1`. -/
@[simp] theorem det_cylBase₁ (f V₁ : ℝ → ℝ) (y : PhaseSpace 3) :
    (cylBase₁ f V₁ y).det = 1 := by
  rw [cylBase₁_def, Matrix.det_fin_three]; simp

/-- Determinant of `cylBase₂` equals `-1`. -/
@[simp] theorem det_cylBase₂ (V₁ V₃ : ℝ → ℝ) (y : PhaseSpace 3) :
    (cylBase₂ V₁ V₃ y).det = -1 := by
  rw [cylBase₂_def, Matrix.det_fin_three]; simp

/-- Determinant of `cylBase₃` equals `1`. -/
@[simp] theorem det_cylBase₃ (V₁ V₂ : ℝ → ℝ) (y : PhaseSpace 3) :
    (cylBase₃ V₁ V₂ y).det = 1 := by
  rw [cylBase₃_def, Matrix.det_fin_three]; simp

/-- Explicit inverse `(cylBase₁ f V₁ y)⁻¹`. -/
@[simp] theorem inv_cylBase₁ (f V₁ : ℝ → ℝ) (y : PhaseSpace 3) :
    (cylBase₁ f V₁ y)⁻¹ = !![1, f (y.1 0) / (y.1 0) ^ 2, V₁ (y.1 0); 0, 1, 0; 0, 0, 1] := by
  rw [cylBase₁_def]; refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Explicit inverse `(cylBase₂ V₁ V₃ y)⁻¹`. -/
@[simp] theorem inv_cylBase₂ (V₁ V₃ : ℝ → ℝ) (y : PhaseSpace 3) :
    (cylBase₂ V₁ V₃ y)⁻¹ =
      !![1, V₁ (y.1 0) / (y.1 0) ^ 2 + V₃ (y.1 2), 1; 0, V₃ (y.1 2), 1; 0, 1, 0] := by
  rw [cylBase₂_def]; refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Explicit inverse `(cylBase₃ V₁ V₂ y)⁻¹`. -/
@[simp] theorem inv_cylBase₃ (V₁ V₂ : ℝ → ℝ) (y : PhaseSpace 3) :
    (cylBase₃ V₁ V₂ y)⁻¹ =
      !![1, 1 / (y.1 0) ^ 2, V₁ (y.1 0) + V₂ (y.1 1) / (y.1 0) ^ 2;
        0, 1, V₂ (y.1 1); 0, 0, 1] := by
  rw [cylBase₃_def]; refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Negated fourth column `(-S₁₄(r, p_r), -S₂₄(φ, p_φ), -S₃₄(z, p_z))`. -/
def cylLiftCol (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  fun i q p ↦ -(Fin.cases S₁₄ (Fin.cases S₂₄ (fun _ ↦ S₃₄)) i q p)

/-- Unfolding lemma for `cylLiftCol`. -/
theorem cylLiftCol_def (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    cylLiftCol S₁₄ S₂₄ S₃₄ =
      fun i q p ↦ -(Fin.cases S₁₄ (Fin.cases S₂₄ (fun _ ↦ S₃₄)) i q p) := by rfl

/-- First entry of `cylLiftCol`. -/
@[simp] theorem cylLiftCol_zero (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (q p : ℝ) :
    cylLiftCol S₁₄ S₂₄ S₃₄ 0 q p = -S₁₄ q p := by rfl

/-- Second entry of `cylLiftCol`. -/
@[simp] theorem cylLiftCol_one (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (q p : ℝ) :
    cylLiftCol S₁₄ S₂₄ S₃₄ 1 q p = -S₂₄ q p := by rfl

/-- Third entry of `cylLiftCol`. -/
@[simp] theorem cylLiftCol_two (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (q p : ℝ) :
    cylLiftCol S₁₄ S₂₄ S₃₄ 2 q p = -S₃₄ q p := by rfl

/-- Case 1 4D lifted Stäckel matrix `ℒ^{(4)}₁`. -/
def cylLiftMatrix₁ (f V₁ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    PhaseSpace 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  stackelLiftMatrix (cylBase₁ f V₁) (cylLiftCol S₁₄ S₂₄ S₃₄) (fun _ _ ↦ 1)

/-- Unfolding lemma for `cylLiftMatrix₁`. -/
theorem cylLiftMatrix₁_def (f V₁ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    cylLiftMatrix₁ f V₁ S₁₄ S₂₄ S₃₄ =
      stackelLiftMatrix (cylBase₁ f V₁) (cylLiftCol S₁₄ S₂₄ S₃₄) (fun _ _ ↦ 1) := by rfl

/-- Case 2 4D lifted Stäckel matrix `ℒ^{(4)}₂`. -/
def cylLiftMatrix₂ (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    PhaseSpace 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  stackelLiftMatrix (cylBase₂ V₁ V₃) (cylLiftCol S₁₄ S₂₄ S₃₄) (fun _ _ ↦ 1)

/-- Unfolding lemma for `cylLiftMatrix₂`. -/
theorem cylLiftMatrix₂_def (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    cylLiftMatrix₂ V₁ V₃ S₁₄ S₂₄ S₃₄ =
      stackelLiftMatrix (cylBase₂ V₁ V₃) (cylLiftCol S₁₄ S₂₄ S₃₄) (fun _ _ ↦ 1) := by rfl

/-- Case 3 4D lifted Stäckel matrix `ℒ^{(4)}₃`. -/
def cylLiftMatrix₃ (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    PhaseSpace 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  stackelLiftMatrix (cylBase₃ V₁ V₂) (cylLiftCol S₁₄ S₂₄ S₃₄) (fun _ _ ↦ 1)

/-- Unfolding lemma for `cylLiftMatrix₃`. -/
theorem cylLiftMatrix₃_def (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄ =
      stackelLiftMatrix (cylBase₃ V₁ V₂) (cylLiftCol S₁₄ S₂₄ S₃₄) (fun _ _ ↦ 1) := by rfl

/-- Determinant of `cylLiftMatrix₁` equals `1`. -/
@[simp] theorem det_cylLiftMatrix₁ (f V₁ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (x : PhaseSpace 4) :
    (cylLiftMatrix₁ f V₁ S₁₄ S₂₄ S₃₄ x).det = 1 := by
  rw [cylLiftMatrix₁_def, det_stackelLiftMatrix, det_cylBase₁, one_mul]

/-- Determinant of `cylLiftMatrix₂` equals `-1`. -/
@[simp] theorem det_cylLiftMatrix₂ (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (x : PhaseSpace 4) :
    (cylLiftMatrix₂ V₁ V₃ S₁₄ S₂₄ S₃₄ x).det = -1 := by
  rw [cylLiftMatrix₂_def, det_stackelLiftMatrix, det_cylBase₂, one_mul]

/-- Determinant of `cylLiftMatrix₃` equals `1`. -/
@[simp] theorem det_cylLiftMatrix₃ (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (x : PhaseSpace 4) :
    (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄ x).det = 1 := by
  rw [cylLiftMatrix₃_def, det_stackelLiftMatrix, det_cylBase₃, one_mul]

/-- `cylLiftMatrix₁` is row-separated on `PhaseSpace 4`. -/
theorem isRowSeparated_cylLiftMatrix₁ (f V₁ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    IsRowSeparated (cylLiftMatrix₁ f V₁ S₁₄ S₂₄ S₃₄) :=
  isRowSeparated_stackelLiftMatrix (isConfigRowSeparated_cylBase₁ f V₁).isRowSeparated _ _

/-- `cylLiftMatrix₂` is row-separated on `PhaseSpace 4`. -/
theorem isRowSeparated_cylLiftMatrix₂ (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    IsRowSeparated (cylLiftMatrix₂ V₁ V₃ S₁₄ S₂₄ S₃₄) :=
  isRowSeparated_stackelLiftMatrix (isConfigRowSeparated_cylBase₂ V₁ V₃).isRowSeparated _ _

/-- `cylLiftMatrix₃` is row-separated on `PhaseSpace 4`. -/
theorem isRowSeparated_cylLiftMatrix₃ (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) :
    IsRowSeparated (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) :=
  isRowSeparated_stackelLiftMatrix (isConfigRowSeparated_cylBase₃ V₁ V₂).isRowSeparated _ _

private theorem differentiableAt_cylLiftCol (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) {x : PhaseSpace 4}
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦
      cylLiftCol S₁₄ S₂₄ S₃₄ i (y.1 i.castSucc) (y.2 i.castSucc)) x := by
  fin_cases i
  · change DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ -S₁₄ (y.1 0) (y.2 0)) x; exact h14.fun_neg
  · change DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ -S₂₄ (y.1 1) (y.2 1)) x; exact h24.fun_neg
  · change DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ -S₃₄ (y.1 2) (y.2 2)) x; exact h34.fun_neg

private theorem cyl_lift_castSucc (B : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (v : PhaseSpace 4 → Fin 4 → ℝ) (x : PhaseSpace 4)
    (hB : (B (dropLastPhase x)).det ≠ 0) (j : Fin 3) :
    stackelHamiltonians (stackelLiftMatrix B (cylLiftCol S₁₄ S₂₄ S₃₄) (fun _ _ ↦ 1)) v x
        j.castSucc =
      (B (dropLastPhase x))⁻¹ j 0 * v x 0 + (B (dropLastPhase x))⁻¹ j 1 * v x 1 +
        (B (dropLastPhase x))⁻¹ j 2 * v x 2 +
        ((B (dropLastPhase x))⁻¹ j 0 * S₁₄ (x.1 0) (x.2 0) +
          (B (dropLastPhase x))⁻¹ j 1 * S₂₄ (x.1 1) (x.2 1) +
          (B (dropLastPhase x))⁻¹ j 2 * S₃₄ (x.1 2) (x.2 2)) * v x 3 := by
  rw [stackelLiftHamiltonians_castSucc B _ _ v x hB one_ne_zero j,
    Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 : cylLiftCol S₁₄ S₂₄ S₃₄ 0 (x.1 0) (x.2 0) = -S₁₄ (x.1 0) (x.2 0) := rfl
  have h1 : cylLiftCol S₁₄ S₂₄ S₃₄ 1 (x.1 1) (x.2 1) = -S₂₄ (x.1 1) (x.2 1) := rfl
  have h2 : cylLiftCol S₁₄ S₂₄ S₃₄ 2 (x.1 2) (x.2 2) = -S₃₄ (x.1 2) (x.2 2) := rfl
  have h3 : v x (Fin.last 3) = v x 3 := rfl
  change _ = _
  simp only [inv_one, one_mul]
  rw [show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
    show (2 : Fin 3).castSucc = 2 from rfl, h0, h1, h2, h3]
  ring

/-! ### 2. 4D Riemannian lifted gauge symplectomorphism -/

/-- Forward map of the 4D Riemannian lifted gauge transformation:
`(r, φ, z, u, p_r, p_φ, p_z, p_u) ↦
(r, φ, z, u - Φ₂(φ) - Φ₃(z), p_r, p_φ + s₂(φ) p_u, p_z + s₃(z) p_u, p_u)`. -/
def cylGaugeMap (s₂ s₃ Φ₂ Φ₃ : ℝ → ℝ) (x : PhaseSpace 4) : PhaseSpace 4 :=
  (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, x.1 3 - Φ₂ (x.1 1) - Φ₃ (x.1 2)],
    WithLp.toLp 2 ![x.2 0, x.2 1 + s₂ (x.1 1) * x.2 3, x.2 2 + s₃ (x.1 2) * x.2 3, x.2 3])

/-- Unfolding lemma for `cylGaugeMap`. -/
theorem cylGaugeMap_def (s₂ s₃ Φ₂ Φ₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    cylGaugeMap s₂ s₃ Φ₂ Φ₃ x =
      (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, x.1 3 - Φ₂ (x.1 1) - Φ₃ (x.1 2)],
        WithLp.toLp 2
          ![x.2 0, x.2 1 + s₂ (x.1 1) * x.2 3, x.2 2 + s₃ (x.1 2) * x.2 3, x.2 3]) := by rfl

/-- Inverse map of the 4D Riemannian lifted gauge transformation. -/
def cylGaugeInvMap (s₂ s₃ Φ₂ Φ₃ : ℝ → ℝ) (X : PhaseSpace 4) : PhaseSpace 4 :=
  (WithLp.toLp 2 ![X.1 0, X.1 1, X.1 2, X.1 3 + Φ₂ (X.1 1) + Φ₃ (X.1 2)],
    WithLp.toLp 2 ![X.2 0, X.2 1 - s₂ (X.1 1) * X.2 3, X.2 2 - s₃ (X.1 2) * X.2 3, X.2 3])

/-- Unfolding lemma for `cylGaugeInvMap`. -/
theorem cylGaugeInvMap_def (s₂ s₃ Φ₂ Φ₃ : ℝ → ℝ) (X : PhaseSpace 4) :
    cylGaugeInvMap s₂ s₃ Φ₂ Φ₃ X =
      (WithLp.toLp 2 ![X.1 0, X.1 1, X.1 2, X.1 3 + Φ₂ (X.1 1) + Φ₃ (X.1 2)],
        WithLp.toLp 2
          ![X.2 0, X.2 1 - s₂ (X.1 1) * X.2 3, X.2 2 - s₃ (X.1 2) * X.2 3, X.2 3]) := by rfl

/-- `cylGaugeInvMap` is a left inverse to `cylGaugeMap`. -/
@[simp] theorem cylGaugeInvMap_cylGaugeMap (s₂ s₃ Φ₂ Φ₃ : ℝ → ℝ) (x : PhaseSpace 4) :
    cylGaugeInvMap s₂ s₃ Φ₂ Φ₃ (cylGaugeMap s₂ s₃ Φ₂ Φ₃ x) = x := by
  ext i <;> fin_cases i <;> simp [cylGaugeMap, cylGaugeInvMap]; ring

/-- `cylGaugeInvMap` is a right inverse to `cylGaugeMap`. -/
@[simp] theorem cylGaugeMap_cylGaugeInvMap (s₂ s₃ Φ₂ Φ₃ : ℝ → ℝ) (X : PhaseSpace 4) :
    cylGaugeMap s₂ s₃ Φ₂ Φ₃ (cylGaugeInvMap s₂ s₃ Φ₂ Φ₃ X) = X := by
  ext i <;> fin_cases i <;> simp [cylGaugeMap, cylGaugeInvMap]; ring

private theorem contDiff_cylGaugeMap {s₂ s₃ Φ₂ Φ₃ : ℝ → ℝ}
    (hs₂ : ContDiff ℝ ∞ s₂) (hs₃ : ContDiff ℝ ∞ s₃)
    (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ₃ : ContDiff ℝ ∞ Φ₃) :
    ContDiff ℝ ∞ (cylGaugeMap s₂ s₃ Φ₂ Φ₃) :=
  ContDiff.prodMk
    (contDiff_toLp4 (contDiff_qCoord 0) (contDiff_qCoord 1) (contDiff_qCoord 2)
      (((contDiff_qCoord 3).sub (hΦ₂.comp (contDiff_qCoord 1))).sub
        (hΦ₃.comp (contDiff_qCoord 2))))
    (contDiff_toLp4 (contDiff_pCoord 0)
      ((contDiff_pCoord 1).add ((hs₂.comp (contDiff_qCoord 1)).mul (contDiff_pCoord 3)))
      ((contDiff_pCoord 2).add ((hs₃.comp (contDiff_qCoord 2)).mul (contDiff_pCoord 3)))
      (contDiff_pCoord 3))

/-- **4D Riemannian Lifted Gauge Transformation** as a smooth diffeomorphism of `PhaseSpace 4`. -/
def cylGaugeEquiv {s₂ s₃ : ℝ → ℝ} (Φ₂ Φ₃ : ℝ → ℝ)
    (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ₃ : ContDiff ℝ ∞ Φ₃)
    (hs₂ : deriv Φ₂ = s₂) (hs₃ : deriv Φ₃ = s₃) :
    PhaseSpace 4 ≃ₘ^∞⟮𝓘(ℝ, PhaseSpace 4), 𝓘(ℝ, PhaseSpace 4)⟯ PhaseSpace 4 where
  toFun := cylGaugeMap s₂ s₃ Φ₂ Φ₃
  invFun := cylGaugeInvMap s₂ s₃ Φ₂ Φ₃
  left_inv := cylGaugeInvMap_cylGaugeMap s₂ s₃ Φ₂ Φ₃
  right_inv := cylGaugeMap_cylGaugeInvMap s₂ s₃ Φ₂ Φ₃
  contMDiff_toFun := contMDiff_iff_contDiff.mpr <|
    contDiff_cylGaugeMap (contDiff_of_deriv_eq hΦ₂ hs₂) (contDiff_of_deriv_eq hΦ₃ hs₃) hΦ₂ hΦ₃
  contMDiff_invFun := by
    change ContMDiff _ _ ∞ (cylGaugeInvMap s₂ s₃ Φ₂ Φ₃)
    have heq : cylGaugeInvMap s₂ s₃ Φ₂ Φ₃ = cylGaugeMap (-s₂) (-s₃) (-Φ₂) (-Φ₃) := by
      ext x i <;> fin_cases i <;> simp [cylGaugeInvMap, cylGaugeMap, sub_eq_add_neg]
    rw [heq]
    exact contMDiff_iff_contDiff.mpr <| contDiff_cylGaugeMap
      (contDiff_of_deriv_eq hΦ₂ hs₂).neg (contDiff_of_deriv_eq hΦ₃ hs₃).neg hΦ₂.neg hΦ₃.neg

/-- Pointwise evaluation of `cylGaugeEquiv`. -/
@[simp] theorem cylGaugeEquiv_apply {s₂ s₃ : ℝ → ℝ} (Φ₂ Φ₃ : ℝ → ℝ)
    (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ₃ : ContDiff ℝ ∞ Φ₃)
    (hs₂ : deriv Φ₂ = s₂) (hs₃ : deriv Φ₃ = s₃) (x : PhaseSpace 4) :
    cylGaugeEquiv Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃ x = cylGaugeMap s₂ s₃ Φ₂ Φ₃ x := by rfl

/-- `cylGaugeEquiv` preserves `cylDomain` (`r ≠ 0`). -/
theorem cylGaugeEquiv_mem_cylDomain_iff {s₂ s₃ : ℝ → ℝ} (Φ₂ Φ₃ : ℝ → ℝ)
    (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ₃ : ContDiff ℝ ∞ Φ₃)
    (hs₂ : deriv Φ₂ = s₂) (hs₃ : deriv Φ₃ = s₃) (x : PhaseSpace 4) :
    cylGaugeEquiv Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃ x ∈ cylDomain ↔ x ∈ cylDomain := by
  simp [cylGaugeMap]

private theorem fderiv_cylGaugeMap_apply {s₂ s₃ Φ₂ Φ₃ : ℝ → ℝ}
    (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ₃ : ContDiff ℝ ∞ Φ₃)
    (hs₂ : deriv Φ₂ = s₂) (hs₃ : deriv Φ₃ = s₃) (x u : PhaseSpace 4) :
    fderiv ℝ (cylGaugeMap s₂ s₃ Φ₂ Φ₃) x u =
      (WithLp.toLp 2 ![u.1 0, u.1 1, u.1 2, u.1 3 - s₂ (x.1 1) * u.1 1 - s₃ (x.1 2) * u.1 2],
        WithLp.toLp 2 ![u.2 0,
          u.2 1 + (deriv s₂ (x.1 1) * u.1 1) * x.2 3 + s₂ (x.1 1) * u.2 3,
          u.2 2 + (deriv s₃ (x.1 2) * u.1 2) * x.2 3 + s₃ (x.1 2) * u.2 3, u.2 3]) := by
  have hΦ₂d : HasDerivAt Φ₂ (s₂ (x.1 1)) (x.1 1) :=
    hs₂ ▸ (hΦ₂.differentiable (by simp) (x.1 1)).hasDerivAt
  have hΦ₃d : HasDerivAt Φ₃ (s₃ (x.1 2)) (x.1 2) :=
    hs₃ ▸ (hΦ₃.differentiable (by simp) (x.1 2)).hasDerivAt
  have hs₂d : HasDerivAt s₂ (deriv s₂ (x.1 1)) (x.1 1) :=
    ((contDiff_of_deriv_eq hΦ₂ hs₂).differentiable (by simp) (x.1 1)).hasDerivAt
  have hs₃d : HasDerivAt s₃ (deriv s₃ (x.1 2)) (x.1 2) :=
    ((contDiff_of_deriv_eq hΦ₃ hs₃).differentiable (by simp) (x.1 2)).hasDerivAt
  have hprod : HasFDerivAt (cylGaugeMap s₂ s₃ Φ₂ Φ₃) _ x :=
    (hasFDerivAt_toLp4 (qProjCLM 0).hasFDerivAt (qProjCLM 1).hasFDerivAt (qProjCLM 2).hasFDerivAt
      (((qProjCLM 3).hasFDerivAt.sub (hΦ₂d.comp_hasFDerivAt x (qProjCLM 1).hasFDerivAt)).sub
        (hΦ₃d.comp_hasFDerivAt x (qProjCLM 2).hasFDerivAt))).prodMk
    (hasFDerivAt_toLp4 (pProjCLM 0).hasFDerivAt
      ((pProjCLM 1).hasFDerivAt.add
        ((hs₂d.comp_hasFDerivAt x (qProjCLM 1).hasFDerivAt).mul (pProjCLM 3).hasFDerivAt))
      ((pProjCLM 2).hasFDerivAt.add
        ((hs₃d.comp_hasFDerivAt x (qProjCLM 2).hasFDerivAt).mul (pProjCLM 3).hasFDerivAt))
      (pProjCLM 3).hasFDerivAt)
  rw [hprod.fderiv]; ext i <;> fin_cases i <;> simp [qProjCLM, pProjCLM] <;> ring

/-- **4D Riemannian Lifted Gauge Symplectomorphism Theorem** (`stdOmega 4`). -/
theorem mpullback_cylGaugeEquiv_stdOmega {s₂ s₃ : ℝ → ℝ} (Φ₂ Φ₃ : ℝ → ℝ)
    (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ₃ : ContDiff ℝ ∞ Φ₃)
    (hs₂ : deriv Φ₂ = s₂) (hs₃ : deriv Φ₃ = s₃) :
    TauCeti.SmoothForm.mpullback (cylGaugeEquiv Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃)
      (cylGaugeEquiv Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃).contMDiff (stdOmega 4) = stdOmega 4 := by
  apply TauCeti.SmoothBundleForm.ext_eval₂; intro x v w
  rw [TauCeti.SmoothForm.eval₂_mpullback, stdOmega_def,
    TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq,
    TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply]
  have hmv (z : TangentSpace 𝓘(ℝ, PhaseSpace 4) x) :
      mvfderiv 𝓘(ℝ, PhaseSpace 4) (cylGaugeEquiv Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃) x z =
        fderiv ℝ (cylGaugeMap s₂ s₃ Φ₂ Φ₃) x (NormedSpace.fromTangentSpace x z) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]; rfl
  rw [hmv v, hmv w, fderiv_cylGaugeMap_apply hΦ₂ hΦ₃ hs₂ hs₃,
    fderiv_cylGaugeMap_apply hΦ₂ hΦ₃ hs₂ hs₃,
    TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_four]; ring

/-- **4D Riemannian Lifted Gauge Symplectomorphism Theorem** (`paperOmega 4`). -/
theorem mpullback_cylGaugeEquiv_paperOmega {s₂ s₃ : ℝ → ℝ} (Φ₂ Φ₃ : ℝ → ℝ)
    (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ₃ : ContDiff ℝ ∞ Φ₃)
    (hs₂ : deriv Φ₂ = s₂) (hs₃ : deriv Φ₃ = s₃) :
    TauCeti.SmoothForm.mpullback (cylGaugeEquiv Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃)
      (cylGaugeEquiv Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃).contMDiff (paperOmega 4) = paperOmega 4 := by
  rw [paperOmega_def, map_neg, mpullback_cylGaugeEquiv_stdOmega Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃]

/-! ### 3. Case 1: Two cyclic coordinates `(φ, z)` -/

/-- Case 1 separated Stäckel vector `(p_r² + U_r(r), p_φ, p_z, p_u)`. -/
def cylVec₁ (U_r : ℝ → ℝ) (x : PhaseSpace 4) : Fin 4 → ℝ :=
  ![(x.2 0) ^ 2 + U_r (x.1 0), x.2 1, x.2 2, x.2 3]

/-- Unfolding lemma for `cylVec₁`. -/
theorem cylVec₁_def (U_r : ℝ → ℝ) (x : PhaseSpace 4) :
    cylVec₁ U_r x = ![(x.2 0) ^ 2 + U_r (x.1 0), x.2 1, x.2 2, x.2 3] := by rfl

/-- `cylVec₁` is a separated Stäckel vector. -/
theorem isSeparatedVec_cylVec₁ (U_r : ℝ → ℝ) : IsSeparatedVec (cylVec₁ U_r) := by
  rw [isSeparatedVec_iff]; intro i x y hq hp; fin_cases i <;> simp_all [cylVec₁_def]

/-- Case 1 lifted Hamiltonians `(H₁, H₂, H₃, H₄)`. -/
def cylHamiltonians₁ (f V₁ U_r : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) : Fin 4 → ℝ :=
  stackelHamiltonians (cylLiftMatrix₁ f V₁ S₁₄ S₂₄ S₃₄) (cylVec₁ U_r) x

/-- Explicit formula for `H₁` in Case 1. -/
@[simp] theorem cylHamiltonians₁_zero (f V₁ U_r : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ x 0 =
      (x.2 0) ^ 2 + U_r (x.1 0) + (f (x.1 0) / (x.1 0) ^ 2) * x.2 1 + V₁ (x.1 0) * x.2 2 +
        (V₁ (x.1 0) * S₃₄ (x.1 2) (x.2 2) + S₁₄ (x.1 0) (x.2 0) +
          (f (x.1 0) / (x.1 0) ^ 2) * S₂₄ (x.1 1) (x.2 1)) * x.2 3 := by
  change stackelHamiltonians (cylLiftMatrix₁ f V₁ S₁₄ S₂₄ S₃₄) (cylVec₁ U_r) x
    (0 : Fin 3).castSucc = _
  rw [cylLiftMatrix₁_def, cyl_lift_castSucc (cylBase₁ f V₁) _ _ _ _ x (by simp) 0]
  simp only [cylVec₁_def, inv_cylBase₁, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, dropLastPhase_fst_apply, Fin.castSucc_zero]
  ring

/-- Explicit formula for `H₂` in Case 1. -/
@[simp] theorem cylHamiltonians₁_one (f V₁ U_r : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ x 1 = x.2 1 + S₂₄ (x.1 1) (x.2 1) * x.2 3 := by
  change stackelHamiltonians (cylLiftMatrix₁ f V₁ S₁₄ S₂₄ S₃₄) (cylVec₁ U_r) x
    (1 : Fin 3).castSucc = _
  rw [cylLiftMatrix₁_def, cyl_lift_castSucc (cylBase₁ f V₁) _ _ _ _ x (by simp) 1]
  simp only [cylVec₁_def, inv_cylBase₁, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, dropLastPhase_fst_apply]
  ring

/-- Explicit formula for `H₃` in Case 1. -/
@[simp] theorem cylHamiltonians₁_two (f V₁ U_r : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ x 2 = x.2 2 + S₃₄ (x.1 2) (x.2 2) * x.2 3 := by
  change stackelHamiltonians (cylLiftMatrix₁ f V₁ S₁₄ S₂₄ S₃₄) (cylVec₁ U_r) x
    (2 : Fin 3).castSucc = _
  rw [cylLiftMatrix₁_def, cyl_lift_castSucc (cylBase₁ f V₁) _ _ _ _ x (by simp) 2]
  simp only [cylVec₁_def, inv_cylBase₁, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, dropLastPhase_fst_apply]
  ring

/-- Explicit formula for `H₄ = p_u` in Case 1. -/
@[simp] theorem cylHamiltonians₁_three (f V₁ U_r : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ x 3 = x.2 3 := by
  change stackelHamiltonians (cylLiftMatrix₁ f V₁ S₁₄ S₂₄ S₃₄) (cylVec₁ U_r) x (Fin.last 3) = _
  rw [cylLiftMatrix₁_def,
    stackelLiftHamiltonians_last (cylBase₁ f V₁) _ _ _ x (by simp) one_ne_zero]
  simp [cylVec₁_def]

private theorem differentiableAt_cylBase₁ {f V₁ : ℝ → ℝ} {y : PhaseSpace 3} (hr : y.1 0 ≠ 0)
    (hf : DifferentiableAt ℝ f (y.1 0)) (hV₁ : DifferentiableAt ℝ V₁ (y.1 0)) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z ↦ cylBase₁ f V₁ z i j) y := by
  fin_cases i <;> fin_cases j
  · exact differentiableAt_const _
  · change DifferentiableAt ℝ (fun z : PhaseSpace 3 ↦ -f (z.1 0) / (z.1 0) ^ 2) y
    have h1d : DifferentiableAt ℝ (fun r : ℝ ↦ -f r / r ^ 2) (y.1 0) :=
      (DifferentiableAt.neg hf).div ((differentiableAt_id (x := y.1 0)).pow 2) (pow_ne_zero 2 hr)
    exact h1d.comp y (differentiableAt_qCoord 0 y)
  · change DifferentiableAt ℝ (fun z : PhaseSpace 3 ↦ -V₁ (z.1 0)) y
    exact (hV₁.comp y (differentiableAt_qCoord 0 y)).fun_neg
  all_goals exact differentiableAt_const _

private theorem differentiableAt_cylVec₁ {U_r : ℝ → ℝ} {x : PhaseSpace 4}
    (hUr : DifferentiableAt ℝ U_r (x.1 0)) (i : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ cylVec₁ U_r y i) x := by
  fin_cases i
  · change DifferentiableAt ℝ (fun y ↦ (y.2 0) ^ 2 + U_r (y.1 0)) x
    exact ((differentiableAt_pCoord 0 x).fun_pow 2).fun_add
      (hUr.comp x (differentiableAt_qCoord 0 x))
  · exact differentiableAt_pCoord 1 x
  · exact differentiableAt_pCoord 2 x
  · exact differentiableAt_pCoord 3 x

private theorem differentiableAt_cylHamiltonians₁ {f V₁ U_r : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hr : x.1 0 ≠ 0)
    (hf : DifferentiableAt ℝ f (x.1 0)) (hV₁ : DifferentiableAt ℝ V₁ (x.1 0))
    (hUr : DifferentiableAt ℝ U_r (x.1 0))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (k : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y k) x :=
  differentiableAt_stackelHamiltonians (differentiableAt_stackelLiftMatrix
    (differentiableAt_cylBase₁ (by simpa using hr) (by simpa using hf) (by simpa using hV₁))
    (differentiableAt_cylLiftCol S₁₄ S₂₄ S₃₄ h14 h24 h34)
    (differentiableAt_const (1 : ℝ))) (differentiableAt_cylVec₁ hUr)
    (by rw [det_stackelLiftMatrix, det_cylBase₁]; norm_num) k

/-- Mutual involution of Case 1 Hamiltonians `(H₁, H₂, H₃, H₄)` on `cylDomain`. -/
theorem poissonBracket_cylHamiltonians₁_eq_zero {f V₁ U_r : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hx : x ∈ cylDomain)
    (hf : DifferentiableAt ℝ f (x.1 0)) (hV₁ : DifferentiableAt ℝ V₁ (x.1 0))
    (hUr : DifferentiableAt ℝ U_r (x.1 0))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
        (fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y b) x = 0 ∧
      (paperOmega 4).poissonBracket
        (fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y b) x = 0 := by
  have hstd := poissonBracket_stackelLiftHamiltonians_eq_zero (bottom := fun _ _ ↦ 1)
    (isConfigRowSeparated_cylBase₁ f V₁).isRowSeparated (isSeparatedVec_cylVec₁ U_r)
    (differentiableAt_cylBase₁ (by simpa using hx) (by simpa using hf) (by simpa using hV₁))
    (differentiableAt_cylLiftCol S₁₄ S₂₄ S₃₄ h14 h24 h34)
    (differentiableAt_const (1 : ℝ)) (differentiableAt_cylVec₁ hUr) (by simp) one_ne_zero a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- Open-domain mutual involution of Case 1 Hamiltonians under `stdOmegaOn cylDomain` and
`paperOmegaOn cylDomain`. -/
theorem poissonBracket_on_cylDomain_cylHamiltonians₁_eq_zero {f V₁ U_r : ℝ → ℝ}
    {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ} {x : cylDomain}
    (hf : DifferentiableAt ℝ f (x.1.1 0)) (hV₁ : DifferentiableAt ℝ V₁ (x.1.1 0))
    (hUr : DifferentiableAt ℝ U_r (x.1.1 0))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x.1)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x.1)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x.1) (a b : Fin 4) :
    (stdOmegaOn cylDomain).poissonBracket
        ((fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y a) ∘ Subtype.val)
        ((fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y b) ∘ Subtype.val) x = 0 ∧
      (paperOmegaOn cylDomain).poissonBracket
        ((fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y a) ∘ Subtype.val)
        ((fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y b) ∘ Subtype.val) x = 0 := by
  have hda := differentiableAt_cylHamiltonians₁ x.2 hf hV₁ hUr h14 h24 h34 a
  have hdb := differentiableAt_cylHamiltonians₁ x.2 hf hV₁ hUr h14 h24 h34 b
  have hstd : (stdOmegaOn cylDomain).poissonBracket
      ((fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y a) ∘ Subtype.val)
      ((fun y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y b) ∘ Subtype.val) x = 0 := by
    rw [poissonBracket_stdOmegaOn_eq cylDomain hda hdb]
    exact (poissonBracket_cylHamiltonians₁_eq_zero x.2 hf hV₁ hUr h14 h24 h34 a b).1
  exact ⟨hstd, (poissonBracket_paperOmegaOn_eq_zero_iff cylDomain _ _ x).mpr hstd⟩

/-- Gauge elimination of `S₂₄(φ)` and `S₃₄(z)` in Case 1 via `cylGaugeEquiv`. -/
theorem cylHamiltonians₁_comp_cylGaugeEquiv {f V₁ U_r : ℝ → ℝ} {S₁₄ : ℝ → ℝ → ℝ}
    {s₂ s₃ : ℝ → ℝ} (Φ₂ Φ₃ : ℝ → ℝ) (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hΦ₃ : ContDiff ℝ ∞ Φ₃)
    (hs₂ : deriv Φ₂ = s₂) (hs₃ : deriv Φ₃ = s₃) (x : PhaseSpace 4) (j : Fin 4) :
    cylHamiltonians₁ f V₁ U_r S₁₄ (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (cylGaugeEquiv Φ₂ Φ₃ hΦ₂ hΦ₃ hs₂ hs₃ x) j =
      cylHamiltonians₁ f V₁ U_r S₁₄ (fun φ _ ↦ s₂ φ) (fun z _ ↦ s₃ z) x j := by
  fin_cases j <;> simp [cylGaugeMap]; ring

/-- Case 1 modified Stäckel basis `(H̃₁ = H₁ + r⁻² H₂² + H₃², H₂, H₃, H₄)`. -/
def cylTildeHamiltonians₁ (f V₁ U_r : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) : Fin 4 → ℝ :=
  let H := cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ x
  ![H 0 + ((x.1 0) ^ 2)⁻¹ * (H 1) ^ 2 + (H 2) ^ 2, H 1, H 2, H 3]

/-- Quadratic specialization of Case 1 modified Hamiltonian `H̃₁` (`S₂₄ = S₃₄ = 0`,
`S₁₄(r, p_r) = σ₁(r) + σ₂(r) p_r`), exhibiting `g^{ru} = (1/2) σ₂(r)` and `A_u = σ₁(r)`. -/
theorem cylTildeHamiltonians₁_zero_quad (f V₁ U_r σ₁ σ₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    cylTildeHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) x 0 =
      (x.2 0) ^ 2 + ((x.1 0) ^ 2)⁻¹ * (x.2 1) ^ 2 + (x.2 2) ^ 2 +
        σ₂ (x.1 0) * x.2 0 * x.2 3 + (f (x.1 0) / (x.1 0) ^ 2) * x.2 1 +
        V₁ (x.1 0) * x.2 2 + σ₁ (x.1 0) * x.2 3 + U_r (x.1 0) := by
  change cylHamiltonians₁ _ _ _ _ _ _ x 0 +
      ((x.1 0) ^ 2)⁻¹ * (cylHamiltonians₁ _ _ _ _ _ _ x 1) ^ 2 +
      (cylHamiltonians₁ _ _ _ _ _ _ x 2) ^ 2 = _
  simp only [cylHamiltonians₁_zero, cylHamiltonians₁_one, cylHamiltonians₁_two]; ring

/-- Mutual involution of the Case 1 modified Stäckel basis `(H̃₁, H₂, H₃, H₄)` on `cylDomain`. -/
theorem poissonBracket_cylTildeHamiltonians₁_eq_zero {f V₁ U_r : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hx : x ∈ cylDomain)
    (hf : DifferentiableAt ℝ f (x.1 0)) (hV₁ : DifferentiableAt ℝ V₁ (x.1 0))
    (hUr : DifferentiableAt ℝ U_r (x.1 0))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y b) x = 0 ∧
      (paperOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y b) x = 0 := by
  let H : Fin 4 → PhaseSpace 4 → ℝ := fun k y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y k
  have hH : ∀ k, DifferentiableAt ℝ (H k) x :=
    differentiableAt_cylHamiltonians₁ hx hf hV₁ hUr h14 h24 h34
  have hpb : ∀ i j, (stdOmega 4).poissonBracket (H i) (H j) x = 0 := fun i j ↦
    (poissonBracket_cylHamiltonians₁_eq_zero hx hf hV₁ hUr h14 h24 h34 i j).1
  have hR_pb : ∀ k : Fin 3,
      (stdOmega 4).poissonBracket (fun y : PhaseSpace 4 ↦ ((y.1 0) ^ 2)⁻¹) (H k.succ) x = 0 :=
    fun k ↦ poissonBracket_stdOmega_q0_fn_left (by decide) (fun r : ℝ ↦ (r ^ 2)⁻¹)
      (((differentiableAt_id (x := x.1 0)).pow 2).inv (pow_ne_zero 2 hx)) (hH k.succ)
      (pderivP_eq_zero_of_const_along fun t ↦ by fin_cases k <;> simp [H, pBasisVec_def])
  have h0k : ∀ k : Fin 3,
      (stdOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄ y 0) (H k.succ) x = 0 := fun k ↦ by
    change (stdOmega 4).poissonBracket
      (fun y ↦ (H 0 y + ((y.1 0) ^ 2)⁻¹ * (H 1 y) ^ 2) + (H 2 y) ^ 2) (H k.succ) x = 0
    rw [poissonBracket_stdOmega_add_left
        ((hH 0).fun_add ((diffAt_inv_rSq x hx).fun_mul ((hH 1).fun_pow 2))) ((hH 2).fun_pow 2)
        (hH k.succ),
      poissonBracket_stdOmega_add_inv_rSq_sq hx hH (hH k.succ) (hR_pb k) (hpb 0 _) (hpb 1 _),
      poissonBracket_stdOmega_sq_left (hH 2) (hH k.succ), hpb 2 _, zero_add, mul_zero]
  have hstd := poissonBracket_stdOmega_fin4_modified
    (F := cylTildeHamiltonians₁ f V₁ U_r S₁₄ S₂₄ S₃₄) rfl (fun k ↦ by fin_cases k <;> rfl) h0k hpb
    a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- Exact Poisson bracket `{H̃₁, H₁}` in Case 1 (`S₂₄ = S₃₄ = 0`, `S₁₄ = σ₁ + σ₂ p_r`),
showing that adding `r⁻² H₂²` alters the original energy surfaces and dynamics. -/
theorem poissonBracket_stdOmega_cylTildeHamiltonians₁_zero_H₁
    {f V₁ U_r σ₁ σ₂ : ℝ → ℝ} {x : PhaseSpace 4} (hx : x ∈ cylDomain)
    (hf : DifferentiableAt ℝ f (x.1 0)) (hV₁ : DifferentiableAt ℝ V₁ (x.1 0))
    (hUr : DifferentiableAt ℝ U_r (x.1 0))
    (hσ₁ : DifferentiableAt ℝ σ₁ (x.1 0)) (hσ₂ : DifferentiableAt ℝ σ₂ (x.1 0)) :
    (stdOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0)
        (fun y ↦ cylHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0) x =
      -2 * (x.1 0)⁻¹ ^ 3 * (2 * x.2 0 + σ₂ (x.1 0) * x.2 3) * (x.2 1) ^ 2 := by
  let S₁₄ := fun r p ↦ σ₁ r + σ₂ r * p
  let H := fun k y ↦ cylHamiltonians₁ f V₁ U_r S₁₄ (fun _ _ ↦ 0) (fun _ _ ↦ 0) y k
  have h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x :=
    (hσ₁.comp x (differentiableAt_qCoord 0 x)).fun_add
      ((hσ₂.comp x (differentiableAt_qCoord 0 x)).fun_mul (differentiableAt_pCoord 0 x))
  have hH : ∀ k, DifferentiableAt ℝ (H k) x :=
    differentiableAt_cylHamiltonians₁ hx hf hV₁ hUr h14
      (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ))
  have hpb : ∀ i j, (stdOmega 4).poissonBracket (H i) (H j) x = 0 := fun i j ↦
    (poissonBracket_cylHamiltonians₁_eq_zero hx hf hV₁ hUr h14
      (differentiableAt_const 0) (differentiableAt_const 0) i j).1
  have hpH0 : pderivP 0 (H 0) x = 2 * x.2 0 + σ₂ (x.1 0) * x.2 3 := by
    rw [pderivP_def, pderiv_along_eq_deriv (hH 0)]
    have hray : (fun t : ℝ ↦ H 0 (x + t • pBasisVec 0)) = fun t ↦
        H 0 x + (2 * x.2 0 + σ₂ (x.1 0) * x.2 3) * t + t ^ 2 := by
      funext t; simp [H, S₁₄, pBasisVec_def]; ring
    rw [hray]
    have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * x.2 0 + σ₂ (x.1 0) * x.2 3)).const_add
      (H 0 x)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
    simpa using hd.deriv
  have hR : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ ((y.1 0) ^ 2)⁻¹) x := diffAt_inv_rSq x hx
  change (stdOmega 4).poissonBracket
    (fun y ↦ (H 0 y + ((y.1 0) ^ 2)⁻¹ * (H 1 y) ^ 2) + (H 2 y) ^ 2) (H 0) x = _
  rw [poissonBracket_stdOmega_add_left
      ((hH 0).fun_add (hR.fun_mul ((hH 1).fun_pow 2))) ((hH 2).fun_pow 2) (hH 0),
    poissonBracket_stdOmega_add_left (hH 0) (hR.fun_mul ((hH 1).fun_pow 2)) (hH 0),
    poissonBracket_stdOmega_mul_left hR ((hH 1).fun_pow 2) (hH 0),
    poissonBracket_stdOmega_sq_left (hH 1) (hH 0),
    poissonBracket_stdOmega_sq_left (hH 2) (hH 0),
    hpb 0 0, hpb 1 0, hpb 2 0, poissonBracket_stdOmega_inv_rSq_left hx (hH 0), hpH0]
  have hH1 : H 1 x = x.2 1 := by simp [H]
  rw [hH1]; ring

/-- Concrete non-preservation witness for Case 1: `{H̃₁, H₁} ≠ 0` and `X_{H̃₁} ≠ X_{H₁}`. -/
theorem cylTildeHamiltonians₁_not_preserve_H₁ (f V₁ U_r σ₁ σ₂ : ℝ → ℝ)
    (hf : DifferentiableAt ℝ f 1) (hV₁ : DifferentiableAt ℝ V₁ 1)
    (hUr : DifferentiableAt ℝ U_r 1) (hσ₁ : DifferentiableAt ℝ σ₁ 1)
    (hσ₂ : DifferentiableAt ℝ σ₂ 1) :
    let x₀ : PhaseSpace 4 := (WithLp.toLp 2 ![1, 0, 0, 0], WithLp.toLp 2 ![1, 1, 0, 0])
    x₀ ∈ cylDomain ∧
      (stdOmega 4).poissonBracket
          (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0)
          (fun y ↦ cylHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0) x₀ = -4 ∧
      (stdOmega 4).hamiltonianVectorField
          (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0) x₀ ≠
        (stdOmega 4).hamiltonianVectorField
          (fun y ↦ cylHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0) x₀ := by
  intro x₀
  have hx₀ : x₀ ∈ cylDomain := by simp [x₀]
  have hpb := poissonBracket_stdOmega_cylTildeHamiltonians₁_zero_H₁ hx₀ hf hV₁ hUr hσ₁ hσ₂
  have hpb4 :
      (stdOmega 4).poissonBracket
          (fun y ↦ cylTildeHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0)
          (fun y ↦ cylHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0) x₀ = -4 := by
    have hx01 : x₀.1 0 = 1 := by simp [x₀]
    have hp0 : x₀.2 0 = 1 := by simp [x₀]
    have hp1 : x₀.2 1 = 1 := by simp [x₀]
    have hp3 : x₀.2 3 = 0 := by simp [x₀]
    rw [hx01, hp0, hp1, hp3] at hpb; exact hpb.trans (by norm_num)
  refine ⟨hx₀, hpb4, fun heq ↦ ?_⟩
  let H₁ := fun y ↦ cylHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0
  let Htilde₁ := fun y ↦ cylTildeHamiltonians₁ f V₁ U_r (fun r p ↦ σ₁ r + σ₂ r * p)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) y 0
  change (stdOmega 4).hamiltonianVectorField Htilde₁ x₀ =
    (stdOmega 4).hamiltonianVectorField H₁ x₀ at heq
  have hskew : (stdOmega 4).poissonBracket Htilde₁ H₁ x₀ = 0 := by
    rw [(isSymplectic_stdOmega 4).isNondegenerate.poissonBracket_eq_mvfderiv, ← heq,
      ← (isSymplectic_stdOmega 4).isNondegenerate.poissonBracket_eq_mvfderiv,
      (stdOmega 4).poissonBracket_self]
  linarith [hpb4, hskew]

end Papers.arxiv_2509_19950
