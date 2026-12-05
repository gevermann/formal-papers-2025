module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Alvise Sommariva, Marco
   Vianello, "Unisolvence of randomized MultiQuadric Kansa collocation for convection-diffusion
   with mixed boundary conditions", arXiv:2503.00963, https://arxiv.org/abs/2503.00963. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00963.AnalyticInterpolation
public import Papers.arxiv_2503_00963.OperatorsAndRBF

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Almost Sure Unisolvence of Randomized MultiQuadric Kansa Collocation

This module completes the formalization of Theorem 1 and Remark 1 from Maryam Mohammadi, Alvise
Sommariva, and Marco Vianello, *Unisolvence of randomized MultiQuadric Kansa collocation for
convection-diffusion with mixed boundary conditions* (`arXiv:2503.00963`), in Lean with standard
axioms:

1. **Dual center-variable formulation**: fixing pairwise distinct interior collocation nodes
   $P_1, \dots, P_{N_I} \in \Omega$ and boundary nodes $P_{N_I+1}, \dots, P_N \in \partial\Omega$,
   we define the dual center functions `kansaCenterFun`, identify `kansaMatrix` as the transpose
   of `interpolationMatrix`, and deduce real analyticity on $\mathbb{R}^d$ in the center
   variable.
2. **Complex slice embedding and linear independence**: by embedding a line $C(t) = P_\ell + t U$
   into $\mathbb{C}$ along a unit direction $U$ (chosen parallel to $\vec{\nu}(P_\ell)$ on Neumann
   nodes) and analyzing the complex branch points at $z = \pm i / \varepsilon$, we prove
   `linearIndependent_kansaCenterFun` in $\mathbb{R}^{\mathbb{R}^d}$.
3. **Almost sure nonsingularity and unisolvence**: combining real-analytic linear independence with
   the null-measure interpolation theorem yields zero Lebesgue measure for the singular locus
   (`volume_det_kansaMatrix_eq_zero`), almost sure invertibility and unique solvability for any
   random center vector having a probability density or $L^1(\mathbb{R}^{dN})$ density
   (`ae_isUnit_det_kansaMatrix_of_hasPDF`, `ae_isUnit_det_kansaMatrix_of_density`,
   `ae_existsUnique_collocation_of_hasPDF`, `ae_existsUnique_collocation_of_density`), and the
   unit-normal specialization (`ae_isUnit_det_kansaMatrix_of_unitNormal`).
4. **Independent, correlated, and local perturbation center laws**: we derive the
   independent-centers specialization (`ae_isUnit_det_kansaMatrix_of_iIndepFun`), bundle the
   correlated non-product two-box witness (`correlatedTwoBox_unisolvence_and_nonProduct`), and
   specialize to Section 3's local uniform perturbation law (`perturbedUniform_unisolvence`).

## Main declarations

* `Papers.arxiv_2503_00963.kansaCenterFun`: dual collocation functions as functions of the RBF
  center $C \in \mathbb{R}^d$.
* `Papers.arxiv_2503_00963.kansaMatrix_eq_transpose_interpolationMatrix` and
  `Papers.arxiv_2503_00963.det_kansaMatrix_eq_det_interpolationMatrix`: transposition identity
  identifying the Kansa collocation matrix with the center-variable interpolation matrix.
* `Papers.arxiv_2503_00963.analyticOnNhd_kansaCenterFun`: entire real analyticity of each dual
  center collocation function.
* `Papers.arxiv_2503_00963.injective_of_internal_boundary_collocation`: injectivity of the full
  collocation node family from distinct interior and boundary subsets.
* `Papers.arxiv_2503_00963.linearIndependent_kansaCenterFun`: linear independence of the dual
  center collocation functions via complex branch-point analysis.
* `Papers.arxiv_2503_00963.volume_det_kansaMatrix_eq_zero`,
  `Papers.arxiv_2503_00963.ae_isUnit_det_kansaMatrix_of_hasPDF`,
  `Papers.arxiv_2503_00963.ae_isUnit_det_kansaMatrix_of_density`,
  `Papers.arxiv_2503_00963.ae_existsUnique_collocation_of_hasPDF`,
  `Papers.arxiv_2503_00963.ae_existsUnique_collocation_of_density`: almost sure nonsingularity
  and unique solvability of the MultiQuadric Kansa collocation system.
* `Papers.arxiv_2503_00963.ae_isUnit_det_kansaMatrix_of_iIndepFun`,
  `Papers.arxiv_2503_00963.correlatedTwoBox_unisolvence_and_nonProduct`, and
  `Papers.arxiv_2503_00963.perturbedUniform_unisolvence`: independent, correlated non-product,
  and local uniform perturbation center-distribution specializations.

## Source correspondence

* Section 2, Equation `\label{f1N}` (`main.tex`, lines 157–165):
  `kansaCenterFun`, `kansaMatrix_eq_transpose_interpolationMatrix`,
  `det_kansaMatrix_eq_det_interpolationMatrix`, `analyticOnNhd_kansaCenterFun`.
* Section 2, complex-analytic branch-point proof (`main.tex`, lines 165–184):
  `injective_of_internal_boundary_collocation`, `linearIndependent_kansaCenterFun`.
* Section 2, Theorem 1 (`main.tex`, lines 149–188):
  `volume_det_kansaMatrix_eq_zero`, `volume_not_isUnit_det_kansaMatrix_eq_zero`,
  `ae_isUnit_det_kansaMatrix_of_absolutelyContinuous`, `ae_isUnit_det_kansaMatrix_of_hasPDF`,
  `ae_isUnit_det_kansaMatrix_of_density`, `ae_isUnit_det_kansaMatrix_of_unitNormal`,
  `ae_existsUnique_collocation_of_hasPDF`, `ae_existsUnique_collocation_of_density`.
* Section 2, Remark 1 (`main.tex`, lines 189–194):
  `hasPDF_pi_of_iIndepFun`, `ae_isUnit_det_kansaMatrix_of_iIndepFun`,
  `correlatedTwoBox_unisolvence_and_nonProduct`.
* Section 3, local random perturbation of collocation nodes (`main.tex`, lines 202–204):
  `perturbedUniform_unisolvence`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_00963

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

/-! ### Dual Center Collocation Functions and Matrix Identity -/

section DualCenterFunctions

/-- Dual collocation function of the RBF center $C \in \mathbb{R}^d$ associated with node $P_i$:
evaluates $\mathcal{L}\phi_C(P_i)$ when $(i : \mathbb{N}) < N_I$ and $\mathcal{B}\phi_C(P_i)$
when $N_I \le (i : \mathbb{N})$. -/
def kansaCenterFun {d N : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (C : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if (i : ℕ) < N_I then convectionDiffusionOp v (mqRBF ε C) (P i)
  else mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε C) (P i)

theorem kansaCenterFun_def {d N : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    kansaCenterFun v Γ₁ Γ₂ ν ε N_I P i = fun C ↦
      if (i : ℕ) < N_I then convectionDiffusionOp v (mqRBF ε C) (P i)
      else mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε C) (P i) := by
  rfl

@[simp, grind =]
theorem kansaCenterFun_apply {d N : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (C : EuclideanSpace ℝ (Fin d)) :
    kansaCenterFun v Γ₁ Γ₂ ν ε N_I P i C =
      if (i : ℕ) < N_I then convectionDiffusionOp v (mqRBF ε C) (P i)
      else mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε C) (P i) := by
  rfl

/-- The MultiQuadric Kansa collocation matrix equals the transpose of the interpolation matrix of
the dual center functions `kansaCenterFun` evaluated at the center tuple $C$. -/
theorem kansaMatrix_eq_transpose_interpolationMatrix {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P C : Fin N → EuclideanSpace ℝ (Fin d)) :
    kansaMatrix v Γ₁ Γ₂ ν ε N_I P C =
      (interpolationMatrix (kansaCenterFun v Γ₁ Γ₂ ν ε N_I P) C).transpose := by
  ext i j
  simp [kansaMatrix_apply, interpolationMatrix_apply, kansaCenterFun_apply]

/-- The determinant of the MultiQuadric Kansa collocation matrix equals the determinant of the
center-variable interpolation matrix `interpolationMatrix (kansaCenterFun ...) C`. -/
theorem det_kansaMatrix_eq_det_interpolationMatrix {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P C : Fin N → EuclideanSpace ℝ (Fin d)) :
    (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det =
      (interpolationMatrix (kansaCenterFun v Γ₁ Γ₂ ν ε N_I P) C).det := by
  rw [kansaMatrix_eq_transpose_interpolationMatrix, Matrix.det_transpose]

/-- Every dual center collocation function `kansaCenterFun ... i` is real analytic on all of
$\mathbb{R}^d$. -/
theorem analyticOnNhd_kansaCenterFun {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    AnalyticOnNhd ℝ (kansaCenterFun v Γ₁ Γ₂ ν ε N_I P i) Set.univ := by
  intro C₀ _
  by_cases hi : (i : ℕ) < N_I
  · simpa [kansaCenterFun_def, hi] using analyticAt_convectionDiffusionOp_mqRBF_center v ε (P i) C₀
  · simpa [kansaCenterFun_def, hi] using analyticAt_mixedBoundaryOp_mqRBF_center Γ₁ Γ₂ ν ε (P i) C₀

end DualCenterFunctions

/-! ### Distinctness of Collocation Nodes and Linear Independence via Complex Embedding -/

section LinearIndependence

/-- Pairwise distinctness of the full collocation node tuple from separate injectivity on the
interior nodes in an open set $\Omega$ and on the boundary nodes in $\partial\Omega$. -/
theorem injective_of_internal_boundary_collocation {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (N_I : ℕ)
    {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    Function.Injective P := by
  intro i j hij
  have hdisj : Disjoint Ω (frontier Ω) := (disjoint_frontier_iff_isOpen.mpr hΩ).symm
  by_cases hi : (i : ℕ) < N_I <;> by_cases hj : (j : ℕ) < N_I
  · exact hP_int_inj i j hi hj hij
  · exact False.elim (Set.disjoint_left.mp hdisj (hP_int i hi)
      (hij ▸ hP_bdry j (not_lt.mp hj)))
  · exact False.elim (Set.disjoint_left.mp hdisj (hP_int j hj)
      (hij.symm ▸ hP_bdry i (not_lt.mp hi)))
  · exact hP_bdry_inj i j (not_lt.mp hi) (not_lt.mp hj) hij

/-- Choice of a unit direction vector $U \in \mathbb{R}^d$, aligned with $\vec{\nu}(P_\ell)$ when
$\ell$ indexes a Neumann boundary node. -/
private lemma exists_unit_dir {d N : ℕ} (hd : 0 < d)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂) (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω) (ℓ : Fin N) :
    ∃ U : EuclideanSpace ℝ (Fin d), ‖U‖ = 1 ∧
      (N_I ≤ (ℓ : ℕ) → P ℓ ∉ Γ₁ → ⟪U, ν (P ℓ)⟫_ℝ = ‖ν (P ℓ)‖ ∧ ν (P ℓ) ≠ 0) := by
  by_cases hℓ : N_I ≤ (ℓ : ℕ) ∧ P ℓ ∉ Γ₁
  · have hmem : P ℓ ∈ Γ₂ := by
      rcases hΓ_cover (hP_bdry ℓ hℓ.1) with h1 | h2
      · exact absurd h1 hℓ.2
      · exact h2
    have hν_ne : ν (P ℓ) ≠ 0 := hν (P ℓ) hmem
    have hν_norm : ‖ν (P ℓ)‖ ≠ 0 := norm_ne_zero_iff.mpr hν_ne
    refine ⟨‖ν (P ℓ)‖⁻¹ • ν (P ℓ), ?_, fun _ _ ↦ ⟨?_, hν_ne⟩⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hν_norm]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hν_norm, one_mul]
  · refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hℓ⟩
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- Complex quadratic extension of $1 + \varepsilon^2 \|W - t U\|^2$ for a unit vector $U$. -/
private def mqPoly {d : ℕ} (ε : ℝ) (W U : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  ((1 + ε ^ 2 * ‖W‖ ^ 2 : ℝ) : ℂ) - ((2 * ε ^ 2 * ⟪W, U⟫_ℝ : ℝ) : ℂ) * z +
    ((ε ^ 2 : ℝ) : ℂ) * z ^ 2

private lemma analyticAt_mqPoly {d : ℕ} (ε : ℝ) (W U : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    AnalyticAt ℂ (mqPoly ε W U) z := by
  unfold mqPoly
  exact ((analyticAt_const (𝕜 := ℂ)).sub (analyticAt_const.mul analyticAt_id)).add
    (analyticAt_const.mul (analyticAt_id.pow 2))

private lemma mqPoly_ofReal {d : ℕ} (ε : ℝ) (W : EuclideanSpace ℝ (Fin d))
    {U : EuclideanSpace ℝ (Fin d)} (hU : ‖U‖ = 1) (t : ℝ) :
    mqPoly ε W U (t : ℂ) = ((1 + ε ^ 2 * ‖W - t • U‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ‖W - t • U‖ ^ 2 = ‖W‖ ^ 2 - 2 * ⟪W, U⟫_ℝ * t + t ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hU,
      one_pow, mul_one]
    ring
  rw [hnorm]
  simp only [mqPoly]
  push_cast
  ring

private lemma mqPoly_re_ofReal {d : ℕ} (ε : ℝ) (W : EuclideanSpace ℝ (Fin d))
    {U : EuclideanSpace ℝ (Fin d)} (hU : ‖U‖ = 1) (t : ℝ) :
    0 < (mqPoly ε W U (t : ℂ)).re := by
  rw [mqPoly_ofReal ε W hU t, Complex.ofReal_re]
  positivity

private lemma mqPoly_imag_line {d : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (W U : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    mqPoly ε W U ((y : ℂ) * Complex.I / (ε : ℂ)) =
      ((1 - y ^ 2 + ε ^ 2 * ‖W‖ ^ 2 : ℝ) : ℂ) -
        ((2 * ε * ⟪W, U⟫_ℝ * y : ℝ) : ℂ) * Complex.I := by
  simp only [mqPoly]
  push_cast
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  field_simp [hεc]
  rw [Complex.I_sq]
  ring

private lemma mqPoly_imag_line_re {d : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (W U : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    (mqPoly ε W U ((y : ℂ) * Complex.I / (ε : ℂ))).re = 1 - y ^ 2 + ε ^ 2 * ‖W‖ ^ 2 := by
  rw [mqPoly_imag_line hε W U y, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Complexified univariate slice of the $j$-th dual center collocation function along
$C(z) = P_\ell + z U$. -/
private def kansaCplx {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d)) (ℓ j : Fin N) (z : ℂ) : ℂ :=
  let W := P j - P ℓ
  let Q := mqPoly ε W U z
  if (j : ℕ) < N_I then
    -((ε ^ 4 : ℝ) : ℂ) *
        (((‖W‖ ^ 2 : ℝ) : ℂ) - ((2 * ⟪W, U⟫_ℝ : ℝ) : ℂ) * z + z ^ 2) *
        Q ^ (-(3 / 2 : ℂ)) +
      ((((d : ℝ) + ⟪W, v (P j)⟫_ℝ : ℝ) : ℂ) - ((⟪U, v (P j)⟫_ℝ : ℝ) : ℂ) * z) *
        ((ε ^ 2 : ℝ) : ℂ) * Q ^ (-(1 / 2 : ℂ))
  else
    ((Γ₁.indicator (fun _ ↦ (1 : ℝ)) (P j) : ℝ) : ℂ) * Q ^ (1 / 2 : ℂ) +
      ((Γ₂.indicator (fun _ ↦ (1 : ℝ)) (P j) * ε ^ 2 : ℝ) : ℂ) *
        (((⟪W, ν (P j)⟫_ℝ : ℝ) : ℂ) - ((⟪U, ν (P j)⟫_ℝ : ℝ) : ℂ) * z) *
        Q ^ (-(1 / 2 : ℂ))

private lemma kansaCplx_ofReal {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    {U : EuclideanSpace ℝ (Fin d)} (hU : ‖U‖ = 1) (ℓ j : Fin N) (t : ℝ) :
    kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j (t : ℂ) =
      ((kansaCenterFun v Γ₁ Γ₂ ν ε N_I P j (P ℓ + t • U) : ℝ) : ℂ) := by
  let W := P j - P ℓ
  have hsub : P j - (P ℓ + t • U) = W - t • U := by simp [W, sub_sub]
  have hinner : ∀ vec : EuclideanSpace ℝ (Fin d),
      ⟪P j - (P ℓ + t • U), vec⟫_ℝ = ⟪W, vec⟫_ℝ - t * ⟪U, vec⟫_ℝ := by
    intro vec
    rw [hsub, inner_sub_left, real_inner_smul_left]
  have hnorm : ‖W - t • U‖ ^ 2 = ‖W‖ ^ 2 - 2 * ⟪W, U⟫_ℝ * t + t ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hU,
      one_pow, mul_one]
    ring
  have hpos : 0 ≤ 1 + ε ^ 2 * ‖W - t • U‖ ^ 2 := by positivity
  have hQ : mqPoly ε W U (t : ℂ) = ((1 + ε ^ 2 * ‖W - t • U‖ ^ 2 : ℝ) : ℂ) :=
    mqPoly_ofReal ε W hU t
  have hcpow_half : (mqPoly ε W U (t : ℂ)) ^ (1 / 2 : ℂ) =
      (((1 + ε ^ 2 * ‖W - t • U‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hQ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hpos]
  have hcpow_mhalf : (mqPoly ε W U (t : ℂ)) ^ (-(1 / 2 : ℂ)) =
      (((1 + ε ^ 2 * ‖W - t • U‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [hQ, show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hpos]
  have hcpow_m3half : (mqPoly ε W U (t : ℂ)) ^ (-(3 / 2 : ℂ)) =
      (((1 + ε ^ 2 * ‖W - t • U‖ ^ 2) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [hQ, show -(3 / 2 : ℂ) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hpos]
  dsimp only [kansaCplx]
  rw [kansaCenterFun_apply]
  by_cases hj : (j : ℕ) < N_I
  · simp only [hj, ↓reduceIte]
    rw [convectionDiffusionOp_mqRBF, hinner (v (P j)), hsub]
    change _ = (((-ε ^ 4 * ‖W - t • U‖ ^ 2 *
        (1 + ε ^ 2 * ‖W - t • U‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
        ((d : ℝ) + (⟪W, v (P j)⟫_ℝ - t * ⟪U, v (P j)⟫_ℝ)) * ε ^ 2 *
          (1 + ε ^ 2 * ‖W - t • U‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)
    rw [hcpow_m3half, hcpow_mhalf, hnorm]
    push_cast
    ring
  · simp only [hj, ↓reduceIte]
    rw [mixedBoundaryOp_mqRBF, hinner (ν (P j)), hsub]
    change _ = (((Γ₁.indicator (fun _ ↦ (1 : ℝ)) (P j) *
        (1 + ε ^ 2 * ‖W - t • U‖ ^ 2) ^ (1 / 2 : ℝ) +
        Γ₂.indicator (fun _ ↦ (1 : ℝ)) (P j) * (⟪W, ν (P j)⟫_ℝ - t * ⟪U, ν (P j)⟫_ℝ) *
          ε ^ 2 * (1 + ε ^ 2 * ‖W - t • U‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)
    rw [hcpow_half, hcpow_mhalf]
    push_cast
    ring

private lemma analyticAt_kansaCplx {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d)) (ℓ j : Fin N) {z : ℂ}
    (hre : 0 < (mqPoly ε (P j - P ℓ) U z).re) :
    AnalyticAt ℂ (kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j) z := by
  have hslit : mqPoly ε (P j - P ℓ) U z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hQ : AnalyticAt ℂ (mqPoly ε (P j - P ℓ) U) z := analyticAt_mqPoly ε (P j - P ℓ) U z
  have hp1 : AnalyticAt ℂ (fun w ↦ (mqPoly ε (P j - P ℓ) U w) ^ (1 / 2 : ℂ)) z :=
    hQ.cpow analyticAt_const hslit
  have hpm1 : AnalyticAt ℂ (fun w ↦ (mqPoly ε (P j - P ℓ) U w) ^ (-(1 / 2 : ℂ))) z :=
    hQ.cpow analyticAt_const hslit
  have hpm3 : AnalyticAt ℂ (fun w ↦ (mqPoly ε (P j - P ℓ) U w) ^ (-(3 / 2 : ℂ))) z :=
    hQ.cpow analyticAt_const hslit
  by_cases hj : (j : ℕ) < N_I
  · have hfn : kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j = fun w ↦
        -((ε ^ 4 : ℝ) : ℂ) *
            (((‖P j - P ℓ‖ ^ 2 : ℝ) : ℂ) - ((2 * ⟪P j - P ℓ, U⟫_ℝ : ℝ) : ℂ) * w + w ^ 2) *
            (mqPoly ε (P j - P ℓ) U w) ^ (-(3 / 2 : ℂ)) +
          ((((d : ℝ) + ⟪P j - P ℓ, v (P j)⟫_ℝ : ℝ) : ℂ) -
            ((⟪U, v (P j)⟫_ℝ : ℝ) : ℂ) * w) *
            ((ε ^ 2 : ℝ) : ℂ) * (mqPoly ε (P j - P ℓ) U w) ^ (-(1 / 2 : ℂ)) := by
      ext w
      simp [kansaCplx, hj]
    rw [hfn]
    have hpoly1 : AnalyticAt ℂ (fun w : ℂ ↦
        -((ε ^ 4 : ℝ) : ℂ) *
          (((‖P j - P ℓ‖ ^ 2 : ℝ) : ℂ) - ((2 * ⟪P j - P ℓ, U⟫_ℝ : ℝ) : ℂ) * w + w ^ 2)) z :=
      analyticAt_const.mul
        ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).add (analyticAt_id.pow 2))
    have hpoly2 : AnalyticAt ℂ (fun w : ℂ ↦
        ((((d : ℝ) + ⟪P j - P ℓ, v (P j)⟫_ℝ : ℝ) : ℂ) -
          ((⟪U, v (P j)⟫_ℝ : ℝ) : ℂ) * w) * ((ε ^ 2 : ℝ) : ℂ)) z :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul analyticAt_const
    exact (hpoly1.mul hpm3).add (hpoly2.mul hpm1)
  · have hfn : kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j = fun w ↦
        ((Γ₁.indicator (fun _ ↦ (1 : ℝ)) (P j) : ℝ) : ℂ) *
            (mqPoly ε (P j - P ℓ) U w) ^ (1 / 2 : ℂ) +
          ((Γ₂.indicator (fun _ ↦ (1 : ℝ)) (P j) * ε ^ 2 : ℝ) : ℂ) *
            (((⟪P j - P ℓ, ν (P j)⟫_ℝ : ℝ) : ℂ) - ((⟪U, ν (P j)⟫_ℝ : ℝ) : ℂ) * w) *
            (mqPoly ε (P j - P ℓ) U w) ^ (-(1 / 2 : ℂ)) := by
      ext w
      simp [kansaCplx, hj]
    rw [hfn]
    have hpoly : AnalyticAt ℂ (fun w : ℂ ↦
        ((Γ₂.indicator (fun _ ↦ (1 : ℝ)) (P j) * ε ^ 2 : ℝ) : ℂ) *
          (((⟪P j - P ℓ, ν (P j)⟫_ℝ : ℝ) : ℂ) - ((⟪U, ν (P j)⟫_ℝ : ℝ) : ℂ) * w)) z :=
      analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    exact (analyticAt_const.mul hp1).add (hpoly.mul hpm1)

private lemma absurd_tendsto_nhds_of_le_mul_rpow {g : ℝ → ℂ} {L : ℂ} {c : ℝ} (hc : 0 < c)
    (hg_lim : Tendsto g (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝 L))
    (hg_lb : ∀ y ∈ Set.Ioo (1 / 2 : ℝ) 1, c * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ‖g y‖) :
    False := by
  have : (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1).NeBot :=
    right_nhdsWithin_Ioo_neBot (by norm_num)
  have hcont : Tendsto (fun y : ℝ ↦ 1 - y ^ 2) (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ 1 - y ^ 2) (𝓝 (1 : ℝ)) (𝓝 (1 - (1 : ℝ) ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt
    rw [one_pow, sub_self] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hgt : Tendsto (fun y : ℝ ↦ 1 - y ^ 2) (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, eventually_mem_nhdsWithin.mono fun y hy ↦ by
      change 0 < 1 - y ^ 2
      nlinarith [hy.1, hy.2]⟩
  have hrpow : Tendsto (fun y : ℝ ↦ (1 - y ^ 2) ^ (-(1 / 2 : ℝ)))
      (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp hgt
  have hnorm_top : Tendsto (fun y : ℝ ↦ ‖g y‖) (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) atTop :=
    tendsto_atTop_mono' _ (eventually_mem_nhdsWithin.mono hg_lb) (hrpow.const_mul_atTop hc)
  have hnorm_nhds : Tendsto (fun y : ℝ ↦ ‖g y‖) (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝 ‖L‖) :=
    hg_lim.norm
  exact not_tendsto_nhds_of_tendsto_atTop hnorm_top ‖L‖ hnorm_nhds

private lemma kansaCplx_self_interior_norm_lb {d N : ℕ} (hd : 0 < d)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d)) {ℓ : Fin N} (hℓ : (ℓ : ℕ) < N_I)
    {y : ℝ} (hy : y ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ε ^ 2 * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      ‖kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ ((y : ℂ) * Complex.I / (ε : ℂ))‖ := by
  have hy_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hQ : mqPoly ε (P ℓ - P ℓ) U ((y : ℂ) * Complex.I / (ε : ℂ)) = ((1 - y ^ 2 : ℝ) : ℂ) := by
    rw [sub_self, mqPoly_imag_line hε.ne' 0 U y]
    simp
  have hz2 : (((y : ℂ) * Complex.I / (ε : ℂ)) ^ 2) = -((y ^ 2 / ε ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    field_simp [hεc]
    rw [Complex.I_sq]
    ring
  have hcpow_mhalf : (((1 - y ^ 2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) =
      (((1 - y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      Complex.ofReal_cpow hy_pos.le]
  have hcpow_m3half : (((1 - y ^ 2 : ℝ) : ℂ) ^ (-(3 / 2 : ℂ))) =
      (((1 - y ^ 2) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(3 / 2 : ℂ) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      Complex.ofReal_cpow hy_pos.le]
  have hval : kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ ((y : ℂ) * Complex.I / (ε : ℂ)) =
      ((ε ^ 2 * y ^ 2 * (1 - y ^ 2) ^ (-(3 / 2 : ℝ)) +
          (d : ℝ) * ε ^ 2 * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) -
        ((⟪U, v (P ℓ)⟫_ℝ * ε * y * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I := by
    dsimp only [kansaCplx]
    simp only [hℓ, ↓reduceIte]
    rw [hQ, hcpow_mhalf, hcpow_m3half, hz2]
    simp only [sub_self, norm_zero, inner_zero_left]
    push_cast
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    field_simp [hεc]
    ring
  have hre : (kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ ((y : ℂ) * Complex.I / (ε : ℂ))).re =
      ε ^ 2 * y ^ 2 * (1 - y ^ 2) ^ (-(3 / 2 : ℝ)) +
        (d : ℝ) * ε ^ 2 * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [hval, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrpow_nonneg : 0 ≤ (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy_pos.le _
  have h1 : ε ^ 2 * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      (d : ℝ) * ε ^ 2 * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have hmul : 0 ≤ ε ^ 2 * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) := mul_nonneg (sq_nonneg ε) hrpow_nonneg
    nlinarith
  have hterm1 : 0 ≤ ε ^ 2 * y ^ 2 * (1 - y ^ 2) ^ (-(3 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg y)) (Real.rpow_nonneg hy_pos.le _)
  have hre_lb : ε ^ 2 * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      (kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ ((y : ℂ) * Complex.I / (ε : ℂ))).re := by
    rw [hre]
    linarith
  exact le_trans hre_lb (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))

private lemma kansaCplx_self_neumann_norm_lb {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_disj : Disjoint Γ₁ Γ₂)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    {U : EuclideanSpace ℝ (Fin d)} {ℓ : Fin N}
    (hℓ : N_I ≤ (ℓ : ℕ)) (hPℓ : P ℓ ∈ Γ₂)
    (hU_nu : ⟪U, ν (P ℓ)⟫_ℝ = ‖ν (P ℓ)‖)
    {y : ℝ} (hy : y ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (1 / 2 : ℝ) * ε * ‖ν (P ℓ)‖ * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      ‖kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ ((y : ℂ) * Complex.I / (ε : ℂ))‖ := by
  have hy_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hnot1 : P ℓ ∉ Γ₁ := Disjoint.notMem_of_mem_right hΓ_disj hPℓ
  have hQ : mqPoly ε (P ℓ - P ℓ) U ((y : ℂ) * Complex.I / (ε : ℂ)) = ((1 - y ^ 2 : ℝ) : ℂ) := by
    rw [sub_self, mqPoly_imag_line hε.ne' 0 U y]
    simp
  have hcpow_mhalf : (((1 - y ^ 2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) =
      (((1 - y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      Complex.ofReal_cpow hy_pos.le]
  have hval : kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ ((y : ℂ) * Complex.I / (ε : ℂ)) =
      -((ε * ‖ν (P ℓ)‖ * y * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I := by
    dsimp only [kansaCplx]
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hℓ)]
    rw [hQ, hcpow_mhalf]
    simp only [sub_self, inner_zero_left, hU_nu, hnot1, Set.indicator_of_notMem,
      not_false_eq_true, hPℓ, Set.indicator_of_mem]
    push_cast
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    field_simp [hεc]
    ring
  have hy_nonneg : 0 ≤ y := by linarith [hy.1]
  rw [hval, neg_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hy_half : (1 / 2 : ℝ) ≤ y := hy.1.le
  have hcoef : 0 ≤ ε * ‖ν (P ℓ)‖ * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

private lemma deriv_kansaCplx_self_dirichlet {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_disj : Disjoint Γ₁ Γ₂)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d)) {ℓ : Fin N}
    (hℓ : N_I ≤ (ℓ : ℕ)) (hPℓ : P ℓ ∈ Γ₁)
    {y : ℝ} (hy : y ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (1 / 2 : ℝ) * ε * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      ‖deriv (kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ) ((y : ℂ) * Complex.I / (ε : ℂ))‖ := by
  have hy_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hnot2 : P ℓ ∉ Γ₂ := Disjoint.notMem_of_mem_left hΓ_disj hPℓ
  have hfn : kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ =
      fun w ↦ (1 + ((ε ^ 2 : ℝ) : ℂ) * w ^ 2) ^ (1 / 2 : ℂ) := by
    ext w
    dsimp only [kansaCplx, mqPoly]
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hℓ)]
    rw [sub_self, norm_zero, inner_zero_left, inner_zero_left,
      Set.indicator_of_mem hPℓ, Set.indicator_of_notMem hnot2]
    simp
  let z : ℂ := (y : ℂ) * Complex.I / (ε : ℂ)
  have hbase_val : 1 + ((ε ^ 2 : ℝ) : ℂ) * z ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) := by
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    dsimp only [z]
    push_cast
    field_simp [hεc]
    rw [Complex.I_sq]
    ring
  have hslit : 1 + ((ε ^ 2 : ℝ) : ℂ) * z ^ 2 ∈ Complex.slitPlane := by
    rw [hbase_val]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hy_pos))
  have hbase_deriv : HasDerivAt (fun w : ℂ ↦ 1 + ((ε ^ 2 : ℝ) : ℂ) * w ^ 2)
      (2 * ((ε ^ 2 : ℝ) : ℂ) * z) z := by
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z)
    convert (hpow.const_mul ((ε ^ 2 : ℝ) : ℂ)).const_add 1 using 1
    ring
  have hderiv : HasDerivAt (kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ)
      ((1 / 2 : ℂ) * (1 + ((ε ^ 2 : ℝ) : ℂ) * z ^ 2) ^ ((1 / 2 : ℂ) - 1) *
        (2 * ((ε ^ 2 : ℝ) : ℂ) * z)) z := by
    rw [hfn]
    exact hbase_deriv.cpow_const hslit
  have hcpow_mhalf : (((1 - y ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1)) =
      (((1 - y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      Complex.ofReal_cpow hy_pos.le]
  have hdval : deriv (kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ) z =
      ((ε * y * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I := by
    rw [hderiv.deriv, hbase_val, hcpow_mhalf]
    dsimp only [z]
    push_cast
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    field_simp [hεc]
  change _ ≤ ‖deriv (kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ ℓ) z‖
  have hy_nonneg : 0 ≤ y := by linarith [hy.1]
  rw [hdval, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hy_half : (1 / 2 : ℝ) ≤ y := hy.1.le
  have hcoef : 0 ≤ ε * (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

/-- Linear independence over $\mathbb{R}$ of the dual center collocation functions
`kansaCenterFun v Γ₁ Γ₂ ν ε N_I P` in $\mathbb{R}^{\mathbb{R}^d}$ when $d > 0$, $\varepsilon > 0$,
$\partial\Omega \subseteq \Gamma_1 \cup \Gamma_2$ with $\Gamma_1 \cap \Gamma_2 = \emptyset$,
$\vec{\nu}(Q) \neq 0$ on $\Gamma_2$, and the interior and boundary collocation nodes are separately
pairwise distinct. -/
theorem linearIndependent_kansaCenterFun {d N : ℕ} (hd : 0 < d)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    LinearIndependent ℝ (kansaCenterFun v Γ₁ Γ₂ ν ε N_I P) := by
  have hP_inj : Function.Injective P :=
    injective_of_internal_boundary_collocation N_I hΩ hP_int hP_int_inj hP_bdry hP_bdry_inj
  rw [Fintype.linearIndependent_iff]
  intro α hα ℓ
  by_contra hαℓ
  obtain ⟨U, hU_norm, hU_nu⟩ := exists_unit_dir hd ν N_I P hΓ_cover hν hP_bdry ℓ
  let fC : Fin N → ℂ → ℂ := fun j ↦ kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j
  let FC : ℂ → ℂ := fun z ↦ ∑ j : Fin N, (α j : ℂ) * fC j z
  let dom : Set ℂ := {z : ℂ | ∀ j : Fin N, 0 < (mqPoly ε (P j - P ℓ) U z).re}
  let V : Set ℂ := connectedComponentIn dom 0
  have hdom_open : IsOpen dom := by
    have hdom_eq : dom = ⋂ j : Fin N, {z : ℂ | 0 < (mqPoly ε (P j - P ℓ) U z).re} := by
      ext z
      simp [dom]
    rw [hdom_eq]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    have hcont : Continuous (fun z : ℂ ↦ (mqPoly ε (P j - P ℓ) U z).re) :=
      continuous_iff_continuousAt.mpr fun z ↦
        Complex.continuous_re.continuousAt.comp (analyticAt_mqPoly ε (P j - P ℓ) U z).continuousAt
    exact isOpen_lt continuous_const hcont
  have h0_dom : (0 : ℂ) ∈ dom := fun j ↦ by
    simpa using mqPoly_re_ofReal ε (P j - P ℓ) hU_norm 0
  have hV_open : IsOpen V := hdom_open.connectedComponentIn
  have hV_pre : IsPreconnected V := isPreconnected_connectedComponentIn
  have h0_V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0_dom
  have hV_sub : V ⊆ dom := connectedComponentIn_subset dom 0
  let γ : ℝ → ℂ := fun y ↦ (y : ℂ) * Complex.I / (ε : ℂ)
  have hγ_cont : Continuous γ :=
    ((Complex.continuous_ofReal.mul continuous_const).div_const (ε : ℂ))
  have hγ_sub : γ '' Set.Ioo (-1 : ℝ) 1 ⊆ V := by
    refine (isPreconnected_Ioo.image γ hγ_cont.continuousOn).subset_connectedComponentIn ?_ ?_
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp [γ]
    · rintro _ ⟨y, hy, rfl⟩ j
      rw [mqPoly_imag_line_re hε.ne']
      have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hsq : 0 ≤ ε ^ 2 * ‖P j - P ℓ‖ ^ 2 := by positivity
      linarith
  have hFC_an : AnalyticOnNhd ℂ FC V := by
    intro z hz
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      analyticAt_const.mul (analyticAt_kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j (hV_sub hz j))
  have hFC_real : ∀ t : ℝ, FC (t : ℂ) = 0 := by
    intro t
    have ht := congrFun hα (P ℓ + t • U)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
    have hsum : FC (t : ℂ) = ((∑ j : Fin N, α j * kansaCenterFun v Γ₁ Γ₂ ν ε N_I P j
        (P ℓ + t • U) : ℝ) : ℂ) := by
      dsimp only [FC, fC]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [kansaCplx_ofReal v Γ₁ Γ₂ ν ε N_I P hU_norm ℓ j t]
    rw [hsum, ht, Complex.ofReal_zero]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), FC z = 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa [one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    exact hlim.frequently (Eventually.of_forall fun n : ℕ ↦ hFC_real ((n : ℝ) + 1)⁻¹).frequently
  have hFC_zero : Set.EqOn FC 0 V :=
    hFC_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hV_pre h0_V hfreq
  let z₀ : ℂ := Complex.I / (ε : ℂ)
  have hγ_lim : Tendsto γ (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝 z₀) := by
    simpa [γ, z₀] using
      (hγ_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hne_an : ∀ j ∈ Finset.univ.erase ℓ, AnalyticAt ℂ (fC j) z₀ := by
    intro j hj
    have hj_ne : j ≠ ℓ := Finset.ne_of_mem_erase hj
    have hP_ne : P j - P ℓ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hj_ne (hP_inj h))
    have hre : 0 < (mqPoly ε (P j - P ℓ) U z₀).re := by
      have hz0_eq : z₀ = ((1 : ℝ) : ℂ) * Complex.I / (ε : ℂ) := by simp [z₀]
      rw [hz0_eq, mqPoly_imag_line_re hε.ne']
      norm_num
      exact mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos (norm_pos_iff.mpr hP_ne))
    exact analyticAt_kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j hre
  have hγ_mem_V : ∀ y ∈ Set.Ioo (1 / 2 : ℝ) 1, γ y ∈ V :=
    fun y hy ↦ hγ_sub ⟨y, ⟨by linarith [hy.1], hy.2⟩, rfl⟩
  by_cases hℓ_int : (ℓ : ℕ) < N_I
  · have hlim : Tendsto (fun y : ℝ ↦ (α ℓ : ℂ) * fC ℓ (γ y))
        (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1)
        (𝓝 (-∑ j ∈ Finset.univ.erase ℓ, (α j : ℂ) * fC j z₀)) := by
      have hcongr : (fun y : ℝ ↦ (α ℓ : ℂ) * fC ℓ (γ y)) =ᶠ[𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1]
          fun y ↦ -∑ j ∈ Finset.univ.erase ℓ, (α j : ℂ) * fC j (γ y) := by
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        have hsum0 : FC (γ y) = 0 := hFC_zero (hγ_mem_V y hy)
        have hFC_split : FC (γ y) = (α ℓ : ℂ) * fC ℓ (γ y) +
            ∑ j ∈ Finset.univ.erase ℓ, (α j : ℂ) * fC j (γ y) :=
          (Finset.add_sum_erase Finset.univ (fun j ↦ (α j : ℂ) * fC j (γ y))
            (Finset.mem_univ ℓ)).symm
        rw [hFC_split] at hsum0
        exact eq_neg_of_add_eq_zero_left hsum0
      refine Tendsto.congr' hcongr.symm ?_
      refine Tendsto.neg (tendsto_finsetSum _ fun j hj ↦ ?_)
      exact tendsto_const_nhds.mul ((hne_an j hj).continuousAt.tendsto.comp hγ_lim)
    refine absurd_tendsto_nhds_of_le_mul_rpow
      (mul_pos (abs_pos.mpr hαℓ) (sq_pos_of_pos hε)) hlim fun y hy ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (kansaCplx_self_interior_norm_lb hd v Γ₁ Γ₂ ν hε N_I P U hℓ_int hy) (abs_nonneg _)
  · have hℓ_bdry : N_I ≤ (ℓ : ℕ) := not_lt.mp hℓ_int
    by_cases hPℓ_dir : P ℓ ∈ Γ₁
    · have hlim : Tendsto (fun y : ℝ ↦ (α ℓ : ℂ) * deriv (fC ℓ) (γ y))
          (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1)
          (𝓝 (-∑ j ∈ Finset.univ.erase ℓ, (α j : ℂ) * deriv (fC j) z₀)) := by
        have hcongr : (fun y : ℝ ↦ (α ℓ : ℂ) * deriv (fC ℓ) (γ y)) =ᶠ[𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1]
            fun y ↦ -∑ j ∈ Finset.univ.erase ℓ, (α j : ℂ) * deriv (fC j) (γ y) := by
          filter_upwards [eventually_mem_nhdsWithin] with y hy
          have hmemV : γ y ∈ V := hγ_mem_V y hy
          have hFC_nhds : FC =ᶠ[𝓝 (γ y)] 0 := by
            filter_upwards [hV_open.mem_nhds hmemV] with w hw
            exact hFC_zero hw
          have hd0 : deriv FC (γ y) = 0 := by rw [hFC_nhds.deriv_eq]; simp
          have hdiff : ∀ j : Fin N, DifferentiableAt ℂ (fun w ↦ (α j : ℂ) * fC j w) (γ y) :=
            fun j ↦ ((analyticAt_kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j
              (hV_sub hmemV j)).differentiableAt).const_mul _
          have hdsum : deriv FC (γ y) = ∑ j : Fin N, (α j : ℂ) * deriv (fC j) (γ y) := by
            change deriv (fun w ↦ ∑ j : Fin N, (α j : ℂ) * fC j w) (γ y) = _
            rw [deriv_fun_sum fun j _ ↦ hdiff j]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact deriv_const_mul (α j : ℂ)
              (analyticAt_kansaCplx v Γ₁ Γ₂ ν ε N_I P U ℓ j (hV_sub hmemV j)).differentiableAt
          rw [hdsum] at hd0
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun j ↦ (α j : ℂ) * deriv (fC j) (γ y)) (Finset.mem_univ ℓ)
          rw [← hsplit] at hd0
          exact eq_neg_of_add_eq_zero_left hd0
        refine Tendsto.congr' hcongr.symm ?_
        refine Tendsto.neg (tendsto_finsetSum _ fun j hj ↦ ?_)
        exact tendsto_const_nhds.mul ((hne_an j hj).deriv.continuousAt.tendsto.comp hγ_lim)
      refine absurd_tendsto_nhds_of_le_mul_rpow
        (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (abs_pos.mpr hαℓ)) hε) hlim
        fun y hy ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      have hlb := mul_le_mul_of_nonneg_left
        (deriv_kansaCplx_self_dirichlet v hΓ_disj ν hε N_I P U hℓ_bdry hPℓ_dir hy)
        (abs_nonneg (α ℓ))
      linarith
    · have hPℓ_neu : P ℓ ∈ Γ₂ := by
        rcases hΓ_cover (hP_bdry ℓ hℓ_bdry) with h1 | h2
        · exact absurd h1 hPℓ_dir
        · exact h2
      obtain ⟨hU_inner, _⟩ := hU_nu hℓ_bdry hPℓ_dir
      have hlim : Tendsto (fun y : ℝ ↦ (α ℓ : ℂ) * fC ℓ (γ y))
          (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1)
          (𝓝 (-∑ j ∈ Finset.univ.erase ℓ, (α j : ℂ) * fC j z₀)) := by
        have hcongr : (fun y : ℝ ↦ (α ℓ : ℂ) * fC ℓ (γ y)) =ᶠ[𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1]
            fun y ↦ -∑ j ∈ Finset.univ.erase ℓ, (α j : ℂ) * fC j (γ y) := by
          filter_upwards [eventually_mem_nhdsWithin] with y hy
          have hsum0 : FC (γ y) = 0 := hFC_zero (hγ_mem_V y hy)
          have hFC_split : FC (γ y) = (α ℓ : ℂ) * fC ℓ (γ y) +
              ∑ j ∈ Finset.univ.erase ℓ, (α j : ℂ) * fC j (γ y) :=
            (Finset.add_sum_erase Finset.univ (fun j ↦ (α j : ℂ) * fC j (γ y))
              (Finset.mem_univ ℓ)).symm
          rw [hFC_split] at hsum0
          exact eq_neg_of_add_eq_zero_left hsum0
        refine Tendsto.congr' hcongr.symm ?_
        refine Tendsto.neg (tendsto_finsetSum _ fun j hj ↦ ?_)
        exact tendsto_const_nhds.mul ((hne_an j hj).continuousAt.tendsto.comp hγ_lim)
      have hν_pos : 0 < ‖ν (P ℓ)‖ := norm_pos_iff.mpr (hν (P ℓ) hPℓ_neu)
      refine absurd_tendsto_nhds_of_le_mul_rpow
        (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (abs_pos.mpr hαℓ)) hε) hν_pos)
        hlim fun y hy ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      have hlb := mul_le_mul_of_nonneg_left
        (kansaCplx_self_neumann_norm_lb v hΓ_disj ν hε N_I P hℓ_bdry hPℓ_neu hU_inner hy)
        (abs_nonneg (α ℓ))
      linarith

end LinearIndependence

/-! ### Almost Sure Nonsingularity and Unisolvence of MQ Kansa Collocation -/

section Unisolvence

/-- Under the collocation node and boundary assumptions, the Lebesgue measure of the set of center
tuples $C \in (\mathbb{R}^d)^N$ for which $\det K_N(C) = 0$ is zero. -/
theorem volume_det_kansaMatrix_eq_zero {d N : ℕ} (hd : 0 < d)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    (volume : Measure (Fin N → EuclideanSpace ℝ (Fin d)))
      {C | (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det = 0} = 0 := by
  simp_rw [det_kansaMatrix_eq_det_interpolationMatrix]
  exact volume_det_interpolationMatrix_eq_zero_univ
    (analyticOnNhd_kansaCenterFun v Γ₁ Γ₂ ν ε N_I P)
    (linearIndependent_kansaCenterFun hd v ν hε N_I hΩ hΓ_disj hΓ_cover hν hP_int hP_int_inj
      hP_bdry hP_bdry_inj)

/-- The Lebesgue measure of the set of center tuples $C \in (\mathbb{R}^d)^N$ for which
$\det K_N(C)$ fails to be a unit in $\mathbb{R}$ is zero. -/
theorem volume_not_isUnit_det_kansaMatrix_eq_zero {d N : ℕ} (hd : 0 < d)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    (volume : Measure (Fin N → EuclideanSpace ℝ (Fin d)))
      {C | ¬ IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det} = 0 := by
  simp only [isUnit_iff_ne_zero, not_not]
  exact volume_det_kansaMatrix_eq_zero hd v ν hε N_I hΩ hΓ_disj hΓ_cover hν hP_int hP_int_inj
    hP_bdry hP_bdry_inj

/-- For any measure $\mu$ on $(\mathbb{R}^d)^N$ absolutely continuous with respect to Lebesgue
measure, the MultiQuadric Kansa collocation matrix $K_N(C)$ is $\mu$-almost surely nonsingular. -/
theorem ae_isUnit_det_kansaMatrix_of_absolutelyContinuous {d N : ℕ} (hd : 0 < d)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂)
    {μ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume) :
    ∀ᵐ C ∂μ, IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det :=
  ae_iff.mpr (hμ (volume_not_isUnit_det_kansaMatrix_eq_zero hd v ν hε N_I hΩ hΓ_disj hΓ_cover hν
    hP_int hP_int_inj hP_bdry hP_bdry_inj))

/-- Almost sure nonsingularity of the MultiQuadric Kansa collocation matrix when the random center
vector $X$ has a probability density function with respect to Lebesgue measure on
$(\mathbb{R}^d)^N$. -/
theorem ae_isUnit_det_kansaMatrix_of_hasPDF {d N : ℕ} (hd : 0 < d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ℙ : Measure Ω₀)
    (X : Ω₀ → (Fin N → EuclideanSpace ℝ (Fin d))) [HasPDF X ℙ]
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P (X ω)).det :=
  ae_of_ae_map (HasPDF.aemeasurable X ℙ volume)
    (ae_isUnit_det_kansaMatrix_of_absolutelyContinuous hd v ν hε N_I hΩ hΓ_disj hΓ_cover hν
      hP_int hP_int_inj hP_bdry hP_bdry_inj HasPDF.absolutelyContinuous)

/-- Almost sure nonsingularity of the MultiQuadric Kansa collocation matrix when the law of the
random center vector $X$ is given by an explicit integrable density
$\sigma \in L^1(\mathbb{R}^{dN})$ with respect to Lebesgue measure. -/
theorem ae_isUnit_det_kansaMatrix_of_density {d N : ℕ} (hd : 0 < d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ℙ : Measure Ω₀)
    {X : Ω₀ → (Fin N → EuclideanSpace ℝ (Fin d))} (hX : AEMeasurable X ℙ)
    {σ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} (hσ : Integrable σ volume)
    (hlaw : Measure.map X ℙ = volume.withDensity fun C ↦ ENNReal.ofReal (σ C))
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P (X ω)).det := by
  have hpdf : HasPDF X ℙ :=
    hasPDF_of_map_eq_withDensity hX _ hσ.aemeasurable.ennreal_ofReal hlaw
  exact ae_isUnit_det_kansaMatrix_of_hasPDF hd ℙ X v ν hε N_I hΩ hΓ_disj hΓ_cover hν hP_int
    hP_int_inj hP_bdry hP_bdry_inj

/-- Specialization of almost sure nonsingularity to an exact boundary partition
$\partial\Omega = \Gamma_1 \cup \Gamma_2$ and unit normal vector field $\|\vec{\nu}(Q)\| = 1$ on
$\Gamma_2$. -/
theorem ae_isUnit_det_kansaMatrix_of_unitNormal {d N : ℕ} (hd : 0 < d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ℙ : Measure Ω₀)
    (X : Ω₀ → (Fin N → EuclideanSpace ℝ (Fin d))) [HasPDF X ℙ]
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_eq : frontier Ω = Γ₁ ∪ Γ₂)
    (hν_unit : ∀ Q ∈ Γ₂, ‖ν Q‖ = 1)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P (X ω)).det :=
  ae_isUnit_det_kansaMatrix_of_hasPDF hd ℙ X v ν hε N_I hΩ hΓ_disj hΓ_eq.subset
    (fun Q hQ ↦ norm_ne_zero_iff.mp (by rw [hν_unit Q hQ]; exact one_ne_zero))
    hP_int hP_int_inj hP_bdry hP_bdry_inj

/-- Almost sure unique solvability (unisolvence) of the MultiQuadric Kansa collocation system for
any random center vector $X$ having a probability density function with respect to Lebesgue measure.
-/
theorem ae_existsUnique_collocation_of_hasPDF {d N : ℕ} (hd : 0 < d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ℙ : Measure Ω₀)
    (X : Ω₀ → (Fin N → EuclideanSpace ℝ (Fin d))) [HasPDF X ℙ]
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    ∀ᵐ ω ∂ℙ, ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ, ∃! a : Fin N → ℝ,
      (∀ i : Fin N, (i : ℕ) < N_I →
        convectionDiffusionOp v (mqTrialFun ε (X ω) a) (P i) = f (P i)) ∧
      (∀ k : Fin N, N_I ≤ (k : ℕ) →
        mixedBoundaryOp Γ₁ Γ₂ ν (mqTrialFun ε (X ω) a) (P k) = g (P k)) :=
  (ae_isUnit_det_kansaMatrix_of_hasPDF hd ℙ X v ν hε N_I hΩ hΓ_disj hΓ_cover hν hP_int hP_int_inj
    hP_bdry hP_bdry_inj).mono fun _ hω f g ↦
    existsUnique_collocation_of_isUnit_det_kansaMatrix hω f g

/-- Almost sure unique solvability (unisolvence) of the MultiQuadric Kansa collocation system for
a random center vector $X$ whose law has an explicit density $\sigma \in L^1(\mathbb{R}^{dN})$ with
respect to Lebesgue measure. -/
theorem ae_existsUnique_collocation_of_density {d N : ℕ} (hd : 0 < d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ℙ : Measure Ω₀)
    {X : Ω₀ → (Fin N → EuclideanSpace ℝ (Fin d))} (hX : AEMeasurable X ℙ)
    {σ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} (hσ : Integrable σ volume)
    (hlaw : Measure.map X ℙ = volume.withDensity fun C ↦ ENNReal.ofReal (σ C))
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    ∀ᵐ ω ∂ℙ, ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ, ∃! a : Fin N → ℝ,
      (∀ i : Fin N, (i : ℕ) < N_I →
        convectionDiffusionOp v (mqTrialFun ε (X ω) a) (P i) = f (P i)) ∧
      (∀ k : Fin N, N_I ≤ (k : ℕ) →
        mixedBoundaryOp Γ₁ Γ₂ ν (mqTrialFun ε (X ω) a) (P k) = g (P k)) :=
  (ae_isUnit_det_kansaMatrix_of_density hd ℙ hX hσ hlaw v ν hε N_I hΩ hΓ_disj hΓ_cover hν hP_int
    hP_int_inj hP_bdry hP_bdry_inj).mono fun _ hω f g ↦
    existsUnique_collocation_of_isUnit_det_kansaMatrix hω f g

end Unisolvence

/-! ### Independent Centers vs. Non-Product Correlated Densities -/

section Distributions

private lemma measure_pi_absolutelyContinuous {α : Type*} [MeasurableSpace α] :
    ∀ {N : ℕ} {μ ν : Fin N → Measure α} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
      (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
      rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, μ, ν, _, _, h => by
      let μ' : Fin n → Measure α := fun j ↦ μ j.succ
      let ν' : Fin n → Measure α := fun j ↦ ν j.succ
      have ih : Measure.pi μ' ≪ Measure.pi ν' :=
        measure_pi_absolutelyContinuous fun j ↦ h j.succ
      have hprod : (μ 0).prod (Measure.pi μ') ≪ (ν 0).prod (Measure.pi ν') :=
        (h 0).prod ih
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have hmpμ : (Measure.pi μ).map e = (μ 0).prod (Measure.pi μ') := by
        have hmap := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).map_eq
        simp only [Fin.succAbove_zero] at hmap
        exact hmap
      have hmpν : (Measure.pi ν).map e = (ν 0).prod (Measure.pi ν') := by
        have hmap := (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).map_eq
        simp only [Fin.succAbove_zero] at hmap
        exact hmap
      refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
      have hes : MeasurableSet (e.symm ⁻¹' s) := hs.preimage e.symm.measurable
      have hpre : e ⁻¹' (e.symm ⁻¹' s) = s := by ext x; simp
      have hν_eq : ((Measure.pi ν).map e) (e.symm ⁻¹' s) = 0 := by
        rw [Measure.map_apply e.measurable hes, hpre, hνs]
      rw [hmpν] at hν_eq
      have hμ_eq : ((Measure.pi μ).map e) (e.symm ⁻¹' s) = 0 := by
        rw [hmpμ]
        exact hprod hν_eq
      rwa [Measure.map_apply e.measurable hes, hpre] at hμ_eq

/-- If $C_1, \dots, C_N$ are mutually independent random vectors in $\mathbb{R}^d$, each admitting
a probability density function with respect to Lebesgue measure on $\mathbb{R}^d$, then the joint
random center vector $\omega \mapsto (C_1(\omega), \dots, C_N(\omega))$ admits a probability density
function with respect to Lebesgue measure on $(\mathbb{R}^d)^N$. -/
theorem hasPDF_pi_of_iIndepFun {Ω₀ : Type*} [MeasurableSpace Ω₀] (ℙ : Measure Ω₀)
    [IsProbabilityMeasure ℙ] {d N : ℕ} {C : Fin N → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hC_indep : ProbabilityTheory.iIndepFun C ℙ) (hC_pdf : ∀ j, HasPDF (C j) ℙ volume) :
    HasPDF (fun ω j ↦ C j ω) ℙ volume := by
  have hC_meas : ∀ j, AEMeasurable (C j) ℙ := fun j ↦ HasPDF.aemeasurable (C j) ℙ volume
  have hX_meas : AEMeasurable (fun ω j ↦ C j ω) ℙ := aemeasurable_pi_iff.mpr hC_meas
  have hfin_map : ∀ j, IsFiniteMeasure (Measure.map (C j) ℙ) :=
    fun j ↦ Measure.isFiniteMeasure_map ℙ (C j)
  have hac : Measure.map (fun ω j ↦ C j ω) ℙ ≪ volume := by
    rw [hC_indep.map_fun_eq_pi_map hC_meas, MeasureTheory.volume_pi]
    exact measure_pi_absolutelyContinuous fun j ↦ HasPDF.absolutelyContinuous
  exact (hasPDF_iff_of_aemeasurable hX_meas).mpr ⟨inferInstance, hac⟩

/-- Specialization of almost sure nonsingularity to mutually independent (and in particular i.i.d.)
continuous random centers $C_1, \dots, C_N$ in $\mathbb{R}^d$. -/
theorem ae_isUnit_det_kansaMatrix_of_iIndepFun {Ω₀ : Type*} [MeasurableSpace Ω₀] (ℙ : Measure Ω₀)
    [IsProbabilityMeasure ℙ] {d N : ℕ} (hd : 0 < d)
    {C : Fin N → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hC_indep : ProbabilityTheory.iIndepFun C ℙ) (hC_pdf : ∀ j, HasPDF (C j) ℙ volume)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P (fun j ↦ C j ω)).det := by
  have hpdf : HasPDF (fun ω j ↦ C j ω) ℙ volume :=
    hasPDF_pi_of_iIndepFun ℙ hC_indep hC_pdf
  exact ae_isUnit_det_kansaMatrix_of_hasPDF hd ℙ (fun ω j ↦ C j ω) v ν hε N_I hΩ hΓ_disj
    hΓ_cover hν hP_int hP_int_inj hP_bdry hP_bdry_inj

/-- Correlated continuous two-center law witness: `correlatedTwoBoxMeasure d` is a genuine
probability measure with $L^1$ joint density `correlatedTwoBoxDensity d`, whose coordinates are
neither independent nor almost everywhere representable as a product density
$\sigma_0(C_0)\sigma_1(C_1)$, yet for which the two-center MultiQuadric Kansa matrix is almost
surely nonsingular. -/
theorem correlatedTwoBox_unisolvence_and_nonProduct {d : ℕ} (hd : 0 < d)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) (N_I : ℕ) {P : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin 2, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin 2, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin 2, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin 2, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    IsProbabilityMeasure (correlatedTwoBoxMeasure d) ∧
      Integrable (correlatedTwoBoxDensity d) volume ∧
      ¬ ProbabilityTheory.IndepFun (fun C : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ C 0)
          (fun C ↦ C 1) (correlatedTwoBoxMeasure d) ∧
      (¬ ∃ σ₀ σ₁ : EuclideanSpace ℝ (Fin d) → ℝ,
        correlatedTwoBoxDensity d =ᵐ[volume] fun C ↦ σ₀ (C 0) * σ₁ (C 1)) ∧
      ∀ᵐ C ∂(correlatedTwoBoxMeasure d), IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det :=
  ⟨isProbabilityMeasure_correlatedTwoBoxMeasure hd,
    integrable_correlatedTwoBoxDensity d,
    not_indepFun_correlatedTwoBoxMeasure hd,
    not_exists_product_ae_correlatedTwoBoxDensity hd,
    ae_isUnit_det_kansaMatrix_of_hasPDF hd (correlatedTwoBoxMeasure d) id v ν hε N_I hΩ hΓ_disj
      hΓ_cover hν hP_int hP_int_inj hP_bdry hP_bdry_inj⟩

/-- Local uniform random perturbation unisolvence: for any perturbation radius $\delta > 0$,
`perturbedUniformMeasure P δ` is a probability measure with $L^1$ density
`perturbedUniformDensity P δ` under which the MultiQuadric Kansa matrix is almost surely
nonsingular. -/
theorem perturbedUniform_unisolvence {d N : ℕ} (hd : 0 < d)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (N_I : ℕ)
    {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hΓ_disj : Disjoint Γ₁ Γ₂) (hΓ_cover : frontier Ω ⊆ Γ₁ ∪ Γ₂)
    (hν : ∀ Q ∈ Γ₂, ν Q ≠ 0)
    (hP_int : ∀ i : Fin N, (i : ℕ) < N_I → P i ∈ Ω)
    (hP_int_inj : ∀ i j : Fin N, (i : ℕ) < N_I → (j : ℕ) < N_I → P i = P j → i = j)
    (hP_bdry : ∀ k : Fin N, N_I ≤ (k : ℕ) → P k ∈ frontier Ω)
    (hP_bdry_inj : ∀ k₁ k₂ : Fin N, N_I ≤ (k₁ : ℕ) → N_I ≤ (k₂ : ℕ) → P k₁ = P k₂ → k₁ = k₂) :
    IsProbabilityMeasure (perturbedUniformMeasure P δ) ∧
      Integrable (perturbedUniformDensity P δ) volume ∧
      ∀ᵐ C ∂(perturbedUniformMeasure P δ), IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det :=
  ⟨isProbabilityMeasure_perturbedUniformMeasure P hδ,
    integrable_perturbedUniformDensity P hδ,
    ae_isUnit_det_kansaMatrix_of_hasPDF hd (perturbedUniformMeasure P δ) id v ν hε N_I hΩ hΓ_disj
      hΓ_cover hν hP_int hP_int_inj hP_bdry hP_bdry_inj⟩

end Distributions

end Papers.arxiv_2503_00963
