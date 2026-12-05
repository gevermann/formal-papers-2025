module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_17421.MovingBoundary
public import Papers.arxiv_2508_17421.AirySuperposition

/-!
# Reduced Moving Boundary BVP, Compatibility, and Airy–Ermakov Solvability

Formalization of the full PDE–ODE symmetry reduction equivalence, `ζ`-integrated algebraic
parameter compatibility, Pinney nonlinear superposition, and explicit positive Airy–Ermakov
solutions for the Stefan-type moving boundary problem from Section 3 ("A class of Moving Boundary
Problems", `lines 252–290`) of Colin Rogers and Adriana C. Briozzo, *Moving boundary problems with
Ermakov symmetry reduction: nonlinear superposition principle and reciprocal transformation
applications* (`arXiv:2508.17421v2`, `OCNMP__3_.tex`).

## Main declarations

* `Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`,
  `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_def`,
  `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_iff`: reduced ordinary differential
  boundary-value problem on `[0, γ]` obtained at `(i, j, k) = (-1, -1, -1)` with projections.
* `Papers.arxiv_2508_17421.isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff`: exact
  bidirectional symmetry reduction equivalence between `IsStefanMovingBoundarySol` along
  `similarityMovingBoundary gamma a` and `IsReducedMovingBoundaryBVP`.
* `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn`,
  `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol`,
  `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_of_isZetaReducedSol`,
  `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn_zero`,
  `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol_zero`, and
  `isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff_of_isZetaReducedSol_zero`: algebraic
  compatibility conditions `(1/3) L_m = (1/3) P_m + ζ` and `H_0 = ζ` for `ζ`-integrated symmetry
  profiles (reducing to `L_m = P_m` and `H_0 = 0` at `ζ = 0`).
* `Papers.arxiv_2508_17421.isStefanMovingBoundarySol_ermakovSuperposition`: Pinney nonlinear
  superposition for the Stefan moving boundary problem.
* `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz_airySymmetryProfile_pos`,
  `Papers.arxiv_2508_17421.isStefanMovingBoundarySol_airySymmetryProfile`,
  `Papers.arxiv_2508_17421.exists_airySymmetryProfile_isStefanMovingBoundarySol`,
  `Papers.arxiv_2508_17421.exists_airySymmetryProfile_isStefanMovingBoundarySol_of_lam_zero`:
  explicit positive Airy–Ermakov solutions and prescribed-coefficient solvability for
  `λ, a, γ, P_m > 0` and for `λ = 0` (`k^* = 0`) with `a, γ, P_m > 0`.
* `Papers.arxiv_2508_17421.exists_stefanMovingBoundarySol_concrete_witness`,
  `Papers.arxiv_2508_17421.not_isStefanMovingBoundarySol_of_isZetaReducedSol_zero`: concrete
  non-vacuity witness and sharpness of the `ζ = 0` parameter compatibility conditions.

## Source correspondence

- `OCNMP__3_.tex`, Section 2 (`lines 212–232`),
  Section 3 (`lines 252–290`), and Appendix (`line 350`):
  - Reduced boundary conditions at `ξ = γ` and `ξ = 0` (`lines 256–290`):
    `Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`,
    `Papers.arxiv_2508_17421.isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff`.
  - Compatibility `(1/3) L_m = (1/3) P_m + ζ` and `H_0 = ζ` (combining `\label{zeta}` at
    `line 212` with Boundary Conditions (I)–(III) at `lines 256–290`, and `H_0 = 0` in `(A6)` at
    `line 350`):
    `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn`,
    `Papers.arxiv_2508_17421.isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol`.
  - Classical Ermakov (`ζ = 0`) Pinney and Airy solutions (`lines 213–232`, `252–290`, `350`)
    with `L_m = P_m` and `H_0 = 0`:
    `Papers.arxiv_2508_17421.isStefanMovingBoundarySol_ermakovSuperposition`,
    `Papers.arxiv_2508_17421.isStefanMovingBoundarySol_airySymmetryProfile`,
    `Papers.arxiv_2508_17421.exists_airySymmetryProfile_isStefanMovingBoundarySol`,
    `Papers.arxiv_2508_17421.exists_airySymmetryProfile_isStefanMovingBoundarySol_of_lam_zero`.
-/

public section

namespace Papers.arxiv_2508_17421

open Set

/-! ### 1. Full Symmetry Reduction Equivalence and `ζ`-Compatibility -/

/-- Reduced ordinary differential boundary-value problem on `[0, γ]` obtained by inserting the
Ermakov similarity ansatz `u(x, t) = (t + a)^{-1 / 3} Ψ(x / (t + a)^{1 / 3})` and similarity
interface `S(t) = γ (t + a)^{1 / 3}` at `(i, j, k) = (-1, -1, -1)`:
* `Ψ'''(ξ) - (1 / 3) (ξ Ψ(ξ))' + λ Ψ(ξ)^{-4} Ψ'(ξ) = 0` on `(0, γ)`;
* `Ψ''(γ) - (λ / 3) Ψ(γ)^{-3} = (1 / 3) L_m` with `Ψ(γ) ≠ 0` and twice-differentiable `Ψ` at `γ`;
* `Ψ(γ) = P_m γ⁻¹`;
* `Ψ''(0) - (λ / 3) Ψ(0)^{-3} = H_0` with `Ψ(0) ≠ 0` and twice-differentiable `Ψ` at `0`. -/
def IsReducedMovingBoundaryBVP (lam gamma Lm Pm H0 : ℝ) (Ψ : ℝ → ℝ) : Prop :=
  IsReducedThirdOrderODESolOn lam Ψ (Set.Ioo 0 gamma) ∧
  (Ψ gamma ≠ 0 ∧ DifferentiableAt ℝ Ψ gamma ∧ DifferentiableAt ℝ (deriv Ψ) gamma ∧
    deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) = (1 / 3) * Lm) ∧
  Ψ gamma = Pm * gamma⁻¹ ∧
  (Ψ 0 ≠ 0 ∧ DifferentiableAt ℝ Ψ 0 ∧ DifferentiableAt ℝ (deriv Ψ) 0 ∧
    deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = H0)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`. -/
theorem isReducedMovingBoundaryBVP_def (lam gamma Lm Pm H0 : ℝ) (Ψ : ℝ → ℝ) :
    IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ =
      (IsReducedThirdOrderODESolOn lam Ψ (Set.Ioo 0 gamma) ∧
        (Ψ gamma ≠ 0 ∧ DifferentiableAt ℝ Ψ gamma ∧ DifferentiableAt ℝ (deriv Ψ) gamma ∧
          deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) = (1 / 3) * Lm) ∧
        Ψ gamma = Pm * gamma⁻¹ ∧
        (Ψ 0 ≠ 0 ∧ DifferentiableAt ℝ Ψ 0 ∧ DifferentiableAt ℝ (deriv Ψ) 0 ∧
          deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = H0)) := by rfl

@[grind =] theorem isReducedMovingBoundaryBVP_iff {lam gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ} :
    IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ ↔
      IsReducedThirdOrderODESolOn lam Ψ (Set.Ioo 0 gamma) ∧
      (Ψ gamma ≠ 0 ∧ DifferentiableAt ℝ Ψ gamma ∧ DifferentiableAt ℝ (deriv Ψ) gamma ∧
        deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) = (1 / 3) * Lm) ∧
      Ψ gamma = Pm * gamma⁻¹ ∧
      (Ψ 0 ≠ 0 ∧ DifferentiableAt ℝ Ψ 0 ∧ DifferentiableAt ℝ (deriv Ψ) 0 ∧
        deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = H0) := by rfl

/-- Extracts the interior third-order ODE on `(0, γ)` from
`Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`. -/
theorem IsReducedMovingBoundaryBVP.ode_interior {lam gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ}
    (h : IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ) :
    IsReducedThirdOrderODESolOn lam Ψ (Set.Ioo 0 gamma) := h.1

/-- Extracts the reduced Boundary Condition (I) at `ξ = γ` from
`Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`. -/
theorem IsReducedMovingBoundaryBVP.boundaryCondI {lam gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ}
    (h : IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ) :
    deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) = (1 / 3) * Lm := h.2.1.2.2.2

/-- Extracts the reduced Boundary Condition (II) `Ψ(γ) = P_m γ⁻¹` from
`Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`. -/
theorem IsReducedMovingBoundaryBVP.boundaryCondII {lam gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ}
    (h : IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ) : Ψ gamma = Pm * gamma⁻¹ := h.2.2.1

/-- Extracts the reduced Boundary Condition (III) at `ξ = 0` from
`Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`. -/
theorem IsReducedMovingBoundaryBVP.boundaryCondIII {lam gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ}
    (h : IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ) :
    deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = H0 := h.2.2.2.2.2.2

/-- Nonvanishing of `Pm` for any solution of
`Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`. -/
theorem IsReducedMovingBoundaryBVP.pm_ne_zero {lam gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ}
    (h : IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ) : Pm ≠ 0 := by
  intro hPm; have heq := h.2.2.1; rw [hPm, zero_mul] at heq; exact h.2.1.1 heq

/-- **Exact symmetry reduction equivalence for the Stefan moving boundary problem.** For `0 < a`
and `0 < gamma`, the Ermakov similarity ansatz `ermakovSimilarityAnsatz a Ψ` solves
`IsStefanMovingBoundarySol` along `similarityMovingBoundary gamma a` with exponents
`(-1, -1, -1)` and initial interface `γ a^{1 / 3}` if and only if `Ψ` solves
`IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ`. -/
theorem isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff {lam a gamma Lm Pm H0 : ℝ}
    {Ψ : ℝ → ℝ} (ha : 0 < a) (hgamma : 0 < gamma) :
    IsStefanMovingBoundarySol lam a Lm Pm H0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        (similarityMovingBoundary gamma a) (ermakovSimilarityAnsatz a Ψ) ↔
      IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ := by
  rw [isStefanMovingBoundarySol_iff, isReducedMovingBoundaryBVP_iff,
    stefanInteriorDomain_similarityMovingBoundary_eq ha.le,
    isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz_pos_time_iff ha.le]
  constructor
  · rintro ⟨_, _, _, hode, hbc1, hbc2, hbc3⟩
    have ht1 : 0 < (1 : ℝ) + a := by linarith
    exact ⟨hode,
      (fullBoundaryCondI_ermakovSimilarityAnsatz_neg_one_iff hgamma ht1).mp (hbc1 1 zero_lt_one),
      (boundaryCondII_ermakovSimilarityAnsatz_neg_one_iff hgamma ht1).mp (hbc2 1 zero_lt_one),
      (fullBoundaryCondIII_ermakovSimilarityAnsatz_neg_one_iff ht1).mp (hbc3 1 zero_lt_one)⟩
  · rintro ⟨hode, hbc1, hbc2, hbc3⟩
    refine ⟨ha, similarityMovingBoundary_zero gamma a,
      fun t ht ↦ ⟨similarityMovingBoundary_pos hgamma (by linarith),
        differentiableAt_similarityMovingBoundary (by linarith)⟩,
      hode,
      fun t ht ↦ (fullBoundaryCondI_ermakovSimilarityAnsatz_neg_one_iff hgamma (by linarith)).mpr
        hbc1,
      fun t ht ↦ (boundaryCondII_ermakovSimilarityAnsatz_neg_one_iff hgamma (by linarith)).mpr
        hbc2,
      fun t ht ↦ (fullBoundaryCondIII_ermakovSimilarityAnsatz_neg_one_iff (by linarith)).mpr
        hbc3⟩

/-- **Parameter compatibility for local `ζ`-integrated symmetry profiles on `[0, γ]`.** If `0 < γ`
and `Ψ` solves `Ψ''(ξ) - (1 / 3) ξ Ψ(ξ) - (λ / 3) Ψ(ξ)^{-3} = ζ` on `[0, γ]`, then `Ψ` solves
`IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ` if and only if
`Ψ(γ) = P_m γ⁻¹`, `(1 / 3) L_m = (1 / 3) P_m + ζ`, and `H_0 = ζ`. -/
theorem isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn {lam zeta gamma Lm Pm H0 : ℝ}
    {Ψ : ℝ → ℝ} (hgamma : 0 < gamma) (hΨ : IsZetaReducedSolOn lam zeta Ψ (Set.Icc 0 gamma)) :
    IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ ↔
      Ψ gamma = Pm * gamma⁻¹ ∧ (1 / 3) * Lm = (1 / 3) * Pm + zeta ∧ H0 = zeta := by
  have hode : IsReducedThirdOrderODESolOn lam Ψ (Set.Ioo 0 gamma) :=
    (hΨ.mono Ioo_subset_Icc_self).isReducedThirdOrderODESolOn isOpen_Ioo
  rw [isZetaReducedSolOn_iff] at hΨ
  obtain ⟨hne_γ, hd0_γ, hd1_γ, heq_γ⟩ := hΨ gamma ⟨hgamma.le, le_rfl⟩
  obtain ⟨hne_0, hd0_0, hd1_0, heq_0⟩ := hΨ 0 ⟨le_rfl, hgamma.le⟩
  have hflux_γ : deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) =
      (1 / 3) * gamma * Ψ gamma + zeta := by linarith
  have hflux_0 : deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = zeta := by linarith
  rw [isReducedMovingBoundaryBVP_iff]
  constructor
  · rintro ⟨_, ⟨_, _, _, hbc1⟩, hbc2, ⟨_, _, _, hbc3⟩⟩
    have hgΨ : gamma * Ψ gamma = Pm := by
      rw [hbc2, mul_comm Pm gamma⁻¹, mul_inv_cancel_left₀ hgamma.ne']
    refine ⟨hbc2, ?_, by linarith⟩
    calc (1 / 3) * Lm
        = deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) := hbc1.symm
      _ = (1 / 3) * (gamma * Ψ gamma) + zeta := by linarith
      _ = (1 / 3) * Pm + zeta := by rw [hgΨ]
  · rintro ⟨hbc2, hLm, hH0⟩
    have hgΨ : gamma * Ψ gamma = Pm := by
      rw [hbc2, mul_comm Pm gamma⁻¹, mul_inv_cancel_left₀ hgamma.ne']
    refine ⟨hode, ⟨hne_γ, hd0_γ, hd1_γ, ?_⟩, hbc2, ⟨hne_0, hd0_0, hd1_0, ?_⟩⟩
    · calc deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ)
          = (1 / 3) * (gamma * Ψ gamma) + zeta := by linarith
        _ = (1 / 3) * Pm + zeta := by rw [hgΨ]
        _ = (1 / 3) * Lm := hLm.symm
    · rw [hflux_0, hH0]

/-- **Parameter compatibility for global `ζ`-integrated symmetry profiles.** If `0 < γ` and `Ψ`
solves `IsZetaReducedSol lam zeta Ψ`, then `IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ`
holds if and only if `Ψ(γ) = P_m γ⁻¹`, `(1 / 3) L_m = (1 / 3) P_m + ζ`, and `H_0 = ζ`. -/
theorem isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol {lam zeta gamma Lm Pm H0 : ℝ}
    {Ψ : ℝ → ℝ} (hgamma : 0 < gamma) (hΨ : IsZetaReducedSol lam zeta Ψ) :
    IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ ↔
      Ψ gamma = Pm * gamma⁻¹ ∧ (1 / 3) * Lm = (1 / 3) * Pm + zeta ∧ H0 = zeta :=
  isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn hgamma (hΨ.isZetaReducedSolOn _)

/-- Constructs a solution of `IsReducedMovingBoundaryBVP` from a global `ζ`-reduced ODE
solution `Ψ` satisfying `Ψ(γ) = P_m γ⁻¹`, `(1 / 3) L_m = (1 / 3) P_m + ζ`, and `H_0 = ζ`. -/
theorem isReducedMovingBoundaryBVP_of_isZetaReducedSol {lam zeta gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (hΨ : IsZetaReducedSol lam zeta Ψ)
    (hval : Ψ gamma = Pm * gamma⁻¹) (hLm : (1 / 3) * Lm = (1 / 3) * Pm + zeta)
    (hH0 : H0 = zeta) :
    IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ :=
  (isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol hgamma hΨ).mpr ⟨hval, hLm, hH0⟩

/-- Specialization of `isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn` at `ζ = 0`
(classical Ermakov symmetry reduction): `IsReducedMovingBoundaryBVP` holds if and only if
`Ψ(γ) = P_m γ⁻¹`, `L_m = P_m`, and `H_0 = 0`. -/
theorem isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn_zero {lam gamma Lm Pm H0 : ℝ}
    {Ψ : ℝ → ℝ} (hgamma : 0 < gamma) (hΨ : IsZetaReducedSolOn lam 0 Ψ (Set.Icc 0 gamma)) :
    IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ ↔
      Ψ gamma = Pm * gamma⁻¹ ∧ Lm = Pm ∧ H0 = 0 := by
  rw [isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn hgamma hΨ]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Specialization of `isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol` at `ζ = 0`. -/
theorem isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol_zero {lam gamma Lm Pm H0 : ℝ}
    {Ψ : ℝ → ℝ} (hgamma : 0 < gamma) (hΨ : IsZetaReducedSol lam 0 Ψ) :
    IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ ↔
      Ψ gamma = Pm * gamma⁻¹ ∧ Lm = Pm ∧ H0 = 0 :=
  isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn_zero hgamma (hΨ.isZetaReducedSolOn _)

/-- **Full PDE parameter characterization for classical Ermakov (`ζ = 0`) profiles.** For `0 < a`,
`0 < γ`, and any global `ζ = 0` profile `Ψ`, `ermakovSimilarityAnsatz a Ψ` solves
`IsStefanMovingBoundarySol` along `similarityMovingBoundary gamma a` if and only if
`Ψ(γ) = P_m γ⁻¹`, `L_m = P_m`, and `H_0 = 0`. -/
theorem isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff_of_isZetaReducedSol_zero
    {lam a gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ}
    (ha : 0 < a) (hgamma : 0 < gamma) (hΨ : IsZetaReducedSol lam 0 Ψ) :
    IsStefanMovingBoundarySol lam a Lm Pm H0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        (similarityMovingBoundary gamma a) (ermakovSimilarityAnsatz a Ψ) ↔
      Ψ gamma = Pm * gamma⁻¹ ∧ Lm = Pm ∧ H0 = 0 :=
  (isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff ha hgamma).trans
    (isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol_zero hgamma hΨ)

/-- **Pinney nonlinear superposition for the Stefan moving boundary problem.** Any positive-definite
Pinney superposition built from linearly independent solutions `Ω₁, Ω₂` of `Ω_{zz} + (z / 2) Ω = 0`
yields a classical solution of `IsStefanMovingBoundarySol` with
`P = γ Ψ(γ)`, `L_m = P_m = P`, and `H_0 = 0`. -/
theorem isStefanMovingBoundarySol_ermakovSuperposition {lam a gamma c₁ c₂ c₃ : ℝ}
    {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₁) (h₂ : ODE.IsHillLinearSol (fun z ↦ z / 2) Ω₂)
    (hpos : ∀ z : ℝ, 0 < ODE.ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hW : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 =
      ermakovCouplingConst lam / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2)
    (ha : 0 < a) (hgamma : 0 < gamma) :
    let Ψ : ℝ → ℝ := fun ξ ↦ ODE.ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ (ξ / ermakovScalingEps)
    IsStefanMovingBoundarySol lam a (gamma * Ψ gamma) (gamma * Ψ gamma) 0 (-1) (-1) (-1)
      (gamma * a ^ (1 / 3 : ℝ)) (similarityMovingBoundary gamma a)
      (ermakovSimilarityAnsatz a Ψ) := by
  intro Ψ
  have hΨ : IsZetaReducedSol lam 0 Ψ :=
    isZetaReducedSol_zero_ermakovSuperposition h₁ h₂ hpos hW hdet
  rw [isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff_of_isZetaReducedSol_zero ha hgamma hΨ]
  exact ⟨by rw [mul_comm gamma (Ψ gamma), mul_inv_cancel_right₀ hgamma.ne'], rfl, rfl⟩

/-! ### 2. Exact Airy–Ermakov Moving Boundary Solutions and Non-Vacuity -/

/-- Strict positivity of `ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)` on the
half-space `0 < t + a` whenever `0 < c₁` and `0 < c₁ * c₃ - c₂ ^ 2`. -/
theorem ermakovSimilarityAnsatz_airySymmetryProfile_pos {a c₁ c₂ c₃ x t : ℝ}
    (hc₁ : 0 < c₁) (hdet : 0 < c₁ * c₃ - c₂ ^ 2) (ht : 0 < t + a) :
    0 < ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃) x t := by
  rw [ermakovSimilarityAnsatz_apply]
  exact mul_pos (Real.rpow_pos_of_pos ht (-1 / 3 : ℝ)) (airySymmetryProfile_pos hc₁ hdet _)

/-- **Exact Airy–Ermakov solution of the Stefan moving boundary problem.** For `0 < λ`, `0 < a`,
`0 < γ`, `0 < c₁`, and Pinney determinant
`c₁ c₃ - c₂^2 = ermakovCouplingConst λ / (airyErmakovScale / π)^2`, setting
`P = γ * airySymmetryProfile c₁ c₂ c₃ γ`, the similarity field
`ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)` is strictly positive on
`{(x, t) | 0 < t + a}` and solves `IsStefanMovingBoundarySol` with `L_m = P_m = P`, `H_0 = 0`,
exponents `(-1, -1, -1)`, and moving interface `S(t) = γ (t + a)^{1 / 3}`. -/
theorem isStefanMovingBoundarySol_airySymmetryProfile {lam a gamma c₁ c₂ c₃ : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hgamma : 0 < gamma) (hc₁ : 0 < c₁)
    (hdet : c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2) :
    (∀ p ∈ {p : ℝ × ℝ | 0 < p.2 + a},
      0 < ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃) p.1 p.2) ∧
    IsStefanMovingBoundarySol lam a
      (gamma * airySymmetryProfile c₁ c₂ c₃ gamma)
      (gamma * airySymmetryProfile c₁ c₂ c₃ gamma)
      0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
      (similarityMovingBoundary gamma a)
      (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)) := by
  have hk : 0 < ermakovCouplingConst lam := ermakovCouplingConst_pos_iff.mpr hlam
  have hW : ODE.airyErmakovScale / Real.pi ≠ 0 :=
    div_ne_zero ODE.airyErmakovScale_ne_zero Real.pi_ne_zero
  have hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2 := hdet ▸ div_pos hk (sq_pos_of_ne_zero hW)
  have hΨ : IsZetaReducedSol lam 0 (airySymmetryProfile c₁ c₂ c₃) :=
    isZetaReducedSol_zero_airySymmetryProfile hc₁ hdet_pos hdet
  refine ⟨fun p hp ↦ ermakovSimilarityAnsatz_airySymmetryProfile_pos hc₁ hdet_pos hp, ?_⟩
  rw [isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff_of_isZetaReducedSol_zero ha hgamma hΨ]
  exact ⟨by rw [mul_comm gamma _, mul_inv_cancel_right₀ hgamma.ne'], rfl, rfl⟩

/-- **Prescribed-coefficient Airy–Ermakov solvability of the Stefan moving boundary problem.** For
every `0 < λ`, `0 < a`, `0 < γ`, and `0 < P_m`, there exist superposition parameters `c₁, c₂, c₃`
with `0 < c₁` and `c₁ c₃ - c₂^2 = ermakovCouplingConst λ / (airyErmakovScale / π)^2` such that
`u := ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)` is strictly positive for all
`0 < t + a` and solves `IsStefanMovingBoundarySol` with `L_m = P_m`, `H_0 = 0`, exponents
`(-1, -1, -1)`, and initial interface `γ a^{1 / 3}`. -/
theorem exists_airySymmetryProfile_isStefanMovingBoundarySol {lam a gamma Pm : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hgamma : 0 < gamma) (hPm : 0 < Pm) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧
      c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2 ∧
      (∀ x t : ℝ, 0 < t + a →
        0 < ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃) x t) ∧
      IsStefanMovingBoundarySol lam a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        (similarityMovingBoundary gamma a)
        (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)) := by
  have hψ₀ : 0 < Pm * gamma⁻¹ := mul_pos hPm (inv_pos.mpr hgamma)
  obtain ⟨c₁, c₂, c₃, hc₁, hdet, _, _, _, hval⟩ :=
    exists_posDef_airySymmetryProfile_eq_at (ξ₀ := gamma) hlam hψ₀
  obtain ⟨hpos, hsol⟩ := isStefanMovingBoundarySol_airySymmetryProfile hlam ha hgamma hc₁ hdet
  have hP : gamma * airySymmetryProfile c₁ c₂ c₃ gamma = Pm := by
    rw [hval, mul_comm Pm gamma⁻¹, mul_inv_cancel_left₀ hgamma.ne']
  rw [hP] at hsol
  exact ⟨c₁, c₂, c₃, hc₁, hdet, fun x t ht ↦ hpos (x, t) ht, hsol⟩

private lemma airySymmetryProfile_zero_zero_eq {c₃ ξ : ℝ} (hc₃ : 0 ≤ c₃)
    (hBi : 0 ≤ Real.airyBi ((3 : ℝ) ^ (-1 / 3 : ℝ) * ξ)) :
    airySymmetryProfile 0 0 c₃ ξ = Real.sqrt c₃ * Real.airyBi ((3 : ℝ) ^ (-1 / 3 : ℝ) * ξ) := by
  have harg : -(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps = (3 : ℝ) ^ (-1 / 3 : ℝ) * ξ := by
    rw [mul_div_right_comm, neg_two_rpow_neg_third_div_ermakovScalingEps]
  have hquad :
      (0 : ℝ) * Real.airyAi ((3 : ℝ) ^ (-1 / 3 : ℝ) * ξ) ^ 2 +
        2 * 0 * Real.airyAi ((3 : ℝ) ^ (-1 / 3 : ℝ) * ξ) *
          Real.airyBi ((3 : ℝ) ^ (-1 / 3 : ℝ) * ξ) +
        c₃ * Real.airyBi ((3 : ℝ) ^ (-1 / 3 : ℝ) * ξ) ^ 2 =
      c₃ * Real.airyBi ((3 : ℝ) ^ (-1 / 3 : ℝ) * ξ) ^ 2 := by ring
  rw [airySymmetryProfile_apply, harg, hquad, Real.sqrt_mul hc₃, Real.sqrt_sq hBi]

/-- **Prescribed-coefficient Airy–Ermakov solvability of the Stefan moving boundary problem at
`λ = 0` (`k^* = 0`).** For every `0 < a`, `0 < γ`, and `0 < P_m`, taking `(c₁, c₂, c₃) =
(0, 0, (P_m γ⁻¹ / Bi(3^{-1/3} γ))^2)` gives `0 < c₃`,
`c₁ c₃ - c₂^2 = ermakovCouplingConst 0 / (airyErmakovScale / π)^2`, strict positivity of
`u := ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)` on `{(x, t) | 0 ≤ x ∧ 0 < t + a}`
via `airySymmetryProfile 0 0 c₃ ξ = √c₃ Bi(3^{-1/3} ξ)` (`0 ≤ ξ`), and a classical solution of
`IsStefanMovingBoundarySol` at `λ = 0` with `L_m = P_m`, `H_0 = 0`, exponents `(-1, -1, -1)`, and
initial interface `γ a^{1 / 3}`. -/
theorem exists_airySymmetryProfile_isStefanMovingBoundarySol_of_lam_zero {a gamma Pm : ℝ}
    (ha : 0 < a) (hgamma : 0 < gamma) (hPm : 0 < Pm) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₃ ∧
      c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst 0 / (ODE.airyErmakovScale / Real.pi) ^ 2 ∧
      (∀ x t : ℝ, 0 ≤ x → 0 < t + a →
        0 < ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃) x t) ∧
      IsStefanMovingBoundarySol 0 a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        (similarityMovingBoundary gamma a)
        (ermakovSimilarityAnsatz a (airySymmetryProfile c₁ c₂ c₃)) := by
  let s : ℝ := (3 : ℝ) ^ (-1 / 3 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hBi_gamma_pos : 0 < Real.airyBi (s * gamma) :=
    Real.airyBi_pos (mul_pos hs_pos hgamma).le
  let r : ℝ := Pm * gamma⁻¹ / Real.airyBi (s * gamma)
  have hr_pos : 0 < r := div_pos (mul_pos hPm (inv_pos.mpr hgamma)) hBi_gamma_pos
  let c₃ : ℝ := r ^ 2
  have hc₃_pos : 0 < c₃ := sq_pos_of_pos hr_pos
  have harg : ∀ ξ : ℝ, -(2 : ℝ) ^ (-1 / 3 : ℝ) * ξ / ermakovScalingEps = s * ξ := fun ξ ↦ by
    rw [mul_div_right_comm, neg_two_rpow_neg_third_div_ermakovScalingEps]
  have hBi_eq : ∀ ξ : ℝ, ODE.airyErmakovBi (ξ / ermakovScalingEps) = Real.airyBi (s * ξ) :=
    fun ξ ↦ by rw [ODE.airyErmakovBi_apply, airyErmakovScale_mul_div_ermakovScalingEps, harg]
  have hcont : Continuous (fun ξ : ℝ ↦ Real.airyBi (s * ξ)) :=
    Real.continuous_airyBi.comp (continuous_const.mul continuous_id)
  have hBi0_pos : 0 < Real.airyBi (s * 0) := by
    rw [mul_zero]
    exact Real.airyBi_pos le_rfl
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (Real.airyBi (s * 0)) hBi0_pos
  have hBi_Ioo_pos : ∀ ξ ∈ Set.Ioo (-δ) (gamma + 1), 0 < Real.airyBi (s * ξ) := by
    intro ξ hξ
    rcases le_or_gt 0 ξ with hξ_nonneg | hξ_neg
    · exact Real.airyBi_pos (mul_nonneg hs_pos.le hξ_nonneg)
    · have hdist : dist ξ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hξ_neg]
        linarith [hξ.1]
      have hfd := hδ hdist
      rw [Real.dist_eq, abs_lt] at hfd
      linarith [hfd.1]
  have hquad_pos : ∀ ξ ∈ Set.Ioo (-δ) (gamma + 1),
      0 < ODE.ermakovQuadForm 0 0 c₃ ODE.airyErmakovAi ODE.airyErmakovBi
        (ξ / ermakovScalingEps) := by
    intro ξ hξ
    rw [ODE.ermakovQuadForm_apply, hBi_eq ξ,
      show (0 : ℝ) * ODE.airyErmakovAi (ξ / ermakovScalingEps) ^ 2 +
          2 * 0 * ODE.airyErmakovAi (ξ / ermakovScalingEps) * Real.airyBi (s * ξ) +
          c₃ * Real.airyBi (s * ξ) ^ 2 = c₃ * Real.airyBi (s * ξ) ^ 2 by ring]
    exact mul_pos hc₃_pos (sq_pos_of_pos (hBi_Ioo_pos ξ hξ))
  have hdet : (0 : ℝ) * c₃ - (0 : ℝ) ^ 2 =
      ermakovCouplingConst 0 / (ODE.airyErmakovScale / Real.pi) ^ 2 := by
    simp [ermakovCouplingConst_apply]
  have hΨ_Ioo : IsZetaReducedSolOn 0 0 (airySymmetryProfile 0 0 c₃) (Set.Ioo (-δ) (gamma + 1)) :=
    isZetaReducedSolOn_zero_airySymmetryProfile isOpen_Ioo hquad_pos hdet
  have hΨ_Icc : IsZetaReducedSolOn 0 0 (airySymmetryProfile 0 0 c₃) (Set.Icc 0 gamma) :=
    hΨ_Ioo.mono fun ξ hξ ↦ ⟨by linarith [hξ.1, hδ_pos], by linarith [hξ.2]⟩
  have hval : airySymmetryProfile 0 0 c₃ gamma = Pm * gamma⁻¹ := by
    dsimp only [s] at hBi_gamma_pos
    rw [airySymmetryProfile_zero_zero_eq hc₃_pos.le hBi_gamma_pos.le]
    change Real.sqrt (r ^ 2) * Real.airyBi (s * gamma) = Pm * gamma⁻¹
    rw [Real.sqrt_sq hr_pos.le]
    exact div_mul_cancel₀ (Pm * gamma⁻¹) hBi_gamma_pos.ne'
  have hbvp : IsReducedMovingBoundaryBVP 0 gamma Pm Pm 0 (airySymmetryProfile 0 0 c₃) :=
    (isReducedMovingBoundaryBVP_iff_of_isZetaReducedSolOn hgamma hΨ_Icc).mpr
      ⟨hval, by ring, rfl⟩
  have hsol : IsStefanMovingBoundarySol 0 a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
      (similarityMovingBoundary gamma a) (ermakovSimilarityAnsatz a (airySymmetryProfile 0 0 c₃)) :=
    (isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff ha hgamma).mpr hbvp
  refine ⟨0, 0, c₃, hc₃_pos, hdet, fun x t hx ht ↦ ?_, hsol⟩
  rw [ermakovSimilarityAnsatz_apply]
  have hvar_nonneg : 0 ≤ ermakovSimilarityVar a x t := by
    rw [ermakovSimilarityVar_apply]
    exact div_nonneg hx (Real.rpow_pos_of_pos ht (1 / 3 : ℝ)).le
  have hBi_var_pos : 0 < Real.airyBi ((3 : ℝ) ^ (-1 / 3 : ℝ) * ermakovSimilarityVar a x t) :=
    Real.airyBi_pos (mul_nonneg hs_pos.le hvar_nonneg)
  have hΨ_pos : 0 < airySymmetryProfile 0 0 c₃ (ermakovSimilarityVar a x t) := by
    rw [airySymmetryProfile_zero_zero_eq hc₃_pos.le hBi_var_pos.le]
    exact mul_pos (Real.sqrt_pos.mpr hc₃_pos) hBi_var_pos
  exact mul_pos (Real.rpow_pos_of_pos ht (-1 / 3 : ℝ)) hΨ_pos

/-- Concrete parameter witness confirming non-vacuity of `IsStefanMovingBoundarySol` at
`λ = 3`, `a = 1`, `γ = 1`, `P_m = 2`, `L_m = 2`, `H_0 = 0`, and `S_0 = 1`. -/
theorem exists_stefanMovingBoundarySol_concrete_witness :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧
      c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst 3 / (ODE.airyErmakovScale / Real.pi) ^ 2 ∧
      (∀ x t : ℝ, 0 < t + 1 →
        0 < ermakovSimilarityAnsatz 1 (airySymmetryProfile c₁ c₂ c₃) x t) ∧
      IsStefanMovingBoundarySol 3 1 2 2 0 (-1) (-1) (-1) 1
        (similarityMovingBoundary 1 1)
        (ermakovSimilarityAnsatz 1 (airySymmetryProfile c₁ c₂ c₃)) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hdet, hpos, hsol⟩ :=
    exists_airySymmetryProfile_isStefanMovingBoundarySol
      (lam := 3) (a := 1) (gamma := 1) (Pm := 2)
      zero_lt_three zero_lt_one zero_lt_one zero_lt_two
  rw [Real.one_rpow, mul_one] at hsol
  exact ⟨c₁, c₂, c₃, hc₁, hdet, hpos, hsol⟩

/-- Sharpness of the `ζ = 0` compatibility conditions: no global classical Ermakov (`ζ = 0`)
profile `Ψ` can solve `IsStefanMovingBoundarySol` along `similarityMovingBoundary gamma a`
(`0 < a`, `0 < γ`) when `L_m ≠ P_m` or `H_0 ≠ 0`. -/
theorem not_isStefanMovingBoundarySol_of_isZetaReducedSol_zero {lam a gamma Lm Pm H0 : ℝ}
    {Ψ : ℝ → ℝ} (ha : 0 < a) (hgamma : 0 < gamma) (hΨ : IsZetaReducedSol lam 0 Ψ)
    (hincompat : Lm ≠ Pm ∨ H0 ≠ 0) :
    ¬ IsStefanMovingBoundarySol lam a Lm Pm H0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        (similarityMovingBoundary gamma a) (ermakovSimilarityAnsatz a Ψ) := by
  rw [isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff_of_isZetaReducedSol_zero ha hgamma hΨ]
  rintro ⟨_, hLm, hH0⟩
  rcases hincompat with hne | hne
  · exact hne hLm
  · exact hne hH0

end Papers.arxiv_2508_17421
