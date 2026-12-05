module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2502_07318.HolographicMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Broadside Beamfocusing Feasibility and Minimum Aperture

Formalizes the broadside ($y_0 = 0$) holographic beamfocusing feasibility analysis and minimum
aperture theorem from Section III-A of `arXiv:2502.07318v1` under standard Lean axioms:
specializations of $\chi_2, \chi_3, \chi_4, \chi_6, \gamma_1, \mathcal{M}_2 =
\mathrm{diag}(\gamma_2, \gamma_3)$, strict positivity $\gamma_1, \gamma_2 > 0$, threshold
equivalence $\mathcal{M} \succ 0 \iff \tau(\varrho) < L / \lambda$, global lower bound
$\tau(\varrho) > 2.20479$, upper bound $\tau(1.72776) < 2.20480$, minimum broadside aperture
$2L > 4.4\lambda$, and existence of a feasible broadside target whenever $L \ge 2.20480\lambda$.

## Main declarations
* Specializations: `holoInvDist2_broadside`, `holoInvDist3_broadside`, `holoInvDist4_broadside`,
  `holoInvDist6_broadside`, `holoTransverseCurvature_broadside`, `broadsideEigenval2`,
  `broadsideEigenval3`, `holoPlaneMatrix_broadside_posDef_iff`,
  `holoQuadricMatrix_posDef_iff_plane`.
* Feasibility & minimum aperture: `broadsidePhi2`, `broadsideEigenval2_pos`, `broadsideDenom_pos`,
  `broadsideThreshold`, `holoQuadricMatrix_broadside_posDef_iff_threshold_lt`,
  `broadsideDenom_arctan_bounds`, `broadsidePhi2_taylor_bounds`, `broadsideThreshold_gt`,
  `broadsideThreshold_at_min_lt`, `broadside_min_aperture_length`,
  `holoQuadricMatrix_broadside_min_aperture`, `broadside_feasible_exists_of_aperture_ge`.

## Source correspondence & errata
* `arXiv:2502.07318v1`, Section III-A (`\eqref{eq:beamfocusBroadside}` and minimum aperture).
* Source discrepancies: None (asymptotic errata for Section III-A are in
  `BroadsideAsymptotics.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_07318

/-! ### Broadside Moment and Curvature Specializations -/

/-- Broadside specialization of the second inverse-distance moment $\chi_2$ at $y_0 = 0$. -/
theorem holoInvDist2_broadside (L z₀ : ℝ) (hL : L ≠ 0) (hz₀ : z₀ ≠ 0) :
    holoInvDist2 L 0 z₀ = (L * z₀)⁻¹ * Real.arctan (L / z₀) := by
  rw [holoInvDist2_def]; simp only [sub_zero, add_zero]; field_simp [hL, hz₀]; ring

/-- Broadside specialization of the third inverse-distance moment $\chi_3$ at $y_0 = 0$. -/
theorem holoInvDist3_broadside (L z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist3 L 0 z₀ = (z₀ ^ 2 * Real.sqrt (L ^ 2 + z₀ ^ 2))⁻¹ := by
  rw [holoInvDist3_def]; simp only [sub_zero, zero_add]
  have hs : Real.sqrt (L ^ 2 + z₀ ^ 2) ≠ 0 := by positivity
  field_simp [hL.ne', hz₀, hs]; ring

/-- Broadside specialization of the fourth inverse-distance moment $\chi_4$ at $y_0 = 0$. -/
theorem holoInvDist4_broadside (L z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist4 L 0 z₀ =
      (2 * z₀ ^ 2)⁻¹ * (L ^ 2 + z₀ ^ 2)⁻¹ + holoInvDist2 L 0 z₀ / (2 * z₀ ^ 2) := by
  rw [holoInvDist4_def]; simp only [sub_zero, add_zero]
  have hsq : L ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  field_simp [hL.ne', hz₀, hsq]; ring

/-- Broadside specialization of the sixth inverse-distance moment $\chi_6$ at $y_0 = 0$. -/
theorem holoInvDist6_broadside (L z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoInvDist6 L 0 z₀ =
      (8 * z₀ ^ 4)⁻¹ * ((3 * L ^ 2 + 5 * z₀ ^ 2) / (L ^ 2 + z₀ ^ 2) ^ 2) +
        3 * holoInvDist2 L 0 z₀ / (8 * z₀ ^ 4) := by
  rw [holoInvDist6_def, holoInvDist4_broadside L z₀ hL hz₀]; simp only [sub_zero, add_zero]
  have hsq : L ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  field_simp [hL.ne', hz₀, hsq]; ring

/-- Broadside specialization of the transverse curvature $\gamma_1$ at $y_0 = 0$. -/
theorem holoTransverseCurvature_broadside (L z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoTransverseCurvature L 0 z₀ =
      (4 * z₀ ^ 2 * holoInvDist2 L 0 z₀ ^ 2)⁻¹ *
        (5 * holoInvDist2 L 0 z₀ - (L ^ 2 + z₀ ^ 2)⁻¹) *
        (holoInvDist2 L 0 z₀ + (L ^ 2 + z₀ ^ 2)⁻¹) := by
  rw [holoTransverseCurvature_def, holoSignedOffset_broadside, holoInvDist4_broadside L z₀ hL hz₀]
  have h2 : holoInvDist2 L 0 z₀ ≠ 0 := (holoInvDist2_pos L 0 z₀ hL hz₀).ne'
  have hsq : L ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  field_simp [hz₀, h2, hsq]; ring

/-- Second holographic curvature eigenvalue $\gamma_2$ along the broadside axis ($y_0 = 0$). -/
noncomputable def broadsideEigenval2 (L lam z₀ : ℝ) : ℝ :=
  (8 * holoInvDist2 L 0 z₀ * z₀ ^ 2)⁻¹ *
    ((L ^ 2 + 7 * z₀ ^ 2) / (L ^ 2 + z₀ ^ 2) ^ 2 + holoInvDist2 L 0 z₀) +
    (1 / 2) * (2 * Real.pi / lam) ^ 2 * (1 - (holoInvDist2 L 0 z₀ * (L ^ 2 + z₀ ^ 2))⁻¹)

theorem broadsideEigenval2_def (L lam z₀ : ℝ) :
    broadsideEigenval2 L lam z₀ = (8 * holoInvDist2 L 0 z₀ * z₀ ^ 2)⁻¹ *
      ((L ^ 2 + 7 * z₀ ^ 2) / (L ^ 2 + z₀ ^ 2) ^ 2 + holoInvDist2 L 0 z₀) +
      (1 / 2) * (2 * Real.pi / lam) ^ 2 * (1 - (holoInvDist2 L 0 z₀ * (L ^ 2 + z₀ ^ 2))⁻¹) := rfl

@[simp] theorem broadsideEigenval2_zero_left (lam z₀ : ℝ) :
    broadsideEigenval2 0 lam z₀ = (1 / 2) * (2 * Real.pi / lam) ^ 2 := by
  simp [broadsideEigenval2_def]

@[simp] theorem broadsideEigenval2_zero_lam (L z₀ : ℝ) :
    broadsideEigenval2 L 0 z₀ = (8 * holoInvDist2 L 0 z₀ * z₀ ^ 2)⁻¹ *
      ((L ^ 2 + 7 * z₀ ^ 2) / (L ^ 2 + z₀ ^ 2) ^ 2 + holoInvDist2 L 0 z₀) := by
  simp [broadsideEigenval2_def]

/-- Third holographic curvature eigenvalue $\gamma_3$ along the broadside axis ($y_0 = 0$). -/
noncomputable def broadsideEigenval3 (L lam z₀ : ℝ) : ℝ :=
  -(holoInvDist2 L 0 z₀ ^ 2)⁻¹ * (8 * z₀ ^ 2)⁻¹ *
    (7 * holoInvDist2 L 0 z₀ ^ 2 +
      3 * ((3 * L ^ 2 + 5 * z₀ ^ 2) / (L ^ 2 + z₀ ^ 2) ^ 2) * holoInvDist2 L 0 z₀ +
      2 / (L ^ 2 + z₀ ^ 2) ^ 2) +
    (2 * Real.pi / lam) ^ 2 * (2 * holoInvDist2 L 0 z₀ ^ 2)⁻¹ *
      (holoInvDist2 L 0 z₀ ^ 2 + holoInvDist2 L 0 z₀ / (L ^ 2 + z₀ ^ 2) -
        (z₀ ^ 2)⁻¹ * (2 / (L ^ 2 + z₀ ^ 2)))

theorem broadsideEigenval3_def (L lam z₀ : ℝ) :
    broadsideEigenval3 L lam z₀ = -(holoInvDist2 L 0 z₀ ^ 2)⁻¹ * (8 * z₀ ^ 2)⁻¹ *
      (7 * holoInvDist2 L 0 z₀ ^ 2 +
        3 * ((3 * L ^ 2 + 5 * z₀ ^ 2) / (L ^ 2 + z₀ ^ 2) ^ 2) * holoInvDist2 L 0 z₀ +
        2 / (L ^ 2 + z₀ ^ 2) ^ 2) +
      (2 * Real.pi / lam) ^ 2 * (2 * holoInvDist2 L 0 z₀ ^ 2)⁻¹ *
        (holoInvDist2 L 0 z₀ ^ 2 + holoInvDist2 L 0 z₀ / (L ^ 2 + z₀ ^ 2) -
          (z₀ ^ 2)⁻¹ * (2 / (L ^ 2 + z₀ ^ 2))) := rfl

@[simp] theorem broadsideEigenval3_zero_left (lam z₀ : ℝ) : broadsideEigenval3 0 lam z₀ = 0 := by
  simp [broadsideEigenval3_def]

@[simp] theorem broadsideEigenval3_zero_right (L lam : ℝ) : broadsideEigenval3 L lam 0 = 0 := by
  simp [broadsideEigenval3_def]

/-- Off-diagonal entries of the $yz$-plane holographic curvature matrix vanish at $y_0 = 0$. -/
theorem holoPlaneMatrix_broadside_offDiag (L lam z₀ : ℝ) {i j : Fin 2} (hij : i ≠ j) :
    holoPlaneMatrix L lam 0 z₀ i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [holoPlaneMatrix_apply, holoPlaneAMatrix_apply, holoPlaneBMatrix_apply]

/-- First diagonal entry of the $yz$-plane curvature matrix at $y_0 = 0$ equals $\gamma_2$. -/
theorem holoPlaneMatrix_broadside_zero_zero (L lam z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoPlaneMatrix L lam 0 z₀ 0 0 = broadsideEigenval2 L lam z₀ := by
  rw [holoPlaneMatrix_apply, holoPlaneAMatrix_apply, holoPlaneBMatrix_apply]
  simp only [↓reduceIte, holoSignedOffset_broadside]
  rw [holoInvDist4_broadside L z₀ hL hz₀, holoInvDist6_broadside L z₀ hL hz₀,
    broadsideEigenval2_def]
  have h2 := (holoInvDist2_pos L 0 z₀ hL hz₀).ne'; have hsq : L ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  field_simp [hz₀, h2, hsq]; ring

/-- Second diagonal entry of the $yz$-plane curvature matrix at $y_0 = 0$ equals $\gamma_3$. -/
theorem holoPlaneMatrix_broadside_one_one (L lam z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    holoPlaneMatrix L lam 0 z₀ 1 1 = broadsideEigenval3 L lam z₀ := by
  rw [holoPlaneMatrix_apply, holoPlaneAMatrix_apply, holoPlaneBMatrix_apply]
  simp only [Fin.reduceEq, ↓reduceIte]
  rw [holoInvDist3_broadside L z₀ hL hz₀, holoInvDist4_broadside L z₀ hL hz₀,
    holoInvDist6_broadside L z₀ hL hz₀, broadsideEigenval3_def]
  have h2 := (holoInvDist2_pos L 0 z₀ hL hz₀).ne'; have hsq : L ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
  field_simp [hz₀, h2, hsq]; rw [Real.sq_sqrt (by positivity)]; ring

/-- Positive definiteness of the $yz$-plane holographic curvature matrix at $y_0 = 0$ is
equivalent to positivity of both diagonal eigenvalues $\gamma_2$ and $\gamma_3$. -/
theorem holoPlaneMatrix_broadside_posDef_iff (L lam z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    (holoPlaneMatrix L lam 0 z₀).PosDef ↔
      0 < broadsideEigenval2 L lam z₀ ∧ 0 < broadsideEigenval3 L lam z₀ := by
  set M := holoPlaneMatrix L lam 0 z₀
  have h00 := holoPlaneMatrix_broadside_zero_zero L lam z₀ hL hz₀
  have h11 := holoPlaneMatrix_broadside_one_one L lam z₀ hL hz₀
  have h01 : M 0 1 = 0 := holoPlaneMatrix_broadside_offDiag L lam z₀ (by decide)
  have h10 : M 1 0 = 0 := holoPlaneMatrix_broadside_offDiag L lam z₀ (by decide)
  have hquad : ∀ x : Fin 2 → ℝ, dotProduct (star x) (Matrix.mulVec M x) =
      broadsideEigenval2 L lam z₀ * x 0 ^ 2 + broadsideEigenval3 L lam z₀ * x 1 ^ 2 := fun x ↦ by
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11, star_trivial]
    ring
  refine ⟨fun hP ↦ ?_, fun ⟨h2, h3⟩ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
    (holoPlaneMatrix_isHermitian L lam 0 z₀) fun x hx ↦ ?_⟩
  · have hp0 := hP.dotProduct_mulVec_pos (fun h ↦ by simpa using congrFun h 0 : ![(1 : ℝ), 0] ≠ 0)
    have hp1 := hP.dotProduct_mulVec_pos (fun h ↦ by simpa using congrFun h 1 : ![(0 : ℝ), 1] ≠ 0)
    rw [hquad] at hp0 hp1; exact ⟨by simpa using hp0, by simpa using hp1⟩
  · rw [hquad x]; by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hx0]; linarith [mul_pos h3 (sq_pos_of_ne_zero hx1)]
    · linarith [mul_pos h2 (sq_pos_of_ne_zero hx0), mul_nonneg h3.le (sq_nonneg (x 1))]

/-- Positive definiteness of the $3 \times 3$ holographic quadric matrix reduces to positive
definiteness of the $2 \times 2$ $yz$-plane matrix whenever $0 < L$ and $z_0 \neq 0$. -/
theorem holoQuadricMatrix_posDef_iff_plane (L lam y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    (holoQuadricMatrix L lam y₀ z₀).PosDef ↔ (holoPlaneMatrix L lam y₀ z₀).PosDef := by
  have hγ : 0 < holoTransverseCurvature L y₀ z₀ := holoTransverseCurvature_pos L y₀ z₀ hL hz₀
  have hdot : ∀ x : Fin 3 → ℝ,
      dotProduct (star x) (Matrix.mulVec (holoQuadricMatrix L lam y₀ z₀) x) =
      holoTransverseCurvature L y₀ z₀ * x 0 ^ 2 +
        dotProduct (star (fun j : Fin 2 ↦ x j.succ))
          (Matrix.mulVec (holoPlaneMatrix L lam y₀ z₀) (fun j : Fin 2 ↦ x j.succ)) := fun x ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, star_trivial]
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl]
    simp only [holoQuadricMatrix_apply_zero_zero, holoQuadricMatrix_apply_zero_succ,
      holoQuadricMatrix_apply_succ_zero, holoQuadricMatrix_apply_succ_succ]; ring
  refine ⟨fun hP ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
    (holoPlaneMatrix_isHermitian L lam y₀ z₀) fun x hx ↦ ?_,
    fun hP ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
    (holoQuadricMatrix_isHermitian L lam y₀ z₀) fun x hx ↦ ?_⟩
  · have hp := hP.dotProduct_mulVec_pos
      (fun h0 ↦ hx (funext fun j ↦ congrFun h0 j.succ) : (Fin.cases 0 x : Fin 3 → ℝ) ≠ 0)
    rw [hdot] at hp; simpa using hp
  · rw [hdot x]; let x2 : Fin 2 → ℝ := fun j ↦ x j.succ
    by_cases hx2 : x2 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Fin.cases h0 (congrFun hx2) i)
      have hz2 : dotProduct (star x2) (Matrix.mulVec (holoPlaneMatrix L lam y₀ z₀) x2) = 0 := by
        simp [x2, hx2]
      linarith [mul_pos hγ (sq_pos_of_ne_zero hx0)]
    · linarith [hP.dotProduct_mulVec_pos hx2, mul_nonneg hγ.le (sq_nonneg (x 0))]

/-! ### Positivity of $\gamma_2$ and Broadside Feasibility Equivalence -/

/-- Auxiliary function $\varphi_2(\varrho) = \frac{\arctan \varrho}{\varrho}$ appearing in the
broadside holographic feasibility criterion. -/
noncomputable def broadsidePhi2 (ϱ : ℝ) : ℝ := Real.arctan ϱ / ϱ

theorem broadsidePhi2_def (ϱ : ℝ) : broadsidePhi2 ϱ = Real.arctan ϱ / ϱ := rfl
@[simp] theorem broadsidePhi2_zero : broadsidePhi2 0 = 0 := by simp [broadsidePhi2_def]
@[simp] theorem broadsidePhi2_neg (ϱ : ℝ) : broadsidePhi2 (-ϱ) = broadsidePhi2 ϱ := by
  rw [broadsidePhi2_def, broadsidePhi2_def, Real.arctan_neg, neg_div_neg_eq]

/-- Strict positivity of $\varphi_2(\varrho)$ for $\varrho > 0$. -/
theorem broadsidePhi2_pos {ϱ : ℝ} (hϱ : 0 < ϱ) : 0 < broadsidePhi2 ϱ :=
  div_pos (Real.arctan_pos.mpr hϱ) hϱ

/-- Strict upper bound $\varphi_2(\varrho) < 1$ for $\varrho > 0$. -/
theorem broadsidePhi2_lt_one {ϱ : ℝ} (hϱ : 0 < ϱ) : broadsidePhi2 ϱ < 1 :=
  (div_lt_one hϱ).mpr (Real.arctan_lt_self hϱ)

private lemma holoInvDist2_broadside_eq_phi2 (L z₀ : ℝ) :
    holoInvDist2 L 0 z₀ = broadsidePhi2 (L / |z₀|) / z₀ ^ 2 := by
  by_cases hL : L = 0; · simp [hL]
  by_cases hz₀ : z₀ = 0; · simp [hz₀]
  rw [holoInvDist2_broadside L z₀ hL hz₀, broadsidePhi2_def]
  rcases lt_or_gt_of_ne hz₀ with hz_neg | hz_pos
  · rw [abs_of_neg hz_neg, show L / -z₀ = -(L / z₀) by ring, Real.arctan_neg]; field_simp [hL, hz₀]
  · rw [abs_of_pos hz_pos]; field_simp [hL, hz₀]

private lemma strict_pos_on_Ioi_zero_of_deriv {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hf' : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x)
    (hf'₀ : ∀ x ∈ Set.Ioi 0, 0 < f' x) (h0 : f 0 = 0) : ∀ x ∈ Set.Ioi 0, 0 < f x := fun x hx ↦ by
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hf
    (fun y hy ↦ (hf' y (by simpa [interior_Ici] using hy)).hasDerivWithinAt)
    (fun y hy ↦ hf'₀ y (by simpa [interior_Ici] using hy))
  rw [← h0]; exact hmono le_rfl hx.le hx

private lemma strict_pos_on_Icc_of_deriv {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'₀ : ∀ x ∈ Set.Ioo a b, 0 < f' x) (ha : f a = 0) : ∀ x ∈ Set.Ioc a b, 0 < f x :=
  fun x hx ↦ by
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hf
    (fun y hy ↦ (hf' y (by simpa [interior_Icc] using hy)).hasDerivWithinAt)
    (fun y hy ↦ hf'₀ y (by simpa [interior_Icc] using hy))
  rw [← ha]; exact hmono ⟨le_rfl, hx.1.le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hx.1

/-- Fundamental lower bound $(1 + \varrho^2)\varphi_2(\varrho) > 1$ for $\varrho > 0$. -/
theorem one_lt_one_add_sq_mul_broadsidePhi2 {ϱ : ℝ} (hϱ : 0 < ϱ) :
    1 < (1 + ϱ ^ 2) * broadsidePhi2 ϱ := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - t / (1 + t ^ 2)
  let f' : ℝ → ℝ := fun t ↦ 2 * t ^ 2 / (1 + t ^ 2) ^ 2
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (Real.continuous_arctan.sub
      (continuous_id.div (by fun_prop) (fun t ↦ by positivity))).continuousOn
  have hf_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt f (f' t) t := fun t _ ↦ by
    have hq := (hasDerivAt_id t).div
      ((hasDerivAt_const t 1).add (hasDerivAt_pow 2 t)) (by dsimp; positivity)
    refine ((Real.hasDerivAt_arctan t).sub hq |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [f])).congr_deriv ?_
    simp only [f', id_eq, Pi.add_apply]; have hd : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hd]; ring
  have harctan : ϱ / (1 + ϱ ^ 2) < Real.arctan ϱ := sub_pos.mp
    (strict_pos_on_Ioi_zero_of_deriv hf_cont hf_deriv
      (fun t ht ↦ div_pos (mul_pos zero_lt_two (sq_pos_of_pos ht)) (by positivity))
      (by simp [f]) ϱ hϱ)
  rw [broadsidePhi2_def]; have h1 : 0 < 1 + ϱ ^ 2 := by positivity
  calc (1 : ℝ) = (1 + ϱ ^ 2) * ((ϱ / (1 + ϱ ^ 2)) / ϱ) := by field_simp [hϱ.ne', h1.ne']
    _ < (1 + ϱ ^ 2) * (Real.arctan ϱ / ϱ) := by gcongr

/-- Broadside moment inequality $\chi_2 (L^2 + z_0^2) > 1$ for $0 < L$ and $z_0 \neq 0$. -/
theorem one_lt_holoInvDist2_mul_sq_add_sq (L z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    1 < holoInvDist2 L 0 z₀ * (L ^ 2 + z₀ ^ 2) := by
  let ϱ : ℝ := L / |z₀|
  have hϱ : 0 < ϱ := div_pos hL (abs_pos.mpr hz₀)
  have hsq : L ^ 2 + z₀ ^ 2 = (1 + ϱ ^ 2) * z₀ ^ 2 := by
    dsimp [ϱ]; rw [div_pow, sq_abs]; field_simp [hz₀]; ring
  rw [holoInvDist2_broadside_eq_phi2 L z₀, hsq,
    show (broadsidePhi2 ϱ / z₀ ^ 2) * ((1 + ϱ ^ 2) * z₀ ^ 2) =
      (1 + ϱ ^ 2) * broadsidePhi2 ϱ by field_simp [hz₀]]
  exact one_lt_one_add_sq_mul_broadsidePhi2 hϱ

/-- Strict positivity of the second broadside curvature eigenvalue $\gamma_2$ for $0 < L$,
$0 < \lambda$, and $z_0 \neq 0$. -/
theorem broadsideEigenval2_pos (L lam z₀ : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hz₀ : z₀ ≠ 0) :
    0 < broadsideEigenval2 L lam z₀ := by
  rw [broadsideEigenval2_def]
  have h2 := holoInvDist2_pos L 0 z₀ hL hz₀; have hpi := Real.pi_pos
  exact add_pos (by positivity) (mul_pos (by positivity)
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_holoInvDist2_mul_sq_add_sq L z₀ hL hz₀))))

private noncomputable def broadsideTrigAux (u : ℝ) : ℝ :=
  u ^ 2 + (1 / 2) * u * Real.sin (2 * u) + Real.cos (2 * u) - 1

private lemma broadsideTrigAux_def (u : ℝ) :
    broadsideTrigAux u = u ^ 2 + (1 / 2) * u * Real.sin (2 * u) + Real.cos (2 * u) - 1 := rfl

private lemma broadsideTrigAux_arctan (ϱ : ℝ) (hϱ : ϱ ≠ 0) :
    broadsideTrigAux (Real.arctan ϱ) =
      (ϱ ^ 2 / (1 + ϱ ^ 2)) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) := by
  rw [broadsideTrigAux_def, broadsidePhi2_def, Real.sin_two_mul, Real.cos_two_mul,
    Real.sin_arctan, Real.cos_arctan]
  have h1 : 0 < 1 + ϱ ^ 2 := by positivity
  field_simp [hϱ, h1.ne']; rw [Real.sq_sqrt h1.le]; ring

private lemma hasDerivAt_broadsideTrigAux (u : ℝ) :
    HasDerivAt broadsideTrigAux (2 * u + u * Real.cos (2 * u) - (3 / 2) * Real.sin (2 * u)) u := by
  have h2u : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  have h2 := ((hasDerivAt_id u).const_mul (1 / 2)).mul ((Real.hasDerivAt_sin (2 * u)).comp u h2u)
  refine ((((hasDerivAt_pow 2 u).add h2).add ((Real.hasDerivAt_cos (2 * u)).comp u h2u)).sub_const 1
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [broadsideTrigAux_def])
    ).congr_deriv (by simp only [id_eq, Function.comp_apply]; ring)

private lemma hasDerivAt_broadsideTrigAux_deriv1 (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * x + x * Real.cos (2 * x) - (3 / 2) * Real.sin (2 * x))
      (4 * Real.sin u * (Real.sin u - u * Real.cos u)) u := by
  have h2u : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  have h2 := (hasDerivAt_id u).mul ((Real.hasDerivAt_cos (2 * u)).comp u h2u)
  have hsin := ((Real.hasDerivAt_sin (2 * u)).comp u h2u).const_mul (3 / 2)
  refine ((h2u.add h2).sub hsin |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp)).congr_deriv ?_
  simp only [id_eq, Function.comp_apply]; rw [Real.sin_two_mul, Real.cos_two_mul]
  linear_combination -4 * Real.sin_sq_add_cos_sq u

private lemma sin_sub_mul_cos_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin u - u * Real.cos u := by
  refine strict_pos_on_Icc_of_deriv (f := fun x ↦ Real.sin x - x * Real.cos x)
    (f' := fun x ↦ x * Real.sin x) (by fun_prop) (fun x _ ↦ ?_) (fun x hx ↦ ?_)
    (by simp) u ⟨hu.1, hu.2.le⟩
  · refine ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv
      (by simp only [id_eq]; ring)
  · exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]))

/-- Strict positivity of the broadside feasibility denominator
$\varphi_2(\varrho)^2 (1 + \varrho^2) + \varphi_2(\varrho) - 2$ for all $\varrho > 0$. -/
theorem broadsideDenom_pos {ϱ : ℝ} (hϱ : 0 < ϱ) :
    0 < broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2 := by
  let h₁ : ℝ → ℝ := fun x ↦ 2 * x + x * Real.cos (2 * x) - (3 / 2) * Real.sin (2 * x)
  have hh1_pos : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), 0 < h₁ x :=
    fun x hx ↦ strict_pos_on_Icc_of_deriv (f := h₁) (by fun_prop)
      (fun t _ ↦ hasDerivAt_broadsideTrigAux_deriv1 t)
      (fun t ht ↦ by
        have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
        have hdiff := sin_sub_mul_cos_pos ht; positivity)
      (by simp [h₁]) x ⟨hx.1, hx.2.le⟩
  have hh_cont : ContinuousOn broadsideTrigAux (Set.Icc 0 (Real.pi / 2)) :=
    show ContinuousOn (fun u ↦ u ^ 2 + (1 / 2) * u * Real.sin (2 * u) + Real.cos (2 * u) - 1)
      (Set.Icc 0 (Real.pi / 2)) by fun_prop
  have htrig_pos := strict_pos_on_Icc_of_deriv hh_cont (fun x _ ↦ hasDerivAt_broadsideTrigAux x)
    hh1_pos (by simp [broadsideTrigAux_def]) (Real.arctan ϱ)
    ⟨Real.arctan_pos.mpr hϱ, (Real.arctan_lt_pi_div_two ϱ).le⟩
  rw [broadsideTrigAux_arctan ϱ hϱ.ne'] at htrig_pos
  exact pos_of_mul_pos_right htrig_pos (by positivity : (0 : ℝ) < ϱ ^ 2 / (1 + ϱ ^ 2)).le

/-- Dimensionless broadside beamfocusing threshold function $\tau(\varrho)$ on $\varrho > 0$:
beamfocusing is feasible at broadside iff $\tau(\varrho) < L / \lambda$. -/
noncomputable def broadsideThreshold (ϱ : ℝ) : ℝ :=
  (ϱ / (2 * Real.pi)) * Real.sqrt
    ((7 * (1 + ϱ ^ 2) ^ 2 * broadsidePhi2 ϱ ^ 2 +
      3 * (5 + 3 * ϱ ^ 2) * broadsidePhi2 ϱ + 2) /
     (4 * (1 + ϱ ^ 2) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2)))

theorem broadsideThreshold_def (ϱ : ℝ) :
    broadsideThreshold ϱ = (ϱ / (2 * Real.pi)) * Real.sqrt
      ((7 * (1 + ϱ ^ 2) ^ 2 * broadsidePhi2 ϱ ^ 2 +
        3 * (5 + 3 * ϱ ^ 2) * broadsidePhi2 ϱ + 2) /
       (4 * (1 + ϱ ^ 2) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2))) := rfl

@[simp] theorem broadsideThreshold_zero : broadsideThreshold 0 = 0 := by
  simp [broadsideThreshold_def]

@[simp] theorem broadsideThreshold_neg (ϱ : ℝ) :
    broadsideThreshold (-ϱ) = -broadsideThreshold ϱ := by
  simp [broadsideThreshold_def, neg_div, neg_mul]

/-- Strict positivity of the broadside threshold $\tau(\varrho)$ for $\varrho > 0$. -/
theorem broadsideThreshold_pos {ϱ : ℝ} (hϱ : 0 < ϱ) : 0 < broadsideThreshold ϱ := by
  rw [broadsideThreshold_def]
  have hpi := Real.pi_pos; have hphi := broadsidePhi2_pos hϱ; have hden := broadsideDenom_pos hϱ
  exact mul_pos (div_pos hϱ (by positivity))
    (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)))

private lemma broadsideEigenval3_eq_threshold_factor (L lam z₀ ϱ : ℝ)
    (hL : 0 < L) (hz₀ : z₀ ≠ 0) (hϱ : ϱ = L / |z₀|) :
    broadsideEigenval3 L lam z₀ =
      ((broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) /
        (2 * broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2))) *
        (2 * Real.pi / L) ^ 2 * ((L / lam) ^ 2 - broadsideThreshold ϱ ^ 2) := by
  have hϱ_pos : 0 < ϱ := by rw [hϱ]; exact div_pos hL (abs_pos.mpr hz₀)
  have hchi2 : holoInvDist2 L 0 z₀ = broadsidePhi2 ϱ / z₀ ^ 2 := by
    rw [hϱ]; exact holoInvDist2_broadside_eq_phi2 L z₀
  have hLsq : L ^ 2 = ϱ ^ 2 * z₀ ^ 2 := by
    rw [show L = ϱ * |z₀| by rw [hϱ]; field_simp [hz₀], mul_pow, sq_abs]
  have hadd : L ^ 2 + z₀ ^ 2 = (1 + ϱ ^ 2) * z₀ ^ 2 := by rw [hLsq]; ring
  have h35 : 3 * L ^ 2 + 5 * z₀ ^ 2 = (5 + 3 * ϱ ^ 2) * z₀ ^ 2 := by rw [hLsq]; ring
  set φ := broadsidePhi2 ϱ; set D := φ ^ 2 * (1 + ϱ ^ 2) + φ - 2
  have hphi_pos : 0 < φ := broadsidePhi2_pos hϱ_pos
  have hden_pos : 0 < D := broadsideDenom_pos hϱ_pos
  have hthresh_sq : broadsideThreshold ϱ ^ 2 = (ϱ / (2 * Real.pi)) ^ 2 *
      ((7 * (1 + ϱ ^ 2) ^ 2 * φ ^ 2 + 3 * (5 + 3 * ϱ ^ 2) * φ + 2) / (4 * (1 + ϱ ^ 2) * D)) := by
    rw [broadsideThreshold_def, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
  rw [broadsideEigenval3_def, hchi2, hadd, h35, hthresh_sq]
  have hpi := Real.pi_ne_zero; have h1ϱ : 1 + ϱ ^ 2 ≠ 0 := by positivity
  by_cases hlam : lam = 0
  · subst hlam; simp only [div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero, zero_sub]
    field_simp [hL.ne', hz₀, hϱ_pos.ne', hphi_pos.ne', hden_pos.ne', hpi, h1ϱ]; rw [hLsq]; ring
  · field_simp [hL.ne', hlam, hz₀, hϱ_pos.ne', hphi_pos.ne', hden_pos.ne', hpi, h1ϱ]
    rw [hLsq]; ring

private lemma broadsideEigenval3_prefactor_pos {L ϱ : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) :
    0 < ((broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) /
      (2 * broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2))) * (2 * Real.pi / L) ^ 2 := by
  have := broadsidePhi2_pos hϱ; have := broadsideDenom_pos hϱ; have := Real.pi_pos; positivity

/-- Strict broadside feasibility equivalence: $\gamma_3 > 0 \iff \tau(\varrho) < L / \lambda$
for $0 < L$, $0 < \lambda$, $z_0 \neq 0$, and $\varrho = L / |z_0|$. -/
theorem broadsideEigenval3_pos_iff_threshold_lt (L lam z₀ ϱ : ℝ)
    (hL : 0 < L) (hlam : 0 < lam) (hz₀ : z₀ ≠ 0) (hϱ : ϱ = L / |z₀|) :
    0 < broadsideEigenval3 L lam z₀ ↔ broadsideThreshold ϱ < L / lam := by
  have hϱ_pos : 0 < ϱ := by rw [hϱ]; exact div_pos hL (abs_pos.mpr hz₀)
  rw [broadsideEigenval3_eq_threshold_factor L lam z₀ ϱ hL hz₀ hϱ,
    mul_pos_iff_of_pos_left (broadsideEigenval3_prefactor_pos hL hϱ_pos),
    sub_pos, sq_lt_sq₀ (broadsideThreshold_pos hϱ_pos).le (div_pos hL hlam).le]

/-- Non-strict broadside feasibility equivalence:
$\gamma_3 \ge 0 \iff \tau(\varrho) \le L / \lambda$ for $0 < L$, $0 < \lambda$, $z_0 \neq 0$,
and $\varrho = L / |z_0|$. -/
theorem broadsideEigenval3_nonneg_iff_threshold_le (L lam z₀ ϱ : ℝ)
    (hL : 0 < L) (hlam : 0 < lam) (hz₀ : z₀ ≠ 0) (hϱ : ϱ = L / |z₀|) :
    0 ≤ broadsideEigenval3 L lam z₀ ↔ broadsideThreshold ϱ ≤ L / lam := by
  have hϱ_pos : 0 < ϱ := by rw [hϱ]; exact div_pos hL (abs_pos.mpr hz₀)
  rw [broadsideEigenval3_eq_threshold_factor L lam z₀ ϱ hL hz₀ hϱ,
    mul_nonneg_iff_of_pos_left (broadsideEigenval3_prefactor_pos hL hϱ_pos), sub_nonneg,
    sq_le_sq₀ (broadsideThreshold_pos hϱ_pos).le (div_pos hL hlam).le]

/-- Broadside feasibility equivalence for the $2 \times 2$ $yz$-plane holographic curvature
matrix: $\mathcal{M}_2 \succ 0 \iff \tau(\varrho) < L / \lambda$. -/
theorem holoPlaneMatrix_broadside_posDef_iff_threshold_lt (L lam z₀ ϱ : ℝ)
    (hL : 0 < L) (hlam : 0 < lam) (hz₀ : z₀ ≠ 0) (hϱ : ϱ = L / |z₀|) :
    (holoPlaneMatrix L lam 0 z₀).PosDef ↔ broadsideThreshold ϱ < L / lam := by
  rw [holoPlaneMatrix_broadside_posDef_iff L lam z₀ hL hz₀,
    and_iff_right (broadsideEigenval2_pos L lam z₀ hL hlam hz₀),
    broadsideEigenval3_pos_iff_threshold_lt L lam z₀ ϱ hL hlam hz₀ hϱ]

/-- Broadside feasibility equivalence for the full $3 \times 3$ holographic quadric matrix:
$\mathcal{M} \succ 0 \iff \tau(\varrho) < L / \lambda$. -/
theorem holoQuadricMatrix_broadside_posDef_iff_threshold_lt (L lam z₀ ϱ : ℝ)
    (hL : 0 < L) (hlam : 0 < lam) (hz₀ : z₀ ≠ 0) (hϱ : ϱ = L / |z₀|) :
    (holoQuadricMatrix L lam 0 z₀).PosDef ↔ broadsideThreshold ϱ < L / lam := by
  rw [holoQuadricMatrix_posDef_iff_plane L lam 0 z₀ hL hz₀,
    holoPlaneMatrix_broadside_posDef_iff_threshold_lt L lam z₀ ϱ hL hlam hz₀ hϱ]

/-! ### Analytical Bounds, Global Minimum, and Minimum Aperture Theorem -/

private lemma nonneg_on_Ici_zero_of_deriv {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) (h0 : f 0 = 0) :
    ∀ x ≥ 0, 0 ≤ f x := fun x hx ↦ by
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f t := fun t ht ↦ by
    rw [(hf t).deriv]; exact hf' t (by simpa [interior_Ici] using ht : (0 : ℝ) < t).le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt) hderiv
  rw [← h0]; exact hmono le_rfl hx hx

private lemma upper_on_Ici_zero_of_deriv {f f' : ℝ → ℝ} (c : ℝ) (k : ℕ)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x ≥ 0, f' x ≤ (c * (k + 1 : ℕ)) * x ^ k) (h0 : f 0 = 0) :
    ∀ x ≥ 0, f x ≤ c * x ^ (k + 1) := fun x hx ↦ sub_nonneg.mp <|
  nonneg_on_Ici_zero_of_deriv (f := fun x ↦ c * x ^ (k + 1) - f x)
    (fun x ↦ (((hasDerivAt_pow (k + 1) x).const_mul c).sub (hf x)).congr_deriv (by simp; ring))
    (fun x hx ↦ sub_nonneg.mpr (hf' x hx)) (by simp [h0]) x hx

private lemma broadsideTrigAux_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (2 / 45) * u ^ 6 - broadsideTrigAux u ∧
      (2 / 45) * u ^ 6 - broadsideTrigAux u ≤ (2 / 315) * u ^ 8 := by
  let r₀ : ℝ → ℝ := fun x ↦ (2 / 45) * x ^ 6 - broadsideTrigAux x
  let r₁ : ℝ → ℝ := fun x ↦
    (4 / 15) * x ^ 5 - (2 * x + x * Real.cos (2 * x) - (3 / 2) * Real.sin (2 * x))
  let r₂ : ℝ → ℝ := fun x ↦
    (4 / 3) * x ^ 4 - (2 - 2 * Real.cos (2 * x) - 2 * x * Real.sin (2 * x))
  let r₃ : ℝ → ℝ := fun x ↦ (16 / 3) * x ^ 3 - (2 * Real.sin (2 * x) - 4 * x * Real.cos (2 * x))
  let r₄ : ℝ → ℝ := fun x ↦ 8 * x * (2 * x - Real.sin (2 * x))
  have hr01 : ∀ x, HasDerivAt r₀ (r₁ x) x := fun x ↦
    (((hasDerivAt_pow 6 x).const_mul (2 / 45)).sub (hasDerivAt_broadsideTrigAux x)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [r₀])).congr_deriv
      (by dsimp [r₁]; ring)
  have hr12 : ∀ x, HasDerivAt r₁ (r₂ x) x := fun x ↦ by
    refine (((hasDerivAt_pow 5 x).const_mul (4 / 15)).sub (hasDerivAt_broadsideTrigAux_deriv1 x)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [r₁])).congr_deriv ?_
    dsimp [r₂]; rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination -4 * Real.sin_sq_add_cos_sq x
  have hr23 : ∀ x, HasDerivAt r₂ (r₃ x) x := fun x ↦ by
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    refine (((hasDerivAt_pow 4 x).const_mul (4 / 3)).sub
      (((hasDerivAt_const x 2).sub (((Real.hasDerivAt_cos (2 * x)).comp x h2x).const_mul 2)).sub
        (h2x.mul ((Real.hasDerivAt_sin (2 * x)).comp x h2x)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [r₂])).congr_deriv
      (by dsimp [r₃]; ring)
  have hr34 : ∀ x, HasDerivAt r₃ (r₄ x) x := fun x ↦ by
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have h4x : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
    refine (((hasDerivAt_pow 3 x).const_mul (16 / 3)).sub
      ((((Real.hasDerivAt_sin (2 * x)).comp x h2x).const_mul 2).sub
        (h4x.mul ((Real.hasDerivAt_cos (2 * x)).comp x h2x)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [r₃])).congr_deriv
      (by dsimp [r₄]; ring)
  have hr4_bounds : ∀ x ≥ 0, 0 ≤ r₄ x ∧ r₄ x ≤ (32 / 3) * x ^ 4 := fun x hx ↦ by
    dsimp [r₄]; rcases eq_or_lt_of_le hx with rfl | hx_pos; · norm_num
    have h2x : 0 < 2 * x := by positivity
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sin_lt h2x).le), ?_⟩
    have hdiff : 2 * x - Real.sin (2 * x) ≤ (4 / 3) * x ^ 3 := by
      linarith [Real.sin_gt_sub_cube h2x]
    calc 8 * x * (2 * x - Real.sin (2 * x)) ≤ 8 * x * ((4 / 3) * x ^ 3) := by gcongr
      _ = (32 / 3) * x ^ 4 := by ring
  have hr3_nn := nonneg_on_Ici_zero_of_deriv hr34 (fun x hx ↦ (hr4_bounds x hx).1) (by simp [r₃])
  have hr2_nn := nonneg_on_Ici_zero_of_deriv hr23 hr3_nn (by simp [r₂])
  have hr1_nn := nonneg_on_Ici_zero_of_deriv hr12 hr2_nn (by simp [r₁])
  have hr0_nn := nonneg_on_Ici_zero_of_deriv hr01 hr1_nn (by simp [r₀, broadsideTrigAux_def])
  have hup3 := upper_on_Ici_zero_of_deriv (32 / 15) 4 hr34
    (fun x hx ↦ by norm_num; exact (hr4_bounds x hx).2) (by simp [r₃])
  have hup2 := upper_on_Ici_zero_of_deriv (16 / 45) 5 hr23
    (fun x hx ↦ by norm_num; exact hup3 x hx) (by simp [r₂])
  have hup1 := upper_on_Ici_zero_of_deriv (16 / 315) 6 hr12
    (fun x hx ↦ by norm_num; exact hup2 x hx) (by simp [r₁])
  have hup0 := upper_on_Ici_zero_of_deriv (2 / 315) 7 hr01
    (fun x hx ↦ by norm_num; exact hup1 x hx) (by simp [r₀, broadsideTrigAux_def])
  exact ⟨hr0_nn u hu, hup0 u hu⟩

/-- Sixth- and eighth-order arctangent bounds on the broadside feasibility denominator
for $\varrho > 0$. -/
theorem broadsideDenom_arctan_bounds {ϱ : ℝ} (hϱ : 0 < ϱ) :
    (2 / 45) * Real.arctan ϱ ^ 6 - (2 / 315) * Real.arctan ϱ ^ 8 ≤
      (ϱ ^ 2 / (1 + ϱ ^ 2)) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) ∧
    (ϱ ^ 2 / (1 + ϱ ^ 2)) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) ≤
      (2 / 45) * Real.arctan ϱ ^ 6 := by
  have hb := broadsideTrigAux_bounds (Real.arctan_pos.mpr hϱ).le
  rw [broadsideTrigAux_arctan ϱ hϱ.ne'] at hb; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

private def arctanTaylorSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private lemma hasDerivAt_arctanTaylorSum (n : ℕ) (u : ℝ) :
    HasDerivAt (arctanTaylorSum n) (∑ k ∈ Finset.range n, (-u ^ 2) ^ k) u := by
  unfold arctanTaylorSum; refine HasDerivAt.fun_sum fun k _ ↦ ?_
  convert ((hasDerivAt_pow (2 * k + 1) u).const_mul ((-1 : ℝ) ^ k)).div_const (2 * k + 1 : ℝ)
    using 1
  have hnz : (2 * k + 1 : ℝ) ≠ 0 := by positivity
  rw [show (-u ^ 2) ^ k = (-1 : ℝ) ^ k * u ^ (2 * k) by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]]
  field_simp [hnz]; push_cast; ring

private lemma one_add_sq_mul_geom_neg_sq (n : ℕ) (u : ℝ) :
    (1 + u ^ 2) * ∑ k ∈ Finset.range n, (-u ^ 2) ^ k = 1 - (-1 : ℝ) ^ n * u ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ, pow_mul, pow_mul, neg_eq_neg_one_mul,
      mul_pow]; ring

private lemma arctan_sub_arctanTaylorSum_eq (n : ℕ) (u : ℝ) :
    Real.arctan u - arctanTaylorSum n u =
      (-1 : ℝ) ^ n * ∫ t in (0 : ℝ)..u, t ^ (2 * n) / (1 + t ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ Real.arctan x - arctanTaylorSum n x
  let f' : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ n * x ^ (2 * n) / (1 + x ^ 2)
  have hf_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) u, HasDerivAt f (f' x) x := fun x _ ↦ by
    convert (Real.hasDerivAt_arctan x).sub (hasDerivAt_arctanTaylorSum n x) using 1
    dsimp [f']; have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [h1x]; linear_combination one_add_sq_mul_geom_neg_sq n x
  have hf_cont : Continuous f' := Continuous.div (by fun_prop) (by fun_prop) (fun t ↦ by positivity)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv
    hf_cont.continuousOn.intervalIntegrable
  rw [show f 0 = 0 by simp [f, arctanTaylorSum], sub_zero] at hint
  rw [show Real.arctan u - arctanTaylorSum n u = f u from rfl, ← hint]
  dsimp [f']; simp_rw [mul_div_assoc]; exact intervalIntegral.integral_const_mul ((-1 : ℝ) ^ n) _

private lemma arctanTaylorSum_even_le {m : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    arctanTaylorSum (2 * m) u ≤ Real.arctan u := by
  have heq := arctan_sub_arctanTaylorSum_eq (2 * m) u
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..u, t ^ (2 * (2 * m)) / (1 + t ^ 2) :=
    intervalIntegral.integral_nonneg hu fun t ht ↦ div_nonneg (pow_nonneg ht.1 _) (by positivity)
  rw [show (-1 : ℝ) ^ (2 * m) = 1 by simp [pow_mul], one_mul] at heq; linarith

private lemma le_arctanTaylorSum_odd {m : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    Real.arctan u ≤ arctanTaylorSum (2 * m + 1) u := by
  have heq := arctan_sub_arctanTaylorSum_eq (2 * m + 1) u
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..u, t ^ (2 * (2 * m + 1)) / (1 + t ^ 2) :=
    intervalIntegral.integral_nonneg hu fun t ht ↦ div_nonneg (pow_nonneg ht.1 _) (by positivity)
  rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add, pow_mul]] at heq; linarith

/-- Alternating Taylor bounds on $\varphi_2(\varrho)$ for $\varrho > 0$:
$1 - \varrho^2 / 3 \le \varphi_2(\varrho) \le 1 - \varrho^2 / 3 + \varrho^4 / 5$. -/
theorem broadsidePhi2_taylor_bounds {ϱ : ℝ} (hϱ : 0 < ϱ) :
    1 - ϱ ^ 2 / 3 ≤ broadsidePhi2 ϱ ∧ broadsidePhi2 ϱ ≤ 1 - ϱ ^ 2 / 3 + ϱ ^ 4 / 5 := by
  have hlo := arctanTaylorSum_even_le (m := 1) hϱ.le
  have hhi := le_arctanTaylorSum_odd (m := 1) hϱ.le
  simp only [arctanTaylorSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty] at hlo hhi
  norm_num at hlo hhi; rw [broadsidePhi2_def, le_div_iff₀ hϱ, div_le_iff₀ hϱ]
  exact ⟨by linarith, by linarith⟩

private lemma arctan_eq_pi_div_four_add {x : ℝ} (hx : -1 < x) :
    Real.arctan x = Real.pi / 4 + Real.arctan ((x - 1) / (x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hadd := Real.arctan_add (by rw [one_mul, div_lt_one hx1]; linarith :
    (1 : ℝ) * ((x - 1) / (x + 1)) < 1)
  rw [Real.arctan_one, show (1 + (x - 1) / (x + 1)) / (1 - 1 * ((x - 1) / (x + 1))) = x by
    field_simp [hx1.ne']; ring] at hadd; exact hadd.symm

/-! ### Fixed-Point Interval Arithmetic and First-Order MVT Certificate -/

private def fpScale : ℤ := 10 ^ 18
private lemma fpScale_pos : (0 : ℝ) < (fpScale : ℝ) := by norm_num [fpScale]
private lemma fpScale_ne : fpScale ≠ 0 := by decide
private def fpDivLo (a b : ℤ) : ℤ := a / b
private def fpDivHi (a b : ℤ) : ℤ := -((-a) / b)

private lemma fpDivLo_mul_le {a b : ℤ} (hb : b ≠ 0) :
    ((fpDivLo a b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast Int.ediv_mul_le a hb

private lemma le_fpDivHi_mul {a b : ℤ} (hb : b ≠ 0) :
    (a : ℝ) ≤ ((fpDivHi a b : ℤ) : ℝ) * (b : ℝ) := by
  have h : (-a) / b * b ≤ -a := Int.ediv_mul_le (-a) hb
  exact_mod_cast (by linarith [show (-((-a) / b)) * b = -((-a) / b * b) by ring] :
    a ≤ (-((-a) / b)) * b)

private noncomputable def fpMem (x : ℝ) (u : ℤ × ℤ) : Prop :=
  (u.1 : ℝ) ≤ x * (fpScale : ℝ) ∧ x * (fpScale : ℝ) ≤ (u.2 : ℝ)

private def fpInt (z : ℤ) : ℤ × ℤ := (z * fpScale, z * fpScale)
private lemma fpOne_sound : fpMem 1 (fpInt 1) := by simp [fpMem, fpInt]
private lemma fpConst_sound (n : ℕ) [n.AtLeastTwo] :
    fpMem (OfNat.ofNat n) (fpInt (OfNat.ofNat n)) := by simp [fpMem, fpInt]

private def fpScaleNat (k : ℕ) (u : ℤ × ℤ) : ℤ × ℤ := ((k : ℤ) * u.1, (k : ℤ) * u.2)
private lemma fpScaleNat_sound (k : ℕ) [k.AtLeastTwo] {x : ℝ} {u : ℤ × ℤ} (hx : fpMem x u) :
    fpMem ((OfNat.ofNat k : ℝ) * x) (fpScaleNat (OfNat.ofNat k) u) := by
  have hk : (0 : ℝ) ≤ (OfNat.ofNat k : ℝ) := Nat.cast_nonneg k
  rw [fpMem, fpScaleNat]; push_cast
  exact ⟨by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hx.1 hk,
    by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hx.2 hk⟩

private def fpDivNat (u : ℤ × ℤ) (d : ℕ) : ℤ × ℤ := (fpDivLo u.1 d, fpDivHi u.2 d)
private lemma fpDivNat_sound {x : ℝ} {u : ℤ × ℤ} (hx : fpMem x u) {d : ℕ} (hd : 0 < d) :
    fpMem (x / (d : ℝ)) (fpDivNat u d) := by
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlo := fpDivLo_mul_le (a := u.1) hdZ; have hhi := le_fpDivHi_mul (a := u.2) hdZ
  push_cast at hlo hhi; rw [fpMem, fpDivNat, div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ hdR).mpr (hlo.trans hx.1), (div_le_iff₀ hdR).mpr (hx.2.trans hhi)⟩

private def fpOfRat (n d : ℤ) : ℤ × ℤ := (fpDivLo (n * fpScale) d, fpDivHi (n * fpScale) d)
private lemma fpOfRat_sound {n d : ℤ} (hd : 0 < d) :
    fpMem ((n : ℝ) / (d : ℝ)) (fpOfRat n d) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlo := fpDivLo_mul_le (a := n * fpScale) hd.ne'
  have hhi := le_fpDivHi_mul (a := n * fpScale) hd.ne'
  push_cast at hlo hhi; rw [fpMem, fpOfRat, div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ hdR).mpr hlo, (div_le_iff₀ hdR).mpr hhi⟩

private def fpAdd (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 + v.1, u.2 + v.2)
private def fpSub (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 - v.2, u.2 - v.1)
private lemma fpAdd_sound {x y : ℝ} {u v : ℤ × ℤ} (hx : fpMem x u) (hy : fpMem y v) :
    fpMem (x + y) (fpAdd u v) := by
  push_cast [fpMem, fpAdd]; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
private lemma fpSub_sound {x y : ℝ} {u v : ℤ × ℤ} (hx : fpMem x u) (hy : fpMem y v) :
    fpMem (x - y) (fpSub u v) := by
  push_cast [fpMem, fpSub]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private def fpMulNonneg (u v : ℤ × ℤ) : ℤ × ℤ :=
  (fpDivLo (u.1 * v.1) fpScale, fpDivHi (u.2 * v.2) fpScale)
private lemma fpMulNonneg_sound {x y : ℝ} {u v : ℤ × ℤ}
    (hx : fpMem x u) (hy : fpMem y v) (hu : 0 ≤ u.1) (hv : 0 ≤ v.1) :
    fpMem (x * y) (fpMulNonneg u v) := by
  have hS := fpScale_pos; have huR : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hu
  have hvR : (0 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hv
  have hlo : ((fpDivLo (u.1 * v.1) fpScale : ℤ) : ℝ) * (fpScale : ℝ) ≤ (u.1 : ℝ) * (v.1 : ℝ) := by
    simpa using fpDivLo_mul_le (a := u.1 * v.1) fpScale_ne
  have hhi : (u.2 : ℝ) * (v.2 : ℝ) ≤ ((fpDivHi (u.2 * v.2) fpScale : ℤ) : ℝ) * (fpScale : ℝ) := by
    simpa using le_fpDivHi_mul (a := u.2 * v.2) fpScale_ne
  have hm1 := mul_le_mul hx.1 hy.1 hvR (huR.trans hx.1)
  have hm2 := mul_le_mul hx.2 hy.2 (hvR.trans hy.1) (huR.trans (hx.1.trans hx.2))
  rw [fpMem, fpMulNonneg]; exact ⟨by nlinarith [hlo, hm1, hS], by nlinarith [hhi, hm2, hS]⟩

private def fpSq (u : ℤ × ℤ) : ℤ × ℤ := fpMulNonneg u u
private lemma fpSq_sound {x : ℝ} {u : ℤ × ℤ} (hx : fpMem x u) (hu : 0 ≤ u.1) :
    fpMem (x ^ 2) (fpSq u) := by rw [sq]; exact fpMulNonneg_sound hx hx hu hu

private def fpMulRNn (u v : ℤ × ℤ) : ℤ × ℤ :=
  (fpDivLo (u.1 * if 0 ≤ u.1 then v.1 else v.2) fpScale,
   fpDivHi (u.2 * if 0 ≤ u.2 then v.2 else v.1) fpScale)
private lemma fpMulRNn_sound {x y : ℝ} {u v : ℤ × ℤ}
    (hx : fpMem x u) (hy : fpMem y v) (hv : 0 ≤ v.1) : fpMem (x * y) (fpMulRNn u v) := by
  have hS := fpScale_pos; have hvR : (0 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hv
  have hyS : 0 ≤ y * (fpScale : ℝ) := hvR.trans hy.1
  set w1 : ℤ := if 0 ≤ u.1 then v.1 else v.2; set w2 : ℤ := if 0 ≤ u.2 then v.2 else v.1
  have hlo : ((fpDivLo (u.1 * w1) fpScale : ℤ) : ℝ) * (fpScale : ℝ) ≤ (u.1 : ℝ) * (w1 : ℝ) := by
    simpa using fpDivLo_mul_le (a := u.1 * w1) fpScale_ne
  have hhi : (u.2 : ℝ) * (w2 : ℝ) ≤ ((fpDivHi (u.2 * w2) fpScale : ℤ) : ℝ) * (fpScale : ℝ) := by
    simpa using le_fpDivHi_mul (a := u.2 * w2) fpScale_ne
  have hw1 : (u.1 : ℝ) * (w1 : ℝ) ≤ (u.1 : ℝ) * (y * (fpScale : ℝ)) := by
    dsimp [w1]; split_ifs with h
    · exact mul_le_mul_of_nonneg_left hy.1 (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left hy.2 (by exact_mod_cast (by omega : u.1 ≤ 0))
  have hw2 : (u.2 : ℝ) * (y * (fpScale : ℝ)) ≤ (u.2 : ℝ) * (w2 : ℝ) := by
    dsimp [w2]; split_ifs with h
    · exact mul_le_mul_of_nonneg_left hy.2 (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left hy.1 (by exact_mod_cast (by omega : u.2 ≤ 0))
  have hm1 := mul_le_mul_of_nonneg_right hx.1 hyS
  have hm2 := mul_le_mul_of_nonneg_right hx.2 hyS
  rw [fpMem, fpMulRNn]; exact ⟨by nlinarith [hlo, hw1, hm1, hS], by nlinarith [hhi, hw2, hm2, hS]⟩

private def fpDivPos (u v : ℤ × ℤ) : ℤ × ℤ :=
  (fpDivLo (u.1 * fpScale) (if 0 ≤ u.1 then v.2 else v.1),
   fpDivHi (u.2 * fpScale) (if 0 ≤ u.2 then v.1 else v.2))
private lemma fpDivPos_sound {x y : ℝ} {u v : ℤ × ℤ}
    (hx : fpMem x u) (hy : fpMem y v) (hv : 0 < v.1) : fpMem (x / y) (fpDivPos u v) := by
  have hS := fpScale_pos; have hv1R : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast hv
  have hv2 : 0 < v.2 := lt_of_lt_of_le hv (by exact_mod_cast (hy.1.trans hy.2))
  have hy_pos : 0 < y := by nlinarith [hy.1]
  have hyS : 0 < y * (fpScale : ℝ) := mul_pos hy_pos hS
  set d1 : ℤ := if 0 ≤ u.1 then v.2 else v.1; set d2 : ℤ := if 0 ≤ u.2 then v.1 else v.2
  have hd1 : 0 < d1 := by dsimp [d1]; split_ifs <;> omega
  have hd2 : 0 < d2 := by dsimp [d2]; split_ifs <;> omega
  have hd1R : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1
  have hd2R : (0 : ℝ) < (d2 : ℝ) := by exact_mod_cast hd2
  have hlo : ((fpDivLo (u.1 * fpScale) d1 : ℤ) : ℝ) * (d1 : ℝ) ≤ (u.1 : ℝ) * (fpScale : ℝ) := by
    simpa using fpDivLo_mul_le (a := u.1 * fpScale) hd1.ne'
  have hhi : (u.2 : ℝ) * (fpScale : ℝ) ≤ ((fpDivHi (u.2 * fpScale) d2 : ℤ) : ℝ) * (d2 : ℝ) := by
    simpa using le_fpDivHi_mul (a := u.2 * fpScale) hd2.ne'
  have hd1_step : (u.1 : ℝ) * (y * (fpScale : ℝ)) ≤ (x * (fpScale : ℝ)) * (d1 : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx.1 hd1R.le); dsimp [d1]; split_ifs with h
    · exact mul_le_mul_of_nonneg_left hy.2 (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left hy.1 (by exact_mod_cast (by omega : u.1 ≤ 0))
  have hd2_step : (x * (fpScale : ℝ)) * (d2 : ℝ) ≤ (u.2 : ℝ) * (y * (fpScale : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hx.2 hd2R.le).trans ?_; dsimp [d2]; split_ifs with h
    · exact mul_le_mul_of_nonneg_left hy.1 (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left hy.2 (by exact_mod_cast (by omega : u.2 ≤ 0))
  rw [fpMem, fpDivPos, show (x / y) * (fpScale : ℝ) =
    (x * (fpScale : ℝ)) * (fpScale : ℝ) / (y * (fpScale : ℝ)) by field_simp [hy_pos.ne', hS.ne']]
  refine ⟨(le_div_iff₀ hyS).mpr (le_of_mul_le_mul_right ?_ hd1R),
    (div_le_iff₀ hyS).mpr (le_of_mul_le_mul_right ?_ hd2R)⟩
  · linarith [mul_le_mul_of_nonneg_right hlo hyS.le, mul_le_mul_of_nonneg_right hd1_step hS.le]
  · linarith [mul_le_mul_of_nonneg_right hhi hyS.le, mul_le_mul_of_nonneg_right hd2_step hS.le]

private def atanTaylorGo (t2 : ℤ × ℤ) : ℕ → ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
  | 0, _, _, acc => acc
  | rem + 1, k, p, acc =>
    let term := fpDivNat p (2 * k + 1)
    atanTaylorGo t2 rem (k + 1) (fpMulNonneg p t2)
      (if k % 2 = 0 then fpAdd acc term else fpSub acc term)

private lemma atanTaylorGo_sound {x : ℝ} {t2 : ℤ × ℤ} (ht2 : fpMem (x ^ 2) t2) (ht2_nn : 0 ≤ t2.1) :
    ∀ (rem k : ℕ) (p acc : ℤ × ℤ),
      fpMem (x ^ (2 * k + 1)) p → 0 ≤ p.1 → fpMem (arctanTaylorSum k x) acc →
      fpMem (arctanTaylorSum (k + rem) x) (atanTaylorGo t2 rem k p acc)
  | 0, _, _, _, _, _, hacc => hacc
  | rem + 1, k, p, acc, hp, hp_nn, hacc => by
    have hp' : fpMem (x ^ (2 * (k + 1) + 1)) (fpMulNonneg p t2) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
      exact fpMulNonneg_sound hp ht2 hp_nn ht2_nn
    have hdiv : fpMem (x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (fpDivNat p (2 * k + 1)) := by
      simpa using fpDivNat_sound hp (Nat.succ_pos (2 * k))
    have hacc' : fpMem (arctanTaylorSum (k + 1) x)
        (if k % 2 = 0 then fpAdd acc (fpDivNat p (2 * k + 1))
         else fpSub acc (fpDivNat p (2 * k + 1))) := by
      rw [arctanTaylorSum, Finset.sum_range_succ, ← arctanTaylorSum]; split_ifs with hk
      · obtain ⟨q, hq⟩ := Nat.even_iff.mpr hk
        rw [show (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ) =
            x ^ (2 * k + 1) / (2 * k + 1 : ℝ) by rw [hq, ← two_mul, pow_mul]; norm_num]
        exact fpAdd_sound hacc hdiv
      · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp (hk ∘ Nat.even_iff.mp)
        rw [show (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ) =
            -(x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) by rw [hq, pow_add, pow_mul]; norm_num; ring]
        exact fpSub_sound hacc hdiv
    rw [show k + (rem + 1) = (k + 1) + rem by ring]
    exact atanTaylorGo_sound ht2 ht2_nn rem (k + 1) (fpMulNonneg p t2) _ hp'
      (Int.ediv_nonneg (Int.mul_nonneg hp_nn ht2_nn) (by decide)) hacc'

private def atanSmallIv (m : ℕ) (t : ℤ × ℤ) : ℤ × ℤ :=
  let t2 := fpSq t
  ((atanTaylorGo t2 (2 * m) 0 t (0, 0)).1, (atanTaylorGo t2 (2 * m + 1) 0 t (0, 0)).2)

private lemma atanSmallIv_sound (m : ℕ) {x : ℝ} {t : ℤ × ℤ} (hx : 0 ≤ x)
    (ht : fpMem x t) (ht_nn : 0 ≤ t.1) : fpMem (Real.arctan x) (atanSmallIv m t) := by
  have hS := fpScale_pos; have ht2 := fpSq_sound ht ht_nn
  have ht2_nn : 0 ≤ (fpSq t).1 := Int.ediv_nonneg (mul_self_nonneg _) (by decide)
  have h2m := atanTaylorGo_sound ht2 ht2_nn (2 * m) 0 t (0, 0) (by simpa using ht) ht_nn
    (by simp [arctanTaylorSum, fpMem])
  have h2m1 := atanTaylorGo_sound ht2 ht2_nn (2 * m + 1) 0 t (0, 0) (by simpa using ht) ht_nn
    (by simp [arctanTaylorSum, fpMem])
  rw [zero_add] at h2m h2m1
  have hloS := mul_le_mul_of_nonneg_right (arctanTaylorSum_even_le (m := m) hx) hS.le
  have hhiS := mul_le_mul_of_nonneg_right (le_arctanTaylorSum_odd (m := m) hx) hS.le
  rw [fpMem, atanSmallIv]; exact ⟨by linarith [h2m.1, hloS], by linarith [h2m1.2, hhiS]⟩

private def piLoFp : ℤ := 3141592653589793238
private def piHiFp : ℤ := 3141592653589793239

private lemma piFp_mem : fpMem Real.pi (piLoFp, piHiFp) := by
  refine ⟨?_, ?_⟩
  · rw [show ((piLoFp : ℤ) : ℝ) = 3.141592653589793238 * (fpScale : ℝ) by
      norm_num [piLoFp, fpScale]]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d20]) fpScale_pos.le
  · rw [show ((piHiFp : ℤ) : ℝ) = 3.141592653589793239 * (fpScale : ℝ) by
      norm_num [piHiFp, fpScale]]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d20]) fpScale_pos.le

private lemma fpMem_div_scale (z : ℤ) : fpMem ((z : ℝ) / (fpScale : ℝ)) (z, z) := by
  rw [fpMem, div_mul_cancel₀ _ fpScale_pos.ne']; exact ⟨le_rfl, le_rfl⟩

private def atanPtIv (m : ℕ) (x : ℤ) : ℤ × ℤ :=
  if x ≤ fpScale then
    fpSub (fpDivNat (piLoFp, piHiFp) 4)
      (atanSmallIv m (fpDivPos (fpSub (fpInt 1) (x, x)) (fpAdd (fpInt 1) (x, x))))
  else
    fpAdd (fpDivNat (piLoFp, piHiFp) 4)
      (atanSmallIv m (fpDivPos (fpSub (x, x) (fpInt 1)) (fpAdd (x, x) (fpInt 1))))

private lemma atanPtIv_sound (m : ℕ) {x : ℤ} (hx : 0 < x) :
    fpMem (Real.arctan ((x : ℝ) / (fpScale : ℝ))) (atanPtIv m x) := by
  have hS := fpScale_pos; have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  set xr : ℝ := (x : ℝ) / (fpScale : ℝ); have hxr_pos : 0 < xr := div_pos hxR hS
  have hxr_mem := fpMem_div_scale x
  have hpi4 : fpMem (Real.pi / 4) (fpDivNat (piLoFp, piHiFp) 4) := by
    simpa using fpDivNat_sound piFp_mem (by decide : 0 < 4)
  simp only [atanPtIv]; split_ifs with hx1
  · have hx1R : xr ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast hx1)
    have hu : 0 ≤ (fpSub (fpInt 1) (x, x)).1 := by simp [fpSub, fpInt, fpScale] at hx1 ⊢; omega
    have ht_nn : 0 ≤ (fpDivPos (fpSub (fpInt 1) (x, x)) (fpAdd (fpInt 1) (x, x))).1 := by
      simp only [fpDivPos, fpDivLo, hu, ↓reduceIte]
      exact Int.ediv_nonneg (Int.mul_nonneg hu (by decide)) (by simp [fpAdd, fpInt, fpScale]; omega)
    rw [arctan_eq_pi_div_four_add (by linarith : (-1 : ℝ) < xr),
      show (xr - 1) / (xr + 1) = -((1 - xr) / (1 + xr)) by ring, Real.arctan_neg, ← sub_eq_add_neg]
    exact fpSub_sound hpi4 (atanSmallIv_sound m (div_nonneg (by linarith) (by linarith))
      (fpDivPos_sound (fpSub_sound fpOne_sound hxr_mem) (fpAdd_sound fpOne_sound hxr_mem)
        (by simp [fpAdd, fpInt, fpScale]; omega)) ht_nn)
  · have hx1R : 1 ≤ xr := (one_le_div hS).mpr (by exact_mod_cast (by omega : fpScale ≤ x))
    have hu : 0 ≤ (fpSub (x, x) (fpInt 1)).1 := by simp [fpSub, fpInt, fpScale] at hx1 ⊢; omega
    have ht_nn : 0 ≤ (fpDivPos (fpSub (x, x) (fpInt 1)) (fpAdd (x, x) (fpInt 1))).1 := by
      simp only [fpDivPos, fpDivLo, hu, ↓reduceIte]
      exact Int.ediv_nonneg (Int.mul_nonneg hu (by decide)) (by simp [fpAdd, fpInt, fpScale]; omega)
    rw [arctan_eq_pi_div_four_add (by linarith : (-1 : ℝ) < xr)]
    exact fpAdd_sound hpi4 (atanSmallIv_sound m (div_nonneg (by linarith) (by linarith))
      (fpDivPos_sound (fpSub_sound hxr_mem fpOne_sound) (fpAdd_sound hxr_mem fpOne_sound)
        (by simp [fpAdd, fpInt, fpScale]; omega)) ht_nn)

private def atanIv (m : ℕ) (r : ℤ × ℤ) : ℤ × ℤ := ((atanPtIv m r.1).1, (atanPtIv m r.2).2)

private lemma atanIv_sound (m : ℕ) {x : ℝ} {r : ℤ × ℤ} (hx : fpMem x r) (hr : 0 < r.1) :
    fpMem (Real.arctan x) (atanIv m r) := by
  have hS := fpScale_pos; have hr12 : r.1 ≤ r.2 := by exact_mod_cast (hx.1.trans hx.2)
  have h1 := atanPtIv_sound m hr; have h2 := atanPtIv_sound m (lt_of_lt_of_le hr hr12)
  rw [fpMem, atanIv]
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right (Real.arctan_mono ((div_le_iff₀ hS).mpr hx.1))
    hS.le), (mul_le_mul_of_nonneg_right (Real.arctan_mono ((le_div_iff₀ hS).mpr hx.2)) hS.le).trans
    h2.2⟩

private noncomputable def broadsideC : ℝ := (220479 / 100000 * (2 * Real.pi)) ^ 2
private noncomputable def broadsideF (r : ℝ) : ℝ :=
  7 * (1 + r ^ 2) ^ 2 * Real.arctan r ^ 2 + 3 * (5 * r + 3 * r ^ 3) * Real.arctan r + 2 * r ^ 2
private noncomputable def broadsideG (r : ℝ) : ℝ :=
  4 * (1 + r ^ 2) ^ 2 * (Real.arctan r / r) ^ 2 + 4 * (1 + r ^ 2) * (Real.arctan r / r) -
    8 * (1 + r ^ 2)
private noncomputable def broadsideH (r : ℝ) : ℝ := broadsideF r - broadsideC * broadsideG r
private noncomputable def broadsideH' (r : ℝ) : ℝ :=
  ((28 - 8 * broadsideC) * r + 28 * r ^ 3 + 8 * broadsideC / r ^ 3) * Real.arctan r ^ 2 +
    (29 - 12 * broadsideC + 41 * r ^ 2 - 4 * broadsideC / r ^ 2) * Real.arctan r +
    (3 * (5 * r + 3 * r ^ 3) / (1 + r ^ 2) + 4 * r - broadsideC * (4 / r - 16 * r))

private lemma hasDerivAt_broadsideH {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt broadsideH (broadsideH' r) r := by
  have h1r : 1 + r ^ 2 ≠ 0 := by positivity
  have hatan := Real.hasDerivAt_arctan r; have hp2 := hasDerivAt_pow 2 r
  have hp3 := hasDerivAt_pow 3 r; have h1sq := ((hasDerivAt_const r 1).add hp2).pow 2
  have hF := (((h1sq.const_mul 7).mul (hatan.pow 2)).add
    (((((hasDerivAt_id r).const_mul 5).add (hp3.const_mul 3)).const_mul 3).mul hatan)).add
    (hp2.const_mul 2)
  have hquo := hatan.div (hasDerivAt_id r) hr
  have hG := (((h1sq.const_mul 4).mul (hquo.pow 2)).add
    ((((hasDerivAt_const r 1).add hp2).const_mul 4).mul hquo)).sub
    (((hasDerivAt_const r 1).add hp2).const_mul 8)
  refine ((hF.sub (hG.const_mul broadsideC)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [broadsideH, broadsideF, broadsideG])).congr_deriv
    (by dsimp [broadsideH']; field_simp [hr, h1r]; ring)

private lemma broadsideH_lower_of_mvt {a b M₁ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM1 : ∀ x ∈ Set.Icc a b, |broadsideH' x| ≤ M₁) :
    ∀ r ∈ Set.Icc a b, broadsideH ((a + b) / 2) - M₁ * ((b - a) / 2) ≤ broadsideH r := by
  set m : ℝ := (a + b) / 2; set d : ℝ := (b - a) / 2
  have hm : m ∈ Set.Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hd_nn : 0 ≤ d := by dsimp [d]; linarith
  have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM1 m hm)
  intro r hr; by_cases hrm : r = m; · subst hrm; linarith [mul_nonneg hM1_nn hd_nn]
  have hmin : 0 < min m r := lt_min (lt_of_lt_of_le ha hm.1) (lt_of_lt_of_le ha hr.1)
  have hlt : min m r < max m r := lt_max_iff.mpr (by
    rcases lt_or_gt_of_ne hrm with h | h
    · exact Or.inl (min_lt_iff.mpr (Or.inr h))
    · exact Or.inr (min_lt_iff.mpr (Or.inl h)))
  rcases exists_hasDerivAt_eq_slope broadsideH broadsideH' hlt
    (fun x hx ↦ (hasDerivAt_broadsideH (lt_of_lt_of_le hmin hx.1).ne')
      |>.continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_broadsideH (lt_of_lt_of_le hmin hx.1.le).ne') with ⟨c, hc_mem, hc_eq⟩
  have hc_Icc : c ∈ Set.Icc a b :=
    ⟨(le_min hm.1 hr.1).trans hc_mem.1.le, hc_mem.2.le.trans (max_le hm.2 hr.2)⟩
  have hsub : broadsideH r - broadsideH m = broadsideH' c * (r - m) := by
    rcases lt_or_gt_of_ne hrm with hmr | hmr
    · rw [min_eq_right hmr.le, max_eq_left hmr.le] at hc_eq
      have hne : m - r ≠ 0 := sub_ne_zero.mpr hmr.ne'; rw [hc_eq]; field_simp [hne]; ring
    · rw [min_eq_left hmr.le, max_eq_right hmr.le] at hc_eq
      rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hmr.ne')]
  have hrm_le : |r - m| ≤ d := by
    rw [abs_le]; dsimp [m, d]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  linarith [(neg_le_abs (broadsideH' c * (r - m))).trans ((abs_mul _ _).le.trans
    (mul_le_mul (hM1 c hc_Icc) hrm_le (abs_nonneg _) hM1_nn))]

private def broadsideCFp : ℤ × ℤ :=
  fpSq (fpMulNonneg (fpOfRat 220479 100000) (fpScaleNat 2 (piLoFp, piHiFp)))
private lemma broadsideC_mem : fpMem broadsideC broadsideCFp := by
  have hc := fpMulNonneg_sound (fpOfRat_sound (n := 220479) (d := 100000) (by decide))
    (fpScaleNat_sound 2 piFp_mem) (by decide) (by decide)
  rw [broadsideC]; exact fpSq_sound hc (by decide)
private lemma nonneg_fpSq_fst (u : ℤ × ℤ) : 0 ≤ (fpSq u).1 :=
  Int.ediv_nonneg (mul_self_nonneg _) (by decide)

private def evalBroadsideFGIv (r_iv u_iv : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let r2 := fpSq r_iv; let r3 := fpMulNonneg r2 r_iv
  let one_r2 := fpAdd (fpInt 1) r2; let one_r2_sq := fpSq one_r2
  let u2 := fpSq u_iv; let u_r := fpDivPos u_iv r_iv; let u_r2 := fpSq u_r
  (fpAdd (fpAdd (fpScaleNat 7 (fpMulNonneg one_r2_sq u2))
      (fpScaleNat 3 (fpMulNonneg (fpAdd (fpScaleNat 5 r_iv) (fpScaleNat 3 r3)) u_iv)))
      (fpScaleNat 2 r2),
   fpSub (fpAdd (fpScaleNat 4 (fpMulNonneg one_r2_sq u_r2))
      (fpScaleNat 4 (fpMulNonneg one_r2 u_r))) (fpScaleNat 8 one_r2))

private lemma evalBroadsideFGIv_sound {r : ℝ} {r_iv u_iv : ℤ × ℤ}
    (hr : fpMem r r_iv) (hu : fpMem (Real.arctan r) u_iv)
    (hr_pos : 0 < r_iv.1) (hu_pos : 0 < u_iv.1) (hur_nn : 0 ≤ (fpDivPos u_iv r_iv).1) :
    fpMem (broadsideF r) (evalBroadsideFGIv r_iv u_iv).1 ∧
      fpMem (broadsideG r) (evalBroadsideFGIv r_iv u_iv).2 := by
  have hr2 := fpSq_sound hr hr_pos.le; have hr2_nn := nonneg_fpSq_fst r_iv
  have hr3 : fpMem (r ^ 3) (fpMulNonneg (fpSq r_iv) r_iv) := by
    rw [pow_succ]; exact fpMulNonneg_sound hr2 hr hr2_nn hr_pos.le
  have h1r2 := fpAdd_sound fpOne_sound hr2
  have h1r2_nn : 0 ≤ (fpAdd (fpInt 1) (fpSq r_iv)).1 := by simp [fpAdd, fpInt, fpScale]; omega
  have h1r2_sq := fpSq_sound h1r2 h1r2_nn; have hu2 := fpSq_sound hu hu_pos.le
  have hur := fpDivPos_sound hu hr hr_pos; have hur2 := fpSq_sound hur hur_nn
  have h53_nn : 0 ≤
      (fpAdd (fpScaleNat 5 r_iv) (fpScaleNat 3 (fpMulNonneg (fpSq r_iv) r_iv))).1 := by
    have h0 : 0 ≤ (fpMulNonneg (fpSq r_iv) r_iv).1 :=
      Int.ediv_nonneg (Int.mul_nonneg hr2_nn hr_pos.le) (by decide)
    simp [fpAdd, fpScaleNat]; omega
  refine ⟨?_, ?_⟩
  · rw [broadsideF, evalBroadsideFGIv, show 7 * (1 + r ^ 2) ^ 2 * Real.arctan r ^ 2 =
        7 * ((1 + r ^ 2) ^ 2 * Real.arctan r ^ 2) by ring,
      show 3 * (5 * r + 3 * r ^ 3) * Real.arctan r =
        3 * ((5 * r + 3 * r ^ 3) * Real.arctan r) by ring]
    exact fpAdd_sound (fpAdd_sound
      (fpScaleNat_sound 7 (fpMulNonneg_sound h1r2_sq hu2 (nonneg_fpSq_fst _) (nonneg_fpSq_fst _)))
      (fpScaleNat_sound 3 (fpMulNonneg_sound
        (fpAdd_sound (fpScaleNat_sound 5 hr) (fpScaleNat_sound 3 hr3)) hu h53_nn hu_pos.le)))
      (fpScaleNat_sound 2 hr2)
  · rw [broadsideG, evalBroadsideFGIv, show 4 * (1 + r ^ 2) ^ 2 * (Real.arctan r / r) ^ 2 =
        4 * ((1 + r ^ 2) ^ 2 * (Real.arctan r / r) ^ 2) by ring,
      show 4 * (1 + r ^ 2) * (Real.arctan r / r) =
        4 * ((1 + r ^ 2) * (Real.arctan r / r)) by ring]
    exact fpSub_sound (fpAdd_sound
      (fpScaleNat_sound 4 (fpMulNonneg_sound h1r2_sq hur2 (nonneg_fpSq_fst _) (nonneg_fpSq_fst _)))
      (fpScaleNat_sound 4 (fpMulNonneg_sound h1r2 hur h1r2_nn hur_nn)))
      (fpScaleNat_sound 8 h1r2)

private def evalBroadsideHpIv (x_iv u_iv : ℤ × ℤ) : ℤ × ℤ :=
  let r2 := fpSq x_iv; let r3 := fpMulNonneg r2 x_iv
  let one_r2 := fpAdd (fpInt 1) r2; let u2 := fpSq u_iv
  let A_iv := fpAdd (fpAdd
    (fpMulRNn (fpSub (fpInt 28) (fpScaleNat 8 broadsideCFp)) x_iv)
    (fpScaleNat 28 r3)) (fpDivPos (fpScaleNat 8 broadsideCFp) r3)
  let B_iv := fpSub (fpAdd
    (fpSub (fpInt 29) (fpScaleNat 12 broadsideCFp)) (fpScaleNat 41 r2))
    (fpDivPos (fpScaleNat 4 broadsideCFp) r2)
  let D_iv := fpSub (fpAdd
    (fpDivPos (fpScaleNat 3 (fpAdd (fpScaleNat 5 x_iv) (fpScaleNat 3 r3))) one_r2)
    (fpScaleNat 4 x_iv))
    (fpMulRNn (fpSub (fpDivPos (fpInt 4) x_iv) (fpScaleNat 16 x_iv)) broadsideCFp)
  fpAdd (fpAdd (fpMulRNn A_iv u2) (fpMulRNn B_iv u_iv)) D_iv

private lemma evalBroadsideHpIv_sound {x : ℝ} {x_iv u_iv : ℤ × ℤ}
    (hx : fpMem x x_iv) (hu : fpMem (Real.arctan x) u_iv)
    (hx_pos : 0 < x_iv.1) (hu_pos : 0 < u_iv.1)
    (hr2_pos : 0 < (fpSq x_iv).1) (hr3_pos : 0 < (fpMulNonneg (fpSq x_iv) x_iv).1) :
    fpMem (broadsideH' x) (evalBroadsideHpIv x_iv u_iv) := by
  have hr2 := fpSq_sound hx hx_pos.le
  have hr3 : fpMem (x ^ 3) (fpMulNonneg (fpSq x_iv) x_iv) := by
    rw [pow_succ]; exact fpMulNonneg_sound hr2 hx hr2_pos.le hx_pos.le
  have h1r2 := fpAdd_sound fpOne_sound hr2
  have h1r2_pos : 0 < (fpAdd (fpInt 1) (fpSq x_iv)).1 := by simp [fpAdd, fpInt, fpScale]; omega
  have hu2 := fpSq_sound hu hu_pos.le; have hC := broadsideC_mem
  rw [broadsideH', evalBroadsideHpIv, mul_comm broadsideC]
  exact fpAdd_sound (fpAdd_sound
    (fpMulRNn_sound (fpAdd_sound (fpAdd_sound
      (fpMulRNn_sound (fpSub_sound (fpConst_sound 28) (fpScaleNat_sound 8 hC)) hx hx_pos.le)
      (fpScaleNat_sound 28 hr3))
      (fpDivPos_sound (fpScaleNat_sound 8 hC) hr3 hr3_pos)) hu2 (nonneg_fpSq_fst _))
    (fpMulRNn_sound (fpSub_sound (fpAdd_sound
      (fpSub_sound (fpConst_sound 29) (fpScaleNat_sound 12 hC))
      (fpScaleNat_sound 41 hr2))
      (fpDivPos_sound (fpScaleNat_sound 4 hC) hr2 hr2_pos)) hu hu_pos.le))
    (fpSub_sound (fpAdd_sound
      (fpDivPos_sound (fpScaleNat_sound 3
        (fpAdd_sound (fpScaleNat_sound 5 hx) (fpScaleNat_sound 3 hr3))) h1r2 h1r2_pos)
      (fpScaleNat_sound 4 hx))
      (fpMulRNn_sound (fpSub_sound (fpDivPos_sound (fpConst_sound 4) hx hx_pos)
        (fpScaleNat_sound 16 hx)) hC (by decide)))

private def checkBroadsideInterval (an ad bn bd : ℤ) : Bool :=
  if 0 < an && 0 < ad && 0 < bd && an * bd < bn * ad then
    let x_iv : ℤ × ℤ := ((fpOfRat an ad).1, (fpOfRat bn bd).2)
    let m_iv := fpOfRat (an * bd + bn * ad) (2 * ad * bd)
    let d_iv := fpOfRat (bn * ad - an * bd) (2 * ad * bd)
    if 0 < x_iv.1 && 0 < m_iv.1 && 0 ≤ d_iv.1 then
      let um_iv := atanIv 12 m_iv; let ux_iv := atanIv 12 x_iv
      if 0 < um_iv.1 && 0 < ux_iv.1 && 0 ≤ (fpDivPos um_iv m_iv).1 &&
          0 < (fpSq x_iv).1 && 0 < (fpMulNonneg (fpSq x_iv) x_iv).1 then
        let fg := evalBroadsideFGIv m_iv um_iv
        let H_iv := fpSub fg.1 (fpMulRNn fg.2 broadsideCFp)
        let Hp_iv := evalBroadsideHpIv x_iv ux_iv; let ub : ℤ := max (-Hp_iv.1) Hp_iv.2
        0 ≤ ub && 0 < (fpSub (H_iv.1, H_iv.1) (fpMulNonneg (ub, ub) d_iv)).1
      else false
    else false
  else false

private lemma checkBroadsideInterval_sound {an ad bn bd : ℤ}
    (hchk : checkBroadsideInterval an ad bn bd = true) :
    ∀ x ∈ Set.Icc ((an : ℝ) / (ad : ℝ)) ((bn : ℝ) / (bd : ℝ)), 0 < broadsideH x := by
  have hS := fpScale_pos
  dsimp only [checkBroadsideInterval] at hchk; split_ifs at hchk with h1 h2 h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3 hchk
  rcases h1 with ⟨⟨⟨han, had⟩, hbd⟩, hab_int⟩; rcases h2 with ⟨⟨hx_iv_pos, hm_iv_pos⟩, hd_nn⟩
  rcases h3 with ⟨⟨⟨⟨hum_pos, hux_pos⟩, hur_nn⟩, hr2_pos⟩, hr3_pos⟩; rcases hchk with ⟨hub_nn, hchk⟩
  have hanR : (0 : ℝ) < (an : ℝ) := by exact_mod_cast han
  have hadR : (0 : ℝ) < (ad : ℝ) := by exact_mod_cast had
  have hbdR : (0 : ℝ) < (bd : ℝ) := by exact_mod_cast hbd
  set a : ℝ := (an : ℝ) / (ad : ℝ); set b : ℝ := (bn : ℝ) / (bd : ℝ)
  have hab : a < b := by dsimp [a, b]; rw [div_lt_div_iff₀ hadR hbdR]; exact_mod_cast hab_int
  set m : ℝ := (a + b) / 2; set d : ℝ := (b - a) / 2
  set x_iv : ℤ × ℤ := ((fpOfRat an ad).1, (fpOfRat bn bd).2)
  set m_iv := fpOfRat (an * bd + bn * ad) (2 * ad * bd)
  set d_iv := fpOfRat (bn * ad - an * bd) (2 * ad * bd)
  have hm_mem : fpMem m m_iv := by
    rw [show m = ((an * bd + bn * ad : ℤ) : ℝ) / ((2 * ad * bd : ℤ) : ℝ) by
      dsimp [m, a, b]; push_cast; field_simp [hadR.ne', hbdR.ne']]
    exact fpOfRat_sound (mul_pos (mul_pos (by decide) had) hbd)
  have hd_mem : fpMem d d_iv := by
    rw [show d = ((bn * ad - an * bd : ℤ) : ℝ) / ((2 * ad * bd : ℤ) : ℝ) by
      dsimp [d, a, b]; push_cast; field_simp [hadR.ne', hbdR.ne']]
    exact fpOfRat_sound (mul_pos (mul_pos (by decide) had) hbd)
  have hfg := evalBroadsideFGIv_sound hm_mem (atanIv_sound 12 hm_mem hm_iv_pos)
    hm_iv_pos hum_pos hur_nn
  set H_iv := fpSub (evalBroadsideFGIv m_iv (atanIv 12 m_iv)).1
    (fpMulRNn (evalBroadsideFGIv m_iv (atanIv 12 m_iv)).2 broadsideCFp)
  have hH_mem : fpMem (broadsideH m) H_iv := by
    rw [broadsideH, mul_comm broadsideC]
    exact fpSub_sound hfg.1 (fpMulRNn_sound hfg.2 broadsideC_mem (by decide))
  set Hp_iv := evalBroadsideHpIv x_iv (atanIv 12 x_iv); set ub : ℤ := max (-Hp_iv.1) Hp_iv.2
  have hM1 : ∀ x ∈ Set.Icc a b, |broadsideH' x| ≤ (ub : ℝ) / (fpScale : ℝ) := fun x hx ↦ by
    have hx_mem : fpMem x x_iv :=
      ⟨(fpOfRat_sound had).1.trans (mul_le_mul_of_nonneg_right hx.1 hS.le),
       (mul_le_mul_of_nonneg_right hx.2 hS.le).trans (fpOfRat_sound hbd).2⟩
    have hHp := evalBroadsideHpIv_sound hx_mem (atanIv_sound 12 hx_mem hx_iv_pos)
      hx_iv_pos hux_pos hr2_pos hr3_pos
    have h1 : (-Hp_iv.1 : ℝ) ≤ (ub : ℝ) := by exact_mod_cast le_max_left (-Hp_iv.1) Hp_iv.2
    have h2 : (Hp_iv.2 : ℝ) ≤ (ub : ℝ) := by exact_mod_cast le_max_right (-Hp_iv.1) Hp_iv.2
    refine (le_div_iff₀ hS).mpr ?_; rw [← abs_of_pos hS, ← abs_mul, abs_le]
    exact ⟨by linarith [hHp.1], by linarith [hHp.2]⟩
  have hmargin := fpSub_sound (fpMem_div_scale H_iv.1)
    (fpMulNonneg_sound (fpMem_div_scale ub) hd_mem hub_nn hd_nn)
  have hpos_S : (0 : ℝ) < ((H_iv.1 : ℝ) / (fpScale : ℝ) - ((ub : ℝ) / (fpScale : ℝ)) * d) *
      (fpScale : ℝ) := lt_of_lt_of_le (by exact_mod_cast hchk) hmargin.1
  have hpos : 0 < broadsideH m - ((ub : ℝ) / (fpScale : ℝ)) * d := by
    linarith [pos_of_mul_pos_left hpos_S hS.le, (div_le_iff₀ hS).mpr hH_mem.1]
  exact fun x hx ↦ lt_of_lt_of_le hpos (broadsideH_lower_of_mvt (div_pos hanR hadR) hab.le hM1 x hx)

private def broadsideGrid1 : List (ℤ × ℤ) :=
  [(1, 2), (113, 217), (63, 116), (135, 238), (35, 59), (105, 169), (58, 89), (128, 187), (18, 25),
   (91, 120), (4, 5), (38, 45), (223, 250), (82, 87), (208, 209), (21, 20), (264, 239), (183, 158),
   (236, 195), (218, 173), (285, 218), (296, 219), (305, 219), (319, 223), (293, 200), (199, 133),
   (125, 82)]

private def broadsideGrid2 : List (ℤ × ℤ) :=
  [(125, 82), (172, 111), (393, 250), (78, 49), (103, 64), (13, 8), (349, 213), (269, 163),
   (367, 221), (187, 112), (411, 245), (411, 244), (262, 155), (295, 174), (413, 243), (247, 145),
   (326, 191), (53, 31), (351, 205), (12, 7), (127, 74), (414, 241), (98, 57), (117, 68),
   (365, 212), (205, 119), (212, 123)]

private def broadsideGrid3 : List (ℤ × ℤ) :=
  [(212, 123), (269, 156), (364, 211), (409, 237), (347, 201), (430, 249), (634, 367), (375, 217),
   (223, 129), (313, 181), (237, 137), (424, 245), (116, 67), (97, 56), (409, 236), (300, 173),
   (59, 34), (422, 243), (405, 233), (87, 50), (331, 190), (396, 227), (325, 186), (576, 329),
   (286, 163), (387, 220), (277, 157)]

private def broadsideGrid4 : List (ℤ × ℤ) :=
  [(277, 157), (108, 61), (16, 9), (259, 145), (185, 103), (414, 229), (337, 185), (68, 37),
   (13, 7), (455, 242), (433, 227), (423, 218), (99, 50), (217, 107), (409, 196), (95, 44),
   (560, 249), (163, 69), (178, 71), (256, 95), (615, 209), (652, 199), (127, 34), (162, 37),
   (1138, 215), (1637, 248), (7, 1)]

private def checkBroadsideChain : List (ℤ × ℤ) → Bool
  | [] | [_] => true
  | (an, ad) :: (bn, bd) :: rest =>
    checkBroadsideInterval an ad bn bd && checkBroadsideChain ((bn, bd) :: rest)

private lemma broadsideH_pos_of_chain :
    ∀ (rest : List (ℤ × ℤ)) (an ad bn bd en ed : ℤ),
      checkBroadsideChain ((an, ad) :: (bn, bd) :: rest) = true →
      ((bn, bd) :: rest).getLast? = some (en, ed) →
      ∀ x : ℝ, (an : ℝ) / (ad : ℝ) ≤ x → x ≤ (en : ℝ) / (ed : ℝ) → 0 < broadsideH x
  | [], an, ad, bn, bd, en, ed, hchk, hlast, x, hax, hxe => by
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
    rcases hlast with ⟨rfl, rfl⟩
    rw [checkBroadsideChain, checkBroadsideChain, Bool.and_true] at hchk
    exact checkBroadsideInterval_sound hchk x ⟨hax, hxe⟩
  | (cn, cd) :: rest, an, ad, bn, bd, en, ed, hchk, hlast, x, hax, hxe => by
    rw [checkBroadsideChain, Bool.and_eq_true] at hchk
    rcases le_total x ((bn : ℝ) / (bd : ℝ)) with hxb | hbx
    · exact checkBroadsideInterval_sound hchk.1 x ⟨hax, hxb⟩
    · exact broadsideH_pos_of_chain rest bn bd cn cd en ed hchk.2 (by simpa using hlast) x hbx hxe

private lemma broadsideGrid1_valid : checkBroadsideChain broadsideGrid1 = true := by decide
private lemma broadsideGrid2_valid : checkBroadsideChain broadsideGrid2 = true := by decide
private lemma broadsideGrid3_valid : checkBroadsideChain broadsideGrid3 = true := by decide
private lemma broadsideGrid4_valid : checkBroadsideChain broadsideGrid4 = true := by decide

private lemma broadsideH_pos_on_Icc {ϱ : ℝ} (hlo : 1 / 2 ≤ ϱ) (hhi : ϱ ≤ 7) :
    0 < broadsideH ϱ := by
  rcases le_total ϱ ((212 : ℤ) / (123 : ℤ)) with h1 | h1
  · rcases le_total ϱ ((125 : ℤ) / (82 : ℤ)) with h2 | h2
    · exact broadsideH_pos_of_chain broadsideGrid1.tail.tail 1 2 113 217 125 82
        broadsideGrid1_valid rfl ϱ (by norm_num; exact hlo) h2
    · exact broadsideH_pos_of_chain broadsideGrid2.tail.tail 125 82 172 111 212 123
        broadsideGrid2_valid rfl ϱ h2 h1
  · rcases le_total ϱ ((277 : ℤ) / (157 : ℤ)) with h2 | h2
    · exact broadsideH_pos_of_chain broadsideGrid3.tail.tail 212 123 269 156 277 157
        broadsideGrid3_valid rfl ϱ h1 h2
    · exact broadsideH_pos_of_chain broadsideGrid4.tail.tail 277 157 108 61 7 1
        broadsideGrid4_valid rfl ϱ h2 (by norm_num; exact hhi)

private lemma broadsideThreshold_sq_eq {ϱ : ℝ} (hϱ : 0 < ϱ) :
    broadsideThreshold ϱ ^ 2 = broadsideF ϱ / (4 * Real.pi ^ 2 * broadsideG ϱ) := by
  have hphi := broadsidePhi2_pos hϱ; have hden := broadsideDenom_pos hϱ
  rw [broadsideThreshold_def, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) (by positivity)),
    broadsideF, broadsideG, broadsidePhi2_def]
  set D := (Real.arctan ϱ / ϱ) ^ 2 * (1 + ϱ ^ 2) + Real.arctan ϱ / ϱ - 2
  have hD : D ≠ 0 := hden.ne'; have hpi := Real.pi_ne_zero
  have h1ϱ : 1 + ϱ ^ 2 ≠ 0 := by positivity
  rw [show 4 * (1 + ϱ ^ 2) ^ 2 * (Real.arctan ϱ / ϱ) ^ 2 +
      4 * (1 + ϱ ^ 2) * (Real.arctan ϱ / ϱ) - 8 * (1 + ϱ ^ 2) = 4 * (1 + ϱ ^ 2) * D by
    dsimp [D]; ring]
  field_simp [hϱ.ne', hD, hpi, h1ϱ]; ring

private lemma broadsideG_pos {ϱ : ℝ} (hϱ : 0 < ϱ) : 0 < broadsideG ϱ := by
  rw [broadsideG]; have hden := broadsideDenom_pos hϱ; rw [broadsidePhi2_def] at hden
  linarith [mul_pos (by positivity : (0 : ℝ) < 4 * (1 + ϱ ^ 2)) hden]

/-- Quadratic lower bound on $\tau(\varrho)^2$ for $0 < \varrho \le 1 / 2$. -/
theorem broadsideThreshold_sq_gt_of_le_half {ϱ : ℝ} (hϱ : 0 < ϱ) (hsmall : ϱ ≤ 1 / 2) :
    (378 / 5 : ℝ) / (4 * Real.pi ^ 2 * ϱ ^ 2) < broadsideThreshold ϱ ^ 2 := by
  have hu_pos := Real.arctan_pos.mpr hϱ; have h1ϱ_ne : 1 + ϱ ^ 2 ≠ 0 := by positivity
  have htrig : broadsideTrigAux (Real.arctan ϱ) < (2 / 45) * ϱ ^ 6 := by
    have hpow : (2 / 45) * Real.arctan ϱ ^ 6 < (2 / 45) * ϱ ^ 6 := by
      gcongr; exact Real.arctan_lt_self hϱ
    linarith [(broadsideTrigAux_bounds hu_pos.le).1]
  have hden_pos : 0 < 4 * (1 + ϱ ^ 2) *
      (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) :=
    mul_pos (by positivity) (broadsideDenom_pos hϱ)
  have hden_ub : 4 * (1 + ϱ ^ 2) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) <
      (8 / 45) * (1 + ϱ ^ 2) ^ 2 * ϱ ^ 4 := by
    rw [show 4 * (1 + ϱ ^ 2) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) =
        4 * (1 + ϱ ^ 2) ^ 2 / ϱ ^ 2 * broadsideTrigAux (Real.arctan ϱ) by
      rw [broadsideTrigAux_arctan ϱ hϱ.ne']; field_simp [hϱ.ne', h1ϱ_ne]]
    calc 4 * (1 + ϱ ^ 2) ^ 2 / ϱ ^ 2 * broadsideTrigAux (Real.arctan ϱ)
        < 4 * (1 + ϱ ^ 2) ^ 2 / ϱ ^ 2 * ((2 / 45) * ϱ ^ 6) := by gcongr
      _ = (8 / 45) * (1 + ϱ ^ 2) ^ 2 * ϱ ^ 4 := by field_simp [hϱ.ne']; ring
  have h1ϱ_le : 1 + ϱ ^ 2 ≤ 5 / 4 := by nlinarith [sq_nonneg ϱ]
  have hphi_lb : (4 / 5 : ℝ) < broadsidePhi2 ϱ := by
    linarith [one_lt_one_add_sq_mul_broadsidePhi2 hϱ,
      mul_le_mul_of_nonneg_right h1ϱ_le (broadsidePhi2_pos hϱ).le]
  have hnum_lb : (336 / 25 : ℝ) * (1 + ϱ ^ 2) ^ 2 <
      7 * (1 + ϱ ^ 2) ^ 2 * broadsidePhi2 ϱ ^ 2 + 3 * (5 + 3 * ϱ ^ 2) * broadsidePhi2 ϱ + 2 := by
    have h1 := mul_lt_mul_of_pos_left (by nlinarith : (16 / 25 : ℝ) < broadsidePhi2 ϱ ^ 2)
      (by positivity : 0 < 7 * (1 + ϱ ^ 2) ^ 2)
    have hm := mul_lt_mul' (by linarith [sq_nonneg ϱ] : (3 : ℝ) * 5 ≤ 3 * (5 + 3 * ϱ ^ 2))
      hphi_lb (by norm_num) (by positivity)
    have hsq25 : (1 + ϱ ^ 2) ^ 2 ≤ 25 / 16 := by nlinarith [sq_nonneg (1 + ϱ ^ 2)]
    linarith
  have hpi_pos := Real.pi_pos
  rw [broadsideThreshold_def, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) hden_pos.le),
    show (378 / 5 : ℝ) / (4 * Real.pi ^ 2 * ϱ ^ 2) = (ϱ / (2 * Real.pi)) ^ 2 *
      ((336 / 25 : ℝ) * (1 + ϱ ^ 2) ^ 2 / ((8 / 45) * (1 + ϱ ^ 2) ^ 2 * ϱ ^ 4)) by
      field_simp [hϱ.ne', hpi_pos.ne', h1ϱ_ne]; ring]
  exact mul_lt_mul_of_pos_left ((div_lt_div_of_pos_left (by positivity) hden_pos hden_ub).trans
    (div_lt_div_of_pos_right hnum_lb hden_pos)) (by positivity)

/-- Quadratic lower bound on $\tau(\varrho)^2$ for $\varrho \ge 7$. -/
theorem broadsideThreshold_sq_gt_of_ge_seven {ϱ : ℝ} (hge7 : 7 ≤ ϱ) :
    (7 * (49 / 50 : ℝ) * (1.42 : ℝ) ^ 2 * ϱ ^ 2) /
      (16 * Real.pi ^ 2 * ((1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2)) <
      broadsideThreshold ϱ ^ 2 := by
  have hϱ : 0 < ϱ := by linarith
  have hinv_le : ϱ⁻¹ ≤ 1 / 7 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hge7
  have hu_lb : (1.42 : ℝ) < Real.arctan ϱ := by
    linarith [Real.arctan_inv_of_pos hϱ, Real.arctan_lt_self (inv_pos.mpr hϱ), Real.pi_gt_d4]
  have hu_ub : Real.arctan ϱ < 1.5708 := by
    linarith [Real.arctan_inv_of_pos hϱ, Real.arctan_pos.mpr (inv_pos.mpr hϱ), Real.pi_lt_d4]
  have hu_nn : 0 ≤ Real.arctan ϱ := (Real.arctan_pos.mpr hϱ).le
  have hinv_sq : 1 / ϱ ^ 2 ≤ 1 / 49 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hG_pos := broadsideG_pos hϱ
  have hG_ub : broadsideG ϱ < 4 * (1 + ϱ ^ 2) *
      ((1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2) := by
    rw [broadsideG, show 4 * (1 + ϱ ^ 2) ^ 2 * (Real.arctan ϱ / ϱ) ^ 2 +
        4 * (1 + ϱ ^ 2) * (Real.arctan ϱ / ϱ) - 8 * (1 + ϱ ^ 2) =
        4 * (1 + ϱ ^ 2) * ((1 + ϱ ^ 2) * (Real.arctan ϱ / ϱ) ^ 2 + Real.arctan ϱ / ϱ - 2) by ring,
      show (1 + ϱ ^ 2) * (Real.arctan ϱ / ϱ) ^ 2 = (1 + 1 / ϱ ^ 2) * Real.arctan ϱ ^ 2 by
        field_simp [hϱ.ne']; ring]
    have h2 := (mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / ϱ ^ 2 ≤ 50 / 49)
      (sq_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu_ub hu_nn (by decide : 2 ≠ 0)) (by norm_num))
    have h3 := (div_lt_div_of_pos_right hu_ub hϱ).trans_le
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.5708) (by norm_num) hge7)
    exact mul_lt_mul_of_pos_left (by linarith [h2, h3]) (by positivity)
  have hF_lb : 7 * (1 + ϱ ^ 2) * (49 / 50 : ℝ) * (1.42 : ℝ) ^ 2 * ϱ ^ 2 < broadsideF ϱ := by
    rw [broadsideF]
    have h1 : 0 < 3 * (5 * ϱ + 3 * ϱ ^ 3) * Real.arctan ϱ + 2 * ϱ ^ 2 := by positivity
    have h2 : 7 * (1 + ϱ ^ 2) * (49 / 50 : ℝ) * (1.42 : ℝ) ^ 2 * ϱ ^ 2 ≤
        7 * (1 + ϱ ^ 2) ^ 2 * (1.42 : ℝ) ^ 2 := by nlinarith [sq_nonneg ϱ, sq_nonneg (1 + ϱ ^ 2)]
    have h3 : 7 * (1 + ϱ ^ 2) ^ 2 * (1.42 : ℝ) ^ 2 <
        7 * (1 + ϱ ^ 2) ^ 2 * Real.arctan ϱ ^ 2 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu_lb (by norm_num) (by decide : 2 ≠ 0))
        (by positivity)
    linarith
  rw [broadsideThreshold_sq_eq hϱ]
  have hden_const : (0 : ℝ) < (1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2 := by norm_num
  have hpi_pos := Real.pi_pos; have h1ϱ_ne : 1 + ϱ ^ 2 ≠ 0 := by positivity
  have h4G := mul_lt_mul_of_pos_left hG_ub (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)
  have hfrac := (div_lt_div_of_pos_left (by positivity) (by positivity) h4G).trans
    (div_lt_div_of_pos_right hF_lb (by positivity))
  rwa [show (7 * (1 + ϱ ^ 2) * (49 / 50 : ℝ) * (1.42 : ℝ) ^ 2 * ϱ ^ 2) /
      (4 * Real.pi ^ 2 * (4 * (1 + ϱ ^ 2) * ((1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2))) =
      (7 * (49 / 50 : ℝ) * (1.42 : ℝ) ^ 2 * ϱ ^ 2) /
      (16 * Real.pi ^ 2 * ((1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2)) by
    field_simp [h1ϱ_ne]; ring] at hfrac

/-- Strict global lower bound $\tau(\varrho) > 2.20479$ for all $\varrho > 0$. -/
theorem broadsideThreshold_gt {ϱ : ℝ} (hϱ : 0 < ϱ) : 2.20479 < broadsideThreshold ϱ := by
  rw [show (2.20479 : ℝ) = 220479 / 100000 by norm_num,
    ← sq_lt_sq₀ (by norm_num) (broadsideThreshold_pos hϱ).le]
  rcases le_total ϱ (1 / 2) with hsmall | hge_half
  · have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2; have hpi_pos := Real.pi_pos
    have hden_pi : 4 * Real.pi ^ 2 * ϱ ^ 2 < 4 * (3.15 : ℝ) ^ 2 * (1 / 2) ^ 2 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by gcongr) (by gcongr)
        (by positivity) (by positivity)
    exact (by norm_num : (220479 / 100000 : ℝ) ^ 2 <
        (378 / 5 : ℝ) / (4 * (3.15 : ℝ) ^ 2 * (1 / 2) ^ 2)).trans
      ((div_lt_div_of_pos_left (by norm_num) (by positivity) hden_pi).trans
        (broadsideThreshold_sq_gt_of_le_half hϱ hsmall))
  · rcases le_total ϱ 7 with hle7 | hge7
    · rw [broadsideThreshold_sq_eq hϱ]; have hG_pos := broadsideG_pos hϱ
      have hH := broadsideH_pos_on_Icc hge_half hle7
      rw [broadsideH, broadsideC, sub_pos] at hH; rw [lt_div_iff₀ (by positivity)]; linarith
    · have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
      have hden_const : (0 : ℝ) < (1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2 := by norm_num
      have h49 : (49 : ℝ) ≤ ϱ ^ 2 := by nlinarith
      calc (220479 / 100000 : ℝ) ^ 2 < (7 * (49 / 50 : ℝ) * (1.42 : ℝ) ^ 2 * 49) /
            (16 * (3.1416 : ℝ) ^ 2 * ((1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2)) := by
              norm_num
        _ ≤ (7 * (49 / 50 : ℝ) * (1.42 : ℝ) ^ 2 * ϱ ^ 2) /
            (16 * (3.1416 : ℝ) ^ 2 * ((1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2)) := by gcongr
        _ < (7 * (49 / 50 : ℝ) * (1.42 : ℝ) ^ 2 * ϱ ^ 2) /
            (16 * Real.pi ^ 2 * ((1.5708 : ℝ) ^ 2 * (50 / 49) + 1.5708 / 7 - 2)) := by gcongr
        _ < broadsideThreshold ϱ ^ 2 := broadsideThreshold_sq_gt_of_ge_seven hge7

private def checkMinPoint : Bool :=
  let r_iv := fpOfRat 172776 100000
  if 0 < r_iv.1 then
    let u_iv := atanIv 8 r_iv
    if 0 < u_iv.1 && 0 ≤ (fpDivPos u_iv r_iv).1 then
      let fg := evalBroadsideFGIv r_iv u_iv
      let den_iv := fpScaleNat 4 (fpMulRNn fg.2 (fpSq (piLoFp, piHiFp)))
      let thresh := fpOfRat 220480 100000
      0 < den_iv.1 && 0 ≤ thresh.1 && decide ((fpDivPos fg.1 den_iv).2 < (fpSq thresh).1)
    else false
  else false

private lemma checkMinPoint_ok : checkMinPoint = true := by decide

/-- Upper bound $\tau(1.72776) < 2.20480$ at the broadside minimum point. -/
theorem broadsideThreshold_at_min_lt :
    broadsideThreshold (172776 / 100000) < 2.20480 := by
  have hS := fpScale_pos; have hchk := checkMinPoint_ok
  dsimp only [checkMinPoint] at hchk; split_ifs at hchk with h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 hchk
  rcases h2 with ⟨hu_pos, hur_nn⟩; rcases hchk with ⟨⟨hden_pos, hthresh_nn⟩, hchk⟩
  set r : ℝ := (172776 : ℤ) / (100000 : ℤ); have hr_pos : 0 < r := by norm_num [r]
  set r_iv := fpOfRat 172776 100000; have hr_mem : fpMem r r_iv := fpOfRat_sound (by decide)
  have hfg := evalBroadsideFGIv_sound hr_mem (atanIv_sound 8 hr_mem h1) h1 hu_pos hur_nn
  set den_iv := fpScaleNat 4 (fpMulRNn (evalBroadsideFGIv r_iv (atanIv 8 r_iv)).2
    (fpSq (piLoFp, piHiFp)))
  have hden_mem : fpMem (4 * Real.pi ^ 2 * broadsideG r) den_iv := by
    rw [show 4 * Real.pi ^ 2 * broadsideG r = 4 * (broadsideG r * Real.pi ^ 2) by ring]
    exact fpScaleNat_sound 4 (fpMulRNn_sound hfg.2 (fpSq_sound piFp_mem (by decide)) (by decide))
  have hq_mem := fpDivPos_sound hfg.1 hden_mem hden_pos
  have hthresh2_mem :=
    fpSq_sound (fpOfRat_sound (n := 220480) (d := 100000) (by decide)) hthresh_nn
  have hq_lt : ((fpDivPos (evalBroadsideFGIv r_iv (atanIv 8 r_iv)).1 den_iv).2 : ℝ) <
      ((fpSq (fpOfRat 220480 100000)).1 : ℝ) := by exact_mod_cast hchk
  have hlt_sq : broadsideThreshold r ^ 2 < (2.20480 : ℝ) ^ 2 := by
    rw [broadsideThreshold_sq_eq hr_pos,
      show (2.20480 : ℝ) = ((220480 : ℤ) : ℝ) / ((100000 : ℤ) : ℝ) by norm_num]
    exact lt_of_mul_lt_mul_right (by linarith [hq_mem.2, hthresh2_mem.1]) hS.le
  rw [show (172776 / 100000 : ℝ) = r by norm_num [r]]
  exact (sq_lt_sq₀ (broadsideThreshold_pos hr_pos).le (by norm_num)).mp hlt_sq

/-- Minimum broadside aperture theorem for the $yz$-plane curvature matrix: broadside
beamfocusing requires half-length $L > 2.20479\,\lambda$ (total aperture $2L > 4.4\,\lambda$). -/
theorem broadside_min_aperture_length (L lam y₀ z₀ : ℝ)
    (hL : 0 < L) (hlam : 0 < lam) (hy₀ : y₀ = 0) (hz₀ : z₀ ≠ 0)
    (hpos : (holoPlaneMatrix L lam y₀ z₀).PosDef) :
    2.20479 * lam < L ∧ 4.4 * lam < 2 * L := by
  subst hy₀
  have hthresh := (holoPlaneMatrix_broadside_posDef_iff_threshold_lt L lam z₀ (L / |z₀|)
    hL hlam hz₀ rfl).mp hpos
  have hgt := broadsideThreshold_gt (div_pos hL (abs_pos.mpr hz₀))
  have h1 : 2.20479 * lam < L := (lt_div_iff₀ hlam).mp (lt_trans hgt hthresh)
  exact ⟨h1, by linarith⟩

/-- Minimum broadside aperture theorem for the full $3 \times 3$ holographic quadric matrix:
broadside beamfocusing requires half-length $L > 2.20479\,\lambda$ ($2L > 4.4\,\lambda$). -/
theorem holoQuadricMatrix_broadside_min_aperture (L lam y₀ z₀ : ℝ)
    (hL : 0 < L) (hlam : 0 < lam) (hy₀ : y₀ = 0) (hz₀ : z₀ ≠ 0)
    (hpos : (holoQuadricMatrix L lam y₀ z₀).PosDef) :
    2.20479 * lam < L ∧ 4.4 * lam < 2 * L := by
  rw [holoQuadricMatrix_posDef_iff_plane L lam y₀ z₀ hL hz₀] at hpos
  exact broadside_min_aperture_length L lam y₀ z₀ hL hlam hy₀ hz₀ hpos

/-- Existence of a feasible broadside receiver distance $z_0 > 0$ whenever
$L \ge 2.20480\,\lambda$. -/
theorem broadside_feasible_exists_of_aperture_ge (L lam : ℝ)
    (hL : 0 < L) (hlam : 0 < lam) (hle : 2.20480 * lam ≤ L) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ (holoQuadricMatrix L lam 0 z₀).PosDef := by
  refine ⟨L / (172776 / 100000), by positivity, ?_⟩
  have hz₀ : L / (172776 / 100000) ≠ 0 := by positivity
  have hϱ : (172776 / 100000 : ℝ) = L / |L / (172776 / 100000)| := by
    rw [abs_of_pos (by positivity)]; field_simp [hL.ne']
  rw [holoQuadricMatrix_broadside_posDef_iff_threshold_lt L lam (L / (172776 / 100000))
    (172776 / 100000) hL hlam hz₀ hϱ]
  have hratio : (2.20480 : ℝ) ≤ L / lam := (le_div_iff₀ hlam).mpr hle
  linarith [broadsideThreshold_at_min_lt]

end Papers.arxiv_2502_07318
