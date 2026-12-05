module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Resonant ICC Spectral Transitions, Doubling Scenarios, and Saddle-Focus Obstruction

Formalization of the resonant invariant closed curve stability regimes (`P^{sss}`, `P^{uss}`,
`Q^{uss}`, `Q^{uus}`), Assumptions A1–A3 (`ResonantICCHypotheses`), both spectral bifurcation
scenarios (saddle doubles first vs. node doubles first), explicit 3D polynomial witnesses
(`resonantScenarioMap`), and the saddle-focus Jacobian obstruction (`IsSaddleFocusJacobian`).

## Main declarations

* `HasThreeRealMultipliers`, `IsPSSSPt`, `IsPUSSPt`, `IsQUSSPt`, `IsQUUSPt`,
  `IsPSSSPt.isDiscreteAttractingPt`, `IsPUSSPt.isDiscreteSaddlePt`,
  `IsQUSSPt.isDiscreteSaddlePt`, `IsQUUSPt.isDiscreteSaddlePt`.
* `ResonantICCHypotheses`, `resonantICC_preBifurcation`,
  `resonantICC_saddleDoublesFirst_stage_b`, `resonantICC_saddleDoublesFirst_stage_f`,
  `resonantICC_nodeDoublesFirst_stage_d`, `resonantICC_nodeDoublesFirst_stage_f`.
* `resonantScenarioMap`, `nonvacuity_saddleDoublesFirst`, `nonvacuity_nodeDoublesFirst`.
* `IsSaddleFocusJacobian`, `real_eigenvalue_eq_of_isSaddleFocusJacobian`,
  `not_exists_smooth_invariant_curve_tangent_to_doubling`,
  `not_exists_smooth_invariant_curve_of_saddleFocus_neg_real`,
  `saddleFocusLinearMap_witness`.

## Source correspondence

- Specification file: `main.tex`.
- Section 3.2: `ResonantICCHypotheses`, `IsPSSSPt`, `IsPUSSPt`, `IsQUSSPt`, `IsQUUSPt`,
  `resonantICC_preBifurcation`, `resonantICC_saddleDoublesFirst_stage_b`,
  `resonantICC_saddleDoublesFirst_stage_f`, `resonantICC_nodeDoublesFirst_stage_d`,
  `resonantICC_nodeDoublesFirst_stage_f`, `nonvacuity_saddleDoublesFirst`,
  `nonvacuity_nodeDoublesFirst`.
- Section 4.6: `IsSaddleFocusJacobian`,
  `real_eigenvalue_eq_of_isSaddleFocusJacobian`,
  `not_exists_smooth_invariant_curve_tangent_to_doubling`,
  `not_exists_smooth_invariant_curve_of_saddleFocus_neg_real`, `saddleFocusLinearMap_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open Dynamics Function Matrix Polynomial Set Topology

/-! ### Section 4: Resonant ICC assumptions A1–A3 and spectral bifurcation scenarios -/

section ResonantICCScenarios

/-- Period-`p` fixed point of `f` (`1 ≤ p`, differentiable) whose coordinate Jacobian
characteristic polynomial splits over `ℝ` into `(X - C l₁) * (X - C l₂) * (X - C l₃)`. -/
def HasThreeRealMultipliers (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ)
    (l₁ l₂ l₃ : ℝ) : Prop :=
  1 ≤ p ∧ (f^[p]) x = x ∧ DifferentiableAt ℝ (f^[p]) x ∧
    (jacobianMatrix (f^[p]) x).charpoly =
      (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) *
        (Polynomial.X - Polynomial.C l₃)

/-- Definitional unfolding of `HasThreeRealMultipliers`. -/
lemma hasThreeRealMultipliers_def (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ)
    (l₁ l₂ l₃ : ℝ) :
    HasThreeRealMultipliers f p x l₁ l₂ l₃ =
      (1 ≤ p ∧ (f^[p]) x = x ∧ DifferentiableAt ℝ (f^[p]) x ∧
        (jacobianMatrix (f^[p]) x).charpoly =
          (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) *
            (Polynomial.X - Polynomial.C l₃)) := rfl

private lemma mem_spectrum_of_charpoly_three {A : Matrix (Fin 3) (Fin 3) ℝ} {l₁ l₂ l₃ : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) *
      (Polynomial.X - Polynomial.C l₃)) {z : ℂ}
    (hz : z ∈ complexifiedSpectrum (Matrix.toLin' A)) :
    z = (l₁ : ℂ) ∨ z = (l₂ : ℂ) ∨ z = (l₃ : ℂ) := by
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar] at hz
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
    mul_eq_zero, sub_eq_zero] at hz
  rcases hz with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private lemma real_mem_spectrum_of_charpoly_three {A : Matrix (Fin 3) (Fin 3) ℝ} {l₁ l₂ l₃ : ℝ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) *
      (Polynomial.X - Polynomial.C l₃)) :
    (l₁ : ℂ) ∈ complexifiedSpectrum (Matrix.toLin' A) ∧
      (l₂ : ℂ) ∈ complexifiedSpectrum (Matrix.toLin' A) ∧
      (l₃ : ℂ) ∈ complexifiedSpectrum (Matrix.toLin' A) := by
  simp only [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar, map_mul, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap, sub_self, zero_mul, mul_zero,
    true_and]

/-- Stable $p$-node $P^{sss}$: all three multipliers strictly inside the unit circle (`|lᵢ| < 1`).
-/
def IsPSSSPt (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) : Prop :=
  ∃ l₁ l₂ l₃ : ℝ, HasThreeRealMultipliers f p x l₁ l₂ l₃ ∧ |l₁| < 1 ∧ |l₂| < 1 ∧ |l₃| < 1

/-- Definitional unfolding of `IsPSSSPt`. -/
lemma isPSSSPt_def (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) :
    IsPSSSPt f p x = (∃ l₁ l₂ l₃ : ℝ, HasThreeRealMultipliers f p x l₁ l₂ l₃ ∧
      |l₁| < 1 ∧ |l₂| < 1 ∧ |l₃| < 1) := rfl

/-- Characterization of `IsPSSSPt`. -/
@[simp, grind =] lemma isPSSSPt_iff (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) :
    IsPSSSPt f p x ↔ ∃ l₁ l₂ l₃ : ℝ, HasThreeRealMultipliers f p x l₁ l₂ l₃ ∧
      |l₁| < 1 ∧ |l₂| < 1 ∧ |l₃| < 1 := Iff.rfl

/-- Period-doubled node-turned-saddle $P^{uss}$: radial & tangential multipliers stable
(`|rad| < 1`, `|tan| < 1`) and transversal doubling multiplier unstable (`1 < |dbl|`). -/
def IsPUSSPt (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) : Prop :=
  ∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
    |rad| < 1 ∧ |tan| < 1 ∧ 1 < |dbl|

/-- Definitional unfolding of `IsPUSSPt`. -/
lemma isPUSSPt_def (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) :
    IsPUSSPt f p x = (∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
      |rad| < 1 ∧ |tan| < 1 ∧ 1 < |dbl|) := rfl

/-- Characterization of `IsPUSSPt`. -/
@[simp, grind =] lemma isPUSSPt_iff (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) :
    IsPUSSPt f p x ↔ ∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
      |rad| < 1 ∧ |tan| < 1 ∧ 1 < |dbl| := Iff.rfl

/-- Tangential $p$-saddle $Q^{uss}$: radial & transversal multipliers stable (`|rad| < 1`,
`|dbl| < 1`) and tangential multiplier unstable (`1 < |tan|`). -/
def IsQUSSPt (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) : Prop :=
  ∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
    |rad| < 1 ∧ 1 < |tan| ∧ |dbl| < 1

/-- Definitional unfolding of `IsQUSSPt`. -/
lemma isQUSSPt_def (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) :
    IsQUSSPt f p x = (∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
      |rad| < 1 ∧ 1 < |tan| ∧ |dbl| < 1) := rfl

/-- Characterization of `IsQUSSPt`. -/
@[simp, grind =] lemma isQUSSPt_iff (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) :
    IsQUSSPt f p x ↔ ∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
      |rad| < 1 ∧ 1 < |tan| ∧ |dbl| < 1 := Iff.rfl

/-- Doubly unstable saddle $Q^{uus}$: radial multiplier stable (`|rad| < 1`) and both tangential
and transversal doubling multipliers unstable (`1 < |tan|`, `1 < |dbl|`). -/
def IsQUUSPt (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) : Prop :=
  ∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
    |rad| < 1 ∧ 1 < |tan| ∧ 1 < |dbl|

/-- Definitional unfolding of `IsQUUSPt`. -/
lemma isQUUSPt_def (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) :
    IsQUUSPt f p x = (∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
      |rad| < 1 ∧ 1 < |tan| ∧ 1 < |dbl|) := rfl

/-- Characterization of `IsQUUSPt`. -/
@[simp, grind =] lemma isQUUSPt_iff (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ) (x : Fin 3 → ℝ) :
    IsQUUSPt f p x ↔ ∃ rad tan dbl : ℝ, HasThreeRealMultipliers f p x rad tan dbl ∧
      |rad| < 1 ∧ 1 < |tan| ∧ 1 < |dbl| := Iff.rfl

/-- Every `IsPSSSPt` fixed point is discrete-time attracting (`IsDiscreteAttractingPt`). -/
theorem IsPSSSPt.isDiscreteAttractingPt {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ} {x : Fin 3 → ℝ}
    (h : IsPSSSPt f p x) : IsDiscreteAttractingPt (f^[p]) x := by
  rcases h with ⟨l₁, l₂, l₃, ⟨_, hfx, hdiff, hchar⟩, h1, h2, h3⟩
  refine ⟨hfx, hdiff, fun z hz ↦ ?_⟩
  rw [complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix] at hz
  rcases mem_spectrum_of_charpoly_three hchar hz with rfl | rfl | rfl <;>
    simpa [Complex.norm_real, Real.norm_eq_abs]

private lemma isDiscreteSaddlePt_of_three {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ} {x : Fin 3 → ℝ}
    {l₁ l₂ l₃ : ℝ} (hmult : HasThreeRealMultipliers f p x l₁ l₂ l₃)
    (hne1 : |l₁| ≠ 1) (hne2 : |l₂| ≠ 1) (hne3 : |l₃| ≠ 1)
    (hlt : |l₁| < 1 ∨ |l₂| < 1 ∨ |l₃| < 1) (hgt : 1 < |l₁| ∨ 1 < |l₂| ∨ 1 < |l₃|) :
    IsDiscreteSaddlePt (f^[p]) x := by
  rcases hmult with ⟨_, hfx, hdiff, hchar⟩
  obtain ⟨hm1, hm2, hm3⟩ := real_mem_spectrum_of_charpoly_three hchar
  refine ⟨hfx, hdiff, fun z hz ↦ ?_, ?_, ?_⟩
  · rw [complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix] at hz
    rcases mem_spectrum_of_charpoly_three hchar hz with rfl | rfl | rfl <;>
      simpa [Complex.norm_real, Real.norm_eq_abs]
  · rw [complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix]
    rcases hlt with h | h | h
    · exact ⟨(l₁ : ℂ), hm1, by simpa [Complex.norm_real, Real.norm_eq_abs] using h⟩
    · exact ⟨(l₂ : ℂ), hm2, by simpa [Complex.norm_real, Real.norm_eq_abs] using h⟩
    · exact ⟨(l₃ : ℂ), hm3, by simpa [Complex.norm_real, Real.norm_eq_abs] using h⟩
  · rw [complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix]
    rcases hgt with h | h | h
    · exact ⟨(l₁ : ℂ), hm1, by simpa [Complex.norm_real, Real.norm_eq_abs] using h⟩
    · exact ⟨(l₂ : ℂ), hm2, by simpa [Complex.norm_real, Real.norm_eq_abs] using h⟩
    · exact ⟨(l₃ : ℂ), hm3, by simpa [Complex.norm_real, Real.norm_eq_abs] using h⟩

/-- Every `IsPUSSPt` fixed point is a discrete-time saddle (`IsDiscreteSaddlePt`). -/
theorem IsPUSSPt.isDiscreteSaddlePt {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ} {x : Fin 3 → ℝ}
    (h : IsPUSSPt f p x) : IsDiscreteSaddlePt (f^[p]) x := by
  rcases h with ⟨r, t, d, hm, hr, ht, hd⟩
  exact isDiscreteSaddlePt_of_three hm hr.ne ht.ne hd.ne' (Or.inl hr) (Or.inr (Or.inr hd))

/-- Every `IsQUSSPt` fixed point is a discrete-time saddle (`IsDiscreteSaddlePt`). -/
theorem IsQUSSPt.isDiscreteSaddlePt {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ} {x : Fin 3 → ℝ}
    (h : IsQUSSPt f p x) : IsDiscreteSaddlePt (f^[p]) x := by
  rcases h with ⟨r, t, d, hm, hr, ht, hd⟩
  exact isDiscreteSaddlePt_of_three hm hr.ne ht.ne' hd.ne (Or.inl hr) (Or.inr (Or.inl ht))

/-- Every `IsQUUSPt` fixed point is a discrete-time saddle (`IsDiscreteSaddlePt`). -/
theorem IsQUUSPt.isDiscreteSaddlePt {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ} {x : Fin 3 → ℝ}
    (h : IsQUUSPt f p x) : IsDiscreteSaddlePt (f^[p]) x := by
  rcases h with ⟨r, t, d, hm, hr, ht, hd⟩
  exact isDiscreteSaddlePt_of_three hm hr.ne ht.ne' hd.ne' (Or.inl hr) (Or.inr (Or.inl ht))

/-- Resonant ICC Assumptions A1–A3 over a parameter region `U : Set ℝ` for a family
`f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ` along a period-`p` node branch `xNode` and saddle branch
`xSaddle`, with transversal period-doubling crossings at `μNode` and `μSaddle`:
- **A1**: positive radial contraction `0 < rad < 1` at both branches;
- **A2**: tangential contraction `0 < tanN < 1` at `xNode` and expansion `1 < tanS` at `xSaddle`;
- **A3**: negative transversal multipliers `dbl < 0` crossing `-1` strictly at `μNode` and
  `μSaddle`. -/
def ResonantICCHypotheses (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ)
    (xNode xSaddle : ℝ → Fin 3 → ℝ) (U : Set ℝ) (μNode μSaddle : ℝ) : Prop :=
  1 ≤ p ∧ μNode ∈ U ∧ μSaddle ∈ U ∧
    ∃ radN tanN dblN radS tanS dblS : ℝ → ℝ, ∀ μ ∈ U,
      HasThreeRealMultipliers (f μ) p (xNode μ) (radN μ) (tanN μ) (dblN μ) ∧
      HasThreeRealMultipliers (f μ) p (xSaddle μ) (radS μ) (tanS μ) (dblS μ) ∧
      (0 < radN μ ∧ radN μ < 1) ∧ (0 < radS μ ∧ radS μ < 1) ∧
      (0 < tanN μ ∧ tanN μ < 1) ∧ (1 < tanS μ) ∧
      (dblN μ < 0 ∧ (dblN μ < -1 ↔ μNode < μ) ∧ (-1 < dblN μ ↔ μ < μNode)) ∧
      (dblS μ < 0 ∧ (dblS μ < -1 ↔ μSaddle < μ) ∧ (-1 < dblS μ ↔ μ < μSaddle))

/-- Definitional unfolding of `ResonantICCHypotheses`. -/
lemma resonantICCHypotheses_def (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℕ)
    (xNode xSaddle : ℝ → Fin 3 → ℝ) (U : Set ℝ) (μNode μSaddle : ℝ) :
    ResonantICCHypotheses f p xNode xSaddle U μNode μSaddle =
      (1 ≤ p ∧ μNode ∈ U ∧ μSaddle ∈ U ∧
        ∃ radN tanN dblN radS tanS dblS : ℝ → ℝ, ∀ μ ∈ U,
          HasThreeRealMultipliers (f μ) p (xNode μ) (radN μ) (tanN μ) (dblN μ) ∧
          HasThreeRealMultipliers (f μ) p (xSaddle μ) (radS μ) (tanS μ) (dblS μ) ∧
          (0 < radN μ ∧ radN μ < 1) ∧ (0 < radS μ ∧ radS μ < 1) ∧
          (0 < tanN μ ∧ tanN μ < 1) ∧ (1 < tanS μ) ∧
          (dblN μ < 0 ∧ (dblN μ < -1 ↔ μNode < μ) ∧ (-1 < dblN μ ↔ μ < μNode)) ∧
          (dblS μ < 0 ∧ (dblS μ < -1 ↔ μSaddle < μ) ∧ (-1 < dblS μ ↔ μ < μSaddle))) := rfl

private lemma abs_lt_one_of_neg_gt_neg_one {x : ℝ} (h0 : x < 0) (hm1 : -1 < x) : |x| < 1 := by
  rw [abs_of_neg h0]; linarith

private lemma one_lt_abs_of_lt_neg_one {x : ℝ} (hm1 : x < -1) : 1 < |x| := by
  rw [abs_of_neg (by linarith)]; linarith

/-- **Pre-bifurcation regime**: for `μ ∈ U` with `μ < μNode` and `μ < μSaddle`, `xNode μ` is
`IsPSSSPt` (hence discrete-time attracting) and `xSaddle μ` is `IsQUSSPt` (hence a discrete-time
saddle). -/
theorem resonantICC_preBifurcation {f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ}
    {xNode xSaddle : ℝ → Fin 3 → ℝ} {U : Set ℝ} {μNode μSaddle μ : ℝ}
    (hhyp : ResonantICCHypotheses f p xNode xSaddle U μNode μSaddle)
    (hμ : μ ∈ U) (hN : μ < μNode) (hS : μ < μSaddle) :
    IsPSSSPt (f μ) p (xNode μ) ∧ IsDiscreteAttractingPt ((f μ)^[p]) (xNode μ) ∧
      IsQUSSPt (f μ) p (xSaddle μ) ∧ IsDiscreteSaddlePt ((f μ)^[p]) (xSaddle μ) := by
  rcases hhyp with ⟨_, _, _, radN, tanN, dblN, radS, tanS, dblS, h⟩
  obtain ⟨hmN, hmS, ⟨hrN0, hrN1⟩, ⟨hrS0, hrS1⟩, ⟨htN0, htN1⟩, htS,
    ⟨hdN0, _, hdNgt⟩, ⟨hdS0, _, hdSgt⟩⟩ := h μ hμ
  have hP : IsPSSSPt (f μ) p (xNode μ) :=
    ⟨radN μ, tanN μ, dblN μ, hmN, abs_lt.mpr ⟨by linarith, hrN1⟩,
      abs_lt.mpr ⟨by linarith, htN1⟩, abs_lt_one_of_neg_gt_neg_one hdN0 (hdNgt.mpr hN)⟩
  have hQ : IsQUSSPt (f μ) p (xSaddle μ) :=
    ⟨radS μ, tanS μ, dblS μ, hmS, abs_lt.mpr ⟨by linarith, hrS1⟩,
      lt_abs.mpr (Or.inl htS), abs_lt_one_of_neg_gt_neg_one hdS0 (hdSgt.mpr hS)⟩
  exact ⟨hP, hP.isDiscreteAttractingPt, hQ, hQ.isDiscreteSaddlePt⟩

/-- **Scenario 1 (saddle doubles first), intermediate stage (b)**: when `μSaddle < μ < μNode`,
`xSaddle μ` becomes doubly unstable `IsQUUSPt` while `xNode μ` remains stable `IsPSSSPt`. -/
theorem resonantICC_saddleDoublesFirst_stage_b {f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ}
    {xNode xSaddle : ℝ → Fin 3 → ℝ} {U : Set ℝ} {μNode μSaddle μ : ℝ}
    (hhyp : ResonantICCHypotheses f p xNode xSaddle U μNode μSaddle)
    (hμ : μ ∈ U) (hS : μSaddle < μ) (hN : μ < μNode) :
    IsPSSSPt (f μ) p (xNode μ) ∧ IsDiscreteAttractingPt ((f μ)^[p]) (xNode μ) ∧
      IsQUUSPt (f μ) p (xSaddle μ) ∧ IsDiscreteSaddlePt ((f μ)^[p]) (xSaddle μ) := by
  rcases hhyp with ⟨_, _, _, radN, tanN, dblN, radS, tanS, dblS, h⟩
  obtain ⟨hmN, hmS, ⟨hrN0, hrN1⟩, ⟨hrS0, hrS1⟩, ⟨htN0, htN1⟩, htS,
    ⟨hdN0, _, hdNgt⟩, ⟨_, hdSlt, _⟩⟩ := h μ hμ
  have hP : IsPSSSPt (f μ) p (xNode μ) :=
    ⟨radN μ, tanN μ, dblN μ, hmN, abs_lt.mpr ⟨by linarith, hrN1⟩,
      abs_lt.mpr ⟨by linarith, htN1⟩, abs_lt_one_of_neg_gt_neg_one hdN0 (hdNgt.mpr hN)⟩
  have hQ : IsQUUSPt (f μ) p (xSaddle μ) :=
    ⟨radS μ, tanS μ, dblS μ, hmS, abs_lt.mpr ⟨by linarith, hrS1⟩,
      lt_abs.mpr (Or.inl htS), one_lt_abs_of_lt_neg_one (hdSlt.mpr hS)⟩
  exact ⟨hP, hP.isDiscreteAttractingPt, hQ, hQ.isDiscreteSaddlePt⟩

/-- **Scenario 1 (saddle doubles first), post-bifurcation stage (f)**: when `μNode < μ` and
`μSaddle < μ`, `xNode μ` becomes `IsPUSSPt` and `xSaddle μ` is `IsQUUSPt`. -/
theorem resonantICC_saddleDoublesFirst_stage_f {f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ}
    {xNode xSaddle : ℝ → Fin 3 → ℝ} {U : Set ℝ} {μNode μSaddle μ : ℝ}
    (hhyp : ResonantICCHypotheses f p xNode xSaddle U μNode μSaddle)
    (hμ : μ ∈ U) (hN : μNode < μ) (hS : μSaddle < μ) :
    IsPUSSPt (f μ) p (xNode μ) ∧ IsDiscreteSaddlePt ((f μ)^[p]) (xNode μ) ∧
      IsQUUSPt (f μ) p (xSaddle μ) ∧ IsDiscreteSaddlePt ((f μ)^[p]) (xSaddle μ) := by
  rcases hhyp with ⟨_, _, _, radN, tanN, dblN, radS, tanS, dblS, h⟩
  obtain ⟨hmN, hmS, ⟨hrN0, hrN1⟩, ⟨hrS0, hrS1⟩, ⟨htN0, htN1⟩, htS,
    ⟨_, hdNlt, _⟩, ⟨_, hdSlt, _⟩⟩ := h μ hμ
  have hP : IsPUSSPt (f μ) p (xNode μ) :=
    ⟨radN μ, tanN μ, dblN μ, hmN, abs_lt.mpr ⟨by linarith, hrN1⟩,
      abs_lt.mpr ⟨by linarith, htN1⟩, one_lt_abs_of_lt_neg_one (hdNlt.mpr hN)⟩
  have hQ : IsQUUSPt (f μ) p (xSaddle μ) :=
    ⟨radS μ, tanS μ, dblS μ, hmS, abs_lt.mpr ⟨by linarith, hrS1⟩,
      lt_abs.mpr (Or.inl htS), one_lt_abs_of_lt_neg_one (hdSlt.mpr hS)⟩
  exact ⟨hP, hP.isDiscreteSaddlePt, hQ, hQ.isDiscreteSaddlePt⟩

/-- **Scenario 2 (node doubles first), intermediate stage (d)**: when `μNode < μ < μSaddle`,
`xNode μ` period-doubles first into `IsPUSSPt` while `xSaddle μ` remains `IsQUSSPt`. -/
theorem resonantICC_nodeDoublesFirst_stage_d {f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ}
    {xNode xSaddle : ℝ → Fin 3 → ℝ} {U : Set ℝ} {μNode μSaddle μ : ℝ}
    (hhyp : ResonantICCHypotheses f p xNode xSaddle U μNode μSaddle)
    (hμ : μ ∈ U) (hN : μNode < μ) (hS : μ < μSaddle) :
    IsPUSSPt (f μ) p (xNode μ) ∧ IsDiscreteSaddlePt ((f μ)^[p]) (xNode μ) ∧
      IsQUSSPt (f μ) p (xSaddle μ) ∧ IsDiscreteSaddlePt ((f μ)^[p]) (xSaddle μ) := by
  rcases hhyp with ⟨_, _, _, radN, tanN, dblN, radS, tanS, dblS, h⟩
  obtain ⟨hmN, hmS, ⟨hrN0, hrN1⟩, ⟨hrS0, hrS1⟩, ⟨htN0, htN1⟩, htS,
    ⟨_, hdNlt, _⟩, ⟨hdS0, _, hdSgt⟩⟩ := h μ hμ
  have hP : IsPUSSPt (f μ) p (xNode μ) :=
    ⟨radN μ, tanN μ, dblN μ, hmN, abs_lt.mpr ⟨by linarith, hrN1⟩,
      abs_lt.mpr ⟨by linarith, htN1⟩, one_lt_abs_of_lt_neg_one (hdNlt.mpr hN)⟩
  have hQ : IsQUSSPt (f μ) p (xSaddle μ) :=
    ⟨radS μ, tanS μ, dblS μ, hmS, abs_lt.mpr ⟨by linarith, hrS1⟩,
      lt_abs.mpr (Or.inl htS), abs_lt_one_of_neg_gt_neg_one hdS0 (hdSgt.mpr hS)⟩
  exact ⟨hP, hP.isDiscreteSaddlePt, hQ, hQ.isDiscreteSaddlePt⟩

/-- **Scenario 2 (node doubles first), post-bifurcation stage (f)**: when `μNode < μ` and
`μSaddle < μ`, `xNode μ` is `IsPUSSPt` and `xSaddle μ` becomes `IsQUUSPt`. -/
theorem resonantICC_nodeDoublesFirst_stage_f {f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ}
    {xNode xSaddle : ℝ → Fin 3 → ℝ} {U : Set ℝ} {μNode μSaddle μ : ℝ}
    (hhyp : ResonantICCHypotheses f p xNode xSaddle U μNode μSaddle)
    (hμ : μ ∈ U) (hN : μNode < μ) (hS : μSaddle < μ) :
    IsPUSSPt (f μ) p (xNode μ) ∧ IsDiscreteSaddlePt ((f μ)^[p]) (xNode μ) ∧
      IsQUUSPt (f μ) p (xSaddle μ) ∧ IsDiscreteSaddlePt ((f μ)^[p]) (xSaddle μ) :=
  resonantICC_saddleDoublesFirst_stage_f hhyp hμ hN hS

/-- Explicit degree-3 polynomial 3D map family on `ℝ³` possessing a fixed invariant circle with
node `(1, 0, 0)` and saddle `(-1, 0, 0)`, whose transversal doubling order flips with the sign of
`δ`. -/
noncomputable def resonantScenarioMap (δ μ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 - (1 / 4) * (x 0 ^ 2 + x 1 ^ 2 - 1) * x 0,
    (1 - (1 / 4) * x 0) * x 1,
    -(μ + δ * x 0) * x 2 + x 2 ^ 3]

/-- Definitional unfolding of `resonantScenarioMap`. -/
lemma resonantScenarioMap_def (δ μ : ℝ) (x : Fin 3 → ℝ) :
    resonantScenarioMap δ μ x =
      ![x 0 - (1 / 4) * (x 0 ^ 2 + x 1 ^ 2 - 1) * x 0,
        (1 - (1 / 4) * x 0) * x 1,
        -(μ + δ * x 0) * x 2 + x 2 ^ 3] := rfl

private lemma resonantScenarioMap_hasFDerivAt (δ μ : ℝ) (x₀ : Fin 3 → ℝ) (hx1 : x₀ 1 = 0)
    (hx2 : x₀ 2 = 0) :
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1 - (1 / 4) * (3 * x₀ 0 ^ 2 - 1), 0, 0;
        0, 1 - (1 / 4) * x₀ 0, 0;
        0, 0, -(μ + δ * x₀ 0)]
    HasFDerivAt (resonantScenarioMap δ μ) (Matrix.toLin' J).toContinuousLinearMap x₀ := by
  intro J
  have hx0d : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
  have hx1d : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
  have hx2d : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2).hasFDerivAt
  have hsq0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0 * x 0)
      (x₀ 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 +
        x₀ 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0) x₀ :=
    hx0d.mul hx0d
  have hsq1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1 * x 1)
      (x₀ 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1 +
        x₀ 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1) x₀ :=
    hx1d.mul hx1d
  have hrad := ((hsq0.add hsq1).sub_const 1).const_mul (1 / 4 : ℝ)
  have hc0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 0)
      ((1 - (1 / 4) * (3 * x₀ 0 ^ 2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0) x₀ := by
    have hfn : (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 0) =
        fun x ↦ x 0 - 1 / 4 * (x 0 * x 0 + x 1 * x 1 - 1) * x 0 :=
      funext fun x ↦ by simp only [resonantScenarioMap_def, Matrix.cons_val_zero]; ring
    rw [hfn]
    refine (hx0d.sub (hrad.mul hx0d)).congr_fderiv ?_
    ext v; simp [hx1]; ring
  have hc1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 1)
      ((1 - (1 / 4) * x₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1) x₀ := by
    have hfn : (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 1) =
        fun x ↦ (1 - 1 / 4 * x 0) * x 1 :=
      funext fun x ↦ by
        simp only [resonantScenarioMap_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hfn]
    have hlin := (hasFDerivAt_const (1 : ℝ) x₀).sub (hx0d.const_mul (1 / 4 : ℝ))
    refine (hlin.mul hx1d).congr_fderiv ?_
    ext v; simp [hx1]
  have hc2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 2)
      (-(μ + δ * x₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2) x₀ := by
    have hsq2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2 * x 2)
        (x₀ 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2 +
          x₀ 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2) x₀ :=
      hx2d.mul hx2d
    have hcub := hsq2.mul hx2d
    have hcoef := (hasFDerivAt_const μ x₀).add (hx0d.const_mul δ)
    have hlin := (hcoef.neg).mul hx2d
    have hfn : (fun x : Fin 3 → ℝ ↦ resonantScenarioMap δ μ x 2) =
        fun x ↦ -(μ + δ * x 0) * x 2 + (x 2 * x 2) * x 2 :=
      funext fun x ↦ by
        simp only [resonantScenarioMap_def, Matrix.cons_val]
        ring
    rw [hfn]
    refine (hlin.add hcub).congr_fderiv ?_
    ext v; simp [hx2]
  have hpi : HasFDerivAt (resonantScenarioMap δ μ)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => (1 - (1 / 4) * (3 * x₀ 0 ^ 2 - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
        | 1 => (1 - (1 / 4) * x₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
        | 2 => -(μ + δ * x₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2) x₀ :=
    hasFDerivAt_pi.mpr fun i : Fin 3 ↦ match i with | 0 => hc0 | 1 => hc1 | 2 => hc2
  refine hpi.congr_fderiv ?_
  ext v i; fin_cases i <;>
    simp [J, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma charpoly_diag3 (a b c : ℝ) :
    (!![a, 0, 0; 0, b, 0; 0, 0, c] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c) := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma resonantScenarioMap_hypotheses {δ : ℝ} (hδ : |δ| ≤ 1 / 4) :
    ResonantICCHypotheses (resonantScenarioMap δ) 1 (fun _ ↦ ![1, 0, 0]) (fun _ ↦ ![-1, 0, 0])
      (Set.Ioo (1 / 2) (3 / 2)) (1 - δ) (1 + δ) := by
  have hδb := abs_le.mp hδ
  refine ⟨le_rfl, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    fun _ ↦ 1 / 2, fun _ ↦ 3 / 4, fun μ ↦ -(μ + δ),
    fun _ ↦ 1 / 2, fun _ ↦ 5 / 4, fun μ ↦ -(μ - δ), fun μ ⟨hμ0, hμ1⟩ ↦ ?_⟩
  have hN_fix : (resonantScenarioMap δ μ)^[1] ![1, 0, 0] = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [resonantScenarioMap]
  have hS_fix : (resonantScenarioMap δ μ)^[1] ![-1, 0, 0] = ![-1, 0, 0] := by
    ext i; fin_cases i <;> simp [resonantScenarioMap]
  have hN_fd := resonantScenarioMap_hasFDerivAt δ μ ![1, 0, 0] rfl rfl
  have hS_fd := resonantScenarioMap_hasFDerivAt δ μ ![-1, 0, 0] rfl rfl
  have hN_jac : jacobianMatrix ((resonantScenarioMap δ μ)^[1]) ![1, 0, 0] =
      !![1 / 2, 0, 0; 0, 3 / 4, 0; 0, 0, -(μ + δ)] := by
    rw [Function.iterate_one, jacobianMatrix_eq_of_hasFDerivAt hN_fd]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one]
  have hS_jac : jacobianMatrix ((resonantScenarioMap δ μ)^[1]) ![-1, 0, 0] =
      !![1 / 2, 0, 0; 0, 5 / 4, 0; 0, 0, -(μ - δ)] := by
    rw [Function.iterate_one, jacobianMatrix_eq_of_hasFDerivAt hS_fd]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one]
    ring
  refine ⟨⟨le_rfl, hN_fix, hN_fd.differentiableAt, hN_jac ▸ charpoly_diag3 _ _ _⟩,
    ⟨le_rfl, hS_fix, hS_fd.differentiableAt, hS_jac ▸ charpoly_diag3 _ _ _⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩,
    ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩⟩

/-- **Non-vacuity witness (Scenario 1, saddle doubles first)**: `resonantScenarioMap (-1/8)`
satisfies `ResonantICCHypotheses` on `Ioo (1/2) (3/2)` with `μSaddle = 7/8 < 9/8 = μNode`,
witnessing pre-bifurcation (`μ = 3/4`), intermediate stage (b) (`μ = 1`), and post-bifurcation
stage (f) (`μ = 5/4`). -/
theorem nonvacuity_saddleDoublesFirst :
    let f := resonantScenarioMap (-1 / 8)
    let xNode : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let xSaddle : ℝ → Fin 3 → ℝ := fun _ ↦ ![-1, 0, 0]
    let U : Set ℝ := Set.Ioo (1 / 2) (3 / 2)
    let μNode : ℝ := 9 / 8
    let μSaddle : ℝ := 7 / 8
    ResonantICCHypotheses f 1 xNode xSaddle U μNode μSaddle ∧
      μSaddle < μNode ∧
      IsPSSSPt (f (3 / 4)) 1 (xNode (3 / 4)) ∧
      IsQUSSPt (f (3 / 4)) 1 (xSaddle (3 / 4)) ∧
      IsPSSSPt (f 1) 1 (xNode 1) ∧
      IsQUUSPt (f 1) 1 (xSaddle 1) ∧
      IsPUSSPt (f (5 / 4)) 1 (xNode (5 / 4)) ∧
      IsQUUSPt (f (5 / 4)) 1 (xSaddle (5 / 4)) := by
  have hh : ResonantICCHypotheses (resonantScenarioMap (-1 / 8)) 1
      (fun _ ↦ ![1, 0, 0]) (fun _ ↦ ![-1, 0, 0]) (Set.Ioo (1 / 2) (3 / 2))
      (1 - (-1 / 8)) (1 + (-1 / 8)) :=
    resonantScenarioMap_hypotheses (by norm_num)
  have hh' : ResonantICCHypotheses (resonantScenarioMap (-1 / 8)) 1
      (fun _ ↦ ![1, 0, 0]) (fun _ ↦ ![-1, 0, 0]) (Set.Ioo (1 / 2) (3 / 2))
      (9 / 8) (7 / 8) := by
    convert hh using 2 <;> norm_num
  have hpre := resonantICC_preBifurcation (μ := 3 / 4) hh' ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  have hmid := resonantICC_saddleDoublesFirst_stage_b (μ := 1) hh' ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  have hpost := resonantICC_saddleDoublesFirst_stage_f (μ := 5 / 4) hh' ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  exact ⟨hh', by norm_num, hpre.1, hpre.2.2.1, hmid.1, hmid.2.2.1, hpost.1, hpost.2.2.1⟩

/-- **Non-vacuity witness (Scenario 2, node doubles first)**: `resonantScenarioMap (1/8)`
satisfies `ResonantICCHypotheses` on `Ioo (1/2) (3/2)` with `μNode = 7/8 < 9/8 = μSaddle`,
witnessing pre-bifurcation (`μ = 3/4`), intermediate stage (d) (`μ = 1`), and post-bifurcation
stage (f) (`μ = 5/4`). -/
theorem nonvacuity_nodeDoublesFirst :
    let f := resonantScenarioMap (1 / 8)
    let xNode : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let xSaddle : ℝ → Fin 3 → ℝ := fun _ ↦ ![-1, 0, 0]
    let U : Set ℝ := Set.Ioo (1 / 2) (3 / 2)
    let μNode : ℝ := 7 / 8
    let μSaddle : ℝ := 9 / 8
    ResonantICCHypotheses f 1 xNode xSaddle U μNode μSaddle ∧
      μNode < μSaddle ∧
      IsPSSSPt (f (3 / 4)) 1 (xNode (3 / 4)) ∧
      IsQUSSPt (f (3 / 4)) 1 (xSaddle (3 / 4)) ∧
      IsPUSSPt (f 1) 1 (xNode 1) ∧
      IsQUSSPt (f 1) 1 (xSaddle 1) ∧
      IsPUSSPt (f (5 / 4)) 1 (xNode (5 / 4)) ∧
      IsQUUSPt (f (5 / 4)) 1 (xSaddle (5 / 4)) := by
  have hh : ResonantICCHypotheses (resonantScenarioMap (1 / 8)) 1
      (fun _ ↦ ![1, 0, 0]) (fun _ ↦ ![-1, 0, 0]) (Set.Ioo (1 / 2) (3 / 2))
      (1 - (1 / 8)) (1 + (1 / 8)) :=
    resonantScenarioMap_hypotheses (by norm_num)
  have hh' : ResonantICCHypotheses (resonantScenarioMap (1 / 8)) 1
      (fun _ ↦ ![1, 0, 0]) (fun _ ↦ ![-1, 0, 0]) (Set.Ioo (1 / 2) (3 / 2))
      (7 / 8) (9 / 8) := by
    convert hh using 2 <;> norm_num
  have hpre := resonantICC_preBifurcation (μ := 3 / 4) hh' ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  have hmid := resonantICC_nodeDoublesFirst_stage_d (μ := 1) hh' ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  have hpost := resonantICC_nodeDoublesFirst_stage_f (μ := 5 / 4) hh' ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  exact ⟨hh', by norm_num, hpre.1, hpre.2.2.1, hmid.1, hmid.2.2.1, hpost.1, hpost.2.2.1⟩

end ResonantICCScenarios

/-! ### Section 5: Saddle-focus ICC obstruction -/

section SaddleFocusObstruction

/-- A 3D Jacobian matrix `A` is of **saddle-focus** type with real eigenvalue `lamR` and complex
conjugate pair `α ± i β` (`β ≠ 0`) when its characteristic polynomial factors as
`(X - C lamR) * ((X - C α)^2 + C (β^2))`. -/
def IsSaddleFocusJacobian (A : Matrix (Fin 3) (Fin 3) ℝ) (lamR α β : ℝ) : Prop :=
  β ≠ 0 ∧ A.charpoly =
    (Polynomial.X - Polynomial.C lamR) *
      ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2))

/-- Definitional unfolding of `IsSaddleFocusJacobian`. -/
lemma isSaddleFocusJacobian_def (A : Matrix (Fin 3) (Fin 3) ℝ) (lamR α β : ℝ) :
    IsSaddleFocusJacobian A lamR α β =
      (β ≠ 0 ∧ A.charpoly =
        (Polynomial.X - Polynomial.C lamR) *
          ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2))) := rfl

/-- Characterization of `IsSaddleFocusJacobian`. -/
@[simp, grind =] lemma isSaddleFocusJacobian_iff (A : Matrix (Fin 3) (Fin 3) ℝ) (lamR α β : ℝ) :
    IsSaddleFocusJacobian A lamR α β ↔
      β ≠ 0 ∧ A.charpoly =
        (Polynomial.X - Polynomial.C lamR) *
          ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)) := Iff.rfl

/-- Every real eigenvalue `r` of a saddle-focus Jacobian `A` equals the unique real eigenvalue
`lamR`. -/
theorem real_eigenvalue_eq_of_isSaddleFocusJacobian {A : Matrix (Fin 3) (Fin 3) ℝ}
    {lamR α β r : ℝ} (hsf : IsSaddleFocusJacobian A lamR α β)
    (hr : (r : ℂ) ∈ complexifiedSpectrum (Matrix.toLin' A)) : r = lamR := by
  rcases hsf with ⟨hβ, hchar⟩
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar] at hr
  simp only [map_mul, map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, mul_eq_zero] at hr
  rcases hr with h1 | h2
  · have hre := congrArg Complex.re h1
    simpa [sub_eq_zero] using hre
  · have hre := congrArg Complex.re h2
    have hreal : (r - α) ^ 2 + β ^ 2 = 0 := by
      simpa [sq, Complex.mul_re, Complex.add_re, Complex.sub_re] using hre
    have hpos : 0 < (r - α) ^ 2 + β ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hβ)
    linarith

private lemma jacobianMatrix_mulVec_of_invariance {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ}
    {γ : ℝ → Fin 3 → ℝ} {τ : ℝ → ℝ} {v₀ : Fin 3 → ℝ} {c : ℝ}
    (hdiff : DifferentiableAt ℝ (f^[p]) (γ 0))
    (hγ : HasDerivAt γ v₀ 0) (hτ : HasDerivAt τ c 0)
    (hinv : (fun t ↦ (f^[p]) (γ t)) =ᶠ[𝓝 0] (fun t ↦ γ (τ t))) (hτ0 : τ 0 = 0) :
    jacobianMatrix (f^[p]) (γ 0) *ᵥ v₀ = c • v₀ := by
  have h1 : HasDerivAt (fun t ↦ (f^[p]) (γ t)) (fderiv ℝ (f^[p]) (γ 0) v₀) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hγ' : HasDerivAt γ v₀ (τ 0) := by rwa [hτ0]
  have h2 : HasDerivAt (fun t ↦ γ (τ t)) (c • v₀) 0 :=
    hγ'.scomp 0 hτ
  have h1' : HasDerivAt (fun t ↦ γ (τ t)) (fderiv ℝ (f^[p]) (γ 0) v₀) 0 :=
    h1.congr_of_eventuallyEq hinv.symm
  have heq : fderiv ℝ (f^[p]) (γ 0) v₀ = c • v₀ := h1'.unique h2
  rw [← Matrix.toLin'_apply, toLin'_jacobianMatrix]
  exact heq

/-- **Tangency vs. doubling obstruction**: no $C^1$ invariant curve through a period-`p` point
with forward parameterization (`τ'(0) = lamTan > 0`) can be tangent to a real period-doubling
eigendirection (`lamDbl < 0`). -/
theorem not_exists_smooth_invariant_curve_tangent_to_doubling
    {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ} {γ : ℝ → Fin 3 → ℝ} {τ : ℝ → ℝ}
    {v₀ : Fin 3 → ℝ} {lamDbl lamTan : ℝ}
    (hdiff : DifferentiableAt ℝ (f^[p]) (γ 0))
    (hγ : HasDerivAt γ v₀ 0) (hv₀ : v₀ ≠ 0)
    (hτ : HasDerivAt τ lamTan 0) (hτ0 : τ 0 = 0) (htan : 0 < lamTan)
    (hinv : (fun t ↦ (f^[p]) (γ t)) =ᶠ[𝓝 0] (fun t ↦ γ (τ t)))
    (hdbl_vec : jacobianMatrix (f^[p]) (γ 0) *ᵥ v₀ = lamDbl • v₀) (hdbl : lamDbl < 0) :
    False := by
  have hmul := jacobianMatrix_mulVec_of_invariance hdiff hγ hτ hinv hτ0
  have heq : lamDbl • v₀ = lamTan • v₀ := hdbl_vec.symm.trans hmul
  have hlam : lamDbl = lamTan := smul_left_injective ℝ hv₀ heq
  linarith

/-- **Saddle-focus ICC obstruction**: if `jacobianMatrix (f^[p]) (γ 0)` is of saddle-focus type
with negative real eigenvalue `lamR < 0` (the period-doubling direction, while the other two
eigenvalues are complex conjugate focus directions), then no $C^1$ curve `γ` locally invariant
under `f^[p]` with forward parameterization `τ'(0) > 0` can pass through `γ 0`. -/
theorem not_exists_smooth_invariant_curve_of_saddleFocus_neg_real
    {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ} {γ : ℝ → Fin 3 → ℝ} {τ : ℝ → ℝ}
    {v₀ : Fin 3 → ℝ} {lamR α β lamTan : ℝ}
    (hsf : IsSaddleFocusJacobian (jacobianMatrix (f^[p]) (γ 0)) lamR α β) (hlamR : lamR < 0)
    (hdiff : DifferentiableAt ℝ (f^[p]) (γ 0))
    (hγ : HasDerivAt γ v₀ 0) (hv₀ : v₀ ≠ 0)
    (hτ : HasDerivAt τ lamTan 0) (hτ0 : τ 0 = 0) (htan : 0 < lamTan)
    (hinv : (fun t ↦ (f^[p]) (γ t)) =ᶠ[𝓝 0] (fun t ↦ γ (τ t))) :
    False := by
  have hmul := jacobianMatrix_mulVec_of_invariance hdiff hγ hτ hinv hτ0
  have hspec : (lamTan : ℂ) ∈ complexifiedSpectrum (Matrix.toLin' (jacobianMatrix (f^[p]) (γ 0))) :=
    (real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec _ _).mpr ⟨v₀, hv₀, hmul⟩
  have heq := real_eigenvalue_eq_of_isSaddleFocusJacobian hsf hspec
  linarith

/-- Concrete $3 \times 3$ saddle-focus Jacobian matrix witness with negative real eigenvalue
`-99/100` and complex conjugate pair `1/2 ± i/2`. -/
theorem saddleFocusLinearMap_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      !![-(99 / 100 : ℝ), 0, 0; 0, 1 / 2, -(1 / 2); 0, 1 / 2, 1 / 2]
    IsSaddleFocusJacobian A (-(99 / 100)) (1 / 2) (1 / 2) := by
  intro A
  refine ⟨by norm_num, Polynomial.funext fun t ↦ ?_⟩
  rw [Matrix.eval_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Matrix.det_fin_three, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end SaddleFocusObstruction

end Papers.arxiv_2509_12943
