/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Local energy decay for 2-D
   wave equations with variable coefficients", arXiv:2509.13640,
   https://arxiv.org/abs/2509.13640, DOI: https://doi.org/10.1016/j.jmaa.2026.130554. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Wave.LightCone
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Standing Assumptions, Function Norms, and 2-D Wave Foundations (`arXiv:2509.13640`, §1)

Standing hypotheses `(I-1)`, `BC¹`, `(K-1)`–`(K-5)`, `L¹`/`L²`/`L^∞` norms on `ℝ²`, total and
localized energies `E_u(t)`, `E_{u,R}(t)`, supremum wavespeed `k₁`, and 2-D specializations of
finite propagation speed and energy conservation for `∂ₜ² u - div (K ∇ u) = 0`.

## Main declarations

- `Papers.arxiv_2509_13640.E2`: Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2509_13640.l2Norm`, `Papers.arxiv_2509_13640.l1Norm`,
  `Papers.arxiv_2509_13640.linfNorm`, `Papers.arxiv_2509_13640.gradLinfNorm`.
- `Papers.arxiv_2509_13640.totalEnergy`, `Papers.arxiv_2509_13640.localEnergy`,
  `Papers.arxiv_2509_13640.energyDensity`, `Papers.arxiv_2509_13640.supWaveSpeed`.
- `Papers.arxiv_2509_13640.HasInitialData`, `Papers.arxiv_2509_13640.IsBC1`,
  `Papers.arxiv_2509_13640.HasK1`, `Papers.arxiv_2509_13640.HasK2`,
  `Papers.arxiv_2509_13640.HasK3`, `Papers.arxiv_2509_13640.HasK4`,
  `Papers.arxiv_2509_13640.HasK5`.
- `Papers.arxiv_2509_13640.energy_conserved`, `Papers.arxiv_2509_13640.finite_prop_speed`,
  `Papers.arxiv_2509_13640.finite_prop_speed_timeAntideriv`,
  `Papers.arxiv_2509_13640.timeAntideriv_energy_eq`,
  `Papers.arxiv_2509_13640.l2Norm_timeDeriv_le_sqrt_two_energy`.

## Source correspondence

`2025-local_decay.tex`, Section 1 (`\eqref{0eqn}`–`\eqref{I-1}`,
`BC¹`, `(K-1)`–`(K-3)`), Section 4 (`(K-4)`), and Section 5 (`(K-5)`).

## Formalization Notes

None in Section 1. See `README.md#formalization-notes` for Sections 2 (`psi` and Lemma N10).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13640

open Filter InnerProductSpace MeasureTheory Metric Set Topology VariableWave
open scoped ContDiff Gradient RealInnerProductSpace

/-- The two-dimensional Euclidean plane `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

section NormsAndEnergies

/-- The `L²(ℝ²)` norm `‖f‖ := (∫ |f x|² dx)^(1/2)`. -/
def l2Norm (f : E2 → ℝ) : ℝ :=
  Real.sqrt (∫ x, f x ^ 2)

theorem l2Norm_def (f : E2 → ℝ) :
    l2Norm f = Real.sqrt (∫ x, f x ^ 2) := by
  rw [l2Norm]

theorem l2Norm_nonneg (f : E2 → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

theorem l2Norm_sq (f : E2 → ℝ) : l2Norm f ^ 2 = ∫ x, f x ^ 2 := by
  rw [l2Norm_def, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg (f x))]

@[simp, grind =]
theorem l2Norm_zero : l2Norm (0 : E2 → ℝ) = 0 := by
  simp [l2Norm]

theorem l2Norm_neg (f : E2 → ℝ) : l2Norm (-f) = l2Norm f := by
  simp [l2Norm]

/-- The `L¹(ℝ²)` norm `‖f‖₁ := ∫ |f x| dx`. -/
def l1Norm (f : E2 → ℝ) : ℝ :=
  ∫ x, |f x|

theorem l1Norm_def (f : E2 → ℝ) : l1Norm f = ∫ x, |f x| := by
  rw [l1Norm]

theorem l1Norm_nonneg (f : E2 → ℝ) : 0 ≤ l1Norm f :=
  integral_nonneg fun x ↦ abs_nonneg (f x)

@[simp, grind =]
theorem l1Norm_zero : l1Norm (0 : E2 → ℝ) = 0 := by
  simp [l1Norm]

theorem l1Norm_neg (f : E2 → ℝ) : l1Norm (-f) = l1Norm f := by
  simp [l1Norm, abs_neg]

/-- The supremum norm `‖f‖_∞ := sup_{x ∈ ℝ²} |f x|` on `ℝ²`. -/
def linfNorm (f : E2 → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |f x|)

theorem linfNorm_def (f : E2 → ℝ) :
    linfNorm f = sSup (Set.range fun x ↦ |f x|) := by
  rw [linfNorm]

theorem abs_apply_le_linfNorm {f : E2 → ℝ} (hb : BddAbove (Set.range fun x ↦ |f x|))
    (x : E2) : |f x| ≤ linfNorm f :=
  le_csSup hb (mem_range_self x)

theorem linfNorm_nonneg {f : E2 → ℝ} (hb : BddAbove (Set.range fun x ↦ |f x|)) :
    0 ≤ linfNorm f :=
  (abs_nonneg (f 0)).trans (abs_apply_le_linfNorm hb 0)

@[simp, grind =]
theorem linfNorm_zero : linfNorm (0 : E2 → ℝ) = 0 := by
  simp [linfNorm]

/-- The spatial gradient supremum norm `‖∇ K‖_∞ := sup_{x ∈ ℝ²} ‖∇ K x‖`. -/
def gradLinfNorm (K : E2 → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ ‖∇ K x‖)

theorem gradLinfNorm_def (K : E2 → ℝ) :
    gradLinfNorm K = sSup (Set.range fun x ↦ ‖∇ K x‖) := by
  rw [gradLinfNorm]

theorem norm_grad_le_gradLinfNorm {K : E2 → ℝ} (hb : BddAbove (Set.range fun x ↦ ‖∇ K x‖))
    (x : E2) : ‖∇ K x‖ ≤ gradLinfNorm K :=
  le_csSup hb (mem_range_self x)

theorem gradLinfNorm_nonneg {K : E2 → ℝ} (hb : BddAbove (Set.range fun x ↦ ‖∇ K x‖)) :
    0 ≤ gradLinfNorm K :=
  (norm_nonneg (∇ K 0)).trans (norm_grad_le_gradLinfNorm hb 0)

/-- Pointwise wave energy density `e(u, v)(x) = (1/2) * (v(x)^2 + K(x) * ‖∇ u(x)‖^2)`. -/
def energyDensity (K u v : E2 → ℝ) (x : E2) : ℝ :=
  waveEnergyDensity K u v x

theorem energyDensity_def (K u v : E2 → ℝ) (x : E2) :
    energyDensity K u v x = (1 / 2 : ℝ) * (v x ^ 2 + K x * ‖∇ u x‖ ^ 2) := by
  rw [energyDensity, waveEnergyDensity_def]

theorem energyDensity_eq_waveEnergyDensity (K u v : E2 → ℝ) (x : E2) :
    energyDensity K u v x = waveEnergyDensity K u v x := by
  rw [energyDensity]

theorem energyDensity_nonneg {K u v : E2 → ℝ} {x : E2} (hK : 0 ≤ K x) :
    0 ≤ energyDensity K u v x :=
  waveEnergyDensity_nonneg hK

/-- Total energy `E_u(t)` on `ℝ²`. -/
def totalEnergy (K : E2 → ℝ) (u : ℝ → E2 → ℝ) (t : ℝ) : ℝ :=
  waveEnergy volume K u t

theorem totalEnergy_eq_waveEnergy (K : E2 → ℝ) (u : ℝ → E2 → ℝ) (t : ℝ) :
    totalEnergy K u t = waveEnergy volume K u t := by
  rw [totalEnergy]

theorem totalEnergy_def (K : E2 → ℝ) (u : ℝ → E2 → ℝ) (t : ℝ) :
    totalEnergy K u t = ∫ x, energyDensity K (u t) (timeDeriv u t) x := by
  rw [totalEnergy, waveEnergy_def]
  simp only [energyDensity_eq_waveEnergyDensity]

theorem totalEnergy_nonneg {K : E2 → ℝ} (hK : ∀ x, 0 ≤ K x) (u : ℝ → E2 → ℝ) (t : ℝ) :
    0 ≤ totalEnergy K u t :=
  waveEnergy_nonneg volume hK u t

@[simp, grind =]
theorem totalEnergy_zero (K : E2 → ℝ) (t : ℝ) :
    totalEnergy K (0 : ℝ → E2 → ℝ) t = 0 := by
  rw [totalEnergy_eq_waveEnergy, waveEnergy_zero]

/-- Localized wave energy `E_{u,R}(t)` over the closed ball `B_R := closedBall 0 R`. -/
def localEnergy (K : E2 → ℝ) (u : ℝ → E2 → ℝ) (R t : ℝ) : ℝ :=
  localWaveEnergy volume K u R t

theorem localEnergy_eq_localWaveEnergy (K : E2 → ℝ) (u : ℝ → E2 → ℝ) (R t : ℝ) :
    localEnergy K u R t = localWaveEnergy volume K u R t := by
  rw [localEnergy]

theorem localEnergy_def (K : E2 → ℝ) (u : ℝ → E2 → ℝ) (R t : ℝ) :
    localEnergy K u R t =
      ∫ x in closedBall (0 : E2) R, energyDensity K (u t) (timeDeriv u t) x := by
  rw [localEnergy, localWaveEnergy_def]
  simp only [energyDensity_eq_waveEnergyDensity]

theorem localEnergy_nonneg {K : E2 → ℝ} (hK : ∀ x, 0 ≤ K x) (u : ℝ → E2 → ℝ) (R t : ℝ) :
    0 ≤ localEnergy K u R t :=
  localWaveEnergy_nonneg volume hK u R t

@[simp, grind =]
theorem localEnergy_zero (K : E2 → ℝ) (R t : ℝ) :
    localEnergy K (0 : ℝ → E2 → ℝ) R t = 0 := by
  rw [localEnergy_eq_localWaveEnergy, localWaveEnergy_zero]

theorem localEnergy_le_totalEnergy {K : E2 → ℝ} (hK : ∀ x, 0 ≤ K x)
    {u : ℝ → E2 → ℝ} {R t : ℝ}
    (hint : Integrable (fun x ↦ energyDensity K (u t) (timeDeriv u t) x)) :
    localEnergy K u R t ≤ totalEnergy K u t := by
  rw [localEnergy_eq_localWaveEnergy, totalEnergy_eq_waveEnergy]
  simp only [energyDensity_eq_waveEnergyDensity] at hint
  exact localWaveEnergy_le_waveEnergy hK hint

/-- Maximum propagation speed `k₁ := sup_{x ∈ ℝ²} √(K(x))`. -/
def supWaveSpeed (K : E2 → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ Real.sqrt (K x))

theorem supWaveSpeed_def (K : E2 → ℝ) :
    supWaveSpeed K = sSup (Set.range fun x ↦ Real.sqrt (K x)) := by
  rw [supWaveSpeed]

theorem bddAbove_sqrt_of_bddAbove_abs {K : E2 → ℝ}
    (hb : BddAbove (Set.range fun x ↦ |K x|)) :
    BddAbove (Set.range fun x ↦ Real.sqrt (K x)) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨Real.sqrt (max M 0), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Real.sqrt_le_sqrt ((le_abs_self (K x)).trans
    ((hM (mem_range_self x)).trans (le_max_left M 0)))

theorem sqrt_le_supWaveSpeed {K : E2 → ℝ} (hb : BddAbove (Set.range fun x ↦ |K x|))
    (x : E2) : Real.sqrt (K x) ≤ supWaveSpeed K :=
  le_csSup (bddAbove_sqrt_of_bddAbove_abs hb) (mem_range_self x)

theorem le_supWaveSpeed_sq {K : E2 → ℝ} (hK : ∀ x, 0 ≤ K x)
    (hb : BddAbove (Set.range fun x ↦ |K x|)) (x : E2) :
    K x ≤ supWaveSpeed K ^ 2 := by
  rw [← Real.sq_sqrt (hK x)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_le_supWaveSpeed hb x) 2

theorem supWaveSpeed_const (c : ℝ) :
    supWaveSpeed (fun _ : E2 ↦ c) = Real.sqrt c := by
  simp [supWaveSpeed]

end NormsAndEnergies

section StandingHypotheses

/-- Condition `(I-1)` and smoothness `u₀, u₁ ∈ C₀^∞(ℝ²)` with `supp u_j ⊆ B_L` and `L > 0`. -/
def HasInitialData (L : ℝ) (u₀ u₁ : E2 → ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ u₁ ∧
    Function.support u₀ ⊆ closedBall 0 L ∧ Function.support u₁ ⊆ closedBall 0 L

@[simp, grind =]
theorem hasInitialData_iff (L : ℝ) (u₀ u₁ : E2 → ℝ) :
    HasInitialData L u₀ u₁ ↔
      0 < L ∧ ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ u₁ ∧
        Function.support u₀ ⊆ closedBall 0 L ∧ Function.support u₁ ⊆ closedBall 0 L :=
  Iff.rfl

/-- Space `BC¹(ℝ²)`: `K ∈ C¹(ℝ²)` with bounded values and bounded spatial gradient. -/
def IsBC1 (K : E2 → ℝ) : Prop :=
  ContDiff ℝ 1 K ∧ BddAbove (Set.range fun x ↦ |K x|) ∧ BddAbove (Set.range fun x ↦ ‖∇ K x‖)

@[simp, grind =]
theorem isBC1_iff (K : E2 → ℝ) :
    IsBC1 K ↔
      ContDiff ℝ 1 K ∧ BddAbove (Set.range fun x ↦ |K x|) ∧ BddAbove (Set.range fun x ↦ ‖∇ K x‖) :=
  Iff.rfl

/-- Ellipticity condition `(K-1)`: `K(x) ≥ k_m > 0` for all `x ∈ ℝ²`. -/
def HasK1 (K : E2 → ℝ) (k_m : ℝ) : Prop :=
  0 < k_m ∧ ∀ x, k_m ≤ K x

@[simp, grind =]
theorem hasK1_iff (K : E2 → ℝ) (k_m : ℝ) :
    HasK1 K k_m ↔ 0 < k_m ∧ ∀ x, k_m ≤ K x :=
  Iff.rfl

/-- Radial monotonicity `(K-2)`: `x · ∇ K(x) ≤ 0` for all `x ∈ ℝ²`. -/
def HasK2 (K : E2 → ℝ) : Prop :=
  ∀ x : E2, ⟪x, ∇ K x⟫_ℝ ≤ 0

@[simp, grind =]
theorem hasK2_iff (K : E2 → ℝ) :
    HasK2 K ↔ ∀ x : E2, ⟪x, ∇ K x⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- Far-field constancy `(K-3)`: `K(x) = k₀` for `‖x‖ > r₀` with `r₀ > 0`. -/
def HasK3 (K : E2 → ℝ) (k₀ r₀ : ℝ) : Prop :=
  0 < r₀ ∧ ∀ x : E2, r₀ < ‖x‖ → K x = k₀

@[simp, grind =]
theorem hasK3_iff (K : E2 → ℝ) (k₀ r₀ : ℝ) :
    HasK3 K k₀ r₀ ↔ 0 < r₀ ∧ ∀ x : E2, r₀ < ‖x‖ → K x = k₀ :=
  Iff.rfl

/-- Generalized radial condition `(K-4)`: `∃ γ₀ ∈ [0, 1)` such that `x · ∇ K(x) ≤ γ₀ K(x)`. -/
def HasK4 (K : E2 → ℝ) (γ₀ : ℝ) : Prop :=
  0 ≤ γ₀ ∧ γ₀ < 1 ∧ ∀ x : E2, ⟪x, ∇ K x⟫_ℝ ≤ γ₀ * K x

@[simp, grind =]
theorem hasK4_iff (K : E2 → ℝ) (γ₀ : ℝ) :
    HasK4 K γ₀ ↔ 0 ≤ γ₀ ∧ γ₀ < 1 ∧ ∀ x : E2, ⟪x, ∇ K x⟫_ℝ ≤ γ₀ * K x :=
  Iff.rfl

/-- Lipschitz perturbation exponent `η₀ := (r₀ / k_m) * ‖∇ K‖_∞` of Theorem 5.1. -/
def eta0 (K : E2 → ℝ) (k_m r₀ : ℝ) : ℝ :=
  (r₀ / k_m) * gradLinfNorm K

theorem eta0_def (K : E2 → ℝ) (k_m r₀ : ℝ) :
    eta0 K k_m r₀ = (r₀ / k_m) * gradLinfNorm K := by
  rw [eta0]

/-- Condition `(K-5)` together with `η₀ ∈ [0, 1)`. -/
def HasK5 (K : E2 → ℝ) (k_m r₀ : ℝ) : Prop :=
  BddAbove (Set.range fun x ↦ ‖∇ K x‖) ∧ 0 ≤ eta0 K k_m r₀ ∧ eta0 K k_m r₀ < 1

@[simp, grind =]
theorem hasK5_iff (K : E2 → ℝ) (k_m r₀ : ℝ) :
    HasK5 K k_m r₀ ↔
      BddAbove (Set.range fun x ↦ ‖∇ K x‖) ∧ 0 ≤ eta0 K k_m r₀ ∧ eta0 K k_m r₀ < 1 :=
  Iff.rfl

theorem HasK1.nonneg {K : E2 → ℝ} {k_m : ℝ} (hK1 : HasK1 K k_m) (x : E2) : 0 ≤ K x :=
  (hK1.1.trans_le (hK1.2 x)).le

theorem HasK1.k0_ge {K : E2 → ℝ} {k_m k₀ r₀ : ℝ} (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) :
    k_m ≤ k₀ := by
  let x : E2 := (r₀ + 1) • EuclideanSpace.single 0 1
  have hx : r₀ < ‖x‖ := by
    have hr : 0 < r₀ + 1 := by linarith [hK3.1]
    have hnorm : ‖(EuclideanSpace.single 0 1 : E2)‖ = 1 := by simp
    simp [x, norm_smul, hnorm, abs_of_pos hr]
  rw [← hK3.2 x hx]
  exact hK1.2 x

theorem HasK1.k0_pos {K : E2 → ℝ} {k_m k₀ r₀ : ℝ} (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) :
    0 < k₀ :=
  hK1.1.trans_le (hK1.k0_ge hK3)

theorem supWaveSpeed_pos {K : E2 → ℝ} {k_m : ℝ} (hK1 : HasK1 K k_m)
    (hbc : IsBC1 K) : 0 < supWaveSpeed K :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr hK1.1)
    ((Real.sqrt_le_sqrt (hK1.2 0)).trans (sqrt_le_supWaveSpeed hbc.2.1 0))

theorem HasK3.gradient_eq_zero {K : E2 → ℝ} {k₀ r₀ : ℝ} (hK3 : HasK3 K k₀ r₀)
    {x : E2} (hx : r₀ < ‖x‖) : ∇ K x = 0 := by
  have hev : K =ᶠ[𝓝 x] fun _ ↦ k₀ := by
    have hopen : IsOpen {y : E2 | r₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hK3.2 y hy
  rw [gradient, hev.fderiv_eq]
  simp

theorem isBC1_of_contDiff_hasK3 {K : E2 → ℝ} {k₀ r₀ : ℝ}
    (hK : ContDiff ℝ 1 K) (hK3 : HasK3 K k₀ r₀) : IsBC1 K := by
  refine ⟨hK, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) r₀).exists_bound_of_continuousOn
      hK.continuous.continuousOn
    refine ⟨max M |k₀|, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    by_cases hx : ‖x‖ ≤ r₀
    · exact (hM x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
    · rw [hK3.2 x (not_le.mp hx)]
      exact le_max_right _ _
  · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) r₀).exists_bound_of_continuousOn
      (hK.continuous_gradient one_ne_zero).continuousOn
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    by_cases hx : ‖x‖ ≤ r₀
    · exact (by simpa using hM x (mem_closedBall_zero_iff.mpr hx) : ‖∇ K x‖ ≤ M).trans
        (le_max_left _ _)
    · rw [hK3.gradient_eq_zero (not_le.mp hx), norm_zero]
      exact le_max_right _ _

theorem isBC1_const (c : ℝ) : IsBC1 (fun _ : E2 ↦ c) := by
  refine ⟨contDiff_const, ⟨|c|, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩,
    ⟨0, by rintro _ ⟨x, rfl⟩; simp [gradient]⟩⟩

theorem hasK1_const {c : ℝ} (hc : 0 < c) : HasK1 (fun _ : E2 ↦ c) c :=
  ⟨hc, fun _ ↦ le_rfl⟩

theorem hasK2_const (c : ℝ) : HasK2 (fun _ : E2 ↦ c) := fun x ↦ by
  simp [gradient]

theorem hasK3_const (c : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) : HasK3 (fun _ : E2 ↦ c) c r₀ :=
  ⟨hr₀, fun _ _ ↦ rfl⟩

theorem hasK4_of_hasK2 {K : E2 → ℝ} (hK2 : HasK2 K) :
    HasK4 K 0 :=
  ⟨le_rfl, one_pos, fun x ↦ (hK2 x).trans_eq (by simp)⟩

theorem hasK4_of_hasK5 {K : E2 → ℝ} {k_m k₀ r₀ : ℝ}
    (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) (hK5 : HasK5 K k_m r₀) :
    HasK4 K (eta0 K k_m r₀) := by
  refine ⟨hK5.2.1, hK5.2.2, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ r₀
  · calc ⟪x, ∇ K x⟫_ℝ ≤ ‖x‖ * ‖∇ K x‖ := (abs_real_inner_le_norm x (∇ K x)).trans' (le_abs_self _)
      _ ≤ r₀ * gradLinfNorm K :=
          mul_le_mul hx (norm_grad_le_gradLinfNorm hK5.1 x) (norm_nonneg _) hK3.1.le
      _ = eta0 K k_m r₀ * k_m := by
          have hk0 : k_m ≠ 0 := hK1.1.ne'
          rw [eta0_def]; field_simp
      _ ≤ eta0 K k_m r₀ * K x := mul_le_mul_of_nonneg_left (hK1.2 x) hK5.2.1
  · rw [hK3.gradient_eq_zero (not_le.mp hx), inner_zero_right]
    exact mul_nonneg hK5.2.1 (hK1.nonneg x)

end StandingHypotheses

section WaveFoundations

/-- Finite speed of propagation for `u`: `u t x = 0` for `0 ≤ t` and `k₁ t + L < ‖x‖`. -/
theorem finite_prop_speed {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) {x : E2} (hx : supWaveSpeed K * t + L < ‖x‖) :
    u t x = 0 :=
  eq_zero_of_lt_norm_nonneg volume (supWaveSpeed_pos hK1 hbc) hbc.1 hK1.nonneg
    (le_supWaveSpeed_sq hK1.nonneg hbc.2.1) hcauchy
    (fun _ hy ↦
      ⟨Function.notMem_support.mp fun h ↦ hy.not_ge (mem_closedBall_zero_iff.mp (hinit.2.2.2.1 h)),
       Function.notMem_support.mp fun h ↦ hy.not_ge (mem_closedBall_zero_iff.mp (hinit.2.2.2.2 h))⟩)
    ht hx

/-- Finite speed of propagation for `timeAntideriv u`. -/
theorem finite_prop_speed_timeAntideriv {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) {x : E2} (hx : supWaveSpeed K * t + L < ‖x‖) :
    timeAntideriv u t x = 0 :=
  eq_zero_timeAntideriv_of_lt_norm_nonneg volume (supWaveSpeed_pos hK1 hbc) hbc.1 hK1.nonneg
    (le_supWaveSpeed_sq hK1.nonneg hbc.2.1) hcauchy
    (fun _ hy ↦
      ⟨Function.notMem_support.mp fun h ↦ hy.not_ge (mem_closedBall_zero_iff.mp (hinit.2.2.2.1 h)),
       Function.notMem_support.mp fun h ↦ hy.not_ge (mem_closedBall_zero_iff.mp (hinit.2.2.2.2 h))⟩)
    ht hx

theorem support_u_subset {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L t : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (ht : 0 ≤ t) :
    Function.support (u t) ⊆ closedBall 0 (L + supWaveSpeed K * t) := by
  intro x hx
  by_contra hx'
  rw [mem_closedBall_zero_iff, not_le] at hx'
  exact hx (finite_prop_speed hbc hK1 hinit hcauchy ht (by linarith))

theorem support_timeAntideriv_subset {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L t : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (ht : 0 ≤ t) :
    Function.support (timeAntideriv u t) ⊆ closedBall 0 (L + supWaveSpeed K * t) := by
  intro x hx
  by_contra hx'
  rw [mem_closedBall_zero_iff, not_le] at hx'
  exact hx (finite_prop_speed_timeAntideriv hbc hK1 hinit hcauchy ht (by linarith))

theorem support_timeDeriv_subset {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L t : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (ht : 0 ≤ t) :
    Function.support (timeDeriv u t) ⊆ closedBall 0 (L + supWaveSpeed K * t) := by
  intro x hx
  by_contra hx'
  rw [mem_closedBall_zero_iff, not_le] at hx'
  have hc0 : 0 < supWaveSpeed K := supWaveSpeed_pos hK1 hbc
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hvel : timeDeriv u 0 x = u₁ x := congrFun hcauchy.initial_vel x
    have hu1x : u₁ x ≠ 0 := by rw [← hvel]; exact hx
    have hmem := mem_closedBall_zero_iff.mp (hinit.2.2.2.2 (Function.mem_support.mpr hu1x))
    linarith
  · let δ : ℝ := (‖x‖ - (L + supWaveSpeed K * t)) / (2 * supWaveSpeed K)
    have hδ : 0 < δ := by positivity
    have hev : (fun s ↦ u s x) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Icc_mem_nhds (a := max 0 (t - δ)) (b := t + δ)
        (max_lt ht_pos (by linarith)) (by linarith)] with s hs
      have hs0 : 0 ≤ s := le_trans (le_max_left _ _) hs.1
      have hxs : supWaveSpeed K * s + L < ‖x‖ := by
        have h1 : s ≤ t + δ := hs.2
        have h2 : supWaveSpeed K * δ = (‖x‖ - (L + supWaveSpeed K * t)) / 2 := by
          have hcne := hc0.ne'; dsimp only [δ]; field_simp
        nlinarith [hc0]
      exact finite_prop_speed hbc hK1 hinit hcauchy hs0 hxs
    exact hx (by rw [timeDeriv_def, hev.deriv_eq]; simp)

theorem support_gradient_subset {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L t : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (ht : 0 ≤ t) :
    Function.support (fun x ↦ ∇ (u t) x) ⊆ closedBall 0 (L + supWaveSpeed K * t) := by
  intro x hx
  by_contra hx'
  have hopen : IsOpen (closedBall (0 : E2) (L + supWaveSpeed K * t))ᶜ :=
    isClosed_closedBall.isOpen_compl
  have hev : u t =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hx'] with y hy
    exact Function.notMem_support.mp fun h ↦ hy (support_u_subset hbc hK1 hinit hcauchy ht h)
  have hgrad : ∇ (u t) x = 0 := by rw [gradient, hev.fderiv_eq]; simp
  exact hx hgrad

theorem support_energyDensity_subset {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L t : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (ht : 0 ≤ t) :
    Function.support (fun x ↦ energyDensity K (u t) (timeDeriv u t) x) ⊆
      closedBall 0 (L + supWaveSpeed K * t) := by
  simp only [energyDensity_eq_waveEnergyDensity]
  exact waveEnergyDensity_support_subset (support_u_subset hbc hK1 hinit hcauchy ht)
    (support_timeDeriv_subset hbc hK1 hinit hcauchy ht)

/-- Global energy conservation `E_u(t) = E_u(0)` for `t ≥ 0`. -/
theorem energy_conserved {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy K u t = totalEnergy K u 0 := by
  simp only [totalEnergy_eq_waveEnergy]
  exact waveEnergy_eq_initial_of_compact_support volume (supWaveSpeed_pos hK1 hbc) hbc.1 hK1.nonneg
    (le_supWaveSpeed_sq hK1.nonneg hbc.2.1) hcauchy
    (fun _ hy ↦
      ⟨Function.notMem_support.mp fun h ↦ hy.not_ge (mem_closedBall_zero_iff.mp (hinit.2.2.2.1 h)),
       Function.notMem_support.mp fun h ↦ hy.not_ge (mem_closedBall_zero_iff.mp (hinit.2.2.2.2 h))⟩)
    ht

/-- Exact energy identity for `timeAntideriv u` for `t ≥ 0`. -/
theorem timeAntideriv_energy_eq {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy K (timeAntideriv u) t =
      ((1 / 2 : ℝ) * ∫ x, u₀ x ^ 2) + ∫ x, u₁ x * timeAntideriv u t x := by
  rw [totalEnergy_eq_waveEnergy]
  exact waveEnergy_timeAntideriv_eq_of_compact_support volume (supWaveSpeed_pos hK1 hbc) hbc.1
    hK1.nonneg (le_supWaveSpeed_sq hK1.nonneg hbc.2.1) hcauchy
    (fun _ hy ↦
      ⟨Function.notMem_support.mp fun h ↦ hy.not_ge (mem_closedBall_zero_iff.mp (hinit.2.2.2.1 h)),
       Function.notMem_support.mp fun h ↦ hy.not_ge (mem_closedBall_zero_iff.mp (hinit.2.2.2.2 h))⟩)
    ht

theorem integrable_energyDensity {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ energyDensity K (u t) (timeDeriv u t) x) := by
  have hu := hcauchy.toSolution.contDiff
  have hcont : Continuous (fun x ↦ energyDensity K (u t) (timeDeriv u t) x) := by
    simp only [energyDensity_eq_waveEnergyDensity]
    exact (contDiff_uncurry_waveEnergyDensity hbc.1 hu).continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)
  have hcs : HasCompactSupport (fun x ↦ energyDensity K (u t) (timeDeriv u t) x) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (L + supWaveSpeed K * t))
      (support_energyDensity_subset hbc hK1 hinit hcauchy ht)
  exact hcont.integrable_of_hasCompactSupport hcs

theorem integrable_weighted_initial_energy {K u₀ u₁ : E2 → ℝ} {L : ℝ}
    (hbc : IsBC1 K) (hinit : HasInitialData L u₀ u₁) :
    Integrable (fun x ↦ (1 + ‖x‖) * energyDensity K u₀ u₁ x) := by
  have hcont : Continuous (fun x ↦ (1 + ‖x‖) * energyDensity K u₀ u₁ x) := by
    refine (continuous_const.add continuous_norm).mul ?_
    rw [show energyDensity K u₀ u₁ =
        fun x ↦ (1 / 2 : ℝ) * (u₁ x ^ 2 + K x * ‖∇ u₀ x‖ ^ 2)
      from funext fun x ↦ energyDensity_def K u₀ u₁ x]
    exact continuous_const.mul ((hinit.2.2.1.continuous.pow 2).add
      (hbc.1.continuous.mul
        ((hinit.2.1.continuous_gradient (by simp)).norm.pow 2)))
  have hsupp : Function.support (fun x ↦ (1 + ‖x‖) * energyDensity K u₀ u₁ x) ⊆
      closedBall 0 L := by
    intro x hx
    by_contra hx'
    have hopen := (isClosed_closedBall (x := (0 : E2)) (ε := L)).isOpen_compl
    have hu0 : u₀ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx'] with y hy
      exact Function.notMem_support.mp fun h ↦ hy (hinit.2.2.2.1 h)
    have hgrad0 : ∇ u₀ x = 0 := by rw [gradient, hu0.fderiv_eq]; simp
    have hu1 : u₁ x = 0 := Function.notMem_support.mp fun h ↦ hx' (hinit.2.2.2.2 h)
    exact hx (by simp [energyDensity_def, hgrad0, hu1])
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L) hsupp)

theorem localEnergy_continuous {K : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hK : Continuous K) (hu : ContDiff ℝ 2 (Function.uncurry u)) (R : ℝ) :
    Continuous (fun t ↦ localEnergy K u R t) := by
  simp only [localEnergy_eq_localWaveEnergy]
  exact continuousOn_localWaveEnergy volume hK hu R

theorem totalEnergy_eq_localEnergy_add_exterior {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy K u t =
      localEnergy K u R t +
        ∫ x in {x : E2 | R ≤ ‖x‖}, energyDensity K (u t) (timeDeriv u t) x := by
  have hint := integrable_energyDensity hbc hK1 hinit hcauchy ht
  have hdisj : Disjoint (closedBall (0 : E2) R) {x : E2 | R < ‖x‖} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_closedBall_zero_iff] at hx1
    exact hx2.not_ge hx1
  have hunion : closedBall (0 : E2) R ∪ {x : E2 | R < ‖x‖} = univ := by
    ext x; simp [le_or_gt]
  have hae : {x : E2 | R < ‖x‖} =ᵐ[volume] {x : E2 | R ≤ ‖x‖} := by
    refine ae_eq_set.mpr ?_
    constructor
    · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 R)
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hx
      linarith
    · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 R)
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, mem_sphere_zero_iff_norm] at hx ⊢
      exact le_antisymm hx.2 hx.1
  rw [totalEnergy_def,
    ← setIntegral_univ (f := fun x ↦ energyDensity K (u t) (timeDeriv u t) x),
    ← hunion, setIntegral_union hdisj (measurableSet_lt measurable_const continuous_norm.measurable)
      hint.integrableOn hint.integrableOn,
    localEnergy_def, setIntegral_congr_set hae]

theorem bddAbove_abs_of_continuous_support_subset {f : E2 → ℝ}
    (hf : Continuous f) {L : ℝ} (hsupp : Function.support f ⊆ closedBall 0 L) :
    BddAbove (Set.range fun x ↦ |f x|) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) L).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  by_cases hx : x ∈ closedBall (0 : E2) L
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [Function.notMem_support.mp fun h ↦ hx (hsupp h), abs_zero]
    exact le_max_right _ _

theorem integrable_sq_of_continuous_support_subset {f : E2 → ℝ}
    (hf : Continuous f) {L : ℝ} (hsupp : Function.support f ⊆ closedBall 0 L) :
    Integrable (fun x ↦ f x ^ 2) :=
  (hf.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L)
      fun x hx ↦ hsupp fun h ↦ hx (by simp [h]))

theorem integrable_abs_of_continuous_support_subset {f : E2 → ℝ}
    (hf : Continuous f) {L : ℝ} (hsupp : Function.support f ⊆ closedBall 0 L) :
    Integrable (fun x ↦ |f x|) :=
  hf.abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L)
      fun x hx ↦ hsupp fun h ↦ hx (by simp [h]))

theorem integral_abs_mul_le_l2Norm {f g : E2 → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2)) (hg : Integrable (fun x ↦ g x ^ 2))
    (hfm : AEStronglyMeasurable f) (hgm : AEStronglyMeasurable g) :
    ∫ x, |f x * g x| ≤ l2Norm f * l2Norm g := by
  have hint_fg : Integrable (fun x ↦ |f x * g x|) := by
    have hprod : AEStronglyMeasurable (fun x ↦ |f x * g x|) :=
      continuous_abs.comp_aestronglyMeasurable (hfm.mul hgm)
    refine ((hf.add hg).div_const 2).mono' hprod ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply, abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  set A := ∫ x, f x ^ 2
  set B := ∫ x, |f x * g x|
  set C := ∫ x, g x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ abs_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hpt : (fun x ↦ (t * |f x| - |g x|) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * |f x * g x| + g x ^ 2 := by
      ext x; rw [abs_mul]; nlinarith [sq_abs (f x), sq_abs (g x)]
    have hnn : 0 ≤ ∫ x, (t * |f x| - |g x|) ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * |f x * g x|) :=
      (hf.const_mul (t ^ 2)).sub (hint_fg.const_mul (2 * t))
    rw [hpt, integral_add h1 hg,
      integral_sub (hf.const_mul (t ^ 2)) (hint_fg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hBsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · have h0 : B = 0 := by
        by_contra hB0
        have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
        have hq := hquad ((C + 1) / (2 * B))
        rw [← hA0] at hq
        have hBne : B ≠ 0 := hBp.ne'
        have heq : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
        linarith
      rw [h0, ← hA0]
      norm_num
    · have hq := hquad (B / A)
      have hAne : A ≠ 0 := hA_pos.ne'
      have heq : ((B / A) ^ 2 * A - 2 * (B / A) * B + C) * A = A * C - B ^ 2 := by field_simp; ring
      have hmul : 0 ≤ ((B / A) ^ 2 * A - 2 * (B / A) * B + C) * A := mul_nonneg hq hA_pos.le
      linarith
  have hsq_le : B ≤ Real.sqrt (A * C) := Real.le_sqrt_of_sq_le hBsq
  rw [l2Norm_def, l2Norm_def, ← Real.sqrt_mul hA]
  exact hsq_le

theorem l2Norm_timeDeriv_le_sqrt_two_energy {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    l2Norm (timeDeriv u t) ≤ Real.sqrt (2 * totalEnergy K u 0) := by
  have hint := integrable_energyDensity hbc hK1 hinit hcauchy ht
  have hvel_cd : ContDiff ℝ 1 (timeDeriv u t) :=
    contDiff_slice (contDiff_uncurry_timeDeriv (n := 1)
      (hcauchy.toSolution.contDiff.of_le (by norm_num))) t
  have hvel_sq : Integrable (fun x ↦ timeDeriv u t x ^ 2) :=
    integrable_sq_of_continuous_support_subset hvel_cd.continuous
      (support_timeDeriv_subset hbc hK1 hinit hcauchy ht)
  have hmono : ∫ x, timeDeriv u t x ^ 2 ≤ ∫ x, 2 * energyDensity K (u t) (timeDeriv u t) x := by
    refine integral_mono hvel_sq (hint.const_mul 2) fun x ↦ ?_
    rw [energyDensity_def]
    have hk := mul_nonneg (hK1.nonneg x) (sq_nonneg (‖∇ (u t) x‖))
    linarith
  rw [integral_const_mul, ← totalEnergy_def, energy_conserved hbc hK1 hinit hcauchy ht] at hmono
  rw [l2Norm_def]
  exact Real.sqrt_le_sqrt hmono

end WaveFoundations

end Papers.arxiv_2509_13640

end
