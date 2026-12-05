module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clamped Euler–Bernoulli / von Kármán Beam PDE and Repaired Non-Dimensionalization

Definitions for the dimensional and dimensionless clamped Euler–Bernoulli / von Kármán beam PDE
(Section 4.2, Eqs. `\eqref{eq:beam}`–`\eqref{eq:beam_nd}` of Delgado-Cano, Kracht, Fasel,
and Herrmann, *SINDy on slow manifolds*, `arXiv:2507.00747v1`) together with the exact affine
non-dimensionalization theorems.

## Main declarations

- `EulerBernoulliBeam`, `beamPaperC₁`, `beamPaperC₂`, `beamPaperC₃`, `beamPaperTimeScale`,
  `beamCorrectedTimeScale`, `BeamClampedOn`, `BeamRegular`, `BeamSolvesDim`, `BeamSolvesDimSymm`,
  `beamPaperNDRhs`, `BeamSolvesPaperND`, `BeamSolvesRepairedND`.
- `beamSolvesRepairedND_iff_beamSolvesDim`, `beamSolvesRepairedND_iff_beamSolvesDimSymm`,
  `beamSolvesRepairedND_paperTimeScale_iff_beamSolvesDim`.

## Source correspondence

- `manuscript_arxiv.tex`, Section 4.2, Eqs. `\eqref{eq:beam}` and
  `\eqref{eq:beam_nd}`, lines 350–360.
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open scoped ContDiff

section BeamPDEDefs

/-- Physical parameters for the clamped Euler–Bernoulli / von Kármán beam equation. -/
@[ext]
structure EulerBernoulliBeam where
  /-- Linear mass density `ρ > 0`. -/
  rho : ℝ
  /-- Cross-sectional area `A > 0`. -/
  area : ℝ
  /-- Young's modulus `E > 0`. -/
  young : ℝ
  /-- Second moment of area `I > 0`. -/
  inertia : ℝ
  /-- Linear viscous damping coefficient `C ≥ 0`. -/
  damping : ℝ
  /-- Axial compressive load `N`. -/
  axialLoad : ℝ
  /-- Reference beam length parameter `L > 0`. -/
  length : ℝ
  /-- Strict positivity of density `ρ`. -/
  rho_pos : 0 < rho
  /-- Strict positivity of area `A`. -/
  area_pos : 0 < area
  /-- Strict positivity of Young's modulus `E`. -/
  young_pos : 0 < young
  /-- Strict positivity of second moment of area `I`. -/
  inertia_pos : 0 < inertia
  /-- Nonnegativity of damping `C`. -/
  damping_nonneg : 0 ≤ damping
  /-- Strict positivity of length `L`. -/
  length_pos : 0 < length

/-- Dimensionless damping parameter $c_1 = C L^2 / \sqrt{\rho A E I}$ stated in the paper. -/
noncomputable def beamPaperC₁ (p : EulerBernoulliBeam) : ℝ :=
  p.damping * p.length ^ 2 / Real.sqrt (p.rho * p.area * p.young * p.inertia)

/-- Definitional expansion of `beamPaperC₁`. -/
theorem beamPaperC₁_def (p : EulerBernoulliBeam) :
    beamPaperC₁ p =
      p.damping * p.length ^ 2 / Real.sqrt (p.rho * p.area * p.young * p.inertia) :=
  rfl

/-- Dimensionless axial load parameter $c_2 = N L^2 / (E I)$ stated in the paper. -/
noncomputable def beamPaperC₂ (p : EulerBernoulliBeam) : ℝ :=
  p.axialLoad * p.length ^ 2 / (p.young * p.inertia)

/-- Definitional expansion of `beamPaperC₂`. -/
theorem beamPaperC₂_def (p : EulerBernoulliBeam) :
    beamPaperC₂ p = p.axialLoad * p.length ^ 2 / (p.young * p.inertia) :=
  rfl

/-- Dimensionless geometric nonlinearity parameter $c_3 = A L^2 / (4 I)$ stated in the paper. -/
noncomputable def beamPaperC₃ (p : EulerBernoulliBeam) : ℝ :=
  p.area * p.length ^ 2 / (4 * p.inertia)

/-- Definitional expansion of `beamPaperC₃`. -/
theorem beamPaperC₃_def (p : EulerBernoulliBeam) :
    beamPaperC₃ p = p.area * p.length ^ 2 / (4 * p.inertia) :=
  rfl

/-- Time scale $T_0 = L^2 \sqrt{\rho A / (E I)}$ stated in the paper. -/
noncomputable def beamPaperTimeScale (p : EulerBernoulliBeam) : ℝ :=
  p.length ^ 2 * Real.sqrt (p.rho * p.area / (p.young * p.inertia))

/-- Corrected time scale $T_0' = (L^2 / 4) \sqrt{\rho A / (E I)}$ for `[0, L] → [-1, 1]`. -/
noncomputable def beamCorrectedTimeScale (p : EulerBernoulliBeam) : ℝ :=
  (p.length ^ 2 / 4) * Real.sqrt (p.rho * p.area / (p.young * p.inertia))

/-- Clamped boundary conditions at endpoints `a` and `b` for all times `t`. -/
def BeamClampedOn (a b : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, w a t = 0 ∧ deriv (fun s ↦ w s t) a = 0 ∧
    w b t = 0 ∧ deriv (fun s ↦ w s t) b = 0

@[simp, grind =]
theorem beamClampedOn_iff (a b : ℝ) (w : ℝ → ℝ → ℝ) :
    BeamClampedOn a b w ↔
      ∀ t : ℝ, w a t = 0 ∧ deriv (fun s ↦ w s t) a = 0 ∧
        w b t = 0 ∧ deriv (fun s ↦ w s t) b = 0 :=
  Iff.rfl

/-- Classical spatial $C^4$ and temporal $C^2$ regularity for a beam deflection field `w x t`. -/
def BeamRegular (w : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ w x t)) ∧ (∀ x : ℝ, ContDiff ℝ 2 (w x))

@[simp, grind =]
theorem beamRegular_iff (w : ℝ → ℝ → ℝ) :
    BeamRegular w ↔
      (∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ w x t)) ∧ (∀ x : ℝ, ContDiff ℝ 2 (w x)) :=
  Iff.rfl

/-- Classical clamped Euler–Bernoulli / von Kármán beam PDE on `[0, L]`. -/
def BeamSolvesDim (p : EulerBernoulliBeam) (w : ℝ → ℝ → ℝ) : Prop :=
  BeamRegular w ∧ BeamClampedOn 0 p.length w ∧
    ∀ x ∈ Set.Icc 0 p.length, ∀ t : ℝ,
      p.rho * p.area * iteratedDeriv 2 (w x) t +
        p.damping * deriv (w x) t +
        p.young * p.inertia * iteratedDeriv 4 (fun s ↦ w s t) x +
        (p.axialLoad - (p.young * p.area / (2 * p.length)) *
          ∫ s in (0 : ℝ)..p.length, (deriv (fun u ↦ w u t) s) ^ 2) *
          iteratedDeriv 2 (fun s ↦ w s t) x = 0

/-- Symmetric clamped Euler–Bernoulli / von Kármán beam PDE on `[-L, L]` (total length `2L`). -/
def BeamSolvesDimSymm (p : EulerBernoulliBeam) (w : ℝ → ℝ → ℝ) : Prop :=
  BeamRegular w ∧ BeamClampedOn (-p.length) p.length w ∧
    ∀ x ∈ Set.Icc (-p.length) p.length, ∀ t : ℝ,
      p.rho * p.area * iteratedDeriv 2 (w x) t +
        p.damping * deriv (w x) t +
        p.young * p.inertia * iteratedDeriv 4 (fun s ↦ w s t) x +
        (p.axialLoad - (p.young * p.area / (4 * p.length)) *
          ∫ s in (-p.length)..p.length, (deriv (fun u ↦ w u t) s) ^ 2) *
          iteratedDeriv 2 (fun s ↦ w s t) x = 0

/-- Right-hand side of the dimensionless beam evolution equation on `[-1, 1]` with damping `c₁`,
axial load `c₂`, nonlinearity `c₃`, and spatial stiffness coefficient `α₄`. -/
noncomputable def beamPaperNDRhs (c₁ c₂ c₃ α₄ : ℝ) (w_nd : ℝ → ℝ → ℝ) (ξ τ : ℝ) : ℝ :=
  -c₁ * deriv (w_nd ξ) τ - α₄ * iteratedDeriv 4 (fun s ↦ w_nd s τ) ξ -
    (c₂ - c₃ * ∫ s in (-1 : ℝ)..1, (deriv (fun u ↦ w_nd u τ) s) ^ 2) *
      iteratedDeriv 2 (fun s ↦ w_nd s τ) ξ

/-- Definitional expansion of `beamPaperNDRhs`. -/
theorem beamPaperNDRhs_def (c₁ c₂ c₃ α₄ : ℝ) (w_nd : ℝ → ℝ → ℝ) (ξ τ : ℝ) :
    beamPaperNDRhs c₁ c₂ c₃ α₄ w_nd ξ τ =
      -c₁ * deriv (w_nd ξ) τ - α₄ * iteratedDeriv 4 (fun s ↦ w_nd s τ) ξ -
        (c₂ - c₃ * ∫ s in (-1 : ℝ)..1, (deriv (fun u ↦ w_nd u τ) s) ^ 2) *
          iteratedDeriv 2 (fun s ↦ w_nd s τ) ξ :=
  rfl

/-- The literal dimensionless system stated in the paper, including both the evolution equality
$\partial_\tau v = \mathrm{RHS}$ (with $v = \partial_\tau w_{\mathrm{nd}}$) and the trailing
`= 0`. -/
def BeamSolvesPaperND (p : EulerBernoulliBeam) (w_nd : ℝ → ℝ → ℝ) : Prop :=
  BeamRegular w_nd ∧ BeamClampedOn (-1) 1 w_nd ∧
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ : ℝ,
      let rhs := beamPaperNDRhs (beamPaperC₁ p) (beamPaperC₂ p) (beamPaperC₃ p) 1 w_nd ξ τ
      iteratedDeriv 2 (w_nd ξ) τ = rhs ∧ rhs = 0

/-- Repaired dimensionless beam PDE on `[-1, 1]` without the trailing `= 0`, parameterized by
`(c₁, c₂, c₃)` and fourth-derivative coefficient `α₄`. -/
def BeamSolvesRepairedND (c₁ c₂ c₃ α₄ : ℝ) (w_nd : ℝ → ℝ → ℝ) : Prop :=
  BeamRegular w_nd ∧ BeamClampedOn (-1) 1 w_nd ∧
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ : ℝ,
      iteratedDeriv 2 (w_nd ξ) τ = beamPaperNDRhs c₁ c₂ c₃ α₄ w_nd ξ τ


end BeamPDEDefs

section BeamPDEScaling

/-! #### Sharp repaired scaling theorems -/

private lemma contDiff_affine_mul_add {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (a b W₀ : ℝ) :
    ContDiff ℝ n (fun s : ℝ ↦ f (a * s + b) / W₀) :=
  (hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).div_const W₀

private lemma iteratedDeriv_affine_div {f : ℝ → ℝ} {n k : ℕ} (hk : k ≤ n)
    (hf : ContDiff ℝ n f) (a b W₀ s : ℝ) :
    iteratedDeriv k (fun u ↦ f (a * u + b) / W₀) s =
      (a ^ k / W₀) * iteratedDeriv k f (a * s + b) := by
  have hk' : (k : WithTop ℕ∞) ≤ n := Nat.cast_le.mpr hk
  have hg : ContDiff ℝ k (fun y ↦ f (y + b)) :=
    (hf.of_le hk').comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_div_const]
  have hcomp : (fun u ↦ f (a * u + b)) = fun u ↦ (fun y ↦ f (y + b)) (a * u) := rfl
  rw [hcomp, iteratedDeriv_comp_const_mul hg a, iteratedDeriv_comp_add_const k f b]
  ring

private lemma deriv_affine_div {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiff ℝ n f) (a b W₀ s : ℝ) :
    deriv (fun u ↦ f (a * u + b) / W₀) s = (a / W₀) * deriv f (a * s + b) := by
  simpa [iteratedDeriv_one] using iteratedDeriv_affine_div hn hf a b W₀ s

private lemma integral_deriv_sq_affine {w : ℝ → ℝ → ℝ}
    (hw : ∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ w x t)) {a b T₀ W₀ : ℝ}
    (ha : a ≠ 0) (τ : ℝ) :
    ∫ ξ in (-1 : ℝ)..1, (deriv (fun s ↦ w (a * s + b) (T₀ * τ) / W₀) ξ) ^ 2 =
      (a / W₀ ^ 2) *
        ∫ u in (a * (-1) + b)..(a * 1 + b), (deriv (fun v ↦ w v (T₀ * τ)) u) ^ 2 := by
  have hfun : (fun ξ ↦ (deriv (fun s ↦ w (a * s + b) (T₀ * τ) / W₀) ξ) ^ 2) =
      fun ξ ↦ (a / W₀) ^ 2 * (deriv (fun v ↦ w v (T₀ * τ)) (a * ξ + b)) ^ 2 := by
    ext ξ
    rw [deriv_affine_div (by norm_num) (hw (T₀ * τ)) a b W₀ ξ]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_add
    (fun u ↦ (deriv (fun v ↦ w v (T₀ * τ)) u) ^ 2) ha b (a := (-1 : ℝ)) (b := 1)
  rw [hsub]
  simp only [smul_eq_mul]
  field_simp [ha]

private lemma beamSolvesRepairedND_iff_affine (p : EulerBernoulliBeam) {w : ℝ → ℝ → ℝ}
    {a b T₀ W₀ nlPref : ℝ} (ha : 0 < a) (hT₀ : T₀ ≠ 0) (hW₀ : W₀ ≠ 0) :
    (BeamRegular w ∧ BeamClampedOn (-a + b) (a + b) w ∧
      ∀ x ∈ Set.Icc (-a + b) (a + b), ∀ t : ℝ,
        p.rho * p.area * iteratedDeriv 2 (w x) t +
          p.damping * deriv (w x) t +
          p.young * p.inertia * iteratedDeriv 4 (fun s ↦ w s t) x +
          (p.axialLoad - nlPref * ∫ s in (-a + b)..(a + b), (deriv (fun u ↦ w u t) s) ^ 2) *
            iteratedDeriv 2 (fun s ↦ w s t) x = 0) ↔
    BeamSolvesRepairedND
      (p.damping * T₀ / (p.rho * p.area))
      (p.axialLoad * T₀ ^ 2 / (p.rho * p.area * a ^ 2))
      (nlPref * W₀ ^ 2 * T₀ ^ 2 / (p.rho * p.area * a ^ 3))
      (p.young * p.inertia * T₀ ^ 2 / (p.rho * p.area * a ^ 4))
      (fun ξ τ ↦ w (a * ξ + b) (T₀ * τ) / W₀) := by
  let w_nd : ℝ → ℝ → ℝ := fun ξ τ ↦ w (a * ξ + b) (T₀ * τ) / W₀
  have ha_ne : a ≠ 0 := ha.ne'
  have hrecover : ∀ x t : ℝ, w x t = w_nd ((x - b) / a) (t / T₀) / W₀⁻¹ := fun x t ↦ by
    simp only [w_nd]
    field_simp [ha_ne, hT₀, hW₀]
    ring
  have hreg_iff : BeamRegular w ↔ BeamRegular w_nd := by
    constructor
    · intro hreg
      refine ⟨fun τ ↦ contDiff_affine_mul_add (hreg.1 (T₀ * τ)) a b W₀, fun ξ ↦ ?_⟩
      simpa [w_nd] using contDiff_affine_mul_add (hreg.2 (a * ξ + b)) T₀ 0 W₀
    · intro hreg_nd
      refine ⟨fun t ↦ ?_, fun x ↦ ?_⟩
      · have hfun : (fun s ↦ w s t) = fun s ↦ w_nd (a⁻¹ * s + (-b / a)) (t / T₀) / W₀⁻¹ := by
          ext s; rw [hrecover s t]; congr 1; ring
        rw [hfun]
        exact contDiff_affine_mul_add (hreg_nd.1 (t / T₀)) a⁻¹ (-b / a) W₀⁻¹
      · have hfun : w x = fun s ↦ w_nd ((x - b) / a) (T₀⁻¹ * s + 0) / W₀⁻¹ := by
          ext s; rw [hrecover x s]; congr 1; ring
        rw [hfun]
        exact contDiff_affine_mul_add (hreg_nd.2 ((x - b) / a)) T₀⁻¹ 0 W₀⁻¹
  have hbc_iff (hreg : BeamRegular w) :
      BeamClampedOn (-a + b) (a + b) w ↔ BeamClampedOn (-1) 1 w_nd := by
    have hlo : a * (-1) + b = -a + b := by ring
    have hhi : a * 1 + b = a + b := by ring
    rw [beamClampedOn_iff, beamClampedOn_iff]
    constructor
    · intro hbc τ
      obtain ⟨hm0, hdm0, hp0, hdp0⟩ := hbc (T₀ * τ)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [w_nd, hm0]
      · rw [deriv_affine_div (by norm_num) (hreg.1 (T₀ * τ)) a b W₀ (-1), hlo, hdm0, mul_zero]
      · simp [w_nd, hp0]
      · rw [deriv_affine_div (by norm_num) (hreg.1 (T₀ * τ)) a b W₀ 1, hhi, hdp0, mul_zero]
    · intro hbc_nd t
      obtain ⟨hm0, hdm0, hp0, hdp0⟩ := hbc_nd (t / T₀)
      have ht : T₀ * (t / T₀) = t := mul_div_cancel₀ t hT₀
      have h1 : w (-a + b) t = 0 := by
        have : w (a * (-1) + b) (T₀ * (t / T₀)) / W₀ = 0 := hm0
        rw [hlo, ht, div_eq_zero_iff] at this
        exact this.resolve_right hW₀
      have h2 : deriv (fun s ↦ w s t) (-a + b) = 0 := by
        rw [deriv_affine_div (by norm_num) (hreg.1 (T₀ * (t / T₀))) a b W₀ (-1), hlo, ht] at hdm0
        exact (mul_eq_zero.mp hdm0).resolve_left (div_ne_zero ha_ne hW₀)
      have h3 : w (a + b) t = 0 := by
        have : w (a * 1 + b) (T₀ * (t / T₀)) / W₀ = 0 := hp0
        rw [hhi, ht, div_eq_zero_iff] at this
        exact this.resolve_right hW₀
      have h4 : deriv (fun s ↦ w s t) (a + b) = 0 := by
        rw [deriv_affine_div (by norm_num) (hreg.1 (T₀ * (t / T₀))) a b W₀ 1, hhi, ht] at hdp0
        exact (mul_eq_zero.mp hdp0).resolve_left (div_ne_zero ha_ne hW₀)
      exact ⟨h1, h2, h3, h4⟩
  have hpointwise (hreg : BeamRegular w) (ξ τ : ℝ) :
      (p.rho * p.area * iteratedDeriv 2 (w (a * ξ + b)) (T₀ * τ) +
        p.damping * deriv (w (a * ξ + b)) (T₀ * τ) +
        p.young * p.inertia * iteratedDeriv 4 (fun s ↦ w s (T₀ * τ)) (a * ξ + b) +
        (p.axialLoad - nlPref *
            ∫ s in (-a + b)..(a + b), (deriv (fun u ↦ w u (T₀ * τ)) s) ^ 2) *
          iteratedDeriv 2 (fun s ↦ w s (T₀ * τ)) (a * ξ + b) = 0) ↔
      iteratedDeriv 2 (w_nd ξ) τ =
        beamPaperNDRhs (p.damping * T₀ / (p.rho * p.area))
          (p.axialLoad * T₀ ^ 2 / (p.rho * p.area * a ^ 2))
          (nlPref * W₀ ^ 2 * T₀ ^ 2 / (p.rho * p.area * a ^ 3))
          (p.young * p.inertia * T₀ ^ 2 / (p.rho * p.area * a ^ 4)) w_nd ξ τ := by
    have ht1 : deriv (w_nd ξ) τ = (T₀ / W₀) * deriv (w (a * ξ + b)) (T₀ * τ) := by
      simpa [w_nd] using deriv_affine_div (by norm_num) (hreg.2 (a * ξ + b)) T₀ 0 W₀ τ
    have ht2 : iteratedDeriv 2 (w_nd ξ) τ =
        (T₀ ^ 2 / W₀) * iteratedDeriv 2 (w (a * ξ + b)) (T₀ * τ) := by
      simpa [w_nd] using iteratedDeriv_affine_div (by norm_num) (hreg.2 (a * ξ + b)) T₀ 0 W₀ τ
    have hx2 : iteratedDeriv 2 (fun s ↦ w_nd s τ) ξ =
        (a ^ 2 / W₀) * iteratedDeriv 2 (fun s ↦ w s (T₀ * τ)) (a * ξ + b) :=
      iteratedDeriv_affine_div (by norm_num) (hreg.1 (T₀ * τ)) a b W₀ ξ
    have hx4 : iteratedDeriv 4 (fun s ↦ w_nd s τ) ξ =
        (a ^ 4 / W₀) * iteratedDeriv 4 (fun s ↦ w s (T₀ * τ)) (a * ξ + b) :=
      iteratedDeriv_affine_div (by norm_num) (hreg.1 (T₀ * τ)) a b W₀ ξ
    have hint := integral_deriv_sq_affine hreg.1 ha_ne τ (T₀ := T₀) (W₀ := W₀) (b := b)
    rw [show a * (-1) + b = -a + b by ring, show a * 1 + b = a + b by ring] at hint
    have hscale :
        iteratedDeriv 2 (w_nd ξ) τ -
          beamPaperNDRhs (p.damping * T₀ / (p.rho * p.area))
            (p.axialLoad * T₀ ^ 2 / (p.rho * p.area * a ^ 2))
            (nlPref * W₀ ^ 2 * T₀ ^ 2 / (p.rho * p.area * a ^ 3))
            (p.young * p.inertia * T₀ ^ 2 / (p.rho * p.area * a ^ 4)) w_nd ξ τ =
        (T₀ ^ 2 / (p.rho * p.area * W₀)) *
          (p.rho * p.area * iteratedDeriv 2 (w (a * ξ + b)) (T₀ * τ) +
            p.damping * deriv (w (a * ξ + b)) (T₀ * τ) +
            p.young * p.inertia * iteratedDeriv 4 (fun s ↦ w s (T₀ * τ)) (a * ξ + b) +
            (p.axialLoad - nlPref *
                ∫ s in (-a + b)..(a + b), (deriv (fun u ↦ w u (T₀ * τ)) s) ^ 2) *
              iteratedDeriv 2 (fun s ↦ w s (T₀ * τ)) (a * ξ + b)) := by
      simp only [beamPaperNDRhs]
      rw [ht2, ht1, hx4, hx2, hint]
      field_simp [p.rho_pos.ne', p.area_pos.ne', ha_ne, hW₀, hT₀]
      ring
    have hfac : T₀ ^ 2 / (p.rho * p.area * W₀) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hT₀)
        (mul_ne_zero (mul_ne_zero p.rho_pos.ne' p.area_pos.ne') hW₀)
    rw [← sub_eq_zero (a := iteratedDeriv 2 (w_nd ξ) τ), hscale, mul_eq_zero]
    simp [hfac]
  constructor
  · rintro ⟨hreg, hbc, hpde⟩
    refine ⟨hreg_iff.mp hreg, (hbc_iff hreg).mp hbc, fun ξ hξ τ ↦ ?_⟩
    have hx_mem : a * ξ + b ∈ Set.Icc (-a + b) (a + b) := by
      rcases hξ with ⟨h1, h2⟩; constructor <;> nlinarith
    exact (hpointwise hreg ξ τ).mp (hpde (a * ξ + b) hx_mem (T₀ * τ))
  · rintro ⟨hreg_nd, hbc_nd, hpde_nd⟩
    have hreg : BeamRegular w := hreg_iff.mpr hreg_nd
    refine ⟨hreg, (hbc_iff hreg).mpr hbc_nd, fun x hx t ↦ ?_⟩
    have hξ_mem : (x - b) / a ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases hx with ⟨h1, h2⟩
      constructor
      · rw [le_div_iff₀ ha]; linarith
      · rw [div_le_iff₀ ha]; linarith
    have hx_eq : a * ((x - b) / a) + b = x := by field_simp [ha_ne]; ring
    have ht_eq : T₀ * (t / T₀) = t := mul_div_cancel₀ t hT₀
    have hpt := (hpointwise hreg ((x - b) / a) (t / T₀)).mpr (hpde_nd ((x - b) / a) hξ_mem (t / T₀))
    rwa [hx_eq, ht_eq] at hpt

private lemma sqrt_div_mul_self_inv (ρ A E I : ℝ) (hρ : 0 < ρ) (hA : 0 < A) (hE : 0 < E)
    (hI : 0 < I) :
    Real.sqrt (ρ * A / (E * I)) / (ρ * A) = 1 / Real.sqrt (ρ * A * E * I) := by
  have hρA : 0 < ρ * A := mul_pos hρ hA
  have hEI : 0 < E * I := mul_pos hE hI
  rw [Real.sqrt_div hρA.le]
  rw [show ρ * A * E * I = (ρ * A) * (E * I) by ring, Real.sqrt_mul hρA.le]
  have hsρA : Real.sqrt (ρ * A) ≠ 0 := (Real.sqrt_pos.mpr hρA).ne'
  have hsEI : Real.sqrt (E * I) ≠ 0 := (Real.sqrt_pos.mpr hEI).ne'
  have hsq : Real.sqrt (ρ * A) * Real.sqrt (ρ * A) = ρ * A := Real.mul_self_sqrt hρA.le
  rw [div_div, div_eq_div_iff (mul_ne_zero hsEI hρA.ne') (mul_ne_zero hsρA hsEI)]
  rw [one_mul, ← mul_assoc, hsq]
  ring

private lemma beamPaperTimeScale_sq (p : EulerBernoulliBeam) :
    (beamPaperTimeScale p) ^ 2 = p.length ^ 4 * (p.rho * p.area / (p.young * p.inertia)) := by
  have hρA : 0 < p.rho * p.area := mul_pos p.rho_pos p.area_pos
  have hEI : 0 < p.young * p.inertia := mul_pos p.young_pos p.inertia_pos
  simp only [beamPaperTimeScale, mul_pow]
  rw [Real.sq_sqrt (div_pos hρA hEI).le]
  ring

private lemma beamPaperTimeScale_damping (p : EulerBernoulliBeam) :
    p.damping * beamPaperTimeScale p / (p.rho * p.area) = beamPaperC₁ p := by
  simp only [beamPaperTimeScale, beamPaperC₁]
  rw [show p.damping * (p.length ^ 2 * Real.sqrt (p.rho * p.area / (p.young * p.inertia))) /
      (p.rho * p.area) =
      (p.damping * p.length ^ 2) *
        (Real.sqrt (p.rho * p.area / (p.young * p.inertia)) / (p.rho * p.area)) by ring]
  rw [sqrt_div_mul_self_inv p.rho p.area p.young p.inertia
    p.rho_pos p.area_pos p.young_pos p.inertia_pos]
  ring

/-- **Sharp repaired `[0, L] ↔ [-1, 1]` scaling equivalence**:
Mapping `[0, L]` onto `[-1, 1]` via `x = (L / 2) * (ξ + 1)` and `t = beamCorrectedTimeScale p * τ`
with deflection scale `W₀ > 0` gives an exact equivalence between `BeamSolvesDim p w` and
`BeamSolvesRepairedND` with `α₄ = 1`, `c₁' = C L² / (4√(ρAEI))`, `c₂' = N L² / (4EI)`, and
`c₃' = A W₀² / (4I)`. -/
theorem beamSolvesRepairedND_iff_beamSolvesDim (p : EulerBernoulliBeam) {w : ℝ → ℝ → ℝ}
    {W₀ : ℝ} (hW₀ : 0 < W₀) :
    BeamSolvesDim p w ↔
      BeamSolvesRepairedND
        (p.damping * p.length ^ 2 / (4 * Real.sqrt (p.rho * p.area * p.young * p.inertia)))
        (p.axialLoad * p.length ^ 2 / (4 * p.young * p.inertia))
        (p.area * W₀ ^ 2 / (4 * p.inertia))
        1
        (fun ξ τ ↦ w ((p.length / 2) * (ξ + 1)) (beamCorrectedTimeScale p * τ) / W₀) := by
  have ha : 0 < p.length / 2 := half_pos p.length_pos
  have hρA : 0 < p.rho * p.area := mul_pos p.rho_pos p.area_pos
  have hEI : 0 < p.young * p.inertia := mul_pos p.young_pos p.inertia_pos
  have hsqrt_pos : 0 < Real.sqrt (p.rho * p.area / (p.young * p.inertia)) :=
    Real.sqrt_pos.mpr (div_pos hρA hEI)
  have hT₀ : beamCorrectedTimeScale p ≠ 0 :=
    (mul_pos (div_pos (sq_pos_of_pos p.length_pos) (by norm_num)) hsqrt_pos).ne'
  have hgen := beamSolvesRepairedND_iff_affine p (w := w) (b := p.length / 2)
    (nlPref := p.young * p.area / (2 * p.length)) ha hT₀ hW₀.ne'
  have hT₀_sq : (beamCorrectedTimeScale p) ^ 2 =
      (p.length ^ 4 / 16) * (p.rho * p.area / (p.young * p.inertia)) := by
    simp only [beamCorrectedTimeScale, mul_pow, div_pow]
    rw [Real.sq_sqrt (div_pos hρA hEI).le]
    ring
  have hc1 : p.damping * beamCorrectedTimeScale p / (p.rho * p.area) =
      p.damping * p.length ^ 2 / (4 * Real.sqrt (p.rho * p.area * p.young * p.inertia)) := by
    simp only [beamCorrectedTimeScale]
    rw [show p.damping * (p.length ^ 2 / 4 * Real.sqrt (p.rho * p.area / (p.young * p.inertia))) /
        (p.rho * p.area) =
        (p.damping * p.length ^ 2 / 4) *
          (Real.sqrt (p.rho * p.area / (p.young * p.inertia)) / (p.rho * p.area)) by ring]
    rw [sqrt_div_mul_self_inv p.rho p.area p.young p.inertia
      p.rho_pos p.area_pos p.young_pos p.inertia_pos]
    ring
  have hc2 : p.axialLoad * (beamCorrectedTimeScale p) ^ 2 /
      (p.rho * p.area * (p.length / 2) ^ 2) =
      p.axialLoad * p.length ^ 2 / (4 * p.young * p.inertia) := by
    rw [hT₀_sq]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
    ring
  have hc3 : (p.young * p.area / (2 * p.length)) * W₀ ^ 2 * (beamCorrectedTimeScale p) ^ 2 /
      (p.rho * p.area * (p.length / 2) ^ 3) =
      p.area * W₀ ^ 2 / (4 * p.inertia) := by
    rw [hT₀_sq]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
    ring
  have hα4 : p.young * p.inertia * (beamCorrectedTimeScale p) ^ 2 /
      (p.rho * p.area * (p.length / 2) ^ 4) = 1 := by
    rw [hT₀_sq]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
    norm_num
  rw [hc1, hc2, hc3, hα4] at hgen
  simpa [BeamSolvesDim, neg_add_cancel, add_halves, mul_add, mul_one] using hgen

/-- **Sharp repaired symmetric `[-L, L] ↔ [-1, 1]` scaling equivalence**:
When the dimensional beam occupies `[-L, L]` (total length `2L`, nonlinear prefactor
`E A / (4 L)`), the paper's scales `x = L * ξ`, `t = L² √(ρA/(EI)) * τ`, and `W₀ = L` give an
exact equivalence between `BeamSolvesDimSymm p w` and `BeamSolvesRepairedND` with `α₄ = 1` and
`beamPaperC₁ p`, `beamPaperC₂ p`, `beamPaperC₃ p` verbatim. -/
theorem beamSolvesRepairedND_iff_beamSolvesDimSymm (p : EulerBernoulliBeam) {w : ℝ → ℝ → ℝ} :
    BeamSolvesDimSymm p w ↔
      BeamSolvesRepairedND
        (beamPaperC₁ p) (beamPaperC₂ p) (beamPaperC₃ p) 1
        (fun ξ τ ↦ w (p.length * ξ) (beamPaperTimeScale p * τ) / p.length) := by
  have hρA : 0 < p.rho * p.area := mul_pos p.rho_pos p.area_pos
  have hEI : 0 < p.young * p.inertia := mul_pos p.young_pos p.inertia_pos
  have hsqrt_pos : 0 < Real.sqrt (p.rho * p.area / (p.young * p.inertia)) :=
    Real.sqrt_pos.mpr (div_pos hρA hEI)
  have hT₀ : beamPaperTimeScale p ≠ 0 :=
    (mul_pos (sq_pos_of_pos p.length_pos) hsqrt_pos).ne'
  have hgen := beamSolvesRepairedND_iff_affine p (w := w) (b := 0)
    (nlPref := p.young * p.area / (4 * p.length)) p.length_pos hT₀ p.length_pos.ne'
  have hT₀_sq := beamPaperTimeScale_sq p
  have hc1 := beamPaperTimeScale_damping p
  have hc2 : p.axialLoad * (beamPaperTimeScale p) ^ 2 / (p.rho * p.area * p.length ^ 2) =
      beamPaperC₂ p := by
    rw [hT₀_sq, beamPaperC₂]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
  have hc3 : (p.young * p.area / (4 * p.length)) * p.length ^ 2 * (beamPaperTimeScale p) ^ 2 /
      (p.rho * p.area * p.length ^ 3) = beamPaperC₃ p := by
    rw [hT₀_sq, beamPaperC₃]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
  have hα4 : p.young * p.inertia * (beamPaperTimeScale p) ^ 2 /
      (p.rho * p.area * p.length ^ 4) = 1 := by
    rw [hT₀_sq]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
  rw [hc1, hc2, hc3, hα4] at hgen
  simpa [BeamSolvesDimSymm, add_zero] using hgen

/-- **Exact `[0, L] ↔ [-1, 1]` scaling equivalence under the paper's unadjusted time scale**:
Using `beamPaperTimeScale p` and `W₀ = L / 2` gives an exact equivalence between
`BeamSolvesDim p w` and `BeamSolvesRepairedND` with `α₄ = 16`, `c₁' = beamPaperC₁ p`,
`c₂' = 4 * beamPaperC₂ p`, and `c₃' = 4 * beamPaperC₃ p`. -/
theorem beamSolvesRepairedND_paperTimeScale_iff_beamSolvesDim (p : EulerBernoulliBeam)
    {w : ℝ → ℝ → ℝ} :
    BeamSolvesDim p w ↔
      BeamSolvesRepairedND
        (beamPaperC₁ p) (4 * beamPaperC₂ p) (4 * beamPaperC₃ p) 16
        (fun ξ τ ↦ w ((p.length / 2) * (ξ + 1)) (beamPaperTimeScale p * τ) / (p.length / 2)) := by
  have ha : 0 < p.length / 2 := half_pos p.length_pos
  have hρA : 0 < p.rho * p.area := mul_pos p.rho_pos p.area_pos
  have hEI : 0 < p.young * p.inertia := mul_pos p.young_pos p.inertia_pos
  have hsqrt_pos : 0 < Real.sqrt (p.rho * p.area / (p.young * p.inertia)) :=
    Real.sqrt_pos.mpr (div_pos hρA hEI)
  have hT₀ : beamPaperTimeScale p ≠ 0 :=
    (mul_pos (sq_pos_of_pos p.length_pos) hsqrt_pos).ne'
  have hgen := beamSolvesRepairedND_iff_affine p (w := w) (b := p.length / 2)
    (nlPref := p.young * p.area / (2 * p.length)) ha hT₀ ha.ne'
  have hT₀_sq := beamPaperTimeScale_sq p
  have hc1 := beamPaperTimeScale_damping p
  have hc2 : p.axialLoad * (beamPaperTimeScale p) ^ 2 /
      (p.rho * p.area * (p.length / 2) ^ 2) = 4 * beamPaperC₂ p := by
    rw [hT₀_sq, beamPaperC₂]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
    ring
  have hc3 : (p.young * p.area / (2 * p.length)) * (p.length / 2) ^ 2 *
      (beamPaperTimeScale p) ^ 2 / (p.rho * p.area * (p.length / 2) ^ 3) =
      4 * beamPaperC₃ p := by
    rw [hT₀_sq, beamPaperC₃]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
  have hα4 : p.young * p.inertia * (beamPaperTimeScale p) ^ 2 /
      (p.rho * p.area * (p.length / 2) ^ 4) = 16 := by
    rw [hT₀_sq]
    field_simp [p.rho_pos.ne', p.area_pos.ne', p.young_pos.ne', p.inertia_pos.ne', p.length_pos.ne']
    norm_num
  rw [hc1, hc2, hc3, hα4] at hgen
  simpa [BeamSolvesDim, neg_add_cancel, add_halves, mul_add, mul_one] using hgen

end BeamPDEScaling

end Papers.arxiv_2507_00747
