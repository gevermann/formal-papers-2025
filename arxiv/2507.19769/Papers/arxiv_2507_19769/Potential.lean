module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Solitons of
   the Symmetric $ϕ^4$-$ϕ^2 |ϕ|$-$ϕ^2$ Triple Well Model", arXiv:2507.19769 (v1),
   https://arxiv.org/abs/2507.19769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric $\phi^4$-$\phi^2 |\phi|$-$\phi^2$ Triple Well Potential and Phase Analysis

Formalizes Sections 1 and 2 of Khare and Saxena (`arXiv:2507.19769v1`), covering the symmetric
triple well potential, its continuous first derivative, critical-point and extremum
classifications across parameter regimes (Cases I–V), and the dimensional rescaling of the
Ginzburg–Landau free energy.

## Main declarations

* `Papers.arxiv_2507_19769.tripleWellPotential`: potential $V(\phi)$ from Eq. `(1)`.
* `Papers.arxiv_2507_19769.tripleWellPotentialDeriv`: derivative $dV/d\phi$ from Eq. `(2)`.
* `Papers.arxiv_2507_19769.hasDerivAt_tripleWellPotential`: differentiability of $V$ on
  $\mathbb{R}$.
* `Papers.arxiv_2507_19769.tripleWellPotential_caseI_subcritical`: unique global minimum at
  $\phi = 0$ for $a, b > 0$ and $c^2 < 4ab$.
* `Papers.arxiv_2507_19769.tripleWellPotential_caseI_metastable`: global minimum at $\phi = 0$
  and local minima at $\pm \phi_-$ for $4ab < c^2 < \frac{9}{2}ab$.
* `Papers.arxiv_2507_19769.tripleWellPotential_caseI_degenerate`: three degenerate global
  minima at $\phi = 0$ and $\phi = \pm \phi_-$ when $2c^2 = 9ab$ ($c \ne 0$).
* `Papers.arxiv_2507_19769.tripleWellPotential_caseI_broken`: two degenerate global minima at
  $\phi = \pm \phi_-$ and local minimum at $\phi = 0$ when $2c^2 > 9ab$.
* `Papers.arxiv_2507_19769.tripleWellPotential_caseI_neg_a`: local maximum at $\phi = 0$ and
  degenerate global minima at $\phi = \pm \phi_-$ when $a < 0, b > 0$ (lines 130–131).
* `Papers.arxiv_2507_19769.tripleWellPotential_caseII`: unique global maximum at $\phi = 0$ for
  $a, b < 0$, plus `caseII_eq4_counterexample` refuting Eq. `(4)`.
* `Papers.arxiv_2507_19769.tripleWellPotential_caseIII`: degenerate global minima at
  $\pm |c|/b$ and strict local maximum at $\phi = 0$ when $b > 0, a = 0, c \ne 0$, plus
  `caseIII_strict_local_max`.
* `Papers.arxiv_2507_19769.tripleWellPotential_caseIV`: strict local minimum at $\phi = 0$ and
  local maxima at $\pm a/|c|$ when $a > 0, b = 0, c \ne 0$, plus `caseIV_not_global_min`.
* `Papers.arxiv_2507_19769.tripleWellPotential_caseV`,
  `Papers.arxiv_2507_19769.tripleWellPotential_caseV_tendsto_atBot`: extremum classification
  and $V(\phi) \to -\infty$ asymptotics for $a, b, c < 0$ with reversed cubic sign (Eq. `(6)`).
* `Papers.arxiv_2507_19769.ginzburgLandauEnergy_div_scale`: dimensional rescaling Eqs.
  `(6d)`–`(6f)`.

## Source correspondence

* `asphi8.tex`: Eq. `(1)` (line 68), Eqs. `(2)`–`(6)` (lines 112–172), Eqs. `(6d)`–`(6f)` (lines
  182–195).

## Formalization Notes

* In Case II ($a, b < 0$, Eq. `(4)`, line 140), the source states that
  $|\phi| = (|c| + \sqrt{c^2 + 4|a|b})/(2b)$ is a minimum; in fact $V'(\phi) = 0$ has no nonzero
  real solutions when $a, b < 0$, and $\phi = 0$ is the unique global maximum.
* In Case III ($b > 0, a = 0, c \ne 0$, lines 129 and 151), the source calls $\phi = 0$ a point of
  inflection; in fact $V(\phi) < V(0)$ on both punctured neighborhoods of $0$, so $\phi = 0$ is a
  strict local maximum.
* In Case IV ($a > 0, b = 0, c \ne 0$, line 157), the source calls $\phi = 0$ an absolute minimum;
  since $V(\phi) \to -\infty$ as $|\phi| \to \infty$, $\phi = 0$ is only a strict local minimum.
-/

public section

namespace Papers.arxiv_2507_19769

/-- Symmetric $\phi^4$-$\phi^2|\phi|$-$\phi^2$ triple well potential of Eq. `(1)`:
$V(\phi) = \frac{a}{2}\phi^2 - \frac{|c|}{3}\phi^2|\phi| + \frac{b}{4}\phi^4 + d$. -/
@[expose] noncomputable def tripleWellPotential (a b c d ϕ : ℝ) : ℝ :=
  (a / 2) * ϕ ^ 2 - (|c| / 3) * ϕ ^ 2 * |ϕ| + (b / 4) * ϕ ^ 4 + d

theorem tripleWellPotential_def (a b c d ϕ : ℝ) :
    tripleWellPotential a b c d ϕ =
      (a / 2) * ϕ ^ 2 - (|c| / 3) * ϕ ^ 2 * |ϕ| + (b / 4) * ϕ ^ 4 + d := rfl

@[simp]
theorem tripleWellPotential_zero (a b c d : ℝ) :
    tripleWellPotential a b c d 0 = d := by
  simp [tripleWellPotential_def]

@[simp]
theorem tripleWellPotential_neg (a b c d ϕ : ℝ) :
    tripleWellPotential a b c d (-ϕ) = tripleWellPotential a b c d ϕ := by
  simp only [tripleWellPotential_def, even_two, Even.neg_pow, abs_neg]
  ring

/-- First derivative $dV/d\phi = \phi(a - |c||\phi| + b|\phi|^2)$ from Eq. `(2)`. -/
@[expose] noncomputable def tripleWellPotentialDeriv (a b c ϕ : ℝ) : ℝ :=
  ϕ * (a - |c| * |ϕ| + b * |ϕ| ^ 2)

theorem tripleWellPotentialDeriv_def (a b c ϕ : ℝ) :
    tripleWellPotentialDeriv a b c ϕ = ϕ * (a - |c| * |ϕ| + b * |ϕ| ^ 2) := rfl

@[simp]
theorem tripleWellPotentialDeriv_zero (a b c : ℝ) :
    tripleWellPotentialDeriv a b c 0 = 0 := by
  simp [tripleWellPotentialDeriv_def]

private theorem tripleWellPotential_of_nonneg {a b c d ϕ : ℝ} (hϕ : 0 ≤ ϕ) :
    tripleWellPotential a b c d ϕ =
      (a / 2) * ϕ ^ 2 - (|c| / 3) * ϕ ^ 3 + (b / 4) * ϕ ^ 4 + d := by
  rw [tripleWellPotential_def, abs_of_nonneg hϕ]
  ring

private theorem tripleWellPotential_of_nonpos {a b c d ϕ : ℝ} (hϕ : ϕ ≤ 0) :
    tripleWellPotential a b c d ϕ =
      (a / 2) * ϕ ^ 2 + (|c| / 3) * ϕ ^ 3 + (b / 4) * ϕ ^ 4 + d := by
  rw [tripleWellPotential_def, abs_of_nonpos hϕ]
  ring

private theorem hasDerivAt_poly_pos (a b c d ϕ : ℝ) :
    HasDerivAt (fun t ↦ (a / 2) * t ^ 2 - (|c| / 3) * t ^ 3 + (b / 4) * t ^ 4 + d)
      (ϕ * (a - |c| * ϕ + b * ϕ ^ 2)) ϕ := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ϕ) ϕ := by
    simpa using hasDerivAt_pow 2 ϕ
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * ϕ ^ 2) ϕ := by
    simpa using hasDerivAt_pow 3 ϕ
  have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * ϕ ^ 3) ϕ := by
    simpa using hasDerivAt_pow 4 ϕ
  have hcomb :=
    (((h2.const_mul (a / 2)).sub (h3.const_mul (|c| / 3))).add (h4.const_mul (b / 4))).add_const d
  convert hcomb using 1
  ring

private theorem hasDerivAt_poly_neg (a b c d ϕ : ℝ) :
    HasDerivAt (fun t ↦ (a / 2) * t ^ 2 + (|c| / 3) * t ^ 3 + (b / 4) * t ^ 4 + d)
      (ϕ * (a + |c| * ϕ + b * ϕ ^ 2)) ϕ := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ϕ) ϕ := by
    simpa using hasDerivAt_pow 2 ϕ
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * ϕ ^ 2) ϕ := by
    simpa using hasDerivAt_pow 3 ϕ
  have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * ϕ ^ 3) ϕ := by
    simpa using hasDerivAt_pow 4 ϕ
  have hcomb :=
    (((h2.const_mul (a / 2)).add (h3.const_mul (|c| / 3))).add (h4.const_mul (b / 4))).add_const d
  convert hcomb using 1
  ring

/-- The triple well potential is everywhere differentiable on $\mathbb{R}$ with derivative given
by Eq. `(2)`. -/
theorem hasDerivAt_tripleWellPotential (a b c d ϕ : ℝ) :
    HasDerivAt (tripleWellPotential a b c d) (tripleWellPotentialDeriv a b c ϕ) ϕ := by
  rcases lt_trichotomy ϕ 0 with hneg | rfl | hpos
  · have h := hasDerivAt_poly_neg a b c d ϕ
    have heq :
        tripleWellPotential a b c d =ᶠ[nhds ϕ]
          fun t ↦ (a / 2) * t ^ 2 + (|c| / 3) * t ^ 3 + (b / 4) * t ^ 4 + d := by
      filter_upwards [eventually_le_nhds hneg] with t ht
      exact tripleWellPotential_of_nonpos ht
    refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [tripleWellPotentialDeriv_def, abs_of_neg hneg]
    ring
  · rw [tripleWellPotentialDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hslope :
        (fun t : ℝ ↦ t⁻¹ • (tripleWellPotential a b c d (0 + t) - tripleWellPotential a b c d 0)) =
          fun t : ℝ ↦ (a / 2) * t - (|c| / 3) * t * |t| + (b / 4) * t ^ 3 := by
      ext t
      by_cases ht : t = 0
      · simp [ht]
      · simp only [zero_add, tripleWellPotential_def, smul_eq_mul]
        field_simp
        ring
    rw [hslope]
    have hcont : Continuous (fun t : ℝ ↦ (a / 2) * t - (|c| / 3) * t * |t| + (b / 4) * t ^ 3) := by
      fun_prop
    have h0 : (a / 2) * (0 : ℝ) - (|c| / 3) * 0 * |0| + (b / 4) * 0 ^ 3 = 0 := by norm_num
    simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · have h := hasDerivAt_poly_pos a b c d ϕ
    have heq :
        tripleWellPotential a b c d =ᶠ[nhds ϕ]
          fun t ↦ (a / 2) * t ^ 2 - (|c| / 3) * t ^ 3 + (b / 4) * t ^ 4 + d := by
      filter_upwards [eventually_ge_nhds hpos] with t ht
      exact tripleWellPotential_of_nonneg ht
    refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [tripleWellPotentialDeriv_def, abs_of_pos hpos]

private theorem localMin_of_deriv_sign {f f' : ℝ → ℝ} {l u x₀ : ℝ}
    (hl : l < x₀) (hu : x₀ < u) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hleft : ∀ x ∈ Set.Ioo l x₀, f' x ≤ 0) (hright : ∀ x ∈ Set.Ioo x₀ u, 0 ≤ f' x) :
    IsLocalMin f x₀ := by
  have hanti : AntitoneOn f (Set.Icc l x₀) :=
    antitoneOn_of_deriv_nonpos (convex_Icc l x₀)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hd x).deriv]
        exact hleft x hx)
  have hmono : MonotoneOn f (Set.Icc x₀ u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x₀ u)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hd x).deriv]
        exact hright x hx)
  rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
  refine ⟨Set.Ioo l u, fun x hx ↦ ?_, isOpen_Ioo, ⟨hl, hu⟩⟩
  rcases le_or_gt x x₀ with hle | hgt
  · exact hanti ⟨le_of_lt hx.1, hle⟩ ⟨le_of_lt hl, le_rfl⟩ hle
  · exact hmono ⟨le_rfl, le_of_lt hu⟩ ⟨le_of_lt hgt, le_of_lt hx.2⟩ (le_of_lt hgt)

private theorem localMax_of_deriv_sign {f f' : ℝ → ℝ} {l u x₀ : ℝ}
    (hl : l < x₀) (hu : x₀ < u) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hleft : ∀ x ∈ Set.Ioo l x₀, 0 ≤ f' x) (hright : ∀ x ∈ Set.Ioo x₀ u, f' x ≤ 0) :
    IsLocalMax f x₀ := by
  have hmin : IsLocalMin (fun x ↦ -f x) x₀ :=
    localMin_of_deriv_sign hl hu (fun x ↦ (hd x).neg)
      (fun x hx ↦ neg_nonpos.mpr (hleft x hx)) (fun x hx ↦ neg_nonneg.mpr (hright x hx))
  simpa [IsLocalMin, IsLocalMax, IsMinFilter, IsMaxFilter] using hmin

private theorem isLocalMin_neg_of_even {f : ℝ → ℝ} {x₀ : ℝ}
    (heven : ∀ x, f (-x) = f x) (hmin : IsLocalMin f x₀) : IsLocalMin f (-x₀) := by
  rw [IsLocalMin, IsMinFilter, eventually_nhds_iff] at hmin ⊢
  obtain ⟨U, hU, hopen, hx₀⟩ := hmin
  refine ⟨Neg.neg ⁻¹' U, fun x hx ↦ ?_, hopen.preimage continuous_neg, by simpa using hx₀⟩
  rw [← heven x, heven x₀]
  exact hU (-x) hx

private theorem isLocalMax_neg_of_even {f : ℝ → ℝ} {x₀ : ℝ}
    (heven : ∀ x, f (-x) = f x) (hmax : IsLocalMax f x₀) : IsLocalMax f (-x₀) := by
  rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff] at hmax ⊢
  obtain ⟨U, hU, hopen, hx₀⟩ := hmax
  refine ⟨Neg.neg ⁻¹' U, fun x hx ↦ ?_, hopen.preimage continuous_neg, by simpa using hx₀⟩
  rw [← heven x, heven x₀]
  exact hU (-x) hx

/-- Smaller positive radial root $|\phi_+| = \frac{|c| - \sqrt{c^2 - 4ab}}{2b}$ of Eq. `(3)`. -/
@[expose] noncomputable def tripleWellRootPlus (a b c : ℝ) : ℝ :=
  (|c| - √(c ^ 2 - 4 * a * b)) / (2 * b)

/-- Larger positive radial root $|\phi_-| = \frac{|c| + \sqrt{c^2 - 4ab}}{2b}$ of Eq. `(3)`. -/
@[expose] noncomputable def tripleWellRootMinus (a b c : ℝ) : ℝ :=
  (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b)

theorem tripleWellRootPlus_def (a b c : ℝ) :
    tripleWellRootPlus a b c = (|c| - √(c ^ 2 - 4 * a * b)) / (2 * b) := rfl

theorem tripleWellRootMinus_def (a b c : ℝ) :
    tripleWellRootMinus a b c = (|c| + √(c ^ 2 - 4 * a * b)) / (2 * b) := rfl

private theorem quadratic_root_factor {a b c r : ℝ} (hb : b ≠ 0) (hc : 0 ≤ c ^ 2 - 4 * a * b) :
    a - |c| * r + b * r ^ 2 =
      b * (r - tripleWellRootPlus a b c) * (r - tripleWellRootMinus a b c) := by
  have hsq : √(c ^ 2 - 4 * a * b) ^ 2 = c ^ 2 - 4 * a * b := Real.sq_sqrt hc
  rw [tripleWellRootPlus_def, tripleWellRootMinus_def]
  field_simp
  ring_nf
  have h1 : -(b * a * 4) + c ^ 2 = c ^ 2 - 4 * a * b := by ring
  rw [h1, hsq, ← sq_abs c]
  ring

private theorem rootPlus_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 4 * a * b < c ^ 2) :
    0 < tripleWellRootPlus a b c := by
  have hdisc : 0 ≤ c ^ 2 - 4 * a * b := by linarith
  have hsq : √(c ^ 2 - 4 * a * b) < |c| := by
    rw [← Real.sqrt_sq (abs_nonneg c)]
    apply Real.sqrt_lt_sqrt hdisc
    rw [sq_abs]
    linarith [mul_pos ha hb]
  rw [tripleWellRootPlus_def]
  exact div_pos (sub_pos.mpr hsq) (by positivity)

private theorem rootPlus_lt_rootMinus {a b c : ℝ} (hb : 0 < b) (hc : 4 * a * b < c ^ 2) :
    tripleWellRootPlus a b c < tripleWellRootMinus a b c := by
  have hpos : 0 < √(c ^ 2 - 4 * a * b) := Real.sqrt_pos.mpr (by linarith)
  rw [tripleWellRootPlus_def, tripleWellRootMinus_def]
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith

private theorem potential_diff_identity (a b c d r : ℝ) :
    tripleWellPotential a b c d r - tripleWellPotential a b c d 0 =
      (r ^ 2 / 12) * (6 * a - 4 * |c| * |r| + 3 * b * r ^ 2) := by
  rw [tripleWellPotential_def, tripleWellPotential_zero]
  ring

private theorem potential_at_rootMinus {a b c d : ℝ} (hb : 0 < b) (hc : 0 ≤ c ^ 2 - 4 * a * b) :
    tripleWellPotential a b c d (tripleWellRootMinus a b c) - d =
      (tripleWellRootMinus a b c ^ 2 / 12) *
        ((6 * a * b - c ^ 2 - |c| * √(c ^ 2 - 4 * a * b)) / (2 * b)) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hroot : a - |c| * tripleWellRootMinus a b c + b * tripleWellRootMinus a b c ^ 2 = 0 := by
    rw [quadratic_root_factor hb0 hc]
    ring
  have habs : |tripleWellRootMinus a b c| = tripleWellRootMinus a b c := by
    apply abs_of_nonneg
    have h1 : 0 ≤ |c| := abs_nonneg c
    have h2 : 0 ≤ √(c ^ 2 - 4 * a * b) := Real.sqrt_nonneg _
    rw [tripleWellRootMinus_def]
    exact div_nonneg (add_nonneg h1 h2) (by positivity)
  have hdiff := potential_diff_identity a b c d (tripleWellRootMinus a b c)
  rw [tripleWellPotential_zero, habs] at hdiff
  rw [hdiff]
  congr 1
  have h3 : 6 * a - 4 * |c| * tripleWellRootMinus a b c + 3 * b * tripleWellRootMinus a b c ^ 2 =
      3 * a - |c| * tripleWellRootMinus a b c := by linarith
  rw [h3, tripleWellRootMinus_def]
  field_simp
  rw [← sq_abs c]
  ring

/-- **Case I(a) ($a, b > 0, c^2 < 4ab$)**: The potential has a unique critical point and strict
global minimum at $\phi = 0$. -/
theorem tripleWellPotential_caseI_subcritical {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ^ 2 < 4 * a * b) :
    (∀ ϕ : ℝ, tripleWellPotentialDeriv a b c ϕ = 0 ↔ ϕ = 0) ∧
      (∀ ϕ : ℝ, ϕ ≠ 0 → tripleWellPotential a b c d 0 < tripleWellPotential a b c d ϕ) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hquad : ∀ r : ℝ, 0 < a - |c| * r + b * r ^ 2 := by
    intro r
    have hsq : 0 ≤ (2 * b * r - |c|) ^ 2 := sq_nonneg _
    have hid : 4 * b * (a - |c| * r + b * r ^ 2) =
        (2 * b * r - |c|) ^ 2 + (4 * a * b - c ^ 2) := by
      rw [← sq_abs c]
      ring
    have hpos4 : 0 < 4 * b * (a - |c| * r + b * r ^ 2) := by linarith
    exact pos_of_mul_pos_right hpos4 (by positivity)
  refine ⟨fun ϕ ↦ ?_, fun ϕ hϕ ↦ ?_⟩
  · rw [tripleWellPotentialDeriv_def, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right (ne_of_gt (hquad |ϕ|)), fun h ↦ Or.inl h⟩
  · rw [← sub_pos, potential_diff_identity]
    have hr2 : 0 < ϕ ^ 2 / 12 := by positivity
    have hquad2 : 0 < 6 * a - 4 * |c| * |ϕ| + 3 * b * ϕ ^ 2 := by
      have hsq : 0 ≤ (3 * b * |ϕ| - 2 * |c|) ^ 2 := sq_nonneg _
      have hid : 3 * b * (6 * a - 4 * |c| * |ϕ| + 3 * b * ϕ ^ 2) =
          (3 * b * |ϕ| - 2 * |c|) ^ 2 + 2 * (9 * a * b - 2 * c ^ 2) := by
        rw [← sq_abs c, ← sq_abs ϕ]
        ring
      have hpos3 : 0 < 3 * b * (6 * a - 4 * |c| * |ϕ| + 3 * b * ϕ ^ 2) := by linarith
      exact pos_of_mul_pos_right hpos3 (by positivity)
    exact mul_pos hr2 hquad2

/-- Critical points for $a, b > 0$ and $4ab < c^2$ are $\phi = 0$, $\phi = \pm|\phi_+|$, and
$\phi = \pm|\phi_-|$ (Eq. `(3)`). -/
theorem tripleWellPotentialDeriv_caseI_eq_zero_iff {a b c : ℝ}
    (hb : 0 < b) (hc : 4 * a * b < c ^ 2) (ϕ : ℝ) :
    tripleWellPotentialDeriv a b c ϕ = 0 ↔
      ϕ = 0 ∨ |ϕ| = tripleWellRootPlus a b c ∨ |ϕ| = tripleWellRootMinus a b c := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hdisc : 0 ≤ c ^ 2 - 4 * a * b := by linarith
  rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc]
  simp only [mul_eq_zero, sub_eq_zero, hb0, false_or]

/-- **Case I(b) ($a, b > 0$ and $4ab < c^2 < \frac{9}{2}ab$)**: $\phi = 0$ is the unique global
minimum, $\phi = \pm|\phi_-|$ are strict local minima, and $\phi = \pm|\phi_+|$ are strict local
maxima. -/
theorem tripleWellPotential_caseI_metastable {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc1 : 4 * a * b < c ^ 2) (hc2 : c ^ 2 < (9 / 2) * a * b) :
    (∀ ϕ : ℝ, ϕ ≠ 0 → tripleWellPotential a b c d 0 < tripleWellPotential a b c d ϕ) ∧
      IsLocalMin (tripleWellPotential a b c d) (tripleWellRootMinus a b c) ∧
      IsLocalMin (tripleWellPotential a b c d) (-tripleWellRootMinus a b c) ∧
      IsLocalMax (tripleWellPotential a b c d) (tripleWellRootPlus a b c) ∧
      IsLocalMax (tripleWellPotential a b c d) (-tripleWellRootPlus a b c) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hdisc : 0 ≤ c ^ 2 - 4 * a * b := by linarith
  have hrp_pos : 0 < tripleWellRootPlus a b c := rootPlus_pos ha hb hc1
  have hrp_lt : tripleWellRootPlus a b c < tripleWellRootMinus a b c :=
    rootPlus_lt_rootMinus hb hc1
  have hrm_pos : 0 < tripleWellRootMinus a b c := lt_trans hrp_pos hrp_lt
  have hglobal :
      ∀ ϕ : ℝ, ϕ ≠ 0 → tripleWellPotential a b c d 0 < tripleWellPotential a b c d ϕ := by
    intro ϕ hϕ
    rw [← sub_pos, potential_diff_identity]
    have hr2 : 0 < ϕ ^ 2 / 12 := by positivity
    have hquad : 0 < 6 * a - 4 * |c| * |ϕ| + 3 * b * ϕ ^ 2 := by
      have hsq : 0 ≤ (3 * b * |ϕ| - 2 * |c|) ^ 2 := sq_nonneg _
      have hid : 3 * b * (6 * a - 4 * |c| * |ϕ| + 3 * b * ϕ ^ 2) =
          (3 * b * |ϕ| - 2 * |c|) ^ 2 + 2 * (9 * a * b - 2 * c ^ 2) := by
        rw [← sq_abs c, ← sq_abs ϕ]
        ring
      have hpos3 : 0 < 3 * b * (6 * a - 4 * |c| * |ϕ| + 3 * b * ϕ ^ 2) := by linarith
      exact pos_of_mul_pos_right hpos3 (by positivity)
    exact mul_pos hr2 hquad
  have hmin_pos : IsLocalMin (tripleWellPotential a b c d) (tripleWellRootMinus a b c) := by
    apply localMin_of_deriv_sign hrp_lt (lt_add_one (tripleWellRootMinus a b c))
      (hasDerivAt_tripleWellPotential a b c d)
    · intro x hx
      have hx0 : 0 < x := lt_trans hrp_pos hx.1
      rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_pos hx0]
      have h1 : 0 < x - tripleWellRootPlus a b c := sub_pos.mpr hx.1
      have h2 : x - tripleWellRootMinus a b c < 0 := sub_neg.mpr hx.2
      have hprod : b * (x - tripleWellRootPlus a b c) * (x - tripleWellRootMinus a b c) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hb h1) h2
      exact le_of_lt (mul_neg_of_pos_of_neg hx0 hprod)
    · intro x hx
      have hx0 : 0 < x := lt_trans hrm_pos hx.1
      rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_pos hx0]
      have h1 : 0 < x - tripleWellRootPlus a b c := sub_pos.mpr (lt_trans hrp_lt hx.1)
      have h2 : 0 < x - tripleWellRootMinus a b c := sub_pos.mpr hx.1
      positivity
  have hmax_pos : IsLocalMax (tripleWellPotential a b c d) (tripleWellRootPlus a b c) := by
    apply localMax_of_deriv_sign hrp_pos hrp_lt (hasDerivAt_tripleWellPotential a b c d)
    · intro x hx
      rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_pos hx.1]
      have h1 : x - tripleWellRootPlus a b c < 0 := sub_neg.mpr hx.2
      have h2 : x - tripleWellRootMinus a b c < 0 := sub_neg.mpr (lt_trans hx.2 hrp_lt)
      have hprod : 0 < b * (x - tripleWellRootPlus a b c) * (x - tripleWellRootMinus a b c) := by
        have hneg : b * (x - tripleWellRootPlus a b c) < 0 := mul_neg_of_pos_of_neg hb h1
        exact mul_pos_of_neg_of_neg hneg h2
      exact le_of_lt (mul_pos hx.1 hprod)
    · intro x hx
      have hx0 : 0 < x := lt_trans hrp_pos hx.1
      rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_pos hx0]
      have h1 : 0 < x - tripleWellRootPlus a b c := sub_pos.mpr hx.1
      have h2 : x - tripleWellRootMinus a b c < 0 := sub_neg.mpr hx.2
      have hprod : b * (x - tripleWellRootPlus a b c) * (x - tripleWellRootMinus a b c) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hb h1) h2
      exact le_of_lt (mul_neg_of_pos_of_neg hx0 hprod)
  refine ⟨hglobal, hmin_pos, ?_, hmax_pos, ?_⟩
  · exact isLocalMin_neg_of_even (tripleWellPotential_neg a b c d) hmin_pos
  · exact isLocalMax_neg_of_even (tripleWellPotential_neg a b c d) hmax_pos

/-- **Case I(c) ($a, b > 0$ and $2c^2 = 9ab, c \ne 0$)**: Three degenerate global minima at
$\phi = 0$ and $\phi = \pm|\phi_-| = \pm \frac{2|c|}{3b}$ with common minimum value $d$. -/
theorem tripleWellPotential_caseI_degenerate {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) (hdeg : 2 * c ^ 2 = 9 * a * b) :
    tripleWellRootMinus a b c = (2 * |c|) / (3 * b) ∧
      tripleWellPotential a b c d (tripleWellRootMinus a b c) = d ∧
      tripleWellPotential a b c d (-tripleWellRootMinus a b c) = d ∧
      (∀ ϕ : ℝ, d ≤ tripleWellPotential a b c d ϕ) ∧
      (∀ ϕ : ℝ, tripleWellPotential a b c d ϕ = d ↔
        ϕ = 0 ∨ ϕ = tripleWellRootMinus a b c ∨ ϕ = -tripleWellRootMinus a b c) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hab : 0 < a * b := mul_pos ha hb
  have hdisc_nonneg : 0 ≤ c ^ 2 - 4 * a * b := by nlinarith
  have hdisc_eq : c ^ 2 - 4 * a * b = (|c| / 3) ^ 2 := by
    rw [div_pow, sq_abs]
    linarith
  have hsqrt : √(c ^ 2 - 4 * a * b) = |c| / 3 := by
    rw [hdisc_eq, Real.sqrt_sq (by positivity)]
  have hrm : tripleWellRootMinus a b c = (2 * |c|) / (3 * b) := by
    rw [tripleWellRootMinus_def, hsqrt]
    field_simp
    ring
  have hval : tripleWellPotential a b c d (tripleWellRootMinus a b c) = d := by
    have hdiff := potential_at_rootMinus (d := d) hb hdisc_nonneg
    rw [hsqrt] at hdiff
    have hnum : 6 * a * b - c ^ 2 - |c| * (|c| / 3) = 0 := by
      have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
      linear_combination -(1 / 3 : ℝ) * hcsq - (2 / 3 : ℝ) * hdeg
    rw [hnum, zero_div, mul_zero, sub_eq_zero] at hdiff
    exact hdiff
  have hfact : ∀ ϕ : ℝ,
      tripleWellPotential a b c d ϕ - d = (b / 4) * ϕ ^ 2 * (|ϕ| - (2 * |c|) / (3 * b)) ^ 2 := by
    intro ϕ
    have habs : |ϕ| ^ 2 = ϕ ^ 2 := sq_abs ϕ
    have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
    rw [tripleWellPotential_def]
    field_simp
    ring_nf
    rw [habs, hcsq]
    linear_combination -(4 * ϕ ^ 2) * hdeg
  refine ⟨hrm, hval, by rw [tripleWellPotential_neg, hval], fun ϕ ↦ ?_, fun ϕ ↦ ?_⟩
  · have hnonneg : 0 ≤ (b / 4) * ϕ ^ 2 * (|ϕ| - (2 * |c|) / (3 * b)) ^ 2 := by positivity
    linarith [hfact ϕ]
  · rw [← sub_eq_zero, hfact, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff,
      sub_eq_zero, ← hrm]
    have hb4 : b / 4 ≠ 0 := by positivity
    simp only [hb4, false_or]
    constructor
    · rintro ((rfl | habs))
      · exact Or.inl rfl
      · rcases abs_cases ϕ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (abs_of_pos (by rw [hrm]; positivity))
      · exact Or.inr (by rw [abs_neg, abs_of_pos (by rw [hrm]; positivity)])

/-- **Case I(d) ($a, b > 0$ and $2c^2 > 9ab$)**: $\phi = \pm|\phi_-|$ are degenerate global minima
strictly below $V(0) = d$, $\phi = 0$ is a strict local minimum, and $\phi = \pm|\phi_+|$ are
strict local maxima. -/
theorem tripleWellPotential_caseI_broken {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : (9 / 2) * a * b < c ^ 2) :
    tripleWellPotential a b c d (tripleWellRootMinus a b c) < d ∧
      (∀ ϕ : ℝ, tripleWellPotential a b c d (tripleWellRootMinus a b c) ≤
        tripleWellPotential a b c d ϕ) ∧
      IsLocalMin (tripleWellPotential a b c d) 0 ∧
      IsLocalMax (tripleWellPotential a b c d) (tripleWellRootPlus a b c) ∧
      IsLocalMax (tripleWellPotential a b c d) (-tripleWellRootPlus a b c) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hc1 : 4 * a * b < c ^ 2 := by nlinarith [mul_pos ha hb]
  have hdisc : 0 ≤ c ^ 2 - 4 * a * b := by linarith
  have hrp_pos : 0 < tripleWellRootPlus a b c := rootPlus_pos ha hb hc1
  have hrp_lt : tripleWellRootPlus a b c < tripleWellRootMinus a b c :=
    rootPlus_lt_rootMinus hb hc1
  have hrm_pos : 0 < tripleWellRootMinus a b c := lt_trans hrp_pos hrp_lt
  have hlt_d : tripleWellPotential a b c d (tripleWellRootMinus a b c) < d := by
    rw [← sub_neg, potential_at_rootMinus hb hdisc]
    have hrm_sq : 0 < tripleWellRootMinus a b c ^ 2 / 12 := by positivity
    have hnum_neg : 6 * a * b - c ^ 2 - |c| * √(c ^ 2 - 4 * a * b) < 0 := by
      have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
      have hsq : √(c ^ 2 - 4 * a * b) ^ 2 = c ^ 2 - 4 * a * b := Real.sq_sqrt hdisc
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0] at hc1
        nlinarith [mul_pos ha hb]
      have hpos_prod : 0 < |c| * √(c ^ 2 - 4 * a * b) :=
        mul_pos (abs_pos.mpr hc0) (Real.sqrt_pos.mpr (by linarith))
      by_cases h6 : 6 * a * b - c ^ 2 ≤ 0
      · linarith
      · push Not at h6
        have hlt_sq : (6 * a * b - c ^ 2) ^ 2 < (|c| * √(c ^ 2 - 4 * a * b)) ^ 2 := by
          rw [mul_pow, hcsq, hsq]
          have hdiff_id : (c ^ 2 * (c ^ 2 - 4 * a * b)) - (6 * a * b - c ^ 2) ^ 2 =
              4 * a * b * (2 * c ^ 2 - 9 * a * b) := by ring
          have hpos_diff : 0 < 4 * a * b * (2 * c ^ 2 - 9 * a * b) := by
            have h2c : 0 < 2 * c ^ 2 - 9 * a * b := by linarith
            positivity
          linarith
        have hlt_lin : 6 * a * b - c ^ 2 < |c| * √(c ^ 2 - 4 * a * b) :=
          lt_of_pow_lt_pow_left₀ 2 (le_of_lt hpos_prod) hlt_sq
        linarith
    have hdiv_neg : (6 * a * b - c ^ 2 - |c| * √(c ^ 2 - 4 * a * b)) / (2 * b) < 0 :=
      div_neg_of_neg_of_pos hnum_neg (by positivity)
    exact mul_neg_of_pos_of_neg hrm_sq hdiv_neg
  have hderiv_nonneg : ∀ r : ℝ, tripleWellRootMinus a b c ≤ r →
      0 ≤ tripleWellPotentialDeriv a b c r := by
    intro r hr
    have hr0 : 0 ≤ r := le_trans (le_of_lt hrm_pos) hr
    rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_nonneg hr0]
    have h1 : 0 ≤ r - tripleWellRootPlus a b c := by linarith
    have h2 : 0 ≤ r - tripleWellRootMinus a b c := by linarith
    positivity
  have hderiv_nonpos : ∀ r : ℝ, tripleWellRootPlus a b c ≤ r → r ≤ tripleWellRootMinus a b c →
      tripleWellPotentialDeriv a b c r ≤ 0 := by
    intro r hr1 hr2
    have hr0 : 0 ≤ r := le_trans (le_of_lt hrp_pos) hr1
    rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_nonneg hr0]
    have h1 : 0 ≤ r - tripleWellRootPlus a b c := by linarith
    have h2 : r - tripleWellRootMinus a b c ≤ 0 := by linarith
    have hprod : b * (r - tripleWellRootPlus a b c) * (r - tripleWellRootMinus a b c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hb) h1) h2
    exact mul_nonpos_of_nonneg_of_nonpos hr0 hprod
  have hderiv_rp : ∀ r : ℝ, 0 ≤ r → r ≤ tripleWellRootPlus a b c →
      0 ≤ tripleWellPotentialDeriv a b c r := by
    intro r hr0 hr1
    rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_nonneg hr0]
    have h1 : r - tripleWellRootPlus a b c ≤ 0 := by linarith
    have h2 : r - tripleWellRootMinus a b c ≤ 0 := by linarith
    have hprod : 0 ≤ b * (r - tripleWellRootPlus a b c) * (r - tripleWellRootMinus a b c) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb) h1) h2
    exact mul_nonneg hr0 hprod
  have hglobal : ∀ ϕ : ℝ,
      tripleWellPotential a b c d (tripleWellRootMinus a b c) ≤ tripleWellPotential a b c d ϕ := by
    intro ϕ
    have hnonneg_case : ∀ r : ℝ, 0 ≤ r →
        tripleWellPotential a b c d (tripleWellRootMinus a b c) ≤
          tripleWellPotential a b c d r := by
      intro r hr0
      by_cases hr_le_rp : r ≤ tripleWellRootPlus a b c
      · have hmono : MonotoneOn (tripleWellPotential a b c d)
            (Set.Icc 0 (tripleWellRootPlus a b c)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun x _ ↦
              (hasDerivAt_tripleWellPotential a b c d x).continuousAt.continuousWithinAt)
            (fun x _ ↦
              (hasDerivAt_tripleWellPotential a b c d x).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              rw [interior_Icc] at hx
              rw [(hasDerivAt_tripleWellPotential a b c d x).deriv]
              exact hderiv_rp x (le_of_lt hx.1) (le_of_lt hx.2))
        have hd_le : d ≤ tripleWellPotential a b c d r := by
          simpa using hmono ⟨le_rfl, le_of_lt hrp_pos⟩ ⟨hr0, hr_le_rp⟩ hr0
        linarith
      · push Not at hr_le_rp
        by_cases hr_le_rm : r ≤ tripleWellRootMinus a b c
        · have hanti : AntitoneOn (tripleWellPotential a b c d)
              (Set.Icc (tripleWellRootPlus a b c) (tripleWellRootMinus a b c)) :=
            antitoneOn_of_deriv_nonpos (convex_Icc _ _)
              (fun x _ ↦
                (hasDerivAt_tripleWellPotential a b c d x).continuousAt.continuousWithinAt)
              (fun x _ ↦
                (hasDerivAt_tripleWellPotential a b c d x).differentiableAt.differentiableWithinAt)
              (fun x hx ↦ by
                rw [interior_Icc] at hx
                rw [(hasDerivAt_tripleWellPotential a b c d x).deriv]
                exact hderiv_nonpos x (le_of_lt hx.1) (le_of_lt hx.2))
          exact hanti ⟨le_of_lt hr_le_rp, hr_le_rm⟩ ⟨le_of_lt hrp_lt, le_rfl⟩ hr_le_rm
        · push Not at hr_le_rm
          have hmono : MonotoneOn (tripleWellPotential a b c d)
              (Set.Ici (tripleWellRootMinus a b c)) :=
            monotoneOn_of_deriv_nonneg (convex_Ici _)
              (fun x _ ↦
                (hasDerivAt_tripleWellPotential a b c d x).continuousAt.continuousWithinAt)
              (fun x _ ↦
                (hasDerivAt_tripleWellPotential a b c d x).differentiableAt.differentiableWithinAt)
              (fun x hx ↦ by
                rw [interior_Ici] at hx
                rw [(hasDerivAt_tripleWellPotential a b c d x).deriv]
                exact hderiv_nonneg x (le_of_lt hx))
          exact hmono le_rfl (le_of_lt hr_le_rm) (le_of_lt hr_le_rm)
    rcases le_or_gt 0 ϕ with hpos | hneg
    · exact hnonneg_case ϕ hpos
    · rw [← tripleWellPotential_neg a b c d ϕ]
      exact hnonneg_case (-ϕ) (by linarith)
  have hmin0 : IsLocalMin (tripleWellPotential a b c d) 0 := by
    apply localMin_of_deriv_sign (neg_lt_zero.mpr hrp_pos) hrp_pos
      (hasDerivAt_tripleWellPotential a b c d)
    · intro x hx
      have hnegx : 0 < -x := by linarith [hx.2]
      rw [tripleWellPotentialDeriv_def, abs_of_neg hx.2]
      have hpos_val := hderiv_rp (-x) (le_of_lt hnegx) (by linarith [hx.1])
      rw [tripleWellPotentialDeriv_def, abs_of_pos hnegx] at hpos_val
      have heq : x * (a - |c| * (-x) + b * (-x) ^ 2) =
          -((-x) * (a - |c| * (-x) + b * (-x) ^ 2)) := by ring
      rw [heq]
      linarith
    · intro x hx
      exact hderiv_rp x (le_of_lt hx.1) (le_of_lt hx.2)
  have hmax_pos : IsLocalMax (tripleWellPotential a b c d) (tripleWellRootPlus a b c) := by
    apply localMax_of_deriv_sign hrp_pos hrp_lt (hasDerivAt_tripleWellPotential a b c d)
    · intro x hx
      exact hderiv_rp x (le_of_lt hx.1) (le_of_lt hx.2)
    · intro x hx
      exact hderiv_nonpos x (le_of_lt hx.1) (le_of_lt hx.2)
  refine ⟨hlt_d, hglobal, hmin0, hmax_pos, ?_⟩
  exact isLocalMax_neg_of_even (tripleWellPotential_neg a b c d) hmax_pos

/-- **Case I(e) ($a < 0, b > 0$, lines 130–131)**: $\phi = 0$ is a strict local maximum, and
$\phi = \pm|\phi_-|$ are degenerate global minima with $V(\pm|\phi_-|) < d$. -/
theorem tripleWellPotential_caseI_neg_a {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) :
    0 < tripleWellRootMinus a b c ∧
      (∀ ϕ : ℝ, tripleWellPotentialDeriv a b c ϕ = 0 ↔
        ϕ = 0 ∨ |ϕ| = tripleWellRootMinus a b c) ∧
      IsLocalMax (tripleWellPotential a b c d) 0 ∧
      tripleWellPotential a b c d (tripleWellRootMinus a b c) < d ∧
      tripleWellPotential a b c d (-tripleWellRootMinus a b c) =
        tripleWellPotential a b c d (tripleWellRootMinus a b c) ∧
      (∀ ϕ : ℝ, tripleWellPotential a b c d (tripleWellRootMinus a b c) ≤
        tripleWellPotential a b c d ϕ) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hdisc_pos : 0 < c ^ 2 - 4 * a * b := by nlinarith [mul_neg_of_neg_of_pos ha hb]
  have hs_gt : |c| < √(c ^ 2 - 4 * a * b) := by
    rw [← Real.sqrt_sq (abs_nonneg c), sq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) (by nlinarith [mul_neg_of_neg_of_pos ha hb])
  have hrp_neg : tripleWellRootPlus a b c < 0 := by
    rw [tripleWellRootPlus_def]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hrm_pos : 0 < tripleWellRootMinus a b c := by
    rw [tripleWellRootMinus_def]
    exact div_pos (by linarith [abs_nonneg c]) (by positivity)
  have hderiv_neg : ∀ r : ℝ, 0 < r → r < tripleWellRootMinus a b c →
      tripleWellPotentialDeriv a b c r < 0 := by
    intro r hr0 hrm
    rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc_pos.le, abs_of_pos hr0]
    have h1 : 0 < r - tripleWellRootPlus a b c := by linarith
    have h2 : r - tripleWellRootMinus a b c < 0 := by linarith
    exact mul_neg_of_pos_of_neg hr0 (mul_neg_of_pos_of_neg (mul_pos hb h1) h2)
  have hderiv_pos : ∀ r : ℝ, tripleWellRootMinus a b c < r →
      0 < tripleWellPotentialDeriv a b c r := by
    intro r hrm
    have hr0 : 0 < r := lt_trans hrm_pos hrm
    rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc_pos.le, abs_of_pos hr0]
    have h1 : 0 < r - tripleWellRootPlus a b c := by linarith
    have h2 : 0 < r - tripleWellRootMinus a b c := by linarith
    positivity
  have hanti : AntitoneOn (tripleWellPotential a b c d)
      (Set.Icc 0 (tripleWellRootMinus a b c)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ ↦ (hasDerivAt_tripleWellPotential a b c d x).continuousAt.continuousWithinAt)
      (fun x _ ↦
        (hasDerivAt_tripleWellPotential a b c d x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hasDerivAt_tripleWellPotential a b c d x).deriv]
        exact (hderiv_neg x hx.1 hx.2).le)
  have hmono : MonotoneOn (tripleWellPotential a b c d)
      (Set.Ici (tripleWellRootMinus a b c)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ ↦ (hasDerivAt_tripleWellPotential a b c d x).continuousAt.continuousWithinAt)
      (fun x _ ↦
        (hasDerivAt_tripleWellPotential a b c d x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hasDerivAt_tripleWellPotential a b c d x).deriv]
        exact (hderiv_pos x hx).le)
  have hlt_d : tripleWellPotential a b c d (tripleWellRootMinus a b c) < d := by
    rw [← tripleWellPotential_zero a b c d, ← sub_neg, potential_at_rootMinus hb hdisc_pos.le]
    have hrm_sq : 0 < tripleWellRootMinus a b c ^ 2 / 12 := by positivity
    have hnum_neg : 6 * a * b - c ^ 2 - |c| * √(c ^ 2 - 4 * a * b) < 0 := by
      have h1 : 6 * a * b < 0 := by nlinarith [mul_neg_of_neg_of_pos ha hb]
      nlinarith [sq_nonneg c, mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg (c ^ 2 - 4 * a * b))]
    exact mul_neg_of_pos_of_neg hrm_sq (div_neg_of_neg_of_pos hnum_neg (by positivity))
  refine ⟨hrm_pos, fun ϕ ↦ ?_, ?_, hlt_d, tripleWellPotential_neg a b c d _, fun ϕ ↦ ?_⟩
  · rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc_pos.le]
    simp only [mul_eq_zero, sub_eq_zero, hb0, false_or]
    constructor
    · rintro (rfl | h1 | h2)
      · exact Or.inl rfl
      · exact absurd h1 (ne_of_gt (lt_of_lt_of_le hrp_neg (abs_nonneg ϕ)))
      · exact Or.inr h2
    · rintro (rfl | h2)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h2)
  · rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
    refine ⟨Set.Ioo (-tripleWellRootMinus a b c) (tripleWellRootMinus a b c),
      fun x hx ↦ ?_, isOpen_Ioo, ⟨neg_lt_zero.mpr hrm_pos, hrm_pos⟩⟩
    have hxabs : |x| < tripleWellRootMinus a b c := abs_lt.mpr hx
    rw [← tripleWellPotential_neg a b c d x]
    have hd_abs : tripleWellPotential a b c d |x| ≤ tripleWellPotential a b c d 0 := by
      simpa using hanti ⟨le_rfl, hrm_pos.le⟩ ⟨abs_nonneg x, hxabs.le⟩ (abs_nonneg x)
    rcases abs_cases x with ⟨_, h0⟩ | ⟨_, h0⟩
    · simpa [abs_of_nonneg h0, tripleWellPotential_neg] using hd_abs
    · simpa [abs_of_neg h0] using hd_abs
  · have habs : tripleWellPotential a b c d (tripleWellRootMinus a b c) ≤
        tripleWellPotential a b c d |ϕ| := by
      rcases le_or_gt |ϕ| (tripleWellRootMinus a b c) with hle | hgt
      · exact hanti ⟨abs_nonneg ϕ, hle⟩ ⟨hrm_pos.le, le_rfl⟩ hle
      · exact hmono le_rfl hgt.le hgt.le
    rcases abs_cases ϕ with ⟨h1, _⟩ | ⟨h1, _⟩
    · simpa [h1] using habs
    · simpa [h1, tripleWellPotential_neg] using habs

/-- **Case II ($a, b < 0$)**: $\phi = 0$ is the unique critical point and strict global maximum;
contrary to Eq. `(4)` in the source, no nonzero real extrema or minima exist. -/
theorem tripleWellPotential_caseII {a b c d : ℝ} (ha : a < 0) (hb : b < 0) :
    (∀ ϕ : ℝ, tripleWellPotentialDeriv a b c ϕ = 0 ↔ ϕ = 0) ∧
      (∀ ϕ : ℝ, ϕ ≠ 0 → tripleWellPotential a b c d ϕ < tripleWellPotential a b c d 0) := by
  refine ⟨fun ϕ ↦ ?_, fun ϕ hϕ ↦ ?_⟩
  · rw [tripleWellPotentialDeriv_def, mul_eq_zero]
    have hneg : a - |c| * |ϕ| + b * |ϕ| ^ 2 < 0 := by
      have h1 : 0 ≤ |c| * |ϕ| := by positivity
      have h2 : b * |ϕ| ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hb) (sq_nonneg _)
      linarith
    exact ⟨fun h ↦ h.resolve_right (ne_of_lt hneg), fun h ↦ Or.inl h⟩
  · rw [← sub_neg, potential_diff_identity]
    have hr2 : 0 < ϕ ^ 2 / 12 := by positivity
    have hneg : 6 * a - 4 * |c| * |ϕ| + 3 * b * ϕ ^ 2 < 0 := by
      have h1 : 0 ≤ 4 * |c| * |ϕ| := by positivity
      have h2 : 3 * b * ϕ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
    exact mul_neg_of_pos_of_neg hr2 hneg

/-- Concrete counterexample at $a = -1, b = -1, c = 3$ refuting Eq. `(4)`: no nonzero critical
point exists, the discriminant $c^2 + 4|a|b = 5 > 0$ is positive, and the expression in Eq. `(4)`
is strictly negative rather than a positive modulus. -/
theorem caseII_eq4_counterexample :
    (∀ ϕ : ℝ, tripleWellPotentialDeriv (-1) (-1) 3 ϕ = 0 ↔ ϕ = 0) ∧
      0 < (3 : ℝ) ^ 2 + 4 * |(-1 : ℝ)| * (-1) ∧
      (|(3 : ℝ)| + √((3 : ℝ) ^ 2 + 4 * |(-1 : ℝ)| * (-1))) / (2 * (-1)) < 0 := by
  refine ⟨(tripleWellPotential_caseII (d := 0) (by norm_num) (by norm_num)).1,
    by norm_num, ?_⟩
  have hpos : 0 ≤ √((3 : ℝ) ^ 2 + 4 * |(-1 : ℝ)| * (-1)) := Real.sqrt_nonneg _
  have hnum : 0 < |(3 : ℝ)| + √((3 : ℝ) ^ 2 + 4 * |(-1 : ℝ)| * (-1)) := by
    have h3 : |(3 : ℝ)| = 3 := by norm_num
    linarith
  exact div_neg_of_pos_of_neg hnum (by norm_num)

/-- **Case III ($b > 0, a = 0$, Eq. `(5)`)**: Critical points are $\phi = 0$ and
$\phi = \pm |c|/b$; for $c \ne 0$, $\pm |c|/b$ are degenerate global minima and $\phi = 0$ is a
strict local maximum. -/
theorem tripleWellPotential_caseIII {b c d : ℝ} (hb : 0 < b) (hc : c ≠ 0) :
    (∀ ϕ : ℝ, tripleWellPotentialDeriv 0 b c ϕ = 0 ↔ ϕ = 0 ∨ |ϕ| = |c| / b) ∧
      tripleWellPotential 0 b c d (|c| / b) < d ∧
      (∀ ϕ : ℝ, tripleWellPotential 0 b c d (|c| / b) ≤ tripleWellPotential 0 b c d ϕ) ∧
      IsLocalMax (tripleWellPotential 0 b c d) 0 := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hval : tripleWellPotential 0 b c d (|c| / b) = d - |c| ^ 4 / (12 * b ^ 3) := by
    rw [tripleWellPotential_def, abs_of_pos (div_pos hcabs hb)]
    field_simp
    ring
  refine ⟨fun ϕ ↦ ?_, ?_, fun ϕ ↦ ?_, ?_⟩
  · rw [tripleWellPotentialDeriv_def]
    have hfac : ϕ * (0 - |c| * |ϕ| + b * |ϕ| ^ 2) = ϕ * |ϕ| * (b * |ϕ| - |c|) := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero, abs_eq_zero, sub_eq_zero]
    constructor
    · rintro ((rfl | rfl) | h)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (eq_div_of_mul_eq hb0 (by linarith))
    · rintro (rfl | h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (by rw [h]; field_simp)
  · rw [hval]
    have : 0 < |c| ^ 4 / (12 * b ^ 3) := by positivity
    linarith
  · rw [hval]
    have hfac2 : tripleWellPotential 0 b c d ϕ - (d - |c| ^ 4 / (12 * b ^ 3)) =
        ((|ϕ| - |c| / b) ^ 2 * (3 * b ^ 2 * |ϕ| ^ 2 + 2 * b * |c| * |ϕ| + |c| ^ 2)) / (12 * b) := by
      rw [tripleWellPotential_def]
      field_simp
      rw [← sq_abs ϕ]
      ring
    have hpos_div : 0 ≤ ((|ϕ| - |c| / b) ^ 2 *
        (3 * b ^ 2 * |ϕ| ^ 2 + 2 * b * |c| * |ϕ| + |c| ^ 2)) / (12 * b) := by positivity
    linarith
  · rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
    refine ⟨Set.Ioo (-(|c| / b)) (|c| / b), fun x hx ↦ ?_, isOpen_Ioo,
      ⟨neg_lt_zero.mpr (div_pos hcabs hb), div_pos hcabs hb⟩⟩
    have hxabs : |x| < |c| / b := abs_lt.mpr hx
    have hxb : b * |x| < |c| := by linarith [(lt_div_iff₀ hb).mp hxabs]
    have hdiff : tripleWellPotential 0 b c d x - d =
        (x ^ 2 / 12) * (3 * b * |x| ^ 2 - 4 * |c| * |x|) := by
      have hx4 : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [sq_abs]
          _ = x ^ 4 := by ring
      rw [tripleWellPotential_def, ← sq_abs x, ← hx4]
      ring
    have hneg_fac : 3 * b * |x| ^ 2 - 4 * |c| * |x| ≤ 0 := by
      have h1 : b * |x| ^ 2 ≤ |c| * |x| := by
        calc b * |x| ^ 2 = (b * |x|) * |x| := by ring
          _ ≤ |c| * |x| := mul_le_mul_of_nonneg_right (le_of_lt hxb) (abs_nonneg x)
      have h2 : 0 ≤ |c| * |x| := by positivity
      linarith
    have hnonpos : (x ^ 2 / 12) * (3 * b * |x| ^ 2 - 4 * |c| * |x|) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg_fac
    rw [tripleWellPotential_zero]
    linarith

/-- Concrete and general witnesses refuting the inflection-point description in Case I ($a = 0$,
line 129) and Case III (line 151): for $b > 0$ and $c \ne 0$, $V(\phi) < V(0)$ on both sides
$0 < |\phi| < \frac{4|c|}{3b}$, so $\phi = 0$ is a strict local maximum rather than an inflection
point. -/
theorem caseIII_strict_local_max {b c d : ℝ} (hb : 0 < b) :
    (∀ ϕ : ℝ, 0 < |ϕ| → |ϕ| < 4 * |c| / (3 * b) →
        tripleWellPotential 0 b c d ϕ < tripleWellPotential 0 b c d 0) ∧
      tripleWellPotential 0 1 1 0 1 < tripleWellPotential 0 1 1 0 0 ∧
      tripleWellPotential 0 1 1 0 (-1) < tripleWellPotential 0 1 1 0 0 := by
  refine ⟨fun ϕ hpos hlt ↦ ?_, by norm_num [tripleWellPotential_def],
    by norm_num [tripleWellPotential_def]⟩
  rw [tripleWellPotential_zero, ← sub_neg]
  have hdiff : tripleWellPotential 0 b c d ϕ - d =
      (ϕ ^ 2 / 12) * (3 * b * |ϕ| ^ 2 - 4 * |c| * |ϕ|) := by
    have hx4 : |ϕ| ^ 4 = ϕ ^ 4 := by
      calc |ϕ| ^ 4 = (|ϕ| ^ 2) ^ 2 := by ring
        _ = (ϕ ^ 2) ^ 2 := by rw [sq_abs]
        _ = ϕ ^ 4 := by ring
    rw [tripleWellPotential_def, ← sq_abs ϕ, ← hx4]; ring
  have hlt' : 3 * b * |ϕ| < 4 * |c| := by
    linarith [(lt_div_iff₀' (by positivity : 0 < 3 * b)).mp hlt]
  have hfac_neg : 3 * b * |ϕ| ^ 2 - 4 * |c| * |ϕ| < 0 := by
    nlinarith [mul_lt_mul_of_pos_right hlt' hpos]
  rw [hdiff]
  exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero (abs_pos.mp hpos)) (by norm_num)) hfac_neg

/-- **Case IV ($a > 0, b = 0$)**: Critical points are $\phi = 0$ (strict local minimum) and
$\phi = \pm a/|c|$ (strict local maxima) for $c \ne 0$. -/
theorem tripleWellPotential_caseIV {a c d : ℝ} (ha : 0 < a) (hc : c ≠ 0) :
    (∀ ϕ : ℝ, tripleWellPotentialDeriv a 0 c ϕ = 0 ↔ ϕ = 0 ∨ |ϕ| = a / |c|) ∧
      IsLocalMin (tripleWellPotential a 0 c d) 0 ∧
      IsLocalMax (tripleWellPotential a 0 c d) (a / |c|) ∧
      IsLocalMax (tripleWellPotential a 0 c d) (-(a / |c|)) := by
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hc0 : |c| ≠ 0 := ne_of_gt hcabs
  have hr_pos : 0 < a / |c| := div_pos ha hcabs
  have hmax_pos : IsLocalMax (tripleWellPotential a 0 c d) (a / |c|) := by
    apply localMax_of_deriv_sign hr_pos (lt_add_one (a / |c|))
      (hasDerivAt_tripleWellPotential a 0 c d)
    · intro x hx
      rw [tripleWellPotentialDeriv_def, abs_of_pos hx.1]
      have hxc : |c| * x < a := (lt_div_iff₀' hcabs).mp hx.2
      have hfac : a - |c| * x + 0 * x ^ 2 = a - |c| * x := by ring
      rw [hfac]
      exact le_of_lt (mul_pos hx.1 (sub_pos.mpr hxc))
    · intro x hx
      have hx0 : 0 < x := lt_trans hr_pos hx.1
      rw [tripleWellPotentialDeriv_def, abs_of_pos hx0]
      have hxc : a < |c| * x := (div_lt_iff₀' hcabs).mp hx.1
      have hfac : a - |c| * x + 0 * x ^ 2 = a - |c| * x := by ring
      rw [hfac]
      exact le_of_lt (mul_neg_of_pos_of_neg hx0 (sub_neg.mpr hxc))
  refine ⟨fun ϕ ↦ ?_, ?_, hmax_pos,
    isLocalMax_neg_of_even (tripleWellPotential_neg a 0 c d) hmax_pos⟩
  · rw [tripleWellPotentialDeriv_def]
    have hfac : ϕ * (a - |c| * |ϕ| + 0 * |ϕ| ^ 2) = ϕ * (a - |c| * |ϕ|) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (eq_div_of_mul_eq hc0 (by linarith))
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (by rw [h]; field_simp)
  · rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
    refine ⟨Set.Ioo (-(a / |c|)) (a / |c|), fun x hx ↦ ?_, isOpen_Ioo,
      ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩⟩
    have hxc : |c| * |x| < a := (lt_div_iff₀' hcabs).mp (abs_lt.mpr hx)
    rw [tripleWellPotential_zero, tripleWellPotential_def]
    have hdiff : (a / 2) * x ^ 2 - (|c| / 3) * x ^ 2 * |x| + (0 / 4) * x ^ 4 + d - d =
        (x ^ 2 / 6) * (3 * a - 2 * |c| * |x|) := by ring
    have hnonneg : 0 ≤ (x ^ 2 / 6) * (3 * a - 2 * |c| * |x|) := by
      have : 0 ≤ 3 * a - 2 * |c| * |x| := by linarith [mul_nonneg (abs_nonneg c) (abs_nonneg x)]
      positivity
    linarith

/-- Counterexample showing that in Case IV ($a > 0, b = 0, c \ne 0$, line 157), $\phi = 0$ is
only a strict local minimum rather than an absolute minimum: $V(2a/|c|) < V(0)$ and specifically
at $a = 1, c = 1, d = 0$ we have $V(2) = -2/3 < 0 = V(0)$. -/
theorem caseIV_not_global_min {a c d : ℝ} (ha : 0 < a) (hc : c ≠ 0) :
    tripleWellPotential a 0 c d (2 * a / |c|) < tripleWellPotential a 0 c d 0 ∧
      tripleWellPotential 1 0 1 0 2 < tripleWellPotential 1 0 1 0 0 := by
  have hc0 : 0 < |c| := abs_pos.mpr hc
  refine ⟨?_, by norm_num [tripleWellPotential_def]⟩
  rw [tripleWellPotential_zero, tripleWellPotential_def, abs_of_pos (div_pos (by positivity) hc0)]
  have hdiff : (a / 2) * (2 * a / |c|) ^ 2 - |c| / 3 * (2 * a / |c|) ^ 2 * (2 * a / |c|) +
      0 / 4 * (2 * a / |c|) ^ 4 + d - d = -(2 * a ^ 3 / (3 * |c| ^ 2)) := by
    field_simp [hc0.ne']; ring
  have hneg : -(2 * a ^ 3 / (3 * |c| ^ 2)) < 0 := neg_lt_zero.mpr (by positivity)
  linarith

/-- Case V potential (line 163), where $-|c|$ is replaced by $+|c|$ for $a, b, c < 0$. -/
@[expose] noncomputable def tripleWellPotentialCaseV (a b c d ϕ : ℝ) : ℝ :=
  (a / 2) * ϕ ^ 2 + (|c| / 3) * ϕ ^ 2 * |ϕ| + (b / 4) * ϕ ^ 4 + d

theorem tripleWellPotentialCaseV_def (a b c d ϕ : ℝ) :
    tripleWellPotentialCaseV a b c d ϕ =
      (a / 2) * ϕ ^ 2 + (|c| / 3) * ϕ ^ 2 * |ϕ| + (b / 4) * ϕ ^ 4 + d := rfl

theorem tripleWellPotentialCaseV_eq_neg_tripleWellPotential (a b c d ϕ : ℝ) :
    tripleWellPotentialCaseV a b c d ϕ = -tripleWellPotential (-a) (-b) c (-d) ϕ := by
  rw [tripleWellPotentialCaseV_def, tripleWellPotential_def]
  ring

/-- **Case V ($a, b, c < 0$ with $c^2 > 4|a||b|$, Eq. `(6)`)**: Critical points are $\phi = 0$,
$\phi = \pm|\phi_+|$, and $\phi = \pm|\phi_-|$. Using Eq. `(6)`'s sign order
($|\phi_-| = \frac{|c|-\sqrt{c^2-4|a||b|}}{2|b|}$, formalized by `tripleWellRootPlus |a| |b| c`,
and $|\phi_+| = \frac{|c|+\sqrt{c^2-4|a||b|}}{2|b|}$, formalized by `tripleWellRootMinus |a| |b| c`,
reversing Case I's subscript convention), $\phi = 0$ and the outer critical points
$\pm|\phi_+|$ are local maxima while the inner critical points $\pm|\phi_-|$ are local minima, in
agreement with lines 170–171. -/
theorem tripleWellPotential_caseV {a b c d : ℝ}
    (ha : a < 0) (hb : b < 0) (hc : 4 * |a| * |b| < c ^ 2) :
    IsLocalMax (tripleWellPotentialCaseV a b c d) 0 ∧
      IsLocalMin (tripleWellPotentialCaseV a b c d) (tripleWellRootPlus |a| |b| c) ∧
      IsLocalMin (tripleWellPotentialCaseV a b c d) (-tripleWellRootPlus |a| |b| c) ∧
      IsLocalMax (tripleWellPotentialCaseV a b c d) (tripleWellRootMinus |a| |b| c) ∧
      IsLocalMax (tripleWellPotentialCaseV a b c d) (-tripleWellRootMinus |a| |b| c) := by
  have ha' : 0 < -a := neg_pos.mpr ha
  have hb' : 0 < -b := neg_pos.mpr hb
  have h1 : |a| = -a := abs_of_neg ha
  have h2 : |b| = -b := abs_of_neg hb
  have hc' : 4 * (-a) * (-b) < c ^ 2 := by simpa [h1, h2] using hc
  have hfn : tripleWellPotentialCaseV a b c d =
      fun x ↦ -tripleWellPotential (-a) (-b) c (-d) x := by
    ext x
    exact tripleWellPotentialCaseV_eq_neg_tripleWellPotential a b c d x
  rw [hfn, h1, h2]
  by_cases hregime : c ^ 2 < (9 / 2) * (-a) * (-b)
  · obtain ⟨hglob, hminp, hminm, hmaxp, hmaxm⟩ :=
      tripleWellPotential_caseI_metastable (d := -d) ha' hb' hc' hregime
    refine ⟨?_, hmaxp.neg, hmaxm.neg, hminp.neg, hminm.neg⟩
    rw [IsLocalMax, IsMaxFilter, eventually_nhds_iff]
    refine ⟨Set.univ, fun x _ ↦ ?_, isOpen_univ, trivial⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact neg_le_neg (le_of_lt (hglob x hx))
  · push Not at hregime
    rcases eq_or_lt_of_le hregime with heq | hgt
    · have hc0 : c ≠ 0 := by
        intro h0
        rw [h0] at hc'
        nlinarith [mul_pos ha' hb']
      have hcrit : 2 * c ^ 2 = 9 * (-a) * (-b) := by linarith
      obtain ⟨hrm, hval, _, hge, _⟩ :=
        tripleWellPotential_caseI_degenerate (d := -d) ha' hb' hc0 hcrit
      have hmin0 : IsLocalMin (tripleWellPotential (-a) (-b) c (-d)) 0 := by
        rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
        exact ⟨Set.univ, fun x _ ↦ by simpa using hge x, isOpen_univ, trivial⟩
      have hminrm : IsLocalMin (tripleWellPotential (-a) (-b) c (-d))
          (tripleWellRootMinus (-a) (-b) c) := by
        rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
        exact ⟨Set.univ, fun x _ ↦ by rw [hval]; exact hge x, isOpen_univ, trivial⟩
      have hminrm_neg : IsLocalMin (tripleWellPotential (-a) (-b) c (-d))
          (-tripleWellRootMinus (-a) (-b) c) := by
        rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
        exact ⟨Set.univ, fun x _ ↦ by rw [tripleWellPotential_neg, hval]; exact hge x,
          isOpen_univ, trivial⟩
      have hrp_pos : 0 < tripleWellRootPlus (-a) (-b) c := rootPlus_pos ha' hb' hc'
      have hrp_lt : tripleWellRootPlus (-a) (-b) c < tripleWellRootMinus (-a) (-b) c :=
        rootPlus_lt_rootMinus hb' hc'
      have hmaxp : IsLocalMax (tripleWellPotential (-a) (-b) c (-d))
          (tripleWellRootPlus (-a) (-b) c) := by
        have hb0 : -b ≠ 0 := ne_of_gt hb'
        have hdisc : 0 ≤ c ^ 2 - 4 * (-a) * (-b) := by linarith
        apply localMax_of_deriv_sign hrp_pos hrp_lt
          (hasDerivAt_tripleWellPotential (-a) (-b) c (-d))
        · intro x hx
          rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_pos hx.1]
          have h1' : x - tripleWellRootPlus (-a) (-b) c < 0 := sub_neg.mpr hx.2
          have h2' : x - tripleWellRootMinus (-a) (-b) c < 0 := sub_neg.mpr (lt_trans hx.2 hrp_lt)
          have hprod : 0 < (-b) * (x - tripleWellRootPlus (-a) (-b) c) *
              (x - tripleWellRootMinus (-a) (-b) c) :=
            mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hb' h1') h2'
          exact le_of_lt (mul_pos hx.1 hprod)
        · intro x hx
          have hx0 : 0 < x := lt_trans hrp_pos hx.1
          rw [tripleWellPotentialDeriv_def, quadratic_root_factor hb0 hdisc, abs_of_pos hx0]
          have h1' : 0 < x - tripleWellRootPlus (-a) (-b) c := sub_pos.mpr hx.1
          have h2' : x - tripleWellRootMinus (-a) (-b) c < 0 := sub_neg.mpr hx.2
          have hprod : (-b) * (x - tripleWellRootPlus (-a) (-b) c) *
              (x - tripleWellRootMinus (-a) (-b) c) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos hb' h1') h2'
          exact le_of_lt (mul_neg_of_pos_of_neg hx0 hprod)
      have hmaxm : IsLocalMax (tripleWellPotential (-a) (-b) c (-d))
          (-tripleWellRootPlus (-a) (-b) c) :=
        isLocalMax_neg_of_even (tripleWellPotential_neg (-a) (-b) c (-d)) hmaxp
      exact ⟨hmin0.neg, hmaxp.neg, hmaxm.neg, hminrm.neg, hminrm_neg.neg⟩
    · obtain ⟨_, hglob, hmin0, hmaxp, hmaxm⟩ :=
        tripleWellPotential_caseI_broken (d := -d) ha' hb' hgt
      have hminrm : IsLocalMin (tripleWellPotential (-a) (-b) c (-d))
          (tripleWellRootMinus (-a) (-b) c) := by
        rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
        exact ⟨Set.univ, fun x _ ↦ hglob x, isOpen_univ, trivial⟩
      have hminrm_neg : IsLocalMin (tripleWellPotential (-a) (-b) c (-d))
          (-tripleWellRootMinus (-a) (-b) c) := by
        rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
        exact ⟨Set.univ, fun x _ ↦ by rw [tripleWellPotential_neg]; exact hglob x,
          isOpen_univ, trivial⟩
      exact ⟨hmin0.neg, hmaxp.neg, hmaxm.neg, hminrm.neg, hminrm_neg.neg⟩

private lemma caseV_upper_bound {a b c d M : ℝ} (hb : b < 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ϕ : ℝ, K ≤ |ϕ| → tripleWellPotentialCaseV a b c d ϕ ≤ M := by
  have hbpos : 0 < -b / 4 := by linarith
  let C : ℝ := |a| / 2 + |c| / 3 + |d| + |M|
  refine ⟨max 1 (C / (-b / 4)), le_trans zero_le_one (le_max_left _ _), fun ϕ hϕ ↦ ?_⟩
  have h1 : 1 ≤ |ϕ| := le_trans (le_max_left _ _) hϕ
  have h2 : C / (-b / 4) ≤ |ϕ| := le_trans (le_max_right _ _) hϕ
  have hC : C ≤ (-b / 4) * |ϕ| := by linarith [(div_le_iff₀ hbpos).mp h2]
  have h3 : 1 ≤ |ϕ| ^ 3 := one_le_pow₀ h1
  have ha_bd : (a / 2) * ϕ ^ 2 ≤ (|a| / 2) * |ϕ| ^ 3 := by
    have ha1 : (a / 2) * ϕ ^ 2 ≤ |a| / 2 * |ϕ| ^ 2 := by
      rw [← sq_abs ϕ]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self a) (by norm_num))
        (sq_nonneg _)
    have ha2 : |a| / 2 * |ϕ| ^ 2 ≤ |a| / 2 * |ϕ| ^ 3 := by
      have : |ϕ| ^ 2 ≤ |ϕ| ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hd_bd : d ≤ |d| * |ϕ| ^ 3 := by
    have : |d| ≤ |d| * |ϕ| ^ 3 := le_mul_of_one_le_right (abs_nonneg d) h3
    linarith [le_abs_self d]
  have hc_eq : (|c| / 3) * ϕ ^ 2 * |ϕ| = (|c| / 3) * |ϕ| ^ 3 := by
    rw [← sq_abs ϕ]; ring
  have hb_eq : (b / 4) * ϕ ^ 4 = (b / 4) * |ϕ| * |ϕ| ^ 3 := by
    have h4 : ϕ ^ 4 = |ϕ| ^ 4 := by
      calc ϕ ^ 4 = (ϕ ^ 2) ^ 2 := by ring
        _ = (|ϕ| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |ϕ| ^ 4 := by ring
    rw [h4]; ring
  have hfac : tripleWellPotentialCaseV a b c d ϕ ≤
      |ϕ| ^ 3 * ((b / 4) * |ϕ| + |c| / 3 + |a| / 2 + |d|) := by
    rw [tripleWellPotentialCaseV_def]
    linarith
  have hlin : (b / 4) * |ϕ| + |c| / 3 + |a| / 2 + |d| ≤ -|M| := by
    dsimp only [C] at hC
    linarith
  have hmul : |ϕ| ^ 3 * ((b / 4) * |ϕ| + |c| / 3 + |a| / 2 + |d|) ≤ |ϕ| ^ 3 * (-|M|) :=
    mul_le_mul_of_nonneg_left hlin (by positivity)
  have hM : |ϕ| ^ 3 * (-|M|) ≤ -|M| := by
    have : |M| ≤ |ϕ| ^ 3 * |M| := le_mul_of_one_le_left (abs_nonneg M) h3
    linarith
  linarith [neg_abs_le M]

/-- Asymptotic behavior in **Case V ($b < 0$, lines 169–170)**:
$V(\phi) \to -\infty$ as $\phi \to \pm\infty$. -/
theorem tripleWellPotential_caseV_tendsto_atBot {a c d : ℝ} {b : ℝ} (hb : b < 0) :
    Filter.Tendsto (tripleWellPotentialCaseV a b c d) Filter.atTop Filter.atBot ∧
      Filter.Tendsto (tripleWellPotentialCaseV a b c d) Filter.atBot Filter.atBot := by
  refine ⟨Filter.tendsto_atBot.mpr fun M ↦ ?_, Filter.tendsto_atBot.mpr fun M ↦ ?_⟩
  · obtain ⟨K, _, hK⟩ := caseV_upper_bound (a := a) (c := c) (d := d) (M := M) hb
    exact Filter.eventually_atTop.mpr ⟨K, fun ϕ hϕ ↦ hK ϕ (le_trans hϕ (le_abs_self ϕ))⟩
  · obtain ⟨K, _, hK⟩ := caseV_upper_bound (a := a) (c := c) (d := d) (M := M) hb
    refine Filter.eventually_atBot.mpr ⟨-K, fun ϕ hϕ ↦ hK ϕ ?_⟩
    rw [← abs_neg]
    exact le_trans (by linarith) (le_abs_self (-ϕ))

/-- Ginzburg–Landau free energy density $F_T$ from Eq. `(6d)`. -/
@[expose] noncomputable def ginzburgLandauEnergy (G a b c ϕ dϕ : ℝ) : ℝ :=
  (G / 2) * dϕ ^ 2 + tripleWellPotential a b c 0 ϕ

/-- Rescaled free energy density from Eq. `(6f)`. -/
@[expose] noncomputable def rescaledFreeEnergy (g μ η dη : ℝ) : ℝ :=
  g * dη ^ 2 + (μ / 2) * η ^ 2 - (1 / 3) * η ^ 2 * |η| + (1 / 4) * η ^ 4

/-- Dimensional rescaling identity Eqs. `(6d)`–`(6f)`: dividing $F_T$ by $F_R = c^4 / b^3$ with
$\eta = b\phi/|c|$ yields the one-parameter rescaled energy with $\mu = ab/c^2$ and
$g = Gb/(2c^2)$. -/
theorem ginzburgLandauEnergy_div_scale {G a b c ϕ dϕ : ℝ} (hb : 0 < b) (hc : c ≠ 0) :
    ginzburgLandauEnergy G a b c ϕ dϕ / (c ^ 4 / b ^ 3) =
      rescaledFreeEnergy (G * b / (2 * c ^ 2)) (a * b / c ^ 2) (b * ϕ / |c|) (b * dϕ / |c|) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hcabs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have habs_div : abs (b * ϕ / |c|) = b * |ϕ| / |c| := by
    rw [abs_div, abs_mul, abs_of_pos hb, abs_abs]
  rw [ginzburgLandauEnergy, tripleWellPotential_def, rescaledFreeEnergy, habs_div]
  have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
  have hcpow : |c| ^ 4 = c ^ 4 := by
    calc |c| ^ 4 = (|c| ^ 2) ^ 2 := by ring
      _ = (c ^ 2) ^ 2 := by rw [hcsq]
      _ = c ^ 4 := by ring
  field_simp
  ring_nf
  rw [show |c| ^ 5 = |c| * |c| ^ 4 by ring, hcpow, hcsq]
  ring

end Papers.arxiv_2507_19769
