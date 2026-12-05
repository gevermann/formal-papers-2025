module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2508_07420.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5 Benchmark Models and Nonlinearities (`arXiv:2508.07420v1`, §5)

This module formalizes the concrete initial data and nonlinear constitutive relations studied in
the benchmark models of Section 5 of Javed, Mitra, and Pop (`arXiv:2508.07420v1`) under standard
Lean axioms:

1. **Barenblatt self-similar profile**: the porous-medium profile $u_{\mathrm{BB}}(x, t)$ with
   exponent $\nu = (m - 1 + 2 / d)^{-1}$, nonnegativity, compact support outside the sharp front,
   origin peak bound, continuity at $t = 0$, and verification of the initial-data admissibility
   hypothesis `IsValidInitialData` for $0 \le \gamma < 1$ and any admissible $(\omega, \Phi)$.
2. **Biofilm growth singular doubly-degenerate nonlinearity**: $\Phi(u) = (u / (1 - u))^m$ on
   $(0, 1)$, proving degenerate right derivative $\Phi'(0^+) = 0$ at $u = 0$, singular blowup
   $\sup_{u \in [0, 1)} \Phi(u) = \infty$ at $\omega = 1$, convexity on $[0, 1)$, full
   verification of `IsDiffusionPhi 1 (biofilmPhi m)`, existence and uniqueness of the unit-slope
   transition point $u^* \in (0, 1)$, and `HasExtraRegularity 1 (biofilmPhi m) uStar` for all
   $m > 1$.
3. **Richards equation van Genuchten curves**: the nondimensional saturation relation $S(p)$ and
   relative permeability curve $\kappa(s)$ for $\lambda \in (0, 1)$, establishing strict range
   bounds in $(0, 1)$, strict monotonicity of $S$ on $(-\infty, 1]$, global monotonicity of $S$ on
   $\mathbb{R}$, and nonnegativity of $\kappa$.

## Main declarations

* `Papers.arxiv_2508_07420.barenblattNu`, `barenblattProfile`, `barenblattNu_pos`,
  `barenblattProfile_nonneg`, `barenblattProfile_zero_origin`, `barenblattProfile_zero_le`,
  `barenblattProfile_eq_zero_of_norm_sq_ge`, `continuous_barenblattProfile_zero`,
  `isValidInitialData_barenblattProfile_zero`: Barenblatt profile and initial-data admissibility.
* `Papers.arxiv_2508_07420.biofilmPhi`, `biofilmPhi_nonneg`, `hasDerivAt_biofilmPhi_of_mem_Ioo`,
  `deriv_biofilmPhi_of_mem_Ioo`, `deriv_biofilmPhi_eq_div_of_mem_Ioo`, `deriv_biofilmPhi_zero`,
  `not_bddAbove_biofilmPhi`, `strictMonoOn_deriv_biofilmPhi`, `continuousOn_biofilmPhi`,
  `convexOn_biofilmPhi`, `isDiffusionPhi_biofilmPhi`, `existsUnique_uStar_biofilmPhi`,
  `hasExtraRegularity_biofilmPhi`: singular doubly-degenerate biofilm diffusion model.
* `Papers.arxiv_2508_07420.vanGenuchtenS`, `vanGenuchtenKappa`, `vanGenuchtenS_mem_Ioo`,
  `strictMonoOn_vanGenuchtenS`, `monotone_vanGenuchtenS`, `vanGenuchtenKappa_nonneg`,
  `vanGenuchtenKappa_mem_Ioo`: nondimensional van Genuchten saturation and permeability curves for
  the Richards equation.

## Source correspondence

* `arXiv:2508.07420v1`, `main.tex:1663-1667`: Barenblatt self-similar
  profile $u_{\mathrm{BB}}(\bm{x}, t)$ and exponent $\nu = (m - 1 + 2 / d)^{-1}$.
* `arXiv:2508.07420v1`, `main.tex:1988-1995`: biofilm equation with singular
  nonlinearity $\Phi(u) = u^m / (1 - u)^m$, initial condition $\gamma \in [0, 1)$, and transition
  point $u^* \in (0, 1)$ satisfying $\Phi'(u^*) = 1$.
* `arXiv:2508.07420v1`, `main.tex:2129-2162`: nondimensional Richards
  equation with van Genuchten saturation $S(p)$ and permeability $\kappa(s)$ for
  $\lambda \in (0, 1)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_07420

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Barenblatt Self-Similar Profile (`main.tex:1663-1667`) -/

section Barenblatt

/-- Self-similarity exponent $\nu = (m - 1 + 2 / d)^{-1}$ of the Barenblatt porous-medium profile
in space dimension $d$ with nonlinearity exponent $m$. -/
noncomputable def barenblattNu (d : ℕ) (m : ℝ) : ℝ :=
  (m - 1 + 2 / (d : ℝ))⁻¹

theorem barenblattNu_def (d : ℕ) (m : ℝ) :
    barenblattNu d m = (m - 1 + 2 / (d : ℝ))⁻¹ := by
  unfold barenblattNu; rfl

/-- Barenblatt self-similar profile in $\mathbb{R}^d$ with exponent $m$ and amplitude parameter
$\gamma$:
$u_{\mathrm{BB}}(x, t) = (1 + t)^{-\nu} \max(\gamma - \frac{\nu (m - 1) \|x\|^2}{2 d m
(t + 1)^{2 \nu / d}}, 0)^{1 / (m - 1)}$. -/
noncomputable def barenblattProfile {d : ℕ} (m γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ℝ :=
  (1 + t) ^ (-barenblattNu d m) *
    (max (γ - barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
      (2 * (d : ℝ) * m * (t + 1) ^ (2 * barenblattNu d m / (d : ℝ)))) 0) ^ ((m - 1)⁻¹)

theorem barenblattProfile_def {d : ℕ} (m γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    barenblattProfile m γ x t =
      (1 + t) ^ (-barenblattNu d m) *
        (max (γ - barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
          (2 * (d : ℝ) * m * (t + 1) ^ (2 * barenblattNu d m / (d : ℝ)))) 0) ^ ((m - 1)⁻¹) := by
  unfold barenblattProfile; rfl

/-- In positive spatial dimension $d \ge 1$ with porous-medium exponent $m > 1$, the Barenblatt
exponent $\nu = (m - 1 + 2 / d)^{-1}$ is strictly positive. -/
theorem barenblattNu_pos {d : ℕ} [NeZero d] {m : ℝ} (hm : 1 < m) :
    0 < barenblattNu d m := by
  rw [barenblattNu_def]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  exact inv_pos.mpr (add_pos hm1 (div_pos two_pos hd))

/-- For all $t \ge 0$, the Barenblatt profile is pointwise nonnegative on $\mathbb{R}^d$. -/
theorem barenblattProfile_nonneg {d : ℕ} {m γ : ℝ} (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : 0 ≤ t) :
    0 ≤ barenblattProfile m γ x t := by
  rw [barenblattProfile_def]
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (le_max_right _ _) _)

/-- At the spatial origin $x = 0$ and initial time $t = 0$, the Barenblatt profile attains the peak
value $\gamma^{1 / (m - 1)}$ whenever $\gamma \ge 0$. -/
theorem barenblattProfile_zero_origin {d : ℕ} {m γ : ℝ} (hγ : 0 ≤ γ) :
    barenblattProfile (d := d) m γ 0 0 = γ ^ ((m - 1)⁻¹) := by
  rw [barenblattProfile_def]
  simp [max_eq_left hγ]

/-- At initial time $t = 0$ with $m > 1$ and $\gamma \ge 0$, the Barenblatt profile is bounded
above everywhere on $\mathbb{R}^d$ by its origin value $\gamma^{1 / (m - 1)}$. -/
theorem barenblattProfile_zero_le {d : ℕ} {m γ : ℝ} (hm : 1 < m) (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    barenblattProfile m γ x 0 ≤ γ ^ ((m - 1)⁻¹) := by
  rw [barenblattProfile_def]
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hnu_nonneg : 0 ≤ barenblattNu d m := by
    rw [barenblattNu_def]
    exact inv_nonneg.mpr (add_nonneg hm1.le (div_nonneg zero_le_two (Nat.cast_nonneg d)))
  have hq_nonneg :
      0 ≤ barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
        (2 * (d : ℝ) * m * ((0 : ℝ) + 1) ^ (2 * barenblattNu d m / (d : ℝ))) := by
    refine div_nonneg (mul_nonneg (mul_nonneg hnu_nonneg hm1.le) (sq_nonneg ‖x‖)) ?_
    have hm0 : 0 ≤ m := by linarith
    positivity
  have hmax :
      max (γ - barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
        (2 * (d : ℝ) * m * ((0 : ℝ) + 1) ^ (2 * barenblattNu d m / (d : ℝ)))) 0 ≤ γ :=
    max_le (sub_le_self γ hq_nonneg) hγ
  calc
    (1 + (0 : ℝ)) ^ (-barenblattNu d m) *
        (max (γ - barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
          (2 * (d : ℝ) * m * ((0 : ℝ) + 1) ^ (2 * barenblattNu d m / (d : ℝ)))) 0) ^
            ((m - 1)⁻¹)
      = (max (γ - barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
          (2 * (d : ℝ) * m * ((0 : ℝ) + 1) ^ (2 * barenblattNu d m / (d : ℝ)))) 0) ^
            ((m - 1)⁻¹) := by
        rw [add_zero, Real.one_rpow, one_mul]
    _ ≤ γ ^ ((m - 1)⁻¹) :=
        Real.rpow_le_rpow (le_max_right _ _) hmax (inv_nonneg.mpr hm1.le)

/-- Outside the moving parabolic front $2 d m (t + 1)^{2 \nu / d} \gamma \le \nu (m - 1) \|x\|^2$
with $d \ge 1$, $m > 1$, and $t \ge 0$, the Barenblatt profile vanishes identically. -/
theorem barenblattProfile_eq_zero_of_norm_sq_ge {d : ℕ} [NeZero d] {m γ t : ℝ} (hm : 1 < m)
    (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * (d : ℝ) * m * (t + 1) ^ (2 * barenblattNu d m / (d : ℝ)) * γ ≤
      barenblattNu d m * (m - 1) * ‖x‖ ^ 2) :
    barenblattProfile m γ x t = 0 := by
  rw [barenblattProfile_def]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hm0 : 0 < m := zero_lt_one.trans hm
  have ht1 : 0 < t + 1 := by linarith
  have hden : 0 < 2 * (d : ℝ) * m * (t + 1) ^ (2 * barenblattNu d m / (d : ℝ)) :=
    mul_pos (mul_pos (mul_pos two_pos hd) hm0) (Real.rpow_pos_of_pos ht1 _)
  have hle :
      γ ≤ barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
        (2 * (d : ℝ) * m * (t + 1) ^ (2 * barenblattNu d m / (d : ℝ))) := by
    rw [le_div_iff₀ hden]
    linarith
  have hmax :
      max (γ - barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
        (2 * (d : ℝ) * m * (t + 1) ^ (2 * barenblattNu d m / (d : ℝ)))) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr hle)
  have hexp_ne : (m - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hm.ne')
  rw [hmax, Real.zero_rpow hexp_ne, mul_zero]

/-- For $m > 1$, the initial Barenblatt profile $x \mapsto u_{\mathrm{BB}}(x, 0)$ is continuous on
$\mathbb{R}^d$. -/
theorem continuous_barenblattProfile_zero {d : ℕ} {m : ℝ} (hm : 1 < m) (γ : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ barenblattProfile m γ x 0) := by
  have hm1 : 0 ≤ (m - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hm.le)
  have hinner :
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        max (γ - barenblattNu d m * (m - 1) * ‖x‖ ^ 2 /
          (2 * (d : ℝ) * m * ((0 : ℝ) + 1) ^ (2 * barenblattNu d m / (d : ℝ)))) 0) := by
    refine Continuous.max (Continuous.sub continuous_const ?_) continuous_const
    exact Continuous.div_const (Continuous.mul continuous_const (continuous_norm.pow 2)) _
  simp_rw [barenblattProfile_def]
  exact Continuous.mul continuous_const (hinner.rpow_const fun _ ↦ Or.inr hm1)

/-- For $m > 1$, $0 \le \gamma < 1$, and any admissible diffusion nonlinearity `(ω, Φ)` satisfying
`IsDiffusionPhi ω Φ`, the initial Barenblatt profile $x \mapsto u_{\mathrm{BB}}(x, 0)$ satisfies
`IsValidInitialData Ω ω Φ` with positive margin $1 - \gamma^{1 / (m - 1)} > 0$. -/
theorem isValidInitialData_barenblattProfile_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ω : EReal} {Φ : ℝ → ℝ} (hΦ : IsDiffusionPhi ω Φ)
    {m γ : ℝ} (hm : 1 < m) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsValidInitialData Ω ω Φ (fun x ↦ barenblattProfile m γ x 0) where
  memLp_top := by
    refine memLp_top_of_bound (continuous_barenblattProfile_zero hm γ).aestronglyMeasurable
      (γ ^ ((m - 1)⁻¹)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (barenblattProfile_nonneg x le_rfl)]
    exact barenblattProfile_zero_le hm hγ0 x
  ae_nonneg := Eventually.of_forall fun x ↦ barenblattProfile_nonneg x le_rfl
  ae_upper := by
    refine Or.inr ⟨1 - γ ^ ((m - 1)⁻¹), ?_, Eventually.of_forall fun x ↦ ?_⟩
    · exact sub_pos.mpr (Real.rpow_lt_one hγ0 hγ1 (inv_pos.mpr (sub_pos.mpr hm)))
    · have hle : barenblattProfile m γ x 0 + (1 - γ ^ ((m - 1)⁻¹)) ≤ 1 := by
        linarith [barenblattProfile_zero_le hm hγ0 x]
      rcases hΦ.omega_cases with rfl | rfl
      · exact EReal.coe_le_coe_iff.mpr hle
      · exact le_top

end Barenblatt

/-! ### Biofilm Growth Singular Nonlinearity (`main.tex:1988-1995`) -/

section Biofilm

/-- Singular doubly-degenerate diffusion nonlinearity for biofilm growth:
$\Phi(u) = (u / (1 - u))^m$ for $u \in (0, 1)$, extended by $0$ outside $(0, 1)$. -/
noncomputable def biofilmPhi (m u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then (u / (1 - u)) ^ m else 0

theorem biofilmPhi_def (m u : ℝ) :
    biofilmPhi m u = if 0 < u ∧ u < 1 then (u / (1 - u)) ^ m else 0 := by
  unfold biofilmPhi; rfl

@[simp]
theorem biofilmPhi_of_mem_Ioo {m u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    biofilmPhi m u = (u / (1 - u)) ^ m := by
  rw [biofilmPhi_def, ite_eq_left ⟨hu.1, hu.2⟩]

@[simp]
theorem biofilmPhi_zero (m : ℝ) : biofilmPhi m 0 = 0 := by
  rw [biofilmPhi_def, ite_eq_right fun h ↦ lt_irrefl 0 h.1]

/-- Pointwise nonnegativity of the biofilm nonlinearity on all of $\mathbb{R}$. -/
theorem biofilmPhi_nonneg (m u : ℝ) : 0 ≤ biofilmPhi m u := by
  rw [biofilmPhi_def]
  split_ifs with h
  · exact Real.rpow_nonneg (div_nonneg h.1.le (sub_pos.mpr h.2).le) m
  · exact le_rfl

private lemma biofilmPhi_eq_raw_of_mem_Ico {m u : ℝ} (hm : 0 < m) (hu : u ∈ Ico (0 : ℝ) 1) :
    biofilmPhi m u = (u / (1 - u)) ^ m := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp [Real.zero_rpow hm.ne']
  · exact biofilmPhi_of_mem_Ioo ⟨hu0, hu.2⟩

private lemma hasDerivAt_biofilmQuot {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun v : ℝ ↦ v / (1 - v)) (1 / (1 - u) ^ 2) u := by
  have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.ne'
  have hd := (hasDerivAt_id' u).fun_div ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)) h1
  convert hd using 1
  ring

private lemma hasDerivAt_biofilmRaw_of_lt_one {m u : ℝ} (hm : 1 < m) (hu : u < 1) :
    HasDerivAt (fun v : ℝ ↦ (v / (1 - v)) ^ m)
      (m * (u / (1 - u)) ^ (m - 1) * (1 / (1 - u) ^ 2)) u :=
  HasDerivAt.comp u (Real.hasDerivAt_rpow_const (p := m) (Or.inr hm.le)) (hasDerivAt_biofilmQuot hu)

/-- Fréchet/scalar derivative of `biofilmPhi m` at any interior concentration $u \in (0, 1)$. -/
theorem hasDerivAt_biofilmPhi_of_mem_Ioo {m u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (biofilmPhi m) (m * (u / (1 - u)) ^ (m - 1) * (1 / (1 - u) ^ 2)) u := by
  have hpos : 0 < u / (1 - u) := div_pos hu.1 (sub_pos.mpr hu.2)
  have hraw : HasDerivAt (fun v : ℝ ↦ (v / (1 - v)) ^ m)
      (m * (u / (1 - u)) ^ (m - 1) * (1 / (1 - u) ^ 2)) u :=
    HasDerivAt.comp u (Real.hasDerivAt_rpow_const (p := m) (Or.inl hpos.ne'))
      (hasDerivAt_biofilmQuot hu.2)
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  exact biofilmPhi_of_mem_Ioo hv

/-- Explicit formula for `deriv (biofilmPhi m) u` on $(0, 1)$. -/
theorem deriv_biofilmPhi_of_mem_Ioo {m u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (biofilmPhi m) u = m * (u / (1 - u)) ^ (m - 1) * (1 / (1 - u) ^ 2) :=
  (hasDerivAt_biofilmPhi_of_mem_Ioo hu).deriv

/-- Equivalent quotient power form $m u^{m - 1} / (1 - u)^{m + 1}$ of `deriv (biofilmPhi m) u` on
$(0, 1)$. -/
theorem deriv_biofilmPhi_eq_div_of_mem_Ioo {m u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (biofilmPhi m) u = m * u ^ (m - 1) / (1 - u) ^ (m + 1) := by
  rw [deriv_biofilmPhi_of_mem_Ioo hu]
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hrpow_ne : (1 - u) ^ (m - 1) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
  rw [Real.div_rpow hu.1.le hu1.le (m - 1)]
  have hadd : (1 - u) ^ (m + 1) = (1 - u) ^ (m - 1) * (1 - u) ^ 2 := by
    have h2 : m + 1 = m - 1 + (2 : ℝ) := by ring
    rw [h2, Real.rpow_add hu1, Real.rpow_two]
  rw [hadd]
  field_simp [hu1.ne', hrpow_ne]

/-- Degenerate diffusion at zero concentration: for $m > 1$, the right-hand derivative of
`biofilmPhi m` at $u = 0$ vanishes ($\Phi'(0^+) = 0$). -/
theorem deriv_biofilmPhi_zero {m : ℝ} (hm : 1 < m) :
    HasDerivWithinAt (biofilmPhi m) 0 (Ici 0) 0 := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm.ne'
  have hraw := (hasDerivAt_biofilmRaw_of_lt_one hm zero_lt_one).hasDerivWithinAt (s := Ici 0)
  have hval : m * ((0 : ℝ) / (1 - 0)) ^ (m - 1) * (1 / (1 - (0 : ℝ)) ^ 2) = 0 := by
    simp [Real.zero_rpow hm1]
  rw [hval] at hraw
  refine hraw.congr_of_eventuallyEq ?_ (by simp [Real.zero_rpow hm0.ne'])
  have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[Ici 0] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
  filter_upwards [hmem] with u hu
  exact biofilmPhi_eq_raw_of_mem_Ico hm0 hu

/-- Singular blowup at full packing density $\omega = 1$: for $m > 1$, the image of $[0, 1)$ under
`biofilmPhi m` is unbounded above. -/
theorem not_bddAbove_biofilmPhi {m : ℝ} (hm : 1 < m) :
    ¬ BddAbove (biofilmPhi m '' admissibleHalfOpen 1) := by
  rintro ⟨M, hM⟩
  set R : ℝ := max M 1 + 1
  have hR1 : 1 < R := by
    have : 1 ≤ max M 1 := le_max_right M 1
    linarith
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  set u : ℝ := R / (1 + R)
  have hu_pos : 0 < u := div_pos hR_pos (by linarith)
  have hu_lt : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hu_adm : u ∈ admissibleHalfOpen 1 := by
    rw [mem_admissibleHalfOpen_iff]
    exact ⟨hu_pos.le, by exact_mod_cast hu_lt⟩
  have hquot : u / (1 - u) = R := by
    have h1 : 1 + R ≠ 0 := by linarith
    have hsub : 1 - u = 1 / (1 + R) := by
      dsimp [u]
      field_simp [h1]
      ring
    rw [hsub]
    dsimp [u]
    field_simp [h1]
  have hval : biofilmPhi m u = R ^ m := by
    rw [biofilmPhi_of_mem_Ioo ⟨hu_pos, hu_lt⟩, hquot]
  have hge : R ≤ R ^ m := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR1.le hm.le
  have hle : biofilmPhi m u ≤ M := hM ⟨u, hu_adm, rfl⟩
  have hMR : M < R := by
    have : M ≤ max M 1 := le_max_left M 1
    linarith
  linarith

/-- Strict monotonicity of `deriv (biofilmPhi m)` on the open interval $(0, 1)$ for $m > 1$. -/
theorem strictMonoOn_deriv_biofilmPhi {m : ℝ} (hm : 1 < m) :
    StrictMonoOn (deriv (biofilmPhi m)) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  rw [deriv_biofilmPhi_of_mem_Ioo hu, deriv_biofilmPhi_of_mem_Ioo hv]
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  have hq_pos : 0 < u / (1 - u) := div_pos hu.1 hu1
  have hq_lt : u / (1 - u) < v / (1 - v) := by
    rw [div_lt_div_iff₀ hu1 hv1]
    linarith
  have hrpow_lt : (u / (1 - u)) ^ (m - 1) < (v / (1 - v)) ^ (m - 1) :=
    Real.rpow_lt_rpow hq_pos.le hq_lt hm1
  have hsq_lt : 1 / (1 - u) ^ 2 < 1 / (1 - v) ^ 2 := by
    refine one_div_lt_one_div_of_lt (sq_pos_of_pos hv1) ?_
    exact sq_lt_sq.mpr (by rw [abs_of_pos hv1, abs_of_pos hu1]; linarith)
  have hmul1 : m * (u / (1 - u)) ^ (m - 1) < m * (v / (1 - v)) ^ (m - 1) :=
    mul_lt_mul_of_pos_left hrpow_lt hm0
  exact mul_lt_mul'' hmul1 hsq_lt (by positivity) (by positivity)

/-- Continuity of `biofilmPhi m` on the half-open interval $[0, 1)$ for $m > 1$. -/
theorem continuousOn_biofilmPhi {m : ℝ} (hm : 1 < m) :
    ContinuousOn (biofilmPhi m) (Ico (0 : ℝ) 1) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hraw : ContinuousOn (fun u : ℝ ↦ (u / (1 - u)) ^ m) (Ico (0 : ℝ) 1) := by
    refine (continuousOn_id.div (continuousOn_const.sub continuousOn_id) ?_).rpow_const
      fun _ _ ↦ Or.inr hm0.le
    intro u hu
    exact sub_ne_zero.mpr hu.2.ne'
  exact hraw.congr fun u hu ↦ biofilmPhi_eq_raw_of_mem_Ico hm0 hu

/-- Convexity of `biofilmPhi m` on $[0, 1)$ for $m > 1$. -/
theorem convexOn_biofilmPhi {m : ℝ} (hm : 1 < m) :
    ConvexOn ℝ (Ico (0 : ℝ) 1) (biofilmPhi m) := by
  have hstrict : StrictMonoOn (deriv (biofilmPhi m)) (interior (Ico (0 : ℝ) 1)) := by
    rw [interior_Ico]
    exact strictMonoOn_deriv_biofilmPhi hm
  exact (hstrict.strictConvexOn_of_deriv (convex_Ico 0 1) (continuousOn_biofilmPhi hm)).convexOn

private lemma admissibleOpen_one_eq_Ioo : admissibleOpen 1 = Ioo (0 : ℝ) 1 := by
  ext u
  rw [mem_admissibleOpen_iff, mem_Ioo]
  exact and_congr_right fun _ ↦ by norm_cast

private lemma admissibleHalfOpen_one_eq_Ico : admissibleHalfOpen 1 = Ico (0 : ℝ) 1 := by
  ext u
  rw [mem_admissibleHalfOpen_iff, mem_Ico]
  exact and_congr_right fun _ ↦ by norm_cast

private lemma continuousOn_biofilmDerivFormula {m : ℝ} (hm : 1 < m) {s : Set ℝ}
    (hs : ∀ u ∈ s, u < 1) :
    ContinuousOn (fun u : ℝ ↦ m * (u / (1 - u)) ^ (m - 1) * (1 / (1 - u) ^ 2)) s := by
  have hne : ∀ u ∈ s, 1 - u ≠ 0 := fun u hu ↦ sub_ne_zero.mpr (hs u hu).ne'
  have hq : ContinuousOn (fun u : ℝ ↦ u / (1 - u)) s :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id) hne
  have h1 : ContinuousOn (fun u : ℝ ↦ (u / (1 - u)) ^ (m - 1)) s :=
    hq.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hm.le)
  have h2 : ContinuousOn (fun u : ℝ ↦ 1 / (1 - u) ^ 2) s :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun u hu ↦
      pow_ne_zero 2 (hne u hu)
  exact ContinuousOn.mul (ContinuousOn.mul continuousOn_const h1) h2

private lemma contDiffAt_biofilmDerivFormula {m u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 1 (fun v : ℝ ↦ m * (v / (1 - v)) ^ (m - 1) * (1 / (1 - v) ^ 2)) u := by
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  have hq_pos : 0 < u / (1 - u) := div_pos hu.1 (sub_pos.mpr hu.2)
  have hq_cd : ContDiffAt ℝ 1 (fun v : ℝ ↦ v / (1 - v)) u :=
    ContDiffAt.div contDiffAt_id (ContDiffAt.sub contDiffAt_const contDiffAt_id) hu1
  have h1 : ContDiffAt ℝ 1 (fun v : ℝ ↦ (v / (1 - v)) ^ (m - 1)) u :=
    ContDiffAt.comp u (Real.contDiffAt_rpow_const_of_ne (p := m - 1) hq_pos.ne') hq_cd
  have h2 : ContDiffAt ℝ 1 (fun v : ℝ ↦ 1 / (1 - v) ^ 2) u :=
    ContDiffAt.div contDiffAt_const
      ((ContDiffAt.sub contDiffAt_const contDiffAt_id).pow 2) (pow_ne_zero 2 hu1)
  exact ContDiffAt.mul (ContDiffAt.mul contDiffAt_const h1) h2

/-- For every $m > 1$, the singular biofilm nonlinearity `biofilmPhi m` satisfies all clauses of
`IsDiffusionPhi 1`. -/
theorem isDiffusionPhi_biofilmPhi {m : ℝ} (hm : 1 < m) :
    IsDiffusionPhi 1 (biofilmPhi m) where
  omega_cases := Or.inl rfl
  nonneg_on u _ := biofilmPhi_nonneg m u
  locallyLipschitz_on K hK hK_comp := by
    rw [admissibleHalfOpen_one_eq_Ico] at hK
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    · set b := sSup K
      have hb_mem : b ∈ Ico (0 : ℝ) 1 := hK (hK_comp.sSup_mem hK_ne)
      have hK_sub : K ⊆ Icc 0 b := fun u hu ↦ ⟨(hK hu).1, le_csSup hK_comp.bddAbove hu⟩
      let raw : ℝ → ℝ := fun u ↦ (u / (1 - u)) ^ m
      let raw' : ℝ → ℝ := fun u ↦ m * (u / (1 - u)) ^ (m - 1) * (1 / (1 - u) ^ 2)
      have hraw_diff : ∀ u ∈ Icc (0 : ℝ) b, HasDerivAt raw (raw' u) u := fun u hu ↦
        hasDerivAt_biofilmRaw_of_lt_one hm (hu.2.trans_lt hb_mem.2)
      have hraw'_cont : ContinuousOn raw' (Icc 0 b) :=
        continuousOn_biofilmDerivFormula hm fun _ hu ↦ hu.2.trans_lt hb_mem.2
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hraw'_cont
      set L : ℝ≥0 := Real.toNNReal (max C 0)
      have hlip_raw : LipschitzOnWith L raw (Icc 0 b) := by
        refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
          (fun u hu ↦ (hraw_diff u hu).differentiableAt) (fun u hu ↦ ?_) (convex_Icc 0 b)
        rw [← NNReal.coe_le_coe, coe_nnNorm, (hraw_diff u hu).deriv]
        exact (hC u hu).trans ((le_max_left C 0).trans_eq
          (Real.coe_toNNReal _ (le_max_right C 0)).symm)
      have hcongr : ∀ u ∈ Icc (0 : ℝ) b, biofilmPhi m u = raw u := fun u hu ↦
        biofilmPhi_eq_raw_of_mem_Ico (zero_lt_one.trans hm) ⟨hu.1, hu.2.trans_lt hb_mem.2⟩
      refine ⟨L, fun x hx y hy ↦ ?_⟩
      rw [hcongr x (hK_sub hx), hcongr y (hK_sub hy)]
      exact hlip_raw (hK_sub hx) (hK_sub hy)
  ae_differentiable_on := by
    rw [admissibleOpen_one_eq_Ioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (hasDerivAt_biofilmPhi_of_mem_Ioo hu).differentiableAt
  strictMonoOn := by
    rw [admissibleOpen_one_eq_Ioo]
    intro u hu v hv huv
    rw [biofilmPhi_of_mem_Ioo hu, biofilmPhi_of_mem_Ioo hv]
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
    have hq_lt : u / (1 - u) < v / (1 - v) := by
      rw [div_lt_div_iff₀ hu1 hv1]
      linarith
    exact Real.rpow_lt_rpow (div_nonneg hu.1.le hu1.le) hq_lt (zero_lt_one.trans hm)
  map_zero := biofilmPhi_zero m
  zero_regularity :=
    Or.inr ⟨1, one_pos, by rw [admissibleHalfOpen_one_eq_Ico], convexOn_biofilmPhi hm⟩

/-- Existence and uniqueness of the unit-slope transition concentration $u^* \in (0, 1)$ satisfying
`deriv (biofilmPhi m) uStar = 1` for every $m > 1$. -/
theorem existsUnique_uStar_biofilmPhi {m : ℝ} (hm : 1 < m) :
    ∃! uStar : ℝ, uStar ∈ Ioo (0 : ℝ) 1 ∧ deriv (biofilmPhi m) uStar = 1 := by
  let g : ℝ → ℝ := fun u ↦ m * (u / (1 - u)) ^ (m - 1) * (1 / (1 - u) ^ 2)
  have hm1_ne : m - 1 ≠ 0 := sub_ne_zero.mpr hm.ne'
  have hg_cont0 : ContinuousAt g 0 := by
    have hmem : Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds zero_lt_one
    exact (continuousOn_biofilmDerivFormula hm fun _ hu ↦ hu).continuousAt hmem
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hm1_ne]
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), g u < 1 :=
    hg_cont0.eventually (gt_mem_nhds (by rw [hg0]; exact zero_lt_one))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set u₁ : ℝ := min (δ / 2) (1 / 4)
  have hu₁_pos : 0 < u₁ := lt_min (half_pos hδ) (by norm_num)
  have hu₁_lt_half : u₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hu₁_dist : dist u₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu₁_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hgu₁ : g u₁ < 1 := hball hu₁_dist
  have hghalf : 1 < g (1 / 2) := by
    have hval : g (1 / 2) = 4 * m := by
      dsimp [g]
      have hq : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
      rw [hq, Real.one_rpow]
      ring
    linarith
  have hg_cont_Icc : ContinuousOn g (Icc u₁ (1 / 2)) :=
    continuousOn_biofilmDerivFormula hm fun _ hu ↦ hu.2.trans_lt (by norm_num)
  obtain ⟨uStar, huStar_Icc, hguStar⟩ :=
    intermediate_value_Icc hu₁_lt_half.le hg_cont_Icc ⟨hgu₁.le, hghalf.le⟩
  have huStar_Ioo : uStar ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu₁_pos.trans_le huStar_Icc.1, huStar_Icc.2.trans_lt (by norm_num)⟩
  have hderiv_uStar : deriv (biofilmPhi m) uStar = 1 := by
    rw [deriv_biofilmPhi_of_mem_Ioo huStar_Ioo]
    exact hguStar
  refine ⟨uStar, ⟨huStar_Ioo, hderiv_uStar⟩, fun v ⟨hv_Ioo, hv_deriv⟩ ↦ ?_⟩
  exact (strictMonoOn_deriv_biofilmPhi hm).injOn hv_Ioo huStar_Ioo
    (hv_deriv.trans hderiv_uStar.symm)

/-- Verification of `HasExtraRegularity 1 (biofilmPhi m) uStar` at the unit-slope transition point
$u^* \in (0, 1)$ for every $m > 1$. -/
theorem hasExtraRegularity_biofilmPhi {m uStar : ℝ} (hm : 1 < m) (huStar : uStar ∈ Ioo (0 : ℝ) 1)
    (hd : deriv (biofilmPhi m) uStar = 1) :
    HasExtraRegularity 1 (biofilmPhi m) uStar where
  uStar_mem := by
    rw [admissibleOpen_one_eq_Ioo]
    exact huStar
  differentiableOn := by
    rw [admissibleOpen_one_eq_Ioo]
    exact fun u hu ↦ (hasDerivAt_biofilmPhi_of_mem_Ioo hu).differentiableAt.differentiableWithinAt
  locallyLipschitz_deriv K hK hK_comp := by
    rw [admissibleOpen_one_eq_Ioo] at hK
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    · set a := sInf K
      set b := sSup K
      have ha_mem : a ∈ Ioo (0 : ℝ) 1 := hK (hK_comp.sInf_mem hK_ne)
      have hb_mem : b ∈ Ioo (0 : ℝ) 1 := hK (hK_comp.sSup_mem hK_ne)
      have hK_sub : K ⊆ Icc a b :=
        fun u hu ↦ ⟨csInf_le hK_comp.bddBelow hu, le_csSup hK_comp.bddAbove hu⟩
      have hIcc_sub : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
        fun u hu ↦ ⟨ha_mem.1.trans_le hu.1, hu.2.trans_lt hb_mem.2⟩
      let g : ℝ → ℝ := fun u ↦ m * (u / (1 - u)) ^ (m - 1) * (1 / (1 - u) ^ 2)
      have hg_diff : ∀ u ∈ Icc a b, DifferentiableAt ℝ g u :=
        fun u hu ↦ (contDiffAt_biofilmDerivFormula (hIcc_sub hu)).differentiableAt one_ne_zero
      have hdg_cont : ContinuousOn (deriv g) (Icc a b) := by
        have hcd_on : ContDiffOn ℝ 1 g (Ioo 0 1) :=
          fun _ hu ↦ (contDiffAt_biofilmDerivFormula hu).contDiffWithinAt
        exact (hcd_on.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hIcc_sub
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdg_cont
      set L : ℝ≥0 := Real.toNNReal (max C 0)
      have hlip_g : LipschitzOnWith L g (Icc a b) := by
        refine Convex.lipschitzOnWith_of_nnNorm_deriv_le hg_diff (fun u hu ↦ ?_) (convex_Icc a b)
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC u hu).trans ((le_max_left C 0).trans_eq
          (Real.coe_toNNReal _ (le_max_right C 0)).symm)
      refine ⟨L, fun x hx y hy ↦ ?_⟩
      rw [deriv_biofilmPhi_of_mem_Ioo (hIcc_sub (hK_sub hx)),
        deriv_biofilmPhi_of_mem_Ioo (hIcc_sub (hK_sub hy))]
      exact hlip_g (hK_sub hx) (hK_sub hy)
  deriv_le_one u hu0 hu_lt := by
    rw [← hd]
    exact ((strictMonoOn_deriv_biofilmPhi hm) ⟨hu0, hu_lt.trans huStar.2⟩ huStar hu_lt).le
  deriv_at_uStar := hd
  deriv_ge_one u hu_gt hu_lt := by
    have hu1 : u < 1 := by exact_mod_cast hu_lt
    rw [← hd]
    exact ((strictMonoOn_deriv_biofilmPhi hm) huStar ⟨huStar.1.trans hu_gt, hu1⟩ hu_gt).le

end Biofilm

/-! ### Richards Equation Van Genuchten Curves (`main.tex:2129-2162`) -/

section Richards

/-- Nondimensional van Genuchten saturation curve for capillary pressure $p$ and pore-size
distribution index $\lambda$:
$S(p) = (1 + (1 - p)^{1 / (1 - \lambda)})^{-\lambda}$ for $p < 1$, clamped to $1$ for $p \ge 1$.
-/
noncomputable def vanGenuchtenS (lam p : ℝ) : ℝ :=
  if p < 1 then (1 + (1 - p) ^ ((1 - lam)⁻¹)) ^ (-lam) else 1

theorem vanGenuchtenS_def (lam p : ℝ) :
    vanGenuchtenS lam p = if p < 1 then (1 + (1 - p) ^ ((1 - lam)⁻¹)) ^ (-lam) else 1 := by
  unfold vanGenuchtenS; rfl

/-- Nondimensional van Genuchten relative permeability curve for saturation $s$ and pore-size
distribution index $\lambda$:
$\kappa(s) = \sqrt{s} (1 - (1 - s^{1 / \lambda})^\lambda)^2$ for $s \in (0, 1)$, clamped to $1$
for $s \ge 1$ and $0$ for $s \le 0$. -/
noncomputable def vanGenuchtenKappa (lam s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then Real.sqrt s * (1 - (1 - s ^ (lam⁻¹)) ^ lam) ^ 2
  else if 1 ≤ s then 1 else 0

theorem vanGenuchtenKappa_def (lam s : ℝ) :
    vanGenuchtenKappa lam s =
      if 0 < s ∧ s < 1 then Real.sqrt s * (1 - (1 - s ^ (lam⁻¹)) ^ lam) ^ 2
      else if 1 ≤ s then 1 else 0 := by
  unfold vanGenuchtenKappa; rfl

/-- In the unsaturated regime $p < 1$ with $\lambda \in (0, 1)$, the van Genuchten saturation
$S(p)$ lies strictly in $(0, 1)$. -/
theorem vanGenuchtenS_mem_Ioo {lam p : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hp : p < 1) :
    vanGenuchtenS lam p ∈ Ioo (0 : ℝ) 1 := by
  rw [vanGenuchtenS_def, ite_eq_left hp]
  have hp1 : 0 < 1 - p := sub_pos.mpr hp
  have hrpow_pos : 0 < (1 - p) ^ ((1 - lam)⁻¹) := Real.rpow_pos_of_pos hp1 _
  have hbase_gt : 1 < 1 + (1 - p) ^ ((1 - lam)⁻¹) := by linarith
  have hbase_pos : 0 < 1 + (1 - p) ^ ((1 - lam)⁻¹) := zero_lt_one.trans hbase_gt
  refine ⟨Real.rpow_pos_of_pos hbase_pos (-lam), ?_⟩
  simpa only [Real.rpow_zero] using
    Real.rpow_lt_rpow_of_exponent_lt hbase_gt (neg_lt_zero.mpr hlam.1)

/-- Strict monotonicity of the van Genuchten saturation curve $p \mapsto S(p)$ across the entire
unsaturated-to-saturated interval $(-\infty, 1]$ for $\lambda \in (0, 1)$. -/
theorem strictMonoOn_vanGenuchtenS {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (vanGenuchtenS lam) (Iic 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_le hp₂
  rcases lt_or_eq_of_le hp₂ with hp₂_lt | rfl
  · rw [vanGenuchtenS_def, ite_eq_left hp₁_lt, vanGenuchtenS_def, ite_eq_left hp₂_lt]
    have hexp_pos : 0 < (1 - lam)⁻¹ := inv_pos.mpr (sub_pos.mpr hlam.2)
    have hsub₂_pos : 0 < 1 - p₂ := sub_pos.mpr hp₂_lt
    have hsub_lt : 1 - p₂ < 1 - p₁ := by linarith
    have hrpow_lt : (1 - p₂) ^ ((1 - lam)⁻¹) < (1 - p₁) ^ ((1 - lam)⁻¹) :=
      Real.rpow_lt_rpow hsub₂_pos.le hsub_lt hexp_pos
    have hrpow₂_pos : 0 < (1 - p₂) ^ ((1 - lam)⁻¹) := Real.rpow_pos_of_pos hsub₂_pos _
    set b₁ : ℝ := 1 + (1 - p₁) ^ ((1 - lam)⁻¹)
    set b₂ : ℝ := 1 + (1 - p₂) ^ ((1 - lam)⁻¹)
    have hb₂_pos : 0 < b₂ := by linarith
    have hb₁₂ : b₂ < b₁ := by dsimp [b₁, b₂]; linarith
    have hb₁_pos : 0 < b₁ := hb₂_pos.trans hb₁₂
    rw [Real.rpow_neg hb₁_pos.le, Real.rpow_neg hb₂_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hb₂_pos lam)
      (Real.rpow_lt_rpow hb₂_pos.le hb₁₂ hlam.1)
  · have hlt1 : vanGenuchtenS lam p₁ < 1 := (vanGenuchtenS_mem_Ioo hlam hp₁_lt).2
    have heq1 : vanGenuchtenS lam 1 = 1 := by
      rw [vanGenuchtenS_def, ite_eq_right (lt_irrefl 1)]
    linarith

/-- Global monotonicity of the van Genuchten saturation curve on $\mathbb{R}$ for
$\lambda \in (0, 1)$. -/
theorem monotone_vanGenuchtenS {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    Monotone (vanGenuchtenS lam) := by
  intro p₁ p₂ hp₁₂
  by_cases hp₂ : p₂ ≤ 1
  · exact (strictMonoOn_vanGenuchtenS hlam).monotoneOn (hp₁₂.trans hp₂) hp₂ hp₁₂
  · push Not at hp₂
    have heq₂ : vanGenuchtenS lam p₂ = 1 := by
      rw [vanGenuchtenS_def, ite_eq_right (not_lt.mpr hp₂.le)]
    rw [heq₂]
    by_cases hp₁ : p₁ < 1
    · exact (vanGenuchtenS_mem_Ioo hlam hp₁).2.le
    · rw [vanGenuchtenS_def, ite_eq_right hp₁]

/-- Pointwise nonnegativity of the van Genuchten permeability curve $\kappa(s)$ on $\mathbb{R}$. -/
theorem vanGenuchtenKappa_nonneg {lam : ℝ} (s : ℝ) :
    0 ≤ vanGenuchtenKappa lam s := by
  rw [vanGenuchtenKappa_def]
  split_ifs
  · exact mul_nonneg (Real.sqrt_nonneg s) (sq_nonneg _)
  · exact zero_le_one
  · exact le_rfl

/-- For $\lambda \in (0, 1)$ and partially saturated states $s \in (0, 1)$, the van Genuchten
relative permeability $\kappa(s)$ lies strictly in $(0, 1)$. -/
theorem vanGenuchtenKappa_mem_Ioo {lam s : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    vanGenuchtenKappa lam s ∈ Ioo (0 : ℝ) 1 := by
  rw [vanGenuchtenKappa_def, ite_eq_left ⟨hs.1, hs.2⟩]
  have hs_inv_pos : 0 < s ^ (lam⁻¹) := Real.rpow_pos_of_pos hs.1 _
  have hs_inv_lt : s ^ (lam⁻¹) < 1 := Real.rpow_lt_one hs.1.le hs.2 (inv_pos.mpr hlam.1)
  have h1_pos : 0 < 1 - s ^ (lam⁻¹) := sub_pos.mpr hs_inv_lt
  have h1_lt : 1 - s ^ (lam⁻¹) < 1 := by linarith
  have h2_pos : 0 < (1 - s ^ (lam⁻¹)) ^ lam := Real.rpow_pos_of_pos h1_pos lam
  have h2_lt : (1 - s ^ (lam⁻¹)) ^ lam < 1 := Real.rpow_lt_one h1_pos.le h1_lt hlam.1
  set t : ℝ := 1 - (1 - s ^ (lam⁻¹)) ^ lam
  have ht_pos : 0 < t := sub_pos.mpr h2_lt
  have ht_lt : t < 1 := by dsimp [t]; linarith
  have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hsq_lt : t ^ 2 < 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
  have hsqrt_lt : Real.sqrt s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hs.1.le hs.2
  exact ⟨mul_pos hsqrt_pos hsq_pos, by nlinarith⟩

end Richards

end Papers.arxiv_2508_07420
