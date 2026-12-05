module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, "Instability of the
   halocline at the North Pole", arXiv:2509.21378 (v3), https://arxiv.org/abs/2509.21378.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_21378.Layers

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kinematic and Dynamic Boundary Conditions, Interface Profiles, and Dispersion Relation

Formalizes the kinematic boundary condition (`\eqref{KBC}`, `new2.tex:166–169`), Section 2
interface/dispersion equations (`\eqref{a}`, `\eqref{condition}`–`\eqref{dispersionC}`,
`new2.tex:273–316`), and `\eqref{m2}` (`new2.tex:716`) of Christian Puntini, *"Instability of the
halocline at the North Pole"* (`arXiv:2509.21378v3`).

## Main declarations
* `HaloclineWaveParams.halocline_kinematicBC`, `HaloclineWaveParams.upper_kinematicBC` —
  Eulerian–Lagrangian kinematic boundary condition $W = \eta_t + U \eta_x + V \eta_y$ along
  material interfaces $s = s_*(r)$ (`\eqref{KBC}`, `new2.tex:166–169`).
* `HaloclineWaveParams.dynamicBC_upper_iff`, `HaloclineWaveParams.upperSurface`,
  `HaloclineWaveParams.existsUnique_upperSurface`, `HaloclineWaveParams.hasDerivAt_upperSurface`,
  `HaloclineWaveParams.deriv_upperSurface_pos_iff_c₀_neg` — dynamic boundary condition across
  $\eta_1$, existence/uniqueness of $\mathrm{s}_+(r)$, and slope formula (`\eqref{a}`,
  `\eqref{dynamic1}`, `\eqref{derivative 1}`, `new2.tex:273–286, 314`).
* `HaloclineWaveParams.dynamicBC_lower_iff`, `HaloclineWaveParams.lowerSurface`,
  `HaloclineWaveParams.existsUnique_lowerSurface` — dynamic boundary condition across $\eta_2$
  and existence/uniqueness of $\mathrm{s}_-$ on the non-degenerate domain (`\eqref{a}`,
  `new2.tex:280–285`).
* `HaloclineWaveParams.phaseSpeed_sign_condition`, `HaloclineWaveParams.c_sq_gt_f_sq_div_k_sq`,
  `HaloclineWaveParams.SatisfiesDispersion`, `HaloclineWaveParams.satisfiesDispersion_iff_v3`,
  `HaloclineWaveParams.reducedGravity_eq_of_satisfiesDispersion`,
  `HaloclineWaveParams.dispersion_relation_sq`, `HaloclineWaveParams.dispersion_relation_neg`,
  `HaloclineWaveParams.dispersion_ratio_eq`, `HaloclineWaveParams.dispersion_ratio_gt_40_arctic`,
  `HaloclineWaveParams.nearInertial_period_sq`,
  `HaloclineWaveParams.mkDispersionParams` — sign condition $\csf < 0 \iff \csf_0 < 0$,
  super-inertial bound $\csf^2 > f^2 / k^2$, exact nonlinear dispersion relation, Arctic ratio
  bound, and near-inertial period estimate (`\eqref{condition}`–`\eqref{dispersionC}`,
  `new2.tex:288–311`; `\eqref{m2}`, `new2.tex:716`).

## Source correspondence
* `new2.tex` (`arXiv:2509.21378v3`), Section 2 & Section 4:
  - `\eqref{KBC}` (`new2.tex:166–169`): `halocline_kinematicBC`, `upper_kinematicBC`.
  - `\eqref{a}`, `\eqref{dynamic1}` (`new2.tex:273–286`): `dynamicBC_upper_iff`,
    `existsUnique_upperSurface`, `upperSurface`, `dynamicBC_lower_iff`,
    `existsUnique_lowerSurface`, `lowerSurface`, `satisfiesDispersion_iff_v3`.
  - `\eqref{derivative 1}` (`new2.tex:314`): `hasDerivAt_upperSurface`,
    `deriv_upperSurface_pos_iff_c₀_neg`.
  - `\eqref{condition}`–`\eqref{dispersionC}` (`new2.tex:288–311`):
    `phaseSpeed_sign_condition`, `phaseSpeed_neg_iff_c₀_neg`, `c_sq_gt_f_sq_div_k_sq`,
    `SatisfiesDispersion`, `reducedGravity_eq_of_satisfiesDispersion`, `dispersion_relation_sq`,
    `dispersion_relation_neg`, `dispersion_ratio_eq`, `dispersion_ratio_gt_40_arctic`,
    `nearInertial_period_sq`.
  - `\eqref{m2}` (`new2.tex:716`): `m_sq_of_satisfiesDispersion`.

## Source notes
None in the statements formalized in this file.
-/

public noncomputable section
namespace Papers.arxiv_2509_21378
namespace HaloclineWaveParams

/-! ### 1. Kinematic boundary condition along material interfaces (`\eqref{KBC}`) -/

private lemma kinematicBC_of_map {X : ℝ → ℝ} {Y : ℝ → ℝ} {Z : ℝ → ℝ}
    {U V W t : ℝ} (hX : HasDerivAt X U t) (hY : HasDerivAt Y V t) (hZ : HasDerivAt Z W t)
    {η : ℝ × ℝ × ℝ → ℝ} (hη : DifferentiableAt ℝ η (X t, Y t, t))
    (hsurf : ∀ t', Z t' = η (X t', Y t', t')) :
    W = deriv (fun t' ↦ η (X t, Y t, t')) t +
      U * deriv (fun x' ↦ η (x', Y t, t)) (X t) +
      V * deriv (fun y' ↦ η (X t, y', t)) (Y t) := by
  let L := fderiv ℝ η (X t, Y t, t)
  have hf : HasFDerivAt η L (X t, Y t, t) := hη.hasFDerivAt
  have hpath : HasDerivAt (fun t' ↦ (X t', (Y t', t'))) (U, (V, (1 : ℝ))) t :=
    HasFDerivAtFilter.prodMk hX (HasFDerivAtFilter.prodMk hY (hasDerivAt_id t))
  have hcomp : HasDerivAt (fun t' ↦ η (X t', Y t', t')) (L (U, (V, (1 : ℝ)))) t :=
    hf.comp_hasDerivAt t hpath
  have hfn : (fun t' ↦ η (X t', Y t', t')) = Z := by ext t'; exact (hsurf t').symm
  rw [hfn] at hcomp
  have hW : W = L (U, (V, (1 : ℝ))) := hZ.unique hcomp
  have hx0 : HasDerivAt (fun x' ↦ η (x', Y t, t)) (L ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))) (X t) :=
    hf.comp_hasDerivAt (X t)
      (HasFDerivAtFilter.prodMk (hasDerivAt_id (X t))
        (HasFDerivAtFilter.prodMk (hasDerivAt_const (X t) (Y t)) (hasDerivAt_const (X t) t)))
  have hy0 : HasDerivAt (fun y' ↦ η (X t, y', t)) (L ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))) (Y t) :=
    hf.comp_hasDerivAt (Y t)
      (HasFDerivAtFilter.prodMk (hasDerivAt_const (Y t) (X t))
        (HasFDerivAtFilter.prodMk (hasDerivAt_id (Y t)) (hasDerivAt_const (Y t) t)))
  have ht0 : HasDerivAt (fun t' ↦ η (X t, Y t, t')) (L ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) t :=
    hf.comp_hasDerivAt t
      (HasFDerivAtFilter.prodMk (hasDerivAt_const t (X t))
        (HasFDerivAtFilter.prodMk (hasDerivAt_const t (Y t)) (hasDerivAt_id t)))
  rw [hW, hx0.deriv, hy0.deriv, ht0.deriv]
  have hvec : (U, (V, (1 : ℝ))) =
      (1 : ℝ) • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) +
      (U • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + V • ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))) := by
    ext <;> simp
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul, one_mul]
  ring

/-- In the halocline layer $\mathscr{H}(t)$, particles on a material surface $s = s_*(r)$
satisfy the Eulerian kinematic boundary condition $W = \eta_t + U\eta_x + V\eta_y$ whenever
$z = \eta(x, y, t)$ represents the surface locally. -/
theorem halocline_kinematicBC (p : HaloclineWaveParams) (s_star : ℝ → ℝ) (q r t : ℝ)
    (η : ℝ × ℝ × ℝ → ℝ)
    (hη : DifferentiableAt ℝ η
      (p.haloclineMap q r (s_star r) t 0, p.haloclineMap q r (s_star r) t 1, t))
    (hsurf : ∀ t', p.haloclineMap q r (s_star r) t' 2 =
      η (p.haloclineMap q r (s_star r) t' 0, p.haloclineMap q r (s_star r) t' 1, t')) :
    p.haloclineVelocity q (s_star r) t 2 =
      deriv (fun t' ↦ η (p.haloclineMap q r (s_star r) t 0,
        p.haloclineMap q r (s_star r) t 1, t')) t +
      p.haloclineVelocity q (s_star r) t 0 *
        deriv (fun x' ↦ η (x', p.haloclineMap q r (s_star r) t 1, t))
          (p.haloclineMap q r (s_star r) t 0) +
      p.haloclineVelocity q (s_star r) t 1 *
        deriv (fun y' ↦ η (p.haloclineMap q r (s_star r) t 0, y', t))
          (p.haloclineMap q r (s_star r) t 1) :=
  kinematicBC_of_map
    (p.hasDerivAt_haloclineMap_t q r (s_star r) t 0)
    (p.hasDerivAt_haloclineMap_t q r (s_star r) t 1)
    (p.hasDerivAt_haloclineMap_t q r (s_star r) t 2)
    hη hsurf

/-- In the upper layer $\mathscr{M}(t)$, particles on a material surface $s = s_*(r)$
satisfy the Eulerian kinematic boundary condition $W = \eta_t + U\eta_x + V\eta_y$. -/
theorem upper_kinematicBC (p : HaloclineWaveParams) (s_star : ℝ → ℝ) (q r t : ℝ)
    (η : ℝ × ℝ × ℝ → ℝ)
    (hη : DifferentiableAt ℝ η
      (p.upperMap q r (s_star r) t 0, p.upperMap q r (s_star r) t 1, t))
    (hsurf : ∀ t', p.upperMap q r (s_star r) t' 2 =
      η (p.upperMap q r (s_star r) t' 0, p.upperMap q r (s_star r) t' 1, t')) :
    p.upperVelocity q (s_star r) t 2 =
      deriv (fun t' ↦ η (p.upperMap q r (s_star r) t 0,
        p.upperMap q r (s_star r) t 1, t')) t +
      p.upperVelocity q (s_star r) t 0 *
        deriv (fun x' ↦ η (x', p.upperMap q r (s_star r) t 1, t))
          (p.upperMap q r (s_star r) t 0) +
      p.upperVelocity q (s_star r) t 1 *
        deriv (fun y' ↦ η (p.upperMap q r (s_star r) t 0, y', t))
          (p.upperMap q r (s_star r) t 1) :=
  kinematicBC_of_map
    (p.hasDerivAt_upperMap_t q r (s_star r) t 0)
    (p.hasDerivAt_upperMap_t q r (s_star r) t 1)
    (p.hasDerivAt_upperMap_t q r (s_star r) t 2)
    hη hsurf

/-- At fixed $(q, r, s, t)$, `upperMap` differs from `haloclineMap` only by the uniform
horizontal drift $-\csf_0 t$ in the $x$-coordinate. -/
theorem upperMap_eq_haloclineMap_shift (p : HaloclineWaveParams) (q r s t : ℝ) (i : Fin 3) :
    p.upperMap q r s t i = p.haloclineMap q r s t i - if i = 0 then p.c₀ * t else 0 := by
  fin_cases i <;> simp

/-! ### 2. Dynamic boundary condition at upper surface $\eta_1$ (`\eqref{a}`, `\eqref{dynamic1}`) -/

private lemma b_mul_k (p : HaloclineWaveParams) : p.b * p.k = p.m * p.a := by
  rw [b_def]; exact div_mul_cancel₀ _ (ne_of_gt p.hk)

private lemma d_mul_k_sq_mul_c (p : HaloclineWaveParams) :
    p.d * p.k ^ 2 * p.c = -p.f * p.m * p.a := by
  rw [d_def]
  have hne : p.k ^ 2 * p.c ≠ 0 := mul_ne_zero (pow_ne_zero 2 (ne_of_gt p.hk)) p.hc
  calc -p.f * p.m * p.a / (p.k ^ 2 * p.c) * p.k ^ 2 * p.c
      = (-p.f * p.m * p.a / (p.k ^ 2 * p.c)) * (p.k ^ 2 * p.c) := by ring
    _ = -p.f * p.m * p.a := div_mul_cancel₀ _ hne

/-- Quadratic amplitude identity $b^2 k^2 \csf^2 + f b d k \csf = k^2 \csf^2 a^2$. -/
theorem quad_amp_identity (p : HaloclineWaveParams) :
    p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c = p.k ^ 2 * p.c ^ 2 * p.a ^ 2 := by
  have hk2 : p.k ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt p.hk)
  apply mul_right_cancel₀ hk2
  have hb := p.b_mul_k
  have hd := p.d_mul_k_sq_mul_c
  have hm := p.m_sq_mul_sub_f_sq
  have h1 : (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) * p.k ^ 2 =
      (p.b * p.k) ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * (p.b * p.k) * (p.d * p.k ^ 2 * p.c) := by ring
  rw [h1, hb, hd]
  linear_combination p.a ^ 2 * hm

/-- Implicit function defining the upper halocline surface $s = \mathrm{s}_+(r)$. -/
def upperSurfaceFunc (p : HaloclineWaveParams) (r s : ℝ) : ℝ :=
  ((p.ρ₁ - p.ρ₀) / 2) * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) -
    (p.ρ₁ - p.ρ₀) * p.g * s - p.ρ₀ * p.f * p.c₀ * r

lemma upperSurfaceFunc_def (p : HaloclineWaveParams) (r s : ℝ) :
    p.upperSurfaceFunc r s =
      ((p.ρ₁ - p.ρ₀) / 2) * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) -
        (p.ρ₁ - p.ρ₀) * p.g * s - p.ρ₀ * p.f * p.c₀ * r := by rfl

/-- Continuity of pressure across the upper interface $\eta_1$ ($s = \mathrm{s}_+(r)$) for all
$(q, t)$ holds if and only if the mean pressure difference and oscillatory dispersion condition
hold. -/
theorem dynamicBC_upper_iff (p : HaloclineWaveParams) (P₀ P₁ r s : ℝ) :
    (∀ q t, p.upperPressure P₀ q r s t = p.haloclinePressure P₁ q s t) ↔
      P₀ - P₁ = p.upperSurfaceFunc r s ∧
        p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) =
          p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) := by
  have hq := p.quad_amp_identity
  have hdiff : ∀ q t, p.upperPressure P₀ q r s t - p.haloclinePressure P₁ q s t =
      (P₀ - P₁ - p.upperSurfaceFunc r s) +
      (p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) -
       p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a)) *
      Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
    intro q t
    rw [upperPressure_def, haloclinePressure_def, upperSurfaceFunc_def]
    linear_combination ((p.ρ₀ - p.ρ₁) / 2) * Real.exp (-2 * p.m * s) * hq
  constructor
  · intro hall
    have hk : p.k ≠ 0 := ne_of_gt p.hk
    have h0 := sub_eq_zero.mpr (hall 0 0)
    have h1 := sub_eq_zero.mpr (hall (Real.pi / (2 * p.k)) 0)
    rw [hdiff] at h0 h1
    have hp0 : p.phase 0 0 = 0 := by rw [phase_def]; ring
    have hp1 : p.phase (Real.pi / (2 * p.k)) 0 = Real.pi / 2 := by
      rw [phase_def]
      calc p.k * (Real.pi / (2 * p.k) - p.c * 0) = (Real.pi / 2) / p.k * p.k := by ring
        _ = Real.pi / 2 := div_mul_cancel₀ _ hk
    rw [hp0, Real.cos_zero, mul_one] at h0
    rw [hp1, Real.cos_pi_div_two, mul_zero, add_zero] at h1
    have hconst : P₀ - P₁ = p.upperSurfaceFunc r s := sub_eq_zero.mp h1
    rw [h1, zero_add] at h0
    have hexp : Real.exp (-p.m * s) ≠ 0 := Real.exp_ne_zero _
    have hosc : p.ρ₀ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - p.d * p.f * p.c₀) -
        p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hexp
    exact ⟨hconst, (sub_eq_zero.mp hosc).symm⟩
  · rintro ⟨h1, h2⟩ q t
    apply sub_eq_zero.mp
    rw [hdiff, h1, h2, sub_self, sub_self, zero_mul, zero_mul, add_zero]

/-- Derivative of `upperSurfaceFunc r` with respect to $s$. -/
theorem hasDerivAt_upperSurfaceFunc_s (p : HaloclineWaveParams) (r s : ℝ) :
    HasDerivAt (p.upperSurfaceFunc r)
      (-(p.ρ₁ - p.ρ₀) * (p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) + p.g))
      s := by
  have hfn : p.upperSurfaceFunc r = fun s' ↦
      ((p.ρ₁ - p.ρ₀) / 2) * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s') -
        (p.ρ₁ - p.ρ₀) * p.g * s' - p.ρ₀ * p.f * p.c₀ * r := by
    ext s'; exact p.upperSurfaceFunc_def r s'
  rw [hfn]
  have he := hasDerivAt_exp_neg_two_m p.m s
  have h1 := he.const_mul (((p.ρ₁ - p.ρ₀) / 2) * p.k ^ 2 * p.c ^ 2 * p.a ^ 2)
  have h2 : HasDerivAt (fun s' ↦ (p.ρ₁ - p.ρ₀) * p.g * s') ((p.ρ₁ - p.ρ₀) * p.g) s := by
    simpa using (hasDerivAt_id s).const_mul ((p.ρ₁ - p.ρ₀) * p.g)
  exact ((h1.sub h2).sub_const (p.ρ₀ * p.f * p.c₀ * r)).congr_deriv (by ring)

/-- `upperSurfaceFunc r` is strictly decreasing in $s$ since $\rho_1 > \rho_0$ and $g, m > 0$. -/
theorem upperSurfaceFunc_strictAnti (p : HaloclineWaveParams) (r : ℝ) :
    StrictAnti (p.upperSurfaceFunc r) := by
  refine strictAnti_of_deriv_neg fun s ↦ ?_
  rw [(p.hasDerivAt_upperSurfaceFunc_s r s).deriv]
  have hρ : 0 < p.ρ₁ - p.ρ₀ := sub_pos.mpr p.hρ₀₁
  have hcsq : 0 ≤ p.c ^ 2 := sq_nonneg p.c
  have hpos : 0 < p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) + p.g := by
    have h1 : 0 ≤ p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
      positivity [p.hm, p.hk, p.ha]
    linarith [p.hg]
  nlinarith

/-- Unconditional existence and uniqueness of the upper surface label $s = \mathrm{s}_+(r)$
solving $P_0 - P_1 = \mathrm{upperSurfaceFunc}(r, s)$ for arbitrary $P_0, P_1, r \in \mathbb{R}$. -/
theorem existsUnique_upperSurface (p : HaloclineWaveParams) (P₀ P₁ r : ℝ) :
    ∃! s : ℝ, P₀ - P₁ = p.upperSurfaceFunc r s := by
  set y := P₀ - P₁
  set α := (p.ρ₁ - p.ρ₀) * p.g
  set β := ((p.ρ₁ - p.ρ₀) / 2) * p.k ^ 2 * p.c ^ 2 * p.a ^ 2
  set γ := p.ρ₀ * p.f * p.c₀ * r
  have hα : 0 < α := mul_pos (sub_pos.mpr p.hρ₀₁) p.hg
  have hcsq : 0 ≤ p.c ^ 2 := sq_nonneg p.c
  have hβ : 0 ≤ β := by
    have : 0 < p.ρ₁ - p.ρ₀ := sub_pos.mpr p.hρ₀₁
    positivity [p.hk, p.ha]
  set s_lo := min 0 ((-y - γ) / α)
  set s_hi := max 0 ((β - γ - y) / α)
  have hle : s_lo ≤ s_hi := le_trans (min_le_left _ _) (le_max_left _ _)
  have hcont : ContinuousOn (p.upperSurfaceFunc r) (Set.Icc s_lo s_hi) :=
    (fun s _ ↦ (p.hasDerivAt_upperSurfaceFunc_s r s).continuousAt.continuousWithinAt)
  have h_upper : y ≤ p.upperSurfaceFunc r s_lo := by
    rw [upperSurfaceFunc_def]
    have hexp : 0 < Real.exp (-2 * p.m * s_lo) := Real.exp_pos _
    have hs1 : s_lo ≤ (-y - γ) / α := min_le_right _ _
    have hs2 : α * s_lo ≤ -y - γ := (le_div_iff₀' hα).mp hs1
    change y ≤ β * Real.exp (-2 * p.m * s_lo) - α * s_lo - γ
    nlinarith
  have h_lower : p.upperSurfaceFunc r s_hi ≤ y := by
    rw [upperSurfaceFunc_def]
    have hs0 : 0 ≤ s_hi := le_max_left _ _
    have hexp1 : Real.exp (-2 * p.m * s_hi) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [p.hm]
    have hs1 : (β - γ - y) / α ≤ s_hi := le_max_right _ _
    have hs2 : β - γ - y ≤ α * s_hi := (div_le_iff₀' hα).mp hs1
    change β * Real.exp (-2 * p.m * s_hi) - α * s_hi - γ ≤ y
    nlinarith
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hle hcont ⟨h_lower, h_upper⟩
  refine ⟨s, hs.symm, fun s' hs' ↦ (p.upperSurfaceFunc_strictAnti r).injective ?_⟩
  have hs'' : p.upperSurfaceFunc r s' = y := hs'.symm
  exact hs''.trans hs.symm

/-- Unique solution $s = \mathrm{s}_+(r)$ of the upper dynamic boundary condition. -/
def upperSurface (p : HaloclineWaveParams) (P₀ P₁ r : ℝ) : ℝ :=
  Classical.choose (p.existsUnique_upperSurface P₀ P₁ r).exists

theorem upperSurface_spec (p : HaloclineWaveParams) (P₀ P₁ r : ℝ) :
    P₀ - P₁ = p.upperSurfaceFunc r (p.upperSurface P₀ P₁ r) :=
  Classical.choose_spec (p.existsUnique_upperSurface P₀ P₁ r).exists

theorem upperSurface_unique (p : HaloclineWaveParams) (P₀ P₁ r s : ℝ)
    (hs : P₀ - P₁ = p.upperSurfaceFunc r s) :
    s = p.upperSurface P₀ P₁ r :=
  (p.existsUnique_upperSurface P₀ P₁ r).unique hs (p.upperSurface_spec P₀ P₁ r)

/-! ### 3. Dynamic boundary condition at halocline base $\eta_2$ (`\eqref{a}`,
  `new2.tex:280–285`) -/

/-- Implicit function defining the lower halocline base $s = \mathrm{s}_-$. -/
def lowerSurfaceFunc (p : HaloclineWaveParams) (s : ℝ) : ℝ :=
  (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) *
    Real.exp (-2 * p.m * s) + (p.ρ₂ - p.ρ₁) * p.g * s - p.ρ₂ * p.g * p.d₀

lemma lowerSurfaceFunc_def (p : HaloclineWaveParams) (s : ℝ) :
    p.lowerSurfaceFunc s =
      (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) *
        Real.exp (-2 * p.m * s) + (p.ρ₂ - p.ρ₁) * p.g * s - p.ρ₂ * p.g * p.d₀ := by rfl

/-- Continuity of pressure across the lower interface $\eta_2$ ($s = \mathrm{s}_-$) for all
$(q, t)$ holds if and only if the mean pressure difference and oscillatory dispersion condition
hold. -/
theorem dynamicBC_lower_iff (p : HaloclineWaveParams) (P₁ P₂ r s : ℝ) :
    (∀ q t, p.haloclinePressure P₁ q s t = p.deepPressure P₂ (p.haloclineMap q r s t 2)) ↔
      P₂ - P₁ = p.lowerSurfaceFunc s ∧
        p.b * p.k * p.c ^ 2 = (p.ρ₂ / p.ρ₁) * p.g * p.a - p.g * p.a - p.d * p.f * p.c := by
  have hρ₁ : p.ρ₁ ≠ 0 := ne_of_gt p.hρ₁
  have hdiff : ∀ q t, p.haloclinePressure P₁ q s t -
      p.deepPressure P₂ (p.haloclineMap q r s t 2) =
      (p.lowerSurfaceFunc s - (P₂ - P₁)) +
      p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a - (p.ρ₂ / p.ρ₁) * p.g * p.a) *
      Real.exp (-p.m * s) * Real.cos (p.phase q t) := by
    intro q t
    rw [haloclinePressure_def, deepPressure_def, haloclineMap_two, lowerSurfaceFunc_def]
    have hρ2 : p.ρ₁ * (p.ρ₂ / p.ρ₁) = p.ρ₂ := mul_div_cancel₀ _ hρ₁
    calc P₁ - p.ρ₁ * p.g * s +
          p.ρ₁ / 2 * (p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c) *
            Real.exp (-2 * p.m * s) +
          p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) *
            Real.exp (-p.m * s) * Real.cos (p.phase q t) -
          (P₂ - p.ρ₂ * p.g * (-p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t)))
        = (1 / 2 * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) *
            Real.exp (-2 * p.m * s) + (p.ρ₂ - p.ρ₁) * p.g * s - p.ρ₂ * p.g * p.d₀ -
            (P₂ - P₁)) +
          (p.ρ₁ * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) -
            (p.ρ₁ * (p.ρ₂ / p.ρ₁)) * p.g * p.a) *
            Real.exp (-p.m * s) * Real.cos (p.phase q t) := by rw [hρ2]; ring
      _ = _ := by ring
  constructor
  · intro hall
    have hk : p.k ≠ 0 := ne_of_gt p.hk
    have h0 := sub_eq_zero.mpr (hall 0 0)
    have h1 := sub_eq_zero.mpr (hall (Real.pi / (2 * p.k)) 0)
    rw [hdiff] at h0 h1
    have hp0 : p.phase 0 0 = 0 := by rw [phase_def]; ring
    have hp1 : p.phase (Real.pi / (2 * p.k)) 0 = Real.pi / 2 := by
      rw [phase_def]
      calc p.k * (Real.pi / (2 * p.k) - p.c * 0) = (Real.pi / 2) / p.k * p.k := by ring
        _ = Real.pi / 2 := div_mul_cancel₀ _ hk
    rw [hp0, Real.cos_zero, mul_one] at h0
    rw [hp1, Real.cos_pi_div_two, mul_zero, add_zero] at h1
    have hconst : P₂ - P₁ = p.lowerSurfaceFunc s := (sub_eq_zero.mp h1).symm
    rw [h1, zero_add] at h0
    have hexp : Real.exp (-p.m * s) ≠ 0 := Real.exp_ne_zero _
    have hosc : p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a -
        (p.ρ₂ / p.ρ₁) * p.g * p.a = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hexp)).resolve_left hρ₁
    refine ⟨hconst, ?_⟩
    linarith
  · rintro ⟨h1, h2⟩ q t
    apply sub_eq_zero.mp
    rw [hdiff, h1, sub_self, zero_add]
    have h3 : p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a -
        (p.ρ₂ / p.ρ₁) * p.g * p.a = 0 := by linarith
    rw [h3, mul_zero, zero_mul, zero_mul]

/-- Critical depth threshold $s_{\mathrm{crit}} = \frac{\ln(ma)}{m}$ where $\Delta(s) = 0$. -/
def criticalDepth (p : HaloclineWaveParams) : ℝ :=
  Real.log (p.m * p.a) / p.m

lemma criticalDepth_def (p : HaloclineWaveParams) :
    p.criticalDepth = Real.log (p.m * p.a) / p.m := by rfl

/-- Non-degeneracy $\Delta(s) > 0$ is equivalent to $s > s_{\mathrm{crit}}$. -/
theorem isNondegenerate_iff_criticalDepth_lt (p : HaloclineWaveParams) (s : ℝ) :
    p.IsNondegenerate s ↔ p.criticalDepth < s := by
  rw [isNondegenerate_iff_steepness_lt_one, criticalDepth_def]
  have hm : 0 < p.m := p.hm
  have ha : 0 < p.a := p.ha
  have hma : 0 < p.m * p.a := mul_pos hm ha
  have hexp_pos : 0 < Real.exp (p.m * s) := Real.exp_pos _
  have hprod : Real.exp (-p.m * s) * Real.exp (p.m * s) = 1 := by
    rw [← Real.exp_add]; simp
  have hlhs : p.m * p.a * Real.exp (-p.m * s) < 1 ↔ p.m * p.a < Real.exp (p.m * s) := by
    constructor
    · intro h
      have := mul_lt_mul_of_pos_right h hexp_pos
      calc p.m * p.a
          = p.m * p.a * (Real.exp (-p.m * s) * Real.exp (p.m * s)) := by rw [hprod, mul_one]
        _ = (p.m * p.a * Real.exp (-p.m * s)) * Real.exp (p.m * s) := by ring
        _ < 1 * Real.exp (p.m * s) := this
        _ = Real.exp (p.m * s) := one_mul _
    · intro h
      have := mul_lt_mul_of_pos_right h (Real.exp_pos (-p.m * s))
      calc p.m * p.a * Real.exp (-p.m * s) < Real.exp (p.m * s) * Real.exp (-p.m * s) := this
        _ = Real.exp (-p.m * s) * Real.exp (p.m * s) := by ring
        _ = 1 := hprod
  rw [hlhs, div_lt_iff₀ hm, mul_comm s p.m, Real.log_lt_iff_lt_exp hma]

private lemma linear_amp_div_m (p : HaloclineWaveParams) :
    p.b * p.k * p.c ^ 2 + p.d * p.f * p.c = p.k ^ 2 * p.c ^ 2 * p.a / p.m := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hk) hm)
  have hb := p.b_mul_k
  have hd := p.d_mul_k_sq_mul_c
  have hmsq := p.m_sq_mul_sub_f_sq
  have hlhs : (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c) * (p.k ^ 2 * p.m) =
      (p.b * p.k) * p.k ^ 2 * p.c ^ 2 * p.m + (p.d * p.k ^ 2 * p.c) * p.f * p.m := by ring
  have hrhs : (p.k ^ 2 * p.c ^ 2 * p.a / p.m) * (p.k ^ 2 * p.m) =
      p.a * (p.k ^ 4 * p.c ^ 2) := by
    calc (p.k ^ 2 * p.c ^ 2 * p.a / p.m) * (p.k ^ 2 * p.m)
        = (p.k ^ 2 * p.c ^ 2 * p.a / p.m * p.m) * p.k ^ 2 := by ring
      _ = (p.k ^ 2 * p.c ^ 2 * p.a) * p.k ^ 2 := by rw [div_mul_cancel₀ _ hm]
      _ = p.a * (p.k ^ 4 * p.c ^ 2) := by ring
  rw [hlhs, hb, hd, hrhs]
  linear_combination p.a * hmsq

private lemma rho_sub_mul_g_eq (p : HaloclineWaveParams)
    (hdisp₂ : p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a) :
    (p.ρ₂ - p.ρ₁) * p.g = p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m := by
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have ha : p.a ≠ 0 := ne_of_gt p.ha
  have hρ₁ : p.ρ₁ ≠ 0 := ne_of_gt p.hρ₁
  have h1 := p.linear_amp_div_m
  have h3 : p.b * p.k * p.c ^ 2 + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a - p.g * p.a := by
    linarith
  rw [h1] at h3
  apply mul_right_cancel₀ (mul_ne_zero ha hm)
  have hmul : ((p.ρ₂ / p.ρ₁) * p.g * p.a - p.g * p.a) * p.ρ₁ = (p.ρ₂ - p.ρ₁) * p.g * p.a := by
    calc ((p.ρ₂ / p.ρ₁) * p.g * p.a - p.g * p.a) * p.ρ₁
        = ((p.ρ₂ / p.ρ₁) * p.ρ₁) * p.g * p.a - p.ρ₁ * p.g * p.a := by ring
      _ = (p.ρ₂ - p.ρ₁) * p.g * p.a := by rw [div_mul_cancel₀ _ hρ₁]; ring
  calc (p.ρ₂ - p.ρ₁) * p.g * (p.a * p.m)
      = (((p.ρ₂ / p.ρ₁) * p.g * p.a - p.g * p.a) * p.ρ₁) * p.m := by rw [hmul]; ring
    _ = ((p.ρ₂ / p.ρ₁) * p.g * p.a - p.g * p.a) * (p.ρ₁ * p.m) := by ring
    _ = (p.k ^ 2 * p.c ^ 2 * p.a / p.m) * (p.ρ₁ * p.m) := by rw [h3]
    _ = (p.k ^ 2 * p.c ^ 2 * p.a / p.m * p.m) * p.ρ₁ := by ring
    _ = (p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m * p.m) * p.a := by
        rw [div_mul_cancel₀ _ hm, div_mul_cancel₀ _ hm]; ring
    _ = p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m * (p.a * p.m) := by ring

/-- Under the lower oscillatory dispersion equation, the derivative of `lowerSurfaceFunc`
is $\frac{\rho_1 k^2 \csf^2}{m} \Delta(s)$. -/
theorem hasDerivAt_lowerSurfaceFunc (p : HaloclineWaveParams)
    (hdisp₂ : p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a)
    (s : ℝ) :
    HasDerivAt p.lowerSurfaceFunc ((p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m) * p.jacobianDet s) s := by
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have h2 := p.rho_sub_mul_g_eq hdisp₂
  have hq : p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) = p.k ^ 2 * p.c ^ 2 * p.a ^ 2 := by
    have := p.quad_amp_identity
    linarith [show p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) =
      p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c by ring]
  have hfn : p.lowerSurfaceFunc = fun s' ↦
      (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) *
        Real.exp (-2 * p.m * s') + (p.ρ₂ - p.ρ₁) * p.g * s' - p.ρ₂ * p.g * p.d₀ := by
    ext s'; exact p.lowerSurfaceFunc_def s'
  rw [hfn]
  have he := hasDerivAt_exp_neg_two_m p.m s
  have hd1 := he.const_mul
    ((1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f))
  have hd2 : HasDerivAt (fun s' ↦ (p.ρ₂ - p.ρ₁) * p.g * s') ((p.ρ₂ - p.ρ₁) * p.g) s := by
    simpa using (hasDerivAt_id s).const_mul ((p.ρ₂ - p.ρ₁) * p.g)
  refine ((hd1.add hd2).sub_const (p.ρ₂ * p.g * p.d₀)).congr_deriv ?_
  rw [jacobianDet_def, h2]
  have hq' : (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) =
      (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) := by
    calc (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f)
        = (1 / 2) * p.ρ₁ * (p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f)) := by ring
      _ = (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) := by rw [hq]
  rw [hq']
  apply mul_right_cancel₀ hm
  have hmul : (p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m) * p.m = p.ρ₁ * p.k ^ 2 * p.c ^ 2 :=
    div_mul_cancel₀ _ hm
  calc (1 / 2 * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) * (-2 * p.m * Real.exp (-2 * p.m * s)) +
        p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m) * p.m
      = -p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) * (p.ρ₁ * p.k ^ 2 * p.c ^ 2) +
          (p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m) * p.m := by ring
    _ = (p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m * p.m) *
          (1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) := by rw [hmul]; ring
    _ = p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m *
          (1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s)) * p.m := by ring

/-- Under the lower oscillatory dispersion equation, `lowerSurfaceFunc` is strictly increasing on
the non-degenerate domain $\{s \mid \Delta(s) > 0\}$. -/
theorem lowerSurfaceFunc_strictMonoOn (p : HaloclineWaveParams)
    (hdisp₂ : p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a) :
    StrictMonoOn p.lowerSurfaceFunc {s : ℝ | p.IsNondegenerate s} := by
  have hset : {s : ℝ | p.IsNondegenerate s} = Set.Ioi p.criticalDepth := by
    ext s; exact p.isNondegenerate_iff_criticalDepth_lt s
  rw [hset]
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun s _ ↦ (p.hasDerivAt_lowerSurfaceFunc hdisp₂ s).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Ioi, Set.mem_Ioi, ← p.isNondegenerate_iff_criticalDepth_lt,
    isNondegenerate_iff] at hs
  rw [(p.hasDerivAt_lowerSurfaceFunc hdisp₂ s).deriv]
  have hcsq : 0 < p.c ^ 2 := sq_pos_of_ne_zero p.hc
  have hpos : 0 < p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m := by
    have : 0 < p.ρ₁ := p.hρ₁
    positivity [p.hk, p.hm]
  exact mul_pos hpos hs

/-- Under the lower oscillatory dispersion equation, for every
$P_2 - P_1 > \mathrm{lowerSurfaceFunc}(s_{\mathrm{crit}})$, there exists a unique non-degenerate
label $s = \mathrm{s}_-$ solving $P_2 - P_1 = \mathrm{lowerSurfaceFunc}(s)$ (independent of
$r$). -/
theorem existsUnique_lowerSurface (p : HaloclineWaveParams)
    (hdisp₂ : p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a)
    {P₁ P₂ : ℝ} (hP : p.lowerSurfaceFunc p.criticalDepth < P₂ - P₁) :
    ∃! s : ℝ, p.IsNondegenerate s ∧ P₂ - P₁ = p.lowerSurfaceFunc s := by
  set y := P₂ - P₁
  set s₀ := p.criticalDepth
  set α := (p.ρ₂ - p.ρ₁) * p.g
  set γ := p.ρ₂ * p.g * p.d₀
  have hα : 0 < α := mul_pos (sub_pos.mpr p.hρ₁₂) p.hg
  set s_hi := max s₀ ((y + γ) / α)
  have hle : s₀ ≤ s_hi := le_max_left _ _
  have hcont : ContinuousOn p.lowerSurfaceFunc (Set.Icc s₀ s_hi) :=
    fun s _ ↦ (p.hasDerivAt_lowerSurfaceFunc hdisp₂ s).continuousAt.continuousWithinAt
  have h_upper : y ≤ p.lowerSurfaceFunc s_hi := by
    rw [lowerSurfaceFunc_def]
    have hcoeff : 0 ≤ (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) := by
      have hq : p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) = p.k ^ 2 * p.c ^ 2 * p.a ^ 2 := by
        have := p.quad_amp_identity
        linarith [show p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) =
          p.b ^ 2 * p.k ^ 2 * p.c ^ 2 + p.f * p.b * p.d * p.k * p.c by ring]
      have h1 : (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) =
          (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) := by
        calc (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f)
            = (1 / 2) * p.ρ₁ * (p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f)) := by ring
          _ = (1 / 2) * p.ρ₁ * (p.k ^ 2 * p.c ^ 2 * p.a ^ 2) := by rw [hq]
      rw [h1]
      have : 0 < p.ρ₁ := p.hρ₁
      have : 0 ≤ p.c ^ 2 := sq_nonneg p.c
      positivity [p.hk, p.ha]
    have hexp : 0 < Real.exp (-2 * p.m * s_hi) := Real.exp_pos _
    have hs1 : (y + γ) / α ≤ s_hi := le_max_right _ _
    have hs2 : y + γ ≤ α * s_hi := (div_le_iff₀' hα).mp hs1
    change y ≤ (1 / 2) * p.ρ₁ * p.b * p.k * p.c * (p.b * p.k * p.c + p.d * p.f) *
      Real.exp (-2 * p.m * s_hi) + α * s_hi - γ
    nlinarith
  obtain ⟨s, hs_mem, hs⟩ := intermediate_value_Icc hle hcont ⟨le_of_lt hP, h_upper⟩
  have hs_ne : s ≠ s₀ := by
    intro heq
    rw [heq] at hs
    linarith
  have hs_gt : s₀ < s := lt_of_le_of_ne hs_mem.1 hs_ne.symm
  have hs_nd : p.IsNondegenerate s := (p.isNondegenerate_iff_criticalDepth_lt s).mpr hs_gt
  refine ⟨s, ⟨hs_nd, hs.symm⟩, ?_⟩
  rintro s' ⟨hs'_nd, hs'⟩
  have h1 : p.lowerSurfaceFunc s' = y := hs'.symm
  exact (p.lowerSurfaceFunc_strictMonoOn hdisp₂).injOn hs'_nd hs_nd (h1.trans hs.symm)

/-- Unique non-degenerate solution $s = \mathrm{s}_-$ solving
$P_2 - P_1 = \mathrm{lowerSurfaceFunc}(s)$ when solvable. -/
def lowerSurface (p : HaloclineWaveParams) (P₁ P₂ : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ s : ℝ, p.IsNondegenerate s ∧ P₂ - P₁ = p.lowerSurfaceFunc s then
      Classical.choose h
    else
      p.criticalDepth

theorem lowerSurface_spec (p : HaloclineWaveParams)
    (hdisp₂ : p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a)
    {P₁ P₂ : ℝ} (hP : p.lowerSurfaceFunc p.criticalDepth < P₂ - P₁) :
    p.IsNondegenerate (p.lowerSurface P₁ P₂) ∧
      P₂ - P₁ = p.lowerSurfaceFunc (p.lowerSurface P₁ P₂) := by
  have hex := (p.existsUnique_lowerSurface hdisp₂ hP).exists
  unfold lowerSurface
  split_ifs
  exact Classical.choose_spec hex

theorem lowerSurface_unique (p : HaloclineWaveParams)
    (hdisp₂ : p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a)
    {P₁ P₂ s : ℝ} (hP : p.lowerSurfaceFunc p.criticalDepth < P₂ - P₁)
    (hs_nd : p.IsNondegenerate s) (hs : P₂ - P₁ = p.lowerSurfaceFunc s) :
    s = p.lowerSurface P₁ P₂ :=
  (p.existsUnique_lowerSurface hdisp₂ hP).unique ⟨hs_nd, hs⟩
    (p.lowerSurface_spec hdisp₂ hP)

/-! ### 4. Slope of the upper halocline surface (`\eqref{derivative 1}`) -/

private def negUpperBase (p : HaloclineWaveParams) (s : ℝ) : ℝ :=
  -((p.ρ₁ - p.ρ₀) / 2) * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) +
    (p.ρ₁ - p.ρ₀) * p.g * s

private lemma hasDerivAt_negUpperBase (p : HaloclineWaveParams) (s : ℝ) :
    HasDerivAt (p.negUpperBase)
      ((p.ρ₁ - p.ρ₀) * (p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) + p.g))
      s := by
  have hfn : p.negUpperBase = fun s' ↦ -(p.upperSurfaceFunc 0 s') := by
    ext s'; unfold negUpperBase; rw [upperSurfaceFunc_def]; ring
  rw [hfn]
  exact ((p.hasDerivAt_upperSurfaceFunc_s 0 s).neg).congr_deriv (by ring)

private lemma negUpperBase_strictMono (p : HaloclineWaveParams) : StrictMono p.negUpperBase := by
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [(p.hasDerivAt_negUpperBase s).deriv]
  have hρ : 0 < p.ρ₁ - p.ρ₀ := sub_pos.mpr p.hρ₀₁
  have hcsq : 0 ≤ p.c ^ 2 := sq_nonneg p.c
  have hpos : 0 < p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) + p.g := by
    have : 0 ≤ p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) := by
      positivity [p.hm, p.hk, p.ha]
    linarith [p.hg]
  exact mul_pos hρ hpos

private def invUpperBase (p : HaloclineWaveParams) (y : ℝ) : ℝ :=
  p.upperSurface (-y) 0 0

private lemma negUpperBase_invUpperBase (p : HaloclineWaveParams) (y : ℝ) :
    p.negUpperBase (p.invUpperBase y) = y := by
  have hspec := p.upperSurface_spec (-y) 0 0
  rw [upperSurfaceFunc_def] at hspec
  unfold invUpperBase negUpperBase
  linarith

private lemma continuous_invUpperBase (p : HaloclineWaveParams) : Continuous p.invUpperBase := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfRightInverse p.negUpperBase
    p.negUpperBase_strictMono p.invUpperBase p.negUpperBase_invUpperBase
  change Continuous e.symm
  exact e.symm.continuous

private lemma upperSurface_eq_invUpperBase (p : HaloclineWaveParams) (P₀ P₁ r : ℝ) :
    p.upperSurface P₀ P₁ r = p.invUpperBase (-(P₀ - P₁) - p.ρ₀ * p.f * p.c₀ * r) := by
  apply p.negUpperBase_strictMono.injective
  rw [p.negUpperBase_invUpperBase]
  have hspec := p.upperSurface_spec P₀ P₁ r
  rw [upperSurfaceFunc_def] at hspec
  unfold negUpperBase
  linarith

/-- Implicit-function derivative $\mathrm{s}'_+(r)$ of the upper halocline interface along
$s = \mathrm{s}_+(r)$. -/
theorem hasDerivAt_upperSurface (p : HaloclineWaveParams) (P₀ P₁ r : ℝ) :
    HasDerivAt (p.upperSurface P₀ P₁)
      (-(p.ρ₀ / (p.ρ₁ - p.ρ₀)) *
        (p.f * p.c₀ /
          (p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * p.upperSurface P₀ P₁ r) +
            p.g)))
      r := by
  set y₀ := -(P₀ - P₁) - p.ρ₀ * p.f * p.c₀ * r
  have hcsq : 0 ≤ p.c ^ 2 := sq_nonneg p.c
  have hf := p.hasDerivAt_negUpperBase (p.invUpperBase y₀)
  have hf_ne : (p.ρ₁ - p.ρ₀) *
      (p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * p.invUpperBase y₀) + p.g) ≠ 0 := by
    have hρ : 0 < p.ρ₁ - p.ρ₀ := sub_pos.mpr p.hρ₀₁
    have hpos : 0 < p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 *
        Real.exp (-2 * p.m * p.invUpperBase y₀) + p.g := by
      have : 0 ≤ p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 *
          Real.exp (-2 * p.m * p.invUpperBase y₀) := by positivity [p.hm, p.hk, p.ha]
      linarith [p.hg]
    exact ne_of_gt (mul_pos hρ hpos)
  have hinv : HasDerivAt p.invUpperBase
      (((p.ρ₁ - p.ρ₀) *
        (p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * p.invUpperBase y₀) +
          p.g))⁻¹)
      y₀ :=
    HasDerivAt.of_local_left_inverse p.continuous_invUpperBase.continuousAt hf hf_ne
      (Filter.Eventually.of_forall p.negUpperBase_invUpperBase)
  have hlin : HasDerivAt (fun r' ↦ -(P₀ - P₁) - p.ρ₀ * p.f * p.c₀ * r')
      (-p.ρ₀ * p.f * p.c₀) r := by
    simpa using ((hasDerivAt_id r).const_mul (p.ρ₀ * p.f * p.c₀)).const_sub (-(P₀ - P₁))
  have hfn : p.upperSurface P₀ P₁ =
      fun r' ↦ p.invUpperBase (-(P₀ - P₁) - p.ρ₀ * p.f * p.c₀ * r') := by
    ext r'; exact p.upperSurface_eq_invUpperBase P₀ P₁ r'
  rw [hfn]
  refine (hinv.comp r hlin).congr_deriv ?_
  have hinv_eq : p.invUpperBase y₀ = p.upperSurface P₀ P₁ r :=
    (p.upperSurface_eq_invUpperBase P₀ P₁ r).symm
  have hρ : p.ρ₁ - p.ρ₀ ≠ 0 := ne_of_gt (sub_pos.mpr p.hρ₀₁)
  set D := p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * p.upperSurface P₀ P₁ r) + p.g
  have hden : D ≠ 0 := by
    have : 0 ≤ p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 *
        Real.exp (-2 * p.m * p.upperSurface P₀ P₁ r) := by positivity [p.hm, p.hk, p.ha]
    dsimp [D]
    linarith [p.hg]
  have hD_eq : p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * p.invUpperBase y₀) + p.g =
      D := by rw [hinv_eq]
  rw [hD_eq]
  apply mul_right_cancel₀ (mul_ne_zero hρ hden)
  calc ((p.ρ₁ - p.ρ₀) * D)⁻¹ * (-p.ρ₀ * p.f * p.c₀) * ((p.ρ₁ - p.ρ₀) * D)
      = (((p.ρ₁ - p.ρ₀) * D)⁻¹ * ((p.ρ₁ - p.ρ₀) * D)) * (-p.ρ₀ * p.f * p.c₀) := by ring
    _ = -p.ρ₀ * p.f * p.c₀ := by rw [inv_mul_cancel₀ (mul_ne_zero hρ hden), one_mul]
    _ = -((p.ρ₀ / (p.ρ₁ - p.ρ₀) * (p.ρ₁ - p.ρ₀)) * (p.f * p.c₀ / D * D)) := by
          rw [div_mul_cancel₀ _ hρ, div_mul_cancel₀ _ hden]; ring
    _ = -(p.ρ₀ / (p.ρ₁ - p.ρ₀)) * (p.f * p.c₀ / D) * ((p.ρ₁ - p.ρ₀) * D) := by ring

/-- The upper halocline interface rises with $r$ ($\mathrm{s}'_+(r) > 0$) if and only if
$\csf_0 < 0$ (meaning the mean surface current $-\csf_0 > 0$ flows in the TDC direction). -/
theorem deriv_upperSurface_pos_iff_c₀_neg (p : HaloclineWaveParams) (P₀ P₁ r : ℝ) :
    0 < deriv (p.upperSurface P₀ P₁) r ↔ p.c₀ < 0 := by
  rw [(p.hasDerivAt_upperSurface P₀ P₁ r).deriv]
  have hρ₀ : 0 < p.ρ₀ := p.hρ₀
  have hρ : 0 < p.ρ₁ - p.ρ₀ := sub_pos.mpr p.hρ₀₁
  have hf : 0 < p.f := p.hf
  have hcsq : 0 ≤ p.c ^ 2 := sq_nonneg p.c
  have hden : 0 < p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 *
      Real.exp (-2 * p.m * p.upperSurface P₀ P₁ r) + p.g := by
    have : 0 ≤ p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 *
        Real.exp (-2 * p.m * p.upperSurface P₀ P₁ r) := by positivity [p.hm, p.hk, p.ha]
    linarith [p.hg]
  have hq : 0 < p.ρ₀ / (p.ρ₁ - p.ρ₀) := div_pos hρ₀ hρ
  constructor
  · intro hpos
    by_contra hge
    push Not at hge
    have hnum : 0 ≤ p.f * p.c₀ /
        (p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * p.upperSurface P₀ P₁ r) + p.g) :=
      div_nonneg (mul_nonneg (le_of_lt hf) hge) (le_of_lt hden)
    nlinarith
  · intro hc₀
    have hnum : p.f * p.c₀ /
        (p.m * p.k ^ 2 * p.c ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * p.upperSurface P₀ P₁ r) + p.g) <
        0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hf hc₀) hden
    nlinarith

/-- When $\csf_0 < 0$, the upper interface profile $r \mapsto \mathrm{s}_+(r)$ is strictly
increasing. -/
theorem upperSurface_strictMono_of_c₀_neg (p : HaloclineWaveParams) (P₀ P₁ : ℝ)
    (hc₀ : p.c₀ < 0) :
    StrictMono (p.upperSurface P₀ P₁) :=
  strictMono_of_deriv_pos fun r ↦ (p.deriv_upperSurface_pos_iff_c₀_neg P₀ P₁ r).mpr hc₀

/-! ### 5. Phase-speed sign condition and dispersion relation (`new2.tex:288–311`) -/

private lemma m_mul_sqrt_eq (p : HaloclineWaveParams) :
    p.m * Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) = p.k ^ 2 * |p.c| := by
  have hsub : 0 < p.k ^ 2 * p.c ^ 2 - p.f ^ 2 := p.sub_f_sq_pos
  have hsqrt_pos : 0 < Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) := Real.sqrt_pos.mpr hsub
  have hlhs_pos : 0 < p.m * Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) :=
    mul_pos p.hm hsqrt_pos
  have hrhs_pos : 0 < p.k ^ 2 * |p.c| := mul_pos (sq_pos_of_pos p.hk) (abs_pos.mpr p.hc)
  apply (sq_eq_sq₀ (le_of_lt hlhs_pos) (le_of_lt hrhs_pos)).mp
  rw [mul_pow, Real.sq_sqrt (le_of_lt hsub), mul_pow, sq_abs]
  linear_combination p.m_sq_mul_sub_f_sq

/-- Amplitude-frequency identity $b k \csf^2 + d f \csf = a |\csf| \sqrt{k^2 \csf^2 - f^2}$. -/
theorem linear_amp_identity (p : HaloclineWaveParams) :
    p.b * p.k * p.c ^ 2 + p.d * p.f * p.c =
      p.a * |p.c| * Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) := by
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  rw [p.linear_amp_div_m]
  apply mul_right_cancel₀ hm
  have hms := p.m_mul_sqrt_eq
  have hcsq : p.c ^ 2 = |p.c| ^ 2 := (sq_abs p.c).symm
  calc p.k ^ 2 * p.c ^ 2 * p.a / p.m * p.m
      = p.k ^ 2 * p.c ^ 2 * p.a := div_mul_cancel₀ _ hm
    _ = p.a * |p.c| * (p.k ^ 2 * |p.c|) := by rw [hcsq]; ring
    _ = p.a * |p.c| * (p.m * Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2)) := by rw [hms]
    _ = p.a * |p.c| * Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) * p.m := by ring

/-- Equivalent algebraic form of the upper dynamic dispersion equation. -/
theorem phaseSpeed_sign_condition (p : HaloclineWaveParams) :
    (p.ρ₁ - p.ρ₀) * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) =
        -p.ρ₀ * p.d * p.f * p.c₀ ↔
      (p.ρ₁ - p.ρ₀) * (p.g + |p.c| * Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2)) =
        p.ρ₀ * (p.f ^ 2 * |p.c| / Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2)) * (p.c₀ / p.c) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have ha : p.a ≠ 0 := ne_of_gt p.ha
  have hc : p.c ≠ 0 := p.hc
  have hsub : 0 < p.k ^ 2 * p.c ^ 2 - p.f ^ 2 := p.sub_f_sq_pos
  set S := Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2)
  have hS : S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsub)
  have hlin := p.linear_amp_identity
  have hlhs : (p.ρ₁ - p.ρ₀) * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) =
      p.a * ((p.ρ₁ - p.ρ₀) * (p.g + |p.c| * S)) := by
    linear_combination (p.ρ₁ - p.ρ₀) * hlin
  have hrhs : -p.ρ₀ * p.d * p.f * p.c₀ =
      p.a * (p.ρ₀ * (p.f ^ 2 * |p.c| / S) * (p.c₀ / p.c)) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hk) hc) hS)
    have hd := p.d_mul_k_sq_mul_c
    have hms := p.m_mul_sqrt_eq
    have h1 : -p.ρ₀ * p.d * p.f * p.c₀ * (p.k ^ 2 * p.c * S) =
        -p.ρ₀ * (p.d * p.k ^ 2 * p.c) * p.f * p.c₀ * S := by ring
    have h2 : p.a * (p.ρ₀ * (p.f ^ 2 * |p.c| / S) * (p.c₀ / p.c)) * (p.k ^ 2 * p.c * S) =
        p.a * p.ρ₀ * (p.f ^ 2 * |p.c| / S * S) * (p.c₀ / p.c * p.c) * p.k ^ 2 := by ring
    rw [h1, hd, h2, div_mul_cancel₀ _ hS, div_mul_cancel₀ _ hc]
    calc -p.ρ₀ * (-p.f * p.m * p.a) * p.f * p.c₀ * S
        = p.ρ₀ * p.f ^ 2 * p.a * p.c₀ * (p.m * S) := by ring
      _ = p.ρ₀ * p.f ^ 2 * p.a * p.c₀ * (p.k ^ 2 * |p.c|) := by rw [hms]
      _ = p.a * p.ρ₀ * (p.f ^ 2 * |p.c|) * p.c₀ * p.k ^ 2 := by ring
  rw [hlhs, hrhs]
  exact mul_right_inj' ha

/-- Under the upper dispersion equation, $\csf_0 / \csf > 0$, so $\csf_0$ and $\csf$ must have
the same sign. -/
theorem phaseSpeed_div_pos_of_upperDisp (p : HaloclineWaveParams)
    (hdisp₁ : (p.ρ₁ - p.ρ₀) * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) =
      -p.ρ₀ * p.d * p.f * p.c₀) :
    0 < p.c₀ / p.c := by
  have hcond := (p.phaseSpeed_sign_condition).mp hdisp₁
  have hρ : 0 < p.ρ₁ - p.ρ₀ := sub_pos.mpr p.hρ₀₁
  have hρ₀ : 0 < p.ρ₀ := p.hρ₀
  have hsub : 0 < p.k ^ 2 * p.c ^ 2 - p.f ^ 2 := p.sub_f_sq_pos
  have hsqrt : 0 < Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) := Real.sqrt_pos.mpr hsub
  have habs : 0 < |p.c| := abs_pos.mpr p.hc
  have hlhs_pos : 0 < (p.ρ₁ - p.ρ₀) * (p.g + |p.c| * Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2)) :=
    mul_pos hρ (add_pos p.hg (mul_pos habs hsqrt))
  have hfac_pos : 0 < p.ρ₀ * (p.f ^ 2 * |p.c| / Real.sqrt (p.k ^ 2 * p.c ^ 2 - p.f ^ 2)) :=
    mul_pos hρ₀ (div_pos (mul_pos (sq_pos_of_pos p.hf) habs) hsqrt)
  rw [hcond] at hlhs_pos
  exact pos_of_mul_pos_right hlhs_pos (le_of_lt hfac_pos)

/-- Under the upper dispersion equation, westward propagation ($\csf < 0$) holds if and only if
$\csf_0 < 0$. -/
theorem phaseSpeed_neg_iff_c₀_neg (p : HaloclineWaveParams)
    (hdisp₁ : (p.ρ₁ - p.ρ₀) * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) =
      -p.ρ₀ * p.d * p.f * p.c₀) :
    p.c < 0 ↔ p.c₀ < 0 := by
  have hdiv := p.phaseSpeed_div_pos_of_upperDisp hdisp₁
  rw [div_pos_iff] at hdiv
  rcases hdiv with ⟨hc₀, hc⟩ | ⟨hc₀, hc⟩
  · exact ⟨fun h ↦ absurd h (not_lt.mpr (le_of_lt hc)),
      fun h ↦ absurd h (not_lt.mpr (le_of_lt hc₀))⟩
  · exact ⟨fun _ ↦ hc₀, fun _ ↦ hc⟩

/-- Dynamic boundary condition dispersion system across the upper and lower halocline
interfaces. -/
def SatisfiesDispersion (p : HaloclineWaveParams) : Prop :=
  (p.ρ₁ - p.ρ₀) * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) =
    -p.ρ₀ * p.d * p.f * p.c₀ ∧
  p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a

@[simp]
lemma satisfiesDispersion_iff (p : HaloclineWaveParams) :
    p.SatisfiesDispersion ↔
      (p.ρ₁ - p.ρ₀) * (p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a) =
        -p.ρ₀ * p.d * p.f * p.c₀ ∧
      p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a := by rfl

/-- Explicit `v3` dispersion equations (`\eqref{a}`, `new2.tex:278, 283`). -/
theorem satisfiesDispersion_iff_v3 (p : HaloclineWaveParams) :
    p.SatisfiesDispersion ↔
      p.ρ₁ * (p.m * (p.c ^ 2 - p.f ^ 2 / p.k ^ 2) + p.g) =
        p.ρ₀ * (p.m * (p.c ^ 2 - p.f ^ 2 / p.k ^ 2) + p.g +
          p.m * (p.f ^ 2 / p.k ^ 2) * (p.c₀ / p.c)) ∧
      p.m * (p.c ^ 2 - p.f ^ 2 / p.k ^ 2) = ((p.ρ₂ - p.ρ₁) / p.ρ₁) * p.g := by
  have ha : p.a ≠ 0 := ne_of_gt p.ha
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hρ₁ : p.ρ₁ ≠ 0 := ne_of_gt p.hρ₁
  have h1 : p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a =
      p.a * (p.m * (p.c ^ 2 - p.f ^ 2 / p.k ^ 2) + p.g) := by
    rw [b_def, d_def]; field_simp [hk, hc]; ring
  have h2 : -p.ρ₀ * p.d * p.f * p.c₀ =
      p.a * (p.ρ₀ * (p.m * (p.f ^ 2 / p.k ^ 2) * (p.c₀ / p.c))) := by
    rw [d_def]; field_simp [hk, hc]
  have hd1 : p.ρ₁ * (p.ρ₂ / p.ρ₁) = p.ρ₂ := mul_div_cancel₀ _ hρ₁
  have hd2 : p.ρ₁ * ((p.ρ₂ - p.ρ₁) / p.ρ₁) = p.ρ₂ - p.ρ₁ := mul_div_cancel₀ _ hρ₁
  rw [satisfiesDispersion_iff]
  refine and_congr ?_ ?_
  · rw [h1, h2]
    exact ⟨fun h ↦ mul_left_cancel₀ ha (by linear_combination h),
      fun h ↦ by linear_combination p.a * h⟩
  · rw [add_right_comm _ (p.g * p.a), h1]
    constructor <;> intro h
    · have h' : p.m * (p.c ^ 2 - p.f ^ 2 / p.k ^ 2) + p.g = (p.ρ₂ / p.ρ₁) * p.g :=
        mul_left_cancel₀ ha (by linear_combination h)
      exact mul_left_cancel₀ hρ₁ (by linear_combination p.ρ₁ * h' + p.g * hd1 - p.g * hd2)
    · exact mul_left_cancel₀ hρ₁
        (by linear_combination p.a * p.ρ₁ * h - p.a * p.g * hd1 + p.a * p.g * hd2)

/-- Reduced-gravity dispersion relation:
$\mathfrak{g} = \frac{f^2 m}{k^2} \frac{\csf_0}{\csf}$. -/
theorem reducedGravity_eq_of_satisfiesDispersion (p : HaloclineWaveParams)
    (hdisp : p.SatisfiesDispersion) :
    p.reducedGravity = (p.f ^ 2 * p.m / p.k ^ 2) * (p.c₀ / p.c) := by
  rcases hdisp with ⟨h1, h2⟩
  have hρ₀ : p.ρ₀ ≠ 0 := ne_of_gt p.hρ₀
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have ha : p.a ≠ 0 := ne_of_gt p.ha
  have hc : p.c ≠ 0 := p.hc
  have h3 : p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a = (p.ρ₂ / p.ρ₁) * p.g * p.a := by
    linarith
  rw [h3] at h1
  rw [reducedGravity_def]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hρ₀ ha) (mul_ne_zero (pow_ne_zero 2 hk) hc))
  have hd := p.d_mul_k_sq_mul_c
  have hlhs : ((p.ρ₁ - p.ρ₀) / p.ρ₀ * (p.ρ₂ / p.ρ₁) * p.g) * (p.ρ₀ * p.a * (p.k ^ 2 * p.c)) =
      ((p.ρ₁ - p.ρ₀) * (p.ρ₂ / p.ρ₁ * p.g * p.a)) * (p.k ^ 2 * p.c) := by
    calc ((p.ρ₁ - p.ρ₀) / p.ρ₀ * (p.ρ₂ / p.ρ₁) * p.g) * (p.ρ₀ * p.a * (p.k ^ 2 * p.c))
        = (((p.ρ₁ - p.ρ₀) / p.ρ₀) * p.ρ₀) * (p.ρ₂ / p.ρ₁ * p.g * p.a) * (p.k ^ 2 * p.c) := by ring
      _ = ((p.ρ₁ - p.ρ₀) * (p.ρ₂ / p.ρ₁ * p.g * p.a)) * (p.k ^ 2 * p.c) := by
          rw [div_mul_cancel₀ _ hρ₀]
  have hrhs : (p.f ^ 2 * p.m / p.k ^ 2 * (p.c₀ / p.c)) * (p.ρ₀ * p.a * (p.k ^ 2 * p.c)) =
      p.f ^ 2 * p.m * p.c₀ * p.ρ₀ * p.a := by
    calc (p.f ^ 2 * p.m / p.k ^ 2 * (p.c₀ / p.c)) * (p.ρ₀ * p.a * (p.k ^ 2 * p.c))
        = (p.f ^ 2 * p.m / p.k ^ 2 * p.k ^ 2) * (p.c₀ / p.c * p.c) * p.ρ₀ * p.a := by ring
      _ = p.f ^ 2 * p.m * p.c₀ * p.ρ₀ * p.a := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hk), div_mul_cancel₀ _ hc]
  rw [hlhs, h1, hrhs]
  calc -p.ρ₀ * p.d * p.f * p.c₀ * (p.k ^ 2 * p.c)
      = -p.ρ₀ * (p.d * p.k ^ 2 * p.c) * p.f * p.c₀ := by ring
    _ = p.f ^ 2 * p.m * p.c₀ * p.ρ₀ * p.a := by rw [hd]; ring

private lemma reducedGravity_mul_k_sq_mul_c (p : HaloclineWaveParams)
    (hdisp : p.SatisfiesDispersion) :
    p.reducedGravity * p.k ^ 2 * p.c = p.f ^ 2 * p.m * p.c₀ := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have h4 := p.reducedGravity_eq_of_satisfiesDispersion hdisp
  calc p.reducedGravity * p.k ^ 2 * p.c
      = ((p.f ^ 2 * p.m / p.k ^ 2) * (p.c₀ / p.c)) * p.k ^ 2 * p.c := by rw [h4]
    _ = (p.f ^ 2 * p.m / p.k ^ 2 * p.k ^ 2) * (p.c₀ / p.c * p.c) := by ring
    _ = p.f ^ 2 * p.m * p.c₀ := by
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hk), div_mul_cancel₀ _ hc]

/-- Explicit nonlinear dispersion relation:
$\csf^2 = \frac{f^2}{k^2} + \frac{f^4 \csf_0^2}{\mathfrak{g}^2 k^2} =
\frac{f^2}{k^2}\left(1 + \frac{f^2 \csf_0^2}{\mathfrak{g}^2}\right)$. -/
theorem dispersion_relation_sq (p : HaloclineWaveParams) (hdisp : p.SatisfiesDispersion) :
    p.c ^ 2 = p.f ^ 2 / p.k ^ 2 + p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2) ∧
    p.c ^ 2 = (p.f ^ 2 / p.k ^ 2) * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) := by
  have hg : p.reducedGravity ≠ 0 := ne_of_gt p.reducedGravity_pos
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have h4_mul := p.reducedGravity_mul_k_sq_mul_c hdisp
  have h4_sq : p.reducedGravity ^ 2 * p.k ^ 4 * p.c ^ 2 = p.f ^ 4 * p.m ^ 2 * p.c₀ ^ 2 := by
    calc p.reducedGravity ^ 2 * p.k ^ 4 * p.c ^ 2
        = (p.reducedGravity * p.k ^ 2 * p.c) ^ 2 := by ring
      _ = (p.f ^ 2 * p.m * p.c₀) ^ 2 := by rw [h4_mul]
      _ = p.f ^ 4 * p.m ^ 2 * p.c₀ ^ 2 := by ring
  have hpoly : (p.k ^ 4 * p.c ^ 2) *
      (p.reducedGravity ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) - p.f ^ 4 * p.c₀ ^ 2) = 0 := by
    linear_combination (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) * h4_sq +
      p.f ^ 4 * p.c₀ ^ 2 * p.m_sq_mul_sub_f_sq
  have hred : p.reducedGravity ^ 2 * (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) - p.f ^ 4 * p.c₀ ^ 2 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left
      (mul_ne_zero (pow_ne_zero 4 hk) (pow_ne_zero 2 hc))
  have hden : p.reducedGravity ^ 2 * p.k ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hg) (pow_ne_zero 2 hk)
  have hmain : p.c ^ 2 =
      p.f ^ 2 / p.k ^ 2 + p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2) := by
    apply mul_right_cancel₀ hden
    have hrhs : (p.f ^ 2 / p.k ^ 2 + p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2)) *
        (p.reducedGravity ^ 2 * p.k ^ 2) =
        p.reducedGravity ^ 2 * p.f ^ 2 + p.f ^ 4 * p.c₀ ^ 2 := by
      calc (p.f ^ 2 / p.k ^ 2 + p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2)) *
            (p.reducedGravity ^ 2 * p.k ^ 2)
          = (p.f ^ 2 / p.k ^ 2 * p.k ^ 2) * p.reducedGravity ^ 2 +
              p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2) *
                (p.reducedGravity ^ 2 * p.k ^ 2) := by ring
        _ = p.reducedGravity ^ 2 * p.f ^ 2 + p.f ^ 4 * p.c₀ ^ 2 := by
            rw [div_mul_cancel₀ _ (pow_ne_zero 2 hk), div_mul_cancel₀ _ hden]; ring
    rw [hrhs]
    linear_combination hred
  refine ⟨hmain, ?_⟩
  rw [hmain]
  apply mul_right_cancel₀ hden
  have h1 : p.f ^ 2 / p.k ^ 2 * p.k ^ 2 = p.f ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hk)
  have h2 : p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2) *
      (p.reducedGravity ^ 2 * p.k ^ 2) = p.f ^ 4 * p.c₀ ^ 2 := div_mul_cancel₀ _ hden
  have h3 : p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2 * p.reducedGravity ^ 2 =
      p.f ^ 2 * p.c₀ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hg)
  calc (p.f ^ 2 / p.k ^ 2 + p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2)) *
        (p.reducedGravity ^ 2 * p.k ^ 2)
      = (p.f ^ 2 / p.k ^ 2 * p.k ^ 2) * p.reducedGravity ^ 2 +
          p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2) *
            (p.reducedGravity ^ 2 * p.k ^ 2) := by ring
    _ = p.f ^ 2 * p.reducedGravity ^ 2 + p.f ^ 4 * p.c₀ ^ 2 := by rw [h1, h2]
    _ = p.f ^ 2 * p.reducedGravity ^ 2 +
          p.f ^ 2 * (p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2 * p.reducedGravity ^ 2) := by
        rw [h3]; ring
    _ = (p.f ^ 2 / p.k ^ 2 * p.k ^ 2) *
          (p.reducedGravity ^ 2 +
            p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2 * p.reducedGravity ^ 2) := by
        rw [h1]; ring
    _ = p.f ^ 2 / p.k ^ 2 * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) *
          (p.reducedGravity ^ 2 * p.k ^ 2) := by ring

/-- Signed branch of the dispersion relation when $\csf_0 < 0$ (hence $\csf < 0$). -/
theorem dispersion_relation_neg (p : HaloclineWaveParams) (hdisp : p.SatisfiesDispersion)
    (hc₀ : p.c₀ < 0) :
    p.c = -Real.sqrt
      (p.f ^ 2 / p.k ^ 2 + p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2)) := by
  have hc : p.c < 0 := (p.phaseSpeed_neg_iff_c₀_neg hdisp.1).mpr hc₀
  have hsq := (p.dispersion_relation_sq hdisp).1
  have hnonneg :
      0 ≤ p.f ^ 2 / p.k ^ 2 + p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2) := by
    positivity
  have hpos : 0 < Real.sqrt
      (p.f ^ 2 / p.k ^ 2 + p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2)) := by
    rw [Real.sqrt_pos, ← hsq]
    exact sq_pos_of_neg hc
  apply neg_inj.mp
  rw [neg_neg]
  apply (sq_eq_sq₀ (by linarith) (le_of_lt hpos)).mp
  rw [neg_sq, Real.sq_sqrt hnonneg, hsq]

/-- Vertical decay rate identity:
$m^2 = \frac{\mathfrak{g}^2 k^2}{f^2 \csf_0^2}
\left(1 + \frac{f^2 \csf_0^2}{\mathfrak{g}^2}\right)$. -/
theorem m_sq_of_satisfiesDispersion (p : HaloclineWaveParams) (hdisp : p.SatisfiesDispersion) :
    p.m ^ 2 = (p.reducedGravity ^ 2 * p.k ^ 2 / (p.f ^ 2 * p.c₀ ^ 2)) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) := by
  have hc₀_div : p.c₀ / p.c ≠ 0 := ne_of_gt (p.phaseSpeed_div_pos_of_upperDisp hdisp.1)
  have hc₀ : p.c₀ ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hc₀_div)
  have hf : p.f ≠ 0 := ne_of_gt p.hf
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hg : p.reducedGravity ≠ 0 := ne_of_gt p.reducedGravity_pos
  have hdisp_c := (p.dispersion_relation_sq hdisp).2
  have h4_mul := p.reducedGravity_mul_k_sq_mul_c hdisp
  have h4_sq : p.reducedGravity ^ 2 * p.k ^ 4 * p.c ^ 2 = p.f ^ 4 * p.m ^ 2 * p.c₀ ^ 2 := by
    calc p.reducedGravity ^ 2 * p.k ^ 4 * p.c ^ 2
        = (p.reducedGravity * p.k ^ 2 * p.c) ^ 2 := by ring
      _ = (p.f ^ 2 * p.m * p.c₀) ^ 2 := by rw [h4_mul]
      _ = p.f ^ 4 * p.m ^ 2 * p.c₀ ^ 2 := by ring
  have hden : p.f ^ 2 * p.c₀ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hf) (pow_ne_zero 2 hc₀)
  apply mul_right_cancel₀ hden
  have hrhs : (p.reducedGravity ^ 2 * p.k ^ 2 / (p.f ^ 2 * p.c₀ ^ 2)) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) * (p.f ^ 2 * p.c₀ ^ 2) =
      p.k ^ 2 * (p.reducedGravity ^ 2 + p.f ^ 2 * p.c₀ ^ 2) := by
    calc (p.reducedGravity ^ 2 * p.k ^ 2 / (p.f ^ 2 * p.c₀ ^ 2)) *
          (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) * (p.f ^ 2 * p.c₀ ^ 2)
        = (p.reducedGravity ^ 2 * p.k ^ 2 / (p.f ^ 2 * p.c₀ ^ 2) * (p.f ^ 2 * p.c₀ ^ 2)) *
            (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) := by ring
      _ = p.k ^ 2 * (p.reducedGravity ^ 2 +
            p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2 * p.reducedGravity ^ 2) := by
          rw [div_mul_cancel₀ _ hden]; ring
      _ = p.k ^ 2 * (p.reducedGravity ^ 2 + p.f ^ 2 * p.c₀ ^ 2) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hg)]
  have hkc : p.k ^ 2 * p.c ^ 2 * p.reducedGravity ^ 2 =
      p.f ^ 2 * (p.reducedGravity ^ 2 + p.f ^ 2 * p.c₀ ^ 2) := by
    calc p.k ^ 2 * p.c ^ 2 * p.reducedGravity ^ 2
        = p.k ^ 2 * ((p.f ^ 2 / p.k ^ 2) * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) *
            p.reducedGravity ^ 2 := by rw [hdisp_c]
      _ = (p.f ^ 2 / p.k ^ 2 * p.k ^ 2) * (p.reducedGravity ^ 2 +
            p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2 * p.reducedGravity ^ 2) := by ring
      _ = p.f ^ 2 * (p.reducedGravity ^ 2 + p.f ^ 2 * p.c₀ ^ 2) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hk), div_mul_cancel₀ _ (pow_ne_zero 2 hg)]
  rw [hrhs]
  apply mul_right_cancel₀ (pow_ne_zero 2 hf)
  calc p.m ^ 2 * (p.f ^ 2 * p.c₀ ^ 2) * p.f ^ 2
      = p.f ^ 4 * p.m ^ 2 * p.c₀ ^ 2 := by ring
    _ = p.reducedGravity ^ 2 * p.k ^ 4 * p.c ^ 2 := h4_sq.symm
    _ = p.k ^ 2 * (p.k ^ 2 * p.c ^ 2 * p.reducedGravity ^ 2) := by ring
    _ = p.k ^ 2 * (p.f ^ 2 * (p.reducedGravity ^ 2 + p.f ^ 2 * p.c₀ ^ 2)) := by rw [hkc]
    _ = p.k ^ 2 * (p.reducedGravity ^ 2 + p.f ^ 2 * p.c₀ ^ 2) * p.f ^ 2 := by ring

/-- Under `SatisfiesDispersion`, the dynamic boundary conditions uniquely determine both the
phase speed $\csf = \frac{(\rho_2 - \rho_1) g \mathfrak{g}}{\rho_1 f^2 \csf_0}$ and the squared
wavenumber $k^2 = \frac{f^2}{\csf^2}\left(1 + \frac{f^2 \csf_0^2}{\mathfrak{g}^2}\right)$. -/
theorem phaseSpeed_and_wavenumber_of_satisfiesDispersion (p : HaloclineWaveParams)
    (hdisp : p.SatisfiesDispersion) :
    p.c = (p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity / (p.ρ₁ * p.f ^ 2 * p.c₀) ∧
    p.k ^ 2 = (p.f ^ 2 / p.c ^ 2) * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hf : p.f ≠ 0 := ne_of_gt p.hf
  have hρ₁ : p.ρ₁ ≠ 0 := ne_of_gt p.hρ₁
  have hg : p.reducedGravity ≠ 0 := ne_of_gt p.reducedGravity_pos
  have hc₀_div : p.c₀ / p.c ≠ 0 := ne_of_gt (p.phaseSpeed_div_pos_of_upperDisp hdisp.1)
  have hc₀ : p.c₀ ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hc₀_div)
  have h2 := p.rho_sub_mul_g_eq hdisp.2
  have h2_mul : (p.ρ₂ - p.ρ₁) * p.g * p.m = p.ρ₁ * p.k ^ 2 * p.c ^ 2 := by
    calc (p.ρ₂ - p.ρ₁) * p.g * p.m
        = p.ρ₁ * p.k ^ 2 * p.c ^ 2 / p.m * p.m := by rw [h2]
      _ = p.ρ₁ * p.k ^ 2 * p.c ^ 2 := div_mul_cancel₀ _ hm
  have h4_mul := p.reducedGravity_mul_k_sq_mul_c hdisp
  have hden : p.ρ₁ * p.f ^ 2 * p.c₀ ≠ 0 := mul_ne_zero (mul_ne_zero hρ₁ (pow_ne_zero 2 hf)) hc₀
  have hc_eq : p.c = (p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity / (p.ρ₁ * p.f ^ 2 * p.c₀) := by
    apply mul_right_cancel₀ (mul_ne_zero hden (pow_ne_zero 2 hk))
    have hrhs : ((p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity / (p.ρ₁ * p.f ^ 2 * p.c₀)) *
        (p.ρ₁ * p.f ^ 2 * p.c₀ * p.k ^ 2) =
        (p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity * p.k ^ 2 := by
      calc ((p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity / (p.ρ₁ * p.f ^ 2 * p.c₀)) *
            (p.ρ₁ * p.f ^ 2 * p.c₀ * p.k ^ 2)
          = ((p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity / (p.ρ₁ * p.f ^ 2 * p.c₀) *
              (p.ρ₁ * p.f ^ 2 * p.c₀)) * p.k ^ 2 := by ring
        _ = (p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity * p.k ^ 2 := by rw [div_mul_cancel₀ _ hden]
    rw [hrhs]
    apply mul_right_cancel₀ hc
    calc p.c * (p.ρ₁ * p.f ^ 2 * p.c₀ * p.k ^ 2) * p.c
        = p.f ^ 2 * p.c₀ * (p.ρ₁ * p.k ^ 2 * p.c ^ 2) := by ring
      _ = p.f ^ 2 * p.c₀ * ((p.ρ₂ - p.ρ₁) * p.g * p.m) := by rw [h2_mul]
      _ = (p.ρ₂ - p.ρ₁) * p.g * (p.f ^ 2 * p.m * p.c₀) := by ring
      _ = (p.ρ₂ - p.ρ₁) * p.g * (p.reducedGravity * p.k ^ 2 * p.c) := by rw [h4_mul]
      _ = (p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity * p.k ^ 2 * p.c := by ring
  refine ⟨hc_eq, ?_⟩
  have hdisp_c := (p.dispersion_relation_sq hdisp).2
  apply mul_right_cancel₀ (pow_ne_zero 2 hc)
  calc p.k ^ 2 * p.c ^ 2
      = p.k ^ 2 * ((p.f ^ 2 / p.k ^ 2) * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) := by
          rw [hdisp_c]
    _ = (p.f ^ 2 / p.k ^ 2 * p.k ^ 2) * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) := by ring
    _ = (p.f ^ 2 / p.c ^ 2 * p.c ^ 2) * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hk), div_mul_cancel₀ _ (pow_ne_zero 2 hc)]
    _ = p.f ^ 2 / p.c ^ 2 * (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) * p.c ^ 2 := by ring

/-- Explicit constructor producing a `HaloclineWaveParams` satisfying `SatisfiesDispersion` from
arbitrary stratified water-column parameters $(\rho_0, \rho_1, \rho_2, g, f, a, \csf_0, d_0)$ with
$\csf_0 < 0$, proving joint satisfiability of the full nonlinear wave-current dispersion system. -/
def mkDispersionParams (ρ₀ ρ₁ ρ₂ g f a c₀ d₀ : ℝ)
    (hρ₀ : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hg : 0 < g) (hf : 0 < f) (ha : 0 < a) (hc₀ : c₀ < 0) :
    HaloclineWaveParams :=
  let g_red := ((ρ₁ - ρ₀) / ρ₀) * (ρ₂ / ρ₁) * g
  let c := (ρ₂ - ρ₁) * g * g_red / (ρ₁ * f ^ 2 * c₀)
  let k := (f / |c|) * Real.sqrt (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2)
  let m := g_red * k ^ 2 * c / (f ^ 2 * c₀)
  { ρ₀ := ρ₀
    ρ₁ := ρ₁
    ρ₂ := ρ₂
    g := g
    f := f
    k := k
    m := m
    a := a
    c := c
    c₀ := c₀
    d₀ := d₀
    hρ₀ := hρ₀
    hρ₀₁ := hρ₀₁
    hρ₁₂ := hρ₁₂
    hg := hg
    hf := hf
    hk := by
      have hρ₁ : 0 < ρ₁ := lt_trans hρ₀ hρ₀₁
      have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ hρ₁₂
      have hg_red : 0 < g_red :=
        mul_pos (mul_pos (div_pos (sub_pos.mpr hρ₀₁) hρ₀) (div_pos hρ₂ hρ₁)) hg
      have hc_neg : c < 0 :=
        div_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hρ₁₂) hg) hg_red)
          (mul_neg_of_pos_of_neg (mul_pos hρ₁ (sq_pos_of_pos hf)) hc₀)
      exact mul_pos (div_pos hf (abs_pos.mpr (ne_of_lt hc_neg))) (Real.sqrt_pos.mpr (by positivity))
    hm := by
      have hρ₁ : 0 < ρ₁ := lt_trans hρ₀ hρ₀₁
      have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ hρ₁₂
      have hg_red : 0 < g_red :=
        mul_pos (mul_pos (div_pos (sub_pos.mpr hρ₀₁) hρ₀) (div_pos hρ₂ hρ₁)) hg
      have hc_neg : c < 0 :=
        div_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hρ₁₂) hg) hg_red)
          (mul_neg_of_pos_of_neg (mul_pos hρ₁ (sq_pos_of_pos hf)) hc₀)
      have hk_pos : 0 < k :=
        mul_pos (div_pos hf (abs_pos.mpr (ne_of_lt hc_neg))) (Real.sqrt_pos.mpr (by positivity))
      exact div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (mul_pos hg_red (sq_pos_of_pos hk_pos)) hc_neg)
        (mul_neg_of_pos_of_neg (sq_pos_of_pos hf) hc₀)
    ha := ha
    hc := by
      have hρ₁ : 0 < ρ₁ := lt_trans hρ₀ hρ₀₁
      have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ hρ₁₂
      have hg_red : 0 < g_red :=
        mul_pos (mul_pos (div_pos (sub_pos.mpr hρ₀₁) hρ₀) (div_pos hρ₂ hρ₁)) hg
      exact ne_of_lt (div_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hρ₁₂) hg) hg_red)
        (mul_neg_of_pos_of_neg (mul_pos hρ₁ (sq_pos_of_pos hf)) hc₀))
    hc_super := by
      have hρ₁ : 0 < ρ₁ := lt_trans hρ₀ hρ₀₁
      have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ hρ₁₂
      have hg_red : 0 < g_red :=
        mul_pos (mul_pos (div_pos (sub_pos.mpr hρ₀₁) hρ₀) (div_pos hρ₂ hρ₁)) hg
      have hc_ne : c ≠ 0 :=
        ne_of_lt (div_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hρ₁₂) hg) hg_red)
          (mul_neg_of_pos_of_neg (mul_pos hρ₁ (sq_pos_of_pos hf)) hc₀))
      have hk_sq : k ^ 2 * c ^ 2 = f ^ 2 * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) := by
        dsimp [k]
        rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
        calc f ^ 2 / c ^ 2 * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) * c ^ 2
            = (f ^ 2 / c ^ 2 * c ^ 2) * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) := by ring
          _ = f ^ 2 * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) := by
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc_ne)]
      rw [hk_sq]
      have hpos : 0 < f ^ 2 * (f ^ 2 * c₀ ^ 2 / g_red ^ 2) :=
        mul_pos (sq_pos_of_pos hf) (div_pos (mul_pos (sq_pos_of_pos hf) (sq_pos_of_neg hc₀))
          (sq_pos_of_pos hg_red))
      linarith
    hm_sq := by
      have hρ₁ : 0 < ρ₁ := lt_trans hρ₀ hρ₀₁
      have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ hρ₁₂
      have hg_red : 0 < g_red :=
        mul_pos (mul_pos (div_pos (sub_pos.mpr hρ₀₁) hρ₀) (div_pos hρ₂ hρ₁)) hg
      have hc_ne : c ≠ 0 :=
        ne_of_lt (div_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hρ₁₂) hg) hg_red)
          (mul_neg_of_pos_of_neg (mul_pos hρ₁ (sq_pos_of_pos hf)) hc₀))
      have hk_sq : k ^ 2 * c ^ 2 = f ^ 2 * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) := by
        dsimp [k]
        rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
        calc f ^ 2 / c ^ 2 * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) * c ^ 2
            = (f ^ 2 / c ^ 2 * c ^ 2) * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) := by ring
          _ = f ^ 2 * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) := by
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc_ne)]
      have hsub : k ^ 2 * c ^ 2 - f ^ 2 = f ^ 4 * c₀ ^ 2 / g_red ^ 2 := by
        calc k ^ 2 * c ^ 2 - f ^ 2
            = f ^ 2 * (1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2) - f ^ 2 := by rw [hk_sq]
          _ = f ^ 4 * c₀ ^ 2 / g_red ^ 2 := by ring
      have hden : f ^ 4 * c₀ ^ 2 / g_red ^ 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero (pow_ne_zero 4 (ne_of_gt hf)) (pow_ne_zero 2 (ne_of_lt hc₀)))
          (pow_ne_zero 2 (ne_of_gt hg_red))
      dsimp [m]
      rw [hsub]
      apply mul_right_cancel₀ hden
      calc (g_red * k ^ 2 * c / (f ^ 2 * c₀)) ^ 2 * (f ^ 4 * c₀ ^ 2 / g_red ^ 2)
          = (g_red * k ^ 2 * c / (f ^ 2 * c₀) * (f ^ 2 * c₀)) ^ 2 / g_red ^ 2 := by ring
        _ = (g_red * k ^ 2 * c) ^ 2 / g_red ^ 2 := by
            rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 (ne_of_gt hf)) (ne_of_lt hc₀))]
        _ = g_red ^ 2 / g_red ^ 2 * (k ^ 4 * c ^ 2) := by ring
        _ = k ^ 4 * c ^ 2 := by rw [div_self (pow_ne_zero 2 (ne_of_gt hg_red)), one_mul]
        _ = k ^ 4 * c ^ 2 / (f ^ 4 * c₀ ^ 2 / g_red ^ 2) * (f ^ 4 * c₀ ^ 2 / g_red ^ 2) := by
            rw [div_mul_cancel₀ _ hden] }

section MkDispersionParams

variable (ρ₀ ρ₁ ρ₂ g f a c₀ d₀ : ℝ)
  (hρ₀ : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
  (hg : 0 < g) (hf : 0 < f) (ha : 0 < a) (hc₀ : c₀ < 0)

@[simp]
lemma mkDispersionParams_ρ₀ :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).ρ₀ = ρ₀ := by rfl

@[simp]
lemma mkDispersionParams_ρ₁ :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).ρ₁ = ρ₁ := by rfl

@[simp]
lemma mkDispersionParams_ρ₂ :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).ρ₂ = ρ₂ := by rfl

@[simp]
lemma mkDispersionParams_g :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).g = g := by rfl

@[simp]
lemma mkDispersionParams_f :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).f = f := by rfl

@[simp]
lemma mkDispersionParams_a :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).a = a := by rfl

@[simp]
lemma mkDispersionParams_c₀ :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).c₀ = c₀ := by rfl

@[simp]
lemma mkDispersionParams_d₀ :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).d₀ = d₀ := by rfl

@[simp]
lemma mkDispersionParams_reducedGravity :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).reducedGravity =
      ((ρ₁ - ρ₀) / ρ₀) * (ρ₂ / ρ₁) * g := by
  rw [reducedGravity_def]; rfl

@[simp]
lemma mkDispersionParams_c :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).c =
      (ρ₂ - ρ₁) * g * (((ρ₁ - ρ₀) / ρ₀) * (ρ₂ / ρ₁) * g) / (ρ₁ * f ^ 2 * c₀) := by rfl

lemma mkDispersionParams_c_neg :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).c < 0 := by
  rw [mkDispersionParams_c]
  have hρ₁ : 0 < ρ₁ := lt_trans hρ₀ hρ₀₁
  have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ hρ₁₂
  have hg_red : 0 < ((ρ₁ - ρ₀) / ρ₀) * (ρ₂ / ρ₁) * g :=
    mul_pos (mul_pos (div_pos (sub_pos.mpr hρ₀₁) hρ₀) (div_pos hρ₂ hρ₁)) hg
  exact div_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hρ₁₂) hg) hg_red)
    (mul_neg_of_pos_of_neg (mul_pos hρ₁ (sq_pos_of_pos hf)) hc₀)

lemma mkDispersionParams_k :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).k =
      (f / |(mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).c|) *
        Real.sqrt
          (1 + f ^ 2 * c₀ ^ 2 /
            (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀
              hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).reducedGravity ^ 2) := by
  rw [reducedGravity_def]; rfl

lemma mkDispersionParams_k_sq :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).k ^ 2 =
      (f ^ 2 / (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).c ^ 2) *
        (1 + f ^ 2 * c₀ ^ 2 /
          (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀
            hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).reducedGravity ^ 2) := by
  rw [mkDispersionParams_k, mul_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity)]

lemma mkDispersionParams_m :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).m =
      (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).reducedGravity *
        (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).k ^ 2 *
        (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).c /
        (f ^ 2 * c₀) := by
  rw [reducedGravity_def]; rfl

end MkDispersionParams

/-- `mkDispersionParams` satisfies both dynamic boundary condition dispersion equations. -/
theorem satisfiesDispersion_mkDispersionParams (ρ₀ ρ₁ ρ₂ g f a c₀ d₀ : ℝ)
    (hρ₀ : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hg : 0 < g) (hf : 0 < f) (ha : 0 < a) (hc₀ : c₀ < 0) :
    (mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀).SatisfiesDispersion := by
  set p := mkDispersionParams ρ₀ ρ₁ ρ₂ g f a c₀ d₀ hρ₀ hρ₀₁ hρ₁₂ hg hf ha hc₀
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hf' : p.f ≠ 0 := ne_of_gt p.hf
  have hρ₁ : p.ρ₁ ≠ 0 := ne_of_gt p.hρ₁
  have hρ₀' : p.ρ₀ ≠ 0 := ne_of_gt p.hρ₀
  have hg_red : p.reducedGravity ≠ 0 := ne_of_gt p.reducedGravity_pos
  have hc₀_ne : p.c₀ ≠ 0 := ne_of_lt (show p.c₀ < 0 from hc₀)
  have hm_eq : p.m = p.reducedGravity * p.k ^ 2 * p.c / (p.f ^ 2 * p.c₀) := by
    rw [reducedGravity_def]; rfl
  have hc_eq : p.c = (p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity / (p.ρ₁ * p.f ^ 2 * p.c₀) := by
    rw [reducedGravity_def]; rfl
  have hdisp₂ : p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c = (p.ρ₂ / p.ρ₁) * p.g * p.a := by
    have hstep : p.b * p.k * p.c ^ 2 + p.d * p.f * p.c = p.k ^ 2 * p.c ^ 2 * p.a / p.m :=
      p.linear_amp_div_m
    have hstep2 : p.k ^ 2 * p.c ^ 2 * p.a / p.m = (p.ρ₂ - p.ρ₁) * p.g * p.a / p.ρ₁ := by
      apply mul_right_cancel₀ (mul_ne_zero hm hρ₁)
      have hm_mul : p.m * (p.f ^ 2 * p.c₀) = p.reducedGravity * p.k ^ 2 * p.c := by
        rw [hm_eq, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hf') hc₀_ne)]
      have hc_mul : p.c * (p.ρ₁ * p.f ^ 2 * p.c₀) = (p.ρ₂ - p.ρ₁) * p.g * p.reducedGravity := by
        rw [hc_eq, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hρ₁ (pow_ne_zero 2 hf')) hc₀_ne)]
      apply mul_right_cancel₀ hg_red
      calc p.k ^ 2 * p.c ^ 2 * p.a / p.m * (p.m * p.ρ₁) * p.reducedGravity
          = (p.k ^ 2 * p.c ^ 2 * p.a / p.m * p.m) * p.ρ₁ * p.reducedGravity := by ring
        _ = (p.reducedGravity * p.k ^ 2 * p.c) * p.c * p.ρ₁ * p.a := by
            rw [div_mul_cancel₀ _ hm]; ring
        _ = p.m * (p.c * (p.ρ₁ * p.f ^ 2 * p.c₀)) * p.a := by rw [← hm_mul]; ring
        _ = (p.ρ₂ - p.ρ₁) * p.g * p.a * p.m * p.reducedGravity := by rw [hc_mul]; ring
        _ = ((p.ρ₂ - p.ρ₁) * p.g * p.a / p.ρ₁ * p.ρ₁) * p.m * p.reducedGravity := by
            rw [div_mul_cancel₀ _ hρ₁]
        _ = (p.ρ₂ - p.ρ₁) * p.g * p.a / p.ρ₁ * (p.m * p.ρ₁) * p.reducedGravity := by ring
    apply mul_right_cancel₀ hρ₁
    calc (p.b * p.k * p.c ^ 2 + p.g * p.a + p.d * p.f * p.c) * p.ρ₁
        = ((p.b * p.k * p.c ^ 2 + p.d * p.f * p.c) + p.g * p.a) * p.ρ₁ := by ring
      _ = ((p.ρ₂ - p.ρ₁) * p.g * p.a / p.ρ₁ * p.ρ₁) + p.g * p.a * p.ρ₁ := by
          rw [hstep, hstep2]; ring
      _ = (p.ρ₂ / p.ρ₁ * p.ρ₁) * p.g * p.a := by
          rw [div_mul_cancel₀ _ hρ₁, div_mul_cancel₀ _ hρ₁]; ring
      _ = (p.ρ₂ / p.ρ₁) * p.g * p.a * p.ρ₁ := by ring
  refine ⟨?_, hdisp₂⟩
  have h3 : p.b * p.k * p.c ^ 2 + p.d * p.f * p.c + p.g * p.a = (p.ρ₂ / p.ρ₁) * p.g * p.a := by
    linarith
  rw [h3]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hρ₀' hρ₁) (mul_ne_zero (pow_ne_zero 2 hk) hc))
  have hd := p.d_mul_k_sq_mul_c
  have hm_mul : p.m * (p.f ^ 2 * p.c₀) = p.reducedGravity * p.k ^ 2 * p.c := by
    rw [hm_eq, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hf') hc₀_ne)]
  have hred_mul : p.reducedGravity * (p.ρ₀ * p.ρ₁) = (p.ρ₁ - p.ρ₀) * p.ρ₂ * p.g := by
    rw [reducedGravity_def]
    calc (p.ρ₁ - p.ρ₀) / p.ρ₀ * (p.ρ₂ / p.ρ₁) * p.g * (p.ρ₀ * p.ρ₁)
        = ((p.ρ₁ - p.ρ₀) / p.ρ₀ * p.ρ₀) * ((p.ρ₂ / p.ρ₁) * p.ρ₁) * p.g := by ring
      _ = (p.ρ₁ - p.ρ₀) * p.ρ₂ * p.g := by
          rw [div_mul_cancel₀ _ hρ₀', div_mul_cancel₀ _ hρ₁]
  calc (p.ρ₁ - p.ρ₀) * (p.ρ₂ / p.ρ₁ * p.g * p.a) * (p.ρ₀ * p.ρ₁ * (p.k ^ 2 * p.c))
      = (p.ρ₁ - p.ρ₀) * (p.ρ₂ / p.ρ₁ * p.ρ₁) * p.g * p.a * p.ρ₀ * (p.k ^ 2 * p.c) := by ring
    _ = ((p.ρ₁ - p.ρ₀) * p.ρ₂ * p.g) * p.a * p.ρ₀ * (p.k ^ 2 * p.c) := by
        rw [div_mul_cancel₀ _ hρ₁]
    _ = (p.reducedGravity * p.k ^ 2 * p.c) * p.a * p.ρ₀ ^ 2 * p.ρ₁ := by
        rw [← hred_mul]; ring
    _ = (p.m * (p.f ^ 2 * p.c₀)) * p.a * p.ρ₀ ^ 2 * p.ρ₁ := by rw [hm_mul]
    _ = -p.ρ₀ * (-p.f * p.m * p.a) * p.f * p.c₀ * (p.ρ₀ * p.ρ₁) := by ring
    _ = -p.ρ₀ * (p.d * p.k ^ 2 * p.c) * p.f * p.c₀ * (p.ρ₀ * p.ρ₁) := by rw [hd]
    _ = -p.ρ₀ * p.d * p.f * p.c₀ * (p.ρ₀ * p.ρ₁ * (p.k ^ 2 * p.c)) := by ring

/-- Super-inertial phase-speed inequality $\csf^2 > f^2 / k^2$. -/
theorem c_sq_gt_f_sq_div_k_sq (p : HaloclineWaveParams) :
    p.f ^ 2 / p.k ^ 2 < p.c ^ 2 := by
  rw [div_lt_iff₀ (sq_pos_of_pos p.hk)]
  simpa [mul_comm] using p.hc_super

/-- Near-inertial wave period identity and relative estimate (`new2.tex:303–311`): under
`SatisfiesDispersion`, the squared wave period $T^2 = ((2\pi/k)/\csf)^2$ satisfies
$T^2 = (2\pi/f)^2 / (1 + f^2\csf_0^2/\mathfrak{g}^2)$, whence $T^2 < (2\pi/f)^2 = T_i^2$ and
$(2\pi/f)^2 / (1 + \delta) \le T^2$ whenever $f^2\csf_0^2/\mathfrak{g}^2 \le \delta$. -/
theorem nearInertial_period_sq (p : HaloclineWaveParams) (hdisp : p.SatisfiesDispersion)
    {δ : ℝ} (hδ : p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2 ≤ δ) :
    ((2 * Real.pi / p.k) / p.c) ^ 2 =
      (2 * Real.pi / p.f) ^ 2 / (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) ∧
    ((2 * Real.pi / p.f) ^ 2 / (1 + δ) ≤ ((2 * Real.pi / p.k) / p.c) ^ 2 ∧
      ((2 * Real.pi / p.k) / p.c) ^ 2 < (2 * Real.pi / p.f) ^ 2) := by
  have hf : p.f ≠ 0 := ne_of_gt p.hf
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  have hdisp_c := (p.dispersion_relation_sq hdisp).2
  have hc₀_div : p.c₀ / p.c ≠ 0 := ne_of_gt (p.phaseSpeed_div_pos_of_upperDisp hdisp.1)
  have hc₀ : p.c₀ ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hc₀_div)
  set r : ℝ := p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2
  have hr_pos : 0 < r :=
    div_pos (mul_pos (sq_pos_of_pos p.hf) (sq_pos_of_ne_zero hc₀))
      (sq_pos_of_pos p.reducedGravity_pos)
  have hr1_pos : 0 < 1 + r := by linarith
  have hkc : p.k ^ 2 * p.c ^ 2 = p.f ^ 2 * (1 + r) := by
    rw [hdisp_c]
    field_simp [hk]
  have hsq : ((2 * Real.pi / p.k) / p.c) ^ 2 = (2 * Real.pi / p.f) ^ 2 / (1 + r) := by
    have h1 : ((2 * Real.pi / p.k) / p.c) ^ 2 = (2 * Real.pi) ^ 2 / (p.k ^ 2 * p.c ^ 2) := by
      field_simp [hk, hc]
    have h2 : (2 * Real.pi / p.f) ^ 2 / (1 + r) =
        (2 * Real.pi) ^ 2 / (p.f ^ 2 * (1 + r)) := by
      field_simp [hf, ne_of_gt hr1_pos]
    rw [h1, h2, hkc]
  have hTi_pos : 0 < (2 * Real.pi / p.f) ^ 2 :=
    sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) p.hf)
  refine ⟨hsq, ?_, ?_⟩
  · rw [hsq]
    exact div_le_div_of_nonneg_left (le_of_lt hTi_pos) hr1_pos (by linarith)
  · rw [hsq, div_lt_iff₀ hr1_pos]
    exact lt_mul_of_one_lt_right hTi_pos (by linarith)

/-- Ratio of the leading inertial term to the current-induced correction in the dispersion
relation (`new2.tex:305`). -/
theorem dispersion_ratio_eq (p : HaloclineWaveParams) (hc₀ : p.c₀ ≠ 0) :
    (p.f ^ 2 / p.k ^ 2) / (p.f ^ 4 * p.c₀ ^ 2 / (p.reducedGravity ^ 2 * p.k ^ 2)) =
      p.reducedGravity ^ 2 / (p.f ^ 2 * p.c₀ ^ 2) := by
  have hf : p.f ≠ 0 := ne_of_gt p.hf
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hg : p.reducedGravity ≠ 0 := ne_of_gt p.reducedGravity_pos
  field_simp [hf, hk, hg, hc₀]

/-- In the Arctic regime $\mathfrak{g} \ge 10^{-4}\,\mathrm{m\,s^{-2}}$,
$f = 1.46 \cdot 10^{-4}\,\mathrm{s^{-1}}$, and $0 < |\csf_0| \le 0.1\,\mathrm{m\,s^{-1}}$, the
dispersion ratio $\mathfrak{g}^2 / (f^2 \csf_0^2)$ exceeds $40$ (`new2.tex:303–305`). -/
theorem dispersion_ratio_gt_40_arctic {g_red f c₀ : ℝ}
    (hg : 1 / 10000 ≤ g_red) (hf : f = 146 / 1000000)
    (hc₀_pos : 0 < |c₀|) (hc₀_le : |c₀| ≤ 1 / 10) :
    40 < g_red ^ 2 / (f ^ 2 * c₀ ^ 2) := by
  subst hf
  have hc₀_sq_pos : 0 < c₀ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hc₀_pos)
  have hc₀_sq_le : c₀ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg c₀]
  have hden_pos : 0 < (146 / 1000000 : ℝ) ^ 2 * c₀ ^ 2 := by positivity
  have hg_sq : (1 / 10000 : ℝ) ^ 2 ≤ g_red ^ 2 := by nlinarith
  have hnum : (40 : ℝ) * ((146 / 1000000 : ℝ) ^ 2 * (1 / 10 : ℝ) ^ 2) < (1 / 10000 : ℝ) ^ 2 := by
    norm_num
  rw [lt_div_iff₀ hden_pos]
  nlinarith

end HaloclineWaveParams
end Papers.arxiv_2509_21378
