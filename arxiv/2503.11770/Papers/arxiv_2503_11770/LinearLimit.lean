module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11770.BarenblattAsymptotics
public import Papers.arxiv_2503_11770.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2503_11770.BarenblattMoments

/-!
# Linear Diffusion Limit and Long-Time Equilibrium Convergence

Formalization of Section 1.3.2 (`\label{ss:difflim}`), `\eqref{eq:heatkernel}`, and the
stationary limit `\eqref{eq:vinf}` of Djalil Chafaï, Max Fathi, and Nikita Simonov,
*On the cutoff phenomenon for fast diffusion and porous medium equations* (`arXiv:2503.11770`),
proved under standard Lean axioms.

## Main declarations

- Normalized unit-mass equilibrium and PDE profile constants: `barenblattNormalizedC`,
  `barenblattNormalizedc`, `integral_fpEquilibrium_barenblattNormalizedC_eq_one`,
  `integral_barenblattPDEProfile_barenblattNormalizedc_eq_one`.
- Linear diffusion limits ($m \to 1$ and $m = 1$): `tendsto_barenblattAlpha_nhds_one`,
  `tendsto_fullSpaceBarenblatt_nhdsWithin_lt_one`,
  `tendsto_compactBarenblatt_nhdsWithin_gt_one`,
  `tendsto_fpEquilibrium_nhdsWithin_ne_one`,
  `tendsto_barenblattPDEProfile_nhdsWithin_ne_one`,
  `tendsto_fdeSolution_nhdsWithin_ne_one`,
  `tendsto_fpSolution_nhdsWithin_ne_one`.
- Gaussian/Mehler identifications: `multivariateGaussianPDFReal_zero_one`,
  `ornsteinUhlenbeckDensity_eq_multivariateGaussianPDFReal`.
- Long-time equilibrium limit (`\eqref{eq:vinf}`): `tendsto_fpSolution_atTop`.
-/

@[expose] public section

public noncomputable section

open Filter MeasureTheory Real Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_11770

/-! ### Normalized constants for the unified Barenblatt profile -/

/-- Canonical stationary normalizing constant $C_{d, m}$ for `fpEquilibrium d m C`, equal to
`fullSpaceBarenblattConst d (1 / (1 - m)) ((1 - m) / (2 * m))` when $m < 1$ and to
`compactBarenblattConst d (1 / (m - 1)) ((m - 1) / (2 * m))` when $m \ge 1$. -/
def barenblattNormalizedC (d : ℕ) (m : ℝ) : ℝ :=
  if m < 1 then
    fullSpaceBarenblattConst d (1 / (1 - m)) ((1 - m) / (2 * m))
  else
    compactBarenblattConst d (1 / (m - 1)) ((m - 1) / (2 * m))

theorem barenblattNormalizedC_def (d : ℕ) (m : ℝ) :
    barenblattNormalizedC d m =
      if m < 1 then
        fullSpaceBarenblattConst d (1 / (1 - m)) ((1 - m) / (2 * m))
      else
        compactBarenblattConst d (1 / (m - 1)) ((m - 1) / (2 * m)) := rfl

theorem barenblattNormalizedC_of_lt_one {d : ℕ} {m : ℝ} (hm : m < 1) :
    barenblattNormalizedC d m =
      fullSpaceBarenblattConst d (1 / (1 - m)) ((1 - m) / (2 * m)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hm h

theorem barenblattNormalizedC_of_one_lt {d : ℕ} {m : ℝ} (hm : 1 < m) :
    barenblattNormalizedC d m =
      compactBarenblattConst d (1 / (m - 1)) ((m - 1) / (2 * m)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm.le)

/-- Canonical normalizing constant $c_{d, m} = \alpha^{\alpha d (m - 1)} C_{d, m}$ ensuring
`barenblattPDEProfile d m c` has unit $L^1$ mass (`\eqref{eq:B}`, `\eqref{eq:vinf}`). -/
def barenblattNormalizedc (d : ℕ) (m : ℝ) : ℝ :=
  let α := barenblattAlpha d m
  α ^ (α * (d : ℝ) * (m - 1)) * barenblattNormalizedC d m

theorem barenblattNormalizedc_def (d : ℕ) (m : ℝ) :
    barenblattNormalizedc d m =
      let α := barenblattAlpha d m
      α ^ (α * (d : ℝ) * (m - 1)) * barenblattNormalizedC d m := rfl

/-- Pointwise identification of `fpEquilibrium d m (barenblattNormalizedC d m)` with the
fast-diffusion Barenblatt profile for $(d - 2)/d < m < 1$. -/
theorem fpEquilibrium_barenblattNormalizedC_of_lt_one {d : ℕ} {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hp : (d : ℝ) / 2 < 1 / (1 - m))
    (x : EuclideanSpace ℝ (Fin d)) :
    fpEquilibrium d m (barenblattNormalizedC d m) x =
      fullSpaceBarenblatt d (1 / (1 - m)) ((1 - m) / (2 * m)) x := by
  rw [barenblattNormalizedC_of_lt_one hm1]
  exact fpEquilibrium_eq_fullSpaceBarenblatt hm0 hm1 hp x

/-- Pointwise identification of `fpEquilibrium d m (barenblattNormalizedC d m)` with the
porous-medium Barenblatt profile for $m > 1$. -/
theorem fpEquilibrium_barenblattNormalizedC_of_one_lt {d : ℕ} {m : ℝ} (hm1 : 1 < m)
    (x : EuclideanSpace ℝ (Fin d)) :
    fpEquilibrium d m (barenblattNormalizedC d m) x =
      compactBarenblatt d (1 / (m - 1)) ((m - 1) / (2 * m)) x := by
  rw [barenblattNormalizedC_of_one_lt hm1]
  exact fpEquilibrium_eq_compactBarenblatt hm1 x

/-- Unit-mass normalization of `fpEquilibrium d m (barenblattNormalizedC d m)` for all $d \ge 1$
and $m > \max(0, (d - 2)/d)$ ($m \ne 1$). -/
theorem integral_fpEquilibrium_barenblattNormalizedC_eq_one {d : ℕ} {m : ℝ}
    (hd : 1 ≤ d) (hm0 : 0 < m) (hm1 : m ≠ 1) (hden : 0 < 2 - (d : ℝ) * (1 - m)) :
    ∫ x : EuclideanSpace ℝ (Fin d), fpEquilibrium d m (barenblattNormalizedC d m) x = 1 := by
  rcases lt_or_gt_of_ne hm1 with hm_lt | hm_gt
  · have h1m : 0 < 1 - m := sub_pos.mpr hm_lt
    have hp : (d : ℝ) / 2 < 1 / (1 - m) := by
      rw [lt_div_iff₀ h1m]; linarith
    have hb : 0 < (1 - m) / (2 * m) := div_pos h1m (mul_pos two_pos hm0)
    simp_rw [fpEquilibrium_barenblattNormalizedC_of_lt_one hm0 hm_lt hp]
    exact integral_fullSpaceBarenblatt_eq_one hd hp hb
  · have hm1' : 0 < m - 1 := sub_pos.mpr hm_gt
    simp_rw [fpEquilibrium_barenblattNormalizedC_of_one_lt hm_gt]
    exact integral_compactBarenblatt_eq_one hd (one_div_pos.mpr hm1')
      (div_pos hm1' (mul_pos two_pos hm0))

private lemma barenblattPDEProfile_barenblattNormalizedc_eq {d : ℕ} {m : ℝ}
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hden : 0 < 2 - (d : ℝ) * (1 - m))
    (x : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    barenblattPDEProfile d m (barenblattNormalizedc d m) x =
      α ^ (α * (d : ℝ)) * fpEquilibrium d m (barenblattNormalizedC d m) ((α ^ α) • x) := by
  intro α
  dsimp only [α]
  have hα : 0 < barenblattAlpha d m := by
    rw [barenblattAlpha_of_ne hden.ne']
    exact div_pos zero_lt_one hden
  have hres := fpEquilibrium_eq_rescaled_barenblattPDEProfile (d := d) (m := m)
    (c := barenblattNormalizedc d m) hm0 hm1 hα hden.ne'
    ((barenblattAlpha d m ^ barenblattAlpha d m) • x)
  dsimp only at hres
  have hC : (barenblattAlpha d m) ^ (-barenblattAlpha d m * (d : ℝ) * (m - 1)) *
      barenblattNormalizedc d m = barenblattNormalizedC d m := by
    rw [barenblattNormalizedc_def]
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add hα,
      show -barenblattAlpha d m * (d : ℝ) * (m - 1) +
        barenblattAlpha d m * (d : ℝ) * (m - 1) = 0 by ring,
      Real.rpow_zero, one_mul]
  have harg : ((barenblattAlpha d m) ^ (-barenblattAlpha d m)) •
      ((barenblattAlpha d m ^ barenblattAlpha d m) • x) = x := by
    rw [smul_smul, ← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero, one_smul]
  rw [hC, harg] at hres
  calc
    barenblattPDEProfile d m (barenblattNormalizedc d m) x =
        (barenblattAlpha d m) ^ (barenblattAlpha d m * (d : ℝ)) *
          ((barenblattAlpha d m) ^ (-barenblattAlpha d m * (d : ℝ)) *
            barenblattPDEProfile d m (barenblattNormalizedc d m) x) := by
      rw [← mul_assoc, ← Real.rpow_add hα,
        show barenblattAlpha d m * (d : ℝ) + -barenblattAlpha d m * (d : ℝ) = 0 by ring,
        Real.rpow_zero, one_mul]
    _ = (barenblattAlpha d m) ^ (barenblattAlpha d m * (d : ℝ)) *
        fpEquilibrium d m (barenblattNormalizedC d m)
          ((barenblattAlpha d m ^ barenblattAlpha d m) • x) := by
      rw [hres]

/-- Unit-mass normalization of `barenblattPDEProfile d m (barenblattNormalizedc d m)` for all
$d \ge 1$ and $m > \max(0, (d - 2)/d)$ ($m \ne 1$). -/
theorem integral_barenblattPDEProfile_barenblattNormalizedc_eq_one {d : ℕ} {m : ℝ}
    (hd : 1 ≤ d) (hm0 : 0 < m) (hm1 : m ≠ 1) (hden : 0 < 2 - (d : ℝ) * (1 - m)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      barenblattPDEProfile d m (barenblattNormalizedc d m) x = 1 := by
  set α := barenblattAlpha d m
  have hα : 0 < α := by
    dsimp only [α]
    rw [barenblattAlpha_of_ne hden.ne']
    exact div_pos zero_lt_one hden
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      barenblattPDEProfile d m (barenblattNormalizedc d m) x =
        α ^ (α * (d : ℝ)) *
          fpEquilibrium d m (barenblattNormalizedC d m) ((α ^ α) • x) :=
    barenblattPDEProfile_barenblattNormalizedc_eq hm0.ne' hm1 hden
  simp_rw [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_smul volume (fpEquilibrium d m (barenblattNormalizedC d m)) (α ^ α)]
  rw [finrank_euclideanSpace_fin,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Real.rpow_nonneg hα.le _) _)),
    smul_eq_mul, ← Real.rpow_natCast (α ^ α) d, ← Real.rpow_mul hα.le,
    ← Real.rpow_neg_one (α ^ (α * (d : ℝ))), ← Real.rpow_mul hα.le,
    integral_fpEquilibrium_barenblattNormalizedC_eq_one hd hm0 hm1 hden, mul_one,
    ← Real.rpow_add hα, show α * (d : ℝ) + α * (d : ℝ) * -(1 : ℝ) = 0 by ring,
    Real.rpow_zero]

/-! ### Exponential limit helper and scaling exponent limit -/

private lemma tendsto_one_add_rpow_of_tendsto_mul {α : Type*} {F : Filter α}
    {r a : α → ℝ} {L : ℝ} (hr : Tendsto r F (𝓝 0))
    (har : Tendsto (fun x ↦ a x * r x) F (𝓝 L)) :
    Tendsto (fun x ↦ (1 + r x) ^ a x) F (𝓝 (Real.exp L)) := by
  let g : ℝ → ℝ := fun h ↦ if h = 0 then 1 else Real.log (1 + h) / h
  have hg0 : g 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hg_cont : ContinuousAt g 0 := by
    have hslope := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto_slope_zero
    simp only [inv_one, Real.log_one, sub_zero, smul_eq_mul] at hslope
    rw [ContinuousAt, hg0, Metric.tendsto_nhds_nhds]
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := hslope ε hε
    refine ⟨δ, hδ, fun {h} hh ↦ ?_⟩
    by_cases hh0 : h = 0
    · simp [hh0, hg0, hε]
    · have hne : h ∈ ({0} : Set ℝ)ᶜ := hh0
      have hb := hδ_bound hne hh
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hh0, div_eq_inv_mul]
      exact hb
  have hev : ∀ᶠ x in F, 0 < 1 + r x := by
    have hlt : Tendsto (fun x ↦ 1 + r x) F (𝓝 1) := by simpa using tendsto_const_nhds.add hr
    exact hlt (Ioi_mem_nhds zero_lt_one)
  have hexp_arg : Tendsto (fun x ↦ a x * Real.log (1 + r x)) F (𝓝 L) := by
    have hmul := har.mul (hg_cont.tendsto.comp hr)
    rw [hg0, mul_one] at hmul
    refine hmul.congr' (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, g]
    by_cases hx : r x = 0
    · simp [hx]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hx]; field_simp [hx]
  have hcomb := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  refine hcomb.congr' ?_
  filter_upwards [hev] with x hx
  rw [Function.comp_apply, Real.rpow_def_of_pos hx, mul_comm]

/-- Continuity of the scaling exponent $\alpha(d, m)$ at $m = 1$: $\alpha(d, m) \to 1/2$ as
$m \to 1$ (`\label{ss:difflim}`). -/
theorem tendsto_barenblattAlpha_nhds_one (d : ℕ) :
    Tendsto (barenblattAlpha d) (𝓝 (1 : ℝ)) (𝓝 (1 / 2)) := by
  have hden : Tendsto (fun m : ℝ ↦ 2 - (d : ℝ) * (1 - m)) (𝓝 (1 : ℝ)) (𝓝 2) := by
    have h0 := (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (d : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1))))
    simpa using h0
  have h1 : Tendsto (fun m : ℝ ↦ 1 / (2 - (d : ℝ) * (1 - m))) (𝓝 (1 : ℝ)) (𝓝 (1 / 2)) :=
    tendsto_const_nhds.div hden two_ne_zero
  refine h1.congr' ?_
  filter_upwards [hden (Ioi_mem_nhds zero_lt_two)] with m hm
  exact (barenblattAlpha_of_ne hm.ne').symm

private lemma tendsto_barenblattAlpha_rpow_nhds_one (d : ℕ) (k : ℝ) :
    Tendsto (fun m : ℝ ↦ (barenblattAlpha d m) ^ (barenblattAlpha d m * k)) (𝓝 (1 : ℝ))
      (𝓝 ((1 / 2 : ℝ) ^ (k / 2))) := by
  have h := (tendsto_barenblattAlpha_nhds_one d).rpow
    ((tendsto_barenblattAlpha_nhds_one d).mul_const k) (Or.inl (by norm_num))
  simpa [one_div_mul_eq_div, div_eq_mul_inv, mul_comm] using h

private lemma tendsto_p_atTop_lt_one :
    Tendsto (fun m : ℝ ↦ 1 / (1 - m)) (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun m : ℝ ↦ 1 - m) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun m hm ↦ sub_pos.mpr hm⟩
    have hcont : ContinuousAt (fun m : ℝ ↦ 1 - m) 1 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsub

private lemma tendsto_p_atTop_gt_one :
    Tendsto (fun m : ℝ ↦ 1 / (m - 1)) (𝓝[>] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun m : ℝ ↦ m - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun m hm ↦ sub_pos.mpr hm⟩
    have hcont : ContinuousAt (fun m : ℝ ↦ m - 1) 1 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsub

/-! ### Fast-diffusion ($m \to 1^-$) and porous-medium ($m \to 1^+$) limits -/

private lemma eventually_lt_one_mem {d : ℕ} (_hd : 1 ≤ d) :
    ∀ᶠ m : ℝ in 𝓝[<] 1, 0 < m ∧ m < 1 ∧ (d : ℝ) / 2 < 1 / (1 - m) := by
  have hpos : ∀ᶠ m : ℝ in 𝓝[<] 1, (0 : ℝ) < m :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ m : ℝ in 𝓝[<] 1, m < 1 := self_mem_nhdsWithin
  have hp : ∀ᶠ m : ℝ in 𝓝[<] 1, (d : ℝ) / 2 < 1 / (1 - m) :=
    tendsto_p_atTop_lt_one.eventually (eventually_gt_atTop ((d : ℝ) / 2))
  exact hpos.and (hlt.and hp)

private lemma eventually_gt_one_mem :
    ∀ᶠ m : ℝ in 𝓝[>] 1, 1 < m :=
  self_mem_nhdsWithin

private lemma tendsto_fullSpace_normConst_lt_one {d : ℕ} (hd : 1 ≤ d) :
    let C := fun m : ℝ ↦ fullSpaceBarenblattConst d (1 / (1 - m)) ((1 - m) / (2 * m))
    Tendsto C (𝓝[<] (1 : ℝ)) (𝓝 1) ∧
      Tendsto (fun m : ℝ ↦ (C m) ^ (-(1 / (1 - m)))) (𝓝[<] (1 : ℝ))
        (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2))) := by
  intro C
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let K : ℝ → ℝ := fun m ↦
    let p := 1 / (1 - m)
    let b := (1 - m) / (2 * m)
    Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p - (d : ℝ) / 2) /
      (b ^ ((d : ℝ) / 2) * Real.Gamma p)
  have hK_lim : Tendsto K (𝓝[<] (1 : ℝ)) (𝓝 ((2 * Real.pi) ^ ((d : ℝ) / 2))) := by
    have hm_gt : Tendsto (fun m : ℝ ↦ (2 * m * Real.pi) ^ ((d : ℝ) / 2)) (𝓝[<] (1 : ℝ))
        (𝓝 ((2 * 1 * Real.pi) ^ ((d : ℝ) / 2))) :=
      (((tendsto_const_nhds.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).mul
        tendsto_const_nhds).rpow_const (Or.inl (by positivity : (2 * 1 * Real.pi) ≠ 0)))
    have hΓ_lim : Tendsto (fun m : ℝ ↦
        Real.Gamma (1 / (1 - m) + (-(d : ℝ) / 2)) /
          (Real.Gamma (1 / (1 - m)) * (1 / (1 - m)) ^ (-(d : ℝ) / 2)))
        (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      (tendsto_Gamma_add_div_Gamma_mul_rpow (-(d : ℝ) / 2)).comp tendsto_p_atTop_lt_one
    have hprod := hm_gt.mul hΓ_lim
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_lt_one_mem hd] with m ⟨hm0, hm1, _⟩
    have h1m : 0 < 1 - m := sub_pos.mpr hm1
    have hp0 : 0 < 1 / (1 - m) := one_div_pos.mpr h1m
    have hb_eq : (1 - m) / (2 * m) = ((2 * m) * (1 / (1 - m)))⁻¹ := by
      field_simp [h1m.ne', hm0.ne']
    have hb_pow : ((1 - m) / (2 * m)) ^ ((d : ℝ) / 2) =
        (2 * m) ^ (-(d : ℝ) / 2) * (1 / (1 - m)) ^ (-(d : ℝ) / 2) := by
      rw [hb_eq, Real.inv_rpow (by positivity),
        Real.mul_rpow (by positivity) hp0.le, mul_inv,
        ← Real.rpow_neg (by positivity), ← Real.rpow_neg hp0.le, neg_div]
    have h2m_neg : (2 * m) ^ ((d : ℝ) / 2) = ((2 * m) ^ (-(d : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg (by positivity), neg_div, neg_neg]
    dsimp only [K, Function.comp_apply]
    rw [hb_pow, Real.mul_rpow (by positivity) Real.pi_pos.le,
      h2m_neg, sub_eq_add_neg (1 / (1 - m))]
    have h2m : (2 * m) ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hΓ0 : Real.Gamma (1 / (1 - m)) ≠ 0 := (Real.Gamma_pos_of_pos hp0).ne'
    have hp_pow0 : (1 / (1 - m)) ^ (-(d : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hp0 _).ne'
    field_simp [h2m, hΓ0, hp_pow0]
  have he0 : Tendsto (fun m : ℝ ↦ 2 / (2 * (1 / (1 - m)) - (d : ℝ))) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_p_atTop_lt_one.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have he1 : Tendsto (fun m : ℝ ↦ -(2 * (1 / (1 - m))) / (2 * (1 / (1 - m)) - (d : ℝ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (-1)) := by
    have hinv : Tendsto (fun m : ℝ ↦ -1 / (1 - (d : ℝ) / (2 * (1 / (1 - m)))))
        (𝓝[<] (1 : ℝ)) (𝓝 (-1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_p_atTop_lt_one.const_mul_atTop two_pos))) (by norm_num)
    rw [sub_zero, div_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_lt_one_mem hd] with m ⟨_, hm1, hp⟩
    have hp0 : 0 < 1 / (1 - m) := one_div_pos.mpr (sub_pos.mpr hm1)
    have hden : 2 * (1 / (1 - m)) - (d : ℝ) ≠ 0 := by linarith
    field_simp [hp0.ne', hden]
  have h2pd_pos : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hC1 : Tendsto C (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := hK_lim.rpow he0 (Or.inl h2pd_pos.ne')
    rw [Real.rpow_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_lt_one_mem hd] with m ⟨_, _, hp⟩
    exact (fullSpaceBarenblattConst_of_ne (by linarith)).symm
  have hCp : Tendsto (fun m : ℝ ↦ (C m) ^ (-(1 / (1 - m)))) (𝓝[<] (1 : ℝ))
      (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2))) := by
    have h := hK_lim.rpow he1 (Or.inl h2pd_pos.ne')
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      show (d : ℝ) / 2 * (-1 : ℝ) = -(d : ℝ) / 2 by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_lt_one_mem hd] with m ⟨hm0, hm1, hp⟩
    have h1m : 0 < 1 - m := sub_pos.mpr hm1
    have hp0 : 0 < 1 / (1 - m) := one_div_pos.mpr h1m
    have hK_pos : 0 < K m := by
      dsimp only [K]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
          (Real.Gamma_pos_of_pos (by linarith)))
        (mul_pos (Real.rpow_pos_of_pos (div_pos h1m (mul_pos two_pos hm0)) _)
          (Real.Gamma_pos_of_pos hp0))
    dsimp only [C]
    rw [fullSpaceBarenblattConst_of_ne (by linarith), ← Real.rpow_mul hK_pos.le]
    congr 1; ring
  exact ⟨hC1, hCp⟩

private lemma tendsto_compact_normConst_gt_one {d : ℕ} (hd : 1 ≤ d) :
    let C := fun m : ℝ ↦ compactBarenblattConst d (1 / (m - 1)) ((m - 1) / (2 * m))
    Tendsto C (𝓝[>] (1 : ℝ)) (𝓝 1) ∧
      Tendsto (fun m : ℝ ↦ (C m) ^ (1 / (m - 1))) (𝓝[>] (1 : ℝ))
        (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2))) := by
  intro C
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let L : ℝ → ℝ := fun m ↦
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1))
  have hp1_lim : Tendsto (fun m : ℝ ↦ 1 / (m - 1) + 1) (𝓝[>] (1 : ℝ)) atTop :=
    tendsto_p_atTop_gt_one.atTop_add tendsto_const_nhds
  have hL_lim : Tendsto L (𝓝[>] (1 : ℝ)) (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2))) := by
    have hm_gt : Tendsto (fun m : ℝ ↦ (2 * m * Real.pi) ^ (-(d : ℝ) / 2)) (𝓝[>] (1 : ℝ))
        (𝓝 ((2 * 1 * Real.pi) ^ (-(d : ℝ) / 2))) :=
      (((tendsto_const_nhds.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).mul
        tendsto_const_nhds).rpow_const (Or.inl (by positivity : (2 * 1 * Real.pi) ≠ 0)))
    have hpr_lim : Tendsto (fun m : ℝ ↦ ((1 / (m - 1) + 1) / (1 / (m - 1))) ^ ((d : ℝ) / 2))
        (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ ((d : ℝ) / 2))) := by
      have h1 : Tendsto (fun m : ℝ ↦ (1 : ℝ) + 1 / (1 / (m - 1))) (𝓝[>] (1 : ℝ)) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_p_atTop_gt_one)
      rw [add_zero] at h1
      refine (h1.rpow_const (Or.inl one_ne_zero)).congr' ?_
      filter_upwards [eventually_gt_one_mem] with m hm
      have hp0 : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
      congr 1; field_simp [hp0.ne']
    have hΓ_lim : Tendsto (fun m : ℝ ↦
        Real.Gamma ((1 / (m - 1) + 1) + (d : ℝ) / 2) /
          (Real.Gamma (1 / (m - 1) + 1) * (1 / (m - 1) + 1) ^ ((d : ℝ) / 2)))
        (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      (tendsto_Gamma_add_div_Gamma_mul_rpow ((d : ℝ) / 2)).comp hp1_lim
    have hprod := (hm_gt.mul hpr_lim).mul hΓ_lim
    rw [Real.one_rpow, mul_one, mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_one_mem] with m hm
    have hm0 : 0 < m := zero_lt_one.trans hm
    have hm1 : 0 < m - 1 := sub_pos.mpr hm
    have hp0 : 0 < 1 / (m - 1) := one_div_pos.mpr hm1
    have hb_eq : (m - 1) / (2 * m) = ((2 * m) * (1 / (m - 1)))⁻¹ := by
      field_simp [hm1.ne', hm0.ne']
    have hb_pow : ((m - 1) / (2 * m)) ^ ((d : ℝ) / 2) =
        (2 * m) ^ (-(d : ℝ) / 2) * (1 / (m - 1)) ^ (-(d : ℝ) / 2) := by
      rw [hb_eq, Real.inv_rpow (by positivity),
        Real.mul_rpow (by positivity) hp0.le, mul_inv,
        ← Real.rpow_neg (by positivity), ← Real.rpow_neg hp0.le, neg_div]
    have hpi_neg : Real.pi ^ ((d : ℝ) / 2) = (Real.pi ^ (-(d : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg Real.pi_pos.le, neg_div, neg_neg]
    dsimp only [L, Function.comp_apply]
    rw [hb_pow, Real.mul_rpow (by positivity) Real.pi_pos.le, hpi_neg,
      Real.div_rpow (by positivity : (0 : ℝ) ≤ 1 / (m - 1) + 1) hp0.le,
      div_eq_mul_inv ((1 / (m - 1) + 1) ^ ((d : ℝ) / 2)),
      ← Real.rpow_neg hp0.le, neg_div]
    have hΓ0 : Real.Gamma (1 / (m - 1) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hppow : (1 / (m - 1) + 1) ^ ((d : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hpi0 : Real.pi ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hΓ0, hppow, hpi0]
  have he0 : Tendsto (fun m : ℝ ↦ 2 / (2 * (1 / (m - 1)) + (d : ℝ))) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_p_atTop_gt_one.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have he1 : Tendsto (fun m : ℝ ↦ 2 * (1 / (m - 1)) / (2 * (1 / (m - 1)) + (d : ℝ)))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hinv : Tendsto (fun m : ℝ ↦ 1 / (1 + (d : ℝ) / (2 * (1 / (m - 1)))))
        (𝓝[>] (1 : ℝ)) (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_p_atTop_gt_one.const_mul_atTop two_pos))) (by norm_num)
    rw [add_zero, div_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_one_mem] with m hm
    have hp0 : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
    have hden : 2 * (1 / (m - 1)) + (d : ℝ) ≠ 0 := by positivity
    field_simp [hp0.ne', hden]
  have h2pd_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hC1 : Tendsto C (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h := hL_lim.rpow he0 (Or.inl h2pd_pos.ne')
    rw [Real.rpow_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_one_mem] with m hm
    have hp0 : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
    exact (compactBarenblattConst_of_ne (by positivity)).symm
  have hCp : Tendsto (fun m : ℝ ↦ (C m) ^ (1 / (m - 1))) (𝓝[>] (1 : ℝ))
      (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2))) := by
    have h := hL_lim.rpow he1 (Or.inl h2pd_pos.ne')
    rw [Real.rpow_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_one_mem] with m hm
    have hm0 : 0 < m := zero_lt_one.trans hm
    have hm1 : 0 < m - 1 := sub_pos.mpr hm
    have hp0 : 0 < 1 / (m - 1) := one_div_pos.mpr hm1
    have hL_pos : 0 < L m := by
      dsimp only [L]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hm1 (mul_pos two_pos hm0)) _)
          (Real.Gamma_pos_of_pos (by positivity)))
        (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity)))
    dsimp only [C]
    rw [compactBarenblattConst_of_ne (by positivity), ← Real.rpow_mul hL_pos.le]
    congr 1; ring
  exact ⟨hC1, hCp⟩

private lemma tendsto_fullSpaceBarenblatt_comp_lt_one {d : ℕ} (hd : 1 ≤ d)
    {y : ℝ → EuclideanSpace ℝ (Fin d)} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy : Tendsto y (𝓝[<] (1 : ℝ)) (𝓝 y₀)) :
    Tendsto (fun m : ℝ ↦ fullSpaceBarenblatt d (1 / (1 - m)) ((1 - m) / (2 * m)) (y m))
      (𝓝[<] (1 : ℝ)) (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖y₀‖ ^ 2 / 2))) := by
  obtain ⟨hC1, hCp⟩ := tendsto_fullSpace_normConst_lt_one hd
  let C : ℝ → ℝ := fun m ↦ fullSpaceBarenblattConst d (1 / (1 - m)) ((1 - m) / (2 * m))
  let r : ℝ → ℝ := fun m ↦ (((1 - m) / (2 * m)) / C m) * ‖y m‖ ^ 2
  have hb0 : Tendsto (fun m : ℝ ↦ (1 - m) / (2 * m)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun m : ℝ ↦ (1 - m) / (2 * m)) 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_sq : Tendsto (fun m : ℝ ↦ ‖y m‖ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (‖y₀‖ ^ 2)) :=
    (hy.norm).pow 2
  have hr : Tendsto r (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa [r, C] using ((hb0.div hC1 one_ne_zero).mul hnorm_sq)
  have har : Tendsto (fun m : ℝ ↦ -(1 / (1 - m)) * r m) (𝓝[<] (1 : ℝ))
      (𝓝 (-‖y₀‖ ^ 2 / 2)) := by
    have hm1 : Tendsto (fun m : ℝ ↦ -(1 / (2 * m * C m)) * ‖y m‖ ^ 2) (𝓝[<] (1 : ℝ))
        (𝓝 (-(1 / (2 * 1 * 1)) * ‖y₀‖ ^ 2)) := by
      have hid : Tendsto (fun m : ℝ ↦ m) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      exact ((tendsto_const_nhds.div ((hid.const_mul 2).mul hC1)
        (by norm_num)).neg).mul hnorm_sq
    rw [show -(1 / (2 * 1 * 1)) * ‖y₀‖ ^ 2 = -‖y₀‖ ^ 2 / 2 by ring] at hm1
    refine hm1.congr' ?_
    filter_upwards [eventually_lt_one_mem hd, hC1 (Ioi_mem_nhds zero_lt_one)] with
      m ⟨hm0, hm1', _⟩ hCm
    have h1m : 0 < 1 - m := sub_pos.mpr hm1'
    dsimp only [r, C] at hCm ⊢
    field_simp [h1m.ne', hm0.ne', hCm.ne']
  have hexp := tendsto_one_add_rpow_of_tendsto_mul hr har
  have hprod := hCp.mul hexp
  refine hprod.congr' ?_
  filter_upwards [eventually_lt_one_mem hd] with m ⟨hm0, hm1', hp⟩
  have h1m : 0 < 1 - m := sub_pos.mpr hm1'
  have hb_pos : 0 < (1 - m) / (2 * m) := div_pos h1m (mul_pos two_pos hm0)
  have hC_pos : 0 < C m := fullSpaceBarenblattConst_pos hp hb_pos
  have hr_nn : 0 ≤ r m := by dsimp only [r]; positivity
  rw [fullSpaceBarenblatt_def]
  have hbase : fullSpaceBarenblattConst d (1 / (1 - m)) ((1 - m) / (2 * m)) +
      (1 - m) / (2 * m) * ‖y m‖ ^ 2 = C m * (1 + r m) := by
    dsimp only [r, C]
    rw [mul_one_add, ← mul_assoc (C m), mul_div_cancel₀ _ hC_pos.ne']
  rw [hbase, Real.mul_rpow hC_pos.le (by linarith)]

private lemma tendsto_compactBarenblatt_comp_gt_one {d : ℕ} (hd : 1 ≤ d)
    {y : ℝ → EuclideanSpace ℝ (Fin d)} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy : Tendsto y (𝓝[>] (1 : ℝ)) (𝓝 y₀)) :
    Tendsto (fun m : ℝ ↦ compactBarenblatt d (1 / (m - 1)) ((m - 1) / (2 * m)) (y m))
      (𝓝[>] (1 : ℝ)) (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖y₀‖ ^ 2 / 2))) := by
  obtain ⟨hC1, hCp⟩ := tendsto_compact_normConst_gt_one hd
  let C : ℝ → ℝ := fun m ↦ compactBarenblattConst d (1 / (m - 1)) ((m - 1) / (2 * m))
  let r : ℝ → ℝ := fun m ↦ -((((m - 1) / (2 * m)) / C m) * ‖y m‖ ^ 2)
  have hb0 : Tendsto (fun m : ℝ ↦ (m - 1) / (2 * m)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun m : ℝ ↦ (m - 1) / (2 * m)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_sq : Tendsto (fun m : ℝ ↦ ‖y m‖ ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 (‖y₀‖ ^ 2)) :=
    (hy.norm).pow 2
  have hr : Tendsto r (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa [r, C] using (((hb0.div hC1 one_ne_zero).mul hnorm_sq).neg)
  have har : Tendsto (fun m : ℝ ↦ (1 / (m - 1)) * r m) (𝓝[>] (1 : ℝ))
      (𝓝 (-‖y₀‖ ^ 2 / 2)) := by
    have hm1 : Tendsto (fun m : ℝ ↦ -(1 / (2 * m * C m)) * ‖y m‖ ^ 2) (𝓝[>] (1 : ℝ))
        (𝓝 (-(1 / (2 * 1 * 1)) * ‖y₀‖ ^ 2)) := by
      have hid : Tendsto (fun m : ℝ ↦ m) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      exact ((tendsto_const_nhds.div ((hid.const_mul 2).mul hC1)
        (by norm_num)).neg).mul hnorm_sq
    rw [show -(1 / (2 * 1 * 1)) * ‖y₀‖ ^ 2 = -‖y₀‖ ^ 2 / 2 by ring] at hm1
    refine hm1.congr' ?_
    filter_upwards [eventually_gt_one_mem, hC1 (Ioi_mem_nhds zero_lt_one)] with m hm hCm
    have hm0 : 0 < m := zero_lt_one.trans hm
    have hm1' : 0 < m - 1 := sub_pos.mpr hm
    dsimp only [r, C] at hCm ⊢
    field_simp [hm1'.ne', hm0.ne', hCm.ne']
  have hexp := tendsto_one_add_rpow_of_tendsto_mul hr har
  have hprod := hCp.mul hexp
  have hr_pos : ∀ᶠ m : ℝ in 𝓝[>] 1, 0 < 1 + r m := by
    have hlt : Tendsto (fun m ↦ 1 + r m) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hr
    exact hlt (Ioi_mem_nhds zero_lt_one)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_one_mem, hr_pos] with m hm h1r
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1' : 0 < m - 1 := sub_pos.mpr hm
  have hC_pos : 0 < C m :=
    compactBarenblattConst_pos (one_div_pos.mpr hm1') (div_pos hm1' (mul_pos two_pos hm0))
  rw [compactBarenblatt_def]
  have hbase : compactBarenblattConst d (1 / (m - 1)) ((m - 1) / (2 * m)) -
      (m - 1) / (2 * m) * ‖y m‖ ^ 2 = C m * (1 + r m) := by
    dsimp only [r, C]
    rw [mul_one_add, mul_neg, ← mul_assoc (C m), mul_div_cancel₀ _ hC_pos.ne', sub_eq_add_neg]
  rw [hbase, max_eq_left (mul_nonneg hC_pos.le h1r.le), Real.mul_rpow hC_pos.le h1r.le]

/-- Pointwise limit of the normalized full-space Barenblatt profile as $m \to 1^-$ to the standard
Gaussian density (`\label{ss:difflim}`). -/
theorem tendsto_fullSpaceBarenblatt_nhdsWithin_lt_one {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m : ℝ ↦ fullSpaceBarenblatt d (1 / (1 - m)) ((1 - m) / (2 * m)) x)
      (𝓝[<] (1 : ℝ)) (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) :=
  tendsto_fullSpaceBarenblatt_comp_lt_one hd tendsto_const_nhds

/-- Pointwise limit of the normalized compactly supported Barenblatt profile as $m \to 1^+$ to the
standard Gaussian density (`\label{ss:difflim}`). -/
theorem tendsto_compactBarenblatt_nhdsWithin_gt_one {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m : ℝ ↦ compactBarenblatt d (1 / (m - 1)) ((m - 1) / (2 * m)) x)
      (𝓝[>] (1 : ℝ)) (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) :=
  tendsto_compactBarenblatt_comp_gt_one hd tendsto_const_nhds

private lemma tendsto_fpEquilibrium_comp_ne_one {d : ℕ} (hd : 1 ≤ d)
    {y : ℝ → EuclideanSpace ℝ (Fin d)} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy : Tendsto y (𝓝[≠] (1 : ℝ)) (𝓝 y₀)) :
    Tendsto (fun m : ℝ ↦ fpEquilibrium d m (barenblattNormalizedC d m) (y m))
      (𝓝[≠] (1 : ℝ)) (𝓝 ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖y₀‖ ^ 2 / 2))) := by
  have hsplit : (𝓝[≠] (1 : ℝ)) = 𝓝[<] (1 : ℝ) ⊔ 𝓝[>] (1 : ℝ) := by
    rw [← nhdsWithin_union, Set.Iio_union_Ioi]
  rw [hsplit, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hy_lt : Tendsto y (𝓝[<] (1 : ℝ)) (𝓝 y₀) := hy.mono_left (nhdsWithin_mono 1 fun _ h ↦ h.ne)
    refine (tendsto_fullSpaceBarenblatt_comp_lt_one hd hy_lt).congr' ?_
    filter_upwards [eventually_lt_one_mem hd] with m ⟨hm0, hm1, hp⟩
    exact (fpEquilibrium_barenblattNormalizedC_of_lt_one hm0 hm1 hp (y m)).symm
  · have hy_gt : Tendsto y (𝓝[>] (1 : ℝ)) (𝓝 y₀) := hy.mono_left (nhdsWithin_mono 1 fun _ h ↦ h.ne')
    refine (tendsto_compactBarenblatt_comp_gt_one hd hy_gt).congr' ?_
    filter_upwards [eventually_gt_one_mem] with m hm
    exact (fpEquilibrium_barenblattNormalizedC_of_one_lt hm (y m)).symm

/-- Standard Gaussian density formula `TauCeti.Probability.multivariateGaussianPDFReal 0 1 x`
(`\label{ss:difflim}`). -/
theorem multivariateGaussianPDFReal_zero_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  simp [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]

/-- Pointwise limit of the Fokker–Planck equilibrium `fpEquilibrium` as $m \to 1$ to the standard
Gaussian density (`\label{ss:difflim}`). -/
theorem tendsto_fpEquilibrium_nhdsWithin_ne_one {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m : ℝ ↦ fpEquilibrium d m (barenblattNormalizedC d m) x)
      (𝓝[≠] (1 : ℝ))
      (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal 0
        (1 : Matrix (Fin d) (Fin d) ℝ) x)) := by
  rw [multivariateGaussianPDFReal_zero_one]
  exact tendsto_fpEquilibrium_comp_ne_one hd tendsto_const_nhds

/-- Pointwise limit of the normalized Barenblatt profile `\eqref{eq:B}` as $m \to 1$ to the
unit-time Gaussian heat kernel $(4\pi)^{-d/2} \exp(-\|x\|^2 / 4)$ (`\label{ss:difflim}`). -/
theorem tendsto_barenblattPDEProfile_nhdsWithin_ne_one {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m : ℝ ↦ barenblattPDEProfile d m (barenblattNormalizedc d m) x)
      (𝓝[≠] (1 : ℝ)) (𝓝 ((4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 4))) := by
  have hy_lim : Tendsto (fun m : ℝ ↦ ((barenblattAlpha d m) ^ (barenblattAlpha d m)) • x)
      (𝓝[≠] (1 : ℝ)) (𝓝 (((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) • x)) := by
    have hpow := (tendsto_barenblattAlpha_rpow_nhds_one d 1).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℝ) ≤ 𝓝 1)
    simp only [mul_one, one_div (2 : ℝ)] at hpow ⊢
    exact hpow.smul tendsto_const_nhds
  have hpref : Tendsto (fun m : ℝ ↦ (barenblattAlpha d m) ^ (barenblattAlpha d m * (d : ℝ)))
      (𝓝[≠] (1 : ℝ)) (𝓝 ((1 / 2 : ℝ) ^ ((d : ℝ) / 2))) :=
    (tendsto_barenblattAlpha_rpow_nhds_one d d).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℝ) ≤ 𝓝 1)
  have hprod := hpref.mul (tendsto_fpEquilibrium_comp_ne_one hd hy_lim)
  have hnorm_half : -‖((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) • x‖ ^ 2 / 2 = -‖x‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by ring, Real.rpow_one]
    ring
  have h4pi : (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le,
      show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring,
      ← Real.mul_rpow two_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    congr 1; ring
  rw [hnorm_half, ← mul_assoc, h4pi] at hprod
  refine hprod.congr' ?_
  have hev_m0 : ∀ᶠ m : ℝ in 𝓝[≠] 1, 0 < m :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hev_den : ∀ᶠ m : ℝ in 𝓝[≠] 1, 0 < 2 - (d : ℝ) * (1 - m) := by
    have h0 : Tendsto (fun m : ℝ ↦ 2 - (d : ℝ) * (1 - m)) (𝓝 (1 : ℝ)) (𝓝 2) := by
      have h' := (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (d : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1))))
      simpa using h'
    exact (h0.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds zero_lt_two)
  filter_upwards [hev_m0, self_mem_nhdsWithin, hev_den] with m hm0 hm1 hden
  exact (barenblattPDEProfile_barenblattNormalizedc_eq hm0.ne' hm1 hden x).symm

/-- Pointwise limit of the FDE self-similar solution `fdeSolution` as $m \to 1$ to the Gaussian
heat kernel `gaussianHeatKernel` (`\eqref{eq:heatkernel}`, `\label{ss:difflim}`). -/
theorem tendsto_fdeSolution_nhdsWithin_ne_one {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m : ℝ ↦ fdeSolution d m (barenblattNormalizedc d m) t x₀ x)
      (𝓝[≠] (1 : ℝ)) (𝓝 (gaussianHeatKernel d t x₀ x)) := by
  have hα_lim : Tendsto (barenblattAlpha d) (𝓝[≠] (1 : ℝ)) (𝓝 (1 / 2)) :=
    (tendsto_barenblattAlpha_nhds_one d).mono_left nhdsWithin_le_nhds
  have hscale : Tendsto (fun m : ℝ ↦ t ^ (-(barenblattAlpha d m) * (d : ℝ))) (𝓝[≠] (1 : ℝ))
      (𝓝 (t ^ (-(1 / 2 : ℝ) * (d : ℝ)))) :=
    tendsto_const_nhds.rpow ((hα_lim.neg).mul_const (d : ℝ)) (Or.inl ht.ne')
  have hy_lim : Tendsto (fun m : ℝ ↦
      (barenblattAlpha d m) ^ (barenblattAlpha d m) • ((t ^ (-(barenblattAlpha d m))) • (x - x₀)))
      (𝓝[≠] (1 : ℝ)) (𝓝 (((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) • ((t ^ (-(1 / 2 : ℝ))) • (x - x₀)))) := by
    have h1 := (tendsto_barenblattAlpha_rpow_nhds_one d 1).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℝ) ≤ 𝓝 1)
    simp only [mul_one] at h1
    have h2 : Tendsto (fun m : ℝ ↦ t ^ (-(barenblattAlpha d m))) (𝓝[≠] (1 : ℝ))
        (𝓝 (t ^ (-(1 / 2 : ℝ)))) :=
      tendsto_const_nhds.rpow hα_lim.neg (Or.inl ht.ne')
    exact h1.smul (h2.smul tendsto_const_nhds)
  have hpref : Tendsto (fun m : ℝ ↦
      t ^ (-(barenblattAlpha d m) * (d : ℝ)) *
        (barenblattAlpha d m) ^ (barenblattAlpha d m * (d : ℝ)))
      (𝓝[≠] (1 : ℝ)) (𝓝 (t ^ (-(1 / 2 : ℝ) * (d : ℝ)) * (1 / 2 : ℝ) ^ ((d : ℝ) / 2))) :=
    hscale.mul ((tendsto_barenblattAlpha_rpow_nhds_one d d).mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℝ) ≤ 𝓝 1))
  have hprod := hpref.mul (tendsto_fpEquilibrium_comp_ne_one hd hy_lim)
  have hnorm_arg :
      -‖((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) • ((t ^ (-(1 / 2 : ℝ))) • (x - x₀))‖ ^ 2 / 2 =
        -‖x - x₀‖ ^ 2 / (4 * t) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), mul_pow, mul_pow,
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul ht.le, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * 2 = 1 by ring, show -(1 / 2 : ℝ) * 2 = -1 by ring,
      Real.rpow_one, Real.rpow_neg_one]
    field_simp [ht.ne']; ring
  have hpref_eq :
      t ^ (-(1 / 2 : ℝ) * (d : ℝ)) * (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
        (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
    rw [show -2⁻¹ * (d : ℝ) = -(d : ℝ) / 2 by ring,
      show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring,
      ← Real.mul_rpow ht.le two_pos.le,
      ← Real.mul_rpow (mul_nonneg ht.le two_pos.le) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    congr 1; ring
  rw [hnorm_arg, ← mul_assoc, hpref_eq, ← gaussianHeatKernel_def] at hprod
  refine hprod.congr' ?_
  have hev_m0 : ∀ᶠ m : ℝ in 𝓝[≠] 1, 0 < m :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hev_den : ∀ᶠ m : ℝ in 𝓝[≠] 1, 0 < 2 - (d : ℝ) * (1 - m) := by
    have h0 : Tendsto (fun m : ℝ ↦ 2 - (d : ℝ) * (1 - m)) (𝓝 (1 : ℝ)) (𝓝 2) := by
      have h' := (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (d : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1))))
      simpa using h'
    exact (h0.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds zero_lt_two)
  filter_upwards [hev_m0, self_mem_nhdsWithin, hev_den] with m hm0 hm1 hden
  rw [fdeSolution_of_pos ht]
  dsimp only
  rw [barenblattPDEProfile_barenblattNormalizedc_eq hm0.ne' hm1 hden, mul_assoc]

/-- Pointwise identification of `ornsteinUhlenbeckDensity` with the multivariate Gaussian PDF
of $\mathcal{N}(e^{-t} x_0, (1 - e^{-2t}) I_d)$ (`\label{ss:difflim}`). -/
theorem ornsteinUhlenbeckDensity_eq_multivariateGaussianPDFReal {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    ornsteinUhlenbeckDensity d t x₀ x =
      TauCeti.Probability.multivariateGaussianPDFReal (Real.exp (-t) • x₀)
        ((1 - Real.exp (-2 * t)) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  have h1e : 0 < 1 - Real.exp (-2 * t) := by
    have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  set v : ℝ := 1 - Real.exp (-2 * t)
  have hdet : ((v • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ^ (-(1 : ℝ) / 2) = v ^ (-(d : ℝ) / 2) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      ← Real.rpow_natCast v d, ← Real.rpow_mul h1e.le]
    congr 1; ring
  have hinv : (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix (Fin d) (Fin d) ℝ)
      (Units.mk0 v h1e.ne') (by simp)
  have hid : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (x - Real.exp (-t) • x₀) =
      x - Real.exp (-t) • x₀ := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [ornsteinUhlenbeckDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hdet, hinv, map_smul, LinearMap.smul_apply, hid, inner_smul_right,
    real_inner_self_eq_norm_sq, ← Real.mul_rpow (by positivity) h1e.le,
    show 2 * Real.pi * v = 2 * Real.pi * (1 - Real.exp (-2 * t)) from rfl]
  congr 2; dsimp only [v]; field_simp [h1e.ne']

/-- Pointwise limit of the Fokker–Planck solution `fpSolution` as $m \to 1$ to the Mehler kernel
`ornsteinUhlenbeckDensity` (`\label{ss:difflim}`). -/
theorem tendsto_fpSolution_nhdsWithin_ne_one {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m : ℝ ↦ fpSolution d m (barenblattNormalizedc d m) t x₀ x)
      (𝓝[≠] (1 : ℝ)) (𝓝 (ornsteinUhlenbeckDensity d t x₀ x)) := by
  have hα_lim : Tendsto (barenblattAlpha d) (𝓝[≠] (1 : ℝ)) (𝓝 (1 / 2)) :=
    (tendsto_barenblattAlpha_nhds_one d).mono_left nhdsWithin_le_nhds
  have h1e : 0 < 1 - Real.exp (-2 * t) := by
    have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hexp_lim : Tendsto (fun m : ℝ ↦ 1 - Real.exp (-t / barenblattAlpha d m)) (𝓝[≠] (1 : ℝ))
      (𝓝 (1 - Real.exp (-2 * t))) := by
    have hdiv : Tendsto (fun m : ℝ ↦ -t / barenblattAlpha d m) (𝓝[≠] (1 : ℝ))
        (𝓝 (-t / (1 / 2))) :=
      tendsto_const_nhds.div hα_lim (by norm_num)
    rw [show -t / (1 / 2 : ℝ) = -2 * t by ring] at hdiv
    exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hdiv)
  have ha_lim : Tendsto (fun m : ℝ ↦ fpScaleA (barenblattAlpha d m) t) (𝓝[≠] (1 : ℝ))
      (𝓝 ((1 - Real.exp (-2 * t)) ^ (1 / 2 : ℝ))) := by
    have hr := hexp_lim.rpow hα_lim (Or.inl h1e.ne')
    refine hr.congr' ?_
    filter_upwards [hα_lim (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))] with m hα
    rw [Set.mem_preimage, Set.mem_Ioi] at hα
    exact (fpScaleA_of_ne (by linarith : barenblattAlpha d m ≠ 0) t).symm
  have had_lim : Tendsto (fun m : ℝ ↦ (fpScaleA (barenblattAlpha d m) t) ^ (-(d : ℝ)))
      (𝓝[≠] (1 : ℝ)) (𝓝 ((1 - Real.exp (-2 * t)) ^ (-(d : ℝ) / 2))) := by
    have hr := ha_lim.rpow_const (p := -(d : ℝ)) (Or.inl (Real.rpow_pos_of_pos h1e _).ne')
    rw [← Real.rpow_mul h1e.le, show (1 / 2 : ℝ) * (-(d : ℝ)) = -(d : ℝ) / 2 by ring] at hr
    exact hr
  have hy_lim : Tendsto (fun m : ℝ ↦
      (fpScaleA (barenblattAlpha d m) t)⁻¹ • (x - fpShiftH t x₀))
      (𝓝[≠] (1 : ℝ)) (𝓝 (((1 - Real.exp (-2 * t)) ^ (1 / 2 : ℝ))⁻¹ • (x - Real.exp (-t) • x₀))) :=
    (ha_lim.inv₀ (Real.rpow_pos_of_pos h1e _).ne').smul tendsto_const_nhds
  have hprod := had_lim.mul (tendsto_fpEquilibrium_comp_ne_one hd hy_lim)
  have hnorm_arg :
      -‖((1 - Real.exp (-2 * t)) ^ (1 / 2 : ℝ))⁻¹ • (x - Real.exp (-t) • x₀)‖ ^ 2 / 2 =
        -‖x - Real.exp (-t) • x₀‖ ^ 2 / (2 * (1 - Real.exp (-2 * t))) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg h1e.le _)), mul_pow,
      inv_pow, ← Real.rpow_natCast ((1 - Real.exp (-2 * t)) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul h1e.le, Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by ring, Real.rpow_one]
    field_simp [h1e.ne']
  have hpref_eq : (1 - Real.exp (-2 * t)) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * (1 - Real.exp (-2 * t))) ^ (-(d : ℝ) / 2) := by
    rw [← Real.mul_rpow h1e.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    congr 1; ring
  rw [hnorm_arg, ← mul_assoc, hpref_eq, ← ornsteinUhlenbeckDensity_def] at hprod
  refine hprod.congr' ?_
  have hev_m0 : ∀ᶠ m : ℝ in 𝓝[≠] 1, 0 < m :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hev_α : ∀ᶠ m : ℝ in 𝓝[≠] 1, 0 < barenblattAlpha d m := by
    filter_upwards [hα_lim (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))] with m h
    rw [Set.mem_preimage, Set.mem_Ioi] at h
    linarith
  have hev_den : ∀ᶠ m : ℝ in 𝓝[≠] 1, 2 - (d : ℝ) * (1 - m) ≠ 0 := by
    have h0 : Tendsto (fun m : ℝ ↦ 2 - (d : ℝ) * (1 - m)) (𝓝 (1 : ℝ)) (𝓝 2) := by
      have h' := (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (d : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1))))
      simpa using h'
    filter_upwards [(h0.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds zero_lt_two)] with m h
    rw [Set.mem_preimage, Set.mem_Ioi] at h
    exact h.ne'
  filter_upwards [hev_m0, self_mem_nhdsWithin, hev_α, hev_den] with m hm0 hm1 hα hden
  have hloc := fpSolution_eq_locationScale (c := barenblattNormalizedc d m) ht hm0.ne' hm1 hα hden
    x₀ x
  dsimp only at hloc
  have hC : barenblattAlpha d m ^ (-barenblattAlpha d m * (d : ℝ) * (m - 1)) *
      barenblattNormalizedc d m = barenblattNormalizedC d m := by
    rw [barenblattNormalizedc_def]
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add hα,
      show -barenblattAlpha d m * (d : ℝ) * (m - 1) +
        barenblattAlpha d m * (d : ℝ) * (m - 1) = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [hC] at hloc
  exact hloc.symm

/-! ### Long-time convergence to equilibrium (`\eqref{eq:vinf}`) -/

private lemma continuous_fpEquilibrium {d : ℕ} {m C : ℝ}
    (hreg : (1 < m) ∨ (0 < m ∧ m < 1 ∧ 0 < C)) :
    Continuous (fpEquilibrium d m C) := by
  have heq : fpEquilibrium d m C = fun x ↦
      if m = 0 ∨ m = 1 then 0
      else (max (C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1)) :=
    funext (fpEquilibrium_def d m C)
  rw [heq]
  split_ifs with hbad
  · exact continuous_const
  · rcases hreg with hm1 | ⟨hm0, hm1, hC⟩
    · refine Continuous.rpow_const (by fun_prop) fun x ↦ Or.inr ?_
      exact (div_pos zero_lt_one (sub_pos.mpr hm1)).le
    · refine Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl ?_
      have h1m : 0 < 1 - m := sub_pos.mpr hm1
      have hterm : 0 ≤ ((1 - m) / (2 * m)) * ‖x‖ ^ 2 := by positivity
      exact (lt_max_of_lt_left (by linarith)).ne'

/-- Long-time convergence `\eqref{eq:vinf}` of the Fokker–Planck solution `fpSolution` to
`fpEquilibrium d m C` as $t \to \infty$, valid for $m > 1$ or $0 < m < 1$ with $C > 0$. -/
theorem tendsto_fpSolution_atTop {d : ℕ} {m C : ℝ}
    (hm0 : 0 < m) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0)
    (hreg : (1 < m) ∨ (0 < m ∧ m < 1 ∧ 0 < C))
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    let c := α ^ (α * (d : ℝ) * (m - 1)) * C
    Tendsto (fun t : ℝ ↦ fpSolution d m c t x₀ x) atTop (𝓝 (fpEquilibrium d m C x)) := by
  intro α c
  have ha_lim : Tendsto (fpScaleA α) atTop (𝓝 1) := by
    have hexp : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t / α)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun t : ℝ ↦ -t / α) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const hα
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hdiv)
    have hpow : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t / α)) ^ α) atTop (𝓝 ((1 : ℝ) ^ α)) :=
      hexp.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hpow
    refine hpow.congr' ?_
    filter_upwards with t
    exact (fpScaleA_of_ne hα.ne' t).symm
  have had_lim : Tendsto (fun t : ℝ ↦ (fpScaleA α t) ^ (-(d : ℝ))) atTop (𝓝 1) := by
    simpa using ha_lim.rpow_const (p := -(d : ℝ)) (Or.inl one_ne_zero)
  have hh_lim : Tendsto (fun t : ℝ ↦ fpShiftH t x₀) atTop (𝓝 0) := by
    simpa [fpShiftH_def] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul
      (tendsto_const_nhds (x := x₀))
  have harg_lim : Tendsto (fun t : ℝ ↦ (fpScaleA α t)⁻¹ • (x - fpShiftH t x₀)) atTop (𝓝 x) := by
    simpa using (ha_lim.inv₀ one_ne_zero).smul (tendsto_const_nhds.sub hh_lim)
  have hv_lim := (continuous_fpEquilibrium hreg).continuousAt.tendsto.comp harg_lim
  have hprod := had_lim.mul hv_lim
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hloc := fpSolution_eq_locationScale (c := c) ht hm0.ne' hm1 hα hden x₀ x
  dsimp only at hloc
  have hC : α ^ (-α * (d : ℝ) * (m - 1)) * c = C := by
    dsimp only [c]
    rw [← mul_assoc, ← Real.rpow_add hα,
      show -α * (d : ℝ) * (m - 1) + α * (d : ℝ) * (m - 1) = 0 by ring, Real.rpow_zero, one_mul]
  rw [hC] at hloc
  exact hloc.symm

end Papers.arxiv_2503_11770
end
