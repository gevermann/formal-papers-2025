module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Dat Khuu, Trung-Hieu Huynh, Hoang-Hung
   Vo, "Liouville--Type Results for Infinity Elliptic Equations Involving Gradient and
   Hardy--Hénon Nonlinearities", arXiv:2511.16116, https://arxiv.org/abs/2511.16116. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2511_16116.DeadCoreSymmetry
public import Papers.arxiv_2511_16116.Defs
public import Papers.arxiv_2511_16116.LiouvilleHardyHenon
public import Papers.arxiv_2511_16116.RadialParameters
public import Papers.arxiv_2511_16116.RegularityComparison

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Generalized Lane–Emden–Matukuma Liouville Theory, Remark 1, and Formalization Note 4

This module formalizes Section 5A Theorem 14 (`\label{theo: Liouville-type result - III}`),
Remark 1 (lines 2189–2191), and Table 1 (lines 838–860) of Khuu–Huynh–Vo (`arXiv:2511.16116v1`)
on finite-dimensional real inner product spaces under standard Lean axioms: `EReal` LEM sphere
bounds (`limsup_ereal_lt_iff`, `exists_factor_sphere_le_lem`), Theorem 14 and pure-potential
companions (`liouville_lem_subsol`, `liouville_lem`, `liouville_lem_pure_subsol`,
`liouville_lem_pure`), Remark 1 weight divergence (`lemAsymptoticWeight_tendsto_atTop`,
`lemAsymptoticWeight_tendsto_atTop_of_table1`, contrasting with Formalization Note 2), the
supersolution counterexample (`const_isFracInftySupersolOn_lem`), Formalization Note 4 disproof
(`liouville_lem_fails_of_upper_bound_weight`), and oscillatory non-vacuity witnesses
(`witness_theorem14_R2`, `witness_theorem14_R3`).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2511_16116

/-! ### Section 1: `EReal` Asymptotic Growth Guard and LEM Shifted-Sphere Bounds -/

section AsymptoticLemBounds

/-- Characterization of strict `EReal` `limsup` bounds along any proper filter `F`. -/
theorem limsup_ereal_lt_iff {α : Type*} {F : Filter α} [F.NeBot] (f : α → ℝ) (Λ : ℝ) :
    Filter.limsup (fun x ↦ (f x : EReal)) F < (Λ : EReal) ↔ ∃ b < Λ, ∀ᶠ x in F, f x ≤ b := by
  rw [Filter.limsup_eq, sInf_lt_iff]; constructor
  · rintro ⟨a, ha_ev, ha_lt⟩; induction a using EReal.rec with
    | bot => exact absurd (le_bot_iff.mp ha_ev.exists.choose_spec) (EReal.coe_ne_bot _)
    | coe b =>
      exact ⟨b, EReal.coe_lt_coe_iff.mp ha_lt, ha_ev.mono fun _ hx ↦ EReal.coe_le_coe_iff.mp hx⟩
    | top => exact absurd ha_lt not_top_lt
  · rintro ⟨b, hb_lt, hb_ev⟩
    exact ⟨(b : EReal), hb_ev.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx,
      EReal.coe_lt_coe_iff.mpr hb_lt⟩

/-- Transfer of a strict `EReal` LEM weighted growth bound centered at `0` to a uniform `< 1`
factor bound on concentric spheres `Metric.sphere x₀ R` for large `R`. -/
theorem exists_factor_sphere_le_lem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (x₀ : E) {u : E → ℝ} {p a Λ : ℝ} (hΛ : 0 < Λ) (hp : 0 < p) (ha : 0 ≤ a)
    (hlim : Filter.limsup
      (fun x : E ↦ ((u x / (‖x‖ ^ p * (1 + ‖x‖ ^ 2) ^ (-a)) : ℝ) : EReal))
      (Bornology.cobounded E) < (Λ : EReal)) :
    ∃ Φ ∈ Ioo (0 : ℝ) 1, ∀ᶠ R : ℝ in atTop, ∀ x ∈ Metric.sphere x₀ R,
      u x ≤ Φ * Λ * R ^ p * (1 + R ^ 2) ^ (-a) := by
  have hne : NeBot (Bornology.cobounded E) := NormedSpace.cobounded_neBot ℝ E
  obtain ⟨b, hb_lt, hb_ev⟩ := (limsup_ereal_lt_iff _ Λ).mp hlim
  set b' : ℝ := max b (Λ / 2); set Φ : ℝ := (b' / Λ + 1) / 2
  have hb'_pos : 0 < b' := (half_pos hΛ).trans_le (le_max_right _ _)
  have hdiv_lt : b' / Λ < 1 := (div_lt_one hΛ).mpr (max_lt hb_lt (half_lt_self hΛ))
  have hΦ_mem : Φ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [Φ]; positivity, by dsimp [Φ]; linarith⟩
  have hb'_lt_ΦΛ : b' < Φ * Λ := (div_lt_iff₀ hΛ).mp (by dsimp [Φ]; linarith)
  have hcont : ContinuousAt (fun t : ℝ ↦ b' * (1 + t) ^ p * (1 - t) ^ (-2 * a)) 0 :=
    (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
      (Or.inl (by norm_num)))).mul ((continuousAt_const.sub continuousAt_id).rpow
        continuousAt_const (Or.inl (by norm_num)))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont (Φ * Λ - b') (sub_pos.mpr hb'_lt_ΦΛ)
  set ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have h1ε_pos : 0 < 1 - ε := by linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
  have hfac_le : b' * (1 + ε) ^ p * (1 - ε) ^ (-2 * a) ≤ Φ * Λ := by
    have hlt := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    simp only [add_zero, sub_zero, Real.one_rpow, mul_one, Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  obtain ⟨R₀, -, hR₀⟩ := (Filter.hasBasis_cobounded_norm.eventually_iff).mp hb_ev
  refine ⟨Φ, hΦ_mem, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max (max R₀ 0 + ‖x₀‖ + 1) (‖x₀‖ / ε)))]
    with R hR x hx
  have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hR_lo : max R₀ 0 + ‖x₀‖ + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hεR : ‖x₀‖ ≤ ε * R := by
    nlinarith [(div_le_iff₀ hε_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hR)]
  have hx_norm : ‖x - x₀‖ = R := mem_sphere_iff_norm.mp hx
  have htri₁ : ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
  have htri₂ : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
  have hx_pos : 0 < ‖x‖ := by linarith [le_max_right R₀ 0]
  have hden_pos : 0 < ‖x‖ ^ p * (1 + ‖x‖ ^ 2) ^ (-a) :=
    mul_pos (Real.rpow_pos_of_pos hx_pos p) (Real.rpow_pos_of_pos (by positivity) (-a))
  have hu_le_b' : u x ≤ b' * (‖x‖ ^ p * (1 + ‖x‖ ^ 2) ^ (-a)) :=
    (div_le_iff₀ hden_pos).mp
      ((hR₀ (show R₀ ≤ ‖x‖ by linarith [le_max_left R₀ 0])).trans (le_max_left _ _))
  have hpow_p : ‖x‖ ^ p ≤ (1 + ε) ^ p * R ^ p :=
    (Real.rpow_le_rpow hx_pos.le (by linarith) hp.le).trans_eq
      (Real.mul_rpow (by linarith) hR_pos.le)
  have hrpow_a : (1 + ‖x‖ ^ 2) ^ (-a) ≤ (1 - ε) ^ (-2 * a) * (1 + R ^ 2) ^ (-a) := by
    have hsq_le : (1 - ε) ^ 2 * (1 + R ^ 2) ≤ 1 + ‖x‖ ^ 2 := by
      have h1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      have h2 : ((1 - ε) * R) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [mul_nonneg h1ε_pos.le hR_pos.le]
      nlinarith
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos (sq_pos_of_pos h1ε_pos) (by positivity)) hsq_le
      (neg_nonpos.mpr ha)).trans_eq ?_
    rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast (1 - ε) 2,
      ← Real.rpow_mul h1ε_pos.le]; congr 2; push_cast; ring
  calc u x ≤ b' * (‖x‖ ^ p * (1 + ‖x‖ ^ 2) ^ (-a)) := hu_le_b'
    _ ≤ b' * ((1 + ε) ^ p * R ^ p * ((1 - ε) ^ (-2 * a) * (1 + R ^ 2) ^ (-a))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpow_p hrpow_a (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hR_pos.le _)))
          hb'_pos.le
    _ = (b' * (1 + ε) ^ p * (1 - ε) ^ (-2 * a)) * (R ^ p * (1 + R ^ 2) ^ (-a)) := by ring
    _ ≤ (Φ * Λ) * (R ^ p * (1 + R ^ 2) ^ (-a)) := mul_le_mul_of_nonneg_right hfac_le
        (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (Real.rpow_nonneg (by positivity) _))
    _ = Φ * Λ * R ^ p * (1 + R ^ 2) ^ (-a) := by ring

end AsymptoticLemBounds

/-! ### Section 2: Remark 1 Asymptotic Weight Divergence -/

section Remark1

/-- **Remark 1** (TeX lines 2189–2191): whenever `2 * α / (3 - β - γ) < lemExp β m q γ` (with
`β + γ < 3` and `0 ≤ α`), the asymptotic LEM weight $r \mapsto r^{p^*} (1 + r^2)^{-\alpha /
(3 - \beta - \gamma)}$ diverges to $+\infty$. Contrast with
`lemAsymptoticWeight_tendsto_zero_of_alpha_five_halves` (`RadialParameters.lean`,
Erratum 2), where $\alpha = 5/2$ violates $\alpha < (4 - \beta)/2$, driving the weight to $0$. -/
theorem lemAsymptoticWeight_tendsto_atTop {β m q γ α : ℝ} (hβγ : β + γ < 3) (hα0 : 0 ≤ α)
    (hα_exp : 2 * α / (3 - β - γ) < lemExp β m q γ) :
    Tendsto (fun r : ℝ ↦ r ^ lemExp β m q γ * (1 + r ^ 2) ^ (-α / (3 - β - γ)))
      atTop atTop := by
  set p : ℝ := lemExp β m q γ; set a : ℝ := α / (3 - β - γ)
  have h2a_lt : 2 * a < p := by rwa [show 2 * a = 2 * α / (3 - β - γ) by dsimp [a]; ring]
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (sub_pos.mpr h2a_lt)).const_mul_atTop
    (Real.rpow_pos_of_pos two_pos (-a)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hrpow_le : (2 : ℝ) ^ (-a) * r ^ (-2 * a) ≤ (1 + r ^ 2) ^ (-a) := by
    rw [show -2 * a = (2 : ℕ) * (-a) by push_cast; ring, Real.rpow_mul hr_pos.le,
      Real.rpow_natCast, ← Real.mul_rpow two_pos.le (sq_nonneg r)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
      (neg_nonpos.mpr (div_nonneg hα0 (by linarith)))
  rw [show -α / (3 - β - γ) = -a by dsimp [a]; ring,
    show (2 : ℝ) ^ (-a) * r ^ (p - 2 * a) = r ^ p * ((2 : ℝ) ^ (-a) * r ^ (-2 * a)) by
      rw [sub_eq_add_neg, Real.rpow_add hr_pos]; ring]
  exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hr_pos.le p)

/-- **Remark 1 under guarded Table 1 hypotheses**: the guarded Table 1 bounds (`0 ≤ α`,
`α < (4 - β) / 2`, `α < (4 - β - m) * (3 - β - γ) / (2 * (3 - β - m))`, `0 ≤ q`,
`m + q + β < 3`, `β + γ < 3`) imply `2 * α / (3 - β - γ) < lemExp β m q γ`, hence divergence to
`atTop`. Contrast with `lemAsymptoticWeight_tendsto_zero_of_alpha_five_halves` (Erratum 2). -/
theorem lemAsymptoticWeight_tendsto_atTop_of_table1 {β m q γ α : ℝ} (hq : 0 ≤ q)
    (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hα0 : 0 ≤ α) (hα_half : α < (4 - β) / 2)
    (hα_grad : α < (4 - β - m) * (3 - β - γ) / (2 * (3 - β - m))) :
    Tendsto (fun r : ℝ ↦ r ^ lemExp β m q γ * (1 + r ^ 2) ^ (-α / (3 - β - γ)))
      atTop atTop := by
  have hden : 0 < 3 - β - γ := by linarith
  have hden_m : 0 < 3 - β - m := by linarith
  have hα_lem2 : 2 * α / (3 - β - γ) < lemExp2 β γ := by
    rw [lemExp2_def]; exact div_lt_div_of_pos_right (by linarith) hden
  have hα_grad1 : 2 * α / (3 - β - γ) < (4 - β - m) / (3 - β - m) := by
    rw [div_lt_div_iff₀ hden hden_m]
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * (3 - β - m))).mp hα_grad]
  have hα_grad2 : 2 * α / (3 - β - γ) < gradExp β m q :=
    hα_grad1.trans_le <| by
      rw [gradExp_def]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  exact lemAsymptoticWeight_tendsto_atTop hβγ hα0 (lt_min hα_grad2 hα_lem2)

end Remark1

/-! ### Section 3: Theorem 14 (Generalized Lane–Emden–Matukuma Liouville Theorems) -/

section Theorem14

private lemma IsActiveModelCoeff.modelValueExp_eq {kind : HamiltonianKind} {c q : ℝ}
    (hc : IsActiveModelCoeff kind c q) : modelValueExp kind = q := by
  cases kind with
  | gradPower => rw [modelValueExp_gradPower, ((isActiveModelCoeff_gradPower c q).mp hc).1]
  | negValueGrad q' =>
    rw [modelValueExp_negValueGrad, ((isActiveModelCoeff_negValueGrad q' c q).mp hc).1]
  | posValueGrad q' =>
    rw [modelValueExp_posValueGrad, ((isActiveModelCoeff_posValueGrad q' c q).mp hc).1]

private lemma continuous_lemCoeff2Base (γ β : ℝ) (hβγ : β + γ < 3) :
    Continuous (fun t : ℝ ↦ lemCoeff2Base t γ β) := by
  rw [funext fun t ↦ lemCoeff2Base_eq t γ β]
  exact ((continuous_id.mul continuous_const).div_const _).rpow_const fun _ ↦
    Or.inr (one_div_pos.mpr (by linarith)).le

private lemma exists_lem_lam_choice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {F_coeff : ℝ → ℝ → ℝ} (hcont : Continuous fun t ↦ F_coeff t 0)
    {u w : E → ℝ} {γ lam_top : ℝ} (hγ : 0 ≤ γ) (hlam_top : 0 < lam_top)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / w x : ℝ) : EReal)) (Bornology.cobounded E) <
      (F_coeff lam_top γ : EReal)) :
    ∃ lam' : ℝ, 0 < lam' ∧ ((0 < γ ∧ lam' = lam_top) ∨ (γ = 0 ∧ lam' < lam_top)) ∧
      Filter.limsup (fun x : E ↦ ((u x / w x : ℝ) : EReal)) (Bornology.cobounded E) <
        (F_coeff lam' γ : EReal) := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · have := NormedSpace.cobounded_neBot ℝ E
    obtain ⟨b, hb_lt, hb_ev⟩ := (limsup_ereal_lt_iff _ (F_coeff lam_top 0)).mp hlim
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (F_coeff lam_top 0 - b) (sub_pos.mpr hb_lt)
    set lam' : ℝ := max (lam_top / 2) (lam_top - δ / 2)
    have hlam'_lt : lam' < lam_top := max_lt (half_lt_self hlam_top) (by linarith)
    have hb_lam' : b < F_coeff lam' 0 := by
      have h := hδ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlam'_lt)]
        linarith [le_max_right (lam_top / 2) (lam_top - δ / 2), half_lt_self hδ_pos])
      rw [Real.dist_eq, abs_lt] at h; linarith [h.1]
    exact ⟨lam', (half_pos hlam_top).trans_le (le_max_left _ _), Or.inr ⟨rfl, hlam'_lt⟩,
      (limsup_ereal_lt_iff _ (F_coeff lam' 0)).mpr ⟨b, hb_lam', hb_ev⟩⟩
  · exact ⟨lam_top, hlam_top, Or.inl ⟨hγ_pos, rfl⟩, hlim⟩

private lemma barrier_radius_pos {Φ Λ_R ν R : ℝ} (hΦ : Φ ∈ Ioo (0 : ℝ) 1) (hΛ : 0 < Λ_R)
    (hν : 0 < ν) (hR : 0 < R) :
    let d_R := Φ * Λ_R * R ^ ν
    0 < 1 - Φ ^ (1 / ν) ∧ (d_R / Λ_R) ^ (1 / ν) = R * Φ ^ (1 / ν) ∧
      R - (d_R / Λ_R) ^ (1 / ν) = R * (1 - Φ ^ (1 / ν)) ∧ 0 < R - (d_R / Λ_R) ^ (1 / ν) := by
  have hdiv : Φ * Λ_R * R ^ ν / Λ_R = Φ * R ^ ν := by field_simp [hΛ.ne']
  have h1Φ : 0 < 1 - Φ ^ (1 / ν) :=
    sub_pos.mpr (Real.rpow_lt_one hΦ.1.le hΦ.2 (one_div_pos.mpr hν))
  have hrad : (Φ * R ^ ν) ^ (1 / ν) = R * Φ ^ (1 / ν) := by
    rw [Real.mul_rpow hΦ.1.le (Real.rpow_nonneg hR.le ν), ← Real.rpow_mul hR.le,
      mul_one_div_cancel hν.ne', Real.rpow_one, mul_comm]
  dsimp only; rw [hdiv, hrad]
  have hdiff : R - R * Φ ^ (1 / ν) = R * (1 - Φ ^ (1 / ν)) := by ring
  exact ⟨h1Φ, rfl, hdiff, hdiff ▸ mul_pos hR h1Φ⟩

private lemma frontier_ball_subset_sphere' {E : Type*} [NormedAddCommGroup E] (x₀ : E) (R : ℝ) :
    frontier (ball x₀ R) ⊆ Metric.sphere x₀ R := fun _ hx ↦ by
  rw [frontier, isOpen_ball.interior_eq] at hx
  exact mem_sphere_iff_norm.mpr (le_antisymm
    (mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hx.1))
    (not_lt.mp (hx.2 ∘ mem_ball_iff_norm.mpr)))

private lemma shiftedLemWeight_continuous {E : Type*} [NormedAddCommGroup E] (x₀ : E)
    (ρ α : ℝ) : Continuous (shiftedLemWeight x₀ ρ α) := by
  rw [funext fun x ↦ shiftedLemWeight_def x₀ ρ α x]
  exact (continuous_const.add (((continuous_norm.comp
    (continuous_id.sub continuous_const)).sub continuous_const).pow 2)).rpow_const fun x ↦
    Or.inl (by positivity : 1 + (‖x - x₀‖ - ρ) ^ 2 ≠ 0)

private lemma choose_lem_sphere_radius {E : Type*} [NormedAddCommGroup E] (x₀ x_star : E)
    {P : ℝ → Prop} (ρ ν Φ : ℝ) (hP : ∀ᶠ R in atTop, P R) :
    ∃ R : ℝ, P R ∧ 0 < R ∧ ρ ≤ R ∧ ‖x_star - x₀‖ / (1 - Φ ^ (1 / ν)) ≤ R := by
  obtain ⟨R, hPR, hR⟩ := (hP.and (eventually_ge_atTop
    (max 1 (max ρ (‖x_star - x₀‖ / (1 - Φ ^ (1 / ν))))))).exists
  exact ⟨R, hPR, zero_lt_one.trans_le ((le_max_left _ _).trans hR),
    ((le_max_left _ _).trans (le_max_right _ _)).trans hR,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR⟩

private lemma comparison_lem_barrier_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {kind : HamiltonianKind} {c m β ρ γ α lam_low lam' Λ_R ν R Φ : ℝ}
    (hprop : IsProperModelCoeff kind c) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m)
    (hm_lt : m < 3 - β) (hlam'_pos : 0 < lam')
    (hlam_rel : (0 < γ ∧ lam' = lam_low) ∨ (γ = 0 ∧ lam' < lam_low))
    (hν_pos : 0 < ν) (hΛ_pos : 0 < Λ_R) (hR_pos : 0 < R) (hΦ : Φ ∈ Ioo (0 : ℝ) 1)
    {x₀ x_star : E} {u : E → ℝ} (hu_cont : Continuous u)
    (hu_sub_low : IsFracInftySubsolOn Set.univ β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam_low * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ) u)
    (hVR_sup : IsDirichletSupersolOn (ball x₀ R) β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam' * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ)
      (fun _ ↦ Φ * Λ_R * R ^ ν) (deadCoreBarrier Λ_R ν R (Φ * Λ_R * R ^ ν) x₀))
    (hbdry_u : ∀ x ∈ frontier (ball x₀ R), u x ≤ Φ * Λ_R * R ^ ν)
    (hxR : ‖x_star - x₀‖ / (1 - Φ ^ (1 / ν)) ≤ R) (hu_nn : 0 ≤ u x_star) :
    u x_star = 0 := by
  set d_R : ℝ := Φ * Λ_R * R ^ ν; set V_R : E → ℝ := deadCoreBarrier Λ_R ν R d_R x₀
  obtain ⟨h1Φ_pos, hrad_eq, hdiff_eq, _⟩ := barrier_radius_pos hΦ hΛ_pos hν_pos hR_pos
  have hh_cont : ∀ t : ℝ, Continuous (fun x ↦ t * shiftedLemWeight x₀ ρ α x) :=
    fun _ ↦ continuous_const.mul (shiftedLemWeight_continuous x₀ ρ α)
  have hcomp : ∀ x ∈ closure (ball x₀ R), u x ≤ V_R x := by
    rw [isDirichletSupersolOn_iff] at hVR_sup
    rcases hlam_rel with ⟨hγ_pos, rfl⟩ | ⟨rfl, hlam'_lt⟩
    · refine comparison_of_strictMonoOn_nonneg isOpen_ball isBounded_ball hprop hβ0 hβ2 hm0 hm_lt
        (show ContinuousOn (Function.uncurry fun x r ↦
            lam' * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ) (ball x₀ R ×ˢ Set.univ) from
          ((continuous_const.mul ((shiftedLemWeight_continuous x₀ ρ α).comp continuous_fst)).mul
            ((continuous_snd.max continuous_const).rpow_const fun _ ↦
              Or.inr hγ_pos.le)).continuousOn)
        (fun x _ _ hr₁ _ hr₂ hlt ↦ by
          rw [max_eq_left hr₁, max_eq_left hr₂]
          exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁ hlt hγ_pos)
            (mul_pos hlam'_pos (shiftedLemWeight_pos x₀ ρ α x)))
        (h₁ := fun _ ↦ 0) (h₂ := fun _ ↦ 0) continuousOn_const continuousOn_const
        (fun _ _ ↦ le_rfl) hu_cont.continuousOn.upperSemicontinuousOn hVR_sup.1
        (by simpa only [add_zero] using hu_sub_low.mono isOpen_ball (subset_univ _))
        (by simpa only [add_zero] using hVR_sup.2.2)
        (fun x _ ↦ deadCoreBarrier_nonneg hΛ_pos.le ν R d_R x₀ x)
        (fun x hx ↦ (hbdry_u x hx).trans (hVR_sup.2.1 x hx))
    · exact comparison_of_strict_forcing isOpen_ball isBounded_ball hprop hβ0 hβ2 hm0 hm_lt
        zero_lt_one (f := fun _ _ ↦ (0 : ℝ)) continuousOn_const (fun _ _ ↦ monotone_const)
        (h₁ := fun x ↦ lam_low * shiftedLemWeight x₀ ρ α x)
        (h₂ := fun x ↦ lam' * shiftedLemWeight x₀ ρ α x)
        (hh_cont lam_low).continuousOn (hh_cont lam').continuousOn
        (fun x _ ↦ mul_lt_mul_of_pos_right hlam'_lt (shiftedLemWeight_pos x₀ ρ α x))
        hu_cont.continuousOn.upperSemicontinuousOn hVR_sup.1
        (by simpa only [mul_zero, add_zero, Real.rpow_zero, mul_one] using
          hu_sub_low.mono isOpen_ball (subset_univ _))
        (by simpa only [mul_zero, add_zero, Real.rpow_zero, mul_one] using hVR_sup.2.2)
        (fun x hx ↦ (hbdry_u x hx).trans (hVR_sup.2.1 x hx))
  have hx_cb : x_star ∈ closedBall x₀ (R - (d_R / Λ_R) ^ (1 / ν)) := by
    rw [mem_closedBall, dist_eq_norm, hdiff_eq]; exact (div_le_iff₀ h1Φ_pos).mp hxR
  have hx_ball : x_star ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm]
    linarith [mem_closedBall_iff_norm.mp hx_cb,
      show 0 < (d_R / Λ_R) ^ (1 / ν) from hrad_eq ▸ mul_pos hR_pos (Real.rpow_pos_of_pos hΦ.1 _)]
  linarith [hcomp x_star (subset_closure hx_ball),
    deadCoreBarrier_eq_zero_of_mem_closedBall Λ_R hν_pos.ne' R d_R hx_cb]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- **Theorem 14 (subsolution form, `\label{theo: Liouville-type result - III}`)**: every
nonnegative entire viscosity subsolution $u$ of
$\Delta_\infty^\beta u \ge c H(u, \nabla u) + \lambda \, \mathrm{weight}(x) (u^+)^\gamma$
with $\mathrm{weight}(x) \ge a_1 [1 + (\|x - x_0\| - \rho)^2]^{-\alpha}$ ($a_1 > 0$) and
strict asymptotic LEM growth bound `< lemCoeff |c| (lam * a₁) β m q γ` vanishes identically
(Erratum 4 replaces the preprint's upper bound by this lower bound). -/
theorem liouville_lem_subsol {kind : HamiltonianKind} {c m q β ρ lam γ α a₁ : ℝ}
    (hc : IsActiveModelCoeff kind c q) (hm0 : 0 ≤ m) (hq0 : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hρ : 0 ≤ ρ) (hlam : 0 < lam) (hγ : 0 ≤ γ)
    (hβγ : β + γ < 3) (hα : 0 ≤ α) (ha₁ : 0 < a₁) {x₀ : E} {weight u : E → ℝ}
    (hweight : ∀ x : E, a₁ * shiftedLemWeight x₀ ρ α x ≤ weight x) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sub : IsFracInftySubsolOn Set.univ β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * weight x * (max r 0) ^ γ) u)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / (‖x‖ ^ lemExp β m q γ *
      (1 + ‖x‖ ^ 2) ^ (-α / (3 - β - γ))) : ℝ) : EReal)) (Bornology.cobounded E) <
      (lemCoeff |c| (lam * a₁) β m q γ : EReal)) :
    ∀ x : E, u x = 0 := by
  have hprop := hc.isProperModelCoeff hq0; have hgrad := hc.gradPower_nonneg
  have hc_pos := hc.abs_coeff_pos; have hq_eq := hc.modelValueExp_eq
  have hlam_a₁ : 0 < lam * a₁ := mul_pos hlam ha₁
  have hu_sub_low : IsFracInftySubsolOn Set.univ β (fun x r p ↦ c * modelHamiltonian kind m r p +
      (lam * a₁) * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ) u :=
    hu_sub.mono_forcing fun x _ _ ↦ add_le_add_right (mul_le_mul_of_nonneg_right
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hweight x) hlam.le)
      (Real.rpow_nonneg (le_max_right _ 0) γ)) _
  have hu_cont : Continuous u := continuous_of_nonneg_fracInftySubsolOn_zero hβ0 hβ2 hu_nn <|
    hu_sub_low.mono_forcing fun x _ p ↦ add_nonneg (nonneg_mul_modelHamiltonian hprop hgrad m _ p)
      (mul_nonneg (mul_nonneg hlam_a₁.le (shiftedLemWeight_pos x₀ ρ α x).le)
        (Real.rpow_nonneg (le_max_right _ 0) γ))
  have hcont_coeff : Continuous (fun t : ℝ ↦ lemCoeff |c| t β m q 0) := by
    rw [funext fun t ↦ lemCoeff_def |c| t β m q 0]; split_ifs
    exacts [continuous_const, continuous_lemCoeff2Base 0 β (by linarith)]
  obtain ⟨lam', hlam'_pos, hlam_rel, hlim'⟩ := exists_lem_lam_choice
    (F_coeff := fun t g ↦ lemCoeff |c| t β m q g) hcont_coeff hγ hlam_a₁ hlim
  set ν : ℝ := lemExp β m q γ
  have hν_pos : 0 < ν := zero_lt_one.trans (one_lt_lemExp hq0 hmqβ hβγ (by linarith))
  have hcoeff_pos := lemCoeff_pos hc_pos hlam'_pos hq0 hmqβ hβγ (by linarith)
  have ha_nn : 0 ≤ α / (3 - β - γ) := div_nonneg hα (by linarith)
  obtain ⟨Φ, hΦ_mem, hΦ_ev⟩ := exists_factor_sphere_le_lem x₀ hcoeff_pos hν_pos ha_nn
    (by simpa only [neg_div] using hlim')
  intro x_star
  obtain ⟨R, hR_sph, hR_pos, hρR, hxR⟩ := choose_lem_sphere_radius x₀ x_star ρ ν Φ hΦ_ev
  set Λ_R : ℝ := lemChi β m q γ α R * lemCoeff |c| lam' β m q γ
  have hΛ_pos : 0 < Λ_R := mul_pos (lemChi_pos β m q γ α R) hcoeff_pos
  have hd_nn : 0 ≤ Φ * Λ_R * R ^ ν :=
    mul_nonneg (mul_nonneg hΦ_mem.1.le hΛ_pos.le) (Real.rpow_nonneg hR_pos.le ν)
  have hρ_bar := (barrier_radius_pos hΦ_mem hΛ_pos hν_pos hR_pos).2.2.2
  have hVR_sup : IsDirichletSupersolOn (ball x₀ R) β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam' * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ)
      (fun _ ↦ Φ * Λ_R * R ^ ν) (deadCoreBarrier Λ_R ν R (Φ * Λ_R * R ^ ν) x₀) := by
    have hsup := deadCoreBarrier_lem_global_isDirichletSupersolOn (E := E) hprop hgrad
      (abs_pos.mp hc_pos) hlam'_pos (by rwa [hq_eq]) hβγ (by linarith) hα hρ hρR
      hd_nn (by rwa [hq_eq]) x₀
    dsimp only at hsup; rwa [hq_eq] at hsup
  have hbdry_u : ∀ x ∈ frontier (ball x₀ R), u x ≤ Φ * Λ_R * R ^ ν := fun x hx ↦ by
    have hux := hR_sph x (frontier_ball_subset_sphere' x₀ R hx); rw [← neg_div] at hux
    dsimp [Λ_R]; rw [lemChi_def]; split_ifs
    · rw [one_mul]
      refine hux.trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hΦ_mem.1.le hcoeff_pos.le)
        (Real.rpow_nonneg hR_pos.le ν)) ?_)
      rw [neg_div]; exact one_add_sq_neg_rpow_le_one ha_nn
    · exact hux.trans_eq (by ring)
  exact comparison_lem_barrier_zero hprop hβ0 hβ2 hm0 (by linarith) hlam'_pos hlam_rel
    hν_pos hΛ_pos hR_pos hΦ_mem hu_cont hu_sub_low hVR_sup hbdry_u hxR (hu_nn x_star)

/-- **Theorem 14 (`\label{theo: Liouville-type result - III}`)**: viscosity-solution version of
`liouville_lem_subsol`. -/
theorem liouville_lem {kind : HamiltonianKind} {c m q β ρ lam γ α a₁ : ℝ}
    (hc : IsActiveModelCoeff kind c q) (hm0 : 0 ≤ m) (hq0 : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hρ : 0 ≤ ρ) (hlam : 0 < lam) (hγ : 0 ≤ γ)
    (hβγ : β + γ < 3) (hα : 0 ≤ α) (ha₁ : 0 < a₁) {x₀ : E} {weight u : E → ℝ}
    (hweight : ∀ x : E, a₁ * shiftedLemWeight x₀ ρ α x ≤ weight x) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sol : IsFracInftySolOn Set.univ β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * weight x * (max r 0) ^ γ) u)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / (‖x‖ ^ lemExp β m q γ *
      (1 + ‖x‖ ^ 2) ^ (-α / (3 - β - γ))) : ℝ) : EReal)) (Bornology.cobounded E) <
      (lemCoeff |c| (lam * a₁) β m q γ : EReal)) :
    ∀ x : E, u x = 0 :=
  liouville_lem_subsol hc hm0 hq0 hmqβ hβ0 hβ2 hρ hlam hγ hβγ hα ha₁ hweight hu_nn
    (isFracInftySolOn_iff.mp hu_sol).1 hlim

/-- **Theorem 14 pure-potential (`c = 0`) subsolution companion**: every nonnegative entire
viscosity subsolution of $\Delta_\infty^\beta u \ge \lambda \, \mathrm{weight}(x) (u^+)^\gamma$
with $\mathrm{weight} \ge a_1 \, \mathrm{shiftedLemWeight}$ and asymptotic growth strictly below
`lemCoeff2Base (lam * a₁) γ β` vanishes identically. -/
theorem liouville_lem_pure_subsol {β ρ lam γ α a₁ : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hρ : 0 ≤ ρ)
    (hlam : 0 < lam) (hγ : 0 ≤ γ) (hβγ : β + γ < 3) (hα : 0 ≤ α) (ha₁ : 0 < a₁)
    {x₀ : E} {weight u : E → ℝ}
    (hweight : ∀ x : E, a₁ * shiftedLemWeight x₀ ρ α x ≤ weight x) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sub : IsFracInftySubsolOn Set.univ β
      (fun x r _ ↦ lam * weight x * (max r 0) ^ γ) u)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / (‖x‖ ^ lemExp2 β γ *
      (1 + ‖x‖ ^ 2) ^ (-α / (3 - β - γ))) : ℝ) : EReal)) (Bornology.cobounded E) <
      (lemCoeff2Base (lam * a₁) γ β : EReal)) :
    ∀ x : E, u x = 0 := by
  have hlam_a₁ : 0 < lam * a₁ := mul_pos hlam ha₁
  have hu_sub_low : IsFracInftySubsolOn Set.univ β
      (fun x r _ ↦ (lam * a₁) * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ) u :=
    hu_sub.mono_forcing fun x _ _ ↦ mul_le_mul_of_nonneg_right
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hweight x) hlam.le)
      (Real.rpow_nonneg (le_max_right _ 0) γ)
  have hu_cont : Continuous u := continuous_of_nonneg_fracInftySubsolOn_zero hβ0 hβ2 hu_nn <|
    hu_sub_low.mono_forcing fun x _ _ ↦ mul_nonneg
      (mul_nonneg hlam_a₁.le (shiftedLemWeight_pos x₀ ρ α x).le)
      (Real.rpow_nonneg (le_max_right _ 0) γ)
  obtain ⟨lam', hlam'_pos, hlam_rel, hlim'⟩ := exists_lem_lam_choice
    (F_coeff := fun t g ↦ lemCoeff2Base t g β) (continuous_lemCoeff2Base 0 β (by linarith))
    hγ hlam_a₁ hlim
  set ν : ℝ := lemExp2 β γ
  have hν_pos : 0 < ν := zero_lt_one.trans (one_lt_lemExp2 hβγ (by linarith))
  have hbase_pos := lemCoeff2Base_pos hlam'_pos hβγ (by linarith)
  have ha_nn : 0 ≤ α / (3 - β - γ) := div_nonneg hα (by linarith)
  obtain ⟨Φ, hΦ_mem, hΦ_ev⟩ := exists_factor_sphere_le_lem x₀ hbase_pos hν_pos ha_nn
    (by simpa only [neg_div] using hlim')
  intro x_star
  obtain ⟨R, hR_sph, hR_pos, hρR, hxR⟩ := choose_lem_sphere_radius x₀ x_star ρ ν Φ hΦ_ev
  set Λ_R : ℝ := lemCoeff2 lam' R γ β α
  have hΛ_pos : 0 < Λ_R := lemCoeff2_pos hlam'_pos hβγ (by linarith)
  have hd_nn : 0 ≤ Φ * Λ_R * R ^ ν :=
    mul_nonneg (mul_nonneg hΦ_mem.1.le hΛ_pos.le) (Real.rpow_nonneg hR_pos.le ν)
  have hρ_bar := (barrier_radius_pos hΦ_mem hΛ_pos hν_pos hR_pos).2.2.2
  have hVR_sup : IsDirichletSupersolOn (ball x₀ R) β
      (fun x r p ↦ (0 : ℝ) * modelHamiltonian .gradPower 0 r p +
        lam' * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ)
      (fun _ ↦ Φ * Λ_R * R ^ ν) (deadCoreBarrier Λ_R ν R (Φ * Λ_R * R ^ ν) x₀) := by
    simpa only [zero_mul, zero_add] using deadCoreBarrier_lem_pure_global_isDirichletSupersolOn
      hlam'_pos hβγ (by linarith) hα hρ hρR hd_nn hρ_bar x₀
  have hbdry_u : ∀ x ∈ frontier (ball x₀ R), u x ≤ Φ * Λ_R * R ^ ν := fun x hx ↦
    (hR_sph x (frontier_ball_subset_sphere' x₀ R hx)).trans_eq
      (by dsimp [Λ_R]; rw [lemCoeff2_def, ← neg_div]; ring)
  exact comparison_lem_barrier_zero (isProperModelCoeff_gradPower 0) hβ0 hβ2 le_rfl (by linarith)
    hlam'_pos hlam_rel hν_pos hΛ_pos hR_pos hΦ_mem hu_cont
    (by simpa only [zero_mul, zero_add] using hu_sub_low) hVR_sup hbdry_u hxR (hu_nn x_star)

/-- **Theorem 14 pure-potential (`c = 0`) viscosity-solution companion**. -/
theorem liouville_lem_pure {β ρ lam γ α a₁ : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hρ : 0 ≤ ρ)
    (hlam : 0 < lam) (hγ : 0 ≤ γ) (hβγ : β + γ < 3) (hα : 0 ≤ α) (ha₁ : 0 < a₁)
    {x₀ : E} {weight u : E → ℝ}
    (hweight : ∀ x : E, a₁ * shiftedLemWeight x₀ ρ α x ≤ weight x) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_sol : IsFracInftySolOn Set.univ β
      (fun x r _ ↦ lam * weight x * (max r 0) ^ γ) u)
    (hlim : Filter.limsup (fun x : E ↦ ((u x / (‖x‖ ^ lemExp2 β γ *
      (1 + ‖x‖ ^ 2) ^ (-α / (3 - β - γ))) : ℝ) : EReal)) (Bornology.cobounded E) <
      (lemCoeff2Base (lam * a₁) γ β : EReal)) :
    ∀ x : E, u x = 0 :=
  liouville_lem_pure_subsol hβ0 hβ2 hρ hlam hγ hβγ hα ha₁ hweight hu_nn
    (isFracInftySolOn_iff.mp hu_sol).1 hlim

end Theorem14

/-! ### Section 4: Supersolution Counterexample, Formalization Note 4 Disproof, and Witnesses -/

section CounterexamplesAndWitnesses

private lemma grad_const_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c₀ : ℝ) (x : E) : ∇ (fun _ : E ↦ c₀) x = 0 := by simp [gradient]

private lemma hess_const_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c₀ : ℝ) (x : E) : TauCeti.hessianOperator (fun _ : E ↦ c₀) x = 0 := by
  rw [← TauCeti.fderiv_gradient, show (∇ fun _ : E ↦ c₀) = 0 from funext (grad_const_zero c₀)]
  simp

private lemma limsup_const_div_lem_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (c₀ : ℝ) {β m q γ α : ℝ} (hβγ : β + γ < 3) (hα0 : 0 ≤ α)
    (hα_exp : 2 * α / (3 - β - γ) < lemExp β m q γ) :
    Filter.limsup (fun x : E ↦ ((c₀ / (‖x‖ ^ lemExp β m q γ *
      (1 + ‖x‖ ^ 2) ^ (-α / (3 - β - γ))) : ℝ) : EReal)) (Bornology.cobounded E) = 0 := by
  have := NormedSpace.cobounded_neBot ℝ E
  have hden : Tendsto (fun x : E ↦ ‖x‖ ^ lemExp β m q γ * (1 + ‖x‖ ^ 2) ^ (-α / (3 - β - γ)))
      (Bornology.cobounded E) atTop :=
    (lemAsymptoticWeight_tendsto_atTop hβγ hα0 hα_exp).comp tendsto_norm_cobounded_atTop
  simpa [Function.comp_def] using
    ((continuous_coe_real_ereal.tendsto (0 : ℝ)).comp
      (tendsto_const_nhds.div_atTop hden)).limsup_eq

/-- **Supersolution counterexample**: for any $c_0 > 0$ and nonnegative weight, $u \equiv c_0$ is
an entire LEM supersolution with asymptotic ratio `0 < lemCoeff |c| lam β m q γ`, showing
`IsFracInftySubsolOn` cannot be weakened to `IsFracInftySupersolOn` in Theorem 14. -/
theorem const_isFracInftySupersolOn_lem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {kind : HamiltonianKind} {c m q β lam γ α c₀ : ℝ}
    (hc : IsActiveModelCoeff kind c q) (hq0 : 0 ≤ q) (hmqβ : m + q + β < 3) (hlam : 0 < lam)
    (hγ : -1 < γ) (hβγ : β + γ < 3) (hα : 0 ≤ α)
    (hα_exp : 2 * α / (3 - β - γ) < lemExp β m q γ) (hc₀ : 0 < c₀)
    {weight : E → ℝ} (hweight : ∀ x : E, 0 ≤ weight x) :
    IsFracInftySupersolOn Set.univ β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * weight x * (max r 0) ^ γ)
      (fun _ ↦ c₀) ∧
    Filter.limsup (fun x : E ↦ ((c₀ / (‖x‖ ^ lemExp β m q γ *
      (1 + ‖x‖ ^ 2) ^ (-α / (3 - β - γ))) : ℝ) : EReal)) (Bornology.cobounded E) = 0 ∧
    (0 : EReal) < (lemCoeff |c| lam β m q γ : EReal) ∧
    ¬ ∀ x : E, (fun _ : E ↦ c₀) x = 0 := by
  refine ⟨isFracInftySupersolOn_of_contDiffOn isOpen_univ contDiffOn_const fun x _ ↦ ?_,
    limsup_const_div_lem_eq_zero (E := E) c₀ hβγ hα hα_exp,
    EReal.coe_lt_coe_iff.mpr (lemCoeff_pos hc.abs_coeff_pos hlam hq0 hmqβ hβγ hγ),
    fun h ↦ hc₀.ne' (h 0)⟩
  rw [grad_const_zero, hess_const_zero,
    show fracInftyLowerJet β (0 : E) (0 : E →L[ℝ] E) = 0 by
      rcases eq_or_ne β 2 with rfl | hβ <;> simp [*]]
  exact add_nonneg
    (nonneg_mul_modelHamiltonian (hc.isProperModelCoeff hq0) hc.gradPower_nonneg m c₀ 0)
    (mul_nonneg (mul_nonneg hlam.le (hweight x)) (Real.rpow_nonneg (le_max_right c₀ 0) γ))

/-- **Formalization Note 4 disproof for Theorem 14**: on `EuclideanSpace ℝ (Fin 2)` with parameters
$(\beta, c, m, q, \lambda, \gamma, \alpha, \rho) = (1, 1, 1, 0, 1, 1, 1/4, 1)$ (satisfying all
guarded Table 1 bounds since $1/4 < 1 < 3/2$), `weight ≡ 0` satisfies $0 \le \mathrm{weight}(x)
\le 1 \cdot [1 + (\|x\| - 1)^2]^{-1/4}$, yet $u \equiv 1$ is a nonnegative entire viscosity
solution with `limsup = 0 < lemCoeff 1 1 1 1 0 1` and `u 0 ≠ 0`. Thus Theorem 14 requires a
coercivity lower bound `a₁ * shiftedLemWeight ≤ weight`. -/
theorem liouville_lem_fails_of_upper_bound_weight :
    let weight : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    (∀ x, 0 ≤ weight x ∧
        weight x ≤ 1 * shiftedLemWeight (0 : EuclideanSpace ℝ (Fin 2)) 1 (1 / 4) x) ∧
      (∀ x, 0 ≤ u x) ∧
      IsFracInftySolOn Set.univ 1
        (fun x r p ↦ 1 * modelHamiltonian .gradPower 1 r p +
          1 * weight x * (max r 0) ^ (1 : ℝ)) u ∧
      Filter.limsup (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((u x / (‖x‖ ^ lemExp 1 1 0 1 *
          (1 + ‖x‖ ^ 2) ^ (-(1 / 4 : ℝ) / (3 - 1 - 1))) : ℝ) : EReal))
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) <
          (lemCoeff |(1 : ℝ)| 1 1 1 0 1 : EReal) ∧
      u 0 ≠ 0 := by
  intro weight u
  have hα_exp : 2 * (1 / 4 : ℝ) / (3 - 1 - 1) < lemExp 1 1 0 1 := by
    norm_num [lemExp_def, gradExp_def, lemExp2_def]
  have hconst := const_isFracInftySupersolOn_lem (E := EuclideanSpace ℝ (Fin 2))
    (kind := .gradPower) (c := 1) (m := 1) (q := 0) (β := 1) (lam := 1) (γ := 1) (α := 1 / 4)
    (c₀ := 1) (by simp) le_rfl (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
    hα_exp one_pos (weight := weight) (fun _ ↦ le_rfl)
  have hsub : IsFracInftySubsolOn Set.univ 1
      (fun x r p ↦ 1 * modelHamiltonian .gradPower 1 r p +
        1 * weight x * (max r 0) ^ (1 : ℝ)) u :=
    isFracInftySubsolOn_of_contDiffOn isOpen_univ contDiffOn_const fun x _ ↦ by
      rw [grad_const_zero, hess_const_zero, fracInftyUpperJet_eq_fracInftyJet_of_ne (by norm_num),
        fracInftyJet_zero_left]
      simp [weight, gradPowerHamiltonian_def]
  exact ⟨fun x ↦ ⟨le_rfl, mul_nonneg zero_le_one (shiftedLemWeight_pos _ 1 (1 / 4) x).le⟩,
    fun _ ↦ zero_le_one, isFracInftySolOn_iff.mpr ⟨hsub, hconst.1⟩,
    by rw [hconst.2.1]; exact hconst.2.2.1, one_ne_zero⟩

private lemma isFracInftySolOn_zero_lem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {kind : HamiltonianKind} {c m β lam γ : ℝ} (hm : 0 < m) (hγ : 0 < γ)
    (weight : E → ℝ) :
    IsFracInftySolOn Set.univ β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * weight x * (max r 0) ^ γ)
      (fun _ ↦ 0) := by
  refine isFracInftySolOn_of_contDiffOn isOpen_univ contDiffOn_const ?_ ?_ <;> intro x _
  all_goals
    have hmod0 : modelHamiltonian kind m 0 (0 : E) = 0 := by
      cases kind <;> simp [gradPowerHamiltonian_def, Real.zero_rpow hm.ne']
    rw [grad_const_zero, hess_const_zero, hmod0, mul_zero, zero_add, max_self,
      Real.zero_rpow hγ.ne', mul_zero]
    rcases eq_or_ne β 2 with rfl | hβ <;> simp [*]

private lemma witness_theorem14_osc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {kind : HamiltonianKind} {c q : ℝ}
    (hc : IsActiveModelCoeff kind c q) (hq0 : 0 ≤ q) (hq_lt : 1 + q + 1 < 3) :
    let weight : E → ℝ := fun x ↦ (1 + (Real.sin ‖x‖) ^ 2) * shiftedLemWeight 0 1 (1 / 4) x
    let u : E → ℝ := fun _ ↦ 0
    (∀ x, 1 * shiftedLemWeight (0 : E) 1 (1 / 4) x ≤ weight x) ∧
      (∀ x, 0 ≤ u x) ∧
      IsFracInftySolOn Set.univ 1
        (fun x r p ↦ c * modelHamiltonian kind 1 r p + 1 * weight x * (max r 0) ^ (1 : ℝ)) u ∧
      Filter.limsup (fun x : E ↦ ((u x / (‖x‖ ^ lemExp 1 1 q 1 *
        (1 + ‖x‖ ^ 2) ^ (-(1 / 4 : ℝ) / (3 - 1 - 1))) : ℝ) : EReal)) (Bornology.cobounded E) <
        (lemCoeff |c| (1 * 1) 1 1 q 1 : EReal) ∧
      (∀ x, u x = 0) := by
  intro weight u
  have hw : ∀ x, 1 * shiftedLemWeight (0 : E) 1 (1 / 4) x ≤ weight x := fun x ↦
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (Real.sin ‖x‖)])
      (shiftedLemWeight_pos _ 1 (1 / 4) x).le
  have hsol := isFracInftySolOn_zero_lem (E := E) (kind := kind) (c := c) (β := 1) (lam := 1)
    one_pos one_pos weight
  have hlim : Filter.limsup (fun x : E ↦ ((u x / (‖x‖ ^ lemExp 1 1 q 1 *
      (1 + ‖x‖ ^ 2) ^ (-(1 / 4 : ℝ) / (3 - 1 - 1))) : ℝ) : EReal)) (Bornology.cobounded E) <
      (lemCoeff |c| (1 * 1) 1 1 q 1 : EReal) := by
    have := NormedSpace.cobounded_neBot ℝ E
    simpa [u] using EReal.coe_lt_coe_iff.mpr
      (lemCoeff_pos hc.abs_coeff_pos (by norm_num) hq0 hq_lt (by norm_num) (by norm_num))
  exact ⟨hw, fun _ ↦ le_rfl, hsol, hlim, liouville_lem hc zero_le_one hq0 hq_lt zero_le_one
    (by norm_num) zero_le_one one_pos zero_le_one (by norm_num) (by norm_num) one_pos
    hw (fun _ ↦ le_rfl) hsol hlim⟩

/-- Joint intended-domain non-vacuity witness for Theorem 14 (`liouville_lem`) on
`EuclideanSpace ℝ (Fin 2)` with oscillatory weight
`(1 + (Real.sin ‖x‖) ^ 2) * shiftedLemWeight`. -/
theorem witness_theorem14_R2 :
    let weight : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 + (Real.sin ‖x‖) ^ 2) *
        shiftedLemWeight (0 : EuclideanSpace ℝ (Fin 2)) 1 (1 / 4) x
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    (∀ x, 1 * shiftedLemWeight (0 : EuclideanSpace ℝ (Fin 2)) 1 (1 / 4) x ≤ weight x) ∧
      (∀ x, 0 ≤ u x) ∧
      IsFracInftySolOn Set.univ 1
        (fun x r p ↦ 1 * modelHamiltonian .gradPower 1 r p +
          1 * weight x * (max r 0) ^ (1 : ℝ)) u ∧
      Filter.limsup (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((u x / (‖x‖ ^ lemExp 1 1 0 1 *
          (1 + ‖x‖ ^ 2) ^ (-(1 / 4 : ℝ) / (3 - 1 - 1))) : ℝ) : EReal))
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) <
          (lemCoeff |(1 : ℝ)| (1 * 1) 1 1 0 1 : EReal) ∧
      (∀ x, u x = 0) :=
  witness_theorem14_osc (by simp) le_rfl (by norm_num)

/-- Joint intended-domain non-vacuity witness for Theorem 14 (`liouville_lem`) on
`EuclideanSpace ℝ (Fin 3)` with `.negValueGrad (1 / 2)` (`c = -1`) and oscillatory weight
`(1 + (Real.sin ‖x‖) ^ 2) * shiftedLemWeight`. -/
theorem witness_theorem14_R3 :
    let weight : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (1 + (Real.sin ‖x‖) ^ 2) *
        shiftedLemWeight (0 : EuclideanSpace ℝ (Fin 3)) 1 (1 / 4) x
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    (∀ x, 1 * shiftedLemWeight (0 : EuclideanSpace ℝ (Fin 3)) 1 (1 / 4) x ≤ weight x) ∧
      (∀ x, 0 ≤ u x) ∧
      IsFracInftySolOn Set.univ 1
        (fun x r p ↦ (-1) * modelHamiltonian (.negValueGrad (1 / 2)) 1 r p +
          1 * weight x * (max r 0) ^ (1 : ℝ)) u ∧
      Filter.limsup (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ((u x / (‖x‖ ^ lemExp 1 1 (1 / 2) 1 *
          (1 + ‖x‖ ^ 2) ^ (-(1 / 4 : ℝ) / (3 - 1 - 1))) : ℝ) : EReal))
        (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) <
          (lemCoeff |(-1 : ℝ)| (1 * 1) 1 1 (1 / 2) 1 : EReal) ∧
      (∀ x, u x = 0) :=
  witness_theorem14_osc (by simp) (by norm_num) (by norm_num)

end CounterexamplesAndWitnesses

end Papers.arxiv_2511_16116
