module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24470.SublevelOuter

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Polynomial Lebesgue Measure Bound on the Inner Frequency Sublevel Set

This module proves Lemma 5.2(b) (`\label{l1}`(b)) of `arXiv:2509.24470v1` under standard Lean
axioms: via real-analytic zero extraction on `[0, h₀]` and spherical shell volume bounds in `ℝ^d`,
the inner frequency sublevel set `B_ψ(ρ)` satisfies `m_d(B_ψ(ρ)) ≤ C₀ ρ^β` for `0 < ρ < ρ₀`.

## Main declarations

- `exists_volume_innerSublevelSet_le`: polynomial Lebesgue measure bound on `innerSublevelSet`.

## Source correspondence

Formalizes Lemma 5.2(b) from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`, Section 5,
lines 799–856).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Set Filter
open scoped Topology ENNReal

section InnerSublevelVolume

private lemma finset_prod_lt_prod_of_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [hlt a (Finset.mem_singleton_self a)]
  | cons a t hat hne ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_lt := hlt a (Finset.mem_cons_self a t)
    have ha_pos := hf a (Finset.mem_cons_self a t)
    have ht_pos : 0 < ∏ i ∈ t, f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have ht_lt := ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hlt i (Finset.mem_cons_of_mem hi))
    exact mul_lt_mul'' ha_lt ht_lt ha_pos.le ht_pos.le

private lemma rpow_sub_rpow_le_of_bounds {α h₀ δ a b : ℝ} (hα : 0 < α)
    (hδ_pos : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h₀ + 1)
    (hdiff : b - a ≤ 2 * δ) :
    b ^ α - a ^ α ≤ max (2 ^ α) (2 * α * (h₀ + 1) ^ (α - 1)) * δ ^ min 1 α := by
  rcases le_or_gt α 1 with hα1 | hα1
  · have hmin : min 1 α = α := min_eq_right hα1
    rw [hmin]
    have hsubadd : b ^ α ≤ a ^ α + (b - a) ^ α := by
      have := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hα.le hα1
      rwa [add_sub_cancel] at this
    have hle1 : b ^ α - a ^ α ≤ (2 * δ) ^ α := by
      have hpow := Real.rpow_le_rpow (sub_nonneg.mpr hab) hdiff hα.le
      linarith
    rw [Real.mul_rpow zero_le_two hδ_pos.le] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_pos.le _))
  · have hmin : min 1 α = 1 := min_eq_left hα1.le
    rw [hmin, Real.rpow_one]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [sub_self]
      have hc_pos : 0 ≤ max (2 ^ α) (2 * α * (h₀ + 1) ^ (α - 1)) :=
        le_trans (Real.rpow_pos_of_pos zero_lt_two α).le (le_max_left _ _)
      exact mul_nonneg hc_pos hδ_pos.le
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc a b) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn
      have hdiff_on : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ α) (Set.Ioo a b) := fun t ht ↦
        (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt ht.1).ne')).differentiableAt
          |>.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ α) hlt hcont hdiff_on
      have hc_pos : 0 < c := ha.trans_lt hc.1
      have hc_deriv : deriv (fun t : ℝ ↦ t ^ α) c = α * c ^ (α - 1) :=
        (Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv
      rw [hc_deriv, eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      have hc_pow : c ^ (α - 1) ≤ (h₀ + 1) ^ (α - 1) :=
        Real.rpow_le_rpow hc_pos.le (hc.2.le.trans hb) (by linarith)
      have hstep : b ^ α - a ^ α ≤ (2 * α * (h₀ + 1) ^ (α - 1)) * δ := by
        calc
          b ^ α - a ^ α = α * c ^ (α - 1) * (b - a) := hslope.symm
          _ ≤ α * (h₀ + 1) ^ (α - 1) * (2 * δ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hc_pow hα.le) hdiff
                (sub_nonneg.mpr hab) ?_
              exact mul_nonneg hα.le (Real.rpow_nonneg (ha.trans (hab.trans hb)) _)
          _ = (2 * α * (h₀ + 1) ^ (α - 1)) * δ := by ring
      exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_pos.le)

private lemma volume_shell_le {d : ℕ} (hd : 1 ≤ d) {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    volume {z : EuclideanSpace ℝ (Fin d) | a ≤ ‖z‖ ^ (2 * σ) ∧ ‖z‖ ^ (2 * σ) ≤ b} ≤
      ENNReal.ofReal
        ((Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
          (b ^ ((d : ℝ) / (2 * σ)) - a ^ ((d : ℝ) / (2 * σ)))) := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let r : ℝ := a ^ (1 / (2 * σ))
  let R : ℝ := b ^ (1 / (2 * σ))
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg ha _
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (ha.trans hab) _
  have hrR : r ≤ R := Real.rpow_le_rpow ha hab (by positivity)
  have hsub : {z : EuclideanSpace ℝ (Fin d) | a ≤ ‖z‖ ^ (2 * σ) ∧ ‖z‖ ^ (2 * σ) ≤ b} ⊆
      Metric.closedBall 0 R \ Metric.ball 0 r := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg z) _) hz.2
        (by positivity : 0 ≤ 1 / (2 * σ))
      rwa [← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel (by positivity : 2 * σ ≠ 0),
        Real.rpow_one] at hpow
    · intro hball
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hlt := Real.rpow_lt_rpow (norm_nonneg z) hball (by positivity : 0 < 2 * σ)
      rw [← Real.rpow_mul ha, one_div_mul_cancel (by positivity : 2 * σ ≠ 0),
        Real.rpow_one] at hlt
      exact (not_lt_of_ge hz.1) hlt
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ Metric.closedBall 0 R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR)
  have hdiff_vol :
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 r) =
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) -
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
    measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
  let Vd : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hVd_pos : 0 < Vd :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
  have hR_vol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) =
      ENNReal.ofReal (Vd * b ^ ((d : ℝ) / (2 * σ))) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hR_nonneg,
      ← ENNReal.ofReal_mul (pow_nonneg hR_nonneg d), mul_comm]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha.trans hab), one_div_mul_eq_div]
  have hr_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      ENNReal.ofReal (Vd * a ^ ((d : ℝ) / (2 * σ))) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr_nonneg,
      ← ENNReal.ofReal_mul (pow_nonneg hr_nonneg d), mul_comm]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, one_div_mul_eq_div]
  refine (measure_mono hsub).trans ?_
  rw [hdiff_vol, hR_vol, hr_vol,
    ← ENNReal.ofReal_sub _ (mul_nonneg hVd_pos.le (Real.rpow_nonneg ha _)), ← mul_sub]

private lemma exists_analytic_zero_factorization {H : ℝ → ℝ} (han : AnalyticOnNhd ℝ H Set.univ)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (hHh₀ : H h₀ ≠ 0) :
    ∃ (S : Finset ℝ) (k : ℝ → ℕ) (M₀ : ℝ),
      0 < M₀ ∧
      (∀ x ∈ S, x ∈ Set.Icc 0 h₀ ∧ 1 ≤ k x) ∧
      ∀ ν ∈ Set.Icc 0 h₀, (∏ x ∈ S, |ν - x| ^ k x) * M₀ ≤ |H ν| := by
  classical
  have hZfin : {x ∈ Set.Icc 0 h₀ | H x = 0}.Finite :=
    han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (Set.mem_univ h₀) hHh₀
      isCompact_Icc (Set.subset_univ _)
  let S : Finset ℝ := hZfin.toFinset
  have hmem_S (x : ℝ) : x ∈ S ↔ x ∈ Set.Icc 0 h₀ ∧ H x = 0 := hZfin.mem_toFinset
  have hord_ne_top (x : ℝ) : analyticOrderAt H x ≠ ⊤ := fun htop ↦ by
    have hev : ∀ᶠ z in 𝓝 x, H z = 0 := analyticOrderAt_eq_top.mp htop
    have hfreq : ∃ᶠ z in 𝓝[≠] x, H z = 0 := (hev.filter_mono nhdsWithin_le_nhds).frequently
    exact hHh₀ (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ x) hfreq (Set.mem_univ h₀))
  let k : ℝ → ℕ := fun x ↦ analyticOrderNatAt H x
  have hk_cast (x : ℝ) : (k x : ℕ∞) = analyticOrderAt H x :=
    Nat.cast_analyticOrderNatAt (hord_ne_top x)
  have hk_pos {x : ℝ} (hx : x ∈ S) : 1 ≤ k x := by
    have hne0 : analyticOrderAt H x ≠ 0 :=
      (han x trivial).analyticOrderAt_ne_zero.mpr ((hmem_S x).mp hx).2
    rw [← hk_cast x] at hne0
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hne0)
  obtain ⟨g, hg_an, hH_eq⟩ := han.exists_eq_prod_pow_smul S k fun x _ ↦ (hk_cast x).le
  have hg_ne_zero : ∀ ν ∈ Set.Icc 0 h₀, g ν ≠ 0 := by
    intro ν hν
    by_cases hνS : ν ∈ S
    · let P : ℝ → ℝ := ∏ x ∈ S, fun z : ℝ ↦ (z - x) ^ k x
      have hP_an : AnalyticAt ℝ P ν :=
        Finset.analyticAt_prod S fun x _ ↦ ((analyticAt_id.sub analyticAt_const).pow (k x))
      have hP_ord : analyticOrderAt P ν = (k ν : ℕ∞) := by
        rw [TauCeti.analyticOrderAt_prod
          (fun x _ ↦ (analyticAt_id.sub analyticAt_const).pow (k x)), Finset.sum_eq_single ν]
        · exact analyticOrderAt_centeredMonomial
        · exact fun x _ hxν ↦ analyticOrderAt_eq_zero.mpr
            (Or.inr (pow_ne_zero (k x) (sub_ne_zero.mpr (Ne.symm hxν))))
        · exact fun hnot ↦ absurd hνS hnot
      have hH_prod : H = P * g := by ext z; simpa [P, Finset.prod_apply, smul_eq_mul] using hH_eq z
      have hord_eq : (k ν : ℕ∞) = (k ν : ℕ∞) + analyticOrderAt g ν :=
        (hk_cast ν).trans ((congrArg (analyticOrderAt · ν) hH_prod).trans
          ((analyticOrderAt_mul hP_an (hg_an ν trivial)).trans (by rw [hP_ord])))
      have hg_ord_le : analyticOrderAt g ν ≤ 0 := by
        refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top (k ν))).mp ?_
        rw [zero_add, add_comm]; exact hord_eq.symm.le
      exact (hg_an ν trivial).analyticOrderAt_eq_zero.mp (nonpos_iff_eq_zero.mp hg_ord_le)
    · exact fun hg0 ↦ (fun hz ↦ hνS ((hmem_S ν).mpr ⟨hν, hz⟩)) (by rw [hH_eq ν, hg0, smul_zero])
  obtain ⟨ν_min, hν_min_mem, hν_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hh₀.le⟩
      (continuousOn_univ.mp hg_an.continuousOn).abs.continuousOn
  refine ⟨S, k, |g ν_min|, abs_pos.mpr (hg_ne_zero ν_min hν_min_mem),
    fun x hx ↦ ⟨((hmem_S x).mp hx).1, hk_pos hx⟩, fun ν hν ↦ ?_⟩
  rw [hH_eq ν, smul_eq_mul, abs_mul, Finset.abs_prod]
  simp_rw [abs_pow]
  exact mul_le_mul_of_nonneg_left (hν_min hν)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)

/-- Polynomial Lebesgue measure bound on `innerSublevelSet`: for `1 ≤ d`, `0 < T`,
`0 < σ`, `θ < 2`, `p_T ≠ 0`, `0 < h₀`, `ψ` integrable on `(0, T)`, and two-sided asymptotic bounds
on `|biParabolicKernel T ψ ν|` for `ν ≥ h₀`, there exist `β > 0`, `ρ₀ > 0`, and `C₀ > 0` such that
for all `ρ ∈ (0, ρ₀)`, `volume (innerSublevelSet d σ T ψ h₀ ρ) < ⊤` and
`(volume (innerSublevelSet d σ T ψ h₀ ρ)).toReal ≤ C₀ * ρ ^ β`. -/
theorem exists_volume_innerSublevelSet_le {d : ℕ} (hd : 1 ≤ d) {σ T θ p_T h₀ : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hθ : θ < 2) (hp : p_T ≠ 0) (hh₀ : 0 < h₀) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hbound : ∀ ν ≥ h₀,
      (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν| ∧
      |biParabolicKernel T ψ ν| ≤ 2 * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)|) :
    ∃ β > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 ρ₀,
      volume (innerSublevelSet d σ T ψ h₀ ρ) < ⊤ ∧
      (volume (innerSublevelSet d σ T ψ h₀ ρ)).toReal ≤ C₀ * ρ ^ β := by
  let H : ℝ → ℝ := biParabolicKernel T ψ
  have hHh₀ : H h₀ ≠ 0 := by
    have hpos : 0 < (1 / 2) * h₀ ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| :=
      mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hh₀ _))
        (abs_pos.mpr (mul_ne_zero hp (Real.Gamma_pos_of_pos (by linarith)).ne'))
    exact abs_pos.mp (hpos.trans_le (hbound h₀ le_rfl).1)
  obtain ⟨S, k, M₀, hM₀_pos, hS_mem, hH_lower⟩ :=
    exists_analytic_zero_factorization (analyticOnNhd_biParabolicKernel_of_integrableOn hT hψ)
      hh₀ hHh₀
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, M₀, hM₀_pos, 1, zero_lt_one, fun ρ hρ ↦ ?_⟩
    have hempty : innerSublevelSet d σ T ψ h₀ ρ = ∅ := by
      ext z
      simp only [mem_innerSublevelSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hν_hi
      have hge := hH_lower (‖z‖ ^ (2 * σ)) ⟨Real.rpow_nonneg (norm_nonneg z) _, hν_hi⟩
      rw [hS_empty, Finset.prod_empty, one_mul] at hge
      change |H (‖z‖ ^ (2 * σ))| ≤ ρ at hle
      linarith [hρ.2]
    rw [hempty, measure_empty]
    exact ⟨ENNReal.zero_lt_top, by simp only [ENNReal.toReal_zero]; positivity [hρ.1]⟩
  · obtain ⟨x₀, hx₀⟩ := hS_ne
    let K : ℕ := ∑ x ∈ S, k x
    have hK_ge : 1 ≤ K :=
      (hS_mem x₀ hx₀).2.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx₀)
    have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK_ge
    let α_d : ℝ := (d : ℝ) / (2 * σ)
    have hα_pos : 0 < α_d := div_pos (by exact_mod_cast hd) (by positivity)
    let γ : ℝ := min 1 α_d
    have hγ_pos : 0 < γ := lt_min zero_lt_one hα_pos
    let β : ℝ := γ / (K : ℝ)
    have hβ_pos : 0 < β := div_pos hγ_pos hK_pos
    let Vd : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
    have hVd_pos : 0 < Vd :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
    let C_shell : ℝ := max (2 ^ α_d) (2 * α_d * (h₀ + 1) ^ (α_d - 1))
    have hCshell_pos : 0 < C_shell :=
      (Real.rpow_pos_of_pos zero_lt_two α_d).trans_le (le_max_left _ _)
    let C₀ : ℝ := (S.card : ℝ) * Vd * C_shell * M₀ ^ (-β)
    have hS_card_pos : 0 < (S.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨x₀, hx₀⟩)
    have hC₀_pos : 0 < C₀ :=
      mul_pos (mul_pos (mul_pos hS_card_pos hVd_pos) hCshell_pos)
        (Real.rpow_pos_of_pos hM₀_pos (-β))
    refine ⟨β, hβ_pos, M₀, hM₀_pos, C₀, hC₀_pos, fun ρ hρ ↦ ?_⟩
    let δ : ℝ := (ρ / M₀) ^ (1 / (K : ℝ))
    have hratio_pos : 0 < ρ / M₀ := div_pos hρ.1 hM₀_pos
    have hratio_lt : ρ / M₀ < 1 := (div_lt_one hM₀_pos).mpr hρ.2
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hratio_pos _
    have hδ_lt : δ < 1 := Real.rpow_lt_one hratio_pos.le hratio_lt (one_div_pos.mpr hK_pos)
    have hcov : innerSublevelSet d σ T ψ h₀ ρ ⊆
        ⋃ x ∈ S, {z : EuclideanSpace ℝ (Fin d) |
          max 0 (x - δ) ≤ ‖z‖ ^ (2 * σ) ∧ ‖z‖ ^ (2 * σ) ≤ x + δ} := by
      intro z hz
      rw [mem_innerSublevelSet_iff] at hz
      let ν : ℝ := ‖z‖ ^ (2 * σ)
      have hν_mem : ν ∈ Set.Icc 0 h₀ := ⟨Real.rpow_nonneg (norm_nonneg z) _, hz.2⟩
      have hprod_le : ∏ x ∈ S, |ν - x| ^ k x ≤ ρ / M₀ :=
        (le_div_iff₀ hM₀_pos).mpr ((hH_lower ν hν_mem).trans hz.1)
      have hex : ∃ x ∈ S, |ν - x| ≤ δ := by
        by_contra! hgt
        have hlt_prod : ∏ x ∈ S, δ ^ k x < ∏ x ∈ S, |ν - x| ^ k x :=
          finset_prod_lt_prod_of_pos ⟨x₀, hx₀⟩ (fun x _ ↦ pow_pos hδ_pos (k x))
            fun x hx ↦ pow_lt_pow_left₀ (hgt x hx) hδ_pos.le (Nat.ne_of_gt (hS_mem x hx).2)
        have hprod_δ : (∏ x ∈ S, δ ^ k x) = ρ / M₀ := by
          rw [Finset.prod_pow_eq_pow_sum]
          change δ ^ K = ρ / M₀
          rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
            one_div_mul_cancel hK_pos.ne', Real.rpow_one]
        linarith
      obtain ⟨x, hxS, hx_dist⟩ := hex
      rw [abs_sub_le_iff] at hx_dist
      exact Set.mem_biUnion hxS ⟨max_le hν_mem.1 (by linarith [hx_dist.2]), by linarith [hx_dist.1]⟩
    have hvol_le : volume (innerSublevelSet d σ T ψ h₀ ρ) ≤ ENNReal.ofReal (C₀ * ρ ^ β) := by
      refine (measure_mono hcov).trans ((measure_biUnion_finset_le S _).trans ?_)
      have hterm_le : ∀ x ∈ S,
          volume {z : EuclideanSpace ℝ (Fin d) |
              max 0 (x - δ) ≤ ‖z‖ ^ (2 * σ) ∧ ‖z‖ ^ (2 * σ) ≤ x + δ} ≤
            ENNReal.ofReal (Vd * C_shell * δ ^ γ) := by
        intro x hxS
        obtain ⟨hx_lo, hx_hi⟩ := (hS_mem x hxS).1
        have ha : 0 ≤ max 0 (x - δ) := le_max_left _ _
        have hab : max 0 (x - δ) ≤ x + δ := max_le (by linarith) (by linarith)
        have hb : x + δ ≤ h₀ + 1 := by linarith
        have hdiff : (x + δ) - max 0 (x - δ) ≤ 2 * δ := by
          have := le_max_right 0 (x - δ)
          linarith
        refine (volume_shell_le hd hσ ha hab).trans (ENNReal.ofReal_le_ofReal ?_)
        have hrpow_diff := rpow_sub_rpow_le_of_bounds hα_pos hδ_pos ha hab hb hdiff
        calc
          Vd * ((x + δ) ^ α_d - (max 0 (x - δ)) ^ α_d)
              ≤ Vd * (C_shell * δ ^ γ) := mul_le_mul_of_nonneg_left hrpow_diff hVd_pos.le
          _ = Vd * C_shell * δ ^ γ := (mul_assoc _ _ _).symm
      calc
        (∑ x ∈ S, volume {z : EuclideanSpace ℝ (Fin d) |
            max 0 (x - δ) ≤ ‖z‖ ^ (2 * σ) ∧ ‖z‖ ^ (2 * σ) ≤ x + δ})
            ≤ ∑ _ ∈ S, ENNReal.ofReal (Vd * C_shell * δ ^ γ) :=
              Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (Vd * C_shell * δ ^ γ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((S.card : ℝ) * (Vd * C_shell * δ ^ γ)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal (C₀ * ρ ^ β) := by
              congr 1
              have hδγ : δ ^ γ = M₀ ^ (-β) * ρ ^ β := by
                simp only [δ, β]
                rw [← Real.rpow_mul hratio_pos.le, one_div_mul_eq_div,
                  Real.div_rpow hρ.1.le hM₀_pos.le, div_eq_mul_inv,
                  ← Real.rpow_neg hM₀_pos.le, mul_comm]
              rw [hδγ]
              simp only [C₀]
              ring
    exact ⟨hvol_le.trans_lt ENNReal.ofReal_lt_top,
      ENNReal.toReal_le_of_le_ofReal (mul_pos hC₀_pos (Real.rpow_pos_of_pos hρ.1 β)).le hvol_le⟩

end InnerSublevelVolume

end Papers.arxiv_2509_24470

end
