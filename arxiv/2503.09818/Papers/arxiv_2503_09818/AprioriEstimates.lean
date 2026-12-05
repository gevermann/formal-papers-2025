module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.FunctionSpaces

import Papers.arxiv_2503_09818.LinearKernel
import Papers.arxiv_2503_09818.PuncturedShellCompactness

/-!
# Uniform A Priori Estimate for Linearized Operators on the Zero-Mean Subspace

This module establishes the uniform weighted `C¹` a priori estimate for the linearized scalar
radial-drift operators `L_t^±` on the zero-spherical-mean subspaces `X_1`
(`zeroMeanC1Subspace N p`) and `Y_1` (`zeroMeanC0Subspace N p`) across all `0 ≤ t < ∞` when
`3 ≤ N` and `N / (N - 1) < p < 2`.

Arguing by contradiction and normalizing `‖φ_m‖ = 1` with `‖f_m‖ → 0`, the radial integration
bound reduces the proof to ruling out a sequence of points `x_m ∈ B_1 \ {0}` along which the
weighted gradient `‖x_m‖ ^ (σ + 1) * ‖∇ φ_m x_m‖` stays bounded away from zero. Depending on
whether `‖x_m‖` stays bounded away from `0` or converges to `0`, local `C^{1, 1/2}` shell
compactness on `B_1 \ {0}` (together with boundary gradient Hölder regularity up to `∂B_1`) or
rescaled compactness on `ℝ^N \ {0}` produces a nontrivial zero-spherical-mean solution of the
limiting homogeneous operator `L_{t_∞}^± φ = 0` (`0 ≤ t_∞ ≤ ∞`), contradicting kernel uniqueness.

## Main declarations

- `Papers.arxiv_2503_09818.apriori_estimate_zeroMean`: uniform constant `C > 0` such that
  `‖φ‖ ≤ C * ‖f‖` for all `0 ≤ t`, `φ ∈ zeroMeanC1Subspace N p`, and `f ∈ zeroMeanC0Subspace N p`
  solving `solvesLt N p t κ φ f` (`κ = p ∨ κ = -p`).
- `Papers.arxiv_2503_09818.apriori_estimate_zeroMean_pos`: restriction of
  `apriori_estimate_zeroMean` to strictly positive parameters `0 < t`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.09818`):
- `\label{apriori_theorem}`:
  `Papers.arxiv_2503_09818.apriori_estimate_zeroMean`,
  `Papers.arxiv_2503_09818.apriori_estimate_zeroMean_pos`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_09818

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)
private noncomputable abbrev UnitS (N : ℕ) := Metric.sphere (0 : Euc N) 1
private noncomputable abbrev sphMeas (N : ℕ) : Measure (UnitS N) :=
  (volume : Measure (Euc N)).toSphere

/-! ### 1. Pointwise Drift Bounds, Compact Drift Convergence & Spherical-Mean Limits -/

private lemma coe_puncturedDomain_top (N : ℕ) :
    ((puncturedDomain N ⊤ : Opens (Euc N)) : Set (Euc N)) = {0}ᶜ := by
  ext x
  simp only [SetLike.mem_coe, mem_puncturedDomain_iff, mem_compl_singleton_iff, ← ofReal_norm,
    ENNReal.ofReal_lt_top, true_and]

private lemma gradient_eq_zero_of_eqOn_zero_open {N : ℕ} {U : Set (Euc N)} (hU : IsOpen U)
    {u : Euc N → ℝ} (hu : ∀ z ∈ U, u z = 0) {y : Euc N} (hy : y ∈ U) :
    ∇ u y = 0 := by
  have hev : u =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hu z hz
  have hzero : HasGradientAt (0 : Euc N → ℝ) 0 y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const (0 : ℝ) y
  rw [hev.gradient_eq, hzero.gradient]

private lemma abs_inner_div_sq_le {N : ℕ} {x v : Euc N} {a : ℝ} (ha : 0 < a) (hax : a ≤ ‖x‖) :
    |⟪x, v⟫_ℝ / ‖x‖ ^ 2| ≤ ‖v‖ / a := by
  have hx_pos : 0 < ‖x‖ := ha.trans_le hax
  rw [abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
  calc |⟪x, v⟫_ℝ| / ‖x‖ ^ 2
      ≤ (‖x‖ * ‖v‖) / ‖x‖ ^ 2 :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm x v) (sq_nonneg ‖x‖)
    _ = ‖v‖ / ‖x‖ := by
        rw [sq, mul_div_mul_left _ _ hx_pos.ne']
    _ ≤ ‖v‖ / a := div_le_div_of_nonneg_left (norm_nonneg v) ha hax

private lemma abs_ltDriftTerm_ofReal_le {N : ℕ} {p τ κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hτ : 0 ≤ τ)
    {u : Euc N → ℝ} {x : Euc N} (hx : x ≠ 0)
    (hgrad : ‖x‖ ^ (sigmaParam p + 1) * ‖∇ u x‖ ≤ 1) :
    |ltDriftTerm N p (ENNReal.ofReal τ) κ u x| ≤
      (|κ| / betaParam N p) / ‖x‖ ^ (sigmaParam p + 2) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hden_ge : betaParam N p ≤ τ * ‖x‖ ^ (xiParam N p - 1) + betaParam N p :=
    le_add_of_nonneg_left (mul_nonneg hτ (Real.rpow_nonneg hx_pos.le _))
  have hden_pos : 0 < τ * ‖x‖ ^ (xiParam N p - 1) + betaParam N p := hβ.trans_le hden_ge
  have hcoef : |κ / (τ * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)| ≤ |κ| / betaParam N p := by
    rw [abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg κ) hβ hden_ge
  have hrad : |⟪x, ∇ u x⟫_ℝ / ‖x‖ ^ 2| ≤ 1 / ‖x‖ ^ (sigmaParam p + 2) := by
    calc |⟪x, ∇ u x⟫_ℝ / ‖x‖ ^ 2|
        ≤ ‖∇ u x‖ / ‖x‖ := abs_inner_div_sq_le hx_pos le_rfl
      _ ≤ (1 / ‖x‖ ^ (sigmaParam p + 1)) / ‖x‖ :=
          div_le_div_of_nonneg_right
            ((le_div_iff₀' (Real.rpow_pos_of_pos hx_pos _)).mpr hgrad) hx_pos.le
      _ = 1 / ‖x‖ ^ (sigmaParam p + 2) := by
          rw [div_div, ← Real.rpow_add_one hx_pos.ne', add_assoc, one_add_one_eq_two]
  rw [ltDriftTerm_ofReal hτ, abs_mul, div_eq_mul_one_div (|κ| / betaParam N p)]
  exact mul_le_mul hcoef hrad (abs_nonneg _) (div_nonneg (abs_nonneg κ) hβ.le)

private lemma locallyIntegrableOn_neg_ltDriftTerm {N : ℕ} {p κ : ℝ} {R τ_lim : ℝ≥0∞}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    {u : Euc N → ℝ} (hu : ContDiffOn ℝ 1 u (puncturedDomain N R)) :
    LocallyIntegrableOn (fun x ↦ 0 - ltDriftTerm N p τ_lim κ u x)
      (puncturedDomain N R) volume := by
  refine (continuousOn_const.sub ?_).locallyIntegrableOn (puncturedDomain N R).isOpen.measurableSet
  by_cases htop : τ_lim = ⊤
  · subst htop
    have h0 : ltDriftTerm N p ⊤ κ u = fun _ : Euc N ↦ (0 : ℝ) :=
      funext fun x ↦ ltDriftTerm_top N p κ u x
    rw [h0]
    exact continuousOn_const
  · have heq : ltDriftTerm N p τ_lim κ u = fun x ↦
        (κ / (τ_lim.toReal * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
          (⟪x, ∇ u x⟫_ℝ / ‖x‖ ^ 2) :=
      funext fun x ↦ by
        rw [ltDriftTerm_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h htop
    rw [heq]
    have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
    have hξ : 0 ≤ xiParam N p - 1 := (xiParam_sub_one_pos hN hp_lo).le
    have hden_cont : Continuous (fun x : Euc N ↦
        τ_lim.toReal * ‖x‖ ^ (xiParam N p - 1) + betaParam N p) :=
      (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hξ)).add continuous_const
    have hden_ne : ∀ x : Euc N,
        τ_lim.toReal * ‖x‖ ^ (xiParam N p - 1) + betaParam N p ≠ 0 := fun x ↦
      (hβ.trans_le (le_add_of_nonneg_left
        (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg x) _)))).ne'
    have hgrad_cont : ContinuousOn (∇ u) (puncturedDomain N R) :=
      (toDual ℝ (Euc N)).symm.continuous.comp_continuousOn
        (hu.continuousOn_fderiv_of_isOpen (puncturedDomain N R).isOpen le_rfl)
    refine (continuousOn_const.div hden_cont.continuousOn fun x _ ↦ hden_ne x).mul ?_
    refine (continuousOn_id.inner hgrad_cont).div (continuous_norm.pow 2).continuousOn fun x hx ↦ ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_puncturedDomain_iff.mp hx).2)

private lemma tendstoUniformlyOn_ltDriftTerm {N : ℕ} {p κ : ℝ} {τ_lim : ℝ≥0∞}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    {τ_seq : ℕ → ℝ} (hτ_nonneg : ∀ k, 0 ≤ τ_seq k)
    (hτ_tend : Tendsto (fun k ↦ ENNReal.ofReal (τ_seq k)) atTop (𝓝 τ_lim))
    {u_seq : ℕ → Euc N → ℝ} {u : Euc N → ℝ}
    {K : Set (Euc N)} (hK_sub : K ⊆ {0}ᶜ) (hK_cpt : IsCompact K)
    (hgrad_cont : ContinuousOn (∇ u) K)
    (hgrad_unif : TendstoUniformlyOn (fun k ↦ ∇ (u_seq k)) (∇ u) atTop K) :
    TendstoUniformlyOn
      (fun k x ↦ ltDriftTerm N p (ENNReal.ofReal (τ_seq k)) κ (u_seq k) x)
      (fun x ↦ ltDriftTerm N p τ_lim κ u x) atTop K := by
  by_cases hKe : K = ∅
  · subst hKe; simp [tendstoUniformlyOn_empty]
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
  obtain ⟨x_min, hx_min_K, hx_min⟩ := hK_cpt.exists_isMinOn hKne continuous_norm.continuousOn
  obtain ⟨x_max, _, hx_max⟩ := hK_cpt.exists_isMaxOn hKne continuous_norm.continuousOn
  let a : ℝ := ‖x_min‖
  let b : ℝ := ‖x_max‖
  have ha_pos : 0 < a := norm_pos_iff.mpr (mem_compl_singleton_iff.mp (hK_sub hx_min_K))
  obtain ⟨B_u, hBu_le⟩ := hK_cpt.exists_bound_of_continuousOn hgrad_cont
  let M_u : ℝ := max B_u 0 + 1
  have hMu_pos : 0 < M_u := by positivity
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hξ : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  rcases eq_or_lt_of_le (le_top : τ_lim ≤ ⊤) with rfl | hτ_lt
  · have hτ_atTop : Tendsto τ_seq atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [hτ_tend.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)] with k hk
      by_contra hnot
      exact hk.not_ge (ENNReal.ofReal_le_ofReal (not_le.mp hnot).le)
    have hgrad_near := (Metric.tendstoUniformlyOn_iff.mp hgrad_unif) 1 zero_lt_one
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have haξ : 0 < a ^ (xiParam N p - 1) := Real.rpow_pos_of_pos ha_pos _
    let T_cut : ℝ := ((|κ| + 1) * (M_u / a) / (ε / 2)) / a ^ (xiParam N p - 1)
    filter_upwards [hgrad_near, hτ_atTop.eventually_gt_atTop T_cut] with k hk_grad hk_τ x hxK
    rw [ltDriftTerm_top, Real.dist_eq, zero_sub, abs_neg, ltDriftTerm_ofReal (hτ_nonneg k), abs_mul]
    have hax : a ≤ ‖x‖ := hx_min hxK
    have hx_xi : a ^ (xiParam N p - 1) ≤ ‖x‖ ^ (xiParam N p - 1) :=
      Real.rpow_le_rpow ha_pos.le hax hξ.le
    have hden_ge : τ_seq k * a ^ (xiParam N p - 1) + betaParam N p ≤
        τ_seq k * ‖x‖ ^ (xiParam N p - 1) + betaParam N p := by
      linarith [mul_le_mul_of_nonneg_left hx_xi (hτ_nonneg k)]
    have hT_nonneg : 0 ≤ T_cut := by positivity
    have hden_pos : 0 < τ_seq k * a ^ (xiParam N p - 1) + betaParam N p :=
      add_pos_of_nonneg_of_pos (mul_nonneg (hT_nonneg.trans hk_τ.le) haξ.le) hβ
    have hgrad_x : ‖∇ (u_seq k) x‖ ≤ M_u := by
      have hd : ‖∇ (u_seq k) x - ∇ u x‖ < 1 := by
        simpa [dist_eq_norm, norm_sub_rev] using hk_grad x hxK
      have hb : ‖∇ u x‖ ≤ max B_u 0 := (hBu_le x hxK).trans (le_max_left _ _)
      have htri : ‖∇ (u_seq k) x‖ ≤ ‖∇ (u_seq k) x - ∇ u x‖ + ‖∇ u x‖ := by
        simpa using norm_add_le (∇ (u_seq k) x - ∇ u x) (∇ u x)
      dsimp only [M_u]; linarith
    have h1 : |κ / (τ_seq k * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)| ≤
        (|κ| + 1) / (τ_seq k * a ^ (xiParam N p - 1) + betaParam N p) := by
      rw [abs_div, abs_of_pos (hden_pos.trans_le hden_ge)]
      exact (div_le_div_of_nonneg_left (abs_nonneg κ) hden_pos hden_ge).trans
        (div_le_div_of_nonneg_right (by linarith) hden_pos.le)
    have h2 : |⟪x, ∇ (u_seq k) x⟫_ℝ / ‖x‖ ^ 2| ≤ M_u / a :=
      (abs_inner_div_sq_le ha_pos hax).trans (div_le_div_of_nonneg_right hgrad_x ha_pos.le)
    have hprod_lt : ((|κ| + 1) / (τ_seq k * a ^ (xiParam N p - 1) + betaParam N p)) *
        (M_u / a) < ε := by
      have hgt : (|κ| + 1) * (M_u / a) / (ε / 2) <
          τ_seq k * a ^ (xiParam N p - 1) + betaParam N p := by
        have hm : T_cut * a ^ (xiParam N p - 1) < τ_seq k * a ^ (xiParam N p - 1) :=
          mul_lt_mul_of_pos_right hk_τ haξ
        have heq : T_cut * a ^ (xiParam N p - 1) = (|κ| + 1) * (M_u / a) / (ε / 2) :=
          div_mul_cancel₀ _ haξ.ne'
        linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      have hlt' : (|κ| + 1) * (M_u / a) <
          (ε / 2) * (τ_seq k * a ^ (xiParam N p - 1) + betaParam N p) := by
        have := (div_lt_iff₀ (half_pos hε)).mp hgt
        linarith
      nlinarith [hden_pos]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_lt hprod_lt
  · let τ₀ : ℝ := τ_lim.toReal
    have hτ₀_nonneg : 0 ≤ τ₀ := ENNReal.toReal_nonneg
    have hτ_real : Tendsto τ_seq atTop (𝓝 τ₀) := by
      have hc := (ENNReal.continuousAt_toReal hτ_lt.ne).tendsto.comp hτ_tend
      exact hc.congr fun k ↦ ENNReal.toReal_ofReal (hτ_nonneg k)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let C₁ : ℝ := (|κ| + 1) / betaParam N p / a
    let C₂ : ℝ := ((|κ| + 1) * (b ^ (xiParam N p - 1) + 1) / betaParam N p ^ 2) * (M_u / a)
    have hC₁_pos : 0 < C₁ := by positivity
    have hb_pos : 0 < b := ha_pos.trans_le (hx_max hx_min_K)
    have hC₂_pos : 0 < C₂ := by positivity
    have hg_ev := (Metric.tendstoUniformlyOn_iff.mp hgrad_unif) (ε / (2 * C₁)) (by positivity)
    have hτ_ev := (Metric.tendsto_nhds.mp hτ_real) (ε / (2 * C₂)) (by positivity)
    filter_upwards [hg_ev, hτ_ev] with k hk_g hk_τ x hxK
    have hlim_eq : ltDriftTerm N p τ_lim κ u x =
        (κ / (τ₀ * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) * (⟪x, ∇ u x⟫_ℝ / ‖x‖ ^ 2) := by
      rw [ltDriftTerm_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hτ_lt.ne
    rw [hlim_eq, ltDriftTerm_ofReal (hτ_nonneg k), Real.dist_eq]
    have hax : a ≤ ‖x‖ := hx_min hxK
    have hxb : ‖x‖ ≤ b := hx_max hxK
    have hx_pos : 0 < ‖x‖ := ha_pos.trans_le hax
    let D₀ : ℝ := τ₀ * ‖x‖ ^ (xiParam N p - 1) + betaParam N p
    let Dk : ℝ := τ_seq k * ‖x‖ ^ (xiParam N p - 1) + betaParam N p
    have hD₀_ge : betaParam N p ≤ D₀ :=
      le_add_of_nonneg_left (mul_nonneg hτ₀_nonneg (Real.rpow_nonneg hx_pos.le _))
    have hDk_ge : betaParam N p ≤ Dk :=
      le_add_of_nonneg_left (mul_nonneg (hτ_nonneg k) (Real.rpow_nonneg hx_pos.le _))
    have hD₀_pos : 0 < D₀ := hβ.trans_le hD₀_ge
    have hDk_pos : 0 < Dk := hβ.trans_le hDk_ge
    let d₀ : ℝ := ⟪x, ∇ u x⟫_ℝ / ‖x‖ ^ 2
    let dk : ℝ := ⟪x, ∇ (u_seq k) x⟫_ℝ / ‖x‖ ^ 2
    have hsplit : (κ / D₀) * d₀ - (κ / Dk) * dk =
        (κ / Dk) * (d₀ - dk) + (κ / D₀ - κ / Dk) * d₀ := by ring
    rw [hsplit]
    have hterm1 : |(κ / Dk) * (d₀ - dk)| < ε / 2 := by
      have hc : |κ / Dk| ≤ (|κ| + 1) / betaParam N p := by
        rw [abs_div, abs_of_pos hDk_pos]
        exact (div_le_div_of_nonneg_left (abs_nonneg κ) hβ hDk_ge).trans
          (div_le_div_of_nonneg_right (by linarith) hβ.le)
      have hd_eq : d₀ - dk = ⟪x, ∇ u x - ∇ (u_seq k) x⟫_ℝ / ‖x‖ ^ 2 := by
        dsimp only [d₀, dk]; rw [inner_sub_right, sub_div]
      have hd : |d₀ - dk| ≤ ‖∇ u x - ∇ (u_seq k) x‖ / a := by
        rw [hd_eq]; exact abs_inner_div_sq_le ha_pos hax
      have hlt_g : ‖∇ u x - ∇ (u_seq k) x‖ < ε / (2 * C₁) := by
        simpa [dist_eq_norm] using hk_g x hxK
      rw [abs_mul]
      calc |κ / Dk| * |d₀ - dk|
          ≤ ((|κ| + 1) / betaParam N p) * (‖∇ u x - ∇ (u_seq k) x‖ / a) :=
            mul_le_mul hc hd (abs_nonneg _) (by positivity)
        _ = C₁ * ‖∇ u x - ∇ (u_seq k) x‖ := by dsimp only [C₁]; ring
        _ < C₁ * (ε / (2 * C₁)) := mul_lt_mul_of_pos_left hlt_g hC₁_pos
        _ = ε / 2 := by field_simp [hC₁_pos.ne']
    have hterm2 : |(κ / D₀ - κ / Dk) * d₀| < ε / 2 := by
      have hcd_eq : κ / D₀ - κ / Dk = (κ * (τ_seq k - τ₀) * ‖x‖ ^ (xiParam N p - 1)) /
          (D₀ * Dk) := by
        rw [div_sub_div _ _ hD₀_pos.ne' hDk_pos.ne']
        congr 1
        dsimp only [D₀, Dk]
        ring
      have hpow_le : ‖x‖ ^ (xiParam N p - 1) ≤ b ^ (xiParam N p - 1) + 1 :=
        (Real.rpow_le_rpow hx_pos.le hxb hξ.le).trans (by linarith)
      have hden_prod : betaParam N p ^ 2 ≤ D₀ * Dk := by
        rw [sq]; exact mul_le_mul hD₀_ge hDk_ge hβ.le hD₀_pos.le
      have hcd : |κ / D₀ - κ / Dk| ≤
          ((|κ| + 1) * (b ^ (xiParam N p - 1) + 1) / betaParam N p ^ 2) * |τ_seq k - τ₀| := by
        rw [hcd_eq, abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hD₀_pos hDk_pos),
          abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
        calc (|κ| * |τ_seq k - τ₀| * ‖x‖ ^ (xiParam N p - 1)) / (D₀ * Dk)
            ≤ ((|κ| + 1) * |τ_seq k - τ₀| * (b ^ (xiParam N p - 1) + 1)) / (D₀ * Dk) := by
              refine div_le_div_of_nonneg_right ?_ (mul_pos hD₀_pos hDk_pos).le
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
                hpow_le (Real.rpow_nonneg hx_pos.le _) (by positivity)
          _ ≤ ((|κ| + 1) * |τ_seq k - τ₀| * (b ^ (xiParam N p - 1) + 1)) /
                betaParam N p ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hβ) hden_prod
          _ = ((|κ| + 1) * (b ^ (xiParam N p - 1) + 1) / betaParam N p ^ 2) * |τ_seq k - τ₀| := by
              ring
      have hd₀_le : |d₀| ≤ M_u / a := by
        have hb : ‖∇ u x‖ ≤ M_u := by
          have := (hBu_le x hxK).trans (le_max_left B_u 0)
          dsimp only [M_u]; linarith
        exact (abs_inner_div_sq_le ha_pos hax).trans (div_le_div_of_nonneg_right hb ha_pos.le)
      have hlt_τ : |τ_seq k - τ₀| < ε / (2 * C₂) := by simpa [Real.dist_eq] using hk_τ
      rw [abs_mul]
      calc |κ / D₀ - κ / Dk| * |d₀|
          ≤ (((|κ| + 1) * (b ^ (xiParam N p - 1) + 1) / betaParam N p ^ 2) * |τ_seq k - τ₀|) *
              (M_u / a) :=
            mul_le_mul hcd hd₀_le (abs_nonneg _) (by positivity)
        _ = C₂ * |τ_seq k - τ₀| := by dsimp only [C₂]; ring
        _ < C₂ * (ε / (2 * C₂)) := mul_lt_mul_of_pos_left hlt_τ hC₂_pos
        _ = ε / 2 := by field_simp [hC₂_pos.ne']
    exact (abs_add_le _ _).trans_lt (by linarith)

private lemma hasZeroSphericalMeanOn_of_tendstoUniformlyOn {N : ℕ} {R : ℝ≥0∞}
    {v_seq : ℕ → Euc N → ℝ} {u : Euc N → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u (puncturedDomain N R))
    (hunif : ∀ K ⊆ (puncturedDomain N R : Set (Euc N)), IsCompact K →
      TendstoUniformlyOn v_seq u atTop K)
    (hmean_seq : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R →
      ∀ᶠ k in atTop, Continuous (fun θ : UnitS N ↦ v_seq k (r • (θ : Euc N))) ∧
        ∫ θ : UnitS N, v_seq k (r • (θ : Euc N)) ∂(sphMeas N) = 0) :
    hasZeroSphericalMeanOn N R u := by
  rw [hasZeroSphericalMeanOn_def]
  intro r hr0 hrR
  have hsph_sub : Metric.sphere (0 : Euc N) r ⊆ (puncturedDomain N R : Set (Euc N)) := by
    intro x hx
    have hxn : ‖x‖ = r := by simpa using hx
    refine mem_puncturedDomain_iff.mpr ⟨?_, norm_ne_zero_iff.mp (by linarith)⟩
    rw [← ofReal_norm, hxn]; exact hrR
  have hunif_r := hunif (Metric.sphere (0 : Euc N) r) hsph_sub (isCompact_sphere 0 r)
  have hu_int : Integrable (fun θ : UnitS N ↦ u (r • (θ : Euc N))) (sphMeas N) := by
    have hc : Continuous (fun θ : UnitS N ↦ u (r • (θ : Euc N))) :=
      hu_c1.continuousOn.comp_continuous (continuous_subtype_val.const_smul r)
        (smul_sphere_mem_puncturedDomain ⟨hr0, hrR⟩)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle_zero : |∫ θ : UnitS N, u (r • (θ : Euc N)) ∂(sphMeas N)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ : ℝ := ε / ((sphMeas N).real Set.univ + 1)
    have hδ : 0 < δ := by positivity
    have hunif_δ := (Metric.tendstoUniformlyOn_iff.mp hunif_r) δ hδ
    obtain ⟨k, hk_unif, hk_cont, hk_zero⟩ :=
      (hunif_δ.and (hmean_seq r hr0 hrR)).exists
    have hvk_int : Integrable (fun θ : UnitS N ↦ v_seq k (r • (θ : Euc N))) (sphMeas N) :=
      hk_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub : ∫ θ : UnitS N, u (r • (θ : Euc N)) ∂(sphMeas N) =
        ∫ θ : UnitS N, (u (r • (θ : Euc N)) - v_seq k (r • (θ : Euc N))) ∂(sphMeas N) := by
      rw [integral_sub hu_int hvk_int, hk_zero, sub_zero]
    rw [hsub]
    calc |∫ θ : UnitS N, (u (r • (θ : Euc N)) - v_seq k (r • (θ : Euc N))) ∂(sphMeas N)|
        ≤ ∫ _θ : UnitS N, δ ∂(sphMeas N) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (integrable_const δ) (ae_of_all _ fun θ ↦ ?_)
          have hmem : r • (θ : Euc N) ∈ Metric.sphere (0 : Euc N) r := by
            simp [norm_smul, norm_eq_of_mem_sphere θ, abs_of_pos hr0]
          have hd := hk_unif (r • (θ : Euc N)) hmem
          rw [Real.dist_eq] at hd
          rw [Real.norm_eq_abs]
          exact hd.le
      _ = (sphMeas N).real Set.univ * δ := by rw [integral_const, smul_eq_mul]
      _ ≤ ε := by
          dsimp only [δ]
          have hden : 0 < (sphMeas N).real Set.univ + 1 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hden]
          nlinarith [measureReal_nonneg (μ := sphMeas N) (s := Set.univ)]
  exact abs_nonpos_iff.mp hle_zero

/-! ### 2. Case 1: Concentration Away from the Origin (`0 < s₀ ≤ 1`) -/

private lemma false_of_case_one_away_from_zero {N : ℕ} {p κ ε₀ s₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) (hε₀ : 0 < ε₀) (hs₀_pos : 0 < s₀)
    {t_seq : ℕ → ℝ} (ht_nonneg : ∀ m, 0 ≤ t_seq m)
    {φ_seq : ℕ → WeightedC1ZeroSpace N p} (hφ_norm : ∀ m, ‖φ_seq m‖ = 1)
    (hφ_mean : ∀ m, φ_seq m ∈ zeroMeanC1Subspace N p)
    {f_seq : ℕ → WeightedC0Space N p} (hf_le1 : ∀ m, ‖f_seq m‖ ≤ 1)
    (hf_tend : Tendsto (fun m ↦ ‖f_seq m‖) atTop (𝓝 0))
    (hsol : ∀ m, solvesLt N p (t_seq m) κ (φ_seq m) (f_seq m))
    {x_seq : ℕ → Euc N} (hx_mem : ∀ m, x_seq m ∈ puncturedBall N 1)
    (hx_grad : ∀ m, ε₀ < ‖x_seq m‖ ^ (sigmaParam p + 1) * ‖∇ (φ_seq m : Euc N → ℝ) (x_seq m)‖)
    (hs_tend : Tendsto (fun m ↦ ‖x_seq m‖) atTop (𝓝 s₀)) :
    False := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  let r₀ : ℝ := s₀ / 2
  have hr₀_pos : 0 < r₀ := half_pos hs₀_pos
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (hs_tend.eventually (Ici_mem_nhds (half_lt_self hs₀_pos)))
  let sh : ℕ → ℕ := fun m ↦ m + m₀
  have hsh_mono : StrictMono sh := strictMono_nat_of_lt_succ fun m ↦ by dsimp only [sh]; omega
  let S₀ : Set (Euc N) := {x | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hmem_S₀ : ∀ m, x_seq (sh m) ∈ S₀ := fun m ↦
    ⟨hm₀ (sh m) (Nat.le_add_left m₀ m), (mem_puncturedBall_iff.mp (hx_mem (sh m))).1.le⟩
  obtain ⟨x₀, hx₀_S₀, α₁, hα₁_mono, hx₀_lim⟩ :=
    puncturedBall_shell_compact.tendsto_subseq hmem_S₀
  obtain ⟨t_lim, -, α₂, hα₂_mono, ht_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set ℝ≥0∞)).tendsto_subseq
      fun m ↦ Set.mem_univ (ENNReal.ofReal (t_seq (sh (α₁ m))))
  let α : ℕ → ℕ := sh ∘ α₁ ∘ α₂
  have hα_mono : StrictMono α := hsh_mono.comp (hα₁_mono.comp hα₂_mono)
  let u_seq : ℕ → Euc N → ℝ := fun m ↦ φ_seq (α m)
  let g_seq : ℕ → Euc N → ℝ := fun m x ↦
    f_seq (α m) x - ltDriftTerm N p (ENNReal.ofReal (t_seq (α m))) κ (u_seq m) x
  have hsol_u : ∀ m, solvesNegLaplacianOn (puncturedBallOpens N 1) (u_seq m) (g_seq m) := fun m ↦ by
    have hs := (solvesLt_def N p (t_seq (α m)) κ (φ_seq (α m)) (f_seq (α m))).mp (hsol (α m))
    refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) fun x _ ↦ ?_).mp hs
    simp only [g_seq, u_seq, ltDriftTerm_ofReal (ht_nonneg (α m))]
  have hX_bdd : ∀ m, ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ sigmaParam p * |u_seq m x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (u_seq m) x‖ ≤ 1 :=
    fun m x hx ↦ (φ_seq (α m)).sum_weighted_le_norm hx |>.trans_eq (hφ_norm (α m))
  have hg_shell : ∀ {r : ℝ}, 0 < r → ∀ m, ∀ x ∈ puncturedBall N 1, r ≤ ‖x‖ →
      |g_seq m x| ≤ (1 + |κ| / betaParam N p) / r ^ (sigmaParam p + 2) := by
    intro r hr_pos m x hx hrx
    have hx_ne : x ≠ 0 := (mem_puncturedBall_iff.mp hx).2
    have hpow : r ^ (sigmaParam p + 2) ≤ ‖x‖ ^ (sigmaParam p + 2) :=
      Real.rpow_le_rpow hr_pos.le hrx (by linarith)
    have hrpow_pos : 0 < r ^ (sigmaParam p + 2) := Real.rpow_pos_of_pos hr_pos _
    have hf_x : |f_seq (α m) x| ≤ 1 / r ^ (sigmaParam p + 2) :=
      ((f_seq (α m)).abs_apply_le_of_mem_puncturedBall hx).trans
        ((div_le_div_of_nonneg_right (hf_le1 (α m)) (Real.rpow_nonneg (norm_nonneg x) _)).trans
          (div_le_div_of_nonneg_left zero_le_one hrpow_pos hpow))
    have hdr_x : |ltDriftTerm N p (ENNReal.ofReal (t_seq (α m))) κ (u_seq m) x| ≤
        (|κ| / betaParam N p) / r ^ (sigmaParam p + 2) := by
      have hg1 : ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (u_seq m) x‖ ≤ 1 :=
        ((φ_seq (α m)).weighted_grad_le_norm hx).trans_eq (hφ_norm (α m))
      exact (abs_ltDriftTerm_ofReal_le hN hp_lo (ht_nonneg (α m)) hx_ne hg1).trans
        (div_le_div_of_nonneg_left (div_nonneg (abs_nonneg κ) hβ.le) hrpow_pos hpow)
    calc |g_seq m x|
        ≤ |f_seq (α m) x| + |ltDriftTerm N p (ENNReal.ofReal (t_seq (α m))) κ (u_seq m) x| :=
          abs_sub _ _
      _ ≤ 1 / r ^ (sigmaParam p + 2) + (|κ| / betaParam N p) / r ^ (sigmaParam p + 2) :=
          add_le_add hf_x hdr_x
      _ = (1 + |κ| / betaParam N p) / r ^ (sigmaParam p + 2) := (add_div _ _ _).symm
  obtain ⟨φ, ψ, hψ_mono, hφ_c1, hφ_cont, hφ_bdry, hφ_unif, _⟩ :=
    exists_subseq_tendsto_puncturedBall_shell (by omega) p hsol_u
      (fun m ↦ (φ_seq (α m)).continuousOn_puncturedClosedBall)
      (fun m x hx ↦ (φ_seq (α m)).apply_eq_zero_of_mem_sphere hx)
      zero_le_one hX_bdd fun r hr ↦
        ⟨(1 + |κ| / betaParam N p) / r ^ (sigmaParam p + 2),
          div_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _), hg_shell hr.1⟩
  have hφ_c1_dom : ContDiffOn ℝ 1 φ (puncturedDomain N 1) := by
    rw [puncturedDomain_one, coe_puncturedBallOpens]; exact hφ_c1
  have hφ_w1 : isWeightedC1ZeroOn N p 1 φ := by
    rw [isWeightedC1ZeroOn_def, puncturedDomain_one]
    refine ⟨by rwa [coe_puncturedBallOpens], fun r hr0 hr1 ↦ ?_, 1, zero_le_one, fun x hx ↦ ?_⟩
    · have hreq : r = 1 := by
        simpa [ENNReal.toReal_ofReal hr0.le] using (congrArg ENNReal.toReal hr1).symm
      subst hreq; exact ⟨hφ_cont, hφ_bdry⟩
    · have hx_pb : x ∈ puncturedBall N 1 :=
        mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx)
      have ht_val := (hφ_unif {x} (singleton_subset_iff.mpr hx_pb) isCompact_singleton).1.tendsto_at
        (mem_singleton x)
      have ht_grad :=
        (hφ_unif {x} (singleton_subset_iff.mpr hx_pb) isCompact_singleton).2.tendsto_at
          (mem_singleton x)
      exact le_of_tendsto ((ht_val.abs.const_mul _).add (ht_grad.norm.const_mul _))
        (Eventually.of_forall fun k ↦ hX_bdd (ψ k) x hx_pb)
  have hφ_mean : hasZeroSphericalMeanOn N 1 φ := by
    refine hasZeroSphericalMeanOn_of_tendstoUniformlyOn hφ_c1_dom
      (fun K hK_sub hK_cpt ↦ (hφ_unif K (by rwa [puncturedDomain_one, coe_puncturedBallOpens]
        at hK_sub) hK_cpt).1) fun r hr0 hr1 ↦ Eventually.of_forall fun k ↦ ⟨?_, ?_⟩
    · have hr_lt : r < 1 :=
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa [ENNReal.ofReal_one] using hr1)
      exact (φ_seq (α (ψ k))).continuousOn_puncturedClosedBall.comp_continuous
        (continuous_subtype_val.const_smul r) fun θ ↦ by
          have hn : ‖r • (θ : Euc N)‖ = r := by
            rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
          exact mem_puncturedClosedBall_iff.mpr
            ⟨hn.trans_le hr_lt.le, norm_ne_zero_iff.mp (by linarith)⟩
    · exact (hasZeroSphericalMeanOn_def N 1 _).mp
        (mem_zeroMeanC1Subspace_iff_hasZeroSphericalMeanOn.mp (hφ_mean (α (ψ k)))) r hr0 hr1
  have hφ_sol : solvesLtOn N p 1 t_lim κ φ 0 := by
    rw [solvesLtOn_def]
    refine solvesNegLaplacianOn_of_tendstoUniformlyOn
      (u_seq := fun k ↦ u_seq (ψ k)) (g_seq := fun k ↦ g_seq (ψ k))
      (fun k ↦ by rw [puncturedDomain_one]; exact hsol_u (ψ k)) hφ_c1_dom
      (locallyIntegrableOn_neg_ltDriftTerm hN hp_lo hφ_c1_dom)
      (fun K hK_sub hK_cpt ↦ (hφ_unif K (by rwa [puncturedDomain_one, coe_puncturedBallOpens]
        at hK_sub) hK_cpt).2) fun K hK_sub hK_cpt ↦ ?_
    have hK_pb : K ⊆ puncturedBall N 1 := by
      rwa [puncturedDomain_one, coe_puncturedBallOpens] at hK_sub
    have hK_compl : K ⊆ {0}ᶜ := fun x hx ↦
      mem_compl_singleton_iff.mpr (mem_puncturedBall_iff.mp (hK_pb hx)).2
    have hf_K : TendstoUniformlyOn (fun k x ↦ f_seq (α (ψ k)) x) (0 : Euc N → ℝ) atTop K := by
      by_cases hKe : K = ∅
      · subst hKe; simp [tendstoUniformlyOn_empty]
      obtain ⟨xm, hxm_K, hxm⟩ :=
        hK_cpt.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hKe) continuous_norm.continuousOn
      have ham : 0 < ‖xm‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp (hK_pb hxm_K)).2
      have hfn := (hf_tend.comp (hα_mono.comp hψ_mono).tendsto_atTop).div_const
        (‖xm‖ ^ (sigmaParam p + 2))
      rw [zero_div] at hfn
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hfn) ε hε] with k hk x hxK
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
      have hpow : ‖xm‖ ^ (sigmaParam p + 2) ≤ ‖x‖ ^ (sigmaParam p + 2) :=
        Real.rpow_le_rpow ham.le (hxm hxK) (by linarith)
      have hle : |f_seq (α (ψ k)) x| ≤ ‖f_seq (α (ψ k))‖ / ‖xm‖ ^ (sigmaParam p + 2) :=
        ((f_seq (α (ψ k))).abs_apply_le_of_mem_puncturedBall (hK_pb hxK)).trans
          (div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos ham _) hpow)
      have hnn : 0 ≤ ‖f_seq (α (ψ k))‖ / ‖xm‖ ^ (sigmaParam p + 2) :=
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg ham.le _)
      dsimp only [Function.comp_apply] at hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
      exact hle.trans_lt hk
    have hdr_K := tendstoUniformlyOn_ltDriftTerm (κ := κ) hN hp_lo (fun k ↦ ht_nonneg (α (ψ k)))
      (ht_lim.comp hψ_mono.tendsto_atTop) hK_compl hK_cpt
      (((toDual ℝ (Euc N)).symm.continuous.comp_continuousOn
        (hφ_c1.continuousOn_fderiv_of_isOpen (isOpen_puncturedBall N 1) le_rfl)).mono hK_pb)
      (hφ_unif K hK_pb hK_cpt).2
    exact hf_K.sub hdr_K
  have hφ_zero : ∀ x ∈ puncturedBall N 1, φ x = 0 := fun x hx ↦
    eq_zero_of_hasZeroSphericalMeanOn_of_solvesLtOn hN hp_lo hp_hi zero_lt_one hκ hφ_w1
      hφ_mean hφ_sol x (by rw [puncturedDomain_one, mem_puncturedBallOpens_iff]; exact
        mem_puncturedBall_iff.mp hx)
  let r_sh : ℝ := r₀ / 2
  have hr_sh_pos : 0 < r_sh := half_pos hr₀_pos
  obtain ⟨K_bdry, hK_pos, h_bdry_hold⟩ :=
    exists_boundary_shell_c1_holder_of_solvesNegLaplacianOn (N := N) (by omega) hr_sh_pos
  let r_q : ℝ := r_sh / 2
  have hr_q_pos : 0 < r_q := half_pos hr_sh_pos
  let M_sh : ℝ := max (1 / r_q ^ sigmaParam p)
    (max (1 / r_q ^ (sigmaParam p + 1)) ((1 + |κ| / betaParam N p) / r_q ^ (sigmaParam p + 2)))
  have hM_sh_nonneg : 0 ≤ M_sh := le_max_of_le_left (by positivity)
  have hhold_k : ∀ k, HolderOnWith (Real.toNNReal (K_bdry * M_sh)) (1 / 2 : ℝ≥0)
      (∇ (u_seq (ψ k))) (puncturedBall N 1 ∩ {x | r_sh < ‖x‖}) := fun k ↦ by
    refine h_bdry_hold hM_sh_nonneg (hsol_u (ψ k))
      (φ_seq (α (ψ k))).continuousOn_puncturedClosedBall
      (fun x hx ↦ (φ_seq (α (ψ k))).apply_eq_zero_of_mem_sphere hx)
      (fun x hx hrx ↦ ?_) (fun x hx hrx ↦ ⟨?_, ?_⟩)
    · have h1 := ((φ_seq (α (ψ k))).weighted_abs_le_norm_of_mem_puncturedClosedBall hx).trans_eq
        (hφ_norm (α (ψ k)))
      have h2 : |u_seq (ψ k) x| ≤ 1 / ‖x‖ ^ sigmaParam p :=
        (le_div_iff₀' (Real.rpow_pos_of_pos (hr_q_pos.trans hrx) _)).mpr h1
      exact h2.trans ((div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hr_q_pos _)
        (Real.rpow_le_rpow hr_q_pos.le hrx.le hσ.le)).trans (le_max_left _ _))
    · have h1 := ((φ_seq (α (ψ k))).weighted_grad_le_norm hx).trans_eq (hφ_norm (α (ψ k)))
      have h2 : ‖∇ (u_seq (ψ k)) x‖ ≤ 1 / ‖x‖ ^ (sigmaParam p + 1) :=
        (le_div_iff₀' (Real.rpow_pos_of_pos (hr_q_pos.trans hrx) _)).mpr h1
      exact h2.trans ((div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hr_q_pos _)
        (Real.rpow_le_rpow hr_q_pos.le hrx.le (by linarith))).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hg_shell hr_q_pos (ψ k) x hx hrx.le).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  let H : ℝ := K_bdry * M_sh + 1
  have hH_pos : 0 < H := by positivity
  let δ : ℝ := min (1 / 8) (((ε₀ / (4 * H)) ^ 2) / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  let y : Euc N := (1 - δ) • x₀
  have hy_shell : y ∈ puncturedBall N 1 ∩ {x | r_sh < ‖x‖} := by
    have h1d : 0 < 1 - δ := by linarith
    have hyn : ‖y‖ = (1 - δ) * ‖x₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg h1d.le]
    refine ⟨mem_puncturedBall_iff.mpr ⟨?_, norm_ne_zero_iff.mp ?_⟩, ?_⟩
    · rw [hyn]
      calc (1 - δ) * ‖x₀‖ ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left hx₀_S₀.2 h1d.le
        _ < 1 := by linarith
    · rw [hyn]; exact (mul_pos h1d (hr₀_pos.trans_le hx₀_S₀.1)).ne'
    · change r₀ / 2 < ‖y‖
      rw [hyn]
      calc r₀ / 2 < (7 / 8 : ℝ) * r₀ := by linarith
        _ ≤ (1 - δ) * ‖x₀‖ := mul_le_mul (by linarith) hx₀_S₀.1 hr₀_pos.le h1d.le
  have hH_delta : H * (2 * δ) ^ (1 / 2 : ℝ) ≤ ε₀ / 4 := by
    have h2d : 2 * δ ≤ (ε₀ / (4 * H)) ^ 2 := by
      have := min_le_right (1 / 8) (((ε₀ / (4 * H)) ^ 2) / 2)
      linarith
    have hrpow : (2 * δ) ^ (1 / 2 : ℝ) ≤ ε₀ / (4 * H) := by
      have hpos_q : 0 < ε₀ / (4 * H) := by positivity
      calc (2 * δ) ^ (1 / 2 : ℝ)
          ≤ ((ε₀ / (4 * H)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2d (by norm_num)
        _ = ε₀ / (4 * H) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_q.le]
            norm_num
    calc H * (2 * δ) ^ (1 / 2 : ℝ)
        ≤ H * (ε₀ / (4 * H)) := mul_le_mul_of_nonneg_left hrpow hH_pos.le
      _ = ε₀ / 4 := by field_simp [hH_pos.ne']
  have hpt_lim : Tendsto (fun k ↦ x_seq (α (ψ k))) atTop (𝓝 x₀) :=
    hx₀_lim.comp (hα₂_mono.comp hψ_mono).tendsto_atTop
  have hgrad_y_lim : Tendsto (fun k ↦ ∇ (u_seq (ψ k)) y) atTop (𝓝 (∇ φ y)) :=
    (hφ_unif {y} (singleton_subset_iff.mpr hy_shell.1) isCompact_singleton).2.tendsto_at
      (mem_singleton y)
  rw [gradient_eq_zero_of_eqOn_zero_open (isOpen_puncturedBall N 1) hφ_zero hy_shell.1]
    at hgrad_y_lim
  obtain ⟨k, hk_dist, hk_gy⟩ :=
    (((Metric.tendsto_nhds.mp hpt_lim) δ hδ_pos).and
      ((Metric.tendsto_nhds.mp hgrad_y_lim) (ε₀ / 4) (by positivity))).exists
  let xk : Euc N := x_seq (α (ψ k))
  have hxk_shell : xk ∈ puncturedBall N 1 ∩ {x | r_sh < ‖x‖} := by
    refine ⟨hx_mem (α (ψ k)), ?_⟩
    change r₀ / 2 < ‖xk‖
    have hge : r₀ ≤ ‖xk‖ := (hmem_S₀ (α₁ (α₂ (ψ k)))).1
    linarith
  have hdist_le : dist xk y ≤ 2 * δ := by
    have hxy : dist x₀ y ≤ δ := by
      have hsub : x₀ - y = δ • x₀ := by
        dsimp only [y]; rw [sub_smul, one_smul, sub_sub_cancel]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      exact (mul_le_mul_of_nonneg_left hx₀_S₀.2 hδ_pos.le).trans_eq (mul_one δ)
    exact (dist_triangle xk x₀ y).trans (by linarith [hk_dist.le])
  have hdiff_grad : ‖∇ (u_seq (ψ k)) xk - ∇ (u_seq (ψ k)) y‖ ≤ ε₀ / 4 := by
    have hh := (hhold_k k).dist_le hxk_shell hy_shell
    rw [dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hK_pos.le hM_sh_nonneg),
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hh
    calc ‖∇ (u_seq (ψ k)) xk - ∇ (u_seq (ψ k)) y‖
        ≤ (K_bdry * M_sh) * dist xk y ^ (1 / 2 : ℝ) := hh
      _ ≤ H * (2 * δ) ^ (1 / 2 : ℝ) :=
          mul_le_mul (by dsimp only [H]; linarith)
            (Real.rpow_le_rpow dist_nonneg hdist_le (by norm_num))
            (Real.rpow_nonneg dist_nonneg _) hH_pos.le
      _ ≤ ε₀ / 4 := hH_delta
  have hgxk_gt : ε₀ < ‖∇ (u_seq (ψ k)) xk‖ := by
    have hlt := hx_grad (α (ψ k))
    have hpow_le : ‖xk‖ ^ (sigmaParam p + 1) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg xk) (mem_puncturedBall_iff.mp hxk_shell.1).1.le (by linarith)
    exact hlt.trans_le ((mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans_eq (one_mul _))
  have hgy_lt : ‖∇ (u_seq (ψ k)) y‖ < ε₀ / 4 := by simpa [dist_zero_right] using hk_gy
  have htri : ‖∇ (u_seq (ψ k)) xk‖ ≤
      ‖∇ (u_seq (ψ k)) xk - ∇ (u_seq (ψ k)) y‖ + ‖∇ (u_seq (ψ k)) y‖ := by
    simpa using norm_add_le (∇ (u_seq (ψ k)) xk - ∇ (u_seq (ψ k)) y) (∇ (u_seq (ψ k)) y)
  linarith

/-! ### 3. Case 2: Origin Blow-Up Rescaling (`‖x_seq m‖ → 0`) -/

private lemma rescaled_c1_and_pde {N : ℕ} {p s t κ : ℝ}
    (hs_pos : 0 < s) (ht_nonneg : 0 ≤ t)
    {φ : WeightedC1ZeroSpace N p} (hφ_norm : ‖φ‖ = 1)
    {f : WeightedC0Space N p} (hsol : solvesLt N p t κ φ f) :
    let ζ : Euc N → ℝ := fun z ↦ s ^ sigmaParam p * φ (s • z)
    let rhs : Euc N → ℝ := fun z ↦ s ^ (sigmaParam p + 2) * f (s • z)
    (∀ z ∈ puncturedBall N s⁻¹, ∇ ζ z = s ^ (sigmaParam p + 1) • ∇ (φ : Euc N → ℝ) (s • z)) ∧
    (∀ z ∈ puncturedBall N s⁻¹,
      ‖z‖ ^ sigmaParam p * |ζ z| + ‖z‖ ^ (sigmaParam p + 1) * ‖∇ ζ z‖ ≤ 1) ∧
    (∀ z ∈ puncturedBall N s⁻¹, ‖z‖ ^ (sigmaParam p + 2) * |rhs z| ≤ ‖f‖) ∧
    solvesNegLaplacianOn (puncturedBallOpens N s⁻¹) ζ
      (fun z ↦ rhs z - ltDriftTerm N p (ENNReal.ofReal (t * s ^ (xiParam N p - 1))) κ ζ z) := by
  intro ζ rhs
  have hsz_mem : ∀ {z : Euc N}, z ∈ puncturedBall N s⁻¹ ↔ s • z ∈ puncturedBall N 1 := by
    intro z
    rw [mem_puncturedBall_iff, mem_puncturedBall_iff, norm_smul, Real.norm_of_nonneg hs_pos.le,
      smul_ne_zero_iff]
    refine ⟨fun ⟨h1, hz0⟩ ↦ ⟨?_, hs_pos.ne', hz0⟩, fun ⟨h1, _, hz0⟩ ↦ ⟨?_, hz0⟩⟩
    · rwa [inv_eq_one_div, lt_div_iff₀ hs_pos, mul_comm] at h1
    · rwa [inv_eq_one_div, lt_div_iff₀ hs_pos, mul_comm]
  have hgrad_ζ : ∀ z ∈ puncturedBall N s⁻¹,
      ∇ ζ z = s ^ (sigmaParam p + 1) • ∇ (φ : Euc N → ℝ) (s • z) := fun z hz ↦ by
    have hdφ := φ.differentiableAt_of_mem_puncturedBall (hsz_mem.mp hz)
    have hsm : HasFDerivAt (fun w : Euc N ↦ s • w) (s • ContinuousLinearMap.id ℝ (Euc N)) z :=
      (hasFDerivAt_id z).const_smul s
    have hcomp : HasFDerivAt ζ
        (s ^ sigmaParam p • ((fderiv ℝ (φ : Euc N → ℝ) (s • z)).comp
          (s • ContinuousLinearMap.id ℝ (Euc N)))) z :=
      (hdφ.hasFDerivAt.comp z hsm).const_smul (s ^ sigmaParam p)
    have hf_eq : s ^ sigmaParam p • ((fderiv ℝ (φ : Euc N → ℝ) (s • z)).comp
        (s • ContinuousLinearMap.id ℝ (Euc N))) =
        toDual ℝ (Euc N) (s ^ (sigmaParam p + 1) • ∇ (φ : Euc N → ℝ) (s • z)) := by
      rw [map_smul, toDual_gradient, Real.rpow_add_one hs_pos.ne', mul_comm, mul_smul]
      ext v; simp; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hf_eq ▸ hcomp)).gradient
  refine ⟨hgrad_ζ, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · have hsz := hsz_mem.mp hz
    have hzn : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    have h1 : ‖z‖ ^ sigmaParam p * |ζ z| = ‖s • z‖ ^ sigmaParam p * |φ (s • z)| := by
      dsimp only [ζ]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _), ← mul_assoc,
        ← Real.mul_rpow (norm_nonneg z) hs_pos.le, mul_comm ‖z‖ s, hzn]
    have h2 : ‖z‖ ^ (sigmaParam p + 1) * ‖∇ ζ z‖ =
        ‖s • z‖ ^ (sigmaParam p + 1) * ‖∇ (φ : Euc N → ℝ) (s • z)‖ := by
      rw [hgrad_ζ z hz, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _),
        ← mul_assoc, ← Real.mul_rpow (norm_nonneg z) hs_pos.le, mul_comm ‖z‖ s, hzn]
    rw [h1, h2]
    exact (φ.sum_weighted_le_norm hsz).trans_eq hφ_norm
  · have hsz := hsz_mem.mp hz
    have hzn : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    have h1 : ‖z‖ ^ (sigmaParam p + 2) * |rhs z| =
        ‖s • z‖ ^ (sigmaParam p + 2) * |f (s • z)| := by
      dsimp only [rhs]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _), ← mul_assoc,
        ← Real.mul_rpow (norm_nonneg z) hs_pos.le, mul_comm ‖z‖ s, hzn]
    rw [h1]
    exact f.le_norm_of_mem_puncturedBall hsz
  · have hUV : (puncturedBallOpens N s⁻¹ : Set (Euc N)) =
        (fun z ↦ s • z) ⁻¹' (puncturedBallOpens N 1 : Set (Euc N)) := by
      ext z; simpa only [coe_puncturedBallOpens, mem_preimage] using hsz_mem
    have hscaled := solvesNegLaplacianOn_smul (s ^ sigmaParam p)
      (solvesNegLaplacianOn_comp_smul hs_pos hUV ((solvesLt_def N p t κ φ f).mp hsol))
    have hτ_nonneg : 0 ≤ t * s ^ (xiParam N p - 1) :=
      mul_nonneg ht_nonneg (Real.rpow_nonneg hs_pos.le _)
    refine (solvesNegLaplacianOn_congr (fun _ _ ↦ rfl) fun z hz ↦ ?_).mp hscaled
    have hz_pb : z ∈ puncturedBall N s⁻¹ := by rwa [coe_puncturedBallOpens] at hz
    have hz_ne : z ≠ 0 := (mem_puncturedBall_iff.mp hz_pb).2
    have hzn : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hpow_add : s ^ sigmaParam p * s ^ 2 = s ^ (sigmaParam p + 2) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos]; norm_num
    have hxi_mul : t * ‖s • z‖ ^ (xiParam N p - 1) + betaParam N p =
        (t * s ^ (xiParam N p - 1)) * ‖z‖ ^ (xiParam N p - 1) + betaParam N p := by
      rw [hzn, Real.mul_rpow hs_pos.le (norm_nonneg z), mul_assoc]
    have hrad_mul : s ^ (sigmaParam p + 2) * (⟪s • z, ∇ (φ : Euc N → ℝ) (s • z)⟫_ℝ / ‖s • z‖ ^ 2) =
        ⟪z, ∇ ζ z⟫_ℝ / ‖z‖ ^ 2 := by
      have hs2 : s ^ (sigmaParam p + 2) = s ^ (sigmaParam p + 1) * s := by
        rw [show sigmaParam p + 2 = (sigmaParam p + 1) + 1 by ring, Real.rpow_add_one hs_pos.ne']
      rw [hgrad_ζ z hz_pb, inner_smul_right, inner_smul_left, RCLike.conj_to_real, hzn, hs2]
      field_simp [hs_pos.ne', (norm_pos_iff.mpr hz_ne).ne']
    simp only [Pi.smul_apply, smul_eq_mul, ltDriftTerm_ofReal hτ_nonneg, rhs]
    rw [← mul_assoc (s ^ sigmaParam p), hpow_add, mul_sub, hxi_mul, ← mul_left_comm, hrad_mul]

private lemma solvesNegLaplacianOn_top_of_balls {N : ℕ} {ζ g : Euc N → ℝ}
    (hζ : ContDiffOn ℝ 1 ζ (puncturedDomain N ⊤))
    (hg : LocallyIntegrableOn g (puncturedDomain N ⊤) volume)
    (hballs : ∀ M : ℝ, 0 < M → solvesNegLaplacianOn (puncturedBallOpens N M) ζ g) :
    solvesNegLaplacianOn (puncturedDomain N ⊤) ζ g := by
  rw [solvesNegLaplacianOn_def]
  refine ⟨hζ, hg, fun η ↦ ?_⟩
  obtain ⟨M, hM_pos, hsub_ball⟩ := η.hasCompactSupport.isBounded.subset_ball_lt 0 0
  have htsupp_M : tsupport (η : Euc N → ℝ) ⊆ puncturedBallOpens N M := fun x hx ↦ by
    have hx_ne : x ≠ 0 := (mem_puncturedDomain_iff.mp (η.tsupport_subset hx)).2
    have hx_lt : ‖x‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hsub_ball hx
    exact mem_puncturedBallOpens_iff.mpr ⟨hx_lt, hx_ne⟩
  let η_M : 𝓓(puncturedBallOpens N M, ℝ) := ⟨η, η.contDiff, η.hasCompactSupport, htsupp_M⟩
  exact ((solvesNegLaplacianOn_def (puncturedBallOpens N M) ζ g).mp (hballs M hM_pos)).2.2 η_M

private lemma false_of_case_two_blowup_at_zero {N : ℕ} {p κ ε₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) (hε₀ : 0 < ε₀)
    {t_seq : ℕ → ℝ} (ht_nonneg : ∀ m, 0 ≤ t_seq m)
    {φ_seq : ℕ → WeightedC1ZeroSpace N p} (hφ_norm : ∀ m, ‖φ_seq m‖ = 1)
    (hφ_mean : ∀ m, φ_seq m ∈ zeroMeanC1Subspace N p)
    {f_seq : ℕ → WeightedC0Space N p} (hf_le1 : ∀ m, ‖f_seq m‖ ≤ 1)
    (hf_tend : Tendsto (fun m ↦ ‖f_seq m‖) atTop (𝓝 0))
    (hsol : ∀ m, solvesLt N p (t_seq m) κ (φ_seq m) (f_seq m))
    {x_seq : ℕ → Euc N} (hx_mem : ∀ m, x_seq m ∈ puncturedBall N 1)
    (hx_grad : ∀ m, ε₀ < ‖x_seq m‖ ^ (sigmaParam p + 1) * ‖∇ (φ_seq m : Euc N → ℝ) (x_seq m)‖)
    (hs_tend : Tendsto (fun m ↦ ‖x_seq m‖) atTop (𝓝 0)) :
    False := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hs_pos_raw : ∀ m, 0 < ‖x_seq m‖ :=
    fun m ↦ norm_pos_iff.mpr (mem_puncturedBall_iff.mp (hx_mem m)).2
  let z_raw : ℕ → Euc N := fun m ↦ ‖x_seq m‖⁻¹ • x_seq m
  have hz_raw_sph : ∀ m, z_raw m ∈ Metric.sphere (0 : Euc N) 1 := fun m ↦ by
    simp [z_raw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos_raw m).le),
      inv_mul_cancel₀ (hs_pos_raw m).ne']
  obtain ⟨z₀, hz₀_sph, α₁, hα₁_mono, hz₀_lim⟩ :=
    (isCompact_sphere (0 : Euc N) 1).tendsto_subseq hz_raw_sph
  let τ_raw : ℕ → ℝ := fun m ↦ t_seq m * ‖x_seq m‖ ^ (xiParam N p - 1)
  obtain ⟨τ_lim, -, α₂, hα₂_mono, hτ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set ℝ≥0∞)).tendsto_subseq
      fun m ↦ Set.mem_univ (ENNReal.ofReal (τ_raw (α₁ m)))
  let α : ℕ → ℕ := α₁ ∘ α₂
  have hα_mono : StrictMono α := hα₁_mono.comp hα₂_mono
  let s_seq : ℕ → ℝ := fun m ↦ ‖x_seq (α m)‖
  let R_seq : ℕ → ℝ := fun m ↦ (s_seq m)⁻¹
  let τ_seq : ℕ → ℝ := fun m ↦ τ_raw (α m)
  let z_seq : ℕ → Euc N := fun m ↦ z_raw (α m)
  have hs_pos : ∀ m, 0 < s_seq m := fun m ↦ hs_pos_raw (α m)
  have hs_lt1 : ∀ m, s_seq m < 1 := fun m ↦ (mem_puncturedBall_iff.mp (hx_mem (α m))).1
  have hs_seq_tend : Tendsto s_seq atTop (𝓝 0) := hs_tend.comp hα_mono.tendsto_atTop
  have hR_tend : Tendsto R_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    filter_upwards [(Metric.tendsto_nhds.mp hs_seq_tend) M⁻¹ (inv_pos.mpr hM_pos)] with m hm
    have hslt : s_seq m < M⁻¹ := by simpa [Real.dist_eq, abs_of_pos (hs_pos m)] using hm
    have hgt : M < R_seq m := by
      dsimp only [R_seq]
      exact (lt_inv_comm₀ (hs_pos m) hM_pos).mp hslt
    exact (le_max_left B 1).trans hgt.le
  let ζ_seq : ℕ → Euc N → ℝ := fun m z ↦ (s_seq m) ^ sigmaParam p * φ_seq (α m) (s_seq m • z)
  let rhs_seq : ℕ → Euc N → ℝ :=
    fun m z ↦ (s_seq m) ^ (sigmaParam p + 2) * f_seq (α m) (s_seq m • z)
  let G_seq : ℕ → Euc N → ℝ :=
    fun m z ↦ rhs_seq m z - ltDriftTerm N p (ENNReal.ofReal (τ_seq m)) κ (ζ_seq m) z
  have hresc := fun m ↦ rescaled_c1_and_pde (hs_pos m) (ht_nonneg (α m)) (hφ_norm (α m))
    (hsol (α m))
  have hτ_nonneg : ∀ m, 0 ≤ τ_seq m := fun m ↦
    mul_nonneg (ht_nonneg (α m)) (Real.rpow_nonneg (hs_pos m).le _)
  have hG_bdd : ∀ a b : ℝ, 0 < a → a < b → ∃ B_ab ≥ 0, ∃ m₀ : ℕ,
      ∀ m ≥ m₀, ∀ z : Euc N, a ≤ ‖z‖ → ‖z‖ ≤ b → |G_seq m z| ≤ B_ab := by
    intro a b ha_pos _
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hR_tend.eventually_gt_atTop b)
    refine ⟨(1 + |κ| / betaParam N p) / a ^ (sigmaParam p + 2), by positivity, m₀,
      fun m hm z haz hzb ↦ ?_⟩
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (ha_pos.trans_le haz).ne'
    have hz_pb : z ∈ puncturedBall N (R_seq m) :=
      mem_puncturedBall_iff.mpr ⟨hzb.trans_lt (hm₀ m hm), hz_ne⟩
    have hpow : a ^ (sigmaParam p + 2) ≤ ‖z‖ ^ (sigmaParam p + 2) :=
      Real.rpow_le_rpow ha_pos.le haz (by linarith)
    have hapow_pos : 0 < a ^ (sigmaParam p + 2) := Real.rpow_pos_of_pos ha_pos _
    have hrhs_le : |rhs_seq m z| ≤ 1 / a ^ (sigmaParam p + 2) := by
      have hw := ((hresc m).2.2.1 z hz_pb).trans (hf_le1 (α m))
      exact ((le_div_iff₀' (Real.rpow_pos_of_pos (ha_pos.trans_le haz) _)).mpr hw).trans
        (div_le_div_of_nonneg_left zero_le_one hapow_pos hpow)
    have hdr_le : |ltDriftTerm N p (ENNReal.ofReal (τ_seq m)) κ (ζ_seq m) z| ≤
        (|κ| / betaParam N p) / a ^ (sigmaParam p + 2) := by
      have hsum := (hresc m).2.1 z hz_pb
      have hw0 : 0 ≤ ‖z‖ ^ sigmaParam p * |ζ_seq m z| :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (abs_nonneg _)
      exact (abs_ltDriftTerm_ofReal_le hN hp_lo (hτ_nonneg m) hz_ne (by linarith)).trans
        (div_le_div_of_nonneg_left (div_nonneg (abs_nonneg κ) hβ.le) hapow_pos hpow)
    calc |G_seq m z|
        ≤ |rhs_seq m z| + |ltDriftTerm N p (ENNReal.ofReal (τ_seq m)) κ (ζ_seq m) z| := abs_sub _ _
      _ ≤ 1 / a ^ (sigmaParam p + 2) + (|κ| / betaParam N p) / a ^ (sigmaParam p + 2) :=
          add_le_add hrhs_le hdr_le
      _ = (1 + |κ| / betaParam N p) / a ^ (sigmaParam p + 2) := (add_div _ _ _).symm
  obtain ⟨ζ, ψ, hψ_mono, hζ_c1, hζ_unif, hζ_bdd⟩ :=
    exists_subseq_tendsto_puncturedUniv_shell (by omega) p hR_tend (fun m ↦ (hresc m).2.2.2)
      zero_le_one (fun m z hz ↦ (hresc m).2.1 z hz) hG_bdd
  have hζ_c1_dom : ContDiffOn ℝ 1 ζ (puncturedDomain N ⊤) := by
    rw [coe_puncturedDomain_top]; exact hζ_c1
  have hζ_w1 : isWeightedC1ZeroOn N p ⊤ ζ := by
    rw [isWeightedC1ZeroOn_def]
    refine ⟨hζ_c1_dom, fun _ _ htop ↦ False.elim (ENNReal.top_ne_ofReal htop),
      1, zero_le_one, fun x hx ↦ hζ_bdd x (mem_puncturedDomain_iff.mp hx).2⟩
  have hζ_mean : hasZeroSphericalMeanOn N ⊤ ζ := by
    refine hasZeroSphericalMeanOn_of_tendstoUniformlyOn hζ_c1_dom
      (fun K hK_sub hK_cpt ↦ (hζ_unif K (by rwa [coe_puncturedDomain_top] at hK_sub) hK_cpt).1)
      fun r hr0 _ ↦ ?_
    have hsr_tend : Tendsto (fun k ↦ s_seq (ψ k) * r) atTop (𝓝 0) := by
      simpa using (hs_seq_tend.comp hψ_mono.tendsto_atTop).mul_const r
    filter_upwards [hsr_tend.eventually (Iio_mem_nhds zero_lt_one)] with k hsr_lt
    have hsr_pos : 0 < s_seq (ψ k) * r := mul_pos (hs_pos (ψ k)) hr0
    have hval : (fun θ : UnitS N ↦ ζ_seq (ψ k) (r • (θ : Euc N))) =
        fun θ : UnitS N ↦
          (s_seq (ψ k)) ^ sigmaParam p * φ_seq (α (ψ k)) ((s_seq (ψ k) * r) • (θ : Euc N)) :=
      funext fun θ ↦ by dsimp only [ζ_seq]; rw [smul_smul]
    rw [hval]
    refine ⟨?_, ?_⟩
    · refine continuous_const.mul
        ((φ_seq (α (ψ k))).continuousOn_puncturedClosedBall.comp_continuous
          (continuous_subtype_val.const_smul (s_seq (ψ k) * r)) fun θ ↦ ?_)
      have hn : ‖(s_seq (ψ k) * r) • (θ : Euc N)‖ = s_seq (ψ k) * r := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hsr_pos.le]
      exact mem_puncturedClosedBall_iff.mpr
        ⟨hn.trans_le (le_of_lt hsr_lt), norm_ne_zero_iff.mp (by linarith)⟩
    · rw [integral_const_mul,
        (mem_zeroMeanC1Subspace_iff.mp (hφ_mean (α (ψ k)))) (s_seq (ψ k) * r)
          ⟨hsr_pos, le_of_lt hsr_lt⟩,
        mul_zero]
  have hζ_sol : solvesLtOn N p ⊤ τ_lim κ ζ 0 := by
    rw [solvesLtOn_def]
    refine solvesNegLaplacianOn_top_of_balls hζ_c1_dom
      (locallyIntegrableOn_neg_ltDriftTerm hN hp_lo hζ_c1_dom) fun M hM_pos ↦ ?_
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
      ((hR_tend.comp hψ_mono.tendsto_atTop).eventually_gt_atTop M)
    let sh : ℕ → ℕ := fun j ↦ j + k₀
    have hsh_tend : Tendsto sh atTop atTop :=
      tendsto_atTop_mono (fun j ↦ Nat.le_add_right j k₀) tendsto_id
    have hM_sub_compl : (puncturedBallOpens N M : Set (Euc N)) ⊆ {0}ᶜ := fun x hx ↦
      mem_compl_singleton_iff.mpr (mem_puncturedBallOpens_iff.mp hx).2
    refine solvesNegLaplacianOn_of_tendstoUniformlyOn
      (u_seq := fun j ↦ ζ_seq (ψ (sh j))) (g_seq := fun j ↦ G_seq (ψ (sh j)))
      (fun j ↦ solvesNegLaplacianOn_mono ((hresc (ψ (sh j))).2.2.2) fun x hx ↦ by
        have hlt : M < R_seq (ψ (sh j)) := hk₀ (sh j) (Nat.le_add_left k₀ j)
        exact mem_puncturedBallOpens_iff.mpr ⟨(mem_puncturedBallOpens_iff.mp hx).1.trans hlt,
          (mem_puncturedBallOpens_iff.mp hx).2⟩)
      (hζ_c1.mono hM_sub_compl)
      ((locallyIntegrableOn_neg_ltDriftTerm hN hp_lo hζ_c1_dom).mono_set
        (by rw [coe_puncturedDomain_top]; exact hM_sub_compl))
      (fun K hK_sub hK_cpt ↦
        (((hζ_unif K (hK_sub.trans hM_sub_compl) hK_cpt).2.tendstoUniformlyOnFilter).mono_left
          hsh_tend).tendstoUniformlyOn)
      fun K hK_sub hK_cpt ↦ ?_
    have hK_compl : K ⊆ {0}ᶜ := hK_sub.trans hM_sub_compl
    have hrhs_K : TendstoUniformlyOn (fun j z ↦ rhs_seq (ψ (sh j)) z) (0 : Euc N → ℝ) atTop K := by
      by_cases hKe : K = ∅
      · subst hKe; simp [tendstoUniformlyOn_empty]
      obtain ⟨zm, hzm_K, hzm⟩ :=
        hK_cpt.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hKe) continuous_norm.continuousOn
      have ham : 0 < ‖zm‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp (hK_compl hzm_K))
      have hfn := (hf_tend.comp ((hα_mono.comp hψ_mono).tendsto_atTop.comp hsh_tend)).div_const
        (‖zm‖ ^ (sigmaParam p + 2))
      rw [zero_div] at hfn
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hfn) ε hε] with j hj z hzK
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
      have hz_pb : z ∈ puncturedBall N (R_seq (ψ (sh j))) := by
        have hxM := mem_puncturedBallOpens_iff.mp (hK_sub hzK)
        exact mem_puncturedBall_iff.mpr ⟨hxM.1.trans (hk₀ (sh j) (Nat.le_add_left k₀ j)), hxM.2⟩
      have hpow : ‖zm‖ ^ (sigmaParam p + 2) ≤ ‖z‖ ^ (sigmaParam p + 2) :=
        Real.rpow_le_rpow ham.le (hzm hzK) (by linarith)
      have hw := (hresc (ψ (sh j))).2.2.1 z hz_pb
      have hle : |rhs_seq (ψ (sh j)) z| ≤ ‖f_seq (α (ψ (sh j)))‖ / ‖zm‖ ^ (sigmaParam p + 2) :=
        ((le_div_iff₀' (Real.rpow_pos_of_pos (ham.trans_le (hzm hzK)) _)).mpr hw).trans
          (div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos ham _) hpow)
      have hnn : 0 ≤ ‖f_seq (α (ψ (sh j)))‖ / ‖zm‖ ^ (sigmaParam p + 2) :=
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg ham.le _)
      dsimp only [Function.comp_apply] at hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hj
      exact hle.trans_lt hj
    have hdr_K := tendstoUniformlyOn_ltDriftTerm (κ := κ) hN hp_lo (fun j ↦ hτ_nonneg (ψ (sh j)))
      ((hτ_lim.comp hψ_mono.tendsto_atTop).comp hsh_tend) hK_compl hK_cpt
      (((toDual ℝ (Euc N)).symm.continuous.comp_continuousOn
        (hζ_c1.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)).mono hK_compl)
      (((hζ_unif K hK_compl hK_cpt).2.tendstoUniformlyOnFilter).mono_left
        hsh_tend).tendstoUniformlyOn
    exact hrhs_K.sub hdr_K
  have hζ_zero : ∀ z ∈ ({0}ᶜ : Set (Euc N)), ζ z = 0 := fun z hz ↦
    eq_zero_of_hasZeroSphericalMeanOn_of_solvesLtOn hN hp_lo hp_hi ENNReal.zero_lt_top hκ hζ_w1
      hζ_mean hζ_sol z (mem_puncturedDomain_iff.mpr ⟨eNorm_lt_top, mem_compl_singleton_iff.mp hz⟩)
  let K₀ : Set (Euc N) := Metric.closedBall z₀ (1 / 2)
  have hz₀_norm : ‖z₀‖ = 1 := by simpa using hz₀_sph
  have hK₀_sub : K₀ ⊆ {0}ᶜ := fun z hz ↦ by
    have hd : ‖z - z₀‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have htri : ‖z₀‖ ≤ ‖z‖ + ‖z₀ - z‖ := by simpa using norm_add_le z (z₀ - z)
    rw [norm_sub_rev] at htri
    exact mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
  have hgrad_unif_K₀ : TendstoUniformlyOn (fun k ↦ ∇ (ζ_seq (ψ k))) 0 atTop K₀ :=
    ((hζ_unif K₀ hK₀_sub (isCompact_closedBall _ _)).2).congr_right fun z hz ↦
      gradient_eq_zero_of_eqOn_zero_open isClosed_singleton.isOpen_compl hζ_zero (hK₀_sub hz)
  have hz_lim : Tendsto (fun k ↦ z_seq (ψ k)) atTop (𝓝 z₀) :=
    hz₀_lim.comp (hα₂_mono.comp hψ_mono).tendsto_atTop
  obtain ⟨k, hk_ball, hk_unif⟩ :=
    ((hz_lim.eventually (Metric.closedBall_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2))).and
      ((Metric.tendstoUniformlyOn_iff.mp hgrad_unif_K₀) (ε₀ / 2) (half_pos hε₀))).exists
  have hzk_pb : z_seq (ψ k) ∈ puncturedBall N (R_seq (ψ k)) := by
    have hzn : ‖z_seq (ψ k)‖ = 1 := by simpa using hz_raw_sph (α (ψ k))
    have hR1 : 1 < R_seq (ψ k) := one_lt_inv₀ (hs_pos (ψ k)) |>.mpr (hs_lt1 (ψ k))
    exact mem_puncturedBall_iff.mpr ⟨hzn.trans_lt hR1, norm_ne_zero_iff.mp (by linarith)⟩
  have hzk_gt : ε₀ < ‖∇ (ζ_seq (ψ k)) (z_seq (ψ k))‖ := by
    have hge_eq : ‖∇ (ζ_seq (ψ k)) (z_seq (ψ k))‖ =
        ‖x_seq (α (ψ k))‖ ^ (sigmaParam p + 1) *
          ‖∇ (φ_seq (α (ψ k)) : Euc N → ℝ) (x_seq (α (ψ k)))‖ := by
      rw [(hresc (ψ k)).1 (z_seq (ψ k)) hzk_pb, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (hs_pos (ψ k)).le _)]
      dsimp only [s_seq, z_seq, z_raw]
      rw [smul_inv_smul₀ (hs_pos_raw (α (ψ k))).ne']
    exact hge_eq.symm ▸ hx_grad (α (ψ k))
  have hzk_lt : ‖∇ (ζ_seq (ψ k)) (z_seq (ψ k))‖ < ε₀ / 2 := by
    simpa [dist_zero_left] using hk_unif (z_seq (ψ k)) hk_ball
  linarith

/-! ### 4. Main Uniform A Priori Estimates -/

/-- **Uniform weighted `C¹` a priori estimate for `L_t^±` on the zero-mean subspace (`0 ≤ t`).**
For `3 ≤ N`, `(N : ℝ) / ((N : ℝ) - 1) < p < 2`, and `κ = p` or `κ = -p`, there exists a constant
`C > 0` depending only on `N`, `p`, and `κ` such that `‖φ‖ ≤ C * ‖f‖` for every `0 ≤ t`,
`φ ∈ zeroMeanC1Subspace N p`, and `f ∈ zeroMeanC0Subspace N p` solving `solvesLt N p t κ φ f`. -/
theorem apriori_estimate_zeroMean {N : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) :
    ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
      ∀ {φ : WeightedC1ZeroSpace N p} {f : WeightedC0Space N p},
        φ ∈ zeroMeanC1Subspace N p → f ∈ zeroMeanC0Subspace N p →
        solvesLt N p t κ φ f → ‖φ‖ ≤ C * ‖f‖ := by
  by_contra! h_contra
  have hex : ∀ m : ℕ, ∃ (t : ℝ) (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p),
      0 ≤ t ∧ φ ∈ zeroMeanC1Subspace N p ∧ f ∈ zeroMeanC0Subspace N p ∧
      solvesLt N p t κ φ f ∧ ((m : ℝ) + 1) * ‖f‖ < ‖φ‖ := fun m ↦ by
    obtain ⟨t, ht, φ, f, hφ, hf, hsol, hlt⟩ := h_contra ((m : ℝ) + 1) (by positivity)
    exact ⟨t, φ, f, ht, hφ, hf, hsol, hlt⟩
  choose t_raw φ_raw f_raw ht_raw hφ_raw _ hsol_raw hlt_raw using hex
  have hnorm_pos : ∀ m, 0 < ‖φ_raw m‖ := fun m ↦
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg (f_raw m))) (hlt_raw m)
  let φ_seq : ℕ → WeightedC1ZeroSpace N p := fun m ↦ (‖φ_raw m‖)⁻¹ • φ_raw m
  let f_seq : ℕ → WeightedC0Space N p := fun m ↦ (‖φ_raw m‖)⁻¹ • f_raw m
  have hφ_norm : ∀ m, ‖φ_seq m‖ = 1 := fun m ↦ by
    dsimp only [φ_seq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hnorm_pos m).le),
      inv_mul_cancel₀ (hnorm_pos m).ne']
  have hφ_mean : ∀ m, φ_seq m ∈ zeroMeanC1Subspace N p :=
    fun m ↦ (zeroMeanC1Subspace N p).smul_mem _ (hφ_raw m)
  have hsol_seq : ∀ m, solvesLt N p (t_raw m) κ (φ_seq m) (f_seq m) :=
    fun m ↦ solvesLt_smul (‖φ_raw m‖)⁻¹ (hsol_raw m)
  have hf_bound : ∀ m, ‖f_seq m‖ < 1 / ((m : ℝ) + 1) := fun m ↦ by
    dsimp only [f_seq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hnorm_pos m).le),
      inv_mul_eq_div, div_lt_div_iff₀ (hnorm_pos m) (by positivity), one_mul, mul_comm]
    exact hlt_raw m
  have hf_le1 : ∀ m, ‖f_seq m‖ ≤ 1 := fun m ↦
    (hf_bound m).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  have hf_tend : Tendsto (fun m ↦ ‖f_seq m‖) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ norm_nonneg (f_seq m)) (fun m ↦ (hf_bound m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  let ε₀ : ℝ := 1 / (2 * (1 + 1 / sigmaParam p))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hex_x : ∀ m, ∃ x ∈ puncturedBall N 1,
      ε₀ < ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ_seq m : Euc N → ℝ) x‖ := fun m ↦ by
    by_contra! hle
    have hnorm_le := WeightedC1ZeroSpace.norm_le_of_weighted_grad_le hp1 hp_hi hε₀_pos.le
      (φ_seq m) hle
    have h1σ : 1 + 1 / sigmaParam p ≠ 0 := by positivity
    have heq : (1 + 1 / sigmaParam p) * ε₀ = 1 / 2 := by
      dsimp only [ε₀]; field_simp [h1σ]
    rw [hφ_norm m, heq] at hnorm_le
    linarith
  choose x_raw hx_raw_mem hx_raw_grad using hex_x
  have hx_Icc : ∀ m, ‖x_raw m‖ ∈ Icc (0 : ℝ) 1 := fun m ↦
    ⟨norm_nonneg _, (mem_puncturedBall_iff.mp (hx_raw_mem m)).1.le⟩
  obtain ⟨s₀, hs₀_Icc, α₀, hα₀_mono, hs₀_lim⟩ := isCompact_Icc.tendsto_subseq hx_Icc
  rcases eq_or_lt_of_le hs₀_Icc.1 with rfl | hs₀_pos
  · exact false_of_case_two_blowup_at_zero hN hp_lo hp_hi hκ hε₀_pos
      (fun m ↦ ht_raw (α₀ m)) (fun m ↦ hφ_norm (α₀ m)) (fun m ↦ hφ_mean (α₀ m))
      (fun m ↦ hf_le1 (α₀ m)) (hf_tend.comp hα₀_mono.tendsto_atTop)
      (fun m ↦ hsol_seq (α₀ m)) (fun m ↦ hx_raw_mem (α₀ m)) (fun m ↦ hx_raw_grad (α₀ m)) hs₀_lim
  · exact false_of_case_one_away_from_zero hN hp_lo hp_hi hκ hε₀_pos hs₀_pos
      (fun m ↦ ht_raw (α₀ m)) (fun m ↦ hφ_norm (α₀ m)) (fun m ↦ hφ_mean (α₀ m))
      (fun m ↦ hf_le1 (α₀ m)) (hf_tend.comp hα₀_mono.tendsto_atTop)
      (fun m ↦ hsol_seq (α₀ m)) (fun m ↦ hx_raw_mem (α₀ m)) (fun m ↦ hx_raw_grad (α₀ m)) hs₀_lim

/-- **Uniform weighted `C¹` a priori estimate for `L_t^±` on the zero-mean subspace (`0 < t`).**
For `3 ≤ N`, `(N : ℝ) / ((N : ℝ) - 1) < p < 2`, and `κ = p` or `κ = -p`, there exists a constant
`C > 0` depending only on `N`, `p`, and `κ` such that `‖φ‖ ≤ C * ‖f‖` for every `0 < t`,
`φ ∈ zeroMeanC1Subspace N p`, and `f ∈ zeroMeanC0Subspace N p` solving `solvesLt N p t κ φ f`. -/
theorem apriori_estimate_zeroMean_pos {N : ℕ} {p κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2)
    (hκ : κ = p ∨ κ = -p) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∀ {φ : WeightedC1ZeroSpace N p} {f : WeightedC0Space N p},
        φ ∈ zeroMeanC1Subspace N p → f ∈ zeroMeanC0Subspace N p →
        solvesLt N p t κ φ f → ‖φ‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hest⟩ := apriori_estimate_zeroMean hN hp_lo hp_hi hκ
  exact ⟨C, hC, fun ht ↦ hest ht.le⟩

end Papers.arxiv_2503_09818
