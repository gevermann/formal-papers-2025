module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.Compactness
public import PaperLib.Analysis.Sobolev.Duality.Basic
public import Papers.arxiv_2511_21447.FrechetCalculus
public import Papers.arxiv_2511_21447.NehariManifold
public import Papers.arxiv_2511_21447.NemytskiiCalculus
public import Papers.arxiv_2511_21447.PalaisSmale
public import Papers.arxiv_2511_21447.SobolevFramework

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# $(S_+)$ Compactness of the $p$-Laplacian and Palais–Smale Convergence

This module establishes the $(S_+)$ property of the $p$-Laplacian on $W^{1,p}_0(\Omega, m)$ for
both superquadratic ($p \ge 2$) and subquadratic ($1 < p < 2$) exponents and deduces that every
bounded Palais–Smale sequence for $J_{\lambda,\mu}$ admits a strongly convergent subsequence in
$W^{1,p}_0(\Omega, m)^2$ whose limit is a weak solution of $(E_{\lambda,\mu})$.

## Main declarations

* `Papers.arxiv_2511_21447.exists_subseq_tendsto_of_bounded_ps`

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 3 (Rellich–Kondrachov and
  $(S_+)$ compactness of Palais–Smale sequences, lines 366–412):
  `Papers.arxiv_2511_21447.exists_subseq_tendsto_of_bounded_ps`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

section SPlusCompactness

variable {N : ℕ} [NeZero N]

/-- A compact linear operator maps bounded weakly convergent sequences to strongly convergent
sequences. -/
private lemma tendsto_of_isCompactOperator_of_tendsto_weak
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : IsCompactOperator T)
    {x : ℕ → E} {x₀ : E}
    (hbdd : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 (T x₀)) := by
  obtain ⟨B, hB⟩ := hbdd
  rw [Metric.tendsto_atTop]
  by_contra! hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (T (x n)) (T x₀) :=
    Filter.frequently_atTop.mpr hfreq
  obtain ⟨ψ, hψ_mono, hψ_dist⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hsub_bdd : IsBounded (range (fun m ↦ x (ψ m))) :=
    isBounded_iff_forall_norm_le.mpr ⟨B, by rintro _ ⟨m, rfl⟩; exact hB (ψ m)⟩
  have hcomp : IsCompact (closure (T '' range (fun m ↦ x (ψ m)))) :=
    hT.isCompact_closure_image_of_bounded hsub_bdd
  obtain ⟨y, _, ψ₂, hψ₂_mono, hconv⟩ := hcomp.tendsto_subseq
    (fun m ↦ subset_closure ⟨x (ψ m), ⟨m, rfl⟩, rfl⟩)
  have hy_eq : y = T x₀ := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ℓ ↦ ?_
    have h1 : Tendsto (fun m ↦ ℓ (T (x (ψ (ψ₂ m))))) atTop (𝓝 (ℓ y)) :=
      (ℓ.continuous.tendsto y).comp hconv
    have h2 : Tendsto (fun m ↦ ℓ (T (x (ψ (ψ₂ m))))) atTop (𝓝 (ℓ (T x₀))) := by
      have hw := (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (ℓ.comp T)
      simpa only [ContinuousLinearMap.comp_apply, Function.comp_def] using
        hw.comp (hψ_mono.comp hψ₂_mono).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  rw [hy_eq] at hconv
  have hdist0 : Tendsto (fun m ↦ dist (T (x (ψ (ψ₂ m)))) (T x₀)) atTop (𝓝 0) := by
    simpa only [dist_self, Function.comp_def] using hconv.dist (tendsto_const_nhds (x := T x₀))
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdist0 ε hε_pos
  have h1 := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
  linarith [hψ_dist (ψ₂ M)]

omit [NeZero N] in
private lemma norm_sub_rpow_le_subquadratic_young
    {p ε : ℝ} (hp : 1 < p) (hp_lt2 : p < 2) (hε_pos : 0 < ε)
    (ξ η : EuclideanSpace ℝ (Fin N)) :
    ‖ξ - η‖ ^ p ≤ (p / 2) * ε⁻¹ * ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ +
      (((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) * 2 ^ p) *
        (‖ξ‖ ^ p + ‖η‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp2_pos : 0 < 2 - p := sub_pos.mpr hp_lt2
  set D : ℝ := ⟪pLaplaceVec p ξ - pLaplaceVec p η, ξ - η⟫_ℝ
  set S : ℝ := ‖ξ‖ + ‖η‖
  have hD_nn : 0 ≤ D := inner_pLaplaceVec_sub_nonneg hp ξ η
  have hS_nn : 0 ≤ S := by positivity
  have htl := subquadratic_mul_norm_sub_rpow_le_rpow_inner_pLaplaceVec_sub hp hp_lt2.le ξ η
  have hnorm_le : ‖ξ - η‖ ^ p ≤ (p - 1)⁻¹ * D ^ (p / 2) * S ^ (p * (2 - p) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left htl (inv_nonneg.mpr hp1_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hp1_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by ring)
  set A₁ : ℝ := ε⁻¹ * D
  set B₂ : ℝ := ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) * S ^ p
  have hA1_nn : 0 ≤ A₁ := by positivity
  have hB2_nn : 0 ≤ B₂ := by positivity
  have hprod_eq : A₁ ^ (p / 2) * B₂ ^ ((2 - p) / 2) =
      (p - 1)⁻¹ * D ^ (p / 2) * S ^ (p * (2 - p) / 2) := by
    dsimp only [A₁, B₂]
    rw [Real.mul_rpow (inv_nonneg.mpr hε_pos.le) hD_nn,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hS_nn p),
      Real.mul_rpow (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg hp1_pos.le _),
      Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le,
      ← Real.rpow_mul hε_pos.le, ← Real.rpow_mul hp1_pos.le, ← Real.rpow_mul hS_nn]
    have he1 : -(p / 2) + (p / (2 - p)) * ((2 - p) / 2) = 0 := by
      field_simp [hp2_pos.ne']; ring
    have he2 : -(2 / (2 - p)) * ((2 - p) / 2) = -1 := by
      field_simp [hp2_pos.ne']
    have he3 : p * ((2 - p) / 2) = p * (2 - p) / 2 := by ring
    rw [he2, he3, Real.rpow_neg_one]
    calc ε ^ (-(p / 2)) * D ^ (p / 2) *
          (ε ^ ((p / (2 - p)) * ((2 - p) / 2)) * (p - 1)⁻¹ * S ^ (p * (2 - p) / 2))
        = (ε ^ (-(p / 2)) * ε ^ ((p / (2 - p)) * ((2 - p) / 2))) *
            (p - 1)⁻¹ * D ^ (p / 2) * S ^ (p * (2 - p) / 2) := by ring
      _ = ε ^ (-(p / 2) + (p / (2 - p)) * ((2 - p) / 2)) *
            (p - 1)⁻¹ * D ^ (p / 2) * S ^ (p * (2 - p) / 2) := by
          rw [← Real.rpow_add hε_pos]
      _ = (p - 1)⁻¹ * D ^ (p / 2) * S ^ (p * (2 - p) / 2) := by
          rw [he1, Real.rpow_zero, one_mul]
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (by positivity : 0 ≤ p / 2) (by positivity : 0 ≤ (2 - p) / 2) hA1_nn hB2_nn (by ring)
  rw [hprod_eq] at hgm
  have hsum_rpow : S ^ p ≤ 2 ^ p * (‖ξ‖ ^ p + ‖η‖ ^ p) := by
    have hmax1 : S ≤ 2 * max ‖ξ‖ ‖η‖ := by
      dsimp only [S]
      rcases le_total ‖ξ‖ ‖η‖ with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; linarith
    have hmax2 : (max ‖ξ‖ ‖η‖) ^ p ≤ ‖ξ‖ ^ p + ‖η‖ ^ p := by
      rcases le_total ‖ξ‖ ‖η‖ with hle | hle
      · rw [max_eq_right hle]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [max_eq_left hle]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    calc S ^ p ≤ (2 * max ‖ξ‖ ‖η‖) ^ p := Real.rpow_le_rpow hS_nn hmax1 hp0.le
      _ = 2 ^ p * (max ‖ξ‖ ‖η‖) ^ p := Real.mul_rpow zero_le_two (by positivity)
      _ ≤ 2 ^ p * (‖ξ‖ ^ p + ‖η‖ ^ p) := mul_le_mul_of_nonneg_left hmax2 (by positivity)
  have hB2_le : ((2 - p) / 2) * B₂ ≤
      (((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) * 2 ^ p) *
        (‖ξ‖ ^ p + ‖η‖ ^ p) := by
    dsimp only [B₂]
    calc ((2 - p) / 2) * (ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) * S ^ p)
        = (((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p)))) * S ^ p := by ring
      _ ≤ (((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p)))) *
            (2 ^ p * (‖ξ‖ ^ p + ‖η‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = (((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) * 2 ^ p) *
            (‖ξ‖ ^ p + ‖η‖ ^ p) := by ring
  calc ‖ξ - η‖ ^ p
      ≤ (p - 1)⁻¹ * D ^ (p / 2) * S ^ (p * (2 - p) / 2) := hnorm_le
    _ ≤ (p / 2) * A₁ + ((2 - p) / 2) * B₂ := hgm
    _ ≤ (p / 2) * ε⁻¹ * D +
          (((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) * 2 ^ p) *
            (‖ξ‖ ^ p + ‖η‖ ^ p) := by
        dsimp only [A₁]
        rw [← mul_assoc]
        exact add_le_add le_rfl hB2_le

omit [NeZero N] in
private lemma integrable_inner_pLaplaceVec_sub_gradient
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u v : W1p0 m Ω (ENNReal.ofReal p)) :
    Integrable (fun x ↦
      ⟪pLaplaceVec p (W1p.gradient u.1 x) - pLaplaceVec p (W1p.gradient v.1 x),
        W1p.gradient (u - v).1 x⟫_ℝ) (m.restrict Ω) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_enn : 1 < ENNReal.ofReal p := by rwa [ENNReal.one_lt_ofReal]
  have h1 := integrable_inner_pLaplaceVec_gradient hp1_enn ENNReal.ofReal_ne_top u.1 (u - v).1
  have h2 := integrable_inner_pLaplaceVec_gradient hp1_enn ENNReal.ofReal_ne_top v.1 (u - v).1
  rw [ENNReal.toReal_ofReal hp0.le] at h1 h2
  exact (h1.sub h2).congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Pi.sub_apply, inner_sub_left])

omit [NeZero N] in
private lemma ae_gradient_sub
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u v : W1p0 m Ω (ENNReal.ofReal p)) :
    ∀ᵐ x ∂m.restrict Ω,
      W1p.gradient (u - v).1 x = W1p.gradient u.1 x - W1p.gradient v.1 x := by
  have hgrad_eq : W1p.gradient (u - v).1 = W1p.gradient u.1 - W1p.gradient v.1 := by
    rw [Submodule.coe_sub, W1p.gradient_sub]
  rw [hgrad_eq]
  exact (Lp.coeFn_sub (W1p.gradient u.1) (W1p.gradient v.1)).mono fun x hx ↦ hx

omit [NeZero N] in
private lemma norm_gradient_rpow_eq_integral
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (u : W1p0 m Ω (ENNReal.ofReal p)) :
    ‖W1p.gradient u.1‖ ^ p = ∫ x in Ω, ‖W1p.gradient u.1 x‖ ^ p ∂m := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [ENNReal.toReal_ofReal hp0.le] using
    (Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top (W1p.gradient u.1)).symm

omit [NeZero N] in
private lemma integrable_norm_gradient_rpow
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (u : W1p0 m Ω (ENNReal.ofReal p)) :
    Integrable (fun x ↦ ‖W1p.gradient u.1 x‖ ^ p) (m.restrict Ω) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [ENNReal.toReal_ofReal hp0.le] using
    (Lp.memLp (W1p.gradient u.1)).integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top

omit [NeZero N] in
private lemma tendsto_grad_rpow_zero_subquadratic
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hp_lt2 : p < 2)
    {u : ℕ → W1p0 m Ω (ENNReal.ofReal p)} {u₀ : W1p0 m Ω (ENNReal.ofReal p)}
    (hbdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B)
    (hmono_lim : Tendsto (fun n ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
            W1p.gradient (u n - u₀).1 x⟫_ℝ ∂m) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖W1p.gradient (u n - u₀).1‖ ^ p) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp2_pos : 0 < 2 - p := sub_pos.mpr hp_lt2
  obtain ⟨B, hB⟩ := hbdd
  set B₁ : ℝ := max B (‖u₀‖ + 1)
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (by positivity) (le_max_right B (‖u₀‖ + 1))
  rw [Metric.tendsto_atTop]
  intro δ hδ_pos
  set C_y : ℝ := ((2 - p) / 2) * (p - 1) ^ (-(2 / (2 - p))) * (2 ^ p * (B₁ ^ p + B₁ ^ p))
  have hC_y_pos : 0 < C_y := by
    have : 0 < p - 1 := sub_pos.mpr hp
    dsimp only [C_y]; positivity
  set ε : ℝ := min 1 ((δ / (2 * C_y)) ^ ((2 - p) / p))
  have hε_pos : 0 < ε := lt_min zero_lt_one
    (Real.rpow_pos_of_pos (div_pos hδ_pos (mul_pos zero_lt_two hC_y_pos)) _)
  have hε_term : ((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) *
      (2 ^ p * (B₁ ^ p + B₁ ^ p)) ≤ δ / 2 := by
    have h1 : ε ≤ (δ / (2 * C_y)) ^ ((2 - p) / p) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hε_pos.le h1 (div_pos hp0 hp2_pos).le
    rw [← Real.rpow_mul (div_pos hδ_pos (mul_pos zero_lt_two hC_y_pos)).le,
      div_mul_div_cancel₀ hp0.ne', div_self hp2_pos.ne', Real.rpow_one] at h2
    calc ((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) *
          (2 ^ p * (B₁ ^ p + B₁ ^ p))
        = ε ^ (p / (2 - p)) * C_y := by dsimp only [C_y]; ring
      _ ≤ (δ / (2 * C_y)) * C_y := mul_le_mul_of_nonneg_right h2 hC_y_pos.le
      _ = δ / 2 := by field_simp [hC_y_pos.ne']
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (by simpa only [mul_zero] using hmono_lim.const_mul ((p / 2) * ε⁻¹))
    (δ / 2) (half_pos hδ_pos)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  let c_y : ℝ := ((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) * 2 ^ p
  have hc_y_nn : 0 ≤ c_y := by
    have : 0 < p - 1 := sub_pos.mpr hp
    dsimp only [c_y]; positivity
  have hint_grad := integrable_norm_gradient_rpow hp (u n - u₀)
  have hint_rhs := integrable_inner_pLaplaceVec_sub_gradient hp (u n) u₀
  have hint_g1 := integrable_norm_gradient_rpow hp (u n)
  have hint_g0 := integrable_norm_gradient_rpow hp u₀
  have hint_bound : ∫ x in Ω, ‖W1p.gradient (u n - u₀).1 x‖ ^ p ∂m ≤
      ∫ x in Ω, ((p / 2) * ε⁻¹ *
        ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
          W1p.gradient (u n - u₀).1 x⟫_ℝ +
        c_y * (‖W1p.gradient (u n).1 x‖ ^ p + ‖W1p.gradient u₀.1 x‖ ^ p)) ∂m := by
    refine integral_mono_ae hint_grad
      ((hint_rhs.const_mul _).add ((hint_g1.add hint_g0).const_mul c_y)) ?_
    filter_upwards [ae_gradient_sub (u n) u₀] with x hx
    rw [hx]
    exact norm_sub_rpow_le_subquadratic_young hp hp_lt2 hε_pos
      (W1p.gradient (u n).1 x) (W1p.gradient u₀.1 x)
  have hsplit_int : ∫ x in Ω, ((p / 2) * ε⁻¹ *
        ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
          W1p.gradient (u n - u₀).1 x⟫_ℝ +
        c_y * (‖W1p.gradient (u n).1 x‖ ^ p + ‖W1p.gradient u₀.1 x‖ ^ p)) ∂m =
      (p / 2) * ε⁻¹ * ∫ x in Ω,
        ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
          W1p.gradient (u n - u₀).1 x⟫_ℝ ∂m +
      c_y * (‖W1p.gradient (u n).1‖ ^ p + ‖W1p.gradient u₀.1‖ ^ p) := by
    have hadd1 := integral_add (hint_rhs.const_mul ((p / 2) * ε⁻¹))
      ((hint_g1.add hint_g0).const_mul c_y)
    have hadd2 := integral_add hint_g1 hint_g0
    have hcm1 : (∫ x in Ω, (p / 2) * ε⁻¹ *
          ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
            W1p.gradient (u n - u₀).1 x⟫_ℝ ∂m) =
        (p / 2) * ε⁻¹ * ∫ x in Ω,
          ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
            W1p.gradient (u n - u₀).1 x⟫_ℝ ∂m :=
      integral_const_mul _ _
    have hcm2 : (∫ x in Ω, c_y * (‖W1p.gradient (u n).1 x‖ ^ p + ‖W1p.gradient u₀.1 x‖ ^ p) ∂m) =
        c_y * ∫ x in Ω, (‖W1p.gradient (u n).1 x‖ ^ p + ‖W1p.gradient u₀.1 x‖ ^ p) ∂m :=
      integral_const_mul _ _
    have hng1 := norm_gradient_rpow_eq_integral hp (u n)
    have hng0 := norm_gradient_rpow_eq_integral hp u₀
    dsimp only [Pi.add_apply] at hadd1 hadd2
    exact hadd1.trans (congrArg₂ (· + ·) hcm1
      (hcm2.trans (congrArg (c_y * ·) (hadd2.trans (congrArg₂ (· + ·) hng1.symm hng0.symm)))))
  have hterm1 : (p / 2) * ε⁻¹ * ∫ x in Ω,
        ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
          W1p.gradient (u n - u₀).1 x⟫_ℝ ∂m < δ / 2 := by
    have h1 := hN₀ n hn
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  have hterm2 : c_y * (‖W1p.gradient (u n).1‖ ^ p + ‖W1p.gradient u₀.1‖ ^ p) ≤ δ / 2 := by
    have hg1_le : ‖W1p.gradient (u n).1‖ ≤ B₁ :=
      (W1p.norm_gradient_le (u n).1).trans ((hB n).trans (le_max_left B (‖u₀‖ + 1)))
    have hg0_le : ‖W1p.gradient u₀.1‖ ≤ B₁ :=
      (W1p.norm_gradient_le u₀.1).trans
        (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right B (‖u₀‖ + 1)))
    have hp1 : ‖W1p.gradient (u n).1‖ ^ p ≤ B₁ ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hg1_le hp0.le
    have hp0' : ‖W1p.gradient u₀.1‖ ^ p ≤ B₁ ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hg0_le hp0.le
    calc c_y * (‖W1p.gradient (u n).1‖ ^ p + ‖W1p.gradient u₀.1‖ ^ p)
        ≤ c_y * (B₁ ^ p + B₁ ^ p) := mul_le_mul_of_nonneg_left (add_le_add hp1 hp0') hc_y_nn
      _ = ((2 - p) / 2) * ε ^ (p / (2 - p)) * (p - 1) ^ (-(2 / (2 - p))) *
            (2 ^ p * (B₁ ^ p + B₁ ^ p)) := by dsimp only [c_y]; ring
      _ ≤ δ / 2 := hε_term
  calc ‖W1p.gradient (u n - u₀).1‖ ^ p
      = ∫ x in Ω, ‖W1p.gradient (u n - u₀).1 x‖ ^ p ∂m := norm_gradient_rpow_eq_integral hp _
    _ ≤ ∫ x in Ω, ((p / 2) * ε⁻¹ *
          ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
            W1p.gradient (u n - u₀).1 x⟫_ℝ +
          c_y * (‖W1p.gradient (u n).1 x‖ ^ p + ‖W1p.gradient u₀.1 x‖ ^ p)) ∂m := hint_bound
    _ = (p / 2) * ε⁻¹ * ∫ x in Ω,
          ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
            W1p.gradient (u n - u₀).1 x⟫_ℝ ∂m +
        c_y * (‖W1p.gradient (u n).1‖ ^ p + ‖W1p.gradient u₀.1‖ ^ p) := hsplit_int
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
    _ = δ := add_halves δ

omit [NeZero N] in
private lemma tendsto_grad_rpow_zero_superquadratic
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hp2 : 2 ≤ p)
    {u : ℕ → W1p0 m Ω (ENNReal.ofReal p)} {u₀ : W1p0 m Ω (ENNReal.ofReal p)}
    (hmono_lim : Tendsto (fun n ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
            W1p.gradient (u n - u₀).1 x⟫_ℝ ∂m) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖W1p.gradient (u n - u₀).1‖ ^ p) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hmono_lim.const_mul ((2 : ℝ) ^ (p - 1)))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos zero_lt_two _
  have hint_grad := integrable_norm_gradient_rpow hp (u n - u₀)
  have hint_rhs := integrable_inner_pLaplaceVec_sub_gradient hp (u n) u₀
  rw [norm_gradient_rpow_eq_integral hp (u n - u₀), ← integral_const_mul]
  refine integral_mono_ae hint_grad (hint_rhs.const_mul _) ?_
  filter_upwards [ae_gradient_sub (u n) u₀] with x hx
  rw [hx]
  have htl := two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub hp2
    (W1p.gradient (u n).1 x) (W1p.gradient u₀.1 x)
  have h2inv : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 - p) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
  calc ‖W1p.gradient (u n).1 x - W1p.gradient u₀.1 x‖ ^ p
      = (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (1 - p) *
          ‖W1p.gradient (u n).1 x - W1p.gradient u₀.1 x‖ ^ p) := by
        rw [← mul_assoc, h2inv, one_mul]
    _ ≤ (2 : ℝ) ^ (p - 1) *
          ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
            W1p.gradient (u n).1 x - W1p.gradient u₀.1 x⟫_ℝ :=
        mul_le_mul_of_nonneg_left htl h2pos.le

omit [NeZero N] in
private lemma w1p0_gradient_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    W1p.gradient (0 : W1p0 m Ω (ENNReal.ofReal p)).1 = 0 := by
  have hsub := W1p.gradient_sub (mu := m) (Omega := Ω) (p := ENNReal.ofReal p) 0 0
  rw [sub_self, sub_self] at hsub
  exact (congrArg W1p.gradient Submodule.coe_zero).trans hsub

omit [NeZero N] in
private lemma w1p0_value_zero_ae
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    (fun x ↦ W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x)
      =ᵐ[m.restrict Ω] fun _ ↦ (0 : ℝ) := by
  have hsub := W1p.value_sub_ae (mu := m) (Omega := Ω) (p := ENNReal.ofReal p) 0 0
  rw [sub_self] at hsub
  have hcoe : (fun x ↦ W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x) =
      fun x ↦ W1p.value (mu := m) (0 : W1p m Ω (ENNReal.ofReal p)) x := by
    rw [Submodule.coe_zero]
  rw [hcoe]
  exact hsub.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, Pi.sub_apply, sub_self]

omit [NeZero N] in
private lemma rpow_pow_one_div {x p : ℝ} (hx : 0 ≤ x) (hp0 : p ≠ 0) :
    (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp0, Real.rpow_one]

omit [NeZero N] in
private lemma pGradNorm_pair_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp0 : 0 < p)
    (w : W1p0 m Ω (ENNReal.ofReal p)) :
    pGradNorm p ((w, (0 : W1p0 m Ω (ENNReal.ofReal p))) : SystemSobolevSpace m Ω p) =
      ‖W1p.gradient w.1‖ := by
  have h1 := pGradNorm_def p ((w, (0 : W1p0 m Ω (ENNReal.ofReal p))) : SystemSobolevSpace m Ω p)
  have h2 := pGradNormPow_def p ((w, (0 : W1p0 m Ω (ENNReal.ofReal p))) : SystemSobolevSpace m Ω p)
  dsimp only at h2
  have hg0 : W1p.gradient (0 : W1p0 m Ω (ENNReal.ofReal p)).1 = 0 :=
    w1p0_gradient_zero (m := m) (Ω := Ω) (p := p)
  have h0_pow : ‖W1p.gradient (0 : W1p0 m Ω (ENNReal.ofReal p)).1‖ ^ p = 0 := by
    rw [hg0, norm_zero, Real.zero_rpow hp0.ne']
  have hsum_pow : ‖W1p.gradient w.1‖ ^ p +
      ‖W1p.gradient (0 : W1p0 m Ω (ENNReal.ofReal p)).1‖ ^ p = ‖W1p.gradient w.1‖ ^ p :=
    (congrArg (‖W1p.gradient w.1‖ ^ p + ·) h0_pow).trans (add_zero _)
  exact h1.trans ((congrArg (· ^ (1 / p)) (h2.trans hsum_pow)).trans
    (rpow_pow_one_div (norm_nonneg _) hp0.ne'))

/-- **$(S_+)$ compactness of the $p$-Laplacian on `W^{1,p}_0(Ω, m)` (`1 < p`).** If `u_n → u₀`
weakly in `W^{1,p}_0(Ω, m)` on a bounded domain `Ω ⊆ ℝ^N` and
`⟨-Δ_p u_n, u_n - u₀⟩ → 0`, then `u_n → u₀` strongly in `W^{1,p}_0(Ω, m)`. -/
private lemma tendsto_of_tendsto_weak_of_pLaplacePairing_sub_tendsto_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {u : ℕ → W1p0 m Ω (ENNReal.ofReal p)} {u₀ : W1p0 m Ω (ENNReal.ofReal p)}
    (hbdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) u₀)))
    (hpair0 : Tendsto (fun n ↦ pLaplacePairingW1p0L hp (u n) (u n - u₀)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 u₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_enn : 1 < ENNReal.ofReal p := by rwa [ENNReal.one_lt_ofReal]
  have hweak_u₀ : Tendsto (fun n ↦ pLaplacePairingW1p0L hp u₀ (u n - u₀)) atTop (𝓝 0) := by
    have hev := (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (pLaplacePairingW1p0L hp u₀)
    have heq : (fun n ↦ pLaplacePairingW1p0L hp u₀ (u n - u₀)) =
        fun n ↦ pLaplacePairingW1p0L hp u₀ (u n) - pLaplacePairingW1p0L hp u₀ u₀ :=
      funext fun n ↦ map_sub _ _ _
    rw [heq]
    simpa using hev.sub_const (pLaplacePairingW1p0L hp u₀ u₀)
  have hmono_lim : Tendsto (fun n ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪pLaplaceVec p (W1p.gradient (u n).1 x) - pLaplaceVec p (W1p.gradient u₀.1 x),
          W1p.gradient (u n - u₀).1 x⟫_ℝ ∂m) atTop (𝓝 0) := by
    have hdiff := hpair0.sub hweak_u₀
    rw [sub_zero] at hdiff
    refine hdiff.congr fun n ↦ ?_
    simp only [pLaplacePairingW1p0L_apply, pLaplacePairing_def,
      ENNReal.toReal_ofReal hp0.le]
    have hhint1 := integrable_inner_pLaplaceVec_gradient
      hp1_enn ENNReal.ofReal_ne_top (u n).1 (u n - u₀).1
    have hhint2 := integrable_inner_pLaplaceVec_gradient
      hp1_enn ENNReal.ofReal_ne_top u₀.1 (u n - u₀).1
    rw [ENNReal.toReal_ofReal hp0.le] at hhint1 hhint2
    rw [← integral_sub hhint1 hhint2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_sub_left]
  have hgrad_lim : Tendsto (fun n ↦ ‖W1p.gradient (u n - u₀).1‖ ^ p) atTop (𝓝 0) := by
    rcases le_or_gt 2 p with hp2 | hp_lt2
    · exact tendsto_grad_rpow_zero_superquadratic hp hp2 hmono_lim
    · exact tendsto_grad_rpow_zero_subquadratic hp hp_lt2 hbdd hmono_lim
  have hgrad_norm_lim : Tendsto (fun n ↦ ‖W1p.gradient (u n - u₀).1‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ (1 / p)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
    have h1 := (hcont.tendsto 0).comp hgrad_lim
    rw [Function.comp_def, Real.zero_rpow (one_div_ne_zero hp0.ne')] at h1
    exact h1.congr fun n ↦ rpow_pow_one_div (norm_nonneg _) hp0.ne'
  obtain ⟨Cnorm, hCnorm_pos, hCnorm⟩ := norm_le_of_pGradNorm_le (m := m) hΩ hp
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hgrad_norm_lim.const_mul Cnorm)
  rw [dist_eq_norm]
  have hpair_norm : ‖u n - u₀‖ ≤ ‖((u n - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p))) :
      SystemSobolevSpace m Ω p)‖ := le_max_left _ _
  have hpgrad_0 : pGradNorm p ((u n - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p))) :
      SystemSobolevSpace m Ω p) = ‖W1p.gradient (u n - u₀).1‖ :=
    pGradNorm_pair_zero hp0 (u n - u₀)
  calc ‖u n - u₀‖
      ≤ ‖((u n - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p))) : SystemSobolevSpace m Ω p)‖ := hpair_norm
    _ ≤ Cnorm * pGradNorm p ((u n - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p))) :
          SystemSobolevSpace m Ω p) := hCnorm _
    _ = Cnorm * ‖W1p.gradient (u n - u₀).1‖ := by rw [hpgrad_0]

private lemma subcriticalEmb_eq_subcriticalEmbL
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p l : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal l)]
    (hsub : IsSubcriticalExponent N p l) :
    subcriticalEmb m hΩ p l hsub = subcriticalEmbL m hΩ p l hsub :=
  ContinuousLinearMap.ext fun u ↦ Lp.ext
    ((coeFn_subcriticalEmb m hΩ p l hsub u).trans
      (coeFn_subcriticalEmbL m hΩ p l hsub u).symm)

private lemma weightedPowerDerivL_subcriticalEmb_apply
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {w₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw₀_meas : AEStronglyMeasurable w₀ (m.restrict Ω))
    (hw₀_bdd : ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |w₀ x| ≤ M)
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : 1 < q) (hsub_q : IsSubcriticalExponent N p q)
    (u v : W1p0 m Ω (ENNReal.ofReal p)) :
    weightedPowerDerivL hw₀_meas hw₀_bdd hq
      (subcriticalEmb m hΩ p q hsub_q u) (subcriticalEmb m hΩ p q hsub_q v) =
      q * ∫ x in Ω, w₀ x * (|W1p.value (mu := m) u.1 x| ^ (q - 2) *
        W1p.value (mu := m) u.1 x) * W1p.value (mu := m) v.1 x ∂m := by
  rw [weightedPowerDerivL_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_subcriticalEmb m hΩ p q hsub_q u,
    coeFn_subcriticalEmb m hΩ p q hsub_q v] with x hx1 hx2
  simp only [← hx1, ← hx2]

private lemma coupledPowerDerivL_subcriticalEmb_apply
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh_meas : AEStronglyMeasurable h (m.restrict Ω))
    (hh_bdd : ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |h x| ≤ M)
    {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hr : 1 < r) (hs : 1 < s) (hsub_rs : IsSubcriticalExponent N p (r + s))
    (uv w : SystemSobolevSpace m Ω p) :
    coupledPowerDerivL hh_meas hh_bdd hr hs
      (subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
       subcriticalEmb m hΩ p (r + s) hsub_rs uv.2)
      (subcriticalEmb m hΩ p (r + s) hsub_rs w.1,
       subcriticalEmb m hΩ p (r + s) hsub_rs w.2) =
      r * (∫ x in Ω, h x * (|W1p.value (mu := m) uv.1.1 x| ^ (r - 2) *
        W1p.value (mu := m) uv.1.1 x) * |W1p.value (mu := m) uv.2.1 x| ^ s *
        W1p.value (mu := m) w.1.1 x ∂m) +
      s * (∫ x in Ω, h x * |W1p.value (mu := m) uv.1.1 x| ^ r *
        (|W1p.value (mu := m) uv.2.1 x| ^ (s - 2) * W1p.value (mu := m) uv.2.1 x) *
        W1p.value (mu := m) w.2.1 x ∂m) := by
  rw [coupledPowerDerivL_apply]
  congr 1
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
      coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.2,
      coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs w.1] with x hx1 hx2 hx3
    simp only [← hx1, ← hx2, ← hx3]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.1,
      coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs uv.2,
      coeFn_subcriticalEmb m hΩ p (r + s) hsub_rs w.2] with x hx1 hx2 hx3
    simp only [← hx1, ← hx2, ← hx3]

omit [NeZero N] in
private lemma real_eq_add_sub_alg_fst {fd ed t1 t2 t3 t4 t5 t6 rhs q_term rs_term : ℝ}
    (hfd : fd = ed) (hed : ed = t1 + t2 - t3 - t4 - t5 - t6)
    (ht1 : rhs = t1) (ht2 : t2 = 0) (ht3 : q_term = t3) (ht4 : t4 = 0)
    (ht5 : rs_term = t5) (ht6 : t6 = 0) :
    fd + q_term + rs_term = rhs := by
  subst ht2 ht4 ht6; rw [hfd, hed, ← ht1, ← ht3, ← ht5]; ring

omit [NeZero N] in
private lemma real_eq_add_sub_alg_snd {fd ed t1 t2 t3 t4 t5 t6 rhs q_term rs_term : ℝ}
    (hfd : fd = ed) (hed : ed = t1 + t2 - t3 - t4 - t5 - t6)
    (ht1 : t1 = 0) (ht2 : rhs = t2) (ht3 : t3 = 0) (ht4 : q_term = t4)
    (ht5 : t5 = 0) (ht6 : rs_term = t6) :
    fd + q_term + rs_term = rhs := by
  subst ht1 ht3 ht5; rw [hfd, hed, ← ht2, ← ht4, ← ht6]; ring

omit [NeZero N] in
private lemma integral_inner_pLaplaceVec_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (v : W1p0 m Ω (ENNReal.ofReal p)) :
    ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient v.1 x),
      W1p.gradient (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x⟫_ℝ ∂m = 0 := by
  have hg0 := w1p0_gradient_zero (m := m) (Ω := Ω) (p := p)
  have hae : (fun x ↦ ⟪pLaplaceVec p (W1p.gradient v.1 x),
      W1p.gradient (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x⟫_ℝ) =ᵐ[m.restrict Ω]
      fun _ ↦ (0 : ℝ) := by
    rw [hg0]
    exact (Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
      (m.restrict Ω)).mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx; dsimp only; rw [hx, inner_zero_right]
  rw [integral_congr_ae hae, integral_zero]

omit [NeZero N] in
private lemma integral_mul_w1p0_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (a : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ x in Ω, a x * W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x ∂m = 0 := by
  have hae : (fun x ↦ a x * W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x)
      =ᵐ[m.restrict Ω] fun _ ↦ (0 : ℝ) :=
    (w1p0_value_zero_ae (m := m) (Ω := Ω) (p := p)).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

omit [NeZero N] in
private lemma div_mul_mul_cancel_eq (a b x : ℝ) (hb : b ≠ 0) :
    (a / b) * (b * x) = a * x := by
  rw [← mul_assoc, div_mul_cancel₀ _ hb]

omit [NeZero N] in
private lemma one_div_mul_mul_eq (a b x : ℝ) :
    (1 / a) * (b * x) = (b / a) * x := by
  ring

omit [NeZero N] in
private lemma add_mul_zero_eq {a b c d : ℝ} (hd : d = 0) :
    a * b + c * d = a * b := by
  rw [hd, mul_zero, add_zero]

omit [NeZero N] in
private lemma mul_zero_add_eq {a b c d : ℝ} (hb : b = 0) :
    a * b + c * d = c * d := by
  rw [hb, mul_zero, zero_add]

private lemma energyJ_fderiv_fst_sub_add
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hp : 1 < p) (hq : 1 < q) (hqp : q < p) (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    {hf_meas : AEStronglyMeasurable f (m.restrict Ω)}
    {hf_bdd : ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |f x| ≤ M}
    {hh_meas : AEStronglyMeasurable h (m.restrict Ω)}
    {hh_bdd : ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |h x| ≤ M}
    (w u₀ : W1p0 m Ω (ENNReal.ofReal p)) (v : W1p0 m Ω (ENNReal.ofReal p)) :
    fderiv ℝ (energyJ f g h p q r s lam mu) (w, v)
        (w - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p))) +
      (lam / q) * weightedPowerDerivL hf_meas hf_bdd hq
        (subcriticalEmb m hΩ p q (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs) w)
        (subcriticalEmb m hΩ p q (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs)
          (w - u₀)) +
      (1 / (r + s)) * coupledPowerDerivL hh_meas hh_bdd hr hs
        (subcriticalEmb m hΩ p (r + s) hsub_rs w, subcriticalEmb m hΩ p (r + s) hsub_rs v)
        (subcriticalEmb m hΩ p (r + s) hsub_rs (w - u₀),
          subcriticalEmb m hΩ p (r + s) hsub_rs (0 : W1p0 m Ω (ENNReal.ofReal p))) =
      pLaplacePairingW1p0L hp w (w - u₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  have hfd := congrArg (fun L : SystemSobolevSpace m Ω p →L[ℝ] ℝ ↦
      L (w - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p))))
    (hasFDerivAt_energyJ hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu (w, v)).fderiv
  have happ := energyJDerivL_apply hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
    (w, v) (w - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p)))
  dsimp only at happ
  have ig0 := integral_inner_pLaplaceVec_zero (m := m) (Ω := Ω) (p := p) v
  have iv_g := integral_mul_w1p0_zero (m := m) (Ω := Ω) (p := p)
    (fun x ↦ g x * (|W1p.value (mu := m) v.1 x| ^ (q - 2) * W1p.value (mu := m) v.1 x))
  have iv_h := integral_mul_w1p0_zero (m := m) (Ω := Ω) (p := p)
    (fun x ↦ h x * |W1p.value (mu := m) w.1 x| ^ r *
      (|W1p.value (mu := m) v.1 x| ^ (s - 2) * W1p.value (mu := m) v.1 x))
  have hw_emb := weightedPowerDerivL_subcriticalEmb_apply hΩ hf_meas hf_bdd hq hsub_q w (w - u₀)
  have hc_emb := (coupledPowerDerivL_subcriticalEmb_apply hΩ hh_meas hh_bdd hr hs hsub_rs
    (w, v) (w - u₀, 0)).trans (add_mul_zero_eq iv_h)
  have hc_q : (lam / q) * weightedPowerDerivL hf_meas hf_bdd hq
      (subcriticalEmb m hΩ p q hsub_q w) (subcriticalEmb m hΩ p q hsub_q (w - u₀)) =
      lam * ∫ x in Ω, f x * (|W1p.value (mu := m) w.1 x| ^ (q - 2) *
        W1p.value (mu := m) w.1 x) * W1p.value (mu := m) (w - u₀).1 x ∂m :=
    (congrArg ((lam / q) * ·) hw_emb).trans (div_mul_mul_cancel_eq _ _ _ hq0.ne')
  have hc_rs : (1 / (r + s)) * coupledPowerDerivL hh_meas hh_bdd hr hs
      (subcriticalEmb m hΩ p (r + s) hsub_rs w, subcriticalEmb m hΩ p (r + s) hsub_rs v)
      (subcriticalEmb m hΩ p (r + s) hsub_rs (w - u₀),
        subcriticalEmb m hΩ p (r + s) hsub_rs (0 : W1p0 m Ω (ENNReal.ofReal p))) =
      (r / (r + s)) * ∫ x in Ω, h x * (|W1p.value (mu := m) w.1 x| ^ (r - 2) *
        W1p.value (mu := m) w.1 x) * |W1p.value (mu := m) v.1 x| ^ s *
        W1p.value (mu := m) (w - u₀).1 x ∂m :=
    (congrArg ((1 / (r + s)) * ·) hc_emb).trans (one_div_mul_mul_eq _ _ _)
  have hp_pair : pLaplacePairingW1p0L hp w (w - u₀) =
      ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient w.1 x), W1p.gradient (w - u₀).1 x⟫_ℝ ∂m := by
    rw [pLaplacePairingW1p0L_apply, pLaplacePairing_def, ENNReal.toReal_ofReal hp0.le]
  exact real_eq_add_sub_alg_fst hfd happ hp_pair ig0 hc_q
    ((congrArg (mu * ·) iv_g).trans (mul_zero mu)) hc_rs
    ((congrArg ((s / (r + s)) * ·) iv_h).trans (mul_zero _))

private lemma energyJ_fderiv_snd_sub_add
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hp : 1 < p) (hq : 1 < q) (hqp : q < p) (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    {hg_meas : AEStronglyMeasurable g (m.restrict Ω)}
    {hg_bdd : ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |g x| ≤ M}
    {hh_meas : AEStronglyMeasurable h (m.restrict Ω)}
    {hh_bdd : ∃ M ≥ 0, ∀ᵐ x ∂m.restrict Ω, |h x| ≤ M}
    (u : W1p0 m Ω (ENNReal.ofReal p)) (w v₀ : W1p0 m Ω (ENNReal.ofReal p)) :
    fderiv ℝ (energyJ f g h p q r s lam mu) (u, w)
        ((0 : W1p0 m Ω (ENNReal.ofReal p)), w - v₀) +
      (mu / q) * weightedPowerDerivL hg_meas hg_bdd hq
        (subcriticalEmb m hΩ p q (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs) w)
        (subcriticalEmb m hΩ p q (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs)
          (w - v₀)) +
      (1 / (r + s)) * coupledPowerDerivL hh_meas hh_bdd hr hs
        (subcriticalEmb m hΩ p (r + s) hsub_rs u, subcriticalEmb m hΩ p (r + s) hsub_rs w)
        (subcriticalEmb m hΩ p (r + s) hsub_rs (0 : W1p0 m Ω (ENNReal.ofReal p)),
          subcriticalEmb m hΩ p (r + s) hsub_rs (w - v₀)) =
      pLaplacePairingW1p0L hp w (w - v₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  have hfd := congrArg (fun L : SystemSobolevSpace m Ω p →L[ℝ] ℝ ↦
      L ((0 : W1p0 m Ω (ENNReal.ofReal p)), w - v₀))
    (hasFDerivAt_energyJ hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu (u, w)).fderiv
  have happ := energyJDerivL_apply hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
    (u, w) ((0 : W1p0 m Ω (ENNReal.ofReal p)), w - v₀)
  dsimp only at happ
  have ig0 := integral_inner_pLaplaceVec_zero (m := m) (Ω := Ω) (p := p) u
  have iv_f := integral_mul_w1p0_zero (m := m) (Ω := Ω) (p := p)
    (fun x ↦ f x * (|W1p.value (mu := m) u.1 x| ^ (q - 2) * W1p.value (mu := m) u.1 x))
  have iv_h := integral_mul_w1p0_zero (m := m) (Ω := Ω) (p := p)
    (fun x ↦ h x * (|W1p.value (mu := m) u.1 x| ^ (r - 2) *
      W1p.value (mu := m) u.1 x) * |W1p.value (mu := m) w.1 x| ^ s)
  have hw_emb := weightedPowerDerivL_subcriticalEmb_apply hΩ hg_meas hg_bdd hq hsub_q w (w - v₀)
  have hc_emb := (coupledPowerDerivL_subcriticalEmb_apply hΩ hh_meas hh_bdd hr hs hsub_rs
    (u, w) (0, w - v₀)).trans (mul_zero_add_eq iv_h)
  have hc_q : (mu / q) * weightedPowerDerivL hg_meas hg_bdd hq
      (subcriticalEmb m hΩ p q hsub_q w) (subcriticalEmb m hΩ p q hsub_q (w - v₀)) =
      mu * ∫ x in Ω, g x * (|W1p.value (mu := m) w.1 x| ^ (q - 2) *
        W1p.value (mu := m) w.1 x) * W1p.value (mu := m) (w - v₀).1 x ∂m :=
    (congrArg ((mu / q) * ·) hw_emb).trans (div_mul_mul_cancel_eq _ _ _ hq0.ne')
  have hc_rs : (1 / (r + s)) * coupledPowerDerivL hh_meas hh_bdd hr hs
      (subcriticalEmb m hΩ p (r + s) hsub_rs u, subcriticalEmb m hΩ p (r + s) hsub_rs w)
      (subcriticalEmb m hΩ p (r + s) hsub_rs (0 : W1p0 m Ω (ENNReal.ofReal p)),
        subcriticalEmb m hΩ p (r + s) hsub_rs (w - v₀)) =
      (s / (r + s)) * ∫ x in Ω, h x * |W1p.value (mu := m) u.1 x| ^ r *
        (|W1p.value (mu := m) w.1 x| ^ (s - 2) * W1p.value (mu := m) w.1 x) *
        W1p.value (mu := m) (w - v₀).1 x ∂m :=
    (congrArg ((1 / (r + s)) * ·) hc_emb).trans (one_div_mul_mul_eq _ _ _)
  have hp_pair : pLaplacePairingW1p0L hp w (w - v₀) =
      ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient w.1 x), W1p.gradient (w - v₀).1 x⟫_ℝ ∂m := by
    rw [pLaplacePairingW1p0L_apply, pLaplacePairing_def, ENNReal.toReal_ofReal hp0.le]
  exact real_eq_add_sub_alg_snd hfd happ ig0 hp_pair
    ((congrArg (lam * ·) iv_f).trans (mul_zero lam)) hc_q
    ((congrArg ((r / (r + s)) * ·) iv_h).trans (mul_zero _)) hc_rs

/-- **$(S_+)$ Palais–Smale compactness for `energyJ` (`Section 3`, lines 366–412 of
`Kazemipoor,Ebrahimi.tex`).** Every norm-bounded Palais–Smale sequence `{(u_n, v_n)}` of
`energyJ` admits a strongly convergent subsequence in `W^{1,p}_0(Ω, m)^2` whose limit `(u₀, v₀)`
is a weak solution of `(E_{λ,μ})`. -/
theorem exists_subseq_tendsto_of_bounded_ps
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    (uv : ℕ → SystemSobolevSpace m Ω p)
    (hbdd : ∃ B : ℝ, ∀ n, ‖uv n‖ ≤ B)
    (hderiv : Tendsto (fun n ↦ fderiv ℝ (energyJ f g h p q r s lam mu) (uv n)) atTop (𝓝 0)) :
    ∃ uv₀ : SystemSobolevSpace m Ω p,
      IsWeakSolutionSystem f g h p q r s lam mu uv₀ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (uv ∘ φ) atTop (𝓝 uv₀) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by rw [ENNReal.one_le_ofReal]; exact hq.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (r + s)) :=
    ⟨by rw [ENNReal.one_le_ofReal]; exact (by linarith : 1 ≤ r + s)⟩
  have hp1_enn : 1 < ENNReal.ofReal p := by rwa [ENNReal.one_lt_ofReal]
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨u₀, φ₁, hφ₁_mono, hweak_u⟩ :=
    W1p0.exists_subseq_tendsto_toWeakSpace (mu := m) (Omega := Ω) hp1_enn ENNReal.ofReal_ne_top
      (u := fun n ↦ (uv n).1)
      (isBounded_iff_forall_norm_le.mpr
        ⟨B, by rintro _ ⟨n, rfl⟩; exact (le_max_left _ _).trans (hB n)⟩)
  obtain ⟨v₀, φ₂, hφ₂_mono, hweak_v⟩ :=
    W1p0.exists_subseq_tendsto_toWeakSpace (mu := m) (Omega := Ω) hp1_enn ENNReal.ofReal_ne_top
      (u := fun k ↦ (uv (φ₁ k)).2)
      (isBounded_iff_forall_norm_le.mpr
        ⟨B, by rintro _ ⟨k, rfl⟩; exact (le_max_right _ _).trans (hB (φ₁ k))⟩)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hweak₁ : Tendsto (fun k ↦ toWeakSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) (uv (φ k)).1) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) u₀)) :=
    hweak_u.comp hφ₂_mono.tendsto_atTop
  have hweak₂ : Tendsto (fun k ↦ toWeakSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) (uv (φ k)).2) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) v₀)) := hweak_v
  let embQ := subcriticalEmb m hΩ p q hsub_q
  let embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
  have hembQ_comp : IsCompactOperator embQ := by
    dsimp only [embQ]
    rw [subcriticalEmb_eq_subcriticalEmbL]
    exact isCompactOperator_subcriticalEmbL m hΩ p q hsub_q
  have hembRS_comp : IsCompactOperator embRS := by
    dsimp only [embRS]
    rw [subcriticalEmb_eq_subcriticalEmbL]
    exact isCompactOperator_subcriticalEmbL m hΩ p (r + s) hsub_rs
  have hcomp_uQ : Tendsto (fun k ↦ embQ (uv (φ k)).1) atTop (𝓝 (embQ u₀)) :=
    tendsto_of_isCompactOperator_of_tendsto_weak hembQ_comp
      ⟨B, fun k ↦ (le_max_left _ _).trans (hB (φ k))⟩ hweak₁
  have hcomp_vQ : Tendsto (fun k ↦ embQ (uv (φ k)).2) atTop (𝓝 (embQ v₀)) :=
    tendsto_of_isCompactOperator_of_tendsto_weak hembQ_comp
      ⟨B, fun k ↦ (le_max_right _ _).trans (hB (φ k))⟩ hweak₂
  have hcomp_uRS : Tendsto (fun k ↦ embRS (uv (φ k)).1) atTop (𝓝 (embRS u₀)) :=
    tendsto_of_isCompactOperator_of_tendsto_weak hembRS_comp
      ⟨B, fun k ↦ (le_max_left _ _).trans (hB (φ k))⟩ hweak₁
  have hcomp_vRS : Tendsto (fun k ↦ embRS (uv (φ k)).2) atTop (𝓝 (embRS v₀)) :=
    tendsto_of_isCompactOperator_of_tendsto_weak hembRS_comp
      ⟨B, fun k ↦ (le_max_right _ _).trans (hB (φ k))⟩ hweak₂
  obtain ⟨hf_meas, Mf, hMf_nn, hMf⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  obtain ⟨hg_meas, Mg, hMg_nn, hMg⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  obtain ⟨hh_meas, Mh, hMh_nn, hMh⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  have hderiv_sub : Tendsto (fun k ↦ fderiv ℝ (energyJ f g h p q r s lam mu) (uv (φ k)))
      atTop (𝓝 0) := hderiv.comp hφ_mono.tendsto_atTop
  have hderiv_sub_norm :
      Tendsto (fun k ↦ ‖fderiv ℝ (energyJ f g h p q r s lam mu) (uv (φ k))‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hderiv_sub
  have hpair_u : Tendsto (fun k ↦ pLaplacePairingW1p0L hp (uv (φ k)).1 ((uv (φ k)).1 - u₀))
      atTop (𝓝 0) := by
    let B' : ℝ := max B 0 + ‖u₀‖
    have htest_bdd : ∀ k,
        ‖(((uv (φ k)).1 - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p))) :
          SystemSobolevSpace m Ω p)‖ ≤ B' := fun k ↦ by
      have h1 : ‖(uv (φ k)).1 - u₀‖ ≤ B' :=
        (norm_sub_le _ _).trans
          (add_le_add (((le_max_left _ _).trans (hB (φ k))).trans (le_max_left B 0)) le_rfl)
      exact max_le h1 (by simp only [norm_zero, B']; positivity)
    have heval0 : Tendsto (fun k ↦ fderiv ℝ (energyJ f g h p q r s lam mu) (uv (φ k))
        ((uv (φ k)).1 - u₀, (0 : W1p0 m Ω (ENNReal.ofReal p)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (htest_bdd k) (norm_nonneg _)))
        (by simpa only [zero_mul] using hderiv_sub_norm.mul_const B')
    have hq_term : Tendsto (fun k ↦
        (lam / q) * weightedPowerDerivL hf_meas ⟨Mf, hMf_nn, hMf⟩ hq
          (embQ (uv (φ k)).1) (embQ ((uv (φ k)).1 - u₀))) atTop (𝓝 0) := by
      have hop := ((continuous_weightedPowerDerivL hf_meas ⟨Mf, hMf_nn, hMf⟩ hq).tendsto
        (embQ u₀)).comp hcomp_uQ
      have harg : Tendsto (fun k ↦ embQ ((uv (φ k)).1 - u₀)) atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using hcomp_uQ.sub_const (embQ u₀)
      have hlim0 : Tendsto (fun k ↦ weightedPowerDerivL hf_meas ⟨Mf, hMf_nn, hMf⟩ hq
          (embQ (uv (φ k)).1) (embQ ((uv (φ k)).1 - u₀))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ContinuousLinearMap.le_opNorm _ _) ?_
        simpa only [Function.comp_apply, norm_zero, mul_zero] using hop.norm.mul harg.norm
      simpa only [mul_zero] using hlim0.const_mul (lam / q)
    have hrs_term : Tendsto (fun k ↦
        (1 / (r + s)) * coupledPowerDerivL hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs
          (embRS (uv (φ k)).1, embRS (uv (φ k)).2)
          (embRS ((uv (φ k)).1 - u₀), embRS (0 : W1p0 m Ω (ENNReal.ofReal p)))) atTop (𝓝 0) := by
      have hop := ((continuous_coupledPowerDerivL hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs).tendsto
        (embRS u₀, embRS v₀)).comp (hcomp_uRS.prodMk_nhds hcomp_vRS)
      have harg : Tendsto (fun k ↦ (embRS ((uv (φ k)).1 - u₀),
          embRS (0 : W1p0 m Ω (ENNReal.ofReal p)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ embRS ((uv (φ k)).1 - u₀)) atTop (𝓝 0) := by
          simpa only [map_sub, sub_self] using hcomp_uRS.sub_const (embRS u₀)
        simpa only [map_zero, Prod.mk_zero_zero] using
          h1.prodMk_nhds (tendsto_const_nhds (x := embRS 0))
      have hlim0 : Tendsto (fun k ↦ coupledPowerDerivL hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs
          (embRS (uv (φ k)).1, embRS (uv (φ k)).2)
          (embRS ((uv (φ k)).1 - u₀), embRS (0 : W1p0 m Ω (ENNReal.ofReal p)))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ContinuousLinearMap.le_opNorm _ _) ?_
        simpa only [Function.comp_apply, norm_zero, mul_zero] using hop.norm.mul harg.norm
      simpa only [mul_zero] using hlim0.const_mul (1 / (r + s))
    have hsum := ((heval0.add hq_term).add hrs_term).mono_right (by rw [add_zero, add_zero])
    exact hsum.congr fun k ↦ energyJ_fderiv_fst_sub_add hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
      lam mu (uv (φ k)).1 u₀ (uv (φ k)).2
  have hpair_v : Tendsto (fun k ↦ pLaplacePairingW1p0L hp (uv (φ k)).2 ((uv (φ k)).2 - v₀))
      atTop (𝓝 0) := by
    let B' : ℝ := max B 0 + ‖v₀‖
    have htest_bdd : ∀ k,
        ‖(((0 : W1p0 m Ω (ENNReal.ofReal p)), (uv (φ k)).2 - v₀) :
          SystemSobolevSpace m Ω p)‖ ≤ B' := fun k ↦ by
      have h2 : ‖(uv (φ k)).2 - v₀‖ ≤ B' :=
        (norm_sub_le _ _).trans
          (add_le_add (((le_max_right _ _).trans (hB (φ k))).trans (le_max_left B 0)) le_rfl)
      exact max_le (by simp only [norm_zero, B']; positivity) h2
    have heval0 : Tendsto (fun k ↦ fderiv ℝ (energyJ f g h p q r s lam mu) (uv (φ k))
        ((0 : W1p0 m Ω (ENNReal.ofReal p)), (uv (φ k)).2 - v₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (htest_bdd k) (norm_nonneg _)))
        (by simpa only [zero_mul] using hderiv_sub_norm.mul_const B')
    have hq_term : Tendsto (fun k ↦
        (mu / q) * weightedPowerDerivL hg_meas ⟨Mg, hMg_nn, hMg⟩ hq
          (embQ (uv (φ k)).2) (embQ ((uv (φ k)).2 - v₀))) atTop (𝓝 0) := by
      have hop := ((continuous_weightedPowerDerivL hg_meas ⟨Mg, hMg_nn, hMg⟩ hq).tendsto
        (embQ v₀)).comp hcomp_vQ
      have harg : Tendsto (fun k ↦ embQ ((uv (φ k)).2 - v₀)) atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using hcomp_vQ.sub_const (embQ v₀)
      have hlim0 : Tendsto (fun k ↦ weightedPowerDerivL hg_meas ⟨Mg, hMg_nn, hMg⟩ hq
          (embQ (uv (φ k)).2) (embQ ((uv (φ k)).2 - v₀))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ContinuousLinearMap.le_opNorm _ _) ?_
        simpa only [Function.comp_apply, norm_zero, mul_zero] using hop.norm.mul harg.norm
      simpa only [mul_zero] using hlim0.const_mul (mu / q)
    have hrs_term : Tendsto (fun k ↦
        (1 / (r + s)) * coupledPowerDerivL hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs
          (embRS (uv (φ k)).1, embRS (uv (φ k)).2)
          (embRS (0 : W1p0 m Ω (ENNReal.ofReal p)), embRS ((uv (φ k)).2 - v₀))) atTop (𝓝 0) := by
      have hop := ((continuous_coupledPowerDerivL hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs).tendsto
        (embRS u₀, embRS v₀)).comp (hcomp_uRS.prodMk_nhds hcomp_vRS)
      have harg : Tendsto (fun k ↦ (embRS (0 : W1p0 m Ω (ENNReal.ofReal p)),
          embRS ((uv (φ k)).2 - v₀))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun k ↦ embRS ((uv (φ k)).2 - v₀)) atTop (𝓝 0) := by
          simpa only [map_sub, sub_self] using hcomp_vRS.sub_const (embRS v₀)
        simpa only [map_zero, Prod.mk_zero_zero] using
          (tendsto_const_nhds (x := embRS 0)).prodMk_nhds h2
      have hlim0 : Tendsto (fun k ↦ coupledPowerDerivL hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs
          (embRS (uv (φ k)).1, embRS (uv (φ k)).2)
          (embRS (0 : W1p0 m Ω (ENNReal.ofReal p)), embRS ((uv (φ k)).2 - v₀))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ContinuousLinearMap.le_opNorm _ _) ?_
        simpa only [Function.comp_apply, norm_zero, mul_zero] using hop.norm.mul harg.norm
      simpa only [mul_zero] using hlim0.const_mul (1 / (r + s))
    have hsum := ((heval0.add hq_term).add hrs_term).mono_right (by rw [add_zero, add_zero])
    exact hsum.congr fun k ↦ energyJ_fderiv_snd_sub_add hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
      lam mu (uv (φ k)).1 (uv (φ k)).2 v₀
  have hconv_u : Tendsto (fun k ↦ (uv (φ k)).1) atTop (𝓝 u₀) :=
    tendsto_of_tendsto_weak_of_pLaplacePairing_sub_tendsto_zero hΩ hp
      ⟨B, fun k ↦ (le_max_left _ _).trans (hB (φ k))⟩ hweak₁ hpair_u
  have hconv_v : Tendsto (fun k ↦ (uv (φ k)).2) atTop (𝓝 v₀) :=
    tendsto_of_tendsto_weak_of_pLaplacePairing_sub_tendsto_zero hΩ hp
      ⟨B, fun k ↦ (le_max_right _ _).trans (hB (φ k))⟩ hweak₂ hpair_v
  have hconv_uv : Tendsto (uv ∘ φ) atTop (𝓝 (u₀, v₀)) :=
    hconv_u.prodMk_nhds hconv_v
  have hsol : IsWeakSolutionSystem f g h p q r s lam mu (u₀, v₀) := by
    refine (fderiv_energyJ_eq_zero_iff hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
      (u₀, v₀)).mp ?_
    have hc1 := contDiff_one_energyJ (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
    have hfd_cont : Tendsto (fun k ↦ fderiv ℝ (energyJ f g h p q r s lam mu) (uv (φ k)))
        atTop (𝓝 (fderiv ℝ (energyJ f g h p q r s lam mu) (u₀, v₀))) :=
      ((hc1.continuous_fderiv one_ne_zero).tendsto (u₀, v₀)).comp hconv_uv
    exact tendsto_nhds_unique hfd_cont hderiv_sub
  exact ⟨(u₀, v₀), hsol, φ, hφ_mono, hconv_uv⟩

end SPlusCompactness

end Papers.arxiv_2511_21447
