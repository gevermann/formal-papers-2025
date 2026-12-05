module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, Pedro Pérez-Aros,
   Emilio Vilches, "A Projected Variable Smoothing for Weakly Convex Optimization and Supremum
   Functions", arXiv:2502.00525, https://arxiv.org/abs/2502.00525. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00525.Defs
public import Papers.arxiv_2502_00525.KeyInequalities

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Convergence Analysis and Epoch Scheme for Projected Variable Smoothing

Formalizes the critical-point fixed-point characterization, the convergence rates for Algorithm 1
(Theorems 3.1 and 3.2 and Remark 3.1), and the epoch-based termination analysis for Algorithm 2
(Section 4, including the erratum counterexample for the unprojected stopping criterion and the
repaired Theorem 4.1) from López-Rivera, Pérez-Aros, and Vilches (`arXiv:2502.00525`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00525.zero_mem_add_normalCone_iff_eq_starProjection`,
  `Papers.arxiv_2502_00525.zero_mem_regGrad_add_normalCone_iff_eq_starProjection`.
- `Papers.arxiv_2502_00525.criticalityDist_le_norm_starProjection_regGrad`,
  `Papers.arxiv_2502_00525.norm_sub_proximalMap_le_mul_of_lipschitz`.
- `Papers.arxiv_2502_00525.pvs_telescoped_projGrad_sq_le`,
  `Papers.arxiv_2502_00525.pvs_min_projGrad_sq_le`,
  `Papers.arxiv_2502_00525.pvs_convergence_lipschitz` (Theorem 3.1).
- `Papers.arxiv_2502_00525.affine_obj_eq_shifted`,
  `Papers.arxiv_2502_00525.isMinOn_affine_iff_shifted`,
  `Papers.arxiv_2502_00525.hasLipschitzGrad_comp_add_right`,
  `Papers.arxiv_2502_00525.isWeaklyConvex_comp_add_right`,
  `Papers.arxiv_2502_00525.lowerSemicontinuous_comp_add_right`,
  `Papers.arxiv_2502_00525.lipschitzWith_comp_add_right`,
  `Papers.arxiv_2502_00525.proximalMap_comp_add_right` (Remark 3.1).
- `Papers.arxiv_2502_00525.pvs_convergence_bounded` (Theorem 3.2).
- `Papers.arxiv_2502_00525.epochLiteralStop`, `Papers.arxiv_2502_00525.epochProjStop`,
  `Papers.arxiv_2502_00525.epoch_literal_stop_counterexample`,
  `Papers.arxiv_2502_00525.epoch_dyadic_min_projGrad_le`,
  `Papers.arxiv_2502_00525.epoch_dyadic_min_criticalityDist_le`,
  `Papers.arxiv_2502_00525.epoch_dyadic_prox_err_le`,
  `Papers.arxiv_2502_00525.pvs_epoch_termination`,
  `Papers.arxiv_2502_00525.pvs_epoch_complexity_bigO` (Theorem 4.1).

## Source correspondence

- Section 2: fixed-point characterization of regularized critical points.
- Section 3: `\label{des_pv_grad}`, Theorem 3.1, Remark 3.1, and Theorem 3.2.
- Section 4: Algorithm 2, and Theorem 4.1.

## Formalization Notes

- In Algorithm 2, the literal stopping check `‖∇F_{k+1}(x_{k+1})‖ ≤ ε` can
  fail for all iterates even when `0` is a global minimizer on a proper subspace `V`, as proved in
  `epoch_literal_stop_counterexample`; replacing it with the projected check
  `‖P_V ∇F_{k+1}(x_{k+1})‖ ≤ ε` (`epochProjStop`) yields Theorem 4.1 (`pvs_epoch_termination`).
  See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2502_00525

open scoped InnerProductSpace RealInnerProductSpace NNReal Gradient Pointwise
open Set Filter

public section

section CriticalPointAndKeyBounds

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

omit [InnerProductSpace ℝ G] in
private lemma lowerSemicontinuous_coe_ereal {g : G → ℝ} (hlsc : LowerSemicontinuous g) :
    LowerSemicontinuous (fun w ↦ (g w : EReal)) := by
  intro y a
  cases a with
  | bot => intro _; exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => intro h; exact absurd h not_top_lt
  | coe r =>
    intro h
    exact (hlsc y r (EReal.coe_lt_coe_iff.1 h)).mono fun _ hx ↦ EReal.coe_lt_coe_iff.2 hx

/-- Section 2 critical-point fixed-point equivalence: for a closed subspace `V ≤ H`
(`[V.HasOrthogonalProjection]`), `x g : H`, and `γ > 0`, `0 ∈ g + N_V(x)` if and only if
`x = P_V(x - γ • g)`. -/
theorem zero_mem_add_normalCone_iff_eq_starProjection {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] {x : H} (g : H) {γ : ℝ} (hγ : 0 < γ) :
    (∃ n ∈ Optimization.normalCone (V : Set H) x, g + n = 0) ↔
      x = V.starProjection (x - γ • g) := by
  constructor
  · rintro ⟨n, hn, hgn⟩
    obtain ⟨hx, hn_orth⟩ := mem_normalCone_submodule_iff.1 hn
    have hpx : V.starProjection x = x := V.starProjection_eq_self_iff.2 hx
    rw [map_sub, map_smul, hpx]
    have hg_eq : g = -n := eq_neg_of_add_eq_zero_left hgn
    have hg_orth : g ∈ Vᗮ := hg_eq ▸ Submodule.neg_mem Vᗮ hn_orth
    have hpg : V.starProjection g = 0 := V.starProjection_apply_eq_zero_iff.2 hg_orth
    rw [hpg, smul_zero, sub_zero]
  · intro hfix
    have hx : x ∈ V := hfix ▸ Submodule.starProjection_apply_mem V _
    have hpx : V.starProjection x = x := V.starProjection_eq_self_iff.2 hx
    rw [map_sub, map_smul, hpx] at hfix
    have hsmul : γ • V.starProjection g = 0 := sub_eq_self.1 hfix.symm
    have hpg : V.starProjection g = 0 := (smul_eq_zero.1 hsmul).resolve_left hγ.ne'
    have hg_orth : g ∈ Vᗮ := V.starProjection_apply_eq_zero_iff.1 hpg
    refine ⟨-g, mem_normalCone_submodule_iff.2 ⟨hx, Submodule.neg_mem Vᗮ hg_orth⟩,
      add_neg_cancel g⟩

/-- Specialization of `zero_mem_add_normalCone_iff_eq_starProjection` to the regularized
gradient `regGrad gradH A g μ x` of `\eqref{prob_w_conv_reg}`. -/
theorem zero_mem_regGrad_add_normalCone_iff_eq_starProjection [CompleteSpace H]
    [CompleteSpace G] {V : Submodule ℝ H} [V.HasOrthogonalProjection] {x : H}
    (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ) (μ : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    (∃ n ∈ Optimization.normalCone (V : Set H) x, regGrad gradH A g μ x + n = 0) ↔
      x = V.starProjection (x - γ • regGrad gradH A g μ x) :=
  zero_mem_add_normalCone_iff_eq_starProjection (regGrad gradH A g μ x) hγ

/-- Key projection-criticality inequality `\label{des_key_1}`: for `x ∈ V`, `0 < μ`,
`0 < 1 - ρ * μ`, and `ρ`-weakly convex lsc `g`,
`d(-∇h(x), A* ∂g(prox_{μ g}(Ax)) + N_V(x)) ≤ ‖P_V ∇F_μ(x)‖`. -/
theorem criticalityDist_le_norm_starProjection_regGrad [CompleteSpace H] [CompleteSpace G]
    {V : Submodule ℝ H} [V.HasOrthogonalProjection] {x : H} (hx : x ∈ V)
    (gradH : H → H) (A : H →L[ℝ] G) {ρ : ℝ} {g : G → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) (hlsc : LowerSemicontinuous g)
    {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : 0 < 1 - ρ * (μ : ℝ)) :
    criticalityDist V gradH A ρ g μ x ≤ ‖V.starProjection (regGrad gradH A g μ x)‖ := by
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun w ↦ (g w : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hlscE : LowerSemicontinuous (fun w ↦ (g w : EReal)) := lowerSemicontinuous_coe_ereal hlsc
  have hpropE : TauCeti.IsProper (fun w ↦ (g w : EReal)) := TauCeti.isProper_coe g
  set z : G := TauCeti.proximalMap (fun w ↦ (g w : EReal)) μ (A x)
  set u : G := ∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal)) μ) (A x)
  have hu_eq : u = (μ : ℝ)⁻¹ • (A x - z) :=
    NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      hpropE hlscE hwcE hμ hρμ (A x)
  have hu_sub : u ∈ weakSubdiff ρ g z := by
    rw [weakSubdiff_eq_innerLimitingSubdiff hwc z, hu_eq]
    exact NonsmoothOptimization.smul_sub_proximalMap_mem_innerLimitingSubdiff
      hpropE hlscE hwcE hμ hρμ (A x)
  set gval : H := regGrad gradH A g μ x
  set n : H := -(gval - V.starProjection gval)
  have hn_mem : n ∈ Optimization.normalCone (V : Set H) x :=
    mem_normalCone_submodule_iff.2
      ⟨hx, Submodule.neg_mem Vᗮ (V.sub_starProjection_mem_orthogonal gval)⟩
  set w : H := ContinuousLinearMap.adjoint A u + n
  have hw_mem : w ∈ {v : H | ∃ u' ∈ weakSubdiff ρ g z,
      ∃ n' ∈ Optimization.normalCone (V : Set H) x,
        v = ContinuousLinearMap.adjoint A u' + n'} :=
    ⟨u, hu_sub, n, hn_mem, rfl⟩
  rw [criticalityDist_def]
  calc Metric.infDist (-gradH x)
        {v : H | ∃ u' ∈ weakSubdiff ρ g z,
          ∃ n' ∈ Optimization.normalCone (V : Set H) x,
            v = ContinuousLinearMap.adjoint A u' + n'}
      ≤ dist (-gradH x) w := Metric.infDist_le_dist_of_mem hw_mem
    _ = ‖V.starProjection gval‖ := by
        rw [dist_eq_norm]
        have hdiff : -gradH x - w = -V.starProjection gval := by
          dsimp only [w, n, gval]
          rw [regGrad_def]
          abel
        rw [hdiff, norm_neg]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Proximal step bound for `L_g`-Lipschitz `ρ`-weakly convex functions (Böhm–Wright Lemma 3.3):
for `0 ≤ ρ`, `0 < μ`, and `2 * ρ * μ ≤ 1`, `‖y - prox_{μ g}(y)‖ ≤ μ * L_g`. -/
theorem norm_sub_proximalMap_le_mul_of_lipschitz [CompleteSpace G] {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g) {μ : ℝ≥0} (hμ : 0 < μ)
    (h2ρμ : 2 * ρ * (μ : ℝ) ≤ 1) (y : G) :
    ‖y - TauCeti.proximalMap (fun z ↦ (g z : EReal)) μ y‖ ≤ (μ : ℝ) * (L_g : ℝ) := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hρμ : 0 < 1 - ρ * (μ : ℝ) := by nlinarith
  have hlsc : LowerSemicontinuous g := hlip.continuous.lowerSemicontinuous
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun w ↦ (g w : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hlscE : LowerSemicontinuous (fun w ↦ (g w : EReal)) := lowerSemicontinuous_coe_ereal hlsc
  have hpropE : TauCeti.IsProper (fun w ↦ (g w : EReal)) := TauCeti.isProper_coe g
  set z : G := TauCeti.proximalMap (fun w ↦ (g w : EReal)) μ y
  set v : G := (μ : ℝ)⁻¹ • (y - z)
  have hv_mem : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (g w : EReal)) z :=
    NonsmoothOptimization.smul_sub_proximalMap_mem_innerLimitingSubdiff hpropE hlscE hwcE hμ hρμ y
  have hquad := (NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower
    (fun _ ↦ EReal.coe_ne_bot _) hwcE).1 hv_mem
  have hv_le : ‖v‖ ≤ (L_g : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt (NNReal.coe_nonneg L_g) hlt
    set t : ℝ := (‖v‖ - L_g) / (ρ * ‖v‖ + 1)
    have ht_pos : 0 < t := div_pos (sub_pos.2 hlt) (by positivity)
    have hq := hquad.2.2 (z + t • v)
    simp only [add_sub_cancel_left, ← EReal.coe_add] at hq
    have hq' := EReal.coe_le_coe_iff.1 hq
    have hinner : ⟪v, t • v⟫ = t * ‖v‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_tv : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    rw [hinner, hnorm_tv] at hq'
    have hlip_v : g (z + t • v) - g z ≤ (L_g : ℝ) * (t * ‖v‖) := by
      calc g (z + t • v) - g z ≤ dist (g (z + t • v)) (g z) := Real.sub_le_dist _ _
        _ ≤ (L_g : ℝ) * dist (z + t • v) z := hlip.dist_le_mul _ _
        _ = (L_g : ℝ) * ‖t • v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
        _ = (L_g : ℝ) * (t * ‖v‖) := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_mul : t * (ρ * ‖v‖ + 1) = ‖v‖ - L_g := div_mul_cancel₀ _ (by positivity)
    have h_cancel : (t * ‖v‖) * (‖v‖ - (ρ / 2) * (t * ‖v‖)) ≤ (t * ‖v‖) * (L_g : ℝ) := by
      linarith [show t * ‖v‖ ^ 2 - (ρ / 2) * (t ^ 2 * ‖v‖ ^ 2) =
        (t * ‖v‖) * (‖v‖ - (ρ / 2) * (t * ‖v‖)) by ring]
    have h_step : ‖v‖ - (ρ / 2) * (t * ‖v‖) ≤ L_g :=
      le_of_mul_le_mul_left h_cancel (mul_pos ht_pos hv_pos)
    have h_rho_tv : (ρ / 2) * (t * ‖v‖) < ‖v‖ - L_g := by
      have h1 : (ρ / 2) * (t * ‖v‖) ≤ ρ * (t * ‖v‖) := by nlinarith [mul_pos ht_pos hv_pos]
      have h2 : ρ * (t * ‖v‖) < t * (ρ * ‖v‖ + 1) := by nlinarith
      linarith
    linarith
  have hnorm_v : ‖v‖ = (μ : ℝ)⁻¹ * ‖y - z‖ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ_pos.le)]
  rw [hnorm_v] at hv_le
  have hmul := mul_le_mul_of_nonneg_left hv_le hμ_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul] at hmul

private lemma telescoped_sum_Icc_le {f c μ : ℕ → ℝ} {B : ℝ} {N K : ℕ} (hNK : N ≤ K)
    (hstep : ∀ k ∈ Finset.Icc N K, f (k + 1) ≤ f k - c k + (μ k - μ (k + 1)) * B) :
    ∑ k ∈ Finset.Icc N K, c k ≤ f N - f (K + 1) + (μ N - μ (K + 1)) * B := by
  induction K, hNK using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have h0 := hstep N (Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩)
    linarith
  | succ K hNK ih =>
    have hsub : Finset.Icc N K ⊆ Finset.Icc N (K + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ K)
    have hih := ih (fun k hk ↦ hstep k (hsub hk))
    have hlast := hstep (K + 1) (Finset.mem_Icc.2 ⟨Nat.le_succ_of_le hNK, le_rfl⟩)
    have hcons : Finset.Icc N (K + 1) = insert (K + 1) (Finset.Icc N K) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : K + 1 ∉ Finset.Icc N K := by
      simp only [Finset.mem_Icc]
      omega
    rw [hcons, Finset.sum_insert hnotmem]
    linarith

private lemma sqrt_rpow_neg_one_sub {x α : ℝ} (hx : 0 < x) :
    Real.sqrt ((x ^ (1 - α))⁻¹) = x ^ ((α - 1) / 2) := by
  rw [← Real.rpow_neg hx.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  congr 1
  ring

private lemma inf'_projGrad_sq_le_of_sum_le [CompleteSpace H] [CompleteSpace G]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} (hLh : 0 ≤ L_h) (gradH : H → H) {A : H →L[ℝ] G} (hA : A ≠ 0) (g : G → ℝ)
    {C α R D : ℝ} (hC : 0 < C) (hα0 : 0 ≤ α) (hD : 0 < D) (x : ℕ → H)
    {S : Finset ℕ} (hSne : S.Nonempty) (hS1 : ∀ j ∈ S, 1 ≤ j)
    (hsum_pow : D ≤ ∑ j ∈ S, (j : ℝ) ^ (-α))
    (hsum_ub : ∑ j ∈ S, (pvsGamma L_h A C α j / 2) *
      ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2 ≤ R) :
    S.inf' hSne
      (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2) ≤
      (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / D * R := by
  set m : ℝ := S.inf' hSne
    (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2)
  have hm_nn : 0 ≤ m := Finset.le_inf' hSne _ fun j _ ↦ sq_nonneg _
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hden_pos : 0 < L_h + C⁻¹ * ‖A‖ ^ 2 := by positivity
  have hsum_m : (m / (2 * (L_h + C⁻¹ * ‖A‖ ^ 2))) * ∑ j ∈ S, (j : ℝ) ^ (-α) ≤
      ∑ j ∈ S, (pvsGamma L_h A C α j / 2) *
        ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hγ := pvsGamma_ge hLh hA hC hα0 (hS1 j hj)
    have hm_le : m ≤ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2 :=
      Finset.inf'_le _ hj
    have hcoeff : (j : ℝ) ^ (-α) / (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) ≤ pvsGamma L_h A C α j / 2 := by
      have hdiv2 := div_le_div_of_nonneg_right hγ (by norm_num : (0 : ℝ) ≤ 2)
      rwa [div_div, mul_comm (L_h + C⁻¹ * ‖A‖ ^ 2) 2] at hdiv2
    have hj_nn : 0 ≤ (j : ℝ) ^ (-α) / (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) := by
      have : 0 ≤ (j : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg j) _
      positivity
    calc (m / (2 * (L_h + C⁻¹ * ‖A‖ ^ 2))) * (j : ℝ) ^ (-α)
        = ((j : ℝ) ^ (-α) / (2 * (L_h + C⁻¹ * ‖A‖ ^ 2))) * m := by ring
      _ ≤ (pvsGamma L_h A C α j / 2) *
          ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2 :=
        mul_le_mul hcoeff hm_le hm_nn (hj_nn.trans hcoeff)
  have hcomb : (m / (2 * (L_h + C⁻¹ * ‖A‖ ^ 2))) * D ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left hsum_pow
      (by positivity : 0 ≤ m / (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)))
    exact h1.trans (hsum_m.trans hsum_ub)
  have hscale := mul_le_mul_of_nonneg_left hcomb
    (by positivity : 0 ≤ 2 * (L_h + C⁻¹ * ‖A‖ ^ 2) / D)
  have hleft : (2 * (L_h + C⁻¹ * ‖A‖ ^ 2) / D) *
      (m / (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) * D) = m := by
    field_simp [hden_pos.ne', hD.ne']
  rwa [hleft] at hscale

private lemma inf'_criticalityDist_le_of_inf'_sq_le [CompleteSpace H] [CompleteSpace G]
    (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} (hLh : 0 ≤ L_h) (gradH : H → H) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    (hlsc : LowerSemicontinuous g) {C α θ R : ℝ} (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) {x : ℕ → H} (hx_mem : ∀ j, x j ∈ V)
    {S : Finset ℕ} (hSne : S.Nonempty) (hS1 : ∀ j ∈ S, 1 ≤ j) {k : ℕ} (hk : 1 ≤ k)
    (hmin_sq : S.inf' hSne
      (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2) ≤
      (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / (θ * (k : ℝ) ^ (1 - α)) * R) :
    S.inf' hSne (fun j ↦ criticalityDist V gradH A ρ g (pvsMuNNReal C α j) (x j)) ≤
      (k : ℝ) ^ ((α - 1) / 2) *
        (Real.sqrt 2 * Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) / Real.sqrt θ * Real.sqrt R) := by
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hden_pos : 0 < L_h + C⁻¹ * ‖A‖ ^ 2 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk)
  have hk_rpow_pos : 0 < (k : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hk_pos _
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hSne
    (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2)
  have hj₀1 : 1 ≤ j₀ := hS1 j₀ hj₀
  have hμj_pos : 0 < pvsMuNNReal C α j₀ := pvsMuNNReal_pos hC hj₀1
  have hcoe_j : (pvsMuNNReal C α j₀ : ℝ) = pvsMu C α j₀ := coe_pvsMuNNReal_of_nonneg hC.le j₀
  have hμj_le_C : pvsMu C α j₀ ≤ C := by
    rw [pvsMu_def]
    have h1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀1
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hα0.le)
    nlinarith
  have hρμj : 0 < 1 - ρ * (pvsMuNNReal C α j₀ : ℝ) := by rw [hcoe_j]; nlinarith
  have hcrit_le : criticalityDist V gradH A ρ g (pvsMuNNReal C α j₀) (x j₀) ≤
      ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j₀) (x j₀))‖ :=
    criticalityDist_le_norm_starProjection_regGrad (hx_mem j₀) gradH A hwc hlsc hμj_pos hρμj
  have hR_nn : 0 ≤ R := by
    have h0 : 0 ≤ S.inf' hSne
        (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2) :=
      Finset.le_inf' hSne _ fun j _ ↦ sq_nonneg _
    have hfac_pos : 0 < (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / (θ * (k : ℝ) ^ (1 - α)) := by positivity
    nlinarith
  have hsqrt_le : ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j₀) (x j₀))‖ ≤
      (k : ℝ) ^ ((α - 1) / 2) *
        (Real.sqrt 2 * Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) / Real.sqrt θ * Real.sqrt R) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← hj₀_eq]
    calc Real.sqrt (S.inf' hSne
          (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2))
        ≤ Real.sqrt ((2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / (θ * (k : ℝ) ^ (1 - α)) * R) :=
          Real.sqrt_le_sqrt hmin_sq
      _ = (k : ℝ) ^ ((α - 1) / 2) *
            (Real.sqrt 2 * Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) / Real.sqrt θ * Real.sqrt R) := by
          have hrearr : (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / (θ * (k : ℝ) ^ (1 - α)) * R =
              ((k : ℝ) ^ (1 - α))⁻¹ * ((2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / θ * R) := by
            field_simp [hθ.ne', hk_rpow_pos.ne']
          rw [hrearr, Real.sqrt_mul (by positivity), sqrt_rpow_neg_one_sub hk_pos,
            Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
            Real.sqrt_mul (by norm_num)]
  exact (Finset.inf'_le _ hj₀).trans (hcrit_le.trans hsqrt_le)

end CriticalPointAndKeyBounds

section Theorem31

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Telescoped weighted gradient-norm sum `\label{des_pv_grad}` for Algorithm 1 under
`L_g`-Lipschitzness of `g`. -/
theorem pvs_telescoped_projGrad_sq_le (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {x₁ : H} (hx₁ : x₁ ∈ V) {C α Fstar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hFstar : ∀ k, 1 ≤ k →
      Fstar ≤ regObj h A g (pvsMuNNReal C α k) (pvsSeq V L_h gradH A g C α x₁ k))
    {K : ℕ} (hK : 1 ≤ K) :
    let x := pvsSeq V L_h gradH A g C α x₁
    ∑ k ∈ Finset.Icc 1 K,
      (pvsGamma L_h A C α k / 2) *
        ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α k) (x k))‖ ^ 2 ≤
      regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2 := by
  intro x
  have hlsc : LowerSemicontinuous g := hlip.continuous.lowerSemicontinuous
  have htel := telescoped_sum_Icc_le
    (f := fun k ↦ regObj h A g (pvsMuNNReal C α k) (x k))
    (c := fun k ↦ (pvsGamma L_h A C α k / 2) *
      ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α k) (x k))‖ ^ 2)
    (μ := pvsMu C α) (B := (L_g : ℝ) ^ 2) hK fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have hdesc := regObj_succ_le V hh hρ hwc hlsc hA hC h2ρC hα0.le hx₁ hk1
      have hshift := regObj_shift_le_of_lipschitz h A hρ hwc hlip hC h2ρC hα0 hα1.le hk1
        (x (k + 1))
      dsimp only [x] at hdesc ⊢
      linarith
  have hμ1 : pvsMu C α 1 = C := by
    rw [pvsMu_def, Nat.cast_one, Real.one_rpow, mul_one]
  have hμK1 : 0 < pvsMu C α (K + 1) := pvsMu_pos hC (by omega)
  have hFK1 : Fstar ≤ regObj h A g (pvsMuNNReal C α (K + 1)) (x (K + 1)) :=
    hFstar (K + 1) (by omega)
  have hx1_eq : x 1 = x₁ := pvsSeq_one V L_h gradH A g C α x₁
  rw [hx1_eq, hμ1] at htel
  have hLg_sq : 0 ≤ (L_g : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Minimum squared projected gradient bound `\label{des_min_proj_grad}` for Algorithm 1. -/
theorem pvs_min_projGrad_sq_le (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {x₁ : H} (hx₁ : x₁ ∈ V) {C α Fstar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hFstar : ∀ k, 1 ≤ k →
      Fstar ≤ regObj h A g (pvsMuNNReal C α k) (pvsSeq V L_h gradH A g C α x₁ k))
    {K : ℕ} (hK : 1 ≤ K) :
    let x := pvsSeq V L_h gradH A g C α x₁
    (Finset.Icc 1 K).inf' ⟨1, Finset.left_mem_Icc.2 hK⟩
      (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2) ≤
      (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / (((2 : ℝ) ^ (1 - α) - 1) * (K : ℝ) ^ (1 - α)) *
        (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2) := by
  intro x
  have htel := pvs_telescoped_projGrad_sq_le V hh hρ hwc hlip hA hx₁ hα0 hα1 hC h2ρC hFstar hK
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα1
  have h2α_pos : 0 < (2 : ℝ) ^ (1 - α) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) h1α_pos
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hK)
  have hsum_lower : ((2 : ℝ) ^ (1 - α) - 1) * (K : ℝ) ^ (1 - α) ≤
      ∑ j ∈ Finset.Icc 1 K, (j : ℝ) ^ (-α) := by
    have h1 := rpow_sub_one_ge hα0 hα1 K
    have h2 := sum_rpow_neg_ge_sub_rpow hα0 hα1 le_rfl hK
    rw [Nat.cast_one, Real.one_rpow] at h2
    have hnum_nn : 0 ≤ ((K : ℝ) + 1) ^ (1 - α) - 1 := by
      have : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ (1 - α) :=
        Real.one_le_rpow (by linarith) h1α_pos.le
      linarith
    have hdiv : ((K : ℝ) + 1) ^ (1 - α) - 1 ≤ (((K : ℝ) + 1) ^ (1 - α) - 1) / (1 - α) := by
      rw [le_div_iff₀ h1α_pos]
      nlinarith
    exact h1.trans (hdiv.trans h2)
  exact inf'_projGrad_sq_le_of_sum_le V hh.nonneg gradH hA g hC hα0.le
    (mul_pos h2α_pos (Real.rpow_pos_of_pos hK_pos _)) x ⟨1, Finset.left_mem_Icc.2 hK⟩
    (fun j hj ↦ (Finset.mem_Icc.1 hj).1) hsum_lower htel

/-- Theorem 3.1: convergence rate of Algorithm 1 when `g` is
`L_g`-Lipschitz. -/
theorem pvs_convergence_lipschitz (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {x₁ : H} (hx₁ : x₁ ∈ V) {C α Fstar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hFstar : ∀ k, 1 ≤ k →
      Fstar ≤ regObj h A g (pvsMuNNReal C α k) (pvsSeq V L_h gradH A g C α x₁ k)) :
    let x := pvsSeq V L_h gradH A g C α x₁
    let Ctilde := Real.sqrt 2 * Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) /
      Real.sqrt ((2 : ℝ) ^ (1 - α) - 1) *
      Real.sqrt (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2)
    ∀ k (hk : 1 ≤ k),
      (Finset.Icc 1 k).inf' ⟨1, Finset.left_mem_Icc.2 hk⟩
        (fun j ↦ criticalityDist V gradH A ρ g (pvsMuNNReal C α j) (x j)) ≤
        (k : ℝ) ^ ((α - 1) / 2) * Ctilde ∧
      ‖A (x k) - TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α k) (A (x k))‖ ≤
        (k : ℝ) ^ (-α) * C * (L_g : ℝ) := by
  intro x Ctilde k hk
  have hlsc : LowerSemicontinuous g := hlip.continuous.lowerSemicontinuous
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα1
  have h2α_pos : 0 < (2 : ℝ) ^ (1 - α) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) h1α_pos
    linarith
  constructor
  · have hmin_sq := pvs_min_projGrad_sq_le V hh hρ hwc hlip hA hx₁ hα0 hα1 hC h2ρC hFstar hk
    exact inf'_criticalityDist_le_of_inf'_sq_le V hh.nonneg gradH hA hρ hwc hlsc hC h2ρC
      hα0 hα1 h2α_pos (pvsSeq_mem V L_h gradH A g C α hx₁) ⟨1, Finset.left_mem_Icc.2 hk⟩
      (fun j hj ↦ (Finset.mem_Icc.1 hj).1) hk hmin_sq
  · have hμk_pos : 0 < pvsMuNNReal C α k := pvsMuNNReal_pos hC hk
    have hcoe_k : (pvsMuNNReal C α k : ℝ) = pvsMu C α k := coe_pvsMuNNReal_of_nonneg hC.le k
    have hμk_le_C : pvsMu C α k ≤ C := by
      rw [pvsMu_def]
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hα0.le)
      nlinarith
    have h2ρμk : 2 * ρ * (pvsMuNNReal C α k : ℝ) ≤ 1 := by rw [hcoe_k]; nlinarith
    have hprox := norm_sub_proximalMap_le_mul_of_lipschitz hρ hwc hlip hμk_pos h2ρμk (A (x k))
    rw [hcoe_k, pvsMu_def] at hprox
    linarith

end Theorem31

section AffineSubspaceRemark

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Remark 3.1 objective shift identity on an affine subspace `W + z₀`. -/
theorem affine_obj_eq_shifted (h : H → ℝ) (A : H →L[ℝ] G) (g : G → ℝ) (z₀ u : H) :
    h (u + z₀) + g (A (u + z₀)) =
      (fun w ↦ h (w + z₀)) u + (fun y ↦ g (y + A z₀)) (A u) := by
  rw [map_add]

/-- Remark 3.1 equivalence between minimizing `h(x) + g(Ax)` over the affine subspace
`z₀ +ᵥ (W : Set H)` and minimizing the shifted composite objective over `W`. -/
theorem isMinOn_affine_iff_shifted (W : Submodule ℝ H) (h : H → ℝ) (A : H →L[ℝ] G)
    (g : G → ℝ) (z₀ u₀ : H) :
    IsMinOn (fun x ↦ h x + g (A x)) (z₀ +ᵥ (W : Set H)) (u₀ + z₀) ↔
      IsMinOn (fun u ↦ (fun w ↦ h (w + z₀)) u + (fun y ↦ g (y + A z₀)) (A u))
        (W : Set H) u₀ := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin u hu
    have hmem : u + z₀ ∈ z₀ +ᵥ (W : Set H) := ⟨u, hu, add_comm z₀ u⟩
    simpa only [map_add] using hmin (u + z₀) hmem
  · intro hmin x hx
    rcases hx with ⟨u, hu, rfl⟩
    simpa only [vadd_eq_add, add_comm z₀ u, map_add] using hmin u hu

omit [NormedAddCommGroup G] [InnerProductSpace ℝ G] in
/-- Remark 3.1: translating the argument of `h` preserves `TauCeti.HasLipschitzGrad L_h`. -/
theorem hasLipschitzGrad_comp_add_right {L_h : ℝ} {h : H → ℝ} {gradH : H → H}
    (hh : TauCeti.HasLipschitzGrad L_h h gradH) (z₀ : H) :
    TauCeti.HasLipschitzGrad L_h (fun u ↦ h (u + z₀)) (fun u ↦ gradH (u + z₀)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hh.nonneg, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hd : HasFDerivAt (fun w : H ↦ w + z₀) (ContinuousLinearMap.id ℝ H) u :=
      (hasFDerivAt_id u).add_const z₀
    have hcomp := (hh.hasFDerivAt (u + z₀)).comp u hd
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  · have hsub : (u + z₀) - (v + z₀) = u - v := by abel
    simpa [hsub] using hh.lipschitz (u + z₀) (v + z₀)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Remark 3.1: translating the argument of `g` preserves `ρ`-weak convexity. -/
theorem isWeaklyConvex_comp_add_right {ρ : ℝ} {g : G → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) (c : G) :
    NonsmoothOptimization.IsWeaklyConvex ρ (fun y ↦ g (y + c)) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff] at hwc ⊢
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := hwc.2 (mem_univ (x + c)) (mem_univ (y + c)) ha hb hab
  have hlin : a • x + b • y + c = a • (x + c) + b • (y + c) := by
    rw [smul_add, smul_add]
    have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc a • x + b • y + c = a • x + b • y + (a • c + b • c) := by rw [hc]
      _ = a • x + a • c + (b • y + b • c) := by abel
  have hnorm_eq : ∀ w : G, ‖w + c‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, c⟫ + ‖c‖ ^ 2 :=
    fun w ↦ norm_add_sq_real w c
  have hinner_comb : ⟪a • x + b • y, c⟫ = a * ⟪x, c⟫ + b * ⟪y, c⟫ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp
  simp only [smul_eq_mul] at hconv ⊢
  rw [← hlin, hnorm_eq (a • x + b • y), hnorm_eq x, hnorm_eq y, hinner_comb] at hconv
  have hcancel : (ρ / 2) * (2 * (a * ⟪x, c⟫ + b * ⟪y, c⟫) + ‖c‖ ^ 2) =
      a * ((ρ / 2) * (2 * ⟪x, c⟫ + ‖c‖ ^ 2)) + b * ((ρ / 2) * (2 * ⟪y, c⟫ + ‖c‖ ^ 2)) := by
    calc (ρ / 2) * (2 * (a * ⟪x, c⟫ + b * ⟪y, c⟫) + ‖c‖ ^ 2)
        = (ρ / 2) * (2 * (a * ⟪x, c⟫ + b * ⟪y, c⟫) + (a + b) * ‖c‖ ^ 2) := by rw [hab, one_mul]
      _ = a * ((ρ / 2) * (2 * ⟪x, c⟫ + ‖c‖ ^ 2)) + b * ((ρ / 2) * (2 * ⟪y, c⟫ + ‖c‖ ^ 2)) := by
          ring
  linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [InnerProductSpace ℝ G] in
/-- Remark 3.1: translating the argument of `g` preserves lower semicontinuity. -/
theorem lowerSemicontinuous_comp_add_right {g : G → ℝ} (hlsc : LowerSemicontinuous g) (c : G) :
    LowerSemicontinuous (fun y ↦ g (y + c)) :=
  fun y a ha ↦
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (hlsc (y + c) a ha)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [InnerProductSpace ℝ G] in
/-- Remark 3.1: translating the argument of `g` preserves `L_g`-Lipschitzness. -/
theorem lipschitzWith_comp_add_right {L_g : ℝ≥0} {g : G → ℝ} (hlip : LipschitzWith L_g g) (c : G) :
    LipschitzWith L_g (fun y ↦ g (y + c)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, add_sub_add_right_eq_sub] using hlip.dist_le_mul (x + c) (y + c)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Remark 3.1 proximal shift identity:
`prox_{μ g(· + c)}(y) = prox_{μ g}(y + c) - c` for `ρ`-weakly convex lsc `g`. -/
theorem proximalMap_comp_add_right [CompleteSpace G] {ρ : ℝ} {g : G → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) (hlsc : LowerSemicontinuous g)
    {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : 0 < 1 - ρ * (μ : ℝ)) (c y : G) :
    TauCeti.proximalMap (fun w ↦ (g (w + c) : EReal)) μ y =
      TauCeti.proximalMap (fun z ↦ (g z : EReal)) μ (y + c) - c := by
  have hwc_shift : NonsmoothOptimization.IsWeaklyConvex ρ (fun w ↦ g (w + c)) :=
    isWeaklyConvex_comp_add_right hwc c
  have hlsc_shift : LowerSemicontinuous (fun w ↦ g (w + c)) :=
    lowerSemicontinuous_comp_add_right hlsc c
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun z ↦ (g z : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hwcE_shift : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun w ↦ (g (w + c) : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc_shift
  have hlscE : LowerSemicontinuous (fun z ↦ (g z : EReal)) := lowerSemicontinuous_coe_ereal hlsc
  have hlscE_shift : LowerSemicontinuous (fun w ↦ (g (w + c) : EReal)) :=
    lowerSemicontinuous_coe_ereal hlsc_shift
  have hpropE : TauCeti.IsProper (fun z ↦ (g z : EReal)) := TauCeti.isProper_coe g
  have hpropE_shift : TauCeti.IsProper (fun w ↦ (g (w + c) : EReal)) :=
    TauCeti.isProper_coe (fun w ↦ g (w + c))
  set p : G := TauCeti.proximalMap (fun z ↦ (g z : EReal)) μ (y + c)
  symm
  rw [NonsmoothOptimization.eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex
    hpropE_shift hlscE_shift hwcE_shift hμ hρμ]
  rw [NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower
    (fun _ ↦ EReal.coe_ne_bot _) hwcE_shift]
  have hp_mem : (μ : ℝ)⁻¹ • ((y + c) - p) ∈
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) p :=
    NonsmoothOptimization.smul_sub_proximalMap_mem_innerLimitingSubdiff hpropE hlscE hwcE hμ hρμ
      (y + c)
  have hquad := (NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower
    (fun _ ↦ EReal.coe_ne_bot _) hwcE).1 hp_mem
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w ↦ ?_⟩
  have heq1 : y - (p - c) = (y + c) - p := by abel
  have heq2 : (p - c) + c = p := sub_add_cancel p c
  have heq3 : w - (p - c) = (w + c) - p := by abel
  rw [heq1, heq2, heq3]
  exact hquad.2.2 (w + c)

end AffineSubspaceRemark

section Theorem32

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Theorem 3.2: convergence rate of Algorithm 1 on `G = EuclideanSpace ℝ (Fin m)` when the
iterates are bounded, without requiring `g` to be Lipschitz. -/
theorem pvs_convergence_bounded (V : Submodule ℝ H) [V.HasOrthogonalProjection] {m : ℕ}
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) (hlsc : LowerSemicontinuous g)
    {A : H →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : A ≠ 0)
    {x₁ : H} (hx₁ : x₁ ∈ V) {C α Fstar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hFstar : ∀ k, 1 ≤ k →
      Fstar ≤ regObj h A g (pvsMuNNReal C α k) (pvsSeq V L_h gradH A g C α x₁ k))
    (hbdd : ∃ M : ℝ, ∀ k, 1 ≤ k → ‖pvsSeq V L_h gradH A g C α x₁ k‖ ≤ M) :
    let x := pvsSeq V L_h gradH A g C α x₁
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∃ N : ℕ, 1 ≤ N ∧ (1 + 1 / (N : ℝ)) ^ (1 - α) - 1 < 1 / 2 ∧
      let Ctilde := Real.sqrt 2 * Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) /
        Real.sqrt ((1 + 1 / (N : ℝ)) ^ (1 - α) - 1) *
        Real.sqrt (regObj h A g (pvsMuNNReal C α N) (x N) - Fstar + pvsMu C α N * ℓ ^ 2)
      ∀ k (hNk : N ≤ k),
        (Finset.Icc N k).inf' ⟨N, Finset.left_mem_Icc.2 hNk⟩
          (fun j ↦ criticalityDist V gradH A ρ g (pvsMuNNReal C α j) (x j)) ≤
          (k : ℝ) ^ ((α - 1) / 2) * Ctilde ∧
        ‖A (x k) - TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α k) (A (x k))‖ ≤
          (k : ℝ) ^ (-α) * C * ℓ := by
  intro x
  obtain ⟨M, hM⟩ := hbdd
  set R : ℝ := max M 0
  have hR_nn : 0 ≤ R := le_max_right M 0
  have hx_le : ∀ k, 1 ≤ k → ‖x k‖ ≤ R := fun k hk ↦ (hM k hk).trans (le_max_left M 0)
  set S : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 (‖A‖ * R)
  have hS_ne : S.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hS_bdd : Bornology.IsBounded S := Metric.isBounded_closedBall
  have hAx_mem : ∀ k, 1 ≤ k → A (x k) ∈ S := fun k hk ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (A.le_opNorm (x k)).trans (mul_le_mul_of_nonneg_left (hx_le k hk) (norm_nonneg A))
  obtain ⟨ℓ, hℓ_nn, μ₀, hμ₀_pos, _, _, hgrad_bdd⟩ :=
    exists_moreauGrad_norm_bound_on_bounded hS_ne hS_bdd hρ hwc hlsc
  set N : ℕ := max 2 (Nat.ceil ((C / μ₀) ^ (1 / α)) + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hθ_lt : (1 + 1 / (N : ℝ)) ^ (1 - α) - 1 < 1 / 2 := by
    have hdiv_le : 1 / (N : ℝ) ≤ 1 / 2 := by
      have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      exact one_div_le_one_div_of_le (by norm_num) hN2'
    have hbase_le : 1 + 1 / (N : ℝ) ≤ 3 / 2 := by linarith
    have hrpow_le : (1 + 1 / (N : ℝ)) ^ (1 - α) ≤ (3 / 2 : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow (by positivity) hbase_le h1α_pos.le
    have hrpow_lt : (3 / 2 : ℝ) ^ (1 - α) < (3 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_one] at hrpow_lt
    linarith
  have hμN_lt : pvsMu C α N < μ₀ := by
    have hCμ_pos : 0 < C / μ₀ := div_pos hC hμ₀_pos
    have hceil_lt : (C / μ₀) ^ (1 / α) < (N : ℝ) := by
      have hle1 : (C / μ₀) ^ (1 / α) ≤ (Nat.ceil ((C / μ₀) ^ (1 / α)) : ℝ) := Nat.le_ceil _
      have hle2 : Nat.ceil ((C / μ₀) ^ (1 / α)) + 1 ≤ N := le_max_right _ _
      have hle2' : (Nat.ceil ((C / μ₀) ^ (1 / α)) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle2
      linarith
    have hpow_lt : C / μ₀ < (N : ℝ) ^ α := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hCμ_pos.le _) hceil_lt hα0
      rw [← Real.rpow_mul hCμ_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
      exact h1
    rw [pvsMu_def, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos α)]
    have hmul := (div_lt_iff₀ hμ₀_pos).1 hpow_lt
    linarith
  have hμ_lt_all : ∀ k, N ≤ k → pvsMu C α k < μ₀ := fun k hk ↦
    lt_of_le_of_lt (pvsMu_antitone hC.le hα0.le hN1 hk) hμN_lt
  refine ⟨ℓ, hℓ_nn, N, hN1, hθ_lt, ?_⟩
  intro Ctilde k hNk
  have hk1 : 1 ≤ k := le_trans hN1 hNk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk1)
  set θ : ℝ := (1 + 1 / (N : ℝ)) ^ (1 - α) - 1
  have hθ_pos : 0 < θ := by
    have hdiv_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have hgt1 : (1 : ℝ) < 1 + 1 / (N : ℝ) := by linarith
    have : (1 : ℝ) < (1 + 1 / (N : ℝ)) ^ (1 - α) := Real.one_lt_rpow hgt1 h1α_pos
    dsimp only [θ]
    linarith
  constructor
  · have htel := telescoped_sum_Icc_le
      (f := fun j ↦ regObj h A g (pvsMuNNReal C α j) (x j))
      (c := fun j ↦ (pvsGamma L_h A C α j / 2) *
        ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2)
      (μ := pvsMu C α) (B := ℓ ^ 2) hNk fun j hj ↦ by
        have hjN : N ≤ j := (Finset.mem_Icc.1 hj).1
        have hj1 : 1 ≤ j := le_trans hN1 hjN
        have hdesc := regObj_succ_le V hh hρ hwc hlsc hA hC h2ρC hα0.le hx₁ hj1
        have hshift := regObj_shift_le h A hρ hwc hlsc hC h2ρC hα0 hα1.le hj1 (x (j + 1))
        have hcoe_j : (pvsMuNNReal C α j : ℝ) = pvsMu C α j := coe_pvsMuNNReal_of_nonneg hC.le j
        have hgrad_le := (hgrad_bdd (pvsMuNNReal C α j)
          (by rw [hcoe_j]; exact pvsMu_pos hC hj1)
          (by rw [hcoe_j]; exact hμ_lt_all j hjN)
          (A (x (j + 1))) (hAx_mem (j + 1) (by omega))).2.1
        have hdiff_nn : 0 ≤ pvsMu C α j - pvsMu C α (j + 1) :=
          sub_nonneg.2 (pvsMu_antitone hC.le hα0.le hj1 (Nat.le_add_right j 1))
        have hsq_le : ‖∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal))
            (pvsMuNNReal C α j)) (A (x (j + 1)))‖ ^ 2 ≤ ℓ ^ 2 := by
          nlinarith [norm_nonneg (∇ (TauCeti.moreauEnvelope (fun w ↦ (g w : EReal))
            (pvsMuNNReal C α j)) (A (x (j + 1))))]
        dsimp only [x] at hdesc ⊢
        nlinarith [hdesc, hshift, hdiff_nn, hsq_le]
    have hμk1_pos : 0 < pvsMu C α (k + 1) := pvsMu_pos hC (by omega)
    have hFk1 : Fstar ≤ regObj h A g (pvsMuNNReal C α (k + 1)) (x (k + 1)) :=
      hFstar (k + 1) (by omega)
    have hsum_ub : ∑ j ∈ Finset.Icc N k,
        (pvsGamma L_h A C α j / 2) *
          ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2 ≤
        regObj h A g (pvsMuNNReal C α N) (x N) - Fstar + pvsMu C α N * ℓ ^ 2 := by
      have hprod_nn : 0 ≤ pvsMu C α (k + 1) * ℓ ^ 2 := mul_nonneg hμk1_pos.le (sq_nonneg ℓ)
      linarith
    have hsum_lower : θ * (k : ℝ) ^ (1 - α) ≤ ∑ j ∈ Finset.Icc N k, (j : ℝ) ^ (-α) := by
      have h1 := rpow_sub_rpow_ge hα0 hα1 hN1 hθ_lt hNk
      have h2 := sum_rpow_neg_ge_sub_rpow hα0 hα1 hN1 hNk
      have hnum_nn : 0 ≤ ((k : ℝ) + 1) ^ (1 - α) - (N : ℝ) ^ (1 - α) := by
        have hle : (N : ℝ) ≤ (k : ℝ) + 1 := by
          have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
          linarith
        have := Real.rpow_le_rpow hN_pos.le hle h1α_pos.le
        linarith
      have hdiv : ((k : ℝ) + 1) ^ (1 - α) - (N : ℝ) ^ (1 - α) ≤
          (((k : ℝ) + 1) ^ (1 - α) - (N : ℝ) ^ (1 - α)) / (1 - α) := by
        rw [le_div_iff₀ h1α_pos]
        nlinarith [h1α_pos, hα0, hnum_nn]
      exact h1.trans (hdiv.trans h2)
    have hmin_sq := inf'_projGrad_sq_le_of_sum_le V hh.nonneg gradH hA g hC hα0.le
      (mul_pos hθ_pos (Real.rpow_pos_of_pos hk_pos _)) x ⟨N, Finset.left_mem_Icc.2 hNk⟩
      (fun j hj ↦ le_trans hN1 (Finset.mem_Icc.1 hj).1) hsum_lower hsum_ub
    exact inf'_criticalityDist_le_of_inf'_sq_le V hh.nonneg gradH hA hρ hwc hlsc hC h2ρC
      hα0 hα1 hθ_pos (pvsSeq_mem V L_h gradH A g C α hx₁) ⟨N, Finset.left_mem_Icc.2 hNk⟩
      (fun j hj ↦ le_trans hN1 (Finset.mem_Icc.1 hj).1) hk1 hmin_sq
  · have hcoe_k : (pvsMuNNReal C α k : ℝ) = pvsMu C α k := coe_pvsMuNNReal_of_nonneg hC.le k
    have hμk_pos : 0 < pvsMu C α k := pvsMu_pos hC hk1
    have hprox := (hgrad_bdd (pvsMuNNReal C α k)
      (by rw [hcoe_k]; exact hμk_pos)
      (by rw [hcoe_k]; exact hμ_lt_all k hNk)
      (A (x k)) (hAx_mem k hk1)).2.2
    rw [hcoe_k] at hprox
    have hmul := mul_le_mul_of_nonneg_left hprox hμk_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hμk_pos.ne', one_mul, pvsMu_def] at hmul
    linarith

end Theorem32

section EpochAlgorithmAndTheorem41

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Literal stopping condition printed in Algorithm 2, testing the
unprojected gradient norm `‖∇F_j(x_j)‖ ≤ ε` together with
`‖A x_j - prox_{μ_j g}(A x_j)‖ ≤ ε ^ (2 * α / (1 - α))`. -/
def epochLiteralStop (V : Submodule ℝ H) [V.HasOrthogonalProjection] (L_h : ℝ)
    (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ) (C α : ℝ) (x₁ : H) (ε : ℝ) (j : ℕ) : Prop :=
  ‖regGrad gradH A g (pvsMuNNReal C α j) (pvsSeq V L_h gradH A g C α x₁ j)‖ ≤ ε ∧
    ‖A (pvsSeq V L_h gradH A g C α x₁ j) -
      TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j)
        (A (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤
      ε ^ (2 * α / (1 - α))

theorem epochLiteralStop_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (L_h : ℝ)
    (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ) (C α : ℝ) (x₁ : H) (ε : ℝ) (j : ℕ) :
    epochLiteralStop V L_h gradH A g C α x₁ ε j =
      (‖regGrad gradH A g (pvsMuNNReal C α j) (pvsSeq V L_h gradH A g C α x₁ j)‖ ≤ ε ∧
        ‖A (pvsSeq V L_h gradH A g C α x₁ j) -
          TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j)
            (A (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤
          ε ^ (2 * α / (1 - α))) := by
  rfl

@[simp]
theorem epochLiteralStop_iff (V : Submodule ℝ H) [V.HasOrthogonalProjection] (L_h : ℝ)
    (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ) (C α : ℝ) (x₁ : H) (ε : ℝ) (j : ℕ) :
    epochLiteralStop V L_h gradH A g C α x₁ ε j ↔
      ‖regGrad gradH A g (pvsMuNNReal C α j) (pvsSeq V L_h gradH A g C α x₁ j)‖ ≤ ε ∧
        ‖A (pvsSeq V L_h gradH A g C α x₁ j) -
          TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j)
            (A (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤
          ε ^ (2 * α / (1 - α)) := by
  rfl

/-- Repaired stopping condition for Algorithm 2, testing the projected
gradient norm `‖P_V ∇F_j(x_j)‖ ≤ ε` together with
`‖A x_j - prox_{μ_j g}(A x_j)‖ ≤ ε ^ (2 * α / (1 - α))`. -/
def epochProjStop (V : Submodule ℝ H) [V.HasOrthogonalProjection] (L_h : ℝ)
    (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ) (C α : ℝ) (x₁ : H) (ε : ℝ) (j : ℕ) : Prop :=
  ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j)
      (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤ ε ∧
    ‖A (pvsSeq V L_h gradH A g C α x₁ j) -
      TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j)
        (A (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤
      ε ^ (2 * α / (1 - α))

theorem epochProjStop_def (V : Submodule ℝ H) [V.HasOrthogonalProjection] (L_h : ℝ)
    (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ) (C α : ℝ) (x₁ : H) (ε : ℝ) (j : ℕ) :
    epochProjStop V L_h gradH A g C α x₁ ε j =
      (‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j)
          (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤ ε ∧
        ‖A (pvsSeq V L_h gradH A g C α x₁ j) -
          TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j)
            (A (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤
          ε ^ (2 * α / (1 - α))) := by
  rfl

@[simp]
theorem epochProjStop_iff (V : Submodule ℝ H) [V.HasOrthogonalProjection] (L_h : ℝ)
    (gradH : H → H) (A : H →L[ℝ] G) (g : G → ℝ) (C α : ℝ) (x₁ : H) (ε : ℝ) (j : ℕ) :
    epochProjStop V L_h gradH A g C α x₁ ε j ↔
      ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j)
          (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤ ε ∧
        ‖A (pvsSeq V L_h gradH A g C α x₁ j) -
          TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j)
            (A (pvsSeq V L_h gradH A g C α x₁ j))‖ ≤
          ε ^ (2 * α / (1 - α)) := by
  rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma moreauEnvelope_zero_eq_zero {μ : ℝ≥0} (hμ : 0 < μ) (y : G) :
    TauCeti.moreauEnvelope (fun _ : G ↦ ((0 : ℝ) : EReal)) μ y = 0 := by
  have hwc : NonsmoothOptimization.IsWeaklyConvex (0 : ℝ) (fun _ : G ↦ (0 : ℝ)) := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    simpa using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set G))
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex 0 (fun _ : G ↦ ((0 : ℝ) : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hlscE : LowerSemicontinuous (fun _ : G ↦ ((0 : ℝ) : EReal)) :=
    lowerSemicontinuous_const
  have hpropE : TauCeti.IsProper (fun _ : G ↦ ((0 : ℝ) : EReal)) :=
    TauCeti.isProper_coe (fun _ : G ↦ (0 : ℝ))
  have hρμ : (0 : ℝ) < 1 - 0 * (μ : ℝ) := by norm_num
  have heq := NonsmoothOptimization.moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex
    hpropE hlscE hwcE hμ hρμ y
  have hle := NonsmoothOptimization.moreauEnvelope_le_toReal_add_div_of_isErealWeaklyConvex
    hpropE hlscE hwcE hμ hρμ y (z := y) (EReal.coe_ne_top 0)
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hnn : 0 ≤ ‖y - TauCeti.proximalMap (fun _ : G ↦ ((0 : ℝ) : EReal)) μ y‖ ^ 2 /
      (2 * (μ : ℝ)) := by positivity
  simp only [EReal.toReal_coe, zero_add, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at heq hle
  linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma gradient_moreauEnvelope_zero {μ : ℝ≥0} (hμ : 0 < μ) (y : G) :
    ∇ (TauCeti.moreauEnvelope (fun _ : G ↦ ((0 : ℝ) : EReal)) μ) y = 0 := by
  have henv : TauCeti.moreauEnvelope (fun _ : G ↦ ((0 : ℝ) : EReal)) μ = fun _ ↦ (0 : ℝ) :=
    funext fun z ↦ moreauEnvelope_zero_eq_zero hμ z
  rw [henv]
  have hgrad : HasGradientAt (fun _ : G ↦ (0 : ℝ)) (0 : G) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const (0 : ℝ) y
  exact hgrad.gradient

/-- Erratum counterexample for the literal unprojected stopping test in Algorithm 2: on `H = G =
EuclideanSpace ℝ (Fin 2)` with proper subspace
`V = ker (EuclideanSpace.proj 1)`, `A = id`, `h x = x 1`, `g = 0`, `x₁ = 0`, `α = 1 / 3`, `C = 1`,
`Fstar = 0`, and `ε = 1 / 2`, every standing and local hypothesis of Theorem 4.1 holds, yet
`epochLiteralStop` fails at every iterate `k + 1` (`k ≥ 1`). -/
theorem epoch_literal_stop_counterexample :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).ker
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
    let gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    V ≠ ⊤ ∧
      TauCeti.HasLipschitzGrad 0 h gradH ∧
      NonsmoothOptimization.IsWeaklyConvex 0 g ∧
      LipschitzWith 0 g ∧
      A ≠ 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
      (∀ k, 1 ≤ k →
        (0 : ℝ) ≤ regObj h A g (pvsMuNNReal 1 (1 / 3) k)
          (pvsSeq V 0 gradH A g 1 (1 / 3) 0 k)) ∧
      (∀ k, 1 ≤ k → ¬ epochLiteralStop V 0 gradH A g 1 (1 / 3) 0 (1 / 2) (k + 1)) := by
  intro V A h gradH g
  have hnorm_e1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hmem : e₁ ∈ V := by
      rw [htop]
      exact Submodule.mem_top
    have hzero : e₁ 1 = 0 := hmem
    have hinner : ⟪e₁, e₁⟫ = e₁ 1 := by simp [e₁]
    have hsq : ⟪e₁, e₁⟫ = ‖e₁‖ ^ 2 := real_inner_self_eq_norm_sq e₁
    rw [hinner, hzero] at hsq
    have hnorm1 : ‖e₁‖ = 1 := hnorm_e1
    rw [hnorm1] at hsq
    norm_num at hsq
  have hh : TauCeti.HasLipschitzGrad 0 h gradH := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp [gradH]⟩
    have hproj : h = (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl
    have heq : innerSL ℝ (gradH x) =
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      ext v
      simp [gradH, EuclideanSpace.inner_single_left]
    rw [hproj, heq]
    exact ContinuousLinearMap.hasFDerivAt _
  have hwc : NonsmoothOptimization.IsWeaklyConvex (0 : ℝ) g := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    simpa [g] using convexOn_const (0 : ℝ)
      (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
  have hlip : LipschitzWith 0 g := LipschitzWith.const 0
  have hA : A ≠ 0 := by
    intro h0
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have h1 : A e₀ = 0 := by simp [h0]
    have h2 : ‖e₀‖ = 0 := by simpa [A] using congrArg norm h1
    have hnorm0 : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
    linarith
  have hx₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V := V.zero_mem
  have hFstar : ∀ k, 1 ≤ k →
      (0 : ℝ) ≤ regObj h A g (pvsMuNNReal 1 (1 / 3) k)
        (pvsSeq V 0 gradH A g 1 (1 / 3) 0 k) := by
    intro k hk
    have hmem : pvsSeq V 0 gradH A g 1 (1 / 3) 0 k ∈ V :=
      pvsSeq_mem V 0 gradH A g 1 (1 / 3) hx₁ k
    have hh_zero : h (pvsSeq V 0 gradH A g 1 (1 / 3) 0 k) = 0 := hmem
    have hμk_pos : 0 < pvsMuNNReal 1 (1 / 3) k := pvsMuNNReal_pos zero_lt_one hk
    rw [regObj_def, hh_zero, moreauEnvelope_zero_eq_zero hμk_pos, add_zero]
  have hnot : ∀ k, 1 ≤ k → ¬ epochLiteralStop V 0 gradH A g 1 (1 / 3) 0 (1 / 2) (k + 1) := by
    intro k hk hstop
    rw [epochLiteralStop_iff] at hstop
    have hμ_pos : 0 < pvsMuNNReal 1 (1 / 3) (k + 1) :=
      pvsMuNNReal_pos zero_lt_one (by omega)
    have hgrad_zero : ∇ (TauCeti.moreauEnvelope (fun z ↦ (g z : EReal))
        (pvsMuNNReal 1 (1 / 3) (k + 1)))
        (A (pvsSeq V 0 gradH A g 1 (1 / 3) 0 (k + 1))) = 0 :=
      gradient_moreauEnvelope_zero hμ_pos _
    have hreg : regGrad gradH A g (pvsMuNNReal 1 (1 / 3) (k + 1))
        (pvsSeq V 0 gradH A g 1 (1 / 3) 0 (k + 1)) =
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      rw [regGrad_def, hgrad_zero, map_zero, add_zero]
    have hle := hstop.1
    rw [hreg, hnorm_e1] at hle
    norm_num at hle
  exact ⟨hV_ne_top, hh, hwc, hlip, hA, hx₁, hFstar, hnot⟩

/-- Dyadic-epoch minimum projected gradient norm bound (Section 4): for
every epoch `l : ℕ`,
`min_{2^l ≤ j < 2^{l+1}} ‖P_V ∇F_j(x_j)‖ ≤ Ctilde_epoch * (2^l) ^ ((α - 1) / 2)`. -/
theorem epoch_dyadic_min_projGrad_le (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {x₁ : H} (hx₁ : x₁ ∈ V) {C α Fstar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hFstar : ∀ k, 1 ≤ k →
      Fstar ≤ regObj h A g (pvsMuNNReal C α k) (pvsSeq V L_h gradH A g C α x₁ k))
    (l : ℕ) :
    let x := pvsSeq V L_h gradH A g C α x₁
    let Ctilde_epoch := Real.sqrt (2 * (1 - α) / ((2 : ℝ) ^ (1 - α) - 1)) *
      Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) *
      Real.sqrt (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2)
    (Finset.Ico (2 ^ l : ℕ) (2 ^ (l + 1) : ℕ)).inf'
      ⟨2 ^ l, Finset.left_mem_Ico.2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self l))⟩
      (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖) ≤
      Ctilde_epoch * ((2 : ℝ) ^ l) ^ ((α - 1) / 2) := by
  intro x Ctilde_epoch
  have hpow_pos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hpow_lt : 2 ^ l < 2 ^ (l + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self l)
  have hK1 : 1 ≤ 2 ^ (l + 1) - 1 := by omega
  have htel := pvs_telescoped_projGrad_sq_le V hh hρ hwc hlip hA hx₁ hα0 hα1 hC h2ρC hFstar hK1
  set E : Finset ℕ := Finset.Ico (2 ^ l : ℕ) (2 ^ (l + 1) : ℕ)
  have hEne : E.Nonempty := ⟨2 ^ l, Finset.left_mem_Ico.2 hpow_lt⟩
  have hEsub : E ⊆ Finset.Icc 1 (2 ^ (l + 1) - 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_Icc]
    omega
  have hLh_nn : 0 ≤ L_h := hh.nonneg
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hden_pos : 0 < L_h + C⁻¹ * ‖A‖ ^ 2 := by positivity
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα1
  have h2α_pos : 0 < (2 : ℝ) ^ (1 - α) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) h1α_pos
    linarith
  have hE_sum : ∑ k ∈ E, (pvsGamma L_h A C α k / 2) *
      ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α k) (x k))‖ ^ 2 ≤
      regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hEsub fun k hk _ ↦ ?_).trans htel
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hγ : 0 < pvsGamma L_h A C α k := pvsGamma_pos hLh_nn hA hC hk1
    positivity
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  set D : ℝ := ((2 : ℝ) ^ (1 - α) - 1) / (1 - α) * ((2 : ℝ) ^ l) ^ (1 - α)
  have hD_pos : 0 < D := by positivity
  have hm_le := inf'_projGrad_sq_le_of_sum_le V hLh_nn gradH hA g hC hα0.le hD_pos x hEne
    (fun j hj ↦ le_trans hpow_pos (Finset.mem_Ico.1 hj).1)
    (sum_rpow_neg_Ico_dyadic_ge hα0 hα1 l) hE_sum
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hEne
    (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2)
  have hsqrt_le : ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j₀) (x j₀))‖ ≤
      Ctilde_epoch * ((2 : ℝ) ^ l) ^ ((α - 1) / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← hj₀_eq]
    calc Real.sqrt (E.inf' hEne
          (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2))
        ≤ Real.sqrt ((2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / D *
            (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2)) :=
          Real.sqrt_le_sqrt hm_le
      _ = Ctilde_epoch * ((2 : ℝ) ^ l) ^ ((α - 1) / 2) := by
          have hrearr : (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / D *
              (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2) =
              ((2 * (1 - α) / ((2 : ℝ) ^ (1 - α) - 1)) * (L_h + C⁻¹ * ‖A‖ ^ 2) *
                (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2)) *
              (((2 : ℝ) ^ l) ^ (1 - α))⁻¹ := by
            dsimp only [D]
            field_simp [h1α_pos.ne', h2α_pos.ne', (Real.rpow_pos_of_pos h2l_pos (1 - α)).ne']
          have hR_nn : 0 ≤ regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2 := by
            have h0 : 0 ≤ E.inf' hEne
                (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ^ 2) :=
              Finset.le_inf' hEne _ fun j _ ↦ sq_nonneg _
            have hfac_pos : 0 < (2 * (L_h + C⁻¹ * ‖A‖ ^ 2)) / D := by positivity
            nlinarith
          rw [hrearr, Real.sqrt_mul (by positivity), sqrt_rpow_neg_one_sub h2l_pos,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  exact (Finset.inf'_le _ hj₀).trans hsqrt_le

/-- Dyadic-epoch criticality distance bound `\label{des_crit_1}` (Section 4). -/
theorem epoch_dyadic_min_criticalityDist_le (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {x₁ : H} (hx₁ : x₁ ∈ V) {C α Fstar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hFstar : ∀ k, 1 ≤ k →
      Fstar ≤ regObj h A g (pvsMuNNReal C α k) (pvsSeq V L_h gradH A g C α x₁ k))
    (l : ℕ) :
    let x := pvsSeq V L_h gradH A g C α x₁
    let Ctilde_epoch := Real.sqrt (2 * (1 - α) / ((2 : ℝ) ^ (1 - α) - 1)) *
      Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) *
      Real.sqrt (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2)
    (Finset.Ico (2 ^ l : ℕ) (2 ^ (l + 1) : ℕ)).inf'
      ⟨2 ^ l, Finset.left_mem_Ico.2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self l))⟩
      (fun j ↦ criticalityDist V gradH A ρ g (pvsMuNNReal C α j) (x j)) ≤
      Ctilde_epoch * ((2 : ℝ) ^ l) ^ ((α - 1) / 2) := by
  intro x Ctilde_epoch
  have hpow_lt : 2 ^ l < 2 ^ (l + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self l)
  set E : Finset ℕ := Finset.Ico (2 ^ l : ℕ) (2 ^ (l + 1) : ℕ)
  have hEne : E.Nonempty := ⟨2 ^ l, Finset.left_mem_Ico.2 hpow_lt⟩
  have hproj := epoch_dyadic_min_projGrad_le V hh hρ hwc hlip hA hx₁ hα0 hα1 hC h2ρC hFstar l
  dsimp only at hproj
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hEne
    (fun j ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖)
  have hj₀1 : 1 ≤ j₀ := le_trans Nat.one_le_two_pow (Finset.mem_Ico.1 hj₀).1
  have hμj_pos : 0 < pvsMuNNReal C α j₀ := pvsMuNNReal_pos hC hj₀1
  have hcoe_j : (pvsMuNNReal C α j₀ : ℝ) = pvsMu C α j₀ := coe_pvsMuNNReal_of_nonneg hC.le j₀
  have hμj_le_C : pvsMu C α j₀ ≤ C := by
    rw [pvsMu_def]
    have h1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀1
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hα0.le)
    nlinarith
  have hρμj : 0 < 1 - ρ * (pvsMuNNReal C α j₀ : ℝ) := by rw [hcoe_j]; nlinarith
  have hcrit := criticalityDist_le_norm_starProjection_regGrad
    (pvsSeq_mem V L_h gradH A g C α hx₁ j₀) gradH A hwc hlip.continuous.lowerSemicontinuous
    hμj_pos hρμj
  exact (Finset.inf'_le _ hj₀).trans (hcrit.trans (hj₀_eq ▸ hproj))

/-- Dyadic-epoch proximal residual bound `\label{des_fact_1}` (Section 4): for
`2 ^ l ≤ j < 2 ^ (l + 1)`, `‖A x_j - prox_{μ_j g}(A x_j)‖ ≤ C * (2 ^ l) ^ (-α) * L_g`. -/
theorem epoch_dyadic_prox_err_le (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} (gradH : H → H) {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) {L_g : ℝ≥0} (hlip : LipschitzWith L_g g)
    (A : H →L[ℝ] G) (x₁ : H) {C α : ℝ} (hα0 : 0 < α) (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    {l j : ℕ} (hj : 2 ^ l ≤ j) :
    let x := pvsSeq V L_h gradH A g C α x₁
    ‖A (x j) - TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j) (A (x j))‖ ≤
      C * ((2 : ℝ) ^ l) ^ (-α) * (L_g : ℝ) := by
  intro x
  have hpow1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hj1 : 1 ≤ j := le_trans hpow1 hj
  have hμj_pos : 0 < pvsMuNNReal C α j := pvsMuNNReal_pos hC hj1
  have hcoe_j : (pvsMuNNReal C α j : ℝ) = pvsMu C α j := coe_pvsMuNNReal_of_nonneg hC.le j
  have hμj_le_C : pvsMu C α j ≤ C := by
    rw [pvsMu_def]
    have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hα0.le)
    nlinarith
  have h2ρμj : 2 * ρ * (pvsMuNNReal C α j : ℝ) ≤ 1 := by rw [hcoe_j]; nlinarith
  have hprox := norm_sub_proximalMap_le_mul_of_lipschitz hρ hwc hlip hμj_pos h2ρμj (A (x j))
  have hanti : pvsMu C α j ≤ pvsMu C α (2 ^ l) := pvsMu_antitone hC.le hα0.le hpow1 hj
  rw [hcoe_j] at hprox
  have hcast : ((2 ^ l : ℕ) : ℝ) = (2 : ℝ) ^ l := by push_cast; rfl
  have hstep : pvsMu C α j * (L_g : ℝ) ≤ pvsMu C α (2 ^ l) * (L_g : ℝ) :=
    mul_le_mul_of_nonneg_right hanti (NNReal.coe_nonneg L_g)
  have hrw : pvsMu C α (2 ^ l) * (L_g : ℝ) = C * ((2 : ℝ) ^ l) ^ (-α) * (L_g : ℝ) := by
    rw [pvsMu_def, hcast]
  exact hprox.trans (hrw ▸ hstep)

private lemma exists_two_pow_ge (M : ℝ) : ∃ l : ℕ, M ≤ (2 : ℝ) ^ l := by
  refine ⟨Nat.ceil (max M 0), ?_⟩
  have h1 : M ≤ (Nat.ceil (max M 0) : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
  have h2 : (Nat.ceil (max M 0) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (max M 0)) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil (max M 0))).le
  exact h1.trans h2

/-- Theorem 4.1 (repaired with projected stopping test `epochProjStop`): for every `ε > 0`,
there exists an epoch `l ≥ 1` and iterate index `j ∈ [2 ^ l, 2 ^ (l + 1))` satisfying
`epochProjStop`, `criticalityDist ≤ ε`, `‖A x_j - prox_{μ_j g}(A x_j)‖ ≤ ε ^ (2α / (1 - α))`,
and the explicit complexity bound in terms of `ε ^ (-2 / (1 - α))`. -/
theorem pvs_epoch_termination (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {x₁ : H} (hx₁ : x₁ ∈ V) {C α Fstar ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hFstar : ∀ k, 1 ≤ k →
      Fstar ≤ regObj h A g (pvsMuNNReal C α k) (pvsSeq V L_h gradH A g C α x₁ k))
    (hε : 0 < ε) :
    let x := pvsSeq V L_h gradH A g C α x₁
    let Ctilde_epoch := Real.sqrt (2 * (1 - α) / ((2 : ℝ) ^ (1 - α) - 1)) *
      Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) *
      Real.sqrt (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2)
    ∃ l : ℕ, 1 ≤ l ∧ ∃ j : ℕ, 2 ^ l ≤ j ∧ j < 2 ^ (l + 1) ∧
      epochProjStop V L_h gradH A g C α x₁ ε j ∧
      criticalityDist V gradH A ρ g (pvsMuNNReal C α j) (x j) ≤ ε ∧
      ‖A (x j) - TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j) (A (x j))‖ ≤
        ε ^ (2 * α / (1 - α)) ∧
      (j : ℝ) ≤ max 4 (4 * max (Ctilde_epoch ^ (2 / (1 - α)))
        ((C * (L_g : ℝ)) ^ (1 / α)) * ε ^ (-2 / (1 - α))) := by
  classical
  intro x Ctilde_epoch
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα1
  have hCt_nn : 0 ≤ Ctilde_epoch := by
    dsimp only [Ctilde_epoch]
    positivity
  have hCL_nn : 0 ≤ C * (L_g : ℝ) := mul_nonneg hC.le (NNReal.coe_nonneg L_g)
  set M : ℝ := max (Ctilde_epoch ^ (2 / (1 - α))) ((C * (L_g : ℝ)) ^ (1 / α)) *
    ε ^ (-2 / (1 - α))
  obtain ⟨l, hl1, hMl, hpow_le⟩ :
      ∃ l : ℕ, 1 ≤ l ∧ M ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ (l + 1) ≤ max 4 (4 * M) := by
    by_cases hM2 : M ≤ 2
    · refine ⟨1, le_rfl, ?_, ?_⟩
      · simpa using hM2
      · norm_num
    · push Not at hM2
      set l : ℕ := Nat.find (exists_two_pow_ge M)
      have hl_spec : M ≤ (2 : ℝ) ^ l := Nat.find_spec (exists_two_pow_ge M)
      have hl_ge2 : 2 ≤ l := by
        by_contra hlt
        push Not at hlt
        have hl_cases : l = 0 ∨ l = 1 := by omega
        rcases hl_cases with h0 | h1
        · rw [h0] at hl_spec; norm_num at hl_spec; linarith
        · rw [h1] at hl_spec; norm_num at hl_spec; linarith
      have hl_prev : (2 : ℝ) ^ (l - 1) < M := by
        have hnot := Nat.find_min (exists_two_pow_ge M) (show l - 1 < l by omega)
        linarith
      refine ⟨l, by omega, hl_spec, ?_⟩
      have hpow_eq : (2 : ℝ) ^ (l + 1) = 4 * (2 : ℝ) ^ (l - 1) := by
        have hadd : l + 1 = (l - 1) + 2 := by omega
        rw [hadd, pow_add]
        ring
      rw [hpow_eq]
      exact le_trans (by linarith) (le_max_right 4 (4 * M))
  set T : ℝ := (2 : ℝ) ^ l
  have hT_pos : 0 < T := by positivity
  have hpow_lt : 2 ^ l < 2 ^ (l + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self l)
  set E : Finset ℕ := Finset.Ico (2 ^ l : ℕ) (2 ^ (l + 1) : ℕ)
  have hEne : E.Nonempty := ⟨2 ^ l, Finset.left_mem_Ico.2 hpow_lt⟩
  have hproj_min := epoch_dyadic_min_projGrad_le V hh hρ hwc hlip hA hx₁ hα0 hα1 hC h2ρC hFstar l
  dsimp only at hproj_min
  obtain ⟨j, hjE, hj_eq⟩ := Finset.exists_mem_eq_inf' hEne
    (fun i ↦ ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α i) (x i))‖)
  have hj_lo : 2 ^ l ≤ j := (Finset.mem_Ico.1 hjE).1
  have hj_hi : j < 2 ^ (l + 1) := (Finset.mem_Ico.1 hjE).2
  have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow hj_lo
  have hCt_bound : Ctilde_epoch * T ^ ((α - 1) / 2) ≤ ε := by
    rcases eq_or_lt_of_le hCt_nn with h0 | hpos
    · rw [← h0, zero_mul]
      exact hε.le
    · have hM1 : Ctilde_epoch ^ (2 / (1 - α)) * ε ^ (-2 / (1 - α)) ≤ T := by
        have := mul_le_mul_of_nonneg_right
          (le_max_left (Ctilde_epoch ^ (2 / (1 - α))) ((C * (L_g : ℝ)) ^ (1 / α)))
          (Real.rpow_pos_of_pos hε (-2 / (1 - α))).le
        exact this.trans hMl
      have hr := Real.rpow_le_rpow (by positivity) hM1 (by positivity : 0 ≤ (1 - α) / 2)
      rw [Real.mul_rpow (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hε.le _),
        ← Real.rpow_mul hpos.le, ← Real.rpow_mul hε.le] at hr
      have hexp1 : 2 / (1 - α) * ((1 - α) / 2) = 1 := by field_simp [h1α_pos.ne']
      have hexp2 : -2 / (1 - α) * ((1 - α) / 2) = -1 := by field_simp [h1α_pos.ne']
      rw [hexp1, hexp2, Real.rpow_one, Real.rpow_neg_one] at hr
      have hmul := mul_le_mul_of_nonneg_right hr
        (mul_pos hε (Real.rpow_pos_of_pos hT_pos ((α - 1) / 2))).le
      have hL : Ctilde_epoch * ε⁻¹ * (ε * T ^ ((α - 1) / 2)) =
          Ctilde_epoch * T ^ ((α - 1) / 2) := by
        field_simp [hε.ne']
      have hR : T ^ ((1 - α) / 2) * (ε * T ^ ((α - 1) / 2)) = ε := by
        have hT1 : T ^ ((1 - α) / 2) * T ^ ((α - 1) / 2) = 1 := by
          rw [← Real.rpow_add hT_pos]
          have : (1 - α) / 2 + (α - 1) / 2 = 0 := by ring
          rw [this, Real.rpow_zero]
        calc T ^ ((1 - α) / 2) * (ε * T ^ ((α - 1) / 2))
            = ε * (T ^ ((1 - α) / 2) * T ^ ((α - 1) / 2)) := by ring
          _ = ε := by rw [hT1, mul_one]
      rwa [hL, hR] at hmul
  have hproj_le : ‖V.starProjection (regGrad gradH A g (pvsMuNNReal C α j) (x j))‖ ≤ ε :=
    (hj_eq ▸ hproj_min).trans hCt_bound
  have hprox_bound : C * T ^ (-α) * (L_g : ℝ) ≤ ε ^ (2 * α / (1 - α)) := by
    rcases eq_or_lt_of_le hCL_nn with h0 | hpos
    · have h0' : C * T ^ (-α) * (L_g : ℝ) = 0 := by
        calc C * T ^ (-α) * (L_g : ℝ) = (C * (L_g : ℝ)) * T ^ (-α) := by ring
          _ = 0 := by rw [← h0, zero_mul]
      rw [h0']
      exact (Real.rpow_pos_of_pos hε _).le
    · have hM2 : (C * (L_g : ℝ)) ^ (1 / α) * ε ^ (-2 / (1 - α)) ≤ T := by
        have := mul_le_mul_of_nonneg_right
          (le_max_right (Ctilde_epoch ^ (2 / (1 - α))) ((C * (L_g : ℝ)) ^ (1 / α)))
          (Real.rpow_pos_of_pos hε (-2 / (1 - α))).le
        exact this.trans hMl
      have hr := Real.rpow_le_rpow (by positivity) hM2 hα0.le
      rw [Real.mul_rpow (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hε.le _),
        ← Real.rpow_mul hpos.le, ← Real.rpow_mul hε.le] at hr
      have hexp1 : 1 / α * α = 1 := one_div_mul_cancel hα0.ne'
      have hexp2 : -2 / (1 - α) * α = -(2 * α / (1 - α)) := by ring
      rw [hexp1, hexp2, Real.rpow_one] at hr
      have hmul := mul_le_mul_of_nonneg_right hr
        (mul_pos (Real.rpow_pos_of_pos hε (2 * α / (1 - α)))
          (Real.rpow_pos_of_pos hT_pos (-α))).le
      have hL : (C * (L_g : ℝ)) * ε ^ (-(2 * α / (1 - α))) *
          (ε ^ (2 * α / (1 - α)) * T ^ (-α)) = C * T ^ (-α) * (L_g : ℝ) := by
        have hε1 : ε ^ (-(2 * α / (1 - α))) * ε ^ (2 * α / (1 - α)) = 1 := by
          rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
        calc (C * (L_g : ℝ)) * ε ^ (-(2 * α / (1 - α))) *
              (ε ^ (2 * α / (1 - α)) * T ^ (-α))
            = (C * T ^ (-α) * (L_g : ℝ)) *
              (ε ^ (-(2 * α / (1 - α))) * ε ^ (2 * α / (1 - α))) := by ring
          _ = C * T ^ (-α) * (L_g : ℝ) := by rw [hε1, mul_one]
      have hR : T ^ α * (ε ^ (2 * α / (1 - α)) * T ^ (-α)) = ε ^ (2 * α / (1 - α)) := by
        have hT1 : T ^ α * T ^ (-α) = 1 := by
          rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero]
        calc T ^ α * (ε ^ (2 * α / (1 - α)) * T ^ (-α))
            = ε ^ (2 * α / (1 - α)) * (T ^ α * T ^ (-α)) := by ring
          _ = ε ^ (2 * α / (1 - α)) := by rw [hT1, mul_one]
      rwa [hL, hR] at hmul
  have hprox_le : ‖A (x j) -
      TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j) (A (x j))‖ ≤
      ε ^ (2 * α / (1 - α)) :=
    (epoch_dyadic_prox_err_le V gradH hρ hwc hlip A x₁ hα0 hC h2ρC hj_lo).trans hprox_bound
  have hμj_pos : 0 < pvsMuNNReal C α j := pvsMuNNReal_pos hC hj1
  have hcoe_j : (pvsMuNNReal C α j : ℝ) = pvsMu C α j := coe_pvsMuNNReal_of_nonneg hC.le j
  have hμj_le_C : pvsMu C α j ≤ C := by
    rw [pvsMu_def]
    have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hα0.le)
    nlinarith
  have hρμj : 0 < 1 - ρ * (pvsMuNNReal C α j : ℝ) := by rw [hcoe_j]; nlinarith
  have hcrit_le : criticalityDist V gradH A ρ g (pvsMuNNReal C α j) (x j) ≤ ε :=
    (criticalityDist_le_norm_starProjection_regGrad
      (pvsSeq_mem V L_h gradH A g C α hx₁ j) gradH A hwc hlip.continuous.lowerSemicontinuous
      hμj_pos hρμj).trans hproj_le
  have hj_bound : (j : ℝ) ≤ max 4 (4 * max (Ctilde_epoch ^ (2 / (1 - α)))
      ((C * (L_g : ℝ)) ^ (1 / α)) * ε ^ (-2 / (1 - α))) := by
    have hj_lt_real : (j : ℝ) < (2 : ℝ) ^ (l + 1) := by exact_mod_cast hj_hi
    have h4M : 4 * M = 4 * max (Ctilde_epoch ^ (2 / (1 - α)))
        ((C * (L_g : ℝ)) ^ (1 / α)) * ε ^ (-2 / (1 - α)) := by
      dsimp only [M]
      ring
    exact hj_lt_real.le.trans (h4M ▸ hpow_le)
  exact ⟨l, hl1, j, hj_lo, hj_hi, ⟨hproj_le, hprox_le⟩, hcrit_le, hprox_le, hj_bound⟩

/-- Big-O complexity corollary of Theorem 4.1 (`pvs_epoch_termination`) over `ε ∈ (0, 1]`. -/
theorem pvs_epoch_complexity_bigO (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {L_h : ℝ} {h : H → ℝ} {gradH : H → H} (hh : TauCeti.HasLipschitzGrad L_h h gradH)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : G → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {L_g : ℝ≥0} (hlip : LipschitzWith L_g g) {A : H →L[ℝ] G} (hA : A ≠ 0)
    {x₁ : H} (hx₁ : x₁ ∈ V) {C α Fstar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 < C) (h2ρC : 2 * ρ * C ≤ 1)
    (hFstar : ∀ k, 1 ≤ k →
      Fstar ≤ regObj h A g (pvsMuNNReal C α k) (pvsSeq V L_h gradH A g C α x₁ k)) :
    let x := pvsSeq V L_h gradH A g C α x₁
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∃ j : ℕ, 2 ≤ j ∧ (j : ℝ) ≤ K₀ * ε ^ (-2 / (1 - α)) ∧
        epochProjStop V L_h gradH A g C α x₁ ε j ∧
        criticalityDist V gradH A ρ g (pvsMuNNReal C α j) (x j) ≤ ε ∧
        ‖A (x j) - TauCeti.proximalMap (fun z ↦ (g z : EReal)) (pvsMuNNReal C α j) (A (x j))‖ ≤
          ε ^ (2 * α / (1 - α)) := by
  intro x
  set Ctilde_epoch : ℝ := Real.sqrt (2 * (1 - α) / ((2 : ℝ) ^ (1 - α) - 1)) *
    Real.sqrt (L_h + C⁻¹ * ‖A‖ ^ 2) *
    Real.sqrt (regObj h A g (pvsMuNNReal C α 1) x₁ - Fstar + C * (L_g : ℝ) ^ 2)
  set K₀ : ℝ := max 4 (4 * max (Ctilde_epoch ^ (2 / (1 - α))) ((C * (L_g : ℝ)) ^ (1 / α)))
  refine ⟨K₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun ε hε ↦ ?_⟩
  obtain ⟨l, hl1, j, hj_lo, _, hstop, hcrit, hprox, hj_le⟩ :=
    pvs_epoch_termination V hh hρ hwc hlip hA hx₁ hα0 hα1 hC h2ρC hFstar hε.1
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα1
  have hε_rpow_ge1 : (1 : ℝ) ≤ ε ^ (-2 / (1 - α)) := by
    have hexp_neg : -2 / (1 - α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) h1α_pos.le
    have h1 := Real.rpow_le_rpow_of_nonpos hε.1 hε.2 hexp_neg
    rwa [Real.one_rpow] at h1
  have hj2 : 2 ≤ j := le_trans (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl1) hj_lo
  have hmax_le : max 4 (4 * max (Ctilde_epoch ^ (2 / (1 - α)))
      ((C * (L_g : ℝ)) ^ (1 / α)) * ε ^ (-2 / (1 - α))) ≤ K₀ * ε ^ (-2 / (1 - α)) := by
    refine max_le ?_ ?_
    · have h4 : (4 : ℝ) ≤ K₀ := le_max_left _ _
      nlinarith
    · have h4m : 4 * max (Ctilde_epoch ^ (2 / (1 - α))) ((C * (L_g : ℝ)) ^ (1 / α)) ≤ K₀ :=
        le_max_right _ _
      have hε_nn : 0 ≤ ε ^ (-2 / (1 - α)) := (Real.rpow_pos_of_pos hε.1 _).le
      exact mul_le_mul_of_nonneg_right h4m hε_nn
  exact ⟨j, hj2, hj_le.trans hmax_le, hstop, hcrit, hprox⟩

end EpochAlgorithmAndTheorem41

end

end Papers.arxiv_2502_00525
