module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelBounds
public import PaperLib.Analysis.HeisenbergHeat.HeatKernelEquation
public import PaperLib.Analysis.HeisenbergHeat.LpSemigroup
public import PaperLib.Analysis.HeisenbergHeat.SchwartzSemigroup

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spatial Regularity and Pointwise Heat Equation for the Heisenberg Semigroup

Establishes $C^2(\mathbf{H}_n)$ spatial smoothness, uniform rapid decay of the Heisenberg heat
kernel and its horizontal derivatives, integrability and continuity of $X_j h_t$, $Y_j h_t$, and
$\Delta_{\mathbf{H}} h_t$, and pointwise time differentiation $\partial_t (S_{\mathbf{H}}(t) v) =
\Delta_{\mathbf{H}} (S_{\mathbf{H}}(t) v)$ for $v \in C_0(\mathbf{H}_n)$ (`arXiv:2507.16411`,
Section 2.2, Propositions 2.1–2.2).

## Main declarations

* `Papers.arxiv_2507_16411.contDiff_heisenbergHeatSemigroup_space`,
  `Papers.arxiv_2507_16411.hasDerivAt_heisenbergHeatSemigroup`.
* `Papers.arxiv_2507_16411.continuous_leftFieldX_of_contDiff`,
  `Papers.arxiv_2507_16411.continuous_leftFieldY_of_contDiff`,
  `Papers.arxiv_2507_16411.continuous_subLaplacian_of_contDiff`,
  `Papers.arxiv_2507_16411.subLaplacian_sub_of_contDiffAt`.
* `Papers.arxiv_2507_16411.integrable_heisenbergHeatKernel`,
  `Papers.arxiv_2507_16411.integrable_leftFieldX_heisenbergHeatKernel`,
  `Papers.arxiv_2507_16411.integrable_leftFieldY_heisenbergHeatKernel`,
  `Papers.arxiv_2507_16411.integrable_subLaplacian_heisenbergHeatKernel`,
  `Papers.arxiv_2507_16411.subLaplacian_heisenbergHeatKernel_inv`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Proposition 2.1 (`\label{Heat}`, lines 305–318): free heat PDE regularity of $S_{\mathbf{H}}(t)v$.
* Proposition 2.2 (`\label{properties}`, lines 320–334): kernel derivative bounds for generator
  commutation.

## Formalization Notes

None (see `HeatSemigroup.lean` and `README.md#formalization-notes` for convolution order).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN

section HeatRegularity

private abbrev ProdSpace (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private instance instSigmaFiniteVolumeHR (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) := haarMeasure_eq_volume ▸ inferInstance

private instance instIsHaarMeasureVolumeHR (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure := haarMeasure_eq_volume ▸ inferInstance

private theorem abs_zeroAtInfty_le_norm_hr {n : ℕ} (g : C₀(HeisenbergGroupN n, ℝ))
    (η : HeisenbergGroupN n) : |g η| ≤ ‖g‖ :=
  (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g)).symm ▸
    by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm g.toBCF η

private noncomputable abbrev vecX {n : ℕ} (j : Fin n) (p : ProdSpace n) : ProdSpace n :=
  (EuclideanSpace.single j 1, 0, -2 * p.2.1 j)

private noncomputable abbrev vecY {n : ℕ} (j : Fin n) (p : ProdSpace n) : ProdSpace n :=
  (0, EuclideanSpace.single j 1, 2 * p.1 j)

private theorem leftFieldX_apply_fderiv {n : ℕ} (j : Fin n) {g : HeisenbergGroupN n → ℝ}
    (hg : ContDiff ℝ 1 (g ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    leftFieldX j g η = fderiv ℝ (g ∘ equivProd.symm) (equivProd η) (vecX j (equivProd η)) := by
  have hd := (hg.contDiffAt (x := equivProd η)).differentiableAt one_ne_zero
  rw [leftFieldX_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
    show vecX j (equivProd η) =
      (EuclideanSpace.single j 1, 0, 0) + (-2 * η.y j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp,
    map_add, map_smul, smul_eq_mul]; ring

private theorem leftFieldY_apply_fderiv {n : ℕ} (j : Fin n) {g : HeisenbergGroupN n → ℝ}
    (hg : ContDiff ℝ 1 (g ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    leftFieldY j g η = fderiv ℝ (g ∘ equivProd.symm) (equivProd η) (vecY j (equivProd η)) := by
  have hd := (hg.contDiffAt (x := equivProd η)).differentiableAt one_ne_zero
  rw [leftFieldY_eq_fderiv j hd, centralDeriv_eq_fderiv hd,
    show vecY j (equivProd η) =
      (0, EuclideanSpace.single j 1, 0) + (2 * η.x j) • ((0, 0, 1) : ProdSpace n) by
        ext <;> simp,
    map_add, map_smul, smul_eq_mul]

private theorem integrable_one_add_koranyiNorm_neg_rpow {n : ℕ} {L : ℝ}
    (hL : (homDimNat n : ℝ) < L) :
    Integrable (fun ξ : HeisenbergGroupN n ↦ (1 + koranyiNorm ξ) ^ (-L)) := by
  have hQ : (0 : ℝ) < (2 * n + 2 : ℝ) := by positivity
  have hQ_eq : (homDimNat n : ℝ) = 2 * n + 2 := by
    change ((2 * n + 2 : ℕ) : ℝ) = 2 * n + 2; push_cast; ring
  have hL' : (2 * n + 2 : ℝ) < L := hQ_eq ▸ hL
  have hdom : Integrable (fun ξ : HeisenbergGroupN n ↦
      (1 + dist (1 : HeisenbergGroupN n) ξ ^ 2) ^ (-L / 2)) volume :=
    integrable_one_add_dist_sq_rpow (isUpperAhlforsRegularWith_volume n) hQ hL' 1
  refine hdom.mono' (((continuous_const.add continuous_koranyiNorm).rpow_const fun ξ ↦
    Or.inl (by change 1 + koranyiNorm ξ ≠ 0; linarith [koranyiNorm_nonneg ξ])).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hk_nn : 0 ≤ koranyiNorm ξ := koranyiNorm_nonneg ξ
  have h1k : 0 < 1 + koranyiNorm ξ := by linarith
  have h1d : 0 < 1 + dist (1 : HeisenbergGroupN n) ξ ^ 2 := by positivity
  have hsq : 1 + dist (1 : HeisenbergGroupN n) ξ ^ 2 ≤ (1 + koranyiNorm ξ) ^ 2 := by
    rw [HeisenbergGroupN.dist_one_left]; nlinarith
  have hz : -L / 2 ≤ 0 := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h1k.le _)]
  calc (1 + koranyiNorm ξ) ^ (-L)
      = ((1 + koranyiNorm ξ) ^ 2) ^ (-L / 2) := by
        rw [← Real.rpow_two (1 + koranyiNorm ξ), ← Real.rpow_mul h1k.le]; ring_nf
    _ ≤ (1 + dist (1 : HeisenbergGroupN n) ξ ^ 2) ^ (-L / 2) :=
        Real.rpow_le_rpow_of_nonpos h1d hsq hz

private theorem koranyiNorm_symm_le_two_one_add_norm {n : ℕ} (q : ProdSpace n) :
    koranyiNorm (equivProd.symm q) ≤ 2 * (1 + ‖q‖) := by
  let η := equivProd.symm q
  have hq : q = (η.x, η.y, η.τ) := rfl
  have hnx : ‖η.x‖ ≤ ‖q‖ := hq ▸ norm_fst_le q
  have hny : ‖η.y‖ ≤ ‖q‖ := hq ▸ (norm_fst_le q.2).trans (norm_snd_le q)
  have hnτ : |η.τ| ≤ ‖q‖ :=
    hq ▸ (Real.norm_eq_abs η.τ ▸ (norm_snd_le q.2).trans (norm_snd_le q))
  have hsq : koranyiNorm η ^ 2 ≤ (2 * (1 + ‖q‖)) ^ 2 := by
    have h1 := koranyiNorm_sq_le_sum η
    have h2 : ‖η.x‖ ^ 2 ≤ ‖q‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg η.x]) hnx
    have h3 : ‖η.y‖ ^ 2 ≤ ‖q‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg η.y]) hny
    nlinarith [norm_nonneg q]
  exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def heatAffL {n : ℕ} (r : ℝ) (ξ : HeisenbergGroupN n) :
    ProdSpace n →L[ℝ] ProdSpace n :=
  ContinuousLinearMap.prod (r • ContinuousLinearMap.fst ℝ _ _)
    (ContinuousLinearMap.prod
      (r • ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      ((r ^ 2) • ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) +
        (2 : ℝ) • ((innerSL ℝ (-ξ.x)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) -
          (innerSL ℝ (-ξ.y)).comp (ContinuousLinearMap.fst ℝ _ _)))))

private theorem heatAffL_apply {n : ℕ} (r : ℝ) (ξ : HeisenbergGroupN n) (v : ProdSpace n) :
    heatAffL r ξ v = (r • v.1, r • v.2.1,
      r ^ 2 * (v.2.2 + 2 * (inner ℝ (-ξ.x) v.2.1 - inner ℝ (-ξ.y) v.1))) := rfl

private theorem norm_heatAffL_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (ξ : HeisenbergGroupN n) :
    ‖heatAffL r ξ‖ ≤ (r + r ^ 2) * (1 + 4 * koranyiNorm ξ) := by
  refine (heatAffL r ξ).opNorm_le_bound (by have := koranyiNorm_nonneg ξ; positivity)
    fun v ↦ ?_
  have hvx : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hvy : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hvτ : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have hr_bd : r ≤ (r + r ^ 2) * (1 + 4 * koranyiNorm ξ) := by
    nlinarith [koranyiNorm_nonneg ξ, sq_nonneg r]
  have h1 : ‖(heatAffL r ξ v).1‖ ≤ (r + r ^ 2) * (1 + 4 * koranyiNorm ξ) * ‖v‖ := by
    rw [heatAffL_apply, norm_smul, Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hvx hr).trans
      (mul_le_mul_of_nonneg_right hr_bd (norm_nonneg v))
  have h2 : ‖(heatAffL r ξ v).2.1‖ ≤ (r + r ^ 2) * (1 + 4 * koranyiNorm ξ) * ‖v‖ := by
    rw [heatAffL_apply, norm_smul, Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hvy hr).trans
      (mul_le_mul_of_nonneg_right hr_bd (norm_nonneg v))
  have h3 : ‖(heatAffL r ξ v).2.2‖ ≤ (r + r ^ 2) * (1 + 4 * koranyiNorm ξ) * ‖v‖ := by
    rw [heatAffL_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr]
    have hix : |inner ℝ (-ξ.x) v.2.1| ≤ koranyiNorm ξ * ‖v‖ := by
      refine (abs_real_inner_le_norm (-ξ.x) v.2.1).trans ?_
      rw [norm_neg]
      exact mul_le_mul (norm_x_le_koranyiNorm ξ) hvy (norm_nonneg _) (koranyiNorm_nonneg ξ)
    have hiy : |inner ℝ (-ξ.y) v.1| ≤ koranyiNorm ξ * ‖v‖ := by
      refine (abs_real_inner_le_norm (-ξ.y) v.1).trans ?_
      rw [norm_neg]
      exact mul_le_mul (norm_y_le_koranyiNorm ξ) hvx (norm_nonneg _) (koranyiNorm_nonneg ξ)
    have hτa : |v.2.2| ≤ ‖v‖ := Real.norm_eq_abs v.2.2 ▸ hvτ
    have hsum : |v.2.2 + 2 * (inner ℝ (-ξ.x) v.2.1 - inner ℝ (-ξ.y) v.1)| ≤
        (1 + 4 * koranyiNorm ξ) * ‖v‖ := by
      have htri1 := abs_add_le v.2.2 (2 * (inner ℝ (-ξ.x) v.2.1 - inner ℝ (-ξ.y) v.1))
      have htri2 := abs_sub (inner ℝ (-ξ.x) v.2.1) (inner ℝ (-ξ.y) v.1)
      rw [abs_mul, abs_two] at htri1
      linarith
    calc r ^ 2 * |v.2.2 + 2 * (inner ℝ (-ξ.x) v.2.1 - inner ℝ (-ξ.y) v.1)|
        ≤ r ^ 2 * ((1 + 4 * koranyiNorm ξ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg r)
      _ ≤ (r + r ^ 2) * (1 + 4 * koranyiNorm ξ) * ‖v‖ := by
          have hk : 0 ≤ 1 + 4 * koranyiNorm ξ := by linarith [koranyiNorm_nonneg ξ]
          nlinarith [norm_nonneg v]
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le h1 (max_le h2 h3)

private theorem hasFDerivAt_heatAff {n : ℕ} (r : ℝ) (ξ : HeisenbergGroupN n) (p : ProdSpace n) :
    HasFDerivAt (fun q : ProdSpace n ↦ equivProd (dilation r (ξ⁻¹ * equivProd.symm q)))
      (heatAffL r ξ) p := by
  have heq : (fun q : ProdSpace n ↦ equivProd (dilation r (ξ⁻¹ * equivProd.symm q))) =
      fun q ↦ heatAffL r ξ q + equivProd (dilation r ξ⁻¹) := by
    ext q
    · simp [heatAffL_apply, equivProd_apply, dilation_x, mul_x, inv_x, smul_add]; ring_nf
    · simp [heatAffL_apply, equivProd_apply, dilation_y, mul_y, inv_y, smul_add]; ring_nf
    · simp only [heatAffL_apply, equivProd_apply, dilation_τ, mul_τ, inv_τ, inv_x, inv_y,
        equivProd_symm_apply, Prod.snd_add, real_inner_comm q.1 (-ξ.y)]
      ring
  rw [heq]
  exact (heatAffL r ξ).hasFDerivAt.add_const _

private theorem heisenbergHeatKernel_dilation_eq {n : ℕ} (_hn : 1 ≤ n)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n (r ^ 2 * t) (dilation r η) =
      r ^ (-homDim n) * heisenbergHeatKernel n t η := by
  have hs := HeisenbergGroupN.heisenbergHeatKernel_scaling n ht hr η
  have hrp : r ^ (-homDim n) * r ^ (2 * n + 2) = 1 := by
    rw [homDim_def, ← Real.rpow_natCast r (2 * n + 2), ← Real.rpow_add hr]; push_cast; simp
  calc heisenbergHeatKernel n (r ^ 2 * t) (dilation r η)
      = r ^ (-homDim n) *
          (r ^ (2 * n + 2) * heisenbergHeatKernel n (r ^ 2 * t) (dilation r η)) := by
        rw [← mul_assoc, hrp, one_mul]
    _ = r ^ (-homDim n) * heisenbergHeatKernel n t η := by rw [← hs]

private theorem heisenbergHeatKernel_eq_schwartz_dilation {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η =
      t ^ (-(n + 1 : ℤ)) * heisenbergHeatSchwartz hn
        (equivProd (dilation (t ^ (-(1 / 2 : ℝ))) η)) := by
  have hrt : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
  have hsq : (t ^ (-(1 / 2 : ℝ))) ^ 2 * t = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
      Real.rpow_neg_one, inv_mul_cancel₀ ht.ne']
  have hdil := heisenbergHeatKernel_dilation_eq hn hrt ht η
  rw [hsq] at hdil
  have hpow : t ^ (-(n + 1 : ℤ)) = (t ^ (-(1 / 2 : ℝ))) ^ (homDim n) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul ht.le, homDim_def]
    push_cast; congr 1; ring
  rw [heisenbergHeatSchwartz_apply, equivProd.symm_apply_apply, hpow, hdil, ← mul_assoc,
    ← Real.rpow_add hrt, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem heisenbergHeatSchwartz_decay_bound {n : ℕ} (hn : 1 ≤ n) (k m : ℕ) :
    ∃ C > 0, ∀ q : ProdSpace n,
      ‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖ ≤
        C * (1 + ‖q‖) ^ (-(k : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := (heisenbergHeatSchwartz hn).decay' 0 m
  obtain ⟨Ck, hCk⟩ := (heisenbergHeatSchwartz hn).decay' k m
  refine ⟨2 ^ k * (max C₀ 0 + max Ck 0 + 1), by positivity, fun q ↦ ?_⟩
  have h1q : 0 < 1 + ‖q‖ := by linarith [norm_nonneg q]
  have h0' : ‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖ ≤ max C₀ 0 := by
    have := hC₀ q; simp only [pow_zero, one_mul] at this; exact this.trans (le_max_left _ _)
  have hk' : ‖q‖ ^ k *
      ‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖ ≤ max Ck 0 :=
    (hCk q).trans (le_max_left _ _)
  have hpow : (1 + ‖q‖) ^ k ≤ 2 ^ k * (1 + ‖q‖ ^ k) := by
    rcases le_total 1 ‖q‖ with hle | hlt
    · calc (1 + ‖q‖) ^ k ≤ (2 * ‖q‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * ‖q‖ ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (1 + ‖q‖ ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · calc (1 + ‖q‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ 2 ^ k * (1 + ‖q‖ ^ k) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg q) k])
  have hprod : (1 + ‖q‖) ^ (k : ℝ) *
      ‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖ ≤
      2 ^ k * (max C₀ 0 + max Ck 0 + 1) := by
    rw [Real.rpow_natCast]
    calc (1 + ‖q‖) ^ k * ‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖
        ≤ (2 ^ k * (1 + ‖q‖ ^ k)) *
            ‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ k * (‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖ +
            ‖q‖ ^ k * ‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖) := by
          ring
      _ ≤ 2 ^ k * (max C₀ 0 + max Ck 0 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.rpow_neg h1q.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1q _)]
  linarith [mul_comm ((1 + ‖q‖) ^ (k : ℝ))
    ‖iteratedFDeriv ℝ m (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖]

private theorem one_add_koranyiNorm_le_mul_aff {n : ℕ} {r₀ r R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    {p₀ p : ProdSpace n} (hp : p ∈ ball p₀ R) (ξ : HeisenbergGroupN n) :
    1 + koranyiNorm ξ ≤
      (1 + 2 * (1 + ‖p₀‖ + max R 0) + 2 * r₀⁻¹) *
        (1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖) := by
  let w := ξ⁻¹ * equivProd.symm p
  let q := equivProd (dilation r w)
  have hp_norm : ‖p‖ ≤ ‖p₀‖ + max R 0 := by
    have := mem_ball.mp hp; rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le p p₀, le_max_left R 0]
  have hw : koranyiNorm w ≤ 2 * r₀⁻¹ * (1 + ‖q‖) := by
    have hr_pos : 0 < r := hr₀.trans_le hr
    have hqd := koranyiNorm_symm_le_two_one_add_norm q
    simp only [q, equivProd.symm_apply_apply, koranyiNorm_dilation, abs_of_pos hr_pos] at hqd
    have hdiv : koranyiNorm w ≤ 2 * r⁻¹ * (1 + ‖q‖) := by
      calc koranyiNorm w = r⁻¹ * (r * koranyiNorm w) := (inv_mul_cancel_left₀ hr_pos.ne' _).symm
        _ ≤ r⁻¹ * (2 * (1 + ‖q‖)) := mul_le_mul_of_nonneg_left hqd (inv_pos.mpr hr_pos).le
        _ = 2 * r⁻¹ * (1 + ‖q‖) := by ring
    exact hdiv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inv_anti₀ hr₀ hr) zero_le_two) (by positivity))
  have hξ_tri : koranyiNorm ξ ≤ koranyiNorm w + koranyiNorm (equivProd.symm p) := by
    have h1 := koranyiNorm_mul_le w (equivProd.symm p)⁻¹
    simpa [w, mul_inv_cancel_right, koranyiNorm_inv] using h1
  have hp_k : koranyiNorm (equivProd.symm p) ≤ 2 * (1 + ‖p₀‖ + max R 0) :=
    (koranyiNorm_symm_le_two_one_add_norm p).trans (by linarith)
  have h1q : 1 ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
  calc 1 + koranyiNorm ξ ≤ (1 + 2 * (1 + ‖p₀‖ + max R 0)) * 1 + 2 * r₀⁻¹ * (1 + ‖q‖) := by
        linarith
    _ ≤ (1 + 2 * (1 + ‖p₀‖ + max R 0)) * (1 + ‖q‖) + 2 * r₀⁻¹ * (1 + ‖q‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1q (by positivity)) le_rfl
    _ = (1 + 2 * (1 + ‖p₀‖ + max R 0) + 2 * r₀⁻¹) * (1 + ‖q‖) := by ring

private theorem one_add_norm_aff_rpow_le {n : ℕ} {r₀ r R : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    {p₀ p : ProdSpace n} (hp : p ∈ ball p₀ R) (ξ : HeisenbergGroupN n) (k : ℕ) :
    (1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖) ^ (-(k : ℝ)) ≤
      (1 + 2 * (1 + ‖p₀‖ + max R 0) + 2 * r₀⁻¹) ^ k * (1 + koranyiNorm ξ) ^ (-(k : ℝ)) := by
  let M : ℝ := 1 + 2 * (1 + ‖p₀‖ + max R 0) + 2 * r₀⁻¹
  have hM : 1 ≤ M := by
    have := norm_nonneg p₀; have := le_max_right R 0; have := inv_pos.mpr hr₀
    dsimp [M]; linarith
  have h1ξ : 0 < 1 + koranyiNorm ξ := by linarith [koranyiNorm_nonneg ξ]
  have h1q : 0 < 1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖ := by
    linarith [norm_nonneg (equivProd (dilation r (ξ⁻¹ * equivProd.symm p)))]
  have hle := one_add_koranyiNorm_le_mul_aff hr₀ hr hp ξ
  have hpow_k : (1 + koranyiNorm ξ) ^ (k : ℝ) ≤
      M ^ k * (1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖) ^ (k : ℝ) := by
    calc (1 + koranyiNorm ξ) ^ (k : ℝ)
        ≤ (M * (1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖)) ^ (k : ℝ) :=
          Real.rpow_le_rpow h1ξ.le hle (Nat.cast_nonneg k)
      _ = M ^ (k : ℝ) * (1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖) ^ (k : ℝ) :=
          Real.mul_rpow (by positivity) h1q.le
      _ = M ^ k * (1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖) ^ (k : ℝ) := by
          rw [Real.rpow_natCast]
  rw [Real.rpow_neg h1q.le, Real.rpow_neg h1ξ.le]
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos h1ξ (k : ℝ)) hpow_k
  calc ((1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖) ^ (k : ℝ))⁻¹
      = M ^ k * (M ^ k * (1 + ‖equivProd (dilation r (ξ⁻¹ * equivProd.symm p))‖) ^ (k : ℝ))⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k (by positivity)), one_mul]
    _ ≤ M ^ k * ((1 + koranyiNorm ξ) ^ (k : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

private noncomputable def eval2CLM {n : ℕ} (u v : ProdSpace n) :
    (ProdSpace n →L[ℝ] ProdSpace n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (ProdSpace n →L[ℝ] ℝ) u)

private noncomputable def subLaplacianCLM {n : ℕ} (η : HeisenbergGroupN n) :
    (ProdSpace n →L[ℝ] ProdSpace n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (∑ j : Fin n, (eval2CLM (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
      eval2CLM (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) +
    (4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)) • eval2CLM (0, 0, 1) (0, 0, 1) +
    (4 : ℝ) • ∑ j : Fin n,
      (η.x j • eval2CLM (0, EuclideanSpace.single j 1, 0) (0, 0, 1) +
        (-η.y j) • eval2CLM (EuclideanSpace.single j 1, 0, 0) (0, 0, 1))

private theorem continuous_subLaplacianCLM (n : ℕ) :
    Continuous (subLaplacianCLM (n := n)) := by
  let u1 : ∀ j : Fin n, ProdSpace n := fun j ↦ (EuclideanSpace.single j 1, 0, 0)
  let u2 : ∀ j : Fin n, ProdSpace n := fun j ↦ (0, EuclideanSpace.single j 1, 0)
  let u3 : ProdSpace n := (0, 0, 1)
  have hwx : Continuous (fun w : HeisenbergGroupN n ↦ w.x) :=
    continuous_fst.comp homeomorphProd.continuous
  have hwy : Continuous (fun w : HeisenbergGroupN n ↦ w.y) :=
    continuous_fst.comp (continuous_snd.comp homeomorphProd.continuous)
  have hc1 : Continuous (fun _ : HeisenbergGroupN n ↦
      ∑ j : Fin n, (eval2CLM (u1 j) (u1 j) + eval2CLM (u2 j) (u2 j))) := continuous_const
  have hc2 : Continuous (fun w : HeisenbergGroupN n ↦
      (4 * (‖w.x‖ ^ 2 + ‖w.y‖ ^ 2)) • eval2CLM u3 u3) :=
    ((continuous_const.mul ((hwx.norm.pow 2).add (hwy.norm.pow 2))).smul continuous_const)
  have hc3 : Continuous (fun w : HeisenbergGroupN n ↦
      (4 : ℝ) • ∑ j : Fin n, (w.x j • eval2CLM (u2 j) u3 + (-w.y j) • eval2CLM (u1 j) u3)) := by
    have hc3_sum : Continuous (fun w : HeisenbergGroupN n ↦
        ∑ j ∈ (Finset.univ : Finset (Fin n)),
          (w.x j • eval2CLM (u2 j) u3 + (-w.y j) • eval2CLM (u1 j) u3)) := by
      generalize (Finset.univ : Finset (Fin n)) = S
      refine Finset.induction_on S continuous_const fun j s hj ih ↦ ?_
      simp_rw [Finset.sum_insert hj]
      exact ((((EuclideanSpace.proj j).continuous.comp hwx).smul continuous_const).add
        ((((EuclideanSpace.proj j).continuous.comp hwy).neg).smul continuous_const)).add ih
    exact (continuous_const : Continuous (fun _ : HeisenbergGroupN n ↦ (4 : ℝ))).smul hc3_sum
  exact (hc1.add hc2).add hc3

private theorem subLaplacian_eq_clm {n : ℕ} {f : HeisenbergGroupN n → ℝ} {η : HeisenbergGroupN n}
    (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η)) :
    subLaplacian f η =
      subLaplacianCLM η (fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd η)) := by
  rw [subLaplacian_eq_fderiv hf]
  simp only [subLaplacianCLM, eval2CLM, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, neg_mul,
    ← sub_eq_add_neg]

/-- Continuity of $X_j f$ for $f \in C^1(\mathbf{H}_n)$. -/
theorem continuous_leftFieldX_of_contDiff {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ equivProd.symm)) : Continuous (leftFieldX j f) := by
  rw [show leftFieldX j f = fun w ↦ fderiv ℝ (f ∘ equivProd.symm) (equivProd w)
      (vecX j (equivProd w)) from funext fun w ↦ leftFieldX_apply_fderiv j hf w]
  have hvec : Continuous (fun w : HeisenbergGroupN n ↦ vecX j (equivProd w)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.mul
      ((EuclideanSpace.proj j).continuous.comp
        (continuous_fst.comp (continuous_snd.comp homeomorphProd.continuous)))))
  exact ((hf.fderiv_right (m := 0) (by norm_num)).continuous.comp
    homeomorphProd.continuous).clm_apply hvec

/-- Continuity of $Y_j f$ for $f \in C^1(\mathbf{H}_n)$. -/
theorem continuous_leftFieldY_of_contDiff {n : ℕ} (j : Fin n) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ equivProd.symm)) : Continuous (leftFieldY j f) := by
  rw [show leftFieldY j f = fun w ↦ fderiv ℝ (f ∘ equivProd.symm) (equivProd w)
      (vecY j (equivProd w)) from funext fun w ↦ leftFieldY_apply_fderiv j hf w]
  have hvec : Continuous (fun w : HeisenbergGroupN n ↦ vecY j (equivProd w)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.mul
      ((EuclideanSpace.proj j).continuous.comp (continuous_fst.comp homeomorphProd.continuous))))
  exact ((hf.fderiv_right (m := 0) (by norm_num)).continuous.comp
    homeomorphProd.continuous).clm_apply hvec

/-- Continuity of $\Delta_{\mathbf{H}} f$ for $f \in C^2(\mathbf{H}_n)$. -/
theorem continuous_subLaplacian_of_contDiff {n : ℕ} {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) : Continuous (subLaplacian f) := by
  rw [show subLaplacian f = fun w ↦ subLaplacianCLM w
      (fderiv ℝ (fderiv ℝ (f ∘ equivProd.symm)) (equivProd w)) from
    funext fun w ↦ subLaplacian_eq_clm hf.contDiffAt]
  exact (continuous_subLaplacianCLM n).clm_apply
    (((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous.comp
      homeomorphProd.continuous)

/-- Linearity $\Delta_{\mathbf{H}}(f - g)(\eta) = \Delta_{\mathbf{H}} f(\eta) -
\Delta_{\mathbf{H}} g(\eta)$ at a point where $f, g$ are $C^2$. -/
theorem subLaplacian_sub_of_contDiffAt {n : ℕ} {f g : HeisenbergGroupN n → ℝ}
    {η : HeisenbergGroupN n} (hf : ContDiffAt ℝ 2 (f ∘ equivProd.symm) (equivProd η))
    (hg : ContDiffAt ℝ 2 (g ∘ equivProd.symm) (equivProd η)) :
    subLaplacian (fun ξ ↦ f ξ - g ξ) η = subLaplacian f η - subLaplacian g η := by
  rw [subLaplacian_eq_clm (hf.sub hg), subLaplacian_eq_clm hf, subLaplacian_eq_clm hg, ← map_sub]
  congr 1
  have h1 : fderiv ℝ ((fun ξ ↦ f ξ - g ξ) ∘ equivProd.symm) =ᶠ[𝓝 (equivProd η)]
      fun p ↦ fderiv ℝ (f ∘ equivProd.symm) p - fderiv ℝ (g ∘ equivProd.symm) p := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with p ⟨hfp, hgp⟩
    exact fderiv_sub (hfp.differentiableAt (by norm_num)) (hgp.differentiableAt (by norm_num))
  rw [h1.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
    ((hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero)

private theorem norm_eval2CLM_le {n : ℕ} (u v : ProdSpace n) :
    ‖eval2CLM (n := n) u v‖ ≤ ‖u‖ * ‖v‖ :=
  (eval2CLM u v).opNorm_le_bound (by positivity) fun L ↦ by
    simp only [eval2CLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    calc |L u v| ≤ ‖L u‖ * ‖v‖ := Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _)
      _ = ‖u‖ * ‖v‖ * ‖L‖ := by ring

private theorem norm_subLaplacianCLM_le (n : ℕ) (w : HeisenbergGroupN n) :
    ‖subLaplacianCLM w‖ ≤ (10 * (n : ℝ) + 8) * (1 + ‖equivProd w‖) ^ 2 := by
  let q := equivProd w
  have hwx : ‖w.x‖ ≤ ‖q‖ := norm_fst_le q
  have hwy : ‖w.y‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
  have he1 : ∀ j : Fin n, ‖((EuclideanSpace.single j (1 : ℝ), 0, 0) : ProdSpace n)‖ ≤ 1 := by
    intro j; rw [Prod.norm_def, Prod.norm_def, PiLp.norm_single]; simp
  have he2 : ∀ j : Fin n, ‖((0, EuclideanSpace.single j (1 : ℝ), 0) : ProdSpace n)‖ ≤ 1 := by
    intro j; rw [Prod.norm_def, Prod.norm_def, PiLp.norm_single]; simp
  have he3 : ‖((0, 0, (1 : ℝ)) : ProdSpace n)‖ ≤ 1 := by rw [Prod.norm_def, Prod.norm_def]; simp
  have hsum1 : ‖∑ j : Fin n,
      (eval2CLM (EuclideanSpace.single j (1 : ℝ), 0, 0) (EuclideanSpace.single j 1, 0, 0) +
        eval2CLM (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))‖ ≤
      2 * (n : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ (Finset.univ : Finset (Fin n)),
          ‖eval2CLM (EuclideanSpace.single j (1 : ℝ), 0, 0) (EuclideanSpace.single j 1, 0, 0) +
            eval2CLM (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0)‖
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)), (2 : ℝ) := Finset.sum_le_sum fun j _ ↦
          (norm_add_le _ _).trans (by
            have a1 := (norm_eval2CLM_le _ _).trans
              ((mul_le_mul (he1 j) (he1 j) (by positivity) zero_le_one).trans_eq (one_mul 1))
            have a2 := (norm_eval2CLM_le _ _).trans
              ((mul_le_mul (he2 j) (he2 j) (by positivity) zero_le_one).trans_eq (one_mul 1))
            linarith)
      _ = 2 * (n : ℝ) := by simp [mul_comm]
  have hsum2 : ‖(4 * (‖w.x‖ ^ 2 + ‖w.y‖ ^ 2)) •
      eval2CLM (n := n) (0, 0, 1) (0, 0, 1)‖ ≤ 8 * (1 + ‖q‖) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have he33 : ‖eval2CLM (n := n) (0, 0, 1) (0, 0, 1)‖ ≤ 1 :=
      (norm_eval2CLM_le _ _).trans
        ((mul_le_mul he3 he3 (by positivity) zero_le_one).trans_eq (one_mul 1))
    calc 4 * (‖w.x‖ ^ 2 + ‖w.y‖ ^ 2) * ‖eval2CLM (n := n) (0, 0, 1) (0, 0, 1)‖
        ≤ 4 * (‖q‖ ^ 2 + ‖q‖ ^ 2) * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left (add_le_add (sq_le_sq' (by linarith [norm_nonneg w.x]) hwx)
            (sq_le_sq' (by linarith [norm_nonneg w.y]) hwy)) (by norm_num))
          he33 (norm_nonneg _) (by positivity)
      _ ≤ 8 * (1 + ‖q‖) ^ 2 := by nlinarith [norm_nonneg q]
  have hsum3 : ‖(4 : ℝ) • ∑ j : Fin n,
      (w.x j • eval2CLM (0, EuclideanSpace.single j (1 : ℝ), 0) (0, 0, 1) +
        (-w.y j) • eval2CLM (EuclideanSpace.single j 1, 0, 0) (0, 0, 1))‖ ≤
      8 * (n : ℝ) * (1 + ‖q‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ‖w.x j • eval2CLM (0, EuclideanSpace.single j (1 : ℝ), 0) (0, 0, 1) +
          (-w.y j) • eval2CLM (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)‖ ≤
          2 * (1 + ‖q‖) := fun j _ ↦ by
      have hx_le : |w.x j| ≤ ‖q‖ := (PiLp.norm_apply_le w.x j).trans hwx
      have hy_le : |w.y j| ≤ ‖q‖ := (PiLp.norm_apply_le w.y j).trans hwy
      have a1 : ‖w.x j • eval2CLM (0, EuclideanSpace.single j (1 : ℝ), 0) (0, 0, 1)‖ ≤ ‖q‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) ((norm_eval2CLM_le _ _).trans
          ((mul_le_mul (he2 j) he3 (by positivity) zero_le_one).trans_eq (one_mul 1))) |>.trans
            hx_le
      have a2 : ‖(-w.y j) • eval2CLM (EuclideanSpace.single j (1 : ℝ), 0, 0) (0, 0, 1)‖ ≤ ‖q‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) ((norm_eval2CLM_le _ _).trans
          ((mul_le_mul (he1 j) he3 (by positivity) zero_le_one).trans_eq (one_mul 1))) |>.trans
            hy_le
      exact (norm_add_le _ _).trans (by linarith [norm_nonneg q])
    calc 4 * ∑ j ∈ (Finset.univ : Finset (Fin n)), _
        ≤ 4 * ∑ _j ∈ (Finset.univ : Finset (Fin n)), (2 * (1 + ‖q‖)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
      _ = 8 * (n : ℝ) * (1 + ‖q‖) := by simp; ring
  have h1q : 1 ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hsum3).trans ?_)
  calc ‖∑ j : Fin n, _‖ + ‖(4 * (‖w.x‖ ^ 2 + ‖w.y‖ ^ 2)) • _‖ + _
      ≤ 2 * (n : ℝ) * 1 + 8 * (1 + ‖q‖) ^ 2 + 8 * (n : ℝ) * (1 + ‖q‖) * 1 := by linarith
    _ ≤ 2 * (n : ℝ) * (1 + ‖q‖) ^ 2 + 8 * (1 + ‖q‖) ^ 2 +
          8 * (n : ℝ) * (1 + ‖q‖) * (1 + ‖q‖) := by gcongr; exact one_le_pow₀ h1q
    _ = (10 * (n : ℝ) + 8) * (1 + ‖q‖) ^ 2 := by ring

private theorem norm_fderiv_heisenbergHeatSchwartz_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ C > 0, ∀ q : ProdSpace n,
      ‖fderiv ℝ (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖ ≤
        C * (1 + ‖q‖) ^ (-(k : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := heisenbergHeatSchwartz_decay_bound hn k 1
  exact ⟨C, hC, fun q ↦ by simpa only [norm_iteratedFDeriv_one] using hbd q⟩

private theorem norm_fderiv2_heisenbergHeatSchwartz_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ C > 0, ∀ q : ProdSpace n,
      ‖fderiv ℝ (fderiv ℝ (heisenbergHeatSchwartz hn : ProdSpace n → ℝ)) q‖ ≤
        C * (1 + ‖q‖) ^ (-(k : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := heisenbergHeatSchwartz_decay_bound hn k 2
  refine ⟨C, hC, fun q ↦ ?_⟩
  have heq : ‖fderiv ℝ (fderiv ℝ (heisenbergHeatSchwartz hn : ProdSpace n → ℝ)) q‖ =
      ‖iteratedFDeriv ℝ 2 (heisenbergHeatSchwartz hn : ProdSpace n → ℝ) q‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact heq ▸ hbd q

private theorem rpow_mul_neg_rpow_le {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    x ^ (a : ℝ) * x ^ (-(b : ℝ)) ≤ x ^ (-((b - a : ℕ) : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [← Real.rpow_add hx0, show (a : ℝ) + -(b : ℝ) = -((b - a : ℕ) : ℝ) by
    rw [Nat.cast_sub hab]; ring]

private noncomputable def convAff {n : ℕ} (r : ℝ) (p : ProdSpace n) (ξ : HeisenbergGroupN n) :
    ProdSpace n :=
  equivProd (dilation r (ξ⁻¹ * equivProd.symm p))

private noncomputable def convCompAff {n : ℕ} (r : ℝ) (ξ : HeisenbergGroupN n) :
    (ProdSpace n →L[ℝ] ℝ) →L[ℝ] (ProdSpace n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (ProdSpace n) (ProdSpace n) ℝ).flip (heatAffL r ξ)

private noncomputable def convH0 {n : ℕ} (r ct : ℝ) (h₁ : ProdSpace n → ℝ)
    (p : ProdSpace n) (ξ : HeisenbergGroupN n) : ℝ :=
  ct * h₁ (convAff r p ξ)

private noncomputable def convH1 {n : ℕ} (r ct : ℝ) (h₁ : ProdSpace n → ℝ)
    (p : ProdSpace n) (ξ : HeisenbergGroupN n) : ProdSpace n →L[ℝ] ℝ :=
  ct • ((fderiv ℝ h₁ (convAff r p ξ)).comp (heatAffL r ξ))

private noncomputable def convH2 {n : ℕ} (r ct : ℝ) (h₁ : ProdSpace n → ℝ)
    (p : ProdSpace n) (ξ : HeisenbergGroupN n) : ProdSpace n →L[ℝ] ProdSpace n →L[ℝ] ℝ :=
  ct • ((convCompAff r ξ).comp ((fderiv ℝ (fderiv ℝ h₁) (convAff r p ξ)).comp (heatAffL r ξ)))

private noncomputable def convG0 {n : ℕ} (r ct : ℝ) (h₁ : ProdSpace n → ℝ)
    (v : C₀(HeisenbergGroupN n, ℝ)) (p : ProdSpace n) : ℝ :=
  ∫ ξ : HeisenbergGroupN n, v ξ • convH0 r ct h₁ p ξ

private noncomputable def convG1 {n : ℕ} (r ct : ℝ) (h₁ : ProdSpace n → ℝ)
    (v : C₀(HeisenbergGroupN n, ℝ)) (p : ProdSpace n) : ProdSpace n →L[ℝ] ℝ :=
  ∫ ξ : HeisenbergGroupN n, v ξ • convH1 r ct h₁ p ξ

private noncomputable def convG2 {n : ℕ} (r ct : ℝ) (h₁ : ProdSpace n → ℝ)
    (v : C₀(HeisenbergGroupN n, ℝ)) (p : ProdSpace n) :
    ProdSpace n →L[ℝ] ProdSpace n →L[ℝ] ℝ :=
  ∫ ξ : HeisenbergGroupN n, v ξ • convH2 r ct h₁ p ξ

private theorem convH_bounds {n : ℕ} {r ct : ℝ} (hr : 0 < r) (hct : 0 < ct)
    (v : C₀(HeisenbergGroupN n, ℝ))
    (h₁ : ProdSpace n → ℝ) {C₀ C₁ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hbd₀ : ∀ q : ProdSpace n,
      ‖iteratedFDeriv ℝ 0 h₁ q‖ ≤ C₀ * (1 + ‖q‖) ^ (-((2 * n + 4 : ℕ) : ℝ)))
    (hbd₁ : ∀ q : ProdSpace n, ‖fderiv ℝ h₁ q‖ ≤ C₁ * (1 + ‖q‖) ^ (-((2 * n + 5 : ℕ) : ℝ)))
    (hbd₂ : ∀ q : ProdSpace n,
      ‖fderiv ℝ (fderiv ℝ h₁) q‖ ≤ C₂ * (1 + ‖q‖) ^ (-((2 * n + 6 : ℕ) : ℝ)))
    (p₀ : ProdSpace n) :
    (∃ B₀ : ℝ, ∀ p ∈ ball p₀ 1, ∀ ξ : HeisenbergGroupN n,
      ‖v ξ • convH0 r ct h₁ p ξ‖ ≤ B₀ * (1 + koranyiNorm ξ) ^ (-((2 * n + 4 : ℕ) : ℝ))) ∧
    (∃ B₁ : ℝ, ∀ p ∈ ball p₀ 1, ∀ ξ : HeisenbergGroupN n,
      ‖v ξ • convH1 r ct h₁ p ξ‖ ≤ B₁ * (1 + koranyiNorm ξ) ^ (-((2 * n + 4 : ℕ) : ℝ))) ∧
    (∃ B₂ : ℝ, ∀ p ∈ ball p₀ 1, ∀ ξ : HeisenbergGroupN n,
      ‖v ξ • convH2 r ct h₁ p ξ‖ ≤ B₂ * (1 + koranyiNorm ξ) ^ (-((2 * n + 4 : ℕ) : ℝ))) := by
  let L_int : ℝ := ((2 * n + 4 : ℕ) : ℝ)
  let M : ℝ := 1 + 2 * (1 + ‖p₀‖ + max (1 : ℝ) 0) + 2 * r⁻¹
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨‖v‖ * ct * C₀ * M ^ (2 * n + 4), fun p hp ξ ↦ ?_⟩
    change ‖v ξ • (ct * h₁ (convAff r p ξ))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hct]
    have h0 : |h₁ (convAff r p ξ)| ≤ C₀ * (1 + ‖convAff r p ξ‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
      have hbd := hbd₀ (convAff r p ξ)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hbd
    have haff : (1 + ‖convAff r p ξ‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) ≤
        M ^ (2 * n + 4) * (1 + koranyiNorm ξ) ^ (-L_int) :=
      one_add_norm_aff_rpow_le hr le_rfl hp ξ (2 * n + 4)
    have hC0 : |v ξ| * (ct * |h₁ (convAff r p ξ)|) ≤
        ‖v‖ * (ct * (C₀ * (M ^ (2 * n + 4) * (1 + koranyiNorm ξ) ^ (-L_int)))) := by
      gcongr
      · exact abs_zeroAtInfty_le_norm_hr v ξ
      · exact h0.trans (mul_le_mul_of_nonneg_left haff hC₀.le)
    exact hC0.trans_eq (by ring)
  · refine ⟨‖v‖ * ct * C₁ * M ^ (2 * n + 5) * (r + r ^ 2) * 4, fun p hp ξ ↦ ?_⟩
    change ‖v ξ • (ct • ((fderiv ℝ h₁ (convAff r p ξ)).comp (heatAffL r ξ)))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hct.le]
    have hL1 := (fderiv ℝ h₁ (convAff r p ξ)).opNorm_comp_le (heatAffL r ξ)
    have hbd_f1 := hbd₁ (convAff r p ξ)
    have haff : (1 + ‖convAff r p ξ‖) ^ (-((2 * n + 5 : ℕ) : ℝ)) ≤
        M ^ (2 * n + 5) * (1 + koranyiNorm ξ) ^ (-((2 * n + 5 : ℕ) : ℝ)) :=
      one_add_norm_aff_rpow_le hr le_rfl hp ξ (2 * n + 5)
    have hnaff := norm_heatAffL_le hr.le ξ
    have h1ξ : 1 ≤ 1 + koranyiNorm ξ := by linarith [koranyiNorm_nonneg ξ]
    have h4ξ : 1 + 4 * koranyiNorm ξ ≤ 4 * (1 + koranyiNorm ξ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; linarith
    have h4k_nn : 0 ≤ (r + r ^ 2) * (1 + 4 * koranyiNorm ξ) := by
      have := koranyiNorm_nonneg ξ; positivity
    have hprod_ξ : (1 + 4 * koranyiNorm ξ) * (1 + koranyiNorm ξ) ^ (-((2 * n + 5 : ℕ) : ℝ)) ≤
        4 * (1 + koranyiNorm ξ) ^ (-L_int) := by
      calc (1 + 4 * koranyiNorm ξ) * (1 + koranyiNorm ξ) ^ (-((2 * n + 5 : ℕ) : ℝ))
          ≤ (4 * (1 + koranyiNorm ξ) ^ (1 : ℝ)) *
              (1 + koranyiNorm ξ) ^ (-((2 * n + 5 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h4ξ (Real.rpow_nonneg (by linarith) _)
        _ = 4 * ((1 + koranyiNorm ξ) ^ ((1 : ℕ) : ℝ) *
              (1 + koranyiNorm ξ) ^ (-((2 * n + 5 : ℕ) : ℝ))) := by norm_num; ring
        _ ≤ 4 * (1 + koranyiNorm ξ) ^ (-L_int) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (rpow_mul_neg_rpow_le h1ξ (by omega : 1 ≤ 2 * n + 5)).trans_eq
              (by congr 2)
    calc |v ξ| * (ct * ‖(fderiv ℝ h₁ (convAff r p ξ)).comp (heatAffL r ξ)‖)
        ≤ ‖v‖ * (ct * ((C₁ * (1 + ‖convAff r p ξ‖) ^ (-((2 * n + 5 : ℕ) : ℝ))) *
            ((r + r ^ 2) * (1 + 4 * koranyiNorm ξ)))) := by
          gcongr
          · exact abs_zeroAtInfty_le_norm_hr v ξ
          · exact hL1.trans (mul_le_mul hbd_f1 hnaff (norm_nonneg _) (by positivity))
      _ ≤ ‖v‖ * (ct * ((C₁ * (M ^ (2 * n + 5) *
              (1 + koranyiNorm ξ) ^ (-((2 * n + 5 : ℕ) : ℝ)))) *
            ((r + r ^ 2) * (1 + 4 * koranyiNorm ξ)))) := by gcongr
      _ = ‖v‖ * ct * C₁ * M ^ (2 * n + 5) * (r + r ^ 2) *
            ((1 + 4 * koranyiNorm ξ) * (1 + koranyiNorm ξ) ^ (-((2 * n + 5 : ℕ) : ℝ))) := by ring
      _ ≤ ‖v‖ * ct * C₁ * M ^ (2 * n + 5) * (r + r ^ 2) *
            (4 * (1 + koranyiNorm ξ) ^ (-L_int)) := mul_le_mul_of_nonneg_left hprod_ξ
          (by positivity)
      _ = (‖v‖ * ct * C₁ * M ^ (2 * n + 5) * (r + r ^ 2) * 4) *
            (1 + koranyiNorm ξ) ^ (-L_int) := by ring
  · refine ⟨‖v‖ * ct * C₂ * M ^ (2 * n + 6) * (r + r ^ 2) ^ 2 * 16, fun p hp ξ ↦ ?_⟩
    change ‖v ξ • (ct • ((convCompAff r ξ).comp
      ((fderiv ℝ (fderiv ℝ h₁) (convAff r p ξ)).comp (heatAffL r ξ))))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hct.le]
    have hcomp_n : ‖convCompAff r ξ‖ ≤ ‖heatAffL r ξ‖ := by
      refine (convCompAff r ξ).opNorm_le_bound (norm_nonneg _) fun L ↦ ?_
      exact (L.opNorm_comp_le (heatAffL r ξ)).trans_eq (mul_comm _ _)
    have hL2 : ‖(convCompAff r ξ).comp
        ((fderiv ℝ (fderiv ℝ h₁) (convAff r p ξ)).comp (heatAffL r ξ))‖ ≤
        ‖fderiv ℝ (fderiv ℝ h₁) (convAff r p ξ)‖ * ‖heatAffL r ξ‖ ^ 2 := by
      calc _ ≤ ‖convCompAff r ξ‖ *
              ‖(fderiv ℝ (fderiv ℝ h₁) (convAff r p ξ)).comp (heatAffL r ξ)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖heatAffL r ξ‖ *
              (‖fderiv ℝ (fderiv ℝ h₁) (convAff r p ξ)‖ * ‖heatAffL r ξ‖) :=
            mul_le_mul hcomp_n (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ h₁) (convAff r p ξ)‖ * ‖heatAffL r ξ‖ ^ 2 := by ring
    have hbd_f2 := hbd₂ (convAff r p ξ)
    have haff : (1 + ‖convAff r p ξ‖) ^ (-((2 * n + 6 : ℕ) : ℝ)) ≤
        M ^ (2 * n + 6) * (1 + koranyiNorm ξ) ^ (-((2 * n + 6 : ℕ) : ℝ)) :=
      one_add_norm_aff_rpow_le hr le_rfl hp ξ (2 * n + 6)
    have hnaff := norm_heatAffL_le hr.le ξ
    have h1ξ : 1 ≤ 1 + koranyiNorm ξ := by linarith [koranyiNorm_nonneg ξ]
    have h4ξ2 : (1 + 4 * koranyiNorm ξ) ^ 2 ≤ 16 * (1 + koranyiNorm ξ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith [koranyiNorm_nonneg ξ]
    have hprod_ξ : (1 + 4 * koranyiNorm ξ) ^ 2 *
        (1 + koranyiNorm ξ) ^ (-((2 * n + 6 : ℕ) : ℝ)) ≤ 16 * (1 + koranyiNorm ξ) ^ (-L_int) := by
      calc (1 + 4 * koranyiNorm ξ) ^ 2 * (1 + koranyiNorm ξ) ^ (-((2 * n + 6 : ℕ) : ℝ))
          ≤ (16 * (1 + koranyiNorm ξ) ^ (2 : ℝ)) *
              (1 + koranyiNorm ξ) ^ (-((2 * n + 6 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h4ξ2 (Real.rpow_nonneg (by linarith) _)
        _ = 16 * ((1 + koranyiNorm ξ) ^ ((2 : ℕ) : ℝ) *
              (1 + koranyiNorm ξ) ^ (-((2 * n + 6 : ℕ) : ℝ))) := by norm_num; ring
        _ ≤ 16 * (1 + koranyiNorm ξ) ^ (-L_int) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (rpow_mul_neg_rpow_le h1ξ (by omega : 2 ≤ 2 * n + 6)).trans_eq
              (by congr 2)
    have hnaff2 : ‖heatAffL r ξ‖ ^ 2 ≤ ((r + r ^ 2) * (1 + 4 * koranyiNorm ξ)) ^ 2 :=
      sq_le_sq' (by have := koranyiNorm_nonneg ξ; linarith [norm_nonneg (heatAffL r ξ)]) hnaff
    calc |v ξ| * (ct * ‖(convCompAff r ξ).comp ((fderiv ℝ (fderiv ℝ h₁) (convAff r p ξ)).comp
            (heatAffL r ξ))‖)
        ≤ ‖v‖ * (ct * ((C₂ * (1 + ‖convAff r p ξ‖) ^ (-((2 * n + 6 : ℕ) : ℝ))) *
            ((r + r ^ 2) * (1 + 4 * koranyiNorm ξ)) ^ 2)) := by
          gcongr
          · exact abs_zeroAtInfty_le_norm_hr v ξ
          · exact hL2.trans (mul_le_mul hbd_f2 hnaff2 (sq_nonneg _) (by positivity))
      _ ≤ ‖v‖ * (ct * ((C₂ * (M ^ (2 * n + 6) *
              (1 + koranyiNorm ξ) ^ (-((2 * n + 6 : ℕ) : ℝ)))) *
            ((r + r ^ 2) ^ 2 * (1 + 4 * koranyiNorm ξ) ^ 2))) := by rw [mul_pow]; gcongr
      _ = ‖v‖ * ct * C₂ * M ^ (2 * n + 6) * (r + r ^ 2) ^ 2 *
            ((1 + 4 * koranyiNorm ξ) ^ 2 * (1 + koranyiNorm ξ) ^ (-((2 * n + 6 : ℕ) : ℝ))) := by
          ring
      _ ≤ ‖v‖ * ct * C₂ * M ^ (2 * n + 6) * (r + r ^ 2) ^ 2 *
            (16 * (1 + koranyiNorm ξ) ^ (-L_int)) := mul_le_mul_of_nonneg_left hprod_ξ
          (by positivity)
      _ = (‖v‖ * ct * C₂ * M ^ (2 * n + 6) * (r + r ^ 2) ^ 2 * 16) *
            (1 + koranyiNorm ξ) ^ (-L_int) := by ring

private theorem continuous_heatAffL {n : ℕ} (r : ℝ) :
    Continuous (fun ξ : HeisenbergGroupN n ↦ heatAffL r ξ) := by
  rw [continuous_iff_continuousAt]; intro ξ₀
  rw [Metric.continuousAt_iff]; intro ε hε
  let C : ℝ := 2 * r ^ 2 + 1
  have hC : 0 < C := by positivity
  obtain ⟨δ, hδ, hδ_ball⟩ := (Metric.continuous_iff.mp
    (homeomorphProd (n := n)).continuous) ξ₀ (ε / (2 * C)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
  have hp : ‖equivProd ξ - equivProd ξ₀‖ < ε / (2 * C) := by
    simpa [dist_eq_norm] using hδ_ball ξ hξ
  have hnx : ‖ξ.x - ξ₀.x‖ < ε / (2 * C) :=
    (norm_fst_le (equivProd ξ - equivProd ξ₀)).trans_lt hp
  have hny : ‖ξ.y - ξ₀.y‖ < ε / (2 * C) :=
    ((norm_fst_le (equivProd ξ - equivProd ξ₀).2).trans
      (norm_snd_le (equivProd ξ - equivProd ξ₀))).trans_lt hp
  have hop : ‖heatAffL r ξ - heatAffL r ξ₀‖ ≤ 2 * r ^ 2 * (‖ξ.x - ξ₀.x‖ + ‖ξ.y - ξ₀.y‖) := by
    refine (heatAffL r ξ - heatAffL r ξ₀).opNorm_le_bound (by positivity) fun u ↦ ?_
    have hux : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
    have huy : ‖u.2.1‖ ≤ ‖u‖ := (norm_fst_le u.2).trans (norm_snd_le u)
    have hd1 : ((heatAffL r ξ - heatAffL r ξ₀) u).1 = 0 := by simp [heatAffL_apply]
    have hd2 : ((heatAffL r ξ - heatAffL r ξ₀) u).2.1 = 0 := by simp [heatAffL_apply]
    have hd3 : |((heatAffL r ξ - heatAffL r ξ₀) u).2.2| ≤
        2 * r ^ 2 * (‖ξ.x - ξ₀.x‖ + ‖ξ.y - ξ₀.y‖) * ‖u‖ := by
      have heq : ((heatAffL r ξ - heatAffL r ξ₀) u).2.2 =
          2 * r ^ 2 * (inner ℝ (ξ₀.x - ξ.x) u.2.1 - inner ℝ (ξ₀.y - ξ.y) u.1) := by
        simp only [sub_apply, Prod.snd_sub, heatAffL_apply, inner_sub_left, inner_neg_left]
        ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      have hix : |inner ℝ (ξ₀.x - ξ.x) u.2.1| ≤ ‖ξ.x - ξ₀.x‖ * ‖u‖ :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left huy (norm_nonneg _))
      have hiy : |inner ℝ (ξ₀.y - ξ.y) u.1| ≤ ‖ξ.y - ξ₀.y‖ * ‖u‖ :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hux (norm_nonneg _))
      calc 2 * r ^ 2 * |inner ℝ (ξ₀.x - ξ.x) u.2.1 - inner ℝ (ξ₀.y - ξ.y) u.1|
          ≤ 2 * r ^ 2 * (|inner ℝ (ξ₀.x - ξ.x) u.2.1| + |inner ℝ (ξ₀.y - ξ.y) u.1|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
        _ ≤ 2 * r ^ 2 * (‖ξ.x - ξ₀.x‖ * ‖u‖ + ‖ξ.y - ξ₀.y‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hix hiy) (by positivity)
        _ = 2 * r ^ 2 * (‖ξ.x - ξ₀.x‖ + ‖ξ.y - ξ₀.y‖) * ‖u‖ := by ring
    rw [Prod.norm_def, Prod.norm_def, hd1, hd2, norm_zero, Real.norm_eq_abs]
    exact max_le (by positivity) (max_le (by positivity) hd3)
  rw [dist_eq_norm]
  calc ‖heatAffL r ξ - heatAffL r ξ₀‖
      ≤ 2 * r ^ 2 * (‖ξ.x - ξ₀.x‖ + ‖ξ.y - ξ₀.y‖) := hop
    _ ≤ C * (‖ξ.x - ξ₀.x‖ + ‖ξ.y - ξ₀.y‖) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
    _ < C * (ε / (2 * C) + ε / (2 * C)) := mul_lt_mul_of_pos_left (add_lt_add hnx hny) hC
    _ = ε := by field_simp; ring

private theorem contDiff_conv_kernel_aux {n : ℕ} {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n)
    (h₁ : ProdSpace n → ℝ) (hh₁_smooth : ContDiff ℝ ∞ h₁)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hbd₀ : ∀ q : ProdSpace n,
      ‖iteratedFDeriv ℝ 0 h₁ q‖ ≤ C₀ * (1 + ‖q‖) ^ (-((2 * n + 4 : ℕ) : ℝ)))
    (hbd₁ : ∀ q : ProdSpace n, ‖fderiv ℝ h₁ q‖ ≤ C₁ * (1 + ‖q‖) ^ (-((2 * n + 5 : ℕ) : ℝ)))
    (hbd₂ : ∀ q : ProdSpace n,
      ‖fderiv ℝ (fderiv ℝ h₁) q‖ ≤ C₂ * (1 + ‖q‖) ^ (-((2 * n + 6 : ℕ) : ℝ)))
    (hk_eq : ∀ ζ : HeisenbergGroupN n,
      heisenbergHeatKernel n t ζ =
        t ^ (-(n + 1 : ℤ)) * h₁ (equivProd (dilation (t ^ (-(1 / 2 : ℝ))) ζ))) :
    ContDiff ℝ 2 (heisenbergHeatSemigroup n t v ∘ equivProd.symm) ∧
    subLaplacian (heisenbergHeatSemigroup n t v) η =
      ∫ ξ : HeisenbergGroupN n, v ξ * subLaplacian (heisenbergHeatKernel n t) (ξ⁻¹ * η) := by
  let r : ℝ := t ^ (-(1 / 2 : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  let ct : ℝ := t ^ (-(n + 1 : ℤ))
  have hct : 0 < ct := zpow_pos ht _
  have hf1 : ContDiff ℝ ∞ (fderiv ℝ h₁) := hh₁_smooth.fderiv_right (m := ∞) (by simp)
  have hf2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ h₁)) := hf1.fderiv_right (m := ∞) (by simp)
  have h_hd0 : ∀ (p : ProdSpace n) (ξ : HeisenbergGroupN n),
      HasFDerivAt (fun q ↦ convH0 r ct h₁ q ξ) (convH1 r ct h₁ p ξ) p := fun p ξ ↦ by
    have hcomp := ((hh₁_smooth.contDiffAt.differentiableAt (by simp) :
      DifferentiableAt ℝ h₁ (convAff r p ξ)).hasFDerivAt.comp p (hasFDerivAt_heatAff r ξ p))
    exact hcomp.const_mul ct
  have h_hd1 : ∀ (p : ProdSpace n) (ξ : HeisenbergGroupN n),
      HasFDerivAt (fun q ↦ convH1 r ct h₁ q ξ) (convH2 r ct h₁ p ξ) p := fun p ξ ↦ by
    have hcomp := ((hf1.contDiffAt.differentiableAt (by simp) :
      DifferentiableAt ℝ (fderiv ℝ h₁) (convAff r p ξ)).hasFDerivAt.comp p
        (hasFDerivAt_heatAff r ξ p))
    have heq : (fun q ↦ convH1 r ct h₁ q ξ) =
        fun q ↦ ct • convCompAff r ξ (fderiv ℝ h₁ (convAff r q ξ)) := by
      funext q; exact ContinuousLinearMap.ext fun _ ↦ rfl
    rw [heq]
    exact ((convCompAff r ξ).hasFDerivAt.comp p hcomp).const_smul ct
  have hH2_cont' : ∀ ξ, Continuous (fun p ↦ convH2 r ct h₁ p ξ) := fun ξ ↦ by
    have haff_c : Continuous (fun q ↦ convAff r q ξ) :=
      continuous_iff_continuousAt.mpr fun q ↦ (hasFDerivAt_heatAff r ξ q).continuousAt
    have h1 : Continuous (fun q ↦ fderiv ℝ (fderiv ℝ h₁) (convAff r q ξ)) :=
      hf2.continuous.comp haff_c
    have h2 : Continuous (fun q ↦ (fderiv ℝ (fderiv ℝ h₁) (convAff r q ξ)).comp (heatAffL r ξ)) :=
      h1.clm_comp continuous_const
    exact (continuous_const (y := ct)).smul ((continuous_const (y := convCompAff r ξ)).clm_comp h2)
  have hL_int : (homDimNat n : ℝ) < ((2 * n + 4 : ℕ) : ℝ) := by
    change ((2 * n + 2 : ℕ) : ℝ) < ((2 * n + 4 : ℕ) : ℝ); push_cast; linarith
  have hint_L : Integrable (fun ξ : HeisenbergGroupN n ↦
      (1 + koranyiNorm ξ) ^ (-((2 * n + 4 : ℕ) : ℝ))) :=
    integrable_one_add_koranyiNorm_neg_rpow hL_int
  have haff_c : ∀ p : ProdSpace n, Continuous (fun ξ : HeisenbergGroupN n ↦ convAff r p ξ) :=
    fun p ↦ by
      have hprod_c : Continuous (fun ξ : HeisenbergGroupN n ↦
          equivProd (ξ⁻¹ * equivProd.symm p)) :=
        homeomorphProd.continuous.comp (continuous_inv.mul continuous_const)
      have hdil_c : Continuous (fun q : ProdSpace n ↦ (r • q.1, r • q.2.1, r ^ 2 * q.2.2)) :=
        ((continuous_const (y := r)).smul continuous_fst).prodMk
          (((continuous_const (y := r)).smul (continuous_fst.comp continuous_snd)).prodMk
            ((continuous_const (y := r ^ 2)).mul (continuous_snd.comp continuous_snd)))
      exact (hdil_c.comp hprod_c).congr fun ξ ↦ by simp [convAff]
  have hcL : Continuous (fun ξ : HeisenbergGroupN n ↦ heatAffL r ξ) := continuous_heatAffL r
  have haesm_H : ∀ p, AEStronglyMeasurable (fun ξ ↦ v ξ • convH0 r ct h₁ p ξ) volume := fun p ↦
    ((map_continuous v).smul ((continuous_const (y := ct)).mul (hh₁_smooth.continuous.comp
      (haff_c p)))).aestronglyMeasurable
  have haesm_H1 : ∀ p, AEStronglyMeasurable (fun ξ ↦ v ξ • convH1 r ct h₁ p ξ) volume := fun p ↦
    ((map_continuous v).smul ((continuous_const (y := ct)).smul
      ((hf1.continuous.comp (haff_c p)).clm_comp hcL))).aestronglyMeasurable
  have haesm_H2 : ∀ p, AEStronglyMeasurable (fun ξ ↦ v ξ • convH2 r ct h₁ p ξ) volume :=
    fun p ↦ by
      have hcompAff : Continuous (convCompAff (n := n) r) :=
        (ContinuousLinearMap.compL ℝ (ProdSpace n) (ProdSpace n) ℝ).flip.continuous.comp hcL
      exact ((map_continuous v).smul ((continuous_const (y := ct)).smul
        (hcompAff.clm_comp ((hf2.continuous.comp (haff_c p)).clm_comp hcL)))).aestronglyMeasurable
  have hg0_deriv : ∀ p₀, HasFDerivAt (convG0 r ct h₁ v) (convG1 r ct h₁ v p₀) p₀ := fun p₀ ↦ by
    obtain ⟨⟨B₀, hB₀⟩, ⟨B₁, hB₁⟩, _⟩ :=
      convH_bounds hr hct v h₁ hC₀ hC₁ hC₂ hbd₀ hbd₁ hbd₂ p₀
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds p₀ zero_lt_one)
      (Eventually.of_forall haesm_H)
      ((hint_L.const_mul B₀).mono' (haesm_H p₀)
        (Eventually.of_forall fun ξ ↦ hB₀ p₀ (mem_ball_self zero_lt_one) ξ))
      (haesm_H1 p₀) (Eventually.of_forall fun ξ p hp ↦ hB₁ p hp ξ)
      (hint_L.const_mul B₁) (Eventually.of_forall fun ξ p _ ↦ (h_hd0 p ξ).const_smul (v ξ))
  have hg1_deriv : ∀ p₀, HasFDerivAt (convG1 r ct h₁ v) (convG2 r ct h₁ v p₀) p₀ := fun p₀ ↦ by
    obtain ⟨_, ⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩⟩ :=
      convH_bounds hr hct v h₁ hC₀ hC₁ hC₂ hbd₀ hbd₁ hbd₂ p₀
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds p₀ zero_lt_one)
      (Eventually.of_forall haesm_H1)
      ((hint_L.const_mul B₁).mono' (haesm_H1 p₀)
        (Eventually.of_forall fun ξ ↦ hB₁ p₀ (mem_ball_self zero_lt_one) ξ))
      (haesm_H2 p₀) (Eventually.of_forall fun ξ p hp ↦ hB₂ p hp ξ)
      (hint_L.const_mul B₂) (Eventually.of_forall fun ξ p _ ↦ (h_hd1 p ξ).const_smul (v ξ))
  have hg2_cont : Continuous (convG2 r ct h₁ v) := continuous_iff_continuousAt.mpr fun p₀ ↦ by
    obtain ⟨_, _, ⟨B₂, hB₂⟩⟩ := convH_bounds hr hct v h₁ hC₀ hC₁ hC₂ hbd₀ hbd₁ hbd₂ p₀
    exact continuousAt_of_dominated (Eventually.of_forall haesm_H2)
      (eventually_of_mem (ball_mem_nhds p₀ zero_lt_one) fun p hp ↦ Eventually.of_forall fun ξ ↦
        hB₂ p hp ξ)
      (hint_L.const_mul B₂)
      (Eventually.of_forall fun ξ ↦ ((hH2_cont' ξ).const_smul (v ξ)).continuousAt)
  have hg1_cd : ContDiff ℝ 1 (convG1 r ct h₁ v) := contDiff_one_iff_fderiv.mpr
    ⟨fun p ↦ (hg1_deriv p).differentiableAt,
     hg2_cont.congr fun p ↦ (hg1_deriv p).fderiv.symm⟩
  have hg0_cd : ContDiff ℝ 2 (convG0 r ct h₁ v) := (contDiff_succ_iff_fderiv (n := (1 : ℕ∞))).mpr
    ⟨fun p ↦ (hg0_deriv p).differentiableAt, (fun h ↦ by cases h), by
      have hf : fderiv ℝ (convG0 r ct h₁ v) = convG1 r ct h₁ v :=
        funext fun p ↦ (hg0_deriv p).fderiv
      rw [hf]; exact hg1_cd⟩
  have heq_g0 : heisenbergHeatSemigroup n t v ∘ equivProd.symm = convG0 r ct h₁ v := by
    ext p; rw [Function.comp_apply, heisenbergHeatSemigroup_eq_heisenbergConv ht,
      heisenbergConv_eq_right]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [convG0, convH0, convAff]; rw [smul_eq_mul, hk_eq]
  have hcd_sem : ContDiff ℝ 2 (heisenbergHeatSemigroup n t v ∘ equivProd.symm) := by
    rw [heq_g0]; exact hg0_cd
  refine ⟨hcd_sem, ?_⟩
  have hfd2 : fderiv ℝ (fderiv ℝ (heisenbergHeatSemigroup n t v ∘ equivProd.symm)) (equivProd η) =
      convG2 r ct h₁ v (equivProd η) := by
    rw [heq_g0]
    have h1 : fderiv ℝ (convG0 r ct h₁ v) = convG1 r ct h₁ v :=
      funext fun p ↦ (hg0_deriv p).fderiv
    rw [h1, (hg1_deriv (equivProd η)).fderiv]
  rw [subLaplacian_eq_clm hcd_sem.contDiffAt, hfd2]
  obtain ⟨_, _, ⟨B₂, hB₂⟩⟩ := convH_bounds hr hct v h₁ hC₀ hC₁ hC₂ hbd₀ hbd₁ hbd₂ (equivProd η)
  have hint_H2 : Integrable (fun ξ : HeisenbergGroupN n ↦ v ξ • convH2 r ct h₁ (equivProd η) ξ) :=
    (hint_L.const_mul B₂).mono' (haesm_H2 (equivProd η))
      (Eventually.of_forall fun ξ ↦ hB₂ (equivProd η) (mem_ball_self zero_lt_one) ξ)
  rw [convG2, ← (subLaplacianCLM η).integral_comp_comm hint_H2]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [map_smul, smul_eq_mul]; congr 1
  let kξ : HeisenbergGroupN n → ℝ := fun ζ ↦ heisenbergHeatKernel n t (ξ⁻¹ * ζ)
  have hkξ_eq : kξ ∘ equivProd.symm = fun p ↦ convH0 r ct h₁ p ξ := funext fun p ↦ by
    dsimp only [Function.comp_apply, kξ, convH0, convAff]
    exact hk_eq (ξ⁻¹ * equivProd.symm p)
  have hkξ_c2 : ContDiff ℝ 2 (kξ ∘ equivProd.symm) := by
    rw [hkξ_eq]
    refine (contDiff_succ_iff_fderiv (n := (1 : ℕ∞))).mpr
      ⟨fun p ↦ (h_hd0 p ξ).differentiableAt, (fun h ↦ by cases h), ?_⟩
    rw [show fderiv ℝ (fun p ↦ convH0 r ct h₁ p ξ) = fun p ↦ convH1 r ct h₁ p ξ from
      funext fun p ↦ (h_hd0 p ξ).fderiv]
    refine contDiff_one_iff_fderiv.mpr ⟨fun p ↦ (h_hd1 p ξ).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun p ↦ convH1 r ct h₁ p ξ) = fun p ↦ convH2 r ct h₁ p ξ from
      funext fun p ↦ (h_hd1 p ξ).fderiv]
    exact hH2_cont' ξ
  have hH2_eq : convH2 r ct h₁ (equivProd η) ξ =
      fderiv ℝ (fderiv ℝ (kξ ∘ equivProd.symm)) (equivProd η) := by
    rw [hkξ_eq]
    have h1 : fderiv ℝ (fun p ↦ convH0 r ct h₁ p ξ) = fun p ↦ convH1 r ct h₁ p ξ :=
      funext fun p ↦ (h_hd0 p ξ).fderiv
    rw [h1, (h_hd1 (equivProd η) ξ).fderiv]
  rw [hH2_eq, ← subLaplacian_eq_clm hkξ_c2.contDiffAt]
  exact subLaplacian_comp_mul_left (heisenbergHeatKernel n t) ξ⁻¹ η

/-- Spatial $C^2(\mathbf{H}_n)$ smoothness and pointwise sub-Laplacian differentiation under the
convolution integral for the free Heisenberg heat flow $t \mapsto S_{\mathbf{H}}(t) v$ ($t > 0$,
$v \in C_0(\mathbf{H}_n)$). -/
theorem contDiff_heisenbergHeatSemigroup_space {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n) :
    ContDiff ℝ 2 (heisenbergHeatSemigroup n t v ∘ equivProd.symm) ∧
    subLaplacian (heisenbergHeatSemigroup n t v) η =
      ∫ ξ : HeisenbergGroupN n, v ξ * subLaplacian (heisenbergHeatKernel n t) (ξ⁻¹ * η) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := heisenbergHeatSchwartz_decay_bound hn (2 * n + 4) 0
  obtain ⟨C₁, hC₁, hbd₁⟩ := norm_fderiv_heisenbergHeatSchwartz_le hn (2 * n + 5)
  obtain ⟨C₂, hC₂, hbd₂⟩ := norm_fderiv2_heisenbergHeatSchwartz_le hn (2 * n + 6)
  exact contDiff_conv_kernel_aux ht v η (heisenbergHeatSchwartz hn)
    ((heisenbergHeatSchwartz hn).smooth (⊤ : ℕ∞)) hC₀ hC₁ hC₂ hbd₀ hbd₁ hbd₂
    (fun ζ ↦ heisenbergHeatKernel_eq_schwartz_dilation hn ht ζ)

/-- Inversion invariance of $\Delta_{\mathbf{H}} h_t$:
$(\Delta_{\mathbf{H}} h_t)(\zeta^{-1}) = (\Delta_{\mathbf{H}} h_t)(\zeta)$. -/
theorem subLaplacian_heisenbergHeatKernel_inv {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (ζ : HeisenbergGroupN n) :
    subLaplacian (heisenbergHeatKernel n t) ζ⁻¹ = subLaplacian (heisenbergHeatKernel n t) ζ := by
  have heq : (fun s : ℝ ↦ heisenbergHeatKernel n s ζ⁻¹) = fun s : ℝ ↦ heisenbergHeatKernel n s ζ :=
    funext fun s ↦ HeisenbergGroupN.heisenbergHeatKernel_inv hn s ζ
  rw [← heatEq_heisenbergHeatKernel hn ht ζ⁻¹, ← heatEq_heisenbergHeatKernel hn ht ζ, heq]

private theorem leftFieldX_const_mul {n : ℕ} (j : Fin n) (c : ℝ) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    leftFieldX j (fun w ↦ c * f w) η = c * leftFieldX j f η := by
  have hcs : ContDiff ℝ 1 ((fun w ↦ c * f w) ∘ equivProd.symm) := hf.const_smul c
  rw [leftFieldX_apply_fderiv j hcs, leftFieldX_apply_fderiv j hf]
  have heq : (fun w ↦ c * f w) ∘ equivProd.symm = c • (f ∘ equivProd.symm) := rfl
  rw [heq, fderiv_const_smul ((hf.contDiffAt (x := equivProd η)).differentiableAt one_ne_zero)]
  simp

private theorem leftFieldY_const_mul {n : ℕ} (j : Fin n) (c : ℝ) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    leftFieldY j (fun w ↦ c * f w) η = c * leftFieldY j f η := by
  have hcs : ContDiff ℝ 1 ((fun w ↦ c * f w) ∘ equivProd.symm) := hf.const_smul c
  rw [leftFieldY_apply_fderiv j hcs, leftFieldY_apply_fderiv j hf]
  have heq : (fun w ↦ c * f w) ∘ equivProd.symm = c • (f ∘ equivProd.symm) := rfl
  rw [heq, fderiv_const_smul ((hf.contDiffAt (x := equivProd η)).differentiableAt one_ne_zero)]
  simp

private theorem subLaplacian_const_mul {n : ℕ} (c : ℝ) {f : HeisenbergGroupN n → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ equivProd.symm)) (η : HeisenbergGroupN n) :
    subLaplacian (fun w ↦ c * f w) η = c * subLaplacian f η := by
  have hcs : ContDiff ℝ 2 ((fun w ↦ c * f w) ∘ equivProd.symm) := hf.const_smul c
  rw [subLaplacian_eq_clm hcs.contDiffAt, subLaplacian_eq_clm hf.contDiffAt]
  have heq1 : fderiv ℝ ((fun w ↦ c * f w) ∘ equivProd.symm) =
      c • fderiv ℝ (f ∘ equivProd.symm) := by
    funext p; refine ContinuousLinearMap.ext fun v ↦ ?_
    have hcd := (hf.contDiffAt (x := p)).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    change fderiv ℝ (c • (f ∘ equivProd.symm)) p v = _
    rw [fderiv_const_smul hcd]; rfl
  rw [heq1, fderiv_const_smul
    (((hf.fderiv_right (m := 1) (by norm_num)).contDiffAt (x := equivProd η)).differentiableAt
      one_ne_zero)]
  simp

private theorem contDiff_dilation_prodSpace {n : ℕ} (r : ℝ) :
    ContDiff ℝ ∞ (fun p : ProdSpace n ↦ equivProd (dilation r (equivProd.symm p))) := by
  have heq : (fun p : ProdSpace n ↦ equivProd (dilation r (equivProd.symm p))) =
      fun p ↦ (r • p.1, r • p.2.1, r ^ 2 * p.2.2) := by ext p <;> simp
  rw [heq]
  have hf1 : ContDiff ℝ ∞ (Prod.fst : ProdSpace n → EuclideanSpace ℝ (Fin n)) := contDiff_fst
  have hf2 : ContDiff ℝ ∞ (fun p : ProdSpace n ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hf3 : ContDiff ℝ ∞ (fun p : ProdSpace n ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  exact ((contDiff_const (c := r)).smul hf1).prodMk
    (((contDiff_const (c := r)).smul hf2).prodMk ((contDiff_const (c := r ^ 2)).mul hf3))

private theorem exists_uniform_bound_heisenbergHeatKernel_derivs {n : ℕ} (hn : 1 ≤ n)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ B > 0, ∀ s ∈ Icc t₁ t₂, ∀ w : HeisenbergGroupN n,
      |heisenbergHeatKernel n s w| ≤ B * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)) ∧
      (∀ j : Fin n, |leftFieldX j (heisenbergHeatKernel n s) w| ≤
        B * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ))) ∧
      (∀ j : Fin n, |leftFieldY j (heisenbergHeatKernel n s) w| ≤
        B * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ))) ∧
      |subLaplacian (heisenbergHeatKernel n s) w| ≤
        B * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
  let h₁ : ProdSpace n → ℝ := (heisenbergHeatSchwartz hn : ProdSpace n → ℝ)
  have hh₁_cd : ContDiff ℝ ∞ (heisenbergHeatKernel n 1 ∘ equivProd.symm) :=
    contDiff_heisenbergHeatKernel_space hn zero_lt_one
  have hh₁_eq : ∀ ζ : HeisenbergGroupN n, heisenbergHeatKernel n 1 ζ = h₁ (equivProd ζ) :=
    fun ζ ↦ by simp [h₁]
  have hh₁_comp : (heisenbergHeatKernel n 1 ∘ equivProd.symm) = h₁ := by
    ext q; simp [h₁, heisenbergHeatSchwartz_apply]
  obtain ⟨C₀, hC₀, hbd₀⟩ := heisenbergHeatSchwartz_decay_bound hn (2 * n + 4) 0
  obtain ⟨C₁, _, hbd₁⟩ := norm_fderiv_heisenbergHeatSchwartz_le hn (2 * n + 5)
  obtain ⟨C₂, _, hbd₂⟩ := norm_fderiv2_heisenbergHeatSchwartz_le hn (2 * n + 6)
  have hk₁_0 : ∀ ζ, |heisenbergHeatKernel n 1 ζ| ≤
      C₀ * (1 + ‖equivProd ζ‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) := fun ζ ↦ by
    rw [hh₁_eq]
    simpa [h₁, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] using
      hbd₀ (equivProd ζ)
  have hk₁_X : ∀ j ζ, |leftFieldX j (heisenbergHeatKernel n 1) ζ| ≤
      (2 * C₁) * (1 + ‖equivProd ζ‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) := fun j ζ ↦ by
    rw [leftFieldX_apply_fderiv j (hh₁_cd.of_le (by simp)), hh₁_comp]
    let q := equivProd ζ
    have hvx : ‖vecX j q‖ ≤ 2 * (1 + ‖q‖) := by
      have he : ‖(EuclideanSpace.single j (1 : ℝ))‖ = 1 := by
        rw [PiLp.norm_single, norm_one]
      have hq : |q.2.1 j| ≤ ‖q‖ := (PiLp.norm_apply_le q.2.1 j).trans
        ((norm_fst_le q.2).trans (norm_snd_le q))
      rw [Prod.norm_def, Prod.norm_def, he, norm_zero, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
      exact max_le (by linarith [norm_nonneg q]) (max_le (by positivity) (by linarith))
    have h1q : (1 : ℝ) ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
    calc |fderiv ℝ h₁ q (vecX j q)| ≤ ‖fderiv ℝ h₁ q‖ * ‖vecX j q‖ :=
          Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₁ * (1 + ‖q‖) ^ (-((2 * n + 5 : ℕ) : ℝ))) * (2 * (1 + ‖q‖) ^ ((1 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast, pow_one]
          exact mul_le_mul (hbd₁ q) hvx (norm_nonneg _) (by positivity)
      _ = 2 * C₁ * ((1 + ‖q‖) ^ ((1 : ℕ) : ℝ) * (1 + ‖q‖) ^ (-((2 * n + 5 : ℕ) : ℝ))) := by ring
      _ ≤ 2 * C₁ * (1 + ‖q‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (rpow_mul_neg_rpow_le h1q (by omega : 1 ≤ 2 * n + 5)).trans_eq (by congr 2)
  have hk₁_Y : ∀ j ζ, |leftFieldY j (heisenbergHeatKernel n 1) ζ| ≤
      (2 * C₁) * (1 + ‖equivProd ζ‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) := fun j ζ ↦ by
    rw [leftFieldY_apply_fderiv j (hh₁_cd.of_le (by simp)), hh₁_comp]
    let q := equivProd ζ
    have hvy : ‖vecY j q‖ ≤ 2 * (1 + ‖q‖) := by
      have he : ‖(EuclideanSpace.single j (1 : ℝ))‖ = 1 := by
        rw [PiLp.norm_single, norm_one]
      have hq : |q.1 j| ≤ ‖q‖ := (PiLp.norm_apply_le q.1 j).trans (norm_fst_le q)
      rw [Prod.norm_def, Prod.norm_def, norm_zero, he, Real.norm_eq_abs, abs_mul, abs_two]
      exact max_le (by positivity) (max_le (by linarith [norm_nonneg q]) (by linarith))
    have h1q : (1 : ℝ) ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
    calc |fderiv ℝ h₁ q (vecY j q)| ≤ ‖fderiv ℝ h₁ q‖ * ‖vecY j q‖ :=
          Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₁ * (1 + ‖q‖) ^ (-((2 * n + 5 : ℕ) : ℝ))) * (2 * (1 + ‖q‖) ^ ((1 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast, pow_one]
          exact mul_le_mul (hbd₁ q) hvy (norm_nonneg _) (by positivity)
      _ = 2 * C₁ * ((1 + ‖q‖) ^ ((1 : ℕ) : ℝ) * (1 + ‖q‖) ^ (-((2 * n + 5 : ℕ) : ℝ))) := by ring
      _ ≤ 2 * C₁ * (1 + ‖q‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (rpow_mul_neg_rpow_le h1q (by omega : 1 ≤ 2 * n + 5)).trans_eq (by congr 2)
  have hk₁_Δ : ∀ ζ, |subLaplacian (heisenbergHeatKernel n 1) ζ| ≤
      ((10 * (n : ℝ) + 8) * C₂) * (1 + ‖equivProd ζ‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) := fun ζ ↦ by
    rw [subLaplacian_eq_clm (hh₁_cd.of_le (by simp)).contDiffAt, hh₁_comp]
    let q := equivProd ζ
    have h1q : (1 : ℝ) ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
    calc |subLaplacianCLM ζ (fderiv ℝ (fderiv ℝ h₁) q)|
        ≤ ‖subLaplacianCLM ζ‖ * ‖fderiv ℝ (fderiv ℝ h₁) q‖ :=
          Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((10 * (n : ℝ) + 8) * (1 + ‖q‖) ^ ((2 : ℕ) : ℝ)) *
            (C₂ * (1 + ‖q‖) ^ (-((2 * n + 6 : ℕ) : ℝ))) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul (norm_subLaplacianCLM_le n ζ) (hbd₂ q) (norm_nonneg _) (by positivity)
      _ = ((10 * (n : ℝ) + 8) * C₂) *
            ((1 + ‖q‖) ^ ((2 : ℕ) : ℝ) * (1 + ‖q‖) ^ (-((2 * n + 6 : ℕ) : ℝ))) := by ring
      _ ≤ ((10 * (n : ℝ) + 8) * C₂) * (1 + ‖q‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (rpow_mul_neg_rpow_le h1q (by omega : 2 ≤ 2 * n + 6)).trans_eq (by congr 2)
  let r₀ : ℝ := t₂ ^ (-(1 / 2 : ℝ))
  let r₁ : ℝ := t₁ ^ (-(1 / 2 : ℝ))
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (ht₁.trans_le ht₁₂) _
  let M : ℝ := 1 + 2 * (1 + ‖(0 : ProdSpace n)‖ + max (1 : ℝ) 0) + 2 * r₀⁻¹
  let A_t : ℝ := t₁ ^ (-(n + 1 : ℤ)) * max 1 (max r₁ (r₁ ^ 2))
  let K_h : ℝ := max C₀ (max (2 * C₁) ((10 * (n : ℝ) + 8) * C₂))
  refine ⟨A_t * K_h * M ^ (2 * n + 4), by
    have : 0 < K_h := lt_of_lt_of_le hC₀ (le_max_left _ _)
    have : 0 < M := by dsimp [M]; positivity
    have : 0 < A_t := mul_pos (zpow_pos ht₁ _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    positivity, fun s hs w ↦ ?_⟩
  have hs_pos : 0 < s := ht₁.trans_le hs.1
  let r : ℝ := s ^ (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hs_pos _
  have hr_ge : r₀ ≤ r := Real.rpow_le_rpow_of_nonpos hs_pos hs.2 (by norm_num)
  have hr_le : r ≤ r₁ := Real.rpow_le_rpow_of_nonpos ht₁ hs.1 (by norm_num)
  have hs_zpow : s ^ (-(n + 1 : ℤ)) ≤ t₁ ^ (-(n + 1 : ℤ)) := by
    rw [← Real.rpow_intCast s, ← Real.rpow_intCast t₁]
    exact Real.rpow_le_rpow_of_nonpos ht₁ hs.1 (by push_cast; linarith)
  have hdec : (1 + ‖equivProd (dilation r w)‖) ^ (-((2 * n + 4 : ℕ) : ℝ)) ≤
      M ^ (2 * n + 4) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
    have haff := one_add_norm_aff_rpow_le hr₀ hr_ge (mem_ball_self zero_lt_one : (0 : ProdSpace n) ∈
      ball 0 1) w⁻¹ (2 * n + 4)
    have h1 : (equivProd.symm (0 : ProdSpace n)) = (1 : HeisenbergGroupN n) := by ext <;> simp
    simpa [M, h1, inv_inv, mul_one, koranyiNorm_inv] using haff
  have hcd_dil : ContDiff ℝ 2
      ((fun z : HeisenbergGroupN n ↦ heisenbergHeatKernel n 1 (dilation r z)) ∘ equivProd.symm) :=
    (hh₁_cd.of_le (by simp)).comp ((contDiff_dilation_prodSpace r).of_le (by simp))
  have hk_s_eq : heisenbergHeatKernel n s =
      fun z ↦ s ^ (-(n + 1 : ℤ)) * heisenbergHeatKernel n 1 (dilation r z) :=
    funext fun z ↦ heisenbergHeatKernel_eq_schwartz_dilation hn hs_pos z |>.trans (by rw [hh₁_eq])
  have hA1 : s ^ (-(n + 1 : ℤ)) ≤ A_t :=
    hs_zpow.trans (le_mul_of_one_le_right (zpow_nonneg ht₁.le _) (le_max_left _ _))
  have hAr : s ^ (-(n + 1 : ℤ)) * r ≤ A_t :=
    mul_le_mul hs_zpow (hr_le.trans ((le_max_left _ _).trans (le_max_right _ _)))
      hr_pos.le (zpow_nonneg ht₁.le _)
  have hAr2 : s ^ (-(n + 1 : ℤ)) * r ^ 2 ≤ A_t :=
    mul_le_mul hs_zpow ((sq_le_sq' (by linarith) hr_le).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg _) (zpow_nonneg ht₁.le _)
  have hM_nn : 0 ≤ M ^ (2 * n + 4) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
    have : 0 ≤ M := by dsimp [M]; positivity
    have := koranyiNorm_nonneg w; positivity
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [hk_s_eq, abs_mul, abs_of_pos (zpow_pos hs_pos _)]
    calc s ^ (-(n + 1 : ℤ)) * |heisenbergHeatKernel n 1 (dilation r w)|
        ≤ A_t * (K_h * (1 + ‖equivProd (dilation r w)‖) ^ (-((2 * n + 4 : ℕ) : ℝ))) :=
          mul_le_mul hA1 ((hk₁_0 (dilation r w)).trans (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (by positivity))) (abs_nonneg _) (by positivity)
      _ ≤ A_t * (K_h * (M ^ (2 * n + 4) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec
            (le_trans hC₀.le (le_max_left _ _))) (by positivity)
      _ = (A_t * K_h * M ^ (2 * n + 4)) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
          ring
  · rw [hk_s_eq, leftFieldX_const_mul j _ (hcd_dil.of_le one_le_two),
      leftFieldX_comp_dilation j r, abs_mul, abs_mul, abs_of_pos (zpow_pos hs_pos _),
      abs_of_pos hr_pos, ← mul_assoc]
    calc s ^ (-(n + 1 : ℤ)) * r * |leftFieldX j (heisenbergHeatKernel n 1) (dilation r w)|
        ≤ A_t * (K_h * (1 + ‖equivProd (dilation r w)‖) ^ (-((2 * n + 4 : ℕ) : ℝ))) :=
          mul_le_mul hAr ((hk₁_X j (dilation r w)).trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))) (abs_nonneg _)
            (by positivity)
      _ ≤ A_t * (K_h * (M ^ (2 * n + 4) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec
            (le_trans hC₀.le (le_max_left _ _))) (by positivity)
      _ = (A_t * K_h * M ^ (2 * n + 4)) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
          ring
  · rw [hk_s_eq, leftFieldY_const_mul j _ (hcd_dil.of_le one_le_two),
      leftFieldY_comp_dilation j r, abs_mul, abs_mul, abs_of_pos (zpow_pos hs_pos _),
      abs_of_pos hr_pos, ← mul_assoc]
    calc s ^ (-(n + 1 : ℤ)) * r * |leftFieldY j (heisenbergHeatKernel n 1) (dilation r w)|
        ≤ A_t * (K_h * (1 + ‖equivProd (dilation r w)‖) ^ (-((2 * n + 4 : ℕ) : ℝ))) :=
          mul_le_mul hAr ((hk₁_Y j (dilation r w)).trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))) (abs_nonneg _)
            (by positivity)
      _ ≤ A_t * (K_h * (M ^ (2 * n + 4) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec
            (le_trans hC₀.le (le_max_left _ _))) (by positivity)
      _ = (A_t * K_h * M ^ (2 * n + 4)) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
          ring
  · rw [hk_s_eq, subLaplacian_const_mul _ hcd_dil, subLaplacian_comp_dilation r,
      abs_mul, abs_mul, abs_of_pos (zpow_pos hs_pos _), abs_of_nonneg (sq_nonneg r), ← mul_assoc]
    calc s ^ (-(n + 1 : ℤ)) * r ^ 2 * |subLaplacian (heisenbergHeatKernel n 1) (dilation r w)|
        ≤ A_t * (K_h * (1 + ‖equivProd (dilation r w)‖) ^ (-((2 * n + 4 : ℕ) : ℝ))) :=
          mul_le_mul hAr2 ((hk₁_Δ (dilation r w)).trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))) (abs_nonneg _)
            (by positivity)
      _ ≤ A_t * (K_h * (M ^ (2 * n + 4) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec
            (le_trans hC₀.le (le_max_left _ _))) (by positivity)
      _ = (A_t * K_h * M ^ (2 * n + 4)) * (1 + koranyiNorm w) ^ (-((2 * n + 4 : ℕ) : ℝ)) := by
          ring

/-- Continuity of $h_t$ on $\mathbf{H}_n$ for $t > 0$. -/
theorem continuous_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Continuous (heisenbergHeatKernel n t) :=
  ((contDiff_heisenbergHeatKernel_space hn ht).continuous.comp homeomorphProd.continuous).congr
    fun _ ↦ by simp

/-- Continuity of $X_j h_t$ on $\mathbf{H}_n$ for $t > 0$. -/
theorem continuous_leftFieldX_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {t : ℝ} (ht : 0 < t) : Continuous (leftFieldX j (heisenbergHeatKernel n t)) :=
  continuous_leftFieldX_of_contDiff j
    ((contDiff_heisenbergHeatKernel_space hn ht).of_le (by simp))

/-- Continuity of $Y_j h_t$ on $\mathbf{H}_n$ for $t > 0$. -/
theorem continuous_leftFieldY_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {t : ℝ} (ht : 0 < t) : Continuous (leftFieldY j (heisenbergHeatKernel n t)) :=
  continuous_leftFieldY_of_contDiff j
    ((contDiff_heisenbergHeatKernel_space hn ht).of_le (by simp))

/-- Continuity of $\Delta_{\mathbf{H}} h_t$ on $\mathbf{H}_n$ for $t > 0$. -/
theorem continuous_subLaplacian_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) : Continuous (subLaplacian (heisenbergHeatKernel n t)) :=
  continuous_subLaplacian_of_contDiff
    ((contDiff_heisenbergHeatKernel_space hn ht).of_le (by simp))

/-- Integrability of $h_t$ on $\mathbf{H}_n$ for $t > 0$. -/
theorem integrable_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Integrable (heisenbergHeatKernel n t) := by
  obtain ⟨B, _, hbd⟩ := exists_uniform_bound_heisenbergHeatKernel_derivs hn ht le_rfl
  have hL_int : (homDimNat n : ℝ) < (2 * n + 4 : ℕ) := by
    change ((2 * n + 2 : ℕ) : ℝ) < ((2 * n + 4 : ℕ) : ℝ); push_cast; linarith
  exact ((integrable_one_add_koranyiNorm_neg_rpow hL_int).const_mul B).mono'
    (continuous_heisenbergHeatKernel hn ht).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using (hbd t ⟨le_rfl, le_rfl⟩ w).1)

/-- Integrability of $X_j h_t$ on $\mathbf{H}_n$ for $t > 0$. -/
theorem integrable_leftFieldX_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {t : ℝ} (ht : 0 < t) : Integrable (leftFieldX j (heisenbergHeatKernel n t)) := by
  obtain ⟨B, _, hbd⟩ := exists_uniform_bound_heisenbergHeatKernel_derivs hn ht le_rfl
  have hL_int : (homDimNat n : ℝ) < (2 * n + 4 : ℕ) := by
    change ((2 * n + 2 : ℕ) : ℝ) < ((2 * n + 4 : ℕ) : ℝ); push_cast; linarith
  exact ((integrable_one_add_koranyiNorm_neg_rpow hL_int).const_mul B).mono'
    (continuous_leftFieldX_heisenbergHeatKernel hn j ht).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using (hbd t ⟨le_rfl, le_rfl⟩ w).2.1 j)

/-- Integrability of $Y_j h_t$ on $\mathbf{H}_n$ for $t > 0$. -/
theorem integrable_leftFieldY_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {t : ℝ} (ht : 0 < t) : Integrable (leftFieldY j (heisenbergHeatKernel n t)) := by
  obtain ⟨B, _, hbd⟩ := exists_uniform_bound_heisenbergHeatKernel_derivs hn ht le_rfl
  have hL_int : (homDimNat n : ℝ) < (2 * n + 4 : ℕ) := by
    change ((2 * n + 2 : ℕ) : ℝ) < ((2 * n + 4 : ℕ) : ℝ); push_cast; linarith
  exact ((integrable_one_add_koranyiNorm_neg_rpow hL_int).const_mul B).mono'
    (continuous_leftFieldY_heisenbergHeatKernel hn j ht).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using (hbd t ⟨le_rfl, le_rfl⟩ w).2.2.1 j)

/-- Integrability of $\Delta_{\mathbf{H}} h_t$ on $\mathbf{H}_n$ for $t > 0$. -/
theorem integrable_subLaplacian_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) : Integrable (subLaplacian (heisenbergHeatKernel n t)) := by
  obtain ⟨B, _, hbd⟩ := exists_uniform_bound_heisenbergHeatKernel_derivs hn ht le_rfl
  have hL_int : (homDimNat n : ℝ) < (2 * n + 4 : ℕ) := by
    change ((2 * n + 2 : ℕ) : ℝ) < ((2 * n + 4 : ℕ) : ℝ); push_cast; linarith
  exact ((integrable_one_add_koranyiNorm_neg_rpow hL_int).const_mul B).mono'
    (continuous_subLaplacian_heisenbergHeatKernel hn ht).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using (hbd t ⟨le_rfl, le_rfl⟩ w).2.2.2)

/-- Pointwise time differentiability $\partial_t (S_{\mathbf{H}}(t) v)(\eta) =
\Delta_{\mathbf{H}} (S_{\mathbf{H}}(t) v)(\eta)$ for $t > 0$ and $v \in C_0(\mathbf{H}_n)$. -/
theorem hasDerivAt_heisenbergHeatSemigroup {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n) :
    HasDerivAt (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn s v η)
      (subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t v) η) t := by
  let t₁ : ℝ := t / 2
  let t₂ : ℝ := t + 1
  have ht₁ : 0 < t₁ := by positivity
  have ht₁₂ : t₁ ≤ t₂ := by dsimp [t₁, t₂]; linarith
  have ht_mem : t ∈ Ioo t₁ t₂ := ⟨by dsimp [t₁]; linarith, by dsimp [t₂]; linarith⟩
  obtain ⟨B, _, hbd⟩ := exists_uniform_bound_heisenbergHeatKernel_derivs hn ht₁ ht₁₂
  have hL_int : (homDimNat n : ℝ) < ((2 * n + 4 : ℕ) : ℝ) := by
    change ((2 * n + 2 : ℕ) : ℝ) < ((2 * n + 4 : ℕ) : ℝ); push_cast; linarith
  have hint_dom : Integrable (fun ξ : HeisenbergGroupN n ↦
      (‖v‖ * B) * (1 + koranyiNorm (ξ⁻¹ * η)) ^ (-((2 * n + 4 : ℕ) : ℝ))) := by
    rw [show (fun ξ ↦ (‖v‖ * B) * (1 + koranyiNorm (ξ⁻¹ * η)) ^ (-((2 * n + 4 : ℕ) : ℝ))) =
      fun ξ ↦ (‖v‖ * B) * (1 + koranyiNorm (η⁻¹ * ξ)) ^ (-((2 * n + 4 : ℕ) : ℝ)) from
        funext fun ξ ↦ by congr 2; rw [← koranyiNorm_inv (ξ⁻¹ * η), mul_inv_rev, inv_inv]]
    exact ((integrable_one_add_koranyiNorm_neg_rpow hL_int).comp_mul_left η⁻¹).const_mul (‖v‖ * B)
  let F : ℝ → HeisenbergGroupN n → ℝ := fun s ξ ↦ v ξ * heisenbergHeatKernel n s (ξ⁻¹ * η)
  let F' : ℝ → HeisenbergGroupN n → ℝ :=
    fun s ξ ↦ v ξ * subLaplacian (heisenbergHeatKernel n s) (ξ⁻¹ * η)
  have hF_meas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (F s) volume := fun s hs ↦
    ((map_continuous v).mul (((continuousOn_heisenbergHeatKernel_prod hn).comp_continuous
      (continuous_const.prodMk (continuous_inv.mul continuous_const)) fun _ ↦
        ⟨ht₁.trans hs.1, trivial⟩))).aestronglyMeasurable
  have hF_int : Integrable (F t) :=
    hint_dom.mono' (hF_meas t ht_mem) (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_zeroAtInfty_le_norm_hr v ξ)
        (hbd t ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩ (ξ⁻¹ * η)).1
        (abs_nonneg _) (norm_nonneg v)).trans_eq (by ring))
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    ((map_continuous v).mul ((continuous_subLaplacian_heisenbergHeatKernel hn ht).comp
      (continuous_inv.mul continuous_const))).aestronglyMeasurable
  have hF_deriv : ∀ ξ : HeisenbergGroupN n, ∀ s ∈ Ioo t₁ t₂,
      HasDerivAt (fun u ↦ F u ξ) (F' s ξ) s := fun ξ s hs ↦ by
    have hs_pos : 0 < s := ht₁.trans hs.1
    have hd := (((contDiffOn_heisenbergHeatKernel_time hn (ξ⁻¹ * η)).contDiffAt
      (Ioi_mem_nhds hs_pos)).differentiableAt (by simp)).hasDerivAt
    rw [heatEq_heisenbergHeatKernel hn hs_pos (ξ⁻¹ * η)] at hd
    exact hd.const_mul (v ξ)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds ht_mem.1 ht_mem.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht_mem.1 ht_mem.2) hF_meas) hF_int hF'_meas
    (Eventually.of_forall fun ξ s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_zeroAtInfty_le_norm_hr v ξ)
        (hbd s (Ioo_subset_Icc_self hs) (ξ⁻¹ * η)).2.2.2
        (abs_nonneg _) (norm_nonneg v)).trans_eq (by ring))
    hint_dom (Eventually.of_forall hF_deriv)).2
  have hev : (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn s v η) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∫ ξ : HeisenbergGroupN n, F s ξ := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    rw [heisenbergHeatSemigroupZeroAtInfty_apply,
      heisenbergHeatSemigroup_eq_heisenbergConv (ht₁.trans hs.1), heisenbergConv_eq_right]
  have hint_eq : (∫ ξ : HeisenbergGroupN n, F' t ξ) =
      subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t v) η := by
    have heq_f : (heisenbergHeatSemigroupZeroAtInfty n hn t v : HeisenbergGroupN n → ℝ) =
        heisenbergHeatSemigroup n t v :=
      funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn t v ζ
    rw [heq_f, (contDiff_heisenbergHeatSemigroup_space hn ht v η).2]
  exact (hderiv_int.congr_of_eventuallyEq hev).congr_deriv hint_eq

end HeatRegularity

end Papers.arxiv_2507_16411
