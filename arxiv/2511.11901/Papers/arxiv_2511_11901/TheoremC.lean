module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11901.InballSymmetry
public import Papers.arxiv_2511_11901.MixedAreaVoronoi
public import Papers.arxiv_2511_11901.MixedVolumeTelescoping
public import Papers.arxiv_2511_11901.TheoremA

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theorem C: Intrinsic Volumes and Lemma 5.2 Repair

Unconditional Theorem C for $j \in \{1, n\}$ across all $n \ge 2$ and in $\mathbb{R}^2$ for
$1 \le j \le 2$, unconditional $s = 1$ Lemma 5.2, sharp biconditional repair of Lemma 5.2
(`\label{Claim:1}`) and Theorem C (`\label{Thm:MainSym}`) under central touching symmetry
`IsInballTouchCentral K`, and the $V_0(K) = 1 \neq \kappa_n$ normalization witness for K. Drach
and K. Tatarko, *A solution to Bezdek's conjecture* (`arXiv:2511.11901`, Section 1 lines 254–266
and Section 5 lines 540–652) under standard Lean axioms.

## Main declarations

- `claim_one_s_eq_one_and_eq_iff`, `claim_one_repaired`.
- `reverse_inradius_intrinsicVolume_finTwo`, `reverse_inradius_intrinsicVolume_one_or_dim`,
  `reverse_inradius_intrinsicVolume_sym`.
- `intrinsicVolume_zero_ne_unitBallVol_finTwo`.

## Source correspondence

Source paper: `BezdekConjecture.tex`, Theorem C
(`\label{Thm:MainSym}`, lines 256–265), Section 5.1 (`\label{Claim:1}`, lines 540–582),
Section 2 lines 210 & 300 ($V_0(K) = 1 \neq \kappa_n$).
-/
public section
noncomputable section

open ConvexBody (unitBall mixedVolume mixedAreaMeasure areaMeasure consBody consTail)
open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

/-! ### Section 1: Lemma 5.2 Repair and Theorem C -/

section TheoremCProof

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "B₁" => ConvexBody.unitBall n

/-- **Unconditional $s = 1$ case of Lemma 5.2 (`\label{Claim:1}`)**: for `2 ≤ n`, `0 < lam`, a
$\lambda$-convex body `K` and a $\lambda$-convex lens `L` with `inradius K = inradius L`, we have
`V(K, B_{n-1}) ≤ V(L, B_{n-1})`, with equality iff `IsLambdaLens lam K`. -/
theorem claim_one_s_eq_one_and_eq_iff (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K L : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L)
    (hinr : inradius K = inradius L) :
    mixedVolume (mixedBlockTuple K L 1 0) ≤ mixedVolume (mixedBlockTuple K L 0 1) ∧
      (mixedVolume (mixedBlockTuple K L 1 0) = mixedVolume (mixedBlockTuple K L 0 1) ↔
        IsLambdaLens lam K) := by
  have hK_mv : mixedVolume (mixedBlockTuple K L 1 0) = K.quermassintegralMixed (n - 1) :=
    mixedVolume_mixedBlockTuple_zero_right K L (by omega)
  have hL_mv : mixedVolume (mixedBlockTuple K L 0 1) = L.quermassintegralMixed (n - 1) :=
    mixedVolume_mixedBlockTuple_zero_left K L (by omega)
  have hc : 0 < (Nat.choose n 1 : ℝ) / ConvexBody.unitBallVol (n - 1) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (ConvexBody.unitBallVol_pos _)
  obtain ⟨hle, heq⟩ := reverse_inradius_meanWidth hn hlam hK hL hinr
  rw [ConvexBody.intrinsicVolume_def, ConvexBody.intrinsicVolume_def] at hle heq
  rw [hK_mv, hL_mv]
  exact ⟨(mul_le_mul_iff_right₀ hc).mp hle,
    ((mul_right_inj' hc.ne').symm.trans heq)⟩

private lemma exists_mem_interior_lensBody_notMem {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) (p : S₁)
    {M₁ : ConvexBody E}
    (hM₁_sub : M₁ ≤ lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm))
    (hne : M₁ ≠ lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)) :
    ∃ z : E, z ∈ interior (lensBody 1 0 p r zero_lt_one hr0
      (hr.trans_eq (div_one (1 : ℝ)).symm) : Set E) ∧ z ∉ M₁ := by
  let Lp := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
  by_contra hall; push Not at hall
  have hball0 : Metric.closedBall (0 : E) r ⊆ (Lp : Set E) :=
    closedBall_subset_lensBody zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm) 0 p
  have hint_pt (y : E) (hy : y ∈ (Lp : Set E)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
      (1 - t) • y ∈ interior (Lp : Set E) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds ((1 - t) • y) (mul_pos ht0 hr0)) ?_
    intro x hx
    let w : E := t⁻¹ • (x - (1 - t) • y)
    have hw : w ∈ (Lp : Set E) := hball0 <| Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht0).le,
        inv_mul_le_iff₀ ht0, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hx).le
    have hcombo : (1 - t) • y + t • w = x := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
    exact hcombo ▸ Lp.convex hy hw (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  have hLp_sub : Lp ≤ M₁ := fun y hy ↦ by
    let seq : ℕ → E := fun k ↦ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) • y
    have hseq_mem (k : ℕ) : seq k ∈ (M₁ : Set E) := hall (seq k) <| hint_pt y hy
      (by positivity) ((div_lt_one (by positivity)).mpr (by push_cast; linarith))
    have htend : Tendsto seq atTop (𝓝 y) := by
      have hdiv : Tendsto (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      simpa only [seq, one_smul] using hsub.smul_const y
    exact M₁.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq_mem)
  exact hne (le_antisymm hM₁_sub hLp_sub)

private lemma setIntegral_lt_of_cap_point_notMem (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (p q u₀ : S₁) {M₁ : ConvexBody E}
    (hM₁_sub : M₁ ≤ lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm))
    (hq_lens : lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm) =
      lensBody 1 0 q r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm))
    (hqu : 1 - r < ⟪u₀.1, q.1⟫)
    (hx_mem : -((1 - r) • q.1) + u₀.1 ∈
      lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm))
    (hx_not : -((1 - r) • q.1) + u₀.1 ∉ M₁) (s : ℕ) :
    let Lp := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    let μ := mixedAreaMeasure (lensBallTuple Lp s)
    ∫ u : S₁, M₁.innerSupportFun u.1 ∂μ < ∫ u : S₁, Lp.innerSupportFun u.1 ∂μ := by
  intro Lp μ
  let Lq := lensBody 1 0 q r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
  have hle_pt (u : S₁) : M₁.innerSupportFun u.1 ≤ Lp.innerSupportFun u.1 :=
    ConvexBody.le_iff_forall_innerSupportFun_sphere_le.mp hM₁_sub u
  have hlt_u₀ : M₁.innerSupportFun u₀.1 < Lp.innerSupportFun u₀.1 := by
    refine lt_of_le_of_ne (hle_pt u₀) fun heq ↦ ?_
    obtain ⟨y, hyM₁, hy_eq⟩ := M₁.exists_mem_inner_eq_innerSupportFun u₀.1
    have hx_le : ⟪-((1 - r) • q.1) + u₀.1, u₀.1⟫ ≤ Lp.innerSupportFun u₀.1 :=
      Lp.inner_le_innerSupportFun u₀.1 hx_mem
    have hy_ge : 1 ≤ ⟪y - (-((1 - r) • q.1)), u₀.1⟫ := by
      have h1 : ⟪-((1 - r) • q.1) + u₀.1, u₀.1⟫ ≤ ⟪y, u₀.1⟫ :=
        hx_le.trans (heq ▸ hy_eq).symm.le
      rw [inner_add_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow] at h1
      rw [inner_sub_left]; linarith
    have hy_ball : ‖y - (-((1 - r) • q.1))‖ ≤ 1 := by
      have hyLq : y ∈ (Lq : Set E) := by dsimp only [Lq]; rw [← hq_lens]; exact hM₁_sub hyM₁
      rw [coe_lensBody] at hyLq
      simpa [Metric.mem_closedBall, dist_eq_norm, zero_sub, div_one] using hyLq.2
    have hsq0 : ‖y - (-((1 - r) • q.1)) - u₀.1‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere u₀]
      nlinarith [norm_nonneg (y - (-((1 - r) • q.1)))]
    have hzero : y - (-((1 - r) • q.1)) - u₀.1 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    have hyx : y = -((1 - r) • q.1) + u₀.1 := by
      rw [← sub_eq_zero]; simpa only [sub_add_eq_sub_sub] using hzero
    exact hx_not (hyx ▸ hyM₁)
  set c : ℝ := (Lp.innerSupportFun u₀.1 - M₁.innerSupportFun u₀.1) / 2
  have hc_pos : 0 < c := half_pos (sub_pos.mpr hlt_u₀)
  let cont_supp (X : ConvexBody E) : Continuous fun u : S₁ ↦ X.innerSupportFun u.1 :=
    (ConvexBody.innerSupportFunOnSphere X).continuous.congr fun u ↦
      ConvexBody.innerSupportFunOnSphere_apply X u
  let V : Set S₁ := {u : S₁ | 1 - r < ⟪u.1, q.1⟫} ∩
    {u : S₁ | c < Lp.innerSupportFun u.1 - M₁.innerSupportFun u.1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).inter
      (isOpen_lt continuous_const ((cont_supp Lp).sub (cont_supp M₁)))
  have hu₀V : u₀ ∈ V := ⟨hqu, by
    change c < Lp.innerSupportFun u₀.1 - M₁.innerSupportFun u₀.1; dsimp only [c]; linarith⟩
  obtain ⟨ε, hε, hball_V⟩ := isOpen_iff.mp hV_open u₀ hu₀V
  let η : ℝ := min (1 / 2 : ℝ) (ε ^ 2 / 4)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hcap : {u : S₁ | 1 - η ≤ ⟪u.1, u₀.1⟫} ⊆ V := fun u hu ↦ hball_V <| Metric.mem_ball.mpr <|
    (sq_lt_sq₀ dist_nonneg hε.le).mp <| by
      change ‖u.1 - u₀.1‖ ^ 2 < ε ^ 2
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere u₀]
      nlinarith [show 1 - η ≤ ⟪u.1, u₀.1⟫ from hu, min_le_right (1 / 2 : ℝ) (ε ^ 2 / 4),
        sq_pos_of_pos hε]
  have hcap_r : {u : S₁ | 1 - η ≤ ⟪u.1, u₀.1⟫} ⊆ {u : S₁ | 1 - r ≤ ⟪u.1, q.1⟫} := fun u hu ↦
    (show 1 - r < ⟪u.1, q.1⟫ from (hcap hu).1).le
  obtain ⟨hbeq, hbp⟩ := integral_bump_mixedAreaMeasure_eq_toSphere hn hr0 hr q u₀ hη0 hcap_r s
  have hbump_pos : 0 < ∫ u : S₁, capBump u₀ η u.1 ∂μ := by
    have hμ : μ = mixedAreaMeasure (lensBallTuple Lq s) := by dsimp only [μ, Lp, Lq]; rw [hq_lens]
    rw [hμ, hbeq]; exact hbp
  have hint (X : ConvexBody E) : Integrable (fun u : S₁ ↦ X.innerSupportFun u.1) μ :=
    let _ : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    (cont_supp X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_bump : Integrable (fun u : S₁ ↦ capBump u₀ η u.1) μ :=
    let _ : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let hmax : Continuous fun u : S₁ ↦ max (0 : ℝ) (⟪u.1, u₀.1⟫ - (1 - η)) :=
      continuous_const.max ((continuous_subtype_val.inner continuous_const).sub continuous_const)
    let hc0 : Continuous fun u : S₁ ↦ capBump u₀ η u.1 := (hmax.pow 3).congr fun u ↦ by
      simp [capBump_apply, ne_zero_of_mem_sphere one_ne_zero u, norm_eq_of_mem_sphere u]
    hc0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlow (u : S₁) : c * capBump u₀ η u.1 ≤ Lp.innerSupportFun u.1 - M₁.innerSupportFun u.1 := by
    have hcb : capBump u₀ η u.1 = max 0 (⟪u.1, u₀.1⟫ - (1 - η)) ^ 3 := by
      simp [capBump_apply, ne_zero_of_mem_sphere one_ne_zero u, norm_eq_of_mem_sphere u]
    by_cases hcp : 1 - η ≤ ⟪u.1, u₀.1⟫
    · have hle1 : capBump u₀ η u.1 ≤ 1 := by
        rw [hcb]
        have hcs := real_inner_le_norm u.1 u₀.1
        rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere u₀, mul_one] at hcs
        exact pow_le_one₀ (le_max_left 0 _) (max_le zero_le_one (by linarith))
      have hnn : 0 ≤ capBump u₀ η u.1 := by rw [hcb]; exact pow_nonneg (le_max_left 0 _) 3
      have hc_lt : c < Lp.innerSupportFun u.1 - M₁.innerSupportFun u.1 := (hcap hcp).2
      nlinarith [hc_lt]
    · rw [hcb, max_eq_left (by linarith [not_le.mp hcp]), zero_pow (by decide : 3 ≠ 0), mul_zero]
      exact sub_nonneg.mpr (hle_pt u)
  have hint_low : c * ∫ u : S₁, capBump u₀ η u.1 ∂μ ≤
      ∫ u : S₁, (Lp.innerSupportFun u.1 - M₁.innerSupportFun u.1) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hint_bump.const_mul c) ((hint Lp).sub (hint M₁)) hlow
  rw [integral_sub (hint Lp) (hint M₁)] at hint_low
  linarith [mul_pos hc_pos hbump_pos]

private lemma setIntegral_lt_of_ssubset_lensBody (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (p : S₁) {M₁ : ConvexBody E}
    (hM₁_sub : M₁ ≤ lensBody 1 0 p r zero_lt_one hr0 (hr1.le.trans_eq (div_one (1 : ℝ)).symm))
    (hne : M₁ ≠ lensBody 1 0 p r zero_lt_one hr0 (hr1.le.trans_eq (div_one (1 : ℝ)).symm))
    (s : ℕ) :
    let Lp := lensBody 1 0 p r zero_lt_one hr0 (hr1.le.trans_eq (div_one (1 : ℝ)).symm)
    let μ := mixedAreaMeasure (lensBallTuple Lp s)
    ∫ u : S₁, M₁.innerSupportFun u.1 ∂μ < ∫ u : S₁, Lp.innerSupportFun u.1 ∂μ := by
  intro Lp μ
  obtain ⟨z, hz_int, hz_not⟩ := exists_mem_interior_lensBody_notMem hr0 hr1.le p hM₁_sub hne
  have hz_balls : ‖z - (1 - r) • p.1‖ < 1 ∧ ‖z + (1 - r) • p.1‖ < 1 := by
    change z ∈ interior (Lp : Set E) at hz_int
    rw [coe_lensBody, div_one, zero_add, zero_sub, interior_inter,
      interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero] at hz_int
    simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz_int
  set α : ℝ := ⟪z, p.1⟫
  let w : E := z - α • p.1
  have hwp : ⟪w, p.1⟫ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p,
      one_pow, mul_one, sub_self]
  have hdecomp (c : ℝ) : ‖c • p.1 + w‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm w p.1, hwp, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere p, one_pow,
      mul_one]
  have ha1 : (α + (1 - r)) ^ 2 + ‖w‖ ^ 2 < 1 := by
    have h1 : z + (1 - r) • p.1 = (α + (1 - r)) • p.1 + w := by dsimp only [w]; module
    rw [← hdecomp, ← h1]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_norm]; exact hz_balls.2)
  have ha2 : (α - (1 - r)) ^ 2 + ‖w‖ ^ 2 < 1 := by
    have h2 : z - (1 - r) • p.1 = (α - (1 - r)) • p.1 + w := by dsimp only [w]; module
    rw [← hdecomp, ← h2]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_norm]; exact hz_balls.1)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hw_lt : (1 - r) ^ 2 + ‖w‖ ^ 2 < 1 := by
    rcases le_total 0 α with hα | hα
    · nlinarith [sq_le_sq' (by linarith) (by linarith : 1 - r ≤ α + (1 - r))]
    · nlinarith [sq_le_sq' (by linarith) (by linarith : 1 - r ≤ (1 - r) - α)]
  set s₀ : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have hs₀_sq : s₀ ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (1 - r)])
  have hs₀_gt : 1 - r < s₀ := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs₀_nn : 0 ≤ s₀ := Real.sqrt_nonneg _
  let u₁ : S₁ := ⟨s₀ • p.1 + w, by
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [hdecomp, hs₀_sq, sub_add_cancel, one_pow])⟩
  let u₂ : S₁ := ⟨s₀ • (-p : S₁).1 + w, by
    have hdecomp_neg : ‖s₀ • (-p : S₁).1 + w‖ ^ 2 = s₀ ^ 2 + ‖w‖ ^ 2 := by
      have heq : s₀ • (-p : S₁).1 + w = (-s₀) • p.1 + w := by rw [coe_neg_sphere]; module
      rw [heq, hdecomp]; ring
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [hdecomp_neg, hs₀_sq, sub_add_cancel, one_pow])⟩
  let x₁ : E := -((1 - r) • p.1) + u₁.1
  let x₂ : E := -((1 - r) • (-p : S₁).1) + u₂.1
  have hx₁_mem : x₁ ∈ Lp := by
    rw [mem_lensBody, zero_add, zero_sub, div_one, dist_eq_norm, dist_eq_norm,
      show x₁ - -((1 - r) • p.1) = u₁.1 by dsimp only [x₁]; abel,
      norm_eq_of_mem_sphere u₁,
      show x₁ - (1 - r) • p.1 = (s₀ - 2 * (1 - r)) • p.1 + w by dsimp only [x₁, u₁]; module]
    refine ⟨?_, le_rfl⟩
    rw [← sq_le_one_iff₀ (norm_nonneg _), hdecomp]
    nlinarith [mul_pos h1mr (sub_pos.mpr hs₀_gt)]
  have hx₂_mem : x₂ ∈ Lp := by
    rw [mem_lensBody, zero_add, zero_sub, div_one, dist_eq_norm, dist_eq_norm]
    have hx₂_eq : x₂ = ((1 - r) - s₀) • p.1 + w := by
      dsimp only [x₂, u₂]; rw [coe_neg_sphere]; module
    refine ⟨?_, ?_⟩
    · rw [show x₂ - (1 - r) • p.1 = (-s₀) • p.1 + w by rw [hx₂_eq]; module,
        ← sq_le_one_iff₀ (norm_nonneg _), hdecomp, neg_sq, hs₀_sq, sub_add_cancel]
    · rw [← sq_le_one_iff₀ (norm_nonneg _),
        show x₂ - -((1 - r) • p.1) = (2 * (1 - r) - s₀) • p.1 + w by rw [hx₂_eq]; module, hdecomp]
      nlinarith [mul_pos h1mr (sub_pos.mpr hs₀_gt)]
  have hα_hi : α < s₀ - (1 - r) := by
    have h1 := abs_lt_of_sq_lt_sq' (by linarith : (α + (1 - r)) ^ 2 < s₀ ^ 2) hs₀_nn
    linarith [h1.2]
  have hα_lo : (1 - r) - s₀ < α := by
    have h2 := abs_lt_of_sq_lt_sq' (by linarith : (α - (1 - r)) ^ 2 < s₀ ^ 2) hs₀_nn
    linarith [h2.1]
  have hden : 0 < 2 * (s₀ - (1 - r)) := by linarith
  let β : ℝ := (α - ((1 - r) - s₀)) / (2 * (s₀ - (1 - r)))
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hden.le
  have hβ1 : 0 ≤ 1 - β := by
    rw [sub_nonneg, div_le_one hden]; linarith
  have hcombo : (1 - β) • x₂ + β • x₁ = z := by
    have hx₁' : x₁ = (s₀ - (1 - r)) • p.1 + w := by dsimp only [x₁, u₁]; module
    have hx₂' : x₂ = ((1 - r) - s₀) • p.1 + w := by
      dsimp only [x₂, u₂]; rw [coe_neg_sphere]; module
    rw [hx₁', hx₂']
    have hcoeff : (1 - β) * ((1 - r) - s₀) + β * (s₀ - (1 - r)) = α := by
      dsimp only [β]; field_simp [hden.ne']; ring
    calc (1 - β) • (((1 - r) - s₀) • p.1 + w) + β • ((s₀ - (1 - r)) • p.1 + w)
        = ((1 - β) * ((1 - r) - s₀) + β * (s₀ - (1 - r))) • p.1 + ((1 - β) + β) • w := by module
      _ = α • p.1 + w := by rw [hcoeff, sub_add_cancel, one_smul]
      _ = z := by dsimp only [w]; abel
  have hnot_both : x₁ ∉ M₁ ∨ x₂ ∉ M₁ := by
    by_contra hboth; push Not at hboth
    exact hz_not (hcombo ▸ M₁.convex hboth.2 hboth.1 hβ1 hβ0 (by ring))
  have hLp_neg : Lp = lensBody 1 0 (-p) r zero_lt_one hr0
      (hr1.le.trans_eq (div_one (1 : ℝ)).symm) := by
    apply SetLike.coe_injective; simp only [Lp, coe_lensBody, coe_neg_sphere, zero_add, zero_sub]
    rw [show (1 / 1 - r) • (-p.1) = -((1 / 1 - r) • p.1) by module, neg_neg, Set.inter_comm]
  rcases hnot_both with hx₁_not | hx₂_not
  · have hu₁p : 1 - r < ⟪u₁.1, p.1⟫ := by
      dsimp only [u₁]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere p, one_pow, mul_one, hwp, add_zero]; exact hs₀_gt
    exact setIntegral_lt_of_cap_point_notMem hn hr0 hr1.le p p u₁ hM₁_sub rfl hu₁p hx₁_mem
      hx₁_not s
  · have hu₂p : 1 - r < ⟪u₂.1, (-p : S₁).1⟫ := by
      dsimp only [u₂]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere (-p), one_pow, mul_one, coe_neg_sphere, inner_neg_right, hwp,
        neg_zero, add_zero]; exact hs₀_gt
    exact setIntegral_lt_of_cap_point_notMem hn hr0 hr1.le p (-p) u₂ hM₁_sub hLp_neg hu₂p
      hx₂_mem hx₂_not s

private lemma central_sub_lens_of_pole (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {M : ConvexBody E} (hM : IsLambdaConvexBody 1 M) (hcent : inballCenter M = 0)
    (hinr : inradius M = r) (hc : IsInballTouchCentral M) {p : S₁}
    (hp_fr : r • p.1 ∈ inballTouchSet M) :
    M ≤ lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm) := by
  have hnp_in := isInballTouchCentral_iff.mp hc (r • p.1) hp_fr
  rw [hcent, smul_zero, zero_sub, ← smul_neg] at hnp_in
  have hnp_fr : r • (-p : S₁).1 ∈ frontier (M : Set E) := by
    simpa only [coe_neg_sphere] using (mem_inballTouchSet.mp hnp_in).1
  have hball : Metric.closedBall (0 : E) r ⊆ (M : Set E) :=
    hcent ▸ hinr ▸ closedBall_inballCenter_subset (by omega) hM.1
  intro x hx; rw [mem_lensBody, zero_add, zero_sub, div_one, dist_eq_norm, dist_eq_norm]
  have h1 := subset_tangentBall_of_mem_frontier hn hr0 hr hM hball hnp_fr hx
  have h2 := subset_tangentBall_of_mem_frontier hn hr0 hr hM hball
    (mem_inballTouchSet.mp hp_fr).1 hx
  rw [Metric.mem_closedBall, dist_eq_norm, coe_neg_sphere, smul_neg, neg_smul, neg_neg] at h1
  rw [Metric.mem_closedBall, dist_eq_norm] at h2
  exact ⟨h1, neg_smul (1 - r) p.1 ▸ h2⟩

private lemma lensBody_zero_vadd_eq_self {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (o : E) (e : S₁) :
    lensBody lam o e r hlam hr0 hr = o +ᵥ lensBody lam 0 e r hlam hr0 hr := by
  apply SetLike.coe_injective
  have himg : o +ᵥ (lensBody lam 0 e r hlam hr0 hr : Set E) =
      (IsometryEquiv.addLeft o) '' (lensBody lam 0 e r hlam hr0 hr : Set E) := by
    ext x; simp only [Set.mem_vadd_set, Set.mem_image, IsometryEquiv.addLeft_apply, vadd_eq_add]
  rw [ConvexBody.coe_vadd, himg, coe_lensBody, coe_lensBody,
    Set.image_inter (IsometryEquiv.addLeft o).injective,
    (IsometryEquiv.addLeft o).image_closedBall, (IsometryEquiv.addLeft o).image_closedBall]
  simp [sub_eq_add_neg, add_comm]

private lemma lensBody_smul_eq {lam c r : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (hr' : c * r ≤ 1 / (lam / c)) (o : E) (e : S₁) :
    c • lensBody lam o e r hlam hr0 hr =
      lensBody (lam / c) (c • o) e (c * r) (div_pos hlam hc) (mul_pos hc hr0) hr' := by
  apply SetLike.coe_injective; rw [ConvexBody.coe_smul, coe_lensBody, coe_lensBody]
  have h1R : 1 / (lam / c) = c * (1 / lam) := by field_simp [hc.ne']
  have hc1 : c • (o + (1 / lam - r) • e.1) = c • o + (1 / (lam / c) - c * r) • e.1 := by
    rw [smul_add, smul_smul, h1R]; module
  have hc2 : c • (o - (1 / lam - r) • e.1) = c • o - (1 / (lam / c) - c * r) • e.1 := by
    rw [smul_sub, smul_smul, h1R]; module
  have hball (z : E) :
      c • Metric.closedBall z (1 / lam) = Metric.closedBall (c • z) (1 / (lam / c)) := by
    ext y; simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_eq_norm, h1R]
    refine ⟨fun ⟨w, hw, hwy⟩ ↦ hwy ▸ ?_, fun hy ↦ ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩⟩
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left hw hc.le
    · refine le_of_mul_le_mul_left ?_ hc
      have hsub : c • (c⁻¹ • y - z) = y - c • z := by rw [smul_sub, smul_inv_smul₀ hc.ne']
      calc c * ‖c⁻¹ • y - z‖ = ‖c • (c⁻¹ • y - z)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hc.le]
        _ = ‖y - c • z‖ := by rw [hsub]
        _ ≤ c * (1 / lam) := hy
  ext y; simp only [Set.mem_smul_set, Set.mem_inter_iff]
  refine ⟨fun ⟨w, ⟨hw1, hw2⟩, hwy⟩ ↦ ⟨?_, ?_⟩, fun ⟨hy1, hy2⟩ ↦ ⟨c⁻¹ • y, ⟨?_, ?_⟩,
      smul_inv_smul₀ hc.ne' y⟩⟩
  · rw [← hwy, ← hc1]; exact hball (o + (1 / lam - r) • e.1) ▸ ⟨w, hw1, rfl⟩
  · rw [← hwy, ← hc2]; exact hball (o - (1 / lam - r) • e.1) ▸ ⟨w, hw2, rfl⟩
  · have hm : c⁻¹ • y ∈ Metric.closedBall (o + (1 / lam - r) • e.1) (1 / lam) ↔
        y ∈ Metric.closedBall (c • (o + (1 / lam - r) • e.1)) (1 / (lam / c)) := by
      have hb := hball (o + (1 / lam - r) • e.1)
      have hin : c • (c⁻¹ • y) = y := smul_inv_smul₀ hc.ne' y
      constructor
      · intro h; rw [← hin]; exact hb ▸ Set.smul_mem_smul_set h
      · intro h; rw [← hb] at h; rcases h with ⟨z, hz, hzy⟩
        rwa [(smul_right_injective E hc.ne' (hzy.trans hin.symm)).symm]
    exact hm.mpr (hc1 ▸ hy1)
  · have hm : c⁻¹ • y ∈ Metric.closedBall (o - (1 / lam - r) • e.1) (1 / lam) ↔
        y ∈ Metric.closedBall (c • (o - (1 / lam - r) • e.1)) (1 / (lam / c)) := by
      have hb := hball (o - (1 / lam - r) • e.1)
      have hin : c • (c⁻¹ • y) = y := smul_inv_smul₀ hc.ne' y
      constructor
      · intro h; rw [← hin]; exact hb ▸ Set.smul_mem_smul_set h
      · intro h; rw [← hb] at h; rcases h with ⟨z, hz, hzy⟩
        rwa [(smul_right_injective E hc.ne' (hzy.trans hin.symm)).symm]
    exact hm.mpr (hc2 ▸ hy2)

private lemma claim_one_repaired_unit (hn : 2 ≤ n) {s t : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (ht : t < s) {M₁ M₂ : ConvexBody E} (hM₁ : IsLambdaConvexBody 1 M₁) (_hM₂ : IsLambdaLens 1 M₂)
    (hM_inr : inradius M₁ = inradius M₂) (hM_cent : inballCenter M₁ = 0)
    (hM_c : IsInballTouchCentral M₁)
    (hM_al : ∃ (p : S₁) (o₂ : E) (hr0 : 0 < inradius M₂) (hr : inradius M₂ ≤ 1 / 1),
      inradius M₁ • p.1 ∈ inballTouchSet M₁ ∧
        M₂ = lensBody 1 o₂ p (inradius M₂) zero_lt_one hr0 hr) :
    mixedVolume (mixedBlockTuple M₁ M₂ (s - t) t) ≤
        mixedVolume (mixedBlockTuple M₁ M₂ (s - t - 1) (t + 1)) ∧
      (mixedVolume (mixedBlockTuple M₁ M₂ (s - t) t) =
        mixedVolume (mixedBlockTuple M₁ M₂ (s - t - 1) (t + 1)) ↔ IsLambdaLens 1 M₁) ∧
      (M₁.intrinsicVolume s = M₂.intrinsicVolume s ↔ IsLambdaLens 1 M₁) := by
  obtain ⟨r0, hr_div1⟩ := inradius_pos_and_le_one_div hn zero_lt_one hM₁
  have hr1 : inradius M₁ ≤ 1 := by simpa using hr_div1
  obtain ⟨p, o₂, hr20, hr21, hp_fr, hM₂_eq⟩ := hM_al
  set r := inradius M₁
  have hM₂_vadd : M₂ = o₂ +ᵥ lensBody 1 0 p r zero_lt_one r0 hr_div1 := by
    rw [hM₂_eq, lensBody_zero_vadd_eq_self zero_lt_one hr20 hr21 o₂ p]
    congr 1; apply SetLike.coe_injective; simp [coe_lensBody, r, hM_inr]
  let Lp := lensBody 1 0 p r zero_lt_one r0 hr_div1
  have hLp_int : (interior (Lp : Set E)).Nonempty :=
    (isLambdaLens_lensBody zero_lt_one r0 hr_div1 0 p).1.1
  have hshift (a b : ℕ) : mixedVolume (mixedBlockTuple M₁ M₂ a b) =
      mixedVolume (mixedBlockTuple M₁ Lp a b) := by
    rw [hM₂_vadd]
    have heq : mixedBlockTuple M₁ (o₂ +ᵥ Lp) a b = fun i : Fin n ↦
        (if i.1 < a then (0 : E) else if i.1 < a + b then o₂ else 0) +ᵥ
          mixedBlockTuple M₁ Lp a b i := by
      funext i; simp only [mixedBlockTuple_apply]; split_ifs <;> simp
    rw [heq, ConvexBody.mixedVolume_vadd]
  have hall_eq (a b : ℕ) (hab : a + b = s) : mixedVolume (mixedBlockTuple Lp Lp a b) =
      mixedVolume (mixedBlockTuple Lp Lp 0 s) := by
    congr 1; funext i; simp only [mixedBlockTuple_apply, zero_add]
    by_cases hia : i.1 < a <;> by_cases his : i.1 < s
    · have hiab : i.1 < a + b := lt_of_lt_of_le hia (Nat.le_add_right a b)
      simp only [hia, his, hiab, ite_true, ite_false, Nat.not_lt_zero]
    · omega
    · have hiab : i.1 < a + b := hab ▸ his
      simp only [hia, his, hiab, ite_true, ite_false, Nat.not_lt_zero]
    · have hiab : ¬ i.1 < a + b := hab ▸ his
      simp only [hia, his, hiab, ite_false, Nat.not_lt_zero]
  rcases hr1.eq_or_lt with hreq | hr_lt1
  · obtain ⟨⟨oK, hK_ball⟩, hM₁_lens⟩ :=
      eq_closedBall_of_inradius_eq_one_div hn zero_lt_one hM₁ (by simpa using hreq)
    have hoK : oK = 0 :=
      (eq_inballCenter_of_closedBall_subset hn zero_lt_one hM₁
        (by rw [hK_ball, div_one]; exact hreq ▸ Subset.rfl)).trans hM_cent
    have hM₁_eq : M₁ = Lp := by
      apply SetLike.coe_injective; rw [hK_ball, hoK, coe_lensBody]
      ext x; simp [r, hreq, Metric.mem_closedBall, dist_eq_norm]
    have hmv_eq : mixedVolume (mixedBlockTuple M₁ M₂ (s - t) t) =
        mixedVolume (mixedBlockTuple M₁ M₂ (s - t - 1) (t + 1)) := by
      rw [hshift (s - t) t, hshift (s - t - 1) (t + 1), hM₁_eq,
        hall_eq (s - t) t (by omega), hall_eq (s - t - 1) (t + 1) (by omega)]
    have hvs_eq : M₁.intrinsicVolume s = M₂.intrinsicVolume s := by
      rw [hM₁_eq, hM₂_vadd, ConvexBody.intrinsicVolume_vadd]
    exact ⟨hmv_eq.le, ⟨fun _ ↦ hM₁_lens, fun _ ↦ hmv_eq⟩,
      ⟨fun _ ↦ hM₁_lens, fun _ ↦ hvs_eq⟩⟩
  · have hM₁_sub_Lp : M₁ ≤ Lp := central_sub_lens_of_pole hn r0 hr1 hM₁ hM_cent rfl hM_c hp_fr
    have htop_M₁ : mixedVolume (mixedBlockTuple M₁ Lp 1 (s - 1)) ≤
        mixedVolume (mixedBlockTuple M₁ Lp 0 s) := by
      refine ConvexBody.mixedVolume_mono fun i ↦ ?_
      simp only [mixedBlockTuple_apply, zero_add]
      by_cases hi0 : i.1 < 1
      · have his : i.1 < s := lt_of_lt_of_le hi0 hs1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi0 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _),
          ite_eq_left_iff.mpr fun h ↦ absurd his h]
        exact hM₁_sub_Lp
      · by_cases hi1 : i.1 < 1 + (s - 1)
        · have his : i.1 < s := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_left_iff.mpr fun h ↦ absurd hi1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _),
            ite_eq_left_iff.mpr fun h ↦ absurd his h]
        · have hns : ¬ i.1 < s := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi1,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _),
            ite_eq_right_iff.mpr fun h ↦ absurd h hns]
    have hstep : mixedVolume (mixedBlockTuple M₁ M₂ (s - t) t) ≤
        mixedVolume (mixedBlockTuple M₁ M₂ (s - t - 1) (t + 1)) := by
      rw [hshift (s - t) t, hshift (s - t - 1) (t + 1)]
      exact mixedVolume_step_le_of_top_step_le hn hM₁.1 hLp_int hsn ht htop_M₁
    have hlens_eq (hM₁_lens : IsLambdaLens 1 M₁) : M₁ = Lp := by
      obtain ⟨hr10, hr11, o₁, e₁, hM₁_eq_l⟩ :=
        exists_lensBody_of_isLambdaLens (by omega) zero_lt_one hM₁_lens
      have ho₁ : o₁ = 0 := by
        have h0 := hM_cent
        rwa [hM₁_eq_l, inballCenter_lensBody hn zero_lt_one hr10 hr11 o₁ e₁] at h0
      have hM₁_0 : M₁ = lensBody 1 0 e₁ r zero_lt_one r0 hr_div1 := by
        rw [hM₁_eq_l]; apply SetLike.coe_injective; simp [coe_lensBody, ho₁, r]
      have htouch1 := inballTouchSet_lensBody_of_lt hn zero_lt_one r0 hr_div1
        (by simpa using hr_lt1) 0 e₁
      rw [← hM₁_0] at htouch1
      have hp_in := hp_fr
      rw [htouch1] at hp_in
      simp only [zero_add, zero_sub, Set.mem_insert_iff, Set.mem_singleton_iff] at hp_in
      have hpe : p.1 = e₁.1 ∨ p.1 = -e₁.1 := hp_in.elim
        (fun h ↦ Or.inl (smul_right_injective E r0.ne' h))
        (fun h ↦ Or.inr (smul_right_injective E r0.ne' (h.trans (smul_neg r e₁.1).symm)))
      rw [hM₁_0]; apply SetLike.coe_injective; simp only [coe_lensBody, Lp]
      rcases hpe with hpe | hpe
      · rw [hpe]
      · have hsub1 : (0 : E) + (1 / 1 - r) • (-e₁.1) = (0 : E) - (1 / 1 - r) • e₁.1 := by module
        have hsub2 : (0 : E) - (1 / 1 - r) • (-e₁.1) = (0 : E) + (1 / 1 - r) • e₁.1 := by module
        rw [hpe, hsub1, hsub2, Set.inter_comm]
    refine ⟨hstep, ⟨fun heq_t ↦ ?_, fun hM₁_lens ↦ ?_⟩,
      ⟨fun hVs ↦ ?_, fun hM₁_lens ↦ ?_⟩⟩
    · have heq_t' : mixedVolume (mixedBlockTuple M₁ Lp (s - t) t) =
          mixedVolume (mixedBlockTuple M₁ Lp (s - t - 1) (t + 1)) := by
        rwa [← hshift (s - t) t, ← hshift (s - t - 1) (t + 1)]
      have hrat := claim_one_ratio_le_top_step hn hM₁.1 hLp_int hsn ht
      rw [heq_t', div_self (mixedVolume_mixedBlockTuple_pos hM₁.1 hLp_int (s - t - 1) (t + 1)).ne',
        one_le_div (mixedVolume_mixedBlockTuple_pos hM₁.1 hLp_int 0 s)] at hrat
      have heq_top : mixedVolume (mixedBlockTuple M₁ M₂ 1 (s - 1)) =
          mixedVolume (mixedBlockTuple M₁ M₂ 0 s) := by
        rw [hshift 1 (s - 1), hshift 0 s]; exact le_antisymm htop_M₁ hrat
      let C : Fin (n - 1) → ConvexBody E := lensBallTuple Lp s
      let μ := mixedAreaMeasure C
      have hmV_eq : mixedVolume (consBody M₁ C) = mixedVolume (consBody Lp C) := by
        have h1 : mixedVolume (consBody M₁ C) = mixedVolume (mixedBlockTuple M₁ Lp 1 (s - 1)) := by
          dsimp only [C]; rw [lensBallTuple_def, ← mixedVolume_mixedBlockTuple_one_left M₁ Lp hs1]
        have h2 : mixedVolume (consBody Lp C) = mixedVolume (mixedBlockTuple M₁ Lp 0 s) := by
          congr 1; funext k; rcases k with ⟨_ | m, hm⟩
          · rw [ConvexBody.consBody_zero (by omega), mixedBlockTuple_apply]
            simp [show 0 < s by omega]
          · rw [ConvexBody.consBody_add_one Lp C ⟨m, by omega⟩]
            simp only [C, lensBallTuple_apply, mixedBlockTuple_apply, zero_add]
            by_cases hm1 : m < s - 1
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h,
                ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _),
                ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m + 1 < s) h]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1,
                ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _),
                ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ m + 1 < s)]
        rw [h1, h2, ← hshift 1 (s - 1), ← hshift 0 s]; exact heq_top
      have hint_all : ∫ u : S₁, M₁.innerSupportFun u.1 ∂μ =
          ∫ u : S₁, Lp.innerSupportFun u.1 ∂μ := by
        have h1 := ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega : 1 ≤ n)
          M₁ C
        have h2 := ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega : 1 ≤ n)
          Lp C
        rw [hmV_eq, h2] at h1
        exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) h1.symm
      have hM₁_eq_Lp : M₁ = Lp := by
        by_contra hne
        exact hint_all.not_lt (setIntegral_lt_of_ssubset_lensBody hn r0 hr_lt1 p hM₁_sub_Lp hne s)
      exact hM₁_eq_Lp ▸ isLambdaLens_lensBody zero_lt_one r0 hr_div1 0 p
    · rw [hshift (s - t) t, hshift (s - t - 1) (t + 1), hlens_eq hM₁_lens,
        hall_eq (s - t) t (by omega), hall_eq (s - t - 1) (t + 1) (by omega)]
    · have hLp_vs : Lp.intrinsicVolume s = M₂.intrinsicVolume s := by
        rw [hM₂_vadd, ConvexBody.intrinsicVolume_vadd]
      have hM₁_eq_Lp : M₁ = Lp := by
        by_contra hne
        have hlt := intrinsicVolume_strictMono_of_ssubset hn hs1 hsn hLp_int hM₁_sub_Lp hne
        linarith
      exact hM₁_eq_Lp ▸ isLambdaLens_lensBody zero_lt_one r0 hr_div1 0 p
    · rw [hlens_eq hM₁_lens, hM₂_vadd, ConvexBody.intrinsicVolume_vadd]

/-- **Sharp repair of Lemma 5.2 (`\label{Claim:1}`)**: for `2 ≤ n`, `1 ≤ s ≤ n`, `0 < lam`,
`IsLambdaConvexBody lam K`, `IsLambdaLens lam L`, `inradius K = inradius L`, central touching
symmetry `IsInballTouchCentral K`, and `L` aligned to a touching point of `K` (or `r = 1 / lam`),
all block step inequalities
$V(\mathscr{K}_{s-t}, \mathscr{L}_t, \mathscr{B}_{n-s}) \le V(\mathscr{K}_{s-t-1},
\mathscr{L}_{t+1}, \mathscr{B}_{n-s})$
hold for $0 \le t < s$; equality in any step and equality in $V_s(K) = V_s(L)$ both hold if and
only if `IsLambdaLens lam K`. -/
theorem claim_one_repaired (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {s t : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (ht : t < s) {K L : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L)
    (hinr : inradius K = inradius L) (hc : IsInballTouchCentral K)
    (halign : ∃ (e : S₁) (oL : E) (hr0 : 0 < inradius L) (hr : inradius L ≤ 1 / lam),
      inballCenter K + inradius K • e.1 ∈ inballTouchSet K ∧
        L = lensBody lam oL e (inradius L) hlam hr0 hr) :
    mixedVolume (mixedBlockTuple K L (s - t) t) ≤
        mixedVolume (mixedBlockTuple K L (s - t - 1) (t + 1)) ∧
      (mixedVolume (mixedBlockTuple K L (s - t) t) =
        mixedVolume (mixedBlockTuple K L (s - t - 1) (t + 1)) ↔ IsLambdaLens lam K) ∧
      (K.intrinsicVolume s = L.intrinsicVolume s ↔ IsLambdaLens lam K) := by
  let oK := inballCenter K
  let K₀ : ConvexBody E := (-oK) +ᵥ K
  let M₁ : ConvexBody E := lam • K₀
  let M₂ : ConvexBody E := lam • L
  have hK₀ : IsLambdaConvexBody lam K₀ := (isLambdaConvexBody_vadd_iff (-oK) K).mpr hK
  have hM₁ : IsLambdaConvexBody 1 M₁ := (isLambdaConvexBody_smul_self_iff hlam K₀).mpr hK₀
  have hM₂ : IsLambdaLens 1 M₂ := by
    simpa only [div_self hlam.ne'] using (isLambdaLens_smul_iff hlam L).mpr hL
  have hK₀_cent : inballCenter K₀ = 0 := by
    rw [inballCenter_vadd hn hlam hK (-oK)]; dsimp only [oK]; abel
  have hM₁_cent : inballCenter M₁ = 0 := by
    rw [inballCenter_smul hn hlam hlam hK₀, hK₀_cent, smul_zero]
  have hM₁_inr : inradius M₁ = lam * inradius K := by
    rw [inradius_smul hlam K₀, inradius_vadd]
  have hM₂_inr : inradius M₂ = lam * inradius L := inradius_smul hlam L
  have hM_inr : inradius M₁ = inradius M₂ := by rw [hM₁_inr, hM₂_inr, hinr]
  have hM₁_c : IsInballTouchCentral M₁ :=
    ((inballSymmetry_smul hn hlam hlam hK₀).2.2.2).mpr
      (((inballSymmetry_vadd hn hlam hK (-oK)).2.2.2).mpr hc)
  have hM_al : ∃ (p : S₁) (o₂ : E) (hr0 : 0 < inradius M₂) (hr : inradius M₂ ≤ 1 / 1),
      inradius M₁ • p.1 ∈ inballTouchSet M₁ ∧
        M₂ = lensBody 1 o₂ p (inradius M₂) zero_lt_one hr0 hr := by
    obtain ⟨e, oL, hr0, hr, hp_in, hL_eq⟩ := halign
    have hp_K₀ : inradius K • e.1 ∈ inballTouchSet K₀ := by
      rw [(inballSymmetry_vadd hn hlam hK (-oK)).1]
      refine ⟨oK + inradius K • e.1, hp_in, ?_⟩
      change -oK + (oK + inradius K • e.1) = inradius K • e.1; abel
    have hp_M₁ : inradius M₁ • e.1 ∈ inballTouchSet M₁ := by
      rw [hM₁_inr, mul_smul, (inballSymmetry_smul hn hlam hlam hK₀).1]
      exact Set.smul_mem_smul_set hp_K₀
    have hrM₂0 : 0 < inradius M₂ := hM₂_inr ▸ mul_pos hlam hr0
    have hrM₂1 : inradius M₂ ≤ 1 / 1 := by
      rw [hM₂_inr, div_one]
      exact (mul_le_mul_of_nonneg_left hr hlam.le).trans_eq (mul_one_div_cancel hlam.ne')
    refine ⟨e, lam • oL, hrM₂0, hrM₂1, hp_M₁, ?_⟩
    have hM₂_raw : M₂ = lam • lensBody lam oL e (inradius L) hlam hr0 hr := congrArg (lam • ·) hL_eq
    have hr' : lam * inradius L ≤ 1 / (lam / lam) := by
      rw [div_self hlam.ne', div_one]
      exact (mul_le_mul_of_nonneg_left hr hlam.le).trans_eq (mul_one_div_cancel hlam.ne')
    have hsc := lensBody_smul_eq hlam hlam hr0 hr hr' oL e
    apply SetLike.coe_injective; rw [congrArg SetLike.coe (hM₂_raw.trans hsc)]
    simp only [coe_lensBody, div_self hlam.ne', hM₂_inr]
  have hmv_K₀ (a b : ℕ) : mixedVolume (mixedBlockTuple K L a b) =
      mixedVolume (mixedBlockTuple K₀ L a b) := by
    have heq : mixedBlockTuple K₀ L a b = fun i : Fin n ↦
        (if i.1 < a then -oK else 0) +ᵥ mixedBlockTuple K L a b i := by
      funext i; simp only [mixedBlockTuple_apply]; split_ifs <;> simp [K₀]
    rw [heq, ConvexBody.mixedVolume_vadd]
  have hmv_M (a b : ℕ) (hab : a + b = s) : mixedVolume (mixedBlockTuple M₁ M₂ a b) =
      lam ^ s * mixedVolume (mixedBlockTuple K L a b) := by
    rw [hmv_K₀ a b]
    let c : Fin n → ℝ := fun i ↦ if i.1 < a + b then lam else 1
    have hsm : mixedBlockTuple M₁ M₂ a b = fun i : Fin n ↦
        c i • mixedBlockTuple K₀ L a b i := by
      funext i; simp only [mixedBlockTuple_apply, M₁, M₂, c]
      by_cases hia : i.1 < a
      · have hiab : i.1 < a + b := lt_of_lt_of_le hia (Nat.le_add_right a b)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hia h,
          ite_eq_left_iff.mpr fun h ↦ absurd hiab h,
          ite_eq_left_iff.mpr fun h ↦ absurd hia h]
      · by_cases hiab : i.1 < a + b
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_left_iff.mpr fun h ↦ absurd hiab h,
            ite_eq_left_iff.mpr fun h ↦ absurd hiab h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_left_iff.mpr fun h ↦ absurd hiab h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiab,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiab,
            ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiab]
          exact (one_smul ℝ _).symm
    have hprod : (∏ i : Fin n, c i) = lam ^ s := by
      let Sfin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < s
      have hcard : Sfin.card = s := by
        have hbij : Sfin = Finset.univ.image (Fin.castLE hsn) := by
          ext i; simp only [Sfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.ext_iff, Fin.val_castLE]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
        rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hsn), Finset.card_univ,
          Fintype.card_fin]
      calc ∏ i : Fin n, c i
          = ∏ i : Fin n, if i ∈ Sfin then lam else 1 := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp only [c, hab, Sfin, Finset.mem_filter, Finset.mem_univ, true_and]
        _ = ∏ _ ∈ Sfin, lam := by
              rw [← Finset.prod_filter]; congr 1; ext i; simp
        _ = lam ^ s := by rw [Finset.prod_const, hcard]
    rw [hsm, ConvexBody.mixedVolume_smul _ (fun i ↦ by dsimp only [c]; split_ifs <;> linarith),
      hprod]
  obtain ⟨hstep_M, htop_M, hVs_M⟩ :=
    claim_one_repaired_unit hn hs1 hsn ht hM₁ hM₂ hM_inr hM₁_cent hM₁_c hM_al
  have hpow_pos : 0 < lam ^ s := pow_pos hlam s
  have hM₁_lens_iff : IsLambdaLens 1 M₁ ↔ IsLambdaLens lam K := by
    have h1 : IsLambdaLens 1 (lam • K₀) ↔ IsLambdaLens lam K₀ := by
      simpa only [div_self hlam.ne'] using isLambdaLens_smul_iff (lam := lam) hlam K₀
    exact h1.trans (isLambdaLens_vadd_iff (-oK) K)
  refine ⟨?_, ⟨fun heq_t ↦ ?_, fun hK_lens ↦ ?_⟩, ⟨fun hVs ↦ ?_, fun hK_lens ↦ ?_⟩⟩
  · have h1 := hstep_M
    rw [hmv_M (s - t) t (by omega), hmv_M (s - t - 1) (t + 1) (by omega)] at h1
    exact (mul_le_mul_iff_right₀ hpow_pos).mp h1
  · have heq_M : mixedVolume (mixedBlockTuple M₁ M₂ (s - t) t) =
        mixedVolume (mixedBlockTuple M₁ M₂ (s - t - 1) (t + 1)) := by
      rw [hmv_M (s - t) t (by omega), hmv_M (s - t - 1) (t + 1) (by omega), heq_t]
    exact hM₁_lens_iff.mp (htop_M.mp heq_M)
  · have heq_M := htop_M.mpr (hM₁_lens_iff.mpr hK_lens)
    rw [hmv_M (s - t) t (by omega), hmv_M (s - t - 1) (t + 1) (by omega)] at heq_M
    exact mul_left_cancel₀ hpow_pos.ne' heq_M
  · have hM₁_Vs : M₁.intrinsicVolume s = M₂.intrinsicVolume s := by
      rw [show M₁ = lam • K₀ from rfl, show M₂ = lam • L from rfl,
        ConvexBody.intrinsicVolume_smul hsn hlam.le K₀,
        ConvexBody.intrinsicVolume_smul hsn hlam.le L, ConvexBody.intrinsicVolume_vadd, hVs]
    exact hM₁_lens_iff.mp (hVs_M.mp hM₁_Vs)
  · have hM₁_Vs := hVs_M.mpr (hM₁_lens_iff.mpr hK_lens)
    rw [show M₁ = lam • K₀ from rfl, show M₂ = lam • L from rfl,
      ConvexBody.intrinsicVolume_smul hsn hlam.le K₀,
      ConvexBody.intrinsicVolume_smul hsn hlam.le L, ConvexBody.intrinsicVolume_vadd] at hM₁_Vs
    exact mul_left_cancel₀ hpow_pos.ne' hM₁_Vs

private lemma exists_linearIsometryEquiv_sphere_eq (u v : S₁) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U u.1 = v.1 := by
  by_cases huv : u.1 = v.1
  · exact ⟨1, by rw [LinearIsometryEquiv.coe_one, id_eq, huv]⟩
  · exact ⟨(ℝ ∙ (u.1 - v.1))ᗮ.reflection,
      Submodule.reflection_sub ((norm_eq_of_mem_sphere u).trans (norm_eq_of_mem_sphere v).symm)⟩

/-- **Unconditional planar Theorem C**: in `ℝ²`, for any `1 ≤ j ≤ 2`, `0 < lam`, a
$\lambda$-convex body `K` and a $\lambda$-convex lens `L` with `inradius K = inradius L`, we have
`K.intrinsicVolume j ≤ L.intrinsicVolume j`, with equality iff `IsLambdaLens lam K`. -/
theorem reverse_inradius_intrinsicVolume_finTwo {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) {lam : ℝ}
    (hlam : 0 < lam) {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L) (hinr : inradius K = inradius L) :
    K.intrinsicVolume j ≤ L.intrinsicVolume j ∧
      (K.intrinsicVolume j = L.intrinsicVolume j ↔ IsLambdaLens lam K) := by
  have hj_eq : j = 1 ∨ j = 2 := by omega
  rcases hj_eq with rfl | rfl
  · exact reverse_inradius_meanWidth (by decide) hlam hK hL hinr
  · exact reverse_inradius_volume (by decide) hlam hK hL hinr

/-- **Unconditional endpoint cases of Theorem C (`j = 1` or `j = n`)**: for all `2 ≤ n`, `0 < lam`,
and any $\lambda$-convex body `K` and lens `L` with `inradius K = inradius L` (without symmetry
hypotheses), `K.intrinsicVolume j ≤ L.intrinsicVolume j` with equality iff `IsLambdaLens lam K`. -/
theorem reverse_inradius_intrinsicVolume_one_or_dim (hn : 2 ≤ n) {j : ℕ} (hj : j = 1 ∨ j = n)
    {lam : ℝ} (hlam : 0 < lam) {K L : ConvexBody E} (hK : IsLambdaConvexBody lam K)
    (hL : IsLambdaLens lam L) (hinr : inradius K = inradius L) :
    K.intrinsicVolume j ≤ L.intrinsicVolume j ∧
      (K.intrinsicVolume j = L.intrinsicVolume j ↔ IsLambdaLens lam K) := by
  rcases hj with rfl | rfl
  · exact reverse_inradius_meanWidth hn hlam hK hL hinr
  · exact reverse_inradius_volume hn hlam hK hL hinr

/-- **Theorem C (`\label{Thm:MainSym}`, sharp repair under `IsInballTouchCentral`)**: for `2 ≤ n`,
`1 ≤ j ≤ n`, `0 < lam`, a $\lambda$-convex body `K` with centrally symmetric touching set
`IsInballTouchCentral K`, and a $\lambda$-convex lens `L` with `inradius K = inradius L`, we have
`V_j(K) ≤ V_j(L)`, with equality iff `K` is a $\lambda$-convex lens. -/
theorem reverse_inradius_intrinsicVolume_sym (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {lam : ℝ} (hlam : 0 < lam) {K L : ConvexBody E} (hK : IsLambdaConvexBody lam K)
    (hL : IsLambdaLens lam L) (hinr : inradius K = inradius L) (hc : IsInballTouchCentral K) :
    K.intrinsicVolume j ≤ L.intrinsicVolume j ∧
      (K.intrinsicVolume j = L.intrinsicVolume j ↔ IsLambdaLens lam K) := by
  obtain ⟨hr0, hr1⟩ := inradius_pos_and_le_one_div hn hlam hK
  obtain ⟨x, hx_touch⟩ := inballTouchSet_nonempty hn hlam hK
  let oK := inballCenter K
  have hx_dist : ‖x - oK‖ = inradius K := by
    simpa only [dist_eq_norm] using (mem_inballTouchSet.mp hx_touch).2
  let eK : S₁ := ⟨(inradius K)⁻¹ • (x - oK), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), hx_dist,
      inv_mul_cancel₀ hr0.ne']⟩
  have heK_touch : oK + inradius K • eK.1 ∈ inballTouchSet K := by
    have hxy : oK + inradius K • eK.1 = x := by
      change oK + inradius K • ((inradius K)⁻¹ • (x - oK)) = x
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
    rwa [hxy]
  obtain ⟨hrL0, hrL1, oL, eL, hL_eq⟩ := exists_lensBody_of_isLambdaLens (by omega) hlam hL
  let L' : ConvexBody E := lensBody lam oL eK (inradius L) hlam hrL0 hrL1
  have hL'_lens : IsLambdaLens lam L' := isLambdaLens_lensBody hlam hrL0 hrL1 oL eK
  have hL'_inr : inradius L' = inradius L := inradius_lensBody (by omega) hlam hrL0 hrL1 oL eK
  have hL'_Vj : L'.intrinsicVolume j = L.intrinsicVolume j := by
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_sphere_eq eK eL
    have hL'_0 : L' = oL +ᵥ lensBody lam 0 eK (inradius L) hlam hrL0 hrL1 :=
      lensBody_zero_vadd_eq_self hlam hrL0 hrL1 oL eK
    have hL_0 : L = oL +ᵥ lensBody lam 0 eL (inradius L) hlam hrL0 hrL1 :=
      hL_eq.trans (lensBody_zero_vadd_eq_self hlam hrL0 hrL1 oL eL)
    have hmap : (lensBody lam 0 eK (inradius L) hlam hrL0 hrL1).map
        U.toLinearIsometry.toContinuousLinearMap =
        lensBody lam 0 eL (inradius L) hlam hrL0 hrL1 := by
      refine ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u ↦ ?_
      rw [innerSupportFun_map_linearIsometryEquiv]
      let B0 := lensBody lam 0 eK (inradius L) hlam hrL0 hrL1
      let B1 := lensBody lam 0 eL (inradius L) hlam hrL0 hrL1
      change B0.innerSupportFun (U.symm u.1) = B1.innerSupportFun u.1
      have hr1' : lam * inradius L ≤ 1 / (lam / lam) := by
        rw [div_self hlam.ne', div_one]
        exact (mul_le_mul_of_nonneg_left hrL1 hlam.le).trans_eq (mul_one_div_cancel hlam.ne')
      have hsc0 : lam • B0 =
          lensBody 1 0 eK (lam * inradius L) zero_lt_one (mul_pos hlam hrL0)
            (by rw [div_one]; exact hr1'.trans_eq (by rw [div_self hlam.ne', div_one])) := by
        rw [lensBody_smul_eq hlam hlam hrL0 hrL1 hr1' 0 eK]
        apply SetLike.coe_injective; simp [coe_lensBody, div_self hlam.ne']
      have hsc1 : lam • B1 =
          lensBody 1 0 eL (lam * inradius L) zero_lt_one (mul_pos hlam hrL0)
            (by rw [div_one]; exact hr1'.trans_eq (by rw [div_self hlam.ne', div_one])) := by
        rw [lensBody_smul_eq hlam hlam hrL0 hrL1 hr1' 0 eL]
        apply SetLike.coe_injective; simp [coe_lensBody, div_self hlam.ne']
      have hmult (X : ConvexBody E) (v : E) :
          (lam • X).innerSupportFun v = lam * X.innerSupportFun v :=
        ConvexBody.innerSupportFun_smul hlam.le X v
      apply mul_left_cancel₀ hlam.ne'
      rw [← hmult B0 (U.symm u.1), ← hmult B1 u.1, hsc0, hsc1]
      let u' : S₁ := ⟨U.symm u.1, by simp [norm_eq_of_mem_sphere u]⟩
      change (lensBody 1 0 eK _ _ _ _).innerSupportFun u'.1 =
        (lensBody 1 0 eL _ _ _ _).innerSupportFun u.1
      rw [innerSupportFun_lensBody_zero zero_lt_one _ _ eK u',
        innerSupportFun_lensBody_zero zero_lt_one _ _ eL u,
        Metric.antipodalDist_eq_arccos_abs_inner, Metric.antipodalDist_eq_arccos_abs_inner]
      have hin : ⟪u'.1, eK.1⟫ = ⟪u.1, eL.1⟫ := by
        dsimp only [u']; rw [← U.inner_map_map (U.symm u.1) eK.1, U.apply_symm_apply, hU]
      rw [hin]
    conv_lhs => rw [hL'_0, ConvexBody.intrinsicVolume_vadd]
    conv_rhs => rw [hL_0, ConvexBody.intrinsicVolume_vadd]
    rw [← hmap, ConvexBody.intrinsicVolume_linearIsometryEquiv]
  have halign : ∃ (e : S₁) (o₂ : E) (hr0' : 0 < inradius L') (hr' : inradius L' ≤ 1 / lam),
      inballCenter K + inradius K • e.1 ∈ inballTouchSet K ∧
        L' = lensBody lam o₂ e (inradius L') hlam hr0' hr' := by
    refine ⟨eK, oL, hL'_inr ▸ hrL0, hL'_inr ▸ hrL1, heK_touch, ?_⟩
    apply SetLike.coe_injective; simp [L', coe_lensBody, hL'_inr]
  have hL'_int : (interior (L' : Set E)).Nonempty := hL'_lens.1.1
  have htop_step : mixedVolume (mixedBlockTuple K L' 1 (j - 1)) ≤
      mixedVolume (mixedBlockTuple K L' 0 j) := by
    obtain ⟨hstep, _, _⟩ := claim_one_repaired hn hlam hj1 hjn (t := j - 1) (by omega) hK
      hL'_lens (hinr.trans hL'_inr.symm) hc halign
    simpa only [show j - (j - 1) = 1 by omega, show j - (j - 1) - 1 = 0 by omega,
      show j - 1 + 1 = j by omega] using hstep
  obtain ⟨hVj_le, _⟩ := intrinsicVolume_le_of_top_mixedVolume_le hn hj1 hjn hK.1 hL'_int htop_step
  have hVj_le' : K.intrinsicVolume j ≤ L.intrinsicVolume j := hL'_Vj ▸ hVj_le
  refine ⟨hVj_le', ⟨fun heq ↦ ?_, fun hK_lens ↦ ?_⟩⟩
  · have heq' : K.intrinsicVolume j = L'.intrinsicVolume j := heq.trans hL'_Vj.symm
    exact (claim_one_repaired hn hlam hj1 hjn (by omega : 0 < j) hK hL'_lens
      (hinr.trans hL'_inr.symm) hc halign).2.2.mp heq'
  · obtain ⟨hrK0, hrK1, oK', eK', hK_eq⟩ := exists_lensBody_of_isLambdaLens (by omega) hlam hK_lens
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_sphere_eq eK' eL
    have hK_0 : K = oK' +ᵥ lensBody lam 0 eK' (inradius K) hlam hrK0 hrK1 :=
      hK_eq.trans (lensBody_zero_vadd_eq_self hlam hrK0 hrK1 oK' eK')
    have hL_0 : L = oL +ᵥ lensBody lam 0 eL (inradius L) hlam hrL0 hrL1 :=
      hL_eq.trans (lensBody_zero_vadd_eq_self hlam hrL0 hrL1 oL eL)
    have hmap : (lensBody lam 0 eK' (inradius K) hlam hrK0 hrK1).map
        U.toLinearIsometry.toContinuousLinearMap =
        lensBody lam 0 eL (inradius L) hlam hrL0 hrL1 := by
      refine ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u ↦ ?_
      rw [innerSupportFun_map_linearIsometryEquiv]
      let B0 := lensBody lam 0 eK' (inradius K) hlam hrK0 hrK1
      let B1 := lensBody lam 0 eL (inradius L) hlam hrL0 hrL1
      change B0.innerSupportFun (U.symm u.1) = B1.innerSupportFun u.1
      have hrK1' : lam * inradius K ≤ 1 / (lam / lam) := by
        rw [div_self hlam.ne', div_one]
        exact (mul_le_mul_of_nonneg_left hrK1 hlam.le).trans_eq (mul_one_div_cancel hlam.ne')
      have hrL1' : lam * inradius L ≤ 1 / (lam / lam) := by
        rw [div_self hlam.ne', div_one]
        exact (mul_le_mul_of_nonneg_left hrL1 hlam.le).trans_eq (mul_one_div_cancel hlam.ne')
      have hsc0 : lam • B0 =
          lensBody 1 0 eK' (lam * inradius K) zero_lt_one (mul_pos hlam hrK0)
            (by rw [div_one]; exact hrK1'.trans_eq (by rw [div_self hlam.ne', div_one])) := by
        rw [lensBody_smul_eq hlam hlam hrK0 hrK1 hrK1' 0 eK']
        apply SetLike.coe_injective; simp [coe_lensBody, div_self hlam.ne']
      have hsc1 : lam • B1 =
          lensBody 1 0 eL (lam * inradius L) zero_lt_one (mul_pos hlam hrL0)
            (by rw [div_one]; exact hrL1'.trans_eq (by rw [div_self hlam.ne', div_one])) := by
        rw [lensBody_smul_eq hlam hlam hrL0 hrL1 hrL1' 0 eL]
        apply SetLike.coe_injective; simp [coe_lensBody, div_self hlam.ne']
      have hmult (X : ConvexBody E) (v : E) :
          (lam • X).innerSupportFun v = lam * X.innerSupportFun v :=
        ConvexBody.innerSupportFun_smul hlam.le X v
      apply mul_left_cancel₀ hlam.ne'
      rw [← hmult B0 (U.symm u.1), ← hmult B1 u.1, hsc0, hsc1]
      let u' : S₁ := ⟨U.symm u.1, by simp [norm_eq_of_mem_sphere u]⟩
      change (lensBody 1 0 eK' _ _ _ _).innerSupportFun u'.1 =
        (lensBody 1 0 eL _ _ _ _).innerSupportFun u.1
      rw [innerSupportFun_lensBody_zero zero_lt_one _ _ eK' u',
        innerSupportFun_lensBody_zero zero_lt_one _ _ eL u,
        Metric.antipodalDist_eq_arccos_abs_inner, Metric.antipodalDist_eq_arccos_abs_inner]
      have hin : ⟪u'.1, eK'.1⟫ = ⟪u.1, eL.1⟫ := by
        dsimp only [u']; rw [← U.inner_map_map (U.symm u.1) eK'.1, U.apply_symm_apply, hU]
      rw [hin, hinr]
    conv_lhs => rw [hK_0, ConvexBody.intrinsicVolume_vadd]
    conv_rhs => rw [hL_0, ConvexBody.intrinsicVolume_vadd]
    rw [← hmap, ConvexBody.intrinsicVolume_linearIsometryEquiv]

end TheoremCProof

/-! ### Section 2: Normalization Erratum ($V_0(K) = 1 \neq \kappa_n$) -/

section NormalizationErratum

/-- **Section 2 normalization discrepancy**: for `unitBall 2`, `\eqref{Eq:IntrVol}` yields
`V_0(K) = 1`, whereas `BezdekConjecture.tex` lines 210 & 300 state `V_0(K) = \kappa_n = \pi`. -/
theorem intrinsicVolume_zero_ne_unitBallVol_finTwo :
    (ConvexBody.unitBall 2).intrinsicVolume 0 = 1 ∧
      ConvexBody.unitBallVol 2 = Real.pi ∧
      (ConvexBody.unitBall 2).intrinsicVolume 0 ≠ ConvexBody.unitBallVol 2 := by
  have h0 : (ConvexBody.unitBall 2).intrinsicVolume 0 = 1 := ConvexBody.intrinsicVolume_zero _
  have hpi : ConvexBody.unitBallVol 2 = Real.pi := ConvexBody.unitBallVol_two
  refine ⟨h0, hpi, ?_⟩; rw [h0, hpi]; exact ne_of_lt (by linarith [Real.pi_gt_three])

end NormalizationErratum

end Papers.arxiv_2511_11901
end
