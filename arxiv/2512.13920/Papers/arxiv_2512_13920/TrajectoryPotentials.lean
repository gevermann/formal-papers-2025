module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13920.BatchMoments

/-!
# Primal-Dual Trajectory Potentials and `L²(μ)` Gap Integrability

Condition-number lower bound `ν ≤ L_f` from nontrivial dual suboptimality, `ν ≤ L_f` specialized
two-time-scale primal-dual telescoping `sum_grad_sq_le_of_primalDual_trajectory_of_le`, joint
continuity of `J` and `maxEnvelope J`, and `L¹(μ)` integrability of `envelopeGap` and
`dualSuboptGap` along `L²(μ)` trajectories.

## Main declarations

* `nu_le_Lf_of_exists_lt`: `ν ≤ L_f` (equivalently `1 ≤ κ`) whenever `∃ x y, J x y < P(x)`.
* `sum_grad_sq_le_of_primalDual_trajectory_of_le`: `T`-step telescoped deterministic trajectory
  bound with `α = 12 κ² (μx / μy)` under `ν ≤ L_f`.
* `integrable_norm_sq_of_memLp`, `continuous_maxEnvelope_of_cost`, `continuous_cost_of_assumption`,
  `integrable_envelopeGap_of_memLp`, `integrable_dualSuboptGap_of_memLp`: continuity and
  integrability bridges for `L²(μ)` iterates.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Sections 3.1–3.3, lines 1085–1141 and 1623–1663):
  Assumptions 1–2 and Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory Metric
open scoped RealInnerProductSpace

noncomputable section

private lemma hasLipschitzGrad_fst_local {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {L_f : ℝ} (hLf : 0 ≤ L_f)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (y : LocalVec d₂) :
    TauCeti.HasLipschitzGrad L_f (fun x ↦ J x y) (fun x ↦ gx x y) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hLf, fun x ↦ hdx x y, fun x₁ x₂ ↦ ?_⟩
  have hsq := hlip_x x₁ x₂ y y
  rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, ← mul_pow] at hsq
  nlinarith only [hsq, norm_nonneg (gx x₁ y - gx x₂ y), mul_nonneg hLf (norm_nonneg (x₁ - x₂))]

private lemma hasLipschitzGrad_snd_local {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f : ℝ} (hLf : 0 ≤ L_f)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (x : LocalVec d₁) :
    TauCeti.HasLipschitzGrad L_f (fun y ↦ J x y) (fun y ↦ gy x y) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hLf, fun y ↦ hdy x y, fun y₁ y₂ ↦ ?_⟩
  have hsq := hlip_y x x y₁ y₂
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, ← mul_pow] at hsq
  nlinarith only [hsq, norm_nonneg (gy x y₁ - gy x y₂), mul_nonneg hLf (norm_nonneg (y₁ - y₂))]

private lemma abs_sub_le_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad L f g)
    (u v : E) :
    |f u - f v| ≤ max ‖g u‖ ‖g v‖ * ‖u - v‖ + (L / 2) * ‖u - v‖ ^ 2 := by
  have h1 := (abs_le.1 (h.abs_sub_sub_inner_le v u)).2
  have h2 := (abs_le.1 (h.abs_sub_sub_inner_le u v)).2
  have hin1 : ⟪g v, u - v⟫ ≤ max ‖g u‖ ‖g v‖ * ‖u - v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hin2 : ⟪g u, v - u⟫ ≤ max ‖g u‖ ‖g v‖ * ‖u - v‖ := by
    rw [norm_sub_rev u v]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [← norm_sub_rev u v] at h2
  rw [abs_sub_le_iff]; constructor <;> linarith only [h1, h2, hin1, hin2]

/-- Under Assumption 1 and `L_f`-Lipschitz `gy`, strict dual suboptimality at a single point
forces `ν ≤ L_f` (equivalently `1 ≤ conditionNumber L_f ν`). -/
theorem nu_le_Lf_of_exists_lt {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hExists : ∃ x y, J x y < maxEnvelope J x) :
    ν ≤ L_f := by
  obtain ⟨x, y₀, hlt⟩ := hExists
  rcases (costFunctionAssumption_iff J gx gy ν).1 hCost with ⟨hν, _, hdy, hbdd, hpl, _⟩
  have hs_neg : TauCeti.HasLipschitzGrad L_f (fun y ↦ -J x y) (fun y ↦ -gy x y) :=
    (hasLipschitzGrad_snd_local hLf hdy hlip_y x).neg
  have hpl_neg : TauCeti.IsPolyakLojasiewicz ν (-Optimization.plMaxEnvelope J x)
      (fun y ↦ -J x y) (fun y ↦ -gy x y) := by
    rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨hν, fun y ↦ ⟨neg_le_neg (Optimization.le_plMaxEnvelope (hbdd x) y), ?_⟩⟩
    rw [norm_neg, show -J x y - -Optimization.plMaxEnvelope J x =
      Optimization.plMaxEnvelope J x - J x y by ring]
    exact hpl x y
  obtain ⟨yStar, hfStar, hgStar, hqg⟩ :=
    Optimization.exists_eq_and_half_mul_norm_sub_sq_le_of_isPolyakLojasiewicz hs_neg hpl_neg y₀
  have hupp := hs_neg.apply_le_add_inner_add_div_norm_sq yStar y₀
  rw [hfStar, hgStar, inner_zero_left, add_zero] at hupp
  have hgap_pos : 0 < Optimization.plMaxEnvelope J x - J x y₀ := by
    rw [← maxEnvelope_def]; exact sub_pos.2 hlt
  have hnorm_pos : 0 < ‖y₀ - yStar‖ ^ 2 := by
    by_contra! hle
    have h0 : ‖y₀ - yStar‖ = 0 := by nlinarith [norm_nonneg (y₀ - yStar)]
    have hy_eq : y₀ = yStar := sub_eq_zero.1 (norm_eq_zero.1 h0)
    rw [hy_eq] at hlt; linarith [neg_inj.1 hfStar, maxEnvelope_def J x]
  nlinarith only [hqg, hupp, hnorm_pos]

/-- **`T`-step telescoped primal-dual trajectory bound under `ν ≤ L_f`**: specializes
`sum_grad_sq_le_of_primalDual_trajectory` to `α = 12 * κ² * (μx / μy)`. -/
theorem sum_grad_sq_le_of_primalDual_trajectory_of_le {d₁ d₂ : ℕ}
    {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν μx μy : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 < L_f) (hνLf : ν ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy) (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * conditionNumber L_f ν ^ 2))
    {xSeq : ℕ → LocalVec d₁} {ySeq : ℕ → LocalVec d₂}
    {mxSeq : ℕ → LocalVec d₁} {mySeq : ℕ → LocalVec d₂} {T : ℕ}
    (hx_step : ∀ i < T, xSeq (i + 1) = xSeq i - μx • mxSeq i)
    (hy_step : ∀ i < T, ySeq (i + 1) = ySeq i + μy • mySeq i) :
    let α : ℝ := 12 * conditionNumber L_f ν ^ 2 * (μx / μy)
    (μx / 4) * ∑ i ∈ Finset.range T, (‖gx (xSeq i) (ySeq i)‖ ^ 2 + ‖gy (xSeq i) (ySeq i)‖ ^ 2) +
        (μx / 8) * ∑ i ∈ Finset.range T, ‖mxSeq i‖ ^ 2 +
        (α * μy / 8) * ∑ i ∈ Finset.range T, ‖mySeq i‖ ^ 2 ≤
      envelopeGap J (xSeq 0) + α * dualSuboptGap J (xSeq 0) (ySeq 0) +
        μx * ∑ i ∈ Finset.range T, ‖gx (xSeq i) (ySeq i) - mxSeq i‖ ^ 2 +
        (α * μy / 2) * ∑ i ∈ Finset.range T, ‖gy (xSeq i) (ySeq i) - mySeq i‖ ^ 2 := by
  dsimp only; set α : ℝ := 12 * conditionNumber L_f ν ^ 2 * (μx / μy)
  let Φ : ℕ → ℝ := fun i ↦ envelopeGap J (xSeq i) + α * dualSuboptGap J (xSeq i) (ySeq i)
  let G : ℕ → ℝ := fun i ↦ ‖gx (xSeq i) (ySeq i)‖ ^ 2 + ‖gy (xSeq i) (ySeq i)‖ ^ 2
  have hΦT_nn : 0 ≤ Φ T := add_nonneg (envelopeGap_nonneg hCost (xSeq T))
    (mul_nonneg (by positivity) (dualSuboptGap_nonneg hCost (xSeq T) (ySeq T)))
  have hpt : ∀ i ∈ Finset.range T, Φ (i + 1) - Φ i ≤ -(μx / 4) * G i - (μx / 8) * ‖mxSeq i‖ ^ 2 -
      (α * μy / 8) * ‖mySeq i‖ ^ 2 + μx * ‖gx (xSeq i) (ySeq i) - mxSeq i‖ ^ 2 +
      (α * μy / 2) * ‖gy (xSeq i) (ySeq i) - mySeq i‖ ^ 2 := fun i hi ↦ by
    have hiT : i < T := Finset.mem_range.1 hi
    dsimp only [Φ, G]; rw [hx_step i hiT, hy_step i hiT]
    exact primalDualPotential_step_le_of_le hCost hLf hνLf hlip_x hlip_y hμx_pos hμy_pos hμy_le
      hμx_le (xSeq i) (ySeq i) (mxSeq i) (mySeq i)
  have hsum := Finset.sum_le_sum hpt; rw [Finset.sum_range_sub Φ T] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  dsimp only [Φ] at hsum hΦT_nn; change (μx / 4) * ∑ i ∈ Finset.range T, G i + _ + _ ≤ _
  linarith only [hsum, hΦT_nn]

/-- Integrability of `‖f ·‖ ^ 2` for any `L²(μ)` map `f`. -/
theorem integrable_norm_sq_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  hf.integrable_norm_pow two_ne_zero

/-- Joint continuity of `maxEnvelope J` under Assumption 1 and `L_f`-Lipschitz `gx, gy`. -/
theorem continuous_maxEnvelope_of_cost {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    Continuous (maxEnvelope J) := by
  obtain ⟨yOpt, hyOpt, -⟩ := exists_maxEnvelope_maximizer hCost hLf hlip_y
  have hs := hasLipschitzGrad_maxEnvelope hCost hLf hlip_x hlip_y hyOpt
  rw [continuous_iff_continuousAt]
  intro x
  exact (hs.hasFDerivAt x).continuousAt

/-- Joint continuity of `J : LocalVec d₁ × LocalVec d₂ → ℝ` under Assumption 1 and
`L_f`-Lipschitz partial gradients `gx, gy`. -/
theorem continuous_cost_of_assumption {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    Continuous (fun p : LocalVec d₁ × LocalVec d₂ ↦ J p.1 p.2) := by
  rcases (costFunctionAssumption_iff J gx gy ν).1 hCost with ⟨_, hdx, hdy, _, _, _⟩
  rw [Metric.continuous_iff]
  rintro ⟨x₀, y₀⟩ ε hε
  set C : ℝ := ‖gx x₀ y₀‖ + ‖gy x₀ y₀‖ + 4 * L_f + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / (2 * C)), lt_min one_pos (div_pos hε (mul_pos two_pos hC_pos)), ?_⟩
  rintro ⟨x, y⟩ hdist
  have hx_lt : ‖x - x₀‖ < min 1 (ε / (2 * C)) := (norm_fst_le ((x, y) - (x₀, y₀))).trans_lt hdist
  have hy_lt : ‖y - y₀‖ < min 1 (ε / (2 * C)) := (norm_snd_le ((x, y) - (x₀, y₀))).trans_lt hdist
  have hx_le1 : ‖x - x₀‖ ≤ 1 := (hx_lt.trans_le (min_le_left _ _)).le
  have hy_le1 : ‖y - y₀‖ ≤ 1 := (hy_lt.trans_le (min_le_left _ _)).le
  have hlip_norm : ∀ {d : ℕ} {g : LocalVec d₁ → LocalVec d₂ → LocalVec d},
      (∀ a₁ a₂ b₁ b₂, ‖g a₁ b₁ - g a₂ b₂‖ ^ 2 ≤ L_f ^ 2 * (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2)) →
      ∀ a₁ a₂ b₁ b₂, ‖g a₁ b₁ - g a₂ b₂‖ ≤ L_f * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) := by
    intro d g hlg a₁ a₂ b₁ b₂
    have hsq := hlg a₁ a₂ b₁ b₂
    have hxy : 0 ≤ ‖a₁ - a₂‖ * ‖b₁ - b₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hrhs : L_f ^ 2 * (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2) ≤
        (L_f * (‖a₁ - a₂‖ + ‖b₁ - b₂‖)) ^ 2 := by nlinarith [sq_nonneg L_f]
    exact le_of_sq_le_sq (hsq.trans hrhs)
      (mul_nonneg hLf (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hgx_y : ‖gx x₀ y‖ ≤ ‖gx x₀ y₀‖ + L_f := by
    have h := hlip_norm hlip_x x₀ x₀ y y₀
    rw [sub_self, norm_zero, zero_add] at h
    have hmul := mul_le_mul_of_nonneg_left hy_le1 hLf
    linarith [norm_sub_norm_le (gx x₀ y) (gx x₀ y₀), h, hmul]
  have hgx_xy : ‖gx x y‖ ≤ ‖gx x₀ y₀‖ + 2 * L_f := by
    have h := hlip_norm hlip_x x x₀ y y₀
    linarith [norm_sub_norm_le (gx x y) (gx x₀ y₀), h,
      mul_le_mul_of_nonneg_left (add_le_add hx_le1 hy_le1) hLf]
  have hgy_y : ‖gy x₀ y‖ ≤ ‖gy x₀ y₀‖ + L_f := by
    have h := hlip_norm hlip_y x₀ x₀ y y₀
    rw [sub_self, norm_zero, zero_add] at h
    linarith [norm_sub_norm_le (gy x₀ y) (gy x₀ y₀), h, mul_le_mul_of_nonneg_left hy_le1 hLf]
  have hC_def : C = ‖gx x₀ y₀‖ + ‖gy x₀ y₀‖ + 4 * L_f + 1 := rfl
  have hJ1 : |J x y - J x₀ y| ≤ C * ‖x - x₀‖ := by
    have hs := abs_sub_le_of_hasLipschitzGrad (hasLipschitzGrad_fst_local hLf hdx hlip_x y) x x₀
    have hsq : ‖x - x₀‖ ^ 2 ≤ ‖x - x₀‖ := by nlinarith [norm_nonneg (x - x₀)]
    have hmax : max ‖gx x y‖ ‖gx x₀ y‖ ≤ ‖gx x₀ y₀‖ + 2 * L_f :=
      max_le hgx_xy (hgx_y.trans (by linarith))
    have h1 := mul_le_mul_of_nonneg_right hmax (norm_nonneg (x - x₀))
    have h2 := mul_le_mul_of_nonneg_left hsq (div_nonneg hLf zero_le_two)
    have hC1 : (‖gx x₀ y₀‖ + 2 * L_f + L_f / 2) * ‖x - x₀‖ ≤ C * ‖x - x₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (gy x₀ y₀)]) (norm_nonneg _)
    linarith [hs, h1, h2, hC1]
  have hJ2 : |J x₀ y - J x₀ y₀| ≤ C * ‖y - y₀‖ := by
    have hs := abs_sub_le_of_hasLipschitzGrad (hasLipschitzGrad_snd_local hLf hdy hlip_y x₀) y y₀
    have hsq : ‖y - y₀‖ ^ 2 ≤ ‖y - y₀‖ := by nlinarith [norm_nonneg (y - y₀)]
    have hmax : max ‖gy x₀ y‖ ‖gy x₀ y₀‖ ≤ ‖gy x₀ y₀‖ + L_f :=
      max_le hgy_y (le_add_of_nonneg_right hLf)
    have h1 := mul_le_mul_of_nonneg_right hmax (norm_nonneg (y - y₀))
    have h2 := mul_le_mul_of_nonneg_left hsq (div_nonneg hLf zero_le_two)
    have hC2 : (‖gy x₀ y₀‖ + L_f + L_f / 2) * ‖y - y₀‖ ≤ C * ‖y - y₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (gx x₀ y₀)]) (norm_nonneg _)
    linarith [hs, h1, h2, hC2]
  have hCx : C * ‖x - x₀‖ < ε / 2 := by
    have hlt := mul_lt_mul_of_pos_left (hx_lt.trans_le (min_le_right _ _)) hC_pos
    have hrhs : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC_pos.ne']
    linarith
  have hCy : C * ‖y - y₀‖ < ε / 2 := by
    have hlt := mul_lt_mul_of_pos_left (hy_lt.trans_le (min_le_right _ _)) hC_pos
    have hrhs : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC_pos.ne']
    linarith
  rw [Real.dist_eq]
  have htri : |J x y - J x₀ y₀| ≤ |J x y - J x₀ y| + |J x₀ y - J x₀ y₀| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (J x y - J x₀ y) (J x₀ y - J x₀ y₀)
  linarith

/-- Integrability of `envelopeGap J (x ·)` for any `L²(μ)` random vector `x` on a finite
measure space. -/
theorem integrable_envelopeGap_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : Ω → LocalVec d₁} (hx : MemLp x 2 μ) :
    Integrable (fun ω ↦ envelopeGap J (x ω)) μ := by
  obtain ⟨yOpt, hyOpt, -⟩ := exists_maxEnvelope_maximizer hCost hLf hlip_y
  have hs := hasLipschitzGrad_maxEnvelope hCost hLf hlip_x hlip_y hyOpt
  have hν : 0 < ν := ((costFunctionAssumption_iff J gx gy ν).1 hCost).1
  set L_P : ℝ := L_f + conditionNumber L_f ν * L_f
  set c₀ : ℝ := envelopeGap J 0
  set g₀ : LocalVec d₁ := gx 0 (yOpt 0)
  have hcont : Continuous (fun z ↦ envelopeGap J z) := by
    have heq : (fun z ↦ envelopeGap J z) = fun z ↦ maxEnvelope J z - optEnvelopeVal J :=
      funext (envelopeGap_def J)
    rw [heq]; exact (continuous_maxEnvelope_of_cost hCost hLf hlip_x hlip_y).sub continuous_const
  have haesm : AEStronglyMeasurable (fun ω ↦ envelopeGap J (x ω)) μ :=
    hcont.comp_aestronglyMeasurable hx.aestronglyMeasurable
  have hbound : Integrable (fun ω ↦ c₀ + ‖g₀‖ * ‖x ω‖ + (L_P / 2) * ‖x ω‖ ^ 2) μ :=
    ((integrable_const c₀).add ((hx.integrable one_le_two).norm.const_mul ‖g₀‖)).add
      ((hx.integrable_norm_pow two_ne_zero).const_mul (L_P / 2))
  refine Integrable.mono' hbound haesm (.of_forall fun ω ↦ ?_)
  have hupp := hs.apply_le_add_inner_add_div_norm_sq 0 (x ω)
  rw [sub_zero] at hupp
  have hin : ⟪g₀, x ω⟫ ≤ ‖g₀‖ * ‖x ω‖ := real_inner_le_norm g₀ (x ω)
  have hnn : 0 ≤ envelopeGap J (x ω) := envelopeGap_nonneg hCost (x ω)
  rw [Real.norm_of_nonneg hnn, envelopeGap_def, maxEnvelope_def]
  change Optimization.plMaxEnvelope J (x ω) - optEnvelopeVal J ≤ _
  have hc₀ : c₀ = Optimization.plMaxEnvelope J 0 - optEnvelopeVal J := by
    rw [← maxEnvelope_def, ← envelopeGap_def]
  linarith [hupp, hin, hc₀]

/-- Integrability of `dualSuboptGap J (x ·) (y ·)` for any `L²(μ)` random vectors `(x, y)` on
a finite measure space. -/
theorem integrable_dualSuboptGap_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {L_f ν : ℝ} (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : Ω → LocalVec d₁} {y : Ω → LocalVec d₂} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    Integrable (fun ω ↦ dualSuboptGap J (x ω) (y ω)) μ := by
  have hν : 0 < ν := ((costFunctionAssumption_iff J gx gy ν).1 hCost).1
  have hcont : Continuous (fun p : LocalVec d₁ × LocalVec d₂ ↦ dualSuboptGap J p.1 p.2) := by
    have heq : (fun p : LocalVec d₁ × LocalVec d₂ ↦ dualSuboptGap J p.1 p.2) =
        fun p ↦ maxEnvelope J p.1 - J p.1 p.2 := funext fun p ↦ dualSuboptGap_def J p.1 p.2
    rw [heq]
    exact ((continuous_maxEnvelope_of_cost hCost hLf hlip_x hlip_y).comp continuous_fst).sub
      (continuous_cost_of_assumption hCost hLf hlip_x hlip_y)
  have haesm : AEStronglyMeasurable (fun ω ↦ dualSuboptGap J (x ω) (y ω)) μ :=
    hcont.comp_aestronglyMeasurable (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable)
  have hgy_L2 : MemLp (fun ω ↦ gy (x ω) (y ω)) 2 μ := memLp_of_localLip_sq hLf hlip_y hx hy
  have hbound : Integrable (fun ω ↦ (2 * ν)⁻¹ * ‖gy (x ω) (y ω)‖ ^ 2) μ :=
    (hgy_L2.integrable_norm_pow two_ne_zero).const_mul ((2 * ν)⁻¹)
  refine Integrable.mono' hbound haesm (.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ dualSuboptGap J (x ω) (y ω) := dualSuboptGap_nonneg hCost (x ω) (y ω)
  rw [Real.norm_of_nonneg hnn]
  have hpl := two_mul_dualSuboptGap_le_norm_sq hCost (x ω) (y ω)
  have hpos : 0 < 2 * ν := mul_pos two_pos hν
  rw [← le_div_iff₀' hpos] at hpl
  linarith [hpl, div_eq_inv_mul (‖gy (x ω) (y ω)‖ ^ 2) (2 * ν)]

end

end Papers.arxiv_2512_13920
