module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11313.TreeEmbedding
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Varifold Orthogonality of Distinct Tree Edges (Lemmas 1 and 2)

This module formalizes Lemmas 1 and 2 of Section 4 of Maignant, Conrad, and von Tycowicz
(*Tree inference with varifold distances*, arXiv:2507.11313v1), together with the vertex-disjoint
edge case and the unified distinct-edge asymptotic orthogonality theorem in the joint small-scale
regime $\sigma_x, \sigma_t \to 0$ with $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$.

## Main declarations

* `Papers.arxiv_2507_11313.EmbeddedRootedTree.varifoldInner_adjacent_path_isLittleO`:
  **Lemma 1** — asymptotic varifold orthogonality of sequential edges
  $[x_i, x_j]$ and $[x_j, x_k]$ under Assumption 1.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.varifoldInner_branching_edges_isLittleO`:
  **Lemma 2** — asymptotic varifold orthogonality of branching edges $[x_i, x_j]$
  and $[x_i, x_k]$ under Assumptions 2 and 3.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.varifoldInner_disjoint_edges_isLittleO`:
  Asymptotic varifold orthogonality of vertex-disjoint edges.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.varifoldInner_distinct_edges_isLittleO`:
  Unified asymptotic varifold orthogonality for any two distinct parent-child edges under
  Assumptions 1–3.

## Source correspondence

* Section 4 (`GSI25-136.tex`, lines 186–277): Lemma 1 and Lemma 2.
-/

open Set Filter MeasureTheory intervalIntegral SimpleGraph Asymptotics
open scoped Topology

public section

namespace Papers.arxiv_2507_11313

/-! ### 1. Asymptotic Decay Helpers -/

private theorem isLittleO_of_le_mul_of_tendsto_zero {α : Type*} {l : Filter α}
    {f g h : α → ℝ} (htendsto : Tendsto h l (𝓝 0))
    (hbound : ∀ᶠ p in l, 0 ≤ f p ∧ 0 ≤ g p ∧ f p ≤ h p * g p) : f =o[l] g := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlt : ∀ᶠ p in l, h p ≤ c :=
    (htendsto.eventually (gt_mem_nhds hc)).mono fun _ hp ↦ hp.le
  filter_upwards [hlt, hbound] with p hpc ⟨hf, hg, hfg⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hf, Real.norm_eq_abs, abs_of_nonneg hg]
  exact hfg.trans (mul_le_mul_of_nonneg_right hpc hg)

private theorem varifoldInner_isLittleO_of_le_fn {n : ℕ}
    (γ₁ γ₂ : SmoothRegularCurve n) (hγ₁ : γ₁.a < γ₁.b)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) {f : ℝ → ℝ} {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (hf_tendsto : Tendsto (fun σx : ℝ ↦ f σx / σx) (𝓝[>] 0) (𝓝 0))
    (hf_bound : ∀ ⦃σx σt : ℝ⦄, (σx, σt) ∈ varifoldScaleSet k₁ k₂ → σx ≤ σ₁ →
      varifoldInner σx σt γ₁ γ₂ ≤ f σx) :
    (fun p : ℝ × ℝ ↦ varifoldInner p.1 p.2 γ₁ γ₂) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦ varifoldNormSq p.1 p.2 γ₁ + varifoldNormSq p.1 p.2 γ₂) := by
  obtain ⟨C, hC_pos, σ₀, hσ₀_pos, hnorm_le⟩ := exists_const_mul_le_varifoldNormSq γ₁ hγ₁ hk₁
  let H : ℝ → ℝ := fun σx ↦ C⁻¹ * (f σx / σx)
  have hH_tendsto : Tendsto (fun p : ℝ × ℝ ↦ H p.1) (varifoldScaleFilter k₁ k₂) (𝓝 0) :=
    (by simpa [H] using hf_tendsto.const_mul C⁻¹ : Tendsto H (𝓝[>] 0) (𝓝 0)).comp
      (tendsto_fst_varifoldScaleFilter k₁ k₂)
  refine isLittleO_of_le_mul_of_tendsto_zero hH_tendsto ?_
  filter_upwards [eventually_varifoldScaleSet_and_fst_le k₁ k₂ (lt_min hσ₀_pos hσ₁)]
    with p ⟨hp, hp_le⟩
  rcases p with ⟨σx, σt⟩; dsimp at hp hp_le ⊢
  rw [mem_varifoldScaleSet_iff] at hp
  have hσx_pos : 0 < σx := hp.1
  have h_inner_le : varifoldInner σx σt γ₁ γ₂ ≤ f σx :=
    hf_bound ((mem_varifoldScaleSet_iff k₁ k₂ _).mpr hp) (hp_le.trans (min_le_right _ _))
  have hf_nonneg : 0 ≤ f σx := (varifoldInner_nonneg σx σt γ₁ γ₂).trans h_inner_le
  have hH_nonneg : 0 ≤ H σx :=
    mul_nonneg (inv_nonneg.mpr hC_pos.le) (div_nonneg hf_nonneg hσx_pos.le)
  have h_norm_sum : C * σx ≤ varifoldNormSq σx σt γ₁ + varifoldNormSq σx σt γ₂ := by
    linarith [hnorm_le hσx_pos (hp_le.trans (min_le_left _ _)) hp.2.1,
      varifoldNormSq_nonneg σx σt γ₂]
  refine ⟨varifoldInner_nonneg σx σt γ₁ γ₂,
    add_nonneg (varifoldNormSq_nonneg σx σt γ₁) (varifoldNormSq_nonneg σx σt γ₂), ?_⟩
  calc
    varifoldInner σx σt γ₁ γ₂ ≤ f σx := h_inner_le
    _ = H σx * (C * σx) := by
      dsimp [H]
      rw [mul_comm C⁻¹, mul_assoc, inv_mul_cancel_left₀ hC_pos.ne', div_mul_cancel₀ _ hσx_pos.ne']
    _ ≤ H σx * (varifoldNormSq σx σt γ₁ + varifoldNormSq σx σt γ₂) :=
      mul_le_mul_of_nonneg_left h_norm_sum hH_nonneg

private theorem tendsto_rpow_pos_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ x ^ r) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ r) 0 :=
    Real.continuousAt_rpow_const 0 r (Or.inr hr.le)
  simpa [Real.zero_rpow hr.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_exp_neg_mul_rpow_neg_div_self {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun σx : ℝ ↦ Real.exp (-c * σx ^ (-q)) / σx) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / q)
  have hm_pos : 0 < (m : ℝ) := (one_div_pos.mpr hq).trans hm
  have hqm_sub_pos : 0 < q * (m : ℝ) - 1 := sub_pos.mpr ((div_lt_iff₀' hq).mp hm)
  have h_upper :
      Tendsto (fun σx : ℝ ↦ ((m : ℝ) / c) ^ m * σx ^ (q * (m : ℝ) - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_pos_nhdsGT_zero hqm_sub_pos).const_mul (((m : ℝ) / c) ^ m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σx (hσx : 0 < σx)
    exact div_nonneg (Real.exp_nonneg _) hσx.le
  · filter_upwards [self_mem_nhdsWithin] with σx (hσx : 0 < σx)
    let u : ℝ := c * σx ^ (-q)
    have hu_pos : 0 < u := mul_pos hc (Real.rpow_pos_of_pos hσx (-q))
    have hum_pos : 0 < u / (m : ℝ) := div_pos hu_pos hm_pos
    have h_le_exp : u / (m : ℝ) ≤ Real.exp (u / (m : ℝ)) :=
      (lt_add_one (u / (m : ℝ))).le.trans (Real.add_one_le_exp (u / (m : ℝ)))
    have h_pow_le : (u / (m : ℝ)) ^ m ≤ Real.exp u := by
      calc
        (u / (m : ℝ)) ^ m ≤ (Real.exp (u / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ hum_pos.le h_le_exp m
        _ = Real.exp ((m : ℝ) * (u / (m : ℝ))) := (Real.exp_nat_mul (u / (m : ℝ)) m).symm
        _ = Real.exp u := by rw [mul_div_cancel₀ u hm_pos.ne']
    have h_exp_neg : Real.exp (-c * σx ^ (-q)) ≤ ((m : ℝ) / u) ^ m := by
      have h1 : (Real.exp u)⁻¹ ≤ ((u / (m : ℝ)) ^ m)⁻¹ := inv_anti₀ (pow_pos hum_pos m) h_pow_le
      rw [← Real.exp_neg, ← inv_pow, inv_div] at h1; simpa [u, neg_mul] using h1
    have h_mu : ((m : ℝ) / u) ^ m = ((m : ℝ) / c) ^ m * σx ^ (q * (m : ℝ)) := by
      have h_u_eq : (m : ℝ) / u = ((m : ℝ) / c) * σx ^ q := by
        dsimp [u]; rw [div_mul_eq_div_div, div_eq_mul_inv, Real.rpow_neg hσx.le, inv_inv]
      rw [h_u_eq, mul_pow, ← Real.rpow_natCast (σx ^ q) m, ← Real.rpow_mul hσx.le]
    calc
      Real.exp (-c * σx ^ (-q)) / σx
        ≤ (((m : ℝ) / c) ^ m * σx ^ (q * (m : ℝ))) / σx := by
          rw [← h_mu]; exact div_le_div_of_nonneg_right h_exp_neg hσx.le
      _ = ((m : ℝ) / c) ^ m * σx ^ (q * (m : ℝ) - 1) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hσx.ne']

/-! ### 2. Local Chord-Length Lower Bounds -/

private theorem restrict_arcLength_add {n : ℕ} (γ : SmoothRegularCurve n)
    {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    (γ.restrict γ.a s le_rfl hs.1 hs.2).arcLength +
      (γ.restrict s γ.b hs.1 hs.2 le_rfl).arcLength = γ.arcLength := by
  rw [SmoothRegularCurve.restrict_arcLength, SmoothRegularCurve.restrict_arcLength,
    SmoothRegularCurve.arcLength_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (γ.intervalIntegrable_speed γ.a s) (γ.intervalIntegrable_speed s γ.b)

private theorem restrict_arcLength_le_left {n : ℕ} (γ : SmoothRegularCurve n)
    {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    (γ.restrict γ.a s le_rfl hs.1 hs.2).arcLength ≤ γ.arcLength := by
  linarith [restrict_arcLength_add γ hs, (γ.restrict s γ.b hs.1 hs.2 le_rfl).arcLength_nonneg]

private theorem restrict_arcLength_le_right {n : ℕ} (γ : SmoothRegularCurve n)
    {s : ℝ} (hs : s ∈ Set.Icc γ.a γ.b) :
    (γ.restrict s γ.b hs.1 hs.2 le_rfl).arcLength ≤ γ.arcLength := by
  linarith [restrict_arcLength_add γ hs, (γ.restrict γ.a s le_rfl hs.1 hs.2).arcLength_nonneg]

private theorem exists_linear_lower_bound_near_param {n : ℕ} (γ : SmoothRegularCurve n)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc γ.a γ.b) :
    ∃ c > 0, ∃ δ > 0, ∀ s ∈ Set.Icc γ.a γ.b, |s - s₀| ≤ δ →
      c * |s - s₀| ≤ ‖γ.toFun s - γ.toFun s₀‖ := by
  have hsp_pos : 0 < γ.speed s₀ := γ.speed_pos hs₀
  have hd : HasDerivAt γ.toFun (deriv γ.toFun s₀) s₀ := (γ.differentiable_toFun s₀).hasDerivAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def (half_pos hsp_pos))
  refine ⟨γ.speed s₀ / 2, half_pos hsp_pos, δ / 2, half_pos hδ_pos, fun s _ hs ↦ ?_⟩
  have h_approx := hδ (by rw [Real.dist_eq]; exact lt_of_le_of_lt hs (half_lt_self hδ_pos))
  rw [Real.norm_eq_abs] at h_approx
  have h_smul : ‖(s - s₀) • deriv γ.toFun s₀‖ = γ.speed s₀ * |s - s₀| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm, ← SmoothRegularCurve.speed_def]
  have h_tri : ‖(s - s₀) • deriv γ.toFun s₀‖ - ‖γ.toFun s - γ.toFun s₀‖ ≤
      ‖γ.toFun s - γ.toFun s₀ - (s - s₀) • deriv γ.toFun s₀‖ := by
    rw [norm_sub_rev (γ.toFun s - γ.toFun s₀)]; exact norm_sub_norm_le _ _
  linarith

private theorem exists_chord_lower_bound_fromStart {n : ℕ} (γ : SmoothRegularCurve n)
    (hab : γ.a < γ.b) :
    ∃ c > 0, ∃ ε₀ > 0, ε₀ ≤ γ.arcLength ∧ ∀ ⦃ε : ℝ⦄, ε ∈ Set.Icc 0 ε₀ →
      ∃ s ∈ Set.Icc γ.a γ.b, γ.subArcLength γ.startPt (γ.toFun s) = ε ∧
        (∫ u in γ.a..s, γ.speed u) = ε ∧ c * ε ≤ ‖γ.toFun s - γ.startPt‖ := by
  obtain ⟨m, M, hm_pos, hmM, hm_bound⟩ := γ.exists_speed_bounds
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hmM
  obtain ⟨c₀, hc₀_pos, δ, hδ_pos, hδ_bound⟩ :=
    exists_linear_lower_bound_near_param γ γ.left_mem_Icc
  let ε₀ : ℝ := min γ.arcLength (m * δ)
  have hε₀_pos : 0 < ε₀ := lt_min (γ.arcLength_pos hab) (mul_pos hm_pos hδ_pos)
  refine ⟨c₀ / M, div_pos hc₀_pos hM_pos, ε₀, hε₀_pos, min_le_left _ _, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, hsub, hint⟩ :=
    γ.exists_param_arcLengthFromStart_eq ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  refine ⟨s, hs, hsub, hint, ?_⟩
  have h_m_le : m * (s - γ.a) ≤ ε := by
    have hmono := intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const
      (γ.intervalIntegrable_speed γ.a s) fun u hu ↦ (hm_bound u ⟨hu.1, hu.2.trans hs.2⟩).1
    rw [intervalIntegral.integral_const, smul_eq_mul, hint] at hmono; linarith
  have h_le_M : ε ≤ M * (s - γ.a) := by
    have hmono := intervalIntegral.integral_mono_on hs.1 (γ.intervalIntegrable_speed γ.a s)
      intervalIntegrable_const fun u hu ↦ (hm_bound u ⟨hu.1, hu.2.trans hs.2⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul, hint] at hmono; linarith
  have h_abs : |s - γ.a| = s - γ.a := abs_of_nonneg (sub_nonneg.mpr hs.1)
  have h_le_δ : |s - γ.a| ≤ δ := by
    rw [h_abs]; exact le_of_mul_le_mul_left (h_m_le.trans (hε.2.trans (min_le_right _ _))) hm_pos
  have h_eps_div : ε / M ≤ |s - γ.a| := by rw [h_abs]; exact (div_le_iff₀' hM_pos).mpr h_le_M
  rw [SmoothRegularCurve.startPt_def]
  calc
    (c₀ / M) * ε = c₀ * (ε / M) := by ring
    _ ≤ c₀ * |s - γ.a| := mul_le_mul_of_nonneg_left h_eps_div hc₀_pos.le
    _ ≤ ‖γ.toFun s - γ.toFun γ.a‖ := hδ_bound s hs h_le_δ

private theorem exists_chord_lower_bound_toEnd {n : ℕ} (γ : SmoothRegularCurve n)
    (hab : γ.a < γ.b) :
    ∃ c > 0, ∃ ε₀ > 0, ε₀ ≤ γ.arcLength ∧ ∀ ⦃ε : ℝ⦄, ε ∈ Set.Icc 0 ε₀ →
      ∃ s ∈ Set.Icc γ.a γ.b, γ.subArcLength (γ.toFun s) γ.endPt = ε ∧
        (∫ u in s..γ.b, γ.speed u) = ε ∧ c * ε ≤ ‖γ.toFun s - γ.endPt‖ := by
  obtain ⟨m, M, hm_pos, hmM, hm_bound⟩ := γ.exists_speed_bounds
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hmM
  obtain ⟨c₀, hc₀_pos, δ, hδ_pos, hδ_bound⟩ :=
    exists_linear_lower_bound_near_param γ γ.right_mem_Icc
  let ε₀ : ℝ := min γ.arcLength (m * δ)
  have hε₀_pos : 0 < ε₀ := lt_min (γ.arcLength_pos hab) (mul_pos hm_pos hδ_pos)
  refine ⟨c₀ / M, div_pos hc₀_pos hM_pos, ε₀, hε₀_pos, min_le_left _ _, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, hsub, hint⟩ :=
    γ.exists_param_arcLengthToEnd_eq ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  refine ⟨s, hs, hsub, hint, ?_⟩
  have h_m_le : m * (γ.b - s) ≤ ε := by
    have hmono := intervalIntegral.integral_mono_on hs.2 intervalIntegrable_const
      (γ.intervalIntegrable_speed s γ.b) fun u hu ↦ (hm_bound u ⟨hs.1.trans hu.1, hu.2⟩).1
    rw [intervalIntegral.integral_const, smul_eq_mul, hint] at hmono; linarith
  have h_le_M : ε ≤ M * (γ.b - s) := by
    have hmono := intervalIntegral.integral_mono_on hs.2 (γ.intervalIntegrable_speed s γ.b)
      intervalIntegrable_const fun u hu ↦ (hm_bound u ⟨hs.1.trans hu.1, hu.2⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul, hint] at hmono; linarith
  have h_abs : |s - γ.b| = γ.b - s := by
    rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hs.2)
  have h_le_δ : |s - γ.b| ≤ δ := by
    rw [h_abs]; exact le_of_mul_le_mul_left (h_m_le.trans (hε.2.trans (min_le_right _ _))) hm_pos
  have h_eps_div : ε / M ≤ |s - γ.b| := by rw [h_abs]; exact (div_le_iff₀' hM_pos).mpr h_le_M
  rw [SmoothRegularCurve.endPt_def]
  calc
    (c₀ / M) * ε = c₀ * (ε / M) := by ring
    _ ≤ c₀ * |s - γ.b| := mul_le_mul_of_nonneg_left h_eps_div hc₀_pos.le
    _ ≤ ‖γ.toFun s - γ.toFun γ.b‖ := hδ_bound s hs h_le_δ

/-! ### 3. Lemmas 1 and 2, Vertex-Disjoint Edges, and Unified Distinct-Edge Orthogonality -/

namespace EmbeddedRootedTree

variable {V : Type*} {n : ℕ} (E : EmbeddedRootedTree V n)

/-- **Lemma 1**: For any sequential parent-child triple $i < j < k$, under
Assumption 1, the varifold inner product between the adjacent edge curves $[x_i, x_j]$ and
$[x_j, x_k]$ is $o\left(\|\mu_{[x_i, x_j]}\|_{W^\ast}^2 + \|\mu_{[x_j, x_k]}\|_{W^\ast}^2\right)$
as $(\sigma_x, \sigma_t) \to (0, 0)$ with $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$. -/
theorem varifoldInner_adjacent_path_isLittleO (hA1 : E.SatisfiesAssumption1)
    {i j k : V} (h : IsSequentialTriple E.isTree E.r i j k)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) :
    (fun p : ℝ × ℝ ↦
        varifoldInner p.1 p.2 (E.edgeCurve i j) (E.edgeCurve j k)) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦
        varifoldNormSq p.1 p.2 (E.edgeCurve i j) + varifoldNormSq p.1 p.2 (E.edgeCurve j k)) := by
  obtain ⟨hij, hjk⟩ := (isSequentialTriple_iff E.isTree E.r i j k).mp h
  let γ₁ := E.edgeCurve i j
  let γ₂ := E.edgeCurve j k
  obtain ⟨c₁, hc₁_pos, ε₁, hε₁_pos, _, h_end₁⟩ :=
    exists_chord_lower_bound_toEnd γ₁ (E.edgeCurve_a_lt_b hij)
  obtain ⟨c₂, hc₂_pos, ε₂, hε₂_pos, _, h_start₂⟩ :=
    exists_chord_lower_bound_fromStart γ₂ (E.edgeCurve_a_lt_b hjk)
  let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
  let ε₀ : ℝ := min (min ε₁ ε₂) 1
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hε₁_pos hε₂_pos) zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right _ _
  let A : ℝ := γ₁.arcLength + γ₂.arcLength + γ₁.arcLength * γ₂.arcLength
  let f : ℝ → ℝ := fun σx ↦
    σx ^ ((3 : ℝ) / 2) + A * Real.exp (-c ^ 2 * σx ^ (-((1 : ℝ) / 2)))
  have hf_tendsto : Tendsto (fun σx : ℝ ↦ f σx / σx) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_rpow_pos_nhdsGT_zero (by positivity : (0 : ℝ) < 1 / 2)
    have h2 := tendsto_exp_neg_mul_rpow_neg_div_self (sq_pos_of_pos hc_pos)
      (by positivity : (0 : ℝ) < 1 / 2)
    have h12 : Tendsto (fun σx : ℝ ↦
        σx ^ ((1 : ℝ) / 2) + A * (Real.exp (-c ^ 2 * σx ^ (-((1 : ℝ) / 2))) / σx))
        (𝓝[>] 0) (𝓝 0) := by simpa using h1.add (h2.const_mul A)
    refine h12.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σx (hσx : 0 < σx)
    dsimp [f]; rw [add_div, ← mul_div_assoc, ← Real.rpow_sub_one hσx.ne']; norm_num
  refine varifoldInner_isLittleO_of_le_fn γ₁ γ₂ (E.edgeCurve_a_lt_b hij) hk₁
    (Real.rpow_pos_of_pos hε₀_pos 2) hf_tendsto fun σx σt hp hσx_le ↦ ?_
  rw [mem_varifoldScaleSet_iff] at hp
  have hσx_pos : 0 < σx := hp.1
  have hσx_le_one : σx ≤ 1 :=
    hσx_le.trans ((Real.rpow_le_rpow hε₀_pos.le hε₀_le_one zero_le_two).trans (by norm_num))
  let ε : ℝ := σx ^ ((3 : ℝ) / 4)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hσx_pos _
  have hε_le_ε₀ : ε ≤ ε₀ := by
    calc
      σx ^ ((3 : ℝ) / 4) ≤ σx ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hσx_pos hσx_le_one (by norm_num)
      _ ≤ (ε₀ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hσx_pos.le hσx_le (by norm_num)
      _ = ε₀ := by rw [← Real.rpow_mul hε₀_pos.le]; norm_num
  have hε_le_one : ε ≤ 1 := hε_le_ε₀.trans hε₀_le_one
  obtain ⟨s₁, hs₁, hsub₁, hint₁, hchord₁⟩ :=
    h_end₁ ⟨hε_pos.le, hε_le_ε₀.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨s₂, hs₂, hsub₂, hint₂, hchord₂⟩ :=
    h_start₂ ⟨hε_pos.le, hε_le_ε₀.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  rw [E.edgeCurve_endPt i j] at hsub₁ hchord₁
  rw [E.edgeCurve_startPt hjk] at hsub₂ hchord₂
  have hc_s₁ : c * ε ≤ ‖γ₁.toFun s₁ - E.nodePos j‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hε_pos.le).trans hchord₁
  have hc_s₂ : c * ε ≤ ‖E.nodePos j - γ₂.toFun s₂‖ := by
    rw [norm_sub_rev]; exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hε_pos.le).trans hchord₂
  let γ₁_far := γ₁.restrict γ₁.a s₁ le_rfl hs₁.1 hs₁.2
  let γ₁_near := γ₁.restrict s₁ γ₁.b hs₁.1 hs₁.2 le_rfl
  let γ₂_near := γ₂.restrict γ₂.a s₂ le_rfl hs₂.1 hs₂.2
  let γ₂_far := γ₂.restrict s₂ γ₂.b hs₂.1 hs₂.2 le_rfl
  have h_arc₁_near : γ₁_near.arcLength = ε := by
    rw [SmoothRegularCurve.restrict_arcLength]; exact hint₁
  have h_arc₂_near : γ₂_near.arcLength = ε := by
    rw [SmoothRegularCurve.restrict_arcLength]; exact hint₂
  have h_arc₁_far : γ₁_far.arcLength ≤ γ₁.arcLength := restrict_arcLength_le_left γ₁ hs₁
  have h_arc₂_far : γ₂_far.arcLength ≤ γ₂.arcLength := restrict_arcLength_le_right γ₂ hs₂
  have hA1' := (E.satisfiesAssumption1_iff).mp hA1
  have h_far₁_dist : ∀ x ∈ γ₁_far.imageSet, ∀ y ∈ γ₂.imageSet, c * ε ≤ ‖x - y‖ := by
    intro x hx y hy; rw [SmoothRegularCurve.restrict_imageSet] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have hs_Icc : s ∈ Set.Icc γ₁.a γ₁.b := ⟨hs.1, hs.2.trans hs₁.2⟩
    have hx_mem : γ₁.toFun s ∈ γ₁.imageSet := γ₁.toFun_mem_imageSet hs_Icc
    have hs₁_mem : γ₁.toFun s₁ ∈ γ₁.imageSet := γ₁.toFun_mem_imageSet hs₁
    have h_end_j : E.nodePos j = γ₁.toFun γ₁.b := by
      rw [← E.edgeCurve_endPt i j, SmoothRegularCurve.endPt_def]
    have h_sub_ge : ε ≤ γ₁.subArcLength (γ₁.toFun s) (E.nodePos j) := by
      rw [← hsub₁, h_end_j, γ₁.subArcLength_add_adjacent hs_Icc hs₁ γ₁.right_mem_Icc hs.2 hs₁.2]
      linarith [γ₁.subArcLength_nonneg (γ₁.toFun s) (γ₁.toFun s₁)]
    have h_two_le : (E.twoEdgeCurve i j k).subArcLength (γ₁.toFun s₁) (E.nodePos j) ≤
        (E.twoEdgeCurve i j k).subArcLength (γ₁.toFun s) y := by
      rw [E.twoEdgeCurve_subArcLength_eq_add h hs₁_mem (E.nodePos_left_mem_edgeCurve_imageSet hjk),
        E.twoEdgeCurve_subArcLength_eq_add h hx_mem hy,
        SmoothRegularCurve.subArcLength_self, add_zero, hsub₁]
      linarith [γ₂.subArcLength_nonneg (E.nodePos j) y]
    exact hc_s₁.trans
      (hA1' h hs₁_mem hx_mem (E.nodePos_left_mem_edgeCurve_imageSet hjk) hy h_two_le)
  have h_far₂_dist : ∀ x ∈ γ₁.imageSet, ∀ y ∈ γ₂_far.imageSet, c * ε ≤ ‖x - y‖ := by
    intro x hx y hy; rw [SmoothRegularCurve.restrict_imageSet] at hy
    rcases hy with ⟨u, hu, rfl⟩
    have hu_Icc : u ∈ Set.Icc γ₂.a γ₂.b := ⟨hs₂.1.trans hu.1, hu.2⟩
    have hy_mem : γ₂.toFun u ∈ γ₂.imageSet := γ₂.toFun_mem_imageSet hu_Icc
    have hs₂_mem : γ₂.toFun s₂ ∈ γ₂.imageSet := γ₂.toFun_mem_imageSet hs₂
    have h_start_j : E.nodePos j = γ₂.toFun γ₂.a := by
      rw [← E.edgeCurve_startPt hjk, SmoothRegularCurve.startPt_def]
    have h_sub_ge : ε ≤ γ₂.subArcLength (E.nodePos j) (γ₂.toFun u) := by
      rw [← hsub₂, h_start_j, γ₂.subArcLength_add_adjacent γ₂.left_mem_Icc hs₂ hu_Icc hs₂.1 hu.1]
      linarith [γ₂.subArcLength_nonneg (γ₂.toFun s₂) (γ₂.toFun u)]
    have h_two_le : (E.twoEdgeCurve i j k).subArcLength (E.nodePos j) (γ₂.toFun s₂) ≤
        (E.twoEdgeCurve i j k).subArcLength x (γ₂.toFun u) := by
      rw [E.twoEdgeCurve_subArcLength_eq_add h (E.nodePos_right_mem_edgeCurve_imageSet i j) hs₂_mem,
        E.twoEdgeCurve_subArcLength_eq_add h hx hy_mem,
        SmoothRegularCurve.subArcLength_self, zero_add, hsub₂]
      linarith [γ₁.subArcLength_nonneg x (E.nodePos j)]
    exact hc_s₂.trans
      (hA1' h (E.nodePos_right_mem_edgeCurve_imageSet i j) hx hs₂_mem hy_mem h_two_le)
  have hcε_nonneg : 0 ≤ c * ε := mul_nonneg hc_pos.le hε_pos.le
  have h_term1 : varifoldInner σx σt γ₁_near γ₂_near ≤ ε ^ 2 := by
    simpa [h_arc₁_near, h_arc₂_near, sq] using varifoldInner_le_mul_arcLength σx σt γ₁_near γ₂_near
  have h_term2 : varifoldInner σx σt γ₁_near γ₂_far ≤
      γ₂.arcLength * Real.exp (-(c * ε) ^ 2 / σx ^ 2) := by
    have h1 := varifoldInner_le_mul_arcLength_mul_spatial_exp σx σt γ₁_near γ₂_far hcε_nonneg
      fun x hx y hy ↦ h_far₂_dist x (γ₁.imageSet_restrict_subset _ _ hs₁.1 hs₁.2 le_rfl hx) y hy
    rw [h_arc₁_near] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left γ₂_far.arcLength_nonneg hε_le_one).trans h_arc₂_far)
      (Real.exp_nonneg _))
  have h_term3 : varifoldInner σx σt γ₁_far γ₂_near ≤
      γ₁.arcLength * Real.exp (-(c * ε) ^ 2 / σx ^ 2) := by
    have h1 := varifoldInner_le_mul_arcLength_mul_spatial_exp σx σt γ₁_far γ₂_near hcε_nonneg
      fun x hx y hy ↦ h_far₁_dist x hx y (γ₂.imageSet_restrict_subset _ _ le_rfl hs₂.1 hs₂.2 hy)
    rw [h_arc₂_near] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right γ₁_far.arcLength_nonneg hε_le_one).trans h_arc₁_far)
      (Real.exp_nonneg _))
  have h_term4 : varifoldInner σx σt γ₁_far γ₂_far ≤
      γ₁.arcLength * γ₂.arcLength * Real.exp (-(c * ε) ^ 2 / σx ^ 2) := by
    have h1 := varifoldInner_le_mul_arcLength_mul_spatial_exp σx σt γ₁_far γ₂_far hcε_nonneg
      fun x hx y hy ↦ h_far₁_dist x hx y (γ₂.imageSet_restrict_subset _ _ hs₂.1 hs₂.2 le_rfl hy)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h_arc₁_far h_arc₂_far γ₂_far.arcLength_nonneg γ₁.arcLength_nonneg)
      (Real.exp_nonneg _))
  have h_split := varifoldInner_split_four σx σt γ₁ γ₂ hs₁ hs₂
  have h_exp_eq : -(c * ε) ^ 2 / σx ^ 2 = -c ^ 2 * σx ^ (-((1 : ℝ) / 2)) := by
    have h_eps_sq : ε ^ 2 / σx ^ 2 = σx ^ (-((1 : ℝ) / 2)) := by
      dsimp [ε]
      rw [← Real.rpow_natCast (σx ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_natCast σx 2,
        ← Real.rpow_mul hσx_pos.le, ← Real.rpow_sub hσx_pos]; norm_num
    rw [mul_pow, neg_mul_eq_neg_mul, mul_div_assoc, h_eps_sq]
  have h_eps_sq_eq : ε ^ (2 : ℕ) = σx ^ ((3 : ℝ) / 2) := by
    dsimp [ε]
    rw [← Real.rpow_natCast (σx ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hσx_pos.le]; norm_num
  dsimp [f, A]; rw [← h_eps_sq_eq, ← h_exp_eq]
  linarith [h_split, h_term1, h_term2, h_term3, h_term4]

/-- **Lemma 2**: For any branching parent-child triple $i < j$, $i < k$ ($j \neq k$),
under Assumptions 2 and 3, the varifold inner product between the branching edge curves
$[x_i, x_j]$ and $[x_i, x_k]$ is
$o\left(\|\mu_{[x_i, x_j]}\|_{W^\ast}^2 + \|\mu_{[x_i, x_k]}\|_{W^\ast}^2\right)$ as
$(\sigma_x, \sigma_t) \to (0, 0)$ with $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$. -/
theorem varifoldInner_branching_edges_isLittleO
    (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    {i j k : V} (h : IsBranchingTriple E.isTree E.r i j k)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        varifoldInner p.1 p.2 (E.edgeCurve i j) (E.edgeCurve i k)) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦
        varifoldNormSq p.1 p.2 (E.edgeCurve i j) + varifoldNormSq p.1 p.2 (E.edgeCurve i k)) := by
  obtain ⟨hij, hik, _⟩ := (isBranchingTriple_iff E.isTree E.r i j k).mp h
  let γ₁ := E.edgeCurve i j
  let γ₂ := E.edgeCurve i k
  have hk₂_pos : 0 < k₂ := lt_of_lt_of_le hk₁ hk₁₂
  have hA2' := (E.satisfiesAssumption2_iff).mp hA2
  obtain ⟨U, hU_nhds, a, ha_pos, ha_lt_two, hA3_j, hA3_k⟩ := (E.satisfiesAssumption3_iff).mp hA3 h
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let ε₀ : ℝ := min (min γ₁.arcLength γ₂.arcLength) (min (r₀ / 2) 1)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (E.edgeCurve_arcLength_pos hij) (E.edgeCurve_arcLength_pos hik))
      (lt_min (half_pos hr₀_pos) zero_lt_one)
  have hε₀_le_one : ε₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h_half_lt_inv_a : (2 : ℝ)⁻¹ < a⁻¹ := by
    rw [← one_div, ← one_div]; exact one_div_lt_one_div_of_lt ha_pos ha_lt_two
  let p_exp : ℝ := ((2 : ℝ)⁻¹ + a⁻¹) / 2
  have hp_gt_half : (2 : ℝ)⁻¹ < p_exp := by dsimp [p_exp]; linarith
  have hp_lt_inv_a : p_exp < a⁻¹ := by dsimp [p_exp]; linarith
  have hp_pos : 0 < p_exp := by linarith
  let q : ℝ := 2 - 2 * a * p_exp
  have hq_pos : 0 < q := by
    have hap : a * p_exp < 1 :=
      (mul_lt_mul_of_pos_left hp_lt_inv_a ha_pos).trans_eq (mul_inv_cancel₀ ha_pos.ne')
    dsimp [q]; linarith
  let A : ℝ := γ₁.arcLength + γ₂.arcLength + γ₁.arcLength * γ₂.arcLength
  let f : ℝ → ℝ := fun σx ↦ σx ^ (2 * p_exp) + A * Real.exp (-(k₂ ^ 2)⁻¹ * σx ^ (-q))
  have hf_tendsto : Tendsto (fun σx : ℝ ↦ f σx / σx) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 2 * p_exp - 1)
    have h2 := tendsto_exp_neg_mul_rpow_neg_div_self (inv_pos.mpr (sq_pos_of_pos hk₂_pos)) hq_pos
    have h12 : Tendsto (fun σx : ℝ ↦
        σx ^ (2 * p_exp - 1) + A * (Real.exp (-(k₂ ^ 2)⁻¹ * σx ^ (-q)) / σx))
        (𝓝[>] 0) (𝓝 0) := by simpa using h1.add (h2.const_mul A)
    refine h12.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σx (hσx : 0 < σx)
    dsimp [f]; rw [add_div, mul_div_assoc, ← Real.rpow_sub_one hσx.ne']
  refine varifoldInner_isLittleO_of_le_fn γ₁ γ₂ (E.edgeCurve_a_lt_b hij) hk₁
    (Real.rpow_pos_of_pos hε₀_pos p_exp⁻¹) hf_tendsto fun σx σt hp hσx_le ↦ ?_
  rw [mem_varifoldScaleSet_iff] at hp
  have hσx_pos : 0 < σx := hp.1
  have hσt_pos : 0 < σt := lt_of_lt_of_le (mul_pos hk₁ hσx_pos) hp.2.1
  let ε : ℝ := σx ^ p_exp
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hσx_pos p_exp
  have hε_le_ε₀ : ε ≤ ε₀ := by
    calc
      σx ^ p_exp ≤ (ε₀ ^ p_exp⁻¹) ^ p_exp := Real.rpow_le_rpow hσx_pos.le hσx_le hp_pos.le
      _ = ε₀ := by rw [← Real.rpow_mul hε₀_pos.le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  have hε_le_one : ε ≤ 1 := hε_le_ε₀.trans hε₀_le_one
  have hε_lt_r₀ : ε < r₀ :=
    lt_of_le_of_lt (hε_le_ε₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (half_lt_self hr₀_pos)
  obtain ⟨s₁, hs₁, hsub₁, hint₁⟩ :=
    γ₁.exists_param_arcLengthFromStart_eq
      ⟨hε_pos.le, hε_le_ε₀.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨s₂, hs₂, hsub₂, hint₂⟩ :=
    γ₂.exists_param_arcLengthFromStart_eq
      ⟨hε_pos.le, hε_le_ε₀.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  rw [E.edgeCurve_startPt hij] at hsub₁; rw [E.edgeCurve_startPt hik] at hsub₂
  have hs₁_in_U : γ₁.toFun s₁ ∈ U ∩ γ₁.imageSet := by
    refine ⟨hr₀_sub ?_, γ₁.toFun_mem_imageSet hs₁⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt
      ((γ₁.norm_sub_le_subArcLength (E.nodePos_left_mem_edgeCurve_imageSet hij)
        (γ₁.toFun_mem_imageSet hs₁)).trans hsub₁.le) hε_lt_r₀
  have hs₂_in_U : γ₂.toFun s₂ ∈ U ∩ γ₂.imageSet := by
    refine ⟨hr₀_sub ?_, γ₂.toFun_mem_imageSet hs₂⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt
      ((γ₂.norm_sub_le_subArcLength (E.nodePos_left_mem_edgeCurve_imageSet hik)
        (γ₂.toFun_mem_imageSet hs₂)).trans hsub₂.le) hε_lt_r₀
  have h_dev₁ : ε ^ a ≤ ‖γ₁.unitTangent (γ₁.toFun s₁) - γ₁.unitTangent (E.nodePos i)‖ := by
    rw [← hsub₁]; exact hA3_j (γ₁.toFun s₁) hs₁_in_U
  have h_dev₂ : ε ^ a ≤ ‖γ₂.unitTangent (γ₂.toFun s₂) - γ₂.unitTangent (E.nodePos i)‖ := by
    rw [← hsub₂]; exact hA3_k (γ₂.toFun s₂) hs₂_in_U
  let γ₁_near := γ₁.restrict γ₁.a s₁ le_rfl hs₁.1 hs₁.2
  let γ₁_far := γ₁.restrict s₁ γ₁.b hs₁.1 hs₁.2 le_rfl
  let γ₂_near := γ₂.restrict γ₂.a s₂ le_rfl hs₂.1 hs₂.2
  let γ₂_far := γ₂.restrict s₂ γ₂.b hs₂.1 hs₂.2 le_rfl
  have h_arc₁_near : γ₁_near.arcLength = ε := by
    rw [SmoothRegularCurve.restrict_arcLength]; exact hint₁
  have h_arc₂_near : γ₂_near.arcLength = ε := by
    rw [SmoothRegularCurve.restrict_arcLength]; exact hint₂
  have h_arc₁_far : γ₁_far.arcLength ≤ γ₁.arcLength := restrict_arcLength_le_right γ₁ hs₁
  have h_arc₂_far : γ₂_far.arcLength ≤ γ₂.arcLength := restrict_arcLength_le_right γ₂ hs₂
  have h_tan_far₁ : ∀ s ∈ Set.Icc s₁ γ₁.b, ∀ u ∈ Set.Icc γ₂.a γ₂.b,
      ε ^ a ≤ ‖γ₁.unitTangentAtParam s - γ₂.unitTangentAtParam u‖ := by
    intro s hs u hu
    have hs_Icc : s ∈ Set.Icc γ₁.a γ₁.b := ⟨hs₁.1.trans hs.1, hs.2⟩
    rw [← γ₁.unitTangent_toFun hs_Icc, ← γ₂.unitTangent_toFun hu]
    have h_start_i : E.nodePos i = γ₁.toFun γ₁.a := by
      rw [← E.edgeCurve_startPt hij, SmoothRegularCurve.startPt_def]
    have h_sub_ge : ε ≤ γ₁.subArcLength (E.nodePos i) (γ₁.toFun s) := by
      rw [← hsub₁, h_start_i, γ₁.subArcLength_add_adjacent γ₁.left_mem_Icc hs₁ hs_Icc hs₁.1 hs.1]
      linarith [γ₁.subArcLength_nonneg (γ₁.toFun s₁) (γ₁.toFun s)]
    have h_sum_le :
        γ₁.subArcLength (E.nodePos i) (γ₁.toFun s₁) +
            γ₂.subArcLength (E.nodePos i) (E.nodePos i) ≤
          γ₁.subArcLength (E.nodePos i) (γ₁.toFun s) +
            γ₂.subArcLength (E.nodePos i) (γ₂.toFun u) := by
      rw [hsub₁, SmoothRegularCurve.subArcLength_self, add_zero]
      linarith [γ₂.subArcLength_nonneg (E.nodePos i) (γ₂.toFun u)]
    have h_a2 := hA2' h (γ₁.toFun_mem_imageSet hs₁) (γ₁.toFun_mem_imageSet hs_Icc)
      (E.nodePos_left_mem_edgeCurve_imageSet hik) (γ₂.toFun_mem_imageSet hu) h_sum_le
    rw [← E.edgeCurve_unitTangent_branching_eq h] at h_a2; exact h_dev₁.trans h_a2
  have h_tan_far₂ : ∀ s ∈ Set.Icc γ₁.a γ₁.b, ∀ u ∈ Set.Icc s₂ γ₂.b,
      ε ^ a ≤ ‖γ₁.unitTangentAtParam s - γ₂.unitTangentAtParam u‖ := by
    intro s hs u hu
    have hu_Icc : u ∈ Set.Icc γ₂.a γ₂.b := ⟨hs₂.1.trans hu.1, hu.2⟩
    rw [← γ₁.unitTangent_toFun hs, ← γ₂.unitTangent_toFun hu_Icc]
    have h_start_i : E.nodePos i = γ₂.toFun γ₂.a := by
      rw [← E.edgeCurve_startPt hik, SmoothRegularCurve.startPt_def]
    have h_sub_ge : ε ≤ γ₂.subArcLength (E.nodePos i) (γ₂.toFun u) := by
      rw [← hsub₂, h_start_i, γ₂.subArcLength_add_adjacent γ₂.left_mem_Icc hs₂ hu_Icc hs₂.1 hu.1]
      linarith [γ₂.subArcLength_nonneg (γ₂.toFun s₂) (γ₂.toFun u)]
    have h_sum_le :
        γ₁.subArcLength (E.nodePos i) (E.nodePos i) +
            γ₂.subArcLength (E.nodePos i) (γ₂.toFun s₂) ≤
          γ₁.subArcLength (E.nodePos i) (γ₁.toFun s) +
            γ₂.subArcLength (E.nodePos i) (γ₂.toFun u) := by
      rw [hsub₂, SmoothRegularCurve.subArcLength_self, zero_add]
      linarith [γ₁.subArcLength_nonneg (E.nodePos i) (γ₁.toFun s)]
    have h_a2 := hA2' h (E.nodePos_left_mem_edgeCurve_imageSet hij) (γ₁.toFun_mem_imageSet hs)
      (γ₂.toFun_mem_imageSet hs₂) (γ₂.toFun_mem_imageSet hu_Icc) h_sum_le
    rw [E.edgeCurve_unitTangent_branching_eq h, norm_sub_rev] at h_a2; exact h_dev₂.trans h_a2
  have hεa_nonneg : 0 ≤ ε ^ a := Real.rpow_nonneg hε_pos.le a
  have h_term1 : varifoldInner σx σt γ₁_near γ₂_near ≤ ε ^ 2 := by
    simpa [h_arc₁_near, h_arc₂_near, sq] using varifoldInner_le_mul_arcLength σx σt γ₁_near γ₂_near
  have h_term2 : varifoldInner σx σt γ₁_near γ₂_far ≤
      γ₂.arcLength * Real.exp (-(ε ^ a) ^ 2 / σt ^ 2) := by
    have h1 := varifoldInner_le_mul_arcLength_mul_exp σx σt γ₁_near γ₂_far le_rfl hεa_nonneg
      (fun _ _ _ _ ↦ norm_nonneg _) fun s hs u hu ↦ by
        rw [SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b] at hs hu
        rw [SmoothRegularCurve.restrict_unitTangentAtParam,
          SmoothRegularCurve.restrict_unitTangentAtParam]
        exact h_tan_far₂ s ⟨hs.1, hs.2.trans hs₁.2⟩ u hu
    simp only [sq (0 : ℝ), zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one, h_arc₁_near] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left γ₂_far.arcLength_nonneg hε_le_one).trans h_arc₂_far)
      (Real.exp_nonneg _))
  have h_term3 : varifoldInner σx σt γ₁_far γ₂_near ≤
      γ₁.arcLength * Real.exp (-(ε ^ a) ^ 2 / σt ^ 2) := by
    have h1 := varifoldInner_le_mul_arcLength_mul_exp σx σt γ₁_far γ₂_near le_rfl hεa_nonneg
      (fun _ _ _ _ ↦ norm_nonneg _) fun s hs u hu ↦ by
        rw [SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b] at hs hu
        rw [SmoothRegularCurve.restrict_unitTangentAtParam,
          SmoothRegularCurve.restrict_unitTangentAtParam]
        exact h_tan_far₁ s hs u ⟨hu.1, hu.2.trans hs₂.2⟩
    simp only [sq (0 : ℝ), zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one, h_arc₂_near] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right γ₁_far.arcLength_nonneg hε_le_one).trans h_arc₁_far)
      (Real.exp_nonneg _))
  have h_term4 : varifoldInner σx σt γ₁_far γ₂_far ≤
      γ₁.arcLength * γ₂.arcLength * Real.exp (-(ε ^ a) ^ 2 / σt ^ 2) := by
    have h1 := varifoldInner_le_mul_arcLength_mul_exp σx σt γ₁_far γ₂_far le_rfl hεa_nonneg
      (fun _ _ _ _ ↦ norm_nonneg _) fun s hs u hu ↦ by
        rw [SmoothRegularCurve.restrict_a, SmoothRegularCurve.restrict_b] at hs hu
        rw [SmoothRegularCurve.restrict_unitTangentAtParam,
          SmoothRegularCurve.restrict_unitTangentAtParam]
        exact h_tan_far₁ s hs u ⟨hs₂.1.trans hu.1, hu.2⟩
    simp only [sq (0 : ℝ), zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h_arc₁_far h_arc₂_far γ₂_far.arcLength_nonneg γ₁.arcLength_nonneg)
      (Real.exp_nonneg _))
  have h_split := varifoldInner_split_four σx σt γ₁ γ₂ hs₁ hs₂
  have h_exp_le :
      Real.exp (-(ε ^ a) ^ 2 / σt ^ 2) ≤ Real.exp (-(k₂ ^ 2)⁻¹ * σx ^ (-q)) := by
    refine Real.exp_le_exp.mpr ?_
    have h_pow : (ε ^ a) ^ (2 : ℕ) = σx ^ (2 * a * p_exp) := by
      dsimp [ε]
      rw [← Real.rpow_natCast ((σx ^ p_exp) ^ a) 2, ← Real.rpow_mul hσx_pos.le,
        ← Real.rpow_mul hσx_pos.le]
      congr 1; push_cast; ring
    have h_σt_sq : σt ^ 2 ≤ k₂ ^ 2 * σx ^ (2 : ℝ) := by
      rw [Real.rpow_two, ← mul_pow]; exact pow_le_pow_left₀ hσt_pos.le hp.2.2 2
    have h_div_ge : (k₂ ^ 2)⁻¹ * σx ^ (-q) ≤ (ε ^ a) ^ 2 / σt ^ 2 := by
      rw [h_pow, ← div_eq_inv_mul]
      have h_eq : σx ^ (-q) / k₂ ^ 2 = σx ^ (2 * a * p_exp) / (k₂ ^ 2 * σx ^ (2 : ℝ)) := by
        have h_rpow : σx ^ (-q) = σx ^ (2 * a * p_exp) / σx ^ (2 : ℝ) := by
          rw [← Real.rpow_sub hσx_pos]; congr 1; dsimp [q]; ring
        rw [h_rpow, div_div, mul_comm (σx ^ (2 : ℝ))]
      rw [h_eq]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hσx_pos.le _)
        (sq_pos_of_pos hσt_pos) h_σt_sq
    rw [neg_mul, neg_div, neg_le_neg_iff]; exact h_div_ge
  have h_eps_sq_eq : ε ^ (2 : ℕ) = σx ^ (2 * p_exp) := by
    dsimp [ε]; rw [← Real.rpow_natCast (σx ^ p_exp) 2, ← Real.rpow_mul hσx_pos.le]
    congr 1; push_cast; ring
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]; positivity [γ₁.arcLength_nonneg, γ₂.arcLength_nonneg]
  have h_sum1 : varifoldInner σx σt γ₁ γ₂ ≤ ε ^ 2 + A * Real.exp (-(ε ^ a) ^ 2 / σt ^ 2) := by
    dsimp [A]; linarith [h_split, h_term1, h_term2, h_term3, h_term4]
  calc
    varifoldInner σx σt γ₁ γ₂ ≤ ε ^ 2 + A * Real.exp (-(ε ^ a) ^ 2 / σt ^ 2) := h_sum1
    _ ≤ σx ^ (2 * p_exp) + A * Real.exp (-(k₂ ^ 2)⁻¹ * σx ^ (-q)) := by
      rw [← h_eps_sq_eq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left h_exp_le hA_nonneg) _

/-- For two vertex-disjoint parent-child edges $(a_1, b_1)$ and $(a_2, b_2)$
($\{a_1, b_1\} \cap \{a_2, b_2\} = \emptyset$), their edge curves have disjoint compact traces and
hence a strictly positive spatial separation $\delta > 0$, making their varifold inner product
$o\left(\|\mu_{[x_{a_1}, x_{b_1}]}\|_{W^\ast}^2 +
\|\mu_{[x_{a_2}, x_{b_2}]}\|_{W^\ast}^2\right)$. -/
theorem varifoldInner_disjoint_edges_isLittleO
    {a₁ b₁ a₂ b₂ : V} (h₁ : IsParent E.isTree E.r a₁ b₁) (h₂ : IsParent E.isTree E.r a₂ b₂)
    (hdisj : ({a₁, b₁} ∩ {a₂, b₂} : Set V) = ∅)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) :
    (fun p : ℝ × ℝ ↦
        varifoldInner p.1 p.2 (E.edgeCurve a₁ b₁) (E.edgeCurve a₂ b₂)) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦
        varifoldNormSq p.1 p.2 (E.edgeCurve a₁ b₁) +
          varifoldNormSq p.1 p.2 (E.edgeCurve a₂ b₂)) := by
  let γ₁ := E.edgeCurve a₁ b₁
  let γ₂ := E.edgeCurve a₂ b₂
  have hne : (a₁, b₁) ≠ (a₂, b₂) := by
    rintro ⟨rfl, rfl⟩
    have hmem : a₁ ∈ ({a₁, b₁} ∩ {a₁, b₁} : Set V) := by simp
    rw [hdisj] at hmem; exact hmem
  have himg_inter : γ₁.imageSet ∩ γ₂.imageSet = ∅ := by
    rw [E.edgeCurve_imageSet_inter_eq h₁ h₂ hne, hdisj, Set.image_empty]
  have hcomp : IsCompact (γ₁.imageSet ×ˢ γ₂.imageSet) :=
    γ₁.isCompact_imageSet.prod γ₂.isCompact_imageSet
  have hne_prod : (γ₁.imageSet ×ˢ γ₂.imageSet).Nonempty :=
    γ₁.nonempty_imageSet.prod γ₂.nonempty_imageSet
  have hcont_dist : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖q.1 - q.2‖) (γ₁.imageSet ×ˢ γ₂.imageSet) :=
    (continuous_fst.sub continuous_snd).norm.continuousOn
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hcomp.exists_isMinOn hne_prod hcont_dist
  rw [isMinOn_iff] at hmin
  let δ : ℝ := ‖x₀ - y₀‖
  have hδ_pos : 0 < δ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    rintro rfl
    have hmem : x₀ ∈ γ₁.imageSet ∩ γ₂.imageSet := ⟨hx₀, hy₀⟩
    rw [himg_inter] at hmem; exact hmem
  let A : ℝ := γ₁.arcLength * γ₂.arcLength
  let f : ℝ → ℝ := fun σx ↦ A * Real.exp (-δ ^ 2 * σx ^ (-(2 : ℝ)))
  have hf_tendsto : Tendsto (fun σx : ℝ ↦ f σx / σx) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_exp_neg_mul_rpow_neg_div_self (sq_pos_of_pos hδ_pos) zero_lt_two
    simpa [f, mul_div_assoc] using h1.const_mul A
  refine varifoldInner_isLittleO_of_le_fn γ₁ γ₂ (E.edgeCurve_a_lt_b h₁) hk₁ zero_lt_one
    hf_tendsto fun σx σt hp _ ↦ ?_
  rw [mem_varifoldScaleSet_iff] at hp
  have hσx_pos : 0 < σx := hp.1
  have h1 := varifoldInner_le_mul_arcLength_mul_spatial_exp σx σt γ₁ γ₂ hδ_pos.le
    fun x hx y hy ↦ hmin (x, y) ⟨hx, hy⟩
  have h_exp_eq : -δ ^ 2 / σx ^ 2 = -δ ^ 2 * σx ^ (-(2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast σx 2, ← Real.rpow_neg hσx_pos.le]; norm_num
  rwa [h_exp_eq] at h1

/-- Unified asymptotic varifold orthogonality for any two distinct parent-child edges
$(a_1, b_1) \neq (a_2, b_2)$ in an embedded rooted tree satisfying Assumptions 1, 2, and 3. -/
theorem varifoldInner_distinct_edges_isLittleO
    (hA1 : E.SatisfiesAssumption1) (hA2 : E.SatisfiesAssumption2) (hA3 : E.SatisfiesAssumption3)
    {a₁ b₁ a₂ b₂ : V} (h₁ : IsParent E.isTree E.r a₁ b₁) (h₂ : IsParent E.isTree E.r a₂ b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
        varifoldInner p.1 p.2 (E.edgeCurve a₁ b₁) (E.edgeCurve a₂ b₂)) =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦
        varifoldNormSq p.1 p.2 (E.edgeCurve a₁ b₁) +
          varifoldNormSq p.1 p.2 (E.edgeCurve a₂ b₂)) := by
  rcases isChild_pair_classification E.isTree h₁ h₂ hne with
    rfl | rfl | ⟨rfl, hb⟩ | hdisj
  · exact E.varifoldInner_adjacent_path_isLittleO hA1
      ((isSequentialTriple_iff E.isTree E.r _ _ _).mpr ⟨h₁, h₂⟩) hk₁
  · have h_rev := E.varifoldInner_adjacent_path_isLittleO hA1
      ((isSequentialTriple_iff E.isTree E.r _ _ _).mpr ⟨h₂, h₁⟩) (k₂ := k₂) hk₁
    have h_lhs :
        (fun p : ℝ × ℝ ↦ varifoldInner p.1 p.2 (E.edgeCurve b₂ b₁) (E.edgeCurve a₂ b₂)) =
        (fun p : ℝ × ℝ ↦ varifoldInner p.1 p.2 (E.edgeCurve a₂ b₂) (E.edgeCurve b₂ b₁)) := by
      ext p; exact varifoldInner_comm p.1 p.2 _ _
    have h_rhs :
        (fun p : ℝ × ℝ ↦
          varifoldNormSq p.1 p.2 (E.edgeCurve b₂ b₁) +
            varifoldNormSq p.1 p.2 (E.edgeCurve a₂ b₂)) =
        (fun p : ℝ × ℝ ↦
          varifoldNormSq p.1 p.2 (E.edgeCurve a₂ b₂) +
            varifoldNormSq p.1 p.2 (E.edgeCurve b₂ b₁)) := by
      ext p; exact add_comm _ _
    rwa [← h_lhs, ← h_rhs] at h_rev
  · exact E.varifoldInner_branching_edges_isLittleO hA2 hA3
      ((isBranchingTriple_iff E.isTree E.r _ _ _).mpr ⟨h₁, h₂, hb⟩) hk₁ hk₁₂
  · exact E.varifoldInner_disjoint_edges_isLittleO h₁ h₂ hdisj hk₁

end EmbeddedRootedTree

end Papers.arxiv_2507_11313
