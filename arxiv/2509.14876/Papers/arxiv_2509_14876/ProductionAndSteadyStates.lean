module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2509_14876.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neoclassical Production Concavity, Per-Capita Reduction, and Steady States

Per-capita concavity and boundary API for constant-returns-to-scale neoclassical production
functions, aggregate-to-per-capita capital accumulation reduction, and existence, uniqueness, and
comparative statics of the Solow–Swan and modified golden-rule Ramsey steady states for Wang and
Shikhman, *"Ramsey model of optimal growth with Allee effect"* (`arXiv:2509.14876v1`, Section 2).

## Main declarations

- `Papers.arxiv_2509_14876.production_eq_mul_perCapitaOutput`
- `Papers.arxiv_2509_14876.concaveOn_F`
- `Papers.arxiv_2509_14876.strictConcaveOn_perCapitaOutput`
- `Papers.arxiv_2509_14876.deriv_perCapitaOutput_lt_div`
- `Papers.arxiv_2509_14876.strictAntiOn_perCapitaOutput_div`
- `Papers.arxiv_2509_14876.perCapitaCapital_hasDerivAt`
- `Papers.arxiv_2509_14876.existsUnique_solowSteadyState`
- `Papers.arxiv_2509_14876.existsUnique_ramseySteadyState`
- `Papers.arxiv_2509_14876.ramseySteadyState_lt_solowSteadyState`
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2509_14876

/-! ## Per-Capita Concavity API and Joint Concavity of `F` -/

/-- Constant-returns-to-scale representation `F(K, L) = L * f(K / L)` for `K ≥ 0` and `L > 0`. -/
theorem production_eq_mul_perCapitaOutput (P : NeoclassicalProduction)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L) :
    P.F K L = L * perCapitaOutput P (K / L) := by
  have hdiv : 0 ≤ K / L := div_nonneg hK hL.le
  have h1 := P.homog_one hL hdiv zero_le_one
  rw [mul_div_cancel₀ _ hL.ne', mul_one] at h1
  exact h1

/-- Continuity of `perCapitaOutput P` on `[0, ∞)`. -/
theorem continuousOn_perCapitaOutput (P : NeoclassicalProduction) :
    ContinuousOn (perCapitaOutput P) (Ici 0) :=
  P.continuousOn_perCapita

/-- Nonnegativity of `perCapitaOutput P` at `0`. -/
theorem perCapitaOutput_nonneg_zero (P : NeoclassicalProduction) :
    0 ≤ perCapitaOutput P 0 :=
  P.nonneg_zero

/-- Pointwise `HasDerivAt` of `perCapitaOutput P` on `(0, ∞)`. -/
theorem hasDerivAt_perCapitaOutput (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (perCapitaOutput P) (deriv (perCapitaOutput P) k) k :=
  (P.differentiableOn_perCapita k hk).differentiableAt (Ioi_mem_nhds hk) |>.hasDerivAt

/-- Pointwise `HasDerivAt` of `deriv (perCapitaOutput P)` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_perCapitaOutput (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (deriv (perCapitaOutput P)) (deriv (deriv (perCapitaOutput P)) k) k :=
  (P.differentiableOn_deriv k hk).differentiableAt (Ioi_mem_nhds hk) |>.hasDerivAt

/-- Positivity of marginal product `f'(k) > 0` for `k > 0`. -/
theorem deriv_perCapitaOutput_pos (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    0 < deriv (perCapitaOutput P) k :=
  P.deriv_pos hk

/-- Negativity of second derivative `f''(k) < 0` for `k > 0`. -/
theorem deriv2_perCapitaOutput_neg (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    deriv (deriv (perCapitaOutput P)) k < 0 :=
  P.deriv2_neg hk

/-- Strict antitonicity of the marginal product `f'` on `(0, ∞)`. -/
theorem strictAntiOn_deriv_perCapitaOutput (P : NeoclassicalProduction) :
    StrictAntiOn (deriv (perCapitaOutput P)) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun k hk ↦ (P.differentiableOn_deriv k hk).continuousWithinAt) fun k hk ↦ ?_
  rw [interior_Ioi] at hk
  exact P.deriv2_neg hk

/-- Strict monotonicity of `perCapitaOutput P` on `[0, ∞)`. -/
theorem strictMonoOn_perCapitaOutput (P : NeoclassicalProduction) :
    StrictMonoOn (perCapitaOutput P) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) P.continuousOn_perCapita fun k hk ↦ ?_
  rw [interior_Ici] at hk
  exact P.deriv_pos hk

/-- Strict concavity of `perCapitaOutput P` on `[0, ∞)`. -/
theorem strictConcaveOn_perCapitaOutput (P : NeoclassicalProduction) :
    StrictConcaveOn ℝ (Ici 0) (perCapitaOutput P) :=
  StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici (0 : ℝ)) P.continuousOn_perCapita
    (by rw [interior_Ici]; exact strictAntiOn_deriv_perCapitaOutput P)

/-- Joint concavity of `F(K, L)` on `[0, ∞) × (0, ∞)` as the perspective of `perCapitaOutput P`. -/
theorem concaveOn_F (P : NeoclassicalProduction) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ ↦ P.F p.1 p.2) := by
  refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ioi (0 : ℝ)), ?_⟩
  rintro ⟨K₁, L₁⟩ ⟨hK₁, hL₁⟩ ⟨K₂, L₂⟩ ⟨hK₂, hL₂⟩ a b ha hb hab
  change 0 ≤ K₁ at hK₁
  change 0 < L₁ at hL₁
  change 0 ≤ K₂ at hK₂
  change 0 < L₂ at hL₂
  have hL_pos : 0 < a * L₁ + b * L₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      rw [hab, one_mul, zero_mul, zero_add]
      exact hL₂
    · positivity
  have hK_nonneg : 0 ≤ a * K₁ + b * K₂ := by positivity
  simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  rw [production_eq_mul_perCapitaOutput P hK₁ hL₁,
    production_eq_mul_perCapitaOutput P hK₂ hL₂,
    production_eq_mul_perCapitaOutput P hK_nonneg hL_pos]
  let L : ℝ := a * L₁ + b * L₂
  let α : ℝ := a * L₁ / L
  let β : ℝ := b * L₂ / L
  have hα : 0 ≤ α := div_nonneg (mul_nonneg ha hL₁.le) hL_pos.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb hL₂.le) hL_pos.le
  have hαβ : α + β = 1 := by
    dsimp [α, β, L]
    field_simp [hL_pos.ne']
  have hconv := (strictConcaveOn_perCapitaOutput P).concaveOn.2
    (div_nonneg hK₁ hL₁.le) (div_nonneg hK₂ hL₂.le) hα hβ hαβ
  have harg : α • (K₁ / L₁) + β • (K₂ / L₂) = (a * K₁ + b * K₂) / (a * L₁ + b * L₂) := by
    simp only [smul_eq_mul, α, β, L]
    field_simp [hL₁.ne', hL₂.ne', hL_pos.ne']
  rw [harg] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hL_pos.le
  have hLHS : L * (α • perCapitaOutput P (K₁ / L₁) + β • perCapitaOutput P (K₂ / L₂)) =
      a * (L₁ * perCapitaOutput P (K₁ / L₁)) + b * (L₂ * perCapitaOutput P (K₂ / L₂)) := by
    simp only [smul_eq_mul, α, β, L]
    field_simp [hL_pos.ne']
  simpa only [L] using hLHS ▸ hmul

/-- Aggregate-to-per-capita capital accumulation identity: if
`K'(t) = F(K(t), L(t)) - C(t) - δ K(t)` and `L'(t) = n(t) L(t)` with `K(t) ≥ 0` and `L(t) > 0`,
then `k = K / L` satisfies `k'(t) = f(k(t)) - c(t) - (δ + n(t)) k(t)` where `c(t) = C(t) / L(t)`.
-/
theorem perCapitaCapital_hasDerivAt (P : NeoclassicalProduction) {K L C n : ℝ → ℝ}
    {δ t : ℝ} (hKt : 0 ≤ K t) (hLt : 0 < L t)
    (hK : HasDerivAt K (P.F (K t) (L t) - C t - δ * K t) t)
    (hL : HasDerivAt L (n t * L t) t) :
    HasDerivAt (fun s ↦ K s / L s)
      (perCapitaOutput P (K t / L t) - C t / L t - (δ + n t) * (K t / L t)) t := by
  have hd := hK.div hL hLt.ne'
  have hEq : ((P.F (K t) (L t) - C t - δ * K t) * L t - K t * (n t * L t)) / L t ^ 2 =
      perCapitaOutput P (K t / L t) - C t / L t - (δ + n t) * (K t / L t) := by
    rw [production_eq_mul_perCapitaOutput P hKt hLt]
    field_simp [hLt.ne']
    ring
  exact hEq ▸ hd

/-- Positivity of `perCapitaOutput P k` for `k > 0`. -/
theorem perCapitaOutput_pos (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    0 < perCapitaOutput P k :=
  lt_of_le_of_lt P.nonneg_zero (strictMonoOn_perCapitaOutput P le_rfl hk.le hk)

/-- Strict inequality `k * f'(k) < f(k)` for all `k > 0`. -/
theorem mul_deriv_lt_perCapitaOutput (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    k * deriv (perCapitaOutput P) k < perCapitaOutput P k := by
  have hcont : ContinuousOn (perCapitaOutput P) (Icc 0 k) :=
    P.continuousOn_perCapita.mono (fun _ hx ↦ hx.1)
  have hdiff : DifferentiableOn ℝ (perCapitaOutput P) (Ioo 0 k) :=
    P.differentiableOn_perCapita.mono Ioo_subset_Ioi_self
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (perCapitaOutput P) hk hcont hdiff
  have hanti : deriv (perCapitaOutput P) k < deriv (perCapitaOutput P) c :=
    strictAntiOn_deriv_perCapitaOutput P hc.1 hk hc.2
  rw [hslope, sub_zero, lt_div_iff₀ hk, mul_comm] at hanti
  linarith [perCapitaOutput_nonneg_zero P]

/-- Average product strictly exceeds marginal product: `f'(k) < f(k) / k` for all `k > 0`. -/
theorem deriv_perCapitaOutput_lt_div (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput P) k < perCapitaOutput P k / k :=
  (lt_div_iff₀ hk).mpr (by rw [mul_comm]; exact mul_deriv_lt_perCapitaOutput P hk)

/-- Strict antitonicity of the average product `k ↦ f(k) / k` on `(0, ∞)`. -/
theorem strictAntiOn_perCapitaOutput_div (P : NeoclassicalProduction) :
    StrictAntiOn (fun k ↦ perCapitaOutput P k / k) (Ioi 0) := by
  have hcont : ContinuousOn (fun k ↦ perCapitaOutput P k / k) (Ioi 0) :=
    (P.continuousOn_perCapita.mono Ioi_subset_Ici_self).div continuousOn_id
      fun _ hk ↦ ne_of_gt hk
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) hcont fun k hk ↦ ?_
  rw [interior_Ioi] at hk
  have hd : HasDerivAt (fun x ↦ perCapitaOutput P x / x)
      ((deriv (perCapitaOutput P) k * k - perCapitaOutput P k * 1) / k ^ 2) k :=
    (hasDerivAt_perCapitaOutput P hk).div (hasDerivAt_id k) hk.ne'
  rw [hd.deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hk)
  linarith [mul_deriv_lt_perCapitaOutput P hk]

/-! ## Solow and Modified Golden-Rule Ramsey Steady States -/

/-- Uniqueness of solutions to `f(k) / k = m` on `(0, ∞)`. -/
theorem eq_of_perCapitaOutput_div_eq (P : NeoclassicalProduction) {k₁ k₂ m : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : perCapitaOutput P k₁ / k₁ = m) (h₂ : perCapitaOutput P k₂ / k₂ = m) :
    k₁ = k₂ :=
  (strictAntiOn_perCapitaOutput_div P).injOn hk₁ hk₂ (h₁.trans h₂.symm)

/-- Uniqueness of solutions to `f'(k) = y` on `(0, ∞)`. -/
theorem eq_of_deriv_perCapitaOutput_eq (P : NeoclassicalProduction) {k₁ k₂ y : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : deriv (perCapitaOutput P) k₁ = y) (h₂ : deriv (perCapitaOutput P) k₂ = y) :
    k₁ = k₂ :=
  (strictAntiOn_deriv_perCapitaOutput P).injOn hk₁ hk₂ (h₁.trans h₂.symm)

/-- Under Inada conditions, the average product `k ↦ f(k) / k` diverges to `+∞` as `k → 0⁺`. -/
theorem tendsto_perCapitaOutput_div_zero (P : NeoclassicalProduction)
    (hIn : HasInadaConditions P) :
    Tendsto (fun k ↦ perCapitaOutput P k / k) (𝓝[>] 0) atTop :=
  tendsto_atTop_mono' (𝓝[>] 0)
    (eventually_nhdsWithin_of_forall fun _ hk ↦ (deriv_perCapitaOutput_lt_div P hk).le)
    hIn.tendsto_deriv_zero

/-- Under Inada conditions, the average product `k ↦ f(k) / k` converges to `0` as `k → +∞`. -/
theorem tendsto_perCapitaOutput_div_atTop (P : NeoclassicalProduction)
    (hIn : HasInadaConditions P) :
    Tendsto (fun k ↦ perCapitaOutput P k / k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hIn.tendsto_deriv_atTop) (ε / 2) (half_pos hε)
  let K₀ := max K 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hK₀_deriv : deriv (perCapitaOutput P) K₀ < ε / 2 := by
    have hmem := hK K₀ (le_max_left K 1)
    rw [Real.dist_eq, sub_zero, abs_of_pos (deriv_perCapitaOutput_pos P hK₀_pos)] at hmem
    exact hmem
  let M := max (perCapitaOutput P K₀) 0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max (K₀ + 1) (N + 1), fun k hk ↦ ?_⟩
  have hk_K₀ : K₀ < k := lt_of_lt_of_le (lt_add_one K₀) (le_trans (le_max_left _ _) hk)
  have hk_pos : 0 < k := hK₀_pos.trans hk_K₀
  have hcont : ContinuousOn (perCapitaOutput P) (Icc K₀ k) :=
    P.continuousOn_perCapita.mono (fun _ hx ↦ hK₀_pos.le.trans hx.1)
  have hdiff : DifferentiableOn ℝ (perCapitaOutput P) (Ioo K₀ k) :=
    P.differentiableOn_perCapita.mono (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hK₀_pos.le))
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (perCapitaOutput P) hk_K₀ hcont hdiff
  have hc_lt : deriv (perCapitaOutput P) c < ε / 2 :=
    (strictAntiOn_deriv_perCapitaOutput P hK₀_pos (hK₀_pos.trans hc.1) hc.1).trans hK₀_deriv
  have hfk_le : perCapitaOutput P k ≤ perCapitaOutput P K₀ + (ε / 2) * (k - K₀) := by
    have h1 : (perCapitaOutput P k - perCapitaOutput P K₀) / (k - K₀) < ε / 2 :=
      hslope ▸ hc_lt
    rw [div_lt_iff₀ (sub_pos.mpr hk_K₀)] at h1
    linarith
  have hdiv_pos : 0 < perCapitaOutput P k / k := div_pos (perCapitaOutput_pos P hk_pos) hk_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hdiv_pos]
  have hk_N : (N : ℝ) + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hM_div : perCapitaOutput P K₀ / k < ε / 2 := by
    have h1 : perCapitaOutput P K₀ ≤ M := le_max_left _ _
    have h2 : 2 * M / ε < k := lt_of_lt_of_le hN (by linarith)
    rw [div_lt_iff₀ hε] at h2
    rw [div_lt_iff₀ hk_pos]
    nlinarith
  calc
    perCapitaOutput P k / k ≤ (perCapitaOutput P K₀ + (ε / 2) * (k - K₀)) / k :=
      div_le_div_of_nonneg_right hfk_le hk_pos.le
    _ = perCapitaOutput P K₀ / k + (ε / 2) * (1 - K₀ / k) := by
      field_simp [hk_pos.ne']
    _ < ε / 2 + (ε / 2) * 1 := by
      gcongr
      linarith [div_pos hK₀_pos hk_pos]
    _ = ε := by ring

/-- Under Inada conditions, for any effective depreciation rate `m > 0`, there is a unique
Solow–Swan steady state `k > 0` solving `f(k) / k = m`. -/
theorem existsUnique_solowSteadyState (P : NeoclassicalProduction) (hIn : HasInadaConditions P)
    {m : ℝ} (hm : 0 < m) :
    ∃! k : ℝ, 0 < k ∧ perCapitaOutput P k / k = m := by
  have h0 := tendsto_perCapitaOutput_div_zero P hIn
  have htop := tendsto_perCapitaOutput_div_atTop P hIn
  obtain ⟨a, ha_gt, ha_pos⟩ := ((tendsto_atTop.mp h0 (m + 1)).and self_mem_nhdsWithin).exists
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp htop (m / 2) (half_pos hm)
  let b := max (a + 1) B
  have hab : a < b := lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)
  have hb_mem := hB b (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (perCapitaOutput_pos P (ha_pos.trans hab))
    (ha_pos.trans hab))] at hb_mem
  have hcont : ContinuousOn (fun k ↦ perCapitaOutput P k / k) (Icc a b) :=
    ContinuousOn.div
      (P.continuousOn_perCapita.mono fun x (hx : x ∈ Icc a b) ↦ ha_pos.le.trans hx.1)
      continuousOn_id
      fun x (hx : x ∈ Icc a b) ↦ ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
  have hm_mem : m ∈ Icc (perCapitaOutput P b / b) (perCapitaOutput P a / a) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨k, hk_icc, hk_eq⟩ := intermediate_value_Icc' hab.le hcont hm_mem
  have hk_pos : 0 < k := lt_of_lt_of_le ha_pos hk_icc.1
  exact ⟨k, ⟨hk_pos, hk_eq⟩, fun k' ⟨hk'_pos, hk'_eq⟩ ↦
    eq_of_perCapitaOutput_div_eq P hk'_pos hk_pos hk'_eq hk_eq⟩

/-- Under Inada conditions, for any discount-plus-depreciation rate `y > 0`, there is a unique
modified golden-rule steady state `k > 0` solving `f'(k) = y`. -/
theorem existsUnique_ramseySteadyState (P : NeoclassicalProduction) (hIn : HasInadaConditions P)
    {y : ℝ} (hy : 0 < y) :
    ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput P) k = y := by
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((tendsto_atTop.mp hIn.tendsto_deriv_zero (y + 1)).and self_mem_nhdsWithin).exists
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hIn.tendsto_deriv_atTop (y / 2) (half_pos hy)
  let b := max (a + 1) B
  have hab : a < b := lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)
  have hb_mem := hB b (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (deriv_perCapitaOutput_pos P (ha_pos.trans hab))] at hb_mem
  have hcont : ContinuousOn (deriv (perCapitaOutput P)) (Icc a b) := fun x hx ↦
    (hasDerivAt_deriv_perCapitaOutput P
      (lt_of_lt_of_le ha_pos hx.1)).continuousAt.continuousWithinAt
  have hy_mem : y ∈ Icc (deriv (perCapitaOutput P) b) (deriv (perCapitaOutput P) a) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨k, hk_icc, hk_eq⟩ := intermediate_value_Icc' hab.le hcont hy_mem
  have hk_pos : 0 < k := lt_of_lt_of_le ha_pos hk_icc.1
  exact ⟨k, ⟨hk_pos, hk_eq⟩, fun k' ⟨hk'_pos, hk'_eq⟩ ↦
    eq_of_deriv_perCapitaOutput_eq P hk'_pos hk_pos hk'_eq hk_eq⟩

/-- Specification of `solowSteadyState P δ ν` whenever an equilibrium exists on `(0, ∞)`. -/
theorem solowSteadyState_spec_of_exists (P : NeoclassicalProduction) {δ ν : ℝ}
    (hex : ∃ k > 0, perCapitaOutput P k / k = δ + ν) :
    0 < solowSteadyState P δ ν ∧
      perCapitaOutput P (solowSteadyState P δ ν) / solowSteadyState P δ ν = δ + ν := by
  rw [solowSteadyState_def]
  exact Classical.epsilon_spec hex

/-- Specification of `solowSteadyState P δ ν` under Inada conditions when `0 < δ + ν`. -/
theorem solowSteadyState_spec (P : NeoclassicalProduction) (hIn : HasInadaConditions P)
    {δ ν : ℝ} (hpos : 0 < δ + ν) :
    0 < solowSteadyState P δ ν ∧
      perCapitaOutput P (solowSteadyState P δ ν) / solowSteadyState P δ ν = δ + ν :=
  solowSteadyState_spec_of_exists P (existsUnique_solowSteadyState P hIn hpos).exists

/-- Characterization of `solowSteadyState P δ ν` when an equilibrium exists on `(0, ∞)`. -/
theorem eq_solowSteadyState_of_exists (P : NeoclassicalProduction) {δ ν k : ℝ}
    (hex : ∃ k₀ > 0, perCapitaOutput P k₀ / k₀ = δ + ν)
    (hk : 0 < k) (heq : perCapitaOutput P k / k = δ + ν) :
    k = solowSteadyState P δ ν := by
  have hs := solowSteadyState_spec_of_exists P hex
  exact eq_of_perCapitaOutput_div_eq P hk hs.1 heq hs.2

/-- Strict antitonicity of `solowSteadyState P δ ν` in `ν`: if `ν₁ < ν₂`, then
`solowSteadyState P δ ν₂ < solowSteadyState P δ ν₁`. -/
theorem solowSteadyState_lt_of_lt (P : NeoclassicalProduction) {δ ν₁ ν₂ : ℝ}
    (hex₁ : ∃ k > 0, perCapitaOutput P k / k = δ + ν₁)
    (hex₂ : ∃ k > 0, perCapitaOutput P k / k = δ + ν₂)
    (hν : ν₁ < ν₂) :
    solowSteadyState P δ ν₂ < solowSteadyState P δ ν₁ := by
  have hs₁ := solowSteadyState_spec_of_exists P hex₁
  have hs₂ := solowSteadyState_spec_of_exists P hex₂
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : δ + ν₁ = δ + ν₂ := hs₁.2.symm.trans (heq ▸ hs₂.2)
    linarith
  · have hdiv := strictAntiOn_perCapitaOutput_div P hs₁.1 hs₂.1 hlt
    linarith [hs₁.2, hs₂.2]

/-- Specification of `ramseySteadyState P ρ δ ν` whenever `ρ + δ + ν` is in the range of `f'`. -/
theorem ramseySteadyState_spec_of_exists (P : NeoclassicalProduction) {ρ δ ν : ℝ}
    (hex : ∃ k > 0, deriv (perCapitaOutput P) k = ρ + δ + ν) :
    0 < ramseySteadyState P ρ δ ν ∧
      deriv (perCapitaOutput P) (ramseySteadyState P ρ δ ν) = ρ + δ + ν := by
  rw [ramseySteadyState_def]
  exact Classical.epsilon_spec hex

/-- Specification of `ramseySteadyState P ρ δ ν` under Inada conditions when `0 < ρ + δ + ν`. -/
theorem ramseySteadyState_spec (P : NeoclassicalProduction) (hIn : HasInadaConditions P)
    {ρ δ ν : ℝ} (hpos : 0 < ρ + δ + ν) :
    0 < ramseySteadyState P ρ δ ν ∧
      deriv (perCapitaOutput P) (ramseySteadyState P ρ δ ν) = ρ + δ + ν :=
  ramseySteadyState_spec_of_exists P (existsUnique_ramseySteadyState P hIn hpos).exists

/-- Characterization of `ramseySteadyState P ρ δ ν`. -/
theorem eq_ramseySteadyState_of_exists (P : NeoclassicalProduction) {ρ δ ν k : ℝ}
    (hex : ∃ k₀ > 0, deriv (perCapitaOutput P) k₀ = ρ + δ + ν)
    (hk : 0 < k) (heq : deriv (perCapitaOutput P) k = ρ + δ + ν) :
    k = ramseySteadyState P ρ δ ν := by
  have hs := ramseySteadyState_spec_of_exists P hex
  exact eq_of_deriv_perCapitaOutput_eq P hk hs.1 heq hs.2

/-- Strict antitonicity of `ramseySteadyState P ρ δ ν` in `ν`: if `ν₁ < ν₂`, then
`ramseySteadyState P ρ δ ν₂ < ramseySteadyState P ρ δ ν₁`. -/
theorem ramseySteadyState_lt_of_lt (P : NeoclassicalProduction) {ρ δ ν₁ ν₂ : ℝ}
    (hex₁ : ∃ k > 0, deriv (perCapitaOutput P) k = ρ + δ + ν₁)
    (hex₂ : ∃ k > 0, deriv (perCapitaOutput P) k = ρ + δ + ν₂)
    (hν : ν₁ < ν₂) :
    ramseySteadyState P ρ δ ν₂ < ramseySteadyState P ρ δ ν₁ := by
  have hs₁ := ramseySteadyState_spec_of_exists P hex₁
  have hs₂ := ramseySteadyState_spec_of_exists P hex₂
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : ρ + δ + ν₁ = ρ + δ + ν₂ := hs₁.2.symm.trans (heq ▸ hs₂.2)
    linarith
  · have hder := strictAntiOn_deriv_perCapitaOutput P hs₁.1 hs₂.1 hlt
    linarith [hs₁.2, hs₂.2]

/-- The modified golden-rule steady state is strictly smaller than the Solow steady state:
`ramseySteadyState P ρ δ ν < solowSteadyState P δ ν` when `0 < ρ`. -/
theorem ramseySteadyState_lt_solowSteadyState (P : NeoclassicalProduction) {ρ δ ν : ℝ}
    (hρ : 0 < ρ)
    (hexR : ∃ k > 0, deriv (perCapitaOutput P) k = ρ + δ + ν)
    (hexS : ∃ k > 0, perCapitaOutput P k / k = δ + ν) :
    ramseySteadyState P ρ δ ν < solowSteadyState P δ ν := by
  have hR := ramseySteadyState_spec_of_exists P hexR
  have hS := solowSteadyState_spec_of_exists P hexS
  by_contra! hle
  have h1 : deriv (perCapitaOutput P) (ramseySteadyState P ρ δ ν) ≤
      deriv (perCapitaOutput P) (solowSteadyState P δ ν) :=
    (strictAntiOn_deriv_perCapitaOutput P).antitoneOn hS.1 hR.1 hle
  have h2 := deriv_perCapitaOutput_lt_div P hS.1
  linarith [hR.2, hS.2]

end Papers.arxiv_2509_14876

end
