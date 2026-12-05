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

public import Papers.arxiv_2509_14876.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady-State Consumption-to-Capital Gap, Sublinear Production API, and Cobb–Douglas Example

Core definitions and shared analytical infrastructure for the production examples in Section 3.3
of Wang and Shikhman, *"Ramsey model of optimal growth with Allee effect"* (`arXiv:2509.14876v1`),
formalized under standard Lean axioms:

1. **Average-minus-marginal product gap `avgMinusMarg` and steady-state ratio difference**:
   Definition `avgMinusMarg` (`h(k) = f(k) / k - f'(k)`), its derivative decomposition into
   negative `(k * f'(k) - f(k)) / k ^ 2` and positive `-f''(k)`, modified golden-rule
   consumption `ramseySteadyConsumption`, the ratio-difference identity
   `c_{∞, -r} / k_{∞, -r} - c_{∞, 0} / k_{∞, 0} = h(k_{∞, -r}) - h(k_{∞, 0})`, and strict
   consumption ordering `c_{∞, 0} < c_{∞, -r}`.
2. **Reusable sublinear production and unimodal `avgMinusMarg` infrastructure**:
   Constant-returns-to-scale constructor `mkSublinearProd` from per-capita profile `f`, inverse
   steady-state characterization `existsUnique_ramseySteadyState_of_inv`, unimodal sign-factor
   criterion `unimodal_avgMinusMarg_of_factor`, and regime sign lemmas `dx_pos_of_strictMonoOn`
   and `dx_neg_of_strictAntiOn`.
3. **Cobb–Douglas production (`cobbDouglasProd`, `f(k) = k ^ α`, `0 < α < 1`)**:
   Inada conditions, explicit formula `h(k) = (1 - α) * k ^ (α - 1)`, explicit negative derivative
   `h'(k) < 0` (`deriv_avgMinusMarg_cobbDouglas_neg`), strict antitonicity of `h` on `(0, ∞)`, and
   unconditional negativity `D_x < 0` whenever `A.r < R.δ`.

## Main declarations

- `Papers.arxiv_2509_14876.avgMinusMarg`,
  `Papers.arxiv_2509_14876.hasDerivAt_avgMinusMarg`,
  `Papers.arxiv_2509_14876.ramseySteadyConsumption`,
  `Papers.arxiv_2509_14876.steadyStateRatioDiff_eq_avgMinusMarg_sub`,
  `Papers.arxiv_2509_14876.ramseySteadyConsumption_zero_lt_neg_r`.
- `Papers.arxiv_2509_14876.unimodal_avgMinusMarg_of_factor`,
  `Papers.arxiv_2509_14876.mkSublinearProd`,
  `Papers.arxiv_2509_14876.perCapitaOutput_mkSublinearProd`,
  `Papers.arxiv_2509_14876.hasDerivAt_mkSublinearProd`,
  `Papers.arxiv_2509_14876.existsUnique_ramseySteadyState_of_inv`,
  `Papers.arxiv_2509_14876.ramseySteadyState_eq_of_inv`,
  `Papers.arxiv_2509_14876.dx_pos_of_strictMonoOn`,
  `Papers.arxiv_2509_14876.dx_neg_of_strictAntiOn`.
- `Papers.arxiv_2509_14876.cobbDouglasProd`,
  `Papers.arxiv_2509_14876.hasInadaConditions_cobbDouglas`,
  `Papers.arxiv_2509_14876.avgMinusMarg_cobbDouglas`,
  `Papers.arxiv_2509_14876.deriv_avgMinusMarg_cobbDouglas_neg`,
  `Papers.arxiv_2509_14876.strictAntiOn_avgMinusMarg_cobbDouglas`,
  `Papers.arxiv_2509_14876.cobbDouglas_dx_neg`,
  `Papers.arxiv_2509_14876.cobbDouglas_steadyStateRatioDiff_neg`.

## Source correspondence

* `AIMS_template.tex`: Section 3.3, general `D_x` / `h(k)`
  decomposition and Cobb–Douglas production example.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2509_14876

/-! ## General Average-Minus-Marginal Product and Steady-State Ratio Difference -/

/-- Auxiliary function `h(k) = f(k) / k - f'(k)` measuring the gap between average and
marginal product of capital on `(0, ∞)`. -/
@[expose] def avgMinusMarg (P : NeoclassicalProduction) (k : ℝ) : ℝ :=
  perCapitaOutput P k / k - deriv (perCapitaOutput P) k

/-- Definitional equation for `avgMinusMarg`. -/
theorem avgMinusMarg_def (P : NeoclassicalProduction) :
    avgMinusMarg P = fun k ↦ perCapitaOutput P k / k - deriv (perCapitaOutput P) k := rfl

/-- Pointwise evaluation of `avgMinusMarg`. -/
@[simp, grind =]
theorem avgMinusMarg_apply (P : NeoclassicalProduction) (k : ℝ) :
    avgMinusMarg P k = perCapitaOutput P k / k - deriv (perCapitaOutput P) k := rfl

/-- Derivative of `avgMinusMarg P` at any `k > 0`:
`h'(k) = (k * f'(k) - f(k)) / k ^ 2 - f''(k)`. -/
theorem hasDerivAt_avgMinusMarg (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (avgMinusMarg P)
      ((k * deriv (perCapitaOutput P) k - perCapitaOutput P k) / k ^ 2 -
        deriv (deriv (perCapitaOutput P)) k) k := by
  refine (((hasDerivAt_perCapitaOutput P hk).div (hasDerivAt_id k) hk.ne').sub
    (hasDerivAt_deriv_perCapitaOutput P hk)).congr_deriv ?_
  rw [id_eq, mul_one, mul_comm (deriv (perCapitaOutput P) k) k]

/-- Pointwise value of `deriv (avgMinusMarg P) k` for `k > 0`. -/
theorem deriv_avgMinusMarg (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    deriv (avgMinusMarg P) k =
      (k * deriv (perCapitaOutput P) k - perCapitaOutput P k) / k ^ 2 -
        deriv (deriv (perCapitaOutput P)) k :=
  (hasDerivAt_avgMinusMarg P hk).deriv

/-- The first term `(k * f'(k) - f(k)) / k ^ 2` in `h'(k)` is strictly negative for `k > 0`. -/
theorem avgMinusMarg_firstTerm_neg (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    (k * deriv (perCapitaOutput P) k - perCapitaOutput P k) / k ^ 2 < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr (mul_deriv_lt_perCapitaOutput P hk)) (sq_pos_of_pos hk)

/-- The second term `-f''(k)` in `h'(k)` is strictly positive for `k > 0`. -/
theorem avgMinusMarg_secondTerm_pos (P : NeoclassicalProduction) {k : ℝ} (hk : 0 < k) :
    0 < -deriv (deriv (perCapitaOutput P)) k :=
  neg_pos.mpr (deriv2_perCapitaOutput_neg P hk)

/-- Modified golden-rule steady-state consumption per unit of labour
`c_{∞, ν} = f(k_{∞, ν}) - (δ + ν) * k_{∞, ν}`. -/
@[expose] def ramseySteadyConsumption (P : NeoclassicalProduction) (R : RamseyParams)
    (ν : ℝ) : ℝ :=
  perCapitaOutput P (ramseySteadyState P R.ρ R.δ ν) -
    (R.δ + ν) * ramseySteadyState P R.ρ R.δ ν

/-- Definitional equation for `ramseySteadyConsumption`. -/
theorem ramseySteadyConsumption_def (P : NeoclassicalProduction) (R : RamseyParams) :
    ramseySteadyConsumption P R = fun ν ↦
      perCapitaOutput P (ramseySteadyState P R.ρ R.δ ν) -
        (R.δ + ν) * ramseySteadyState P R.ρ R.δ ν := rfl

/-- Pointwise evaluation of `ramseySteadyConsumption`. -/
@[simp, grind =]
theorem ramseySteadyConsumption_apply (P : NeoclassicalProduction) (R : RamseyParams) (ν : ℝ) :
    ramseySteadyConsumption P R ν =
      perCapitaOutput P (ramseySteadyState P R.ρ R.δ ν) -
        (R.δ + ν) * ramseySteadyState P R.ρ R.δ ν := rfl

/-- At any `k > 0` satisfying `f'(k) = ρ + δ + ν`, the consumption-to-capital ratio satisfies
`(f(k) - (δ + ν) * k) / k = avgMinusMarg P k + ρ`. -/
theorem steadyStateRatio_eq_avgMinusMarg_add (P : NeoclassicalProduction) (R : RamseyParams)
    {ν k : ℝ} (hk : 0 < k) (hderiv : deriv (perCapitaOutput P) k = R.ρ + R.δ + ν) :
    (perCapitaOutput P k - (R.δ + ν) * k) / k = avgMinusMarg P k + R.ρ := by
  rw [avgMinusMarg_apply, hderiv]; field_simp [hk.ne']; ring

/-- Steady-state consumption-to-capital ratio difference in terms of `avgMinusMarg P`:
`c_{∞, -r} / k_{∞, -r} - c_{∞, 0} / k_{∞, 0} = h(k_{∞, -r}) - h(k_{∞, 0})`. -/
theorem steadyStateRatioDiff_eq_avgMinusMarg_sub_of_eq
    (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    {k_neg_r k_zero : ℝ} (hk_neg_r : 0 < k_neg_r) (hk_zero : 0 < k_zero)
    (hd_neg_r : deriv (perCapitaOutput P) k_neg_r = R.ρ + R.δ - A.r)
    (hd_zero : deriv (perCapitaOutput P) k_zero = R.ρ + R.δ) :
    (perCapitaOutput P k_neg_r - (R.δ - A.r) * k_neg_r) / k_neg_r -
      (perCapitaOutput P k_zero - R.δ * k_zero) / k_zero =
    avgMinusMarg P k_neg_r - avgMinusMarg P k_zero := by
  have h1 := steadyStateRatio_eq_avgMinusMarg_add P R (ν := -A.r) hk_neg_r (by linarith)
  have h2 := steadyStateRatio_eq_avgMinusMarg_add P R (ν := 0) hk_zero (by linarith)
  rw [show R.δ + -A.r = R.δ - A.r by ring] at h1; rw [add_zero] at h2; linarith

/-- Steady-state consumption-to-capital ratio difference `D_x` expressed via `avgMinusMarg P` at
the canonical Ramsey steady states `ramseySteadyState P R.ρ R.δ (-A.r)` and
`ramseySteadyState P R.ρ R.δ 0`. -/
theorem steadyStateRatioDiff_eq_avgMinusMarg_sub
    (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (hex_neg_r : ∃ k > 0, deriv (perCapitaOutput P) k = R.ρ + R.δ + (-A.r))
    (hex_zero : ∃ k > 0, deriv (perCapitaOutput P) k = R.ρ + R.δ + 0) :
    ramseySteadyConsumption P R (-A.r) / ramseySteadyState P R.ρ R.δ (-A.r) -
      ramseySteadyConsumption P R 0 / ramseySteadyState P R.ρ R.δ 0 =
    avgMinusMarg P (ramseySteadyState P R.ρ R.δ (-A.r)) -
      avgMinusMarg P (ramseySteadyState P R.ρ R.δ 0) := by
  have hs1 := ramseySteadyState_spec_of_exists P hex_neg_r
  have hs2 := ramseySteadyState_spec_of_exists P hex_zero
  rw [ramseySteadyConsumption_apply, ramseySteadyConsumption_apply]
  linarith [steadyStateRatio_eq_avgMinusMarg_add P R hs1.1 hs1.2,
    steadyStateRatio_eq_avgMinusMarg_add P R hs2.1 hs2.2]

/-- Steady-state per-capita consumption is strictly higher in the Allee extinction regime
(`ν = -r`) than in the saturation regime (`ν = 0`) whenever both interior steady states exist. -/
theorem ramseySteadyConsumption_zero_lt_neg_r
    (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (hex_neg_r : ∃ k > 0, deriv (perCapitaOutput P) k = R.ρ + R.δ + (-A.r))
    (hex_zero : ∃ k > 0, deriv (perCapitaOutput P) k = R.ρ + R.δ + 0) :
    ramseySteadyConsumption P R 0 < ramseySteadyConsumption P R (-A.r) := by
  have hs1 := ramseySteadyState_spec_of_exists P hex_neg_r
  have hs2 := ramseySteadyState_spec_of_exists P hex_zero
  set k1 := ramseySteadyState P R.ρ R.δ (-A.r)
  set k0 := ramseySteadyState P R.ρ R.δ 0
  have hk_lt : k0 < k1 := ramseySteadyState_lt_of_lt P hex_neg_r hex_zero (neg_lt_zero.mpr A.r_pos)
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (perCapitaOutput P) hk_lt
    (P.continuousOn_perCapita.mono fun _ hx ↦ hs2.1.le.trans hx.1)
    (P.differentiableOn_perCapita.mono (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hs2.1.le)))
  have hf_diff : deriv (perCapitaOutput P) k1 * (k1 - k0) ≤
      perCapitaOutput P k1 - perCapitaOutput P k0 :=
    (le_div_iff₀ (sub_pos.mpr hk_lt)).mp
      (hslope ▸ (strictAntiOn_deriv_perCapitaOutput P).antitoneOn (hs2.1.trans hξ.1) hs1.1 hξ.2.le)
  rw [ramseySteadyConsumption_apply, ramseySteadyConsumption_apply]
  nlinarith [hs1.2, mul_pos R.ρ_pos (sub_pos.mpr hk_lt), mul_pos A.r_pos hs2.1]

/-! ## Shared Unimodality, Sublinear Production, and Regime Comparison Helpers -/

/-- Unimodality criterion for `avgMinusMarg P`: if `deriv (avgMinusMarg P) k = w k * ψ k` on
`(0, ∞)` with `w k > 0` and `ψ` shares the sign of a function `φ` satisfying `φ 0 = 0`, strict
monotonicity on `[0, 1]`, strict antitonicity on `[1, ∞)`, continuity on `[a, b]`
(`1 ≤ a < b`), `φ a > 0`, and `φ b < 0`, then `avgMinusMarg P` has a unique positive critical
point `k* ∈ (a, b)`, is strictly increasing on `(0, k*]`, and is strictly decreasing on
`[k*, ∞)`. -/
theorem unimodal_avgMinusMarg_of_factor (P : NeoclassicalProduction) (φ ψ w : ℝ → ℝ)
    {a b : ℝ} (ha1 : 1 ≤ a) (hab : a < b)
    (hfac : ∀ k > 0, deriv (avgMinusMarg P) k = w k * ψ k) (hw : ∀ k > 0, 0 < w k)
    (hzero : ∀ k, ψ k = 0 → φ k = 0)
    (hpos_iff : ∀ k, 0 < ψ k ↔ 0 < φ k) (hneg_iff : ∀ k, ψ k < 0 ↔ φ k < 0)
    (hcont : ContinuousOn φ (Icc a b)) (hmono : StrictMonoOn φ (Icc 0 1)) (h0 : φ 0 = 0)
    (hanti : StrictAntiOn φ (Ici 1)) (ha_pos : 0 < φ a) (hb_neg : φ b < 0) :
    (∃! kStar : ℝ, 0 < kStar ∧ deriv (avgMinusMarg P) kStar = 0) ∧
      (a < Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg P) kStar = 0) ∧
        Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg P) kStar = 0) < b) ∧
      StrictMonoOn (avgMinusMarg P)
        (Ioc 0 (Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg P) kStar = 0))) ∧
      StrictAntiOn (avgMinusMarg P)
        (Ici (Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg P) kStar = 0))) := by
  have hpos_Ioc : ∀ k ∈ Ioc 0 1, 0 < φ k := fun k hk ↦ by
    linarith [hmono ⟨le_rfl, zero_le_one⟩ ⟨hk.1.le, hk.2⟩ hk.1]
  obtain ⟨k₀, hk₀_icc, hk₀_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_neg.le, ha_pos.le⟩
  have hk₀_pos : 0 < k₀ := by linarith [ha1, hk₀_icc.1]
  have hφ_of_d : ∀ k > 0, deriv (avgMinusMarg P) k = 0 → φ k = 0 := fun k hk hd ↦
    hzero k ((mul_eq_zero.mp (hfac k hk ▸ hd)).resolve_left (hw k hk).ne')
  have hex : ∃! kStar : ℝ, 0 < kStar ∧ deriv (avgMinusMarg P) kStar = 0 := by
    refine ⟨k₀, ⟨hk₀_pos, ?_⟩, fun k ⟨hk, hd⟩ ↦ ?_⟩
    · rw [hfac k₀ hk₀_pos, show ψ k₀ = 0 by
        by_contra! hne; rcases hne.lt_or_gt with h | h
        · exact absurd ((hneg_iff k₀).mp h) (by linarith)
        · exact absurd ((hpos_iff k₀).mp h) (by linarith), mul_zero]
    · have hk1 : 1 ≤ k := by by_contra! hlt; linarith [hpos_Ioc k ⟨hk, hlt.le⟩, hφ_of_d k hk hd]
      exact hanti.injOn hk1 (ha1.trans hk₀_icc.1) ((hφ_of_d k hk hd).trans hk₀_eq.symm)
  set kStar := Classical.epsilon (fun kStar ↦ 0 < kStar ∧ deriv (avgMinusMarg P) kStar = 0)
  have hs := Classical.epsilon_spec hex.exists
  have hφ_eq : φ kStar = 0 := hφ_of_d kStar hs.1 hs.2
  have hk1 : 1 ≤ kStar := by by_contra! hlt; linarith [hpos_Ioc kStar ⟨hs.1, hlt.le⟩]
  have ha_lt : a < kStar := by by_contra! hle; linarith [hanti.antitoneOn hk1 ha1 hle, ha_pos]
  have hlt_b : kStar < b := by
    by_contra! hle; linarith [hanti.antitoneOn (ha1.trans hab.le) hk1 hle, hb_neg]
  have hcont_h : ∀ x ∈ Ioi (0 : ℝ), ContinuousAt (avgMinusMarg P) x := fun x hx ↦
    (hasDerivAt_avgMinusMarg P (mem_Ioi.mp hx)).continuousAt
  refine ⟨hex, ⟨ha_lt, hlt_b⟩,
    strictMonoOn_of_deriv_pos (convex_Ioc 0 kStar)
      (fun x hx ↦ (hcont_h x hx.1).continuousWithinAt) fun x hx ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Ici kStar)
      (fun x hx ↦ (hcont_h x (lt_of_lt_of_le hs.1 hx)).continuousWithinAt) fun x hx ↦ ?_⟩
  · rw [interior_Ioc] at hx; rw [hfac x hx.1]; refine mul_pos (hw x hx.1) ((hpos_iff x).mpr ?_)
    rcases le_or_gt x 1 with hx_le | hx_gt
    · exact hpos_Ioc x ⟨hx.1, hx_le⟩
    · linarith [hanti hx_gt.le hk1 hx.2]
  · rw [interior_Ici] at hx; rw [hfac x (hs.1.trans hx)]
    exact mul_neg_of_pos_of_neg (hw x (hs.1.trans hx))
      ((hneg_iff x).mpr (by linarith [hanti hk1 (hk1.trans hx.le) hx]))

private theorem mkSublinear_eventuallyEq (f : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    (fun x : ℝ ↦ if 0 < (1 : ℝ) then 1 * f (max x 0 / 1) else 0) =ᶠ[𝓝 k] f := by
  filter_upwards [Ioi_mem_nhds hk] with x hx; simp [le_of_lt hx]

private theorem mkSublinear_deriv_eventuallyEq (f f' : ℝ → ℝ)
    (hfD : ∀ k > 0, HasDerivAt f (f' k) k) {k : ℝ} (hk : 0 < k) :
    (deriv fun x : ℝ ↦ if 0 < (1 : ℝ) then 1 * f (max x 0 / 1) else 0) =ᶠ[𝓝 k] f' := by
  filter_upwards [Ioi_mem_nhds hk] with x hx
  exact ((hfD x hx).congr_of_eventuallyEq (mkSublinear_eventuallyEq f hx)).deriv

/-- Constructs a constant-returns-to-scale `NeoclassicalProduction`
`F(K, L) = L * f (max K 0 / L)` (for `L > 0`, and `0` otherwise) from a per-capita profile `f`
with `f 0 = 0`, continuous on `[0, ∞)`, and twice differentiable on `(0, ∞)` with `f' > 0` and
`f'' < 0`. -/
def mkSublinearProd (f f' f'' : ℝ → ℝ)
    (hfC : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0)
    (hfD : ∀ k > 0, HasDerivAt f (f' k) k) (hf'pos : ∀ k > 0, 0 < f' k)
    (hf'D : ∀ k > 0, HasDerivAt f' (f'' k) k) (hf''neg : ∀ k > 0, f'' k < 0) :
    NeoclassicalProduction where
  F K L := if 0 < L then L * f (max K 0 / L) else 0
  homog_one := by
    intro a K L ha hK hL
    rcases lt_or_eq_of_le hL with hL_pos | rfl
    · simp only [mul_pos ha hL_pos, hL_pos, ↓reduceIte, max_eq_left (mul_nonneg ha.le hK),
        max_eq_left hK, show a * K / (a * L) = K / L by field_simp [ha.ne'], mul_assoc]
    · simp
  continuousOn_perCapita := hfC.congr fun k hk ↦ by simp [mem_Ici.mp hk]
  nonneg_zero := by simp [hf0]
  differentiableOn_perCapita := fun k hk ↦
    ((hfD k (mem_Ioi.mp hk)).congr_of_eventuallyEq
      (mkSublinear_eventuallyEq f (mem_Ioi.mp hk))).differentiableAt.differentiableWithinAt
  deriv_pos := by
    intro k hk; rw [(mkSublinear_deriv_eventuallyEq f f' hfD hk).eq_of_nhds]; exact hf'pos k hk
  differentiableOn_deriv := DifferentiableOn.congr
    (fun k hk ↦ (hf'D k (mem_Ioi.mp hk)).differentiableAt.differentiableWithinAt)
    fun k hk ↦ (mkSublinear_deriv_eventuallyEq f f' hfD (mem_Ioi.mp hk)).eq_of_nhds
  deriv2_neg := by
    intro k hk
    rw [((hf'D k hk).congr_of_eventuallyEq (mkSublinear_deriv_eventuallyEq f f' hfD hk)).deriv]
    exact hf''neg k hk

/-- Aggregate production formula for `mkSublinearProd`: `L * f (max K 0 / L)` for `L > 0` and `0`
otherwise. -/
theorem mkSublinearProd_F (f f' f'' : ℝ → ℝ)
    (hfC : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0)
    (hfD : ∀ k > 0, HasDerivAt f (f' k) k) (hf'pos : ∀ k > 0, 0 < f' k)
    (hf'D : ∀ k > 0, HasDerivAt f' (f'' k) k) (hf''neg : ∀ k > 0, f'' k < 0)
    (K L : ℝ) :
    (mkSublinearProd f f' f'' hfC hf0 hfD hf'pos hf'D hf''neg).F K L =
      if 0 < L then L * f (max K 0 / L) else 0 := by rfl

/-- Per-capita output of `mkSublinearProd` equals `f k` for all `k ≥ 0`. -/
theorem perCapitaOutput_mkSublinearProd (f f' f'' : ℝ → ℝ)
    (hfC : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0)
    (hfD : ∀ k > 0, HasDerivAt f (f' k) k) (hf'pos : ∀ k > 0, 0 < f' k)
    (hf'D : ∀ k > 0, HasDerivAt f' (f'' k) k) (hf''neg : ∀ k > 0, f'' k < 0)
    {k : ℝ} (hk : 0 ≤ k) :
    perCapitaOutput (mkSublinearProd f f' f'' hfC hf0 hfD hf'pos hf'D hf''neg) k = f k := by
  rw [perCapitaOutput_apply]; simp [mkSublinearProd, hk]

/-- Pointwise derivative of `perCapitaOutput (mkSublinearProd ...)` equals `f' k` for `k > 0`. -/
theorem hasDerivAt_mkSublinearProd (f f' f'' : ℝ → ℝ)
    (hfC : ContinuousOn f (Ici 0)) (hf0 : f 0 = 0)
    (hfD : ∀ k > 0, HasDerivAt f (f' k) k) (hf'pos : ∀ k > 0, 0 < f' k)
    (hf'D : ∀ k > 0, HasDerivAt f' (f'' k) k) (hf''neg : ∀ k > 0, f'' k < 0)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (perCapitaOutput (mkSublinearProd f f' f'' hfC hf0 hfD hf'pos hf'D hf''neg))
      (f' k) k := by
  refine (hfD k hk).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hk] with x hx
  exact perCapitaOutput_mkSublinearProd f f' f'' hfC hf0 hfD hf'pos hf'D hf''neg (le_of_lt hx)

/-- Existence and uniqueness of modified golden-rule steady states on `(0, ∞)` for any
`y ∈ (0, 1)` from an explicit positive right-inverse `g` of `deriv (perCapitaOutput P)`. -/
theorem existsUnique_ramseySteadyState_of_inv (P : NeoclassicalProduction)
    (g : ℝ → ℝ) (hg_pos : ∀ y ∈ Ioo 0 1, 0 < g y)
    (hfg : ∀ y ∈ Ioo 0 1, deriv (perCapitaOutput P) (g y) = y)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput P) k = y :=
  ⟨g y, ⟨hg_pos y ⟨hy0, hy1⟩, hfg y ⟨hy0, hy1⟩⟩, fun _ ⟨hk, heq⟩ ↦
    eq_of_deriv_perCapitaOutput_eq P hk (hg_pos y ⟨hy0, hy1⟩) heq (hfg y ⟨hy0, hy1⟩)⟩

/-- Closed-form identification `ramseySteadyState P ρ δ ν = g (ρ + δ + ν)` when
`0 < ρ + δ + ν < 1` and `g` is a positive right-inverse of `deriv (perCapitaOutput P)` on
`(0, 1)`. -/
theorem ramseySteadyState_eq_of_inv (P : NeoclassicalProduction)
    (g : ℝ → ℝ) (hg_pos : ∀ y ∈ Ioo 0 1, 0 < g y)
    (hfg : ∀ y ∈ Ioo 0 1, deriv (perCapitaOutput P) (g y) = y)
    {ρ δ ν : ℝ} (h0 : 0 < ρ + δ + ν) (h1 : ρ + δ + ν < 1) :
    ramseySteadyState P ρ δ ν = g (ρ + δ + ν) :=
  (eq_ramseySteadyState_of_exists P
    (existsUnique_ramseySteadyState_of_inv P g hg_pos hfg h0 h1).exists
    (hg_pos _ ⟨h0, h1⟩) (hfg _ ⟨h0, h1⟩)).symm

/-- Regime comparison giving `h(k_{∞, 0}) < h(k_{∞, -r})` (`D_x > 0`) when `avgMinusMarg P` is
strictly increasing on `(0, kStar]` and `k_{∞, -r} ≤ kStar`. -/
theorem dx_pos_of_strictMonoOn {P : NeoclassicalProduction} {kStar : ℝ}
    (hex : ∀ y ∈ Ioo 0 1, ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput P) k = y)
    (hmono : StrictMonoOn (avgMinusMarg P) (Ioc 0 kStar))
    (R : RamseyParams) (A : AlleeParams) (h_low : 0 < R.ρ + R.δ - A.r) (h_high : R.ρ + R.δ < 1)
    (hle : ramseySteadyState P R.ρ R.δ (-A.r) ≤ kStar) :
    avgMinusMarg P (ramseySteadyState P R.ρ R.δ 0) <
      avgMinusMarg P (ramseySteadyState P R.ρ R.δ (-A.r)) := by
  have hex1 := (hex (R.ρ + R.δ + (-A.r)) ⟨by linarith, by linarith [A.r_pos]⟩).exists
  have hex2 := (hex (R.ρ + R.δ + 0) ⟨by linarith [R.ρ_pos, R.δ_pos], by linarith⟩).exists
  have hk0 := (ramseySteadyState_spec_of_exists P hex2).1
  have hlt := ramseySteadyState_lt_of_lt P hex1 hex2 (neg_lt_zero.mpr A.r_pos)
  exact hmono ⟨hk0, hlt.le.trans hle⟩ ⟨hk0.trans hlt, hle⟩ hlt

/-- Regime comparison giving `h(k_{∞, -r}) < h(k_{∞, 0})` (`D_x < 0`) when `avgMinusMarg P` is
strictly decreasing on `[kStar, ∞)` and `kStar ≤ k_{∞, 0}`. -/
theorem dx_neg_of_strictAntiOn {P : NeoclassicalProduction} {kStar : ℝ}
    (hex : ∀ y ∈ Ioo 0 1, ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput P) k = y)
    (hanti : StrictAntiOn (avgMinusMarg P) (Ici kStar))
    (R : RamseyParams) (A : AlleeParams) (h_low : 0 < R.ρ + R.δ - A.r) (h_high : R.ρ + R.δ < 1)
    (hle : kStar ≤ ramseySteadyState P R.ρ R.δ 0) :
    avgMinusMarg P (ramseySteadyState P R.ρ R.δ (-A.r)) <
      avgMinusMarg P (ramseySteadyState P R.ρ R.δ 0) := by
  have hex1 := (hex (R.ρ + R.δ + (-A.r)) ⟨by linarith, by linarith [A.r_pos]⟩).exists
  have hex2 := (hex (R.ρ + R.δ + 0) ⟨by linarith [R.ρ_pos, R.δ_pos], by linarith⟩).exists
  have hlt := ramseySteadyState_lt_of_lt P hex1 hex2 (neg_lt_zero.mpr A.r_pos)
  exact hanti hle (hle.trans hlt.le) hlt

/-! ## Example 1: Cobb–Douglas Production `f(k) = k ^ α` -/

/-- Cobb–Douglas constant-returns-to-scale production function `F(K, L) = K ^ α * L ^ (1 - α)`
for `0 < α < 1`. -/
def cobbDouglasProd (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : NeoclassicalProduction :=
  mkSublinearProd (fun k ↦ k ^ α) (fun k ↦ α * k ^ (α - 1))
    (fun k ↦ α * (α - 1) * k ^ (α - 2))
    (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).continuousOn
    (Real.zero_rpow hα0.ne')
    (fun _ hk ↦ Real.hasDerivAt_rpow_const (Or.inl hk.ne'))
    (fun _ hk ↦ mul_pos hα0 (rpow_pos_of_pos hk _))
    (fun _ hk ↦ ((Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_mul α).congr_deriv
      (by rw [show (α : ℝ) - 1 - 1 = α - 2 by ring]; ring))
    (fun _ hk ↦ mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hα0 (sub_neg.mpr hα1)) (rpow_pos_of_pos hk _))

/-- Aggregate Cobb–Douglas output `(cobbDouglasProd α hα0 hα1).F K L = K ^ α * L ^ (1 - α)`
for `0 ≤ K` and `0 ≤ L`. -/
@[simp]
theorem cobbDouglasProd_F_of_nonneg (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) :
    (cobbDouglasProd α hα0 hα1).F K L = K ^ α * L ^ (1 - α) := by
  dsimp only [cobbDouglasProd, mkSublinearProd]
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [(sub_pos.mpr hα1).ne']
  · simp only [hL_pos, ↓reduceIte, max_eq_left hK]
    rw [Real.div_rpow hK hL_pos.le,
      show L * (K ^ α / L ^ α) = K ^ α * (L ^ (1 : ℝ) * L ^ (-α)) by
        rw [Real.rpow_one, Real.rpow_neg hL_pos.le]; ring,
      ← Real.rpow_add hL_pos, sub_eq_add_neg]

/-- Per-capita output of `cobbDouglasProd α hα0 hα1` for `k ≥ 0`: `f(k) = k ^ α`. -/
theorem perCapitaOutput_cobbDouglas_of_nonneg (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℝ} (hk : 0 ≤ k) :
    perCapitaOutput (cobbDouglasProd α hα0 hα1) k = k ^ α :=
  perCapitaOutput_mkSublinearProd _ _ _ _ _ _ _ _ _ hk

/-- Pointwise derivative of `perCapitaOutput (cobbDouglasProd α hα0 hα1)` for `k > 0`:
`f'(k) = α * k ^ (α - 1)`. -/
theorem hasDerivAt_perCapitaOutput_cobbDouglas (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (perCapitaOutput (cobbDouglasProd α hα0 hα1)) (α * k ^ (α - 1)) k :=
  hasDerivAt_mkSublinearProd _ _ _ _ _ _ _ _ _ hk

/-- Value of `deriv (perCapitaOutput (cobbDouglasProd α hα0 hα1)) k` for `k > 0`. -/
theorem deriv_perCapitaOutput_cobbDouglas (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput (cobbDouglasProd α hα0 hα1)) k = α * k ^ (α - 1) :=
  (hasDerivAt_perCapitaOutput_cobbDouglas α hα0 hα1 hk).deriv

/-- Cobb–Douglas production satisfies the Inada boundary conditions for all `0 < α < 1`. -/
theorem hasInadaConditions_cobbDouglas (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    HasInadaConditions (cobbDouglasProd α hα0 hα1) := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨?_, ?_⟩
  · have hpow_zero : Tendsto (fun k : ℝ ↦ k ^ (1 - α)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hk ↦ rpow_pos_of_pos hk _⟩
      have h1 : ContinuousWithinAt (fun k : ℝ ↦ k ^ (1 - α)) (Ioi 0) 0 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hpos.le).continuousWithinAt
      rwa [ContinuousWithinAt, Real.zero_rpow hpos.ne'] at h1
    refine (tendsto_const_nhds.pos_mul_atTop hα0
      (tendsto_inv_nhdsGT_zero.comp hpow_zero)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    dsimp only [Function.comp_def]
    rw [deriv_perCapitaOutput_cobbDouglas α hα0 hα1 hk, ← Real.rpow_neg (le_of_lt hk), neg_sub]
  · have hinv : Tendsto (fun k : ℝ ↦ α * (k ^ (1 - α))⁻¹) atTop (𝓝 (α * 0)) :=
      tendsto_const_nhds.mul (tendsto_rpow_atTop hpos).inv_tendsto_atTop
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [deriv_perCapitaOutput_cobbDouglas α hα0 hα1 hk, ← Real.rpow_neg (le_of_lt hk), neg_sub]

/-- Explicit formula `avgMinusMarg (cobbDouglasProd α hα0 hα1) k = (1 - α) * k ^ (α - 1)`
for `k > 0`. -/
theorem avgMinusMarg_cobbDouglas (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℝ} (hk : 0 < k) :
    avgMinusMarg (cobbDouglasProd α hα0 hα1) k = (1 - α) * k ^ (α - 1) := by
  rw [avgMinusMarg_apply, perCapitaOutput_cobbDouglas_of_nonneg α hα0 hα1 hk.le,
    deriv_perCapitaOutput_cobbDouglas α hα0 hα1 hk,
    show k ^ α / k = k ^ (α - 1) by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hk, sub_eq_add_neg]]
  ring

/-- Pointwise derivative of `avgMinusMarg` for Cobb–Douglas production at `k > 0`:
`h'(k) = -(1 - α) ^ 2 * k ^ (α - 2)`. -/
theorem hasDerivAt_avgMinusMarg_cobbDouglas (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (avgMinusMarg (cobbDouglasProd α hα0 hα1)) (-(1 - α) ^ 2 * k ^ (α - 2)) k := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - α) * x ^ (α - 1))
      ((1 - α) * ((α - 1) * k ^ (α - 1 - 1))) k :=
    (Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_mul (1 - α)
  have hloc : avgMinusMarg (cobbDouglasProd α hα0 hα1) =ᶠ[𝓝 k]
      fun x : ℝ ↦ (1 - α) * x ^ (α - 1) := by
    filter_upwards [Ioi_mem_nhds hk] with x hx
    exact avgMinusMarg_cobbDouglas α hα0 hα1 hx
  refine (hd.congr_of_eventuallyEq hloc).congr_deriv ?_
  rw [show (α : ℝ) - 1 - 1 = α - 2 by ring]
  ring

/-- For Cobb–Douglas production (`0 < α < 1`), the derivative `deriv (avgMinusMarg _) k` is
strictly negative for all `k > 0`. -/
theorem deriv_avgMinusMarg_cobbDouglas_neg (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℝ} (hk : 0 < k) :
    deriv (avgMinusMarg (cobbDouglasProd α hα0 hα1)) k < 0 := by
  rw [(hasDerivAt_avgMinusMarg_cobbDouglas α hα0 hα1 hk).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (sub_pos.mpr hα1)))
    (rpow_pos_of_pos hk _)

/-- `avgMinusMarg` for Cobb–Douglas production is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_avgMinusMarg_cobbDouglas (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (avgMinusMarg (cobbDouglasProd α hα0 hα1)) (Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [avgMinusMarg_cobbDouglas α hα0 hα1 hk₁, avgMinusMarg_cobbDouglas α hα0 hα1 hk₂,
    show α - 1 = -(1 - α) by ring, Real.rpow_neg (le_of_lt hk₁), Real.rpow_neg (le_of_lt hk₂)]
  exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (rpow_pos_of_pos hk₁ _)
    (rpow_lt_rpow (le_of_lt hk₁) hlt (sub_pos.mpr hα1))) (sub_pos.mpr hα1)

/-- For Cobb–Douglas production, `avgMinusMarg P k_{∞, -r} < avgMinusMarg P k_{∞, 0}`
(`D_x < 0`) whenever `A.r < R.δ`. -/
theorem cobbDouglas_dx_neg (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (R : RamseyParams) (A : AlleeParams) (hr : A.r < R.δ) :
    avgMinusMarg (cobbDouglasProd α hα0 hα1)
        (ramseySteadyState (cobbDouglasProd α hα0 hα1) R.ρ R.δ (-A.r)) <
      avgMinusMarg (cobbDouglasProd α hα0 hα1)
        (ramseySteadyState (cobbDouglasProd α hα0 hα1) R.ρ R.δ 0) := by
  set P := cobbDouglasProd α hα0 hα1
  have hIn := hasInadaConditions_cobbDouglas α hα0 hα1
  have hex1 := (existsUnique_ramseySteadyState P hIn (y := R.ρ + R.δ + (-A.r))
    (by linarith [R.ρ_pos])).exists
  have hex2 := (existsUnique_ramseySteadyState P hIn (y := R.ρ + R.δ + 0)
    (by linarith [R.ρ_pos, R.δ_pos])).exists
  exact strictAntiOn_avgMinusMarg_cobbDouglas α hα0 hα1
    (ramseySteadyState_spec_of_exists P hex2).1 (ramseySteadyState_spec_of_exists P hex1).1
    (ramseySteadyState_lt_of_lt P hex1 hex2 (neg_lt_zero.mpr A.r_pos))

/-- For Cobb–Douglas production, the steady-state consumption-to-capital ratio difference
`D_x = c_{∞, -r} / k_{∞, -r} - c_{∞, 0} / k_{∞, 0}` is strictly negative when `A.r < R.δ`. -/
theorem cobbDouglas_steadyStateRatioDiff_neg (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (R : RamseyParams) (A : AlleeParams) (hr : A.r < R.δ) :
    ramseySteadyConsumption (cobbDouglasProd α hα0 hα1) R (-A.r) /
        ramseySteadyState (cobbDouglasProd α hα0 hα1) R.ρ R.δ (-A.r) -
      ramseySteadyConsumption (cobbDouglasProd α hα0 hα1) R 0 /
        ramseySteadyState (cobbDouglasProd α hα0 hα1) R.ρ R.δ 0 < 0 := by
  set P := cobbDouglasProd α hα0 hα1
  have hIn := hasInadaConditions_cobbDouglas α hα0 hα1
  rw [steadyStateRatioDiff_eq_avgMinusMarg_sub P R A
    (existsUnique_ramseySteadyState P hIn (y := R.ρ + R.δ + (-A.r)) (by linarith [R.ρ_pos])).exists
    (existsUnique_ramseySteadyState P hIn (y := R.ρ + R.δ + 0)
      (by linarith [R.ρ_pos, R.δ_pos])).exists]
  exact sub_neg.mpr (cobbDouglas_dx_neg α hα0 hα1 R A hr)

end Papers.arxiv_2509_14876

end
