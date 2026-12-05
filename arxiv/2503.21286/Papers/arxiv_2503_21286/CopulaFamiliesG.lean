module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, Aninda Kumar Nanda,
   Subhashree Patra, "Use of copula functions in error assessment due to deviation from
   dependence assumption", arXiv:2503.21286v1, https://arxiv.org/abs/2503.21286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21286.CopulaFamiliesE

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nelsen Ten Copula Family (Section 3.6, `C_7`)

Formalizes Section 3.6 (and the Nelsen Ten row of Table 1) of `arXiv:2503.21286v1`:

- `d`-variate Nelsen Ten expression `nelsenTenFun`, general `d`-variate parallel-ratio
  monotonicity (`nelsenTenFun_ratio_monotoneOn`), and general `d`-variate parallel ordering
  (`theorem_3_6_1_nelsenTenFun_parallel`);
- Bivariate strict Archimedean copula `nelsenTenCopula` for `0 < α ≤ 1` via
  `Copula.ofStrictLaplace`, closed-form evaluation `nelsenTenCopula_apply`, and sharpness
  counterexample at `α = 2` (`nelsenTenFun_two_not_copula_of_two`);
- Parallel and series stochastic orderings (`theorem_3_6_1_nelsenTen_parallel`,
  `theorem_3_6_1_nelsenTen_series`, `theorem_3_6_1_survivalNelsenTen_series`);
- Genuine 3-dimensional Nelsen Ten copula `nelsenTenThreeCopula` at `α = 1` proved
  `3`-increasing via three applications of the Lagrange mean value theorem, its parallel
  ordering (`theorem_3_6_1_nelsenTenThree_parallel`), and the `d = 3, α = 1` series erratum
  counterexample (`not_theorem_3_6_1_nelsenTenThree_series`).

## Main declarations

- `Papers.«arxiv-2503.21286».nelsenTenFun`,
  `Papers.«arxiv-2503.21286».nelsenTenFun_ratio_monotoneOn`,
  `Papers.«arxiv-2503.21286».theorem_3_6_1_nelsenTenFun_parallel`,
  `Papers.«arxiv-2503.21286».nelsenTenGen`,
  `Papers.«arxiv-2503.21286».isStrictLaplaceGenerator_nelsenTenGen`,
  `Papers.«arxiv-2503.21286».nelsenTenCopula`,
  `Papers.«arxiv-2503.21286».nelsenTenCopula_apply`,
  `Papers.«arxiv-2503.21286».nelsenTenFun_two_not_copula_of_two`,
  `Papers.«arxiv-2503.21286».theorem_3_6_1_nelsenTen_parallel`,
  `Papers.«arxiv-2503.21286».theorem_3_6_1_nelsenTen_series`,
  `Papers.«arxiv-2503.21286».theorem_3_6_1_survivalNelsenTen_series`,
  `Papers.«arxiv-2503.21286».nelsenTenThreeCopula`,
  `Papers.«arxiv-2503.21286».nelsenTenThreeCopula_apply`,
  `Papers.«arxiv-2503.21286».nelsenTenThreeCopula_eq_nelsenTenFun`,
  `Papers.«arxiv-2503.21286».theorem_3_6_1_nelsenTenThree_parallel`,
  `Papers.«arxiv-2503.21286».not_theorem_3_6_1_nelsenTenThree_series`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21286

section NelsenTen

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hga)

/-- Multivariate Nelsen Ten function (`C_7` in Section 3.6):
`C_7(u) = (∏_{i=1}^d u_i) / (1 + ∏_{i=1}^d (1 - u_i^α))^{1/α}`. -/
def nelsenTenFun (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) : ℝ :=
  (∏ i : Fin d, (u i : ℝ)) / (1 + ∏ i : Fin d, (1 - (u i : ℝ) ^ α)) ^ (1 / α)

/-- Definitional unfolding of `nelsenTenFun`. -/
theorem nelsenTenFun_def (d : ℕ) (α : ℝ) :
    nelsenTenFun d α = fun u : Fin d → unitInterval ↦
      (∏ i : Fin d, (u i : ℝ)) / (1 + ∏ i : Fin d, (1 - (u i : ℝ) ^ α)) ^ (1 / α) := (rfl)

/-- Pointwise evaluation of `nelsenTenFun`. -/
@[simp]
theorem nelsenTenFun_apply (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) :
    nelsenTenFun d α u =
      (∏ i : Fin d, (u i : ℝ)) / (1 + ∏ i : Fin d, (1 - (u i : ℝ) ^ α)) ^ (1 / α) := (rfl)

/-- For any `d ≥ 1` (`[NeZero d]`) and `α > 0`, the Nelsen Ten ratio
`C_7(u(t)) / ∏ u_i(t) = (1 + ∏ (1 - u_i(t)^α))^{-1/α}` is nondecreasing (`MonotoneOn`) on
`{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem nelsenTenFun_ratio_monotoneOn {d : ℕ} [NeZero d] {α : ℝ} (hα : 0 < α)
    (M : DependentComponentModel d) :
    MonotoneOn
      (fun t ↦ nelsenTenFun d α (fun i ↦ cdfUnit (M.marginal i) t) /
        ∏ i : Fin d, cdf (M.marginal i) t)
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  dsimp only
  have hterm : ∀ r : ℝ, ∀ i : Fin d, 0 ≤ 1 - (cdf (M.marginal i) r) ^ α := fun r i ↦
    sub_nonneg.mpr (Real.rpow_le_one (cdf_nonneg _ _) (cdf_le_one _ _) hα.le)
  have hden_ge1 : ∀ r : ℝ, 1 ≤ 1 + ∏ i : Fin d, (1 - (cdf (M.marginal i) r) ^ α) := fun r ↦
    le_add_of_nonneg_right (Finset.prod_nonneg fun i _ ↦ hterm r i)
  have hratio : ∀ r : ℝ, 0 < ∏ i : Fin d, cdf (M.marginal i) r →
      nelsenTenFun d α (fun i ↦ cdfUnit (M.marginal i) r) / ∏ i : Fin d, cdf (M.marginal i) r =
        ((1 + ∏ i : Fin d, (1 - (cdf (M.marginal i) r) ^ α)) ^ (1 / α))⁻¹ := by
    intro r hr
    rw [nelsenTenFun_apply]
    simp_rw [coe_cdfUnit]
    exact div_div_cancel_left₀ hr.ne'
  rw [hratio s hs.2, hratio t ht.2]
  have hprod_le :
      ∏ i : Fin d, (1 - (cdf (M.marginal i) t) ^ α) ≤
        ∏ i : Fin d, (1 - (cdf (M.marginal i) s) ^ α) :=
    prod_le_prod_nonneg Finset.univ (fun i _ ↦ hterm t i) fun i _ ↦
      sub_le_sub_left (Real.rpow_le_rpow (cdf_nonneg _ _) (monotone_cdf _ hst) hα.le) 1
  have hrpow_le :
      (1 + ∏ i : Fin d, (1 - (cdf (M.marginal i) t) ^ α)) ^ (1 / α) ≤
        (1 + ∏ i : Fin d, (1 - (cdf (M.marginal i) s) ^ α)) ^ (1 / α) :=
    Real.rpow_le_rpow (zero_le_one.trans (hden_ge1 t)) (add_le_add_right hprod_le 1)
      (one_div_nonneg.mpr hα.le)
  exact inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hden_ge1 t)) _) hrpow_le

/-- Strict Laplace Archimedean generator `ψ_{N10,α}(s) = (2 / (e^s + 1))^{1/α}` of the
bivariate Nelsen Ten copula (`0 < α ≤ 1`). -/
def nelsenTenGen (α s : ℝ) : ℝ :=
  (2 / (Real.exp s + 1)) ^ (1 / α)

/-- Definitional unfolding of `nelsenTenGen`. -/
theorem nelsenTenGen_def (α : ℝ) :
    nelsenTenGen α = fun s : ℝ ↦ (2 / (Real.exp s + 1)) ^ (1 / α) := (rfl)

/-- Pointwise evaluation of `nelsenTenGen`. -/
@[simp]
theorem nelsenTenGen_apply (α s : ℝ) :
    nelsenTenGen α s = (2 / (Real.exp s + 1)) ^ (1 / α) := (rfl)

/-- For `α ∈ (0, 1]`, `nelsenTenGen α` is a strict Laplace Archimedean generator (`ψ''(s) ≥ 0`
on `[0, ∞)` since `p = 1/α ≥ 1` and `e^s ≥ 1`). -/
theorem isStrictLaplaceGenerator_nelsenTenGen {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsStrictLaplaceGenerator (nelsenTenGen α) := by
  have hp_pos : 0 < 1 / α := one_div_pos.mpr hα₀
  have hp_ge1 : 1 ≤ 1 / α := one_le_one_div hα₀ hα₁
  have hexp_p1_pos : ∀ s : ℝ, 0 < Real.exp s + 1 := fun s ↦ add_pos (Real.exp_pos s) zero_lt_one
  rw [isStrictLaplaceGenerator_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [nelsenTenGen_apply]
    norm_num
  · have hden : Tendsto (fun s : ℝ ↦ Real.exp s + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 Real.tendsto_exp_atTop
    have hquot : Tendsto (fun s : ℝ ↦ 2 / (Real.exp s + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (1 / α)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / α))) :=
      (Real.continuous_rpow_const hp_pos.le).tendsto 0
    rw [Real.zero_rpow hp_pos.ne'] at hrpow
    exact hrpow.comp hquot
  · rw [nelsenTenGen_def]
    refine (Real.continuous_rpow_const hp_pos.le).continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    exact (continuous_const.div (Real.continuous_exp.add continuous_const)
      (fun s ↦ (hexp_p1_pos s).ne')).continuousOn
  · intro s₁ hs₁ s₂ hs₂ hlt
    simp only [nelsenTenGen_apply]
    refine Real.rpow_lt_rpow (div_nonneg zero_le_two (hexp_p1_pos s₂).le) ?_ hp_pos
    exact div_lt_div_of_pos_left zero_lt_two (hexp_p1_pos s₁)
      (add_lt_add_left (Real.exp_lt_exp.mpr hlt) 1)
  · let p : ℝ := 1 / α
    let f : ℝ → ℝ := fun s ↦ (Real.exp s + 1) ^ (-p)
    let f' : ℝ → ℝ := fun s ↦ -p * Real.exp s * (Real.exp s + 1) ^ (-p - 1)
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
      intro s
      have hb : Real.exp s + 1 ≠ 0 := (hexp_p1_pos s).ne'
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp z + 1) (Real.exp s) s :=
        (Real.hasDerivAt_exp s).add_const 1
      have h2 := h1.rpow_const (p := -p) (Or.inl hb)
      exact h2.congr_deriv (by dsimp only [f']; ring)
    have hf'_deriv : ∀ s : ℝ, HasDerivAt f'
        (p * Real.exp s * (Real.exp s + 1) ^ (-p - 2) * (p * Real.exp s - 1)) s := by
      intro s
      have hb : Real.exp s + 1 ≠ 0 := (hexp_p1_pos s).ne'
      have h1 : HasDerivAt (fun z : ℝ ↦ -p * Real.exp z) (-p * Real.exp s) s :=
        (Real.hasDerivAt_exp s).const_mul (-p)
      have h2_raw := ((Real.hasDerivAt_exp s).add_const 1).rpow_const (p := -p - 1) (Or.inl hb)
      have h2 : HasDerivAt (fun z : ℝ ↦ (Real.exp z + 1) ^ (-p - 1))
          ((-p - 1) * (Real.exp s + 1) ^ (-p - 2) * Real.exp s) s := by
        refine h2_raw.congr_deriv ?_
        rw [show -p - 1 - 1 = -p - 2 by ring]; ring
      refine (h1.mul h2).congr_deriv ?_
      have hsplit : (Real.exp s + 1) ^ (-p - 1) =
          (Real.exp s + 1) ^ (-p - 2) * (Real.exp s + 1) := by
        rw [← Real.rpow_add_one hb]
        congr 1; ring
      rw [hsplit]; ring
    have hf'_mono : MonotoneOn f' (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ ↦ (hf'_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hf'_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Ici] at hs
      rw [(hf'_deriv s).deriv]
      have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs.le
      have hfac : 0 ≤ p * Real.exp s - 1 := by nlinarith [show 1 ≤ p from hp_ge1]
      exact mul_nonneg (mul_nonneg (mul_nonneg hp_pos.le (Real.exp_pos s).le)
        (Real.rpow_nonneg (hexp_p1_pos s).le _)) hfac
    have hf_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) f :=
      MonotoneOn.convexOn_of_deriv (convex_Ici 0)
        (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hf_deriv s).differentiableAt.differentiableWithinAt)
        (fun s₁ hs₁ s₂ hs₂ hle ↦ by
          rw [(hf_deriv s₁).deriv, (hf_deriv s₂).deriv]
          exact hf'_mono (interior_subset hs₁) (interior_subset hs₂) hle)
    have hcongr : Set.EqOn (fun s ↦ (2 ^ p) * f s) (nelsenTenGen α) (Set.Ici 0) := by
      intro s _
      dsimp only [f, p]
      rw [nelsenTenGen_apply, Real.div_rpow zero_le_two (hexp_p1_pos s).le,
        Real.rpow_neg (hexp_p1_pos s).le, ← div_eq_mul_inv]
    exact (hf_conv.smul (Real.rpow_nonneg zero_le_two p)).congr hcongr

/-- Closed-form inverse `ψ_{N10,α}^{-1}(u) = ln(2 u^{-α} - 1)` on `(0, 1]`. -/
@[simp]
theorem strictLaplaceInv_nelsenTenGen {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (nelsenTenGen α) u = Real.log (2 * u ^ (-α) - 1) := by
  have huα_le1 : u ^ α ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hα₀.le
  have huα_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu.1 α
  have huneg_ge1 : 1 ≤ u ^ (-α) := by
    rw [Real.rpow_neg hu.1.le, one_le_inv₀ huα_pos]
    exact huα_le1
  have hs_nn : 0 ≤ Real.log (2 * u ^ (-α) - 1) :=
    Real.log_nonneg (by linarith)
  have heval : nelsenTenGen α (Real.log (2 * u ^ (-α) - 1)) = u := by
    rw [nelsenTenGen_apply, Real.exp_log (by linarith : 0 < 2 * u ^ (-α) - 1)]
    have hq : 2 / (2 * u ^ (-α) - 1 + 1) = u ^ α := by
      rw [sub_add_cancel, Real.rpow_neg hu.1.le]
      field_simp [huα_pos.ne']
    rw [hq, ← Real.rpow_mul hu.1.le, mul_one_div_cancel hα₀.ne', Real.rpow_one]
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_nelsenTenGen hα₀ hα₁) hs_nn

/-- Bivariate Nelsen Ten copula (`C_7` for `d = 2`, `0 < α ≤ 1`) constructed as a strict
Archimedean copula via `Copula.ofStrictLaplace (nelsenTenGen α)`. -/
def nelsenTenCopula (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) : Copula :=
  Copula.ofStrictLaplace (nelsenTenGen α) (isStrictLaplaceGenerator_nelsenTenGen hα₀ hα₁)

/-- Definitional unfolding of `nelsenTenCopula`. -/
theorem nelsenTenCopula_def (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    nelsenTenCopula α hα₀ hα₁ =
      Copula.ofStrictLaplace (nelsenTenGen α) (isStrictLaplaceGenerator_nelsenTenGen hα₀ hα₁) :=
  (rfl)

/-- Closed-form pointwise evaluation of `nelsenTenCopula α hα₀ hα₁` on all `(u, v) ∈ [0, 1]^2`:
`C_7(u, v) = u v / (1 + (1 - u^α)(1 - v^α))^{1/α}`. -/
@[simp]
theorem nelsenTenCopula_apply {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (u v : unitInterval) :
    nelsenTenCopula α hα₀ hα₁ u v =
      ((u : ℝ) * (v : ℝ)) / (1 + (1 - (u : ℝ) ^ α) * (1 - (v : ℝ) ^ α)) ^ (1 / α) := by
  by_cases hu : (u : ℝ) = 0
  · have hu0 : u = 0 := Subtype.ext hu
    rw [hu0, Copula.zero_left]
    simp
  · by_cases hv : (v : ℝ) = 0
    · have hv0 : v = 0 := Subtype.ext hv
      rw [hv0, Copula.zero_right]
      simp
    · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm hv)
      rw [nelsenTenCopula_def, Copula.ofStrictLaplace_apply_of_pos _ hu_pos hv_pos,
        strictLaplaceInv_nelsenTenGen hα₀ hα₁ ⟨hu_pos, u.2.2⟩,
        strictLaplaceInv_nelsenTenGen hα₀ hα₁ ⟨hv_pos, v.2.2⟩,
        nelsenTenGen_apply]
      have huα_pos : 0 < (u : ℝ) ^ α := Real.rpow_pos_of_pos hu_pos α
      have hvα_pos : 0 < (v : ℝ) ^ α := Real.rpow_pos_of_pos hv_pos α
      have hu_inv : 1 ≤ ((u : ℝ) ^ α)⁻¹ :=
        (one_le_inv₀ huα_pos).mpr (Real.rpow_le_one hu_pos.le u.2.2 hα₀.le)
      have hv_inv : 1 ≤ ((v : ℝ) ^ α)⁻¹ :=
        (one_le_inv₀ hvα_pos).mpr (Real.rpow_le_one hv_pos.le v.2.2 hα₀.le)
      have hu_ge1 : 1 ≤ (u : ℝ) ^ (-α) := by rwa [Real.rpow_neg hu_pos.le]
      have hv_ge1 : 1 ≤ (v : ℝ) ^ (-α) := by rwa [Real.rpow_neg hv_pos.le]
      rw [Real.exp_add, Real.exp_log (by linarith : 0 < 2 * (u : ℝ) ^ (-α) - 1),
        Real.exp_log (by linarith : 0 < 2 * (v : ℝ) ^ (-α) - 1)]
      have hbase : 0 < 1 + (1 - (u : ℝ) ^ α) * (1 - (v : ℝ) ^ α) := by
        have : 0 ≤ (1 - (u : ℝ) ^ α) * (1 - (v : ℝ) ^ α) :=
          mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one hu_pos.le u.2.2 hα₀.le))
            (sub_nonneg.mpr (Real.rpow_le_one hv_pos.le v.2.2 hα₀.le))
        linarith
      have hq :
          2 / ((2 * (u : ℝ) ^ (-α) - 1) * (2 * (v : ℝ) ^ (-α) - 1) + 1) =
            ((u : ℝ) ^ α * (v : ℝ) ^ α) / (1 + (1 - (u : ℝ) ^ α) * (1 - (v : ℝ) ^ α)) := by
        rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hv_pos.le]
        have hden1 : (2 * ((u : ℝ) ^ α)⁻¹ - 1) * (2 * ((v : ℝ) ^ α)⁻¹ - 1) + 1 ≠ 0 := by
          have : 1 ≤ (2 * ((u : ℝ) ^ α)⁻¹ - 1) * (2 * ((v : ℝ) ^ α)⁻¹ - 1) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
          linarith
        rw [div_eq_div_iff hden1 hbase.ne']
        have hprod_eq :
            ((u : ℝ) ^ α * (v : ℝ) ^ α) *
              ((2 * ((u : ℝ) ^ α)⁻¹ - 1) * (2 * ((v : ℝ) ^ α)⁻¹ - 1) + 1) =
            (2 - (u : ℝ) ^ α) * (2 - (v : ℝ) ^ α) + (u : ℝ) ^ α * (v : ℝ) ^ α := by
          calc ((u : ℝ) ^ α * (v : ℝ) ^ α) *
                ((2 * ((u : ℝ) ^ α)⁻¹ - 1) * (2 * ((v : ℝ) ^ α)⁻¹ - 1) + 1)
              = ((u : ℝ) ^ α * (2 * ((u : ℝ) ^ α)⁻¹ - 1)) *
                  ((v : ℝ) ^ α * (2 * ((v : ℝ) ^ α)⁻¹ - 1)) +
                  (u : ℝ) ^ α * (v : ℝ) ^ α := by ring
            _ = (2 - (u : ℝ) ^ α) * (2 - (v : ℝ) ^ α) + (u : ℝ) ^ α * (v : ℝ) ^ α := by
                have ha : (u : ℝ) ^ α * (2 * ((u : ℝ) ^ α)⁻¹ - 1) = 2 - (u : ℝ) ^ α := by
                  field_simp [huα_pos.ne']
                have hb : (v : ℝ) ^ α * (2 * ((v : ℝ) ^ α)⁻¹ - 1) = 2 - (v : ℝ) ^ α := by
                  field_simp [hvα_pos.ne']
                rw [ha, hb]
        linarith [hprod_eq,
          show 2 * (1 + (1 - (u : ℝ) ^ α) * (1 - (v : ℝ) ^ α)) =
            (2 - (u : ℝ) ^ α) * (2 - (v : ℝ) ^ α) + (u : ℝ) ^ α * (v : ℝ) ^ α by ring]
      rw [hq, Real.div_rpow (mul_nonneg huα_pos.le hvα_pos.le) hbase.le,
        Real.mul_rpow huα_pos.le hvα_pos.le,
        ← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hv_pos.le,
        mul_one_div_cancel hα₀.ne', Real.rpow_one, Real.rpow_one]

/-- `nelsenTenCopula α hα₀ hα₁` agrees with `nelsenTenFun 2 α` on all pairs `(u, v)`. -/
theorem nelsenTenCopula_eq_nelsenTenFun {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (u v : unitInterval) :
    nelsenTenCopula α hα₀ hα₁ u v = nelsenTenFun 2 α ![u, v] := by
  rw [nelsenTenCopula_apply, nelsenTenFun_apply, Fin.prod_univ_two, Fin.prod_univ_two]
  rfl

/-- Sharpness of the `α ≤ 1` parameter domain in dimension `d = 2`: for `α = 2`,
`nelsenTenFun 2 2` is not a bivariate copula (`2`-increasing fails on `[7/8, 1]^2`). -/
theorem nelsenTenFun_two_not_copula_of_two :
    ¬ IsCopula (fun u v : unitInterval ↦ nelsenTenFun 2 2 ![u, v]) := by
  intro hC
  rw [isCopula_iff] at hC
  let a : unitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  have ha1 : a ≤ 1 := by change (7 / 8 : ℝ) ≤ 1; norm_num
  have hrect := hC.2.2.2.2 ha1 ha1
  have hc11 : nelsenTenFun 2 2 ![1, 1] = 1 := by
    rw [nelsenTenFun_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num
  have hc1a : nelsenTenFun 2 2 ![1, a] = 7 / 8 := by
    rw [nelsenTenFun_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    dsimp [a]
    norm_num
  have hca1 : nelsenTenFun 2 2 ![a, 1] = 7 / 8 := by
    rw [nelsenTenFun_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    dsimp [a]
    norm_num
  have hcaa : nelsenTenFun 2 2 ![a, a] = (49 / 64) / Real.sqrt (4321 / 4096) := by
    rw [nelsenTenFun_apply, Fin.prod_univ_two, Fin.prod_univ_two, ← Real.sqrt_eq_rpow]
    dsimp [a]
    norm_num
  rw [hc11, hc1a, hca1, hcaa] at hrect
  have hsqrt_gt : 131 / 128 < Real.sqrt (4321 / 4096) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hdiv_lt : (49 / 64) / Real.sqrt (4321 / 4096) < (49 / 64) / (131 / 128) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt_gt
  linarith

/-- When `M.copula` is the bivariate Nelsen Ten copula `nelsenTenCopula α hα₀ hα₁` (`0 < α ≤ 1`),
`M.parallelCopulaRatio` is nondecreasing (`MonotoneOn`), yielding `T_P^I ≤_rhr T_P^D` and
`T_P^I ≤_st T_P^D`. -/
theorem theorem_3_6_1_nelsenTen_parallel
    (M : DependentComponentModel 2) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm
      (nelsenTenCopula α hα₀ hα₁)) :
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw := by
  have hmono : MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
    refine (nelsenTenFun_ratio_monotoneOn hα₀ M).congr fun t _ ↦ ?_
    rw [M.parallelCopulaRatio_apply, hcop, MultivariateCopula.equivBivariate_symm_apply,
      nelsenTenCopula_eq_nelsenTenFun hα₀ hα₁]
    exact congrArg (fun u ↦ nelsenTenFun 2 α u / _) (by ext i; fin_cases i <;> rfl)
  exact ⟨hmono, theorem_2_2_parallel_rhr_incr M hmono⟩

private lemma nelsenTenCopula_convexOn_cdf {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (v : unitInterval) (hv1 : (v : ℝ) < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ (nelsenTenCopula α hα₀ hα₁).cdf x v) := by
  let c : ℝ := 1 - (v : ℝ) ^ α
  have hc_nn : 0 ≤ c := sub_nonneg.mpr (Real.rpow_le_one v.2.1 hv1.le hα₀.le)
  have hbase_ge1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ 1 + c * (1 - x ^ α) := fun x hx ↦
    le_add_of_nonneg_right
      (mul_nonneg hc_nn (sub_nonneg.mpr (Real.rpow_le_one hx.1 hx.2 hα₀.le)))
  let w : ℝ → ℝ := fun x ↦ x / (1 + c * (1 - x ^ α)) ^ (1 / α)
  have hcongr : Set.EqOn (fun x ↦ (v : ℝ) * w x)
      (fun x ↦ (nelsenTenCopula α hα₀ hα₁).cdf x v) (Set.Icc 0 1) := by
    intro x hx; dsimp only [w]
    rw [(nelsenTenCopula α hα₀ hα₁).cdf_of_mem_Icc hx v.2, nelsenTenCopula_apply]
    change (v : ℝ) * (x / (1 + c * (1 - x ^ α)) ^ (1 / α)) =
      x * (v : ℝ) / (1 + (1 - x ^ α) * c) ^ (1 / α)
    rw [mul_comm (1 - x ^ α) c]; ring
  suffices hconv_w : ConvexOn ℝ (Set.Icc 0 1) w from
    (hconv_w.smul v.2.1).congr hcongr
  have hcont_w : ContinuousOn w (Set.Icc 0 1) := by
    refine continuousOn_id.div ?_ (fun x hx ↦
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hbase_ge1 x hx)) _).ne')
    exact (Real.continuous_rpow_const (one_div_nonneg.mpr hα₀.le)).continuousOn.comp
      ((continuous_const.add (continuous_const.mul
        (continuous_const.sub (Real.continuous_rpow_const hα₀.le)))).continuousOn)
      (Set.mapsTo_univ _ _)
  let w' : ℝ → ℝ := fun x ↦ (1 + c) * (1 + c - c * x ^ α) ^ (-(1 + α) / α)
  have hderiv_w : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt w (w' x) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hb_pos : 0 < 1 + c * (1 - x ^ α) :=
      zero_lt_one.trans_le (hbase_ge1 x ⟨hx.1.le, hx.2.le⟩)
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + c * (1 - z ^ α))
        (-(c * (α * x ^ (α - 1)))) x := by
      convert (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_sub 1).const_mul c).const_add 1
        using 1
      ring
    have h2 := h1.rpow_const (p := 1 / α) (Or.inl hb_pos.ne')
    have hden_pos : 0 < (1 + c * (1 - x ^ α)) ^ (1 / α) := Real.rpow_pos_of_pos hb_pos _
    have hq := (hasDerivAt_id x).div h2 hden_pos.ne'
    refine hq.congr_deriv ?_
    dsimp only [w', id]
    have hpow_x : x * x ^ (α - 1) = x ^ α := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx.1]
      congr 1; ring
    have hnum :
        1 * (1 + c * (1 - x ^ α)) ^ (1 / α) -
          x * (-(c * (α * x ^ (α - 1))) * (1 / α) * (1 + c * (1 - x ^ α)) ^ (1 / α - 1)) =
        (1 + c) * (1 + c * (1 - x ^ α)) ^ (1 / α - 1) := by
      have hsplit : (1 + c * (1 - x ^ α)) ^ (1 / α) =
          (1 + c * (1 - x ^ α)) ^ (1 / α - 1) * (1 + c * (1 - x ^ α)) := by
        rw [← Real.rpow_add_one hb_pos.ne']
        congr 1; ring
      have hmid :
          x * (-(c * (α * x ^ (α - 1))) * (1 / α) * (1 + c * (1 - x ^ α)) ^ (1 / α - 1)) =
            -(c * (x * x ^ (α - 1)) * (1 + c * (1 - x ^ α)) ^ (1 / α - 1)) := by
        field_simp [hα₀.ne']
      rw [hmid, hpow_x, hsplit]; ring
    rw [hnum, show 1 + c - c * x ^ α = 1 + c * (1 - x ^ α) by ring]
    have hsq : ((1 + c * (1 - x ^ α)) ^ (1 / α)) ^ 2 = (1 + c * (1 - x ^ α)) ^ (2 / α) := by
      rw [sq, ← Real.rpow_add hb_pos]; congr 1; ring
    rw [hsq, mul_div_assoc, ← Real.rpow_sub hb_pos]
    congr 2; field_simp [hα₀.ne']; ring
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont_w
    (fun x hx ↦ (hderiv_w x hx).differentiableAt.differentiableWithinAt) ?_
  intro x₁ hx₁ x₂ hx₂ hle
  rw [(hderiv_w x₁ hx₁).deriv, (hderiv_w x₂ hx₂).deriv]
  rw [interior_Icc] at hx₁ hx₂
  dsimp only [w']
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hb₂ : 0 < 1 + c - c * x₂ ^ α := by
    have := hbase_ge1 x₂ ⟨hx₂.1.le, hx₂.2.le⟩; linarith
  have hsub_le : 1 + c - c * x₂ ^ α ≤ 1 + c - c * x₁ ^ α := by
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₁.1.le hle hα₀.le) hc_nn
    linarith
  have hexp_neg : 0 ≤ (1 + α) / α := by positivity
  rw [show -(1 + α) / α = -((1 + α) / α) by ring,
    Real.rpow_neg hb₂.le,
    Real.rpow_neg (hb₂.le.trans hsub_le)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hb₂ _)
    (Real.rpow_le_rpow hb₂.le hsub_le hexp_neg)

/-- When `M.copula` is the bivariate Nelsen Ten copula `nelsenTenCopula α hα₀ hα₁` (`0 < α ≤ 1`),
the survival-copula ratio `Ĉ_7(û(t)) / ∏ û_i(t)` is nonincreasing (`AntitoneOn`), yielding
`T_S^D ≤_hr T_S^I` (and `T_S^D ≤_st T_S^I`, `T_S^D ≤_mrl T_S^I`). -/
theorem theorem_3_6_1_nelsenTen_series
    (M : DependentComponentModel 2) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm
      (nelsenTenCopula α hα₀ hα₁)) :
    AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) := by
  have hanti : AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} :=
    seriesSurvivalRatio_antitoneOn_of_convexOn_cdf M (nelsenTenCopula α hα₀ hα₁)
      (Copula.swap_ofStrictLaplace _ _) hcop (nelsenTenCopula_convexOn_cdf hα₀ hα₁)
  exact ⟨hanti, theorem_2_3_series_hr_decr M hanti⟩

/-- Dual series ordering when `M.copula.survival` is `nelsenTenCopula α hα₀ hα₁` (`0 < α ≤ 1`):
`M.seriesSurvivalCopulaRatio` is nonincreasing (`AntitoneOn`), yielding `T_S^D ≤_hr T_S^I`. -/
theorem theorem_3_6_1_survivalNelsenTen_series
    (M : DependentComponentModel 2) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hsurv : M.copula.survival = MultivariateCopula.equivBivariate.symm
      (nelsenTenCopula α hα₀ hα₁)) :
    AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) := by
  have hanti : AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
    intro s hs t ht hst
    rw [M.seriesSurvivalCopulaRatio_apply, M.seriesSurvivalCopulaRatio_apply,
      hsurv, MultivariateCopula.equivBivariate_symm_apply,
      MultivariateCopula.equivBivariate_symm_apply,
      nelsenTenCopula_apply, nelsenTenCopula_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    simp_rw [M.coe_symm_cdfUnit]
    rw [div_div_cancel_left₀ (by simpa [Fin.prod_univ_two] using ht.2.ne'),
      div_div_cancel_left₀ (by simpa [Fin.prod_univ_two] using hs.2.ne')]
    have hterm : ∀ r : ℝ, ∀ i : Fin 2, 0 ≤ 1 - (survivalFun (M.marginal i) r) ^ α := fun r i ↦
      sub_nonneg.mpr (Real.rpow_le_one (survivalFun_nonneg _ _) (survivalFun_le_one _ _) hα₀.le)
    have hmul_le :
        (1 - (survivalFun (M.marginal 0) s) ^ α) * (1 - (survivalFun (M.marginal 1) s) ^ α) ≤
          (1 - (survivalFun (M.marginal 0) t) ^ α) * (1 - (survivalFun (M.marginal 1) t) ^ α) :=
      mul_le_mul
        (sub_le_sub_left (Real.rpow_le_rpow (survivalFun_nonneg _ _)
          (antitone_survivalFun _ hst) hα₀.le) 1)
        (sub_le_sub_left (Real.rpow_le_rpow (survivalFun_nonneg _ _)
          (antitone_survivalFun _ hst) hα₀.le) 1)
        (hterm s 1) (hterm t 0)
    have hb_s : 0 < 1 + (1 - (survivalFun (M.marginal 0) s) ^ α) *
        (1 - (survivalFun (M.marginal 1) s) ^ α) :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hterm s 0) (hterm s 1))
    exact inv_anti₀ (Real.rpow_pos_of_pos hb_s _)
      (Real.rpow_le_rpow hb_s.le (add_le_add_right hmul_le 1) (one_div_nonneg.mpr hα₀.le))
  exact ⟨hanti, theorem_2_3_series_hr_decr M hanti⟩

/-- General `d`-variate parallel Theorem 3.6.1 for `C_7`: whenever `M.copula` agrees with
`nelsenTenFun d α` (`α > 0`), `M.parallelCopulaRatio` is nondecreasing (`MonotoneOn`), yielding
`T_P^I ≤_rhr T_P^D` and `T_P^I ≤_st T_P^D`. -/
theorem theorem_3_6_1_nelsenTenFun_parallel {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : 0 < α)
    (hcop : ∀ u, M.copula u = nelsenTenFun d α u) :
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw := by
  have hmono : MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} :=
    (nelsenTenFun_ratio_monotoneOn hα M).congr fun t _ ↦ by
      rw [M.parallelCopulaRatio_apply, hcop]
  exact ⟨hmono, theorem_2_2_parallel_rhr_incr M hmono⟩

private def nelsenTen3D (u₀ u₁ u₂ : ℝ) : ℝ :=
  1 + (1 - u₀) * (1 - u₁) * (1 - u₂)

private def nelsenTen3F (u₀ u₁ u₂ : ℝ) : ℝ :=
  u₀ * u₁ * u₂ / nelsenTen3D u₀ u₁ u₂

private def nelsenTen3F₁ (u₀ u₁ u₂ : ℝ) : ℝ :=
  u₁ * u₂ * (1 + (1 - u₁) * (1 - u₂)) / nelsenTen3D u₀ u₁ u₂ ^ 2

private def nelsenTen3F₁₂ (u₀ u₁ u₂ : ℝ) : ℝ :=
  (u₀ * u₁ * u₂ ^ 3 - u₀ * u₁ * u₂ ^ 2 - u₀ * u₂ ^ 3 + 3 * u₀ * u₂ ^ 2 - 2 * u₀ * u₂ -
      u₁ * u₂ ^ 3 + 3 * u₁ * u₂ ^ 2 - 2 * u₁ * u₂ + u₂ ^ 3 - 4 * u₂ ^ 2 + 4 * u₂) /
    nelsenTen3D u₀ u₁ u₂ ^ 3

private def nelsenTen3F₁₂₃ (u₀ u₁ u₂ : ℝ) : ℝ :=
  let x₀ := 1 - u₀
  let x₁ := 1 - u₁
  let x₂ := 1 - u₂
  2 * ((1 - x₀ * x₁ * x₂) * (1 - x₀) * (1 - x₁) * (1 - x₂) +
      x₀ * x₁ * (1 - x₂) + x₀ * x₂ * (1 - x₁) + x₁ * x₂ +
      x₀ * x₁ * x₂ * (x₀ + x₁ + x₂)) /
    nelsenTen3D u₀ u₁ u₂ ^ 4

private lemma nelsenTen3D_ge_one {u₀ u₁ u₂ : ℝ} (h₀ : u₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ nelsenTen3D u₀ u₁ u₂ := by
  dsimp only [nelsenTen3D]
  have hx₀ : 0 ≤ 1 - u₀ := sub_nonneg.mpr h₀.2
  have hx₁ : 0 ≤ 1 - u₁ := sub_nonneg.mpr h₁.2
  have hx₂ : 0 ≤ 1 - u₂ := sub_nonneg.mpr h₂.2
  linarith [mul_nonneg (mul_nonneg hx₀ hx₁) hx₂]

private lemma hasDerivAt_nelsenTen3F (u₀ u₁ u₂ : ℝ) (hD : nelsenTen3D u₀ u₁ u₂ ≠ 0) :
    HasDerivAt (fun x ↦ nelsenTen3F x u₁ u₂) (nelsenTen3F₁ u₀ u₁ u₂) u₀ := by
  have hnum : HasDerivAt (fun x ↦ x * u₁ * u₂) (1 * u₁ * u₂) u₀ :=
    ((hasDerivAt_id u₀).mul_const u₁).mul_const u₂
  have hden : HasDerivAt (fun x ↦ nelsenTen3D x u₁ u₂) (-(1 - u₁) * (1 - u₂)) u₀ := by
    dsimp only [nelsenTen3D]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u₀ := (hasDerivAt_id u₀).const_sub 1
    exact (((h1.mul_const (1 - u₁)).mul_const (1 - u₂)).const_add 1).congr_deriv (by ring)
  refine (hnum.div hden hD).congr_deriv ?_
  dsimp only [nelsenTen3F₁, nelsenTen3D] at hD ⊢
  rw [div_eq_div_iff (pow_ne_zero 2 hD) (pow_ne_zero 2 hD)]
  ring

private lemma hasDerivAt_nelsenTen3F₁ (u₀ u₁ u₂ : ℝ) (hD : nelsenTen3D u₀ u₁ u₂ ≠ 0) :
    HasDerivAt (fun y ↦ nelsenTen3F₁ u₀ y u₂) (nelsenTen3F₁₂ u₀ u₁ u₂) u₁ := by
  have hnum : HasDerivAt (fun y ↦ y * u₂ * (1 + (1 - y) * (1 - u₂)))
      (1 * u₂ * (1 + (1 - u₁) * (1 - u₂)) + u₁ * u₂ * (-1 * (1 - u₂))) u₁ := by
    have ha : HasDerivAt (fun y ↦ y * u₂) (1 * u₂) u₁ := (hasDerivAt_id u₁).mul_const u₂
    have hb : HasDerivAt (fun y ↦ 1 + (1 - y) * (1 - u₂)) (-1 * (1 - u₂)) u₁ :=
      (((hasDerivAt_id u₁).const_sub 1).mul_const (1 - u₂)).const_add 1
    exact ha.mul hb
  have hD_deriv : HasDerivAt (fun y ↦ nelsenTen3D u₀ y u₂) (-(1 - u₀) * (1 - u₂)) u₁ := by
    dsimp only [nelsenTen3D]
    have hy : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u₁ := (hasDerivAt_id u₁).const_sub 1
    exact (((hy.const_mul (1 - u₀)).mul_const (1 - u₂)).const_add 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun y ↦ nelsenTen3D u₀ y u₂ ^ 2)
      (2 * nelsenTen3D u₀ u₁ u₂ * (-(1 - u₀) * (1 - u₂))) u₁ :=
    (hD_deriv.pow 2).congr_deriv (by simp)
  have hD2 : nelsenTen3D u₀ u₁ u₂ ^ 2 ≠ 0 := pow_ne_zero 2 hD
  refine (hnum.div hden hD2).congr_deriv ?_
  dsimp only [nelsenTen3F₁₂, nelsenTen3D] at hD ⊢
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hD)) (pow_ne_zero 3 hD)]
  ring

private lemma hasDerivAt_nelsenTen3F₁₂ (u₀ u₁ u₂ : ℝ) (hD : nelsenTen3D u₀ u₁ u₂ ≠ 0) :
    HasDerivAt (fun z ↦ nelsenTen3F₁₂ u₀ u₁ z) (nelsenTen3F₁₂₃ u₀ u₁ u₂) u₂ := by
  let a₃ : ℝ := u₀ * u₁ - u₀ - u₁ + 1
  let a₂ : ℝ := -u₀ * u₁ + 3 * u₀ + 3 * u₁ - 4
  let a₁ : ℝ := -2 * u₀ - 2 * u₁ + 4
  have hrewrite : (fun z ↦ nelsenTen3F₁₂ u₀ u₁ z) =
      fun z ↦ (a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z) / nelsenTen3D u₀ u₁ z ^ 3 := by
    funext z
    dsimp only [nelsenTen3F₁₂, a₃, a₂, a₁]
    ring
  rw [hrewrite]
  have hp3 : HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * u₂ ^ 2) u₂ :=
    (hasDerivAt_pow 3 u₂).congr_deriv (by norm_num)
  have hp2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u₂) u₂ :=
    (hasDerivAt_pow 2 u₂).congr_deriv (by norm_num)
  have hnum : HasDerivAt (fun z ↦ a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z)
      (a₃ * (3 * u₂ ^ 2) + a₂ * (2 * u₂) + a₁ * 1) u₂ :=
    ((hp3.const_mul a₃).add (hp2.const_mul a₂)).add ((hasDerivAt_id u₂).const_mul a₁)
  have hD_deriv : HasDerivAt (fun z ↦ nelsenTen3D u₀ u₁ z) (-(1 - u₀) * (1 - u₁)) u₂ := by
    dsimp only [nelsenTen3D]
    have hz : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) u₂ := (hasDerivAt_id u₂).const_sub 1
    exact ((hz.const_mul ((1 - u₀) * (1 - u₁))).const_add 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun z ↦ nelsenTen3D u₀ u₁ z ^ 3)
      (3 * nelsenTen3D u₀ u₁ u₂ ^ 2 * (-(1 - u₀) * (1 - u₁))) u₂ :=
    (hD_deriv.pow 3).congr_deriv (by simp)
  have hD3 : nelsenTen3D u₀ u₁ u₂ ^ 3 ≠ 0 := pow_ne_zero 3 hD
  refine (hnum.div hden hD3).congr_deriv ?_
  dsimp only [nelsenTen3F₁₂₃, nelsenTen3D, a₃, a₂, a₁] at hD ⊢
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hD)) (pow_ne_zero 4 hD)]
  ring

private lemma nelsenTen3F₁₂₃_nonneg {u₀ u₁ u₂ : ℝ} (h₀ : u₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ nelsenTen3F₁₂₃ u₀ u₁ u₂ := by
  dsimp only [nelsenTen3F₁₂₃]
  set x₀ : ℝ := 1 - u₀
  set x₁ : ℝ := 1 - u₁
  set x₂ : ℝ := 1 - u₂
  have hx₀0 : 0 ≤ x₀ := sub_nonneg.mpr h₀.2
  have hx₀1 : x₀ ≤ 1 := sub_le_self 1 h₀.1
  have hx₁0 : 0 ≤ x₁ := sub_nonneg.mpr h₁.2
  have hx₁1 : x₁ ≤ 1 := sub_le_self 1 h₁.1
  have hx₂0 : 0 ≤ x₂ := sub_nonneg.mpr h₂.2
  have hx₂1 : x₂ ≤ 1 := sub_le_self 1 h₂.1
  have hx₀₁ : x₀ * x₁ ≤ 1 := (mul_le_mul_of_nonneg_right hx₀1 hx₁0).trans (by linarith)
  have hprod : x₀ * x₁ * x₂ ≤ 1 := (mul_le_mul_of_nonneg_right hx₀₁ hx₂0).trans (by linarith)
  have h1x : 0 ≤ 1 - x₀ * x₁ * x₂ := sub_nonneg.mpr hprod
  have hu₀ : 0 ≤ 1 - x₀ := by simp only [x₀, sub_sub_cancel]; exact h₀.1
  have hu₁ : 0 ≤ 1 - x₁ := by simp only [x₁, sub_sub_cancel]; exact h₁.1
  have hu₂ : 0 ≤ 1 - x₂ := by simp only [x₂, sub_sub_cancel]; exact h₂.1
  have hD : 0 ≤ nelsenTen3D u₀ u₁ u₂ := zero_le_one.trans (nelsenTen3D_ge_one h₀ h₁ h₂)
  positivity

private lemma nelsenTenFun_three_one_eq (u : Fin 3 → unitInterval) :
    nelsenTenFun 3 1 u = nelsenTen3F (u 0) (u 1) (u 2) := by
  rw [nelsenTenFun_apply, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [div_self one_ne_zero, Real.rpow_one, nelsenTen3F, nelsenTen3D]

private lemma hyperrectVol_three_fun_eq (g : ℝ → ℝ → ℝ → ℝ) (a b : Fin 3 → unitInterval) :
    hyperrectVol (fun u : Fin 3 → unitInterval ↦ g (u 0) (u 1) (u 2)) a b =
      ((g (b 0) (b 1) (b 2) - g (b 0) (b 1) (a 2)) -
          (g (b 0) (a 1) (b 2) - g (b 0) (a 1) (a 2))) -
        ((g (a 0) (b 1) (b 2) - g (a 0) (b 1) (a 2)) -
          (g (a 0) (a 1) (b 2) - g (a 0) (a 1) (a 2))) := by
  rw [hyperrectVol_def]
  have hpow : (Finset.univ : Finset (Finset (Fin 3))).val =
      ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} :
        Finset (Finset (Fin 3))).val := by
    congr 1; decide
  have hlist :
      ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} :
        Finset (Finset (Fin 3))).val =
      ([∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}] : List (Finset (Fin 3))) := by
    decide
  change (Finset.univ.val.map fun S : Finset (Fin 3) ↦
    (-1 : ℝ) ^ S.card * g (boxVertex a b S 0) (boxVertex a b S 1) (boxVertex a b S 2)).sum = _
  rw [hpow, hlist]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe, List.sum_cons,
    List.sum_nil, add_zero, boxVertex_apply]
  norm_num [Finset.mem_singleton, Finset.mem_insert]
  ring

private lemma nelsenTenThree_hyperrectVol_nonneg {a b : Fin 3 → unitInterval} (hab : a ≤ b) :
    0 ≤ hyperrectVol (fun u ↦ nelsenTenFun 3 1 u) a b := by
  have heq : (fun u : Fin 3 → unitInterval ↦ nelsenTenFun 3 1 u) =
      fun u ↦ nelsenTen3F (u 0) (u 1) (u 2) := funext nelsenTenFun_three_one_eq
  rw [heq]
  by_cases h0 : a 0 = b 0
  · rw [hyperrectVol_eq_zero_of_eq _ h0]
  by_cases h1 : a 1 = b 1
  · rw [hyperrectVol_eq_zero_of_eq _ h1]
  by_cases h2 : a 2 = b 2
  · rw [hyperrectVol_eq_zero_of_eq _ h2]
  have ha0_lt : (a 0 : ℝ) < b 0 := lt_of_le_of_ne (hab 0) (fun h ↦ h0 (Subtype.ext h))
  have ha1_lt : (a 1 : ℝ) < b 1 := lt_of_le_of_ne (hab 1) (fun h ↦ h1 (Subtype.ext h))
  have ha2_lt : (a 2 : ℝ) < b 2 := lt_of_le_of_ne (hab 2) (fun h ↦ h2 (Subtype.ext h))
  let H₀ : ℝ → ℝ := fun x ↦
    (nelsenTen3F x (b 1) (b 2) - nelsenTen3F x (b 1) (a 2)) -
      (nelsenTen3F x (a 1) (b 2) - nelsenTen3F x (a 1) (a 2))
  let H₀' : ℝ → ℝ := fun x ↦
    (nelsenTen3F₁ x (b 1) (b 2) - nelsenTen3F₁ x (b 1) (a 2)) -
      (nelsenTen3F₁ x (a 1) (b 2) - nelsenTen3F₁ x (a 1) (a 2))
  have hH₀_deriv : ∀ x ∈ Set.Icc (a 0 : ℝ) (b 0 : ℝ), HasDerivAt H₀ (H₀' x) x := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(a 0).2.1.trans hx.1, hx.2.trans (b 0).2.2⟩
    have dbb : nelsenTen3D x (b 1) (b 2) ≠ 0 :=
      (zero_lt_one.trans_le (nelsenTen3D_ge_one hx01 (b 1).2 (b 2).2)).ne'
    have dba : nelsenTen3D x (b 1) (a 2) ≠ 0 :=
      (zero_lt_one.trans_le (nelsenTen3D_ge_one hx01 (b 1).2 (a 2).2)).ne'
    have dab : nelsenTen3D x (a 1) (b 2) ≠ 0 :=
      (zero_lt_one.trans_le (nelsenTen3D_ge_one hx01 (a 1).2 (b 2).2)).ne'
    have daa : nelsenTen3D x (a 1) (a 2) ≠ 0 :=
      (zero_lt_one.trans_le (nelsenTen3D_ge_one hx01 (a 1).2 (a 2).2)).ne'
    exact ((hasDerivAt_nelsenTen3F x (b 1) (b 2) dbb).sub
      (hasDerivAt_nelsenTen3F x (b 1) (a 2) dba)).sub
      ((hasDerivAt_nelsenTen3F x (a 1) (b 2) dab).sub
        (hasDerivAt_nelsenTen3F x (a 1) (a 2) daa))
  obtain ⟨c₀, hc₀, hc₀_slope⟩ := exists_hasDerivAt_eq_slope H₀ H₀' ha0_lt
    (fun x hx ↦ (hH₀_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hH₀_deriv x (Set.Ioo_subset_Icc_self hx))
  have hc₀01 : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨(a 0).2.1.trans hc₀.1.le, hc₀.2.le.trans (b 0).2.2⟩
  let H₁ : ℝ → ℝ := fun y ↦ nelsenTen3F₁ c₀ y (b 2) - nelsenTen3F₁ c₀ y (a 2)
  let H₁' : ℝ → ℝ := fun y ↦ nelsenTen3F₁₂ c₀ y (b 2) - nelsenTen3F₁₂ c₀ y (a 2)
  have hH₁_deriv : ∀ y ∈ Set.Icc (a 1 : ℝ) (b 1 : ℝ), HasDerivAt H₁ (H₁' y) y := by
    intro y hy
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨(a 1).2.1.trans hy.1, hy.2.trans (b 1).2.2⟩
    have db : nelsenTen3D c₀ y (b 2) ≠ 0 :=
      (zero_lt_one.trans_le (nelsenTen3D_ge_one hc₀01 hy01 (b 2).2)).ne'
    have da : nelsenTen3D c₀ y (a 2) ≠ 0 :=
      (zero_lt_one.trans_le (nelsenTen3D_ge_one hc₀01 hy01 (a 2).2)).ne'
    exact (hasDerivAt_nelsenTen3F₁ c₀ y (b 2) db).sub
      (hasDerivAt_nelsenTen3F₁ c₀ y (a 2) da)
  obtain ⟨c₁, hc₁, hc₁_slope⟩ := exists_hasDerivAt_eq_slope H₁ H₁' ha1_lt
    (fun y hy ↦ (hH₁_deriv y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hH₁_deriv y (Set.Ioo_subset_Icc_self hy))
  have hc₁01 : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨(a 1).2.1.trans hc₁.1.le, hc₁.2.le.trans (b 1).2.2⟩
  let H₂ : ℝ → ℝ := fun z ↦ nelsenTen3F₁₂ c₀ c₁ z
  let H₂' : ℝ → ℝ := fun z ↦ nelsenTen3F₁₂₃ c₀ c₁ z
  have hH₂_deriv : ∀ z ∈ Set.Icc (a 2 : ℝ) (b 2 : ℝ), HasDerivAt H₂ (H₂' z) z := by
    intro z hz
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨(a 2).2.1.trans hz.1, hz.2.trans (b 2).2.2⟩
    have dz : nelsenTen3D c₀ c₁ z ≠ 0 :=
      (zero_lt_one.trans_le (nelsenTen3D_ge_one hc₀01 hc₁01 hz01)).ne'
    exact hasDerivAt_nelsenTen3F₁₂ c₀ c₁ z dz
  obtain ⟨c₂, hc₂, hc₂_slope⟩ := exists_hasDerivAt_eq_slope H₂ H₂' ha2_lt
    (fun z hz ↦ (hH₂_deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hH₂_deriv z (Set.Ioo_subset_Icc_self hz))
  have hc₂01 : c₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨(a 2).2.1.trans hc₂.1.le, hc₂.2.le.trans (b 2).2.2⟩
  have hvol_eq : hyperrectVol (fun u ↦ nelsenTen3F (u 0) (u 1) (u 2)) a b =
      ((b 0 : ℝ) - a 0) * ((b 1 : ℝ) - a 1) * ((b 2 : ℝ) - a 2) *
        nelsenTen3F₁₂₃ c₀ c₁ c₂ := by
    rw [hyperrectVol_three_fun_eq]
    have e0 : H₀ (b 0) - H₀ (a 0) = ((b 0 : ℝ) - a 0) * H₀' c₀ := by
      rw [hc₀_slope, mul_div_cancel₀ _ (sub_pos.mpr ha0_lt).ne']
    have e1 : H₁ (b 1) - H₁ (a 1) = ((b 1 : ℝ) - a 1) * H₁' c₁ := by
      rw [hc₁_slope, mul_div_cancel₀ _ (sub_pos.mpr ha1_lt).ne']
    have e2 : H₂ (b 2) - H₂ (a 2) = ((b 2 : ℝ) - a 2) * H₂' c₂ := by
      rw [hc₂_slope, mul_div_cancel₀ _ (sub_pos.mpr ha2_lt).ne']
    change H₀ (b 0) - H₀ (a 0) = _
    rw [e0]
    have h01 : H₀' c₀ = H₁ (b 1) - H₁ (a 1) := rfl
    rw [h01, e1]
    have h12 : H₁' c₁ = H₂ (b 2) - H₂ (a 2) := rfl
    rw [h12, e2]
    dsimp only [H₂']
    ring
  rw [hvol_eq]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (sub_pos.mpr ha0_lt).le (sub_pos.mpr ha1_lt).le)
      (sub_pos.mpr ha2_lt).le)
    (nelsenTen3F₁₂₃_nonneg hc₀01 hc₁01 hc₂01)

/-- Genuine 3-dimensional Nelsen Ten copula (`C_7` at `d = 3, α = 1`):
`C_7(u₀, u₁, u₂) = u₀ u₁ u₂ / (1 + (1 - u₀)(1 - u₁)(1 - u₂))`. -/
def nelsenTenThreeCopula : MultivariateCopula 3 where
  toFun := nelsenTenFun 3 1
  grounded' u hu := by
    obtain ⟨i, hi⟩ := hu
    rw [nelsenTenFun_apply, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_div]
  uniform_margin' i t := by
    fin_cases i <;>
      simp [nelsenTenFun_apply, Fin.prod_univ_three, Function.update]
  hyperrectVol_nonneg' _ _ hab := nelsenTenThree_hyperrectVol_nonneg hab

/-- Identification of `nelsenTenThreeCopula` with `nelsenTenFun 3 1`. -/
theorem nelsenTenThreeCopula_eq_nelsenTenFun (u : Fin 3 → unitInterval) :
    nelsenTenThreeCopula u = nelsenTenFun 3 1 u := by
  rw [← MultivariateCopula.toFun_eq_coe]
  rfl

/-- Closed-form pointwise evaluation of `nelsenTenThreeCopula`. -/
@[simp, grind =]
theorem nelsenTenThreeCopula_apply (u : Fin 3 → unitInterval) :
    nelsenTenThreeCopula u =
      ((u 0 : ℝ) * (u 1 : ℝ) * (u 2 : ℝ)) /
        (1 + (1 - (u 0 : ℝ)) * (1 - (u 1 : ℝ)) * (1 - (u 2 : ℝ))) := by
  rw [nelsenTenThreeCopula_eq_nelsenTenFun]
  exact nelsenTenFun_three_one_eq u

/-- Parallel Theorem 3.6.1 for the genuine 3-dimensional Nelsen Ten copula `nelsenTenThreeCopula`
(`α = 1`): `M.parallelCopulaRatio` is nondecreasing, yielding `T_P^I ≤_rhr T_P^D` and
`T_P^I ≤_st T_P^D`. -/
theorem theorem_3_6_1_nelsenTenThree_parallel (M : DependentComponentModel 3)
    (hcop : M.copula = nelsenTenThreeCopula) :
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw :=
  theorem_3_6_1_nelsenTenFun_parallel M zero_lt_one fun u ↦ by
    rw [hcop, nelsenTenThreeCopula_eq_nelsenTenFun]

/-- **`d = 3, α = 1` Nelsen Ten series erratum (`arXiv:2503.21286v1`, Section 3.6 / Table 1)**:
contrary to the `d`-variate series claim for `C_7`, the 3-dimensional Nelsen Ten copula
`nelsenTenThreeCopula` (`α = 1`) is not radially symmetric (`C(1/2, 1/2, 1/2) = 1/9 ≠ 5/36 =
Ĉ(1/2, 1/2, 1/2)`), and for i.i.d. `expMeasure 1` component lifetimes `M`,
`M.seriesSurvivalCopulaRatio` is not nonincreasing (`1` at `t = 0` vs `10/9` at `t = log 2`),
`¬ HazardRateLe M.seriesLaw M.seriesIndepLaw`, and `¬ StochOrderLe M.seriesLaw M.seriesIndepLaw`. -/
theorem not_theorem_3_6_1_nelsenTenThree_series :
    let M : DependentComponentModel 3 :=
      { marginal := fun _ ↦ expMeasure 1
        isProbability := fun _ ↦ isProbabilityMeasure_expMeasure one_pos
        nonneg_support := fun _ ↦
          measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
            (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
        copula := nelsenTenThreeCopula }
    ¬ IsRadiallySymmetric M.copula ∧
      ¬ AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t} ∧
      ¬ HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ¬ StochOrderLe M.seriesLaw M.seriesIndepLaw := by
  intro M
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let t2 : ℝ := Real.log 2
  have ht2_nn : 0 ≤ t2 := Real.log_nonneg (by norm_num)
  have hs_0 : survivalFun (expMeasure 1) 0 = 1 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos le_rfl]; norm_num
  have hc_0 : cdf (expMeasure 1) 0 = 0 := by
    rw [survivalFun_def] at hs_0; linarith
  have hs_t2 : survivalFun (expMeasure 1) t2 = 1 / 2 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos ht2_nn, neg_one_mul, Real.exp_neg,
      Real.exp_log two_pos]
    norm_num
  have hc_t2 : cdf (expMeasure 1) t2 = 1 / 2 := by
    rw [survivalFun_def] at hs_t2; linarith
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hsymm_half : unitInterval.symm half = half := by
    ext; simp only [unitInterval.coe_symm_eq, half]; norm_num
  have hC_half : nelsenTenThreeCopula ![half, half, half] = 1 / 9 := by
    rw [nelsenTenThreeCopula_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, half]
    norm_num
  have hS_half : nelsenTenThreeCopula.survival ![half, half, half] = 5 / 36 := by
    rw [MultivariateCopula.survival_three_apply, hsymm_half, nelsenTenThreeCopula_apply,
      nelsenTenThreeCopula_apply, nelsenTenThreeCopula_apply, nelsenTenThreeCopula_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Set.Icc.coe_one, half]
    norm_num
  have hu_t2 : (fun i : Fin 3 ↦ unitInterval.symm (cdfUnit (M.marginal i) t2)) =
      ![half, half, half] := by
    ext i
    fin_cases i <;>
      simp [M, unitInterval.coe_symm_eq, coe_cdfUnit, hc_t2, half] <;> norm_num
  have hSD_t2 : survivalFun M.seriesLaw t2 = 5 / 36 := by
    rw [M.survivalFun_seriesLaw, hu_t2]
    exact hS_half
  have hSI_t2 : survivalFun M.seriesIndepLaw t2 = 1 / 8 := by
    rw [M.survivalFun_seriesIndepLaw]
    simp only [M, Finset.prod_const, Finset.card_fin, hs_t2]
    norm_num
  have hSD_0 : survivalFun M.seriesLaw 0 = 1 := by
    rw [M.survivalFun_seriesLaw]
    have hu0 : (fun i : Fin 3 ↦ unitInterval.symm (cdfUnit (M.marginal i) 0)) = 1 := by
      ext i; simp [M, unitInterval.coe_symm_eq, coe_cdfUnit, hc_0]
    dsimp only [M]
    rw [hu0, MultivariateCopula.map_one]
  have hSI_0 : survivalFun M.seriesIndepLaw 0 = 1 := by
    rw [M.survivalFun_seriesIndepLaw]
    simp [M, hs_0]
  have hratio_0 : M.seriesSurvivalCopulaRatio 0 = 1 := by
    rw [M.seriesSurvivalCopulaRatio_apply, ← M.survivalFun_seriesLaw,
      ← M.survivalFun_seriesIndepLaw, hSD_0, hSI_0, div_one]
  have hratio_t2 : M.seriesSurvivalCopulaRatio t2 = 10 / 9 := by
    rw [M.seriesSurvivalCopulaRatio_apply, ← M.survivalFun_seriesLaw,
      ← M.survivalFun_seriesIndepLaw, hSD_t2, hSI_t2]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hrad
    rw [isRadiallySymmetric_iff] at hrad
    have heq : M.copula.survival ![half, half, half] = M.copula ![half, half, half] :=
      congrArg (fun C ↦ C ![half, half, half]) hrad
    dsimp only [M] at heq
    rw [hS_half, hC_half] at heq
    norm_num at heq
  · intro hanti
    have h0_mem : 0 ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t} :=
      ⟨le_rfl, by simp [M, hs_0]⟩
    have ht2_mem : t2 ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t} :=
      ⟨ht2_nn, by simp [M, hs_t2]⟩
    have hle := hanti h0_mem ht2_mem ht2_nn
    rw [hratio_0, hratio_t2] at hle
    norm_num at hle
  · intro hhr
    have hle := (hazardRateLe_iff.mp hhr) le_rfl ht2_nn
    rw [hSD_0, hSD_t2, hSI_0, hSI_t2] at hle
    norm_num at hle
  · intro hst
    have hle := stochOrderLe_iff.mp hst t2
    rw [hSD_t2, hSI_t2] at hle
    norm_num at hle

end NelsenTen

end Papers.arxiv_2503_21286

end
