/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.SingleFounderSampling

/-!
# The Infinite-Horizon ($T_1 \to \infty$) Past Population Density and Effective Birth-Death Rates

Formalizes the $T_1 \to \infty$ limiting past population size density and its exact normalization,
together with the effective constant birth-death rates generating the limiting coalescent tree above
height $s = 2\epsilon$ and their near-critical small-$\epsilon$ asymptotic expansions in Burden and
Griffiths, *The Feller diffusion conditioned on a single ancestral founder* (`arXiv:2504.19428`),
proved under standard Lean axioms in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Limiting past population density:
  `Papers.«arxiv-2504.19428».infT1PastPopnDensity`,
  `Papers.«arxiv-2504.19428».tendsto_singleFounderPastPopnDensity_atTop`,
  `Papers.«arxiv-2504.19428».integral_fellerRegularDensity_x0_Ioi`,
  `Papers.«arxiv-2504.19428».integral_infT1PastPopnDensity_eq_one`.
* Effective birth-death rates above height $s = 2\epsilon$:
  `Papers.«arxiv-2504.19428».infT1BDBirthRate`,
  `Papers.«arxiv-2504.19428».infT1BDDeathRate`,
  `Papers.«arxiv-2504.19428».infT1BDBirthRate_sub_deathRate`,
  `Papers.«arxiv-2504.19428».infT1BDBirthRate_isBigO`,
  `Papers.«arxiv-2504.19428».infT1BDDeathRate_isBigO`.

## Source correspondence

* Section 4 (`\label{sec:TInfLimit}`):
  - `\label{theorem:infT1Distribs}`, `\label{pastDensity}`:
    `infT1PastPopnDensity`, `tendsto_singleFounderPastPopnDensity_atTop`,
    `integral_fellerRegularDensity_x0_Ioi`, `integral_infT1PastPopnDensity_eq_one`.
  - Section 4 remark (`\label{BDlimit}` effective rates above $s = 2\epsilon$):
    `infT1BDBirthRate`, `infT1BDDeathRate`, `infT1BDBirthRate_sub_deathRate`,
    `infT1BDBirthRate_isBigO`, `infT1BDDeathRate_isBigO`.

-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Limiting Past Population Size Density ($T_1 \to \infty$) -/

/-- Limiting density of the population size $X(T_1 - s)$ at time $s > 0$ in the past given
$X(T_1) = x$, supported on $z > 0$:
$$f_{X(T_1 - s)}^{\mathrm{inf}\,T_1}(z; x) = e^{|\alpha| s} f(z, x; s; |\alpha|).$$ -/
def infT1PastPopnDensity (α x s z : ℝ) : ℝ :=
  if 0 < z then Real.exp (|α| * s) * fellerRegularDensity |α| z x s else 0

/-- Definitional unfolding of `infT1PastPopnDensity`. -/
theorem infT1PastPopnDensity_def (α x s z : ℝ) :
    infT1PastPopnDensity α x s z =
      if 0 < z then Real.exp (|α| * s) * fellerRegularDensity |α| z x s else 0 := (rfl)

@[simp, grind =]
theorem infT1PastPopnDensity_of_pos (α x s : ℝ) {z : ℝ} (hz : 0 < z) :
    infT1PastPopnDensity α x s z = Real.exp (|α| * s) * fellerRegularDensity |α| z x s := by
  simp [infT1PastPopnDensity_def, hz]

/-- `infT1PastPopnDensity` vanishes on $z \le 0$. -/
theorem infT1PastPopnDensity_of_nonpos (α x s : ℝ) {z : ℝ} (hz : z ≤ 0) :
    infT1PastPopnDensity α x s z = 0 := by
  simp [infT1PastPopnDensity_def, not_lt.mpr hz]

/-- Nonnegativity of `infT1PastPopnDensity` for $s > 0$. -/
theorem infT1PastPopnDensity_nonneg (α x : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    0 ≤ infT1PastPopnDensity α x s z := by
  rw [infT1PastPopnDensity_def]; split_ifs with hz
  · exact mul_nonneg (Real.exp_pos _).le (fellerRegularDensity_nonneg |α| hz.le x hs)
  · exact le_rfl

/-- Convergence as $T_1 = t \to \infty$ of the intermediate population size density conditioned on
$X(t) = x > 0$: for $\alpha \in \mathbb{R}$ and $x, s, z > 0$,
$$\lim_{t \to \infty} f_{X(t - s) \mid T_1 = t, X(t) = x}(z) =
f_{X(T_1 - s)}^{\mathrm{inf}\,T_1}(z; x).$$ -/
theorem tendsto_singleFounderPastPopnDensity_atTop (α : ℝ) {x s z : ℝ} (hx : 0 < x) (hs : 0 < s)
    (hz : 0 < z) :
    Tendsto (fun t ↦ singleFounderPastPopnDensity α t x s z) atTop
      (𝓝 (infT1PastPopnDensity α x s z)) := by
  have hev : (fun t ↦ singleFounderPastPopnDensity α t x s z) =ᶠ[atTop] fun t ↦
      (fellerMu |α| (t - s) / fellerMu |α| t) *
        (fellerBeta |α| t / fellerBeta |α| (t - s)) *
        Real.exp (-z / fellerBeta |α| (t - s)) * Real.exp (x / fellerBeta |α| t) *
        fellerRegularDensity |α| z x s := by
    filter_upwards [eventually_gt_atTop s] with t ht
    rw [singleFounderPastPopnDensity_of_pos α t x s hz]
    have h1 := fellerMu_ne_zero |α| (sub_pos.mpr ht)
    have h2 := fellerBeta_ne_zero |α| (sub_pos.mpr ht)
    have h3 := fellerMu_ne_zero |α| (lt_trans hs ht)
    have h4 := fellerBeta_ne_zero |α| (lt_trans hs ht)
    field_simp [h1, h2, h3, h4]
  refine Tendsto.congr' hev.symm ?_
  rw [infT1PastPopnDensity_of_pos α x s hz]
  have hμ := tendsto_fellerMu_sub_div_fellerMu_atTop α s
  have hβ := tendsto_fellerBeta_div_fellerBeta_sub_atTop α s
  have hsub : Tendsto (fun t ↦ t - s) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -s))
  have hexp_z : Tendsto (fun t ↦ Real.exp (-z / fellerBeta |α| (t - s))) atTop (𝓝 1) := by
    have hz0 : Tendsto (fun t ↦ -z * (fellerBeta |α| (t - s))⁻¹) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_fellerBeta_abs_atTop α).comp hsub).const_mul (-z)
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hz0
  have hexp_x : Tendsto (fun t ↦ Real.exp (x / fellerBeta |α| t)) atTop (𝓝 1) := by
    have hx0 : Tendsto (fun t ↦ x / fellerBeta |α| t) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [div_eq_mul_inv] using (tendsto_inv_fellerBeta_abs_atTop α).const_mul x
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact div_pos hx (fellerBeta_pos |α| ht)
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (hx0.mono_right nhdsWithin_le_nhds)
  have hprod := ((((hμ.mul hβ).mul hexp_z).mul hexp_x).mul_const
    (fellerRegularDensity |α| z x s))
  simpa using hprod

/-- Integral identity for the Feller regular transition density in its initial state:
for $\alpha \in \mathbb{R}$, $x > 0$, and $s > 0$,
$\int_0^\infty f(z, x; s; \alpha)\,dz = e^{-\alpha s}$. -/
theorem integral_fellerRegularDensity_x0_Ioi (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∫ z in Set.Ioi (0 : ℝ), fellerRegularDensity α z x s = Real.exp (-α * s) := by
  have hμ := fellerMu_pos α hs
  have hβ := fellerBeta_pos α hs
  have hm_term : ∀ l : ℕ, Measurable (fun z : ℝ ↦ fellerTerm α l z x s) := fun l ↦ by
    by_cases hl : 0 < l
    · rw [show (fun z : ℝ ↦ fellerTerm α l z x s) = fun z ↦
          (z * fellerMu α s) ^ l / (l ! : ℝ) * Real.exp (-z * fellerMu α s) *
            (x ^ (l - 1) * Real.exp (-x / fellerBeta α s) /
              (fellerBeta α s ^ l * ((l - 1)! : ℝ))) by
        ext z; rw [fellerTerm_def]; simp [hl, hx.le]]
      exact (((measurable_id.mul measurable_const).pow_const l).div_const _ |>.mul
        (Real.measurable_exp.comp (measurable_id.neg.mul measurable_const))).mul measurable_const
    · have hl0 : l = 0 := by omega
      subst hl0
      rw [show (fun z : ℝ ↦ fellerTerm α 0 z x s) = fun _ ↦ 0 by
        ext z; exact fellerTerm_zero_index α z x s]
      exact measurable_const
  have hl_term : ∀ l : ℕ,
      ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (fellerTerm α l z x s) =
        ENNReal.ofReal (if l = 0 then 0 else
          (fellerMu α s * fellerBeta α s)⁻¹ *
            ((x / fellerBeta α s) ^ (l - 1) / ((l - 1)! : ℝ) *
              Real.exp (-x / fellerBeta α s))) := by
    intro l
    cases l with
    | zero => simp [fellerTerm_zero_index]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hbase : IntegrableOn (fun z : ℝ ↦
          ((fellerMu α s ^ (m + 1) / ((m + 1)! : ℝ)) *
            (x ^ m * Real.exp (-x / fellerBeta α s) /
              (fellerBeta α s ^ (m + 1) * (m ! : ℝ)))) *
            (z ^ (m + 1) * Real.exp (-(fellerMu α s * z)))) (Set.Ioi 0) :=
        (integrableOn_pow_mul_exp_neg_Ioi (m + 1) hμ).const_mul _
      have heqOn : Set.EqOn
          (fun z : ℝ ↦
            ((fellerMu α s ^ (m + 1) / ((m + 1)! : ℝ)) *
              (x ^ m * Real.exp (-x / fellerBeta α s) /
                (fellerBeta α s ^ (m + 1) * (m ! : ℝ)))) *
              (z ^ (m + 1) * Real.exp (-(fellerMu α s * z))))
          (fun z : ℝ ↦ fellerTerm α (m + 1) z x s) (Set.Ioi 0) := fun z _ ↦ by
        dsimp only; rw [fellerTerm_apply α (Nat.succ_le_succ (Nat.zero_le m)) z hx.le s,
          Nat.succ_sub_one, mul_pow]
        have hexp : Real.exp (-z * fellerMu α s) = Real.exp (-(fellerMu α s * z)) := by
          congr 1; ring
        rw [hexp, show m.succ = m + 1 by rfl, pow_succ, pow_succ, pow_succ]
        ring
      rw [← ofReal_integral_eq_lintegral_ofReal (hbase.congr_fun heqOn measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz ↦
          fellerTerm_nonneg α (m + 1) (Set.mem_Ioi.mp hz).le x hs)),
        setIntegral_congr_fun measurableSet_Ioi heqOn.symm, integral_const_mul,
        integral_pow_mul_exp_neg_Ioi (m + 1) hμ, div_pow, pow_succ, pow_succ]
      congr 1
      have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
      have hm1_ne : ((m + 1)! : ℝ) ≠ 0 := by positivity
      have hμm : fellerMu α s ^ m ≠ 0 := by positivity
      have hβm : fellerBeta α s ^ m ≠ 0 := by positivity
      have hfac : ((m + 1)! : ℝ) = (m + 1 : ℝ) * (m ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, show m + 1 + 1 = m + 2 by omega, pow_add]
      field_simp [hm_ne, hμ.ne', hβ.ne', hμm, hβm]
  have hlint : ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (fellerRegularDensity α z x s) =
      ENNReal.ofReal (Real.exp (-α * s)) := by
    have hpt : ∀ z ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (fellerRegularDensity α z x s) =
          ∑' l : ℕ, ENNReal.ofReal (fellerTerm α l z x s) := fun z hz ↦ by
      rw [fellerRegularDensity_def]
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun l ↦ fellerTerm_nonneg α l (Set.mem_Ioi.mp hz).le x hs)
        (summable_fellerTerm α (Set.mem_Ioi.mp hz).le x hs)
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_tsum (f := fun l z ↦ ENNReal.ofReal (fellerTerm α l z x s))
        fun l ↦ (ENNReal.measurable_ofReal.comp (hm_term l)).aemeasurable]
    simp_rw [hl_term]
    let y : ℝ := x / fellerBeta α s
    have hsum : HasSum
        (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else
          (fellerMu α s * fellerBeta α s)⁻¹ *
            ((x / fellerBeta α s) ^ (l - 1) / ((l - 1)! : ℝ) * Real.exp (-x / fellerBeta α s)))
        (Real.exp (-α * s)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have hE : HasSum (fun m : ℕ ↦ ((fellerMu α s * fellerBeta α s)⁻¹ * Real.exp (-y)) *
            (y ^ m / (m ! : ℝ)))
          (((fellerMu α s * fellerBeta α s)⁻¹ * Real.exp (-y)) * Real.exp y) := by
        simpa only [Real.exp_eq_exp_ℝ] using
          (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y).mul_left _
      have hlim_eq : ((fellerMu α s * fellerBeta α s)⁻¹ * Real.exp (-y)) * Real.exp y =
          Real.exp (-α * s) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
          fellerMu_mul_fellerBeta α hs, ← Real.exp_neg, neg_mul]
      rw [hlim_eq] at hE
      refine hE.congr_fun fun m ↦ ?_
      dsimp only [y]; rw [neg_div]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by split_ifs <;> positivity) hsum.summable,
      hsum.tsum_eq]
  have hm_dens : Measurable (fun z : ℝ ↦ fellerRegularDensity α z x s) :=
    (measurable_fellerRegularDensity_joint α s).comp (measurable_id.prodMk measurable_const)
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz ↦
      fellerRegularDensity_nonneg α (Set.mem_Ioi.mp hz).le x hs))
    hm_dens.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Normalization of `infT1PastPopnDensity`: for $\alpha \in \mathbb{R}$, $x > 0$, and $s > 0$,
$\int_0^\infty f_{X(T_1 - s)}^{\mathrm{inf}\,T_1}(z; x)\,dz = 1$. -/
theorem integral_infT1PastPopnDensity_eq_one (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∫ z in Set.Ioi (0 : ℝ), infT1PastPopnDensity α x s z = 1 := by
  have heq : Set.EqOn (infT1PastPopnDensity α x s)
      (fun z ↦ Real.exp (|α| * s) * fellerRegularDensity |α| z x s) (Set.Ioi 0) :=
    fun z hz ↦ infT1PastPopnDensity_of_pos α x s hz
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_fellerRegularDensity_x0_Ioi |α| hx hs, ← Real.exp_add]
  simp

/-! ### Effective Birth-Death Rates Above $s = 2\epsilon$ -/

/-- Effective constant birth rate $\hat\lambda(\epsilon) = \alpha / (1 - e^{-2\alpha\epsilon})$
(continuously extended to $(2\epsilon)^{-1}$ at $\alpha = 0$) generating the infinite-horizon
limiting coalescent tree above height $s = 2\epsilon$. -/
def infT1BDBirthRate (α ε : ℝ) : ℝ :=
  if α = 0 then 1 / (2 * ε) else α / (1 - Real.exp (-2 * α * ε))

/-- Effective constant death rate $\hat\mu(\epsilon) = \alpha e^{-2\alpha\epsilon} /
(1 - e^{-2\alpha\epsilon})$ (continuously extended to $(2\epsilon)^{-1}$ at $\alpha = 0$)
generating the infinite-horizon limiting coalescent tree above height $s = 2\epsilon$. -/
def infT1BDDeathRate (α ε : ℝ) : ℝ :=
  if α = 0 then 1 / (2 * ε) else α * Real.exp (-2 * α * ε) / (1 - Real.exp (-2 * α * ε))

/-- Definitional unfolding of `infT1BDBirthRate`. -/
theorem infT1BDBirthRate_def (α ε : ℝ) :
    infT1BDBirthRate α ε =
      if α = 0 then 1 / (2 * ε) else α / (1 - Real.exp (-2 * α * ε)) := (rfl)

/-- Definitional unfolding of `infT1BDDeathRate`. -/
theorem infT1BDDeathRate_def (α ε : ℝ) :
    infT1BDDeathRate α ε =
      if α = 0 then 1 / (2 * ε) else α * Real.exp (-2 * α * ε) / (1 - Real.exp (-2 * α * ε)) :=
  (rfl)

/-- Exact drift difference $\hat\lambda(\epsilon) - \hat\mu(\epsilon) = \alpha$ for $\epsilon > 0$.
-/
theorem infT1BDBirthRate_sub_deathRate (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    infT1BDBirthRate α ε - infT1BDDeathRate α ε = α := by
  by_cases hα : α = 0
  · subst hα; simp [infT1BDBirthRate_def, infT1BDDeathRate_def]
  · simp only [infT1BDBirthRate_def, infT1BDDeathRate_def, hα, ↓reduceIte]
    have hne : 1 - Real.exp (-2 * α * ε) ≠ 0 := by
      intro h
      have h1 : Real.exp (-2 * α * ε) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      have h2 := Real.exp_injective h1
      rcases mul_eq_zero.mp h2 with h2a | hε0
      · rcases mul_eq_zero.mp h2a with hneg | rfl
        · norm_num at hneg
        · exact hα rfl
      · exact hε.ne' hε0
    rw [← sub_div, div_eq_iff hne]
    ring

private lemma one_sub_exp_div_isBigO {α : ℝ} (hα : α ≠ 0) :
    (fun ε ↦ (2 * α * ε) / (1 - Real.exp (-2 * α * ε)) - (1 + α * ε)) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 2) := by
  have hlin_u : Tendsto (fun ε : ℝ ↦ -2 * α * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ -2 * α * ε) := continuous_const.mul continuous_id
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hexp3 : (fun u : ℝ ↦ Real.exp u - (1 + u + u ^ 2 / 2)) =O[𝓝 0] (fun u ↦ u ^ 3) := by
    refine (Real.exp_sub_sum_range_isBigO_pow 3).congr_left fun u ↦ ?_
    simp [Finset.sum_range_succ, Nat.factorial, add_assoc]
  have hrem : (fun ε : ℝ ↦ Real.exp (-2 * α * ε) -
      (1 + (-2 * α * ε) + (-2 * α * ε) ^ 2 / 2)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
    have hcomp := hexp3.comp_tendsto hlin_u
    have hcub : (fun ε : ℝ ↦ (-2 * α * ε) ^ 3) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
      refine ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] 0)).const_mul_left
        ((-2 * α) ^ 3)).congr_left fun ε ↦ ?_
      ring
    exact hcomp.trans hcub
  have hexp2 : (fun u : ℝ ↦ Real.exp u - (1 + u)) =o[𝓝 0] id := by
    refine (Real.exp_sub_sum_range_succ_isLittleO_pow 1).congr (fun u ↦ ?_) (fun u ↦ ?_)
    · simp [Finset.sum_range_succ]
    · simp
  have hden_little :
      (fun ε : ℝ ↦ Real.exp (-2 * α * ε) - (1 + (-2 * α * ε))) =o[𝓝[>] 0] id := by
    have hcomp := hexp2.comp_tendsto hlin_u
    have hlinO : (fun ε : ℝ ↦ -2 * α * ε) =O[𝓝[>] 0] id := by
      simpa using (Asymptotics.isBigO_refl (id : ℝ → ℝ) (𝓝[>] 0)).const_mul_left (-2 * α)
    exact hcomp.trans_isBigO hlinO
  have hden_lb : ∀ᶠ ε in 𝓝[>] 0, |α| * ε ≤ |1 - Real.exp (-2 * α * ε)| := by
    have hb := hden_little.bound (show 0 < |α| from abs_pos.mpr hα)
    filter_upwards [hb, self_mem_nhdsWithin] with ε hε (hε_pos : 0 < ε)
    simp only [Real.norm_eq_abs, id_eq, abs_of_pos hε_pos] at hε
    have htri : |(-2 * α * ε)| - |Real.exp (-2 * α * ε) - (1 + (-2 * α * ε))| ≤
        |1 - Real.exp (-2 * α * ε)| := by
      have heq : 1 - Real.exp (-2 * α * ε) =
          -(-2 * α * ε) - (Real.exp (-2 * α * ε) - (1 + (-2 * α * ε))) := by ring
      rw [heq]
      calc
        |-2 * α * ε| - |Real.exp (-2 * α * ε) - (1 + (-2 * α * ε))|
          = |-(-2 * α * ε)| - |Real.exp (-2 * α * ε) - (1 + (-2 * α * ε))| := by rw [abs_neg]
        _ ≤ |-(-2 * α * ε) - (Real.exp (-2 * α * ε) - (1 + (-2 * α * ε)))| :=
            abs_sub_abs_le_abs_sub _ _
    have habs2 : |(-2 * α * ε)| = 2 * |α| * ε := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hε_pos]
    linarith
  let R : ℝ → ℝ := fun ε ↦ Real.exp (-2 * α * ε) - (1 + (-2 * α * ε) + (-2 * α * ε) ^ 2 / 2)
  have hnumO : (fun ε : ℝ ↦ 2 * α ^ 3 * ε ^ 3 + (1 + α * ε) * R ε) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 3) := by
    have h1 : (fun ε : ℝ ↦ 2 * α ^ 3 * ε ^ 3) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left (2 * α ^ 3)
    have hbd1 : (fun ε : ℝ ↦ 1 + α * ε) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
      have hc : Continuous (fun ε : ℝ ↦ 1 + α * ε) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have h2 : (fun ε : ℝ ↦ (1 + α * ε) * R ε) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
      (hbd1.mul hrem).congr (fun ε ↦ by dsimp only [R]) (fun ε ↦ by ring)
    exact h1.add h2
  rw [Asymptotics.isBigO_iff] at hnumO ⊢
  obtain ⟨C, hC⟩ := hnumO
  refine ⟨max C 0 / |α|, ?_⟩
  filter_upwards [hC, hden_lb, self_mem_nhdsWithin] with ε hε hden (hε_pos : 0 < ε)
  have hden_pos : 0 < |1 - Real.exp (-2 * α * ε)| :=
    lt_of_lt_of_le (mul_pos (abs_pos.mpr hα) hε_pos) hden
  have hden_ne : 1 - Real.exp (-2 * α * ε) ≠ 0 := abs_pos.mp hden_pos
  have hexp_eq : 1 - Real.exp (-2 * α * ε) = 2 * α * ε - 2 * α ^ 2 * ε ^ 2 - R ε := by
    dsimp only [R]; ring
  have hnum_eq : 2 * α * ε - (1 + α * ε) * (1 - Real.exp (-2 * α * ε)) =
      2 * α ^ 3 * ε ^ 3 + (1 + α * ε) * R ε := by
    rw [hexp_eq]; ring
  have hquot : (2 * α * ε) / (1 - Real.exp (-2 * α * ε)) - (1 + α * ε) =
      (2 * α ^ 3 * ε ^ 3 + (1 + α * ε) * R ε) / (1 - Real.exp (-2 * α * ε)) := by
    rw [← hnum_eq, sub_div, mul_div_cancel_right₀ _ hden_ne]
  rw [hquot, Real.norm_eq_abs, abs_div, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε_pos.le 3)] at hε
  have hnum_le : |2 * α ^ 3 * ε ^ 3 + (1 + α * ε) * R ε| ≤ max C 0 * ε ^ 3 :=
    hε.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hε_pos.le 3))
  calc
    |2 * α ^ 3 * ε ^ 3 + (1 + α * ε) * R ε| / |1 - Real.exp (-2 * α * ε)|
      ≤ (max C 0 * ε ^ 3) / (|α| * ε) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos (abs_pos.mpr hα) hε_pos) hden
    _ = max C 0 / |α| * ε ^ 2 := by field_simp [hε_pos.ne', (abs_pos.mpr hα).ne']

/-- Small-$\epsilon$ asymptotic expansion of the effective birth rate `infT1BDBirthRate`:
as $\epsilon \to 0^+$,
$$\hat\lambda(\epsilon) = \frac{1}{2\epsilon} + \frac{\alpha}{2} + \mathcal{O}(\epsilon).$$ -/
theorem infT1BDBirthRate_isBigO (α : ℝ) :
    (fun ε ↦ infT1BDBirthRate α ε - (1 / (2 * ε) + α / 2)) =O[𝓝[>] 0] id := by
  by_cases hα : α = 0
  · subst hα
    exact (Asymptotics.isBigO_zero _ _).congr'
      (Eventually.of_forall fun ε ↦ by simp [infT1BDBirthRate_def])
      (Eventually.of_forall fun _ ↦ rfl)
  · have h := (one_sub_exp_div_isBigO hα).mul
      (Asymptotics.isBigO_refl (fun ε : ℝ ↦ (2 * ε)⁻¹) (𝓝[>] 0))
    have hscale : (fun ε : ℝ ↦ ε ^ 2 * (2 * ε)⁻¹) =O[𝓝[>] 0] id := by
      refine ((Asymptotics.isBigO_refl (id : ℝ → ℝ) (𝓝[>] 0)).const_mul_left (2⁻¹ : ℝ)).congr'
        ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [id_eq]; field_simp [hε.ne']
    refine (h.trans hscale).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [infT1BDBirthRate_def, hα, ↓reduceIte]
    have hne : 1 - Real.exp (-2 * α * ε) ≠ 0 := by
      intro hzero
      have h1 : Real.exp (-2 * α * ε) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      rcases mul_eq_zero.mp (Real.exp_injective h1) with h2a | hε0
      · rcases mul_eq_zero.mp h2a with hneg | rfl
        · norm_num at hneg
        · exact hα rfl
      · exact hε.ne' hε0
    field_simp [hε.ne', hne]

/-- Small-$\epsilon$ asymptotic expansion of the effective death rate `infT1BDDeathRate`:
as $\epsilon \to 0^+$,
$$\hat\mu(\epsilon) = \frac{1}{2\epsilon} - \frac{\alpha}{2} + \mathcal{O}(\epsilon).$$ -/
theorem infT1BDDeathRate_isBigO (α : ℝ) :
    (fun ε ↦ infT1BDDeathRate α ε - (1 / (2 * ε) - α / 2)) =O[𝓝[>] 0] id := by
  refine (infT1BDBirthRate_isBigO α).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  linarith [infT1BDBirthRate_sub_deathRate α hε]

end Papers.arxiv_2504_19428

end
