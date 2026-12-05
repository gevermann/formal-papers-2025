module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.Generator
public import Papers.arxiv_2510_06177.BellPiecewise
public import PaperLib.Probability.Copula.Multivariate.Basic
public import PaperLib.Probability.Copula.Multivariate.Calculus
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.SpecialFunctions.LambertWSeries
import TauCeti.Analysis.CompletelyMonotone.Limits
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multivariate Power-Divergence Copulas: Non-Existence and Complete Monotonicity

This module formalizes the multivariate power-divergence Archimedean operation `pdMultiOp` in
dimensions $d \ge 3$, proves non-differentiability of $\phi_\lambda^{[-1]}$ at $\phi_\lambda(0)$
and non-existence of multivariate power-divergence copulas for $\lambda > 0$ (`d ≥ 3`), proves
global $(0, \infty)$-differentiability of $\phi_\lambda^{[-1]}$ for $-1 < \lambda \le 0$, and
proves complete monotonicity of $\phi_{-1}^{-1}$ and $\phi_{-2}^{-1}$ together with the resulting
$d$-dimensional copulas `pdNegOneMultiCopula` and `pdNegTwoMultiCopula` for all $d \ge 1$.

## Main declarations

* `Papers.«arxiv-2510.06177».pdMultiOp`, `Papers.«arxiv-2510.06177».pdMultiOp_def`,
  `Papers.«arxiv-2510.06177».pdMultiOp_snoc_one`,
  `Papers.«arxiv-2510.06177».pdMultiOp_eq_strictArchimedeanMultiOp`: $d$-ary power-divergence
  operation and marginal/strict-Archimedean identities.
* `Papers.«arxiv-2510.06177».lem_no_derivative_at_phi0`,
  `Papers.«arxiv-2510.06177».thm_no_pd_copulas_d_geq_3_lambda_above_0`: non-differentiability at
  $\phi_\lambda(0)$ and non-existence of $d$-copulas for $\lambda > 0$ and $d \ge 3$.
* `Papers.«arxiv-2510.06177».lem_derivative_exists`: global differentiability of
  $\phi_\lambda^{[-1]}$ on $(0, \infty)$ for $-1 < \lambda \le 0$ with vanishing derivative at
  $1 / (\lambda + 1)$.
* `Papers.«arxiv-2510.06177».lem_pd_copulas_completely_monotone`,
  `Papers.«arxiv-2510.06177».thm_completely_monotone_cases`,
  `Papers.«arxiv-2510.06177».pdNegOneMultiCopula`,
  `Papers.«arxiv-2510.06177».pdNegTwoMultiCopula`: complete monotonicity of $\phi_{-1}^{-1}$ and
  $\phi_{-2}^{-1}$ and bundled $d$-copulas in all dimensions $d \ge 1$.

## Source correspondence

Source file: `PearseBondell_ArchCopula_Arxiv.tex`:

* Section 3.8 (`\label{sec:multivariate}`) and Supplement S7 (`\label{sec:proofs}`):
  - Lemma 3.1 (`\label{lem:no_derivative_at_phi0}`): `lem_no_derivative_at_phi0`.
  - Theorem 3.5 (`\label{thm:no_pd_copulas_d_geq_3_lambda_above_0}`):
    `thm_no_pd_copulas_d_geq_3_lambda_above_0`.
  - Lemma 3.2 (`\label{lem:derivative_exists}`): `lem_derivative_exists`.
  - Lemma 3.4 (`\label{lem:pd_copulas_completely_monotone}`): `lem_pd_copulas_completely_monotone`.
  - Theorem 3.7 (`\label{thm:completely_monotone_cases}`): `thm_completely_monotone_cases`,
    `pdNegOneMultiCopula`, `pdNegTwoMultiCopula`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ContDiff Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Multivariate Power-Divergence Operation -/

/-- The $d$-dimensional power-divergence Archimedean copula operation
$C_\lambda(u_1, \dots, u_d) = \phi_\lambda^{[-1]}(\phi_\lambda(u_1) + \cdots + \phi_\lambda(u_d))$
with boundary grounding $C_\lambda(u) = 0$ whenever any coordinate $u_i = 0$. -/
def pdMultiOp (lam : ℝ) (d : ℕ) (u : Fin d → unitInterval) : ℝ :=
  if ∃ i, (u i : ℝ) = 0 then 0 else pdPseudoInv lam (∑ i : Fin d, pdGen lam (u i))

/-- Definitional unfolding of `pdMultiOp`. -/
theorem pdMultiOp_def (lam : ℝ) (d : ℕ) (u : Fin d → unitInterval) :
    pdMultiOp lam d u =
      if ∃ i, (u i : ℝ) = 0 then 0 else pdPseudoInv lam (∑ i : Fin d, pdGen lam (u i)) :=
  (rfl)

/-- Appending a unit coordinate `1` preserves `pdMultiOp`. -/
theorem pdMultiOp_snoc_one (lam : ℝ) (m : ℕ) (u : Fin m → unitInterval) :
    pdMultiOp lam (m + 1) (Fin.snoc u 1) = pdMultiOp lam m u := by
  rw [pdMultiOp_def, pdMultiOp_def]
  have hex : (∃ i : Fin (m + 1), ((Fin.snoc (α := fun _ ↦ unitInterval) u 1 i :
      unitInterval) : ℝ) = 0) ↔ ∃ j : Fin m, (u j : ℝ) = 0 := by
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simp [hj]⟩⟩
    rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact ⟨j, by simpa using hi⟩
    · simp at hi
  by_cases hu : ∃ j : Fin m, (u j : ℝ) = 0
  · rw [ite_eq_left (hex.mpr hu), ite_eq_left hu]
  · have hne : ¬ ∃ i : Fin (m + 1), ((Fin.snoc (α := fun _ ↦ unitInterval) u 1 i :
        unitInterval) : ℝ) = 0 := mt hex.mp hu
    rw [ite_eq_right hne, ite_eq_right hu]
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Set.Icc.coe_one,
      pdGen_one, add_zero]

/-- For $\lambda \le -1$, `pdMultiOp lam d` coincides with the strict Archimedean operation
`strictArchimedeanMultiOp (pdPseudoInv lam) d`. -/
theorem pdMultiOp_eq_strictArchimedeanMultiOp {lam : ℝ} (hlam : lam ≤ -1) (d : ℕ) :
    pdMultiOp lam d = strictArchimedeanMultiOp (pdPseudoInv lam) d := by
  funext u
  rw [pdMultiOp_def, strictArchimedeanMultiOp_def]
  have hex : (∃ i : Fin d, (u i : ℝ) = 0) ↔ ∃ i : Fin d, u i = 0 :=
    exists_congr fun i ↦ by rw [← Subtype.coe_inj, Set.Icc.coe_zero]
  by_cases hu : ∃ i : Fin d, u i = 0
  · rw [ite_eq_left (hex.mpr hu), ite_eq_left hu]
  · have hne : ¬ ∃ i : Fin d, (u i : ℝ) = 0 := mt hex.mp hu
    rw [ite_eq_right hne, ite_eq_right hu]
    push Not at hu
    have hstrict := isStrictLaplaceGenerator_pdPseudoInv hlam
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui_pos : 0 < (u i : ℝ) :=
      lt_of_le_of_ne' (unitInterval.nonneg (u i)) (Subtype.coe_ne_coe.mpr (hu i))
    have hinv := strictLaplaceInv_apply_self hstrict (pdGen_nonneg lam hui_pos)
    rw [pdPseudoInv_pdGen ⟨hui_pos, (u i).2.2⟩] at hinv
    exact hinv.symm

/-- Nonnegativity of `pdGen lam x` on $[0, \infty)$ when $\lambda > -1$. -/
theorem pdGen_nonneg_of_lt {lam x : ℝ} (hlam : -1 < lam) (hx : 0 ≤ x) :
    0 ≤ pdGen lam x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [pdGen_zero_eq hlam]; exact one_div_nonneg.mpr (by linarith)
  · exact pdGen_nonneg lam hx_pos

private lemma pdMultiOp_eval_of_lt {lam : ℝ} (hlam : -1 < lam) {d : ℕ}
    {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i) :
    pdMultiOp lam d (fun i ↦ ⟨pdPseudoInv lam (t i), pdPseudoInv_mem_Icc (ht i)⟩) =
      pdPseudoInv lam (∑ i : Fin d, t i) := by
  let u : Fin d → unitInterval := fun i ↦ ⟨pdPseudoInv lam (t i), pdPseudoInv_mem_Icc (ht i)⟩
  change pdMultiOp lam d u = _
  rw [pdMultiOp_def]
  by_cases hzero : ∃ i : Fin d, (u i : ℝ) = 0
  · rw [ite_eq_left hzero]
    obtain ⟨i₀, hi₀⟩ := hzero
    change pdPseudoInv lam (t i₀) = 0 at hi₀
    have hge : 1 / (lam + 1) ≤ t i₀ := by
      by_contra hlt
      push Not at hlt
      have hltE : (t i₀ : EReal) < pdGenZero lam := by
        rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff]; exact hlt
      linarith [(pdPseudoInv_mem_Ioc (ht i₀) hltE).1]
    have hsum_ge : 1 / (lam + 1) ≤ ∑ i : Fin d, t i :=
      hge.trans (Finset.single_le_sum (fun i _ ↦ ht i) (Finset.mem_univ i₀))
    exact (pdPseudoInv_eq_zero_of_ge hlam hsum_ge).symm
  · rw [ite_eq_right hzero]
    push Not at hzero
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : t i < 1 / (lam + 1) := by
      by_contra hge
      push Not at hge
      exact hzero i (pdPseudoInv_eq_zero_of_ge hlam hge)
    have hltE : (t i : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff]; exact hlt
    exact pdGen_pdPseudoInv (ht i) hltE

/-- Evaluation of `pdMultiOp lam 3` on a triple of pseudoinverse values for $\lambda > -1$. -/
theorem pdMultiOp_three_mkU {lam : ℝ} (hlam : -1 < lam)
    {s₀ s₁ s₂ : ℝ} (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    pdMultiOp lam 3
        ![⟨pdPseudoInv lam s₀, pdPseudoInv_mem_Icc hs₀⟩,
          ⟨pdPseudoInv lam s₁, pdPseudoInv_mem_Icc hs₁⟩,
          ⟨pdPseudoInv lam s₂, pdPseudoInv_mem_Icc hs₂⟩] =
      pdPseudoInv lam (s₀ + s₁ + s₂) := by
  let s : Fin 3 → ℝ := ![s₀, s₁, s₂]
  have hs : ∀ i, 0 ≤ s i := fun i ↦ by fin_cases i <;> assumption
  have hu : (![⟨pdPseudoInv lam s₀, pdPseudoInv_mem_Icc hs₀⟩,
      ⟨pdPseudoInv lam s₁, pdPseudoInv_mem_Icc hs₁⟩,
      ⟨pdPseudoInv lam s₂, pdPseudoInv_mem_Icc hs₂⟩] : Fin 3 → unitInterval) =
      fun i ↦ ⟨pdPseudoInv lam (s i), pdPseudoInv_mem_Icc (hs i)⟩ := by
    ext i; fin_cases i <;> rfl
  rw [hu, pdMultiOp_eval_of_lt hlam hs, Fin.sum_univ_three]
  rfl

/-- Explicit eight-vertex alternating sum expansion of `hyperrectVol C a b` in $3$ dimensions. -/
theorem hyperrectVol_three_eq (C : (Fin 3 → unitInterval) → ℝ) (a b : Fin 3 → unitInterval) :
    hyperrectVol C a b =
      C ![b 0, b 1, b 2] - C ![a 0, b 1, b 2] - C ![b 0, a 1, b 2] - C ![b 0, b 1, a 2] +
        C ![a 0, a 1, b 2] + C ![a 0, b 1, a 2] + C ![b 0, a 1, a 2] - C ![a 0, a 1, a 2] := by
  rw [hyperrectVol_def, ← Finset.powerset_univ]
  have huniv : (Finset.univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hv000 : boxVertex a b ∅ = ![b 0, b 1, b 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv100 : boxVertex a b {0} = ![a 0, b 1, b 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv010 : boxVertex a b {1} = ![b 0, a 1, b 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv001 : boxVertex a b {2} = ![b 0, b 1, a 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv110 : boxVertex a b {0, 1} = ![a 0, a 1, b 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv101 : boxVertex a b {0, 2} = ![a 0, b 1, a 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv011 : boxVertex a b {1, 2} = ![b 0, a 1, a 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  have hv111 : boxVertex a b {0, 1, 2} = ![a 0, a 1, a 2] := by
    ext i; fin_cases i <;> simp [boxVertex_apply]
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, hv000, hv100, hv010, hv001, hv110, hv101, hv011, hv111]
  have hc0 : (∅ : Finset (Fin 3)).card = 0 := by decide
  have hc1 : ({0} : Finset (Fin 3)).card = 1 := by decide
  have hc2 : ({1} : Finset (Fin 3)).card = 1 := by decide
  have hc3 : ({2} : Finset (Fin 3)).card = 1 := by decide
  have hc4 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc5 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc6 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc7 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  ring

/-! ### 2. Non-Differentiability and Non-Existence for `λ > 0` -/

private lemma tendsto_div_sub_pdGen_nhdsGT_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ ↦ x / (1 / (lam + 1) - pdGen lam x)) (𝓝[>] 0) (𝓝 lam) := by
  have h0 : lam ≠ 0 := hlam.ne'
  have h1 : lam ≠ -1 := by linarith
  have h1' : lam + 1 ≠ 0 := by linarith
  have heq : Set.EqOn (fun x : ℝ ↦ x / (1 / (lam + 1) - pdGen lam x))
      (fun x : ℝ ↦ lam * (lam + 1) / ((lam + 1) - x ^ lam)) (Set.Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [pdGen_of_ne h0 h1 x]
    have hxpow : x ^ (lam + 1) = x ^ lam * x := by rw [Real.rpow_add hx.1, Real.rpow_one]
    have hsub : 1 / (lam + 1) - (x ^ (lam + 1) - x + lam * (1 - x)) / (lam * (lam + 1)) =
        x * ((lam + 1) - x ^ lam) / (lam * (lam + 1)) := by
      rw [hxpow]; field_simp [h0, h1']; ring
    rw [hsub]
    have hpos : 0 < (lam + 1) - x ^ lam := by
      have hxlt : x ^ lam < 1 := Real.rpow_lt_one hx.1.le hx.2 hlam
      linarith
    field_simp [hx.1.ne', hpos.ne', h0, h1']
  refine Tendsto.congr'
    (eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ (heq hx).symm) ?_
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ lam) (𝓝[>] 0) (𝓝 0) := by
    have hca : ContinuousAt (fun x : ℝ ↦ x ^ lam) 0 :=
      continuousAt_id.rpow_const (Or.inr hlam.le)
    simpa [Real.zero_rpow h0] using hca.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun x : ℝ ↦ (lam + 1) - x ^ lam) (𝓝[>] 0) (𝓝 (lam + 1)) := by
    simpa using tendsto_const_nhds.sub hrpow
  have hlim : Tendsto (fun x : ℝ ↦ lam * (lam + 1) / ((lam + 1) - x ^ lam))
      (𝓝[>] 0) (𝓝 (lam * (lam + 1) / (lam + 1))) :=
    tendsto_const_nhds.div hden h1'
  rwa [mul_div_cancel_right₀ lam h1'] at hlim

/-- For $\lambda > 0$, the pseudoinverse $\phi_\lambda^{[-1]}$ is not differentiable at
$t = \phi_\lambda(0) = 1 / (\lambda + 1)$. -/
theorem lem_no_derivative_at_phi0 {lam : ℝ} (hlam : 0 < lam) :
    ¬ DifferentiableAt ℝ (pdPseudoInv lam) (1 / (lam + 1)) := by
  intro hd
  set t₀ : ℝ := 1 / (lam + 1)
  have hlt_neg1 : -1 < lam := by linarith
  have ht0_val : pdPseudoInv lam t₀ = 0 := pdPseudoInv_eq_zero_of_ge hlt_neg1 le_rfl
  have hright : HasDerivWithinAt (pdPseudoInv lam) 0 (Set.Ioi t₀) t₀ := by
    refine (hasDerivWithinAt_const t₀ (Set.Ioi t₀) (0 : ℝ)).congr (fun t ht ↦ ?_) ht0_val
    exact pdPseudoInv_eq_zero_of_ge hlt_neg1 (le_of_lt (mem_Ioi.mp ht))
  have hderiv0 : deriv (pdPseudoInv lam) t₀ = 0 :=
    (uniqueDiffWithinAt_Ioi t₀).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hright
  have hslope : Tendsto (slope (pdPseudoInv lam) t₀) (𝓝[≠] t₀) (𝓝 0) := by
    simpa [hderiv0] using hd.hasDerivAt.tendsto_slope
  have hgen_lim : Tendsto (pdGen lam) (𝓝[>] 0) (𝓝[≠] t₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pdGen_nhdsGT_zero_of_lt hlt_neg1) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hanti : pdGen lam x < pdGen lam 0 :=
      strictAntiOn_pdGen_Icc hlt_neg1 ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    rw [pdGen_zero_eq hlt_neg1] at hanti
    exact hanti.ne
  have hcomp : Tendsto (fun x : ℝ ↦ slope (pdPseudoInv lam) t₀ (pdGen lam x))
      (𝓝[>] 0) (𝓝 0) := hslope.comp hgen_lim
  have hcomp_neg : Tendsto (fun x : ℝ ↦ -(x / (t₀ - pdGen lam x))) (𝓝[>] 0) (𝓝 0) := by
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [slope_def_field, pdPseudoInv_pdGen ⟨hx.1, hx.2.le⟩, ht0_val, sub_zero]
    have hlt : pdGen lam x < t₀ := by
      have hanti : pdGen lam x < pdGen lam 0 :=
        strictAntiOn_pdGen_Icc hlt_neg1 ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
      rwa [pdGen_zero_eq hlt_neg1] at hanti
    have hne1 : pdGen lam x - t₀ ≠ 0 := by linarith
    have hne2 : t₀ - pdGen lam x ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  have hneg_lam : Tendsto (fun x : ℝ ↦ -(x / (t₀ - pdGen lam x))) (𝓝[>] 0) (𝓝 (-lam)) := by
    dsimp [t₀]
    exact (tendsto_div_sub_pdGen_nhdsGT_zero hlam).neg
  have heq0 : (-lam : ℝ) = 0 := tendsto_nhds_unique hneg_lam hcomp_neg
  linarith

private lemma pdMultiOp_three_not_copula_of_pos {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsMultivariateCopula 3 (pdMultiOp lam 3) := by
  intro hC
  set t₀ : ℝ := 1 / (lam + 1)
  have hlt_neg1 : -1 < lam := by linarith
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr (by linarith)
  have hlim_x : Tendsto (fun h : ℝ ↦ pdPseudoInv lam (t₀ - h)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (pdPseudoInv lam) t₀ :=
        (continuousOn_pdPseudoInv lam).continuousAt (Ici_mem_nhds ht₀_pos)
      have hsub : Tendsto (fun h : ℝ ↦ t₀ - h) (𝓝[>] 0) (𝓝 t₀) := by
        have hc : Continuous (fun h : ℝ ↦ t₀ - h) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hcomp := hcont.tendsto.comp hsub
      rwa [pdPseudoInv_eq_zero_of_ge hlt_neg1 le_rfl] at hcomp
    · filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with h hh
      have hltE : ((t₀ - h : ℝ) : EReal) < pdGenZero lam := by
        rw [pdGenZero_of_lt hlt_neg1, EReal.coe_lt_coe_iff]; linarith [hh.1]
      exact (pdPseudoInv_mem_Ioc (by linarith [hh.2]) hltE).1
  have hlim_q : Tendsto (fun h : ℝ ↦ pdPseudoInv lam (t₀ - h) / h) (𝓝[>] 0) (𝓝 lam) := by
    have hcomp := (tendsto_div_sub_pdGen_nhdsGT_zero hlam).comp hlim_x
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with h hh
    have hltE : ((t₀ - h : ℝ) : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_lt hlt_neg1, EReal.coe_lt_coe_iff]; linarith [hh.1]
    have hsub_t0 : 1 / (lam + 1) - (t₀ - h) = h := by dsimp [t₀]; ring
    rw [Function.comp_apply, pdGen_pdPseudoInv (by linarith [hh.2]) hltE, hsub_t0]
  have hlim_2 :
      Tendsto (fun δ : ℝ ↦ pdPseudoInv lam (t₀ - 2 * δ) / (2 * δ)) (𝓝[>] 0) (𝓝 lam) := by
    refine hlim_q.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have hc : Continuous (fun δ : ℝ ↦ 2 * δ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos zero_lt_two hδ
  have hlim_diff : Tendsto (fun δ : ℝ ↦
      2 * (pdPseudoInv lam (t₀ - 2 * δ) / (2 * δ)) - 3 * (pdPseudoInv lam (t₀ - δ) / δ))
      (𝓝[>] 0) (𝓝 (-lam)) := by
    have h := (hlim_2.const_mul 2).sub (hlim_q.const_mul 3)
    simpa [show (2 : ℝ) * lam - 3 * lam = -lam by ring] using h
  have hev_neg : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      2 * (pdPseudoInv lam (t₀ - 2 * δ) / (2 * δ)) - 3 * (pdPseudoInv lam (t₀ - δ) / δ) < 0 :=
    hlim_diff (Iio_mem_nhds (neg_lt_zero.mpr hlam))
  obtain ⟨δ, hdiff_neg, hδ_mem⟩ := (hev_neg.and (Ioo_mem_nhdsGT (half_pos ht₀_pos))).exists
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_lt : δ < t₀ / 2 := hδ_mem.2
  have hvol_neg : pdPseudoInv lam (t₀ - 2 * δ) - 3 * pdPseudoInv lam (t₀ - δ) < 0 := by
    have heq : (pdPseudoInv lam (t₀ - 2 * δ) - 3 * pdPseudoInv lam (t₀ - δ)) / δ =
        2 * (pdPseudoInv lam (t₀ - 2 * δ) / (2 * δ)) - 3 * (pdPseudoInv lam (t₀ - δ) / δ) := by
      field_simp [hδ_pos.ne']
    have hdiv_neg : (pdPseudoInv lam (t₀ - 2 * δ) - 3 * pdPseudoInv lam (t₀ - δ)) / δ < 0 :=
      heq ▸ hdiff_neg
    by_contra hge
    push Not at hge
    linarith [div_nonneg hge hδ_pos.le]
  let x₀ : ℝ := t₀ - 2 * δ
  let y₀ : ℝ := t₀ - δ
  let x₁ : ℝ := 0
  let y₁ : ℝ := δ
  let x₂ : ℝ := 0
  let y₂ : ℝ := δ
  have hx₀_nn : 0 ≤ x₀ := by linarith
  have hy₀_nn : 0 ≤ y₀ := by linarith
  have hx₁_nn : 0 ≤ x₁ := le_rfl
  have hy₁_nn : 0 ≤ y₁ := hδ_pos.le
  have hx₂_nn : 0 ≤ x₂ := le_rfl
  have hy₂_nn : 0 ≤ y₂ := hδ_pos.le
  let mkU : ∀ {t : ℝ}, 0 ≤ t → unitInterval :=
    fun {t} ht ↦ ⟨pdPseudoInv lam t, pdPseudoInv_mem_Icc ht⟩
  let a : Fin 3 → unitInterval := ![mkU hy₀_nn, mkU hy₁_nn, mkU hy₂_nn]
  let b : Fin 3 → unitInterval := ![mkU hx₀_nn, mkU hx₁_nn, mkU hx₂_nn]
  have hab : a ≤ b := by
    intro i
    have hanti := antitoneOn_pdPseudoInv lam
    fin_cases i
    · exact Subtype.coe_le_coe.mpr (hanti hx₀_nn hy₀_nn (by linarith [hδ_pos]))
    · exact Subtype.coe_le_coe.mpr (hanti hx₁_nn hy₁_nn hδ_pos.le)
    · exact Subtype.coe_le_coe.mpr (hanti hx₂_nn hy₂_nn hδ_pos.le)
  have hvol_nn : 0 ≤ hyperrectVol (pdMultiOp lam 3) a b :=
    (isMultivariateCopula_iff.mp hC).2.2 hab
  have hvol_eq : hyperrectVol (pdMultiOp lam 3) a b =
      pdPseudoInv lam (t₀ - 2 * δ) - 3 * pdPseudoInv lam (t₀ - δ) := by
    rw [hyperrectVol_three_eq]
    dsimp [a, b]
    rw [pdMultiOp_three_mkU hlt_neg1 hx₀_nn hx₁_nn hx₂_nn,
      pdMultiOp_three_mkU hlt_neg1 hy₀_nn hx₁_nn hx₂_nn,
      pdMultiOp_three_mkU hlt_neg1 hx₀_nn hy₁_nn hx₂_nn,
      pdMultiOp_three_mkU hlt_neg1 hx₀_nn hx₁_nn hy₂_nn,
      pdMultiOp_three_mkU hlt_neg1 hy₀_nn hy₁_nn hx₂_nn,
      pdMultiOp_three_mkU hlt_neg1 hy₀_nn hx₁_nn hy₂_nn,
      pdMultiOp_three_mkU hlt_neg1 hx₀_nn hy₁_nn hy₂_nn,
      pdMultiOp_three_mkU hlt_neg1 hy₀_nn hy₁_nn hy₂_nn]
    have hs000 : x₀ + x₁ + x₂ = t₀ - 2 * δ := by simp [x₀, x₁, x₂]
    have hs100 : y₀ + x₁ + x₂ = t₀ - δ := by simp [y₀, x₁, x₂]
    have hs010 : x₀ + y₁ + x₂ = t₀ - δ := by dsimp [x₀, y₁, x₂]; ring
    have hs001 : x₀ + x₁ + y₂ = t₀ - δ := by dsimp [x₀, x₁, y₂]; ring
    have hs110 : y₀ + y₁ + x₂ = t₀ := by simp [y₀, y₁, x₂]
    have hs101 : y₀ + x₁ + y₂ = t₀ := by simp [y₀, x₁, y₂]
    have hs011 : x₀ + y₁ + y₂ = t₀ := by dsimp [x₀, y₁, y₂]; ring
    have hs111 : y₀ + y₁ + y₂ = t₀ + δ := by dsimp [y₀, y₁, y₂]; ring
    rw [hs000, hs100, hs010, hs001, hs110, hs101, hs011, hs111,
      pdPseudoInv_eq_zero_of_ge hlt_neg1 le_rfl,
      pdPseudoInv_eq_zero_of_ge hlt_neg1 (by linarith : t₀ ≤ t₀ + δ)]
    ring
  linarith

/-- For every $\lambda > 0$ and every dimension $d \ge 3$, `pdMultiOp lam d` is not a multivariate
$d$-copula. -/
theorem thm_no_pd_copulas_d_geq_3_lambda_above_0 {lam : ℝ} (hlam : 0 < lam) {d : ℕ}
    (hd : 3 ≤ d) : ¬ IsMultivariateCopula d (pdMultiOp lam d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  intro hC
  have hind : ∀ m : ℕ, ∀ C : MultivariateCopula (3 + m),
      (∀ u, C u = pdMultiOp lam (3 + m) u) → False := by
    intro m
    induction m with
    | zero =>
      intro C hCeq
      have heq : (C : (Fin 3 → unitInterval) → ℝ) = pdMultiOp lam 3 := funext hCeq
      exact pdMultiOp_three_not_copula_of_pos hlam (heq ▸ C.isMultivariateCopula)
    | succ m ih =>
      intro C hCeq
      refine ih C.marginalLast fun u ↦ ?_
      rw [C.marginalLast_apply, hCeq]
      exact pdMultiOp_snoc_one lam (3 + m) u
  exact hind k (MultivariateCopula.ofIsMultivariateCopula (pdMultiOp lam (3 + k)) hC)
    fun u ↦ MultivariateCopula.ofIsMultivariateCopula_apply (pdMultiOp lam (3 + k)) hC u

/-! ### 3. Global Differentiability on `(0, ∞)` for `-1 < λ ≤ 0` -/

/-- For $\lambda > -1$ and $t \in (0, 1 / (\lambda + 1))$, `pdPseudoInv lam t` lies in `(0, 1)`. -/
theorem pdPseudoInv_mem_Ioo_of_mem_Ioo {lam : ℝ} (hlam : -1 < lam)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (1 / (lam + 1))) :
    pdPseudoInv lam t ∈ Set.Ioo 0 1 := by
  have hltE : (t : EReal) < pdGenZero lam := by
    rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff]; exact ht.2
  have hmem := pdPseudoInv_mem_Ioc ht.1.le hltE
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 ↦ ?_⟩
  have hgen := pdGen_pdPseudoInv ht.1.le hltE
  rw [h1, pdGen_one] at hgen
  linarith [ht.1]

/-- Inverse-function differentiability of `pdPseudoInv lam` on $(0, 1 / (\lambda + 1))$ when
$\lambda > -1$. -/
theorem hasDerivAt_pdPseudoInv_of_mem_Ioo {lam : ℝ} (hlam : -1 < lam)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (1 / (lam + 1))) :
    HasDerivAt (pdPseudoInv lam) (pdGenDeriv lam (pdPseudoInv lam t))⁻¹ t := by
  have hx : pdPseudoInv lam t ∈ Set.Ioo 0 1 := pdPseudoInv_mem_Ioo_of_mem_Ioo hlam ht
  have hcont : ContinuousAt (pdPseudoInv lam) t :=
    (continuousOn_pdPseudoInv lam).continuousAt (Ici_mem_nhds ht.1)
  have hf : HasDerivAt (pdGen lam) (pdGenDeriv lam (pdPseudoInv lam t)) (pdPseudoInv lam t) :=
    hasDerivAt_pdGen lam hx.1
  have hf' : pdGenDeriv lam (pdPseudoInv lam t) ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam hx).ne
  have hfg : ∀ᶠ y in 𝓝 t, pdGen lam (pdPseudoInv lam y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    have hyE : (y : EReal) < pdGenZero lam := by
      rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff]; exact hy.2
    exact pdGen_pdPseudoInv hy.1.le hyE
  exact hf.of_local_left_inverse hcont hf' hfg

/-- Left-hand limit `(pdGenDeriv lam (pdPseudoInv lam t))⁻¹ → 0` as $t \to (1 / (\lambda + 1))^-$
for $-1 < \lambda \le 0$. -/
theorem tendsto_inv_pdGenDeriv_nhdsLT {lam : ℝ} (h1 : -1 < lam) (h2 : lam ≤ 0) :
    Tendsto (fun t : ℝ ↦ (pdGenDeriv lam (pdPseudoInv lam t))⁻¹)
      (𝓝[<] (1 / (lam + 1))) (𝓝 0) := by
  set t₀ : ℝ := 1 / (lam + 1)
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr (by linarith)
  have hx_lim : Tendsto (pdPseudoInv lam) (𝓝[<] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (pdPseudoInv lam) t₀ :=
        (continuousOn_pdPseudoInv lam).continuousAt (Ici_mem_nhds ht₀_pos)
      have htend : Tendsto (pdPseudoInv lam) (𝓝[<] t₀) (𝓝 (pdPseudoInv lam t₀)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [pdPseudoInv_eq_zero_of_ge h1 le_rfl] at htend
    · filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
      exact (pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ht).1
  have hgen_lim : Tendsto (fun x : ℝ ↦ (pdGenDeriv lam x)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    rcases eq_or_lt_of_le h2 with rfl | hlam_neg
    · have hfun : (fun x : ℝ ↦ (pdGenDeriv 0 x)⁻¹) = fun x : ℝ ↦ (Real.log x)⁻¹ := by
        ext x; rw [pdGenDeriv_zero_param]
      rw [hfun]
      exact tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
    · have h0 : lam ≠ 0 := hlam_neg.ne
      have h1' : lam ≠ -1 := by linarith
      have hfun : (fun x : ℝ ↦ (pdGenDeriv lam x)⁻¹) = fun x : ℝ ↦ lam / (x ^ lam - 1) := by
        ext x; rw [pdGenDeriv_of_ne h0 h1', inv_div]
      rw [hfun]
      have hrpow : Tendsto (fun x : ℝ ↦ x ^ lam) (𝓝[>] 0) atTop :=
        tendsto_rpow_neg_nhdsGT_zero hlam_neg
      exact tendsto_const_nhds.div_atTop (hrpow.atTop_add tendsto_const_nhds)
  exact hgen_lim.comp hx_lim

private lemma hasDerivAt_pdPseudoInv_at_phi0 {lam : ℝ} (h1 : -1 < lam) (h2 : lam ≤ 0) :
    HasDerivAt (pdPseudoInv lam) 0 (1 / (lam + 1)) := by
  set t₀ : ℝ := 1 / (lam + 1)
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr (by linarith)
  have ht0_val : pdPseudoInv lam t₀ = 0 := pdPseudoInv_eq_zero_of_ge h1 le_rfl
  rw [hasDerivAt_iff_tendsto_slope, ← Set.Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (tendsto_inv_pdGenDeriv_nhdsLT h1 h2) ε hε
    refine ⟨min δ₀ t₀, lt_min hδ₀_pos ht₀_pos, fun t ht_mem hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    have ht_lt : t < t₀ := mem_Iio.mp ht_mem
    have habs : -(t - t₀) < min δ₀ t₀ := by
      rwa [abs_of_neg (sub_neg.mpr ht_lt)] at hdist
    have ht_pos : 0 < t := by linarith [min_le_right δ₀ t₀]
    have hcont : ContinuousOn (pdPseudoInv lam) (Set.Icc t t₀) :=
      (continuousOn_pdPseudoInv lam).mono fun y hy ↦ ht_pos.le.trans hy.1
    have hderiv : ∀ y ∈ Set.Ioo t t₀,
        HasDerivAt (pdPseudoInv lam) (pdGenDeriv lam (pdPseudoInv lam y))⁻¹ y :=
      fun y hy ↦ hasDerivAt_pdPseudoInv_of_mem_Ioo h1 ⟨ht_pos.trans hy.1, hy.2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope (pdPseudoInv lam)
        (fun y ↦ (pdGenDeriv lam (pdPseudoInv lam y))⁻¹) ht_lt hcont hderiv
    have hslope_eq : slope (pdPseudoInv lam) t₀ t =
        (pdGenDeriv lam (pdPseudoInv lam c))⁻¹ := by
      rw [slope_comm, slope_def_field, hc_eq]
    rw [hslope_eq]
    have hc_dist : dist c t₀ < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
      linarith [hc_mem.1, min_le_left δ₀ t₀]
    exact hδ₀ hc_mem.2 hc_dist
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, pdPseudoInv_eq_zero_of_ge h1 (mem_Ioi.mp ht).le, ht0_val, sub_zero,
      zero_div]

/-- For $-1 < \lambda \le 0$, the pseudoinverse $\phi_\lambda^{[-1]}$ is differentiable everywhere
on $(0, \infty)$, has derivative $0$ at $t = 1 / (\lambda + 1)$, and satisfies
$-(\phi_\lambda^{[-1]})'(t) \ge 0$ for all $t > 0$. -/
theorem lem_derivative_exists {lam : ℝ} (h1 : -1 < lam) (h2 : lam ≤ 0) :
    DifferentiableOn ℝ (pdPseudoInv lam) (Set.Ioi 0) ∧
      deriv (pdPseudoInv lam) (1 / (lam + 1)) = 0 ∧
      ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ -deriv (pdPseudoInv lam) t := by
  set t₀ : ℝ := 1 / (lam + 1)
  have hat : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (pdPseudoInv lam) t := by
    intro t ht
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact (hasDerivAt_pdPseudoInv_of_mem_Ioo h1 ⟨ht, hlt⟩).differentiableAt
    · exact (hasDerivAt_pdPseudoInv_at_phi0 h1 h2).differentiableAt
    · have hzero : pdPseudoInv lam =ᶠ[𝓝 t] fun _ : ℝ ↦ 0 := by
        filter_upwards [eventually_gt_nhds hgt] with y hy
        exact pdPseudoInv_eq_zero_of_ge h1 hy.le
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hzero
  have hd0 : deriv (pdPseudoInv lam) t₀ = 0 := (hasDerivAt_pdPseudoInv_at_phi0 h1 h2).deriv
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ -deriv (pdPseudoInv lam) t := by
    intro t ht
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · rw [(hasDerivAt_pdPseudoInv_of_mem_Ioo h1 ⟨ht, hlt⟩).deriv]
      have hx : pdPseudoInv lam t ∈ Set.Ioo 0 1 := pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ⟨ht, hlt⟩
      have hinv_neg : (pdGenDeriv lam (pdPseudoInv lam t))⁻¹ < 0 :=
        inv_neg''.mpr (pdGenDeriv_neg_of_mem_Ioo lam hx)
      linarith
    · rw [hd0, neg_zero]
    · have hzero : pdPseudoInv lam =ᶠ[𝓝 t] fun _ : ℝ ↦ 0 := by
        filter_upwards [eventually_gt_nhds hgt] with y hy
        exact pdPseudoInv_eq_zero_of_ge h1 hy.le
      rw [hzero.deriv_eq, deriv_const, neg_zero]
  exact ⟨fun t ht ↦ (hat t ht).differentiableWithinAt, hd0, hnonneg⟩

/-! ### 4. Complete Monotonicity for `λ ∈ {-1, -2}` and Existence in All Dimensions -/

private lemma isContinuousCompletelyMonotoneOnIoi_pdPseudoInv_neg_one :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (pdPseudoInv (-1)) := by
  let F : ℕ → ℝ → ℝ := fun M t ↦ Real.treeSeriesPartialSum M (Real.exp (-(t + 1)))
  have hF_cm : ∀ M : ℕ, TauCeti.IsCompletelyMonotoneOnIoi (F M) := by
    intro M
    let c : ℕ → ℝ := fun m ↦ ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * Real.exp (-(m : ℝ))
    have hc_nn : ∀ m : ℕ, 0 ≤ c m := fun m ↦ by positivity
    have hterm_cm : ∀ m ∈ Finset.Icc 1 M,
        TauCeti.IsCompletelyMonotone (fun t : ℝ ↦ c m * Real.exp (-(m : ℝ) * t)) :=
      fun m _ ↦ (TauCeti.isCompletelyMonotone_exp_neg_mul (Nat.cast_nonneg m)).smul (hc_nn m)
    have hsum_cm := TauCeti.IsCompletelyMonotone.sum hterm_cm
    have heq : Set.EqOn (F M)
        (fun t : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, c m * Real.exp (-(m : ℝ) * t)) (Set.Ici 0) := by
      intro t _
      dsimp [F]
      rw [Real.treeSeriesPartialSum_def]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_ne : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      rw [Real.treeSeriesTerm_of_ne_zero hm_ne, ← Real.exp_nat_mul]
      have hexp : Real.exp ((m : ℝ) * -(t + 1)) =
          Real.exp (-(m : ℝ)) * Real.exp (-(m : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      dsimp [c]
      ring
    exact (hsum_cm.congr heq).isCompletelyMonotoneOnIoi
  have hlim : ∀ t : ℝ, 0 < t → Tendsto (fun M : ℕ ↦ F M t) atTop (𝓝 (pdPseudoInv (-1) t)) := by
    intro t ht
    have habs : |Real.exp (-(t + 1))| < Real.exp (-1) := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_exp.mpr (by linarith)
    rw [pdPseudoInv_neg_one ht.le]
    exact Real.tendsto_treeSeriesPartialSum habs
  have hzero : ContinuousWithinAt (pdPseudoInv (-1)) (Set.Ici 0) 0 :=
    continuousOn_pdPseudoInv (-1) 0 (mem_Ici.mpr le_rfl)
  exact TauCeti.isContinuousCompletelyMonotoneOnIoi_of_tendsto (Eventually.of_forall hF_cm)
    hlim hzero

private lemma pdPseudoInv_neg_two_eq {t : ℝ} (ht : 0 ≤ t) :
    pdPseudoInv (-2) t = (t + 1) - Real.sqrt ((t + 1) ^ 2 - 1) := by
  set s : ℝ := (t + 1) - Real.sqrt ((t + 1) ^ 2 - 1)
  have hsq_nn : 0 ≤ (t + 1) ^ 2 - 1 := by nlinarith
  have hsqrt_lt : Real.sqrt ((t + 1) ^ 2 - 1) < t + 1 := by
    have h1 : Real.sqrt ((t + 1) ^ 2 - 1) < Real.sqrt ((t + 1) ^ 2) :=
      Real.sqrt_lt_sqrt hsq_nn (by linarith)
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hs_pos : 0 < s := sub_pos.mpr hsqrt_lt
  have hs_le : s ≤ 1 := by
    have h1 : Real.sqrt (t ^ 2) ≤ Real.sqrt ((t + 1) ^ 2 - 1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq ht] at h1
    linarith
  have h0 : (-2 : ℝ) ≠ 0 := by norm_num
  have h1 : (-2 : ℝ) ≠ -1 := by norm_num
  have hpoly : pdPseudoPoly (-2) t s = 0 := by
    rw [pdPseudoPoly_def, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    have hsq_eq : s ^ 2 - 2 * (t + 1) * s + 1 = 0 := by
      dsimp [s]
      have hsq : Real.sqrt ((t + 1) ^ 2 - 1) ^ 2 = (t + 1) ^ 2 - 1 := Real.sq_sqrt hsq_nn
      linear_combination hsq
    field_simp [hs_pos.ne']
    linarith
  have hltE : (t : EReal) < pdGenZero (-2) := by
    rw [pdGenZero_of_le (by norm_num)]; exact EReal.coe_lt_top t
  have huniq := existsUnique_pdPseudoPoly_eq_zero h0 h1 ht hltE
  exact huniq.unique ⟨pdPseudoInv_mem_Icc ht, pdPseudoPoly_pdPseudoInv_eq_zero h0 h1 ht hltE⟩
    ⟨⟨hs_pos.le, hs_le⟩, hpoly⟩

private lemma isContinuousCompletelyMonotoneOnIoi_pdPseudoInv_neg_two :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (pdPseudoInv (-2)) := by
  let x : ℝ → ℝ := pdPseudoInv (-2)
  have hcont : ContDiffOn ℝ ∞ x (Set.Ioi 0) := by
    have hsqrt : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t + 1) - Real.sqrt ((t + 1) ^ 2 - 1))
        (Set.Ioi 0) := by
      refine ContDiffOn.sub (by fun_prop) (ContDiffOn.sqrt (by fun_prop) fun t ht ↦ ?_)
      have ht_pos : 0 < t := mem_Ioi.mp ht
      nlinarith
    exact hsqrt.congr fun t ht ↦ pdPseudoInv_neg_two_eq (mem_Ioi.mp ht).le
  have hsign : ∀ n : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ (-1) ^ n * iteratedDeriv n x t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht
      match n with
      | 0 =>
        simp only [pow_zero, one_mul, iteratedDeriv_zero]
        have hltE : (t : EReal) < pdGenZero (-2) := by
          rw [pdGenZero_of_le (by norm_num)]; exact EReal.coe_lt_top t
        exact (pdPseudoInv_mem_Ioc ht.le hltE).1.le
      | 1 =>
        simp only [pow_one, iteratedDeriv_one]
        have heq : x =ᶠ[𝓝 t] fun y : ℝ ↦ (y + 1) - Real.sqrt ((y + 1) ^ 2 - 1) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
          exact pdPseudoInv_neg_two_eq (mem_Ioi.mp hy).le
        have hq_pos : 0 < (t + 1) ^ 2 - 1 := by nlinarith
        have hq_deriv : HasDerivAt (fun y : ℝ ↦ (y + 1) ^ 2 - 1) (2 * (t + 1)) t := by
          simpa using (((hasDerivAt_id t).add_const (1 : ℝ)).pow 2).sub_const (1 : ℝ)
        have hsqrt_deriv : HasDerivAt (fun y : ℝ ↦ (y + 1) - Real.sqrt ((y + 1) ^ 2 - 1))
            (1 - (t + 1) / Real.sqrt ((t + 1) ^ 2 - 1)) t := by
          refine (((hasDerivAt_id t).add_const (1 : ℝ)).sub
            (hq_deriv.sqrt hq_pos.ne')).congr_deriv ?_
          have hsq_ne : Real.sqrt ((t + 1) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
          field_simp [hsq_ne]
        rw [(hsqrt_deriv.congr_of_eventuallyEq heq).deriv]
        have hle : (1 : ℝ) ≤ (t + 1) / Real.sqrt ((t + 1) ^ 2 - 1) := by
          rw [one_le_div (Real.sqrt_pos.mpr hq_pos)]
          have h1 : Real.sqrt ((t + 1) ^ 2 - 1) ≤ Real.sqrt ((t + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
          rwa [Real.sqrt_sq (by linarith)] at h1
        linarith
      | m + 2 =>
        set N : ℕ := m + 2
        have hcd : ∀ k : ℕ, ContDiffAt ℝ k x t := fun k ↦
          (hcont.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by exact_mod_cast le_top)
        have hquad : (fun y : ℝ ↦ x y * x y - 2 * ((y + 1) * x y) + 1) =ᶠ[𝓝 t]
            fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
          dsimp [x]
          rw [pdPseudoInv_neg_two_eq (mem_Ioi.mp hy).le]
          have hsq : Real.sqrt ((y + 1) ^ 2 - 1) ^ 2 = (y + 1) ^ 2 - 1 :=
            Real.sq_sqrt (by nlinarith [mem_Ioi.mp hy])
          linear_combination hsq
        have hderiv_zero :
            iteratedDeriv N (fun y : ℝ ↦ x y * x y - 2 * ((y + 1) * x y) + 1) t = 0 := by
          simp [hquad.iteratedDeriv_eq N]
        have hmul1 : iteratedDeriv N (fun y : ℝ ↦ x y * x y) t =
            2 * x t * iteratedDeriv N x t +
              2 * Combinatorics.incompleteBellPoly N 2 (fun i ↦ iteratedDeriv i x t) := by
          rw [iteratedDeriv_fun_mul (hcd N) (hcd N),
            Finset.sum_range_succ, Nat.sub_self, iteratedDeriv_zero,
            Finset.sum_range_succ', iteratedDeriv_zero, Nat.sub_zero,
            Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul,
            incompleteBellPoly_two_eq_sum m (fun i ↦ iteratedDeriv i x t)]
          have hsum_eq : ∑ k ∈ Finset.range (m + 1),
              ((m + 2).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) x t *
                iteratedDeriv (m + 2 - (k + 1)) x t =
              ∑ i ∈ Finset.Icc 1 (m + 1),
                ((m + 2).choose i : ℝ) * iteratedDeriv i x t *
                  iteratedDeriv (m + 2 - i) x t :=
            Finset.sum_nbij (fun k ↦ k + 1)
              (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k,
                Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
              (fun _ _ _ _ h ↦ Nat.succ.inj h)
              (fun j hj ↦ by
                have hj_mem := Finset.mem_Icc.mp hj
                exact ⟨j - 1, Finset.mem_range.mpr (by omega),
                  Nat.sub_add_cancel hj_mem.1⟩)
              fun _ _ ↦ rfl
          rw [show N = m + 2 from rfl, hsum_eq]
          ring
        have hmul2 : iteratedDeriv N (fun y : ℝ ↦ (y + 1) * x y) t =
            (t + 1) * iteratedDeriv N x t + (N : ℝ) * iteratedDeriv (m + 1) x t := by
          have hlin_cd : ContDiffAt ℝ N (fun y : ℝ ↦ y + 1) t := by fun_prop
          rw [iteratedDeriv_fun_mul hlin_cd (hcd N), Finset.sum_range_succ',
            Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
          have h0_val : iteratedDeriv 0 (fun y : ℝ ↦ y + 1) t = t + 1 := by simp
          rw [h0_val]
          have hsum1 : ∑ i ∈ Finset.range N,
              (N.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) (fun y : ℝ ↦ y + 1) t *
                iteratedDeriv (N - (i + 1)) x t =
              (N : ℝ) * iteratedDeriv (m + 1) x t := by
            rw [Finset.sum_eq_single 0]
            · have h1_val : iteratedDeriv 1 (fun y : ℝ ↦ y + 1) t = 1 := by
                rw [iteratedDeriv_one]; simp
              rw [zero_add, Nat.choose_one_right, h1_val, mul_one,
                show N - 1 = m + 1 by omega]
            · intro i _ hi0
              have hi_ge : 2 ≤ i + 1 := by omega
              have hvan : iteratedDeriv (i + 1) (fun y : ℝ ↦ y + 1) t = 0 := by
                obtain ⟨k, hk⟩ : ∃ k, i + 1 = k + 2 := ⟨i - 1, by omega⟩
                rw [hk, iteratedDeriv_succ', iteratedDeriv_succ']
                have hder1 : deriv (fun y : ℝ ↦ y + 1) = fun _ : ℝ ↦ 1 := funext fun y ↦ by simp
                rw [hder1]
                simp
              rw [hvan, mul_zero, zero_mul]
            · intro h0_not
              exact False.elim (h0_not (Finset.mem_range.mpr (by omega)))
          rw [hsum1, add_comm]
        have hsplit : iteratedDeriv N (fun y : ℝ ↦ x y * x y - 2 * ((y + 1) * x y) + 1) t =
            iteratedDeriv N (fun y : ℝ ↦ x y * x y) t -
              2 * iteratedDeriv N (fun y : ℝ ↦ (y + 1) * x y) t := by
          have hsub_cd : ContDiffAt ℝ N (fun y : ℝ ↦ x y * x y - 2 * ((y + 1) * x y)) t :=
            ((hcd N).mul (hcd N)).sub
              (by fun_prop : ContDiffAt ℝ N (fun y : ℝ ↦ 2 * ((y + 1) * x y)) t)
          rw [iteratedDeriv_fun_add hsub_cd contDiffAt_const, iteratedDeriv_const]
          simp [N, iteratedDeriv_fun_sub ((hcd N).mul (hcd N))
              (by fun_prop : ContDiffAt ℝ N (fun y : ℝ ↦ 2 * ((y + 1) * x y)) t),
            iteratedDeriv_const_mul (2 : ℝ)
              (by fun_prop : ContDiffAt ℝ N (fun y : ℝ ↦ (y + 1) * x y) t)]
        rw [hsplit, hmul1, hmul2] at hderiv_zero
        have hbell_nn : 0 ≤ (-1 : ℝ) ^ N *
            Combinatorics.incompleteBellPoly N 2 (fun i ↦ iteratedDeriv i x t) :=
          bellPoly_altSign_nonneg (by decide) (by omega) fun i hi1 hi2 ↦ ih i (by omega) t ht
        have hprev_nn : 0 ≤ (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) x t :=
          ih (m + 1) (by omega) t ht
        have hbal : (t + 1 - x t) * ((-1 : ℝ) ^ N * iteratedDeriv N x t) =
            (-1 : ℝ) ^ N * Combinatorics.incompleteBellPoly N 2 (fun i ↦ iteratedDeriv i x t) +
              (N : ℝ) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) x t) := by
          have hpow : (-1 : ℝ) ^ N = -((-1 : ℝ) ^ (m + 1)) := by
            rw [show N = (m + 1) + 1 from rfl, pow_succ]; ring
          linear_combination -((-1 : ℝ) ^ N) * hderiv_zero / 2 +
            (N : ℝ) * iteratedDeriv (m + 1) x t * hpow
        have hpos_coef : 0 < t + 1 - x t := by
          have hltE : (t : EReal) < pdGenZero (-2) := by
            rw [pdGenZero_of_le (by norm_num)]; exact EReal.coe_lt_top t
          linarith [(pdPseudoInv_mem_Ioc ht.le hltE).2]
        have hrhs_nn : 0 ≤ (-1 : ℝ) ^ N *
            Combinatorics.incompleteBellPoly N 2 (fun i ↦ iteratedDeriv i x t) +
            (N : ℝ) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) x t) :=
          add_nonneg hbell_nn (mul_nonneg (Nat.cast_nonneg N) hprev_nn)
        exact nonneg_of_mul_nonneg_right (hbal ▸ hrhs_nn) hpos_coef
  exact TauCeti.isContinuousCompletelyMonotoneOnIoi_iff.mpr
    ⟨continuousOn_pdPseudoInv (-2), hcont, hsign⟩

/-- Complete monotonicity of the strict power-divergence inverses $\phi_{-1}^{-1}$ and
$\phi_{-2}^{-1}$ on $[0, \infty)$. -/
theorem lem_pd_copulas_completely_monotone :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (pdPseudoInv (-1)) ∧
      TauCeti.IsContinuousCompletelyMonotoneOnIoi (pdPseudoInv (-2)) :=
  ⟨isContinuousCompletelyMonotoneOnIoi_pdPseudoInv_neg_one,
    isContinuousCompletelyMonotoneOnIoi_pdPseudoInv_neg_two⟩

private lemma isMultivariateCopula_pdMultiOp_neg_one (d : ℕ) :
    IsMultivariateCopula d (pdMultiOp (-1) d) := by
  rw [pdMultiOp_eq_strictArchimedeanMultiOp le_rfl d]
  exact isMultivariateCopula_strictArchimedeanMultiOp lem_pd_copulas_completely_monotone.1
    (pdPseudoInv_zero_arg (-1)) (tendsto_pdPseudoInv_atTop (-1)) d

private lemma isMultivariateCopula_pdMultiOp_neg_two (d : ℕ) :
    IsMultivariateCopula d (pdMultiOp (-2) d) := by
  rw [pdMultiOp_eq_strictArchimedeanMultiOp (by norm_num : (-2 : ℝ) ≤ -1) d]
  exact isMultivariateCopula_strictArchimedeanMultiOp lem_pd_copulas_completely_monotone.2
    (pdPseudoInv_zero_arg (-2)) (tendsto_pdPseudoInv_atTop (-2)) d

/-- For every dimension `d`, both `pdMultiOp (-1) d` and `pdMultiOp (-2) d` are valid multivariate
`d`-copulas. -/
theorem thm_completely_monotone_cases (d : ℕ) :
    IsMultivariateCopula d (pdMultiOp (-1) d) ∧ IsMultivariateCopula d (pdMultiOp (-2) d) :=
  ⟨isMultivariateCopula_pdMultiOp_neg_one d, isMultivariateCopula_pdMultiOp_neg_two d⟩

/-- Bundled $d$-dimensional power-divergence copula for $\lambda = -1$. -/
def pdNegOneMultiCopula (d : ℕ) : MultivariateCopula d :=
  MultivariateCopula.ofIsMultivariateCopula (pdMultiOp (-1) d)
    (isMultivariateCopula_pdMultiOp_neg_one d)

/-- Pointwise evaluation of `pdNegOneMultiCopula`. -/
@[simp, grind =]
theorem pdNegOneMultiCopula_apply (d : ℕ) (u : Fin d → unitInterval) :
    pdNegOneMultiCopula d u = pdMultiOp (-1) d u := by
  simp [pdNegOneMultiCopula]

/-- Bundled $d$-dimensional power-divergence copula for $\lambda = -2$. -/
def pdNegTwoMultiCopula (d : ℕ) : MultivariateCopula d :=
  MultivariateCopula.ofIsMultivariateCopula (pdMultiOp (-2) d)
    (isMultivariateCopula_pdMultiOp_neg_two d)

/-- Pointwise evaluation of `pdNegTwoMultiCopula`. -/
@[simp, grind =]
theorem pdNegTwoMultiCopula_apply (d : ℕ) (u : Fin d → unitInterval) :
    pdNegTwoMultiCopula d u = pdMultiOp (-2) d u := by
  simp [pdNegTwoMultiCopula]

end Papers.arxiv_2510_06177
