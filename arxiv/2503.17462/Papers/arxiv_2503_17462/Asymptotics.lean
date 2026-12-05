module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hebert Pérez-Rosés, "Asymptotic Analysis of
   Central Binomiacci Numbers", arXiv:2503.17462 (v1), https://arxiv.org/abs/2503.17462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DarbouxTransfer
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2503_17462.Basic
public import Papers.arxiv_2503_17462.DiagonalGeneratingFunction

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Analysis of Central Binomiacci Numbers

This module formalizes Section 3 of `arXiv:2503.17462v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Algebraic singularities (`HasAlgebraicSingularityOn`, `IsAlgebraicSingularityOn`)**:
   formalizes equation `\label{eq:singularity}`, expressing a function locally near `α` inside
   `ball 0 ρ` as `f₀(s) + g(s) / (1 - s / α) ^ ω` with `f₀`, `g` analytic at `α`, `g(α) ≠ 0`, and
   `ω ∉ -ℕ`.
2. **Darboux multi-singularity transfer (`darboux_algebraic_singularity_transfer`,
   `darboux_algebraic_singularity_transfer_of_hasSum`)**: formalizes Theorem 3.1
   (`\label{th:asymptotic1}`, equation `\label{eq:asymptotic1}`) from
   `Combinatorics.Analytic.darboux_isLittleO_iteratedDeriv_div_factorial`.
3. **Singular expansion of `C(s)` at `s = 1 / 4`**: defines `centralRegPart` and
   `centralSingCoeff`, proves `centralSingCoeff (1 / 4) = 3`, and verifies that `1 / 4` is the
   unique algebraic singularity of `centralGenFun` on `‖s‖ = 1 / 4` with exponent `ω = 1 / 2`.
4. **Central Binomiacci asymptotics (`centralBinomiacci_asymptotic_isLittleO`,
   `centralBinomiacci_isEquivalent`, `tendsto_centralBinomiacci_asymptotic_ratio`)**: proves
   Corollary 3.2,
   `B_{n,n} = 3 * 4^n / √(π * n) + o(4^n / √n)`, and shows that the approximation ratio in Table 3
   converges to `1`.

## Main declarations

- `Papers.arxiv_2503_17462.HasAlgebraicSingularityOn`,
  `Papers.arxiv_2503_17462.IsAlgebraicSingularityOn`: algebraic singularity predicates.
- `Papers.arxiv_2503_17462.darboux_algebraic_singularity_transfer`,
  `Papers.arxiv_2503_17462.darboux_algebraic_singularity_transfer_of_hasSum`: Theorem 3.1.
- `Papers.arxiv_2503_17462.centralRegPart`,
  `Papers.arxiv_2503_17462.centralSingCoeff`,
  `Papers.arxiv_2503_17462.centralSingCoeff_quarter`,
  `Papers.arxiv_2503_17462.centralGenFun_hasAlgebraicSingularity_quarter`: singular expansion
  of `C(s)` at `α = 1 / 4` with `g(1 / 4) = 3` and `ω = 1 / 2`.
- `Papers.arxiv_2503_17462.centralBinomiacci_asymptotic_isLittleO`,
  `Papers.arxiv_2503_17462.centralBinomiacci_isEquivalent`,
  `tendsto_centralBinomiacci_asymptotic_ratio`: Corollary 3.2 and Table 3 ratio convergence.

## Source correspondence

Formalizes Section 3 (`\label{sec:asymptotic}`, equation `\label{eq:singularity}`, Theorem 3.1
`\label{th:asymptotic1}` / `\label{eq:asymptotic1}`, Corollary 3.2 `\label{coro:asymptotics1}`,
and the asymptotic ratio statement accompanying Table 3 `\label{tab:asymptotics1}`,
`Binomiacci1A.tex:345-396`) of `arXiv:2503.17462v1`
(`Binomiacci1A.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_17462

open Asymptotics Filter Topology
open scoped BigOperators Asymptotics

/-! ### Algebraic singularities -/

/-- A function `f : ℂ → ℂ` has an algebraic singularity at `α ≠ 0` on the boundary of `ball 0 ρ`
with regular part `f₀`, singular amplitude `g`, and exponent `ω ∉ -ℕ` if `f₀` and `g` are analytic
at `α`, `g α ≠ 0`, and `f s = f₀ s + g s / (1 - s / α) ^ ω` near `α` inside `ball 0 ρ`. -/
def HasAlgebraicSingularityOn (ρ : ℝ) (f f₀ g : ℂ → ℂ) (α : ℂ) (ω : ℝ) : Prop :=
  α ≠ 0 ∧ AnalyticAt ℂ f₀ α ∧ AnalyticAt ℂ g α ∧ g α ≠ 0 ∧
    (∀ k : ℕ, ω ≠ -(k : ℝ)) ∧
    ∀ᶠ s in 𝓝[Metric.ball (0 : ℂ) ρ] α,
      f s = f₀ s + g s / (1 - s / α) ^ (ω : ℂ)

/-- Unfolding identity for `HasAlgebraicSingularityOn`. -/
theorem hasAlgebraicSingularityOn_def (ρ : ℝ) (f f₀ g : ℂ → ℂ) (α : ℂ) (ω : ℝ) :
    HasAlgebraicSingularityOn ρ f f₀ g α ω =
      (α ≠ 0 ∧ AnalyticAt ℂ f₀ α ∧ AnalyticAt ℂ g α ∧ g α ≠ 0 ∧
        (∀ k : ℕ, ω ≠ -(k : ℝ)) ∧
        ∀ᶠ s in 𝓝[Metric.ball (0 : ℂ) ρ] α,
          f s = f₀ s + g s / (1 - s / α) ^ (ω : ℂ)) := by
  rw [HasAlgebraicSingularityOn]

/-- Characterization of `HasAlgebraicSingularityOn`. -/
@[simp, grind =]
theorem hasAlgebraicSingularityOn_iff {ρ : ℝ} {f f₀ g : ℂ → ℂ} {α : ℂ} {ω : ℝ} :
    HasAlgebraicSingularityOn ρ f f₀ g α ω ↔
      α ≠ 0 ∧ AnalyticAt ℂ f₀ α ∧ AnalyticAt ℂ g α ∧ g α ≠ 0 ∧
        (∀ k : ℕ, ω ≠ -(k : ℝ)) ∧
        ∀ᶠ s in 𝓝[Metric.ball (0 : ℂ) ρ] α,
          f s = f₀ s + g s / (1 - s / α) ^ (ω : ℂ) := by
  rw [HasAlgebraicSingularityOn]

/-- The analytic singular amplitude `g` in an algebraic singularity is nonzero on a full
neighborhood of `α`. -/
theorem HasAlgebraicSingularityOn.eventually_ne_zero {ρ : ℝ} {f f₀ g : ℂ → ℂ} {α : ℂ} {ω : ℝ}
    (h : HasAlgebraicSingularityOn ρ f f₀ g α ω) :
    ∀ᶠ s in 𝓝 α, g s ≠ 0 := by
  rcases hasAlgebraicSingularityOn_iff.mp h with ⟨_, _, hg_an, hg_ne, _, _⟩
  exact hg_an.continuousAt.eventually_ne hg_ne

/-- Predicate stating that `α` is an algebraic singularity of `f` relative to `ball 0 ρ`. -/
def IsAlgebraicSingularityOn (ρ : ℝ) (f : ℂ → ℂ) (α : ℂ) : Prop :=
  ∃ f₀ g ω, HasAlgebraicSingularityOn ρ f f₀ g α ω

/-- Characterization of `IsAlgebraicSingularityOn`. -/
@[simp, grind =]
theorem isAlgebraicSingularityOn_iff {ρ : ℝ} {f : ℂ → ℂ} {α : ℂ} :
    IsAlgebraicSingularityOn ρ f α ↔ ∃ f₀ g ω, HasAlgebraicSingularityOn ρ f f₀ g α ω := by
  rw [IsAlgebraicSingularityOn]

/-! ### Darboux multi-singularity transfer theorem (Theorem 3.1) -/

private lemma hasSum_iteratedDeriv_div_factorial_on_ball {ρ : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hsub : Metric.ball (0 : ℂ) ρ ⊆ U) (hf_diff : DifferentiableOn ℂ f U)
    {s : ℂ} (hs : ‖s‖ < ρ) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : ℂ)) * s ^ n) (f s) := by
  let r : ℝ := (‖s‖ + ρ) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg s]
  have hs_lt_r : ‖s‖ < r := by dsimp only [r]; linarith
  have hr_lt_ρ : r < ρ := by dsimp only [r]; linarith
  let R : NNReal := ⟨r, hr_pos.le⟩
  have hR_pos : 0 < R := by exact_mod_cast hr_pos
  have hcb_sub : Metric.closedBall (0 : ℂ) (R : ℝ) ⊆ U := fun z hz ↦ by
    apply hsub
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz.trans_lt hr_lt_ρ
  have hfps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R :=
    (hf_diff.mono hcb_sub).hasFPowerSeriesOnBall hR_pos
  have hs_eb : s ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    exact hs_lt_r
  have hsum := hfps.hasSum hs_eb
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hfac := HasFPowerSeriesOnBall.factorial_smul (y := s) hfps n
  have hiter : iteratedFDeriv ℂ n f 0 (fun _ : Fin n ↦ s) = iteratedDeriv n f 0 * s ^ n := by
    have hconst : (fun _ : Fin n ↦ s) = fun _ : Fin n ↦ s • (1 : ℂ) := by
      funext _; simp
    rw [hconst, ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      iteratedDeriv_eq_iteratedFDeriv]
    ring
  rw [hiter, nsmul_eq_mul] at hfac
  have hfn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfn_ne
  rw [hfac]
  field_simp [hfn_ne]

/-- Multi-singularity Darboux algebraic transfer (existential generating-sequence form): if `f` is
holomorphic on an open set `U` containing `closedBall 0 ρ \ Set.range α` (`ρ > 0`, `τ > 0`,
`‖α i‖ = ρ` pairwise distinct) and every `α i` is an algebraic singularity of `f` with parameters
`f₀ i, g i, ω i`, then `f` is the generating function on `‖s‖ < ρ` of a sequence `a : ℕ → ℂ`
satisfying
`a n = n⁻¹ * ∑ i, g i (α i) * n ^ ω i / (Γ(ω i) * α i ^ n) + o(ρ ^ (-n) * n ^ (Ω - 1))`,
where `Ω = max_i ω i`. -/
theorem darboux_algebraic_singularity_transfer
    {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 0 < τ)
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall (0 : ℂ) ρ \ Set.range α ⊆ U)
    (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ}
    (hsing : ∀ i, HasAlgebraicSingularityOn ρ f (f₀ i) (g i) (α i) (ω i)) :
    ∃ a : ℕ → ℂ,
      (∀ s : ℂ, ‖s‖ < ρ → HasSum (fun n : ℕ ↦ a n * s ^ n) (f s)) ∧
      ((fun n : ℕ ↦
        a n - (n : ℂ)⁻¹ * ∑ i : Fin τ,
          g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
        =o[atTop]
        (fun n : ℕ ↦ (ρ ^ n)⁻¹ *
          (n : ℝ) ^ (Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω - 1))) := by
  have hball_sub : Metric.ball (0 : ℂ) ρ ⊆ U := fun s hs ↦ by
    apply hU_sub
    refine ⟨Metric.ball_subset_closedBall hs, ?_⟩
    rintro ⟨i, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, hα_norm i] at hs
    exact lt_irrefl ρ hs
  refine ⟨fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ),
    fun s hs ↦ hasSum_iteratedDeriv_div_factorial_on_ball hball_sub hf_diff hs, ?_⟩
  exact Combinatorics.Analytic.darboux_isLittleO_iteratedDeriv_div_factorial hρ hτ hα_inj hα_norm
    hU_open hU_sub hf_diff
    (fun i ↦ (hasAlgebraicSingularityOn_iff.mp (hsing i)).2.2.2.2.1)
    (fun i ↦ (hasAlgebraicSingularityOn_iff.mp (hsing i)).2.1)
    (fun i ↦ (hasAlgebraicSingularityOn_iff.mp (hsing i)).2.2.1)
    (fun i ↦ (hasAlgebraicSingularityOn_iff.mp (hsing i)).2.2.2.2.2)

/-- Multi-singularity Darboux algebraic transfer for a given complex power-series coefficient
sequence `a : ℕ → ℂ` whose generating function sums to `f s` on `‖s‖ < ρ`. -/
theorem darboux_algebraic_singularity_transfer_of_hasSum
    {ρ : ℝ} (hρ : 0 < ρ) {τ : ℕ} (hτ : 0 < τ)
    {α : Fin τ → ℂ} (hα_inj : Function.Injective α) (hα_norm : ∀ i, ‖α i‖ = ρ)
    {f : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : Metric.closedBall (0 : ℂ) ρ \ Set.range α ⊆ U)
    (hf_diff : DifferentiableOn ℂ f U)
    {f₀ g : Fin τ → ℂ → ℂ} {ω : Fin τ → ℝ}
    (hsing : ∀ i, HasAlgebraicSingularityOn ρ f (f₀ i) (g i) (α i) (ω i))
    {a : ℕ → ℂ} (ha : ∀ s : ℂ, ‖s‖ < ρ → HasSum (fun n : ℕ ↦ a n * s ^ n) (f s)) :
    (fun n : ℕ ↦
      a n - (n : ℂ)⁻¹ * ∑ i : Fin τ,
        g i (α i) * (n : ℂ) ^ (ω i : ℂ) / (Complex.Gamma (ω i : ℂ) * α i ^ n))
      =o[atTop]
      (fun n : ℕ ↦ (ρ ^ n)⁻¹ *
        (n : ℝ) ^ (Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ ω - 1)) := by
  have ha_ev : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ a n * s ^ n) (f s) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with s hs
    exact ha s (by simpa [Metric.mem_ball, dist_zero_right] using hs)
  exact Combinatorics.Analytic.darboux_isLittleO_coeff_complex hρ hτ hα_inj hα_norm hU_open hU_sub
    hf_diff
    (fun i ↦ (hasAlgebraicSingularityOn_iff.mp (hsing i)).2.2.2.2.1)
    (fun i ↦ (hasAlgebraicSingularityOn_iff.mp (hsing i)).2.1)
    (fun i ↦ (hasAlgebraicSingularityOn_iff.mp (hsing i)).2.2.1)
    (fun i ↦ (hasAlgebraicSingularityOn_iff.mp (hsing i)).2.2.2.2.2) ha_ev

/-! ### Algebraic singularity of `C(s)` at `s = 1 / 4` -/

/-- Analytic regular part `f₀(s) = (s - 1) / (s^2 + 4s - 1)` in the singular decomposition of
`C(s)` near `s = 1 / 4`. -/
noncomputable def centralRegPart (s : ℂ) : ℂ :=
  (s - 1) / (s ^ 2 + 4 * s - 1)

/-- Unfolding formula for `centralRegPart`. -/
theorem centralRegPart_def :
    centralRegPart = fun s : ℂ ↦ (s - 1) / (s ^ 2 + 4 * s - 1) := by
  funext s
  rw [centralRegPart]

/-- Evaluation formula for `centralRegPart`. -/
@[simp, grind =]
theorem centralRegPart_apply (s : ℂ) :
    centralRegPart s = (s - 1) / (s ^ 2 + 4 * s - 1) := by
  rw [centralRegPart]

/-- Analytic singular amplitude `g(s) = (s - s^2) / (s^2 + 4s - 1)` in the singular decomposition
of `C(s)` near `s = 1 / 4`. -/
noncomputable def centralSingCoeff (s : ℂ) : ℂ :=
  (s - s ^ 2) / (s ^ 2 + 4 * s - 1)

/-- Unfolding formula for `centralSingCoeff`. -/
theorem centralSingCoeff_def :
    centralSingCoeff = fun s : ℂ ↦ (s - s ^ 2) / (s ^ 2 + 4 * s - 1) := by
  funext s
  rw [centralSingCoeff]

/-- Evaluation formula for `centralSingCoeff`. -/
@[simp, grind =]
theorem centralSingCoeff_apply (s : ℂ) :
    centralSingCoeff s = (s - s ^ 2) / (s ^ 2 + 4 * s - 1) := by
  rw [centralSingCoeff]

private lemma quad_at_quarter_ne_zero : ((1 / 4 : ℂ) ^ 2 + 4 * (1 / 4 : ℂ) - 1) ≠ 0 := by
  norm_num

/-- Evaluation `g(1 / 4) = 3` of the singular amplitude at the dominant branch point `α = 1 / 4`. -/
theorem centralSingCoeff_quarter : centralSingCoeff (1 / 4 : ℂ) = 3 := by
  rw [centralSingCoeff_apply]
  norm_num

/-- The regular part `centralRegPart` is analytic at `s = 1 / 4`. -/
theorem analyticAt_centralRegPart_quarter : AnalyticAt ℂ centralRegPart (1 / 4 : ℂ) := by
  rw [centralRegPart_def]
  exact AnalyticAt.div (by fun_prop) (by fun_prop) quad_at_quarter_ne_zero

/-- The singular amplitude `centralSingCoeff` is analytic at `s = 1 / 4`. -/
theorem analyticAt_centralSingCoeff_quarter : AnalyticAt ℂ centralSingCoeff (1 / 4 : ℂ) := by
  rw [centralSingCoeff_def]
  exact AnalyticAt.div (by fun_prop) (by fun_prop) quad_at_quarter_ne_zero

/-- `centralGenFun` has an algebraic singularity at `α = 1 / 4` on `‖s‖ = 1 / 4` with regular part
`centralRegPart`, singular amplitude `centralSingCoeff`, and exponent `ω = 1 / 2`. -/
theorem centralGenFun_hasAlgebraicSingularity_quarter :
    HasAlgebraicSingularityOn (1 / 4) centralGenFun centralRegPart centralSingCoeff
      (1 / 4 : ℂ) (1 / 2) := by
  rw [hasAlgebraicSingularityOn_iff]
  refine ⟨by norm_num, analyticAt_centralRegPart_quarter, analyticAt_centralSingCoeff_quarter,
    by rw [centralSingCoeff_quarter]; norm_num, fun k hk ↦ ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hq_cont : ContinuousAt (fun s : ℂ ↦ s ^ 2 + 4 * s - 1) (1 / 4 : ℂ) := by fun_prop
    have hq_ev : ∀ᶠ s in 𝓝 (1 / 4 : ℂ), s ^ 2 + 4 * s - 1 ≠ 0 :=
      hq_cont.eventually_ne quad_at_quarter_ne_zero
    filter_upwards [nhdsWithin_le_nhds hq_ev, self_mem_nhdsWithin] with s hquad hball
    rw [Metric.mem_ball, dist_zero_right] at hball
    have h4s : 1 - 4 * s ≠ 0 := by
      intro h0
      have hs : s = 1 / 4 := by linear_combination -(1 / 4 : ℂ) * h0
      rw [hs] at hball
      norm_num at hball
    rw [centralRegPart_apply, centralSingCoeff_apply]
    exact centralGenFun_eq_singularity_decomp h4s hquad

/-- `1 / 4` is an algebraic singularity of `centralGenFun` on `‖s‖ = 1 / 4`. -/
theorem centralGenFun_isAlgebraicSingularity_quarter :
    IsAlgebraicSingularityOn (1 / 4) centralGenFun (1 / 4 : ℂ) :=
  ⟨centralRegPart, centralSingCoeff, 1 / 2, centralGenFun_hasAlgebraicSingularity_quarter⟩

/-! ### Central Binomiacci asymptotics (Corollary 3.2) -/

private lemma lead_term_eval {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ)⁻¹ *
        (centralSingCoeff (1 / 4 : ℂ) * (n : ℂ) ^ ((1 / 2 : ℝ) : ℂ) /
          (Complex.Gamma ((1 / 2 : ℝ) : ℂ) * (1 / 4 : ℂ) ^ n)) =
      ((3 * (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqn_ne : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqn_pos.ne'
  have hsqpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqpi_pos.ne'
  have hgamma : Complex.Gamma ((1 / 2 : ℝ) : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  have hcpow : (n : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, Real.sqrt_eq_rpow]
  have hsq_eq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn_pos.le, Complex.ofReal_natCast]
  have hpow4 : ((1 / 4 : ℂ) ^ n)⁻¹ = (4 : ℂ) ^ n := by
    rw [one_div, inv_pow, inv_inv]
  rw [centralSingCoeff_quarter, hgamma, hcpow, Real.sqrt_mul Real.pi_pos.le]
  push_cast
  have hmul_div :
      (n : ℂ)⁻¹ *
          (3 * (Real.sqrt (n : ℝ) : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 / 4 : ℂ) ^ n)) =
        3 * ((1 / 4 : ℂ) ^ n)⁻¹ *
          ((Real.sqrt (n : ℝ) : ℂ) / ((n : ℂ) * (Real.sqrt Real.pi : ℂ))) := by
    ring
  rw [hmul_div, hpow4, ← hsq_eq]
  field_simp [hsqn_ne, hsqpi_ne]

/-- Asymptotic expansion of the central Binomiacci numbers:
`B_{n,n} = 3 * 4^n / √(π * n) + o(4^n / √n)` as `n → ∞`. -/
theorem centralBinomiacci_asymptotic_isLittleO :
    (fun n : ℕ ↦ (binomiacci n n : ℝ) - 3 * (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)))
      =o[atTop] (fun n : ℕ ↦ (4 : ℝ) ^ n / Real.sqrt (n : ℝ)) := by
  let α : Fin 1 → ℂ := fun _ ↦ (1 / 4 : ℂ)
  have hα_inj : Function.Injective α := fun i j _ ↦ Subsingleton.elim i j
  have hα_norm : ∀ i, ‖α i‖ = 1 / 4 := fun _ ↦ by
    dsimp only [α]
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hU_sub : Metric.closedBall (0 : ℂ) (1 / 4) \ Set.range α ⊆ centralAnalyticDomain := by
    simpa [α, Set.range_const] using closedBall_quarter_diff_subset_centralAnalyticDomain
  have htr := darboux_algebraic_singularity_transfer_of_hasSum
    (ρ := 1 / 4) (by norm_num) (τ := 1) zero_lt_one hα_inj hα_norm
    isOpen_centralAnalyticDomain hU_sub differentiableOn_centralGenFun
    (f₀ := fun _ ↦ centralRegPart) (g := fun _ ↦ centralSingCoeff) (ω := fun _ ↦ 1 / 2)
    (fun _ ↦ centralGenFun_hasAlgebraicSingularity_quarter)
    (a := fun n ↦ (binomiacci n n : ℂ)) (fun _ hs ↦ hasSum_centralBinomiacci hs)
  have hsup : Finset.univ.sup' ⟨⟨0, zero_lt_one⟩, Finset.mem_univ _⟩ (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) =
      1 / 2 := by
    simp [Finset.univ_unique]
  rw [hsup] at htr
  rw [Asymptotics.isLittleO_iff] at htr ⊢
  intro ε hε
  filter_upwards [htr hε, eventually_ge_atTop 1] with n hn hge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge1
  have hsum_eq :
      (n : ℂ)⁻¹ * ∑ i : Fin 1,
        centralSingCoeff (α i) * (n : ℂ) ^ ((1 / 2 : ℝ) : ℂ) /
          (Complex.Gamma ((1 / 2 : ℝ) : ℂ) * α i ^ n) =
        ((3 * (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) : ℝ) : ℂ) := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, α]
    exact lead_term_eval hge1
  have hrhs_eq :
      ((1 / 4 : ℝ) ^ n)⁻¹ * (n : ℝ) ^ ((1 / 2 : ℝ) - 1) = (4 : ℝ) ^ n / Real.sqrt (n : ℝ) := by
    rw [one_div, inv_pow, inv_inv, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hsum_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, hrhs_eq] at hn
  exact hn

/-- Asymptotic equivalence `B_{n,n} ~ 3 * 4^n / √(π * n)` as `n → ∞`. -/
theorem centralBinomiacci_isEquivalent :
    (fun n : ℕ ↦ (binomiacci n n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ 3 * (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) := by
  refine centralBinomiacci_asymptotic_isLittleO.trans_isBigO
    (Asymptotics.IsBigO.of_bound (Real.sqrt Real.pi / 3) ?_)
  filter_upwards [eventually_ge_atTop 1] with n hge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hge1
  have hsqpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.sqrt_mul Real.pi_pos.le]
  have heq : (4 : ℝ) ^ n / Real.sqrt (n : ℝ) =
      Real.sqrt Real.pi / 3 * (3 * (4 : ℝ) ^ n / (Real.sqrt Real.pi * Real.sqrt (n : ℝ))) := by
    field_simp [hsqpi_pos.ne', hsqn_pos.ne']
  exact heq.le

/-- Limiting ratio of the asymptotic approximation to `B_{n,n}`:
`(3 * 4^n / √(π * n)) / B_{n,n} → 1` as `n → ∞`. -/
theorem tendsto_centralBinomiacci_asymptotic_ratio :
    Tendsto
      (fun n : ℕ ↦ (3 * (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) / (binomiacci n n : ℝ))
      atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop, (binomiacci n n : ℝ) ≠ 0 :=
    Eventually.of_forall fun n ↦ Nat.cast_ne_zero.mpr (binomiacci_pos n n).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hev).mp centralBinomiacci_isEquivalent.symm

end Papers.arxiv_2503_17462
