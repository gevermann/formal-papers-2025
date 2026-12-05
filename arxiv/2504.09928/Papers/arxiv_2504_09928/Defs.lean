module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "On the
   difference of the two initial logarithmic coefficients for Bazilevic class of univalent
   functions", arXiv:2504.09928, https://arxiv.org/abs/2504.09928v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.Prestarlike.Basic
import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# The Bazilevic Class and Its Caratheodory / Schwarz Reduction

Formalizes the Bazilevic-type subclass `IsBazilevic α` on the open unit disc
`Metric.ball (0 : ℂ) 1`, the canonical holomorphic branch `bazilevicLog f` of
`log (dslope f 0)` normalized by `L 0 = 0`, the Caratheodory transform
`bazilevicTransform α f`, and the Cayley-Schwarz map `bazilevicSchwarz α f`, together with
their second-order Taylor expansions at `0` and the resulting bounds on `a₂` and
`a₃ - ((α + 3) / (2 * (α + 2))) * a₂ ^ 2`, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_09928.IsBazilevic`: membership in the Bazilevic class for parameter `α`.
- `Papers.arxiv_2504_09928.isBazilevic_one_iff_isNoshiroWarschawski`: equivalence with the
  Noshiro-Warschawski class when `α = 1`.
- `Papers.arxiv_2504_09928.bazilevicLog`: canonical holomorphic branch of `log (dslope f 0)`
  with `L 0 = 0`.
- `Papers.arxiv_2504_09928.bazilevicTransform`, `Papers.arxiv_2504_09928.bazilevicSchwarz`:
  Caratheodory and Schwarz reductions of `IsBazilevic α`.
- `Papers.arxiv_2504_09928.IsBazilevic.norm_coeff_two_le`,
  `Papers.arxiv_2504_09928.IsBazilevic.norm_a3_sub_coeff_a2_sq_le`: sharp second- and
  third-coefficient estimates from the Schwarz lemma.

## Source correspondence

Anchored to `arXiv:2504.09928v1` (`main.tex`):
- Lines 106–112: Bazilevic subclass $\mathcal{B}_1(\alpha)$ (`IsBazilevic`, `bazilevicLog`,
  `bazilevicTransform`, `isBazilevic_one_iff_isNoshiroWarschawski`).
- Lines 128–148: Cayley-Schwarz map `bazilevicSchwarz` and sharp initial
  coefficient bounds `IsBazilevic.norm_coeff_two_le`, `IsBazilevic.norm_a3_sub_coeff_a2_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09928

open Complex Metric Set Filter Topology

/-! ### Helper lemma for normalized holomorphic logarithms on the unit disc -/

private lemma exists_holomorphic_log_ball_zero {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1)
    (hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = g z := by
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) := Metric.contractibleSpace_ball one_pos
    exact SimplyConnectedSpace.ofContractible _
  have hg0_img : (0 : ℂ) ∉ g '' Metric.ball 0 1 := by
    rintro ⟨z, hz, hgz⟩
    exact hg_ne z hz hgz
  obtain ⟨L₀, hL₀_diff, hL₀_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball hg_diff hg0_img
  refine ⟨fun z ↦ L₀ z - L₀ 0, hL₀_diff.sub (differentiableOn_const _), sub_self _,
    fun z hz ↦ ?_⟩
  have hL₀_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L₀ w) = g w := fun w hw ↦ hL₀_exp hw
  rw [Complex.exp_sub, hL₀_eq z hz, hL₀_eq 0 (mem_ball_self one_pos), hg0, div_one]

/-! ### The Bazilevic class -/

section BazilevicClass

/-- A function `f : ℂ → ℂ` belongs to the Bazilevic class of parameter `α : ℝ` on the open unit
disc if `IsNormalizedAnalytic f` and there exists a holomorphic branch `L` of `log (dslope f 0)`
with `L 0 = 0` such that `(exp (((α - 1 : ℝ) : ℂ) * L z) * deriv f z).re > 0` on
`Metric.ball (0 : ℂ) 1`. -/
def IsBazilevic (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = dslope f 0 z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (Complex.exp (((α - 1 : ℝ) : ℂ) * L z) * deriv f z).re

/-- Definitional characterization of `IsBazilevic`. -/
theorem isBazilevic_def {α : ℝ} {f : ℂ → ℂ} :
    IsBazilevic α f ↔
      IsNormalizedAnalytic f ∧
        ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = dslope f 0 z) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            0 < (Complex.exp (((α - 1 : ℝ) : ℂ) * L z) * deriv f z).re := Iff.rfl

/-- Characterization of `IsBazilevic`. -/
@[simp, grind =]
theorem isBazilevic_iff {α : ℝ} {f : ℂ → ℂ} :
    IsBazilevic α f ↔
      IsNormalizedAnalytic f ∧
        ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = dslope f 0 z) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            0 < (Complex.exp (((α - 1 : ℝ) : ℂ) * L z) * deriv f z).re := Iff.rfl

/-- Every function in `IsBazilevic α` belongs to `IsNormalizedAnalytic`. -/
theorem IsBazilevic.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    IsNormalizedAnalytic f := hf.1

/-- The normalized difference quotient `dslope f 0` of a function in `IsBazilevic α` never
vanishes on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevic.dslope_ne_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  obtain ⟨_, L, _, _, hexp, _⟩ := hf
  rw [← hexp z hz]
  exact Complex.exp_ne_zero (L z)

/-- Membership in `IsBazilevic α` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevic.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsBazilevic α f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsBazilevic α f₂ := by
  obtain ⟨hf₁, L, hL_diff, hL0, hL_exp, hre⟩ := hf
  have hf₂ : IsNormalizedAnalytic f₂ := hf₁.congr heq
  refine ⟨hf₂, L, hL_diff, hL0, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hd : dslope f₁ 0 z = dslope f₂ 0 z := by
      by_cases hz0 : z = 0
      · subst hz0
        rw [hf₁.dslope_zero, hf₂.dslope_zero]
      · rw [hf₁.dslope_eq_div hz0, hf₂.dslope_eq_div hz0, heq hz]
    rw [← hd, hL_exp z hz]
  · have hder : deriv f₁ z = deriv f₂ z :=
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
    rw [← hder]
    exact hre z hz

/-- The identity map belongs to `IsBazilevic α` for every `α : ℝ`. -/
theorem isBazilevic_id (α : ℝ) : IsBazilevic α id := by
  refine ⟨isNormalizedAnalytic_id, fun _ ↦ 0, differentiableOn_const 0, rfl,
    fun z _ ↦ ?_, fun z _ ↦ ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0
      simp
    · simp [isNormalizedAnalytic_id.dslope_eq_div hz0, div_self hz0]
  · simp

/-- No constant function belongs to `IsBazilevic α`. -/
theorem not_isBazilevic_const (α : ℝ) (c : ℂ) : ¬ IsBazilevic α (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Negative witness: `z ↦ 1 + z ^ 2` does not belong to `IsBazilevic α`. -/
theorem not_isBazilevic_one_add_sq (α : ℝ) : ¬ IsBazilevic α (fun z : ℂ ↦ 1 + z ^ 2) :=
  fun hf ↦ by simpa using hf.isNormalizedAnalytic.map_zero

/-- Negative witness: `z ↦ z + 2 * z ^ 2` is normalized analytic but not in `IsBazilevic α`. -/
theorem not_isBazilevic_add_two_mul_sq (α : ℝ) :
    ¬ IsBazilevic α (fun z : ℂ ↦ z + 2 * z ^ 2) := fun hf ↦ by
  have hne := hf.dslope_ne_zero (z := (-1 / 2 : ℂ)) (by rw [mem_ball_zero_iff]; norm_num)
  rw [dslope_of_ne _ (by norm_num), slope_def_field] at hne
  exact hne (by ring)

/-- For `α = 1`, `IsBazilevic 1 f` holds if and only if `IsNoshiroWarschawski f`. -/
theorem isBazilevic_one_iff_isNoshiroWarschawski {f : ℂ → ℂ} :
    IsBazilevic 1 f ↔ IsNoshiroWarschawski f := by
  constructor
  · rintro ⟨hfA, L, _, _, _, hre⟩
    refine isNoshiroWarschawski_iff_deriv_re_pos.mpr ⟨hfA, fun z hz ↦ ?_⟩
    simpa using hre z hz
  · intro hfNW
    have hfA := (isNoshiroWarschawski_iff.mp hfNW).1
    have hcar := hfNW.isNormalizedCaratheodory_dslope
    obtain ⟨L, hL_diff, hL0, hL_exp⟩ := exists_holomorphic_log_ball_zero
      hfA.differentiableOn_dslope hfA.dslope_zero (fun _ hz ↦ hcar.ne_zero hz)
    refine ⟨hfA, L, hL_diff, hL0, hL_exp, fun z hz ↦ ?_⟩
    simpa using (isNoshiroWarschawski_iff_deriv_re_pos.mp hfNW).2 z hz

end BazilevicClass

/-! ### Canonical holomorphic logarithm of `dslope f 0` -/

section BazilevicLog

/-- Canonical holomorphic branch of `log (dslope f 0)` on `Metric.ball (0 : ℂ) 1` vanishing at `0`
(defaulting to `0` when no such branch exists). -/
noncomputable def bazilevicLog (f : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical exact
    if h : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L w) = dslope f 0 w
    then Classical.choose h z else 0

/-- Definitional formula for `bazilevicLog f`. -/
theorem bazilevicLog_def (f : ℂ → ℂ) :
    bazilevicLog f = fun z ↦
      @dite _ (∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L w) = dslope f 0 w)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h z) (fun _ ↦ 0) := by
  classical rfl

/-- Uniqueness of the normalized holomorphic branch: any `L` satisfying the specification on
`Metric.ball (0 : ℂ) 1` agrees with `bazilevicLog f` on `Metric.ball (0 : ℂ) 1`. -/
theorem bazilevicLog_eq_of_spec {f L : ℂ → ℂ}
    (hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1)) (hL0 : L 0 = 0)
    (hL_exp : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L w) = dslope f 0 w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicLog f z = L z := by
  classical
  have hex : ∃ M : ℂ → ℂ, DifferentiableOn ℂ M (Metric.ball 0 1) ∧ M 0 = 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (M w) = dslope f 0 w :=
    ⟨L, hL_diff, hL0, hL_exp⟩
  obtain ⟨hM_diff, hM0, hM_exp⟩ := Classical.choose_spec hex
  have heq : bazilevicLog f z = Classical.choose hex z := by
    simp only [bazilevicLog, hex, ↓reduceDIte]
  rw [heq]
  exact TauCeti.eqOn_of_eqOn_exp_comp isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    hM_diff hL_diff (fun w hw ↦ hM_exp w hw) (fun w hw ↦ hL_exp w hw)
    (mem_ball_self one_pos) (hM0.trans hL0.symm) hz

/-- For `hf : IsBazilevic α f`, `bazilevicLog f` is holomorphic on `Metric.ball (0 : ℂ) 1`,
vanishes at `0`, and satisfies `Complex.exp (bazilevicLog f z) = dslope f 0 z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsBazilevic.bazilevicLog_spec {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    DifferentiableOn ℂ (bazilevicLog f) (Metric.ball 0 1) ∧ bazilevicLog f 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (bazilevicLog f z) = dslope f 0 z := by
  classical
  obtain ⟨_, L, hL_diff, hL0, hL_exp, _⟩ := hf
  have hex : ∃ M : ℂ → ℂ, DifferentiableOn ℂ M (Metric.ball 0 1) ∧ M 0 = 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (M w) = dslope f 0 w :=
    ⟨L, hL_diff, hL0, hL_exp⟩
  have hfun : bazilevicLog f = Classical.choose hex := by
    funext z
    simp only [bazilevicLog, hex, ↓reduceDIte]
  rw [hfun]
  exact Classical.choose_spec hex

private lemma deriv_on_ball {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasDerivAt F (deriv F z) z :=
  (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

private lemma dslope_derivs_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    deriv (dslope f 0) 0 = iteratedDeriv 2 f 0 / 2 ∧
      deriv (deriv (dslope f 0)) 0 = iteratedDeriv 3 f 0 / 3 := by
  let q : ℂ → ℂ := dslope f 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq : DifferentiableOn ℂ q (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hq1 : DifferentiableOn ℂ (deriv q) (Metric.ball 0 1) := hq.deriv isOpen_ball
  have hq2 : DifferentiableOn ℂ (deriv (deriv q)) (Metric.ball 0 1) := hq1.deriv isOpen_ball
  have hf_eq : f = fun z ↦ z * q z := funext hf.eq_mul_dslope
  have hd1 : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z + z * deriv q z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h := (hasDerivAt_id' z).fun_mul (deriv_on_ball hq z hz)
    rw [← hf_eq] at h
    simpa using h.deriv
  have hd2 : deriv (deriv f) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * deriv q z + z * deriv (deriv q) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1.eventuallyEq_nhds] with z hz hev
    linear_combination hev.deriv_eq.trans
      ((deriv_on_ball hq z hz).fun_add
        ((hasDerivAt_id' z).fun_mul (deriv_on_ball hq1 z hz))).deriv
  have hq'0 : deriv q 0 = iteratedDeriv 2 f 0 / 2 := by
    have h := hd2.self_of_nhds
    simp only [zero_mul, add_zero] at h
    rw [iteratedDeriv_succ, iteratedDeriv_one, h]
    ring
  have hq''0 : deriv (deriv q) 0 = iteratedDeriv 3 f 0 / 3 := by
    have hEq := hd2.deriv_eq.trans
      (((deriv_on_ball hq1 0 h0).const_mul 2).fun_add
        ((hasDerivAt_id' (0 : ℂ)).fun_mul (deriv_on_ball hq2 0 h0))).deriv
    simp only [one_mul, zero_mul, add_zero] at hEq
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    linear_combination -hEq / 3
  exact ⟨hq'0, hq''0⟩

private lemma bazilevicLog_derivs_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    deriv (bazilevicLog f) 0 = iteratedDeriv 2 f 0 / 2 ∧
      deriv (deriv (bazilevicLog f)) 0 =
        2 * (iteratedDeriv 3 f 0 / 6) - (iteratedDeriv 2 f 0 / 2) ^ 2 := by
  let L : ℂ → ℂ := bazilevicLog f
  let q : ℂ → ℂ := dslope f 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfA := hf.isNormalizedAnalytic
  obtain ⟨hL_diff, _, hL_exp⟩ := hf.bazilevicLog_spec
  have hL1 : DifferentiableOn ℂ (deriv L) (Metric.ball 0 1) := hL_diff.deriv isOpen_ball
  have hq : DifferentiableOn ℂ q (Metric.ball 0 1) := hfA.differentiableOn_dslope
  have hq1 : DifferentiableOn ℂ (deriv q) (Metric.ball 0 1) := hq.deriv isOpen_ball
  have hq0 : q 0 = 1 := hfA.dslope_zero
  obtain ⟨hq'0, hq''0⟩ := dslope_derivs_zero hfA
  have hexp_deriv : (fun z ↦ q z * deriv L z) =ᶠ[𝓝 (0 : ℂ)] deriv q := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1 : HasDerivAt (Complex.exp ∘ L) (Complex.exp (L z) * deriv L z) z :=
      (Complex.hasDerivAt_exp (L z)).comp z (deriv_on_ball hL_diff z hz)
    have hev : (Complex.exp ∘ L) =ᶠ[𝓝 z] q :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hL_exp w hw
    have h2 := h1.congr_of_eventuallyEq hev.symm
    have h3 := h2.unique (deriv_on_ball hq z hz)
    rwa [hL_exp z hz] at h3
  have hL'0 : deriv L 0 = iteratedDeriv 2 f 0 / 2 := by
    have h := hexp_deriv.self_of_nhds
    dsimp only at h
    rw [hq0, one_mul, hq'0] at h
    exact h
  have hL''0 : deriv (deriv L) 0 =
      2 * (iteratedDeriv 3 f 0 / 6) - (iteratedDeriv 2 f 0 / 2) ^ 2 := by
    have h := hexp_deriv.deriv_eq
    have hdL : HasDerivAt (fun z ↦ q z * deriv L z)
        (deriv q 0 * deriv L 0 + q 0 * deriv (deriv L) 0) 0 := by
      simpa using (deriv_on_ball hq 0 h0).fun_mul (deriv_on_ball hL1 0 h0)
    rw [hdL.deriv] at h
    rw [hq0, hq'0, hq''0, hL'0] at h
    linear_combination h
  exact ⟨hL'0, hL''0⟩

/-- First derivative at `0` of `bazilevicLog f`: equals `a₂ = iteratedDeriv 2 f 0 / 2`. -/
theorem IsBazilevic.deriv_bazilevicLog_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    deriv (bazilevicLog f) 0 = iteratedDeriv 2 f 0 / 2 :=
  (bazilevicLog_derivs_zero hf).1

/-- Second Taylor coefficient at `0` of `bazilevicLog f`: equals `a₃ - a₂ ^ 2 / 2`. -/
theorem IsBazilevic.iteratedDeriv_two_bazilevicLog_zero_div_two {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBazilevic α f) :
    iteratedDeriv 2 (bazilevicLog f) 0 / 2 =
      iteratedDeriv 3 f 0 / 6 - (iteratedDeriv 2 f 0 / 2) ^ 2 / 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (bazilevicLog_derivs_zero hf).2]
  ring

end BazilevicLog

/-! ### The Bazilevic-to-Caratheodory transform -/

section BazilevicTransform

/-- The Caratheodory transform `F(f, α; z) = exp ((α - 1) * bazilevicLog f z) * deriv f z`. -/
noncomputable def bazilevicTransform (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (((α - 1 : ℝ) : ℂ) * bazilevicLog f z) * deriv f z

/-- Definitional formula for `bazilevicTransform α f` as a function `ℂ → ℂ`. -/
theorem bazilevicTransform_def (α : ℝ) (f : ℂ → ℂ) :
    bazilevicTransform α f =
      fun z ↦ Complex.exp (((α - 1 : ℝ) : ℂ) * bazilevicLog f z) * deriv f z := by
  funext z
  rw [bazilevicTransform]

/-- Pointwise evaluation formula for `bazilevicTransform`. -/
@[simp, grind =]
theorem bazilevicTransform_apply (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    bazilevicTransform α f z =
      Complex.exp (((α - 1 : ℝ) : ℂ) * bazilevicLog f z) * deriv f z := by
  rw [bazilevicTransform]

/-- Evaluation of `bazilevicTransform α f` using any normalized holomorphic branch `L` of
`log (dslope f 0)` on `Metric.ball (0 : ℂ) 1`. -/
theorem bazilevicTransform_eq_of_log (α : ℝ) {f L : ℂ → ℂ}
    (hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1)) (hL0 : L 0 = 0)
    (hL_exp : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L w) = dslope f 0 w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicTransform α f z = Complex.exp (((α - 1 : ℝ) : ℂ) * L z) * deriv f z := by
  rw [bazilevicTransform_apply, bazilevicLog_eq_of_spec hL_diff hL0 hL_exp hz]

/-- For `hf : IsBazilevic α f`, `bazilevicTransform α f` belongs to `IsNormalizedCaratheodory`. -/
theorem IsBazilevic.isNormalizedCaratheodory_bazilevicTransform {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBazilevic α f) : IsNormalizedCaratheodory (bazilevicTransform α f) := by
  obtain ⟨hL_diff, hL0, _⟩ := hf.bazilevicLog_spec
  obtain ⟨hfA, L, hLd, hL0', hLexp, hre⟩ := hf
  have hdiff : DifferentiableOn ℂ (bazilevicTransform α f) (Metric.ball 0 1) := by
    rw [bazilevicTransform_def]
    exact (((differentiableOn_const _).mul hL_diff).cexp).mul
      (hfA.differentiableOn.deriv isOpen_ball)
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨hdiff, fun z hz ↦ ?_⟩, ?_⟩
  · rw [bazilevicTransform_eq_of_log α hLd hL0' hLexp hz]
    exact (hre z hz).le
  · simp [hL0, hfA.deriv_zero]

/-- Characterization of `IsBazilevic α f` in terms of `IsNormalizedCaratheodory`: `f` belongs to
`IsBazilevic α` if and only if `IsNormalizedAnalytic f`, `dslope f 0` is zero-free on
`Metric.ball (0 : ℂ) 1`, and `bazilevicTransform α f` is normalized Caratheodory. -/
theorem isBazilevic_iff_isNormalizedCaratheodory {α : ℝ} {f : ℂ → ℂ} :
    IsBazilevic α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        IsNormalizedCaratheodory (bazilevicTransform α f) := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.dslope_ne_zero hz,
    hf.isNormalizedCaratheodory_bazilevicTransform⟩, fun ⟨hfA, hne, hcar⟩ ↦ ?_⟩
  obtain ⟨L, hL_diff, hL0, hL_exp⟩ := exists_holomorphic_log_ball_zero
    hfA.differentiableOn_dslope hfA.dslope_zero hne
  refine ⟨hfA, L, hL_diff, hL0, hL_exp, fun z hz ↦ ?_⟩
  rw [← bazilevicTransform_eq_of_log α hL_diff hL0 hL_exp hz]
  exact hcar.re_pos hz

private lemma bazilevicTransform_derivs_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    deriv (bazilevicTransform α f) 0 = (α + 1 : ℂ) * (iteratedDeriv 2 f 0 / 2) ∧
      deriv (deriv (bazilevicTransform α f)) 0 =
        2 * ((α + 2 : ℂ) * (iteratedDeriv 3 f 0 / 6) +
          (((α - 1) * (α + 2) / 2 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2) := by
  let L : ℂ → ℂ := bazilevicLog f
  let c : ℂ := ((α - 1 : ℝ) : ℂ)
  let E : ℂ → ℂ := fun z ↦ Complex.exp (c * L z)
  let F : ℂ → ℂ := bazilevicTransform α f
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfA := hf.isNormalizedAnalytic
  obtain ⟨hL_diff, hL0, _⟩ := hf.bazilevicLog_spec
  have hL1 : DifferentiableOn ℂ (deriv L) (Metric.ball 0 1) := hL_diff.deriv isOpen_ball
  obtain ⟨hL'0, hL''0⟩ := bazilevicLog_derivs_zero hf
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 1) :=
    ((differentiableOn_const c).mul hL_diff).cexp
  have hE1 : DifferentiableOn ℂ (deriv E) (Metric.ball 0 1) := hE_diff.deriv isOpen_ball
  have hE0 : E 0 = 1 := by simp [E, L, hL0]
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hfA.differentiableOn.deriv isOpen_ball
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hf1.deriv isOpen_ball
  have hf3 : DifferentiableOn ℂ (deriv (deriv (deriv f))) (Metric.ball 0 1) :=
    hf2.deriv isOpen_ball
  have hE_deriv : deriv E =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c * (E z * deriv L z) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h := (Complex.hasDerivAt_exp (c * L z)).comp z ((deriv_on_ball hL_diff z hz).const_mul c)
    change HasDerivAt E (E z * (c * deriv L z)) z at h
    rw [h.deriv]
    ring
  have hE'0 : deriv E 0 = c * (iteratedDeriv 2 f 0 / 2) := by
    have h := hE_deriv.self_of_nhds
    dsimp only at h
    rw [hE0, one_mul, hL'0] at h
    exact h
  have hE''0 : deriv (deriv E) 0 = c * (c * (iteratedDeriv 2 f 0 / 2) ^ 2 +
      (2 * (iteratedDeriv 3 f 0 / 6) - (iteratedDeriv 2 f 0 / 2) ^ 2)) := by
    have h := hE_deriv.deriv_eq
    have hd := (((deriv_on_ball hE_diff 0 h0).fun_mul (deriv_on_ball hL1 0 h0)).const_mul c).deriv
    rw [hd, hE0, hE'0, hL'0, hL''0] at h
    linear_combination h
  have hF_eq : F = fun z ↦ E z * deriv f z := bazilevicTransform_def α f
  have hF_deriv : deriv F =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv E z * deriv f z + E z * deriv (deriv f) z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h := (deriv_on_ball hE_diff z hz).fun_mul (deriv_on_ball hf1 z hz)
    rw [← hF_eq] at h
    exact h.deriv
  have hf''0 : deriv (deriv f) 0 = 2 * (iteratedDeriv 2 f 0 / 2) := by
    have h : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h]
    ring
  have hf'''0 : deriv (deriv (deriv f)) 0 = 6 * (iteratedDeriv 3 f 0 / 6) := by
    have h : iteratedDeriv 3 f 0 = deriv (deriv (deriv f)) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h]
    ring
  refine ⟨?_, ?_⟩
  · have h := hF_deriv.self_of_nhds
    dsimp only at h
    rw [h, hE'0, hfA.deriv_zero, hE0, hf''0]
    dsimp only [c]
    push_cast
    ring
  · have h := hF_deriv.deriv_eq
    have hd1 := (deriv_on_ball hE1 0 h0).fun_mul (deriv_on_ball hf1 0 h0)
    have hd2 := (deriv_on_ball hE_diff 0 h0).fun_mul (deriv_on_ball hf2 0 h0)
    rw [(hd1.fun_add hd2).deriv] at h
    rw [h, hE0, hE'0, hE''0, hfA.deriv_zero, hf''0, hf'''0]
    dsimp only [c]
    push_cast
    ring

/-- First derivative at `0` of `bazilevicTransform α f`: equals `(α + 1) * a₂`. -/
theorem IsBazilevic.deriv_bazilevicTransform_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    deriv (bazilevicTransform α f) 0 = (α + 1 : ℂ) * (iteratedDeriv 2 f 0 / 2) :=
  (bazilevicTransform_derivs_zero hf).1

/-- Second Taylor coefficient at `0` of `bazilevicTransform α f`: equals
`(α + 2) * a₃ + ((α - 1) * (α + 2) / 2) * a₂ ^ 2`. -/
theorem IsBazilevic.iteratedDeriv_two_bazilevicTransform_zero_div_two {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBazilevic α f) :
    iteratedDeriv 2 (bazilevicTransform α f) 0 / 2 =
      (α + 2 : ℂ) * (iteratedDeriv 3 f 0 / 6) +
        (((α - 1) * (α + 2) / 2 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (bazilevicTransform_derivs_zero hf).2]
  ring

end BazilevicTransform

/-! ### The Cayley-Schwarz map and initial Taylor coefficient bounds -/

section BazilevicSchwarz

/-- The Schwarz function `G(f, α; z) = (1 - F(f, α; z)) / (1 + F(f, α; z))` associated to
`bazilevicTransform α f`. -/
noncomputable def bazilevicSchwarz (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - bazilevicTransform α f z) / (1 + bazilevicTransform α f z)

/-- Definitional formula for `bazilevicSchwarz α f` as a function `ℂ → ℂ`. -/
theorem bazilevicSchwarz_def (α : ℝ) (f : ℂ → ℂ) :
    bazilevicSchwarz α f =
      fun z ↦ (1 - bazilevicTransform α f z) / (1 + bazilevicTransform α f z) := by
  funext z
  rw [bazilevicSchwarz]

/-- Pointwise evaluation formula for `bazilevicSchwarz`. -/
@[simp, grind =]
theorem bazilevicSchwarz_apply (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    bazilevicSchwarz α f z =
      (1 - bazilevicTransform α f z) / (1 + bazilevicTransform α f z) := by
  rw [bazilevicSchwarz]

/-- `bazilevicSchwarz α f` is the negative of `cayleySchwarzMap (bazilevicTransform α f)`. -/
theorem bazilevicSchwarz_eq_neg_cayleySchwarzMap (α : ℝ) (f : ℂ → ℂ) :
    bazilevicSchwarz α f = fun z ↦ -cayleySchwarzMap (bazilevicTransform α f) z := by
  funext z
  rw [bazilevicSchwarz_apply, cayleySchwarzMap_apply]
  ring

/-- For `hf : IsBazilevic α f`, `bazilevicSchwarz α f` belongs to `IsSchwarzMap`. -/
theorem IsBazilevic.isSchwarzMap_bazilevicSchwarz {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    IsSchwarzMap (bazilevicSchwarz α f) := by
  obtain ⟨hdiff, h0, hle, _⟩ :=
    hf.isNormalizedCaratheodory_bazilevicTransform.cayleySchwarzMap_spec
  have hω : IsSchwarzMap (cayleySchwarzMap (bazilevicTransform α f)) := by
    refine isSchwarzMap_of_mapsTo_closedBall hdiff h0 fun z hz ↦ ?_
    exact (hle z hz).trans (mem_ball_zero_iff.mp hz).le
  rw [bazilevicSchwarz_eq_neg_cayleySchwarzMap]
  exact hω.neg

private lemma bazilevicSchwarz_derivs_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    deriv (bazilevicSchwarz α f) 0 =
      -(((α + 1) / 2 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ∧
      deriv (deriv (bazilevicSchwarz α f)) 0 =
        2 * -((((α + 2) / 2 : ℝ) : ℂ) * (iteratedDeriv 3 f 0 / 6) -
          (((α + 3) / 4 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2) := by
  let F : ℂ → ℂ := bazilevicTransform α f
  let G : ℂ → ℂ := bazilevicSchwarz α f
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hcar := hf.isNormalizedCaratheodory_bazilevicTransform
  have hcar' := isNormalizedCaratheodory_iff.mp hcar
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := (isCaratheodoryOnDisc_iff.mp hcar'.1).1
  have hF1 : DifferentiableOn ℂ (deriv F) (Metric.ball 0 1) := hF_diff.deriv isOpen_ball
  have hF0 : F 0 = 1 := hcar'.2
  have hG_sch : IsSchwarzMap G := hf.isSchwarzMap_bazilevicSchwarz
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := hG_sch.differentiableOn
  have hG1 : DifferentiableOn ℂ (deriv G) (Metric.ball 0 1) := hG_diff.deriv isOpen_ball
  have hG0 : G 0 = 0 := hG_sch.map_zero
  have hprod_eq : (fun z ↦ G z * (1 + F z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 - F z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hden : 1 + F z ≠ 0 := fun hzero ↦ by
      have hre := congrArg re hzero
      simp only [add_re, one_re, zero_re] at hre
      linarith [hcar.re_pos hz]
    dsimp only [G]
    rw [bazilevicSchwarz_apply, div_mul_cancel₀ _ hden]
  have hd_prod : (fun z ↦ deriv G z * (1 + F z) + G z * deriv F z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ -deriv F z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hprod_eq.eventuallyEq_nhds] with z hz hev
    have h1F : HasDerivAt (fun w ↦ 1 + F w) (deriv F z) z :=
      ((hasDerivAt_const z (1 : ℂ)).fun_add (deriv_on_ball hF_diff z hz)).congr_deriv (zero_add _)
    have hlhs : HasDerivAt (fun w ↦ G w * (1 + F w))
        (deriv G z * (1 + F z) + G z * deriv F z) z :=
      (deriv_on_ball hG_diff z hz).fun_mul h1F
    have hrhs : HasDerivAt (fun w ↦ 1 - F w) (-deriv F z) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (deriv_on_ball hF_diff z hz)
    exact (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  have hF'0 : deriv F 0 = (α + 1 : ℂ) * (iteratedDeriv 2 f 0 / 2) :=
    hf.deriv_bazilevicTransform_zero
  have hF''0 : deriv (deriv F) 0 = 2 * ((α + 2 : ℂ) * (iteratedDeriv 3 f 0 / 6) +
      (((α - 1) * (α + 2) / 2 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2) := by
    have h := hf.iteratedDeriv_two_bazilevicTransform_zero_div_two
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    linear_combination 2 * h
  have hG'0 : deriv G 0 = -(((α + 1) / 2 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) := by
    have h := hd_prod.self_of_nhds
    dsimp only at h
    rw [hF0, hG0, hF'0] at h
    push_cast
    linear_combination h / 2
  refine ⟨hG'0, ?_⟩
  have h := hd_prod.deriv_eq
  have h1F0 : HasDerivAt (fun z ↦ 1 + F z) (deriv F 0) 0 :=
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add (deriv_on_ball hF_diff 0 h0)).congr_deriv
      (zero_add _)
  have hl1 := (deriv_on_ball hG1 0 h0).fun_mul h1F0
  have hl2 := (deriv_on_ball hG_diff 0 h0).fun_mul (deriv_on_ball hF1 0 h0)
  have hr : HasDerivAt (fun z ↦ -deriv F z) (-deriv (deriv F) 0) 0 :=
    (deriv_on_ball hF1 0 h0).neg
  rw [(hl1.fun_add hl2).deriv, hr.deriv, hF0, hG0, hF'0, hF''0, hG'0] at h
  push_cast at h ⊢
  linear_combination h / 2

/-- First derivative at `0` of `bazilevicSchwarz α f`: equals `-((α + 1) / 2) * a₂`. -/
theorem IsBazilevic.deriv_bazilevicSchwarz_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f) :
    deriv (bazilevicSchwarz α f) 0 =
      -(((α + 1) / 2 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) :=
  (bazilevicSchwarz_derivs_zero hf).1

/-- Second Taylor coefficient at `0` of `bazilevicSchwarz α f`: equals
`-(((α + 2) / 2) * a₃ - ((α + 3) / 4) * a₂ ^ 2)`. -/
theorem IsBazilevic.iteratedDeriv_two_bazilevicSchwarz_zero_div_two {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBazilevic α f) :
    iteratedDeriv 2 (bazilevicSchwarz α f) 0 / 2 =
      -((((α + 2) / 2 : ℝ) : ℂ) * (iteratedDeriv 3 f 0 / 6) -
        (((α + 3) / 4 : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (bazilevicSchwarz_derivs_zero hf).2]
  ring

/-- Sharp bound on `|a₂|` for `f ∈ IsBazilevic α` (`0 < α`): `‖a₂‖ ≤ 2 / (α + 1)`. -/
theorem IsBazilevic.norm_coeff_two_le {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f)
    (hα : 0 < α) : ‖iteratedDeriv 2 f 0 / 2‖ ≤ 2 / (α + 1) := by
  have hle : ‖deriv (bazilevicSchwarz α f) 0‖ ≤ 1 := by
    simpa [dslope_same] using
      hf.isSchwarzMap_bazilevicSchwarz.norm_dslope_le_one (mem_ball_self one_pos)
  rw [hf.deriv_bazilevicSchwarz_zero, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hle
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Sharp second-coefficient estimate on `a₃ - ((α + 3) / (2 * (α + 2))) * a₂ ^ 2` for
`f ∈ IsBazilevic α` (`0 < α`). -/
theorem IsBazilevic.norm_a3_sub_coeff_a2_sq_le {α : ℝ} {f : ℂ → ℂ} (hf : IsBazilevic α f)
    (hα : 0 < α) :
    ‖iteratedDeriv 3 f 0 / 6 -
        (((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2‖ ≤
      2 / (α + 2) - (α + 1) ^ 2 / (2 * (α + 2)) * ‖iteratedDeriv 2 f 0 / 2‖ ^ 2 := by
  have hsch := hf.isSchwarzMap_bazilevicSchwarz.norm_coeff_two_le
  have hα2 : α + 2 ≠ 0 := by linarith
  have hα2C : (α : ℂ) + 2 ≠ 0 := by exact_mod_cast hα2
  have h2_eq : iteratedDeriv 2 (bazilevicSchwarz α f) 0 / 2 =
      -(((α + 2) / 2 : ℝ) : ℂ) * (iteratedDeriv 3 f 0 / 6 -
        (((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2) := by
    rw [hf.iteratedDeriv_two_bazilevicSchwarz_zero_div_two]
    push_cast
    field_simp [hα2C]
    ring
  have h1_eq : ‖deriv (bazilevicSchwarz α f) 0‖ =
      ((α + 1) / 2) * ‖iteratedDeriv 2 f 0 / 2‖ := by
    rw [hf.deriv_bazilevicSchwarz_zero, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h2_eq, h1_eq, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hsch
  have hpos : 0 < (α + 2) / 2 := by positivity
  have hmul : ((α + 2) / 2) * ‖iteratedDeriv 3 f 0 / 6 -
      (((α + 3) / (2 * (α + 2)) : ℝ) : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2‖ ≤
      ((α + 2) / 2) *
        (2 / (α + 2) - (α + 1) ^ 2 / (2 * (α + 2)) * ‖iteratedDeriv 2 f 0 / 2‖ ^ 2) := by
    have hrhs : ((α + 2) / 2) *
        (2 / (α + 2) - (α + 1) ^ 2 / (2 * (α + 2)) * ‖iteratedDeriv 2 f 0 / 2‖ ^ 2) =
        1 - (((α + 1) / 2) * ‖iteratedDeriv 2 f 0 / 2‖) ^ 2 := by
      field_simp [hα2]
    linarith
  exact le_of_mul_le_mul_left hmul hpos

end BazilevicSchwarz

end Papers.arxiv_2504_09928
