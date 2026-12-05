module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "Regularized Multiobjective Optimization with
   Directionally Lipschitzian Data", arXiv:2511.16336, https://arxiv.org/abs/2511.16336v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_16336/README.md.
-/

public import Papers.arxiv_2511_16336.Defs
public import Papers.arxiv_2511_16336.SubdiffCalculus
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Necessary Optimality Conditions for Regularized Multiobjective Problems

Formalization of the scalar merit function positivity property and the limiting-subdifferential
necessary optimality conditions for Pareto optimal solutions to proximal-type regularized
multiobjective problems from Sections 4–5 of Bento, Cruz Neto, Lopes, Mordukhovich, and Silva Filho
(`arXiv:2511.16336`):

- **Proposition `\ref{lemma3.1}` (`\eqref{max-func}`)**: `meritMaxFun_pos_of_isRegParetoSol`,
  showing `0 < meritMaxFun F xTilde lam upsilon xBar gamma x` for every `gamma > 0` and every
  `x ∈ Ω` whenever `xBar` is a regularized Pareto optimal solution.
- **Theorem `\ref{teoCO}` (`\eqref{lagr}`)**: `not_teoCO_without_factor_two` (counterexample to
  the literal statement omitting the factor of `2` from `∇(‖x - xTilde‖²) = 2(x - xTilde)`),
  `exists_lagrange_multipliers_of_isRegParetoSol`, and `zero_mem_lagrangian_sum_of_isRegParetoSol`
  (Minkowski-sum necessary optimality inclusion at a regularized Pareto solution where `F` is
  locally Lipschitz).
- **Non-vacuity witness**: `exists_nontrivial_teoCO_witness`, instantiating Theorem `\ref{teoCO}`
  on `H = ℝ`, `ι = Fin 2`, `Ω = Set.Icc (-1 : ℝ) 1`, `xTilde = 0`, `xBar = -1 / 2`, `lam = 1`,
  `upsilon = ![1 / Real.sqrt 2, 1 / Real.sqrt 2]`, and `F` given by `(x + 1)^2` and
  `if 0 < x then realCbrt x else x^2 + x` (globally directionally Lipschitzian, not locally
  Lipschitz at `0`, yet locally Lipschitz around `xBar`).

## Main declarations

- `Papers.arxiv_2511_16336.meritMaxFun_pos_of_isRegParetoSol`
- `Papers.arxiv_2511_16336.not_teoCO_without_factor_two`
- `Papers.arxiv_2511_16336.exists_lagrange_multipliers_of_isRegParetoSol`
- `Papers.arxiv_2511_16336.zero_mem_lagrangian_sum_of_isRegParetoSol`
- `Papers.arxiv_2511_16336.exists_nontrivial_teoCO_witness`

## Source correspondence

Anchored to `MainRevised.tex` (`arXiv:2511.16336`):
- Proposition `\label{lemma3.1}` (`\eqref{max-func}`, lines 432–446):
  `meritMaxFun_pos_of_isRegParetoSol`.
- Theorem `\label{teoCO}` (`\eqref{lagr}`, lines 492–586):
  `not_teoCO_without_factor_two`, `exists_lagrange_multipliers_of_isRegParetoSol`,
  `zero_mem_lagrangian_sum_of_isRegParetoSol`.
- Example `\label{exemplo3}` and Theorem `\label{teoCO}`: `exists_nontrivial_teoCO_witness`.

## Formalization notes

In Theorem `\ref{teoCO}` (`\eqref{lagr}`, `MainRevised.tex:494`, `arXiv:2511.16336v1`) and
`\eqref{eq2.11}` (`MainRevised.tex:552`), differentiating the proximal regularization term
`λ ‖x - xTilde‖² Υ` from `\eqref{eq:mp1}` yields `2 λ ∑ α_i υ_i (xBar - xTilde)` rather than
`λ ∑ α_i υ_i (xBar - xTilde)`. On `H = ℝ`, `Ω = ℝ`, `f₁(x) = -2x`, `xTilde = 0`, `λ = 1`,
`υ₁ = 1`, `xBar = 1` is the unique minimizer of `ψ₁(x) = x² - 2x` on `𝒟 = [0, ∞)`, with
`α₁ = 1, β₁ = 0`, `∂^M f₁(1) = {-2}`, and `N_ℝ(1) = {0}`, where omitting the factor `2` gives
`-2 + 1 = -1 ≠ 0` (`not_teoCO_without_factor_two`). See `Papers/arxiv_2511_16336/README.md`
(`## Formalization Notes`) for further discussion.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2511_16336

/-! ### 1. Positivity of the Auxiliary Merit Function (Proposition `\ref{lemma3.1}`) -/

section MeritPositivity

/-- **Proposition `\ref{lemma3.1}` (`\eqref{max-func}`)**: if `xBar` is a regularized Pareto
optimal solution to `\eqref{eq:mp1}`, then `meritMaxFun F xTilde lam upsilon xBar gamma x > 0`
for every `gamma > 0` and every `x ∈ Ω`. -/
theorem meritMaxFun_pos_of_isRegParetoSol {E ι : Type*} [NormedAddCommGroup E]
    [Fintype ι] [Nonempty ι] {Ω : Set E} {F : E → ι → ℝ} {xTilde : E}
    {lam : ℝ} {upsilon : ι → ℝ} {xBar : E}
    (hsol : IsRegParetoSol Ω F xTilde lam upsilon xBar)
    {gamma : ℝ} (hgamma : 0 < gamma) {x : E} (hx : x ∈ Ω) :
    0 < meritMaxFun F xTilde lam upsilon xBar gamma x := by
  by_contra hle
  push Not at hle
  rw [meritMaxFun_nonpos_iff] at hle
  have hxD : x ∈ regFeasibleSet Ω F xTilde := mem_regFeasibleSet_iff.2 ⟨hx, fun i ↦ (hle i).2⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hlt : ∀ i : ι,
      regObjective F xTilde lam upsilon x i < regObjective F xTilde lam upsilon xBar i :=
    fun i ↦ by linarith [(hle i).1]
  rw [isRegParetoSol_iff, Multiobjective.isEfficient_iff] at hsol
  exact hsol.2 x hxD (Pi.lt_def.2 ⟨fun i ↦ (hlt i).le, ⟨i₀, hlt i₀⟩⟩)

end MeritPositivity

/-! ### 2. Private Variational Helpers for Theorem `\ref{teoCO}` -/

section TeoCOHelpers

private lemma lowerSemicontinuous_sup' {E ι : Type*} [TopologicalSpace E]
    {s : Finset ι} (hs : s.Nonempty) {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, LowerSemicontinuous (g i)) :
    LowerSemicontinuous (fun x ↦ s.sup' hs (fun i ↦ g i x)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  have hpre : (fun x ↦ s.sup' hs (fun i ↦ g i x)) ⁻¹' Set.Ioi a =
      ⋃ i ∈ s, {x : E | a < g i x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Finset.lt_sup'_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop]
  rw [hpre]
  exact isOpen_biUnion fun i hi ↦ (lowerSemicontinuous_iff_isOpen_preimage.1 (hg i hi)) a

private lemma lowerSemicontinuous_meritMaxFun {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] [Nonempty ι]
    {F : E → ι → ℝ} (hF_dir : IsDirectionallyLipschitzVec F)
    (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ) (xBar : E) (gamma : ℝ) :
    LowerSemicontinuous (meritMaxFun F xTilde lam upsilon xBar gamma) := by
  have hfn : meritMaxFun F xTilde lam upsilon xBar gamma = fun x ↦
      Finset.univ.sup' (Finset.univ_nonempty (α := ι)) fun i ↦
        max (regObjective F xTilde lam upsilon x i -
          regObjective F xTilde lam upsilon xBar i + gamma) (regExcess F xTilde x i) := by
    ext x; exact meritMaxFun_apply ..
  rw [hfn]
  refine lowerSemicontinuous_sup' (Finset.univ_nonempty (α := ι)) fun i _ ↦ ?_
  have hlsc_i : LowerSemicontinuous (fun x ↦ F x i) := hF_dir.lowerSemicontinuous_coord i
  have hnorm_sq : Continuous (fun x : E ↦ ‖x - xTilde‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  have hcont_quad : Continuous (fun x : E ↦
      lam * ‖x - xTilde‖ ^ 2 * upsilon i -
        regObjective F xTilde lam upsilon xBar i + gamma) :=
    (((continuous_const (y := lam).mul hnorm_sq).mul continuous_const).sub continuous_const).add
      continuous_const
  have h1 : LowerSemicontinuous (fun x ↦
      regObjective F xTilde lam upsilon x i -
        regObjective F xTilde lam upsilon xBar i + gamma) := by
    have heq : (fun x ↦
        regObjective F xTilde lam upsilon x i - regObjective F xTilde lam upsilon xBar i + gamma) =
        fun x ↦ F x i + (lam * ‖x - xTilde‖ ^ 2 * upsilon i -
          regObjective F xTilde lam upsilon xBar i + gamma) := by
      ext x; simp [regObjective_apply]; ring
    rw [heq]
    exact hlsc_i.add hcont_quad.lowerSemicontinuous
  have h2 : LowerSemicontinuous (fun x ↦ regExcess F xTilde x i) := by
    have heq : (fun x ↦ regExcess F xTilde x i) = fun x ↦ F x i + (-F xTilde i) := by
      ext x; simp [regExcess_apply, sub_eq_add_neg]
    rw [heq]
    exact hlsc_i.add continuous_const.lowerSemicontinuous
  exact LowerSemicontinuous.sup h1 h2

private lemma lipschitzOn_sup' {E ι : Type*} [SeminormedAddCommGroup E]
    {s : Finset ι} (hs : s.Nonempty) {g : ι → E → ℝ} {U : Set E} {K : ℝ}
    (hg : ∀ i ∈ s, ∀ y ∈ U, ∀ z ∈ U, |g i y - g i z| ≤ K * ‖y - z‖) :
    ∀ y ∈ U, ∀ z ∈ U, |(s.sup' hs fun i ↦ g i y) - (s.sup' hs fun i ↦ g i z)| ≤ K * ‖y - z‖ := by
  have hside : ∀ a ∈ U, ∀ b ∈ U,
      (s.sup' hs fun i ↦ g i a) - (s.sup' hs fun i ↦ g i b) ≤ K * ‖a - b‖ := by
    intro a ha b hb
    have hsup : s.sup' hs (fun i ↦ g i a) ≤ (s.sup' hs fun i ↦ g i b) + K * ‖a - b‖ := by
      refine Finset.sup'_le hs _ fun i hi ↦ ?_
      have h1 := (abs_le.1 (hg i hi a ha b hb)).2
      have hle_b := Finset.le_sup' (fun j ↦ g j b) hi
      linarith
    linarith
  intro y hy z hz
  rw [abs_le]
  exact ⟨by have h := hside z hz y hy; rw [norm_sub_rev] at h; linarith, hside y hy z hz⟩

private lemma isLocallyLipschitzWithAt_of_ball {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {xBar z : E} {R r K : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (hball_sub : Metric.ball z r ⊆ Metric.ball xBar R)
    (hlip : ∀ a ∈ Metric.ball xBar R, ∀ b ∈ Metric.ball xBar R, |f a - f b| ≤ K * ‖a - b‖) :
    VariationalAnalysis.IsLocallyLipschitzWithAt K f z := by
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  exact ⟨hK, Metric.ball z r, Metric.ball_mem_nhds z hr,
    fun a ha b hb ↦ hlip a (hball_sub ha) b (hball_sub hb)⟩

private lemma isLocallyLipschitzAt_const {E : Type*} [SeminormedAddCommGroup E]
    (c : ℝ) (x : E) : VariationalAnalysis.IsLocallyLipschitzAt (fun _ : E ↦ c) x :=
  ⟨0, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
    ⟨le_rfl, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩⟩

private lemma isLocallyLipschitzAt_const_mul {E : Type*} [SeminormedAddCommGroup E]
    (c : ℝ) {f : E → ℝ} {x : E} (hf : VariationalAnalysis.IsLocallyLipschitzAt f x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ c * f z) x := by
  obtain ⟨K, hK_nn, U, hU, hlip⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hf
  refine ⟨|c| * K, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
    ⟨by positivity, U, hU, fun a ha b hb ↦ ?_⟩⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip a ha b hb) (abs_nonneg c)

private lemma isLocallyLipschitzAt_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    (x₀ x : E) : VariationalAnalysis.IsLocallyLipschitzAt (fun z : E ↦ ‖z - x₀‖) x :=
  ⟨1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
    ⟨zero_le_one, Set.univ, Filter.univ_mem, fun a _ b _ ↦ by
      simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - x₀) (b - x₀)⟩⟩

private lemma isLocallyLipschitzAt_norm_sq_sub {E : Type*} [SeminormedAddCommGroup E]
    (xTilde x : E) : VariationalAnalysis.IsLocallyLipschitzAt (fun y : E ↦ ‖y - xTilde‖ ^ 2) x := by
  refine ⟨2 * (1 + ‖x - xTilde‖), VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
    ⟨by positivity, Metric.ball x 1, Metric.ball_mem_nhds x one_pos, fun a ha b hb ↦ ?_⟩⟩
  have ha1 : ‖a - xTilde‖ ≤ 1 + ‖x - xTilde‖ := by
    have haR : ‖a - x‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 ha
    linarith [norm_sub_le_norm_sub_add_norm_sub a x xTilde]
  have hb1 : ‖b - xTilde‖ ≤ 1 + ‖x - xTilde‖ := by
    have hbR : ‖b - x‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hb
    linarith [norm_sub_le_norm_sub_add_norm_sub b x xTilde]
  have hfac : |‖a - xTilde‖ ^ 2 - ‖b - xTilde‖ ^ 2| =
      |‖a - xTilde‖ - ‖b - xTilde‖| * (‖a - xTilde‖ + ‖b - xTilde‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  have hndiff : |‖a - xTilde‖ - ‖b - xTilde‖| ≤ ‖a - b‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - xTilde) (b - xTilde)
  rw [hfac]
  nlinarith [norm_nonneg (a - b), norm_nonneg (a - xTilde), norm_nonneg (b - xTilde)]

private lemma isLocallyLipschitzAt_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    {f g : E → ℝ} {x : E} (heq : f =ᶠ[𝓝 x] g)
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g x) :
    VariationalAnalysis.IsLocallyLipschitzAt f x := by
  obtain ⟨K, hK_nn, U, hU, hlip⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hg
  refine ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
    ⟨hK_nn, U ∩ {y | f y = g y}, Filter.inter_mem hU heq, fun a ha b hb ↦ ?_⟩⟩
  rw [ha.2, hb.2]
  exact hlip a ha.1 b hb.1

private lemma norm_le_of_isLocallyLipschitzWithAt_of_mem_innerLimitingSubdiff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {K : ℝ} {f : H → ℝ} {z u : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzWithAt K f z)
    (hu : u ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (f x : EReal)) z) :
    ‖u‖ ≤ K := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f z := ⟨K, hf⟩
  have hu_clarke : u ∈ VariationalAnalysis.clarkeGradSubdiff f z := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip]
    exact subset_convexHull ℝ _ hu
  exact hf.norm_le_of_mem_clarkeGradSubdiff hu_clarke

private lemma mem_innerLimitingSubdiff_add_coe_iff_of_hasGradientAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → EReal} {g : H → ℝ} {g' x w : H}
    (hg_cont : ContDiffAt ℝ 1 g x) (hg_grad : HasGradientAt g g' x) :
    w ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ φ y + (g y : EReal)) x ↔
      w - g' ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hg_cont,
    hg_grad.hasFDerivAt.fderiv]
  change innerSL ℝ w - innerSL ℝ g' ∈ VariationalAnalysis.limitingSubdiff φ x ↔ _
  rw [← map_sub]

private lemma contDiffAt_norm_sq_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (xTilde x : H) : ContDiffAt ℝ 1 (fun y : H ↦ ‖y - xTilde‖ ^ 2) x :=
  (contDiff_norm_sq (𝕜 := ℝ) (E := H) (n := 1)).contDiffAt.comp x
    ((contDiff_id.sub contDiff_const).contDiffAt)

private lemma hasGradientAt_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (xTilde z : H) :
    HasGradientAt (fun y : H ↦ ‖y - xTilde‖ ^ 2) ((2 : ℝ) • (z - xTilde)) z := by
  rw [hasGradientAt_iff_tendsto]
  have h : ∀ y : H, ‖y - xTilde‖ ^ 2 - ‖z - xTilde‖ ^ 2 -
      ⟪(2 : ℝ) • (z - xTilde), y - z⟫_ℝ = ‖y - z‖ ^ 2 := by
    intro y
    have hsub : y - xTilde = (y - z) + (z - xTilde) := by abel
    rw [hsub, norm_add_sq_real, real_inner_smul_left, real_inner_comm]
    ring
  simp_rw [h]
  have ht : Tendsto (fun y : H ↦ ‖y - z‖) (𝓝 z) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1
      (by simpa using (tendsto_id.sub tendsto_const_nhds :
        Tendsto (fun y : H ↦ y - z) (𝓝 z) (𝓝 (z - z))))
  refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_) ht
  by_cases hyz : y = z
  · simp [hyz]
  · have hn : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
    rw [Real.norm_of_nonneg (by positivity), sq, inv_mul_cancel_left₀ hn.ne']

private lemma finset_sum_mem_sum {ι H : Type*} [AddCommMonoid H]
    (s : Finset ι) {S : ι → Set H} {f : ι → H} (hf : ∀ i ∈ s, f i ∈ S i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Set.add_mem_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_mem_of_mem_finset_sum {ι H : Type*} [AddCommMonoid H]
    (s : Finset ι) {S : ι → Set H} {x : H} (hx : x ∈ ∑ i ∈ s, S i) :
    ∃ f : ι → H, (∀ i ∈ s, f i ∈ S i) ∧ ∑ i ∈ s, f i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero] at hx
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), hx.symm⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 hx
    obtain ⟨f, hf, hsum⟩ := ih hv
    refine ⟨fun i ↦ if i = a then u else f i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | his
      · simp [hu]
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simpa [hne] using hf i his
    · rw [Finset.sum_insert ha, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), ← hsum]
      congr 1
      refine Finset.sum_congr rfl fun i his ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ his)
      simp [hne]

private lemma tendsto_finset_sum_nhds {ι H : Type*} [AddCommMonoid H] [TopologicalSpace H]
    [ContinuousAdd H] (s : Finset ι) {f : ι → ℕ → H} {a : ι → H}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma frechetSubdiff_congr_nhds_imp {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {xBar : E} (hfg : f =ᶠ[𝓝 xBar] g)
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ VariationalAnalysis.frechetSubdiff f xBar) :
    ξ ∈ VariationalAnalysis.frechetSubdiff g xBar := by
  rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos] at hξ ⊢
  have hx_eq : f xBar = g xBar := Filter.EventuallyEq.eq_of_nhds hfg
  refine ⟨hx_eq ▸ hξ.1, hx_eq ▸ hξ.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hξ.2.2 ε hε
  obtain ⟨r, hr, hr_eq⟩ := Metric.mem_nhds_iff.1 hfg
  refine ⟨min δ r, lt_min hδ hr, fun y hy ↦ ?_⟩
  have hy_eq : f y = g y := hr_eq (Metric.mem_ball.2 (by
    rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)))
  rw [← hx_eq, ← hy_eq]
  exact hball y (hy.trans_le (min_le_left _ _))

private lemma frechetSubdiff_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {xBar : E} (hfg : f =ᶠ[𝓝 xBar] g) :
    VariationalAnalysis.frechetSubdiff f xBar = VariationalAnalysis.frechetSubdiff g xBar :=
  le_antisymm (fun _ ↦ frechetSubdiff_congr_nhds_imp hfg)
    (fun _ ↦ frechetSubdiff_congr_nhds_imp hfg.symm)

private lemma limitingSubdiff_congr_nhds_imp {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {xBar : E} (hfg : f =ᶠ[𝓝 xBar] g)
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff f xBar) :
    ξ ∈ VariationalAnalysis.limitingSubdiff g xBar := by
  rcases hξ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hx_eq : f xBar = g xBar := Filter.EventuallyEq.eq_of_nhds hfg
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (eventually_eventually_nhds.2 hfg))
  refine ⟨hx_eq ▸ hbot, hx_eq ▸ htop, fun n ↦ u (n + N), fun n ↦ η (n + N),
    fun n ↦ ?_, hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
  · rw [← frechetSubdiff_congr_nhds (hN (n + N) (Nat.le_add_left N n))]
    exact hmem (n + N)
  · rw [hx_eq] at hval
    refine (hval.comp (tendsto_add_atTop_nat N)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Filter.EventuallyEq.eq_of_nhds (hN (n + N) (Nat.le_add_left N n))]

private lemma limitingSubdiff_congr_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {xBar : E} (hfg : f =ᶠ[𝓝 xBar] g) :
    VariationalAnalysis.limitingSubdiff f xBar = VariationalAnalysis.limitingSubdiff g xBar :=
  le_antisymm (fun _ ↦ limitingSubdiff_congr_nhds_imp hfg)
    (fun _ ↦ limitingSubdiff_congr_nhds_imp hfg.symm)

private def meritBranch {E ι : Type*} [NormedAddCommGroup E]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ)
    (xBar : E) (gamma : ℝ) (p : ι ⊕ ι) (x : E) : ℝ :=
  match p with
  | Sum.inl i =>
      regObjective F xTilde lam upsilon x i - regObjective F xTilde lam upsilon xBar i + gamma
  | Sum.inr i => regExcess F xTilde x i

private lemma sup'_meritBranch_eq_meritMaxFun {E ι : Type*} [NormedAddCommGroup E]
    [Fintype ι] [Nonempty ι] (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ)
    (xBar : E) (gamma : ℝ) (x : E) :
    (Finset.univ.sup' Finset.univ_nonempty fun p : ι ⊕ ι ↦
      meritBranch F xTilde lam upsilon xBar gamma p x) =
      meritMaxFun F xTilde lam upsilon xBar gamma x := by
  rw [meritMaxFun_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    cases p with
    | inl i =>
      exact (le_max_left (meritBranch F xTilde lam upsilon xBar gamma (Sum.inl i) x)
        (meritBranch F xTilde lam upsilon xBar gamma (Sum.inr i) x)).trans
        (Finset.le_sup' (α := ℝ) (f := fun j ↦ max
          (regObjective F xTilde lam upsilon x j -
            regObjective F xTilde lam upsilon xBar j + gamma)
          (regExcess F xTilde x j)) (Finset.mem_univ i))
    | inr i =>
      exact (le_max_right (meritBranch F xTilde lam upsilon xBar gamma (Sum.inl i) x)
        (meritBranch F xTilde lam upsilon xBar gamma (Sum.inr i) x)).trans
        (Finset.le_sup' (α := ℝ) (f := fun j ↦ max
          (regObjective F xTilde lam upsilon x j -
            regObjective F xTilde lam upsilon xBar j + gamma)
          (regExcess F xTilde x j)) (Finset.mem_univ i))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    refine max_le ?_ ?_
    · exact Finset.le_sup' (α := ℝ)
        (f := fun p : ι ⊕ ι ↦ meritBranch F xTilde lam upsilon xBar gamma p x)
        (Finset.mem_univ (Sum.inl i))
    · exact Finset.le_sup' (α := ℝ)
        (f := fun p : ι ⊕ ι ↦ meritBranch F xTilde lam upsilon xBar gamma p x)
        (Finset.mem_univ (Sum.inr i))

private lemma weighted_meritBranch_decomp {E ι : Type*} [NormedAddCommGroup E] [Fintype ι]
    (F : E → ι → ℝ) (xTilde : E) (lam : ℝ) (upsilon : ι → ℝ)
    (xBar : E) (gamma : ℝ) (w : ι ⊕ ι → ℝ) (x : E) :
    (∑ p : ι ⊕ ι, w p * meritBranch F xTilde lam upsilon xBar gamma p x) =
      (∑ i : ι, (w (Sum.inl i) + w (Sum.inr i)) * F x i) +
      ((∑ i : ι, lam * w (Sum.inl i) * upsilon i) * ‖x - xTilde‖ ^ 2 +
        ∑ i : ι, (w (Sum.inl i) * (-regObjective F xTilde lam upsilon xBar i + gamma) +
          w (Sum.inr i) * (-F xTilde i))) := by
  rw [Fintype.sum_sum_type]
  simp only [meritBranch, regObjective_apply, regExcess_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  congr 1
  ext i
  ring

private lemma subdiff_meritMaxFun_decomp {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι] [Nonempty ι]
    {F : H → ι → ℝ} {xTilde : H} {lam : ℝ} {upsilon : ι → ℝ}
    {xBar z : H} {gamma : ℝ} {ω : H}
    (hF_lip : ∀ i : ι, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ F x i) z)
    (hω : ω ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun x ↦ (meritMaxFun F xTilde lam upsilon xBar gamma x : EReal)) z) :
    ∃ (α β : ι → ℝ) (u : ι → H),
      (∀ i, 0 ≤ α i ∧ 0 ≤ β i) ∧
      ∑ i, (α i + β i) = 1 ∧
      (∀ i, β i * (regExcess F xTilde z i -
        meritMaxFun F xTilde lam upsilon xBar gamma z) = 0) ∧
      (∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (F x i : EReal)) z) ∧
      ω = ∑ i, (α i + β i) • u i + ∑ i, (2 * lam * α i * upsilon i) • (z - xTilde) := by
  have hbranch_lip : ∀ p : ι ⊕ ι,
      VariationalAnalysis.IsLocallyLipschitzAt
        (meritBranch F xTilde lam upsilon xBar gamma p) z := by
    intro p
    cases p with
    | inl i =>
      have hquad : VariationalAnalysis.IsLocallyLipschitzAt
          (fun x : H ↦ lam * ‖x - xTilde‖ ^ 2 * upsilon i -
            regObjective F xTilde lam upsilon xBar i + gamma) z := by
        have heq_q : (fun x : H ↦ lam * ‖x - xTilde‖ ^ 2 * upsilon i -
            regObjective F xTilde lam upsilon xBar i + gamma) =
            (fun x : H ↦ (lam * upsilon i) * ‖x - xTilde‖ ^ 2) +
              (fun _ : H ↦ -regObjective F xTilde lam upsilon xBar i + gamma) := by
          ext x
          dsimp only [Pi.add_apply]
          ring
        rw [heq_q]
        exact (isLocallyLipschitzAt_const_mul (lam * upsilon i)
          (isLocallyLipschitzAt_norm_sq_sub xTilde z)).add (isLocallyLipschitzAt_const _ z)
      have heq : meritBranch F xTilde lam upsilon xBar gamma (Sum.inl i) =
          (fun x ↦ F x i) + (fun x ↦ lam * ‖x - xTilde‖ ^ 2 * upsilon i -
            regObjective F xTilde lam upsilon xBar i + gamma) := by
        ext x; simp [meritBranch, regObjective_apply]; ring
      rw [heq]
      exact (hF_lip i).add hquad
    | inr i =>
      have heq : meritBranch F xTilde lam upsilon xBar gamma (Sum.inr i) =
          (fun x ↦ F x i) + (fun _ ↦ -F xTilde i) := by
        ext x; simp [meritBranch, regExcess_apply, sub_eq_add_neg]
      rw [heq]
      exact (hF_lip i).add (isLocallyLipschitzAt_const (-F xTilde i) z)
  have hω' : ω ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun x ↦ ((Finset.univ.sup' Finset.univ_nonempty fun p : ι ⊕ ι ↦
        meritBranch F xTilde lam upsilon xBar gamma p x : ℝ) : EReal)) z := by
    simpa [sup'_meritBranch_eq_meritMaxFun] using hω
  have hsub_sup := VariationalAnalysis.innerLimitingSubdiff_sup'_subset hbranch_lip hω'
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hsub_sup
  obtain ⟨w, ⟨hw_nn, hw_sum, hw_comp⟩, hω_w⟩ := hsub_sup
  let α : ι → ℝ := fun i ↦ w (Sum.inl i)
  let β : ι → ℝ := fun i ↦ w (Sum.inr i)
  let c : ℝ := ∑ i : ι, lam * α i * upsilon i
  let d : ℝ := ∑ i : ι, (α i * (-regObjective F xTilde lam upsilon xBar i + gamma) +
    β i * (-F xTilde i))
  let g_smooth : H → ℝ := fun x ↦ c * ‖x - xTilde‖ ^ 2 + d
  have hg_cont : ContDiffAt ℝ 1 g_smooth z :=
    ((contDiffAt_norm_sq_sub xTilde z).const_smul c).add contDiffAt_const
  have hg_grad : HasGradientAt g_smooth ((2 * c) • (z - xTilde)) z := by
    have h1 : HasGradientAt (fun x : H ↦ c * ‖x - xTilde‖ ^ 2) ((2 * c) • (z - xTilde)) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa [HasFDerivAt, Pi.smul_def, smul_eq_mul, map_smul, ← Nat.cast_smul_eq_nsmul ℝ 2,
        smul_smul, mul_comm] using ((hasGradientAt_norm_sq_sub xTilde z).const_smul c)
    exact h1.add_const d
  have hfun_eq : (fun x ↦ ((∑ p : ι ⊕ ι, w p *
      meritBranch F xTilde lam upsilon xBar gamma p x : ℝ) : EReal)) =
      fun x ↦ ((∑ i : ι, (α i + β i) * F x i : ℝ) : EReal) + (g_smooth x : EReal) := by
    ext x
    rw [weighted_meritBranch_decomp, EReal.coe_add]
  rw [hfun_eq, mem_innerLimitingSubdiff_add_coe_iff_of_hasGradientAt hg_cont hg_grad] at hω_w
  have hterm_lip : ∀ i ∈ (Finset.univ : Finset ι),
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ (α i + β i) * F x i) z :=
    fun i _ ↦ isLocallyLipschitzAt_const_mul (α i + β i) (hF_lip i)
  obtain ⟨v_i, hv_i, hv_sum⟩ := exists_mem_of_mem_finset_sum (Finset.univ : Finset ι)
    (innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt
      (Finset.univ : Finset ι) hterm_lip hω_w)
  have hu_ex : ∀ i : ι, ∃ u_i ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun x ↦ (F x i : EReal)) z, (α i + β i) • u_i = v_i i := by
    intro i
    have hmem_i := hv_i i (Finset.mem_univ i)
    rw [VariationalAnalysis.innerLimitingSubdiff_smul_of_nonneg
      (add_nonneg (hw_nn (Sum.inl i)) (hw_nn (Sum.inr i))) (hF_lip i)] at hmem_i
    exact Set.mem_smul_set.1 hmem_i
  choose u hu_mem hu_eq using hu_ex
  refine ⟨α, β, u, fun i ↦ ⟨hw_nn (Sum.inl i), hw_nn (Sum.inr i)⟩, ?_, fun i ↦ ?_, hu_mem, ?_⟩
  · simpa [α, β, Fintype.sum_sum_type, Finset.sum_add_distrib] using hw_sum
  · rw [← sup'_meritBranch_eq_meritMaxFun]
    exact hw_comp (Sum.inr i)
  · have h2c : (2 * c) • (z - xTilde) = ∑ i, (2 * lam * α i * upsilon i) • (z - xTilde) := by
      dsimp [c]
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring_nf
    have hω_eq : ω = ∑ i, v_i i + (2 * c) • (z - xTilde) :=
      sub_eq_iff_eq_add.1 hv_sum.symm
    rw [hω_eq, h2c]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hu_eq i).symm

end TeoCOHelpers

/-! ### 3. Counterexample Without Factor `2` and Theorem `\ref{teoCO}` (`\eqref{lagr}`) -/

section NecessaryConditions

/-- **Counterexample to literal Theorem `\ref{teoCO}` (`\eqref{lagr}`) omitting the factor `2`**:
for `H = ℝ`, `ι = Fin 1`, `Ω = ℝ`, `f₁(x) = -2x`, `xTilde = 0`, `lam = 1`, `upsilon₁ = 1`, the
point `xBar = 1` is the unique regularized Pareto solution (`ψ₁(x) = x² - 2x` on `𝒟 = [0, ∞)`),
yet `0 ∈ (α₁ + β₁) ∂^M f₁(1) + λ α₁ υ₁ (1 - 0) + N_ℝ(1) ∩ τ[-1, 1]` evaluates to `-2 + 1 = -1 ≠ 0`
when the factor of `2` from `∇(‖x - xTilde‖²) = 2(x - xTilde)` is omitted. -/
theorem not_teoCO_without_factor_two :
    let Ω : Set ℝ := Set.univ
    let F : ℝ → Fin 1 → ℝ := fun x _ ↦ -2 * x
    let xTilde : ℝ := 0
    let xBar : ℝ := 1
    let lam : ℝ := 1
    let upsilon : Fin 1 → ℝ := fun _ ↦ 1
    IsClosed Ω ∧
    IsDirectionallyLipschitzVec F ∧
    (∀ i : Fin 1, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ F x i) xBar) ∧
    xTilde ∈ Ω ∧
    0 < lam ∧
    (∀ i : Fin 1, 0 < upsilon i) ∧
    (∑ i : Fin 1, upsilon i ^ 2 = 1) ∧
    IsRegParetoSol Ω F xTilde lam upsilon xBar ∧
    ¬ ∃ (tau : ℝ) (alpha beta : Fin 1 → ℝ) (u : Fin 1 → ℝ) (v : ℝ),
      0 < tau ∧
      (∀ i, 0 ≤ alpha i ∧ 0 ≤ beta i) ∧
      ∑ i, (alpha i + beta i) = 1 ∧
      (∀ i, beta i * (F xBar i - F xTilde i) = 0) ∧
      (∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (F x i : EReal)) xBar) ∧
      v ∈ VariationalAnalysis.innerLimitingNormalCone Ω xBar ∩ Metric.closedBall 0 tau ∧
      ∑ i, (alpha i + beta i) • u i +
        ∑ i, (lam * alpha i * upsilon i) • (xBar - xTilde) + v = 0 := by
  dsimp only
  have hF_lip_all : ∀ x : ℝ, ∀ i : Fin 1,
      VariationalAnalysis.IsLocallyLipschitzAt (fun z : ℝ ↦ (-2 : ℝ) * z) x := by
    intro x _
    have hid : VariationalAnalysis.IsLocallyLipschitzAt (fun z : ℝ ↦ z) x :=
      ⟨1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
        ⟨zero_le_one, Set.univ, Filter.univ_mem, fun a _ b _ ↦ by simp⟩⟩
    exact isLocallyLipschitzAt_const_mul (-2 : ℝ) hid
  refine ⟨isClosed_univ,
    isDirectionallyLipschitzVec_iff.2 fun x ↦ isDirectionallyLipschitzVecAt_iff.2 fun i ↦
      (hF_lip_all x i).isDirectionallyLipschitzAt_coe,
    hF_lip_all 1, Set.mem_univ 0, zero_lt_one, fun _ ↦ zero_lt_one, by simp, ?_, ?_⟩
  · rw [isRegParetoSol_iff, Multiobjective.isEfficient_iff, mem_regFeasibleSet_iff]
    refine ⟨⟨Set.mem_univ 1, fun i ↦ by fin_cases i; simp [regExcess_apply]⟩, fun x hx hlt ↦ ?_⟩
    rw [mem_regFeasibleSet_iff] at hx
    have hx_nonneg : 0 ≤ x := by
      have h0 := hx.2 0
      simp only [regExcess_apply, mul_zero, sub_zero] at h0
      linarith
    rw [Pi.lt_def] at hlt
    rcases hlt with ⟨hle, i₀, hlt_i⟩
    fin_cases i₀
    have h0 := hle 0
    simp only [regObjective_apply, Real.norm_eq_abs, sq_abs, sub_zero, one_mul, mul_one] at h0
    have hx1 : x = 1 := by nlinarith [sq_nonneg (x - 1)]
    subst hx1
    exact lt_irrefl _ hlt_i
  · rintro ⟨_, alpha, beta, u, v, _, _, hsum, hcomp, hu, hv, hstat⟩
    have hc0 := hcomp 0
    simp only [mul_one, mul_zero, sub_zero] at hc0
    have hbeta0 : beta 0 = 0 := by linarith
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      hbeta0, add_zero] at hsum
    have hu0_mem := hu 0
    have hF_cd : ContDiffAt ℝ 1 (fun x : ℝ ↦ (-2 : ℝ) * x) 1 :=
      (contDiff_const.mul contDiff_id).contDiffAt
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hF_cd,
      Set.mem_singleton_iff] at hu0_mem
    have hu0 : u 0 = -2 := by
      have happ := DFunLike.congr_fun hu0_mem (1 : ℝ)
      have hfd : fderiv ℝ (fun x : ℝ ↦ (-2 : ℝ) * x) 1 =
          (1 : ℝ →L[ℝ] ℝ).smulRight (-2 : ℝ) :=
        (((hasFDerivAt_id (1 : ℝ)).const_mul (-2 : ℝ)).congr_fderiv
          (by ext; simp [mul_comm])).fderiv
      rw [hfd] at happ
      simpa [innerSL_apply_apply] using happ
    have hv0 : v = 0 := by
      have hv_norm := hv.1
      rw [VariationalAnalysis.innerLimitingNormalCone_univ, Set.mem_singleton_iff] at hv_norm
      exact hv_norm
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      hbeta0, add_zero, hsum, hu0, hv0, sub_zero, smul_eq_mul] at hstat
    norm_num at hstat

/-- **Theorem `\ref{teoCO}` (`\eqref{lagr}`, Lagrange multiplier necessary conditions)**:
let `H` be a finite-dimensional real Hilbert space, `Ω ⊆ H` closed, `F : H → ι → ℝ` globally
directionally Lipschitzian and locally Lipschitz around a regularized Pareto optimal solution
`xBar` to `\eqref{eq:mp1}` (`xTilde ∈ Ω`, `lam > 0`, `upsilon i > 0`, `∑ i, upsilon i ^ 2 = 1`).
Then there exist `tau > 0`, multipliers `alpha i ≥ 0`, `beta i ≥ 0` with
`∑ i, (alpha i + beta i) = 1` and complementarity `beta i * (F xBar i - F xTilde i) = 0`,
limiting subgradients `u i ∈ innerLimitingSubdiff (fun x ↦ (F x i : EReal)) xBar`, and a
truncated limiting normal `v ∈ innerLimitingNormalCone Ω xBar ∩ Metric.closedBall 0 tau`
satisfying
`∑ i, (alpha i + beta i) • u i + ∑ i, (2 * lam * alpha i * upsilon i) • (xBar - xTilde) + v = 0`. -/
theorem exists_lagrange_multipliers_of_isRegParetoSol
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] [Nonempty ι] {Ω : Set H} (hΩ : IsClosed Ω)
    {F : H → ι → ℝ} (hF_dir : IsDirectionallyLipschitzVec F)
    {xBar : H} (hF_lip : ∀ i : ι, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ F x i) xBar)
    {xTilde : H} (hxTilde : xTilde ∈ Ω)
    {lam : ℝ} (hlam : 0 < lam)
    {upsilon : ι → ℝ} (hupsilon_pos : ∀ i : ι, 0 < upsilon i)
    (hupsilon_norm : ∑ i, upsilon i ^ 2 = 1)
    (hsol : IsRegParetoSol Ω F xTilde lam upsilon xBar) :
    ∃ (tau : ℝ) (alpha beta : ι → ℝ) (u : ι → H) (v : H),
      0 < tau ∧
      (∀ i, 0 ≤ alpha i ∧ 0 ≤ beta i) ∧
      ∑ i, (alpha i + beta i) = 1 ∧
      (∀ i, beta i * (F xBar i - F xTilde i) = 0) ∧
      (∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (F x i : EReal)) xBar) ∧
      v ∈ VariationalAnalysis.innerLimitingNormalCone Ω xBar ∩ Metric.closedBall 0 tau ∧
      ∑ i, (alpha i + beta i) • u i +
        ∑ i, (2 * lam * alpha i * upsilon i) • (xBar - xTilde) + v = 0 := by
  classical
  have hhex : ∀ i : ι, ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 xBar, ∀ y ∈ U, ∀ z ∈ U,
      |F y i - F z i| ≤ K * ‖y - z‖ := fun i ↦ hF_lip i
  choose Ki hKi_nn Ui hUi hlipi using hhex
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty Ki
  have hK_nn : 0 ≤ K := (hKi_nn (Classical.arbitrary (α := ι))).trans
    (Finset.le_sup' Ki (Finset.mem_univ (Classical.arbitrary (α := ι))))
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.mem_nhds_iff.1 (Filter.iInter_mem.2 hUi)
  have hF_ball_lip : ∀ i : ι, ∀ y ∈ Metric.ball xBar R, ∀ z ∈ Metric.ball xBar R,
      |F y i - F z i| ≤ K * ‖y - z‖ := by
    intro i y hy z hz
    have h1 := hlipi i y (Set.mem_iInter.1 (hR_ball hy) i) z (Set.mem_iInter.1 (hR_ball hz) i)
    have hKi_le : Ki i ≤ K := Finset.le_sup' Ki (Finset.mem_univ i)
    exact h1.trans (mul_le_mul_of_nonneg_right hKi_le (norm_nonneg (y - z)))
  have hupsilon_le_one : ∀ i : ι, upsilon i ≤ 1 := by
    intro i
    have hsq : upsilon i ^ 2 ≤ 1 := by
      calc upsilon i ^ 2
          ≤ ∑ j : ι, upsilon j ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (upsilon j)) (Finset.mem_univ i)
        _ = 1 := hupsilon_norm
    nlinarith [hupsilon_pos i]
  let C_reg : ℝ := lam * (2 * (R + ‖xBar - xTilde‖))
  have hC_reg_nn : 0 ≤ C_reg :=
    mul_nonneg hlam.le (mul_nonneg zero_le_two (add_nonneg hR_pos.le (norm_nonneg _)))
  let K₁ : ℝ := K + C_reg
  have hK₁_nn : 0 ≤ K₁ := add_nonneg hK_nn hC_reg_nn
  let tau : ℝ := K₁ + 1
  have htau_pos : 0 < tau := by positivity
  have hmerit_ball_lip : ∀ (gamma : ℝ), ∀ y ∈ Metric.ball xBar R, ∀ z ∈ Metric.ball xBar R,
      |meritMaxFun F xTilde lam upsilon xBar gamma y -
        meritMaxFun F xTilde lam upsilon xBar gamma z| ≤ K₁ * ‖y - z‖ := by
    intro gamma y hy z hz
    rw [meritMaxFun_apply, meritMaxFun_apply]
    refine lipschitzOn_sup' (Finset.univ_nonempty (α := ι))
      (g := fun i x ↦ max (regObjective F xTilde lam upsilon x i -
        regObjective F xTilde lam upsilon xBar i + gamma) (regExcess F xTilde x i))
      (fun i _ a ha b hb ↦ ?_) y hy z hz
    have ha_norm : ‖a - xTilde‖ ≤ R + ‖xBar - xTilde‖ := by
      have haR : ‖a - xBar‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.1 ha
      have htri : ‖a - xTilde‖ ≤ ‖a - xBar‖ + ‖xBar - xTilde‖ :=
        norm_sub_le_norm_sub_add_norm_sub a xBar xTilde
      linarith
    have hb_norm : ‖b - xTilde‖ ≤ R + ‖xBar - xTilde‖ := by
      have hbR : ‖b - xBar‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.1 hb
      have htri : ‖b - xTilde‖ ≤ ‖b - xBar‖ + ‖xBar - xTilde‖ :=
        norm_sub_le_norm_sub_add_norm_sub b xBar xTilde
      linarith
    have hsq_diff : |‖a - xTilde‖ ^ 2 - ‖b - xTilde‖ ^ 2| ≤
        2 * (R + ‖xBar - xTilde‖) * ‖a - b‖ := by
      have hfac : |‖a - xTilde‖ ^ 2 - ‖b - xTilde‖ ^ 2| =
          |‖a - xTilde‖ - ‖b - xTilde‖| * (‖a - xTilde‖ + ‖b - xTilde‖) := by
        rw [sq_sub_sq, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
      have hndiff : |‖a - xTilde‖ - ‖b - xTilde‖| ≤ ‖a - b‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - xTilde) (b - xTilde)
      rw [hfac]
      nlinarith [norm_nonneg (a - b), norm_nonneg (a - xTilde), norm_nonneg (b - xTilde)]
    have hreg_diff : |lam * ‖a - xTilde‖ ^ 2 * upsilon i - lam * ‖b - xTilde‖ ^ 2 * upsilon i| ≤
        C_reg * ‖a - b‖ := by
      have heq : lam * ‖a - xTilde‖ ^ 2 * upsilon i - lam * ‖b - xTilde‖ ^ 2 * upsilon i =
          lam * upsilon i * (‖a - xTilde‖ ^ 2 - ‖b - xTilde‖ ^ 2) := by ring
      rw [heq, abs_mul, abs_of_pos (mul_pos hlam (hupsilon_pos i))]
      have hlu : lam * upsilon i ≤ lam :=
        mul_le_of_le_one_right hlam.le (hupsilon_le_one i)
      calc lam * upsilon i * |‖a - xTilde‖ ^ 2 - ‖b - xTilde‖ ^ 2|
          ≤ lam * (2 * (R + ‖xBar - xTilde‖) * ‖a - b‖) :=
            mul_le_mul hlu hsq_diff (abs_nonneg _) hlam.le
        _ = C_reg * ‖a - b‖ := by dsimp [C_reg]; ring
    have hbranch1 : |(regObjective F xTilde lam upsilon a i -
        regObjective F xTilde lam upsilon xBar i + gamma) -
        (regObjective F xTilde lam upsilon b i -
        regObjective F xTilde lam upsilon xBar i + gamma)| ≤ K₁ * ‖a - b‖ := by
      have heq : (regObjective F xTilde lam upsilon a i -
          regObjective F xTilde lam upsilon xBar i + gamma) -
          (regObjective F xTilde lam upsilon b i -
          regObjective F xTilde lam upsilon xBar i + gamma) =
          (F a i - F b i) +
            (lam * ‖a - xTilde‖ ^ 2 * upsilon i - lam * ‖b - xTilde‖ ^ 2 * upsilon i) := by
        simp [regObjective_apply]; ring
      rw [heq]
      calc |(F a i - F b i) +
              (lam * ‖a - xTilde‖ ^ 2 * upsilon i - lam * ‖b - xTilde‖ ^ 2 * upsilon i)|
          ≤ |F a i - F b i| +
              |lam * ‖a - xTilde‖ ^ 2 * upsilon i - lam * ‖b - xTilde‖ ^ 2 * upsilon i| :=
            abs_add_le _ _
        _ ≤ K * ‖a - b‖ + C_reg * ‖a - b‖ := add_le_add (hF_ball_lip i a ha b hb) hreg_diff
        _ = K₁ * ‖a - b‖ := by dsimp [K₁]; ring
    have hbranch2 : |regExcess F xTilde a i - regExcess F xTilde b i| ≤ K₁ * ‖a - b‖ := by
      have heq : regExcess F xTilde a i - regExcess F xTilde b i = F a i - F b i := by
        simp [regExcess_apply]
      rw [heq]
      exact (hF_ball_lip i a ha b hb).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC_reg_nn) (norm_nonneg (a - b)))
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le hbranch1 hbranch2)
  let r : ℕ → ℝ := fun l ↦ (1 : ℝ) / ((l : ℝ) + 1)
  let γ : ℕ → ℝ := fun l ↦ (1 : ℝ) / ((l : ℝ) + 1) ^ 2
  have hr_pos : ∀ l : ℕ, 0 < r l := fun l ↦ by dsimp [r]; positivity
  have hγ_pos : ∀ l : ℕ, 0 < γ l := fun l ↦ by dsimp [γ]; positivity
  have hγ_div_r : ∀ l : ℕ, γ l / r l = r l := fun l ↦ by
    dsimp [γ, r]; field_simp
  have hr_lim : Tendsto r atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hγ_lim : Tendsto γ atTop (nhds 0) := by
    have heq : γ = fun l ↦ r l * r l := by
      ext l
      dsimp [γ, r]
      rw [one_div_mul_one_div, sq]
    rw [heq]
    simpa using hr_lim.mul hr_lim
  have : CompleteSpace Ω := hΩ.completeSpace_coe
  have hekeland : ∀ l : ℕ, ∃ z ∈ Ω, ‖z - xBar‖ ≤ r l ∧
      ∀ x ∈ Ω, meritMaxFun F xTilde lam upsilon xBar (γ l) z ≤
        meritMaxFun F xTilde lam upsilon xBar (γ l) x + r l * ‖x - z‖ := by
    intro l
    let ψ_l : Ω → ℝ := fun y ↦ meritMaxFun F xTilde lam upsilon xBar (γ l) y.1
    have hψ_lsc : LowerSemicontinuous ψ_l :=
      (lowerSemicontinuous_meritMaxFun hF_dir xTilde lam upsilon xBar (γ l)).comp
        continuous_subtype_val
    have hψ_nn : ∀ y : Ω, (0 : ℝ) ≤ ψ_l y :=
      fun y ↦ (meritMaxFun_pos_of_isRegParetoSol hsol (hγ_pos l) y.2).le
    let x₀ : Ω := ⟨xBar, hsol.mem⟩
    have hx₀ : ψ_l x₀ ≤ 0 + γ l := by
      dsimp [ψ_l, x₀]
      rw [meritMaxFun_self_eq hsol.mem_regFeasibleSet (hγ_pos l).le, zero_add]
    obtain ⟨y_l, _, hy_dist, hy_min, _⟩ :=
      VariationalAnalysis.exists_ekeland_two_param hψ_lsc hψ_nn (hγ_pos l) (hr_pos l) hx₀
    refine ⟨y_l.1, y_l.2, ?_, fun x hxΩ ↦ ?_⟩
    · simpa [Subtype.dist_eq, dist_eq_norm, x₀] using hy_dist
    · by_cases hxy : (⟨x, hxΩ⟩ : Ω) = y_l
      · have hx_eq : x = y_l.1 := congrArg Subtype.val hxy
        subst hx_eq
        simp
      · have hlt := hy_min ⟨x, hxΩ⟩ hxy
        rw [hγ_div_r l] at hlt
        simpa [ψ_l, Subtype.dist_eq, dist_eq_norm] using hlt.le
  choose z hzΩ hz_dist hz_min using hekeland
  have hz_lim : Tendsto z atTop (nhds xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hz_dist hr_lim
  have hmerit_z_lim :
      Tendsto (fun l ↦ meritMaxFun F xTilde lam upsilon xBar (γ l) (z l)) atTop (nhds 0) := by
    refine squeeze_zero (fun l ↦ (meritMaxFun_pos_of_isRegParetoSol hsol (hγ_pos l) (hzΩ l)).le)
      (fun l ↦ ?_) (by simpa using hγ_lim.const_mul (2 : ℝ))
    have h1 := hz_min l xBar hsol.mem
    rw [meritMaxFun_self_eq hsol.mem_regFeasibleSet (hγ_pos l).le, norm_sub_rev] at h1
    have h2 : r l * ‖z l - xBar‖ ≤ γ l := by
      calc r l * ‖z l - xBar‖ ≤ r l * r l := mul_le_mul_of_nonneg_left (hz_dist l) (hr_pos l).le
        _ = γ l := by dsimp [γ, r]; rw [one_div_mul_one_div, sq]
    linarith
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (hr_lim.eventually (Iio_mem_nhds (lt_min one_pos (half_pos hR_pos))))
  have hz_ball_half : ∀ l ≥ L₀, z l ∈ Metric.ball xBar (R / 2) := by
    intro l hl
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hz_dist l).trans_lt ((hL₀ l hl).trans_le (min_le_right _ _))
  have hball_sub : ∀ l ≥ L₀, Metric.ball (z l) (R / 2) ⊆ Metric.ball xBar R := by
    intro l hl y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hzR := Metric.mem_ball.1 (hz_ball_half l hl)
    rw [dist_eq_norm] at hzR
    have htri : ‖y - xBar‖ ≤ ‖y - z l‖ + ‖z l - xBar‖ :=
      norm_sub_le_norm_sub_add_norm_sub y (z l) xBar
    linarith
  have hF_lip_z : ∀ l ≥ L₀, ∀ i : ι,
      VariationalAnalysis.IsLocallyLipschitzWithAt K (fun x ↦ F x i) (z l) := fun l hl i ↦
    isLocallyLipschitzWithAt_of_ball hK_nn (half_pos hR_pos) (hball_sub l hl) (hF_ball_lip i)
  have hstep_l : ∀ l ≥ L₀,
      ∃ (α β : ι → ℝ) (u : ι → H) (u_tilde v_tilde : H),
        (∀ i, 0 ≤ α i ∧ 0 ≤ β i) ∧
        ∑ i, (α i + β i) = 1 ∧
        (∀ i, β i * (regExcess F xTilde (z l) i -
          meritMaxFun F xTilde lam upsilon xBar (γ l) (z l)) = 0) ∧
        (∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (F x i : EReal)) (z l)) ∧
        (∀ i, ‖u i‖ ≤ K) ∧
        ‖u_tilde‖ ≤ r l ∧
        v_tilde ∈ VariationalAnalysis.innerLimitingNormalCone Ω (z l) ∩ Metric.closedBall 0 tau ∧
        ∑ i, (α i + β i) • u i +
          ∑ i, (2 * lam * α i * upsilon i) • (z l - xTilde) + u_tilde + v_tilde = 0 := by
    intro l hl
    let g_l : H → ℝ := fun x ↦ meritMaxFun F xTilde lam upsilon xBar (γ l) x + r l * ‖x - z l‖
    have hg_lip : VariationalAnalysis.IsLocallyLipschitzWithAt tau g_l (z l) := by
      refine isLocallyLipschitzWithAt_of_ball htau_pos.le (half_pos hR_pos) (hball_sub l hl) ?_
      intro a ha b hb
      have hm := hmerit_ball_lip (γ l) a ha b hb
      have hn : |‖a - z l‖ - ‖b - z l‖| ≤ ‖a - b‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - z l) (b - z l)
      have hr_le_one : r l ≤ 1 := ((hL₀ l hl).trans_le (min_le_left _ _)).le
      have heq : g_l a - g_l b =
          (meritMaxFun F xTilde lam upsilon xBar (γ l) a -
            meritMaxFun F xTilde lam upsilon xBar (γ l) b) +
            r l * (‖a - z l‖ - ‖b - z l‖) := by
        dsimp [g_l]; ring
      rw [heq]
      calc |(meritMaxFun F xTilde lam upsilon xBar (γ l) a -
              meritMaxFun F xTilde lam upsilon xBar (γ l) b) +
              r l * (‖a - z l‖ - ‖b - z l‖)|
          ≤ |meritMaxFun F xTilde lam upsilon xBar (γ l) a -
              meritMaxFun F xTilde lam upsilon xBar (γ l) b| +
              |r l * (‖a - z l‖ - ‖b - z l‖)| := abs_add_le _ _
        _ ≤ K₁ * ‖a - b‖ + 1 * ‖a - b‖ := by
            rw [abs_mul, abs_of_pos (hr_pos l)]
            exact add_le_add hm (mul_le_mul hr_le_one hn (abs_nonneg _) zero_le_one)
        _ = tau * ‖a - b‖ := by dsimp [tau]; ring
    have hg_minOn : IsMinOn g_l Ω (z l) := by
      intro x hx
      simpa [g_l] using hz_min l x hx
    have hpen_min : IsLocalMin (fun x ↦ g_l x + tau * Metric.infDist x Ω) (z l) :=
      hg_lip.isLocalMin_add_mul_infDist (hzΩ l) hg_minOn.isLocalMinOn le_rfl
    have hfermat : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ ((g_l x + tau * Metric.infDist x Ω : ℝ) : EReal)) (z l) := by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
      exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        (hpen_min.mono fun _ hx ↦ EReal.coe_le_coe_iff.2 hx)
    let terms : Fin 3 → H → ℝ := ![
      fun x ↦ meritMaxFun F xTilde lam upsilon xBar (γ l) x,
      fun x ↦ r l * ‖x - z l‖,
      fun x ↦ tau * Metric.infDist x Ω]
    have hterms_lip : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        VariationalAnalysis.IsLocallyLipschitzAt (terms k) (z l) := by
      intro k _
      fin_cases k
      · exact ⟨K₁, isLocallyLipschitzWithAt_of_ball hK₁_nn (half_pos hR_pos)
          (hball_sub l hl) (hmerit_ball_lip (γ l))⟩
      · exact isLocallyLipschitzAt_const_mul (r l) (isLocallyLipschitzAt_norm_sub (z l) (z l))
      · have hinf : VariationalAnalysis.IsLocallyLipschitzAt
            (fun x : H ↦ Metric.infDist x Ω) (z l) :=
          ⟨1, by
            rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
            refine ⟨zero_le_one, Set.univ, Filter.univ_mem, fun a _ b _ ↦ ?_⟩
            rw [one_mul, abs_le]
            refine ⟨?_, ?_⟩
            · have h := Metric.infDist_le_infDist_add_dist (x := b) (y := a) (s := Ω)
              rw [dist_eq_norm, norm_sub_rev] at h
              linarith
            · have h := Metric.infDist_le_infDist_add_dist (x := a) (y := b) (s := Ω)
              rw [dist_eq_norm] at h
              linarith⟩
        exact isLocallyLipschitzAt_const_mul tau hinf
    have hsum_eq : (fun x ↦ ((g_l x + tau * Metric.infDist x Ω : ℝ) : EReal)) =
        fun x ↦ ((∑ k : Fin 3, terms k x : ℝ) : EReal) := by
      ext x
      simp [g_l, terms, Fin.sum_univ_three, add_assoc]
    rw [hsum_eq] at hfermat
    obtain ⟨w3, hw3_mem, hw3_sum⟩ := exists_mem_of_mem_finset_sum (Finset.univ : Finset (Fin 3))
      (innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt
        (Finset.univ : Finset (Fin 3)) hterms_lip hfermat)
    rw [Fin.sum_univ_three] at hw3_sum
    have hω_mem : w3 0 ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ (meritMaxFun F xTilde lam upsilon xBar (γ l) x : EReal)) (z l) :=
      hw3_mem 0 (Finset.mem_univ 0)
    have hu_tilde_mem : w3 1 ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ ((r l * ‖x - z l‖ : ℝ) : EReal)) (z l) :=
      hw3_mem 1 (Finset.mem_univ 1)
    have hv_tilde_mem : w3 2 ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ ((tau * Metric.infDist x Ω : ℝ) : EReal)) (z l) :=
      hw3_mem 2 (Finset.mem_univ 2)
    simp_rw [EReal.coe_mul] at hu_tilde_mem hv_tilde_mem
    rw [VariationalAnalysis.innerLimitingSubdiff_smul_of_pos (hr_pos l),
      VariationalAnalysis.innerLimitingSubdiff_norm_sub_self_eq_closedBall,
      Set.mem_smul_set] at hu_tilde_mem
    obtain ⟨u_unit, hu_unit_ball, hu_tilde_eq⟩ := hu_tilde_mem
    have hu_tilde_norm : ‖w3 1‖ ≤ r l := by
      rw [← hu_tilde_eq, norm_smul, Real.norm_of_nonneg (hr_pos l).le]
      have hu1 : ‖u_unit‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu_unit_ball
      nlinarith [hr_pos l]
    rw [VariationalAnalysis.innerLimitingSubdiff_smul_of_pos htau_pos,
      innerLimitingSubdiff_infDist_eq_inter_closedBall hΩ ⟨xTilde, hxTilde⟩ (hzΩ l),
      Set.mem_smul_set] at hv_tilde_mem
    obtain ⟨v_unit, ⟨hv_norm, hv_ball⟩, hv_tilde_eq⟩ := hv_tilde_mem
    have hv_tilde_in : w3 2 ∈ VariationalAnalysis.innerLimitingNormalCone Ω (z l) ∩
        Metric.closedBall 0 tau := by
      rw [← hv_tilde_eq]
      refine ⟨VariationalAnalysis.smul_mem_innerLimitingNormalCone htau_pos.le hv_norm, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg htau_pos.le]
      have hv1 : ‖v_unit‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
      nlinarith
    obtain ⟨α, β, u, hαβ_nn, hαβ_sum, hβ_comp, hu_mem, hω_eq⟩ :=
      subdiff_meritMaxFun_decomp (fun i ↦ ⟨K, hF_lip_z l hl i⟩) hω_mem
    refine ⟨α, β, u, w3 1, w3 2, hαβ_nn, hαβ_sum, hβ_comp, hu_mem,
      fun i ↦ norm_le_of_isLocallyLipschitzWithAt_of_mem_innerLimitingSubdiff
        (hF_lip_z l hl i) (hu_mem i),
      hu_tilde_norm, hv_tilde_in, ?_⟩
    rw [← hω_eq, ← hw3_sum]
  let α : ℕ → ι → ℝ := fun l ↦ if hl : l ≥ L₀ then (hstep_l l hl).choose else fun _ ↦ 0
  let β : ℕ → ι → ℝ := fun l ↦
    if hl : l ≥ L₀ then (hstep_l l hl).choose_spec.choose else fun _ ↦ 0
  let u : ℕ → ι → H := fun l ↦
    if hl : l ≥ L₀ then (hstep_l l hl).choose_spec.choose_spec.choose else fun _ ↦ 0
  let u_tilde : ℕ → H := fun l ↦
    if hl : l ≥ L₀ then (hstep_l l hl).choose_spec.choose_spec.choose_spec.choose else 0
  let v_tilde : ℕ → H := fun l ↦
    if hl : l ≥ L₀ then (hstep_l l hl).choose_spec.choose_spec.choose_spec.choose_spec.choose else 0
  have hstep_prop : ∀ l ≥ L₀,
      (∀ i, 0 ≤ α l i ∧ 0 ≤ β l i) ∧
      ∑ i, (α l i + β l i) = 1 ∧
      (∀ i, β l i * (regExcess F xTilde (z l) i -
        meritMaxFun F xTilde lam upsilon xBar (γ l) (z l)) = 0) ∧
      (∀ i, u l i ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (F x i : EReal)) (z l)) ∧
      (∀ i, ‖u l i‖ ≤ K) ∧
      ‖u_tilde l‖ ≤ r l ∧
      v_tilde l ∈ VariationalAnalysis.innerLimitingNormalCone Ω (z l) ∩ Metric.closedBall 0 tau ∧
      ∑ i, (α l i + β l i) • u l i +
        ∑ i, (2 * lam * α l i * upsilon i) • (z l - xTilde) + u_tilde l + v_tilde l = 0 := by
    intro l hl
    simpa only [α, β, u, u_tilde, v_tilde, hl, ↓reduceDIte] using
      (hstep_l l hl).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let S_ab : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1
  let S_u : Set (ι → H) := Set.univ.pi fun _ : ι ↦ Metric.closedBall (0 : H) K
  let S_v : Set H := Metric.closedBall (0 : H) tau
  have hS_comp : IsCompact (S_ab ×ˢ S_ab ×ˢ S_u ×ˢ S_v) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : H) K).prod
          (isCompact_closedBall (0 : H) tau)))
  let seq : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → H) × H :=
    fun k ↦ (α (k + L₀), β (k + L₀), u (k + L₀), v_tilde (k + L₀))
  have hseq_mem : ∀ k : ℕ, seq k ∈ S_ab ×ˢ S_ab ×ˢ S_u ×ˢ S_v := by
    intro k
    obtain ⟨hnn, hsum, _, _, hu_norm, _, hv_in, _⟩ := hstep_prop (k + L₀) (Nat.le_add_left L₀ k)
    refine ⟨fun i _ ↦ ⟨(hnn i).1, ?_⟩, fun i _ ↦ ⟨(hnn i).2, ?_⟩, fun i _ ↦ ?_, hv_in.2⟩
    · have hle := Finset.single_le_sum
        (fun j _ ↦ add_nonneg (hnn j).1 (hnn j).2) (Finset.mem_univ i)
      linarith [(hnn i).2]
    · have hle := Finset.single_le_sum
        (fun j _ ↦ add_nonneg (hnn j).1 (hnn j).2) (Finset.mem_univ i)
      linarith [(hnn i).1]
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hu_norm i
  obtain ⟨⟨alpha, beta, uBar, vBar⟩, ⟨halpha_mem, hbeta_mem, huBar_mem, hvBar_ball⟩,
    ψ, hψ_mono, hlim⟩ := hS_comp.tendsto_subseq hseq_mem
  let φ : ℕ → ℕ := fun k ↦ ψ k + L₀
  have hφ_ge : ∀ k : ℕ, L₀ ≤ φ k := fun k ↦ Nat.le_add_left L₀ (ψ k)
  have hφ_tendsto : Tendsto φ atTop atTop :=
    (tendsto_add_atTop_nat L₀).comp hψ_mono.tendsto_atTop
  have halpha_lim : ∀ i : ι, Tendsto (fun k ↦ α (φ k) i) atTop (nhds (alpha i)) := fun i ↦
    ((continuous_apply i).tendsto alpha).comp (continuous_fst.tendsto _ |>.comp hlim)
  have hbeta_lim : ∀ i : ι, Tendsto (fun k ↦ β (φ k) i) atTop (nhds (beta i)) := fun i ↦
    ((continuous_apply i).tendsto beta).comp
      (continuous_fst.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hlim))
  have hu_lim : ∀ i : ι, Tendsto (fun k ↦ u (φ k) i) atTop (nhds (uBar i)) := fun i ↦
    ((continuous_apply i).tendsto uBar).comp
      (continuous_fst.tendsto _ |>.comp
        (continuous_snd.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hlim)))
  have hv_lim : Tendsto (fun k ↦ v_tilde (φ k)) atTop (nhds vBar) :=
    continuous_snd.tendsto _ |>.comp
      (continuous_snd.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hlim))
  have hz_sub : Tendsto (fun k ↦ z (φ k)) atTop (nhds xBar) := hz_lim.comp hφ_tendsto
  have hu_tilde_sub : Tendsto (fun k ↦ u_tilde (φ k)) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hstep_prop (φ k) (hφ_ge k)).2.2.2.2.2.1) (hr_lim.comp hφ_tendsto)
  refine ⟨tau, alpha, beta, uBar, vBar, htau_pos,
    fun i ↦ ⟨(halpha_mem i (Set.mem_univ i)).1, (hbeta_mem i (Set.mem_univ i)).1⟩,
    ?_, fun i ↦ ?_, fun i ↦ ?_, ⟨?_, hvBar_ball⟩, ?_⟩
  · have hsum_lim : Tendsto (fun k ↦ ∑ i : ι, (α (φ k) i + β (φ k) i)) atTop
        (nhds (∑ i : ι, (alpha i + beta i))) :=
      tendsto_finset_sum_nhds Finset.univ fun i _ ↦ (halpha_lim i).add (hbeta_lim i)
    exact tendsto_nhds_unique hsum_lim
      (tendsto_const_nhds.congr fun k ↦ ((hstep_prop (φ k) (hφ_ge k)).2.1).symm)
  · have hF_cont_i : ContinuousAt (fun x ↦ F x i) xBar :=
      (VariationalAnalysis.isLocallyLipschitzAt_iff.1 (hF_lip i)).choose_spec.continuousAt
    have hF_sub_i : Tendsto (fun k ↦ F (z (φ k)) i) atTop (nhds (F xBar i)) :=
      hF_cont_i.tendsto.comp hz_sub
    have hprod_lim : Tendsto (fun k ↦ β (φ k) i * ((F (z (φ k)) i - F xTilde i) -
        meritMaxFun F xTilde lam upsilon xBar (γ (φ k)) (z (φ k)))) atTop
        (nhds (beta i * ((F xBar i - F xTilde i) - 0))) :=
      (hbeta_lim i).mul
        ((hF_sub_i.sub (tendsto_const_nhds (x := F xTilde i))).sub (hmerit_z_lim.comp hφ_tendsto))
    have hzero := tendsto_nhds_unique hprod_lim
      (tendsto_const_nhds.congr fun k ↦ by
        simpa only [regExcess_apply] using ((hstep_prop (φ k) (hφ_ge k)).2.2.1 i).symm)
    simpa only [sub_zero] using hzero
  · have hF_cont_i : ContinuousAt (fun x ↦ F x i) xBar :=
      (VariationalAnalysis.isLocallyLipschitzAt_iff.1 (hF_lip i)).choose_spec.continuousAt
    exact mem_innerLimitingSubdiff_of_tendsto_attentive (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (fun k ↦ (hstep_prop (φ k) (hφ_ge k)).2.2.2.1 i) hz_sub (hu_lim i)
      (by
        simp only [EReal.toReal_coe]
        exact (hF_cont_i.tendsto.comp hz_sub : Tendsto (fun k ↦ F (z (φ k)) i) atTop
          (nhds (F xBar i))))
  · have hv_unit_mem : ∀ k : ℕ, tau⁻¹ • v_tilde (φ k) ∈
        VariationalAnalysis.innerLimitingSubdiff
          (fun x ↦ (Metric.infDist x Ω : EReal)) (z (φ k)) := by
      intro k
      rw [innerLimitingSubdiff_infDist_eq_inter_closedBall hΩ ⟨xTilde, hxTilde⟩ (hzΩ (φ k))]
      obtain ⟨hv_n, hv_b⟩ := (hstep_prop (φ k) (hφ_ge k)).2.2.2.2.2.2.1
      refine ⟨VariationalAnalysis.smul_mem_innerLimitingNormalCone (inv_pos.2 htau_pos).le hv_n, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_pos.2 htau_pos).le, inv_mul_le_iff₀ htau_pos, mul_one]
      simpa [Metric.mem_closedBall, dist_zero_right] using hv_b
    have hv_unit_lim : tau⁻¹ • vBar ∈
        VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (Metric.infDist x Ω : EReal)) xBar :=
      mem_innerLimitingSubdiff_of_tendsto_attentive (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        hv_unit_mem hz_sub (hv_lim.const_smul tau⁻¹)
        (by
          simp only [EReal.toReal_coe]
          refine tendsto_const_nhds.congr fun k ↦ ?_
          rw [Metric.infDist_zero_of_mem hsol.mem, Metric.infDist_zero_of_mem (hzΩ (φ k))])
    rw [innerLimitingSubdiff_infDist_eq_inter_closedBall
      hΩ ⟨xTilde, hxTilde⟩ hsol.mem] at hv_unit_lim
    simpa [smul_smul, mul_inv_cancel₀ htau_pos.ne'] using
      VariationalAnalysis.smul_mem_innerLimitingNormalCone htau_pos.le hv_unit_lim.1
  · have hstat_lim : Tendsto (fun k ↦
        ∑ i, (α (φ k) i + β (φ k) i) • u (φ k) i +
          ∑ i, (2 * lam * α (φ k) i * upsilon i) • (z (φ k) - xTilde) +
          u_tilde (φ k) + v_tilde (φ k)) atTop
        (nhds (∑ i, (alpha i + beta i) • uBar i +
          ∑ i, (2 * lam * alpha i * upsilon i) • (xBar - xTilde) + 0 + vBar)) := by
      refine (((tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        ((halpha_lim i).add (hbeta_lim i)).smul (hu_lim i)).add
        (tendsto_finset_sum_nhds Finset.univ fun i _ ↦
          (((tendsto_const_nhds.mul (halpha_lim i)).mul tendsto_const_nhds).smul
            (hz_sub.sub tendsto_const_nhds)))).add hu_tilde_sub).add hv_lim
    have hzero := tendsto_nhds_unique hstat_lim
      (tendsto_const_nhds.congr fun k ↦ ((hstep_prop (φ k) (hφ_ge k)).2.2.2.2.2.2.2).symm)
    simpa only [add_zero] using hzero

/-- **Theorem `\ref{teoCO}` (`\eqref{lagr}`, Minkowski-sum set-membership formulation)**:
under the hypotheses of `exists_lagrange_multipliers_of_isRegParetoSol`, there exist `tau > 0`
and multipliers `alpha i ≥ 0`, `beta i ≥ 0` with `∑ i, (alpha i + beta i) = 1` and
`beta i * (F xBar i - F xTilde i) = 0` such that `0` belongs to the Minkowski sum
`∑ i, (alpha i + beta i) • ∂^M f_i(xBar) + {∑ i, (2 * lam * alpha i * upsilon i) • (xBar - xTilde)}`
`+ (N^M_Ω(xBar) ∩ Metric.closedBall 0 tau)`. -/
theorem zero_mem_lagrangian_sum_of_isRegParetoSol
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Fintype ι] [Nonempty ι] {Ω : Set H} (hΩ : IsClosed Ω)
    {F : H → ι → ℝ} (hF_dir : IsDirectionallyLipschitzVec F)
    {xBar : H} (hF_lip : ∀ i : ι, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ F x i) xBar)
    {xTilde : H} (hxTilde : xTilde ∈ Ω)
    {lam : ℝ} (hlam : 0 < lam)
    {upsilon : ι → ℝ} (hupsilon_pos : ∀ i : ι, 0 < upsilon i)
    (hupsilon_norm : ∑ i, upsilon i ^ 2 = 1)
    (hsol : IsRegParetoSol Ω F xTilde lam upsilon xBar) :
    ∃ (tau : ℝ) (alpha beta : ι → ℝ),
      0 < tau ∧
      (∀ i, 0 ≤ alpha i ∧ 0 ≤ beta i) ∧
      ∑ i, (alpha i + beta i) = 1 ∧
      (∀ i, beta i * (F xBar i - F xTilde i) = 0) ∧
      (0 : H) ∈
        (∑ i : ι, (alpha i + beta i) •
          VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (F x i : EReal)) xBar) +
        {∑ i : ι, (2 * lam * alpha i * upsilon i) • (xBar - xTilde)} +
        (VariationalAnalysis.innerLimitingNormalCone Ω xBar ∩ Metric.closedBall 0 tau) := by
  obtain ⟨tau, alpha, beta, u, v, htau, hnn, hsum, hcomp, hu, hv, hstat⟩ :=
    exists_lagrange_multipliers_of_isRegParetoSol hΩ hF_dir hF_lip hxTilde hlam hupsilon_pos
      hupsilon_norm hsol
  have hmem : ∑ i, (alpha i + beta i) • u i +
      ∑ i, (2 * lam * alpha i * upsilon i) • (xBar - xTilde) + v ∈
      (∑ i : ι, (alpha i + beta i) •
        VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (F x i : EReal)) xBar) +
      {∑ i : ι, (2 * lam * alpha i * upsilon i) • (xBar - xTilde)} +
      (VariationalAnalysis.innerLimitingNormalCone Ω xBar ∩ Metric.closedBall 0 tau) :=
    Set.add_mem_add (Set.add_mem_add
      (finset_sum_mem_sum Finset.univ fun i _ ↦ Set.smul_mem_smul_set (hu i))
      (Set.mem_singleton _)) hv
  rw [hstat] at hmem
  exact ⟨tau, alpha, beta, htau, hnn, hsum, hcomp, hmem⟩

end NecessaryConditions

/-! ### 4. Nontrivial Non-Vacuity Witness for Theorem `\ref{teoCO}` -/

section NonVacuityWitness

/-- **Nontrivial witness for Theorem `\ref{teoCO}` (`\eqref{lagr}`)**: on `H = ℝ`, `ι = Fin 2`,
`Ω = Set.Icc (-1 : ℝ) 1`, with `F x 0 = (x + 1)^2` and
`F x 1 = if 0 < x then realCbrt x else x^2 + x` (Example `\ref{exemplo3}`), `xTilde = 0`,
`xBar = -1 / 2`, `lam = 1`, and `upsilon = ![1 / Real.sqrt 2, 1 / Real.sqrt 2]`, `F` is globally
directionally Lipschitzian, fails local Lipschitz continuity at `0`, is locally Lipschitz around
`xBar = -1 / 2`, `xBar` is a regularized Pareto solution, and the KKT multiplier conclusion holds
with `alpha = ![1 / Real.sqrt 2, 1 - 1 / Real.sqrt 2]`, `beta = ![0, 0]`, `u = ![1, 0]`, `v = 0`. -/
theorem exists_nontrivial_teoCO_witness :
    let Ω : Set ℝ := Set.Icc (-1 : ℝ) 1
    let F : ℝ → Fin 2 → ℝ := fun x ↦
      ![(x + 1) ^ 2, if 0 < x then VariationalAnalysis.realCbrt x else x ^ 2 + x]
    let xTilde : ℝ := 0
    let xBar : ℝ := -1 / 2
    let lam : ℝ := 1
    let upsilon : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    IsClosed Ω ∧
    IsDirectionallyLipschitzVec F ∧
    ¬ VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ F x 1) 0 ∧
    (∀ i : Fin 2, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ F x i) xBar) ∧
    xTilde ∈ Ω ∧
    0 < lam ∧
    (∀ i : Fin 2, 0 < upsilon i) ∧
    (∑ i : Fin 2, upsilon i ^ 2 = 1) ∧
    IsRegParetoSol Ω F xTilde lam upsilon xBar ∧
    ∃ (tau : ℝ) (alpha beta : Fin 2 → ℝ) (u : Fin 2 → ℝ) (v : ℝ),
      0 < tau ∧
      (∀ i, 0 ≤ alpha i ∧ 0 ≤ beta i) ∧
      ∑ i, (alpha i + beta i) = 1 ∧
      (∀ i, beta i * (F xBar i - F xTilde i) = 0) ∧
      (∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (F x i : EReal)) xBar) ∧
      v ∈ VariationalAnalysis.innerLimitingNormalCone Ω xBar ∩ Metric.closedBall 0 tau ∧
      ∑ i, (alpha i + beta i) • u i +
        ∑ i, (2 * lam * alpha i * upsilon i) • (xBar - xTilde) + v = 0 := by
  dsimp only
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ge_one : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  let f₂ : ℝ → ℝ := fun x ↦ if 0 < x then VariationalAnalysis.realCbrt x else x ^ 2 + x
  have hf₂_mono : ∀ a b : ℝ, (-1 / 2 : ℝ) ≤ a → a ≤ b → f₂ a ≤ f₂ b := by
    intro a b ha hab
    dsimp [f₂]
    split_ifs with ha0 hb0 hb0
    · exact VariationalAnalysis.strictMono_realCbrt.monotone hab
    · linarith
    · have hcbrt : 0 ≤ VariationalAnalysis.realCbrt b := by
        simpa using VariationalAnalysis.strictMono_realCbrt.monotone hb0.le
      nlinarith
    · nlinarith
  have hf₂_cont : Continuous f₂ := by
    have heq : f₂ = fun x ↦ if x ≤ 0 then x ^ 2 + x else VariationalAnalysis.realCbrt x := by
      ext x
      dsimp [f₂]
      rcases le_or_gt x 0 with hx | hx
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hx),
          ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hx)]
    rw [heq]
    refine Continuous.if_le ((continuous_id.pow 2).add continuous_id)
      VariationalAnalysis.continuous_realCbrt continuous_id continuous_const ?_
    rintro x rfl
    simp
  have hquad_lip : ∀ c x : ℝ,
      VariationalAnalysis.IsLocallyLipschitzAt (fun z : ℝ ↦ (z - c) ^ 2) x := by
    intro c x
    simpa [Real.norm_eq_abs, sq_abs] using isLocallyLipschitzAt_norm_sq_sub c x
  have hnot_lip0 : ¬ VariationalAnalysis.IsLocallyLipschitzAt f₂ 0 := by
    intro hlip
    obtain ⟨K, _, U, hU, hlipU⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hlip
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let M : ℝ := max K 0 + 1
    have hM : 0 < M := by positivity
    let s : ℝ := min (min (1 / 2) (r / 2)) (1 / (2 * M))
    have hs_pos : 0 < s := lt_min (lt_min (by norm_num) (half_pos hr)) (by positivity)
    have hs_lt_one : s < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
    have hs3_le_s : s ^ 3 ≤ s := by
      calc s ^ 3 = s * s ^ 2 := by ring
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hs_pos.le
        _ = s := mul_one s
    have hs3_lt_r : s ^ 3 < r :=
      hs3_le_s.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr))
    have hs3_mem : s ^ 3 ∈ U := hball <| Metric.mem_ball.2 <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hs_pos 3)]; exact hs3_lt_r
    have hineq := hlipU (s ^ 3) hs3_mem 0 (hball (Metric.mem_ball_self hr))
    have hf₂_s3 : f₂ (s ^ 3) = s := by
      dsimp [f₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (pow_pos hs_pos 3) h),
        VariationalAnalysis.realCbrt_pow_three]
    have hf₂_0 : f₂ 0 = 0 := by simp [f₂]
    rw [hf₂_s3, hf₂_0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hs_pos,
      abs_of_pos (pow_pos hs_pos 3)] at hineq
    have hMs : M * s ≤ 1 / 2 := by
      calc M * s ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
        _ = 1 / 2 := by field_simp
    have hKs3 : K * s ^ 3 < s := by
      calc K * s ^ 3 ≤ M * s ^ 3 :=
            mul_le_mul_of_nonneg_right ((le_max_left K 0).trans (by dsimp [M]; linarith))
              (pow_nonneg hs_pos.le 3)
        _ = s * (s * (M * s)) := by ring
        _ < s * 1 := mul_lt_mul_of_pos_left (by nlinarith) hs_pos
        _ = s := mul_one s
    linarith
  have hf₂_lip_ne : ∀ x : ℝ, x ≠ 0 → VariationalAnalysis.IsLocallyLipschitzAt f₂ x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have heq : f₂ =ᶠ[𝓝 x] fun z : ℝ ↦ (z - (-1 / 2 : ℝ)) ^ 2 + (-1 / 4 : ℝ) := by
        filter_upwards [Iio_mem_nhds hneg] with y hy
        dsimp [f₂]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hy.le)]
        ring
      exact isLocallyLipschitzAt_of_eventuallyEq heq
        ((hquad_lip (-1 / 2) x).add (isLocallyLipschitzAt_const (-1 / 4) x))
    · have heq : f₂ =ᶠ[𝓝 x] VariationalAnalysis.realCbrt := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy
        dsimp [f₂]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
      exact isLocallyLipschitzAt_of_eventuallyEq heq
        (VariationalAnalysis.isLocallyLipschitzAt_realCbrt_of_ne_zero hpos.ne')
  have hdir : IsDirectionallyLipschitzVec
      (fun x : ℝ ↦ (![(x + 1) ^ 2, f₂ x] : Fin 2 → ℝ)) := by
    rw [isDirectionallyLipschitzVec_iff]
    intro x
    rw [isDirectionallyLipschitzVecAt_iff]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have h0 : (fun z : ℝ ↦ (((z + 1) ^ 2 : ℝ) : EReal)) =
          fun z : ℝ ↦ (((z - (-1 : ℝ)) ^ 2 : ℝ) : EReal) := by
        ext z
        exact EReal.coe_eq_coe_iff.2 (by ring)
      rw [h0]
      exact (hquad_lip (-1) x).isDirectionallyLipschitzAt_coe
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases eq_or_ne x 0 with rfl | hx
      · refine ⟨-1, ?_⟩
        rw [VariationalAnalysis.isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le]
        refine ⟨Eventually.of_forall fun _ ↦ hf₂_cont.continuousAt.lowerSemicontinuousAt,
          by norm_num, 1 / 8, by norm_num, 0, fun v hv z hz _ t ht ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv hz
        have hv_neg : v < -7 / 8 := by linarith
        have hv_lo : -9 / 8 < v := by linarith
        have hstep : z + t • v ≤ z := by rw [smul_eq_mul]; nlinarith [ht.1]
        have hge : (-1 / 2 : ℝ) ≤ z + t • v := by rw [smul_eq_mul]; nlinarith [ht.1, ht.2]
        linarith [hf₂_mono (z + t • v) z hge hstep]
      · exact (hf₂_lip_ne x hx).isDirectionallyLipschitzAt_coe
  have hlip_xBar : ∀ i : Fin 2, VariationalAnalysis.IsLocallyLipschitzAt
      (fun x : ℝ ↦ (![(x + 1) ^ 2, f₂ x] : Fin 2 → ℝ) i) (-1 / 2) := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have h0 : (fun x : ℝ ↦ (x + 1) ^ 2) = fun x : ℝ ↦ (x - (-1 : ℝ)) ^ 2 := by
        ext x; ring
      rw [h0]
      exact hquad_lip (-1) (-1 / 2)
    · simpa using hf₂_lip_ne (-1 / 2) (by norm_num)
  have hups_norm :
      ∑ i : Fin 2, (![1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ) i ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hsqrt_pos.ne']
    nlinarith
  have hsol : IsRegParetoSol (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (![(x + 1) ^ 2, f₂ x] : Fin 2 → ℝ))
      0 1 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] (-1 / 2) := by
    rw [isRegParetoSol_iff, Multiobjective.isEfficient_iff, mem_regFeasibleSet_iff]
    refine ⟨⟨⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩, fun x hx hlt ↦ ?_⟩
    · fin_cases i
      · simp [regExcess_apply]; norm_num
      · simp [regExcess_apply, f₂]; norm_num
    · rw [mem_regFeasibleSet_iff] at hx
      have hx0 : x ≤ 0 := by
        have h0 := hx.2 0
        simp only [regExcess_apply, Matrix.cons_val_zero, zero_add, one_pow] at h0
        nlinarith
      rw [Pi.lt_def] at hlt
      rcases hlt with ⟨hle, i₀, hlt_i⟩
      set c : ℝ := 1 / Real.sqrt 2
      have hc_pos : 0 < c := div_pos zero_lt_one hsqrt_pos
      have hc_le_one : c ≤ 1 := (div_le_one hsqrt_pos).2 hsqrt_ge_one
      have h0 := hle 0
      simp only [regObjective_apply, Matrix.cons_val_zero, Real.norm_eq_abs,
        sq_abs, sub_zero, one_mul] at h0
      change (x + 1) ^ 2 + x ^ 2 * c ≤ (-1 / 2 + 1) ^ 2 + (-1 / 2) ^ 2 * c at h0
      have h1 := hle 1
      have hneg_half : ¬ (0 : ℝ) < -1 / 2 := not_lt.2 (by norm_num)
      simp only [regObjective_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, f₂,
        not_lt.2 hx0, hneg_half, ite_false, Real.norm_eq_abs, sq_abs, sub_zero, one_mul] at h1
      change x ^ 2 + x + x ^ 2 * c ≤ (-1 / 2) ^ 2 + (-1 / 2) + (-1 / 2) ^ 2 * c at h1
      have hsub0 : (x + 1) ^ 2 + x ^ 2 * c =
          ((-1 / 2 + 1) ^ 2 + (-1 / 2) ^ 2 * c) +
            (x + 1 / 2) * ((1 + c) * (x + 1 / 2) + (1 - c)) := by ring
      have hfac0 : (x + 1 / 2) * ((1 + c) * (x + 1 / 2) + (1 - c)) ≤ 0 := by
        rw [hsub0] at h0
        exact (add_le_iff_nonpos_right _).1 h0
      have hle_half : x ≤ -1 / 2 := by
        by_contra hgt
        push Not at hgt
        have hpos_fac : 0 < (x + 1 / 2) * ((1 + c) * (x + 1 / 2) + (1 - c)) :=
          mul_pos (by linarith) (by nlinarith)
        exact not_le.2 hpos_fac hfac0
      have hsub1 : x ^ 2 + x + x ^ 2 * c =
          ((-1 / 2) ^ 2 + (-1 / 2) + (-1 / 2) ^ 2 * c) +
            (x + 1 / 2) * ((1 + c) * (x + 1 / 2) - c) := by ring
      have hfac1 : (x + 1 / 2) * ((1 + c) * (x + 1 / 2) - c) ≤ 0 := by
        rw [hsub1] at h1
        exact (add_le_iff_nonpos_right _).1 h1
      have hx_eq : x = -1 / 2 := by
        by_contra hne
        have hlt_half : x < -1 / 2 := lt_of_le_of_ne hle_half hne
        have hpos_fac : 0 < (x + 1 / 2) * ((1 + c) * (x + 1 / 2) - c) :=
          mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
        exact not_le.2 hpos_fac hfac1
      subst hx_eq
      fin_cases i₀ <;> exact lt_irrefl _ hlt_i
  refine ⟨isClosed_Icc, hdir, hnot_lip0, hlip_xBar,
    ⟨by norm_num, by norm_num⟩, zero_lt_one,
    fun i ↦ by fin_cases i <;> simp [hsqrt_pos], hups_norm, hsol, ?_⟩
  refine ⟨1, ![1 / Real.sqrt 2, 1 - 1 / Real.sqrt 2], ![0, 0], ![1, 0], 0,
    zero_lt_one, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨div_nonneg zero_le_one hsqrt_pos.le, le_rfl⟩
    · refine ⟨sub_nonneg.2 ((div_le_one hsqrt_pos).2 hsqrt_ge_one), le_rfl⟩
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · fin_cases i <;> simp
  · fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have heq0 : (fun x : ℝ ↦ (((x + 1) ^ 2 : ℝ) : EReal)) =
          fun x : ℝ ↦ (((id x + 1) ^ 2 : ℝ) : EReal) := rfl
      rw [heq0, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
          ((contDiff_id.add contDiff_const).pow 2).contDiffAt,
        Set.mem_singleton_iff]
      apply ContinuousLinearMap.ext
      intro v
      simp [innerSL_apply_apply]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have heq1 : (fun x : ℝ ↦ (f₂ x : EReal)) =ᶠ[𝓝 (-1 / 2 : ℝ)]
          fun x : ℝ ↦ ((id x ^ 2 + id x : ℝ) : EReal) := by
        filter_upwards [Iio_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with y hy
        dsimp [f₂]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hy.le)]
        rfl
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        limitingSubdiff_congr_nhds heq1,
        VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
          ((contDiff_id.pow 2).add contDiff_id).contDiffAt,
        Set.mem_singleton_iff]
      apply ContinuousLinearMap.ext
      intro v
      simp only [map_zero, zero_apply, id_eq, fderiv_eq_smul_deriv, differentiableAt_fun_id,
        DifferentiableAt.fun_pow, deriv_fun_add, deriv_fun_pow, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, smul_eq_mul, zero_eq_mul]
      right
      norm_num
  · refine ⟨VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
      (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 ⟨by norm_num, by norm_num⟩), ?_⟩
    simp
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, add_zero, mul_one, mul_zero, sub_zero]
    field_simp [hsqrt_pos.ne']
    nlinarith

end NonVacuityWitness

end Papers.arxiv_2511_16336
