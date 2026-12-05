module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Di Santi, "The Blueprints of
   Intelligence: A Functional-Topological Foundation for Perception and Representation",
   arXiv:2512.05089 (v7), https://arxiv.org/abs/2512.05089. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05089.PerceptualSet
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Monte Carlo Radius Estimation, Minimum-Distance Identification, and Online Saturation

Formalization of Section 5.2, Section 5.3, Section 5.4, Section 6.1, Section 6.3, Section 6.4
(including Algorithm 1), Appendix A.5, and Appendix A.6 of Eduardo Di Santi,
*"The Blueprints of Intelligence: A Functional–Topological Foundation for Perception and
Representation"*, `arXiv:2512.05089v7`.

## Main declarations

- `Papers.arxiv_2512_05089.empiricalRadius`: the empirical perceptual radius
  `r̂_n = max_{0 ≤ i < n} ‖x_i - x₀‖_∞` (defined via `Finset.sup'` for `n ≥ 1` and `0` at `n = 0`).
- `Papers.arxiv_2512_05089.empiricalRadius_succ`,
  `Papers.arxiv_2512_05089.monotone_empiricalRadius`,
  `Papers.arxiv_2512_05089.empiricalRadius_le_perceptualRadius`,
  `Papers.arxiv_2512_05089.IsEarlyWarningStep`: Section 6.4 Algorithm 1 online recurrence
  `r̂_{n+1} = max(r̂_n, ‖x_n - x₀‖_∞)`, monotonicity, upper bound `r̂_n ≤ r`, and early-warning
  variability detection `d_n > r̂_n + δ`.
- `Papers.arxiv_2512_05089.tendsto_empiricalRadius_of_dense_range`: deterministic convergence
  `r̂_n → r` whenever the observed trajectory `(x_i)` is dense in a bounded nonempty set `𝓜`.
- `Papers.arxiv_2512_05089.ae_tendsto_empiricalRadius_mc`: Theorem 5.1 & Appendix A.5
  (with continuity of `f` on `S ×ˢ Θ` and i.i.d. sampling), proving almost-sure convergence
  `r̂_n → r` for i.i.d. state-condition samples whose common law `ν` has dense support in `S ×ˢ Θ`.
- `Papers.arxiv_2512_05089.discontinuousGenerator_mc_counterexample`: genuine-carrier
  counterexample showing that without continuity of `(s, θ) ↦ f s θ`, atomless i.i.d. sampling
  with support equal to `[0, 1]` can yield `r̂_n = 0` almost surely for all `n` while `r = 1`
  (even when `𝓜` is a compact two-point subset of `C([0, T], ℝ)`).
- `Papers.arxiv_2512_05089.ae_tendsto_empiricalRadius_selfSupervised`: Proposition 5.3
  (Self-Supervised Radius Identification), recovering `r` almost surely purely from i.i.d. signal
  observations `(X_i)` whose law has dense support in `𝓜`.
- `Papers.arxiv_2512_05089.infDist_lt_iff_exists_mem_norm_sub_lt`,
  `Papers.arxiv_2512_05089.hausdorffDist_singleton_eq_perceptualRadius`,
  `Papers.arxiv_2512_05089.hausdorffDist_singleton_lt_iff_forall_mem_norm_sub_lt`:
  Proposition 5.2 & Appendix A.6 — minimum-distance recognition criterion via
  `Metric.infDist x 𝓜 < ε` alongside the characterization of when `d_H({x}, 𝓜) < ε` agrees vs.
  disagrees (plus the genuine two-point counterexample
  `hausdorffDist_singleton_ne_infDist_counterexample`).
- `Papers.arxiv_2512_05089.empiricalManifold`,
  `Papers.arxiv_2512_05089.perceptualRadius_empiricalManifold`: accumulated empirical manifold
  `𝓜_n = {x_0, ..., x_{n-1}}` of Algorithm 1 and its radius identity.
- `Papers.arxiv_2512_05089.cosineDist`,
  `Papers.arxiv_2512_05089.cosineDist_eq_half_norm_sub_sq`,
  `Papers.arxiv_2512_05089.tendsto_cosineDist_zero_iff_tendsto`,
  `Papers.arxiv_2512_05089.norm_ofLp_le_norm`,
  `Papers.arxiv_2512_05089.norm_le_sqrt_mul_norm_ofLp`:
  Section 6.3 & Remark 6.1 (`the_geometry_of_intelligence.tex`) relating `ℓ_∞`, `ℓ_2`, and cosine
  distance on unit `ℓ₂`-normalized vectors in `ℝ^N`.

## Source correspondence

- Section 5.2 & Appendix A.5 (Theorem 5.1):
  `empiricalRadius`, `tendsto_empiricalRadius_of_dense_range`, `ae_tendsto_empiricalRadius_mc`,
  `discontinuousGenerator_mc_counterexample`.
- Section 5.3 & Appendix A.6 (Proposition 5.2):
  `infDist_lt_iff_exists_mem_norm_sub_lt`, `hausdorffDist_singleton_eq_perceptualRadius`,
  `hausdorffDist_singleton_ne_infDist_counterexample`.
- Section 5.4 (Proposition 5.3):
  `ae_tendsto_empiricalRadius_selfSupervised`.
- Section 6.1, Section 6.3 (Remark 6.1) & Section 6.4 (Algorithm 1):
  `empiricalRadius_zero`, `empiricalRadius_succ`, `monotone_empiricalRadius`,
  `empiricalRadius_le_perceptualRadius`, `IsEarlyWarningStep`, `empiricalManifold`,
  `perceptualRadius_empiricalManifold`, `cosineDist`, `cosineDist_eq_half_norm_sub_sq`,
  `tendsto_cosineDist_zero_iff_tendsto`, `norm_ofLp_le_norm`, `norm_le_sqrt_mul_norm_ofLp`.

See `README.md#formalization-notes` for discussion of the Theorem 5.1 continuity/sampling
hypotheses and the Proposition 5.2 Hausdorff vs. infimum distance distinction.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_05089

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped RealInnerProductSpace ENNReal

/-! ### 1. Empirical perceptual radius and Algorithm 1 online recurrence -/

/-- Empirical perceptual radius `r̂_n = max_{0 ≤ i < n} ‖x_i - x₀‖` of the first `n` observed
realizations `x : ℕ → E` relative to a reference `x₀ : E` (`0` when `n = 0`, matching `r̂_0 = 0`).
-/
def empiricalRadius {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) (x₀ : E) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (empiricalRadius x x₀ n) ‖x n - x₀‖

/-- Base value `empiricalRadius x x₀ 0 = 0` at initialization. -/
@[simp]
theorem empiricalRadius_zero {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) (x₀ : E) :
    empiricalRadius x x₀ 0 = 0 := by
  rfl

/-- Online update rule for the empirical perceptual radius:
`r̂_{n+1} = max(r̂_n, ‖x_n - x₀‖)`. -/
@[simp]
theorem empiricalRadius_succ {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) (x₀ : E) (n : ℕ) :
    empiricalRadius x x₀ (n + 1) = max (empiricalRadius x x₀ n) ‖x n - x₀‖ := by
  rfl

/-- One-sample empirical perceptual radius `empiricalRadius x x₀ 1 = ‖x 0 - x₀‖`. -/
theorem empiricalRadius_one {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) (x₀ : E) :
    empiricalRadius x x₀ 1 = ‖x 0 - x₀‖ := by
  simp [empiricalRadius_succ]

/-- Equivalence between the recursive definition of `empiricalRadius` and the closed-form maximum
`max_{0 ≤ i < n} ‖x_i - x₀‖` (`Finset.sup'`) for `n ≥ 1`. -/
theorem empiricalRadius_eq_sup'_range {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (x₀ : E) {n : ℕ} (hn : 0 < n) :
    empiricalRadius x x₀ n =
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') (fun i ↦ ‖x i - x₀‖) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    rw [empiricalRadius_succ, ih hm]
    simp [Finset.range_add_one, Finset.sup'_insert, max_comm]

/-- Nonnegativity `0 ≤ r̂_n` for all `n : ℕ`. -/
theorem empiricalRadius_nonneg {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (x₀ : E) (n : ℕ) :
    0 ≤ empiricalRadius x x₀ n := by
  induction n with
  | zero => simp
  | succ _ ih => exact le_trans ih (le_max_left _ _)

/-- The empirical radius sequence `n ↦ r̂_n` is monotonically non-decreasing. -/
theorem monotone_empiricalRadius {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (x₀ : E) :
    Monotone (empiricalRadius x x₀) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- Every observed sample index `i < n` satisfies `‖x i - x₀‖ ≤ r̂_n`. -/
theorem norm_sub_le_empiricalRadius {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (x₀ : E) {i n : ℕ} (hin : i < n) :
    ‖x i - x₀‖ ≤ empiricalRadius x x₀ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i) hin
  rw [empiricalRadius_eq_sup'_range x x₀ hn]
  exact Finset.le_sup' (fun k ↦ ‖x k - x₀‖) (Finset.mem_range.mpr hin)

/-- If all samples `x i` belong to a bounded set `M`, then `r̂_n ≤ perceptualRadius M x₀` for every
`n : ℕ`. -/
theorem empiricalRadius_le_perceptualRadius {E : Type*} [SeminormedAddCommGroup E]
    {M : Set E} (hM : Bornology.IsBounded M) {x : ℕ → E} (hx : ∀ i, x i ∈ M)
    (x₀ : E) (n : ℕ) :
    empiricalRadius x x₀ n ≤ perceptualRadius M x₀ := by
  induction n with
  | zero => exact perceptualRadius_nonneg_of_isBounded hM x₀
  | succ n ih =>
    rw [empiricalRadius_succ]
    exact max_le ih (norm_sub_le_perceptualRadius hM (hx n))

/-- Early-warning detection predicate: step `n` flags new variability above threshold `δ` when
`‖x n - x₀‖ > empiricalRadius x x₀ n + δ`. -/
def IsEarlyWarningStep {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (x₀ : E) (δ : ℝ) (n : ℕ) : Prop :=
  empiricalRadius x x₀ n + δ < ‖x n - x₀‖

@[simp, grind =]
theorem isEarlyWarningStep_iff {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {x₀ : E} {δ : ℝ} {n : ℕ} :
    IsEarlyWarningStep x x₀ δ n ↔ empiricalRadius x x₀ n + δ < ‖x n - x₀‖ := by
  rfl

/-- Once `empiricalRadius x x₀ n₀` is within `δ` of `perceptualRadius M x₀`, no subsequent valid
realization `x n ∈ M` (`n ≥ n₀`) can trigger an early-warning jump of size `δ`. -/
theorem not_isEarlyWarningStep_of_saturated {E : Type*} [SeminormedAddCommGroup E]
    {M : Set E} (hM : Bornology.IsBounded M) {x : ℕ → E} (hx : ∀ i, x i ∈ M)
    {x₀ : E} {δ : ℝ} {n₀ n : ℕ} (hnn₀ : n₀ ≤ n)
    (hsat : perceptualRadius M x₀ - δ ≤ empiricalRadius x x₀ n₀) :
    ¬ IsEarlyWarningStep x x₀ δ n := by
  rw [isEarlyWarningStep_iff, not_lt]
  have hmono : empiricalRadius x x₀ n₀ ≤ empiricalRadius x x₀ n :=
    monotone_empiricalRadius x x₀ hnn₀
  have hbd : ‖x n - x₀‖ ≤ perceptualRadius M x₀ :=
    norm_sub_le_perceptualRadius hM (hx n)
  linarith

/-- Empirical perceptual manifold `𝓜_n = { x_0, ..., x_{n-1} }` accumulated from the first `n`
observed realizations. -/
def empiricalManifold {E : Type*} (x : ℕ → E) (n : ℕ) : Set E :=
  x '' ↑(Finset.range n)

@[simp]
theorem empiricalManifold_zero {E : Type*} (x : ℕ → E) :
    empiricalManifold x 0 = ∅ := by
  simp [empiricalManifold]

/-- Incremental insertion update `𝓜_{n+1} = insert (x n) 𝓜_n` for `empiricalManifold`. -/
theorem empiricalManifold_succ {E : Type*} (x : ℕ → E) (n : ℕ) :
    empiricalManifold x (n + 1) = insert (x n) (empiricalManifold x n) := by
  rw [empiricalManifold, Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq]
  rfl

/-- On every positive step `n ≥ 1`, the online `empiricalRadius x x₀ n` equals the exact
`perceptualRadius (empiricalManifold x n) x₀` of the accumulated empirical manifold. -/
theorem perceptualRadius_empiricalManifold {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (x₀ : E) (n : ℕ) :
    perceptualRadius (empiricalManifold x n) x₀ = empiricalRadius x x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [empiricalManifold_succ, empiricalRadius_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [perceptualRadius_singleton]
    · have hne : (empiricalManifold x n).Nonempty := ⟨x 0, 0, by simp [hn], rfl⟩
      have hfin : (empiricalManifold x n).Finite := (Finset.finite_toSet _).image x
      have hbd : Bornology.IsBounded (empiricalManifold x n) := hfin.isCompact.isBounded
      have hbd' : Bornology.IsBounded (insert (x n) (empiricalManifold x n)) :=
        (hfin.insert (x n)).isCompact.isBounded
      apply le_antisymm
      · rw [perceptualRadius_le_iff (Set.insert_nonempty (x n) (empiricalManifold x n)) hbd']
        rintro y (rfl | hy)
        · exact le_max_right _ _
        · exact (norm_sub_le_perceptualRadius hbd hy).trans (by rw [ih]; exact le_max_left _ _)
      · refine max_le ?_ ?_
        · rw [← ih]
          exact perceptualRadius_mono (Set.subset_insert _ _) hne hbd' x₀
        · exact norm_sub_le_perceptualRadius hbd' (Set.mem_insert _ _)

/-! ### 2. Deterministic and Monte Carlo consistency -/

/-- **Deterministic Dense-Sampling Convergence Lemma**: if `M` is nonempty and bounded, every sample
`x i` lies in `M`, and `{x i : i ∈ ℕ}` is dense in `M` (`M ⊆ closure (Set.range x)`), then
`empiricalRadius x x₀ → perceptualRadius M x₀` as `n → ∞`. -/
theorem tendsto_empiricalRadius_of_dense_range {E : Type*} [SeminormedAddCommGroup E]
    {M : Set E} (hMne : M.Nonempty) (hMbd : Bornology.IsBounded M)
    {x : ℕ → E} (hx_mem : ∀ i, x i ∈ M) (hdense : M ⊆ closure (Set.range x)) (x₀ : E) :
    Tendsto (empiricalRadius x x₀) atTop (𝓝 (perceptualRadius M x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt_sup : perceptualRadius M x₀ - ε / 2 < sSup ((fun z ↦ ‖z - x₀‖) '' M) := by
    rw [← perceptualRadius_def]
    linarith
  obtain ⟨_, ⟨y, hyM, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup (hMne.image _) hlt_sup
  obtain ⟨_, ⟨i₀, rfl⟩, hyi₀⟩ := Metric.mem_closure_iff.mp (hdense hyM) (ε / 2) (half_pos hε)
  refine ⟨i₀ + 1, fun n hn ↦ ?_⟩
  have hle : empiricalRadius x x₀ n ≤ perceptualRadius M x₀ :=
    empiricalRadius_le_perceptualRadius hMbd hx_mem x₀ n
  have hlo1 : ‖x i₀ - x₀‖ ≤ empiricalRadius x x₀ n :=
    norm_sub_le_empiricalRadius x x₀ (Nat.lt_of_succ_le hn)
  have htri : ‖y - x₀‖ ≤ ‖y - x i₀‖ + ‖x i₀ - x₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (y - x i₀) (x i₀ - x₀)
  have hyi₀' : ‖y - x i₀‖ < ε / 2 := by simpa [dist_eq_norm] using hyi₀
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- Measurability of `ω ↦ empiricalRadius (fun i ↦ X i ω) x₀ n` for measurable random elements. -/
theorem measurable_empiricalRadius {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i)) (x₀ : E) (n : ℕ) :
    Measurable (fun ω ↦ empiricalRadius (fun i ↦ X i ω) x₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [empiricalRadius_succ]
    refine ih.max ?_
    exact ((continuous_id.sub continuous_const).norm).measurable.comp (hX n)

/-- Almost-sure density of an i.i.d. sequence in a second-countable topological space inside its
measure support `ν.support`. -/
theorem ae_subset_closure_range_of_isIIDSample {Ω Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {Zseq : ℕ → Ω → Z} {ν : Measure Z} {μ : Measure Ω}
    (hiid : IsIIDSample Zseq ν μ) :
    ∀ᵐ ω ∂μ, ν.support ⊆ closure (Set.range fun i ↦ Zseq i ω) := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis Z
  let Bpos : Set (Set Z) := {U ∈ B | 0 < ν U}
  have hBpos_count : Bpos.Countable := hB_count.mono fun _ hU ↦ hU.1
  have hae_all : ∀ᵐ ω ∂μ, ∀ U ∈ Bpos, ∃ i : ℕ, Zseq i ω ∈ U := by
    rw [eventually_countable_ball hBpos_count]
    intro U hU
    have hUopen : IsOpen U := hB_basis.isOpen hU.1
    exact hiid.ae_exists_mem_of_measure_pos hUopen.measurableSet hU.2
  filter_upwards [hae_all] with ω hω z hz
  rw [_root_.mem_closure_iff]
  intro V hVopen hzV
  obtain ⟨U, hUB, hzU, hUV⟩ := hB_basis.exists_subset_of_mem_open hzV hVopen
  have hUpos : 0 < ν U :=
    (Measure.mem_support_iff_forall z).mp hz U ((hB_basis.isOpen hUB).mem_nhds hzU)
  obtain ⟨i, hiU⟩ := hω U ⟨hUB, hUpos⟩
  exact ⟨Zseq i ω, hUV hiU, ⟨i, rfl⟩⟩

/-- Almost-sure consistency of the Monte Carlo empirical radius: let `S ×ˢ Θ` lie in a
second-countable state-condition space `σ × τ`, let `Z i = (s i, θ i)` be an i.i.d. sample sequence
on `(Ω, μ)` with marginal law `ν` concentrated on `S ×ˢ Θ` (`ν (S ×ˢ Θ)ᶜ = 0`) and dense support
(`S ×ˢ Θ ⊆ ν.support`), and assume `(s, θ) ↦ f s θ` is continuous on `S ×ˢ Θ` with bounded
perceptual set `perceptualSet f S Θ`. Then `empiricalRadius (fun i ↦ f (Z i ω).1 (Z i ω).2) x₀`
converges almost surely to `perceptualRadius (perceptualSet f S Θ) x₀` as `n → ∞`. -/
theorem ae_tendsto_empiricalRadius_mc
    {Ω σ τ : Type*} [MeasurableSpace Ω]
    [TopologicalSpace σ] [SecondCountableTopology σ] [MeasurableSpace σ] [OpensMeasurableSpace σ]
    [TopologicalSpace τ] [SecondCountableTopology τ] [MeasurableSpace τ] [OpensMeasurableSpace τ]
    {T : ℝ} {f : σ → τ → SignalSpace T} {S : Set σ} {Θ : Set τ}
    (hS_ne : S.Nonempty) (hΘ_ne : Θ.Nonempty)
    (hS_meas : MeasurableSet S) (hΘ_meas : MeasurableSet Θ)
    (hf_cont : ContinuousOn (Function.uncurry f) (S ×ˢ Θ))
    (hM_bd : Bornology.IsBounded (perceptualSet f S Θ))
    {Z : ℕ → Ω → σ × τ} {ν : Measure (σ × τ)} {μ : Measure Ω}
    (hiid : IsIIDSample Z ν μ)
    (hsupp_in : ν (S ×ˢ Θ)ᶜ = 0)
    (hsupp_dense : S ×ˢ Θ ⊆ ν.support)
    (x₀ : SignalSpace T) :
    ∀ᵐ ω ∂μ, Tendsto
      (empiricalRadius (fun i ↦ f (Z i ω).1 (Z i ω).2) x₀)
      atTop (𝓝 (perceptualRadius (perceptualSet f S Θ) x₀)) := by
  have hae_mem : ∀ᵐ ω ∂μ, ∀ i : ℕ, Z i ω ∈ S ×ˢ Θ := by
    rw [ae_all_iff]
    intro i
    have hmeas_prod : MeasurableSet (S ×ˢ Θ) := hS_meas.prod hΘ_meas
    have hnull : μ ((Z i) ⁻¹' (S ×ˢ Θ)ᶜ) = 0 := by
      rw [← Measure.map_apply (hiid.measurable i) hmeas_prod.compl, hiid.map_eq i]
      exact hsupp_in
    exact ae_iff.mpr hnull
  have hae_dense := ae_subset_closure_range_of_isIIDSample hiid
  filter_upwards [hae_mem, hae_dense] with ω hω_mem hω_dense
  have hx_mem : ∀ i : ℕ, f (Z i ω).1 (Z i ω).2 ∈ perceptualSet f S Θ := fun i ↦
    mem_perceptualSet_iff.mpr ⟨(Z i ω).1, (hω_mem i).1, (Z i ω).2, (hω_mem i).2, rfl⟩
  refine tendsto_empiricalRadius_of_dense_range
    (perceptualSet_nonempty f hS_ne hΘ_ne) hM_bd hx_mem ?_ x₀
  intro y hy
  rcases mem_perceptualSet_iff.mp hy with ⟨s, hs, θ, hθ, rfl⟩
  have hsθ : (s, θ) ∈ S ×ˢ Θ := ⟨hs, hθ⟩
  have hcl : (s, θ) ∈ closure (Set.range fun i ↦ Z i ω) := hω_dense (hsupp_dense hsθ)
  rw [_root_.mem_closure_iff]
  intro V hVopen hVmem
  have hnhdsW : Function.uncurry f ⁻¹' V ∈ 𝓝[S ×ˢ Θ] (s, θ) :=
    (hf_cont (s, θ) hsθ).preimage_mem_nhdsWithin (hVopen.mem_nhds hVmem)
  obtain ⟨U, hUnhds, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhdsW
  obtain ⟨U₀, hU₀sub, hU₀open, hsθU₀⟩ := _root_.mem_nhds_iff.mp hUnhds
  obtain ⟨_, hZU₀, ⟨i, rfl⟩⟩ := _root_.mem_closure_iff.mp hcl U₀ hU₀open hsθU₀
  have hiV : f (Z i ω).1 (Z i ω).2 ∈ V := hUsub ⟨hU₀sub hZU₀, hω_mem i⟩
  exact ⟨f (Z i ω).1 (Z i ω).2, hiV, ⟨i, rfl⟩⟩

/-- Almost-sure convergence of the self-supervised empirical radius on a compact nonempty signal
manifold `M ⊆ C([0, T], ℝ)` for an i.i.d. sequence `(X i)` with law `ν` concentrated on `M`
(`ν Mᶜ = 0`) and dense support (`M ⊆ ν.support`), without requiring knowledge of a governing
generator `f`. -/
theorem ae_tendsto_empiricalRadius_selfSupervised
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {M : Set (SignalSpace T)} (hM : IsCompact M) (hM_ne : M.Nonempty)
    [MeasurableSpace (SignalSpace T)] [BorelSpace (SignalSpace T)]
    {X : ℕ → Ω → SignalSpace T} {ν : Measure (SignalSpace T)} {μ : Measure Ω}
    (hiid : IsIIDSample X ν μ)
    (hsupp_in : ν Mᶜ = 0)
    (hsupp_dense : M ⊆ ν.support)
    (x₀ : SignalSpace T) :
    ∀ᵐ ω ∂μ, Tendsto (empiricalRadius (fun i ↦ X i ω) x₀)
      atTop (𝓝 (perceptualRadius M x₀)) := by
  have hae_mem : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω ∈ M := by
    rw [ae_all_iff]
    intro i
    have hnull : μ ((X i) ⁻¹' Mᶜ) = 0 := by
      rw [← Measure.map_apply (hiid.measurable i) hM.isClosed.measurableSet.compl, hiid.map_eq i]
      exact hsupp_in
    exact ae_iff.mpr hnull
  have hae_dense := ae_subset_closure_range_of_isIIDSample hiid
  filter_upwards [hae_mem, hae_dense] with ω hω_mem hω_dense
  exact tendsto_empiricalRadius_of_dense_range hM_ne hM.isBounded hω_mem
    (hsupp_dense.trans hω_dense) x₀

/-! ### 3. Counterexample to Monte Carlo consistency without generator continuity -/

/-- Discontinuous spike signal generator on `S = [0, 1]`, `Θ = {()}`: maps `s = 2⁻¹` to the
constant `1` signal in `C([0, T], ℝ)` and every `s ≠ 2⁻¹` to `0`, so the generated perceptual set
`{0, 1}` is compact in `C([0, T], ℝ)`. -/
def spikeSignalGenerator (T : ℝ) (s : ℝ) (_ : Unit) : SignalSpace T :=
  @ite _ (s = (2⁻¹ : ℝ)) (Classical.propDecidable _)
    (ContinuousMap.const (SignalTime T) 1) 0

/-- Counterexample showing that compactness of the perceptual set and full Lebesgue support of the
i.i.d. state-condition law do not suffice for almost-sure convergence of the empirical radius when
the generator `f` is discontinuous: on `[0, 1] × {()}`, `spikeSignalGenerator T` generates the
compact perceptual set `{0, 1}` of perceptual radius `1`, yet under i.i.d. uniform sampling on
`[0, 1]` the empirical radius equals `0` for all `n : ℕ` almost surely. -/
theorem discontinuousGenerator_mc_counterexample {T : ℝ} (hT : 0 ≤ T) :
    let S : Set ℝ := Set.Icc 0 1
    let Θ : Set Unit := Set.univ
    let f := spikeSignalGenerator T
    let ν₀ : Measure ℝ := volume.restrict S
    let ν : Measure (ℝ × Unit) := ν₀.map (fun s ↦ (s, ()))
    let μ : Measure (ℕ → ℝ × Unit) := Measure.infinitePi (Function.const ℕ ν)
    let Z : ℕ → (ℕ → ℝ × Unit) → ℝ × Unit := fun i ω ↦ ω i
    IsCompact (perceptualSet f S Θ) ∧
      IsIIDSample Z ν μ ∧
      ν (S ×ˢ Θ)ᶜ = 0 ∧
      S ×ˢ Θ ⊆ ν.support ∧
      perceptualRadius (perceptualSet f S Θ) 0 = 1 ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, empiricalRadius (fun i ↦ f (Z i ω).1 (Z i ω).2) 0 n = 0) ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (empiricalRadius (fun i ↦ f (Z i ω).1 (Z i ω).2) 0)
          atTop (𝓝 (perceptualRadius (perceptualSet f S Θ) 0))) := by
  intro S Θ f ν₀ ν μ Z
  have hprob_ν₀ : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hmeas_pair : Measurable (fun s : ℝ ↦ (s, ())) := measurable_id.prodMk measurable_const
  have hprob_ν : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hmeas_pair MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hiid : IsIIDSample Z ν μ := isIIDSample_eval_infinitePi ν
  have hprob_μ : IsProbabilityMeasure μ := hiid.isProbabilityMeasure_left
  have hne_time : Nonempty (SignalTime T) := nonempty_signalTime hT
  let oneSig : SignalSpace T := ContinuousMap.const (SignalTime T) 1
  have hM_eq : perceptualSet f S Θ = {(0 : SignalSpace T), oneSig} := by
    ext x
    simp only [mem_perceptualSet_iff, Θ, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, _, ⟨⟩, rfl⟩
      by_cases hs : s = (2⁻¹ : ℝ)
      · exact Or.inr (by simp [f, spikeSignalGenerator, hs, oneSig])
      · exact Or.inl (by simp [f, spikeSignalGenerator, hs])
    · rintro (rfl | rfl)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (), by simp [f, spikeSignalGenerator]⟩
      · exact ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, (), by simp [f, spikeSignalGenerator, oneSig]⟩
  have hM_comp : IsCompact (perceptualSet f S Θ) := by
    rw [hM_eq]
    exact isCompact_singleton.insert (0 : SignalSpace T)
  have hsupp_in : ν (S ×ˢ Θ)ᶜ = 0 := by
    have hpre : (fun s : ℝ ↦ (s, ())) ⁻¹' (S ×ˢ Θ)ᶜ = Sᶜ := by
      ext s
      simp [Θ]
    rw [Measure.map_apply hmeas_pair (isClosed_Icc.measurableSet.prod MeasurableSet.univ).compl,
      hpre]
    dsimp [ν₀]
    rw [Measure.restrict_apply isClosed_Icc.measurableSet.compl,
      Set.compl_inter_self, measure_empty]
  have hsupp_dense : S ×ˢ Θ ⊆ ν.support := by
    rintro ⟨s, ⟨⟩⟩ ⟨hsS, _⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rw [mem_nhds_prod_iff] at hU
    rcases hU with ⟨V₁, hV₁nhds, W₁, hW₁nhds, hVW⟩
    obtain ⟨V, hVV₁, hVopen, hsV⟩ := _root_.mem_nhds_iff.mp hV₁nhds
    have hW : () ∈ W₁ := mem_of_mem_nhds hW₁nhds
    have hsub : (fun x : ℝ ↦ (x, ())) ⁻¹' (V ×ˢ Set.univ) = V := by
      ext x
      simp
    have hpos : 0 < ν (V ×ˢ Set.univ) := by
      rw [Measure.map_apply hmeas_pair (hVopen.measurableSet.prod MeasurableSet.univ), hsub]
      dsimp [ν₀]
      rw [Measure.restrict_apply hVopen.measurableSet]
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hVopen s hsV
      let a : ℝ := max 0 (s - δ / 2)
      let b : ℝ := min 1 (s + δ / 2)
      have hab : a < b := by
        rcases hsS with ⟨hs0, hs1⟩
        simp only [a, b, lt_min_iff, max_lt_iff]
        refine ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hIoo_sub : Set.Ioo a b ⊆ V ∩ S := by
        intro y hy
        rcases hy with ⟨hya, hyb⟩
        have hy0 : 0 ≤ y := le_trans (le_max_left _ _) hya.le
        have hy1 : y ≤ 1 := le_trans hyb.le (min_le_left _ _)
        have hydist : dist y s < δ := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          have h1 : s - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hya
          have h2 : y < s + δ / 2 := lt_of_lt_of_le hyb (min_le_right _ _)
          constructor <;> linarith
        exact ⟨hball hydist, hy0, hy1⟩
      have hvol_pos : 0 < volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      exact lt_of_lt_of_le hvol_pos (measure_mono hIoo_sub)
    have hVW' : V ×ˢ Set.univ ⊆ U := by
      rintro ⟨x, ⟨⟩⟩ ⟨hxV, _⟩
      exact hVW ⟨hVV₁ hxV, hW⟩
    exact lt_of_lt_of_le hpos (measure_mono hVW')
  have hrad : perceptualRadius (perceptualSet f S Θ) 0 = 1 := by
    have hone_norm : ‖oneSig‖ = 1 := by
      apply le_antisymm
      · rw [ContinuousMap.norm_le _ zero_le_one]
        intro t
        simp [oneSig]
      · simp [oneSig]
    rw [hM_eq, perceptualRadius_def]
    have himg : (fun x : SignalSpace T ↦ ‖x - 0‖) '' {(0 : SignalSpace T), oneSig} = {0, 1} := by
      ext r
      simp [hone_norm]
    rw [himg, csSup_pair]
    exact max_eq_right zero_le_one
  have hae_ne_half : ∀ᵐ ω ∂μ, ∀ i : ℕ, (Z i ω).1 ≠ (2⁻¹ : ℝ) := by
    rw [ae_all_iff]
    intro i
    have hsing_meas : MeasurableSet ({((2⁻¹ : ℝ), ())} : Set (ℝ × Unit)) :=
      measurableSet_singleton _
    have hnull : μ ((Z i) ⁻¹' {((2⁻¹ : ℝ), ())}) = 0 := by
      rw [← Measure.map_apply (hiid.measurable i) hsing_meas, hiid.map_eq i,
        Measure.map_apply hmeas_pair hsing_meas]
      have hpre : (fun s : ℝ ↦ (s, ())) ⁻¹' {((2⁻¹ : ℝ), ())} = {(2⁻¹ : ℝ)} := by
        ext s
        simp
      rw [hpre]
      have hle0 : ν₀ {(2⁻¹ : ℝ)} ≤ volume {(2⁻¹ : ℝ)} := Measure.restrict_le_self _
      rw [Real.volume_singleton, nonpos_iff_eq_zero] at hle0
      exact hle0
    have hset : {ω : ℕ → ℝ × Unit | ¬ (Z i ω).1 ≠ (2⁻¹ : ℝ)} = (Z i) ⁻¹' {((2⁻¹ : ℝ), ())} := by
      ext ω
      cases hZ : Z i ω with
      | mk s u =>
        cases u
        simp [hZ]
    rw [ae_iff, hset]
    exact hnull
  have hae_zero : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      empiricalRadius (fun i ↦ f (Z i ω).1 (Z i ω).2) 0 n = 0 := by
    filter_upwards [hae_ne_half] with ω hω n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hne : (Z n ω).1 ≠ (2⁻¹ : ℝ) := hω n
      have hfn : f (Z n ω).1 (Z n ω).2 = 0 := by simp [f, spikeSignalGenerator, hne]
      simp [empiricalRadius_succ, ih, hfn]
  refine ⟨hM_comp, hiid, hsupp_in, hsupp_dense, hrad, hae_zero, ?_⟩
  intro hae_tendsto
  have hbot : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hae_zero, hae_tendsto] with ω h0 ht
    rw [hrad] at ht
    have ht0 : Tendsto (empiricalRadius (fun i ↦ f (Z i ω).1 (Z i ω).2) 0) atTop (𝓝 0) := by
      rw [funext h0]
      exact tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht0 ht
    norm_num at h01
  rw [ae_iff] at hbot
  simp [measure_univ] at hbot

/-! ### 4. Proposition 5.2: Distance minimization vs. `d_H` -/

/-- **Repaired Minimum-Distance Identification Criterion**:
for any nonempty perceptual set `𝓜 ⊆ E` in a seminormed space and any tolerance `ε : ℝ`,
`Metric.infDist x 𝓜 < ε` holds if and only if there exists an admissible realization `y ∈ 𝓜`
with `‖x - y‖ < ε`. -/
theorem infDist_lt_iff_exists_mem_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    {M : Set E} (hMne : M.Nonempty) (x : E) (ε : ℝ) :
    Metric.infDist x M < ε ↔ ∃ y ∈ M, ‖x - y‖ < ε := by
  simp_rw [Metric.infDist_lt_iff hMne, dist_eq_norm]

/-- On a compact nonempty perceptual manifold `𝓜`, `Metric.infDist x 𝓜` is attained at a closest
admissible realization `y* ∈ 𝓜`: `‖x - y*‖ = Metric.infDist x 𝓜`. -/
theorem exists_mem_norm_sub_eq_infDist {E : Type*} [SeminormedAddCommGroup E]
    {M : Set E} (hM : IsCompact M) (hMne : M.Nonempty) (x : E) :
    ∃ y ∈ M, ‖x - y‖ = Metric.infDist x M := by
  obtain ⟨y, hy, hed⟩ := hM.exists_infEDist_eq_edist hMne x
  refine ⟨y, hy, ?_⟩
  rw [Metric.infDist, hed, ← dist_edist, dist_eq_norm]

/-- **Exact Formula for Singleton-to-Set Hausdorff Distance**: for every nonempty bounded set `M`
in a normed space, `Metric.hausdorffDist {x} M = perceptualRadius M x = sup_{y ∈ M} ‖y - x‖`. -/
theorem hausdorffDist_singleton_eq_perceptualRadius {E : Type*} [NormedAddCommGroup E]
    {M : Set E} (hMne : M.Nonempty) (hMbd : Bornology.IsBounded M) (x : E) :
    Metric.hausdorffDist ({x} : Set E) M = perceptualRadius M x := by
  rw [Metric.hausdorffDist_comm, perceptualRadius_eq_hausdorffDist_singleton hMne hMbd x]

/-- Consequently, `Metric.hausdorffDist {x} M < ε` holds on a compact nonempty set `M` if and only
if **every** `y ∈ M` satisfies `‖x - y‖ < ε` (worst-case containment `M ⊆ ball x ε`), not merely
existence of one `y ∈ M`. -/
theorem hausdorffDist_singleton_lt_iff_forall_mem_norm_sub_lt {E : Type*} [NormedAddCommGroup E]
    {M : Set E} (hM : IsCompact M) (hMne : M.Nonempty) (x : E) (ε : ℝ) :
    Metric.hausdorffDist ({x} : Set E) M < ε ↔ ∀ y ∈ M, ‖x - y‖ < ε := by
  rw [hausdorffDist_singleton_eq_perceptualRadius hMne hM.isBounded x]
  obtain ⟨yStar, hyStar, hyMax⟩ := exists_mem_norm_sub_eq_perceptualRadius hM hMne x
  constructor
  · intro hlt y hy
    rw [norm_sub_rev]
    exact lt_of_le_of_lt (norm_sub_le_perceptualRadius hM.isBounded hy) hlt
  · intro hall
    rw [← hyMax, norm_sub_rev]
    exact hall yStar hyStar

/-- **Counterexample Distinguishing Singleton Hausdorff Distance from Point-to-Set Infimum
Distance**: on `SignalSpace T` (`T ≥ 0`), let `𝓜 = {0, 1}` (compact and nonempty) and let the
observed signal be `x = 0 ∈ 𝓜` with resolution `ε = 1 / 2 > 0`. Then `x` belongs to `𝓜` itself
(`Metric.infDist x 𝓜 = 0 < 1/2` and `∃ y ∈ 𝓜, ‖x - y‖_∞ < 1/2`), yet
`Metric.hausdorffDist {x} 𝓜 = 1 ≥ 1/2`, refuting both `d_H({x}, 𝓜) = inf_{y ∈ 𝓜} ‖x - y‖_∞`
and the `< ε` equivalence for `d_H({x}, 𝓜)`. -/
theorem hausdorffDist_singleton_ne_infDist_counterexample {T : ℝ} (hT : 0 ≤ T) :
    let oneSig : SignalSpace T := ContinuousMap.const (SignalTime T) 1
    let M : Set (SignalSpace T) := {0, oneSig}
    IsCompact M ∧ M.Nonempty ∧ (0 : SignalSpace T) ∈ M ∧
      Metric.infDist (0 : SignalSpace T) M = 0 ∧
      Metric.hausdorffDist ({(0 : SignalSpace T)} : Set (SignalSpace T)) M = 1 ∧
      Metric.infDist (0 : SignalSpace T) M < (1 / 2 : ℝ) ∧
      ¬ (Metric.hausdorffDist ({(0 : SignalSpace T)} : Set (SignalSpace T)) M < (1 / 2 : ℝ)) := by
  intro oneSig M
  have hne_time : Nonempty (SignalTime T) := nonempty_signalTime hT
  have hM_comp : IsCompact M := isCompact_singleton.insert 0
  have hM_ne : M.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  have h0_mem : (0 : SignalSpace T) ∈ M := Set.mem_insert 0 _
  have hinf : Metric.infDist (0 : SignalSpace T) M = 0 :=
    Metric.infDist_zero_of_mem h0_mem
  have hone_norm : ‖oneSig‖ = 1 := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro t
      simp [oneSig]
    · simp [oneSig]
  have hhaus : Metric.hausdorffDist ({(0 : SignalSpace T)} : Set (SignalSpace T)) M = 1 := by
    rw [hausdorffDist_singleton_eq_perceptualRadius hM_ne hM_comp.isBounded 0, perceptualRadius_def]
    have himg : (fun y : SignalSpace T ↦ ‖y - 0‖) '' M = {0, 1} := by
      ext r
      simp [M, hone_norm]
    rw [himg, csSup_pair]
    exact max_eq_right zero_le_one
  refine ⟨hM_comp, hM_ne, h0_mem, hinf, hhaus, by linarith, by linarith⟩

/-! ### 5. Remark 6.1: Cosine distance on `ℓ₂`-normalized vectors in `ℝ^N` -/

/-- Cosine distance `d_cos(u, v) = 1 - ⟪u, v⟫` on `EuclideanSpace ℝ (Fin N)` for `ℓ₂`-normalized
vectors. -/
def cosineDist {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  1 - ⟪u, v⟫

@[simp]
theorem cosineDist_self_of_norm_eq_one {N : ℕ} {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    cosineDist u u = 0 := by
  rw [cosineDist, real_inner_self_eq_norm_sq, hu, one_pow, sub_self]

/-- **Cosine-to-Euclidean Identity**: for `ℓ₂`-unit vectors `‖u‖₂ = ‖v‖₂ = 1` in `ℝ^N`,
`cosineDist u v = ‖u - v‖₂² / 2`, so cosine distance and Euclidean distance induce the exact same
metric topology, convergence, and compactness on the unit sphere `Metric.sphere 0 1`. -/
theorem cosineDist_eq_half_norm_sub_sq {N : ℕ} {u v : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cosineDist u v = ‖u - v‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, hu, hv, cosineDist]
  ring

/-- Nonnegativity and upper bound `0 ≤ cosineDist u v ≤ 2` for `ℓ₂`-unit vectors in `ℝ^N`. -/
theorem cosineDist_bounds_of_norm_eq_one {N : ℕ} {u v : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    0 ≤ cosineDist u v ∧ cosineDist u v ≤ 2 := by
  rw [cosineDist_eq_half_norm_sub_sq hu hv]
  refine ⟨by positivity, ?_⟩
  have htri : ‖u - v‖ ≤ 2 := by
    calc
      ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ = 2 := by rw [hu, hv]; norm_num
  have hsq : ‖u - v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (u - v)]
  linarith

/-- Equivalence of `ℓ_∞` and `ℓ_2` norms on `ℝ^N`: `‖z‖_∞ ≤ ‖z‖_2`. -/
theorem norm_ofLp_le_norm {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    ‖z.ofLp‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  have hsq : ‖z.ofLp i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Upper `ℓ_2`-by-`ℓ_∞` bound on `ℝ^N`: `‖z‖_2 ≤ √N * ‖z‖_∞`. -/
theorem norm_le_sqrt_mul_norm_ofLp {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    ‖z‖ ≤ Real.sqrt (N : ℝ) * ‖z.ofLp‖ := by
  have hsq : ‖z‖ ^ 2 ≤ (N : ℝ) * ‖z.ofLp‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin N, ‖z i‖ ^ 2 ≤ ∑ _i : Fin N, ‖z.ofLp‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z.ofLp i) 2
      _ = (N : ℝ) * ‖z.ofLp‖ ^ 2 := by simp
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg N),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- On the `ℓ_2` unit sphere, convergence in cosine distance `cosineDist (u i) v → 0` is
equivalent to norm convergence `u i → v`. -/
theorem tendsto_cosineDist_zero_iff_tendsto {ι : Type*} {F : Filter ι} {N : ℕ}
    {u : ι → EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin N)}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ‖v‖ = 1) :
    Tendsto (fun i ↦ cosineDist (u i) v) F (𝓝 0) ↔ Tendsto u F (𝓝 v) := by
  have heq : (fun i ↦ cosineDist (u i) v) = fun i ↦ ‖u i - v‖ ^ 2 / 2 := by
    funext i
    exact cosineDist_eq_half_norm_sub_sq (hu i) hv
  rw [heq]
  constructor
  · intro h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun i ↦ Real.sqrt (2 * (‖u i - v‖ ^ 2 / 2))) F (𝓝 (Real.sqrt (2 * 0))) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (h.const_mul 2)
    have hsimp : (fun i ↦ Real.sqrt (2 * (‖u i - v‖ ^ 2 / 2))) = fun i ↦ ‖u i - v‖ := by
      funext i
      rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (norm_nonneg _)]
    rw [hsimp] at h2
    simpa using h2
  · intro h
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    have hcont : Continuous (fun r : ℝ ↦ r ^ 2 / 2) := (continuous_pow 2).div_const 2
    have hcomp : Tendsto (fun i ↦ ‖u i - v‖ ^ 2 / 2) F (𝓝 ((0 : ℝ) ^ 2 / 2)) :=
      (hcont.continuousAt.tendsto).comp h
    simpa using hcomp

end Papers.arxiv_2512_05089

end
