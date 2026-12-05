module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrabet Becher, Maher Boudabra, Fathi
   Haggui, "A Numerical scheme to approximate the solution of the planar Skorokhod embedding
   problem", arXiv:2504.21531, https://arxiv.org/abs/2504.21531. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Weak Convergence and Almost Everywhere Convergence of Quantile Functions

This module formalizes the foundational quantile convergence results from Section 1 of Becher,
Boudabra, and Haggui (`arXiv:2504.21531`):

* Weak convergence of real probability measures in terms of pointwise convergence of cumulative
  distribution functions at continuity points (`WeaklyConvergesTo`), together with its
  equivalence to weak convergence in `ProbabilityMeasure ℝ`
  (`weaklyConvergesTo_iff_tendsto_probabilityMeasure`).
* The four basic Galois/order properties relating `MeasureTheory.Measure.quantile` and
  `MeasureTheory.Measure.upperQuantile`, plus the countability of `{u ∈ (0, 1) | q(u) < q⁺(u)}`
  (`countable_setOf_quantile_lt_upperQuantile`) and almost-everywhere equality `q = q⁺` on `(0, 1)`
  (`quantile_ae_eq_upperQuantile`).
* **Theorem 2** (`tendsto_quantile_ae_of_weaklyConvergesTo`): weak convergence `μ_n ⇒ μ` implies
  that the quantile functions `q_n` converge almost everywhere on `(0, 1)` to `q`, giving an
  explicit almost-sure Skorokhod realization `ξ_n = q_n(U) → q(U) = ξ` on `((0, 1), λ)`
  (`skorokhod_representation_of_weaklyConvergesTo`).
* **Theorem 5** (`tendsto_integral_abs_quantile_sub_of_bdd`): if `μ_n ⇒ μ` and `(q_n)` is
  uniformly bounded on `(0, 1)`, then `q_n → q` in `L¹(0, 1)`.

## Main declarations

* `Papers.«arxiv-2504.21531».WeaklyConvergesTo`
* `Papers.«arxiv-2504.21531».weaklyConvergesTo_iff_tendsto_probabilityMeasure`
* `Papers.«arxiv-2504.21531».countable_setOf_quantile_lt_upperQuantile`
* `Papers.«arxiv-2504.21531».quantile_ae_eq_upperQuantile`
* `Papers.«arxiv-2504.21531».tendsto_quantile_ae_of_weaklyConvergesTo`
* `Papers.«arxiv-2504.21531».skorokhod_representation_of_weaklyConvergesTo`
* `Papers.«arxiv-2504.21531».tendsto_integral_abs_quantile_sub_of_bdd`

## Source correspondence

Corresponds to `NumericalApproach.tex` (`arXiv:2504.21531`,
Section 1):
* Definition 1 (`WeaklyConvergesTo`)
* Properties (1)–(4) and `q = q⁺ (a.e.)` (`upperQuantile_lt_imp_lt_cdf`, `quantile_cdf_le`,
  `cdf_lt_imp_le_quantile`, `lt_quantile_imp_cdf_lt`, `quantile_ae_eq_upperQuantile`)
* Theorem 2 (`\label{clue theorem }`: `tendsto_quantile_ae_of_weaklyConvergesTo`)
* Theorem 5 (`\label{bounded quantile}`: `tendsto_integral_abs_quantile_sub_of_bdd`)
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2504_21531

/-! ### Weak convergence via cumulative distribution functions -/

/-- A sequence of real measures `(μ_n)` converges weakly to `μ` if `cdf (μ_n) x → cdf μ x` at
every continuity point `x` of `cdf μ` (Definition 1 of `arXiv:2504.21531`). -/
def WeaklyConvergesTo (μs : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ x : ℝ, ContinuousAt (cdf μ) x →
    Tendsto (fun n ↦ cdf (μs n) x) atTop (𝓝 (cdf μ x))

/-- Unfolding lemma for `WeaklyConvergesTo`. -/
lemma weaklyConvergesTo_def (μs : ℕ → Measure ℝ) (μ : Measure ℝ) :
    WeaklyConvergesTo μs μ ↔
      ∀ x : ℝ, ContinuousAt (cdf μ) x →
        Tendsto (fun n ↦ cdf (μs n) x) atTop (𝓝 (cdf μ x)) :=
  Iff.rfl

/-- For probability measures on `ℝ`, `WeaklyConvergesTo` coincides with weak convergence in
`ProbabilityMeasure ℝ` (Helly–Bray characterization). -/
theorem weaklyConvergesTo_iff_tendsto_probabilityMeasure
    (μs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    WeaklyConvergesTo μs μ ↔
      Tendsto (fun n ↦ (μs n).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure) :=
  (ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf
    (μs := fun n ↦ (μs n).toProbabilityMeasure) (μ := μ.toProbabilityMeasure)).symm

/-! ### Order and countability properties of `quantile` and `upperQuantile` -/

/-- Property (1): for `u < 1`, if `q⁺(u) < x` then `u < F(x)`. -/
theorem upperQuantile_lt_imp_lt_cdf (μ : Measure ℝ) {u x : ℝ} (hu : u < 1)
    (h : μ.upperQuantile u < x) : u < cdf μ x :=
  μ.lt_cdf_of_upperQuantile_lt hu h

/-- Property (2): `q(F(x)) ≤ x` whenever `0 < F(x)`. -/
theorem quantile_cdf_le (μ : Measure ℝ) {x : ℝ} (hx : 0 < cdf μ x) :
    μ.quantile (cdf μ x) ≤ x := by
  rw [μ.quantile_def]
  exact csInf_le (μ.bddBelow_setOf_le_cdf hx) (Set.mem_ofPred_eq.mpr le_rfl)

/-- Property (3): for `0 < u < 1`, if `F(x) < u` then `x ≤ q(u)`. -/
theorem cdf_lt_imp_le_quantile (μ : Measure ℝ) {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (h : cdf μ x < u) : x ≤ μ.quantile u := by
  by_contra hlt
  exact h.not_ge ((μ.quantile_le_iff hu0 hu1).mp (not_le.mp hlt).le)

/-- Property (4): for `0 < u < 1`, if `x < q(u)` then `F(x) < u`. -/
theorem lt_quantile_imp_cdf_lt (μ : Measure ℝ) {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (h : x < μ.quantile u) : cdf μ x < u := by
  by_contra hge
  exact h.not_ge ((μ.quantile_le_iff hu0 hu1).mpr (not_lt.mp hge))

/-- The set `{u ∈ (0, 1) | q(u) < q⁺(u)}` where the lower and upper quantiles differ is at most
countable, since `q` is monotone on `(0, 1)` and `q⁺(u) = q(u)` at every right-continuity point of
`q`. -/
theorem countable_setOf_quantile_lt_upperQuantile (μ : Measure ℝ) :
    {u : ℝ | u ∈ Ioo (0 : ℝ) 1 ∧ μ.quantile u < μ.upperQuantile u}.Countable := by
  refine (μ.monotoneOn_quantile.countable_not_continuousWithinAt (s := Ioo (0 : ℝ) 1)).mono ?_
  rintro u ⟨hu, hlt⟩
  simp only [Set.mem_ofPred_eq, hu, true_and]
  intro hcont
  have hrc : ContinuousWithinAt μ.quantile (Ioi u) u :=
    (continuousWithinAt_inter' (nhdsWithin_le_nhds (Ioo_mem_nhds hu.1 hu.2))).mp
      (hcont.mono inter_subset_right)
  exact hlt.ne (μ.upperQuantile_eq_quantile_of_continuousWithinAt hrc).symm

/-- The lower and upper quantile functions agree almost everywhere on `(0, 1)`. -/
theorem quantile_ae_eq_upperQuantile (μ : Measure ℝ) :
    μ.quantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] μ.upperQuantile := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(countable_setOf_quantile_lt_upperQuantile μ).ae_notMem volume] with u hu huIoo
  have hle := μ.quantile_le_upperQuantile huIoo.1 huIoo.2
  have hnotlt : ¬ μ.quantile u < μ.upperQuantile u := fun hlt ↦ hu ⟨huIoo, hlt⟩
  exact le_antisymm hle (not_lt.mp hnotlt)

/-! ### Theorem 2: Almost everywhere convergence of quantile functions -/

/-- At every `u ∈ (0, 1)` where `q(u) = q⁺(u)`, weak convergence `μ_n ⇒ μ` implies pointwise
convergence `q_n(u) → q(u)`. -/
theorem tendsto_quantile_at_of_quantile_eq_upperQuantile
    (μs : ℕ → Measure ℝ) (μ : Measure ℝ) (hw : WeaklyConvergesTo μs μ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (heq : μ.quantile u = μ.upperQuantile u) :
    Tendsto (fun n ↦ (μs n).quantile u) atTop (𝓝 (μ.quantile u)) := by
  have hdense : Dense {x : ℝ | ContinuousAt (cdf μ) x} := by
    simpa only [compl_ofPred, not_not] using ((cdf μ).mono.countable_not_continuousAt).dense_compl ℝ
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨x, ⟨hax, hxq⟩, hxcont⟩ :=
      hdense.inter_open_nonempty (Ioo a (μ.quantile u)) isOpen_Ioo (nonempty_Ioo.mpr ha)
    have hxu : cdf μ x < u := lt_quantile_imp_cdf_lt μ hu0 hu1 hxq
    filter_upwards [(hw x hxcont).eventually (eventually_lt_nhds hxu)] with n hn
    exact hax.trans_le (cdf_lt_imp_le_quantile (μs n) hu0 hu1 hn)
  · rw [heq] at hb
    obtain ⟨x, ⟨hqx, hxb⟩, hxcont⟩ :=
      hdense.inter_open_nonempty (Ioo (μ.upperQuantile u) b) isOpen_Ioo (nonempty_Ioo.mpr hb)
    have hux : u < cdf μ x := upperQuantile_lt_imp_lt_cdf μ hu1 hqx
    filter_upwards [(hw x hxcont).eventually (eventually_gt_nhds hux)] with n hn
    exact ((μs n).quantile_le_upperQuantile hu0 hu1).trans_lt
      (((μs n).upperQuantile_le_of_lt_cdf hu0 hn).trans_lt hxb)

/-- **Theorem 2** (`\label{clue theorem }` of `arXiv:2504.21531`): if `(μ_n)` converges weakly
to `μ`, then the quantile functions `q_n` converge almost everywhere on `(0, 1)` to `q`. -/
theorem tendsto_quantile_ae_of_weaklyConvergesTo
    (μs : ℕ → Measure ℝ) (μ : Measure ℝ) (hw : WeaklyConvergesTo μs μ) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n ↦ (μs n).quantile u) atTop (𝓝 (μ.quantile u)) := by
  have hae : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), μ.quantile u = μ.upperQuantile u :=
    quantile_ae_eq_upperQuantile μ
  rw [ae_restrict_iff' measurableSet_Ioo] at hae ⊢
  filter_upwards [hae] with u hu huIoo
  exact tendsto_quantile_at_of_quantile_eq_upperQuantile μs μ hw huIoo.1 huIoo.2 (hu huIoo)

/-- **Skorokhod representation on `((0, 1), λ)`** (Section 1, eq. `sampling` of
`arXiv:2504.21531`): under `λ = volume.restrict (Ioo 0 1)`, `ξ_n = q_n` has law `μ_n`, `ξ = q` has
law `μ`, and `ξ_n → ξ` almost everywhere. -/
theorem skorokhod_representation_of_weaklyConvergesTo
    (μs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : WeaklyConvergesTo μs μ) :
    (∀ n, (volume.restrict (Ioo (0 : ℝ) 1)).map (μs n).quantile = μs n) ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile = μ ∧
      ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun n ↦ (μs n).quantile u) atTop (𝓝 (μ.quantile u)) :=
  ⟨fun n ↦ Measure.map_quantile_volume_Ioo (μs n),
    Measure.map_quantile_volume_Ioo μ,
    tendsto_quantile_ae_of_weaklyConvergesTo μs μ hw⟩

/-! ### Theorem 5: `L¹(0, 1)` convergence for uniformly bounded quantile sequences -/

/-- **Theorem 5** (`\label{bounded quantile}` of `arXiv:2504.21531`): if `μ_n ⇒ μ` and the
quantile sequence `(q_n)` is uniformly bounded on `(0, 1)`, then `q_n → q` in `L¹(0, 1)`. -/
theorem tendsto_integral_abs_quantile_sub_of_bdd
    (μs : ℕ → Measure ℝ) (μ : Measure ℝ) (hw : WeaklyConvergesTo μs μ)
    {M : ℝ} (hbdd : ∀ n : ℕ, ∀ u ∈ Ioo (0 : ℝ) 1, |(μs n).quantile u| ≤ M) :
    Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) 1, |(μs n).quantile u - μ.quantile u|)
      atTop (𝓝 0) := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hν : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hae_lim := tendsto_quantile_ae_of_weaklyConvergesTo μs μ hw
  have hq_bdd : ∀ᵐ u ∂ν, |μ.quantile u| ≤ M := by
    filter_upwards [hae_lim, ae_restrict_mem measurableSet_Ioo] with u hu huIoo
    have hmem := isClosed_Icc.mem_of_tendsto hu
      (Eventually.of_forall fun n ↦ abs_le.mp (hbdd n u huIoo))
    exact abs_le.mpr hmem
  have hdom : ∀ n : ℕ, ∀ᵐ u ∂ν, ‖|(μs n).quantile u - μ.quantile u|‖ ≤ 2 * M := by
    intro n
    filter_upwards [hq_bdd, ae_restrict_mem measurableSet_Ioo] with u hu huIoo
    rw [Real.norm_eq_abs, abs_abs]
    calc
      |(μs n).quantile u - μ.quantile u|
          ≤ |(μs n).quantile u| + |μ.quantile u| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbdd n u huIoo) hu
      _ = 2 * M := by ring
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun u ↦ |(μs n).quantile u - μ.quantile u|) ν :=
    fun n ↦ ((Measure.measurable_quantile (μs n)).sub (Measure.measurable_quantile μ)).norm
      |>.aestronglyMeasurable
  have hae_zero : ∀ᵐ u ∂ν,
      Tendsto (fun n ↦ |(μs n).quantile u - μ.quantile u|) atTop (𝓝 0) := by
    filter_upwards [hae_lim] with u hu
    have hsub : Tendsto (fun n ↦ (μs n).quantile u - μ.quantile u) atTop
        (𝓝 (μ.quantile u - μ.quantile u)) := hu.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa [abs_zero] using hsub.abs
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M) hmeas
    (integrable_const (2 * M)) hdom hae_zero

end Papers.arxiv_2504_21531
