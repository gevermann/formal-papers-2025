module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.BorelCantelli
public import PaperLib.Probability.Independence.IIDSample
public import PaperLib.Probability.Independence.StoppingRenewal
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.VariableControlStability

import Mathlib.Tactic.FinCases

/-!
# Stochastic Preliminaries and Norm-Bounded Stochastic Local Stability

Section 5.1 and norm-bounded Section 5.2 results for Braverman and Rodkina, *Global stabilization
of the planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

* `NoiseAssumptions1` bundles `n ↦ (ξ n, χ n)` as an `IsIIDSample` on `ℝ × ℝ` so Example 6.1(2b)
  (lines 1707–1708, `χ = ξ`) is included without requiring independence between `ξ` and `χ`.
* `NoiseAssumptions2` encodes literal marginal upper-corner positivity,
  whereas `NoiseAssumptions2Joint` requires joint upper-right corner positivity
  `0 < ν {q | q.1 ∈ Ioc (1 - ε) 1 ∧ q.2 ∈ Ioc (1 - ε) 1}`. `lem_topor_marginal_counterexample`
  shows marginal positivity alone fails joint hitting (`χ = -ξ`), while `of_indep_noise2` and
  `of_eq` recover joint positivity under independence or equality.

## Source correspondence

* `\label{subsec:stochprel}`, `\label{as:noise2}`: `NoiseAssumptions1`,
  `NoiseAssumptions2`, `NoiseAssumptions2Joint`, `stochFiltration`.
* `\label{cond:ellhatell}`, `\label{eq:RickPBCstoch}`: `StochControlAdmissible`,
  `RickerParams.stochTrajectory`, `RickerParams.stronglyAdapted_stochTrajectory`.
* `\label{lem:Kolm}`, `\label{lem:topor}`: `lem_Kolm`, `lem_Kolm_Icc`,
  `cor_Kolm1`, `lem_topor`, `lem_topor_eq`, `lem_topor_measure_eq_one`.
* `\label{lem:locstabst0}`, `\label{cor:stlocst}`: `RickerParams.lem_locstabst0`,
  `RickerParams.cor_stlocst`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_10919

section StochasticNoiseAndFiltration

/-- Bounded i.i.d. planar noise: `(ξ n, χ n)` is `IsIIDSample` with law `ν` under `μ`, and
`|ξ n ω| ≤ 1`, `|χ n ω| ≤ 1` hold everywhere. -/
def NoiseAssumptions1 {Ω : Type*} [MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (ν : Measure (ℝ × ℝ)) (μ : Measure Ω) : Prop :=
  IsIIDSample (fun n ω ↦ (ξ n ω, χ n ω)) ν μ ∧ (∀ n ω, |ξ n ω| ≤ 1) ∧ (∀ n ω, |χ n ω| ≤ 1)

/-- Definitional equation for `NoiseAssumptions1`. -/
theorem noiseAssumptions1_def {Ω : Type*} [MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (ν : Measure (ℝ × ℝ)) (μ : Measure Ω) : NoiseAssumptions1 ξ χ ν μ =
      (IsIIDSample (fun n ω ↦ (ξ n ω, χ n ω)) ν μ ∧
        (∀ n ω, |ξ n ω| ≤ 1) ∧ (∀ n ω, |χ n ω| ≤ 1)) := by rfl

/-- Characterization of `NoiseAssumptions1`. -/
@[simp] theorem noiseAssumptions1_iff {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ}
    {ν : Measure (ℝ × ℝ)} {μ : Measure Ω} : NoiseAssumptions1 ξ χ ν μ ↔
      IsIIDSample (fun n ω ↦ (ξ n ω, χ n ω)) ν μ ∧
        (∀ n ω, |ξ n ω| ≤ 1) ∧ (∀ n ω, |χ n ω| ≤ 1) := by rfl

namespace NoiseAssumptions1

variable {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}

/-- Underlying `IsIIDSample` family of noise pairs `(ξ n, χ n)`. -/
theorem isIIDSample (h : NoiseAssumptions1 ξ χ ν μ) :
    IsIIDSample (fun n ω ↦ (ξ n ω, χ n ω)) ν μ := h.1
/-- Sample-space measure `μ` is a probability measure. -/
theorem isProbabilityMeasure_left (h : NoiseAssumptions1 ξ χ ν μ) :
    IsProbabilityMeasure μ := h.1.isProbabilityMeasure_left
/-- Joint noise law `ν` is a probability measure. -/
theorem isProbabilityMeasure_right (h : NoiseAssumptions1 ξ χ ν μ) :
    IsProbabilityMeasure ν := h.1.isProbabilityMeasure_right
/-- Measurability of the pair `(ξ n, χ n)` for each `n`. -/
theorem measurable_pair (h : NoiseAssumptions1 ξ χ ν μ) (n : ℕ) :
    Measurable (fun ω ↦ (ξ n ω, χ n ω)) := h.1.measurable n
/-- Measurability of `ξ n` for each `n`. -/
theorem measurable_ξ (h : NoiseAssumptions1 ξ χ ν μ) (n : ℕ) :
    Measurable (ξ n) := measurable_fst.comp (h.1.measurable n)
/-- Measurability of `χ n` for each `n`. -/
theorem measurable_χ (h : NoiseAssumptions1 ξ χ ν μ) (n : ℕ) :
    Measurable (χ n) := measurable_snd.comp (h.1.measurable n)
/-- Pointwise unit bound `|ξ n ω| ≤ 1`. -/
theorem ξ_abs_le_one (h : NoiseAssumptions1 ξ χ ν μ) (n : ℕ) (ω : Ω) : |ξ n ω| ≤ 1 := h.2.1 n ω
/-- Pointwise unit bound `|χ n ω| ≤ 1`. -/
theorem χ_abs_le_one (h : NoiseAssumptions1 ξ χ ν μ) (n : ℕ) (ω : Ω) : |χ n ω| ≤ 1 := h.2.2 n ω
/-- Pointwise interval membership `ξ n ω ∈ Set.Icc (-1) 1`. -/
theorem ξ_mem_Icc (h : NoiseAssumptions1 ξ χ ν μ) (n : ℕ) (ω : Ω) :
    ξ n ω ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (h.2.1 n ω)
/-- Pointwise interval membership `χ n ω ∈ Set.Icc (-1) 1`. -/
theorem χ_mem_Icc (h : NoiseAssumptions1 ξ χ ν μ) (n : ℕ) (ω : Ω) :
    χ n ω ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (h.2.2 n ω)
/-- Independence of distinct noise pairs `(ξ i, χ i)` and `(ξ j, χ j)`. -/
theorem indepFun_pair (h : NoiseAssumptions1 ξ χ ν μ) {i j : ℕ} (hij : i ≠ j) :
    IndepFun (fun ω ↦ (ξ i ω, χ i ω)) (fun ω ↦ (ξ j ω, χ j ω)) μ := h.1.iIndepFun.indepFun hij
/-- Identical distribution of any two noise pairs `(ξ i, χ i)` and `(ξ j, χ j)`. -/
theorem identDistrib_pair (h : NoiseAssumptions1 ξ χ ν μ) (i j : ℕ) :
    IdentDistrib (fun ω ↦ (ξ i ω, χ i ω)) (fun ω ↦ (ξ j ω, χ j ω)) μ μ := h.1.identDistrib i j
/-- Reindexing along an injective map `e : ℕ → ℕ` preserves `NoiseAssumptions1`. -/
theorem comp_injective (h : NoiseAssumptions1 ξ χ ν μ) {e : ℕ → ℕ} (he : Function.Injective e) :
    NoiseAssumptions1 (fun n ↦ ξ (e n)) (fun n ↦ χ (e n)) ν μ :=
  ⟨h.1.comp_injective he, fun n ω ↦ h.2.1 (e n) ω, fun n ω ↦ h.2.2 (e n) ω⟩
/-- Marginal `IsIIDSample` property for `ξ`. -/
theorem isIIDSample_ξ (h : NoiseAssumptions1 ξ χ ν μ) :
    IsIIDSample ξ (ν.map Prod.fst) μ := h.1.comp_measurable measurable_fst
/-- Marginal `IsIIDSample` property for `χ`. -/
theorem isIIDSample_χ (h : NoiseAssumptions1 ξ χ ν μ) :
    IsIIDSample χ (ν.map Prod.snd) μ := h.1.comp_measurable measurable_snd

/-- Constructing `NoiseAssumptions1 ξ χ (νξ.prod νχ) μ` from independent bounded i.i.d.
coordinate sequences `ξ` and `χ`. -/
theorem of_indep_seq {νξ νχ : Measure ℝ} (hξ : IsIIDSample ξ νξ μ) (hχ : IsIIDSample χ νχ μ)
    (hind : IndepFun (fun ω n ↦ ξ n ω) (fun ω n ↦ χ n ω) μ)
    (hξ_bd : ∀ n ω, |ξ n ω| ≤ 1) (hχ_bd : ∀ n ω, |χ n ω| ≤ 1) :
    NoiseAssumptions1 ξ χ (νξ.prod νχ) μ := by
  have := hξ.isProbabilityMeasure_left
  have := hξ.isProbabilityMeasure_right; have := hχ.isProbabilityMeasure_right
  have hind_n n : IndepFun (ξ n) (χ n) μ :=
    hind.comp (measurable_pi_apply n) (measurable_pi_apply n)
  have hm n : Measurable (fun ω ↦ (ξ n ω, χ n ω)) := (hξ.measurable n).prodMk (hχ.measurable n)
  have hindep : iIndepFun (fun n ω ↦ (ξ n ω, χ n ω)) μ := by
    let R : Set (Set (ℝ × ℝ)) :=
      Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t}
    have hR : IsPiSystem R := by
      rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
      exact ⟨A₁ ∩ A₂, Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hA₁).inter
        (Set.mem_ofPred_eq.mp hA₂)), B₁ ∩ B₂, Set.mem_ofPred_eq.mpr
        ((Set.mem_ofPred_eq.mp hB₁).inter (Set.mem_ofPred_eq.mp hB₂)), Set.prod_inter_prod.symm⟩
    rw [iIndepFun_iff_iIndep]
    refine iIndepSets.iIndep (fun n ↦ (hm n).comap_le)
      (fun n ↦ (fun S : Set (ℝ × ℝ) ↦ (fun ω ↦ (ξ n ω, χ n ω)) ⁻¹' S) '' R)
      (fun _ ↦ hR.comap _) (fun _ ↦ by
        rw [← MeasurableSpace.comap_generateFrom]
        exact congrArg (MeasurableSpace.comap _) (@generateFrom_prod ℝ ℝ _ _).symm) ?_
    rw [iIndepSets_iff]; intro S f hf
    have hch : ∀ n ∈ S, ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
        f n = ξ n ⁻¹' A ∩ χ n ⁻¹' B := fun n hn ↦ by
      rcases hf n hn with ⟨_, ⟨A, hA, B, hB, rfl⟩, hfn⟩
      exact ⟨A, B, hA, hB, show f n = ξ n ⁻¹' A ∩ χ n ⁻¹' B by rw [← hfn]; rfl⟩
    choose! A B hA hB hf_eq using hch
    have hinter : (⋂ n ∈ S, f n) = (⋂ n ∈ S, ξ n ⁻¹' A n) ∩ (⋂ n ∈ S, χ n ⁻¹' B n) := by
      ext ω; simp only [mem_iInter, mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun n hn ↦ (hf_eq n hn ▸ h n hn).1, fun n hn ↦ (hf_eq n hn ▸ h n hn).2⟩,
        fun ⟨h1, h2⟩ n hn ↦ hf_eq n hn ▸ ⟨h1 n hn, h2 n hn⟩⟩
    have hpre (C : ℕ → Set ℝ) (hC : ∀ n ∈ S, MeasurableSet (C n)) :
        MeasurableSet (⋂ n ∈ S, (fun g : ℕ → ℝ ↦ g n) ⁻¹' C n) :=
      MeasurableSet.biInter S.countable_toSet fun n hn ↦ (hC n hn).preimage (measurable_pi_apply n)
    have hsplit : μ ((⋂ n ∈ S, ξ n ⁻¹' A n) ∩ (⋂ n ∈ S, χ n ⁻¹' B n)) =
        μ (⋂ n ∈ S, ξ n ⁻¹' A n) * μ (⋂ n ∈ S, χ n ⁻¹' B n) := by
      simpa only [preimage_iInter, preimage_iInter₂, preimage_preimage] using
        indepFun_iff_measure_inter_preimage_eq_mul.mp hind _ _ (hpre A hA) (hpre B hB)
    rw [hinter, hsplit, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hξ.iIndepFun S hA,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hχ.iIndepFun S hB, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n hn ↦ (hf_eq n hn).symm ▸
      (indepFun_iff_measure_inter_preimage_eq_mul.mp (hind_n n) _ _ (hA n hn) (hB n hn)).symm
  refine ⟨isIIDSample_iff.mpr ⟨hindep, hm, fun n ↦ ?_⟩, hξ_bd, hχ_bd⟩
  have : IsProbabilityMeasure (Measure.map (fun ω ↦ (ξ n ω, χ n ω)) μ) :=
    ⟨by rw [Measure.map_apply (hm n) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (hm n) (hs.prod ht),
    show (fun ω ↦ (ξ n ω, χ n ω)) ⁻¹' (s ×ˢ t) = ξ n ⁻¹' s ∩ χ n ⁻¹' t from rfl,
    indepFun_iff_measure_inter_preimage_eq_mul.mp (hind_n n) s t hs ht,
    ← Measure.map_apply (hξ.measurable n) hs, hξ.map_eq n,
    ← Measure.map_apply (hχ.measurable n) ht, hχ.map_eq n]

end NoiseAssumptions1

/-- Bounded i.i.d. planar noise with positive marginal probabilities arbitrarily close to `1`
(literal marginal formulation). -/
def NoiseAssumptions2 {Ω : Type*} [MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (ν : Measure (ℝ × ℝ)) (μ : Measure Ω) : Prop :=
  NoiseAssumptions1 ξ χ ν μ ∧ ∀ ε > 0,
    0 < ν {q : ℝ × ℝ | q.1 ∈ Set.Ioc (1 - ε) 1} ∧ 0 < ν {q : ℝ × ℝ | q.2 ∈ Set.Ioc (1 - ε) 1}

/-- Definitional equation for `NoiseAssumptions2`. -/
theorem noiseAssumptions2_def {Ω : Type*} [MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (ν : Measure (ℝ × ℝ)) (μ : Measure Ω) : NoiseAssumptions2 ξ χ ν μ =
      (NoiseAssumptions1 ξ χ ν μ ∧ ∀ ε > 0, 0 < ν {q : ℝ × ℝ | q.1 ∈ Set.Ioc (1 - ε) 1} ∧
        0 < ν {q : ℝ × ℝ | q.2 ∈ Set.Ioc (1 - ε) 1}) := by rfl

/-- Characterization of `NoiseAssumptions2`. -/
@[simp] theorem noiseAssumptions2_iff {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ}
    {ν : Measure (ℝ × ℝ)} {μ : Measure Ω} : NoiseAssumptions2 ξ χ ν μ ↔
      NoiseAssumptions1 ξ χ ν μ ∧ ∀ ε > 0, 0 < ν {q : ℝ × ℝ | q.1 ∈ Set.Ioc (1 - ε) 1} ∧
        0 < ν {q : ℝ × ℝ | q.2 ∈ Set.Ioc (1 - ε) 1} := by rfl

/-- Projection to `NoiseAssumptions1` from `NoiseAssumptions2`. -/
theorem NoiseAssumptions2.toNoiseAssumptions1 {Ω : Type*} [MeasurableSpace Ω]
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (h : NoiseAssumptions2 ξ χ ν μ) : NoiseAssumptions1 ξ χ ν μ := h.1

/-- Bounded i.i.d. planar noise with positive joint probability on every upper-right corner
`(1 - ε, 1] × (1 - ε, 1]`. -/
def NoiseAssumptions2Joint {Ω : Type*} [MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (ν : Measure (ℝ × ℝ)) (μ : Measure Ω) : Prop :=
  NoiseAssumptions1 ξ χ ν μ ∧
    ∀ ε > 0, 0 < ν {q : ℝ × ℝ | q.1 ∈ Set.Ioc (1 - ε) 1 ∧ q.2 ∈ Set.Ioc (1 - ε) 1}

/-- Definitional equation for `NoiseAssumptions2Joint`. -/
theorem noiseAssumptions2Joint_def {Ω : Type*} [MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (ν : Measure (ℝ × ℝ)) (μ : Measure Ω) : NoiseAssumptions2Joint ξ χ ν μ =
      (NoiseAssumptions1 ξ χ ν μ ∧ ∀ ε > 0,
        0 < ν {q : ℝ × ℝ | q.1 ∈ Set.Ioc (1 - ε) 1 ∧ q.2 ∈ Set.Ioc (1 - ε) 1}) := by rfl

/-- Characterization of `NoiseAssumptions2Joint`. -/
@[simp] theorem noiseAssumptions2Joint_iff {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ}
    {ν : Measure (ℝ × ℝ)} {μ : Measure Ω} : NoiseAssumptions2Joint ξ χ ν μ ↔
      NoiseAssumptions1 ξ χ ν μ ∧ ∀ ε > 0,
        0 < ν {q : ℝ × ℝ | q.1 ∈ Set.Ioc (1 - ε) 1 ∧ q.2 ∈ Set.Ioc (1 - ε) 1} := by rfl

namespace NoiseAssumptions2Joint

variable {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}

/-- Projection to `NoiseAssumptions1` from `NoiseAssumptions2Joint`. -/
theorem toNoiseAssumptions1 (h : NoiseAssumptions2Joint ξ χ ν μ) :
    NoiseAssumptions1 ξ χ ν μ := h.1

/-- Joint corner positivity implies marginal corner positivity (`NoiseAssumptions2`). -/
theorem toNoiseAssumptions2 (h : NoiseAssumptions2Joint ξ χ ν μ) : NoiseAssumptions2 ξ χ ν μ :=
  ⟨h.1, fun ε hε ↦ ⟨(h.2 ε hε).trans_le (measure_mono fun _ hq ↦ hq.1),
    (h.2 ε hε).trans_le (measure_mono fun _ hq ↦ hq.2)⟩⟩

/-- Marginal positivity (`NoiseAssumptions2`) together with independence of `ξ 0` and `χ 0`
implies joint upper-right corner positivity (`NoiseAssumptions2Joint`). -/
theorem of_indep_noise2 (h : NoiseAssumptions2 ξ χ ν μ) (hind : IndepFun (ξ 0) (χ 0) μ) :
    NoiseAssumptions2Joint ξ χ ν μ := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  let U : Set ℝ := Set.Ioc (1 - ε) 1; have hU : MeasurableSet U := measurableSet_Ioc
  have hm := h.1.measurable_pair 0
  have h1 : 0 < μ (ξ 0 ⁻¹' U) := by
    change 0 < μ ((fun ω ↦ (ξ 0 ω, χ 0 ω)) ⁻¹' (Prod.fst ⁻¹' U))
    rw [← Measure.map_apply hm (hU.preimage measurable_fst), h.1.isIIDSample.map_eq 0]
    exact (h.2 ε hε).1
  have h2 : 0 < μ (χ 0 ⁻¹' U) := by
    change 0 < μ ((fun ω ↦ (ξ 0 ω, χ 0 ω)) ⁻¹' (Prod.snd ⁻¹' U))
    rw [← Measure.map_apply hm (hU.preimage measurable_snd), h.1.isIIDSample.map_eq 0]
    exact (h.2 ε hε).2
  rw [show {q : ℝ × ℝ | q.1 ∈ U ∧ q.2 ∈ U} = U ×ˢ U from rfl, ← h.1.isIIDSample.map_eq 0,
    Measure.map_apply hm (hU.prod hU),
    show (fun ω ↦ (ξ 0 ω, χ 0 ω)) ⁻¹' (U ×ˢ U) = ξ 0 ⁻¹' U ∩ χ 0 ⁻¹' U from rfl,
    indepFun_iff_measure_inter_preimage_eq_mul.mp hind U U hU hU]
  exact ENNReal.mul_pos h1.ne' h2.ne'

/-- When `χ = ξ`, boundedness and marginal positivity on `Ioc (1 - ε) 1` imply
`NoiseAssumptions2Joint` for the diagonal pushforward law. -/
theorem of_eq {ν_marg : Measure ℝ} (hξ : IsIIDSample ξ ν_marg μ) (hξ_bd : ∀ n ω, |ξ n ω| ≤ 1)
    (hpos : ∀ ε > 0, 0 < ν_marg (Set.Ioc (1 - ε) 1)) :
    NoiseAssumptions2Joint ξ ξ (ν_marg.map (fun x ↦ (x, x))) μ := by
  have hd : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨⟨hξ.comp_measurable hd, hξ_bd, hξ_bd⟩, fun ε hε ↦ ?_⟩
  change 0 < (ν_marg.map (fun x : ℝ ↦ (x, x))) (Set.Ioc (1 - ε) 1 ×ˢ Set.Ioc (1 - ε) 1)
  rw [Measure.map_apply hd (measurableSet_Ioc.prod measurableSet_Ioc)]
  convert hpos ε hε using 2; ext x; simp

/-- When `χ = ξ`, literal `NoiseAssumptions2` already implies `NoiseAssumptions2Joint`. -/
theorem of_noise2_eq (h : NoiseAssumptions2 ξ ξ ν μ) : NoiseAssumptions2Joint ξ ξ ν μ := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  have heq : ν (Set.Ioc (1 - ε) 1 ×ˢ Set.Ioc (1 - ε) 1) = ν (Prod.fst ⁻¹' Set.Ioc (1 - ε) 1) := by
    rw [← h.1.isIIDSample.map_eq 0,
      Measure.map_apply (h.1.measurable_pair 0) (measurableSet_Ioc.prod measurableSet_Ioc),
      Measure.map_apply (h.1.measurable_pair 0) (measurableSet_Ioc.preimage measurable_fst)]
    congr 1; ext ω; simp
  exact heq ▸ (h.2 ε hε).1

end NoiseAssumptions2Joint

/-- Natural step filtration `ℱ n = σ{ξ s, χ s | 1 ≤ s ≤ n}` with `ℱ 0 = ⊥`. -/
noncomputable def stochFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n)) : MeasureTheory.Filtration ℕ mΩ :=
  strictPrefixFiltration (fun n ω ↦ (ξ (n + 1) ω, χ (n + 1) ω))
    (fun n ↦ (hξ (n + 1)).prodMk (hχ (n + 1)))

/-- Definitional equation for `stochFiltration`. -/
theorem stochFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n)) : stochFiltration ξ χ hξ hχ =
      strictPrefixFiltration (fun n ω ↦ (ξ (n + 1) ω, χ (n + 1) ω))
        (fun n ↦ (hξ (n + 1)).prodMk (hχ (n + 1))) := by rfl

/-- Evaluation of `stochFiltration` at step `n`. -/
@[simp] theorem stochFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n)) (n : ℕ) :
    stochFiltration ξ χ hξ hχ n = strictPrefixFiltration (fun k ω ↦ (ξ (k + 1) ω, χ (k + 1) ω))
      (fun k ↦ (hξ (k + 1)).prodMk (hχ (k + 1))) n := by rfl

/-- At step `0`, `stochFiltration` is the trivial σ-algebra `⊥`. -/
theorem stochFiltration_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] (ξ χ : ℕ → Ω → ℝ)
    (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n)) :
    stochFiltration ξ χ hξ hχ 0 = ⊥ := strictPrefixFiltration_zero _ _

/-- For `1 ≤ s ≤ n`, `(ξ s, χ s)` is measurable with respect to `stochFiltration ξ χ hξ hχ n`. -/
theorem measurable_stochFiltration_pair_of_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ξ χ : ℕ → Ω → ℝ) (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n))
    {s n : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    Measurable[stochFiltration ξ χ hξ hχ n] (fun ω ↦ (ξ s ω, χ s ω)) := by
  rw [stochFiltration_apply]
  simpa only [Nat.sub_add_cancel hs] using measurable_strictPrefixFiltration_of_lt
    (fun k ω ↦ (ξ (k + 1) ω, χ (k + 1) ω)) (fun k ↦ (hξ (k + 1)).prodMk (hχ (k + 1)))
    (by omega : s - 1 < n)

/-- For `1 ≤ s ≤ n`, `ξ s` is measurable with respect to `stochFiltration ξ χ hξ hχ n`. -/
theorem measurable_stochFiltration_ξ_of_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ξ χ : ℕ → Ω → ℝ) (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n))
    {s n : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) : Measurable[stochFiltration ξ χ hξ hχ n] (ξ s) :=
  measurable_fst.comp (measurable_stochFiltration_pair_of_le ξ χ hξ hχ hs hsn)

/-- For `1 ≤ s ≤ n`, `χ s` is measurable with respect to `stochFiltration ξ χ hξ hχ n`. -/
theorem measurable_stochFiltration_χ_of_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ξ χ : ℕ → Ω → ℝ) (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n))
    {s n : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) : Measurable[stochFiltration ξ χ hξ hχ n] (χ s) :=
  measurable_snd.comp (measurable_stochFiltration_pair_of_le ξ χ hξ hχ hs hsn)

/-- Admissibility of stochastic control parameters `(α, β, l, lbar)`:
`α, β ∈ [0, 1)`, `l ∈ [0, min α (1 - α))`, and `lbar ∈ [0, min β (1 - β))`. -/
def StochControlAdmissible (α β l lbar : ℝ) : Prop :=
  α ∈ Set.Ico 0 1 ∧ β ∈ Set.Ico 0 1 ∧
    l ∈ Set.Ico 0 (min α (1 - α)) ∧ lbar ∈ Set.Ico 0 (min β (1 - β))

/-- Definitional equation for `StochControlAdmissible`. -/
theorem stochControlAdmissible_def (α β l lbar : ℝ) : StochControlAdmissible α β l lbar =
    (α ∈ Set.Ico 0 1 ∧ β ∈ Set.Ico 0 1 ∧
      l ∈ Set.Ico 0 (min α (1 - α)) ∧ lbar ∈ Set.Ico 0 (min β (1 - β))) := by rfl

/-- Characterization of `StochControlAdmissible`. -/
@[simp] theorem stochControlAdmissible_iff {α β l lbar : ℝ} : StochControlAdmissible α β l lbar ↔
    α ∈ Set.Ico 0 1 ∧ β ∈ Set.Ico 0 1 ∧
      l ∈ Set.Ico 0 (min α (1 - α)) ∧ lbar ∈ Set.Ico 0 (min β (1 - β)) := by rfl

namespace StochControlAdmissible

variable {α β l lbar : ℝ}

/-- Lower control bounds `0 < α - l` and `0 < β - lbar`. -/
theorem sub_pos (h : StochControlAdmissible α β l lbar) : 0 < α - l ∧ 0 < β - lbar :=
  ⟨_root_.sub_pos.mpr (lt_of_lt_of_le h.2.2.1.2 (min_le_left _ _)),
    _root_.sub_pos.mpr (lt_of_lt_of_le h.2.2.2.2 (min_le_left _ _))⟩

/-- Upper control bounds `α + l < 1` and `β + lbar < 1`. -/
theorem add_lt_one (h : StochControlAdmissible α β l lbar) : α + l < 1 ∧ β + lbar < 1 :=
  ⟨by linarith [lt_of_lt_of_le h.2.2.1.2 (min_le_right α (1 - α))],
    by linarith [lt_of_lt_of_le h.2.2.2.2 (min_le_right β (1 - β))]⟩

/-- Positivity `0 < α` and `0 < β` forced by `0 ≤ l < α` and `0 ≤ lbar < β`. -/
theorem base_pos (h : StochControlAdmissible α β l lbar) : 0 < α ∧ 0 < β :=
  ⟨h.2.2.1.1.trans_lt (lt_of_lt_of_le h.2.2.1.2 (min_le_left _ _)),
    h.2.2.2.1.trans_lt (lt_of_lt_of_le h.2.2.2.2 (min_le_left _ _))⟩

/-- Realized controls stay inside `(0, 1)` whenever `|x| ≤ 1` and `|y| ≤ 1`. -/
theorem mem_Ioo_of_abs_le_one (h : StochControlAdmissible α β l lbar) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    α + l * x ∈ Set.Ioo (0 : ℝ) 1 ∧ β + lbar * y ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 := abs_le.mp hx; have h2 := abs_le.mp hy
  have := h.sub_pos; have := h.add_lt_one
  exact ⟨⟨by nlinarith [h.2.2.1.1], by nlinarith [h.2.2.1.1]⟩,
    ⟨by nlinarith [h.2.2.2.1], by nlinarith [h.2.2.2.1]⟩⟩

/-- Realized complement weights satisfy `|1 - (α + l * x)| ≤ 1` and `|1 - (β + lbar * y)| ≤ 1`. -/
theorem abs_one_sub_le_one (h : StochControlAdmissible α β l lbar) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |1 - (α + l * x)| ≤ 1 ∧ |1 - (β + lbar * y)| ≤ 1 := by
  have hm := h.mem_Ioo_of_abs_le_one hx hy
  exact ⟨abs_le.mpr ⟨by linarith [hm.1.2], by linarith [hm.1.1]⟩,
    abs_le.mpr ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩⟩

end StochControlAdmissible

/-- Stochastically perturbed trajectory starting at `u₀`, advancing at step `n → n + 1` with
realized PBC controls `α + l * ξ (n + 1) ω` and `β + lbar * χ (n + 1) ω`. -/
noncomputable def RickerParams.stochTrajectory {Ω : Type*} (P : RickerParams)
    (α β l lbar : ℝ) (ξ χ : ℕ → Ω → ℝ) (u₀ : Fin 2 → ℝ) (ω : Ω) (n : ℕ) : Fin 2 → ℝ :=
  P.varTrajectory (fun k ↦ α + l * ξ k ω) (fun k ↦ β + lbar * χ k ω) u₀ n

/-- Definitional equation for `RickerParams.stochTrajectory`. -/
theorem RickerParams.stochTrajectory_def {Ω : Type*} (P : RickerParams) (α β l lbar : ℝ)
    (ξ χ : ℕ → Ω → ℝ) (u₀ : Fin 2 → ℝ) (ω : Ω) : P.stochTrajectory α β l lbar ξ χ u₀ ω =
      fun n ↦ P.varTrajectory (fun k ↦ α + l * ξ k ω) (fun k ↦ β + lbar * χ k ω) u₀ n := by rfl

/-- Pointwise evaluation formula for `RickerParams.stochTrajectory`. -/
theorem RickerParams.stochTrajectory_apply {Ω : Type*} (P : RickerParams) (α β l lbar : ℝ)
    (ξ χ : ℕ → Ω → ℝ) (u₀ : Fin 2 → ℝ) (ω : Ω) (n : ℕ) : P.stochTrajectory α β l lbar ξ χ u₀ ω n =
      P.varTrajectory (fun k ↦ α + l * ξ k ω) (fun k ↦ β + lbar * χ k ω) u₀ n := by rfl

/-- Initial condition of `RickerParams.stochTrajectory`. -/
@[simp] theorem RickerParams.stochTrajectory_zero {Ω : Type*} (P : RickerParams)
    (α β l lbar : ℝ) (ξ χ : ℕ → Ω → ℝ) (u₀ : Fin 2 → ℝ) (ω : Ω) :
    P.stochTrajectory α β l lbar ξ χ u₀ ω 0 = u₀ := by rfl

/-- One-step recurrence of `RickerParams.stochTrajectory`. -/
@[simp] theorem RickerParams.stochTrajectory_succ {Ω : Type*} (P : RickerParams)
    (α β l lbar : ℝ) (ξ χ : ℕ → Ω → ℝ) (u₀ : Fin 2 → ℝ) (ω : Ω) (n : ℕ) :
    P.stochTrajectory α β l lbar ξ χ u₀ ω (n + 1) =
      P.pbcMap (α + l * ξ (n + 1) ω) (β + lbar * χ (n + 1) ω)
        (P.stochTrajectory α β l lbar ξ χ u₀ ω n) := by rfl

/-- Semigroup shift property of `RickerParams.stochTrajectory` at `m + n`. -/
theorem RickerParams.stochTrajectory_add {Ω : Type*} (P : RickerParams)
    (α β l lbar : ℝ) (ξ χ : ℕ → Ω → ℝ) (u₀ : Fin 2 → ℝ) (ω : Ω) (m n : ℕ) :
    P.stochTrajectory α β l lbar ξ χ u₀ ω (m + n) =
      P.stochTrajectory α β l lbar (fun k ↦ ξ (m + k)) (fun k ↦ χ (m + k))
        (P.stochTrajectory α β l lbar ξ χ u₀ ω m) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, P.stochTrajectory_succ, P.stochTrajectory_succ, ih, Nat.add_assoc]

/-- Positivity preservation along `RickerParams.stochTrajectory` under admissible controls and
unit-bounded noise. -/
theorem RickerParams.stochTrajectory_pos {Ω : Type*} (P : RickerParams)
    {α β l lbar : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ω : Ω} (hξ : ∀ n, |ξ (n + 1) ω| ≤ 1) (hχ : ∀ n, |χ (n + 1) ω| ≤ 1)
    {u₀ : Fin 2 → ℝ} (hu₀ : ∀ i : Fin 2, 0 < u₀ i) (n : ℕ) :
    ∀ i : Fin 2, 0 < P.stochTrajectory α β l lbar ξ χ u₀ ω n i :=
  let hm := fun k ↦ hctrl.mem_Ioo_of_abs_le_one (hξ k) (hχ k)
  P.varTrajectory_pos (fun k ↦ ⟨(hm k).1.1.le, (hm k).1.2⟩)
    (fun k ↦ ⟨(hm k).2.1.le, (hm k).2.2⟩) hu₀ n

/-- `RickerParams.stochTrajectory` is strongly adapted to `stochFiltration ξ χ hξ hχ`. -/
theorem RickerParams.stronglyAdapted_stochTrajectory {Ω : Type*} [MeasurableSpace Ω]
    (P : RickerParams) (α β l lbar : ℝ) (ξ χ : ℕ → Ω → ℝ)
    (hξ : ∀ n, Measurable (ξ n)) (hχ : ∀ n, Measurable (χ n)) (u₀ : Fin 2 → ℝ) :
    MeasureTheory.StronglyAdapted (stochFiltration ξ χ hξ hχ)
      (fun n ω ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n) := by
  intro n; induction n with
  | zero => simpa only [stochTrajectory_zero] using stronglyMeasurable_const
  | succ n ih =>
    let step : (ℝ × ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun p ↦ P.pbcMap (α + l * p.1.1) (β + lbar * p.1.2) p.2
    have hcont : Continuous step := continuous_pi fun i ↦ by
      fin_cases i
      · change Continuous fun p : (ℝ × ℝ) × (Fin 2 → ℝ) ↦ P.f (α + l * p.1.1) (p.2 0) (p.2 1)
        simp only [f_def]; fun_prop
      · change Continuous fun p : (ℝ × ℝ) × (Fin 2 → ℝ) ↦ P.g (β + lbar * p.1.2) (p.2 0) (p.2 1)
        simp only [g_def]; fun_prop
    change StronglyMeasurable[stochFiltration ξ χ hξ hχ (n + 1)]
      (fun ω ↦ step ((ξ (n + 1) ω, χ (n + 1) ω), P.stochTrajectory α β l lbar ξ χ u₀ ω n))
    exact hcont.stronglyMeasurable.comp_measurable
      ((measurable_stochFiltration_pair_of_le ξ χ hξ hχ (Nat.succ_pos n) le_rfl).prodMk
        (ih.measurable.mono ((stochFiltration ξ χ hξ hχ).mono (Nat.le_succ n)) le_rfl))

end StochasticNoiseAndFiltration

section SLLNAndBlockRecurrence

/-- Kolmogorov's strong law of large numbers for pairwise independent identically distributed
integrable real random variables (indexed from `0`). -/
theorem lem_Kolm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {υ : ℕ → Ω → ℝ}
    (hint : Integrable (υ 0) μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on υ))
    (hident : ∀ i, IdentDistrib (υ i) (υ 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, υ k ω) / n)
      atTop (𝓝 (∫ ω, υ 0 ω ∂μ)) :=
  strong_law_ae_real υ hint hindep hident

/-- Shifted version of Kolmogorov's strong law over partial sums `Finset.Icc 1 n`. -/
theorem lem_Kolm_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {υ : ℕ → Ω → ℝ}
    (hint : Integrable (υ 0) μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on υ))
    (hident : ∀ i, IdentDistrib (υ i) (υ 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, υ k ω) / n)
      atTop (𝓝 (∫ ω, υ 0 ω ∂μ)) := by
  filter_upwards [lem_Kolm (υ := fun k ↦ υ (k + 1)) ((hident 1).symm.integrable_snd hint)
    (fun _ _ hij ↦ hindep (Nat.succ_injective.ne hij))
    (fun i ↦ (hident (i + 1)).trans (hident 1).symm)] with ω hω
  rw [(hident 1).integral_eq] at hω; convert hω using 2 with n; congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), Finset.sum_range_succ, ih]

/-- Finite-horizon linear partial-sum bounds holding on a measurable event of probability strictly
exceeding `1 - γ`. -/
theorem cor_Kolm1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    {υ : ℕ → Ω → ℝ} (hυ : IsIIDSample υ ν μ) (hint : Integrable (υ 0) μ)
    {γ ε : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ (N : ℕ) (Ωγ : Set Ω), 1 ≤ N ∧ MeasurableSet Ωγ ∧
      ENNReal.ofReal (1 - γ) < μ Ωγ ∧ 1 - γ < μ.real Ωγ ∧ ∀ ω ∈ Ωγ, ∀ n ≥ N,
        (∫ x, υ 0 x ∂μ - ε) * n < ∑ k ∈ Finset.Icc 1 n, υ k ω ∧
          ∑ k ∈ Finset.Icc 1 n, υ k ω < (∫ x, υ 0 x ∂μ + ε) * n := by
  have := hυ.isProbabilityMeasure_left
  let m : ℝ := ∫ x, υ 0 x ∂μ; let avg : ℕ → Ω → ℝ := fun n ω ↦ (∑ k ∈ Finset.Icc 1 n, υ k ω) / n
  let E : ℕ → Set Ω := fun M ↦ ⋂ n ≥ M, {ω | |avg n ω - m| ≤ ε / 2}
  have hE : ∀ M, MeasurableSet (E M) := fun M ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
      (continuous_abs.measurable.comp (((Finset.measurable_sum _ fun k _ ↦
        hυ.measurable k).div_const _).sub measurable_const)) measurable_const
  have htend : Tendsto (fun M : ℕ ↦ μ (E M)) atTop (𝓝 1) := by
    have hae := lem_Kolm_Icc hint (fun _ _ hij ↦ hυ.iIndepFun.indepFun hij)
      (fun i ↦ hυ.identDistrib i 0)
    have hsub : {ω | Tendsto (fun n ↦ avg n ω) atTop (𝓝 m)} ⊆ ⋃ M : ℕ, E M := fun ω hω ↦ by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hω (ε / 2) (half_pos hε)
      exact mem_iUnion.mpr ⟨M, mem_iInter₂.mpr fun n hn ↦ (hM n hn).le⟩
    rw [← (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE)).mp
      (measure_mono_null (Set.compl_subset_compl.mpr hsub) (ae_iff.mp hae))]
    exact tendsto_measure_iUnion_atTop fun _ _ hM _ hω ↦
      mem_iInter₂.mpr fun n hn ↦ mem_iInter₂.mp hω n (hM.trans hn)
  obtain ⟨N, hN_ge, hN_lt⟩ := ((eventually_ge_atTop 1).and ((tendsto_order.1 htend).1
    (ENNReal.ofReal (1 - γ)) (ENNReal.ofReal_lt_one.mpr (by linarith [hγ.1])))).exists
  refine ⟨N, E N, hN_ge, hE N, hN_lt, (measureReal_def _ _).symm ▸
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hγ.2]) (measure_ne_top μ _)).mp hN_lt,
    fun ω hω n hn ↦ ?_⟩
  have havg : avg n ω = (∑ k ∈ Finset.Icc 1 n, υ k ω) / n := rfl
  have hm_eq : m = ∫ x, υ 0 x ∂μ := rfl
  have hbd := abs_le.mp (by simpa only [Set.mem_ofPred_eq, havg] using mem_iInter₂.mp hω n hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN_ge.trans hn)
  have h1 : (m - ε / 2) * n ≤ ∑ k ∈ Finset.Icc 1 n, υ k ω :=
    (le_div_iff₀ hn_pos).mp (by linarith [hbd.1])
  have h2 : ∑ k ∈ Finset.Icc 1 n, υ k ω ≤ (m + ε / 2) * n :=
    (div_le_iff₀ hn_pos).mp (by linarith [hbd.2])
  rw [← hm_eq]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Counterexample showing that marginal upper-corner positivity (`NoiseAssumptions2`) does not
imply simultaneous upper-right corner visits `(1/2, 1] × (1/2, 1]`: using clamped infinite-product
Rademacher noise with `χ = -ξ`, all marginal bounds hold yet the joint corner event is empty. -/
theorem lem_topor_marginal_counterexample :
    let μ : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    let ν : Measure (ℝ × ℝ) := TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ (x, -x))
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n))
    let χ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ -max (-1) (min 1 (ω n))
    NoiseAssumptions2 ξ χ ν μ ∧ μ {ω | ∃ N > 0,
      (ξ N ω, χ N ω) ∈ Set.Ioc (1 / 2 : ℝ) 1 ×ˢ Set.Ioc (1 / 2 : ℝ) 1} = 0 := by
  intro μ ν ξ χ
  let c : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hc : Measurable (fun x : ℝ ↦ (c x, -c x)) :=
    (measurable_const.max (measurable_const.min measurable_id)).prodMk
      (measurable_const.max (measurable_const.min measurable_id)).neg
  have hp : Measurable (fun x : ℝ ↦ (x, -x)) := measurable_id.prodMk measurable_neg
  have hmap_eq : TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ (c x, -c x)) = ν := by
    refine Measure.ext fun s hs ↦ ?_; rw [Measure.map_apply hc hs, Measure.map_apply hp hs]
    refine measure_congr ?_
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> simp [c]
  have hbd : ∀ n ω, |ξ n ω| ≤ 1 := fun n ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨⟨⟨hmap_eq ▸ isIIDSample_eval_rademacherMeasure.comp_measurable hc, hbd,
      fun n ω ↦ by simpa only [χ, abs_neg] using hbd n ω⟩, fun ε hε ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · rw [show {q : ℝ × ℝ | q.1 ∈ Set.Ioc (1 - ε) 1} = Prod.fst ⁻¹' Set.Ioc (1 - ε) 1 from rfl,
      Measure.map_apply hp (measurableSet_Ioc.preimage measurable_fst)]
    exact (by rw [rademacherMeasure_singleton_one]; norm_num :
      0 < TauCeti.Probability.rademacherMeasure {(1 : ℝ)}).trans_le
      (measure_mono fun x hx ↦ by rcases hx with rfl; exact ⟨by linarith, le_rfl⟩)
  · rw [show {q : ℝ × ℝ | q.2 ∈ Set.Ioc (1 - ε) 1} = Prod.snd ⁻¹' Set.Ioc (1 - ε) 1 from rfl,
      Measure.map_apply hp (measurableSet_Ioc.preimage measurable_snd)]
    exact (by rw [rademacherMeasure_singleton_neg_one]; norm_num :
      0 < TauCeti.Probability.rademacherMeasure {(-1 : ℝ)}).trans_le
      (measure_mono fun x hx ↦ by rcases hx with rfl; exact ⟨by norm_num; linarith, by norm_num⟩)
  · rw [show {ω : ℕ → ℝ | ∃ N > 0,
        (ξ N ω, χ N ω) ∈ Set.Ioc (1 / 2 : ℝ) 1 ×ˢ Set.Ioc (1 / 2 : ℝ) 1} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and,
        mem_prod, mem_Ioc, ξ, χ]; intro N _ h1 _ _; linarith [h1.1], measure_empty]

/-- Almost-sure occurrence of an arbitrarily long consecutive block of length `S + 1` in the
upper-right corner `(1 - ε₁, 1] × (1 - ε₂, 1]` after any random index `M ω`, under joint corner
positivity `NoiseAssumptions2Joint`. -/
theorem lem_topor {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ}
    {ν : Measure (ℝ × ℝ)} {μ : Measure Ω} (h : NoiseAssumptions2Joint ξ χ ν μ)
    (S : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (M : Ω → ℕ) :
    ∀ᵐ ω ∂μ, ∃ N > M ω, ∀ i ≤ S,
      ξ (N + i) ω ∈ Set.Ioc (1 - ε₁) 1 ∧ χ (N + i) ω ∈ Set.Ioc (1 - ε₂) 1 := by
  let _ : IsProbabilityMeasure ν := h.toNoiseAssumptions1.isProbabilityMeasure_right
  let _ : ∀ i : Fin (S + 1), SigmaFinite (Function.const (Fin (S + 1)) ν i) :=
    fun _ ↦ inferInstanceAs (SigmaFinite ν)
  let V : Set (ℝ × ℝ) := Set.Ioc (1 - ε₁) 1 ×ˢ Set.Ioc (1 - ε₂) 1
  have hsub : {q : ℝ × ℝ | q.1 ∈ Set.Ioc (1 - min ε₁ ε₂) 1 ∧ q.2 ∈ Set.Ioc (1 - min ε₁ ε₂) 1} ⊆
      V := fun _ hq ↦ ⟨⟨by linarith [min_le_left ε₁ ε₂, hq.1.1], hq.1.2⟩,
    ⟨by linarith [min_le_right ε₁ ε₂, hq.2.1], hq.2.2⟩⟩
  have hV : ν V ≠ 0 := ((h.2 (min ε₁ ε₂) (lt_min hε₁ hε₂)).trans_le (measure_mono hsub)).ne'
  have hU : Measure.pi (Function.const (Fin (S + 1)) ν) (Set.univ.pi fun _ ↦ V) ≠ 0 := by
    rw [Measure.pi_pi]; simp only [Function.const_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; exact pow_ne_zero _ hV
  filter_upwards [h.toNoiseAssumptions1.isIIDSample.ae_frequently_blockSample_mem (L := S + 1)
    (s := fun r ↦ r * (S + 1)) (fun r ↦ by rw [add_mul, one_mul])
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hU] with ω hω
  obtain ⟨r, hr_ge, hr_mem⟩ := frequently_atTop.mp hω (M ω + 1)
  refine ⟨r * (S + 1), lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right r (Nat.succ_pos S)),
    fun i hi ↦ ?_⟩
  simpa only [blockSample_apply, mem_prod] using hr_mem ⟨i, Nat.lt_succ_of_le hi⟩ (mem_univ _)

/-- Symmetric specialization of `lem_topor` with equal tolerances `ε ∈ (0, 1)`. -/
theorem lem_topor_eq {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ}
    {ν : Measure (ℝ × ℝ)} {μ : Measure Ω} (h : NoiseAssumptions2Joint ξ χ ν μ)
    (S : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (M : Ω → ℕ) :
    ∀ᵐ ω ∂μ, ∃ N > M ω, ∀ i ≤ S,
      ξ (N + i) ω ∈ Set.Ioc (1 - ε) 1 ∧ χ (N + i) ω ∈ Set.Ioc (1 - ε) 1 :=
  lem_topor h S hε.1 hε.1 M

/-- Measurability of the block-recurrence event in `lem_topor` when `M` is measurable. -/
theorem lem_topor_measurableSet {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ}
    {ν : Measure (ℝ × ℝ)} {μ : Measure Ω} (h : NoiseAssumptions1 ξ χ ν μ)
    (S : ℕ) (ε₁ ε₂ : ℝ) {M : Ω → ℕ} (hM : Measurable M) :
    MeasurableSet {ω | ∃ N > M ω, ∀ i ≤ S,
      ξ (N + i) ω ∈ Set.Ioc (1 - ε₁) 1 ∧ χ (N + i) ω ∈ Set.Ioc (1 - ε₂) 1} := by
  rw [show {ω | ∃ N > M ω, ∀ i ≤ S,
      ξ (N + i) ω ∈ Set.Ioc (1 - ε₁) 1 ∧ χ (N + i) ω ∈ Set.Ioc (1 - ε₂) 1} =
      ⋃ N : ℕ, {ω | M ω < N} ∩ ⋂ i ≤ S,
        ((ξ (N + i)) ⁻¹' Set.Ioc (1 - ε₁) 1 ∩ (χ (N + i)) ⁻¹' Set.Ioc (1 - ε₂) 1) by ext; simp]
  exact MeasurableSet.iUnion fun N ↦ (hM (measurableSet_lt measurable_id measurable_const)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
      ((h.measurable_ξ (N + i)) measurableSet_Ioc).inter
        ((h.measurable_χ (N + i)) measurableSet_Ioc))

/-- Probability-one form of `lem_topor`. -/
theorem lem_topor_measure_eq_one {Ω : Type*} [MeasurableSpace Ω] {ξ χ : ℕ → Ω → ℝ}
    {ν : Measure (ℝ × ℝ)} {μ : Measure Ω} (h : NoiseAssumptions2Joint ξ χ ν μ)
    (S : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (M : Ω → ℕ) :
    μ {ω | ∃ N > M ω, ∀ i ≤ S,
      ξ (N + i) ω ∈ Set.Ioc (1 - ε₁) 1 ∧ χ (N + i) ω ∈ Set.Ioc (1 - ε₂) 1} = 1 := by
  have := h.toNoiseAssumptions1.isProbabilityMeasure_left
  let A : Set Ω := {ω | ∃ N > M ω, ∀ i ≤ S,
    ξ (N + i) ω ∈ Set.Ioc (1 - ε₁) 1 ∧ χ (N + i) ω ∈ Set.Ioc (1 - ε₂) 1}
  have hu : μ (A ∪ Aᶜ) ≤ μ A + μ Aᶜ := measure_union_le A Aᶜ
  have hcompl : μ Aᶜ = 0 := by
    simpa only [A, Set.compl_ofPred] using ae_iff.mp (lem_topor h S hε₁ hε₂ M)
  rw [Set.union_compl_self, measure_univ, hcompl, add_zero] at hu
  exact le_antisymm prob_le_one hu

end SLLNAndBlockRecurrence

namespace RickerParams

section StochasticLocalStability

variable (P : RickerParams)

/-- Uniform exponential contraction of `P.varTrajectory α β` near $K$ with deterministic radius
`δ₀ > 0`, constant `C > 0`, and decay rate `γ ∈ (0, 1)` depending only on `P`, `e`, `B`, and
`lam` (independent of the control sequences `α, β`). -/
theorem exists_uniform_norm_varTrajectory_sub_le_of_conjCLM_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {B lam : ℝ} (hB : 0 ≤ B) (hlam_nn : 0 ≤ lam) (hlam_lt : lam < 1) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (α β : ℕ → ℝ),
        (∀ n, |1 - α (n + 1)| ≤ B) → (∀ n, |1 - β (n + 1)| ≤ B) →
        (∀ n, ‖conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1)))‖ ≤ lam) →
        ∀ u₀ : Fin 2 → ℝ, ‖u₀ - P.equilibrium‖ < δ → ∀ n : ℕ,
          ‖P.varTrajectory α β u₀ n - P.equilibrium‖ ≤ C * γ ^ n * ‖u₀ - P.equilibrium‖ := by
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  let c₁ : ℝ := ‖eL.toContinuousLinearMap‖ + 1; let c₂ : ℝ := ‖eL.symm.toContinuousLinearMap‖ + 1
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have he_le (z : Fin 2 → ℝ) : ‖e z‖ ≤ c₁ * ‖z‖ := (eL.toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (by dsimp [c₁]; linarith) (norm_nonneg z))
  have hz_le (z : Fin 2 → ℝ) : ‖z‖ ≤ c₂ * ‖e z‖ := by
    have h := eL.symm.toContinuousLinearMap.le_opNorm (e z)
    change ‖e.symm (e z)‖ ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖e z‖ at h
    rw [e.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [c₂]; linarith) (norm_nonneg _))
  obtain ⟨M, hM_pos, hrem⟩ := P.uniform_taylor_remainder_pbcMap B hB
  let γ : ℝ := (1 + lam) / 2
  have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  let η : ℝ := min (1 / c₂) ((γ - lam) / (c₁ * M * c₂ ^ 2))
  have hη : 0 < η := lt_min (div_pos one_pos hc₂) (div_pos (by dsimp [γ]; linarith) (by positivity))
  refine ⟨η / c₁, div_pos hη hc₁, c₂ * c₁, mul_pos hc₂ hc₁, γ, hγ, fun α β hα hβ hJ u₀ hu₀ ↦ ?_⟩
  have he₀ : ‖e (u₀ - P.equilibrium)‖ < η :=
    (he_le _).trans_lt ((mul_lt_mul_of_pos_left hu₀ hc₁).trans_eq (mul_div_cancel₀ η hc₁.ne'))
  have hiter (n : ℕ) :
      ‖e (P.varTrajectory α β u₀ n - P.equilibrium)‖ ≤ γ ^ n * ‖e (u₀ - P.equilibrium)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      let zn := P.varTrajectory α β u₀ n - P.equilibrium
      have hezn : ‖e zn‖ ≤ η := ih.trans
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hγ.1.le hγ.2.le)).trans he₀.le)
      have hzn1 : ‖zn‖ ≤ 1 := (hz_le zn).trans ((mul_le_mul_of_nonneg_left
        (hezn.trans (min_le_left _ _)) hc₂.le).trans_eq (mul_one_div_cancel hc₂.ne'))
      let rn := P.pbcMap (α (n + 1)) (β (n + 1)) (P.varTrajectory α β u₀ n) -
        P.equilibrium - (P.pbcJacobian (α (n + 1)) (β (n + 1))).mulVec zn
      have hstep : e (P.varTrajectory α β u₀ (n + 1) - P.equilibrium) =
          conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1))) (e zn) + e rn := by
        rw [varTrajectory_succ, conjCLM_apply, ← map_add]; congr 1; dsimp [rn, zn]; abel
      have hern : ‖e rn‖ ≤ c₁ * M * c₂ ^ 2 * ‖e zn‖ ^ 2 :=
        (he_le rn).trans <| (mul_le_mul_of_nonneg_left (hrem (hα n) (hβ n) hzn1) hc₁.le).trans <|
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hz_le zn) 2) hM_pos.le) hc₁.le).trans_eq (by ring)
      have hlin := ((conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1)))).le_opNorm (e zn)).trans
        (mul_le_mul_of_nonneg_right (hJ n) (norm_nonneg _))
      have hquad : c₁ * M * c₂ ^ 2 * ‖e zn‖ ≤ γ - lam :=
        (mul_le_mul_of_nonneg_left (hezn.trans (min_le_right _ _)) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
      rw [hstep]
      calc ‖conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1))) (e zn) + e rn‖
          ≤ (lam + c₁ * M * c₂ ^ 2 * ‖e zn‖) * ‖e zn‖ := by
            linarith [(norm_add_le _ (e rn)).trans (add_le_add hlin hern)]
        _ ≤ γ * (γ ^ n * ‖e (u₀ - P.equilibrium)‖) := (mul_le_mul_of_nonneg_right
            (by linarith) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ih hγ.1.le)
        _ = γ ^ (n + 1) * ‖e (u₀ - P.equilibrium)‖ := by rw [pow_succ']; ring
  intro n; exact (hz_le _).trans <| (mul_le_mul_of_nonneg_left (hiter n) hc₂.le).trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he_le _)
      (pow_nonneg hγ.1.le n)) hc₂.le).trans_eq (by ring)

/-- Pathwise-uniform local stochastic asymptotic stability under an arbitrary operator-norm
contraction condition: there exists deterministic `δ₀ > 0` such that almost surely every initial
state `u₀` with `‖u₀ - K‖ < δ₀` generates a trajectory converging to `K`. -/
theorem lem_locstabst0_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {α β l lbar lam : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hJ : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ‖conjCLM e (P.pbcJacobian (α + l * ξ n ω) (β + lbar * χ n ω))‖ ≤ lam) :
    ∃ δ₀ > 0, ∀ᵐ ω ∂μ, ∀ u₀ : Fin 2 → ℝ, ‖u₀ - P.equilibrium‖ < δ₀ →
      Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
        atTop (𝓝 P.equilibrium) := by
  obtain ⟨δ₀, hδ₀, C, _, γ, hγ, hbound⟩ := P.exists_uniform_norm_varTrajectory_sub_le_of_conjCLM_le
    e (B := 1) zero_le_one hlam.1.le hlam.2
  refine ⟨δ₀, hδ₀, ?_⟩; filter_upwards [ae_all_iff.mpr hJ] with ω hω u₀ hu₀
  have hbd n := hctrl.abs_one_sub_le_one (hnoise.ξ_abs_le_one (n + 1) ω)
    (hnoise.χ_abs_le_one (n + 1) ω)
  simp only [RickerParams.stochTrajectory_apply]; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hbound (fun k ↦ α + l * ξ k ω)
    (fun k ↦ β + lbar * χ k ω) (fun n ↦ (hbd n).1) (fun n ↦ (hbd n).2)
    (fun n ↦ hω (n + 1)) u₀ hu₀ n) ?_
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C).mul_const
    ‖u₀ - P.equilibrium‖

/-- Almost-sure local asymptotic stability of `P.equilibrium` under an arbitrary operator-norm
bound on the stochastically perturbed Jacobians. -/
theorem lem_locstabst0 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {α β l lbar lam : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hJ : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ‖conjCLM e (P.pbcJacobian (α + l * ξ n ω) (β + lbar * χ n ω))‖ ≤ lam) :
    ∃ δ₀ > 0, ∀ u₀ : Fin 2 → ℝ, ‖u₀ - P.equilibrium‖ < δ₀ → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
        atTop (𝓝 P.equilibrium) :=
  let ⟨δ₀, hδ₀, hae⟩ := P.lem_locstabst0_ae e hctrl hnoise hlam hJ
  ⟨δ₀, hδ₀, fun u₀ hu₀ ↦ hae.mono fun _ hω ↦ hω u₀ hu₀⟩

/-- Pathwise-uniform local stochastic asymptotic stability under the explicit $\ell^\infty$
lower-endpoint condition on `(α - l, β - lbar)`. -/
theorem cor_stlocst_ae {Ω : Type*} [MeasurableSpace Ω]
    {α β l lbar : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ)
    (hα_lo : α - l ∈ Set.Ioo (max (1 - 2 / (P.p * (1 + P.a))) 0) 1)
    (hβ_lo : β - lbar ∈ Set.Ioo (max (1 - 2 / (P.q * (1 + P.b))) 0) 1) :
    ∃ δ₀ > 0, ∀ᵐ ω ∂μ, ∀ u₀ : Fin 2 → ℝ, ‖u₀ - P.equilibrium‖ < δ₀ →
      Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
        atTop (𝓝 P.equilibrium) := by
  obtain ⟨lam, hlam, hnorm⟩ := P.exists_linftyOpNorm_pbcJacobian_le_lt_one
    hα_lo.1 hctrl.add_lt_one.1 hβ_lo.1 hctrl.add_lt_one.2
  refine P.lem_locstabst0_ae (LinearEquiv.refl ℝ (Fin 2 → ℝ)) hctrl hnoise hlam fun n ↦
    Eventually.of_forall fun ω ↦ ?_
  rw [norm_conjCLM_refl]
  have := abs_le.mp (hnoise.ξ_abs_le_one n ω); have := abs_le.mp (hnoise.χ_abs_le_one n ω)
  exact hnorm _ ⟨by nlinarith [hctrl.2.2.1.1], by nlinarith [hctrl.2.2.1.1]⟩ _
    ⟨by nlinarith [hctrl.2.2.2.1], by nlinarith [hctrl.2.2.2.1]⟩

/-- Almost-sure local asymptotic stability under the explicit $\ell^\infty$ lower-endpoint condition
on `(α - l, β - lbar)`. -/
theorem cor_stlocst {Ω : Type*} [MeasurableSpace Ω]
    {α β l lbar : ℝ} (hctrl : StochControlAdmissible α β l lbar)
    {ξ χ : ℕ → Ω → ℝ} {ν : Measure (ℝ × ℝ)} {μ : Measure Ω}
    (hnoise : NoiseAssumptions1 ξ χ ν μ)
    (hα_lo : α - l ∈ Set.Ioo (max (1 - 2 / (P.p * (1 + P.a))) 0) 1)
    (hβ_lo : β - lbar ∈ Set.Ioo (max (1 - 2 / (P.q * (1 + P.b))) 0) 1) :
    ∃ δ₀ > 0, ∀ u₀ : Fin 2 → ℝ, ‖u₀ - P.equilibrium‖ < δ₀ → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
        atTop (𝓝 P.equilibrium) :=
  let ⟨δ₀, hδ₀, hae⟩ := P.cor_stlocst_ae hctrl hnoise hα_lo hβ_lo
  ⟨δ₀, hδ₀, fun u₀ hu₀ ↦ hae.mono fun _ hω ↦ hω u₀ hu₀⟩

end StochasticLocalStability

end RickerParams

end Papers.arxiv_2512_10919
