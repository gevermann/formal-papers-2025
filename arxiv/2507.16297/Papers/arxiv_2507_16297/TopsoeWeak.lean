module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dietmar Ferger, "Epi-convergence in distribution of normal integrands with applications to sets
of epsilon-optimal solutions", arXiv:2507.16297 (v1), https://arxiv.org/abs/2507.16297. Original
paper copyright (c) 2025 Dietmar Ferger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba

import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Topsøe Weak Convergence, Arbitrary-Filter Portmanteau, and General Slutsky Theorems

This module develops Topsøe's open-set weak convergence of probability measures (`TendstoTopsoe`) on
arbitrary topological spaces (without Hausdorff or metrizability hypotheses), its random-variable
counterpart (`TendstoInDistributionTopsoe`), arbitrary-filter Portmanteau equivalence with weak
convergence in `ProbabilityMeasure`, the general Continuous Mapping Theorem without separation
axioms, and arbitrary-filter product-measure and Slutsky theorems.

## Main declarations

- **Topsøe weak convergence and basic API**:
  `Papers.arxiv_2507_16297.TendstoTopsoe`, `Papers.arxiv_2507_16297.tendstoTopsoe_def`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_iff`,
  `Papers.arxiv_2507_16297.TendstoTopsoe.mono_filter`,
  `Papers.arxiv_2507_16297.TendstoTopsoe.comp_tendsto`,
  `Papers.arxiv_2507_16297.TendstoTopsoe.mono_top`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_iff_forall_isClosed_limsup_le`.
- **General Topsøe Continuous Mapping Theorem**:
  `Papers.arxiv_2507_16297.TendstoTopsoe.map_of_continuous_measurable`,
  `Papers.arxiv_2507_16297.TendstoTopsoe.map_of_continuous`.
- **Topsøe convergence in distribution**:
  `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe`,
  `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_iff`,
  `Papers.arxiv_2507_16297.tendstoInDistributionTopsoe_const`,
  `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.mono_filter`,
  `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.comp_tendsto`,
  `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.continuous_comp_measurable`,
  `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.continuous_comp`,
  `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.mono_top`,
  `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.congr`.
- **Arbitrary-filter Portmanteau equivalence**:
  `Papers.arxiv_2507_16297.ProbabilityMeasure.tendsto_of_tendstoTopsoe`,
  `Papers.arxiv_2507_16297.ProbabilityMeasure.tendsto_iff_tendstoTopsoe`,
  `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.tendstoInDistribution`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_iff_tendstoInDistributionTopsoe`,
  `Papers.arxiv_2507_16297.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendstoTopsoe`.
- **Arbitrary-filter product convergence and Slutsky theorems**:
  `Papers.arxiv_2507_16297.ProbabilityMeasure.tendsto_prod_of_tendsto`,
  `Papers.arxiv_2507_16297.TendstoInDistribution.prodMk_of_indepFun`,
  `Papers.arxiv_2507_16297.TendstoInDistribution.prodMk_of_ae_const`.
- **Concrete examples on `ℝ` and `Fin 2`**:
  `Papers.arxiv_2507_16297.tendstoTopsoe_dirac_inv_add_one_real`,
  `Papers.arxiv_2507_16297.sierpinskiFinTwo`,
  `Papers.arxiv_2507_16297.isOpen_sierpinskiFinTwo_iff`,
  `Papers.arxiv_2507_16297.sierpinskiFinTwo_le_top`,
  `Papers.arxiv_2507_16297.opensMeasurableSpace_sierpinskiFinTwo`,
  `Papers.arxiv_2507_16297.continuous_real_const_of_sierpinskiFinTwo`,
  `Papers.arxiv_2507_16297.tendsto_dirac_zero_one_sierpinskiFinTwo`,
  `Papers.arxiv_2507_16297.not_tendstoTopsoe_dirac_zero_one_sierpinskiFinTwo`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_dirac_one_zero_sierpinskiFinTwo`,
  `Papers.arxiv_2507_16297.tendstoTopsoe_dirac_zero_one_indiscreteFinTwo`,
  `Papers.arxiv_2507_16297.sierpinski_vs_indiscrete_separation_finTwo`.

## Source correspondence

- `arXiv:2507.16297v1`:
  - Section 1 (weak convergence on $(\mathcal{F}, \tau_F)$): Topsøe weak convergence on arbitrary
    topological spaces (`Papers.arxiv_2507_16297.TendstoTopsoe`,
    `Papers.arxiv_2507_16297.ProbabilityMeasure.tendsto_iff_tendstoTopsoe`).
  - Section 4 (Corollary 1, Theorem 5, Remark 3): General Continuous Mapping Theorem
    (`Papers.arxiv_2507_16297.TendstoTopsoe.map_of_continuous_measurable`,
    `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.continuous_comp_measurable`), topology
    monotonicity (`Papers.arxiv_2507_16297.TendstoTopsoe.mono_top`,
    `Papers.arxiv_2507_16297.TendstoInDistributionTopsoe.mono_top`), and arbitrary-filter product
    and Slutsky convergence (`Papers.arxiv_2507_16297.ProbabilityMeasure.tendsto_prod_of_tendsto`,
    `Papers.arxiv_2507_16297.TendstoInDistribution.prodMk_of_indepFun`,
    `Papers.arxiv_2507_16297.TendstoInDistribution.prodMk_of_ae_const`).
-/

public section

open Filter Set BoundedContinuousFunction ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2507_16297

open MeasureTheory

section TendstoTopsoe

/-- Topsøe weak convergence of probability measures on an arbitrary topological space:
`μs` converges to `μ` along `l` if `(μ : Measure Y) O ≤ l.liminf (fun i ↦ (μs i : Measure Y) O)`
for every open set `O`. -/
@[expose, nolint defsWithUnderscore]
def TendstoTopsoe {ι Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μs : ι → ProbabilityMeasure Y) (l : Filter ι) (μ : ProbabilityMeasure Y) : Prop :=
  ∀ O : Set Y, IsOpen O → (μ : Measure Y) O ≤ l.liminf fun i ↦ (μs i : Measure Y) O

/-- Definitional equality unfolding `TendstoTopsoe`. -/
lemma tendstoTopsoe_def {ι Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μs : ι → ProbabilityMeasure Y) (l : Filter ι) (μ : ProbabilityMeasure Y) :
    TendstoTopsoe μs l μ =
      ∀ O : Set Y, IsOpen O → (μ : Measure Y) O ≤ l.liminf fun i ↦ (μs i : Measure Y) O :=
  rfl

@[simp, grind =]
lemma tendstoTopsoe_iff {ι Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l : Filter ι} {μ : ProbabilityMeasure Y} :
    TendstoTopsoe μs l μ ↔
      ∀ O : Set Y, IsOpen O → (μ : Measure Y) O ≤ l.liminf fun i ↦ (μs i : Measure Y) O :=
  Iff.rfl

/-- Topsøe weak convergence is preserved when passing to a finer filter. -/
theorem TendstoTopsoe.mono_filter {ι Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l₁ l₂ : Filter ι} {μ : ProbabilityMeasure Y}
    (h : TendstoTopsoe μs l₁ μ) (hl : l₂ ≤ l₁) :
    TendstoTopsoe μs l₂ μ :=
  fun O hO ↦ (h O hO).trans (Filter.liminf_le_liminf_of_le hl)

/-- Topsøe weak convergence pulls back along convergent maps of filters. -/
theorem TendstoTopsoe.comp_tendsto {ι κ Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l : Filter ι} {k : Filter κ} {u : κ → ι}
    {μ : ProbabilityMeasure Y} (h : TendstoTopsoe μs l μ) (hu : Tendsto u k l) :
    TendstoTopsoe (fun j ↦ μs (u j)) k μ :=
  fun O hO ↦ (h O hO).trans (Filter.liminf_le_liminf_of_le hu)

/-- A coarser topology (fewer open sets, `t₁ ≤ t₂`) preserves Topsøe weak convergence. -/
theorem TendstoTopsoe.mono_top {ι Y : Type*} {t₁ t₂ : TopologicalSpace Y} [MeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l : Filter ι} {μ : ProbabilityMeasure Y}
    (h : @TendstoTopsoe ι Y t₁ _ μs l μ) (hle : t₁ ≤ t₂) :
    @TendstoTopsoe ι Y t₂ _ μs l μ :=
  fun O hO ↦ h O (hle O hO)

/-- Closed-set `limsup` characterization of Topsøe weak convergence on `OpensMeasurableSpace`. -/
theorem tendstoTopsoe_iff_forall_isClosed_limsup_le {ι Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l : Filter ι} {μ : ProbabilityMeasure Y} :
    TendstoTopsoe μs l μ ↔
      ∀ F : Set Y, IsClosed F → l.limsup (fun i ↦ (μs i : Measure Y) F) ≤ (μ : Measure Y) F :=
  limsup_measure_closed_le_iff_liminf_measure_open_ge.symm

/-- **General Topsøe Continuous Mapping Theorem** for continuous measurable maps into arbitrary
`OpensMeasurableSpace` targets (no Hausdorffness or metrizability required). -/
theorem TendstoTopsoe.map_of_continuous_measurable {ι X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μs : ι → ProbabilityMeasure X} {l : Filter ι} {μ : ProbabilityMeasure X}
    {g : X → Y} (hg_cont : Continuous g) (hg_meas : Measurable g)
    (h : TendstoTopsoe μs l μ) :
    TendstoTopsoe (fun i ↦ (μs i).map g) l (μ.map g) := by
  intro O hO
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg_meas hO.measurableSet]
  exact h (g ⁻¹' O) (hO.preimage hg_cont)

/-- **Topsøe Continuous Mapping Theorem** for continuous maps into Borel spaces (no Hausdorffness
required). -/
theorem TendstoTopsoe.map_of_continuous {ι X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μs : ι → ProbabilityMeasure X} {l : Filter ι} {μ : ProbabilityMeasure X}
    {g : X → Y} (hg_cont : Continuous g) (h : TendstoTopsoe μs l μ) :
    TendstoTopsoe (fun i ↦ (μs i).map g) l (μ.map g) :=
  h.map_of_continuous_measurable hg_cont hg_cont.measurable

end TendstoTopsoe

section TendstoInDistributionTopsoe

section Defs

variable {ι E Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {m' : MeasurableSpace Ω'} {mE : MeasurableSpace E}

/-- Convergence in distribution in the Topsøe sense for random variables taking values in an
arbitrary topological measurable space `(E, OpensMeasurableSpace)`. -/
structure TendstoInDistributionTopsoe [TopologicalSpace E] [OpensMeasurableSpace E]
    (X : (i : ι) → Ω i → E) (l : Filter ι) (Z : Ω' → E)
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (μ' : Measure Ω' := by volume_tac) [IsProbabilityMeasure μ'] : Prop where
  /-- Each `X i` is a.e. measurable with respect to `μ i`. -/
  forall_aemeasurable : ∀ i, AEMeasurable (X i) (μ i)
  /-- The limit `Z` is a.e. measurable with respect to `μ'`. -/
  aemeasurable_limit : AEMeasurable Z μ' := by fun_prop
  /-- The pushforward probability laws converge in the Topsøe sense along `l`. -/
  tendstoTopsoe : TendstoTopsoe
    (fun i ↦ (⟨(μ i).map (X i), inferInstance⟩ : ProbabilityMeasure E))
    l ⟨μ'.map Z, inferInstance⟩

@[simp, grind =]
lemma tendstoInDistributionTopsoe_iff [TopologicalSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {l : Filter ι} {Z : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] :
    TendstoInDistributionTopsoe X l Z μ μ' ↔
      (∀ i, AEMeasurable (X i) (μ i)) ∧ AEMeasurable Z μ' ∧
        TendstoTopsoe
          (fun i ↦ (⟨(μ i).map (X i), inferInstance⟩ : ProbabilityMeasure E))
          l ⟨μ'.map Z, inferInstance⟩ :=
  ⟨fun h ↦ ⟨h.forall_aemeasurable, h.aemeasurable_limit, h.tendstoTopsoe⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A constant family of a.e. measurable random variables converges in distribution in the Topsøe
sense along any filter. -/
lemma tendstoInDistributionTopsoe_const [TopologicalSpace E] [OpensMeasurableSpace E]
    {Z : Ω' → E} {l : Filter ι} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (hZ : AEMeasurable Z μ') :
    TendstoInDistributionTopsoe (fun _ ↦ Z) l Z (fun _ ↦ μ') μ' where
  forall_aemeasurable _ := hZ
  aemeasurable_limit := hZ
  tendstoTopsoe O _ := by
    rcases l.eq_or_neBot with rfl | _
    · simp
    · simp [liminf_const]

/-- `TendstoInDistributionTopsoe` is preserved when passing to a finer filter. -/
theorem TendstoInDistributionTopsoe.mono_filter [TopologicalSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {l₁ l₂ : Filter ι} {Z : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : TendstoInDistributionTopsoe X l₁ Z μ μ') (hl : l₂ ≤ l₁) :
    TendstoInDistributionTopsoe X l₂ Z μ μ' :=
  ⟨h.forall_aemeasurable, h.aemeasurable_limit, h.tendstoTopsoe.mono_filter hl⟩

/-- `TendstoInDistributionTopsoe` pulls back along convergent maps of index filters. -/
theorem TendstoInDistributionTopsoe.comp_tendsto {κ : Type*}
    [TopologicalSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {l : Filter ι} {k : Filter κ} {u : κ → ι} {Z : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : TendstoInDistributionTopsoe X l Z μ μ') (hu : Tendsto u k l) :
    TendstoInDistributionTopsoe (fun j ↦ X (u j)) k Z (fun j ↦ μ (u j)) μ' :=
  ⟨fun j ↦ h.forall_aemeasurable (u j), h.aemeasurable_limit, h.tendstoTopsoe.comp_tendsto hu⟩

end Defs

/-- Continuous mapping theorem for `TendstoInDistributionTopsoe` with an explicitly measurable
continuous map into an `OpensMeasurableSpace` target. -/
theorem TendstoInDistributionTopsoe.continuous_comp_measurable
    {ι E F Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    {mE : MeasurableSpace E} {mF : MeasurableSpace F}
    [TopologicalSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [OpensMeasurableSpace F]
    {X : (i : ι) → Ω i → E} {l : Filter ι} {Z : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {g : E → F} (hg_cont : Continuous g) (hg_meas : Measurable g)
    (h : TendstoInDistributionTopsoe X l Z μ μ') :
    TendstoInDistributionTopsoe (fun n ↦ g ∘ X n) l (g ∘ Z) μ μ' where
  forall_aemeasurable n := hg_meas.comp_aemeasurable (h.forall_aemeasurable n)
  aemeasurable_limit := hg_meas.comp_aemeasurable h.aemeasurable_limit
  tendstoTopsoe := by
    have hmap := h.tendstoTopsoe.map_of_continuous_measurable hg_cont hg_meas
    intro O hO
    have h1 : ∀ i, (μ i).map (g ∘ X i) O = ((μ i).map (X i)).map g O := fun i ↦ by
      rw [AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (h.forall_aemeasurable i)]
    have h2 : μ'.map (g ∘ Z) O = (μ'.map Z).map g O := by
      rw [AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable h.aemeasurable_limit]
    change μ'.map (g ∘ Z) O ≤ l.liminf fun i ↦ (μ i).map (g ∘ X i) O
    have hgoal : (μ'.map Z).map g O ≤ l.liminf fun i ↦ ((μ i).map (X i)).map g O := hmap O hO
    simpa only [h1, h2] using hgoal

/-- Continuous mapping theorem for `TendstoInDistributionTopsoe` into a Borel space. -/
theorem TendstoInDistributionTopsoe.continuous_comp
    {ι E F Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    {mE : MeasurableSpace E} {mF : MeasurableSpace F}
    [TopologicalSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [BorelSpace F]
    {X : (i : ι) → Ω i → E} {l : Filter ι} {Z : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {g : E → F} (hg : Continuous g)
    (h : TendstoInDistributionTopsoe X l Z μ μ') :
    TendstoInDistributionTopsoe (fun n ↦ g ∘ X n) l (g ∘ Z) μ μ' :=
  h.continuous_comp_measurable hg hg.measurable

/-- Passing to a coarser topology (`t₁ ≤ t₂`) preserves `TendstoInDistributionTopsoe`. -/
theorem TendstoInDistributionTopsoe.mono_top
    {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} {mE : MeasurableSpace E}
    {t₁ t₂ : TopologicalSpace E} {h₁ : @OpensMeasurableSpace E t₁ mE}
    {X : (i : ι) → Ω i → E} {l : Filter ι} {Z : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : @TendstoInDistributionTopsoe ι E Ω' Ω m m' mE t₁ h₁ X l Z μ _ μ' _)
    (hle : t₁ ≤ t₂) :
    @TendstoInDistributionTopsoe ι E Ω' Ω m m' mE t₂
      ⟨le_trans (@borel_anti E _ _ hle) (@OpensMeasurableSpace.borel_le E t₁ mE h₁)⟩
      X l Z μ _ μ' _ := by
  let h₂ : @OpensMeasurableSpace E t₂ mE :=
    ⟨le_trans (@borel_anti E _ _ hle) (@OpensMeasurableSpace.borel_le E t₁ mE h₁)⟩
  rcases h with ⟨h_ae, h_lim, h_top⟩
  exact @TendstoInDistributionTopsoe.mk ι E Ω' Ω m m' mE t₂ h₂ X l Z μ _ μ' _
    h_ae h_lim (h_top.mono_top hle)

/-- `TendstoInDistributionTopsoe` is invariant under a.e. equality of variables and limit. -/
protected lemma TendstoInDistributionTopsoe.congr
    {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} {mE : MeasurableSpace E}
    [TopologicalSpace E] [OpensMeasurableSpace E]
    {X Y : (i : ι) → Ω i → E} {l : Filter ι} {Z T : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (hXY : ∀ i, X i =ᵐ[μ i] Y i) (hZT : Z =ᵐ[μ'] T)
    (h : TendstoInDistributionTopsoe X l Z μ μ') :
    TendstoInDistributionTopsoe Y l T μ μ' where
  forall_aemeasurable i := (h.forall_aemeasurable i).congr (hXY i)
  aemeasurable_limit := h.aemeasurable_limit.congr hZT
  tendstoTopsoe := by
    intro O hO
    have h1 : ∀ i, (μ i).map (Y i) O = (μ i).map (X i) O := fun i ↦ by
      rw [Measure.map_congr (hXY i).symm]
    have h2 : μ'.map T O = μ'.map Z O := by
      rw [Measure.map_congr hZT.symm]
    change μ'.map T O ≤ l.liminf fun i ↦ (μ i).map (Y i) O
    have htop : μ'.map Z O ≤ l.liminf fun i ↦ (μ i).map (X i) O := h.tendstoTopsoe O hO
    simpa only [h1, h2] using htop

end TendstoInDistributionTopsoe

section PortmanteauEquivalence

private lemma finset_sum_liminf_le {κ ι : Type*} {s : Finset κ} {l : Filter ι} [l.NeBot]
    {u : κ → ι → ℝ} (h_bdd : ∀ k ∈ s, ∀ i, 0 ≤ u k i ∧ u k i ≤ 1) :
    ∑ k ∈ s, l.liminf (u k) ≤ l.liminf (fun i ↦ ∑ k ∈ s, u k i) := by
  classical
  have hsum_bdd : ∀ t : Finset κ, (∀ k ∈ t, ∀ i, 0 ≤ u k i ∧ u k i ≤ 1) →
      l.IsBoundedUnder (· ≥ ·) (fun i ↦ ∑ k ∈ t, u k i) ∧
        l.IsBoundedUnder (· ≤ ·) (fun i ↦ ∑ k ∈ t, u k i) := by
    intro t ht
    refine ⟨isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun i ↦ ?_),
      isBoundedUnder_of_eventually_le (a := (t.card : ℝ)) (.of_forall fun i ↦ ?_)⟩
    · exact Finset.sum_nonneg fun k hk ↦ (ht k hk i).1
    · calc ∑ k ∈ t, u k i
        _ ≤ ∑ _k ∈ t, (1 : ℝ) := Finset.sum_le_sum fun k hk ↦ (ht k hk i).2
        _ = (t.card : ℝ) := by simp
  induction s using Finset.induction_on with
  | empty => simp [liminf_const]
  | insert a t hat ih =>
    have ht_bdd : ∀ k ∈ t, ∀ i, 0 ≤ u k i ∧ u k i ≤ 1 :=
      fun k hk i ↦ h_bdd k (Finset.mem_insert_of_mem hk) i
    have ha_bdd : ∀ i, 0 ≤ u a i ∧ u a i ≤ 1 := h_bdd a (Finset.mem_insert_self a t)
    have ha_ge : l.IsBoundedUnder (· ≥ ·) (u a) :=
      isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun i ↦ (ha_bdd i).1)
    have ha_le : l.IsBoundedUnder (· ≤ ·) (u a) :=
      isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun i ↦ (ha_bdd i).2)
    obtain ⟨ht_ge, ht_le⟩ := hsum_bdd t ht_bdd
    calc ∑ k ∈ insert a t, l.liminf (u k)
      _ = l.liminf (u a) + ∑ k ∈ t, l.liminf (u k) := Finset.sum_insert hat
      _ ≤ l.liminf (u a) + l.liminf (fun i ↦ ∑ k ∈ t, u k i) :=
        add_le_add_right (ih ht_bdd) _
      _ ≤ l.liminf (fun i ↦ u a i + ∑ k ∈ t, u k i) :=
        le_liminf_add ha_ge ha_le ht_ge ht_le.isCoboundedUnder_ge
      _ = l.liminf (fun i ↦ ∑ k ∈ insert a t, u k i) := by
        simp_rw [Finset.sum_insert hat]

private lemma layercake_finset_bounds {Y : Type*} (g : Y → ℝ)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) {N : ℕ} (hN : 0 < N) (y : Y) :
    g y ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ({x : Y | (k : ℝ) / N < g x}).indicator (fun _ ↦ (1 : ℝ)) y ∧
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ({x : Y | (k : ℝ) / N < g x}).indicator (fun _ ↦ (1 : ℝ)) y ≤ g y + (N : ℝ)⁻¹ := by
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun k ↦ (k : ℝ) / N < g y)
  have hsum_eq : ∑ k ∈ Finset.range N,
      ({x : Y | (k : ℝ) / N < g x}).indicator (fun _ ↦ (1 : ℝ)) y = (S.card : ℝ) := by
    have hterm : ∀ k, ({x : Y | (k : ℝ) / N < g x}).indicator (fun _ ↦ (1 : ℝ)) y =
        if (k : ℝ) / N < g y then (1 : ℝ) else 0 := fun k ↦ by
      simp [Set.indicator]
    simp_rw [hterm]
    simp [S]
  rw [hsum_eq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · by_cases hfull : ((Finset.range N) \ S).Nonempty
    · let k₀ : ℕ := (Finset.range N \ S).min' hfull
      have hk₀_mem : k₀ ∈ Finset.range N \ S := Finset.min'_mem _ hfull
      have hk₀_min : ∀ j ∈ Finset.range N \ S, k₀ ≤ j := fun j hj ↦ Finset.min'_le _ j hj
      have hk₀_range : k₀ ∈ Finset.range N := (Finset.mem_sdiff.mp hk₀_mem).1
      have hk₀_notS : k₀ ∉ S := (Finset.mem_sdiff.mp hk₀_mem).2
      have hgk₀ : g y ≤ (k₀ : ℝ) / N := by
        by_contra hlt
        push Not at hlt
        exact hk₀_notS (Finset.mem_filter.mpr ⟨hk₀_range, hlt⟩)
      have hsub : Finset.range k₀ ⊆ S := by
        intro j hj
        have hjk₀ : j < k₀ := Finset.mem_range.mp hj
        have hj_range : j ∈ Finset.range N :=
          Finset.mem_range.mpr (hjk₀.trans (Finset.mem_range.mp hk₀_range))
        by_contra hj_notS
        have hj_diff : j ∈ Finset.range N \ S := Finset.mem_sdiff.mpr ⟨hj_range, hj_notS⟩
        exact Nat.not_lt.mpr (hk₀_min j hj_diff) hjk₀
      have hcard : (k₀ : ℝ) ≤ (S.card : ℝ) := by
        have hk₀_card := Finset.card_le_card hsub
        rw [Finset.card_range] at hk₀_card
        exact_mod_cast hk₀_card
      calc g y ≤ (k₀ : ℝ) / N := hgk₀
        _ = (N : ℝ)⁻¹ * (k₀ : ℝ) := by rw [div_eq_inv_mul, mul_comm]
        _ ≤ (N : ℝ)⁻¹ * (S.card : ℝ) := by gcongr
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hfull
      have hcard_eq : S.card = N := by
        have h1 : N ≤ S.card := by
          simpa [Finset.card_range] using Finset.card_le_card hfull
        have h2 : S.card ≤ N := by
          simpa [Finset.card_range] using Finset.card_filter_le (Finset.range N) _
        exact le_antisymm h2 h1
      calc g y ≤ 1 := hg1 y
        _ = (N : ℝ)⁻¹ * (N : ℝ) := (inv_mul_cancel₀ hN_pos.ne').symm
        _ = (N : ℝ)⁻¹ * (S.card : ℝ) := by simp [hcard_eq]
  · by_cases hS : S.Nonempty
    · let k₁ : ℕ := S.max' hS
      have hk₁_mem : k₁ ∈ S := Finset.max'_mem S hS
      have hk₁_max : ∀ j ∈ S, j ≤ k₁ := fun j hj ↦ Finset.le_max' S j hj
      have hk₁_lt : (k₁ : ℝ) / N < g y := (Finset.mem_filter.mp hk₁_mem).2
      have hsub : S ⊆ Finset.range (k₁ + 1) := by
        intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hk₁_max j hj))
      have hcard : (S.card : ℝ) ≤ (k₁ : ℝ) + 1 := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        exact_mod_cast hle
      calc (N : ℝ)⁻¹ * (S.card : ℝ)
        _ ≤ (N : ℝ)⁻¹ * ((k₁ : ℝ) + 1) := by gcongr
        _ = (k₁ : ℝ) / N + (N : ℝ)⁻¹ := by ring
        _ ≤ g y + (N : ℝ)⁻¹ := add_le_add hk₁_lt.le le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      simp only [hS, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact add_nonneg (hg0 y) (inv_nonneg.mpr hN_pos.le)

private lemma integral_le_liminf_of_zero_le_le_one {ι Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l : Filter ι} [l.NeBot] {μ : ProbabilityMeasure Y}
    (h : TendstoTopsoe μs l μ) (g : Y →ᵇ ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) :
    ∫ y, g y ∂(μ : Measure Y) ≤ l.liminf fun i ↦ ∫ y, g y ∂(μs i : Measure Y) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let N : ℕ := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_lt : (N : ℝ)⁻¹ < ε := by
    simpa [N, one_div, Nat.cast_add, Nat.cast_one] using hn
  let O : ℕ → Set Y := fun k ↦ {y : Y | (k : ℝ) / N < g y}
  have hO_open : ∀ k, IsOpen (O k) := fun k ↦ isOpen_lt continuous_const g.continuous
  have hO_meas : ∀ k, MeasurableSet (O k) := fun k ↦ (hO_open k).measurableSet
  let hN_fn : Y → ℝ :=
    fun y ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (O k).indicator (1 : Y → ℝ) y
  have hbounds : ∀ y, g y ≤ hN_fn y ∧ hN_fn y ≤ g y + (N : ℝ)⁻¹ :=
    fun y ↦ layercake_finset_bounds g hg0 hg1 hN y
  have hint_ind : ∀ (ν : ProbabilityMeasure Y) (k : ℕ),
      Integrable (fun y ↦ (O k).indicator (1 : Y → ℝ) y) (ν : Measure Y) :=
    fun ν k ↦ (integrable_const (1 : ℝ)).indicator (hO_meas k)
  have hint_hN : ∀ ν : ProbabilityMeasure Y, Integrable hN_fn (ν : Measure Y) := fun ν ↦
    (integrable_finsetSum (Finset.range N) fun k _ ↦ hint_ind ν k).const_mul (N : ℝ)⁻¹
  have hint_eq : ∀ ν : ProbabilityMeasure Y,
      ∫ y, hN_fn y ∂(ν : Measure Y) =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (ν : Measure Y).real (O k) :=
    fun ν ↦ by
      simp only [hN_fn, integral_const_mul]
      rw [integral_finsetSum (Finset.range N) fun k _ ↦ hint_ind ν k]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact integral_indicator_one (hO_meas k)
  have h_top_real : ∀ k, (μ : Measure Y).real (O k) ≤
      l.liminf fun i ↦ (μs i : Measure Y).real (O k) := fun k ↦ by
    have htop := h (O k) (hO_open k)
    have hle1 : ∀ i, (μs i : Measure Y) (O k) ≤ 1 := fun i ↦ prob_le_one
    have hlim_le : l.liminf (fun i ↦ (μs i : Measure Y) (O k)) ≤ 1 :=
      liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨i, hi⟩ := hb.exists
        exact hi.trans (hle1 i)
    have hlim_ne_top : l.liminf (fun i ↦ (μs i : Measure Y) (O k)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hlim_le
    have hreal_mono := ENNReal.toReal_mono hlim_ne_top htop
    have h_eq := ENNReal.liminf_toReal_eq (f := l) ENNReal.one_ne_top (.of_forall hle1)
    simpa [Measure.real_def, h_eq] using hreal_mono
  have hsum_lim : ∑ k ∈ Finset.range N, l.liminf (fun i ↦ (μs i : Measure Y).real (O k)) ≤
      l.liminf (fun i ↦ ∑ k ∈ Finset.range N, (μs i : Measure Y).real (O k)) :=
    finset_sum_liminf_le fun k _ i ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsum_bdd_ge : l.IsBoundedUnder (· ≥ ·)
      (fun i ↦ ∑ k ∈ Finset.range N, (μs i : Measure Y).real (O k)) :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (.of_forall fun i ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have hsum_bdd_le : l.IsBoundedUnder (· ≤ ·)
      (fun i ↦ ∑ k ∈ Finset.range N, (μs i : Measure Y).real (O k)) :=
    isBoundedUnder_of_eventually_le (a := (N : ℝ)) (.of_forall fun i ↦ by
      calc ∑ k ∈ Finset.range N, (μs i : Measure Y).real (O k)
        _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
        _ = (N : ℝ) := by simp)
  have hmul_lim :
      (N : ℝ)⁻¹ * l.liminf (fun i ↦ ∑ k ∈ Finset.range N, (μs i : Measure Y).real (O k)) =
        l.liminf (fun i ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (μs i : Measure Y).real (O k)) :=
    Monotone.map_liminf_of_continuousAt
      (fun a b hab ↦ mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hN_pos.le))
      _ (continuous_const.mul continuous_id).continuousAt
      hsum_bdd_le.isCoboundedUnder_ge hsum_bdd_ge
  have hg_bdd_range := BoundedContinuousFunction.isBounded_range_integral
    (fun i ↦ (μs i : Measure Y)) g
  have hg_bdd_le : l.IsBoundedUnder (· ≤ ·) (fun i ↦ ∫ y, g y ∂(μs i : Measure Y)) :=
    BddAbove.isBoundedUnder l.univ_mem (by simpa using hg_bdd_range.bddAbove)
  have hg_bdd_ge : l.IsBoundedUnder (· ≥ ·) (fun i ↦ ∫ y, g y ∂(μs i : Measure Y)) :=
    BddBelow.isBoundedUnder l.univ_mem (by simpa using hg_bdd_range.bddBelow)
  have hhN_le_g : ∀ i, ∫ y, hN_fn y ∂(μs i : Measure Y) ≤
      (∫ y, g y ∂(μs i : Measure Y)) + (N : ℝ)⁻¹ := fun i ↦ by
    calc ∫ y, hN_fn y ∂(μs i : Measure Y)
      _ ≤ ∫ y, (g y + (N : ℝ)⁻¹) ∂(μs i : Measure Y) :=
        integral_mono (hint_hN (μs i)) ((g.integrable _).add (integrable_const _))
          (fun y ↦ (hbounds y).2)
      _ = (∫ y, g y ∂(μs i : Measure Y)) + (N : ℝ)⁻¹ := by
        rw [integral_add (g.integrable _) (integrable_const _), integral_const]
        simp
  have hhN_bdd_ge : l.IsBoundedUnder (· ≥ ·) (fun i ↦ ∫ y, hN_fn y ∂(μs i : Measure Y)) :=
    isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun i ↦ by
      rw [hint_eq (μs i)]
      exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))
  have hg_add_cobdd : l.IsCoboundedUnder (· ≥ ·)
      (fun i ↦ (∫ y, g y ∂(μs i : Measure Y)) + (N : ℝ)⁻¹) :=
    (isBoundedUnder_of_eventually_le (a := ‖g‖ + (N : ℝ)⁻¹) (.of_forall fun i ↦ by
      have hi_le : ∫ y, g y ∂(μs i : Measure Y) ≤ ‖g‖ :=
        (le_abs_self _).trans (by
          simpa [Real.norm_eq_abs] using g.norm_integral_le_norm (μs i : Measure Y))
      exact add_le_add_left hi_le (N : ℝ)⁻¹)).isCoboundedUnder_ge
  have hlim_hN_le : l.liminf (fun i ↦ ∫ y, hN_fn y ∂(μs i : Measure Y)) ≤
      l.liminf (fun i ↦ (∫ y, g y ∂(μs i : Measure Y)) + (N : ℝ)⁻¹) :=
    liminf_le_liminf (.of_forall hhN_le_g) hhN_bdd_ge hg_add_cobdd
  have hlim_add : l.liminf (fun i ↦ (∫ y, g y ∂(μs i : Measure Y)) + (N : ℝ)⁻¹) =
      (l.liminf fun i ↦ ∫ y, g y ∂(μs i : Measure Y)) + (N : ℝ)⁻¹ :=
    liminf_add_const l (fun i ↦ ∫ y, g y ∂(μs i : Measure Y)) (N : ℝ)⁻¹
      hg_bdd_le.isCoboundedUnder_ge hg_bdd_ge
  calc ∫ y, g y ∂(μ : Measure Y)
    _ ≤ ∫ y, hN_fn y ∂(μ : Measure Y) :=
      integral_mono (g.integrable _) (hint_hN μ) (fun y ↦ (hbounds y).1)
    _ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (μ : Measure Y).real (O k) := hint_eq μ
    _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, l.liminf (fun i ↦ (μs i : Measure Y).real (O k)) := by
      gcongr with k _
      exact h_top_real k
    _ ≤ (N : ℝ)⁻¹ * l.liminf (fun i ↦ ∑ k ∈ Finset.range N, (μs i : Measure Y).real (O k)) := by
      gcongr
    _ = l.liminf (fun i ↦ ∫ y, hN_fn y ∂(μs i : Measure Y)) := by
      rw [hmul_lim]
      exact liminf_congr (.of_forall fun i ↦ (hint_eq (μs i)).symm)
    _ ≤ l.liminf (fun i ↦ (∫ y, g y ∂(μs i : Measure Y)) + (N : ℝ)⁻¹) := hlim_hN_le
    _ = (l.liminf fun i ↦ ∫ y, g y ∂(μs i : Measure Y)) + (N : ℝ)⁻¹ := hlim_add
    _ ≤ (l.liminf fun i ↦ ∫ y, g y ∂(μs i : Measure Y)) + ε :=
      add_le_add_right hN_lt.le _

/-- On any `OpensMeasurableSpace`, Topsøe weak convergence along an arbitrary filter `l` implies
weak convergence in `ProbabilityMeasure`. -/
theorem ProbabilityMeasure.tendsto_of_tendstoTopsoe {ι Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l : Filter ι} {μ : ProbabilityMeasure Y}
    (h : TendstoTopsoe μs l μ) :
    Tendsto μs l (𝓝 μ) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
    fun f hf ↦ ?_
  let M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  let g : Y →ᵇ ℝ := M⁻¹ • f
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ mul_nonneg (inv_nonneg.mpr hM_pos.le) (hf y)
  have hg1 : ∀ y, g y ≤ 1 := fun y ↦ by
    have hfy : f y ≤ ‖f‖ := (le_abs_self (f y)).trans (by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
    have hle : M⁻¹ * f y ≤ M⁻¹ * M :=
      mul_le_mul_of_nonneg_left (hfy.trans (le_add_of_nonneg_right zero_le_one))
        (inv_nonneg.mpr hM_pos.le)
    simpa [g, smul_eq_mul, inv_mul_cancel₀ hM_pos.ne'] using hle
  have hg_lim := integral_le_liminf_of_zero_le_le_one h g hg0 hg1
  have hf_bdd_range := BoundedContinuousFunction.isBounded_range_integral
    (fun i ↦ (μs i : Measure Y)) f
  have hf_bdd_le : l.IsBoundedUnder (· ≤ ·) (fun i ↦ ∫ y, f y ∂(μs i : Measure Y)) :=
    BddAbove.isBoundedUnder l.univ_mem (by simpa using hf_bdd_range.bddAbove)
  have hf_bdd_ge : l.IsBoundedUnder (· ≥ ·) (fun i ↦ ∫ y, f y ∂(μs i : Measure Y)) :=
    BddBelow.isBoundedUnder l.univ_mem (by simpa using hf_bdd_range.bddBelow)
  have hmul_lim : M⁻¹ * l.liminf (fun i ↦ ∫ y, f y ∂(μs i : Measure Y)) =
      l.liminf (fun i ↦ M⁻¹ * ∫ y, f y ∂(μs i : Measure Y)) :=
    Monotone.map_liminf_of_continuousAt
      (fun a b hab ↦ mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hM_pos.le))
      _ (continuous_const.mul continuous_id).continuousAt
      hf_bdd_le.isCoboundedUnder_ge hf_bdd_ge
  have hg_eq_mu : ∫ y, g y ∂(μ : Measure Y) = M⁻¹ * ∫ y, f y ∂(μ : Measure Y) := by
    change ∫ y, M⁻¹ * f y ∂(μ : Measure Y) = M⁻¹ * ∫ y, f y ∂(μ : Measure Y)
    exact integral_const_mul M⁻¹ _
  have hg_eq_i : (fun i ↦ ∫ y, g y ∂(μs i : Measure Y)) =
      fun i ↦ M⁻¹ * ∫ y, f y ∂(μs i : Measure Y) := by
    ext i
    change ∫ y, M⁻¹ * f y ∂(μs i : Measure Y) = M⁻¹ * ∫ y, f y ∂(μs i : Measure Y)
    exact integral_const_mul M⁻¹ _
  rw [hg_eq_mu, hg_eq_i, ← hmul_lim] at hg_lim
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hM_pos)).mp hg_lim

/-- **Arbitrary-filter Portmanteau equivalence**: under `HasOuterApproxClosed` and
`OpensMeasurableSpace`, weak convergence in `ProbabilityMeasure` along any filter `l` is
equivalent to Topsøe weak convergence. -/
theorem ProbabilityMeasure.tendsto_iff_tendstoTopsoe {ι Y : Type*}
    [TopologicalSpace Y] [HasOuterApproxClosed Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l : Filter ι} {μ : ProbabilityMeasure Y} :
    Tendsto μs l (𝓝 μ) ↔ TendstoTopsoe μs l μ :=
  ⟨fun h _ hO ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hO,
    ProbabilityMeasure.tendsto_of_tendstoTopsoe⟩

/-- Topsøe convergence in distribution implies convergence in distribution in `ProbabilityMeasure`
for any filter `l`. -/
theorem TendstoInDistributionTopsoe.tendstoInDistribution
    {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} {mE : MeasurableSpace E}
    [TopologicalSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {l : Filter ι} {Z : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : TendstoInDistributionTopsoe X l Z μ μ') :
    TendstoInDistribution X l Z μ μ' :=
  ⟨h.forall_aemeasurable, h.aemeasurable_limit,
    ProbabilityMeasure.tendsto_of_tendstoTopsoe h.tendstoTopsoe⟩

/-- **Arbitrary-filter Portmanteau equivalence for random variables**: under `HasOuterApproxClosed`
and `OpensMeasurableSpace`, `TendstoInDistribution` and `TendstoInDistributionTopsoe` coincide for
every filter `l`. -/
theorem tendstoInDistribution_iff_tendstoInDistributionTopsoe
    {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} {mE : MeasurableSpace E}
    [TopologicalSpace E] [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {l : Filter ι} {Z : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] :
    TendstoInDistribution X l Z μ μ' ↔ TendstoInDistributionTopsoe X l Z μ μ' :=
  ⟨fun h ↦ ⟨h.forall_aemeasurable, h.aemeasurable_limit,
      ProbabilityMeasure.tendsto_iff_tendstoTopsoe.mp h.tendsto⟩,
    TendstoInDistributionTopsoe.tendstoInDistribution⟩

/-- Continuity-set convergence under Topsøe weak convergence for arbitrary filters. -/
theorem ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendstoTopsoe {ι Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μs : ι → ProbabilityMeasure Y} {l : Filter ι} {μ : ProbabilityMeasure Y}
    (h : TendstoTopsoe μs l μ) {B : Set Y} (hB : (μ : Measure Y) (frontier B) = 0) :
    Tendsto (fun i ↦ (μs i : Measure Y) B) l (𝓝 ((μ : Measure Y) B)) :=
  tendsto_measure_of_null_frontier h hB

end PortmanteauEquivalence

section SlutskyAndProduct

/-- Arbitrary-filter weak convergence of product probability measures on second-countable Borel
metric spaces. -/
theorem ProbabilityMeasure.tendsto_prod_of_tendsto {ι Y₁ Y₂ : Type*}
    [MetricSpace Y₁] [SecondCountableTopology Y₁] [MeasurableSpace Y₁] [BorelSpace Y₁]
    [MetricSpace Y₂] [SecondCountableTopology Y₂] [MeasurableSpace Y₂] [BorelSpace Y₂]
    {μs : ι → ProbabilityMeasure Y₁} {νs : ι → ProbabilityMeasure Y₂}
    {l : Filter ι} {μ : ProbabilityMeasure Y₁} {ν : ProbabilityMeasure Y₂}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) :
    Tendsto (β := ProbabilityMeasure (Y₁ × Y₂))
      (fun i ↦ ⟨(μs i : Measure Y₁).prod (νs i : Measure Y₂), inferInstance⟩)
      l (𝓝 ⟨(μ : Measure Y₁).prod (ν : Measure Y₂), inferInstance⟩) := by
  change Tendsto (fun i ↦ (μs i).prod (νs i)) l (𝓝 (μ.prod ν))
  exact (ProbabilityMeasure.continuous_prod.tendsto (μ, ν)).comp (hμ.prodMk_nhds hν)

/-- **Arbitrary-filter Slutsky / Product Convergence for independent pairs**: joint convergence in
distribution along any filter `l` when `(X i, W i)` are `P i`-independent and `(Z, ε)` are
`P'`-independent. -/
theorem TendstoInDistribution.prodMk_of_indepFun
    {ι Y₁ Y₂ Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    {mY₁ : MeasurableSpace Y₁} {mY₂ : MeasurableSpace Y₂}
    [MetricSpace Y₁] [SecondCountableTopology Y₁] [BorelSpace Y₁]
    [MetricSpace Y₂] [SecondCountableTopology Y₂] [BorelSpace Y₂]
    {X : (i : ι) → Ω i → Y₁} {W : (i : ι) → Ω i → Y₂} {l : Filter ι}
    {Z : Ω' → Y₁} {ε : Ω' → Y₂}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hX : TendstoInDistribution X l Z P P') (hW : TendstoInDistribution W l ε P P')
    (hXW : ∀ i, IndepFun (X i) (W i) (P i)) (hZε : IndepFun Z ε P') :
    TendstoInDistribution (fun i ω ↦ (X i ω, W i ω)) l (fun ω' ↦ (Z ω', ε ω')) P P' where
  forall_aemeasurable i := (hX.forall_aemeasurable i).prodMk (hW.forall_aemeasurable i)
  aemeasurable_limit := hX.aemeasurable_limit.prodMk hW.aemeasurable_limit
  tendsto := by
    have hprod := ProbabilityMeasure.tendsto_prod_of_tendsto hX.tendsto hW.tendsto
    have h_fn : (fun i ↦ (⟨(P i).map (fun ω ↦ (X i ω, W i ω)), inferInstance⟩ :
          ProbabilityMeasure (Y₁ × Y₂))) =
        fun i ↦ (⟨((P i).map (X i)).prod ((P i).map (W i)), inferInstance⟩ :
          ProbabilityMeasure (Y₁ × Y₂)) := by
      ext i : 1
      exact Subtype.ext ((hXW i).map_prod_eq_prod_map_map
        (hX.forall_aemeasurable i) (hW.forall_aemeasurable i))
    have h_lim : (⟨P'.map (fun ω' ↦ (Z ω', ε ω')), inferInstance⟩ :
        ProbabilityMeasure (Y₁ × Y₂)) =
        (⟨(P'.map Z).prod (P'.map ε), inferInstance⟩ : ProbabilityMeasure (Y₁ × Y₂)) :=
      Subtype.ext (hZε.map_prod_eq_prod_map_map hX.aemeasurable_limit hW.aemeasurable_limit)
    rw [h_fn, h_lim]
    exact hprod

/-- **Arbitrary-filter Slutsky theorem** when the second coordinate converges in distribution to an
almost-surely constant limit (with no independence or countable-generation hypotheses). -/
theorem TendstoInDistribution.prodMk_of_ae_const
    {ι Y₁ Y₂ Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    {mY₁ : MeasurableSpace Y₁} {mY₂ : MeasurableSpace Y₂}
    [MetricSpace Y₁] [BorelSpace Y₁]
    [MetricSpace Y₂] [SecondCountableTopology Y₂] [BorelSpace Y₂]
    {X : (i : ι) → Ω i → Y₁} {W : (i : ι) → Ω i → Y₂} {l : Filter ι}
    {Z : Ω' → Y₁} {ε : Ω' → Y₂}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hX : TendstoInDistribution X l Z P P') (hW : TendstoInDistribution W l ε P P')
    (hε : ∃ c : Y₂, ε =ᵐ[P'] Function.const Ω' c) :
    TendstoInDistribution (fun i ω ↦ (X i ω, W i ω)) l (fun ω' ↦ (Z ω', ε ω')) P P' := by
  refine ⟨fun i ↦ (hX.forall_aemeasurable i).prodMk (hW.forall_aemeasurable i),
    hX.aemeasurable_limit.prodMk hW.aemeasurable_limit, ?_⟩
  obtain ⟨c, hc⟩ := hε
  have hX_top : TendstoTopsoe
      (fun i ↦ (⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure Y₁))
      l ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.tendsto_iff_tendstoTopsoe.mp hX.tendsto
  have hW_top : TendstoTopsoe
      (fun i ↦ (⟨(P i).map (W i), inferInstance⟩ : ProbabilityMeasure Y₂))
      l ⟨P'.map ε, inferInstance⟩ :=
    ProbabilityMeasure.tendsto_iff_tendstoTopsoe.mp hW.tendsto
  have hW_dirac : P'.map ε = Measure.dirac c := by
    rw [Measure.map_congr hc]
    change P'.map (fun _ ↦ c) = Measure.dirac c
    rw [Measure.map_const, measure_univ, one_smul]
  have h_compl_tendsto : ∀ n : ℕ,
      Tendsto (fun i ↦ ((P i).map (W i)) (Metric.ball c (1 / ((n : ℝ) + 1)))ᶜ) l (𝓝 0) := by
    intro n
    let V : Set Y₂ := Metric.ball c (1 / ((n : ℝ) + 1))
    have hV_closed : IsClosed Vᶜ := (Metric.isOpen_ball (x := c)).isClosed_compl
    have hsup := tendstoTopsoe_iff_forall_isClosed_limsup_le.mp hW_top Vᶜ hV_closed
    have hdirac_null : (P'.map ε) Vᶜ = 0 := by
      rw [hW_dirac, Measure.dirac_apply' c hV_closed.measurableSet]
      have hmem : c ∈ V := Metric.mem_ball_self (by positivity)
      simp [hmem]
    simp only [ProbabilityMeasure.coe_mk, hdirac_null, nonpos_iff_eq_zero] at hsup
    refine tendsto_order.2 ⟨fun a ha ↦ absurd ha (not_lt_of_ge bot_le), fun a ha ↦ ?_⟩
    exact eventually_lt_of_limsup_lt (hsup.trans_lt ha)
  refine ProbabilityMeasure.tendsto_of_tendstoTopsoe fun O hO ↦ ?_
  have hlim_congr : P'.map (fun ω' ↦ (Z ω', ε ω')) = P'.map (fun ω' ↦ (Z ω', c)) := by
    refine Measure.map_congr ?_
    filter_upwards [hc] with ω' hω'
    exact Prod.ext rfl hω'
  let G : Set Y₁ := {x : Y₁ | (x, c) ∈ O}
  have hG_map : (P'.map (fun ω' ↦ (Z ω', ε ω'))) O = (P'.map Z) G := by
    rw [hlim_congr, Measure.map_apply_of_aemeasurable
      (hX.aemeasurable_limit.prodMk aemeasurable_const) hO.measurableSet]
    have hG_open : IsOpen G := hO.preimage (continuous_id.prodMk continuous_const)
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable_limit hG_open.measurableSet]
    rfl
  let A : ℕ → Set Y₁ :=
    fun n ↦ ⋃ (U : Set Y₁) (_ : IsOpen U ∧ U ×ˢ Metric.ball c (1 / ((n : ℝ) + 1)) ⊆ O), U
  have hA_open : ∀ n, IsOpen (A n) := fun n ↦
    isOpen_iUnion fun U ↦ isOpen_iUnion fun hU ↦ hU.1
  have hA_mono : Monotone A := by
    intro m n hmn
    refine iUnion₂_mono' fun U (hU : IsOpen U ∧ U ×ˢ Metric.ball c (1 / ((m : ℝ) + 1)) ⊆ O) ↦
      ⟨U, ⟨hU.1, ?_⟩, Subset.rfl⟩
    refine Subset.trans (Set.prod_mono_right ?_) hU.2
    exact Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hA_prod : ∀ n, A n ×ˢ Metric.ball c (1 / ((n : ℝ) + 1)) ⊆ O := by
    rintro n ⟨x, y⟩ ⟨hx, hy⟩
    simp only [A, mem_iUnion, exists_prop] at hx
    obtain ⟨U, ⟨_, hUO⟩, hxU⟩ := hx
    exact hUO ⟨hxU, hy⟩
  have hA_union : (⋃ n, A n) = G := by
    ext x
    simp only [mem_iUnion, A, exists_prop, G, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, U, ⟨_, hUO⟩, hxU⟩
      exact hUO ⟨hxU, Metric.mem_ball_self (by positivity)⟩
    · intro hxc
      obtain ⟨U, V, hU_open, hV_open, hxU, hcV, hUVO⟩ := isOpen_prod_iff.mp hO x c hxc
      obtain ⟨r, hr_pos, hrV⟩ := Metric.isOpen_iff.mp hV_open c hcV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
      refine ⟨n, U, ⟨hU_open, ?_⟩, hxU⟩
      exact (Set.prod_mono_right ((Metric.ball_subset_ball hn.le).trans hrV)).trans hUVO
  have hA_le : ∀ n, (P'.map Z) (A n) ≤
      l.liminf fun i ↦ ((P i).map (fun ω ↦ (X i ω, W i ω))) O := by
    intro n
    have hX_An := hX_top (A n) (hA_open n)
    simp only [ProbabilityMeasure.coe_mk] at hX_An
    have h_step : ∀ i, (P i).map (X i) (A n) ≤
        ((P i).map (fun ω ↦ (X i ω, W i ω))) O +
          ((P i).map (W i)) (Metric.ball c (1 / ((n : ℝ) + 1)))ᶜ := by
      intro i
      rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable i) (hA_open n).measurableSet,
        Measure.map_apply_of_aemeasurable
          ((hX.forall_aemeasurable i).prodMk (hW.forall_aemeasurable i)) hO.measurableSet,
        Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable i)
          (Metric.isOpen_ball (x := c)).isClosed_compl.measurableSet]
      have hsub : X i ⁻¹' A n ⊆
          (fun ω ↦ (X i ω, W i ω)) ⁻¹' O ∪
            W i ⁻¹' (Metric.ball c (1 / ((n : ℝ) + 1)))ᶜ := by
        intro ω hω
        by_cases hWω : W i ω ∈ Metric.ball c (1 / ((n : ℝ) + 1))
        · exact Or.inl (hA_prod n ⟨hω, hWω⟩)
        · exact Or.inr hWω
      exact (measure_mono hsub).trans (measure_union_le _ _)
    calc (P'.map Z) (A n)
      _ ≤ l.liminf fun i ↦ (P i).map (X i) (A n) := hX_An
      _ ≤ l.liminf fun i ↦ ((P i).map (fun ω ↦ (X i ω, W i ω))) O +
          ((P i).map (W i)) (Metric.ball c (1 / ((n : ℝ) + 1)))ᶜ :=
        liminf_le_liminf (.of_forall h_step)
      _ = l.liminf fun i ↦ ((P i).map (fun ω ↦ (X i ω, W i ω))) O :=
        ENNReal.liminf_add_of_right_tendsto_zero (h_compl_tendsto n) _
  rw [ProbabilityMeasure.coe_mk, hG_map, ← hA_union, hA_mono.measure_iUnion]
  exact iSup_le hA_le

end SlutskyAndProduct

section Witnesses

/-- Positive witness: Dirac measures `δ_{1/(n+1)}` converge in the Topsøe sense to `δ_0`
on `ℝ`. -/
theorem tendstoTopsoe_dirac_inv_add_one_real :
    TendstoTopsoe (fun n : ℕ ↦ diracProba (((n : ℝ) + 1)⁻¹)) atTop (diracProba (0 : ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_tendstoTopsoe.mp ?_
  have h_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ((continuous_diracProba (X := ℝ)).tendsto (0 : ℝ)).comp h_tend

/-- The Sierpinski topology on `Fin 2` in which `1` is open and `0` is closed
(open sets are `∅`, `{1}`, and `Set.univ`). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def sierpinskiFinTwo : TopologicalSpace (Fin 2) where
  IsOpen s := (0 : Fin 2) ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h0 := by
    rw [hs h0.1, ht h0.2, Set.univ_inter]
  isOpen_sUnion S hS h0 := by
    obtain ⟨s, hsS, h0s⟩ := Set.mem_sUnion.mp h0
    exact Set.eq_univ_iff_forall.mpr fun x ↦
      Set.mem_sUnion.mpr ⟨s, hsS, by rw [hS s hsS h0s]; trivial⟩

@[simp]
lemma isOpen_sierpinskiFinTwo_iff {s : Set (Fin 2)} :
    @IsOpen (Fin 2) sierpinskiFinTwo s ↔ ((0 : Fin 2) ∈ s → s = Set.univ) :=
  Iff.rfl

/-- The indiscrete topology `⊤` on `Fin 2` is coarser than `sierpinskiFinTwo`. -/
lemma sierpinskiFinTwo_le_top : sierpinskiFinTwo ≤ (⊤ : TopologicalSpace (Fin 2)) :=
  le_top

/-- Every Sierpinski-open subset of `Fin 2` is measurable under the discrete `MeasurableSpace`. -/
lemma opensMeasurableSpace_sierpinskiFinTwo :
    @OpensMeasurableSpace (Fin 2) sierpinskiFinTwo inferInstance :=
  @OpensMeasurableSpace.mk (Fin 2) sierpinskiFinTwo inferInstance fun _ _ ↦ .of_discrete

/-- Every real-valued function continuous with respect to `sierpinskiFinTwo` is constant. -/
lemma continuous_real_const_of_sierpinskiFinTwo {f : Fin 2 → ℝ}
    (hf : @Continuous (Fin 2) ℝ sierpinskiFinTwo inferInstance f) :
    f 0 = f 1 := by
  by_contra hne
  have hopen : @IsOpen (Fin 2) sierpinskiFinTwo (f ⁻¹' ({f 1} : Set ℝ)ᶜ) :=
    @IsOpen.preimage (Fin 2) ℝ sierpinskiFinTwo inferInstance f hf _ isOpen_compl_singleton
  have h0 : (0 : Fin 2) ∈ f ⁻¹' ({f 1} : Set ℝ)ᶜ := by simp [hne]
  have huniv : f ⁻¹' ({f 1} : Set ℝ)ᶜ = Set.univ :=
    isOpen_sierpinskiFinTwo_iff.mp hopen h0
  have h1 : (1 : Fin 2) ∈ f ⁻¹' ({f 1} : Set ℝ)ᶜ := by rw [huniv]; trivial
  simp at h1

/-- In `ProbabilityMeasure (Fin 2)` endowed with the Sierpinski weak topology, the constant sequence
`diracProba 0` converges to `diracProba 1`. -/
theorem tendsto_dirac_zero_one_sierpinskiFinTwo :
    Tendsto (fun _ : ℕ ↦ diracProba (0 : Fin 2)) atTop
      (@nhds (ProbabilityMeasure (Fin 2))
        (@ProbabilityMeasure.instTopologicalSpace (Fin 2) _ sierpinskiFinTwo
          opensMeasurableSpace_sierpinskiFinTwo)
        (diracProba (1 : Fin 2))) := by
  let tS := sierpinskiFinTwo
  let hm : @OpensMeasurableSpace (Fin 2) tS inferInstance := opensMeasurableSpace_sierpinskiFinTwo
  refine (@ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
    (Fin 2) _ tS hm ℕ atTop (fun _ ↦ diracProba (0 : Fin 2)) (diracProba (1 : Fin 2))).mpr ?_
  intro f
  have hf_cont : @Continuous (Fin 2) ℝ tS inferInstance f :=
    @BoundedContinuousFunction.continuous (Fin 2) ℝ tS _ f
  have hf_eq : f 0 = f 1 := continuous_real_const_of_sierpinskiFinTwo hf_cont
  have hint0 : ∫ x, f x ∂(diracProba (0 : Fin 2) : Measure (Fin 2)) = f 0 := by
    simp [diracProba]
  have hint1 : ∫ x, f x ∂(diracProba (1 : Fin 2) : Measure (Fin 2)) = f 1 := by
    simp [diracProba]
  simp only [hint0, hint1, hf_eq]
  exact tendsto_const_nhds

/-- Separation witness: `diracProba 0` does NOT converge in the Topsøe sense to `diracProba 1`
under `sierpinskiFinTwo`. -/
theorem not_tendstoTopsoe_dirac_zero_one_sierpinskiFinTwo :
    ¬ @TendstoTopsoe ℕ (Fin 2) sierpinskiFinTwo _
      (fun _ ↦ diracProba (0 : Fin 2)) atTop (diracProba (1 : Fin 2)) := by
  intro h
  have hO : @IsOpen (Fin 2) sierpinskiFinTwo {(1 : Fin 2)} := by
    intro h0
    exfalso
    simp at h0
  have hle := h {(1 : Fin 2)} hO
  simp [diracProba] at hle

/-- Asymmetry witness: `diracProba 1` DOES converge in the Topsøe sense to `diracProba 0` under
`sierpinskiFinTwo`. -/
theorem tendstoTopsoe_dirac_one_zero_sierpinskiFinTwo :
    @TendstoTopsoe ℕ (Fin 2) sierpinskiFinTwo _
      (fun _ ↦ diracProba (1 : Fin 2)) atTop (diracProba (0 : Fin 2)) := by
  intro O hO
  by_cases h0 : (0 : Fin 2) ∈ O
  · rw [isOpen_sierpinskiFinTwo_iff.mp hO h0]
    simp [diracProba]
  · simp [diracProba, h0]

/-- In the coarser indiscrete topology `⊤` on `Fin 2`, `diracProba 0` converges in the Topsøe
sense to `diracProba 1`. -/
theorem tendstoTopsoe_dirac_zero_one_indiscreteFinTwo :
    @TendstoTopsoe ℕ (Fin 2) ⊤ _
      (fun _ ↦ diracProba (0 : Fin 2)) atTop (diracProba (1 : Fin 2)) := by
  intro O hO
  rcases (TopologicalSpace.isOpen_top_iff O).mp hO with rfl | rfl <;> simp [diracProba]

/-- Combined separation witness on `Fin 2`: `sierpinskiFinTwo` is finer than the indiscrete
topology `⊤`, `ProbabilityMeasure` weak convergence holds for `diracProba 0 → diracProba 1` under
`sierpinskiFinTwo`, Topsøe convergence fails under `sierpinskiFinTwo`, and Topsøe convergence holds
under `⊤`. -/
theorem sierpinski_vs_indiscrete_separation_finTwo :
    sierpinskiFinTwo ≤ (⊤ : TopologicalSpace (Fin 2)) ∧
      Tendsto (fun _ : ℕ ↦ diracProba (0 : Fin 2)) atTop
        (@nhds (ProbabilityMeasure (Fin 2))
          (@ProbabilityMeasure.instTopologicalSpace (Fin 2) _ sierpinskiFinTwo
            opensMeasurableSpace_sierpinskiFinTwo)
          (diracProba (1 : Fin 2))) ∧
      ¬ @TendstoTopsoe ℕ (Fin 2) sierpinskiFinTwo _
        (fun _ ↦ diracProba (0 : Fin 2)) atTop (diracProba (1 : Fin 2)) ∧
      @TendstoTopsoe ℕ (Fin 2) ⊤ _
        (fun _ ↦ diracProba (0 : Fin 2)) atTop (diracProba (1 : Fin 2)) :=
  ⟨sierpinskiFinTwo_le_top, tendsto_dirac_zero_one_sierpinskiFinTwo,
    not_tendstoTopsoe_dirac_zero_one_sierpinskiFinTwo,
    tendstoTopsoe_dirac_zero_one_indiscreteFinTwo⟩

end Witnesses

end Papers.arxiv_2507_16297
