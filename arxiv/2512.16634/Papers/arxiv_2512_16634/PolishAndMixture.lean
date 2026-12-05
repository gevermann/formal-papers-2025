module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.LinearProgramDuality
public import Papers.arxiv_2512_16634.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous

/-!
# Polish-Space Optimal Transport, Mixture Inequalities, and the Six-State Example

This module formalizes Sections 2.2 (general Polish-space primal attainment and
Kantorovich--Rubinstein duality), 2.2.3 (the six-state line-metric example and coupling
modification), and 5.2.2(1) (mixture Wasserstein inequality for disaggregation measures) of
Fabian Michel, *"Wasserstein error bounds for aggregations of continuous-time Markov chains"*
(`arXiv:2512.16634`), establishing:

1. **Polish-space primal attainment and Kantorovich--Rubinstein duality**:
   `exists_isOptimalCoupling_of_lowerSemicontinuous`,
   `exists_isOptimalCoupling_wassersteinEDist_one`,
   `wassersteinEDist_one_eq_iSup_bounded_lipschitz`,
   `wassersteinEDist_one_eq_iSup_polish`,
   `transportCost_eq_iSup_of_lowerSemicontinuous_measurable`, and
   `transportCost_eq_iSup_of_lowerSemicontinuous` (covering arbitrary lower-semicontinuous
   metrics on a Polish space even when they do not induce the Polish topology, such as the
   discrete metric on `ℝ`).
2. **Mixture Wasserstein inequalities**: `wassersteinEDist_one_sum_smul_le`,
   `wassersteinEDist_one_mixture_toReal_le`,
   `wassersteinEDist_one_disagg_mixture_le`, and
   `wassersteinVec_sum_smul_le`.
3. **Six-state line-metric example**: `LineSixState`,
   `lineSixP`, `lineSixQ`,
   `lineSixCoupling1`, `lineSixCoupling2`,
   `lineSixPotential`, proving that `lineSixCoupling1` fails
   `HasNoSimulInOutFlow` while `lineSixCoupling2` and `lineSixPotential` satisfy all conditions
   (i)--(iv) of optimal primal/dual equivalence with `wassersteinVec lineSixP lineSixQ = 39 / 40`.

## Main declarations

* `Papers.«arxiv-2512.16634».exists_isOptimalCoupling_of_lowerSemicontinuous`,
  `Papers.«arxiv-2512.16634».exists_isOptimalCoupling_wassersteinEDist_one`,
  `Papers.«arxiv-2512.16634».wassersteinEDist_one_eq_iSup_bounded_lipschitz`,
  `Papers.«arxiv-2512.16634».wassersteinEDist_one_eq_iSup_polish`,
  `Papers.«arxiv-2512.16634».transportCost_eq_iSup_of_lowerSemicontinuous_measurable`,
  `Papers.«arxiv-2512.16634».transportCost_eq_iSup_of_lowerSemicontinuous`,
  `Papers.«arxiv-2512.16634».lowerSemicontinuous_discrete_metric`.
* `Papers.«arxiv-2512.16634».wassersteinEDist_one_sum_smul_le`,
  `Papers.«arxiv-2512.16634».wassersteinEDist_one_mixture_toReal_le`,
  `Papers.«arxiv-2512.16634».wassersteinEDist_one_disagg_mixture_le`,
  `Papers.«arxiv-2512.16634».wassersteinVec_sum_smul_le`.
* `Papers.«arxiv-2512.16634».LineSixState`, `Papers.«arxiv-2512.16634».lineSixPos`,
  `Papers.«arxiv-2512.16634».lineSixP`, `Papers.«arxiv-2512.16634».lineSixQ`,
  `Papers.«arxiv-2512.16634».lineSixCoupling1`, `Papers.«arxiv-2512.16634».lineSixCoupling2`,
  `Papers.«arxiv-2512.16634».lineSixPotential`,
  `Papers.«arxiv-2512.16634».not_hasNoSimulInOutFlow_lineSixCoupling1`,
  `Papers.«arxiv-2512.16634».hasNoSimulInOutFlow_lineSixCoupling2`,
  `Papers.«arxiv-2512.16634».wassersteinVec_lineSixP_lineSixQ`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Sections 2.2, 2.2.3, 5.2.2(1)):
* Definition `\label{def:wasserstein_polish}` and `\eqref{eq:wasserstein_def_polish}`:
  `exists_isOptimalCoupling_of_lowerSemicontinuous`,
  `exists_isOptimalCoupling_wassersteinEDist_one`.
* Equation `\eqref{eq:wasserstein_dual_polish}`:
  `transportCost_eq_iSup_of_lowerSemicontinuous`,
  `transportCost_eq_iSup_of_lowerSemicontinuous_measurable`,
  `wassersteinEDist_one_eq_iSup_bounded_lipschitz`, `wassersteinEDist_one_eq_iSup_polish`.
* Section 5.2.2(1) mixture bound: `wassersteinEDist_one_sum_smul_le`,
  `wassersteinEDist_one_mixture_toReal_le`, `wassersteinEDist_one_disagg_mixture_le`,
  `wassersteinVec_sum_smul_le`.
* Section 2.2.3 (`\label{fig:wdist_example_metric}`, `\label{tab:wdist_example_coupling}`,
  `\label{tab:wdist_example_coupling_modified}`): `LineSixState`, `lineSixP`, `lineSixQ`,
  `lineSixCoupling1`, `lineSixCoupling2`, `lineSixPotential`,
  `not_hasNoSimulInOutFlow_lineSixCoupling1`, `hasNoSimulInOutFlow_lineSixCoupling2`,
  `wassersteinVec_lineSixP_lineSixQ`.

-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2512_16634

/-! ### 1. Polish-space optimal transport and Kantorovich--Rubinstein duality -/

section PolishOptimalTransport

private lemma lowerSemicontinuous_ennreal_ofReal_comp {α : Type*} [TopologicalSpace α]
    {g : α → ℝ} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ ENNReal.ofReal (g x)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | hatop
  · simp
  · by_cases ha0 : a = 0
    · subst ha0
      change IsOpen {x : α | (0 : ℝ≥0∞) < ENNReal.ofReal (g x)}
      have heq : {x : α | (0 : ℝ≥0∞) < ENNReal.ofReal (g x)} = {x : α | (0 : ℝ) < g x} := by
        ext x; simp [ENNReal.ofReal_pos]
      rw [heq]
      exact (lowerSemicontinuous_iff_isOpen_preimage.mp hg) 0
    · change IsOpen {x : α | a < ENNReal.ofReal (g x)}
      have heq : {x : α | a < ENNReal.ofReal (g x)} = {x : α | a.toReal < g x} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        exact ENNReal.lt_ofReal_iff_toReal_lt hatop
      rw [heq]
      exact (lowerSemicontinuous_iff_isOpen_preimage.mp hg) a.toReal

/-- Primal attainment for the extended nonnegative cost `fun z ↦ ENNReal.ofReal (d z.1 z.2)` of
any lower-semicontinuous function `d : S → S → ℝ` on a Polish Borel space `S` (where `d` need not
generate the Polish topology of `S`), for probability measures `μ` and `ν`. -/
theorem exists_isOptimalCoupling_of_lowerSemicontinuous {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (d : S → S → ℝ)
    (hd_lsc : LowerSemicontinuous fun z : S × S ↦ d z.1 z.2) (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure (S × S),
      IsOptimalCoupling (fun z : S × S ↦ ENNReal.ofReal (d z.1 z.2)) γ μ ν :=
  exists_isOptimalCoupling μ ν (lowerSemicontinuous_ennreal_ofReal_comp hd_lsc)

/-- Primal attainment for `TauCeti.wassersteinEDist 1` on a Polish pseudometric Borel space:
for any probability measures `μ` and `ν`, there exists a coupling `γ` whose expected extended
distance equals `TauCeti.wassersteinEDist 1 μ ν`. -/
theorem exists_isOptimalCoupling_wassersteinEDist_one {S : Type*} [PseudoMetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure (S × S), IsCoupling γ μ ν ∧
      ∫⁻ z : S × S, edist z.1 z.2 ∂γ = wassersteinEDist 1 μ ν := by
  obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling_edist μ ν
  refine ⟨γ, hγ.toIsCoupling, ?_⟩
  rw [hγ.lintegral_eq, wassersteinEDist_one_eq_transportCost measurable_edist]

/-- Bounded $1$-Lipschitz Kantorovich--Rubinstein duality on a Polish pseudometric Borel space
without finite-moment assumptions: for probability measures `μ` and `ν`,
`TauCeti.wassersteinEDist 1 μ ν` equals the supremum of `ENNReal.ofReal (∫ f dμ - ∫ f dν)` over
bounded $1$-Lipschitz functions `f : S → ℝ`. -/
theorem wassersteinEDist_one_eq_iSup_bounded_lipschitz {S : Type*} [PseudoMetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist 1 μ ν =
      ⨆ (f : S → ℝ) (_ : LipschitzWith 1 f) (_ : ∃ R : ℝ, ∀ x, |f x| ≤ R),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  refine le_antisymm ?_ ?_
  · let cs : ℕ → S × S → ℝ≥0∞ := fun n z ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * (n : ℝ)))
    have hcs_lsc : ∀ n : ℕ, LowerSemicontinuous (cs n) := fun n ↦
      (ENNReal.continuous_ofReal.comp (continuous_dist.min continuous_const)).lowerSemicontinuous
    have hcs_mono : Monotone cs := fun m n hmn z ↦ by
      refine ENNReal.ofReal_le_ofReal (min_le_min_left _ ?_)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) (by norm_num)
    have hsup_eq : (fun z : S × S ↦ ⨆ n : ℕ, cs n z) = fun z : S × S ↦ edist z.1 z.2 := by
      ext z
      rw [edist_dist]
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (dist z.1 z.2)
      have hmin : min (dist z.1 z.2) (2 * (n : ℝ)) = dist z.1 z.2 :=
        min_eq_left (hn.trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      calc
        ENNReal.ofReal (dist z.1 z.2) = cs n z := by dsimp only [cs]; rw [hmin]
        _ ≤ ⨆ m : ℕ, cs m z := le_iSup (fun m : ℕ ↦ cs m z) n
    have htc : wassersteinEDist 1 μ ν = ⨆ n : ℕ, transportCost (cs n) μ ν := by
      rw [wassersteinEDist_one_eq_transportCost measurable_edist, ← hsup_eq]
      exact transportCost_iSup_eq_iSup isTightMeasureSet_singleton isTightMeasureSet_singleton
        hcs_lsc hcs_mono
    rw [htc]
    refine iSup_le fun n ↦ ?_
    rw [transportCost_truncated_dist_eq_iSup (μ := μ) (ν := ν) (by simp : μ Set.univ = ν Set.univ)]
    refine iSup₂_le fun f hf ↦ iSup_le fun hfb ↦ ?_
    exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le ⟨(n : ℝ), fun x ↦ by
      simpa [Real.norm_eq_abs] using hfb x⟩ le_rfl))
  · refine iSup₂_le fun f hf ↦ iSup_le fun ⟨R, hR⟩ ↦ ?_
    have hiμ : Integrable f μ :=
      .of_bound hf.continuous.aestronglyMeasurable R (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hR x)
    have hiν : Integrable f ν :=
      .of_bound hf.continuous.aestronglyMeasurable R (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hR x)
    exact ofReal_integral_sub_integral_le_wassersteinEDist_one hf hiμ hiν

/-- Unbounded $1$-Lipschitz Kantorovich--Rubinstein duality on a Polish pseudometric Borel space
for probability measures `μ` and `ν` with finite first moments: `TauCeti.wassersteinEDist 1 μ ν`
equals the supremum of `ENNReal.ofReal (∫ f dμ - ∫ f dν)` over $1$-Lipschitz functions
`f : S → ℝ`. -/
theorem wassersteinEDist_one_eq_iSup_polish {S : Type*} [PseudoMetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ ν : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : HasFiniteMoment 1 μ) (hν : HasFiniteMoment 1 ν) :
    wassersteinEDist 1 μ ν =
      ⨆ (f : S → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) :=
  wassersteinEDist_one_eq_iSup hμ hν

private lemma lowerSemicontinuous_iInf_of_isCompact {S : Type*} [TopologicalSpace S]
    {K : Set S} (hK : IsCompact K) (hKne : K.Nonempty) {h : S × S → ℝ}
    (hh : LowerSemicontinuous h)
    (hbdd : ∀ x : S, BddBelow (Set.range fun y : K ↦ h (x, y.1))) :
    LowerSemicontinuous fun x : S ↦ ⨅ y : K, h (x, y.1) := by
  have : Nonempty K := hKne.to_subtype
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  change a < ⨅ y : K, h (x₀, y.1) at hx₀
  obtain ⟨a', ha, ha'⟩ := exists_between hx₀
  have hU_open : IsOpen {z : S × S | a' < h z} :=
    (lowerSemicontinuous_iff_isOpen_preimage.mp hh) a'
  have hsub : ({x₀} : Set S) ×ˢ K ⊆ {z : S × S | a' < h z} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ha'.trans_le (ciInf_le (hbdd x₀) ⟨y, hy⟩)
  obtain ⟨V, W, hV_open, _, hx₀V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU_open hsub
  refine Filter.mem_of_superset (hV_open.mem_nhds (hx₀V rfl)) fun x hxV ↦ ?_
  change a < ⨅ y : K, h (x, y.1)
  exact ha.trans_le (le_ciInf fun y ↦ (hVW ⟨hxV, hKW y.2⟩).le)

private lemma lowerSemicontinuous_min_const {S : Type*} [TopologicalSpace S] {g : S → ℝ}
    (hg : LowerSemicontinuous g) (M : ℝ) : LowerSemicontinuous fun x ↦ min (g x) M := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  change IsOpen {x : S | a < min (g x) M}
  by_cases ha : a < M
  · have heq : {x : S | a < min (g x) M} = {x : S | a < g x} := by
      ext x; simp [lt_min_iff, ha]
    rw [heq]
    exact (lowerSemicontinuous_iff_isOpen_preimage.mp hg) a
  · have heq : {x : S | a < min (g x) M} = ∅ := by
      ext x; simp [lt_min_iff, ha]
    rw [heq]
    exact isOpen_empty

private lemma abs_min_sub_min_le (u v M : ℝ) : |min u M - min v M| ≤ |u - v| := by
  have h : ∀ a b : ℝ, min a M - min b M ≤ |a - b| := fun a b ↦ by
    have : min a M ≤ min (b + |a - b|) (M + |a - b|) :=
      le_min ((min_le_left _ _).trans (by linarith [le_abs_self (a - b)]))
        ((min_le_right _ _).trans (by linarith [abs_nonneg (a - b)]))
    rw [min_add_add_right] at this
    linarith
  exact abs_le.mpr ⟨by linarith [h v u, abs_sub_comm u v], h u v⟩

/-- Kantorovich--Rubinstein duality over bounded Borel-measurable `1`-Lipschitz potentials for an
arbitrary lower-semicontinuous pseudometric `d : S → S → ℝ` on a Polish Borel space `S` (without
requiring `d` to generate the Polish topology, e.g., covering the discrete metric on `ℝ`). -/
theorem transportCost_eq_iSup_of_lowerSemicontinuous_measurable {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (d : S → S → ℝ)
    (hd_lsc : LowerSemicontinuous fun z : S × S ↦ d z.1 z.2) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_self : ∀ x, d x x = 0) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    transportCost (fun z : S × S ↦ ENNReal.ofReal (d z.1 z.2)) μ ν =
      ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∀ x y, |f x - f y| ≤ d x y)
          (_ : ∃ R : ℝ, ∀ x, |f x| ≤ R),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  let T : ℝ≥0∞ :=
    ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∀ x y, |f x - f y| ≤ d x y)
        (_ : ∃ R : ℝ, ∀ x, |f x| ≤ R),
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)
  change transportCost (fun z : S × S ↦ ENNReal.ofReal (d z.1 z.2)) μ ν = T
  refine le_antisymm ?_ ?_
  · have hlub := isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := μ) (ν := ν) (lowerSemicontinuous_ennreal_ofReal_comp hd_lsc)
    refine hlub.2 ?_
    rintro _ ⟨φ, ψ, hfeas_e, rfl⟩
    by_cases hT : T = ⊤
    · rw [hT]; exact le_top
    have hfeas : ∀ x y : S, φ x + ψ y ≤ d x y :=
      (dualFeasible_ofReal_iff (fun z ↦ hd_nonneg z.1 z.2) φ ψ).1 hfeas_e
    have hle_toReal : kantorovichDualValue μ ν φ ψ ≤ T.toReal := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let M : ℝ := max ‖φ‖ ‖ψ‖
      have hM : 0 ≤ M := le_trans (norm_nonneg φ) (le_max_left _ _)
      have hφM : ∀ x : S, |φ x| ≤ M := fun x ↦ by
        have hx : |φ x| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x
        exact hx.trans (le_max_left _ _)
      have hψM : ∀ y : S, |ψ y| ≤ M := fun y ↦ by
        have hy : |ψ y| ≤ ‖ψ‖ := by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm y
        exact hy.trans (le_max_right _ _)
      let δ : ℝ := ε / (2 * M + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      obtain ⟨K₀, hK₀, hνK₀⟩ :=
        (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
          (isTightMeasureSet_singleton (μ := ν))) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
      obtain ⟨x₀⟩ := ν.nonempty_of_neZero
      let K : Set S := K₀ ∪ {x₀}
      have hK : IsCompact K := hK₀.union isCompact_singleton
      have hKne : K.Nonempty := ⟨x₀, Or.inr rfl⟩
      have : Nonempty K := hKne.to_subtype
      have hνK : ν Kᶜ ≤ ENNReal.ofReal δ :=
        (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans (hνK₀ ν rfl)
      let h : S × S → ℝ := fun z ↦ d z.1 z.2 - ψ z.2
      have hψ_neg_lsc : LowerSemicontinuous (fun z : S × S ↦ -ψ z.2) :=
        ((ψ.continuous.comp continuous_snd).neg).lowerSemicontinuous
      have hh_lsc : LowerSemicontinuous h := by
        have hadd := hd_lsc.add hψ_neg_lsc
        simpa only [h, sub_eq_add_neg] using hadd
      have hbdd : ∀ x : S, BddBelow (Set.range fun y : K ↦ h (x, y.1)) := fun x ↦
        ⟨φ x, Set.forall_mem_range.2 fun y ↦ by dsimp only [h]; linarith [hfeas x y.1]⟩
      let g : S → ℝ := fun x ↦ ⨅ y : K, h (x, y.1)
      have hg_lsc : LowerSemicontinuous g :=
        lowerSemicontinuous_iInf_of_isCompact hK hKne hh_lsc hbdd
      let f : S → ℝ := fun x ↦ min (g x) M
      have hf_meas : Measurable f := (lowerSemicontinuous_min_const hg_lsc M).measurable
      have hφ_le_g : ∀ x : S, φ x ≤ g x := fun x ↦
        le_ciInf fun y ↦ by dsimp only [h]; linarith [hfeas x y.1]
      have hφ_le_f : ∀ x : S, φ x ≤ f x := fun x ↦
        le_min (hφ_le_g x) ((le_abs_self (φ x)).trans (hφM x))
      have hf_bdd : ∀ x : S, |f x| ≤ M := fun x ↦
        abs_le.mpr ⟨by linarith [(abs_le.mp (hφM x)).1, hφ_le_f x], min_le_right _ _⟩
      have hg_lip : ∀ a b : S, |g a - g b| ≤ d a b := fun a b ↦ by
        have hle : ∀ u v : S, g u - g v ≤ d u v := fun u v ↦ by
          have hsub : g u - d u v ≤ g v := le_ciInf fun y ↦ by
            have := ciInf_le (hbdd u) y
            dsimp only [h] at this ⊢
            linarith [hd_tri u v y.1]
          linarith
        exact abs_le.mpr ⟨by linarith [hle b a, hd_symm a b], hle a b⟩
      have hf_lip : ∀ a b : S, |f a - f b| ≤ d a b := fun a b ↦
        (abs_min_sub_min_le (g a) (g b) M).trans (hg_lip a b)
      have hf_int_μ : Integrable f μ :=
        .of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using hf_bdd x)
      have hf_int_ν : Integrable f ν :=
        .of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using hf_bdd x)
      have hμ_le : ∫ x, φ x ∂μ ≤ ∫ x, f x ∂μ := integral_mono (φ.integrable μ) hf_int_μ hφ_le_f
      have hKc_meas : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
      have hψf_le : ∀ y : S, ψ y + f y ≤ Kᶜ.indicator (fun _ ↦ 2 * M) y := fun y ↦ by
        by_cases hy : y ∈ K
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
          have hgy : g y ≤ -ψ y := by
            have := ciInf_le (hbdd y) ⟨y, hy⟩
            simpa only [h, hd_self y, zero_sub] using this
          linarith [min_le_left (g y) M]
        · rw [Set.indicator_of_mem hy]
          linarith [(abs_le.mp (hψM y)).2, (abs_le.mp (hf_bdd y)).2]
      have hind_int : Integrable (Kᶜ.indicator fun _ : S ↦ 2 * M) ν :=
        (integrable_const (2 * M)).indicator hKc_meas
      have hν_add : ∫ y, (ψ y + f y) ∂ν ≤ ν.real Kᶜ * (2 * M) := by
        have hmono := integral_mono ((ψ.integrable ν).add hf_int_ν) hind_int hψf_le
        simpa only [Pi.add_apply, integral_indicator_const _ hKc_meas, smul_eq_mul] using hmono
      have hν_real_le : ν.real Kᶜ ≤ δ := by
        calc
          ν.real Kᶜ = (ν Kᶜ).toReal := rfl
          _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hνK
          _ = δ := ENNReal.toReal_ofReal hδ.le
      have hδM_le : δ * (2 * M) ≤ ε := by
        rw [show δ * (2 * M) = ε * (2 * M / (2 * M + 1)) by dsimp only [δ]; ring]
        have hfrac : 2 * M / (2 * M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith
      have hν_le : ∫ y, ψ y ∂ν ≤ -∫ y, f y ∂ν + ε := by
        rw [integral_add (ψ.integrable ν) hf_int_ν] at hν_add
        have hmul : ν.real Kᶜ * (2 * M) ≤ δ * (2 * M) :=
          mul_le_mul_of_nonneg_right hν_real_le (by linarith)
        linarith
      have hf_le_T : ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ T :=
        le_iSup_of_le f (le_iSup_of_le hf_meas
          (le_iSup_of_le hf_lip (le_iSup_of_le ⟨M, hf_bdd⟩ le_rfl)))
      have hf_le_toReal : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ T.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hT).mp hf_le_T
      rw [kantorovichDualValue_def]
      linarith
    exact (ENNReal.ofReal_le_ofReal hle_toReal).trans_eq (ENNReal.ofReal_toReal hT)
  · refine iSup₂_le fun f hf_meas ↦ iSup₂_le fun hf_lip ⟨R, hf_bdd⟩ ↦ ?_
    have hiμ : Integrable f μ :=
      .of_bound hf_meas.aestronglyMeasurable R (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hf_bdd x)
    have hiν : Integrable f ν :=
      .of_bound hf_meas.aestronglyMeasurable R (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hf_bdd x)
    have hfeas : DualFeasible (fun z : S × S ↦ (ENNReal.ofReal (d z.1 z.2) : EReal))
        f (fun y ↦ -f y) := by
      rw [dualFeasible_ofReal_iff (fun z ↦ hd_nonneg z.1 z.2)]
      intro x y
      exact (le_abs_self _).trans (hf_lip x y)
    have hdual := hfeas.ofReal_kantorovichDualValue_le_transportCost hiμ hiν.neg
    simpa only [kantorovichDualValue_def, integral_neg, ← sub_eq_add_neg] using hdual

/-- Kantorovich--Rubinstein duality `\eqref{eq:wasserstein_dual_polish}` for an arbitrary
lower-semicontinuous pseudometric `d : S → S → ℝ` on a Polish Borel space `S`:
`W₁(μ, ν)` equals the supremum of `ENNReal.ofReal (∫ f dμ - ∫ f dν)` over bounded `1`-Lipschitz
functions `f : S → ℝ` integrable with respect to `μ` and `ν`. -/
theorem transportCost_eq_iSup_of_lowerSemicontinuous {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (d : S → S → ℝ)
    (hd_lsc : LowerSemicontinuous fun z : S × S ↦ d z.1 z.2) (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_self : ∀ x, d x x = 0) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    transportCost (fun z : S × S ↦ ENNReal.ofReal (d z.1 z.2)) μ ν =
      ⨆ (f : S → ℝ) (_ : Integrable f μ) (_ : Integrable f ν)
          (_ : ∀ x y, |f x - f y| ≤ d x y) (_ : ∃ R : ℝ, ∀ x, |f x| ≤ R),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
  refine le_antisymm ?_ ?_
  · rw [transportCost_eq_iSup_of_lowerSemicontinuous_measurable d hd_lsc hd_nonneg hd_self
      hd_symm hd_tri μ ν]
    refine iSup₂_le fun f hf_meas ↦ iSup₂_le fun hf_lip ⟨R, hf_bdd⟩ ↦ ?_
    have hiμ : Integrable f μ :=
      .of_bound hf_meas.aestronglyMeasurable R (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hf_bdd x)
    have hiν : Integrable f ν :=
      .of_bound hf_meas.aestronglyMeasurable R (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hf_bdd x)
    exact le_iSup_of_le f (le_iSup_of_le hiμ (le_iSup_of_le hiν
      (le_iSup_of_le hf_lip (le_iSup_of_le ⟨R, hf_bdd⟩ le_rfl))))
  · refine iSup₂_le fun f hiμ ↦ iSup₂_le fun hiν hf_lip ↦ iSup_le fun _ ↦ ?_
    have hfeas : DualFeasible (fun z : S × S ↦ (ENNReal.ofReal (d z.1 z.2) : EReal))
        f (fun y ↦ -f y) := by
      rw [dualFeasible_ofReal_iff (fun z ↦ hd_nonneg z.1 z.2)]
      intro x y
      exact (le_abs_self _).trans (hf_lip x y)
    have hdual := hfeas.ofReal_kantorovichDualValue_le_transportCost hiμ hiν.neg
    simpa only [kantorovichDualValue_def, integral_neg, ← sub_eq_add_neg] using hdual

/-- On any Hausdorff space `S` (in particular Polish spaces such as `ℝ`), the discrete metric
`fun x y ↦ if x = y then 0 else 1` is lower-semicontinuous on `S × S`, illustrating that
`transportCost_eq_iSup_of_lowerSemicontinuous` applies to non-continuous metrics. -/
theorem lowerSemicontinuous_discrete_metric {S : Type*} [TopologicalSpace S] [T2Space S]
    [DecidableEq S] :
    LowerSemicontinuous fun z : S × S ↦ if z.1 = z.2 then (0 : ℝ) else 1 := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  change IsOpen {z : S × S | a < if z.1 = z.2 then (0 : ℝ) else 1}
  by_cases ha0 : a < 0
  · have heq : {z : S × S | a < if z.1 = z.2 then (0 : ℝ) else 1} = Set.univ := by
      ext z; by_cases h : z.1 = z.2 <;> simp [h, ha0]; linarith
    rw [heq]; exact isOpen_univ
  · by_cases ha1 : a < 1
    · have heq : {z : S × S | a < if z.1 = z.2 then (0 : ℝ) else 1} =
          (Set.diagonal S)ᶜ := by
        ext z; by_cases h : z.1 = z.2 <;> simp [Set.diagonal, h, ha0, ha1]
      rw [heq]; exact isClosed_diagonal.isOpen_compl
    · have heq : {z : S × S | a < if z.1 = z.2 then (0 : ℝ) else 1} = ∅ := by
        ext z; by_cases h : z.1 = z.2 <;> simp [h, ha0, ha1]
      rw [heq]; exact isOpen_empty

end PolishOptimalTransport

/-! ### 2. Mixture $W_1$ inequalities -/

section MixtureInequalities

/-- Finite-mixture sublinearity of `TauCeti.wassersteinEDist 1` on a measurable extended
pseudometric space (with measurable `edist` on `S × S`): for any finite index set `s`, finite
weights `w : ι → ℝ≥0∞` (`w i ≠ ∞` for `i ∈ s`), and measure families `μ, ν : ι → Measure S`,
`W₁(∑ i ∈ s, w i • μ i, ∑ i ∈ s, w i • ν i) ≤ ∑ i ∈ s, w i * W₁(μ i, ν i)`. -/
theorem wassersteinEDist_one_sum_smul_le {ι S : Type*} [MeasurableSpace S] [PseudoEMetricSpace S]
    (hd : Measurable fun z : S × S ↦ edist z.1 z.2) (s : Finset ι) {w : ι → ℝ≥0∞}
    (hw : ∀ i ∈ s, w i ≠ ∞) (μ ν : ι → Measure S) :
    wassersteinEDist 1 (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤
      ∑ i ∈ s, w i * wassersteinEDist 1 (μ i) (ν i) := by
  simp only [wassersteinEDist_one_eq_transportCost hd]
  refine (transportCost_finset_sum_le s _ (fun i ↦ w i • μ i) (fun i ↦ w i • ν i)).trans ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [transportCost_smul (hw i hi)]

/-- Real-valued nonnegative finite-mixture bound for `TauCeti.wassersteinEDist 1`: for a finite
index type `ι`, nonnegative real weights `π : ι → ℝ`, measurable `edist` on `S × S`, and measure
families `a, b : ι → Measure S` with `wassersteinEDist 1 (a i) (b i) ≠ ∞` for all `i`,
`W₁(∑ i, ENNReal.ofReal (π i) • a i, ∑ i, ENNReal.ofReal (π i) • b i).toReal ≤
∑ i, π i * W₁(a i, b i).toReal`. -/
theorem wassersteinEDist_one_mixture_toReal_le {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    [PseudoEMetricSpace S] (hd : Measurable fun z : S × S ↦ edist z.1 z.2)
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (a b : ι → Measure S)
    (hfin : ∀ i, wassersteinEDist 1 (a i) (b i) ≠ ∞) :
    (wassersteinEDist 1
        (∑ i : ι, ENNReal.ofReal (π i) • a i)
        (∑ i : ι, ENNReal.ofReal (π i) • b i)).toReal ≤
      ∑ i : ι, π i * (wassersteinEDist 1 (a i) (b i)).toReal := by
  have hle := wassersteinEDist_one_sum_smul_le hd Finset.univ
    (w := fun i ↦ ENNReal.ofReal (π i)) (fun i _ ↦ ENNReal.ofReal_ne_top) a b
  have hsum_ne_top : (∑ i : ι, ENNReal.ofReal (π i) * wassersteinEDist 1 (a i) (b i)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)
  have hreal := ENNReal.toReal_mono hsum_ne_top hle
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i))] at hreal
  refine hreal.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ i)]

/-- Weighted mixture error bound for `TauCeti.wassersteinEDist 1`: for a finite index type
`SBar`, measurable `edist` on `S × S`, nonnegative real weights `π : SBar → ℝ`, measure families
`aggDist, kernelEvo : SBar → Measure S` with `wassersteinEDist 1 (aggDist i) (kernelEvo i) ≠ ∞`
and `(wassersteinEDist 1 (aggDist i) (kernelEvo i)).toReal ≤ b i` for all `i`, the real-valued
Wasserstein distance between the `π`-weighted mixtures is at most `∑ i, π i * b i`. -/
theorem wassersteinEDist_one_disagg_mixture_le {SBar S : Type*} [Fintype SBar] [MeasurableSpace S]
    [PseudoEMetricSpace S] (hd : Measurable fun z : S × S ↦ edist z.1 z.2)
    {π : SBar → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (aggDist kernelEvo : SBar → Measure S) (b : SBar → ℝ)
    (hb : ∀ i, (wassersteinEDist 1 (aggDist i) (kernelEvo i)).toReal ≤ b i)
    (hfin : ∀ i, wassersteinEDist 1 (aggDist i) (kernelEvo i) ≠ ∞) :
    (wassersteinEDist 1
        (∑ i : SBar, ENNReal.ofReal (π i) • aggDist i)
        (∑ i : SBar, ENNReal.ofReal (π i) • kernelEvo i)).toReal ≤
      ∑ i : SBar, π i * b i := by
  refine (wassersteinEDist_one_mixture_toReal_le hd hπ aggDist kernelEvo hfin).trans ?_
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i) (hπ i)

/-- Finite-state mixture inequality for `wassersteinVec`: for nonnegative weights `w : ι → ℝ` on
`s : Finset ι` and equal-mass nonnegative families `p, q : ι → S → ℝ` on `s`,
`wassersteinVec (∑ i ∈ s, w i • p i) (∑ i ∈ s, w i • q i) ≤`
`∑ i ∈ s, w i * wassersteinVec (p i) (q i)`. -/
theorem wassersteinVec_sum_smul_le {ι S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (p q : ι → S → ℝ)
    (hp : ∀ i ∈ s, ∀ x, 0 ≤ p i x) (hq : ∀ i ∈ s, ∀ x, 0 ≤ q i x)
    (hmass : ∀ i ∈ s, ∑ x, p i x = ∑ x, q i x) :
    wassersteinVec (∑ i ∈ s, w i • p i) (∑ i ∈ s, w i • q i) ≤
      ∑ i ∈ s, w i * wassersteinVec (p i) (q i) := by
  have hp_sum : ∀ x, 0 ≤ (∑ i ∈ s, w i • p i) x := fun x ↦ by
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hp i hi x)
  have hq_sum : ∀ x, 0 ≤ (∑ i ∈ s, w i • q i) x := fun x ↦ by
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hq i hi x)
  have hmass_sum : ∑ x, (∑ i ∈ s, w i • p i) x = ∑ x, (∑ i ∈ s, w i • q i) x := by
    calc
      ∑ x, (∑ i ∈ s, w i • p i) x = ∑ i ∈ s, ∑ x, w i * p i x := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_comm
      _ = ∑ i ∈ s, ∑ x, w i * q i x := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, hmass i hi]
      _ = ∑ x, (∑ i ∈ s, w i • q i) x := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_comm
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp_sum hq_sum hmass_sum
  rw [← hfeq]
  calc
    ((∑ i ∈ s, w i • p i) - (∑ i ∈ s, w i • q i)) ⬝ᵥ f
        = ∑ x : S, (∑ i ∈ s, w i * (p i x - q i x)) * f x := by
          rw [sub_dotProduct, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
            ← mul_sub, ← sub_mul]
    _ = ∑ i ∈ s, w i * ((p i - q i) ⬝ᵥ f) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Pi.sub_apply, mul_assoc]
    _ ≤ ∑ i ∈ s, w i * wassersteinVec (p i) (q i) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
          exact dotProduct_sub_le_wassersteinVec (hp i hi) (hq i hi) (hmass i hi) hf.isLipOne

end MixtureInequalities

/-! ### 3. Six-state line-metric example -/

section LineSixExample

/-- Six-state line-metric example space indexed by `Fin 6` (0-indexed for states `1`--`6`). -/
@[ext]
structure LineSixState where
  /-- Index in `Fin 6` (0-indexed for states `1..6`). -/
  val : Fin 6
  deriving DecidableEq

/-- `LineSixState` is finite (equivalent to `Fin 6`). -/
instance : Fintype LineSixState :=
  Fintype.ofEquiv (Fin 6) ⟨LineSixState.mk, LineSixState.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `LineSixState` is nonempty. -/
instance : Nonempty LineSixState := ⟨⟨0⟩⟩

/-- Line coordinates `(0, 2, 3, 4.5, 6, 7)` embedding `LineSixState` into `ℝ`. -/
noncomputable def lineSixPos : LineSixState → ℝ
  | ⟨0⟩ => 0
  | ⟨1⟩ => 2
  | ⟨2⟩ => 3
  | ⟨3⟩ => 9 / 2
  | ⟨4⟩ => 6
  | ⟨5⟩ => 7

/-- `lineSixPos` is injective on `LineSixState`. -/
theorem lineSixPos_injective : Function.Injective lineSixPos := by
  rintro ⟨a⟩ ⟨b⟩ hab
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [lineSixPos] at hab)

/-- Line metric on `LineSixState` induced by `lineSixPos : LineSixState → ℝ`. -/
noncomputable instance : MetricSpace LineSixState :=
  MetricSpace.induced lineSixPos lineSixPos_injective inferInstance

/-- Distance between two states in `LineSixState` equals `|lineSixPos r - lineSixPos s|`. -/
theorem dist_lineSixState_eq (r s : LineSixState) :
    dist r s = |lineSixPos r - lineSixPos s| :=
  rfl

/-- Diameter of `LineSixState` equals `7`. -/
theorem stateDiam_lineSixState : stateDiam LineSixState = 7 := by
  refine le_antisymm ?_ ?_
  · rw [stateDiam_def]
    refine Finset.sup'_le _ _ fun ⟨⟨a⟩, ⟨b⟩⟩ _ ↦ ?_
    fin_cases a <;> fin_cases b <;> norm_num [dist_lineSixState_eq, lineSixPos]
  · calc
      (7 : ℝ) = dist (⟨5⟩ : LineSixState) ⟨0⟩ := by
        norm_num [dist_lineSixState_eq, lineSixPos]
      _ ≤ stateDiam LineSixState := dist_le_stateDiam (⟨5⟩ : LineSixState) ⟨0⟩

/-- Distribution `p = (0.35, 0.25, 0.05, 0.25, 0.1, 0)` on `LineSixState`. -/
noncomputable def lineSixP : LineSixState → ℝ
  | ⟨0⟩ => 7 / 20
  | ⟨1⟩ => 1 / 4
  | ⟨2⟩ => 1 / 20
  | ⟨3⟩ => 1 / 4
  | ⟨4⟩ => 1 / 10
  | ⟨5⟩ => 0

/-- Distribution `q = (0.2, 0.45, 0.05, 0, 0.05, 0.25)` on `LineSixState`. -/
noncomputable def lineSixQ : LineSixState → ℝ
  | ⟨0⟩ => 1 / 5
  | ⟨1⟩ => 9 / 20
  | ⟨2⟩ => 1 / 20
  | ⟨3⟩ => 0
  | ⟨4⟩ => 1 / 20
  | ⟨5⟩ => 1 / 4

private lemma sum_lineSixState (f : LineSixState → ℝ) :
    ∑ s : LineSixState, f s =
      f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ + f ⟨3⟩ + f ⟨4⟩ + f ⟨5⟩ := by
  have heq : ∑ s : LineSixState, f s = ∑ i : Fin 6, f ⟨i⟩ :=
    Fintype.sum_equiv ⟨LineSixState.val, LineSixState.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _
      (fun _ ↦ rfl)
  rw [heq, Fin.sum_univ_six]

/-- `lineSixP` is a probability distribution. -/
theorem isProbDist_lineSixP : IsProbDist lineSixP := by
  refine ⟨fun ⟨i⟩ ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [lineSixP]
  · rw [sum_lineSixState]
    norm_num [lineSixP]

/-- `lineSixQ` is a probability distribution. -/
theorem isProbDist_lineSixQ : IsProbDist lineSixQ := by
  refine ⟨fun ⟨i⟩ ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [lineSixQ]
  · rw [sum_lineSixState]
    norm_num [lineSixQ]

/-- First discrete transport coupling `γ₁` between `lineSixP` and `lineSixQ` on `LineSixState`,
achieving cost `39 / 40` while admitting simultaneous inflow and outflow at states `⟨2⟩` and
`⟨4⟩`. -/
noncomputable def lineSixCoupling1 (r s : LineSixState) : ℝ :=
  match r.val, s.val with
  | 0, 0 => 1 / 5
  | 0, 1 => 3 / 20
  | 1, 1 => 1 / 4
  | 2, 1 => 1 / 20
  | 3, 2 => 1 / 20
  | 3, 4 => 1 / 20
  | 3, 5 => 3 / 20
  | 4, 5 => 1 / 10
  | _, _ => 0

/-- Second discrete transport coupling `γ₂` between `lineSixP` and `lineSixQ` on `LineSixState`,
obtained from `lineSixCoupling1` by rerouting simultaneous inflow and outflow at states `⟨2⟩` and
`⟨4⟩` to satisfy `HasNoSimulInOutFlow`. -/
noncomputable def lineSixCoupling2 (r s : LineSixState) : ℝ :=
  match r.val, s.val with
  | 0, 0 => 1 / 5
  | 0, 1 => 3 / 20
  | 1, 1 => 1 / 4
  | 2, 2 => 1 / 20
  | 3, 1 => 1 / 20
  | 3, 5 => 1 / 5
  | 4, 4 => 1 / 20
  | 4, 5 => 1 / 20
  | _, _ => 0

/-- Optimal bounded $1$-Lipschitz potential `f* = (2, 0, 1, 2.5, 1, 0)` corresponding to
`lineSixCoupling2`. -/
noncomputable def lineSixPotential : LineSixState → ℝ
  | ⟨0⟩ => 2
  | ⟨1⟩ => 0
  | ⟨2⟩ => 1
  | ⟨3⟩ => 5 / 2
  | ⟨4⟩ => 1
  | ⟨5⟩ => 0

/-- `lineSixCoupling1` is a discrete coupling between `lineSixP` and `lineSixQ`. -/
theorem isDiscreteCoupling_lineSixCoupling1 :
    MeasureTheory.IsDiscreteCoupling lineSixP lineSixQ lineSixCoupling1 := by
  refine ⟨fun ⟨r⟩ ⟨s⟩ ↦ ?_, fun ⟨r⟩ ↦ ?_, fun ⟨s⟩ ↦ ?_⟩
  · fin_cases r <;> fin_cases s <;> norm_num [lineSixCoupling1]
  · simp_rw [sum_lineSixState]
    fin_cases r <;> norm_num [lineSixCoupling1, lineSixP]
  · simp_rw [sum_lineSixState]
    fin_cases s <;> norm_num [lineSixCoupling1, lineSixQ]

/-- `lineSixCoupling1` has transport cost `0.975 = 39 / 40`. -/
theorem cost_lineSixCoupling1 :
    ∑ r : LineSixState, ∑ s : LineSixState, dist r s * lineSixCoupling1 r s = 39 / 40 := by
  simp_rw [sum_lineSixState]
  norm_num [dist_lineSixState_eq, lineSixPos, lineSixCoupling1]

/-- `lineSixCoupling1` violates `HasNoSimulInOutFlow` (for instance, at state `⟨2⟩`). -/
theorem not_hasNoSimulInOutFlow_lineSixCoupling1 : ¬ HasNoSimulInOutFlow lineSixCoupling1 := by
  intro hno
  rcases hno.out_eq_zero_or_in_eq_zero ⟨2⟩ with hout | hin
  · have hpos : lineSixCoupling1 ⟨2⟩ ⟨1⟩ ≤
        ∑ s ∈ Finset.univ.erase ⟨2⟩, lineSixCoupling1 ⟨2⟩ s :=
      Finset.single_le_sum (fun s _ ↦ isDiscreteCoupling_lineSixCoupling1.nonneg ⟨2⟩ s)
        (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)
    rw [hout] at hpos
    norm_num [lineSixCoupling1] at hpos
  · have hpos : lineSixCoupling1 ⟨3⟩ ⟨2⟩ ≤
        ∑ s ∈ Finset.univ.erase ⟨2⟩, lineSixCoupling1 s ⟨2⟩ :=
      Finset.single_le_sum (fun s _ ↦ isDiscreteCoupling_lineSixCoupling1.nonneg s ⟨2⟩)
        (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)
    rw [hin] at hpos
    norm_num [lineSixCoupling1] at hpos

/-- `lineSixCoupling2` is a discrete coupling between `lineSixP` and `lineSixQ`. -/
theorem isDiscreteCoupling_lineSixCoupling2 :
    MeasureTheory.IsDiscreteCoupling lineSixP lineSixQ lineSixCoupling2 := by
  refine ⟨fun ⟨r⟩ ⟨s⟩ ↦ ?_, fun ⟨r⟩ ↦ ?_, fun ⟨s⟩ ↦ ?_⟩
  · fin_cases r <;> fin_cases s <;> norm_num [lineSixCoupling2]
  · simp_rw [sum_lineSixState]
    fin_cases r <;> norm_num [lineSixCoupling2, lineSixP]
  · simp_rw [sum_lineSixState]
    fin_cases s <;> norm_num [lineSixCoupling2, lineSixQ]

/-- `lineSixCoupling2` has transport cost `0.975 = 39 / 40`. -/
theorem cost_lineSixCoupling2 :
    ∑ r : LineSixState, ∑ s : LineSixState, dist r s * lineSixCoupling2 r s = 39 / 40 := by
  simp_rw [sum_lineSixState]
  norm_num [dist_lineSixState_eq, lineSixPos, lineSixCoupling2]

/-- `lineSixCoupling2` satisfies `HasNoSimulInOutFlow`. -/
theorem hasNoSimulInOutFlow_lineSixCoupling2 : HasNoSimulInOutFlow lineSixCoupling2 := by
  intro ⟨r⟩
  have hrow : ∀ r₀ : LineSixState,
      ∑ s ∈ Finset.univ.erase r₀, lineSixCoupling2 r₀ s =
        (∑ s : LineSixState, lineSixCoupling2 r₀ s) - lineSixCoupling2 r₀ r₀ := fun r₀ ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
    ring
  have hcol : ∀ r₀ : LineSixState,
      ∑ s ∈ Finset.univ.erase r₀, lineSixCoupling2 s r₀ =
        (∑ s : LineSixState, lineSixCoupling2 s r₀) - lineSixCoupling2 r₀ r₀ := fun r₀ ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
    ring
  rw [hrow ⟨r⟩, hcol ⟨r⟩]
  simp_rw [sum_lineSixState]
  fin_cases r
  · right; norm_num [lineSixCoupling2]
  · left; norm_num [lineSixCoupling2]
  · left; norm_num [lineSixCoupling2]
  · right; norm_num [lineSixCoupling2]
  · right; norm_num [lineSixCoupling2]
  · left; norm_num [lineSixCoupling2]

/-- `lineSixPotential` is a bounded $1$-Lipschitz potential on `LineSixState`. -/
theorem isBoundedLipPot_lineSixPotential : IsBoundedLipPot lineSixPotential := by
  refine ⟨fun ⟨r⟩ ⟨s⟩ ↦ ?_, fun ⟨s⟩ ↦ ?_⟩
  · fin_cases r <;> fin_cases s <;>
      norm_num [dist_lineSixState_eq, lineSixPos, lineSixPotential]
  · rw [stateDiam_lineSixState]
    fin_cases s <;> norm_num [lineSixPotential]

/-- Dual objective value `(lineSixP - lineSixQ) ⬝ᵥ lineSixPotential` equals `0.975 = 39 / 40`. -/
theorem dotProduct_lineSixPotential :
    (lineSixP - lineSixQ) ⬝ᵥ lineSixPotential = 39 / 40 := by
  change ∑ s : LineSixState, (lineSixP s - lineSixQ s) * lineSixPotential s = 39 / 40
  rw [sum_lineSixState]
  norm_num [lineSixP, lineSixQ, lineSixPotential]

/-- Exact Wasserstein distance between `lineSixP` and `lineSixQ` on `LineSixState`:
`wassersteinVec lineSixP lineSixQ = 39 / 40` (`0.975`). -/
theorem wassersteinVec_lineSixP_lineSixQ : wassersteinVec lineSixP lineSixQ = 39 / 40 := by
  have hle := (wassersteinVec_le_of_isDiscreteCoupling isDiscreteCoupling_lineSixCoupling2).trans_eq
    cost_lineSixCoupling2
  have hge := dotProduct_sub_le_wassersteinVec isProbDist_lineSixP.nonneg isProbDist_lineSixQ.nonneg
    (isProbDist_lineSixP.sum_eq_one.trans isProbDist_lineSixQ.sum_eq_one.symm)
    isBoundedLipPot_lineSixPotential.isLipOne
  rw [dotProduct_lineSixPotential] at hge
  exact le_antisymm hle hge

/-- Complementary slackness for `lineSixCoupling2` and `lineSixPotential`: every positive
transport entry `0 < lineSixCoupling2 r s` satisfies
`lineSixPotential r - lineSixPotential s = dist r s`. -/
theorem complementary_slackness_lineSixCoupling2 {r s : LineSixState}
    (hpos : 0 < lineSixCoupling2 r s) :
    lineSixPotential r - lineSixPotential s = dist r s :=
  wasserstein_complementary_slackness isDiscreteCoupling_lineSixCoupling2
    isBoundedLipPot_lineSixPotential.isLipOne
    (cost_lineSixCoupling2.trans wassersteinVec_lineSixP_lineSixQ.symm)
    (dotProduct_lineSixPotential.trans wassersteinVec_lineSixP_lineSixQ.symm) hpos

end LineSixExample

end Papers.arxiv_2512_16634
