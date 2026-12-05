module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RandomHypergraph.Binomial
public import Papers.arxiv_2511_23341.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity

/-!
# Random Block Model `Γ(r, n, D)` and Well-Behaved Multi-Sets (`arXiv:2511.23341`)

This module formalizes:
- Inhomogeneous random `r`-uniform hypergraph probability measures `inhomRandomMeasure r V p`
  on `TauCeti.UniformHypergraph r V`, with mutual edge independence, cylinder products,
  disjoint-edge-block independence, and exact edge-count expectations.
- **Definition 4.1** (`def:RB`, `main.tex:217-241`): the block count `numBlocks n D` (`N`),
  degree thresholds `delta n D k` (`Δ_k`), vertex blocks `W_k`, sub-blocks `W_{k, j}`,
  intersection patterns `interPattern`, base probability `pStar`, edge probabilities `edgeProb`,
  and the random block model probability measure `randomBlockMeasure r n D`.
- **Definition 4.4** (`def:well`, `main.tex:294-304`): well-behaved multi-sets `IsWellBehaved`
  satisfying `(WB1)`, `(WB2)`, and `(WB3)`, together with sub-multiset and trimming closure.
-/

public section

namespace Papers.arxiv_2511_23341

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### Inhomogeneous Random Uniform Hypergraph Measure -/

section InhomRandomHypergraph

variable {r : ℕ} {V : Type*}

/-- Bernoulli probability measure on `Bool` assigning probability `q` to `true` and `1 - q` to
`false`. -/
noncomputable def bernoulliBool (q : unitInterval) : Measure Bool :=
  ENNReal.ofReal (1 - (q : ℝ)) • Measure.dirac false +
    ENNReal.ofReal (q : ℝ) • Measure.dirac true

/-- Definitional unfolding of `bernoulliBool`. -/
lemma bernoulliBool_def (q : unitInterval) :
    bernoulliBool q =
      ENNReal.ofReal (1 - (q : ℝ)) • Measure.dirac false +
        ENNReal.ofReal (q : ℝ) • Measure.dirac true := by
  rfl

/-- `bernoulliBool q` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliBool (q : unitInterval) :
    IsProbabilityMeasure (bernoulliBool q) := by
  constructor
  rw [bernoulliBool_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr q.2.2) q.2.1]
  simp

/-- The mass of `{true}` under `bernoulliBool q` is `q`. -/
lemma bernoulliBool_singleton_true (q : unitInterval) :
    bernoulliBool q {true} = ENNReal.ofReal (q : ℝ) := by
  rw [bernoulliBool_def]
  simp

/-- The real mass of `{true}` under `bernoulliBool q` is `(q : ℝ)`. -/
lemma bernoulliBool_real_singleton_true (q : unitInterval) :
    (bernoulliBool q).real {true} = (q : ℝ) := by
  rw [Measure.real, bernoulliBool_singleton_true, ENNReal.toReal_ofReal q.2.1]

/-- Construct an `r`-uniform hypergraph from a Boolean edge-indicator vector
`ω : Finset V → Bool`. -/
noncomputable def ofEdgeBool (r : ℕ) (V : Type*) [Fintype V] (ω : Finset V → Bool) :
    TauCeti.UniformHypergraph r V :=
  TauCeti.UniformHypergraph.ofEdgeSet r V {e | ω e = true}

/-- Definitional unfolding of `ofEdgeBool`. -/
lemma ofEdgeBool_def (r : ℕ) (V : Type*) [Fintype V] (ω : Finset V → Bool) :
    ofEdgeBool r V ω = TauCeti.UniformHypergraph.ofEdgeSet r V {e | ω e = true} := by
  rfl

/-- Membership characterization for `(ofEdgeBool r V ω).edges`. -/
@[simp]
lemma mem_ofEdgeBool_edges_iff [Fintype V] {ω : Finset V → Bool} {e : Finset V} :
    e ∈ (ofEdgeBool r V ω).edges ↔ ω e = true ∧ e.card = r := by
  rw [ofEdgeBool_def, TauCeti.UniformHypergraph.mem_ofEdgeSet_edges_iff]
  rfl

/-- `ofEdgeBool r V` is measurable. -/
lemma measurable_ofEdgeBool (r : ℕ) (V : Type*) [Fintype V] :
    Measurable (ofEdgeBool r V) := by
  rw [TauCeti.UniformHypergraph.measurable_iff_mem_edges]
  intro e
  have heq : (fun ω : Finset V → Bool => e ∈ (ofEdgeBool r V ω).edges) =
      fun ω => ω e = true ∧ e.card = r := by
    ext ω
    simp
  rw [heq]
  exact ((measurable_pi_apply e).eq measurable_const).and measurable_const

/-- The product probability measure on `Finset V → Bool` with independent edge probabilities `p e`
on `r`-element subsets and `0` elsewhere. -/
noncomputable def edgeConfigMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : Finset V → unitInterval) : Measure (Finset V → Bool) :=
  Measure.pi fun e : Finset V => bernoulliBool (if e.card = r then p e else 0)

/-- `edgeConfigMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEdgeConfigMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : Finset V → unitInterval) : IsProbabilityMeasure (edgeConfigMeasure r V p) := by
  unfold edgeConfigMeasure
  infer_instance

/-- The inhomogeneous random `r`-uniform hypergraph measure on `V` where each `r`-subset `e` is
included independently with probability `p e`. -/
noncomputable def inhomRandomMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : Finset V → unitInterval) : Measure (TauCeti.UniformHypergraph r V) :=
  (edgeConfigMeasure r V p).map (ofEdgeBool r V)

/-- Definitional unfolding of `inhomRandomMeasure`. -/
lemma inhomRandomMeasure_def (r : ℕ) (V : Type*) [Fintype V]
    (p : Finset V → unitInterval) :
    inhomRandomMeasure r V p = (edgeConfigMeasure r V p).map (ofEdgeBool r V) := by
  rfl

/-- `inhomRandomMeasure` is a probability measure. -/
instance instIsProbabilityMeasureInhomRandomMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : Finset V → unitInterval) : IsProbabilityMeasure (inhomRandomMeasure r V p) :=
  ⟨by rw [inhomRandomMeasure_def, Measure.map_apply (measurable_ofEdgeBool r V) .univ,
        Set.preimage_univ, measure_univ]⟩

/-- Hyperedge memberships `H ↦ e ∈ H.edges` are mutually independent under `inhomRandomMeasure`. -/
theorem iIndepFun_mem_edges_inhomRandomMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : Finset V → unitInterval) :
    iIndepFun (fun (e : Finset V) (H : TauCeti.UniformHypergraph r V) => e ∈ H.edges)
      (inhomRandomMeasure r V p) := by
  have hpi : iIndepFun (fun (e : Finset V) (ω : Finset V → Bool) => ω e)
      (edgeConfigMeasure r V p) :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hcomp : iIndepFun
      (fun (e : Finset V) (ω : Finset V → Bool) => ω e = true ∧ e.card = r)
      (edgeConfigMeasure r V p) :=
    hpi.comp (fun e b => b = true ∧ e.card = r) (fun _ => measurable_of_finite _)
  rw [inhomRandomMeasure_def]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hcomp ⊢
  intro s sets hsets
  have hpre : ∀ e ∈ s, (ofEdgeBool r V) ⁻¹' ((fun H : TauCeti.UniformHypergraph r V =>
      e ∈ H.edges) ⁻¹' sets e) =
      (fun ω : Finset V → Bool => ω e = true ∧ e.card = r) ⁻¹' sets e := by
    intro e _
    ext ω
    simp
  have hmeas_inter : MeasurableSet (⋂ e ∈ s, (fun H : TauCeti.UniformHypergraph r V =>
      e ∈ H.edges) ⁻¹' sets e) :=
    MeasurableSet.biInter s.countable_toSet fun e he =>
      (TauCeti.UniformHypergraph.measurable_mem_edges e) (hsets e he)
  rw [Measure.map_apply (measurable_ofEdgeBool r V) hmeas_inter, Set.preimage_iInter₂]
  have hcongr : (⋂ e ∈ s, ofEdgeBool r V ⁻¹' ((fun H : TauCeti.UniformHypergraph r V =>
      e ∈ H.edges) ⁻¹' sets e)) =
      ⋂ e ∈ s, (fun ω : Finset V → Bool => ω e = true ∧ e.card = r) ⁻¹' sets e := by
    ext ω
    simp
  rw [hcongr, hcomp s hsets]
  refine Finset.prod_congr rfl fun e he => ?_
  rw [Measure.map_apply (measurable_ofEdgeBool r V)
    ((TauCeti.UniformHypergraph.measurable_mem_edges e) (hsets e he)), hpre e he]

/-- Measurability of the event `{H | e ∈ H.edges}`. -/
lemma measurableSet_mem_edges (e : Finset V) :
    MeasurableSet {H : TauCeti.UniformHypergraph r V | e ∈ H.edges} := by
  have heq : {H : TauCeti.UniformHypergraph r V | e ∈ H.edges} =
      (fun H : TauCeti.UniformHypergraph r V => e ∈ H.edges) ⁻¹' {True} := by
    ext H; simp
  rw [heq]
  exact TauCeti.UniformHypergraph.measurable_mem_edges e (measurableSet_singleton True)

/-- Marginal edge probability: for any `e` of size `r`, `ℙ(e ∈ H.edges) = p e`. -/
theorem inhomRandomMeasure_mem_edge [Fintype V] (p : Finset V → unitInterval)
    {e : Finset V} (he : e.card = r) :
    inhomRandomMeasure r V p {H : TauCeti.UniformHypergraph r V | e ∈ H.edges} =
      ENNReal.ofReal (p e : ℝ) := by
  classical
  rw [inhomRandomMeasure_def,
    Measure.map_apply (measurable_ofEdgeBool r V) (measurableSet_mem_edges e)]
  have hpre : ofEdgeBool r V ⁻¹' {H | e ∈ H.edges} =
      Set.univ.pi (fun x : Finset V => if x = e then ({true} : Set Bool) else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_ofEdgeBool_edges_iff, he, and_true,
      Set.mem_univ_pi]
    constructor
    · intro h x
      split_ifs with hx
      · simp [hx, h]
      · exact Set.mem_univ _
    · intro h
      simpa using h e
  rw [hpre, edgeConfigMeasure, Measure.pi_pi]
  rw [Finset.prod_eq_single e]
  · simp [he, bernoulliBool_singleton_true]
  · intro x _ hxe
    simp only [hxe, ↓reduceIte, measure_univ]
  · intro heu; exact absurd (mem_univ e) heu

/-- Real-valued marginal edge probability: for `e.card = r`, `ℙ(e ∈ H.edges) = (p e : ℝ)`. -/
theorem inhomRandomMeasure_real_mem_edge [Fintype V] (p : Finset V → unitInterval)
    {e : Finset V} (he : e.card = r) :
    (inhomRandomMeasure r V p).real {H : TauCeti.UniformHypergraph r V | e ∈ H.edges} =
      (p e : ℝ) := by
  rw [Measure.real, inhomRandomMeasure_mem_edge p he, ENNReal.toReal_ofReal (p e).2.1]

/-- Cylinder probability: for any finite family `S` of `r`-subsets,
`ℙ(S ⊆ H.edges) = ∏ e ∈ S, (p e : ℝ)`. -/
theorem inhomRandomMeasure_real_subset [Fintype V] (p : Finset V → unitInterval)
    {S : Finset (Finset V)} (hS : ∀ e ∈ S, e.card = r) :
    (inhomRandomMeasure r V p).real {H : TauCeti.UniformHypergraph r V | S ⊆ H.edges} =
      ∏ e ∈ S, (p e : ℝ) := by
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_mem_edges_inhomRandomMeasure r V p))
  have hset : {H : TauCeti.UniformHypergraph r V | S ⊆ H.edges} =
      ⋂ e ∈ S, (fun H : TauCeti.UniformHypergraph r V => e ∈ H.edges) ⁻¹' {True} := by
    ext H
    simp [Finset.subset_iff]
  rw [Measure.real, hset, hind S (sets := fun _ => {True})
    (fun _ _ => measurableSet_singleton True)]
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e he => ?_
  have heq : (fun H : TauCeti.UniformHypergraph r V => e ∈ H.edges) ⁻¹' {True} =
      {H | e ∈ H.edges} := by
    ext H; simp
  rw [heq, ← Measure.real, inhomRandomMeasure_real_mem_edge p (hS e he)]

/-- For any finite set `S` of `r`-subsets, the expected number of edges in `H.edges ∩ S` equals
`∑ e ∈ S, (p e : ℝ)`. -/
theorem integral_card_edges_inter_inhomRandomMeasure [Fintype V] [DecidableEq V]
    (p : Finset V → unitInterval) {S : Finset (Finset V)} (hS : ∀ e ∈ S, e.card = r) :
    ∫ H, ((H.edges ∩ S).card : ℝ) ∂(inhomRandomMeasure r V p) = ∑ e ∈ S, (p e : ℝ) := by
  let f : Finset V → TauCeti.UniformHypergraph r V → ℝ := fun e H =>
    ({H' : TauCeti.UniformHypergraph r V | e ∈ H'.edges}).indicator (fun _ => (1 : ℝ)) H
  have hcard : ∀ H : TauCeti.UniformHypergraph r V,
      ((H.edges ∩ S).card : ℝ) = ∑ e ∈ S, f e H := by
    intro H
    have hfilt : H.edges ∩ S = S.filter (fun e => e ∈ H.edges) := by
      ext e; simp [and_comm]
    rw [hfilt, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ H.edges <;> simp [f, Set.indicator, he]
  have hf_int : ∀ e : Finset V, Integrable (f e) (inhomRandomMeasure r V p) := fun e =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_mem_edges e)
  have hsum : ∀ T : Finset (Finset V), (∀ e ∈ T, e.card = r) →
      Integrable (fun H => ∑ e ∈ T, f e H) (inhomRandomMeasure r V p) ∧
      ∫ H, ∑ e ∈ T, f e H ∂(inhomRandomMeasure r V p) = ∑ e ∈ T, (p e : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert a T ha ih =>
      intro hT
      have hT' : ∀ e ∈ T, e.card = r := fun e he => hT e (mem_insert_of_mem he)
      rcases ih hT' with ⟨hTint, hTeq⟩
      have hadd_eq : (fun H => ∑ e ∈ insert a T, f e H) =
          fun H => f a H + ∑ e ∈ T, f e H := by
        ext H; exact Finset.sum_insert ha
      rw [hadd_eq]
      refine ⟨(hf_int a).add hTint, ?_⟩
      rw [integral_add (hf_int a) hTint, hTeq, Finset.sum_insert ha]
      congr 1
      rw [integral_indicator_const _ (measurableSet_mem_edges a), smul_eq_mul, mul_one,
        inhomRandomMeasure_real_mem_edge p (hT a (mem_insert_self a T))]
  simp_rw [hcard]
  exact (hsum S hS).2

/-- Expected total edge count `𝔼[|E(H)|] = ∑_{|e| = r} p e`. -/
theorem integral_card_edges_inhomRandomMeasure [Fintype V]
    (p : Finset V → unitInterval) :
    ∫ H, (H.edges.card : ℝ) ∂(inhomRandomMeasure r V p) =
      ∑ e ∈ univ.filter (fun e : Finset V => e.card = r), (p e : ℝ) := by
  classical
  let S := univ.filter (fun e : Finset V => e.card = r)
  have hS : ∀ e ∈ S, e.card = r := fun e he => (mem_filter.mp he).2
  have hEq : ∀ H : TauCeti.UniformHypergraph r V, H.edges ∩ S = H.edges := fun H => by
    ext e
    simp only [mem_inter, S, mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
    exact H.edge_card e
  have h := integral_card_edges_inter_inhomRandomMeasure p hS
  simpa only [hEq] using h

/-- For pairwise disjoint candidate edge sets `S : κ → Finset (Finset V)`, the restricted edge sets
`H ↦ H.edges ∩ S k` are mutually independent under `inhomRandomMeasure r V p`. -/
theorem iIndepFun_edges_inter_inhomRandomMeasure [Fintype V] [DecidableEq V]
    (p : Finset V → unitInterval) {κ : Type*} {S : κ → Finset (Finset V)}
    (hS : Pairwise (Function.onFun Disjoint S)) :
    iIndepFun (fun k (H : TauCeti.UniformHypergraph r V) => H.edges ∩ S k)
      (inhomRandomMeasure r V p) := by
  let Z : Finset V → TauCeti.UniformHypergraph r V → Prop := fun e H => e ∈ H.edges
  have hZ : iIndepFun Z (inhomRandomMeasure r V p) :=
    iIndepFun_mem_edges_inhomRandomMeasure r V p
  have hA : Pairwise (Function.onFun Disjoint fun k : κ => (S k : Set (Finset V))) :=
    fun i j hij => Finset.disjoint_coe.mpr (hS hij)
  refine TauCeti.UniformHypergraph.iIndepFun_of_measurable_blockSigma hZ
    TauCeti.UniformHypergraph.measurable_mem_edges hA fun k s _ => ?_
  have hpre_s : (fun H : TauCeti.UniformHypergraph r V => H.edges ∩ S k) ⁻¹' s =
      ⋃ F ∈ s, (fun H : TauCeti.UniformHypergraph r V => H.edges ∩ S k) ⁻¹' {F} := by
    ext H; simp
  rw [hpre_s]
  refine MeasurableSet.biUnion (Set.to_countable s) fun F _ => ?_
  by_cases hsub : F ⊆ S k
  · have hpre : (fun H : TauCeti.UniformHypergraph r V => H.edges ∩ S k) ⁻¹' {F} =
        (⋂ e ∈ F, {H : TauCeti.UniformHypergraph r V | e ∈ H.edges}) ∩
          ⋂ e ∈ S k \ F, {H : TauCeti.UniformHypergraph r V | e ∉ H.edges} := by
      ext H
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_sdiff, Finset.ext_iff, Finset.mem_inter]
      refine ⟨fun h => ⟨fun e heF => ((h e).mpr heF).1,
        fun e ⟨heS, heF⟩ heH => heF ((h e).mp ⟨heH, heS⟩)⟩,
        fun ⟨h1, h2⟩ e => ⟨fun ⟨heH, heS⟩ => by_contra fun heF => h2 e ⟨heS, heF⟩ heH,
        fun heF => ⟨h1 e heF, hsub heF⟩⟩⟩
    rw [hpre]
    refine MeasurableSet.inter
      (MeasurableSet.biInter F.countable_toSet fun e heF => ?_)
      (MeasurableSet.biInter (S k \ F).countable_toSet fun e heS => ?_)
    · have heq : {H : TauCeti.UniformHypergraph r V | e ∈ H.edges} = Z e ⁻¹' {True} := by
        ext H; simp [Z]
      rw [heq]
      exact (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := Z) (Finset.mem_coe.mpr (hsub heF))) (measurableSet_singleton True)
    · have heq : {H : TauCeti.UniformHypergraph r V | e ∉ H.edges} = (Z e ⁻¹' {True})ᶜ := by
        ext H; simp [Z]
      rw [heq]
      exact ((TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := Z) (Finset.mem_coe.mpr (Finset.mem_sdiff.mp heS).1))
        (measurableSet_singleton True)).compl
  · have hempty : (fun H : TauCeti.UniformHypergraph r V => H.edges ∩ S k) ⁻¹' {F} = ∅ := by
      ext H
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hF
      exact hsub (hF ▸ inter_subset_right)
    rw [hempty]
    exact @MeasurableSet.empty (TauCeti.UniformHypergraph r V)
      (TauCeti.Probability.blockSigma Z ↑(S k))

end InhomRandomHypergraph

/-! ### Definition 4.1: Random Block Model `Γ(r, n, D)` -/

section RandomBlockModelDefs

/-- Existence of a positive integer `N` with `n ^ (D ^ (1 - N)) ≤ 3 ^ (D ^ 2)` for `n, D ≥ 2`. -/
lemma exists_numBlocks {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D) :
    ∃ N : ℕ, 1 ≤ N ∧ (n : ℝ) ^ ((D : ℝ) ^ (1 - (N : ℤ))) ≤ (3 : ℝ) ^ (D ^ 2) := by
  have hD_gt : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htend : Tendsto (fun m : ℕ => ((D : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hD_gt)
  have hlog : Tendsto (fun m : ℕ => (n : ℝ) ^ (((D : ℝ)⁻¹) ^ m)) atTop (nhds ((n : ℝ) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hn_pos.ne').tendsto.comp htend
  rw [Real.rpow_zero] at hlog
  have hgt : (1 : ℝ) < (3 : ℝ) ^ (D ^ 2) := by
    have : 1 ≤ D ^ 2 := by nlinarith
    exact one_lt_pow₀ (by norm_num) (by omega)
  rcases (hlog.eventually (gt_mem_nhds hgt)).exists with ⟨m, hm⟩
  refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), ?_⟩
  have hexp : (D : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = ((D : ℝ)⁻¹) ^ m := by
    rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
  rw [hexp]
  exact le_of_lt hm

/-- The number of blocks `N` in Definition 4.1 (`main.tex:218`): the smallest positive integer such
that `n ^ (D ^ (1 - N)) ≤ 3 ^ (D ^ 2)`. -/
noncomputable def numBlocks (n D : ℕ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, 1 ≤ N ∧ (n : ℝ) ^ ((D : ℝ) ^ (1 - (N : ℤ))) ≤ (3 : ℝ) ^ (D ^ 2) then
    Nat.find h
  else 1

/-- `1 ≤ numBlocks n D` for all `n, D`. -/
lemma one_le_numBlocks (n D : ℕ) : 1 ≤ numBlocks n D := by
  classical
  unfold numBlocks
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- `numBlocks n D` satisfies `n ^ (D ^ (1 - N)) ≤ 3 ^ (D ^ 2)` for `n, D ≥ 2`. -/
lemma numBlocks_spec {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D) :
    (n : ℝ) ^ ((D : ℝ) ^ (1 - (numBlocks n D : ℤ))) ≤ (3 : ℝ) ^ (D ^ 2) := by
  classical
  have h := exists_numBlocks hn hD
  unfold numBlocks
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (Nat.find_spec h).2

/-- Minimality of `numBlocks n D`: any `1 ≤ m < numBlocks n D` violates the threshold. -/
lemma numBlocks_min {n D m : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D) (hm1 : 1 ≤ m)
    (hm : m < numBlocks n D) :
    (3 : ℝ) ^ (D ^ 2) < (n : ℝ) ^ ((D : ℝ) ^ (1 - (m : ℤ))) := by
  classical
  have h := exists_numBlocks hn hD
  unfold numBlocks at hm
  rw [dite_eq_left_of_eq_true (eq_true h)] at hm
  have hnot := Nat.find_min h hm
  push Not at hnot
  exact hnot hm1

/-- The degree thresholds `Δ_k` of Definition 4.1 (`main.tex:220-226`):
`Δ_0 = D * n` and `Δ_k = n ^ (D ^ (-k))` for `k ≥ 1`. -/
noncomputable def delta (n D k : ℕ) : ℝ :=
  if k = 0 then (D : ℝ) * (n : ℝ) else (n : ℝ) ^ ((D : ℝ) ^ (-(k : ℤ)))

/-- `Δ_0 = D * n`. -/
@[simp]
lemma delta_zero (n D : ℕ) : delta n D 0 = (D : ℝ) * (n : ℝ) := by
  unfold delta; simp

/-- `Δ_k = n ^ (D ^ (-k))` for `k ≠ 0`. -/
lemma delta_of_ne_zero {n D k : ℕ} (hk : k ≠ 0) :
    delta n D k = (n : ℝ) ^ ((D : ℝ) ^ (-(k : ℤ))) := by
  unfold delta; simp [hk]

/-- `Δ_k > 0` for `1 ≤ n, 1 ≤ D`. -/
lemma delta_pos {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (k : ℕ) : 0 < delta n D k := by
  by_cases hk : k = 0
  · subst hk; rw [delta_zero]; positivity
  · rw [delta_of_ne_zero hk]
    exact Real.rpow_pos_of_pos (by positivity) _

/-- `1 ≤ Δ_k` for `1 ≤ n, 1 ≤ D`. -/
lemma one_le_delta {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (k : ℕ) : 1 ≤ delta n D k := by
  by_cases hk : k = 0
  · subst hk
    rw [delta_zero]
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · rw [delta_of_ne_zero hk]
    exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

/-- `Δ_1 ^ D = n` for `1 ≤ n, 1 ≤ D`. -/
lemma delta_one_pow_D {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) :
    (delta n D 1) ^ D = (n : ℝ) := by
  rw [delta_of_ne_zero (by omega)]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn]
  simp [inv_mul_cancel₀ hD_ne]

/-- `Δ_k ^ D = Δ_{k - 1}` for `2 ≤ k`, `1 ≤ n`, `1 ≤ D`. -/
lemma delta_pow_D_eq_pred {n D k : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hk : 2 ≤ k) :
    (delta n D k) ^ D = delta n D (k - 1) := by
  rw [delta_of_ne_zero (by omega), delta_of_ne_zero (by omega)]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn]
  congr 1
  have hcast : -((k - 1 : ℕ) : ℤ) = -(k : ℤ) + 1 := by omega
  rw [hcast, zpow_add_one₀ hD_ne]

/-- `Δ_{k₂} ≤ Δ_{k₁}` for `1 ≤ k₁ ≤ k₂`, `1 ≤ n`, `1 ≤ D`. -/
lemma delta_antitone {n D k₁ k₂ : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hk₁ : 1 ≤ k₁)
    (hle : k₁ ≤ k₂) : delta n D k₂ ≤ delta n D k₁ := by
  rw [delta_of_ne_zero (by omega), delta_of_ne_zero (by omega)]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hD_pos k₁) (pow_le_pow_right₀ hD1 hle)

/-- Order `|W_k| = ⌈100 · 3^D · r · n / Δ_k⌉` of block `k` (`1 ≤ k ≤ N`, `main.tex:230`). -/
noncomputable def blockSize (r n D k : ℕ) : ℕ :=
  Nat.ceil (100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D k)

/-- Definitional unfolding of `blockSize`. -/
lemma blockSize_def (r n D k : ℕ) :
    blockSize r n D k = Nat.ceil (100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D k) := by
  rfl

/-- Lower bound `100 · 3^D · r · n / Δ_k ≤ |W_k|`. -/
lemma le_blockSize (r n D k : ℕ) :
    100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D k ≤ (blockSize r n D k : ℝ) := by
  rw [blockSize_def]
  exact Nat.le_ceil _

/-- Upper bound `|W_k| < 100 · 3^D · r · n / Δ_k + 1` for `1 ≤ n, 1 ≤ D`. -/
lemma blockSize_lt_add_one {r n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (k : ℕ) :
    (blockSize r n D k : ℝ) < 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D k + 1 := by
  rw [blockSize_def]
  have hpos := delta_pos hn hD k
  exact Nat.ceil_lt_add_one (by positivity)

/-- The vertex type `W = W_1 ⊔ ⋯ ⊔ W_N` of `Γ(r, n, D)` (`main.tex:227`). -/
abbrev BlockVertex (r n D : ℕ) : Type :=
  Σ k : Fin (numBlocks n D), Fin (blockSize r n D (k.1 + 1))

/-- The `k`-th block `W_{k+1}` as a `Finset` of `BlockVertex r n D`. -/
noncomputable def blockSet (r n D : ℕ) (k : Fin (numBlocks n D)) : Finset (BlockVertex r n D) :=
  univ.filter fun v => v.1 = k

/-- Membership characterization for `blockSet`. -/
@[simp]
lemma mem_blockSet_iff {r n D : ℕ} {k : Fin (numBlocks n D)} {v : BlockVertex r n D} :
    v ∈ blockSet r n D k ↔ v.1 = k := by
  unfold blockSet
  simp

/-- Cardinality of `blockSet r n D k` equals `blockSize r n D (k.1 + 1)`. -/
@[simp]
lemma card_blockSet (r n D : ℕ) (k : Fin (numBlocks n D)) :
    (blockSet r n D k).card = blockSize r n D (k.1 + 1) := by
  classical
  rw [← Fintype.card_fin (blockSize r n D (k.1 + 1)), ← Finset.card_univ]
  refine Finset.card_bij (fun v hv => ((mem_blockSet_iff.mp hv) ▸ v.2)) ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro ⟨k₁, x₁⟩ h₁ ⟨k₂, x₂⟩ h₂ hEq
    rw [mem_blockSet_iff] at h₁ h₂
    subst h₁; subst h₂
    simp only at hEq
    exact Sigma.ext rfl (heq_of_eq hEq)
  · intro x _
    exact ⟨⟨k, x⟩, mem_blockSet_iff.mpr rfl, rfl⟩

/-- Number of sub-blocks per block: `max 2 ⌊log₂ n⌋` (`main.tex:240`). -/
noncomputable def numSubBlocks (n : ℕ) : ℕ :=
  max 2 (Nat.floor (log2 (n : ℝ)))

/-- `2 ≤ numSubBlocks n`. -/
lemma two_le_numSubBlocks (n : ℕ) : 2 ≤ numSubBlocks n :=
  le_max_left _ _

/-- `numSubBlocks n ≤ log2 n` whenever `4 ≤ n`. -/
lemma numSubBlocks_le_log2 {n : ℕ} (hn : 4 ≤ n) : (numSubBlocks n : ℝ) ≤ log2 (n : ℝ) := by
  unfold numSubBlocks
  have hlog2 : (2 : ℝ) ≤ log2 (n : ℝ) := by
    rw [log2_def]
    have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
    calc
      (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) := by
        rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  have hfloor : 2 ≤ Nat.floor (log2 (n : ℝ)) := Nat.le_floor hlog2
  rw [max_eq_right hfloor]
  exact Nat.floor_le (by linarith)

/-- `log2 n - 1 < numSubBlocks n`. -/
lemma log2_sub_one_lt_numSubBlocks (n : ℕ) : log2 (n : ℝ) - 1 < (numSubBlocks n : ℝ) := by
  have h1 : log2 (n : ℝ) - 1 < (Nat.floor (log2 (n : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (log2 (n : ℝ))]
  have h2 : (Nat.floor (log2 (n : ℝ)) : ℝ) ≤ (numSubBlocks n : ℝ) := by
    exact_mod_cast le_max_right 2 (Nat.floor (log2 (n : ℝ)))
  linarith

/-- Sub-block index `j ∈ Fin (numSubBlocks n)` of a vertex `v ∈ W_k` (`main.tex:240`):
the first `⌊|W_k| / 2⌋` vertices form `W_{k, 1}` (`j = 0`), and the remaining vertices are
partitioned modulo `numSubBlocks n - 1` among `W_{k, 2}, …, W_{k, m}`. -/
noncomputable def subBlockIdx (r n D : ℕ) (v : BlockVertex r n D) : Fin (numSubBlocks n) :=
  let s := blockSize r n D (v.1.1 + 1)
  let half := s / 2
  let m := numSubBlocks n
  if v.2.1 < half then ⟨0, by have := two_le_numSubBlocks n; omega⟩
  else ⟨1 + (v.2.1 - half) % (m - 1), by
    have hm : 2 ≤ m := two_le_numSubBlocks n
    have hlt := Nat.mod_lt (v.2.1 - half) (by omega : 0 < m - 1)
    omega⟩

/-- The sub-block `W_{k, j}` as a `Finset` of `BlockVertex r n D`. -/
noncomputable def subBlockSet (r n D : ℕ) (k : Fin (numBlocks n D))
    (j : Fin (numSubBlocks n)) : Finset (BlockVertex r n D) :=
  (blockSet r n D k).filter fun v => subBlockIdx r n D v = j

/-- Membership characterization for `subBlockSet`. -/
@[simp]
lemma mem_subBlockSet_iff {r n D : ℕ} {k : Fin (numBlocks n D)} {j : Fin (numSubBlocks n)}
    {v : BlockVertex r n D} :
    v ∈ subBlockSet r n D k j ↔ v.1 = k ∧ subBlockIdx r n D v = j := by
  unfold subBlockSet
  simp

/-- Sub-blocks `W_{k, j}` are subsets of `W_k`. -/
lemma subBlockSet_subset_blockSet (r n D : ℕ) (k : Fin (numBlocks n D))
    (j : Fin (numSubBlocks n)) : subBlockSet r n D k j ⊆ blockSet r n D k :=
  filter_subset _ _

/-- Distinct sub-blocks in the same block are disjoint. -/
lemma disjoint_subBlockSet {r n D : ℕ} {k : Fin (numBlocks n D)}
    {j₁ j₂ : Fin (numSubBlocks n)} (hne : j₁ ≠ j₂) :
    Disjoint (subBlockSet r n D k j₁) (subBlockSet r n D k j₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_subBlockSet_iff] at hv₁ hv₂
  exact hne (hv₁.2.symm.trans hv₂.2)

/-- The sub-blocks `W_{k, j}` partition `W_k`. -/
lemma biUnion_subBlockSet_eq_blockSet (r n D : ℕ) (k : Fin (numBlocks n D)) :
    univ.biUnion (fun j : Fin (numSubBlocks n) => subBlockSet r n D k j) = blockSet r n D k := by
  ext v
  simp

/-- Size of the first sub-block `|W_{k, 1}| = ⌊|W_k| / 2⌋`. -/
lemma card_subBlockSet_zero (r n D : ℕ) (k : Fin (numBlocks n D)) :
    (subBlockSet r n D k ⟨0, by have := two_le_numSubBlocks n; omega⟩).card =
      blockSize r n D (k.1 + 1) / 2 := by
  classical
  let s := blockSize r n D (k.1 + 1)
  have hle : s / 2 ≤ s := Nat.div_le_self s 2
  rw [← Fintype.card_fin (s / 2), ← Finset.card_univ]
  refine Finset.card_bij (fun v hv => (⟨v.2.1, ?_⟩ : Fin (s / 2))) ?_ ?_ ?_
  · rw [mem_subBlockSet_iff] at hv
    rcases hv with ⟨hk, hj⟩
    unfold subBlockIdx at hj
    by_cases hlt : v.2.1 < blockSize r n D (v.1.1 + 1) / 2
    · simpa [hk, s] using hlt
    · simp only [hlt, ↓reduceIte, Fin.ext_iff] at hj
      omega
  · intro _ _; exact mem_univ _
  · intro ⟨k₁, x₁⟩ h₁ ⟨k₂, x₂⟩ h₂ hEq
    rw [mem_subBlockSet_iff] at h₁ h₂
    have hk₁ := h₁.1; have hk₂ := h₂.1
    subst hk₁; subst hk₂
    have hx : x₁.1 = x₂.1 := by simpa using congrArg Fin.val hEq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hx))
  · intro ⟨i, hi⟩ _
    refine ⟨⟨k, ⟨i, lt_of_lt_of_le hi hle⟩⟩, ?_, rfl⟩
    rw [mem_subBlockSet_iff]
    refine ⟨rfl, ?_⟩
    unfold subBlockIdx
    simp [s, hi]

/-- Lower bound on sizes of later sub-blocks `W_{k, j}` (`j ≥ 1`):
`(|W_k| - |W_k|/2) / (numSubBlocks n - 1) ≤ |W_{k, j}|`. -/
lemma card_subBlockSet_pos_ge (r n D : ℕ) (k : Fin (numBlocks n D))
    {j : Fin (numSubBlocks n)} (hj : 0 < j.1) :
    (blockSize r n D (k.1 + 1) - blockSize r n D (k.1 + 1) / 2) / (numSubBlocks n - 1) ≤
      (subBlockSet r n D k j).card := by
  classical
  let s := blockSize r n D (k.1 + 1)
  let half := s / 2
  let m := numSubBlocks n
  let q := (s - half) / (m - 1)
  have hm : 2 ≤ m := two_le_numSubBlocks n
  have hm1_pos : 0 < m - 1 := by omega
  have hj_lt : j.1 - 1 < m - 1 := by have := j.2; omega
  let f : Fin q → BlockVertex r n D := fun t =>
    ⟨k, ⟨half + t.1 * (m - 1) + (j.1 - 1), by
      have ht : t.1 + 1 ≤ q := t.2
      have hmul : (t.1 + 1) * (m - 1) ≤ q * (m - 1) := Nat.mul_le_mul_right _ ht
      have hdiv : q * (m - 1) ≤ s - half := Nat.div_mul_le_self (s - half) (m - 1)
      have hle : half ≤ s := Nat.div_le_self s 2
      have hadd : t.1 * (m - 1) + (m - 1) = (t.1 + 1) * (m - 1) := by ring
      omega⟩⟩
  change q ≤ (subBlockSet r n D k j).card
  rw [← Fintype.card_fin q, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro t _
    rw [mem_coe, mem_subBlockSet_iff]
    refine ⟨rfl, ?_⟩
    apply Fin.ext
    unfold subBlockIdx
    dsimp only [f]
    have hge : ¬(half + t.1 * (m - 1) + (j.1 - 1) < blockSize r n D (k.1 + 1) / 2) := by
      dsimp only [half, s]; omega
    simp only [hge, ↓reduceIte]
    change 1 + (half + t.1 * (m - 1) + (j.1 - 1) - half) % (m - 1) = j.1
    have hsub : half + t.1 * (m - 1) + (j.1 - 1) - half = (j.1 - 1) + (m - 1) * t.1 := by
      have : t.1 * (m - 1) = (m - 1) * t.1 := mul_comm _ _
      omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
    omega
  · intro t₁ _ t₂ _ hEq
    have hv : half + t₁.1 * (m - 1) + (j.1 - 1) = half + t₂.1 * (m - 1) + (j.1 - 1) := by
      have := congrArg (fun v : BlockVertex r n D => v.2.1) hEq
      simpa [f] using this
    have hmul : t₁.1 * (m - 1) = t₂.1 * (m - 1) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm1_pos hmul)

/-- Intersection pattern `π_k(s) = |s ∩ W_k|` (`main.tex:233`). -/
noncomputable def interPattern {r n D : ℕ} (s : Finset (BlockVertex r n D))
    (k : Fin (numBlocks n D)) : ℕ :=
  (s.filter fun v => v.1 = k).card

/-- Definitional unfolding of `interPattern`. -/
lemma interPattern_def {r n D : ℕ} (s : Finset (BlockVertex r n D))
    (k : Fin (numBlocks n D)) :
    interPattern s k = (s.filter fun v => v.1 = k).card := by
  rfl

/-- Product over blocks `∏ k, Δ_{k+1} ^ π_k(s)` equals the vertex-wise product
`∏ v ∈ s, Δ_{v.1 + 1}`. -/
lemma prod_delta_interPattern_eq_prod_mem {r n D : ℕ} (s : Finset (BlockVertex r n D)) :
    (∏ k : Fin (numBlocks n D), delta n D (k.1 + 1) ^ interPattern s k) =
      ∏ v ∈ s, delta n D (v.1.1 + 1) := by
  classical
  have hpart : (∏ v ∈ s, delta n D (v.1.1 + 1)) =
      ∏ k : Fin (numBlocks n D), ∏ v ∈ s.filter (fun v => v.1 = k), delta n D (v.1.1 + 1) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun v : BlockVertex r n D => v.1)
      (t := (univ : Finset (Fin (numBlocks n D)))) (fun _ _ => mem_univ _)]
  rw [hpart]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [interPattern_def, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hv).2]

/-- The base probability factor `p^*` of Definition 4.1 (`main.tex:233`). -/
noncomputable def pStar (r n D : ℕ) : ℝ :=
  (2 : ℝ) ^ (r - 1) * (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) *
    (log2 (n : ℝ)) ^ (2 / (D : ℝ)) * (log2 (log2 (n : ℝ))) ^ (r + 1) / delta n D 1

/-- Definitional unfolding of `pStar`. -/
lemma pStar_def (r n D : ℕ) :
    pStar r n D =
      (2 : ℝ) ^ (r - 1) * (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) *
        (log2 (n : ℝ)) ^ (2 / (D : ℝ)) * (log2 (log2 (n : ℝ))) ^ (r + 1) / delta n D 1 := by
  rfl

/-- `pStar r n D > 0` for `r ≥ 2`, `D ≥ 2`, `n ≥ 4`. -/
lemma pStar_pos {r n D : ℕ} (hr : 2 ≤ r) (hn : 4 ≤ n) (hD : 2 ≤ D) : 0 < pStar r n D := by
  rw [pStar_def]
  have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hlog : 1 < log2 (n : ℝ) := by
    have h4 : (2 : ℝ) ^ (1 : ℝ) < (n : ℝ) := by norm_num; exact_mod_cast (by omega : 2 < n)
    rw [log2_def]
    have h1 : (1 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1 : ℝ)) := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
    rw [h1]
    exact Real.logb_lt_logb (by norm_num) (by positivity) h4
  have hloglog : 0 < log2 (log2 (n : ℝ)) := log2_pos hlog
  have hd1 : 0 < delta n D 1 := delta_pos (by omega) (by omega) 1
  positivity

/-- The raw edge probability `min 1 (p^* ∏_i Δ_i^{π_i(s)})` of Definition 4.1 (`main.tex:236`). -/
noncomputable def edgeProbReal (r n D : ℕ) (s : Finset (BlockVertex r n D)) : ℝ :=
  min 1 (pStar r n D * ∏ k : Fin (numBlocks n D), delta n D (k.1 + 1) ^ interPattern s k)

/-- Definitional unfolding of `edgeProbReal`. -/
lemma edgeProbReal_def (r n D : ℕ) (s : Finset (BlockVertex r n D)) :
    edgeProbReal r n D s =
      min 1 (pStar r n D * ∏ k : Fin (numBlocks n D), delta n D (k.1 + 1) ^ interPattern s k) := by
  rfl

/-- Vertex-wise product form of `edgeProbReal`. -/
lemma edgeProbReal_eq_min_prod (r n D : ℕ) (s : Finset (BlockVertex r n D)) :
    edgeProbReal r n D s = min 1 (pStar r n D * ∏ v ∈ s, delta n D (v.1.1 + 1)) := by
  rw [edgeProbReal_def, prod_delta_interPattern_eq_prod_mem]

/-- `0 ≤ edgeProbReal r n D s` for `r ≥ 2`, `D ≥ 2`, `n ≥ 4`. -/
lemma edgeProbReal_nonneg {r n D : ℕ} (hr : 2 ≤ r) (hn : 4 ≤ n) (hD : 2 ≤ D)
    (s : Finset (BlockVertex r n D)) : 0 ≤ edgeProbReal r n D s := by
  rw [edgeProbReal_eq_min_prod]
  refine le_min zero_le_one ?_
  have hp := le_of_lt (pStar_pos hr hn hD)
  have hprod : 0 ≤ ∏ v ∈ s, delta n D (v.1.1 + 1) :=
    Finset.prod_nonneg fun v _ => le_of_lt (delta_pos (by omega) (by omega) _)
  exact mul_nonneg hp hprod

/-- The `unitInterval`-valued edge probability `p_s` of Definition 4.1 (`main.tex:236`). -/
noncomputable def edgeProb (r n D : ℕ) (s : Finset (BlockVertex r n D)) : unitInterval :=
  ⟨max 0 (edgeProbReal r n D s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- For `r ≥ 2, D ≥ 2, n ≥ 4`, `(edgeProb r n D s : ℝ) = edgeProbReal r n D s`. -/
lemma edgeProb_coe {r n D : ℕ} (hr : 2 ≤ r) (hn : 4 ≤ n) (hD : 2 ≤ D)
    (s : Finset (BlockVertex r n D)) :
    (edgeProb r n D s : ℝ) = edgeProbReal r n D s := by
  exact max_eq_right (edgeProbReal_nonneg hr hn hD s)

/-- The random block model `Γ(r, n, D)` probability measure on `TauCeti.UniformHypergraph r W`
(`main.tex:238`). -/
noncomputable def randomBlockMeasure (r n D : ℕ) :
    Measure (TauCeti.UniformHypergraph r (BlockVertex r n D)) :=
  inhomRandomMeasure r (BlockVertex r n D) (edgeProb r n D)

/-- Definitional unfolding of `randomBlockMeasure`. -/
lemma randomBlockMeasure_def (r n D : ℕ) :
    randomBlockMeasure r n D = inhomRandomMeasure r (BlockVertex r n D) (edgeProb r n D) := by
  rfl

/-- `randomBlockMeasure r n D` is a probability measure. -/
instance instIsProbabilityMeasureRandomBlockMeasure (r n D : ℕ) :
    IsProbabilityMeasure (randomBlockMeasure r n D) := by
  rw [randomBlockMeasure_def]
  infer_instance

end RandomBlockModelDefs

/-! ### Definition 4.4: Well-Behaved Multi-Sets -/

section WellBehaved

variable {V : Type*}

/-- Vertex union `V(B) = ⋃_{b ∈ B} b` of a family `B` of `(r - 1)`-subsets (`main.tex:289`). -/
def linkVertices [DecidableEq V] (B : Finset (Finset V)) : Finset V :=
  B.biUnion id

/-- Definitional unfolding of `linkVertices`. -/
lemma linkVertices_def [DecidableEq V] (B : Finset (Finset V)) :
    linkVertices B = B.biUnion id := by
  rfl

/-- Membership characterization for `linkVertices`. -/
@[simp]
lemma mem_linkVertices_iff [DecidableEq V] {B : Finset (Finset V)} {u : V} :
    u ∈ linkVertices B ↔ ∃ b ∈ B, u ∈ b := by
  rw [linkVertices_def, mem_biUnion]
  rfl

/-- Vertex union `V(ℬ) = ⋃_{i} V(B_i)` of a multi-set `ℬ` of link families (`main.tex:291`). -/
def familyVertices [DecidableEq V] {t : ℕ} (ℬ : Fin t → Finset (Finset V)) : Finset V :=
  univ.biUnion fun i => linkVertices (ℬ i)

/-- Definitional unfolding of `familyVertices`. -/
lemma familyVertices_def [DecidableEq V] {t : ℕ} (ℬ : Fin t → Finset (Finset V)) :
    familyVertices ℬ = univ.biUnion fun i => linkVertices (ℬ i) := by
  rfl

/-- Membership characterization for `familyVertices`. -/
@[simp]
lemma mem_familyVertices_iff [DecidableEq V] {t : ℕ} {ℬ : Fin t → Finset (Finset V)} {u : V} :
    u ∈ familyVertices ℬ ↔ ∃ i : Fin t, u ∈ linkVertices (ℬ i) := by
  rw [familyVertices_def, mem_biUnion]
  simp

/-- **Definition 4.4** (`def:well`, `main.tex:294-304`): a multi-set `ℬ = {B_i}_{i=1}^t` of
subsets of `binom(W, r - 1)` is **well-behaved** if it satisfies `(WB1)`, `(WB2)`, and `(WB3)`. -/
def IsWellBehaved (r n D : ℕ) {t : ℕ}
    (ℬ : Fin t → Finset (Finset (BlockVertex r n D))) : Prop :=
  (∀ i : Fin t, ∀ b ∈ ℬ i, b.card = r - 1) ∧
  (∀ i : Fin t, (ℬ i).card ≤ D) ∧
  (∀ (k : Fin (numBlocks n D)) (u : BlockVertex r n D), u.1 = k →
    ((univ.filter fun i : Fin t => u ∈ linkVertices (ℬ i)).card : ℝ) ≤ delta n D k.1) ∧
  (∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
    ((familyVertices ℬ ∩ subBlockSet r n D k j).card : ℝ) ≤
      (1 / 2 : ℝ) * ((subBlockSet r n D k j).card : ℝ))

/-- Definitional unfolding of `IsWellBehaved`. -/
lemma isWellBehaved_def (r n D : ℕ) {t : ℕ}
    (ℬ : Fin t → Finset (Finset (BlockVertex r n D))) :
    IsWellBehaved r n D ℬ =
      ((∀ i : Fin t, ∀ b ∈ ℬ i, b.card = r - 1) ∧
      (∀ i : Fin t, (ℬ i).card ≤ D) ∧
      (∀ (k : Fin (numBlocks n D)) (u : BlockVertex r n D), u.1 = k →
        ((univ.filter fun i : Fin t => u ∈ linkVertices (ℬ i)).card : ℝ) ≤ delta n D k.1) ∧
      (∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
        ((familyVertices ℬ ∩ subBlockSet r n D k j).card : ℝ) ≤
          (1 / 2 : ℝ) * ((subBlockSet r n D k j).card : ℝ))) := by
  rfl

/-- Any sub-multiset `ℬ ∘ f` (for injective `f : Fin t' → Fin t`) of a well-behaved multi-set is
well-behaved. -/
lemma isWellBehaved_comp_inj {r n D t t' : ℕ}
    {ℬ : Fin t → Finset (Finset (BlockVertex r n D))} (hℬ : IsWellBehaved r n D ℬ)
    {f : Fin t' → Fin t} (hf : Function.Injective f) :
    IsWellBehaved r n D (ℬ ∘ f) := by
  rw [isWellBehaved_def] at hℬ ⊢
  rcases hℬ with ⟨hcard, hwb1, hwb2, hwb3⟩
  refine ⟨fun i => hcard (f i), fun i => hwb1 (f i), fun k u hu => ?_, fun k j => ?_⟩
  · have hle : (univ.filter fun i : Fin t' => u ∈ linkVertices (ℬ (f i))).card ≤
        (univ.filter fun i : Fin t => u ∈ linkVertices (ℬ i)).card := by
      refine Finset.card_le_card_of_injOn f ?_ fun a _ b _ h => hf h
      intro i hi
      rw [mem_coe, mem_filter] at hi ⊢
      exact ⟨mem_univ _, hi.2⟩
    exact le_trans (Nat.cast_le.mpr hle) (hwb2 k u hu)
  · have hsub : familyVertices (ℬ ∘ f) ∩ subBlockSet r n D k j ⊆
        familyVertices ℬ ∩ subBlockSet r n D k j := by
      intro u hu
      rw [mem_inter, mem_familyVertices_iff] at hu ⊢
      rcases hu with ⟨⟨i, hi⟩, hsub⟩
      exact ⟨⟨f i, hi⟩, hsub⟩
    exact le_trans (Nat.cast_le.mpr (card_le_card hsub)) (hwb3 k j)

/-- Pointwise trimming `ℬ' i ⊆ ℬ i` preserves well-behavedness. -/
lemma isWellBehaved_of_subset {r n D t : ℕ}
    {ℬ ℬ' : Fin t → Finset (Finset (BlockVertex r n D))} (hℬ : IsWellBehaved r n D ℬ)
    (hsub : ∀ i : Fin t, ℬ' i ⊆ ℬ i) :
    IsWellBehaved r n D ℬ' := by
  rw [isWellBehaved_def] at hℬ ⊢
  rcases hℬ with ⟨hcard, hwb1, hwb2, hwb3⟩
  refine ⟨fun i b hb => hcard i b (hsub i hb),
    fun i => le_trans (card_le_card (hsub i)) (hwb1 i), fun k u hu => ?_, fun k j => ?_⟩
  · have hle : (univ.filter fun i : Fin t => u ∈ linkVertices (ℬ' i)).card ≤
        (univ.filter fun i : Fin t => u ∈ linkVertices (ℬ i)).card := by
      refine card_le_card fun i hi => ?_
      rw [mem_filter, mem_linkVertices_iff] at hi ⊢
      rcases hi with ⟨_, b, hb, hub⟩
      exact ⟨mem_univ _, b, hsub i hb, hub⟩
    exact le_trans (Nat.cast_le.mpr hle) (hwb2 k u hu)
  · have hsub' : familyVertices ℬ' ∩ subBlockSet r n D k j ⊆
        familyVertices ℬ ∩ subBlockSet r n D k j := by
      intro u hu
      rw [mem_inter, mem_familyVertices_iff] at hu ⊢
      rcases hu with ⟨⟨i, hi⟩, hsb⟩
      rw [mem_linkVertices_iff] at hi
      rcases hi with ⟨b, hb, hub⟩
      exact ⟨⟨i, mem_linkVertices_iff.mpr ⟨b, hsub i hb, hub⟩⟩, hsb⟩
    exact le_trans (Nat.cast_le.mpr (card_le_card hsub')) (hwb3 k j)

end WellBehaved

end Papers.arxiv_2511_23341
