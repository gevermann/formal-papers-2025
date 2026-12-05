module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyang Sun, "Noise Quantification and
   Control in Circuits via Strong Data-Processing Inequalities", arXiv:2507.15108 (v1),
   https://arxiv.org/abs/2507.15108v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15108.BinaryChannelSDPI
public import Mathlib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import PaperLib.Combinatorics.Digraph.Basic
import PaperLib.InformationTheory.Entropy.SourceCoding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Basic.Real.Basic

/-!
# Circuit Strong Data-Processing, Minimum Depth, and Maximum Noise Bounds

Formalization of Section 2.2 of Chenyang Sun, *"Noise Quantification and Control in Circuits via
Strong Data-Processing Inequalities"* (`arXiv:2507.15108v1`), under standard Lean axioms.

## Main declarations

- `DagCircuit`, `DagCircuit.circuitWalks`, `DagCircuit.pathWeightSum`,
  `DagCircuit.HasDepthLe`, `DagCircuit.HasFanInLe`: finite acyclic Boolean circuits, walk
  enumeration, contraction-weighted path sums, depth, and fan-in bounds.
- `wireVal`, `preNoise`, `inputBitPMF`, `bernoulliPairPMF`, `noisyCircuitPMF`,
  `noisyCircuitMeasure`, `fixedCircuitPMF`, `fixedCircuitMeasure`, `ComputesDeltaReliably`:
  canonical noisy circuit execution with independent per-gate `(a, b)`-noisy channels.
- `graph_sdpi`, `graph_sdpi_noisyCircuit`, `tree_path_weight_sum_le`: graph SDPI and path sum.
- `DependsOn`, `DependsOnSet`, `circuit_depth_bound_gt`, `circuit_depth_bound_le`,
  `depthbound_missing_delta_half_counterexample`, `noise_threshold_asymmetric`,
  `noise_threshold_symmetric`, `exists_reliable_circuit_depth_bound_witness`: depth lower bounds,
  noise thresholds, boundary counterexample, and nontrivial joint witness.

## Source correspondence

In `main.tex` (`arXiv:2507.15108v1`, Section 2.2):
- `\label{lem: graphspdi}` and `\label{fig: diagram}`: `graph_sdpi`, `graph_sdpi_noisyCircuit`,
  `isBinaryNoisyChannel_noisyCircuit`, `isMarkovChain_noisyCircuit`.
- `\label{lem: treesum}`: `tree_path_weight_sum_le`.
- `\label{thm: depthbound}`: `circuit_depth_bound_gt`, `circuit_depth_bound_le` (repaired).
- Noise threshold remarks (`L628–L635`): `noise_threshold_asymmetric`,
  `noise_threshold_symmetric`.

## Formalization Notes

1. In `\label{thm: depthbound}`, the source omits `δ ≤ 1 / 2` (motivating `Δ = 1 - h(δ)` at L557 by
   error near `1`, while applying `h(P(err)) ≤ h(δ)` at L573, which fails on `(1 / 2, 1]`),
   witnessed by `depthbound_missing_delta_half_counterexample` (`n = 9, k = 1, a = b = 1/2,
   δ = 3/4`). Explicit bounds `1 ≤ S.card` and `1 ≤ k` guard `1 / n`, `log (n Δ)`, and `1 / k`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_15108

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Filter Set

/-! ### Canonical DAG circuit carrier and walk enumeration -/

section DagCircuit

/-- A finite directed-acyclic Boolean circuit on vertices `V`: inputs are source vertices,
internal gates evaluate local Boolean functions depending only on incoming neighbors. -/
@[ext]
structure DagCircuit (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying directed graph of wires between inputs and gates. -/
  graph : Digraph V
  /-- Acyclicity of the circuit graph. -/
  acyclic : graph.IsAcyclic
  /-- Set of input vertices. -/
  inputs : Finset V
  /-- Every input vertex is a source (has no incoming arcs). -/
  inputs_isSource : ∀ v ∈ inputs, graph.IsSource v
  /-- Local gate evaluation function (arbitrary at input vertices). -/
  gateFn : V → (V → Bool) → Bool
  /-- At each gate vertex `v ∉ inputs`, `gateFn v` depends only on in-neighbors of `v`. -/
  gateFn_local : ∀ v, v ∉ inputs → ∀ x y : V → Bool,
    (∀ u, graph.Adj u v → x u = y u) → gateFn v x = gateFn v y

variable {V : Type*} [Fintype V] [DecidableEq V] (C : DagCircuit V)

/-- Every directed walk in an acyclic circuit `C` has length strictly less than `Fintype.card V`.
-/
theorem DagCircuit.length_lt_card_of_arrowWalk {u v : V}
    (p : TauCeti.ArrowWalk C.graph.AdjHom u v) : p.length < Fintype.card V := by
  have hnodup : p.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def p).mp (C.acyclic.isPath_arrowWalk p)
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨C.graph.AdjHom⟩ u v p
  have hle : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  omega

/-- Finite set of all directed walks from `u` to `v` in an acyclic circuit `C`. -/
def DagCircuit.circuitWalks (u v : V) : Finset (TauCeti.ArrowWalk C.graph.AdjHom u v) := by
  classical exact (Finset.range (Fintype.card V)).biUnion fun l ↦ C.graph.finsetWalkLength l u v

/-- Definitional unfolding of `DagCircuit.circuitWalks`. -/
lemma DagCircuit.circuitWalks_def (u v : V) :
    C.circuitWalks u v = by
      classical
      exact (Finset.range (Fintype.card V)).biUnion fun l ↦ C.graph.finsetWalkLength l u v := by
  rfl

/-- Every directed walk from `u` to `v` in `C` belongs to `C.circuitWalks u v`. -/
@[simp] theorem DagCircuit.mem_circuitWalks {u v : V}
    (p : TauCeti.ArrowWalk C.graph.AdjHom u v) : p ∈ C.circuitWalks u v := by
  classical rw [DagCircuit.circuitWalks_def, Finset.mem_biUnion]
  exact ⟨p.length, Finset.mem_range.mpr (C.length_lt_card_of_arrowWalk p),
    Digraph.mem_finsetWalkLength_iff.mpr rfl⟩

/-- At any vertex `u`, the only directed walk in `C` from `u` to `u` is the trivial nil walk. -/
theorem DagCircuit.circuitWalks_self (u : V) :
    C.circuitWalks u u = {TauCeti.ArrowWalk.nil u} := by
  ext p; simp only [DagCircuit.mem_circuitWalks, Finset.mem_singleton, true_iff]
  exact @Quiver.Path.eq_nil_of_length_zero V ⟨C.graph.AdjHom⟩ u p
    (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp C.acyclic u p)

/-- If `v ∈ C.inputs` and `u ≠ v`, there are no directed walks from `u` to `v` in `C`. -/
theorem DagCircuit.circuitWalks_eq_empty_of_isSource_ne {u v : V}
    (hv : v ∈ C.inputs) (huv : u ≠ v) : C.circuitWalks u v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p _
  cases p with | nil => exact huv rfl | cons _ e => exact C.inputs_isSource v hv _ e.down

/-- Contraction-weighted sum of all directed walks in `C` from `u` to vertices in `S`. -/
def DagCircuit.pathWeightSum (r : ℝ) (u : V) (S : Finset V) : ℝ :=
  ∑ v ∈ S, ∑ p ∈ C.circuitWalks u v, r ^ p.length

/-- Definitional unfolding of `DagCircuit.pathWeightSum`. -/
lemma DagCircuit.pathWeightSum_def (r : ℝ) (u : V) :
    C.pathWeightSum r u = fun S ↦ ∑ v ∈ S, ∑ p ∈ C.circuitWalks u v, r ^ p.length := by rfl

/-- Pointwise evaluation of `DagCircuit.pathWeightSum`. -/
@[simp] theorem DagCircuit.pathWeightSum_apply (r : ℝ) (u : V) (S : Finset V) :
    C.pathWeightSum r u S = ∑ v ∈ S, ∑ p ∈ C.circuitWalks u v, r ^ p.length := by rfl

/-- `pathWeightSum` on `{u}` equals `1` in an acyclic circuit `C`. -/
theorem DagCircuit.pathWeightSum_singleton_self (r : ℝ) (u : V) :
    C.pathWeightSum r u {u} = 1 := by simp [DagCircuit.circuitWalks_self]

/-- `pathWeightSum` from `u` to a distinct input vertex `v ∈ C.inputs` is `0`. -/
theorem DagCircuit.pathWeightSum_singleton_of_isSource_ne (r : ℝ) {u v : V}
    (hv : v ∈ C.inputs) (huv : u ≠ v) : C.pathWeightSum r u {v} = 0 := by
  simp [C.circuitWalks_eq_empty_of_isSource_ne hv huv]

/-- Nonnegativity of `pathWeightSum` when `0 ≤ r`. -/
theorem DagCircuit.pathWeightSum_nonneg {r : ℝ} (hr : 0 ≤ r) (u : V) (S : Finset V) :
    0 ≤ C.pathWeightSum r u S :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr _

/-- Monotonicity of `pathWeightSum` in the target set `S` when `0 ≤ r`. -/
theorem DagCircuit.pathWeightSum_mono {r : ℝ} (hr : 0 ≤ r) (u : V) {S T : Finset V}
    (hST : S ⊆ T) : C.pathWeightSum r u S ≤ C.pathWeightSum r u T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr _

/-- Subadditivity of `pathWeightSum` under unions when `0 ≤ r`. -/
theorem DagCircuit.pathWeightSum_union_le {r : ℝ} (hr : 0 ≤ r) (u : V) (S T : Finset V) :
    C.pathWeightSum r u (S ∪ T) ≤ C.pathWeightSum r u S + C.pathWeightSum r u T := by
  simp only [DagCircuit.pathWeightSum_apply]
  have hinter := Finset.sum_union_inter (s₁ := S) (s₂ := T)
    (f := fun v ↦ ∑ p ∈ C.circuitWalks u v, r ^ p.length)
  linarith [show 0 ≤ ∑ v ∈ S ∩ T, ∑ p ∈ C.circuitWalks u v, r ^ p.length from
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr _]

/-- Whenever `u ∈ S` and `0 ≤ r`, `1 ≤ C.pathWeightSum r u S`. -/
theorem DagCircuit.one_le_pathWeightSum_of_mem {r : ℝ} (hr : 0 ≤ r) {u : V} {S : Finset V}
    (hu : u ∈ S) : 1 ≤ C.pathWeightSum r u S := by
  have hle := C.pathWeightSum_mono hr u (Finset.singleton_subset_iff.mpr hu)
  rwa [DagCircuit.pathWeightSum_singleton_self] at hle

/-- Last-step decomposition of `C.pathWeightSum r u {v}` when `u ≠ v`. -/
theorem DagCircuit.pathWeightSum_singleton_decomp [DecidableRel C.graph.Adj]
    (r : ℝ) {u v : V} (huv : u ≠ v) :
    C.pathWeightSum r u {v} =
      r * ∑ w ∈ {w : V | C.graph.Adj w v}, C.pathWeightSum r u {w} := by
  simp only [DagCircuit.pathWeightSum_apply, Finset.sum_singleton]
  have hbij : (∑ p ∈ C.circuitWalks u v, r ^ p.length) =
      ∑ x ∈ (Finset.univ.filter fun w ↦ C.graph.Adj w v).sigma (fun w ↦ C.circuitWalks u w),
        r ^ (x.2.length + 1) := by
    refine (Finset.sum_bij
      (fun x hx ↦ x.2.cons ⟨(Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2⟩)
      (fun _ _ ↦ C.mem_circuitWalks _) ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro ⟨w₁, q₁⟩ _ ⟨w₂, q₂⟩ _ heq
      have hv := congrArg (TauCeti.ArrowWalk.vertices (Q := C.graph.AdjHom)) heq
      simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.append_cancel_right_eq] at hv
      have htl := congrArg (@Quiver.Path.toList V ⟨C.graph.AdjHom⟩ u v) heq
      have hw1 : w₁ = w₂ := (List.cons_eq_cons.mp (show w₁ :: @Quiver.Path.toList V
        ⟨C.graph.AdjHom⟩ u w₁ q₁ = w₂ :: @Quiver.Path.toList V ⟨C.graph.AdjHom⟩ u w₂ q₂
        from htl)).1
      subst hw1; have hq : q₁ = q₂ := TauCeti.ArrowWalk.vertices_injective hv; subst hq; rfl
    · intro p _; cases p with
      | nil => exact (huv rfl).elim
      | @cons w _ q e =>
        refine ⟨⟨w, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, e.down⟩, C.mem_circuitWalks q⟩, ?_⟩
        rcases e with ⟨_⟩; rfl
  rw [hbij, Finset.sum_sigma, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ pow_succ' r q.length

/-- `C.HasDepthLe out d` holds if every directed walk from `u ∈ C.inputs` to `out` has length
at most `d`. -/
def DagCircuit.HasDepthLe (out : V) (d : ℕ) : Prop :=
  ∀ u ∈ C.inputs, ∀ p : TauCeti.ArrowWalk C.graph.AdjHom u out, p.length ≤ d

/-- Definitional unfolding of `DagCircuit.HasDepthLe`. -/
lemma DagCircuit.hasDepthLe_def (out : V) (d : ℕ) :
    C.HasDepthLe out d =
      ∀ u ∈ C.inputs, ∀ p : TauCeti.ArrowWalk C.graph.AdjHom u out, p.length ≤ d := by rfl

/-- Characterization of `DagCircuit.HasDepthLe`. -/
@[simp] theorem DagCircuit.hasDepthLe_iff {C : DagCircuit V} {out : V} {d : ℕ} :
    C.HasDepthLe out d ↔
      ∀ u ∈ C.inputs, ∀ p : TauCeti.ArrowWalk C.graph.AdjHom u out, p.length ≤ d := by rfl

/-- Predecessor depth descent: if `out` has depth `≤ d + 1` and `C.graph.Adj w out`, then `w`
has depth `≤ d`. -/
theorem DagCircuit.HasDepthLe.pred {C : DagCircuit V} {out w : V} {d : ℕ}
    (h : C.HasDepthLe out (d + 1)) (hw : C.graph.Adj w out) : C.HasDepthLe w d := by
  intro u hu q; have hq := h u hu (q.cons ⟨hw⟩); change q.length + 1 ≤ d + 1 at hq; omega

/-- `C.HasFanInLe k` holds if every gate vertex `v ∉ C.inputs` has in-degree at most `k`. -/
def DagCircuit.HasFanInLe (k : ℕ) : Prop := ∀ v ∉ C.inputs, C.graph.inDegree v ≤ k

/-- Definitional unfolding of `DagCircuit.HasFanInLe`. -/
lemma DagCircuit.hasFanInLe_def (k : ℕ) :
    C.HasFanInLe k = ∀ v ∉ C.inputs, C.graph.inDegree v ≤ k := by rfl

/-- Characterization of `DagCircuit.HasFanInLe`. -/
@[simp] theorem DagCircuit.hasFanInLe_iff {C : DagCircuit V} {k : ℕ} :
    C.HasFanInLe k ↔ ∀ v ∉ C.inputs, C.graph.inDegree v ≤ k := by rfl

end DagCircuit

/-! ### Canonical noisy circuit execution -/

section NoisyCircuitExecution

variable {V : Type*} [Fintype V] [DecidableEq V]

section WireEval

private def wireValAux (C : DagCircuit V) (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, C.graph.Adj u v → σ u < σ v) (v : V) (ω : V → Bool × Bool) : Bool :=
  if v ∈ C.inputs then (ω v).1
  else
    if C.gateFn v (fun u ↦ @dite Bool (C.graph.Adj u v) (Classical.dec _)
        (fun h ↦ (fun (_ : C.graph.Adj u v) ↦ wireValAux C σ hσ u ω) h) (fun _ ↦ false))
    then !(ω v).2 else (ω v).1
termination_by (σ v).1
decreasing_by exact hσ h

private lemma wireValAux_def (C : DagCircuit V) (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, C.graph.Adj u v → σ u < σ v) (v : V) (ω : V → Bool × Bool) :
    wireValAux C σ hσ v ω =
      if v ∈ C.inputs then (ω v).1
      else if C.gateFn v (fun u ↦ wireValAux C σ hσ u ω) then !(ω v).2 else (ω v).1 := by
  conv_lhs => rw [wireValAux]
  by_cases hv : v ∈ C.inputs
  · simp [hv]
  · have hloc : C.gateFn v (fun u ↦ @dite Bool (C.graph.Adj u v) (Classical.dec _)
        (fun h ↦ (fun (_ : C.graph.Adj u v) ↦ wireValAux C σ hσ u ω) h) (fun _ ↦ false)) =
        C.gateFn v (fun u ↦ wireValAux C σ hσ u ω) :=
      C.gateFn_local v hv _ _ fun u hu ↦ by simp [hu]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, ite_eq_right_iff.mpr fun h ↦ absurd h hv, hloc]

private lemma wireValAux_congr_order (C : DagCircuit V) (σ₁ σ₂ : V ≃ Fin (Fintype.card V))
    (hσ₁ : ∀ ⦃u v : V⦄, C.graph.Adj u v → σ₁ u < σ₁ v)
    (hσ₂ : ∀ ⦃u v : V⦄, C.graph.Adj u v → σ₂ u < σ₂ v) (v : V) (ω : V → Bool × Bool) :
    wireValAux C σ₁ hσ₁ v ω = wireValAux C σ₂ hσ₂ v ω := by
  have hind : ∀ n : ℕ, ∀ v : V, (σ₁ v).1 = n →
      wireValAux C σ₁ hσ₁ v ω = wireValAux C σ₂ hσ₂ v ω := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro v rfl; rw [wireValAux_def, wireValAux_def]
      by_cases hvin : v ∈ C.inputs
      · simp [hvin]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvin,
          ite_eq_right_iff.mpr fun h ↦ absurd h hvin,
          C.gateFn_local v hvin _ _ fun u hu ↦ ih (σ₁ u).1 (hσ₁ hu) u rfl]
  exact hind (σ₁ v).1 v rfl

/-- Canonical noisy wire value of vertex `v` in `C` on realization `ω : V → Bool × Bool`,
independent of the choice of topological ordering of `C.graph`. -/
def wireVal (C : DagCircuit V) (v : V) (ω : V → Bool × Bool) : Bool :=
  wireValAux C (Digraph.isAcyclic_iff_exists_equiv_fin.mp C.acyclic).choose
    (Digraph.isAcyclic_iff_exists_equiv_fin.mp C.acyclic).choose_spec v ω

/-- Pre-noise output of vertex `v` in circuit `C`, evaluated via `C.gateFn v` on `wireVal`. -/
def preNoise (C : DagCircuit V) (v : V) (ω : V → Bool × Bool) : Bool :=
  C.gateFn v (fun u ↦ wireVal C u ω)

/-- Definitional unfolding of `preNoise`. -/
lemma preNoise_def (C : DagCircuit V) :
    preNoise C = fun v ω ↦ C.gateFn v (fun u ↦ wireVal C u ω) := by rfl

/-- Pointwise evaluation of `preNoise`. -/
@[simp] theorem preNoise_apply (C : DagCircuit V) (v : V) (ω : V → Bool × Bool) :
    preNoise C v ω = C.gateFn v (fun u ↦ wireVal C u ω) := by rfl

/-- Unfolding identity for `wireVal` in terms of `C.inputs` and `preNoise`. -/
lemma wireVal_def (C : DagCircuit V) (v : V) (ω : V → Bool × Bool) :
    wireVal C v ω =
      if v ∈ C.inputs then (ω v).1
      else if preNoise C v ω then !(ω v).2 else (ω v).1 :=
  wireValAux_def C _ _ v ω

/-- At an input vertex `v ∈ C.inputs`, `wireVal` reads `(ω v).1`. -/
@[simp] theorem wireVal_input (C : DagCircuit V) {v : V} (hv : v ∈ C.inputs)
    (ω : V → Bool × Bool) : wireVal C v ω = (ω v).1 := by
  rw [wireVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]

/-- At a gate vertex `v ∉ C.inputs`, `wireVal` applies the `(ω v)` flip to `preNoise`. -/
theorem wireVal_gate (C : DagCircuit V) {v : V} (hv : v ∉ C.inputs) (ω : V → Bool × Bool) :
    wireVal C v ω = if preNoise C v ω then !(ω v).2 else (ω v).1 := by
  rw [wireVal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv]

private lemma sigma_le_of_reflTransGen (C : DagCircuit V)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, C.graph.Adj u v → σ u < σ v)
    {u v : V} (h : Relation.ReflTransGen C.graph.Adj u v) : σ u ≤ σ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ huv ih => exact ih.trans (hσ huv).le

/-- `wireVal C v ω` depends only on ancestors `u` reaching `v` in `C.graph`. -/
theorem wireVal_eq_of_agree_ancestors (C : DagCircuit V) {v : V} {ω₁ ω₂ : V → Bool × Bool}
    (hagree : ∀ u, Relation.ReflTransGen C.graph.Adj u v → ω₁ u = ω₂ u) :
    wireVal C v ω₁ = wireVal C v ω₂ := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp C.acyclic
  have hind : ∀ n : ℕ, ∀ v : V, (σ v).1 = n →
      (∀ u, Relation.ReflTransGen C.graph.Adj u v → ω₁ u = ω₂ u) →
      wireVal C v ω₁ = wireVal C v ω₂ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro v rfl hagr; by_cases hvin : v ∈ C.inputs
      · rw [wireVal_input C hvin, wireVal_input C hvin, hagr v .refl]
      · rw [wireVal_gate C hvin, wireVal_gate C hvin, preNoise_apply, preNoise_apply,
          C.gateFn_local v hvin _ _ fun u hu ↦
            ih (σ u).1 (hσ hu) u rfl fun w hw ↦ hagr w (hw.tail hu),
          hagr v .refl]
  exact hind (σ v).1 v rfl hagree

end WireEval

section CircuitPMFs

/-- Bernoulli input distribution `Ber(p) × δ_false` on `Bool × Bool`. -/
def inputBitPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun x : Bool × Bool ↦
    if x.2 then 0 else ENNReal.ofReal (if x.1 then p else 1 - p)) (by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)])
lemma inputBitPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (inputBitPMF p hp0 hp1 : Bool × Bool → ℝ≥0∞) = fun x ↦
      if x.2 then 0 else ENNReal.ofReal (if x.1 then p else 1 - p) := by rfl
@[simp] theorem inputBitPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r₀ r₁ : Bool) :
    inputBitPMF p hp0 hp1 (r₀, r₁) =
      if r₁ then 0 else ENNReal.ofReal (if r₀ then p else 1 - p) := by rfl

variable (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)

/-- Independent pair of Bernoulli distributions `Ber(a) × Ber(b)` on `Bool × Bool`. -/
def bernoulliPairPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun x : Bool × Bool ↦
    ENNReal.ofReal ((if x.1 then a else 1 - a) * (if x.2 then b else 1 - b))) (by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    have h1 := mul_nonneg ha0 hb0; have h2 := mul_nonneg ha0 (sub_nonneg.mpr hb1)
    have h3 := mul_nonneg (sub_nonneg.mpr ha1) hb0
    have h4 := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add h3 h4,
      ← ENNReal.ofReal_add (add_nonneg h1 h2) (add_nonneg h3 h4),
      show a * b + a * (1 - b) + ((1 - a) * b + (1 - a) * (1 - b)) = 1 by ring,
      ENNReal.ofReal_one])
lemma bernoulliPairPMF_def :
    (bernoulliPairPMF a b ha0 ha1 hb0 hb1 : Bool × Bool → ℝ≥0∞) = fun x ↦
      ENNReal.ofReal ((if x.1 then a else 1 - a) * (if x.2 then b else 1 - b)) := by rfl
@[simp] theorem bernoulliPairPMF_apply (r₀ r₁ : Bool) :
    bernoulliPairPMF a b ha0 ha1 hb0 hb1 (r₀, r₁) =
      ENNReal.ofReal ((if r₀ then a else 1 - a) * (if r₁ then b else 1 - b)) := by rfl

end CircuitPMFs

section NoisyMeasureDefs

variable (C : DagCircuit V) (x_in : C.inputs → Bool) (x₀ : C.inputs)
  (p₀ : ℝ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
  (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)

/-- Product PMF on `V → Bool × Bool` for noisy execution of `C` with fixed base input `x_in`,
distinguished input `x₀` distributed as `Ber(p₀)`, and independent `(a, b)`-noisy gates. -/
def noisyCircuitPMF : PMF (V → Bool × Bool) :=
  PMF.pi fun v : V ↦ if hv : v ∈ C.inputs then
      if v = x₀.1 then inputBitPMF p₀ hp₀0 hp₀1 else PMF.pure (x_in ⟨v, hv⟩, false)
    else bernoulliPairPMF a b ha0 ha1 hb0 hb1
lemma noisyCircuitPMF_def :
    noisyCircuitPMF C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1 = PMF.pi fun v : V ↦
      if hv : v ∈ C.inputs then
        if v = x₀.1 then inputBitPMF p₀ hp₀0 hp₀1 else PMF.pure (x_in ⟨v, hv⟩, false)
      else bernoulliPairPMF a b ha0 ha1 hb0 hb1 := by rfl
@[simp] theorem noisyCircuitPMF_apply (ω : V → Bool × Bool) :
    noisyCircuitPMF C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1 ω =
      ∏ v : V, (if hv : v ∈ C.inputs then
        if v = x₀.1 then inputBitPMF p₀ hp₀0 hp₀1 else PMF.pure (x_in ⟨v, hv⟩, false)
      else bernoulliPairPMF a b ha0 ha1 hb0 hb1) (ω v) := by rfl

/-- Probability measure associated to `noisyCircuitPMF`. -/
def noisyCircuitMeasure : Measure (V → Bool × Bool) :=
  (noisyCircuitPMF C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1).toMeasure
lemma noisyCircuitMeasure_def :
    noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1 =
      (noisyCircuitPMF C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1).toMeasure := by rfl
@[simp] theorem noisyCircuitMeasure_apply (s : Set (V → Bool × Bool)) :
    noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1 s =
      (noisyCircuitPMF C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1).toMeasure s := by rfl

/-- `noisyCircuitMeasure` is a probability measure. -/
instance instIsProbabilityMeasureNoisyCircuitMeasure :
    IsProbabilityMeasure (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1) :=
  PMF.toMeasure.isProbabilityMeasure _

end NoisyMeasureDefs

section FixedMeasureDefs

variable (C : DagCircuit V) (x_in : C.inputs → Bool)
  (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)

/-- Product PMF on `V → Bool × Bool` for noisy execution of `C` on fixed input `x_in`. -/
def fixedCircuitPMF : PMF (V → Bool × Bool) :=
  PMF.pi fun v : V ↦ if hv : v ∈ C.inputs then PMF.pure (x_in ⟨v, hv⟩, false)
    else bernoulliPairPMF a b ha0 ha1 hb0 hb1
lemma fixedCircuitPMF_def :
    fixedCircuitPMF C x_in a b ha0 ha1 hb0 hb1 = PMF.pi fun v : V ↦
      if hv : v ∈ C.inputs then PMF.pure (x_in ⟨v, hv⟩, false)
      else bernoulliPairPMF a b ha0 ha1 hb0 hb1 := by rfl
@[simp] theorem fixedCircuitPMF_apply (ω : V → Bool × Bool) :
    fixedCircuitPMF C x_in a b ha0 ha1 hb0 hb1 ω =
      ∏ v : V, (if hv : v ∈ C.inputs then PMF.pure (x_in ⟨v, hv⟩, false)
        else bernoulliPairPMF a b ha0 ha1 hb0 hb1) (ω v) := by rfl

/-- Probability measure associated to `fixedCircuitPMF`. -/
def fixedCircuitMeasure : Measure (V → Bool × Bool) :=
  (fixedCircuitPMF C x_in a b ha0 ha1 hb0 hb1).toMeasure
lemma fixedCircuitMeasure_def :
    fixedCircuitMeasure C x_in a b ha0 ha1 hb0 hb1 =
      (fixedCircuitPMF C x_in a b ha0 ha1 hb0 hb1).toMeasure := by rfl
@[simp] theorem fixedCircuitMeasure_apply (s : Set (V → Bool × Bool)) :
    fixedCircuitMeasure C x_in a b ha0 ha1 hb0 hb1 s =
      (fixedCircuitPMF C x_in a b ha0 ha1 hb0 hb1).toMeasure s := by rfl

/-- `fixedCircuitMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFixedCircuitMeasure :
    IsProbabilityMeasure (fixedCircuitMeasure C x_in a b ha0 ha1 hb0 hb1) :=
  PMF.toMeasure.isProbabilityMeasure _

end FixedMeasureDefs

private def piSplitEquiv {V' : Type*} {α : V' → Type*} (g : V') :
    (∀ v, α v) ≃ α g × (∀ v : {v : V' // v ≠ g}, α v.1) where
  toFun ω := (ω g, fun v ↦ ω v.1)
  invFun p v := @dite (α v) (v = g) (Classical.propDecidable _) (fun h ↦ h ▸ p.1)
    (fun h ↦ p.2 ⟨v, h⟩)
  left_inv ω := by ext v; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
  right_inv p := Prod.ext (by simp) (funext fun v ↦ by simp [v.2])

private lemma pi_pmf_prod_split {V' : Type*} [Fintype V'] {α : V' → Type*}
    (p : ∀ v, PMF (α v)) (g : V') (x : α g) (r : ∀ v : {v : V' // v ≠ g}, α v.1)
    [Fintype {v : V' // v ≠ g}] :
    PMF.pi p ((piSplitEquiv g).symm (x, r)) =
      p g x * PMF.pi (fun v : {v : V' // v ≠ g} ↦ p v.1) r := by
  classical
  rw [PMF.pi_apply, PMF.pi_apply,
    ← Finset.mul_prod_erase Finset.univ (fun v ↦ p v ((piSplitEquiv g).symm (x, r) v))
      (Finset.mem_univ g)]
  refine congrArg₂ (· * ·) (by simp [piSplitEquiv]) ?_
  refine Finset.prod_bij (fun v hv ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩) fun v hv ↦ by
      simp [piSplitEquiv, (Finset.mem_erase.mp hv).1]

private lemma pmf_toMeasure_real_set {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (S : Set α) :
    p.toMeasure.real S = ∑ x : α, S.indicator (fun y ↦ (p y).toReal) x := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun x _ ↦ by
    by_cases hx : x ∈ S <;> simp [hx, p.apply_ne_top x]]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]

private lemma pi_pmf_toMeasure_split_indep {V' : Type*} [Fintype V']
    {α : V' → Type*} [∀ v, Finite (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] (p : ∀ v, PMF (α v)) (g : V') (F : Set (α g))
    (E : Set (∀ v : {v : V' // v ≠ g}, α v.1)) [Fintype {v : V' // v ≠ g}] :
    (PMF.pi p).toMeasure.real {ω | ω g ∈ F ∧ (fun v : {v : V' // v ≠ g} ↦ ω v.1) ∈ E} =
      (p g).toMeasure.real F *
        (PMF.pi (fun v : {v : V' // v ≠ g} ↦ p v.1)).toMeasure.real E := by
  classical
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite (α v)
  rw [pmf_toMeasure_real_set, pmf_toMeasure_real_set, pmf_toMeasure_real_set,
    ← (piSplitEquiv g).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : (piSplitEquiv g).symm (x, r) g = x := by simp [piSplitEquiv]
    have h2 : (fun v : {v : V' // v ≠ g} ↦ (piSplitEquiv g).symm (x, r) v.1) = r := by
      ext v; simp [piSplitEquiv, v.2]
    have hmem : (piSplitEquiv g).symm (x, r) ∈
        {ω | ω g ∈ F ∧ (fun v : {v : V' // v ≠ g} ↦ ω v.1) ∈ E} ↔ x ∈ F ∧ r ∈ E := by
      simp [h1, h2]
    have hprod : (PMF.pi p ((piSplitEquiv g).symm (x, r))).toReal =
        (p g x).toReal * (PMF.pi (fun v : {v : V' // v ≠ g} ↦ p v.1) r).toReal := by
      rw [pi_pmf_prod_split, ENNReal.toReal_mul]
    by_cases hx : x ∈ F
    · by_cases hr : r ∈ E
      · rw [Set.indicator_of_mem (hmem.mpr ⟨hx, hr⟩), Set.indicator_of_mem hx,
          Set.indicator_of_mem hr, hprod]
      · rw [Set.indicator_of_notMem (mt (fun h ↦ (hmem.mp h).2) hr),
          Set.indicator_of_notMem hr, mul_zero]
    · rw [Set.indicator_of_notMem (mt (fun h ↦ (hmem.mp h).1) hx),
        Set.indicator_of_notMem hx, zero_mul]

private lemma pi_pmf_toMeasure_coord_real {V' : Type*} [Fintype V']
    {α : V' → Type*} [∀ v, Finite (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] (p : ∀ v, PMF (α v)) (g : V') (F : Set (α g)) :
    (PMF.pi p).toMeasure.real {ω | ω g ∈ F} = (p g).toMeasure.real F := by
  let _ : Fintype {v : V' // v ≠ g} := Fintype.ofFinite _
  have h := pi_pmf_toMeasure_split_indep p g F Set.univ
  rw [probReal_univ, mul_one] at h; simpa [Set.mem_univ, and_true] using h

private lemma pi_pmf_toMeasure_indep_coord {V' : Type*} [Fintype V']
    {α : V' → Type*} [∀ v, Finite (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] (p : ∀ v, PMF (α v)) (g : V') (F : Set (α g))
    (E : Set (∀ v : {v : V' // v ≠ g}, α v.1)) :
    (PMF.pi p).toMeasure.real {ω | ω g ∈ F ∧ (fun v : {v : V' // v ≠ g} ↦ ω v.1) ∈ E} =
      (PMF.pi p).toMeasure.real {ω | ω g ∈ F} *
        (PMF.pi p).toMeasure.real {ω | (fun v : {v : V' // v ≠ g} ↦ ω v.1) ∈ E} := by
  let _ : Fintype {v : V' // v ≠ g} := Fintype.ofFinite _
  have h := pi_pmf_toMeasure_split_indep p g Set.univ E
  rw [probReal_univ, one_mul] at h
  have hrest : (PMF.pi p).toMeasure.real {ω | (fun v : {v : V' // v ≠ g} ↦ ω v.1) ∈ E} =
      (PMF.pi (fun v : {v : V' // v ≠ g} ↦ p v.1)).toMeasure.real E := by
    simpa [Set.mem_univ, true_and] using h
  rw [pi_pmf_toMeasure_split_indep, pi_pmf_toMeasure_coord_real, hrest]

private lemma bernoulliPairPMF_flip_prob (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (y z : Bool) :
    (bernoulliPairPMF a b ha0 ha1 hb0 hb1).toMeasure.real
      {xy : Bool × Bool | (if y then !xy.2 else xy.1) = z} =
      if y then (if z then 1 - b else b) else (if z then a else 1 - a) := by
  have htr : ∀ r₀ r₁ : Bool, (bernoulliPairPMF a b ha0 ha1 hb0 hb1 (r₀, r₁)).toReal =
      (if r₀ then a else 1 - a) * (if r₁ then b else 1 - b) := fun r₀ r₁ ↦ by
    rw [bernoulliPairPMF_apply, ENNReal.toReal_ofReal]
    cases r₀ <;> cases r₁ <;> exact mul_nonneg (by first | exact ha0 | exact sub_nonneg.mpr ha1)
      (by first | exact hb0 | exact sub_nonneg.mpr hb1)
  rw [pmf_toMeasure_real_set, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]; simp_rw [htr]
  cases y <;> cases z <;> simp <;> ring

private lemma pi_pmf_noisyGate_factor (C : DagCircuit V)
    (p : V → PMF (Bool × Bool)) {g : V} (hg : g ∉ C.inputs)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp_g : p g = bernoulliPairPMF a b ha0 ha1 hb0 hb1)
    (S : Set ({v : V // v ≠ g} → Bool × Bool)) (y z : Bool)
    (hS : ∀ ω, (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ S → preNoise C g ω = y) :
    (PMF.pi p).toMeasure.real
      ({ω | (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ S} ∩ wireVal C g ⁻¹' {z}) =
      (PMF.pi p).toMeasure.real {ω | (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ S} *
        (if y then (if z then 1 - b else b) else (if z then a else 1 - a)) := by
  have hset : {ω | (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ S} ∩ wireVal C g ⁻¹' {z} =
      {ω | ω g ∈ {xy : Bool × Bool | (if y then !xy.2 else xy.1) = z} ∧
        (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ S} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, wireVal_gate C hg]
    exact ⟨fun ⟨hmem, hz⟩ ↦ ⟨by rwa [hS ω hmem] at hz, hmem⟩,
      fun ⟨hz, hmem⟩ ↦ ⟨hmem, by rwa [hS ω hmem]⟩⟩
  rw [hset, pi_pmf_toMeasure_indep_coord, mul_comm, pi_pmf_toMeasure_coord_real, hp_g,
    bernoulliPairPMF_flip_prob]

section NoisyMeasureProps

variable (C : DagCircuit V)
  (x_in : C.inputs → Bool) (x₀ : C.inputs) (p₀ : ℝ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
  (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)

private lemma preNoise_eq_rest {g : V} (hg : g ∉ C.inputs) (ω : V → Bool × Bool) :
    preNoise C g ω =
      preNoise C g ((piSplitEquiv g).symm ((false, false), fun v ↦ ω v.1)) := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp C.acyclic
  exact C.gateFn_local g hg _ _ fun u hu ↦
    wireVal_eq_of_agree_ancestors C fun w hw ↦ by
      have hlt : σ w < σ g := lt_of_le_of_lt (sigma_le_of_reflTransGen C σ hσ hw) (hσ hu)
      simp [piSplitEquiv, show w ≠ g from fun h ↦ (h ▸ hlt).false]

private lemma noisyCircuitMeasure_noisyGate_factor {g : V} (hg : g ∉ C.inputs)
    (S : Set ({v : V // v ≠ g} → Bool × Bool)) (y z : Bool)
    (hS : ∀ ω, (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ S → preNoise C g ω = y) :
    (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1).real
      ({ω | (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ S} ∩ wireVal C g ⁻¹' {z}) =
      (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1).real
        {ω | (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ S} *
        (if y then (if z then 1 - b else b) else (if z then a else 1 - a)) := by
  rw [noisyCircuitMeasure_def, noisyCircuitPMF_def]
  exact pi_pmf_noisyGate_factor C _ hg a b ha0 ha1 hb0 hb1 (by simp [hg]) S y z hS

/-- At every gate `g ∉ C.inputs`, `preNoise g` and `wireVal g` under `noisyCircuitMeasure` form a
binary `(a, b)`-noisy channel. -/
theorem isBinaryNoisyChannel_noisyCircuit {g : V} (hg : g ∉ C.inputs) :
    IsBinaryNoisyChannel (preNoise C g) (wireVal C g)
      (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1) a b := by
  let preRest : ({v : V // v ≠ g} → Bool × Bool) → Bool := fun r ↦
    preNoise C g ((piSplitEquiv g).symm ((false, false), r))
  have hinter : ∀ y z : Bool,
      (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1).real
        (preNoise C g ⁻¹' {y} ∩ wireVal C g ⁻¹' {z}) =
        (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1).real
          (preNoise C g ⁻¹' {y}) *
          (if y then (if z then 1 - b else b) else (if z then a else 1 - a)) := fun y z ↦ by
    have hset : preNoise C g ⁻¹' {y} =
        {ω | (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ preRest ⁻¹' {y}} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [preNoise_eq_rest C hg ω]
    rw [hset]
    exact noisyCircuitMeasure_noisyGate_factor C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1 hg
      (preRest ⁻¹' {y}) y z fun ω hω ↦ by rw [preNoise_eq_rest C hg ω]; exact hω
  rw [isBinaryNoisyChannel_iff]
  exact ⟨by simpa [mul_comm] using hinter false true, by simpa [mul_comm] using hinter true false⟩

/-- At every gate `g ∉ C.inputs` and every `W'` containing no descendants of `g`,
`((wireVal ·)|_{W'}, wireVal x₀) - preNoise g - wireVal g` forms a Markov chain under
`noisyCircuitMeasure`. -/
theorem isMarkovChain_noisyCircuit {g : V} (hg : g ∉ C.inputs)
    (W' : Finset V) (hW' : ∀ w ∈ W', ¬ Relation.ReflTransGen C.graph.Adj g w) :
    IsMarkovChain (fun ω ↦ (fun w : W' ↦ wireVal C w.1 ω, wireVal C x₀.1 ω))
      (preNoise C g) (wireVal C g)
      (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1) := by
  let Q : (V → Bool × Bool) → (W' → Bool) × Bool :=
    fun ω ↦ (fun w : W' ↦ wireVal C w.1 ω, wireVal C x₀.1 ω)
  let QRest : ({v : V // v ≠ g} → Bool × Bool) → (W' → Bool) × Bool := fun r ↦
    Q ((piSplitEquiv g).symm ((false, false), r))
  let preRest : ({v : V // v ≠ g} → Bool × Bool) → Bool := fun r ↦
    preNoise C g ((piSplitEquiv g).symm ((false, false), r))
  have hQ_eq : ∀ ω, Q ω = QRest (fun v ↦ ω v.1) := fun ω ↦ by
    dsimp only [QRest, Q]; ext w
    · exact wireVal_eq_of_agree_ancestors C fun u hu ↦ by
        simp [piSplitEquiv, show u ≠ g from fun h ↦ hW' w.1 w.2 (h ▸ hu)]
    · rw [wireVal_input C x₀.2, wireVal_input C x₀.2]
      simp [piSplitEquiv, show x₀.1 ≠ g from fun h ↦ hg (h ▸ x₀.2)]
  rw [isMarkovChain_iff]; intro q y z
  have hpre : preNoise C g ⁻¹' {y} =
      {ω | (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ preRest ⁻¹' {y}} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [preNoise_eq_rest C hg ω]
  have hQp : Q ⁻¹' {q} ∩ preNoise C g ⁻¹' {y} =
      {ω | (fun v : {v : V // v ≠ g} ↦ ω v.1) ∈ QRest ⁻¹' {q} ∩ preRest ⁻¹' {y}} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, hQ_eq ω]
    rw [preNoise_eq_rest C hg ω]
  rw [← Set.inter_assoc, hQp, Set.inter_comm (wireVal C g ⁻¹' {z}), hpre,
    noisyCircuitMeasure_noisyGate_factor C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1 hg
      (QRest ⁻¹' {q} ∩ preRest ⁻¹' {y}) y z
      (fun ω hω ↦ by rw [preNoise_eq_rest C hg ω]; exact hω.2),
    noisyCircuitMeasure_noisyGate_factor C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1 hg
      (preRest ⁻¹' {y}) y z (fun ω hω ↦ by rw [preNoise_eq_rest C hg ω]; exact hω)]
  ring

private lemma pi_pmf_pure_coord_ae_eq (p : V → PMF (Bool × Bool)) {v : V} (hv : v ∈ C.inputs)
    (c : Bool) (hpv : p v = PMF.pure (c, false)) :
    ∀ᵐ ω ∂(PMF.pi p).toMeasure, wireVal C v ω = c := by
  rw [ae_iff]
  have hsub : {ω | wireVal C v ω ≠ c} ⊆
      {ω | ω v ∈ {xy : Bool × Bool | xy ≠ (c, false)}} := fun ω hω hEq ↦
    hω (by rw [wireVal_input C hv]; exact congrArg Prod.fst hEq)
  refine measure_mono_null hsub <| (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ?_
  rw [pi_pmf_toMeasure_coord_real, pmf_toMeasure_real_set]
  exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x ≠ (c, false) <;> simp [hx, hpv]

/-- Non-distinguished inputs `v ∈ C.inputs`, `v ≠ x₀.1`, are almost surely constant under
`noisyCircuitMeasure`. -/
theorem noisyCircuitMeasure_input_ae_eq {v : V} (hv : v ∈ C.inputs) (hne : v ≠ x₀.1) :
    ∀ᵐ ω ∂(noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1),
      wireVal C v ω = x_in ⟨v, hv⟩ :=
  pi_pmf_pure_coord_ae_eq C _ hv (x_in ⟨v, hv⟩) (by simp [hv, hne])

/-- Under `fixedCircuitMeasure`, every input `v ∈ C.inputs` equals `x_in ⟨v, hv⟩` almost surely.
-/
theorem fixedCircuitMeasure_input_ae_eq {v : V} (hv : v ∈ C.inputs) :
    ∀ᵐ ω ∂(fixedCircuitMeasure C x_in a b ha0 ha1 hb0 hb1),
      wireVal C v ω = x_in ⟨v, hv⟩ :=
  pi_pmf_pure_coord_ae_eq C _ hv (x_in ⟨v, hv⟩) (by simp [hv])

/-- When `p₀ = 1 / 2`, the distinguished input `wireVal C x₀.1` is uniformly distributed on `Bool`.
-/
theorem noisyCircuitMeasure_half_map_input :
    ∀ c : Bool,
      ((noisyCircuitMeasure C x_in x₀ (1 / 2) (by norm_num) (by norm_num)
        a b ha0 ha1 hb0 hb1).map (wireVal C x₀.1)) {c} = (Fintype.card Bool : ℝ≥0∞)⁻¹ := by
  intro c
  let P := noisyCircuitMeasure C x_in x₀ (1 / 2) (by norm_num) (by norm_num) a b ha0 ha1 hb0 hb1
  have hpre : (P.map (wireVal C x₀.1)) {c} =
      P {ω | ω x₀.1 ∈ {xy : Bool × Bool | xy.1 = c}} := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton c)]
    congr 1; ext ω; simp
  have hreal : P.real {ω | ω x₀.1 ∈ {xy : Bool × Bool | xy.1 = c}} = 1 / 2 := by
    have hbit : ∀ u v : Bool, (inputBitPMF (1 / 2) (by norm_num) (by norm_num) (u, v)).toReal =
        if v then 0 else (1 / 2 : ℝ) := fun u v ↦ by
      rw [inputBitPMF_apply]; cases u <;> cases v <;> norm_num
    dsimp only [P]
    rw [noisyCircuitMeasure_def, noisyCircuitPMF_def, pi_pmf_toMeasure_coord_real,
      pmf_toMeasure_real_set, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp only [x₀.2, ↓reduceDIte, ↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq]
    simp_rw [hbit]; cases c <;> norm_num
  have hval : P {ω | ω x₀.1 ∈ {xy : Bool × Bool | xy.1 = c}} = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    change ENNReal.ofReal (P.real {ω | ω x₀.1 ∈ {xy : Bool × Bool | xy.1 = c}}) = (2 : ℝ≥0∞)⁻¹
    rw [hreal, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hpre, hval, Fintype.card_bool, Nat.cast_two]

/-- Pointwise mixture identity: `noisyCircuitPMF` at `p₀ = 1 / 2` is the uniform average of the
two fixed-input PMFs at `Function.update x_in x₀ false` and `Function.update x_in x₀ true`. -/
theorem noisyCircuitMeasure_half_real_eq (E : Set (V → Bool × Bool)) :
    (noisyCircuitMeasure C x_in x₀ (1 / 2) (by norm_num) (by norm_num)
      a b ha0 ha1 hb0 hb1).real E =
      (1 / 2 : ℝ) * (fixedCircuitMeasure C (Function.update x_in x₀ false)
        a b ha0 ha1 hb0 hb1).real E +
      (1 / 2 : ℝ) * (fixedCircuitMeasure C (Function.update x_in x₀ true)
        a b ha0 ha1 hb0 hb1).real E := by
  classical
  let pmf := noisyCircuitPMF C x_in x₀ (1 / 2) (by norm_num) (by norm_num) a b ha0 ha1 hb0 hb1
  let pmf₀ := fixedCircuitPMF C (Function.update x_in x₀ false) a b ha0 ha1 hb0 hb1
  let pmf₁ := fixedCircuitPMF C (Function.update x_in x₀ true) a b ha0 ha1 hb0 hb1
  have hpt : ∀ ω : V → Bool × Bool, (pmf ω).toReal =
      (1 / 2 : ℝ) * (pmf₀ ω).toReal + (1 / 2 : ℝ) * (pmf₁ ω).toReal := fun ω ↦ by
    dsimp only [pmf, pmf₀, pmf₁]
    rw [noisyCircuitPMF_apply, fixedCircuitPMF_apply, fixedCircuitPMF_apply]
    have hx0 : ∀ (p : V → PMF (Bool × Bool)), (∏ v : V, p v (ω v)).toReal =
        (p x₀.1 (ω x₀.1)).toReal * ∏ v ∈ Finset.univ.erase x₀.1, (p v (ω v)).toReal := fun p ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ p v (ω v)) (Finset.mem_univ x₀.1),
        ENNReal.toReal_mul, ENNReal.toReal_prod]
    rw [hx0 _, hx0 _, hx0 _]
    have hrest : ∀ c : Bool,
        (∏ v ∈ Finset.univ.erase x₀.1, ((if hv : v ∈ C.inputs then
            if v = x₀.1 then inputBitPMF (1 / 2) (by norm_num) (by norm_num)
            else PMF.pure (x_in ⟨v, hv⟩, false)
          else bernoulliPairPMF a b ha0 ha1 hb0 hb1) (ω v)).toReal) =
        ∏ v ∈ Finset.univ.erase x₀.1,
          ((if hv : v ∈ C.inputs then PMF.pure (Function.update x_in x₀ c ⟨v, hv⟩, false)
          else bernoulliPairPMF a b ha0 ha1 hb0 hb1) (ω v)).toReal := fun c ↦
      Finset.prod_congr rfl fun v hv ↦ by
        have hne : v ≠ x₀.1 := (Finset.mem_erase.mp hv).1
        by_cases hvin : v ∈ C.inputs
        · simp [hvin, hne, Function.update_of_ne (show (⟨v, hvin⟩ : C.inputs) ≠ x₀ from
            fun h ↦ hne (congrArg Subtype.val h))]
        · simp [hvin]
    rw [← hrest false, ← hrest true]
    have htop : (inputBitPMF (1 / 2) (by norm_num) (by norm_num) (ω x₀.1)).toReal =
        (1 / 2 : ℝ) * ((PMF.pure (false, false)) (ω x₀.1)).toReal +
        (1 / 2 : ℝ) * ((PMF.pure (true, false)) (ω x₀.1)).toReal := by
      rcases ω x₀.1 with ⟨u, v⟩; rw [inputBitPMF_apply]; cases u <;> cases v <;> norm_num
    simp only [x₀.2, ↓reduceIte, ↓reduceDIte, Function.update_self]; rw [htop]; ring
  rw [noisyCircuitMeasure_def, fixedCircuitMeasure_def, fixedCircuitMeasure_def]
  change pmf.toMeasure.real E = (1 / 2 : ℝ) * pmf₀.toMeasure.real E +
    (1 / 2 : ℝ) * pmf₁.toMeasure.real E
  rw [pmf_toMeasure_real_set, pmf_toMeasure_real_set, pmf_toMeasure_real_set,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ E <;> simp [hω, hpt ω]

end NoisyMeasureProps

section ReliableDef

variable (C : DagCircuit V) (out : V) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
  (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (f : (C.inputs → Bool) → Bool) (δ : ℝ)

/-- Predicate asserting that circuit `C` with `(a, b)`-noisy gates computes `f` at output vertex
`out` with error probability at most `δ` on every fixed input `x_in : C.inputs → Bool`. -/
def ComputesDeltaReliably : Prop :=
  ∀ x_in : C.inputs → Bool,
    (fixedCircuitMeasure C x_in a b ha0 ha1 hb0 hb1).real {ω | wireVal C out ω ≠ f x_in} ≤ δ

/-- Definitional unfolding of `ComputesDeltaReliably`. -/
lemma computesDeltaReliably_def :
    ComputesDeltaReliably C out a b ha0 ha1 hb0 hb1 f δ =
      (∀ x_in : C.inputs → Bool,
        (fixedCircuitMeasure C x_in a b ha0 ha1 hb0 hb1).real
          {ω | wireVal C out ω ≠ f x_in} ≤ δ) := by rfl

end ReliableDef

/-- Characterization of `ComputesDeltaReliably`. -/
@[simp] theorem computesDeltaReliably_iff {C : DagCircuit V} {out : V}
    {a b : ℝ} {ha0 : 0 ≤ a} {ha1 : a ≤ 1} {hb0 : 0 ≤ b} {hb1 : b ≤ 1}
    {f : (C.inputs → Bool) → Bool} {δ : ℝ} :
    ComputesDeltaReliably C out a b ha0 ha1 hb0 hb1 f δ ↔
      ∀ x_in : C.inputs → Bool,
        (fixedCircuitMeasure C x_in a b ha0 ha1 hb0 hb1).real
          {ω | wireVal C out ω ≠ f x_in} ≤ δ := by rfl

end NoisyCircuitExecution

/-! ### Graph strong data-processing inequality -/

section GraphSDPI

private lemma mutualInfoRVBase2_congr_ae_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {U : Ω → α} {V₁ V₂ : Ω → β}
    {P : Measure Ω} (hae : V₁ =ᵐ[P] V₂) :
    mutualInfoRVBase2 U V₁ P = mutualInfoRVBase2 U V₂ P := by
  rw [mutualInfoRVBase2_def, mutualInfoRVBase2_def, mutualInfoRV_def, mutualInfoRV_def,
    Measure.map_congr (hae.mono fun ω hω ↦ show (U ω, V₁ ω) = (U ω, V₂ ω) from Prod.ext rfl hω)]

private lemma mutualInfoRVBase2_eq_of_ae_equiv {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [Finite γ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V₁ : Ω → β} {V₂ : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV₁ : AEMeasurable V₁ P) (hV₂ : AEMeasurable V₂ P)
    {f : β → γ} {g : γ → β} (hf : Measurable f) (hg : Measurable g)
    (h1 : V₂ =ᵐ[P] f ∘ V₁) (h2 : V₁ =ᵐ[P] g ∘ V₂) :
    mutualInfoRVBase2 U V₁ P = mutualInfoRVBase2 U V₂ P :=
  le_antisymm
    (by rw [mutualInfoRVBase2_congr_ae_right h2]
        exact data_processing_inequality_bits (isMarkovChain_comp U V₂ g P) hU hV₂
          (hg.comp_aemeasurable hV₂))
    (by rw [mutualInfoRVBase2_congr_ae_right h1]
        exact data_processing_inequality_bits (isMarkovChain_comp U V₁ f P) hU hV₁
          (hf.comp_aemeasurable hV₁))

private lemma mutualInfoRVBase2_bool_le_one {Ω β : Type*} [MeasurableSpace Ω]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (X : Ω → Bool) (Y : Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : Measurable X) (hY : Measurable Y) : mutualInfoRVBase2 X Y P ≤ 1 := by
  let _ := Fintype.ofFinite β
  have hsum : (P.map X).real {false} + (P.map X).real {true} = 1 := by
    have hm := measureReal_inter_add_sdiff (μ := P) (s := Set.univ)
      (hX (measurableSet_singleton false))
    rw [Set.univ_inter, show Set.univ \ X ⁻¹' {false} = X ⁻¹' {true} from by
      ext ω; cases h : X ω <;> simp [h], probReal_univ] at hm
    simpa [Measure.real, Measure.map_apply hX (measurableSet_singleton false),
      Measure.map_apply hX (measurableSet_singleton true)] using hm
  have hH : shannonEntropyRVTwo X P ≤ 1 := by
    rw [shannonEntropyRVTwo_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
      Fintype.sum_bool, show (P.map X).real {true} = 1 - (P.map X).real {false} by linarith,
      add_comm, ← realBinaryEntropy_def, ← realBinaryEntropyBits_def]
    exact realBinaryEntropyBits_le_one _
  rw [mutualInfoRVBase2_eq_sub_condEntropyRVTwo hX.aemeasurable hY.aemeasurable]
  linarith [condEntropyRVTwo_nonneg X Y P]

/-- **Graph strong data-processing inequality**:
for any probability space `(Ω, P)` supporting a circuit `C`, distinguished input `x₀` carrying
binary random variable `wireVal x₀.1`, almost-surely constant non-`x₀` inputs, local gate
evaluation, `(a, b)`-noisy channels at all gates, and the gatewise Markov condition for
non-descendant wire sets, the mutual information between `wireVal x₀.1` and any wire subset `W` is
bounded by `C.pathWeightSum (sdpiContraction a b) x₀.1 W`. -/
theorem graph_sdpi {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (C : DagCircuit V) (P : Measure Ω) [IsProbabilityMeasure P]
    (preNoise wireVal : V → Ω → Bool)
    (hpre : ∀ v, Measurable (preNoise v)) (hwire : ∀ v, Measurable (wireVal v)) (x₀ : C.inputs)
    (hconst : ∀ v ∈ C.inputs, v ≠ x₀.1 → ∃ c : Bool, ∀ᵐ ω ∂P, wireVal v ω = c)
    (hlocal : ∀ g ∉ C.inputs, ∀ ω, preNoise g ω = C.gateFn g (fun u ↦ wireVal u ω))
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hch : ∀ g ∉ C.inputs, IsBinaryNoisyChannel (preNoise g) (wireVal g) P a b)
    (hmk : ∀ g ∉ C.inputs, ∀ W' : Finset V,
      (∀ w ∈ W', ¬ Relation.ReflTransGen C.graph.Adj g w) →
      IsMarkovChain (fun ω ↦ (fun w : W' ↦ wireVal w.1 ω, wireVal x₀.1 ω))
        (preNoise g) (wireVal g) P)
    (W : Finset V) :
    mutualInfoRVBase2 (wireVal x₀.1) (fun ω (w : W) ↦ wireVal w.1 ω) P ≤
      C.pathWeightSum (sdpiContraction a b) x₀.1 W := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp C.acyclic
  let X : Ω → Bool := wireVal x₀.1
  have hX : Measurable X := hwire x₀.1
  have hc0 : 0 ≤ sdpiContraction a b := sdpiContraction_nonneg ha0 ha1 hb0 hb1
  have hc1 : sdpiContraction a b ≤ 1 := sdpiContraction_le_one a b
  have hmeas_set : ∀ S : Finset V, Measurable (fun ω (w : S) ↦ wireVal w.1 ω) := fun S ↦
    measurable_pi_iff.mpr fun w ↦ hwire w.1
  have hconst_finset : ∀ S : Finset V, (∀ w ∈ S, w ∈ C.inputs ∧ w ≠ x₀.1) →
      ∃ c : S → Bool, ∀ᵐ ω ∂P, (fun w : S ↦ wireVal w.1 ω) = c := fun S hS ↦ by
    choose c hc using fun w (hw : w ∈ S) ↦ hconst w (hS w hw).1 (hS w hw).2
    exact ⟨fun w ↦ c w.1 w.2, (ae_all_iff.mpr fun w : S ↦ hc w.1 w.2).mono fun _ hω ↦ funext hω⟩
  have hind : ∀ n : ℕ, ∀ W : Finset V, (∀ w ∈ W, w ∉ C.inputs → (σ w).1 < n) →
      mutualInfoRVBase2 X (fun ω (w : W) ↦ wireVal w.1 ω) P ≤
        C.pathWeightSum (sdpiContraction a b) x₀.1 W := by
    intro n; induction n with
    | zero =>
      intro W hW
      by_cases hx0W : x₀.1 ∈ W
      · exact (mutualInfoRVBase2_bool_le_one X _ P hX (hmeas_set W)).trans
          (C.one_le_pathWeightSum_of_mem hc0 hx0W)
      · obtain ⟨c, hc⟩ := hconst_finset W fun w hw ↦
          ⟨by by_contra hnot; exact absurd (hW w hw hnot) (Nat.not_lt_zero _),
           fun h ↦ hx0W (h ▸ hw)⟩
        rw [mutualInfoRVBase2_congr_ae_right hc,
          mutualInfoRVBase2_const_right c hX.aemeasurable]
        exact C.pathWeightSum_nonneg hc0 x₀.1 W
    | succ n ih =>
      intro W hW
      by_cases hx0W : x₀.1 ∈ W
      · exact (mutualInfoRVBase2_bool_le_one X _ P hX (hmeas_set W)).trans
          (C.one_le_pathWeightSum_of_mem hc0 hx0W)
      by_cases hex : ∃ g ∈ W, g ∉ C.inputs ∧ (σ g).1 = n
      · obtain ⟨g, hgW, hg_gate, hσg⟩ := hex
        let W' := W.erase g; let W'' := W'.filter (· ∉ C.inputs)
        have hW''_lt : ∀ w ∈ W'', σ w < σ g := fun w hw ↦ by
          have hw' := Finset.mem_filter.mp hw
          have hlt := hW w (Finset.mem_erase.mp hw'.1).2 hw'.2
          have hne : (σ w).1 ≠ n := fun heq ↦
            (Finset.mem_erase.mp hw'.1).1 (σ.injective (Fin.ext (heq.trans hσg.symm)))
          exact Fin.lt_def.mpr (by omega)
        have hW''_n : ∀ w ∈ W'', w ∉ C.inputs → (σ w).1 < n := fun w hw _ ↦ by
          have hlt := hW''_lt w hw; change (σ w).1 < (σ g).1 at hlt; omega
        obtain ⟨c_const, hc_const⟩ := hconst_finset (W'.filter (· ∈ C.inputs)) fun w hw ↦
          ⟨(Finset.mem_filter.mp hw).2,
           fun h ↦ hx0W (h ▸ (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2)⟩
        let toPair : (W → Bool) → (W'' → Bool) × Bool := fun f ↦
          (fun w ↦ f ⟨w.1, Finset.mem_of_mem_erase (Finset.mem_filter.mp w.2).1⟩, f ⟨g, hgW⟩)
        let fromPair : (W'' → Bool) × Bool → (W → Bool) := fun ⟨f'', yg⟩ w ↦
          if hwg : w.1 = g then yg else if hw'' : w.1 ∈ W'' then f'' ⟨w.1, hw''⟩
          else c_const ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwg, w.2⟩,
            by by_contra hnot; exact hw'' (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hwg, w.2⟩, hnot⟩)⟩⟩
        have hpair_ae : (fun ω (w : W) ↦ wireVal w.1 ω) =ᵐ[P]
            fromPair ∘ (fun ω ↦ (fun w : W'' ↦ wireVal w.1 ω, wireVal g ω)) := by
          filter_upwards [hc_const] with ω hω
          ext w; dsimp only [Function.comp_apply, fromPair]
          split_ifs with hwg hw''
          · rw [hwg]
          · rfl
          · exact congrFun hω ⟨w.1, _⟩
        have hMI_W := mutualInfoRVBase2_eq_of_ae_equiv hX.aemeasurable (hmeas_set W).aemeasurable
          ((hmeas_set W'').prodMk (hwire g)).aemeasurable (f := toPair) (g := fromPair)
          Measurable.of_discrete Measurable.of_discrete
          (Filter.Eventually.of_forall fun _ ↦ rfl) hpair_ae
        let Q : Ω → (W'' → Bool) := fun ω w ↦ wireVal w.1 ω
        let Y_in : Finset V := Finset.univ.filter fun u ↦ C.graph.Adj u g
        let Y_rv : Ω → (Y_in → Bool) := fun ω u ↦ wireVal u.1 ω
        let gateEval : (Y_in → Bool) → Bool := fun y ↦
          C.gateFn g fun u ↦ if hu : u ∈ Y_in then y ⟨u, hu⟩ else false
        have hpre_comp : preNoise g = gateEval ∘ Y_rv := by
          ext ω; rw [Function.comp_apply, hlocal g hg_gate ω]
          refine C.gateFn_local g hg_gate _ _ fun u hu ↦ by
            simp [Y_rv, show u ∈ Y_in from Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩]
        have hW''_ndesc : ∀ w ∈ W'', ¬ Relation.ReflTransGen C.graph.Adj g w :=
          fun w hw hgw ↦ (lt_of_le_of_lt (sigma_le_of_reflTransGen C σ hσ hgw) (hW''_lt w hw)).false
        have hgate := conditioned_gate_sdpi_mul X (preNoise g) (wireVal g) Q P hX (hpre g)
          (hwire g) (hmeas_set W'') ha0 ha1 hb0 hb1 (hmk g hg_gate W'' hW''_ndesc) (hch g hg_gate)
        have hdpi : condMutualInfoRVBase2 X (preNoise g) Q P ≤
            condMutualInfoRVBase2 X Y_rv Q P := by
          rw [hpre_comp]
          exact condMutualInfoRVBase2_comp_le hX.aemeasurable (hmeas_set Y_in).aemeasurable
            (hmeas_set W'').aemeasurable Measurable.of_discrete
        have hchain := mutualInfoRVBase2_prod_eq_add (P := P) hX.aemeasurable
          (hmeas_set W'').aemeasurable (hwire g).aemeasurable
        have hchain_Y := mutualInfoRVBase2_prod_eq_add (P := P) (W := Y_rv) hX.aemeasurable
          (hmeas_set W'').aemeasurable (hmeas_set Y_in).aemeasurable
        let toU : (W'' → Bool) × (Y_in → Bool) → (↥(W'' ∪ Y_in) → Bool) := fun ⟨f₁, f₂⟩ z ↦
          if hz : z.1 ∈ W'' then f₁ ⟨z.1, hz⟩
          else f₂ ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
        let fromU : (↥(W'' ∪ Y_in) → Bool) → (W'' → Bool) × (Y_in → Bool) := fun f ↦
          (fun w ↦ f ⟨w.1, Finset.mem_union_left Y_in w.2⟩,
           fun u ↦ f ⟨u.1, Finset.mem_union_right W'' u.2⟩)
        have hMI_U := mutualInfoRVBase2_eq_of_ae_equiv (P := P) hX.aemeasurable
          ((hmeas_set W'').prodMk (hmeas_set Y_in)).aemeasurable
          (hmeas_set (W'' ∪ Y_in)).aemeasurable (f := toU) (g := fromU)
          Measurable.of_discrete Measurable.of_discrete
          (Filter.Eventually.of_forall fun ω ↦ by
            ext z; dsimp only [Function.comp_apply, toU]; split_ifs <;> rfl)
          (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hIH1 := ih W'' hW''_n
        have hIH2 := ih (W'' ∪ Y_in) fun z hz hzin ↦ by
          rcases Finset.mem_union.mp hz with hz'' | hzY
          · exact hW''_n z hz'' hzin
          · have hlt := hσ (Finset.mem_filter.mp hzY).2; change (σ z).1 < (σ g).1 at hlt; omega
        have hcmi : condMutualInfoRVBase2 X (wireVal g) Q P ≤ sdpiContraction a b *
            (mutualInfoRVBase2 X (fun ω (z : ↥(W'' ∪ Y_in)) ↦ wireVal z.1 ω) P -
              mutualInfoRVBase2 X Q P) :=
          hgate.trans (mul_le_mul_of_nonneg_left (hdpi.trans (by linarith [hchain_Y, hMI_U])) hc0)
        have hdecomp : sdpiContraction a b * C.pathWeightSum (sdpiContraction a b) x₀.1 Y_in =
            C.pathWeightSum (sdpiContraction a b) x₀.1 {g} := by
          rw [C.pathWeightSum_singleton_decomp (sdpiContraction a b)
            (fun h : x₀.1 = g ↦ hg_gate (h ▸ x₀.2))]
          congr 1; rw [DagCircuit.pathWeightSum_apply]
          exact Finset.sum_congr rfl fun w _ ↦ by simp [DagCircuit.pathWeightSum_apply]
        have hsplitW : C.pathWeightSum (sdpiContraction a b) x₀.1 W =
            C.pathWeightSum (sdpiContraction a b) x₀.1 W' +
              C.pathWeightSum (sdpiContraction a b) x₀.1 {g} := by
          rw [← Finset.insert_erase hgW]
          simp only [DagCircuit.pathWeightSum_apply, Finset.sum_singleton]
          rw [Finset.sum_insert (Finset.notMem_erase g W), add_comm]
        have hWsub := C.pathWeightSum_mono hc0 x₀.1 (Finset.filter_subset (· ∉ C.inputs) W')
        have hWun := C.pathWeightSum_union_le hc0 x₀.1 W'' Y_in
        have h1 := mul_le_mul_of_nonneg_left hIH1 (sub_nonneg.mpr hc1)
        have h2 := mul_le_mul_of_nonneg_left (hIH2.trans hWun) hc0
        linarith [hMI_W, hchain, hcmi, hdecomp, hsplitW, hWsub, h1, h2]
      · push Not at hex
        exact ih W fun w hw hw_gate ↦
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (hW w hw hw_gate)) (hex w hw hw_gate)
  exact hind (Fintype.card V) W fun w _ _ ↦ (σ w).isLt

/-- **Graph strong data-processing inequality** instantiated on
`noisyCircuitMeasure`. -/
theorem graph_sdpi_noisyCircuit {V : Type*} [Fintype V] [DecidableEq V]
    (C : DagCircuit V)
    (x_in : C.inputs → Bool) (x₀ : C.inputs) (p₀ : ℝ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (W : Finset V) :
    mutualInfoRVBase2 (wireVal C x₀.1) (fun ω (w : W) ↦ wireVal C w.1 ω)
      (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1) ≤
      C.pathWeightSum (sdpiContraction a b) x₀.1 W :=
  graph_sdpi C (noisyCircuitMeasure C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1)
    (preNoise C) (wireVal C)
    (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete) x₀
    (fun v hv hne ↦ ⟨x_in ⟨v, hv⟩,
      noisyCircuitMeasure_input_ae_eq C x_in x₀ p₀ hp₀0 hp₀1 a b ha0 ha1 hb0 hb1 hv hne⟩)
    (fun g _ ω ↦ preNoise_apply C g ω) ha0 ha1 hb0 hb1
    (fun _ hg ↦ isBinaryNoisyChannel_noisyCircuit C x_in x₀ p₀ hp₀0 hp₀1
      a b ha0 ha1 hb0 hb1 hg)
    (fun _ hg W' hW' ↦ isMarkovChain_noisyCircuit C x_in x₀ p₀ hp₀0 hp₀1
      a b ha0 ha1 hb0 hb1 hg W' hW')
    W

end GraphSDPI

/-! ### Tree path sum lemma -/

section TreePathSum

/-- **Tree path sum bound**: if every gate has fan-in at most `k ≥ 1`,
`out` has depth at most `d`, and `r ≥ 1 / k`, then the sum of `r ^ |P|` over all paths `P` from
inputs of `C` to `out` is at most `(r * k) ^ d`. -/
theorem tree_path_weight_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (C : DagCircuit V) {out : V} {d k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : 1 / (k : ℝ) ≤ r) (hfan : C.HasFanInLe k) (hdep : C.HasDepthLe out d) :
    ∑ u ∈ C.inputs, C.pathWeightSum r u {out} ≤ (r * (k : ℝ)) ^ d := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : 0 < r := lt_of_lt_of_le (div_pos one_pos hkpos) hr
  have hrk1 : 1 ≤ r * (k : ℝ) := (div_le_iff₀ hkpos).mp hr
  induction d generalizing out with
  | zero =>
    rw [pow_zero]
    have hterm : ∀ u ∈ C.inputs, C.pathWeightSum r u {out} = if u = out then 1 else 0 :=
      fun u hu ↦ by
        split_ifs with huv
        · subst huv; exact C.pathWeightSum_singleton_self r u
        · rw [DagCircuit.pathWeightSum_apply, Finset.sum_singleton]
          exact Finset.sum_eq_zero fun p _ ↦ absurd
            (@Quiver.Path.eq_of_length_zero V ⟨C.graph.AdjHom⟩ u out p
              (Nat.eq_zero_of_le_zero (hdep u hu p))) huv
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs <;> norm_num
  | succ d ih =>
    by_cases hout : out ∈ C.inputs
    · have hterm : ∀ u ∈ C.inputs, C.pathWeightSum r u {out} = if u = out then 1 else 0 :=
        fun u _ ↦ by
          split_ifs with huv
          · subst huv; exact C.pathWeightSum_singleton_self r u
          · exact C.pathWeightSum_singleton_of_isSource_ne r hout huv
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd hout h]
      exact one_le_pow₀ hrk1
    · have hdecomp : ∀ u ∈ C.inputs, C.pathWeightSum r u {out} =
          r * ∑ w ∈ {w : V | C.graph.Adj w out}, C.pathWeightSum r u {w} :=
        fun u hu ↦ C.pathWeightSum_singleton_decomp r fun h : u = out ↦ hout (h ▸ hu)
      rw [Finset.sum_congr rfl hdecomp, ← Finset.mul_sum, Finset.sum_comm]
      let inN : Finset V := Finset.univ.filter fun w ↦ C.graph.Adj w out
      have hcard : inN.card ≤ k := C.graph.inDegree_eq_card_filter out ▸ hfan out hout
      calc r * ∑ w ∈ inN, ∑ u ∈ C.inputs, C.pathWeightSum r u {w}
          ≤ r * ∑ _ ∈ inN, (r * (k : ℝ)) ^ d :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun w hw ↦ ih (hdep.pred (Finset.mem_filter.mp hw).2)) hrpos.le
        _ = r * ((inN.card : ℝ) * (r * (k : ℝ)) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ r * ((k : ℝ) * (r * (k : ℝ)) ^ d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
              (pow_nonneg (by positivity) _)) hrpos.le
        _ = (r * (k : ℝ)) ^ (d + 1) := by rw [pow_succ']; ring

end TreePathSum

/-! ### Minimum circuit depth, maximum noise bounds, and erratum counterexample -/

section DepthBoundsAndCounterexample

/-- A Boolean function `f : (α → Bool) → Bool` depends on coordinate `i : α` if flipping `i`
changes the output of `f` on at least one assignment. -/
def DependsOn {α : Type*} (f : (α → Bool) → Bool) (i : α) : Prop := by
  classical exact ∃ x : α → Bool, f x ≠ f (Function.update x i (!x i))

/-- Definitional unfolding of `DependsOn`. -/
lemma dependsOn_def {α : Type*} [DecidableEq α] (f : (α → Bool) → Bool) (i : α) :
    DependsOn f i = ∃ x : α → Bool, f x ≠ f (Function.update x i (!x i)) := by
  classical dsimp [DependsOn]; congr!

/-- Characterization of `DependsOn`. -/
@[simp] theorem dependsOn_iff {α : Type*} [DecidableEq α] {f : (α → Bool) → Bool} {i : α} :
    DependsOn f i ↔ ∃ x : α → Bool, f x ≠ f (Function.update x i (!x i)) := by rw [dependsOn_def]

/-- `DependsOnSet f S` holds if `f` depends on every coordinate `i ∈ S`. -/
def DependsOnSet {α : Type*} (f : (α → Bool) → Bool) (S : Finset α) : Prop :=
  ∀ i ∈ S, DependsOn f i

/-- Definitional unfolding of `DependsOnSet`. -/
lemma dependsOnSet_def {α : Type*} (f : (α → Bool) → Bool) (S : Finset α) :
    DependsOnSet f S = ∀ i ∈ S, DependsOn f i := by rfl

/-- Characterization of `DependsOnSet`. -/
@[simp] theorem dependsOnSet_iff {α : Type*} {f : (α → Bool) → Bool} {S : Finset α} :
    DependsOnSet f S ↔ ∀ i ∈ S, DependsOn f i := by rfl

private lemma sum_pathWeightSum_ge_of_computesDeltaReliably
    {V : Type*} [Fintype V] [DecidableEq V]
    (C : DagCircuit V) (out : V) (S : Finset C.inputs)
    (f : (C.inputs → Bool) → Bool) (hdep : DependsOnSet f S)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hrel : ComputesDeltaReliably C out a b ha0 ha1 hb0 hb1 f δ) :
    (S.card : ℝ) * (1 - realBinaryEntropyBits δ) ≤
      ∑ u ∈ C.inputs, C.pathWeightSum (sdpiContraction a b) u {out} := by
  classical
  have hsingle : ∀ i₀ ∈ S,
      1 - realBinaryEntropyBits δ ≤ C.pathWeightSum (sdpiContraction a b) i₀.1 {out} := by
    intro i₀ hi₀
    obtain ⟨x_in, hx_in⟩ := dependsOn_iff.mp (hdep i₀ hi₀)
    let fi : Bool → Bool := fun t ↦ f (Function.update x_in i₀ t)
    have hfi_ne : fi false ≠ fi true := by
      cases hx0 : x_in i₀
      · have h0 : fi false = f x_in := by dsimp [fi]; rw [← hx0, Function.update_eq_self]
        have h1 : fi true = f (Function.update x_in i₀ (!x_in i₀)) := by simp [fi, hx0]
        rw [h0, h1]; exact hx_in
      · have h1 : fi true = f x_in := by dsimp [fi]; rw [← hx0, Function.update_eq_self]
        have h0 : fi false = f (Function.update x_in i₀ (!x_in i₀)) := by simp [fi, hx0]
        rw [h0, h1]; exact hx_in.symm
    let gHat : Bool → Bool := fun z ↦ if z = fi true then true else false
    have hgHat_inv : ∀ t : Bool, gHat (fi t) = t := fun t ↦ by cases t <;> simp [gHat, hfi_ne]
    let P := noisyCircuitMeasure C x_in i₀ (1 / 2) (by norm_num) (by norm_num) a b ha0 ha1 hb0 hb1
    let X : (V → Bool × Bool) → Bool := wireVal C i₀.1
    let Z : (V → Bool × Bool) → Bool := wireVal C out
    have herr_fix : ∀ b₀ : Bool,
        (fixedCircuitMeasure C (Function.update x_in i₀ b₀) a b ha0 ha1 hb0 hb1).real
          {ω | Z ω ≠ fi (X ω)} ≤ δ := fun b₀ ↦ by
      let Pb := fixedCircuitMeasure C (Function.update x_in i₀ b₀) a b ha0 ha1 hb0 hb1
      have hae : ∀ᵐ ω ∂Pb, X ω = b₀ := by
        simpa [X, Function.update_self] using
          fixedCircuitMeasure_input_ae_eq C (Function.update x_in i₀ b₀)
            a b ha0 ha1 hb0 hb1 i₀.2
      have hcongr : Pb.real {ω | Z ω ≠ fi (X ω)} = Pb.real {ω | Z ω ≠ fi b₀} :=
        measureReal_congr (ae_iff.mpr <| measure_mono_null (fun ω hω ↦ by
          intro hXeq; exact hω (by simp only [Set.mem_ofPred_eq, hXeq])) (ae_iff.mp hae))
      rw [hcongr]; exact hrel (Function.update x_in i₀ b₀)
    have herr_sub : {ω | gHat (Z ω) ≠ X ω} ⊆ {ω | Z ω ≠ fi (X ω)} :=
      fun ω hω heq ↦ hω (by rw [heq, hgHat_inv])
    have herr_P : P.real {ω | gHat (Z ω) ≠ X ω} ≤ δ := by
      refine (measureReal_mono herr_sub).trans ?_
      rw [noisyCircuitMeasure_half_real_eq]; linarith [herr_fix false, herr_fix true]
    have hfano := sub_realBinaryEntropyBits_le_mutualInfoRVBase2 (X := Bool) (Y := Bool)
      Fintype.card_bool Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (noisyCircuitMeasure_half_map_input C x_in i₀ a b ha0 ha1 hb0 hb1)
      Measurable.of_discrete herr_P hδ
    have hMI_eq : mutualInfoRVBase2 X Z P =
        mutualInfoRVBase2 X (fun ω (w : ({out} : Finset V)) ↦ wireVal C w.1 ω) P :=
      mutualInfoRVBase2_eq_of_ae_equiv Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        (f := fun z _ ↦ z) (g := fun f ↦ f ⟨out, Finset.mem_singleton_self out⟩)
        Measurable.of_discrete Measurable.of_discrete
        (Filter.Eventually.of_forall fun ω ↦ funext fun w ↦ by
          dsimp only [Function.comp_apply]; rw [Finset.mem_singleton.mp w.2])
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hfano.trans (hMI_eq.trans_le (graph_sdpi_noisyCircuit C x_in i₀ (1 / 2)
      (by norm_num) (by norm_num) a b ha0 ha1 hb0 hb1 {out}))
  have hsumS : (S.card : ℝ) * (1 - realBinaryEntropyBits δ) ≤
      ∑ i₀ ∈ S, C.pathWeightSum (sdpiContraction a b) i₀.1 {out} := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hsingle
  have hsub : S.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ C.inputs := fun u hu ↦ by
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_map.mp hu; exact i₀.2
  exact hsumS.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
    C.pathWeightSum_nonneg (sdpiContraction_nonneg ha0 ha1 hb0 hb1) u {out}).trans_eq'
      (Finset.sum_map _ _ _))

/-- **Circuit depth lower bound** (`\label{thm: depthbound}`, `c * k > 1` regime):
if `f` depends on `S` (`S.card ≥ 1`), `C` has fan-in at most `k ≥ 1` and depth at most `d`, and
`C` computes `f` `δ`-reliably (`0 ≤ δ ≤ 1 / 2`) with `sdpiContraction a b * k > 1`, then
`d ≥ Real.log (S.card * (1 - realBinaryEntropyBits δ)) / Real.log (sdpiContraction a b * k)`. -/
theorem circuit_depth_bound_gt {V : Type*} [Fintype V] [DecidableEq V]
    (C : DagCircuit V) (out : V) (S : Finset C.inputs) (hS : 1 ≤ S.card)
    (f : (C.inputs → Bool) → Bool) (hdep : DependsOnSet f S)
    {k d : ℕ} (hk : 1 ≤ k) (hfan : C.HasFanInLe k) (hdepC : C.HasDepthLe out d)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hrel : ComputesDeltaReliably C out a b ha0 ha1 hb0 hb1 f δ)
    (hck : 1 < sdpiContraction a b * (k : ℝ)) :
    Real.log ((S.card : ℝ) * (1 - realBinaryEntropyBits δ)) /
        Real.log (sdpiContraction a b * (k : ℝ)) ≤ (d : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (S.card : ℝ) * (1 - realBinaryEntropyBits δ) ≤ (sdpiContraction a b * (k : ℝ)) ^ d :=
    (sum_pathWeightSum_ge_of_computesDeltaReliably C out S f hdep ha0 ha1 hb0 hb1 hδ1 hrel).trans
      (tree_path_weight_sum_le C hk ((div_le_iff₀ hkpos).mpr hck.le) hfan hdepC)
  have hlog_ck_pos : 0 < Real.log (sdpiContraction a b * (k : ℝ)) := Real.log_pos hck
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt
  · rw [realBinaryEntropyBits_half]; simp
  · have hH_lt : realBinaryEntropyBits δ < 1 := by
      rw [← realBinaryEntropyBits_half]
      exact strictMonoOn_realBinaryEntropyBits ⟨hδ0, by linarith⟩ ⟨by norm_num, by norm_num⟩
        hδ_lt
    have hlog := Real.log_le_log (mul_pos (Nat.cast_pos.mpr (by omega)) (sub_pos.mpr hH_lt)) hpow
    rw [Real.log_pow] at hlog; exact (div_le_iff₀ hlog_ck_pos).mpr hlog

/-- **Maximum noise / reliability impossibility bound** (`\label{thm: depthbound}`, `c * k ≤ 1`
regime): under the same hypotheses when `sdpiContraction a b * k ≤ 1`,
`1 - realBinaryEntropyBits δ ≤ 1 / S.card`. -/
theorem circuit_depth_bound_le {V : Type*} [Fintype V] [DecidableEq V]
    (C : DagCircuit V) (out : V) (S : Finset C.inputs) (hS : 1 ≤ S.card)
    (f : (C.inputs → Bool) → Bool) (hdep : DependsOnSet f S)
    {k d : ℕ} (hk : 1 ≤ k) (hfan : C.HasFanInLe k) (hdepC : C.HasDepthLe out d)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {δ : ℝ} (hδ1 : δ ≤ 1 / 2)
    (hrel : ComputesDeltaReliably C out a b ha0 ha1 hb0 hb1 f δ)
    (hck : sdpiContraction a b * (k : ℝ) ≤ 1) :
    1 - realBinaryEntropyBits δ ≤ 1 / (S.card : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum :=
    sum_pathWeightSum_ge_of_computesDeltaReliably C out S f hdep ha0 ha1 hb0 hb1 hδ1 hrel
  have hmono : ∑ u ∈ C.inputs, C.pathWeightSum (sdpiContraction a b) u {out} ≤
      ∑ u ∈ C.inputs, C.pathWeightSum (1 / (k : ℝ)) u {out} :=
    Finset.sum_le_sum fun u _ ↦ by
      simp only [DagCircuit.pathWeightSum_apply, Finset.sum_singleton]
      exact Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (sdpiContraction_nonneg ha0 ha1 hb0 hb1)
        ((le_div_iff₀ hkpos).mpr hck) p.length
  have htree := tree_path_weight_sum_le C hk le_rfl hfan hdepC
  rw [one_div_mul_cancel hkpos.ne', one_pow] at htree
  exact (le_div_iff₀' (Nat.cast_pos.mpr (by omega))).mpr ((hsum.trans hmono).trans htree)

private lemma fixedCircuitMeasure_gate_err_eq {V : Type*} [Fintype V] [DecidableEq V]
    (C : DagCircuit V) (x_in : C.inputs → Bool) {g : V} (hg : g ∉ C.inputs)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (y z : Bool) :
    (fixedCircuitMeasure C x_in a b ha0 ha1 hb0 hb1).real
      {ω | ω g ∈ {xy : Bool × Bool | (if y then !xy.2 else xy.1) ≠ z}} =
      if y then (if z then b else 1 - b) else (if z then 1 - a else a) := by
  rw [fixedCircuitMeasure_def, fixedCircuitPMF_def, pi_pmf_toMeasure_coord_real]
  simp only [hg, ↓reduceDIte]
  have hEq : {xy : Bool × Bool | (if y then !xy.2 else xy.1) ≠ z} =
      {xy : Bool × Bool | (if y then !xy.2 else xy.1) = !z} := by
    ext xy; cases (if y then !xy.2 else xy.1) <;> cases z <;> simp
  rw [hEq, bernoulliPairPMF_flip_prob]; cases y <;> cases z <;> simp

/-- **Erratum counterexample** (necessity of `δ ≤ 1 / 2` in `\label{thm: depthbound}`):
there exists a 9-input `DagCircuit` (`S.card = 9`, `k = 1`, `d = 1`, `a = b = 1 / 2`, `δ = 3 / 4`)
computing the 9-input parity `(3/4)`-reliably with `sdpiContraction (1/2) (1/2) * 1 = 0 ≤ 1`,
while `1 / 9 < 1 - realBinaryEntropyBits (3 / 4)`. -/
theorem depthbound_missing_delta_half_counterexample :
    ∃ (C : DagCircuit (Fin 10)) (out : Fin 10) (S : Finset C.inputs)
      (f : (C.inputs → Bool) → Bool) (k d : ℕ) (a b δ : ℝ)
      (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1),
      1 / 2 < δ ∧ δ < 1 ∧
      S.card = 9 ∧ DependsOnSet f S ∧ 1 ≤ k ∧ C.HasFanInLe k ∧ C.HasDepthLe out d ∧
      ComputesDeltaReliably C out a b ha0 ha1 hb0 hb1 f δ ∧
      sdpiContraction a b * (k : ℝ) ≤ 1 ∧ 1 / (S.card : ℝ) < 1 - realBinaryEntropyBits δ := by
  classical
  let C : DagCircuit (Fin 10) :=
    { graph := ⟨fun u v ↦ u = 0 ∧ v = 9⟩
      acyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
        ⟨inferInstance, fun u v huv ↦ by rcases huv with ⟨rfl, rfl⟩; decide⟩
      inputs := Finset.univ.erase 9
      inputs_isSource := fun v hv u huv ↦ by
        rcases huv with ⟨rfl, rfl⟩; exact (Finset.mem_erase.mp hv).1 rfl
      gateFn := fun _ _ ↦ false, gateFn_local := fun _ _ _ _ _ ↦ rfl }
  let S : Finset C.inputs := Finset.univ
  let f : (C.inputs → Bool) → Bool :=
    fun x ↦ decide ((Finset.univ.filter fun i : C.inputs ↦ x i = true).card % 2 = 1)
  have hScard : S.card = 9 := by
    dsimp only [S, C]
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hdep : DependsOnSet f S := fun i _ ↦ dependsOn_iff.mpr ⟨fun _ ↦ false, by
    have hfil : (Finset.univ.filter fun j : C.inputs ↦
        Function.update (fun _ : C.inputs ↦ false) i true j = true) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    dsimp only [f]; rw [Bool.not_false, hfil, Finset.card_singleton]; decide⟩
  have hfan : C.HasFanInLe 1 := fun v hv ↦ by
    have hv9 : v = 9 := by
      by_contra hne; exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
    subst hv9
    rw [C.graph.inDegree_eq_card_filter 9, show (Finset.univ.filter fun u : Fin 10 ↦
      C.graph.Adj u 9) = {0} from by ext u; simp [C], Finset.card_singleton]
  have hdepC : C.HasDepthLe 9 1 := fun u _ p ↦ by
    cases p with
    | nil => simp
    | @cons w _ q e =>
      have hw0 : w = 0 := e.down.1; subst hw0
      cases q with | nil => simp | @cons _ _ _ e' => exact absurd e'.down.2 (by decide)
  have hrel : ComputesDeltaReliably C 9 (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) f (3 / 4) := fun x_in ↦ by
    have h9 : (9 : Fin 10) ∉ C.inputs := by simp [C]
    rw [show {ω | wireVal C 9 ω ≠ f x_in} =
        {ω | ω 9 ∈ {xy : Bool × Bool | (if false then !xy.2 else xy.1) ≠ f x_in}} from by
      ext ω; simp [wireVal_gate C h9, C], fixedCircuitMeasure_gate_err_eq C x_in h9]
    cases f x_in <;> norm_num
  have hck : sdpiContraction (1 / 2) (1 / 2) * ((1 : ℕ) : ℝ) ≤ 1 := by
    rw [sdpiContraction_symm (by norm_num) (by norm_num)]; norm_num
  have hgt : 1 / (S.card : ℝ) < 1 - realBinaryEntropyBits (3 / 4) := by
    rw [hScard]; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hineq : 3 * Real.log 2 < 2 * Real.log 3 := by
      have h := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2 by norm_num)
      rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    have hbin : realBinaryEntropyBits (3 / 4) = 2 - (3 / 4) * (Real.log 3 / Real.log 2) := by
      rw [realBinaryEntropyBits_def, realBinaryEntropy_def,
        Real.negMulLog, Real.negMulLog, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_div one_ne_zero (by norm_num),
        Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      field_simp [hlog2.ne']; ring
    rw [hbin]
    have hdiv : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 := (lt_div_iff₀ hlog2).mpr (by linarith)
    linarith
  exact ⟨C, 9, S, f, 1, 1, 1 / 2, 1 / 2, 3 / 4, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hScard, hdep, le_rfl, hfan, hdepC, hrel,
    hck, hgt⟩

/-- **Asymmetric noise threshold** (`L628–L631`): for `a, b ∈ [0, 1 / 2]` and `k ≥ 1`,
`1 < sdpiContraction a b * k` implies `a + b < 1 - 1 / k`. -/
theorem noise_threshold_asymmetric {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k)
    (hck : 1 < sdpiContraction a b * (k : ℝ)) : a + b < 1 - 1 / (k : ℝ) := by
  have h1 : 1 / (k : ℝ) < sdpiContraction a b :=
    (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr hck
  linarith [sdpiContraction_le_one_sub_add ha0 ha1 hb0 hb1]

/-- **Symmetric noise threshold** (`L632–L635`): for `a ∈ [0, 1 / 2]` and `k ≥ 1`,
`1 < sdpiContraction a a * k` implies `a < (1 - 1 / Real.sqrt k) / 2`. -/
theorem noise_threshold_symmetric {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) (hck : 1 < sdpiContraction a a * (k : ℝ)) :
    a < (1 - 1 / Real.sqrt (k : ℝ)) / 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sdpiContraction_symm ha0 (by linarith)] at hck
  have hsq : (1 / Real.sqrt (k : ℝ)) ^ 2 < (1 - 2 * a) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hkpos.le]; exact (div_lt_iff₀ hkpos).mpr hck
  have hlt : 1 / Real.sqrt (k : ℝ) < 1 - 2 * a := by
    nlinarith [div_nonneg zero_le_one (Real.sqrt_pos.mpr hkpos).le,
      show 0 ≤ 1 - 2 * a by linarith]
  linarith

/-- **Nontrivial joint witness** for `circuit_depth_bound_gt` on a 2-input noisy parity gate
(`n = 2`, `k = 2`, `d = 1`, `a = b = 1 / 10`, `δ = 1 / 10`) with strictly positive depth bound. -/
theorem exists_reliable_circuit_depth_bound_witness :
    ∃ (C : DagCircuit (Fin 3)) (out : Fin 3) (S : Finset C.inputs)
      (f : (C.inputs → Bool) → Bool) (k d : ℕ) (a b δ : ℝ)
      (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1),
      1 ≤ S.card ∧ DependsOnSet f S ∧ 1 ≤ k ∧ C.HasFanInLe k ∧ C.HasDepthLe out d ∧
      0 ≤ δ ∧ δ ≤ 1 / 2 ∧ ComputesDeltaReliably C out a b ha0 ha1 hb0 hb1 f δ ∧
      1 < sdpiContraction a b * (k : ℝ) ∧
      0 < Real.log ((S.card : ℝ) * (1 - realBinaryEntropyBits δ)) /
          Real.log (sdpiContraction a b * (k : ℝ)) ∧
      Real.log ((S.card : ℝ) * (1 - realBinaryEntropyBits δ)) /
          Real.log (sdpiContraction a b * (k : ℝ)) ≤ (d : ℝ) := by
  classical
  let C : DagCircuit (Fin 3) :=
    { graph := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩
      acyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
        ⟨inferInstance, fun u v huv ↦ by rcases huv with ⟨rfl | rfl, rfl⟩ <;> decide⟩
      inputs := {0, 1}
      inputs_isSource := fun v hv u huv ↦ by rcases huv with ⟨_, rfl⟩; exact absurd hv (by decide)
      gateFn := fun _ x ↦ bne (x 0) (x 1)
      gateFn_local := fun v hv x y hloc ↦ by
        have hv2 : v = 2 := by fin_cases v <;> simp_all
        subst hv2; rw [hloc 0 ⟨Or.inl rfl, rfl⟩, hloc 1 ⟨Or.inr rfl, rfl⟩] }
  let S : Finset C.inputs := Finset.univ
  have h0 : (0 : Fin 3) ∈ C.inputs := by simp [C]
  have h1 : (1 : Fin 3) ∈ C.inputs := by simp [C]
  let f : (C.inputs → Bool) → Bool := fun x ↦ bne (x ⟨0, h0⟩) (x ⟨1, h1⟩)
  have hScard : S.card = 2 := by
    dsimp only [S, C]; rw [Finset.card_univ, Fintype.card_coe, Finset.card_pair (by decide)]
  have hdep : DependsOnSet f S := fun i _ ↦ dependsOn_iff.mpr ⟨fun _ ↦ false, by
    have h01 : (⟨0, h0⟩ : C.inputs) ≠ ⟨1, h1⟩ :=
      fun h ↦ absurd (show (0 : Fin 3) = 1 from congrArg Subtype.val h) (by decide)
    fin_cases i <;> simp [f, h01, h01.symm]⟩
  have hfan : C.HasFanInLe 2 := fun v hv ↦ by
    have hv2 : v = 2 := by fin_cases v <;> simp_all [C]
    subst hv2
    rw [C.graph.inDegree_eq_card_filter 2, show (Finset.univ.filter fun u : Fin 3 ↦
      C.graph.Adj u 2) = {0, 1} from by ext u; fin_cases u <;> simp [C]]
    exact Finset.card_le_two
  have hdepC : C.HasDepthLe 2 1 := fun u _ p ↦ by
    cases p with
    | nil => simp
    | @cons w _ q e =>
      rcases e.down with ⟨rfl | rfl, _⟩ <;> cases q with
      | nil => simp | @cons _ _ _ e' => exact absurd e'.down.2 (by decide)
  have hrel : ComputesDeltaReliably C 2 (1 / 10) (1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) f (1 / 10) := fun x_in ↦ by
    let P := fixedCircuitMeasure C x_in (1 / 10) (1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (2 : Fin 3) ∉ C.inputs := by simp [C]
    have hae_wire : ∀ᵐ ω ∂P, (wireVal C 2 ω ≠ f x_in) =
        ((if f x_in then !(ω 2).2 else (ω 2).1) ≠ f x_in) := by
      filter_upwards [fixedCircuitMeasure_input_ae_eq C x_in (1 / 10) (1 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0,
        fixedCircuitMeasure_input_ae_eq C x_in (1 / 10) (1 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1] with ω hω0 hω1
      have hgate : C.gateFn 2 (fun u ↦ wireVal C u ω) =
          bne (wireVal C 0 ω) (wireVal C 1 ω) := rfl
      rw [wireVal_gate C h2, preNoise_apply, hgate, hω0, hω1]
    have hcongr : P.real {ω | wireVal C 2 ω ≠ f x_in} =
        P.real {ω | ω 2 ∈ {xy : Bool × Bool | (if f x_in then !xy.2 else xy.1) ≠ f x_in}} :=
      measureReal_congr (ae_iff.mpr <| measure_mono_null (fun ω hω ↦ by
        intro hEq; exact hω (by simpa [Set.mem_ofPred_eq] using hEq)) (ae_iff.mp hae_wire))
    rw [hcongr]; dsimp only [P]
    rw [fixedCircuitMeasure_gate_err_eq C x_in h2]; cases f x_in <;> norm_num
  have hck : 1 < sdpiContraction (1 / 10) (1 / 10) * ((2 : ℕ) : ℝ) := by
    rw [sdpiContraction_symm (by norm_num) (by norm_num)]; norm_num
  have hbound := circuit_depth_bound_gt C 2 S (by omega) f hdep (by norm_num) hfan hdepC
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrel hck
  have hpos_bound :
      0 < Real.log ((S.card : ℝ) * (1 - realBinaryEntropyBits (1 / 10))) /
        Real.log (sdpiContraction (1 / 10) (1 / 10) * ((2 : ℕ) : ℝ)) := by
    refine div_pos (Real.log_pos ?_) (Real.log_pos hck); rw [hScard]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_ineq : 10 * Real.log 10 < 5 * Real.log 2 + 9 * Real.log 9 := by
      have h := Real.log_lt_log (by positivity)
        (show (10 : ℝ) ^ 10 < (2 : ℝ) ^ 5 * (9 : ℝ) ^ 9 by norm_num)
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at h
    have hbin : realBinaryEntropyBits (1 / 10) < 1 / 2 := by
      rw [realBinaryEntropyBits_def, realBinaryEntropy_def,
        Real.negMulLog, Real.negMulLog, show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num,
        Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub,
        Real.log_div (by norm_num) (by norm_num), div_lt_iff₀ hlog2]
      linarith
    norm_num; linarith
  exact ⟨C, 2, S, f, 2, 1, 1 / 10, 1 / 10, 1 / 10, by norm_num, by norm_num,
    by norm_num, by norm_num, by omega, hdep, by omega, hfan, hdepC,
    by norm_num, by norm_num, hrel, hck, hpos_bound, hbound⟩

end DepthBoundsAndCounterexample

end Papers.arxiv_2507_15108

end
