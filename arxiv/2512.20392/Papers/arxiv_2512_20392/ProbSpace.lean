module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Kühn, Lisa Sauermann, Raphael
   Steiner, Yuval Wigderson, "Disproof of the Odd Hadwiger Conjecture", arXiv:2512.20392,
   https://arxiv.org/abs/2512.20392. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20392.Defs
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Probability Space, Coupling, Symmetry, and Events for `arxiv-2512.20392`

This module sets up the 6-factor finite product probability space
`(H*_R, thin_R, H*_B, thin_B, π_R, π_B)` for Marcus Kühn, Lisa Sauermann, Raphael Steiner, and
Yuval Wigderson, *Disproof of the Odd Hadwiger Conjecture* (`arXiv:2512.20392`).

## Main declarations

* `Papers.arxiv_2512_20392.Sample`, `sampleMeasure`: 6-factor product space and measure
  realizing $H_R^* \sim G(m, m^{-1/2})$, $H_R = H_R^* \sqcap \mathrm{thin}_R \sim G(m, p)$,
  $H_B^* \sim G(m, m^{-1/2})$, $H_B = H_B^* \sqcap \mathrm{thin}_B \sim G(m, p)$, and independent
  uniform maps $\pi_R, \pi_B : [n] \to [m]$.
* `Papers.arxiv_2512_20392.graphToBoolEquiv`, `map_graphToBoolEquiv_binomialRandom`,
  `iIndepFun_edgeIndicator_binomialRandom`, `map_inf_binomialRandom`: edge-indicator isomorphism
  for `G(V, q)` and verification that thinning `G(V, q*)` by `G(V, q_thin)` yields `G(V, p)`.
* `Papers.arxiv_2512_20392.Sample.swapRB`, `measurePreserving_swapRB`: color-swap symmetry.
* `Papers.arxiv_2512_20392.eventDR`, `eventDB`, `eventFR`, `eventFB`, `eventE`, `eventTR`,
  `eventTB`: good events $\mathcal{D}_R, \mathcal{D}_B, \mathcal{F}_R, \mathcal{F}_B,
  \mathcal{E}(\varepsilon), \mathcal{T}_R, \mathcal{T}_B$.

## Source correspondence

* `main.tex` Sections 2–3 (`sec:construction`,
  `sec:probabilistic lemmas`): random choices $H_R, H_B, \pi_R, \pi_B$, intermediate graphs
  $H_R^*, H_B^*$, and events $\mathcal{D}_X, \mathcal{F}_X, \mathcal{E}(\varepsilon),
  \mathcal{T}_X$.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset

namespace Papers.arxiv_2512_20392

/-! ### 1. Sample Space and Derived Construction Projections -/

section SampleSpace

/-- 6-factor probability space `(H*_R, thin_R, H*_B, thin_B, π_R, π_B)` at parameter `n`. -/
abbrev Sample (n : ℕ) : Type :=
  SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) ×
    SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) ×
    (Fin n → Fin (mParam n)) × (Fin n → Fin (mParam n))

namespace Sample

/-- The denser red graph $H_R^*$. -/
def hStarR {n : ℕ} (ω : Sample n) : SimpleGraph (Fin (mParam n)) := ω.1

/-- The independent red thinning graph $\mathrm{thin}_R$. -/
def thinR {n : ℕ} (ω : Sample n) : SimpleGraph (Fin (mParam n)) := ω.2.1

/-- The denser blue graph $H_B^*$. -/
def hStarB {n : ℕ} (ω : Sample n) : SimpleGraph (Fin (mParam n)) := ω.2.2.1

/-- The independent blue thinning graph $\mathrm{thin}_B$. -/
def thinB {n : ℕ} (ω : Sample n) : SimpleGraph (Fin (mParam n)) := ω.2.2.2.1

/-- The red random projection $\pi_R : [n] \to [m]$. -/
def piR {n : ℕ} (ω : Sample n) : Fin n → Fin (mParam n) := ω.2.2.2.2.1

/-- The blue random projection $\pi_B : [n] \to [m]$. -/
def piB {n : ℕ} (ω : Sample n) : Fin n → Fin (mParam n) := ω.2.2.2.2.2

/-- The thinned red graph $H_R = H_R^* \sqcap \mathrm{thin}_R$. -/
def hR {n : ℕ} (ω : Sample n) : SimpleGraph (Fin (mParam n)) := ω.hStarR ⊓ ω.thinR

/-- The thinned blue graph $H_B = H_B^* \sqcap \mathrm{thin}_B$. -/
def hB {n : ℕ} (ω : Sample n) : SimpleGraph (Fin (mParam n)) := ω.hStarB ⊓ ω.thinB

/-- Triangle-free red graph $H_R'$. -/
def hRPrime {n : ℕ} (ω : Sample n) : SimpleGraph (Fin (mParam n)) := deleteTriangleEdges ω.hR

/-- Triangle-free blue graph $H_B'$. -/
def hBPrime {n : ℕ} (ω : Sample n) : SimpleGraph (Fin (mParam n)) := deleteTriangleEdges ω.hB

/-- Pullback overlay graph $H_0$. -/
def h0 {n : ℕ} (ω : Sample n) : SimpleGraph (Fin n) :=
  overlayGraph ω.hRPrime ω.hBPrime ω.piR ω.piB

/-- Triangle-free cleaned overlay graph $H$. -/
def hGraph {n : ℕ} (ω : Sample n) : SimpleGraph (Fin n) :=
  cleanOverlayGraph ω.hRPrime ω.hBPrime ω.piR ω.piB

/-- Complement graph $G = \overline{H}$. -/
def gGraph {n : ℕ} (ω : Sample n) : SimpleGraph (Fin n) :=
  counterexampleGraph ω.hRPrime ω.hBPrime ω.piR ω.piB

/-- Color-swap involution exchanging red and blue components `(R ↔ B)`. -/
def swapRB {n : ℕ} (ω : Sample n) : Sample n :=
  (ω.hStarB, ω.thinB, ω.hStarR, ω.thinR, ω.piB, ω.piR)

lemma hStarR_def {n : ℕ} (ω : Sample n) : ω.hStarR = ω.1 := by rfl
lemma thinR_def {n : ℕ} (ω : Sample n) : ω.thinR = ω.2.1 := by rfl
lemma hStarB_def {n : ℕ} (ω : Sample n) : ω.hStarB = ω.2.2.1 := by rfl
lemma thinB_def {n : ℕ} (ω : Sample n) : ω.thinB = ω.2.2.2.1 := by rfl
lemma piR_def {n : ℕ} (ω : Sample n) : ω.piR = ω.2.2.2.2.1 := by rfl
lemma piB_def {n : ℕ} (ω : Sample n) : ω.piB = ω.2.2.2.2.2 := by rfl
lemma hR_def {n : ℕ} (ω : Sample n) : ω.hR = ω.hStarR ⊓ ω.thinR := by rfl
lemma hB_def {n : ℕ} (ω : Sample n) : ω.hB = ω.hStarB ⊓ ω.thinB := by rfl
lemma hRPrime_def {n : ℕ} (ω : Sample n) : ω.hRPrime = deleteTriangleEdges ω.hR := by rfl
lemma hBPrime_def {n : ℕ} (ω : Sample n) : ω.hBPrime = deleteTriangleEdges ω.hB := by rfl
lemma h0_def {n : ℕ} (ω : Sample n) :
    ω.h0 = overlayGraph ω.hRPrime ω.hBPrime ω.piR ω.piB := by rfl
lemma hGraph_def {n : ℕ} (ω : Sample n) :
    ω.hGraph = cleanOverlayGraph ω.hRPrime ω.hBPrime ω.piR ω.piB := by rfl
lemma gGraph_def {n : ℕ} (ω : Sample n) :
    ω.gGraph = counterexampleGraph ω.hRPrime ω.hBPrime ω.piR ω.piB := by rfl
lemma swapRB_def {n : ℕ} (ω : Sample n) :
    ω.swapRB = (ω.hStarB, ω.thinB, ω.hStarR, ω.thinR, ω.piB, ω.piR) := by rfl

@[simp, grind =]
lemma swapRB_hStarR {n : ℕ} (ω : Sample n) : ω.swapRB.hStarR = ω.hStarB := by rfl

@[simp, grind =]
lemma swapRB_thinR {n : ℕ} (ω : Sample n) : ω.swapRB.thinR = ω.thinB := by rfl

@[simp, grind =]
lemma swapRB_hStarB {n : ℕ} (ω : Sample n) : ω.swapRB.hStarB = ω.hStarR := by rfl

@[simp, grind =]
lemma swapRB_thinB {n : ℕ} (ω : Sample n) : ω.swapRB.thinB = ω.thinR := by rfl

@[simp, grind =]
lemma swapRB_piR {n : ℕ} (ω : Sample n) : ω.swapRB.piR = ω.piB := by rfl

@[simp, grind =]
lemma swapRB_piB {n : ℕ} (ω : Sample n) : ω.swapRB.piB = ω.piR := by rfl

@[simp, grind =]
lemma swapRB_hR {n : ℕ} (ω : Sample n) : ω.swapRB.hR = ω.hB := by
  rw [hR_def, hB_def, swapRB_hStarR, swapRB_thinR]

@[simp, grind =]
lemma swapRB_hB {n : ℕ} (ω : Sample n) : ω.swapRB.hB = ω.hR := by
  rw [hB_def, hR_def, swapRB_hStarB, swapRB_thinB]

@[simp, grind =]
lemma swapRB_hRPrime {n : ℕ} (ω : Sample n) : ω.swapRB.hRPrime = ω.hBPrime := by
  rw [hRPrime_def, hBPrime_def, swapRB_hR]

@[simp, grind =]
lemma swapRB_hBPrime {n : ℕ} (ω : Sample n) : ω.swapRB.hBPrime = ω.hRPrime := by
  rw [hBPrime_def, hRPrime_def, swapRB_hB]

@[simp, grind =]
lemma swapRB_involutive (n : ℕ) : Function.Involutive (@swapRB n) := fun ω ↦ by
  rcases ω with ⟨hrS, tr, hbS, tb, pr, pb⟩
  rfl

@[simp]
lemma swapRB_swapRB {n : ℕ} (ω : Sample n) : ω.swapRB.swapRB = ω :=
  swapRB_involutive n ω

@[simp, grind =]
lemma swapRB_hGraph {n : ℕ} (ω : Sample n) : ω.swapRB.hGraph = ω.hGraph := by
  ext u v
  simp only [hGraph_def, cleanOverlayGraph_adj, swapRB_hRPrime, swapRB_hBPrime, swapRB_piR,
    swapRB_piB]
  exact or_comm

@[simp, grind =]
lemma swapRB_gGraph {n : ℕ} (ω : Sample n) : ω.swapRB.gGraph = ω.gGraph := by
  rw [gGraph_def, gGraph_def, counterexampleGraph_def, counterexampleGraph_def, ← hGraph_def,
    ← hGraph_def, swapRB_hGraph]

/-- Every outcome `ω : Sample n` produces a graph `ω.gGraph` with `α(G) ≤ 2`. -/
lemma indepNum_gGraph_le_two {n : ℕ} (ω : Sample n) : ω.gGraph.indepNum ≤ 2 := by
  rw [gGraph_def]
  exact indepNum_counterexampleGraph_le_two
    (cliqueFree_three_deleteTriangleEdges ω.hR)
    (cliqueFree_three_deleteTriangleEdges ω.hB)
    ω.piR ω.piB

end Sample

end SampleSpace

/-! ### 2. Uniform Map Measure and Edge-Indicator Law of `G(V, q)` -/

section UniformAndBinomial

/-- Uniform probability measure on `Fin m` (`Measure.uniformOfFinset Finset.univ`). -/
noncomputable def unifVertexMeasure (m : ℕ) : Measure (Fin m) :=
  Measure.uniformOfFinset Finset.univ

lemma unifVertexMeasure_def (m : ℕ) :
    unifVertexMeasure m = Measure.uniformOfFinset Finset.univ := by
  rfl

/-- Product uniform measure on functions `Fin n → Fin (mParam n)`. -/
noncomputable def unifMapMeasure (n : ℕ) : Measure (Fin n → Fin (mParam n)) :=
  Measure.pi fun _ : Fin n ↦ unifVertexMeasure (mParam n)

lemma unifMapMeasure_def (n : ℕ) :
    unifMapMeasure n = Measure.pi fun _ : Fin n ↦ unifVertexMeasure (mParam n) := by
  rfl

/-- For `1 ≤ m`, `unifVertexMeasure m` is a probability measure. -/
lemma isProbabilityMeasure_unifVertexMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (unifVertexMeasure m) := by
  refine ⟨?_⟩
  rw [unifVertexMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ENNReal.div_self hm0 (ENNReal.natCast_ne_top m)

/-- For `n ≥ 3`, `unifMapMeasure n` is a probability measure. -/
lemma isProbabilityMeasure_unifMapMeasure {n : ℕ} (hn : 3 ≤ n) :
    IsProbabilityMeasure (unifMapMeasure n) := by
  have : IsProbabilityMeasure (unifVertexMeasure (mParam n)) :=
    isProbabilityMeasure_unifVertexMeasure (one_le_mParam hn)
  rw [unifMapMeasure_def]
  infer_instance

/-- Marginal probability of `{π | π u = x}` under `unifMapMeasure n`. -/
lemma unifMapMeasure_real_eval_eq {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (x : Fin (mParam n)) :
    (unifMapMeasure n).real {π : Fin n → Fin (mParam n) | π u = x} = 1 / (mParam n : ℝ) := by
  have : IsProbabilityMeasure (unifVertexMeasure (mParam n)) :=
    isProbabilityMeasure_unifVertexMeasure (one_le_mParam hn)
  have hev : {π : Fin n → Fin (mParam n) | π u = x} =
      (fun π : Fin n → Fin (mParam n) ↦ π u) ⁻¹' {x} := rfl
  have hmp : MeasurePreserving (fun π : Fin n → Fin (mParam n) ↦ π u)
      (unifMapMeasure n) (unifVertexMeasure (mParam n)) := by
    rw [unifMapMeasure_def]
    exact measurePreserving_eval (fun _ : Fin n ↦ unifVertexMeasure (mParam n)) u
  rw [hev, hmp.measureReal_preimage (MeasurableSet.singleton x).nullMeasurableSet,
    unifVertexMeasure_def, measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem
      (Finset.mem_univ x)]
  simp [Finset.card_univ, Fintype.card_fin, one_div]

/-- Under `unifMapMeasure n`, the coordinates `π ↦ π u` are mutually independent. -/
lemma iIndepFun_eval_unifMapMeasure {n : ℕ} (hn : 3 ≤ n) :
    iIndepFun (fun (u : Fin n) (π : Fin n → Fin (mParam n)) ↦ π u) (unifMapMeasure n) := by
  have : IsProbabilityMeasure (unifVertexMeasure (mParam n)) :=
    isProbabilityMeasure_unifVertexMeasure (one_le_mParam hn)
  rw [unifMapMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Measurable equivalence between `SimpleGraph V` and `Bool`-valued edge indicators on
non-diagonal pairs `{e : Sym2 V // ¬ e.IsDiag}`. -/
noncomputable def graphToBoolEquiv (V : Type*) :
    SimpleGraph V ≃ᵐ ({e : Sym2 V // ¬ e.IsDiag} → Bool) where
  toFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  invFun b := SimpleGraph.fromEdgeSet {e | ∃ he : ¬ e.IsDiag, b ⟨e, he⟩ = true}
  left_inv G := by
    classical
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hnd : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
      simp only [fromEdgeSet_adj, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, h⟩, _⟩
        exact (mem_edgeSet G).mp ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp h)
      · intro hadj
        exact ⟨⟨hnd, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr
          ((mem_edgeSet G).mpr hadj)⟩, huv⟩
  right_inv b := by
    classical
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    apply Bool.eq_iff_iff.mpr
    change (@decide ((s(u, v) : Sym2 V) ∈ _) (Classical.propDecidable _) = true) ↔ _
    rw [@decide_eq_true_iff _ (Classical.propDecidable _), mem_edgeSet, fromEdgeSet_adj]
    simp [huv]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun ⟨e, he⟩ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have hm : Measurable fun G : SimpleGraph V ↦ G.Adj u v :=
      measurable_iff_adj.mp measurable_id u v
    have hset : MeasurableSet {G : SimpleGraph V | G.Adj u v} := by
      rw [show {G : SimpleGraph V | G.Adj u v} = (fun G ↦ G.Adj u v) ⁻¹' {True} by ext G; simp]
      exact hm (MeasurableSet.singleton True)
    have hfun : (fun G : SimpleGraph V ↦
        @decide ((s(u, v) : Sym2 V) ∈ G.edgeSet) (Classical.propDecidable _)) =
        fun G : SimpleGraph V ↦ by classical exact if G.Adj u v then true else false := by
      classical
      ext G
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceIte]
        rw [@decide_eq_true_iff _ (Classical.propDecidable _), mem_edgeSet]
        exact h
      · simp only [h, ↓reduceIte]
        rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), mem_edgeSet]
        exact h
    change Measurable fun G : SimpleGraph V ↦
      @decide ((s(u, v) : Sym2 V) ∈ G.edgeSet) (Classical.propDecidable _)
    rw [hfun]
    classical
    exact measurable_const.ite hset measurable_const
  measurable_invFun := by
    refine measurable_iff_adj.mpr fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv
      have heq : (fun b : {e : Sym2 V // ¬ e.IsDiag} → Bool ↦
          (fromEdgeSet {e | ∃ he : ¬ e.IsDiag, b ⟨e, he⟩ = true}).Adj u u) = fun _ ↦ False := by
        ext b; simp
      change Measurable fun b : {e : Sym2 V // ¬ e.IsDiag} → Bool ↦
        (fromEdgeSet {e | ∃ he : ¬ e.IsDiag, b ⟨e, he⟩ = true}).Adj u u
      rw [heq]; exact measurable_const
    · have hnd : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
      have heq : (fun b : {e : Sym2 V // ¬ e.IsDiag} → Bool ↦
          (fromEdgeSet {e | ∃ he : ¬ e.IsDiag, b ⟨e, he⟩ = true}).Adj u v) =
          fun b ↦ b ⟨s(u, v), hnd⟩ = true := by
        ext b; simp [fromEdgeSet_adj, huv]
      change Measurable fun b : {e : Sym2 V // ¬ e.IsDiag} → Bool ↦
        (fromEdgeSet {e | ∃ he : ¬ e.IsDiag, b ⟨e, he⟩ = true}).Adj u v
      rw [heq]
      exact measurableSet_setOfPred.mp
        ((MeasurableSet.singleton true).preimage
          (measurable_pi_apply (⟨s(u, v), hnd⟩ : {e : Sym2 V // ¬ e.IsDiag})))

@[simp, grind =]
lemma graphToBoolEquiv_apply_eq_true {V : Type*} (G : SimpleGraph V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    graphToBoolEquiv V G e = true ↔ e.1 ∈ G.edgeSet :=
  @decide_eq_true_iff (e.1 ∈ G.edgeSet) (Classical.propDecidable _)

@[simp, grind =]
lemma graphToBoolEquiv_inf {V : Type*} (G₁ G₂ : SimpleGraph V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    graphToBoolEquiv V (G₁ ⊓ G₂) e = (graphToBoolEquiv V G₁ e && graphToBoolEquiv V G₂ e) := by
  apply Bool.eq_iff_iff.mpr
  induction e.1 using Sym2.ind with | _ u v =>
  simp

/-- Pushing `G(V, q)` forward along `graphToBoolEquiv V` gives the product of `Ber(true, false, q)`
across all non-diagonal pairs. -/
lemma map_graphToBoolEquiv_binomialRandom (V : Type*) [Fintype V] [DecidableEq V]
    (q : unitInterval) :
    (G(V, q)).map (graphToBoolEquiv V) =
      Measure.pi fun _ : {e : Sym2 V // ¬ e.IsDiag} ↦ bernoulliMeasure true false q := by
  classical
  let μ := (G(V, q)).map (graphToBoolEquiv V)
  let ν : Measure ({e : Sym2 V // ¬ e.IsDiag} → Bool) :=
    Measure.pi fun _ : {e : Sym2 V // ¬ e.IsDiag} ↦ bernoulliMeasure true false q
  have hsing : ∀ x : {e : Sym2 V // ¬ e.IsDiag} → Bool, μ {x} = ν {x} := by
    intro x
    let K : SimpleGraph V := (graphToBoolEquiv V).symm x
    have hpre : graphToBoolEquiv V ⁻¹' {x} = {K} := by
      ext G
      simp only [Set.mem_preimage, Set.mem_singleton_iff, K]
      rw [eq_comm, (graphToBoolEquiv V).eq_symm_apply, eq_comm]
    rw [show μ {x} = G(V, q) (graphToBoolEquiv V ⁻¹' {x}) from
      Measure.map_apply (graphToBoolEquiv V).measurable (MeasurableSet.singleton x)]
    rw [hpre, binomialRandom_singleton]
    have hxset : ({x} : Set ({e : Sym2 V // ¬ e.IsDiag} → Bool)) =
        (Set.univ : Set {e : Sym2 V // ¬ e.IsDiag}).pi fun e ↦ ({x e} : Set Bool) := by
      ext y; simp [funext_iff]
    change _ = ν {x}
    rw [hxset, show ν = Measure.pi fun _ ↦ bernoulliMeasure true false q from rfl,
      Measure.pi_pi]
    have hKedge : K.edgeFinset.card =
        ((Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).filter fun e ↦ x e = true).card := by
      let φ : {e : Sym2 V // ¬ e.IsDiag} → Sym2 V := Subtype.val
      have himg : ((Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}).filter
          fun e ↦ x e = true).image φ = K.edgeFinset := by
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_edgeFinset, Subtype.exists, φ]
        have hKx := (graphToBoolEquiv V).apply_symm_apply x
        constructor
        · rintro ⟨e', he', hx', rfl⟩
          exact (graphToBoolEquiv_apply_eq_true K ⟨e', he'⟩).mp
            ((congrArg (fun f ↦ f ⟨e', he'⟩) hKx).trans hx')
        · intro heK
          have he' : ¬ e.IsDiag := K.not_isDiag_of_mem_edgeSet heK
          refine ⟨e, he', ?_, rfl⟩
          exact (congrArg (fun f ↦ f ⟨e, he'⟩) hKx).symm.trans
            ((graphToBoolEquiv_apply_eq_true K ⟨e, he'⟩).mpr heK)
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hncard : K.edgeSet.ncard = K.edgeFinset.card := by
      rw [← Set.ncard_coe_finset K.edgeFinset, coe_edgeFinset]
    have htot : (Fintype.card V).choose 2 = Fintype.card {e : Sym2 V // ¬ e.IsDiag} := by
      convert (Sym2.card_subtype_not_diag (α := V)).symm
    have hsplit : (∏ e : {e : Sym2 V // ¬ e.IsDiag}, bernoulliMeasure true false q {x e}) =
        (∏ e ∈ Finset.univ.filter (fun e ↦ x e = true), bernoulliMeasure true false q {x e}) *
          (∏ e ∈ Finset.univ.filter (fun e ↦ x e ≠ true),
            bernoulliMeasure true false q {x e}) := by
      rw [← Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
    rw [hsplit]
    have htrue : ∏ e ∈ Finset.univ.filter (fun e ↦ x e = true),
        bernoulliMeasure true false q {x e} =
        (unitInterval.toNNReal q : ℝ≥0∞) ^ K.edgeSet.ncard := by
      rw [hncard, hKedge]
      have : ∀ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ x e = true),
          bernoulliMeasure true false q {x e} = (unitInterval.toNNReal q : ℝ≥0∞) := by
        intro e he
        rw [(Finset.mem_filter.mp he).2]
        exact bernoulliMeasure_apply_of_mem_of_notMem q (MeasurableSet.singleton true) rfl (by simp)
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have hfalse : ∏ e ∈ Finset.univ.filter (fun e ↦ x e ≠ true),
        bernoulliMeasure true false q {x e} =
        (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) ^
          ((Fintype.card V).choose 2 - K.edgeSet.ncard) := by
      have hcard_f : (Finset.univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ x e ≠ true).card =
          (Fintype.card V).choose 2 - K.edgeSet.ncard := by
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag})) (p := fun e ↦ x e = true)
        have h1 : (Finset.univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ x e = true).card =
            K.edgeSet.ncard := by
          rw [hncard, hKedge]
        have h2 : (Finset.univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ¬ (x e = true)).card =
            (Finset.univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ x e ≠ true).card := by
          congr 1
        rw [Finset.card_univ, ← htot, h1, h2] at hadd
        omega
      have : ∀ e ∈ Finset.univ.filter (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ x e ≠ true),
          bernoulliMeasure true false q {x e} =
            (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) := by
        intro e he
        have hxne : x e = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp he).2
        rw [hxne]
        exact bernoulliMeasure_apply_of_notMem_of_mem q (MeasurableSet.singleton false)
          (by simp) rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, hcard_f]
    rw [htrue, hfalse, Nat.card_eq_fintype_card]
  exact Measure.ext_of_singleton hsing

/-- Edge indicators `e ↦ (K ↦ graphToBoolEquiv (Fin m) K e)` are mutually independent under
`G(Fin m, q)`. -/
lemma iIndepFun_edgeIndicator_binomialRandom (m : ℕ) (q : unitInterval) :
    iIndepFun (fun (e : {e : Sym2 (Fin m) // ¬ e.IsDiag}) (K : SimpleGraph (Fin m)) ↦
      graphToBoolEquiv (Fin m) K e) G(Fin m, q) := by
  have hm : ∀ e : {e : Sym2 (Fin m) // ¬ e.IsDiag},
      AEMeasurable (fun K : SimpleGraph (Fin m) ↦ graphToBoolEquiv (Fin m) K e) G(Fin m, q) :=
    fun e ↦ ((measurable_pi_apply e).comp (graphToBoolEquiv (Fin m)).measurable).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  change (G(Fin m, q)).map (graphToBoolEquiv (Fin m)) = _
  rw [map_graphToBoolEquiv_binomialRandom (Fin m) q]
  refine Measure.pi_eq fun s _ ↦ ?_
  have hs : ∀ e : {e : Sym2 (Fin m) // ¬ e.IsDiag},
      ((G(Fin m, q)).map (fun K ↦ graphToBoolEquiv (Fin m) K e)) (s e) =
        bernoulliMeasure true false q (s e) := fun e ↦ by
    have hcomp : (fun K : SimpleGraph (Fin m) ↦ graphToBoolEquiv (Fin m) K e) =
        (fun x : {e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool ↦ x e) ∘
          graphToBoolEquiv (Fin m) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply e) (graphToBoolEquiv (Fin m)).measurable,
      map_graphToBoolEquiv_binomialRandom (Fin m) q, (measurePreserving_eval _ e).map_eq]
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun e _ ↦ hs e

/-- Under `G(V, q)`, each edge `e` is present with probability `q`. -/
lemma binomialRandom_real_edge_mem (V : Type*) [Countable V]
    (q : unitInterval) (e : {e : Sym2 V // ¬ e.IsDiag}) :
    (G(V, q)).real {K : SimpleGraph V | e.1 ∈ K.edgeSet} = (q : ℝ) := by
  let H₀ : SimpleGraph V := SimpleGraph.fromEdgeSet {e.1}
  have he_adj : ∀ u v : V, s(u, v) = e.1 → u ≠ v := by
    intro u v huv heq
    subst heq
    exact e.2 (huv ▸ (by simp))
  have hH₀_edge : H₀.edgeSet = {e.1} := by
    ext x
    induction x using Sym2.ind with | _ u v =>
    simp only [H₀, mem_edgeSet, fromEdgeSet_adj, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, he_adj u v h⟩⟩
  have hfin : H₀.edgeSet.Finite := by rw [hH₀_edge]; exact Set.finite_singleton _
  have heq : {K : SimpleGraph V | e.1 ∈ K.edgeSet} = {K : SimpleGraph V | H₀ ≤ K} := by
    ext K
    simp only [Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet, hH₀_edge, Set.singleton_subset_iff]
  rw [heq, binomialRandom_real_le q hfin, hH₀_edge, Set.ncard_singleton, pow_one]

/-- Intersection of independent `G(Fin m, q₁)` and `G(Fin m, q₂)` is distributed as
`G(Fin m, p)` whenever `(p : ℝ) = (q₁ : ℝ) * (q₂ : ℝ)`. -/
lemma map_inf_binomialRandom (m : ℕ) {q₁ q₂ p : unitInterval}
    (hp : (p : ℝ) = (q₁ : ℝ) * (q₂ : ℝ)) :
    ((G(Fin m, q₁)).prod (G(Fin m, q₂))).map
        (fun gh : SimpleGraph (Fin m) × SimpleGraph (Fin m) ↦ gh.1 ⊓ gh.2) =
      G(Fin m, p) := by
  classical
  have hmeas_inf : Measurable (fun gh : SimpleGraph (Fin m) × SimpleGraph (Fin m) ↦
      gh.1 ⊓ gh.2) :=
    fun s _ ↦ Set.toFinite _ |>.measurableSet
  let φ := graphToBoolEquiv (Fin m)
  have hmap : (((G(Fin m, q₁)).prod (G(Fin m, q₂))).map
        (fun gh : SimpleGraph (Fin m) × SimpleGraph (Fin m) ↦ gh.1 ⊓ gh.2)).map φ =
      (G(Fin m, p)).map φ := by
    rw [Measure.map_map φ.measurable hmeas_inf, map_graphToBoolEquiv_binomialRandom]
    have hcomp : φ ∘ (fun gh : SimpleGraph (Fin m) × SimpleGraph (Fin m) ↦ gh.1 ⊓ gh.2) =
        (fun xy : ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) ×
            ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) ↦
          fun e ↦ xy.1 e && xy.2 e) ∘ Prod.map φ φ := by
      ext ⟨A, B⟩ e
      simp [φ]
    have hmeas_and : Measurable (fun xy : ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) ×
        ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) ↦ fun e ↦ xy.1 e && xy.2 e) := by
      refine measurable_pi_iff.mpr fun e ↦ ?_
      change Measurable ((fun b : Bool × Bool ↦ b.1 && b.2) ∘
        fun xy : ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) ×
          ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) ↦ (xy.1 e, xy.2 e))
      exact Measurable.of_discrete.comp
        (((measurable_pi_apply e).comp measurable_fst).prodMk
          ((measurable_pi_apply e).comp measurable_snd))
    rw [hcomp, ← Measure.map_map hmeas_and (φ.measurable.prodMap φ.measurable),
      ← Measure.map_prod_map (G(Fin m, q₁)) (G(Fin m, q₂)) φ.measurable φ.measurable,
      map_graphToBoolEquiv_binomialRandom, map_graphToBoolEquiv_binomialRandom]
    let μ₁ := Measure.pi fun _ : {e : Sym2 (Fin m) // ¬ e.IsDiag} ↦ bernoulliMeasure true false q₁
    let μ₂ := Measure.pi fun _ : {e : Sym2 (Fin m) // ¬ e.IsDiag} ↦ bernoulliMeasure true false q₂
    let ν := Measure.pi fun _ : {e : Sym2 (Fin m) // ¬ e.IsDiag} ↦ bernoulliMeasure true false p
    let f : ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) × ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) →
        ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool) := fun xy e ↦ xy.1 e && xy.2 e
    change (μ₁.prod μ₂).map f = ν
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [Measure.map_apply hmeas_and (MeasurableSet.singleton z),
      Measure.prod_apply (MeasurableSet.preimage (MeasurableSet.singleton z) hmeas_and)]
    have hlhs : ∫⁻ x : {e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool,
          μ₂ (Prod.mk x ⁻¹' (f ⁻¹' {z})) ∂μ₁ =
        ∑ x : {e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool,
          μ₁ {x} * μ₂ {y | ∀ e, (x e && y e) = z e} := by
      rw [lintegral_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hpre : Prod.mk x ⁻¹' (f ⁻¹' {z}) =
          {y : {e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool | ∀ e, (x e && y e) = z e} := by
        ext y
        exact funext_iff
      rw [hpre, mul_comm]
    rw [hlhs]
    have hterm : ∀ x : {e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool,
        μ₁ {x} * μ₂ {y | ∀ e, (x e && y e) = z e} =
          ∏ e : {e : Sym2 (Fin m) // ¬ e.IsDiag},
            bernoulliMeasure true false q₁ {x e} *
              bernoulliMeasure true false q₂ {b : Bool | (x e && b) = z e} := by
      intro x
      have hxset : ({x} : Set _) = (Set.univ : Set _).pi fun e ↦ ({x e} : Set Bool) := by
        ext y; simp [funext_iff]
      have hyset : {y : {e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool | ∀ e, (x e && y e) = z e} =
          (Set.univ : Set _).pi fun e ↦ {b : Bool | (x e && b) = z e} := by
        ext y; simp
      rw [hxset, hyset, show μ₁ = Measure.pi fun _ ↦ bernoulliMeasure true false q₁ from rfl,
        show μ₂ = Measure.pi fun _ ↦ bernoulliMeasure true false q₂ from rfl,
        Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (e : {e : Sym2 (Fin m) // ¬ e.IsDiag}) (a : Bool) ↦
      bernoulliMeasure true false q₁ {a} *
        bernoulliMeasure true false q₂ {b : Bool | (a && b) = z e})]
    have hcoord : ∀ e : {e : Sym2 (Fin m) // ¬ e.IsDiag},
        (∑ a : Bool, bernoulliMeasure true false q₁ {a} *
            bernoulliMeasure true false q₂ {b : Bool | (a && b) = z e}) =
          bernoulliMeasure true false p {z e} := by
      intro e
      have hp_nn : (unitInterval.toNNReal p : ℝ≥0∞) =
          (unitInterval.toNNReal q₁ : ℝ≥0∞) * (unitInterval.toNNReal q₂ : ℝ≥0∞) := by
        rw [← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]
        simpa using hp
      cases hze : z e
      · have hp_symm : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) =
            (unitInterval.toNNReal q₁ : ℝ≥0∞) *
              (unitInterval.toNNReal (unitInterval.symm q₂) : ℝ≥0∞) +
              (unitInterval.toNNReal (unitInterval.symm q₁) : ℝ≥0∞) * 1 := by
          rw [← ENNReal.coe_mul, ← ENNReal.coe_one, ← ENNReal.coe_mul, ← ENNReal.coe_add,
            ENNReal.coe_inj, ← NNReal.coe_inj]
          simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, unitInterval.coe_toNNReal,
            unitInterval.coe_symm_eq]
          linarith [hp]
        simp only [Fintype.sum_bool, Bool.true_and, Bool.false_and]
        rw [show {b : Bool | b = false} = ({false} : Set Bool) from by ext b; simp,
          show {b : Bool | True} = (Set.univ : Set Bool) from by ext b; simp,
          bernoulliMeasure_apply_of_mem_of_notMem q₁ (MeasurableSet.singleton true) rfl
            (by simp),
          bernoulliMeasure_apply_of_notMem_of_mem q₂ (MeasurableSet.singleton false)
            (by simp) rfl,
          bernoulliMeasure_apply_of_notMem_of_mem q₁ (MeasurableSet.singleton false)
            (by simp) rfl,
          measure_univ,
          bernoulliMeasure_apply_of_notMem_of_mem p (MeasurableSet.singleton false)
            (by simp) rfl,
          hp_symm]
      · simp only [Fintype.sum_bool, Bool.true_and, Bool.false_and]
        rw [show {b : Bool | b = true} = ({true} : Set Bool) from by ext b; simp,
          show {b : Bool | false = true} = (∅ : Set Bool) from by ext b; simp,
          bernoulliMeasure_apply_of_mem_of_notMem q₁ (MeasurableSet.singleton true) rfl
            (by simp),
          bernoulliMeasure_apply_of_mem_of_notMem q₂ (MeasurableSet.singleton true) rfl
            (by simp),
          measure_empty, mul_zero, add_zero,
          bernoulliMeasure_apply_of_mem_of_notMem p (MeasurableSet.singleton true) rfl
            (by simp),
          hp_nn]
    simp_rw [hcoord]
    have hzset : ({z} : Set ({e : Sym2 (Fin m) // ¬ e.IsDiag} → Bool)) =
        (Set.univ : Set _).pi fun e ↦ ({z e} : Set Bool) := by
      ext y; simp [funext_iff]
    rw [hzset, show ν = Measure.pi fun _ ↦ bernoulliMeasure true false p from rfl,
      Measure.pi_pi]
  calc
    ((G(Fin m, q₁)).prod (G(Fin m, q₂))).map
        (fun gh : SimpleGraph (Fin m) × SimpleGraph (Fin m) ↦ gh.1 ⊓ gh.2)
      = ((((G(Fin m, q₁)).prod (G(Fin m, q₂))).map
          (fun gh ↦ gh.1 ⊓ gh.2)).map φ).map φ.symm := by
          rw [Measure.map_map φ.symm.measurable φ.measurable]
          simp [φ]
    _ = ((G(Fin m, p)).map φ).map φ.symm := by rw [hmap]
    _ = G(Fin m, p) := by
          rw [Measure.map_map φ.symm.measurable φ.measurable]
          simp [φ]

end UniformAndBinomial

/-! ### 3. Joint Sample Measure, Marginals, Independence, and Named Events -/

section SampleMeasureAndEvents

/-- Joint 6-factor product probability measure on `Sample n` for `(H*_R, thin_R, H*_B, thin_B,
π_R, π_B)`. -/
noncomputable def sampleMeasure (n : ℕ) : Measure (Sample n) :=
  (G(Fin (mParam n), qStarUnit n)).prod
    ((G(Fin (mParam n), qThinUnit n)).prod
      ((G(Fin (mParam n), qStarUnit n)).prod
        ((G(Fin (mParam n), qThinUnit n)).prod
          ((unifMapMeasure n).prod (unifMapMeasure n)))))

lemma sampleMeasure_def (n : ℕ) :
    sampleMeasure n =
      (G(Fin (mParam n), qStarUnit n)).prod
        ((G(Fin (mParam n), qThinUnit n)).prod
          ((G(Fin (mParam n), qStarUnit n)).prod
            ((G(Fin (mParam n), qThinUnit n)).prod
              ((unifMapMeasure n).prod (unifMapMeasure n))))) := by
  rfl

/-- For `n ≥ 3`, `sampleMeasure n` is a probability measure. -/
lemma isProbabilityMeasure_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    IsProbabilityMeasure (sampleMeasure n) := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  rw [sampleMeasure_def]
  infer_instance

/-- Marginal law of `Sample.hStarR` is `G(Fin (mParam n), qStarUnit n)`. -/
lemma map_hStarR_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).map Sample.hStarR = G(Fin (mParam n), qStarUnit n) := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  rw [sampleMeasure_def]
  have hcomp : (Sample.hStarR : Sample n → SimpleGraph (Fin (mParam n))) = Prod.fst := rfl
  rw [hcomp]
  simp

/-- Marginal law of `Sample.thinR` is `G(Fin (mParam n), qThinUnit n)`. -/
lemma map_thinR_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).map Sample.thinR = G(Fin (mParam n), qThinUnit n) := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  rw [sampleMeasure_def]
  have hcomp : (Sample.thinR : Sample n → SimpleGraph (Fin (mParam n))) =
      Prod.fst ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_snd]
  simp

/-- Marginal law of `Sample.hStarB` is `G(Fin (mParam n), qStarUnit n)`. -/
lemma map_hStarB_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).map Sample.hStarB = G(Fin (mParam n), qStarUnit n) := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  rw [sampleMeasure_def]
  have hcomp : (Sample.hStarB : Sample n → SimpleGraph (Fin (mParam n))) =
      Prod.fst ∘ Prod.snd ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd]
  simp

/-- Marginal law of `Sample.thinB` is `G(Fin (mParam n), qThinUnit n)`. -/
lemma map_thinB_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).map Sample.thinB = G(Fin (mParam n), qThinUnit n) := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  rw [sampleMeasure_def]
  have hcomp : (Sample.thinB : Sample n → SimpleGraph (Fin (mParam n))) =
      Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd := rfl
  rw [hcomp,
    ← Measure.map_map measurable_fst (measurable_snd.comp (measurable_snd.comp measurable_snd)),
    ← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd]
  simp

/-- Marginal law of `Sample.piR` is `unifMapMeasure n`. -/
lemma map_piR_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).map Sample.piR = unifMapMeasure n := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  rw [sampleMeasure_def]
  have hcomp : (Sample.piR : Sample n → (Fin n → Fin (mParam n))) =
      Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd := rfl
  rw [hcomp,
    ← Measure.map_map measurable_fst
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))),
    ← Measure.map_map measurable_snd (measurable_snd.comp (measurable_snd.comp measurable_snd)),
    ← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd]
  simp

/-- Marginal law of `Sample.piB` is `unifMapMeasure n`. -/
lemma map_piB_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).map Sample.piB = unifMapMeasure n := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  rw [sampleMeasure_def]
  have hcomp : (Sample.piB : Sample n → (Fin n → Fin (mParam n))) =
      Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd := rfl
  rw [hcomp,
    ← Measure.map_map measurable_snd
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))),
    ← Measure.map_map measurable_snd (measurable_snd.comp (measurable_snd.comp measurable_snd)),
    ← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd]
  simp

/-- Joint marginal law of `(Sample.piR, Sample.piB)` is
`(unifMapMeasure n).prod (unifMapMeasure n)`. -/
lemma map_piR_piB_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).map (fun ω ↦ (ω.piR, ω.piB)) =
      (unifMapMeasure n).prod (unifMapMeasure n) := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  rw [sampleMeasure_def]
  have hcomp : (fun ω : Sample n ↦ (ω.piR, ω.piB)) =
      Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd := rfl
  rw [hcomp,
    ← Measure.map_map measurable_snd (measurable_snd.comp (measurable_snd.comp measurable_snd)),
    ← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd]
  simp

/-- Joint marginal law of `(Sample.hStarR, Sample.thinR)` is the product of `G(Fin m, q*)` and
`G(Fin m, q_thin)`. -/
lemma map_hStarR_thinR_sampleMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).map (fun ω ↦ (ω.hStarR, ω.thinR)) =
      (G(Fin (mParam n), qStarUnit n)).prod (G(Fin (mParam n), qThinUnit n)) := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  let RestType := SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) ×
    (Fin n → Fin (mParam n)) × (Fin n → Fin (mParam n))
  let μRest : Measure RestType :=
    (G(Fin (mParam n), qStarUnit n)).prod
      ((G(Fin (mParam n), qThinUnit n)).prod ((unifMapMeasure n).prod (unifMapMeasure n)))
  have : IsProbabilityMeasure μRest := by dsimp [μRest]; infer_instance
  rw [sampleMeasure_def]
  change ((G(Fin (mParam n), qStarUnit n)).prod
    ((G(Fin (mParam n), qThinUnit n)).prod μRest)).map (fun ω ↦ (ω.1, ω.2.1)) = _
  have hcomp : (fun ω : SimpleGraph (Fin (mParam n)) ×
      SimpleGraph (Fin (mParam n)) × RestType ↦ (ω.1, ω.2.1)) =
      Prod.map (id : SimpleGraph (Fin (mParam n)) → _)
        (Prod.fst : SimpleGraph (Fin (mParam n)) × RestType → _) := rfl
  rw [hcomp, ← Measure.map_prod_map (G(Fin (mParam n), qStarUnit n))
    ((G(Fin (mParam n), qThinUnit n)).prod μRest) measurable_id measurable_fst, Measure.map_id]
  simp

/-- Marginal law of `Sample.hR = hStarR ⊓ thinR` is `G(Fin (mParam n), pUnit n)` whenever
`(pUnit n : ℝ) = (qStarUnit n : ℝ) * (qThinUnit n : ℝ)`. -/
lemma map_hR_sampleMeasure {n : ℕ} (hn : 3 ≤ n)
    (hp : (pUnit n : ℝ) = (qStarUnit n : ℝ) * (qThinUnit n : ℝ)) :
    (sampleMeasure n).map Sample.hR = G(Fin (mParam n), pUnit n) := by
  have hcomp : (Sample.hR : Sample n → SimpleGraph (Fin (mParam n))) =
      (fun gh ↦ gh.1 ⊓ gh.2) ∘ (fun ω ↦ (ω.hStarR, ω.thinR)) := rfl
  have hmeas_inf :
      Measurable (fun gh : SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) ↦
        gh.1 ⊓ gh.2) :=
    fun s _ ↦ Set.toFinite _ |>.measurableSet
  have hmeas_pair : Measurable (fun ω : Sample n ↦ (ω.hStarR, ω.thinR)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [hcomp, ← Measure.map_map hmeas_inf hmeas_pair, map_hStarR_thinR_sampleMeasure hn]
  exact map_inf_binomialRandom (mParam n) hp

/-- `Sample.swapRB` preserves `sampleMeasure n` for `n ≥ 3`. -/
lemma measurePreserving_swapRB {n : ℕ} (hn : 3 ≤ n) :
    MeasurePreserving (@Sample.swapRB n) (sampleMeasure n) (sampleMeasure n) := by
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  have hmeas : Measurable (@Sample.swapRB n) := fun s _ ↦ Set.toFinite _ |>.measurableSet
  refine ⟨hmeas, Measure.ext_of_singleton fun ω ↦ ?_⟩
  let μ₁ := G(Fin (mParam n), qStarUnit n)
  let μ₂ := G(Fin (mParam n), qThinUnit n)
  let μ₃ := unifMapMeasure n
  have hsing : ∀ x : Sample n,
      (sampleMeasure n) {x} =
        μ₁ {x.hStarR} * μ₂ {x.thinR} * μ₁ {x.hStarB} * μ₂ {x.thinB} *
          μ₃ {x.piR} * μ₃ {x.piB} := by
    rintro ⟨hrS, tr, hbS, tb, pr, pb⟩
    have hs1 : ({(hrS, tr, hbS, tb, pr, pb)} : Set (Sample n)) =
        ({hrS} : Set _) ×ˢ (({tr} : Set _) ×ˢ (({hbS} : Set _) ×ˢ
          (({tb} : Set _) ×ˢ (({pr} : Set _) ×ˢ ({pb} : Set _))))) := by
      ext y; simp [Prod.ext_iff]
    rw [hs1, sampleMeasure_def]
    simp only [μ₁, μ₂, μ₃, Sample.hStarR_def, Sample.thinR_def, Sample.hStarB_def,
      Sample.thinB_def, Sample.piR_def, Sample.piB_def, Measure.prod_prod]
    ring
  have hpre : Sample.swapRB ⁻¹' ({ω} : Set (Sample n)) = {ω.swapRB} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ x.swapRB_swapRB.symm, fun h ↦ h ▸ ω.swapRB_swapRB⟩
  rw [Measure.map_apply hmeas (MeasurableSet.singleton ω), hpre, hsing ω.swapRB, hsing ω,
    Sample.swapRB_hStarR, Sample.swapRB_thinR, Sample.swapRB_hStarB, Sample.swapRB_thinB,
    Sample.swapRB_piR, Sample.swapRB_piB]
  ring

/-- Marginal law of `Sample.hB` is `G(Fin (mParam n), pUnit n)` whenever
`(pUnit n : ℝ) = (qStarUnit n : ℝ) * (qThinUnit n : ℝ)`. -/
lemma map_hB_sampleMeasure {n : ℕ} (hn : 3 ≤ n)
    (hp : (pUnit n : ℝ) = (qStarUnit n : ℝ) * (qThinUnit n : ℝ)) :
    (sampleMeasure n).map Sample.hB = G(Fin (mParam n), pUnit n) := by
  have hcomp : (Sample.hB : Sample n → SimpleGraph (Fin (mParam n))) =
      Sample.hR ∘ Sample.swapRB := by
    ext ω u v; simp
  have hmeas_hR : Measurable (@Sample.hR n) := fun s _ ↦ Set.toFinite _ |>.measurableSet
  rw [hcomp, ← Measure.map_map hmeas_hR (measurePreserving_swapRB hn).measurable,
    (measurePreserving_swapRB hn).map_eq]
  exact map_hR_sampleMeasure hn hp

/-- Fubini/product disintegration separating `(H*_R, thin_R)` from `(H*_B, thin_B, π_R, π_B)` for
bounding conditional probabilities given `(H_B, π_R, π_B)`. -/
lemma sampleMeasure_real_eq_sum_rest {n : ℕ} (hn : 3 ≤ n) (A : Set (Sample n)) :
    (sampleMeasure n).real A =
      ∑ rest : SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) ×
          (Fin n → Fin (mParam n)) × (Fin n → Fin (mParam n)),
        (((G(Fin (mParam n), qStarUnit n)).prod (G(Fin (mParam n), qThinUnit n))).real
          {r | (r.1, r.2, rest) ∈ A}) *
        (((G(Fin (mParam n), qStarUnit n)).prod ((G(Fin (mParam n), qThinUnit n)).prod
          ((unifMapMeasure n).prod (unifMapMeasure n)))).real {rest}) := by
  classical
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  let μStar := G(Fin (mParam n), qStarUnit n)
  let μThin := G(Fin (mParam n), qThinUnit n)
  let μRest := μStar.prod (μThin.prod ((unifMapMeasure n).prod (unifMapMeasure n)))
  let e : Sample n ≃ᵐ (SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n))) ×
      (SimpleGraph (Fin (mParam n)) × SimpleGraph (Fin (mParam n)) ×
        (Fin n → Fin (mParam n)) × (Fin n → Fin (mParam n))) :=
    { toFun := fun ω ↦ ((ω.1, ω.2.1), ω.2.2)
      invFun := fun p ↦ (p.1.1, p.1.2, p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := fun _ _ ↦ Set.toFinite _ |>.measurableSet
      measurable_invFun := fun _ _ ↦ Set.toFinite _ |>.measurableSet }
  have hpush : (sampleMeasure n).map e = (μStar.prod μThin).prod μRest := by
    refine Measure.ext_of_singleton ?_
    rintro ⟨⟨hrS, tr⟩, rest⟩
    have hpre : e ⁻¹' {((hrS, tr), rest)} = {(hrS, tr, rest)} := by
      ext ω
      exact e.injective.eq_iff (b := (hrS, tr, rest))
    rw [Measure.map_apply e.measurable (MeasurableSet.singleton _), hpre]
    have hs1 : ({(hrS, tr, rest)} : Set (Sample n)) =
        ({hrS} : Set _) ×ˢ (({tr} : Set _) ×ˢ ({rest} : Set _)) := by
      ext ω; simp [Prod.ext_iff]
    have hs2 : ({((hrS, tr), rest)} : Set _) = ({(hrS, tr)} : Set _) ×ˢ ({rest} : Set _) := by
      ext ω; simp [Prod.ext_iff]
    have hs3 : ({(hrS, tr)} : Set _) = ({hrS} : Set _) ×ˢ ({tr} : Set _) := by
      ext ω; simp [Prod.ext_iff]
    rw [hs1, hs2, hs3, sampleMeasure_def, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod]
    exact (mul_assoc _ _ _).symm
  have hpreA : A = e ⁻¹' (e '' A) := by
    ext ω; exact ⟨fun h ↦ ⟨ω, h, rfl⟩, fun ⟨x, hx, h⟩ ↦ e.injective h ▸ hx⟩
  conv_lhs =>
    rw [hpreA, measureReal_def,
      ← Measure.map_apply e.measurable (A.toFinite.image e |>.measurableSet),
      ← measureReal_def, hpush, measureReal_def,
      Measure.prod_apply_symm (A.toFinite.image e |>.measurableSet), lintegral_fintype,
      ENNReal.toReal_sum (fun rest _ ↦ ENNReal.mul_ne_top
        (measure_ne_top (μStar.prod μThin) _) (measure_ne_top μRest _))]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  have hslice : (fun r ↦ (r, rest)) ⁻¹' (e '' A) = {r | (r.1, r.2, rest) ∈ A} := by
    ext ⟨r1, r2⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ω, hω, heq⟩
      have : ω = (r1, r2, rest) := e.injective heq
      exact this ▸ hω
    · intro hmem
      exact ⟨(r1, r2, rest), hmem, rfl⟩
  rw [hslice, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma maxDegree_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) (d₁ : DecidableRel G₁.Adj) (d₂ : DecidableRel G₂.Adj) :
    @SimpleGraph.maxDegree V G₁ _ d₁ = @SimpleGraph.maxDegree V G₂ _ d₂ := by
  subst h
  rw [SimpleGraph.maxDegree, SimpleGraph.maxDegree]
  congr 2
  refine Finset.image_congr fun v _ ↦ ?_
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_def,
    SimpleGraph.neighborFinset_def, Set.toFinset_card, Set.toFinset_card]
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

/-- Event $\mathcal{D}_R$: maximum degree of $H_R$ is at most $2 p m$. -/
def eventDR (n : ℕ) : Set (Sample n) :=
  {ω | let _ := Classical.decRel ω.hR.Adj
    (ω.hR.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ)}

/-- Event $\mathcal{D}_B$: maximum degree of $H_B$ is at most $2 p m$. -/
def eventDB (n : ℕ) : Set (Sample n) :=
  {ω | let _ := Classical.decRel ω.hB.Adj
    (ω.hB.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ)}

/-- Event $\mathcal{F}_R$: every fiber $|\pi_R^{-1}(x)|$ has size at most $2 n / m$. -/
def eventFR (n : ℕ) : Set (Sample n) :=
  {ω | ∀ x : Fin (mParam n),
    ((Finset.univ.filter fun u : Fin n ↦ ω.piR u = x).card : ℝ) ≤
      2 * (n : ℝ) / (mParam n : ℝ)}

/-- Event $\mathcal{F}_B$: every fiber $|\pi_B^{-1}(x)|$ has size at most $2 n / m$. -/
def eventFB (n : ℕ) : Set (Sample n) :=
  {ω | ∀ x : Fin (mParam n),
    ((Finset.univ.filter fun u : Fin n ↦ ω.piB u = x).card : ℝ) ≤
      2 * (n : ℝ) / (mParam n : ℝ)}

/-- Event $\mathcal{E}(\varepsilon)$: for every $\lceil \varepsilon n \rceil$-pairing $P$ in $[n]$,
at least one of $\pi_R$ and $\pi_B$ is $\varepsilon$-respectful of $P$. -/
def eventE (n : ℕ) (ε : ℝ) : Set (Sample n) :=
  {ω | ∀ P : Finset (Fin n × Fin n), IsPairing P (Nat.ceil (ε * (n : ℝ))) →
    IsRespectful ω.piR P ε ∨ IsRespectful ω.piB P ε}

/-- Event $\mathcal{T}_R$: every edge of $H_R^*$ lies in at most $20 \log m$ triangles of $H_R^*$.
-/
def eventTR (n : ℕ) : Set (Sample n) :=
  {ω | let _ := Classical.decRel ω.hStarR.Adj
    ∀ u v : Fin (mParam n), ω.hStarR.Adj u v →
      ((Finset.univ.filter fun w : Fin (mParam n) ↦
        ω.hStarR.Adj u w ∧ ω.hStarR.Adj v w).card : ℝ) ≤ 20 * Real.log (mParam n : ℝ)}

/-- Event $\mathcal{T}_B$: every edge of $H_B^*$ lies in at most $20 \log m$ triangles of $H_B^*$.
-/
def eventTB (n : ℕ) : Set (Sample n) :=
  {ω | let _ := Classical.decRel ω.hStarB.Adj
    ∀ u v : Fin (mParam n), ω.hStarB.Adj u v →
      ((Finset.univ.filter fun w : Fin (mParam n) ↦
        ω.hStarB.Adj u w ∧ ω.hStarB.Adj v w).card : ℝ) ≤ 20 * Real.log (mParam n : ℝ)}

lemma eventDR_def (n : ℕ) :
    eventDR n = {ω | let _ := Classical.decRel ω.hR.Adj
      (ω.hR.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ)} := by
  rfl

lemma eventDB_def (n : ℕ) :
    eventDB n = {ω | let _ := Classical.decRel ω.hB.Adj
      (ω.hB.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ)} := by
  rfl

lemma eventFR_def (n : ℕ) :
    eventFR n = {ω | ∀ x : Fin (mParam n),
      ((Finset.univ.filter fun u : Fin n ↦ ω.piR u = x).card : ℝ) ≤
        2 * (n : ℝ) / (mParam n : ℝ)} := by
  rfl

lemma eventFB_def (n : ℕ) :
    eventFB n = {ω | ∀ x : Fin (mParam n),
      ((Finset.univ.filter fun u : Fin n ↦ ω.piB u = x).card : ℝ) ≤
        2 * (n : ℝ) / (mParam n : ℝ)} := by
  rfl

lemma eventE_def (n : ℕ) (ε : ℝ) :
    eventE n ε = {ω | ∀ P : Finset (Fin n × Fin n), IsPairing P (Nat.ceil (ε * (n : ℝ))) →
      IsRespectful ω.piR P ε ∨ IsRespectful ω.piB P ε} := by
  rfl

lemma eventTR_def (n : ℕ) :
    eventTR n = {ω | let _ := Classical.decRel ω.hStarR.Adj
      ∀ u v : Fin (mParam n), ω.hStarR.Adj u v →
        ((Finset.univ.filter fun w : Fin (mParam n) ↦
          ω.hStarR.Adj u w ∧ ω.hStarR.Adj v w).card : ℝ) ≤ 20 * Real.log (mParam n : ℝ)} := by
  rfl

lemma eventTB_def (n : ℕ) :
    eventTB n = {ω | let _ := Classical.decRel ω.hStarB.Adj
      ∀ u v : Fin (mParam n), ω.hStarB.Adj u v →
        ((Finset.univ.filter fun w : Fin (mParam n) ↦
          ω.hStarB.Adj u w ∧ ω.hStarB.Adj v w).card : ℝ) ≤ 20 * Real.log (mParam n : ℝ)} := by
  rfl

@[simp, grind =]
lemma mem_eventDR {n : ℕ} {ω : Sample n} :
    ω ∈ eventDR n ↔
      (let _ := Classical.decRel ω.hR.Adj;
        (ω.hR.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ)) :=
  Iff.rfl

@[simp, grind =]
lemma mem_eventDB {n : ℕ} {ω : Sample n} :
    ω ∈ eventDB n ↔
      (let _ := Classical.decRel ω.hB.Adj;
        (ω.hB.maxDegree : ℝ) ≤ 2 * pParam n * (mParam n : ℝ)) :=
  Iff.rfl

@[simp, grind =]
lemma mem_eventFR {n : ℕ} {ω : Sample n} :
    ω ∈ eventFR n ↔ ∀ x : Fin (mParam n),
      ((Finset.univ.filter fun u : Fin n ↦ ω.piR u = x).card : ℝ) ≤
        2 * (n : ℝ) / (mParam n : ℝ) :=
  Iff.rfl

@[simp, grind =]
lemma mem_eventFB {n : ℕ} {ω : Sample n} :
    ω ∈ eventFB n ↔ ∀ x : Fin (mParam n),
      ((Finset.univ.filter fun u : Fin n ↦ ω.piB u = x).card : ℝ) ≤
        2 * (n : ℝ) / (mParam n : ℝ) :=
  Iff.rfl

@[simp, grind =]
lemma mem_eventE {n : ℕ} {ε : ℝ} {ω : Sample n} :
    ω ∈ eventE n ε ↔ ∀ P : Finset (Fin n × Fin n), IsPairing P (Nat.ceil (ε * (n : ℝ))) →
      IsRespectful ω.piR P ε ∨ IsRespectful ω.piB P ε :=
  Iff.rfl

@[simp, grind =]
lemma mem_eventTR {n : ℕ} {ω : Sample n} :
    ω ∈ eventTR n ↔
      (let _ := Classical.decRel ω.hStarR.Adj;
        ∀ u v : Fin (mParam n), ω.hStarR.Adj u v →
          ((Finset.univ.filter fun w : Fin (mParam n) ↦
            ω.hStarR.Adj u w ∧ ω.hStarR.Adj v w).card : ℝ) ≤ 20 * Real.log (mParam n : ℝ)) :=
  Iff.rfl

@[simp, grind =]
lemma mem_eventTB {n : ℕ} {ω : Sample n} :
    ω ∈ eventTB n ↔
      (let _ := Classical.decRel ω.hStarB.Adj;
        ∀ u v : Fin (mParam n), ω.hStarB.Adj u v →
          ((Finset.univ.filter fun w : Fin (mParam n) ↦
            ω.hStarB.Adj u w ∧ ω.hStarB.Adj v w).card : ℝ) ≤ 20 * Real.log (mParam n : ℝ)) :=
  Iff.rfl

@[simp, grind =]
lemma swapRB_preimage_eventDR (n : ℕ) : Sample.swapRB ⁻¹' eventDR n = eventDB n := by
  classical
  ext ω
  simp only [Set.mem_preimage, mem_eventDR, mem_eventDB]
  rw [maxDegree_eq_of_eq (Sample.swapRB_hR ω) _ _]

@[simp, grind =]
lemma swapRB_preimage_eventDB (n : ℕ) : Sample.swapRB ⁻¹' eventDB n = eventDR n := by
  classical
  ext ω
  simp only [Set.mem_preimage, mem_eventDB, mem_eventDR]
  rw [maxDegree_eq_of_eq (Sample.swapRB_hB ω) _ _]

@[simp, grind =]
lemma swapRB_preimage_eventFR (n : ℕ) : Sample.swapRB ⁻¹' eventFR n = eventFB n := by
  ext ω; simp

@[simp, grind =]
lemma swapRB_preimage_eventFB (n : ℕ) : Sample.swapRB ⁻¹' eventFB n = eventFR n := by
  ext ω; simp

@[simp, grind =]
lemma swapRB_preimage_eventTR (n : ℕ) : Sample.swapRB ⁻¹' eventTR n = eventTB n := by
  ext ω
  simp only [Set.mem_preimage, mem_eventTR, mem_eventTB]
  rw [Sample.swapRB_hStarR]

@[simp, grind =]
lemma swapRB_preimage_eventTB (n : ℕ) : Sample.swapRB ⁻¹' eventTB n = eventTR n := by
  ext ω
  simp only [Set.mem_preimage, mem_eventTB, mem_eventTR]
  rw [Sample.swapRB_hStarB]

@[simp, grind =]
lemma swapRB_preimage_eventE (n : ℕ) (ε : ℝ) : Sample.swapRB ⁻¹' eventE n ε = eventE n ε := by
  ext ω
  simp only [Set.mem_preimage, mem_eventE, Sample.swapRB_piR, Sample.swapRB_piB]
  constructor
  · intro h P hP; exact (h P hP).symm
  · intro h P hP; exact (h P hP).symm

/-- Probability of `(eventDB n)ᶜ` equals that of `(eventDR n)ᶜ` by `R ↔ B` symmetry. -/
lemma measureReal_compl_eventDB_eq {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).real (eventDB n)ᶜ = (sampleMeasure n).real (eventDR n)ᶜ := by
  have hpre : (eventDB n)ᶜ = Sample.swapRB ⁻¹' (eventDR n)ᶜ := by
    ext ω; simp
  rw [hpre, (measurePreserving_swapRB hn).measureReal_preimage
    (Set.toFinite _ |>.measurableSet.nullMeasurableSet)]

/-- Probability of `(eventFB n)ᶜ` equals that of `(eventFR n)ᶜ` by `R ↔ B` symmetry. -/
lemma measureReal_compl_eventFB_eq {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).real (eventFB n)ᶜ = (sampleMeasure n).real (eventFR n)ᶜ := by
  have hpre : (eventFB n)ᶜ = Sample.swapRB ⁻¹' (eventFR n)ᶜ := by
    ext ω; simp
  rw [hpre, (measurePreserving_swapRB hn).measureReal_preimage
    (Set.toFinite _ |>.measurableSet.nullMeasurableSet)]

/-- Probability of `(eventTB n)ᶜ` equals that of `(eventTR n)ᶜ` by `R ↔ B` symmetry. -/
lemma measureReal_compl_eventTB_eq {n : ℕ} (hn : 3 ≤ n) :
    (sampleMeasure n).real (eventTB n)ᶜ = (sampleMeasure n).real (eventTR n)ᶜ := by
  have hpre : (eventTB n)ᶜ = Sample.swapRB ⁻¹' (eventTR n)ᶜ := by
    ext ω; simp
  rw [hpre, (measurePreserving_swapRB hn).measureReal_preimage
    (Set.toFinite _ |>.measurableSet.nullMeasurableSet)]

end SampleMeasureAndEvents

end Papers.arxiv_2512_20392
