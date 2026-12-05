module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Songyu Liu, Ioannis
   Panageas, "Exact Learning of Weighted Graphs Using Composite Queries", arXiv:2511.14882,
   https://arxiv.org/abs/2511.14882, DOI: https://doi.org/10.1007/978-3-031-98740-3_8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Card
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcritical Edge Percolation and Largest Connected Components

Formalization of the subcritical component-size bounds in Section 3.3 of Michael T. Goodrich,
Songyu Liu, and Ioannis Panageas, *"Exact Learning of Weighted Graphs Using Composite Queries"*
(arXiv:2511.14882):

- **Lemma `lem:largest` (`main.tex:800-822`)**: On any graph sequence of maximum degree `≤ D` with
  independent edge-retention probability `p` satisfying `D * p ≤ c ∈ (0, 1)`, asymptotically
  almost surely every connected component has `O(log n)` vertices (`largest_component_O_log_aas`,
  via the non-asymptotic bound `percolation_largest_component_prob_ge`).
- **Lemma (Part of Theorem 5.4 in Janson et al. 2000, `main.tex:795-798`)**: In the binomial
  random graph `G(Fin n, p)` (`SimpleGraph.binomialRandom`), if `n * p ≤ c ∈ (0, 1)`, then
  asymptotically almost surely every connected component has `O(log n)` vertices
  (`binomialRandom_largest_component_O_log_aas`).
-/

public section

namespace Papers.arxiv_2511_14882

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology

/-! ### Bernoulli Edge Percolation Model -/

/-- Bernoulli `PMF Bool` with success probability `p ∈ [0, 1]`. -/
public noncomputable def bernPMF (p : I) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
    (by
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]
      simp)

/-- Value of `bernPMF p` on `true`. -/
public theorem bernPMF_true (p : I) : bernPMF p true = ENNReal.ofReal (p : ℝ) := by
  simp [bernPMF]

/-- Value of `bernPMF p` on `false`. -/
public theorem bernPMF_false (p : I) : bernPMF p false = ENNReal.ofReal (1 - (p : ℝ)) := by
  simp [bernPMF]

private theorem pmf_toOuterMeasure_univ {α : Type*} (q : PMF α) :
    q.toOuterMeasure Set.univ = 1 := by
  simp [PMF.toOuterMeasure_apply, q.tsum_coe]

private theorem pmf_toOuterMeasure_le_one {α : Type*} (q : PMF α) (s : Set α) :
    q.toOuterMeasure s ≤ 1 :=
  (OuterMeasure.mono q.toOuterMeasure (Set.subset_univ s)).trans_eq (pmf_toOuterMeasure_univ q)

/-- Number of `true` entries in a Boolean tuple. -/
public def countTrue {ι : Type*} [Fintype ι] (ω : ι → Bool) : ℕ :=
  ∑ i : ι, if ω i then 1 else 0

/-- Size of the connected component containing `v` in a simple graph `H`. -/
public noncomputable def componentCard {V : Type*} (H : SimpleGraph V) (v : V) : ℕ :=
  Set.ncard {u : V | H.Reachable v u}

/-- On a finite vertex type, `componentCard H v` equals the cardinality of the filtered `Finset`
of vertices reachable from `v`. -/
public theorem componentCard_eq_card_filter {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V)
    [DecidablePred (H.Reachable v)] :
    componentCard H v = (Finset.univ.filter (fun u => H.Reachable v u)).card := by
  unfold componentCard
  rw [Set.ncard_eq_toFinset_card' {u : V | H.Reachable v u}]
  congr 1
  ext u
  simp

/-- Simple graph obtained by retaining those edges `e ∈ E` (assumed non-diagonal) where
`ω ⟨e, _⟩ = true`. -/
public def subgraphOfEdges {V : Type*} (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (ω : E → Bool) : SimpleGraph V where
  Adj u v := ∃ h : s(u, v) ∈ E, ω ⟨s(u, v), h⟩ = true
  symm := ⟨fun u v ⟨h, hω⟩ => by
    have h' : s(v, u) ∈ E := by rwa [Sym2.eq_swap]
    refine ⟨h', ?_⟩
    have hsub : (⟨s(v, u), h'⟩ : E) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [hsub]⟩
  loopless := ⟨fun u ⟨h, _⟩ => hE s(u, u) h (Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- Independent Bernoulli edge-percolation distribution on `G.edgeFinset` with retention
probability `p`. -/
public noncomputable def edgePercolationPMF {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : I) : PMF (G.edgeFinset → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : G.edgeFinset => bernPMF p)

/-- The measure induced by `edgePercolationPMF G p` is the product of coordinate Bernoulli
measures on `G.edgeFinset`. -/
public theorem toMeasure_edgePercolationPMF {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : I) :
    (edgePercolationPMF G p).toMeasure =
      Measure.pi (fun _ : G.edgeFinset => (bernPMF p).toMeasure) := by
  unfold edgePercolationPMF
  exact Cslib.Probability.PMF.toMeasure_pi (fun _ : G.edgeFinset => bernPMF p)

/-- Retained subgraph of `G` under an edge-indicator configuration `ω : G.edgeFinset → Bool`. -/
public def retainedGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : G.edgeFinset → Bool) : SimpleGraph V :=
  subgraphOfEdges G.edgeFinset
    (fun _ he => G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)) ω

/-- Adjacency characterization for `retainedGraph G ω`. -/
public theorem retainedGraph_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : G.edgeFinset → Bool) (u v : V) :
    (retainedGraph G ω).Adj u v ↔
      ∃ h : s(u, v) ∈ G.edgeFinset, ω ⟨s(u, v), h⟩ = true := Iff.rfl

/-- `retainedGraph G ω` is always a subgraph of `G`. -/
public theorem retainedGraph_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : G.edgeFinset → Bool) :
    retainedGraph G ω ≤ G := by
  intro u v ⟨h, _⟩
  exact G.mem_edgeFinset.mp h

/-! ### Splitting and Padding Independent Bernoulli Products -/

private theorem pi_equiv_sum {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    {γ : Type*} [Finite γ] (q : PMF γ) (e : ι ≃ α ⊕ β) :
    Cslib.Probability.PMF.pi (fun _ : ι => q) =
      (Cslib.Probability.PMF.pi (fun _ : α => q)).bind (fun f =>
        (Cslib.Probability.PMF.pi (fun _ : β => q)).map (fun g => Sum.elim f g ∘ e)) := by
  classical
  ext ω
  simp only [PMF.bind_apply, PMF.map_apply, Cslib.Probability.PMF.pi_apply]
  let f0 : α → γ := fun a => ω (e.symm (Sum.inl a))
  let g0 : β → γ := fun b => ω (e.symm (Sum.inr b))
  have hiff : ∀ (f : α → γ) (g : β → γ),
      (ω = Sum.elim f g ∘ e) ↔ (f = f0 ∧ g = g0) := by
    intro f g
    constructor
    · intro h
      refine ⟨funext fun a => ?_, funext fun b => ?_⟩
      · have := congrFun h (e.symm (Sum.inl a))
        simpa [f0] using this.symm
      · have := congrFun h (e.symm (Sum.inr b))
        simpa [g0] using this.symm
    · rintro ⟨rfl, rfl⟩
      funext i
      cases h : e i with
      | inl a =>
        have hi : e.symm (Sum.inl a) = i := by rw [← h]; exact e.symm_apply_apply i
        simp [f0, h, hi]
      | inr b =>
        have hi : e.symm (Sum.inr b) = i := by rw [← h]; exact e.symm_apply_apply i
        simp [g0, h, hi]
  symm
  rw [tsum_eq_single f0]
  · rw [tsum_eq_single g0]
    · rw [ite_eq_left ((hiff f0 g0).mpr ⟨rfl, rfl⟩)]
      have hprod : (∏ i : ι, q (ω i)) = ∏ s : α ⊕ β, q (ω (e.symm s)) := by
        refine Fintype.prod_equiv e (fun i => q (ω i)) (fun s => q (ω (e.symm s))) ?_
        intro i
        rw [e.symm_apply_apply]
      rw [hprod, Fintype.prod_sum_type]
    · intro g hg
      rw [ite_eq_right (fun h => hg ((hiff f0 g).mp h).2)]
  · intro f hf
    exact mul_eq_zero_of_right _
      (tsum_eq_zero_iff.mpr fun g => ite_eq_right (fun h => hf ((hiff f g).mp h).1))

private theorem countTrue_sum_elim_comp {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ α ⊕ β) (f : α → Bool) (g : β → Bool) :
    countTrue (Sum.elim f g ∘ e) = countTrue f + countTrue g := by
  unfold countTrue
  have h := Fintype.sum_equiv e (fun i => if (Sum.elim f g ∘ e) i then 1 else 0)
    (fun s => if Sum.elim f g s then 1 else 0) (fun _ => rfl)
  rw [h, Fintype.sum_sum_type]
  rfl

private theorem pi_toOuterMeasure_equiv_sum {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (p : I) (e : ι ≃ α ⊕ β) (S : Set (ι → Bool)) :
    (Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p)).toOuterMeasure S =
      ∑' f : α → Bool, Cslib.Probability.PMF.pi (fun _ : α => bernPMF p) f *
        (Cslib.Probability.PMF.pi (fun _ : β => bernPMF p)).toOuterMeasure
          {g | Sum.elim f g ∘ e ∈ S} := by
  rw [pi_equiv_sum (bernPMF p) e]
  rw [PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun f => ?_
  rw [PMF.toOuterMeasure_map_apply]
  rfl

private theorem pi_tsum_monotone_le_fin {ι : Type*} [Fintype ι] {D : ℕ}
    (hcard : Fintype.card ι ≤ D) (p : I) {f : ℕ → ℝ≥0∞} (hf : Monotone f) :
    (∑' ω : ι → Bool, Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p) ω *
      f (countTrue ω)) ≤
      ∑' τ : Fin D → Bool, Cslib.Probability.PMF.pi (fun _ : Fin D => bernPMF p) τ *
        f (countTrue τ) := by
  classical
  have hcard' : Fintype.card (Fin D) = Fintype.card (ι ⊕ Fin (D - Fintype.card ι)) := by
    simp only [Fintype.card_fin, Fintype.card_sum]
    omega
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard'
  have hpi := pi_equiv_sum (bernPMF p) e
  have hrhs : (∑' τ : Fin D → Bool,
      Cslib.Probability.PMF.pi (fun _ : Fin D => bernPMF p) τ * f (countTrue τ)) =
      ∑' (a : ι → Bool), Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p) a *
        ∑' (b : Fin (D - Fintype.card ι) → Bool),
          Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p) b *
            f (countTrue a + countTrue b) := by
    rw [hpi]
    have h1 : ∀ τ : Fin D → Bool,
        ((Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p)).bind fun a =>
          (Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p)).map
            fun b => Sum.elim a b ∘ e) τ * f (countTrue τ) =
        ∑' a : ι → Bool, Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p) a *
          ∑' b : Fin (D - Fintype.card ι) → Bool,
            Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p) b *
              (if τ = Sum.elim a b ∘ e then f (countTrue τ) else 0) := by
      intro τ
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun a => ?_
      rw [PMF.map_apply, mul_assoc, ← ENNReal.tsum_mul_right]
      congr 1
      refine tsum_congr fun b => by split_ifs <;> simp
    have h1' : (∑' τ : Fin D → Bool,
        ((Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p)).bind fun a =>
          (Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p)).map
            fun b => Sum.elim a b ∘ e) τ * f (countTrue τ)) =
        ∑' τ : Fin D → Bool, ∑' a : ι → Bool, Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p) a *
          ∑' b : Fin (D - Fintype.card ι) → Bool,
            Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p) b *
              (if τ = Sum.elim a b ∘ e then f (countTrue τ) else 0) :=
      tsum_congr h1
    rw [h1']
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [tsum_comm]
    refine tsum_congr fun b => ?_
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [tsum_eq_single (Sum.elim a b ∘ e)]
    · rw [ite_eq_left rfl, countTrue_sum_elim_comp]
    · intro τ hτ
      rw [ite_eq_right hτ]
  rw [hrhs]
  refine tsum_le_tsum fun a => ?_
  have hsum1 : ∑' b : Fin (D - Fintype.card ι) → Bool,
      Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p) b = 1 :=
    (Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p)).tsum_coe
  calc Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p) a * f (countTrue a)
      = Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p) a * (1 * f (countTrue a)) := by
        rw [one_mul]
    _ = Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p) a *
          ∑' b : Fin (D - Fintype.card ι) → Bool,
            Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p) b *
              f (countTrue a) := by
        rw [← hsum1, ENNReal.tsum_mul_right]
    _ ≤ Cslib.Probability.PMF.pi (fun _ : ι => bernPMF p) a *
          ∑' b : Fin (D - Fintype.card ι) → Bool,
            Cslib.Probability.PMF.pi (fun _ : Fin (D - Fintype.card ι) => bernPMF p) b *
              f (countTrue a + countTrue b) := by
        gcongr
        exact hf (Nat.le_add_right _ _)

/-! ### BFS Exploration and Binomial Stochastic Domination -/

private noncomputable def reachFrom {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Q : Finset V) (ω : E → Bool) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => ∃ x ∈ Q, (subgraphOfEdges E hE ω).Reachable x w)

private theorem mem_reachFrom {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Q : Finset V) (ω : E → Bool) (w : V) :
    w ∈ reachFrom E hE Q ω ↔ ∃ x ∈ Q, (subgraphOfEdges E hE ω).Reachable x w := by
  classical
  unfold reachFrom
  simp

/-- Lifting a walk that avoids vertex `u` from `E` into `E \ E_u`. -/
private theorem reachable_sdiff_of_walk_not_mem {V : Type*} [DecidableEq V]
    {E E_u : Finset (Sym2 V)} {hE : ∀ e ∈ E, ¬ e.IsDiag}
    {hE_rest : ∀ e ∈ E \ E_u, ¬ e.IsDiag}
    {u : V} (hEu : ∀ e ∈ E, e ∈ E_u ↔ u ∈ e)
    {ω : E → Bool} {ω₂ : ↥(E \ E_u) → Bool}
    (hagree : ∀ e : ↥(E \ E_u), ω₂ e = ω ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
    {a b : V} (p : (subgraphOfEdges E hE ω).Walk a b) (hu : u ∉ p.support) :
    (subgraphOfEdges (E \ E_u) hE_rest ω₂).Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hu
    have hu_y : u ≠ y := fun h => hu.2 (h ▸ rest.start_mem_support)
    rcases hxy with ⟨hmem, htrue⟩
    have hnotEu : s(x, y) ∉ E_u := by
      rw [hEu s(x, y) hmem]
      simp [Sym2.mem_iff, hu.1, hu_y]
    have hmem' : s(x, y) ∈ E \ E_u := Finset.mem_sdiff.mpr ⟨hmem, hnotEu⟩
    have hxy' : (subgraphOfEdges (E \ E_u) hE_rest ω₂).Adj x y := by
      refine ⟨hmem', ?_⟩
      rw [hagree ⟨s(x, y), hmem'⟩]
      exact htrue
    exact (SimpleGraph.Adj.reachable hxy').trans (ih hu.2)

/-- Inductive BFS stochastic domination: the tail probability that `reachFrom E Q ω` has at least
`r` vertices is bounded above by the tail probability of `q + Bin(r * D, p)` reaching `r`. -/
private theorem percolation_reachFrom_card_ge_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (p : I) :
    ∀ (r q : ℕ) (S Q : Finset V) (E : Finset (Sym2 V))
      (_ : E ⊆ G.edgeFinset) (hE : ∀ e ∈ E, ¬ e.IsDiag),
      Disjoint S Q →
      Q.card ≤ q →
      (∀ e ∈ E, ∀ x ∈ S, x ∉ e) →
      (Cslib.Probability.PMF.pi (fun _ : E => bernPMF p)).toOuterMeasure
          {ω | r ≤ (reachFrom E hE Q ω).card} ≤
        (Cslib.Probability.PMF.pi (fun _ : Fin (r * D) => bernPMF p)).toOuterMeasure
          {τ | r ≤ q + countTrue τ} := by
  classical
  intro r
  induction r with
  | zero =>
    intro q S Q E _ hE _ _ _
    have h1 : {ω : E → Bool | 0 ≤ (reachFrom E hE Q ω).card} = Set.univ := by
      ext ω; simp
    have h2 : {τ : Fin (0 * D) → Bool | 0 ≤ q + countTrue τ} = Set.univ := by
      ext τ; simp
    rw [h1, h2, pmf_toOuterMeasure_univ, pmf_toOuterMeasure_univ]
  | succ r ih =>
    intro q S Q E hEsub hE hdisj hQq hS
    by_cases hQne : Q.Nonempty
    · obtain ⟨u, huQ⟩ := hQne
      have hq1 : 1 ≤ q := (Finset.one_le_card.mpr ⟨u, huQ⟩).trans hQq
      set E_u : Finset (Sym2 V) := E.filter (fun e => u ∈ e)
      set E_rest : Finset (Sym2 V) := E \ E_u
      have hEu_sub : E_u ⊆ E := Finset.filter_subset _ E
      have hEr_sub : E_rest ⊆ E := Finset.sdiff_subset
      have hEr_subG : E_rest ⊆ G.edgeFinset := hEr_sub.trans hEsub
      have hEr_diag : ∀ e ∈ E_rest, ¬ e.IsDiag := fun e he => hE e (hEr_sub he)
      -- Cardinality bound `E_u.card ≤ G.degree u ≤ D`.
      have hEu_card : Fintype.card E_u ≤ D := by
        rw [Fintype.card_coe]
        have hsub_inc : E_u ⊆ G.incidenceFinset u := by
          intro e he
          have ⟨heE, hue⟩ := Finset.mem_filter.mp he
          exact G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp (hEsub heE), hue⟩
        exact (Finset.card_le_card hsub_inc).trans
          ((G.card_incidenceFinset_eq_degree u).le.trans (hD u))
      -- Equivalence `E ≃ E_u ⊕ E_rest`.
      let eSplit : E ≃ E_u ⊕ E_rest :=
        { toFun := fun e =>
            if h : e.1 ∈ E_u then Sum.inl ⟨e.1, h⟩
            else Sum.inr ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
          invFun := Sum.elim (fun e => ⟨e.1, hEu_sub e.2⟩) (fun e => ⟨e.1, hEr_sub e.2⟩)
          left_inv := fun e => by
            by_cases h : e.1 ∈ E_u <;> simp [h]
          right_inv := fun s => by
            cases s with
            | inl a => simp [a.2]
            | inr b =>
              have hnot : b.1 ∉ E_u := (Finset.mem_sdiff.mp b.2).2
              simp [hnot] }
      -- For each reveal `ω₁ : E_u → Bool`, define the updated frontier `Q' ω₁`.
      let Nopen (ω₁ : E_u → Bool) : Finset V :=
        Finset.univ.filter (fun w => w ≠ u ∧ w ∉ Q ∧
          ∃ h : s(u, w) ∈ E_u, ω₁ ⟨s(u, w), h⟩ = true)
      let Q' (ω₁ : E_u → Bool) : Finset V := (Q.erase u) ∪ Nopen ω₁
      -- Disjointness `(insert u S)` and `Q' ω₁`.
      have hdisj' : ∀ ω₁ : E_u → Bool, Disjoint (insert u S) (Q' ω₁) := by
        intro ω₁
        rw [Finset.disjoint_left]
        intro x hx hxQ'
        rw [Finset.mem_union] at hxQ'
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxS
        · rcases hxQ' with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact (Finset.mem_filter.mp h2).2.1 rfl
        · rcases hxQ' with h1 | h2
          · exact Finset.disjoint_left.mp hdisj hxS (Finset.mem_erase.mp h1).2
          · obtain ⟨-, -, -, hmem, -⟩ := Finset.mem_filter.mp h2
            exact hS s(u, x) (hEu_sub hmem) x hxS (Sym2.mem_mk_right u x)
      -- No edge in `E_rest` touches `insert u S`.
      have hS' : ∀ e ∈ E_rest, ∀ x ∈ insert u S, x ∉ e := by
        intro e he x hx
        rw [Finset.mem_sdiff] at he
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxS
        · intro hue
          exact he.2 (Finset.mem_filter.mpr ⟨he.1, hue⟩)
        · exact hS e he.1 x hxS
      -- Key inclusion: `reachFrom E Q (glue ω₁ ω₂) ⊆ insert u (reachFrom E_rest (Q' ω₁) ω₂)`.
      have hreach_sub : ∀ (ω₁ : E_u → Bool) (ω₂ : E_rest → Bool),
          reachFrom E hE Q (Sum.elim ω₁ ω₂ ∘ eSplit) ⊆
            insert u (reachFrom E_rest hEr_diag (Q' ω₁) ω₂) := by
        intro ω₁ ω₂ w hw
        rw [Finset.mem_insert]
        by_cases hwu : w = u
        · exact Or.inl hwu
        · right
          rw [mem_reachFrom] at hw ⊢
          obtain ⟨x, hxQ, hreach⟩ := hw
          obtain ⟨p⟩ := hreach
          let pPath := p.toPath
          have hagree : ∀ e : E_rest,
              ω₂ e = (Sum.elim ω₁ ω₂ ∘ eSplit) ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ := by
            intro e
            have hnot : e.1 ∉ E_u := (Finset.mem_sdiff.mp e.2).2
            simp [eSplit, hnot]
          have hEu_iff : ∀ e ∈ E, e ∈ E_u ↔ u ∈ e := fun e he => by
            simp [E_u, he]
          by_cases hu_mem : u ∈ pPath.1.support
          · let tail := pPath.1.dropUntil u hu_mem
            have htail_path : tail.IsPath := pPath.2.dropUntil hu_mem
            cases htail : tail with
            | nil => exact absurd rfl hwu
            | @cons _ v _ huv rest =>
              have hu_not_rest : u ∉ rest.support := by
                have hnd := htail_path.support_nodup
                rw [htail, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1
              have hv_ne_u : v ≠ u := fun h => hu_not_rest (h ▸ rest.start_mem_support)
              have hvQ' : v ∈ Q' ω₁ := by
                rcases huv with ⟨hmemE, htrue⟩
                have hmemEu : s(u, v) ∈ E_u :=
                  Finset.mem_filter.mpr ⟨hmemE, Sym2.mem_mk_left u v⟩
                have hω1 : ω₁ ⟨s(u, v), hmemEu⟩ = true := by
                  simpa [eSplit, hmemEu] using htrue
                by_cases hvQ : v ∈ Q
                · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne_u, hvQ⟩)
                · exact Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ne_u, hvQ, hmemEu, hω1⟩)
              exact ⟨v, hvQ', reachable_sdiff_of_walk_not_mem hEu_iff hagree rest hu_not_rest⟩
          · have hx_ne_u : x ≠ u := fun h => hu_mem (h ▸ pPath.1.start_mem_support)
            have hxQ' : x ∈ Q' ω₁ :=
              Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hx_ne_u, hxQ⟩)
            exact ⟨x, hxQ', reachable_sdiff_of_walk_not_mem hEu_iff hagree pPath.1 hu_mem⟩
      -- Cardinality bound on `Q' ω₁`.
      have hQ'_card : ∀ ω₁ : E_u → Bool, (Q' ω₁).card ≤ q - 1 + countTrue ω₁ := by
        intro ω₁
        have hNopen_le : (Nopen ω₁).card ≤ countTrue ω₁ := by
          set Etrue : Finset (Sym2 V) :=
            E_u.filter (fun e => ∃ h : e ∈ E_u, ω₁ ⟨e, h⟩ = true)
          have hcard_eq : Etrue.card = countTrue ω₁ := by
            have hct : countTrue ω₁ = (Finset.univ.filter (fun e : E_u => ω₁ e = true)).card := by
              unfold countTrue
              rw [Finset.card_filter]
            rw [hct]
            refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).1⟩) ?_ ?_ ?_
            · intro e he
              obtain ⟨heEu, hmem, ht⟩ := Finset.mem_filter.mp he
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
            · intro e₁ _ e₂ _ h
              exact congrArg Subtype.val h
            · intro e he
              have ht := (Finset.mem_filter.mp he).2
              exact ⟨e.1, Finset.mem_filter.mpr ⟨e.2, e.2, ht⟩, rfl⟩
          rw [← hcard_eq]
          refine Finset.card_le_card_of_injOn (fun w => s(u, w)) ?_ ?_
          · intro w hw
            obtain ⟨-, -, -, hmem, htrue⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hmem, hmem, htrue⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have hw2_ne : w₂ ≠ u := (Finset.mem_filter.mp hw₂).2.1
            rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · exact absurd h.symm hw2_ne
        have herase : (Q.erase u).card = Q.card - 1 := Finset.card_erase_of_mem huQ
        have hunion : (Q' ω₁).card ≤ (Q.erase u).card + (Nopen ω₁).card :=
          Finset.card_union_le _ _
        omega
      -- Monotonicity of the inductive RHS as a function of `k = countTrue ω₁`.
      let rhsTail (k : ℕ) : ℝ≥0∞ :=
        (Cslib.Probability.PMF.pi (fun _ : Fin (r * D) => bernPMF p)).toOuterMeasure
          {τ₂ | r ≤ (q - 1 + k) + countTrue τ₂}
      have hrhs_mono : Monotone rhsTail := by
        intro a b hab
        refine OuterMeasure.mono _ fun τ₂ hτ₂ => ?_
        simp only [Set.mem_ofPred_eq] at hτ₂ ⊢
        omega
      -- Equivalence `Fin ((r + 1) * D) ≃ Fin D ⊕ Fin (r * D)`.
      have hfin_card : Fintype.card (Fin ((r + 1) * D)) = Fintype.card (Fin D ⊕ Fin (r * D)) := by
        simp only [Fintype.card_fin, Fintype.card_sum]
        ring
      obtain ⟨eFin⟩ := Fintype.card_eq.mp hfin_card
      -- Assemble the chain of inequalities.
      calc (Cslib.Probability.PMF.pi (fun _ : E => bernPMF p)).toOuterMeasure
              {ω | r + 1 ≤ (reachFrom E hE Q ω).card}
          = ∑' ω₁ : E_u → Bool,
              Cslib.Probability.PMF.pi (fun _ : E_u => bernPMF p) ω₁ *
                (Cslib.Probability.PMF.pi (fun _ : E_rest => bernPMF p)).toOuterMeasure
                  {ω₂ | r + 1 ≤ (reachFrom E hE Q (Sum.elim ω₁ ω₂ ∘ eSplit)).card} :=
            pi_toOuterMeasure_equiv_sum p eSplit _
        _ ≤ ∑' ω₁ : E_u → Bool,
              Cslib.Probability.PMF.pi (fun _ : E_u => bernPMF p) ω₁ *
                (Cslib.Probability.PMF.pi (fun _ : E_rest => bernPMF p)).toOuterMeasure
                  {ω₂ | r ≤ (reachFrom E_rest hEr_diag (Q' ω₁) ω₂).card} := by
            refine tsum_le_tsum fun ω₁ => mul_le_mul_of_nonneg_left ?_ bot_le
            refine OuterMeasure.mono _ fun ω₂ hω₂ => ?_
            simp only [Set.mem_ofPred_eq] at hω₂ ⊢
            have hle := (Finset.card_le_card (hreach_sub ω₁ ω₂)).trans (Finset.card_insert_le _ _)
            omega
        _ ≤ ∑' ω₁ : E_u → Bool,
              Cslib.Probability.PMF.pi (fun _ : E_u => bernPMF p) ω₁ *
                rhsTail (countTrue ω₁) := by
            refine tsum_le_tsum fun ω₁ => ?_
            gcongr
            exact ih (q - 1 + countTrue ω₁) (insert u S) (Q' ω₁) E_rest hEr_subG hEr_diag
              (hdisj' ω₁) (hQ'_card ω₁) hS'
        _ ≤ ∑' τ₁ : Fin D → Bool,
              Cslib.Probability.PMF.pi (fun _ : Fin D => bernPMF p) τ₁ *
                rhsTail (countTrue τ₁) :=
            pi_tsum_monotone_le_fin hEu_card p hrhs_mono
        _ = (Cslib.Probability.PMF.pi (fun _ : Fin ((r + 1) * D) => bernPMF p)).toOuterMeasure
              {τ | r + 1 ≤ q + countTrue τ} := by
            rw [pi_toOuterMeasure_equiv_sum p eFin]
            refine tsum_congr fun τ₁ => ?_
            congr 1
            dsimp only [rhsTail]
            congr 1
            ext τ₂
            simp only [Set.mem_ofPred_eq, countTrue_sum_elim_comp]
            omega
    · have hQemp : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQne
      have hempty : {ω : E → Bool | r + 1 ≤ (reachFrom E hE Q ω).card} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hrc : reachFrom E hE Q ω = ∅ := by
          ext w
          simp [mem_reachFrom, hQemp]
        rw [hrc]
        simp
      rw [hempty]
      simp

/-- Stochastic domination of the connected component size of a fixed vertex `v` under Bernoulli
edge percolation on a graph of maximum degree `≤ D` by `1 + Bin(k * D, p)`. -/
public theorem percolation_comp_card_ge_le_binomial {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (p : I) (v : V) (k : ℕ) :
    (edgePercolationPMF G p).toOuterMeasure {ω | k ≤ componentCard (retainedGraph G ω) v} ≤
      (Cslib.Probability.PMF.pi (fun _ : Fin (k * D) => bernPMF p)).toOuterMeasure
        {τ | k ≤ 1 + countTrue τ} := by
  classical
  have hE : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag :=
    fun _ he => G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)
  have hbase := percolation_reachFrom_card_ge_le G hD p k 1 ∅ {v} G.edgeFinset
    Finset.Subset.rfl hE (Finset.disjoint_empty_left _) (by simp) (by simp)
  have hset : {ω : G.edgeFinset → Bool | k ≤ componentCard (retainedGraph G ω) v} =
      {ω : G.edgeFinset → Bool | k ≤ (reachFrom G.edgeFinset hE {v} ω).card} := by
    ext ω
    have heq : componentCard (retainedGraph G ω) v = (reachFrom G.edgeFinset hE {v} ω).card := by
      rw [componentCard_eq_card_filter]
      congr 1
      ext w
      rw [Finset.mem_filter, mem_reachFrom]
      simp [retainedGraph]
    simp [heq]
  rw [edgePercolationPMF, hset]
  exact hbase

/-! ### Chernoff Tail Bound and Non-Asymptotic Component Bound -/

/-- Upper-tail Chernoff bound for a single vertex's connected component under subcritical
percolation (`D * p ≤ c < 1`). -/
public theorem percolation_comp_card_ge_le_exp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (p : I) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hDp : (D : ℝ) * (p : ℝ) ≤ c)
    (v : V) {k : ℕ} (hk : 2 / (1 - c) ≤ (k : ℝ)) :
    (edgePercolationPMF G p).toOuterMeasure {ω | k ≤ componentCard (retainedGraph G ω) v} ≤
      ENNReal.ofReal (Real.exp (-((1 - c) ^ 2 * (k : ℝ) / 8))) := by
  have hdom := percolation_comp_card_ge_le_binomial G hD p v k
  let score : Fin (k * D) → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i b, b ∈ (bernPMF p).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean : ∑ i : Fin (k * D), ∑ b : Bool, ((bernPMF p) b).toReal * score i b ≤
      c * (k : ℝ) := by
    have hinner : ∀ i : Fin (k * D),
        ∑ b : Bool, ((bernPMF p) b).toReal * score i b = (p : ℝ) := by
      intro i
      rw [Fintype.sum_bool]
      simp [score, bernPMF_true, ENNReal.toReal_ofReal p.2.1]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (k : ℝ) * (D : ℝ) * (p : ℝ)
        = (k : ℝ) * ((D : ℝ) * (p : ℝ)) := by ring
      _ ≤ (k : ℝ) * c := mul_le_mul_of_nonneg_left hDp hk_nn
      _ = c * (k : ℝ) := by ring
  let δ : ℝ := (1 - c) / (2 * c)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
    (fun _ : Fin (k * D) => bernPMF p) score hscore hmean hδ0
  have hsub : {τ : Fin (k * D) → Bool | k ≤ 1 + countTrue τ} ⊆
      {τ : Fin (k * D) → Bool | (1 + δ) * (c * (k : ℝ)) ≤ ∑ i : Fin (k * D), score i (τ i)} := by
    intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    have hct_eq : ∑ i : Fin (k * D), score i (τ i) = (countTrue τ : ℝ) := by
      unfold countTrue
      push_cast
      refine Finset.sum_congr rfl fun i _ => by cases τ i <;> simp [score]
    rw [hct_eq]
    have hτr : (k : ℝ) ≤ 1 + (countTrue τ : ℝ) := by exact_mod_cast hτ
    have h1 : 1 ≤ (1 - c) * (k : ℝ) / 2 := by
      have h1mc : 0 < 1 - c := by linarith
      have := (div_le_iff₀ h1mc).mp hk
      linarith
    have h2 : (1 + δ) * (c * (k : ℝ)) = c * (k : ℝ) + (1 - c) * (k : ℝ) / 2 := by
      dsimp only [δ]; field_simp
    linarith
  have hexp_le : Real.exp (-(δ ^ 2 * (c * (k : ℝ)) / (2 + δ))) ≤
      Real.exp (-((1 - c) ^ 2 * (k : ℝ) / 8)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hratio : δ ^ 2 * (c * (k : ℝ)) / (2 + δ) =
        (1 - c) ^ 2 * (k : ℝ) / (2 * (3 * c + 1)) := by
      dsimp only [δ]
      have hdenom : (0 : ℝ) < 2 + (1 - c) / (2 * c) := by positivity
      have h3c : (0 : ℝ) < 3 * c + 1 := by linarith
      field_simp
      ring
    rw [hratio]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hne_top :
      (Cslib.Probability.PMF.pi (fun _ : Fin (k * D) => bernPMF p)).toOuterMeasure
        {τ | k ≤ 1 + countTrue τ} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
  have htoReal :
      ((Cslib.Probability.PMF.pi (fun _ : Fin (k * D) => bernPMF p)).toOuterMeasure
        {τ | k ≤ 1 + countTrue τ}).toReal ≤
        Real.exp (-((1 - c) ^ 2 * (k : ℝ) / 8)) := by
    have hmono := OuterMeasure.mono
      (Cslib.Probability.PMF.pi (fun _ : Fin (k * D) => bernPMF p)).toOuterMeasure hsub
    have hne_top2 :
        (Cslib.Probability.PMF.pi (fun _ : Fin (k * D) => bernPMF p)).toOuterMeasure
          {τ | (1 + δ) * (c * (k : ℝ)) ≤ ∑ i : Fin (k * D), score i (τ i)} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    exact ((ENNReal.toReal_le_toReal hne_top hne_top2).mpr hmono).trans (hch.trans hexp_le)
  calc (edgePercolationPMF G p).toOuterMeasure {ω | k ≤ componentCard (retainedGraph G ω) v}
      ≤ (Cslib.Probability.PMF.pi (fun _ : Fin (k * D) => bernPMF p)).toOuterMeasure
          {τ | k ≤ 1 + countTrue τ} := hdom
    _ = ENNReal.ofReal
          ((Cslib.Probability.PMF.pi (fun _ : Fin (k * D) => bernPMF p)).toOuterMeasure
            {τ | k ≤ 1 + countTrue τ}).toReal := (ENNReal.ofReal_toReal hne_top).symm
    _ ≤ ENNReal.ofReal (Real.exp (-((1 - c) ^ 2 * (k : ℝ) / 8))) :=
        ENNReal.ofReal_le_ofReal htoReal

/-- Non-asymptotic largest-component bound for subcritical Bernoulli edge percolation: if
`D * p ≤ c ∈ (0, 1)` and `3 ≤ |V|`, then with probability at least `1 - 1 / |V|`, every connected
component of the retained subgraph has at most `(16 / (1 - c)^2) * log |V|` vertices. -/
public theorem percolation_largest_component_prob_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (p : I) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hDp : (D : ℝ) * (p : ℝ) ≤ c)
    (hN : 3 ≤ Fintype.card V) :
    1 - ENNReal.ofReal (1 / (Fintype.card V : ℝ)) ≤
      (edgePercolationPMF G p).toOuterMeasure
        {ω | ∀ v : V, (componentCard (retainedGraph G ω) v : ℝ) ≤
          (16 / (1 - c) ^ 2) * Real.log (Fintype.card V : ℝ)} := by
  classical
  set N := Fintype.card V
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog1 : (1 : ℝ) < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hNpos]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  set M : ℝ := (16 / (1 - c) ^ 2) * Real.log (N : ℝ)
  set k : ℕ := ⌊M⌋₊ + 1
  have hM_lt_k : M < (k : ℝ) := by
    push_cast [k]
    exact Nat.lt_floor_add_one M
  have hk_ge : 2 / (1 - c) ≤ (k : ℝ) := by
    have h1mc_pos : 0 < 1 - c := by linarith
    have h1mc_lt1 : 1 - c < 1 := by linarith
    have hdiv_le : 2 / (1 - c) ≤ 16 / (1 - c) ^ 2 := by
      rw [div_le_div_iff₀ h1mc_pos (by positivity)]
      nlinarith
    have h16_le_M : 16 / (1 - c) ^ 2 ≤ M := by
      dsimp only [M]
      have hpos : 0 < 16 / (1 - c) ^ 2 := by positivity
      nlinarith
    linarith
  have hexp_le : Real.exp (-((1 - c) ^ 2 * (k : ℝ) / 8)) ≤ 1 / ((N : ℝ) ^ 2) := by
    have harg : 2 * Real.log (N : ℝ) ≤ (1 - c) ^ 2 * (k : ℝ) / 8 := by
      have h1mc_sq : (0 : ℝ) < (1 - c) ^ 2 := by positivity
      have hM_eq : (1 - c) ^ 2 * M / 8 = 2 * Real.log (N : ℝ) := by
        dsimp only [M]; field_simp; ring
      nlinarith
    calc Real.exp (-((1 - c) ^ 2 * (k : ℝ) / 8))
        ≤ Real.exp (-(2 * Real.log (N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (((N : ℝ) ^ 2)⁻¹)) := by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring_nf
      _ = ((N : ℝ) ^ 2)⁻¹ := Real.exp_log (by positivity)
      _ = 1 / ((N : ℝ) ^ 2) := (one_div _).symm
  -- Work with the discrete measure `toMeasure` under `MeasurableSpace := ⊤`.
  let _ : MeasurableSpace (G.edgeFinset → Bool) := ⊤
  set Good : Set (G.edgeFinset → Bool) :=
    {ω | ∀ v : V, (componentCard (retainedGraph G ω) v : ℝ) ≤ M}
  set Bad : Set (G.edgeFinset → Bool) := Goodᶜ
  have hbad_sub : Bad ⊆ ⋃ v : V, {ω | k ≤ componentCard (retainedGraph G ω) v} := by
    intro ω hω
    simp only [Bad, Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨v, hv⟩ := hω
    refine Set.mem_iUnion.mpr ⟨v, ?_⟩
    simp only [Set.mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    have hle_fl : componentCard (retainedGraph G ω) v ≤ ⌊M⌋₊ := by omega
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hle_M : (componentCard (retainedGraph G ω) v : ℝ) ≤ M :=
      (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le hM_nn)
    linarith
  have hbad_le : (edgePercolationPMF G p).toOuterMeasure Bad ≤ ENNReal.ofReal (1 / (N : ℝ)) := by
    have hunion :
        (edgePercolationPMF G p).toOuterMeasure
            (⋃ v : V, {ω | k ≤ componentCard (retainedGraph G ω) v}) ≤
          ∑ v : V, (edgePercolationPMF G p).toOuterMeasure
            {ω | k ≤ componentCard (retainedGraph G ω) v} := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top]
      have h1 := measure_iUnion_le (μ := (edgePercolationPMF G p).toMeasure)
        (fun v : V => {ω | k ≤ componentCard (retainedGraph G ω) v})
      rw [tsum_fintype] at h1
      simpa only [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top]
        using h1
    calc (edgePercolationPMF G p).toOuterMeasure Bad
        ≤ (edgePercolationPMF G p).toOuterMeasure
            (⋃ v : V, {ω | k ≤ componentCard (retainedGraph G ω) v}) :=
          OuterMeasure.mono _ hbad_sub
      _ ≤ ∑ v : V, (edgePercolationPMF G p).toOuterMeasure
            {ω | k ≤ componentCard (retainedGraph G ω) v} := hunion
      _ ≤ ∑ _v : V, ENNReal.ofReal (1 / ((N : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun v _ =>
            (percolation_comp_card_ge_le_exp G hD p hc0 hc1 hDp v hk_ge).trans
              (ENNReal.ofReal_le_ofReal hexp_le)
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (1 / ((N : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal (1 / (N : ℝ)) := by
          rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1
          field_simp
  -- Complement identity `1 = P(Good) + P(Bad)`.
  have hsum_eq : (edgePercolationPMF G p).toOuterMeasure Good +
      (edgePercolationPMF G p).toOuterMeasure Bad = 1 := by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top,
      ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top]
    have hunion : Good ∪ Bad = Set.univ := Set.union_compl_self Good
    rw [← measure_union disjoint_compl_right MeasurableSpace.measurableSet_top, hunion,
      measure_univ]
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = (edgePercolationPMF G p).toOuterMeasure Good +
        (edgePercolationPMF G p).toOuterMeasure Bad := hsum_eq.symm
    _ ≤ (edgePercolationPMF G p).toOuterMeasure Good + ENNReal.ofReal (1 / (N : ℝ)) := by
        gcongr

/-! ### Lemma `lem:largest` (`main.tex:800-822`) -/

/-- **Lemma `lem:largest` (`main.tex:800-822`)**: For any sequence of finite graphs `G n` on `V n`
with `|V n| → ∞` and maximum degree `≤ D n`, and independent edge-retention probabilities `p n`
satisfying `(D n : ℝ) * (p n : ℝ) ≤ c` for a constant `c ∈ (0, 1)`, asymptotically almost surely
every connected component of the retained subgraph has `O(log |V n|)` vertices. -/
public theorem largest_component_O_log_aas
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (D : ℕ → ℕ) (hD : ∀ n v, (G n).degree v ≤ D n)
    (p : ℕ → I) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hDp : ∀ n, (D n : ℝ) * (p n : ℝ) ≤ c)
    (hN_top : Tendsto (fun n => Fintype.card (V n)) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun n => (edgePercolationPMF (G n) (p n)).toOuterMeasure
        {ω | ∀ v : V n, (componentCard (retainedGraph (G n) ω) v : ℝ) ≤
          C * Real.log (Fintype.card (V n) : ℝ)})
      atTop (𝓝 1) := by
  refine ⟨16 / (1 - c) ^ 2, by positivity, ?_⟩
  have hlow_lim : Tendsto
      (fun n => (1 : ℝ≥0∞) - ENNReal.ofReal (1 / (Fintype.card (V n) : ℝ)))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun n => (1 : ℝ) / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hN_top
      exact tendsto_const_nhds.div_atTop hreal
    have hofReal : Tendsto (fun n => ENNReal.ofReal (1 / (Fintype.card (V n) : ℝ)))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hofReal
      (Or.inl ENNReal.one_ne_top)
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hN_top.eventually_ge_atTop 3] with n hN3
    exact percolation_largest_component_prob_ge (G n) (hD n) (p n) hc0 hc1 (hDp n) hN3
  · exact Eventually.of_forall fun n => pmf_toOuterMeasure_le_one _ _

/-! ### Bridge to Mathlib's `SimpleGraph.binomialRandom` and Janson et al. Theorem 5.4 -/

private theorem measurableSet_singleton_simpleGraph {V : Type*} [Finite V] (H : SimpleGraph V) :
    MeasurableSet ({H} : Set (SimpleGraph V)) := by
  have heq : ({H} : Set (SimpleGraph V)) =
      ⋂ u : V, ⋂ v : V, {G : SimpleGraph V | G.Adj u v ↔ H.Adj u v} := by
    ext G
    simp [SimpleGraph.ext_iff, funext_iff]
  rw [heq]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have hmeas : Measurable (fun G : SimpleGraph V => G.Adj u v) :=
    (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
  by_cases h : H.Adj u v
  · simpa [h] using hmeas (MeasurableSet.singleton True)
  · simpa [h] using hmeas (MeasurableSet.singleton False)

/-- Edge percolation on the complete graph `⊤ : SimpleGraph V` pushes forward to Mathlib's
binomial random graph law `SimpleGraph.binomialRandom V p`. -/
public theorem toMeasure_edgePercolationPMF_top_eq_binomialRandom
    {V : Type*} [Fintype V] [DecidableEq V] (p : I) :
    ((edgePercolationPMF (⊤ : SimpleGraph V) p).map
      (retainedGraph (⊤ : SimpleGraph V))).toMeasure =
      SimpleGraph.binomialRandom V p := by
  classical
  let _ : MeasurableSingletonClass (SimpleGraph V) := ⟨measurableSet_singleton_simpleGraph⟩
  apply Measure.ext_of_singleton
  intro H
  rw [SimpleGraph.binomialRandom_singleton]
  have hmeas_sing : MeasurableSet ({H} : Set (SimpleGraph V)) :=
    measurableSet_singleton_simpleGraph H
  rw [PMF.toMeasure_apply_singleton _ H hmeas_sing, PMF.map_apply]
  -- Unique preimage `ωH` of `H` under `retainedGraph ⊤`.
  let ωH : (⊤ : SimpleGraph V).edgeFinset → Bool := fun e => decide (e.1 ∈ H.edgeSet)
  have hpre : ∀ ω : (⊤ : SimpleGraph V).edgeFinset → Bool,
      retainedGraph (⊤ : SimpleGraph V) ω = H ↔ ω = ωH := by
    intro ω
    constructor
    · intro hEq
      funext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (retainedGraph (⊤ : SimpleGraph V) ω).Adj u v ↔ H.Adj u v := by
          rw [hEq]
        simp only [ωH, SimpleGraph.mem_edgeSet]
        rw [retainedGraph_adj] at hadj
        cases hval : ω ⟨s(u, v), he⟩
        · have hnot : ¬ H.Adj u v := by
            intro hH
            obtain ⟨h', ht⟩ := hadj.mpr hH
            have : ω ⟨s(u, v), he⟩ = true := by convert ht
            rw [hval] at this
            cases this
          simp [hnot]
        · have hH : H.Adj u v := hadj.mp ⟨he, hval⟩
          simp [hH]
    · rintro rfl
      ext u v
      rw [retainedGraph_adj]
      constructor
      · rintro ⟨h, ht⟩
        simpa [ωH] using ht
      · intro hH
        have hne : u ≠ v := H.ne_of_adj hH
        have hmem : s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset :=
          (SimpleGraph.mem_edgeFinset (G := (⊤ : SimpleGraph V))).mpr hne
        exact ⟨hmem, by simp [ωH, hH]⟩
  rw [tsum_eq_single ωH]
  · rw [ite_eq_left ((hpre ωH).mpr rfl).symm]
    simp only [edgePercolationPMF, Cslib.Probability.PMF.pi_apply]
    let Strue : Finset (⊤ : SimpleGraph V).edgeFinset :=
      Finset.univ.filter (fun e => ωH e = true)
    let Sfalse : Finset (⊤ : SimpleGraph V).edgeFinset :=
      Finset.univ.filter (fun e => ωH e = false)
    have hdisj : Disjoint Strue Sfalse := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have ht := (Finset.mem_filter.mp h1).2
      have hf := (Finset.mem_filter.mp h2).2
      rw [ht] at hf
      cases hf
    have hunion : Strue ∪ Sfalse = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Strue, Sfalse, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases ωH e <;> simp
    have hprod_split :
        (∏ e : (⊤ : SimpleGraph V).edgeFinset, bernPMF p (ωH e)) =
          (∏ _e ∈ Strue, ENNReal.ofReal (p : ℝ)) *
            (∏ _e ∈ Sfalse, ENNReal.ofReal (1 - (p : ℝ))) := by
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun e he => ?_
        rw [(Finset.mem_filter.mp he).2, bernPMF_true]
      · refine Finset.prod_congr rfl fun e he => ?_
        rw [(Finset.mem_filter.mp he).2, bernPMF_false]
    rw [hprod_split, Finset.prod_const, Finset.prod_const]
    have hcard_top : (⊤ : SimpleGraph V).edgeFinset.card = (Nat.card V).choose 2 := by
      have hfin_eq : (⊤ : SimpleGraph V).edgeFinset =
          Finset.univ.filter (fun e : Sym2 V => ¬ e.IsDiag) := by
        ext e
        induction e using Sym2.ind with
        | _ u v => simp
      rw [hfin_eq, ← Fintype.card_coe, Nat.card_eq_fintype_card, ← Sym2.card_diagSet_compl]
      refine Fintype.card_congr
        { toFun := fun e => ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
          invFun := fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hcard_true : Strue.card = H.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card' H.edgeSet]
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        have ht := (Finset.mem_filter.mp he).2
        simp only [ωH, decide_eq_true_eq] at ht
        exact Set.mem_toFinset.mpr ht
      · intro e₁ _ e₂ _ h
        exact Subtype.ext h
      · intro e he
        have heH : e ∈ H.edgeSet := Set.mem_toFinset.mp he
        have htop : e ∈ (⊤ : SimpleGraph V).edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset]
          exact SimpleGraph.edgeSet_mono le_top heH
        refine ⟨⟨e, htop⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp [ωH, heH]
    have hcard_false : Sfalse.card = (Nat.card V).choose 2 - H.edgeSet.ncard := by
      have htot : Strue.card + Sfalse.card = (⊤ : SimpleGraph V).edgeFinset.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
      omega
    rw [hcard_true, hcard_false]
    have hp_eq : ENNReal.ofReal (p : ℝ) = (unitInterval.toNNReal p : ℝ≥0∞) := by
      rw [ENNReal.ofReal]
      congr 1
      ext
      simp [Real.toNNReal_of_nonneg p.2.1]
    have hq_eq : ENNReal.ofReal (1 - (p : ℝ)) = (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
      rw [ENNReal.ofReal]
      congr 1
      ext
      simp [Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2)]
    rw [hp_eq, hq_eq]
  · intro ω hne
    have hne' : H ≠ retainedGraph (⊤ : SimpleGraph V) ω := by
      intro hEq
      exact hne ((hpre ω).mp hEq.symm)
    rw [ite_eq_right hne']

/-- **Lemma (Part of Theorem 5.4 in Janson et al. 2000, `main.tex:795-798`)**: In the binomial
random graph `G(Fin n, p n)` (`SimpleGraph.binomialRandom`), if `n * p n ≤ c` for a constant
`c ∈ (0, 1)`, then asymptotically almost surely every connected component has `O(log n)`
vertices. -/
public theorem binomialRandom_largest_component_O_log_aas
    (p : ℕ → I) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hnp : ∀ n : ℕ, (n : ℝ) * (p n : ℝ) ≤ c) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun n => SimpleGraph.binomialRandom (Fin n) (p n)
        {H | ∀ v : Fin n, (componentCard H v : ℝ) ≤ C * Real.log (n : ℝ)})
      atTop (𝓝 1) := by
  classical
  have hD : ∀ (n : ℕ) (v : Fin n), (⊤ : SimpleGraph (Fin n)).degree v ≤ n := fun n v =>
    ((⊤ : SimpleGraph (Fin n)).degree_lt_card_verts v).le.trans_eq (Fintype.card_fin n)
  have hcard_top : Tendsto (fun n : ℕ => Fintype.card (Fin n)) atTop atTop :=
    tendsto_id.congr (fun n => (Fintype.card_fin n).symm)
  obtain ⟨C, hC, hlim⟩ := largest_component_O_log_aas
    (V := fun n => Fin n) (G := fun n => (⊤ : SimpleGraph (Fin n))) (D := id)
    hD p hc0 hc1 hnp hcard_top
  refine ⟨C, hC, ?_⟩
  have heq : ∀ n : ℕ,
      SimpleGraph.binomialRandom (Fin n) (p n)
          {H | ∀ v : Fin n, (componentCard H v : ℝ) ≤ C * Real.log (n : ℝ)} =
        (edgePercolationPMF (⊤ : SimpleGraph (Fin n)) (p n)).toOuterMeasure
          {ω | ∀ v : Fin n,
            (componentCard (retainedGraph (⊤ : SimpleGraph (Fin n)) ω) v : ℝ) ≤
              C * Real.log (Fintype.card (Fin n) : ℝ)} := by
    intro n
    let _ : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_simpleGraph⟩
    rw [← toMeasure_edgePercolationPMF_top_eq_binomialRandom]
    have hmeas : MeasurableSet
        {H : SimpleGraph (Fin n) | ∀ v : Fin n, (componentCard H v : ℝ) ≤ C * Real.log (n : ℝ)} :=
      (Set.to_countable _).measurableSet
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas, PMF.toOuterMeasure_map_apply]
    simp [Fintype.card_fin, Set.preimage]
  simp_rw [heq]
  exact hlim

end Papers.arxiv_2511_14882
