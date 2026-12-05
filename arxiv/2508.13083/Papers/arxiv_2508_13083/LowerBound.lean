module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13083.CongestedClique
public import Papers.arxiv_2508_13083.DistributedMH
public import CslibFrontier.Probability.MarkovChain.PathCoupling
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Lower Bound via Triangle Detection (Section 5)

This module formalizes Section 5 (Theorem `lowerBound`, lines 98 & 277–287) of Joshua Z. Sobel,
*Congested Clique Counting for Local Gibbs Distributions* (`arXiv:2508.13083`):

For any `n`-vertex simple graph `G` (`n ≥ 1`), we construct the triangle-detection local Gibbs
distribution on alphabet `𝒜 = Fin n ⊕ Fin (3 * n)`:
- Valid states `triangleStates G`: each vertex `v` is labeled either with a neighbor `Sum.inl w`
  (`G.Adj v w`) or with a safe color `Sum.inr k` (`k : Fin (3 * n)`).
- Hamiltonian `triangleHamiltonian G σ`: number of edges `{u, v} ∈ E(G)` whose endpoints share the
  same vertex label `Sum.inl c` (decomposing additively into `{0, 1}`-valued edge terms and `0`
  vertex terms).
- Pairwise MRF `triangleMRF G lam` representing `triangleGibbsModel G` at `lam = exp(-β)` for all
  `β ≥ 0` and ground states at `lam = 0`.

We prove:
1. `triangleModel_partitionFunction_zero`: `Z(0) = ∏ v, (3 * n + G.degree v)` (computable in
   `1` Congested Clique round via `gatherAtZero`).
2. `triangleMH_mixing`: Distributed Metropolis-Hastings with `p = 1 / 12` mixes in
   `⌈288 * (log n - log δ)⌉` steps from every valid state for ALL `0 ≤ lam ≤ 1` (covering all
   `β ≥ 0` and `β = ∞`), proved unconditionally via path coupling.
3. `triangleModel_partitionFunctionInfty_eq_of_no_triangle` and
   `triangleModel_partitionFunctionInfty_le_of_hasTriangle`: `Z(∞) = Z(0)` when `G` is
   triangle-free, and `Z(∞) ≤ (1 - 1 / (16 * n²)) * Z(0) ≤ (1 - 1 / (32 * n²))² * Z(0)` when `G`
   contains a triangle.
4. `lowerBound` and `lowerBound_of_known_Z0`: any `R`-round randomized Congested Clique algorithm
   approximating `Z(∞)` within multiplicative error `ε ≤ 1 / (32 * n²)` with success probability
   `p` yields an `(R + 1)`-round randomized Congested Clique algorithm (or `R`-round when `Z(0)`
   is already known at machine `0`) deciding triangle existence with success probability at least
   `p`.
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

/-! ### Triangle-Detection Local Gibbs Distribution -/

section TriangleModel

/-- A graph `G` contains a triangle if there exist three pairwise adjacent vertices. -/
@[expose] def HasTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

/-- Label alphabet `V ⊕ Fin (3 * n)` used in the Section 5 lower-bound construction. -/
abbrev TriangleLabel (n : ℕ) := Fin n ⊕ Fin (3 * n)

/-- Allowed labels at vertex `v` in `G`: either a neighbor `Sum.inl w` (`G.Adj v w`) or any of
the `3 * n` safe colors `Sum.inr k`. -/
@[expose] def isValidTriangleLabel {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (a : TriangleLabel n) : Prop :=
  match a with
  | Sum.inl w => G.Adj v w
  | Sum.inr _ => True

instance instDecidablePredIsValidTriangleLabel {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) : DecidablePred (isValidTriangleLabel G v) := fun a ↦ by
  cases a with
  | inl w => dsimp only [isValidTriangleLabel]; infer_instance
  | inr k => dsimp only [isValidTriangleLabel]; exact isTrue trivial

/-- Finset of valid labelings `𝒮` for the Section 5 triangle-detection Gibbs distribution. -/
def triangleStates {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n → TriangleLabel n) :=
  Finset.univ.filter fun σ ↦ ∀ v : Fin n, isValidTriangleLabel G v (σ v)

theorem mem_triangleStates {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n → TriangleLabel n) :
    σ ∈ triangleStates G ↔ ∀ v : Fin n, isValidTriangleLabel G v (σ v) := by
  simp [triangleStates]

theorem triangleStates_nonempty {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (triangleStates G).Nonempty := by
  refine ⟨fun _ ↦ Sum.inr ⟨0, by omega⟩, ?_⟩
  rw [mem_triangleStates]
  intro v; trivial

/-- Edge energy indicator `H_e(a, b) ∈ {0, 1}`: `1` iff both endpoints carry the same vertex
label `Sum.inl c`. -/
@[expose] def triangleEdgeEnergy {n : ℕ} (a b : TriangleLabel n) : ℕ :=
  match a, b with
  | Sum.inl c₁, Sum.inl c₂ => if c₁ = c₂ then 1 else 0
  | _, _ => 0

theorem triangleEdgeEnergy_symm {n : ℕ} (a b : TriangleLabel n) :
    triangleEdgeEnergy b a = triangleEdgeEnergy a b := by
  cases a <;> cases b <;> simp [triangleEdgeEnergy, eq_comm]

theorem triangleEdgeEnergy_le_one {n : ℕ} (a b : TriangleLabel n) :
    triangleEdgeEnergy a b ≤ 1 := by
  cases a <;> cases b <;> simp [triangleEdgeEnergy]
  split_ifs <;> omega

/-- Edge energy evaluated on an undirected edge `e : Sym2 (Fin n)`. -/
def triangleEdgeEnergySym2 {n : ℕ} (σ : Fin n → TriangleLabel n) (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun u v ↦ triangleEdgeEnergy (σ u) (σ v),
    fun u v ↦ (triangleEdgeEnergy_symm (σ u) (σ v)).symm⟩ e

@[simp]
theorem triangleEdgeEnergySym2_mk {n : ℕ} (σ : Fin n → TriangleLabel n) (u v : Fin n) :
    triangleEdgeEnergySym2 σ s(u, v) = triangleEdgeEnergy (σ u) (σ v) := by
  rfl

/-- Hamiltonian `H(σ)` counting edges `{u, v} ∈ E(G)` whose endpoints share the same vertex label
`Sum.inl c` (Section 5, line 280). -/
def triangleHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n → TriangleLabel n) : ℕ :=
  ∑ e ∈ G.edgeFinset, triangleEdgeEnergySym2 σ e

theorem triangleHamiltonian_le_card_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n → TriangleLabel n) :
    triangleHamiltonian G σ ≤ G.edgeFinset.card := by
  unfold triangleHamiltonian
  calc
    ∑ e ∈ G.edgeFinset, triangleEdgeEnergySym2 σ e
      ≤ ∑ _e ∈ G.edgeFinset, 1 := Finset.sum_le_sum fun e _ ↦ by
          induction e using Sym2.ind with
          | _ u v => exact triangleEdgeEnergy_le_one (σ u) (σ v)
    _ = G.edgeFinset.card := by simp

/-- The Section 5 triangle-detection `GibbsModel` on an `n`-vertex graph `G` (`n ≥ 1`). -/
def triangleGibbsModel {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    GibbsModel (Fin n) (TriangleLabel n) where
  states := triangleStates G
  states_nonempty := triangleStates_nonempty hn G
  hamiltonian := triangleHamiltonian G
  maxEnergy := G.edgeFinset.card
  hamiltonian_le _ _ := triangleHamiltonian_le_card_edges G _

/-- Pairwise MRF representation of `triangleGibbsModel` with edge weight `lam` on monochromatic
vertex-label conflicts and `1` elsewhere. -/
def triangleMRF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (lam : ℝ≥0) :
    PairwiseMRF (Fin n) (TriangleLabel n) G where
  vertexWeight v a := if isValidTriangleLabel G v a then 1 else 0
  edgeWeight _ _ a b := if triangleEdgeEnergy a b = 1 then lam else 1
  edgeWeight_symm _ _ a b := by rw [triangleEdgeEnergy_symm]

@[simp]
theorem triangleMRF_vertexWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ≥0) (v : Fin n) (a : TriangleLabel n) :
    (triangleMRF G lam).vertexWeight v a = if isValidTriangleLabel G v a then 1 else 0 := by
  rfl

@[simp]
theorem triangleMRF_edgeWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ≥0) (u v : Fin n) (a b : TriangleLabel n) :
    (triangleMRF G lam).edgeWeight u v a b = if triangleEdgeEnergy a b = 1 then lam else 1 := by
  rfl

theorem triangleMRF_configWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ≥0) (σ : Fin n → TriangleLabel n) :
    (triangleMRF G lam).configWeight σ =
      if σ ∈ triangleStates G then lam ^ triangleHamiltonian G σ else 0 := by
  rw [PairwiseMRF.configWeight_eq_prod]
  by_cases hσ : σ ∈ triangleStates G
  · rw [ite_eq_left hσ]
    have hval : ∀ v : Fin n, isValidTriangleLabel G v (σ v) := (mem_triangleStates G σ).mp hσ
    have hv : ∏ v : Fin n, (triangleMRF G lam).vertexWeight v (σ v) = 1 :=
      Finset.prod_eq_one fun v _ ↦ by simp [hval v]
    have he : ∏ e ∈ G.edgeFinset, (triangleMRF G lam).edgePotential σ e =
        lam ^ triangleHamiltonian G σ := by
      unfold triangleHamiltonian
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp only [PairwiseMRF.edgePotential_mk, triangleMRF_edgeWeight, triangleEdgeEnergySym2_mk]
        have hle := triangleEdgeEnergy_le_one (σ u) (σ v)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · simp [h0]
        · simp [h1]
    rw [hv, one_mul, he]
  · rw [ite_eq_right hσ]
    have hex : ∃ v : Fin n, ¬ isValidTriangleLabel G v (σ v) := by
      rw [mem_triangleStates] at hσ; push Not at hσ; exact hσ
    rcases hex with ⟨v, hv⟩
    have hv0 : ∏ w : Fin n, (triangleMRF G lam).vertexWeight w (σ w) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    rw [hv0, zero_mul]

/-- `triangleMRF G (exp(-β))` represents `triangleGibbsModel hn G` at inverse temperature `β`. -/
theorem triangleMRF_representsGibbs {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (β : ℝ) :
    (triangleMRF G (Real.toNNReal (Real.exp (-β)))).RepresentsGibbs
      (triangleGibbsModel hn G) β := by
  refine PairwiseMRF.representsGibbs_of_proportional 1 zero_lt_one fun σ ↦ ?_
  rw [triangleMRF_configWeight, one_mul, GibbsModel.weight_eq_ite]
  change ((if σ ∈ triangleStates G then
      Real.toNNReal (Real.exp (-β)) ^ triangleHamiltonian G σ else 0 : ℝ≥0) : ℝ) =
    if σ ∈ triangleStates G then Real.exp (-β * (triangleHamiltonian G σ : ℝ)) else 0
  split_ifs
  · rw [NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; ring
  · rfl

/-! ### Exact `Z(0)` Formula and Triangle Spectral Gap -/

private theorem card_validLabels {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    (Finset.univ.filter fun a : TriangleLabel n ↦ isValidTriangleLabel G v a).card =
      3 * n + G.degree v := by
  let S : Finset (TriangleLabel n) :=
    Finset.univ.filter fun a : TriangleLabel n ↦ isValidTriangleLabel G v a
  let S1 : Finset (TriangleLabel n) := (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩
  let S2 : Finset (TriangleLabel n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hS : S = S1 ∪ S2 := by
    ext a
    cases a with
    | inl w =>
      simp only [S, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset]
      change G.Adj v w ↔ (∃ x, G.Adj v x ∧ Sum.inl x = Sum.inl w) ∨
        (∃ k : Fin (3 * n), Sum.inr k = Sum.inl w)
      simp
    | inr k =>
      simp only [S, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun _ ↦ Or.inr ⟨k, rfl⟩, fun _ ↦ trivial⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [S1, S2, Finset.mem_map, Function.Embedding.coeFn_mk] at ha1 ha2
    rcases ha1 with ⟨_, _, rfl⟩
    rcases ha2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [show (Finset.univ.filter fun a : TriangleLabel n ↦ isValidTriangleLabel G v a) = S from rfl,
    hS, Finset.card_union_of_disjoint hdisj]
  simp only [S1, S2, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree]
  omega

/-- Exact count of valid labelings: `|𝒮| = ∏_v (3 * n + G.degree v)`. -/
theorem card_triangleStates {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (triangleStates G).card = ∏ v : Fin n, (3 * n + G.degree v) := by
  let validAt (v : Fin n) : Finset (TriangleLabel n) :=
    Finset.univ.filter fun a : TriangleLabel n ↦ isValidTriangleLabel G v a
  have hbij : triangleStates G = Fintype.piFinset validAt := by
    ext σ
    simp [mem_triangleStates, Fintype.mem_piFinset, validAt]
  rw [hbij, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun v _ ↦ card_validLabels G v

/-- Exact zero-temperature partition function `Z(0) = ∏_v (3 * n + G.degree v)` (line 282). -/
theorem triangleModel_partitionFunction_zero {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (triangleGibbsModel hn G).partitionFunction 0 =
      ∏ v : Fin n, ((3 * n + G.degree v : ℕ) : ℝ) := by
  rw [GibbsModel.partitionFunction_zero]
  change ((triangleStates G).card : ℝ) = _
  rw [card_triangleStates G, Nat.cast_prod]

/-- When `G` is triangle-free, every valid labeling has Hamiltonian `0`, so `Z(∞) = Z(0)`. -/
theorem triangleModel_partitionFunctionInfty_eq_of_no_triangle {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hno : ¬ HasTriangle G) :
    (triangleGibbsModel hn G).partitionFunctionInfty =
      (triangleGibbsModel hn G).partitionFunction 0 := by
  have hall0 : ∀ σ ∈ triangleStates G, triangleHamiltonian G σ = 0 := by
    intro σ hσ
    have hval := (mem_triangleStates G σ).mp hσ
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      simp only [triangleEdgeEnergySym2_mk]
      cases hu : σ u with
      | inr _ => rfl
      | inl c₁ =>
        cases hv : σ v with
        | inr _ => rfl
        | inl c₂ =>
          simp only [triangleEdgeEnergy]
          split_ifs with heq
          · subst heq
            have huc : G.Adj u c₁ := by simpa [hu, isValidTriangleLabel] using hval u
            have hvc : G.Adj v c₁ := by simpa [hv, isValidTriangleLabel] using hval v
            exact absurd ⟨u, v, c₁, huv, hvc, huc.symm⟩ hno
          · rfl
  have hground : (triangleGibbsModel hn G).groundStates = triangleStates G := by
    ext σ
    rw [GibbsModel.mem_groundStates]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall0 σ h⟩⟩
  rw [GibbsModel.partitionFunctionInfty_eq_card, hground, GibbsModel.partitionFunction_zero]
  rfl

/-- When `G` contains a triangle, at least a `1 / (16 * n²)` fraction of valid labelings have
positive energy, so `Z(∞) ≤ (1 - 1 / (16 * n²)) * Z(0)` (line 282). -/
theorem triangleModel_partitionFunctionInfty_le_of_hasTriangle {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (htri : HasTriangle G) :
    (triangleGibbsModel hn G).partitionFunctionInfty ≤
      (1 - 1 / (16 * (n : ℝ) ^ 2)) * (triangleGibbsModel hn G).partitionFunction 0 := by
  rcases htri with ⟨a, b, c, hab, hbc, hca⟩
  have hne : a ≠ b := G.ne_of_adj hab
  have hac : G.Adj a c := hca.symm
  -- Count valid labelings with `σ a = Sum.inl c` and `σ b = Sum.inl c`.
  let bad : Finset (Fin n → TriangleLabel n) :=
    (triangleStates G).filter fun σ ↦ σ a = Sum.inl c ∧ σ b = Sum.inl c
  have hbad_disj : Disjoint (triangleGibbsModel hn G).groundStates bad := by
    rw [Finset.disjoint_left]
    intro σ hground hbad
    have hH0 : triangleHamiltonian G σ = 0 := ((GibbsModel.mem_groundStates _ _).mp hground).2
    have ⟨ha, hb⟩ := (Finset.mem_filter.mp hbad).2
    have hemem : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)
    have hge1 : 1 ≤ triangleHamiltonian G σ := by
      unfold triangleHamiltonian
      calc
        1 = triangleEdgeEnergySym2 σ s(a, b) := by
            simp [triangleEdgeEnergySym2_mk, triangleEdgeEnergy, ha, hb]
        _ ≤ ∑ e ∈ G.edgeFinset, triangleEdgeEnergySym2 σ e :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hemem
    omega
  have hsub_union : (triangleGibbsModel hn G).groundStates ∪ bad ⊆ triangleStates G := by
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h1 | h2
    · exact ((GibbsModel.mem_groundStates _ _).mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hcard_add : (triangleGibbsModel hn G).groundStates.card + bad.card ≤
      (triangleStates G).card := by
    rw [← Finset.card_union_of_disjoint hbad_disj]
    exact Finset.card_le_card hsub_union
  -- Exact cardinality of `bad`: `∏ v ∈ univ \ {a, b}, (3 * n + deg v)`.
  let validRest (v : Fin n) : Finset (TriangleLabel n) :=
    if v = a ∨ v = b then {Sum.inl c}
    else Finset.univ.filter fun x : TriangleLabel n ↦ isValidTriangleLabel G v x
  have hbad_eq : bad = Fintype.piFinset validRest := by
    ext σ
    simp only [bad, Finset.mem_filter, mem_triangleStates, Fintype.mem_piFinset, validRest]
    constructor
    · rintro ⟨hval, ha, hb⟩ v
      split_ifs with hv
      · rcases hv with rfl | rfl <;> simp [ha, hb]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval v⟩
    · intro hall
      have ha : σ a = Sum.inl c := by simpa using hall a
      have hb : σ b = Sum.inl c := by simpa using hall b
      refine ⟨fun v ↦ ?_, ha, hb⟩
      by_cases hva : v = a
      · subst hva; simpa [ha, isValidTriangleLabel] using hac
      · by_cases hvb : v = b
        · subst hvb; simpa [hb, isValidTriangleLabel] using hbc
        · have hv := hall v
          simp only [hva, hvb, or_self, ite_false, Finset.mem_filter, Finset.mem_univ,
            true_and] at hv
          exact hv
  have hbad_card : bad.card * ((3 * n + G.degree a) * (3 * n + G.degree b)) =
      (triangleStates G).card := by
    rw [hbad_eq, Fintype.card_piFinset, card_triangleStates G]
    have hsplit : ∀ f : Fin n → ℕ,
        ∏ v : Fin n, f v = f a * f b * ∏ v ∈ (Finset.univ.erase a).erase b, f v := by
      intro f
      have hbmem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) f hbmem, mul_assoc]
    rw [hsplit (fun v ↦ (validRest v).card), hsplit (fun v ↦ 3 * n + G.degree v)]
    have ha1 : (validRest a).card = 1 := by simp [validRest]
    have hb1 : (validRest b).card = 1 := by simp [validRest]
    have hrest :
        ∏ v ∈ (Finset.univ.erase a).erase b, (validRest v).card =
          ∏ v ∈ (Finset.univ.erase a).erase b, (3 * n + G.degree v) := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvb : v ≠ b := Finset.ne_of_mem_erase hv
      have hva : v ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
      simp only [validRest, hva, hvb, or_self, ite_false]
      exact card_validLabels G v
    rw [ha1, hb1, hrest]
    ring
  have hdeg_le : ∀ v : Fin n, 3 * n + G.degree v ≤ 4 * n := fun v ↦ by
    have hd : G.degree v ≤ n := by
      simpa using (Finset.card_le_univ (G.neighborFinset v))
    omega
  have hprod_le : (3 * n + G.degree a) * (3 * n + G.degree b) ≤ 16 * n ^ 2 := by
    have h1 := hdeg_le a
    have h2 := hdeg_le b
    calc
      (3 * n + G.degree a) * (3 * n + G.degree b) ≤ (4 * n) * (4 * n) := Nat.mul_le_mul h1 h2
      _ = 16 * n ^ 2 := by ring
  have hbad_ge : ((triangleStates G).card : ℝ) / (16 * (n : ℝ) ^ 2) ≤ (bad.card : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    have h1 : (triangleStates G).card ≤ bad.card * (16 * n ^ 2) := by
      rw [← hbad_card]
      exact Nat.mul_le_mul_left _ hprod_le
    exact_mod_cast h1
  have haddR : ((triangleGibbsModel hn G).groundStates.card : ℝ) + (bad.card : ℝ) ≤
      ((triangleStates G).card : ℝ) := by exact_mod_cast hcard_add
  rw [GibbsModel.partitionFunctionInfty_eq_card, GibbsModel.partitionFunction_zero]
  change ((triangleGibbsModel hn G).groundStates.card : ℝ) ≤
    (1 - 1 / (16 * (n : ℝ) ^ 2)) * ((triangleStates G).card : ℝ)
  have hring : (1 - 1 / (16 * (n : ℝ) ^ 2)) * ((triangleStates G).card : ℝ) =
      ((triangleStates G).card : ℝ) - ((triangleStates G).card : ℝ) / (16 * (n : ℝ) ^ 2) := by
    ring
  linarith

/-- Separation threshold for `ε ≤ 1 / (32 * n²)` (line 284):
any `ε`-approximation of `Z(∞)` is `< (1 - 1 / (32 * n²)) * Z(0)` iff `G` has a triangle. -/
theorem triangle_gap_iff {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε est : ℝ} (_hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (32 * (n : ℝ) ^ 2))
    (hlo : (1 - ε) * (triangleGibbsModel hn G).partitionFunctionInfty ≤ est)
    (hhi : est ≤ (1 + ε) * (triangleGibbsModel hn G).partitionFunctionInfty) :
    est < (1 - 1 / (32 * (n : ℝ) ^ 2)) * (triangleGibbsModel hn G).partitionFunction 0 ↔
      HasTriangle G := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hZ0pos : 0 < (triangleGibbsModel hn G).partitionFunction 0 :=
    (triangleGibbsModel hn G).partitionFunction_pos 0
  set η : ℝ := 1 / (32 * (n : ℝ) ^ 2)
  have hηpos : 0 < η := by positivity
  have hηlt1 : η < 1 := by
    dsimp only [η]
    rw [div_lt_one (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  constructor
  · intro hlt
    by_contra hno
    rw [triangleModel_partitionFunctionInfty_eq_of_no_triangle hn G hno] at hlo
    have h1 : (1 - η) * (triangleGibbsModel hn G).partitionFunction 0 ≤
        (1 - ε) * (triangleGibbsModel hn G).partitionFunction 0 :=
      mul_le_mul_of_nonneg_right (by linarith) hZ0pos.le
    linarith
  · intro htri
    have hZinf := triangleModel_partitionFunctionInfty_le_of_hasTriangle hn G htri
    have hsq : 1 - 1 / (16 * (n : ℝ) ^ 2) ≤ (1 - η) ^ 2 := by
      have h2η : 1 / (16 * (n : ℝ) ^ 2) = 2 * η := by dsimp only [η]; ring
      rw [h2η]; nlinarith [sq_nonneg η]
    have hZinf2 : (triangleGibbsModel hn G).partitionFunctionInfty ≤
        (1 - η) ^ 2 * (triangleGibbsModel hn G).partitionFunction 0 :=
      hZinf.trans (mul_le_mul_of_nonneg_right hsq hZ0pos.le)
    have hprod : (1 + η) * (1 - η) ^ 2 < 1 - η := by
      have hfac : (1 + η) * (1 - η) ^ 2 = (1 - η ^ 2) * (1 - η) := by ring
      rw [hfac]
      have h1m : 0 < 1 - η := by linarith
      nlinarith [sq_pos_of_pos hηpos]
    have hZinf0 : 0 ≤ (triangleGibbsModel hn G).partitionFunctionInfty :=
      (triangleGibbsModel hn G).partitionFunctionInfty_nonneg
    calc
      est ≤ (1 + ε) * (triangleGibbsModel hn G).partitionFunctionInfty := hhi
      _ ≤ (1 + η) * (triangleGibbsModel hn G).partitionFunctionInfty :=
          mul_le_mul_of_nonneg_right (by linarith) hZinf0
      _ ≤ (1 + η) * ((1 - η) ^ 2 * (triangleGibbsModel hn G).partitionFunction 0) :=
          mul_le_mul_of_nonneg_left hZinf2 (by linarith)
      _ = ((1 + η) * (1 - η) ^ 2) * (triangleGibbsModel hn G).partitionFunction 0 := by ring
      _ < (1 - η) * (triangleGibbsModel hn G).partitionFunction 0 :=
          mul_lt_mul_of_pos_right hprod hZ0pos

/-! ### Fast Mixing of Distributed MH on `triangleMRF` for ALL `0 ≤ lam ≤ 1` (line 280) -/

theorem triangle_vertexWeight_pos {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (lam : ℝ≥0) (v : Fin n) :
    0 < ∑ a : TriangleLabel n, (triangleMRF G lam).vertexWeight v a := by
  have hsafe : (0 : ℝ≥0) < (triangleMRF G lam).vertexWeight v (Sum.inr ⟨0, by omega⟩) := by
    simp [isValidTriangleLabel]
  exact hsafe.trans_le (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ _))

theorem triangleMRF_partitionFunction_pos {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (lam : ℝ≥0) :
    0 < (triangleMRF G lam).partitionFunction := by
  let σ₀ : Fin n → TriangleLabel n := fun _ ↦ Sum.inr ⟨0, by omega⟩
  have hmem : σ₀ ∈ triangleStates G := by rw [mem_triangleStates]; intro v; trivial
  have hH0 : triangleHamiltonian G σ₀ = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => rfl
  have hwt : (triangleMRF G lam).configWeight σ₀ = 1 := by
    rw [triangleMRF_configWeight, ite_eq_left hmem, hH0, pow_zero]
  rw [PairwiseMRF.partitionFunction_eq_sum]
  calc
    (0 : ℝ≥0) < 1 := zero_lt_one
    _ = (triangleMRF G lam).configWeight σ₀ := hwt.symm
    _ ≤ ∑ σ : Fin n → TriangleLabel n, (triangleMRF G lam).configWeight σ :=
        Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ _)

/-- The Distributed Metropolis-Hastings Markov chain for the Section 5 triangle-detection MRF. -/
noncomputable def triangleMH {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam p : ℝ≥0) : MarkovChain (Fin n → TriangleLabel n) :=
  distributedMH (triangleMRF G lam) (triangle_vertexWeight_pos hn G lam) p

/-- Maximal monotone coupling of two Bernoulli coins `coinPMF a` and `coinPMF b`. -/
private noncomputable def coupleCoins (a b : ℝ≥0) : PMF (Bool × Bool) :=
  if h : a ≤ 1 ∧ b ≤ 1 then
    let pTT : ℝ≥0 := min a b
    let pTF : ℝ≥0 := a - min a b
    let pFT : ℝ≥0 := b - min a b
    let pFF : ℝ≥0 := 1 - max a b
    PMF.ofFintype
      (fun bb : Bool × Bool ↦
        match bb with
        | (true, true) => (pTT : ℝ≥0∞)
        | (true, false) => (pTF : ℝ≥0∞)
        | (false, true) => (pFT : ℝ≥0∞)
        | (false, false) => (pFF : ℝ≥0∞))
      (by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
        congr 1
        rcases le_total a b with hab | hba
        · simp only [pTT, pTF, pFT, pFF, min_eq_left hab, max_eq_right hab, tsub_self]
          rw [add_zero, ← add_assoc, add_tsub_cancel_of_le hab, add_tsub_cancel_of_le h.2]
        · simp only [pTT, pTF, pFT, pFF, min_eq_right hba, max_eq_left hba, tsub_self]
          rw [zero_add, add_tsub_cancel_of_le hba, add_tsub_cancel_of_le h.1])
  else
    (coinPMF a).bind fun x ↦ (coinPMF b).map (x, ·)

private theorem coupleCoins_map_fst {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) :
    (coupleCoins a b).map Prod.fst = coinPMF a := by
  have h11 : a ≤ 1 ∧ b ≤ 1 := ⟨ha, hb⟩
  ext x
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  cases x
  · rw [coinPMF_false ha]
    simp only [coupleCoins, dite_eq_left h11, PMF.ofFintype_apply, Bool.false_eq_true, ite_true,
      ite_false, zero_add, add_zero]
    rw [← ENNReal.coe_add]; congr 1
    rcases le_total a b with hab | hba
    · simp only [min_eq_left hab, max_eq_right hab]
      exact (tsub_eq_of_eq_add (by
        rw [add_comm, ← add_assoc, add_tsub_cancel_of_le hab, add_tsub_cancel_of_le hb])).symm
    · simp [min_eq_right hba, max_eq_left hba]
  · rw [coinPMF_true ha]
    simp [coupleCoins, dite_eq_left h11]

private theorem coupleCoins_map_snd {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) :
    (coupleCoins a b).map Prod.snd = coinPMF b := by
  have h11 : a ≤ 1 ∧ b ≤ 1 := ⟨ha, hb⟩
  ext x
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  cases x
  · rw [coinPMF_false hb]
    simp only [coupleCoins, dite_eq_left h11, PMF.ofFintype_apply, Bool.false_eq_true, ite_true,
      ite_false, zero_add]
    rw [← ENNReal.coe_add]; congr 1
    rcases le_total a b with hab | hba
    · simp [min_eq_left hab, max_eq_right hab]
    · simp only [min_eq_right hba, max_eq_left hba]
      exact (tsub_eq_of_eq_add (by
        rw [add_comm, ← add_assoc, add_tsub_cancel_of_le hba, add_tsub_cancel_of_le ha])).symm
  · rw [coinPMF_true hb]
    simp [coupleCoins, dite_eq_left h11]

private theorem coupleCoins_eq_of_eq {a : ℝ≥0} (ha : a ≤ 1) {x y : Bool}
    (hsupp : (x, y) ∈ (coupleCoins a a).support) : x = y := by
  have h11 : a ≤ 1 ∧ a ≤ 1 := ⟨ha, ha⟩
  rw [PMF.mem_support_iff] at hsupp
  simp only [coupleCoins, dite_eq_left h11, min_self, tsub_self, ENNReal.coe_zero] at hsupp
  cases x <;> cases y <;> simp at hsupp ⊢

private theorem coupleCoins_eq_true_of_one {x y : Bool}
    (hsupp : (x, y) ∈ (coupleCoins 1 1).support) : x = true ∧ y = true := by
  have h11 : (1 : ℝ≥0) ≤ 1 ∧ (1 : ℝ≥0) ≤ 1 := ⟨le_rfl, le_rfl⟩
  rw [PMF.mem_support_iff] at hsupp
  simp only [coupleCoins, dite_eq_left h11, min_self, max_self, tsub_self,
    ENNReal.coe_zero] at hsupp
  cases x <;> cases y <;> simp at hsupp ⊢

/-- **Fast mixing of Distributed Metropolis-Hastings on `triangleMRF`** (Section 5, line 280):
with constant activation probability `p = 1 / 12`, for EVERY `n ≥ 1`, EVERY `n`-vertex graph `G`,
and EVERY `0 ≤ lam ≤ 1` (covering all `β ≥ 0` via `lam = exp(-β)` and `β = ∞` via `lam = 0`),
the chain mixes from every valid state `X ∈ triangleStates G` within statistical distance `δ` in
`t ≥ ⌈288 * (log n - log δ)⌉` steps. -/
theorem triangleMH_mixing {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {lam : ℝ≥0} (hlam : lam ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {X : Fin n → TriangleLabel n} (hX : X ∈ triangleStates G)
    {t : ℕ} (ht : ⌈288 * (Real.log (n : ℝ) - Real.log δ)⌉₊ ≤ t) :
    let p : ℝ≥0 := (1 : ℝ≥0) / 12
    dist ((triangleMH hn G lam p ^ t) X)
      ((triangleMRF G lam).pmf (triangleMRF_partitionFunction_pos hn G lam)) ≤ δ := by
  classical
  intro p
  have hp1 : p ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num [p]
  have hpR : (p : ℝ) = 1 / 12 := by norm_num [p]
  have hZ := triangleMRF_partitionFunction_pos hn G lam
  have hstat : (triangleMH hn G lam p).IsStationary ((triangleMRF G lam).pmf hZ) :=
    isStationary_distributedMH (triangleMRF G lam) (triangle_vertexWeight_pos hn G lam) hp1 hZ
  have hsuppPi : ((triangleMRF G lam).pmf hZ).support ⊆
      (triangleStates G : Set (Fin n → TriangleLabel n)) := by
    intro σ hσ
    rw [PMF.mem_support_iff, PairwiseMRF.pmf_apply, triangleMRF_configWeight] at hσ
    by_contra hnot
    rw [Finset.mem_coe] at hnot
    simp [hnot] at hσ
  have hmetric : IsPathMetricOn (triangleStates G : Set (Fin n → TriangleLabel n))
      (fun A B : Fin n → TriangleLabel n ↦ hammingDist A B = 1)
      (fun A B : Fin n → TriangleLabel n ↦ (hammingDist A B : ℝ)) := by
    refine isPathMetricOn_hammingDist fun A hA B hB i ↦ ?_
    rw [Finset.mem_coe, mem_triangleStates] at hA hB ⊢
    intro v
    by_cases hv : v = i
    · subst hv; simpa using hB v
    · simpa [hv] using hA v
  have hclosed : ∀ A ∈ (triangleStates G : Set (Fin n → TriangleLabel n)),
      (triangleMH hn G lam p A).support ⊆ (triangleStates G : Set (Fin n → TriangleLabel n)) := by
    intro A hA B hB
    rw [Finset.mem_coe, mem_triangleStates] at hA ⊢
    change B ∈ ((triangleMH hn G lam p).step A).support at hB
    rw [triangleMH, distributedMH_step, PMF.mem_support_bind_iff] at hB
    rcases hB with ⟨σ, hσ, hB⟩
    rw [PMF.mem_support_map_iff] at hB
    rcases hB with ⟨acc, _, rfl⟩
    intro v
    cases hsv : σ v with
    | none => rw [applyMHUpdate_apply_none G A σ acc hsv]; exact hA v
    | some c =>
      rw [applyMHUpdate_apply_some G A σ acc hsv]
      split_ifs
      · rw [PMF.mem_support_iff, pi_apply] at hσ
        have hvpos : optProposalPMF (triangleMRF G lam) (triangle_vertexWeight_pos hn G lam)
            p v (some c) ≠ 0 := by
          intro h0
          exact hσ (Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hsv, h0]))
        rw [optProposalPMF_some _ _ hp1] at hvpos
        by_contra hnot
        simp [hnot] at hvpos
      · exact hA v
  -- One-step coupling with contraction `κ = 1 - 1 / 288`.
  have hc : ∀ A ∈ (triangleStates G : Set (Fin n → TriangleLabel n)),
      ∀ B ∈ (triangleStates G : Set (Fin n → TriangleLabel n)),
      hammingDist A B = 1 →
      ∃ ω : PMF ((Fin n → TriangleLabel n) × (Fin n → TriangleLabel n)),
        ω.map Prod.fst = triangleMH hn G lam p A ∧
        ω.map Prod.snd = triangleMH hn G lam p B ∧
        (∑ xy, (ω xy).toReal * (hammingDist xy.1 xy.2 : ℝ)) ≤
          (1 - 1 / 288 : ℝ) * (hammingDist A B : ℝ) := by
    intro A _ B _ hAB
    have hcard : (Finset.univ.filter fun v : Fin n ↦ A v ≠ B v).card = 1 := hAB
    rcases Finset.card_eq_one.mp hcard with ⟨v₀, hv₀⟩
    have heq : ∀ u : Fin n, u ≠ v₀ → A u = B u := fun u hu ↦ by
      by_contra hne
      have hm : u ∈ Finset.univ.filter (fun v : Fin n ↦ A v ≠ B v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
      rw [hv₀, Finset.mem_singleton] at hm
      exact hu hm
    let qProp := optProposalPMF (triangleMRF G lam) (triangle_vertexWeight_pos hn G lam) p
    let edgePair (σ : Fin n → Option (TriangleLabel n)) :
        PMF ({e : Sym2 (Fin n) // e ∈ G.edgeFinset} → Bool × Bool) :=
      pi fun e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset} ↦
        coupleCoins ((triangleMRF G lam).edgeAcceptProbSym2 A σ e.1)
          ((triangleMRF G lam).edgeAcceptProbSym2 B σ e.1)
    let ω : PMF ((Fin n → TriangleLabel n) × (Fin n → TriangleLabel n)) :=
      (pi qProp).bind fun σ ↦
        (edgePair σ).map fun accPair ↦
          (applyMHUpdate G A σ (fun e ↦ (accPair e).1),
           applyMHUpdate G B σ (fun e ↦ (accPair e).2))
    refine ⟨ω, ?_, ?_, ?_⟩
    · rw [triangleMH, distributedMH_step]
      simp only [ω, PMF.map_bind, PMF.map_comp]
      congr 1; funext σ
      have hm1 : (edgePair σ).map (fun accPair e ↦ (accPair e).1) =
          pi fun e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset} ↦
            coinPMF ((triangleMRF G lam).edgeAcceptProbSym2 A σ e.1) := by
        rw [← Cslib.Probability.PMF.pi_map]
        congr 1; funext e
        exact coupleCoins_map_fst (PairwiseMRF.edgeAcceptProbSym2_le_one _ _ _ _)
          (PairwiseMRF.edgeAcceptProbSym2_le_one _ _ _ _)
      calc
        (edgePair σ).map (Prod.fst ∘ fun accPair ↦
            (applyMHUpdate G A σ (fun e ↦ (accPair e).1),
             applyMHUpdate G B σ (fun e ↦ (accPair e).2)))
          = ((edgePair σ).map (fun accPair e ↦ (accPair e).1)).map (applyMHUpdate G A σ) := by
              rw [PMF.map_comp]; rfl
        _ = _ := by rw [hm1]
    · rw [triangleMH, distributedMH_step]
      simp only [ω, PMF.map_bind, PMF.map_comp]
      congr 1; funext σ
      have hm2 : (edgePair σ).map (fun accPair e ↦ (accPair e).2) =
          pi fun e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset} ↦
            coinPMF ((triangleMRF G lam).edgeAcceptProbSym2 B σ e.1) := by
        rw [← Cslib.Probability.PMF.pi_map]
        congr 1; funext e
        exact coupleCoins_map_snd (PairwiseMRF.edgeAcceptProbSym2_le_one _ _ _ _)
          (PairwiseMRF.edgeAcceptProbSym2_le_one _ _ _ _)
      calc
        (edgePair σ).map (Prod.snd ∘ fun accPair ↦
            (applyMHUpdate G A σ (fun e ↦ (accPair e).1),
             applyMHUpdate G B σ (fun e ↦ (accPair e).2)))
          = ((edgePair σ).map (fun accPair e ↦ (accPair e).2)).map (applyMHUpdate G B σ) := by
              rw [PMF.map_comp]; rfl
        _ = _ := by rw [hm2]
    · rw [hAB, Nat.cast_one, mul_one]
      -- Probability bounds on `qProp`.
      have hsumWt : ∀ v : Fin n,
          ∑ a : TriangleLabel n, (triangleMRF G lam).vertexWeight v a =
            ((3 * n + G.degree v : ℕ) : ℝ≥0) := by
        intro v
        simp only [triangleMRF_vertexWeight, Finset.sum_boole, card_validLabels G v]
      have hprob_single : ∀ (v : Fin n) (c : TriangleLabel n),
          (qProp v (some c)).toReal ≤ (p : ℝ) / (3 * (n : ℝ)) := by
        intro v c
        rw [optProposalPMF_some _ _ hp1, ← ENNReal.ofNNReal_finsetSum, hsumWt v,
          ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal,
          ENNReal.coe_toReal]
        have hwt1 : ((triangleMRF G lam).vertexWeight v c : ℝ) ≤ 1 := by
          simp only [triangleMRF_vertexWeight]; split_ifs <;> norm_num
        have hden : (3 * (n : ℝ)) ≤ (((3 * n + G.degree v : ℕ) : ℝ≥0) : ℝ) := by
          push_cast; linarith
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hdiv : ((triangleMRF G lam).vertexWeight v c : ℝ) /
            (((3 * n + G.degree v : ℕ) : ℝ≥0) : ℝ) ≤ 1 / (3 * (n : ℝ)) := by
          calc
            _ ≤ 1 / (((3 * n + G.degree v : ℕ) : ℝ≥0) : ℝ) :=
                div_le_div_of_nonneg_right hwt1 (by positivity)
            _ ≤ 1 / (3 * (n : ℝ)) := one_div_le_one_div_of_le (by positivity) hden
        have hmul := mul_le_mul_of_nonneg_left hdiv (NNReal.coe_nonneg p)
        calc
          (p : ℝ) * (((triangleMRF G lam).vertexWeight v c : ℝ) /
              (((3 * n + G.degree v : ℕ) : ℝ≥0) : ℝ))
            ≤ (p : ℝ) * (1 / (3 * (n : ℝ))) := hmul
          _ = (p : ℝ) / (3 * (n : ℝ)) := by ring
      have hprob_safe : (3 / 4 : ℝ) * (p : ℝ) ≤
          ∑ a : TriangleLabel n, (qProp v₀ (some a)).toReal *
            (match a with | Sum.inl _ => 0 | Sum.inr _ => 1) := by
        have hsum_inr :
            (∑ a : TriangleLabel n, (qProp v₀ (some a)).toReal *
                (match a with | Sum.inl _ => (0 : ℝ) | Sum.inr _ => 1)) =
              ∑ k : Fin (3 * n), (qProp v₀ (some (Sum.inr k))).toReal := by
          rw [Fintype.sum_sum_type]
          simp
        rw [hsum_inr]
        have heach : ∀ k : Fin (3 * n),
            (qProp v₀ (some (Sum.inr k))).toReal =
              (p : ℝ) / ((3 * n + G.degree v₀ : ℕ) : ℝ) := by
          intro k
          rw [optProposalPMF_some _ _ hp1, ← ENNReal.ofNNReal_finsetSum, hsumWt v₀,
            ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal,
            ENNReal.coe_toReal]
          simp only [triangleMRF_vertexWeight, isValidTriangleLabel, ite_true, NNReal.coe_one,
            NNReal.coe_natCast]
          ring
        simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hdeg : (G.degree v₀ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_le_univ (G.neighborFinset v₀) :
            G.degree v₀ ≤ n)
        have hden : ((3 * n + G.degree v₀ : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by push_cast; linarith
        have hdenPos : (0 : ℝ) < ((3 * n + G.degree v₀ : ℕ) : ℝ) := by push_cast; positivity
        rw [mul_div_assoc', le_div_iff₀ hdenPos]
        push_cast
        nlinarith [NNReal.coe_nonneg p]
      -- Deterministic edge-acceptance analysis on the support of `edgePair σ`.
      have hwt_le_one : ∀ u w (a b : TriangleLabel n),
          (triangleMRF G lam).edgeWeight u w a b ≤ 1 := by
        intro u w a b
        simp only [triangleMRF_edgeWeight]
        split_ifs
        · exact hlam
        · exact le_rfl
      have hfactor_safe : ∀ u w (x y : TriangleLabel n),
          ((∃ k, x = Sum.inr k) ∨ (∃ k, y = Sum.inr k)) →
            (triangleMRF G lam).edgeFactor u w x y = 1 := by
        intro u w x y hsafe
        have h1 : (triangleMRF G lam).edgeWeight u w x y = 1 := by
          simp only [triangleMRF_edgeWeight]
          rcases hsafe with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · cases y <;> simp [triangleEdgeEnergy]
          · cases x <;> simp [triangleEdgeEnergy]
        exact (triangleMRF G lam).edgeFactor_eq_one_of_edgeWeight_eq_max u w x y
          (h1 ▸ zero_lt_one) (fun a b ↦ h1 ▸ hwt_le_one u w a b)
      have hfactor_ne : ∀ u w (x y : TriangleLabel n), x ≠ y →
          (triangleMRF G lam).edgeFactor u w x y = 1 := by
        intro u w x y hne
        have h1 : (triangleMRF G lam).edgeWeight u w x y = 1 := by
          simp only [triangleMRF_edgeWeight]
          cases x with
          | inr _ => simp [triangleEdgeEnergy]
          | inl c₁ =>
            cases y with
            | inr _ => simp [triangleEdgeEnergy]
            | inl c₂ =>
              have hc : c₁ ≠ c₂ := fun h ↦ hne (congrArg Sum.inl h)
              simp [triangleEdgeEnergy, hc]
        exact (triangleMRF G lam).edgeFactor_eq_one_of_edgeWeight_eq_max u w x y
          (h1 ▸ zero_lt_one) (fun a b ↦ h1 ▸ hwt_le_one u w a b)
      -- For fixed `σ` and `accPair ∈ (edgePair σ).support`, bound `hammingDist` deterministically.
      have hpointwise : ∀ σ (accPair : {e : Sym2 (Fin n) // e ∈ G.edgeFinset} → Bool × Bool),
          accPair ∈ (edgePair σ).support →
          (hammingDist (applyMHUpdate G A σ (fun e ↦ (accPair e).1))
            (applyMHUpdate G B σ (fun e ↦ (accPair e).2)) : ℝ) ≤
          (if (∃ k : Fin (3 * n), σ v₀ = some (Sum.inr k)) ∧
              (∀ w ∈ G.neighborFinset v₀, σ w ≠ some (A v₀) ∧ σ w ≠ some (B v₀)) then 0 else 1) +
          ∑ u ∈ G.neighborFinset v₀,
            (if σ u = some (A v₀) ∨ σ u = some (B v₀) then (1 : ℝ) else 0) := by
        intro σ accPair hsupp
        have hsuppE : ∀ e : {e : Sym2 (Fin n) // e ∈ G.edgeFinset},
            accPair e ∈ (coupleCoins ((triangleMRF G lam).edgeAcceptProbSym2 A σ e.1)
              ((triangleMRF G lam).edgeAcceptProbSym2 B σ e.1)).support := by
          intro e
          rw [PMF.mem_support_iff, pi_apply] at hsupp
          rw [PMF.mem_support_iff]
          intro h0
          exact hsupp (Finset.prod_eq_zero (Finset.mem_univ e) h0)
        have hedge_eq : ∀ u w (huw : G.Adj u w), u ≠ v₀ → w ≠ v₀ →
            (accPair ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huw)⟩).1 =
            (accPair ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huw)⟩).2 := by
          intro u w huw hu hw
          have heqP : (triangleMRF G lam).edgeAcceptProbSym2 A σ s(u, w) =
              (triangleMRF G lam).edgeAcceptProbSym2 B σ s(u, w) := by
            simp only [PairwiseMRF.edgeAcceptProbSym2_mk, heq u hu, heq w hw]
          have hs := hsuppE ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huw)⟩
          rw [heqP] at hs
          exact coupleCoins_eq_of_eq (PairwiseMRF.edgeAcceptProbSym2_le_one _ _ _ _) hs
        have hfar : ∀ u : Fin n, u ≠ v₀ → u ∉ G.neighborFinset v₀ →
            applyMHUpdate G A σ (fun e ↦ (accPair e).1) u =
            applyMHUpdate G B σ (fun e ↦ (accPair e).2) u := by
          intro u hne hnot
          cases hsu : σ u with
          | none =>
            rw [applyMHUpdate_apply_none G A σ _ hsu, applyMHUpdate_apply_none G B σ _ hsu,
              heq u hne]
          | some c =>
            rw [applyMHUpdate_apply_some G A σ _ hsu, applyMHUpdate_apply_some G B σ _ hsu,
              heq u hne]
            have hcond : (∀ w (hw : G.Adj u w),
                (accPair ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩).1 = true) ↔
                (∀ w (hw : G.Adj u w),
                (accPair ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩).2 = true) := by
              refine forall_congr' fun w ↦ forall_congr' fun hw ↦ ?_
              have hwn : w ≠ v₀ := fun h ↦ hnot ((G.mem_neighborFinset v₀ u).mpr (h ▸ hw.symm))
              rw [hedge_eq u w hw hne hwn]
            simp [hcond]
        have hnbr : ∀ u ∈ G.neighborFinset v₀,
            ¬(σ u = some (A v₀) ∨ σ u = some (B v₀)) →
            applyMHUpdate G A σ (fun e ↦ (accPair e).1) u =
            applyMHUpdate G B σ (fun e ↦ (accPair e).2) u := by
          intro u hu hnotrb
          push Not at hnotrb
          have hadj : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
          have hne : u ≠ v₀ := (G.ne_of_adj hadj).symm
          cases hsu : σ u with
          | none =>
            rw [applyMHUpdate_apply_none G A σ _ hsu, applyMHUpdate_apply_none G B σ _ hsu,
              heq u hne]
          | some c =>
            rw [applyMHUpdate_apply_some G A σ _ hsu, applyMHUpdate_apply_some G B σ _ hsu,
              heq u hne]
            have hcA : c ≠ A v₀ := fun h ↦ hnotrb.1 (hsu.trans (congrArg some h))
            have hcB : c ≠ B v₀ := fun h ↦ hnotrb.2 (hsu.trans (congrArg some h))
            have hcond : (∀ w (hw : G.Adj u w),
                (accPair ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩).1 = true) ↔
                (∀ w (hw : G.Adj u w),
                (accPair ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩).2 = true) := by
              refine forall_congr' fun w ↦ forall_congr' fun hw ↦ ?_
              by_cases hwv : w = v₀
              · subst hwv
                have heqP : (triangleMRF G lam).edgeAcceptProbSym2 A σ s(u, w) =
                    (triangleMRF G lam).edgeAcceptProbSym2 B σ s(u, w) := by
                  simp only [PairwiseMRF.edgeAcceptProbSym2_mk, hsu, heq u hne]
                  cases σ w with
                  | none =>
                    rw [PairwiseMRF.edgeAcceptProb_some_none, PairwiseMRF.edgeAcceptProb_some_none,
                      hfactor_ne u w c (A w) hcA, hfactor_ne u w c (B w) hcB]
                  | some sw =>
                    rw [PairwiseMRF.edgeAcceptProb_some_some, PairwiseMRF.edgeAcceptProb_some_some,
                      hfactor_ne u w c (A w) hcA, hfactor_ne u w c (B w) hcB]
                have hs := hsuppE ⟨s(u, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩
                rw [heqP] at hs
                rw [coupleCoins_eq_of_eq (PairwiseMRF.edgeAcceptProbSym2_le_one _ _ _ _) hs]
              · rw [hedge_eq u w hw hne hwv]
            simp [hcond]
        have hv0 : (∃ k : Fin (3 * n), σ v₀ = some (Sum.inr k)) →
            (∀ w ∈ G.neighborFinset v₀, σ w ≠ some (A v₀) ∧ σ w ≠ some (B v₀)) →
            applyMHUpdate G A σ (fun e ↦ (accPair e).1) v₀ =
            applyMHUpdate G B σ (fun e ↦ (accPair e).2) v₀ := by
          rintro ⟨k, hk⟩ hnbrs
          have hall : ∀ w (hw : G.Adj v₀ w),
              (accPair ⟨s(v₀, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩).1 = true ∧
              (accPair ⟨s(v₀, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩).2 = true := by
            intro w hw
            have hwm : w ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ w).mpr hw
            rcases hnbrs w hwm with ⟨hnA, hnB⟩
            have hp1A : (triangleMRF G lam).edgeAcceptProbSym2 A σ s(v₀, w) = 1 := by
              simp only [PairwiseMRF.edgeAcceptProbSym2_mk, hk]
              cases hsw : σ w with
              | none =>
                rw [PairwiseMRF.edgeAcceptProb_some_none]
                exact hfactor_safe v₀ w (Sum.inr k) (A w) (Or.inl ⟨k, rfl⟩)
              | some sw =>
                have hneA : A v₀ ≠ sw := fun h ↦ hnA (hsw.trans (congrArg some h.symm))
                rw [PairwiseMRF.edgeAcceptProb_some_some, hfactor_ne v₀ w (A v₀) sw hneA,
                  hfactor_safe v₀ w (Sum.inr k) (A w) (Or.inl ⟨k, rfl⟩),
                  hfactor_safe v₀ w (Sum.inr k) sw (Or.inl ⟨k, rfl⟩), mul_one, mul_one]
            have hp1B : (triangleMRF G lam).edgeAcceptProbSym2 B σ s(v₀, w) = 1 := by
              simp only [PairwiseMRF.edgeAcceptProbSym2_mk, hk]
              cases hsw : σ w with
              | none =>
                rw [PairwiseMRF.edgeAcceptProb_some_none]
                exact hfactor_safe v₀ w (Sum.inr k) (B w) (Or.inl ⟨k, rfl⟩)
              | some sw =>
                have hneB : B v₀ ≠ sw := fun h ↦ hnB (hsw.trans (congrArg some h.symm))
                rw [PairwiseMRF.edgeAcceptProb_some_some, hfactor_ne v₀ w (B v₀) sw hneB,
                  hfactor_safe v₀ w (Sum.inr k) (B w) (Or.inl ⟨k, rfl⟩),
                  hfactor_safe v₀ w (Sum.inr k) sw (Or.inl ⟨k, rfl⟩), mul_one, mul_one]
            have hs := hsuppE ⟨s(v₀, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩
            rw [hp1A, hp1B] at hs
            exact coupleCoins_eq_true_of_one hs
          have h1 : ∀ w (hw : G.Adj v₀ w),
              (accPair ⟨s(v₀, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩).1 = true :=
            fun w hw ↦ (hall w hw).1
          have h2 : ∀ w (hw : G.Adj v₀ w),
              (accPair ⟨s(v₀, w), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hw)⟩).2 = true :=
            fun w hw ↦ (hall w hw).2
          rw [applyMHUpdate_apply_some G A σ _ hk, applyMHUpdate_apply_some G B σ _ hk]
          simp [eq_true h1, eq_true h2]
        have hham :
            (hammingDist (applyMHUpdate G A σ (fun e ↦ (accPair e).1))
              (applyMHUpdate G B σ (fun e ↦ (accPair e).2)) : ℝ) =
            ∑ u : Fin n, if applyMHUpdate G A σ (fun e ↦ (accPair e).1) u ≠
              applyMHUpdate G B σ (fun e ↦ (accPair e).2) u then (1 : ℝ) else 0 := by
          simp only [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
        rw [hham]
        have hv0not : v₀ ∉ G.neighborFinset v₀ := by simp
        rw [← Finset.sum_subset (Finset.subset_univ (insert v₀ (G.neighborFinset v₀))),
          Finset.sum_insert hv0not]
        · refine add_le_add ?_ (Finset.sum_le_sum fun u hu ↦ ?_)
          · split_ifs with hdiff hgood
            · exact absurd (hv0 hgood.1 hgood.2) hdiff
            · exact le_rfl
            · norm_num
            · norm_num
          · split_ifs with hdiff hrb
            · exact le_rfl
            · exact absurd (hnbr u hu hrb) hdiff
            · norm_num
            · exact le_rfl
        · intro u _ hnot
          rw [Finset.mem_insert, not_or] at hnot
          simp [hfar u hnot.1 hnot.2]
      -- Average `hpointwise` over `accPair` then over `σ`.
      simp only [ω, sum_bind_mul, sum_map_mul]
      have hinner : ∀ σ : Fin n → Option (TriangleLabel n),
          (∑ accPair, (edgePair σ accPair).toReal *
            (hammingDist (applyMHUpdate G A σ (fun e ↦ (accPair e).1))
              (applyMHUpdate G B σ (fun e ↦ (accPair e).2)) : ℝ)) ≤
          (if (∃ k : Fin (3 * n), σ v₀ = some (Sum.inr k)) ∧
              (∀ w ∈ G.neighborFinset v₀, σ w ≠ some (A v₀) ∧ σ w ≠ some (B v₀)) then 0 else 1) +
          ∑ u ∈ G.neighborFinset v₀,
            (if σ u = some (A v₀) ∨ σ u = some (B v₀) then (1 : ℝ) else 0) := by
        intro σ
        calc
          _ ≤ ∑ accPair, (edgePair σ accPair).toReal *
                ((if (∃ k : Fin (3 * n), σ v₀ = some (Sum.inr k)) ∧
                    (∀ w ∈ G.neighborFinset v₀, σ w ≠ some (A v₀) ∧ σ w ≠ some (B v₀)) then
                      (0 : ℝ) else 1) +
                  ∑ u ∈ G.neighborFinset v₀,
                    (if σ u = some (A v₀) ∨ σ u = some (B v₀) then (1 : ℝ) else 0)) := by
              refine Finset.sum_le_sum fun accPair _ ↦ ?_
              by_cases hs : accPair ∈ (edgePair σ).support
              · exact mul_le_mul_of_nonneg_left (hpointwise σ accPair hs) ENNReal.toReal_nonneg
              · simp [(PMF.apply_eq_zero_iff _ _).mpr hs]
          _ = _ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
      have havg := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hinner σ) (ENNReal.toReal_nonneg (a := pi qProp σ))
      -- Evaluate the two expectations under `pi qProp`.
      let GoodV0 (σ : Fin n → Option (TriangleLabel n)) : Prop :=
        (∃ k : Fin (3 * n), σ v₀ = some (Sum.inr k)) ∧
          (∀ w ∈ G.neighborFinset v₀, σ w ≠ some (A v₀) ∧ σ w ≠ some (B v₀))
      have hsum_add :
          (∑ σ, (pi qProp σ).toReal *
            ((if GoodV0 σ then (0 : ℝ) else 1) +
              ∑ u ∈ G.neighborFinset v₀,
                (if σ u = some (A v₀) ∨ σ u = some (B v₀) then (1 : ℝ) else 0))) =
          (1 - ∑ σ, (pi qProp σ).toReal * (if GoodV0 σ then (1 : ℝ) else 0)) +
          ∑ u ∈ G.neighborFinset v₀, ∑ σ, (pi qProp σ).toReal *
            (if σ u = some (A v₀) ∨ σ u = some (B v₀) then (1 : ℝ) else 0) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · have h1 : ∀ σ, (if GoodV0 σ then (0 : ℝ) else 1) =
              1 - (if GoodV0 σ then (1 : ℝ) else 0) := fun σ ↦ by split_ifs <;> norm_num
          simp_rw [h1, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]
        · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      -- Neighbor sum `≤ (2 / 3) * p`.
      have hnbr_sum :
          (∑ u ∈ G.neighborFinset v₀, ∑ σ, (pi qProp σ).toReal *
            (if σ u = some (A v₀) ∨ σ u = some (B v₀) then (1 : ℝ) else 0)) ≤
          (2 / 3 : ℝ) * (p : ℝ) := by
        have hu_le : ∀ u ∈ G.neighborFinset v₀,
            (∑ σ, (pi qProp σ).toReal *
              (if σ u = some (A v₀) ∨ σ u = some (B v₀) then (1 : ℝ) else 0)) ≤
              2 * ((p : ℝ) / (3 * (n : ℝ))) := by
          intro u _
          let f : Fin n → Option (TriangleLabel n) → ℝ := fun v a ↦
            if v = u then (if a = some (A v₀) ∨ a = some (B v₀) then 1 else 0) else 1
          have hprod : ∀ σ : Fin n → Option (TriangleLabel n),
              (if σ u = some (A v₀) ∨ σ u = some (B v₀) then (1 : ℝ) else 0) =
              ∏ v : Fin n, f v (σ v) := fun σ ↦ by
            rw [Finset.prod_eq_single u]
            · simp [f]
            · intro v _ hne; simp [f, hne]
            · intro h; exact absurd (Finset.mem_univ u) h
          simp_rw [hprod]
          rw [sum_pi_mul_prod, Finset.prod_eq_single u]
          · simp only [f, ite_true]
            have hle : ∀ a : Option (TriangleLabel n),
                (if a = some (A v₀) ∨ a = some (B v₀) then (1 : ℝ) else 0) ≤
                  (if a = some (A v₀) then 1 else 0) + (if a = some (B v₀) then 1 else 0) :=
              fun a ↦ by split_ifs <;> first | linarith | tauto
            calc
              _ ≤ ∑ a, (qProp u a).toReal *
                    ((if a = some (A v₀) then (1 : ℝ) else 0) +
                     (if a = some (B v₀) then (1 : ℝ) else 0)) :=
                  Finset.sum_le_sum fun a _ ↦
                    mul_le_mul_of_nonneg_left (hle a) ENNReal.toReal_nonneg
              _ = (qProp u (some (A v₀))).toReal + (qProp u (some (B v₀))).toReal := by
                  simp_rw [mul_add, Finset.sum_add_distrib]
                  have hsing : ∀ x : Option (TriangleLabel n),
                      ∑ a, (qProp u a).toReal * (if a = x then (1 : ℝ) else 0) =
                        (qProp u x).toReal := fun x ↦ by
                    rw [Finset.sum_eq_single x (fun b _ hne ↦ by simp [hne])
                      (fun h ↦ absurd (Finset.mem_univ x) h)]
                    simp
                  rw [hsing, hsing]
              _ ≤ (p : ℝ) / (3 * (n : ℝ)) + (p : ℝ) / (3 * (n : ℝ)) :=
                  add_le_add (hprob_single u (A v₀)) (hprob_single u (B v₀))
              _ = 2 * ((p : ℝ) / (3 * (n : ℝ))) := by ring
          · intro v _ hne
            have hfv : ∀ a, f v a = 1 := fun a ↦ by simp [f, hne]
            simp [hfv, sum_toReal]
          · intro h; exact absurd (Finset.mem_univ u) h
        have hdeg : ((G.neighborFinset v₀).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_le_univ (G.neighborFinset v₀) :
            (G.neighborFinset v₀).card ≤ n)
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        calc
          _ ≤ ∑ _u ∈ G.neighborFinset v₀, (2 * ((p : ℝ) / (3 * (n : ℝ)))) :=
              Finset.sum_le_sum hu_le
          _ = ((G.neighborFinset v₀).card : ℝ) * (2 * ((p : ℝ) / (3 * (n : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (2 * ((p : ℝ) / (3 * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_right hdeg (by positivity)
          _ = (2 / 3 : ℝ) * (p : ℝ) := by field_simp
      -- `GoodV0` probability `≥ (3 / 4) * p * (1 - (2 / 3) * p)`.
      have hgood_ge : (3 / 4 : ℝ) * (p : ℝ) * (1 - (2 / 3 : ℝ) * (p : ℝ)) ≤
          ∑ σ, (pi qProp σ).toReal * (if GoodV0 σ then (1 : ℝ) else 0) := by
        let S := insert v₀ (G.neighborFinset v₀)
        let f : Fin n → Option (TriangleLabel n) → ℝ := fun v a ↦
          if v = v₀ then (if ∃ k : Fin (3 * n), a = some (Sum.inr k) then 1 else 0)
          else if v ∈ G.neighborFinset v₀ then
            (if a ≠ some (A v₀) ∧ a ≠ some (B v₀) then 1 else 0)
          else 1
        have hprod : ∀ σ, (if GoodV0 σ then (1 : ℝ) else 0) = ∏ v : Fin n, f v (σ v) := by
          intro σ
          by_cases hg : GoodV0 σ
          · rw [ite_eq_left hg]
            symm; refine Finset.prod_eq_one fun v _ ↦ ?_
            dsimp only [f]
            by_cases hv : v = v₀
            · subst hv; simp [hg.1]
            · by_cases hvm : v ∈ G.neighborFinset v₀
              · simp [hv, hvm, hg.2 v hvm]
              · simp [hv, hvm]
          · rw [ite_eq_right hg]
            by_cases h1 : ∃ k : Fin (3 * n), σ v₀ = some (Sum.inr k)
            · have h2 : ∃ w ∈ G.neighborFinset v₀, ¬(σ w ≠ some (A v₀) ∧ σ w ≠ some (B v₀)) := by
                by_contra hall
                apply hg
                refine ⟨h1, fun w hw ↦ ?_⟩
                by_contra hbad
                exact hall ⟨w, hw, hbad⟩
              rcases h2 with ⟨w, hwm, hnot⟩
              have hwn : w ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hwm)).symm
              symm; refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
              simp only [f, ite_eq_right hwn, ite_eq_left hwm, ite_eq_right hnot]
            · symm; refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
              simp [f, h1]
        simp_rw [hprod]
        rw [sum_pi_mul_prod]
        have hv0not : v₀ ∉ G.neighborFinset v₀ := by simp
        rw [← Finset.prod_subset (Finset.subset_univ S), Finset.prod_insert hv0not]
        · have hv0_fac : (3 / 4 : ℝ) * (p : ℝ) ≤ ∑ a, (qProp v₀ a).toReal * f v₀ a := by
            have hle :
                (∑ a : TriangleLabel n, (qProp v₀ (some a)).toReal *
                    (match a with | Sum.inl _ => (0 : ℝ) | Sum.inr _ => 1)) ≤
                  ∑ a : Option (TriangleLabel n), (qProp v₀ a).toReal * f v₀ a := by
              rw [Fintype.sum_option]
              have hnone : (qProp v₀ none).toReal * f v₀ none = 0 := by simp [f]
              rw [hnone, zero_add]
              refine Finset.sum_le_sum fun a _ ↦ ?_
              cases a with
              | inl _ => simp [f]
              | inr k => simp [f]
            exact hprob_safe.trans hle
          have hw_fac : ∀ w ∈ G.neighborFinset v₀,
              1 - 2 * ((p : ℝ) / (3 * (n : ℝ))) ≤ ∑ a, (qProp w a).toReal * f w a := by
            intro w hwm
            have hwn : w ≠ v₀ := (G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hwm)).symm
            have hcomp : ∀ a : Option (TriangleLabel n),
                1 - ((if a = some (A v₀) then (1 : ℝ) else 0) +
                     (if a = some (B v₀) then (1 : ℝ) else 0)) ≤ f w a := by
              intro a
              simp only [f, ite_eq_right hwn, ite_eq_left hwm]
              by_cases h1 : a = some (A v₀) <;> by_cases h2 : a = some (B v₀) <;>
                simp [h1, h2] <;> split_ifs <;> norm_num
            have hsum_s : ∀ c : TriangleLabel n,
                ∑ a, (qProp w a).toReal * (if a = some c then (1 : ℝ) else 0) =
                  (qProp w (some c)).toReal := fun c ↦ by
              rw [Finset.sum_eq_single (some c)]
              · simp
              · intro a _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            calc
              1 - 2 * ((p : ℝ) / (3 * (n : ℝ)))
                ≤ 1 - ((qProp w (some (A v₀))).toReal + (qProp w (some (B v₀))).toReal) := by
                    linarith [hprob_single w (A v₀), hprob_single w (B v₀)]
              _ = ∑ a, (qProp w a).toReal *
                    (1 - ((if a = some (A v₀) then (1 : ℝ) else 0) +
                          (if a = some (B v₀) then (1 : ℝ) else 0))) := by
                    simp_rw [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib,
                      Finset.sum_add_distrib, sum_toReal, hsum_s]
              _ ≤ ∑ a, (qProp w a).toReal * f w a :=
                    Finset.sum_le_sum fun a _ ↦
                      mul_le_mul_of_nonneg_left (hcomp a) ENNReal.toReal_nonneg
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hx0 : 0 ≤ 2 * ((p : ℝ) / (3 * (n : ℝ))) := by positivity
          have hx1 : 2 * ((p : ℝ) / (3 * (n : ℝ))) ≤ 1 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            rw [hpR]; rw [mul_div_assoc', div_le_one (by positivity)]; linarith
          have hbern : ∀ d : ℕ, 1 - (d : ℝ) * (2 * ((p : ℝ) / (3 * (n : ℝ)))) ≤
              (1 - 2 * ((p : ℝ) / (3 * (n : ℝ)))) ^ d := fun d ↦ by
            induction d with
            | zero => simp
            | succ d ih =>
              rw [pow_succ, Nat.cast_succ]
              have hdx : 0 ≤ (d : ℝ) * (2 * ((p : ℝ) / (3 * (n : ℝ)))) ^ 2 := by positivity
              have h1m : 0 ≤ 1 - 2 * ((p : ℝ) / (3 * (n : ℝ))) := sub_nonneg.mpr hx1
              calc
                1 - ((d : ℝ) + 1) * (2 * ((p : ℝ) / (3 * (n : ℝ))))
                  ≤ (1 - (d : ℝ) * (2 * ((p : ℝ) / (3 * (n : ℝ))))) *
                      (1 - 2 * ((p : ℝ) / (3 * (n : ℝ)))) := by nlinarith
                _ ≤ _ := mul_le_mul_of_nonneg_right ih h1m
          have hdeg : ((G.neighborFinset v₀).card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by simpa using Finset.card_le_univ (G.neighborFinset v₀) :
              (G.neighborFinset v₀).card ≤ n)
          have hprod_ge : 1 - (2 / 3 : ℝ) * (p : ℝ) ≤
              ∏ w ∈ G.neighborFinset v₀, ∑ a, (qProp w a).toReal * f w a := by
            calc
              1 - (2 / 3 : ℝ) * (p : ℝ)
                = 1 - (n : ℝ) * (2 * ((p : ℝ) / (3 * (n : ℝ)))) := by field_simp
              _ ≤ 1 - ((G.neighborFinset v₀).card : ℝ) * (2 * ((p : ℝ) / (3 * (n : ℝ)))) := by
                  linarith [mul_le_mul_of_nonneg_right hdeg hx0]
              _ ≤ (1 - 2 * ((p : ℝ) / (3 * (n : ℝ)))) ^ (G.neighborFinset v₀).card :=
                  hbern _
              _ = ∏ _w ∈ G.neighborFinset v₀, (1 - 2 * ((p : ℝ) / (3 * (n : ℝ)))) := by
                  rw [Finset.prod_const]
              _ ≤ _ := by
                  revert hw_fac
                  refine Finset.induction_on (G.neighborFinset v₀) (fun _ ↦ le_rfl)
                    fun w s hws ih hge ↦ ?_
                  rw [Finset.prod_insert hws, Finset.prod_insert hws]
                  exact mul_le_mul (hge w (Finset.mem_insert_self w s))
                    (ih fun u hu ↦ hge u (Finset.mem_insert_of_mem hu))
                    (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr hx1)
                    ((sub_nonneg.mpr hx1).trans (hge w (Finset.mem_insert_self w s)))
          exact mul_le_mul hv0_fac hprod_ge (by rw [hpR]; norm_num)
            (Finset.sum_nonneg fun a _ ↦
              mul_nonneg ENNReal.toReal_nonneg (by simp only [f, ite_true]; split_ifs <;> norm_num))
        · intro v _ hnot
          rw [Finset.mem_insert, not_or] at hnot
          have hfv : ∀ a, f v a = 1 := fun a ↦ by
            simp only [f, ite_eq_right hnot.1, ite_eq_right hnot.2]
          simp [hfv, sum_toReal]
      have hfinal :
          1 - (3 / 4 : ℝ) * (p : ℝ) * (1 - (2 / 3 : ℝ) * (p : ℝ)) + (2 / 3 : ℝ) * (p : ℝ) =
            1 - 1 / 288 := by
        rw [hpR]; norm_num
      linarith
  have hdist :
      dist ((triangleMH hn G lam p ^ t) X) ((triangleMRF G lam).pmf hZ) ≤
        (1 - 1 / 288 : ℝ) ^ t * (n : ℝ) := by
    have hcardV : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
    simpa only [hcardV] using hstat.dist_le_of_pathCoupling_on hsuppPi hmetric hclosed
      (by norm_num : (0 : ℝ) ≤ 1 - 1 / 288) hc
      (fun A _ B _ ↦ by
        exact_mod_cast (by simpa using hammingDist_le_card_fintype (x := A) (y := B) :
          hammingDist A B ≤ n))
      t hX
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1exp : (1 - 1 / 288 : ℝ) ≤ Real.exp (-(1 / 288 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 288 : ℝ))]
  have htR : 288 * (Real.log (n : ℝ) - Real.log δ) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ht)
  calc
    dist ((triangleMH hn G lam p ^ t) X) ((triangleMRF G lam).pmf hZ)
      ≤ (1 - 1 / 288 : ℝ) ^ t * (n : ℝ) := hdist
    _ ≤ Real.exp (-(1 / 288 : ℝ)) ^ t * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h1exp t) hnpos.le
    _ = Real.exp (-((1 / 288 : ℝ) * (t : ℝ)) + Real.log (n : ℝ)) := by
        rw [← Real.exp_nat_mul, Real.exp_add, Real.exp_log hnpos]; ring_nf
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

/-! ### Congested Clique Lower Bound Reductions (Theorem `lowerBound`, lines 98 & 286) -/

/-- Local neighborhood input at machine `v : Fin n` representing a simple graph `G` on `Fin n`. -/
@[expose] def graphInput {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Fin n → Bool :=
  fun w ↦ decide (G.Adj v w)

/-- `graphInput G v w` is `true` iff `G.Adj v w`. -/
theorem graphInput_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v w : Fin n) : graphInput G v w = true ↔ G.Adj v w :=
  decide_eq_true_iff

/-- Local input at machine `v : Fin n` providing both `graphInput G v` and the known value
`Z(0)` at machine `0` (`none` at all other machines). -/
noncomputable def graphInputWithZ0 {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) : (Fin n → Bool) × Option ℝ :=
  (graphInput G v, if v.1 = 0 then some ((triangleGibbsModel hn G).partitionFunction 0) else none)

/-- **Theorem `lowerBound` (known-`Z(0)` version, Section 5, line 286)**:
If an `R`-round randomized Congested Clique protocol `P` receives each machine's local adjacency
row together with the known value `Z(0)` at machine `0` and outputs (via `extract` at machine `0`)
an `ε`-multiplicative approximation of `Z(∞)` for `triangleGibbsModel hn G` with probability at
least `p` (where `0 ≤ ε ≤ 1 / (32 * n²)`), then there is an `R`-round randomized Congested Clique
protocol `Q` (with the exact same round complexity and message alphabet) deciding `HasTriangle G`
at machine `0` with probability at least `p`. -/
theorem lowerBound_of_known_Z0.{v, w, s, r} {n : ℕ} (hn : 1 ≤ n) {ε p : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (32 * (n : ℝ) ^ 2))
    {Msg : Type v} {LocalOut : Fin n → Type w}
    (P : RandCCProtocol.{0, v, w, s, r} n (fun _ ↦ (Fin n → Bool) × Option ℝ) Msg LocalOut)
    (extract : LocalOut ⟨0, hn⟩ → ℝ)
    (happrox : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      p ≤ ((P.runPMF (graphInputWithZ0 hn G)).toOuterMeasure
        {out | let est : ℝ := extract (out ⟨0, hn⟩)
               (1 - ε) * (triangleGibbsModel hn G).partitionFunctionInfty ≤ est ∧
               est ≤ (1 + ε) * (triangleGibbsModel hn G).partitionFunctionInfty}).toReal) :
    ∃ Q : RandCCProtocol.{0, v, 0, s, r} n (fun _ ↦ (Fin n → Bool) × Option ℝ) Msg (fun _ ↦ Bool),
      Q.rounds = P.rounds ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        p ≤ ((Q.runPMF (graphInputWithZ0 hn G)).toOuterMeasure
          {out | out ⟨0, hn⟩ = true ↔ HasTriangle G}).toReal := by
  classical
  -- Keep the initial `Option ℝ` (`Z(0)` at machine `0`) alongside `P`'s execution so machine `0`
  -- can compare `est < (1 - 1 / (32 * n²)) * Z(0)` locally in `0` extra rounds.
  let Qdet : CCProtocol.{r, v, 0, s} n
      (fun v ↦ ((Fin n → Bool) × Option ℝ) × P.Rand v) Msg (fun _ ↦ Bool) :=
    { rounds := P.protocol.rounds
      State := fun v ↦ P.protocol.State v × Option ℝ
      init := fun v x ↦ (P.protocol.init v x, x.1.2)
      send := fun k v st w ↦ P.protocol.send k v st.1 w
      step := fun k v st inbox ↦ (P.protocol.step k v st.1 inbox, st.2)
      out := fun v st ↦
        if hv : v = ⟨0, hn⟩ then
          match st.2 with
          | none => false
          | some z0 =>
            decide (extract (hv ▸ P.protocol.out v st.1) < (1 - 1 / (32 * (n : ℝ) ^ 2)) * z0)
        else
          false }
  let Q : RandCCProtocol.{0, v, 0, s, r} n
      (fun _ ↦ (Fin n → Bool) × Option ℝ) Msg (fun _ ↦ Bool) :=
    { Rand := P.Rand
      finiteRand := P.finiteRand
      randPMF := P.randPMF
      protocol := Qdet }
  refine ⟨Q, ?_, fun G _ ↦ ?_⟩
  · rw [RandCCProtocol.rounds_eq, RandCCProtocol.rounds_eq]
  let inp := graphInputWithZ0 hn G
  have hrun : ∀ r : ∀ v, P.Rand v,
      Qdet.run (fun v ↦ (inp v, r v)) ⟨0, hn⟩ =
        decide (extract (P.protocol.run (fun v ↦ (inp v, r v)) ⟨0, hn⟩) <
          (1 - 1 / (32 * (n : ℝ) ^ 2)) * (triangleGibbsModel hn G).partitionFunction 0) := by
    intro r
    have hAt : ∀ (k : ℕ) (hk : k ≤ P.protocol.rounds) (v : Fin n),
        Qdet.runAt (fun v ↦ (inp v, r v)) k hk v =
          (P.protocol.runAt (fun v ↦ (inp v, r v)) k hk v, (inp v).2) := by
      intro k hk
      induction k with
      | zero => intro v; rw [CCProtocol.runAt_zero, CCProtocol.runAt_zero]
      | succ k ih =>
        intro v
        rw [CCProtocol.runAt_succ, CCProtocol.runAt_succ]
        dsimp only [Qdet]
        rw [ih (Nat.le_of_succ_le hk) v]
        congr 1
        refine congrArg (P.protocol.step ⟨k, hk⟩ v _) ?_
        funext u
        rw [ih (Nat.le_of_succ_le hk) u]
    rw [CCProtocol.run_eq, CCProtocol.run_eq]
    dsimp only
    rw [hAt P.protocol.rounds le_rfl ⟨0, hn⟩]
    dsimp only [Qdet, inp, graphInputWithZ0]
    simp only [dite_true, ite_true]
    rfl
  let goodP : Set (∀ v, LocalOut v) :=
    {out | let est : ℝ := extract (out ⟨0, hn⟩)
           (1 - ε) * (triangleGibbsModel hn G).partitionFunctionInfty ≤ est ∧
           est ≤ (1 + ε) * (triangleGibbsModel hn G).partitionFunctionInfty}
  let goodQ : Set (Fin n → Bool) :=
    {out | out ⟨0, hn⟩ = true ↔ HasTriangle G}
  have hsub : (fun r : ∀ v, P.Rand v ↦ P.protocol.run (fun v ↦ (inp v, r v))) ⁻¹' goodP ⊆
      (fun r : ∀ v, P.Rand v ↦ Qdet.run (fun v ↦ (inp v, r v))) ⁻¹' goodQ := by
    intro r hr
    rcases hr with ⟨hlo, hhi⟩
    change Qdet.run (fun v ↦ (inp v, r v)) ⟨0, hn⟩ = true ↔ HasTriangle G
    rw [hrun r, decide_eq_true_iff]
    exact triangle_gap_iff hn G hε0 hε hlo hhi
  have hmono : (P.runPMF inp).toOuterMeasure goodP ≤ (Q.runPMF inp).toOuterMeasure goodQ := by
    let _ := P.finiteRand
    rw [RandCCProtocol.runPMF_eq, RandCCProtocol.runPMF_eq, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply]
    exact (pi P.randPMF).toOuterMeasure.mono hsub
  have hneTop : (Q.runPMF inp).toOuterMeasure goodQ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Q.runPMF inp).toOuterMeasure.mono (Set.subset_univ _) |>.trans_eq
        (by
          change (Q.runPMF inp).toOuterMeasure Set.univ = 1
          rw [PMF.toOuterMeasure_apply]
          simp only [Set.indicator_univ]
          exact (Q.runPMF inp).tsum_coe))
  exact (happrox G).trans (ENNReal.toReal_mono hneTop hmono)

/-- **Theorem `lowerBound` (1-round `Z(0)` computation version, Section 5, lines 98 & 286)**:
Any `R`-round randomized Congested Clique algorithm that takes each machine's local adjacency row
`graphInput G v` and approximates `(triangleGibbsModel hn G).partitionFunctionInfty` within
multiplicative error `ε ≤ 1 / (32 * n²)` with probability at least `p` yields an `(R + 1)`-round
randomized Congested Clique algorithm deciding `HasTriangle G` at machine `0` with probability at
least `p` (computing `Z(0) = ∏_v (3 * n + deg v)` in `1` extra round via `gatherAtZero`). -/
theorem lowerBound.{v, w, s, r} {n : ℕ} (hn : 1 ≤ n) {ε p : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (32 * (n : ℝ) ^ 2))
    {Msg : Type v} {LocalOut : Fin n → Type w}
    (P : RandCCProtocol.{0, v, w, s, r} n (fun _ ↦ Fin n → Bool) Msg LocalOut)
    (extract : LocalOut ⟨0, hn⟩ → ℝ)
    (happrox : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      p ≤ ((P.runPMF (graphInput G)).toOuterMeasure
        {out | let est : ℝ := extract (out ⟨0, hn⟩)
               (1 - ε) * (triangleGibbsModel hn G).partitionFunctionInfty ≤ est ∧
               est ≤ (1 + ε) * (triangleGibbsModel hn G).partitionFunctionInfty}).toReal) :
    ∃ Q : RandCCProtocol.{0, v, 0, max s r, r} n (fun _ ↦ Fin n → Bool) (ℕ ⊕ Msg) (fun _ ↦ Bool),
      Q.rounds = P.rounds + 1 ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        p ≤ ((Q.runPMF (graphInput G)).toOuterMeasure
          {out | out ⟨0, hn⟩ = true ↔ HasTriangle G}).toReal := by
  classical
  -- Round 1: `gatherAtZero` gathers all vertex degrees at machine `0`, which computes `Z(0)`.
  let computeZ0 : CCProtocol.{0, 0, 0, 0} n (fun _ ↦ Fin n → Bool) ℕ
      (fun _ ↦ (Fin n → Bool) × Option ℝ) :=
    ((gatherAtZero (n := n) (α := ℕ)).comapInput
        (fun _ row ↦ (Finset.univ.filter fun w ↦ row w = true).card)
      |>.withInput).mapOut fun v pair ↦
        (pair.1, if v.1 = 0 then
          pair.2.map fun degs ↦ ∏ w : Fin n, ((3 * n + degs w : ℕ) : ℝ)
        else none)
  have hZ0_run : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      computeZ0.run (graphInput G) = graphInputWithZ0 hn G := by
    intro G _
    funext v
    dsimp only [computeZ0, graphInputWithZ0]
    rw [CCProtocol.run_mapOut, CCProtocol.run_withInput, CCProtocol.run_comapInput]
    dsimp only
    refine Prod.ext rfl ?_
    by_cases hv : v.1 = 0
    · rw [ite_eq_left hv, ite_eq_left hv]
      have hzero : v = ⟨0, hn⟩ := Fin.ext hv
      subst hzero
      rw [run_gatherAtZero (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)]
      dsimp only [Option.map]
      congr 1
      rw [triangleModel_partitionFunction_zero hn G]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hdeg : (Finset.univ.filter fun u : Fin n ↦ graphInput G w u = true).card =
          G.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [graphInput, SimpleGraph.mem_neighborFinset]
      rw [hdeg]
    · rw [ite_eq_right hv, ite_eq_right hv]
  let Pknown : RandCCProtocol.{0, v, w, s, r} n (fun _ ↦ (Fin n → Bool) × Option ℝ) Msg LocalOut :=
    P.comapInput (fun _ x ↦ x.1)
  have hPknown_approx : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      p ≤ ((Pknown.runPMF (graphInputWithZ0 hn G)).toOuterMeasure
        {out | let est : ℝ := extract (out ⟨0, hn⟩)
               (1 - ε) * (triangleGibbsModel hn G).partitionFunctionInfty ≤ est ∧
               est ≤ (1 + ε) * (triangleGibbsModel hn G).partitionFunctionInfty}).toReal := by
    intro G _
    have hEq : Pknown.runPMF (graphInputWithZ0 hn G) = P.runPMF (graphInput G) := by
      rw [RandCCProtocol.runPMF_comapInput]; rfl
    rw [hEq]
    exact happrox G
  rcases lowerBound_of_known_Z0 hn hε0 hε Pknown extract hPknown_approx with
    ⟨Qknown, hQrounds, hQdec⟩
  by_cases hM : Nonempty Msg
  · let _ : Inhabited Msg := Classical.inhabited_of_nonempty hM
    let Q : RandCCProtocol.{0, v, 0, max s r, r} n
        (fun _ ↦ Fin n → Bool) (ℕ ⊕ Msg) (fun _ ↦ Bool) :=
      RandCCProtocol.preSeqDet computeZ0 Qknown
    refine ⟨Q, ?_, fun G _ ↦ ?_⟩
    · rw [RandCCProtocol.rounds_preSeqDet, hQrounds, RandCCProtocol.rounds_comapInput]
      dsimp only [computeZ0]
      rw [CCProtocol.rounds_mapOut, CCProtocol.rounds_withInput, CCProtocol.rounds_comapInput,
        gatherAtZero_rounds]
      omega
    · rw [RandCCProtocol.runPMF_preSeqDet, hZ0_run G]
      exact hQdec G
  · have hR0 : P.rounds = 0 := by
      by_contra hne
      have hpos : 0 < P.protocol.rounds := Nat.pos_of_ne_zero (by rwa [← RandCCProtocol.rounds_eq])
      rcases (P.randPMF ⟨0, hn⟩).support_nonempty with ⟨r0, _⟩
      exact hM ⟨P.protocol.send ⟨0, hpos⟩ ⟨0, hn⟩
        (P.protocol.init ⟨0, hn⟩ (fun _ ↦ false, r0)) ⟨0, hn⟩⟩
    have hQ0 : Qknown.rounds = 0 :=
      hQrounds.trans ((RandCCProtocol.rounds_comapInput P _).trans hR0)
    let Q : RandCCProtocol.{0, v, 0, max s r, r} n
        (fun _ ↦ Fin n → Bool) (ℕ ⊕ Msg) (fun _ ↦ Bool) :=
      { Rand := Qknown.Rand
        finiteRand := Qknown.finiteRand
        randPMF := Qknown.randPMF
        protocol :=
          { rounds := computeZ0.rounds
            State := fun v ↦ ULift.{max s r, 0} (computeZ0.State v) × Qknown.Rand v
            init := fun v x ↦ (ULift.up (computeZ0.init v x.1), x.2)
            send := fun k v st w ↦ Sum.inl (computeZ0.send k v st.1.down w)
            step := fun k v st inbox ↦
              (ULift.up (computeZ0.step k v st.1.down (fun u ↦ (inbox u).elim id (fun _ ↦ 0))),
                st.2)
            out := fun v st ↦
              Qknown.protocol.out v (Qknown.protocol.init v (computeZ0.out v st.1.down, st.2)) } }
    refine ⟨Q, ?_, fun G _ ↦ ?_⟩
    · rw [RandCCProtocol.rounds_eq]
      dsimp only [Q, computeZ0]
      rw [CCProtocol.rounds_mapOut, CCProtocol.rounds_withInput, CCProtocol.rounds_comapInput,
        gatherAtZero_rounds, hR0]
    · have hQrun : Q.runPMF (graphInput G) = Qknown.runPMF (computeZ0.run (graphInput G)) := by
        rw [RandCCProtocol.runPMF_eq, RandCCProtocol.runPMF_eq]
        congr 1
        funext t
        have hAt : ∀ (k : ℕ) (hk : k ≤ computeZ0.rounds) (v : Fin n),
            Q.protocol.runAt (fun v ↦ (graphInput G v, t v)) k hk v =
              (ULift.up (computeZ0.runAt (graphInput G) k hk v), t v) := by
          intro k hk
          induction k with
          | zero => intro v; rw [CCProtocol.runAt_zero, CCProtocol.runAt_zero]
          | succ k ih =>
            intro v
            rw [CCProtocol.runAt_succ, CCProtocol.runAt_succ]
            dsimp only [Q]
            rw [ih (Nat.le_of_succ_le hk) v]
            congr 2
            refine congrArg (computeZ0.step ⟨k, hk⟩ v _) ?_
            funext u
            rw [ih (Nat.le_of_succ_le hk) u]
            rfl
        funext v
        have hQknown_out :
            Qknown.protocol.run (fun v ↦ (computeZ0.run (graphInput G) v, t v)) v =
              Qknown.protocol.out v
                (Qknown.protocol.init v (computeZ0.run (graphInput G) v, t v)) := by
          rw [CCProtocol.run_eq]
          dsimp only
          have h0 : Qknown.protocol.rounds = 0 := by rwa [← RandCCProtocol.rounds_eq]
          have hAt0 : ∀ (k : ℕ) (hk : k ≤ Qknown.protocol.rounds), k = 0 →
              Qknown.protocol.runAt (fun v ↦ (computeZ0.run (graphInput G) v, t v)) k hk v =
                Qknown.protocol.init v (computeZ0.run (graphInput G) v, t v) := by
            intro k hk hk0; subst hk0; rw [CCProtocol.runAt_zero]
          rw [hAt0 Qknown.protocol.rounds le_rfl h0]
        rw [hQknown_out, CCProtocol.run_eq, CCProtocol.run_eq]
        dsimp only [Q]
        rw [hAt computeZ0.rounds le_rfl v]
      rw [hQrun, hZ0_run G]
      exact hQdec G

end TriangleModel

end Papers.arxiv_2508_13083
