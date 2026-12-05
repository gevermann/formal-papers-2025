module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.SparseEquations
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Symmetric Distributions from Shallow Circuits

This module defines the core mathematical objects of the paper:
$d$-local Boolean functions and their dependency hypergraphs, coordinate restrictions,
output and Hamming-weight distributions, symmetrization, biased product and binomial
distributions, dyadic representation error, sparse low-degree $\mathbb{F}_2$-polynomials,
and the exact classification conjecture.

## Main definitions

- `DependsOn`, `depInputs`, `depOutputs`, `IsLocal`, `restrictFunc`: input-output
  dependencies, locality, and partial-assignment restrictions of Boolean maps.
- `Hypergraph`, `Hypergraph.incident`, `Hypergraph.neighborhood`, `Hypergraph.deleteEdges`,
  `depHypergraph`: dependency hypergraph model of $d$-local functions.
- `outputDist`, `marginal`, `coordMarginal`, `IsProductDist`, `weightDist`, `symmetrize`,
  `IsSymmetric`: discrete distributions on $\{0,1\}^n$, weight projections, and symmetry.
- `biasedBit`, `biasedProduct`, `binPMF`, `evenUniform`, `oddUniform`, `binRepErr`:
  canonical target distributions and dyadic distance.
- `IsKWiseBiased`, `HasSparseF2Rep`, `ExactClassificationConjecture`: biased $k$-wise
  independence, sparse low-degree $\mathbb{F}_2$-polynomials, and Conjecture 1.3.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-! ### Locality, dependencies, and restrictions -/

/-- Input bit `j` affects output bit `i` of `f : BitString m → BitString n`. -/
@[expose] def DependsOn {m n : ℕ} (f : BitString m → BitString n) (j : Fin m) (i : Fin n) : Prop :=
  ∃ x : BitString m, f (Function.update x j (!x j)) i ≠ f x i

/-- The finite set of input bits affecting output bit `i`. -/
noncomputable def depInputs {m n : ℕ} (f : BitString m → BitString n) (i : Fin n) :
    Finset (Fin m) :=
  have := Classical.decPred (fun j => DependsOn f j i)
  Finset.univ.filter (fun j => DependsOn f j i)

/-- The finite set of output bits affected by input bit `j`. -/
noncomputable def depOutputs {m n : ℕ} (f : BitString m → BitString n) (j : Fin m) :
    Finset (Fin n) :=
  have := Classical.decPred (fun i => DependsOn f j i)
  Finset.univ.filter (fun i => DependsOn f j i)

/-- A map `f : BitString m → BitString n` is `d`-local if every output bit depends on at most
`d` input bits. -/
@[expose] def IsLocal (d : ℕ) {m n : ℕ} (f : BitString m → BitString n) : Prop :=
  ∀ i : Fin n, (depInputs f i).card ≤ d

/-- Restrict `f` by fixing input coordinates in `S` according to `ρ` while keeping the same
ambient domain `BitString m` (inputs in `S` are ignored). -/
@[expose] def restrictFunc {m n : ℕ} (f : BitString m → BitString n) (S : Finset (Fin m))
    (ρ : BitString m) : BitString m → BitString n :=
  fun x => f (S.piecewise ρ x)

theorem restrictFunc_apply {m n : ℕ} (f : BitString m → BitString n) (S : Finset (Fin m))
    (ρ x : BitString m) :
    restrictFunc f S ρ x = f (S.piecewise ρ x) :=
  rfl

theorem mem_depInputs_iff {m n : ℕ} (f : BitString m → BitString n) (i : Fin n) (j : Fin m) :
    j ∈ depInputs f i ↔ DependsOn f j i := by
  classical
  simp [depInputs]

theorem mem_depOutputs_iff {m n : ℕ} (f : BitString m → BitString n) (j : Fin m) (i : Fin n) :
    i ∈ depOutputs f j ↔ DependsOn f j i := by
  classical
  simp [depOutputs]

theorem mem_depInputs_iff_mem_depOutputs {m n : ℕ} (f : BitString m → BitString n)
    (i : Fin n) (j : Fin m) : j ∈ depInputs f i ↔ i ∈ depOutputs f j := by
  rw [mem_depInputs_iff, mem_depOutputs_iff]

/-- If `x` and `y` agree on all inputs affecting output bit `i`, then `f x i = f y i`. -/
theorem eq_of_eq_on_depInputs {m n : ℕ} (f : BitString m → BitString n) {i : Fin n}
    {x y : BitString m} (hxy : ∀ j ∈ depInputs f i, x j = y j) : f x i = f y i := by
  classical
  have key : ∀ (k : ℕ) (x y : BitString m),
      (Finset.univ.filter (fun j => x j ≠ y j)).card = k →
      (∀ j ∈ depInputs f i, x j = y j) → f x i = f y i := by
    intro k
    induction k with
    | zero =>
      intro x y hk _
      have hEq : x = y := by
        ext j
        by_contra hne
        have hmem : j ∈ Finset.univ.filter (fun j => x j ≠ y j) := by simp [hne]
        have hpos : 0 < (Finset.univ.filter (fun j => x j ≠ y j)).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      rw [hEq]
    | succ k ih =>
      intro x y hk hagree
      have hne : (Finset.univ.filter (fun j => x j ≠ y j)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀⟩ := hne
      have hxj₀ : x j₀ ≠ y j₀ := (Finset.mem_filter.mp hj₀).2
      have hnotdep : ¬DependsOn f j₀ i := by
        intro hdep
        exact hxj₀ (hagree j₀ ((mem_depInputs_iff f i j₀).mpr hdep))
      let x' : BitString m := Function.update x j₀ (!x j₀)
      have hstep : f x' i = f x i := by
        by_contra hdiff
        exact hnotdep ⟨x, hdiff⟩
      have hx'j₀ : x' j₀ = y j₀ := by
        simp only [x', Function.update_self]
        cases hx : x j₀ <;> cases hy : y j₀ <;> simp_all
      have hfilt : Finset.univ.filter (fun j => x' j ≠ y j) =
          (Finset.univ.filter (fun j => x j ≠ y j)).erase j₀ := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [hx'j₀]
        · simp [x', hj]
      have hcard' : (Finset.univ.filter (fun j => x' j ≠ y j)).card = k := by
        rw [hfilt, Finset.card_erase_of_mem hj₀, hk]
        omega
      have hagree' : ∀ j ∈ depInputs f i, x' j = y j := by
        intro j hj
        by_cases hjj₀ : j = j₀
        · subst hjj₀; exact hx'j₀
        · simp [x', Function.update_of_ne hjj₀, hagree j hj]
      rw [← hstep]
      exact ih x' y hcard' hagree'
  exact key _ x y rfl hxy

theorem sum_card_depOutputs_eq_sum_card_depInputs {m n : ℕ} (f : BitString m → BitString n) :
    ∑ j : Fin m, (depOutputs f j).card = ∑ i : Fin n, (depInputs f i).card := by
  classical
  calc
    ∑ j : Fin m, (depOutputs f j).card
        = ∑ j : Fin m, ∑ i : Fin n, if DependsOn f j i then 1 else 0 := by
            congr 1; ext j
            rw [depOutputs, Finset.card_filter]
    _ = ∑ i : Fin n, ∑ j : Fin m, if DependsOn f j i then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, (depInputs f i).card := by
            congr 1; ext i
            rw [depInputs, Finset.card_filter]

theorem sum_card_depOutputs_le {m n d : ℕ} {f : BitString m → BitString n} (hf : IsLocal d f) :
    ∑ j : Fin m, (depOutputs f j).card ≤ d * n := by
  rw [sum_card_depOutputs_eq_sum_card_depInputs]
  calc
    ∑ i : Fin n, (depInputs f i).card ≤ ∑ _i : Fin n, d := Finset.sum_le_sum (fun i _ => hf i)
    _ = d * n := by simp [Nat.mul_comm]

theorem dependsOn_restrictFunc {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) (ρ : BitString m) {j : Fin m} {i : Fin n}
    (h : DependsOn (restrictFunc f S ρ) j i) : j ∉ S ∧ DependsOn f j i := by
  obtain ⟨x, hx⟩ := h
  have hj : j ∉ S := by
    intro hjS
    have hEq : S.piecewise ρ (Function.update x j (!x j)) = S.piecewise ρ x := by
      ext k
      by_cases hk : k ∈ S
      · simp [Finset.piecewise, hk]
      · have hkj : k ≠ j := fun h => hk (h ▸ hjS)
        simp [Finset.piecewise, hk, Function.update_of_ne hkj]
    exact hx (by simp [restrictFunc, hEq])
  refine ⟨hj, S.piecewise ρ x, ?_⟩
  have hupd : Function.update (S.piecewise ρ x) j (!(S.piecewise ρ x j)) =
      S.piecewise ρ (Function.update x j (!x j)) := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [Finset.piecewise, hj]
    · by_cases hk : k ∈ S <;> simp [Finset.piecewise, hk, Function.update_of_ne hkj]
  rw [hupd]
  exact hx

theorem depInputs_restrictFunc_subset {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) (ρ : BitString m) (i : Fin n) :
    depInputs (restrictFunc f S ρ) i ⊆ depInputs f i \ S := by
  intro j hj
  rw [mem_depInputs_iff] at hj
  have ⟨hjS, hdep⟩ := dependsOn_restrictFunc f S ρ hj
  exact Finset.mem_sdiff.mpr ⟨(mem_depInputs_iff f i j).mpr hdep, hjS⟩

theorem depOutputs_restrictFunc_subset {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) (ρ : BitString m) (j : Fin m) :
    depOutputs (restrictFunc f S ρ) j ⊆ depOutputs f j := by
  intro i hi
  rw [mem_depOutputs_iff] at hi ⊢
  exact (dependsOn_restrictFunc f S ρ hi).2

theorem depOutputs_restrictFunc_eq_empty {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) (ρ : BitString m) {j : Fin m} (hj : j ∈ S) :
    depOutputs (restrictFunc f S ρ) j = ∅ := by
  ext i
  simp only [mem_depOutputs_iff, Finset.notMem_empty, iff_false]
  intro h
  exact (dependsOn_restrictFunc f S ρ h).1 hj

theorem isLocal_restrictFunc {m n d : ℕ} {f : BitString m → BitString n} (hf : IsLocal d f)
    (S : Finset (Fin m)) (ρ : BitString m) : IsLocal d (restrictFunc f S ρ) := fun i =>
  le_trans (Finset.card_le_card (depInputs_restrictFunc_subset f S ρ i))
    (le_trans (Finset.card_le_card Finset.sdiff_subset) (hf i))

/-! ### Hypergraphs -/

/-- An indexed hypergraph on vertex type `V` with edge index type `E`. -/
@[ext]
structure Hypergraph (V E : Type*) where
  /-- The set of vertices contained in each edge. -/
  verts : E → Finset V

namespace Hypergraph

variable {V E : Type*}

/-- The set of edges incident to vertex `v`. -/
@[expose] def incident [Fintype E] [DecidableEq V] (G : Hypergraph V E) (v : V) : Finset E :=
  Finset.univ.filter (fun e => v ∈ G.verts e)

/-- `G` has maximum degree at most `d`. -/
@[expose] def MaxDegreeLe [Fintype E] [DecidableEq V] (G : Hypergraph V E) (d : ℕ) : Prop :=
  ∀ v : V, (G.incident v).card ≤ d

/-- Two vertices are adjacent (or equal) in `G`. -/
@[expose] def Adjacent (G : Hypergraph V E) (u v : V) : Prop :=
  u = v ∨ ∃ e : E, u ∈ G.verts e ∧ v ∈ G.verts e

/-- The closed neighborhood of vertex `v` in `G`. -/
@[expose] def neighborhood [Fintype E] [DecidableEq V] (G : Hypergraph V E) (v : V) : Finset V :=
  insert v ((G.incident v).biUnion G.verts)

/-- Two vertex sets are non-adjacent in `G` if no vertex in one is adjacent or equal to a vertex
in the other. -/
@[expose] def NonAdjacent (G : Hypergraph V E) (A B : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ¬G.Adjacent u v

/-- Delete the edges in `S` from `G` (replacing them by empty edges). -/
@[expose] def deleteEdges [DecidableEq E] (G : Hypergraph V E) (S : Finset E) : Hypergraph V E where
  verts e := if e ∈ S then ∅ else G.verts e

theorem deleteEdges_verts [DecidableEq E] (G : Hypergraph V E) (S : Finset E) (e : E) :
    (G.deleteEdges S).verts e = if e ∈ S then ∅ else G.verts e :=
  rfl

theorem card_incident_eq_sum [Fintype E] [DecidableEq V] (G : Hypergraph V E) (v : V) :
    (G.incident v).card = ∑ e : E, if v ∈ G.verts e then 1 else 0 := by
  rw [incident, Finset.card_filter]

theorem card_neighborhood_le_add_biUnion [Fintype E] [DecidableEq V] (G : Hypergraph V E) (v : V) :
    (G.neighborhood v).card ≤ 1 + ((G.incident v).biUnion G.verts).card := by
  have := Finset.card_insert_le v ((G.incident v).biUnion G.verts)
  simpa [neighborhood, add_comm] using this

theorem neighborhood_eq_singleton_of_incident_empty [Fintype E] [DecidableEq V]
    {G : Hypergraph V E} {v : V} (h : G.incident v = ∅) :
    G.neighborhood v = {v} := by
  simp [neighborhood, h]

theorem mem_incident_iff [Fintype E] [DecidableEq V] (G : Hypergraph V E) (v : V) (e : E) :
    e ∈ G.incident v ↔ v ∈ G.verts e := by
  simp [incident]

theorem mem_neighborhood_iff [Fintype E] [DecidableEq V] (G : Hypergraph V E) (v w : V) :
    w ∈ G.neighborhood v ↔ G.Adjacent v w := by
  simp only [neighborhood, Finset.mem_insert, Finset.mem_biUnion, mem_incident_iff, Adjacent]
  constructor
  · rintro (rfl | ⟨e, hv, hw⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, hv, hw⟩
  · rintro (rfl | ⟨e, hv, hw⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, hv, hw⟩

theorem self_mem_neighborhood [Fintype E] [DecidableEq V] (G : Hypergraph V E) (v : V) :
    v ∈ G.neighborhood v :=
  Finset.mem_insert_self v _

theorem adjacent_symm {G : Hypergraph V E} {u v : V} (h : G.Adjacent u v) : G.Adjacent v u := by
  rcases h with rfl | ⟨e, hu, hv⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e, hv, hu⟩

theorem nonAdjacent_symm {G : Hypergraph V E} {A B : Finset V} (h : G.NonAdjacent A B) :
    G.NonAdjacent B A :=
  fun u hu v hv huv => h v hv u hu (adjacent_symm huv)

theorem disjoint_of_nonAdjacent {G : Hypergraph V E} {A B : Finset V} (h : G.NonAdjacent A B) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  exact h x hxA x hxB (Or.inl rfl)

theorem incident_deleteEdges [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Hypergraph V E) (S : Finset E) (v : V) :
    (G.deleteEdges S).incident v = G.incident v \ S := by
  ext e
  simp only [Finset.mem_sdiff, mem_incident_iff, deleteEdges]
  by_cases he : e ∈ S <;> simp [he]

theorem neighborhood_deleteEdges_subset [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Hypergraph V E) (S : Finset E) (v : V) :
    (G.deleteEdges S).neighborhood v ⊆ G.neighborhood v := by
  intro w hw
  rw [mem_neighborhood_iff] at hw ⊢
  rcases hw with rfl | ⟨e, hv, hw⟩
  · exact Or.inl rfl
  · by_cases he : e ∈ S
    · simp [deleteEdges, he] at hv
    · simp only [deleteEdges, he, ↓reduceIte] at hv hw
      exact Or.inr ⟨e, hv, hw⟩

end Hypergraph

/-- The input-output dependency hypergraph of `f : BitString m → BitString n`. -/
@[expose] noncomputable def depHypergraph {m n : ℕ} (f : BitString m → BitString n) :
    Hypergraph (Fin n) (Fin m) where
  verts j := depOutputs f j

theorem depHypergraph_verts {m n : ℕ} (f : BitString m → BitString n) (j : Fin m) :
    (depHypergraph f).verts j = depOutputs f j :=
  rfl

theorem depHypergraph_incident_eq {m n : ℕ} (f : BitString m → BitString n) (i : Fin n) :
    (depHypergraph f).incident i = depInputs f i := by
  ext j
  rw [Hypergraph.mem_incident_iff, depHypergraph, mem_depOutputs_iff, mem_depInputs_iff]

theorem depHypergraph_maxDegreeLe {m n d : ℕ} {f : BitString m → BitString n} (hf : IsLocal d f) :
    (depHypergraph f).MaxDegreeLe d := by
  intro i
  rw [depHypergraph_incident_eq]
  exact hf i

/-! ### Distributions, marginals, weights, and symmetrization -/

/-- The output distribution `f(U^m)` of `f` on a uniformly random `m`-bit string. -/
@[expose] noncomputable def outputDist {m n : ℕ} (f : BitString m → BitString n) :
    PMF (BitString n) :=
  (uniformOfFintype (BitString m)).map f

/-- Marginal distribution of `P` on coordinates `S`. -/
@[expose] noncomputable def marginal {ι : Type*} {α : ι → Type*} (P : PMF (∀ i, α i))
    (S : Finset ι) : PMF (∀ i : S, α i) :=
  P.map S.restrict

/-- Single-coordinate marginal distribution of `P` at coordinate `i`. -/
@[expose] noncomputable def coordMarginal {ι : Type*} {α : ι → Type*} (P : PMF (∀ i, α i)) (i : ι) :
    PMF (α i) :=
  P.map (fun x => x i)

/-- A distribution on a finite product space is a product distribution if it equals the product of
its coordinate marginals. -/
@[expose] def IsProductDist {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) : Prop :=
  P = pi (fun i => coordMarginal P i)

/-- The Hamming weight of `x : BitString n` as an element of `Fin (n + 1)`. -/
@[expose] def weightFin {n : ℕ} (x : BitString n) : Fin (n + 1) :=
  ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩

/-- The Hamming-weight distribution `|P|` of a distribution `P` on `BitString n`. -/
@[expose] noncomputable def weightDist {n : ℕ} (P : PMF (BitString n)) : PMF (Fin (n + 1)) :=
  P.map weightFin

/-- The symmetrized distribution `P_sym` obtained by applying a uniformly random coordinate
permutation. -/
@[expose] noncomputable def symmetrize {n : ℕ} (P : PMF (BitString n)) : PMF (BitString n) :=
  (uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ => P.map (fun x => x ∘ σ))

/-- A distribution on `BitString n` is symmetric if it is invariant under all coordinate
permutations. -/
@[expose] def IsSymmetric {n : ℕ} (P : PMF (BitString n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), P.map (fun x => x ∘ σ) = P

theorem outputDist_apply {m n : ℕ} (f : BitString m → BitString n) (y : BitString n) :
    outputDist f y =
      ∑ x : BitString m, if y = f x then uniformOfFintype (BitString m) x else 0 := by
  rw [outputDist, _root_.PMF.map_apply, tsum_fintype]
  congr 1; ext x; split_ifs <;> rfl

theorem outputDist_toOuterMeasure {m n : ℕ} (f : BitString m →
    BitString n) (E : Set (BitString n)) :
    (outputDist f).toOuterMeasure E =
      (uniformOfFintype (BitString m)).toOuterMeasure (f ⁻¹' E) := by
  rw [outputDist, _root_.PMF.toOuterMeasure_map_apply]

theorem outputDist_map {m n : ℕ} {α : Type*} (f : BitString m → BitString n)
    (g : BitString n → α) :
    (outputDist f).map g = (uniformOfFintype (BitString m)).map (g ∘ f) := by
  rw [outputDist, _root_.PMF.map_comp]

theorem outputDist_id (n : ℕ) :
    outputDist (id : BitString n → BitString n) = uniformOfFintype (BitString n) := by
  simp [outputDist, _root_.PMF.map_id]

theorem outputDist_eq_map_equiv {m n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (e : α ≃ BitString m) (f : BitString m → BitString n) :
    outputDist f = (uniformOfFintype α).map (f ∘ e) := by
  have hbij : (uniformOfFintype α).map e = uniformOfFintype (BitString m) := by
    ext z
    rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm z)]
    · simp [uniformOfFintype_apply, Fintype.card_congr e]
    · intro a _ ha
      have hne : z ≠ e a := fun h => ha (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [outputDist, ← hbij, _root_.PMF.map_comp]

theorem outputDist_eq_bind_of_uniform_eq {m n : ℕ} {ι : Type*} (P : PMF ι)
    (K : ι → PMF (BitString m)) (h : uniformOfFintype (BitString m) = P.bind K)
    (f : BitString m → BitString n) :
    outputDist f = P.bind (fun i => (K i).map f) := by
  rw [outputDist, h, _root_.PMF.map_bind]

theorem outputDist_comp {m n : ℕ} (h : BitString m → BitString m)
    (f : BitString m → BitString n) :
    ((uniformOfFintype (BitString m)).map h).map f = outputDist (f ∘ h) := by
  rw [outputDist, _root_.PMF.map_comp]

theorem marginal_apply {ι : Type*} {α : ι → Type*} [Fintype (∀ i, α i)]
    (P : PMF (∀ i, α i)) (S : Finset ι) (z : ∀ i : S, α i) :
    marginal P S z =
      ∑ x : ∀ i, α i, @ite ℝ≥0∞ (z = S.restrict x) (Classical.propDecidable _) (P x) 0 := by
  classical
  rw [marginal, _root_.PMF.map_apply, tsum_fintype]

theorem marginal_toOuterMeasure {ι : Type*} {α : ι → Type*} (P : PMF (∀ i, α i))
    (S : Finset ι) (E : Set (∀ i : S, α i)) :
    (marginal P S).toOuterMeasure E = P.toOuterMeasure (S.restrict ⁻¹' E) := by
  rw [marginal, _root_.PMF.toOuterMeasure_map_apply]

theorem marginal_map {ι : Type*} {α : ι → Type*} {β : Type*} (P : PMF (∀ i, α i))
    (S : Finset ι) (g : (∀ i : S, α i) → β) :
    (marginal P S).map g = P.map (g ∘ S.restrict) := by
  rw [marginal, _root_.PMF.map_comp]

theorem marginal_map_eq {ι : Type*} {α : ι → Type*} {β : Type*} (P : PMF β)
    (g : β → ∀ i, α i) (S : Finset ι) :
    marginal (P.map g) S = P.map (S.restrict ∘ g) := by
  rw [marginal, _root_.PMF.map_comp]

theorem marginal_outputDist {m n : ℕ} (f : BitString m → BitString n) (S : Finset (Fin n)) :
    marginal (outputDist f) S = (uniformOfFintype (BitString m)).map (S.restrict ∘ f) := by
  rw [marginal, outputDist, _root_.PMF.map_comp]

theorem coordMarginal_apply {ι : Type*} {α : ι → Type*} [Fintype (∀ i, α i)]
    (P : PMF (∀ i, α i)) (i : ι) (b : α i) :
    coordMarginal P i b =
      ∑ x : ∀ j, α j, @ite ℝ≥0∞ (b = x i) (Classical.propDecidable _) (P x) 0 := by
  classical
  rw [coordMarginal, _root_.PMF.map_apply, tsum_fintype]

theorem coordMarginal_map {ι : Type*} {α : ι → Type*} {β : Type*} (P : PMF β)
    (g : β → ∀ i, α i) (i : ι) :
    coordMarginal (P.map g) i = P.map (fun x => g x i) := by
  rw [coordMarginal, _root_.PMF.map_comp]; rfl

theorem coordMarginal_marginal {ι : Type*} {α : ι → Type*} (P : PMF (∀ i, α i))
    (S : Finset ι) (i : S) :
    coordMarginal (marginal P S) i = coordMarginal P i.1 := by
  rw [coordMarginal, marginal, _root_.PMF.map_comp]; rfl

theorem coordMarginal_outputDist {m n : ℕ} (f : BitString m → BitString n) (i : Fin n) :
    coordMarginal (outputDist f) i = (uniformOfFintype (BitString m)).map (fun x => f x i) := by
  rw [coordMarginal, outputDist, _root_.PMF.map_comp]; rfl

theorem isProductDist_iff {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) :
    IsProductDist P ↔ P = pi (fun i => coordMarginal P i) :=
  Iff.rfl

theorem weightFin_val {n : ℕ} (x : BitString n) : (weightFin x : ℕ) = weight x :=
  rfl

theorem weightFin_eq_iff {n : ℕ} (x : BitString n) (k : Fin (n + 1)) :
    weightFin x = k ↔ weight x = k.1 := by
  simp [weightFin, Fin.ext_iff]

theorem weightDist_apply {n : ℕ} (P : PMF (BitString n)) (k : Fin (n + 1)) :
    weightDist P k = ∑ x : BitString n, if k = weightFin x then P x else 0 := by
  rw [weightDist, _root_.PMF.map_apply, tsum_fintype]
  congr 1; ext x; split_ifs <;> rfl

theorem weightDist_toOuterMeasure {n : ℕ} (P : PMF (BitString n)) (E : Set (Fin (n + 1))) :
    (weightDist P).toOuterMeasure E = P.toOuterMeasure (weightFin ⁻¹' E) := by
  rw [weightDist, _root_.PMF.toOuterMeasure_map_apply]

theorem weightDist_map {n : ℕ} {α : Type*} (P : PMF (BitString n)) (g : Fin (n + 1) → α) :
    (weightDist P).map g = P.map (g ∘ weightFin) := by
  rw [weightDist, _root_.PMF.map_comp]

theorem weightDist_map_eq {n : ℕ} {α : Type*} (P : PMF α) (g : α → BitString n) :
    weightDist (P.map g) = P.map (weightFin ∘ g) := by
  rw [weightDist, _root_.PMF.map_comp]

theorem weightDist_bind {ι : Type*} {n : ℕ} (w : PMF ι) (P : ι → PMF (BitString n)) :
    weightDist (w.bind P) = w.bind fun i => weightDist (P i) := by
  simp [weightDist, _root_.PMF.map_bind]

theorem symmetrize_apply {n : ℕ} (P : PMF (BitString n)) (x : BitString n) :
    symmetrize P x = ∑ σ : Equiv.Perm (Fin n),
      uniformOfFintype (Equiv.Perm (Fin n)) σ * (P.map (fun y => y ∘ σ)) x := by
  rw [symmetrize, _root_.PMF.bind_apply, tsum_fintype]

theorem outputDist_eq_bind_restrictFunc {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) :
    outputDist f = (uniformOfFintype (BitString m)).bind
      (fun ρ => outputDist (restrictFunc f S ρ)) := by
  classical
  simp only [outputDist]
  have hrhs : (uniformOfFintype (BitString m)).bind
      (fun ρ => (uniformOfFintype (BitString m)).map (restrictFunc f S ρ)) =
      ((uniformOfFintype (BitString m)).bind
        (fun ρ => (uniformOfFintype (BitString m)).map
          (fun x => S.piecewise ρ x))).map f := by
    rw [_root_.PMF.map_bind]
    congr 1; ext ρ; rw [_root_.PMF.map_comp]; rfl
  rw [hrhs]
  congr 1
  let e : BitString m × BitString m ≃ BitString m × BitString m :=
    { toFun := fun p => (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
      invFun := fun p => (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
      left_inv := fun ⟨a, b⟩ => by
        ext i <;> by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]
      right_inv := fun ⟨a, b⟩ => by
        ext i <;> by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi] }
  exact (uniformOfFintype_bind_map_fst_equiv e).symm

theorem weightDist_symmetrize {n : ℕ} (P : PMF (BitString n)) :
    weightDist (symmetrize P) = weightDist P := by
  simp only [weightDist, symmetrize, _root_.PMF.map_bind]
  have hcomp : ∀ σ : Equiv.Perm (Fin n),
      (P.map (fun x : BitString n => x ∘ σ)).map weightFin = P.map weightFin := by
    intro σ
    rw [_root_.PMF.map_comp]
    congr 1; ext x
    simp [weightFin, weight_comp_equiv]
  simp_rw [hcomp]
  exact _root_.PMF.bind_const _ _

theorem symmetrize_eq_self_of_isSymmetric {n : ℕ} {P : PMF (BitString n)} (hP : IsSymmetric P) :
    symmetrize P = P := by
  rw [symmetrize]
  have hfn : (fun σ : Equiv.Perm (Fin n) => P.map (fun x => x ∘ σ)) = fun _ => P :=
    funext hP
  rw [hfn]
  exact _root_.PMF.bind_const _ _

theorem isSymmetric_symmetrize {n : ℕ} (P : PMF (BitString n)) : IsSymmetric (symmetrize P) := by
  intro τ
  simp only [symmetrize, _root_.PMF.map_bind]
  have hfn : ∀ σ : Equiv.Perm (Fin n),
      (P.map (fun x : BitString n => x ∘ σ)).map (fun x => x ∘ τ) =
      P.map (fun x : BitString n => x ∘ (τ.trans σ)) := by
    intro σ
    rw [_root_.PMF.map_comp]
    rfl
  simp_rw [hfn]
  have hbij : Function.Bijective (fun σ : Equiv.Perm (Fin n) => τ.trans σ) := by
    refine ⟨fun σ₁ σ₂ h => ?_, fun σ => ⟨τ.symm.trans σ, by ext i; simp⟩⟩
    ext i
    have := congrArg (fun π : Equiv.Perm (Fin n) => (π (τ.symm i)).1) h
    simpa using this
  exact uniformOfFintype_bind_bijective hbij (fun _ => rfl)

theorem isSymmetric_iff_apply_eq_of_weight_eq {n : ℕ} (P : PMF (BitString n)) :
    IsSymmetric P ↔ ∀ x y : BitString n, weight x = weight y → P x = P y := by
  classical
  constructor
  · intro hP x y hxy
    have hcardT : Fintype.card {i : Fin n // x i = true} =
        Fintype.card {i : Fin n // y i = true} := by
      simpa [weight_eq_card_subtype] using hxy
    have hcardF : Fintype.card {i : Fin n // x i = false} =
        Fintype.card {i : Fin n // y i = false} := by
      simp only [Fintype.card_subtype]
      simpa [card_filter_eq_false_eq_card_sub_weight] using congrArg (n - ·) hxy
    obtain ⟨eT⟩ := Fintype.card_eq.mp hcardT
    obtain ⟨eF⟩ := Fintype.card_eq.mp hcardF
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i =>
          if hi : y i = true then
            (eT.symm ⟨i, hi⟩).1
          else
            (eF.symm ⟨i, Bool.eq_false_iff.mpr hi⟩).1
        invFun := fun j =>
          if hj : x j = true then
            (eT ⟨j, hj⟩).1
          else
            (eF ⟨j, Bool.eq_false_iff.mpr hj⟩).1
        left_inv := fun i => by
          by_cases hi : y i = true
          · simp only [hi, ↓reduceDIte]
            have hxtrue : x (eT.symm ⟨i, hi⟩).1 = true := (eT.symm ⟨i, hi⟩).2
            simp [hxtrue]
          · simp only [hi]
            have hxfalse : x (eF.symm ⟨i, Bool.eq_false_iff.mpr hi⟩).1 = false :=
              (eF.symm ⟨i, Bool.eq_false_iff.mpr hi⟩).2
            simp [hxfalse]
        right_inv := fun j => by
          by_cases hj : x j = true
          · simp only [hj, ↓reduceDIte]
            have hytrue : y (eT ⟨j, hj⟩).1 = true := (eT ⟨j, hj⟩).2
            simp [hytrue]
          · simp only [hj]
            have hyfalse : y (eF ⟨j, Bool.eq_false_iff.mpr hj⟩).1 = false :=
              (eF ⟨j, Bool.eq_false_iff.mpr hj⟩).2
            simp [hyfalse] }
    have hcomp : x ∘ σ = y := by
      ext i
      by_cases hi : y i = true
      · simp only [Function.comp_apply, σ, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact (eT.symm ⟨i, hi⟩).2
      · have hyf : y i = false := Bool.eq_false_iff.mpr hi
        have hσi : σ i = (eF.symm ⟨i, hyf⟩).1 := by
          simp [σ, hi]
        rw [Function.comp_apply, hσi, hyf]
        exact (eF.symm ⟨i, hyf⟩).2
    have hmap := congrArg (fun Q : PMF (BitString n) => Q y) (hP σ)
    rw [_root_.PMF.map_apply] at hmap
    rw [tsum_eq_single x] at hmap
    · simpa [hcomp] using hmap
    · intro z hzx
      have hne : y ≠ z ∘ σ := by
        intro heq
        apply hzx
        ext i
        have := congrFun (hcomp.trans heq) (σ.symm i)
        simpa using this.symm
      simp [hne]
  · intro h σ
    ext y
    rw [_root_.PMF.map_apply]
    have hcomp : (y ∘ σ.symm) ∘ σ = y := by ext i; simp
    rw [tsum_eq_single (y ∘ σ.symm)]
    · simp only [hcomp, ↓reduceIte]
      exact h (y ∘ σ.symm) y (weight_comp_equiv y σ.symm)
    · intro z hz
      have hne : y ≠ z ∘ σ := by
        intro heq
        apply hz
        ext i
        have := congrFun heq (σ.symm i)
        simpa using this.symm
      simp [hne]

theorem eq_of_isSymmetric_of_weightDist_eq {n : ℕ} {P Q : PMF (BitString n)}
    (hP : IsSymmetric P) (hQ : IsSymmetric Q) (hW : weightDist P = weightDist Q) : P = Q := by
  classical
  ext x
  have hw := congrArg (fun R : PMF (Fin (n + 1)) => R (weightFin x)) hW
  simp only [weightDist, _root_.PMF.map_apply, tsum_fintype] at hw
  have hsum : ∀ (R : PMF (BitString n)), IsSymmetric R →
      ∑ z : BitString n, (if weightFin x = weightFin z then R z else 0) =
      (n.choose (weight x) : ℝ≥0∞) * R x := by
    intro R hR
    have hfilt : (∑ z : BitString n, if weightFin x = weightFin z then R z else 0) =
        ∑ z ∈ Finset.univ.filter (fun z : BitString n => weight z = weight x), R z := by
      rw [Finset.sum_filter]
      congr 1; ext z
      have hiff : weightFin x = weightFin z ↔ weight z = weight x := by
        simp [weightFin, Fin.ext_iff, eq_comm]
      simp [hiff]
    rw [hfilt]
    have hconst : ∀ z ∈ Finset.univ.filter (fun z : BitString n => weight z = weight x),
        R z = R x := fun z hz =>
      (isSymmetric_iff_apply_eq_of_weight_eq R).mp hR z x (Finset.mem_filter.mp hz).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin n) (weight x)
  have hPe := hsum P hP
  have hQe := hsum Q hQ
  have heq : (n.choose (weight x) : ℝ≥0∞) * P x = (n.choose (weight x) : ℝ≥0∞) * Q x := by
    rw [← hPe, ← hQe]
    convert hw using 2 <;> simp
  have hpos : (n.choose (weight x) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (weight_le_length x)).ne'
  have htop : (n.choose (weight x) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact (ENNReal.mul_right_inj hpos htop).mp heq

/-! ### Canonical target distributions: biased product, binomial, even/odd uniform -/

/-- A single `γ`-biased coin flip (`true` with probability `γ`). -/
noncomputable def biasedBit (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : PMF Bool :=
  _root_.PMF.ofFintype (fun b => ENNReal.ofReal (if b then γ else 1 - γ)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
    norm_num)

theorem biasedBit_apply {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (b : Bool) :
    biasedBit γ h0 h1 b = ENNReal.ofReal (if b then γ else 1 - γ) := by
  rfl

theorem biasedBit_apply_toReal {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (b : Bool) :
    (biasedBit γ h0 h1 b).toReal = if b then γ else 1 - γ := by
  rw [biasedBit_apply]
  cases b
  · simpa using ENNReal.toReal_ofReal (sub_nonneg.mpr h1)
  · simpa using ENNReal.toReal_ofReal h0

/-- The `γ`-biased product distribution `U_γ^n` on `BitString n`. -/
@[expose] noncomputable def biasedProduct (n : ℕ) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    PMF (BitString n) :=
  pi (fun _ : Fin n => biasedBit γ h0 h1)

/-- The binomial distribution `Bin(n, γ)` on `Fin (n + 1)`. -/
@[expose] noncomputable def binPMF (n : ℕ) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : PMF (Fin (n + 1)) :=
  weightDist (biasedProduct n γ h0 h1)

theorem biasedProduct_apply_prod {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (x : BitString n) :
    biasedProduct n γ h0 h1 x = ∏ i : Fin n, biasedBit γ h0 h1 (x i) := by
  rw [biasedProduct, pi_apply]

theorem biasedProduct_apply_eq_pi {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (x : BitString n) :
    biasedProduct n γ h0 h1 x = pi (fun _ : Fin n => biasedBit γ h0 h1) x :=
  rfl

theorem binPMF_toOuterMeasure {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (E : Set (Fin (n + 1))) :
    (binPMF n γ h0 h1).toOuterMeasure E =
      (biasedProduct n γ h0 h1).toOuterMeasure (weightFin ⁻¹' E) := by
  rw [binPMF, weightDist_toOuterMeasure]

theorem binPMF_apply_sum {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : Fin (n + 1)) :
    binPMF n γ h0 h1 k =
      ∑ x : BitString n, if k = weightFin x then biasedProduct n γ h0 h1 x else 0 := by
  rw [binPMF, weightDist_apply]

theorem biasedProduct_apply {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (x : BitString n) :
    biasedProduct n γ h0 h1 x =
      (ENNReal.ofReal γ) ^ (weight x) * (ENNReal.ofReal (1 - γ)) ^ (n - weight x) := by
  classical
  simp only [biasedProduct, pi_apply, biasedBit_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => x i = true)]
  have hT : (∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
      ENNReal.ofReal (if x i then γ else 1 - γ)) = (ENNReal.ofReal γ) ^ (weight x) := by
    have h1' : ∀ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
        ENNReal.ofReal (if x i then γ else 1 - γ) = ENNReal.ofReal γ := by
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl h1', Finset.prod_const]
    rw [weight_eq_card_subtype, Fintype.card_subtype]
  have hF : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬x i = true),
      ENNReal.ofReal (if x i then γ else 1 - γ)) = (ENNReal.ofReal (1 - γ)) ^ (n - weight x) := by
    have h2' : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬x i = true),
        ENNReal.ofReal (if x i then γ else 1 - γ) = ENNReal.ofReal (1 - γ) := by
      intro i hi
      have hxi : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      simp [hxi]
    rw [Finset.prod_congr rfl h2', Finset.prod_const]
    congr 1
    have hfilt : Finset.univ.filter (fun i : Fin n => ¬x i = true) =
        Finset.univ.filter (fun i : Fin n => x i = false) := by
      ext i; cases x i <;> simp
    rw [hfilt]
    simpa [Fintype.card_fin] using card_filter_eq_false_eq_card_sub_weight x
  rw [hT, hF]

theorem isSymmetric_biasedProduct (n : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    IsSymmetric (biasedProduct n γ h0 h1) := by
  rw [isSymmetric_iff_apply_eq_of_weight_eq]
  intro x y hxy
  rw [biasedProduct_apply, biasedProduct_apply, hxy]

theorem weightDist_biasedProduct (n : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    weightDist (biasedProduct n γ h0 h1) = binPMF n γ h0 h1 := by
  rfl

theorem binPMF_apply (n : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : Fin (n + 1)) :
    binPMF n γ h0 h1 k =
      (n.choose (k : ℕ) : ℝ≥0∞) * (ENNReal.ofReal γ) ^ (k : ℕ) *
        (ENNReal.ofReal (1 - γ)) ^ (n - (k : ℕ)) := by
  classical
  rw [binPMF, weightDist, _root_.PMF.map_apply, tsum_fintype]
  have hfilt : (∑ x : BitString n,
        @ite ℝ≥0∞ (k = weightFin x) (Classical.propDecidable _)
          (biasedProduct n γ h0 h1 x) 0) =
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ)),
        biasedProduct n γ h0 h1 x := by
    rw [Finset.sum_filter]
    congr 1; ext x
    have hiff : k = weightFin x ↔ weight x = (k : ℕ) := by
      simp [weightFin, Fin.ext_iff, eq_comm]
    split_ifs <;> simp_all
  rw [hfilt]
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ)),
      biasedProduct n γ h0 h1 x =
      (ENNReal.ofReal γ) ^ (k : ℕ) * (ENNReal.ofReal (1 - γ)) ^ (n - (k : ℕ)) := by
    intro x hx
    rw [biasedProduct_apply, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  have hcard : (Finset.univ.filter (fun x : BitString n => weight x = (k : ℕ))).card =
      n.choose (k : ℕ) := by
    simpa [Fintype.card_fin] using card_filter_weight_eq (ι := Fin n) (k : ℕ)
  rw [hcard]

theorem binPMF_apply_toReal (n : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : Fin (n + 1)) :
    (binPMF n γ h0 h1 k).toReal =
      (n.choose (k : ℕ) : ℝ) * γ ^ (k : ℕ) * (1 - γ) ^ (n - (k : ℕ)) := by
  rw [binPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

theorem biasedProduct_half (n : ℕ) :
    biasedProduct n (1 / 2) (by norm_num) (by norm_num) =
      uniformOfFintype (BitString n) := by
  ext x
  rw [biasedProduct_apply, uniformOfFintype_apply, Cslib.BitString.card]
  have hhalf : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by norm_num
  rw [hhalf, ← pow_add, Nat.add_sub_of_le (weight_le_length x)]
  have hinv : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hinv, ← ENNReal.inv_pow]
  norm_cast

/-- The finite set of `n`-bit strings of even Hamming weight. -/
@[expose] def evenStrings (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter (fun x : BitString n => Even (weight x))

/-- The finite set of `n`-bit strings of odd Hamming weight. -/
@[expose] def oddStrings (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter (fun x : BitString n => Odd (weight x))

theorem evenStrings_nonempty (n : ℕ) : (evenStrings n).Nonempty := by
  refine ⟨fun _ => false, ?_⟩
  simp [evenStrings, weight_eq_sum_toNat]

theorem oddStrings_nonempty {n : ℕ} (hn : 1 ≤ n) : (oddStrings n).Nonempty := by
  let x : BitString n := Function.update (fun _ => false) ⟨0, hn⟩ true
  refine ⟨x, ?_⟩
  have hw : weight x = 1 := by
    have h0 : (fun _ : Fin n => false) ⟨0, hn⟩ = false := rfl
    have h1 := weight_update_true (x := fun _ : Fin n => false) (i := ⟨0, hn⟩) h0
    simpa [x, weight_eq_sum_toNat] using h1
  simp [oddStrings, hw]

/-- The uniform distribution `D_even` over `n`-bit strings of even Hamming weight. -/
@[expose] noncomputable def evenUniform (n : ℕ) : PMF (BitString n) :=
  uniformOfFinset (evenStrings n) (evenStrings_nonempty n)

/-- The uniform distribution `D_odd` over `n`-bit strings of odd Hamming weight (for `n ≥ 1`). -/
@[expose] noncomputable def oddUniform (n : ℕ) (hn : 1 ≤ n) : PMF (BitString n) :=
  uniformOfFinset (oddStrings n) (oddStrings_nonempty hn)

theorem mem_evenStrings_iff {n : ℕ} (x : BitString n) :
    x ∈ evenStrings n ↔ Even (weight x) := by
  simp [evenStrings]

theorem mem_oddStrings_iff {n : ℕ} (x : BitString n) :
    x ∈ oddStrings n ↔ Odd (weight x) := by
  simp [oddStrings]

theorem evenUniform_apply (n : ℕ) (x : BitString n) :
    evenUniform n x =
      if x ∈ evenStrings n then ((evenStrings n).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [evenUniform, uniformOfFinset_apply]; split_ifs <;> rfl

theorem oddUniform_apply {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    oddUniform n hn x =
      if x ∈ oddStrings n then ((oddStrings n).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [oddUniform, uniformOfFinset_apply]; split_ifs <;> rfl

theorem isSymmetric_evenUniform (n : ℕ) : IsSymmetric (evenUniform n) := by
  rw [isSymmetric_iff_apply_eq_of_weight_eq]
  intro x y hxy
  simp [evenUniform, uniformOfFinset_apply, evenStrings, hxy]

theorem isSymmetric_oddUniform {n : ℕ} (hn : 1 ≤ n) : IsSymmetric (oddUniform n hn) := by
  rw [isSymmetric_iff_apply_eq_of_weight_eq]
  intro x y hxy
  simp [oddUniform, uniformOfFinset_apply, oddStrings, hxy]

theorem card_evenStrings_eq_card_oddStrings {n : ℕ} (hn : 1 ≤ n) :
    (evenStrings n).card = (oddStrings n).card := by
  let f : BitString n → BitString n := fun x => Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩)
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    have hev : Even (weight x) := (Finset.mem_filter.mp hx).2
    simp only [oddStrings, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h0 : x ⟨0, hn⟩
    · have hw : weight (f x) = weight x + 1 := by
        simpa [f, h0] using weight_update_true h0
      rw [hw]; exact hev.add_one
    · have hw : weight (f x) + 1 = weight x := by
        simpa [f, h0] using weight_update_false h0
      rcases hev with ⟨r, hr⟩
      have hrpos : 1 ≤ r := by omega
      exact ⟨r - 1, by omega⟩
  · intro x₁ _ x₂ _ h
    ext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have h0 := congrFun h ⟨0, hn⟩
      simp only [f, Function.update_self] at h0
      cases hx₁ : x₁ ⟨0, hn⟩ <;> cases hx₂ : x₂ ⟨0, hn⟩ <;> simp_all
    · have := congrFun h i
      simpa [f, Function.update_of_ne hi] using this
  · intro y hy
    have hodd : Odd (weight y) := (Finset.mem_filter.mp hy).2
    refine ⟨f y, ?_, ?_⟩
    · simp only [evenStrings, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h0 : y ⟨0, hn⟩
      · have hw : weight (f y) = weight y + 1 := by
          simpa [f, h0] using weight_update_true h0
        rw [hw]; exact hodd.add_one
      · have hw : weight (f y) + 1 = weight y := by
          simpa [f, h0] using weight_update_false h0
        rcases hodd with ⟨r, hr⟩
        exact ⟨r, by omega⟩
    · ext i
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [f]
      · simp [f, Function.update_of_ne hi]

theorem card_evenStrings_add_card_oddStrings (n : ℕ) :
    (evenStrings n).card + (oddStrings n).card = 2 ^ n := by
  have hdisj : Disjoint (evenStrings n) (oddStrings n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : evenStrings n ∪ oddStrings n = Finset.univ := by
    ext x
    simp only [evenStrings, oddStrings, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact Nat.even_or_odd (weight x)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Cslib.BitString.card]

theorem card_evenStrings {n : ℕ} (hn : 1 ≤ n) : (evenStrings n).card = 2 ^ (n - 1) := by
  have h1 := card_evenStrings_eq_card_oddStrings hn
  have h2 := card_evenStrings_add_card_oddStrings n
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  omega

theorem card_oddStrings {n : ℕ} (hn : 1 ≤ n) : (oddStrings n).card = 2 ^ (n - 1) := by
  rw [← card_evenStrings_eq_card_oddStrings hn, card_evenStrings hn]

/-! ### Dyadic representation error, biased k-wise independence, and sparse F2 polynomials -/

/-- The distance `err(γ, d)` from `γ` to the nearest multiple of `2^(-d)` in `[0, 1]`. -/
noncomputable def binRepErr (γ : ℝ) (d : ℕ) : ℝ :=
  ⨅ a : Fin (2 ^ d + 1), |γ - (a : ℝ) / (2 : ℝ) ^ d|

theorem binRepErr_le (γ : ℝ) (d : ℕ) (a : Fin (2 ^ d + 1)) :
    binRepErr γ d ≤ |γ - (a : ℝ) / (2 : ℝ) ^ d| :=
  ciInf_le (Set.finite_range _).bddBelow a

theorem binRepErr_nonneg (γ : ℝ) (d : ℕ) : 0 ≤ binRepErr γ d :=
  Real.iInf_nonneg (fun _ => abs_nonneg _)

theorem exists_binRepErr_eq (γ : ℝ) (d : ℕ) :
    ∃ a : Fin (2 ^ d + 1), binRepErr γ d = |γ - (a : ℝ) / (2 : ℝ) ^ d| := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
    (fun a : Fin (2 ^ d + 1) => |γ - (a : ℝ) / (2 : ℝ) ^ d|) Finset.univ_nonempty
  refine ⟨a, le_antisymm (binRepErr_le γ d a) ?_⟩
  exact le_ciInf (fun b => ha b (Finset.mem_univ b))

theorem binRepErr_le_half_pow {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (d : ℕ) :
    binRepErr γ d ≤ 1 / (2 : ℝ) ^ (d + 1) := by
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  let k : ℕ := Nat.floor (γ * (2 : ℝ) ^ d + 1 / 2)
  have hk_le : k ≤ 2 ^ d := by
    have hle : γ * (2 : ℝ) ^ d + 1 / 2 < ((2 ^ d + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hle)
  have h1' : (k : ℝ) ≤ γ * (2 : ℝ) ^ d + 1 / 2 := Nat.floor_le (by positivity)
  have h2' : γ * (2 : ℝ) ^ d - 1 / 2 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (γ * (2 : ℝ) ^ d + 1 / 2)
    linarith
  have habs : |γ - (k : ℝ) / (2 : ℝ) ^ d| ≤ 1 / (2 : ℝ) ^ (d + 1) := by
    have hdiv : |γ - (k : ℝ) / (2 : ℝ) ^ d| = |γ * (2 : ℝ) ^ d - (k : ℝ)| / (2 : ℝ) ^ d := by
      rw [← abs_of_pos h2d, ← abs_div]
      congr 1
      rw [abs_of_pos h2d]
      field_simp
    rw [hdiv, pow_succ, div_le_iff₀ h2d]
    have hrhs : (1 / ((2 : ℝ) ^ d * 2)) * (2 : ℝ) ^ d = 1 / 2 := by field_simp
    rw [hrhs, abs_le]
    constructor <;> linarith
  exact le_trans (binRepErr_le γ d ⟨k, Nat.lt_succ_of_le hk_le⟩) habs

/-- Every subset of at most `k` output bits outside `T` has marginal distribution `U_γ^S`. -/
@[expose] def IsKWiseBiased {n : ℕ} (P : PMF (BitString n)) (T : Finset (Fin n)) (k : ℕ)
    (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : Prop :=
  ∀ S : Finset (Fin n), Disjoint S T → S.card ≤ k →
    marginal P S = pi (fun _ : S => biasedBit γ h0 h1)

/-- A Boolean function `p : BitString m → ZMod 2` has a degree-`d` `F2`-polynomial representation
with at most `M` monomials. -/
@[expose] def HasSparseF2Rep {m : ℕ} (p : BitString m → ZMod 2) (d M : ℕ) : Prop :=
  ∃ S : Finset (Finset (Fin m)), S.card ≤ M ∧ (∀ I ∈ S, I.card ≤ d) ∧
    p = monomialSum (ZMod 2) S

/-- Conjecture 1.3 (`conj:exact_classification`): exact linear-in-`ε` classification of locally
sampleable symmetric distributions as mixtures of bitwise functions of `D_even` and `D_odd`. -/
def ExactClassificationConjecture : Prop :=
  ∃ C_tv : ℝ, 0 < C_tv ∧
  ∀ d : ℕ, ∃ (C_mix C_deg C_mon N₀ : ℕ),
  ∀ {m n : ℕ} (_ : N₀ ≤ n) (hn1 : 1 ≤ n) (ε : ℝ), 0 < ε → ε < 1 →
  ∀ (f : BitString m → BitString n) (D : PMF (BitString n)),
    IsLocal d f → IsSymmetric D → dist (outputDist f) D ≤ ε →
    ∃ (ι : Type) (_ : Fintype ι) (w : PMF ι)
      (g : ι → (Fin d → Bool) → Bool) (parity : ι → Fin d → Bool),
      (∀ i : ι, ∃ (polys : Finset (BitString m → ZMod 2)),
        polys.card ≤ 2 ^ C_mix ∧
        (∀ p ∈ polys, HasSparseF2Rep p C_deg (C_mon * n)) ∧
        (w i).toReal = (∑ p ∈ polys,
          ((uniformOfFintype (BitString m)).toOuterMeasure {x | p x = 0}).toReal) /
          (2 : ℝ) ^ C_mix) ∧
      dist (outputDist f) (w.bind fun i =>
        (pi fun j : Fin d => if parity i j then evenUniform n else oddUniform n hn1).map
          (fun xs k => g i (fun j => xs j k))) ≤ C_tv * ε

end

end Papers.arxiv_2511_14127
