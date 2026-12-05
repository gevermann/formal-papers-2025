module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import PaperLib.Combinatorics.Caterpillar.Basic

/-!
# Pineapple Witness and Edge-Perturbation Formulas for $\sigma$-Irregularity

This module formalizes under standard Lean axioms the canonical pineapple (complete-split) graph
witness for prescribed vertex and leaf counts ($1 \le p \le n - 3$), integer $\sigma$-irregularity
perturbation quantities, single-edge addition and deletion operations, and the extremal non-edge
addition and non-bridge deletion bounds used to establish the maximal $\sigma$-irregularity leaf
attachment property.

## Main declarations

- **Pineapple graph witness (`1 ≤ p ≤ n - 3`)**: `pineappleGraph`, `pineappleGraph_adj_def`,
  `pineappleGraph_adj`, `instDecidableRelPineappleGraphAdj`, `connected_pineappleGraph`,
  `card_leafFinset_pineappleGraph`, `maxDegree_pineappleGraph`.
- **Integer $\sigma$-irregularity and marginal quantities**: `sigmaZ`, `sigmaZ_def`, `fZ`,
  `fZ_def`, `QZ`, `QZ_def`, `fZ_eq`, `cast_sigmaZ`, `sigmaIrregularity_le_iff_sigmaZ_le`,
  `sum_neighbor_symm`.
- **Single-edge perturbations**: `addEdge`, `addEdge_adj_def`, `addEdge_adj`, `delEdge`,
  `delEdge_adj_def`, `delEdge_adj`, `not_delEdge_adj_self`, `addEdge_delEdge_eq`,
  `neighborFinset_eq_of_eq`, `degree_eq_of_eq`, `sigmaZ_eq_of_eq`,
  `neighborFinset_addEdge_left`, `neighborFinset_addEdge_right`, `neighborFinset_addEdge_other`,
  `degree_addEdge_left`, `degree_addEdge_right`, `degree_addEdge_other`, `sigmaZ_addEdge`.
- **Extremal single-edge bounds**: `one_le_degree_of_connected`, `fZ_ge_degree_of_max`,
  `qz_le_zero_of_nonLeaf`, `two_mul_deg_le_qz_of_delEdge_connected`.

## Source correspondence

Supports Lemma 2.3 (`\label{le2.1}`, `main.tex` L145–147, Yang & Deng) and Theorem 2.5
(`\label{sigmathm}`, `main.tex` L155–160) of `main.tex`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Canonical Pineapple/Split Graph Witness (`1 ≤ p ≤ n - 3`) -/

/-- The **pineapple (complete-split) graph** on `Fin n` with parameter `p`: vertices `< n - p`
form a clique $K_{n - p}$, and vertices `≥ n - p` are `p` pendant vertices adjacent solely to
vertex `0`. -/
def pineappleGraph (n p : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val < n - p ∧ v.val < n - p) ∨
    (u.val = 0 ∧ n - p ≤ v.val) ∨ (v.val = 0 ∧ n - p ≤ u.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩)
    (fun h2 ↦ h2.elim (fun h2 ↦ Or.inr (Or.inr h2)) (fun h3 ↦ Or.inr (Or.inl h3)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency on `pineappleGraph n p`. -/
theorem pineappleGraph_adj_def (n p : ℕ) :
    (pineappleGraph n p).Adj = fun u v ↦ u ≠ v ∧ ((u.val < n - p ∧ v.val < n - p) ∨
      (u.val = 0 ∧ n - p ≤ v.val) ∨ (v.val = 0 ∧ n - p ≤ u.val)) := by rfl

/-- Adjacency characterization in `pineappleGraph n p`. -/
@[simp, grind =]
theorem pineappleGraph_adj {n p : ℕ} {u v : Fin n} :
    (pineappleGraph n p).Adj u v ↔
      u ≠ v ∧ ((u.val < n - p ∧ v.val < n - p) ∨
        (u.val = 0 ∧ n - p ≤ v.val) ∨ (v.val = 0 ∧ n - p ≤ u.val)) := by rfl

/-- Computable decidability of adjacency in `pineappleGraph n p`. -/
instance instDecidableRelPineappleGraphAdj (n p : ℕ) :
    DecidableRel (pineappleGraph n p).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < n - p ∧ v.val < n - p) ∨
    (u.val = 0 ∧ n - p ≤ v.val) ∨ (v.val = 0 ∧ n - p ≤ u.val))))

private lemma pineappleGraph_adj_zero {n p : ℕ} (hp_pos : 1 ≤ p) (hp_le : p ≤ n - 3)
    {v : Fin n} (hv : v ≠ ⟨0, by omega⟩) :
    (pineappleGraph n p).Adj ⟨0, by omega⟩ v := by
  rw [pineappleGraph_adj]
  refine ⟨hv.symm, ?_⟩
  rcases lt_or_ge v.val (n - p) with hlt | hge
  · exact Or.inl ⟨by simp; omega, hlt⟩
  · exact Or.inr (Or.inl ⟨rfl, hge⟩)

/-- For `1 ≤ p ≤ n - 3`, `pineappleGraph n p` is connected. -/
theorem connected_pineappleGraph {n p : ℕ} (hp_pos : 1 ≤ p) (hp_le : p ≤ n - 3) :
    (pineappleGraph n p).Connected := by
  let u₀ : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨u₀⟩
  have hreach : ∀ v : Fin n, (pineappleGraph n p).Reachable u₀ v := fun v ↦ by
    rcases eq_or_ne v u₀ with rfl | hv
    · exact SimpleGraph.Reachable.refl u₀
    · exact (pineappleGraph_adj_zero hp_pos hp_le hv).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma isLeaf_pineappleGraph_iff {n p : ℕ} (hp_pos : 1 ≤ p) (hp_le : p ≤ n - 3)
    (u : Fin n) : (pineappleGraph n p).IsLeaf u ↔ n - p ≤ u.val := by
  let u₀ : Fin n := ⟨0, by omega⟩
  constructor
  · intro hu
    by_contra hlt
    push Not at hlt
    let a : Fin n := if u.val = 0 then ⟨1, by omega⟩ else u₀
    let b : Fin n := if u.val = 0 ∨ u.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hua : (pineappleGraph n p).Adj u a := by
      rw [pineappleGraph_adj]
      refine ⟨?_, Or.inl ⟨hlt, ?_⟩⟩
      · intro h; have hv := congrArg Fin.val h; dsimp [a, u₀] at hv
        split_ifs at hv <;> (simp at hv; omega)
      · dsimp [a, u₀]; split_ifs <;> (simp; omega)
    have hub : (pineappleGraph n p).Adj u b := by
      rw [pineappleGraph n p |>.adj_comm]
      rw [pineappleGraph_adj]
      refine ⟨?_, Or.inl ⟨?_, hlt⟩⟩
      · intro h; have hv := congrArg Fin.val h.symm; dsimp [b] at hv
        split_ifs at hv <;> (simp at hv; omega)
      · dsimp [b]; split_ifs <;> (simp; omega)
    have hab : a ≠ b := by
      intro h; have hv := congrArg Fin.val h; dsimp [a, b, u₀] at hv
      split_ifs at hv <;> simp_all
    exact hab (hu.eq_of_adj hua hub)
  · intro hge
    refine ⟨u₀, ?_, fun w hwu ↦ ?_⟩
    · have hne : u ≠ u₀ := fun h ↦ by
        have hv := congrArg Fin.val h; simp [u₀] at hv; omega
      exact (pineappleGraph_adj_zero hp_pos hp_le hne).symm
    · change (pineappleGraph n p).Adj u w at hwu
      rw [pineappleGraph_adj] at hwu
      rcases hwu.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hw0, _⟩
      · omega
      · omega
      · exact Fin.ext hw0

/-- For `1 ≤ p ≤ n - 3`, `pineappleGraph n p` has exactly `p` leaves. -/
theorem card_leafFinset_pineappleGraph {n p : ℕ} (hp_pos : 1 ≤ p) (hp_le : p ≤ n - 3) :
    (pineappleGraph n p).leafFinset.card = p := by
  have heq : (pineappleGraph n p).leafFinset =
      Finset.univ.filter (fun u : Fin n ↦ n - p ≤ u.val) := by
    ext u
    simp only [SimpleGraph.mem_leafFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact isLeaf_pineappleGraph_iff hp_pos hp_le u
  rw [heq]
  refine (Finset.card_bij
    (fun (u : Fin n) (hu : u ∈ Finset.univ.filter fun u : Fin n ↦ n - p ≤ u.val) ↦
      (⟨u.val - (n - p), by have := (Finset.mem_filter.mp hu).2; omega⟩ : Fin p))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ hu₁ u₂ hu₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun i _ ↦ ⟨⟨n - p + i.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)).trans (by simp)

/-- For `1 ≤ p ≤ n - 3`, `pineappleGraph n p` has maximum degree `n - 1`. -/
theorem maxDegree_pineappleGraph {n p : ℕ} (hp_pos : 1 ≤ p) (hp_le : p ≤ n - 3) :
    (pineappleGraph n p).maxDegree = n - 1 := by
  let u₀ : Fin n := ⟨0, by omega⟩
  have hnbhd : (pineappleGraph n p).neighborFinset u₀ = Finset.univ.erase u₀ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ (pineappleGraph_adj.mp h).1.symm, pineappleGraph_adj_zero hp_pos hp_le⟩
  have hdeg : (pineappleGraph n p).degree u₀ = n - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd,
      Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin]
  have hle : n - 1 ≤ (pineappleGraph n p).maxDegree :=
    hdeg ▸ (pineappleGraph n p).degree_le_maxDegree u₀
  have : Nonempty (Fin n) := ⟨u₀⟩
  have hlt : (pineappleGraph n p).maxDegree < n := by
    simpa [Fintype.card_fin] using (pineappleGraph n p).maxDegree_lt_card_verts
  omega

/-! ### 2. Integer $\sigma$-Irregularity and Graph Perturbation Formulas -/

section Perturbations

/-- Integer formulation $F(H) - 2 M_2(H)$ of the $\sigma$-irregularity index of a finite simple
graph `H`. -/
def sigmaZ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] : ℤ :=
  ∑ u : V, (H.degree u : ℤ) ^ 3 -
    ∑ u : V, ∑ v ∈ H.neighborFinset u, (H.degree u : ℤ) * (H.degree v : ℤ)

/-- Definitional expansion of `sigmaZ`. -/
theorem sigmaZ_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    sigmaZ H = ∑ u : V, (H.degree u : ℤ) ^ 3 -
      ∑ u : V, ∑ v ∈ H.neighborFinset u, (H.degree u : ℤ) * (H.degree v : ℤ) := by rfl

/-- Marginal vertex contribution $\sum_{z \sim v} (2 (d_v - d_z) + 1)$ controlling how adding an
incident edge at `v` changes `sigmaZ`. -/
def fZ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : ℤ :=
  ∑ z ∈ H.neighborFinset v, (2 * ((H.degree v : ℤ) - (H.degree z : ℤ)) + 1)

/-- Definitional expansion of `fZ`. -/
theorem fZ_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    fZ H v = ∑ z ∈ H.neighborFinset v, (2 * ((H.degree v : ℤ) - (H.degree z : ℤ)) + 1) := by rfl

/-- Exact change `sigmaZ (addEdge H a b) - sigmaZ H` produced by adding a non-edge `{a, b}` to
`H`. -/
def QZ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (a b : V) : ℤ :=
  fZ H a + fZ H b + ((H.degree a : ℤ) - (H.degree b : ℤ)) ^ 2

/-- Definitional expansion of `QZ`. -/
theorem QZ_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (a b : V) :
    QZ H a b = fZ H a + fZ H b + ((H.degree a : ℤ) - (H.degree b : ℤ)) ^ 2 := by rfl

/-- Closed-form identity expressing `fZ H v` in terms of `H.degree v` and the neighbor degree
sum. -/
theorem fZ_eq {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    fZ H v = 2 * (H.degree v : ℤ) ^ 2 + (H.degree v : ℤ) -
      2 * ∑ z ∈ H.neighborFinset v, (H.degree z : ℤ) := by
  rw [fZ_def]
  have hcard : ((H.neighborFinset v).card : ℤ) = (H.degree v : ℤ) := by
    rw [H.card_neighborFinset_eq_degree]
  have hsum : ∑ z ∈ H.neighborFinset v, (2 * ((H.degree v : ℤ) - (H.degree z : ℤ)) + 1) =
      (∑ _z ∈ H.neighborFinset v, (2 * (H.degree v : ℤ) + 1)) -
        2 * ∑ z ∈ H.neighborFinset v, (H.degree z : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

private lemma dart_sum_degree_mul {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    2 * H.secondZagrebIndex =
      ∑ u : V, ∑ v ∈ H.neighborFinset u, (H.degree u : ℝ) * (H.degree v : ℝ) := by
  classical
  let g : H.Dart → ℝ := fun d ↦ (H.degree d.fst : ℝ) * (H.degree d.snd : ℝ)
  have h1 : ∑ d : H.Dart, g d = 2 * H.secondZagrebIndex := by
    rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
      SimpleGraph.edgeWeightSum_def, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
        (t := H.edgeFinset) (fun d _ ↦ H.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have huv : H.Adj u v := H.mem_edgeFinset.mp he
      have hfib : (Finset.univ.filter fun d : H.Dart ↦ d.edge = s(u, v)) =
          {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
        ext ⟨⟨a, b⟩, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rcases h with h | h <;> cases h
          · rfl
          · exact Sym2.eq_swap
      have hne : (⟨(u, v), huv⟩ : H.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        H.ne_of_adj huv (congrArg (fun d : H.Dart ↦ d.fst) h)
      rw [hfib, Finset.sum_pair hne]
      dsimp [g, Sym2.lift]
      ring
  have h2 : ∑ d : H.Dart, g d =
      ∑ u : V, ∑ v ∈ H.neighborFinset u, (H.degree u : ℝ) * (H.degree v : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : H.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (H.mem_neighborFinset u d.snd).mpr <| by
        have hf : d.fst = u := (Finset.mem_filter.mp hd).2; simpa [hf] using d.adj)
      (fun d₁ hd₁ d₂ hd₂ hs ↦ by
        have hf₁ : d₁.fst = u := (Finset.mem_filter.mp hd₁).2
        have hf₂ : d₂.fst = u := (Finset.mem_filter.mp hd₂).2
        rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
        change a₁ = u at hf₁; change a₂ = u at hf₂; change b₁ = b₂ at hs
        subst hf₁ hf₂ hs; rfl)
      (fun v hv ↦ ⟨⟨(u, v), (H.mem_neighborFinset u v).mp hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun d hd ↦ by
        have hf : d.fst = u := (Finset.mem_filter.mp hd).2
        dsimp [g]; rw [hf])
  exact h1.symm.trans h2

/-- Casting `sigmaZ H` to `ℝ` recovers `H.sigmaIrregularity`. -/
theorem cast_sigmaZ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (sigmaZ H : ℝ) = H.sigmaIrregularity := by
  have hdecomp : H.sigmaIrregularity + 2 * H.secondZagrebIndex = H.forgottenIndex := by
    rw [SimpleGraph.sigmaIrregularity_def, SimpleGraph.forgottenIndex_def,
      SimpleGraph.secondZagrebIndex_def, ← H.edgeDegreeSum_mul_left 2, ← H.edgeDegreeSum_add]
    exact H.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by ring
  have hsig : H.sigmaIrregularity = H.forgottenIndex - 2 * H.secondZagrebIndex := by
    linarith [hdecomp]
  rw [hsig, H.forgottenIndex_eq_sum_degree_cube, dart_sum_degree_mul H, sigmaZ_def]
  push_cast
  rfl

/-- Comparing `SimpleGraph.sigmaIrregularity` over `ℝ` is equivalent to comparing `sigmaZ` over
`ℤ`. -/
theorem sigmaIrregularity_le_iff_sigmaZ_le {V : Type*} [Fintype V]
    (H₁ H₂ : SimpleGraph V) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] :
    H₁.sigmaIrregularity ≤ H₂.sigmaIrregularity ↔ sigmaZ H₁ ≤ sigmaZ H₂ := by
  rw [← cast_sigmaZ H₁, ← cast_sigmaZ H₂, Int.cast_le]

/-- Symmetry of summing an integer weight `g u v` over all ordered adjacent pairs `(u, v)`. -/
theorem sum_neighbor_symm {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (g : V → V → ℤ) :
    ∑ u : V, ∑ v ∈ H.neighborFinset u, g u v =
      ∑ u : V, ∑ v ∈ H.neighborFinset u, g v u := by
  classical
  have hswap : ∀ f : V → V → ℤ,
      ∑ u : V, ∑ v ∈ H.neighborFinset u, f u v =
        ∑ u : V, ∑ v : V, if H.Adj u v then f u v else 0 := fun f ↦ by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp [H.mem_neighborFinset]
  rw [hswap g, hswap (fun u v ↦ g v u), Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp [H.adj_comm]

/-- Graph obtained from `H` by adding the undirected edge `{a, b}` (`a ≠ b`). -/
def addEdge {V : Type*} (H : SimpleGraph V) (a b : V) (hab : a ≠ b) : SimpleGraph V where
  Adj u v := H.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
    (fun h2 ↦ h2.elim (fun ⟨rfl, rfl⟩ ↦ Or.inr (Or.inr ⟨rfl, rfl⟩))
      (fun ⟨rfl, rfl⟩ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  loopless := ⟨fun u h ↦ h.elim (H.loopless.irrefl u)
    (fun h2 ↦ h2.elim (fun ⟨rfl, hbu⟩ ↦ hab hbu) (fun ⟨rfl, hau⟩ ↦ hab hau.symm))⟩

/-- Definitional expansion of adjacency in `addEdge H a b hab`. -/
theorem addEdge_adj_def {V : Type*} (H : SimpleGraph V) (a b : V) (hab : a ≠ b) :
    (addEdge H a b hab).Adj =
      fun u v ↦ H.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by rfl

/-- Adjacency characterization in `addEdge H a b hab`. -/
@[simp, grind =]
theorem addEdge_adj {V : Type*} (H : SimpleGraph V) {a b u v : V} (hab : a ≠ b) :
    (addEdge H a b hab).Adj u v ↔ H.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by rfl

/-- Graph obtained from `H` by deleting any undirected edge between `a` and `b`. -/
def delEdge {V : Type*} (H : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h3 ↦ h2 (h3.elim
    (fun ⟨rfl, rfl⟩ ↦ Or.inr ⟨rfl, rfl⟩) (fun ⟨rfl, rfl⟩ ↦ Or.inl ⟨rfl, rfl⟩))⟩⟩
  loopless := ⟨fun u h ↦ H.loopless.irrefl u h.1⟩

/-- Definitional expansion of adjacency in `delEdge H a b`. -/
theorem delEdge_adj_def {V : Type*} (H : SimpleGraph V) (a b : V) :
    (delEdge H a b).Adj =
      fun u v ↦ H.Adj u v ∧ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by rfl

/-- Adjacency characterization in `delEdge H a b`. -/
@[simp, grind =]
theorem delEdge_adj {V : Type*} (H : SimpleGraph V) {a b u v : V} :
    (delEdge H a b).Adj u v ↔ H.Adj u v ∧ ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by rfl

/-- In `delEdge H a b`, `a` and `b` are non-adjacent. -/
theorem not_delEdge_adj_self {V : Type*} (H : SimpleGraph V) (a b : V) :
    ¬ (delEdge H a b).Adj a b := fun h ↦ (delEdge_adj H).mp h |>.2 (Or.inl ⟨rfl, rfl⟩)

/-- Adding back an existing edge `{a, b}` after `delEdge H a b` recovers `H`. -/
theorem addEdge_delEdge_eq {V : Type*} (H : SimpleGraph V) {a b : V} (hab : H.Adj a b) :
    addEdge (delEdge H a b) a b (H.ne_of_adj hab) = H := by
  ext u v
  simp only [addEdge_adj, delEdge_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨h1, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact hab
    · exact hab.symm
  · by_cases hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · exact Or.inr hpair
    · exact Or.inl ⟨h, hpair⟩

/-- Equality of graphs implies equality of `neighborFinset` across `DecidableRel` instances. -/
theorem neighborFinset_eq_of_eq {V : Type*} [Fintype V] {H₁ H₂ : SimpleGraph V}
    [inst₁ : DecidableRel H₁.Adj] [inst₂ : DecidableRel H₂.Adj] (h : H₁ = H₂) (v : V) :
    H₁.neighborFinset v = H₂.neighborFinset v := by
  subst h; obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _; rfl

/-- Equality of graphs implies equality of vertex degrees across `DecidableRel` instances. -/
theorem degree_eq_of_eq {V : Type*} [Fintype V] {H₁ H₂ : SimpleGraph V}
    [inst₁ : DecidableRel H₁.Adj] [inst₂ : DecidableRel H₂.Adj] (h : H₁ = H₂) (v : V) :
    H₁.degree v = H₂.degree v := by
  subst h; obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _; rfl

/-- Equality of graphs implies equality of `sigmaZ` across `DecidableRel` instances. -/
theorem sigmaZ_eq_of_eq {V : Type*} [Fintype V] {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) :
    sigmaZ H₁ = sigmaZ H₂ := by
  subst h
  rw [← Int.cast_inj (α := ℝ), cast_sigmaZ, cast_sigmaZ]
  exact SimpleGraph.sigmaIrregularity_congr_decidable _ _ _

/-- Neighbor finset of `a` after adding edge `{a, b}`. -/
theorem neighborFinset_addEdge_left {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {a b : V} (hab : a ≠ b)
    [DecidableRel (addEdge H a b hab).Adj] :
    (addEdge H a b hab).neighborFinset a = insert b (H.neighborFinset a) := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
    addEdge_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h1 | ⟨_, rfl⟩ | ⟨hba, _⟩
    · exact Or.inr h1
    · exact Or.inl rfl
    · exact absurd hba hab
  · rcases h with rfl | h1
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl h1

/-- Neighbor finset of `b` after adding edge `{a, b}`. -/
theorem neighborFinset_addEdge_right {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {a b : V} (hab : a ≠ b)
    [DecidableRel (addEdge H a b hab).Adj] :
    (addEdge H a b hab).neighborFinset b = insert a (H.neighborFinset b) := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
    addEdge_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h1 | ⟨hab', _⟩ | ⟨_, rfl⟩
    · exact Or.inr h1
    · exact absurd hab'.symm hab
    · exact Or.inl rfl
  · rcases h with rfl | h1
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl h1

/-- Neighbor finset of `z ∉ {a, b}` is unchanged by `addEdge H a b hab`. -/
theorem neighborFinset_addEdge_other {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {a b z : V} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    [DecidableRel (addEdge H a b hab).Adj] :
    (addEdge H a b hab).neighborFinset z = H.neighborFinset z := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, addEdge_adj]
  exact ⟨fun h ↦ h.elim id (fun h2 ↦ h2.elim (fun h3 ↦ absurd h3.1 hza)
    (fun h3 ↦ absurd h3.1 hzb)), Or.inl⟩

/-- Degree of `a` increases by `1` when adding a missing edge `{a, b}`. -/
theorem degree_addEdge_left {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {a b : V} (hab : a ≠ b) (hnadj : ¬ H.Adj a b)
    [DecidableRel (addEdge H a b hab).Adj] :
    (addEdge H a b hab).degree a = H.degree a + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_addEdge_left,
    Finset.card_insert_of_notMem ((H.mem_neighborFinset a b).not.mpr hnadj),
    H.card_neighborFinset_eq_degree]

/-- Degree of `b` increases by `1` when adding a missing edge `{a, b}`. -/
theorem degree_addEdge_right {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {a b : V} (hab : a ≠ b) (hnadj : ¬ H.Adj a b)
    [DecidableRel (addEdge H a b hab).Adj] :
    (addEdge H a b hab).degree b = H.degree b + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_addEdge_right,
    Finset.card_insert_of_notMem ((H.mem_neighborFinset b a).not.mpr fun h ↦ hnadj h.symm),
    H.card_neighborFinset_eq_degree]

/-- Degree of `z ∉ {a, b}` is unchanged by adding `{a, b}`. -/
theorem degree_addEdge_other {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {a b z : V} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    [DecidableRel (addEdge H a b hab).Adj] :
    (addEdge H a b hab).degree z = H.degree z := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_addEdge_other H hab hza hzb,
    H.card_neighborFinset_eq_degree]

/-- Adding a missing edge `{a, b}` changes `sigmaZ` by exactly `QZ H a b`. -/
theorem sigmaZ_addEdge {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {a b : V} (hab : a ≠ b) (hnadj : ¬ H.Adj a b)
    [DecidableRel (addEdge H a b hab).Adj] :
    sigmaZ (addEdge H a b hab) - sigmaZ H = QZ H a b := by
  classical
  let H' := addEdge H a b hab
  let δ : V → ℤ := fun u ↦ (if u = a then 1 else 0) + (if u = b then 1 else 0)
  have hdeg : ∀ u : V, (H'.degree u : ℤ) = (H.degree u : ℤ) + δ u := fun u ↦ by
    by_cases hua : u = a
    · subst hua; simp [H', δ, hab, degree_addEdge_left H hab hnadj]
    · by_cases hub : u = b
      · subst hub; simp [H', δ, hab.symm, degree_addEdge_right H hab hnadj]
      · simp [H', δ, hua, hub, degree_addEdge_other H hab hua hub]
  have hcube : (∑ u : V, (H'.degree u : ℤ) ^ 3) - (∑ u : V, (H.degree u : ℤ) ^ 3) =
      ((H.degree a : ℤ) + 1) ^ 3 - (H.degree a : ℤ) ^ 3 +
        (((H.degree b : ℤ) + 1) ^ 3 - (H.degree b : ℤ) ^ 3) := by
    rw [← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∑ u ∈ (Finset.univ.erase a).erase b,
        ((H'.degree u : ℤ) ^ 3 - (H.degree u : ℤ) ^ 3) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hub : u ≠ b := (Finset.mem_erase.mp hu).1
        have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        rw [degree_addEdge_other H hab hua hub, sub_self]
    rw [hrest, add_zero, degree_addEdge_left H hab hnadj, degree_addEdge_right H hab hnadj]
    push_cast
    ring
  have hnbhd_split :
      (∑ u : V, ∑ v ∈ H'.neighborFinset u, (H'.degree u : ℤ) * (H'.degree v : ℤ)) =
      2 * ((H.degree a : ℤ) + 1) * ((H.degree b : ℤ) + 1) +
        ∑ u : V, ∑ v ∈ H.neighborFinset u, (H'.degree u : ℤ) * (H'.degree v : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∑ u ∈ (Finset.univ.erase a).erase b,
        ∑ v ∈ H'.neighborFinset u, (H'.degree u : ℤ) * (H'.degree v : ℤ) =
        ∑ u ∈ (Finset.univ.erase a).erase b,
          ∑ v ∈ H.neighborFinset u, (H'.degree u : ℤ) * (H'.degree v : ℤ) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hub : u ≠ b := (Finset.mem_erase.mp hu).1
        have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        rw [neighborFinset_addEdge_other H hab hua hub]
    rw [hrest, neighborFinset_addEdge_left H hab, neighborFinset_addEdge_right H hab,
      Finset.sum_insert ((H.mem_neighborFinset a b).not.mpr hnadj),
      Finset.sum_insert ((H.mem_neighborFinset b a).not.mpr fun h ↦ hnadj h.symm),
      degree_addEdge_left H hab hnadj, degree_addEdge_right H hab hnadj]
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      degree_addEdge_left H hab hnadj, degree_addEdge_right H hab hnadj]
    push_cast
    ring
  have hprod_diff :
      (∑ u : V, ∑ v ∈ H.neighborFinset u, (H'.degree u : ℤ) * (H'.degree v : ℤ)) -
        (∑ u : V, ∑ v ∈ H.neighborFinset u, (H.degree u : ℤ) * (H.degree v : ℤ)) =
      2 * (∑ z ∈ H.neighborFinset a, (H.degree z : ℤ) +
        ∑ z ∈ H.neighborFinset b, (H.degree z : ℤ)) := by
    have h1 : ∀ u : V, ∀ v ∈ H.neighborFinset u,
        (H'.degree u : ℤ) * (H'.degree v : ℤ) - (H.degree u : ℤ) * (H.degree v : ℤ) =
          δ u * (H.degree v : ℤ) + (H.degree u : ℤ) * δ v := fun u v hv ↦ by
      have huv : H.Adj u v := (H.mem_neighborFinset u v).mp hv
      have hδ0 : δ u * δ v = 0 := by
        by_cases hua : u = a
        · subst hua
          have hva : v ≠ u := H.ne_of_adj huv |>.symm
          have hvb : v ≠ b := fun h ↦ hnadj (h ▸ huv)
          simp [δ, hva, hvb]
        · by_cases hub : u = b
          · subst hub
            have hvb : v ≠ u := H.ne_of_adj huv |>.symm
            have hva : v ≠ a := fun h ↦ hnadj (h ▸ huv.symm)
            simp [δ, hva, hvb]
          · simp [δ, hua, hub]
      rw [hdeg u, hdeg v]
      linear_combination hδ0
    rw [← Finset.sum_sub_distrib]
    have h2 : ∑ u : V, (∑ v ∈ H.neighborFinset u, (H'.degree u : ℤ) * (H'.degree v : ℤ) -
        ∑ v ∈ H.neighborFinset u, (H.degree u : ℤ) * (H.degree v : ℤ)) =
        (∑ u : V, ∑ v ∈ H.neighborFinset u, δ u * (H.degree v : ℤ)) +
          (∑ u : V, ∑ v ∈ H.neighborFinset u, (H.degree u : ℤ) * δ v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (h1 u)
    rw [h2, sum_neighbor_symm H (fun u v ↦ (H.degree u : ℤ) * δ v)]
    have hhalf : ∑ u : V, ∑ v ∈ H.neighborFinset u, δ u * (H.degree v : ℤ) =
        ∑ z ∈ H.neighborFinset a, (H.degree z : ℤ) +
          ∑ z ∈ H.neighborFinset b, (H.degree z : ℤ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have h0 : ∑ u ∈ (Finset.univ.erase a).erase b,
          ∑ v ∈ H.neighborFinset u, δ u * (H.degree v : ℤ) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hub : u ≠ b := (Finset.mem_erase.mp hu).1
          have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          simp [δ, hua, hub]
      rw [h0, add_zero]
      simp [δ, hab, hab.symm]
    have hsym : ∑ u : V, ∑ v ∈ H.neighborFinset u, (H.degree v : ℤ) * δ u =
        ∑ u : V, ∑ v ∈ H.neighborFinset u, δ u * (H.degree v : ℤ) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsym, hhalf]
    ring
  rw [sigmaZ_def, sigmaZ_def, QZ_def, fZ_eq H a, fZ_eq H b]
  linarith [hcube, hnbhd_split, hprod_diff]

/-! ### 3. Extremal Single-Edge Perturbation Bounds (Move A and Move Del) -/

/-- Every vertex in a connected finite simple graph on at least `2` vertices has degree `≥ 1`. -/
theorem one_le_degree_of_connected {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hconn : H.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ H.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ =>
    rw [← H.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨w, (H.mem_neighborFinset v w).mpr hvw⟩

/-- At any vertex `v` attaining `G.maxDegree`, `fZ G v` is at least `G.degree v`. -/
theorem fZ_ge_degree_of_max {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (hv : G.degree v = G.maxDegree) :
    (G.degree v : ℤ) ≤ fZ G v := by
  rw [fZ_def]
  calc (G.degree v : ℤ) = ∑ _z ∈ G.neighborFinset v, (1 : ℤ) := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    _ ≤ ∑ z ∈ G.neighborFinset v, (2 * ((G.degree v : ℤ) - (G.degree z : ℤ)) + 1) :=
        Finset.sum_le_sum fun z _ ↦ by
          have hz : G.degree z ≤ G.degree v := hv ▸ G.degree_le_maxDegree z
          omega

/-- **Move A (Non-edge addition between non-leaves)**: adding a missing edge between two vertices
of degree `≥ 2` preserves connectivity and `leafFinset`, forcing `QZ G a b ≤ 0`. -/
theorem qz_le_zero_of_nonLeaf {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity)
    {a b : V} (ha : 2 ≤ G.degree a) (hb : 2 ≤ G.degree b)
    (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    QZ G a b ≤ 0 := by
  classical
  let G' := addEdge G a b hab
  have hconn' : G'.Connected := hconn.mono fun _ _ h ↦ Or.inl h
  have hleaf : G'.leafFinset = G.leafFinset := by
    ext v
    rw [SimpleGraph.mem_leafFinset, SimpleGraph.mem_leafFinset,
      G'.isLeaf_iff_degree_eq_one, G.isLeaf_iff_degree_eq_one]
    by_cases hva : v = a
    · subst hva; rw [degree_addEdge_left G hab hnadj]; omega
    · by_cases hvb : v = b
      · subst hvb; rw [degree_addEdge_right G hab hnadj]; omega
      · rw [degree_addEdge_other G hab hva hvb]
  have hle : sigmaZ G' ≤ sigmaZ G :=
    (sigmaIrregularity_le_iff_sigmaZ_le G' G).mp (hmax G' hconn' (congrArg Finset.card hleaf))
  linarith [sigmaZ_addEdge G hab hnadj]

/-- **Move Del (Non-bridge deletion between vertices of degree `≥ 3`)**: if `delEdge G x w` is
connected and `x, w` both have degree `≥ 3`, then `2 * (d_x + d_w - 1) ≤ QZ G x w`. -/
theorem two_mul_deg_le_qz_of_delEdge_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → H.leafFinset.card = G.leafFinset.card →
      H.sigmaIrregularity ≤ G.sigmaIrregularity)
    {x w : V} (hxw : G.Adj x w) (hx : 3 ≤ G.degree x) (hw : 3 ≤ G.degree w)
    (hconn₀ : (delEdge G x w).Connected) :
    2 * ((G.degree x : ℤ) + (G.degree w : ℤ) - 1) ≤ QZ G x w := by
  classical
  let G₀ := delEdge G x w
  have hne : x ≠ w := G.ne_of_adj hxw
  have hnadj₀ : ¬ G₀.Adj x w := not_delEdge_adj_self G x w
  have heqG : addEdge G₀ x w hne = G := addEdge_delEdge_eq G hxw
  have hdx : G.degree x = G₀.degree x + 1 :=
    (degree_eq_of_eq heqG.symm x).trans (degree_addEdge_left G₀ hne hnadj₀)
  have hdw : G.degree w = G₀.degree w + 1 :=
    (degree_eq_of_eq heqG.symm w).trans (degree_addEdge_right G₀ hne hnadj₀)
  have hdz : ∀ z, z ≠ x → z ≠ w → G.degree z = G₀.degree z := fun z hzx hzw ↦
    (degree_eq_of_eq heqG.symm z).trans (degree_addEdge_other G₀ hne hzx hzw)
  have hleaf : G₀.leafFinset = G.leafFinset := by
    ext v
    rw [SimpleGraph.mem_leafFinset, SimpleGraph.mem_leafFinset,
      G₀.isLeaf_iff_degree_eq_one, G.isLeaf_iff_degree_eq_one]
    by_cases hvx : v = x
    · subst hvx; omega
    · by_cases hvw : v = w
      · subst hvw; omega
      · rw [hdz v hvx hvw]
  have hle : sigmaZ G₀ ≤ sigmaZ G :=
    (sigmaIrregularity_le_iff_sigmaZ_le G₀ G).mp (hmax G₀ hconn₀ (congrArg Finset.card hleaf))
  have hsig : sigmaZ G - sigmaZ G₀ = QZ G₀ x w := by
    have h := sigmaZ_addEdge G₀ hne hnadj₀
    have hcast := sigmaZ_eq_of_eq heqG
    linarith
  have hsum_x : ∑ z ∈ G.neighborFinset x, (G.degree z : ℤ) =
      (G.degree w : ℤ) + ∑ z ∈ G₀.neighborFinset x, (G₀.degree z : ℤ) := by
    have hnb : G.neighborFinset x = insert w (G₀.neighborFinset x) :=
      (neighborFinset_eq_of_eq heqG.symm x).trans (neighborFinset_addEdge_left G₀ hne)
    rw [hnb, Finset.sum_insert ((G₀.mem_neighborFinset x w).not.mpr hnadj₀)]
    congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzx : z ≠ x := G₀.ne_of_adj ((G₀.mem_neighborFinset x z).mp hz) |>.symm
    have hzw : z ≠ w := fun h ↦ hnadj₀ (h ▸ (G₀.mem_neighborFinset x z).mp hz)
    rw [hdz z hzx hzw]
  have hsum_w : ∑ z ∈ G.neighborFinset w, (G.degree z : ℤ) =
      (G.degree x : ℤ) + ∑ z ∈ G₀.neighborFinset w, (G₀.degree z : ℤ) := by
    have hnb : G.neighborFinset w = insert x (G₀.neighborFinset w) :=
      (neighborFinset_eq_of_eq heqG.symm w).trans (neighborFinset_addEdge_right G₀ hne)
    rw [hnb, Finset.sum_insert ((G₀.mem_neighborFinset w x).not.mpr fun h ↦ hnadj₀ h.symm)]
    congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzw : z ≠ w := G₀.ne_of_adj ((G₀.mem_neighborFinset w z).mp hz) |>.symm
    have hzx : z ≠ x := fun h ↦ hnadj₀ (h ▸ ((G₀.mem_neighborFinset w z).mp hz).symm)
    rw [hdz z hzx hzw]
  have hqz : QZ G₀ x w = QZ G x w - 2 * ((G.degree x : ℤ) + (G.degree w : ℤ) - 1) := by
    rw [QZ_def, QZ_def, fZ_eq G₀ x, fZ_eq G₀ w, fZ_eq G x, fZ_eq G w, hsum_x, hsum_w, hdx, hdw]
    push_cast
    ring
  linarith

end Perturbations

end Papers.arxiv_2503_12909
