module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2510_15546.GraphAmenability
public import Papers.arxiv_2510_15546.Schur

import PaperLib.Analysis.Fredholm.DirectSumSpectrum

/-!
# Regular Tree Counterexample: Non-Amenability and Kesten Spectral Norm

Formalizes Remark 7.3 (`rem:tree-counterexample`, `0712_v26.tex`, lines 1495–1501) of Ennaceur
and Jadlaoui (`arXiv:2510.15546`) under standard Lean axioms: the infinite `d`-regular tree `T_d`
(`d ≥ 3`) is an infinite, `d`-regular, bipartite, non-amenable tree with Kesten adjacency norm
`2√(d-1)` and exact `0`-Laplacian norm `d + 2√(d-1) < 2d` (`0 ∉ spec(Δ₀)`).

## Main declarations (`namespace Papers.arxiv_2510_15546`)

* `regularTreeVertex`, `regularTreeRoot`, `regularTreeGraph`, `regularTreeChildren`,
  `regularTreeNeighbors`, `isRegularOfDeg_regularTreeGraph`, `regularTreeColor`,
  `isBipartite_regularTreeGraph`, `isTree_regularTreeGraph`.
* `regularTree_boundary_ineq`, `not_isGraphAmenable_regularTreeGraph`.
* `treeAdjKernel`, `treeAdjOp`, `treeLaplacian0Op`, `isSelfAdjoint_treeAdjOp`,
  `isSelfAdjoint_treeLaplacian0Op`, `nonneg_treeLaplacian0Op`,
  `inner_treeLaplacian0Op_eq_graphDirichletEnergy`.
* `inner_treeAdjOp_norm_le`, `opNorm_treeAdjOp_le`, `spectrum_real_treeAdjOp_subset`,
  `regularTreeSphere`, `regularTreeBall`, `treeRadialVec`, `treeAltRadialVec`,
  `two_sqrt_mem_spectrum_treeAdjOp`, `neg_two_sqrt_mem_spectrum_treeAdjOp`,
  `opNorm_treeAdjOp_eq`, `add_two_sqrt_mem_spectrum_treeLaplacian0Op`,
  `opNorm_treeLaplacian0Op_eq`, `opNorm_treeLaplacian0Op_lt_two_mul`,
  `zero_notMem_spectrum_treeLaplacian0Op`.

## Source correspondence & errata

* Section `sharp`, Remark `rem:tree-counterexample` (`0712_v26.tex`, 1495–1501). Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

open Finset SimpleGraph
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Explicit `d`-regular tree `regularTreeVertex d` and `regularTreeGraph d` -/

/-- Vertices of `T_d`, modeled as reduced words `List (Fin d)` with no adjacent equal letters. -/
def regularTreeVertex (d : ℕ) : Type :=
  { l : List (Fin d) // l.IsChain (· ≠ ·) }

/-- Decidable equality on reduced-word tree vertices. -/
instance instDecidableEqRegularTreeVertex (d : ℕ) : DecidableEq (regularTreeVertex d) :=
  inferInstanceAs (DecidableEq { l : List (Fin d) // l.IsChain (· ≠ ·) })

/-- The empty-word root vertex `[]` of `regularTreeVertex d`. -/
def regularTreeRoot (d : ℕ) : regularTreeVertex d := ⟨[], List.IsChain.nil⟩

/-- Nonemptiness of `regularTreeVertex d` via the root `[]`. -/
instance instNonemptyRegularTreeVertex (d : ℕ) : Nonempty (regularTreeVertex d) :=
  ⟨regularTreeRoot d⟩

/-- The `d`-regular tree `T_d` on `regularTreeVertex d`. -/
def regularTreeGraph (d : ℕ) : SimpleGraph (regularTreeVertex d) where
  Adj u v := (∃ a : Fin d, v.1 = a :: u.1) ∨ (∃ a : Fin d, u.1 = a :: v.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, ha⟩ | ⟨_, ha⟩ <;> (have := congrArg List.length ha; simp at this)⟩

/-- Definitional equation for `regularTreeGraph`. -/
theorem regularTreeGraph_def (d : ℕ) :
    regularTreeGraph d =
      { Adj := fun u v ↦ (∃ a : Fin d, v.1 = a :: u.1) ∨ (∃ a : Fin d, u.1 = a :: v.1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
            (have := congrArg List.length ha; simp at this)⟩ } := rfl

/-- Characterization of adjacency in `regularTreeGraph d`. -/
theorem regularTreeGraph_adj (d : ℕ) (u v : regularTreeVertex d) :
    (regularTreeGraph d).Adj u v ↔
      (∃ a : Fin d, v.1 = a :: u.1) ∨ (∃ a : Fin d, u.1 = a :: v.1) := Iff.rfl

/-- Tail of a reduced word remains a reduced word. -/
theorem regularTreeVertex_isChain_tail {d : ℕ} (u : regularTreeVertex d) :
    u.1.tail.IsChain (· ≠ ·) := by
  rcases u with ⟨l, hl⟩
  cases hl with | nil => exact .nil | singleton _ => exact .nil | cons_cons _ h => exact h

/-- Tail parent vertex of a reduced-word vertex `u`. -/
def regularTreeTail {d : ℕ} (u : regularTreeVertex d) : regularTreeVertex d :=
  ⟨u.1.tail, regularTreeVertex_isChain_tail u⟩

/-- Prepending a letter differing from `u.1.head?` preserves reducedness. -/
theorem regularTreeVertex_isChain_cons {d : ℕ} (u : regularTreeVertex d) (a : Fin d)
    (hne : u.1.head? ≠ some a) : (a :: u.1).IsChain (· ≠ ·) := by
  rcases u with ⟨_ | ⟨b, tail⟩, hu⟩
  · exact .singleton a
  · exact .cons_cons (fun h ↦ hne (by simp [h])) hu

private lemma tail_eq_of_adj_length_le {d : ℕ} {u v : regularTreeVertex d}
    (huv : (regularTreeGraph d).Adj u v) (hlen : v.1.length ≤ u.1.length) :
    v.1 = u.1.tail := by
  rcases huv with ⟨_, ha⟩ | ⟨_, ha⟩
  · have := congrArg List.length ha; simp at this; omega
  · rw [ha]; rfl

/-- Outward children `{a :: u | u.head? ≠ some a}` of a reduced-word vertex `u`. -/
def regularTreeChildren (d : ℕ) (u : regularTreeVertex d) : Finset (regularTreeVertex d) :=
  (Finset.univ.filter fun a : Fin d ↦ u.1.head? ≠ some a).attach.map
    ⟨fun x ↦ ⟨x.1 :: u.1, regularTreeVertex_isChain_cons u x.1 (by
        have hx := x.2; rw [mem_filter] at hx; exact hx.2)⟩,
      fun _ _ h ↦ Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1⟩

@[simp]
theorem mem_regularTreeChildren (d : ℕ) (u v : regularTreeVertex d) :
    v ∈ regularTreeChildren d u ↔ ∃ a : Fin d, v.1 = a :: u.1 := by
  simp only [regularTreeChildren, mem_map, mem_attach, true_and, Subtype.exists, mem_filter,
    mem_univ]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, (congrArg Subtype.val ha).symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_,
    Subtype.ext ha.symm⟩⟩
  rcases hu : u.1 with _ | ⟨b, tail⟩
  · simp
  · have hne : a ≠ b :=
      (List.isChain_cons_cons.mp (hu ▸ ha ▸ v.2 : (a :: b :: tail).IsChain (· ≠ ·))).1
    simp [hne.symm]

/-- Outward child count: `d` at `[]` and `d - 1` elsewhere (`1 ≤ d`). -/
theorem card_regularTreeChildren {d : ℕ} (hd : 1 ≤ d) (u : regularTreeVertex d) :
    (regularTreeChildren d u).card = if u.1 = [] then d else d - 1 := by
  have _ := hd; rw [regularTreeChildren, card_map, card_attach]
  rcases hu : u.1 with _ | ⟨b, tail⟩
  · simp
  · have hfilt : (Finset.univ.filter fun a : Fin d ↦ (b :: tail).head? ≠ some a) =
        Finset.univ.erase b := by ext a; simp [eq_comm]
    rw [ite_eq_right_iff.mpr (by simp), hfilt, card_erase_of_mem (mem_univ b), card_univ,
      Fintype.card_fin]

/-- Explicit finite set of neighbors of `u` in `regularTreeGraph d`. -/
def regularTreeNeighbors (d : ℕ) (u : regularTreeVertex d) : Finset (regularTreeVertex d) :=
  if u.1 = [] then regularTreeChildren d u
  else insert (regularTreeTail u) (regularTreeChildren d u)

@[simp]
theorem mem_regularTreeNeighbors (d : ℕ) (u v : regularTreeVertex d) :
    v ∈ regularTreeNeighbors d u ↔ (regularTreeGraph d).Adj u v := by
  rw [regularTreeNeighbors, regularTreeGraph_adj]
  by_cases hu : u.1 = []
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim, mem_regularTreeChildren]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, ha⟩ ↦ by rw [hu] at ha; cases ha⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, mem_insert, mem_regularTreeChildren]
    rcases hcons : u.1 with _ | ⟨a₀, _⟩
    · exact (hu hcons).elim
    · refine ⟨fun h ↦ h.elim (fun hr ↦ Or.inr ⟨a₀, hr ▸ by simp [regularTreeTail, hcons]⟩) Or.inl,
        fun h ↦ h.elim Or.inr fun ⟨_, ha⟩ ↦ Or.inl (Subtype.ext ?_)⟩
      exact show v.1 = (regularTreeTail u).1 by simp [regularTreeTail, hcons, (List.cons.inj ha).2]

/-- For every `d ≥ 1`, `regularTreeNeighbors d u` has cardinality `d`. -/
theorem card_regularTreeNeighbors (d : ℕ) (hd : 1 ≤ d) (u : regularTreeVertex d) :
    (regularTreeNeighbors d u).card = d := by
  rw [regularTreeNeighbors]
  by_cases hu : u.1 = []
  · simp [hu, card_regularTreeChildren hd u]
  · have hnot : regularTreeTail u ∉ regularTreeChildren d u := by
      rw [mem_regularTreeChildren]; rintro ⟨_, ha⟩
      have hlen := congrArg List.length ha
      rcases hu' : u.1 with _ | ⟨_, _⟩
      · exact hu hu'
      · simp [regularTreeTail, hu'] at hlen; omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, card_insert_of_notMem hnot,
      card_regularTreeChildren hd u, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
    exact Nat.sub_add_cancel hd

/-- The `d`-regular tree `regularTreeGraph d` is `d`-regular for `d ≥ 1`. -/
theorem isRegularOfDeg_regularTreeGraph {d : ℕ} (hd : 1 ≤ d) :
    IsRegularOfDeg (regularTreeGraph d) d := fun u ↦
  ⟨regularTreeNeighbors d u, mem_regularTreeNeighbors d u, card_regularTreeNeighbors d hd u⟩

/-- Proper `2`-coloring of `regularTreeGraph d` by word-length parity. -/
def regularTreeColor {d : ℕ} (u : regularTreeVertex d) : Fin 2 :=
  ⟨u.1.length % 2, Nat.mod_lt _ (by decide)⟩

/-- `regularTreeGraph d` is bipartite for every `d`. -/
theorem isBipartite_regularTreeGraph (d : ℕ) : (regularTreeGraph d).IsBipartite := by
  refine ⟨Coloring.mk regularTreeColor fun {u v} huv heq ↦ ?_⟩
  have hval := congrArg Fin.val heq; dsimp [regularTreeColor] at hval
  rcases huv with ⟨_, ha⟩ | ⟨_, ha⟩ <;> (have := congrArg List.length ha; simp at this; omega)

/-- Every `d`-regular tree `regularTreeGraph d` (`d ≥ 1`) is a tree (`IsTree`). -/
theorem isTree_regularTreeGraph {d : ℕ} (hd : 1 ≤ d) : (regularTreeGraph d).IsTree := by
  have _ := hd; refine ⟨⟨fun u v ↦ ?_⟩, fun v c hc ↦ ?_⟩
  · have hr : ∀ w : regularTreeVertex d, (regularTreeGraph d).Reachable w (regularTreeRoot d) :=
      fun ⟨l, hl⟩ ↦ by
      induction l with
      | nil => exact Reachable.refl _
      | cons a tail ih =>
        have hadj : (regularTreeGraph d).Adj ⟨a :: tail, hl⟩
            ⟨tail, regularTreeVertex_isChain_tail ⟨a :: tail, hl⟩⟩ := Or.inr ⟨a, rfl⟩
        exact hadj.reachable.trans (ih _)
    exact (hr u).trans (hr v).symm
  · obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image c.support.toFinset
      (fun x : regularTreeVertex d ↦ x.1.length) ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
    let c' := c.rotate w hw; have hc' : c'.IsCycle := (Walk.isCycle_rotate hw).mpr hc
    have h1 := hw_max c'.snd
      (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c w hw).mp (c'.getVert_mem_support 1)))
    have h2 := hw_max c'.penultimate (List.mem_toFinset.mpr
      ((Walk.mem_support_rotate_iff c w hw).mp (c'.getVert_mem_support (c'.length - 1))))
    exact hc'.snd_ne_penultimate (Subtype.ext
      ((tail_eq_of_adj_length_le (c'.adj_snd hc'.not_nil) h1).trans
        (tail_eq_of_adj_length_le (c'.adj_penultimate hc'.not_nil).symm h2).symm))

/-! ### 2. Non-amenability for `d ≥ 3` -/

/-- Exact vertex-boundary lower bound on `regularTreeGraph d` (`d ≥ 1`):
`(d - 2) * #Ω + 2 ≤ d * #(∂Ω)` for every nonempty finite vertex set `Ω`. -/
theorem regularTree_boundary_ineq {d : ℕ} (hd : 1 ≤ d) {Ω : Finset (regularTreeVertex d)}
    (hΩ : Ω.Nonempty) :
    ((d : ℝ) - 2) * (Ω.card : ℝ) + 2 ≤
      (d : ℝ) * ((innerVertexBoundaryFinset (regularTreeGraph d) Ω).card : ℝ) := by
  classical
  let E_int := (Ω ×ˢ Ω).filter fun p : regularTreeVertex d × regularTreeVertex d ↦
    (regularTreeGraph d).Adj p.1 p.2
  obtain ⟨u₀, hu₀, hu₀_min⟩ := Finset.exists_min_image Ω (fun x ↦ x.1.length) hΩ
  let φ : regularTreeVertex d × regularTreeVertex d → regularTreeVertex d × Bool :=
    fun p ↦ if p.1.1.length < p.2.1.length then (p.2, false) else (p.1, true)
  have hφ_inj : Set.InjOn φ (E_int : Set _) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hadj₁ : (regularTreeGraph d).Adj p₁.1 p₁.2 := (mem_filter.mp hp₁).2
    have hadj₂ : (regularTreeGraph d).Adj p₂.1 p₂.2 := (mem_filter.mp hp₂).2
    by_cases h1 : p₁.1.1.length < p₁.2.1.length <;> by_cases h2 : p₂.1.1.length < p₂.2.1.length
    · simp only [φ, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      exact Prod.ext (Subtype.ext ((tail_eq_of_adj_length_le hadj₁.symm h1.le).trans
        (heq.1 ▸ tail_eq_of_adj_length_le hadj₂.symm h2.le).symm)) heq.1
    · simp [φ, h1, h2] at heq
    · simp [φ, h1, h2] at heq
    · simp only [φ, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (Subtype.ext ((tail_eq_of_adj_length_le hadj₁
        (Nat.le_of_not_lt h1)).trans
        (heq.1 ▸ tail_eq_of_adj_length_le hadj₂ (Nat.le_of_not_lt h2)).symm))
  have hφ_mem : ∀ p ∈ E_int, φ p ∈ (Ω.erase u₀) ×ˢ (Finset.univ : Finset Bool) := by
    intro ⟨x, y⟩ hp
    rcases mem_filter.mp hp with ⟨hxy_mem, hadj⟩; rcases mem_product.mp hxy_mem with ⟨hx, hy⟩
    by_cases hlt : x.1.length < y.1.length
    · rw [show φ (x, y) = (y, false) from ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
        mem_product, mem_erase]
      refine ⟨⟨fun heq ↦ ?_, hy⟩, mem_univ _⟩
      dsimp only at heq; have hle := hu₀_min x hx; rw [← heq] at hle; omega
    · rw [show φ (x, y) = (x, true) from ite_eq_right_iff.mpr fun h ↦ (hlt h).elim,
        mem_product, mem_erase]
      refine ⟨⟨fun heq ↦ ?_, hx⟩, mem_univ _⟩
      dsimp only at heq; have hle := hu₀_min y hy; rw [← heq] at hle
      rcases hadj with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
        (have := congrArg List.length ha; simp at this; omega)
  have hE_le : E_int.card ≤ 2 * (Ω.card - 1) :=
    (Finset.card_le_card_of_injOn φ hφ_mem hφ_inj).trans_eq
      (by rw [card_product, card_erase_of_mem hu₀, card_univ, Fintype.card_bool, mul_comm])
  have hE_eq : E_int.card = ∑ x ∈ Ω, ((regularTreeNeighbors d x).filter (· ∈ Ω)).card := by
    rw [Finset.card_filter, Finset.sum_product]; refine sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.card_filter]; congr 1; ext y; simp [and_comm]
  have hbdry_sum : ∑ x ∈ Ω, ((regularTreeNeighbors d x).filter (· ∉ Ω)).card ≤
      d * (innerVertexBoundaryFinset (regularTreeGraph d) Ω).card := by
    have hpt : ∑ x ∈ Ω, ((regularTreeNeighbors d x).filter (· ∉ Ω)).card ≤
        ∑ x ∈ Ω, if x ∈ innerVertexBoundaryFinset (regularTreeGraph d) Ω then d else 0 := by
      refine sum_le_sum fun x hx ↦ ?_
      split_ifs with hbd
      · exact (card_filter_le _ _).trans (card_regularTreeNeighbors d hd x).le
      · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        exact fun y hy hyΩ ↦ hbd (mem_innerVertexBoundaryFinset.mpr
          ⟨hx, y, hyΩ, (mem_regularTreeNeighbors d x y).mp hy⟩)
    have hs : (∑ x ∈ Ω, if x ∈ innerVertexBoundaryFinset (regularTreeGraph d) Ω then d else 0) =
        ∑ _x ∈ innerVertexBoundaryFinset (regularTreeGraph d) Ω, d := by
      rw [← Finset.sum_subset (fun x hx ↦ (mem_innerVertexBoundaryFinset.mp hx).1)
        (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim)]
      exact sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ (h hx).elim
    refine hpt.trans_eq ?_
    rw [hs, sum_const, smul_eq_mul, mul_comm]
  have hdeg_nat : d * Ω.card =
      E_int.card + ∑ x ∈ Ω, ((regularTreeNeighbors d x).filter (· ∉ Ω)).card := by
    rw [hE_eq, ← sum_add_distrib, mul_comm d Ω.card, ← smul_eq_mul,
      ← sum_const (s := Ω) (b := d)]
    exact sum_congr rfl fun x _ ↦
      ((Finset.card_filter_add_card_filter_not (s := regularTreeNeighbors d x) (· ∈ Ω)).trans
        (card_regularTreeNeighbors d hd x)).symm
  have hnat : d * Ω.card ≤ 2 * (Ω.card - 1) +
      d * (innerVertexBoundaryFinset (regularTreeGraph d) Ω).card := by omega
  have hsub : ((Ω.card - 1 : ℕ) : ℝ) = (Ω.card : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hΩ.card_pos), Nat.cast_one]
  have hreal : ((d * Ω.card : ℕ) : ℝ) ≤
      ((2 * (Ω.card - 1) +
        d * (innerVertexBoundaryFinset (regularTreeGraph d) Ω).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast [hsub] at hreal; linarith

/-- For every `d ≥ 3`, the `d`-regular tree `regularTreeGraph d` is non-amenable. -/
theorem not_isGraphAmenable_regularTreeGraph {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsGraphAmenable (regularTreeGraph d) := by
  intro hamen; have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨Ω, hΩ_ne, hbdry⟩ := hamen.exists_finset_lt (div_pos (show (0 : ℝ) < (d : ℝ) - 2 by
    linarith) hd_pos)
  have hineq := regularTree_boundary_ineq (by omega : 1 ≤ d) hΩ_ne
  have hmul : (d : ℝ) * ((innerVertexBoundaryFinset (regularTreeGraph d) Ω).card : ℝ) <
      ((d : ℝ) - 2) * (Ω.card : ℝ) :=
    (mul_lt_mul_of_pos_left hbdry hd_pos).trans_eq (by field_simp [hd_pos.ne'])
  linarith

/-! ### 3. Adjacency and `0`-Laplacian operators on `ℓ²(regularTreeVertex d, ℂ)` -/

/-- `{0,1}` adjacency kernel of `regularTreeGraph d`. -/
noncomputable def treeAdjKernel (d : ℕ) (u v : regularTreeVertex d) : ℝ :=
  by classical exact if (regularTreeGraph d).Adj u v then 1 else 0

/-- Bounded self-adjoint adjacency operator `A_{T_d}` on `ℓ²(regularTreeVertex d, ℂ)` (`d ≥ 1`).
-/
noncomputable def treeAdjOp (d : ℕ) (hd : 1 ≤ d) :
    lp (fun _ : regularTreeVertex d ↦ ℂ) 2 →L[ℂ] lp (fun _ : regularTreeVertex d ↦ ℂ) 2 :=
  schurOp (treeAdjKernel d)
    (fun u v ↦ by classical simp only [treeAdjKernel, (regularTreeGraph d).adj_comm])
    (fun u ↦ by
      classical
      refine summable_of_ne_finset_zero (s := regularTreeNeighbors d u) fun v hv ↦ ?_
      rw [mem_regularTreeNeighbors] at hv
      rw [treeAdjKernel, ite_eq_right_iff.mpr fun h ↦ (hv h).elim, abs_zero])
    ⟨d, by
      classical
      rintro _ ⟨u, rfl⟩
      rw [schurDegree_def, tsum_eq_sum (s := regularTreeNeighbors d u)]
      · have h1 : ∀ v ∈ regularTreeNeighbors d u, |treeAdjKernel d u v| = 1 := fun v hv ↦ by
          rw [mem_regularTreeNeighbors] at hv
          rw [treeAdjKernel, ite_eq_left_iff.mpr fun h ↦ (h hv).elim, abs_one]
        have hsum : ∑ v ∈ regularTreeNeighbors d u, |treeAdjKernel d u v| = d := by
          rw [sum_congr rfl h1, sum_const, card_regularTreeNeighbors d hd u, nsmul_eq_mul,
            mul_one]
        exact hsum.le
      · intro v hv; rw [mem_regularTreeNeighbors] at hv
        rw [treeAdjKernel, ite_eq_right_iff.mpr fun h ↦ (hv h).elim, abs_zero]⟩

@[simp]
theorem treeAdjOp_apply (d : ℕ) (hd : 1 ≤ d)
    (f : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) (x : regularTreeVertex d) :
    treeAdjOp d hd f x = ∑ y ∈ regularTreeNeighbors d x, f y := by
  classical
  have happ : treeAdjOp d hd f x = ∑' y, (treeAdjKernel d x y : ℂ) * f y :=
    schurOp_apply _ _ _ _ f x
  rw [happ, tsum_eq_sum (s := regularTreeNeighbors d x)]
  · exact sum_congr rfl fun y hy ↦ by
      rw [mem_regularTreeNeighbors] at hy
      rw [treeAdjKernel, ite_eq_left_iff.mpr fun h ↦ (h hy).elim, Complex.ofReal_one, one_mul]
  · intro y hy; rw [mem_regularTreeNeighbors] at hy
    rw [treeAdjKernel, ite_eq_right_iff.mpr fun h ↦ (hy h).elim, Complex.ofReal_zero, zero_mul]

/-- Bounded `0`-Laplacian `Δ₀ = d I - A_{T_d}` on `ℓ²(regularTreeVertex d, ℂ)` (`d ≥ 1`). -/
noncomputable def treeLaplacian0Op (d : ℕ) (hd : 1 ≤ d) :
    lp (fun _ : regularTreeVertex d ↦ ℂ) 2 →L[ℂ] lp (fun _ : regularTreeVertex d ↦ ℂ) 2 :=
  (d : ℂ) • ContinuousLinearMap.id ℂ _ - treeAdjOp d hd

/-- Definitional equation for `treeLaplacian0Op`. -/
theorem treeLaplacian0Op_def (d : ℕ) (hd : 1 ≤ d) :
    treeLaplacian0Op d hd = (d : ℂ) • ContinuousLinearMap.id ℂ _ - treeAdjOp d hd := rfl

@[simp]
theorem treeLaplacian0Op_apply (d : ℕ) (hd : 1 ≤ d)
    (f : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) (x : regularTreeVertex d) :
    treeLaplacian0Op d hd f x = (d : ℂ) * f x - ∑ y ∈ regularTreeNeighbors d x, f y := by
  rw [treeLaplacian0Op_def, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, treeAdjOp_apply]

/-- `treeAdjOp d hd` is self-adjoint. -/
theorem isSelfAdjoint_treeAdjOp (d : ℕ) (hd : 1 ≤ d) : IsSelfAdjoint (treeAdjOp d hd) :=
  isSelfAdjoint_schurOp _ _ _ _

/-- `treeLaplacian0Op d hd` is self-adjoint. -/
theorem isSelfAdjoint_treeLaplacian0Op (d : ℕ) (hd : 1 ≤ d) :
    IsSelfAdjoint (treeLaplacian0Op d hd) := by
  have hid : IsSelfAdjoint ((d : ℂ) • (ContinuousLinearMap.id ℂ
      (lp (fun _ : regularTreeVertex d ↦ ℂ) 2))) := by
    rw [isSelfAdjoint_iff, star_smul,
      show ContinuousLinearMap.id ℂ (lp (fun _ : regularTreeVertex d ↦ ℂ) 2) = 1 from rfl,
      star_one, Complex.star_def, Complex.conj_natCast]
  exact hid.sub (isSelfAdjoint_treeAdjOp d hd)

private lemma lp_two_norm_sq_eq_tsum_tree {d : ℕ} (u : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' x : regularTreeVertex d, ‖u x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u

private lemma lp_two_summable_norm_sq_tree {d : ℕ} (u : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) :
    Summable (fun x : regularTreeVertex d ↦ ‖u x‖ ^ 2) := by
  simpa using (lp.memℓp u).summable (p := (2 : ℝ≥0∞)) (by norm_num)

private lemma summable_and_tsum_neighbor_snd_sq {d : ℕ} (hd : 1 ≤ d)
    (u : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) :
    Summable (fun x : regularTreeVertex d ↦ ∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2) ∧
      (∑' x : regularTreeVertex d, ∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2) =
        (d : ℝ) * ‖u‖ ^ 2 := by
  classical
  have hle_s : ∀ s : Finset (regularTreeVertex d),
      ∑ x ∈ s, ∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2 ≤ (d : ℝ) * ‖u‖ ^ 2 := fun s ↦ by
    let t := s.biUnion (regularTreeNeighbors d)
    calc ∑ x ∈ s, ∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2
        = ∑ x ∈ s, ∑ y ∈ t, if y ∈ regularTreeNeighbors d x then ‖u y‖ ^ 2 else 0 :=
          sum_congr rfl fun x hx ↦ by
            rw [← sum_filter]; congr 1; ext y; simp only [mem_filter, t, mem_biUnion]
            exact ⟨fun hy ↦ ⟨⟨x, hx, hy⟩, hy⟩, fun hy ↦ hy.2⟩
      _ = ∑ y ∈ t, ∑ x ∈ s, if y ∈ regularTreeNeighbors d x then ‖u y‖ ^ 2 else 0 := sum_comm
      _ ≤ ∑ y ∈ t, (d : ℝ) * ‖u y‖ ^ 2 := sum_le_sum fun y _ ↦ by
          rw [← sum_filter, sum_const, nsmul_eq_mul]; gcongr
          calc ((s.filter fun x ↦ y ∈ regularTreeNeighbors d x).card)
              ≤ (regularTreeNeighbors d y).card := card_le_card fun x hx ↦ by
                rw [mem_regularTreeNeighbors, adj_comm, ← mem_regularTreeNeighbors]
                exact (mem_filter.mp hx).2
            _ = d := card_regularTreeNeighbors d hd y
      _ = (d : ℝ) * ∑ y ∈ t, ‖u y‖ ^ 2 := (mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * ‖u‖ ^ 2 := by
          gcongr; rw [lp_two_norm_sq_eq_tsum_tree]
          exact (lp_two_summable_norm_sq_tree u).sum_le_tsum t fun _ _ ↦ sq_nonneg _
  have hs := summable_of_sum_le (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hle_s
  have hle := Real.tsum_le_of_sum_le (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hle_s
  have hge_t : ∀ t : Finset (regularTreeVertex d), ∑ y ∈ t, (d : ℝ) * ‖u y‖ ^ 2 ≤
      ∑' x, ∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2 := fun t ↦ by
    let s := t.biUnion (regularTreeNeighbors d)
    calc ∑ y ∈ t, (d : ℝ) * ‖u y‖ ^ 2
        = ∑ y ∈ t, ∑ _x ∈ regularTreeNeighbors d y, ‖u y‖ ^ 2 := sum_congr rfl fun y _ ↦ by
          rw [sum_const, card_regularTreeNeighbors d hd y, nsmul_eq_mul]
      _ = ∑ y ∈ t, ∑ x ∈ s, if x ∈ regularTreeNeighbors d y then ‖u y‖ ^ 2 else 0 :=
          sum_congr rfl fun y hy ↦ by
            rw [← sum_filter]; congr 1; ext x; simp only [mem_filter, s, mem_biUnion]
            exact ⟨fun hx ↦ ⟨⟨y, hy, hx⟩, hx⟩, fun hx ↦ hx.2⟩
      _ = ∑ x ∈ s, ∑ y ∈ t, if y ∈ regularTreeNeighbors d x then ‖u y‖ ^ 2 else 0 := by
          rw [sum_comm]; exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
            simp only [mem_regularTreeNeighbors, adj_comm]
      _ ≤ ∑ x ∈ s, ∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2 := sum_le_sum fun x _ ↦ by
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (fun y hy ↦ (mem_filter.mp hy).2)
            fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑' x, ∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2 :=
          hs.sum_le_tsum s fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨hs, le_antisymm hle (by
    rw [lp_two_norm_sq_eq_tsum_tree, ← tsum_mul_left]
    exact Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hge_t)⟩

/-- The quadratic form of `treeLaplacian0Op d hd` equals
`graphDirichletEnergy (regularTreeGraph d)`. -/
theorem inner_treeLaplacian0Op_eq_graphDirichletEnergy (d : ℕ) (hd : 1 ≤ d)
    (u : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) :
    ⟪u, treeLaplacian0Op d hd u⟫_ℂ = (graphDirichletEnergy (regularTreeGraph d) u : ℂ) := by
  obtain ⟨hs_snd_r, htsum_snd_r⟩ := summable_and_tsum_neighbor_snd_sq hd u
  have hs_dir := (isRegularOfDeg_regularTreeGraph hd).summable_dirichletEnergy u
  have hs_fst : Summable (fun x : regularTreeVertex d ↦ (((d : ℝ) * ‖u x‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.summable ((lp_two_summable_norm_sq_tree u).mul_left (d : ℝ))).congr
      fun _ ↦ Complex.ofRealCLM_apply _
  have hs_snd : Summable (fun x : regularTreeVertex d ↦
      ((∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.summable hs_snd_r).congr fun _ ↦ Complex.ofRealCLM_apply _
  have hs_in1 : Summable fun x ↦ ⟪u x, treeAdjOp d hd u x⟫_ℂ := lp.summable_inner u _
  have hs_in2 : Summable fun x ↦ ⟪treeAdjOp d hd u x, u x⟫_ℂ := lp.summable_inner _ u
  have hnorm_id : ∀ a b : ℂ, ((‖a - b‖ ^ 2 : ℝ) : ℂ) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖b‖ ^ 2 : ℝ) : ℂ) - ⟪a, b⟫_ℂ - ⟪b, a⟫_ℂ := fun a b ↦ by
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj',
      RCLike.inner_apply, RCLike.inner_apply, map_sub, starRingEnd_apply]; ring
  have hpt : ∀ x : regularTreeVertex d,
      (((∑' y : (regularTreeGraph d).neighborSet x, ‖u x - u y‖ ^ 2) / 2 : ℝ) : ℂ) =
        ((((d : ℝ) * ‖u x‖ ^ 2 : ℝ) : ℂ) +
          ((∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2 : ℝ) : ℂ) -
          ⟪u x, treeAdjOp d hd u x⟫_ℂ - ⟪treeAdjOp d hd u x, u x⟫_ℂ) / 2 := fun x ↦ by
    rw [tsum_neighborSet_eq_sum (mem_regularTreeNeighbors d x) (fun y ↦ ‖u x - u y‖ ^ 2),
      Complex.ofReal_div, Complex.ofReal_sum]
    simp only [hnorm_id, sum_sub_distrib, sum_add_distrib, sum_const,
      card_regularTreeNeighbors d hd x, nsmul_eq_mul, treeAdjOp_apply, inner_sum, sum_inner]
    push_cast; ring
  have htsum1 : (∑' x : regularTreeVertex d, (((d : ℝ) * ‖u x‖ ^ 2 : ℝ) : ℂ)) =
      (d : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have heq := (Complex.ofRealCLM.map_tsum ((lp_two_summable_norm_sq_tree u).mul_left (d : ℝ)))
    simp_rw [Complex.ofRealCLM_apply] at heq
    rw [← heq, tsum_mul_left, ← lp_two_norm_sq_eq_tsum_tree, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  have htsum2 : (∑' x : regularTreeVertex d,
      ((∑ y ∈ regularTreeNeighbors d x, ‖u y‖ ^ 2 : ℝ) : ℂ)) =
      (d : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have heq := Complex.ofRealCLM.map_tsum hs_snd_r
    simp_rw [Complex.ofRealCLM_apply] at heq
    rw [← heq, htsum_snd_r, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hsum : (graphDirichletEnergy (regularTreeGraph d) u : ℂ) =
      (((d : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) + (d : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)) -
        ⟪u, treeAdjOp d hd u⟫_ℂ - ⟪treeAdjOp d hd u, u⟫_ℂ) / 2 := by
    rw [graphDirichletEnergy_def, ← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hs_dir]
    simp_rw [Complex.ofRealCLM_apply, hpt, tsum_div_const]
    rw [((hs_fst.add hs_snd).sub hs_in1).tsum_sub hs_in2, (hs_fst.add hs_snd).tsum_sub hs_in1,
      hs_fst.tsum_add hs_snd, htsum1, htsum2, ← lp.inner_eq_tsum, ← lp.inner_eq_tsum]
  have hself : ⟪treeAdjOp d hd u, u⟫_ℂ = ⟪u, treeAdjOp d hd u⟫_ℂ :=
    (isSelfAdjoint_treeAdjOp d hd).isSymmetric u u
  have hinner_id : ⟪u, (d : ℂ) • u⟫_ℂ = (d : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow]
  rw [treeLaplacian0Op_def, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, hinner_id, hsum, hself]; ring

/-- `treeLaplacian0Op d hd` is positive (`0 ≤ treeLaplacian0Op d hd`). -/
theorem nonneg_treeLaplacian0Op (d : ℕ) (hd : 1 ≤ d) : 0 ≤ treeLaplacian0Op d hd := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_treeLaplacian0Op d hd, fun u ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪treeLaplacian0Op d hd u, u⟫_ℂ
  rw [inner_re_symm, inner_treeLaplacian0Op_eq_graphDirichletEnergy d hd u]
  change 0 ≤ (graphDirichletEnergy (regularTreeGraph d) u : ℂ).re
  rw [Complex.ofReal_re, graphDirichletEnergy_def]
  exact tsum_nonneg fun _ ↦ div_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) zero_le_two

/-! ### 4. Kesten norm `2√(d-1)` & Laplacian norm `d + 2√(d-1) < 2d` (`2 ≤ d`) -/

private def rayList (d : ℕ) (hd : 2 ≤ d) : ℕ → List (Fin d)
  | 0 => []
  | m + 1 => ⟨m % 2, Nat.lt_of_lt_of_le (Nat.mod_lt m (by decide)) hd⟩ :: rayList d hd m

private lemma rayList_isChain (d : ℕ) (hd : 2 ≤ d) : ∀ m : ℕ, (rayList d hd m).IsChain (· ≠ ·)
  | 0 => .nil
  | 1 => .singleton _
  | m + 2 => .cons_cons (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
      (rayList_isChain d hd (m + 1))

private def ray (d : ℕ) (hd : 2 ≤ d) (m : ℕ) : regularTreeVertex d :=
  ⟨rayList d hd m, rayList_isChain d hd m⟩

private lemma ray_length (d : ℕ) (hd : 2 ≤ d) : ∀ m : ℕ, (ray d hd m).1.length = m
  | 0 => rfl
  | m + 1 => by
    change (rayList d hd m).length + 1 = m + 1
    rw [show (rayList d hd m).length = (ray d hd m).1.length from rfl, ray_length d hd m]

private lemma ray_succ (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    (ray d hd (m + 1)).1 =
      ⟨m % 2, Nat.lt_of_lt_of_le (Nat.mod_lt m (by decide)) hd⟩ :: (ray d hd m).1 := rfl

private def rayParent (d : ℕ) (hd : 2 ≤ d) (x : regularTreeVertex d) : regularTreeVertex d :=
  if x = ray d hd x.1.length then ray d hd (x.1.length + 1) else regularTreeTail x

private lemma adj_rayParent (d : ℕ) (hd : 2 ≤ d) (x : regularTreeVertex d) :
    (regularTreeGraph d).Adj x (rayParent d hd x) := by
  dsimp [rayParent]; split_ifs with h
  · refine Or.inl ⟨⟨x.1.length % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hd⟩, ?_⟩
    rw [ray_succ, ← h]
  · rcases hx : x.1 with _ | ⟨a, _⟩
    · exact (h (Subtype.ext (by rw [hx]; rfl))).elim
    · exact Or.inr ⟨a, by simp [regularTreeTail, hx]⟩

private lemma rayParent_rayParent_ne (d : ℕ) (hd : 2 ≤ d) (x : regularTreeVertex d) :
    rayParent d hd (rayParent d hd x) ≠ x := by
  intro h; by_cases h1 : x = ray d hd x.1.length
  · have hp : rayParent d hd x = ray d hd (x.1.length + 1) :=
      ite_eq_left_iff.mpr fun h' ↦ (h' h1).elim
    have hp2 : rayParent d hd (ray d hd (x.1.length + 1)) = ray d hd (x.1.length + 2) := by
      dsimp [rayParent]; rw [ray_length]; exact ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim
    rw [hp, hp2] at h; have hlen := congrArg (fun z : regularTreeVertex d ↦ z.1.length) h
    simp only [ray_length] at hlen; omega
  · have hp : rayParent d hd x = regularTreeTail x := ite_eq_right_iff.mpr fun h' ↦ (h1 h').elim
    rw [hp] at h; dsimp only [rayParent] at h; split_ifs at h with h2
    · apply h1; rcases hx : x.1 with _ | ⟨a, tail⟩
      · exact Subtype.ext (by rw [hx]; rfl)
      · have hlen : (a :: tail).length = (regularTreeTail x).1.length + 1 := by
          change (a :: tail).length = x.1.tail.length + 1
          rw [hx, List.length_tail, List.length_cons]; omega
        rw [← h, hlen]
    · have hlen := congrArg (fun z : regularTreeVertex d ↦ z.1.length) h
      rcases hx : x.1 with _ | ⟨_, _⟩
      · exact (h1 (Subtype.ext (by rw [hx]; rfl))).elim
      · simp only [regularTreeTail, hx, List.tail_cons, List.length_cons, List.length_tail] at hlen
        omega

private lemma adj_iff_rayParent (d : ℕ) (hd : 2 ≤ d) (x y : regularTreeVertex d) :
    (regularTreeGraph d).Adj x y ↔ y = rayParent d hd x ∨ x = rayParent d hd y := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun hr ↦ hr ▸ adj_rayParent d hd x)
    fun hr ↦ hr ▸ (adj_rayParent d hd y).symm⟩
  suffices h : ∀ u v : regularTreeVertex d, (∃ a : Fin d, v.1 = a :: u.1) →
      v = rayParent d hd u ∨ u = rayParent d hd v by
    rcases hadj with ha | ha
    · exact h x y ha
    · exact (h y x ha).symm
  intro u v ⟨a, ha⟩
  by_cases hu : u = ray d hd u.1.length
  · by_cases hv : v = ray d hd (u.1.length + 1)
    · left; rw [hv, rayParent, ite_eq_left_iff.mpr fun h' ↦ (h' hu).elim]
    · right
      have hlen : v.1.length = u.1.length + 1 := by rw [ha]; simp
      have hv_ne : v ≠ ray d hd v.1.length := by rw [hlen]; exact hv
      rw [rayParent, ite_eq_right_iff.mpr fun h' ↦ (hv_ne h').elim]
      exact Subtype.ext (by simp [regularTreeTail, ha])
  · right; have hv_ne : v ≠ ray d hd v.1.length := fun hv_eq ↦ hu (Subtype.ext (by
      have hv_len : v.1.length = u.1.length + 1 := by rw [ha]; simp
      rw [hv_len] at hv_eq
      have h1 : (a :: u.1).tail = (ray d hd (u.1.length + 1)).1.tail :=
        congrArg List.tail (ha.symm.trans (congrArg Subtype.val hv_eq))
      simpa [ray, rayList] using h1))
    rw [rayParent, ite_eq_right_iff.mpr fun h' ↦ (hv_ne h').elim]
    exact Subtype.ext (by simp [regularTreeTail, ha])

private def rayChildren (d : ℕ) (hd : 2 ≤ d) (p : regularTreeVertex d) :
    Finset (regularTreeVertex d) :=
  (regularTreeNeighbors d p).erase (rayParent d hd p)

private lemma mem_rayChildren (d : ℕ) (hd : 2 ≤ d) (p x : regularTreeVertex d) :
    x ∈ rayChildren d hd p ↔ rayParent d hd x = p := by
  rw [rayChildren, mem_erase, mem_regularTreeNeighbors, adj_iff_rayParent d hd]
  exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun h1 ↦ (hne h1).elim) Eq.symm,
    fun h ↦ h ▸ ⟨(rayParent_rayParent_ne d hd x).symm, Or.inr rfl⟩⟩

private lemma summable_norm_sq_rayParent {d : ℕ} (hd : 2 ≤ d)
    (u : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) :
    Summable (fun x : regularTreeVertex d ↦ ‖u (rayParent d hd x)‖ ^ 2) ∧
      (∑' x : regularTreeVertex d, ‖u (rayParent d hd x)‖ ^ 2) ≤ ((d : ℝ) - 1) * ‖u‖ ^ 2 := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hfin : ∀ s : Finset (regularTreeVertex d),
      ∑ x ∈ s, ‖u (rayParent d hd x)‖ ^ 2 ≤ ((d : ℝ) - 1) * ‖u‖ ^ 2 := fun s ↦ by
    let t := s.image (rayParent d hd)
    have hdisj : (t : Set (regularTreeVertex d)).PairwiseDisjoint (rayChildren d hd) :=
      fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne (((mem_rayChildren d hd p₁ x).mp hx₁).symm.trans ((mem_rayChildren d hd p₂ x).mp hx₂))
    calc ∑ x ∈ s, ‖u (rayParent d hd x)‖ ^ 2
        ≤ ∑ x ∈ t.biUnion (rayChildren d hd), ‖u (rayParent d hd x)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (fun x hx ↦ mem_biUnion.mpr
            ⟨_, mem_image_of_mem _ hx, (mem_rayChildren d hd _ x).mpr rfl⟩)
            fun _ _ _ ↦ sq_nonneg _
      _ = ∑ p ∈ t, ∑ x ∈ rayChildren d hd p, ‖u (rayParent d hd x)‖ ^ 2 :=
          Finset.sum_biUnion hdisj
      _ = ((d : ℝ) - 1) * ∑ p ∈ t, ‖u p‖ ^ 2 := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun p _ ↦ ?_
          rw [sum_congr rfl fun x hx ↦ by rw [(mem_rayChildren d hd p x).mp hx], sum_const,
            rayChildren, card_erase_of_mem ((mem_regularTreeNeighbors d p _).mpr
              (adj_rayParent d hd p)), card_regularTreeNeighbors d (by omega) p, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      _ ≤ ((d : ℝ) - 1) * ‖u‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hd1
          rw [lp_two_norm_sq_eq_tsum_tree]
          exact (lp_two_summable_norm_sq_tree u).sum_le_tsum t fun _ _ ↦ sq_nonneg _
  exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩

private lemma summable_inner_rayParent {d : ℕ} (hd : 2 ≤ d)
    (u v : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) :
    Summable (fun x : regularTreeVertex d ↦ ⟪u (rayParent d hd x), v x⟫_ℂ) ∧
      ‖∑' x : regularTreeVertex d, ⟪u (rayParent d hd x), v x⟫_ℂ‖ ≤
        Real.sqrt ((d : ℝ) - 1) * ‖u‖ * ‖v‖ := by
  obtain ⟨hsum_u, hle_u⟩ := summable_norm_sq_rayParent hd u
  have hsum_v := lp_two_summable_norm_sq_tree v
  set B := Real.sqrt (∑' x, ‖u (rayParent d hd x)‖ ^ 2) * Real.sqrt (∑' x, ‖v x‖ ^ 2)
  have hfin : ∀ s : Finset (regularTreeVertex d), ∑ x ∈ s, ‖u (rayParent d hd x)‖ * ‖v x‖ ≤ B :=
    fun s ↦ by
      dsimp [B]
      rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans
        (mul_le_mul (hsum_u.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (hsum_v.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
          (tsum_nonneg fun _ ↦ sq_nonneg _)))
  have hsum_prod := summable_of_sum_le (fun _ ↦ by positivity) hfin
  have hcs := Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin
  have hnorm_sum : Summable (fun x ↦ ‖⟪u (rayParent d hd x), v x⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_inner_le_norm _ _) hsum_prod
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨Summable.of_norm hnorm_sum, ?_⟩
  calc ‖∑' x, ⟪u (rayParent d hd x), v x⟫_ℂ‖
      ≤ ∑' x, ‖⟪u (rayParent d hd x), v x⟫_ℂ‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' x, ‖u (rayParent d hd x)‖ * ‖v x‖ :=
        hnorm_sum.tsum_le_tsum (fun _ ↦ norm_inner_le_norm _ _) hsum_prod
    _ ≤ B := hcs
    _ ≤ Real.sqrt (((d : ℝ) - 1) * ‖u‖ ^ 2) * Real.sqrt (‖v‖ ^ 2) := by
        dsimp [B]; rw [← lp_two_norm_sq_eq_tsum_tree v]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_u) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((d : ℝ) - 1) * ‖u‖ * ‖v‖ := by
        rw [Real.sqrt_mul hd1, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
          mul_assoc]

/-- Bilinear Cauchy–Schwarz bound for `treeAdjOp`:
`‖⟪treeAdjOp d _ u, v⟫_ℂ‖ ≤ (2 * √(d - 1)) * ‖u‖ * ‖v‖` for `d ≥ 2`. -/
theorem inner_treeAdjOp_norm_le {d : ℕ} (hd : 2 ≤ d)
    (u v : lp (fun _ : regularTreeVertex d ↦ ℂ) 2) :
    ‖⟪treeAdjOp d (by omega) u, v⟫_ℂ‖ ≤ (2 * Real.sqrt (d - 1)) * ‖u‖ * ‖v‖ := by
  set A := treeAdjOp d (by omega)
  obtain ⟨hs1, hbd1⟩ := summable_inner_rayParent hd u v
  obtain ⟨hs2, hbd2⟩ := summable_inner_rayParent hd v u
  have hsplit : ∀ x : regularTreeVertex d, ⟪A u x, v x⟫_ℂ =
      ⟪u (rayParent d hd x), v x⟫_ℂ + ∑ y ∈ rayChildren d hd x, ⟪u y, v x⟫_ℂ := fun x ↦ by
    have hins : regularTreeNeighbors d x = insert (rayParent d hd x) (rayChildren d hd x) :=
      (insert_erase ((mem_regularTreeNeighbors d x _).mpr (adj_rayParent d hd x))).symm
    have hnot : rayParent d hd x ∉ rayChildren d hd x := by
      rw [rayChildren]; exact notMem_erase _ _
    rw [show A u x = ∑ y ∈ regularTreeNeighbors d x, u y from treeAdjOp_apply d _ u x, hins,
      sum_insert hnot, inner_add_left, sum_inner]
  have hs0 : Summable (fun x : regularTreeVertex d ↦ ⟪A u x, v x⟫_ℂ) :=
    lp.summable_inner (A u) v
  have hch_sum : Summable (fun x ↦ ∑ y ∈ rayChildren d hd x, ⟪u y, v x⟫_ℂ) :=
    (hs0.sub hs1).congr fun x ↦ by change ⟪A u x, v x⟫_ℂ - _ = _; rw [hsplit x]; ring
  have hs_conj : Summable (fun y : regularTreeVertex d ↦ ⟪u y, v (rayParent d hd y)⟫_ℂ) :=
    (Complex.conjCLE.summable.mpr hs2).congr fun y ↦ inner_conj_symm _ _
  have hswap : (∑' x, ∑ y ∈ rayChildren d hd x, ⟪u y, v x⟫_ℂ) =
      ∑' y, ⟪u y, v (rayParent d hd y)⟫_ℂ := by
    let g := rayParent d hd
    have hsig : Summable (fun s : (Σ p : regularTreeVertex d, g ⁻¹' {p}) ↦ ⟪u s.2, v s.1⟫_ℂ) :=
      ((Equiv.sigmaFiberEquiv g).summable_iff.mpr hs_conj).congr fun s ↦ by
        change ⟪u s.2.1, v (g s.2.1)⟫_ℂ = _; rw [s.2.2]
    have hinner : ∀ p : regularTreeVertex d,
        (∑' y : g ⁻¹' {p}, ⟪u y, v p⟫_ℂ) = ∑ y ∈ rayChildren d hd p, ⟪u y, v p⟫_ℂ := fun p ↦ by
      have hset : (rayChildren d hd p : Set (regularTreeVertex d)) = g ⁻¹' {p} := by
        ext y; simp only [Finset.mem_coe, Set.mem_preimage, Set.mem_singleton_iff, mem_rayChildren]
        rfl
      rw [← (Set.equivOfEq hset).tsum_eq (fun y : g ⁻¹' {p} ↦ ⟪u y, v p⟫_ℂ)]
      exact Finset.tsum_subtype (rayChildren d hd p) fun y ↦ ⟪u y, v p⟫_ℂ
    calc (∑' p, ∑ y ∈ rayChildren d hd p, ⟪u y, v p⟫_ℂ)
        = ∑' p, ∑' y : g ⁻¹' {p}, ⟪u y, v p⟫_ℂ := tsum_congr fun p ↦ (hinner p).symm
      _ = ∑' s : (Σ p : regularTreeVertex d, g ⁻¹' {p}), ⟪u s.2, v s.1⟫_ℂ :=
          (hsig.tsum_sigma' fun p ↦ hsig.sigma_factor p).symm
      _ = ∑' s : (Σ p : regularTreeVertex d, g ⁻¹' {p}),
            ⟪u ((Equiv.sigmaFiberEquiv g) s), v (g ((Equiv.sigmaFiberEquiv g) s))⟫_ℂ :=
          tsum_congr fun s ↦ by change ⟪u s.2.1, v s.1⟫_ℂ = ⟪u s.2.1, v (g s.2.1)⟫_ℂ; rw [s.2.2]
      _ = ∑' y : regularTreeVertex d, ⟪u y, v (g y)⟫_ℂ :=
          (Equiv.sigmaFiberEquiv g).tsum_eq fun y ↦ ⟪u y, v (g y)⟫_ℂ
  have htsum_eq : ⟪A u, v⟫_ℂ =
      (∑' x, ⟪u (rayParent d hd x), v x⟫_ℂ) + (∑' y, ⟪u y, v (rayParent d hd y)⟫_ℂ) := by
    rw [lp.inner_eq_tsum]; simp_rw [hsplit]; rw [hs1.tsum_add hch_sum, hswap]
  have hbd2' : ‖∑' y, ⟪u y, v (rayParent d hd y)⟫_ℂ‖ ≤ Real.sqrt ((d : ℝ) - 1) * ‖u‖ * ‖v‖ := by
    have heq : (∑' y, ⟪u y, v (rayParent d hd y)⟫_ℂ) =
        starRingEnd ℂ (∑' y, ⟪v (rayParent d hd y), u y⟫_ℂ) := by
      rw [Complex.conj_tsum]; exact tsum_congr fun y ↦ (inner_conj_symm _ _).symm
    rw [heq, Complex.norm_conj]; exact hbd2.trans_eq (by ring)
  rw [htsum_eq]; exact (norm_add_le _ _).trans ((add_le_add hbd1 hbd2').trans_eq (by ring))

/-- Kesten upper bound `‖treeAdjOp d _‖ ≤ 2√(d-1)` for `d ≥ 2`. -/
theorem opNorm_treeAdjOp_le {d : ℕ} (hd : 2 ≤ d) :
    ‖treeAdjOp d (by omega)‖ ≤ 2 * Real.sqrt (d - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  by_cases hAu : treeAdjOp d (by omega) u = 0
  · rw [hAu, norm_zero]; positivity
  · have hpos : 0 < ‖treeAdjOp d (by omega) u‖ := norm_pos_iff.mpr hAu
    have h1 := inner_treeAdjOp_norm_le hd u (treeAdjOp d (by omega) u)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h1
    nlinarith

/-- For `d ≥ 2`, the real spectrum of `treeAdjOp` lies in `[-2√(d-1), 2√(d-1)]`. -/
theorem spectrum_real_treeAdjOp_subset {d : ℕ} (hd : 2 ≤ d) :
    spectrum ℝ (treeAdjOp d (by omega)) ⊆
      Set.Icc (-(2 * Real.sqrt (d - 1))) (2 * Real.sqrt (d - 1)) := by
  have hsa := isSelfAdjoint_treeAdjOp d (by omega)
  rw [← ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hsa,
    ← hsa.opNorm_le_iff_smul_one_bounds (by positivity)]
  exact opNorm_treeAdjOp_le hd

/-! ### 4b. Radial spherical cutoff vectors and exact spectral endpoints `±2√(d-1)` -/

/-- Sphere `{u : regularTreeVertex d | u.1.length = k}` as a `Finset`. -/
def regularTreeSphere (d : ℕ) : ℕ → Finset (regularTreeVertex d)
  | 0 => {regularTreeRoot d}
  | k + 1 => (regularTreeSphere d k).biUnion (regularTreeChildren d)

/-- Ball `{u : regularTreeVertex d | u.1.length ≤ N}` as a `Finset`. -/
def regularTreeBall (d N : ℕ) : Finset (regularTreeVertex d) :=
  (Finset.range (N + 1)).biUnion (regularTreeSphere d)

private lemma mem_regularTreeSphere (d : ℕ) : ∀ (k : ℕ) (u : regularTreeVertex d),
    u ∈ regularTreeSphere d k ↔ u.1.length = k
  | 0, u => by
    rw [regularTreeSphere, mem_singleton]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Subtype.ext (List.length_eq_zero_iff.mp h)⟩
  | k + 1, u => by
    simp only [regularTreeSphere, mem_biUnion, mem_regularTreeSphere d k, mem_regularTreeChildren]
    refine ⟨fun ⟨v, hv, a, ha⟩ ↦ by rw [ha]; simp [hv], fun hlen ↦ ?_⟩
    rcases hu : u.1 with _ | ⟨a, tail⟩
    · simp [hu] at hlen
    · refine ⟨(⟨tail, regularTreeVertex_isChain_tail ⟨a :: tail, hu ▸ u.2⟩⟩ :
        regularTreeVertex d), by rw [hu] at hlen; exact Nat.succ.inj hlen, a, rfl⟩

private lemma mem_regularTreeBall (d N : ℕ) (u : regularTreeVertex d) :
    u ∈ regularTreeBall d N ↔ u.1.length ≤ N := by
  simp only [regularTreeBall, mem_biUnion, mem_range, mem_regularTreeSphere]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hk,
    fun hle ↦ ⟨u.1.length, Nat.lt_succ_of_le hle, rfl⟩⟩

private lemma card_regularTreeSphere (d : ℕ) (hd : 1 ≤ d) : ∀ k : ℕ, 1 ≤ k →
    (regularTreeSphere d k).card = d * (d - 1) ^ (k - 1)
  | 0, hk => by omega
  | 1, _ => by
    rw [regularTreeSphere, regularTreeSphere, Finset.singleton_biUnion,
      card_regularTreeChildren hd]; simp [regularTreeRoot]
  | k + 2, _ => by
    rw [regularTreeSphere]
    have hdisj : ((regularTreeSphere d (k + 1) : Set (regularTreeVertex d))).PairwiseDisjoint
        (regularTreeChildren d) := fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      rcases (mem_regularTreeChildren d u₁ y).mp hy₁ with ⟨_, h₁⟩
      rcases (mem_regularTreeChildren d u₂ y).mp hy₂ with ⟨_, h₂⟩
      exact hne (Subtype.ext (List.cons.inj (h₁.symm.trans h₂)).2)
    have heach : ∀ u ∈ regularTreeSphere d (k + 1), (regularTreeChildren d u).card = d - 1 := by
      intro u hu; have hlen := (mem_regularTreeSphere d (k + 1) u).mp hu
      have hne : u.1 ≠ [] := fun h ↦ by simp [h] at hlen
      rw [card_regularTreeChildren hd u, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    rw [Finset.card_biUnion hdisj, sum_congr rfl heach, sum_const, smul_eq_mul,
      card_regularTreeSphere d hd (k + 1) (Nat.succ_pos k),
      show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, pow_succ]
    ring

private noncomputable def radialCoeff (d N k : ℕ) : ℝ :=
  if k ≤ N then (Real.sqrt (d - 1))⁻¹ ^ k else 0

/-- Radial spherical cutoff vector `v_N(u) = (√(d-1))^{-|u|}` for `|u| ≤ N` and `0` otherwise. -/
noncomputable def treeRadialVec (d N : ℕ) : lp (fun _ : regularTreeVertex d ↦ ℂ) 2 :=
  ⟨fun u ↦ if u.1.length ≤ N then (((Real.sqrt (d - 1))⁻¹ ^ u.1.length : ℝ) : ℂ) else 0, by
    refine (memℓp_zero ((regularTreeBall d N).finite_toSet.subset fun u hu ↦ ?_)).of_exponent_ge
      zero_le_two
    rw [mem_coe, mem_regularTreeBall]
    by_contra hlt; exact hu (ite_eq_right_iff.mpr fun hle ↦ (hlt hle).elim)⟩

@[simp]
theorem treeRadialVec_apply (d N : ℕ) (u : regularTreeVertex d) :
    treeRadialVec d N u =
      if u.1.length ≤ N then (((Real.sqrt (d - 1))⁻¹ ^ u.1.length : ℝ) : ℂ) else 0 := rfl

private lemma treeRadialVec_eq_radialCoeff (d N : ℕ) (u : regularTreeVertex d) :
    treeRadialVec d N u = (radialCoeff d N u.1.length : ℂ) := by
  rw [treeRadialVec_apply, radialCoeff]; split_ifs <;> simp

private lemma treeRadialVec_norm_sq_ge {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    (N : ℝ) + 1 ≤ ‖treeRadialVec d N‖ ^ 2 := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hr_sq : Real.sqrt (d - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1_pos.le
  rw [lp_two_norm_sq_eq_tsum_tree, tsum_eq_sum (s := regularTreeBall d N)
    (fun u hu ↦ by rw [mem_regularTreeBall] at hu; simp [treeRadialVec_apply, hu]),
    regularTreeBall, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr
      fun u h1 h2 ↦ by rw [mem_regularTreeSphere] at h1 h2; exact hne (h1.symm.trans h2))]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (1 : ℝ) ≤ ∑ u ∈ regularTreeSphere d k, ‖treeRadialVec d N u‖ ^ 2 := fun k hk ↦ by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [regularTreeSphere, sum_singleton, treeRadialVec_apply]; simp [regularTreeRoot]
    · have hval : ∀ u ∈ regularTreeSphere d k,
          ‖treeRadialVec d N u‖ ^ 2 = (((d : ℝ) - 1)⁻¹) ^ k := fun u hu ↦ by
        have hlen := (mem_regularTreeSphere d k u).mp hu
        rw [treeRadialVec_apply, ite_eq_left_iff.mpr (fun h ↦ (h (hlen ▸ hkN)).elim),
          Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm, pow_mul,
          inv_pow, hr_sq, hlen]
      rw [sum_congr rfl hval, sum_const, card_regularTreeSphere d (by omega) k hk_pos, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      simp only [Nat.succ_sub_one, pow_succ']
      rw [mul_assoc, ← mul_assoc _ (((d : ℝ) - 1)⁻¹), mul_comm (((d : ℝ) - 1) ^ m), mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hd1_pos.ne', one_pow, mul_one, ← div_eq_mul_inv]
      exact (one_le_div hd1_pos).mpr (by linarith)
  exact (sum_le_sum hterm).trans_eq' (by simp)

private lemma treeRadialVec_ne_zero {d : ℕ} (hd : 2 ≤ d) (N : ℕ) : treeRadialVec d N ≠ 0 :=
  fun h0 ↦ by
    have h := treeRadialVec_norm_sq_ge hd N; rw [h0, norm_zero, sq, zero_mul] at h; linarith

private lemma treeAdjOp_treeRadialVec_pos_len {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    {u : regularTreeVertex d} (hpos : 1 ≤ u.1.length) :
    treeAdjOp d (by omega) (treeRadialVec d N) u =
      ((radialCoeff d N (u.1.length - 1) +
        ((d : ℝ) - 1) * radialCoeff d N (u.1.length + 1) : ℝ) : ℂ) := by
  rcases hu : u.1 with _ | ⟨a₀, tail⟩
  · simp [hu] at hpos
  · let parent : regularTreeVertex d :=
      ⟨tail, regularTreeVertex_isChain_tail ⟨a₀ :: tail, hu ▸ u.2⟩⟩
    have hpar_mem : parent ∈ regularTreeNeighbors d u :=
      (mem_regularTreeNeighbors d u parent).mpr (Or.inr ⟨a₀, hu⟩)
    have hch_len : ∀ y ∈ (regularTreeNeighbors d u).erase parent,
        y.1.length = u.1.length + 1 := fun y hy ↦ by
      rcases mem_erase.mp hy with ⟨hy_ne, hy_nb⟩
      rcases (mem_regularTreeNeighbors d u y).mp hy_nb with ⟨_, ha⟩ | ⟨_, ha⟩
      · rw [ha]; simp
      · exact (hy_ne (Subtype.ext (List.cons.inj (hu.symm.trans ha)).2.symm)).elim
    rw [treeAdjOp_apply, ← insert_erase hpar_mem, sum_insert (notMem_erase _ _),
      treeRadialVec_eq_radialCoeff, show parent.1.length = u.1.length - 1 by simp [parent, hu],
      sum_congr rfl fun y hy ↦ by rw [treeRadialVec_eq_radialCoeff, hch_len y hy], sum_const,
      card_erase_of_mem hpar_mem, card_regularTreeNeighbors d (by omega) u, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hu]; push_cast; rfl

private lemma treeRadial_res_bound {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ‖(treeAdjOp d (by omega) - (2 * Real.sqrt (d - 1) : ℂ) • 1) (treeRadialVec d N)‖ ^ 2 ≤
      ((d : ℝ) + 2 * Real.sqrt (d - 1)) ^ 2 + 2 * (d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set r : ℝ := Real.sqrt (d - 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd1_pos
  have hr_ge1 : 1 ≤ r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hr_sq : r ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1_pos.le
  set A := treeAdjOp d (by omega)
  set w := (A - (2 * r : ℂ) • 1) (treeRadialVec d N)
  have hw_pos : ∀ {u : regularTreeVertex d}, 1 ≤ u.1.length →
      ‖w u‖ = |radialCoeff d N (u.1.length - 1) + ((d : ℝ) - 1) * radialCoeff d N (u.1.length + 1)
        - 2 * r * radialCoeff d N u.1.length| := fun {u} hpos ↦ by
    change ‖A (treeRadialVec d N) u - (2 * (r : ℂ)) * treeRadialVec d N u‖ = _
    rw [show A = treeAdjOp d (by omega) from rfl, treeAdjOp_treeRadialVec_pos_len hd N hpos,
      treeRadialVec_eq_radialCoeff, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hzero : ∀ u : regularTreeVertex d, u ∉ regularTreeBall d (N + 1) → w u = 0 := fun u hu ↦ by
    rw [mem_regularTreeBall] at hu; have hgt : N + 1 < u.1.length := Nat.lt_of_not_le hu
    exact norm_eq_zero.mp (by
      rw [hw_pos (by omega), radialCoeff, radialCoeff, radialCoeff]
      simp [show ¬ u.1.length - 1 ≤ N by omega, show ¬ u.1.length + 1 ≤ N by omega,
        show ¬ u.1.length ≤ N by omega])
  have hroot : ‖w (regularTreeRoot d)‖ ^ 2 ≤ ((d : ℝ) + 2 * r) ^ 2 := by
    have hnb : ∀ y ∈ regularTreeNeighbors d (regularTreeRoot d), ‖treeRadialVec d N y‖ ≤ 1 := by
      intro y _; rw [treeRadialVec_eq_radialCoeff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by rw [radialCoeff]; split_ifs <;> positivity), radialCoeff]
      split_ifs
      · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr_ge1)
      · exact zero_le_one
    have hval : ‖w (regularTreeRoot d)‖ ≤ d + 2 * r := by
      change ‖A (treeRadialVec d N) (regularTreeRoot d) -
          (2 * (r : ℂ)) * treeRadialVec d N (regularTreeRoot d)‖ ≤ d + 2 * r
      rw [show A = treeAdjOp d (by omega) from rfl, treeAdjOp_apply]
      calc ‖(∑ y ∈ regularTreeNeighbors d (regularTreeRoot d), treeRadialVec d N y) -
              (2 * (r : ℂ)) * treeRadialVec d N (regularTreeRoot d)‖
          ≤ ‖∑ y ∈ regularTreeNeighbors d (regularTreeRoot d), treeRadialVec d N y‖ +
              ‖(2 * (r : ℂ)) * treeRadialVec d N (regularTreeRoot d)‖ := norm_sub_le _ _
        _ ≤ (∑ _y ∈ regularTreeNeighbors d (regularTreeRoot d), (1 : ℝ)) + 2 * r := by
            gcongr
            · exact (norm_sum_le _ _).trans (sum_le_sum fun y hy ↦ hnb y hy)
            · rw [norm_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), treeRadialVec_eq_radialCoeff, radialCoeff,
                show (regularTreeRoot d).1.length = 0 from rfl,
                ite_eq_left_iff.mpr (fun h ↦ (h (Nat.zero_le N)).elim), pow_zero,
                Complex.ofReal_one, norm_one, mul_one]
        _ = d + 2 * r := by
            rw [sum_const, card_regularTreeNeighbors d (by omega), nsmul_eq_mul, mul_one]
    rw [← sq_abs ((d : ℝ) + 2 * r), abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hval 2
  have hpos_sphere : ∀ k : ℕ, ∑ u ∈ regularTreeSphere d (k + 1), ‖w u‖ ^ 2 ≤
      (if k + 1 = N then (d : ℝ) else 0) + (if k = N then (d : ℝ) else 0) := fun k ↦ by
    have hcard := card_regularTreeSphere d (by omega) (k + 1) (Nat.succ_pos k)
    have hpow_pred : r⁻¹ ^ k = r * r⁻¹ ^ (k + 1) := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    have hinv_cancel : ∀ j : ℕ, ((d : ℝ) - 1) ^ j * (r⁻¹ ^ j) ^ 2 = 1 := fun j ↦ by
      rw [← pow_mul, mul_comm j 2, pow_mul, inv_pow, hr_sq, ← mul_pow,
        mul_inv_cancel₀ hd1_pos.ne', one_pow]
    rcases lt_trichotomy (k + 1) N with hlt | heq | hgt
    · have hw0 : ∀ u ∈ regularTreeSphere d (k + 1), ‖w u‖ ^ 2 = 0 := fun u hu ↦ by
        have hlen := (mem_regularTreeSphere d (k + 1) u).mp hu
        rw [hw_pos (by omega), radialCoeff, radialCoeff, radialCoeff, hlen, Nat.add_sub_cancel,
          ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), hpow_pred, pow_succ' r⁻¹ (k + 1)]
        have hcancel : ((d : ℝ) - 1) * r⁻¹ = r := by rw [← hr_sq]; field_simp [hr_pos.ne']
        have hlin : r * r⁻¹ ^ (k + 1) + ((d : ℝ) - 1) * (r⁻¹ * r⁻¹ ^ (k + 1)) -
            2 * r * r⁻¹ ^ (k + 1) = 0 := by
          calc r * r⁻¹ ^ (k + 1) + ((d : ℝ) - 1) * (r⁻¹ * r⁻¹ ^ (k + 1)) -
                2 * r * r⁻¹ ^ (k + 1)
              = r * r⁻¹ ^ (k + 1) + (((d : ℝ) - 1) * r⁻¹) * r⁻¹ ^ (k + 1) -
                  2 * r * r⁻¹ ^ (k + 1) := by ring
            _ = 0 := by rw [hcancel]; ring
        rw [hlin, abs_zero, sq, zero_mul]
      rw [sum_eq_zero hw0]; positivity
    · have hpt : ∀ u ∈ regularTreeSphere d (k + 1),
          ‖w u‖ ^ 2 = ((d : ℝ) - 1) * (r⁻¹ ^ (k + 1)) ^ 2 := fun u hu ↦ by
        have hlen := (mem_regularTreeSphere d (k + 1) u).mp hu
        rw [hw_pos (by omega), radialCoeff, radialCoeff, radialCoeff, hlen, Nat.add_sub_cancel,
          ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
          ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), hpow_pred, mul_zero, add_zero,
          show r * r⁻¹ ^ (k + 1) - 2 * r * r⁻¹ ^ (k + 1) = -(r * r⁻¹ ^ (k + 1)) by ring,
          abs_neg, abs_of_nonneg (by positivity), mul_pow, hr_sq]
      have hsum : ∑ u ∈ regularTreeSphere d (k + 1), ‖w u‖ ^ 2 = (d : ℝ) := by
        rw [sum_congr rfl hpt, sum_const, hcard, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        calc ((d : ℝ) * ((d : ℝ) - 1) ^ k) * (((d : ℝ) - 1) * (r⁻¹ ^ (k + 1)) ^ 2)
            = (d : ℝ) * (((d : ℝ) - 1) ^ (k + 1) * (r⁻¹ ^ (k + 1)) ^ 2) := by
              rw [pow_succ]; ring
          _ = (d : ℝ) := by rw [hinv_cancel (k + 1), mul_one]
      rw [hsum, ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    · by_cases hkN : k = N
      · have hpt : ∀ u ∈ regularTreeSphere d (k + 1), ‖w u‖ ^ 2 = (r⁻¹ ^ N) ^ 2 := fun u hu ↦ by
          have hlen := (mem_regularTreeSphere d (k + 1) u).mp hu
          rw [hw_pos (by omega), radialCoeff, radialCoeff, radialCoeff, hlen, Nat.add_sub_cancel,
            hkN, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
            ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
            mul_zero, add_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
        have hsum : ∑ u ∈ regularTreeSphere d (k + 1), ‖w u‖ ^ 2 = (d : ℝ) := by
          rw [sum_congr rfl hpt, sum_const, hcard, nsmul_eq_mul, Nat.add_sub_cancel, hkN,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
            mul_assoc, hinv_cancel N, mul_one]
        rw [hsum, ite_eq_left_iff.mpr (fun h ↦ (h hkN).elim)]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
      · have hw0 : ∀ u ∈ regularTreeSphere d (k + 1), ‖w u‖ ^ 2 = 0 := fun u hu ↦ by
          have hlen := (mem_regularTreeSphere d (k + 1) u).mp hu
          rw [hw_pos (by omega), radialCoeff, radialCoeff, radialCoeff, hlen, Nat.add_sub_cancel,
            ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
          norm_num
        rw [sum_eq_zero hw0]; positivity
  rw [lp_two_norm_sq_eq_tsum_tree,
    tsum_eq_sum (s := regularTreeBall d (N + 1)) (fun u hu ↦ by
      rw [hzero u hu, norm_zero, sq, zero_mul]),
    regularTreeBall, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr
      fun u h1 h2 ↦ by rw [mem_regularTreeSphere] at h1 h2; exact hne (h1.symm.trans h2)),
    Finset.sum_range_succ', regularTreeSphere, sum_singleton]
  calc (∑ k ∈ Finset.range (N + 1), ∑ u ∈ regularTreeSphere d (k + 1), ‖w u‖ ^ 2) +
        ‖w (regularTreeRoot d)‖ ^ 2
      ≤ (∑ k ∈ Finset.range (N + 1),
          ((if k + 1 = N then (d : ℝ) else 0) + (if k = N then (d : ℝ) else 0))) +
          ((d : ℝ) + 2 * r) ^ 2 := add_le_add (sum_le_sum fun k _ ↦ hpos_sphere k) hroot
    _ ≤ (d + d) + ((d : ℝ) + 2 * r) ^ 2 := by
        gcongr; rw [sum_add_distrib]
        refine add_le_add ?_ (by
          rw [Finset.sum_ite_eq']; split_ifs <;> first | exact le_rfl | positivity)
        cases N with
        | zero => simp
        | succ m =>
          have h1 : ∀ k ∈ Finset.range (m + 2),
              (if k + 1 = m + 1 then (d : ℝ) else 0) = if k = m then (d : ℝ) else 0 :=
            fun k _ ↦ by simp only [Nat.succ.injEq]
          rw [sum_congr rfl h1, Finset.sum_ite_eq']
          split_ifs <;> first | exact le_rfl | positivity
    _ = ((d : ℝ) + 2 * r) ^ 2 + 2 * (d : ℝ) := by ring

private lemma mem_spectrum_of_weyl_seq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (l : ℝ)
    (hseq : ∀ ε : ℝ, 0 < ε → ∃ v : H, v ≠ 0 ∧ ‖(T - (l : ℂ) • 1) v‖ < ε * ‖v‖) :
    (l : ℂ) ∈ spectrum ℂ T := by
  rw [← (spectrum.isClosed T).closure_eq, Metric.mem_closure_iff]
  intro ε hε; obtain ⟨v, hv, hbound⟩ := hseq ε hε
  obtain ⟨μ, hμ_spec, hμ_dist⟩ := hT.exists_real_mem_spectrum_dist_lt hv hbound
  refine ⟨(μ : ℂ), hμ_spec, ?_⟩
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hμ_dist

private lemma treeRadial_approx_eigen {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ‖(treeAdjOp d (by omega) - ((2 * Real.sqrt (d - 1) : ℝ) : ℂ) • 1)
      (treeRadialVec d N)‖ < ε * ‖treeRadialVec d N‖ := by
  set C : ℝ := ((d : ℝ) + 2 * Real.sqrt (d - 1)) ^ 2 + 2 * (d : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε ^ 2); refine ⟨N, ?_⟩
  have hN_gt : C < ε ^ 2 * ((N : ℝ) + 1) := by
    have h2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN; nlinarith [sq_pos_of_pos hε]
  have hsq : ‖(treeAdjOp d (by omega) - ((2 * Real.sqrt (d - 1) : ℝ) : ℂ) • 1)
      (treeRadialVec d N)‖ ^ 2 < (ε * ‖treeRadialVec d N‖) ^ 2 := by
    calc ‖(treeAdjOp d (by omega) - ((2 * Real.sqrt (d - 1) : ℝ) : ℂ) • 1)
            (treeRadialVec d N)‖ ^ 2
        ≤ C := by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
            treeRadial_res_bound hd N
      _ < ε ^ 2 * ((N : ℝ) + 1) := hN_gt
      _ ≤ ε ^ 2 * ‖treeRadialVec d N‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (treeRadialVec_norm_sq_ge hd N) (sq_nonneg _)
      _ = (ε * ‖treeRadialVec d N‖) ^ 2 := by ring
  exact (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg _))).mp hsq

/-- Spectral membership `2√(d-1) ∈ spectrum ℂ (treeAdjOp d _)` for `d ≥ 2`. -/
theorem two_sqrt_mem_spectrum_treeAdjOp {d : ℕ} (hd : 2 ≤ d) :
    ((2 * Real.sqrt (d - 1) : ℝ) : ℂ) ∈ spectrum ℂ (treeAdjOp d (by omega)) := by
  refine mem_spectrum_of_weyl_seq (isSelfAdjoint_treeAdjOp d (by omega)) _ fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := treeRadial_approx_eigen hd hε
  exact ⟨treeRadialVec d N, treeRadialVec_ne_zero hd N, hN⟩

/-- Alternating radial spherical cutoff vector `(-1)^{|u|} * treeRadialVec d N u`. -/
noncomputable def treeAltRadialVec (d N : ℕ) : lp (fun _ : regularTreeVertex d ↦ ℂ) 2 :=
  ⟨fun u ↦ (-1 : ℂ) ^ u.1.length * treeRadialVec d N u, by
    refine (memℓp_zero ((regularTreeBall d N).finite_toSet.subset fun u hu ↦ ?_)).of_exponent_ge
      zero_le_two
    rw [mem_coe, mem_regularTreeBall]; by_contra hlt
    exact hu (by
      rw [treeRadialVec_apply, ite_eq_right_iff.mpr fun hle ↦ (hlt hle).elim, mul_zero])⟩

@[simp]
theorem treeAltRadialVec_apply (d N : ℕ) (u : regularTreeVertex d) :
    treeAltRadialVec d N u = (-1 : ℂ) ^ u.1.length * treeRadialVec d N u := rfl

/-- Spectral membership `-2√(d-1) ∈ spectrum ℂ (treeAdjOp d _)` for `d ≥ 2`. -/
theorem neg_two_sqrt_mem_spectrum_treeAdjOp {d : ℕ} (hd : 2 ≤ d) :
    ((-(2 * Real.sqrt (d - 1)) : ℝ) : ℂ) ∈ spectrum ℂ (treeAdjOp d (by omega)) := by
  refine mem_spectrum_of_weyl_seq (isSelfAdjoint_treeAdjOp d (by omega)) _ fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := treeRadial_approx_eigen hd hε
  have halt : ∀ u : regularTreeVertex d,
      ((treeAdjOp d (by omega) - ((-(2 * Real.sqrt (d - 1)) : ℝ) : ℂ) • 1)
        (treeAltRadialVec d N)) u = -((-1 : ℂ) ^ u.1.length) *
          ((treeAdjOp d (by omega) - ((2 * Real.sqrt (d - 1) : ℝ) : ℂ) • 1)
            (treeRadialVec d N)) u := fun u ↦ by
    have hnb : ∀ y ∈ regularTreeNeighbors d u,
        treeAltRadialVec d N y = -((-1 : ℂ) ^ u.1.length) * treeRadialVec d N y := fun y hy ↦ by
      rw [treeAltRadialVec_apply]
      rcases (mem_regularTreeNeighbors d u y).mp hy with ⟨_, ha⟩ | ⟨_, ha⟩
      · rw [show y.1.length = u.1.length + 1 by rw [ha]; simp, pow_succ']; ring
      · rw [show u.1.length = y.1.length + 1 by rw [ha]; simp, pow_succ']; ring
    rw [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, treeAdjOp_apply, sum_congr rfl hnb, ← Finset.mul_sum,
      treeAltRadialVec_apply, sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub,
      Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, treeAdjOp_apply]
    push_cast; ring
  have hnorm_alt : ‖treeAltRadialVec d N‖ = ‖treeRadialVec d N‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_two_norm_sq_eq_tsum_tree,
      lp_two_norm_sq_eq_tsum_tree]
    exact tsum_congr fun u ↦ by
      rw [treeAltRadialVec_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hnorm_res : ‖(treeAdjOp d (by omega) - ((-(2 * Real.sqrt (d - 1)) : ℝ) : ℂ) • 1)
      (treeAltRadialVec d N)‖ = ‖(treeAdjOp d (by omega) - ((2 * Real.sqrt (d - 1) : ℝ) : ℂ) • 1)
        (treeRadialVec d N)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_two_norm_sq_eq_tsum_tree,
      lp_two_norm_sq_eq_tsum_tree]
    exact tsum_congr fun u ↦ by
      rw [halt u, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine ⟨treeAltRadialVec d N, fun h0 ↦ treeRadialVec_ne_zero hd N (norm_eq_zero.mp
    (by rw [← hnorm_alt, h0, norm_zero])), ?_⟩
  rw [hnorm_res, hnorm_alt]; exact hN

private lemma nontrivial_lp_regularTree (d : ℕ) :
    Nontrivial (lp (fun _ : regularTreeVertex d ↦ ℂ) 2) :=
  ⟨⟨lp.single 2 (regularTreeRoot d) 1, 0, fun h ↦ by
    have := congrArg (fun f : lp (fun _ : regularTreeVertex d ↦ ℂ) 2 ↦ f (regularTreeRoot d)) h
    simp at this⟩⟩

/-- **Kesten's theorem on `T_d`** (`d ≥ 2`): `‖treeAdjOp d _‖ = 2√(d-1)`. -/
theorem opNorm_treeAdjOp_eq {d : ℕ} (hd : 2 ≤ d) :
    ‖treeAdjOp d (by omega)‖ = 2 * Real.sqrt (d - 1) := by
  have := nontrivial_lp_regularTree d
  refine le_antisymm (opNorm_treeAdjOp_le hd) ?_
  have hle := spectrum.norm_le_norm_of_mem (two_sqrt_mem_spectrum_treeAdjOp hd)
  rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle

/-- Spectral membership `d + 2√(d-1) ∈ spectrum ℂ (treeLaplacian0Op d _)` for `d ≥ 2`. -/
theorem add_two_sqrt_mem_spectrum_treeLaplacian0Op {d : ℕ} (hd : 2 ≤ d) :
    (((d : ℝ) + 2 * Real.sqrt (d - 1) : ℝ) : ℂ) ∈ spectrum ℂ (treeLaplacian0Op d (by omega)) := by
  have hmem := neg_two_sqrt_mem_spectrum_treeAdjOp hd
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem ⊢
  intro hunit; apply hmem
  have heq : ((-(2 * Real.sqrt (d - 1)) : ℝ) : ℂ) • (1 : _ →L[ℂ] _) - treeAdjOp d (by omega) =
      -((((d : ℝ) + 2 * Real.sqrt (d - 1) : ℝ) : ℂ) • (1 : _ →L[ℂ] _) -
        treeLaplacian0Op d (by omega)) := by
    rw [treeLaplacian0Op_def]; ext f x
    simp only [neg_apply, sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.id_apply,
      lp.coeFn_neg, lp.coeFn_sub, lp.coeFn_smul, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast; ring
  rw [heq]; exact hunit.neg

/-- Exact `0`-Laplacian norm `‖treeLaplacian0Op d _‖ = d + 2√(d-1)` for `d ≥ 2`. -/
theorem opNorm_treeLaplacian0Op_eq {d : ℕ} (hd : 2 ≤ d) :
    ‖treeLaplacian0Op d (by omega)‖ = (d : ℝ) + 2 * Real.sqrt (d - 1) := by
  have := nontrivial_lp_regularTree d
  refine le_antisymm ?_ ?_
  · rw [treeLaplacian0Op_def]
    calc ‖(d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : regularTreeVertex d ↦ ℂ) 2) -
            treeAdjOp d (by omega)‖
        ≤ ‖(d : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : regularTreeVertex d ↦ ℂ) 2)‖ +
            ‖treeAdjOp d (by omega)‖ := norm_sub_le _ _
      _ ≤ ‖(d : ℂ)‖ * ‖ContinuousLinearMap.id ℂ (lp (fun _ : regularTreeVertex d ↦ ℂ) 2)‖ +
            2 * Real.sqrt (d - 1) := by
          gcongr
          · exact norm_smul_le _ _
          · exact opNorm_treeAdjOp_le hd
      _ ≤ (d : ℝ) * 1 + 2 * Real.sqrt (d - 1) := by
          gcongr
          · rw [Complex.norm_natCast]
          · exact ContinuousLinearMap.norm_id_le
      _ = (d : ℝ) + 2 * Real.sqrt (d - 1) := by rw [mul_one]
  · have hle := spectrum.norm_le_norm_of_mem (add_two_sqrt_mem_spectrum_treeLaplacian0Op hd)
    rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle

/-- Strict inequality `‖treeLaplacian0Op d _‖ < 2d` for `d ≥ 3` (Remark 7.3). -/
theorem opNorm_treeLaplacian0Op_lt_two_mul {d : ℕ} (hd : 3 ≤ d) :
    ‖treeLaplacian0Op d (by omega)‖ < 2 * (d : ℝ) := by
  rw [opNorm_treeLaplacian0Op_eq (by omega : 2 ≤ d)]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : Real.sqrt (4 * ((d : ℝ) - 1)) < d :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
  have h4 : Real.sqrt (4 * ((d : ℝ) - 1)) = 2 * Real.sqrt (d - 1) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- For `d ≥ 3`, `0` is not in the spectrum of `treeLaplacian0Op d _` (strict spectral gap). -/
theorem zero_notMem_spectrum_treeLaplacian0Op {d : ℕ} (hd : 3 ≤ d) :
    (0 : ℂ) ∉ spectrum ℂ (treeLaplacian0Op d (by omega)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : 2 * Real.sqrt (d - 1) < d := by
    have h1 : Real.sqrt (4 * ((d : ℝ) - 1)) < d :=
      (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
    rwa [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at h1
  set gap : ℝ := (d : ℝ) - 2 * Real.sqrt (d - 1)
  have hgap : 0 < gap := sub_pos.mpr hsqrt
  have hbounds := ((isSelfAdjoint_treeAdjOp d (by omega)).opNorm_le_iff_smul_one_bounds
    (by positivity)).mp (opNorm_treeAdjOp_le (by omega : 2 ≤ d))
  let idOp : lp (fun _ : regularTreeVertex d ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : regularTreeVertex d ↦ ℂ) 2 := 1
  have hle_L : gap • idOp ≤ treeLaplacian0Op d (by omega) := by
    have hreal : ∀ c : ℝ, c • idOp = (c : ℂ) • idOp := fun c ↦ by
      rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ ℂ (_ →L[ℂ] _),
        Algebra.algebraMap_eq_smul_one, Complex.coe_algebraMap]
    have heq : gap • idOp = (d : ℂ) • ContinuousLinearMap.id ℂ _ -
        (2 * Real.sqrt (d - 1)) • idOp := by
      rw [hreal gap, hreal (2 * Real.sqrt (d - 1))]; ext f x
      simp only [idOp, sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.id_apply,
        lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gap]
      push_cast; ring
    rw [heq, treeLaplacian0Op_def]; exact sub_le_sub_left hbounds.2 _
  have hsp : IsStrictlyPositive (treeLaplacian0Op d (by omega)) :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le
      (isSelfAdjoint_treeLaplacian0Op d (by omega)) hgap hle_L
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff,
    not_not]
  exact hsp.isUnit

end Papers.arxiv_2510_15546
