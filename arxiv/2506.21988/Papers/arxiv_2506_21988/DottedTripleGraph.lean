module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Jens Eisert, Anna Pappa,
   "Unifying communication paradigms in measurement-based delegated quantum computing",
   arXiv:2506.21988, https://arxiv.org/abs/2506.21988, DOI: https://doi.org/10.1145/3800578.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21988.GraphStates
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dotted Triple-Graph `DT(G)`, Coloring Combinatorics, and Protocol 1 Setup

This module formalizes the dotted triple-graph `DT(G)` construction, random `(C, T, D)` coloring
combinatorics, trap isolation, computational subgraph isomorphism to `D(G)`, Protocol 1
(`proto:BDQC`, `main.tex:328-356`) honesty/correctness, encryption-averaged Pauli-error
diagonalization, and the per-error `≤ 8/9` coloring expectation bound (`arXiv:2506.21988`).

## Main definitions

* `Papers.arxiv_2506_21988.tripleGraph`, `dottedGraph`, `dottedTripleGraph`: the dotted
  triple-graph `DT(G)` of any finite simple graph `G`.
* `Papers.arxiv_2506_21988.DTColoring`, `dtNodeRole`, `trapSet`, `dummySet`, `compSet`:
  random `(C, T, D)` partition of `DT(G)`.
* `Papers.arxiv_2506_21988.TrapEncParams`, `dtInitState`, `trapAcceptProjGivenDummies`,
  `trapAcceptEffect`: Protocol 1 encryption parameters, initial state, and trap acceptance POVM.
* `Papers.arxiv_2506_21988.dtErrorBasis`, `IsValidErrIdx`, `singleSiteTrapFactor`: the
  `{Z^b |+⟩} ⊗ Pauli(in)` error basis and per-site trap survival factors.

## Main results

* `Papers.arxiv_2506_21988.dt_trap_isolated`: every neighbor of every trap node is a dummy node.
* `Papers.arxiv_2506_21988.dt_comp_iso_dottedGraph`: `DT(G)[C(π)] ≃g D(G)`.
* `Papers.arxiv_2506_21988.dt_primary_trap_prob`, `dt_added_trap_prob`: trap probabilities
  `1/3` (primary) and `1/9` (added).
* `Papers.arxiv_2506_21988.sum_trapAcceptProjGivenDummies_eq`: break-operation reduction of the
  trap acceptance effect.
* `Papers.arxiv_2506_21988.trapVerification_honest_accept`: honest server passes all traps with
  probability `1`.
* `Papers.arxiv_2506_21988.dtErrorBasis_enc_avg_trace`: encryption averaging kills all cross
  terms `(b, p) ≠ (b', p')`.
* `Papers.arxiv_2506_21988.dt_error_coloring_avg_le_eight_ninths`: every non-trivial error
  passes traps with probability at most `8/9`.
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Dotted triple-graph `DT(G)` and random coloring combinatorics -/

section DottedTripleGraph

variable {V W : Type*}

/-- The triple graph `T(G)` replaces every vertex `v ∈ V` by three primary vertices `(v, 0)`,
`(v, 1)`, `(v, 2)`, and connects `(u, i)` to `(v, j)` whenever `G.Adj u v`. -/
@[expose] def tripleGraph (G : SimpleGraph V) : SimpleGraph (V × Fin 3) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => G.loopless.irrefl p.1 h⟩

instance instDecidableRelTripleGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (tripleGraph G).Adj :=
  fun p q => inferInstanceAs (Decidable (G.Adj p.1 q.1))

/-- Vertex type of the dotted (edge-subdivided) graph `D(H)`: original vertices `W` disjoint-union
with one added vertex per undirected edge of `H`. -/
abbrev DottedVertex [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] : Type _ :=
  W ⊕ { e : Sym2 W // e ∈ H.edgeFinset }

/-- The dotted (edge-subdivided) graph `D(H)`: each original vertex `w ∈ W` is adjacent precisely
to the added vertices corresponding to edges incident to `w`. -/
@[expose] def dottedGraph [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    SimpleGraph (DottedVertex H) where
  Adj
    | .inl w, .inr e => w ∈ (e.1 : Sym2 W)
    | .inr e, .inl w => w ∈ (e.1 : Sym2 W)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a => by cases a <;> simp⟩

instance instDecidableRelDottedGraph [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : DecidableRel (dottedGraph H).Adj := fun a b => by
  cases a with
  | inl w =>
    cases b with
    | inl _ => exact inferInstanceAs (Decidable False)
    | inr e => exact inferInstanceAs (Decidable (w ∈ (e.1 : Sym2 W)))
  | inr e =>
    cases b with
    | inl w => exact inferInstanceAs (Decidable (w ∈ (e.1 : Sym2 W)))
    | inr _ => exact inferInstanceAs (Decidable False)

/-- Vertex type of the dotted triple-graph `DT(G)`. -/
abbrev DTVertex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  DottedVertex (tripleGraph G)

/-- The dotted triple-graph `DT(G) = D(T(G))` (`main.tex:345`). -/
@[expose] def dottedTripleGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : SimpleGraph (DTVertex G) :=
  dottedGraph (tripleGraph G)

instance instDecidableRelDottedTripleGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (dottedTripleGraph G).Adj :=
  instDecidableRelDottedGraph (tripleGraph G)

/-- Role of a vertex in the coloring of `DT(G)`: computation (`C`), trap (`T`), or dummy (`D`). -/
inductive NodeRole : Type
  | C : NodeRole
  | T : NodeRole
  | D : NodeRole
  deriving DecidableEq

/-- A coloring of `DT(G)` independently permutes the three roles `{C, T, D}` on each base vertex's
triple `P_v = {v} × Fin 3`, with `0 ↦ C`, `1 ↦ T`, `2 ↦ D`. -/
abbrev DTColoring (V : Type*) : Type _ :=
  V → Equiv.Perm (Fin 3)

/-- Role assigned to a primary vertex `(v, j)` under coloring `π`. -/
def primaryRole (π : DTColoring V) (p : V × Fin 3) : NodeRole :=
  if π p.1 p.2 = 0 then .C else if π p.1 p.2 = 1 then .T else .D

/-- Role assigned to any vertex of `DT(G)` under coloring `π`: added vertices between two `C`
primaries are `C`, between two `D` primaries are `T` (added-vertex traps), and all others `D`. -/
def dtNodeRole [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (π : DTColoring V) : DTVertex G → NodeRole
  | .inl p => primaryRole π p
  | .inr e =>
    if ∀ p ∈ e.1, primaryRole π p = .C then .C
    else if ∀ p ∈ e.1, primaryRole π p = .D then .T
    else .D

@[simp] theorem dtNodeRole_inl [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (π : DTColoring V) (p : V × Fin 3) :
    dtNodeRole (G := G) π (.inl p) = primaryRole π p := by
  rfl

@[simp] theorem dtNodeRole_inr [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (π : DTColoring V) (e : { e : Sym2 (V × Fin 3) // e ∈ (tripleGraph G).edgeFinset }) :
    dtNodeRole (G := G) π (.inr e) =
      if ∀ p ∈ e.1, primaryRole π p = .C then .C
      else if ∀ p ∈ e.1, primaryRole π p = .D then .T
      else .D := by
  rfl

/-- The trap vertices `T(π)` of `DT(G)`. -/
def trapSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : DTColoring V) : Finset (DTVertex G) :=
  Finset.univ.filter fun w => dtNodeRole π w = .T

/-- The dummy vertices `D(π)` of `DT(G)`. -/
def dummySet [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : DTColoring V) : Finset (DTVertex G) :=
  Finset.univ.filter fun w => dtNodeRole π w = .D

/-- The computational vertices `C(π)` of `DT(G)`. -/
def compSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : DTColoring V) : Finset (DTVertex G) :=
  Finset.univ.filter fun w => dtNodeRole π w = .C

theorem mem_trapSet_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : DTColoring V) (w : DTVertex G) :
    w ∈ trapSet G π ↔ dtNodeRole π w = .T := by
  simp [trapSet]

theorem mem_dummySet_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : DTColoring V) (w : DTVertex G) :
    w ∈ dummySet G π ↔ dtNodeRole π w = .D := by
  simp [dummySet]

theorem mem_compSet_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : DTColoring V) (w : DTVertex G) :
    w ∈ compSet G π ↔ dtNodeRole π w = .C := by
  simp [compSet]

private theorem primaryRole_eq_C_iff (π : DTColoring V) (p : V × Fin 3) :
    primaryRole π p = .C ↔ π p.1 p.2 = 0 := by
  simp only [primaryRole]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h0]
  · simp [h0]

private theorem primaryRole_eq_T_iff (π : DTColoring V) (p : V × Fin 3) :
    primaryRole π p = .T ↔ π p.1 p.2 = 1 := by
  simp only [primaryRole]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · simp [h1]

private theorem primaryRole_eq_D_iff (π : DTColoring V) (p : V × Fin 3) :
    primaryRole π p = .D ↔ π p.1 p.2 = 2 := by
  simp only [primaryRole]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · have h2 : π p.1 p.2 = 2 := by
      have := (π p.1 p.2).isLt
      omega
    simp [h2]

/-- **Trap isolation** (`main.tex:329`): for every coloring `π`, traps and dummies are disjoint,
and every neighbor of every trap node `t ∈ T(π)` in `DT(G)` is a dummy node `d ∈ D(π)`. -/
theorem dt_trap_isolated [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : DTColoring V) :
    Disjoint (trapSet G π) (dummySet G π) ∧
      ∀ t ∈ trapSet G π, ∀ u, (dottedTripleGraph G).Adj t u → u ∈ dummySet G π := by
  constructor
  · rw [Finset.disjoint_left]
    intro w hT hD
    have h1 : dtNodeRole π w = .T := (mem_trapSet_iff G π w).mp hT
    have h2 : dtNodeRole π w = .D := (mem_dummySet_iff G π w).mp hD
    rw [h1] at h2
    exact NodeRole.noConfusion h2
  · intro t ht u hadj
    have htT : dtNodeRole π t = .T := (mem_trapSet_iff G π t).mp ht
    rw [mem_dummySet_iff]
    cases t with
    | inl p =>
      cases u with
      | inl _ => exact False.elim hadj
      | inr e =>
        have hpT : primaryRole π p = .T := htT
        have hpe : p ∈ e.1 := hadj
        have hnotC : ¬ ∀ q ∈ e.1, primaryRole π q = .C := fun h => by
          have := h p hpe; rw [hpT] at this; exact NodeRole.noConfusion this
        have hnotD : ¬ ∀ q ∈ e.1, primaryRole π q = .D := fun h => by
          have := h p hpe; rw [hpT] at this; exact NodeRole.noConfusion this
        rw [dtNodeRole_inr, ite_eq_right hnotC, ite_eq_right hnotD]
    | inr e =>
      cases u with
      | inl p =>
        have hpe : p ∈ e.1 := hadj
        rw [dtNodeRole_inr] at htT
        split_ifs at htT with hC hD
        · exact hD p hpe
      | inr _ => exact False.elim hadj

/-- **Computational subgraph theorem** (`main.tex:329`): for every coloring `π`, the induced
subgraph of `DT(G)` on the computational vertices `C(π)` is isomorphic to the dotted base graph
`D(G)`. -/
def dt_comp_iso_dottedGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : DTColoring V) :
    ((dottedTripleGraph G).induce (compSet G π : Set (DTVertex G))) ≃g dottedGraph G where
  toFun
    | ⟨.inl p, _⟩ => .inl p.1
    | ⟨.inr e, _⟩ => .inr ⟨e.1.map Prod.fst, by
        obtain ⟨e_val, he_mem⟩ := e
        induction e_val using Sym2.ind with
        | _ p q =>
          have hpq : G.Adj p.1 q.1 := (tripleGraph G).mem_edgeFinset.mp he_mem
          exact G.mem_edgeFinset.mpr hpq⟩
  invFun
    | .inl v => ⟨.inl (v, (π v).symm 0), by
        rw [Finset.mem_coe, mem_compSet_iff, dtNodeRole_inl, primaryRole_eq_C_iff]
        simp⟩
    | .inr e => ⟨.inr ⟨e.1.map (fun v => (v, (π v).symm 0)), by
        obtain ⟨e_val, he_mem⟩ := e
        induction e_val using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he_mem
          exact (tripleGraph G).mem_edgeFinset.mpr huv⟩, by
        rw [Finset.mem_coe, mem_compSet_iff, dtNodeRole_inr]
        have hall : ∀ p ∈ e.1.map (fun v => (v, (π v).symm 0)), primaryRole π p = .C := by
          intro p hp
          obtain ⟨v, _, rfl⟩ := Sym2.mem_map.mp hp
          rw [primaryRole_eq_C_iff]
          simp
        rw [ite_eq_left hall]⟩
  left_inv x := by
    obtain ⟨w, hw⟩ := x
    have hwC : dtNodeRole π w = .C := (mem_compSet_iff G π w).mp hw
    cases w with
    | inl p =>
      apply Subtype.ext
      have hp0 : π p.1 p.2 = 0 := (primaryRole_eq_C_iff π p).mp hwC
      have hp2 : (π p.1).symm 0 = p.2 := by rw [← hp0, Equiv.symm_apply_apply]
      change Sum.inl (p.1, (π p.1).symm 0) = Sum.inl p
      congr 1
      exact Prod.ext rfl hp2
    | inr e =>
      apply Subtype.ext
      obtain ⟨e_val, he_mem⟩ := e
      have hall : ∀ p ∈ e_val, primaryRole π p = .C := by
        rw [dtNodeRole_inr] at hwC
        split_ifs at hwC with hC hD
        exact hC
      change Sum.inr (⟨(e_val.map Prod.fst).map (fun v => (v, (π v).symm 0)), _⟩ :
          { e : Sym2 (V × Fin 3) // e ∈ (tripleGraph G).edgeFinset }) =
        Sum.inr ⟨e_val, he_mem⟩
      congr 1
      apply Subtype.ext
      induction e_val using Sym2.ind with
      | _ p q =>
        have hp2 : (π p.1).symm 0 = p.2 := by
          rw [← (primaryRole_eq_C_iff π p).mp (hall p (Sym2.mem_mk_left p q)),
            Equiv.symm_apply_apply]
        have hq2 : (π q.1).symm 0 = q.2 := by
          rw [← (primaryRole_eq_C_iff π q).mp (hall q (Sym2.mem_mk_right p q)),
            Equiv.symm_apply_apply]
        have hp_eq : (p.1, (π p.1).symm 0) = p := Prod.ext rfl hp2
        have hq_eq : (q.1, (π q.1).symm 0) = q := Prod.ext rfl hq2
        change s((p.1, (π p.1).symm 0), (q.1, (π q.1).symm 0)) = s(p, q)
        rw [hp_eq, hq_eq]
  right_inv y := by
    cases y with
    | inl _ => rfl
    | inr e =>
      obtain ⟨e_val, he_mem⟩ := e
      change Sum.inr (⟨(e_val.map (fun v => (v, (π v).symm 0))).map Prod.fst, _⟩ :
          { e : Sym2 V // e ∈ G.edgeFinset }) = Sum.inr ⟨e_val, he_mem⟩
      congr 1
      apply Subtype.ext
      induction e_val using Sym2.ind with
      | _ u v => simp
  map_rel_iff' {a b} := by
    obtain ⟨wa, hwa⟩ := a
    obtain ⟨wb, hwb⟩ := b
    have hwaC : dtNodeRole π wa = .C := (mem_compSet_iff G π wa).mp hwa
    have hwbC : dtNodeRole π wb = .C := (mem_compSet_iff G π wb).mp hwb
    have hC_eq (p : V × Fin 3) (hp : primaryRole π p = .C) : p.2 = (π p.1).symm 0 := by
      rw [← (primaryRole_eq_C_iff π p).mp hp, Equiv.symm_apply_apply]
    cases wa with
    | inl pa =>
      cases wb with
      | inl pb => simp [dottedTripleGraph, dottedGraph]
      | inr eb =>
        obtain ⟨eb_val, _⟩ := eb
        have hall : ∀ p ∈ eb_val, primaryRole π p = .C := by
          rw [dtNodeRole_inr] at hwbC
          split_ifs at hwbC with hC hD
          exact hC
        simp only [SimpleGraph.comap_adj, dottedTripleGraph, dottedGraph]
        constructor
        · intro h
          obtain ⟨q, hq, hq1⟩ := Sym2.mem_map.mp h
          have hpa2 : pa.2 = (π pa.1).symm 0 := hC_eq pa hwaC
          have hq2 : q.2 = (π q.1).symm 0 := hC_eq q (hall q hq)
          have hpeq : q = pa := Prod.ext hq1 (by rw [hq2, hq1, hpa2])
          exact hpeq ▸ hq
        · intro h
          exact Sym2.mem_map.mpr ⟨pa, h, rfl⟩
    | inr ea =>
      cases wb with
      | inl pb =>
        obtain ⟨ea_val, _⟩ := ea
        have hall : ∀ p ∈ ea_val, primaryRole π p = .C := by
          rw [dtNodeRole_inr] at hwaC
          split_ifs at hwaC with hC hD
          exact hC
        simp only [SimpleGraph.comap_adj, dottedTripleGraph, dottedGraph]
        constructor
        · intro h
          obtain ⟨q, hq, hq1⟩ := Sym2.mem_map.mp h
          have hpb2 : pb.2 = (π pb.1).symm 0 := hC_eq pb hwbC
          have hq2 : q.2 = (π q.1).symm 0 := hC_eq q (hall q hq)
          have hpeq : q = pb := Prod.ext hq1 (by rw [hq2, hq1, hpb2])
          exact hpeq ▸ hq
        · intro h
          exact Sym2.mem_map.mpr ⟨pb, h, rfl⟩
      | inr eb => simp [dottedTripleGraph, dottedGraph]

private theorem card_perm_fin3_eq_val (j k : Fin 3) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ j = k).card * 3 =
      Fintype.card (Equiv.Perm (Fin 3)) := by
  fin_cases j <;> fin_cases k <;> decide

/-- **Primary trap probability (`1/3`)**: under a uniform random coloring `π : DTColoring V`,
every primary vertex `(v, j)` is a trap with probability `1/3`. -/
theorem dt_primary_trap_prob [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (j : Fin 3) :
    (Finset.univ.filter fun π : DTColoring V =>
        dtNodeRole (G := G) π (.inl (v, j)) = .T).card * 3 =
      Fintype.card (DTColoring V) := by
  let e : DTColoring V ≃ Equiv.Perm (Fin 3) × ({ u : V // u ≠ v } → Equiv.Perm (Fin 3)) :=
    { toFun := fun π => (π v, fun u => π u.1)
      invFun := fun p u => if h : u = v then p.1 else p.2 ⟨u, h⟩
      left_inv := fun π => by
        funext u
        by_cases h : u = v <;> simp [h]
      right_inv := fun ⟨σ, f⟩ => by
        apply Prod.ext
        · simp
        · funext u; simp [u.2] }
  have hcard : (Finset.univ.filter fun π : DTColoring V =>
      dtNodeRole (G := G) π (.inl (v, j)) = .T).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ j = 1).card *
        Fintype.card ({ u : V // u ≠ v } → Equiv.Perm (Fin 3)) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun π _ => e π) ?_ ?_ ?_
    · intro π hπ
      have hT : π v j = 1 := (primaryRole_eq_T_iff π (v, j)).mp (Finset.mem_filter.mp hπ).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩,
        Finset.mem_univ _⟩
    · intro π₁ _ π₂ _ h; exact e.injective h
    · intro p hp
      obtain ⟨hσ, _⟩ := Finset.mem_product.mp hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      rw [dtNodeRole_inl, primaryRole_eq_T_iff]
      have h1 : (e.symm p) v = p.1 := by simp [e]
      rw [h1]
      exact (Finset.mem_filter.mp hσ).2
  rw [hcard, mul_right_comm, card_perm_fin3_eq_val j 1, ← Fintype.card_prod]
  exact Fintype.card_congr e.symm

/-- **Added-vertex trap probability (`1/9`)**: under a uniform random coloring `π : DTColoring V`,
every added vertex `e` of `DT(G)` is a trap with probability `1/9`. -/
theorem dt_added_trap_prob [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : { e : Sym2 (V × Fin 3) // e ∈ (tripleGraph G).edgeFinset }) :
    (Finset.univ.filter fun π : DTColoring V =>
        dtNodeRole (G := G) π (.inr e) = .T).card * 9 =
      Fintype.card (DTColoring V) := by
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ p q =>
    have huv : p.1 ≠ q.1 := G.ne_of_adj ((tripleGraph G).mem_edgeFinset.mp he_mem)
    have hiff (π : DTColoring V) :
        dtNodeRole (G := G) π (.inr ⟨s(p, q), he_mem⟩) = .T ↔
          π p.1 p.2 = 2 ∧ π q.1 q.2 = 2 := by
      rw [dtNodeRole_inr]
      split_ifs with hC hD
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨hp2, _⟩
          have hpC := hC p (Sym2.mem_mk_left p q)
          have hpD : primaryRole π p = .D := (primaryRole_eq_D_iff π p).mpr hp2
          rw [hpD] at hpC
          exact absurd hpC (by decide)
      · constructor
        · intro _
          exact ⟨(primaryRole_eq_D_iff π p).mp (hD p (Sym2.mem_mk_left p q)),
            (primaryRole_eq_D_iff π q).mp (hD q (Sym2.mem_mk_right p q))⟩
        · intro _; rfl
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨hp2, hq2⟩
          exfalso
          apply hD
          intro r hr
          rcases Sym2.mem_iff.mp hr with hrp | hrq
          · rw [hrp]; exact (primaryRole_eq_D_iff π p).mpr hp2
          · rw [hrq]; exact (primaryRole_eq_D_iff π q).mpr hq2
    let eqv : DTColoring V ≃
        (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ×
          ({ w : V // w ≠ p.1 ∧ w ≠ q.1 } → Equiv.Perm (Fin 3)) :=
      { toFun := fun π => ((π p.1, π q.1), fun w => π w.1)
        invFun := fun t w =>
          if h1 : w = p.1 then t.1.1
          else if h2 : w = q.1 then t.1.2
          else t.2 ⟨w, h1, h2⟩
        left_inv := fun π => by
          funext w
          by_cases h1 : w = p.1
          · simp [h1]
          · by_cases h2 : w = q.1
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨⟨σ₁, σ₂⟩, f⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · simp
            · simp [huv.symm]
          · funext w; simp [w.2.1, w.2.2] }
    have hcard :
        (Finset.univ.filter fun π : DTColoring V =>
            dtNodeRole (G := G) π (.inr ⟨s(p, q), he_mem⟩) = .T).card =
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ p.2 = 2).card *
            (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ q.2 = 2).card) *
            Fintype.card ({ w : V // w ≠ p.1 ∧ w ≠ q.1 } → Equiv.Perm (Fin 3)) := by
      rw [← Finset.card_univ, ← Finset.card_product, ← Finset.card_product]
      refine Finset.card_bij (fun π _ => eqv π) ?_ ?_ ?_
      · intro π hπ
        obtain ⟨hp2, hq2⟩ := (hiff π).mp (Finset.mem_filter.mp hπ).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2⟩⟩,
            Finset.mem_univ _⟩
      · intro π₁ _ π₂ _ h; exact eqv.injective h
      · intro t ht
        obtain ⟨hpair, _⟩ := Finset.mem_product.mp ht
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpair
        refine ⟨eqv.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqv.apply_symm_apply t⟩
        rw [hiff]
        have hp' : (eqv.symm t) p.1 = t.1.1 := by simp [eqv]
        have hq' : (eqv.symm t) q.1 = t.1.2 := by simp [eqv, huv.symm]
        rw [hp', hq']
        exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have h9 : ((Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ p.2 = 2).card *
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ q.2 = 2).card) * 9 =
        Fintype.card (Equiv.Perm (Fin 3)) * Fintype.card (Equiv.Perm (Fin 3)) := by
      calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ p.2 = 2).card *
              (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ q.2 = 2).card) * 9
          = ((Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ p.2 = 2).card * 3) *
              ((Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ q.2 = 2).card * 3) := by ring
        _ = Fintype.card (Equiv.Perm (Fin 3)) * Fintype.card (Equiv.Perm (Fin 3)) := by
            rw [card_perm_fin3_eq_val p.2 2, card_perm_fin3_eq_val q.2 2]
    rw [hcard, mul_right_comm, h9, ← Fintype.card_prod, ← Fintype.card_prod]
    exact Fintype.card_congr eqv.symm

end DottedTripleGraph

/-! ### Protocol 1 (`proto:BDQC`) state preparation, break reduction, and encryption averaging -/

section Protocol1Setup

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Input vertices of `DT(G)` associated with a base-graph input vertex subset `inBase ⊆ V`:
all three primary vertices `(v, j)` for each `v ∈ inBase` (`main.tex:343-346`). -/
def dtInputVerts (inBase : Finset V) : Finset (DTVertex G) :=
  Finset.univ.filter fun w =>
    (match w with
    | .inl p => decide (p.1 ∈ inBase)
    | .inr _ => false) = true

@[simp] theorem mem_dtInputVerts_inl (inBase : Finset V) (p : V × Fin 3) :
    (Sum.inl p : DTVertex G) ∈ dtInputVerts G inBase ↔ p.1 ∈ inBase := by
  simp [dtInputVerts]

@[simp] theorem not_mem_dtInputVerts_inr (inBase : Finset V)
    (e : { e : Sym2 (V × Fin 3) // e ∈ (tripleGraph G).edgeFinset }) :
    (Sum.inr e : DTVertex G) ∉ dtInputVerts G inBase := by
  simp [dtInputVerts]

/-- Non-input resource vertices of `DT(G)`: all remaining primary and added vertices, prepared by
the server in `|+⟩`. -/
def dtResourceVerts (inBase : Finset V) : Finset (DTVertex G) :=
  (dtInputVerts G inBase)ᶜ

end Protocol1Setup

/-- Encryption parameters for Protocol 1: QOTP keys `(a, b)` on input vertices plus trap angle
`θIn` and flip `rIn` for input traps (`main.tex:343, 684`). -/
@[ext] structure TrapEncParams {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  /-- QOTP `X`-key on input qubits. -/
  otpX : DTVertex G → Bool
  /-- QOTP `Z`-key on input qubits. -/
  otpZ : DTVertex G → Bool
  /-- Input trap random `Z`-flip `r_t ∈ {0, 1}`. -/
  trapFlip : DTVertex G → Bool
  /-- Input trap random angle `θ_t ∈ {ℓπ/4 | 0 ≤ ℓ < 8}`. -/
  trapAngle : DTVertex G → Fin 8

section Protocol1Setup2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

instance instFintypeTrapEncParams : Fintype (TrapEncParams G) :=
  Fintype.ofEquiv (DTVertex G → Bool × Bool × Bool × Fin 8)
    { toFun := fun f =>
        ⟨fun w => (f w).1, fun w => (f w).2.1, fun w => (f w).2.2.1, fun w => (f w).2.2.2⟩
      invFun := fun e w => (e.otpX w, e.otpZ w, e.trapFlip w, e.trapAngle w)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Expected single-qubit trap state `|+^{θ_t + r_t π}⟩⟨...|` for an input trap, or `|+⟩⟨+|` for a
non-input resource trap (prior to the dummy-induced `Z^{r_{N(t)}}` correction). -/
noncomputable def trapBaseProj (inBase : Finset V) (enc : TrapEncParams G)
    (w : DTVertex G) : Matrix Bool Bool ℂ :=
  if w ∈ dtInputVerts G inBase then
    ketPlusProj (bfkAngle (enc.trapAngle w) + if enc.trapFlip w then Real.pi else 0)
  else
    ketPlusProj 0

/-- Initial state on `DT(G)` prepared before the server's attack `Ω` and entangling `ℰ_{DT(G)}`. -/
noncomputable def dtInitState (inBase : Finset V) (π : DTColoring V) (enc : TrapEncParams G)
    (inState : DTVertex G → Matrix Bool Bool ℂ) :
    Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ :=
  tensorOp fun w =>
    if w ∈ dtInputVerts G inBase then
      if w ∈ trapSet G π then trapBaseProj G inBase enc w
      else
        (pauliXBit (enc.otpX w) * pauliZBit (enc.otpZ w)) * inState w *
          (pauliXBit (enc.otpX w) * pauliZBit (enc.otpZ w))ᴴ
    else
      ketPlusProj 0

/-- Client's trap-and-dummy acceptance projector after measuring dummies `D(π)` with outcome
`rD`. -/
noncomputable def trapAcceptProjGivenDummies (inBase : Finset V) (π : DTColoring V)
    (enc : TrapEncParams G) (rD : DTVertex G → Bool) :
    Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ :=
  tensorOp fun w =>
    if w ∈ dummySet G π then pauliEigProj .Z (rD w)
    else if w ∈ trapSet G π then
      pauliZBit (dummyNeighborParity (dottedTripleGraph G) (dummySet G π) rD w) *
        trapBaseProj G inBase enc w *
        pauliZBit (dummyNeighborParity (dottedTripleGraph G) (dummySet G π) rD w)
    else 1

/-- Total trap-acceptance POVM effect summed over all dummy outcomes `rD`, after pulling
`ℰ_{DT(G)}` back via the break operation. -/
noncomputable def trapAcceptEffect (inBase : Finset V) (π : DTColoring V)
    (enc : TrapEncParams G) :
    Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ :=
  czGraphUnitary (dottedTripleGraph G) *
    tensorOp (fun w => if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1) *
    czGraphUnitary (dottedTripleGraph G)

/-- **Break-operation reduction of the trap-acceptance effect**: summing
`trapAcceptProjGivenDummies` over all dummy outcomes equals `trapAcceptEffect`, where `ℰ_{DT(G)}`
cancels all dummy-induced `Z^{r_{N(t)}}` corrections on isolated traps. -/
theorem sum_trapAcceptProjGivenDummies_eq (inBase : Finset V) (π : DTColoring V)
    (enc : TrapEncParams G) :
    ((2 ^ (dummySet G π)ᶜ.card : ℂ)⁻¹) •
      ∑ rD : DTVertex G → Bool, trapAcceptProjGivenDummies G inBase π enc rD =
      trapAcceptEffect G inBase π enc := by
  have hIso := dt_trap_isolated G π
  have hterm (rD : DTVertex G → Bool) :
      trapAcceptProjGivenDummies G inBase π enc rD =
        czGraphUnitary (dottedTripleGraph G) *
          tensorOp (fun w => if w ∈ dummySet G π then pauliEigProj .Z (rD w)
            else if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1) *
          czGraphUnitary (dottedTripleGraph G) :=
    (czGraphUnitary_break_isolated (dottedTripleGraph G) (dummySet G π) (trapSet G π)
      hIso.1 hIso.2 rD (trapBaseProj G inBase enc)).symm
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hsum_op := sum_tensorOp (fun (w : DTVertex G) (b : Bool) =>
    if w ∈ dummySet G π then pauliEigProj .Z b
    else if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1)
  rw [hsum_op]
  have hsite :
      tensorOp (fun w =>
        (if w ∈ dummySet G π then pauliEigProj .Z false
          else if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1) +
        (if w ∈ dummySet G π then pauliEigProj .Z true
          else if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1)) =
      (2 ^ (dummySet G π)ᶜ.card : ℂ) •
        tensorOp (fun w => if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1) := by
    ext x y
    simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul]
    have hpt (w : DTVertex G) :
        ((if w ∈ dummySet G π then pauliEigProj .Z false
            else if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1) +
          (if w ∈ dummySet G π then pauliEigProj .Z true
            else if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1)) (x w) (y w) =
        (if w ∈ dummySet G π then (1 : ℂ) else 2) *
          (if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1) (x w) (y w) := by
      by_cases hwD : w ∈ dummySet G π
      · have hwT : w ∉ trapSet G π := fun h => Finset.disjoint_left.mp hIso.1 h hwD
        simp only [hwD, ↓reduceIte, hwT, one_mul]
        have hsum := pauliEigProj_sum (p := .Z) (by decide)
        exact congr_fun (congr_fun hsum (x w)) (y w)
      · simp only [hwD, ↓reduceIte, Matrix.add_apply]
        ring
    simp_rw [hpt, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_of_ne (p := fun w => w ∉ dummySet G π) fun w _ hne => by
      intro hmem
      exact hne (by simp [hmem])]
    have hfilt : Finset.univ.filter (fun w => w ∉ dummySet G π) = (dummySet G π)ᶜ := by
      ext w; simp
    rw [hfilt]
    calc ∏ w ∈ (dummySet G π)ᶜ, (if w ∈ dummySet G π then (1 : ℂ) else 2)
        = ∏ _w ∈ (dummySet G π)ᶜ, (2 : ℂ) :=
          Finset.prod_congr rfl fun w hw => ite_eq_right (Finset.mem_compl.mp hw)
      _ = (2 : ℂ) ^ (dummySet G π)ᶜ.card := Finset.prod_const _
  rw [hsite, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul, trapAcceptEffect]

private theorem trace_conj_czGraph_cancel (A B : Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ) :
    (czGraphUnitary (dottedTripleGraph G) * A * czGraphUnitary (dottedTripleGraph G) *
      (czGraphUnitary (dottedTripleGraph G) * B * czGraphUnitary (dottedTripleGraph G))).trace =
      (A * B).trace := by
  have hE := czGraphUnitary_mul_self (dottedTripleGraph G)
  calc _ = (czGraphUnitary (dottedTripleGraph G) *
          (A * ((czGraphUnitary (dottedTripleGraph G) * czGraphUnitary (dottedTripleGraph G)) *
            B)) * czGraphUnitary (dottedTripleGraph G)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((czGraphUnitary (dottedTripleGraph G) * czGraphUnitary (dottedTripleGraph G)) *
          (A * B)).trace := by
        rw [hE, Matrix.one_mul, trace_mul_cycle]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc, hE]
    _ = (A * B).trace := by rw [hE, Matrix.one_mul]

/-- **Protocol 1 Honesty / Correctness** (`main.tex:329`): when the server is honest (`Ω = 1`),
the trap-acceptance probability on the entangled resource state `ℰ_{DT(G)} ρ_init ℰ_{DT(G)}` is
identically `1` for every coloring `π`, encryption parameter `enc`, and trace-1 input family
`inState`. -/
theorem trapVerification_honest_accept (inBase : Finset V) (π : DTColoring V)
    (enc : TrapEncParams G) (inState : DTVertex G → Matrix Bool Bool ℂ)
    (hTr : ∀ w, (inState w).trace = 1) :
    (trapAcceptEffect G inBase π enc *
      (czGraphUnitary (dottedTripleGraph G) * dtInitState G inBase π enc inState *
        czGraphUnitary (dottedTripleGraph G))).trace = 1 := by
  rw [trapAcceptEffect, trace_conj_czGraph_cancel, dtInitState, tensorOp_mul, tensorOp_trace]
  refine Finset.prod_eq_one fun w _ => ?_
  have hket_sq (θ : ℝ) : (ketPlusProj θ * ketPlusProj θ).trace = 1 := by
    have h := trace_ketPlusProj_pauli_ketPlusProj_pauli θ .I .I
    rw [trace_ketPlusProj_singlePauliMat, singlePauliMat_I, Matrix.mul_one, Matrix.mul_one] at h
    simpa using h
  by_cases hwI : w ∈ dtInputVerts G inBase
  · by_cases hwT : w ∈ trapSet G π
    · simp only [hwI, hwT, ↓reduceIte, trapBaseProj]
      exact hket_sq _
    · simp only [hwI, hwT, ↓reduceIte, Matrix.one_mul]
      have hU : (pauliXBit (enc.otpX w) * pauliZBit (enc.otpZ w))ᴴ *
          (pauliXBit (enc.otpX w) * pauliZBit (enc.otpZ w)) = 1 := by
        have hm := (unitaryGroup Bool ℂ).mul_mem (pauliXBit_mem_unitaryGroup (enc.otpX w))
          (pauliZBit_mem_unitaryGroup (enc.otpZ w))
        exact (Matrix.mem_unitaryGroup_iff').1 hm
      rw [trace_mul_cycle, hU, Matrix.one_mul, hTr w]
  · by_cases hwT : w ∈ trapSet G π
    · simp only [hwI, hwT, ↓reduceIte, trapBaseProj]
      exact hket_sq 0
    · simp only [hwI, hwT, ↓reduceIte, Matrix.one_mul]
      exact (isDensityMatrix_ketPlusProj 0).trace_eq_one

/-! ### Error basis `{Z^b |+⟩} ⊗ Pauli(in)` and encryption-averaged trace -/

/-- Effective error-basis operator `E_{b, p} = (⨂_{w ∈ res} Z^{b_w}) ⊗ (⨂_{w ∈ in} σ_{p_w})`
on `DT(G)`: uses only `{I, Z}` on unencrypted resource qubits (`|+⟩`) and full Paulis
`{I, X, Y, Z}` on QOTP-encrypted input qubits. -/
noncomputable def dtErrorBasis (inBase : Finset V) (b : DTVertex G → Bool)
    (p : DTVertex G → SinglePauli) :
    Matrix (DTVertex G → Bool) (DTVertex G → Bool) ℂ :=
  tensorOp fun w =>
    if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w)

theorem dtErrorBasis_eq_tensorOp (inBase : Finset V) (b : DTVertex G → Bool)
    (p : DTVertex G → SinglePauli) :
    dtErrorBasis G inBase b p =
      tensorOp fun w =>
        if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w) := by
  rfl

/-- Valid index of the `{Z^b} ⊗ Pauli(in)` basis: `b` is supported on resource vertices and `p` is
supported on input vertices. -/
@[expose] def IsValidErrIdx (inBase : Finset V) (b : DTVertex G → Bool)
    (p : DTVertex G → SinglePauli) : Prop :=
  (∀ w ∈ dtInputVerts G inBase, b w = false) ∧
    (∀ w ∉ dtInputVerts G inBase, p w = .I)

instance instDecidablePredIsValidErrIdx (inBase : Finset V) :
    DecidablePred fun bp : (DTVertex G → Bool) × (DTVertex G → SinglePauli) =>
      IsValidErrIdx G inBase bp.1 bp.2 := fun bp =>
  decidable_of_iff
    ((dtInputVerts G inBase).filter (fun w => bp.1 w ≠ false) = ∅ ∧
      (dtInputVerts G inBase)ᶜ.filter (fun w => bp.2 w ≠ .I) = ∅)
    (by simp [IsValidErrIdx, Finset.filter_eq_empty_iff])

/-- The trivial (no-error) basis index `(b = 0, p = I)`. -/
def trivialErrIdx : (DTVertex G → Bool) × (DTVertex G → SinglePauli) :=
  (fun _ => false, fun _ => .I)

omit [DecidableEq V] in
@[simp] theorem trivialErrIdx_fst (w : DTVertex G) : (trivialErrIdx G).1 w = false := by rfl

omit [DecidableEq V] in
@[simp] theorem trivialErrIdx_snd (w : DTVertex G) : (trivialErrIdx G).2 w = .I := by rfl

theorem dtErrorBasis_trivial (inBase : Finset V) :
    dtErrorBasis G inBase (trivialErrIdx G).1 (trivialErrIdx G).2 = 1 := by
  rw [dtErrorBasis, ← tensorOp_one]
  congr 1
  ext w b c
  simp [trivialErrIdx]

/-- **Single-qubit QOTP average** (Pauli twirl on one qubit): averaging `X^a Z^b ρ (X^a Z^b)ᴴ`
over `(a, b) ∈ Bool × Bool` yields `(1/2) Tr(ρ) · 1`. -/
theorem singleQubit_qotp_avg (ρ : Matrix Bool Bool ℂ) :
    (4⁻¹ : ℂ) • ∑ a : Bool, ∑ b : Bool,
        (pauliXBit a * pauliZBit b) * ρ * (pauliXBit a * pauliZBit b)ᴴ =
      ((2⁻¹ : ℂ) * ρ.trace) • (1 : Matrix Bool Bool ℂ) := by
  ext x y
  simp only [Matrix.smul_apply, Fintype.sum_bool, pauliXBit_false,
    pauliXBit_true, pauliZBit_false, pauliZBit_true, Matrix.one_mul, Matrix.mul_one,
    conjTranspose_one, conjTranspose_mul, pauliX_isHermitian.eq, pauliZ_isHermitian.eq,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.one_apply]
  cases x <;> cases y <;> simp [Matrix.mul_apply] <;> ring

/-- Per-site trap survival factor for coloring `π` and error index `(b, p)`. -/
noncomputable def singleSiteTrapFactor (inBase : Finset V) (π : DTColoring V)
    (b : DTVertex G → Bool) (p : DTVertex G → SinglePauli) (w : DTVertex G) : ℝ :=
  if w ∈ trapSet G π then
    if w ∈ dtInputVerts G inBase then
      match p w with
      | .I => 1
      | .X => 1 / 2
      | .Y => 1 / 2
      | .Z => 0
    else
      if b w then 0 else 1
  else 1

theorem singleSiteTrapFactor_of_not_trap {inBase : Finset V} {π : DTColoring V}
    {b : DTVertex G → Bool} {p : DTVertex G → SinglePauli} {w : DTVertex G}
    (hw : w ∉ trapSet G π) : singleSiteTrapFactor G inBase π b p w = 1 := by
  simp [singleSiteTrapFactor, hw]

theorem singleSiteTrapFactor_of_trap_input {inBase : Finset V} {π : DTColoring V}
    {b : DTVertex G → Bool} {p : DTVertex G → SinglePauli} {w : DTVertex G}
    (hT : w ∈ trapSet G π) (hI : w ∈ dtInputVerts G inBase) :
    singleSiteTrapFactor G inBase π b p w =
      match p w with | .I => 1 | .X => 1 / 2 | .Y => 1 / 2 | .Z => 0 := by
  unfold singleSiteTrapFactor
  simp only [hT, hI, ↓reduceIte]
  cases p w <;> rfl

theorem singleSiteTrapFactor_of_trap_resource {inBase : Finset V} {π : DTColoring V}
    {b : DTVertex G → Bool} {p : DTVertex G → SinglePauli} {w : DTVertex G}
    (hT : w ∈ trapSet G π) (hI : w ∉ dtInputVerts G inBase) :
    singleSiteTrapFactor G inBase π b p w = if b w then 0 else 1 := by
  simp [singleSiteTrapFactor, hT, hI]

theorem singleSiteTrapFactor_nonneg (inBase : Finset V) (π : DTColoring V)
    (b : DTVertex G → Bool) (p : DTVertex G → SinglePauli) (w : DTVertex G) :
    0 ≤ singleSiteTrapFactor G inBase π b p w := by
  unfold singleSiteTrapFactor
  split_ifs
  · cases p w <;> norm_num
  · norm_num
  · norm_num
  · norm_num

theorem singleSiteTrapFactor_le_one (inBase : Finset V) (π : DTColoring V)
    (b : DTVertex G → Bool) (p : DTVertex G → SinglePauli) (w : DTVertex G) :
    singleSiteTrapFactor G inBase π b p w ≤ 1 := by
  unfold singleSiteTrapFactor
  split_ifs
  · cases p w <;> norm_num
  · norm_num
  · norm_num
  · norm_num

/-- **Encryption-averaged diagonalization**: for any fixed coloring `π` and valid error indices
`(b, p)` and `(b', p')`, averaging the trap-acceptance trace over all encryption parameters kills
all cross terms `(b, p) ≠ (b', p')` and produces `∏_w singleSiteTrapFactor G inBase π b p w`. -/
theorem dtErrorBasis_enc_avg_trace (inBase : Finset V) (π : DTColoring V)
    (inState : DTVertex G → Matrix Bool Bool ℂ) (hTr : ∀ w, (inState w).trace = 1)
    {b b' : DTVertex G → Bool} {p p' : DTVertex G → SinglePauli}
    (hbp : IsValidErrIdx G inBase b p) (hbp' : IsValidErrIdx G inBase b' p') :
    ((Fintype.card (TrapEncParams G) : ℂ)⁻¹) *
      ∑ enc : TrapEncParams G,
        (trapAcceptEffect G inBase π enc *
          (czGraphUnitary (dottedTripleGraph G) *
            (dtErrorBasis G inBase b p * dtInitState G inBase π enc inState *
              (dtErrorBasis G inBase b' p')ᴴ) *
            czGraphUnitary (dottedTripleGraph G))).trace =
      if b = b' ∧ p = p' then
        ((∏ w : DTVertex G, singleSiteTrapFactor G inBase π b p w : ℝ) : ℂ)
      else 0 := by
  have htrace_step (enc : TrapEncParams G) :
      (trapAcceptEffect G inBase π enc *
          (czGraphUnitary (dottedTripleGraph G) *
            (dtErrorBasis G inBase b p * dtInitState G inBase π enc inState *
              (dtErrorBasis G inBase b' p')ᴴ) *
            czGraphUnitary (dottedTripleGraph G))).trace =
        ∏ w : DTVertex G,
          ((if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1) *
            (if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w)) *
            (if w ∈ dtInputVerts G inBase then
              if w ∈ trapSet G π then trapBaseProj G inBase enc w
              else (pauliXBit (enc.otpX w) * pauliZBit (enc.otpZ w)) * inState w *
                (pauliXBit (enc.otpX w) * pauliZBit (enc.otpZ w))ᴴ
             else ketPlusProj 0) *
            (if w ∈ dtInputVerts G inBase then singlePauliMat (p' w)
              else pauliZBit (b' w))).trace := by
    rw [trapAcceptEffect, trace_conj_czGraph_cancel, dtErrorBasis, dtErrorBasis, dtInitState,
      tensorOp_conjTranspose]
    have hHerm : (fun w => (if w ∈ dtInputVerts G inBase then singlePauliMat (p' w)
        else pauliZBit (b' w))ᴴ) =
        fun w => if w ∈ dtInputVerts G inBase then singlePauliMat (p' w) else pauliZBit (b' w) := by
      funext w
      by_cases hw : w ∈ dtInputVerts G inBase
      · simp only [hw, ↓reduceIte]; exact (singlePauliMat_isHermitian _).eq
      · simp only [hw, ↓reduceIte]; exact (pauliZBit_isHermitian _).eq
    rw [hHerm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tensorOp_mul, tensorOp_mul, tensorOp_mul,
      tensorOp_trace]
  simp_rw [htrace_step]
  let siteEnc := Bool × Bool × Bool × Fin 8
  let eqEnc : TrapEncParams G ≃ (DTVertex G → siteEnc) :=
    { toFun := fun enc w => (enc.otpX w, enc.otpZ w, enc.trapFlip w, enc.trapAngle w)
      invFun := fun f =>
        ⟨fun w => (f w).1, fun w => (f w).2.1, fun w => (f w).2.2.1, fun w => (f w).2.2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hcardEnc : (Fintype.card (TrapEncParams G) : ℂ) =
      ∏ _w : DTVertex G, (Fintype.card siteEnc : ℂ) := by
    rw [Fintype.card_congr eqEnc, Fintype.card_fun, Nat.cast_pow, Finset.prod_const,
      Finset.card_univ]
  have hfactor :
      ((Fintype.card (TrapEncParams G) : ℂ)⁻¹) *
        ∑ enc : TrapEncParams G,
          ∏ w : DTVertex G,
            ((if w ∈ trapSet G π then trapBaseProj G inBase enc w else 1) *
              (if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w)) *
              (if w ∈ dtInputVerts G inBase then
                if w ∈ trapSet G π then trapBaseProj G inBase enc w
                else (pauliXBit (enc.otpX w) * pauliZBit (enc.otpZ w)) * inState w *
                  (pauliXBit (enc.otpX w) * pauliZBit (enc.otpZ w))ᴴ
               else ketPlusProj 0) *
              (if w ∈ dtInputVerts G inBase then singlePauliMat (p' w)
                else pauliZBit (b' w))).trace =
      ∏ w : DTVertex G,
        ((Fintype.card siteEnc : ℂ)⁻¹) *
          ∑ se : siteEnc,
            ((if w ∈ trapSet G π then
                if w ∈ dtInputVerts G inBase then
                  ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0)
                else ketPlusProj 0
              else 1) *
              (if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w)) *
              (if w ∈ dtInputVerts G inBase then
                if w ∈ trapSet G π then
                  ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0)
                else (pauliXBit se.1 * pauliZBit se.2.1) * inState w *
                  (pauliXBit se.1 * pauliZBit se.2.1)ᴴ
               else ketPlusProj 0) *
              (if w ∈ dtInputVerts G inBase then singlePauliMat (p' w)
                else pauliZBit (b' w))).trace := by
    rw [hcardEnc, ← Finset.prod_inv_distrib, ← Equiv.sum_comp eqEnc.symm]
    have hps := (Fintype.prod_sum fun (w : DTVertex G) (se : siteEnc) =>
      ((if w ∈ trapSet G π then
          if w ∈ dtInputVerts G inBase then
            ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0)
          else ketPlusProj 0
        else 1) *
        (if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w)) *
        (if w ∈ dtInputVerts G inBase then
          if w ∈ trapSet G π then
            ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0)
          else (pauliXBit se.1 * pauliZBit se.2.1) * inState w *
            (pauliXBit se.1 * pauliZBit se.2.1)ᴴ
         else ketPlusProj 0) *
        (if w ∈ dtInputVerts G inBase then singlePauliMat (p' w) else pauliZBit (b' w))).trace).symm
    change (∏ _w : DTVertex G, (Fintype.card siteEnc : ℂ)⁻¹) * _ = _
    have hsum_simp :
        (∑ x : DTVertex G → siteEnc, ∏ w : DTVertex G,
          ((if w ∈ trapSet G π then trapBaseProj G inBase (eqEnc.symm x) w else 1) *
            (if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w)) *
            (if w ∈ dtInputVerts G inBase then
              if w ∈ trapSet G π then trapBaseProj G inBase (eqEnc.symm x) w
              else (pauliXBit ((eqEnc.symm x).otpX w) * pauliZBit ((eqEnc.symm x).otpZ w)) *
                inState w *
                (pauliXBit ((eqEnc.symm x).otpX w) * pauliZBit ((eqEnc.symm x).otpZ w))ᴴ
             else ketPlusProj 0) *
            (if w ∈ dtInputVerts G inBase then singlePauliMat (p' w)
              else pauliZBit (b' w))).trace) =
        ∏ w : DTVertex G, ∑ se : siteEnc,
          ((if w ∈ trapSet G π then
              if w ∈ dtInputVerts G inBase then
                ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0)
              else ketPlusProj 0
            else 1) *
            (if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w)) *
            (if w ∈ dtInputVerts G inBase then
              if w ∈ trapSet G π then
                ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0)
              else (pauliXBit se.1 * pauliZBit se.2.1) * inState w *
                (pauliXBit se.1 * pauliZBit se.2.1)ᴴ
             else ketPlusProj 0) *
            (if w ∈ dtInputVerts G inBase then singlePauliMat (p' w)
              else pauliZBit (b' w))).trace := by
      rw [← hps]
      refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun w _ => ?_
      by_cases hwI : w ∈ dtInputVerts G inBase <;> simp [trapBaseProj, eqEnc, hwI]
    rw [hsum_simp, ← Finset.prod_mul_distrib]
  rw [hfactor]
  have hsite (w : DTVertex G) :
      ((Fintype.card siteEnc : ℂ)⁻¹) *
        ∑ se : siteEnc,
          ((if w ∈ trapSet G π then
              if w ∈ dtInputVerts G inBase then
                ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0)
              else ketPlusProj 0
            else 1) *
            (if w ∈ dtInputVerts G inBase then singlePauliMat (p w) else pauliZBit (b w)) *
            (if w ∈ dtInputVerts G inBase then
              if w ∈ trapSet G π then
                ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0)
              else (pauliXBit se.1 * pauliZBit se.2.1) * inState w *
                (pauliXBit se.1 * pauliZBit se.2.1)ᴴ
             else ketPlusProj 0) *
            (if w ∈ dtInputVerts G inBase then singlePauliMat (p' w) else pauliZBit (b' w))).trace =
      if b w = b' w ∧ p w = p' w then (singleSiteTrapFactor G inBase π b p w : ℂ) else 0 := by
    have hcardS : (Fintype.card siteEnc : ℂ) = 64 := by
      simp [siteEnc]
    rw [hcardS]
    by_cases hwI : w ∈ dtInputVerts G inBase
    · have hb : b w = false := hbp.1 w hwI
      have hb' : b' w = false := hbp'.1 w hwI
      simp only [hwI, ↓reduceIte, hb, hb', true_and]
      by_cases hwT : w ∈ trapSet G π
      · simp only [hwT, ↓reduceIte, singleSiteTrapFactor]
        have hsum_eq :
            ∑ se : siteEnc,
                (ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0) *
                  singlePauliMat (p w) *
                  ketPlusProj (bfkAngle se.2.2.2 + if se.2.2.1 then Real.pi else 0) *
                  singlePauliMat (p' w)).trace =
              4 * ∑ r : Bool, ∑ ℓ : Fin 8,
                (ketPlusProj (bfkAngle ℓ + if r then Real.pi else 0) *
                  singlePauliMat (p w) *
                  ketPlusProj (bfkAngle ℓ + if r then Real.pi else 0) *
                  singlePauliMat (p' w)).trace := by
          simp only [siteEnc, Fintype.sum_prod_type, Fintype.sum_bool]
          ring
        rw [hsum_eq, ← mul_assoc, show (64 : ℂ)⁻¹ * 4 = (16 : ℂ)⁻¹ by norm_num,
          singleQubit_inputTrap_avg]
        by_cases hp : p w = p' w
        · simp only [hp, ↓reduceIte, hwI]
          cases p' w <;> norm_num
        · simp [hp]
      · simp only [hwT, ↓reduceIte, singleSiteTrapFactor, Matrix.one_mul]
        have hsum_eq :
            ∑ se : siteEnc,
                (singlePauliMat (p w) *
                  ((pauliXBit se.1 * pauliZBit se.2.1) * inState w *
                    (pauliXBit se.1 * pauliZBit se.2.1)ᴴ) *
                  singlePauliMat (p' w)).trace =
              16 * (singlePauliMat (p w) *
                (∑ a : Bool, ∑ b : Bool,
                  (pauliXBit a * pauliZBit b) * inState w * (pauliXBit a * pauliZBit b)ᴴ) *
                singlePauliMat (p' w)).trace := by
          simp only [siteEnc, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
            Matrix.mul_sum, Matrix.sum_mul, trace_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          norm_num
        have htwirl :
            ∑ a : Bool, ∑ b : Bool,
              (pauliXBit a * pauliZBit b) * inState w * (pauliXBit a * pauliZBit b)ᴴ =
              (2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by
          have hq := singleQubit_qotp_avg (inState w)
          rw [hTr w, mul_one] at hq
          have h4 := congrArg (fun M => (4 : ℂ) • M) hq
          simp only [smul_smul] at h4
          rw [show (4 : ℂ) * 4⁻¹ = 1 by norm_num, one_smul,
            show (4 : ℂ) * 2⁻¹ = 2 by norm_num] at h4
          exact h4
        rw [hsum_eq, htwirl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul,
          smul_eq_mul, trace_singlePauliMat_mul]
        split_ifs <;> norm_num
    · have hp : p w = .I := hbp.2 w hwI
      have hp' : p' w = .I := hbp'.2 w hwI
      simp only [hwI, ↓reduceIte, hp, hp', and_true, singleSiteTrapFactor]
      have hconst (c : ℂ) : (64 : ℂ)⁻¹ * ∑ _se : siteEnc, c = c := by
        simp only [Finset.sum_const, Finset.card_univ, hcardS, nsmul_eq_mul]
        ring
      rw [hconst]
      by_cases hwT : w ∈ trapSet G π
      · simp only [hwT, ↓reduceIte]
        cases hbw : b w <;> cases hbw' : b' w
        · have h := trace_ketPlusProj_pauli_ketPlusProj_pauli 0 .I .I
          rw [trace_ketPlusProj_singlePauliMat, singlePauliMat_I, Matrix.mul_one,
            Matrix.mul_one] at h
          simpa using h
        · have h := trace_ketPlusProj_pauli_ketPlusProj_pauli 0 .I .Z
          rw [trace_ketPlusProj_singlePauliMat, trace_ketPlusProj_singlePauliMat,
            singlePauliMat_I, singlePauliMat_Z, Matrix.mul_one] at h
          simpa using h
        · have h := trace_ketPlusProj_pauli_ketPlusProj_pauli 0 .Z .I
          rw [trace_ketPlusProj_singlePauliMat, trace_ketPlusProj_singlePauliMat,
            singlePauliMat_I, singlePauliMat_Z, Matrix.mul_one] at h
          simpa using h
        · have h := trace_ketPlusProj_pauli_ketPlusProj_pauli 0 .Z .Z
          rw [trace_ketPlusProj_singlePauliMat, singlePauliMat_Z] at h
          simpa using h
      · simp only [hwT, ↓reduceIte, Matrix.one_mul]
        cases hbw : b w <;> cases hbw' : b' w
        · simpa using (isDensityMatrix_ketPlusProj 0).trace_eq_one
        · simpa [singlePauliMat_Z] using trace_ketPlusProj_singlePauliMat 0 .Z
        · rw [pauliZBit_false, pauliZBit_true, Matrix.mul_one, trace_mul_comm]
          simpa [singlePauliMat_Z] using trace_ketPlusProj_singlePauliMat 0 .Z
        · rw [pauliZBit_true, trace_mul_cycle, pauliZ_mul_self, Matrix.one_mul]
          simpa using (isDensityMatrix_ketPlusProj 0).trace_eq_one
  simp_rw [hsite]
  by_cases heq : b = b' ∧ p = p'
  · obtain ⟨rfl, rfl⟩ := heq
    simp [Complex.ofReal_prod]
  · rw [ite_eq_right heq]
    have hex : ∃ w : DTVertex G, ¬ (b w = b' w ∧ p w = p' w) := by
      by_contra hall
      push Not at hall
      exact heq ⟨funext fun w => (hall w).1, funext fun w => (hall w).2⟩
    obtain ⟨w, hw⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ w) (ite_eq_right hw)

private theorem prod_real_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) : ∏ a ∈ s, f a ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hs1 : ∏ x ∈ s, f x ≤ 1 :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

/-- **Per-error coloring expectation bound (`≤ 8/9`)**: for any non-trivial valid error index
`(b, p) ≠ (0, I)`, the uniform average over all colorings `π : DTColoring V` of the trap survival
product `∏_w singleSiteTrapFactor G inBase π b p w` is at most `8/9`. -/
theorem dt_error_coloring_avg_le_eight_ninths (inBase : Finset V)
    {b : DTVertex G → Bool} {p : DTVertex G → SinglePauli}
    (hvalid : IsValidErrIdx G inBase b p)
    (hne : (b, p) ≠ trivialErrIdx G) :
    ((Fintype.card (DTColoring V) : ℝ)⁻¹) *
      ∑ π : DTColoring V, ∏ w : DTVertex G, singleSiteTrapFactor G inBase π b p w ≤ 8 / 9 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (DTColoring V) : ℝ) := by positivity
  have hex : (∃ w₀ ∉ dtInputVerts G inBase, b w₀ = true) ∨
      (∃ w₀ ∈ dtInputVerts G inBase, p w₀ ≠ .I) := by
    by_contra hnone
    push Not at hnone
    obtain ⟨hres, hin⟩ := hnone
    apply hne
    ext w
    · by_cases hw : w ∈ dtInputVerts G inBase
      · exact hvalid.1 w hw
      · exact Bool.eq_false_iff.mpr (hres w hw)
    · by_cases hw : w ∈ dtInputVerts G inBase
      · exact hin w hw
      · exact hvalid.2 w hw
  have hprod_le_site (π : DTColoring V) (w₀ : DTVertex G) :
      ∏ w : DTVertex G, singleSiteTrapFactor G inBase π b p w ≤
        singleSiteTrapFactor G inBase π b p w₀ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
    have hrest_le : ∏ w ∈ Finset.univ.erase w₀, singleSiteTrapFactor G inBase π b p w ≤ 1 :=
      prod_real_le_one _ _ (fun w _ => singleSiteTrapFactor_nonneg G inBase π b p w)
        (fun w _ => singleSiteTrapFactor_le_one G inBase π b p w)
    have hw0_nonneg := singleSiteTrapFactor_nonneg G inBase π b p w₀
    nlinarith
  rcases hex with ⟨w₀, hw₀I, hbw₀⟩ | ⟨w₀, hw₀I, hpw₀⟩
  · have hsum_le :
        ∑ π : DTColoring V, ∏ w : DTVertex G, singleSiteTrapFactor G inBase π b p w ≤
          ∑ π : DTColoring V, if dtNodeRole (G := G) π w₀ = .T then (0 : ℝ) else 1 := by
      refine Finset.sum_le_sum fun π _ => (hprod_le_site π w₀).trans ?_
      unfold singleSiteTrapFactor
      by_cases hT : w₀ ∈ trapSet G π
      · have hrole : dtNodeRole (G := G) π w₀ = .T := (mem_trapSet_iff G π w₀).mp hT
        simp [hT, hw₀I, hbw₀, hrole]
      · have hrole : dtNodeRole (G := G) π w₀ ≠ .T := by
          rwa [mem_trapSet_iff] at hT
        simp [hT, hrole]
    have hcount_not_T :
        ∑ π : DTColoring V, (if dtNodeRole (G := G) π w₀ = .T then (0 : ℝ) else 1) =
          (Fintype.card (DTColoring V) : ℝ) -
            ((Finset.univ.filter fun π : DTColoring V =>
              dtNodeRole (G := G) π w₀ = .T).card : ℝ) := by
      have h1 : ∀ π : DTColoring V,
          (if dtNodeRole (G := G) π w₀ = .T then (0 : ℝ) else 1) =
            1 - (if dtNodeRole (G := G) π w₀ = .T then (1 : ℝ) else 0) := by
        intro π; split_ifs <;> norm_num
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Finset.sum_boole]
    have htrap_ge :
        ((Finset.univ.filter fun π : DTColoring V =>
            dtNodeRole (G := G) π w₀ = .T).card : ℝ) ≥
          (Fintype.card (DTColoring V) : ℝ) / 9 := by
      cases w₀ with
      | inl q =>
        have h3 : ((Finset.univ.filter fun π : DTColoring V =>
            dtNodeRole (G := G) π (.inl q) = .T).card : ℝ) * 3 =
            (Fintype.card (DTColoring V) : ℝ) := by
          exact_mod_cast dt_primary_trap_prob G q.1 q.2
        linarith
      | inr e =>
        have h9 : ((Finset.univ.filter fun π : DTColoring V =>
            dtNodeRole (G := G) π (.inr e) = .T).card : ℝ) * 9 =
            (Fintype.card (DTColoring V) : ℝ) := by
          exact_mod_cast dt_added_trap_prob G e
        linarith
    calc ((Fintype.card (DTColoring V) : ℝ)⁻¹) *
          ∑ π : DTColoring V, ∏ w : DTVertex G, singleSiteTrapFactor G inBase π b p w
        ≤ ((Fintype.card (DTColoring V) : ℝ)⁻¹) *
            ((Fintype.card (DTColoring V) : ℝ) - (Fintype.card (DTColoring V) : ℝ) / 9) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = 8 / 9 := by field_simp [hcard_pos.ne']; ring
  · cases hw₀_eq : w₀ with
    | inr e =>
      exact absurd (hw₀_eq ▸ hw₀I) (not_mem_dtInputVerts_inr G inBase e)
    | inl q =>
      have hsum_le :
          ∑ π : DTColoring V, ∏ w : DTVertex G, singleSiteTrapFactor G inBase π b p w ≤
            ∑ π : DTColoring V,
              if dtNodeRole (G := G) π (.inl q) = .T then (1 / 2 : ℝ) else 1 := by
        refine Finset.sum_le_sum fun π _ => (hprod_le_site π (.inl q)).trans ?_
        unfold singleSiteTrapFactor
        have hqI : (Sum.inl q : DTVertex G) ∈ dtInputVerts G inBase := hw₀_eq ▸ hw₀I
        have hpq : p (.inl q) ≠ .I := hw₀_eq ▸ hpw₀
        by_cases hT : (Sum.inl q : DTVertex G) ∈ trapSet G π
        · have hrole : dtNodeRole (G := G) π (.inl q) = .T := (mem_trapSet_iff G π _).mp hT
          simp only [hT, hqI, ↓reduceIte, hrole]
          cases hpc : p (.inl q)
          · exact absurd hpc hpq
          · norm_num
          · norm_num
          · norm_num
        · have hrole : dtNodeRole (G := G) π (.inl q) ≠ .T := by
            rwa [mem_trapSet_iff] at hT
          rw [dtNodeRole_inl] at hrole
          simp [hT, hrole]
      have hcount :
          ∑ π : DTColoring V, (if dtNodeRole (G := G) π (.inl q) = .T then (1 / 2 : ℝ) else 1) =
            (Fintype.card (DTColoring V) : ℝ) -
              (1 / 2 : ℝ) * ((Finset.univ.filter fun π : DTColoring V =>
                dtNodeRole (G := G) π (.inl q) = .T).card : ℝ) := by
        have h1 : ∀ π : DTColoring V,
            (if dtNodeRole (G := G) π (.inl q) = .T then (1 / 2 : ℝ) else 1) =
              1 - (1 / 2 : ℝ) * (if dtNodeRole (G := G) π (.inl q) = .T then (1 : ℝ) else 0) := by
          intro π; split_ifs <;> norm_num
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, Finset.sum_boole]
      have h3 : ((Finset.univ.filter fun π : DTColoring V =>
          dtNodeRole (G := G) π (.inl q) = .T).card : ℝ) * 3 =
          (Fintype.card (DTColoring V) : ℝ) := by
        exact_mod_cast dt_primary_trap_prob G q.1 q.2
      calc ((Fintype.card (DTColoring V) : ℝ)⁻¹) *
            ∑ π : DTColoring V, ∏ w : DTVertex G, singleSiteTrapFactor G inBase π b p w
          ≤ ((Fintype.card (DTColoring V) : ℝ)⁻¹) *
              ((Fintype.card (DTColoring V) : ℝ) -
                (1 / 2 : ℝ) * ((Fintype.card (DTColoring V) : ℝ) / 3)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
        _ = 5 / 6 := by field_simp [hcard_pos.ne']; ring
        _ ≤ 8 / 9 := by norm_num

end Protocol1Setup2

end Papers.arxiv_2506_21988
