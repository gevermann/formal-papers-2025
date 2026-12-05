module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Cycle

import Mathlib.Tactic.FinCases

/-!
# Directed Eulerian Cycles, Permutation Lists, and In-Arborescence Counts

Combinatorial foundations for directed Eulerian circuits and cycles on finite directed multigraphs
(`DirectedMultigraph`): closed directed edge walks (`IsClosedEdgeWalk`), directed Eulerian
circuits and cycles (`DirEulerianCircuit`, `DirEulerianCycle`, `dirEc`), starting-edge
normalization (`dirEulerianCycleEquivStartWith`), ordered duplicate-free vertex outgoing edge
lists (`PermList`), and rooted in-arborescence counts (`inArborescenceCount`) linked to principal
minors of `DirectedMultigraph.outLaplacianMatrix`.

## Main declarations

* `IsClosedEdgeWalk`, `isClosedEdgeWalk_def`, `isClosedEdgeWalk_rotate`,
  `isClosedEdgeWalk_iff_getElem`, `isClosedEdgeWalk_iff_isChain`: closed edge walks on directed
  multigraphs.
* `DirEulerianCircuit`, `DirEulerianCycle`, `dirEc`, `dirEc_def`,
  `dirEulerianCycleEquivStartWith`, `dirEc_eq_card_startWith`, `card_dirEulerianCircuit_eq`:
  directed Eulerian circuits, cyclic equivalence classes, and starting-edge normalization.
* `PermList`, `permListEquivFinEquiv`, `card_permList`: ordered permutations of finite sets.
* `outdeg_pos_of_connected`, `inArborescenceCount`, `inArborescenceCount_def`,
  `inArborescenceCount_eq_card_subtype`, `inArborescenceCount_eq_det_outLaplacianMatrix`:
  positive out-degree criterion and determinantal formula for rooted in-arborescences.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 2.3: setup for the BEST theorem, `inArborescenceCount`, and
  `inArborescenceCount_eq_det_outLaplacianMatrix`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2502_02915

private theorem list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

/-! ### Closed Edge Walks, Directed Eulerian Circuits, and Cycles -/

section DirectedEulerian

variable {V E : Type*}

/-- A list of directed edges `cs` forms a closed directed walk in `D` if each consecutive pair
satisfies `D.tgt cs[i] = D.src cs[(i + 1) % cs.length]`. -/
@[expose] def IsClosedEdgeWalk (D : DirectedMultigraph V E) (cs : List E) : Prop :=
  ∀ i : Fin cs.length,
    D.tgt (cs[i.1]'i.2) = D.src (cs[(i.1 + 1) % cs.length]'(Nat.mod_lt _ (Fin.pos i)))

/-- Definitional characterization of `IsClosedEdgeWalk`. -/
theorem isClosedEdgeWalk_def (D : DirectedMultigraph V E) (cs : List E) :
    IsClosedEdgeWalk D cs ↔
      ∀ i : Fin cs.length,
        D.tgt (cs[i.1]'i.2) = D.src (cs[(i.1 + 1) % cs.length]'(Nat.mod_lt _ (Fin.pos i))) :=
  Iff.rfl

/-- The empty edge list is vacuously a closed edge walk. -/
@[simp] theorem isClosedEdgeWalk_nil (D : DirectedMultigraph V E) : IsClosedEdgeWalk D [] :=
  fun i ↦ Fin.elim0 i

/-- A single edge `e` forms a closed walk if and only if it is a loop. -/
@[simp] theorem isClosedEdgeWalk_singleton (D : DirectedMultigraph V E) (e : E) :
    IsClosedEdgeWalk D [e] ↔ D.tgt e = D.src e :=
  ⟨fun h ↦ by simpa using h ⟨0, by simp⟩, fun h i ↦ by fin_cases i; simpa using h⟩

private theorem isClosedEdgeWalk_rotate_of {D : DirectedMultigraph V E} {cs : List E}
    (h : IsClosedEdgeWalk D cs) (k : ℕ) : IsClosedEdgeWalk D (cs.rotate k) := fun i ↦ by
  have hlen : (cs.rotate k).length = cs.length := List.length_rotate cs k
  have hstep := h ⟨(i.1 + k) % cs.length, Nat.mod_lt _ (hlen ▸ Fin.pos i)⟩
  have hidx : ((i.1 + 1) % (cs.rotate k).length + k) % cs.length =
      ((i.1 + k) % cs.length + 1) % cs.length := by
    rw [congrArg ((i.1 + 1) % ·) hlen, Nat.mod_add_mod, Nat.add_right_comm, ← Nat.mod_add_mod]
  rw [List.getElem_rotate, List.getElem_rotate]
  exact hstep.trans (congrArg D.src (list_getElem_congr _ _ hidx.symm))

/-- Cyclic rotation preserves closed edge walks. -/
@[simp] theorem isClosedEdgeWalk_rotate (D : DirectedMultigraph V E) (cs : List E) (k : ℕ) :
    IsClosedEdgeWalk D (cs.rotate k) ↔ IsClosedEdgeWalk D cs := by
  refine ⟨fun h ↦ ?_, fun h ↦ isClosedEdgeWalk_rotate_of h k⟩
  rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
  · cases List.eq_nil_of_length_eq_zero h0; exact isClosedEdgeWalk_nil D
  · have hdiv := Nat.div_add_mod k cs.length; have hlt := Nat.mod_lt k hpos
    have hsum : k + (cs.length - k % cs.length) = cs.length * (k / cs.length + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hrot : (cs.rotate k).rotate (cs.length - k % cs.length) = cs := by
      rw [List.rotate_rotate, ← List.rotate_mod, hsum, Nat.mul_mod_right, List.rotate_zero]
    exact hrot ▸ isClosedEdgeWalk_rotate_of h (cs.length - k % cs.length)

/-- Characterization of `IsClosedEdgeWalk` for a nonempty list via consecutive steps and
wraparound from last to first edge. -/
theorem isClosedEdgeWalk_iff_getElem {D : DirectedMultigraph V E} {cs : List E} (hne : cs ≠ []) :
    IsClosedEdgeWalk D cs ↔
      (∀ (i : ℕ) (hi : i + 1 < cs.length),
        D.tgt (cs[i]'(Nat.lt_of_succ_lt hi)) = D.src cs[i + 1]) ∧
        D.tgt (cs.getLast hne) = D.src (cs.head hne) := by
  have hpos := List.length_pos_of_ne_nil hne
  refine ⟨fun h ↦ ⟨fun i hi ↦ by simpa [Nat.mod_eq_of_lt hi] using h ⟨i, Nat.lt_of_succ_lt hi⟩,
    by rw [List.getLast_eq_getElem, List.head_eq_getElem]
       have hmod : (cs.length - 1 + 1) % cs.length = 0 := by
         rw [Nat.sub_add_cancel hpos, Nat.mod_self]
       simpa [hmod] using h ⟨cs.length - 1, Nat.sub_lt hpos Nat.one_pos⟩⟩,
    fun ⟨hconsec, hwrap⟩ ⟨i, hi⟩ ↦ ?_⟩
  by_cases hi1 : i + 1 < cs.length
  · simpa [Nat.mod_eq_of_lt hi1] using hconsec i hi1
  · have hieq : i = cs.length - 1 := by omega
    have hmod : (i + 1) % cs.length = 0 := by rw [hieq, Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at hwrap
    exact (congrArg D.tgt (list_getElem_congr _ _ hieq)).trans
      (hwrap.trans (congrArg D.src (list_getElem_congr _ _ hmod.symm)))

/-- Equivalence between `IsClosedEdgeWalk` on a nonempty cons list and `List.IsChain`. -/
theorem isClosedEdgeWalk_iff_isChain (D : DirectedMultigraph V E) (a : E) (tl : List E) :
    IsClosedEdgeWalk D (a :: tl) ↔
      List.IsChain (fun e₁ e₂ ↦ D.tgt e₁ = D.src e₂) (a :: tl ++ [a]) := by
  rw [isClosedEdgeWalk_iff_getElem (List.cons_ne_nil a tl), List.isChain_iff_getElem]
  have hlen : (a :: tl ++ [a]).length = tl.length + 2 := by simp
  refine ⟨fun ⟨hconsec, hwrap⟩ i hi ↦ ?_, fun hchain ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · have hi' : i + 1 < tl.length + 2 := hlen ▸ hi
    by_cases hilt : i + 1 < (a :: tl).length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hilt), List.getElem_append_left hilt]
      exact hconsec i hilt
    · have hieq : i = tl.length := by simp only [List.length_cons] at hilt; omega
      have h1 : (a :: tl ++ [a])[i]'(Nat.lt_of_succ_lt hi) =
          (a :: tl).getLast (List.cons_ne_nil a tl) := by
        rw [List.getElem_append_left (by simp [hieq]), List.getLast_eq_getElem]
        exact list_getElem_congr _ _ (by simp [hieq])
      have h2 : (a :: tl ++ [a])[i + 1]'hi = a := by
        rw [List.getElem_append_right (by simp [hieq])]; simp [hieq]
      rw [h1, h2]; simpa using hwrap
  · have hc := hchain i (by simp only [List.length_cons] at hi; omega)
    rwa [List.getElem_append_left (Nat.lt_of_succ_lt hi), List.getElem_append_left hi] at hc
  · have hc := hchain tl.length (by simp)
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)] at hc
    simp only [List.length_cons, List.getElem_singleton] at hc
    rw [List.getLast_eq_getElem, List.head_cons]
    exact (congrArg D.tgt (list_getElem_congr _ _ (by simp))).trans hc

/-- A directed Eulerian circuit on `D` is a closed directed walk traversing every edge of `D`
exactly once. -/
@[ext] structure DirEulerianCircuit (D : DirectedMultigraph V E) where
  /-- Ordered list of directed edges traversed by the circuit. -/
  edges : List E
  /-- Consecutive edges meet head-to-tail, wrapping from the last edge back to the first. -/
  isClosed : IsClosedEdgeWalk D edges
  /-- No edge is traversed more than once. -/
  nodup : edges.Nodup
  /-- Every edge of `D` appears in the circuit. -/
  mem_all : ∀ e : E, e ∈ edges

namespace DirEulerianCircuit

variable {D : DirectedMultigraph V E}

/-- A directed Eulerian circuit has length `Fintype.card E`. -/
theorem length_eq [Fintype E] (c : DirEulerianCircuit D) : c.edges.length = Fintype.card E := by
  classical
  have hfin : c.edges.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun e ↦ List.mem_toFinset.mpr (c.mem_all e)
  rw [← List.toFinset_card_of_nodup c.nodup, hfin, Finset.card_univ]

/-- The edge list of a directed Eulerian circuit is a permutation of `Finset.univ.toList`. -/
theorem perm_univ [Fintype E] (c : DirEulerianCircuit D) :
    List.Perm c.edges Finset.univ.toList := by
  classical
  exact (List.perm_ext_iff_of_nodup c.nodup (Finset.nodup_toList Finset.univ)).mpr
    fun e ↦ by simp [c.mem_all e]

/-- Rotating the edge list of a directed Eulerian circuit yields another circuit. -/
@[expose] def rotate (c : DirEulerianCircuit D) (k : ℕ) : DirEulerianCircuit D where
  edges := c.edges.rotate k
  isClosed := (isClosedEdgeWalk_rotate D c.edges k).mpr c.isClosed
  nodup := List.nodup_rotate.mpr c.nodup
  mem_all e := List.mem_rotate.mpr (c.mem_all e)

@[simp] theorem rotate_edges (c : DirEulerianCircuit D) (k : ℕ) :
    (c.rotate k).edges = c.edges.rotate k := rfl

end DirEulerianCircuit

instance instDecidableEqDirEulerianCircuit [DecidableEq E] (D : DirectedMultigraph V E) :
    DecidableEq (DirEulerianCircuit D) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.edges = c₂.edges)
    ⟨fun h ↦ DirEulerianCircuit.ext h, fun h ↦ congrArg DirEulerianCircuit.edges h⟩

instance instFintypeDirEulerianCircuit [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) : Fintype (DirEulerianCircuit D) :=
  let _ : DecidablePred (fun l : {l : List E // l.Nodup} ↦
      IsClosedEdgeWalk D l.1 ∧ ∀ e : E, e ∈ l.1) := fun l ↦
    inferInstanceAs (Decidable ((∀ i : Fin l.1.length, D.tgt (l.1[i.1]'i.2) =
      D.src (l.1[(i.1 + 1) % l.1.length]'(Nat.mod_lt _ (Fin.pos i)))) ∧ ∀ e : E, e ∈ l.1))
  Fintype.ofEquiv {l : {l : List E // l.Nodup} // IsClosedEdgeWalk D l.1 ∧ ∀ e : E, e ∈ l.1}
    { toFun := fun l ↦ ⟨l.1.1, l.2.1, l.1.2, l.2.2⟩
      invFun := fun c ↦ ⟨⟨c.edges, c.nodup⟩, c.isClosed, c.mem_all⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Cyclic rotation equivalence relation on directed Eulerian circuits. -/
@[expose] def dirEulerianCircuitSetoid (D : DirectedMultigraph V E) :
    Setoid (DirEulerianCircuit D) where
  r c₁ c₂ := c₁.edges ~r c₂.edges
  iseqv := ⟨fun c ↦ List.IsRotated.refl c.edges, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Directed Eulerian cycles of `D`: directed Eulerian circuits modulo cyclic rotation. -/
abbrev DirEulerianCycle (D : DirectedMultigraph V E) : Type _ :=
  Quotient (dirEulerianCircuitSetoid D)

instance instDecidableRelDirEulerianCircuitSetoid [DecidableEq E] (D : DirectedMultigraph V E) :
    DecidableRel (dirEulerianCircuitSetoid D).r :=
  fun c₁ c₂ ↦ List.isRotatedDecidable c₁.edges c₂.edges

instance instDecidableEqDirEulerianCycle [DecidableEq E] (D : DirectedMultigraph V E) :
    DecidableEq (DirEulerianCycle D) := Quotient.decidableEq

instance instFintypeDirEulerianCycle [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) : Fintype (DirEulerianCycle D) :=
  Quotient.fintype (dirEulerianCircuitSetoid D)

/-- Number of directed Eulerian cycles on `D`. -/
@[expose] def dirEc [Fintype E] [DecidableEq V] [DecidableEq E] (D : DirectedMultigraph V E) : ℕ :=
  Fintype.card (DirEulerianCycle D)

/-- Definitional expansion of `dirEc`. -/
theorem dirEc_def [Fintype E] [DecidableEq V] [DecidableEq E] (D : DirectedMultigraph V E) :
    dirEc D = Fintype.card (DirEulerianCycle D) := rfl

/-- Bijection between directed Eulerian cycles on `D` and directed Eulerian circuits whose first
edge is a fixed edge `e₀`. -/
def dirEulerianCycleEquivStartWith [DecidableEq E] (D : DirectedMultigraph V E) (e₀ : E) :
    DirEulerianCycle D ≃ {c : DirEulerianCircuit D // c.edges.head? = some e₀} where
  toFun := Quotient.lift
    (fun c ↦ ⟨c.rotate (c.edges.idxOf e₀), by
      have hidx := List.idxOf_lt_length_of_mem (c.mem_all e₀)
      rw [DirEulerianCircuit.rotate_edges, List.head?_rotate hidx, List.getElem?_eq_getElem hidx,
        List.getElem_idxOf hidx]⟩)
    (fun c₁ c₂ ⟨r, hr⟩ ↦ by
      apply Subtype.ext; apply DirEulerianCircuit.ext; simp only [DirEulerianCircuit.rotate_edges]
      have hidx₁ := List.idxOf_lt_length_of_mem (c₁.mem_all e₀)
      have hidx₂ := List.idxOf_lt_length_of_mem (c₂.mem_all e₀)
      have hpos := List.length_pos_of_ne_nil (List.ne_nil_of_mem (c₁.mem_all e₀))
      have hhead₂ : (c₁.edges.rotate (r + c₂.edges.idxOf e₀)).head? = some e₀ := by
        rw [← List.rotate_rotate, hr, List.head?_rotate hidx₂,
          List.getElem?_eq_getElem hidx₂, List.getElem_idxOf hidx₂]
      have hmod_lt := Nat.mod_lt (r + c₂.edges.idxOf e₀) hpos
      rw [← List.rotate_mod _ (r + c₂.edges.idxOf e₀), List.head?_rotate hmod_lt,
        List.getElem?_eq_getElem hmod_lt, Option.some_inj] at hhead₂
      have heq_idx : (r + c₂.edges.idxOf e₀) % c₁.edges.length = c₁.edges.idxOf e₀ :=
        (c₁.nodup.getElem_inj_iff).mp (hhead₂.trans (List.getElem_idxOf hidx₁).symm)
      calc c₁.edges.rotate (c₁.edges.idxOf e₀)
          = c₁.edges.rotate ((r + c₂.edges.idxOf e₀) % c₁.edges.length) := by rw [heq_idx]
        _ = (c₁.edges.rotate r).rotate (c₂.edges.idxOf e₀) := by
            rw [List.rotate_mod, ← List.rotate_rotate]
        _ = c₂.edges.rotate (c₂.edges.idxOf e₀) := by rw [hr])
  invFun c := Quotient.mk (dirEulerianCircuitSetoid D) c.1
  left_inv q := Quotient.inductionOn q fun c ↦ Quotient.sound
    (List.IsRotated.forall c.edges (c.edges.idxOf e₀))
  right_inv c := by
    rcases c with ⟨c, hc⟩; apply Subtype.ext; apply DirEulerianCircuit.ext
    change (c.rotate (c.edges.idxOf e₀)).edges = c.edges
    cases he : c.edges with
    | nil => simp [he] at hc
    | cons hd tl =>
      have hhd : hd = e₀ := by simpa [he] using hc
      subst hhd; simp [DirEulerianCircuit.rotate_edges, he]

/-- For any fixed edge `e₀`, `dirEc D` equals the number of directed Eulerian circuits starting
with `e₀`. -/
theorem dirEc_eq_card_startWith [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) (e₀ : E) :
    dirEc D = Fintype.card {c : DirEulerianCircuit D // c.edges.head? = some e₀} :=
  Fintype.card_congr (dirEulerianCycleEquivStartWith D e₀)

/-- When `D` has at least one edge, the number of directed Eulerian circuits is `|E| * dirEc D`. -/
theorem card_dirEulerianCircuit_eq [Fintype E] [DecidableEq V] [DecidableEq E]
    (D : DirectedMultigraph V E) (hm : 1 ≤ Fintype.card E) :
    Fintype.card (DirEulerianCircuit D) = Fintype.card E * dirEc D := by
  let eEquiv :
      DirEulerianCircuit D ≃ Σ e : E, {c : DirEulerianCircuit D // c.edges.head? = some e} :=
    { toFun := fun c ↦
        have hne : c.edges ≠ [] := List.ne_nil_of_length_pos (by rw [c.length_eq]; omega)
        ⟨c.edges.head hne, ⟨c, List.head?_eq_some_head hne⟩⟩
      invFun := fun ⟨_, c⟩ ↦ c.1, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨e, c, hc⟩ ↦ by
        have hne : c.edges ≠ [] := List.ne_nil_of_length_pos (by rw [c.length_eq]; omega)
        have hhd : c.edges.head hne = e := by
          rw [← Option.some_inj, ← List.head?_eq_some_head hne, hc]
        cases hhd; rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sigma]
  simp_rw [← dirEc_eq_card_startWith D, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end DirectedEulerian

/-! ### Permutation Lists of Finite Sets -/

section PermList

variable {E : Type*}

/-- Ordered duplicate-free lists whose elements are precisely those of a finset `s`. -/
@[expose] def PermList (s : Finset E) : Type _ :=
  {l : List E // l.Nodup ∧ ∀ e, e ∈ l ↔ e ∈ s}

instance instDecidableEqPermList [DecidableEq E] (s : Finset E) : DecidableEq (PermList s) :=
  fun l₁ l₂ ↦ decidable_of_iff (l₁.1 = l₂.1)
    ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

instance instFintypePermList [Fintype E] [DecidableEq E] (s : Finset E) : Fintype (PermList s) :=
  let _ : DecidablePred (fun l : {l : List E // l.Nodup} ↦ ∀ e, e ∈ l.1 ↔ e ∈ s) := fun l ↦
    inferInstanceAs (Decidable (∀ e : E, e ∈ l.1 ↔ e ∈ s))
  Fintype.ofEquiv {l : {l : List E // l.Nodup} // ∀ e, e ∈ l.1 ↔ e ∈ s}
    { toFun := fun l ↦ ⟨l.1.1, l.1.2, l.2⟩, invFun := fun l ↦ ⟨⟨l.1, l.2.1⟩, l.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Every `l : PermList s` has length `s.card`. -/
theorem PermList.length_eq {s : Finset E} (l : PermList s) : l.1.length = s.card := by
  classical
  have hfin : l.1.toFinset = s := Finset.ext fun e ↦ by simpa using l.2.2 e
  rw [← List.toFinset_card_of_nodup l.2.1, hfin]

/-- Bijection between `PermList s` and bijections `Fin s.card ≃ s`. -/
noncomputable def permListEquivFinEquiv (s : Finset E) : PermList s ≃ (Fin s.card ≃ s) where
  toFun l :=
    let f : Fin s.card → s := fun i ↦
      ⟨l.1[i.1]'(i.2.trans_eq l.length_eq.symm), (l.2.2 _).mp (List.getElem_mem _)⟩
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ hij ↦ Fin.ext <| (l.2.1.getElem_inj_iff).mp (congrArg Subtype.val hij), by simp⟩)
  invFun e :=
    ⟨List.ofFn (fun i : Fin s.card ↦ (e i).1),
      List.nodup_ofFn.mpr (Subtype.val_injective.comp e.injective), fun x ↦ by
        simp only [List.mem_ofFn]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩
  left_inv l := Subtype.ext (List.ext_getElem (by simp [l.length_eq]) fun _ _ _ ↦ by simp)
  right_inv e := Equiv.ext fun _ ↦ Subtype.ext (by simp)

/-- The number of duplicate-free lists covering a finset `s` is `s.card !`. -/
theorem card_permList [Fintype E] [DecidableEq E] (s : Finset E) :
    Fintype.card (PermList s) = (s.card)! := by
  classical
  obtain ⟨e₀⟩ := Fintype.card_eq.mp (show Fintype.card (Fin s.card) = Fintype.card s by simp)
  rw [Fintype.card_congr (permListEquivFinEquiv s), Fintype.card_equiv e₀, Fintype.card_fin]

end PermList

/-! ### Connectivity, Out-Degrees, and In-Arborescence Counts -/

section BestSetup

variable {V E : Type*}

/-- In a connected balanced directed multigraph with at least one edge, every vertex has positive
out-degree. -/
theorem outdeg_pos_of_connected [Finite V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (hconn : (D.toGraph).Connected)
    (hm : 1 ≤ Fintype.card E) (hbal : ∀ v : V, D.outdeg v = D.indeg v) (v : V) :
    1 ≤ D.outdeg v := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hcard : Fintype.card V = 1
  · have huniq : ∀ u : V, u = v := fun u ↦
      ((Fintype.card_eq_one_iff.mp hcard).choose_spec u).trans
        ((Fintype.card_eq_one_iff.mp hcard).choose_spec v).symm
    have hsum := D.sum_outdeg_eq_card
    have heq : ∑ u : V, D.outdeg u = D.outdeg v :=
      Finset.sum_eq_single v (fun u _ huv ↦ absurd (huniq u) huv)
        (fun hv ↦ absurd (Finset.mem_univ v) hv)
    omega
  · have h1lt : 1 < Fintype.card V :=
      lt_of_le_of_ne (Fintype.card_pos_iff.mpr ⟨v⟩) (Ne.symm hcard)
    obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card h1lt v
    have hreach := hconn.reachable (Set.mem_univ v) (Set.mem_univ u)
    rw [Graph.reachable_def] at hreach; obtain ⟨_, ⟨p⟩⟩ := hreach
    cases p with
    | nil => exact absurd rfl huv
    | cons e h _ =>
      rw [DirectedMultigraph.toGraph_isLink] at h
      rcases h with ⟨hsrc, _⟩ | ⟨_, htgt⟩
      · exact Finset.card_pos.mpr ⟨e, (D.mem_outEdges v e).mpr hsrc⟩
      · rw [hbal v]; exact Finset.card_pos.mpr ⟨e, (D.mem_inEdges v e).mpr htgt⟩

/-- Number of `w`-rooted in-arborescences of `D`. -/
@[expose] noncomputable def inArborescenceCount [Fintype E] (D : DirectedMultigraph V E) (w : V) :
    ℕ :=
  (@Finset.filter _ (D.IsInArborescence w) (Classical.decPred _) Finset.univ).card

/-- Definitional expansion of `inArborescenceCount`. -/
theorem inArborescenceCount_def [Fintype E] (D : DirectedMultigraph V E) (w : V) :
    inArborescenceCount D w =
      (@Finset.filter _ (D.IsInArborescence w) (Classical.decPred _) Finset.univ).card := rfl

/-- `inArborescenceCount D w` equals the cardinality of the subtype of `w`-rooted
in-arborescences. -/
theorem inArborescenceCount_eq_card_subtype [Fintype E] (D : DirectedMultigraph V E) (w : V)
    [Fintype {T : Finset E // D.IsInArborescence w T}] :
    inArborescenceCount D w = Fintype.card {T : Finset E // D.IsInArborescence w T} :=
  (Fintype.card_of_subtype (@Finset.filter _ (D.IsInArborescence w) (Classical.decPred _)
    Finset.univ) (fun _ ↦ by simp)).symm

/-- `inArborescenceCount D w` equals the `(w, w)` principal minor of `D.outLaplacianMatrix` over
`ℤ` with unit weights. -/
theorem inArborescenceCount_eq_det_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (w : V) :
    (inArborescenceCount D w : ℤ) =
      ((D.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ w} ↦ x.1) (fun x : {v : V // v ≠ w} ↦ x.1)).det := by
  rw [inArborescenceCount_def, ← D.arborescenceWeightSum_one w,
    D.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum (fun _ ↦ (1 : ℤ)) w]

end BestSetup

end Papers.arxiv_2502_02915
