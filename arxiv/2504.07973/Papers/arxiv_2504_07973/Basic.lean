module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel A. N. Vargas, "Dynamical structure of AGM over finite fields with order congruent to
5 mod 8", arXiv:2504.07973 (submission-with-bbl.tex, 2025-03-25),
https://arxiv.org/abs/2504.07973. Original paper copyright (c) 2025 Daniel A. N. Vargas, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_07973/README.md. -/

public import PaperLib.Combinatorics.Digraph.AntiAut
public import Mathlib.Algebra.Field.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Foundations of AGM Directed Graphs, Backtrackability, and Canonical Jellyfish Models

This module sets up the canonical directed-graph, field-theoretic, and jellyfish-graph carriers for
the formalization of Daniel A. N. Vargas, *"Dynamical structure of AGM over finite fields with order
congruent to $5 \bmod 8$"* (arXiv:2504.07973):

1. **General digraph advanceability and backtrackability**:
   `Digraph.advSet`, `Digraph.advInfSet`, `Digraph.backSet`, `Digraph.backInfSet`, and
   `Digraph.cycSet`, chain characterizations `Digraph.mem_advSet_iff_exists_chain` /
   `Digraph.mem_backSet_iff_exists_chain`, stabilization criterion, isomorphism/anti-automorphism
   transfer, and the finite-digraph cycle characterization
   `Digraph.mem_advInfSet_iff_exists_descendant_in_cycle`.
2. **Canonical jellyfish digraph models and orbit-reversal involution**:
   `AGM.depthOneJellyfish` (depth-1 tentacles on `C × Bool`) and `AGM.depthTwoJellyfish` (depth-2
   Y-shaped tentacles on `C × Fin 4`), together with the general involutive orbit-reversing
   conjugation `AGM.orbitRevEquiv` giving `depthOneJellyfish σ ≃g depthOneJellyfish σ⁻¹` and
   `depthTwoJellyfish σ ≃g depthTwoJellyfish σ⁻¹` for any permutation `σ : Equiv.Perm C`.
3. **Nontrivial AGM nodes, ratio graph $G_K$, and nontrivial inheritance**:
   `AGM.nodeSet` ($S_K$), `AGM.Step`, `AGM.graph` ($F_K$), `AGM.advSet`, `AGM.advInfSet`,
   `AGM.advInfGraph` ($F_K^{\mathrm{adv}_\infty}$), `AGM.backSet`, `AGM.backInfSet`,
   `AGM.backInfGraph` ($F_K^{\mathrm{back}_\infty}$), `AGM.cycSet` ($S_K^{\mathrm{cyc}}$),
   `AGM.kSet` ($T_K$), `AGM.kStep`, `AGM.kGraph` ($G_K$), `AGM.kAdvSet`, `AGM.kAdvInfSet`,
   `AGM.kBackSet`, `AGM.kBackInfSet`, `AGM.kCycSet`, and `AGM.nontrivial_of_step_iff`.
4. **Finite-field quadratic and quartic residue helpers**:
   `AGM.IsFourthPower` and finite-field characterizations for $q \equiv 3 \pmod{4}$ and
   $q \equiv 5 \pmod{8}$ (e.g., $-1$ is a square but not a fourth power, and a product of two
   squares that is not a fourth power has exactly one fourth power).

## Main declarations

- `Digraph.advSet`, `Digraph.advInfSet`, `Digraph.backSet`, `Digraph.backInfSet`,
  `Digraph.cycSet`
- `Digraph.mem_advSet_iff_exists_chain`, `Digraph.mem_backSet_iff_exists_chain`,
  `Digraph.mem_advInfSet_iff_exists_descendant_in_cycle`
- `AGM.depthOneJellyfish`, `AGM.depthTwoJellyfish`, `AGM.orbitRevEquiv`,
  `AGM.depthOneJellyfishIsoInv`, `AGM.depthTwoJellyfishIsoInv`
- `AGM.nodeSet`, `AGM.Step`, `AGM.graph`, `AGM.advSet`, `AGM.advInfSet`, `AGM.advInfGraph`,
  `AGM.backSet`, `AGM.backInfSet`, `AGM.backInfGraph`, `AGM.cycSet`, `AGM.cycGraph`
- `AGM.kSet`, `AGM.kStep`, `AGM.kGraph`, `AGM.kAdvSet`, `AGM.kAdvInfSet`, `AGM.kBackSet`,
  `AGM.kBackInfSet`, `AGM.kCycSet`
- `AGM.nontrivial_of_step_iff`, `AGM.IsFourthPower`,
  `AGM.xor_isFourthPower_of_isSquare_of_not_isFourthPower_mul`

## Source correspondence

- Compiled TeX source (`submission-with-bbl.tex`):
  - Section 1 (definitions of $S_K$, $F_K$, $S_K^{\mathrm{adv}_n}$, $S_K^{\mathrm{adv}_\infty}$,
    $F_K^{\mathrm{adv}_\infty}$, cycle characterization over finite fields, $S_K^{\mathrm{back}_n}$,
    $S_K^{\mathrm{back}_\infty}$, $F_K^{\mathrm{back}_\infty}$, $S_K^{\mathrm{cyc}}$, tentacles,
    and colons).
  - Section 2: `AGM.nontrivial_of_step_iff`.
  - Section 3 (definitions of $T_K$, $G_K$, $T_K^{\mathrm{adv}_n}$, $T_K^{\mathrm{back}_n}$).
- `PaperLib` companion theory: builds directly on `Digraph.induce`, `Digraph.reverse`,
  `Digraph.Iso`, `Digraph.AntiAut`, `Digraph.IsDirectedCycle`, and `Digraph.WCC`.

## Formalization Notes

None in the foundational AGM node/graph definitions. (The literal indexing typos in $T_K$ on
line 438 of `submission-with-bbl.tex` are recorded separately.)
-/

@[expose] public section

namespace Papers.arxiv_2504_07973

open Finset Function Relation

namespace Digraph

section AdvBack

variable {V : Type*}

/-- The set of `n`-times advanceable vertices in a digraph `D`: vertices from which there exists a
directed walk of `n` steps in `D`. -/
def advSet (D : Digraph V) : ℕ → Set V
  | 0 => Set.univ
  | n + 1 => {u | ∃ v ∈ advSet D n, D.Adj u v}

/-- Definitional unfolding of `Digraph.advSet` at `0`. -/
lemma advSet_zero (D : Digraph V) : advSet D 0 = Set.univ := rfl

/-- Definitional step unfolding of `Digraph.advSet`. -/
lemma advSet_succ (D : Digraph V) (n : ℕ) :
    advSet D (n + 1) = {u | ∃ v ∈ advSet D n, D.Adj u v} := rfl

@[simp, grind =]
theorem mem_advSet_zero_iff (D : Digraph V) (u : V) : u ∈ advSet D 0 ↔ True := Iff.rfl

@[simp, grind =]
theorem mem_advSet_succ_iff (D : Digraph V) (n : ℕ) (u : V) :
    u ∈ advSet D (n + 1) ↔ ∃ v ∈ advSet D n, D.Adj u v := Iff.rfl

/-- The set of indefinitely advanceable vertices `⋂ n, advSet D n` in a digraph `D`. -/
def advInfSet (D : Digraph V) : Set V := ⋂ n : ℕ, advSet D n

lemma advInfSet_def (D : Digraph V) : advInfSet D = ⋂ n : ℕ, advSet D n := rfl

@[simp, grind =]
theorem mem_advInfSet_iff (D : Digraph V) (u : V) : u ∈ advInfSet D ↔ ∀ n : ℕ, u ∈ advSet D n :=
  Set.mem_iInter

/-- The set of `n`-times backtrackable vertices in `D`, i.e., vertices reaching a length-`n`
directed chain ending at them. -/
def backSet (D : Digraph V) (n : ℕ) : Set V := advSet D.reverse n

lemma backSet_def (D : Digraph V) (n : ℕ) : backSet D n = advSet D.reverse n := rfl

@[simp, grind =]
theorem mem_backSet_zero_iff (D : Digraph V) (u : V) : u ∈ backSet D 0 ↔ True := Iff.rfl

@[simp, grind =]
theorem mem_backSet_succ_iff (D : Digraph V) (n : ℕ) (u : V) :
    u ∈ backSet D (n + 1) ↔ ∃ v ∈ backSet D n, D.Adj v u := Iff.rfl

/-- The set of indefinitely backtrackable vertices `⋂ n, backSet D n` in `D`. -/
def backInfSet (D : Digraph V) : Set V := ⋂ n : ℕ, backSet D n

lemma backInfSet_def (D : Digraph V) : backInfSet D = ⋂ n : ℕ, backSet D n := rfl

@[simp, grind =]
theorem mem_backInfSet_iff (D : Digraph V) (u : V) : u ∈ backInfSet D ↔ ∀ n : ℕ, u ∈ backSet D n :=
  Set.mem_iInter

theorem backInfSet_eq_reverse_advInfSet (D : Digraph V) :
    backInfSet D = advInfSet D.reverse := rfl

/-- The set of cyclic vertices `advInfSet D ∩ backInfSet D` of a digraph `D`. -/
def cycSet (D : Digraph V) : Set V := advInfSet D ∩ backInfSet D

lemma cycSet_def (D : Digraph V) : cycSet D = advInfSet D ∩ backInfSet D := rfl

@[simp, grind =]
theorem mem_cycSet_iff (D : Digraph V) (u : V) :
    u ∈ cycSet D ↔ u ∈ advInfSet D ∧ u ∈ backInfSet D := Iff.rfl

theorem advSet_succ_subset (D : Digraph V) (n : ℕ) : advSet D (n + 1) ⊆ advSet D n := by
  induction n with
  | zero => intro _ _; trivial
  | succ k ih =>
    rintro u ⟨v, hv, huv⟩
    exact ⟨v, ih hv, huv⟩

theorem advSet_antitone (D : Digraph V) : Antitone (advSet D) :=
  antitone_nat_of_succ_le (advSet_succ_subset D)

theorem backSet_antitone (D : Digraph V) : Antitone (backSet D) :=
  advSet_antitone D.reverse

theorem advInfSet_subset_advSet (D : Digraph V) (n : ℕ) : advInfSet D ⊆ advSet D n :=
  Set.iInter_subset _ n

theorem backInfSet_subset_backSet (D : Digraph V) (n : ℕ) : backInfSet D ⊆ backSet D n :=
  Set.iInter_subset _ n

/-- A vertex is `n`-times advanceable iff there exists an `(n + 1)`-tuple chain
`f 0 ↦ f 1 ↦ ⋯ ↦ f n` starting at `u`. -/
theorem mem_advSet_iff_exists_chain (D : Digraph V) (n : ℕ) (u : V) :
    u ∈ advSet D n ↔
      ∃ f : Fin (n + 1) → V, f 0 = u ∧ ∀ i : Fin n, D.Adj (f i.castSucc) (f i.succ) := by
  induction n generalizing u with
  | zero =>
    refine ⟨fun _ ↦ ⟨fun _ ↦ u, rfl, fun i ↦ i.elim0⟩, fun _ ↦ trivial⟩
  | succ k ih =>
    constructor
    · rintro ⟨v, hv, huv⟩
      obtain ⟨g, hg0, hgadj⟩ := (ih v).mp hv
      refine ⟨Fin.cons u g, rfl, fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [hg0] using huv
      · simpa using hgadj j
    · rintro ⟨f, hf0, hfadj⟩
      refine ⟨f ⟨1, Nat.succ_lt_succ k.succ_pos⟩, (ih _).mpr ⟨fun i ↦ f i.succ, rfl, fun i ↦ ?_⟩,
        ?_⟩
      · simpa using hfadj i.succ
      · simpa [← hf0] using hfadj 0

/-- A vertex is `n`-times backtrackable iff there exists an `(n + 1)`-tuple chain
`f 0 ↦ f 1 ↦ ⋯ ↦ f n` ending at `u`. -/
theorem mem_backSet_iff_exists_chain (D : Digraph V) (n : ℕ) (u : V) :
    u ∈ backSet D n ↔
      ∃ f : Fin (n + 1) → V, f (Fin.last n) = u ∧
        ∀ i : Fin n, D.Adj (f i.castSucc) (f i.succ) := by
  rw [backSet_def, mem_advSet_iff_exists_chain]
  constructor
  · rintro ⟨f, hf0, hfadj⟩
    refine ⟨fun i ↦ f i.rev, by simp [hf0], fun i ↦ ?_⟩
    have hadj := hfadj i.rev
    change D.Adj (f i.rev.succ) (f i.rev.castSucc) at hadj
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp [Fin.val_rev]; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp [Fin.val_rev]
    dsimp only
    rw [h1, h2]
    exact hadj
  · rintro ⟨f, hflast, hfadj⟩
    refine ⟨fun i ↦ f i.rev, by simpa [Fin.rev_zero] using hflast, fun i ↦ ?_⟩
    have hadj := hfadj i.rev
    change D.Adj (f i.rev.castSucc) (f i.rev.succ) at hadj
    have h1 : i.succ.rev = i.rev.castSucc := by ext; simp [Fin.val_rev]
    have h2 : i.castSucc.rev = i.rev.succ := by ext; simp [Fin.val_rev]; omega
    change D.Adj (f i.succ.rev) (f i.castSucc.rev)
    rw [h1, h2]
    exact hadj

theorem mem_advSet_of_adj {D : Digraph V} {n : ℕ} {u v : V} (huv : D.Adj u v)
    (hv : v ∈ advSet D n) : u ∈ advSet D (n + 1) :=
  ⟨v, hv, huv⟩

theorem mem_advSet_of_reflTransGen {D : Digraph V} {n : ℕ} {u v : V}
    (huv : ReflTransGen D.Adj u v) (hv : v ∈ advSet D n) : u ∈ advSet D n := by
  refine ReflTransGen.head_induction_on huv hv ?_
  intro a b hab _ ih
  exact advSet_succ_subset D n ⟨b, ih, hab⟩

theorem mem_advInfSet_of_reflTransGen {D : Digraph V} {u v : V}
    (huv : ReflTransGen D.Adj u v) (hv : v ∈ advInfSet D) : u ∈ advInfSet D :=
  (mem_advInfSet_iff D u).mpr fun n ↦
    mem_advSet_of_reflTransGen huv ((mem_advInfSet_iff D v).mp hv n)

/-- If every `m`-times advanceable vertex advances to another `m`-times advanceable vertex, then
`advInfSet` stabilizes at `advSet m`. -/
theorem advInfSet_eq_advSet_of_forall_adj {D : Digraph V} {m : ℕ}
    (hstep : ∀ u ∈ advSet D m, ∃ v ∈ advSet D m, D.Adj u v) : advInfSet D = advSet D m := by
  refine Set.Subset.antisymm (advInfSet_subset_advSet D m) fun u hu ↦ ?_
  rw [mem_advInfSet_iff]
  intro n
  have hge : ∀ k : ℕ, ∀ x ∈ advSet D m, x ∈ advSet D (m + k) := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hstep x hx
      exact ⟨y, ih y hy, hxy⟩
  rcases le_or_gt n m with hnm | hmn
  · exact advSet_antitone D hnm hu
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    exact advSet_antitone D (by omega) (hge (k + 1) u hu)

/-- Dual stabilization criterion for `backInfSet`: if every `m`-times backtrackable vertex has a
parent in `backSet m`, then `backInfSet` stabilizes at `backSet m`. -/
theorem backInfSet_eq_backSet_of_forall_adj {D : Digraph V} {m : ℕ}
    (hstep : ∀ u ∈ backSet D m, ∃ v ∈ backSet D m, D.Adj v u) : backInfSet D = backSet D m :=
  advInfSet_eq_advSet_of_forall_adj (D := D.reverse) hstep

private lemma exists_directedCycle_mem_of_transGen_self {D : Digraph V} {w : V}
    (hww : TransGen D.Adj w w) : ∃ C : List V, D.IsDirectedCycle C ∧ w ∈ C := by
  classical
  have hchain_ex : ∃ (L : List V) (hne : L ≠ []),
      L.head hne = w ∧ L.IsChain D.Adj ∧ D.Adj (L.getLast hne) w := by
    have haux : ∀ {a b : V}, TransGen D.Adj a b →
        ∃ (L : List V) (hne : L ≠ []),
          L.head hne = a ∧ L.IsChain D.Adj ∧ D.Adj (L.getLast hne) b := by
      intro a b hab
      induction hab with
      | single h1 => exact ⟨[a], List.cons_ne_nil _ _, rfl, List.isChain_singleton a, h1⟩
      | @tail x y _ hxy ih =>
        obtain ⟨L, hne, hhead, hchain, hlast⟩ := ih
        have hne' : L ++ [x] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [x]
        have hchain' : (L ++ [x]).IsChain D.Adj := by
          rw [List.isChain_append]
          refine ⟨hchain, List.isChain_singleton x, fun p hp q hq ↦ ?_⟩
          have hp' : L.getLast hne = p := by simpa [List.getLast?_eq_some_getLast hne] using hp
          have hq' : x = q := by simpa using hq
          rw [← hp', ← hq']
          exact hlast
        refine ⟨L ++ [x], hne', ?_, hchain', ?_⟩
        · rw [List.head_append_of_ne_nil hne, hhead]
        · rw [List.getLast_append_singleton]; exact hxy
    exact haux hww
  let P : ℕ → Prop := fun n ↦ ∃ (L : List V) (hne : L ≠ []),
    L.length = n ∧ L.head hne = w ∧ L.IsChain D.Adj ∧ D.Adj (L.getLast hne) w
  have hex : ∃ n, P n := by
    obtain ⟨L, hne, hhead, hchain, hlast⟩ := hchain_ex
    exact ⟨L.length, L, hne, rfl, hhead, hchain, hlast⟩
  obtain ⟨L, hne, hlen, hhead, hchain, hlast⟩ := Nat.find_spec hex
  have hnd : L.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    have hex_dup : ∃ i j : Fin L.length, L[i.1] = L[j.1] ∧ i ≠ j := by
      by_contra hall
      push Not at hall
      exact hdup fun i j h ↦ hall i j h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hij⟩ := hex_dup
    have hsub : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a < b → L[a]'ha = L[b]'hb → False := by
      intro a b ha hb hab hEq
      let L' : List V := L.take (a + 1) ++ L.drop (b + 1)
      have htake_ne : L.take (a + 1) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this
        omega
      have hne' : L' ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
      have hlen' : L'.length < Nat.find hex := by
        simp only [L', List.length_append, List.length_take, List.length_drop]
        omega
      have hhead' : L'.head hne' = w := by
        rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero, List.getElem_take]
        simpa [List.head_eq_getElem_zero] using hhead
      have hchain_take : (L.take (a + 1)).IsChain D.Adj := hchain.take (a + 1)
      have hchain_drop : (L.drop (b + 1)).IsChain D.Adj := hchain.drop (b + 1)
      have hchain' : L'.IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hchain_take, hchain_drop, fun x hx y hy ↦ ?_⟩
        have hx' : (L.take (a + 1)).getLast htake_ne = x := by
          simpa [List.getLast?_eq_some_getLast htake_ne] using hx
        have hx_val : x = L[a]'ha := by
          rw [← hx', List.getLast_eq_getElem]
          simp only [List.length_take, List.getElem_take]
          congr 1
          omega
        have hdrop_ne : L.drop (b + 1) ≠ [] := fun hnil ↦ by
          rw [hnil] at hy
          simp at hy
        have hdrop_lt : b + 1 < L.length := by
          by_contra hge
          exact hdrop_ne (List.drop_eq_nil_of_le (by omega))
        have hy_get : (L.drop (b + 1)).head? = some y := hy
        have hy_val : y = L[b + 1]'hdrop_lt := by
          have h0 : (L.drop (b + 1)).head? = (L.drop (b + 1))[0]? :=
            List.head?_eq_getElem?
          rw [hy_get, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hdrop_lt] at h0
          exact Option.some.inj h0
        rw [hx_val, hy_val, hEq]
        exact List.isChain_iff_getElem.mp hchain b hdrop_lt
      have hlast' : D.Adj (L'.getLast hne') w := by
        cases hdrop : L.drop (b + 1) with
        | nil =>
          have hlen_drop : (L.drop (b + 1)).length = 0 := by rw [hdrop]; rfl
          rw [List.length_drop] at hlen_drop
          have hb_last : b = L.length - 1 := by omega
          have hL'_eq : L' = L.take (a + 1) := by simp [L', hdrop]
          have hget : L'.getLast hne' = L[a]'ha := by
            rw [List.getLast_eq_getElem]
            simp only [hL'_eq, List.length_take, List.getElem_take]
            congr 1
            omega
          have hL_last : L.getLast hne = L[b]'hb := by
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          rw [hget, hEq, ← hL_last]
          exact hlast
        | cons z zs =>
          have hdrop_ne : L.drop (b + 1) ≠ [] := by rw [hdrop]; simp
          have hget : L'.getLast hne' = L.getLast hne := by
            rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
          rw [hget]
          exact hlast
      exact Nat.find_min hex hlen' ⟨L', hne', rfl, hhead', hchain', hlast'⟩
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hlt
    · exact hsub hi hj hlt heq
    · exact hsub hj hi hlt heq.symm
  refine ⟨L, ⟨hne, hnd, hchain, ?_⟩, ?_⟩
  · simpa [hhead] using hlast
  · rw [← hhead]; exact List.head_mem hne

/-- In any finite digraph `D`, a vertex `u` is indefinitely advanceable if and only if some directed
cycle of `D` is reachable from `u`. -/
theorem mem_advInfSet_iff_exists_descendant_in_cycle [Finite V] (D : Digraph V) (u : V) :
    u ∈ advInfSet D ↔
      ∃ C : List V, D.IsDirectedCycle C ∧ ∃ w ∈ C, ReflTransGen D.Adj u w := by
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hu
    have huN := (mem_advInfSet_iff D u).mp hu (Fintype.card V)
    obtain ⟨f, hf0, hfadj⟩ := (mem_advSet_iff_exists_chain D (Fintype.card V) u).mp huN
    have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have hreach : ∀ (k m : ℕ) (hkm : m + k ≤ Fintype.card V),
        ReflTransGen D.Adj (f ⟨m, by omega⟩) (f ⟨m + k, by omega⟩) := by
      intro k
      induction k with
      | zero => intro m hkm; exact .refl
      | succ k ih =>
        intro m hkm
        exact (ih m (by omega)).tail (hfadj ⟨m + k, by omega⟩)
    have htrans : ∀ (k m : ℕ) (hkm : m + (k + 1) ≤ Fintype.card V),
        TransGen D.Adj (f ⟨m, by omega⟩) (f ⟨m + (k + 1), by omega⟩) := by
      intro k m hkm
      exact TransGen.tail' (hreach k m (by omega)) (hfadj ⟨m + k, by omega⟩)
    rcases lt_or_gt_of_ne hij with hlt_ij | hlt_ji
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hlt_ij)
      have hj_lt : j.1 < Fintype.card V + 1 := j.2
      have hww : TransGen D.Adj (f i) (f i) := by
        have ht := htrans k i.1 (by omega)
        have h1 : (⟨i.1, by omega⟩ : Fin (Fintype.card V + 1)) = i := Fin.ext rfl
        have h2 : (⟨i.1 + (k + 1), by omega⟩ : Fin (Fintype.card V + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2, ← hfeq] at ht
        exact ht
      obtain ⟨C, hC, hwC⟩ := exists_directedCycle_mem_of_transGen_self hww
      have hreach0 : ReflTransGen D.Adj u (f i) := by
        have hr := hreach i.1 0 (by have := i.2; omega)
        have h0 : (⟨0, by omega⟩ : Fin (Fintype.card V + 1)) = 0 := Fin.ext rfl
        have hi' : (⟨0 + i.1, by omega⟩ : Fin (Fintype.card V + 1)) = i :=
          Fin.ext (by dsimp; omega)
        rw [h0, hi', hf0] at hr
        exact hr
      exact ⟨C, hC, f i, hwC, hreach0⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hlt_ji)
      have hi_lt : i.1 < Fintype.card V + 1 := i.2
      have hww : TransGen D.Adj (f j) (f j) := by
        have ht := htrans k j.1 (by omega)
        have h1 : (⟨j.1, by omega⟩ : Fin (Fintype.card V + 1)) = j := Fin.ext rfl
        have h2 : (⟨j.1 + (k + 1), by omega⟩ : Fin (Fintype.card V + 1)) = i :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2, hfeq] at ht
        exact ht
      obtain ⟨C, hC, hwC⟩ := exists_directedCycle_mem_of_transGen_self hww
      have hreach0 : ReflTransGen D.Adj u (f j) := by
        have hr := hreach j.1 0 (by have := j.2; omega)
        have h0 : (⟨0, by omega⟩ : Fin (Fintype.card V + 1)) = 0 := Fin.ext rfl
        have hj' : (⟨0 + j.1, by omega⟩ : Fin (Fintype.card V + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [h0, hj', hf0] at hr
        exact hr
      exact ⟨C, hC, f j, hwC, hreach0⟩
  · rintro ⟨C, hC, w, hwC, huw⟩
    have hcyc_adv : ∀ n : ℕ, ∀ x ∈ C, x ∈ advSet D n := by
      intro n
      induction n with
      | zero => intro x _; trivial
      | succ k ih =>
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        by_cases hlast : i + 1 < C.length
        · exact ⟨C[i + 1], ih _ (List.getElem_mem hlast),
            List.isChain_iff_getElem.mp hC.isChain i hlast⟩
        · have hilast : C[i] = C.getLast hC.ne_nil := by
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          rw [hilast]
          exact ⟨C.head hC.ne_nil, ih _ (List.head_mem hC.ne_nil), hC.adj_getLast_head⟩
    exact mem_advInfSet_of_reflTransGen huw
      ((mem_advInfSet_iff D w).mpr fun n ↦ hcyc_adv n w hwC)

end AdvBack

section MorphismTransfer

variable {V W : Type*}

/-- A digraph isomorphism preserves `advSet n`. -/
theorem Iso.mem_advSet_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} {u : V} :
    φ u ∈ advSet E n ↔ u ∈ advSet D n := by
  induction n generalizing u with
  | zero => simp
  | succ k ih =>
    constructor
    · rintro ⟨w, hw, huw⟩
      obtain ⟨v, rfl⟩ := φ.surjective w
      exact ⟨v, (ih (u := v)).mp hw, φ.map_rel_iff.mp huw⟩
    · rintro ⟨v, hv, huv⟩
      exact ⟨φ v, (ih (u := v)).mpr hv, φ.map_rel_iff.mpr huv⟩

/-- A digraph isomorphism preserves `backSet n`. -/
theorem Iso.mem_backSet_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} {u : V} :
    φ u ∈ backSet E n ↔ u ∈ backSet D n := by
  let φrev : D.reverse.Iso E.reverse :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro x y
        change E.Adj (φ y) (φ x) ↔ D.Adj y x
        exact φ.map_rel_iff }
  exact Iso.mem_advSet_iff φrev

/-- A digraph isomorphism preserves `advInfSet`. -/
theorem Iso.mem_advInfSet_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u : V} :
    φ u ∈ advInfSet E ↔ u ∈ advInfSet D := by
  simp only [Digraph.mem_advInfSet_iff]
  exact forall_congr' fun _ ↦ Iso.mem_advSet_iff φ

/-- A digraph isomorphism preserves `backInfSet`. -/
theorem Iso.mem_backInfSet_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u : V} :
    φ u ∈ backInfSet E ↔ u ∈ backInfSet D := by
  simp only [Digraph.mem_backInfSet_iff]
  exact forall_congr' fun _ ↦ Iso.mem_backSet_iff φ

/-- A digraph isomorphism preserves `cycSet`. -/
theorem Iso.mem_cycSet_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u : V} :
    φ u ∈ cycSet E ↔ u ∈ cycSet D := by
  simp only [Digraph.mem_cycSet_iff]
  exact and_congr (Iso.mem_advInfSet_iff φ) (Iso.mem_backInfSet_iff φ)

/-- A digraph isomorphism induces an isomorphism on `advInfSet` subdigraphs. -/
def Iso.induceAdvInf {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (D.induce (advInfSet D)).Iso (E.induce (advInfSet E)) where
  toFun u := ⟨φ u.1, (Iso.mem_advInfSet_iff φ).mpr u.2⟩
  invFun w := ⟨φ.symm w.1, (Iso.mem_advInfSet_iff φ).mp (by
    rw [φ.apply_symm_apply]; exact w.2)⟩
  left_inv u := Subtype.ext (φ.symm_apply_apply u.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' := by
    intro u v
    simp only [_root_.Digraph.induce_adj]
    exact φ.map_rel_iff

/-- A digraph isomorphism induces an isomorphism on `backInfSet` subdigraphs. -/
def Iso.induceBackInf {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (D.induce (backInfSet D)).Iso (E.induce (backInfSet E)) where
  toFun u := ⟨φ u.1, (Iso.mem_backInfSet_iff φ).mpr u.2⟩
  invFun w := ⟨φ.symm w.1, (Iso.mem_backInfSet_iff φ).mp (by
    rw [φ.apply_symm_apply]; exact w.2)⟩
  left_inv u := Subtype.ext (φ.symm_apply_apply u.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' := by
    intro u v
    simp only [_root_.Digraph.induce_adj]
    exact φ.map_rel_iff

/-- A contravariant isomorphism `f : D.Iso E.reverse` sends `advSet D n` to `backSet E n`. -/
theorem Iso.mem_backSet_reverse_iff {D : Digraph V} {E : Digraph W} (f : D.Iso E.reverse)
    {n : ℕ} {u : V} : f u ∈ backSet E n ↔ u ∈ advSet D n := by
  change f u ∈ advSet E.reverse n ↔ u ∈ advSet D n
  exact Iso.mem_advSet_iff f

/-- A contravariant isomorphism `f : D.Iso E.reverse` sends `backSet D n` to `advSet E n`. -/
theorem Iso.mem_advSet_reverse_iff {D : Digraph V} {E : Digraph W} (f : D.Iso E.reverse)
    {n : ℕ} {u : V} : f u ∈ advSet E n ↔ u ∈ backSet D n := by
  let f' : D.reverse.Iso E :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by
        intro x y
        change E.Adj (f x) (f y) ↔ D.Adj y x
        simpa [_root_.Digraph.reverse_adj] using f.map_rel_iff (a := y) (b := x) }
  exact Iso.mem_advSet_iff f'

/-- A contravariant isomorphism `f : D.Iso E.reverse` induces an isomorphism between
`(D.induce (advSet D n)).reverse` and `E.induce (backSet E n)`. -/
def Iso.induceAdvSetReverse {D : Digraph V} {E : Digraph W} (f : D.Iso E.reverse) (n : ℕ) :
    ((D.induce (advSet D n)).reverse).Iso (E.induce (backSet E n)) where
  toFun u := ⟨f u.1, (Iso.mem_backSet_reverse_iff f).mpr u.2⟩
  invFun w := ⟨f.symm w.1, (Iso.mem_backSet_reverse_iff f).mp (by
    rw [f.apply_symm_apply]; exact w.2)⟩
  left_inv u := Subtype.ext (f.symm_apply_apply u.1)
  right_inv w := Subtype.ext (f.apply_symm_apply w.1)
  map_rel_iff' := by
    intro u v
    simp only [_root_.Digraph.reverse_adj, _root_.Digraph.induce_adj]
    simpa [_root_.Digraph.reverse_adj] using f.map_rel_iff (a := v.1) (b := u.1)

/-- A contravariant isomorphism `f : D.Iso E.reverse` induces an isomorphism between
`(D.induce (advInfSet D)).reverse` and `E.induce (backInfSet E)`. -/
def Iso.induceAdvInfReverse {D : Digraph V} {E : Digraph W} (f : D.Iso E.reverse) :
    ((D.induce (advInfSet D)).reverse).Iso (E.induce (backInfSet E)) where
  toFun u := ⟨f u.1, (Digraph.mem_backInfSet_iff E _).mpr fun n ↦
    (Iso.mem_backSet_reverse_iff f).mpr ((Digraph.mem_advInfSet_iff D u.1).mp u.2 n)⟩
  invFun w := ⟨f.symm w.1, (Digraph.mem_advInfSet_iff D _).mpr fun n ↦
    (Iso.mem_backSet_reverse_iff f).mp (by
      rw [f.apply_symm_apply]
      exact (Digraph.mem_backInfSet_iff E w.1).mp w.2 n)⟩
  left_inv u := Subtype.ext (f.symm_apply_apply u.1)
  right_inv w := Subtype.ext (f.apply_symm_apply w.1)
  map_rel_iff' := by
    intro u v
    simp only [_root_.Digraph.reverse_adj, _root_.Digraph.induce_adj]
    simpa [_root_.Digraph.reverse_adj] using f.map_rel_iff (a := v.1) (b := u.1)

end MorphismTransfer

end Digraph

namespace AGM

/-! ### Canonical Jellyfish Directed Graphs and Orbit-Reversal Conjugation -/

section JellyfishModels

/-- Canonical depth-1 jellyfish digraph attached to a cycle-successor permutation
`σ : Equiv.Perm C`: vertices `(c, false)` form the bell-head cycles under `σ`, and each
`(c, true)` is a length-1 tentacle pointing into `(c, false)`. -/
def depthOneJellyfish {C : Type*} (σ : Equiv.Perm C) : Digraph (C × Bool) where
  Adj u v := (u.2 = false ∧ v = (σ u.1, false)) ∨ (u.2 = true ∧ v = (u.1, false))

lemma depthOneJellyfish_def {C : Type*} (σ : Equiv.Perm C) :
    depthOneJellyfish σ =
      ⟨fun u v ↦ (u.2 = false ∧ v = (σ u.1, false)) ∨ (u.2 = true ∧ v = (u.1, false))⟩ := rfl

@[simp, grind =]
theorem depthOneJellyfish_adj {C : Type*} (σ : Equiv.Perm C) (u v : C × Bool) :
    (depthOneJellyfish σ).Adj u v ↔
      (u.2 = false ∧ v = (σ u.1, false)) ∨ (u.2 = true ∧ v = (u.1, false)) := Iff.rfl

/-- Canonical depth-2 Y-shaped jellyfish digraph attached to a cycle-successor permutation
`σ : Equiv.Perm C`: vertices `(c, 0)` form the bell-head cycles under `σ`, `(c, 1)` is the depth-1
tentacle stem pointing into `(c, 0)`, and `(c, 2)`, `(c, 3)` are the two depth-0 leaves pointing
into `(c, 1)`. -/
def depthTwoJellyfish {C : Type*} (σ : Equiv.Perm C) : Digraph (C × Fin 4) where
  Adj u v :=
    (u.2 = 0 ∧ v = (σ u.1, 0)) ∨
    (u.2 = 1 ∧ v = (u.1, 0)) ∨
    ((u.2 = 2 ∨ u.2 = 3) ∧ v = (u.1, 1))

lemma depthTwoJellyfish_def {C : Type*} (σ : Equiv.Perm C) :
    depthTwoJellyfish σ =
      ⟨fun u v ↦ (u.2 = 0 ∧ v = (σ u.1, 0)) ∨ (u.2 = 1 ∧ v = (u.1, 0)) ∨
        ((u.2 = 2 ∨ u.2 = 3) ∧ v = (u.1, 1))⟩ := rfl

@[simp, grind =]
theorem depthTwoJellyfish_adj {C : Type*} (σ : Equiv.Perm C) (u v : C × Fin 4) :
    (depthTwoJellyfish σ).Adj u v ↔
      (u.2 = 0 ∧ v = (σ u.1, 0)) ∨
      (u.2 = 1 ∧ v = (u.1, 0)) ∨
      ((u.2 = 2 ∨ u.2 = 3) ∧ v = (u.1, 1)) := Iff.rfl

private lemma perm_zpow_neg_eq_of_zpow_eq {C : Type*} (σ : Equiv.Perm C) {r : C} {i j : ℤ}
    (h : (σ ^ i) r = (σ ^ j) r) : (σ ^ (-i)) r = (σ ^ (-j)) r := by
  have h1 : r = (σ ^ (j - i)) r := by
    calc
      r = (σ ^ (-i)) ((σ ^ i) r) := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
      _ = (σ ^ (-i)) ((σ ^ j) r) := by rw [h]
      _ = (σ ^ (j - i)) r := by rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_eq_neg_add]
  calc
    (σ ^ (-i)) r = (σ ^ (-j + (j - i))) r := by ring_nf
    _ = (σ ^ (-j)) ((σ ^ (j - i)) r) := by rw [zpow_add, Equiv.Perm.mul_apply]
    _ = (σ ^ (-j)) r := congrArg (σ ^ (-j)) h1.symm

private lemma orbitRep_sameCycle {C : Type*} (σ : Equiv.Perm C) (c : C) :
    σ.SameCycle (Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c)) c :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c))

private lemma orbitRep_eq_of_sameCycle_raw {C : Type*} (σ : Equiv.Perm C) {x y : C}
    (h : σ.SameCycle x y) :
    Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x) =
      Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y) := by
  congr 1
  exact Quotient.sound h

/-- Canonical orbit-reversing involution on `C` for a permutation `σ : Equiv.Perm C`, sending
`(σ ^ k) r` to `(σ ^ (-k)) r` relative to a chosen cycle representative `r`. -/
noncomputable def orbitRevFun {C : Type*} (σ : Equiv.Perm C) (c : C) : C :=
  (σ ^ (-(Classical.choose
      (Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c))))))
    (Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c))

private lemma orbitRevFun_eq_of_sameCycle {C : Type*} (σ : Equiv.Perm C) {r c : C}
    (hr : Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c) = r)
    {m : ℤ} (hm : (σ ^ m) r = c) :
    orbitRevFun σ c = (σ ^ (-m)) r := by
  cases hr
  let k : ℤ := Classical.choose (orbitRep_sameCycle σ c)
  have hk : (σ ^ k) (Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c)) = c :=
    Classical.choose_spec (orbitRep_sameCycle σ c)
  change (σ ^ (-k)) (Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c)) = _
  exact perm_zpow_neg_eq_of_zpow_eq σ (hk.trans hm.symm)

/-- The orbit-reversing map `orbitRevFun σ` is an involution on `C`. -/
theorem orbitRevFun_involutive {C : Type*} (σ : Equiv.Perm C) :
    Involutive (orbitRevFun σ) := by
  intro c
  let r := Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c)
  let k : ℤ := Classical.choose (orbitRep_sameCycle σ c)
  have hk : (σ ^ k) r = c := Classical.choose_spec (orbitRep_sameCycle σ c)
  let y : C := orbitRevFun σ c
  have hy_val : y = (σ ^ (-k)) r := rfl
  have hy_same : σ.SameCycle r y := ⟨-k, hy_val.symm⟩
  have hsame_yc : σ.SameCycle y c := hy_same.symm.trans (orbitRep_sameCycle σ c)
  have hrep_eq : Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y) = r :=
    orbitRep_eq_of_sameCycle_raw σ hsame_yc
  rw [orbitRevFun_eq_of_sameCycle σ hrep_eq hy_val.symm, neg_neg, hk]

/-- An explicit involutive orbit-reversing bijection on `C` conjugating `σ` to `σ⁻¹`:
`orbitRevEquiv σ (σ c) = σ⁻¹ (orbitRevEquiv σ c)` for every `c : C`. -/
noncomputable def orbitRevEquiv {C : Type*} (σ : Equiv.Perm C) : C ≃ C where
  toFun := orbitRevFun σ
  invFun := orbitRevFun σ
  left_inv := orbitRevFun_involutive σ
  right_inv := orbitRevFun_involutive σ

theorem orbitRevEquiv_involutive {C : Type*} (σ : Equiv.Perm C) :
    Involutive (orbitRevEquiv σ) :=
  orbitRevFun_involutive σ

@[simp]
theorem orbitRevEquiv_symm_eq {C : Type*} (σ : Equiv.Perm C) :
    (orbitRevEquiv σ).symm = orbitRevEquiv σ := rfl

theorem orbitRevEquiv_apply_perm {C : Type*} (σ : Equiv.Perm C) (c : C) :
    orbitRevEquiv σ (σ c) = σ⁻¹ (orbitRevEquiv σ c) := by
  let r := Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) c)
  let k : ℤ := Classical.choose (orbitRep_sameCycle σ c)
  have hk : (σ ^ k) r = c := Classical.choose_spec (orbitRep_sameCycle σ c)
  have hsame : σ.SameCycle (σ c) c := (Equiv.Perm.sameCycle_apply_left).mpr .rfl
  have hrep_eq : Quotient.out (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ c)) = r :=
    orbitRep_eq_of_sameCycle_raw σ hsame
  have hstep : (σ ^ (1 + k)) r = σ c := by
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hk]
  change orbitRevFun σ (σ c) = σ⁻¹ (orbitRevFun σ c)
  rw [orbitRevFun_eq_of_sameCycle σ hrep_eq hstep, orbitRevFun_eq_of_sameCycle σ rfl hk]
  rw [show -(1 + k) = (-1) + (-k) by ring, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]

theorem perm_apply_orbitRevEquiv {C : Type*} (σ : Equiv.Perm C) (c : C) :
    σ (orbitRevEquiv σ c) = orbitRevEquiv σ (σ⁻¹ c) := by
  have h := orbitRevEquiv_apply_perm σ (σ⁻¹ c)
  change orbitRevEquiv σ ((σ * σ⁻¹) c) = σ⁻¹ (orbitRevEquiv σ (σ⁻¹ c)) at h
  rw [mul_inv_cancel, Equiv.Perm.one_apply] at h
  calc
    σ (orbitRevEquiv σ c) = σ (σ⁻¹ (orbitRevEquiv σ (σ⁻¹ c))) := by
      rw [← h]
    _ = (σ * σ⁻¹) (orbitRevEquiv σ (σ⁻¹ c)) := rfl
    _ = orbitRevEquiv σ (σ⁻¹ c) := by rw [mul_inv_cancel, Equiv.Perm.one_apply]

/-- Any permutation `σ` yields isomorphic depth-1 jellyfish for `σ` and `σ⁻¹`. -/
noncomputable def depthOneJellyfishIsoInv {C : Type*} (σ : Equiv.Perm C) :
    (depthOneJellyfish σ).Iso (depthOneJellyfish σ⁻¹) where
  toEquiv := Equiv.prodCongr (orbitRevEquiv σ) (Equiv.refl Bool)
  map_rel_iff' := by
    rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      depthOneJellyfish_adj, Prod.mk.injEq]
    constructor
    · rintro (⟨hb₁, hc, hb₂⟩ | ⟨hb₁, hc, hb₂⟩)
      · left
        exact ⟨hb₁, (orbitRevEquiv σ).injective (hc.trans (orbitRevEquiv_apply_perm σ c₁).symm),
          hb₂⟩
      · right
        exact ⟨hb₁, (orbitRevEquiv σ).injective hc, hb₂⟩
    · rintro (⟨hb₁, hc, hb₂⟩ | ⟨hb₁, hc, hb₂⟩)
      · left
        exact ⟨hb₁, hc ▸ orbitRevEquiv_apply_perm σ c₁, hb₂⟩
      · right
        exact ⟨hb₁, congrArg (orbitRevEquiv σ) hc, hb₂⟩

/-- Any permutation `σ` yields isomorphic depth-2 Y-shaped jellyfish for `σ` and `σ⁻¹`. -/
noncomputable def depthTwoJellyfishIsoInv {C : Type*} (σ : Equiv.Perm C) :
    (depthTwoJellyfish σ).Iso (depthTwoJellyfish σ⁻¹) where
  toEquiv := Equiv.prodCongr (orbitRevEquiv σ) (Equiv.refl (Fin 4))
  map_rel_iff' := by
    rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
    simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      depthTwoJellyfish_adj, Prod.mk.injEq]
    constructor
    · rintro (⟨hi₁, hc, hi₂⟩ | ⟨hi₁, hc, hi₂⟩ | ⟨hi₁, hc, hi₂⟩)
      · left
        exact ⟨hi₁, (orbitRevEquiv σ).injective (hc.trans (orbitRevEquiv_apply_perm σ c₁).symm),
          hi₂⟩
      · right; left
        exact ⟨hi₁, (orbitRevEquiv σ).injective hc, hi₂⟩
      · right; right
        exact ⟨hi₁, (orbitRevEquiv σ).injective hc, hi₂⟩
    · rintro (⟨hi₁, hc, hi₂⟩ | ⟨hi₁, hc, hi₂⟩ | ⟨hi₁, hc, hi₂⟩)
      · left
        exact ⟨hi₁, hc ▸ orbitRevEquiv_apply_perm σ c₁, hi₂⟩
      · right; left
        exact ⟨hi₁, congrArg (orbitRevEquiv σ) hc, hi₂⟩
      · right; right
        exact ⟨hi₁, congrArg (orbitRevEquiv σ) hc, hi₂⟩

end JellyfishModels

/-! ### AGM Nodes, AGM Graph, Ratio Graph, and Nontrivial Inheritance -/

section AGMDefinitions

/-- The set of nontrivial AGM nodes `S_K = {(α, β) ∈ K² : α, β, α ± β ≠ 0}`. -/
def nodeSet (K : Type*) [Field K] : Set (K × K) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 - p.2 ≠ 0}

lemma nodeSet_def (K : Type*) [Field K] :
    nodeSet K = {p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 - p.2 ≠ 0} := rfl

@[simp, grind =]
theorem mem_nodeSet_iff {K : Type*} [Field K] (p : K × K) :
    p ∈ nodeSet K ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 - p.2 ≠ 0 := Iff.rfl

/-- The raw AGM advancement relation on `K × K`: `2 * v.1 = u.1 + u.2 ∧ v.2 ^ 2 = u.1 * u.2`. -/
def Step (K : Type*) [Field K] (u v : K × K) : Prop :=
  2 * v.1 = u.1 + u.2 ∧ v.2 ^ 2 = u.1 * u.2

lemma step_def {K : Type*} [Field K] (u v : K × K) :
    Step K u v ↔ 2 * v.1 = u.1 + u.2 ∧ v.2 ^ 2 = u.1 * u.2 := Iff.rfl

@[simp, grind =]
theorem step_iff {K : Type*} [Field K] (u v : K × K) :
    Step K u v ↔ 2 * v.1 = u.1 + u.2 ∧ v.2 ^ 2 = u.1 * u.2 := Iff.rfl

/-- **Nontrivial inheritance**: over any field `K` with
`2 ≠ 0`, if `(α, β)` steps to `(γ, δ)` under the AGM rule, then `(α, β)` is nontrivial if and
only if `(γ, δ)` is nontrivial. -/
theorem nontrivial_of_step_iff {K : Type*} [Field K] [NeZero (2 : K)] {u v : K × K}
    (h : Step K u v) : u ∈ nodeSet K ↔ v ∈ nodeSet K := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rcases h with ⟨hsum, hprod⟩
  have hid :
      u.1 * u.2 * (u.1 + u.2) * (u.1 - u.2) ^ 2 =
        8 * v.1 * v.2 ^ 2 * (v.1 + v.2) * (v.1 - v.2) := by
    have hdiff : 4 * (v.1 ^ 2 - v.2 ^ 2) = (u.1 - u.2) ^ 2 := by
      linear_combination (2 * v.1 + u.1 + u.2) * hsum - 4 * hprod
    calc
      u.1 * u.2 * (u.1 + u.2) * (u.1 - u.2) ^ 2
        = v.2 ^ 2 * (2 * v.1) * (4 * (v.1 ^ 2 - v.2 ^ 2)) := by rw [hdiff, hprod, hsum]
      _ = 8 * v.1 * v.2 ^ 2 * (v.1 + v.2) * (v.1 - v.2) := by ring
  have hlhs_nz :
      u ∈ nodeSet K ↔ u.1 * u.2 * (u.1 + u.2) * (u.1 - u.2) ^ 2 ≠ 0 := by
    simp only [mem_nodeSet_iff, ne_eq, mul_eq_zero, pow_eq_zero_iff two_ne_zero, not_or]
    tauto
  have hrhs_nz :
      v ∈ nodeSet K ↔ 8 * v.1 * v.2 ^ 2 * (v.1 + v.2) * (v.1 - v.2) ≠ 0 := by
    have h8 : (8 : K) ≠ 0 := by
      rw [show (8 : K) = 2 ^ 3 by norm_num]
      exact pow_ne_zero 3 h2
    simp only [mem_nodeSet_iff, ne_eq, mul_eq_zero, pow_eq_zero_iff two_ne_zero, h8, false_or,
      not_or]
    tauto
  rw [hlhs_nz, hrhs_nz, hid]

/-- The AGM directed graph `F_K` on nontrivial nodes `nodeSet K`. -/
def graph (K : Type*) [Field K] : Digraph (nodeSet K) where
  Adj u v := Step K u.1 v.1

lemma graph_def {K : Type*} [Field K] :
    graph K = ⟨fun u v ↦ Step K u.1 v.1⟩ := rfl

@[simp, grind =]
theorem graph_adj {K : Type*} [Field K] (u v : nodeSet K) :
    (graph K).Adj u v ↔ Step K u.1 v.1 := Iff.rfl

/-- The set `S_K^{\mathrm{adv}_n}` of `n`-times advanceable nontrivial AGM nodes. -/
def advSet (K : Type*) [Field K] (n : ℕ) : Set (nodeSet K) := Digraph.advSet (graph K) n

lemma advSet_def {K : Type*} [Field K] (n : ℕ) : advSet K n = Digraph.advSet (graph K) n := rfl

@[simp, grind =]
theorem mem_advSet_zero_iff {K : Type*} [Field K] (u : nodeSet K) :
    u ∈ advSet K 0 ↔ True := Iff.rfl

@[simp, grind =]
theorem mem_advSet_succ_iff {K : Type*} [Field K] (n : ℕ) (u : nodeSet K) :
    u ∈ advSet K (n + 1) ↔ ∃ v ∈ advSet K n, (graph K).Adj u v := Iff.rfl

/-- The set `S_K^{\mathrm{adv}_\infty}` of indefinitely advanceable nontrivial AGM nodes. -/
def advInfSet (K : Type*) [Field K] : Set (nodeSet K) := Digraph.advInfSet (graph K)

lemma advInfSet_def {K : Type*} [Field K] : advInfSet K = Digraph.advInfSet (graph K) := rfl

@[simp, grind =]
theorem mem_advInfSet_iff {K : Type*} [Field K] (u : nodeSet K) :
    u ∈ advInfSet K ↔ ∀ n : ℕ, u ∈ advSet K n :=
  Digraph.mem_advInfSet_iff (graph K) u

/-- The induced digraph `F_K^{\mathrm{adv}_\infty}` on indefinitely advanceable nodes. -/
def advInfGraph (K : Type*) [Field K] : Digraph (advInfSet K) := (graph K).induce (advInfSet K)

lemma advInfGraph_def {K : Type*} [Field K] :
    advInfGraph K = (graph K).induce (advInfSet K) := rfl

@[simp, grind =]
theorem advInfGraph_adj {K : Type*} [Field K] (u v : advInfSet K) :
    (advInfGraph K).Adj u v ↔ Step K u.1.1 v.1.1 :=
  Digraph.induce_adj

/-- The set `S_K^{\mathrm{back}_n}` of `n`-times backtrackable nontrivial AGM nodes. -/
def backSet (K : Type*) [Field K] (n : ℕ) : Set (nodeSet K) := Digraph.backSet (graph K) n

lemma backSet_def {K : Type*} [Field K] (n : ℕ) : backSet K n = Digraph.backSet (graph K) n := rfl

@[simp, grind =]
theorem mem_backSet_zero_iff {K : Type*} [Field K] (u : nodeSet K) :
    u ∈ backSet K 0 ↔ True := Iff.rfl

@[simp, grind =]
theorem mem_backSet_succ_iff {K : Type*} [Field K] (n : ℕ) (u : nodeSet K) :
    u ∈ backSet K (n + 1) ↔ ∃ v ∈ backSet K n, (graph K).Adj v u := Iff.rfl

/-- The set `S_K^{\mathrm{back}_\infty}` of indefinitely backtrackable nontrivial AGM nodes. -/
def backInfSet (K : Type*) [Field K] : Set (nodeSet K) := Digraph.backInfSet (graph K)

lemma backInfSet_def {K : Type*} [Field K] : backInfSet K = Digraph.backInfSet (graph K) := rfl

@[simp, grind =]
theorem mem_backInfSet_iff {K : Type*} [Field K] (u : nodeSet K) :
    u ∈ backInfSet K ↔ ∀ n : ℕ, u ∈ backSet K n :=
  Digraph.mem_backInfSet_iff (graph K) u

/-- The induced digraph `F_K^{\mathrm{back}_\infty}` on indefinitely backtrackable nodes. -/
def backInfGraph (K : Type*) [Field K] : Digraph (backInfSet K) := (graph K).induce (backInfSet K)

lemma backInfGraph_def {K : Type*} [Field K] :
    backInfGraph K = (graph K).induce (backInfSet K) := rfl

@[simp, grind =]
theorem backInfGraph_adj {K : Type*} [Field K] (u v : backInfSet K) :
    (backInfGraph K).Adj u v ↔ Step K u.1.1 v.1.1 :=
  Digraph.induce_adj

/-- The set `S_K^{\mathrm{cyc}} = S_K^{\mathrm{adv}_\infty} ∩ S_K^{\mathrm{back}_\infty}` of
cyclic AGM nodes. -/
def cycSet (K : Type*) [Field K] : Set (nodeSet K) := Digraph.cycSet (graph K)

lemma cycSet_def {K : Type*} [Field K] : cycSet K = Digraph.cycSet (graph K) := rfl

@[simp, grind =]
theorem mem_cycSet_iff {K : Type*} [Field K] (u : nodeSet K) :
    u ∈ cycSet K ↔ u ∈ advInfSet K ∧ u ∈ backInfSet K := Iff.rfl

/-- The induced digraph `F_K^{\mathrm{cyc}}` on cyclic AGM nodes. -/
def cycGraph (K : Type*) [Field K] : Digraph (cycSet K) := (graph K).induce (cycSet K)

lemma cycGraph_def {K : Type*} [Field K] :
    cycGraph K = (graph K).induce (cycSet K) := rfl

@[simp, grind =]
theorem cycGraph_adj {K : Type*} [Field K] (u v : cycSet K) :
    (cycGraph K).Adj u v ↔ Step K u.1.1 v.1.1 :=
  Digraph.induce_adj

/-- The set of nontrivial ratio values `T_K = K \ {0, 1, -1}`. -/
def kSet (K : Type*) [Field K] : Set K := {k | k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1}

lemma kSet_def {K : Type*} [Field K] : kSet K = {k | k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1} := rfl

@[simp, grind =]
theorem mem_kSet_iff {K : Type*} [Field K] (k : K) :
    k ∈ kSet K ↔ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 := Iff.rfl

/-- The ratio advancement relation `(1 + k₁)² k₂² = 4 k₁`. -/
def kStep (K : Type*) [Field K] (k₁ k₂ : K) : Prop := (1 + k₁) ^ 2 * k₂ ^ 2 = 4 * k₁

lemma kStep_def {K : Type*} [Field K] (k₁ k₂ : K) :
    kStep K k₁ k₂ ↔ (1 + k₁) ^ 2 * k₂ ^ 2 = 4 * k₁ := Iff.rfl

@[simp, grind =]
theorem kStep_iff {K : Type*} [Field K] (k₁ k₂ : K) :
    kStep K k₁ k₂ ↔ (1 + k₁) ^ 2 * k₂ ^ 2 = 4 * k₁ := Iff.rfl

/-- The directed graph `G_K` on `T_K = kSet K` with edge relation `(1 + k₁)² k₂² = 4 k₁`. -/
def kGraph (K : Type*) [Field K] : Digraph (kSet K) where
  Adj k₁ k₂ := kStep K k₁.1 k₂.1

lemma kGraph_def {K : Type*} [Field K] : kGraph K = ⟨fun k₁ k₂ ↦ kStep K k₁.1 k₂.1⟩ := rfl

@[simp, grind =]
theorem kGraph_adj {K : Type*} [Field K] (k₁ k₂ : kSet K) :
    (kGraph K).Adj k₁ k₂ ↔ kStep K k₁.1 k₂.1 := Iff.rfl

/-- The set `T_K^{\mathrm{adv}_n}` of `n`-times advanceable ratio values. -/
def kAdvSet (K : Type*) [Field K] (n : ℕ) : Set (kSet K) := Digraph.advSet (kGraph K) n

lemma kAdvSet_def {K : Type*} [Field K] (n : ℕ) : kAdvSet K n = Digraph.advSet (kGraph K) n := rfl

@[simp, grind =]
theorem mem_kAdvSet_zero_iff {K : Type*} [Field K] (k : kSet K) :
    k ∈ kAdvSet K 0 ↔ True := Iff.rfl

@[simp, grind =]
theorem mem_kAdvSet_succ_iff {K : Type*} [Field K] (n : ℕ) (k : kSet K) :
    k ∈ kAdvSet K (n + 1) ↔ ∃ k' ∈ kAdvSet K n, (kGraph K).Adj k k' := Iff.rfl

/-- The set `T_K^{\mathrm{adv}_\infty}` of indefinitely advanceable ratio values. -/
def kAdvInfSet (K : Type*) [Field K] : Set (kSet K) := Digraph.advInfSet (kGraph K)

lemma kAdvInfSet_def {K : Type*} [Field K] : kAdvInfSet K = Digraph.advInfSet (kGraph K) := rfl

@[simp, grind =]
theorem mem_kAdvInfSet_iff {K : Type*} [Field K] (k : kSet K) :
    k ∈ kAdvInfSet K ↔ ∀ n : ℕ, k ∈ kAdvSet K n :=
  Digraph.mem_advInfSet_iff (kGraph K) k

/-- The set `T_K^{\mathrm{back}_n}` of `n`-times backtrackable ratio values. -/
def kBackSet (K : Type*) [Field K] (n : ℕ) : Set (kSet K) := Digraph.backSet (kGraph K) n

lemma kBackSet_def {K : Type*} [Field K] (n : ℕ) :
    kBackSet K n = Digraph.backSet (kGraph K) n := rfl

@[simp, grind =]
theorem mem_kBackSet_zero_iff {K : Type*} [Field K] (k : kSet K) :
    k ∈ kBackSet K 0 ↔ True := Iff.rfl

@[simp, grind =]
theorem mem_kBackSet_succ_iff {K : Type*} [Field K] (n : ℕ) (k : kSet K) :
    k ∈ kBackSet K (n + 1) ↔ ∃ k' ∈ kBackSet K n, (kGraph K).Adj k' k := Iff.rfl

/-- The set `T_K^{\mathrm{back}_\infty}` of indefinitely backtrackable ratio values. -/
def kBackInfSet (K : Type*) [Field K] : Set (kSet K) := Digraph.backInfSet (kGraph K)

lemma kBackInfSet_def {K : Type*} [Field K] : kBackInfSet K = Digraph.backInfSet (kGraph K) := rfl

@[simp, grind =]
theorem mem_kBackInfSet_iff {K : Type*} [Field K] (k : kSet K) :
    k ∈ kBackInfSet K ↔ ∀ n : ℕ, k ∈ kBackSet K n :=
  Digraph.mem_backInfSet_iff (kGraph K) k

/-- The set `T_K^{\mathrm{cyc}} = T_K^{\mathrm{adv}_\infty} ∩ T_K^{\mathrm{back}_\infty}` of
cyclic ratio values. -/
def kCycSet (K : Type*) [Field K] : Set (kSet K) := Digraph.cycSet (kGraph K)

lemma kCycSet_def {K : Type*} [Field K] : kCycSet K = Digraph.cycSet (kGraph K) := rfl

@[simp, grind =]
theorem mem_kCycSet_iff {K : Type*} [Field K] (k : kSet K) :
    k ∈ kCycSet K ↔ k ∈ kAdvInfSet K ∧ k ∈ kBackInfSet K := Iff.rfl

end AGMDefinitions

/-! ### Finite-Field Fourth Powers and Congruences -/

section ResidueHelpers

/-- `IsFourthPower x` holds in a monoid if `x = y ^ 4` for some `y`. -/
def IsFourthPower {M : Type*} [Monoid M] (x : M) : Prop := ∃ y : M, y ^ 4 = x

lemma isFourthPower_def {M : Type*} [Monoid M] (x : M) :
    IsFourthPower x ↔ ∃ y : M, y ^ 4 = x := Iff.rfl

theorem isFourthPower_iff {M : Type*} [Monoid M] (x : M) :
    IsFourthPower x ↔ ∃ y : M, y ^ 4 = x := Iff.rfl

@[simp]
theorem isFourthPower_zero {M : Type*} [MonoidWithZero M] : IsFourthPower (0 : M) :=
  ⟨0, zero_pow (by decide)⟩

@[simp]
theorem isFourthPower_one {M : Type*} [Monoid M] : IsFourthPower (1 : M) :=
  ⟨1, one_pow 4⟩

theorem IsFourthPower.mul {M : Type*} [CommMonoid M] {a b : M}
    (ha : IsFourthPower a) (hb : IsFourthPower b) : IsFourthPower (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * y, mul_pow x y 4⟩

theorem IsFourthPower.isSquare {M : Type*} [Monoid M] {a : M} (ha : IsFourthPower a) :
    IsSquare a := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨x ^ 2, by rw [← pow_two, ← pow_mul]⟩

theorem IsFourthPower.mul_right_iff {K : Type*} [Field K] {a u : K} (hu : IsFourthPower u)
    (hu0 : u ≠ 0) : IsFourthPower (a * u) ↔ IsFourthPower a := by
  obtain ⟨y, rfl⟩ := hu
  have hy0 : y ≠ 0 := fun h ↦ hu0 (by rw [h, zero_pow (by decide)])
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z / y, ?_⟩, fun ha ↦ ha.mul ⟨y, rfl⟩⟩
  rw [div_pow, hz, mul_div_cancel_right₀ _ (pow_ne_zero 4 hy0)]

theorem isFourthPower_mul_self_sq_iff {K : Type*} [Field K] {a c : K} (hc0 : c ≠ 0) :
    IsFourthPower (a * c ^ 4) ↔ IsFourthPower a :=
  IsFourthPower.mul_right_iff ⟨c, rfl⟩ (pow_ne_zero 4 hc0)

/-- Any finite field of odd order satisfies `NeZero (2 : F)`. -/
theorem neZero_two_of_odd_card {F : Type*} [Field F] [Finite F] (hodd : Nat.card F % 2 = 1) :
    NeZero (2 : F) := by
  have hF : ringChar F ≠ 2 :=
    TauCeti.FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr hodd)
  exact ⟨fun h0 ↦ hF ((CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0 |> fun hd ↦ by
    have hcases := (Nat.dvd_prime Nat.prime_two).mp hd
    rcases hcases with h1 | h2
    · exact absurd h1 (CharP.char_ne_one F (ringChar F))
    · exact h2)⟩

/-- In a finite field with `|F| % 4 = 1`, `-1` is a square. -/
theorem isSquare_neg_one_of_mod_four_eq_one {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 1) : IsSquare (-1 : F) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card]
  omega

/-- In a finite field with `|F| % 4 = 3`, `-1` is not a square. -/
theorem not_isSquare_neg_one_of_mod_four_eq_three {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card]
  omega

/-- In a finite field with `|F| % 4 = 3`, every square is a fourth power. -/
theorem isFourthPower_iff_isSquare_of_mod_four_eq_three {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) (x : F) : IsFourthPower x ↔ IsSquare x := by
  refine ⟨IsFourthPower.isSquare, fun ⟨r, hr⟩ ↦ ?_⟩
  let _ : Fintype F := Fintype.ofFinite F
  have hodd : Nat.card F % 2 = 1 := by omega
  have hF : ringChar F ≠ 2 :=
    TauCeti.FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr hodd)
  have hns : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_mod_four_eq_three hq
  by_cases hr0 : r = 0
  · subst hr0; rw [hr, mul_zero]; exact isFourthPower_zero
  · have hsq_r_or : IsSquare r ∨ IsSquare (-r) := by
      by_cases hsr : IsSquare r
      · exact .inl hsr
      · right
        rw [show -r = (-1) * r by ring, FiniteField.isSquare_iff hF (mul_ne_zero (by simp) hr0),
          mul_pow]
        have hr_pow : r ^ (Fintype.card F / 2) = -1 := by
          simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one hsr
        have hm1_pow : (-1 : F) ^ (Fintype.card F / 2) = -1 := by
          have : ¬ IsSquare (-1 : F) := hns
          simpa [Nat.card_eq_fintype_card] using
            TauCeti.FiniteField.pow_card_div_two_eq_neg_one this
        rw [hm1_pow, hr_pow]
        ring
    rcases hsq_r_or with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine ⟨y, ?_⟩
      calc y ^ 4 = (y * y) * (y * y) := by ring
        _ = r * r := by rw [← hy]
        _ = x := hr.symm
    · refine ⟨y, ?_⟩
      calc y ^ 4 = (-(y * y)) * (-(y * y)) := by ring
        _ = (-(-r)) * (-(-r)) := by rw [← hy]
        _ = r * r := by ring
        _ = x := hr.symm

/-- In a finite field with `|F| % 8 = 5`, `-1` is not a fourth power. -/
theorem not_isFourthPower_neg_one_of_mod_eight_eq_five {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 8 = 5) : ¬ IsFourthPower (-1 : F) := by
  rintro ⟨x, hx⟩
  have hdvd : 4 ∣ Nat.card F - 1 := by omega
  have h1 : (-1 : F) ^ ((Nat.card F - 1) / 4) = 1 :=
    (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd
      (by simp : (-1 : F) ≠ 0)).mp ⟨x, hx⟩
  have hk_odd : ((Nat.card F - 1) / 4) % 2 = 1 := by omega
  have hpow : (-1 : F) ^ ((Nat.card F - 1) / 4) = -1 :=
    (Nat.odd_iff.mpr hk_odd).neg_one_pow
  rw [hpow] at h1
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  exact NeZero.ne (2 : F) (by linear_combination -h1)

/-- In a finite field with `|F| % 8 = 5`, if `A` and `B` are squares whose product `A * B` is not
a fourth power, then `Xor (IsFourthPower A) (IsFourthPower B)`. -/
theorem xor_isFourthPower_of_isSquare_of_not_isFourthPower_mul {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 8 = 5) {A B : F} (hA : IsSquare A) (hB : IsSquare B)
    (hAB : ¬ IsFourthPower (A * B)) : Xor (IsFourthPower A) (IsFourthPower B) := by
  have hnot_both : ¬ (IsFourthPower A ∧ IsFourthPower B) := fun ⟨hfa, hfb⟩ ↦ hAB (hfa.mul hfb)
  by_cases hfa : IsFourthPower A
  · exact .inl ⟨hfa, fun hfb ↦ hnot_both ⟨hfa, hfb⟩⟩
  · right
    refine ⟨?_, hfa⟩
    by_contra hfb
    let _ : Fintype F := Fintype.ofFinite F
    have hF : ringChar F ≠ 2 :=
      TauCeti.FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (by omega))
    obtain ⟨u, rfl⟩ := hA
    obtain ⟨v, rfl⟩ := hB
    have hu0 : u ≠ 0 := by rintro rfl; exact hfa ⟨0, by ring⟩
    have hv0 : v ≠ 0 := by rintro rfl; exact hfb ⟨0, by ring⟩
    have hnu : ¬ IsSquare u := fun ⟨w, hw⟩ ↦ hfa ⟨w, by rw [hw]; ring⟩
    have hnv : ¬ IsSquare v := fun ⟨w, hw⟩ ↦ hfb ⟨w, by rw [hw]; ring⟩
    have hu_pow : u ^ (Fintype.card F / 2) = -1 := by
      simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one hnu
    have hv_pow : v ^ (Fintype.card F / 2) = -1 := by
      simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one hnv
    have huv_sq : IsSquare (u * v) := by
      rw [FiniteField.isSquare_iff hF (mul_ne_zero hu0 hv0), mul_pow, hu_pow, hv_pow]
      ring
    obtain ⟨w, hw⟩ := huv_sq
    exact hAB ⟨w, by calc w ^ 4 = (w * w) ^ 2 := by ring
      _ = (u * v) ^ 2 := by rw [← hw]
      _ = (u * u) * (v * v) := by ring⟩

end ResidueHelpers

end AGM

end Papers.arxiv_2504_07973

end
