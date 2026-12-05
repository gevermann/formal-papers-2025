module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.GrammarRelation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Off-Line Range-Sum Problem (ORSP) and the ORSP String `T_Q`

This module formalizes the off-line range-sum problem (ORSP, `main.tex:279-287`), straight-line
semigroup circuits (`SemigroupCircuit`, `minSemigroupOps`), the ORSP string `T_Q`
(`main.tex:292-299`), and its exact greedy LZSE size `greedyLZSESize (orspString Q) = 3 * m + 1`.
-/

namespace Papers.arxiv_2506_20107

public section

/-! ## Off-Line Range-Sum Problem (ORSP) and Semigroup Circuits (`main.tex:279-287`) -/

/-- An instance of the off-line range-sum problem (ORSP) on `m` semigroup elements and `m`
inclusive 0-based range queries `[l_i, r_i]` (`0 ≤ l_i ≤ r_i < m`, `main.tex:279-287`). -/
@[ext] structure ORSPInstance (m : ℕ) where
  /-- The `m` query intervals `(l_i, r_i)` (0-based, inclusive). -/
  queries : Fin m → ℕ × ℕ
  /-- Every query satisfies `l_i ≤ r_i < m`. -/
  valid : ∀ i : Fin m, (queries i).1 ≤ (queries i).2 ∧ (queries i).2 < m

/-- Product `a[w[0]] * a[w[1]] * ⋯ * a[w[k-1]]` of a nonempty list of indices in `Fin m` over any
semigroup `(X, *)`. -/
def listProd {X : Type*} [Semigroup X] {m : ℕ} (a : Fin m → X) :
    (w : List ℕ) → w ≠ [] → (∀ x ∈ w, x < m) → X
  | [], hne, _ => (hne rfl).elim
  | [x], _, hlt => a ⟨x, hlt x List.mem_cons_self⟩
  | x :: y :: rest, _, hlt =>
    a ⟨x, hlt x List.mem_cons_self⟩ *
      listProd a (y :: rest) (List.cons_ne_nil _ _)
        (fun z hz ↦ hlt z (List.mem_cons_of_mem _ hz))

theorem listProd_singleton {X : Type*} [Semigroup X] {m : ℕ} (a : Fin m → X) (x : ℕ)
    (hx : x < m) : listProd a [x] (List.cons_ne_nil _ _) (by simpa) = a ⟨x, hx⟩ := by
  rfl

theorem listProd_append {X : Type*} [Semigroup X] {m : ℕ} (a : Fin m → X)
    {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ [])
    (hult : ∀ x ∈ u, x < m) (hvlt : ∀ x ∈ v, x < m) :
    listProd a (u ++ v) (List.append_ne_nil_of_left_ne_nil hu v)
      (fun x hx ↦ (List.mem_append.mp hx).elim (hult x) (hvlt x)) =
      listProd a u hu hult * listProd a v hv hvlt := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => exact (hv rfl).elim
      | cons y ys =>
        simp only [List.singleton_append, listProd]
    | cons y ys =>
      have hsub : ∀ z ∈ y :: ys, z < m := fun z hz ↦ hult z (List.mem_cons_of_mem _ hz)
      have hih := ih (List.cons_ne_nil y ys) hsub
      simp only [List.cons_append] at hih
      simp only [List.cons_append, listProd]
      rw [hih, mul_assoc]

/-- Semigroup range product `∏_{j=l}^r a_j` (`main.tex:284`). -/
def rangeProd {X : Type*} [Semigroup X] {m : ℕ} (a : Fin m → X) (l r : ℕ)
    (hlr : l ≤ r) (hr : r < m) : X :=
  listProd a (List.range' l (r - l + 1))
    (by
      intro hnil
      have := congrArg List.length hnil
      simp at this)
    (fun x hx ↦ by rw [List.mem_range'] at hx; omega)

theorem rangeProd_eq_listProd {X : Type*} [Semigroup X] {m : ℕ} (a : Fin m → X) (l r : ℕ)
    (hlr : l ≤ r) (hr : r < m) :
    rangeProd a l r hlr hr =
      listProd a (List.range' l (r - l + 1))
        (by intro hnil; have := congrArg List.length hnil; simp at this)
        (fun x hx ↦ by rw [List.mem_range'] at hx; omega) := by
  rfl

/-- A straight-line semigroup circuit (acyclic DAG of binary semigroup operations) taking `n`
inputs `0, ..., n - 1`, computing `numGates` binary operations, and selecting `m` output wires. -/
structure SemigroupCircuit (n m : ℕ) where
  /-- Total number of semigroup binary operations (gates). -/
  numGates : ℕ
  /-- Each gate `g` multiplies two strictly earlier wires `< n + g`. -/
  gates : ∀ g : Fin numGates, Fin (n + g.1) × Fin (n + g.1)
  /-- Output wire indices for the `m` outputs. -/
  outputs : Fin m → Fin (n + numGates)

namespace SemigroupCircuit

/-- Evaluate wire `k < n + C.numGates` of circuit `C` on inputs `a : Fin n → X` over any semigroup
`(X, *)`. -/
def eval {X : Type*} [Semigroup X] {n m : ℕ} (C : SemigroupCircuit n m)
    (a : Fin n → X) (k : Fin (n + C.numGates)) : X :=
  if hk : k.1 < n then
    a ⟨k.1, hk⟩
  else
    let g : Fin C.numGates := ⟨k.1 - n, by omega⟩
    let p := C.gates g
    C.eval a ⟨p.1.1, by have := p.1.2; dsimp only [g] at this; omega⟩ *
      C.eval a ⟨p.2.1, by have := p.2.2; dsimp only [g] at this; omega⟩
termination_by k.1
decreasing_by
  · have := p.1.2; dsimp only [g] at this; omega
  · have := p.2.2; dsimp only [g] at this; omega

theorem eval_input {X : Type*} [Semigroup X] {n m : ℕ} (C : SemigroupCircuit n m)
    (a : Fin n → X) (j : Fin n) :
    C.eval a ⟨j.1, Nat.lt_add_right C.numGates j.2⟩ = a j := by
  rw [eval]
  simp only [j.2, ↓reduceDIte]

theorem eval_gate {X : Type*} [Semigroup X] {n m : ℕ} (C : SemigroupCircuit n m)
    (a : Fin n → X) (g : Fin C.numGates) :
    C.eval a ⟨n + g.1, by omega⟩ =
      C.eval a ⟨(C.gates g).1.1, by have := (C.gates g).1.2; omega⟩ *
        C.eval a ⟨(C.gates g).2.1, by have := (C.gates g).2.2; omega⟩ := by
  conv_lhs => rw [eval]
  have hnot : ¬ (n + g.1 < n) := by omega
  simp only [hnot, ↓reduceDIte]
  have hcast : ∀ (k : ℕ) (hk : k < C.numGates), k = g.1 →
      (C.gates ⟨k, hk⟩).1.1 = (C.gates g).1.1 ∧ (C.gates ⟨k, hk⟩).2.1 = (C.gates g).2.1 := by
    intro k hk heq
    have hfg : (⟨k, hk⟩ : Fin C.numGates) = g := Fin.ext heq
    rw [hfg]
    exact ⟨rfl, rfl⟩
  have hEq := hcast (n + g.1 - n) (by omega) (Nat.add_sub_cancel_left n g.1)
  congr 1
  · congr 1; exact Fin.ext hEq.1
  · congr 1; exact Fin.ext hEq.2

/-- Circuit `C` solves an ORSP instance `Q` if it produces the exact range products over every
semigroup `(X, *)` in `Type` and every input tuple `a : Fin m → X` (`main.tex:283-286`). -/
@[expose] def Solves {m : ℕ} (C : SemigroupCircuit m m) (Q : ORSPInstance m) : Prop :=
  ∀ (X : Type) [Semigroup X] (a : Fin m → X) (i : Fin m),
    C.eval a (C.outputs i) = rangeProd a (Q.queries i).1 (Q.queries i).2 (Q.valid i).1 (Q.valid i).2

/-- Universe-polymorphic evaluation correctness (stronger than `Solves`). -/
@[expose] def SolvesUniv.{u} {m : ℕ} (C : SemigroupCircuit m m) (Q : ORSPInstance m) : Prop :=
  ∀ {X : Type u} [Semigroup X] (a : Fin m → X) (i : Fin m),
    C.eval a (C.outputs i) = rangeProd a (Q.queries i).1 (Q.queries i).2 (Q.valid i).1 (Q.valid i).2

theorem SolvesUniv.solves {m : ℕ} {C : SemigroupCircuit m m} {Q : ORSPInstance m}
    (h : SolvesUniv.{0} C Q) : C.Solves Q :=
  fun _ _ a i ↦ h a i

end SemigroupCircuit

/-! ### Incremental Gate Builder (used to construct circuits) -/

/-- Dynamic list of semigroup gates (each referencing strictly earlier wires `< n + idx`), used to
construct `SemigroupCircuit`s cleanly. -/
private structure GateBuilder (n : ℕ) where
  gates : List (ℕ × ℕ)
  valid : ∀ (g : ℕ) (hg : g < gates.length),
    (gates[g]'hg).1 < n + g ∧ (gates[g]'hg).2 < n + g

private def GateBuilder.empty (n : ℕ) : GateBuilder n where
  gates := []
  valid := fun _ hg ↦ (Nat.not_lt_zero _ hg).elim

private def GateBuilder.push {n : ℕ} (B : GateBuilder n) (u v : ℕ)
    (hu : u < n + B.gates.length) (hv : v < n + B.gates.length) : GateBuilder n where
  gates := B.gates ++ [(u, v)]
  valid := by
    intro g hg
    rw [List.length_append, List.length_singleton] at hg
    by_cases hlt : g < B.gates.length
    · rw [List.getElem_append_left hlt]
      exact B.valid g hlt
    · have heq : g = B.gates.length := by omega
      subst heq
      rw [List.getElem_append_right le_rfl]
      simpa only [Nat.sub_self, List.getElem_cons_zero] using And.intro hu hv

private def GateBuilder.toCircuit {n m : ℕ} (B : GateBuilder n)
    (outs : Fin m → Fin (n + B.gates.length)) : SemigroupCircuit n m where
  numGates := B.gates.length
  gates := fun g ↦
    (⟨(B.gates[g.1]'g.2).1, (B.valid g.1 g.2).1⟩, ⟨(B.gates[g.1]'g.2).2, (B.valid g.1 g.2).2⟩)
  outputs := outs

private def GateBuilder.eval {X : Type*} [Semigroup X] {n : ℕ} (B : GateBuilder n)
    (a : Fin n → X) (k : ℕ) (hk : k < n + B.gates.length) : X :=
  if h : k < n then
    a ⟨k, h⟩
  else
    let g := k - n
    have hg : g < B.gates.length := by omega
    let p := B.gates[g]'hg
    B.eval a p.1 (lt_trans (B.valid g hg).1 (by omega)) *
      B.eval a p.2 (lt_trans (B.valid g hg).2 (by omega))
termination_by k
decreasing_by
  · exact lt_of_lt_of_le (B.valid (k - n) (by omega)).1 (by omega)
  · exact lt_of_lt_of_le (B.valid (k - n) (by omega)).2 (by omega)

private theorem GateBuilder.eval_input {X : Type*} [Semigroup X] {n : ℕ} (B : GateBuilder n)
    (a : Fin n → X) (j : ℕ) (hj : j < n) :
    B.eval a j (by omega) = a ⟨j, hj⟩ := by
  rw [GateBuilder.eval]
  simp only [hj, ↓reduceDIte]

private theorem GateBuilder.eval_toCircuit {X : Type*} [Semigroup X] {n m : ℕ}
    (B : GateBuilder n) (outs : Fin m → Fin (n + B.gates.length)) (a : Fin n → X)
    (k : Fin (n + B.gates.length)) :
    (B.toCircuit outs).eval a k = B.eval a k.1 k.2 := by
  suffices h : ∀ (t : ℕ) (ht : t < n + B.gates.length),
      (B.toCircuit outs).eval a ⟨t, ht⟩ = B.eval a t ht from h k.1 k.2
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    have hng : (B.toCircuit outs).numGates = B.gates.length := rfl
    by_cases hlt : t < n
    · rw [SemigroupCircuit.eval_input (B.toCircuit outs) a ⟨t, hlt⟩,
        B.eval_input a t hlt]
    · have hg : t - n < B.gates.length := by omega
      have h1lt := (B.valid (t - n) hg).1
      have h2lt := (B.valid (t - n) hg).2
      have hfin : (⟨t, ht⟩ : Fin (n + (B.toCircuit outs).numGates)) =
          ⟨n + (⟨t - n, hg⟩ : Fin (B.toCircuit outs).numGates).1, by dsimp only; omega⟩ := by
        ext; dsimp only; omega
      rw [hfin, SemigroupCircuit.eval_gate (B.toCircuit outs) a ⟨t - n, hg⟩]
      conv_rhs => rw [GateBuilder.eval]
      simp only [hlt, ↓reduceDIte]
      have h1 := ih (B.gates[t - n]'hg).1 (by omega) (by omega)
      have h2 := ih (B.gates[t - n]'hg).2 (by omega) (by omega)
      exact congrArg₂ (· * ·) h1 h2

private theorem GateBuilder.eval_push_old {X : Type*} [Semigroup X] {n : ℕ} (B : GateBuilder n)
    {u v : ℕ} (hu : u < n + B.gates.length) (hv : v < n + B.gates.length) (a : Fin n → X)
    (k : ℕ) (hk : k < n + B.gates.length) :
    (B.push u v hu hv).eval a k (by simp [GateBuilder.push]; omega) = B.eval a k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [GateBuilder.eval, GateBuilder.eval]
    split_ifs with hlt
    · rfl
    · have hg : k - n < B.gates.length := by omega
      have hget : (B.push u v hu hv).gates[k - n]'(by simp [GateBuilder.push]; omega) =
          B.gates[k - n]'hg := by
        simp only [GateBuilder.push, List.getElem_append_left hg]
      have h1 := (B.valid (k - n) hg).1
      have h2 := (B.valid (k - n) hg).2
      have ih1 := ih (B.gates[k - n]'hg).1 (by omega) (by omega)
      have ih2 := ih (B.gates[k - n]'hg).2 (by omega) (by omega)
      simp only [hget, ih1, ih2]

private theorem GateBuilder.eval_push_last {X : Type*} [Semigroup X] {n : ℕ} (B : GateBuilder n)
    {u v : ℕ} (hu : u < n + B.gates.length) (hv : v < n + B.gates.length) (a : Fin n → X) :
    (B.push u v hu hv).eval a (n + B.gates.length) (by simp [GateBuilder.push]) =
      B.eval a u hu * B.eval a v hv := by
  conv_lhs => rw [GateBuilder.eval]
  have hnot : ¬ (n + B.gates.length < n) := by omega
  simp only [hnot, ↓reduceDIte]
  have hget : (B.push u v hu hv).gates[n + B.gates.length - n]'(by simp [GateBuilder.push]) =
      (u, v) := by
    simp only [Nat.add_sub_cancel_left, GateBuilder.push, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_cons_zero]
  simp only [hget]
  rw [B.eval_push_old hu hv a u hu, B.eval_push_old hu hv a v hv]

/-- Minimum number of semigroup operations required to solve an ORSP instance `Q`
(`main.tex:289-291`). -/
noncomputable def minSemigroupOps {m : ℕ} (Q : ORSPInstance m) : ℕ :=
  sInf { k : ℕ | ∃ C : SemigroupCircuit m m, C.Solves Q ∧ C.numGates = k }

private theorem exists_trivial_circuit {m : ℕ} (Q : ORSPInstance m) :
    ∃ C : SemigroupCircuit m m, C.Solves Q := by
  have hbuild_range : ∀ (B : GateBuilder m) (l r : ℕ) (hlr : l ≤ r) (hr : r < m),
      ∃ (B' : GateBuilder m) (w : ℕ) (hw : w < m + B'.gates.length)
        (hle : B.gates.length ≤ B'.gates.length),
        (∀ (X : Type) [Semigroup X] (a : Fin m → X) (k : ℕ) (hk : k < m + B.gates.length),
          B'.eval a k (by omega) = B.eval a k hk) ∧
        (∀ (X : Type) [Semigroup X] (a : Fin m → X),
          B'.eval a w hw = rangeProd a l r hlr hr) := by
    intro B l r hlr hr
    induction hlen : r - l generalizing r with
    | zero =>
      have hrl : r = l := by omega
      subst hrl
      refine ⟨B, r, by omega, le_rfl, fun _ _ _ _ _ ↦ rfl, ?_⟩
      intro X _ a
      rw [B.eval_input a r hr]
      simp only [rangeProd, Nat.sub_self, Nat.zero_add, List.range'_one, listProd]
    | succ d ih =>
      have hlr1 : l ≤ r - 1 := by omega
      rcases ih (r - 1) hlr1 (by omega) (by omega) with ⟨B1, w1, hw1, hlen1, hold1, hev1⟩
      let B2 := B1.push w1 r hw1 (by omega)
      refine ⟨B2, m + B1.gates.length, by simp [B2, GateBuilder.push],
        by simp [B2, GateBuilder.push]; omega, ?_, ?_⟩
      · intro X _ a k hk
        rw [B1.eval_push_old hw1 (by omega) a k (by omega), hold1 X a k hk]
      · intro X _ a
        rw [B1.eval_push_last hw1 (by omega) a, hev1 X a, B1.eval_input a r hr]
        simp only [rangeProd]
        have hrange : List.range' l (r - l + 1) = List.range' l (r - 1 - l + 1) ++ [r] := by
          have h1 : r - l + 1 = (r - 1 - l + 1) + 1 := by omega
          have h2 := (List.range'_append (s := l) (m := r - 1 - l + 1) (n := 1) (step := 1)).symm
          have h3 : l + 1 * (r - 1 - l + 1) = r := by omega
          simpa only [h1, h3, List.range'_one] using h2
        have hne1 : List.range' l (r - 1 - l + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp at this
        have hlt1 : ∀ x ∈ List.range' l (r - 1 - l + 1), x < m := fun x hx ↦ by
          rw [List.mem_range'] at hx; omega
        have hlt2 : ∀ x ∈ ([r] : List ℕ), x < m := fun x hx ↦ by
          simp only [List.mem_singleton] at hx; omega
        have happ := listProd_append a hne1 (List.cons_ne_nil r []) hlt1 hlt2
        simp only [listProd] at happ
        simpa only [hrange] using happ.symm
  have hbuild_all : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (B : GateBuilder m) (outs : Fin k → Fin (m + B.gates.length)),
        ∀ (X : Type) [Semigroup X] (a : Fin m → X) (i : Fin k),
          B.eval a (outs i).1 (outs i).2 =
            rangeProd a (Q.queries ⟨i.1, by omega⟩).1 (Q.queries ⟨i.1, by omega⟩).2
              (Q.valid ⟨i.1, by omega⟩).1 (Q.valid ⟨i.1, by omega⟩).2 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨GateBuilder.empty m, fun i ↦ Fin.elim0 i, fun _ _ _ i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨B1, outs1, hev1⟩
      let idx : Fin m := ⟨k, by omega⟩
      rcases hbuild_range B1 (Q.queries idx).1 (Q.queries idx).2 (Q.valid idx).1 (Q.valid idx).2
        with ⟨B2, w2, hw2, hlen2, hold2, hev2⟩
      refine ⟨B2, fun i ↦ if hlt : i.1 < k then
          ⟨(outs1 ⟨i.1, hlt⟩).1, lt_of_lt_of_le (outs1 ⟨i.1, hlt⟩).2 (by omega)⟩
        else ⟨w2, hw2⟩, ?_⟩
      intro X _ a i
      by_cases hlt : i.1 < k
      · simp only [hlt, ↓reduceDIte]
        rw [hold2 X a (outs1 ⟨i.1, hlt⟩).1 (outs1 ⟨i.1, hlt⟩).2]
        exact hev1 X a ⟨i.1, hlt⟩
      · have heq : i.1 = k := by omega
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨i.1, by omega⟩ : Fin m) = idx := Fin.ext heq
        rw [hfin]
        exact hev2 X a
  rcases hbuild_all m le_rfl with ⟨B, outs, hev⟩
  refine ⟨B.toCircuit outs, ?_⟩
  intro X _ a i
  change (B.toCircuit outs).eval a (outs i) = _
  rw [B.eval_toCircuit outs a (outs i)]
  exact hev X a i

theorem exists_minSemigroupOps {m : ℕ} (Q : ORSPInstance m) :
    ∃ C : SemigroupCircuit m m, C.Solves Q ∧ C.numGates = minSemigroupOps Q :=
  Nat.sInf_mem (s := { k : ℕ | ∃ C : SemigroupCircuit m m, C.Solves Q ∧ C.numGates = k }) (by
    rcases exists_trivial_circuit Q with ⟨C, hC⟩
    exact ⟨C.numGates, C, hC, rfl⟩)

theorem minSemigroupOps_le {m : ℕ} {Q : ORSPInstance m} (C : SemigroupCircuit m m)
    (hC : C.Solves Q) : minSemigroupOps Q ≤ C.numGates :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-! ## The ORSP String `T_Q` and its Exact Greedy LZSE Size (`main.tex:292-299`) -/

/-- Query substring `Q_i = x_{l_i} ⋯ x_{r_i}` over alphabet `ℕ` (`x_j := j`, `$_i := m + i`). -/
def orspQueryStr {m : ℕ} (Q : ORSPInstance m) (i : Fin m) : List ℕ :=
  List.range' (Q.queries i).1 ((Q.queries i).2 - (Q.queries i).1 + 1)

/-- The ORSP string `T = x_0 ⋯ x_{m-1} $_0 Q_0 $_1 Q_1 ⋯ $_{m-1} Q_{m-1} $_m`
(`main.tex:292-296`) encoded over `ℕ` with `x_j = j` (`0 ≤ j < m`) and `$_i = m + i`
(`0 ≤ i ≤ m`). -/
def orspString {m : ℕ} (Q : ORSPInstance m) : List ℕ :=
  List.range m ++
    ((List.finRange m).flatMap fun i ↦ (m + i.1) :: orspQueryStr Q i) ++
    [2 * m]

theorem orspString_eq {m : ℕ} (Q : ORSPInstance m) :
    orspString Q =
      List.range m ++
        ((List.finRange m).flatMap fun i ↦ (m + i.1) :: orspQueryStr Q i) ++
        [2 * m] := by
  rfl

theorem orspQueryStr_ne_nil {m : ℕ} (Q : ORSPInstance m) (i : Fin m) :
    orspQueryStr Q i ≠ [] := by
  intro h; have := congrArg List.length h; simp [orspQueryStr] at this

theorem mem_orspQueryStr_lt {m : ℕ} (Q : ORSPInstance m) (i : Fin m) {c : ℕ}
    (hc : c ∈ orspQueryStr Q i) : c < m := by
  simp only [orspQueryStr, List.mem_range'] at hc
  have := Q.valid i
  omega

theorem rangeProd_eq_listProd_orspQueryStr {X : Type*} [Semigroup X] {m : ℕ}
    (Q : ORSPInstance m) (a : Fin m → X) (i : Fin m) :
    rangeProd a (Q.queries i).1 (Q.queries i).2 (Q.valid i).1 (Q.valid i).2 =
      listProd a (orspQueryStr Q i) (orspQueryStr_ne_nil Q i)
        (fun _ hc ↦ mem_orspQueryStr_lt Q i hc) := by
  rfl

theorem length_orspString_ge {m : ℕ} (Q : ORSPInstance m) :
    3 * m + 1 ≤ (orspString Q).length := by
  simp only [orspString, List.length_append, List.length_range, List.length_singleton,
    List.length_flatMap]
  have hsum : 2 * m ≤ ((List.finRange m).map
      (fun i : Fin m ↦ ((m + i.1) :: orspQueryStr Q i).length)).sum := by
    have h1 : ∀ l : List (Fin m), 2 * l.length ≤
        (l.map (fun i : Fin m ↦ ((m + i.1) :: orspQueryStr Q i).length)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        have hhead : 2 ≤ ((m + a.1) :: orspQueryStr Q a).length := by
          simp only [List.length_cons, orspQueryStr, List.length_range']; omega
        rw [List.length_cons, List.map_cons, List.sum_cons]
        omega
    simpa only [List.length_finRange] using h1 (List.finRange m)
  omega

private def orspMidFactors {m : ℕ} (Q : ORSPInstance m) : List (LZSEFactor ℕ) :=
  (List.finRange m).flatMap fun i ↦
    [LZSEFactor.char (m + i.1), LZSEFactor.copy (Q.queries i).1 (Q.queries i).2]

private theorem length_flatMap_pair {α β : Type*} (f g : α → β) (l : List α) :
    (l.flatMap fun a ↦ [f a, g a]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

private theorem getElem_flatMap_pair {α β : Type*} (f g : α → β) (l : List α) (j : ℕ)
    (hj : j < 2 * l.length) :
    (l.flatMap fun a ↦ [f a, g a])[j]'(by rw [length_flatMap_pair]; exact hj) =
      if j % 2 = 0 then f (l[j / 2]'(by omega)) else g (l[j / 2]'(by omega)) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp
      | succ j =>
        have hstep := ih j (by simp only [List.length_cons] at hj; omega)
        have hmod : (j + 2) % 2 = j % 2 := by omega
        have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
          hmod, hdiv] using hstep

private theorem length_orspMidFactors {m : ℕ} (Q : ORSPInstance m) :
    (orspMidFactors Q).length = 2 * m := by
  simpa only [orspMidFactors, List.length_finRange] using
    length_flatMap_pair (fun i : Fin m ↦ LZSEFactor.char (m + i.1))
      (fun i : Fin m ↦ LZSEFactor.copy (Q.queries i).1 (Q.queries i).2) (List.finRange m)

private theorem getElem_orspMidFactors {m : ℕ} (Q : ORSPInstance m) (t : ℕ) (ht : t < 2 * m) :
    (orspMidFactors Q)[t]'(by rw [length_orspMidFactors]; exact ht) =
      if t % 2 = 0 then LZSEFactor.char (m + t / 2)
      else LZSEFactor.copy (Q.queries ⟨t / 2, by omega⟩).1 (Q.queries ⟨t / 2, by omega⟩).2 := by
  have h := getElem_flatMap_pair
    (fun i : Fin m ↦ LZSEFactor.char (m + i.1))
    (fun i : Fin m ↦ LZSEFactor.copy (Q.queries i).1 (Q.queries i).2)
    (List.finRange m) t (by simpa only [List.length_finRange] using ht)
  simpa only [orspMidFactors, List.getElem_finRange, Fin.cast_mk] using h

/-- Explicit greedy LZSE factorization of `orspString Q` with exact size `3 * m + 1`
(`main.tex:298-299`). -/
private def orspGreedyLZSE {m : ℕ} (Q : ORSPInstance m) : LZSEFactorization ℕ where
  factors :=
    (List.range m).map LZSEFactor.char ++ orspMidFactors Q ++ [LZSEFactor.char (2 * m)]
  valid := by
    intro k hk
    have hp1 : ((List.range m).map LZSEFactor.char).length = m := by simp
    have hp2 : (orspMidFactors Q).length = 2 * m := length_orspMidFactors Q
    have hlen_all : ((List.range m).map LZSEFactor.char ++ orspMidFactors Q ++
        [LZSEFactor.char (2 * m)]).length = 3 * m + 1 := by
      simp only [List.length_append, hp1, hp2, List.length_singleton]; omega
    by_cases h1 : k < m
    · rw [List.getElem_append_left (by simp only [List.length_append, hp1, hp2]; omega),
        List.getElem_append_left (by omega)]
      simp
    · by_cases h2 : k < 3 * m
      · rw [List.getElem_append_left (by simp only [List.length_append, hp1, hp2]; omega),
          List.getElem_append_right (by omega)]
        simp only [hp1, getElem_orspMidFactors Q (k - m) (by omega)]
        split_ifs
        · trivial
        · have hv := Q.valid ⟨(k - m) / 2, by omega⟩
          exact ⟨hv.1, by omega⟩
      · rw [List.getElem_append_right (by simp only [List.length_append, hp1, hp2]; omega)]
        have heq : k - ((List.range m).map LZSEFactor.char ++ orspMidFactors Q).length = 0 := by
          simp only [List.length_append, hp1, hp2]; omega
        simp only [heq, List.getElem_cons_zero]

/-- Exact greedy LZSE size of `orspString Q` (`main.tex:298-299`): `z_se^g(T_Q) = 3m + 1`. -/
theorem greedyLZSESize_orspString {m : ℕ} (Q : ORSPInstance m) :
    greedyLZSESize (orspString Q) = 3 * m + 1 := by
  set F := orspGreedyLZSE Q
  have hp1 : ((List.range m).map LZSEFactor.char).length = m := by simp
  have hp2 : (orspMidFactors Q).length = 2 * m := length_orspMidFactors Q
  have hFsize : F.size = 3 * m + 1 := by
    simp only [F, orspGreedyLZSE, LZSEFactorization.size_eq_length_factors, List.length_append,
      hp1, hp2, List.length_singleton]
    omega
  have hFlen : F.factors.length = 3 * m + 1 := hFsize
  have hget_lt : ∀ j (hj : j < m), F.factors[j]'(by omega) = .char j := by
    intro j hj
    simp only [F, orspGreedyLZSE]
    rw [List.getElem_append_left (by simp only [List.length_append, hp1, hp2]; omega),
      List.getElem_append_left (by omega)]
    simp
  have hget_mid : ∀ t (ht : t < 2 * m),
      F.factors[m + t]'(by omega) =
        if t % 2 = 0 then LZSEFactor.char (m + t / 2)
        else LZSEFactor.copy (Q.queries ⟨t / 2, by omega⟩).1 (Q.queries ⟨t / 2, by omega⟩).2 := by
    intro t ht
    simp only [F, orspGreedyLZSE]
    rw [List.getElem_append_left (by simp only [List.length_append, hp1, hp2]; omega),
      List.getElem_append_right (by omega)]
    simp only [hp1, Nat.add_sub_cancel_left, getElem_orspMidFactors Q t ht]
  have hget_last : F.factors[3 * m]'(by omega) = .char (2 * m) := by
    simp only [F, orspGreedyLZSE]
    rw [List.getElem_append_right (by simp only [List.length_append, hp1, hp2]; omega)]
    have heq : 3 * m - ((List.range m).map LZSEFactor.char ++ orspMidFactors Q).length = 0 := by
      simp only [List.length_append, hp1, hp2]; omega
    simp only [heq, List.getElem_cons_zero]
  have hfstr_lt : ∀ j (hj : j < m), F.factorStr j = [j] :=
    fun j hj ↦ F.factorStr_char (by omega) (hget_lt j hj)
  have hfstr_delim : ∀ i : Fin m, F.factorStr (m + 2 * i.1) = [m + i.1] := by
    intro i
    have h1 := hget_mid (2 * i.1) (by omega)
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)] at h1
    exact F.factorStr_char (by omega) h1
  have hcr_vars : ∀ l r, l ≤ r → r < m → F.concatRange l r = List.range' l (r - l + 1) := by
    intro l r hlr hr
    induction hlen : r - l generalizing r with
    | zero =>
      have hrl : r = l := by omega
      subst hrl
      simp [F.concatRange_self, hfstr_lt r hr]
    | succ d ih =>
      have hr1 : r = (r - 1) + 1 := by omega
      have hlr1 : l ≤ r - 1 := by omega
      rw [hr1, F.concatRange_succ hlr1, ih (r - 1) hlr1 (by omega) (by omega), ← hr1, hfstr_lt r hr]
      have hrange := (List.range'_append (s := l) (m := d + 1) (n := 1) (step := 1)).symm
      have hlast : l + 1 * (d + 1) = r := by omega
      rw [hrange, hlast, List.range'_one]
  have hfstr_copy : ∀ i : Fin m, F.factorStr (m + 2 * i.1 + 1) = orspQueryStr Q i := by
    intro i
    have h1 := hget_mid (2 * i.1 + 1) (by omega)
    have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
    simp only [hmod, ↓reduceIte, hdiv] at h1
    rw [F.factorStr_copy (by omega) (by simpa only [Nat.add_assoc] using h1)]
    exact hcr_vars _ _ (Q.valid i).1 (Q.valid i).2
  have hfstr_last : F.factorStr (3 * m) = [2 * m] :=
    F.factorStr_char (by omega) hget_last
  have hexp_F : F.expand = orspString Q := by
    have hfl : F.expand = ((List.range F.size).map F.factorStr).flatten := by
      have hrange : List.range F.size = List.range' 0 (F.size - 1 - 0 + 1) := by
        rw [List.range_eq_range', show F.size - 1 - 0 + 1 = F.size by omega]
      rw [hrange]
      have hcr : F.concatRange 0 (F.size - 1) =
          ((List.range' 0 (F.size - 1 - 0 + 1)).map F.factorStr).flatten := by
        have hgen : ∀ r, F.concatRange 0 r = ((List.range' 0 (r + 1)).map F.factorStr).flatten := by
          intro r
          induction r with
          | zero => simp [F.concatRange_self]
          | succ r ih =>
            rw [F.concatRange_succ (Nat.zero_le r), ih]
            have hr := (List.range'_append (s := 0) (m := r + 1) (n := 1) (step := 1)).symm
            simp only [Nat.zero_add, Nat.one_mul, List.range'_one] at hr
            rw [hr, List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_singleton]
        simpa only [Nat.sub_zero] using hgen (F.size - 1)
      rw [← hcr, F.concatRange_eq_extract (Nat.zero_le _) (by omega),
        F.posL_zero, List.drop_zero, Nat.sub_zero, ← F.posL_succ,
        show F.size - 1 + 1 = F.size by omega, F.posL_size, List.take_length]
    rw [hfl, hFsize]
    have hsplit : List.range (3 * m + 1) =
        List.range m ++ List.range' m (2 * m) ++ [3 * m] := by
      rw [List.range_succ, List.range_eq_range', List.range_eq_range']
      have h := (List.range'_append (s := 0) (m := m) (n := 2 * m) (step := 1)).symm
      simp only [Nat.zero_add, Nat.one_mul, show m + 2 * m = 3 * m by omega] at h
      rw [h]
    rw [hsplit, List.map_append, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_append, List.flatten_singleton, hfstr_last]
    have hpart1 : ((List.range m).map F.factorStr).flatten = List.range m := by
      have hmap : (List.range m).map F.factorStr = (List.range m).map (fun j ↦ [j]) :=
        List.map_congr_left fun j hj ↦ hfstr_lt j (List.mem_range.mp hj)
      rw [hmap]
      induction List.range m with
      | nil => rfl
      | cons a as ih => simp [ih]
    have hpart2 : ((List.range' m (2 * m)).map F.factorStr).flatten =
        ((List.finRange m).flatMap fun i ↦ (m + i.1) :: orspQueryStr Q i) := by
      have hgen : ∀ k (hk : k ≤ m),
          ((List.range' m (2 * k)).map F.factorStr).flatten =
            ((List.range k).flatMap fun j ↦
              if hj : j < m then (m + j) :: orspQueryStr Q ⟨j, hj⟩ else []) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hr1 : List.range' m (2 * (k + 1)) =
              List.range' m (2 * k) ++ [m + 2 * k, m + 2 * k + 1] := by
            have h := (List.range'_append (s := m) (m := 2 * k) (n := 2) (step := 1)).symm
            have h2 : List.range' (m + 2 * k) 2 = [m + 2 * k, m + 2 * k + 1] := by
              simp [List.range'_succ]
            simpa only [Nat.one_mul, show 2 * (k + 1) = 2 * k + 2 by omega, h2] using h
          rw [hr1, List.map_append, List.flatten_append, ih (by omega), List.range_succ,
            List.flatMap_append, List.flatMap_singleton]
          have hkm : k < m := by omega
          simp only [hkm, ↓reduceDIte, List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, List.append_nil, hfstr_delim ⟨k, hkm⟩, hfstr_copy ⟨k, hkm⟩,
            List.singleton_append]
      rw [hgen m le_rfl]
      have hfin : ∀ (l : List (Fin m)),
          (l.flatMap fun i ↦ (m + i.1) :: orspQueryStr Q i) =
            ((l.map Fin.val).flatMap fun j ↦
              if hj : j < m then (m + j) :: orspQueryStr Q ⟨j, hj⟩ else []) := by
        intro l
        induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.flatMap_cons, List.map_cons, a.2, ↓reduceDIte, ih]
      rw [hfin (List.finRange m)]
      have hmap_val : (List.finRange m).map Fin.val = List.range m := by
        apply List.ext_getElem (by simp)
        intro i h1 h2; simp
      rw [hmap_val]
    rw [hpart1, hpart2, orspString]
  have hmem_factor : ∀ j (hj : j < F.size) (c : ℕ), c ∈ F.factorStr j →
      (j < m → c = j) ∧
      (∀ i : Fin m, j = m + 2 * i.1 → c = m + i.1) ∧
      (∀ i : Fin m, j = m + 2 * i.1 + 1 → c < m) ∧
      (j = 3 * m → c = 2 * m) := by
    intro j hj c hc
    refine ⟨fun h1 ↦ ?_, fun i h2 ↦ ?_, fun i h3 ↦ ?_, fun h4 ↦ ?_⟩
    · rw [hfstr_lt j h1, List.mem_singleton] at hc; exact hc
    · rw [h2, hfstr_delim i, List.mem_singleton] at hc; exact hc
    · rw [h3, hfstr_copy i] at hc; exact mem_orspQueryStr_lt Q i hc
    · rw [h4, hfstr_last, List.mem_singleton] at hc; exact hc
  have hmem_cr : ∀ l r c, l ≤ r → r < F.size → c ∈ F.concatRange l r →
      ∃ j, l ≤ j ∧ j ≤ r ∧ c ∈ F.factorStr j := by
    intro l r c hlr hr hc
    induction hlen : r - l generalizing r with
    | zero =>
      have hrl : r = l := by omega
      subst hrl
      rw [F.concatRange_self] at hc
      exact ⟨r, le_rfl, le_rfl, hc⟩
    | succ d ih =>
      have hr1 : r = (r - 1) + 1 := by omega
      have hlr1 : l ≤ r - 1 := by omega
      rw [hr1, F.concatRange_succ hlr1, List.mem_append] at hc
      rcases hc with h1 | h2
      · rcases ih (r - 1) hlr1 (by omega) h1 (by omega) with ⟨j, hj1, hj2, hcj⟩
        exact ⟨j, hj1, by omega, hcj⟩
      · exact ⟨r, by omega, le_rfl, by simpa only [← hr1] using h2⟩
  -- Helper: any character `c ≥ m` appearing in factor `j < 3 * m` forces `m + 2 * (c - m) = j`
  have hdelim_idx : ∀ j (hj : j < F.size) (c : ℕ), c ∈ F.factorStr j → m ≤ c → c < 2 * m →
      j = m + 2 * (c - m) := by
    intro j hj c hc hcm hc2m
    have hm := hmem_factor j hj c hc
    by_cases hj1 : j < m
    · have := hm.1 hj1; omega
    · by_cases hj2 : j < 3 * m
      · set t' := j - m
        by_cases hev' : t' % 2 = 0
        · have hceq := hm.2.1 ⟨t' / 2, by omega⟩ (by dsimp only; omega)
          dsimp only at hceq; omega
        · have hclt := hm.2.2.1 ⟨t' / 2, by omega⟩ (by dsimp only; omega)
          omega
      · have hceq := hm.2.2.2 (by omega); omega
  have h2m_idx : ∀ j (hj : j < F.size), 2 * m ∈ F.factorStr j → j = 3 * m := by
    intro j hj hc
    have hm := hmem_factor j hj (2 * m) hc
    by_cases hj1 : j < m
    · have := hm.1 hj1; omega
    · by_cases hj2 : j < 3 * m
      · set t' := j - m
        by_cases hev' : t' % 2 = 0
        · have hceq := hm.2.1 ⟨t' / 2, by omega⟩ (by dsimp only; omega)
          dsimp only at hceq; omega
        · have hclt := hm.2.2.1 ⟨t' / 2, by omega⟩ (by dsimp only; omega)
          omega
      · omega
  have hgreedy : IsGreedyLZSE F := by
    intro k hk
    have hnew_char : ∀ c, F.factorStr k = [c] →
        (∀ j < k, c ∉ F.factorStr j) →
        ∀ l r, l ≤ r → r < k → ¬ (F.concatRange l r <+: F.expand.drop (F.posL k)) := by
      intro c hfk hfresh l r hlr hr hpref
      have hne_cr : F.concatRange l r ≠ [] := by
        intro hnil
        have hlen := F.length_concatRange hlr
        rw [hnil, List.length_nil] at hlen
        have h1 : F.factorLen l ≤ ∑ j ∈ Finset.Icc l r, F.factorLen j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩)
        have h2 := F.factorLen_pos (show l < F.size by omega)
        omega
      have hhead_exp : [c] <+: F.expand.drop (F.posL k) := by
        rw [← hfk]; exact F.factorStr_isPrefix_drop hk
      cases hcr_eq : F.concatRange l r with
      | nil => exact hne_cr hcr_eq
      | cons x xs =>
        rw [hcr_eq] at hpref
        rcases hpref with ⟨s1, hs1⟩
        rcases hhead_exp with ⟨s2, hs2⟩
        have hx : x = c := by
          have := hs1.trans hs2.symm
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at this
          exact this.1
        have hcin : c ∈ F.concatRange l r := by rw [hcr_eq, hx]; exact List.mem_cons_self
        rcases hmem_cr l r c hlr (by omega) hcin with ⟨j, _, hjr, hcj⟩
        exact hfresh j (by omega) hcj
    by_cases h1 : k < m
    · have hfresh : ∀ j < k, k ∉ F.factorStr j := by
        intro j hj hmem
        have := (hmem_factor j (by omega) k hmem).1 (by omega)
        omega
      have hno := hnew_char k (hfstr_lt k h1) hfresh
      exact ⟨fun l r hlr hr hp ↦ (hno l r hlr hr hp).elim, fun _ _ ↦ hno⟩
    · by_cases h2 : k < 3 * m
      · set t := k - m
        have ht : t < 2 * m := by omega
        by_cases heven : t % 2 = 0
        · let i : Fin m := ⟨t / 2, by omega⟩
          have hk_eq : k = m + 2 * i.1 := by dsimp only [i]; omega
          have hfresh : ∀ j < k, m + i.1 ∉ F.factorStr j := by
            intro j hj hmem
            have := hdelim_idx j (by omega) (m + i.1) hmem (by omega) (by omega)
            omega
          have hno := hnew_char (m + i.1) (hk_eq ▸ hfstr_delim i) hfresh
          exact ⟨fun l r hlr hr hp ↦ (hno l r hlr hr hp).elim, fun _ _ ↦ hno⟩
        · let i : Fin m := ⟨t / 2, by omega⟩
          have hk_eq : k = m + 2 * i.1 + 1 := by dsimp only [i]; omega
          have hk_copy : F.factors[k]'hk = .copy (Q.queries i).1 (Q.queries i).2 := by
            have hm := hget_mid t ht
            simp only [heven, ↓reduceIte] at hm
            simpa only [show m + t = k by omega] using hm
          constructor
          · intro l r hlr hr hpref
            by_contra hgt
            push Not at hgt
            have hk1_lt : k + 1 < F.size := by omega
            have hnext_char : F.factorStr (k + 1) = [m + i.1 + 1] := by
              by_cases hlast_i : i.1 + 1 < m
              · have hnext_eq : k + 1 = m + 2 * (i.1 + 1) := by omega
                rw [hnext_eq]
                exact hfstr_delim ⟨i.1 + 1, hlast_i⟩
              · have hnext_eq : k + 1 = 3 * m := by omega
                rw [hnext_eq, hfstr_last, show m + i.1 + 1 = 2 * m by omega]
            have hmem_cr_next : m + i.1 + 1 ∈ F.concatRange l r := by
              have hidx : F.factorLen k < (F.concatRange l r).length := hgt
              have hget_cr : (F.concatRange l r)[F.factorLen k]'hidx = m + i.1 + 1 := by
                rcases hpref with ⟨suf, hsuf⟩
                have hdrop_len : F.factorLen k < (F.expand.drop (F.posL k)).length := by
                  rw [← hsuf, List.length_append]; omega
                have hget1 : (F.expand.drop (F.posL k))[F.factorLen k]'hdrop_len =
                    (F.concatRange l r)[F.factorLen k]'hidx := by
                  simp only [← hsuf, List.getElem_append_left hidx]
                have hget2 : (F.expand.drop (F.posL k))[F.factorLen k]'hdrop_len =
                    m + i.1 + 1 := by
                  have hpos : F.posL k + F.factorLen k = F.posL (k + 1) + 0 := by
                    rw [Nat.add_zero, ← F.posR_eq_posL_add, ← F.posL_succ]
                  have h0 : 0 < F.factorLen (k + 1) := F.factorLen_pos hk1_lt
                  have hg := (F.getElem_expand_of_pos hk1_lt h0).2
                  rw [List.getElem_drop]
                  simp only [hpos, hg, hnext_char, List.getElem_cons_zero]
                exact hget1.symm.trans hget2
              rw [← hget_cr]
              exact List.getElem_mem hidx
            rcases hmem_cr l r (m + i.1 + 1) hlr (by omega) hmem_cr_next with ⟨j, _, hjr, hcj⟩
            by_cases hlast_i : i.1 + 1 < m
            · have := hdelim_idx j (by omega) (m + i.1 + 1) hcj (by omega) (by omega)
              omega
            · have h2m_eq : m + i.1 + 1 = 2 * m := by omega
              have := h2m_idx j (by omega) (h2m_eq ▸ hcj)
              omega
          · intro c hc
            rw [hk_copy] at hc
            exact nomatch hc
      · have hk_eq : k = 3 * m := by omega
        have hfresh : ∀ j < k, 2 * m ∉ F.factorStr j := by
          intro j hj hmem
          have := h2m_idx j (by omega) hmem
          omega
        have hno := hnew_char (2 * m) (hk_eq ▸ hfstr_last) hfresh
        exact ⟨fun l r hlr hr hp ↦ (hno l r hlr hr hp).elim, fun _ _ ↦ hno⟩
  have hsz := hgreedy.size_eq_greedyLZSESize
  rw [hexp_F, hFsize] at hsz
  exact hsz.symm

end

end Papers.arxiv_2506_20107
