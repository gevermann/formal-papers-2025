module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.QBF.Assignment
public import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Section 3: Subdivided Diamond-Chain Arenas, DAG Structure & Pathwidth ≤ 2

This module formalizes the quantifier-prefix semantics and subdivided diamond-chain DAG arenas
underlying the Fijalkow–Horn QBF reduction in Section 3 of Bose et al. (*Generalised Reachability
Games Revisited*, `main.tex:266–351`), including the formal proof that every such arena is a DAG
with sink self-loops of undirected pathwidth at most `2` (`main.tex:267`).

## Main definitions

* `Papers.arxiv_2509_14091.QBFGameEval`: evaluation of a quantifier prefix `qs : List (Bool × ℕ)`
  (`true` = `∃`, `false` = `∀`) over a predicate on truth assignments.
* `Papers.arxiv_2509_14091.lastVarIdx`: last binding index of a variable in `qs`.
* `Papers.arxiv_2509_14091.diamondChainAdj`, `Papers.arxiv_2509_14091.diamondChainArena`:
  subdivided diamond-chain DAG with `k` diamonds, branch length `L ≥ 1`, `D` isolated dummy sinks,
  and arbitrary target matrix.

## Main results

* `Papers.arxiv_2509_14091.updates_eq_getElem_lastVarIdx`: variable lookup in `QBF.updates` even
  with repeated quantifiers.
* `Papers.arxiv_2509_14091.diamondChainArena_isDAGWithSinkLoops`: every diamond-chain arena is
  a DAG with sink self-loops.
* `Papers.arxiv_2509_14091.diamondChainArena_hasPathwidthLe_two`,
  `Papers.arxiv_2509_14091.diamondChainArena_pathwidth_le_two`: the underlying undirected graph
  has pathwidth at most `2` (`main.tex:267`).
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Logic.PL

/-! ### Quantifier Prefix Semantics & Last Variable Binding -/

/-- Semantics of a quantifier prefix `qs : List (Bool × ℕ)` (`true` = `∃`/Eve, `false` = `∀`/Adam)
over an arbitrary predicate `P : (ℕ → Bool) → Prop` starting from assignment `σ`. -/
@[expose]
def QBFGameEval : List (Bool × ℕ) → (ℕ → Bool) → ((ℕ → Bool) → Prop) → Prop
  | [], σ, P => P σ
  | (true, v) :: qs, σ, P => ∃ b : Bool, QBFGameEval qs (Function.update σ v b) P
  | (false, v) :: qs, σ, P => ∀ b : Bool, QBFGameEval qs (Function.update σ v b) P

/-- Evaluation of an empty quantifier prefix. -/
theorem qbfGameEval_nil (σ : ℕ → Bool) (P : (ℕ → Bool) → Prop) :
    QBFGameEval [] σ P ↔ P σ := Iff.rfl

/-- Evaluation of an existential quantifier step. -/
theorem qbfGameEval_cons_true (v : ℕ) (qs : List (Bool × ℕ)) (σ : ℕ → Bool)
    (P : (ℕ → Bool) → Prop) :
    QBFGameEval ((true, v) :: qs) σ P ↔ ∃ b : Bool, QBFGameEval qs (Function.update σ v b) P :=
  Iff.rfl

/-- Evaluation of a universal quantifier step. -/
theorem qbfGameEval_cons_false (v : ℕ) (qs : List (Bool × ℕ)) (σ : ℕ → Bool)
    (P : (ℕ → Bool) → Prop) :
    QBFGameEval ((false, v) :: qs) σ P ↔ ∀ b : Bool, QBFGameEval qs (Function.update σ v b) P :=
  Iff.rfl

/-- Congruence for `QBFGameEval`. -/
theorem qbfGameEval_congr {qs : List (Bool × ℕ)} {σ : ℕ → Bool} {P Q : (ℕ → Bool) → Prop}
    (h : ∀ τ, P τ ↔ Q τ) : QBFGameEval qs σ P ↔ QBFGameEval qs σ Q := by
  induction qs generalizing σ with
  | nil => exact h σ
  | cons q qs ih =>
    rcases q with ⟨_ | _, v⟩
    · exact forall_congr' fun _ => ih
    · exact exists_congr fun _ => ih

/-- Concatenation law for `QBFGameEval`. -/
theorem qbfGameEval_append (qs₁ qs₂ : List (Bool × ℕ)) (σ : ℕ → Bool) (P : (ℕ → Bool) → Prop) :
    QBFGameEval (qs₁ ++ qs₂) σ P ↔
      QBFGameEval qs₁ σ (fun τ => QBFGameEval qs₂ τ P) := by
  induction qs₁ generalizing σ with
  | nil => rfl
  | cons q qs₁ ih =>
    rcases q with ⟨_ | _, v⟩
    · exact forall_congr' fun _ => ih _
    · exact exists_congr fun _ => ih _

/-- Relation between `QBFGameEval` on alternating `(∃, ∀)` pairs and `QBF.rounds`. -/
theorem qbfGameEval_rounds_iff (ps : List (ℕ × ℕ)) (ψ : QBF ℕ) (σ : ℕ → Bool) :
    QBFGameEval (ps.flatMap fun p => [(true, p.1), (false, p.2)]) σ (fun τ => ψ.eval τ = true) ↔
      (QBF.rounds ps ψ).eval σ = true := by
  induction ps generalizing σ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, QBFGameEval,
      QBF.rounds, List.foldr_cons, QBF.eval_ex_eq_true_iff, QBF.eval_all_eq_true_iff]
    exact exists_congr fun _ => forall_congr' fun _ => ih _

/-- Existence of a sequence of bits for an all-existential prefix. -/
theorem qbfGameEval_exists_list (vs : List ℕ) (σ : ℕ → Bool) (P : (ℕ → Bool) → Prop) :
    QBFGameEval (vs.map fun v => (true, v)) σ P ↔
      ∃ bs : List Bool, bs.length = vs.length ∧ P (QBF.updates σ vs bs) := by
  induction vs generalizing σ with
  | nil =>
    simp only [List.map_nil, QBFGameEval, List.length_nil]
    exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨bs, hbs, h⟩ => by
      obtain rfl := List.length_eq_zero_iff.mp hbs; exact h⟩
  | cons v vs ih =>
    simp only [List.map_cons, QBFGameEval, ih, List.length_cons]
    constructor
    · rintro ⟨b, bs, hlen, hP⟩
      exact ⟨b :: bs, by simp [hlen], hP⟩
    · rintro ⟨bs, hlen, hP⟩
      cases bs with
      | nil => simp at hlen
      | cons b bs => exact ⟨b, bs, by simpa using hlen, hP⟩

/-- Last index in `qs` binding variable `v`, or `qs.length` if `v` does not occur in `qs`. -/
@[expose]
def lastVarIdx (qs : List (Bool × ℕ)) (v : ℕ) : ℕ :=
  (List.range qs.length).foldl
    (fun acc i => if (qs.getD i (false, 0)).2 == v then i else acc)
    qs.length

private theorem lastVarIdx_aux (qs : List (Bool × ℕ)) (v : ℕ) (m : ℕ) (hm : m ≤ qs.length) :
    let res := (List.range m).foldl
      (fun acc i => if (qs.getD i (false, 0)).2 == v then i else acc) qs.length
    (res < m ∧ (qs.getD res (false, 0)).2 = v ∧
      ∀ j, res < j → j < m → (qs.getD j (false, 0)).2 ≠ v) ∨
    (res = qs.length ∧ ∀ j < m, (qs.getD j (false, 0)).2 ≠ v) := by
  induction m with
  | zero =>
    right; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have ihm := ih (by omega)
    dsimp only at ihm ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hv : (qs.getD m (false, 0)).2 = v
    · simp only [beq_iff_eq.mpr hv, ↓reduceIte]
      left; exact ⟨Nat.lt_succ_self m, hv, fun j hj1 hj2 => by omega⟩
    · simp only [beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ↓reduceIte]
      rcases ihm with ⟨hlt, heq, hmax⟩ | ⟨hdef, hnone⟩
      · left
        refine ⟨by omega, heq, fun j hj1 hj2 => ?_⟩
        by_cases hjm : j < m
        · exact hmax j hj1 hjm
        · have hjeq : j = m := by omega
          subst hjeq; exact hv
      · right
        refine ⟨hdef, fun j hj => ?_⟩
        by_cases hjm : j < m
        · exact hnone j hjm
        · have hjeq : j = m := by omega
          subst hjeq; exact hv

/-- If `v ∈ qs.map Prod.snd`, then `lastVarIdx qs v < qs.length`, binds `v`, and no later index
binds `v`. -/
theorem lastVarIdx_lt_of_mem {qs : List (Bool × ℕ)} {v : ℕ} (hv : v ∈ qs.map Prod.snd) :
    ∃ h : lastVarIdx qs v < qs.length,
      (qs[lastVarIdx qs v]'h).2 = v ∧
      ∀ j (hj : j < qs.length), lastVarIdx qs v < j → (qs[j]'hj).2 ≠ v := by
  rcases lastVarIdx_aux qs v qs.length le_rfl with ⟨hlt, heq, hmax⟩ | ⟨_, hnone⟩
  · have hlt' : lastVarIdx qs v < qs.length := hlt
    refine ⟨hlt', ?_, fun j hj hgt => ?_⟩
    · change (qs.getD (lastVarIdx qs v) (false, 0)).2 = v at heq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some] at heq
      exact heq
    · have hm := hmax j hgt hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hm
      exact hm
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact absurd (by simp [List.getD, List.getElem?_eq_getElem hj]) (hnone j hj)

/-- `QBF.updates` at a bound variable reads the bit at `lastVarIdx qs v`, even if `qs` has
repeated variables. -/
theorem updates_eq_getElem_lastVarIdx (qs : List (Bool × ℕ)) (σ : ℕ → Bool)
    (bs : List Bool) (hlen : bs.length = qs.length) {v : ℕ} (hv : v ∈ qs.map Prod.snd) :
    QBF.updates σ (qs.map Prod.snd) bs v =
      bs[lastVarIdx qs v]'(by rw [hlen]; exact (lastVarIdx_lt_of_mem hv).1) := by
  obtain ⟨hidx, hvar, hmax⟩ := lastVarIdx_lt_of_mem hv
  have hgen : ∀ (l : List ℕ) (xs : List Bool) (τ : ℕ → Bool) (idx : ℕ) (h1 : idx < l.length)
      (h2 : xs.length = l.length),
      l[idx]'h1 = v → (∀ j (hj : j < l.length), idx < j → l[j]'hj ≠ v) →
      QBF.updates τ l xs v = xs[idx]'(by omega) := by
    intro l
    induction l with
    | nil => intro _ _ _ h1; exact absurd h1 (Nat.not_lt_zero _)
    | cons a l ih =>
      intro xs τ idx h1 h2 hval hgt
      cases xs with
      | nil => simp at h2
      | cons b xs =>
        cases idx with
        | zero =>
          simp only [List.getElem_cons_zero] at hval ⊢
          subst hval
          rw [QBF.updates, QBF.updates_of_notMem]
          · exact Function.update_self _ _ _
          · intro hmem
            obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hmem
            exact hgt (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.zero_lt_succ j) hjv
        | succ idx' =>
          simp only [List.getElem_cons_succ] at hval ⊢
          rw [QBF.updates]
          exact ih xs (Function.update τ a b) idx' (by simpa using h1) (by simpa using h2) hval
            (fun j hj hlt =>
              hgt (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.succ_lt_succ hlt))
  exact hgen (qs.map Prod.snd) bs σ (lastVarIdx qs v) (by simpa using hidx) (by simpa using hlen)
    (by simpa using hvar) (fun j hj hlt => by
      simp only [List.length_map] at hj
      simpa [List.getElem_map] using hmax j hj hlt)

/-! ### Subdivided Diamond-Chain Arenas: DAG & Pathwidth ≤ 2 -/

/-- Adjacency predicate of a subdivided diamond-chain DAG with `k` diamonds, branch length
`L ≥ 1`, and `D` isolated dummy sinks (`N = k * (2 * L + 1) + 1 + D`). -/
@[expose]
def diamondChainAdj (k L : ℕ) (x y : ℕ) : Bool :=
  let stride := 2 * L + 1
  if x < k * stride then
    let i := x / stride
    let r := x % stride
    if r = 0 then
      decide (y = i * stride + 1) || decide (y = i * stride + 1 + L)
    else if r < L then
      decide (y = x + 1)
    else if r = L then
      decide (y = (i + 1) * stride)
    else if r < 2 * L then
      decide (y = x + 1)
    else
      decide (y = (i + 1) * stride)
  else
    decide (y = x)

/-- Adjacency at a choice vertex `x < k * (2 * L + 1)` with `x % (2 * L + 1) = 0`. -/
theorem diamondChainAdj_choice {k L x y : ℕ} (hx : x < k * (2 * L + 1))
    (hr : x % (2 * L + 1) = 0) :
    diamondChainAdj k L x y =
      (decide (y = x / (2 * L + 1) * (2 * L + 1) + 1) ||
        decide (y = x / (2 * L + 1) * (2 * L + 1) + 1 + L)) := by
  simp [diamondChainAdj, hx, hr]

/-- Adjacency on an interior true-branch vertex (`0 < r < L`). -/
theorem diamondChainAdj_true_step {k L x y : ℕ} (hx : x < k * (2 * L + 1))
    (hr0 : x % (2 * L + 1) ≠ 0) (hrL : x % (2 * L + 1) < L) :
    diamondChainAdj k L x y = decide (y = x + 1) := by
  simp [diamondChainAdj, hx, hr0, hrL]

/-- Adjacency at the end of a true branch (`r = L`, `r ≠ 0`). -/
theorem diamondChainAdj_true_end {k L x y : ℕ} (hx : x < k * (2 * L + 1))
    (hr0 : x % (2 * L + 1) ≠ 0) (hreq : x % (2 * L + 1) = L) :
    diamondChainAdj k L x y = decide (y = (x / (2 * L + 1) + 1) * (2 * L + 1)) := by
  simp [diamondChainAdj, hx, hreq, show L ≠ 0 by omega]

/-- Adjacency on an interior false-branch vertex (`L < r < 2 * L`). -/
theorem diamondChainAdj_false_step {k L x y : ℕ} (hx : x < k * (2 * L + 1))
    (hr0 : x % (2 * L + 1) ≠ 0) (hrL : ¬ x % (2 * L + 1) < L) (hreq : x % (2 * L + 1) ≠ L)
    (hr2L : x % (2 * L + 1) < 2 * L) :
    diamondChainAdj k L x y = decide (y = x + 1) := by
  simp [diamondChainAdj, hx, hr0, hrL, hreq, hr2L]

/-- Adjacency at the end of a false branch (`r ≥ 2 * L`, `r ≠ 0`, `r ≠ L`). -/
theorem diamondChainAdj_false_end {k L x y : ℕ} (hx : x < k * (2 * L + 1))
    (hr0 : x % (2 * L + 1) ≠ 0) (hrL : ¬ x % (2 * L + 1) < L) (hreq : x % (2 * L + 1) ≠ L)
    (hr2L : ¬ x % (2 * L + 1) < 2 * L) :
    diamondChainAdj k L x y = decide (y = (x / (2 * L + 1) + 1) * (2 * L + 1)) := by
  simp [diamondChainAdj, hx, hr0, hrL, hreq, hr2L]

/-- Adjacency at a sink vertex `x ≥ k * (2 * L + 1)` is a self-loop. -/
theorem diamondChainAdj_of_ge {k L x y : ℕ} (hx : ¬ x < k * (2 * L + 1)) :
    diamondChainAdj k L x y = decide (y = x) := by
  simp [diamondChainAdj, hx]

/-- Every non-choice vertex in `diamondChainAdj` has a unique outgoing neighbor. -/
theorem diamondChainAdj_unique_of_nonChoice {k L x y₁ y₂ : ℕ}
    (hnc : ¬ (x < k * (2 * L + 1) ∧ x % (2 * L + 1) = 0))
    (h1 : diamondChainAdj k L x y₁ = true) (h2 : diamondChainAdj k L x y₂ = true) :
    y₁ = y₂ := by
  unfold diamondChainAdj at h1 h2
  by_cases hx : x < k * (2 * L + 1)
  · have hr0 : x % (2 * L + 1) ≠ 0 := fun hr => hnc ⟨hx, hr⟩
    simp only [hx, hr0, ↓reduceIte] at h1 h2
    split_ifs at h1 h2 <;> simp only [decide_eq_true_eq] at h1 h2 <;> exact h1.trans h2.symm
  · simp only [hx, ↓reduceIte, decide_eq_true_eq] at h1 h2
    exact h1.trans h2.symm

/-- Build a `GenReachGame` on the subdivided diamond-chain DAG with quantifier ownership `qs`,
branch length `L ≥ 1`, `D` isolated dummy sinks, and target matrix `targets`. -/
@[expose]
def diamondChainArena (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ) (numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool) : GenReachGame where
  numVerts := qs.length * (2 * L + 1) + 1 + D
  adj u v := diamondChainAdj qs.length L u.val v.val
  deadlockFree := by
    intro u
    by_cases hu : u.val < qs.length * (2 * L + 1)
    · have hi : u.val / (2 * L + 1) < qs.length :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hu (Nat.mul_comm _ _))
      have hdm : u.val / (2 * L + 1) * (2 * L + 1) + u.val % (2 * L + 1) = u.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod u.val (2 * L + 1)
      have hrm : u.val % (2 * L + 1) < 2 * L + 1 := Nat.mod_lt _ (by omega)
      have hstep : (u.val / (2 * L + 1) + 1) * (2 * L + 1) ≤ qs.length * (2 * L + 1) :=
        Nat.mul_le_mul_right _ hi
      have hmul : (u.val / (2 * L + 1) + 1) * (2 * L + 1) =
          u.val / (2 * L + 1) * (2 * L + 1) + (2 * L + 1) := by ring
      by_cases hr0 : u.val % (2 * L + 1) = 0
      · refine ⟨⟨u.val / (2 * L + 1) * (2 * L + 1) + 1, by omega⟩, ?_⟩
        simp [diamondChainAdj, hu, hr0]
      · by_cases hrL : u.val % (2 * L + 1) < L
        · refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
          simp [diamondChainAdj, hu, hr0, hrL]
        · by_cases hreqL : u.val % (2 * L + 1) = L
          · refine ⟨⟨(u.val / (2 * L + 1) + 1) * (2 * L + 1), by omega⟩, ?_⟩
            simp [diamondChainAdj, hu, hreqL, show L ≠ 0 by omega]
          · by_cases hr2L : u.val % (2 * L + 1) < 2 * L
            · refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
              simp [diamondChainAdj, hu, hr0, hrL, hreqL, hr2L]
            · refine ⟨⟨(u.val / (2 * L + 1) + 1) * (2 * L + 1), by omega⟩, ?_⟩
              simp [diamondChainAdj, hu, hr0, hrL, hreqL, hr2L]
    · refine ⟨u, ?_⟩
      simp [diamondChainAdj, hu]
  isEve u :=
    let stride := 2 * L + 1
    if h : u.val < qs.length * stride ∧ u.val % stride = 0 then
      (qs.getD (u.val / stride) (true, 0)).1
    else true
  start := ⟨0, by omega⟩
  numTargets := numTargets
  targets := targets

/-- Vertex count of `diamondChainArena`. -/
theorem diamondChainArena_numVerts (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool) :
    (diamondChainArena qs L hL D numTargets targets).numVerts =
      qs.length * (2 * L + 1) + 1 + D := rfl

/-- Adjacency predicate of `diamondChainArena`. -/
theorem diamondChainArena_adj (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool)
    (u v : Fin (diamondChainArena qs L hL D numTargets targets).numVerts) :
    (diamondChainArena qs L hL D numTargets targets).adj u v =
      diamondChainAdj qs.length L u.val v.val := rfl

/-- Ownership predicate of `diamondChainArena`. -/
theorem diamondChainArena_isEve (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool)
    (u : Fin (diamondChainArena qs L hL D numTargets targets).numVerts) :
    (diamondChainArena qs L hL D numTargets targets).isEve u =
      if u.val < qs.length * (2 * L + 1) ∧ u.val % (2 * L + 1) = 0 then
        (qs.getD (u.val / (2 * L + 1)) (true, 0)).1
      else true := rfl

/-- Start vertex of `diamondChainArena`. -/
theorem diamondChainArena_start (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool) :
    (diamondChainArena qs L hL D numTargets targets).start.val = 0 := rfl

/-- Target count of `diamondChainArena`. -/
theorem diamondChainArena_numTargets (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L)
    (D numTargets : ℕ) (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool) :
    (diamondChainArena qs L hL D numTargets targets).numTargets = numTargets := rfl

/-- Target membership of `diamondChainArena`. -/
theorem diamondChainArena_targets (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool)
    (i : Fin numTargets) (v : Fin (qs.length * (2 * L + 1) + 1 + D)) :
    (diamondChainArena qs L hL D numTargets targets).targets i v = targets i v := rfl

/-- Every subdivided diamond-chain arena is a DAG with sink self-loops (`main.tex:267`). -/
theorem diamondChainArena_isDAGWithSinkLoops (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool) :
    (diamondChainArena qs L hL D numTargets targets).IsDAGWithSinkLoops := by
  let stride := 2 * L + 1
  constructor
  · refine ⟨Fin.val, fun u v hadj hne => ?_⟩
    change diamondChainAdj qs.length L u.val v.val = true at hadj
    by_cases hu : u.val < qs.length * stride
    · have hdm : u.val / (2 * L + 1) * (2 * L + 1) + u.val % (2 * L + 1) = u.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod u.val (2 * L + 1)
      have hrm : u.val % (2 * L + 1) < 2 * L + 1 := Nat.mod_lt _ (by omega)
      simp only [diamondChainAdj, stride, hu, ↓reduceIte] at hadj
      split_ifs at hadj with hr0 hrL hreqL hr2L
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hadj
        rcases hadj with h | h <;> omega
      · simp only [decide_eq_true_eq] at hadj; omega
      · simp only [decide_eq_true_eq] at hadj
        have : (u.val / (2 * L + 1) + 1) * (2 * L + 1) =
            u.val / (2 * L + 1) * (2 * L + 1) + (2 * L + 1) := by ring
        omega
      · simp only [decide_eq_true_eq] at hadj; omega
      · simp only [decide_eq_true_eq] at hadj
        have : (u.val / (2 * L + 1) + 1) * (2 * L + 1) =
            u.val / (2 * L + 1) * (2 * L + 1) + (2 * L + 1) := by ring
        omega
    · simp only [diamondChainAdj, stride, hu, ↓reduceIte, decide_eq_true_eq] at hadj
      exact absurd (Fin.ext hadj.symm) hne
  · intro u v hself hadj
    change diamondChainAdj qs.length L u.val u.val = true at hself
    change diamondChainAdj qs.length L u.val v.val = true at hadj
    by_cases hu : u.val < qs.length * (2 * L + 1)
    · have hdm : u.val / (2 * L + 1) * (2 * L + 1) + u.val % (2 * L + 1) = u.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod u.val (2 * L + 1)
      have hrm : u.val % (2 * L + 1) < 2 * L + 1 := Nat.mod_lt _ (by omega)
      simp only [diamondChainAdj, hu, ↓reduceIte] at hself
      split_ifs at hself with hr0 hrL hreqL hr2L
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hself
        rcases hself with h | h <;> omega
      · simp only [decide_eq_true_eq] at hself; omega
      · simp only [decide_eq_true_eq] at hself
        have : (u.val / (2 * L + 1) + 1) * (2 * L + 1) =
            u.val / (2 * L + 1) * (2 * L + 1) + (2 * L + 1) := by ring
        omega
      · simp only [decide_eq_true_eq] at hself; omega
      · simp only [decide_eq_true_eq] at hself
        have : (u.val / (2 * L + 1) + 1) * (2 * L + 1) =
            u.val / (2 * L + 1) * (2 * L + 1) + (2 * L + 1) := by ring
        omega
    · simp only [diamondChainAdj, hu, ↓reduceIte, decide_eq_true_eq] at hadj
      exact Fin.ext hadj

/-- Explicit width-`≤ 2` path decomposition bags for `diamondChainArena`.
Number of bags: `k * (2 * L) + 1 + D`. -/
private def dcBagFinset (k L : ℕ) (hL : 0 < L) (D : ℕ)
    (b : Fin (k * (2 * L) + 1 + D)) : Finset (Fin (k * (2 * L + 1) + 1 + D)) :=
  if hb : b.val < k * (2 * L) then
    let i := b.val / (2 * L)
    let s := b.val % (2 * L)
    have hi : i < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hb (Nat.mul_comm _ _))
    have hci : i * (2 * L + 1) < k * (2 * L + 1) + 1 + D := by
      have : i * (2 * L + 1) < k * (2 * L + 1) := Nat.mul_lt_mul_of_pos_right hi (by omega)
      omega
    have hci1 : (i + 1) * (2 * L + 1) < k * (2 * L + 1) + 1 + D := by
      have : (i + 1) * (2 * L + 1) ≤ k * (2 * L + 1) := Nat.mul_le_mul_right _ hi
      omega
    have hmul : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
    if hsL : s < L then
      if hsL1 : s + 1 < L then
        {⟨i * (2 * L + 1), hci⟩, ⟨i * (2 * L + 1) + 1 + s, by omega⟩,
          ⟨i * (2 * L + 1) + 1 + (s + 1), by omega⟩}
      else
        {⟨i * (2 * L + 1), hci⟩, ⟨i * (2 * L + 1) + 1 + s, by omega⟩,
          ⟨(i + 1) * (2 * L + 1), hci1⟩}
    else
      let r := s - L
      have hrL : r < L := by have := Nat.mod_lt b.val (show 0 < 2 * L by omega); omega
      if hr0 : r = 0 then
        {⟨i * (2 * L + 1), hci⟩, ⟨i * (2 * L + 1) + 1 + L, by omega⟩,
          ⟨(i + 1) * (2 * L + 1), hci1⟩}
      else
        {⟨i * (2 * L + 1) + 1 + L + (r - 1), by omega⟩,
          ⟨i * (2 * L + 1) + 1 + L + r, by omega⟩, ⟨(i + 1) * (2 * L + 1), hci1⟩}
  else if hbeq : b.val = k * (2 * L) then
    {⟨k * (2 * L + 1), by omega⟩}
  else
    {⟨k * (2 * L + 1) + (b.val - k * (2 * L)), by omega⟩}

private def dcLo (k L : ℕ) (x : ℕ) : ℕ :=
  if x < k * (2 * L + 1) then
    let i := x / (2 * L + 1)
    let r := x % (2 * L + 1)
    if r = 0 then
      if i = 0 then 0 else (i - 1) * (2 * L) + (L - 1)
    else if r ≤ L then
      i * (2 * L) + (if r = 1 then 0 else r - 2)
    else
      i * (2 * L) + L + (r - L - 1)
  else if x = k * (2 * L + 1) then
    if k = 0 then 0 else (k - 1) * (2 * L) + (L - 1)
  else
    k * (2 * L) + (x - k * (2 * L + 1))

private def dcHi (k L : ℕ) (x : ℕ) : ℕ :=
  if x < k * (2 * L + 1) then
    let i := x / (2 * L + 1)
    let r := x % (2 * L + 1)
    if r = 0 then
      i * (2 * L) + L
    else if r ≤ L then
      i * (2 * L) + (r - 1)
    else
      i * (2 * L) + L + (if r < 2 * L then r - L else L - 1)
  else if x = k * (2 * L + 1) then
    k * (2 * L)
  else
    k * (2 * L) + (x - k * (2 * L + 1))

private theorem pred_mul_add_self (a b : ℕ) (ha : a ≠ 0) : (a - 1) * b + b = a * b := by
  cases a with
  | zero => exact absurd rfl ha
  | succ a => simp [Nat.add_mul]

private theorem mem_dcBagFinset_iff (k L : ℕ) (hL : 0 < L) (D : ℕ)
    (b : Fin (k * (2 * L) + 1 + D)) (v : Fin (k * (2 * L + 1) + 1 + D)) :
    v ∈ dcBagFinset k L hL D b ↔ dcLo k L v.val ≤ b.val ∧ b.val ≤ dcHi k L v.val := by
  have h2L : 0 < 2 * L := by omega
  have hst : 0 < 2 * L + 1 := by omega
  have hdm_v : v.val / (2 * L + 1) * (2 * L + 1) + v.val % (2 * L + 1) = v.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod v.val (2 * L + 1)
  have hrm_v : v.val % (2 * L + 1) < 2 * L + 1 := Nat.mod_lt _ hst
  unfold dcBagFinset
  by_cases hb : b.val < k * (2 * L)
  · simp only [hb, ↓reduceDIte]
    set i := b.val / (2 * L)
    set s := b.val % (2 * L)
    have hi : i < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hb (Nat.mul_comm _ _))
    have hdm_b : i * (2 * L) + s = b.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod b.val (2 * L)
    have hs_lt : s < 2 * L := Nat.mod_lt _ h2L
    have hci_lo : dcLo k L (i * (2 * L + 1)) ≤ b.val := by
      have hlt : i * (2 * L + 1) < k * (2 * L + 1) := Nat.mul_lt_mul_of_pos_right hi hst
      have hdiv : (i * (2 * L + 1)) / (2 * L + 1) = i := Nat.mul_div_cancel i hst
      have hmod : (i * (2 * L + 1)) % (2 * L + 1) = 0 := Nat.mul_mod_left i (2 * L + 1)
      simp only [dcLo, hlt, ↓reduceIte, hdiv, hmod]
      split_ifs with hi0
      · exact Nat.zero_le _
      · have := pred_mul_add_self i (2 * L) hi0; omega
    have hci_hi : dcHi k L (i * (2 * L + 1)) = i * (2 * L) + L := by
      have hlt : i * (2 * L + 1) < k * (2 * L + 1) := Nat.mul_lt_mul_of_pos_right hi hst
      have hdiv : (i * (2 * L + 1)) / (2 * L + 1) = i := Nat.mul_div_cancel i hst
      have hmod : (i * (2 * L + 1)) % (2 * L + 1) = 0 := Nat.mul_mod_left i (2 * L + 1)
      simp [dcHi, hlt, hdiv, hmod]
    have hci1_lo : dcLo k L ((i + 1) * (2 * L + 1)) = i * (2 * L) + (L - 1) := by
      by_cases hi1 : i + 1 < k
      · have hlt : (i + 1) * (2 * L + 1) < k * (2 * L + 1) := Nat.mul_lt_mul_of_pos_right hi1 hst
        have hdiv : ((i + 1) * (2 * L + 1)) / (2 * L + 1) = i + 1 := Nat.mul_div_cancel (i + 1) hst
        have hmod : ((i + 1) * (2 * L + 1)) % (2 * L + 1) = 0 :=
          Nat.mul_mod_left (i + 1) (2 * L + 1)
        simp [dcLo, hlt, hdiv, hmod]
      · have hik : i + 1 = k := by omega
        have hk0 : k ≠ 0 := by rw [← hik]; exact Nat.succ_ne_zero i
        have hk1 : k - 1 = i := by rw [← hik]; exact Nat.add_sub_cancel i 1
        simp [dcLo, hik, hk0, hk1]
    have hci1_hi : b.val ≤ dcHi k L ((i + 1) * (2 * L + 1)) := by
      by_cases hi1 : i + 1 < k
      · have hlt : (i + 1) * (2 * L + 1) < k * (2 * L + 1) := Nat.mul_lt_mul_of_pos_right hi1 hst
        have hdiv : ((i + 1) * (2 * L + 1)) / (2 * L + 1) = i + 1 := Nat.mul_div_cancel (i + 1) hst
        have hmod : ((i + 1) * (2 * L + 1)) % (2 * L + 1) = 0 :=
          Nat.mul_mod_left (i + 1) (2 * L + 1)
        simp only [dcHi, hlt, ↓reduceIte, hdiv, hmod]
        have : (i + 1) * (2 * L) = i * (2 * L) + 2 * L := by ring
        omega
      · have hik : i + 1 = k := by omega
        simp only [dcHi, hik, lt_irrefl, ↓reduceIte]
        omega
    have hiff_t : ∀ (r : ℕ) (hr : r < L),
        dcLo k L (i * (2 * L + 1) + 1 + r) = i * (2 * L) + (if r = 0 then 0 else r - 1) ∧
        dcHi k L (i * (2 * L + 1) + 1 + r) = i * (2 * L) + r := by
      intro r hr
      have hlt : i * (2 * L + 1) + 1 + r < k * (2 * L + 1) := by
        have h1 : (i + 1) * (2 * L + 1) ≤ k * (2 * L + 1) := Nat.mul_le_mul_right _ hi
        have h2 : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
        omega
      have hdiv : (i * (2 * L + 1) + 1 + r) / (2 * L + 1) = i := by
        rw [show i * (2 * L + 1) + 1 + r = (1 + r) + (2 * L + 1) * i by ring,
          Nat.add_mul_div_left _ _ hst, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (i * (2 * L + 1) + 1 + r) % (2 * L + 1) = 1 + r := by
        rw [show i * (2 * L + 1) + 1 + r = (1 + r) + (2 * L + 1) * i by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [dcLo, dcHi, hlt, ↓reduceIte, hdiv, hmod,
        show 1 + r ≠ 0 by omega, show 1 + r ≤ L by omega]
      constructor
      · split_ifs <;> omega
      · omega
    have hiff_f : ∀ (r : ℕ) (hr : r < L),
        dcLo k L (i * (2 * L + 1) + 1 + L + r) = i * (2 * L) + L + r ∧
        dcHi k L (i * (2 * L + 1) + 1 + L + r) =
          i * (2 * L) + L + (if r + 1 < L then r + 1 else r) := by
      intro r hr
      have hlt : i * (2 * L + 1) + 1 + L + r < k * (2 * L + 1) := by
        have h1 : (i + 1) * (2 * L + 1) ≤ k * (2 * L + 1) := Nat.mul_le_mul_right _ hi
        have h2 : (i + 1) * (2 * L + 1) = i * (2 * L + 1) + (2 * L + 1) := by ring
        omega
      have hdiv : (i * (2 * L + 1) + 1 + L + r) / (2 * L + 1) = i := by
        rw [show i * (2 * L + 1) + 1 + L + r = (1 + L + r) + (2 * L + 1) * i by ring,
          Nat.add_mul_div_left _ _ hst, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (i * (2 * L + 1) + 1 + L + r) % (2 * L + 1) = 1 + L + r := by
        rw [show i * (2 * L + 1) + 1 + L + r = (1 + L + r) + (2 * L + 1) * i by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [dcLo, dcHi, hlt, ↓reduceIte, hdiv, hmod,
        show 1 + L + r ≠ 0 by omega, show ¬ 1 + L + r ≤ L by omega]
      constructor
      · omega
      · split_ifs <;> omega
    have hbwd : dcLo k L v.val ≤ b.val → b.val ≤ dcHi k L v.val →
        (v.val = i * (2 * L + 1) ∧ s ≤ L) ∨
        (v.val = (i + 1) * (2 * L + 1) ∧ L - 1 ≤ s) ∨
        (∃ r < L, v.val = i * (2 * L + 1) + 1 + r ∧ s ≤ r ∧ (r = 0 ∨ r - 1 ≤ s)) ∨
        (∃ r < L, v.val = i * (2 * L + 1) + 1 + L + r ∧ L + r ≤ s ∧ s ≤ L + r + 1) := by
      intro hlo hhi
      by_cases hv : v.val < k * (2 * L + 1)
      · simp only [dcLo, dcHi, hv, ↓reduceIte] at hlo hhi
        set iv := v.val / (2 * L + 1)
        set rv := v.val % (2 * L + 1)
        have hiv_lt : iv < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hv (Nat.mul_comm _ _))
        by_cases hrv0 : rv = 0
        · simp only [hrv0, ↓reduceIte] at hlo hhi
          have hv_eq : v.val = iv * (2 * L + 1) := by omega
          by_cases hiv_eq : iv = i
          · left; exact ⟨by rw [hv_eq, hiv_eq], by rw [hiv_eq] at hhi; omega⟩
          · by_cases hiv_next : iv = i + 1
            · right; left; exact ⟨by rw [hv_eq, hiv_next], by
                have hsub : iv - 1 = i := by rw [hiv_next]; exact Nat.add_sub_cancel i 1
                have hiv0 : iv ≠ 0 := by rw [hiv_next]; exact Nat.succ_ne_zero i
                simp only [hiv0, ↓reduceIte, hsub] at hlo
                omega⟩
            · exfalso
              by_cases hlt : iv < i
              · have : (iv + 1) * (2 * L) ≤ i * (2 * L) := Nat.mul_le_mul_right _ hlt
                have : (iv + 1) * (2 * L) = iv * (2 * L) + 2 * L := by ring
                omega
              · have hiv0 : iv ≠ 0 := fun h0 => by
                  rw [h0] at hlt hiv_eq; exact hiv_eq (Nat.eq_zero_of_not_pos (by omega)).symm
                simp only [hiv0, ↓reduceIte] at hlo
                have : (i + 1) * (2 * L) ≤ (iv - 1) * (2 * L) :=
                  Nat.mul_le_mul_right _ (by omega)
                have : (i + 1) * (2 * L) = i * (2 * L) + 2 * L := by ring
                omega
        · by_cases hrvL : rv ≤ L
          · simp only [hrv0, hrvL, ↓reduceIte] at hlo hhi
            have hiv_eq : iv = i := by
              by_contra hne
              by_cases hlt : iv < i
              · have : (iv + 1) * (2 * L) ≤ i * (2 * L) := Nat.mul_le_mul_right _ hlt
                have : (iv + 1) * (2 * L) = iv * (2 * L) + 2 * L := by ring
                omega
              · have : (i + 1) * (2 * L) ≤ iv * (2 * L) := Nat.mul_le_mul_right _ (by omega)
                have : (i + 1) * (2 * L) = i * (2 * L) + 2 * L := by ring
                omega
            right; right; left
            refine ⟨rv - 1, by omega, by rw [← hdm_v, hiv_eq]; omega, by
              rw [hiv_eq] at hhi; omega, ?_⟩
            rw [hiv_eq] at hlo
            split_ifs at hlo <;> omega
          · simp only [hrv0, hrvL, ↓reduceIte] at hlo hhi
            have hiv_eq : iv = i := by
              by_contra hne
              by_cases hlt : iv < i
              · have : (iv + 1) * (2 * L) ≤ i * (2 * L) := Nat.mul_le_mul_right _ hlt
                have : (iv + 1) * (2 * L) = iv * (2 * L) + 2 * L := by ring
                split_ifs at hhi <;> omega
              · have : (i + 1) * (2 * L) ≤ iv * (2 * L) := Nat.mul_le_mul_right _ (by omega)
                have : (i + 1) * (2 * L) = i * (2 * L) + 2 * L := by ring
                omega
            right; right; right
            refine ⟨rv - L - 1, by omega, by rw [← hdm_v, hiv_eq]; omega, by
              rw [hiv_eq] at hlo; omega, ?_⟩
            rw [hiv_eq] at hhi
            split_ifs at hhi <;> omega
      · by_cases hveq : v.val = k * (2 * L + 1)
        · simp only [dcLo, hveq, lt_irrefl, ↓reduceIte] at hlo
          have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hi)
          simp only [hk0, ↓reduceIte] at hlo
          have hik : i + 1 = k := by
            by_contra hne
            have : (i + 1) * (2 * L) ≤ (k - 1) * (2 * L) := Nat.mul_le_mul_right _ (by omega)
            have : (i + 1) * (2 * L) = i * (2 * L) + 2 * L := by ring
            omega
          have hk1 : k - 1 = i := by rw [← hik]; exact Nat.add_sub_cancel i 1
          rw [hk1] at hlo
          right; left; exact ⟨by rw [hveq, ← hik], by omega⟩
        · simp only [dcLo, hv, hveq, ↓reduceIte] at hlo
          omega
    split_ifs with hsL hsL1 hr0
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro (h | h | h)
        · rw [h]; exact ⟨hci_lo, by rw [hci_hi]; omega⟩
        · rw [h]; obtain ⟨h1, h2⟩ := hiff_t s hsL
          rw [h1, h2]; split_ifs <;> omega
        · rw [h]; obtain ⟨h1, h2⟩ := hiff_t (s + 1) hsL1
          rw [h1, h2]; split_ifs <;> omega
      · rintro ⟨hlo, hhi⟩
        rcases hbwd hlo hhi with ⟨hv, _⟩ | ⟨_, hsge⟩ | ⟨r, hr, hv, h1, h2⟩ | ⟨r, _, _, h1, _⟩
        · exact Or.inl hv
        · exact absurd hsge (Nat.lt_sub_of_add_lt hsL1).not_ge
        · have : r = s ∨ r = s + 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inr (Or.inl hv)
          · exact Or.inr (Or.inr hv)
        · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro (h | h | h)
        · rw [h]; exact ⟨hci_lo, by rw [hci_hi]; omega⟩
        · rw [h]; obtain ⟨h1, h2⟩ := hiff_t s hsL
          rw [h1, h2]; split_ifs <;> omega
        · rw [h]; exact ⟨by rw [hci1_lo]; omega, hci1_hi⟩
      · rintro ⟨hlo, hhi⟩
        rcases hbwd hlo hhi with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨r, hr, hv, h1, h2⟩ | ⟨r, _, _, h1, _⟩
        · exact Or.inl hv
        · exact Or.inr (Or.inr hv)
        · have : r = s := by omega
          subst this; exact Or.inr (Or.inl hv)
        · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro (h | h | h)
        · rw [h]; exact ⟨hci_lo, by rw [hci_hi]; omega⟩
        · rw [h]; obtain ⟨h1, h2⟩ := hiff_f 0 hL
          rw [Nat.add_zero] at h1 h2
          rw [h1, h2]; split_ifs <;> omega
        · rw [h]; exact ⟨by rw [hci1_lo]; omega, hci1_hi⟩
      · rintro ⟨hlo, hhi⟩
        rcases hbwd hlo hhi with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨r, hr, _, h1, _⟩ | ⟨r, hr, hv, h1, _⟩
        · exact Or.inl hv
        · exact Or.inr (Or.inr hv)
        · omega
        · have : r = 0 := by omega
          subst this; exact Or.inr (Or.inl (by simpa using hv))
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro (h | h | h)
        · rw [h]; obtain ⟨h1, h2⟩ := hiff_f (s - L - 1) (by omega)
          rw [h1, h2]; split_ifs <;> omega
        · rw [h]; obtain ⟨h1, h2⟩ := hiff_f (s - L) (by omega)
          rw [h1, h2]; split_ifs <;> omega
        · rw [h]; exact ⟨by rw [hci1_lo]; omega, hci1_hi⟩
      · rintro ⟨hlo, hhi⟩
        rcases hbwd hlo hhi with ⟨_, hsle⟩ | ⟨hv, _⟩ | ⟨r, hr, _, h1, _⟩ | ⟨r, hr, hv, h1, h2⟩
        · omega
        · exact Or.inr (Or.inr hv)
        · omega
        · have : r = s - L - 1 ∨ r = s - L := by omega
          rcases this with rfl | rfl
          · exact Or.inl hv
          · exact Or.inr (Or.inl hv)
  · simp only [hb, ↓reduceDIte]
    split_ifs with hbeq
    · simp only [Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro hv
        rw [hv, hbeq]
        simp only [dcLo, dcHi, lt_irrefl, ↓reduceIte]
        split_ifs with hk0
        · omega
        · have := pred_mul_add_self k (2 * L) hk0; omega
      · rintro ⟨hlo, hhi⟩
        by_cases hv : v.val < k * (2 * L + 1)
        · exfalso
          simp only [dcHi, hv, ↓reduceIte] at hhi
          set iv := v.val / (2 * L + 1)
          have hiv : iv < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hv (Nat.mul_comm _ _))
          have hstep : (iv + 1) * (2 * L) ≤ k * (2 * L) := Nat.mul_le_mul_right _ hiv
          have hmul : (iv + 1) * (2 * L) = iv * (2 * L) + 2 * L := by ring
          split_ifs at hhi <;> omega
        · by_cases hveq : v.val = k * (2 * L + 1)
          · exact hveq
          · simp only [dcLo, hv, hveq, ↓reduceIte] at hlo
            omega
    · simp only [Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro hv
        have hgt : ¬ v.val < k * (2 * L + 1) := by omega
        have hne : v.val ≠ k * (2 * L + 1) := by omega
        simp only [dcLo, dcHi, hgt, hne, ↓reduceIte]
        omega
      · rintro ⟨hlo, hhi⟩
        by_cases hv : v.val < k * (2 * L + 1)
        · exfalso
          simp only [dcHi, hv, ↓reduceIte] at hhi
          set iv := v.val / (2 * L + 1)
          have hiv : iv < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hv (Nat.mul_comm _ _))
          have hstep : (iv + 1) * (2 * L) ≤ k * (2 * L) := Nat.mul_le_mul_right _ hiv
          have hmul : (iv + 1) * (2 * L) = iv * (2 * L) + 2 * L := by ring
          split_ifs at hhi <;> omega
        · by_cases hveq : v.val = k * (2 * L + 1)
          · simp only [dcHi, hveq, lt_irrefl, ↓reduceIte] at hhi
            omega
          · simp only [dcLo, dcHi, hv, hveq, ↓reduceIte] at hlo hhi
            omega

/-- Every subdivided diamond-chain arena has pathwidth at most `2` (`main.tex:267`). -/
theorem diamondChainArena_hasPathwidthLe_two (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool) :
    (diamondChainArena qs L hL D numTargets targets).simpleGraph.HasPathwidthLe 2 := by
  let k := qs.length
  let X : Fin (k * (2 * L) + 1 + D) → Set (Fin (k * (2 * L + 1) + 1 + D)) :=
    fun b => ↑(dcBagFinset k L hL D b)
  have hmem : ∀ (b : Fin (k * (2 * L) + 1 + D)) (v : Fin (k * (2 * L + 1) + 1 + D)),
      v ∈ X b ↔ dcLo k L v.val ≤ b.val ∧ b.val ≤ dcHi k L v.val := fun b v => by
    simp only [X, Finset.mem_coe]
    exact mem_dcBagFinset_iff k L hL D b v
  refine ⟨k * (2 * L) + 1 + D, X, ⟨by omega, ?_, ?_, ?_⟩, fun b => ?_⟩
  · -- Vertex cover
    ext v
    simp only [Set.mem_univ, iff_true]
    have hlo_le : dcLo k L v.val ≤ dcHi k L v.val ∧ dcLo k L v.val < k * (2 * L) + 1 + D := by
      have hv_lt : v.val < k * (2 * L + 1) + 1 + D := v.isLt
      by_cases hv : v.val < k * (2 * L + 1)
      · simp only [dcLo, dcHi, hv, ↓reduceIte]
        set iv := v.val / (2 * L + 1)
        have hiv : iv < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hv (Nat.mul_comm _ _))
        have hstep : (iv + 1) * (2 * L) ≤ k * (2 * L) := Nat.mul_le_mul_right _ hiv
        have hmul : (iv + 1) * (2 * L) = iv * (2 * L) + 2 * L := by ring
        by_cases hr0 : v.val % (2 * L + 1) = 0
        · simp only [hr0, ↓reduceIte]
          split_ifs with hiv0
          · omega
          · have := pred_mul_add_self iv (2 * L) hiv0; omega
        · by_cases hrL : v.val % (2 * L + 1) ≤ L
          · simp only [hr0, hrL, ↓reduceIte]
            split_ifs <;> omega
          · have hrm : v.val % (2 * L + 1) < 2 * L + 1 := Nat.mod_lt _ (by omega)
            simp only [hr0, hrL, ↓reduceIte]
            split_ifs <;> omega
      · by_cases hveq : v.val = k * (2 * L + 1)
        · simp only [dcLo, dcHi, hveq, lt_irrefl, ↓reduceIte]
          split_ifs with hk0
          · omega
          · have := pred_mul_add_self k (2 * L) hk0; omega
        · simp only [dcLo, dcHi, hv, hveq, ↓reduceIte]
          omega
    exact Set.mem_iUnion.mpr ⟨⟨dcLo k L v.val, hlo_le.2⟩, (hmem _ v).mpr ⟨le_rfl, hlo_le.1⟩⟩
  · -- Edge cover: every directed edge shares an explicit bag `b`
    have hdiv_mod : ∀ i t, t < 2 * L →
        (i * (2 * L) + t) / (2 * L) = i ∧ (i * (2 * L) + t) % (2 * L) = t := fun i t ht => by
      have h2L : 0 < 2 * L := by omega
      constructor
      · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ h2L,
          Nat.div_eq_of_lt ht, Nat.zero_add]
      · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    have hdir : ∀ u v : Fin (k * (2 * L + 1) + 1 + D), u ≠ v →
        diamondChainAdj k L u.val v.val = true →
        ∃ b : Fin (k * (2 * L) + 1 + D), u ∈ X b ∧ v ∈ X b := by
      intro u v hne hadj
      by_cases hu : u.val < k * (2 * L + 1)
      · simp only [diamondChainAdj, hu, ↓reduceIte] at hadj
        set i := u.val / (2 * L + 1)
        set r := u.val % (2 * L + 1)
        have hi : i < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hu (Nat.mul_comm _ _))
        have hdm : i * (2 * L + 1) + r = u.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod u.val (2 * L + 1)
        have hrm : r < 2 * L + 1 := Nat.mod_lt _ (by omega)
        have hstep : (i + 1) * (2 * L) ≤ k * (2 * L) := Nat.mul_le_mul_right _ hi
        have hmul : (i + 1) * (2 * L) = i * (2 * L) + 2 * L := by ring
        split_ifs at hadj with hr0 hrL hreqL hr2L
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hadj
          rcases hadj with hv | hv
          · refine ⟨⟨i * (2 * L), by omega⟩, ?_, ?_⟩
            all_goals
              have hltb : i * (2 * L) < k * (2 * L) := by omega
              obtain ⟨hd, hm⟩ := hdiv_mod i 0 (by omega)
              rw [Nat.add_zero] at hd hm
              simp only [X, Finset.mem_coe, dcBagFinset, hltb, ↓reduceDIte, hd, hm, hL]
              split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;>
                omega
          · refine ⟨⟨i * (2 * L) + L, by omega⟩, ?_, ?_⟩
            all_goals
              have hltb : i * (2 * L) + L < k * (2 * L) := by omega
              obtain ⟨hd, hm⟩ := hdiv_mod i L (by omega)
              simp only [X, Finset.mem_coe, dcBagFinset, hltb, ↓reduceDIte, hd, hm,
                show ¬ L < L by omega, Nat.sub_self,
                Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              omega
        · simp only [decide_eq_true_eq] at hadj
          refine ⟨⟨i * (2 * L) + (r - 1), by omega⟩, ?_, ?_⟩
          all_goals
            have hltb : i * (2 * L) + (r - 1) < k * (2 * L) := by omega
            obtain ⟨hd, hm⟩ := hdiv_mod i (r - 1) (by omega)
            simp only [X, Finset.mem_coe, dcBagFinset, hltb, ↓reduceDIte, hd, hm,
              show r - 1 < L by omega, show r - 1 + 1 < L by omega,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
        · simp only [decide_eq_true_eq] at hadj
          refine ⟨⟨i * (2 * L) + (L - 1), by omega⟩, ?_, ?_⟩
          all_goals
            have hltb : i * (2 * L) + (L - 1) < k * (2 * L) := by omega
            obtain ⟨hd, hm⟩ := hdiv_mod i (L - 1) (by omega)
            simp only [X, Finset.mem_coe, dcBagFinset, hltb, ↓reduceDIte, hd, hm,
              show L - 1 < L by omega, show ¬ L - 1 + 1 < L by omega, ↓reduceDIte,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
        · simp only [decide_eq_true_eq] at hadj
          refine ⟨⟨i * (2 * L) + r, by omega⟩, ?_, ?_⟩
          all_goals
            have hltb : i * (2 * L) + r < k * (2 * L) := by omega
            obtain ⟨hd, hm⟩ := hdiv_mod i r (by omega)
            simp only [X, Finset.mem_coe, dcBagFinset, hltb, ↓reduceDIte, hd, hm,
              show ¬ r < L by omega, show r - L ≠ 0 by omega, ↓reduceDIte,
              Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
        · simp only [decide_eq_true_eq] at hadj
          refine ⟨⟨i * (2 * L) + (2 * L - 1), by omega⟩, ?_, ?_⟩
          all_goals
            have hltb : i * (2 * L) + (2 * L - 1) < k * (2 * L) := by omega
            obtain ⟨hd, hm⟩ := hdiv_mod i (2 * L - 1) (by omega)
            simp only [X, Finset.mem_coe, dcBagFinset, hltb, ↓reduceDIte, hd, hm,
              show ¬ 2 * L - 1 < L by omega]
            split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;>
              omega
      · simp only [diamondChainAdj, hu, ↓reduceIte, decide_eq_true_eq] at hadj
        exact absurd (Fin.ext hadj.symm) hne
    intro u v ⟨hne, h⟩
    rcases h with h | h
    · exact hdir u v hne h
    · obtain ⟨b, hv, hu⟩ := hdir v u hne.symm h
      exact ⟨b, hu, hv⟩
  · -- Linear bag interpolation: immediate from `dcLo ≤ b ≤ dcHi`!
    intro i j l hij hjl v ⟨hvi, hvl⟩
    have hvi' := (hmem i v).mp hvi
    have hvl' := (hmem l v).mp hvl
    exact (hmem j v).mpr ⟨hvi'.1.trans (Fin.le_def.mp hij), (Fin.le_def.mp hjl).trans hvl'.2⟩
  · -- Every bag has at most `3 = 2 + 1` vertices
    refine ⟨Finset.finite_toSet _, ?_⟩
    change (↑(dcBagFinset k L hL D b) : Set (Fin (k * (2 * L + 1) + 1 + D))).ncard ≤ 2 + 1
    rw [Set.ncard_coe_finset]
    dsimp only [dcBagFinset]
    split_ifs
    all_goals
      first
      | exact le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
      | simp

/-- Every subdivided diamond-chain arena has `pathwidth ≤ 2` (`main.tex:267`). -/
theorem diamondChainArena_pathwidth_le_two (qs : List (Bool × ℕ)) (L : ℕ) (hL : 0 < L) (D : ℕ)
    (numTargets : ℕ)
    (targets : Fin numTargets → Fin (qs.length * (2 * L + 1) + 1 + D) → Bool) :
    (diamondChainArena qs L hL D numTargets targets).simpleGraph.pathwidth ≤ 2 :=
  SimpleGraph.pathwidth_le_iff.mpr
    (diamondChainArena_hasPathwidthLe_two qs L hL D numTargets targets)

end Papers.arxiv_2509_14091
