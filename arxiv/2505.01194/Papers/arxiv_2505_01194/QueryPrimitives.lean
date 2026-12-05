module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Select.Cost
public import Papers.arxiv_2505_01194.DecisionTrees

/-!
# Comparison-Query Decision-Tree Combinators (`arXiv:2505.01194`, Section 4.1)

Monadic combinators, `Cslib.FreeM (LEQuery α)` embedding into `Cslib.DecisionTree`, and
linear-query decision trees for list filtering, extreme-point scans, and lexicographic selection
via `Cslib.Query.select`.

## Main definitions

* `Papers.arxiv_2505_01194.dtPathLen`, `Papers.arxiv_2505_01194.dtBind`,
  `Papers.arxiv_2505_01194.dtQuery`, `Papers.arxiv_2505_01194.dtComap`:
  path length and composition combinators on `Cslib.DecisionTree`.
* `Papers.arxiv_2505_01194.leFreeMToTree`, `Papers.arxiv_2505_01194.cmpOracle`:
  translation from `Cslib.FreeM (LEQuery α)` to `Cslib.DecisionTree`.
* `Papers.arxiv_2505_01194.dtFilter`, `Papers.arxiv_2505_01194.dtBestAux`,
  `Papers.arxiv_2505_01194.dtLexMin`, `Papers.arxiv_2505_01194.dtLexMax`,
  `Papers.arxiv_2505_01194.dtSelectLex`: linear-time filtering, extrema, and median selection.

## Main results

* `Papers.arxiv_2505_01194.eval_leFreeMToTree`,
  `Papers.arxiv_2505_01194.dtPathLen_leFreeMToTree`: exact evaluation and query-count
  preservation from `Cslib.FreeM` to `Cslib.DecisionTree`.
* `Papers.arxiv_2505_01194.dtSelectLex_pathLength_le`,
  `Papers.arxiv_2505_01194.dtSelectLex_correct`: linear query count (`≤ 37 * xs.length`) and
  exact order-statistic correctness for lexicographic selection.
-/

public section

namespace Papers.arxiv_2505_01194

open Cslib Cslib.Query

/-! ### Monadic Combinators and `Cslib.FreeM` Bridge on `Cslib.DecisionTree` -/

/-- Number of binary tests along the path taken by a general `DecisionTree` on oracle `o`. -/
@[expose] def dtPathLen {ι β : Type*} (t : DecisionTree ι β) (o : ι → Bool) : ℕ :=
  (t.path o).length

/-- Monadic bind on `Cslib.DecisionTree`. -/
def dtBind {ι α β : Type*} : DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, f => f a
  | .node q l r, f => .node q (dtBind l f) (dtBind r f)

/-- Single binary query node returning its Boolean answer. -/
def dtQuery {ι : Type*} (q : ι) : DecisionTree ι Bool :=
  .node q (.leaf false) (.leaf true)

/-- Contravariantly reindex queries of a `DecisionTree` (e.g. coordinate reflection `p ↦ -p`). -/
def dtComap {ι ι' β : Type*} (g : ι → ι') : DecisionTree ι β → DecisionTree ι' β
  | .leaf b => .leaf b
  | .node q l r => .node (g q) (dtComap g l) (dtComap g r)

/-- Evaluation of `dtBind` equals sequential evaluation of the two trees. -/
theorem eval_dtBind {ι α β : Type*} (t : DecisionTree ι α) (f : α → DecisionTree ι β)
    (o : ι → Bool) : (dtBind t f).eval o = (f (t.eval o)).eval o := by
  induction t with
  | leaf a => rfl
  | node q l r ihl ihr =>
    simp only [dtBind, DecisionTree.eval_node]
    cases o q <;> simp [ihl, ihr]

/-- A leaf makes zero queries. -/
theorem dtPathLen_leaf {ι β : Type*} (b : β) (o : ι → Bool) :
    dtPathLen (.leaf b) o = 0 := rfl

/-- Path length at a decision node adds one to the chosen branch. -/
theorem dtPathLen_node {ι β : Type*} (q : ι) (l r : DecisionTree ι β) (o : ι → Bool) :
    dtPathLen (.node q l r) o = (if o q then dtPathLen r o else dtPathLen l o) + 1 := by
  simp only [dtPathLen, DecisionTree.path, List.length_cons]
  cases o q <;> rfl

/-- Path length of `dtBind` is the sum of the two path lengths. -/
theorem dtPathLen_dtBind {ι α β : Type*} (t : DecisionTree ι α) (f : α → DecisionTree ι β)
    (o : ι → Bool) :
    dtPathLen (dtBind t f) o = dtPathLen t o + dtPathLen (f (t.eval o)) o := by
  induction t with
  | leaf a => simp [dtBind, dtPathLen_leaf]
  | node q l r ihl ihr =>
    simp only [dtBind, DecisionTree.eval_node, dtPathLen_node]
    cases h : o q <;> simp [ihl, ihr] <;> omega

/-- Evaluating `dtQuery q` returns `o q`. -/
theorem eval_dtQuery {ι : Type*} (q : ι) (o : ι → Bool) :
    (dtQuery q).eval o = o q := by
  simp only [dtQuery, DecisionTree.eval_node, DecisionTree.eval_leaf]
  cases o q <;> rfl

/-- A single `dtQuery` makes exactly one query. -/
theorem dtPathLen_dtQuery {ι : Type*} (q : ι) (o : ι → Bool) :
    dtPathLen (dtQuery q) o = 1 := by
  simp only [dtQuery, dtPathLen_node, dtPathLen_leaf]
  cases o q <;> rfl

/-- Evaluation of `dtComap g t` composes the oracle with `g`. -/
theorem eval_dtComap {ι ι' β : Type*} (g : ι → ι') (t : DecisionTree ι β) (o : ι' → Bool) :
    (dtComap g t).eval o = t.eval (o ∘ g) := by
  induction t with
  | leaf b => rfl
  | node q l r ihl ihr =>
    simp only [dtComap, DecisionTree.eval_node, Function.comp_apply]
    cases o (g q) <;> simp [ihl, ihr]

/-- Path length of `dtComap g t` composes the oracle with `g`. -/
theorem dtPathLen_dtComap {ι ι' β : Type*} (g : ι → ι') (t : DecisionTree ι β) (o : ι' → Bool) :
    dtPathLen (dtComap g t) o = dtPathLen t (o ∘ g) := by
  induction t with
  | leaf b => rfl
  | node q l r ihl ihr =>
    simp only [dtComap, dtPathLen_node, Function.comp_apply, ihl, ihr]

/-- Translate any comparison-query program `p : FreeM (LEQuery α) β` (such as `Cslib.Query.select`)
into a `DecisionTree (PointArray n → Bool) β` using the binary comparison predicate `cmp`. -/
def leFreeMToTree {n : ℕ} {α β : Type} (cmp : α → α → PointArray n → Bool) :
    FreeM (LEQuery α) β → DecisionTree (PointArray n → Bool) β
  | .pure b => .leaf b
  | .liftBind (.le a b) cont =>
      .node (cmp a b) (leFreeMToTree cmp (cont false)) (leFreeMToTree cmp (cont true))

/-- Oracle induced by `cmp` on a fixed point array `I`. -/
def cmpOracle {n : ℕ} {α : Type} (cmp : α → α → PointArray n → Bool) (I : PointArray n) :
    {ι : Type} → LEQuery α ι → ι
  | _, .le a b => cmp a b I

/-- Evaluating `cmpOracle` on a `.le` query applies `cmp`. -/
theorem cmpOracle_le {n : ℕ} {α : Type} (cmp : α → α → PointArray n → Bool) (I : PointArray n)
    (a b : α) : cmpOracle cmp I (.le a b) = cmp a b I := by rfl

/-- `leFreeMToTree` preserves program output under `cmpOracle`. -/
theorem eval_leFreeMToTree {n : ℕ} {α β : Type} (cmp : α → α → PointArray n → Bool)
    (p : FreeM (LEQuery α) β) (I : PointArray n) :
    (leFreeMToTree cmp p).eval (fun q ↦ q I) = p.eval (cmpOracle cmp I) :=
  match p with
  | .pure _ => rfl
  | .liftBind (.le a b) cont => by
    simp only [leFreeMToTree, DecisionTree.eval_node]
    have hrhs : FreeM.eval (cmpOracle cmp I) (.liftBind (.le a b) cont) =
        FreeM.eval (cmpOracle cmp I) (cont (cmp a b I)) := rfl
    rw [hrhs]
    cases h : cmp a b I <;> simp only [Bool.cond_false, Bool.cond_true]
    · exact eval_leFreeMToTree cmp (cont false) I
    · exact eval_leFreeMToTree cmp (cont true) I

/-- `leFreeMToTree` preserves exact query count under `cmpOracle`. -/
theorem dtPathLen_leFreeMToTree {n : ℕ} {α β : Type} (cmp : α → α → PointArray n → Bool)
    (p : FreeM (LEQuery α) β) (I : PointArray n) :
    dtPathLen (leFreeMToTree cmp p) (fun q ↦ q I) = p.countQueries (cmpOracle cmp I) :=
  match p with
  | .pure _ => rfl
  | .liftBind (.le a b) cont => by
    simp only [leFreeMToTree, dtPathLen_node]
    have hrhs : FreeM.countQueries (cmpOracle cmp I) (.liftBind (.le a b) cont) =
        1 + FreeM.countQueries (cmpOracle cmp I) (cont (cmp a b I)) := rfl
    rw [hrhs]
    cases h : cmp a b I <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [dtPathLen_leFreeMToTree cmp (cont false) I]; omega
    · rw [dtPathLen_leFreeMToTree cmp (cont true) I]; omega

/-! ### Linear-Time Primitive Decision Trees (Filter, Extrema, Selection) -/

/-- Filter a list `xs` by a query predicate `pred`, using exactly `xs.length` queries. -/
def dtFilter {n : ℕ} {α : Type*} (pred : α → PointArray n → Bool) :
    List α → DecisionTree (PointArray n → Bool) (List α)
  | [] => .leaf []
  | x :: xs =>
      dtBind (dtQuery (pred x)) fun b ↦
      dtBind (dtFilter pred xs) fun rest ↦
      .leaf (if b then x :: rest else rest)

/-- `dtFilter` evaluates to `List.filter`. -/
theorem eval_dtFilter {n : ℕ} {α : Type*} (pred : α → PointArray n → Bool)
    (xs : List α) (I : PointArray n) :
    (dtFilter pred xs).eval (fun q ↦ q I) = xs.filter (fun x ↦ pred x I) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dtFilter, eval_dtBind, eval_dtQuery, DecisionTree.eval_leaf, List.filter_cons, ih]

/-- `dtFilter` uses exactly `xs.length` queries. -/
theorem dtPathLen_dtFilter {n : ℕ} {α : Type*} (pred : α → PointArray n → Bool)
    (xs : List α) (I : PointArray n) :
    dtPathLen (dtFilter pred xs) (fun q ↦ q I) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dtFilter, dtPathLen_dtBind, dtPathLen_dtQuery, dtPathLen_leaf, ih,
      List.length_cons]
    omega

/-- Scan a nonempty list to select a best element according to `isBetter cur cand`, using exactly
`xs.length` queries. -/
def dtBestAux {n : ℕ} {α : Type*} (isBetter : α → α → PointArray n → Bool) :
    α → List α → DecisionTree (PointArray n → Bool) α
  | cur, [] => .leaf cur
  | cur, x :: xs =>
      dtBind (dtQuery (isBetter cur x)) fun b ↦
      dtBestAux isBetter (if b then x else cur) xs

/-- `dtBestAux` uses exactly `xs.length` queries. -/
theorem dtPathLen_dtBestAux {n : ℕ} {α : Type*} (isBetter : α → α → PointArray n → Bool)
    (cur : α) (xs : List α) (I : PointArray n) :
    dtPathLen (dtBestAux isBetter cur xs) (fun q ↦ q I) = xs.length := by
  induction xs generalizing cur with
  | nil => rfl
  | cons x xs ih =>
    simp only [dtBestAux, dtPathLen_dtBind, dtPathLen_dtQuery, ih, List.length_cons]
    omega

/-- The element selected by `dtBestAux` belongs to `cur :: xs`. -/
theorem eval_dtBestAux_mem {n : ℕ} {α : Type*} (isBetter : α → α → PointArray n → Bool)
    (cur : α) (xs : List α) (I : PointArray n) :
    (dtBestAux isBetter cur xs).eval (fun q ↦ q I) ∈ cur :: xs := by
  induction xs generalizing cur with
  | nil => simp [dtBestAux]
  | cons x xs ih =>
    simp only [dtBestAux, eval_dtBind, eval_dtQuery]
    cases hb : isBetter cur x I
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp (ih cur) with h1 | h2
      · rw [h1]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem x h2)
    · simp only [↓reduceIte]
      rcases List.mem_cons.mp (ih x) with h1 | h2
      · rw [h1]; exact List.mem_cons_of_mem cur (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem x h2)

/-- For any total transitive preorder `r` consistent with `isBetter`, `dtBestAux` returns an
`r`-minimum of `cur :: xs`. -/
theorem eval_dtBestAux_le {n : ℕ} {α : Type*} (r : α → α → Prop)
    (htotal : ∀ a b, r a b ∨ r b a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (isBetter : α → α → PointArray n → Bool)
    (I : PointArray n) (hcmp : ∀ a b, isBetter a b I = true → r b a)
    (hcmpF : ∀ a b, isBetter a b I = false → r a b)
    (cur : α) (xs : List α) :
    ∀ y ∈ cur :: xs, r ((dtBestAux isBetter cur xs).eval (fun q ↦ q I)) y := by
  have hrefl : ∀ a, r a a := fun a ↦ (htotal a a).elim id id
  suffices h : ∀ (c : α) (ys : List α) (z : α), (r c z ∨ z ∈ ys) →
      r ((dtBestAux isBetter c ys).eval (fun q ↦ q I)) z from
    fun y hy ↦ by
      rcases List.mem_cons.mp hy with hy1 | hy'
      · rw [hy1]; exact h cur xs cur (Or.inl (hrefl cur))
      · exact h cur xs y (Or.inr hy')
  intro c ys
  induction ys generalizing c with
  | nil =>
    intro z hz
    rcases hz with hcz | hz
    · exact hcz
    · simp at hz
  | cons x xs ih =>
    intro z hz
    simp only [dtBestAux, eval_dtBind, eval_dtQuery]
    cases hb : isBetter c x I
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih c z
      rcases hz with hcz | hz'
      · exact Or.inl hcz
      · rcases List.mem_cons.mp hz' with hz1 | hxs
        · rw [hz1]; exact Or.inl (hcmpF c x hb)
        · exact Or.inr hxs
    · simp only [↓reduceIte]
      apply ih x z
      rcases hz with hcz | hz'
      · exact Or.inl (htrans x c z (hcmp c x hb) hcz)
      · rcases List.mem_cons.mp hz' with hz1 | hxs
        · rw [hz1]; exact Or.inl (hrefl x)
        · exact Or.inr hxs

/-- Lexicographic comparison query `lexLe (I i) (I j)`. -/
noncomputable def lexLeQuery {n : ℕ} (i j : Fin n) (I : PointArray n) : Bool := by
  classical
  exact decide (lexLe (I i) (I j))

/-- `lexLeQuery i j I` is `true` iff `lexLe (I i) (I j)`. -/
theorem lexLeQuery_eq_true {n : ℕ} {i j : Fin n} {I : PointArray n} :
    lexLeQuery i j I = true ↔ lexLe (I i) (I j) := by
  classical
  simp [lexLeQuery]

/-- `lexLeQuery i j I` is `false` iff `¬ lexLe (I i) (I j)`. -/
theorem lexLeQuery_eq_false {n : ℕ} {i j : Fin n} {I : PointArray n} :
    lexLeQuery i j I = false ↔ ¬ lexLe (I i) (I j) := by
  classical
  simp [lexLeQuery]

/-- Lexicographic minimum of a nonempty list `x :: xs`, in `xs.length` queries. -/
noncomputable def dtLexMin {n : ℕ} (x : Fin n) (xs : List (Fin n)) :
    DecisionTree (PointArray n → Bool) (Fin n) :=
  dtBestAux (fun cur cand I ↦ lexLeQuery cand cur I) x xs

/-- Lexicographic maximum of a nonempty list `x :: xs`, in `xs.length` queries. -/
noncomputable def dtLexMax {n : ℕ} (x : Fin n) (xs : List (Fin n)) :
    DecisionTree (PointArray n → Bool) (Fin n) :=
  dtBestAux (fun cur cand I ↦ lexLeQuery cur cand I) x xs

/-- `dtLexMin` uses `xs.length` queries. -/
theorem dtPathLen_dtLexMin {n : ℕ} (x : Fin n) (xs : List (Fin n)) (I : PointArray n) :
    dtPathLen (dtLexMin x xs) (fun q ↦ q I) = xs.length :=
  dtPathLen_dtBestAux _ x xs I

/-- `dtLexMax` uses `xs.length` queries. -/
theorem dtPathLen_dtLexMax {n : ℕ} (x : Fin n) (xs : List (Fin n)) (I : PointArray n) :
    dtPathLen (dtLexMax x xs) (fun q ↦ q I) = xs.length :=
  dtPathLen_dtBestAux _ x xs I

/-- `dtLexMin` returns a lexicographically smallest index in `x :: xs`. -/
theorem eval_dtLexMin_spec {n : ℕ} (x : Fin n) (xs : List (Fin n)) (I : PointArray n) :
    let m := (dtLexMin x xs).eval (fun q ↦ q I)
    m ∈ x :: xs ∧ ∀ y ∈ x :: xs, lexLe (I m) (I y) := by
  refine ⟨eval_dtBestAux_mem _ x xs I, ?_⟩
  refine eval_dtBestAux_le (fun a b ↦ lexLe (I a) (I b))
    (fun a b ↦ lexLe_total (I a) (I b))
    (fun _ _ _ h1 h2 ↦ lexLe_trans h1 h2) _ I ?_ ?_ x xs
  · intro a b h
    classical
    simpa [lexLeQuery] using h
  · intro a b h
    classical
    have hnot : ¬ lexLe (I b) (I a) := by simpa [lexLeQuery] using h
    exact (lexLe_total (I a) (I b)).resolve_right hnot

/-- `dtLexMax` returns a lexicographically largest index in `x :: xs`. -/
theorem eval_dtLexMax_spec {n : ℕ} (x : Fin n) (xs : List (Fin n)) (I : PointArray n) :
    let m := (dtLexMax x xs).eval (fun q ↦ q I)
    m ∈ x :: xs ∧ ∀ y ∈ x :: xs, lexLe (I y) (I m) := by
  refine ⟨eval_dtBestAux_mem _ x xs I, ?_⟩
  refine eval_dtBestAux_le (fun a b ↦ lexLe (I b) (I a))
    (fun a b ↦ (lexLe_total (I a) (I b)).symm)
    (fun _ _ _ h1 h2 ↦ lexLe_trans h2 h1) _ I ?_ ?_ x xs
  · intro a b h
    classical
    simpa [lexLeQuery] using h
  · intro a b h
    classical
    have hnot : ¬ lexLe (I a) (I b) := by simpa [lexLeQuery] using h
    exact (lexLe_total (I b) (I a)).resolve_right hnot

/-- Linear-time `k`-th lexicographic order statistic on `xs : List (Fin n)` via
`Cslib.Query.select`, performing at most `37 * xs.length` queries on every input array. -/
noncomputable def dtSelectLex {n : ℕ} (k : ℕ) (xs : List (Fin n)) :
    DecisionTree (PointArray n → Bool) (Option (Fin n)) :=
  leFreeMToTree (fun i j I ↦ lexLeQuery i j I) (select k xs)

/-- `dtSelectLex` performs at most `37 * xs.length` queries. -/
theorem dtSelectLex_pathLength_le {n : ℕ} (k : ℕ) (xs : List (Fin n)) (I : PointArray n) :
    dtPathLen (dtSelectLex k xs) (fun q ↦ q I) ≤ 37 * xs.length := by
  rw [dtSelectLex, dtPathLen_leFreeMToTree]
  exact select_countQueries_le (cmpOracle (fun i j I ↦ lexLeQuery i j I) I) k xs

/-- `dtSelectLex` returns an exact `k`-th lexicographic order statistic when `k < xs.length`. -/
theorem dtSelectLex_correct {n : ℕ} {k : ℕ} {xs : List (Fin n)} (hk : k < xs.length)
    (I : PointArray n) :
    ∃ y, (dtSelectLex k xs).eval (fun q ↦ q I) = some y ∧
      @List.IsOrderStatistic (Fin n) (fun a b ↦ lexLe (I a) (I b))
        (Classical.decRel _) xs k y := by
  classical
  let r : Fin n → Fin n → Prop := fun a b ↦ lexLe (I a) (I b)
  have htot : Std.Total r := ⟨fun a b ↦ lexLe_total (I a) (I b)⟩
  have htr : IsTrans (Fin n) r := ⟨fun _ _ _ h1 h2 ↦ lexLe_trans h1 h2⟩
  rw [dtSelectLex, eval_leFreeMToTree]
  have horacle : ∀ a b, cmpOracle (fun i j I ↦ lexLeQuery i j I) I (.le a b) = decide (r a b) := by
    intro a b
    simp only [cmpOracle, lexLeQuery, r]
  exact select_isOrderStatistic r (cmpOracle (fun i j I ↦ lexLeQuery i j I) I) horacle hk

end Papers.arxiv_2505_01194
