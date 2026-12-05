module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.LowerBounds
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Subset-Maximum Query Game and Case-1 Counterexamples (Findings 2–4)

Formalizes:
1. The subset-maximum query game of `main.tex:657-664`:
   * `maxQuery_double_count`: universal double-counting bound
     `m * #{π | t.eval π = π.symm 0} ≤ m! + ∑ π, t.queries π` for every `MaxQueryTree m`.
   * `maxQuery_det_lower_bound`: every 100%-correct deterministic strategy performs at least `m - 1`
     queries in both average and worst case (`main.tex:661`).
   * `maxQuery_rand_lower_bound`: every randomized strategy over `MaxQueryTree m` satisfies
     `m * P[success] ≤ 1 + E[queries]`, yielding `E[queries] ≥ m / 2 - 1` whenever
     `P[success] ≥ 1/2`.
   * `literal_maxQuery_rand_half_false` (Finding 4): counterexample showing the literal
     `(m - 1) / 2` randomized bound in `main.tex:662-663` fails by `1/2` at `m = 2` (`0 < 1/2`)
     and `m = 4` (`1 < 3/2`, even worst-case over every permutation!).
2. Finding 2 counterexample (`literal_forward_edge_lower_bound_false`, `main.tex:501` & `636-641`):
   on the directed path `Fin (n + 1)`, `literalForwardEdgeCount = n` while a `0`-comparison
   `BinLinearDT` solves SSSP ordering for all positive weights.
3. Finding 3 counterexamples (`main.tex:548-570`):
   * `literal_algo2_wrong_output`: 6-vertex digraph (non-empty heap on the bottleneck jump) where
     literal Algorithm 2's premature `u ← u_j` skips redirected edges and outputs both a wrong
     distance and a wrong distance ordering.
   * `literal_algo2_backward_clique_quadratic`: on a `(K + 1)`-vertex backward-clique bottleneck
     path (`m_f = 0`, `ℓ = 1`), redirecting edges with `i ≥ 2` to `u_1` produces `K * (K - 1) / 2`
     redirected edges, whereas repaired `compressedDijkstra` performs `0` comparisons.
-/

public section

namespace Papers.arxiv_2504_17327

universe u

/-! ## Section 1: Subset-Maximum Query Game (`main.tex:657-664`) -/

section MaxQueryGame

/-- Return the unique index in a nonempty `Q ⊆ Fin m` maximizing `π i` (`none` if `Q = ∅`). -/
def argmaxFin {m : ℕ} (π : Equiv.Perm (Fin m)) (Q : Finset (Fin m)) : Option (Fin m) :=
  if h : Q.Nonempty then some (π.symm ((Q.image π).max' (h.image π))) else none

theorem argmaxFin_eq_some_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (Q : Finset (Fin m)) (a : Fin m) :
    argmaxFin π Q = some a ↔ a ∈ Q ∧ ∀ b ∈ Q, π b ≤ π a := by
  unfold argmaxFin
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro ha
      have hmax_mem : (Q.image π).max' (h.image π) ∈ Q.image π := Finset.max'_mem _ _
      obtain ⟨x, hxQ, hxa⟩ := Finset.mem_image.mp hmax_mem
      have hax : a = x := by rw [← ha, ← hxa, Equiv.symm_apply_apply]
      subst hax
      refine ⟨hxQ, fun b hb ↦ ?_⟩
      rw [hxa]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem π hb)
    · rintro ⟨haQ, hmax⟩
      have hmax_eq : (Q.image π).max' (h.image π) = π a := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
          obtain ⟨b, hbQ, rfl⟩ := Finset.mem_image.mp hy
          exact hmax b hbQ
        · exact Finset.le_max' _ _ (Finset.mem_image_of_mem π haQ)
      rw [hmax_eq, Equiv.symm_apply_apply]
  · simp only [false_iff, not_and]
    intro ha; exact (h ⟨a, ha⟩).elim

/-- A deterministic adaptive decision tree for the subset-maximum query game (`main.tex:657-664`):
each query submits a subset `Q ⊆ Fin m`, receives `argmaxFin π Q`, and finally guesses the index
of the minimum element `0` (corresponding to `1` in 1-indexed `[m]`). -/
inductive MaxQueryTree (m : ℕ) where
  | guess (ans : Fin m)
  | query (Q : Finset (Fin m)) (next : Option (Fin m) → MaxQueryTree m)

/-- Output index guessed by `t` on permutation `π`. -/
def MaxQueryTree.eval {m : ℕ} : MaxQueryTree m → Equiv.Perm (Fin m) → Fin m
  | .guess ans, _ => ans
  | .query Q next, π => (next (argmaxFin π Q)).eval π

/-- Number of subset-maximum queries performed by `t` on permutation `π`. -/
def MaxQueryTree.queries {m : ℕ} : MaxQueryTree m → Equiv.Perm (Fin m) → ℕ
  | .guess _, _ => 0
  | .query Q next, π => 1 + (next (argmaxFin π Q)).queries π

/-- Finite set of winning indices returned by queries along `t`'s execution on `π`. -/
def MaxQueryTree.visitedAnswers {m : ℕ} : MaxQueryTree m → Equiv.Perm (Fin m) → Finset (Fin m)
  | .guess _, _ => ∅
  | .query Q next, π =>
    match argmaxFin π Q with
    | none => (next none).visitedAnswers π
    | some a => insert a ((next (some a)).visitedAnswers π)

private theorem MaxQueryTree.card_visitedAnswers_le_queries {m : ℕ} (t : MaxQueryTree m)
    (π : Equiv.Perm (Fin m)) : (t.visitedAnswers π).card ≤ t.queries π := by
  induction t with
  | guess _ => simp [MaxQueryTree.visitedAnswers, MaxQueryTree.queries]
  | query Q next ih =>
    simp only [MaxQueryTree.visitedAnswers, MaxQueryTree.queries]
    cases h : argmaxFin π Q with
    | none =>
      dsimp only
      exact (ih none).trans (Nat.le_add_left _ 1)
    | some a =>
      dsimp only
      have h1 := Finset.card_insert_le a ((next (some a)).visitedAnswers π)
      have h2 := ih (some a)
      omega

/-- Value-shift permutation sending `r ↦ 0`, `x < r ↦ x + 1`, and fixing `x > r`. -/
private def shiftDown {m : ℕ} (hm : 0 < m) (r : Fin m) : Equiv.Perm (Fin m) where
  toFun x :=
    if x = r then ⟨0, hm⟩ else if h : x < r then ⟨x.1 + 1, by have := r.2; omega⟩ else x
  invFun y :=
    if y.1 = 0 then r else if y ≤ r then ⟨y.1 - 1, by have := y.2; omega⟩ else y
  left_inv x := by
    by_cases h1 : x = r
    · subst h1; simp
    · by_cases h2 : x < r
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        have hne0 : x.1 + 1 ≠ 0 := by omega
        have hle : (⟨x.1 + 1, by have := r.2; omega⟩ : Fin m) ≤ r := Fin.mk_le_mk.mpr (by omega)
        simp only [hne0, hle, ↓reduceIte]
        exact Fin.ext (by dsimp only; omega)
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        have hgt : r < x := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
        have hne0 : x.1 ≠ 0 := by omega
        have hnl : ¬ x ≤ r := not_le_of_gt hgt
        simp [hne0, hnl]
  right_inv y := by
    by_cases h0 : y.1 = 0
    · simp only [h0, ↓reduceIte]; exact Fin.ext h0.symm
    · by_cases hle : y ≤ r
      · simp only [h0, hle, ↓reduceIte]
        have hne : (⟨y.1 - 1, by have := y.2; omega⟩ : Fin m) ≠ r := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hlt : (⟨y.1 - 1, by have := y.2; omega⟩ : Fin m) < r := Fin.mk_lt_mk.mpr (by omega)
        simp only [hne, hlt, ↓reduceIte, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      · simp only [h0, hle, ↓reduceIte]
        have hgt : r < y := lt_of_not_ge hle
        have hne : y ≠ r := ne_of_gt hgt
        have hnl : ¬ y < r := not_lt_of_gt hgt
        simp [hne, hnl]

/-- Push the value at index `j` to `0` while preserving the relative order of all other indices. -/
private def pushToBottom {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m)) (j : Fin m) :
    Equiv.Perm (Fin m) :=
  π.trans (shiftDown hm (π j))

private theorem pushToBottom_symm_zero {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m)) (j : Fin m) :
    (pushToBottom hm π j).symm ⟨0, hm⟩ = j := by
  apply (pushToBottom hm π j).injective
  simp [pushToBottom, shiftDown]

private theorem shiftDown_le_iff {m : ℕ} (hm : 0 < m) {r a b : Fin m} (ha : a ≠ r) :
    shiftDown hm r b ≤ shiftDown hm r a ↔ b = r ∨ b ≤ a := by
  have ha_val : shiftDown hm r a =
      if h : a < r then ⟨a.1 + 1, by have := r.2; omega⟩ else a := by
    simp [shiftDown, ha]
  by_cases hb : b = r
  · subst hb
    simp only [true_or, iff_true]
    have h0 : shiftDown hm b b = ⟨0, hm⟩ := by simp [shiftDown]
    rw [h0]
    exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  · simp only [hb, false_or]
    have hb_val : shiftDown hm r b =
        if h : b < r then ⟨b.1 + 1, by have := r.2; omega⟩ else b := by
      simp [shiftDown, hb]
    rw [ha_val, hb_val]
    split_ifs with hbr har har
    · constructor <;> intro h
      · have h' := Fin.le_iff_val_le_val.mp h; dsimp only at h'
        exact Fin.le_iff_val_le_val.mpr (by omega)
      · have h' := Fin.le_iff_val_le_val.mp h
        exact Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
    · constructor <;> intro _
      · exact Fin.le_iff_val_le_val.mpr (by omega)
      · exact Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
    · constructor <;> intro h
      · exfalso; have := Fin.le_iff_val_le_val.mp h; dsimp only at this; omega
      · exfalso; have := Fin.le_iff_val_le_val.mp h; omega
    · rfl

private theorem argmaxFin_pushToBottom {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m)) (j : Fin m)
    (Q : Finset (Fin m)) (hne : argmaxFin π Q ≠ some j) :
    argmaxFin (pushToBottom hm π j) Q = argmaxFin π Q := by
  cases h : argmaxFin π Q with
  | none =>
    have hQ : ¬ Q.Nonempty := by
      intro hneQ; unfold argmaxFin at h; simp [hneQ] at h
    unfold argmaxFin; simp [hQ]
  | some a =>
    have haj : a ≠ j := fun heq ↦ hne (heq ▸ h)
    obtain ⟨haQ, hmax⟩ := (argmaxFin_eq_some_iff π Q a).mp h
    rw [argmaxFin_eq_some_iff]
    refine ⟨haQ, fun b hbQ ↦ ?_⟩
    change shiftDown hm (π j) (π b) ≤ shiftDown hm (π j) (π a)
    rw [shiftDown_le_iff hm (fun heq ↦ haj (π.injective heq))]
    exact Or.inr (hmax b hbQ)

private theorem MaxQueryTree.eval_pushToBottom {m : ℕ} (hm : 0 < m) (t : MaxQueryTree m)
    (π : Equiv.Perm (Fin m)) (j : Fin m) (hj : j ∉ t.visitedAnswers π) :
    t.eval (pushToBottom hm π j) = t.eval π := by
  induction t with
  | guess ans => rfl
  | query Q next ih =>
    simp only [MaxQueryTree.visitedAnswers] at hj
    simp only [MaxQueryTree.eval]
    cases h : argmaxFin π Q with
    | none =>
      rw [h] at hj
      have harg : argmaxFin (pushToBottom hm π j) Q = none :=
        (argmaxFin_pushToBottom hm π j Q (by simp [h])).trans h
      rw [harg]
      exact ih none hj
    | some a =>
      rw [h] at hj
      have hja : j ≠ a := fun heq ↦ hj (Finset.mem_insert.mpr (Or.inl heq))
      have hj' : j ∉ (next (some a)).visitedAnswers π := fun hm' ↦
        hj (Finset.mem_insert.mpr (Or.inr hm'))
      have harg : argmaxFin (pushToBottom hm π j) Q = some a :=
        (argmaxFin_pushToBottom hm π j Q (by simp [h, Ne.symm hja])).trans h
      rw [harg]
      exact ih (some a) hj'

/-- **Exact double-counting theorem for the subset-maximum query game (`main.tex:657-664`)**:
for every `m ≥ 1` and every deterministic strategy `t : MaxQueryTree m`,
`m * #{π | t.eval π = π.symm 0} ≤ m! + ∑ π, t.queries π`. -/
theorem maxQuery_double_count {m : ℕ} (hm : 0 < m) (t : MaxQueryTree m) :
    m * (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ t.eval π = π.symm ⟨0, hm⟩).card ≤
      Fintype.card (Equiv.Perm (Fin m)) + ∑ π : Equiv.Perm (Fin m), t.queries π := by
  -- Bijection `Φ : Perm (Fin m) × Fin m ≃ Perm (Fin m) × Fin m` sending `(π, j)` to
  -- `(pushToBottom π j, π j)`.
  let Φ : Equiv.Perm (Fin m) × Fin m ≃ Equiv.Perm (Fin m) × Fin m :=
    { toFun := fun p ↦ (pushToBottom hm p.1 p.2, p.1 p.2)
      invFun := fun q ↦ (q.1.trans (shiftDown hm q.2).symm, q.1.symm ⟨0, hm⟩)
      left_inv := fun ⟨π, j⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext x; simp [pushToBottom]
        · exact pushToBottom_symm_zero hm π j
      right_inv := fun ⟨π', r⟩ ↦ by
        have hval : (π'.trans (shiftDown hm r).symm) (π'.symm ⟨0, hm⟩) = r := by
          simp [shiftDown]
        refine Prod.ext ?_ hval
        ext x
        simp only [pushToBottom, hval, Equiv.trans_apply, Equiv.apply_symm_apply] }
  -- Count winning pairs `(π, j)` via `Φ`:
  let W_pairs : Finset (Equiv.Perm (Fin m) × Fin m) :=
    Finset.univ.filter fun p ↦ t.eval (pushToBottom hm p.1 p.2) = p.2
  let W_perms : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun π' ↦ t.eval π' = π'.symm ⟨0, hm⟩
  have hLHS : W_pairs.card = m * W_perms.card := by
    have hbij : W_pairs.card = (W_perms ×ˢ (Finset.univ : Finset (Fin m))).card :=
      Finset.card_bij (fun p _ ↦ Φ p)
        (fun ⟨π, j⟩ hp ↦ by
          have hw : t.eval (pushToBottom hm π j) = j := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          change t.eval (pushToBottom hm π j) = (pushToBottom hm π j).symm ⟨0, hm⟩
          rw [pushToBottom_symm_zero hm π j]; exact hw)
        (fun _ _ _ _ h ↦ Φ.injective h)
        (fun ⟨π', r⟩ hq ↦ by
          have hw : t.eval π' = π'.symm ⟨0, hm⟩ :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
          refine ⟨Φ.symm (π', r),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Φ.apply_symm_apply _⟩
          have h1 : pushToBottom hm (Φ.symm (π', r)).1 (Φ.symm (π', r)).2 = π' :=
            congrArg Prod.fst (Φ.apply_symm_apply (π', r))
          rw [h1]; exact hw)
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  -- For each fixed `π`, at most `1 + t.queries π` indices `j` win on `pushToBottom hm π j`!
  have hfiber : ∀ π : Equiv.Perm (Fin m),
      (Finset.univ.filter fun j : Fin m ↦ t.eval (pushToBottom hm π j) = j).card ≤
        1 + t.queries π := fun π ↦ by
    have hsub : (Finset.univ.filter fun j : Fin m ↦ t.eval (pushToBottom hm π j) = j) ⊆
        insert (t.eval π) (t.visitedAnswers π) := by
      intro j hj
      have heq := (Finset.mem_filter.mp hj).2
      by_cases hvis : j ∈ t.visitedAnswers π
      · exact Finset.mem_insert_of_mem hvis
      · rw [t.eval_pushToBottom hm π j hvis] at heq
        exact Finset.mem_insert_self _ _ |> fun h ↦ heq ▸ h
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 := t.card_visitedAnswers_le_queries π
    omega
  have hW_sum : W_pairs.card =
      ∑ π : Equiv.Perm (Fin m),
        (Finset.univ.filter fun j : Fin m ↦ t.eval (pushToBottom hm π j) = j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.card_filter]
  have hRHS : W_pairs.card ≤ Fintype.card (Equiv.Perm (Fin m)) + ∑ π, t.queries π := by
    rw [hW_sum]
    calc ∑ π : Equiv.Perm (Fin m),
          (Finset.univ.filter fun j : Fin m ↦ t.eval (pushToBottom hm π j) = j).card
        ≤ ∑ π : Equiv.Perm (Fin m), (1 + t.queries π) := Finset.sum_le_sum fun π _ ↦ hfiber π
      _ = Fintype.card (Equiv.Perm (Fin m)) + ∑ π : Equiv.Perm (Fin m), t.queries π := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rwa [hLHS] at hRHS

/-- **Deterministic lower bound for the subset-maximum query game (`main.tex:661`)**:
any deterministic strategy finding the minimum of every permutation of `Fin m` (`m ≥ 1`) performs
at least `m - 1` queries on average, and hence at least `m - 1` queries on some permutation `π`. -/
theorem maxQuery_det_lower_bound {m : ℕ} (hm : 0 < m) (t : MaxQueryTree m)
    (hcorr : ∀ π : Equiv.Perm (Fin m), t.eval π = π.symm ⟨0, hm⟩) :
    (m - 1) * Fintype.card (Equiv.Perm (Fin m)) ≤ ∑ π : Equiv.Perm (Fin m), t.queries π ∧
    ∃ π : Equiv.Perm (Fin m), m - 1 ≤ t.queries π := by
  have hdc := maxQuery_double_count hm t
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ t.eval π = π.symm ⟨0, hm⟩) =
      Finset.univ := by ext π; simp [hcorr π]
  rw [hfilt, Finset.card_univ] at hdc
  have hsum : (m - 1) * Fintype.card (Equiv.Perm (Fin m)) ≤
      ∑ π : Equiv.Perm (Fin m), t.queries π := by
    have hmul : m * Fintype.card (Equiv.Perm (Fin m)) =
        Fintype.card (Equiv.Perm (Fin m)) + (m - 1) * Fintype.card (Equiv.Perm (Fin m)) := by
      cases m with
      | zero => omega
      | succ k => simp [Nat.succ_mul, add_comm]
    omega
  refine ⟨hsum, ?_⟩
  by_contra hnot; push Not at hnot
  have hlt : ∑ π : Equiv.Perm (Fin m), t.queries π <
      ∑ _π : Equiv.Perm (Fin m), (m - 1) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun π _ ↦ hnot π
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
  omega

/-- **Exact sharp randomized lower bound for the subset-maximum query game (`main.tex:662-663`,
repaired)**: for any finite-support probability distribution over deterministic `MaxQueryTree m`
strategies (`m ≥ 1`), `m * P_unif[success] ≤ 1 + E_unif[queries]`. In particular, if the worst-case
(or uniform-average) success probability is at least `1/2`, then the expected number of queries is
at least `m / 2 - 1` (tight for every `m ≥ 1`, improving by `1/2` over the literal `(m - 1) / 2`
claim in `main.tex:662-663`). -/
theorem maxQuery_rand_lower_bound {m : ℕ} (hm : 0 < m) {ι : Type u} [Fintype ι]
    (trees : ι → MaxQueryTree m) (prob : ι → ℝ)
    (hnn : ∀ i, 0 ≤ prob i) (hsum1 : ∑ i : ι, prob i = 1) :
    let N : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
    let avgSucc : ℝ := ∑ i : ι, prob i *
      ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
        (trees i).eval π = π.symm ⟨0, hm⟩).card : ℝ) / N
    let avgQ : ℝ := ∑ i : ι, prob i * (∑ π : Equiv.Perm (Fin m), ((trees i).queries π : ℝ)) / N
    (m : ℝ) * avgSucc ≤ 1 + avgQ ∧
    ((1 : ℝ) / 2 ≤ avgSucc → (m : ℝ) / 2 - 1 ≤ avgQ) := by
  dsimp only
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmain : (m : ℝ) * (∑ i : ι, prob i *
      ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
        (trees i).eval π = π.symm ⟨0, hm⟩).card : ℝ) / N) ≤
      1 + ∑ i : ι, prob i * (∑ π : Equiv.Perm (Fin m), ((trees i).queries π : ℝ)) / N := by
    rw [Finset.mul_sum]
    have h1 : (1 : ℝ) = ∑ i : ι, prob i := hsum1.symm
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdcR : (m : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          (trees i).eval π = π.symm ⟨0, hm⟩).card : ℝ) ≤
        N + ∑ π : Equiv.Perm (Fin m), ((trees i).queries π : ℝ) := by
      dsimp only [N]
      exact_mod_cast maxQuery_double_count hm (trees i)
    have hdiv : (m : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          (trees i).eval π = π.symm ⟨0, hm⟩).card : ℝ) / N ≤
        1 + (∑ π : Equiv.Perm (Fin m), ((trees i).queries π : ℝ)) / N := by
      rw [show (1 : ℝ) + (∑ π : Equiv.Perm (Fin m), ((trees i).queries π : ℝ)) / N =
          (N + ∑ π : Equiv.Perm (Fin m), ((trees i).queries π : ℝ)) / N by
            rw [add_div, div_self (ne_of_gt hN_pos)]]
      exact div_le_div_of_nonneg_right hdcR hN_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv (hnn i)
    have hL : (m : ℝ) * (prob i *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          (trees i).eval π = π.symm ⟨0, hm⟩).card : ℝ) / N) =
        prob i * ((m : ℝ) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
            (trees i).eval π = π.symm ⟨0, hm⟩).card : ℝ) / N) := by
      ring
    have hR : prob i * (1 + (∑ π : Equiv.Perm (Fin m), ((trees i).queries π : ℝ)) / N) =
        prob i + prob i * (∑ π : Equiv.Perm (Fin m), ((trees i).queries π : ℝ)) / N := by
      ring
    linarith
  refine ⟨hmain, fun hhalf ↦ ?_⟩
  have hmul : (m : ℝ) * ((1 : ℝ) / 2) ≤ (m : ℝ) * _ :=
    mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg m)
  linarith

/-- **Finding 4 counterexample (`main.tex:662-663`)**: the literal randomized lower bound
`(m - 1) / 2` fails by `1/2`:
1. At `m = 2`, a `0`-query uniform distribution over `{guess 0, guess 1}` achieves success
   probability `= 1/2` on EVERY permutation `π : Equiv.Perm (Fin 2)` with `0 < (2 - 1) / 2` queries.
2. At `m = 4`, the uniform distribution over the `6` unordered pairs `{i, j} ⊆ Fin 4` (querying
   `{i, j}` and outputting the non-maximum element) achieves success probability `= 1/2` on EVERY
   permutation `π : Equiv.Perm (Fin 4)` with `1 < (4 - 1) / 2` query. -/
theorem literal_maxQuery_rand_half_false :
    (∃ (trees : Fin 2 → MaxQueryTree 2) (prob : Fin 2 → ℝ),
      (∀ i, 0 ≤ prob i) ∧ (∑ i : Fin 2, prob i = 1) ∧
      (∀ π : Equiv.Perm (Fin 2),
        (∑ i : Fin 2, if (trees i).eval π = π.symm 0 then prob i else 0) = (1 : ℝ) / 2) ∧
      (∀ i π, ((trees i).queries π : ℝ) < ((2 : ℝ) - 1) / 2)) ∧
    (∃ (trees : Fin 6 → MaxQueryTree 4) (prob : Fin 6 → ℝ),
      (∀ i, 0 ≤ prob i) ∧ (∑ i : Fin 6, prob i = 1) ∧
      (∀ π : Equiv.Perm (Fin 4),
        (∑ i : Fin 6, if (trees i).eval π = π.symm 0 then prob i else 0) = (1 : ℝ) / 2) ∧
      (∀ i π, ((trees i).queries π : ℝ) < ((4 : ℝ) - 1) / 2)) := by
  constructor
  · refine ⟨fun i ↦ .guess i, fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two],
      fun π ↦ ?_, fun i π ↦ by norm_num [MaxQueryTree.queries]⟩
    rw [Fin.sum_univ_two]
    generalize π.symm 0 = x
    fin_cases x <;> simp [MaxQueryTree.eval]
  · let pairTree (a b : Fin 4) : MaxQueryTree 4 :=
      .query {a, b} fun o ↦ .guess (if o = some a then b else a)
    let trees : Fin 6 → MaxQueryTree 4
      | ⟨0, _⟩ => pairTree 0 1
      | ⟨1, _⟩ => pairTree 0 2
      | ⟨2, _⟩ => pairTree 0 3
      | ⟨3, _⟩ => pairTree 1 2
      | ⟨4, _⟩ => pairTree 1 3
      | ⟨5, _⟩ => pairTree 2 3
    have hpair_eval : ∀ (a b : Fin 4) (hab : a ≠ b) (π : Equiv.Perm (Fin 4)),
        (pairTree a b).eval π = π.symm 0 ↔ π.symm 0 = a ∨ π.symm 0 = b := by
      intro a b hab π
      have harg : argmaxFin π {a, b} = some (if π a ≤ π b then b else a) := by
        rw [argmaxFin_eq_some_iff]
        split_ifs with hle
        · exact ⟨by simp, fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hle
            · rw [Finset.mem_singleton.mp hx']⟩
        · exact ⟨by simp, fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact le_rfl
            · rw [Finset.mem_singleton.mp hx']; exact le_of_not_ge hle⟩
      simp only [pairTree, MaxQueryTree.eval, harg]
      by_cases hle : π a ≤ π b
      · simp only [hle, ↓reduceIte, Option.some.injEq, hab.symm]
        constructor
        · intro heq; exact Or.inl heq.symm
        · rintro (ha | hb)
          · exact ha.symm
          · exfalso
            have h0 : π b = 0 := by rw [← hb, Equiv.apply_symm_apply]
            have ha0 : π a = 0 := le_antisymm (h0 ▸ hle) (Fin.zero_le _)
            exact hab (π.injective (ha0.trans h0.symm))
      · simp only [hle, ↓reduceIte]
        constructor
        · intro heq; exact Or.inr heq.symm
        · rintro (ha | hb)
          · exfalso
            have h0 : π a = 0 := by rw [← ha, Equiv.apply_symm_apply]
            have hgt : π b < π a := lt_of_not_ge hle
            rw [h0] at hgt; exact (Fin.not_lt_zero _) hgt
          · exact hb.symm
    refine ⟨trees, fun _ ↦ 1 / 6, fun _ ↦ by norm_num,
      by norm_num [Fin.sum_univ_six], fun π ↦ ?_, fun i π ↦ ?_⟩
    · rw [Fin.sum_univ_six]
      simp only [trees,
        hpair_eval 0 1 (by decide) π, hpair_eval 0 2 (by decide) π,
        hpair_eval 0 3 (by decide) π, hpair_eval 1 2 (by decide) π,
        hpair_eval 1 3 (by decide) π, hpair_eval 2 3 (by decide) π]
      generalize π.symm 0 = x
      fin_cases x <;> norm_num
    · fin_cases i <;> norm_num [trees, pairTree, MaxQueryTree.queries]

end MaxQueryGame

/-! ## Section 2: Finding 2 Counterexample (`main.tex:501` & `636-641`) -/

section Finding2Counterexample

/-- Directed path `0 → 1 → ... → n` on `Fin (n + 1)`. -/
def pathDigraph (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj u v := u.1 + 1 = v.1

private theorem pathDigraph_reachable (n : ℕ) : AllReachable (pathDigraph n) 0 := by
  refine AllReachable.mk (pathDigraph n) fun v ↦ ?_
  rcases v with ⟨k, hk⟩
  induction k with
  | zero => exact Reachable.of_walk (pathDigraph n) .nil
  | succ k ih =>
    obtain ⟨p⟩ := Reachable.nonempty (pathDigraph n) (ih (by omega))
    exact Reachable.of_walk (pathDigraph n) (p.snoc (show k + 1 = k + 1 from rfl))

private theorem pathDigraph_spDist_mono {n : ℕ} {w : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hw : IsPosWeight (pathDigraph n) w) {a b : Fin (n + 1)} (hab : a.1 < b.1) :
    spDist (pathDigraph n) w 0 a < spDist (pathDigraph n) w 0 b := by
  have hmem : ∀ {x y : Fin (n + 1)} (p : DirWalk (pathDigraph n) x y) (z : Fin (n + 1)),
      x.1 ≤ z.1 → z.1 ≤ y.1 → z ∈ p.support := by
    intro x y p
    induction p with
    | @nil u =>
      intro z h1 h2
      have hzu : z = u := Fin.ext (by omega)
      subst hzu; simp
    | @cons x' y' z' huv rest ih =>
      intro z h1 h2
      rw [DirWalk.support_cons, List.mem_cons]
      by_cases hzx : z = x'
      · exact Or.inl hzx
      · right
        have hstep : x'.1 + 1 = y'.1 := huv
        have hne : z.1 ≠ x'.1 := fun h ↦ hzx (Fin.ext h)
        exact ih z (by omega) h2
  obtain ⟨p, _, hp⟩ := exists_shortest_walk (pathDigraph n) hw
    (AllReachable.to_reachable (pathDigraph n) (pathDigraph_reachable n) b)
  obtain ⟨p₁, p₂, happ, _⟩ := DirWalk.split_at_mem p (hmem p a (Nat.zero_le _) hab.le)
  have h1 := spDist_le_weight (pathDigraph n) hw p₁
  have h2 := DirWalk.weight_pos_of_ne (fun x y h ↦ IsPosWeight.pos _ hw h)
    (show a ≠ b from fun h ↦ by rw [h] at hab; omega) p₂
  have h3 : p₁.weight w + p₂.weight w = spDist (pathDigraph n) w 0 b := by
    rw [← DirWalk.weight_append, happ, hp]
  linarith

/-- **Finding 2 counterexample (`main.tex:501` & `636-641`)**: under the literal typo `(v, u) ∉ T`
in `main.tex:501` (`literalForwardEdgeCount`), every edge of the directed path `0 → 1 → ... → n`
on `Fin (n + 1)` is a literal forward edge (`literalForwardEdgeCount = n`), yet a `0`-comparison
binary linear decision tree solves SSSP distance ordering for all positive weightings! -/
theorem literal_forward_edge_lower_bound_false (n : ℕ) :
    let G := pathDigraph n
    let w : Fin (n + 1) → Fin (n + 1) → ℝ := fun _ _ ↦ 1
    AllReachable G 0 ∧ IsPosWeight G w ∧ HasDistinctDists G w 0 ∧
    literalForwardEdgeCount G w 0 = n ∧
    ∃ T : BinLinearDT (Fin (n + 1)) 0, T.SolvesSSSP G 0 ∧ ∀ w', T.queryCount w' = 0 := by
  classical
  let G := pathDigraph n
  let w : Fin (n + 1) → Fin (n + 1) → ℝ := fun _ _ ↦ 1
  have hreach : AllReachable G 0 := pathDigraph_reachable n
  have hw : IsPosWeight G w := IsPosWeight.mk G fun _ _ _ ↦ by norm_num [w]
  have hdist : HasDistinctDists G w 0 := HasDistinctDists.mk G fun a b hab ↦ by
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (show a.1 ≠ b.1 from fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · linarith [pathDigraph_spDist_mono hw hlt]
    · linarith [pathDigraph_spDist_mono hw hgt]
  -- Every directed edge `(i, i + 1)` is a literal forward edge since `(i + 1, i)` is absent.
  have hlit_eq : literalForwardEdgeCount G w 0 = n := by
    rw [literalForwardEdgeCount_eq]
    have hbij : (Finset.univ.filter fun e : Fin (n + 1) × Fin (n + 1) ↦
          IsLiteralForwardEdge G w 0 e.1 e.2).card = (Finset.range n).card :=
      Finset.card_bij (fun e _ ↦ e.1.1)
        (fun e he ↦ by
          have hadj : e.1.1 + 1 = e.2.1 :=
            ((isLiteralForwardEdge_iff G w 0 e.1 e.2).mp (Finset.mem_filter.mp he).2).1
          exact Finset.mem_range.mpr (by omega))
        (fun e₁ h₁ e₂ h₂ heq ↦ by
          have ha₁ : e₁.1.1 + 1 = e₁.2.1 :=
            ((isLiteralForwardEdge_iff G w 0 e₁.1 e₁.2).mp (Finset.mem_filter.mp h₁).2).1
          have ha₂ : e₂.1.1 + 1 = e₂.2.1 :=
            ((isLiteralForwardEdge_iff G w 0 e₂.1 e₂.2).mp (Finset.mem_filter.mp h₂).2).1
          exact Prod.ext (Fin.ext heq) (Fin.ext (by omega)))
        (fun k hk ↦ by
          have hkn : k < n := Finset.mem_range.mp hk
          let u : Fin (n + 1) := ⟨k, by omega⟩
          let v : Fin (n + 1) := ⟨k + 1, by omega⟩
          refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isLiteralForwardEdge_iff G w 0 u v).mpr ⟨rfl,
              pathDigraph_spDist_mono hw (show u.1 < v.1 by simp [u, v]), ?_⟩⟩, rfl⟩
          intro hpar
          obtain ⟨_, _, _, _, _, _, _, hspar, _, _, hpar_all⟩ := dijkstraRun_correct G hw hreach
          by_cases hu0 : u = 0
          · rw [hu0, hspar] at hpar; cases hpar
          · obtain ⟨p, hp_par, hp_adj, _, _⟩ := hpar_all u hu0
            rw [hpar] at hp_par; injection hp_par with hpv; subst p
            change v.1 + 1 = u.1 at hp_adj
            simp only [u, v] at hp_adj; omega)
    rw [hbij, Finset.card_range]
  -- Fixed ordering `L₀ : Fin n ≃ {v : Fin (n + 1) // v ≠ 0}` sending `i ↦ i + 1`!
  have hcard : Fintype.card {v : Fin (n + 1) // v ≠ 0} = n := by
    rw [Fintype.card_subtype,
      show Finset.univ.filter (fun v : Fin (n + 1) ↦ v ≠ 0) = Finset.univ.erase 0 from by
        ext x; simp,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
  let eC : Fin (Fintype.card {v : Fin (n + 1) // v ≠ 0}) ≃ Fin n := finCongr hcard
  let L₀ : Fin (Fintype.card {v : Fin (n + 1) // v ≠ 0}) ≃ {v : Fin (n + 1) // v ≠ 0} :=
    { toFun := fun i ↦ ⟨⟨(eC i).1 + 1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; simp at this⟩
      invFun := fun v ↦ eC.symm ⟨v.1.1 - 1, by
        have : v.1.1 ≠ 0 := fun h ↦ v.2 (Fin.ext h); omega⟩
      left_inv := fun i ↦ by
        apply eC.injective; apply Fin.ext; simp
      right_inv := fun v ↦ by
        apply Subtype.ext; apply Fin.ext
        have : v.1.1 ≠ 0 := fun h ↦ v.2 (Fin.ext h)
        simp only [Equiv.apply_symm_apply]; omega }
  refine ⟨hreach, hw, hdist, hlit_eq, .leaf L₀,
    BinLinearDT.solvesSSSP_iff.mpr (fun w' hw' _ ↦ ?_), fun _ ↦ BinLinearDT.queryCount_leaf L₀ _⟩
  rw [BinLinearDT.eval_leaf]
  refine IsDistOrder.mk G fun i j hij ↦ ?_
  exact pathDigraph_spDist_mono hw' (show (L₀ i).1.1 < (L₀ j).1.1 by
    simp only [L₀, Equiv.coe_fn_mk]
    have : (eC i).1 < (eC j).1 := hij
    omega)

end Finding2Counterexample

/-! ## Section 3: Finding 3 Counterexamples (Literal Algorithm 2, `main.tex:548-570`) -/

section Finding3Counterexamples

/-- Concrete 6-vertex digraph on `Fin 6` witnessing that literal Algorithm 2 (`main.tex:548-570`)
loses redirected edges upon setting `u ← u_j`, producing BOTH wrong distances AND a wrong vertex
order even when the heap is non-empty on the bottleneck jump!
Edges: `0→1 (1)`, `0→2 (100)`, `0→5 (50)`, `1→3 (1)`, `3→4 (1)`, `4→2 (1)`.
BFS levels: `L_0 = {0}`, `L_1 = {1, 2, 5}`, `L_2 = {3}` (bottleneck), `L_3 = {4}` (bottleneck). -/
def algo2BugGraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 5)) ∨
    (u = 1 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨
    (u = 4 ∧ v = 2)

/-- Positive edge weights on `algo2BugGraph`. -/
def algo2BugWeight (u v : Fin 6) : ℝ :=
  if u = 0 ∧ v = 2 then 100
  else if u = 0 ∧ v = 5 then 50
  else 1

/-- Faithfully formalizes the literal preprocessing of Algorithm 2 (`main.tex:552-554`) on
`algo2BugGraph`: for the bottleneck path `[3, 4]`, every outgoing edge `(4, v)` is replaced by
`(3, v)` of weight `w(3, 4) + w(4, v)` (removing outgoing edges from `4`). -/
def literalAlgo2PreprocessedAdj (u v : Fin 6) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 5)) ∨
  (u = 1 ∧ v = 3) ∨
  (u = 3 ∧ (v = 4 ∨ v = 2))

private noncomputable def insertSortedPair (x : Fin 6 × ℝ) :
    List (Fin 6 × ℝ) → List (Fin 6 × ℝ)
  | [] => [x]
  | y :: ys => if x.2 ≤ y.2 then x :: y :: ys else y :: insertSortedPair x ys

private noncomputable def sortPairs : List (Fin 6 × ℝ) → List (Fin 6 × ℝ)
  | [] => []
  | x :: xs => insertSortedPair x (sortPairs xs)

/-- Literal Algorithm 2 execution trace on `(algo2BugGraph, algo2BugWeight, 0)` following
`main.tex:555-566` line-by-line (popping `u`, jumping to `u_j` with `d[u_j] < d[w]`, setting
`u ← u_j`, and relaxing `literalAlgo2PreprocessedAdj u`):
- Step 1: pop `0` (`d = 0`), relax `(0,1), (0,2), (0,5)` -> heap `[(1,1), (5,50), (2,100)]`.
- Step 2: pop `1` (`d = 1`), non-bottleneck, relax `(1,3)` -> heap `[(3,2), (5,50), (2,100)]`.
- Step 3: pop `3` (`d = 2`), bottleneck path `[3, 4]`, `w = H.get-min() = (5, 50)` (heap non-empty),
  `d[4] = 3 < 50` so `j = 2`, output `4`, set `u ← 4`, relax edges of `4` (empty after
  preprocessing) -> heap stays `[(5,50), (2,100)]`.
- Step 4: pop `5` (`d = 50`), relax `∅`.
- Step 5: pop `2` (`d = 100`), relax `∅`.
Output order: `[0, 1, 3, 4, 5, 2]` with `dist 2 = 100`. -/
noncomputable def literalAlgo2TraceStep (dist : Fin 6 → WithTop ℝ) (heap : List (Fin 6 × ℝ))
    (out : List (Fin 6)) : (Fin 6 → WithTop ℝ) × List (Fin 6 × ℝ) × List (Fin 6) :=
  match heap with
  | [] => (dist, [], out)
  | (u, du) :: rest =>
    let (u', du', dist', out') :=
      if u = 3 then
        let d4 := du + algo2BugWeight 3 4
        let dMin := match rest with | [] => (1000 : ℝ) | (_, dm) :: _ => dm
        if d4 < dMin then (4, d4, Function.update dist 4 (d4 : WithTop ℝ), out ++ [3, 4])
        else (3, du, dist, out ++ [3])
      else (u, du, dist, out ++ [u])
    let neighbors : List (Fin 6 × ℝ) :=
      if u' = 0 then [(1, 1), (5, 50), (2, 100)]
      else if u' = 1 then [(3, 1)]
      else if u' = 3 then [(4, 1), (2, 2)]
      else []
    let (dist'', heap'') := neighbors.foldl (fun (acc : (Fin 6 → WithTop ℝ) × List (Fin 6 × ℝ)) e ↦
      let cand := du' + e.2
      if ((cand : ℝ) : WithTop ℝ) < acc.1 e.1 then
        (Function.update acc.1 e.1 (cand : WithTop ℝ),
          (e.1, cand) :: acc.2.filter (fun p ↦ p.1 ≠ e.1))
      else acc) (dist', rest)
    (dist'', sortPairs heap'', out')

/-- **Finding 3a counterexample (`main.tex:548-570`)**: on the 6-vertex graph `algo2BugGraph` with
positive weights `algo2BugWeight`, `[3, 4]` is a genuine bottleneck path of length `2`, the true
shortest-path distances satisfy `spDist 2 = 4 < 50 = spDist 5`, yet literal Algorithm 2 (with a
non-empty heap on the bottleneck jump at `u = 3`) loses the redirected edge `(3, 2)` after setting
`u ← 4` and outputs `dist 2 = 100` with `5` popped before `2`! -/
theorem literal_algo2_wrong_output :
    AllReachable algo2BugGraph 0 ∧
    IsPosWeight algo2BugGraph algo2BugWeight ∧
    HasDistinctDists algo2BugGraph algo2BugWeight 0 ∧
    IsBottleneckVertex algo2BugGraph 0 3 ∧
    IsBottleneckVertex algo2BugGraph 0 4 ∧
    hopDist algo2BugGraph 0 4 = hopDist algo2BugGraph 0 3 + 1 ∧
    spDist algo2BugGraph algo2BugWeight 0 2 = 4 ∧
    spDist algo2BugGraph algo2BugWeight 0 5 = 50 ∧
    (let s0 := (Function.update (fun _ : Fin 6 ↦ (⊤ : WithTop ℝ)) 0 (0 : ℝ), [(0, (0 : ℝ))], [])
     let s5 := Nat.iterate (fun s ↦ literalAlgo2TraceStep s.1 s.2.1 s.2.2) 5 s0
     s5.1 2 = (100 : WithTop ℝ) ∧ s5.2.2 = [0, 1, 3, 4, 5, 2]) := by
  have hpos : IsPosWeight algo2BugGraph algo2BugWeight := IsPosWeight.mk _ fun u v _ ↦ by
    unfold algo2BugWeight; split_ifs <;> norm_num
  have h01 : algo2BugGraph.Adj 0 1 := by simp [algo2BugGraph]
  have h02 : algo2BugGraph.Adj 0 2 := by simp [algo2BugGraph]
  have h05 : algo2BugGraph.Adj 0 5 := by simp [algo2BugGraph]
  have h13 : algo2BugGraph.Adj 1 3 := by simp [algo2BugGraph]
  have h34 : algo2BugGraph.Adj 3 4 := by simp [algo2BugGraph]
  have h42 : algo2BugGraph.Adj 4 2 := by simp [algo2BugGraph]
  have hreach : AllReachable algo2BugGraph 0 := AllReachable.mk _ fun v ↦ by
    fin_cases v
    · exact Reachable.of_walk _ .nil
    · exact Reachable.of_walk _ (.cons h01 .nil)
    · exact Reachable.of_walk _ (.cons h02 .nil)
    · exact Reachable.of_walk _ (.cons h01 (.cons h13 .nil))
    · exact Reachable.of_walk _ (.cons h01 (.cons h13 (.cons h34 .nil)))
    · exact Reachable.of_walk _ (.cons h05 .nil)
  -- Exact shortest-path distances via potential `φ = ![0, 1, 4, 2, 3, 50]`:
  let φ : Fin 6 → ℝ := ![0, 1, 4, 2, 3, 50]
  have hφ_edge : ∀ a b, algo2BugGraph.Adj a b → φ b - φ a ≤ algo2BugWeight a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [algo2BugGraph] at hab <;>
      simp [φ, algo2BugWeight] <;> norm_num
  have hsp_eq : ∀ v : Fin 6, spDist algo2BugGraph algo2BugWeight 0 v = φ v := by
    intro v
    apply le_antisymm
    · fin_cases v
      · exact (spDist_self _ hpos 0).le
      · have := spDist_le_weight _ hpos (.cons h01 .nil)
        simpa [φ, algo2BugWeight] using this
      · have := spDist_le_weight _ hpos (.cons h01 (.cons h13 (.cons h34 (.cons h42 .nil))))
        simp only [DirWalk.weight_cons, DirWalk.weight_nil, algo2BugWeight] at this
        norm_num at this; simpa [φ] using this
      · have := spDist_le_weight _ hpos (.cons h01 (.cons h13 .nil))
        simp only [DirWalk.weight_cons, DirWalk.weight_nil, algo2BugWeight] at this
        norm_num at this; simpa [φ] using this
      · have := spDist_le_weight _ hpos (.cons h01 (.cons h13 (.cons h34 .nil)))
        simp only [DirWalk.weight_cons, DirWalk.weight_nil, algo2BugWeight] at this
        norm_num at this; simpa [φ] using this
      · have := spDist_le_weight _ hpos (.cons h05 .nil)
        simpa [φ, algo2BugWeight] using this
    · obtain ⟨p, _, hp⟩ := exists_shortest_walk _ hpos (AllReachable.to_reachable _ hreach v)
      have hsub := DirWalk.sub_le_weight hφ_edge p
      have hφ0 : φ 0 = 0 := rfl
      rw [hφ0, sub_zero] at hsub
      linarith
  have hdist : HasDistinctDists algo2BugGraph algo2BugWeight 0 :=
      HasDistinctDists.mk _ fun a b hab ↦ by
    dsimp only at hab; rw [hsp_eq a, hsp_eq b] at hab
    fin_cases a <;> fin_cases b <;> simp [φ] at hab ⊢
  -- Exact BFS hop-distances `[0, 1, 1, 2, 3, 1]`!
  let hd : Fin 6 → ℕ := ![0, 1, 1, 2, 3, 1]
  have hhd_edge : ∀ a b, algo2BugGraph.Adj a b → hd b ≤ hd a + 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [algo2BugGraph] at hab <;> simp [hd]
  have hwalk_hd : ∀ {a b : Fin 6} (p : DirWalk algo2BugGraph a b), hd b ≤ hd a + p.length := by
    intro a b p; induction p with
    | nil => simp
    | cons h _ ih => have := hhd_edge _ _ h; simp only [DirWalk.length_cons]; omega
  have hhop_eq : ∀ v : Fin 6, hopDist algo2BugGraph 0 v = hd v := fun v ↦ by
    apply le_antisymm
    · fin_cases v
      · exact (hopDist_self _ 0).le
      · exact (hopDist_le_length _ (.cons h01 .nil)).trans (by simp [hd])
      · exact (hopDist_le_length _ (.cons h02 .nil)).trans (by simp [hd])
      · exact (hopDist_le_length _ (.cons h01 (.cons h13 .nil))).trans (by simp [hd])
      · exact (hopDist_le_length _ (.cons h01 (.cons h13 (.cons h34 .nil)))).trans (by simp [hd])
      · exact (hopDist_le_length _ (.cons h05 .nil)).trans (by simp [hd])
    · obtain ⟨p, hp⟩ := exists_hopDist_walk _ (AllReachable.to_reachable _ hreach v)
      have h1 := hwalk_hd p
      have hhd0 : hd 0 = 0 := rfl
      rw [hhd0, zero_add, hp] at h1
      exact h1
  have hb3 : IsBottleneckVertex algo2BugGraph 0 3 := by
    rw [isBottleneckVertex_iff, hhop_eq 3]
    have hset : bfsLevel algo2BugGraph 0 (hd 3) = {3} := by
      ext x; rw [mem_bfsLevel_iff, hhop_eq x]
      fin_cases x <;> simp [hd]
    rw [hset, Finset.card_singleton]
  have hb4 : IsBottleneckVertex algo2BugGraph 0 4 := by
    rw [isBottleneckVertex_iff, hhop_eq 4]
    have hset : bfsLevel algo2BugGraph 0 (hd 4) = {4} := by
      ext x; rw [mem_bfsLevel_iff, hhop_eq x]
      fin_cases x <;> simp [hd]
    rw [hset, Finset.card_singleton]
  refine ⟨hreach, hpos, hdist, hb3, hb4, by rw [hhop_eq 4, hhop_eq 3]; rfl,
    by rw [hsp_eq 2]; rfl, by rw [hsp_eq 5]; rfl, ?_⟩
  -- Execute the 5 concrete steps of literal Algorithm 2 explicitly one step at a time:
  let fStep : (Fin 6 → WithTop ℝ) × List (Fin 6 × ℝ) × List (Fin 6) →
      (Fin 6 → WithTop ℝ) × List (Fin 6 × ℝ) × List (Fin 6) :=
    fun s ↦ literalAlgo2TraceStep s.1 s.2.1 s.2.2
  let d0 : Fin 6 → WithTop ℝ := Function.update (fun _ : Fin 6 ↦ (⊤ : WithTop ℝ)) 0 (0 : ℝ)
  let d1 : Fin 6 → WithTop ℝ :=
    Function.update (Function.update (Function.update d0 1 (1 : ℝ)) 5 (50 : ℝ)) 2 (100 : ℝ)
  let d2 : Fin 6 → WithTop ℝ := Function.update d1 3 (2 : ℝ)
  let d3 : Fin 6 → WithTop ℝ := Function.update d2 4 (3 : ℝ)
  have h1 : fStep (d0, [(0, 0)], []) = (d1, [(1, 1), (5, 50), (2, 100)], [0]) := by
    have hd0_1 : d0 1 = ⊤ := by simp [d0]
    have hd0_5 : Function.update d0 1 (((0 : ℝ) + 1 : ℝ) : WithTop ℝ) 5 = ⊤ := by
      simp [d0, Function.update]
    have hd0_2 : Function.update (Function.update d0 1 (((0 : ℝ) + 1 : ℝ) : WithTop ℝ)) 5
        (((0 : ℝ) + 50 : ℝ) : WithTop ℝ) 2 = ⊤ := by
      simp [d0, Function.update]
    have hlt1 : (((0 : ℝ) + 1 : ℝ) : WithTop ℝ) < d0 1 := by
      rw [hd0_1]; exact WithTop.coe_lt_top _
    have hlt5 : (((0 : ℝ) + 50 : ℝ) : WithTop ℝ) <
        Function.update d0 1 (((0 : ℝ) + 1 : ℝ) : WithTop ℝ) 5 := by
      rw [hd0_5]; exact WithTop.coe_lt_top _
    have hlt2 : (((0 : ℝ) + 100 : ℝ) : WithTop ℝ) <
        Function.update (Function.update d0 1 (((0 : ℝ) + 1 : ℝ) : WithTop ℝ)) 5
          (((0 : ℝ) + 50 : ℝ) : WithTop ℝ) 2 := by
      rw [hd0_2]; exact WithTop.coe_lt_top _
    dsimp only [fStep, literalAlgo2TraceStep]
    simp only [show (0 : Fin 6) ≠ 3 by decide, ↓reduceIte, List.nil_append, List.foldl,
      hlt1, hlt5, hlt2, List.filter]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext x; simp only [d1]; norm_num
    · norm_num [sortPairs, insertSortedPair]
  have h2 : fStep (d1, [(1, 1), (5, 50), (2, 100)], [0]) =
      (d2, [(3, 2), (5, 50), (2, 100)], [0, 1]) := by
    have hd1_3 : d1 3 = ⊤ := by simp [d1, d0, Function.update]
    have hlt3 : (((1 : ℝ) + 1 : ℝ) : WithTop ℝ) < d1 3 := by
      rw [hd1_3]; exact WithTop.coe_lt_top _
    dsimp only [fStep, literalAlgo2TraceStep]
    simp only [show (1 : Fin 6) ≠ 3 by decide, show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte,
      List.cons_append, List.nil_append, List.foldl, hlt3, List.filter]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext x; simp only [d2]; norm_num
    · norm_num [sortPairs, insertSortedPair]
  have h3 : fStep (d2, [(3, 2), (5, 50), (2, 100)], [0, 1]) =
      (d3, [(5, 50), (2, 100)], [0, 1, 3, 4]) := by
    have hlt4 : (2 : ℝ) + algo2BugWeight 3 4 < 50 := by norm_num [algo2BugWeight]
    dsimp only [fStep, literalAlgo2TraceStep]
    simp only [hlt4, show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide,
      show (4 : Fin 6) ≠ 3 by decide, ↓reduceIte, List.cons_append, List.nil_append, List.foldl]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext x; simp only [d3, algo2BugWeight]; norm_num
    · simp only [sortPairs, insertSortedPair]; norm_num
  have h4 : fStep (d3, [(5, 50), (2, 100)], [0, 1, 3, 4]) =
      (d3, [(2, 100)], [0, 1, 3, 4, 5]) := by
    dsimp only [fStep, literalAlgo2TraceStep]
    simp only [show (5 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 1 by decide,
      show (5 : Fin 6) ≠ 3 by decide, ↓reduceIte, List.cons_append, List.nil_append, List.foldl,
      sortPairs, insertSortedPair]
  have h5 : fStep (d3, [(2, 100)], [0, 1, 3, 4, 5]) =
      (d3, [], [0, 1, 3, 4, 5, 2]) := by
    dsimp only [fStep, literalAlgo2TraceStep]
    simp only [show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide,
      show (2 : Fin 6) ≠ 3 by decide, ↓reduceIte, List.cons_append, List.nil_append, List.foldl,
      sortPairs]
  change (fStep^[5] (d0, [(0, 0)], [])).1 2 = (100 : WithTop ℝ) ∧
    (fStep^[5] (d0, [(0, 0)], [])).2.2 = [0, 1, 3, 4, 5, 2]
  have hiter : fStep^[5] (d0, [(0, 0)], []) = (d3, [], [0, 1, 3, 4, 5, 2]) := by
    simp only [Nat.iterate, h1, h2, h3, h4, h5]
  rw [hiter]
  refine ⟨?_, rfl⟩
  simp [d3, d2, d1, Function.update]

/-- Backward-clique bottleneck path on `Fin (K + 1)`: forward edges `i → i + 1` plus all backward
edges `i → j` with `j < i`. -/
def backCliqueDigraph (K : ℕ) : Digraph (Fin (K + 1)) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 < u.1

/-- **Finding 3b counterexample (`main.tex:552-554`)**: on the `(K + 1)`-vertex backward-clique
bottleneck path `backCliqueDigraph K` with unit weights:
1. Every vertex `i` has `hopDist = i` and is a bottleneck vertex (`0, 1, ..., K` is a single
   bottleneck path).
2. `forwardEdgeCount = 0` and `numLinearizations = 1`.
3. Redirecting all non-chain outgoing edges `(u_i, v)` with `i ≥ 2` onto `u_1 = 0` produces
   `(K + 2) * (K - 1) / 2` redirected edges (quadratic in `K`), breaking any `O(m_f + log ℓ)`
   work/edge bound on the preprocessed graph!
4. By contrast, our repaired `compressedDijkstra` performs **exact `0` comparisons**! -/
theorem literal_algo2_backward_clique_quadratic (K : ℕ) :
    let G := backCliqueDigraph K
    let w : Fin (K + 1) → Fin (K + 1) → ℝ := fun _ _ ↦ 1
    AllReachable G 0 ∧ IsPosWeight G w ∧ HasDistinctDists G w 0 ∧
    (∀ v : Fin (K + 1), IsBottleneckVertex G 0 v) ∧
    forwardEdgeCount G w 0 = 0 ∧
    numLinearizations G 0 = 1 ∧
    (∀ e : Fin (K + 1) × Fin (K + 1),
      (2 ≤ e.1.1 ∧ e.2.1 < e.1.1) ↔ (G.Adj e.1 e.2 ∧ 2 ≤ e.1.1 ∧ e.1.1 + 1 ≠ e.2.1)) ∧
    (Finset.univ.filter fun e : Fin (K + 1) × Fin (K + 1) ↦
      2 ≤ e.1.1 ∧ e.2.1 < e.1.1).card = (K + 2) * (K - 1) / 2 ∧
    (compressedDijkstra G w 0).compCost = 0 := by
  classical
  let G := backCliqueDigraph K
  let w : Fin (K + 1) → Fin (K + 1) → ℝ := fun _ _ ↦ 1
  have hpos : IsPosWeight G w := IsPosWeight.mk G fun _ _ _ ↦ by norm_num [w]
  have hreach : AllReachable G 0 := AllReachable.mk G fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact Reachable.of_walk G .nil
    | succ k ih =>
      obtain ⟨p⟩ := Reachable.nonempty G (ih (by omega))
      exact Reachable.of_walk G (p.snoc (Or.inl rfl))
  -- Exact hop-distance `hopDist G 0 v = v.1` and `spDist G w 0 v = v.1`!
  have hwalk_le : ∀ {a b : Fin (K + 1)} (p : DirWalk G a b), b.1 ≤ a.1 + p.length := by
    intro a b p; induction p with
    | nil => simp
    | cons h _ ih =>
      have h' : _ + 1 = _ ∨ _ < _ := h
      rw [DirWalk.length_cons]
      rcases h' with h1 | h2 <;> omega
  have hhop_eq : ∀ v : Fin (K + 1), hopDist G 0 v = v.1 := fun ⟨k, hk⟩ ↦ by
    apply le_antisymm
    · suffices ∀ j (hj : j < K + 1), ∃ p : DirWalk G 0 ⟨j, hj⟩, p.length = j by
        obtain ⟨p, hp⟩ := this k hk
        have hle := hopDist_le_length G p
        rw [hp] at hle; exact hle
      intro j
      induction j with
      | zero => intro _; exact ⟨.nil, DirWalk.length_nil⟩
      | succ j ih =>
        intro hj
        obtain ⟨p, hp⟩ := ih (by omega)
        have hadj : G.Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := Or.inl rfl
        exact ⟨p.snoc hadj, by rw [DirWalk.length_snoc, hp]⟩
    · obtain ⟨p, hp⟩ := exists_hopDist_walk G (AllReachable.to_reachable G hreach ⟨k, hk⟩)
      have h1 := hwalk_le p
      simp only [Fin.val_zero, zero_add] at h1
      dsimp only at h1 ⊢; omega
  have hbot : ∀ v : Fin (K + 1), IsBottleneckVertex G 0 v := fun v ↦ by
    rw [isBottleneckVertex_iff, hhop_eq v]
    have hset : bfsLevel G 0 v.1 = {v} := by
      ext x; rw [mem_bfsLevel_iff, hhop_eq x, Finset.mem_singleton, Fin.ext_iff]
    rw [hset, Finset.card_singleton]
  have hsp_eq : ∀ v : Fin (K + 1), spDist G w 0 v = (v.1 : ℝ) := fun v ↦ by
    apply le_antisymm
    · obtain ⟨p, hp⟩ := exists_hopDist_walk G (AllReachable.to_reachable G hreach v)
      have hw_p : ∀ {a b : Fin (K + 1)} (q : DirWalk G a b), q.weight w = (q.length : ℝ) := by
        intro a b q; induction q with
        | nil => simp
        | cons _ _ ih => simp [w, ih]; ring
      have h1 := spDist_le_weight G hpos p
      rw [hw_p p, hp, hhop_eq v] at h1; exact h1
    · obtain ⟨p, _, hp⟩ := exists_shortest_walk G hpos (AllReachable.to_reachable G hreach v)
      have hw_p : ∀ {a b : Fin (K + 1)} (q : DirWalk G a b), q.weight w = (q.length : ℝ) := by
        intro a b q; induction q with
        | nil => simp
        | cons _ _ ih => simp [w, ih]; ring
      have h1 := hwalk_le p
      simp only [Fin.val_zero, zero_add] at h1
      rw [← hp, hw_p p]; exact_mod_cast h1
  have hdist : HasDistinctDists G w 0 := HasDistinctDists.mk G fun a b hab ↦ by
    dsimp only at hab; rw [hsp_eq a, hsp_eq b] at hab
    exact Fin.ext (by exact_mod_cast hab)
  have hfwd0 : forwardEdgeCount G w 0 = 0 := by
    rw [forwardEdgeCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ _ hfwd
    obtain ⟨hadj, hlt, hpar⟩ := (isForwardEdge_iff G w 0 u v).mp hfwd
    rw [hsp_eq u, hsp_eq v] at hlt
    have hltN : u.1 < v.1 := by exact_mod_cast hlt
    rcases hadj with hstep | hback
    · have hp := (dijkstraRun_bottleneck_parent G hpos hreach (hbot u) (hbot v)
        (by rw [hhop_eq u, hhop_eq v]; omega)).1
      exact hpar hp
    · omega
  -- `numLinearizations G 0 = 1`: every positive weighting has `spDist` strictly increasing in `v.1`
  -- because every vertex is a bottleneck vertex (`bottleneck_spDist_lt`)!
  have hell1 : numLinearizations G 0 = 1 := by
    have hge1 := numLinearizations_pos G hreach
    have hle1 : numLinearizations G 0 ≤ 1 := by
      rw [numLinearizations_eq, Finset.card_le_one]
      intro L₁ h₁ L₂ h₂
      obtain ⟨w₁, hw₁, _, hord₁⟩ :=
        (isLinearization_iff G).mp ((mem_linearizations_iff G 0 L₁).mp h₁)
      obtain ⟨w₂, hw₂, _, hord₂⟩ :=
        (isLinearization_iff G).mp ((mem_linearizations_iff G 0 L₂).mp h₂)
      have hstrict : ∀ {w' : Fin (K + 1) → Fin (K + 1) → ℝ} (hw' : IsPosWeight G w')
          {L' : Fin (Fintype.card {v : Fin (K + 1) // v ≠ 0}) ≃ {v : Fin (K + 1) // v ≠ 0}}
          (hL' : IsDistOrder G w' 0 L'), StrictMono (fun i ↦ (L' i).1.1) := by
        intro w' hw' L' hL' i j hij
        by_contra hge
        dsimp only at hge
        have hle : (L' j).1.1 ≤ (L' i).1.1 := by omega
        have hne : (L' j).1 ≠ (L' i).1 := fun h ↦ by
          have := L'.injective (Subtype.ext h); exact ne_of_lt hij this.symm
        have hlt := bottleneck_spDist_lt G hw' hreach (hbot (L' j).1)
          (by rw [hhop_eq, hhop_eq]; exact hle) hne
        have hgt := IsDistOrder.strictMono G hL' hij
        linarith
      have hsm₁ := hstrict hw₁ hord₁
      have hsm₂ := hstrict hw₂ hord₂
      -- Both `L₁` and `L₂` strictly sort `{v // v ≠ 0}` by `Fin.val`, hence `L₁ = L₂`!
      have hcomp_mono : StrictMono (L₂.trans L₁.symm) := fun i j hij ↦ by
        change L₁.symm (L₂ i) < L₁.symm (L₂ j)
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact ne_of_lt hij (L₂.injective (L₁.symm.injective heq)).symm
        · have h1 := hsm₁ hgt
          dsimp only at h1
          simp only [Equiv.apply_symm_apply] at h1
          have h2 := hsm₂ hij
          dsimp only at h2
          omega
      apply Equiv.ext; intro i
      have hid := strictMono_fin_eq_id hcomp_mono i
      change L₁.symm (L₂ i) = i at hid
      have := congrArg L₁ hid
      simpa using this.symm
    omega
  have hredir_iff : ∀ e : Fin (K + 1) × Fin (K + 1),
      (2 ≤ e.1.1 ∧ e.2.1 < e.1.1) ↔ (G.Adj e.1 e.2 ∧ 2 ≤ e.1.1 ∧ e.1.1 + 1 ≠ e.2.1) := fun e ↦ by
    constructor
    · rintro ⟨h2, hlt⟩; exact ⟨Or.inr hlt, h2, by omega⟩
    · rintro ⟨hadj, h2, hne⟩
      rcases hadj with hstep | hback
      · exact (hne hstep).elim
      · exact ⟨h2, hback⟩
  -- Exact redirected edge count `∑_{i=2}^K i = (K + 2) * (K - 1) / 2`:
  have hredir_card : (Finset.univ.filter fun e : Fin (K + 1) × Fin (K + 1) ↦
      2 ≤ e.1.1 ∧ e.2.1 < e.1.1).card = (K + 2) * (K - 1) / 2 := by
    have hbij : (Finset.univ.filter fun e : Fin (K + 1) × Fin (K + 1) ↦
          2 ≤ e.1.1 ∧ e.2.1 < e.1.1).card =
        (((Finset.range (K + 1)).filter (2 ≤ ·)).sigma Finset.range).card :=
      Finset.card_bij (fun e _ ↦ (⟨e.1.1, e.2.1⟩ : Σ _ : ℕ, ℕ))
        (fun e he ↦ by
          obtain ⟨h2, hlt⟩ := (Finset.mem_filter.mp he).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e.1.2, h2⟩,
            Finset.mem_range.mpr hlt⟩)
        (fun e₁ _ e₂ _ h ↦ by
          have h1 : e₁.1.1 = e₂.1.1 := congrArg Sigma.fst h
          have h2 : e₁.2.1 = e₂.2.1 := congrArg Sigma.snd h
          exact Prod.ext (Fin.ext h1) (Fin.ext h2))
        (fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hp1_lt, hp1_ge2⟩ := Finset.mem_filter.mp hp1
          have h1_lt : p.1 < K + 1 := Finset.mem_range.mp hp1_lt
          have h2_lt : p.2 < p.1 := Finset.mem_range.mp hp2
          refine ⟨(⟨p.1, h1_lt⟩, ⟨p.2, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_ge2, h2_lt⟩, rfl⟩)
    rw [hbij, Finset.card_sigma]
    have hsum2 : ∀ n : ℕ,
        2 * (∑ i ∈ (Finset.range (n + 1)).filter (2 ≤ ·), i) = (n + 2) * (n - 1) := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        cases m with
        | zero => simp
        | succ m' =>
          have hm : 2 ≤ m' + 1 + 1 := by omega
          simp only [hm, ↓reduceIte, Finset.sum_insert (show m' + 1 + 1 ∉
            (Finset.range (m' + 1 + 1)).filter (2 ≤ ·) from by simp)]
          have hsub1 : m' + 1 - 1 = m' := by omega
          have hsub2 : m' + 1 + 1 - 1 = m' + 1 := by omega
          rw [hsub1] at ih
          rw [hsub2, mul_add, ih]
          ring
    have hK := hsum2 K
    simp only [Finset.card_range]
    omega
  have hcomp0 : (compressedDijkstra G w 0).compCost = 0 := by
    have hbd := compressedDijkstra_comparisons G hpos hreach hdist
    rw [hfwd0, hell1] at hbd
    simp only [mul_zero, Nat.log_one_right, add_zero, Nat.le_zero] at hbd
    exact hbd
  exact ⟨hreach, hpos, hdist, hbot, hfwd0, hell1, hredir_iff, hredir_card, hcomp0⟩

end Finding3Counterexamples

end Papers.arxiv_2504_17327
