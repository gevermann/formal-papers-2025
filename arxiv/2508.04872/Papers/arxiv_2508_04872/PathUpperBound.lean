module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunny Atalig, Marek Chrobak, "A Refutation
   of Elmasry's $\tilde{O}(m \sqrt{n})$-Time Algorithm for Single-Source Shortest Paths",
   arXiv:2508.04872, https://arxiv.org/abs/2508.04872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04872.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Logarithmic Upper Bound for Directed Paths

Formalization of Section 4.1 (`main.tex:835-922`) of Atalig and Chrobak (`arXiv:2508.04872`),
proving that on any directed path with `m` edges (`m + 1` vertices) and arbitrary integer weights,
Elmasry's algorithm terminates in `O(log m)` iterations (explicitly at most `⌊log₂ m⌋ + 1`, and
`0` when all edges are already non-negative).

## Main definitions

* `Papers.arxiv_2508_04872.pathDigraph`: the directed path `v_0 → v_1 → … → v_m` with edge
  weights `P : List ℤ`.
* `Papers.arxiv_2508_04872.pathStateStep`, `pathEdgeStep`, `pathStep`: exact left-to-right
  transition computing `(η⁻, η)` and one iteration of Elmasry's algorithm on a path.
* `Papers.arxiv_2508_04872.contract`: zero-removal and consecutive same-sign merging of a
  weight sequence (`main.tex:879-885`).
* `Papers.arxiv_2508_04872.IsAlt`, `negCount`: alternating nonzero weight sequences and count
  of negative blocks.

## Main results

* `pathDigraph_elmasryStep_iso` and `pathDigraph_elmasryIter_iso`: exact bridge showing that `t`
  iterations of Elmasry's algorithm on `pathDigraph P` coincide with `pathDigraph (pathStep^[t] P)`.
* `pathStep_zero_invariance` and `contract_pathStep`: zero-weight edges stay zero and contraction
  commutes with `pathStep` (`main.tex:874-885`).
* `pathStep_negSegment_behavior`: exact before/after transformation of a neg-segment
  (`main.tex:886-914`).
* `path_block_counterexample_nonzero_entry` and `pathStepFrom_block_exact`: formalization note
  witness and sharp characterization for `main.tex:858-866`, showing that on an alternating block
  entering with `η⁻(v_i) = 0, η(v_i) = c ≤ 0`, the first edge maps to `c`, the reduced block sum
  is `c + max 0 (neg + pos.sum)`, and the following negative edge maps to `min 0 (neg + pos.sum)`.
* `negCount_contract_pathStep_le`: the number of negative blocks in the contracted sequence at
  least halves in every iteration (`main.tex:916-921`).
* `pathDigraph_elmasry_upper_bound`: every weighted directed path with `m` edges is neutralized
  within `Nat.log 2 m + 1` iterations (and `0` if already non-negative).
-/

public section

namespace Papers.arxiv_2508_04872

open TauCeti WeightedDigraph

/-- The directed path `0 → 1 → … → P.length` with edge weight `P[i]` on `i → i + 1`
(`main.tex:846-847, 879`). -/
@[expose]
def pathDigraph (P : List ℤ) : WeightedDigraph (Fin (P.length + 1)) where
  Adj i j := j.val = i.val + 1
  weight i _ := if h : i.val < P.length then P[i.val] else 0

/-- A directed path is acyclic. -/
theorem pathDigraph_isAcyclic (P : List ℤ) : (pathDigraph P).IsAcyclic :=
  IsAcyclic.of_rank Fin.val (fun _ _ h ↦ by change _ = _ + 1 at h; omega)

/-- A directed path has no negative cycles. -/
theorem pathDigraph_noNegCycle (P : List ℤ) : (pathDigraph P).NoNegCycle :=
  NoNegCycle.of_isAcyclic (pathDigraph_isAcyclic P)

/-- `pathDigraph P` is neutralized if and only if every weight in `P` is non-negative. -/
theorem pathDigraph_isNeutralized_iff (P : List ℤ) :
    (pathDigraph P).IsNeutralized ↔ ∀ w ∈ P, 0 ≤ w := by
  rw [isNeutralized_iff]
  constructor
  · intro h w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hadj : (pathDigraph P).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := rfl
    have hnn := h hadj
    simpa [pathDigraph, hi] using hnn
  · intro h i j hij
    have hv : j.val = i.val + 1 := hij
    have hi : i.val < P.length := by omega
    simpa [pathDigraph, hi] using h P[i.val] (List.getElem_mem hi)

/-- Left-to-right state transition `(η⁻(k), η(k)) ↦ (η⁻(k+1), η(k+1))` across an edge of weight
`w` on a directed path. -/
def pathStateStep (st : ℤ × ℤ) (w : ℤ) : ℤ × ℤ :=
  if w < 0 then (st.1 + w, st.1 + w)
  else if w = 0 then st
  else (0, min 0 (st.2 + w))

/-- Reduced edge weight `w + η(k) - η(k+1)` produced across an edge of weight `w` from state
`st = (η⁻(k), η(k))`. -/
def pathEdgeStep (st : ℤ × ℤ) (w : ℤ) : ℤ :=
  if w < 0 then st.2 - st.1
  else if w = 0 then 0
  else max 0 (st.2 + w)

theorem pathEdgeStep_eq (st : ℤ × ℤ) (w : ℤ) :
    pathEdgeStep st w = w + st.2 - (pathStateStep st w).2 := by
  unfold pathEdgeStep pathStateStep
  split_ifs <;> omega

/-- State transition preserves the invariant `st.2 ≤ st.1 ≤ 0`. -/
theorem pathStateStep_inv {st : ℤ × ℤ} (h1 : st.2 ≤ st.1) (h2 : st.1 ≤ 0) (w : ℤ) :
    (pathStateStep st w).2 ≤ (pathStateStep st w).1 ∧ (pathStateStep st w).1 ≤ 0 := by
  unfold pathStateStep
  split_ifs <;> omega

/-- Iterated state fold along a list of edge weights preserves `st.2 ≤ st.1 ≤ 0`. -/
theorem foldl_pathStateStep_inv {st : ℤ × ℤ} (h1 : st.2 ≤ st.1) (h2 : st.1 ≤ 0) (P : List ℤ) :
    (P.foldl pathStateStep st).2 ≤ (P.foldl pathStateStep st).1 ∧
    (P.foldl pathStateStep st).1 ≤ 0 := by
  induction P generalizing st with
  | nil => exact ⟨h1, h2⟩
  | cons w ws ih =>
    have ⟨h1', h2'⟩ := pathStateStep_inv h1 h2 w
    exact ih h1' h2'

/-- Apply one iteration of Elmasry's algorithm to a path weight sequence starting from state
`st`. -/
def pathStepFrom (st : ℤ × ℤ) : List ℤ → List ℤ
  | [] => []
  | w :: ws => pathEdgeStep st w :: pathStepFrom (pathStateStep st w) ws

/-- Apply one iteration of Elmasry's algorithm to a path weight sequence `P` (starting from
`η⁻(0) = η(0) = 0`). -/
def pathStep (P : List ℤ) : List ℤ :=
  pathStepFrom (0, 0) P

theorem pathStep_eq (P : List ℤ) : pathStep P = pathStepFrom (0, 0) P := by
  unfold pathStep; rfl

@[simp]
theorem pathStepFrom_nil (st : ℤ × ℤ) : pathStepFrom st [] = [] := by
  unfold pathStepFrom; rfl

@[simp]
theorem pathStepFrom_cons (st : ℤ × ℤ) (w : ℤ) (ws : List ℤ) :
    pathStepFrom st (w :: ws) = pathEdgeStep st w :: pathStepFrom (pathStateStep st w) ws := by
  conv_lhs => unfold pathStepFrom

@[simp]
theorem pathStepFrom_length (st : ℤ × ℤ) (P : List ℤ) :
    (pathStepFrom st P).length = P.length := by
  induction P generalizing st with
  | nil => rfl
  | cons w ws ih => simp [ih]

@[simp]
theorem pathStep_length (P : List ℤ) : (pathStep P).length = P.length :=
  pathStepFrom_length (0, 0) P

theorem pathStepFrom_append (st : ℤ × ℤ) (P Q : List ℤ) :
    pathStepFrom st (P ++ Q) =
      pathStepFrom st P ++ pathStepFrom (P.foldl pathStateStep st) Q := by
  induction P generalizing st with
  | nil => rfl
  | cons w ws ih => simp [ih]

theorem getElem_pathStepFrom (st : ℤ × ℤ) (P : List ℤ) (i : ℕ) (hi : i < P.length) :
    (pathStepFrom st P)[i]'(by rw [pathStepFrom_length]; exact hi) =
      pathEdgeStep ((P.take i).foldl pathStateStep st) P[i] := by
  induction P generalizing st i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [pathStepFrom_cons, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih (pathStateStep st w) i (by simpa using hi)

/-- Exact first-phase potential `η⁻` at vertex `k` of `pathDigraph P`. -/
theorem pathDigraph_negPotential (P : List ℤ) (k : Fin (P.length + 1)) :
    (pathDigraph P).negPotential k = ((P.take k.val).foldl pathStateStep (0, 0)).1 := by
  let f : Fin (P.length + 1) → ℤ := fun j ↦ ((P.take j.val).foldl pathStateStep (0, 0)).1
  have hf_inv : ∀ j : Fin (P.length + 1),
      ((P.take j.val).foldl pathStateStep (0, 0)).2 ≤ f j ∧ f j ≤ 0 := fun j ↦
    foldl_pathStateStep_inv le_rfl le_rfl (P.take j.val)
  have hf_succ : ∀ (i : ℕ) (hi : i < P.length),
      (P.take (i + 1)).foldl pathStateStep (0, 0) =
        pathStateStep ((P.take i).foldl pathStateStep (0, 0)) P[i] := by
    intro i hi
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
    rfl
  have hle : f k ≤ (pathDigraph P).negPotential k := by
    refine le_negPotential_of_edges (pathDigraph_noNegCycle P) f (fun j ↦ (hf_inv j).2) ?_ k
    intro u v huv hnp
    have hv : v.val = u.val + 1 := huv
    have hu : u.val < P.length := by omega
    have hwt : (pathDigraph P).weight u v = P[u.val] := by simp [pathDigraph, hu]
    rw [hwt] at hnp ⊢
    dsimp only [f]
    rw [hv, hf_succ u.val hu, pathStateStep]
    split_ifs <;> omega
  have hge : ∀ (j : ℕ) (hj : j < P.length + 1),
      (pathDigraph P).negPotential ⟨j, hj⟩ ≤ f ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa [f] using negPotential_nonpos (pathDigraph_noNegCycle P) ⟨0, hj⟩
    | succ j ih =>
      intro hj
      have hj' : j < P.length := by omega
      dsimp only [f]
      rw [hf_succ j hj', pathStateStep]
      split_ifs with hneg hzero
      · have hadj : (pathDigraph P).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := rfl
        have hnp : (pathDigraph P).weight ⟨j, by omega⟩ ⟨j + 1, hj⟩ ≤ 0 := by
          simp [pathDigraph, hj', le_of_lt hneg]
        have hstep := negPotential_le_add_of_nonpos (pathDigraph_noNegCycle P) hadj hnp
        have hwt : (pathDigraph P).weight ⟨j, by omega⟩ ⟨j + 1, hj⟩ = P[j] := by
          simp [pathDigraph, hj']
        have ihj := ih (by omega)
        dsimp only [f] at ihj
        dsimp only
        linarith
      · have hadj : (pathDigraph P).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := rfl
        have hnp : (pathDigraph P).weight ⟨j, by omega⟩ ⟨j + 1, hj⟩ ≤ 0 := by
          simp [pathDigraph, hj', hzero]
        have hstep := negPotential_le_add_of_nonpos (pathDigraph_noNegCycle P) hadj hnp
        have hwt : (pathDigraph P).weight ⟨j, by omega⟩ ⟨j + 1, hj⟩ = 0 := by
          simp [pathDigraph, hj', hzero]
        have ihj := ih (by omega)
        dsimp only [f] at ihj
        linarith
      · exact negPotential_nonpos (pathDigraph_noNegCycle P) ⟨j + 1, hj⟩
  exact le_antisymm (hge k.val k.isLt) hle

/-- Exact Elmasry potential `η` at vertex `k` of `pathDigraph P`. -/
theorem pathDigraph_elmasryPotential (P : List ℤ) (k : Fin (P.length + 1)) :
    (pathDigraph P).elmasryPotential k = ((P.take k.val).foldl pathStateStep (0, 0)).2 := by
  let g : Fin (P.length + 1) → ℤ := fun j ↦ ((P.take j.val).foldl pathStateStep (0, 0)).2
  have hg_inv : ∀ j : Fin (P.length + 1),
      g j ≤ ((P.take j.val).foldl pathStateStep (0, 0)).1 ∧
      ((P.take j.val).foldl pathStateStep (0, 0)).1 ≤ 0 := fun j ↦
    foldl_pathStateStep_inv le_rfl le_rfl (P.take j.val)
  have hf_succ : ∀ (i : ℕ) (hi : i < P.length),
      (P.take (i + 1)).foldl pathStateStep (0, 0) =
        pathStateStep ((P.take i).foldl pathStateStep (0, 0)) P[i] := by
    intro i hi
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
    rfl
  have hle : g k ≤ (pathDigraph P).elmasryPotential k := by
    refine le_elmasryPotential_of_edges (pathDigraph_noNegCycle P) g
      (fun j ↦ by rw [pathDigraph_negPotential]; exact (hg_inv j).1) ?_ k
    intro u v huv hnn
    have hv : v.val = u.val + 1 := huv
    have hu : u.val < P.length := by omega
    have hwt : (pathDigraph P).weight u v = P[u.val] := by simp [pathDigraph, hu]
    rw [hwt] at hnn ⊢
    dsimp only [g]
    rw [hv, hf_succ u.val hu, pathStateStep]
    split_ifs <;> omega
  have hge : ∀ (j : ℕ) (hj : j < P.length + 1),
      (pathDigraph P).elmasryPotential ⟨j, hj⟩ ≤ g ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa [g] using elmasryPotential_nonpos (pathDigraph_noNegCycle P) ⟨0, hj⟩
    | succ j ih =>
      intro hj
      have hj' : j < P.length := by omega
      dsimp only [g]
      rw [hf_succ j hj', pathStateStep]
      split_ifs with hneg hzero
      · have hnp := elmasryPotential_le_negPotential (pathDigraph_noNegCycle P) ⟨j + 1, hj⟩
        rw [pathDigraph_negPotential] at hnp
        dsimp only at hnp
        rw [hf_succ j hj', pathStateStep] at hnp
        simp only [hneg, ↓reduceIte] at hnp
        exact hnp
      · have hadj : (pathDigraph P).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := rfl
        have hnn : 0 ≤ (pathDigraph P).weight ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
          simp [pathDigraph, hj', hzero]
        have hstep := elmasryPotential_le_add_of_nonneg (pathDigraph_noNegCycle P) hadj hnn
        have hwt : (pathDigraph P).weight ⟨j, by omega⟩ ⟨j + 1, hj⟩ = 0 := by
          simp [pathDigraph, hj', hzero]
        have ihj := ih (by omega)
        dsimp only [g] at ihj
        linarith
      · have hadj : (pathDigraph P).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := rfl
        have hnn : 0 ≤ (pathDigraph P).weight ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
          simp only [pathDigraph, hj', ↓reduceDIte]
          omega
        have hstep := elmasryPotential_le_add_of_nonneg (pathDigraph_noNegCycle P) hadj hnn
        have hwt : (pathDigraph P).weight ⟨j, by omega⟩ ⟨j + 1, hj⟩ = P[j] := by
          simp [pathDigraph, hj']
        have h0 := elmasryPotential_nonpos (pathDigraph_noNegCycle P) ⟨j + 1, hj⟩
        have ihj := ih (by omega)
        dsimp only [g] at ihj
        dsimp only
        exact le_min h0 (by linarith)
  exact le_antisymm (hge k.val k.isLt) hle

/-- **One-step bridge isomorphism**: `(pathDigraph P).elmasryStep ≃ pathDigraph (pathStep P)`. -/
noncomputable def pathDigraph_elmasryStep_iso (P : List ℤ) :
    (pathDigraph P).elmasryStep.Iso (pathDigraph (pathStep P)) where
  toEquiv := finCongr (by rw [pathStep_length])
  map_adj_iff' {u v} := by
    simp [finCongr, pathDigraph]
  map_weight' {u v} huv := by
    have hv : v.val = u.val + 1 := huv
    have hu : u.val < P.length := by omega
    have hu' : u.val < (pathStep P).length := by rw [pathStep_length]; exact hu
    rw [elmasryStep_weight, pathDigraph_elmasryPotential, pathDigraph_elmasryPotential]
    simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast, pathDigraph, hu', hu, ↓reduceDIte]
    rw [show (pathStep P)[u.val]'hu' = (pathStepFrom (0, 0) P)[u.val]'(by simpa using hu) from rfl,
      getElem_pathStepFrom (0, 0) P u.val hu, pathEdgeStep_eq, hv, List.take_add_one,
      List.getElem?_eq_getElem hu, Option.toList_some, List.foldl_append]
    rfl

/-- **Iterated bridge isomorphism**:
`((pathDigraph P).elmasryIter t) ≃ pathDigraph (pathStep^[t] P)`. -/
noncomputable def pathDigraph_elmasryIter_iso (P : List ℤ) (t : ℕ) :
    ((pathDigraph P).elmasryIter t).Iso (pathDigraph (pathStep^[t] P)) := by
  induction t generalizing P with
  | zero =>
    exact
      { toEquiv := Equiv.refl _
        map_adj_iff' := fun {_ _} ↦ by rw [elmasryIter_zero]; rfl
        map_weight' := fun _ ↦ by rw [elmasryIter_zero]; rfl }
  | succ t ih =>
    rw [elmasryIter_succ_left, Function.iterate_succ_apply]
    have h1 := (pathDigraph_elmasryStep_iso P).elmasryIter
      (pathDigraph_noNegCycle P).elmasryStep t
    have h2 := ih (pathStep P)
    exact
      { toEquiv := h1.toEquiv.trans h2.toEquiv
        map_adj_iff' := fun {u v} ↦ by
          change (pathDigraph (pathStep^[t] (pathStep P))).Adj (h2.toEquiv (h1.toEquiv u))
            (h2.toEquiv (h1.toEquiv v)) ↔ _
          rw [h2.map_adj_iff', h1.map_adj_iff']
        map_weight' := fun {u v} huv ↦ by
          change (pathDigraph (pathStep^[t] (pathStep P))).weight (h2.toEquiv (h1.toEquiv u))
            (h2.toEquiv (h1.toEquiv v)) = _
          rw [h2.map_weight' ((h1.map_adj_iff').2 huv), h1.map_weight' huv] }

/-- Neutralization of `(pathDigraph P).elmasryIter t` is equivalent to all entries of
`pathStep^[t] P` being non-negative. -/
theorem pathDigraph_elmasryIter_isNeutralized_iff (P : List ℤ) (t : ℕ) :
    ((pathDigraph P).elmasryIter t).IsNeutralized ↔ ∀ w ∈ pathStep^[t] P, 0 ≤ w := by
  rw [← (pathDigraph_elmasryIter_iso P t).isNeutralized_iff, pathDigraph_isNeutralized_iff]

/-- **Formalization note witness for `main.tex:858-861`**:
On the path `P = [-5, 1, -2, 3, -1]`, the second block `v_2 → v_3 → v_4` (0-indexed) has
`ℓ_1 = 1 > 0`, `ℓ_2 = -2 < 0`, `ℓ_3 = 3 > 0`, `ℓ_4 = -1 < 0`, and `ℓ_{2,4} = -2 + 3 = 1 ≥ 0`,
yet after one iteration `pathStep P = [0, 0, -4, 1, 0]`, so the reduced weight of `v_2 → v_3` is
`-4 ≠ 0` and the reduced length of `v_2 → v_3 → v_4` is `-3 ≠ 1 = ℓ_{2,4}` (because
`η(v_2) = -4 < 0`). -/
theorem path_block_counterexample_nonzero_entry :
    pathStep [-5, 1, -2, 3, -1] = [0, 0, -4, 1, 0] ∧
    (pathDigraph [-5, 1, -2, 3, -1]).elmasryPotential ⟨2, by decide⟩ = -4 ∧
    (pathDigraph [-5, 1, -2, 3, -1]).elmasryStep.weight ⟨2, by decide⟩ ⟨3, by decide⟩ = -4 ∧
    (pathDigraph [-5, 1, -2, 3, -1]).elmasryStep.weight ⟨2, by decide⟩ ⟨3, by decide⟩ +
      (pathDigraph [-5, 1, -2, 3, -1]).elmasryStep.weight ⟨3, by decide⟩ ⟨4, by decide⟩ = -3 := by
  have hstep : pathStep [-5, 1, -2, 3, -1] = [0, 0, -4, 1, 0] := by decide
  refine ⟨hstep, ?_, ?_, ?_⟩
  · rw [pathDigraph_elmasryPotential]; decide
  · rw [elmasryStep_weight, pathDigraph_elmasryPotential, pathDigraph_elmasryPotential]
    decide
  · rw [elmasryStep_weight, elmasryStep_weight, pathDigraph_elmasryPotential,
      pathDigraph_elmasryPotential, pathDigraph_elmasryPotential]
    decide

private theorem pathStepFrom_pos_sum_and_state (pos : List ℤ) (hpos : ∀ w ∈ pos, 0 < w) :
    ∀ s : ℤ, s ≤ 0 →
      (pathStepFrom (0, s) pos).sum = max 0 (s + pos.sum) ∧
      pos.foldl pathStateStep (0, s) = (0, min 0 (s + pos.sum)) := by
  induction pos with
  | nil =>
    intro s hs
    simp [max_eq_left hs, min_eq_right hs]
  | cons w ws ih =>
    intro s hs
    have hw : 0 < w := hpos w List.mem_cons_self
    have hws : ∀ x ∈ ws, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    have hnw : ¬ (w < 0) := by omega
    have hw0 : w ≠ 0 := by omega
    have hst : pathStateStep (0, s) w = (0, min 0 (s + w)) := by
      simp [pathStateStep, hnw, hw0]
    have hedge : pathEdgeStep (0, s) w = max 0 (s + w) := by
      simp [pathEdgeStep, hnw, hw0]
    obtain ⟨ih_sum, ih_st⟩ := ih hws (min 0 (s + w)) (min_le_left _ _)
    simp only [pathStepFrom_cons, List.sum_cons, List.foldl_cons, hedge, hst, ih_sum, ih_st]
    constructor
    · by_cases hsw : 0 ≤ s + w
      · have hws_nn : 0 ≤ ws.sum := List.sum_nonneg (fun x hx ↦ le_of_lt (hws x hx))
        rw [max_eq_right hsw, min_eq_left hsw, zero_add, max_eq_right hws_nn,
          max_eq_right (by omega)]
        omega
      · rw [max_eq_left (by omega), min_eq_right (by omega), zero_add, add_assoc]
    · by_cases hsw : 0 ≤ s + w
      · have hws_nn : 0 ≤ ws.sum := List.sum_nonneg (fun x hx ↦ le_of_lt (hws x hx))
        rw [min_eq_left hsw, zero_add, min_eq_left hws_nn, min_eq_left (by omega)]
      · have hmin1 : min 0 (s + w) = s + w := min_eq_right (by omega)
        rw [hmin1, add_assoc]

/-- **Sharp characterization of alternating block reweighting** (`main.tex:850-866`):
On a block consisting of a negative edge `neg < 0`, a nonempty positive run `pos`
(`pos ≠ []`, `∀ w ∈ pos, 0 < w`), and a following negative edge `nextNeg < 0`, entering at state
`(0, c)` (i.e. `η⁻(v_i) = 0`, `η(v_i) = c`):
1. the reduced weight of the first edge `neg` is `c` (so `= 0` if and only if `η(v_i) = 0`),
2. the reduced sum along `neg :: pos` is `c + max 0 (neg + pos.sum)` (recovering `neg + pos.sum`
   when `c = 0` and `0 ≤ neg + pos.sum`),
3. the reduced weight of `nextNeg` is `min 0 (neg + pos.sum)` (`0` when `0 ≤ neg + pos.sum`, and
   `neg + pos.sum < 0` when `neg + pos.sum < 0`). -/
theorem pathStepFrom_block_exact {c neg nextNeg : ℤ} {pos : List ℤ}
    (hneg : neg < 0) (hpos_ne : pos ≠ []) (hpos : ∀ w ∈ pos, 0 < w) (hnext : nextNeg < 0) :
    (pathStepFrom (0, c) (neg :: pos)).head? = some c ∧
    (pathStepFrom (0, c) (neg :: pos)).sum = c + max 0 (neg + pos.sum) ∧
    (pathStepFrom (0, c) (neg :: (pos ++ [nextNeg]))).getLast? =
      some (min 0 (neg + pos.sum)) := by
  have he0 : pathEdgeStep (0, c) neg = c := by simp [pathEdgeStep, hneg]
  have hs0 : pathStateStep (0, c) neg = (neg, neg) := by simp [pathStateStep, hneg]
  cases pos with
  | nil => exact absurd rfl hpos_ne
  | cons w ws =>
    have hw : 0 < w := hpos w List.mem_cons_self
    have hws : ∀ x ∈ ws, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    have hnw : ¬ (w < 0) := by omega
    have hw0 : w ≠ 0 := by omega
    have hst : pathStateStep (neg, neg) w = (0, min 0 (neg + w)) := by
      simp [pathStateStep, hnw, hw0]
    have hedge : pathEdgeStep (neg, neg) w = max 0 (neg + w) := by
      simp [pathEdgeStep, hnw, hw0]
    obtain ⟨ih_sum, ih_st⟩ := pathStepFrom_pos_sum_and_state ws hws (min 0 (neg + w))
      (min_le_left _ _)
    have hpos_step : (pathStepFrom (neg, neg) (w :: ws)).sum = max 0 (neg + (w :: ws).sum) ∧
        (w :: ws).foldl pathStateStep (neg, neg) = (0, min 0 (neg + (w :: ws).sum)) := by
      simp only [pathStepFrom_cons, List.sum_cons, List.foldl_cons, hedge, hst, ih_sum, ih_st]
      constructor
      · by_cases hnw' : 0 ≤ neg + w
        · have hws_nn : 0 ≤ ws.sum := List.sum_nonneg (fun x hx ↦ le_of_lt (hws x hx))
          rw [max_eq_right hnw', min_eq_left hnw', zero_add, max_eq_right hws_nn,
            max_eq_right (by omega)]
          omega
        · rw [max_eq_left (by omega), min_eq_right (by omega), zero_add, add_assoc]
      · by_cases hnw' : 0 ≤ neg + w
        · have hws_nn : 0 ≤ ws.sum := List.sum_nonneg (fun x hx ↦ le_of_lt (hws x hx))
          rw [min_eq_left hnw', zero_add, min_eq_left hws_nn, min_eq_left (by omega)]
        · have hmin1 : min 0 (neg + w) = neg + w := min_eq_right (by omega)
          rw [hmin1, add_assoc]
    refine ⟨by simp [pathStepFrom_cons, he0], ?_, ?_⟩
    · rw [pathStepFrom_cons, List.sum_cons, he0, hs0, hpos_step.1]
    · rw [pathStepFrom_cons, he0, hs0, pathStepFrom_append, hpos_step.2]
      have hnext_step : pathStepFrom (0, min 0 (neg + (w :: ws).sum)) [nextNeg] =
          [min 0 (neg + (w :: ws).sum)] := by
        simp [pathEdgeStep, hnext]
      rw [hnext_step]
      simp [List.getLast?_cons]

/-! ### Zero-Weight Elimination and Sign Contraction (`main.tex:874-885`) -/

/-- Remove all zero-weight entries from a path weight sequence (`main.tex:874-876`). -/
def removeZeros (P : List ℤ) : List ℤ :=
  P.filter (· ≠ 0)

@[simp]
theorem removeZeros_nil : removeZeros [] = [] := by
  unfold removeZeros; rfl

@[simp]
theorem removeZeros_cons_zero (ws : List ℤ) : removeZeros (0 :: ws) = removeZeros ws := by
  simp [removeZeros]

theorem removeZeros_cons_ne {w : ℤ} (hw : w ≠ 0) (ws : List ℤ) :
    removeZeros (w :: ws) = w :: removeZeros ws := by
  simp [removeZeros, hw]

@[simp]
theorem removeZeros_append (P Q : List ℤ) :
    removeZeros (P ++ Q) = removeZeros P ++ removeZeros Q := by
  simp [removeZeros]

@[simp]
theorem removeZeros_idem (P : List ℤ) : removeZeros (removeZeros P) = removeZeros P := by
  simp [removeZeros, List.filter_filter]

theorem mem_removeZeros_iff {w : ℤ} {P : List ℤ} : w ∈ removeZeros P ↔ w ∈ P ∧ w ≠ 0 := by
  simp [removeZeros]

@[simp]
theorem removeZeros_replicate_zero (k : ℕ) : removeZeros (List.replicate k 0) = [] := by
  rw [removeZeros, List.filter_eq_nil_iff]
  intro x hx
  rw [List.mem_replicate] at hx
  simp [hx.2]

theorem foldl_pathStateStep_removeZeros (st : ℤ × ℤ) (P : List ℤ) :
    (removeZeros P).foldl pathStateStep st = P.foldl pathStateStep st := by
  induction P generalizing st with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : w = 0
    · subst hw
      have h0 : pathStateStep st 0 = st := by simp [pathStateStep]
      simpa [removeZeros, h0] using ih st
    · simpa [removeZeros, hw] using ih (pathStateStep st w)

/-- **Zero-weight edge invariance** (`main.tex:874-876, 944-950`):
zero-weight edges stay zero and do not affect the transformation of non-zero edges. -/
theorem removeZeros_pathStepFrom (st : ℤ × ℤ) (P : List ℤ) :
    removeZeros (pathStepFrom st P) = removeZeros (pathStepFrom st (removeZeros P)) := by
  induction P generalizing st with
  | nil => rfl
  | cons w ws ih =>
    by_cases hw : w = 0
    · subst hw
      have hs : pathStateStep st 0 = st := by simp [pathStateStep]
      have he : pathEdgeStep st 0 = 0 := by simp [pathEdgeStep]
      simp only [removeZeros, List.filter_cons, decide_eq_true_eq, ne_eq, not_true_eq_false,
        ↓reduceIte, pathStepFrom_cons, he, hs]
      exact ih st
    · simp only [removeZeros, List.filter_cons, decide_eq_true_eq, ne_eq, hw, not_false_eq_true,
        ↓reduceIte, pathStepFrom_cons]
      by_cases he : pathEdgeStep st w = 0
      · simp only [he, not_true_eq_false, ↓reduceIte]
        exact ih (pathStateStep st w)
      · simp only [he, not_false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
        exact ih (pathStateStep st w)

theorem pathStep_zero_invariance (P : List ℤ) :
    removeZeros (pathStep P) = removeZeros (pathStep (removeZeros P)) :=
  removeZeros_pathStepFrom (0, 0) P

/-- Prepend a weight `w` to an already contracted list, dropping zeros and merging adjacent
same-sign entries (`main.tex:879-885`). -/
def contractCons (w : ℤ) (acc : List ℤ) : List ℤ :=
  if w = 0 then acc
  else match acc with
    | [] => [w]
    | x :: xs =>
      if (w < 0 ∧ x < 0) ∨ (0 < w ∧ 0 < x) then (w + x) :: xs
      else w :: x :: xs

/-- Contraction `P'` of a path weight sequence `P`: eliminates all zeros and combines consecutive
weights of the same sign (`main.tex:879-885`). -/
def contract : List ℤ → List ℤ
  | [] => []
  | w :: ws => contractCons w (contract ws)

/-- Predicate expressing that a weight list is zero-free with strictly alternating signs. -/
def IsAlt (l : List ℤ) : Prop :=
  (∀ w ∈ l, w ≠ 0) ∧ l.IsChain fun a b ↦ (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)

/-- Number of strictly negative entries in a weight list. -/
def negCount (l : List ℤ) : ℕ :=
  (l.filter (· < 0)).length

@[simp]
theorem contract_nil : contract [] = [] := by
  unfold contract; rfl

@[simp]
theorem contract_cons (w : ℤ) (ws : List ℤ) :
    contract (w :: ws) = contractCons w (contract ws) := by
  conv_lhs => unfold contract

@[simp]
theorem contractCons_zero (acc : List ℤ) : contractCons 0 acc = acc := by
  simp [contractCons]

@[simp]
theorem negCount_nil : negCount [] = 0 := by
  unfold negCount; rfl

theorem negCount_cons_neg {w : ℤ} (hw : w < 0) (ws : List ℤ) :
    negCount (w :: ws) = negCount ws + 1 := by
  simp [negCount, hw]

theorem negCount_cons_nonneg {w : ℤ} (hw : 0 ≤ w) (ws : List ℤ) :
    negCount (w :: ws) = negCount ws := by
  have h : ¬ (w < 0) := by omega
  simp [negCount, h]

theorem negCount_eq_zero_iff (l : List ℤ) :
    negCount l = 0 ↔ ∀ w ∈ l, 0 ≤ w := by
  simp only [negCount, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]

theorem isAlt_contractCons {w : ℤ} {acc : List ℤ} (hacc : IsAlt acc) :
    IsAlt (contractCons w acc) := by
  unfold contractCons
  split_ifs with hw
  · exact hacc
  · cases acc with
    | nil => exact ⟨by simpa using hw, List.isChain_singleton _⟩
    | cons x xs =>
      dsimp only
      have hx_ne : x ≠ 0 := hacc.1 x (List.mem_cons_self)
      split_ifs with hsame
      · refine ⟨fun z hz ↦ ?_, ?_⟩
        · rw [List.mem_cons] at hz
          rcases hz with rfl | hz
          · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · exact hacc.1 z (List.mem_cons_of_mem _ hz)
        · cases xs with
          | nil => exact List.isChain_singleton _
          | cons y ys =>
            have hchain := List.isChain_cons_cons.1 hacc.2
            rw [List.isChain_cons_cons]
            refine ⟨?_, hchain.2⟩
            rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rcases hchain.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
      · refine ⟨fun z hz ↦ ?_, ?_⟩
        · rw [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hw
          · exact hacc.1 z hz
        · rw [List.isChain_cons_cons]
          exact ⟨by omega, hacc.2⟩

theorem isAlt_contract (P : List ℤ) : IsAlt (contract P) := by
  induction P with
  | nil => exact ⟨by simp, List.isChain_nil⟩
  | cons w ws ih => exact isAlt_contractCons ih

theorem contract_eq_self_of_isAlt {l : List ℤ} (hl : IsAlt l) : contract l = l := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    have hw : w ≠ 0 := hl.1 w List.mem_cons_self
    have hws : IsAlt ws :=
      ⟨fun z hz ↦ hl.1 z (List.mem_cons_of_mem _ hz), hl.2.tail⟩
    rw [contract_cons, ih hws]
    unfold contractCons
    simp only [hw, ↓reduceIte]
    cases ws with
    | nil => rfl
    | cons x xs =>
      have hrel := (List.isChain_cons_cons.1 hl.2).1
      have hnsame : ¬ ((w < 0 ∧ x < 0) ∨ (0 < w ∧ 0 < x)) := by omega
      simp [hnsame]

theorem contract_idempotent (P : List ℤ) : contract (contract P) = contract P :=
  contract_eq_self_of_isAlt (isAlt_contract P)

theorem contractCons_same_sign_pos {e₁ e₂ : ℤ} (h1 : 0 < e₁) (h2 : 0 < e₂) (acc : List ℤ) :
    contractCons e₁ (contractCons e₂ acc) = contractCons (e₁ + e₂) acc := by
  have he1 : e₁ ≠ 0 := by omega
  have he2 : e₂ ≠ 0 := by omega
  have he12 : e₁ + e₂ ≠ 0 := by omega
  unfold contractCons
  simp only [he1, he2, he12, ↓reduceIte]
  cases acc with
  | nil =>
    have hsame : (e₁ < 0 ∧ e₂ < 0) ∨ (0 < e₁ ∧ 0 < e₂) := Or.inr ⟨h1, h2⟩
    simp [hsame]
  | cons x xs =>
    by_cases hx : 0 < x
    · have hs2 : (e₂ < 0 ∧ x < 0) ∨ (0 < e₂ ∧ 0 < x) := Or.inr ⟨h2, hx⟩
      have hs1 : (e₁ < 0 ∧ e₂ + x < 0) ∨ (0 < e₁ ∧ 0 < e₂ + x) := Or.inr ⟨h1, by omega⟩
      have hs12 : (e₁ + e₂ < 0 ∧ x < 0) ∨ (0 < e₁ + e₂ ∧ 0 < x) := Or.inr ⟨by omega, hx⟩
      simp [hs2, hs1, hs12, add_assoc]
    · have hns2 : ¬ ((e₂ < 0 ∧ x < 0) ∨ (0 < e₂ ∧ 0 < x)) := by omega
      have hs1 : (e₁ < 0 ∧ e₂ < 0) ∨ (0 < e₁ ∧ 0 < e₂) := Or.inr ⟨h1, h2⟩
      have hns12 : ¬ ((e₁ + e₂ < 0 ∧ x < 0) ∨ (0 < e₁ + e₂ ∧ 0 < x)) := by omega
      simp [hns2, hs1, hns12]

theorem negCount_contractCons_nonneg {e : ℤ} (he : 0 ≤ e) {acc : List ℤ} (hacc : IsAlt acc) :
    negCount (contractCons e acc) = negCount acc := by
  by_cases h0 : e = 0
  · subst h0; simp
  · have hpos : 0 < e := by omega
    unfold contractCons
    simp only [h0, ↓reduceIte]
    cases acc with
    | nil => simp [negCount_cons_nonneg he]
    | cons x xs =>
      dsimp only
      split_ifs with hsame
      · have hx : 0 < x := by omega
        rw [negCount_cons_nonneg (by omega), negCount_cons_nonneg (by omega)]
      · rw [negCount_cons_nonneg he]

theorem negCount_contractCons_le {e : ℤ} (acc : List ℤ) :
    negCount (contractCons e acc) ≤ negCount acc + 1 := by
  unfold contractCons
  split_ifs with h0
  · omega
  · cases acc with
    | nil =>
      by_cases he : e < 0
      · rw [negCount_cons_neg he]
      · rw [negCount_cons_nonneg (by omega)]; simp
    | cons x xs =>
      dsimp only
      split_ifs with hsame
      · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [negCount_cons_neg (by omega), negCount_cons_neg h2]; omega
        · rw [negCount_cons_nonneg (by omega), negCount_cons_nonneg (by omega)]; omega
      · by_cases he : e < 0
        · rw [negCount_cons_neg he]
        · rw [negCount_cons_nonneg (by omega)]; omega

theorem negCount_contractCons_of_neg_head {e x : ℤ} (he : e < 0) (hx : x < 0) (xs : List ℤ) :
    negCount (contractCons e (x :: xs)) = negCount (x :: xs) := by
  have he0 : e ≠ 0 := by omega
  have hsame : (e < 0 ∧ x < 0) ∨ (0 < e ∧ 0 < x) := Or.inl ⟨he, hx⟩
  unfold contractCons
  simp only [he0, ↓reduceIte, hsame]
  rw [negCount_cons_neg (by omega), negCount_cons_neg hx]

theorem negCount_contract_le_length (P : List ℤ) : negCount (contract P) ≤ P.length := by
  induction P with
  | nil => simp
  | cons w ws ih =>
    rw [contract_cons, List.length_cons]
    have := negCount_contractCons_le (e := w) (contract ws)
    omega

theorem negCount_contract_eq_zero_iff (P : List ℤ) :
    negCount (contract P) = 0 ↔ ∀ w ∈ P, 0 ≤ w := by
  induction P with
  | nil => simp
  | cons w ws ih =>
    rw [contract_cons, List.forall_mem_cons]
    by_cases h0 : w = 0
    · subst h0; simp [ih]
    · constructor
      · intro h
        have hpos : 0 < w := by
          by_contra hle
          have hw : w < 0 := by omega
          have hneg_pos : 0 < negCount (contractCons w (contract ws)) := by
            unfold contractCons
            simp only [h0, ↓reduceIte]
            cases hc : contract ws with
            | nil => rw [negCount_cons_neg hw]; simp
            | cons x xs =>
              dsimp only
              split_ifs with hs
              · rw [negCount_cons_neg (by omega)]; omega
              · rw [negCount_cons_neg hw]; omega
          omega
        rw [negCount_contractCons_nonneg (le_of_lt hpos) (isAlt_contract ws)] at h
        exact ⟨le_of_lt hpos, ih.1 h⟩
      · rintro ⟨hw, hws⟩
        rw [negCount_contractCons_nonneg hw (isAlt_contract ws)]
        exact ih.2 hws

/-- **Contraction commutes with `pathStep`** (`main.tex:879-885`):
for every valid state `st` (`st.2 ≤ st.1 ≤ 0`) and every weight list `P`:
1. `P` and `contract P` produce the exact same final potential state `(η⁻, η)`, and
2. `contract (pathStepFrom st P) = contract (pathStepFrom st (contract P))`. -/
theorem contract_pathStepFrom (P : List ℤ) :
    ∀ (st : ℤ × ℤ), st.2 ≤ st.1 → st.1 ≤ 0 →
      P.foldl pathStateStep st = (contract P).foldl pathStateStep st ∧
      contract (pathStepFrom st P) = contract (pathStepFrom st (contract P)) := by
  induction P with
  | nil => intro st _ _; exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    intro st h1 h2
    by_cases hw0 : w = 0
    · subst hw0
      have hst : pathStateStep st 0 = st := by simp [pathStateStep]
      have hedge : pathEdgeStep st 0 = 0 := by simp [pathEdgeStep]
      simp only [List.foldl_cons, hst, contract_cons, contractCons_zero, pathStepFrom_cons, hedge]
      exact ih st h1 h2
    · have ⟨h1', h2'⟩ := pathStateStep_inv h1 h2 w
      obtain ⟨ih_st, ih_out⟩ := ih (pathStateStep st w) h1' h2'
      set C := contract ws with hCdef
      have hC_alt : IsAlt C := isAlt_contract ws
      -- Reduce `(w :: ws)` to `(w :: C)` via IH, then compare `w :: C` with `contractCons w C`.
      have hst_wC : (w :: ws).foldl pathStateStep st = (w :: C).foldl pathStateStep st := by
        simpa [List.foldl_cons] using ih_st
      have hout_wC : contract (pathStepFrom st (w :: ws)) =
          contract (pathStepFrom st (w :: C)) := by
        simp only [pathStepFrom_cons, contract_cons]
        rw [ih_out]
      rw [hst_wC, hout_wC, contract_cons, ← hCdef]
      unfold contractCons
      simp only [hw0, ↓reduceIte]
      cases hC : C with
      | nil => exact ⟨rfl, rfl⟩
      | cons x xs =>
        dsimp only
        split_ifs with hsame
        · rcases hsame with ⟨hw_neg, hx_neg⟩ | ⟨hw_pos, hx_pos⟩
          · -- Two consecutive negative weights `w < 0, x < 0`.
            have hst_eq : pathStateStep (pathStateStep st w) x = pathStateStep st (w + x) := by
              have hwx : w + x < 0 := by omega
              simp only [pathStateStep, hw_neg, hx_neg, hwx, ↓reduceIte]
              ext <;> dsimp only <;> omega
            have he1 : pathEdgeStep st w = pathEdgeStep st (w + x) := by
              have hwx : w + x < 0 := by omega
              simp [pathEdgeStep, hw_neg, hwx]
            have he2 : pathEdgeStep (pathStateStep st w) x = 0 := by
              simp [pathEdgeStep, pathStateStep, hw_neg, hx_neg]
            constructor
            · simp only [List.foldl_cons, hst_eq]
            · simp only [pathStepFrom_cons, contract_cons, he1, he2, contractCons_zero, hst_eq]
          · -- Two consecutive positive weights `w > 0, x > 0`.
            have hst_eq : pathStateStep (pathStateStep st w) x = pathStateStep st (w + x) := by
              have hnw : ¬ (w < 0) := by omega
              have hnx : ¬ (x < 0) := by omega
              have hnwx : ¬ (w + x < 0) := by omega
              have hx0 : x ≠ 0 := by omega
              have hwx0 : w + x ≠ 0 := by omega
              simp only [pathStateStep, hnw, hnx, hnwx, hw0, hx0, hwx0, ↓reduceIte]
              simp only [Prod.mk.injEq, true_and]
              omega
            have hout_eq :
                contractCons (pathEdgeStep st w)
                  (contractCons (pathEdgeStep (pathStateStep st w) x)
                    (contract (pathStepFrom (pathStateStep st (w + x)) xs))) =
                contractCons (pathEdgeStep st (w + x))
                  (contract (pathStepFrom (pathStateStep st (w + x)) xs)) := by
              have hnw : ¬ (w < 0) := by omega
              have hnx : ¬ (x < 0) := by omega
              have hnwx : ¬ (w + x < 0) := by omega
              have hx0 : x ≠ 0 := by omega
              have hwx0 : w + x ≠ 0 := by omega
              simp only [pathEdgeStep, pathStateStep, hnw, hnx, hnwx, hw0, hx0, hwx0, ↓reduceIte]
              by_cases hbw : 0 < st.2 + w
              · have he1 : max 0 (st.2 + w) = st.2 + w := max_eq_right (by omega)
                have he2 : max 0 (min 0 (st.2 + w) + x) = x := by
                  rw [min_eq_left (by omega), zero_add, max_eq_right (by omega)]
                have he12 : max 0 (st.2 + (w + x)) = (st.2 + w) + x := by
                  rw [max_eq_right (by omega)]; omega
                rw [he1, he2, he12]
                exact contractCons_same_sign_pos hbw hx_pos _
              · have he1 : max 0 (st.2 + w) = 0 := max_eq_left (by omega)
                have hmin : min 0 (st.2 + w) = st.2 + w := min_eq_right (by omega)
                rw [he1, contractCons_zero, hmin, add_assoc]
            constructor
            · simp only [List.foldl_cons, hst_eq]
            · simp only [pathStepFrom_cons, contract_cons, hst_eq]
              exact hout_eq
        · exact ⟨rfl, rfl⟩

/-- Contraction commutes with `pathStep` (`main.tex:879-885`). -/
theorem contract_pathStep (P : List ℤ) :
    contract (pathStep P) = contract (pathStep (contract P)) :=
  (contract_pathStepFrom P (0, 0) le_rfl le_rfl).2

/-! ### Neg-Segment Analysis and Halving Theorem (`main.tex:886-921`) -/

/-- A pair `(a, b)` with `a < 0` and `b > 0` is terminal if `a + b > 0` (`main.tex:886`). -/
def IsTerminalPair (a b : ℤ) : Prop :=
  0 < a + b

/-- Exact one-step transformation of a single alternating pair `[a, b]` (`a < 0, b > 0`) starting
from entry state `(0, c)` (`c ≤ 0`), matching the before/after table of `main.tex:895-905`:
`[a, b]` maps to `[c, max 0 (a + b)]` with exit state `(0, min 0 (a + b))`. -/
theorem pathStepFrom_alt_pair {c a b : ℤ} (ha : a < 0) (hb : 0 < b) :
    pathStepFrom (0, c) [a, b] = [c, max 0 (a + b)] ∧
    ([a, b] : List ℤ).foldl pathStateStep (0, c) = (0, min 0 (a + b)) := by
  have hb_nneg : ¬ (b < 0) := by omega
  have hb_ne : b ≠ 0 := by omega
  simp [pathStepFrom, pathEdgeStep, pathStateStep, ha, hb_nneg, hb_ne]

/-- **Neg-segment transformation** (`main.tex:886-914`):
if a sequence of alternating pairs `[(a_0, b_0), …, (a_k, b_k)]` has `a_r + b_r ≤ 0` for `r < k`
(non-terminal) and `a_k + b_k > 0` (terminal), then starting from `(0, 0)`:
- the first pair `(a_0, b_0)` maps to `[0, 0]` (or `[0, a_0 + b_0]` if `k = 0`),
- every intermediate pair `(a_r, b_r)` (`0 < r < k`) maps to `[a_{r-1} + b_{r-1}, 0]` (with
  `a_{r-1} + b_{r-1} ≤ 0`),
- the final pair `(a_k, b_k)` (`k ≥ 1`) maps to `[a_{k-1} + b_{k-1}, a_k + b_k]` with
  `a_{k-1} + b_{k-1} ≤ 0` and `a_k + b_k > 0`, and exits in state `(0, 0)`. -/
theorem pathStepFrom_negSegment_single {a b : ℤ} (ha : a < 0) (hb : 0 < b)
    (hterm : IsTerminalPair a b) :
    pathStepFrom (0, 0) [a, b] = [0, a + b] ∧
    ([a, b] : List ℤ).foldl pathStateStep (0, 0) = (0, 0) ∧
    negCount (contract (pathStepFrom (0, 0) [a, b])) = 0 := by
  have ⟨h1, h2⟩ := pathStepFrom_alt_pair (c := 0) ha hb
  have hmax : max 0 (a + b) = a + b := max_eq_right (le_of_lt hterm)
  have hmin : min 0 (a + b) = 0 := min_eq_left (le_of_lt hterm)
  rw [hmax] at h1
  rw [hmin] at h2
  refine ⟨h1, h2, ?_⟩
  rw [h1, negCount_contract_eq_zero_iff]
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> omega

/-- When an alternating list `A` starts with a negative entry `a < 0` and enters at state `(0, c)`
with `c < 0`, `contract (pathStepFrom (0, c) A)` starts with a strictly negative entry. -/
private theorem exists_neg_head_of_neg_entry {c a : ℤ} (hc : c < 0) (ha : a < 0) (rest : List ℤ) :
    ∃ x xs, contract (pathStepFrom (0, c) (a :: rest)) = x :: xs ∧ x < 0 := by
  have he : pathEdgeStep (0, c) a = c := by simp [pathEdgeStep, ha]
  rw [pathStepFrom_cons, contract_cons, he]
  have hc0 : c ≠ 0 := by omega
  unfold contractCons
  simp only [hc0, ↓reduceIte]
  cases contract (pathStepFrom (pathStateStep (0, c) a) rest) with
  | nil => exact ⟨c, [], rfl, hc⟩
  | cons y ys =>
    dsimp only
    split_ifs with hsame
    · exact ⟨c + y, ys, rfl, by omega⟩
    · exact ⟨c, y :: ys, rfl, hc⟩

/-- **Strong halving invariant** on any zero-free alternating list `A` starting from `(0, b)`
(`b ≤ 0`):
- if `b = 0`, `negCount (contract (pathStepFrom (0, 0) A)) ≤ negCount A / 2`;
- if `b < 0`, `negCount (contract (pathStepFrom (0, b) A)) ≤ (negCount A + 1) / 2`. -/
private theorem negCount_contract_pathStepFrom_alt :
    ∀ (n : ℕ) (A : List ℤ), A.length ≤ n → IsAlt A →
      ∀ b : ℤ, b ≤ 0 →
        negCount (contract (pathStepFrom (0, b) A)) ≤
          if b = 0 then negCount A / 2 else (negCount A + 1) / 2 := by
  intro n
  induction n with
  | zero =>
    intro A hlen _ b _
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA
    simp
  | succ n ih =>
    intro A hlen hA b hb
    cases A with
    | nil => simp
    | cons u rest =>
      have hu_ne : u ≠ 0 := hA.1 u List.mem_cons_self
      have hrest_alt : IsAlt rest :=
        ⟨fun z hz ↦ hA.1 z (List.mem_cons_of_mem _ hz), hA.2.tail⟩
      by_cases hu_pos : 0 < u
      · -- Head `u > 0`: emits non-negative `max 0 (b + u)`, moves to `(0, min 0 (b + u))`.
        have hnu : ¬ (u < 0) := by omega
        have he_nn : 0 ≤ pathEdgeStep (0, b) u := by simp [pathEdgeStep, hnu, hu_ne]
        have hst : pathStateStep (0, b) u = (0, min 0 (b + u)) := by
          simp [pathStateStep, hnu, hu_ne]
        rw [pathStepFrom_cons, contract_cons, hst,
          negCount_contractCons_nonneg he_nn (isAlt_contract _),
          negCount_cons_nonneg (le_of_lt hu_pos)]
        have hrec := ih rest (by simp at hlen; omega) hrest_alt (min 0 (b + u)) (min_le_left _ _)
        by_cases hb0 : b = 0
        · subst hb0
          have hmin : min 0 (0 + u) = 0 := min_eq_left (by omega)
          rw [hmin] at hrec ⊢
          simpa using hrec
        · split_ifs at hrec ⊢ <;> omega
      · -- Head `u < 0`.
        have hu_neg : u < 0 := by omega
        cases rest with
        | nil =>
          have he : pathEdgeStep (0, b) u = b := by simp [pathEdgeStep, hu_neg]
          rw [pathStepFrom_cons, pathStepFrom_nil, contract_cons, contract_nil, he,
            negCount_cons_neg hu_neg, negCount_nil]
          by_cases hb0 : b = 0
          · subst hb0; simp
          · simp only [hb0, ↓reduceIte, contractCons, negCount_cons_neg (by omega : b < 0),
              negCount_nil]
            omega
        | cons v tail =>
          have hv_pos : 0 < v := by
            have hrel := (List.isChain_cons_cons.1 hA.2).1
            omega
          have htail_alt : IsAlt tail :=
            ⟨fun z hz ↦ hrest_alt.1 z (List.mem_cons_of_mem _ hz), hrest_alt.2.tail⟩
          have hnv : ¬ (v < 0) := by omega
          have hv0 : v ≠ 0 := by omega
          have he1 : pathEdgeStep (0, b) u = b := by simp [pathEdgeStep, hu_neg]
          have hs1 : pathStateStep (0, b) u = (u, u) := by simp [pathStateStep, hu_neg]
          have he2 : pathEdgeStep (u, u) v = max 0 (u + v) := by
            simp [pathEdgeStep, hnv, hv0]
          have hs2 : pathStateStep (u, u) v = (0, min 0 (u + v)) := by
            simp [pathStateStep, hnv, hv0]
          rw [pathStepFrom_cons, pathStepFrom_cons, he1, hs1, he2, hs2, contract_cons,
            contract_cons, negCount_cons_neg hu_neg, negCount_cons_nonneg (le_of_lt hv_pos)]
          have hrec := ih tail (by simp at hlen; omega) htail_alt (min 0 (u + v)) (min_le_left _ _)
          by_cases huv : 0 ≤ u + v
          · -- Terminal or zero-sum pair: `min 0 (u + v) = 0`, `max 0 (u + v) ≥ 0`.
            have hmin : min 0 (u + v) = 0 := min_eq_left huv
            simp only [hmin, ↓reduceIte] at hrec
            have hT : negCount (contractCons (max 0 (u + v))
                (contract (pathStepFrom (0, 0) tail))) =
                negCount (contract (pathStepFrom (0, 0) tail)) :=
              negCount_contractCons_nonneg (le_max_left _ _) (isAlt_contract _)
            by_cases hb0 : b = 0
            · subst hb0
              simp only [hmin, contractCons_zero, hT, ↓reduceIte]
              omega
            · simp only [hmin, hb0, ↓reduceIte]
              have hle := negCount_contractCons_le (e := b)
                (contractCons (max 0 (u + v)) (contract (pathStepFrom (0, 0) tail)))
              rw [hT] at hle
              omega
          · -- Non-terminal pair: `u + v < 0`, so `max 0 (u + v) = 0`, `min 0 (u + v) = u + v`.
            have huv_neg : u + v < 0 := by omega
            have hmax : max 0 (u + v) = 0 := max_eq_left (le_of_lt huv_neg)
            have hmin : min 0 (u + v) = u + v := min_eq_right (le_of_lt huv_neg)
            have huv_ne : u + v ≠ 0 := by omega
            rw [hmax, hmin, contractCons_zero]
            simp only [hmin, huv_ne, ↓reduceIte] at hrec
            by_cases hb0 : b = 0
            · subst hb0
              simp only [contractCons_zero, ↓reduceIte]
              omega
            · simp only [hb0, ↓reduceIte]
              cases tail with
              | nil =>
                simp only [pathStepFrom_nil, contract_nil, negCount_nil]
                have hle := negCount_contractCons_le (e := b) []
                simp only [negCount_nil] at hle
                omega
              | cons w ws =>
                have hw_neg : w < 0 := by
                  have hrel := (List.isChain_cons_cons.1 hrest_alt.2).1
                  omega
                obtain ⟨x, xs, hT_eq, hx_neg⟩ :=
                  exists_neg_head_of_neg_entry huv_neg hw_neg ws
                rw [hT_eq, negCount_contractCons_of_neg_head (by omega) hx_neg xs, ← hT_eq]
                omega

/-- **Halving Theorem for Paths** (`main.tex:916-921`):
in one iteration of Elmasry's algorithm on any weighted path `P`, the number of negative blocks in
the contracted weight sequence at least halves. -/
theorem negCount_contract_pathStep_le (P : List ℤ) :
    negCount (contract (pathStep P)) ≤ negCount (contract P) / 2 := by
  rw [contract_pathStep, pathStep]
  have h := negCount_contract_pathStepFrom_alt (contract P).length (contract P) le_rfl
    (isAlt_contract P) 0 le_rfl
  simpa using h

/-- After `t` iterations on any weighted path `P`, `negCount (contract (pathStep^[t] P))` is at
most `negCount (contract P) / 2 ^ t`. -/
theorem negCount_contract_iterate_pathStep_le (P : List ℤ) (t : ℕ) :
    negCount (contract (pathStep^[t] P)) ≤ negCount (contract P) / 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 := negCount_contract_pathStep_le (pathStep^[t] P)
    have h2 : negCount (contract (pathStep^[t] P)) / 2 ≤ (negCount (contract P) / 2 ^ t) / 2 :=
      Nat.div_le_div_right ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h2
    exact le_trans h1 h2

/-- **Main Section 4.1 Theorem: `O(log m)` Upper Bound for Paths** (`main.tex:835-922`):
On any weighted directed path `P` with `m = P.length` edges (`m + 1` vertices):
1. if all edge weights are non-negative, `0` iterations suffice;
2. unconditionally, `Nat.log 2 P.length + 1` iterations suffice to neutralize every edge. -/
theorem pathDigraph_elmasry_upper_bound (P : List ℤ) :
    ((∀ w ∈ P, 0 ≤ w) → ((pathDigraph P).elmasryIter 0).IsNeutralized) ∧
    ((pathDigraph P).elmasryIter (Nat.log 2 P.length + 1)).IsNeutralized := by
  refine ⟨fun h ↦ by simpa [pathDigraph_isNeutralized_iff] using h, ?_⟩
  rw [pathDigraph_elmasryIter_isNeutralized_iff, ← negCount_contract_eq_zero_iff]
  have hle := negCount_contract_iterate_pathStep_le P (Nat.log 2 P.length + 1)
  have hlen : negCount (contract P) ≤ P.length := negCount_contract_le_length P
  have hlt : P.length < 2 ^ (Nat.log 2 P.length + 1) :=
    Nat.lt_pow_succ_log_self (by decide) P.length
  have hdiv : negCount (contract P) / 2 ^ (Nat.log 2 P.length + 1) = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt hlen hlt)
  omega

end Papers.arxiv_2508_04872
