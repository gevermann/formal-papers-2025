module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, Michael Lucas, Steven J.
   Miller, Iana Vranesko, Ren Watson, Cameron White, "The Ordered Zeckendorf Game",
   arXiv:2508.20222, https://arxiv.org/abs/2508.20222. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20222.ShortestGame
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Data.Multiset.Sort

/-!
# The Classical (Unordered) Two-Player Zeckendorf Game and Shortest Game Equivalence

This module formalizes Definition 1.1 ("The Two Player Zeckendorf Game",
`finilized.tex`, lines 116-124) and the minimum game length
equivalence remark (`finilized.tex`, line 502) for `arXiv:2508.20222`.

In the classical Zeckendorf game, game states are unordered multisets `m : Multiset ℕ` of positive
Fibonacci indices starting from `classicalInitialState n = Multiset.replicate n 1`. Players apply
four unordered replacement rules (`ClassicalMoveKind`: `merge`, `mergeOnes`, `split`, `splitTwos`),
forming the directed game graph `classicalGameDigraph : Digraph (Multiset ℕ)`.

## Main declarations

- `Papers.arxiv_2508_20222.IsValidClassicalState`, `classicalInitialState`, `classicalSumFib`:
  multiset game states, initial configuration of `n` copies of `1`, and Fibonacci sum invariant.
- `Papers.arxiv_2508_20222.ClassicalMoveKind`, `ClassicalStep`, `ClassicalMove`,
  `classicalGameDigraph`, `ClassicalPlay`, `classicalMinGameLength`: the four classical move
  rules, game digraph on `Multiset ℕ`, plays, and minimum game length.
- `Papers.arxiv_2508_20222.classicalGameDigraph_isSink_iff`: a valid multiset state is terminal
  if and only if it equals `(orderedZeckendorf (classicalSumFib m) : Multiset ℕ)`.
- `Papers.arxiv_2508_20222.sub_zeckendorfCount_le_of_classicalPlay`,
  `Papers.arxiv_2508_20222.mergeOnlyPlay_to_classicalPlay`,
  `Papers.arxiv_2508_20222.classical_shortest_game_length`: the minimum game length of the
  classical Zeckendorf game equals `n - zeckendorfCount n` and coincides with `minGameLength n`.
- `Papers.arxiv_2508_20222.classicalStep_witnesses`: concrete non-vacuity witnesses for all
  four classical move rules on valid states.
-/

public section

namespace Papers.arxiv_2508_20222

/-! ### Multiset game states and Fibonacci sum invariant -/

/-- A multiset of Fibonacci indices is a valid classical game state if every entry is at least
`1`. -/
def IsValidClassicalState (m : Multiset ℕ) : Prop :=
  ∀ i ∈ m, 1 ≤ i

/-- Definitional unfolding of `IsValidClassicalState`. -/
theorem isValidClassicalState_def (m : Multiset ℕ) :
    IsValidClassicalState m = ∀ i ∈ m, 1 ≤ i := by
  rfl

/-- Characterization of `IsValidClassicalState`. -/
@[simp]
theorem isValidClassicalState_iff {m : Multiset ℕ} :
    IsValidClassicalState m ↔ ∀ i ∈ m, 1 ≤ i :=
  Iff.rfl

/-- Compatibility of state validity under list-to-multiset coercion. -/
theorem isValidClassicalState_coe (s : List ℕ) :
    IsValidClassicalState (s : Multiset ℕ) ↔ IsValidState s := by
  simp [isValidClassicalState_iff, isValidState_iff]

/-- Initial classical state consisting of `n` copies of `F_1 = 1`. -/
def classicalInitialState (n : ℕ) : Multiset ℕ :=
  Multiset.replicate n 1

/-- Definitional unfolding of `classicalInitialState`. -/
theorem classicalInitialState_def (n : ℕ) :
    classicalInitialState n = Multiset.replicate n 1 := by
  rfl

/-- The cardinality of `classicalInitialState n` is `n`. -/
@[simp]
theorem card_classicalInitialState (n : ℕ) : (classicalInitialState n).card = n := by
  simp [classicalInitialState_def]

/-- Every initial state `classicalInitialState n` is a valid classical state. -/
theorem isValidClassicalState_classicalInitialState (n : ℕ) :
    IsValidClassicalState (classicalInitialState n) := by
  intro i hi
  rw [classicalInitialState_def, Multiset.mem_replicate] at hi
  omega

/-- Coercing `initialState n` to `Multiset ℕ` yields `classicalInitialState n`. -/
theorem coe_initialState (n : ℕ) :
    (initialState n : Multiset ℕ) = classicalInitialState n := by
  rw [initialState_def, classicalInitialState_def, Multiset.coe_replicate]

/-- Total Fibonacci value `∑ F_i` represented by a multiset state `m`. -/
def classicalSumFib (m : Multiset ℕ) : ℕ :=
  (m.map paperFib).sum

/-- Definitional unfolding of `classicalSumFib`. -/
theorem classicalSumFib_def (m : Multiset ℕ) :
    classicalSumFib m = (m.map paperFib).sum := by
  rfl

/-- Compatibility of `classicalSumFib` with list-to-multiset coercion. -/
@[simp]
theorem classicalSumFib_coe (s : List ℕ) :
    classicalSumFib (s : Multiset ℕ) = sumFib s := by
  rw [classicalSumFib_def, sumFib_def, Multiset.map_coe, Multiset.sum_coe]

/-- The Fibonacci sum of `classicalInitialState n` equals `n`. -/
@[simp]
theorem classicalSumFib_classicalInitialState (n : ℕ) :
    classicalSumFib (classicalInitialState n) = n := by
  rw [← coe_initialState, classicalSumFib_coe, sumFib_initialState]

/-! ### Classical move rules, game digraph, and plays -/

/-- The four legal move rules of the classical (unordered) Zeckendorf Game. -/
inductive ClassicalMoveKind : Type
  | merge
  | mergeOnes
  | split
  | splitTwos
  deriving DecidableEq, Repr

/-- Performing classical move rule `kind` transforms multiset state `s` into `t`. -/
def ClassicalStep (kind : ClassicalMoveKind) (s t : Multiset ℕ) : Prop :=
  match kind with
  | .merge => ∃ m i, 1 ≤ i ∧ s = m + {i, i + 1} ∧ t = m + {i + 2}
  | .mergeOnes => ∃ m, s = m + {1, 1} ∧ t = m + {2}
  | .split => ∃ m i, 2 < i ∧ s = m + {i, i} ∧ t = m + {i - 2, i + 1}
  | .splitTwos => ∃ m, s = m + {2, 2} ∧ t = m + {1, 3}

@[simp]
theorem classicalStep_merge (s t : Multiset ℕ) :
    ClassicalStep .merge s t ↔ ∃ m i, 1 ≤ i ∧ s = m + {i, i + 1} ∧ t = m + {i + 2} :=
  Iff.rfl

@[simp]
theorem classicalStep_mergeOnes (s t : Multiset ℕ) :
    ClassicalStep .mergeOnes s t ↔ ∃ m, s = m + {1, 1} ∧ t = m + {2} :=
  Iff.rfl

@[simp]
theorem classicalStep_split (s t : Multiset ℕ) :
    ClassicalStep .split s t ↔ ∃ m i, 2 < i ∧ s = m + {i, i} ∧ t = m + {i - 2, i + 1} :=
  Iff.rfl

@[simp]
theorem classicalStep_splitTwos (s t : Multiset ℕ) :
    ClassicalStep .splitTwos s t ↔ ∃ m, s = m + {2, 2} ∧ t = m + {1, 3} :=
  Iff.rfl

/-- Single legal move relation `s → t` in the classical Zeckendorf Game. -/
def ClassicalMove (s t : Multiset ℕ) : Prop :=
  ∃ kind, ClassicalStep kind s t

/-- Definitional unfolding of `ClassicalMove`. -/
theorem classicalMove_def (s t : Multiset ℕ) :
    ClassicalMove s t = ∃ kind, ClassicalStep kind s t := by
  rfl

/-- The classical Zeckendorf Game modeled as a `Digraph (Multiset ℕ)`. -/
def classicalGameDigraph : Digraph (Multiset ℕ) where
  Adj := ClassicalMove

/-- Adjacency in `classicalGameDigraph` coincides with `ClassicalMove`. -/
@[simp]
theorem classicalGameDigraph_adj (s t : Multiset ℕ) :
    classicalGameDigraph.Adj s t ↔ ClassicalMove s t :=
  Iff.rfl

/-- An explicit sequence of legal classical moves from `s` to `t`, indexed by move count. -/
inductive ClassicalPlay : Multiset ℕ → Multiset ℕ → ℕ → Prop
  | refl (s : Multiset ℕ) : ClassicalPlay s s 0
  | step {s u t : Multiset ℕ} {len : ℕ} :
      ClassicalMove s u → ClassicalPlay u t len → ClassicalPlay s t (len + 1)

/-- Minimal number of moves among all complete plays of the classical Zeckendorf Game starting from
`classicalInitialState n` and terminating at a sink in `classicalGameDigraph`. -/
noncomputable def classicalMinGameLength (n : ℕ) : ℕ :=
  sInf {len : ℕ |
    ∃ t, classicalGameDigraph.IsSink t ∧ ClassicalPlay (classicalInitialState n) t len}

/-- Definitional unfolding of `classicalMinGameLength`. -/
theorem classicalMinGameLength_def (n : ℕ) :
    classicalMinGameLength n =
      sInf {len : ℕ |
        ∃ t, classicalGameDigraph.IsSink t ∧ ClassicalPlay (classicalInitialState n) t len} := by
  rfl

/-! ### Invariants: state validity and Fibonacci sum -/

private lemma mem_add_pair {m : Multiset ℕ} {a b x : ℕ} :
    x ∈ m + {a, b} ↔ x ∈ m ∨ x = a ∨ x = b := by
  simp only [Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton]

private lemma mem_add_singleton {m : Multiset ℕ} {a x : ℕ} :
    x ∈ m + {a} ↔ x ∈ m ∨ x = a := by
  simp

/-- Every classical move step preserves state validity (`1 ≤ i` for all entries). -/
theorem isValidClassicalState_of_classicalStep {kind : ClassicalMoveKind} {s t : Multiset ℕ}
    (hs : IsValidClassicalState s) (hstep : ClassicalStep kind s t) :
    IsValidClassicalState t := by
  cases kind with
  | merge =>
    rcases hstep with ⟨m, i, hi, rfl, rfl⟩
    intro x hx
    rw [mem_add_singleton] at hx
    rcases hx with hx | rfl
    · exact hs x (mem_add_pair.mpr (.inl hx))
    · omega
  | mergeOnes =>
    rcases hstep with ⟨m, rfl, rfl⟩
    intro x hx
    rw [mem_add_singleton] at hx
    rcases hx with hx | rfl
    · exact hs x (mem_add_pair.mpr (.inl hx))
    · omega
  | split =>
    rcases hstep with ⟨m, i, hi, rfl, rfl⟩
    intro x hx
    rw [mem_add_pair] at hx
    rcases hx with hx | rfl | rfl
    · exact hs x (mem_add_pair.mpr (.inl hx))
    · omega
    · omega
  | splitTwos =>
    rcases hstep with ⟨m, rfl, rfl⟩
    intro x hx
    rw [mem_add_pair] at hx
    rcases hx with hx | rfl | rfl
    · exact hs x (mem_add_pair.mpr (.inl hx))
    · omega
    · omega

/-- Every legal classical move preserves state validity. -/
theorem isValidClassicalState_of_classicalMove {s t : Multiset ℕ}
    (hs : IsValidClassicalState s) (hmove : ClassicalMove s t) :
    IsValidClassicalState t := by
  rcases hmove with ⟨kind, hstep⟩
  exact isValidClassicalState_of_classicalStep hs hstep

/-- Every legal classical play preserves state validity. -/
theorem isValidClassicalState_of_classicalPlay {s t : Multiset ℕ} {len : ℕ}
    (hs : IsValidClassicalState s) (hplay : ClassicalPlay s t len) :
    IsValidClassicalState t := by
  induction hplay with
  | refl => exact hs
  | step hmove _ ih => exact ih (isValidClassicalState_of_classicalMove hs hmove)

private lemma classicalSumFib_add_pair (m : Multiset ℕ) (a b : ℕ) :
    classicalSumFib (m + {a, b}) = classicalSumFib m + (paperFib a + paperFib b) := by
  simp only [classicalSumFib_def, Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton]

private lemma classicalSumFib_add_singleton (m : Multiset ℕ) (a : ℕ) :
    classicalSumFib (m + {a}) = classicalSumFib m + paperFib a := by
  simp [classicalSumFib_def]

/-- Every classical move step preserves `classicalSumFib`. -/
theorem classicalSumFib_eq_of_classicalStep {kind : ClassicalMoveKind} {s t : Multiset ℕ}
    (hstep : ClassicalStep kind s t) : classicalSumFib t = classicalSumFib s := by
  cases kind with
  | merge =>
    rcases hstep with ⟨m, i, hi, rfl, rfl⟩
    have hfib := paperFib_add_two hi
    rw [classicalSumFib_add_singleton, classicalSumFib_add_pair]
    omega
  | mergeOnes =>
    rcases hstep with ⟨m, rfl, rfl⟩
    rw [classicalSumFib_add_singleton, classicalSumFib_add_pair, paperFib_one, paperFib_two]
  | split =>
    rcases hstep with ⟨m, i, hi, rfl, rfl⟩
    have h1 := paperFib_add_one (i := i) (by omega)
    have h2 := paperFib_add_one (i := i - 1) (by omega)
    rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega] at h2
    rw [classicalSumFib_add_pair, classicalSumFib_add_pair]
    omega
  | splitTwos =>
    rcases hstep with ⟨m, rfl, rfl⟩
    rw [classicalSumFib_add_pair, classicalSumFib_add_pair, paperFib_one, paperFib_two,
      paperFib_three]

/-- Every legal classical move preserves `classicalSumFib`. -/
theorem classicalSumFib_eq_of_classicalMove {s t : Multiset ℕ} (hmove : ClassicalMove s t) :
    classicalSumFib t = classicalSumFib s := by
  rcases hmove with ⟨kind, hstep⟩
  exact classicalSumFib_eq_of_classicalStep hstep

/-- Every legal classical play preserves `classicalSumFib`. -/
theorem classicalSumFib_eq_of_classicalPlay {s t : Multiset ℕ} {len : ℕ}
    (hplay : ClassicalPlay s t len) : classicalSumFib t = classicalSumFib s := by
  induction hplay with
  | refl => rfl
  | step hmove _ ih => exact ih.trans (classicalSumFib_eq_of_classicalMove hmove)

/-! ### Sink characterization -/

private lemma coe_cons_cons_add (a b : ℕ) (m : Multiset ℕ) :
    (([a, b] ++ m.toList : List ℕ) : Multiset ℕ) = m + {a, b} := by
  rw [show [a, b] = [a] ++ [b] by rfl, Multiset.insert_eq_cons, ← Multiset.singleton_add]
  simp only [← Multiset.coe_add, Multiset.coe_singleton, Multiset.coe_toList, add_comm]

private lemma coe_append_pair_append (pre post : List ℕ) (a b : ℕ) :
    ((pre ++ [a, b] ++ post : List ℕ) : Multiset ℕ) =
      ((pre ++ post : List ℕ) : Multiset ℕ) + {a, b} := by
  rw [show [a, b] = [a] ++ [b] by rfl, Multiset.insert_eq_cons, ← Multiset.singleton_add]
  simp only [← Multiset.coe_add, Multiset.coe_singleton, add_right_comm]

private lemma coe_append_singleton_append (pre post : List ℕ) (a : ℕ) :
    ((pre ++ [a] ++ post : List ℕ) : Multiset ℕ) =
      ((pre ++ post : List ℕ) : Multiset ℕ) + {a} := by
  simp only [← Multiset.coe_add, Multiset.coe_singleton, add_right_comm]

private lemma gap_two_of_orderedZeckendorf_eq_add_pair {n a b : ℕ} {m : Multiset ℕ}
    (heq : (orderedZeckendorf n : Multiset ℕ) = m + {a, b}) :
    a + 2 ≤ b ∨ b + 2 ≤ a := by
  let R : ℕ → ℕ → Prop := fun x y ↦ x + 2 ≤ y ∨ y + 2 ≤ x
  let _ : IsTrans ℕ (fun x y ↦ x + 2 ≤ y) := ⟨fun _ _ _ h₁ h₂ ↦ by omega⟩
  have hpw : (orderedZeckendorf n).Pairwise (fun x y ↦ x + 2 ≤ y) :=
    List.isChain_iff_pairwise.mp (orderedZeckendorf_isChain n)
  have hpwR : (orderedZeckendorf n).Pairwise R :=
    hpw.imp_of_mem fun _ _ h ↦ Or.inl h
  have hperm : List.Perm ([a, b] ++ m.toList) (orderedZeckendorf n) := by
    rw [← Multiset.coe_eq_coe, coe_cons_cons_add, heq]
  have hsymm : ∀ {x y : ℕ}, R x y → R y x := fun h ↦ h.symm
  have hpwAB : ([a, b] ++ m.toList).Pairwise R :=
    (List.Perm.pairwise_iff @hsymm hperm).mpr hpwR
  have hcons := List.pairwise_cons.mp hpwAB
  exact hcons.1 b (by simp)

private lemma split_list_at_pair {s : List ℕ} {p : ℕ} (hp : p + 1 < s.length) :
    ∃ pre post a b, s[p] = a ∧ s[p + 1] = b ∧ s = pre ++ [a, b] ++ post := by
  refine ⟨s.take p, s.drop (p + 2), s[p], s[p + 1], rfl, rfl, ?_⟩
  have h1 : s.take (p + 2) = s.take p ++ [s[p], s[p + 1]] := by
    rw [show p + 2 = (p + 1) + 1 by rfl,
      List.take_succ_eq_append_getElem (by omega : p + 1 < s.length),
      List.take_succ_eq_append_getElem (by omega : p < s.length), List.append_assoc]
    rfl
  rw [List.append_assoc, ← List.append_assoc (s.take p) [s[p], s[p + 1]], ← h1,
    List.take_append_drop]

/-- A valid classical state `m` is a sink in `classicalGameDigraph` if and only if `m` equals
`(orderedZeckendorf (classicalSumFib m) : Multiset ℕ)`. -/
theorem classicalGameDigraph_isSink_iff {m : Multiset ℕ} (hm : IsValidClassicalState m) :
    classicalGameDigraph.IsSink m ↔
      m = (orderedZeckendorf (classicalSumFib m) : Multiset ℕ) := by
  constructor
  · intro hsink
    rw [Digraph.isSink_iff] at hsink
    let s : List ℕ := m.sort (· ≤ ·)
    have hs_coe : (s : Multiset ℕ) = m := Multiset.sort_eq m (· ≤ ·)
    have hs_val : IsValidState s := (isValidClassicalState_coe s).mp (hs_coe ▸ hm)
    have hs_sorted : s.Pairwise (· ≤ ·) := Multiset.pairwise_sort m (· ≤ ·)
    have hs_chain : s.IsChain (fun a b ↦ a + 2 ≤ b) := by
      rw [List.isChain_iff_getElem]
      intro p hp
      obtain ⟨pre, post, a, b, ha_eq, hb_eq, hs_eq⟩ := split_list_at_pair hp
      have ha_le_b : a ≤ b := by
        have hpw_get := List.pairwise_iff_getElem.mp hs_sorted p (p + 1)
          (by omega) (by omega) (by omega)
        simpa [ha_eq, hb_eq] using hpw_get
      have ha1 : 1 ≤ a := hs_val a (ha_eq ▸ List.getElem_mem _)
      let m' : Multiset ℕ := ((pre ++ post : List ℕ) : Multiset ℕ)
      have hm_eq : m = m' + {a, b} := by
        rw [← hs_coe, hs_eq, coe_append_pair_append]
      have hne : a ≠ b := by
        rintro rfl
        rcases Nat.lt_trichotomy a 2 with hlt2 | rfl | hgt2
        · have ha1' : a = 1 := by omega
          subst ha1'
          exact hsink (m' + {2}) ⟨.mergeOnes, m', hm_eq, rfl⟩
        · exact hsink (m' + {1, 3}) ⟨.splitTwos, m', hm_eq, rfl⟩
        · exact hsink (m' + {a - 2, a + 1}) ⟨.split, m', a, hgt2, hm_eq, rfl⟩
      have hne_succ : b ≠ a + 1 := by
        rintro rfl
        exact hsink (m' + {a + 2}) ⟨.merge, m', a, ha1, hm_eq, rfl⟩
      omega
    have hs_eq_zeck : s = orderedZeckendorf (sumFib s) :=
      eq_orderedZeckendorf_of_isChain hs_val hs_chain rfl
    have hsum : sumFib s = classicalSumFib m := by
      rw [← classicalSumFib_coe s, hs_coe]
    symm
    rw [← hsum, ← hs_eq_zeck, hs_coe]
  · rintro heq t ⟨kind, hstep⟩
    have heq' : (orderedZeckendorf (classicalSumFib m) : Multiset ℕ) = m := heq.symm
    cases kind with
    | merge =>
      rcases hstep with ⟨m', i, -, rfl, -⟩
      have hgap := gap_two_of_orderedZeckendorf_eq_add_pair heq'
      omega
    | mergeOnes =>
      rcases hstep with ⟨m', rfl, -⟩
      have hgap := gap_two_of_orderedZeckendorf_eq_add_pair heq'
      omega
    | split =>
      rcases hstep with ⟨m', i, -, rfl, -⟩
      have hgap := gap_two_of_orderedZeckendorf_eq_add_pair heq'
      omega
    | splitTwos =>
      rcases hstep with ⟨m', rfl, -⟩
      have hgap := gap_two_of_orderedZeckendorf_eq_add_pair heq'
      omega

/-! ### Cardinality monovariant, lower bound, and shortest game equivalence -/

private lemma card_add_pair (m : Multiset ℕ) (a b : ℕ) :
    (m + {a, b}).card = m.card + 2 := by
  simp [Multiset.insert_eq_cons]

private lemma card_add_singleton (m : Multiset ℕ) (a : ℕ) :
    (m + {a}).card = m.card + 1 := by
  simp

/-- A single legal classical move decreases multiset cardinality by at most `1`. -/
theorem card_le_add_of_classicalMove {s t : Multiset ℕ} (hmove : ClassicalMove s t) :
    s.card ≤ t.card + 1 := by
  rcases hmove with ⟨kind, hstep⟩
  cases kind with
  | merge =>
    rcases hstep with ⟨m, i, -, rfl, rfl⟩
    rw [card_add_pair, card_add_singleton]
  | mergeOnes =>
    rcases hstep with ⟨m, rfl, rfl⟩
    rw [card_add_pair, card_add_singleton]
  | split =>
    rcases hstep with ⟨m, i, -, rfl, rfl⟩
    rw [card_add_pair, card_add_pair]
    omega
  | splitTwos =>
    rcases hstep with ⟨m, rfl, rfl⟩
    rw [card_add_pair, card_add_pair]
    omega

/-- Along any legal classical play `ClassicalPlay s t len`, cardinality decreases by at most `len`.
-/
theorem card_le_add_of_classicalPlay {s t : Multiset ℕ} {len : ℕ}
    (hplay : ClassicalPlay s t len) : s.card ≤ t.card + len := by
  induction hplay with
  | refl => omega
  | step hmove _ ih =>
    have hstep := card_le_add_of_classicalMove hmove
    omega

/-- Every terminating classical play from `classicalInitialState n` takes at least
`n - zeckendorfCount n` moves. -/
theorem sub_zeckendorfCount_le_of_classicalPlay {n : ℕ} {t : Multiset ℕ} {len : ℕ}
    (hplay : ClassicalPlay (classicalInitialState n) t len)
    (hsink : classicalGameDigraph.IsSink t) :
    n - zeckendorfCount n ≤ len := by
  have hval : IsValidClassicalState t :=
    isValidClassicalState_of_classicalPlay (isValidClassicalState_classicalInitialState n) hplay
  have hsum : classicalSumFib t = n := by
    rw [classicalSumFib_eq_of_classicalPlay hplay, classicalSumFib_classicalInitialState]
  have ht : t = (orderedZeckendorf n : Multiset ℕ) := by
    rw [(classicalGameDigraph_isSink_iff hval).mp hsink, hsum]
  have hcard : (classicalInitialState n).card ≤ t.card + len :=
    card_le_add_of_classicalPlay hplay
  rw [card_classicalInitialState, ht, Multiset.coe_card, length_orderedZeckendorf] at hcard
  omega

/-- Every merge-only move in the ordered game projects to a legal move in the classical game. -/
theorem isMergeOnlyMove_to_classicalMove {s t : List ℕ} (h : IsMergeOnlyMove s t) :
    ClassicalMove (s : Multiset ℕ) (t : Multiset ℕ) := by
  rw [isMergeOnlyMove_def] at h
  rcases h with ⟨p, ⟨pre, post, i, hi, -, rfl, rfl⟩ | ⟨pre, post, -, rfl, rfl⟩⟩
  · exact ⟨.merge, ((pre ++ post : List ℕ) : Multiset ℕ), i, hi,
      coe_append_pair_append pre post i (i + 1), coe_append_singleton_append pre post (i + 2)⟩
  · exact ⟨.mergeOnes, ((pre ++ post : List ℕ) : Multiset ℕ),
      coe_append_pair_append pre post 1 1, coe_append_singleton_append pre post 2⟩

/-- Every merge-only play in the ordered game projects to a classical play of the same length. -/
theorem mergeOnlyPlay_to_classicalPlay {s t : List ℕ} {len : ℕ} (h : MergeOnlyPlay s t len) :
    ClassicalPlay (s : Multiset ℕ) (t : Multiset ℕ) len := by
  induction h with
  | refl s => exact ClassicalPlay.refl (s : Multiset ℕ)
  | step hmove _ ih => exact ClassicalPlay.step (isMergeOnlyMove_to_classicalMove hmove) ih

/-- Minimum game length equivalence (`finilized.tex`, line 502): the minimum game length
`classicalMinGameLength n` of the classical Zeckendorf game equals `n - zeckendorfCount n`,
coincides with the ordered minimum game length `minGameLength n`, and is attained by a play from
`classicalInitialState n` to `(orderedZeckendorf n : Multiset ℕ)`. -/
theorem classical_shortest_game_length (n : ℕ) :
    classicalMinGameLength n = n - zeckendorfCount n ∧
    classicalMinGameLength n = minGameLength n ∧
    ClassicalPlay (classicalInitialState n) (orderedZeckendorf n : Multiset ℕ)
      (n - zeckendorfCount n) := by
  obtain ⟨hmin_ord, _, hmop⟩ := shortest_game_length n
  have hplay :
      ClassicalPlay (classicalInitialState n) (orderedZeckendorf n : Multiset ℕ)
        (n - zeckendorfCount n) := by
    simpa [coe_initialState] using mergeOnlyPlay_to_classicalPlay hmop
  have hval : IsValidClassicalState (orderedZeckendorf n : Multiset ℕ) :=
    (isValidClassicalState_coe _).mpr (isValidState_orderedZeckendorf n)
  have hsink : classicalGameDigraph.IsSink (orderedZeckendorf n : Multiset ℕ) := by
    rw [classicalGameDigraph_isSink_iff hval, classicalSumFib_coe, sumFib_orderedZeckendorf]
  have hmin_cl : classicalMinGameLength n = n - zeckendorfCount n := by
    apply le_antisymm
    · rw [classicalMinGameLength_def]
      exact Nat.sInf_le ⟨(orderedZeckendorf n : Multiset ℕ), hsink, hplay⟩
    · rw [classicalMinGameLength_def]
      refine le_csInf
        ⟨n - zeckendorfCount n, (orderedZeckendorf n : Multiset ℕ), hsink, hplay⟩ ?_
      rintro len ⟨t, ht_sink, ht_play⟩
      exact sub_zeckendorfCount_le_of_classicalPlay ht_play ht_sink
  exact ⟨hmin_cl, hmin_cl.trans hmin_ord.symm, hplay⟩

/-! ### Non-vacuity witnesses for all four classical move rules -/

/-- Concrete non-vacuity witness showing that all four `ClassicalMoveKind` rules fire on valid
multiset states: `{1, 2} → {3}`, `{1, 1} → {2}`, `{3, 3} → {1, 4}`, and `{2, 2} → {1, 3}`. -/
theorem classicalStep_witnesses :
    (IsValidClassicalState ({1, 2} : Multiset ℕ) ∧
      ClassicalStep .merge ({1, 2} : Multiset ℕ) ({3} : Multiset ℕ)) ∧
    (IsValidClassicalState ({1, 1} : Multiset ℕ) ∧
      ClassicalStep .mergeOnes ({1, 1} : Multiset ℕ) ({2} : Multiset ℕ)) ∧
    (IsValidClassicalState ({3, 3} : Multiset ℕ) ∧
      ClassicalStep .split ({3, 3} : Multiset ℕ) ({1, 4} : Multiset ℕ)) ∧
    (IsValidClassicalState ({2, 2} : Multiset ℕ) ∧
      ClassicalStep .splitTwos ({2, 2} : Multiset ℕ) ({1, 3} : Multiset ℕ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x hx
    simp [Multiset.insert_eq_cons] at hx
    omega
  · exact ⟨0, 1, le_rfl, (zero_add _).symm, (zero_add _).symm⟩
  · intro x hx
    simp [Multiset.insert_eq_cons] at hx
    omega
  · exact ⟨0, (zero_add _).symm, (zero_add _).symm⟩
  · intro x hx
    simp [Multiset.insert_eq_cons] at hx
    omega
  · exact ⟨0, 3, by omega, (zero_add _).symm, (zero_add _).symm⟩
  · intro x hx
    simp [Multiset.insert_eq_cons] at hx
    omega
  · exact ⟨0, (zero_add _).symm, (zero_add _).symm⟩

end Papers.arxiv_2508_20222
