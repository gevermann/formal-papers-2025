module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen
   Wen, "LMask: Learn to Solve Constrained Routing Problems with Lazy Masking",
   arXiv:2505.17938, https://arxiv.org/abs/2505.17938. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17938.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# LazyMask Decoding Algorithm and Feasibility Guarantees

Formalization of the LazyMask decoding algorithm and its theoretical validity guarantees from
Li, Zou, Wu, and Wen, *LMask: Learn to Solve Constrained Routing Problems with Lazy Masking*
(`arXiv:2505.17938`):

- Reachable prefixes and overestimation initializers: `InitReachable`, `IsValidOverestimator`.
- Unbounded-budget LazyMask (`R = +∞`): decoding stack `stackPrefix`, strict base-`(n + 3)`
  potential `stackPotential` (`stackPotential_push`, `stackPotential_backtrack`), invariant
  `ValidStack`, and exact `PMF` semantics `lazyMaskRun` / `lazyMaskPMF`.
- Validity of LazyMask: `lazyMaskPMF_feasible_of_mem_support`, `autoRegDist_le_lazyMaskPMF`,
  `lazyMaskPMF_pos_of_feasible`, `support_lazyMaskPMF`, and `proposition_lazyMask_validity`.
- Finite-budget LazyMask (`R < +∞`): `lazyMaskBoundedRun` / `lazyMaskBoundedPMF` and permutation
  validity (`lazyMaskBoundedPMF_bijective_of_mem_support`) for `T = n + 1`.

## Main declarations

- `Papers.arxiv_2505_17938.InitReachable`, `IsValidOverestimator`
- `Papers.arxiv_2505_17938.stackPrefix`, `stackPotential`, `ValidStack`
- `Papers.arxiv_2505_17938.lazyMaskRun`, `lazyMaskPMF`
- `Papers.arxiv_2505_17938.lazyMaskPMF_feasible_of_mem_support`, `lazyMaskPMF_pos_of_feasible`
- `Papers.arxiv_2505_17938.proposition_lazyMask_validity`
- `Papers.arxiv_2505_17938.lazyMaskBoundedPMF`, `lazyMaskBoundedPMF_bijective_of_mem_support`

## Source correspondence

- `camera_ready.tex`: Section 3.2 (`alg:lazy`), Section 3.4,
  Section 4.1 (`thm:feasi`), and Appendix D.1.
-/

public section

open Finset

namespace Papers.arxiv_2505_17938

section Overestimator
variable {n T J K : ℕ}

/-- Prefix reachability under an overestimation initializer `initMask`: starts from the depot
singleton `[0]` and extends by elements of `initMask pref`. -/
inductive InitReachable (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))) :
    List (Fin (n + 1)) → Prop where
  | base : InitReachable initMask [0]
  | step {pref : List (Fin (n + 1))} {v : Fin (n + 1)} :
      InitReachable initMask pref → v ∈ initMask pref → InitReachable initMask (pref ++ [v])

section InitReachableProps
variable {initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))}

/-- Every reachable prefix has length at least `1`. -/
lemma InitReachable.length_pos {pref : List (Fin (n + 1))}
    (h : InitReachable initMask pref) : 1 ≤ pref.length := by induction h <;> simp

/-- Every reachable prefix starts at the depot `0`. -/
lemma InitReachable.head_eq_zero {pref : List (Fin (n + 1))}
    (h : InitReachable initMask pref) (hi : 0 < pref.length) : pref[0]'hi = 0 := by
  induction h with
  | base => rfl
  | step hprev _ ih =>
    have hpos : 0 < _ := Nat.lt_of_lt_of_le Nat.zero_lt_one hprev.length_pos
    rw [List.getElem_append_left hpos]; exact ih hpos

/-- Any reachable singleton prefix must be the depot `[0]`. -/
lemma InitReachable.eq_zero_of_singleton {u : Fin (n + 1)}
    (h : InitReachable initMask [u]) : u = 0 := by simpa using h.head_eq_zero (by simp)
end InitReachableProps

section OverestimatorDefs
variable (P : RoutingProblem n T J K) (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))

/-- An overestimation initializer `initMask` for a routing problem `P` contains `P.potentialSet` at
every intermediate depth `1 ≤ pref.length < T` and coincides with `P.potentialSet` on reachable
prefixes at the final decision depth `pref.length + 1 = T`. -/
def IsValidOverestimator : Prop :=
  (∀ pref, 1 ≤ pref.length → pref.length < T → P.potentialSet pref ⊆ initMask pref) ∧
  (∀ pref, InitReachable initMask pref → pref.length + 1 = T → initMask pref ⊆ P.potentialSet pref)

lemma isValidOverestimator_def : IsValidOverestimator P initMask =
    ((∀ pref, 1 ≤ pref.length → pref.length < T → P.potentialSet pref ⊆ initMask pref) ∧
      (∀ pref, InitReachable initMask pref → pref.length + 1 = T →
        initMask pref ⊆ P.potentialSet pref)) := by rfl

@[simp] lemma isValidOverestimator_iff : IsValidOverestimator P initMask ↔
    (∀ pref, 1 ≤ pref.length → pref.length < T → P.potentialSet pref ⊆ initMask pref) ∧
    (∀ pref, InitReachable initMask pref → pref.length + 1 = T →
      initMask pref ⊆ P.potentialSet pref) := by rfl
end OverestimatorDefs

section ValidOverestimatorProps
variable {P : RoutingProblem n T J K} {initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))}

/-- A valid overestimation initializer contains the exact potential set at depth `< T`. -/
lemma IsValidOverestimator.potentialSet_subset (hV : IsValidOverestimator P initMask)
    {pref : List (Fin (n + 1))} (h1 : 1 ≤ pref.length) (hlt : pref.length < T) :
    P.potentialSet pref ⊆ initMask pref := hV.1 _ h1 hlt

/-- On any reachable prefix at the final decision step, a valid overestimation initializer is
contained in the exact potential set. -/
lemma IsValidOverestimator.subset_potentialSet_last (hV : IsValidOverestimator P initMask)
    {pref : List (Fin (n + 1))} (hR : InitReachable initMask pref) (hlen : pref.length + 1 = T) :
    initMask pref ⊆ P.potentialSet pref := hV.2 _ hR hlen

/-- On any reachable prefix at the final decision step, a valid overestimation initializer equals
the exact potential set. -/
theorem IsValidOverestimator.eq_potentialSet_last (hV : IsValidOverestimator P initMask)
    {pref : List (Fin (n + 1))} (hR : InitReachable initMask pref) (hlen : pref.length + 1 = T) :
    initMask pref = P.potentialSet pref :=
  Finset.Subset.antisymm (hV.subset_potentialSet_last hR hlen)
    (hV.potentialSet_subset hR.length_pos (by omega))
end ValidOverestimatorProps

/-- The exact potential set itself is a valid overestimation initializer. -/
theorem isValidOverestimator_potentialSet (P : RoutingProblem n T J K) :
    IsValidOverestimator P P.potentialSet :=
  ⟨fun _ _ _ ↦ Finset.Subset.rfl, fun _ _ _ ↦ Finset.Subset.rfl⟩
end Overestimator

section StackPotential
variable {n : ℕ}

/-- The partial route `π_{1:t}` encoded by a decoding stack `st`, ordered from depot to head. -/
def stackPrefix (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) : List (Fin (n + 1)) :=
  (st.map Prod.fst).reverse

lemma stackPrefix_def (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) :
    stackPrefix st = (st.map Prod.fst).reverse := by rfl
@[simp] lemma stackPrefix_nil :
    stackPrefix ([] : List (Fin (n + 1) × Finset (Fin (n + 1)))) = [] := by rfl
@[simp] lemma stackPrefix_cons (x : Fin (n + 1) × Finset (Fin (n + 1)))
    (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) :
    stackPrefix (x :: st) = stackPrefix st ++ [x.1] := by simp [stackPrefix]
@[simp] lemma length_stackPrefix (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) :
    (stackPrefix st).length = st.length := by simp [stackPrefix]

/-- Digit weight at depth index `s : Fin (T - 1)` for a decoding stack: the active mask cardinality
when `s` lies in the stack, and `n + 2` for unexpanded depths. -/
def stackWeight (T : ℕ) (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) (s : Fin (T - 1)) : ℕ :=
  let masks := (st.map Prod.snd).reverse
  if h : s.1 < masks.length then (masks[s.1]).card else n + 2

lemma stackWeight_def (T : ℕ) (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) (s : Fin (T - 1)) :
    stackWeight T st s =
      let masks := (st.map Prod.snd).reverse
      if h : s.1 < masks.length then (masks[s.1]).card else n + 2 := by rfl

/-- Base-`(n + 3)` natural-number potential of a LazyMask decoding stack, strictly decreasing under
both forward pushes and backtracking refinements. -/
def stackPotential (T : ℕ) (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) : ℕ :=
  ∑ s : Fin (T - 1), stackWeight T st s * (n + 3) ^ (T - 2 - s.1)

lemma stackPotential_def (T : ℕ) (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) :
    stackPotential T st = ∑ s : Fin (T - 1), stackWeight T st s * (n + 3) ^ (T - 2 - s.1) := by rfl

section WeightLemmas
variable {T : ℕ} {v u : Fin (n + 1)} {A Sprev : Finset (Fin (n + 1))}
  {st rest : List (Fin (n + 1) × Finset (Fin (n + 1)))} {s : Fin (T - 1)}

private lemma stackWeight_cons :
    stackWeight T ((v, A) :: st) s =
      if s.1 < st.length then stackWeight T st s
      else if s.1 = st.length then A.card else n + 2 := by
  simp only [stackWeight, List.map_cons, List.reverse_cons, List.length_append,
    List.length_reverse, List.length_map, List.length_singleton]
  by_cases hlt : s.1 < st.length
  · have h1 : s.1 < st.length + 1 := Nat.lt_succ_of_lt hlt
    simp only [hlt, h1, ↓reduceIte, ↓reduceDIte]; rw [List.getElem_append_left (by simpa using hlt)]
  · by_cases heq : s.1 = st.length
    · simp only [heq, lt_irrefl, lt_add_one, ↓reduceIte, ↓reduceDIte]
      rw [List.getElem_append_right (by simp)]; simp
    · have hnot : ¬ s.1 < st.length + 1 := by omega
      simp only [hlt, heq, hnot, ↓reduceIte, ↓reduceDIte]

private lemma stackWeight_of_ge (hs : st.length ≤ s.1) : stackWeight T st s = n + 2 := by
  have hnot : ¬ s.1 < st.length := by omega
  simp only [stackWeight, List.length_reverse, List.length_map, hnot, ↓reduceDIte]

/-- Forward push strictly decreases `stackPotential` whenever `st.length < T - 1`. -/
theorem stackPotential_push (hlt : st.length < T - 1) :
    stackPotential T ((v, A) :: st) < stackPotential T st := by
  have hcard : A.card ≤ n + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ A
  rw [stackPotential_def, stackPotential_def]
  refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨⟨st.length, hlt⟩, Finset.mem_univ _, ?_⟩
  · apply Nat.mul_le_mul_right; rw [stackWeight_cons]
    split_ifs with h1 h2
    · exact le_rfl
    · rw [stackWeight_of_ge (le_of_eq h2.symm)]; omega
    · rw [stackWeight_of_ge (by omega)]
  · rw [stackWeight_cons, stackWeight_of_ge le_rfl]; simp only [lt_irrefl, ↓reduceIte]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))

/-- Backtracking from an empty top mask strictly decreases `stackPotential`. -/
theorem stackPotential_backtrack (hA : A = ∅) (hv : v ∈ Sprev)
    (hlen : ((v, A) :: (u, Sprev) :: rest).length ≤ T - 1) :
    stackPotential T ((u, Sprev.erase v) :: rest) <
      stackPotential T ((v, A) :: (u, Sprev) :: rest) := by
  have hk2 : rest.length + 2 ≤ T - 1 := hlen
  let s₁ : Fin (T - 1) := ⟨rest.length, by omega⟩
  let s₂ : Fin (T - 1) := ⟨rest.length + 1, by omega⟩
  have hs21 : s₂ ≠ s₁ := fun h ↦ by have := congrArg Fin.val h; simp [s₁, s₂] at this
  have hsplit (f : Fin (T - 1) → ℕ) :
      ∑ s : Fin (T - 1), f s = f s₁ + f s₂ + ∑ s ∈ (Finset.univ.erase s₁).erase s₂, f s := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ s₁),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hs21, Finset.mem_univ s₂⟩)]; ring
  rw [stackPotential_def, stackPotential_def, hsplit, hsplit]
  have hrest_eq : ∑ s ∈ (Finset.univ.erase s₁).erase s₂,
      stackWeight T ((u, Sprev.erase v) :: rest) s * (n + 3) ^ (T - 2 - s.1) =
    ∑ s ∈ (Finset.univ.erase s₁).erase s₂,
      stackWeight T ((v, A) :: (u, Sprev) :: rest) s * (n + 3) ^ (T - 2 - s.1) := by
    refine Finset.sum_congr rfl fun s hs ↦ congrArg (· * _) ?_
    have hne1 : s.1 ≠ rest.length := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1 (Fin.ext h)
    have hne2 : s.1 ≠ rest.length + 1 := fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
    rw [stackWeight_cons, stackWeight_cons, stackWeight_cons]
    simp only [List.length_cons]; split_ifs <;> first | rfl | omega
  rw [hrest_eq, stackWeight_cons (s := s₁), stackWeight_cons (s := s₂),
    stackWeight_cons (s := s₁), stackWeight_cons (s := s₁), stackWeight_cons (s := s₂)]
  simp only [List.length_cons, s₁, s₂, lt_irrefl, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one,
    Nat.add_eq_left, one_ne_zero, not_lt_of_gt (Nat.lt_succ_self rest.length), hA,
    Finset.card_empty]
  rw [← Finset.card_erase_add_one hv, show T - 2 - rest.length = (T - 2 - (rest.length + 1)) + 1
    by omega, pow_succ', zero_mul, add_zero]
  set p := (n + 3) ^ (T - 2 - (rest.length + 1))
  have hpow : 0 < p := Nat.pow_pos (by omega)
  have : ((Sprev.erase v).card + 1) * ((n + 3) * p) =
      (Sprev.erase v).card * ((n + 3) * p) + (n + 2) * p + p := by ring
  omega
end WeightLemmas
end StackPotential

section ValidStackSection
variable {n T J K : ℕ}

section ValidStackDefs
variable (P : RoutingProblem n T J K) (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))

/-- Entry-wise invariant on a LazyMask decoding stack: every prefix is reachable under `initMask`,
every active mask sandwiches `P.potentialSet` inside `initMask`, and each pushed node belongs to
the preceding level's active mask. -/
def ValidStackEntries : List (Fin (n + 1) × Finset (Fin (n + 1))) → Prop
  | [] => True
  | (u, A) :: rest =>
      InitReachable initMask (stackPrefix ((u, A) :: rest)) ∧
      A ⊆ initMask (stackPrefix ((u, A) :: rest)) ∧
      P.potentialSet (stackPrefix ((u, A) :: rest)) ⊆ A ∧
      (∀ u' A' tail, rest = (u', A') :: tail → u ∈ A') ∧ ValidStackEntries rest

@[simp] lemma validStackEntries_nil : ValidStackEntries P initMask [] ↔ True := by rfl
@[simp] lemma validStackEntries_cons (u : Fin (n + 1)) (A : Finset (Fin (n + 1)))
    (rest : List (Fin (n + 1) × Finset (Fin (n + 1)))) :
    ValidStackEntries P initMask ((u, A) :: rest) ↔
      InitReachable initMask (stackPrefix ((u, A) :: rest)) ∧
      A ⊆ initMask (stackPrefix ((u, A) :: rest)) ∧
      P.potentialSet (stackPrefix ((u, A) :: rest)) ⊆ A ∧
      (∀ u' A' tail, rest = (u', A') :: tail → u ∈ A') ∧ ValidStackEntries P initMask rest := by rfl

/-- Validity invariant for a LazyMask decoding stack during unbounded-budget decoding. -/
def ValidStack (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) : Prop :=
  st ≠ [] ∧ st.length < T ∧ ValidStackEntries P initMask st

lemma validStack_def (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) :
    ValidStack P initMask st = (st ≠ [] ∧ st.length < T ∧ ValidStackEntries P initMask st) := by rfl
@[simp] lemma validStack_iff (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) :
    ValidStack P initMask st ↔ st ≠ [] ∧ st.length < T ∧ ValidStackEntries P initMask st := by rfl
end ValidStackDefs

section ValidStackProps
variable {P : RoutingProblem n T J K} {initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))}
  {u v u' : Fin (n + 1)} {A Sprev : Finset (Fin (n + 1))}
  {st rest tail : List (Fin (n + 1) × Finset (Fin (n + 1)))}

lemma ValidStack.ne_nil (h : ValidStack P initMask st) : st ≠ [] := h.1
lemma ValidStack.length_lt (h : ValidStack P initMask st) : st.length < T := h.2.1
lemma ValidStack.head_reachable (h : ValidStack P initMask ((u, A) :: rest)) :
    InitReachable initMask (stackPrefix ((u, A) :: rest)) := h.2.2.1
lemma ValidStack.head_subset_init (h : ValidStack P initMask ((u, A) :: rest)) :
    A ⊆ initMask (stackPrefix ((u, A) :: rest)) := h.2.2.2.1
lemma ValidStack.potentialSet_subset_head (h : ValidStack P initMask ((u, A) :: rest)) :
    P.potentialSet (stackPrefix ((u, A) :: rest)) ⊆ A := h.2.2.2.2.1
lemma ValidStack.mem_prev_mask (h : ValidStack P initMask ((u, A) :: (u', Sprev) :: tail)) :
    u ∈ Sprev := h.2.2.2.2.2.1 u' Sprev tail rfl

/-- The initial singleton stack `[(0, initMask [0])]` satisfies `ValidStack`. -/
lemma ValidStack.init (hT : 1 < T) (hV : IsValidOverestimator P initMask) :
    ValidStack P initMask [(0, initMask [0])] := by
  refine ⟨List.cons_ne_nil _ _, by simpa using hT, by simpa using InitReachable.base,
    Finset.Subset.rfl, ?_, by simp, trivial⟩
  simpa using hV.potentialSet_subset (pref := [0]) (by simp) (by simpa using hT)

/-- Pushing a sampled node `v` from the top active mask preserves `ValidStack`. -/
lemma ValidStack.push (hV : IsValidOverestimator P initMask)
    (hSt : ValidStack P initMask ((u, A) :: rest)) (hv : v ∈ A)
    (hlt : ((u, A) :: rest).length + 1 < T) :
    ValidStack P initMask
      ((v, initMask (stackPrefix ((u, A) :: rest) ++ [v])) :: (u, A) :: rest) := by
  obtain ⟨_, _, hR, hSubInit, hPotSub, hMemPrev, hTail⟩ := hSt
  refine ⟨List.cons_ne_nil _ _, by simpa using hlt, ?_⟩
  rw [validStackEntries_cons, stackPrefix_cons]
  exact ⟨InitReachable.step hR (hSubInit hv), Finset.Subset.rfl,
    hV.potentialSet_subset (by simp) (by simpa using hlt), fun _ _ _ h ↦ by cases h; exact hv,
    hR, hSubInit, hPotSub, hMemPrev, hTail⟩

/-- Backtracking from an empty top mask preserves `ValidStack`. -/
lemma ValidStack.backtrack (hSt : ValidStack P initMask ((v, A) :: (u, Sprev) :: tail))
    (hA : A = ∅) : ValidStack P initMask ((u, Sprev.erase v) :: tail) := by
  obtain ⟨_, hlen, _, _, hPotTop, _, hR, hSubInit, hPotPrev, hMemTail, hTail⟩ := hSt
  refine ⟨List.cons_ne_nil _ _, by simp only [List.length_cons] at hlen ⊢; omega, ?_⟩
  simp only [validStackEntries_cons, stackPrefix_cons] at hPotTop hR hSubInit hPotPrev ⊢
  refine ⟨hR, (Finset.erase_subset v Sprev).trans hSubInit, ?_, hMemTail, hTail⟩
  intro w hw; refine Finset.mem_erase.mpr ⟨fun hwv ↦ ?_, hPotPrev hw⟩; subst hwv
  have hlt : (stackPrefix tail ++ [u]).length + 1 < T := by
    simp only [List.length_append, length_stackPrefix, List.length_singleton]
    simp only [List.length_cons] at hlen; omega
  obtain ⟨x, hx⟩ := (P.mem_potentialSet_iff_nonempty_append hlt w).mp hw
  exact Finset.notMem_empty x (hA ▸ hPotTop hx)

/-- When a feasible route starts at the depot, the active mask of a singleton valid stack is
nonempty. -/
lemma ValidStack.singleton_mask_nonempty (hT : 1 < T)
    (hFeas0 : ∃ π ∈ P.feasibleSet, π ⟨0, Nat.zero_lt_of_lt hT⟩ = 0)
    (hSt : ValidStack P initMask [(u, A)]) : A.Nonempty := by
  have hR := hSt.head_reachable; have hPotSub := hSt.potentialSet_subset_head
  simp only [stackPrefix_cons, stackPrefix_nil, List.nil_append] at hR hPotSub
  have hu := hR.eq_zero_of_singleton; subst hu
  exact ((P.potentialSet_depot_nonempty_iff hT).mpr hFeas0).mono hPotSub
end ValidStackProps
end ValidStackSection

section UnboundedLazyMask
variable {n T J K : ℕ}

section Run
variable (P : RoutingProblem n T J K) (hT : 1 < T)
  (hFeas0 : ∃ π ∈ P.feasibleSet, π ⟨0, Nat.zero_lt_of_lt hT⟩ = 0)
  (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))
  (hValidInit : IsValidOverestimator P initMask)
  (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ)

/-- Exact `PMF` semantics of LazyMask decoding with unbounded backtracking budget (`R = +∞`)
starting from a valid stack `st`. -/
noncomputable def lazyMaskRun (st : List (Fin (n + 1) × Finset (Fin (n + 1))))
    (hSt : ValidStack P initMask st) : PMF (Fin T → Fin (n + 1)) :=
  match st, hSt with
  | [], hSt => absurd rfl hSt.ne_nil
  | (u, A) :: rest, hSt =>
    if hA : A.Nonempty then
      (maskedSoftmaxPMF hA (logits (stackPrefix ((u, A) :: rest)))).bind fun v ↦
        if hv : v ∈ A then
          if hlast : ((u, A) :: rest).length + 1 = T then
            PMF.pure fun i : Fin T ↦ (stackPrefix ((u, A) :: rest) ++ [v])[i.1]'(by
              simp only [List.length_append, length_stackPrefix, List.length_singleton]
              have := i.2; omega)
          else lazyMaskRun ((v, initMask (stackPrefix ((u, A) :: rest) ++ [v])) :: (u, A) :: rest)
              (ValidStack.push hValidInit hSt hv (by have := hSt.length_lt; omega))
        else PMF.pure fun _ ↦ 0
    else
      match rest, hSt with
      | [], hSt => absurd (ValidStack.singleton_mask_nonempty hT hFeas0 hSt) hA
      | (u', Sprev) :: tail, hSt => lazyMaskRun ((u', Sprev.erase u) :: tail)
          (ValidStack.backtrack hSt (Finset.not_nonempty_iff_eq_empty.mp hA))
termination_by stackPotential T st
decreasing_by
  · exact stackPotential_push (by have := hSt.length_lt; omega)
  · exact stackPotential_backtrack (Finset.not_nonempty_iff_eq_empty.mp hA)
      hSt.mem_prev_mask (by have := hSt.length_lt; omega)

/-- One-step expansion of `lazyMaskRun` when the top active mask is nonempty. -/
lemma lazyMaskRun_of_nonempty {u : Fin (n + 1)} {A : Finset (Fin (n + 1))}
    {rest : List (Fin (n + 1) × Finset (Fin (n + 1)))}
    (hSt : ValidStack P initMask ((u, A) :: rest)) (hA : A.Nonempty) :
    lazyMaskRun P hT hFeas0 initMask hValidInit logits ((u, A) :: rest) hSt =
      (maskedSoftmaxPMF hA (logits (stackPrefix ((u, A) :: rest)))).bind fun v ↦
        if hv : v ∈ A then
          if hlast : ((u, A) :: rest).length + 1 = T then
            PMF.pure fun i : Fin T ↦ (stackPrefix ((u, A) :: rest) ++ [v])[i.1]'(by
              simp only [List.length_append, length_stackPrefix, List.length_singleton]
              have := i.2; omega)
          else lazyMaskRun P hT hFeas0 initMask hValidInit logits
              ((v, initMask (stackPrefix ((u, A) :: rest) ++ [v])) :: (u, A) :: rest)
              (ValidStack.push hValidInit hSt hv (by have := hSt.length_lt; omega))
        else PMF.pure fun _ ↦ 0 := by rw [lazyMaskRun]; simp [hA]

/-- One-step backtracking expansion of `lazyMaskRun` when the top active mask is empty. -/
lemma lazyMaskRun_of_empty {u u' : Fin (n + 1)} {A Sprev : Finset (Fin (n + 1))}
    {tail : List (Fin (n + 1) × Finset (Fin (n + 1)))}
    (hSt : ValidStack P initMask ((u, A) :: (u', Sprev) :: tail)) (hA : ¬ A.Nonempty) :
    lazyMaskRun P hT hFeas0 initMask hValidInit logits ((u, A) :: (u', Sprev) :: tail) hSt =
      lazyMaskRun P hT hFeas0 initMask hValidInit logits ((u', Sprev.erase u) :: tail)
        (ValidStack.backtrack hSt (Finset.not_nonempty_iff_eq_empty.mp hA)) := by
  rw [lazyMaskRun]; simp [hA]

/-- Every route in the support of `lazyMaskRun` from a valid stack is feasible and starts at `0`. -/
theorem lazyMaskRun_feasible_of_mem_support
    (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) (hSt : ValidStack P initMask st)
    {π : Fin T → Fin (n + 1)}
    (hπ : π ∈ (lazyMaskRun P hT hFeas0 initMask hValidInit logits st hSt).support) :
    π ∈ P.feasibleSet ∧ π ⟨0, Nat.zero_lt_of_lt hT⟩ = 0 := by
  match st, hSt with
  | [], hSt => exact absurd rfl hSt.ne_nil
  | (u, A) :: rest, hSt =>
    by_cases hA : A.Nonempty
    · rw [lazyMaskRun_of_nonempty P hT hFeas0 initMask hValidInit logits hSt hA,
        PMF.mem_support_bind_iff] at hπ
      obtain ⟨v, hvSupp, hπStep⟩ := hπ
      have hvA : v ∈ A := by simpa [support_maskedSoftmaxPMF] using hvSupp
      simp only [hvA, ↓reduceDIte] at hπStep
      by_cases hlast : ((u, A) :: rest).length + 1 = T
      · simp only [hlast, ↓reduceDIte, PMF.mem_support_pure_iff] at hπStep; subst hπStep
        have hR := hSt.head_reachable
        have hlenPref : (stackPrefix ((u, A) :: rest)).length + 1 = T := by simpa using hlast
        have hvPot := hValidInit.subset_potentialSet_last hR hlenPref (hSt.head_subset_init hvA)
        have hpos : 0 < (stackPrefix ((u, A) :: rest)).length :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one hR.length_pos
        refine ⟨(P.mem_potentialSet_iff_last hlenPref v).mp hvPot, ?_⟩
        dsimp only; rw [List.getElem_append_left hpos]; exact hR.head_eq_zero hpos
      · simp only [hlast, ↓reduceDIte] at hπStep
        exact lazyMaskRun_feasible_of_mem_support
          ((v, initMask (stackPrefix ((u, A) :: rest) ++ [v])) :: (u, A) :: rest)
          (ValidStack.push hValidInit hSt hvA (by have := hSt.length_lt; omega)) hπStep
    · match rest, hSt with
      | [], hSt => exact absurd (ValidStack.singleton_mask_nonempty hT hFeas0 hSt) hA
      | (u', Sprev) :: tail, hSt =>
        rw [lazyMaskRun_of_empty P hT hFeas0 initMask hValidInit logits hSt hA] at hπ
        exact lazyMaskRun_feasible_of_mem_support ((u', Sprev.erase u) :: tail)
          (ValidStack.backtrack hSt (Finset.not_nonempty_iff_eq_empty.mp hA)) hπ
termination_by stackPotential T st
decreasing_by
  · exact stackPotential_push (by have := hSt.length_lt; omega)
  · exact stackPotential_backtrack (Finset.not_nonempty_iff_eq_empty.mp hA)
      hSt.mem_prev_mask (by have := hSt.length_lt; omega)

private lemma mem_potentialSet_routePrefix {π : Fin T → Fin (n + 1)}
    (hπC : π ∈ P.feasibleSet) {k : ℕ} (hk : k < T) :
    π ⟨k, hk⟩ ∈ P.potentialSet (routePrefix π (Nat.le_of_lt hk)) := by
  rw [P.mem_potentialSet_iff]
  exact ⟨π, hπC, (routeExtends_append_singleton_iff _ _ π).mpr
    ⟨by simpa using hk, routeExtends_routePrefix π (Nat.le_of_lt hk), by simp⟩⟩

private lemma lazyMaskRun_bind_le {u v : Fin (n + 1)} {A : Finset (Fin (n + 1))}
    {rest : List (Fin (n + 1) × Finset (Fin (n + 1)))}
    (hSt : ValidStack P initMask ((u, A) :: rest)) (hv : v ∈ A) (π : Fin T → Fin (n + 1)) :
    ENNReal.ofReal (maskedSoftmax A (logits (stackPrefix ((u, A) :: rest))) v) *
      (if hlast : ((u, A) :: rest).length + 1 = T then
        (PMF.pure fun i : Fin T ↦ (stackPrefix ((u, A) :: rest) ++ [v])[i.1]'(by
          simp only [List.length_append, length_stackPrefix, List.length_singleton]
          have := i.2; omega)) π
      else lazyMaskRun P hT hFeas0 initMask hValidInit logits
          ((v, initMask (stackPrefix ((u, A) :: rest) ++ [v])) :: (u, A) :: rest)
          (ValidStack.push hValidInit hSt hv (by have := hSt.length_lt; omega)) π) ≤
      lazyMaskRun P hT hFeas0 initMask hValidInit logits ((u, A) :: rest) hSt π := by
  have hA : A.Nonempty := ⟨v, hv⟩
  rw [lazyMaskRun_of_nonempty P hT hFeas0 initMask hValidInit logits hSt hA, PMF.bind_apply]
  refine le_trans ?_ (le_tsum (f := _) v)
  simp only [hv, ↓reduceDIte, maskedSoftmaxPMF_apply]; split_ifs <;> exact le_rfl

private lemma lazyMaskRun_lower_bound_aux {π : Fin T → Fin (n + 1)} (hπC : π ∈ P.feasibleSet) :
    ∀ (m : ℕ) (u : Fin (n + 1)) (rest : List (Fin (n + 1) × Finset (Fin (n + 1))))
      (hSt : ValidStack P initMask ((u, initMask (stackPrefix rest ++ [u])) :: rest))
      (hlt1 : rest.length + 1 < T) (hm : T - 1 - (rest.length + 1) = m),
      stackPrefix rest ++ [u] = routePrefix π (k := rest.length + 1) (Nat.le_of_lt hlt1) →
      ENNReal.ofReal (∏ j : Fin (m + 1),
        maskedSoftmax (initMask (routePrefix π (k := rest.length + 1 + j.1) (by omega)))
          (logits (routePrefix π (k := rest.length + 1 + j.1) (by omega)))
          (π ⟨rest.length + 1 + j.1, by omega⟩)) ≤
        lazyMaskRun P hT hFeas0 initMask hValidInit logits
          ((u, initMask (stackPrefix rest ++ [u])) :: rest) hSt π := by
  intro m; induction m with
  | zero =>
    intro u rest hSt hlt1 hm hpref
    have hlast : ((u, initMask (stackPrefix rest ++ [u])) :: rest).length + 1 = T := by
      simp only [List.length_cons]; omega
    have hvA : π ⟨rest.length + 1, hlt1⟩ ∈ initMask (stackPrefix rest ++ [u]) :=
      hSt.potentialSet_subset_head (by
        rw [stackPrefix_cons, hpref]; exact mem_potentialSet_routePrefix P hπC hlt1)
    refine le_trans ?_ (lazyMaskRun_bind_le P hT hFeas0 initMask hValidInit logits hSt hvA π)
    simp only [hlast, ↓reduceDIte, stackPrefix_cons]
    have hrouteEq : (fun i : Fin T ↦ (stackPrefix rest ++ [u] ++ [π ⟨rest.length + 1, hlt1⟩])[i.1]'(
        by simp only [List.length_append, length_stackPrefix, List.length_singleton]
           have := i.2; omega)) = π := funext fun i ↦ by
      simp_rw [hpref, routePrefix_append_singleton]; exact getElem_routePrefix π (by omega) i.1 _
    rw [hrouteEq, PMF.pure_apply_self, mul_one, Fin.prod_univ_one]
    simp only [Fin.val_zero, Nat.add_zero, hpref, le_refl]
  | succ m ih =>
    intro u rest hSt hlt1 hm hpref
    have hlt2 : rest.length + 2 < T := by omega
    have hnotlast : ((u, initMask (stackPrefix rest ++ [u])) :: rest).length + 1 ≠ T := by
      simp only [List.length_cons]; omega
    have hvA : π ⟨rest.length + 1, hlt1⟩ ∈ initMask (stackPrefix rest ++ [u]) :=
      hSt.potentialSet_subset_head (by
        rw [stackPrefix_cons, hpref]; exact mem_potentialSet_routePrefix P hπC hlt1)
    refine le_trans ?_ (lazyMaskRun_bind_le P hT hFeas0 initMask hValidInit logits hSt hvA π)
    simp only [hnotlast, ↓reduceDIte]
    have hih := ih (π ⟨rest.length + 1, hlt1⟩) ((u, initMask (stackPrefix rest ++ [u])) :: rest)
      (ValidStack.push hValidInit hSt hvA hlt2) hlt2 (by simp only [List.length_cons]; omega)
      (by rw [stackPrefix_cons, hpref]; exact routePrefix_append_singleton π (Nat.le_of_lt hlt2))
    rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Nat.add_zero]
    rw [ENNReal.ofReal_mul (by rw [← hpref]; exact ((maskedSoftmax_pos_iff _ _ _).mpr hvA).le)]
    refine mul_le_mul' (le_of_eq (by rw [stackPrefix_cons, hpref])) (le_trans (le_of_eq
      (congrArg ENNReal.ofReal (Finset.prod_congr rfl fun j _ ↦ by
        have : rest.length + 1 + j.succ.1 =
            ((u, initMask (stackPrefix rest ++ [u])) :: rest).length + 1 + j.1 := by
          simp only [Fin.val_succ, List.length_cons]; omega
        simp only [this]))) hih)
end Run

private lemma eq_const_zero_of_fin_one {π : Fin 1 → Fin (n + 1)}
    (h0 : π ⟨0, Nat.zero_lt_one⟩ = 0) : π = fun _ ↦ 0 :=
  funext fun i ↦ by rw [(Fin.ext (by omega) : i = ⟨0, Nat.zero_lt_one⟩), h0]

/-- The route distribution induced by LazyMask decoding with unbounded backtracking budget,
initialized at the depot `0` for any route length `1 ≤ T`. -/
noncomputable def lazyMaskPMF (P : RoutingProblem n T J K) (hT : 1 ≤ T)
    (hFeas0 : ∃ π ∈ P.feasibleSet, π ⟨0, hT⟩ = 0)
    (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))
    (hValidInit : IsValidOverestimator P initMask)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) : PMF (Fin T → Fin (n + 1)) :=
  if hT1 : 1 < T then lazyMaskRun P hT1 hFeas0 initMask hValidInit logits [(0, initMask [0])]
      (ValidStack.init hT1 hValidInit)
  else PMF.pure fun _ ↦ 0

lemma lazyMaskPMF_of_one_lt (P : RoutingProblem n T J K) (hT : 1 < T)
    (hFeas0 : ∃ π ∈ P.feasibleSet, π ⟨0, Nat.zero_lt_of_lt hT⟩ = 0)
    (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))
    (hValidInit : IsValidOverestimator P initMask)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    lazyMaskPMF P (Nat.le_of_lt hT) hFeas0 initMask hValidInit logits =
      lazyMaskRun P hT hFeas0 initMask hValidInit logits [(0, initMask [0])]
        (ValidStack.init hT hValidInit) := by simp [lazyMaskPMF, hT]

lemma lazyMaskPMF_of_eq_one (P : RoutingProblem n 1 J K)
    (hFeas0 : ∃ π ∈ P.feasibleSet, π ⟨0, Nat.zero_lt_one⟩ = 0)
    (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))
    (hValidInit : IsValidOverestimator P initMask)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    lazyMaskPMF P le_rfl hFeas0 initMask hValidInit logits = PMF.pure fun _ ↦ 0 := by
  simp [lazyMaskPMF]

section MainPMF
variable (P : RoutingProblem n T J K) (hT : 1 ≤ T)
  (hFeas0 : ∃ π ∈ P.feasibleSet, π ⟨0, hT⟩ = 0)
  (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))
  (hValidInit : IsValidOverestimator P initMask)
  (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ)

/-- Every route generated by unbounded-budget LazyMask is feasible and starts at the depot `0`. -/
theorem lazyMaskPMF_feasible_of_mem_support {π : Fin T → Fin (n + 1)}
    (hπ : π ∈ (lazyMaskPMF P hT hFeas0 initMask hValidInit logits).support) :
    π ∈ P.feasibleSet ∧ π ⟨0, hT⟩ = 0 := by
  by_cases hT1 : 1 < T
  · rw [lazyMaskPMF_of_one_lt P hT1 hFeas0 initMask hValidInit logits] at hπ
    exact lazyMaskRun_feasible_of_mem_support P hT1 hFeas0 initMask hValidInit logits
      [(0, initMask [0])] (ValidStack.init hT1 hValidInit) hπ
  · have hEq1 : T = 1 := by omega
    subst hEq1; rw [lazyMaskPMF_of_eq_one, PMF.mem_support_pure_iff] at hπ; subst hπ
    obtain ⟨σ, hσC, hσ0⟩ := hFeas0; exact ⟨eq_const_zero_of_fin_one hσ0 ▸ hσC, rfl⟩

/-- Lower bound on the probability of generating any feasible route starting at the depot `0`:
the probability assigned by unbounded-budget LazyMask is at least its zero-backtrack autoregressive
path probability under `initMask`. -/
theorem autoRegDist_le_lazyMaskPMF {π : Fin T → Fin (n + 1)} (hπC : π ∈ P.feasibleSet)
    (h0 : π ⟨0, hT⟩ = 0) :
    ENNReal.ofReal
        (autoRegDist hT (fun pref v ↦ maskedSoftmax (initMask pref) (logits pref) v) π) ≤
      lazyMaskPMF P hT hFeas0 initMask hValidInit logits π := by
  by_cases hT1 : 1 < T
  · rw [lazyMaskPMF_of_one_lt P hT1 hFeas0 initMask hValidInit logits,
      autoRegDist_of_start_zero hT _ h0]
    refine le_trans (le_of_eq ?_) (lazyMaskRun_lower_bound_aux P hT1 hFeas0 initMask hValidInit
      logits hπC (T - 2) 0 [] (ValidStack.init hT1 hValidInit) hT1 (by simp; omega)
      (List.ext_getElem (by simp) fun i hi _ ↦ by
        cases i with | zero => simp [h0] | succ _ => simp at hi))
    congr 1; refine Finset.prod_equiv (finCongr (by omega : T - 1 = T - 2 + 1)) (fun _ ↦ by simp)
      fun j _ ↦ by simp [Nat.add_comm]
  · have hEq1 : T = 1 := by omega
    subst hEq1; rw [lazyMaskPMF_of_eq_one, autoRegDist_of_start_zero le_rfl _ h0]
    have hπEq := eq_const_zero_of_fin_one h0; subst hπEq; simp

/-- Every feasible route starting at the depot `0` receives strictly positive probability under
unbounded-budget LazyMask. -/
theorem lazyMaskPMF_pos_of_feasible {π : Fin T → Fin (n + 1)} (hπC : π ∈ P.feasibleSet)
    (h0 : π ⟨0, hT⟩ = 0) :
    0 < lazyMaskPMF P hT hFeas0 initMask hValidInit logits π := by
  refine lt_of_lt_of_le ?_
    (autoRegDist_le_lazyMaskPMF P hT hFeas0 initMask hValidInit logits hπC h0)
  rw [ENNReal.ofReal_pos, autoRegDist_of_start_zero hT _ h0]
  refine Finset.prod_pos fun t _ ↦ (maskedSoftmax_pos_iff _ _ _).mpr ?_
  exact hValidInit.potentialSet_subset (by simp) (by simp; omega)
    (mem_potentialSet_routePrefix P hπC (by omega))

/-- Exact support characterization of unbounded-budget LazyMask: a route lies in its support iff it
is feasible and starts at the depot `0`. -/
theorem support_lazyMaskPMF :
    (lazyMaskPMF P hT hFeas0 initMask hValidInit logits).support =
      {π | π ∈ P.feasibleSet ∧ π ⟨0, hT⟩ = 0} := by
  ext π; exact ⟨lazyMaskPMF_feasible_of_mem_support P hT hFeas0 initMask hValidInit logits,
    fun ⟨hπC, h0⟩ ↦ (PMF.mem_support_iff _ _).mpr
      (lazyMaskPMF_pos_of_feasible P hT hFeas0 initMask hValidInit logits hπC h0).ne'⟩

/-- Validity of unbounded-budget LazyMask decoding: every generated route is feasible and starts at
the depot `0`, and every feasible route starting at the depot `0` has strictly positive generation
probability. -/
theorem proposition_lazyMask_validity :
    (∀ π ∈ (lazyMaskPMF P hT hFeas0 initMask hValidInit logits).support,
        π ∈ P.feasibleSet ∧ π ⟨0, hT⟩ = 0) ∧
    (∀ π ∈ P.feasibleSet, π ⟨0, hT⟩ = 0 →
        0 < lazyMaskPMF P hT hFeas0 initMask hValidInit logits π) :=
  ⟨fun _ hπ ↦ lazyMaskPMF_feasible_of_mem_support P hT hFeas0 initMask hValidInit logits hπ,
   fun _ hπC h0 ↦ lazyMaskPMF_pos_of_feasible P hT hFeas0 initMask hValidInit logits hπC h0⟩
end MainPMF
end UnboundedLazyMask

section FiniteBudgetLazyMask
variable {n : ℕ}

private def boundedActiveMask (pref : List (Fin (n + 1))) (A : Finset (Fin (n + 1))) :
    Finset (Fin (n + 1)) :=
  if A.Nonempty then A
  else if (Finset.univ \ pref.toFinset).Nonempty then Finset.univ \ pref.toFinset
  else Finset.univ

private lemma boundedActiveMask_nonempty (pref : List (Fin (n + 1))) (A : Finset (Fin (n + 1))) :
    (boundedActiveMask pref A).Nonempty := by
  unfold boundedActiveMask; split_ifs with h1 h2; exacts [h1, h2, Finset.univ_nonempty]

private lemma boundedActiveMask_subset_unvisited {pref : List (Fin (n + 1))}
    {A : Finset (Fin (n + 1))} (hlt : pref.length < n + 1)
    (hA : A ⊆ Finset.univ \ pref.toFinset) :
    boundedActiveMask pref A ⊆ Finset.univ \ pref.toFinset := by
  unfold boundedActiveMask; split_ifs with h1 h2
  · exact hA
  · exact Finset.Subset.rfl
  · exfalso; apply h2; rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
    have := List.toFinset_card_le pref
    have : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := Fintype.card_fin (n + 1); omega

section BoundedDefs
variable (T R : ℕ) (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))
  (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ)

/-- Exact `PMF` semantics of LazyMask decoding with finite backtracking budget `R`, relaxing to
unvisited nodes once the budget is exhausted or depth `1` is reached. -/
noncomputable def lazyMaskBoundedRun (r : ℕ)
    (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) : PMF (Fin T → Fin (n + 1)) :=
  match st with
  | [] => PMF.pure fun _ ↦ 0
  | (u, A) :: rest =>
    if hBack : ¬ A.Nonempty ∧ r ≤ R ∧ rest ≠ [] then
      match rest, hBack.2.2 with
      | (u', Sprev) :: tail, _ => lazyMaskBoundedRun (r + 1) ((u', Sprev.erase u) :: tail)
    else
      (maskedSoftmaxPMF (boundedActiveMask_nonempty (stackPrefix ((u, A) :: rest)) A)
        (logits (stackPrefix ((u, A) :: rest)))).bind fun v ↦
        if hlt : ((u, A) :: rest).length + 1 < T then
          lazyMaskBoundedRun r
            ((v, initMask (stackPrefix ((u, A) :: rest) ++ [v])) :: (u, A) :: rest)
        else if heq : ((u, A) :: rest).length + 1 = T then
          PMF.pure fun i : Fin T ↦ (stackPrefix ((u, A) :: rest) ++ [v])[i.1]'(by
            simp only [List.length_append, length_stackPrefix, List.length_singleton]
            have := i.2; omega)
        else PMF.pure fun _ ↦ 0
termination_by (R + 1 - r, T - st.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by have := hBack.2.1; omega)
  · exact Prod.Lex.right _ (by simp only [List.length_cons] at hlt ⊢; omega)

/-- The route distribution induced by finite-budget LazyMask decoding initialized at the depot `0`
with backtracking count `r = 0`. -/
noncomputable def lazyMaskBoundedPMF : PMF (Fin T → Fin (n + 1)) :=
  if 1 < T then lazyMaskBoundedRun T R initMask logits 0 [(0, initMask [0])]
  else PMF.pure fun _ ↦ 0

lemma lazyMaskBoundedPMF_of_one_lt (hT : 1 < T) :
    lazyMaskBoundedPMF T R initMask logits =
      lazyMaskBoundedRun T R initMask logits 0 [(0, initMask [0])] := by
  simp [lazyMaskBoundedPMF, hT]

lemma lazyMaskBoundedPMF_of_eq_one :
    lazyMaskBoundedPMF 1 R initMask logits = PMF.pure fun _ ↦ 0 := by simp [lazyMaskBoundedPMF]
end BoundedDefs

private def UnvisitedMasks : List (Fin (n + 1) × Finset (Fin (n + 1))) → Prop
  | [] => True
  | (u, A) :: rest =>
      A ⊆ Finset.univ \ (stackPrefix ((u, A) :: rest)).toFinset ∧ UnvisitedMasks rest

private def UnvisitedStack (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) : Prop :=
  st ≠ [] ∧ st.length < n + 1 ∧ (stackPrefix st).Nodup ∧
    (∀ h : 0 < (stackPrefix st).length, (stackPrefix st)[0]'h = 0) ∧ UnvisitedMasks st

private lemma nodup_append_singleton_of_notMem {l : List (Fin (n + 1))} {v : Fin (n + 1)}
    (hl : l.Nodup) (hv : v ∉ l) : (l ++ [v]).Nodup := by
  rw [List.nodup_append]; refine ⟨hl, List.nodup_singleton v, fun x hx y hy hxy ↦ ?_⟩
  subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hv hx

private lemma unvisitedStack_backtrack {u u' : Fin (n + 1)} {A Sprev : Finset (Fin (n + 1))}
    {tail : List (Fin (n + 1) × Finset (Fin (n + 1)))}
    (hU : UnvisitedStack ((u, A) :: (u', Sprev) :: tail)) :
    UnvisitedStack ((u', Sprev.erase u) :: tail) := by
  obtain ⟨_, hlen, hnodup, hhead, _, hSprev, hTail⟩ := hU
  refine ⟨List.cons_ne_nil _ _, by simp only [List.length_cons] at hlen ⊢; omega,
    by simp only [stackPrefix_cons] at hnodup ⊢; exact hnodup.of_append_left, fun h0 ↦ ?_,
    (Finset.erase_subset u Sprev).trans hSprev, hTail⟩
  have hEq := hhead (by simp only [length_stackPrefix, List.length_cons] at h0 ⊢; omega)
  simp only [stackPrefix_cons] at hEq ⊢; rwa [List.getElem_append_left (by simp)] at hEq

private lemma unvisitedStack_push {u v : Fin (n + 1)} {A : Finset (Fin (n + 1))}
    {rest : List (Fin (n + 1) × Finset (Fin (n + 1)))}
    {initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))}
    (hInit : ∀ pref, initMask pref ⊆ Finset.univ \ pref.toFinset)
    (hU : UnvisitedStack ((u, A) :: rest)) (hv : v ∉ stackPrefix ((u, A) :: rest))
    (hlt : ((u, A) :: rest).length + 1 < n + 1) :
    UnvisitedStack ((v, initMask (stackPrefix ((u, A) :: rest) ++ [v])) :: (u, A) :: rest) := by
  obtain ⟨_, _, hnodup, hhead, hMasks⟩ := hU
  refine ⟨List.cons_ne_nil _ _, by simpa using hlt,
    by rw [stackPrefix_cons]; exact nodup_append_singleton_of_notMem hnodup hv, fun _ ↦ ?_,
    by rw [stackPrefix_cons (v, _)]; exact hInit _, hMasks⟩
  simp_rw [stackPrefix_cons (v, _)]
  rw [List.getElem_append_left (by simp)]; exact hhead (by simp)

section BoundedBijection
variable (R : ℕ) (initMask : List (Fin (n + 1)) → Finset (Fin (n + 1)))
  (hInit : ∀ pref, initMask pref ⊆ Finset.univ \ pref.toFinset)
  (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ)
include hInit

private lemma lazyMaskBoundedRun_bijective_of_mem_support
    (r : ℕ) (st : List (Fin (n + 1) × Finset (Fin (n + 1)))) (hU : UnvisitedStack st)
    {π : Fin (n + 1) → Fin (n + 1)}
    (hπ : π ∈ (lazyMaskBoundedRun (n + 1) R initMask logits r st).support) :
    Function.Bijective π ∧ π ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
  match st, hU with
  | [], hU => exact absurd rfl hU.1
  | (u, A) :: rest, hU =>
    by_cases hBack : ¬ A.Nonempty ∧ r ≤ R ∧ rest ≠ []
    · match rest, hBack.2.2, hU with
      | (u', Sprev) :: tail, _, hU =>
        rw [lazyMaskBoundedRun] at hπ; simp only [hBack] at hπ
        exact lazyMaskBoundedRun_bijective_of_mem_support (r + 1)
          ((u', Sprev.erase u) :: tail) (unvisitedStack_backtrack hU) hπ
    · rw [lazyMaskBoundedRun] at hπ
      simp only [hBack, ↓reduceDIte, PMF.mem_support_bind_iff] at hπ
      obtain ⟨v, hvSupp, hπStep⟩ := hπ
      have hvUnvis := boundedActiveMask_subset_unvisited (by simpa using hU.2.1)
        hU.2.2.2.2.1 (by simpa [support_maskedSoftmaxPMF] using hvSupp)
      have hvNotMem : v ∉ stackPrefix ((u, A) :: rest) := fun h ↦
        (Finset.mem_sdiff.mp hvUnvis).2 (List.mem_toFinset.mpr h)
      by_cases hlt : ((u, A) :: rest).length + 1 < n + 1
      · simp only [hlt, ↓reduceDIte] at hπStep
        exact lazyMaskBoundedRun_bijective_of_mem_support r
          ((v, initMask (stackPrefix ((u, A) :: rest) ++ [v])) :: (u, A) :: rest)
          (unvisitedStack_push hInit hU hvNotMem hlt) hπStep
      · have heq : ((u, A) :: rest).length + 1 = n + 1 := by have := hU.2.1; omega
        simp only [hlt, ↓reduceDIte] at hπStep
        simp only [heq, ↓reduceDIte, PMF.mem_support_pure_iff] at hπStep; subst hπStep
        have hnodup := nodup_append_singleton_of_notMem hU.2.2.1 hvNotMem
        refine ⟨Finite.injective_iff_bijective.mp fun _ _ hij ↦
          Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij), ?_⟩
        dsimp only; rw [List.getElem_append_left (by simp)]; exact hU.2.2.2.1 (by simp)
termination_by (R + 1 - r, n + 1 - st.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by have := hBack.2.1; omega)
  · exact Prod.Lex.right _ (by simp only [List.length_cons] at hlt ⊢; omega)

/-- When `T = n + 1` and the overestimation initializer restricts to unvisited nodes, every route
generated by finite-budget LazyMask is a permutation of `Fin (n + 1)` starting at depot `0`. -/
theorem lazyMaskBoundedPMF_bijective_of_mem_support {π : Fin (n + 1) → Fin (n + 1)}
    (hπ : π ∈ (lazyMaskBoundedPMF (n + 1) R initMask logits).support) :
    Function.Bijective π ∧ π ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
  by_cases hT1 : 1 < n + 1
  · rw [lazyMaskBoundedPMF_of_one_lt (n + 1) R initMask logits hT1] at hπ
    exact lazyMaskBoundedRun_bijective_of_mem_support R initMask hInit logits 0
      [(0, initMask [0])] ⟨List.cons_ne_nil _ _, by simpa using hT1, by simp [stackPrefix],
        fun _ ↦ rfl, ⟨by simpa [stackPrefix] using hInit [0], trivial⟩⟩ hπ
  · have hn0 : n = 0 := by omega
    subst hn0; rw [lazyMaskBoundedPMF_of_eq_one, PMF.mem_support_pure_iff] at hπ; subst hπ
    exact ⟨Finite.injective_iff_bijective.mp fun _ _ _ ↦ Fin.ext (by omega), rfl⟩
end BoundedBijection
end FiniteBudgetLazyMask

end Papers.arxiv_2505_17938

end
