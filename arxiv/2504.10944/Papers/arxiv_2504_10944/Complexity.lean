module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Chystiakov, Oleh Komendant, Kyrylo
   Riabov, "Cartesian Merkle Tree", arXiv:2504.10944, https://arxiv.org/abs/2504.10944. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2504_10944.Defs
public import Papers.arxiv_2504_10944.Operations
public import Papers.arxiv_2504_10944.Proofs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Fin

/-!
# Cartesian Merkle Tree: Space, Worst-Case Height, and Expected `O(log n)` Complexity

This module formalizes the space and time complexity claims from the abstract and Section 1
(`main.tex:55, 65`) of *Cartesian Merkle Tree* (`arXiv:2504.10944`):

1. **Exact `n`-node space** (`cmt_space_exact`): every valid CMT over `n` keys uses exactly `n`
   nodes, storing useful payload in every node.
2. **Worst-case height lower bound** (`exists_linear_height_cmt`): for arbitrary deterministic
   priority functions (e.g. `prioFn = id`), inserting `0, 1, ..., n - 1` produces a valid CMT of
   height `n`, showing that the `O(log n)` complexity bound holds in expectation over randomized
   priority rankings rather than in the worst case over arbitrary deterministic priority functions.
3. **Exact expected `O(log n)` depth and proof size (Seidel–Aragon Treap analysis)**:
   * Under a uniformly random priority ranking `σ : Equiv.Perm (Fin n)` on `n` ordered keys, the
     canonical CMT `permCMT hashFn σ` satisfies the exact harmonic depth identity
     `expectedDepth hashFn i = harmonic (i + 1) + harmonic (n - i) - 2`.
   * Consequently, for every key `i : Fin n`, `expectedDepth hashFn i ≤ 2 * Real.log n`,
     `expectedSearchVisits hashFn i ≤ 2 * Real.log n + 1`, and
     `expectedInclusionProofSize hashFn i ≤ 4 * Real.log n + 2`.
-/

public section

namespace Papers.arxiv_2504_10944

/-- Exact space invariant (`main.tex:55, 65`): a valid CMT storing `n` keys occupies exactly `n`
tree nodes (zero auxiliary internal-only nodes). -/
theorem cmt_space_exact {K P H : Type*} [LinearOrder K] [LinearOrder P] [LinearOrder H] [Zero H]
    {prioFn : K → P} {hashFn : K → H → H → H} {t : CMTree K P H}
    (ht : Valid prioFn hashFn t) : t.numNodes = (elements t).card :=
  (card_elements_eq_numNodes ht.ordered).symm

/-- Degenerate CMT built by inserting `0, 1, ..., n - 1` under the monotone priority `id`. -/
def chainCMT (hashFn : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : CMTree ℕ ℕ ℕ :=
  insertList id hashFn (List.range n)

private theorem chainCMT_succ (hashFn : ℕ → ℕ → ℕ → ℕ) (n : ℕ) :
    chainCMT hashFn (n + 1) = mkNode hashFn n n (chainCMT hashFn n) .nil := by
  have hv_lhs : Valid id hashFn (chainCMT hashFn (n + 1)) :=
    valid_insertList id hashFn (List.range (n + 1))
  have hv_n : Valid id hashFn (chainCMT hashFn n) :=
    valid_insertList id hashFn (List.range n)
  have hel_n : elements (chainCMT hashFn n) = Finset.range n := by
    rw [chainCMT, elements_insertList]
    ext x
    simp
  have hv_rhs : Valid id hashFn (mkNode hashFn n n (chainCMT hashFn n) .nil) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mkNode_eq, ordered_node_iff]
      refine ⟨hv_n.ordered, ordered_nil, ?_, by simp⟩
      intro x hx
      rw [hel_n, Finset.mem_range] at hx
      exact hx
    · rw [mkNode_eq, isMaxHeap_node_iff]
      refine ⟨hv_n.isMaxHeap, isMaxHeap_nil, ?_, rootPrioLE_nil _⟩
      cases hcn : chainCMT hashFn n with
      | nil => exact rootPrioLE_nil _
      | node r l rr =>
        rw [rootPrioLE_node]
        have hpc : PriorityConsistent id (.node r l rr) := hcn ▸ hv_n.priorityConsistent
        obtain ⟨hrp, _, _⟩ := (priorityConsistent_node_iff id r l rr).mp hpc
        have hrmem : r.key ∈ elements (chainCMT hashFn n) := by
          rw [hcn]
          exact mem_elements_node_iff.mpr (Or.inl rfl)
        rw [hel_n, Finset.mem_range] at hrmem
        dsimp only [id] at hrp ⊢
        omega
    · exact priorityConsistent_mkNode hv_n.priorityConsistent (priorityConsistent_nil id)
    · exact merkleConsistent_mkNode hv_n.merkleConsistent (merkleConsistent_nil hashFn)
  have hel_eq : elements (chainCMT hashFn (n + 1)) =
      elements (mkNode hashFn n n (chainCMT hashFn n) .nil) := by
    rw [chainCMT, elements_insertList, elements_mkNode, elements_nil, Finset.union_empty, hel_n]
    ext x
    simp only [List.mem_toFinset, List.mem_range, Finset.mem_insert, Finset.mem_range]
    omega
  exact hv_lhs.eq_of_elements_eq hv_rhs hel_eq (fun _ _ _ _ h ↦ h)

/-- Worst-case height lower bound: for arbitrary deterministic `prioFn` (taking `prioFn = id`),
there exists a valid `n`-element CMT of height `n`. Thus the `O(log n)` claim in `main.tex:55, 65`
is an expected-case bound over random priority rankings, not a worst-case deterministic bound. -/
theorem exists_linear_height_cmt (hashFn : ℕ → ℕ → ℕ → ℕ) (n : ℕ) :
    ∃ (prioFn : ℕ → ℕ) (t : CMTree ℕ ℕ ℕ),
      Valid prioFn hashFn t ∧ (elements t).card = n ∧ t.height = n := by
  refine ⟨id, chainCMT hashFn n, valid_insertList id hashFn (List.range n), ?_, ?_⟩
  · rw [chainCMT, elements_insertList]
    have hset : (List.range n).toFinset = Finset.range n := by
      ext x
      simp
    rw [hset, Finset.card_range]
  · induction n with
    | zero => simp [chainCMT, BinaryTree.height]
    | succ m ih =>
      rw [chainCMT_succ, mkNode_eq, BinaryTree.height, ih, BinaryTree.height]
      omega

section ExpectedDepth

variable {H : Type*} [LinearOrder H] [Zero H]

/-- Priority function assigning key `i : Fin n` its rank `(σ i).val` under permutation `σ`. -/
def permPrio {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (σ i).val

/-- Canonical CMT on `Fin n` determined by priority permutation `σ : Equiv.Perm (Fin n)`. -/
def permCMT {n : ℕ} (hashFn : Fin n → H → H → H) (σ : Equiv.Perm (Fin n)) :
    CMTree (Fin n) ℕ H :=
  insertList (permPrio σ) hashFn (List.finRange n)

/-- `permCMT` is always a valid CMT under `permPrio σ`. -/
theorem valid_permCMT {n : ℕ} (hashFn : Fin n → H → H → H) (σ : Equiv.Perm (Fin n)) :
    Valid (permPrio σ) hashFn (permCMT hashFn σ) :=
  valid_insertList (permPrio σ) hashFn (List.finRange n)

/-- `permCMT` contains every key in `Fin n`. -/
@[simp] theorem elements_permCMT {n : ℕ} (hashFn : Fin n → H → H → H) (σ : Equiv.Perm (Fin n)) :
    elements (permCMT hashFn σ) = Finset.univ := by
  rw [permCMT, elements_insertList]
  ext i
  simp

/-- Predicate stating that key `j` lies strictly above key `i` on the search path for `i` in `t`. -/
def IsProperAncestor {K P H' : Type*} [LinearOrder K] (j i : K) : CMTree K P H' → Prop
  | .nil => False
  | .node n l r =>
    if i < n.key then j = n.key ∨ IsProperAncestor j i l
    else if n.key < i then j = n.key ∨ IsProperAncestor j i r
    else False

private theorem isProperAncestor_node {K P H' : Type*} [LinearOrder K] (j i : K)
    (n : CMTNode K P H') (l r : CMTree K P H') :
    IsProperAncestor j i (.node n l r) ↔
      (if i < n.key then j = n.key ∨ IsProperAncestor j i l
       else if n.key < i then j = n.key ∨ IsProperAncestor j i r
       else False) := by
  rw [IsProperAncestor]

/-- Computable decidability of `IsProperAncestor`. -/
instance instDecidableIsProperAncestor {K P H' : Type*} [LinearOrder K] (j i : K) :
    (t : CMTree K P H') → Decidable (IsProperAncestor j i t)
  | .nil => isFalse (by simp [IsProperAncestor])
  | .node n l r =>
    if h1 : i < n.key then
      let _ := instDecidableIsProperAncestor j i l
      decidable_of_iff (j = n.key ∨ IsProperAncestor j i l)
        (by rw [isProperAncestor_node]; simp [h1])
    else if h2 : n.key < i then
      let _ := instDecidableIsProperAncestor j i r
      decidable_of_iff (j = n.key ∨ IsProperAncestor j i r)
        (by rw [isProperAncestor_node]; simp [h1, h2])
    else
      isFalse (by rw [isProperAncestor_node]; simp [h1, h2])

private theorem isProperAncestor_mem_elements {K P H' : Type*} [LinearOrder K]
    {j i : K} {t : CMTree K P H'} (h : IsProperAncestor j i t) : j ∈ elements t := by
  induction t with
  | nil => exact False.elim h
  | node n l r ihl ihr =>
    rw [isProperAncestor_node] at h
    split_ifs at h
    · rcases h with rfl | hl
      · exact mem_elements_node_iff.mpr (Or.inl rfl)
      · exact mem_elements_node_iff.mpr (Or.inr (Or.inl (ihl hl)))
    · rcases h with rfl | hr
      · exact mem_elements_node_iff.mpr (Or.inl rfl)
      · exact mem_elements_node_iff.mpr (Or.inr (Or.inr (ihr hr)))

private theorem isProperAncestor_ne {K P H' : Type*} [LinearOrder K]
    {j i : K} {t : CMTree K P H'} (h : IsProperAncestor j i t) : j ≠ i := by
  induction t with
  | nil => exact False.elim h
  | node n l r ihl ihr =>
    rw [isProperAncestor_node] at h
    split_ifs at h with hlt hgt
    · rcases h with rfl | hl
      · exact ne_of_gt hlt
      · exact ihl hl
    · rcases h with rfl | hr
      · exact ne_of_lt hgt
      · exact ihr hr

private theorem depth_eq_card_ancestors {n : ℕ} {H' : Type*} {t : CMTree (Fin n) ℕ H'}
    (ho : Ordered t) (i : Fin n) (hi : i ∈ elements t) :
    depth i t =
      (Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j i t)).card := by
  induction t with
  | nil => simp at hi
  | node nd l r ihl ihr =>
    obtain ⟨hl_ord, hr_ord, hln, hnr⟩ := (ordered_node_iff nd l r).mp ho
    by_cases hlt : i < nd.key
    · rw [depth_node_of_lt hlt, ihl hl_ord ((mem_elements_node_of_lt ho hlt).mp hi)]
      have hfilt :
          Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j i (.node nd l r)) =
            Insert.insert nd.key (Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j i l)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [isProperAncestor_node]
        simp [hlt]
      have hnotmem : nd.key ∉ Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j i l) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hanc
        exact lt_irrefl nd.key (hln nd.key (isProperAncestor_mem_elements hanc))
      rw [hfilt, Finset.card_insert_of_notMem hnotmem]
    · by_cases hgt : nd.key < i
      · rw [depth_node_of_gt hgt, ihr hr_ord ((mem_elements_node_of_gt ho hgt).mp hi)]
        have hfilt :
            Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j i (.node nd l r)) =
              Insert.insert nd.key
                (Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j i r)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          rw [isProperAncestor_node]
          simp [hlt, hgt]
        have hnotmem : nd.key ∉ Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j i r) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hanc
          exact lt_irrefl nd.key (hnr nd.key (isProperAncestor_mem_elements hanc))
        rw [hfilt, Finset.card_insert_of_notMem hnotmem]
      · have heq : i = nd.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        rw [depth_root]
        have hemp :
            Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j nd.key (.node nd l r)) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [isProperAncestor_node]
          simp
        rw [hemp, Finset.card_empty]

private def IsOrderConvex {n : ℕ} (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ m : Fin n, a ≤ m → m ≤ b → m ∈ s

private theorem isOrderConvex_left {n : ℕ} {H' : Type*} {nd : CMTNode (Fin n) ℕ H'}
    {l r : CMTree (Fin n) ℕ H'}
    (ho : Ordered (.node nd l r)) (hconv : IsOrderConvex (elements (.node nd l r))) :
    IsOrderConvex (elements l) := by
  obtain ⟨_, _, hln, _⟩ := (ordered_node_iff nd l r).mp ho
  intro a ha b hb m ham hmb
  have hmem := hconv a (mem_elements_node_iff.mpr (Or.inr (Or.inl ha)))
    b (mem_elements_node_iff.mpr (Or.inr (Or.inl hb))) m ham hmb
  exact (mem_elements_node_of_lt ho (lt_of_le_of_lt hmb (hln b hb))).mp hmem

private theorem isOrderConvex_right {n : ℕ} {H' : Type*} {nd : CMTNode (Fin n) ℕ H'}
    {l r : CMTree (Fin n) ℕ H'}
    (ho : Ordered (.node nd l r)) (hconv : IsOrderConvex (elements (.node nd l r))) :
    IsOrderConvex (elements r) := by
  obtain ⟨_, _, _, hnr⟩ := (ordered_node_iff nd l r).mp ho
  intro a ha b hb m ham hmb
  have hmem := hconv a (mem_elements_node_iff.mpr (Or.inr (Or.inr ha)))
    b (mem_elements_node_iff.mpr (Or.inr (Or.inr hb))) m ham hmb
  exact (mem_elements_node_of_gt ho (lt_of_lt_of_le (hnr a ha) ham)).mp hmem

private theorem isProperAncestor_iff_max_on_interval_aux {n : ℕ} {hashFn : Fin n → H → H → H}
    {σ : Equiv.Perm (Fin n)} {t : CMTree (Fin n) ℕ H}
    (hv : Valid (permPrio σ) hashFn t) (hconv : IsOrderConvex (elements t))
    {i j : Fin n} (hi : i ∈ elements t) (hj : j ∈ elements t) (hne : j ≠ i) :
    IsProperAncestor j i t ↔ ∀ m ∈ Finset.Icc (min i j) (max i j), σ m ≤ σ j := by
  induction t with
  | nil => simp at hi
  | node nd l r ihl ihr =>
    have hmax_root : ∀ x ∈ elements (.node nd l r), σ x ≤ σ nd.key := by
      intro x hx
      have hle := hv.prioFn_le_root x hx
      exact Fin.le_def.mpr hle
    have hlt_root : ∀ x ∈ elements (.node nd l r), x ≠ nd.key → σ x < σ nd.key := by
      intro x hx hne'
      exact lt_of_le_of_ne (hmax_root x hx) (fun h ↦ hne' (σ.injective h))
    by_cases hnj : nd.key = j
    · subst hnj
      constructor
      · intro _ m hm
        rw [Finset.mem_Icc] at hm
        have hm_mem : m ∈ elements (.node nd l r) := by
          rcases le_total i nd.key with hij | hji
          · rw [min_eq_left hij, max_eq_right hij] at hm
            exact hconv i hi nd.key hj m hm.1 hm.2
          · rw [min_eq_right hji, max_eq_left hji] at hm
            exact hconv nd.key hj i hi m hm.1 hm.2
        exact hmax_root m hm_mem
      · intro _
        unfold IsProperAncestor
        rcases lt_or_gt_of_ne hne.symm with hlt | hgt
        · simp [hlt]
        · simp [hgt, not_lt_of_gt hgt]
    · by_cases hni : nd.key = i
      · subst hni
        constructor
        · intro hanc
          unfold IsProperAncestor at hanc
          simp at hanc
        · intro hall
          have hi_in : nd.key ∈ Finset.Icc (min nd.key j) (max nd.key j) :=
            Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩
          have h1 := hall nd.key hi_in
          have h2 := hlt_root j hj (Ne.symm hnj)
          exact (not_lt_of_ge h1 h2).elim
      · by_cases hlt_i : i < nd.key
        · by_cases hlt_j : j < nd.key
          · have hil := (mem_elements_node_of_lt hv.ordered hlt_i).mp hi
            have hjl := (mem_elements_node_of_lt hv.ordered hlt_j).mp hj
            have hih := ihl hv.left (isOrderConvex_left hv.ordered hconv) hil hjl
            rw [← hih, isProperAncestor_node]
            simp [hlt_i, Ne.symm hnj]
          · have hgt_j : nd.key < j := lt_of_le_of_ne (le_of_not_gt hlt_j) hnj
            constructor
            · intro hanc
              rw [isProperAncestor_node] at hanc
              simp only [hlt_i, ↓reduceIte] at hanc
              rcases hanc with rfl | hl_anc
              · exact (hnj rfl).elim
              · obtain ⟨_, _, hln, _⟩ := (ordered_node_iff nd l r).mp hv.ordered
                have := hln j (isProperAncestor_mem_elements hl_anc)
                exact (lt_asymm hgt_j this).elim
            · intro hall
              have hnd_in : nd.key ∈ Finset.Icc (min i j) (max i j) := by
                rw [Finset.mem_Icc, min_eq_left (lt_trans hlt_i hgt_j).le,
                  max_eq_right (lt_trans hlt_i hgt_j).le]
                exact ⟨hlt_i.le, hgt_j.le⟩
              have h1 := hall nd.key hnd_in
              have h2 := hlt_root j hj (Ne.symm hnj)
              exact (not_lt_of_ge h1 h2).elim
        · have hgt_i : nd.key < i := lt_of_le_of_ne (le_of_not_gt hlt_i) hni
          by_cases hgt_j : nd.key < j
          · have hir := (mem_elements_node_of_gt hv.ordered hgt_i).mp hi
            have hjr := (mem_elements_node_of_gt hv.ordered hgt_j).mp hj
            have hih := ihr hv.right (isOrderConvex_right hv.ordered hconv) hir hjr
            rw [← hih, isProperAncestor_node]
            simp [hlt_i, hgt_i, Ne.symm hnj]
          · have hlt_j : j < nd.key := lt_of_le_of_ne (le_of_not_gt hgt_j) (Ne.symm hnj)
            constructor
            · intro hanc
              rw [isProperAncestor_node] at hanc
              simp only [hlt_i, hgt_i, ↓reduceIte] at hanc
              rcases hanc with rfl | hr_anc
              · exact (hnj rfl).elim
              · obtain ⟨_, _, _, hnr⟩ := (ordered_node_iff nd l r).mp hv.ordered
                have := hnr j (isProperAncestor_mem_elements hr_anc)
                exact (lt_asymm hlt_j this).elim
            · intro hall
              have hnd_in : nd.key ∈ Finset.Icc (min i j) (max i j) := by
                rw [Finset.mem_Icc, min_eq_right (lt_trans hlt_j hgt_i).le,
                  max_eq_left (lt_trans hlt_j hgt_i).le]
                exact ⟨hlt_j.le, hgt_i.le⟩
              have h1 := hall nd.key hnd_in
              have h2 := hlt_root j hj (Ne.symm hnj)
              exact (not_lt_of_ge h1 h2).elim

/-- Cartesian-tree ancestor characterization: for distinct keys `j ≠ i`, `j` is a proper ancestor
of `i` in `permCMT hashFn σ` iff `j` achieves the maximum priority over the closed interval
`[min i j, max i j]`. -/
theorem isProperAncestor_permCMT_iff {n : ℕ} (hashFn : Fin n → H → H → H)
    (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hne : j ≠ i) :
    IsProperAncestor j i (permCMT hashFn σ) ↔
      ∀ m ∈ Finset.Icc (min i j) (max i j), σ m ≤ σ j := by
  refine isProperAncestor_iff_max_on_interval_aux (valid_permCMT hashFn σ) ?_ ?_ ?_ hne
  · intro _ _ _ _ m _ _
    simp
  · simp
  · simp

private theorem card_perm_argmax {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) :
    S.card * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ m ∈ S, σ m ≤ σ j)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  let fiber : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun x ↦ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ m ∈ S, σ m ≤ σ x)
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n)) fiber := by
    intro x hx y hy hxy
    change Disjoint (fiber x) (fiber y)
    rw [Finset.disjoint_left]
    intro σ hσx hσy
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσx hσy
    exact hxy (σ.injective (le_antisymm (hσy x hx) (hσx y hy)))
  have hcover : S.biUnion fiber = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image S (fun m ↦ σ m) ⟨j, hj⟩
    exact ⟨x, hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩⟩
  have heq_card : ∀ x ∈ S, (fiber x).card = (fiber j).card := by
    intro x hx
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap x j) ?_ ?_ ?_
    · intro σ hσ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro m hm
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hswap_mem : Equiv.swap x j m ∈ S := by
        by_cases hmx : m = x
        · subst hmx; simpa using hj
        · by_cases hmj : m = j
          · subst hmj; simpa using hx
          · rw [Equiv.swap_apply_of_ne_of_ne hmx hmj]; exact hm
      exact hσ _ hswap_mem
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * Equiv.swap x j, ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        intro m hm
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have hswap_mem : Equiv.swap x j m ∈ S := by
          by_cases hmx : m = x
          · subst hmx; simpa using hj
          · by_cases hmj : m = j
            · subst hmj; simpa using hx
            · rw [Equiv.swap_apply_of_ne_of_ne hmx hmj]; exact hm
        exact hτ _ hswap_mem
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  calc
    S.card * (fiber j).card = ∑ _x ∈ S, (fiber j).card := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ x ∈ S, (fiber x).card := Finset.sum_congr rfl fun x hx ↦ (heq_card x hx).symm
    _ = (S.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Equiv.Perm (Fin n)) := by rw [hcover, Finset.card_univ]

/-- Expected search-path depth of key `i : Fin n` in `permCMT hashFn σ` over a uniformly random
priority ranking `σ : Equiv.Perm (Fin n)`. -/
noncomputable def expectedDepth {n : ℕ} (hashFn : Fin n → H → H → H) (i : Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (depth i (permCMT hashFn σ) : ℝ)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- Expected search visit count (`SearchTree.searchVisits`) of key `i : Fin n` over uniform
priority rankings. -/
noncomputable def expectedSearchVisits {n : ℕ} (hashFn : Fin n → H → H → H) (i : Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (searchVisits i (permCMT hashFn σ) : ℝ)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- Expected scalar size (`proofSize`) of the generated inclusion proof for key `i : Fin n` over
uniform priority rankings. -/
noncomputable def expectedInclusionProofSize {n : ℕ} (hashFn : Fin n → H → H → H)
    (i : Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n),
    (((generateInclusionProof i (permCMT hashFn σ)).elim 0 proofSize : ℕ) : ℝ)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

private theorem sum_inv_left_eq_harmonic {n : ℕ} (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        ((Finset.Icc j i).card : ℝ)⁻¹ = (harmonic (i.val + 1) : ℝ) - 1 := by
  have hharm : (harmonic (i.val + 1) : ℝ) = ∑ d ∈ Finset.Icc 1 (i.val + 1), (d : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hharm]
  have hsplit : ∑ d ∈ Finset.Icc 1 (i.val + 1), (d : ℝ)⁻¹ =
      (1 : ℝ) + ∑ d ∈ Finset.Icc 2 (i.val + 1), (d : ℝ)⁻¹ := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 (i.val + 1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : (Finset.Icc 1 (i.val + 1)).erase 1 = Finset.Icc 2 (i.val + 1) := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [herase]
    norm_num
  rw [hsplit, add_sub_cancel_left]
  refine Finset.sum_bij (fun j _ ↦ i.val - j.val + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj₁ hj₂
    exact Fin.ext (by omega)
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    refine ⟨⟨i.val + 1 - d, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · dsimp only
      omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    congr 1
    have hcard : (Finset.Icc j i).card = i.val - j.val + 1 := by
      rw [Fin.card_Icc]
      omega
    exact_mod_cast hcard

private theorem sum_inv_right_eq_harmonic {n : ℕ} (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        ((Finset.Icc i j).card : ℝ)⁻¹ = (harmonic (n - i.val) : ℝ) - 1 := by
  have hharm : (harmonic (n - i.val) : ℝ) = ∑ d ∈ Finset.Icc 1 (n - i.val), (d : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hharm]
  have hsplit : ∑ d ∈ Finset.Icc 1 (n - i.val), (d : ℝ)⁻¹ =
      (1 : ℝ) + ∑ d ∈ Finset.Icc 2 (n - i.val), (d : ℝ)⁻¹ := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 (n - i.val) := by
      simp only [Finset.mem_Icc, le_refl, true_and]
      omega
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : (Finset.Icc 1 (n - i.val)).erase 1 = Finset.Icc 2 (n - i.val) := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [herase]
    norm_num
  rw [hsplit, add_sub_cancel_left]
  refine Finset.sum_bij (fun j _ ↦ j.val - i.val + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj₁ hj₂
    exact Fin.ext (by omega)
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    refine ⟨⟨i.val + d - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · dsimp only
      omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    congr 1
    have hcard : (Finset.Icc i j).card = j.val - i.val + 1 := by
      rw [Fin.card_Icc]
      omega
    exact_mod_cast hcard

/-- Exact Seidel–Aragon expected depth identity for Cartesian Merkle Trees: under a uniformly
random priority permutation `σ : Equiv.Perm (Fin n)`, the expected depth of key `i : Fin n`
equals `H_{i + 1} + H_{n - i} - 2`. -/
theorem expectedDepth_eq_harmonic {n : ℕ} (hashFn : Fin n → H → H → H) (i : Fin n) :
    expectedDepth hashFn i = (harmonic (i.val + 1) : ℝ) + (harmonic (n - i.val) : ℝ) - 2 := by
  classical
  unfold expectedDepth
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hsum_eq :
      ∑ σ : Equiv.Perm (Fin n), (depth i (permCMT hashFn σ) : ℝ) =
        ∑ j ∈ Finset.univ.erase i,
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
            ∀ m ∈ Finset.Icc (min i j) (max i j), σ m ≤ σ j)).card : ℝ) := by
    have h1 : ∀ σ : Equiv.Perm (Fin n),
        (depth i (permCMT hashFn σ) : ℝ) =
          ∑ j ∈ Finset.univ.erase i,
            if IsProperAncestor j i (permCMT hashFn σ) then (1 : ℝ) else 0 := by
      intro σ
      rw [depth_eq_card_ancestors (valid_permCMT hashFn σ).ordered i (by simp)]
      have hsub :
          Finset.univ.filter (fun j : Fin n ↦ IsProperAncestor j i (permCMT hashFn σ)) =
            (Finset.univ.erase i).filter
              (fun j : Fin n ↦ IsProperAncestor j i (permCMT hashFn σ)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun h ↦ ⟨isProperAncestor_ne h, h⟩, And.right⟩
      rw [hsub, Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hiff : ∀ σ : Equiv.Perm (Fin n),
        IsProperAncestor j i (permCMT hashFn σ) ↔
          ∀ m ∈ Finset.Icc (min i j) (max i j), σ m ≤ σ j :=
      fun σ ↦ isProperAncestor_permCMT_iff hashFn σ hne
    simp_rw [hiff, Finset.sum_boole]
  rw [hsum_eq, Finset.sum_div]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ∀ m ∈ Finset.Icc (min i j) (max i j), σ m ≤ σ j)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ((Finset.Icc (min i j) (max i j)).card : ℝ)⁻¹ := by
    intro j _
    have hj_mem : j ∈ Finset.Icc (min i j) (max i j) :=
      Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩
    have hsym := card_perm_argmax (S := Finset.Icc (min i j) (max i j)) hj_mem
    have hS_pos : (0 : ℝ) < ((Finset.Icc (min i j) (max i j)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨j, hj_mem⟩
    have hsymR : ((Finset.Icc (min i j) (max i j)).card : ℝ) *
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          ∀ m ∈ Finset.Icc (min i j) (max i j), σ m ≤ σ j)).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      exact_mod_cast hsym
    rw [div_eq_iff hcard_pos.ne', ← hsymR, inv_mul_cancel_left₀ hS_pos.ne']
  rw [Finset.sum_congr rfl hterm]
  have hpart : Finset.univ.erase i =
      Finset.univ.filter (fun j : Fin n ↦ j < i) ∪ Finset.univ.filter (fun j : Fin n ↦ i < j) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin n ↦ j < i))
      (Finset.univ.filter (fun j : Fin n ↦ i < j)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact lt_asymm hj1 hj2
  rw [hpart, Finset.sum_union hdisj]
  have hl : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      ((Finset.Icc (min i j) (max i j)).card : ℝ)⁻¹ = (harmonic (i.val + 1) : ℝ) - 1 := by
    rw [← sum_inv_left_eq_harmonic i]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [min_eq_right hj.le, max_eq_left hj.le]
  have hr : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      ((Finset.Icc (min i j) (max i j)).card : ℝ)⁻¹ = (harmonic (n - i.val) : ℝ) - 1 := by
    rw [← sum_inv_right_eq_harmonic i]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [min_eq_left hj.le, max_eq_right hj.le]
  rw [hl, hr]
  ring

private theorem harmonic_mono {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x _ _
    positivity

/-- Expected `O(log n)` depth bound (`main.tex:55, 65`): for every key `i : Fin n`, the expected
depth in a CMT with uniformly random priority ranking is at most `2 * Real.log n`. -/
theorem expectedDepth_le_two_mul_log {n : ℕ} (hashFn : Fin n → H → H → H) (i : Fin n) :
    expectedDepth hashFn i ≤ 2 * Real.log n := by
  rw [expectedDepth_eq_harmonic]
  have h1 : (harmonic (i.val + 1) : ℝ) ≤ (harmonic n : ℝ) := harmonic_mono (by omega)
  have h2 : (harmonic (n - i.val) : ℝ) ≤ (harmonic n : ℝ) := harmonic_mono (by omega)
  have h3 : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
  linarith

/-- Expected search-visit complexity (`SearchTree.searchVisits`) is at most `2 * Real.log n + 1`. -/
theorem expectedSearchVisits_le_two_mul_log_add_one {n : ℕ} (hashFn : Fin n → H → H → H)
    (i : Fin n) :
    expectedSearchVisits hashFn i ≤ 2 * Real.log n + 1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hrel : expectedSearchVisits hashFn i = expectedDepth hashFn i + 1 := by
    unfold expectedSearchVisits expectedDepth
    have hstep : ∀ σ : Equiv.Perm (Fin n),
        (searchVisits i (permCMT hashFn σ) : ℝ) = (depth i (permCMT hashFn σ) : ℝ) + 1 := by
      intro σ
      have h := depth_add_one_eq_searchVisits (valid_permCMT hashFn σ).ordered
        (k := i) (by simp)
      exact_mod_cast h.symm
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      add_div, div_self hcard_pos.ne']
  rw [hrel]
  linarith [expectedDepth_le_two_mul_log hashFn i]

/-- Expected inclusion proof size (`proofSize` of `generateInclusionProof`) is at most
`4 * Real.log n + 2` (`main.tex:55, 65`). -/
theorem expectedInclusionProofSize_le_four_mul_log_add_two {n : ℕ} (hashFn : Fin n → H → H → H)
    (i : Fin n) :
    expectedInclusionProofSize hashFn i ≤ 4 * Real.log n + 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hrel : expectedInclusionProofSize hashFn i = 2 * expectedDepth hashFn i + 2 := by
    unfold expectedInclusionProofSize expectedDepth
    have hstep : ∀ σ : Equiv.Perm (Fin n),
        (((generateInclusionProof i (permCMT hashFn σ)).elim 0 proofSize : ℕ) : ℝ) =
          2 * (depth i (permCMT hashFn σ) : ℝ) + 2 := by
      intro σ
      have hv := valid_permCMT hashFn σ
      obtain ⟨pf, hgen, _, hlen, _, _⟩ :=
        verifyProof_generateInclusionProof hv.ordered hv.merkleConsistent (k := i) (by simp)
      rw [hgen, Option.elim_some, proofSize_eq, hlen]
      push_cast
      rfl
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hcard_pos.ne']
  rw [hrel]
  linarith [expectedDepth_le_two_mul_log hashFn i]

end ExpectedDepth

end Papers.arxiv_2504_10944

end
