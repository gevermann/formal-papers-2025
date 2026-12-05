module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04547.NormalFormReduction
public import Papers.arxiv_2505_04547.DecoratedTrees

/-!
# Left-Comb Peeling Bijection and Decorated-Tree Flow Expansions

Formalizes the structural decorated-tree bijection and combinatorial tree-sum identities used in
the proof of Theorem 1 (`\label{main_theorem}`, `Birkhoff_paper.tex:1831-1981`) of Jacob
Armstrong-Goodall and Yvain Bruned, *Birkhoff normal form via decorated trees*
(`arXiv:2505.04547v1`), under standard Lean axioms.

## Main declarations

* `peelRightOfDeg`: decomposes a tree by peeling equal-degree right branches along the left
  `∘`-spine.
* `targetTrees`, `srcPairs`: combined target tree set `𝒯_∘^{q+1} ∪ 𝒯_∘^{q+1,ℓ}` and its
  normalized source `(T₀, p)` stems for `3 ≤ q`.
* `treeSum_targetTrees_base_eq`: base-step (`m = 1`, `3 ≤ ℓ`) identification of the truncated
  degree-`≥ 6` flow composition `(H ∘ F₁)^ℓ` with `treeSum d N (targetTrees 2 ℓ)`.
* `treeSum_targetTrees_eq`: inductive-step (`3 ≤ q`, `q + 1 ≤ ℓ`) identification of
  `treeSum d N (targetTrees q ℓ)` with the truncated iterated Poisson bracket sum along
  `treeSum d N (treesNonResEq q)`.

## Source correspondence

* Section 4, Theorem (`\label{main_theorem}`, `Birkhoff_paper.tex:1832-1981`) —
  `peelRightOfDeg`, `treeSum_targetTrees_base_eq`, `treeSum_targetTrees_eq`.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators

/-! ### Part 1: Left-Comb Peeling Decomposition -/

/-- Peels maximal right subtrees of degree `s` along the left `∘`-branch spine of a tree. -/
def peelRightOfDeg (s : ℕ) : DecoratedTree → DecoratedTree × List DecoratedTree
  | .branch .circ L R =>
    if treeDeg R = s then
      let p := peelRightOfDeg s L
      (p.1, p.2 ++ [R])
    else (.branch .circ L R, [])
  | T => (T, [])

@[simp] theorem peelRightOfDeg_leaf (s : ℕ) (d : NodeDecoration) :
    peelRightOfDeg s (.leaf d) = (.leaf d, []) := by rfl
@[simp] theorem peelRightOfDeg_branch_n (s : ℕ) (L R : DecoratedTree) :
    peelRightOfDeg s (.branch .n L R) = (.branch .n L R, []) := by rfl
@[simp] theorem peelRightOfDeg_branch_r (s : ℕ) (L R : DecoratedTree) :
    peelRightOfDeg s (.branch .r L R) = (.branch .r L R, []) := by rfl
@[simp] theorem peelRightOfDeg_branch_k (s : ℕ) (L R : DecoratedTree) :
    peelRightOfDeg s (.branch .k L R) = (.branch .k L R, []) := by rfl
@[simp] theorem peelRightOfDeg_branch_circ (s : ℕ) (L R : DecoratedTree) :
    peelRightOfDeg s (.branch .circ L R) =
      if treeDeg R = s then ((peelRightOfDeg s L).1, (peelRightOfDeg s L).2 ++ [R])
      else (.branch .circ L R, []) := by rfl

/-- Reassembling the peeled stem and right-branch list via `combTree` recovers the original tree. -/
theorem combTree_peelRightOfDeg (s : ℕ) (T : DecoratedTree) :
    combTree (peelRightOfDeg s T).1 (peelRightOfDeg s T).2 = T := by
  induction T with
  | leaf _ => simp
  | branch d L R ihL _ =>
    cases d
    · rw [peelRightOfDeg_branch_circ]; split_ifs with hR
      · dsimp only; rw [combTree_concat, ihL]
      · simp
    all_goals simp

/-- Every right subtree peeled by `peelRightOfDeg s` has polynomial degree `s`. -/
theorem treeDeg_mem_peelRightOfDeg (s : ℕ) (T : DecoratedTree) :
    ∀ B ∈ (peelRightOfDeg s T).2, treeDeg B = s := by
  induction T with
  | leaf _ => simp
  | branch d L R ihL _ =>
    cases d
    · rw [peelRightOfDeg_branch_circ]; split_ifs with hR
      · dsimp only; intro B hB; rcases List.mem_append.mp hB with hB | hB
        · exact ihL B hB
        · rw [List.mem_singleton.mp hB]; exact hR
      · simp
    all_goals simp

/-- The peeled stem has no remaining outer `∘`-branch whose right child has degree `s`. -/
theorem peelRightOfDeg_fst_not_branch_circ (s : ℕ) (T : DecoratedTree) :
    ¬ ∃ U V, (peelRightOfDeg s T).1 = .branch .circ U V ∧ treeDeg V = s := by
  induction T with
  | leaf _ => rintro ⟨_, _, h, _⟩; cases h
  | branch d L R ihL _ =>
    cases d
    · rw [peelRightOfDeg_branch_circ]; split_ifs with hR
      · exact ihL
      · rintro ⟨U, V, heq, hV⟩; cases heq; exact hR hV
    all_goals rintro ⟨_, _, h, _⟩; cases h

/-- Left-inverse property of `peelRightOfDeg` on normalized left-comb decompositions. -/
theorem peelRightOfDeg_combTree {s : ℕ} {T₀ : DecoratedTree} {Bs : List DecoratedTree}
    (hBs : ∀ B ∈ Bs, treeDeg B = s) (hT₀ : ¬ ∃ U V, T₀ = .branch .circ U V ∧ treeDeg V = s) :
    peelRightOfDeg s (combTree T₀ Bs) = (T₀, Bs) := by
  induction Bs using List.reverseRecOn with
  | nil =>
    rw [combTree_nil]
    cases T₀ with
    | leaf _ => rfl
    | branch d U V =>
      cases d
      · rw [peelRightOfDeg_branch_circ, ite_eq_right_iff.mpr fun h ↦ absurd ⟨U, V, rfl, h⟩ hT₀]
      all_goals rfl
  | append_singleton Bs B ih =>
    have hBs' : ∀ X ∈ Bs, treeDeg X = s := fun X hX ↦ hBs X (List.mem_append_left _ hX)
    have hB : treeDeg B = s := hBs B (List.mem_append_right _ (List.mem_singleton_self B))
    rw [combTree_concat, peelRightOfDeg_branch_circ, ite_eq_left_iff.mpr fun h ↦ absurd hB h,
      ih hBs']

private lemma four_le_treeDeg_of_valid_ne {U : DecoratedTree} (hv : IsSubtreeValid U)
    (hne : U ≠ .leaf .k) : 4 ≤ treeDeg U := by
  induction U with
  | leaf d => cases d <;> simp_all
  | branch d U₁ U₂ _ ih₂ =>
    rw [isSubtreeValid_branch] at hv
    have := ih₂ hv.2.2.2.2.2.2.2 (fun h ↦ by subst h; simp at hv)
    have := two_le_treeDeg U₁; rw [treeDeg_branch]; omega

private lemma noLargeNBranch_of_isAdmissible_treeDeg_le {m : ℕ} {T : DecoratedTree}
    (hT : IsAdmissibleTree T) (hnc : rootDec T ≠ .n) (hdeg : treeDeg T ≤ 2 * m) :
    NoLargeNBranch m T := by
  rw [isAdmissibleTree_iff] at hT
  cases T with
  | leaf _ => exact noLargeNBranch_leaf m _
  | branch d L R =>
    have hv := (isSubtreeValid_branch d L R).mp hT.2.2
    have hdn : d ≠ .n := fun h ↦ hnc (by subst h; simp)
    have hL : 4 ≤ treeDeg L := four_le_treeDeg_of_valid_ne hv.2.2.2.2.2.2.1
      (fun h ↦ hT.2.1 d R (h ▸ rfl))
    have hR : 4 ≤ treeDeg R := four_le_treeDeg_of_valid_ne hv.2.2.2.2.2.2.2
      (fun h ↦ by subst h; simp at hv)
    rw [treeDeg_branch] at hdeg
    exact (noLargeNBranch_branch m d L R).mpr ⟨fun h ↦ absurd h hdn,
      noLargeNBranch_of_treeDeg_lt (by omega), noLargeNBranch_of_treeDeg_lt (by omega)⟩

private lemma noLargeNBranch_of_spine_lt {m : ℕ} {T : DecoratedTree} (hv : IsSubtreeValid T)
    (hnc : rootDec T ≠ .n) (hR : ∀ d L R, T = .branch d L R → treeDeg R < 2 * m)
    (hr : rootDec T = .r → treeDeg T < 2 * m) : NoLargeNBranch m T := by
  induction T with
  | leaf _ => exact noLargeNBranch_leaf m _
  | branch d L R ihL _ =>
    have hvb := (isSubtreeValid_branch d L R).mp hv
    have hdn : d ≠ .n := fun h ↦ hnc (by subst h; simp)
    have hRlt := hR d L R rfl
    have hLno : NoLargeNBranch m L := by
      refine ihL hvb.2.2.2.2.2.2.1 hvb.2.2.1 ?_ (fun h ↦ lt_trans (hvb.2.2.2.2.2.1 h) hRlt)
      intro j U V hL
      by_cases hjc : j = .circ
      · subst hjc
        have hlc : rootDec L = .circ := by rw [hL, rootDec_branch]
        exact lt_of_le_of_lt ((hvb.2.2.2.2.1 hlc).2 .circ U V hL) hRlt
      · have hjr : rootDec L = .r := by
          have hnjk : j ≠ .k := by
            rw [hL] at hvb; exact ((isSubtreeValid_branch j U V).mp hvb.2.2.2.2.2.2.1).1
          have hnjn : rootDec L ≠ .n := hvb.2.2.1
          rw [hL, rootDec_branch] at hnjn ⊢; cases j <;> simp_all
        have hltL : treeDeg L < 2 * m := lt_trans (hvb.2.2.2.2.2.1 hjr) hRlt
        rw [hL, treeDeg_branch] at hltL
        have := two_le_treeDeg U; omega
    exact (noLargeNBranch_branch m d L R).mpr ⟨fun h ↦ absurd h hdn, hLno,
      noLargeNBranch_of_treeDeg_lt hRlt⟩

private lemma two_le_peel_length_of_leaf_k {q : ℕ} {T : DecoratedTree} (hT : IsAdmissibleTree T)
    (hpk : (peelRightOfDeg (2 * q) T).1 = .leaf .k) :
    2 ≤ (peelRightOfDeg (2 * q) T).2.length := by
  have heq := (combTree_peelRightOfDeg (2 * q) T).symm
  rw [hpk] at heq
  rcases hBs : (peelRightOfDeg (2 * q) T).2 with _ | ⟨B₁, _ | ⟨B₂, Bs'⟩⟩
  · rw [hBs, combTree_nil] at heq; exact absurd heq ((isAdmissibleTree_iff T).mp hT).1
  · rw [hBs, combTree_cons, combTree_nil] at heq
    exact absurd heq (((isAdmissibleTree_iff T).mp hT).2.1 .circ B₁)
  · simp

private lemma peelRightOfDeg_valid_subtrees {s : ℕ} {T : DecoratedTree} (hv : IsSubtreeValid T) :
    IsSubtreeValid (peelRightOfDeg s T).1 ∧
      ∀ B ∈ (peelRightOfDeg s T).2, IsSubtreeValid B ∧ rootDec B = .n := by
  induction T with
  | leaf _ => simp [hv]
  | branch d L R ihL _ =>
    have hvb := (isSubtreeValid_branch d L R).mp hv
    cases d
    · rw [peelRightOfDeg_branch_circ]; split_ifs with hR
      · obtain ⟨ih₁, ih₂⟩ := ihL hvb.2.2.2.2.2.2.1
        refine ⟨ih₁, fun B hB ↦ ?_⟩
        rcases List.mem_append.mp hB with hB | hB
        · exact ih₂ B hB
        · rw [List.mem_singleton.mp hB]; exact ⟨hvb.2.2.2.2.2.2.2, hvb.2.1⟩
      · exact ⟨hv, by simp⟩
    all_goals exact ⟨hv, by simp⟩

private lemma peelRightOfDeg_root_of_nonempty {s : ℕ} {T : DecoratedTree}
    (hv : IsSubtreeValid T) (hne : (peelRightOfDeg s T).2 ≠ []) :
    let T₀ := (peelRightOfDeg s T).1
    rootDec T₀ ≠ .n ∧
      (rootDec T₀ = .circ → s ≤ treeDeg T₀ ∧
        ∀ j U V, T₀ = .branch j U V → treeDeg V ≤ s) ∧
      (rootDec T₀ = .r → treeDeg T₀ < s) := by
  induction T with
  | leaf _ => simp at hne
  | branch d L R ihL _ =>
    have hvb := (isSubtreeValid_branch d L R).mp hv
    cases d
    · rw [peelRightOfDeg_branch_circ] at hne ⊢
      split_ifs at hne ⊢ with hR
      · dsimp only
        by_cases hL : (peelRightOfDeg s L).2 = []
        · have heqL : L = (peelRightOfDeg s L).1 := by
            have h := (combTree_peelRightOfDeg s L).symm; rwa [hL, combTree_nil] at h
          rw [← heqL]
          refine ⟨hvb.2.2.1, fun hc ↦ ?_, fun hr ↦ ?_⟩
          · rw [← hR]; exact hvb.2.2.2.2.1 hc
          · rw [← hR]; exact hvb.2.2.2.2.2.1 hr
        · exact ihL hvb.2.2.2.2.2.2.1 hL
      · simp at hne
    all_goals simp at hne

/-! ### Part 2: Target Tree Spaces and Base Case `m = 1` -/

/-- Combined target tree set `𝒯_∘^{q+1} ∪ 𝒯_∘^{q+1, ℓ}` at step `q ≥ 2`. -/
def targetTrees (q ℓ : ℕ) : Finset DecoratedTree :=
  treesCircleEq (q + 1) ∪ treesCircleRange (q + 1) ℓ

/-- Disjointness of `𝒯_∘^{q+1}` and `𝒯_∘^{q+1, ℓ}`. -/
theorem disjoint_treesCircleEq_treesCircleRange (q ℓ : ℕ) :
    Disjoint (treesCircleEq (q + 1)) (treesCircleRange (q + 1) ℓ) := by
  refine Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_
  have heq := (mem_treesCircleEq_iff.mp h1).2.2
  have hgt := (mem_treesCircleRange_iff.mp h2).2.2.1
  omega

/-- Membership characterization for `targetTrees q ℓ` when `q + 1 ≤ ℓ`. -/
theorem mem_targetTrees_iff {q ℓ : ℕ} (hℓ : q + 1 ≤ ℓ) {T : DecoratedTree} :
    T ∈ targetTrees q ℓ ↔
      IsAdmissibleTree T ∧ rootDec T = .circ ∧ 2 * (q + 1) ≤ treeDeg T ∧
        treeDeg T ≤ 2 * ℓ ∧ NoLargeNBranch (q + 1) T := by
  simp only [targetTrees, Finset.mem_union, mem_treesCircleEq_iff, mem_treesCircleRange_iff]
  refine ⟨?_, fun ⟨hAdm, hc, hge, hle, hno⟩ ↦ ?_⟩
  · rintro (⟨hAdm, hc, heq⟩ | ⟨hAdm, hc, hgt, hle, hno⟩)
    · exact ⟨hAdm, hc, heq.ge, by omega,
        noLargeNBranch_of_isAdmissible_treeDeg_le hAdm (by rw [hc]; decide) heq.le⟩
    · exact ⟨hAdm, hc, hgt.le, hle, hno⟩
  · rcases eq_or_lt_of_le hge with heq | hgt
    · exact Or.inl ⟨hAdm, hc, heq.symm⟩
    · exact Or.inr ⟨hAdm, hc, hgt, hle, hno⟩

private lemma eq_leaf_n_of_rootDec_n_noLarge3 {B : DecoratedTree} (hv : IsSubtreeValid B)
    (hr : rootDec B = .n) (hno : NoLargeNBranch 3 B) : B = .leaf .n := by
  cases B with
  | leaf d => rw [rootDec_leaf] at hr; subst hr; rfl
  | branch d L R =>
    rw [rootDec_branch] at hr; subst hr
    have hvb := (isSubtreeValid_branch .n L R).mp hv
    have hL : 4 ≤ treeDeg L := four_le_treeDeg_of_valid_ne hvb.2.2.2.2.2.2.1
      (fun h ↦ by have := hvb.2.2.2.1 h; cases this)
    have hR : 4 ≤ treeDeg R := four_le_treeDeg_of_valid_ne hvb.2.2.2.2.2.2.2
      (fun h ↦ by rw [h, rootDec_leaf] at hvb; cases hvb.2.1)
    have hlt := ((noLargeNBranch_branch 3 .n L R).mp hno).1 rfl
    omega

private lemma treesCircleRange_three_structure {ℓ : ℕ} {T : DecoratedTree}
    (hT : T ∈ treesCircleRange 3 ℓ) :
    (∃ p ∈ Finset.Icc 3 (ℓ - 1), T = combTree (.leaf .k) (List.replicate p (.leaf .n))) ∨
      (∃ p ∈ Finset.Icc 2 (ℓ - 2), T = combTree (.leaf .circ) (List.replicate p (.leaf .n))) := by
  obtain ⟨hAdm, hc, hgt, hle, hno⟩ := mem_treesCircleRange_iff.mp hT
  have hcomb : ∀ U, IsSubtreeValid U → rootDec U = .circ → 6 < treeDeg U → NoLargeNBranch 3 U →
      (∀ d B, U ≠ .branch d (.leaf .k) B) →
      (∃ p ≥ 3, U = combTree (.leaf .k) (List.replicate p (.leaf .n))) ∨
        (∃ p ≥ 2, U = combTree (.leaf .circ) (List.replicate p (.leaf .n))) := by
    intro U; induction U with
    | leaf d =>
      intro _ hc' hgt'; rw [rootDec_leaf] at hc'; subst hc'
      rw [treeDeg_leaf_circ] at hgt'; omega
    | branch d L R ihL _ =>
      intro hvU hcU hgtU hnoU hnok
      rw [rootDec_branch] at hcU; subst hcU
      have hvb := (isSubtreeValid_branch .circ L R).mp hvU
      have hnoB := (noLargeNBranch_branch 3 .circ L R).mp hnoU
      have hR_eq : R = .leaf .n :=
        eq_leaf_n_of_rootDec_n_noLarge3 hvb.2.2.2.2.2.2.2 hvb.2.1 hnoB.2.2
      subst hR_eq
      have hL_not_k : L ≠ .leaf .k := fun h ↦ hnok .circ (.leaf .n) (h ▸ rfl)
      have hL_not_r : rootDec L ≠ .r := fun h ↦ by
        have hlt := hvb.2.2.2.2.2.1 h
        have h4 := four_le_treeDeg_of_valid_ne hvb.2.2.2.2.2.2.1 hL_not_k
        rw [treeDeg_leaf_n] at hlt; omega
      rw [treeDeg_branch, treeDeg_leaf_n] at hgtU
      have hdegL_ge : 4 ≤ treeDeg L := four_le_treeDeg_of_valid_ne hvb.2.2.2.2.2.2.1 hL_not_k
      have hL_circ : rootDec L = .circ := by
        cases hdec : rootDec L <;> [rfl; exact absurd (by cases L <;> simp_all) hL_not_k;
          exact absurd hdec hvb.2.2.1; exact absurd hdec hL_not_r]
      rcases lt_or_eq_of_le hdegL_ge with hgtL | heqL
      · have hgtL' : 4 < treeDeg L := hgtL
        obtain ⟨k, hk⟩ := even_treeDeg L
        have h6 : 6 ≤ treeDeg L := by omega
        by_cases hL6 : treeDeg L = 6
        · cases L with
          | leaf d =>
            rw [rootDec_leaf] at hL_circ; subst hL_circ; rw [treeDeg_leaf_circ] at hL6; omega
          | branch dL L₁ L₂ =>
            rw [rootDec_branch] at hL_circ; subst hL_circ
            have hvbL := (isSubtreeValid_branch .circ L₁ L₂).mp hvb.2.2.2.2.2.2.1
            have hnoL := (noLargeNBranch_branch 3 .circ L₁ L₂).mp hnoB.2.1
            have hL₂_eq : L₂ = .leaf .n :=
              eq_leaf_n_of_rootDec_n_noLarge3 hvbL.2.2.2.2.2.2.2 hvbL.2.1 hnoL.2.2
            subst hL₂_eq
            rw [treeDeg_branch, treeDeg_leaf_n] at hL6
            cases L₁ with
            | leaf d₁ =>
              cases d₁
              · exact Or.inr ⟨2, le_refl 2, by simp [List.replicate_succ]⟩
              · rw [treeDeg_leaf_k] at hL6; omega
              · exact absurd (rootDec_leaf .n) hvbL.2.2.1
              · have := hvbL.2.2.2.2.2.1 (rootDec_leaf _)
                rw [treeDeg_leaf_r, treeDeg_leaf_n] at this; omega
            | branch d₁ U₁ U₂ =>
              obtain ⟨_, hU₂n, _, hk_d₁, _, _, hvU₁, hvU₂⟩ :=
                (isSubtreeValid_branch d₁ U₁ U₂).mp hvbL.2.2.2.2.2.2.1
              have hnoL2 := (noLargeNBranch_branch 3 d₁ U₁ U₂).mp hnoL.2.1
              have hU₁ : 2 ≤ treeDeg U₁ := two_le_treeDeg U₁
              have hU₂ : 4 ≤ treeDeg U₂ := four_le_treeDeg_of_valid_ne hvU₂
                (fun h ↦ by rw [h, rootDec_leaf] at hU₂n; cases hU₂n)
              rw [treeDeg_branch] at hL6
              have hU₁_eq : U₁ = .leaf .k := by
                by_contra hne
                have := four_le_treeDeg_of_valid_ne hvU₁ hne; omega
              subst hU₁_eq
              have hd₁ : d₁ = .circ := hk_d₁ rfl
              subst hd₁
              have hU₂_eq : U₂ = .leaf .n :=
                eq_leaf_n_of_rootDec_n_noLarge3 hvU₂ hU₂n hnoL2.2.2
              subst hU₂_eq
              exact Or.inl ⟨3, le_refl 3, by simp [List.replicate_succ]⟩
        · have hLno_k : ∀ j B, L ≠ .branch j (.leaf .k) B := fun j B hL ↦ by
            subst hL; rw [treeDeg_branch, treeDeg_leaf_k] at h6
            have hvbL := (isSubtreeValid_branch j (.leaf .k) B).mp hvb.2.2.2.2.2.2.1
            have hnoL := (noLargeNBranch_branch 3 j (.leaf .k) B).mp hnoB.2.1
            have hB : B = .leaf .n :=
              eq_leaf_n_of_rootDec_n_noLarge3 hvbL.2.2.2.2.2.2.2 hvbL.2.1 hnoL.2.2
            subst hB; rw [treeDeg_leaf_n] at h6; omega
          rcases ihL hvb.2.2.2.2.2.2.1 hL_circ (by omega) hnoB.2.1 hLno_k with
            ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · exact Or.inl ⟨p + 1, by omega, by rw [List.replicate_succ', combTree_concat]⟩
          · exact Or.inr ⟨p + 1, by omega, by rw [List.replicate_succ', combTree_concat]⟩
      · cases L with
        | leaf dL =>
          rw [rootDec_leaf] at hL_circ; subst hL_circ
          rw [treeDeg_leaf_circ] at hgtU; omega
        | branch dL L₁ L₂ =>
          rw [rootDec_branch] at hL_circ; subst hL_circ
          have hvbL := (isSubtreeValid_branch .circ L₁ L₂).mp hvb.2.2.2.2.2.2.1
          have hnoL := (noLargeNBranch_branch 3 .circ L₁ L₂).mp hnoB.2.1
          have hL₂_eq : L₂ = .leaf .n :=
            eq_leaf_n_of_rootDec_n_noLarge3 hvbL.2.2.2.2.2.2.2 hvbL.2.1 hnoL.2.2
          subst hL₂_eq
          rw [treeDeg_branch, treeDeg_leaf_n] at heqL
          have hL₁_eq : L₁ = .leaf .k := by
            by_contra hne
            have := four_le_treeDeg_of_valid_ne hvbL.2.2.2.2.2.2.1 hne; omega
          subst hL₁_eq
          exfalso; rw [treeDeg_branch, treeDeg_leaf_k, treeDeg_leaf_n] at hgtU; omega
  rcases hcomb T ((isAdmissibleTree_iff T).mp hAdm).2.2 hc hgt hno
      ((isAdmissibleTree_iff T).mp hAdm).2.1 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have hdeg : treeDeg (combTree (.leaf .k) (List.replicate p (.leaf .n))) = 2 + 2 * p := by
      rw [treeDeg_combTree (s := 4) (fun B hB ↦ by rw [List.eq_of_mem_replicate hB]; simp),
        treeDeg_leaf_k, List.length_replicate]; ring
    rw [hdeg] at hle
    exact Or.inl ⟨p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  · have hdeg : treeDeg (combTree (.leaf .circ) (List.replicate p (.leaf .n))) = 4 + 2 * p := by
      rw [treeDeg_combTree (s := 4) (fun B hB ↦ by rw [List.eq_of_mem_replicate hB]; simp),
        treeDeg_leaf_circ, List.length_replicate]; ring
    rw [hdeg] at hle
    exact Or.inr ⟨p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

private lemma isAdmissibleTree_combTree_leaf_k_replicate {p : ℕ} (hp : 2 ≤ p) :
    IsAdmissibleTree (combTree (.leaf .k) (List.replicate p (.leaf .n))) ∧
      rootDec (combTree (.leaf .k) (List.replicate p (.leaf .n))) = .circ ∧
      NoLargeNBranch 3 (combTree (.leaf .k) (List.replicate p (.leaf .n))) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  induction m with
  | zero =>
    have h0 : combTree (.leaf .k) (List.replicate 2 (.leaf .n)) =
        .branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n) := by
      simp [List.replicate_succ]
    rw [h0]
    refine ⟨?_, rootDec_branch _ _ _, (noLargeNBranch_branch 3 _ _ _).mpr
      ⟨(fun h ↦ by cases h), (noLargeNBranch_branch 3 _ _ _).mpr ⟨(fun h ↦ by cases h),
        noLargeNBranch_leaf 3 _, noLargeNBranch_leaf 3 _⟩, noLargeNBranch_leaf 3 _⟩⟩
    rw [isAdmissibleTree_iff]
    refine ⟨(by rintro ⟨⟩), (fun _ _ h ↦ by cases h), ?_⟩
    rw [isSubtreeValid_branch]
    refine ⟨by decide, rootDec_leaf _, (by rw [rootDec_branch]; decide), (fun h ↦ by cases h),
      fun _ ↦ ⟨by rw [treeDeg_leaf_n, treeDeg_branch, treeDeg_leaf_k, treeDeg_leaf_n],
        fun _ _ _ hU ↦ by cases hU; rw [treeDeg_leaf_n]⟩,
      (fun h ↦ by rw [rootDec_branch] at h; cases h), ?_, isSubtreeValid_leaf _⟩
    rw [isSubtreeValid_branch]
    simp [rootDec_leaf, treeDeg_leaf_k, treeDeg_leaf_n]
  | succ m ih =>
    obtain ⟨ihA, ihc, ihno⟩ := ih (by omega)
    rw [List.replicate_succ', combTree_concat]
    refine ⟨?_, rootDec_branch _ _ _, (noLargeNBranch_branch 3 .circ _ (.leaf .n)).mpr
      ⟨(fun h ↦ by cases h), ihno, noLargeNBranch_leaf 3 .n⟩⟩
    have hne_k : combTree (.leaf .k) (List.replicate (m + 2) (.leaf .n)) ≠ .leaf .k :=
      ((isAdmissibleTree_iff _).mp ihA).1
    rw [isAdmissibleTree_iff]
    refine ⟨(by rintro ⟨⟩), fun d B h ↦ absurd (DecoratedTree.branch.inj h).2.1 hne_k, ?_⟩
    rw [isSubtreeValid_branch]
    have hne_n : rootDec (combTree (.leaf .k) (List.replicate (m + 2) (.leaf .n))) ≠ .n := by
      rw [ihc]; decide
    have hne_r : rootDec (combTree (.leaf .k) (List.replicate (m + 2) (.leaf .n))) = .r →
        treeDeg (combTree (.leaf .k) (List.replicate (m + 2) (.leaf .n))) <
          treeDeg (.leaf .n) := fun h ↦ by rw [ihc] at h; cases h
    refine ⟨by decide, rootDec_leaf _, hne_n, fun h ↦ absurd h hne_k, ?_, hne_r,
      ((isAdmissibleTree_iff _).mp ihA).2.2, isSubtreeValid_leaf .n⟩
    intro _
    have h4 := four_le_treeDeg_of_isAdmissibleTree ihA
    refine ⟨by rw [treeDeg_leaf_n]; exact h4, fun j U V hU ↦ ?_⟩
    rw [List.replicate_succ', combTree_concat] at hU; cases hU; rw [treeDeg_leaf_n]

private lemma isAdmissibleTree_combTree_leaf_circ_replicate {p : ℕ} (hp : 1 ≤ p) :
    IsAdmissibleTree (combTree (.leaf .circ) (List.replicate p (.leaf .n))) ∧
      rootDec (combTree (.leaf .circ) (List.replicate p (.leaf .n))) = .circ ∧
      NoLargeNBranch 3 (combTree (.leaf .circ) (List.replicate p (.leaf .n))) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  induction m with
  | zero =>
    have h0 : combTree (.leaf .circ) (List.replicate 1 (.leaf .n)) =
        .branch .circ (.leaf .circ) (.leaf .n) := by
      simp [List.replicate_one]
    rw [h0]
    refine ⟨?_, rootDec_branch _ _ _, (noLargeNBranch_branch 3 _ _ _).mpr
      ⟨(fun h ↦ by cases h), noLargeNBranch_leaf 3 _, noLargeNBranch_leaf 3 _⟩⟩
    rw [isAdmissibleTree_iff]
    refine ⟨(by rintro ⟨⟩), (fun _ _ h ↦ by cases h), ?_⟩
    rw [isSubtreeValid_branch]
    simp [rootDec_leaf, treeDeg_leaf_circ, treeDeg_leaf_n]
  | succ m ih =>
    obtain ⟨ihA, ihc, ihno⟩ := ih (by omega)
    rw [List.replicate_succ', combTree_concat]
    refine ⟨?_, rootDec_branch _ _ _, (noLargeNBranch_branch 3 .circ _ (.leaf .n)).mpr
      ⟨(fun h ↦ by cases h), ihno, noLargeNBranch_leaf 3 .n⟩⟩
    have hne_k : combTree (.leaf .circ) (List.replicate (m + 1) (.leaf .n)) ≠ .leaf .k :=
      ((isAdmissibleTree_iff _).mp ihA).1
    rw [isAdmissibleTree_iff]
    refine ⟨(by rintro ⟨⟩), fun d B h ↦ absurd (DecoratedTree.branch.inj h).2.1 hne_k, ?_⟩
    rw [isSubtreeValid_branch]
    have hne_n : rootDec (combTree (.leaf .circ) (List.replicate (m + 1) (.leaf .n))) ≠ .n := by
      rw [ihc]; decide
    have hne_r : rootDec (combTree (.leaf .circ) (List.replicate (m + 1) (.leaf .n))) = .r →
        treeDeg (combTree (.leaf .circ) (List.replicate (m + 1) (.leaf .n))) <
          treeDeg (.leaf .n) := fun h ↦ by rw [ihc] at h; cases h
    refine ⟨by decide, rootDec_leaf _, hne_n, fun h ↦ absurd h hne_k, ?_, hne_r,
      ((isAdmissibleTree_iff _).mp ihA).2.2, isSubtreeValid_leaf .n⟩
    intro _
    have h4 := four_le_treeDeg_of_isAdmissibleTree ihA
    refine ⟨by rw [treeDeg_leaf_n]; exact h4, fun j U V hU ↦ ?_⟩
    rw [List.replicate_succ', combTree_concat] at hU; cases hU; rw [treeDeg_leaf_n]

private lemma term_combTree_leaf_k_replicate (d : ℕ) (N : ℝ) (p : ℕ) :
    (symmFactor (combTree (.leaf .k) (List.replicate p (.leaf .n))) : ℂ)⁻¹ •
      evalTree d N (combTree (.leaf .k) (List.replicate p (.leaf .n))) =
      (p.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket
        (nlsH0 d) (bnfGenerator d N 1) p := by
  have hBs : ∀ B ∈ List.replicate p (.leaf .n), treeDeg B = 4 := fun B hB ↦ by
    rw [List.eq_of_mem_replicate hB, treeDeg_leaf_n]
  have hT₀ : ¬ ∃ U V, DecoratedTree.leaf .k = .branch .circ U V ∧ treeDeg V = 4 := by
    rintro ⟨_, _, h, _⟩; cases h
  have hprop := prop_iterated_bracket d N hBs hT₀
  have hfold : ∀ (X : FourierSeries d) (k : ℕ),
      (List.replicate k (.leaf .n)).foldl
        (fun acc B ↦ fourierPoissonBracket acc ((symmFactor B : ℂ)⁻¹ • evalTree d N B)) X =
      iteratedBracket fourierPoissonBracket X (bnfGenerator d N 1) k := by
    intro X k
    induction k generalizing X with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, symmFactor_leaf, Nat.cast_one, inv_one, one_smul, evalTree_leaf_n,
        ← bnfGenerator_one_eq_nonResPhaseFilter, iteratedBracket_succ]
  rw [← hprop, List.length_replicate, hfold, symmFactor_leaf, Nat.cast_one, inv_one, one_smul,
    evalTree_leaf_k]

private lemma term_combTree_leaf_circ_replicate (d : ℕ) (N : ℝ) (p : ℕ) :
    (symmFactor (combTree (.leaf .circ) (List.replicate p (.leaf .n))) : ℂ)⁻¹ •
      evalTree d N (combTree (.leaf .circ) (List.replicate p (.leaf .n))) =
      (p.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket
        (nlsH1 d) (bnfGenerator d N 1) p := by
  have hBs : ∀ B ∈ List.replicate p (.leaf .n), treeDeg B = 4 := fun B hB ↦ by
    rw [List.eq_of_mem_replicate hB, treeDeg_leaf_n]
  have hT₀ : ¬ ∃ U V, DecoratedTree.leaf .circ = .branch .circ U V ∧ treeDeg V = 4 := by
    rintro ⟨_, _, h, _⟩; cases h
  have hprop := prop_iterated_bracket d N hBs hT₀
  have hfold : ∀ (X : FourierSeries d) (k : ℕ),
      (List.replicate k (.leaf .n)).foldl
        (fun acc B ↦ fourierPoissonBracket acc ((symmFactor B : ℂ)⁻¹ • evalTree d N B)) X =
      iteratedBracket fourierPoissonBracket X (bnfGenerator d N 1) k := by
    intro X k
    induction k generalizing X with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, symmFactor_leaf, Nat.cast_one, inv_one, one_smul, evalTree_leaf_n,
        ← bnfGenerator_one_eq_nonResPhaseFilter, iteratedBracket_succ]
  rw [← hprop, List.length_replicate, hfold, symmFactor_leaf, Nat.cast_one, inv_one, one_smul,
    evalTree_leaf_circ]

private lemma treeDeg_combTree_leaf_k_replicate (p : ℕ) :
    treeDeg (combTree (.leaf .k) (List.replicate p (.leaf .n))) = 2 + 2 * p := by
  rw [treeDeg_combTree (s := 4) (fun B hB ↦ by rw [List.eq_of_mem_replicate hB]; simp),
    treeDeg_leaf_k, List.length_replicate]; ring

private lemma treeDeg_combTree_leaf_circ_replicate (p : ℕ) :
    treeDeg (combTree (.leaf .circ) (List.replicate p (.leaf .n))) = 4 + 2 * p := by
  rw [treeDeg_combTree (s := 4) (fun B hB ↦ by rw [List.eq_of_mem_replicate hB]; simp),
    treeDeg_leaf_circ, List.length_replicate]; ring

/-- Base-step (`m = 1`, `3 ≤ ℓ`) identification of `treeSum d N (targetTrees 2 ℓ)` with the
degree-`≥ 6` truncated Lie-series terms of `(H ∘ F₁)^ℓ`. -/
theorem treeSum_targetTrees_base_eq (d : ℕ) (N : ℝ) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    treeSum d N (targetTrees 2 ℓ) =
      (∑ p ∈ Finset.Icc 2 (ℓ - 1),
        (p.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket
          (nlsH0 d) (bnfGenerator d N 1) p) +
      (∑ p ∈ Finset.Icc 1 (ℓ - 2),
        (p.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket
          (nlsH1 d) (bnfGenerator d N 1) p) := by
  classical
  let fK : ℕ → DecoratedTree := fun p ↦ combTree (.leaf .k) (List.replicate p (.leaf .n))
  let fC : ℕ → DecoratedTree := fun p ↦ combTree (.leaf .circ) (List.replicate p (.leaf .n))
  have hfK_inj : ∀ p₁ p₂, fK p₁ = fK p₂ → p₁ = p₂ := fun p₁ p₂ h ↦ by
    have hd := congrArg treeDeg h
    simp only [fK, treeDeg_combTree_leaf_k_replicate] at hd; omega
  have hfC_inj : ∀ p₁ p₂, fC p₁ = fC p₂ → p₁ = p₂ := fun p₁ p₂ h ↦ by
    have hd := congrArg treeDeg h
    simp only [fC, treeDeg_combTree_leaf_circ_replicate] at hd; omega
  have hfKC_disj : Disjoint ((Finset.Icc 2 (ℓ - 1)).image fK)
      ((Finset.Icc 1 (ℓ - 2)).image fC) := by
    refine Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h2
    have hp := congrArg Prod.fst (peelRightOfDeg_combTree (s := 4)
      (fun B hB ↦ by rw [List.eq_of_mem_replicate hB, treeDeg_leaf_n])
      (by rintro ⟨_, _, h, _⟩; cases h) (Bs := List.replicate p (.leaf .n)) (T₀ := .leaf .k))
    have hq' := congrArg Prod.fst (peelRightOfDeg_combTree (s := 4)
      (fun B hB ↦ by rw [List.eq_of_mem_replicate hB, treeDeg_leaf_n])
      (by rintro ⟨_, _, h, _⟩; cases h) (Bs := List.replicate q (.leaf .n)) (T₀ := .leaf .circ))
    dsimp only [fK] at hp; dsimp only [fC] at hq'
    change (peelRightOfDeg 4 (fC q)).1 = .leaf .circ at hq'
    rw [hq, hp] at hq'; cases hq'
  have hEx : exampleTreeT = fC 1 := by
    have hmem : fC 1 ∈ treesCircleEq 3 := by
      have ⟨hA, hc, _⟩ := isAdmissibleTree_combTree_leaf_circ_replicate (p := 1) (le_refl 1)
      exact mem_treesCircleEq_iff.mpr ⟨hA, hc, by
        dsimp only [fC]; rw [treeDeg_combTree_leaf_circ_replicate]⟩
    rw [treesCircleEq_three, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact h.symm
    · exfalso
      have hfst := congrArg (fun T ↦ (peelRightOfDeg 4 T).1) h
      have h1 : (peelRightOfDeg 4 (fC 1)).1 = .leaf .circ := by
        dsimp only [fC]; rw [peelRightOfDeg_combTree (s := 4)
          (fun B hB ↦ by rw [List.eq_of_mem_replicate hB, treeDeg_leaf_n])
          (by rintro ⟨_, _, h0, _⟩; cases h0)]
      have h2 : (peelRightOfDeg 4
          (.branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n))).1 = .leaf .k := by
        simp [peelRightOfDeg_branch_circ, peelRightOfDeg_leaf, treeDeg_leaf_n]
      rw [h1, h2] at hfst; cases hfst
  have hset : targetTrees 2 ℓ =
      (Finset.Icc 2 (ℓ - 1)).image fK ∪ (Finset.Icc 1 (ℓ - 2)).image fC := by
    ext T; simp only [targetTrees, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (hEq | hRng)
      · rw [treesCircleEq_three, Finset.mem_insert, Finset.mem_singleton] at hEq
        rcases hEq with rfl | rfl
        · exact Or.inr ⟨1, ⟨by omega, by omega⟩, hEx.symm⟩
        · exact Or.inl ⟨2, ⟨by omega, by omega⟩, by simp [fK, List.replicate_succ]⟩
      · rcases treesCircleRange_three_structure hRng with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · rw [Finset.mem_Icc] at hp; exact Or.inl ⟨p, ⟨by omega, hp.2⟩, rfl⟩
        · rw [Finset.mem_Icc] at hp; exact Or.inr ⟨p, ⟨by omega, hp.2⟩, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨hAdm, hc, hno⟩ := isAdmissibleTree_combTree_leaf_k_replicate hp.1
        have hdeg : treeDeg (fK p) = 2 + 2 * p := treeDeg_combTree_leaf_k_replicate p
        rcases eq_or_lt_of_le hp.1 with h2 | hgt
        · left; rw [mem_treesCircleEq_iff]; exact ⟨hAdm, hc, by omega⟩
        · right; rw [mem_treesCircleRange_iff]; exact ⟨hAdm, hc, by omega, by omega, hno⟩
      · obtain ⟨hAdm, hc, hno⟩ := isAdmissibleTree_combTree_leaf_circ_replicate hp.1
        have hdeg : treeDeg (fC p) = 4 + 2 * p := treeDeg_combTree_leaf_circ_replicate p
        rcases eq_or_lt_of_le hp.1 with h1 | hgt
        · left; rw [mem_treesCircleEq_iff]; exact ⟨hAdm, hc, by omega⟩
        · right; rw [mem_treesCircleRange_iff]; exact ⟨hAdm, hc, by omega, by omega, hno⟩
  rw [treeSum_def, hset, Finset.sum_union hfKC_disj,
    Finset.sum_image (fun p₁ _ p₂ _ h ↦ hfK_inj p₁ p₂ h),
    Finset.sum_image (fun p₁ _ p₂ _ h ↦ hfC_inj p₁ p₂ h)]
  congr 1
  · exact Finset.sum_congr rfl fun p _ ↦ term_combTree_leaf_k_replicate d N p
  · exact Finset.sum_congr rfl fun p _ ↦ term_combTree_leaf_circ_replicate d N p

/-! ### Part 3: Source Pairs and Inductive Bijection for `3 ≤ q` -/

/-- Source `(T₀, p)` parameter set indexed by the four stem tree families at step `q`. -/
def srcPairs (q ℓ : ℕ) : Finset (DecoratedTree × ℕ) :=
  ({.leaf .k} ×ˢ Finset.Icc 2 ℓ) ∪
    (treesResLt q ×ˢ Finset.Icc 1 ℓ) ∪
    (treesCircleEq q ×ˢ Finset.Icc 1 ℓ) ∪
    (treesCircleRange q ℓ ×ˢ Finset.Icc 0 ℓ)

private lemma treeDeg_mem_treesNonResEq {q : ℕ} {B : DecoratedTree} (hB : B ∈ treesNonResEq q) :
    treeDeg B = 2 * q := (mem_treesNonResEq_iff.mp hB).2.2

private lemma not_branch_circ_of_srcPairs {q ℓ : ℕ} (hq : 3 ≤ q) {T₀ : DecoratedTree} {p : ℕ}
    (hx : (T₀, p) ∈ srcPairs q ℓ) : ¬ ∃ U V, T₀ = .branch .circ U V ∧ treeDeg V = 2 * q := by
  simp only [srcPairs, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hx
  rcases hx with (((⟨rfl, _⟩ | ⟨hT₀, _⟩) | ⟨hT₀, _⟩) | ⟨hT₀, _⟩)
  · rintro ⟨_, _, h, _⟩; cases h
  · rintro ⟨U, V, heq, _⟩
    have hr := (mem_treesResLt_iff.mp hT₀).2.1
    rw [heq, rootDec_branch] at hr; cases hr
  · rintro ⟨U, V, heq, hV⟩
    obtain ⟨hAdm, _, hdeg⟩ := mem_treesCircleEq_iff.mp hT₀
    have hv := (isSubtreeValid_branch .circ U V).mp (heq ▸ ((isAdmissibleTree_iff _).mp hAdm).2.2)
    have hU : 4 ≤ treeDeg U := four_le_treeDeg_of_valid_ne hv.2.2.2.2.2.2.1
      (fun h ↦ ((isAdmissibleTree_iff _).mp hAdm).2.1 .circ V (heq ▸ h ▸ rfl))
    rw [heq, treeDeg_branch] at hdeg; omega
  · rintro ⟨U, V, heq, hV⟩
    obtain ⟨hAdm, _, hgt, _, hno⟩ := mem_treesCircleRange_iff.mp hT₀
    have hv := (isSubtreeValid_branch .circ U V).mp (heq ▸ ((isAdmissibleTree_iff _).mp hAdm).2.2)
    have hnoV := ((noLargeNBranch_branch q .circ U V).mp (heq ▸ hno)).2.2
    have hlt := treeDeg_lt_two_mul_of_rootDec_n hq hv.2.1 hnoV
    omega

private lemma disjoint_srcPairs_components (q ℓ : ℕ) :
    Disjoint ({.leaf .k} ×ˢ Finset.Icc 2 ℓ) (treesResLt q ×ˢ Finset.Icc 1 ℓ) ∧
      Disjoint ({.leaf .k} ×ˢ Finset.Icc 2 ℓ ∪ treesResLt q ×ˢ Finset.Icc 1 ℓ)
        (treesCircleEq q ×ˢ Finset.Icc 1 ℓ) ∧
      Disjoint ({.leaf .k} ×ˢ Finset.Icc 2 ℓ ∪ treesResLt q ×ˢ Finset.Icc 1 ℓ ∪
        treesCircleEq q ×ˢ Finset.Icc 1 ℓ) (treesCircleRange q ℓ ×ˢ Finset.Icc 0 ℓ) := by
  refine ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_, Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_,
    Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
  · have hA := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
    have hr := (mem_treesResLt_iff.mp (Finset.mem_product.mp h2).1).2.1
    rw [hA, rootDec_leaf] at hr; cases hr
  · have hc2 := (mem_treesCircleEq_iff.mp (Finset.mem_product.mp h2).1).2.1
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · rw [Finset.mem_singleton.mp (Finset.mem_product.mp h1a).1, rootDec_leaf] at hc2; cases hc2
    · have hr1 := (mem_treesResLt_iff.mp (Finset.mem_product.mp h1b).1).2.1
      rw [hr1] at hc2; cases hc2
  · obtain ⟨hA2, hc2, hgt2, _⟩ := mem_treesCircleRange_iff.mp (Finset.mem_product.mp h2).1
    rcases Finset.mem_union.mp h1 with h1ab | h1c
    · rcases Finset.mem_union.mp h1ab with h1a | h1b
      · exact ((isAdmissibleTree_iff _).mp hA2).1
          (Finset.mem_singleton.mp (Finset.mem_product.mp h1a).1)
      · have hr1 := (mem_treesResLt_iff.mp (Finset.mem_product.mp h1b).1).2.1
        rw [hr1] at hc2; cases hc2
    · have heq1 := (mem_treesCircleEq_iff.mp (Finset.mem_product.mp h1c).1).2.2
      omega

private lemma mem_treesNonResEq_of_peeled {q : ℕ} {B : DecoratedTree}
    (hv : IsSubtreeValid B) (hr : rootDec B = .n) (hdeg : treeDeg B = 2 * q) :
    B ∈ treesNonResEq q :=
  mem_treesNonResEq_iff.mpr ⟨isAdmissibleTree_of_rootDec_ne hv (by rw [hr]; decide)
    (by rw [hr]; decide), hr, hdeg⟩

private lemma peelRightOfDeg_in_srcPairs {q ℓ : ℕ} (hq : 3 ≤ q) (hℓ : q + 1 ≤ ℓ)
    {T : DecoratedTree} (hT : T ∈ targetTrees q ℓ) :
    let (T₀, Bs) := peelRightOfDeg (2 * q) T
    (T₀, Bs.length) ∈ srcPairs q ℓ ∧
      (∀ B ∈ Bs, B ∈ treesNonResEq q) ∧
      2 ≤ treeDeg T₀ + Bs.length * (2 * q - 2) ∧
      treeDeg T₀ + Bs.length * (2 * q - 2) ≤ 2 * ℓ := by
  obtain ⟨hAdm, hc, hge, hle, hno⟩ := (mem_targetTrees_iff hℓ).mp hT
  have hcb := combTree_peelRightOfDeg (2 * q) T
  have hBs_deg := treeDeg_mem_peelRightOfDeg (2 * q) T
  have ⟨hv₀, hBs_v⟩ :=
    peelRightOfDeg_valid_subtrees (s := 2 * q) ((isAdmissibleTree_iff T).mp hAdm).2.2
  have hBs_mem : ∀ B ∈ (peelRightOfDeg (2 * q) T).2, B ∈ treesNonResEq q := fun B hB ↦
    mem_treesNonResEq_of_peeled (hBs_v B hB).1 (hBs_v B hB).2 (hBs_deg B hB)
  have hdegT : treeDeg T = treeDeg (peelRightOfDeg (2 * q) T).1 +
      (peelRightOfDeg (2 * q) T).2.length * (2 * q - 2) := by
    conv_lhs => rw [← hcb]
    exact treeDeg_combTree hBs_deg
  have hlen_le : (peelRightOfDeg (2 * q) T).2.length ≤ ℓ := by
    have := two_le_treeDeg (peelRightOfDeg (2 * q) T).1
    have hmul : 2 * (peelRightOfDeg (2 * q) T).2.length ≤
        (peelRightOfDeg (2 * q) T).2.length * (2 * q - 2) := by
      rw [mul_comm (peelRightOfDeg (2 * q) T).2.length]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨?_, hBs_mem, by omega, by omega⟩
  simp only [srcPairs, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
  rcases eq_or_ne (peelRightOfDeg (2 * q) T).2 [] with hemp | hne
  · have heq : (peelRightOfDeg (2 * q) T).1 = T := by
      have h := hcb; rwa [hemp, combTree_nil] at h
    have hp0 : (peelRightOfDeg (2 * q) T).2.length = 0 := by rw [hemp, List.length_nil]
    rw [heq] at hv₀ ⊢
    right; refine ⟨mem_treesCircleRange_iff.mpr ⟨hAdm, hc, by omega, hle, ?_⟩,
      Nat.zero_le _, hlen_le⟩
    refine noLargeNBranch_of_spine_lt hv₀ (by rw [hc]; decide)
      (fun j U V hU ↦ ?_) (fun h ↦ by rw [hc] at h; cases h)
    by_contra! hgeR
    have hnoV : NoLargeNBranch (q + 1) V := by
      rw [hU] at hno; exact ((noLargeNBranch_branch (q + 1) j U V).mp hno).2.2
    have hvbU := (isSubtreeValid_branch j U V).mp (hU ▸ hv₀)
    have hVlt : treeDeg V < 2 * (q + 1) :=
      treeDeg_lt_two_mul_of_rootDec_n (by omega) hvbU.2.1 hnoV
    obtain ⟨k, hk⟩ := even_treeDeg V
    have hV_eq : treeDeg V = 2 * q := by omega
    have hjc : j = .circ := by
      by_contra hnjc
      have hne_k : j ≠ .k := hvbU.1
      have hne_n : rootDec T ≠ .n := by rw [hc]; decide
      have hjr : j = .r := by
        rw [hU, rootDec_branch] at hne_n; cases j <;> simp_all
      have heq_root : rootDec T = .r := by rw [hU, rootDec_branch, hjr]
      rw [hc] at heq_root; cases heq_root
    subst hjc
    exact peelRightOfDeg_fst_not_branch_circ (2 * q) T ⟨U, V, heq.trans hU, hV_eq⟩
  · have hroot := peelRightOfDeg_root_of_nonempty ((isAdmissibleTree_iff T).mp hAdm).2.2 hne
    set T₀ := (peelRightOfDeg (2 * q) T).1
    have hlen_ge1 : 1 ≤ (peelRightOfDeg (2 * q) T).2.length := List.length_pos_of_ne_nil hne
    by_cases hT₀k : T₀ = .leaf .k
    · left; left; left
      have hlen2 : 2 ≤ (peelRightOfDeg (2 * q) T).2.length :=
        two_le_peel_length_of_leaf_k hAdm hT₀k
      exact ⟨hT₀k, hlen2, hlen_le⟩
    · have hAdm₀ : IsAdmissibleTree T₀ := by
        refine (isAdmissibleTree_iff T₀).mpr ⟨hT₀k, fun d B hT₀ ↦ ?_, hv₀⟩
        have hd : d = .circ :=
          ((isSubtreeValid_branch d (.leaf .k) B).mp (hT₀ ▸ hv₀)).2.2.2.1 rfl
        have hc0 : rootDec T₀ = .circ := by rw [hT₀, rootDec_branch, hd]
        have hdeg0 := (hroot.2.1 hc0).1
        have hB := (hroot.2.1 hc0).2 d (.leaf .k) B hT₀
        change 2 * q ≤ treeDeg T₀ at hdeg0
        rw [hT₀, treeDeg_branch, treeDeg_leaf_k] at hdeg0
        have hB_eq : treeDeg B = 2 * q := by omega
        exact peelRightOfDeg_fst_not_branch_circ (2 * q) T ⟨.leaf .k, B, hd ▸ hT₀, hB_eq⟩
      cases hrc : rootDec T₀ with
      | k => exact absurd (by
          cases hT₀_eq : T₀ with
          | leaf d =>
            rw [hT₀_eq, rootDec_leaf] at hrc; rw [hrc]
          | branch d L R =>
            rw [hT₀_eq, rootDec_branch] at hrc; rw [hT₀_eq] at hv₀
            exact absurd hrc ((isSubtreeValid_branch d L R).mp hv₀).1) hT₀k
      | n => exact absurd hrc hroot.1
      | r =>
        left; left; right
        exact ⟨mem_treesResLt_iff.mpr ⟨hAdm₀, hrc, hroot.2.2 hrc⟩, hlen_ge1, hlen_le⟩
      | circ =>
        have hge₀ := (hroot.2.1 hrc).1
        rcases eq_or_lt_of_le hge₀ with heq₀ | hgt₀
        · left; right; exact ⟨mem_treesCircleEq_iff.mpr ⟨hAdm₀, hrc, heq₀.symm⟩, hlen_ge1, hlen_le⟩
        · have hno₀ : NoLargeNBranch q T₀ := by
            refine noLargeNBranch_of_spine_lt hv₀ hroot.1 (fun j U V hU ↦ ?_)
              (fun hr ↦ by rw [hrc] at hr; cases hr)
            by_contra! hgeR
            have hjc : j = .circ := by
              by_contra hnjc
              have hne_k : j ≠ .k := ((isSubtreeValid_branch j U V).mp (hU ▸ hv₀)).1
              have hjr : j = .r := by
                have := hroot.1; rw [hU, rootDec_branch] at this; cases j <;> simp_all
              rw [hU, rootDec_branch, hjr] at hrc; cases hrc
            subst hjc
            have hleR := (hroot.2.1 hrc).2 .circ U V hU
            obtain ⟨k, hk⟩ := even_treeDeg V
            have hVeq : treeDeg V = 2 * q := by omega
            exact peelRightOfDeg_fst_not_branch_circ (2 * q) T ⟨U, V, hU, hVeq⟩
          have hle₀ : treeDeg T₀ ≤ 2 * ℓ := by
            have := Nat.zero_le ((peelRightOfDeg (2 * q) T).2.length * (2 * q - 2)); omega
          right; exact ⟨mem_treesCircleRange_iff.mpr ⟨hAdm₀, hrc, hgt₀, hle₀, hno₀⟩,
            Nat.zero_le _, hlen_le⟩

private lemma combTree_step_valid_noLarge {q : ℕ} {U B : DecoratedTree}
    (hvU : IsSubtreeValid U) (hnoU : NoLargeNBranch (q + 1) U)
    (hnc : rootDec U ≠ .n)
    (hcirc : rootDec U = .circ → 2 * q ≤ treeDeg U ∧
      ∀ j A C, U = .branch j A C → treeDeg C ≤ 2 * q)
    (hr : rootDec U = .r → treeDeg U < 2 * q)
    (hB : B ∈ treesNonResEq q) :
    IsSubtreeValid (.branch .circ U B) ∧ NoLargeNBranch (q + 1) (.branch .circ U B) := by
  obtain ⟨hBadm, hBn, hBdeg⟩ := mem_treesNonResEq_iff.mp hB
  have hBno : NoLargeNBranch (q + 1) B := noLargeNBranch_of_treeDeg_lt (by rw [hBdeg]; omega)
  refine ⟨(isSubtreeValid_branch .circ U B).mpr ?_,
    (noLargeNBranch_branch (q + 1) .circ U B).mpr ⟨(fun h ↦ by cases h), hnoU, hBno⟩⟩
  refine ⟨by decide, hBn, hnc, (fun _ ↦ rfl), fun hc ↦ ?_, fun hr' ↦ ?_, hvU,
    ((isAdmissibleTree_iff _).mp hBadm).2.2⟩
  · refine ⟨hBdeg.symm ▸ (hcirc hc).1, fun j A C hU ↦ hBdeg.symm ▸ (hcirc hc).2 j A C hU⟩
  · rw [hBdeg]; exact hr hr'

private lemma mem_targetTrees_of_srcPairs {q ℓ : ℕ} (hq : 3 ≤ q) (hℓ : q + 1 ≤ ℓ)
    {T₀ : DecoratedTree} {Bs : List DecoratedTree}
    (hx : (T₀, Bs.length) ∈ srcPairs q ℓ)
    (hBs : ∀ B ∈ Bs, B ∈ treesNonResEq q)
    (hdeg_ge : 2 * (q + 1) ≤ treeDeg T₀ + Bs.length * (2 * q - 2))
    (hdeg_le : treeDeg T₀ + Bs.length * (2 * q - 2) ≤ 2 * ℓ) :
    combTree T₀ Bs ∈ targetTrees q ℓ := by
  have hBs_deg : ∀ B ∈ Bs, treeDeg B = 2 * q := fun B hB ↦ treeDeg_mem_treesNonResEq (hBs B hB)
  have hdeg_eq : treeDeg (combTree T₀ Bs) = treeDeg T₀ + Bs.length * (2 * q - 2) :=
    treeDeg_combTree hBs_deg
  have hno_U_of_empty : Bs = [] → rootDec T₀ = .circ ∧ IsAdmissibleTree T₀ ∧
      NoLargeNBranch (q + 1) T₀ := fun hemp ↦ by
    have hp0 : Bs.length = 0 := by rw [hemp, List.length_nil]
    simp only [srcPairs, hp0, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_Icc] at hx
    rcases hx with (((⟨_, hge2, _⟩ | ⟨_, hge1, _⟩) | ⟨_, hge1, _⟩) | ⟨hT₀, _⟩) <;>
      first | omega | (
        obtain ⟨hA, hc, _, _, hno⟩ := mem_treesCircleRange_iff.mp hT₀
        exact ⟨hc, hA, noLargeNBranch_mono (Nat.le_succ q) hno⟩)
  have hstem : IsSubtreeValid T₀ ∧ rootDec T₀ ≠ .n ∧
      (rootDec T₀ = .circ → 2 * q ≤ treeDeg T₀ ∧
        ∀ j A B, T₀ = .branch j A B → treeDeg B ≤ 2 * q) ∧
      (rootDec T₀ = .r → treeDeg T₀ < 2 * q) ∧
      NoLargeNBranch (q + 1) T₀ ∧
      (T₀ = .leaf .k → 2 ≤ Bs.length) ∧
      (T₀ ≠ .leaf .k → IsAdmissibleTree T₀) := by
    simp only [srcPairs, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_Icc] at hx
    rcases hx with (((⟨rfl, hge2, _⟩ | ⟨hT₀, _⟩) | ⟨hT₀, _⟩) | ⟨hT₀, _⟩)
    · refine ⟨isSubtreeValid_leaf .k, (by rw [rootDec_leaf]; decide),
        (fun h ↦ by rw [rootDec_leaf] at h; cases h),
        (fun h ↦ by rw [rootDec_leaf] at h; cases h), noLargeNBranch_leaf (q + 1) .k,
        fun _ ↦ hge2, fun h ↦ absurd rfl h⟩
    · obtain ⟨hA, hr, hlt⟩ := mem_treesResLt_iff.mp hT₀
      refine ⟨((isAdmissibleTree_iff _).mp hA).2.2, (by rw [hr]; decide),
        (fun h ↦ by rw [hr] at h; cases h), fun _ ↦ hlt,
        noLargeNBranch_of_isAdmissible_treeDeg_le hA (by rw [hr]; decide) (by omega),
        fun h ↦ absurd h ((isAdmissibleTree_iff _).mp hA).1, fun _ ↦ hA⟩
    · obtain ⟨hA, hc, heq⟩ := mem_treesCircleEq_iff.mp hT₀
      refine ⟨((isAdmissibleTree_iff _).mp hA).2.2, (by rw [hc]; decide), fun _ ↦ ?_,
        (fun h ↦ by rw [hc] at h; cases h),
        noLargeNBranch_of_isAdmissible_treeDeg_le hA (by rw [hc]; decide) (by omega),
        fun h ↦ absurd h ((isAdmissibleTree_iff _).mp hA).1, fun _ ↦ hA⟩
      refine ⟨heq.ge, fun j A B hT₀ ↦ ?_⟩
      have hvb := (isSubtreeValid_branch j A B).mp (hT₀ ▸ ((isAdmissibleTree_iff _).mp hA).2.2)
      have hB4 := four_le_treeDeg_of_valid_ne hvb.2.2.2.2.2.2.2
        (fun h ↦ by rw [h, rootDec_leaf] at hvb; cases hvb.2.1)
      have hA2 := two_le_treeDeg A
      rw [hT₀, treeDeg_branch] at heq; omega
    · obtain ⟨hA, hc, hgt, _, hno⟩ := mem_treesCircleRange_iff.mp hT₀
      refine ⟨((isAdmissibleTree_iff _).mp hA).2.2, (by rw [hc]; decide), fun _ ↦ ?_,
        (fun h ↦ by rw [hc] at h; cases h), noLargeNBranch_mono (Nat.le_succ q) hno,
        fun h ↦ absurd h ((isAdmissibleTree_iff _).mp hA).1, fun _ ↦ hA⟩
      refine ⟨hgt.le, fun j A B hT₀ ↦ ?_⟩
      have hvb := (isSubtreeValid_branch j A B).mp (hT₀ ▸ ((isAdmissibleTree_iff _).mp hA).2.2)
      have hnoB := ((noLargeNBranch_branch q j A B).mp (hT₀ ▸ hno)).2.2
      exact (treeDeg_lt_two_mul_of_rootDec_n hq hvb.2.1 hnoB).le
  obtain ⟨hv₀, hnc, hcirc, hr, hno₀, hk_len, hAdm₀_ne⟩ := hstem
  have hchain : ∀ (U : DecoratedTree) (As : List DecoratedTree),
      IsSubtreeValid U → NoLargeNBranch (q + 1) U → rootDec U ≠ .n →
      (rootDec U = .circ → 2 * q ≤ treeDeg U ∧
        ∀ j A C, U = .branch j A C → treeDeg C ≤ 2 * q) →
      (rootDec U = .r → treeDeg U < 2 * q) →
      (∀ B ∈ As, B ∈ treesNonResEq q) →
      IsSubtreeValid (combTree U As) ∧ NoLargeNBranch (q + 1) (combTree U As) ∧
        (As ≠ [] → rootDec (combTree U As) = .circ) := by
    intro U As
    induction As generalizing U with
    | nil =>
      intro hvU hnoU _ _ _ _
      rw [combTree_nil]
      exact ⟨hvU, hnoU, fun h ↦ absurd rfl h⟩
    | cons B As ih =>
      intro hvU hnoU hncU hcircU hrU hAs
      have hBmem := hAs B List.mem_cons_self
      have ⟨hv1, hno1⟩ := combTree_step_valid_noLarge hvU hnoU hncU hcircU hrU hBmem
      have hBdeg : treeDeg B = 2 * q := treeDeg_mem_treesNonResEq hBmem
      have hU2 : 2 ≤ treeDeg U := two_le_treeDeg U
      have hdeg1 : 2 * q ≤ treeDeg (DecoratedTree.branch .circ U B) := by
        rw [treeDeg_branch, hBdeg]; omega
      have hcirc1 : rootDec (DecoratedTree.branch .circ U B) = .circ →
          2 * q ≤ treeDeg (DecoratedTree.branch .circ U B) ∧
          ∀ j A C, DecoratedTree.branch .circ U B = .branch j A C → treeDeg C ≤ 2 * q := fun _ ↦
        ⟨hdeg1, fun j A C heq ↦ by cases heq; omega⟩
      have hres := ih (.branch .circ U B) hv1 hno1 (by rw [rootDec_branch]; decide) hcirc1
        (fun h ↦ by rw [rootDec_branch] at h; cases h)
        (fun X hX ↦ hAs X (List.mem_cons_of_mem B hX))
      rw [combTree_cons]
      exact ⟨hres.1, hres.2.1, fun _ ↦ by
        rcases eq_or_ne As [] with rfl | hne
        · rw [combTree_nil, rootDec_branch]
        · exact hres.2.2 hne⟩
  have ⟨hv_all, hno_all, hc_all⟩ := hchain T₀ Bs hv₀ hno₀ hnc hcirc hr hBs
  have hc_comb : ∀ (U : DecoratedTree) (As : List DecoratedTree),
      U ≠ .leaf .k → (∀ d B, U ≠ .branch d (.leaf .k) B) →
      combTree U As ≠ .leaf .k ∧ ∀ d B, combTree U As ≠ .branch d (.leaf .k) B := by
    intro U As; induction As generalizing U with
    | nil => intro h1 h2; rw [combTree_nil]; exact ⟨h1, h2⟩
    | cons X As ih =>
      intro h1 _; rw [combTree_cons]
      exact ih (.branch .circ U X) (fun h ↦ by cases h)
        fun d B h' ↦ h1 (DecoratedTree.branch.inj h').2.1
  refine (mem_targetTrees_iff hℓ).mpr ⟨?_, ?_, by omega, by omega, hno_all⟩
  · rcases eq_or_ne Bs [] with rfl | hne
    · rw [combTree_nil]; exact (hno_U_of_empty rfl).2.1
    · by_cases hk0 : T₀ = .leaf .k
      · have hlen2 : 2 ≤ Bs.length := hk_len hk0
        rcases Bs with _ | ⟨B₁, _ | ⟨B₂, Bs'⟩⟩ <;> simp at hlen2
        have hne_k : DecoratedTree.branch .circ (.branch .circ (.leaf .k) B₁) B₂ ≠ .leaf .k := by
          intro h; cases h
        have hne_br : ∀ d B,
            DecoratedTree.branch .circ (.branch .circ (.leaf .k) B₁) B₂ ≠
              .branch d (.leaf .k) B := fun d B h ↦ by cases h
        have hres := hc_comb (.branch .circ (.branch .circ (.leaf .k) B₁) B₂) Bs' hne_k hne_br
        have hv_all' : IsSubtreeValid
            (combTree (.branch .circ (.branch .circ (.leaf .k) B₁) B₂) Bs') := by
          simpa only [combTree_cons, hk0] using hv_all
        rw [combTree_cons, combTree_cons, hk0]
        exact (isAdmissibleTree_iff _).mpr ⟨hres.1, hres.2, hv_all'⟩
      · have hAdm₀ := (isAdmissibleTree_iff _).mp (hAdm₀_ne hk0)
        have hres := hc_comb T₀ Bs hAdm₀.1 hAdm₀.2.1
        exact (isAdmissibleTree_iff _).mpr ⟨hres.1, hres.2, hv_all⟩
  · rcases eq_or_ne Bs [] with rfl | hne
    · rw [combTree_nil]; exact (hno_U_of_empty rfl).1
    · exact hc_all hne

/-- Inductive-step (`3 ≤ q`, `q + 1 ≤ ℓ`) identification of `treeSum d N (targetTrees q ℓ)` with
the truncated iterated flow-composition sum along `treeSum d N (treesNonResEq q)`. -/
theorem treeSum_targetTrees_eq (d : ℕ) (N : ℝ) {q ℓ : ℕ} (hq : 3 ≤ q) (hℓ : q + 1 ≤ ℓ) :
    treeSum d N (targetTrees q ℓ) =
      (∑ p ∈ Finset.Icc 2 ℓ, (p.factorial : ℂ)⁻¹ • truncDeg ℓ (iteratedBracket
        fourierPoissonBracket (nlsH0 d) (treeSum d N (treesNonResEq q)) p)) +
      (∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ • truncDeg ℓ (iteratedBracket
        fourierPoissonBracket (treeSum d N (treesResLt q))
        (treeSum d N (treesNonResEq q)) p)) +
      (∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ • truncDeg ℓ (iteratedBracket
        fourierPoissonBracket (treeSum d N (treesCircleEq q))
        (treeSum d N (treesNonResEq q)) p)) +
      (∑ p ∈ Finset.Icc 0 ℓ, (p.factorial : ℂ)⁻¹ • truncDeg ℓ (iteratedBracket
        fourierPoissonBracket (treeSum d N (treesCircleRange q ℓ))
        (treeSum d N (treesNonResEq q)) p)) := by
  classical
  let term : DecoratedTree → FourierSeries d := fun T ↦ (symmFactor T : ℂ)⁻¹ • evalTree d N T
  have hBs_deg : ∀ B ∈ treesNonResEq q, treeDeg B = 2 * q := fun B hB ↦ treeDeg_mem_treesNonResEq hB
  have hnot_stem : ∀ (T₀ : DecoratedTree) (p : ℕ), (T₀, p) ∈ srcPairs q ℓ →
      ¬ ∃ U V, T₀ = .branch .circ U V ∧ treeDeg V = 2 * q :=
    fun T₀ p hx ↦ not_branch_circ_of_srcPairs hq hx
  let P (x : DecoratedTree × ℕ) : Finset (Fin x.2 → DecoratedTree) :=
    (Fintype.piFinset fun _ : Fin x.2 ↦ treesNonResEq q).filter fun f ↦
      treeDeg x.1 + x.2 * (2 * q - 2) ≤ 2 * ℓ
  let S : Finset ((x : DecoratedTree × ℕ) × (Fin x.2 → DecoratedTree)) :=
    (srcPairs q ℓ).sigma P
  have hdeg_ge_of_srcPairs : ∀ T₀ p, (T₀, p) ∈ srcPairs q ℓ →
      2 * (q + 1) ≤ treeDeg T₀ + p * (2 * q - 2) := by
    intro T₀ p hx
    simp only [srcPairs, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_Icc] at hx
    rcases hx with (((⟨rfl, hge2, _⟩ | ⟨hT₀, hge1, _⟩) | ⟨hT₀, hge1, _⟩) | ⟨hT₀, _⟩)
    · rw [treeDeg_leaf_k]
      have hmul : 2 * (2 * q - 2) ≤ p * (2 * q - 2) := Nat.mul_le_mul_right _ hge2
      omega
    · have h4 := four_le_treeDeg_of_isAdmissibleTree (mem_treesResLt_iff.mp hT₀).1
      have hmul : 1 * (2 * q - 2) ≤ p * (2 * q - 2) := Nat.mul_le_mul_right _ hge1
      omega
    · have heq := (mem_treesCircleEq_iff.mp hT₀).2.2
      have hmul : 1 * (2 * q - 2) ≤ p * (2 * q - 2) := Nat.mul_le_mul_right _ hge1
      omega
    · have hgt := (mem_treesCircleRange_iff.mp hT₀).2.2.1
      obtain ⟨k, hk⟩ := even_treeDeg T₀
      omega
  have hS_inj : ∀ a ∈ S, ∀ b ∈ S,
      combTree a.1.1 (List.ofFn a.2) = combTree b.1.1 (List.ofFn b.2) → a = b := by
    intro ⟨⟨T₁, p₁⟩, f₁⟩ ha ⟨⟨T₂, p₂⟩, f₂⟩ hb heq
    obtain ⟨ha1, ha2⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_sigma.mp hb
    have hf₁ : ∀ B ∈ List.ofFn f₁, treeDeg B = 2 * q := fun B hB ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
      exact hBs_deg (f₁ i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha2).1 i)
    have hf₂ : ∀ B ∈ List.ofFn f₂, treeDeg B = 2 * q := fun B hB ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
      exact hBs_deg (f₂ i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb2).1 i)
    have hpeel := congrArg (peelRightOfDeg (2 * q)) heq
    rw [peelRightOfDeg_combTree hf₁ (hnot_stem T₁ p₁ ha1),
      peelRightOfDeg_combTree hf₂ (hnot_stem T₂ p₂ hb1)] at hpeel
    obtain ⟨rfl, hlist⟩ := Prod.mk.inj hpeel
    have hlen := congrArg List.length hlist
    simp only [List.length_ofFn] at hlen
    subst hlen
    congr 1; exact funext fun i ↦ by
      have := congrArg (fun l : List DecoratedTree ↦ l[i.val]?) hlist
      simpa using this
  have hS_eq : targetTrees q ℓ = S.image (fun x ↦ combTree x.1.1 (List.ofFn x.2)) := by
    ext T; simp only [Finset.mem_image]
    constructor
    · intro hT
      have hpeel := peelRightOfDeg_in_srcPairs hq hℓ hT
      set pr := peelRightOfDeg (2 * q) T
      let f : Fin pr.2.length → DecoratedTree := fun i ↦ pr.2[i.val]
      have hlist : List.ofFn f = pr.2 := List.ofFn_getElem
      refine ⟨⟨(pr.1, pr.2.length), f⟩, Finset.mem_sigma.mpr ⟨hpeel.1, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ hpeel.2.1 _ (List.getElem_mem _), hpeel.2.2.2⟩⟩, ?_⟩
      change combTree pr.1 (List.ofFn f) = T
      rw [hlist]; exact combTree_peelRightOfDeg (2 * q) T
    · rintro ⟨⟨⟨T₀, p⟩, f⟩, hmem, rfl⟩
      obtain ⟨hx, hf_mem⟩ := Finset.mem_sigma.mp hmem
      obtain ⟨hf, hle⟩ := Finset.mem_filter.mp hf_mem
      have hBs : ∀ B ∈ List.ofFn f, B ∈ treesNonResEq q := fun B hB ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB; exact Fintype.mem_piFinset.mp hf i
      have hlen : (List.ofFn f).length = p := List.length_ofFn
      refine mem_targetTrees_of_srcPairs hq hℓ (hlen.symm ▸ hx) hBs ?_ (hlen.symm ▸ hle)
      rw [hlen]; exact hdeg_ge_of_srcPairs T₀ p hx
  have hsum_sigma : treeSum d N (targetTrees q ℓ) =
      ∑ x ∈ srcPairs q ℓ, ∑ f ∈ P x, term (combTree x.1 (List.ofFn f)) := by
    rw [treeSum_def, hS_eq, Finset.sum_image (fun a ha b hb h ↦ hS_inj a ha b hb h)]
    exact Finset.sum_sigma (srcPairs q ℓ) P fun x ↦ term (combTree x.1.1 (List.ofFn x.2))
  have hsum_fib : ∀ (T₀ : DecoratedTree) (p : ℕ), (T₀, p) ∈ srcPairs q ℓ →
      (∑ f ∈ P (T₀, p), term (combTree T₀ (List.ofFn f))) =
        (p.factorial : ℂ)⁻¹ • truncDeg ℓ (iteratedBracket fourierPoissonBracket
          (term T₀) (treeSum d N (treesNonResEq q)) p) := by
    intro T₀ p hx
    have hcomb := sum_combTree_piFinset d N (T₀ := T₀) (treesNonResEq q) hBs_deg
      (hnot_stem T₀ p hx) p
    rw [← treeSum_def] at hcomb
    have hcomb' : (∑ f ∈ Fintype.piFinset (fun _ : Fin p ↦ treesNonResEq q),
        term (combTree T₀ (List.ofFn f))) =
      (p.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket (term T₀)
        (treeSum d N (treesNonResEq q)) p := hcomb
    have hdeg_T₀ : IsHomogeneousOfDeg (treeDeg T₀) (term T₀) :=
      isHomogeneousOfDeg_smul _ (isHomogeneousOfDeg_evalTree d N T₀)
    have hdeg_S : IsHomogeneousOfDeg (2 * q) (treeSum d N (treesNonResEq q)) := by
      rw [treeSum_def]
      exact isHomogeneousOfDeg_sum _ _ fun B hB ↦
        (hBs_deg B hB) ▸ isHomogeneousOfDeg_smul _ (isHomogeneousOfDeg_evalTree d N B)
    have hdeg_it := isHomogeneousOfDeg_iteratedBracket (two_le_treeDeg T₀) (by omega)
      hdeg_T₀ hdeg_S p
    by_cases hle : treeDeg T₀ + p * (2 * q - 2) ≤ 2 * ℓ
    · have hPf : P (T₀, p) = Fintype.piFinset (fun _ : Fin p ↦ treesNonResEq q) :=
        Finset.filter_true_of_mem fun _ _ ↦ hle
      rw [hPf, hcomb', truncDeg_eq_self_of_isHomogeneousOfDeg hle hdeg_it]
    · have hPf : P (T₀, p) = ∅ := Finset.filter_false_of_mem fun _ _ ↦ hle
      rw [hPf, Finset.sum_empty, truncDeg_eq_zero_of_isHomogeneousOfDeg (by omega) hdeg_it,
        smul_zero]
  rw [hsum_sigma, Finset.sum_congr rfl fun x hx ↦ hsum_fib x.1 x.2 hx]
  have hdisj := disjoint_srcPairs_components q ℓ
  rw [srcPairs, Finset.sum_union hdisj.2.2, Finset.sum_union hdisj.2.1,
    Finset.sum_union hdisj.1]
  have hfold_prod : ∀ (A : Finset DecoratedTree) (I : Finset ℕ),
      (∀ T₀ ∈ A, IsMomentumConserving (term T₀)) →
      (∑ x ∈ A ×ˢ I, (x.2.factorial : ℂ)⁻¹ • truncDeg ℓ (iteratedBracket
        fourierPoissonBracket (term x.1) (treeSum d N (treesNonResEq q)) x.2)) =
      ∑ p ∈ I, (p.factorial : ℂ)⁻¹ • truncDeg ℓ (iteratedBracket
        fourierPoissonBracket (∑ T₀ ∈ A, term T₀) (treeSum d N (treesNonResEq q)) p) := by
    intro A I _
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hS_mom : IsMomentumConserving (treeSum d N (treesNonResEq q)) := by
      rw [treeSum_def]
      exact isMomentumConserving_sum _ _ fun B _ ↦
        isMomentumConserving_smul _ (isMomentumConserving_evalTree d N B)
    have hit_sum : ∀ (s : Finset DecoratedTree) (g : DecoratedTree → FourierSeries d) (k : ℕ),
        iteratedBracket fourierPoissonBracket (∑ T₀ ∈ s, g T₀)
          (treeSum d N (treesNonResEq q)) k =
        ∑ T₀ ∈ s, iteratedBracket fourierPoissonBracket (g T₀)
          (treeSum d N (treesNonResEq q)) k := by
      intro s g k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iteratedBracket_succ, ih, fourierPoissonBracket_sum_left_of_right _ _ hS_mom]
        simp_rw [iteratedBracket_succ]
    rw [hit_sum, truncDeg_sum, Finset.smul_sum]
  have hterm_mom : ∀ T₀, IsMomentumConserving (term T₀) := fun T₀ ↦
    isMomentumConserving_smul _ (isMomentumConserving_evalTree d N T₀)
  rw [hfold_prod {.leaf .k} (Finset.Icc 2 ℓ) fun T₀ _ ↦ hterm_mom T₀,
    hfold_prod (treesResLt q) (Finset.Icc 1 ℓ) fun T₀ _ ↦ hterm_mom T₀,
    hfold_prod (treesCircleEq q) (Finset.Icc 1 ℓ) fun T₀ _ ↦ hterm_mom T₀,
    hfold_prod (treesCircleRange q ℓ) (Finset.Icc 0 ℓ) fun T₀ _ ↦ hterm_mom T₀]
  have hk_term : (∑ T₀ ∈ ({DecoratedTree.leaf .k} : Finset DecoratedTree), term T₀) = nlsH0 d := by
    simp [term]
  rw [hk_term, ← treeSum_def, ← treeSum_def, ← treeSum_def]

end Papers.arxiv_2505_04547

end
