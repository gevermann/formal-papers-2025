module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beers, Gillian Grindstaff, "Intrinsic
   Bottleneck Distance for Merge Trees", arXiv:2509.02755, https://arxiv.org/abs/2509.02755.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.MergeTree.ElderRule

import Mathlib.Order.Prod.Lex.Basic

/-!
# Section 3 Local Setup, Leaf Matching, and Branch-Point Bounds

This module formalizes the local critical-separation setup, the leaf-matching optimization
problem, the canonical aligned leaf orderings, and the branch-point persistence bounds for
interleaved cellular merge trees, proved under standard Lean axioms.

Given a merge tree `T`, a positive radius `ε` separating distinct heights in `T.criticalValues`
by strictly more than `4 * ε` (`IsCritSep T ε`), and an `ε`-interleaving `(α, β)` to `T'`, we
establish:
1. Existence of `critSepRadius T > 0` satisfying `IsCritSep T (critSepRadius T)`, equality of
   `T.criticalValues` with the finite endpoints of `T.elderBarcode`, and `4 * ε` gap lemmas
   between leaves and ancestor branch points of `T`.
2. Nonemptiness and compactness of `sigmaFeasible`, existence of height minimizers, proof that
   every minimizer for a leaf of `T` is a leaf of `T'`, and properties of `sigmaLeaf` (`≤ ε`
   height distortion, ancestor minimality, injectivity, and `2 * ε` gap preservation).
3. Canonical monotone leaf orderings `alignedSourceOrder` and `alignedTargetOrder` making the
   matched index map `sigmaIdx` strictly increasing with `sigmaIdx 0 = 0` and placing matched
   leaves before unmatched indices `extraIdx` of equal height.
4. Unique height-minimizing common-ancestor characterizations of the Elder Rule branch points and
   the `2 * ε` persistence bound `extra_elderDeath_sub_le` on every unmatched index `j ∈ extraIdx`.

## Main declarations

- `Papers.arxiv_2509_02755.IsCritSep`, `Papers.arxiv_2509_02755.critSepRadius`,
  `Papers.arxiv_2509_02755.isCritSep_critSepRadius`,
  `Papers.arxiv_2509_02755.critValues_eq_elderBarcode_endpoints`,
  `Papers.arxiv_2509_02755.four_mul_lt_branch_sub_leaf`,
  `Papers.arxiv_2509_02755.iShift_two_le_branch_of_le`,
  `Papers.arxiv_2509_02755.eq_of_leaves_le_of_toFun_le_add_four`.
- `Papers.arxiv_2509_02755.sigmaFeasible`, `Papers.arxiv_2509_02755.exists_min_sigmaFeasible`,
  `Papers.arxiv_2509_02755.isLeaf_of_min_sigmaFeasible`, `Papers.arxiv_2509_02755.sigmaLeaf`,
  `Papers.arxiv_2509_02755.beta_sigmaLeaf_le_of_le`,
  `Papers.arxiv_2509_02755.abs_toFun_sigmaLeaf_sub_le`,
  `Papers.arxiv_2509_02755.sigmaLeaf_injective`,
  `Papers.arxiv_2509_02755.two_mul_lt_toFun_sigmaLeaf_sub_of_lt`,
  `Papers.arxiv_2509_02755.lem_sigma`.
- `Papers.arxiv_2509_02755.alignedSourceOrder`,
  `Papers.arxiv_2509_02755.monotone_sigmaLeaf_alignedSourceOrder`,
  `Papers.arxiv_2509_02755.alignedTargetOrder`, `Papers.arxiv_2509_02755.sigmaIdx`,
  `Papers.arxiv_2509_02755.extraIdx`, `Papers.arxiv_2509_02755.sigmaIdx_strictMono`,
  `Papers.arxiv_2509_02755.leaves_card_le_of_critSep`,
  `Papers.arxiv_2509_02755.sigmaIdx_lt_of_mem_extraIdx`,
  `Papers.arxiv_2509_02755.sigmaIdx_zero`, `Papers.arxiv_2509_02755.pos_of_mem_extraIdx`.
- `Papers.arxiv_2509_02755.existsUnique_source_elderDeath`,
  `Papers.arxiv_2509_02755.existsUnique_target_elderDeath`,
  `Papers.arxiv_2509_02755.extra_elderDeath_le_iShift`,
  `Papers.arxiv_2509_02755.extra_elderDeath_sub_le`.

## Source correspondence

- David Beers and Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  `arXiv:2509.02755` (`main.tex`, Section 3, lines 383–459):
  critical-value separation (lines 383–389), `\label{lem:sigma}` (Lemma 9, lines 393–420),
  leaf reorderings and `σ(0) = 0` (lines 422–424), and `\label{lem:branchpoints}` (Lemma 10,
  lines 426–459).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02755

open AlgebraicTopology
open ExtendedPersistence

/-! ### 1. Critical-Value Separation (`4 * ε`) -/

section CritSep

variable {V : Type*} [Fintype V]

/-- Critical-value separation condition on a merge tree `T`: `0 < ε` and every pair of distinct
critical heights of `T` is separated by strictly more than `4 * ε`. -/
def IsCritSep (T : MergeTree V) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x ∈ T.criticalValues, ∀ y ∈ T.criticalValues, x ≠ y → 4 * ε < |x - y|

lemma isCritSep_def (T : MergeTree V) (ε : ℝ) :
    IsCritSep T ε =
      (0 < ε ∧ ∀ x ∈ T.criticalValues, ∀ y ∈ T.criticalValues, x ≠ y → 4 * ε < |x - y|) := by rfl

@[simp, grind =] lemma isCritSep_iff {T : MergeTree V} {ε : ℝ} :
    IsCritSep T ε ↔
      0 < ε ∧ ∀ x ∈ T.criticalValues, ∀ y ∈ T.criticalValues, x ≠ y → 4 * ε < |x - y| := by rfl

/-- Positivity of a critical-separation radius `ε`. -/
theorem IsCritSep.pos {T : MergeTree V} {ε : ℝ} (hε : IsCritSep T ε) : 0 < ε := by
  exact hε.1

/-- Nonnegativity of a critical-separation radius `ε`. -/
theorem IsCritSep.nonneg {T : MergeTree V} {ε : ℝ} (hε : IsCritSep T ε) : 0 ≤ ε := by
  exact hε.1.le

/-- Any two distinct critical values of `T` differ by strictly more than `4 * ε`. -/
theorem IsCritSep.sep {T : MergeTree V} {ε : ℝ} (hε : IsCritSep T ε) {x y : ℝ}
    (hx : x ∈ T.criticalValues) (hy : y ∈ T.criticalValues) (hxy : x ≠ y) :
    4 * ε < |x - y| := by
  exact hε.2 x hx y hy hxy

/-- Monotonicity of `IsCritSep` under shrinking the positive radius `ε`. -/
theorem IsCritSep.mono {T : MergeTree V} {ε' ε : ℝ} (hε : IsCritSep T ε)
    (hpos : 0 < ε') (hle : ε' ≤ ε) : IsCritSep T ε' :=
  ⟨hpos, fun _ hx _ hy hxy ↦ by linarith [hε.sep hx hy hxy]⟩

/-- Canonical positive critical-separation radius of a merge tree `T`: one fifth of the minimum
gap between distinct critical values when `T.criticalValues` has at least two elements, and `1`
otherwise. -/
noncomputable def critSepRadius (T : MergeTree V) : ℝ :=
  if h : T.criticalValues.offDiag.Nonempty then
    (T.criticalValues.offDiag.inf' h fun p ↦ |p.1 - p.2|) / 5
  else 1

lemma critSepRadius_def (T : MergeTree V) :
    critSepRadius T =
      if h : T.criticalValues.offDiag.Nonempty then
        (T.criticalValues.offDiag.inf' h fun p ↦ |p.1 - p.2|) / 5
      else 1 := by rfl

/-- Every merge tree `T` satisfies `IsCritSep T (critSepRadius T)`. -/
theorem isCritSep_critSepRadius (T : MergeTree V) : IsCritSep T (critSepRadius T) := by
  rw [critSepRadius_def]
  split_ifs with h
  · have hpos : 0 < T.criticalValues.offDiag.inf' h fun p ↦ |p.1 - p.2| := by
      rw [Finset.lt_inf'_iff]; exact fun _ hp ↦ abs_sub_pos.mpr (Finset.mem_offDiag.mp hp).2.2
    refine ⟨by linarith, fun x hx y hy hxy ↦ ?_⟩
    have hmem : (x, y) ∈ T.criticalValues.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
    linarith [T.criticalValues.offDiag.inf'_le (fun p ↦ |p.1 - p.2|) hmem]
  · exact ⟨zero_lt_one, fun x hx y hy hxy ↦
      False.elim (h ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩)⟩

/-- The critical values of `T` coincide with the real birth and finite death endpoints of the
Elder Rule barcode `T.elderBarcode`. -/
theorem critValues_eq_elderBarcode_endpoints (T : MergeTree V) (r : ℝ) :
    r ∈ T.criticalValues ↔
      (∃ I ∈ T.elderBarcode, I.birth = r) ∨
        (∃ I ∈ T.elderBarcode, I.death = (r : WithTop ℝ)) := by
  let ord := T.defaultMonoLeafOrder
  have hB : T.elderBarcode = T.elderBarcodeWith ord := T.elderBarcode_eq_elderBarcodeWith ord
  constructor
  · intro hr
    rcases T.mem_criticalValues_iff.mp hr with ⟨x, hx | hb, hTx⟩
    · left
      have hl : x ∈ T.leaves := T.mem_leaves_iff.mpr hx
      let i := ord.indexOf hl
      refine ⟨T.elderInterval ord i, ?_, ?_⟩
      · rw [hB, T.elderBarcodeWith_def]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · by_cases hi : 0 < i.val
        · rw [T.elderInterval_of_pos ord hi, BarcodeInterval.ofFinite_birth,
            ord.apply_indexOf hl, hTx]
        · have hi0 : i.val = 0 := by omega
          rw [T.elderInterval_of_eq_zero ord hi0, BarcodeInterval.ofInfinite_birth,
            ord.apply_indexOf hl, hTx]
    · right
      obtain ⟨i, hi, hed⟩ := T.exists_elderDeath_eq_of_isBranchPoint ord hb
      refine ⟨T.elderInterval ord i, ?_, ?_⟩
      · rw [hB, T.elderBarcodeWith_def]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · rw [T.elderInterval_of_pos ord hi, BarcodeInterval.ofFinite_death, hed, hTx]
  · rintro (⟨I, hI, hbirth⟩ | ⟨I, hI, hdeath⟩)
    · rw [hB, T.elderBarcodeWith_def] at hI
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hI
      have hTi : T (ord i) = r := by
        by_cases hi : 0 < i.val
        · simpa [T.elderInterval_of_pos ord hi] using hbirth
        · have hi0 : i.val = 0 := by omega
          simpa [T.elderInterval_of_eq_zero ord hi0] using hbirth
      exact T.mem_criticalValues_iff.mpr ⟨ord i, Or.inl (ord.isLeaf i), hTi⟩
    · rw [hB, T.elderBarcodeWith_def] at hI
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hI
      have hi : 0 < i.val := by
        by_contra hnot
        have hi0 : i.val = 0 := by omega
        rw [T.elderInterval_of_eq_zero ord hi0, BarcodeInterval.ofInfinite_death] at hdeath
        exact WithTop.top_ne_coe hdeath
      rw [T.elderInterval_of_pos ord hi, BarcodeInterval.ofFinite_death, WithTop.coe_inj] at hdeath
      exact hdeath ▸ T.toFun_elderDeath_mem_criticalValues ord i hi

/-- Distinct heights of leaves of `T` are separated by strictly more than `4 * ε`. -/
theorem four_mul_lt_abs_toFun_sub_of_isLeaf {T : MergeTree V} {ε : ℝ} (hε : IsCritSep T ε)
    {l₁ l₂ : T} (hl₁ : T.IsLeaf l₁) (hl₂ : T.IsLeaf l₂) (hne : T l₁ ≠ T l₂) :
    4 * ε < |T l₁ - T l₂| :=
  hε.sep (T.mem_criticalValues_iff.mpr ⟨l₁, Or.inl hl₁, rfl⟩)
    (T.mem_criticalValues_iff.mpr ⟨l₂, Or.inl hl₂, rfl⟩) hne

/-- Any branch point `b` ancestor to a leaf `l` has height strictly exceeding `T l + 4 * ε`. -/
theorem four_mul_lt_branch_sub_leaf {T : MergeTree V} {ε : ℝ} (hε : IsCritSep T ε)
    {l b : T} (hl : T.IsLeaf l) (hb : T.IsBranchPoint b) (hlb : l ≤ b) :
    4 * ε < T b - T l := by
  have hne : l ≠ b := by
    rintro rfl
    rw [T.isBranchPoint_def] at hb
    obtain ⟨l₁, l₂, _, _, hne12, hlca⟩ := hb
    have h1 : l₁ = l := (T.isLeaf_def l ▸ hl) l₁ (hlca ▸ T.le_lca_left l₁ l₂)
    have h2 : l₂ = l := (T.isLeaf_def l ▸ hl) l₂ (hlca ▸ T.le_lca_right l₁ l₂)
    exact hne12 (h1.trans h2.symm)
  have hlt : T l < T b := T.strictMono_of_le (lt_of_le_of_ne hlb hne)
  have hsep := hε.sep (T.mem_criticalValues_iff.mpr ⟨b, Or.inr hb, rfl⟩)
    (T.mem_criticalValues_iff.mpr ⟨l, Or.inl hl, rfl⟩) (ne_of_gt hlt)
  rwa [abs_of_pos (sub_pos.mpr hlt)] at hsep

/-- Under `4 * ε` critical separation, shifting any leaf `l` upward by `2 * ε` stays below every
branch-point ancestor `b` of `l`. -/
theorem iShift_two_le_branch_of_le {T : MergeTree V} {ε : ℝ} (hε : IsCritSep T ε)
    {l b : T} (hl : T.IsLeaf l) (hb : T.IsBranchPoint b) (hlb : l ≤ b) :
    T.iShift (2 * ε) (mul_nonneg zero_le_two hε.nonneg) l ≤ b := by
  have h2ε : 0 ≤ 2 * ε := mul_nonneg zero_le_two hε.nonneg
  rcases T.totalOrder_above (T.le_iShift (2 * ε) h2ε l) hlb with hle | hge
  · exact hle
  · have hTb : T b ≤ T l + 2 * ε := by simpa [T.toFun_iShift] using T.monotone_toFun hge
    linarith [four_mul_lt_branch_sub_leaf hε hl hb hlb, hε.pos]

/-- Under `4 * ε` critical separation, every Elder Rule death branch point has persistence
strictly exceeding `4 * ε`. -/
theorem four_mul_lt_elderDeath_sub {T : MergeTree V} {ε : ℝ} (hε : IsCritSep T ε)
    (ord : T.MonoLeafOrder) (i : Fin T.leaves.card) (hi : 0 < i.val) :
    4 * ε < T (T.elderDeath ord i hi) - T (ord i) :=
  four_mul_lt_branch_sub_leaf hε (ord.isLeaf i) (T.isBranchPoint_elderDeath ord i hi)
    (T.le_elderDeath ord i hi)

/-- If two leaves `l₁` and `l₂` share a common ancestor `x` of height at most `T l₁ + 4 * ε`,
then `l₁ = l₂`. -/
theorem eq_of_leaves_le_of_toFun_le_add_four {T : MergeTree V} {ε : ℝ} (hε : IsCritSep T ε)
    {l₁ l₂ x : T} (hl₁ : T.IsLeaf l₁) (hl₂ : T.IsLeaf l₂)
    (h₁ : l₁ ≤ x) (h₂ : l₂ ≤ x) (hx : T x ≤ T l₁ + 4 * ε) :
    l₁ = l₂ := by
  by_contra hne
  have hb : T.IsBranchPoint (T.lca l₁ l₂) := by
    rw [T.isBranchPoint_def]; exact ⟨l₁, l₂, hl₁, hl₂, hne, rfl⟩
  linarith [four_mul_lt_branch_sub_leaf hε hl₁ hb (T.le_lca_left l₁ l₂),
    T.monotone_toFun (T.lca_le h₁ h₂)]

end CritSep

/-! ### 2. Leaf-Matching Optimization Problem (`sigmaFeasible` and `sigmaLeaf`) -/

section SigmaFeasible

variable {V V' : Type*} [Fintype V] [Fintype V']

/-- Feasible set in `T'` for the leaf-matching optimization problem at `l : T`: points `x : T'`
whose backward image `β x` lies between `l` and `T.iShift (2 * ε) _ l`. -/
def sigmaFeasible (T : MergeTree V) (T' : MergeTree V') (ε : ℝ) (hε0 : 0 ≤ ε)
    (β : C(T', T)) (l : T) : Set T' :=
  {x : T' | l ≤ β x ∧ β x ≤ T.iShift (2 * ε) (mul_nonneg zero_le_two hε0) l}

lemma sigmaFeasible_def (T : MergeTree V) (T' : MergeTree V') (ε : ℝ) (hε0 : 0 ≤ ε)
    (β : C(T', T)) (l : T) :
    sigmaFeasible T T' ε hε0 β l =
      {x : T' | l ≤ β x ∧ β x ≤ T.iShift (2 * ε) (mul_nonneg zero_le_two hε0) l} := by rfl

@[simp, grind =] lemma mem_sigmaFeasible_iff {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ}
    {hε0 : 0 ≤ ε} {β : C(T', T)} {l : T} {x : T'} :
    x ∈ sigmaFeasible T T' ε hε0 β l ↔
      l ≤ β x ∧ β x ≤ T.iShift (2 * ε) (mul_nonneg zero_le_two hε0) l := by rfl

end SigmaFeasible

section SigmaLeaf

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

/-- The forward image `α l` belongs to `sigmaFeasible` for every `l : T`. -/
theorem alpha_mem_sigmaFeasible (hInt : T.IsInterleaving T' ε α β) (l : T) :
    α l ∈ sigmaFeasible T T' ε hInt.nonneg β l := by
  rw [mem_sigmaFeasible_iff, hInt.bwd_fwd l]
  exact ⟨T.le_iShift (2 * ε) (mul_nonneg zero_le_two hInt.nonneg) l, le_rfl⟩

/-- Compactness of the feasible region `sigmaFeasible T T' ε hInt.nonneg β l`. -/
theorem isCompact_sigmaFeasible (hInt : T.IsInterleaving T' ε α β) (l : T) :
    IsCompact (sigmaFeasible T T' ε hInt.nonneg β l) := by
  have hClosed : IsClosed (sigmaFeasible T T' ε hInt.nonneg β l) :=
    (T.isClosed_le.preimage (continuous_const.prodMk β.continuous)).inter
      (T.isClosed_le.preimage (β.continuous.prodMk continuous_const))
  refine (T'.isCompact_sublevel (T l + ε)).of_isClosed_subset hClosed fun x hx ↦ ?_
  have hle := T.monotone_toFun hx.2
  rw [hInt.map_toFun_bwd x, T.toFun_iShift] at hle
  change T' x ≤ T l + ε; linarith

/-- Existence of a height minimizer of `T'` over `sigmaFeasible T T' ε hInt.nonneg β l`. -/
theorem exists_min_sigmaFeasible (hInt : T.IsInterleaving T' ε α β) (l : T) :
    ∃ x ∈ sigmaFeasible T T' ε hInt.nonneg β l,
      ∀ y ∈ sigmaFeasible T T' ε hInt.nonneg β l, T' x ≤ T' y := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_sigmaFeasible hInt l).exists_isMinOn
    ⟨α l, alpha_mem_sigmaFeasible hInt l⟩ T'.continuous.continuousOn
  exact ⟨x, hx, isMinOn_iff.mp hmin⟩

/-- Under `4 * ε` critical separation, every minimizer of `T'` on `sigmaFeasible` for a leaf
`l ∈ T.leaves` is itself a leaf of `T'`. -/
theorem isLeaf_of_min_sigmaFeasible (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) {x : T'}
    (hx : x ∈ sigmaFeasible T T' ε hInt.nonneg β l)
    (hmin : ∀ y ∈ sigmaFeasible T T' ε hInt.nonneg β l, T' x ≤ T' y) :
    x ∈ T'.leaves := by
  obtain ⟨l', hl', hl'x⟩ := T'.exists_leaf_le x
  obtain ⟨l₂, hl₂, hl₂β⟩ := T.exists_leaf_le (β l')
  have hβle : β l' ≤ β x := hInt.monotone_bwd hl'x
  have hTβx : T (β x) ≤ T l + 4 * ε := by
    have hle := T.monotone_toFun hx.2; rw [T.toFun_iShift] at hle; linarith [hε.1]
  have heq : l = l₂ :=
    eq_of_leaves_le_of_toFun_le_add_four hε (T.mem_leaves_iff.mp hl) (T.mem_leaves_iff.mp hl₂)
      hx.1 (hl₂β.trans hβle) hTβx
  have hTle : T' x ≤ T' l' := hmin l' ⟨heq ▸ hl₂β, hβle.trans hx.2⟩
  exact (eq_of_le_of_not_lt hl'x fun hlt ↦ not_lt_of_ge hTle (T'.strictMono_of_le hlt)) ▸ hl'

/-- Combined existence of a leaf of `T'` minimizing height over `sigmaFeasible` for `l`. -/
theorem exists_leaf_min_sigmaFeasible (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) :
    ∃ x ∈ T'.leaves, x ∈ sigmaFeasible T T' ε hInt.nonneg β l ∧
      ∀ y ∈ sigmaFeasible T T' ε hInt.nonneg β l, T' x ≤ T' y := by
  obtain ⟨x, hx, hmin⟩ := exists_min_sigmaFeasible hInt l
  exact ⟨x, isLeaf_of_min_sigmaFeasible hε hInt hl hx hmin, hx, hmin⟩

/-- Chosen leaf of `T'` minimizing `T'` over `sigmaFeasible` for `l ∈ T.leaves`. -/
noncomputable def sigmaLeaf (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) : T' :=
  (exists_leaf_min_sigmaFeasible hε hInt hl).choose

lemma sigmaLeaf_def (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) :
    sigmaLeaf hε hInt hl = (exists_leaf_min_sigmaFeasible hε hInt hl).choose := by rfl

/-- `sigmaLeaf hε hInt hl` belongs to `T'.leaves`. -/
theorem sigmaLeaf_mem_leaves (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) : sigmaLeaf hε hInt hl ∈ T'.leaves :=
  (exists_leaf_min_sigmaFeasible hε hInt hl).choose_spec.1

/-- `sigmaLeaf hε hInt hl` satisfies the feasibility constraint `sigmaFeasible`. -/
theorem sigmaLeaf_mem_feasible (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) :
    sigmaLeaf hε hInt hl ∈ sigmaFeasible T T' ε hInt.nonneg β l :=
  (exists_leaf_min_sigmaFeasible hε hInt hl).choose_spec.2.1

/-- `sigmaLeaf hε hInt hl` minimizes `T'` over `sigmaFeasible`. -/
theorem sigmaLeaf_min_feasible (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) {y : T'}
    (hy : y ∈ sigmaFeasible T T' ε hInt.nonneg β l) :
    T' (sigmaLeaf hε hInt hl) ≤ T' y :=
  (exists_leaf_min_sigmaFeasible hε hInt hl).choose_spec.2.2 y hy

/-- Lower ancestor bound `l ≤ β (sigmaLeaf hε hInt hl)`. -/
theorem le_beta_sigmaLeaf (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) : l ≤ β (sigmaLeaf hε hInt hl) :=
  (sigmaLeaf_mem_feasible hε hInt hl).1

/-- Upper ancestor bound `β (sigmaLeaf hε hInt hl) ≤ T.iShift (2 * ε) _ l`. -/
theorem beta_sigmaLeaf_le_iShift (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) :
    β (sigmaLeaf hε hInt hl) ≤ T.iShift (2 * ε) (mul_nonneg zero_le_two hInt.nonneg) l :=
  (sigmaLeaf_mem_feasible hε hInt hl).2

/-- Minimality in the ancestor order: for any `x : T'` with `l ≤ β x`, we have
`β (sigmaLeaf hε hInt hl) ≤ β x`. -/
theorem beta_sigmaLeaf_le_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) {x : T'} (hlx : l ≤ β x) :
    β (sigmaLeaf hε hInt hl) ≤ β x := by
  rcases T.totalOrder_above (le_beta_sigmaLeaf hε hInt hl) hlx with hle | hge
  · exact hle
  · have hT'le := sigmaLeaf_min_feasible hε hInt hl
      ⟨hlx, hge.trans (beta_sigmaLeaf_le_iShift hε hInt hl)⟩
    have hTle : T (β (sigmaLeaf hε hInt hl)) ≤ T (β x) := by
      rw [hInt.map_toFun_bwd, hInt.map_toFun_bwd]; linarith
    exact (eq_of_le_of_not_lt hge fun hlt ↦ not_lt_of_ge hTle (T.strictMono_of_le hlt)).ge

/-- Height minimality: for any `x : T'` with `l ≤ β x`, `T' (sigmaLeaf hε hInt hl) ≤ T' x`. -/
theorem toFun_sigmaLeaf_le_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) {x : T'} (hlx : l ≤ β x) :
    T' (sigmaLeaf hε hInt hl) ≤ T' x := by
  have hle := T.monotone_toFun (beta_sigmaLeaf_le_of_le hε hInt hl hlx)
  rw [hInt.map_toFun_bwd, hInt.map_toFun_bwd] at hle; linarith

/-- Height-distortion bound `|T' (sigmaLeaf hε hInt hl) - T l| ≤ ε`. -/
theorem abs_toFun_sigmaLeaf_sub_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l : T} (hl : l ∈ T.leaves) : |T' (sigmaLeaf hε hInt hl) - T l| ≤ ε := by
  have hlow := T.monotone_toFun (le_beta_sigmaLeaf hε hInt hl)
  have hhigh := T.monotone_toFun (beta_sigmaLeaf_le_iShift hε hInt hl)
  rw [hInt.map_toFun_bwd] at hlow; rw [hInt.map_toFun_bwd, T.toFun_iShift] at hhigh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Injectivity of `sigmaLeaf` across leaves of `T`. -/
theorem sigmaLeaf_injective (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l₁ l₂ : T} (hl₁ : l₁ ∈ T.leaves) (hl₂ : l₂ ∈ T.leaves)
    (heq : sigmaLeaf hε hInt hl₁ = sigmaLeaf hε hInt hl₂) : l₁ = l₂ := by
  have hT : T (β (sigmaLeaf hε hInt hl₁)) ≤ T l₁ + 4 * ε := by
    have hle := T.monotone_toFun (beta_sigmaLeaf_le_iShift hε hInt hl₁)
    rw [T.toFun_iShift] at hle; linarith [hε.1]
  exact eq_of_leaves_le_of_toFun_le_add_four hε (T.mem_leaves_iff.mp hl₁)
    (T.mem_leaves_iff.mp hl₂) (le_beta_sigmaLeaf hε hInt hl₁)
    (heq ▸ le_beta_sigmaLeaf hε hInt hl₂) hT

/-- Strict height gap preservation with `2 * ε` margin: if `T l₁ < T l₂`, then
`2 * ε < T' (sigmaLeaf hε hInt hl₂) - T' (sigmaLeaf hε hInt hl₁)`. -/
theorem two_mul_lt_toFun_sigmaLeaf_sub_of_lt (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {l₁ l₂ : T}
    (hl₁ : l₁ ∈ T.leaves) (hl₂ : l₂ ∈ T.leaves) (hlt : T l₁ < T l₂) :
    2 * ε < T' (sigmaLeaf hε hInt hl₂) - T' (sigmaLeaf hε hInt hl₁) := by
  have hsep := four_mul_lt_abs_toFun_sub_of_isLeaf hε
    (T.mem_leaves_iff.mp hl₂) (T.mem_leaves_iff.mp hl₁) (ne_of_gt hlt)
  rw [abs_of_pos (sub_pos.mpr hlt)] at hsep
  linarith [(abs_le.mp (abs_toFun_sigmaLeaf_sub_le hε hInt hl₁)).2,
    (abs_le.mp (abs_toFun_sigmaLeaf_sub_le hε hInt hl₂)).1]

/-- Strict monotonicity of `T' ∘ sigmaLeaf` across strict height gaps `T l₁ < T l₂`. -/
theorem toFun_sigmaLeaf_lt_of_lt (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {l₁ l₂ : T} (hl₁ : l₁ ∈ T.leaves) (hl₂ : l₂ ∈ T.leaves) (hlt : T l₁ < T l₂) :
    T' (sigmaLeaf hε hInt hl₁) < T' (sigmaLeaf hε hInt hl₂) := by
  linarith [two_mul_lt_toFun_sigmaLeaf_sub_of_lt hε hInt hl₁ hl₂ hlt, hε.1]

/-- Indexed leaf-matching theorem for arbitrary monotone leaf orderings `ord : T.MonoLeafOrder`
and `ord' : T'.MonoLeafOrder`: for each leaf index `i`, minimizing `T'` over `sigmaFeasible` at
`ord i` has a solution and every solution is a leaf of `T'`; moreover, there is an injective map
`σ : Fin T.leaves.card → Fin T'.leaves.card` selecting an optimal leaf `ord' (σ i)` with height
distortion at most `ε` and preserving strict leaf-height inequalities. -/
theorem lem_sigma (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (ord : T.MonoLeafOrder) (ord' : T'.MonoLeafOrder) :
    (∀ i : Fin T.leaves.card,
      (∃ x ∈ sigmaFeasible T T' ε hInt.nonneg β (ord i),
        ∀ y ∈ sigmaFeasible T T' ε hInt.nonneg β (ord i), T' x ≤ T' y) ∧
      (∀ x ∈ sigmaFeasible T T' ε hInt.nonneg β (ord i),
        (∀ y ∈ sigmaFeasible T T' ε hInt.nonneg β (ord i), T' x ≤ T' y) → T'.IsLeaf x)) ∧
    ∃ σ : Fin T.leaves.card → Fin T'.leaves.card,
      (∀ i, ord' (σ i) ∈ sigmaFeasible T T' ε hInt.nonneg β (ord i) ∧
        ∀ y ∈ sigmaFeasible T T' ε hInt.nonneg β (ord i), T' (ord' (σ i)) ≤ T' y) ∧
      (∀ i, |T' (ord' (σ i)) - T (ord i)| ≤ ε) ∧
      Function.Injective σ ∧
      (∀ i j, T (ord i) < T (ord j) → T' (ord' (σ i)) < T' (ord' (σ j))) := by
  refine ⟨fun i ↦ ⟨exists_min_sigmaFeasible hInt (ord i), fun x hx hmin ↦
    T'.mem_leaves_iff.mp (isLeaf_of_min_sigmaFeasible hε hInt (ord.mem_leaves i) hx hmin)⟩, ?_⟩
  let σ : Fin T.leaves.card → Fin T'.leaves.card :=
    fun i ↦ ord'.indexOf (sigmaLeaf_mem_leaves hε hInt (ord.mem_leaves i))
  have hσ : ∀ i, ord' (σ i) = sigmaLeaf hε hInt (ord.mem_leaves i) :=
    fun i ↦ ord'.apply_indexOf (sigmaLeaf_mem_leaves hε hInt (ord.mem_leaves i))
  refine ⟨σ, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hlt ↦ ?_⟩
  · rw [hσ i]; exact ⟨sigmaLeaf_mem_feasible hε hInt (ord.mem_leaves i),
      fun _ hy ↦ sigmaLeaf_min_feasible hε hInt (ord.mem_leaves i) hy⟩
  · rw [hσ i]; exact abs_toFun_sigmaLeaf_sub_le hε hInt (ord.mem_leaves i)
  · exact ord.apply_injective (sigmaLeaf_injective hε hInt (ord.mem_leaves i)
      (ord.mem_leaves j) (by rw [← hσ i, ← hσ j, hij]))
  · rw [hσ i, hσ j]; exact toFun_sigmaLeaf_lt_of_lt hε hInt (ord.mem_leaves i)
      (ord.mem_leaves j) hlt

end SigmaLeaf

/-! ### 3. Canonical Aligned Leaf Orderings (`alignedSourceOrder` and `alignedTargetOrder`) -/

section AlignedOrders

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

private noncomputable def sourceOrderKey (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (x : T) : ℝ ×ₗ ℝ := by
  classical exact toLex (T x, if hx : x ∈ T.leaves then T' (sigmaLeaf hε hInt hx) else 0)

private lemma sourceOrderKey_lt_of_lt (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {x y : T} (hlt : T x < T y) :
    sourceOrderKey hε hInt x < sourceOrderKey hε hInt y := by
  unfold sourceOrderKey; exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)

/-- Canonical monotone leaf ordering on `T` sorting leaves lexicographically by
`(T l, T' (sigmaLeaf hε hInt hl))`. -/
noncomputable def alignedSourceOrder (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) : T.MonoLeafOrder :=
  MergeTree.MonoLeafOrder.ofOrderKey (sourceOrderKey hε hInt) (sourceOrderKey_lt_of_lt hε hInt)

/-- Along `alignedSourceOrder hε hInt`, the matched leaf heights `T' (sigmaLeaf ...)` are
monotone in the index `i : Fin T.leaves.card`. -/
theorem monotone_sigmaLeaf_alignedSourceOrder (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) :
    Monotone (fun i ↦ T' (sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves i))) := by
  classical
  intro i j hij
  let ord := alignedSourceOrder hε hInt
  have hmono : sourceOrderKey hε hInt (ord i) ≤ sourceOrderKey hε hInt (ord j) :=
    MergeTree.MonoLeafOrder.monotone_ofOrderKey (sourceOrderKey hε hInt)
      (sourceOrderKey_lt_of_lt hε hInt) hij
  unfold sourceOrderKey at hmono; rw [Prod.Lex.toLex_le_toLex] at hmono
  rcases hmono with hlt | ⟨_, hle⟩
  · exact (toFun_sigmaLeaf_lt_of_lt hε hInt (ord.mem_leaves i) (ord.mem_leaves j) hlt).le
  · rw [dite_eq_left (ord.apply_mem_leaves i), dite_eq_left (ord.apply_mem_leaves j)] at hle
    exact hle

private noncomputable def targetOrderKey (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (y : T') : ℝ ×ₗ (ℕ ×ₗ ℕ) := by
  classical
  exact if hy : ∃ i : Fin T.leaves.card,
      y = sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves i) then
    toLex (T' y, toLex (0, (Classical.choose hy).val))
  else toLex (T' y, toLex (1, 0))

private lemma targetOrderKey_lt_of_lt (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {x y : T'} (hlt : T' x < T' y) :
    targetOrderKey hε hInt x < targetOrderKey hε hInt y := by
  classical unfold targetOrderKey; split_ifs <;> exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)

private lemma targetOrderKey_sigmaLeaf (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (i : Fin T.leaves.card) :
    targetOrderKey hε hInt (sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves i)) =
      toLex (T' (sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves i)),
        toLex (0, i.val)) := by
  classical
  unfold targetOrderKey
  have hex : ∃ k : Fin T.leaves.card,
      sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves i) =
        sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves k) := ⟨i, rfl⟩
  rw [dite_eq_left hex]
  have hk : Classical.choose hex = i :=
    (alignedSourceOrder hε hInt).apply_injective (sigmaLeaf_injective hε hInt
      ((alignedSourceOrder hε hInt).mem_leaves _)
      ((alignedSourceOrder hε hInt).mem_leaves i) (Classical.choose_spec hex).symm)
  rw [hk]

private lemma targetOrderKey_of_not_exists (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {y : T'}
    (hnot : ¬ ∃ i : Fin T.leaves.card,
      y = sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves i)) :
    targetOrderKey hε hInt y = toLex (T' y, toLex (1, 0)) := by
  classical unfold targetOrderKey; exact dite_eq_right hnot

/-- Canonical monotone leaf ordering on `T'` sorting leaves by height `T'`, placing matched leaves
`sigmaLeaf` before unmatched leaves of equal height in order of their aligned source index. -/
noncomputable def alignedTargetOrder (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) : T'.MonoLeafOrder :=
  MergeTree.MonoLeafOrder.ofOrderKey (targetOrderKey hε hInt) (targetOrderKey_lt_of_lt hε hInt)

/-- Aligned leaf-matching index map `σ : Fin T.leaves.card → Fin T'.leaves.card` sending `i` to
the index of `sigmaLeaf` of `alignedSourceOrder hε hInt i` under `alignedTargetOrder hε hInt`. -/
noncomputable def sigmaIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (i : Fin T.leaves.card) : Fin T'.leaves.card :=
  (alignedTargetOrder hε hInt).indexOf
    (sigmaLeaf_mem_leaves hε hInt ((alignedSourceOrder hε hInt).mem_leaves i))

lemma sigmaIdx_def (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (i : Fin T.leaves.card) :
    sigmaIdx hε hInt i = (alignedTargetOrder hε hInt).indexOf
      (sigmaLeaf_mem_leaves hε hInt ((alignedSourceOrder hε hInt).mem_leaves i)) := by rfl

/-- Finset `E` of unmatched leaf indices in `Fin T'.leaves.card` outside the image of `sigmaIdx`. -/
noncomputable def extraIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    Finset (Fin T'.leaves.card) :=
  Finset.univ \ Finset.univ.image (sigmaIdx hε hInt)

lemma extraIdx_def (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    extraIdx hε hInt = Finset.univ \ Finset.univ.image (sigmaIdx hε hInt) := by rfl

@[simp, grind =] lemma mem_extraIdx_iff (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} :
    j ∈ extraIdx hε hInt ↔ ∀ i : Fin T.leaves.card, sigmaIdx hε hInt i ≠ j := by
  simp [extraIdx_def]

/-- Characterization of target indices outside `extraIdx` as the range of `sigmaIdx`. -/
theorem not_mem_extraIdx_iff (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} :
    j ∉ extraIdx hε hInt ↔ ∃ i : Fin T.leaves.card, sigmaIdx hε hInt i = j := by
  rw [mem_extraIdx_iff]; push Not; rfl

@[simp, grind =] theorem alignedTargetOrder_sigmaIdx (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (i : Fin T.leaves.card) :
    alignedTargetOrder hε hInt (sigmaIdx hε hInt i) =
      sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves i) :=
  (alignedTargetOrder hε hInt).apply_indexOf _

/-- Strict monotonicity of the aligned index map `sigmaIdx hε hInt`. -/
theorem sigmaIdx_strictMono (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    StrictMono (sigmaIdx hε hInt) := by
  intro i j hij
  by_contra hnot
  have hge : sigmaIdx hε hInt j ≤ sigmaIdx hε hInt i := le_of_not_gt hnot
  have hkey : targetOrderKey hε hInt (alignedTargetOrder hε hInt (sigmaIdx hε hInt j)) ≤
      targetOrderKey hε hInt (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) :=
    MergeTree.MonoLeafOrder.monotone_ofOrderKey (targetOrderKey hε hInt)
      (targetOrderKey_lt_of_lt hε hInt) hge
  rw [alignedTargetOrder_sigmaIdx, alignedTargetOrder_sigmaIdx,
    targetOrderKey_sigmaLeaf, targetOrderKey_sigmaLeaf, Prod.Lex.toLex_le_toLex] at hkey
  have hTle : T' (sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves i)) ≤
      T' (sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves j)) :=
    monotone_sigmaLeaf_alignedSourceOrder hε hInt hij.le
  rcases hkey with hlt | ⟨_, hlex2⟩
  · linarith
  · rw [Prod.Lex.toLex_le_toLex] at hlex2; omega

/-- Injectivity of the aligned index map `sigmaIdx hε hInt`. -/
theorem sigmaIdx_injective (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    Function.Injective (sigmaIdx hε hInt) :=
  (sigmaIdx_strictMono hε hInt).injective

/-- Under `4 * ε` critical separation on `T` and an `ε`-interleaving to `T'`, `T` has at most as
many leaves as `T'`. -/
theorem leaves_card_le_of_critSep (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    T.leaves.card ≤ T'.leaves.card := by
  simpa using Fintype.card_le_of_injective (sigmaIdx hε hInt) (sigmaIdx_injective hε hInt)

/-- Every unmatched index `j ∈ extraIdx` whose leaf height is at least that of `sigmaIdx i`
satisfies `sigmaIdx i < j`. -/
theorem sigmaIdx_lt_of_mem_extraIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt)
    (hle : T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) ≤
      T' (alignedTargetOrder hε hInt j)) :
    sigmaIdx hε hInt i < j := by
  have hnot : ¬ ∃ k : Fin T.leaves.card,
      alignedTargetOrder hε hInt j =
        sigmaLeaf hε hInt ((alignedSourceOrder hε hInt).mem_leaves k) := by
    rintro ⟨k, hk⟩
    rw [← alignedTargetOrder_sigmaIdx hε hInt k] at hk
    exact (mem_extraIdx_iff hε hInt).mp hj k ((alignedTargetOrder hε hInt).apply_injective hk).symm
  by_contra hge_not
  have hle_idx : j ≤ sigmaIdx hε hInt i := le_of_not_gt hge_not
  have hkey : targetOrderKey hε hInt (alignedTargetOrder hε hInt j) ≤
      targetOrderKey hε hInt (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) :=
    MergeTree.MonoLeafOrder.monotone_ofOrderKey (targetOrderKey hε hInt)
      (targetOrderKey_lt_of_lt hε hInt) hle_idx
  rw [targetOrderKey_of_not_exists hε hInt hnot, alignedTargetOrder_sigmaIdx,
    targetOrderKey_sigmaLeaf, Prod.Lex.toLex_le_toLex] at hkey
  rw [alignedTargetOrder_sigmaIdx] at hle
  rcases hkey with hlt | ⟨_, hlex2⟩
  · linarith
  · rw [Prod.Lex.toLex_le_toLex] at hlex2; omega

/-- Under the aligned leaf orderings, the initial leaf index `0` maps to `0`: `σ(0) = 0`. -/
@[simp, grind =] theorem sigmaIdx_zero (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) :
    (sigmaIdx hε hInt ⟨0, T.one_le_leaves_card⟩).val = 0 := by
  let z₀ : Fin T.leaves.card := ⟨0, T.one_le_leaves_card⟩
  let j₀ : Fin T'.leaves.card := ⟨0, T'.one_le_leaves_card⟩
  by_cases hj₀ : j₀ ∈ extraIdx hε hInt
  · exfalso
    obtain ⟨l, hl, hlβ⟩ := T.exists_leaf_le (β (alignedTargetOrder hε hInt j₀))
    let k := (alignedSourceOrder hε hInt).indexOf hl
    have hz₀k : z₀ ≤ k := Nat.zero_le k.val
    have hT1 : T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt z₀)) ≤
        T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt k)) := by
      rw [alignedTargetOrder_sigmaIdx, alignedTargetOrder_sigmaIdx]
      exact monotone_sigmaLeaf_alignedSourceOrder hε hInt hz₀k
    have hT2 : T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt k)) ≤
        T' (alignedTargetOrder hε hInt j₀) := by
      rw [alignedTargetOrder_sigmaIdx]
      have hle_k : (alignedSourceOrder hε hInt).toFun k ≤ β (alignedTargetOrder hε hInt j₀) := by
        rw [(alignedSourceOrder hε hInt).toFun_eq_coe,
          (alignedSourceOrder hε hInt).apply_indexOf hl]; exact hlβ
      exact toFun_sigmaLeaf_le_of_le hε hInt ((alignedSourceOrder hε hInt).mem_leaves k) hle_k
    exact Nat.not_lt_zero _ (sigmaIdx_lt_of_mem_extraIdx hε hInt hj₀ (hT1.trans hT2))
  · obtain ⟨i, hi⟩ := (not_mem_extraIdx_iff hε hInt).mp hj₀
    have hz₀i : z₀ ≤ i := Nat.zero_le i.val
    have hle : sigmaIdx hε hInt z₀ ≤ j₀ := hi ▸ (sigmaIdx_strictMono hε hInt).monotone hz₀i
    exact Nat.eq_zero_of_le_zero hle

/-- Equality form of `sigmaIdx_zero` in `Fin T'.leaves.card`. -/
theorem sigmaIdx_zero_eq (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    sigmaIdx hε hInt ⟨0, T.one_le_leaves_card⟩ = ⟨0, T'.one_le_leaves_card⟩ :=
  Fin.ext (sigmaIdx_zero hε hInt)

/-- Every unmatched target leaf index `j ∈ extraIdx` is strictly positive (`0 < j.val`). -/
theorem pos_of_mem_extraIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) : 0 < j.val := by
  by_contra hnot
  have h0 := sigmaIdx_zero hε hInt
  exact (mem_extraIdx_iff hε hInt).mp hj ⟨0, T.one_le_leaves_card⟩ (Fin.ext (by omega)).symm

end AlignedOrders

/-! ### 4. Aligned Branch-Point Characterizations and Unmatched Persistence Bounds -/

section BranchPoints

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

/-- For each non-initial source leaf index `i > 0`, there is a unique height-minimizing common
ancestor of `alignedSourceOrder i` and an earlier aligned leaf, realized by the branch point
`T.elderDeath (alignedSourceOrder hε hInt) i hi`. -/
theorem existsUnique_source_elderDeath (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (i : Fin T.leaves.card) (hi : 0 < i.val) :
    (∃! b : T,
      (alignedSourceOrder hε hInt i ≤ b ∧ ∃ j < i, alignedSourceOrder hε hInt j ≤ b) ∧
      ∀ x : T, alignedSourceOrder hε hInt i ≤ x →
        (∃ j < i, alignedSourceOrder hε hInt j ≤ x) → T b ≤ T x) ∧
    T.IsBranchPoint (T.elderDeath (alignedSourceOrder hε hInt) i hi) :=
  ⟨T.existsUnique_elderDeath (alignedSourceOrder hε hInt) i hi,
    T.isBranchPoint_elderDeath (alignedSourceOrder hε hInt) i hi⟩

/-- For each non-initial target leaf index `i > 0`, there is a unique height-minimizing common
ancestor of `alignedTargetOrder i` and an earlier aligned leaf, realized by the branch point
`T'.elderDeath (alignedTargetOrder hε hInt) i hi`. -/
theorem existsUnique_target_elderDeath (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (i : Fin T'.leaves.card) (hi : 0 < i.val) :
    (∃! b' : T',
      (alignedTargetOrder hε hInt i ≤ b' ∧ ∃ j < i, alignedTargetOrder hε hInt j ≤ b') ∧
      ∀ x : T', alignedTargetOrder hε hInt i ≤ x →
        (∃ j < i, alignedTargetOrder hε hInt j ≤ x) → T' b' ≤ T' x) ∧
    T'.IsBranchPoint (T'.elderDeath (alignedTargetOrder hε hInt) i hi) :=
  ⟨T'.existsUnique_elderDeath (alignedTargetOrder hε hInt) i hi,
    T'.isBranchPoint_elderDeath (alignedTargetOrder hε hInt) i hi⟩

/-- For each unmatched target index `j ∈ extraIdx`, there exists a source index `i` with
`sigmaIdx i < j`, `alignedSourceOrder i ≤ β (alignedTargetOrder j)`,
`β (alignedTargetOrder (sigmaIdx i)) ≤ β (alignedTargetOrder j)`, and
`T'.iShift (2 * ε) _ (alignedTargetOrder (sigmaIdx i)) ≤
  T'.iShift (2 * ε) _ (alignedTargetOrder j)`. -/
theorem exists_sigmaIdx_lt_of_mem_extraIdx (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    ∃ i : Fin T.leaves.card,
      sigmaIdx hε hInt i < j ∧
      alignedSourceOrder hε hInt i ≤ β (alignedTargetOrder hε hInt j) ∧
      β (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) ≤
        β (alignedTargetOrder hε hInt j) ∧
      T'.iShift (2 * ε) (mul_nonneg zero_le_two hInt.nonneg)
          (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) ≤
        T'.iShift (2 * ε) (mul_nonneg zero_le_two hInt.nonneg)
          (alignedTargetOrder hε hInt j) := by
  let ord := alignedSourceOrder hε hInt
  let ord' := alignedTargetOrder hε hInt
  obtain ⟨l, hl, hlβ⟩ := T.exists_leaf_le (β (ord' j))
  let i := ord.indexOf hl
  have hli : ord i ≤ β (ord' j) := by simpa [i, ord.apply_indexOf hl] using hlβ
  have hβle : β (ord' (sigmaIdx hε hInt i)) ≤ β (ord' j) := by
    rw [alignedTargetOrder_sigmaIdx]; exact beta_sigmaLeaf_le_of_le hε hInt (ord.mem_leaves i) hli
  have hShift : T'.iShift (2 * ε) (mul_nonneg zero_le_two hInt.nonneg) (ord' (sigmaIdx hε hInt i)) ≤
      T'.iShift (2 * ε) (mul_nonneg zero_le_two hInt.nonneg) (ord' j) := by
    rw [← hInt.fwd_bwd, ← hInt.fwd_bwd]; exact hInt.monotone_fwd hβle
  have hTle : T' (ord' (sigmaIdx hε hInt i)) ≤ T' (ord' j) := by
    rw [alignedTargetOrder_sigmaIdx]; exact toFun_sigmaLeaf_le_of_le hε hInt (ord.mem_leaves i) hli
  exact ⟨i, sigmaIdx_lt_of_mem_extraIdx hε hInt hj hTle, hli, hβle, hShift⟩

/-- Ancestor bound on the Elder Rule death branch point of an unmatched target leaf `j ∈ extraIdx`:
`T'.elderDeath (alignedTargetOrder hε hInt) j _ ≤ T'.iShift (2 * ε) _ (alignedTargetOrder j)`. -/
theorem extra_elderDeath_le_iShift (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    T'.elderDeath (alignedTargetOrder hε hInt) j (pos_of_mem_extraIdx hε hInt hj) ≤
      T'.iShift (2 * ε) (mul_nonneg zero_le_two hInt.nonneg) (alignedTargetOrder hε hInt j) := by
  obtain ⟨i, hlt, _, _, hShift⟩ := exists_sigmaIdx_lt_of_mem_extraIdx hε hInt hj
  have h2ε : 0 ≤ 2 * ε := mul_nonneg zero_le_two hInt.nonneg
  exact T'.elderDeath_le_of_le (alignedTargetOrder hε hInt) j (pos_of_mem_extraIdx hε hInt hj)
    (T'.le_iShift (2 * ε) h2ε _) hlt ((T'.le_iShift (2 * ε) h2ε _).trans hShift)

/-- Persistence bound on every unmatched target leaf index `j ∈ extraIdx`: the height difference
between its Elder Rule death branch point and its leaf height is at most `2 * ε`. -/
theorem extra_elderDeath_sub_le (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {j : Fin T'.leaves.card} (hj : j ∈ extraIdx hε hInt) :
    T' (T'.elderDeath (alignedTargetOrder hε hInt) j (pos_of_mem_extraIdx hε hInt hj)) -
      T' (alignedTargetOrder hε hInt j) ≤ 2 * ε := by
  have hle := T'.monotone_toFun (extra_elderDeath_le_iShift hε hInt hj)
  rw [T'.toFun_iShift] at hle; linarith

end BranchPoints

end Papers.arxiv_2509_02755
