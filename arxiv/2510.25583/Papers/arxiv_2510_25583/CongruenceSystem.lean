module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Systematic Non-Binary
   Extension of LDPC-CSS Codes Preserving Orthogonality", arXiv:2510.25583 (v2),
   https://arxiv.org/abs/2510.25583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25583.Defs
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Ring

/-!
# Linear Congruence System, Smith Normal Form, and Mersenne Prime Case

This module formalizes the sparse linear congruence formulation of support-preserving non-binary
CSS extensions in the `0/2`-overlap regime and its algebraic solution-space characterizations via
integer Smith normal form (SNF) and Mersenne-prime finite-field reduction in Section 3 and
Subsection 3.1 of Kasai's paper.

## Main declarations

* `Papers.arxiv_2510_25583.stackExponents`, `Papers.arxiv_2510_25583.unstackX`,
  `Papers.arxiv_2510_25583.unstackZ`, `Papers.arxiv_2510_25583.congruenceMatrix`:
  the `{-1, 0, 1}` congruence matrix on nonzero entries indexed by `2`-overlap row pairs.
* `Papers.arxiv_2510_25583.isSupportPreservingExtension_mulExt_iff_congruenceMatrix`,
  `Papers.arxiv_2510_25583.exists_mulExtMatrix_isSupportPreservingExtension_iff`:
  equivalence and finite-field completeness between orthogonality of `mulExtMatrix` extensions in
  characteristic `2` and the homogeneous congruence system modulo `n`.
* `Papers.arxiv_2510_25583.exists_intMatrix_smithNormalForm`,
  `Papers.arxiv_2510_25583.congruenceKerEquivOfSNF`,
  `Papers.arxiv_2510_25583.natCard_ker_mulLeft_zmod`,
  `Papers.arxiv_2510_25583.natCard_congruenceKer_of_SNF`: Smith normal form over `ℤ` via
  `Matrix.exists_rect_smith_normal_form` and the resulting decomposition and cardinality formula for
  `ker (A mod n)`.
* `Papers.arxiv_2510_25583.zmodRingEquivGaloisField`,
  `Papers.arxiv_2510_25583.finrank_ker_mulVecLin_zmod_prime`,
  `Papers.arxiv_2510_25583.natCard_ker_mulVecLin_zmod_prime`: finite-field identification
  `ZMod n ≃+* GaloisField n 1` and rank-nullity when `n` is prime (including Mersenne primes).

## Source correspondence

Formalizes Section 3 (`\label{eq:exponent_congruences}`) and the Smith normal form and Mersenne
prime parts of Subsection 3.1 (`Solving the Linear Congruence System`) of
`main.tex` (`arXiv:2510.25583v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_25583

open Finset Matrix

/-! ### 1. `0/2`-Overlap Congruence Matrix -/

section CongruenceMatrix

/-- Stack exponent arrays `(e, f)` onto the nonzero entry index set `NonzeroEntry HC HD`. -/
def stackExponents {ι ρX ρZ R S M : Type*} [Zero R] [Zero S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (e : ρX → ι → M) (f : ρZ → ι → M) :
    NonzeroEntry HC HD → M :=
  Sum.elim (fun p ↦ e p.1.1 p.1.2) (fun q ↦ f q.1.1 q.1.2)

/-- Unfolding characterization of `stackExponents`. -/
theorem stackExponents_def {ι ρX ρZ R S M : Type*} [Zero R] [Zero S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (e : ρX → ι → M) (f : ρZ → ι → M) :
    stackExponents HC HD e f = Sum.elim (fun p ↦ e p.1.1 p.1.2) (fun q ↦ f q.1.1 q.1.2) := by
  unfold stackExponents; rfl

/-- Evaluation of `stackExponents` on `HC` nonzero entries. -/
@[simp, grind =]
theorem stackExponents_inl {ι ρX ρZ R S M : Type*} [Zero R] [Zero S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (e : ρX → ι → M) (f : ρZ → ι → M)
    (p : { p : ρX × ι // HC p.1 p.2 ≠ 0 }) :
    stackExponents HC HD e f (.inl p) = e p.1.1 p.1.2 := by rw [stackExponents_def]; rfl

/-- Evaluation of `stackExponents` on `HD` nonzero entries. -/
@[simp, grind =]
theorem stackExponents_inr {ι ρX ρZ R S M : Type*} [Zero R] [Zero S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (e : ρX → ι → M) (f : ρZ → ι → M)
    (q : { q : ρZ × ι // HD q.1 q.2 ≠ 0 }) :
    stackExponents HC HD e f (.inr q) = f q.1.1 q.1.2 := by rw [stackExponents_def]; rfl

/-- Extract the `HC`-exponent array from a vector `v : NonzeroEntry HC HD → M`. -/
def unstackX {ι ρX ρZ R S M : Type*} [Zero R] [DecidableEq R] [Zero S] [Zero M]
    (HC : Matrix ρX ι R) {HD : Matrix ρZ ι S} (v : NonzeroEntry HC HD → M)
    (i : ρX) (j : ι) : M :=
  if h : HC i j ≠ 0 then v (.inl ⟨(i, j), h⟩) else 0

/-- Unfolding characterization of `unstackX`. -/
theorem unstackX_def {ι ρX ρZ R S M : Type*} [Zero R] [DecidableEq R] [Zero S] [Zero M]
    (HC : Matrix ρX ι R) {HD : Matrix ρZ ι S} (v : NonzeroEntry HC HD → M) :
    unstackX HC v = fun i j ↦ if h : HC i j ≠ 0 then v (.inl ⟨(i, j), h⟩) else 0 := by
  unfold unstackX; rfl

/-- Evaluation of `unstackX` at a nonzero entry of `HC`. -/
@[simp]
theorem unstackX_apply_ne_zero {ι ρX ρZ R S M : Type*} [Zero R] [DecidableEq R] [Zero S] [Zero M]
    (HC : Matrix ρX ι R) {HD : Matrix ρZ ι S} (v : NonzeroEntry HC HD → M)
    {i : ρX} {j : ι} (h : HC i j ≠ 0) : unstackX HC v i j = v (.inl ⟨(i, j), h⟩) := by
  simp [unstackX_def, h]

/-- Extract the `HD`-exponent array from a vector `v : NonzeroEntry HC HD → M`. -/
def unstackZ {ι ρX ρZ R S M : Type*} [Zero R] [Zero S] [DecidableEq S] [Zero M]
    {HC : Matrix ρX ι R} (HD : Matrix ρZ ι S) (v : NonzeroEntry HC HD → M)
    (i' : ρZ) (j : ι) : M :=
  if h : HD i' j ≠ 0 then v (.inr ⟨(i', j), h⟩) else 0

/-- Unfolding characterization of `unstackZ`. -/
theorem unstackZ_def {ι ρX ρZ R S M : Type*} [Zero R] [Zero S] [DecidableEq S] [Zero M]
    {HC : Matrix ρX ι R} (HD : Matrix ρZ ι S) (v : NonzeroEntry HC HD → M) :
    unstackZ HD v = fun i' j ↦ if h : HD i' j ≠ 0 then v (.inr ⟨(i', j), h⟩) else 0 := by
  unfold unstackZ; rfl

/-- Evaluation of `unstackZ` at a nonzero entry of `HD`. -/
@[simp]
theorem unstackZ_apply_ne_zero {ι ρX ρZ R S M : Type*} [Zero R] [Zero S] [DecidableEq S] [Zero M]
    {HC : Matrix ρX ι R} (HD : Matrix ρZ ι S) (v : NonzeroEntry HC HD → M)
    {i' : ρZ} {j : ι} (h : HD i' j ≠ 0) : unstackZ HD v i' j = v (.inr ⟨(i', j), h⟩) := by
  simp [unstackZ_def, h]

/-- Re-stacking `(unstackX HC v, unstackZ HD v)` recovers `v`. -/
@[simp]
theorem stackExponents_unstack {ι ρX ρZ R S M : Type*}
    [Zero R] [DecidableEq R] [Zero S] [DecidableEq S] [Zero M]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (v : NonzeroEntry HC HD → M) :
    stackExponents HC HD (unstackX HC v) (unstackZ HD v) = v := by
  ext c; rcases c with ⟨⟨i, j⟩, hi⟩ | ⟨⟨i', j⟩, hi'⟩ <;> [simp [hi]; simp [hi']]

/-- Sparse `{-1, 0, 1}` integer congruence matrix `A` encoding
`e_{i, j₁} - e_{i, j₂} + f_{i', j₁} - f_{i', j₂} ≡ 0` on each `2`-overlap row pair `p`. -/
def congruenceMatrix {ι ρX ρZ R S : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ρX] [DecidableEq ρZ] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S)
    (w : (p : TwoOverlapIdx HC HD) → TwoOverlapPair HC HD p) :
    Matrix (TwoOverlapIdx HC HD) (NonzeroEntry HC HD) ℤ :=
  Matrix.of fun p c ↦ match c with
    | .inl q =>
        if q.1 = (p.1.1, (w p).j₁) then 1 else if q.1 = (p.1.1, (w p).j₂) then -1 else 0
    | .inr q =>
        if q.1 = (p.1.2, (w p).j₁) then 1 else if q.1 = (p.1.2, (w p).j₂) then -1 else 0

/-- Unfolding characterization of `congruenceMatrix`. -/
theorem congruenceMatrix_def {ι ρX ρZ R S : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ρX] [DecidableEq ρZ] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S)
    (w : (p : TwoOverlapIdx HC HD) → TwoOverlapPair HC HD p) :
    congruenceMatrix HC HD w = Matrix.of fun p c ↦ match c with
      | .inl q =>
          if q.1 = (p.1.1, (w p).j₁) then 1 else if q.1 = (p.1.1, (w p).j₂) then -1 else 0
      | .inr q =>
          if q.1 = (p.1.2, (w p).j₁) then 1 else if q.1 = (p.1.2, (w p).j₂) then -1 else 0 := by
  unfold congruenceMatrix; rfl

/-- Entry of `congruenceMatrix` on an `HC` nonzero column. -/
@[simp, grind =]
theorem congruenceMatrix_apply_inl {ι ρX ρZ R S : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ρX] [DecidableEq ρZ] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S)
    (w : (p : TwoOverlapIdx HC HD) → TwoOverlapPair HC HD p)
    (p : TwoOverlapIdx HC HD) (q : { q : ρX × ι // HC q.1 q.2 ≠ 0 }) :
    congruenceMatrix HC HD w p (.inl q) =
      if q.1 = (p.1.1, (w p).j₁) then 1 else if q.1 = (p.1.1, (w p).j₂) then -1 else 0 := by
  rw [congruenceMatrix_def]; rfl

/-- Entry of `congruenceMatrix` on an `HD` nonzero column. -/
@[simp, grind =]
theorem congruenceMatrix_apply_inr {ι ρX ρZ R S : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ρX] [DecidableEq ρZ] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S)
    (w : (p : TwoOverlapIdx HC HD) → TwoOverlapPair HC HD p)
    (p : TwoOverlapIdx HC HD) (q : { q : ρZ × ι // HD q.1 q.2 ≠ 0 }) :
    congruenceMatrix HC HD w p (.inr q) =
      if q.1 = (p.1.2, (w p).j₁) then 1 else if q.1 = (p.1.2, (w p).j₂) then -1 else 0 := by
  rw [congruenceMatrix_def]; rfl

/-- Every entry of `congruenceMatrix HC HD w` lies in `{-1, 0, 1}`. -/
theorem congruenceMatrix_mem_neg_one_zero_one {ι ρX ρZ R S : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ρX] [DecidableEq ρZ] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S)
    (w : (p : TwoOverlapIdx HC HD) → TwoOverlapPair HC HD p)
    (p : TwoOverlapIdx HC HD) (c : NonzeroEntry HC HD) :
    congruenceMatrix HC HD w p c ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases c with q | q <;> [rw [congruenceMatrix_apply_inl]; rw [congruenceMatrix_apply_inr]] <;>
    split_ifs <;> simp

private lemma sum_pm_pair {α M : Type*} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (a₁ a₂ : α) (hne : a₁ ≠ a₂) (g : α → M) :
    (∑ q : α, (if q = a₁ then g q else if q = a₂ then -g q else 0)) = g a₁ - g a₂ := by
  have hsplit : ∀ q : α, (if q = a₁ then g q else if q = a₂ then -g q else 0) =
      (if q = a₁ then g a₁ else 0) + (if q = a₂ then -g a₂ else 0) := fun q ↦ by
    by_cases h1 : q = a₁
    · subst h1; simp [hne]
    · by_cases h2 : q = a₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (sub_eq_add_neg _ _).symm

/-- Multiplying `congruenceMatrix HC HD w` modulo `n` by `stackExponents HC HD e f` yields
`e i j₁ - e i j₂ + f i' j₁ - f i' j₂` on each `2`-overlap row `p = (i, i')`. -/
theorem congruenceMatrix_mulVec_stackExponents_apply {ι ρX ρZ R S : Type*}
    [Fintype ι] [Fintype ρX] [Fintype ρZ] [DecidableEq ι] [DecidableEq ρX] [DecidableEq ρZ]
    [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S)
    (w : (p : TwoOverlapIdx HC HD) → TwoOverlapPair HC HD p)
    (n : ℕ) (e : ρX → ι → ZMod n) (f : ρZ → ι → ZMod n) (p : TwoOverlapIdx HC HD) :
    ((congruenceMatrix HC HD w).map (Int.castRingHom (ZMod n)) *ᵥ
        stackExponents HC HD e f) p =
      e p.1.1 (w p).j₁ - e p.1.1 (w p).j₂ + f p.1.2 (w p).j₁ - f p.1.2 (w p).j₂ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let qX₁ : { q : ρX × ι // HC q.1 q.2 ≠ 0 } := ⟨(p.1.1, (w p).j₁), (w p).hc_ne_zero_fst⟩
  let qX₂ : { q : ρX × ι // HC q.1 q.2 ≠ 0 } := ⟨(p.1.1, (w p).j₂), (w p).hc_ne_zero_snd⟩
  let qZ₁ : { q : ρZ × ι // HD q.1 q.2 ≠ 0 } := ⟨(p.1.2, (w p).j₁), (w p).hd_ne_zero_fst⟩
  let qZ₂ : { q : ρZ × ι // HD q.1 q.2 ≠ 0 } := ⟨(p.1.2, (w p).j₂), (w p).hd_ne_zero_snd⟩
  have hL : (∑ q, ((congruenceMatrix HC HD w).map (Int.castRingHom (ZMod n))) p (.inl q) *
      stackExponents HC HD e f (.inl q)) = e p.1.1 (w p).j₁ - e p.1.1 (w p).j₂ := by
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
      (sum_pm_pair qX₁ qX₂ (fun h ↦ (w p).hne (congrArg (fun x ↦ x.1.2) h))
        (fun q ↦ e q.1.1 q.1.2))
    simp only [Matrix.map_apply, Int.coe_castRingHom, congruenceMatrix_apply_inl,
      stackExponents_inl, Subtype.ext_iff, qX₁, qX₂]
    split_ifs <;> simp
  have hR : (∑ q, ((congruenceMatrix HC HD w).map (Int.castRingHom (ZMod n))) p (.inr q) *
      stackExponents HC HD e f (.inr q)) = f p.1.2 (w p).j₁ - f p.1.2 (w p).j₂ := by
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
      (sum_pm_pair qZ₁ qZ₂ (fun h ↦ (w p).hne (congrArg (fun x ↦ x.1.2) h))
        (fun q ↦ f q.1.1 q.1.2))
    simp only [Matrix.map_apply, Int.coe_castRingHom, congruenceMatrix_apply_inr,
      stackExponents_inr, Subtype.ext_iff, qZ₁, qZ₂]
    split_ifs <;> simp
  rw [hL, hR]; ring

/-- In characteristic `2` under `ZeroOrTwoOverlap HC HD`, `(mulExtMatrix HC α e,
mulExtMatrix HD α f)` is a support-preserving orthogonal extension iff
`stackExponents HC HD e f` solves the linear congruence system modulo `n`. -/
theorem isSupportPreservingExtension_mulExt_iff_congruenceMatrix {ι ρX ρZ R F : Type*}
    [Fintype ι] [Fintype ρX] [Fintype ρZ] [DecidableEq ι] [DecidableEq ρX] [DecidableEq ρZ]
    [Zero R] [DecidableEq R] [Field F] [CharP F 2] {n : ℕ} [NeZero n]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι R} (h02 : ZeroOrTwoOverlap HC HD)
    (w : (p : TwoOverlapIdx HC HD) → TwoOverlapPair HC HD p)
    {α : Fˣ} (hα : IsPrimitiveRoot α n) (e : ρX → ι → ZMod n) (f : ρZ → ι → ZMod n) :
    IsSupportPreservingExtension HC HD (mulExtMatrix HC α e) (mulExtMatrix HD α f) ↔
      (congruenceMatrix HC HD w).map (Int.castRingHom (ZMod n)) *ᵥ
        stackExponents HC HD e f = 0 := by
  have hΓ := sameSupport_mulExtMatrix (n := n) HC α e
  have hΔ := sameSupport_mulExtMatrix (n := n) HD α f
  rw [isSupportPreservingExtension_def, and_iff_right hΓ, and_iff_right hΔ,
    isCSSPair_iff_sum_overlapSet_eq_zero hΓ hΔ]
  constructor
  · intro hsum; ext p
    have hp := hsum p.1.1 p.1.2
    rw [← mul_transpose_apply_eq_sum_overlapSet hΓ hΔ p.1.1 p.1.2,
      mulExt_mul_transpose_two_overlap_iff hα e f (w p).hne (w p).eq_pair] at hp
    rwa [Pi.zero_apply, congruenceMatrix_mulVec_stackExponents_apply]
  · intro hker i i'
    rcases h02.eq_empty_or_card_two i i' with h0 | h2
    · simp [h0]
    · let p : TwoOverlapIdx HC HD := ⟨(i, i'), h2⟩
      have hp := congrFun hker p
      rw [Pi.zero_apply, congruenceMatrix_mulVec_stackExponents_apply] at hp
      rwa [← mul_transpose_apply_eq_sum_overlapSet hΓ hΔ i i',
        mulExt_mul_transpose_two_overlap_iff hα e f (w p).hne (w p).eq_pair]

/-- Completeness over a finite field `F` of characteristic `2` with primitive element `α` of
order `n = Nat.card F - 1`: under `ZeroOrTwoOverlap HC HD`, `(HΓ, HΔ)` is a support-preserving
extension iff it arises from a vector `v ∈ ker (congruenceMatrix HC HD w mod n)`. -/
theorem exists_mulExtMatrix_isSupportPreservingExtension_iff {ι ρX ρZ R F : Type*}
    [Fintype ι] [Fintype ρX] [Fintype ρZ] [DecidableEq ι] [DecidableEq ρX] [DecidableEq ρZ]
    [Zero R] [DecidableEq R] [Field F] [Finite F] [CharP F 2]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι R} (h02 : ZeroOrTwoOverlap HC HD)
    (w : (p : TwoOverlapIdx HC HD) → TwoOverlapPair HC HD p)
    {α : Fˣ} (hα : IsPrimitiveRoot α (Nat.card F - 1))
    (HΓ : Matrix ρX ι F) (HΔ : Matrix ρZ ι F) :
    IsSupportPreservingExtension HC HD HΓ HΔ ↔
      ∃ v ∈ LinearMap.ker (((congruenceMatrix HC HD w).map
          (Int.castRingHom (ZMod (Nat.card F - 1)))).mulVecLin),
        HΓ = mulExtMatrix HC α (unstackX HC v) ∧ HΔ = mulExtMatrix HD α (unstackZ HD v) := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  have : NeZero (Nat.card F - 1) := ⟨by omega⟩
  constructor
  · intro hext; rw [isSupportPreservingExtension_def] at hext
    obtain ⟨e, rfl⟩ := exists_mulExtMatrix_of_sameSupport hext.1 hα
    obtain ⟨f, rfl⟩ := exists_mulExtMatrix_of_sameSupport hext.2.1 hα
    refine ⟨stackExponents HC HD e f, ?_, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (isSupportPreservingExtension_mulExt_iff_congruenceMatrix h02 w hα e f).mp
        ((isSupportPreservingExtension_def _ _ _ _).mpr ⟨hext.1, hext.2.1, hext.2.2⟩)
    · ext i j; by_cases h0 : HC i j = 0 <;> simp [h0]
    · ext i' j; by_cases h0 : HD i' j = 0 <;> simp [h0]
  · rintro ⟨v, hv, rfl, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← stackExponents_unstack HC HD v] at hv
    exact (isSupportPreservingExtension_mulExt_iff_congruenceMatrix h02 w hα _ _).mpr hv

end CongruenceMatrix

/-! ### 2. Smith Normal Form Decomposition over `ℤ` -/

section SmithNormalForm

/-- Every finite integer matrix `A : Matrix ρ σ ℤ` reduces after indexing `ρ ≃ Fin (card ρ)` and
`σ ≃ Fin (card σ)` via unimodular matrices `U`, `V` to rectangular Smith normal form
`Matrix.rectDiagonal (card ρ) (card σ) d` with positive divisibility-chained invariant factors. -/
theorem exists_intMatrix_smithNormalForm {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    (A : Matrix ρ σ ℤ) :
    ∃ (r : ℕ) (_ : r ≤ Fintype.card ρ) (_ : r ≤ Fintype.card σ)
      (eρ : ρ ≃ Fin (Fintype.card ρ)) (eσ : σ ≃ Fin (Fintype.card σ))
      (U : GL (Fin (Fintype.card ρ)) ℤ) (V : GL (Fin (Fintype.card σ)) ℤ)
      (d : Fin r → ℤ),
      (∀ j : Fin r, 0 < d j) ∧
      (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      (U : Matrix (Fin (Fintype.card ρ)) (Fin (Fintype.card ρ)) ℤ) * (A.reindex eρ eσ) *
        (V : Matrix (Fin (Fintype.card σ)) (Fin (Fintype.card σ)) ℤ) =
        Matrix.rectDiagonal (Fintype.card ρ) (Fintype.card σ) d := by
  classical
  let eρ : ρ ≃ Fin (Fintype.card ρ) := Fintype.equivFin ρ
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  obtain ⟨r, hrk, hrm, U, V, d, hpos, hdvd, hSNF⟩ :=
    Matrix.exists_rect_smith_normal_form (A.reindex eρ eσ)
  exact ⟨r, hrk, hrm, eρ, eσ, U, V, d, hpos, hdvd, hSNF⟩

private lemma reindex_map_mulVec_apply {ρ σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S]
    {k m : ℕ} (eρ : ρ ≃ Fin k) (eσ : σ ≃ Fin m) (A : Matrix ρ σ R) (φ : R →+* S)
    (x : σ → S) (i : Fin k) :
    ((A.reindex eρ eσ).map φ *ᵥ (x ∘ eσ.symm)) i = (A.map φ *ᵥ x) (eρ.symm i) := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← eσ.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma map_rectDiagonal {k m r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (d : Fin r → R) (φ : R →+* S) :
    (Matrix.rectDiagonal k m d).map φ = Matrix.rectDiagonal k m (fun j ↦ φ (d j)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.rectDiagonal_def, Matrix.of_apply]
  split_ifs <;> simp

/-- Given a rectangular integer Smith normal form `(r, eρ, eσ, U, V, d)` of `A`, the kernel of
`A mod n` is `ZMod n`-linearly equivalent to `(Fin (m - r) → ZMod n) × Π j, ker (d j *)`. -/
noncomputable def congruenceKerEquivOfSNF {ρ σ : Type*}
    [Fintype σ] (A : Matrix ρ σ ℤ) (n : ℕ) {k m r : ℕ} (hrk : r ≤ k) (hrm : r ≤ m)
    (eρ : ρ ≃ Fin k) (eσ : σ ≃ Fin m) (U : GL (Fin k) ℤ) (V : GL (Fin m) ℤ)
    (d : Fin r → ℤ)
    (hSNF : (U : Matrix (Fin k) (Fin k) ℤ) * (A.reindex eρ eσ) *
        (V : Matrix (Fin m) (Fin m) ℤ) = Matrix.rectDiagonal k m d) :
    LinearMap.ker ((A.map (Int.castRingHom (ZMod n))).mulVecLin) ≃ₗ[ZMod n]
      (Fin (m - r) → ZMod n) ×
        ((j : Fin r) → LinearMap.ker (LinearMap.mulLeft (ZMod n) (d j : ZMod n))) := by
  let φ : ℤ →+* ZMod n := Int.castRingHom (ZMod n)
  let A_mod := A.map φ
  let A'_mod := (A.reindex eρ eσ).map φ
  let D_mod := (Matrix.rectDiagonal k m d).map φ
  let U_mod : GL (Fin k) (ZMod n) := Matrix.GeneralLinearGroup.map φ U
  let V_mod : GL (Fin m) (ZMod n) := Matrix.GeneralLinearGroup.map φ V
  have hD_mod : D_mod = (U_mod : Matrix (Fin k) (Fin k) (ZMod n)) * A'_mod *
      (V_mod : Matrix (Fin m) (Fin m) (ZMod n)) := by
    have hmap := congrArg (Matrix.map · φ) hSNF.symm
    rw [Matrix.map_mul, Matrix.map_mul] at hmap
    exact hmap
  have hmem_A' : ∀ x : σ → ZMod n, x ∈ LinearMap.ker A_mod.mulVecLin ↔
      (x ∘ eσ.symm) ∈ LinearMap.ker A'_mod.mulVecLin := by
    intro x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hx; ext i
      dsimp only [A'_mod, A_mod] at hx ⊢
      rw [reindex_map_mulVec_apply, hx]; rfl
    · intro hx; ext s
      have hs := congrFun hx (eρ s)
      dsimp only [A'_mod, A_mod] at hs ⊢
      rw [reindex_map_mulVec_apply, eρ.symm_apply_apply, Pi.zero_apply] at hs
      exact hs
  have hmem_D : ∀ y : Fin m → ZMod n, y ∈ LinearMap.ker A'_mod.mulVecLin ↔
      ((V_mod⁻¹ : GL (Fin m) (ZMod n)) : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ y ∈
        LinearMap.ker D_mod.mulVecLin := by
    intro y; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hmul : D_mod *ᵥ
          (((V_mod⁻¹ : GL (Fin m) (ZMod n)) : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ y) =
        (U_mod : Matrix (Fin k) (Fin k) (ZMod n)) *ᵥ (A'_mod *ᵥ y) := by
      rw [hD_mod, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hmul]
    constructor
    · intro hy; rw [hy, Matrix.mulVec_zero]
    · intro hy
      have hinv := congrArg (((U_mod⁻¹ : GL (Fin k) (ZMod n)) :
        Matrix (Fin k) (Fin k) (ZMod n)) *ᵥ ·) hy
      rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  have hD_mulVec : ∀ y : Fin m → ZMod n,
      D_mod *ᵥ y = 0 ↔ ∀ j : Fin r, (d j : ZMod n) * y ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = 0 := by
    intro y
    have hD_eq : D_mod = Matrix.rectDiagonal k m (fun j ↦ (d j : ZMod n)) := map_rectDiagonal d φ
    rw [hD_eq]
    constructor
    · intro h j
      have hj := congrFun h ⟨j.1, lt_of_lt_of_le j.2 hrk⟩
      rw [Matrix.rectDiagonal_mulVec_apply, Pi.zero_apply] at hj
      have hcond : j.1 < r ∧ j.1 < m := ⟨j.2, lt_of_lt_of_le j.2 hrm⟩
      simpa [hcond] using hj
    · intro hj; ext i; rw [Matrix.rectDiagonal_mulVec_apply, Pi.zero_apply]
      split_ifs with h
      · exact hj ⟨i.1, h.1⟩
      · rfl
  let toY : LinearMap.ker A_mod.mulVecLin → Fin m → ZMod n := fun x ↦
    ((V_mod⁻¹ : GL (Fin m) (ZMod n)) : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ (x.1 ∘ eσ.symm)
  have htoY_ker : ∀ x : LinearMap.ker A_mod.mulVecLin,
      ∀ j : Fin r, (d j : ZMod n) * toY x ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = 0 := fun x ↦
    (hD_mulVec (toY x)).mp
      (LinearMap.mem_ker.mp ((hmem_D (x.1 ∘ eσ.symm)).mp ((hmem_A' x.1).mp x.2)))
  exact
    { toFun := fun x ↦
        (fun t : Fin (m - r) ↦ toY x ⟨r + t.1, by omega⟩,
         fun j : Fin r ↦ ⟨toY x ⟨j.1, lt_of_lt_of_le j.2 hrm⟩, by
           rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]; exact htoY_ker x j⟩)
      invFun := fun p ↦
        let y : Fin m → ZMod n := fun c ↦
          if hc : c.1 < r then (p.2 ⟨c.1, hc⟩).1 else p.1 ⟨c.1 - r, by omega⟩
        ⟨(((V_mod : GL (Fin m) (ZMod n)) : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ y) ∘ eσ, by
          rw [hmem_A']
          have hcomp : (((V_mod : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ y) ∘ eσ) ∘ eσ.symm =
              (V_mod : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ y := by
            ext c; simp
          rw [hcomp, hmem_D, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec, LinearMap.mem_ker, Matrix.mulVecLin_apply, hD_mulVec]
          intro j
          have hker := LinearMap.mem_ker.mp (p.2 j).2
          rw [LinearMap.mulLeft_apply] at hker
          simpa [y, j.2] using hker⟩
      map_add' := fun x₁ x₂ ↦ by
        have hadd : ((x₁ + x₂ : LinearMap.ker A_mod.mulVecLin).1 ∘ eσ.symm) =
            (x₁.1 ∘ eσ.symm) + (x₂.1 ∘ eσ.symm) := rfl
        have htoY : toY (x₁ + x₂) = toY x₁ + toY x₂ := by
          dsimp only [toY]; rw [hadd, Matrix.mulVec_add]
        ext t <;> simp [htoY]
      map_smul' := fun a x ↦ by
        have hsmul : ((a • x : LinearMap.ker A_mod.mulVecLin).1 ∘ eσ.symm) =
            a • (x.1 ∘ eσ.symm) := rfl
        have htoY : toY (a • x) = a • toY x := by
          dsimp only [toY]; rw [hsmul, Matrix.mulVec_smul]
        ext t <;> simp [htoY]
      left_inv := fun x ↦ by
        ext s
        have hy : (fun c : Fin m ↦
            if hc : c.1 < r then toY x ⟨c.1, lt_of_lt_of_le hc hrm⟩
            else toY x ⟨r + (c.1 - r), by omega⟩) = toY x := by
          ext c
          split_ifs with hc
          · rfl
          · congr 1; ext; dsimp only; omega
        change ((V_mod : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ _) (eσ s) = x.1 s
        rw [hy]
        simp only [toY, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec, Function.comp_apply, eσ.symm_apply_apply]
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        have hV : ((V_mod⁻¹ : GL (Fin m) (ZMod n)) : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ
            ((V_mod : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ
              (fun c : Fin m ↦
                if hc : c.1 < r then (p₂ ⟨c.1, hc⟩).1 else p₁ ⟨c.1 - r, by omega⟩)) =
            fun c : Fin m ↦
              if hc : c.1 < r then (p₂ ⟨c.1, hc⟩).1 else p₁ ⟨c.1 - r, by omega⟩ := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]
        refine Prod.ext (funext fun t ↦ ?_) (funext fun j ↦ Subtype.ext ?_)
        · change ((((V_mod⁻¹ : GL (Fin m) (ZMod n)) : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ _)
            ⟨r + t.1, by omega⟩) = p₁ t
          have hcomp : (((V_mod : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ
              (fun c : Fin m ↦
                if hc : c.1 < r then (p₂ ⟨c.1, hc⟩).1 else p₁ ⟨c.1 - r, by omega⟩)) ∘ eσ) ∘
              eσ.symm =
              (V_mod : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ
                (fun c : Fin m ↦
                  if hc : c.1 < r then (p₂ ⟨c.1, hc⟩).1 else p₁ ⟨c.1 - r, by omega⟩) := by
            ext c; simp
          rw [hcomp, hV]; simp [Nat.not_lt.mpr (Nat.le_add_right r t.1)]
        · change ((((V_mod⁻¹ : GL (Fin m) (ZMod n)) : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ _)
            ⟨j.1, lt_of_lt_of_le j.2 hrm⟩) = (p₂ j).1
          have hcomp : (((V_mod : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ
              (fun c : Fin m ↦
                if hc : c.1 < r then (p₂ ⟨c.1, hc⟩).1 else p₁ ⟨c.1 - r, by omega⟩)) ∘ eσ) ∘
              eσ.symm =
              (V_mod : Matrix (Fin m) (Fin m) (ZMod n)) *ᵥ
                (fun c : Fin m ↦
                  if hc : c.1 < r then (p₂ ⟨c.1, hc⟩).1 else p₁ ⟨c.1 - r, by omega⟩) := by
            ext c; simp
          rw [hcomp, hV]; simp }

/-- For `n ≠ 0` and `a : ℤ`, the kernel of multiplication by `(a : ZMod n)` on `ZMod n` has
cardinality `Nat.gcd a.natAbs n`. -/
theorem natCard_ker_mulLeft_zmod (n : ℕ) [NeZero n] (a : ℤ) :
    Nat.card (LinearMap.ker (LinearMap.mulLeft (ZMod n) (a : ZMod n))) =
      Nat.gcd a.natAbs n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let g := Nat.gcd a.natAbs n
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right a.natAbs n
  have hg_dvd_a : g ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs n
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_n hn
  let q := n / g
  have hgq : g * q = n := Nat.mul_div_cancel' hg_dvd_n
  have hqg : q * g = n := by rw [mul_comm, hgq]
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hg_dvd_n) hg_pos
  have hcop : Nat.Coprime (a.natAbs / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
  have haq_dvd : (n : ℤ) ∣ a * (q : ℤ) := by
    refine Int.ofNat_dvd_left.mpr ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact ⟨a.natAbs / g, by
      calc a.natAbs * q = (g * (a.natAbs / g)) * q := by rw [Nat.mul_div_cancel' hg_dvd_a]
        _ = n * (a.natAbs / g) := by rw [← hgq]; ring⟩
  let e : Fin g ≃ LinearMap.ker (LinearMap.mulLeft (ZMod n) (a : ZMod n)) :=
    { toFun := fun t ↦ ⟨((q * t.1 : ℕ) : ZMod n), by
        rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← Int.cast_natCast, ← Int.cast_mul,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [← mul_assoc]; exact dvd_mul_of_dvd_left haq_dvd _⟩
      invFun := fun x ↦ ⟨x.1.val / q, Nat.div_lt_of_lt_mul (hqg.symm ▸ ZMod.val_lt x.1)⟩
      left_inv := fun t ↦ by
        ext; have hlt : q * t.1 < n := hqg ▸ Nat.mul_lt_mul_of_pos_left t.2 hq_pos
        change (((q * t.1 : ℕ) : ZMod n).val) / q = t.1
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hq_pos]
      right_inv := fun x ↦ by
        apply Subtype.ext
        have hx : (a : ZMod n) * x.1 = 0 := by
          have h := LinearMap.mem_ker.mp x.2; rwa [LinearMap.mulLeft_apply] at h
        rw [← ZMod.natCast_zmod_val x.1, ← Int.cast_natCast x.1.val, ← Int.cast_mul,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
        have hdvd_nat : n ∣ a.natAbs * x.1.val := by
          have h1 := Int.ofNat_dvd_left.mp hx; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
        have hqg_dvd : q ∣ (a.natAbs / g) * x.1.val := (Nat.mul_dvd_mul_iff_left hg_pos).mp <| by
          calc g * q = n := hgq
            _ ∣ a.natAbs * x.1.val := hdvd_nat
            _ = g * ((a.natAbs / g) * x.1.val) := by
              rw [← mul_assoc, Nat.mul_div_cancel' hg_dvd_a]
        change ((q * (x.1.val / q) : ℕ) : ZMod n) = x.1
        rw [Nat.mul_div_cancel' (hcop.symm.dvd_of_dvd_mul_left hqg_dvd), ZMod.natCast_zmod_val] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Cardinality of the kernel modulo `n ≠ 0` in terms of the Smith normal form parameters
`(m, r, d)`. -/
theorem natCard_congruenceKer_of_SNF {ρ σ : Type*}
    [Fintype σ] (A : Matrix ρ σ ℤ) (n : ℕ) [NeZero n]
    {k m r : ℕ} (hrk : r ≤ k) (hrm : r ≤ m)
    (eρ : ρ ≃ Fin k) (eσ : σ ≃ Fin m) (U : GL (Fin k) ℤ) (V : GL (Fin m) ℤ)
    (d : Fin r → ℤ)
    (hSNF : (U : Matrix (Fin k) (Fin k) ℤ) * (A.reindex eρ eσ) *
        (V : Matrix (Fin m) (Fin m) ℤ) = Matrix.rectDiagonal k m d) :
    Nat.card (LinearMap.ker ((A.map (Int.castRingHom (ZMod n))).mulVecLin)) =
      n ^ (m - r) * ∏ j : Fin r, Nat.gcd (d j).natAbs n := by
  classical
  rw [Nat.card_congr (congruenceKerEquivOfSNF A n hrk hrm eρ eσ U V d hSNF).toEquiv,
    Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.card_pi]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ natCard_ker_mulLeft_zmod n (d j)

end SmithNormalForm

/-! ### 3. Mersenne Prime Field Case -/

section MersennePrime

/-- When `n` is prime, `ZMod n` is ring-isomorphic to `GaloisField n 1`. -/
noncomputable def zmodRingEquivGaloisField (n : ℕ) [Fact (Nat.Prime n)] :
    ZMod n ≃+* GaloisField n 1 :=
  (GaloisField.equivZmodP n).symm.toRingEquiv

/-- Unfolding characterization of `zmodRingEquivGaloisField`. -/
theorem zmodRingEquivGaloisField_def (n : ℕ) [Fact (Nat.Prime n)] :
    zmodRingEquivGaloisField n = (GaloisField.equivZmodP n).symm.toRingEquiv := by
  unfold zmodRingEquivGaloisField; rfl

/-- Over `ZMod n` with `n` prime (in particular a Mersenne prime `n = 2 ^ m - 1`), the kernel
of `A_mod.mulVecLin` has dimension `Fintype.card σ - A_mod.rank`. -/
theorem finrank_ker_mulVecLin_zmod_prime {ρ σ : Type*} [Fintype σ]
    (n : ℕ) [Fact (Nat.Prime n)] (A_mod : Matrix ρ σ (ZMod n)) :
    Module.finrank (ZMod n) (LinearMap.ker A_mod.mulVecLin) = Fintype.card σ - A_mod.rank := by
  have h := A_mod.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h
  change A_mod.rank + Module.finrank (ZMod n) (LinearMap.ker A_mod.mulVecLin) = Fintype.card σ at h
  omega

/-- Over `ZMod n` with `n` prime, the kernel of `A_mod.mulVecLin` has cardinality
`n ^ (Fintype.card σ - A_mod.rank)`. -/
theorem natCard_ker_mulVecLin_zmod_prime {ρ σ : Type*} [Fintype σ]
    (n : ℕ) [Fact (Nat.Prime n)] (A_mod : Matrix ρ σ (ZMod n)) :
    Nat.card (LinearMap.ker A_mod.mulVecLin) = n ^ (Fintype.card σ - A_mod.rank) := by
  classical
  have : Finite (LinearMap.ker A_mod.mulVecLin) := Subtype.finite
  let : Fintype (LinearMap.ker A_mod.mulVecLin) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod n), ZMod.card,
    finrank_ker_mulVecLin_zmod_prime]

end MersennePrime

end Papers.arxiv_2510_25583
