module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bixuan Liu, "Identifiability of VAR(1) model in a stationary setting", arXiv:2504.03466,
https://arxiv.org/abs/2504.03466. Original paper copyright (c) 2026 Bixuan Liu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_03466.MaximalClasses
public import Papers.arxiv_2504_03466.Model

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Schur-Complement Matrices and Analyticity Support (`arXiv:2504.03466`)

This internal support module provides the non-loop edge indexing, Schur-complement matrices `B_G`
and `B_G'`, Appendix I/J Schur-complement rank reductions, analyticity of polynomial-cleared
`ΣΛ` entries, and generic diagonal non-vanishing (`measure_setOf_sigmaOf_mul_diag_eq_zero`,
`measure_setOf_bGPrimeMatrix_det_eq_zero`) for `Papers.arxiv_2504_03466.ModelDimension`.

## Main declarations

- `Papers.arxiv_2504_03466.NonLoopEdgeIdx`, `Papers.arxiv_2504_03466.card_nonLoopEdgeIdx_eq`,
  `Papers.arxiv_2504_03466.edgeIdxEquiv`, `Papers.arxiv_2504_03466.card_edgeIdx_eq`,
  `Papers.arxiv_2504_03466.paramIdxEquiv`, `Papers.arxiv_2504_03466.card_paramIdx_eq`
- `Papers.arxiv_2504_03466.bGColPair`, `Papers.arxiv_2504_03466.bGMatrix`,
  `Papers.arxiv_2504_03466.bGMatrix_comm`,
  `Papers.arxiv_2504_03466.det_bGMatrix_omega`,
  `Papers.arxiv_2504_03466.rank_bGMatrix_eq_iff_det_ne_zero`,
  `Papers.arxiv_2504_03466.nrCount_le_rank_psiB_of_bGMatrix_det_ne_zero`,
  `Papers.arxiv_2504_03466.nrCount_le_rank_jacobianMatrix_of_bGMatrix_det_ne_zero`,
  `Papers.arxiv_2504_03466.rank_jacobianMatrix_eq_nrCount_of_bGMatrix_det_ne_zero`,
  `Papers.arxiv_2504_03466.rank_jacobianMatrix_eq_nrCount_of_rank_bGMatrix_eq`
- `Papers.arxiv_2504_03466.bGPrimeMatrix`, `Papers.arxiv_2504_03466.det_bGPrimeMatrix_omega`,
  `Papers.arxiv_2504_03466.rank_bGPrimeMatrix_eq_iff_det_ne_zero`,
  `Papers.arxiv_2504_03466.edgeCount_le_rank_psiB_of_bGPrimeMatrix_det_ne_zero`,
  `Papers.arxiv_2504_03466.edgeCount_le_rank_jacobianMatrix_of_bGPrimeMatrix_det_ne_zero`,
  `Papers.arxiv_2504_03466.rank_jacobianMatrix_eq_ncPrime_of_bGPrimeMatrix_det_ne_zero`
- `Papers.arxiv_2504_03466.measure_setOf_sigmaOf_mul_diag_eq_zero`,
  `Papers.arxiv_2504_03466.exists_mem_edgeSpaceOpen_bGPrimeMatrix_det_ne_zero`,
  `Papers.arxiv_2504_03466.measure_setOf_bGPrimeMatrix_det_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2504.03466`):
  - `\label{def:B_G_1}`: `bGColPair`, `bGMatrix`, `bGMatrix_comm`.
  - `\label{lem:rank_J_B_nr}` & Appendix I:
    `nrCount_le_rank_psiB_of_bGMatrix_det_ne_zero`,
    `nrCount_le_rank_jacobianMatrix_of_bGMatrix_det_ne_zero`,
    `rank_jacobianMatrix_eq_nrCount_of_bGMatrix_det_ne_zero`,
    `rank_jacobianMatrix_eq_nrCount_of_rank_bGMatrix_eq`.
  - Appendix J (`\label{app:prf_2_thm_rank_no_multi_edges}`, `B_G'` and `\label{lem:B_G_rank_nc'}`):
    `bGPrimeMatrix`, `edgeCount_le_rank_psiB_of_bGPrimeMatrix_det_ne_zero`,
    `edgeCount_le_rank_jacobianMatrix_of_bGPrimeMatrix_det_ne_zero`,
    `rank_jacobianMatrix_eq_ncPrime_of_bGPrimeMatrix_det_ne_zero`,
    `exists_mem_edgeSpaceOpen_bGPrimeMatrix_det_ne_zero`,
    `measure_setOf_bGPrimeMatrix_det_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Kronecker ENNReal NNReal Topology

namespace Papers.arxiv_2504_03466

/-! ### 1. Non-Loop Edge Indexing and Parameter Decompositions -/

section NonLoopEdgesAndIndexing

variable {V : Type*}

/-- Index type of non-loop directed edges `(i, j)` of `G` with `i ≠ j`. -/
abbrev NonLoopEdgeIdx (G : Digraph V) := {e : V × V // e.1 ≠ e.2 ∧ G.Adj e.1 e.2}

/-- Canonical `Fintype` instance on `NonLoopEdgeIdx G` derived from `[Fintype (EdgeIdx G)]`. -/
scoped instance instFintypeNonLoopEdgeIdx [DecidableEq V] (G : Digraph V) [Fintype (EdgeIdx G)] :
    Fintype (NonLoopEdgeIdx G) :=
  Fintype.ofEquiv {e : EdgeIdx G // e.1.1 ≠ e.1.2}
    { toFun := fun ⟨⟨uv, hadj⟩, hne⟩ ↦ ⟨uv, hne, hadj⟩
      invFun := fun ⟨uv, hne, hadj⟩ ↦ ⟨⟨uv, hadj⟩, hne⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Ordered vertex pair `(a, b)` associated with a column index of `bGMatrix G k₀ l₀`:
`(e.1.1, e.1.2)` for `Sum.inl e` (`e : NonLoopEdgeIdx G`) and `(k₀, l₀)` for `Sum.inr ()`. -/
def bGColPair {G : Digraph V} (k₀ l₀ : V) : NonLoopEdgeIdx G ⊕ Unit → V × V
  | Sum.inl e => e.1
  | Sum.inr () => (k₀, l₀)

theorem bGColPair_def {G : Digraph V} (k₀ l₀ : V) (c : NonLoopEdgeIdx G ⊕ Unit) :
    bGColPair k₀ l₀ c = match c with | Sum.inl e => e.1 | Sum.inr () => (k₀, l₀) := rfl

@[simp, grind =] theorem bGColPair_inl {G : Digraph V} (k₀ l₀ : V) (e : NonLoopEdgeIdx G) :
    bGColPair k₀ l₀ (Sum.inl e) = e.1 := rfl

@[simp, grind =] theorem bGColPair_inr (G : Digraph V) (k₀ l₀ : V) (u : Unit) :
    bGColPair (G := G) k₀ l₀ (Sum.inr u) = (k₀, l₀) := by cases u; rfl

/-- Equivalence decomposing `EdgeIdx G` into self-loops `V` and non-loop edges `NonLoopEdgeIdx G`
when `HasSelfLoops G`. -/
def edgeIdxEquiv [DecidableEq V] {G : Digraph V} (hloop : HasSelfLoops G) :
    V ⊕ NonLoopEdgeIdx G ≃ EdgeIdx G where
  toFun
    | Sum.inl u => ⟨(u, u), hloop.adj u⟩
    | Sum.inr e => ⟨e.1, e.2.2⟩
  invFun e := if h : e.1.1 = e.1.2 then Sum.inl e.1.1 else Sum.inr ⟨e.1, h, e.2⟩
  left_inv
    | Sum.inl u => by simp
    | Sum.inr ⟨⟨_, _⟩, hne, _⟩ => by simp [hne]
  right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by
    by_cases h : a = b
    · subst h; simp
    · simp [h]

@[simp] theorem edgeIdxEquiv_inl [DecidableEq V] {G : Digraph V} (hloop : HasSelfLoops G)
    (u : V) : edgeIdxEquiv hloop (Sum.inl u) = ⟨(u, u), hloop.adj u⟩ := rfl

@[simp] theorem edgeIdxEquiv_inr [DecidableEq V] {G : Digraph V} (hloop : HasSelfLoops G)
    (e : NonLoopEdgeIdx G) : edgeIdxEquiv hloop (Sum.inr e) = ⟨e.1, e.2.2⟩ := rfl

/-- Equivalence decomposing `ParamIdx G` into self-loop rows `V` and remaining parameter rows
`NonLoopEdgeIdx G ⊕ Unit` when `HasSelfLoops G`. -/
def paramIdxEquiv [DecidableEq V] {G : Digraph V} (hloop : HasSelfLoops G) :
    V ⊕ (NonLoopEdgeIdx G ⊕ Unit) ≃ ParamIdx G :=
  (Equiv.sumAssoc V (NonLoopEdgeIdx G) Unit).symm.trans
    (Equiv.sumCongr (edgeIdxEquiv hloop) (Equiv.refl Unit))

@[simp] theorem paramIdxEquiv_inl [DecidableEq V] {G : Digraph V} (hloop : HasSelfLoops G)
    (u : V) : paramIdxEquiv hloop (Sum.inl u) = Sum.inl ⟨(u, u), hloop.adj u⟩ := rfl

@[simp] theorem paramIdxEquiv_inr_inl [DecidableEq V] {G : Digraph V} (hloop : HasSelfLoops G)
    (e : NonLoopEdgeIdx G) :
    paramIdxEquiv hloop (Sum.inr (Sum.inl e)) = Sum.inl ⟨e.1, e.2.2⟩ := rfl

@[simp] theorem paramIdxEquiv_inr_inr [DecidableEq V] {G : Digraph V} (hloop : HasSelfLoops G)
    (u : Unit) : paramIdxEquiv hloop (Sum.inr (Sum.inr u)) = Sum.inr u := rfl

/-- The cardinality of `NonLoopEdgeIdx G` equals `nonLoopEdgeCount G`. -/
theorem card_nonLoopEdgeIdx_eq [Fintype V] [DecidableEq V] (G : Digraph V) [Fintype (EdgeIdx G)] :
    Fintype.card (NonLoopEdgeIdx G) = nonLoopEdgeCount G := by
  rw [nonLoopEdgeCount_def, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun e : NonLoopEdgeIdx G ↦
      (⟨e.1, mem_nonLoopEdgeFinset_iff.mpr e.2⟩ : ↥(nonLoopEdgeFinset G))) ⟨?_, ?_⟩
  · intro _ _ h; exact Subtype.ext (congrArg (fun x : ↥(nonLoopEdgeFinset G) ↦ x.1) h)
  · rintro ⟨uv, huv⟩; exact ⟨⟨uv, mem_nonLoopEdgeFinset_iff.mp huv⟩, rfl⟩

/-- The cardinality of `EdgeIdx G` equals `edgeCount G`. -/
theorem card_edgeIdx_eq [Fintype V] (G : Digraph V) [Fintype (EdgeIdx G)] :
    Fintype.card (EdgeIdx G) = edgeCount G := by
  rw [edgeCount_def, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun e : EdgeIdx G ↦
      (⟨e.1, mem_edgeFinset_iff.mpr e.2⟩ : ↥(edgeFinset G))) ⟨?_, ?_⟩
  · intro _ _ h; exact Subtype.ext (congrArg (fun x : ↥(edgeFinset G) ↦ x.1) h)
  · rintro ⟨uv, huv⟩; exact ⟨⟨uv, mem_edgeFinset_iff.mp huv⟩, rfl⟩

/-- The cardinality of `ParamIdx G` equals `nrCount G`. -/
theorem card_paramIdx_eq [Fintype V] (G : Digraph V) [Fintype (EdgeIdx G)] :
    Fintype.card (ParamIdx G) = nrCount G := by
  rw [nrCount_def, Fintype.card_sum, card_edgeIdx_eq, Fintype.card_unit]

end NonLoopEdgesAndIndexing

/-! ### 2. Submatrix Rank Helpers and Support Upper Bound -/

section SubmatrixAndUpperBound

private lemma rank_submatrix_cols_le {R m n n' : Type*} [Field R] [Finite m] [Fintype n]
    [Fintype n'] (A : Matrix m n R) (g : n' → n) : (A.submatrix id g).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨c, rfl⟩; exact ⟨g c, rfl⟩

private lemma rank_submatrix_le {R m n m' n' : Type*} [Field R] [Finite m] [Fintype n]
    [Finite m'] [Fintype n'] (M : Matrix m n R) (f : m' → m) (g : n' → n) :
    (M.submatrix f g).rank ≤ M.rank := by
  cases nonempty_fintype m; cases nonempty_fintype m'
  calc (M.submatrix f g).rank = ((M.submatrix f id).submatrix id g).rank := rfl
    _ ≤ (M.submatrix f id).rank := rank_submatrix_cols_le (M.submatrix f id) g
    _ = ((M.submatrix f id)ᵀ).rank := (Matrix.rank_transpose _).symm
    _ = (Mᵀ.submatrix id f).rank := rfl
    _ ≤ Mᵀ.rank := rank_submatrix_cols_le Mᵀ f
    _ = M.rank := Matrix.rank_transpose M

private lemma rank_eq_card_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : M.rank = Fintype.card n ↔ M.det ≠ 0 := by
  constructor
  · intro hr hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi] at hsum
    change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card n at hsum
    have hbot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hmem : v ∈ LinearMap.ker M.mulVecLin := hv0
    rw [hbot, Submodule.mem_bot] at hmem; exact hv_ne hmem
  · intro hdet
    exact Matrix.rank_of_isUnit M
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))

private lemma reflTransGen_of_pow_ne_zero {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    {Λ : Matrix V V ℝ} (hΛ : SupportedOn G Λ) :
    ∀ {k : ℕ} {a b : V}, (Λ ^ k) a b ≠ 0 → Relation.ReflTransGen G.Adj a b
  | 0, a, b, hne => by
    have hab : a = b := by by_contra h; exact hne (by simp [h])
    subst hab; exact .refl
  | k + 1, a, b, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨c, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hadj : G.Adj c b := by
      by_contra hnot; exact right_ne_zero_of_mul hmul (supportedOn_iff.mp hΛ c b hnot)
    exact (reflTransGen_of_pow_ne_zero hΛ (left_ne_zero_of_mul hmul)).tail hadj

private lemma sigmaOf_mul_eq_zero_of_not_sameMaximalClass {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {Λ : Matrix V V ℝ} (hρ : realSpectralRadius Λ < 1) (hΛ : SupportedOn G Λ)
    (ω : ℝ) {i j : V} (hnot : ¬ SameMaximalClass G i j) : (sigmaOf Λ ω * Λ) i j = 0 := by
  rw [sigmaOf_mul_apply_eq_tsum hρ ω i j]
  suffices hzero : ∀ s : V, ∀ k : ℕ, ∀ l : V, (Λ ^ k) l i * (Λ ^ k) l s * Λ s j = 0 by simp [hzero]
  intro s k l; by_contra hne
  have hadj : G.Adj s j := by
    by_contra hnadj; exact right_ne_zero_of_mul hne (supportedOn_iff.mp hΛ s j hnadj)
  exact hnot (sameMaximalClass_iff_exists_common_ancestor.mpr
    ⟨l, reflTransGen_of_pow_ne_zero hΛ (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
      (reflTransGen_of_pow_ne_zero hΛ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))).tail
        hadj⟩)

private lemma psiProj_extBMatrix_eq_zero_of_not_sameMaximalClass {V : Type*} [Fintype V]
    [DecidableEq V] {G : Digraph V} {Λ : Matrix V V ℝ} (hρ : realSpectralRadius Λ < 1)
    (hΛ : SupportedOn G Λ) (ω : ℝ) (r : ParamIdx G) {a b : V}
    (hnot : ¬ SameMaximalClass G a b) : psiProj G (extBMatrix Λ ω) r (a, b) = 0 := by
  rcases r with ⟨⟨i, j⟩, hij⟩ | ⟨⟩
  · rw [psiProj_apply_inl, extBMatrix_inl_apply]
    have h1 : (if j = b then (sigmaOf Λ ω * Λ) i a else 0) = 0 := by
      split_ifs with hjb
      · subst hjb; refine sigmaOf_mul_eq_zero_of_not_sameMaximalClass hρ hΛ ω fun hmc ↦ hnot ?_
        obtain ⟨l, hli, hla⟩ := sameMaximalClass_iff_exists_common_ancestor.mp hmc
        exact sameMaximalClass_iff_exists_common_ancestor.mpr ⟨l, hla, hli.tail hij⟩
      · rfl
    have h2 : (if j = a then (sigmaOf Λ ω * Λ) i b else 0) = 0 := by
      split_ifs with hja
      · subst hja; refine sigmaOf_mul_eq_zero_of_not_sameMaximalClass hρ hΛ ω fun hmc ↦ hnot ?_
        obtain ⟨l, hli, hlb⟩ := sameMaximalClass_iff_exists_common_ancestor.mp hmc
        exact sameMaximalClass_iff_exists_common_ancestor.mpr ⟨l, hli.tail hij, hlb⟩
      · rfl
    rw [h1, h2, add_zero]
  · rw [psiProj_apply_inr, extBMatrix_inr_apply]
    have hne : a ≠ b := by rintro rfl; exact hnot (SameMaximalClass.refl G a)
    simp [hne]

/-- Support upper bound: for every `Λ` with `realSpectralRadius Λ < 1` and `SupportedOn G Λ`,
`(jacobianMatrix G Λ ω).rank ≤ ncPrime G`. -/
lemma rank_jacobianMatrix_le_ncPrime {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {Λ : Matrix V V ℝ} (hρ : realSpectralRadius Λ < 1) (hΛ : SupportedOn G Λ)
    (ω : ℝ) : (jacobianMatrix G Λ ω).rank ≤ ncPrime G := by
  classical
  rw [rank_jacobianMatrix_eq_rank_psiB G (isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one hρ)
    ω, Matrix.rank_eq_finrank_span_cols, ncPrime_def]
  let P := psiProj G (extBMatrix Λ ω)
  have hex : ∀ q : ↥(unorderedPairsSameMC G), ∃ ab : V × V, s(ab.1, ab.2) = q.1 := by
    rintro ⟨p, _⟩; induction p using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩
  let rep : ↥(unorderedPairsSameMC G) → V × V := fun q ↦ Classical.choose (hex q)
  have hrep : ∀ q : ↥(unorderedPairsSameMC G), s((rep q).1, (rep q).2) = q.1 :=
    fun q ↦ Classical.choose_spec (hex q)
  have hspan : Submodule.span ℝ (Set.range P.col) ≤
      Submodule.span ℝ (Set.range fun q : ↥(unorderedPairsSameMC G) ↦ P.col (rep q)) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨a, b⟩, rfl⟩
    by_cases hmc : SameMaximalClass G a b
    · let q : ↥(unorderedPairsSameMC G) := ⟨s(a, b), mem_unorderedPairsSameMC_mk.mpr hmc⟩
      have hcol_eq : P.col (a, b) = P.col (rep q) := by
        ext r; rcases Sym2.eq_iff.mp (hrep q) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
        · rw [← h1, ← h2]
          rcases r with e | ⟨⟩
          · exact extBMatrix_swap Λ ω (Sum.inl ⟨e.1, trivial⟩) (rep q).2 (rep q).1
          · exact extBMatrix_swap Λ ω (Sum.inr ()) (rep q).2 (rep q).1
      rw [hcol_eq]; exact Submodule.subset_span ⟨q, rfl⟩
    · have hzero : P.col (a, b) = 0 := by
        ext r; exact psiProj_extBMatrix_eq_zero_of_not_sameMaximalClass hρ hΛ ω r hmc
      rw [hzero]; exact Submodule.zero_mem _
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range P.col))
      ≤ Module.finrank ℝ
          (Submodule.span ℝ (Set.range fun q : ↥(unorderedPairsSameMC G) ↦ P.col (rep q))) :=
        Submodule.finrank_mono hspan
    _ ≤ Fintype.card ↥(unorderedPairsSameMC G) := by
        refine (finrank_span_le_card _).trans ?_; rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by rw [Finset.card_univ])
    _ = (unorderedPairsSameMC G).card := Fintype.card_coe _

end SubmatrixAndUpperBound

/-! ### 3. Case 1 (`n_r ≤ n_c'`): Matrix `B_G` (`def:B_G_1`) and Appendix I (`lem:rank_J_B_nr`) -/

section BGMatrixAndRank

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `(E_G' + 1) × (E_G' + 1)` Schur-complement matrix `B_G` associated with a non-adjacent
pair `(k₀, l₀)`. -/
noncomputable def bGMatrix (G : Digraph V) (k₀ l₀ : V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    Matrix (NonLoopEdgeIdx G ⊕ Unit) (NonLoopEdgeIdx G ⊕ Unit) ℝ :=
  let SL := sigmaOf Λ ω * Λ
  Matrix.of fun r c ↦
    let ab := bGColPair k₀ l₀ c
    match r with
    | Sum.inl e =>
      (if e.1.2 = ab.1 then SL e.1.1 ab.2 * SL e.1.2 e.1.2 - SL e.1.1 e.1.2 * SL e.1.2 ab.2
        else 0) +
      (if e.1.2 = ab.2 then SL e.1.1 ab.1 * SL e.1.2 e.1.2 - SL e.1.1 e.1.2 * SL e.1.2 ab.1
        else 0)
    | Sum.inr () =>
      SL ab.1 ab.2 * (SL ab.1 ab.1)⁻¹ + SL ab.2 ab.1 * (SL ab.2 ab.2)⁻¹

theorem bGMatrix_def (G : Digraph V) (k₀ l₀ : V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    bGMatrix G k₀ l₀ Λ ω =
      let SL := sigmaOf Λ ω * Λ
      Matrix.of fun r c ↦
        let ab := bGColPair k₀ l₀ c
        match r with
        | Sum.inl e =>
          (if e.1.2 = ab.1 then SL e.1.1 ab.2 * SL e.1.2 e.1.2 - SL e.1.1 e.1.2 * SL e.1.2 ab.2
            else 0) +
          (if e.1.2 = ab.2 then SL e.1.1 ab.1 * SL e.1.2 e.1.2 - SL e.1.1 e.1.2 * SL e.1.2 ab.1
            else 0)
        | Sum.inr () =>
          SL ab.1 ab.2 * (SL ab.1 ab.1)⁻¹ + SL ab.2 ab.1 * (SL ab.2 ab.2)⁻¹ := rfl

@[simp, grind =] theorem bGMatrix_inl_apply (G : Digraph V) (k₀ l₀ : V) (Λ : Matrix V V ℝ)
    (ω : ℝ) (e : NonLoopEdgeIdx G) (c : NonLoopEdgeIdx G ⊕ Unit) :
    bGMatrix G k₀ l₀ Λ ω (Sum.inl e) c =
      (if e.1.2 = (bGColPair k₀ l₀ c).1 then
        (sigmaOf Λ ω * Λ) e.1.1 (bGColPair k₀ l₀ c).2 * (sigmaOf Λ ω * Λ) e.1.2 e.1.2 -
          (sigmaOf Λ ω * Λ) e.1.1 e.1.2 * (sigmaOf Λ ω * Λ) e.1.2 (bGColPair k₀ l₀ c).2
      else 0) +
      (if e.1.2 = (bGColPair k₀ l₀ c).2 then
        (sigmaOf Λ ω * Λ) e.1.1 (bGColPair k₀ l₀ c).1 * (sigmaOf Λ ω * Λ) e.1.2 e.1.2 -
          (sigmaOf Λ ω * Λ) e.1.1 e.1.2 * (sigmaOf Λ ω * Λ) e.1.2 (bGColPair k₀ l₀ c).1
      else 0) := rfl

@[simp, grind =] theorem bGMatrix_inr_apply (G : Digraph V) (k₀ l₀ : V) (Λ : Matrix V V ℝ)
    (ω : ℝ) (u : Unit) (c : NonLoopEdgeIdx G ⊕ Unit) :
    bGMatrix G k₀ l₀ Λ ω (Sum.inr u) c =
      (sigmaOf Λ ω * Λ) (bGColPair k₀ l₀ c).1 (bGColPair k₀ l₀ c).2 *
        ((sigmaOf Λ ω * Λ) (bGColPair k₀ l₀ c).1 (bGColPair k₀ l₀ c).1)⁻¹ +
      (sigmaOf Λ ω * Λ) (bGColPair k₀ l₀ c).2 (bGColPair k₀ l₀ c).1 *
        ((sigmaOf Λ ω * Λ) (bGColPair k₀ l₀ c).2 (bGColPair k₀ l₀ c).2)⁻¹ := by cases u; rfl

/-- `bGMatrix G k₀ l₀ Λ ω` depends only on the unordered pair `s(k₀, l₀)`. -/
theorem bGMatrix_comm (G : Digraph V) (k₀ l₀ : V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    bGMatrix G k₀ l₀ Λ ω = bGMatrix G l₀ k₀ Λ ω := by
  ext r c; rcases c with e | u
  · rcases r with e' | ⟨⟩ <;> rfl
  · rcases r with e' | ⟨⟩ <;> simp only [bGMatrix_inl_apply, bGMatrix_inr_apply, bGColPair_inr,
      add_comm]

/-- Scaling of `det(B_G)` in the noise variance `ω ≠ 0`. -/
theorem det_bGMatrix_omega (G : Digraph V) [Fintype (EdgeIdx G)] (k₀ l₀ : V) (Λ : Matrix V V ℝ)
    {ω : ℝ} (hω : ω ≠ 0) :
    (bGMatrix G k₀ l₀ Λ ω).det =
      (ω ^ 2) ^ nonLoopEdgeCount G * (bGMatrix G k₀ l₀ Λ 1).det := by
  have hsl : sigmaOf Λ ω * Λ = ω • (sigmaOf Λ 1 * Λ) := by
    rw [sigmaOf_smul_omega, Matrix.smul_mul]
  let D : Matrix (NonLoopEdgeIdx G ⊕ Unit) (NonLoopEdgeIdx G ⊕ Unit) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ ω ^ 2) (fun _ ↦ (1 : ℝ)))
  have hfac : bGMatrix G k₀ l₀ Λ ω = D * bGMatrix G k₀ l₀ Λ 1 := by
    ext r c; dsimp only [D]; rw [Matrix.diagonal_mul]
    rcases r with e | u
    · simp only [Sum.elim_inl, bGMatrix_inl_apply, hsl, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp only [Sum.elim_inr, one_mul, bGMatrix_inr_apply, hsl, Matrix.smul_apply, smul_eq_mul]
      have hcancel : ∀ x y : ℝ, (ω * x) * (ω * y)⁻¹ = x * y⁻¹ := fun x y ↦ by
        rw [mul_inv_rev, mul_comm ω x, mul_assoc x ω (y⁻¹ * ω⁻¹), ← mul_assoc ω y⁻¹ ω⁻¹,
          mul_comm ω y⁻¹, mul_assoc y⁻¹ ω ω⁻¹, mul_inv_cancel₀ hω, mul_one]
      rw [hcancel, hcancel]
  rw [hfac, Matrix.det_mul]; dsimp only [D]
  rw [Matrix.det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    card_nonLoopEdgeIdx_eq, Fintype.card_unit, one_pow, mul_one]

/-- Full-rank characterization of the square matrix `bGMatrix G k₀ l₀ Λ ω`. -/
theorem rank_bGMatrix_eq_iff_det_ne_zero (G : Digraph V) [Fintype (EdgeIdx G)] (k₀ l₀ : V)
    (Λ : Matrix V V ℝ) (ω : ℝ) :
    (bGMatrix G k₀ l₀ Λ ω).rank = nonLoopEdgeCount G + 1 ↔
      (bGMatrix G k₀ l₀ Λ ω).det ≠ 0 := by
  have hcard : Fintype.card (NonLoopEdgeIdx G ⊕ Unit) = nonLoopEdgeCount G + 1 := by
    rw [Fintype.card_sum, card_nonLoopEdgeIdx_eq, Fintype.card_unit]
  rw [← hcard]; exact rank_eq_card_iff_det_ne_zero (bGMatrix G k₀ l₀ Λ ω)

/-- **Appendix I Schur-complement reduction**: when `HasSelfLoops G`,
`k₀ ≠ l₀`, every diagonal entry of `sigmaOf Λ ω * Λ` is nonzero, and `det(B_G) ≠ 0`, the projected
inhomogeneous matrix `psiProj G (extBMatrix Λ ω)` has rank at least `nrCount G`. -/
theorem nrCount_le_rank_psiB_of_bGMatrix_det_ne_zero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) {k₀ l₀ : V} (hne : k₀ ≠ l₀) {Λ : Matrix V V ℝ} {ω : ℝ}
    (hdiag : ∀ u : V, (sigmaOf Λ ω * Λ) u u ≠ 0)
    (hdet : (bGMatrix G k₀ l₀ Λ ω).det ≠ 0) :
    nrCount G ≤ (psiProj G (extBMatrix Λ ω)).rank := by
  let SL := sigmaOf Λ ω * Λ
  let colMap : V ⊕ (NonLoopEdgeIdx G ⊕ Unit) → V × V :=
    Sum.elim (fun v ↦ (v, v)) (bGColPair k₀ l₀)
  let M := (psiProj G (extBMatrix Λ ω)).submatrix (paramIdxEquiv hloop) colMap
  let A : Matrix V V ℝ := Matrix.diagonal (fun u ↦ 2 * SL u u)
  let B : Matrix V (NonLoopEdgeIdx G ⊕ Unit) ℝ := Matrix.of fun u c ↦
    (if u = (bGColPair k₀ l₀ c).2 then SL u (bGColPair k₀ l₀ c).1 else 0) +
      (if u = (bGColPair k₀ l₀ c).1 then SL u (bGColPair k₀ l₀ c).2 else 0)
  let C : Matrix (NonLoopEdgeIdx G ⊕ Unit) V ℝ := Matrix.of fun r v ↦ match r with
    | Sum.inl e => if e.1.2 = v then 2 * SL e.1.1 e.1.2 else 0
    | Sum.inr () => 1
  let D : Matrix (NonLoopEdgeIdx G ⊕ Unit) (NonLoopEdgeIdx G ⊕ Unit) ℝ := Matrix.of fun r c ↦
    match r with
    | Sum.inl e =>
      (if e.1.2 = (bGColPair k₀ l₀ c).2 then SL e.1.1 (bGColPair k₀ l₀ c).1 else 0) +
        (if e.1.2 = (bGColPair k₀ l₀ c).1 then SL e.1.1 (bGColPair k₀ l₀ c).2 else 0)
    | Sum.inr () => 0
  have hcol_ne : ∀ c : NonLoopEdgeIdx G ⊕ Unit, (bGColPair k₀ l₀ c).1 ≠ (bGColPair k₀ l₀ c).2 := by
    rintro (e | ⟨⟩); exacts [e.2.1, hne]
  have hM_blocks : M = Matrix.fromBlocks A B C D := by
    ext r c; rcases r with u | (e | ⟨⟩) <;> rcases c with v | c₂
    · dsimp only [M, A, colMap, SL]
      simp only [Matrix.submatrix_apply, paramIdxEquiv_inl, Sum.elim_inl, psiProj_apply_inl,
        extBMatrix_inl_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
      by_cases huv : u = v <;> simp [huv, two_mul]
    · dsimp only [M, B, colMap, SL]
      rw [Matrix.submatrix_apply, paramIdxEquiv_inl, Sum.elim_inr, psiProj_apply_inl,
        ← Prod.mk.eta (p := bGColPair k₀ l₀ c₂), extBMatrix_inl_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply]
    · dsimp only [M, C, colMap, SL]
      simp only [Matrix.submatrix_apply, paramIdxEquiv_inr_inl, Sum.elim_inl, psiProj_apply_inl,
        extBMatrix_inl_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      by_cases hev : e.1.2 = v <;> simp [hev, two_mul]
    · dsimp only [M, D, colMap, SL]
      rw [Matrix.submatrix_apply, paramIdxEquiv_inr_inl, Sum.elim_inr, psiProj_apply_inl,
        ← Prod.mk.eta (p := bGColPair k₀ l₀ c₂), extBMatrix_inl_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
    · dsimp only [M, C, colMap]
      rw [Matrix.submatrix_apply, paramIdxEquiv_inr_inr, Sum.elim_inl, psiProj_apply_inr,
        extBMatrix_inr_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    · dsimp only [M, D, colMap]
      rw [Matrix.submatrix_apply, paramIdxEquiv_inr_inr, Sum.elim_inr, psiProj_apply_inr,
        ← Prod.mk.eta (p := bGColPair k₀ l₀ c₂), extBMatrix_inr_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hcol_ne c₂)),
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr <| isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun u _ ↦ mul_ne_zero two_ne_zero (hdiag u)
  have hA_inv : A⁻¹ = Matrix.diagonal (fun u ↦ (2 * SL u u)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [A]; rw [Matrix.diagonal_mul_diagonal]
    ext u v; by_cases huv : u = v
    · subst huv; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero (hdiag u))
    · simp [huv]
  let S : Matrix (NonLoopEdgeIdx G ⊕ Unit) (NonLoopEdgeIdx G ⊕ Unit) ℝ :=
    Matrix.diagonal (Sum.elim (fun e ↦ SL e.1.2 e.1.2) (fun _ ↦ (-2 : ℝ)))
  have hS_det : IsUnit S.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    rintro (e | ⟨⟩) _; exacts [hdiag e.1.2, by norm_num]
  have hschur : S * (D - C * A⁻¹ * B) = bGMatrix G k₀ l₀ Λ ω := by
    ext r c; dsimp only [S]; rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.mul_apply]
    rcases r with e | ⟨⟩
    · have hCA : ∀ v : V, (C * A⁻¹) (Sum.inl e) v =
          if e.1.2 = v then SL e.1.1 e.1.2 * (SL e.1.2 e.1.2)⁻¹ else 0 := fun v ↦ by
        rw [hA_inv, Matrix.mul_diagonal]; simp only [C, Matrix.of_apply]
        split_ifs with hev
        · subst hev; rw [mul_inv_rev]; ring
        · simp
      simp_rw [hCA]
      rw [Finset.sum_eq_single e.1.2 (fun v _ hv ↦ by simp [hv.symm]) (by simp)]
      simp only [Sum.elim_inl, D, B, Matrix.of_apply, ite_true, bGMatrix_inl_apply]
      dsimp only [SL]
      have halg : ∀ x y d b : ℝ, x ≠ 0 → x * (d - y * x⁻¹ * b) = d * x - y * b :=
        fun x y d b hx ↦ by
          calc x * (d - y * x⁻¹ * b) = d * x - y * b * (x * x⁻¹) := by ring
            _ = d * x - y * b := by rw [mul_inv_cancel₀ hx, mul_one]
      rw [halg _ _ _ _ (hdiag e.1.2)]; split_ifs <;> ring
    · have hCA : ∀ v : V, (C * A⁻¹) (Sum.inr ()) v = (2 * SL v v)⁻¹ := fun v ↦ by
        rw [hA_inv, Matrix.mul_diagonal]; simp [C]
      simp_rw [hCA]; simp only [Sum.elim_inr, D, B, Matrix.of_apply, zero_sub]
      rw [bGMatrix_inr_apply]; dsimp only [SL]
      let a := (bGColPair k₀ l₀ c).1; let b := (bGColPair k₀ l₀ c).2
      have hsum : (∑ x : V, (2 * (sigmaOf Λ ω * Λ) x x)⁻¹ *
            ((if x = b then (sigmaOf Λ ω * Λ) x a else 0) +
              (if x = a then (sigmaOf Λ ω * Λ) x b else 0))) =
          (2 * (sigmaOf Λ ω * Λ) b b)⁻¹ * (sigmaOf Λ ω * Λ) b a +
            (2 * (sigmaOf Λ ω * Λ) a a)⁻¹ * (sigmaOf Λ ω * Λ) a b := by
        simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
        · rw [Finset.sum_eq_single b (fun x _ hx ↦ by simp [hx]) (by simp)]; simp
        · rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp)]; simp
      change (-2 : ℝ) * -∑ x : V, (2 * (sigmaOf Λ ω * Λ) x x)⁻¹ *
          ((if x = b then (sigmaOf Λ ω * Λ) x a else 0) +
            (if x = a then (sigmaOf Λ ω * Λ) x b else 0)) =
        (sigmaOf Λ ω * Λ) a b * ((sigmaOf Λ ω * Λ) a a)⁻¹ +
          (sigmaOf Λ ω * Λ) b a * ((sigmaOf Λ ω * Λ) b b)⁻¹
      rw [hsum, mul_inv_rev, mul_inv_rev]; ring
  have hrank_M : M.rank = nrCount G := by
    rw [hM_blocks, Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ B C D hA_unit]
    have hrank_schur : (D - C * A⁻¹ * B).rank = nonLoopEdgeCount G + 1 := by
      rw [← Matrix.rank_mul_eq_right_of_isUnit_det S (D - C * A⁻¹ * B) hS_det, hschur]
      exact (rank_bGMatrix_eq_iff_det_ne_zero G k₀ l₀ Λ ω).mpr hdet
    rw [hrank_schur, nrCount_def, edgeCount_eq_card_add_nonLoopEdgeCount hloop, add_assoc]
  rw [← hrank_M]; exact rank_submatrix_le (psiProj G (extBMatrix Λ ω)) (paramIdxEquiv hloop) colMap

/-- **Lemma `lem:rank_J_B_nr` (lower bound)**: if `1 - Λ ⊗ₖ Λ` is invertible, `HasSelfLoops G`,
`k₀ ≠ l₀`, every diagonal entry of `sigmaOf Λ ω * Λ` is nonzero, and `det(B_G) ≠ 0`, then
`nrCount G ≤ (jacobianMatrix G Λ ω).rank`. -/
theorem nrCount_le_rank_jacobianMatrix_of_bGMatrix_det_ne_zero {G : Digraph V}
    [Fintype (EdgeIdx G)] (hloop : HasSelfLoops G) {k₀ l₀ : V} (hne : k₀ ≠ l₀)
    {Λ : Matrix V V ℝ} (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)) {ω : ℝ}
    (hdiag : ∀ u : V, (sigmaOf Λ ω * Λ) u u ≠ 0)
    (hdet : (bGMatrix G k₀ l₀ Λ ω).det ≠ 0) : nrCount G ≤ (jacobianMatrix G Λ ω).rank := by
  rw [rank_jacobianMatrix_eq_rank_psiB G hu ω]
  exact nrCount_le_rank_psiB_of_bGMatrix_det_ne_zero hloop hne hdiag hdet

/-- **Lemma `lem:rank_J_B_nr` (`\label{lem:rank_J_B_nr}`, determinant form)**: if `1 - Λ ⊗ₖ Λ` is
invertible, `HasSelfLoops G`, `k₀ ≠ l₀`, every diagonal entry of `sigmaOf Λ ω * Λ` is nonzero, and
`det(B_G) ≠ 0`, then `(jacobianMatrix G Λ ω).rank = nrCount G`. -/
theorem rank_jacobianMatrix_eq_nrCount_of_bGMatrix_det_ne_zero {G : Digraph V}
    [Fintype (EdgeIdx G)] (hloop : HasSelfLoops G) {k₀ l₀ : V} (hne : k₀ ≠ l₀)
    {Λ : Matrix V V ℝ} (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)) {ω : ℝ}
    (hdiag : ∀ u : V, (sigmaOf Λ ω * Λ) u u ≠ 0)
    (hdet : (bGMatrix G k₀ l₀ Λ ω).det ≠ 0) : (jacobianMatrix G Λ ω).rank = nrCount G := by
  refine le_antisymm ?_
    (nrCount_le_rank_jacobianMatrix_of_bGMatrix_det_ne_zero hloop hne hu hdiag hdet)
  rw [← card_paramIdx_eq G]; exact Matrix.rank_le_card_height (jacobianMatrix G Λ ω)

/-- **Lemma `lem:rank_J_B_nr` (`\label{lem:rank_J_B_nr}`, rank form)**: if `s(k₀, l₀) ∈
nonAdjacentSameMCPairs G` and `(bGMatrix G k₀ l₀ Λ ω).rank = nonLoopEdgeCount G + 1`, then
`(jacobianMatrix G Λ ω).rank = nrCount G`. -/
theorem rank_jacobianMatrix_eq_nrCount_of_rank_bGMatrix_eq {G : Digraph V}
    [Fintype (EdgeIdx G)] (hloop : HasSelfLoops G) {k₀ l₀ : V}
    (hpair : s(k₀, l₀) ∈ nonAdjacentSameMCPairs G) {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)) {ω : ℝ}
    (hdiag : ∀ u : V, (sigmaOf Λ ω * Λ) u u ≠ 0)
    (hrank : (bGMatrix G k₀ l₀ Λ ω).rank = nonLoopEdgeCount G + 1) :
    (jacobianMatrix G Λ ω).rank = nrCount G :=
  rank_jacobianMatrix_eq_nrCount_of_bGMatrix_det_ne_zero hloop
    (mem_nonAdjacentSameMCPairs_mk.mp hpair).1 hu hdiag
    ((rank_bGMatrix_eq_iff_det_ne_zero G k₀ l₀ Λ ω).mp hrank)

end BGMatrixAndRank

/-! ### 4. Case 2 (`n_c' < n_r`): Matrix `B_G'` and Appendix J Rank Reduction -/

section BGPrimeMatrixAndRank

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `E_G' × E_G'` Schur-complement matrix `B_G'` of Appendix J, obtained by restricting
`B_G` to non-loop edge rows
and columns. -/
noncomputable def bGPrimeMatrix (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    Matrix (NonLoopEdgeIdx G) (NonLoopEdgeIdx G) ℝ :=
  let SL := sigmaOf Λ ω * Λ
  Matrix.of fun e₁ e₂ ↦
    (if e₁.1.2 = e₂.1.1 then
      SL e₁.1.1 e₂.1.2 * SL e₁.1.2 e₁.1.2 - SL e₁.1.1 e₁.1.2 * SL e₁.1.2 e₂.1.2 else 0) +
    (if e₁.1.2 = e₂.1.2 then
      SL e₁.1.1 e₂.1.1 * SL e₁.1.2 e₁.1.2 - SL e₁.1.1 e₁.1.2 * SL e₁.1.2 e₂.1.1 else 0)

theorem bGPrimeMatrix_def (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ) :
    bGPrimeMatrix G Λ ω =
      let SL := sigmaOf Λ ω * Λ
      Matrix.of fun e₁ e₂ ↦
        (if e₁.1.2 = e₂.1.1 then
          SL e₁.1.1 e₂.1.2 * SL e₁.1.2 e₁.1.2 - SL e₁.1.1 e₁.1.2 * SL e₁.1.2 e₂.1.2 else 0) +
        (if e₁.1.2 = e₂.1.2 then
          SL e₁.1.1 e₂.1.1 * SL e₁.1.2 e₁.1.2 - SL e₁.1.1 e₁.1.2 * SL e₁.1.2 e₂.1.1
        else 0) := rfl

@[simp, grind =] theorem bGPrimeMatrix_apply (G : Digraph V) (Λ : Matrix V V ℝ) (ω : ℝ)
    (e₁ e₂ : NonLoopEdgeIdx G) :
    bGPrimeMatrix G Λ ω e₁ e₂ =
      (if e₁.1.2 = e₂.1.1 then
        (sigmaOf Λ ω * Λ) e₁.1.1 e₂.1.2 * (sigmaOf Λ ω * Λ) e₁.1.2 e₁.1.2 -
          (sigmaOf Λ ω * Λ) e₁.1.1 e₁.1.2 * (sigmaOf Λ ω * Λ) e₁.1.2 e₂.1.2 else 0) +
      (if e₁.1.2 = e₂.1.2 then
        (sigmaOf Λ ω * Λ) e₁.1.1 e₂.1.1 * (sigmaOf Λ ω * Λ) e₁.1.2 e₁.1.2 -
          (sigmaOf Λ ω * Λ) e₁.1.1 e₁.1.2 * (sigmaOf Λ ω * Λ) e₁.1.2 e₂.1.1 else 0) := rfl

/-- Scaling of `det(B_G')` in the noise variance `ω`. -/
theorem det_bGPrimeMatrix_omega (G : Digraph V) [Fintype (EdgeIdx G)] (Λ : Matrix V V ℝ)
    (ω : ℝ) :
    (bGPrimeMatrix G Λ ω).det = (ω ^ 2) ^ nonLoopEdgeCount G * (bGPrimeMatrix G Λ 1).det := by
  have hsl : sigmaOf Λ ω * Λ = ω • (sigmaOf Λ 1 * Λ) := by
    rw [sigmaOf_smul_omega, Matrix.smul_mul]
  have hsmul : bGPrimeMatrix G Λ ω = (ω ^ 2) • bGPrimeMatrix G Λ 1 := by
    ext e₁ e₂; simp only [bGPrimeMatrix_apply, Matrix.smul_apply, smul_eq_mul, hsl]
    split_ifs <;> ring
  rw [hsmul, Matrix.det_smul, card_nonLoopEdgeIdx_eq]

/-- Full-rank characterization of the square matrix `bGPrimeMatrix G Λ ω`. -/
theorem rank_bGPrimeMatrix_eq_iff_det_ne_zero (G : Digraph V) [Fintype (EdgeIdx G)]
    (Λ : Matrix V V ℝ) (ω : ℝ) :
    (bGPrimeMatrix G Λ ω).rank = nonLoopEdgeCount G ↔ (bGPrimeMatrix G Λ ω).det ≠ 0 := by
  rw [← card_nonLoopEdgeIdx_eq G]; exact rank_eq_card_iff_det_ne_zero (bGPrimeMatrix G Λ ω)

/-- **Appendix J Schur-complement reduction**: when `HasSelfLoops G`, every diagonal entry of
`sigmaOf Λ ω * Λ` is nonzero, and `det(B_G') ≠ 0`, `psiProj G (extBMatrix Λ ω)` has rank at least
`edgeCount G`. -/
theorem edgeCount_le_rank_psiB_of_bGPrimeMatrix_det_ne_zero {G : Digraph V}
    [Fintype (EdgeIdx G)] (hloop : HasSelfLoops G) {Λ : Matrix V V ℝ} {ω : ℝ}
    (hdiag : ∀ u : V, (sigmaOf Λ ω * Λ) u u ≠ 0)
    (hdet : (bGPrimeMatrix G Λ ω).det ≠ 0) :
    edgeCount G ≤ (psiProj G (extBMatrix Λ ω)).rank := by
  let SL := sigmaOf Λ ω * Λ
  let rowMap : V ⊕ NonLoopEdgeIdx G → ParamIdx G := fun r ↦ Sum.inl (edgeIdxEquiv hloop r)
  let colMap : V ⊕ NonLoopEdgeIdx G → V × V := Sum.elim (fun v ↦ (v, v)) (fun e ↦ e.1)
  let M := (psiProj G (extBMatrix Λ ω)).submatrix rowMap colMap
  let A : Matrix V V ℝ := Matrix.diagonal (fun u ↦ 2 * SL u u)
  let B : Matrix V (NonLoopEdgeIdx G) ℝ := Matrix.of fun u e ↦
    (if u = e.1.2 then SL u e.1.1 else 0) + (if u = e.1.1 then SL u e.1.2 else 0)
  let C : Matrix (NonLoopEdgeIdx G) V ℝ := Matrix.of fun e v ↦
    if e.1.2 = v then 2 * SL e.1.1 e.1.2 else 0
  let D : Matrix (NonLoopEdgeIdx G) (NonLoopEdgeIdx G) ℝ := Matrix.of fun e₁ e₂ ↦
    (if e₁.1.2 = e₂.1.2 then SL e₁.1.1 e₂.1.1 else 0) +
      (if e₁.1.2 = e₂.1.1 then SL e₁.1.1 e₂.1.2 else 0)
  have hM_blocks : M = Matrix.fromBlocks A B C D := by
    ext r c; rcases r with u | e₁ <;> rcases c with v | e₂
    · dsimp only [M, A, rowMap, colMap, SL]
      simp only [Matrix.submatrix_apply, edgeIdxEquiv_inl, Sum.elim_inl, psiProj_apply_inl,
        extBMatrix_inl_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
      by_cases huv : u = v <;> simp [huv, two_mul]
    · dsimp only [M, B, rowMap, colMap, SL]
      rw [Matrix.submatrix_apply, edgeIdxEquiv_inl, Sum.elim_inr, psiProj_apply_inl,
        ← Prod.mk.eta (p := e₂.1), extBMatrix_inl_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply]
    · dsimp only [M, C, rowMap, colMap, SL]
      simp only [Matrix.submatrix_apply, edgeIdxEquiv_inr, Sum.elim_inl, psiProj_apply_inl,
        extBMatrix_inl_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      by_cases hev : e₁.1.2 = v <;> simp [hev, two_mul]
    · dsimp only [M, D, rowMap, colMap, SL]
      rw [Matrix.submatrix_apply, edgeIdxEquiv_inr, Sum.elim_inr, psiProj_apply_inl,
        ← Prod.mk.eta (p := e₂.1), extBMatrix_inl_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr <| isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun u _ ↦ mul_ne_zero two_ne_zero (hdiag u)
  have hA_inv : A⁻¹ = Matrix.diagonal (fun u ↦ (2 * SL u u)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [A]; rw [Matrix.diagonal_mul_diagonal]
    ext u v; by_cases huv : u = v
    · subst huv; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero (hdiag u))
    · simp [huv]
  let S : Matrix (NonLoopEdgeIdx G) (NonLoopEdgeIdx G) ℝ :=
    Matrix.diagonal (fun e ↦ SL e.1.2 e.1.2)
  have hS_det : IsUnit S.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun e _ ↦ hdiag e.1.2
  have hschur : S * (D - C * A⁻¹ * B) = bGPrimeMatrix G Λ ω := by
    ext e₁ e₂; dsimp only [S]; rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.mul_apply]
    have hCA : ∀ v : V, (C * A⁻¹) e₁ v =
        if e₁.1.2 = v then SL e₁.1.1 e₁.1.2 * (SL e₁.1.2 e₁.1.2)⁻¹ else 0 := fun v ↦ by
      rw [hA_inv, Matrix.mul_diagonal]; simp only [C, Matrix.of_apply]
      split_ifs with hev
      · subst hev; rw [mul_inv_rev]; ring
      · simp
    simp_rw [hCA]
    rw [Finset.sum_eq_single e₁.1.2 (fun v _ hv ↦ by simp [hv.symm]) (by simp)]
    simp only [D, B, Matrix.of_apply, ite_true, bGPrimeMatrix_apply]; dsimp only [SL]
    have halg : ∀ x y d b : ℝ, x ≠ 0 → x * (d - y * x⁻¹ * b) = d * x - y * b :=
      fun x y d b hx ↦ by
        calc x * (d - y * x⁻¹ * b) = d * x - y * b * (x * x⁻¹) := by ring
          _ = d * x - y * b := by rw [mul_inv_cancel₀ hx, mul_one]
    rw [halg _ _ _ _ (hdiag e₁.1.2)]; split_ifs <;> ring
  have hrank_M : M.rank = edgeCount G := by
    rw [hM_blocks, Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ B C D hA_unit]
    have hrank_schur : (D - C * A⁻¹ * B).rank = nonLoopEdgeCount G := by
      rw [← Matrix.rank_mul_eq_right_of_isUnit_det S (D - C * A⁻¹ * B) hS_det, hschur]
      exact (rank_bGPrimeMatrix_eq_iff_det_ne_zero G Λ ω).mpr hdet
    rw [hrank_schur, edgeCount_eq_card_add_nonLoopEdgeCount hloop]
  rw [← hrank_M]; exact rank_submatrix_le (psiProj G (extBMatrix Λ ω)) rowMap colMap

/-- **Appendix J Lemma (lower bound)**: if `1 - Λ ⊗ₖ Λ` is invertible, `HasSelfLoops G`, every
diagonal entry of `sigmaOf Λ ω * Λ` is nonzero, and `det(B_G') ≠ 0`, then
`edgeCount G ≤ (jacobianMatrix G Λ ω).rank`. -/
theorem edgeCount_le_rank_jacobianMatrix_of_bGPrimeMatrix_det_ne_zero {G : Digraph V}
    [Fintype (EdgeIdx G)] (hloop : HasSelfLoops G) {Λ : Matrix V V ℝ}
    (hu : IsUnit ((1 : Matrix (V × V) (V × V) ℝ) - Λ ⊗ₖ Λ)) {ω : ℝ}
    (hdiag : ∀ u : V, (sigmaOf Λ ω * Λ) u u ≠ 0)
    (hdet : (bGPrimeMatrix G Λ ω).det ≠ 0) : edgeCount G ≤ (jacobianMatrix G Λ ω).rank := by
  rw [rank_jacobianMatrix_eq_rank_psiB G hu ω]
  exact edgeCount_le_rank_psiB_of_bGPrimeMatrix_det_ne_zero hloop hdiag hdet

/-- **Appendix J Lemma (exact rank)**: when `HasSelfLoops G`, `NoMultiEdges G`,
`ncPrime G < nrCount G`, `Λ ∈ interactionSpace G`, every diagonal entry of `sigmaOf Λ ω * Λ` is
nonzero, and `det(B_G') ≠ 0`, we have `(jacobianMatrix G Λ ω).rank = ncPrime G`. -/
theorem rank_jacobianMatrix_eq_ncPrime_of_bGPrimeMatrix_det_ne_zero {G : Digraph V}
    [Fintype (EdgeIdx G)] (hloop : HasSelfLoops G) (hno : NoMultiEdges G)
    (hlt : ncPrime G < nrCount G) {Λ : Matrix V V ℝ} (hΛ : Λ ∈ interactionSpace G) {ω : ℝ}
    (hdiag : ∀ u : V, (sigmaOf Λ ω * Λ) u u ≠ 0)
    (hdet : (bGPrimeMatrix G Λ ω).det ≠ 0) : (jacobianMatrix G Λ ω).rank = ncPrime G := by
  obtain ⟨hρ, hsupp⟩ := mem_interactionSpace_iff.mp hΛ
  refine le_antisymm (rank_jacobianMatrix_le_ncPrime hρ hsupp ω) ?_
  rw [(ncPrime_eq_edgeCount_of_ncPrime_lt_nrCount hloop hno hlt).1]
  exact edgeCount_le_rank_jacobianMatrix_of_bGPrimeMatrix_det_ne_zero hloop
    (isUnit_one_sub_kronecker_of_realSpectralRadius_lt_one hρ) hdiag hdet

end BGPrimeMatrixAndRank

/-! ### 5. Rational Numerators, Scalar-Identity Witness, and Case 2 (`lem:B_G_rank_nc'`) -/

section GenericFullRankBGPrime

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral radius `< 1` for `(1/2) I + N` whenever `N ^ 3 = 0`. -/
lemma realSpectralRadius_half_add_of_pow_three_eq_zero {N : Matrix V V ℝ}
    (hN : N ^ 3 = 0) : realSpectralRadius (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) + N) < 1 := by
  let M : Matrix V V ℂ := N.map Complex.ofReal
  have hM3 : M ^ 3 = 0 := by
    have hM_hom : M = N.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
    rw [hM_hom, ← Matrix.map_pow, hN]; ext i j; simp
  have hmap : (((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) + N).map Complex.ofReal =
      algebraMap ℂ (Matrix V V ℂ) (1 / 2 : ℂ) + M := by
    ext i j; by_cases hij : i = j <;> simp [M, Algebra.algebraMap_eq_smul_one, hij]
  have hspec : ∀ z ∈ spectrum ℂ (algebraMap ℂ (Matrix V V ℂ) (1 / 2 : ℂ) + M),
      z = (1 / 2 : ℂ) := fun z hz ↦ by
    by_contra hne; have hd : z - (1 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    let X : Matrix V V ℂ := (z - (1 / 2 : ℂ))⁻¹ • M
    have hX3 : X ^ 3 = 0 := by simp [X, smul_pow, hM3]
    have hunitX : IsUnit ((1 : Matrix V V ℂ) - X) := by
      refine ⟨⟨1 - X, 1 + X + X ^ 2, ?_, ?_⟩, rfl⟩
      · calc (1 - X) * (1 + X + X ^ 2) = 1 - X * (X * X) := by noncomm_ring
          _ = 1 - X ^ 3 := by rw [pow_three]
          _ = 1 := by rw [hX3, sub_zero]
      · calc (1 + X + X ^ 2) * (1 - X) = 1 - X * (X * X) := by noncomm_ring
          _ = 1 - X ^ 3 := by rw [pow_three]
          _ = 1 := by rw [hX3, sub_zero]
    have heq : algebraMap ℂ (Matrix V V ℂ) z - (algebraMap ℂ (Matrix V V ℂ) (1 / 2 : ℂ) + M) =
        (Units.mk0 (z - (1 / 2 : ℂ)) hd) • ((1 : Matrix V V ℂ) - X) := by
      rw [Units.smul_def, Units.val_mk0, smul_sub, smul_inv_smul₀ hd M]
      simp [Algebra.algebraMap_eq_smul_one, sub_smul]; abel
    rw [spectrum.mem_iff, heq] at hz; exact hz (hunitX.smul _)
  rw [realSpectralRadius_def, hmap, spectralRadius_eq_of_unital]
  refine lt_of_le_of_lt (iSup₂_le fun z hz ↦ by rw [hspec z hz]) ?_
  norm_cast
  rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one, Complex.norm_div, Complex.norm_ofNat]
  norm_num

private lemma realSpectralRadius_half_one :
    realSpectralRadius ((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) < 1 := by
  simpa using realSpectralRadius_half_add_of_pow_three_eq_zero (V := V) (N := 0) (by simp)

private lemma sigmaOf_half_one_mul (ω : ℝ) :
    sigmaOf ((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) ω * ((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) =
      (2 / 3 * ω) • (1 : Matrix V V ℝ) := by
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one
    (realSpectralRadius_half_one (V := V))
  have hsig : sigmaOf ((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) ω = (4 / 3 * ω) • (1 : Matrix V V ℝ) := by
    symm; refine (sigmaOf_unique hu).mp ?_; ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp),
        Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp only [ite_true]; ring
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        have hsum0 : (∑ l : V, (1 / 2 : ℝ) * (if l = i then (1 : ℝ) else 0) *
            ((4 / 3 * ω) * if l = k then 1 else 0)) = 0 ∨ k = i := by
          by_cases hki : k = i
          · exact .inr hki
          · refine .inl (Finset.sum_eq_zero fun l _ ↦ ?_)
            by_cases hli : l = i
            · subst hli; simp [Ne.symm hki]
            · simp [hli]
        rcases hsum0 with h0 | rfl
        · rw [h0, zero_mul]
        · simp [hij]
  rw [hsig]; ext i j
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]; ring

omit [Fintype V] in
/-- Vanishing of off-diagonal entries of `bGPrimeMatrix` at `(2/3) • 1` when `NoMultiEdges G`. -/
lemma bGPrime_diag_half_two_thirds {G : Digraph V} (hno : NoMultiEdges G)
    (e₁ e₂ : NonLoopEdgeIdx G) (heq : e₁ ≠ e₂) :
    (if e₁.1.2 = e₂.1.1 then
        ((2 / 3 : ℝ) * if e₁.1.1 = e₂.1.2 then 1 else 0) * ((2 / 3 : ℝ) * 1) -
          ((2 / 3 : ℝ) * if e₁.1.1 = e₁.1.2 then 1 else 0) *
            ((2 / 3 : ℝ) * if e₁.1.2 = e₂.1.2 then 1 else 0) else 0) +
      (if e₁.1.2 = e₂.1.2 then
        ((2 / 3 : ℝ) * if e₁.1.1 = e₂.1.1 then 1 else 0) * ((2 / 3 : ℝ) * 1) -
          ((2 / 3 : ℝ) * if e₁.1.1 = e₁.1.2 then 1 else 0) *
            ((2 / 3 : ℝ) * if e₁.1.2 = e₂.1.1 then 1 else 0) else 0) = 0 := by
  have h1 : (if e₁.1.2 = e₂.1.1 then
      ((2 / 3 : ℝ) * if e₁.1.1 = e₂.1.2 then 1 else 0) * ((2 / 3 : ℝ) * 1) -
        ((2 / 3 : ℝ) * if e₁.1.1 = e₁.1.2 then 1 else 0) *
          ((2 / 3 : ℝ) * if e₁.1.2 = e₂.1.2 then 1 else 0) else 0) = 0 := by
    by_cases h12 : e₁.1.2 = e₂.1.1
    · by_cases h11 : e₁.1.1 = e₂.1.2
      · exfalso; have hback : G.Adj e₁.1.2 e₁.1.1 := by have h := e₂.2.2; rwa [← h12, ← h11] at h
        exact noMultiEdges_iff.mp hno e₁.1.1 e₁.1.2 e₁.2.1 e₁.2.2 hback
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h12 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h11),
          ite_eq_right_iff.mpr (fun h ↦ absurd h e₁.2.1)]
        ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h12)]
  have h2 : (if e₁.1.2 = e₂.1.2 then
      ((2 / 3 : ℝ) * if e₁.1.1 = e₂.1.1 then 1 else 0) * ((2 / 3 : ℝ) * 1) -
        ((2 / 3 : ℝ) * if e₁.1.1 = e₁.1.2 then 1 else 0) *
          ((2 / 3 : ℝ) * if e₁.1.2 = e₂.1.1 then 1 else 0) else 0) = 0 := by
    by_cases h22 : e₁.1.2 = e₂.1.2
    · by_cases h11 : e₁.1.1 = e₂.1.1
      · exfalso; exact heq (Subtype.ext (Prod.ext h11 h22))
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h22 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h11),
          ite_eq_right_iff.mpr (fun h ↦ absurd h e₁.2.1)]
        ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h22)]
  rw [h1, h2, add_zero]

private lemma bGPrimeMatrix_half_one {G : Digraph V} (hno : NoMultiEdges G) :
    bGPrimeMatrix G ((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) 1 =
      Matrix.diagonal (fun _ : NonLoopEdgeIdx G ↦ (4 / 9 : ℝ)) := by
  ext e₁ e₂
  simp only [bGPrimeMatrix_apply, sigmaOf_half_one_mul 1, mul_one, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases heq : e₁ = e₂
  · subst heq; simp only [e₁.2.1.symm, ite_false, ite_true, e₁.2.1]; norm_num
  · simp only [heq, ite_false, ite_true]
    exact bGPrime_diag_half_two_thirds hno e₁ e₂ heq

/-- Polynomial numerator matrix `Q(x) * Σ(x) * Λ(x)` clearing the Lyapunov denominator. -/
noncomputable def polySL (G : Digraph V) (ω : ℝ) (x : EdgeIdx G → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    ∑ s : V, MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) ω) (sigmaNumPoly G i s) *
      matrixOfEdgeVec G x s j

/-- Relation between `sigmaOf Λ ω * Λ` and `polySL` on `edgeSpaceOpen G`. -/
lemma sigmaOf_mul_eq_inv_smul_polySL {G : Digraph V} {x : EdgeIdx G → ℝ}
    (hx : x ∈ edgeSpaceOpen G) (ω : ℝ) :
    sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x =
      (MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) ω) (sigmaDenomPoly G))⁻¹ •
        polySL G ω x := by
  have hsupp := supportedOn_matrixOfEdgeVec G x
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one
    (mem_edgeSpaceOpen_iff.mp hx)
  ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, polySL, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sigmaOf_eq_eval_div hsupp hu ω i s, div_eq_mul_inv]; ring

/-- Non-vanishing of `sigmaDenomPoly` on `edgeSpaceOpen G`. -/
lemma eval_sigmaDenomPoly_ne_zero_of_mem_edgeSpaceOpen {G : Digraph V} {x : EdgeIdx G → ℝ}
    (hx : x ∈ edgeSpaceOpen G) (ω : ℝ) :
    MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) ω) (sigmaDenomPoly G) ≠ 0 := by
  rw [eval_sigmaDenomPoly (supportedOn_matrixOfEdgeVec G x) ω]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one (mem_edgeSpaceOpen_iff.mp hx)))

omit [Fintype V] [DecidableEq V] in
private lemma analyticAt_edgeCoord (G : Digraph V) [Fintype (EdgeIdx G)] (e : EdgeIdx G)
    (x : EdgeIdx G → ℝ) : AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦ y e) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx G ↦ ℝ) e :
    (EdgeIdx G → ℝ) →L[ℝ] ℝ).analyticAt x

omit [Fintype V] [DecidableEq V] in
private lemma analyticAt_matrixOfEdgeVec_entry (G : Digraph V) [Fintype (EdgeIdx G)] (i j : V)
    (x : EdgeIdx G → ℝ) : AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y i j) x := by
  by_cases hij : G.Adj i j
  · have heq : (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y i j) = fun y ↦ y ⟨(i, j), hij⟩ :=
      funext fun y ↦ matrixOfEdgeVec_apply_of_adj G y hij
    rw [heq]; exact analyticAt_edgeCoord G ⟨(i, j), hij⟩ x
  · have heq : (fun y : EdgeIdx G → ℝ ↦ matrixOfEdgeVec G y i j) = fun _ ↦ 0 :=
      funext fun y ↦ matrixOfEdgeVec_apply_of_not_adj G y hij
    rw [heq]; exact analyticAt_const

omit [Fintype V] [DecidableEq V] in
private lemma analyticAt_eval_paramVecOf (G : Digraph V) [Fintype (EdgeIdx G)] (ω : ℝ)
    (P : MvPolynomial (ParamIdx G) ℝ) (x : EdgeIdx G → ℝ) :
    AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦
      MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have heq : (fun y : EdgeIdx G → ℝ ↦
        MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) (MvPolynomial.C a)) = fun _ ↦ a :=
      funext fun y ↦ MvPolynomial.eval_C (f := paramVecOf G (matrixOfEdgeVec G y) ω) a
    rw [heq]; exact analyticAt_const
  | add p q hp hq =>
    have heq : (fun y : EdgeIdx G → ℝ ↦
        MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) (p + q)) =
        fun y ↦ MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) p +
          MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) q :=
      funext fun _ ↦ map_add _ _ _
    rw [heq]; exact hp.add hq
  | mul_X p r hp =>
    have hr : AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦
        MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) (MvPolynomial.X r)) x := by
      rcases r with e | ⟨⟩
      · have heq : (fun y : EdgeIdx G → ℝ ↦
            MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) (MvPolynomial.X (Sum.inl e))) =
            fun y ↦ y e := funext fun y ↦ by simp [e.2]
        rw [heq]; exact analyticAt_edgeCoord G e x
      · have heq : (fun y : EdgeIdx G → ℝ ↦
            MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω)
              (MvPolynomial.X (Sum.inr ()))) = fun _ ↦ ω := funext fun _ ↦ by simp
        rw [heq]; exact analyticAt_const
    have heq : (fun y : EdgeIdx G → ℝ ↦
        MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) (p * MvPolynomial.X r)) =
        fun y ↦ MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) p *
          MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) (MvPolynomial.X r) :=
      funext fun _ ↦ map_mul _ _ _
    rw [heq]; exact hp.mul hr

/-- Real-analyticity of each entry of `polySL G ω · i j`. -/
lemma analyticAt_polySL_entry (G : Digraph V) [Fintype (EdgeIdx G)] (ω : ℝ) (i j : V)
    (x : EdgeIdx G → ℝ) : AnalyticAt ℝ (fun y : EdgeIdx G → ℝ ↦ polySL G ω y i j) x := by
  have heq : (fun y : EdgeIdx G → ℝ ↦ polySL G ω y i j) = fun y ↦
      ∑ s : V, MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) (sigmaNumPoly G i s) *
        matrixOfEdgeVec G y s j := rfl
  rw [heq]
  have hsum := Finset.analyticAt_sum (𝕜 := ℝ) (Finset.univ : Finset V)
    (f := fun (s : V) (y : EdgeIdx G → ℝ) ↦
      MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G y) ω) (sigmaNumPoly G i s) *
        matrixOfEdgeVec G y s j)
    fun s _ ↦ (analyticAt_eval_paramVecOf G ω (sigmaNumPoly G i s) x).mul
      (analyticAt_matrixOfEdgeVec_entry G s j x)
  convert hsum using 1; ext y; simp

/-- Real-analyticity of the determinant of a matrix-valued map whose entries are analytic. -/
lemma analyticAt_matrix_det {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [DecidableEq α] {M : E → Matrix α α ℝ} {x : E}
    (hM : ∀ i j : α, AnalyticAt ℝ (fun y ↦ M y i j) x) :
    AnalyticAt ℝ (fun y ↦ (M y).det) x := by
  have hdet : (fun y ↦ (M y).det) = fun y ↦
      ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : α, M y (σ j) j := by
    funext y; simp only [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  have hterm : ∀ σ : Equiv.Perm α, AnalyticAt ℝ (fun y ↦
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : α, M y (σ j) j) x := fun σ ↦ by
    have hprod := Finset.analyticAt_prod (𝕜 := ℝ) (Finset.univ : Finset α)
      (f := fun (j : α) (y : E) ↦ M y (σ j) j) fun j _ ↦ hM (σ j) j
    have hconst : AnalyticAt ℝ (fun _ : E ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ)) x := analyticAt_const
    convert hconst.mul hprod using 1; ext y; simp
  have hsum := Finset.analyticAt_sum (𝕜 := ℝ) (Finset.univ : Finset (Equiv.Perm α))
    (f := fun (σ : Equiv.Perm α) (y : E) ↦
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : α, M y (σ j) j) fun σ _ ↦ hterm σ
  convert hsum using 1; ext y; simp

omit [Fintype V] in
private lemma supportedOn_half_one {G : Digraph V} (hloop : HasSelfLoops G) :
    SupportedOn G ((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) := by
  rw [supportedOn_iff]; intro i j hnot
  have hne : i ≠ j := fun h ↦ hnot (h ▸ hloop.adj i); simp [hne]

/-- Under `HasSelfLoops G` and `ω ≠ 0`, the set of edge-weight vectors `x ∈ edgeSpaceOpen G` at
which some diagonal entry `(sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u` vanishes
has Lebesgue measure zero. -/
theorem measure_setOf_sigmaOf_mul_diag_eq_zero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G |
        ∃ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u = 0} = 0 := by
  let x₀ : EdgeIdx G → ℝ := edgeVecOfMatrix G ((1 / 2 : ℝ) • (1 : Matrix V V ℝ))
  have hx₀_mat : matrixOfEdgeVec G x₀ = (1 / 2 : ℝ) • (1 : Matrix V V ℝ) :=
    matrixOfEdgeVec_edgeVecOfMatrix G (supportedOn_half_one hloop)
  have hx₀_open : x₀ ∈ edgeSpaceOpen G := by
    rw [mem_edgeSpaceOpen_iff, hx₀_mat]; exact realSpectralRadius_half_one
  have hsub : {x ∈ edgeSpaceOpen G |
        ∃ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u = 0} ⊆
      ⋃ u : V, {x ∈ (Set.univ : Set (EdgeIdx G → ℝ)) | polySL G ω x u u = 0} := by
    rintro x ⟨hx, u, hu0⟩
    rw [sigmaOf_mul_eq_inv_smul_polySL hx ω, Matrix.smul_apply, smul_eq_mul] at hu0
    exact mem_iUnion.mpr ⟨u, trivial, (mul_eq_zero.mp hu0).resolve_left
      (inv_ne_zero (eval_sigmaDenomPoly_ne_zero_of_mem_edgeSpaceOpen hx ω))⟩
  refine measure_mono_null hsub (measure_iUnion_null fun u ↦ ?_)
  have han : AnalyticOnNhd ℝ (fun x : EdgeIdx G → ℝ ↦ polySL G ω x u u) Set.univ :=
    fun x _ ↦ analyticAt_polySL_entry G ω u u x
  have hne₀ : polySL G ω x₀ u u ≠ 0 := fun h0 ↦ by
    have hmul0 : (sigmaOf (matrixOfEdgeVec G x₀) ω * matrixOfEdgeVec G x₀) u u = 0 := by
      rw [sigmaOf_mul_eq_inv_smul_polySL hx₀_open ω, Matrix.smul_apply, smul_eq_mul, h0, mul_zero]
    rw [hx₀_mat, sigmaOf_half_one_mul ω, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hmul0
    exact mul_ne_zero (by norm_num) hω hmul0
  exact han.measure_setOf_eq_zero isPreconnected_univ ⟨x₀, trivial, hne₀⟩

/-- Explicit parameter witness in `edgeSpaceOpen G` at which every diagonal entry of
`sigmaOf Λ ω * Λ` is nonzero and `det(B_G') ≠ 0`. -/
theorem exists_mem_edgeSpaceOpen_bGPrimeMatrix_det_ne_zero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ x ∈ edgeSpaceOpen G,
      (∀ u : V, (sigmaOf (matrixOfEdgeVec G x) ω * matrixOfEdgeVec G x) u u ≠ 0) ∧
        (bGPrimeMatrix G (matrixOfEdgeVec G x) ω).det ≠ 0 := by
  let x₀ : EdgeIdx G → ℝ := edgeVecOfMatrix G ((1 / 2 : ℝ) • (1 : Matrix V V ℝ))
  have hx₀_mat : matrixOfEdgeVec G x₀ = (1 / 2 : ℝ) • (1 : Matrix V V ℝ) :=
    matrixOfEdgeVec_edgeVecOfMatrix G (supportedOn_half_one hloop)
  refine ⟨x₀, ?_, ?_, ?_⟩
  · rw [mem_edgeSpaceOpen_iff, hx₀_mat]; exact realSpectralRadius_half_one
  · intro u
    rw [hx₀_mat, sigmaOf_half_one_mul ω, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
    exact mul_ne_zero (by norm_num) hω
  · rw [hx₀_mat, det_bGPrimeMatrix_omega G _ ω, bGPrimeMatrix_half_one hno, Matrix.det_diagonal,
      Finset.prod_const]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hω)) (pow_ne_zero _ (by norm_num))

/-- **Lemma `lem:B_G_rank_nc'`**: under `HasSelfLoops G`,
`NoMultiEdges G`, and `ω ≠ 0`, the set of edge-weight vectors `x ∈ edgeSpaceOpen G` at which
`det(B_G') = 0` has Lebesgue measure zero. -/
theorem measure_setOf_bGPrimeMatrix_det_eq_zero {G : Digraph V} [Fintype (EdgeIdx G)]
    (hloop : HasSelfLoops G) (hno : NoMultiEdges G) {ω : ℝ} (hω : ω ≠ 0) :
    (volume : Measure (EdgeIdx G → ℝ))
      {x ∈ edgeSpaceOpen G | (bGPrimeMatrix G (matrixOfEdgeVec G x) ω).det = 0} = 0 := by
  let P : (EdgeIdx G → ℝ) → Matrix (NonLoopEdgeIdx G) (NonLoopEdgeIdx G) ℝ := fun x ↦
    Matrix.of fun e₁ e₂ ↦
      (if e₁.1.2 = e₂.1.1 then
        polySL G ω x e₁.1.1 e₂.1.2 * polySL G ω x e₁.1.2 e₁.1.2 -
          polySL G ω x e₁.1.1 e₁.1.2 * polySL G ω x e₁.1.2 e₂.1.2 else 0) +
      (if e₁.1.2 = e₂.1.2 then
        polySL G ω x e₁.1.1 e₂.1.1 * polySL G ω x e₁.1.2 e₁.1.2 -
          polySL G ω x e₁.1.1 e₁.1.2 * polySL G ω x e₁.1.2 e₂.1.1 else 0)
  have hrel : ∀ {x : EdgeIdx G → ℝ} (hx : x ∈ edgeSpaceOpen G),
      bGPrimeMatrix G (matrixOfEdgeVec G x) ω =
        ((MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) ω) (sigmaDenomPoly G))⁻¹ ^ 2) •
          P x := fun {x} hx ↦ by
    ext e₁ e₂; simp only [bGPrimeMatrix_apply, sigmaOf_mul_eq_inv_smul_polySL hx ω,
      Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply]
    split_ifs <;> ring
  have hsub : {x ∈ edgeSpaceOpen G | (bGPrimeMatrix G (matrixOfEdgeVec G x) ω).det = 0} ⊆
      {x ∈ (Set.univ : Set (EdgeIdx G → ℝ)) | (P x).det = 0} := by
    rintro x ⟨hx, hdet0⟩; rw [hrel hx, Matrix.det_smul] at hdet0
    have hfac_ne :
        ((MvPolynomial.eval (paramVecOf G (matrixOfEdgeVec G x) ω) (sigmaDenomPoly G))⁻¹ ^ 2) ^
          Fintype.card (NonLoopEdgeIdx G) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2
        (inv_ne_zero (eval_sigmaDenomPoly_ne_zero_of_mem_edgeSpaceOpen hx ω)))
    exact ⟨trivial, (mul_eq_zero.mp hdet0).resolve_left hfac_ne⟩
  have han : AnalyticOnNhd ℝ (fun x : EdgeIdx G → ℝ ↦ (P x).det) Set.univ := fun x _ ↦
    analyticAt_matrix_det fun e₁ e₂ ↦ by
      refine AnalyticAt.add ?_ ?_
      · by_cases h12 : e₁.1.2 = e₂.1.1
        · simp only [h12, ite_true]
          exact ((analyticAt_polySL_entry G ω e₁.1.1 e₂.1.2 x).mul
            (analyticAt_polySL_entry G ω e₂.1.1 e₂.1.1 x)).sub
            ((analyticAt_polySL_entry G ω e₁.1.1 e₂.1.1 x).mul
            (analyticAt_polySL_entry G ω e₂.1.1 e₂.1.2 x))
        · simp only [h12, ite_false]; exact analyticAt_const
      · by_cases h22 : e₁.1.2 = e₂.1.2
        · simp only [h22, ite_true]
          exact ((analyticAt_polySL_entry G ω e₁.1.1 e₂.1.1 x).mul
            (analyticAt_polySL_entry G ω e₂.1.2 e₂.1.2 x)).sub
            ((analyticAt_polySL_entry G ω e₁.1.1 e₂.1.2 x).mul
            (analyticAt_polySL_entry G ω e₂.1.2 e₂.1.1 x))
        · simp only [h22, ite_false]; exact analyticAt_const
  obtain ⟨x₀, hx₀, _, hdet₀⟩ := exists_mem_edgeSpaceOpen_bGPrimeMatrix_det_ne_zero hloop hno hω
  have hP₀ : (P x₀).det ≠ 0 := fun hp0 ↦ by
    rw [hrel hx₀, Matrix.det_smul, hp0, mul_zero] at hdet₀; exact hdet₀ rfl
  exact measure_mono_null hsub (han.measure_setOf_eq_zero isPreconnected_univ ⟨x₀, trivial, hP₀⟩)

end GenericFullRankBGPrime

end Papers.arxiv_2504_03466
