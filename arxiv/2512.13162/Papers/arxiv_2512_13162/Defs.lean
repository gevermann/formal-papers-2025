module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Castello, Paolo Santonastaso, Martin
   Scotti, "The maximum number of nonzero weights of linear rank-metric codes",
   arXiv:2512.13162 (v1), https://arxiv.org/abs/2512.13162. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LinearizedGabidulin
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import PaperLib.FieldTheory.Finite.SubfieldLattice

/-!
# Foundational Definitions and Invariants for Linear Rank-Metric Codes

This module formalizes under standard Lean axioms the foundational framework for linear
rank-metric codes, their nondegeneracy characterizations, rank-weight spectra, code equivalence,
and the maximum rank-weight spectrum function $L_{\mathrm{rk}}(n, m, k, q)$ from Castello,
Santonastaso, and Scotti, *The maximum number of nonzero weights of linear rank-metric codes*
(`arXiv:2512.13162v1`).

## Main declarations

* `Papers.arxiv_2512_13162.entrySpan`, `Papers.arxiv_2512_13162.rankWeight`,
  `Papers.arxiv_2512_13162.rankDist`: coordinate $F$-span (`RankMetric.colSupport`), rank
  weight (`RankMetric.rankWeight`), rank metric (`RankMetric.vectorRankDist`), and
  $\mathrm{GL}_n(F)$ right-multiplication invariance.
* `Papers.arxiv_2512_13162.colSpanSubmodule`, `Papers.arxiv_2512_13162.IsNondegenerateRankCode`:
  generator-matrix $F$-column span and equivalent characterizations of nondegeneracy.
* `Papers.arxiv_2512_13162.rankWeightSpectrum`, `Papers.arxiv_2512_13162.minRankDist`,
  `Papers.arxiv_2512_13162.IsFWSRankCode`, `Papers.arxiv_2512_13162.AreEquivalentRankCodes`:
  nonzero rank-weight spectrum, minimum rank distance (`RankMetric.rankMinDist`), full weight
  spectrum (FWS) predicate, and $\mathrm{GL}_n(F)$ equivalence of linear rank-metric codes.
* `Papers.arxiv_2512_13162.transportCode`,
  `Papers.arxiv_2512_13162.exists_finiteField_extension`,
  `Papers.arxiv_2512_13162.exists_compatible_ringEquiv_of_card_eq_of_finrank_eq`:
  transport of linear rank-metric codes and invariants across compatible field isomorphisms, and
  existence and uniqueness up to compatible isomorphism of finite field extensions of prescribed
  base cardinality and degree.
* `Papers.arxiv_2512_13162.achievableCodeSpectrumSizes`,
  `Papers.arxiv_2512_13162.maxCodeWeightSpectrumSize`,
  `Papers.arxiv_2512_13162.achievableRankSpectrumSizes`,
  `Papers.arxiv_2512_13162.maxNumRankWeights`, `Papers.arxiv_2512_13162.IsLRkOptimal`:
  fixed-extension and parameter-tuple formulations of $L_{\mathrm{rk}}(n, m, k, q)$,
  universe-polymorphic equivalence, trivial bounds, and boundary evaluations at $k = 1$ and $n = k$.

## Source correspondence

* `main.tex`, Section 1 (`lines 262–283`): `entrySpan`, `rankWeight`, `rankDist`,
  `maxNumRankWeights`,
  `maxNumRankWeights_le_min`.
* `main.tex`, Section 2 (`lines 334–376`): `minRankDist`,
  `minRankDist_eq_sInf_rankDist`, `IsNondegenerateRankCode`, `rankWeightSpectrum`, `IsFWSRankCode`,
  `maxCodeWeightSpectrumSize_one_right`, `maxNumRankWeights_one_right`,
  `maxCodeWeightSpectrumSize_self`, `maxNumRankWeights_self`.
* `main.tex`, Section 4.1 (`lines 979–983`) and Section 4.2,
  Definition 4.14 (`lines 1763–1768`): `AreEquivalentRankCodes`, `IsLRkOptimal`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2512_13162

private lemma gl_mul_inv {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι R) : A.1 * (A⁻¹).1 = 1 := A.val_inv

private lemma gl_inv_mul {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι R) : (A⁻¹).1 * A.1 = 1 := A.inv_val

/-! ### 1. Rank Weight and Rank Distance -/

section RankWeight

/-- The `F`-subspace of `E` spanned by the entries of a word `v : Fin n → E`. -/
abbrev entrySpan (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (v : Fin n → E) : Submodule F E :=
  RankMetric.colSupport F E v

/-- The rank weight $\mathrm{w}(v) = \dim_F \langle v_1, \dots, v_n \rangle_F$ of a word `v`. -/
abbrev rankWeight (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (v : Fin n → E) : ℕ :=
  RankMetric.rankWeight F E v

/-- The rank distance $d(u, v) = \mathrm{w}(u - v)$ between two words in `Fin n → E`. -/
abbrev rankDist (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (u v : Fin n → E) : ℕ :=
  RankMetric.vectorRankDist F E u v

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n n' : ℕ}

/-- Unfolding characterization of `entrySpan`. -/
theorem entrySpan_def (v : Fin n → E) : entrySpan F v = Submodule.span F (Set.range v) := by rfl

/-- Unfolding characterization of `rankWeight`. -/
theorem rankWeight_def (v : Fin n → E) : rankWeight F v = Module.finrank F (entrySpan F v) := by rfl

/-- Unfolding characterization of `rankDist`. -/
theorem rankDist_def (u v : Fin n → E) : rankDist F u v = rankWeight F (u - v) := by rfl

/-- The entry span of any finite-length word `v : Fin n → E` is finite-dimensional over `F`. -/
instance instModuleFiniteEntrySpan (v : Fin n → E) : Module.Finite F (entrySpan F v) :=
  Module.Finite.span_of_finite F (Set.finite_range v)

/-- Every coordinate `v i` belongs to `entrySpan F v`. -/
theorem mem_entrySpan_self (v : Fin n → E) (i : Fin n) : v i ∈ entrySpan F v :=
  Submodule.subset_span (Set.mem_range_self i)

/-- The entry span of the zero word is `⊥`. -/
@[simp, grind =] theorem entrySpan_zero : entrySpan F (0 : Fin n → E) = ⊥ := by
  rw [entrySpan_def, Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; rfl

/-- `entrySpan F v` vanishes if and only if `v = 0`. -/
@[simp, grind =] theorem entrySpan_eq_bot_iff {v : Fin n → E} : entrySpan F v = ⊥ ↔ v = 0 := by
  rw [entrySpan_def, Submodule.span_eq_bot]
  exact ⟨fun h ↦ funext fun i ↦ h (v i) (Set.mem_range_self i), fun h _ ⟨i, hx⟩ ↦ hx ▸ h ▸ rfl⟩

/-- Negating a word leaves its entry span unchanged. -/
@[simp, grind =] theorem entrySpan_neg (v : Fin n → E) : entrySpan F (-v) = entrySpan F v := by
  refine le_antisymm ?_ ?_ <;> rw [entrySpan_def, Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
  · exact Submodule.neg_mem _ (mem_entrySpan_self F v i)
  · simpa using Submodule.neg_mem _ (mem_entrySpan_self F (-v) i)

/-- Scaling `v : Fin n → E` by `c : E` maps `entrySpan F v` by left multiplication by `c`. -/
theorem entrySpan_smul (c : E) (v : Fin n → E) :
    entrySpan F (c • v) = Submodule.map (LinearMap.mulLeft F c) (entrySpan F v) := by
  rw [entrySpan_def, entrySpan_def, LinearMap.map_span]
  congr 1; ext; simp [LinearMap.mulLeft_apply]

/-- Subadditivity of `entrySpan` under vector addition. -/
theorem entrySpan_add_le (u v : Fin n → E) :
    entrySpan F (u + v) ≤ entrySpan F u ⊔ entrySpan F v := by
  rw [entrySpan_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
  exact Submodule.add_mem_sup (mem_entrySpan_self F u i) (mem_entrySpan_self F v i)

/-- Subadditivity of `entrySpan` under finite sums. -/
theorem entrySpan_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin n → E) :
    entrySpan F (∑ i ∈ s, f i) ≤ ⨆ i ∈ s, entrySpan F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    exact (entrySpan_add_le F _ _).trans (sup_le_sup_left ih _)

/-- Reindexing coordinates along a bijection preserves `entrySpan`. -/
@[simp, grind =] theorem entrySpan_comp_equiv (v : Fin n → E) (e : Fin n' ≃ Fin n) :
    entrySpan F (v ∘ e) = entrySpan F v := by
  rw [entrySpan_def, entrySpan_def, e.surjective.range_comp]

/-- Right multiplication by a matrix with entries in `F` stays inside `entrySpan F v`. -/
theorem entrySpan_vecMul_map_le (v : Fin n → E) (M : Matrix (Fin n) (Fin n') F) :
    entrySpan F (v ᵥ* M.map (algebraMap F E)) ≤ entrySpan F v := by
  rw [entrySpan_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  change ∑ i : Fin n, v i * algebraMap F E (M i j) ∈ entrySpan F v
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ (M i j) (mem_entrySpan_self F v i)

/-- Right multiplication by `A ∈ GL(n, F)` (mapped into `E`) preserves `entrySpan`. -/
@[simp, grind =]
theorem entrySpan_vecMul_map_gl (v : Fin n → E) (A : Matrix.GeneralLinearGroup (Fin n) F) :
    entrySpan F (v ᵥ* A.1.map (algebraMap F E)) = entrySpan F v := by
  refine le_antisymm (entrySpan_vecMul_map_le F v A.1) ?_
  have hinv : (v ᵥ* A.1.map (algebraMap F E)) ᵥ* (A⁻¹).1.map (algebraMap F E) = v := by
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, gl_mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
  simpa [hinv] using entrySpan_vecMul_map_le F (v ᵥ* A.1.map (algebraMap F E)) (A⁻¹).1

/-- The zero word has rank weight `0`. -/
@[grind =] theorem rankWeight_zero : rankWeight F (0 : Fin n → E) = 0 := by
  rw [rankWeight_def, entrySpan_zero, finrank_bot]

/-- A word has rank weight `0` if and only if it is the zero word. -/
@[grind =] theorem rankWeight_eq_zero_iff {v : Fin n → E} : rankWeight F v = 0 ↔ v = 0 := by
  rw [rankWeight_def, Submodule.finrank_eq_zero, entrySpan_eq_bot_iff]

/-- A word has positive rank weight if and only if it is nonzero. -/
theorem rankWeight_pos_iff {v : Fin n → E} : 0 < rankWeight F v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, rankWeight_eq_zero_iff]

/-- Negating a word preserves its rank weight. -/
@[grind =] theorem rankWeight_neg (v : Fin n → E) : rankWeight F (-v) = rankWeight F v := by
  rw [rankWeight_def, rankWeight_def, entrySpan_neg]

/-- Left multiplication by a nonzero element `c : E` preserves `F`-dimension on submodules of
`E`. -/
theorem finrank_map_mulLeft_of_ne_zero {c : E} (hc : c ≠ 0) (U : Submodule F E) :
    Module.finrank F (Submodule.map (LinearMap.mulLeft F c) U) = Module.finrank F U :=
  LinearEquiv.finrank_map_eq
    { toLinearMap := LinearMap.mulLeft F c
      invFun := fun x ↦ c⁻¹ * x
      left_inv := inv_mul_cancel_left₀ hc
      right_inv := mul_inv_cancel_left₀ hc } U

/-- Scaling a word by a nonzero scalar `c : E` preserves its rank weight over `F`. -/
theorem rankWeight_smul_of_ne_zero {c : E} (hc : c ≠ 0) (v : Fin n → E) :
    rankWeight F (c • v) = rankWeight F v := by
  rw [rankWeight_def, rankWeight_def, entrySpan_smul, finrank_map_mulLeft_of_ne_zero F hc]

/-- Subadditivity of `rankWeight` under addition. -/
theorem rankWeight_add_le (u v : Fin n → E) :
    rankWeight F (u + v) ≤ rankWeight F u + rankWeight F v := by
  rw [rankWeight_def, rankWeight_def, rankWeight_def]
  have hmono := Submodule.finrank_mono (entrySpan_add_le F u v)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (entrySpan F u) (entrySpan F v)
  omega

/-- Subadditivity of `rankWeight` under finite sums. -/
theorem rankWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin n → E) :
    rankWeight F (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rankWeight F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rankWeight_add_le F _ _).trans (Nat.add_le_add_left ih _)

/-- The rank weight of `v : Fin n → E` never exceeds `n`. -/
theorem rankWeight_le_length (v : Fin n → E) : rankWeight F v ≤ n := by
  rw [rankWeight_def, entrySpan_def, ← Fintype.range_linearCombination F v]
  exact (LinearMap.finrank_range_le (Fintype.linearCombination F v)).trans
    (Module.finrank_fin_fun F).le

/-- Over `E / F`, `rankWeight F v ≤ [E : F]`. -/
theorem rankWeight_le_finrank [FiniteDimensional F E] (v : Fin n → E) :
    rankWeight F v ≤ Module.finrank F E := Submodule.finrank_le (entrySpan F v)

/-- Over `E / F`, `rankWeight F v ≤ min [E : F] n`. -/
theorem rankWeight_le_min [FiniteDimensional F E] (v : Fin n → E) :
    rankWeight F v ≤ min (Module.finrank F E) n :=
  le_min (rankWeight_le_finrank F v) (rankWeight_le_length F v)

/-- Reindexing coordinates along `e : Fin n' ≃ Fin n` preserves `rankWeight`. -/
@[simp, grind =] theorem rankWeight_comp_equiv (v : Fin n → E) (e : Fin n' ≃ Fin n) :
    rankWeight F (v ∘ e) = rankWeight F v := by
  rw [rankWeight_def, rankWeight_def, entrySpan_comp_equiv]

/-- Right multiplication by `A ∈ GL(n, F)` (mapped into `E`) preserves `rankWeight`. -/
@[simp, grind =]
theorem rankWeight_vecMul_map_gl (v : Fin n → E) (A : Matrix.GeneralLinearGroup (Fin n) F) :
    rankWeight F (v ᵥ* A.1.map (algebraMap F E)) = rankWeight F v := by
  rw [rankWeight_def, rankWeight_def, entrySpan_vecMul_map_gl]

/-- Rank distance from a word to itself is `0`. -/
@[grind =] theorem rankDist_self (u : Fin n → E) : rankDist F u u = 0 := by
  rw [rankDist_def, sub_self, rankWeight_zero]

/-- Symmetry of `rankDist`. -/
theorem rankDist_comm (u v : Fin n → E) : rankDist F u v = rankDist F v u := by
  rw [rankDist_def, rankDist_def, ← neg_sub, rankWeight_neg]

/-- `rankDist F u v = 0` if and only if `u = v`. -/
@[grind =] theorem rankDist_eq_zero_iff {u v : Fin n → E} : rankDist F u v = 0 ↔ u = v := by
  rw [rankDist_def, rankWeight_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `rankDist`. -/
theorem rankDist_triangle (u v w : Fin n → E) :
    rankDist F u w ≤ rankDist F u v + rankDist F v w := by
  rw [rankDist_def, rankDist_def, rankDist_def]
  exact (show u - w = (u - v) + (v - w) by abel) ▸ rankWeight_add_le F (u - v) (v - w)

end RankWeight

/-! ### 2. Generator Matrices, Nondegeneracy, Weight Spectrum, Minimum Distance, Equivalence -/

section CodeInvariants

/-- The `F`-subspace of `ρ → E` spanned by the columns of `G : Matrix ρ (Fin n) E`. -/
def colSpanSubmodule (F : Type*) {E ρ : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (G : Matrix ρ (Fin n) E) : Submodule F (ρ → E) :=
  Submodule.span F (Set.range G.col)

/-- An `E`-linear code `C ≤ (Fin n → E)` is nondegenerate over `F` if every `k × n` generator
matrix `G` of `C` (with `k = dim_E C`) has `F`-column span of dimension `n`. -/
def IsNondegenerateRankCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  ∀ (k : ℕ) (G : Matrix (Fin k) (Fin n) E),
    Module.finrank E C = k → C.IsGeneratorMatrix G →
      Module.finrank F (colSpanSubmodule F G) = n

/-- The rank-weight spectrum $\mathrm{WS}(C) = \{\mathrm{w}(c) : c \in C, c \neq 0\}$. -/
def rankWeightSpectrum (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) : Set ℕ :=
  { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = w }

/-- The minimum rank distance $d(C) = \inf \mathrm{WS}(C)$ of a linear rank-metric code `C`. -/
abbrev minRankDist (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) : ℕ :=
  RankMetric.rankMinDist F E C

/-- A linear rank-metric code `C` is full weight spectrum (FWS) over `F` if its nonzero rank
weights cover `Set.Icc 1 (min [E : F] n)`. -/
def IsFWSRankCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  rankWeightSpectrum F C = Set.Icc 1 (min (Module.finrank F E) n)

/-- Two linear rank-metric codes `C, C' ≤ (Fin n → E)` are equivalent over `F` if `C' = C · A`
for some `A ∈ GL(n, F)`. -/
def AreEquivalentRankCodes (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C C' : TauCeti.LinearCode E (Fin n)) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin n) F,
    C' = C.map (Matrix.vecMulLinear (A.1.map (algebraMap F E)))

/-- Unfolding characterization of `colSpanSubmodule`. -/
theorem colSpanSubmodule_def (F : Type*) {E ρ : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (G : Matrix ρ (Fin n) E) :
    colSpanSubmodule F G = Submodule.span F (Set.range G.col) := by rfl

/-- The `F`-column span of `G : Matrix ρ (Fin n) E` is finite-dimensional over `F`. -/
instance instModuleFiniteColSpanSubmodule (F : Type*) {E ρ : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (G : Matrix ρ (Fin n) E) : Module.Finite F (colSpanSubmodule F G) :=
  Module.Finite.span_of_finite F (Set.finite_range G.col)

/-- Left multiplication by `B ∈ GL(ρ, E)` maps `colSpanSubmodule F G` via `mulVecLin B.1`. -/
theorem colSpanSubmodule_gl_mul (F : Type*) {E ρ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ρ] [DecidableEq ρ] {n : ℕ} (B : Matrix.GeneralLinearGroup ρ E)
    (G : Matrix ρ (Fin n) E) :
    colSpanSubmodule F (B.1 * G) =
      Submodule.map ((Matrix.mulVecLin B.1).restrictScalars F) (colSpanSubmodule F G) := by
  rw [colSpanSubmodule_def, colSpanSubmodule_def, LinearMap.map_span]; congr 1; ext y
  simp only [Set.mem_range, Set.mem_image, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨G.col j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩

/-- Left multiplication by `B ∈ GL(ρ, E)` preserves `Module.finrank F (colSpanSubmodule F G)`. -/
theorem finrank_colSpanSubmodule_gl_mul (F : Type*) {E ρ : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ρ] [DecidableEq ρ] {n : ℕ} (B : Matrix.GeneralLinearGroup ρ E)
    (G : Matrix ρ (Fin n) E) :
    Module.finrank F (colSpanSubmodule F (B.1 * G)) = Module.finrank F (colSpanSubmodule F G) := by
  let e : (ρ → E) ≃ₗ[F] (ρ → E) :=
    { toLinearMap := (Matrix.mulVecLin B.1).restrictScalars F
      invFun := (Matrix.mulVecLin (B⁻¹).1).restrictScalars F
      left_inv := fun x ↦ by
        change (B⁻¹).1 *ᵥ (B.1 *ᵥ x) = x; rw [mulVec_mulVec, gl_inv_mul, one_mulVec]
      right_inv := fun x ↦ by
        change B.1 *ᵥ ((B⁻¹).1 *ᵥ x) = x; rw [mulVec_mulVec, gl_mul_inv, one_mulVec] }
  rw [colSpanSubmodule_gl_mul]; exact LinearEquiv.finrank_map_eq e (colSpanSubmodule F G)

/-- A `k × n` generator matrix of a `k`-dimensional code `C` has `E`-linearly independent rows. -/
theorem linearIndependent_row_of_finrank_eq_of_isGeneratorMatrix {E : Type*} [Field E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) : LinearIndependent E G.row := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  have hdim := G.vecMulLinear.finrank_range_add_finrank_ker
  rw [← Matrix.generatedBy_def, hG, hk, Module.finrank_fin_fun] at hdim
  have hker : LinearMap.ker G.vecMulLinear = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have hmem : a ∈ LinearMap.ker G.vecMulLinear := by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum]
    simpa [Matrix.row_def] using ha
  rw [hker, Submodule.mem_bot] at hmem; exact congrFun hmem i

private lemma vecMul_of_single {E : Type*} [Field E] {k : ℕ} (L : (Fin k → E) →ₗ[E] (Fin k → E))
    (a : Fin k → E) : a ᵥ* Matrix.of (fun i j ↦ L (Pi.single i 1) j) = L a := by
  ext j
  have ha : ∑ i : Fin k, a i • Pi.single i (1 : E) = a := by ext r; simp [Pi.single_apply]
  have h1 : (a ᵥ* Matrix.of fun i j ↦ L (Pi.single i 1) j) j =
      (∑ i : Fin k, a i • L (Pi.single i 1)) j := by simp [vecMul, dotProduct, Finset.sum_apply]
  have h2 : ∑ i : Fin k, a i • L (Pi.single i 1) = L a := by
    conv_rhs => rw [← ha]; rw [map_sum]; simp only [map_smul]
  rw [h1, h2]

/-- Any two `k × n` generator matrices of a `k`-dimensional code `C` differ by left multiplication
by some `B ∈ GL(Fin k, E)`. -/
theorem exists_gl_mul_eq_of_isGeneratorMatrix {E : Type*} [Field E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG₁ : C.IsGeneratorMatrix G₁) (hG₂ : C.IsGeneratorMatrix G₂) :
    ∃ B : Matrix.GeneralLinearGroup (Fin k) E, B.1 * G₁ = G₂ := by
  have hli₁ := linearIndependent_row_of_finrank_eq_of_isGeneratorMatrix hk hG₁
  have hli₂ := linearIndependent_row_of_finrank_eq_of_isGeneratorMatrix hk hG₂
  let φ : (Fin k → E) ≃ₗ[E] (Fin k → E) :=
    (hG₂.encodingEquiv hli₂).trans (hG₁.encodingEquiv hli₁).symm
  let M : Matrix (Fin k) (Fin k) E := Matrix.of fun i j ↦ φ (Pi.single i 1) j
  let M' : Matrix (Fin k) (Fin k) E := Matrix.of fun i j ↦ φ.symm (Pi.single i 1) j
  have hM : ∀ a, a ᵥ* M = φ a := vecMul_of_single φ.toLinearMap
  have hM' : ∀ a, a ᵥ* M' = φ.symm a := vecMul_of_single φ.symm.toLinearMap
  have hs : ∀ {m : ℕ} (A : Matrix (Fin k) (Fin m) E) (i : Fin k) (j : Fin m),
      (Pi.single i (1 : E) ᵥ* A) j = A i j := fun A i j ↦ by rw [single_vecMul, one_smul]; rfl
  let B : Matrix.GeneralLinearGroup (Fin k) E :=
    { val := M
      inv := M'
      val_inv := Matrix.ext fun i j ↦ by
        rw [← hs (M * M'), ← vecMul_vecMul, hM, hM', LinearEquiv.symm_apply_apply]
        simp [Pi.single_apply, eq_comm]; rfl
      inv_val := Matrix.ext fun i j ↦ by
        rw [← hs (M' * M), ← vecMul_vecMul, hM', hM, LinearEquiv.apply_symm_apply]
        simp [Pi.single_apply, eq_comm]; rfl }
  refine ⟨B, Matrix.ext fun i j ↦ ?_⟩
  have hvec : φ (Pi.single i 1) ᵥ* G₁ = Pi.single i (1 : E) ᵥ* G₂ := by
    change (hG₁.encodingEquiv hli₁).symm (hG₂.encodingEquiv hli₂ (Pi.single i 1)) ᵥ* G₁ = _
    rw [hG₁.vecMul_encodingEquiv_symm_apply hli₁, hG₂.coe_encodingEquiv_apply hli₂]
  change (M * G₁) i j = G₂ i j
  rw [← hs (M * G₁), ← vecMul_vecMul, hM, congrFun hvec j, hs G₂]

/-- Any two `k × n` generator matrices of a `k`-dimensional code `C` have equal `F`-column-span
dimension. -/
theorem finrank_colSpanSubmodule_eq_of_isGeneratorMatrix (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G₁ G₂ : Matrix (Fin k) (Fin n) E} (hk : Module.finrank E C = k)
    (hG₁ : C.IsGeneratorMatrix G₁) (hG₂ : C.IsGeneratorMatrix G₂) :
    Module.finrank F (colSpanSubmodule F G₁) = Module.finrank F (colSpanSubmodule F G₂) := by
  obtain ⟨B, rfl⟩ := exists_gl_mul_eq_of_isGeneratorMatrix hk hG₁ hG₂
  exact (finrank_colSpanSubmodule_gl_mul F B G₁).symm

/-- `Module.finrank F (colSpanSubmodule F G) = n` iff `LinearIndependent F G.col`. -/
theorem finrank_colSpanSubmodule_eq_iff_linearIndependent_col (F : Type*) {E ρ : Type*} [Field F]
    [Field E] [Algebra F E] {n : ℕ} (G : Matrix ρ (Fin n) E) :
    Module.finrank F (colSpanSubmodule F G) = n ↔ LinearIndependent F G.col := by
  let L : (Fin n → F) →ₗ[F] (ρ → E) := Fintype.linearCombination F G.col
  have hdim := L.finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination F G.col, Module.finrank_fin_fun] at hdim
  have hli : LinearIndependent F G.col ↔ LinearMap.ker L = ⊥ :=
    Fintype.linearIndependent_iff.trans ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun a ha ↦
      funext (h a ha), fun h a ha i ↦ congrFun ((Submodule.mem_bot F).mp (h ▸ ha)) i⟩
  rw [colSpanSubmodule_def] at *; rw [hli, ← Submodule.finrank_eq_zero]; omega

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- Unfolding characterization of `IsNondegenerateRankCode`. -/
theorem isNondegenerateRankCode_def (C : TauCeti.LinearCode E (Fin n)) :
    IsNondegenerateRankCode F C ↔
      ∀ (k : ℕ) (G : Matrix (Fin k) (Fin n) E),
        Module.finrank E C = k → C.IsGeneratorMatrix G →
          Module.finrank F (colSpanSubmodule F G) = n := by rfl

/-- `C` is nondegenerate over `F` iff some `k × n` generator matrix of `C` (`k = dim_E C`) has
`F`-column span of dimension `n`. -/
theorem isNondegenerateRankCode_iff_exists_generatorMatrix (C : TauCeti.LinearCode E (Fin n)) :
    IsNondegenerateRankCode F C ↔
      ∃ (k : ℕ) (G : Matrix (Fin k) (Fin n) E),
        Module.finrank E C = k ∧ C.IsGeneratorMatrix G ∧
          Module.finrank F (colSpanSubmodule F G) = n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨G, hG, -⟩ := C.exists_isGeneratorMatrix
    exact ⟨Module.finrank E C, G, rfl, hG, h _ G rfl hG⟩
  · rintro ⟨k₀, G₀, hk₀, hG₀, hcol⟩ k G hk hG
    cases hk₀.symm.trans hk
    exact (finrank_colSpanSubmodule_eq_of_isGeneratorMatrix F hk hG hG₀).trans hcol

/-- `C` is nondegenerate over `F` iff the columns of every `k × n` generator matrix (`k = dim_E C`)
are `F`-linearly independent. -/
theorem isNondegenerateRankCode_iff_linearIndependent_col (C : TauCeti.LinearCode E (Fin n)) :
    IsNondegenerateRankCode F C ↔
      ∀ (k : ℕ) (G : Matrix (Fin k) (Fin n) E),
        Module.finrank E C = k → C.IsGeneratorMatrix G → LinearIndependent F G.col := by
  simp only [isNondegenerateRankCode_def, finrank_colSpanSubmodule_eq_iff_linearIndependent_col]

/-- For a fixed generator matrix `G` of `C` with `dim_E C = k`, nondegeneracy is equivalent to
`LinearIndependent F G.col`. -/
theorem isNondegenerateRankCode_iff_linearIndependent_col_of_isGeneratorMatrix {k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) :
    IsNondegenerateRankCode F C ↔ LinearIndependent F G.col := by
  rw [isNondegenerateRankCode_iff_exists_generatorMatrix]
  refine ⟨fun ⟨k', G', hk', hG', hcol⟩ ↦ ?_, fun hli ↦
    ⟨k, G, hk, hG, (finrank_colSpanSubmodule_eq_iff_linearIndependent_col F G).mpr hli⟩⟩
  cases hk'.symm.trans hk
  rw [← finrank_colSpanSubmodule_eq_iff_linearIndependent_col,
    finrank_colSpanSubmodule_eq_of_isGeneratorMatrix F hk hG hG']
  exact hcol

/-- Dot-product characterization of `IsNondegenerateRankCode`. -/
theorem isNondegenerateRankCode_iff_forall_ne_zero_dotProduct (C : TauCeti.LinearCode E (Fin n)) :
    IsNondegenerateRankCode F C ↔
      ∀ a : Fin n → F, a ≠ 0 → ∃ c ∈ C, (fun i ↦ algebraMap F E (a i)) ⬝ᵥ c ≠ 0 := by
  obtain ⟨G, hG, -⟩ := C.exists_isGeneratorMatrix
  have hG_eq : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [isNondegenerateRankCode_iff_linearIndependent_col_of_isGeneratorMatrix F rfl hG,
    Fintype.linearIndependent_iff]
  constructor
  · intro hli a ha
    have hsum : ∑ j : Fin n, a j • G.col j ≠ 0 := fun h0 ↦ ha (funext (hli a h0))
    have ⟨r, hr⟩ : ∃ r, (∑ j : Fin n, a j • G.col j) r ≠ 0 := by
      by_contra! hall; exact hsum (funext hall)
    refine ⟨G.row r, (SetLike.ext_iff.mp hG_eq _).mp (G.row_mem_generatedBy r), ?_⟩
    simpa [dotProduct, Finset.sum_apply, Algebra.smul_def, col, row] using hr
  · intro hdot a ha
    by_contra hne
    obtain ⟨c, hc, hcd⟩ := hdot a (fun h0 ↦ hne (fun i ↦ congrFun h0 i))
    rw [← hG_eq, Matrix.mem_generatedBy_iff] at hc; obtain ⟨x, rfl⟩ := hc
    have hmul : G *ᵥ (fun i ↦ algebraMap F E (a i)) = 0 := by
      ext r; rw [mulVec, dotProduct_comm]
      simpa [dotProduct, Finset.sum_apply, Algebra.smul_def, col] using congrFun ha r
    rw [dotProduct_comm, ← dotProduct_mulVec, hmul, dotProduct_zero] at hcd
    exact hcd rfl

/-- Any nondegenerate `[n, k]` rank-metric code over `E / F` satisfies `n ≤ k * [E : F]`. -/
theorem length_le_mul_finrank_of_isNondegenerateRankCode [FiniteDimensional F E]
    {C : TauCeti.LinearCode E (Fin n)} (hC : IsNondegenerateRankCode F C) :
    n ≤ Module.finrank E C * Module.finrank F E := by
  obtain ⟨G, hG, -⟩ := C.exists_isGeneratorMatrix
  have hle := Submodule.finrank_le (colSpanSubmodule F G)
  rw [hC _ G rfl hG, Module.finrank_pi_fintype F] at hle; simpa using hle

/-- A nondegenerate rank-metric code of positive length `1 ≤ n` is nontrivial (`C ≠ ⊥`). -/
theorem ne_bot_of_isNondegenerateRankCode {C : TauCeti.LinearCode E (Fin n)} (hn : 1 ≤ n)
    (hC : IsNondegenerateRankCode F C) : C ≠ ⊥ := by
  intro hbot
  rw [hbot, isNondegenerateRankCode_iff_forall_ne_zero_dotProduct] at hC
  let a : Fin n → F := Pi.single ⟨0, by omega⟩ 1
  have ha : a ≠ 0 := fun h0 ↦ (one_ne_zero (α := F)) (by simpa [a] using congrFun h0 ⟨0, by omega⟩)
  obtain ⟨c, hc, hdot⟩ := hC a ha
  rw [Submodule.mem_bot] at hc; subst hc; exact hdot (by simp)

/-- Unfolding characterization of `rankWeightSpectrum`. -/
theorem rankWeightSpectrum_def (C : TauCeti.LinearCode E (Fin n)) :
    rankWeightSpectrum F C = { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = w } := by rfl

/-- Membership characterization for `rankWeightSpectrum`. -/
@[simp, grind =] theorem mem_rankWeightSpectrum_iff {C : TauCeti.LinearCode E (Fin n)} {w : ℕ} :
    w ∈ rankWeightSpectrum F C ↔ ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = w := by rfl

/-- The rank weight of any nonzero codeword belongs to `rankWeightSpectrum F C`. -/
theorem rankWeight_mem_rankWeightSpectrum {C : TauCeti.LinearCode E (Fin n)} {c : Fin n → E}
    (hc : c ∈ C) (hne : c ≠ 0) : rankWeight F c ∈ rankWeightSpectrum F C := ⟨c, hc, hne, rfl⟩

/-- Monotonicity of `rankWeightSpectrum` under code inclusion. -/
theorem rankWeightSpectrum_mono {C₁ C₂ : TauCeti.LinearCode E (Fin n)} (h : C₁ ≤ C₂) :
    rankWeightSpectrum F C₁ ⊆ rankWeightSpectrum F C₂ := by
  rintro w ⟨c, hc, hne, hw⟩; exact ⟨c, h hc, hne, hw⟩

/-- The zero code `⊥` has empty rank-weight spectrum. -/
@[simp, grind =]
theorem rankWeightSpectrum_bot : rankWeightSpectrum F (⊥ : TauCeti.LinearCode E (Fin n)) = ∅ := by
  ext; simp

/-- Every weight in `rankWeightSpectrum F C` lies in `Set.Icc 1 n`. -/
theorem rankWeightSpectrum_subset_Icc_length (C : TauCeti.LinearCode E (Fin n)) :
    rankWeightSpectrum F C ⊆ Set.Icc 1 n := by
  rintro w ⟨c, -, hne, rfl⟩; exact ⟨(rankWeight_pos_iff F).mpr hne, rankWeight_le_length F c⟩

/-- Over `E / F`, `rankWeightSpectrum F C ⊆ Set.Icc 1 (min [E : F] n)`. -/
theorem rankWeightSpectrum_subset_Icc [FiniteDimensional F E] (C : TauCeti.LinearCode E (Fin n)) :
    rankWeightSpectrum F C ⊆ Set.Icc 1 (min (Module.finrank F E) n) := by
  rintro w ⟨c, -, hne, rfl⟩; exact ⟨(rankWeight_pos_iff F).mpr hne, rankWeight_le_min F c⟩

/-- The rank-weight spectrum of any finite-length code is finite. -/
theorem finite_rankWeightSpectrum (C : TauCeti.LinearCode E (Fin n)) :
    (rankWeightSpectrum F C).Finite :=
  (Set.finite_Icc 1 n).subset (rankWeightSpectrum_subset_Icc_length F C)

private lemma ncard_Icc_one (M : ℕ) : (Set.Icc 1 M).ncard = M := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- `(rankWeightSpectrum F C).ncard ≤ n`. -/
theorem ncard_rankWeightSpectrum_le_length (C : TauCeti.LinearCode E (Fin n)) :
    (rankWeightSpectrum F C).ncard ≤ n :=
  (Set.ncard_le_ncard (rankWeightSpectrum_subset_Icc_length F C) (Set.finite_Icc 1 n)).trans
    (ncard_Icc_one n).le

/-- Over `E / F`, `(rankWeightSpectrum F C).ncard ≤ min [E : F] n`. -/
theorem ncard_rankWeightSpectrum_le_min [FiniteDimensional F E]
    (C : TauCeti.LinearCode E (Fin n)) :
    (rankWeightSpectrum F C).ncard ≤ min (Module.finrank F E) n :=
  (Set.ncard_le_ncard (rankWeightSpectrum_subset_Icc F C) (Set.finite_Icc 1 _)).trans
    (ncard_Icc_one _).le

/-- `rankWeightSpectrum F C` is nonempty if and only if `C ≠ ⊥`. -/
theorem rankWeightSpectrum_nonempty_iff (C : TauCeti.LinearCode E (Fin n)) :
    (rankWeightSpectrum F C).Nonempty ↔ C ≠ ⊥ := by
  constructor
  · rintro ⟨_, c, hc, hne, -⟩ rfl; rw [Submodule.mem_bot] at hc; exact hne hc
  · intro hne
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨rankWeight F c, c, hc, hc0, rfl⟩

/-- `rankWeightSpectrum F C` is nonempty if and only if `1 ≤ Module.finrank E C`. -/
theorem rankWeightSpectrum_nonempty_iff_one_le_finrank (C : TauCeti.LinearCode E (Fin n)) :
    (rankWeightSpectrum F C).Nonempty ↔ 1 ≤ Module.finrank E C := by
  rw [rankWeightSpectrum_nonempty_iff, Nat.one_le_iff_ne_zero, not_iff_not,
    Submodule.finrank_eq_zero]

/-- Unfolding characterization of `minRankDist`. -/
theorem minRankDist_def (C : TauCeti.LinearCode E (Fin n)) :
    minRankDist F C = sInf (rankWeightSpectrum F C) := by rfl

/-- Minimum rank distance agrees with the infimum of pairwise rank distances on distinct words. -/
theorem minRankDist_eq_sInf_rankDist (C : TauCeti.LinearCode E (Fin n)) :
    minRankDist F C = sInf { d : ℕ | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ rankDist F c₁ c₂ = d } := by
  rw [minRankDist_def]; congr 1; ext d; constructor
  · rintro ⟨c, hc, hne, rfl⟩; exact ⟨c, hc, 0, C.zero_mem, hne, by simp [rankDist_def]⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, rfl⟩
    exact ⟨c₁ - c₂, C.sub_mem hc₁ hc₂, sub_ne_zero.mpr hne, rfl⟩

/-- For `C ≠ ⊥`, `minRankDist F C ∈ rankWeightSpectrum F C`. -/
theorem minRankDist_mem_rankWeightSpectrum {C : TauCeti.LinearCode E (Fin n)} (hC : C ≠ ⊥) :
    minRankDist F C ∈ rankWeightSpectrum F C :=
  Nat.sInf_mem ((rankWeightSpectrum_nonempty_iff F C).mpr hC)

/-- For `C ≠ ⊥`, `1 ≤ minRankDist F C`. -/
theorem one_le_minRankDist {C : TauCeti.LinearCode E (Fin n)} (hC : C ≠ ⊥) :
    1 ≤ minRankDist F C :=
  (rankWeightSpectrum_subset_Icc_length F C (minRankDist_mem_rankWeightSpectrum F hC)).1

/-- Every nonzero codeword of `C` has rank weight at least `minRankDist F C`. -/
theorem minRankDist_le_rankWeight {C : TauCeti.LinearCode E (Fin n)} {c : Fin n → E}
    (hc : c ∈ C) (hne : c ≠ 0) : minRankDist F C ≤ rankWeight F c :=
  Nat.sInf_le (rankWeight_mem_rankWeightSpectrum F hc hne)

/-- Over `E / F`, `(rankWeightSpectrum F C).ncard ≤ min [E : F] n - minRankDist F C + 1`
when `C ≠ ⊥`. -/
theorem ncard_rankWeightSpectrum_le_sub_minRankDist [FiniteDimensional F E]
    {C : TauCeti.LinearCode E (Fin n)} (hC : C ≠ ⊥) :
    (rankWeightSpectrum F C).ncard ≤ min (Module.finrank F E) n - minRankDist F C + 1 := by
  have hd_le := (rankWeightSpectrum_subset_Icc F C (minRankDist_mem_rankWeightSpectrum F hC)).2
  have hsub : rankWeightSpectrum F C ⊆ Set.Icc (minRankDist F C) (min (Module.finrank F E) n) := by
    rintro w ⟨c, hc, hne, rfl⟩; exact ⟨minRankDist_le_rankWeight F hc hne, rankWeight_le_min F c⟩
  refine (Set.ncard_le_ncard hsub (Set.finite_Icc _ _)).trans ?_
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- Unfolding characterization of `IsFWSRankCode`. -/
@[simp, grind =] theorem isFWSRankCode_def (C : TauCeti.LinearCode E (Fin n)) :
    IsFWSRankCode F C ↔ rankWeightSpectrum F C = Set.Icc 1 (min (Module.finrank F E) n) := by rfl

/-- Over `E / F`, `IsFWSRankCode F C ↔ (rankWeightSpectrum F C).ncard = min [E : F] n`. -/
theorem isFWSRankCode_iff_ncard_eq [FiniteDimensional F E] (C : TauCeti.LinearCode E (Fin n)) :
    IsFWSRankCode F C ↔ (rankWeightSpectrum F C).ncard = min (Module.finrank F E) n := by
  rw [isFWSRankCode_def]; refine ⟨fun h ↦ by rw [h, ncard_Icc_one], fun h ↦ ?_⟩
  refine Set.eq_of_subset_of_ncard_le (rankWeightSpectrum_subset_Icc F C) ?_ (Set.finite_Icc 1 _)
  rw [h, ncard_Icc_one]

/-- Unfolding characterization of `AreEquivalentRankCodes`. -/
theorem areEquivalentRankCodes_def (C C' : TauCeti.LinearCode E (Fin n)) :
    AreEquivalentRankCodes F C C' ↔
      ∃ A : Matrix.GeneralLinearGroup (Fin n) F,
        C' = C.map (Matrix.vecMulLinear (A.1.map (algebraMap F E))) := by rfl

private def vecMulMapGLEquiv (A : Matrix.GeneralLinearGroup (Fin n) F) :
    (Fin n → E) ≃ₗ[E] (Fin n → E) where
  toLinearMap := Matrix.vecMulLinear (A.1.map (algebraMap F E))
  invFun := Matrix.vecMulLinear ((A⁻¹).1.map (algebraMap F E))
  left_inv x := by
    change (x ᵥ* A.1.map (algebraMap F E)) ᵥ* (A⁻¹).1.map (algebraMap F E) = x
    rw [vecMul_vecMul, ← Matrix.map_mul, gl_mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
      vecMul_one]
  right_inv x := by
    change (x ᵥ* (A⁻¹).1.map (algebraMap F E)) ᵥ* A.1.map (algebraMap F E) = x
    rw [vecMul_vecMul, ← Matrix.map_mul, gl_inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
      vecMul_one]

/-- Reflexivity of `AreEquivalentRankCodes`. -/
@[refl] theorem AreEquivalentRankCodes.refl (C : TauCeti.LinearCode E (Fin n)) :
    AreEquivalentRankCodes F C C := by
  refine ⟨1, ?_⟩
  have h1 : Matrix.vecMulLinear (((1 : Matrix.GeneralLinearGroup (Fin n) F).1).map
      (algebraMap F E)) = LinearMap.id :=
    LinearMap.ext fun x ↦ by simp [Matrix.map_one _ (map_zero _) (map_one _)]
  rw [h1, Submodule.map_id]

end CodeInvariants

section EquivalenceProps

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
  {C C' C₁ C₂ C₃ : TauCeti.LinearCode E (Fin n)}

/-- Symmetry of `AreEquivalentRankCodes`. -/
@[symm] theorem AreEquivalentRankCodes.symm (h : AreEquivalentRankCodes F C C') :
    AreEquivalentRankCodes F C' C := by
  obtain ⟨A, rfl⟩ := h; refine ⟨A⁻¹, ?_⟩; rw [← Submodule.map_comp]
  have hcomp : (Matrix.vecMulLinear ((A⁻¹).1.map (algebraMap F E))).comp
      (Matrix.vecMulLinear (A.1.map (algebraMap F E))) = LinearMap.id :=
    LinearMap.ext fun x ↦ by
      change (x ᵥ* A.1.map (algebraMap F E)) ᵥ* (A⁻¹).1.map (algebraMap F E) = x
      rw [vecMul_vecMul, ← Matrix.map_mul, gl_mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
        vecMul_one]
  rw [hcomp, Submodule.map_id]

/-- Transitivity of `AreEquivalentRankCodes`. -/
@[trans] theorem AreEquivalentRankCodes.trans (h₁₂ : AreEquivalentRankCodes F C₁ C₂)
    (h₂₃ : AreEquivalentRankCodes F C₂ C₃) : AreEquivalentRankCodes F C₁ C₃ := by
  obtain ⟨A, rfl⟩ := h₁₂; obtain ⟨B, rfl⟩ := h₂₃
  refine ⟨A * B, ?_⟩; rw [← Submodule.map_comp]; congr 1
  refine LinearMap.ext fun x ↦ ?_
  change (x ᵥ* A.1.map (algebraMap F E)) ᵥ* B.1.map (algebraMap F E) =
    x ᵥ* (A * B).1.map (algebraMap F E)
  rw [vecMul_vecMul, ← Matrix.map_mul]; rfl

/-- Equivalent rank-metric codes have equal `E`-dimension. -/
theorem AreEquivalentRankCodes.finrank_eq (h : AreEquivalentRankCodes F C C') :
    Module.finrank E C = Module.finrank E C' := by
  obtain ⟨A, rfl⟩ := h; exact (LinearEquiv.finrank_map_eq (vecMulMapGLEquiv F A) C).symm

/-- Equivalent rank-metric codes have identical rank-weight spectra. -/
theorem AreEquivalentRankCodes.rankWeightSpectrum_eq (h : AreEquivalentRankCodes F C C') :
    rankWeightSpectrum F C = rankWeightSpectrum F C' := by
  obtain ⟨A, rfl⟩ := h; ext w
  simp only [mem_rankWeightSpectrum_iff, Submodule.mem_map, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨c, hc, hne, rfl⟩
    exact ⟨c ᵥ* A.1.map (algebraMap F E), ⟨c, hc, rfl⟩,
      fun h0 ↦ hne ((vecMulMapGLEquiv F A).injective (by simpa [vecMulMapGLEquiv] using h0)),
      rankWeight_vecMul_map_gl F c A⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, hne, rfl⟩
    exact ⟨c, hc, fun h0 ↦ hne (by simp [h0]), (rankWeight_vecMul_map_gl F c A).symm⟩

/-- Equivalent rank-metric codes have equal minimum rank distance. -/
theorem AreEquivalentRankCodes.minRankDist_eq (h : AreEquivalentRankCodes F C C') :
    minRankDist F C = minRankDist F C' := by
  rw [minRankDist_def, minRankDist_def, h.rankWeightSpectrum_eq]

/-- Equivalent rank-metric codes are simultaneously FWS or non-FWS. -/
theorem AreEquivalentRankCodes.isFWSRankCode_iff (h : AreEquivalentRankCodes F C C') :
    IsFWSRankCode F C ↔ IsFWSRankCode F C' := by
  rw [isFWSRankCode_def, isFWSRankCode_def, h.rankWeightSpectrum_eq]

private lemma isNondegenerateRankCode_map_gl (hC : IsNondegenerateRankCode F C)
    (A : Matrix.GeneralLinearGroup (Fin n) F) :
    IsNondegenerateRankCode F (C.map (Matrix.vecMulLinear (A.1.map (algebraMap F E)))) := by
  rw [isNondegenerateRankCode_iff_forall_ne_zero_dotProduct] at hC ⊢
  intro a ha
  have ha' : A.1 *ᵥ a ≠ 0 := fun h0 ↦ ha <| by
    have hinv : (A⁻¹).1 *ᵥ (A.1 *ᵥ a) = a := by rw [mulVec_mulVec, gl_inv_mul, one_mulVec]
    simpa [h0] using hinv.symm
  obtain ⟨c, hc, hdot⟩ := hC (A.1 *ᵥ a) ha'
  refine ⟨c ᵥ* A.1.map (algebraMap F E), Submodule.mem_map_of_mem hc, ?_⟩
  have heq : (fun i ↦ algebraMap F E (a i)) ⬝ᵥ (c ᵥ* A.1.map (algebraMap F E)) =
      (fun i ↦ algebraMap F E ((A.1 *ᵥ a) i)) ⬝ᵥ c := by
    rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
    congr 1; ext i; simp [mulVec, dotProduct]
  rwa [heq]

/-- Rank-metric code equivalence preserves `IsNondegenerateRankCode`. -/
theorem AreEquivalentRankCodes.isNondegenerateRankCode_iff (h : AreEquivalentRankCodes F C C') :
    IsNondegenerateRankCode F C ↔ IsNondegenerateRankCode F C' :=
  ⟨fun hC ↦ by obtain ⟨A, rfl⟩ := h; exact isNondegenerateRankCode_map_gl hC A,
   fun hC' ↦ by obtain ⟨A, rfl⟩ := h.symm; exact isNondegenerateRankCode_map_gl hC' A⟩

end EquivalenceProps

/-! ### 3. Maximum Weight-Spectrum Functions $L_{\mathrm{rk}}$ and $L_{\mathrm{rk}}$-Optimality -/

/-- Set of rank-weight spectrum sizes achieved by nondegenerate `[n, k]` codes over `E / F`. -/
def achievableCodeSpectrumSizes (F E : Type*) [Field F] [Field E] [Algebra F E] (n k : ℕ) :
    Set ℕ :=
  { s : ℕ | ∃ C : TauCeti.LinearCode E (Fin n),
    Module.finrank E C = k ∧ IsNondegenerateRankCode F C ∧ s = (rankWeightSpectrum F C).ncard }

/-- Maximum number of nonzero rank weights of a nondegenerate `[n, k]` code over `E / F`. -/
def maxCodeWeightSpectrumSize (F E : Type*) [Field F] [Field E] [Algebra F E] (n k : ℕ) : ℕ :=
  sSup (achievableCodeSpectrumSizes F E n k)

/-- Set of rank-weight spectrum sizes achieved by nondegenerate `[n, k]_{q^m/q}` codes. -/
def achievableRankSpectrumSizes (n m k q : ℕ) : Set ℕ :=
  { s : ℕ | ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E)
      (C : TauCeti.LinearCode E (Fin n)),
    Nat.card F = q ∧ Module.finrank F E = m ∧ Module.finrank E C = k ∧
      IsNondegenerateRankCode F C ∧ s = (rankWeightSpectrum F C).ncard }

/-- Maximum number $L_{\mathrm{rk}}(n, m, k, q)$ of nonzero rank weights of a nondegenerate
`[n, k]_{q^m/q}` code. -/
def maxNumRankWeights (n m k q : ℕ) : ℕ :=
  sSup (achievableRankSpectrumSizes n m k q)

/-- Unfolding characterization of `achievableCodeSpectrumSizes`. -/
theorem achievableCodeSpectrumSizes_def (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n k : ℕ) :
    achievableCodeSpectrumSizes F E n k =
      { s : ℕ | ∃ C : TauCeti.LinearCode E (Fin n),
        Module.finrank E C = k ∧ IsNondegenerateRankCode F C ∧
          s = (rankWeightSpectrum F C).ncard } := by rfl

/-- Unfolding characterization of `maxCodeWeightSpectrumSize`. -/
theorem maxCodeWeightSpectrumSize_def (F E : Type*) [Field F] [Field E] [Algebra F E] (n k : ℕ) :
    maxCodeWeightSpectrumSize F E n k = sSup (achievableCodeSpectrumSizes F E n k) := by rfl

/-- Unfolding characterization of `achievableRankSpectrumSizes`. -/
theorem achievableRankSpectrumSizes_def (n m k q : ℕ) :
    achievableRankSpectrumSizes n m k q =
      { s : ℕ | ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E)
          (C : TauCeti.LinearCode E (Fin n)),
        Nat.card F = q ∧ Module.finrank F E = m ∧ Module.finrank E C = k ∧
          IsNondegenerateRankCode F C ∧ s = (rankWeightSpectrum F C).ncard } := by rfl

/-- Unfolding characterization of `maxNumRankWeights`. -/
theorem maxNumRankWeights_def (n m k q : ℕ) :
    maxNumRankWeights n m k q = sSup (achievableRankSpectrumSizes n m k q) := by rfl

/-- `achievableCodeSpectrumSizes F E n k` is bounded above by `n`. -/
theorem bddAbove_achievableCodeSpectrumSizes (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n k : ℕ) : BddAbove (achievableCodeSpectrumSizes F E n k) := by
  refine ⟨n, ?_⟩; rintro s ⟨C, -, -, rfl⟩; exact ncard_rankWeightSpectrum_le_length F C

/-- `achievableRankSpectrumSizes n m k q` is bounded above by `min m n`. -/
theorem bddAbove_achievableRankSpectrumSizes (n m k q : ℕ) :
    BddAbove (achievableRankSpectrumSizes n m k q) := by
  refine ⟨min m n, ?_⟩; rintro s ⟨F, E, _, _, _, _, C, -, hm, -, -, rfl⟩
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  exact hm ▸ ncard_rankWeightSpectrum_le_min F C

/-- Any nondegenerate `[n, k]` code `C` over `E / F` has spectrum size at most
`maxCodeWeightSpectrumSize F E n k`. -/
theorem ncard_rankWeightSpectrum_le_maxCodeWeightSpectrumSize (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hk : Module.finrank E C = k) (hC : IsNondegenerateRankCode F C) :
    (rankWeightSpectrum F C).ncard ≤ maxCodeWeightSpectrumSize F E n k :=
  le_csSup (bddAbove_achievableCodeSpectrumSizes F E n k) ⟨C, hk, hC, rfl⟩

/-- Trivial upper bound `maxCodeWeightSpectrumSize F E n k ≤ min [E : F] n`. -/
theorem maxCodeWeightSpectrumSize_le_min (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (n k : ℕ) :
    maxCodeWeightSpectrumSize F E n k ≤ min (Module.finrank F E) n := by
  rcases (achievableCodeSpectrumSizes F E n k).eq_empty_or_nonempty with hemp | hne
  · rw [maxCodeWeightSpectrumSize_def, hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne ?_; rintro s ⟨C, -, -, rfl⟩; exact ncard_rankWeightSpectrum_le_min F C

/-- Trivial upper bound $L_{\mathrm{rk}}(n, m, k, q) \le \min(m, n)$. -/
theorem maxNumRankWeights_le_min (n m k q : ℕ) : maxNumRankWeights n m k q ≤ min m n := by
  rcases (achievableRankSpectrumSizes n m k q).eq_empty_or_nonempty with hemp | hne
  · rw [maxNumRankWeights_def, hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne ?_; rintro s ⟨F, E, _, _, _, _, C, -, hm, -, -, rfl⟩
    have _ : FiniteDimensional F E := Module.Finite.of_finite
    exact hm ▸ ncard_rankWeightSpectrum_le_min F C

/-- Transport of a linear code along a field ring isomorphism `eE : E₁ ≃+* E₂`. -/
def transportCode {E₁ E₂ : Type*} [Field E₁] [Field E₂] (eE : E₁ ≃+* E₂) {n : ℕ}
    (C : TauCeti.LinearCode E₁ (Fin n)) : TauCeti.LinearCode E₂ (Fin n) where
  carrier := { w : Fin n → E₂ | (fun i ↦ eE.symm (w i)) ∈ C }
  add_mem' {a b} ha hb := by
    change (fun i ↦ eE.symm (a i + b i)) ∈ C
    rw [show (fun i ↦ eE.symm (a i + b i)) = (fun i ↦ eE.symm (a i)) + fun i ↦ eE.symm (b i) from
      funext fun i ↦ map_add eE.symm (a i) (b i)]
    exact C.add_mem ha hb
  zero_mem' := by
    change (fun i ↦ eE.symm (0 : E₂)) ∈ C
    rw [show (fun _ : Fin n ↦ eE.symm (0 : E₂)) = 0 from funext fun _ ↦ map_zero eE.symm]
    exact C.zero_mem
  smul_mem' c w hw := by
    change (fun i ↦ eE.symm (c * w i)) ∈ C
    rw [show (fun i ↦ eE.symm (c * w i)) = eE.symm c • fun i ↦ eE.symm (w i) from
      funext fun i ↦ map_mul eE.symm c (w i)]
    exact C.smul_mem (eE.symm c) hw

/-- Membership characterization for `transportCode eE C`. -/
@[simp, grind =]
theorem mem_transportCode_iff {E₁ E₂ : Type*} [Field E₁] [Field E₂] (eE : E₁ ≃+* E₂) {n : ℕ}
    {C : TauCeti.LinearCode E₁ (Fin n)} {w : Fin n → E₂} :
    w ∈ transportCode eE C ↔ (fun i ↦ eE.symm (w i)) ∈ C := by rfl

/-- Transporting along `eE` preserves code dimension. -/
theorem finrank_transportCode {E₁ E₂ : Type*} [Field E₁] [Field E₂] (eE : E₁ ≃+* E₂) {n : ℕ}
    (C : TauCeti.LinearCode E₁ (Fin n)) :
    Module.finrank E₂ (transportCode eE C) = Module.finrank E₁ C := by
  let b := Module.finBasis E₁ C
  let f : Fin (Module.finrank E₁ C) → transportCode eE C :=
    fun r ↦ ⟨fun i ↦ eE ((b r : Fin n → E₁) i), by simp⟩
  have hli : LinearIndependent E₂ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc r
    have hc' : ∑ s, eE.symm (c s) • b s = 0 := by
      apply Subtype.ext; ext i
      have hi := congrArg eE.symm (congrFun (congrArg Subtype.val hc) i)
      simpa [f, Finset.sum_apply, map_sum, map_mul] using hi
    exact eE.symm.injective
      ((Fintype.linearIndependent_iff.mp b.linearIndependent _ hc' r).trans (map_zero _).symm)
  have hspan : ⊤ ≤ Submodule.span E₂ (Set.range f) := by
    rintro ⟨w, hw⟩ -
    let v : C := ⟨fun i ↦ eE.symm (w i), hw⟩
    have heq : (⟨w, hw⟩ : transportCode eE C) = ∑ r, eE (b.repr v r) • f r := by
      apply Subtype.ext; ext i
      have hv := congrArg eE (congrFun (congrArg Subtype.val (b.sum_repr v)) i)
      simp only [v, map_sum, Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, map_mul, eE.apply_symm_apply] at hv
      simpa [f, Finset.sum_apply] using hv.symm
    rw [heq]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)).trans (Fintype.card_fin _)

section FieldTransport

variable {F₁ E₁ F₂ E₂ : Type*} [Field F₁] [Field E₁] [Algebra F₁ E₁]
  [Field F₂] [Field E₂] [Algebra F₂ E₂]

private lemma symm_algebraMap_of_commutes (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (he : ∀ a : F₁, eE (algebraMap F₁ E₁ a) = algebraMap F₂ E₂ (eF a)) (b : F₂) :
    eE.symm (algebraMap F₂ E₂ b) = algebraMap F₁ E₁ (eF.symm b) :=
  eE.injective (by rw [eE.apply_symm_apply, he, eF.apply_symm_apply])

private lemma map_mem_entrySpan_of_commutes (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (he : ∀ a : F₁, eE (algebraMap F₁ E₁ a) = algebraMap F₂ E₂ (eF a)) {n : ℕ}
    (v : Fin n → E₁) {x : E₁} (hx : x ∈ entrySpan F₁ v) :
    eE x ∈ entrySpan F₂ (fun i ↦ eE (v i)) := by
  rw [entrySpan_def] at hx
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩; exact mem_entrySpan_self F₂ (fun j ↦ eE (v j)) i
  · intro x y _ _ hx' hy'; rw [map_add]; exact Submodule.add_mem _ hx' hy'
  · intro a x _ hx'; rw [Algebra.smul_def, map_mul, he, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (eF a) hx'

/-- Compatible field isomorphisms `(eF, eE)` preserve `rankWeight`. -/
theorem rankWeight_comp_ringEquiv (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (he : ∀ a : F₁, eE (algebraMap F₁ E₁ a) = algebraMap F₂ E₂ (eF a)) {n : ℕ}
    (v : Fin n → E₁) : rankWeight F₂ (fun i ↦ eE (v i)) = rankWeight F₁ v := by
  rw [rankWeight_def, rankWeight_def]
  have he' := symm_algebraMap_of_commutes eF eE he
  let b := Module.finBasis F₁ (entrySpan F₁ v)
  let f : Fin (Module.finrank F₁ (entrySpan F₁ v)) → entrySpan F₂ (fun i ↦ eE (v i)) :=
    fun r ↦ ⟨eE (b r : E₁), map_mem_entrySpan_of_commutes eF eE he v (b r).2⟩
  have hli : LinearIndependent F₂ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc r
    have hc' : ∑ s, eF.symm (c s) • b s = 0 := by
      apply Subtype.ext
      simpa [f, Algebra.smul_def, map_sum, map_mul, he'] using
        congrArg (fun u : entrySpan F₂ (fun i ↦ eE (v i)) ↦ eE.symm u.1) hc
    exact eF.symm.injective
      ((Fintype.linearIndependent_iff.mp b.linearIndependent _ hc' r).trans (map_zero _).symm)
  have hspan : ⊤ ≤ Submodule.span F₂ (Set.range f) := by
    rintro ⟨y, hy⟩ -
    have hy' : eE.symm y ∈ entrySpan F₁ v := by
      simpa using map_mem_entrySpan_of_commutes eF.symm eE.symm he' (fun i ↦ eE (v i)) hy
    let x : entrySpan F₁ v := ⟨eE.symm y, hy'⟩
    have heq : (⟨y, hy⟩ : entrySpan F₂ (fun i ↦ eE (v i))) = ∑ r, eF (b.repr x r) • f r := by
      apply Subtype.ext
      have hx := congrArg (fun u : entrySpan F₁ v ↦ eE u.1) (b.sum_repr x)
      simp only [x, Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def, map_sum, map_mul, he,
        eE.apply_symm_apply] at hx
      simpa [f, Algebra.smul_def] using hx.symm
    rw [heq]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)).trans (Fintype.card_fin _)

/-- Compatible field isomorphisms `(eF, eE)` preserve `rankWeightSpectrum` under `transportCode`. -/
theorem rankWeightSpectrum_transportCode (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (he : ∀ a : F₁, eE (algebraMap F₁ E₁ a) = algebraMap F₂ E₂ (eF a)) {n : ℕ}
    (C : TauCeti.LinearCode E₁ (Fin n)) :
    rankWeightSpectrum F₂ (transportCode eE C) = rankWeightSpectrum F₁ C := by
  have he' := symm_algebraMap_of_commutes eF eE he
  ext w; simp only [mem_rankWeightSpectrum_iff, mem_transportCode_iff]; constructor
  · rintro ⟨c₂, hc₂, hne₂, rfl⟩
    exact ⟨fun i ↦ eE.symm (c₂ i), hc₂,
      fun h0 ↦ hne₂ (funext fun i ↦ eE.symm.injective (by simpa using congrFun h0 i)),
      rankWeight_comp_ringEquiv eF.symm eE.symm he' c₂⟩
  · rintro ⟨c₁, hc₁, hne₁, rfl⟩
    exact ⟨fun i ↦ eE (c₁ i), by simpa using hc₁,
      fun h0 ↦ hne₁ (funext fun i ↦ eE.injective (by simpa using congrFun h0 i)),
      rankWeight_comp_ringEquiv eF eE he c₁⟩

/-- Compatible field isomorphisms `(eF, eE)` preserve `IsNondegenerateRankCode`. -/
theorem isNondegenerateRankCode_transportCode_iff (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (he : ∀ a : F₁, eE (algebraMap F₁ E₁ a) = algebraMap F₂ E₂ (eF a)) {n : ℕ}
    (C : TauCeti.LinearCode E₁ (Fin n)) :
    IsNondegenerateRankCode F₂ (transportCode eE C) ↔ IsNondegenerateRankCode F₁ C := by
  have he' := symm_algebraMap_of_commutes eF eE he
  rw [isNondegenerateRankCode_iff_forall_ne_zero_dotProduct,
    isNondegenerateRankCode_iff_forall_ne_zero_dotProduct]
  constructor
  · intro h a₁ ha₁
    obtain ⟨c₂, hc₂, hdot⟩ := h (fun i ↦ eF (a₁ i))
      (fun h0 ↦ ha₁ (funext fun i ↦ eF.injective (by simpa using congrFun h0 i)))
    refine ⟨fun i ↦ eE.symm (c₂ i), hc₂, fun h0 ↦ hdot ?_⟩
    have heq : (fun i ↦ algebraMap F₂ E₂ (eF (a₁ i))) ⬝ᵥ c₂ =
        eE ((fun i ↦ algebraMap F₁ E₁ (a₁ i)) ⬝ᵥ fun i ↦ eE.symm (c₂ i)) := by
      simp [dotProduct, map_sum, map_mul, he]
    rw [heq, h0, map_zero]
  · intro h a₂ ha₂
    obtain ⟨c₁, hc₁, hdot⟩ := h (fun i ↦ eF.symm (a₂ i))
      (fun h0 ↦ ha₂ (funext fun i ↦ eF.symm.injective (by simpa using congrFun h0 i)))
    refine ⟨fun i ↦ eE (c₁ i), by simpa using hc₁, fun h0 ↦ hdot ?_⟩
    have heq : (fun i ↦ algebraMap F₁ E₁ (eF.symm (a₂ i))) ⬝ᵥ c₁ =
        eE.symm ((fun i ↦ algebraMap F₂ E₂ (a₂ i)) ⬝ᵥ fun i ↦ eE (c₁ i)) := by
      simp [dotProduct, map_sum, map_mul, he']
    rw [heq, h0, map_zero]

/-- Compatible field isomorphisms `(eF, eE)` identify `achievableCodeSpectrumSizes`. -/
theorem achievableCodeSpectrumSizes_eq_of_ringEquiv (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (he : ∀ a : F₁, eE (algebraMap F₁ E₁ a) = algebraMap F₂ E₂ (eF a)) (n k : ℕ) :
    achievableCodeSpectrumSizes F₁ E₁ n k = achievableCodeSpectrumSizes F₂ E₂ n k := by
  have he' := symm_algebraMap_of_commutes eF eE he
  ext s; constructor
  · rintro ⟨C₁, hk₁, hnd₁, rfl⟩
    exact ⟨transportCode eE C₁, (finrank_transportCode eE C₁).trans hk₁,
      (isNondegenerateRankCode_transportCode_iff eF eE he C₁).mpr hnd₁,
      by rw [rankWeightSpectrum_transportCode eF eE he]⟩
  · rintro ⟨C₂, hk₂, hnd₂, rfl⟩
    exact ⟨transportCode eE.symm C₂, (finrank_transportCode eE.symm C₂).trans hk₂,
      (isNondegenerateRankCode_transportCode_iff eF.symm eE.symm he' C₂).mpr hnd₂,
      by rw [rankWeightSpectrum_transportCode eF.symm eE.symm he']⟩

/-- Compatible field isomorphisms `(eF, eE)` identify `maxCodeWeightSpectrumSize`. -/
theorem maxCodeWeightSpectrumSize_eq_of_ringEquiv (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (he : ∀ a : F₁, eE (algebraMap F₁ E₁ a) = algebraMap F₂ E₂ (eF a)) (n k : ℕ) :
    maxCodeWeightSpectrumSize F₁ E₁ n k = maxCodeWeightSpectrumSize F₂ E₂ n k := by
  rw [maxCodeWeightSpectrumSize_def, maxCodeWeightSpectrumSize_def,
    achievableCodeSpectrumSizes_eq_of_ringEquiv eF eE he]

end FieldTransport

/-- For every prime power `q` and `1 ≤ m`, there exists a `Type 0` finite field extension `E / F`
with `Nat.card F = q` and `Module.finrank F E = m`. -/
theorem exists_finiteField_extension {q m : ℕ} (hq : IsPrimePow q) (hm : 1 ≤ m) :
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E),
      Nat.card F = q ∧ Module.finrank F E = m := by
  rw [isPrimePow_nat_iff] at hq; obtain ⟨p, r, hp, hr, rfl⟩ := hq
  have _ : Fact p.Prime := ⟨hp⟩
  let E : Type := GaloisField p (r * m)
  let Fsub : IntermediateField (ZMod p) E := IntermediateField.frobeniusPow (ZMod p) E r
  have hdegE : Module.finrank (ZMod p) E = r * m := GaloisField.finrank p (Nat.mul_pos hr hm).ne'
  have hdvd : r ∣ Module.finrank (ZMod p) E := by rw [hdegE]; exact dvd_mul_right r m
  have hcardF : Nat.card ↥Fsub = p ^ r := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]
  have hmul := Module.finrank_mul_finrank (ZMod p) ↥Fsub E
  rw [IntermediateField.finrank_frobeniusPow_of_dvd hdvd, hdegE] at hmul
  exact ⟨↥Fsub, E, inferInstance, inferInstance, inferInstance, inferInstance, hcardF,
    Nat.eq_of_mul_eq_mul_left hr hmul⟩

/-- Any two finite field extensions `(F₁, E₁)` and `(F₂, E₂)` with equal base cardinalities and
equal extension degrees admit compatible ring isomorphisms `(eF, eE)`. -/
theorem exists_compatible_ringEquiv_of_card_eq_of_finrank_eq {F₁ E₁ F₂ E₂ : Type*} [Field F₁]
    [Field E₁] [Algebra F₁ E₁] [Finite E₁] [Field F₂] [Field E₂] [Algebra F₂ E₂] [Finite E₂]
    (hcard : Nat.card F₁ = Nat.card F₂) (hdeg : Module.finrank F₁ E₁ = Module.finrank F₂ E₂) :
    ∃ (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂),
      ∀ a : F₁, eE (algebraMap F₁ E₁ a) = algebraMap F₂ E₂ (eF a) := by
  have _ : Finite F₁ := Finite.of_injective _ (algebraMap F₁ E₁).injective
  have _ : Finite F₂ := Finite.of_injective _ (algebraMap F₂ E₂).injective
  cases nonempty_fintype F₁; cases nonempty_fintype F₂
  cases nonempty_fintype E₁; cases nonempty_fintype E₂
  have hcardF : Fintype.card F₁ = Fintype.card F₂ := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]; exact hcard
  let eF : F₁ ≃+* F₂ := FiniteField.ringEquivOfCardEq hcardF
  let _ : Algebra F₁ E₂ := ((algebraMap F₂ E₂).comp eF.toRingHom).toAlgebra
  have hcardE : Fintype.card E₁ = Fintype.card E₂ := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      Module.natCard_eq_pow_finrank (K := F₁) (V := E₁),
      Module.natCard_eq_pow_finrank (K := F₂) (V := E₂), hcard, hdeg]
  have _ : Polynomial.IsSplittingField F₁ E₂ (X ^ Fintype.card E₁ - X : F₁[X]) :=
    hcardE ▸ FiniteField.isSplittingField_sub E₂ F₁
  let φ : E₁ ≃ₐ[F₁] E₂ :=
    (Polynomial.IsSplittingField.algEquiv E₁ (X ^ Fintype.card E₁ - X : F₁[X])).trans
      (Polynomial.IsSplittingField.algEquiv E₂ (X ^ Fintype.card E₁ - X : F₁[X])).symm
  exact ⟨eF, φ.toRingEquiv, φ.commutes⟩

/-- `achievableRankSpectrumSizes n m k q = achievableCodeSpectrumSizes F E n k` for any finite
field extension `E / F` with `Nat.card F = q` and `Module.finrank F E = m`. -/
theorem achievableRankSpectrumSizes_eq_achievableCodeSpectrumSizes (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Finite E] {n m k q : ℕ} (hq : Nat.card F = q)
    (hm : Module.finrank F E = m) :
    achievableRankSpectrumSizes n m k q = achievableCodeSpectrumSizes F E n k := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  cases nonempty_fintype F
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hpp : IsPrimePow q := by
    rw [← hq, Nat.card_eq_fintype_card]; exact FiniteField.isPrimePow_card F
  obtain ⟨F₀, E₀, _, _, _, _, hq₀, hm₀⟩ :=
    exists_finiteField_extension hpp (hm ▸ Module.finrank_pos)
  obtain ⟨eF₀, eE₀, he₀⟩ :=
    exists_compatible_ringEquiv_of_card_eq_of_finrank_eq (hq.trans hq₀.symm) (hm.trans hm₀.symm)
  ext s; constructor
  · rintro ⟨F', E', _, _, _, _, C', hq', hm', hk', hnd', hs'⟩
    obtain ⟨eF', eE', he'⟩ :=
      exists_compatible_ringEquiv_of_card_eq_of_finrank_eq (hq'.trans hq.symm) (hm'.trans hm.symm)
    rw [← achievableCodeSpectrumSizes_eq_of_ringEquiv eF' eE' he']; exact ⟨C', hk', hnd', hs'⟩
  · intro hs
    rw [achievableCodeSpectrumSizes_eq_of_ringEquiv eF₀ eE₀ he₀] at hs
    obtain ⟨C₀, hk₀, hnd₀, hs₀⟩ := hs
    exact ⟨F₀, E₀, inferInstance, inferInstance, inferInstance, inferInstance, C₀, hq₀, hm₀, hk₀,
      hnd₀, hs₀⟩

/-- Universe-polymorphic agreement between `maxNumRankWeights n m k q` and
`maxCodeWeightSpectrumSize F E n k` for any finite field extension `E / F`. -/
theorem maxNumRankWeights_eq_maxCodeWeightSpectrumSize (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] {n m k q : ℕ} (hq : Nat.card F = q)
    (hm : Module.finrank F E = m) :
    maxNumRankWeights n m k q = maxCodeWeightSpectrumSize F E n k := by
  rw [maxNumRankWeights_def, maxCodeWeightSpectrumSize_def,
    achievableRankSpectrumSizes_eq_achievableCodeSpectrumSizes F E hq hm]

/-- A nondegenerate rank-metric code `C` over `E / F` is $L_{\mathrm{rk}}$-optimal if its
rank-weight spectrum attains `maxCodeWeightSpectrumSize F E n (Module.finrank E C)`. -/
def IsLRkOptimal (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  IsNondegenerateRankCode F C ∧
    (rankWeightSpectrum F C).ncard = maxCodeWeightSpectrumSize F E n (Module.finrank E C)

/-- Unfolding characterization of `IsLRkOptimal`. -/
@[simp, grind =]
theorem isLRkOptimal_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) :
    IsLRkOptimal F C ↔
      IsNondegenerateRankCode F C ∧
        (rankWeightSpectrum F C).ncard = maxCodeWeightSpectrumSize F E n (Module.finrank E C) := by
  rfl

/-- Over a finite field `E`, `IsLRkOptimal F C` is equivalent to attaining
`maxNumRankWeights n (Module.finrank F E) (Module.finrank E C) (Nat.card F)`. -/
theorem isLRkOptimal_iff_maxNumRankWeights (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) :
    IsLRkOptimal F C ↔
      IsNondegenerateRankCode F C ∧
        (rankWeightSpectrum F C).ncard =
          maxNumRankWeights n (Module.finrank F E) (Module.finrank E C) (Nat.card F) := by
  rw [isLRkOptimal_def, maxNumRankWeights_eq_maxCodeWeightSpectrumSize F E rfl rfl]

/-- Rank-metric code equivalence preserves `IsLRkOptimal`. -/
theorem AreEquivalentRankCodes.isLRkOptimal_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)} (h : AreEquivalentRankCodes F C C') :
    IsLRkOptimal F C ↔ IsLRkOptimal F C' := by
  rw [isLRkOptimal_def, isLRkOptimal_def, h.isNondegenerateRankCode_iff, h.rankWeightSpectrum_eq,
    h.finrank_eq]

/-- Every nondegenerate FWS rank-metric code is $L_{\mathrm{rk}}$-optimal. -/
theorem IsFWSRankCode.isLRkOptimal {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hnd : IsNondegenerateRankCode F C) (hfws : IsFWSRankCode F C) : IsLRkOptimal F C :=
  ⟨hnd, le_antisymm (ncard_rankWeightSpectrum_le_maxCodeWeightSpectrumSize F rfl hnd)
    ((isFWSRankCode_iff_ncard_eq F C).mp hfws ▸ maxCodeWeightSpectrumSize_le_min F E n _)⟩

/-- Boundary evaluation at `k = 1`: when `1 ≤ n ≤ [E : F]`,
`maxCodeWeightSpectrumSize F E n 1 = 1`. -/
theorem maxCodeWeightSpectrumSize_one_right (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ Module.finrank F E) :
    maxCodeWeightSpectrumSize F E n 1 = 1 := by
  let b := Module.finBasis F E
  let v : Fin n → E := fun j ↦ b (Fin.castLE hnm j)
  let G : Matrix (Fin 1) (Fin n) E := Matrix.of fun _ ↦ v
  have hv0 : v ≠ 0 := fun h0 ↦ b.ne_zero (Fin.castLE hnm ⟨0, by omega⟩) (congrFun h0 ⟨0, by omega⟩)
  have hli_row : LinearIndependent E G.row := by
    rw [Fintype.linearIndependent_iff]; intro a ha i; fin_cases i
    have h1 : a 0 • v = 0 := funext fun j ↦ by simpa [G, row, Fin.sum_univ_one] using congrFun ha j
    exact (smul_eq_zero.mp h1).resolve_right hv0
  have hfin : Module.finrank E G.generatedBy = 1 := by
    have h := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli_row
    rw [← h, Fintype.card_fin]
  have hli_col : LinearIndependent F G.col := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha0 : ∑ j : Fin n, a j • v j = 0 := by
      simpa [G, col, Finset.sum_apply] using congrFun ha 0
    exact Fintype.linearIndependent_iff.mp (b.linearIndependent.comp _ (Fin.castLE_injective hnm))
      a ha0
  have hnd : IsNondegenerateRankCode F G.generatedBy :=
    (isNondegenerateRankCode_iff_linearIndependent_col_of_isGeneratorMatrix F hfin
      (Matrix.isGeneratorMatrix_generatedBy G)).mpr hli_col
  have hvec_eq : ∀ a : Fin 1 → E, a ᵥ* G = a 0 • v := fun a ↦
    funext fun j ↦ by simp [vecMul, dotProduct, G]
  have hspec : rankWeightSpectrum F G.generatedBy = {rankWeight F v} := by
    ext w
    simp only [mem_rankWeightSpectrum_iff, Matrix.mem_generatedBy_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨v, ⟨fun _ ↦ 1, by simp [hvec_eq]⟩, hv0, rfl⟩⟩
    rintro ⟨_, ⟨a, rfl⟩, hne, rfl⟩
    have ha0 : a 0 ≠ 0 := fun h0 ↦ hne (by simp [hvec_eq, h0])
    rw [hvec_eq, rankWeight_smul_of_ne_zero F ha0]
  have hmem : 1 ∈ achievableCodeSpectrumSizes F E n 1 :=
    ⟨G.generatedBy, hfin, hnd, by rw [hspec, Set.ncard_singleton]⟩
  refine le_antisymm (csSup_le ⟨1, hmem⟩ ?_)
    (le_csSup (bddAbove_achievableCodeSpectrumSizes F E n 1) hmem)
  rintro s ⟨C, hk, -, rfl⟩
  let bc := Module.finBasis E C
  let i0 : Fin (Module.finrank E C) := ⟨0, by omega⟩
  have hsub : rankWeightSpectrum F C ⊆ {rankWeight F (bc i0 : Fin n → E)} := by
    rintro w ⟨c, hc, hne, rfl⟩
    have hsingle : c = bc.repr ⟨c, hc⟩ i0 • (bc i0 : Fin n → E) := by
      have hrep := bc.sum_repr ⟨c, hc⟩
      have h0_idx : ∀ i : Fin (Module.finrank E C), i ≠ i0 →
          bc.repr ⟨c, hc⟩ i • bc i = 0 := fun i hi ↦
        False.elim (by have := i.2; dsimp [i0] at hi; omega)
      rw [Fintype.sum_eq_single i0 h0_idx] at hrep
      exact (congrArg Subtype.val hrep).symm
    have hne_c : bc.repr ⟨c, hc⟩ i0 ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hsingle; exact hne hsingle
    rw [Set.mem_singleton_iff, hsingle, rankWeight_smul_of_ne_zero F hne_c]
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

/-- Boundary evaluation at `k = 1`: when `IsPrimePow q` and `1 ≤ n ≤ m`,
$L_{\mathrm{rk}}(n, m, 1, q) = 1$. -/
theorem maxNumRankWeights_one_right {n m q : ℕ} (hq : IsPrimePow q) (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    maxNumRankWeights n m 1 q = 1 := by
  obtain ⟨F, E, _, _, _, _, hcard, hdeg⟩ := exists_finiteField_extension hq (hn1.trans hnm)
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [maxNumRankWeights_eq_maxCodeWeightSpectrumSize F E hcard hdeg]
  exact maxCodeWeightSpectrumSize_one_right F E hn1 (hdeg.symm ▸ hnm)

/-- Boundary evaluation at `n = k`: `maxCodeWeightSpectrumSize F E k k = min k [E : F]`. -/
theorem maxCodeWeightSpectrumSize_self (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (k : ℕ) :
    maxCodeWeightSpectrumSize F E k k = min k (Module.finrank F E) := by
  have hgen : (⊤ : TauCeti.LinearCode E (Fin k)).IsGeneratorMatrix (1 : Matrix (Fin k) (Fin k) E) :=
    by rw [TauCeti.LinearCode.isGeneratorMatrix_def]; ext; simp [Matrix.mem_generatedBy_iff]
  have hfin : Module.finrank E (⊤ : TauCeti.LinearCode E (Fin k)) = k := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hli_col : LinearIndependent F (1 : Matrix (Fin k) (Fin k) E).col := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have hi : ∑ c : Fin k, a c • (1 : Matrix (Fin k) (Fin k) E) i c = 0 := by
      simpa [Finset.sum_apply, col_apply] using congrFun ha i
    rw [Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc.symm]) (by simp)] at hi
    simpa [one_apply] using hi
  have hnd : IsNondegenerateRankCode F (⊤ : TauCeti.LinearCode E (Fin k)) :=
    (isNondegenerateRankCode_iff_linearIndependent_col_of_isGeneratorMatrix F hfin hgen).mpr hli_col
  have hfws : IsFWSRankCode F (⊤ : TauCeti.LinearCode E (Fin k)) := by
    rw [isFWSRankCode_def]
    refine Set.Subset.antisymm (rankWeightSpectrum_subset_Icc F ⊤) ?_
    rintro w ⟨hw1, hwm⟩
    have hw_deg : w ≤ Module.finrank F E := le_trans hwm (min_le_left _ _)
    have hw_k : w ≤ k := le_trans hwm (min_le_right _ _)
    let b := Module.finBasis F E
    let v : Fin k → E := fun j ↦ if hj : (j : ℕ) < w then b ⟨j, lt_of_lt_of_le hj hw_deg⟩ else 0
    have hw0 : (0 : ℕ) < w := by omega
    have hv0 : v ≠ 0 := fun h0 ↦ b.ne_zero ⟨0, by omega⟩
      (by simpa [v, hw0] using congrFun h0 ⟨0, by omega⟩)
    let u : Fin w → E := fun i ↦ b (Fin.castLE hw_deg i)
    have hspan : entrySpan F v = Submodule.span F (Set.range u) := by
      refine le_antisymm ?_ ?_ <;> rw [entrySpan_def]
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; dsimp only [v]; split_ifs with hj
        · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
        · exact Submodule.zero_mem _
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        have hi : v (Fin.castLE hw_k i) = u i := by
          dsimp only [v, u]; split_ifs with h
          · rfl
          · exact (h i.2).elim
        exact hi ▸ mem_entrySpan_self F v (Fin.castLE hw_k i)
    have hli_u : LinearIndependent F u := b.linearIndependent.comp _ (Fin.castLE_injective hw_deg)
    exact ⟨v, Submodule.mem_top, hv0, by
      rw [rankWeight_def, hspan, finrank_span_eq_card hli_u, Fintype.card_fin]⟩
  refine le_antisymm (min_comm (Module.finrank F E) k ▸ maxCodeWeightSpectrumSize_le_min F E k k) ?_
  refine le_csSup (bddAbove_achievableCodeSpectrumSizes F E k k) ⟨⊤, hfin, hnd, ?_⟩
  rw [(isFWSRankCode_iff_ncard_eq F ⊤).mp hfws, min_comm]

/-- Boundary evaluation at `n = k`: when `IsPrimePow q` and `1 ≤ m`,
$L_{\mathrm{rk}}(k, m, k, q) = \min(k, m)$. -/
theorem maxNumRankWeights_self {k m q : ℕ} (hq : IsPrimePow q) (hm : 1 ≤ m) :
    maxNumRankWeights k m k q = min k m := by
  obtain ⟨F, E, _, _, _, _, hcard, hdeg⟩ := exists_finiteField_extension hq hm
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [maxNumRankWeights_eq_maxCodeWeightSpectrumSize F E hcard hdeg, maxCodeWeightSpectrumSize_self,
    hdeg]

end Papers.arxiv_2512_13162
