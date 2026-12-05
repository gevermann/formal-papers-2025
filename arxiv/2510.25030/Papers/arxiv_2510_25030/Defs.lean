module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Prod

/-! # Core Definitions for Bounded Ratios of Lorentzian Matrices

This module defines the fundamental mathematical objects studied in
*Bounded ratios for Lorentzian matrices* (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`):

- Lorentzian matrices `IsLorentzian` (`𝕃_n`), positive Lorentzian matrices
  `IsPosLorentzian` (`𝕃_n^+`), normalized positive Lorentzian matrices (`\underline{𝕃}_n^+`),
  and rank-2 positive Lorentzian matrices (`𝕃_n^+(2)`);
- Cones of bounded ratios `boundedRatios` (`\mathrm{BR}(X)`) and reduced bounded ratios
  `reducedBoundedRatios` (`\underline{\mathrm{BR}}(X)`), together with optimal bounding
  constants `optimalConst` (`f_X(α)`) and `optimalReducedConst` (`\underline{f}_X(α)`);
- Alexandrov--Fenchel, triangular, and pentagonal ratio vectors;
- Cut vectors `cutVec` (`δ(S)`), the cut cone `cutCone` (`\mathrm{Cut}_n`), and its dual cone;
- Triangular hyperfield matrix sets `Δ_n(𝕋_0)` and `Δ_n(𝕋_p)`;
- The open conjectures on optimal bounding constants (`NormalizedBoundedRatioAtMostTwoConjecture`)
  and subtraction-free expressions for rank-2 Lorentzian matrices
  (`RankTwoSubtractionFreeConjecture`).

## Main declarations

- `IsLorentzian`, `lorentzianSet`, `IsPosLorentzian`, `posLorentzianSet`, `normPosLorentzianSet`,
  `rankTwoPosLorentzianSet`, `normRankTwoPosLorentzianSet`
- `ratioMonomial`, `reducedMonomial`, `boundedRatios`, `boundedRatiosCone`, `optimalConst`,
  `reducedBoundedRatios`, `reducedBoundedRatiosCone`, `optimalReducedConst`
- `IsIntegralRatio`, `IsPrimitiveRatio`, `IsNormalizedReducedRatio`
- `basisVec`, `afRatio`, `triangularRatio`, `pentagonalRatio`
- `cutVec`, `cutCone`, `dualCutCone`
- `IsTriangularZeroMatrix`, `IsTriangularMatrix`, `posTriangularSet`, `normPosTriangularSet`
- `NormalizedBoundedRatioAtMostTwoConjecture`, `RankTwoSubtractionFreeConjecture`

## Source correspondence

- Section 1 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`): Definitions of `𝕃_n`, `𝕃_n^+`,
  `\mathrm{BR}(X)`, `f_X(α)`, integral and primitive bounded ratios, triangular ratios
  `α^{ij|k}`, pentagonal ratios `α^{ijk|lm}`, cut vectors `δ(S)`, `\mathrm{Cut}_n`, scaling
  action, `\underline{\mathrm{BR}}(X)`, `Δ_n(𝕋_0)`, `Δ_n(𝕋_p)`, normalized
  reduced bounded ratios, and Conjecture 1.10.
- Section 5 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`): Rank-2
  Lorentzian locus `𝕃_n^+(2)` and Conjecture 5.5.
-/

@[expose] public section

namespace Papers.arxiv_2510_25030

open Matrix Finset

/-! ### Upper-Triangular Coordinate Types -/

/-- Upper-triangular coordinate pairs `(i, j)` with `i ≤ j` in `Fin n × Fin n`, indexing
`ℝ^{\binom{n+1}{2}}`. -/
abbrev UpperIndex (n : ℕ) : Type := { e : Fin n × Fin n // e.1 ≤ e.2 }

/-- Strictly upper-triangular coordinate pairs `(i, j)` with `i < j` in `Fin n × Fin n`, indexing
`ℝ^{\binom{n}{2}}`. -/
abbrev StrictUpperIndex (n : ℕ) : Type := { e : Fin n × Fin n // e.1 < e.2 }

/-- Canonical upper-triangular index associated to an unordered pair `(i, j)`. -/
def UpperIndex.ofPair {n : ℕ} (i j : Fin n) : UpperIndex n :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

@[simp]
lemma UpperIndex.ofPair_of_le {n : ℕ} {i j : Fin n} (h : i ≤ j) :
    UpperIndex.ofPair i j = ⟨(i, j), h⟩ := by
  simp [UpperIndex.ofPair, h]

@[simp]
lemma UpperIndex.ofPair_of_gt {n : ℕ} {i j : Fin n} (h : j < i) :
    UpperIndex.ofPair i j = ⟨(j, i), le_of_lt h⟩ := by
  simp [UpperIndex.ofPair, not_le_of_gt h]

lemma UpperIndex.ofPair_symm {n : ℕ} (i j : Fin n) :
    UpperIndex.ofPair i j = UpperIndex.ofPair j i := by
  by_cases h : i ≤ j
  · rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · simp [hlt, le_of_lt hlt]
  · have hgt : j < i := lt_of_not_ge h
    simp [hgt, le_of_lt hgt]

lemma UpperIndex.ofPair_def {n : ℕ} (i j : Fin n) :
    UpperIndex.ofPair i j = if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩ :=
  rfl

lemma UpperIndex.ofPair_self {n : ℕ} (i : Fin n) :
    UpperIndex.ofPair i i = ⟨(i, i), le_rfl⟩ :=
  UpperIndex.ofPair_of_le le_rfl

/-- Canonical strictly upper-triangular index associated to two distinct indices `i ≠ j`. -/
def StrictUpperIndex.ofPair {n : ℕ} {i j : Fin n} (hij : i ≠ j) : StrictUpperIndex n :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) hij.symm⟩

@[simp]
lemma StrictUpperIndex.ofPair_of_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    StrictUpperIndex.ofPair (ne_of_lt h) = ⟨(i, j), h⟩ := by
  simp [StrictUpperIndex.ofPair, h]

@[simp]
lemma StrictUpperIndex.ofPair_of_gt {n : ℕ} {i j : Fin n} (h : j < i) :
    StrictUpperIndex.ofPair (ne_of_gt h) = ⟨(j, i), h⟩ := by
  simp [StrictUpperIndex.ofPair, not_lt_of_gt h]

/-- The projection `π : ℝ^{\binom{n+1}{2}} → ℝ^{\binom{n}{2}}` omitting diagonal coordinates. -/
def offDiagProj {n : ℕ} (α : UpperIndex n → ℝ) (e : StrictUpperIndex n) : ℝ :=
  α ⟨e.1, le_of_lt e.2⟩

@[simp]
lemma offDiagProj_apply {n : ℕ} (α : UpperIndex n → ℝ) (e : StrictUpperIndex n) :
    offDiagProj α e = α ⟨e.1, le_of_lt e.2⟩ :=
  rfl

/-! ### Lorentzian Matrices -/

/-- A real `n × n` matrix is *Lorentzian* if it is symmetric, has nonnegative entries, and has
at most one positive eigenvalue. -/
def IsLorentzian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (hM : M.IsHermitian),
    (∀ i j, 0 ≤ M i j) ∧ (Finset.univ.filter fun i ↦ 0 < hM.eigenvalues i).card ≤ 1

lemma isLorentzian_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsLorentzian M ↔
      ∃ (hM : M.IsHermitian),
        (∀ i j, 0 ≤ M i j) ∧ (Finset.univ.filter fun i ↦ 0 < hM.eigenvalues i).card ≤ 1 :=
  Iff.rfl

lemma IsLorentzian.isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : IsLorentzian M) :
    M.IsHermitian :=
  h.1

lemma IsLorentzian.isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : IsLorentzian M) :
    M.IsSymm := by
  simpa [Matrix.IsSymm] using h.1.eq

lemma IsLorentzian.nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : IsLorentzian M)
    (i j : Fin n) : 0 ≤ M i j :=
  h.2.1 i j

lemma IsLorentzian.card_pos_eigenvalues_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLorentzian M) :
    (Finset.univ.filter fun i ↦ 0 < h.isHermitian.eigenvalues i).card ≤ 1 :=
  h.2.2

/-- The set `𝕃_n` of `n × n` Lorentzian matrices. -/
def lorentzianSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M | IsLorentzian M }

@[simp]
lemma mem_lorentzianSet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ lorentzianSet n ↔ IsLorentzian M :=
  Iff.rfl

/-- A real `n × n` matrix is *positive Lorentzian* if it is Lorentzian and all entries are
strictly positive. -/
def IsPosLorentzian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLorentzian M ∧ ∀ i j, 0 < M i j

lemma isPosLorentzian_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsPosLorentzian M ↔ IsLorentzian M ∧ ∀ i j, 0 < M i j :=
  Iff.rfl

/-- The set `𝕃_n^+` of `n × n` Lorentzian matrices with strictly positive entries. -/
def posLorentzianSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M | IsPosLorentzian M }

@[simp]
lemma mem_posLorentzianSet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ posLorentzianSet n ↔ IsPosLorentzian M :=
  Iff.rfl

lemma posLorentzianSet_pos (n : ℕ) : ∀ p ∈ posLorentzianSet n, ∀ i j, 0 < p i j :=
  fun _ hp ↦ hp.2

/-- The set `\underline{𝕃}_n^+` of normalized positive Lorentzian matrices (all diagonal
entries equal to `1`). -/
def normPosLorentzianSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M ∈ posLorentzianSet n | ∀ i, M i i = 1 }

@[simp]
lemma mem_normPosLorentzianSet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ normPosLorentzianSet n ↔ IsPosLorentzian M ∧ ∀ i, M i i = 1 :=
  Iff.rfl

/-- The set `𝕃_n^+(2)` of positive Lorentzian matrices of rank at most `2`. -/
def rankTwoPosLorentzianSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M ∈ posLorentzianSet n | M.rank ≤ 2 }

@[simp]
lemma mem_rankTwoPosLorentzianSet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ rankTwoPosLorentzianSet n ↔ IsPosLorentzian M ∧ M.rank ≤ 2 :=
  Iff.rfl

/-- The set `\underline{𝕃}_n^+(2)` of normalized positive Lorentzian matrices of rank at
most `2`. -/
def normRankTwoPosLorentzianSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M ∈ rankTwoPosLorentzianSet n | ∀ i, M i i = 1 }

@[simp]
lemma mem_normRankTwoPosLorentzianSet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ normRankTwoPosLorentzianSet n ↔ (IsPosLorentzian M ∧ M.rank ≤ 2) ∧ ∀ i, M i i = 1 :=
  Iff.rfl

/-- The set `\mathrm{Sym}_n(ℝ_{>0})` of `n × n` symmetric matrices with positive entries. -/
def posSymSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M | M.IsSymm ∧ ∀ i j, 0 < M i j }

/-- The set `\mathrm{Sym}_n(ℝ_{≥ 0})` of `n × n` symmetric matrices with nonnegative entries. -/
def nonnegSymSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M | M.IsSymm ∧ ∀ i j, 0 ≤ M i j }

lemma IsPosLorentzian.mem_posSymSet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPosLorentzian M) : M ∈ posSymSet n :=
  ⟨h.1.isSymm, h.2⟩

lemma IsLorentzian.mem_nonnegSymSet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : IsLorentzian M) : M ∈ nonnegSymSet n :=
  ⟨h.isSymm, h.nonneg⟩

/-! ### Ratio Monomials, Bounded Ratios, and Optimal Bounding Constants -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The monomial `∏_{1 ≤ i ≤ j ≤ n} p_{ij}^{α_{ij}}` associated to an exponent vector `α`. -/
noncomputable def ratioMonomial {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ)
    (α : UpperIndex n → ℝ) : ℝ :=
  ∏ e : UpperIndex n, (p e.1.1 e.1.2) ^ (α e)

lemma ratioMonomial_def {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (α : UpperIndex n → ℝ) :
    ratioMonomial p α = ∏ e : UpperIndex n, (p e.1.1 e.1.2) ^ (α e) :=
  rfl

/-- The reduced monomial `∏_{1 ≤ i < j ≤ n} p_{ij}^{α_{ij}}` on off-diagonal entries. -/
noncomputable def reducedMonomial {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ)
    (α : StrictUpperIndex n → ℝ) : ℝ :=
  ∏ e : StrictUpperIndex n, (p e.1.1 e.1.2) ^ (α e)

lemma reducedMonomial_def {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (α : StrictUpperIndex n → ℝ) :
    reducedMonomial p α = ∏ e : StrictUpperIndex n, (p e.1.1 e.1.2) ^ (α e) :=
  rfl

lemma ratioMonomial_pos {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (α : UpperIndex n → ℝ) :
    0 < ratioMonomial p α :=
  Finset.prod_pos fun e _ ↦ Real.rpow_pos_of_pos (hp e.1.1 e.1.2) _

lemma reducedMonomial_pos {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (α : StrictUpperIndex n → ℝ) :
    0 < reducedMonomial p α :=
  Finset.prod_pos fun e _ ↦ Real.rpow_pos_of_pos (hp e.1.1 e.1.2) _

@[simp]
lemma ratioMonomial_zero {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) :
    ratioMonomial p 0 = 1 := by
  simp [ratioMonomial]

@[simp]
lemma reducedMonomial_zero {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) :
    reducedMonomial p 0 = 1 := by
  simp [reducedMonomial]

lemma ratioMonomial_add {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (α β : UpperIndex n → ℝ) :
    ratioMonomial p (α + β) = ratioMonomial p α * ratioMonomial p β := by
  simp only [ratioMonomial, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact Real.rpow_add (hp e.1.1 e.1.2) (α e) (β e)

lemma reducedMonomial_add {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (α β : StrictUpperIndex n → ℝ) :
    reducedMonomial p (α + β) = reducedMonomial p α * reducedMonomial p β := by
  simp only [reducedMonomial, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact Real.rpow_add (hp e.1.1 e.1.2) (α e) (β e)

lemma ratioMonomial_smul {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (r : ℝ) (α : UpperIndex n → ℝ) :
    ratioMonomial p (r • α) = (ratioMonomial p α) ^ r := by
  simp only [ratioMonomial, Pi.smul_apply, smul_eq_mul]
  rw [finset_prod_rpow _ _ (fun e _ ↦ le_of_lt (Real.rpow_pos_of_pos (hp e.1.1 e.1.2) _))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [mul_comm, Real.rpow_mul (le_of_lt (hp e.1.1 e.1.2))]

lemma reducedMonomial_smul {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (r : ℝ) (α : StrictUpperIndex n → ℝ) :
    reducedMonomial p (r • α) = (reducedMonomial p α) ^ r := by
  simp only [reducedMonomial, Pi.smul_apply, smul_eq_mul]
  rw [finset_prod_rpow _ _ (fun e _ ↦ le_of_lt (Real.rpow_pos_of_pos (hp e.1.1 e.1.2) _))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [mul_comm, Real.rpow_mul (le_of_lt (hp e.1.1 e.1.2))]

/-- The set `BR(X)` of bounded ratios on `X ⊆ Sym_n(ℝ_{>0})`. -/
def boundedRatios {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ)) :
    Set (UpperIndex n → ℝ) :=
  { α | ∃ c : ℝ, 0 < c ∧ ∀ p ∈ X, ratioMonomial p α ≤ c }

/-- `BR(X)` as a pointed convex cone in `ℝ^{\binom{n+1}{2}}` when `X` has positive entries. -/
def boundedRatiosCone {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ))
    (hX : ∀ p ∈ X, ∀ i j, 0 < p i j) :
    PointedCone ℝ (UpperIndex n → ℝ) where
  carrier := boundedRatios X
  zero_mem' := ⟨1, zero_lt_one, fun p _ ↦ by simp⟩
  smul_mem' c α hα := by
    obtain ⟨C, hC, hbound⟩ := hα
    refine ⟨C ^ (c : ℝ), Real.rpow_pos_of_pos hC (c : ℝ), fun p hp ↦ ?_⟩
    change ratioMonomial p ((c : ℝ) • α) ≤ C ^ (c : ℝ)
    rw [ratioMonomial_smul (hX p hp)]
    exact Real.rpow_le_rpow (le_of_lt (ratioMonomial_pos (hX p hp) α)) (hbound p hp) c.2
  add_mem' {α β} hα hβ := by
    obtain ⟨C₁, hC₁, hb₁⟩ := hα
    obtain ⟨C₂, hC₂, hb₂⟩ := hβ
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun p hp ↦ ?_⟩
    rw [ratioMonomial_add (hX p hp)]
    exact mul_le_mul (hb₁ p hp) (hb₂ p hp)
      (le_of_lt (ratioMonomial_pos (hX p hp) β)) (le_of_lt hC₁)

/-- The optimal bounding constant `f_X(α)` of a bounded ratio `α` on `X`. -/
noncomputable def optimalConst {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ))
    (α : UpperIndex n → ℝ) : ℝ :=
  sInf { c : ℝ | 0 < c ∧ ∀ p ∈ X, ratioMonomial p α ≤ c }

lemma optimalConst_def {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ))
    (α : UpperIndex n → ℝ) :
    optimalConst X α = sInf { c : ℝ | 0 < c ∧ ∀ p ∈ X, ratioMonomial p α ≤ c } :=
  rfl

/-- The set `\underline{BR}(X)` of reduced bounded ratios on normalized matrices in `X`. -/
def reducedBoundedRatios {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ)) :
    Set (StrictUpperIndex n → ℝ) :=
  { α | ∃ c : ℝ, 0 < c ∧ ∀ p ∈ X, (∀ i, p i i = 1) → reducedMonomial p α ≤ c }

/-- `\underline{BR}(X)` as a pointed convex cone in `ℝ^{\binom{n}{2}}` when `X` has positive
entries. -/
def reducedBoundedRatiosCone {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ))
    (hX : ∀ p ∈ X, ∀ i j, 0 < p i j) :
    PointedCone ℝ (StrictUpperIndex n → ℝ) where
  carrier := reducedBoundedRatios X
  zero_mem' := ⟨1, zero_lt_one, fun p _ _ ↦ by simp⟩
  smul_mem' c α hα := by
    obtain ⟨C, hC, hbound⟩ := hα
    refine ⟨C ^ (c : ℝ), Real.rpow_pos_of_pos hC (c : ℝ), fun p hp hdiag ↦ ?_⟩
    change reducedMonomial p ((c : ℝ) • α) ≤ C ^ (c : ℝ)
    rw [reducedMonomial_smul (hX p hp)]
    exact Real.rpow_le_rpow (le_of_lt (reducedMonomial_pos (hX p hp) α))
      (hbound p hp hdiag) c.2
  add_mem' {α β} hα hβ := by
    obtain ⟨C₁, hC₁, hb₁⟩ := hα
    obtain ⟨C₂, hC₂, hb₂⟩ := hβ
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun p hp hdiag ↦ ?_⟩
    rw [reducedMonomial_add (hX p hp)]
    exact mul_le_mul (hb₁ p hp hdiag) (hb₂ p hp hdiag)
      (le_of_lt (reducedMonomial_pos (hX p hp) β)) (le_of_lt hC₁)

/-- The optimal reduced bounding constant `\underline{f}_X(α)` on normalized matrices in `X`. -/
noncomputable def optimalReducedConst {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ))
    (α : StrictUpperIndex n → ℝ) : ℝ :=
  sInf { c : ℝ | 0 < c ∧ ∀ p ∈ X, (∀ i, p i i = 1) → reducedMonomial p α ≤ c }

lemma optimalReducedConst_def {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ))
    (α : StrictUpperIndex n → ℝ) :
    optimalReducedConst X α =
      sInf { c : ℝ | 0 < c ∧ ∀ p ∈ X, (∀ i, p i i = 1) → reducedMonomial p α ≤ c } :=
  rfl

/-- A bounded ratio `α` is *integral* if all entries `α_{ij}` are integers. -/
def IsIntegralRatio {n : ℕ} (α : UpperIndex n → ℝ) : Prop :=
  ∀ e : UpperIndex n, ∃ k : ℤ, α e = k

lemma isIntegralRatio_iff {n : ℕ} {α : UpperIndex n → ℝ} :
    IsIntegralRatio α ↔ ∀ e : UpperIndex n, ∃ k : ℤ, α e = k :=
  Iff.rfl

/-- An integral bounded ratio `α` on `X` is *primitive* if it is the primitive integral generator
of an extremal ray of `BR(X)`: `α ∈ BR(X)` is nonzero and integral, generates an extremal ray of
`BR(X)` (`α = β + γ` with `β, γ ∈ BR(X)` implies `β = c • α` for some `c ≥ 0`), and is primitive
along its ray (`α = k • β` with integer `k ≥ 1` and integral `β` implies `k = 1`). -/
def IsPrimitiveRatio {n : ℕ} (X : Set (Matrix (Fin n) (Fin n) ℝ))
    (α : UpperIndex n → ℝ) : Prop :=
  α ∈ boundedRatios X ∧ IsIntegralRatio α ∧ α ≠ 0 ∧
    (∀ β γ : UpperIndex n → ℝ,
      β ∈ boundedRatios X → γ ∈ boundedRatios X → α = β + γ →
      ∃ c : ℝ, 0 ≤ c ∧ β = c • α) ∧
    (∀ (k : ℕ) (β : UpperIndex n → ℝ),
      1 ≤ k → IsIntegralRatio β → α = (k : ℝ) • β → k = 1)

lemma isPrimitiveRatio_iff {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {α : UpperIndex n → ℝ} :
    IsPrimitiveRatio X α ↔
      α ∈ boundedRatios X ∧ IsIntegralRatio α ∧ α ≠ 0 ∧
        (∀ β γ : UpperIndex n → ℝ,
          β ∈ boundedRatios X → γ ∈ boundedRatios X → α = β + γ →
          ∃ c : ℝ, 0 ≤ c ∧ β = c • α) ∧
        (∀ (k : ℕ) (β : UpperIndex n → ℝ),
          1 ≤ k → IsIntegralRatio β → α = (k : ℝ) • β → k = 1) :=
  Iff.rfl

/-- A reduced bounded ratio on `𝕃_n^+` is *normalized* if the sum of its coordinates is `-1`. -/
def IsNormalizedReducedRatio {n : ℕ} (α : StrictUpperIndex n → ℝ) : Prop :=
  α ∈ reducedBoundedRatios (posLorentzianSet n) ∧ ∑ e : StrictUpperIndex n, α e = -1

lemma isNormalizedReducedRatio_iff {n : ℕ} {α : StrictUpperIndex n → ℝ} :
    IsNormalizedReducedRatio α ↔
      α ∈ reducedBoundedRatios (posLorentzianSet n) ∧ ∑ e : StrictUpperIndex n, α e = -1 :=
  Iff.rfl

/-! ### Standard Basis Vectors, Alexandrov--Fenchel, Triangular, and Pentagonal Ratios -/

/-- Standard basis vector `e_{ij}` in `ℝ^{\binom{n+1}{2}}` (symmetric in `i, j`). -/
def basisVec {n : ℕ} (i j : Fin n) : UpperIndex n → ℝ :=
  fun e ↦ if e = UpperIndex.ofPair i j then 1 else 0

lemma basisVec_def {n : ℕ} (i j : Fin n) :
    basisVec i j = fun e ↦ if e = UpperIndex.ofPair i j then 1 else 0 :=
  rfl

@[simp]
lemma basisVec_apply {n : ℕ} (i j : Fin n) (e : UpperIndex n) :
    basisVec i j e = if e = UpperIndex.ofPair i j then 1 else 0 :=
  rfl

lemma basisVec_symm {n : ℕ} (i j : Fin n) :
    basisVec i j = basisVec j i := by
  ext e
  simp [basisVec, UpperIndex.ofPair_symm]

/-- The Alexandrov--Fenchel type bounded ratio `α^{ij} = e_{ii} + e_{jj} - 2 e_{ij}`. -/
def afRatio {n : ℕ} (i j : Fin n) : UpperIndex n → ℝ :=
  basisVec i i + basisVec j j - 2 • basisVec i j

lemma afRatio_def {n : ℕ} (i j : Fin n) :
    afRatio i j = basisVec i i + basisVec j j - 2 • basisVec i j :=
  rfl

/-- The triangular ratio `α^{ij|k} = e_{ij} + e_{kk} - e_{ik} - e_{jk}`. -/
def triangularRatio {n : ℕ} (i j k : Fin n) : UpperIndex n → ℝ :=
  basisVec i j + basisVec k k - basisVec i k - basisVec j k

lemma triangularRatio_def {n : ℕ} (i j k : Fin n) :
    triangularRatio i j k = basisVec i j + basisVec k k - basisVec i k - basisVec j k :=
  rfl

/-- The pentagonal ratio `α^{ijk|lm}` on `ℝ^{\binom{n+1}{2}}`. -/
def pentagonalRatio {n : ℕ} (i j k l m : Fin n) : UpperIndex n → ℝ :=
  basisVec i j + basisVec i k + basisVec j k + basisVec l l + basisVec l m + basisVec m m -
    basisVec i l - basisVec j l - basisVec k l - basisVec i m - basisVec j m - basisVec k m

lemma pentagonalRatio_def {n : ℕ} (i j k l m : Fin n) :
    pentagonalRatio i j k l m =
      basisVec i j + basisVec i k + basisVec j k + basisVec l l + basisVec l m + basisVec m m -
        basisVec i l - basisVec j l - basisVec k l - basisVec i m - basisVec j m - basisVec k m :=
  rfl

lemma triangularRatio_self_left {n : ℕ} (i j : Fin n) :
    triangularRatio i i j = afRatio i j := by
  ext e
  simp only [triangularRatio, afRatio, Pi.add_apply, Pi.sub_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  ring

lemma triangularRatio_self_right {n : ℕ} (i k : Fin n) :
    triangularRatio i k k = 0 := by
  ext e
  simp only [triangularRatio, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  ring

lemma pentagonalRatio_deg {n : ℕ} (i j k : Fin n) :
    pentagonalRatio i j k k k = triangularRatio i j k := by
  ext e
  simp only [pentagonalRatio, triangularRatio, Pi.add_apply, Pi.sub_apply]
  ring

lemma afRatio_eq_triangularRatio_add {n : ℕ} (i j k : Fin n) :
    afRatio i j = triangularRatio j k i + triangularRatio i k j := by
  ext e
  have h1 : basisVec j k e = basisVec k j e := congrFun (basisVec_symm j k) e
  have h2 : basisVec i j e = basisVec j i e := congrFun (basisVec_symm i j) e
  have h3 : basisVec i k e = basisVec k i e := congrFun (basisVec_symm i k) e
  simp only [afRatio, triangularRatio, Pi.add_apply, Pi.sub_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  linarith

lemma pentagonalRatio_eq_four_triangular {n : ℕ} (i j k l m : Fin n) :
    pentagonalRatio i j k l m =
      triangularRatio i j l + triangularRatio i k m +
        triangularRatio l m j - triangularRatio k l j := by
  ext e
  have h1 : basisVec l j e = basisVec j l e := congrFun (basisVec_symm l j) e
  have h2 : basisVec m j e = basisVec j m e := congrFun (basisVec_symm m j) e
  have h3 : basisVec k j e = basisVec j k e := congrFun (basisVec_symm k j) e
  simp only [pentagonalRatio, triangularRatio, Pi.add_apply, Pi.sub_apply]
  linarith

/-! ### Cut Vectors and the Cut Cone -/

/-- The cut vector `δ(S) ∈ ℝ^{\binom{n}{2}}` for `S ⊆ Fin n`, taking value `1` on pairs
separated by `S` and `0` otherwise. -/
def cutVec {n : ℕ} (S : Finset (Fin n)) (e : StrictUpperIndex n) : ℝ :=
  if (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then 1 else 0

lemma cutVec_def {n : ℕ} (S : Finset (Fin n)) :
    cutVec S = fun e : StrictUpperIndex n ↦ if (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then 1 else 0 :=
  rfl

@[simp]
lemma cutVec_apply {n : ℕ} (S : Finset (Fin n)) (e : StrictUpperIndex n) :
    cutVec S e = if (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then 1 else 0 :=
  rfl

lemma cutVec_compl {n : ℕ} (S : Finset (Fin n)) :
    cutVec (Finset.univ \ S) = cutVec S := by
  ext e
  simp only [cutVec, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]

lemma cutVec_empty {n : ℕ} : cutVec (∅ : Finset (Fin n)) = 0 := by
  ext e
  simp [cutVec]

lemma cutVec_univ {n : ℕ} : cutVec (Finset.univ : Finset (Fin n)) = 0 := by
  ext e
  simp [cutVec]

/-- The cut cone `\mathrm{Cut}_n ⊆ ℝ^{\binom{n}{2}}` generated by all cut vectors `δ(S)`. -/
noncomputable def cutCone (n : ℕ) : PointedCone ℝ (StrictUpperIndex n → ℝ) :=
  PointedCone.hull ℝ (Set.range (cutVec (n := n)))

lemma cutCone_def (n : ℕ) :
    cutCone n = PointedCone.hull ℝ (Set.range (cutVec (n := n))) :=
  rfl

/-- The dual cone of the cut cone: `{ α | ∀ β ∈ \mathrm{Cut}_n, ∑_{i < j} α_{ij} β_{ij} ≤ 0 }`. -/
def dualCutCone (n : ℕ) : Set (StrictUpperIndex n → ℝ) :=
  { α | ∀ β ∈ cutCone n, ∑ e : StrictUpperIndex n, α e * β e ≤ 0 }

lemma mem_dualCutCone_iff {n : ℕ} {α : StrictUpperIndex n → ℝ} :
    α ∈ dualCutCone n ↔ ∀ S : Finset (Fin n), ∑ e : StrictUpperIndex n, α e * cutVec S e ≤ 0 := by
  constructor
  · intro hα S
    exact hα (cutVec S) (PointedCone.subset_hull ⟨S, rfl⟩)
  · intro hS β hβ
    have hmem : β ∈ PointedCone.hull ℝ (Set.range (cutVec (n := n))) := hβ
    rw [PointedCone.mem_hull_set] at hmem
    obtain ⟨c, hc_supp, hc_nonneg, hsum⟩ := hmem
    rw [← hsum, Finsupp.sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun g hg ↦ ?_
    obtain ⟨S, rfl⟩ := hc_supp hg
    have hmul : ∑ e : StrictUpperIndex n, α e * ((c (cutVec S) : ℝ) * cutVec S e) =
        (c (cutVec S) : ℝ) * ∑ e : StrictUpperIndex n, α e * cutVec S e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hmul]
    exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg (cutVec S)) (hS S)

/-! ### Matrices over Triangular Hyperfields -/

/-- `Δ_n(𝕋_0)`: symmetric `n × n` matrices with nonnegative entries such that for all `i, j, k, l`,
the maximum among `p_{ij} p_{kl}`, `p_{ik} p_{jl}`, and `p_{il} p_{jk}` is achieved at least
twice. -/
def IsTriangularZeroMatrix {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  p.IsSymm ∧ (∀ i j, 0 ≤ p i j) ∧
    ∀ i j k l : Fin n,
      p i j * p k l ≤ max (p i k * p j l) (p i l * p j k) ∧
      p i k * p j l ≤ max (p i j * p k l) (p i l * p j k) ∧
      p i l * p j k ≤ max (p i j * p k l) (p i k * p j l)

/-- `Δ_n(𝕋_p)` for `p > 0`: symmetric `n × n` matrices with nonnegative entries satisfying
`(p_{ij} p_{kl})^{1/p} ≤ (p_{ik} p_{jl})^{1/p} + (p_{il} p_{jk})^{1/p}` for all `i, j, k, l`. -/
def IsTriangularMatrix {n : ℕ} (p : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧
    ∀ i j k l : Fin n,
      (M i j * M k l) ^ p⁻¹ ≤ (M i k * M j l) ^ p⁻¹ + (M i l * M j k) ^ p⁻¹

/-- `Δ_n^+(𝕋_p)` for `p ≥ 0`: positive-entry matrices in `Δ_n(𝕋_0)` (when `p = 0`) or
`Δ_n(𝕋_p)` (when `p > 0`). -/
noncomputable def posTriangularSet (n : ℕ) (p : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  if p = 0 then { M | IsTriangularZeroMatrix M ∧ ∀ i j, 0 < M i j }
  else { M | IsTriangularMatrix p M ∧ ∀ i j, 0 < M i j }

lemma posTriangularSet_zero (n : ℕ) :
    posTriangularSet n 0 = { M | IsTriangularZeroMatrix M ∧ ∀ i j, 0 < M i j } := by
  simp [posTriangularSet]

lemma posTriangularSet_of_ne (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    posTriangularSet n p = { M | IsTriangularMatrix p M ∧ ∀ i j, 0 < M i j } := by
  simp [posTriangularSet, hp]

@[simp]
lemma mem_posTriangularSet_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ posTriangularSet n 0 ↔ IsTriangularZeroMatrix M ∧ ∀ i j, 0 < M i j := by
  rw [posTriangularSet_zero]
  rfl

lemma mem_posTriangularSet_of_ne {n : ℕ} {p : ℝ} (hp : p ≠ 0) {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ posTriangularSet n p ↔ IsTriangularMatrix p M ∧ ∀ i j, 0 < M i j := by
  rw [posTriangularSet_of_ne n hp]
  rfl

/-- Normalized matrices `\underline{Δ}_n^+(𝕋_p)` with diagonal entries equal to `1`. -/
def normPosTriangularSet (n : ℕ) (p : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M ∈ posTriangularSet n p | ∀ i, M i i = 1 }

lemma normPosTriangularSet_def (n : ℕ) (p : ℝ) :
    normPosTriangularSet n p = { M ∈ posTriangularSet n p | ∀ i, M i i = 1 } :=
  rfl

@[simp]
lemma mem_normPosTriangularSet {n : ℕ} {p : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ normPosTriangularSet n p ↔ M ∈ posTriangularSet n p ∧ ∀ i, M i i = 1 :=
  Iff.rfl

/-! ### Generic Product of Linear Forms and Open Conjectures -/

/-- The quadratic form `(∑_i a_i x_i)(∑_i b_i x_i)` in `MvPolynomial (Fin n) R`. -/
noncomputable def linearProdPoly {n : ℕ} {R : Type*} [CommSemiring R]
    (a b : Fin n → R) : MvPolynomial (Fin n) R :=
  (∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i) *
    (∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X i)

private lemma pderiv_sum_C_mul_X {n : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin n → R) (j : Fin n) :
    MvPolynomial.pderiv j (∑ i : Fin n, MvPolynomial.C (f i) * MvPolynomial.X i) =
      MvPolynomial.C (f j) := by
  classical
  rw [map_sum]
  have hterm : ∀ i : Fin n,
      MvPolynomial.pderiv j (MvPolynomial.C (f i) * MvPolynomial.X i) =
        if i = j then MvPolynomial.C (f i) else 0 := fun i ↦ by
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    simp only [smul_eq_mul, mul_zero, add_zero]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

lemma scalarHessian_linearProdPoly_apply {n : ℕ} {R : Type*} [CommSemiring R]
    (a b : Fin n → R) (i j : Fin n) :
    MvPolynomial.scalarHessian (linearProdPoly a b) i j = a i * b j + a j * b i := by
  rw [MvPolynomial.scalarHessian_apply, linearProdPoly, Derivation.leibniz,
    pderiv_sum_C_mul_X a j, pderiv_sum_C_mul_X b j]
  simp only [smul_eq_mul, map_add, Derivation.leibniz, pderiv_sum_C_mul_X,
    MvPolynomial.pderiv_C, mul_zero, map_mul, map_zero, MvPolynomial.constantCoeff_C]
  ring

/-- The generic quadratic form `(∑_{i} a_i x_i)(∑_{i} b_i x_i)` in `x_1, …, x_n` with
indeterminate coefficients `a_i = X (Sum.inl i)` and `b_i = X (Sum.inr i)` in
`MvPolynomial (Fin n ⊕ Fin n) ℝ`. -/
noncomputable def genericLinearProdPoly (n : ℕ) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
  linearProdPoly (fun i ↦ MvPolynomial.X (Sum.inl i)) (fun i ↦ MvPolynomial.X (Sum.inr i))

/-- The Hessian matrix `(p_{ij})` of `(∑_i a_i x_i)(∑_i b_i x_i)` with entries in
`MvPolynomial (Fin n ⊕ Fin n) ℝ`, defined via `MvPolynomial.scalarHessian`. -/
noncomputable def genericLinearProdHessian (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
  MvPolynomial.scalarHessian (genericLinearProdPoly n)

@[simp]
lemma genericLinearProdHessian_apply {n : ℕ} (i j : Fin n) :
    genericLinearProdHessian n i j =
      MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) +
        MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr i) :=
  scalarHessian_linearProdPoly_apply _ _ i j

/-- Open conjecture of Huang--Huh--Soskin--Wang: the optimal bounding constant
`\underline{f}_{𝕃_n^+}(α)` for every normalized reduced bounded ratio `α` on `𝕃_n^+` is at
most `2`. -/
def NormalizedBoundedRatioAtMostTwoConjecture : Prop :=
  ∀ (n : ℕ) (α : StrictUpperIndex n → ℝ),
    IsNormalizedReducedRatio α → optimalReducedConst (posLorentzianSet n) α ≤ 2

lemma normalizedBoundedRatioAtMostTwoConjecture_def :
    NormalizedBoundedRatioAtMostTwoConjecture =
      (∀ (n : ℕ) (α : StrictUpperIndex n → ℝ),
        IsNormalizedReducedRatio α → optimalReducedConst (posLorentzianSet n) α ≤ 2) :=
  rfl

@[simp]
lemma normalizedBoundedRatioAtMostTwoConjecture_iff :
    NormalizedBoundedRatioAtMostTwoConjecture ↔
      ∀ (n : ℕ) (α : StrictUpperIndex n → ℝ),
        IsNormalizedReducedRatio α → optimalReducedConst (posLorentzianSet n) α ≤ 2 :=
  Iff.rfl

/-- Open conjecture of Huang--Huh--Soskin--Wang: for every integral bounded ratio `α ∈ BR(𝕃_n^+)`
and `(p_{ij})` the Hessian matrix of `(∑_i a_i x_i)(∑_i b_i x_i)`, the cleared difference
`2^{∑_i α_{ii}} (∏_{α_{ij} < 0} p_{ij}^{-α_{ij}}) - (∏_{α_{ij} > 0} p_{ij}^{α_{ij}})`
has nonnegative coefficients in the variables `a_i` and `b_i`. -/
def RankTwoSubtractionFreeConjecture : Prop :=
  ∀ (n : ℕ) (α : UpperIndex n → ℤ),
    (fun e ↦ (α e : ℝ)) ∈ boundedRatios (posLorentzianSet n) →
    let p : UpperIndex n → MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      fun e ↦ genericLinearProdHessian n e.1.1 e.1.2
    let diagSum : ℤ := ∑ i : Fin n, α (UpperIndex.ofPair i i)
    let poly : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      MvPolynomial.C ((2 : ℝ) ^ diagSum) *
        (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ α e < 0, (p e) ^ (-α e).toNat) -
        (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ 0 < α e, (p e) ^ (α e).toNat)
    ∀ m : Fin n ⊕ Fin n →₀ ℕ, 0 ≤ poly.coeff m

lemma rankTwoSubtractionFreeConjecture_def :
    RankTwoSubtractionFreeConjecture =
      (∀ (n : ℕ) (α : UpperIndex n → ℤ),
        (fun e ↦ (α e : ℝ)) ∈ boundedRatios (posLorentzianSet n) →
        let p : UpperIndex n → MvPolynomial (Fin n ⊕ Fin n) ℝ :=
          fun e ↦ genericLinearProdHessian n e.1.1 e.1.2
        let diagSum : ℤ := ∑ i : Fin n, α (UpperIndex.ofPair i i)
        let poly : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
          MvPolynomial.C ((2 : ℝ) ^ diagSum) *
            (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ α e < 0, (p e) ^ (-α e).toNat) -
            (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ 0 < α e, (p e) ^ (α e).toNat)
        ∀ m : Fin n ⊕ Fin n →₀ ℕ, 0 ≤ poly.coeff m) :=
  rfl

@[simp]
lemma rankTwoSubtractionFreeConjecture_iff :
    RankTwoSubtractionFreeConjecture ↔
      ∀ (n : ℕ) (α : UpperIndex n → ℤ),
        (fun e ↦ (α e : ℝ)) ∈ boundedRatios (posLorentzianSet n) →
        let p : UpperIndex n → MvPolynomial (Fin n ⊕ Fin n) ℝ :=
          fun e ↦ genericLinearProdHessian n e.1.1 e.1.2
        let diagSum : ℤ := ∑ i : Fin n, α (UpperIndex.ofPair i i)
        let poly : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
          MvPolynomial.C ((2 : ℝ) ^ diagSum) *
            (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ α e < 0, (p e) ^ (-α e).toNat) -
            (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ 0 < α e, (p e) ^ (α e).toNat)
        ∀ m : Fin n ⊕ Fin n →₀ ℕ, 0 ≤ poly.coeff m :=
  Iff.rfl

end Papers.arxiv_2510_25030
