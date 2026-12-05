module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff
public import TauCeti.RingTheory.Polynomial.SymmetricPower
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

/-!
# Shared Definitions and Foundational Bridges (`arXiv:2503.11252`)

Core mathematical carriers, predicates, and equivalence bridges for the formalization of
Ziyad AlSharawi, Jose S. Cánovas, and Sadok Kallel, *"Constrained polynomial roots and a
modulated approach to Schur stability"* (`arXiv:2503.11252`, `RevisedV4.tex`), proved under
standard Lean axioms:

1. **Complex domains, Schur stability of polynomials, and polynomial $\ell_1$-norm**:
   `openUnitDisk`, `hurwitzHalfPlane`, `IsSchurStablePoly`, `polyL1Norm`, and exact equivalences
   between `Matrix.IsSchurStable` and `IsSchurStablePoly` on characteristic and companion matrices.
2. **Complex semialgebraic sets, root loci, and coefficient loci**:
   `complexCoordEquiv`, `IsComplexSemialgebraic`, `IsComplexTupleSemialgebraic`, `realRootLocus`,
   and `coeffLocus`.
3. **Mixed-monotonicity orderings, box vertices, pseudo-fixed points, and delay equations**:
   `IsSignSignature`, `LeTau`, `IsTauMonotone`, `pTau`, `pTauDual`, `boxMinTau`, `boxMaxTau`,
   `IsScalarFixedPt`, `IsPseudoFixedPt`, `IsDiffEqSolution`, `IsGlobalAttractor`, `linearDiffMap`,
   and the equivalence between global attraction of zero for `linearDiffMap a` and Schur stability
   of `TauCeti.Polynomial.monicOfCoeff a`.

## Main declarations

- `Papers.arxiv_2503_11252.openUnitDisk`, `Papers.arxiv_2503_11252.hurwitzHalfPlane`
- `Papers.arxiv_2503_11252.IsSchurStablePoly`, `Papers.arxiv_2503_11252.polyL1Norm`
- `Papers.arxiv_2503_11252.isSchurStable_iff_isSchurStablePoly_charpoly`
- `Papers.arxiv_2503_11252.IsComplexSemialgebraic`,
  `Papers.arxiv_2503_11252.IsComplexTupleSemialgebraic`
- `Papers.arxiv_2503_11252.realRootLocus`, `Papers.arxiv_2503_11252.coeffLocus`
- `Papers.arxiv_2503_11252.IsSignSignature`, `Papers.arxiv_2503_11252.LeTau`,
  `Papers.arxiv_2503_11252.IsTauMonotone`, `Papers.arxiv_2503_11252.pTau`,
  `Papers.arxiv_2503_11252.pTauDual`, `Papers.arxiv_2503_11252.IsScalarFixedPt`,
  `Papers.arxiv_2503_11252.IsPseudoFixedPt`
- `Papers.arxiv_2503_11252.IsDiffEqSolution`, `Papers.arxiv_2503_11252.IsGlobalAttractor`,
  `Papers.arxiv_2503_11252.linearDiffMap`,
  `Papers.arxiv_2503_11252.isGlobalAttractor_linearDiffMap_zero_iff`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`):

- Section 1 (`\eqref{polynomial}`, `\eqref{Eq-nthDegreeDE}`, lines 135–160):
  `openUnitDisk`, `IsSchurStablePoly`, `polyL1Norm`, `linearDiffMap`,
  `isSchurStable_iff_isSchurStablePoly_charpoly`, `isGlobalAttractor_linearDiffMap_zero_iff`.
- Section 2 (`\label{algebraictheory}`, lines 183–258):
  `IsComplexSemialgebraic`, `IsComplexTupleSemialgebraic`, `realRootLocus`, `coeffLocus`.
- Section 3 (`\label{ordering}`, `\eqref{Eq-General-DE}`, `\eqref{pointer}`, `\eqref{Eq-Pseudo}`,
  lines 328–361): `IsSignSignature`, `LeTau`, `IsTauMonotone`, `pTau`, `pTauDual`, `boxMinTau`,
  `boxMaxTau`, `IsScalarFixedPt`, `IsPseudoFixedPt`, `IsDiffEqSolution`, `IsGlobalAttractor`.

## Formalization Notes

None in this module (shared definitions and foundational equivalences).
-/

public section

namespace Papers.arxiv_2503_11252

open PaperLib

/-! ### 1. Complex Domains, Schur Polynomials, and the $\ell_1$-Norm -/

/-- The open unit disk $\mathbb{D} = \{z \in \mathbb{C} \mid \lVert z \rVert < 1\}$ in the complex
plane, modeled canonically as `Metric.ball (0 : ℂ) 1`. -/
noncomputable def openUnitDisk : Set ℂ :=
  Metric.ball (0 : ℂ) 1

theorem openUnitDisk_def : openUnitDisk = Metric.ball (0 : ℂ) 1 := by rfl

@[simp, grind =] theorem mem_openUnitDisk_iff {z : ℂ} :
    z ∈ openUnitDisk ↔ ‖z‖ < 1 := by
  simp [openUnitDisk]

/-- The open left half-plane $\{z \in \mathbb{C} \mid \mathrm{Re}(z) < 0\}$ associated with
Hurwitz root clustering. -/
def hurwitzHalfPlane : Set ℂ :=
  {z : ℂ | z.re < 0}

theorem hurwitzHalfPlane_def : hurwitzHalfPlane = {z : ℂ | z.re < 0} := by rfl

@[simp, grind =] theorem mem_hurwitzHalfPlane_iff {z : ℂ} :
    z ∈ hurwitzHalfPlane ↔ z.re < 0 := by rfl

/-- A real polynomial $p \in \mathbb{R}[X]$ is Schur-stable if all of its complex roots lie
strictly inside the open unit disk $\mathbb{D}$. -/
def IsSchurStablePoly (p : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z p = 0 → z ∈ openUnitDisk

theorem isSchurStablePoly_def (p : Polynomial ℝ) :
    IsSchurStablePoly p = (∀ z : ℂ, Polynomial.aeval z p = 0 → z ∈ openUnitDisk) := by rfl

@[simp, grind =] theorem isSchurStablePoly_iff {p : Polynomial ℝ} :
    IsSchurStablePoly p ↔ ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ < 1 := by
  simp [IsSchurStablePoly]

/-- A product of two real polynomials is Schur-stable if and only if both factors are
Schur-stable. -/
theorem isSchurStablePoly_mul_iff {p q : Polynomial ℝ} :
    IsSchurStablePoly (p * q) ↔ IsSchurStablePoly p ∧ IsSchurStablePoly q := by
  simp only [isSchurStablePoly_iff, map_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hp, hq⟩ z hz ↦ hz.elim (hp z) (hq z)⟩

/-- If $p$ divides $q$ in $\mathbb{R}[X]$ and $q$ is Schur-stable, then $p$ is Schur-stable. -/
theorem IsSchurStablePoly.of_dvd {p q : Polynomial ℝ} (hdvd : p ∣ q) (hq : IsSchurStablePoly q) :
    IsSchurStablePoly p := by
  rcases hdvd with ⟨r, rfl⟩
  exact (isSchurStablePoly_mul_iff.mp hq).1

/-- The $\ell_1$-norm $\|p\|_1 = \sum_{j \in \mathrm{supp}(p)} |p_j|$ of a real polynomial
$p \in \mathbb{R}[X]$. -/
noncomputable def polyL1Norm (p : Polynomial ℝ) : ℝ :=
  ∑ j ∈ p.support, |p.coeff j|

theorem polyL1Norm_def (p : Polynomial ℝ) :
    polyL1Norm p = ∑ j ∈ p.support, |p.coeff j| := by rfl

/-- For a monic polynomial `TauCeti.Polynomial.monicOfCoeff a` of degree $n$ with coefficient
tuple $a : \mathrm{Fin}\,n \to \mathbb{R}$, the $\ell_1$-norm equals
$1 + \sum_{j : \mathrm{Fin}\,n} |a_j|$. -/
@[simp] theorem polyL1Norm_monicOfCoeff {n : ℕ} (a : Fin n → ℝ) :
    polyL1Norm (TauCeti.Polynomial.monicOfCoeff a) = 1 + ∑ j : Fin n, |a j| := by
  classical
  let p := TauCeti.Polynomial.monicOfCoeff a
  have hdeg : p.natDegree = n := TauCeti.Polynomial.natDegree_monicOfCoeff a
  have hsupp : p.support ⊆ Finset.range (n + 1) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hdeg]
    exact Polynomial.le_natDegree_of_mem_supp k hk
  have hsum : ∑ j ∈ p.support, |p.coeff j| = ∑ j ∈ Finset.range (n + 1), |p.coeff j| :=
    Finset.sum_subset hsupp fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, abs_zero]
  rw [polyL1Norm_def, hsum, Finset.sum_range_succ, add_comm]
  congr 1
  · simp [p, TauCeti.Polynomial.coeff_monicOfCoeff_self]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [p, TauCeti.Polynomial.coeff_monicOfCoeff]

/-- A real square matrix is Schur-stable if and only if its characteristic polynomial is
Schur-stable. -/
theorem isSchurStable_iff_isSchurStablePoly_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    A.IsSchurStable ↔ IsSchurStablePoly A.charpoly := by
  have hhom : Complex.ofRealHom = algebraMap ℝ ℂ := by ext x; rfl
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one, isSchurStablePoly_iff]
  constructor
  · intro h z hz
    apply h z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map,
      Polynomial.eval_map, hhom, ← Polynomial.aeval_def]
    exact hz
  · intro h z hz
    apply h z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map,
      Polynomial.eval_map, hhom, ← Polynomial.aeval_def] at hz
    exact hz

/-- For a monic real polynomial $p$ of degree $n$, its companion matrix `Matrix.companion n p` is
Schur-stable if and only if $p$ is Schur-stable. -/
theorem isSchurStable_companion_iff {n : ℕ} {p : Polynomial ℝ} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    (Matrix.companion n p).IsSchurStable ↔ IsSchurStablePoly p := by
  have hdeg' : p.degree = (n : WithBot ℕ) := by
    rw [← hdeg]
    exact Polynomial.degree_eq_natDegree hp.ne_zero
  rw [isSchurStable_iff_isSchurStablePoly_charpoly, Matrix.charpoly_companion hp hdeg']

/-! ### 2. Complex Semialgebraic Sets, Root Loci, and Coefficient Loci -/

/-- Standard real-coordinate identification $(\mathrm{Fin}\,2 \to \mathbb{R}) \simeq \mathbb{C}$
sending $(x, y) \mapsto x + y i$. -/
noncomputable def complexCoordEquiv : (Fin 2 → ℝ) ≃ ℂ where
  toFun u := (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
  invFun z := ![z.re, z.im]
  left_inv u := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    simpa [mul_comm] using Complex.re_add_im z

@[simp] theorem complexCoordEquiv_apply (u : Fin 2 → ℝ) :
    complexCoordEquiv u = (u 0 : ℂ) + (u 1 : ℂ) * Complex.I := by rfl

@[simp] theorem complexCoordEquiv_symm_apply_zero (z : ℂ) :
    complexCoordEquiv.symm z 0 = z.re := by rfl

@[simp] theorem complexCoordEquiv_symm_apply_one (z : ℂ) :
    complexCoordEquiv.symm z 1 = z.im := by rfl

/-- A subset $B \subseteq \mathbb{C}$ is semialgebraic if its preimage in $\mathbb{R}^2$ under
$(x, y) \mapsto x + y i$ is semialgebraic (`TauCeti.IsSemialgebraic`). -/
def IsComplexSemialgebraic (B : Set ℂ) : Prop :=
  TauCeti.IsSemialgebraic (complexCoordEquiv ⁻¹' B)

theorem isComplexSemialgebraic_def (B : Set ℂ) :
    IsComplexSemialgebraic B = TauCeti.IsSemialgebraic (complexCoordEquiv ⁻¹' B) := by rfl

@[simp, grind =] theorem isComplexSemialgebraic_iff {B : Set ℂ} :
    IsComplexSemialgebraic B ↔ TauCeti.IsSemialgebraic (complexCoordEquiv ⁻¹' B) := by rfl

/-- A subset $S \subseteq \mathbb{C}^n$ (`Fin n → ℂ`) is semialgebraic if its real-coordinate
representation under `TauCeti.complexToRealPi (Fin n)` is semialgebraic. -/
def IsComplexTupleSemialgebraic {n : ℕ} (S : Set (Fin n → ℂ)) : Prop :=
  TauCeti.IsSemialgebraic ((TauCeti.complexToRealPi (Fin n)).symm ⁻¹' S)

theorem isComplexTupleSemialgebraic_def {n : ℕ} (S : Set (Fin n → ℂ)) :
    IsComplexTupleSemialgebraic S =
      TauCeti.IsSemialgebraic ((TauCeti.complexToRealPi (Fin n)).symm ⁻¹' S) := by rfl

@[simp, grind =] theorem isComplexTupleSemialgebraic_iff {n : ℕ} {S : Set (Fin n → ℂ)} :
    IsComplexTupleSemialgebraic S ↔
      TauCeti.IsSemialgebraic ((TauCeti.complexToRealPi (Fin n)).symm ⁻¹' S) := by rfl

/-- The ordered real-polynomial root locus $\mathcal{R}_n(B) \subseteq \mathbb{C}^n$ consisting of
tuples $(z_0, \dots, z_{n-1}) \in B^n$ whose monic product $\prod_i (X - z_i)$ has all real
coefficients. -/
def realRootLocus (n : ℕ) (B : Set ℂ) : Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | (∀ i : Fin n, z i ∈ B) ∧
    ∀ k : Fin n, ((∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).coeff k.1).im = 0}

theorem realRootLocus_def (n : ℕ) (B : Set ℂ) :
    realRootLocus n B = {z : Fin n → ℂ | (∀ i : Fin n, z i ∈ B) ∧
      ∀ k : Fin n, ((∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).coeff k.1).im = 0} := by
  rfl

@[simp, grind =] theorem mem_realRootLocus_iff {n : ℕ} {B : Set ℂ} {z : Fin n → ℂ} :
    z ∈ realRootLocus n B ↔ (∀ i : Fin n, z i ∈ B) ∧
      ∀ k : Fin n, ((∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))).coeff k.1).im = 0 := by rfl

/-- The coefficient locus $\mathcal{C}_n(B) \subseteq \mathbb{R}^n$ of all coefficient tuples
$(a_0, \dots, a_{n-1}) \in \mathbb{R}^n$ of degree-$n$ monic real polynomials
$p(z) = z^n + a_{n-1} z^{n-1} + \dots + a_0$ whose complex roots all belong to $B$. -/
def coeffLocus (n : ℕ) (B : Set ℂ) : Set (Fin n → ℝ) :=
  {a : Fin n → ℝ | ∀ z : ℂ,
    Polynomial.aeval z (TauCeti.Polynomial.monicOfCoeff a) = 0 → z ∈ B}

theorem coeffLocus_def (n : ℕ) (B : Set ℂ) :
    coeffLocus n B = {a : Fin n → ℝ | ∀ z : ℂ,
      Polynomial.aeval z (TauCeti.Polynomial.monicOfCoeff a) = 0 → z ∈ B} := by rfl

@[simp, grind =] theorem mem_coeffLocus_iff {n : ℕ} {B : Set ℂ} {a : Fin n → ℝ} :
    a ∈ coeffLocus n B ↔ ∀ z : ℂ,
      Polynomial.aeval z (TauCeti.Polynomial.monicOfCoeff a) = 0 → z ∈ B := by rfl

/-- Membership in the Schur coefficient locus $\mathcal{C}_n(\mathbb{D})$ is equivalent to Schur
stability of `TauCeti.Polynomial.monicOfCoeff a`. -/
theorem mem_coeffLocus_openUnitDisk_iff {n : ℕ} {a : Fin n → ℝ} :
    a ∈ coeffLocus n openUnitDisk ↔ IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) := by
  rfl

/-! ### 3. Mixed-Monotonicity Orderings, Box Vertices, and Delay Difference Equations -/

/-- A sign map $\tau : \mathrm{Fin}\,k \to \mathbb{Z}$ takes values in $\{-1, 1\}$. -/
def IsSignSignature {k : ℕ} (τ : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, τ i = 1 ∨ τ i = -1

theorem isSignSignature_def {k : ℕ} (τ : Fin k → ℤ) :
    IsSignSignature τ = (∀ i : Fin k, τ i = 1 ∨ τ i = -1) := by rfl

@[simp, grind =] theorem isSignSignature_iff {k : ℕ} {τ : Fin k → ℤ} :
    IsSignSignature τ ↔ ∀ i : Fin k, τ i = 1 ∨ τ i = -1 := by rfl

/-- The $\tau$-partial order $\le_\tau$ on $\mathbb{R}^k$: $x \le_\tau y$ holds when $x_i \le y_i$
at indices with $\tau(i) = 1$ and $y_i \le x_i$ at indices with $\tau(i) = -1$. -/
def LeTau {k : ℕ} (τ : Fin k → ℤ) (x y : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, (τ i = 1 → x i ≤ y i) ∧ (τ i = -1 → y i ≤ x i)

theorem leTau_def {k : ℕ} (τ : Fin k → ℤ) (x y : Fin k → ℝ) :
    LeTau τ x y = (∀ i : Fin k, (τ i = 1 → x i ≤ y i) ∧ (τ i = -1 → y i ≤ x i)) := by rfl

@[simp, grind =] theorem leTau_iff {k : ℕ} {τ : Fin k → ℤ} {x y : Fin k → ℝ} :
    LeTau τ x y ↔ ∀ i : Fin k, (τ i = 1 → x i ≤ y i) ∧ (τ i = -1 → y i ≤ x i) := by rfl

/-- A function $F : \mathbb{R}^k \to \mathbb{R}$ is $\tau$-monotonic ($F(\uparrow_\tau)$) if
$x \le_\tau y$ implies $F(x) \le F(y)$. -/
def IsTauMonotone {k : ℕ} (τ : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin k → ℝ⦄, LeTau τ x y → F x ≤ F y

theorem isTauMonotone_def {k : ℕ} (τ : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ) :
    IsTauMonotone τ F = (∀ ⦃x y : Fin k → ℝ⦄, LeTau τ x y → F x ≤ F y) := by rfl

@[simp, grind =] theorem isTauMonotone_iff {k : ℕ} {τ : Fin k → ℤ} {F : (Fin k → ℝ) → ℝ} :
    IsTauMonotone τ F ↔ ∀ ⦃x y : Fin k → ℝ⦄, LeTau τ x y → F x ≤ F y := by rfl

/-- The corner point $P_\tau(x, y) \in \mathbb{R}^k$ having coordinate $x$ where $\tau(i) = 1$ and
$y$ otherwise. -/
def pTau {k : ℕ} (τ : Fin k → ℤ) (x y : ℝ) : Fin k → ℝ :=
  fun i ↦ if τ i = 1 then x else y

theorem pTau_def {k : ℕ} (τ : Fin k → ℤ) (x y : ℝ) :
    pTau τ x y = fun i ↦ if τ i = 1 then x else y := by rfl

@[simp, grind =] theorem pTau_apply {k : ℕ} (τ : Fin k → ℤ) (x y : ℝ) (i : Fin k) :
    pTau τ x y i = if τ i = 1 then x else y := by rfl

/-- The dual corner point $P_\tau^t(x, y) = P_\tau(y, x) \in \mathbb{R}^k$ obtained by swapping $x$
and $y$. -/
def pTauDual {k : ℕ} (τ : Fin k → ℤ) (x y : ℝ) : Fin k → ℝ :=
  pTau τ y x

theorem pTauDual_def {k : ℕ} (τ : Fin k → ℤ) (x y : ℝ) :
    pTauDual τ x y = pTau τ y x := by rfl

@[simp, grind =] theorem pTauDual_apply {k : ℕ} (τ : Fin k → ℤ) (x y : ℝ) (i : Fin k) :
    pTauDual τ x y i = if τ i = 1 then y else x := by rfl

/-- The $\le_\tau$-minimal vertex $m_\tau(a, b) = P_\tau(a, b)$ of the hypercube $[a, b]^k$. -/
def boxMinTau {k : ℕ} (τ : Fin k → ℤ) (a b : ℝ) : Fin k → ℝ :=
  pTau τ a b

theorem boxMinTau_def {k : ℕ} (τ : Fin k → ℤ) (a b : ℝ) :
    boxMinTau τ a b = pTau τ a b := by rfl

@[simp, grind =] theorem boxMinTau_apply {k : ℕ} (τ : Fin k → ℤ) (a b : ℝ) (i : Fin k) :
    boxMinTau τ a b i = if τ i = 1 then a else b := by rfl

/-- The $\le_\tau$-maximal vertex $M_\tau(a, b) = P_\tau^t(a, b)$ of the hypercube $[a, b]^k$. -/
def boxMaxTau {k : ℕ} (τ : Fin k → ℤ) (a b : ℝ) : Fin k → ℝ :=
  pTauDual τ a b

theorem boxMaxTau_def {k : ℕ} (τ : Fin k → ℤ) (a b : ℝ) :
    boxMaxTau τ a b = pTauDual τ a b := by rfl

@[simp, grind =] theorem boxMaxTau_apply {k : ℕ} (τ : Fin k → ℤ) (a b : ℝ) (i : Fin k) :
    boxMaxTau τ a b i = if τ i = 1 then b else a := by rfl

/-- A scalar $\bar{x} \in \mathbb{R}$ is a fixed point of $F : \mathbb{R}^k \to \mathbb{R}$ if
$F(\bar{x}, \dots, \bar{x}) = \bar{x}$. -/
def IsScalarFixedPt {k : ℕ} (F : (Fin k → ℝ) → ℝ) (xbar : ℝ) : Prop :=
  F (fun _ ↦ xbar) = xbar

theorem isScalarFixedPt_def {k : ℕ} (F : (Fin k → ℝ) → ℝ) (xbar : ℝ) :
    IsScalarFixedPt F xbar = (F (fun _ ↦ xbar) = xbar) := by rfl

@[simp, grind =] theorem isScalarFixedPt_iff {k : ℕ} {F : (Fin k → ℝ) → ℝ} {xbar : ℝ} :
    IsScalarFixedPt F xbar ↔ F (fun _ ↦ xbar) = xbar := by rfl

/-- A pair $(x, y) \in \mathbb{R}^2$ is a pseudo-fixed point of $F$ with respect to $\tau$ if
$x \ne y$ and $(F(P_\tau(x, y)), F(P_\tau^t(x, y))) = (x, y)$. -/
def IsPseudoFixedPt {k : ℕ} (τ : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ) (x y : ℝ) : Prop :=
  x ≠ y ∧ F (pTau τ x y) = x ∧ F (pTauDual τ x y) = y

theorem isPseudoFixedPt_def {k : ℕ} (τ : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ) (x y : ℝ) :
    IsPseudoFixedPt τ F x y = (x ≠ y ∧ F (pTau τ x y) = x ∧ F (pTauDual τ x y) = y) := by rfl

@[simp, grind =] theorem isPseudoFixedPt_iff {k : ℕ} {τ : Fin k → ℤ} {F : (Fin k → ℝ) → ℝ}
    {x y : ℝ} :
    IsPseudoFixedPt τ F x y ↔ x ≠ y ∧ F (pTau τ x y) = x ∧ F (pTauDual τ x y) = y := by rfl

/-- A sequence $x : \mathbb{N} \to \mathbb{R}$ solves the $k$-th order difference equation
$x_{n+k} = F(x_{n+k-1}, x_{n+k-2}, \dots, x_n)$ (in most-recent-first argument order). -/
def IsDiffEqSolution {k : ℕ} (F : (Fin k → ℝ) → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, x (n + k) = F (fun i : Fin k ↦ x (n + i.rev.1))

theorem isDiffEqSolution_def {k : ℕ} (F : (Fin k → ℝ) → ℝ) (x : ℕ → ℝ) :
    IsDiffEqSolution F x =
      (∀ n : ℕ, x (n + k) = F (fun i : Fin k ↦ x (n + i.rev.1))) := by rfl

@[simp, grind =] theorem isDiffEqSolution_iff {k : ℕ} {F : (Fin k → ℝ) → ℝ} {x : ℕ → ℝ} :
    IsDiffEqSolution F x ↔ ∀ n : ℕ, x (n + k) = F (fun i : Fin k ↦ x (n + i.rev.1)) := by
  rfl

/-- Equivalence between `IsDiffEqSolution` (most-recent-first indexing) and
`Dynamics.IsDelaySolution` (oldest-first indexing) via `Fin.rev`. -/
theorem isDiffEqSolution_iff_isDelaySolution {k : ℕ} {F : (Fin k → ℝ) → ℝ} {x : ℕ → ℝ} :
    IsDiffEqSolution F x ↔ Dynamics.IsDelaySolution (fun u ↦ F (fun i ↦ u i.rev)) x := by
  simp only [isDiffEqSolution_iff, Dynamics.isDelaySolution_iff]

/-- A scalar fixed point $\bar{x}$ of $F : \mathbb{R}^k \to \mathbb{R}$ is a global attractor if
every solution $x : \mathbb{N} \to \mathbb{R}$ of the $k$-th order difference equation converges to
$\bar{x}$. -/
def IsGlobalAttractor {k : ℕ} (F : (Fin k → ℝ) → ℝ) (xbar : ℝ) : Prop :=
  IsScalarFixedPt F xbar ∧
    ∀ x : ℕ → ℝ, IsDiffEqSolution F x → Filter.Tendsto x Filter.atTop (nhds xbar)

theorem isGlobalAttractor_def {k : ℕ} (F : (Fin k → ℝ) → ℝ) (xbar : ℝ) :
    IsGlobalAttractor F xbar = (IsScalarFixedPt F xbar ∧
      ∀ x : ℕ → ℝ, IsDiffEqSolution F x → Filter.Tendsto x Filter.atTop (nhds xbar)) := by rfl

@[simp, grind =] theorem isGlobalAttractor_iff {k : ℕ} {F : (Fin k → ℝ) → ℝ} {xbar : ℝ} :
    IsGlobalAttractor F xbar ↔ IsScalarFixedPt F xbar ∧
      ∀ x : ℕ → ℝ, IsDiffEqSolution F x → Filter.Tendsto x Filter.atTop (nhds xbar) := by rfl

/-- The linear $n$-th order difference map
$F_a(u_0, \dots, u_{n-1}) = -a_{n-1} u_0 - a_{n-2} u_1 - \dots - a_0 u_{n-1}$ associated with the
monic polynomial $z^n + a_{n-1} z^{n-1} + \dots + a_0$. -/
def linearDiffMap {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) → ℝ :=
  fun u ↦ ∑ j : Fin n, -a j * u j.rev

theorem linearDiffMap_def {n : ℕ} (a : Fin n → ℝ) :
    linearDiffMap a = fun u ↦ ∑ j : Fin n, -a j * u j.rev := by rfl

@[simp, grind =] theorem linearDiffMap_apply {n : ℕ} (a : Fin n → ℝ) (u : Fin n → ℝ) :
    linearDiffMap a u = ∑ j : Fin n, -a j * u j.rev := by rfl

private lemma mulVec_pow_companionTranspose {d : ℕ} {a : Fin (d + 1) → ℝ} {x : ℕ → ℝ}
    (hx : IsDiffEqSolution (linearDiffMap a) x) (m : ℕ) :
    (((Matrix.companion (d + 1) (TauCeti.Polynomial.monicOfCoeff a)).transpose ^ m).mulVec
      (fun j : Fin (d + 1) ↦ x j.1)) = fun i : Fin (d + 1) ↦ x (m + i.1) := by
  let p := TauCeti.Polynomial.monicOfCoeff a
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Matrix.companion (d + 1) p).transpose
  change ((A ^ m).mulVec (fun j : Fin (d + 1) ↦ x j.1)) = fun i : Fin (d + 1) ↦ x (m + i.1)
  induction m with
  | zero =>
    ext i
    simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    refine Fin.lastCases ?_ ?_ i
    · have hm := hx m
      rw [linearDiffMap_apply] at hm
      simp only [Fin.rev_rev] at hm
      have hlast : (A.mulVec (fun j : Fin (d + 1) ↦ x (m + j.1))) (Fin.last d) =
          ∑ k : Fin (d + 1), -a k * x (m + k.1) := by
        simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.companion_last_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [TauCeti.Polynomial.coeff_monicOfCoeff]
      have hidx : m + 1 + (Fin.last d).1 = m + (d + 1) := by
        simp [Fin.val_last]
        omega
      rw [hlast, hidx, hm]
    · intro j
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.companion_castSucc_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
      congr 1
      omega

/-- For $n \ge 1$, the zero equilibrium is a global attractor of the $n$-th order linear difference
equation `linearDiffMap a` if and only if the monic polynomial `TauCeti.Polynomial.monicOfCoeff a`
is Schur-stable. -/
theorem isGlobalAttractor_linearDiffMap_zero_iff {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    IsGlobalAttractor (linearDiffMap a) 0 ↔
      IsSchurStablePoly (TauCeti.Polynomial.monicOfCoeff a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let p := TauCeti.Polynomial.monicOfCoeff a
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Matrix.companion (d + 1) p).transpose
  have hschur : A.IsSchurStable ↔ IsSchurStablePoly p := by
    rw [Matrix.isSchurStable_transpose_iff]
    exact isSchurStable_companion_iff (TauCeti.Polynomial.monic_monicOfCoeff a)
      (TauCeti.Polynomial.natDegree_monicOfCoeff a)
  rw [← hschur, Matrix.isSchurStable_iff]
  constructor
  · rintro ⟨_, hattr⟩
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    let init : Fin (d + 1) → ℝ := Pi.single j 1
    let x := Dynamics.delayOrbit (fun u ↦ linearDiffMap a (fun r ↦ u r.rev)) init
    have hx_sol : IsDiffEqSolution (linearDiffMap a) x :=
      isDiffEqSolution_iff_isDelaySolution.mpr (Dynamics.isDelaySolution_delayOrbit _ init)
    have hlim : Filter.Tendsto (fun m ↦ x (m + i.1)) Filter.atTop (nhds (0 : ℝ)) :=
      (Filter.tendsto_add_atTop_iff_nat i.1).mpr (hattr x hx_sol)
    have hentry : ∀ m : ℕ, (A ^ m) i j = x (m + i.1) := fun m ↦ by
      have hinit : (fun r : Fin (d + 1) ↦ x r.1) = init := by
        ext r
        exact Dynamics.delayOrbit_coe _ init r
      have hvec := mulVec_pow_companionTranspose hx_sol m
      rw [hinit] at hvec
      have hi := congrFun hvec i
      simpa [A, p, init, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    simpa [Pi.zero_apply, hentry] using hlim
  · intro hmat
    refine ⟨by simp [IsScalarFixedPt, linearDiffMap], fun x hx ↦ ?_⟩
    let i₀ : Fin (d + 1) := 0
    have hvec : ∀ m : ℕ, x m =
        ∑ j : Fin (d + 1), (A ^ m) i₀ j * x j.1 := fun m ↦ by
      have hm := congrFun (mulVec_pow_companionTranspose hx m) i₀
      simpa [A, p, i₀, Matrix.mulVec, dotProduct] using hm.symm
    have hsum : ∀ s : Finset (Fin (d + 1)),
        Filter.Tendsto (fun m ↦ ∑ j ∈ s, (A ^ m) i₀ j * x j.1) Filter.atTop (nhds 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        have hij : Filter.Tendsto (fun m ↦ (A ^ m) i₀ j) Filter.atTop (nhds 0) :=
          tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat i₀) j
        have hterm : Filter.Tendsto (fun m ↦ (A ^ m) i₀ j * x j.1) Filter.atTop (nhds 0) := by
          simpa using hij.mul_const (x j.1)
        simpa using hterm.add ih
    exact (hsum Finset.univ).congr fun m ↦ (hvec m).symm

end Papers.arxiv_2503_11252
