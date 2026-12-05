module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.QuasiFejer.Averaged
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Fixed-Point Error Bounds and PLQ Optimization

Core definitions, predicates, and `@[simp]`/`_def`/`_iff` API lemmas for *Linear Convergence and
Error Bounds for Optimization Without Strong Convexity* (`arXiv:2510.27540v1`):

- Euclidean space `Euc n := EuclideanSpace ℝ (Fin n)`, fixed-point sets `fixSet`, nonexpansive
  and `α`-averaged operators (`IsNonexpansive`, `IsAveragedOp`).
- Local error-bound condition (`HasLocalErrorBound`), local linear convergence rate condition
  (`HasLinearConvergenceOn`), and tightest constants `tightLinearRate` and `tightErrorBoundConst`.
- Compatible polyhedral collections (`IsCompatiblePolyhedralCollection`), piecewise affine
  operators (`piecewiseAffineOp`, `IsPiecewiseAffine`), and relative Hoffman constants
  (`relHoffmanConst`, `hoffmanConst`).
- Fixed-point operators for gradient descent (`gdOp`), proximal point (`proxOp`), reflector
  (`reflectOp`), gradient projection (`gpOp`), proximal gradient (`pgOp`), Peaceman--Rachford
  (`prOp`), Douglas--Rachford (`drOp`), and ADMM (`admmOp`), together with piecewise
  linear-quadratic (`IsPLQFunction`) and piecewise linear (`IsPLFunction`) extended-real functions.

## Main declarations

- `Euc`, `fixSet`, `IsNonexpansive`, `IsAveragedOp`.
- `HasLocalErrorBound`, `HasLinearConvergenceOn`, `tightLinearRate`, `tightErrorBoundConst`.
- `IsCompatiblePolyhedralCollection`, `piecewiseAffineOp`, `IsPiecewiseAffine`, `relHoffmanConst`,
  `hoffmanConst`.
- `gdOp`, `proxOp`, `reflectOp`, `projPoly`, `gpOp`, `pgOp`, `prOp`, `drOp`, `admmDualF`,
  `admmDualG`, `admmPrimalTildeF`, `admmPrimalTildeG`, `admmOp`.
- `IsPLQFunction`, `IsPLFunction`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`):
  - Section 1:
    `fixSet`, `IsNonexpansive`, `IsAveragedOp`, `HasLocalErrorBound`.
  - Section 2: `HasLinearConvergenceOn`,
    `tightLinearRate`, `tightErrorBoundConst`.
  - Section 3:
    `IsCompatiblePolyhedralCollection`, `piecewiseAffineOp`, `IsPiecewiseAffine`,
    `relHoffmanConst`, `hoffmanConst`.
  - Section 4 (`\label{def:prox}`,
    Definition of PLQ functions): `proxOp`, `reflectOp`, `gdOp`, `gpOp`, `pgOp`, `prOp`, `drOp`,
    `admmDualF`, `admmDualG`, `admmPrimalTildeF`, `admmPrimalTildeG`, `admmOp`, `IsPLQFunction`,
    `IsPLFunction`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### Euclidean Space, Fixed Points, Nonexpansive and Averaged Operators -/

/-- Canonical finite-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The set of fixed points $\mathcal{F}_F := \{x \in \mathbb{R}^n : F(x) = x\}$. -/
def fixSet {n : ℕ} (F : Euc n → Euc n) : Set (Euc n) :=
  Function.fixedPoints F

/-- Definitional unfolding for `fixSet`. -/
theorem fixSet_def {n : ℕ} (F : Euc n → Euc n) :
    fixSet F = Function.fixedPoints F :=
  rfl

/-- Membership characterization for `fixSet`. -/
@[simp]
theorem mem_fixSet_iff {n : ℕ} {F : Euc n → Euc n} {x : Euc n} :
    x ∈ fixSet F ↔ F x = x :=
  Iff.rfl

/-- An operator $N : \mathbb{R}^n \to \mathbb{R}^n$ is nonexpansive if
$\|N(x) - N(y)\| \le \|x - y\|$ for all $x, y \in \mathbb{R}^n$. -/
def IsNonexpansive {n : ℕ} (N : Euc n → Euc n) : Prop :=
  ∀ x y : Euc n, ‖N x - N y‖ ≤ ‖x - y‖

/-- Definitional unfolding for `IsNonexpansive`. -/
theorem isNonexpansive_def {n : ℕ} (N : Euc n → Euc n) :
    IsNonexpansive N = (∀ x y : Euc n, ‖N x - N y‖ ≤ ‖x - y‖) :=
  rfl

/-- `IsNonexpansive` is equivalent to `LipschitzWith 1`. -/
theorem isNonexpansive_iff_lipschitzWith {n : ℕ} {N : Euc n → Euc n} :
    IsNonexpansive N ↔ LipschitzWith 1 N := by
  rw [isNonexpansive_def, lipschitzWith_iff_dist_le_mul]
  simp [dist_eq_norm]

/-- `IsNonexpansive` is equivalent to `IsNonexpansiveOn Set.univ`. -/
theorem isNonexpansive_iff_isNonexpansiveOn {n : ℕ} {N : Euc n → Euc n} :
    IsNonexpansive N ↔ IsNonexpansiveOn Set.univ N := by
  rw [isNonexpansive_def, isNonexpansiveOn_iff]
  simp

/-- Given $\alpha \in (0, 1)$, an operator $F : \mathbb{R}^n \to \mathbb{R}^n$ is
$\alpha$-averaged if $F(x) = (1 - \alpha) x + \alpha N(x)$ for some nonexpansive operator $N$. -/
def IsAveragedOp {n : ℕ} (α : ℝ) (F : Euc n → Euc n) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ N : Euc n → Euc n, IsNonexpansive N ∧ ∀ x : Euc n, F x = (1 - α) • x + α • N x

/-- Definitional unfolding for `IsAveragedOp`. -/
theorem isAveragedOp_def {n : ℕ} (α : ℝ) (F : Euc n → Euc n) :
    IsAveragedOp α F =
      (α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ N : Euc n → Euc n, IsNonexpansive N ∧ ∀ x : Euc n, F x = (1 - α) • x + α • N x) :=
  rfl

/-- Characterization of `IsAveragedOp`. -/
@[simp]
theorem isAveragedOp_iff {n : ℕ} {α : ℝ} {F : Euc n → Euc n} :
    IsAveragedOp α F ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ N : Euc n → Euc n, IsNonexpansive N ∧ ∀ x : Euc n, F x = (1 - α) • x + α • N x :=
  Iff.rfl

/-- Bridge from `IsAveragedOp α F` to `Optimization.IsAveragedOn α Set.univ F`. -/
theorem IsAveragedOp.isAveragedOn {n : ℕ} {α : ℝ} {F : Euc n → Euc n} (hF : IsAveragedOp α F) :
    Optimization.IsAveragedOn α Set.univ F := by
  rcases hF with ⟨⟨hα0, hα1⟩, N, hN, hFN⟩
  exact ⟨⟨hα0, hα1.le⟩, N, fun x _ y _ ↦ hN x y, fun x _ ↦ hFN x⟩

/-- Bridge from `Optimization.IsAveragedOn α Set.univ F` with `α < 1` to `IsAveragedOp α F`. -/
theorem isAveragedOp_of_isAveragedOn {n : ℕ} {α : ℝ} (hα : α < 1) {F : Euc n → Euc n}
    (hF : Optimization.IsAveragedOn α Set.univ F) : IsAveragedOp α F := by
  rcases hF with ⟨⟨hα0, _⟩, R, hR, hFR⟩
  exact ⟨⟨hα0, hα⟩, R, fun x y ↦ hR (mem_univ x) (mem_univ y), fun x ↦ hFR (mem_univ x)⟩

/-- Every $\alpha$-averaged operator is nonexpansive. -/
theorem IsAveragedOp.isNonexpansive {n : ℕ} {α : ℝ} {F : Euc n → Euc n} (hF : IsAveragedOp α F) :
    IsNonexpansive F :=
  isNonexpansive_iff_isNonexpansiveOn.mpr hF.isAveragedOn.isNonexpansiveOn

/-- Every $\alpha$-averaged operator is continuous. -/
theorem IsAveragedOp.continuous {n : ℕ} {α : ℝ} {F : Euc n → Euc n} (hF : IsAveragedOp α F) :
    Continuous F :=
  (isNonexpansive_iff_lipschitzWith.mp hF.isNonexpansive).continuous

/-! ### Local Error Bound, Linear Convergence, and Tight Constants -/

/-- Local error-bound condition for $F$ on $\{x : \mathrm{dist}(x, \mathcal{F}_F) \le R\}$
with error-bound constant $K > 0$. -/
def HasLocalErrorBound {n : ℕ} (F : Euc n → Euc n) (R K : ℝ) : Prop :=
  0 < R ∧ 0 < K ∧
    ∀ x : Euc n, Metric.infDist x (fixSet F) ≤ R →
      Metric.infDist x (fixSet F) ≤ K * ‖F x - x‖

/-- Definitional unfolding for `HasLocalErrorBound`. -/
theorem hasLocalErrorBound_def {n : ℕ} (F : Euc n → Euc n) (R K : ℝ) :
    HasLocalErrorBound F R K =
      (0 < R ∧ 0 < K ∧
        ∀ x : Euc n, Metric.infDist x (fixSet F) ≤ R →
          Metric.infDist x (fixSet F) ≤ K * ‖F x - x‖) :=
  rfl

/-- Characterization of `HasLocalErrorBound`. -/
@[simp]
theorem hasLocalErrorBound_iff {n : ℕ} {F : Euc n → Euc n} {R K : ℝ} :
    HasLocalErrorBound F R K ↔
      0 < R ∧ 0 < K ∧
        ∀ x : Euc n, Metric.infDist x (fixSet F) ≤ R →
          Metric.infDist x (fixSet F) ≤ K * ‖F x - x‖ :=
  Iff.rfl

/-- Local linear convergence in distance form on $\{x : \mathrm{dist}(x, \mathcal{F}_F) \le R\}$
with contraction factor $\rho_F \in [0, 1)$. -/
def HasLinearConvergenceOn {n : ℕ} (F : Euc n → Euc n) (R ρ : ℝ) : Prop :=
  0 < R ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ x : Euc n, Metric.infDist x (fixSet F) ≤ R →
      Metric.infDist (F x) (fixSet F) ≤ ρ * Metric.infDist x (fixSet F)

/-- Definitional unfolding for `HasLinearConvergenceOn`. -/
theorem hasLinearConvergenceOn_def {n : ℕ} (F : Euc n → Euc n) (R ρ : ℝ) :
    HasLinearConvergenceOn F R ρ =
      (0 < R ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ x : Euc n, Metric.infDist x (fixSet F) ≤ R →
          Metric.infDist (F x) (fixSet F) ≤ ρ * Metric.infDist x (fixSet F)) :=
  rfl

/-- Characterization of `HasLinearConvergenceOn`. -/
@[simp]
theorem hasLinearConvergenceOn_iff {n : ℕ} {F : Euc n → Euc n} {R ρ : ℝ} :
    HasLinearConvergenceOn F R ρ ↔
      0 < R ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ x : Euc n, Metric.infDist x (fixSet F) ≤ R →
          Metric.infDist (F x) (fixSet F) ≤ ρ * Metric.infDist x (fixSet F) :=
  Iff.rfl

/-- Tightest local linear convergence factor $\tilde{\rho}_F$ on
$\{x \notin \mathcal{F}_F : \mathrm{dist}(x, \mathcal{F}_F) \le R\}$. -/
noncomputable def tightLinearRate {n : ℕ} (F : Euc n → Euc n) (R : ℝ) : ℝ :=
  sSup ((fun x : Euc n ↦ Metric.infDist (F x) (fixSet F) / Metric.infDist x (fixSet F)) ''
    {x : Euc n | x ∉ fixSet F ∧ Metric.infDist x (fixSet F) ≤ R})

/-- Definitional unfolding for `tightLinearRate`. -/
theorem tightLinearRate_def {n : ℕ} (F : Euc n → Euc n) (R : ℝ) :
    tightLinearRate F R =
      sSup ((fun x : Euc n ↦ Metric.infDist (F x) (fixSet F) / Metric.infDist x (fixSet F)) ''
        {x : Euc n | x ∉ fixSet F ∧ Metric.infDist x (fixSet F) ≤ R}) :=
  rfl

/-- Tightest local error-bound constant $\tilde{K}_F$ on
$\{x \notin \mathcal{F}_F : \mathrm{dist}(x, \mathcal{F}_F) \le R\}$. -/
noncomputable def tightErrorBoundConst {n : ℕ} (F : Euc n → Euc n) (R : ℝ) : ℝ :=
  sSup ((fun x : Euc n ↦ Metric.infDist x (fixSet F) / ‖F x - x‖) ''
    {x : Euc n | x ∉ fixSet F ∧ Metric.infDist x (fixSet F) ≤ R})

/-- Definitional unfolding for `tightErrorBoundConst`. -/
theorem tightErrorBoundConst_def {n : ℕ} (F : Euc n → Euc n) (R : ℝ) :
    tightErrorBoundConst F R =
      sSup ((fun x : Euc n ↦ Metric.infDist x (fixSet F) / ‖F x - x‖) ''
        {x : Euc n | x ∉ fixSet F ∧ Metric.infDist x (fixSet F) ≤ R}) :=
  rfl

/-! ### Compatible Polyhedral Collections, Piecewise Affine Operators, and Hoffman Constants -/

/-- A finite family of nonempty polyhedra $P_1, \dots, P_k \subseteq \mathbb{R}^n$ and affine
operators $F_1, \dots, F_k : \mathbb{R}^n \to \mathbb{R}^n$ is compatible if
$\bigcup_{i=1}^k P_i = \mathbb{R}^n$ and $F_i(x) = F_j(x)$ on $P_i \cap P_j$. -/
def IsCompatiblePolyhedralCollection {n k : ℕ} (P : Fin k → Set (Euc n))
    (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)) : Prop :=
  (∀ i : Fin k, (P i).Nonempty ∧ TauCeti.IsConvexPolyhedron (P i)) ∧
    (⋃ i : Fin k, P i) = Set.univ ∧
    ∀ i j : Fin k, ∀ x : Euc n, x ∈ P i → x ∈ P j → F i x = F j x

/-- Definitional unfolding for `IsCompatiblePolyhedralCollection`. -/
theorem isCompatiblePolyhedralCollection_def {n k : ℕ} (P : Fin k → Set (Euc n))
    (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)) :
    IsCompatiblePolyhedralCollection P F =
      ((∀ i : Fin k, (P i).Nonempty ∧ TauCeti.IsConvexPolyhedron (P i)) ∧
        (⋃ i : Fin k, P i) = Set.univ ∧
        ∀ i j : Fin k, ∀ x : Euc n, x ∈ P i → x ∈ P j → F i x = F j x) :=
  rfl

/-- Characterization of `IsCompatiblePolyhedralCollection`. -/
@[simp]
theorem isCompatiblePolyhedralCollection_iff {n k : ℕ} {P : Fin k → Set (Euc n)}
    {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)} :
    IsCompatiblePolyhedralCollection P F ↔
      (∀ i : Fin k, (P i).Nonempty ∧ TauCeti.IsConvexPolyhedron (P i)) ∧
        (⋃ i : Fin k, P i) = Set.univ ∧
        ∀ i j : Fin k, ∀ x : Euc n, x ∈ P i → x ∈ P j → F i x = F j x :=
  Iff.rfl

/-- Piecewise affine operator $\bigcup_{i=1}^k F_i|_{P_i}$ induced by a polyhedral cover. -/
noncomputable def piecewiseAffineOp {n k : ℕ} (P : Fin k → Set (Euc n))
    (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)) (x : Euc n) : Euc n := by
  classical
  exact if h : ∃ i : Fin k, x ∈ P i then F h.choose x else 0

/-- Evaluation of `piecewiseAffineOp` on any piece $P_i$ of a compatible collection. -/
theorem piecewiseAffineOp_apply_of_mem {n k : ℕ} {P : Fin k → Set (Euc n)}
    {F : Fin k → (Euc n →ᴬ[ℝ] Euc n)} (h : IsCompatiblePolyhedralCollection P F)
    {i : Fin k} {x : Euc n} (hx : x ∈ P i) :
    piecewiseAffineOp P F x = F i x := by
  classical
  have hex : ∃ j : Fin k, x ∈ P j := ⟨i, hx⟩
  simp only [piecewiseAffineOp, hex, ↓reduceDIte]
  exact h.2.2 hex.choose i x hex.choose_spec hx

/-- An operator $T : \mathbb{R}^n \to \mathbb{R}^n$ is piecewise affine (called piecewise linear
in the source paper) if it arises from some compatible polyhedral collection. -/
def IsPiecewiseAffine {n : ℕ} (T : Euc n → Euc n) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Set (Euc n)) (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)),
    IsCompatiblePolyhedralCollection P F ∧ T = piecewiseAffineOp P F

/-- Definitional unfolding for `IsPiecewiseAffine`. -/
theorem isPiecewiseAffine_def {n : ℕ} (T : Euc n → Euc n) :
    IsPiecewiseAffine T =
      (∃ (k : ℕ) (P : Fin k → Set (Euc n)) (F : Fin k → (Euc n →ᴬ[ℝ] Euc n)),
        IsCompatiblePolyhedralCollection P F ∧ T = piecewiseAffineOp P F) :=
  rfl

/-- Relative Hoffman constant $H(G|P)$ of an affine operator $G : \mathbb{R}^n \to \mathbb{R}^n$
relative to $P \subseteq \mathbb{R}^n$, with the convention $H(G|P) = 0$ when
$P \subseteq G^{-1}(0)$. -/
noncomputable def relHoffmanConst {n : ℕ} (G : Euc n →ᴬ[ℝ] Euc n) (P : Set (Euc n)) : ℝ := by
  classical
  exact if P ⊆ G ⁻¹' {0} then 0
    else sSup ((fun x : Euc n ↦ Metric.infDist x (P ∩ G ⁻¹' {0}) / ‖G x‖) '' (P \ G ⁻¹' {0}))

/-- When $P \subseteq G^{-1}(0)$, the relative Hoffman constant $H(G|P)$ vanishes. -/
@[simp]
theorem relHoffmanConst_of_subset {n : ℕ} {G : Euc n →ᴬ[ℝ] Euc n} {P : Set (Euc n)}
    (hsub : P ⊆ G ⁻¹' {0}) :
    relHoffmanConst G P = 0 := by
  classical
  simp [relHoffmanConst, hsub]

/-- When $P \not\subseteq G^{-1}(0)$, $H(G|P)$ is the supremum of
$\mathrm{dist}(x, G^{-1}(0) \cap P) / \|G(x)\|$ over $x \in P \setminus G^{-1}(0)$. -/
theorem relHoffmanConst_eq_sSup {n : ℕ} {G : Euc n →ᴬ[ℝ] Euc n} {P : Set (Euc n)}
    (hnsub : ¬ P ⊆ G ⁻¹' {0}) :
    relHoffmanConst G P =
      sSup ((fun x : Euc n ↦ Metric.infDist x (P ∩ G ⁻¹' {0}) / ‖G x‖) '' (P \ G ⁻¹' {0})) := by
  classical
  simp [relHoffmanConst, hnsub]

/-- Standard (non-relative) Hoffman constant $H(G) := H(G|\mathbb{R}^n)$. -/
noncomputable def hoffmanConst {n : ℕ} (G : Euc n →ᴬ[ℝ] Euc n) : ℝ :=
  relHoffmanConst G Set.univ

/-- Definitional unfolding for `hoffmanConst`. -/
theorem hoffmanConst_def {n : ℕ} (G : Euc n →ᴬ[ℝ] Euc n) :
    hoffmanConst G = relHoffmanConst G Set.univ :=
  rfl

/-! ### Fixed-Point Operators for Optimization Algorithms -/

/-- Gradient descent operator $F_{GD}(x) := x - \lambda \nabla f(x)$. -/
noncomputable def gdOp {n : ℕ} (f : Euc n → ℝ) (lam : ℝ) (x : Euc n) : Euc n :=
  x - lam • gradient f x

/-- Evaluation lemma for `gdOp`. -/
@[simp]
theorem gdOp_apply {n : ℕ} (f : Euc n → ℝ) (lam : ℝ) (x : Euc n) :
    gdOp f lam x = x - lam • gradient f x :=
  rfl

/-- Proximal point operator $F_P(x) := \mathrm{prox}_{\gamma f}(x)$ for $\gamma > 0$. -/
noncomputable def proxOp {n : ℕ} (f : Euc n → EReal) (gamma : ℝ) (x : Euc n) : Euc n :=
  VariationalAnalysis.proximalOp f ⟨max gamma 0, le_max_right _ _⟩ x

/-- Evaluation lemma for `proxOp` when `0 < gamma`. -/
@[simp]
theorem proxOp_apply_of_pos {n : ℕ} (f : Euc n → EReal) {gamma : ℝ} (hgamma : 0 < gamma)
    (x : Euc n) :
    proxOp f gamma x = VariationalAnalysis.proximalOp f ⟨gamma, hgamma.le⟩ x := by
  simp [proxOp, max_eq_left hgamma.le]

/-- Reflector operator $\mathrm{ref}_{\gamma f}(x) := 2 \mathrm{prox}_{\gamma f}(x) - x$. -/
noncomputable def reflectOp {n : ℕ} (f : Euc n → EReal) (gamma : ℝ) (x : Euc n) : Euc n :=
  (2 : ℝ) • proxOp f gamma x - x

/-- Evaluation lemma for `reflectOp`. -/
@[simp]
theorem reflectOp_apply {n : ℕ} (f : Euc n → EReal) (gamma : ℝ) (x : Euc n) :
    reflectOp f gamma x = (2 : ℝ) • proxOp f gamma x - x :=
  rfl

/-- Euclidean orthogonal projection $\Pi_S(x)$ onto a nonempty closed convex set $S$. -/
noncomputable def projPoly {n : ℕ} (S : Set (Euc n)) (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : Euc n) : Euc n :=
  GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv x

/-- Definitional unfolding for `projPoly`. -/
theorem projPoly_def {n : ℕ} (S : Set (Euc n)) (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (x : Euc n) :
    projPoly S hS_ne hS_closed hS_conv x =
      GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv x :=
  rfl

/-- Gradient projection operator $F_{GP}(x) := \Pi_S(x - \lambda \nabla f(x))$. -/
noncomputable def gpOp {n : ℕ} (S : Set (Euc n)) (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (f : Euc n → ℝ) (lam : ℝ) (x : Euc n) :
    Euc n :=
  projPoly S hS_ne hS_closed hS_conv (x - lam • gradient f x)

/-- Evaluation lemma for `gpOp`. -/
@[simp]
theorem gpOp_apply {n : ℕ} (S : Set (Euc n)) (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (f : Euc n → ℝ) (lam : ℝ) (x : Euc n) :
    gpOp S hS_ne hS_closed hS_conv f lam x =
      projPoly S hS_ne hS_closed hS_conv (x - lam • gradient f x) :=
  rfl

/-- Proximal gradient operator $F_{PG}(x) := \mathrm{prox}_{\gamma g}(x - \lambda \nabla f(x))$. -/
noncomputable def pgOp {n : ℕ} (f : Euc n → ℝ) (g : Euc n → EReal) (lam gamma : ℝ) (x : Euc n) :
    Euc n :=
  proxOp g gamma (x - lam • gradient f x)

/-- Evaluation lemma for `pgOp`. -/
@[simp]
theorem pgOp_apply {n : ℕ} (f : Euc n → ℝ) (g : Euc n → EReal) (lam gamma : ℝ) (x : Euc n) :
    pgOp f g lam gamma x = proxOp g gamma (x - lam • gradient f x) :=
  rfl

/-- Peaceman--Rachford operator
$F_{PR}(x) := \mathrm{ref}_{\gamma g}(\mathrm{ref}_{\gamma f}(x))$. -/
noncomputable def prOp {n : ℕ} (f g : Euc n → EReal) (gamma : ℝ) (x : Euc n) : Euc n :=
  reflectOp g gamma (reflectOp f gamma x)

/-- Evaluation lemma for `prOp`. -/
@[simp]
theorem prOp_apply {n : ℕ} (f g : Euc n → EReal) (gamma : ℝ) (x : Euc n) :
    prOp f g gamma x = reflectOp g gamma (reflectOp f gamma x) :=
  rfl

/-- Douglas--Rachford operator
$F_{DR}(x) := (1 - \alpha) x + \alpha \mathrm{ref}_{\gamma g}(\mathrm{ref}_{\gamma f}(x))$. -/
noncomputable def drOp {n : ℕ} (f g : Euc n → EReal) (gamma alpha : ℝ) (x : Euc n) : Euc n :=
  (1 - alpha) • x + alpha • prOp f g gamma x

/-- Evaluation lemma for `drOp`. -/
@[simp]
theorem drOp_apply {n : ℕ} (f g : Euc n → EReal) (gamma alpha : ℝ) (x : Euc n) :
    drOp f g gamma alpha x = (1 - alpha) • x + alpha • prOp f g gamma x :=
  rfl

/-- Dual objective component $\hat{f}(x) := f^*(-A^\top x) + c^\top x$ for ADMM. -/
noncomputable def admmDualF {m n₁ : ℕ} (f : Euc n₁ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) (x : Euc m) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f (-(Aᵀ.toEuclideanLin x)) +
    ((⟪c, x⟫_ℝ : ℝ) : EReal)

/-- Evaluation lemma for `admmDualF`. -/
@[simp]
theorem admmDualF_apply {m n₁ : ℕ} (f : Euc n₁ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) (x : Euc m) :
    admmDualF f A c x =
      TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f (-(Aᵀ.toEuclideanLin x)) +
        ((⟪c, x⟫_ℝ : ℝ) : EReal) :=
  rfl

/-- Dual objective component $\hat{g}(x) := g^*(-B^\top x)$ for ADMM. -/
noncomputable def admmDualG {m n₂ : ℕ} (g : Euc n₂ → EReal)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (x : Euc m) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (Euc n₂)) g (-(Bᵀ.toEuclideanLin x))

/-- Evaluation lemma for `admmDualG`. -/
@[simp]
theorem admmDualG_apply {m n₂ : ℕ} (g : Euc n₂ → EReal)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (x : Euc m) :
    admmDualG g B x =
      TauCeti.fenchelConjugate (innerₗ (Euc n₂)) g (-(Bᵀ.toEuclideanLin x)) :=
  rfl

/-- Primal infimal projection $\tilde{f}(w) := \inf_{x : c - A x = w} f(x)$ for ADMM. -/
noncomputable def admmPrimalTildeF {m n₁ : ℕ} (f : Euc n₁ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) (w : Euc m) : EReal :=
  ⨅ (x : Euc n₁) (_ : c - A.toEuclideanLin x = w), f x

/-- Definitional unfolding for `admmPrimalTildeF`. -/
theorem admmPrimalTildeF_def {m n₁ : ℕ} (f : Euc n₁ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) (w : Euc m) :
    admmPrimalTildeF f A c w = ⨅ (x : Euc n₁) (_ : c - A.toEuclideanLin x = w), f x :=
  rfl

/-- Primal infimal projection $\tilde{g}(w) := \inf_{y : B y = w} g(y)$ for ADMM. -/
noncomputable def admmPrimalTildeG {m n₂ : ℕ} (g : Euc n₂ → EReal)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (w : Euc m) : EReal :=
  ⨅ (y : Euc n₂) (_ : B.toEuclideanLin y = w), g y

/-- Definitional unfolding for `admmPrimalTildeG`. -/
theorem admmPrimalTildeG_def {m n₂ : ℕ} (g : Euc n₂ → EReal)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (w : Euc m) :
    admmPrimalTildeG g B w = ⨅ (y : Euc n₂) (_ : B.toEuclideanLin y = w), g y :=
  rfl

/-- ADMM fixed-point operator
$F_{ADMM}(w) := w + \mathrm{prox}_{\gamma \hat{g}}(2 \mathrm{prox}_{\gamma \hat{f}}(w) - w)
- \mathrm{prox}_{\gamma \hat{f}}(w)$. -/
noncomputable def admmOp {m n₁ n₂ : ℕ} (f : Euc n₁ → EReal) (g : Euc n₂ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Euc m) (gamma : ℝ) (w : Euc m) : Euc m :=
  w + proxOp (admmDualG g B) gamma ((2 : ℝ) • proxOp (admmDualF f A c) gamma w - w) -
    proxOp (admmDualF f A c) gamma w

/-- Evaluation lemma for `admmOp`. -/
@[simp]
theorem admmOp_apply {m n₁ n₂ : ℕ} (f : Euc n₁ → EReal) (g : Euc n₂ → EReal)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Euc m) (gamma : ℝ) (w : Euc m) :
    admmOp f g A B c gamma w =
      w + proxOp (admmDualG g B) gamma ((2 : ℝ) • proxOp (admmDualF f A c) gamma w - w) -
        proxOp (admmDualF f A c) gamma w :=
  rfl

/-! ### Piecewise Linear-Quadratic (PLQ) and Piecewise Linear (PL) Functions -/

/-- A function $f : \mathbb{R}^n \to \overline{\mathbb{R}}$ is *piecewise linear-quadratic* (PLQ)
if $f > -\infty$ everywhere and there exist finitely many nonempty polyhedra $P_1, \dots, P_k$
covering $\mathrm{dom}(f)$ on each of which $f(x) = \frac{1}{2} x^\top Q_i x + c_i^\top x + b_i$
with $Q_i$ symmetric. -/
def IsPLQFunction {n : ℕ} (f : Euc n → EReal) : Prop :=
  (∀ x : Euc n, f x ≠ ⊥) ∧
    ∃ (k : ℕ) (P : Fin k → Set (Euc n)) (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
      (c : Fin k → Euc n) (b : Fin k → ℝ),
      (∀ i : Fin k, (P i).Nonempty ∧ TauCeti.IsConvexPolyhedron (P i) ∧ (Q i).IsSymm) ∧
      {x : Euc n | f x ≠ ⊤} = (⋃ i : Fin k, P i) ∧
      ∀ i : Fin k, ∀ x ∈ P i,
        f x = (((1 / 2 : ℝ) * ⟪x, (Q i).toEuclideanLin x⟫_ℝ + ⟪c i, x⟫_ℝ + b i : ℝ) : EReal)

/-- Definitional unfolding for `IsPLQFunction`. -/
theorem isPLQFunction_def {n : ℕ} (f : Euc n → EReal) :
    IsPLQFunction f =
      ((∀ x : Euc n, f x ≠ ⊥) ∧
        ∃ (k : ℕ) (P : Fin k → Set (Euc n)) (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
          (c : Fin k → Euc n) (b : Fin k → ℝ),
          (∀ i : Fin k, (P i).Nonempty ∧ TauCeti.IsConvexPolyhedron (P i) ∧ (Q i).IsSymm) ∧
          {x : Euc n | f x ≠ ⊤} = (⋃ i : Fin k, P i) ∧
          ∀ i : Fin k, ∀ x ∈ P i,
            f x = (((1 / 2 : ℝ) * ⟪x, (Q i).toEuclideanLin x⟫_ℝ + ⟪c i, x⟫_ℝ + b i : ℝ) : EReal)) :=
  rfl

/-- A function $f : \mathbb{R}^n \to \overline{\mathbb{R}}$ is *piecewise linear* (PL) if
$f > -\infty$ everywhere and $\mathrm{dom}(f)$ is covered by finitely many nonempty polyhedra on
each of which $f(x) = c_i^\top x + b_i$. -/
def IsPLFunction {n : ℕ} (f : Euc n → EReal) : Prop :=
  (∀ x : Euc n, f x ≠ ⊥) ∧
    ∃ (k : ℕ) (P : Fin k → Set (Euc n)) (c : Fin k → Euc n) (b : Fin k → ℝ),
      (∀ i : Fin k, (P i).Nonempty ∧ TauCeti.IsConvexPolyhedron (P i)) ∧
      {x : Euc n | f x ≠ ⊤} = (⋃ i : Fin k, P i) ∧
      ∀ i : Fin k, ∀ x ∈ P i,
        f x = ((⟪c i, x⟫_ℝ + b i : ℝ) : EReal)

/-- Definitional unfolding for `IsPLFunction`. -/
theorem isPLFunction_def {n : ℕ} (f : Euc n → EReal) :
    IsPLFunction f =
      ((∀ x : Euc n, f x ≠ ⊥) ∧
        ∃ (k : ℕ) (P : Fin k → Set (Euc n)) (c : Fin k → Euc n) (b : Fin k → ℝ),
          (∀ i : Fin k, (P i).Nonempty ∧ TauCeti.IsConvexPolyhedron (P i)) ∧
          {x : Euc n | f x ≠ ⊤} = (⋃ i : Fin k, P i) ∧
          ∀ i : Fin k, ∀ x ∈ P i,
            f x = ((⟪c i, x⟫_ℝ + b i : ℝ) : EReal)) :=
  rfl

/-- Every piecewise linear function is piecewise linear-quadratic (with $Q_i = 0$). -/
theorem IsPLFunction.isPLQFunction {n : ℕ} {f : Euc n → EReal} (hf : IsPLFunction f) :
    IsPLQFunction f := by
  rcases hf with ⟨hbot, k, P, c, b, hP, hdom, heval⟩
  refine ⟨hbot, k, P, fun _ ↦ 0, c, b, ?_, hdom, ?_⟩
  · intro i
    exact ⟨(hP i).1, (hP i).2, Matrix.isSymm_zero⟩
  · intro i x hx
    simpa using heval i x hx

end Papers.arxiv_2510_27540
