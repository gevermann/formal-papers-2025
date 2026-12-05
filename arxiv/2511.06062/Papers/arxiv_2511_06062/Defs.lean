module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tensor Grids, Unique Recovery, and Combinatorial Propagation Closures

This module defines the tensor index grids, outer-product rank-one tensors, exact and noisy
observation models, binary and real indicator matrices, unique recovery predicates, and the four
combinatorial propagation conditions studied in Cifuentes and Li, *Solving exact and noisy
rank-one tensor completion with semidefinite programming* (`arXiv:2511.06062v1`).

## Main declarations

* `Papers.arxiv_2511_06062.TensorGrid`, `Papers.arxiv_2511_06062.ModeCoord`,
  `Papers.arxiv_2511_06062.IsRankAtMostOneTensor`, `Papers.arxiv_2511_06062.IsRankOneTensor`,
  `Papers.arxiv_2511_06062.IsExactCompletion`,
  `Papers.arxiv_2511_06062.SatisfiesUniqueRecovery`,
  `Papers.arxiv_2511_06062.CoversAllModes`:
  rank-one tensors via `Matrix.outerProd`, exact and noisy observations, unique recovery, and
  mode-slice coverage.
* `Papers.arxiv_2511_06062.indicatorVecF2`, `Papers.arxiv_2511_06062.indicatorMatrixF2`,
  `Papers.arxiv_2511_06062.indicatorMatrixReal`, `Papers.arxiv_2511_06062.signF2`:
  binary and real indicator matrices $V_\Omega^{\mathbb{F}_2}$, $V_\Omega^{\mathbb{R}}$ and sign
  encoding into $\mathbb{F}_2$.
* `Papers.arxiv_2511_06062.IsGeneralizedSquare`, `Papers.arxiv_2511_06062.IsSquare`,
  `Papers.arxiv_2511_06062.InGSProp`, `Papers.arxiv_2511_06062.InSProp`,
  `Papers.arxiv_2511_06062.InSRProp`, `Papers.arxiv_2511_06062.SatisfiesGSProp`,
  `Papers.arxiv_2511_06062.SatisfiesSProp`, `Papers.arxiv_2511_06062.SatisfiesSRProp`,
  `Papers.arxiv_2511_06062.IsStronglyConnectedSeq`, `Papers.arxiv_2511_06062.SatisfiesAProp`,
  `Papers.arxiv_2511_06062.matrixPair`, `Papers.arxiv_2511_06062.maskBipartiteGraph`:
  the four propagation conditions and the two-mode bipartite observation graph.

## Source correspondence

* Section 2, equations `\label{eq:tensor_representation}`, `\label{system:signs}`: `TensorGrid`,
  `IsRankOneTensor`,
  `IsExactCompletion`, `noisyObs`, `SatisfiesUniqueRecovery`, `indicatorVecF2`,
  `indicatorMatrixF2`, `indicatorMatrixReal`, `signF2`.
* Section 3, equations `\label{generalized_square}`, and Proposition
  `\label{matrix_condition_equivalence}`:
  `IsGeneralizedSquare`, `IsSquare`, `InGSProp`, `InSProp`, `InSRProp`, `SatisfiesGSProp`,
  `SatisfiesSProp`, `SatisfiesSRProp`, `SharesAllButOneCoord`, `IsStronglyConnectedSeq`,
  `CoversCoordinates`, `SatisfiesAProp`, `matrixPair`, `maskBipartiteGraph`.

## Formalization notes

See `Papers/arxiv_2511_06062/README.md` (`## Formalization Notes`) for documented statement
discrepancies in downstream proof modules; all definitions in this module match `arXiv:2511.06062v1`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_06062

open Matrix
open scoped BigOperators

/-! ### 1. Tensor index grid, outer-product rank-one tensors, and unique recovery -/

/-- The index grid $\llbracket N \rrbracket = [n_1] \times \dots \times [n_d]$ of a $d$-th order
tensor with mode sizes `n : Fin d → ℕ`, represented canonically as `(k : Fin d) → Fin (n k)`. -/
abbrev TensorGrid {d : ℕ} (n : Fin d → ℕ) : Type :=
  (k : Fin d) → Fin (n k)

/-- Disjoint union $\bigsqcup_{k=1}^d [n_k]$ of mode coordinate indices, of total cardinality
$n = \sum_{k=1}^d n_k$. -/
abbrev ModeCoord {d : ℕ} (n : Fin d → ℕ) : Type :=
  Σ k : Fin d, Fin (n k)

/-- Total mode dimension $n = \sum_{k=1}^d n_k$. -/
def totalDim {d : ℕ} (n : Fin d → ℕ) : ℕ :=
  ∑ k : Fin d, n k

theorem totalDim_def {d : ℕ} (n : Fin d → ℕ) : totalDim n = ∑ k : Fin d, n k := by
  rfl

theorem card_modeCoord {d : ℕ} (n : Fin d → ℕ) :
    Fintype.card (ModeCoord n) = totalDim n := by
  simp [ModeCoord, totalDim]

/-- Total number of tensor entries $N = \prod_{k=1}^d n_k$. -/
def gridSize {d : ℕ} (n : Fin d → ℕ) : ℕ :=
  ∏ k : Fin d, n k

theorem gridSize_def {d : ℕ} (n : Fin d → ℕ) : gridSize n = ∏ k : Fin d, n k := by
  rfl

theorem card_tensorGrid {d : ℕ} (n : Fin d → ℕ) :
    Fintype.card (TensorGrid n) = gridSize n := by
  simp [TensorGrid, gridSize]

/-- A tensor `T : TensorGrid n → ℝ` has rank at most one if it is an outer product
`T = Matrix.outerProd u` for some mode vectors `u`. -/
def IsRankAtMostOneTensor {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) : Prop :=
  ∃ u : (k : Fin d) → Fin (n k) → ℝ, T = Matrix.outerProd u

theorem isRankAtMostOneTensor_def {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) :
    IsRankAtMostOneTensor T = ∃ u : (k : Fin d) → Fin (n k) → ℝ, T = Matrix.outerProd u := by
  rfl

@[simp]
theorem isRankAtMostOneTensor_iff {d : ℕ} {n : Fin d → ℕ} {T : TensorGrid n → ℝ} :
    IsRankAtMostOneTensor T ↔ ∃ u : (k : Fin d) → Fin (n k) → ℝ, T = Matrix.outerProd u := by
  rfl

/-- A real $d$-th order tensor `T : TensorGrid n → ℝ` has rank one if `T ≠ 0` and
`T = Matrix.outerProd u` for some mode vectors `u`. -/
def IsRankOneTensor {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) : Prop :=
  T ≠ 0 ∧ IsRankAtMostOneTensor T

theorem isRankOneTensor_def {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) :
    IsRankOneTensor T = (T ≠ 0 ∧ IsRankAtMostOneTensor T) := by
  rfl

@[simp]
theorem isRankOneTensor_iff {d : ℕ} {n : Fin d → ℕ} {T : TensorGrid n → ℝ} :
    IsRankOneTensor T ↔ T ≠ 0 ∧ ∃ u : (k : Fin d) → Fin (n k) → ℝ, T = Matrix.outerProd u := by
  simp [IsRankOneTensor, IsRankAtMostOneTensor]

/-- `T` is a solution to the exact rank-one tensor completion problem on observation mask `Ω` with
observed entries `T_hat : Ω → ℝ` if `T` has rank one and `T α = T_hat α` for all `α ∈ Ω`. -/
def IsExactCompletion {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (T : TensorGrid n → ℝ) : Prop :=
  IsRankOneTensor T ∧ ∀ α : Ω, T α.1 = T_hat α

theorem isExactCompletion_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ)
    (T : TensorGrid n → ℝ) :
    IsExactCompletion Ω T_hat T = (IsRankOneTensor T ∧ ∀ α : Ω, T α.1 = T_hat α) := by
  rfl

@[simp]
theorem isExactCompletion_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
    {T : TensorGrid n → ℝ} :
    IsExactCompletion Ω T_hat T ↔ IsRankOneTensor T ∧ ∀ α : Ω, T α.1 = T_hat α := by
  rfl

/-- Corrupted observations $T^\epsilon_\alpha = \hat{T}_\alpha + \epsilon_\alpha$ on `Ω`. -/
def noisyObs {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_hat ε : Ω → ℝ) : Ω → ℝ :=
  fun α ↦ T_hat α + ε α

theorem noisyObs_def {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_hat ε : Ω → ℝ) :
    noisyObs T_hat ε = fun α ↦ T_hat α + ε α := by
  rfl

@[simp]
theorem noisyObs_apply {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} (T_hat ε : Ω → ℝ)
    (α : Ω) : noisyObs T_hat ε α = T_hat α + ε α := by
  rfl

/-- An observation mask `Ω` satisfies unique recovery if for every `T_hat : Ω → ℝ` with all entries
nonzero, any two solutions to the exact rank-one completion problem coincide. -/
def SatisfiesUniqueRecovery {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Prop :=
  ∀ T_hat : Ω → ℝ, (∀ α : Ω, T_hat α ≠ 0) →
    ∀ T₁ T₂ : TensorGrid n → ℝ,
      IsExactCompletion Ω T_hat T₁ → IsExactCompletion Ω T_hat T₂ → T₁ = T₂

theorem satisfiesUniqueRecovery_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    SatisfiesUniqueRecovery Ω =
      (∀ T_hat : Ω → ℝ, (∀ α : Ω, T_hat α ≠ 0) →
        ∀ T₁ T₂ : TensorGrid n → ℝ,
          IsExactCompletion Ω T_hat T₁ → IsExactCompletion Ω T_hat T₂ → T₁ = T₂) := by
  rfl

theorem satisfiesUniqueRecovery_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} :
    SatisfiesUniqueRecovery Ω ↔
      ∀ T_hat : Ω → ℝ, (∀ α : Ω, T_hat α ≠ 0) →
        ∀ T₁ T₂ : TensorGrid n → ℝ,
          IsExactCompletion Ω T_hat T₁ → IsExactCompletion Ω T_hat T₂ → T₁ = T₂ := by
  rfl

/-- An observation mask `Ω` covers every mode slice if for each mode `k : Fin d` and coordinate
value `v : Fin (n k)`, some observed tuple `α ∈ Ω` satisfies `α k = v`. -/
def CoversAllModes {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Prop :=
  ∀ (k : Fin d) (v : Fin (n k)), ∃ α ∈ Ω, α k = v

theorem coversAllModes_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    CoversAllModes Ω = ∀ (k : Fin d) (v : Fin (n k)), ∃ α ∈ Ω, α k = v := by
  rfl

@[simp]
theorem coversAllModes_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} :
    CoversAllModes Ω ↔ ∀ (k : Fin d) (v : Fin (n k)), ∃ α ∈ Ω, α k = v := by
  rfl

/-! ### 2. Binary and real indicator matrices and linear log-magnitude / sign systems -/

/-- Binary indicator vector $v_\alpha \in \mathbb{F}_2^n$ of a grid tuple `α : TensorGrid n`,
concatenating the mode unit vectors $e^{(n_k)}_{\alpha_k}$. -/
def indicatorVecF2 {d : ℕ} {n : Fin d → ℕ} (α : TensorGrid n) : ModeCoord n → ZMod 2 :=
  fun c ↦ if α c.1 = c.2 then 1 else 0

theorem indicatorVecF2_def {d : ℕ} {n : Fin d → ℕ} (α : TensorGrid n) :
    indicatorVecF2 α = fun c ↦ if α c.1 = c.2 then 1 else 0 := by
  rfl

@[simp]
theorem indicatorVecF2_apply {d : ℕ} {n : Fin d → ℕ} (α : TensorGrid n) (c : ModeCoord n) :
    indicatorVecF2 α c = if α c.1 = c.2 then 1 else 0 := by
  rfl

/-- Real indicator vector $v_\alpha^{\mathbb{R}} \in \mathbb{R}^n$ of a grid tuple `α`. -/
def indicatorVecReal {d : ℕ} {n : Fin d → ℕ} (α : TensorGrid n) : ModeCoord n → ℝ :=
  fun c ↦ if α c.1 = c.2 then 1 else 0

theorem indicatorVecReal_def {d : ℕ} {n : Fin d → ℕ} (α : TensorGrid n) :
    indicatorVecReal α = fun c ↦ if α c.1 = c.2 then 1 else 0 := by
  rfl

@[simp]
theorem indicatorVecReal_apply {d : ℕ} {n : Fin d → ℕ} (α : TensorGrid n) (c : ModeCoord n) :
    indicatorVecReal α c = if α c.1 = c.2 then 1 else 0 := by
  rfl

/-- Binary observation matrix $V_\Omega^{\mathbb{F}_2} \in \mathbb{F}_2^{|\Omega| \times n}$ whose
rows are the indicator vectors $v_\alpha$ for $\alpha \in \Omega$. -/
def indicatorMatrixF2 {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    Matrix Ω (ModeCoord n) (ZMod 2) :=
  Matrix.of fun α c ↦ indicatorVecF2 α.1 c

theorem indicatorMatrixF2_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    indicatorMatrixF2 Ω = Matrix.of fun α c ↦ indicatorVecF2 α.1 c := by
  rfl

@[simp]
theorem indicatorMatrixF2_apply {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (α : Ω)
    (c : ModeCoord n) :
    indicatorMatrixF2 Ω α c = if α.1 c.1 = c.2 then 1 else 0 := by
  rfl

/-- Real observation matrix $V_\Omega^{\mathbb{R}} \in \mathbb{R}^{|\Omega| \times n}$ with the same
$0$-$1$ entries as $V_\Omega^{\mathbb{F}_2}$ viewed in $\mathbb{R}$. -/
def indicatorMatrixReal {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    Matrix Ω (ModeCoord n) ℝ :=
  Matrix.of fun α c ↦ indicatorVecReal α.1 c

theorem indicatorMatrixReal_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    indicatorMatrixReal Ω = Matrix.of fun α c ↦ indicatorVecReal α.1 c := by
  rfl

@[simp]
theorem indicatorMatrixReal_apply {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (α : Ω)
    (c : ModeCoord n) :
    indicatorMatrixReal Ω α c = if α.1 c.1 = c.2 then 1 else 0 := by
  rfl

/-- Logarithmic sign map $\mathrm{sgn} : \mathbb{R} \to \mathbb{F}_2$ sending positive reals to `0`
and negative reals to `1` (totalized to `0` at `0`, used exclusively on nonzero entries). -/
noncomputable def signF2 (t : ℝ) : ZMod 2 :=
  if t < 0 then 1 else 0

theorem signF2_def (t : ℝ) : signF2 t = if t < 0 then 1 else 0 := by
  rfl

@[simp]
theorem signF2_of_nonneg {t : ℝ} (ht : 0 ≤ t) : signF2 t = 0 := by
  simp [signF2, not_lt_of_ge ht]

@[simp]
theorem signF2_of_pos {t : ℝ} (ht : 0 < t) : signF2 t = 0 :=
  signF2_of_nonneg ht.le

@[simp]
theorem signF2_of_neg {t : ℝ} (ht : t < 0) : signF2 t = 1 := by
  simp [signF2, ht]

/-! ### 3. Combinatorial propagation conditions (GS, S, SR, A) and matrix bipartite graph -/

/-- Four grid tuples `α₁, α₂, α₃, α₄` form a generalized square if they are pairwise distinct and
$v_{\alpha_1} + v_{\alpha_2} + v_{\alpha_3} + v_{\alpha_4} = 0$ over $\mathbb{F}_2$. -/
def IsGeneralizedSquare {d : ℕ} {n : Fin d → ℕ} (α₁ α₂ α₃ α₄ : TensorGrid n) : Prop :=
  [α₁, α₂, α₃, α₄].Nodup ∧
    indicatorVecF2 α₁ + indicatorVecF2 α₂ + indicatorVecF2 α₃ + indicatorVecF2 α₄ = 0

theorem isGeneralizedSquare_def {d : ℕ} {n : Fin d → ℕ} (α₁ α₂ α₃ α₄ : TensorGrid n) :
    IsGeneralizedSquare α₁ α₂ α₃ α₄ =
      ([α₁, α₂, α₃, α₄].Nodup ∧
        indicatorVecF2 α₁ + indicatorVecF2 α₂ + indicatorVecF2 α₃ + indicatorVecF2 α₄ = 0) := by
  rfl

@[simp]
theorem isGeneralizedSquare_iff {d : ℕ} {n : Fin d → ℕ} {α₁ α₂ α₃ α₄ : TensorGrid n} :
    IsGeneralizedSquare α₁ α₂ α₃ α₄ ↔
      [α₁, α₂, α₃, α₄].Nodup ∧
        indicatorVecF2 α₁ + indicatorVecF2 α₂ + indicatorVecF2 α₃ + indicatorVecF2 α₄ = 0 := by
  rfl

/-- Four distinct grid tuples `{α₁, α₂ ; α₃, α₄}` form a square (with opposite pairs `(α₁, α₂)` and
`(α₃, α₄)`) if in every mode $k$, $\max(\alpha_{1,k}, \alpha_{2,k}) = \max(\alpha_{3,k},
\alpha_{4,k})$ and $\min(\alpha_{1,k}, \alpha_{2,k}) = \min(\alpha_{3,k}, \alpha_{4,k})$. -/
def IsSquare {d : ℕ} {n : Fin d → ℕ} (α₁ α₂ α₃ α₄ : TensorGrid n) : Prop :=
  [α₁, α₂, α₃, α₄].Nodup ∧
    (∀ k : Fin d, max (α₁ k) (α₂ k) = max (α₃ k) (α₄ k)) ∧
    (∀ k : Fin d, min (α₁ k) (α₂ k) = min (α₃ k) (α₄ k))

theorem isSquare_def {d : ℕ} {n : Fin d → ℕ} (α₁ α₂ α₃ α₄ : TensorGrid n) :
    IsSquare α₁ α₂ α₃ α₄ =
      ([α₁, α₂, α₃, α₄].Nodup ∧
        (∀ k : Fin d, max (α₁ k) (α₂ k) = max (α₃ k) (α₄ k)) ∧
        (∀ k : Fin d, min (α₁ k) (α₂ k) = min (α₃ k) (α₄ k))) := by
  rfl

@[simp]
theorem isSquare_iff {d : ℕ} {n : Fin d → ℕ} {α₁ α₂ α₃ α₄ : TensorGrid n} :
    IsSquare α₁ α₂ α₃ α₄ ↔
      [α₁, α₂, α₃, α₄].Nodup ∧
        (∀ k : Fin d, max (α₁ k) (α₂ k) = max (α₃ k) (α₄ k)) ∧
        (∀ k : Fin d, min (α₁ k) (α₂ k) = min (α₃ k) (α₄ k)) := by
  rfl

/-- Recursive membership in the generalized-square propagated set $\mathcal{P}_{GS}(\Omega)$. -/
inductive InGSProp {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : TensorGrid n → Prop
  /-- Every observed index in `Ω` belongs to $\mathcal{P}_{GS}(\Omega)$. -/
  | base {α : TensorGrid n} (hα : α ∈ Ω) : InGSProp Ω α
  /-- If `{α₁, α₂, α₃, β}` is a generalized square with `α₁, α₂, α₃ ∈ P_GS(Ω)`, then
  `β ∈ P_GS(Ω)`. -/
  | step {α₁ α₂ α₃ β : TensorGrid n} (hsq : IsGeneralizedSquare α₁ α₂ α₃ β)
      (h₁ : InGSProp Ω α₁) (h₂ : InGSProp Ω α₂) (h₃ : InGSProp Ω α₃) : InGSProp Ω β

/-- The generalized-square propagated set $\mathcal{P}_{GS}(\Omega)$ as a subset of
`TensorGrid n`. -/
def gsPropSet {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Set (TensorGrid n) :=
  {β | InGSProp Ω β}

theorem gsPropSet_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    gsPropSet Ω = {β | InGSProp Ω β} := by
  rfl

@[simp]
theorem mem_gsPropSet_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {β : TensorGrid n} :
    β ∈ gsPropSet Ω ↔ InGSProp Ω β := by
  rfl

/-- `Ω` satisfies generalized-square propagation if
$\mathcal{P}_{GS}(\Omega) = \llbracket N \rrbracket$. -/
def SatisfiesGSProp {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Prop :=
  ∀ β : TensorGrid n, InGSProp Ω β

theorem satisfiesGSProp_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    SatisfiesGSProp Ω = ∀ β : TensorGrid n, InGSProp Ω β := by
  rfl

theorem satisfiesGSProp_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} :
    SatisfiesGSProp Ω ↔ ∀ β : TensorGrid n, InGSProp Ω β := by
  rfl

@[simp]
theorem satisfiesGSProp_iff_gsPropSet_eq_univ {d : ℕ} {n : Fin d → ℕ}
    {Ω : Finset (TensorGrid n)} :
    SatisfiesGSProp Ω ↔ gsPropSet Ω = Set.univ := by
  simp [SatisfiesGSProp, gsPropSet, Set.eq_univ_iff_forall]

/-- Recursive membership in the square propagated set $\mathcal{P}_{S}(\Omega)$. -/
inductive InSProp {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : TensorGrid n → Prop
  /-- Every observed index in `Ω` belongs to $\mathcal{P}_S(\Omega)$. -/
  | base {α : TensorGrid n} (hα : α ∈ Ω) : InSProp Ω α
  /-- If `{α₁, α₂ ; α₃, β}` is a square with `α₁, α₂, α₃ ∈ P_S(Ω)`, then `β ∈ P_S(Ω)`. -/
  | step {α₁ α₂ α₃ β : TensorGrid n} (hsq : IsSquare α₁ α₂ α₃ β)
      (h₁ : InSProp Ω α₁) (h₂ : InSProp Ω α₂) (h₃ : InSProp Ω α₃) : InSProp Ω β

/-- The square propagated set $\mathcal{P}_{S}(\Omega)$ as a subset of `TensorGrid n`. -/
def sPropSet {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Set (TensorGrid n) :=
  {β | InSProp Ω β}

theorem sPropSet_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    sPropSet Ω = {β | InSProp Ω β} := by
  rfl

@[simp]
theorem mem_sPropSet_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {β : TensorGrid n} :
    β ∈ sPropSet Ω ↔ InSProp Ω β := by
  rfl

/-- `Ω` satisfies square propagation if $\mathcal{P}_{S}(\Omega) = \llbracket N \rrbracket$. -/
def SatisfiesSProp {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Prop :=
  ∀ β : TensorGrid n, InSProp Ω β

theorem satisfiesSProp_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    SatisfiesSProp Ω = ∀ β : TensorGrid n, InSProp Ω β := by
  rfl

theorem satisfiesSProp_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} :
    SatisfiesSProp Ω ↔ ∀ β : TensorGrid n, InSProp Ω β := by
  rfl

@[simp]
theorem satisfiesSProp_iff_sPropSet_eq_univ {d : ℕ} {n : Fin d → ℕ}
    {Ω : Finset (TensorGrid n)} :
    SatisfiesSProp Ω ↔ sPropSet Ω = Set.univ := by
  simp [SatisfiesSProp, sPropSet, Set.eq_univ_iff_forall]

/-- Recursive membership in the square-restricted propagated set $\mathcal{P}_{SR}(\Omega)$. -/
inductive InSRProp {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : TensorGrid n → Prop
  /-- Every observed index in `Ω` belongs to $\mathcal{P}_{SR}(\Omega)$. -/
  | base {α : TensorGrid n} (hα : α ∈ Ω) : InSRProp Ω α
  /-- If `{α₁, β ; α₂, γ}` is a square with `α₁, α₂ ∈ Ω` and `β ∈ P_SR(Ω)`, then `γ ∈ P_SR(Ω)`. -/
  | step {α₁ β α₂ γ : TensorGrid n} (hsq : IsSquare α₁ β α₂ γ)
      (hα₁ : α₁ ∈ Ω) (hα₂ : α₂ ∈ Ω) (hβ : InSRProp Ω β) : InSRProp Ω γ

/-- The square-restricted propagated set $\mathcal{P}_{SR}(\Omega)$ as a subset of
`TensorGrid n`. -/
def srPropSet {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Set (TensorGrid n) :=
  {β | InSRProp Ω β}

theorem srPropSet_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    srPropSet Ω = {β | InSRProp Ω β} := by
  rfl

@[simp]
theorem mem_srPropSet_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} {β : TensorGrid n} :
    β ∈ srPropSet Ω ↔ InSRProp Ω β := by
  rfl

/-- `Ω` satisfies square-restricted propagation if
$\mathcal{P}_{SR}(\Omega) = \llbracket N \rrbracket$. -/
def SatisfiesSRProp {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Prop :=
  ∀ β : TensorGrid n, InSRProp Ω β

theorem satisfiesSRProp_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    SatisfiesSRProp Ω = ∀ β : TensorGrid n, InSRProp Ω β := by
  rfl

theorem satisfiesSRProp_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} :
    SatisfiesSRProp Ω ↔ ∀ β : TensorGrid n, InSRProp Ω β := by
  rfl

@[simp]
theorem satisfiesSRProp_iff_srPropSet_eq_univ {d : ℕ} {n : Fin d → ℕ}
    {Ω : Finset (TensorGrid n)} :
    SatisfiesSRProp Ω ↔ srPropSet Ω = Set.univ := by
  simp [SatisfiesSRProp, srPropSet, Set.eq_univ_iff_forall]

/-- Two grid tuples share $d - 1$ indices in common if the set of modes where they agree has
cardinality $d - 1$. -/
def SharesAllButOneCoord {d : ℕ} {n : Fin d → ℕ} (α β : TensorGrid n) : Prop :=
  (Finset.univ.filter fun k : Fin d ↦ α k = β k).card = d - 1

theorem sharesAllButOneCoord_def {d : ℕ} {n : Fin d → ℕ} (α β : TensorGrid n) :
    SharesAllButOneCoord α β =
      ((Finset.univ.filter fun k : Fin d ↦ α k = β k).card = d - 1) := by
  rfl

@[simp]
theorem sharesAllButOneCoord_iff {d : ℕ} {n : Fin d → ℕ} {α β : TensorGrid n} :
    SharesAllButOneCoord α β ↔
      (Finset.univ.filter fun k : Fin d ↦ α k = β k).card = d - 1 := by
  rfl

/-- A sequence `seq : Fin p → TensorGrid n` is strongly connected if for every index `k` with
`0 < k.1` there exists `i < k` such that `seq k` and `seq i` share $d - 1$ coordinates. -/
def IsStronglyConnectedSeq {d p : ℕ} {n : Fin d → ℕ} (seq : Fin p → TensorGrid n) : Prop :=
  ∀ k : Fin p, 0 < k.1 → ∃ i : Fin p, i < k ∧ SharesAllButOneCoord (seq k) (seq i)

theorem isStronglyConnectedSeq_def {d p : ℕ} {n : Fin d → ℕ} (seq : Fin p → TensorGrid n) :
    IsStronglyConnectedSeq seq =
      (∀ k : Fin p, 0 < k.1 → ∃ i : Fin p, i < k ∧ SharesAllButOneCoord (seq k) (seq i)) := by
  rfl

theorem isStronglyConnectedSeq_iff {d p : ℕ} {n : Fin d → ℕ} {seq : Fin p → TensorGrid n} :
    IsStronglyConnectedSeq seq ↔
      ∀ k : Fin p, 0 < k.1 → ∃ i : Fin p, i < k ∧ SharesAllButOneCoord (seq k) (seq i) := by
  rfl

/-- A sequence `seq : Fin p → TensorGrid n` covers `TensorGrid n` coordinate-wise if every
coordinate value `v : Fin (n m)` in every mode `m : Fin d` appears as `seq k m` for some `k`. -/
def CoversCoordinates {d p : ℕ} {n : Fin d → ℕ} (seq : Fin p → TensorGrid n) : Prop :=
  ∀ (m : Fin d) (v : Fin (n m)), ∃ k : Fin p, seq k m = v

theorem coversCoordinates_def {d p : ℕ} {n : Fin d → ℕ} (seq : Fin p → TensorGrid n) :
    CoversCoordinates seq = ∀ (m : Fin d) (v : Fin (n m)), ∃ k : Fin p, seq k m = v := by
  rfl

theorem coversCoordinates_iff {d p : ℕ} {n : Fin d → ℕ} {seq : Fin p → TensorGrid n} :
    CoversCoordinates seq ↔ ∀ (m : Fin d) (v : Fin (n m)), ∃ k : Fin p, seq k m = v := by
  rfl

/-- An observation mask `Ω` satisfies axes propagation if `Ω` contains a strongly connected
sequence that covers `TensorGrid n` coordinate-wise. -/
def SatisfiesAProp {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) : Prop :=
  ∃ (p : ℕ) (seq : Fin p → TensorGrid n),
    (∀ k : Fin p, seq k ∈ Ω) ∧ IsStronglyConnectedSeq seq ∧ CoversCoordinates seq

theorem satisfiesAProp_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) :
    SatisfiesAProp Ω =
      (∃ (p : ℕ) (seq : Fin p → TensorGrid n),
        (∀ k : Fin p, seq k ∈ Ω) ∧ IsStronglyConnectedSeq seq ∧ CoversCoordinates seq) := by
  rfl

theorem satisfiesAProp_iff {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)} :
    SatisfiesAProp Ω ↔
      ∃ (p : ℕ) (seq : Fin p → TensorGrid n),
        (∀ k : Fin p, seq k ∈ Ω) ∧ IsStronglyConnectedSeq seq ∧ CoversCoordinates seq := by
  rfl

/-- Two-mode grid index pair `(i, j) : TensorGrid n` for `n : Fin 2 → ℕ`. -/
def matrixPair {n : Fin 2 → ℕ} (i : Fin (n 0)) (j : Fin (n 1)) : TensorGrid n :=
  Fin.cons i (Fin.cons j fun x : Fin 0 ↦ x.elim0)

theorem matrixPair_def {n : Fin 2 → ℕ} (i : Fin (n 0)) (j : Fin (n 1)) :
    matrixPair i j = Fin.cons i (Fin.cons j fun x : Fin 0 ↦ x.elim0) := by
  rfl

@[simp]
theorem matrixPair_zero {n : Fin 2 → ℕ} (i : Fin (n 0)) (j : Fin (n 1)) :
    matrixPair i j 0 = i := by
  rfl

@[simp]
theorem matrixPair_one {n : Fin 2 → ℕ} (i : Fin (n 0)) (j : Fin (n 1)) :
    matrixPair i j 1 = j := by
  rfl

@[simp]
theorem matrixPair_eta {n : Fin 2 → ℕ} (α : TensorGrid n) :
    matrixPair (α 0) (α 1) = α := by
  funext k
  fin_cases k <;> rfl

@[simp]
theorem matrixPair_inj {n : Fin 2 → ℕ} {i₁ i₂ : Fin (n 0)} {j₁ j₂ : Fin (n 1)} :
    matrixPair i₁ j₁ = matrixPair i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Bipartite graph associated to a matrix observation mask `Ω : Finset (TensorGrid n)` for $d = 2$,
with vertex set `Fin (n 0) ⊕ Fin (n 1)` and an edge between `Sum.inl i` and `Sum.inr j` iff the
pair `(i, j)` lies in `Ω`. -/
def maskBipartiteGraph {n : Fin 2 → ℕ} (Ω : Finset (TensorGrid n)) :
    SimpleGraph (Fin (n 0) ⊕ Fin (n 1)) where
  Adj u v :=
    match u, v with
    | .inl i, .inr j => matrixPair i j ∈ Ω
    | .inr j, .inl i => matrixPair i j ∈ Ω
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

@[simp]
theorem maskBipartiteGraph_adj_inl_inr {n : Fin 2 → ℕ} (Ω : Finset (TensorGrid n))
    (i : Fin (n 0)) (j : Fin (n 1)) :
    (maskBipartiteGraph Ω).Adj (.inl i) (.inr j) ↔ matrixPair i j ∈ Ω := by
  rfl

@[simp]
theorem maskBipartiteGraph_adj_inr_inl {n : Fin 2 → ℕ} (Ω : Finset (TensorGrid n))
    (j : Fin (n 1)) (i : Fin (n 0)) :
    (maskBipartiteGraph Ω).Adj (.inr j) (.inl i) ↔ matrixPair i j ∈ Ω := by
  rfl

@[simp]
theorem maskBipartiteGraph_not_adj_inl_inl {n : Fin 2 → ℕ} (Ω : Finset (TensorGrid n))
    (i₁ i₂ : Fin (n 0)) : ¬ (maskBipartiteGraph Ω).Adj (.inl i₁) (.inl i₂) := by
  simp [maskBipartiteGraph]

@[simp]
theorem maskBipartiteGraph_not_adj_inr_inr {n : Fin 2 → ℕ} (Ω : Finset (TensorGrid n))
    (j₁ j₂ : Fin (n 1)) : ¬ (maskBipartiteGraph Ω).Adj (.inr j₁) (.inr j₂) := by
  simp [maskBipartiteGraph]

end Papers.arxiv_2511_06062
