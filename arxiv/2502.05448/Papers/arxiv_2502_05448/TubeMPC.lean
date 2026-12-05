module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wu, Chao Ning, "Distributionally
   Robust Model Predictive Control with Mixture of Gaussian Processes", arXiv:2502.05448 (v1),
   https://arxiv.org/abs/2502.05448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.InvariantSet
public import Papers.arxiv_2502_05448.AmbiguitySet

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Tube Decomposition, Pontryagin Difference, mRPI Set, and Terminal Set

This module formalizes the tube-based nominal/error decomposition, Pontryagin set difference,
minimal Robust Positively Invariant ($\mathrm{mRPI}$) set $\mathcal{Z}$, and LQR-invariant
terminal constraint set $\mathcal{X}_f$ of Sections II and IV.B of Jingyi Wu and Chao Ning,
*Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes*
(`arXiv:2502.05448v1`), under standard Lean axioms:

1. **Euclidean matrix action, tube decomposition, and Pontryagin difference**: `matMulVecEuc`,
   `nominalStep` ($s_{k+1} = A s_k + B v_k$), `errorStep` ($e_{k+1} = (A + BK) e_k + w_k$),
   `actualStep` ($x_{k+1} = A x_k + B u_k + w_k$), ancillary tube feedback law `tubeControl`
   ($u_k = K(x_k - s_k) + v_k$), exact nominal/error decoupling
   (`actualStep_tubeControl_sub_nominalStep`), and Pontryagin difference `pontryaginDiff`
   ($S \ominus E$) with convexity, closedness, compactness, and exact box-difference identities
   (`boxSet_pontryaginDiff_boxSet`).
2. **Minimal Robust Positively Invariant ($\mathrm{mRPI}$) set $\mathcal{Z}$**: exact infinite
   Minkowski series $\mathcal{Z} = \bigoplus_{k=0}^\infty (A + BK)^k \mathbb{W}$ (`mRPISet`) for
   Schur-stable $A + BK$ and compact $\mathbb{W}$, proving summability, nonemptiness, containment
   $\mathbb{W} \subseteq \mathcal{Z}$ and $\mathcal{Z} \in \mathcal{N}(0)$ when $0 \in \mathbb{W}$
   (resp. $0 \in \mathrm{int}\,\mathbb{W}$), the fixed-point identity
   $\mathcal{Z} = (A + BK)\mathcal{Z} \oplus \mathbb{W}$, robust positive invariance
   (`Dynamics.IsRobustPositiveInvariantSet`),
   minimality among all nonempty closed RPI sets (`mRPISet_subset_of_isClosed_rpi`), convexity, and
   compactness via Tychonoff's theorem and the Weierstrass M-test (`isCompact_mRPISet`).
3. **Positive-invariant terminal constraint set $\mathcal{X}_f$**: `terminalSet`
   ($\{s \mid \forall i \in \mathbb{N},\ (A + BK)^i s \in \mathbb{X} \ominus \mathcal{Z} \wedge
   K(A + BK)^i s \in \mathbb{U} \ominus K\mathcal{Z}\}$), iterative rollout equivalence, forward
   invariance under $A + BK$, zero membership, convexity, and closedness.

## Main declarations

- `Papers.arxiv_2502_05448.matMulVecEuc`, `Papers.arxiv_2502_05448.nominalStep`,
  `Papers.arxiv_2502_05448.errorStep`, `Papers.arxiv_2502_05448.actualStep`,
  `Papers.arxiv_2502_05448.tubeControl`,
  `Papers.arxiv_2502_05448.actualStep_tubeControl_sub_nominalStep`,
  `Papers.arxiv_2502_05448.pontryaginDiff`,
  `Papers.arxiv_2502_05448.boxSet_pontryaginDiff_boxSet`.
- `Papers.arxiv_2502_05448.mRPISet`, `Papers.arxiv_2502_05448.errorStep_mem_mRPISet`,
  `Papers.arxiv_2502_05448.mem_mRPISet_iff_exists_errorStep`,
  `Papers.arxiv_2502_05448.isRobustPositiveInvariantSet_mRPISet`,
  `Papers.arxiv_2502_05448.mRPISet_subset_of_isClosed_rpi`,
  `Papers.arxiv_2502_05448.convex_mRPISet`, `Papers.arxiv_2502_05448.isCompact_mRPISet`,
  `Papers.arxiv_2502_05448.terminalSet`.

## Source correspondence

Corresponds to Sections II and IV.B of `main.tex`
(`arXiv:2502.05448v1`):

- Section II & IV (`\label{dynamics}`, lines 102–108 &
  192–201): `matMulVecEuc`, `nominalStep`, `errorStep`, `actualStep`, `tubeControl`,
  `actualStep_tubeControl_sub_nominalStep`, `actualStep_tubeControl_eq_nominalStep_add`.
- Section IV.B (`\label{terminal}`, lines 253–270): `pontryaginDiff`,
  `boxSet_pontryaginDiff_boxSet`, `mRPISet`, `errorStep_mem_mRPISet`,
  `mem_mRPISet_iff_exists_errorStep`, `isRobustPositiveInvariantSet_mRPISet`,
  `mRPISet_subset_of_isClosed_rpi`, `convex_mRPISet`, `isCompact_mRPISet`, `terminalSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_05448

open Filter Metric Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Euclidean Matrix Action, Tube Decomposition, and Pontryagin Difference -/

section DynamicsAndPontryagin

/-- Matrix-vector multiplication lifted to `EuclideanSpace ℝ`. -/
def matMulVecEuc {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (M *ᵥ x.ofLp)

/-- Definitional unfolding of `matMulVecEuc`. -/
theorem matMulVecEuc_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

@[simp, grind =]
theorem ofLp_matMulVecEuc {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    (matMulVecEuc M x).ofLp = M *ᵥ x.ofLp := rfl

@[simp]
theorem matMulVecEuc_zero {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matMulVecEuc M 0 = 0 := by ext j; simp

@[simp]
theorem zero_matMulVecEuc {p q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc (0 : Matrix (Fin p) (Fin q) ℝ) x = 0 := by ext j; simp

@[simp]
theorem one_matMulVecEuc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecEuc (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by ext j; simp

theorem matMulVecEuc_add {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc M (x + y) = matMulVecEuc M x + matMulVecEuc M y := by
  ext j; simp [Matrix.mulVec_add]

theorem matMulVecEuc_sub {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc M (x - y) = matMulVecEuc M x - matMulVecEuc M y := by
  ext j; simp [Matrix.mulVec_sub]

theorem matMulVecEuc_neg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc M (-x) = -matMulVecEuc M x := by
  ext j; simp [Matrix.mulVec_neg]

theorem matMulVecEuc_smul {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc M (c • x) = c • matMulVecEuc M x := by
  ext j; simp [Matrix.mulVec_smul]

theorem add_matMulVecEuc {p q : ℕ} (M₁ M₂ : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc (M₁ + M₂) x = matMulVecEuc M₁ x + matMulVecEuc M₂ x := by
  ext j; simp [Matrix.add_mulVec]

theorem sub_matMulVecEuc {p q : ℕ} (M₁ M₂ : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc (M₁ - M₂) x = matMulVecEuc M₁ x - matMulVecEuc M₂ x := by
  ext j; simp [Matrix.sub_mulVec]

theorem neg_matMulVecEuc {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEuc (-M) x = -matMulVecEuc M x := by
  ext j; simp [Matrix.neg_mulVec]

theorem matMulVecEuc_mul {p q r : ℕ} (M₁ : Matrix (Fin p) (Fin q) ℝ)
    (M₂ : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    matMulVecEuc (M₁ * M₂) x = matMulVecEuc M₁ (matMulVecEuc M₂ x) := by
  ext j; simp [Matrix.mulVec_mulVec]

/-- `matMulVecEuc M` bundled as an `ℝ`-linear map. -/
def matMulVecEucLin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun := matMulVecEuc M
  map_add' := matMulVecEuc_add M
  map_smul' := matMulVecEuc_smul M

@[simp]
theorem matMulVecEucLin_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEucLin M x = matMulVecEuc M x := rfl

/-- `matMulVecEuc M` bundled as a continuous `ℝ`-linear map. -/
noncomputable def matMulVecEucCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (matMulVecEucLin M).toContinuousLinearMap

@[simp]
theorem matMulVecEucCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matMulVecEucCLM M x = matMulVecEuc M x := rfl

theorem continuous_matMulVecEuc {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Continuous (matMulVecEuc M) :=
  (matMulVecEucCLM M).continuous

/-- Nominal discrete-time state transition $s_{k+1} = A s_k + B v_k$. -/
def nominalStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVecEuc A s + matMulVecEuc B v

/-- Definitional unfolding of `nominalStep`. -/
theorem nominalStep_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    nominalStep A B s v = matMulVecEuc A s + matMulVecEuc B v := rfl

/-- Closed-loop error transition $e_{k+1} = (A + BK) e_k + w_k$. -/
def errorStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (e w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVecEuc (A + B * K) e + w

/-- Definitional unfolding of `errorStep`. -/
theorem errorStep_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (e w : EuclideanSpace ℝ (Fin n)) :
    errorStep A B K e w = matMulVecEuc (A + B * K) e + w := rfl

/-- Actual uncertain system transition $x_{k+1} = A x_k + B u_k + w_k$. -/
def actualStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matMulVecEuc A x + matMulVecEuc B u + w

/-- Definitional unfolding of `actualStep`. -/
theorem actualStep_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    actualStep A B x u w = matMulVecEuc A x + matMulVecEuc B u + w := rfl

/-- Ancillary tube feedback law $u_k = K (x_k - s_k) + v_k$. -/
def tubeControl {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  matMulVecEuc K (x - s) + v

/-- Definitional unfolding of `tubeControl`. -/
theorem tubeControl_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    tubeControl K x s v = matMulVecEuc K (x - s) + v := rfl

/-- Exact nominal/error decoupling identity: under $u = K(x - s) + v$, the deviation
`actualStep A B x u w - nominalStep A B s v` evolves according to `errorStep A B K (x - s) w`. -/
theorem actualStep_tubeControl_sub_nominalStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (x s w : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    actualStep A B x (tubeControl K x s v) w - nominalStep A B s v =
      errorStep A B K (x - s) w := by
  ext j
  simp [actualStep, tubeControl, nominalStep, errorStep, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.add_mulVec, Matrix.mulVec_mulVec]
  ring

/-- One-step state prediction decomposition (`main.tex` line 249):
$A x + B(K(x - s) + v) + w = (A s + B v) + (A + BK)(x - s) + w$. -/
theorem actualStep_tubeControl_eq_nominalStep_add {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (x s w : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    actualStep A B x (tubeControl K x s v) w =
      nominalStep A B s v + matMulVecEuc (A + B * K) (x - s) + w := by
  have h := actualStep_tubeControl_sub_nominalStep A B K x s w v
  rw [errorStep_def] at h
  calc actualStep A B x (tubeControl K x s v) w
      = nominalStep A B s v +
          (actualStep A B x (tubeControl K x s v) w - nominalStep A B s v) := by abel
    _ = nominalStep A B s v + (matMulVecEuc (A + B * K) (x - s) + w) := by rw [h]
    _ = nominalStep A B s v + matMulVecEuc (A + B * K) (x - s) + w := by abel

/-- Pontryagin set difference $S \ominus E = \{z \mid \forall e \in E,\ z + e \in S\}$. -/
def pontryaginDiff {V : Type*} [Add V] (S E : Set V) : Set V :=
  {z | ∀ e ∈ E, z + e ∈ S}

/-- Definitional unfolding of `pontryaginDiff`. -/
theorem pontryaginDiff_def {V : Type*} [Add V] (S E : Set V) :
    pontryaginDiff S E = {z | ∀ e ∈ E, z + e ∈ S} := rfl

@[simp, grind =]
theorem mem_pontryaginDiff_iff {V : Type*} [Add V] {S E : Set V} {z : V} :
    z ∈ pontryaginDiff S E ↔ ∀ e ∈ E, z + e ∈ S := Iff.rfl

theorem add_mem_of_mem_pontryaginDiff {V : Type*} [Add V] {S E : Set V} {z e : V}
    (hz : z ∈ pontryaginDiff S E) (he : e ∈ E) : z + e ∈ S :=
  hz e he

theorem pontryaginDiff_subset_of_zero_mem {V : Type*} [AddMonoid V] {S E : Set V}
    (h0 : (0 : V) ∈ E) : pontryaginDiff S E ⊆ S := fun z hz ↦ by
  simpa using hz 0 h0

theorem zero_mem_pontryaginDiff_iff {V : Type*} [AddMonoid V] {S E : Set V} :
    (0 : V) ∈ pontryaginDiff S E ↔ E ⊆ S := by
  simp [pontryaginDiff_def, Set.subset_def]

theorem pontryaginDiff_mono_right {V : Type*} [Add V] {S E₁ E₂ : Set V} (h : E₁ ⊆ E₂) :
    pontryaginDiff S E₂ ⊆ pontryaginDiff S E₁ := fun _ hz e he ↦ hz e (h he)

theorem pontryaginDiff_mono_left {V : Type*} [Add V] {S₁ S₂ E : Set V} (h : S₁ ⊆ S₂) :
    pontryaginDiff S₁ E ⊆ pontryaginDiff S₂ E := fun _ hz e he ↦ h (hz e he)

theorem convex_pontryaginDiff {V : Type*} [AddCommMonoid V] [Module ℝ V] {S E : Set V}
    (hS : Convex ℝ S) : Convex ℝ (pontryaginDiff S E) := by
  intro x hx y hy a b ha hb hab e he
  have hlin : (a • x + b • y) + e = a • (x + e) + b • (y + e) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rw [hlin]
  exact hS (hx e he) (hy e he) ha hb hab

theorem isClosed_pontryaginDiff {V : Type*} [TopologicalSpace V] [Add V] [ContinuousAdd V]
    {S E : Set V} (hS : IsClosed S) : IsClosed (pontryaginDiff S E) := by
  have heq : pontryaginDiff S E = ⋂ e ∈ E, (fun z : V ↦ z + e) ⁻¹' S := by
    ext z; simp [pontryaginDiff_def]
  rw [heq]
  exact isClosed_biInter fun e _ ↦ hS.preimage (continuous_id.add continuous_const)

theorem isCompact_pontryaginDiff {V : Type*} [TopologicalSpace V] [T2Space V] [AddCommGroup V]
    [IsTopologicalAddGroup V] {S E : Set V} (hE : E.Nonempty) (hS : IsCompact S) :
    IsCompact (pontryaginDiff S E) := by
  obtain ⟨e₀, he₀⟩ := hE
  have hsub : pontryaginDiff S E ⊆ (fun z : V ↦ z + e₀) ⁻¹' S := fun z hz ↦ hz e₀ he₀
  have hcomp : IsCompact ((fun z : V ↦ z + e₀) ⁻¹' S) :=
    (Homeomorph.addRight e₀).isCompact_preimage.mpr hS
  exact hcomp.of_isClosed_subset (isClosed_pontryaginDiff hS.isClosed) hsub

/-- Exact coordinatewise formula for the Pontryagin difference of two nonempty boxes. -/
theorem boxSet_pontryaginDiff_boxSet {n : ℕ} {x₁ x₂ z₁ z₂ : EuclideanSpace ℝ (Fin n)}
    (hz : (boxSet z₁ z₂).Nonempty) :
    pontryaginDiff (boxSet x₁ x₂) (boxSet z₁ z₂) = boxSet (x₁ - z₁) (x₂ - z₂) := by
  ext s
  simp only [mem_pontryaginDiff_iff, mem_boxSet_iff, PiLp.add_apply, PiLp.sub_apply]
  constructor
  · intro hs j
    have h1 := (hs z₁ (fun k ↦ ⟨le_rfl, (nonempty_boxSet_iff.mp hz) k⟩) j).1
    have h2 := (hs z₂ (fun k ↦ ⟨(nonempty_boxSet_iff.mp hz) k, le_rfl⟩) j).2
    exact ⟨by linarith, by linarith⟩
  · intro hs e he j
    exact ⟨by linarith [(hs j).1, (he j).1], by linarith [(hs j).2, (he j).2]⟩

end DynamicsAndPontryagin

/-! ### 2. Minimal Robust Positively Invariant (mRPI) Set and Terminal Set -/

section MRPIAndTerminalSet

/-- Minimal Robust Positively Invariant ($\mathrm{mRPI}$) set
$\mathcal{Z} = \bigoplus_{k=0}^\infty (A + BK)^k \mathbb{W}$ for the error dynamics
$e_{k+1} = (A + BK) e_k + w_k$ (`main.tex` line 253). -/
def mRPISet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (𝕎 : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {e | ∃ w : ℕ → EuclideanSpace ℝ (Fin n), (∀ k : ℕ, w k ∈ 𝕎) ∧
    e = ∑' k : ℕ, matMulVecEuc ((A + B * K) ^ k) (w k)}

/-- Definitional unfolding of `mRPISet`. -/
theorem mRPISet_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (𝕎 : Set (EuclideanSpace ℝ (Fin n))) :
    mRPISet A B K 𝕎 = {e | ∃ w : ℕ → EuclideanSpace ℝ (Fin n), (∀ k : ℕ, w k ∈ 𝕎) ∧
      e = ∑' k : ℕ, matMulVecEuc ((A + B * K) ^ k) (w k)} := rfl

/-- Summability of the infinite series $\sum_{k=0}^\infty (A + BK)^k w_k$ whenever $A + BK$ is
Schur stable and $w_k$ lies in a compact disturbance set $\mathbb{W}$. -/
theorem summable_pow_matMulVecEuc_of_isCompact {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (hAK : (A + B * K).IsSchurStable)
    (hW : IsCompact 𝕎) {w : ℕ → EuclideanSpace ℝ (Fin n)} (hw : ∀ k : ℕ, w k ∈ 𝕎) :
    Summable (fun k : ℕ ↦ matMulVecEuc ((A + B * K) ^ k) (w k)) := by
  obtain ⟨M, hM, γ, hγ, hpow⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hAK
  obtain ⟨R₀, hR₀⟩ := hW.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hγ0 : 0 ≤ γ := hγ.1.le
  have hw_norm : ∀ k : ℕ, ‖w k‖ ≤ R := fun k ↦ by
    have hd : dist (w k) 0 ≤ R₀ := by simpa using hR₀ (hw k)
    rw [dist_zero_right] at hd
    exact hd.trans (le_max_left R₀ 0)
  have hgeom : Summable (fun k : ℕ ↦ (M * R) * γ ^ k) :=
    (summable_geometric_of_lt_one hγ0 hγ.2).mul_left (M * R)
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hk_bound := hpow k (w k).ofLp
  have hwk_eq : WithLp.toLp 2 (w k).ofLp = w k := rfl
  rw [hwk_eq] at hk_bound
  calc ‖matMulVecEuc ((A + B * K) ^ k) (w k)‖
      ≤ M * γ ^ k * ‖w k‖ := hk_bound
    _ ≤ M * γ ^ k * R := mul_le_mul_of_nonneg_left (hw_norm k) (by positivity)
    _ = (M * R) * γ ^ k := by ring

/-- Nonemptiness of `mRPISet A B K 𝕎` whenever `𝕎` is nonempty. -/
theorem nonempty_mRPISet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (hW : 𝕎.Nonempty) :
    (mRPISet A B K 𝕎).Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hW
  exact ⟨∑' k : ℕ, matMulVecEuc ((A + B * K) ^ k) w₀, fun _ ↦ w₀, fun _ ↦ hw₀, rfl⟩

/-- When `0 ∈ 𝕎`, the origin belongs to `mRPISet A B K 𝕎`. -/
theorem zero_mem_mRPISet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (h0 : 0 ∈ 𝕎) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ mRPISet A B K 𝕎 :=
  ⟨fun _ ↦ 0, fun _ ↦ h0, by simp⟩

private lemma tsum_pow_matMulVecEuc_shift {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (hAK : (A + B * K).IsSchurStable)
    (hW : IsCompact 𝕎) {w' : ℕ → EuclideanSpace ℝ (Fin n)} (hw' : ∀ k : ℕ, w' k ∈ 𝕎) :
    (∑' k : ℕ, matMulVecEuc ((A + B * K) ^ k) (w' k)) =
      errorStep A B K (∑' k : ℕ, matMulVecEuc ((A + B * K) ^ k) (w' (k + 1))) (w' 0) := by
  have hsumm : Summable (fun k : ℕ ↦ matMulVecEuc ((A + B * K) ^ k) (w' (k + 1))) :=
    summable_pow_matMulVecEuc_of_isCompact hAK hW fun k ↦ hw' (k + 1)
  have hsumm' : Summable (fun k : ℕ ↦ matMulVecEuc ((A + B * K) ^ k) (w' k)) :=
    summable_pow_matMulVecEuc_of_isCompact hAK hW hw'
  rw [hsumm'.tsum_eq_zero_add]
  have h0 : matMulVecEuc ((A + B * K) ^ 0) (w' 0) = w' 0 := by simp
  have htail :
      (∑' k : ℕ, matMulVecEuc ((A + B * K) ^ (k + 1)) (w' (k + 1))) =
        matMulVecEuc (A + B * K) (∑' k : ℕ, matMulVecEuc ((A + B * K) ^ k) (w' (k + 1))) := by
    have hterm : ∀ k : ℕ,
        matMulVecEuc ((A + B * K) ^ (k + 1)) (w' (k + 1)) =
          matMulVecEucCLM (A + B * K) (matMulVecEuc ((A + B * K) ^ k) (w' (k + 1))) := fun k ↦ by
      simp [pow_succ', matMulVecEuc_mul]
    simp_rw [hterm]
    exact ((matMulVecEucCLM (A + B * K)).map_tsum hsumm).symm
  rw [h0, htail, add_comm]
  rfl

/-- Forward invariance step of the mRPI set: for Schur-stable $A + BK$ and compact $\mathbb{W}$,
$e \in \mathcal{Z}$ and $w \in \mathbb{W}$ imply $(A + BK) e + w \in \mathcal{Z}$. -/
theorem errorStep_mem_mRPISet {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (hAK : (A + B * K).IsSchurStable)
    (hW : IsCompact 𝕎) {e w₀ : EuclideanSpace ℝ (Fin n)}
    (he : e ∈ mRPISet A B K 𝕎) (hw₀ : w₀ ∈ 𝕎) :
    errorStep A B K e w₀ ∈ mRPISet A B K 𝕎 := by
  obtain ⟨w, hw, rfl⟩ := he
  let w' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ match k with | 0 => w₀ | k + 1 => w k
  have hw' : ∀ k : ℕ, w' k ∈ 𝕎 := fun k ↦ by cases k with | zero => exact hw₀ | succ k => exact hw k
  exact ⟨w', hw', (tsum_pow_matMulVecEuc_shift hAK hW hw').symm⟩

/-- When `0 ∈ 𝕎`, `A + B * K` is Schur stable, and `𝕎` is compact, the disturbance support `𝕎`
is contained in `mRPISet A B K 𝕎`. -/
theorem subset_mRPISet_of_zero_mem {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (hAK : (A + B * K).IsSchurStable)
    (hW : IsCompact 𝕎) (h0 : 0 ∈ 𝕎) :
    𝕎 ⊆ mRPISet A B K 𝕎 := fun w hw ↦ by
  have heq : w = errorStep A B K 0 w := by simp [errorStep]
  rw [heq]
  exact errorStep_mem_mRPISet hAK hW (zero_mem_mRPISet A B K h0) hw

/-- When `0 ∈ interior 𝕎`, `A + B * K` is Schur stable, and `𝕎` is compact, `mRPISet A B K 𝕎` is
a compact neighborhood of the origin (`mRPISet A B K 𝕎 ∈ 𝓝 0`). -/
theorem mRPISet_mem_nhds_zero {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (hAK : (A + B * K).IsSchurStable)
    (hW : IsCompact 𝕎) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior 𝕎) :
    mRPISet A B K 𝕎 ∈ 𝓝 0 :=
  Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp h0)
    (subset_mRPISet_of_zero_mem hAK hW (interior_subset h0))

/-- Exact fixed-point characterization $\mathcal{Z} = (A + BK)\mathcal{Z} \oplus \mathbb{W}$. -/
theorem mem_mRPISet_iff_exists_errorStep {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (hAK : (A + B * K).IsSchurStable)
    (hW : IsCompact 𝕎) (e' : EuclideanSpace ℝ (Fin n)) :
    e' ∈ mRPISet A B K 𝕎 ↔ ∃ e ∈ mRPISet A B K 𝕎, ∃ w₀ ∈ 𝕎, e' = errorStep A B K e w₀ := by
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact ⟨_, ⟨fun k ↦ w' (k + 1), fun k ↦ hw' (k + 1), rfl⟩, w' 0, hw' 0,
      tsum_pow_matMulVecEuc_shift hAK hW hw'⟩
  · rintro ⟨e, he, w₀, hw₀, rfl⟩
    exact errorStep_mem_mRPISet hAK hW he hw₀

/-- `mRPISet A B K 𝕎` is a robust positively invariant set
(`Dynamics.IsRobustPositiveInvariantSet`) for `errorStep A B K` under disturbance support `𝕎`. -/
theorem isRobustPositiveInvariantSet_mRPISet {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕎 : Set (EuclideanSpace ℝ (Fin n))} (hAK : (A + B * K).IsSchurStable)
    (hW : IsCompact 𝕎) :
    Dynamics.IsRobustPositiveInvariantSet (errorStep A B K) Set.univ 𝕎 (mRPISet A B K 𝕎) :=
  ⟨Set.subset_univ _, fun _ he _ hw ↦ errorStep_mem_mRPISet hAK hW he hw⟩

/-- **Minimality of `mRPISet` among all nonempty closed RPI sets**: if `Ω` is nonempty, closed,
and robust positively invariant for `errorStep A B K` under `𝕎`, then `mRPISet A B K 𝕎 ⊆ Ω`. -/
theorem mRPISet_subset_of_isClosed_rpi {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕎 Ω : Set (EuclideanSpace ℝ (Fin n))} (hAK : (A + B * K).IsSchurStable)
    (hW : IsCompact 𝕎) (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_rpi : ∀ e ∈ Ω, ∀ w ∈ 𝕎, errorStep A B K e w ∈ Ω) :
    mRPISet A B K 𝕎 ⊆ Ω := by
  obtain ⟨e₀, he₀⟩ := hΩ_ne
  rintro e ⟨w, hw, rfl⟩
  let roll : ℕ → ℕ → EuclideanSpace ℝ (Fin n) := fun N ↦
    Nat.rec e₀ (fun m prev ↦ errorStep A B K prev (w (N - 1 - m)))
  have hroll_mem : ∀ N m : ℕ, roll N m ∈ Ω := fun N m ↦ by
    induction m with
    | zero => exact he₀
    | succ m ih => exact hΩ_rpi _ ih _ (hw _)
  have hroll_eq : ∀ N m : ℕ, m ≤ N →
      roll N m = matMulVecEuc ((A + B * K) ^ m) e₀ +
        ∑ k ∈ Finset.range m, matMulVecEuc ((A + B * K) ^ k) (w (N - m + k)) := by
    intro N m
    induction m with
    | zero => intro _; simp [roll]
    | succ m ih =>
      intro hmN
      have hm_lt : m < N := Nat.lt_of_succ_le hmN
      change errorStep A B K (roll N m) (w (N - 1 - m)) = _
      rw [ih hm_lt.le]
      dsimp [errorStep]
      rw [matMulVecEuc_add, ← matMulVecEuc_mul, ← pow_succ']
      have hmap_sum :
          matMulVecEuc (A + B * K)
            (∑ k ∈ Finset.range m, matMulVecEuc ((A + B * K) ^ k) (w (N - m + k))) =
          ∑ k ∈ Finset.range m,
            matMulVecEuc ((A + B * K) ^ (k + 1)) (w (N - (m + 1) + (k + 1))) := by
        rw [← matMulVecEucLin_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [matMulVecEucLin_apply, ← matMulVecEuc_mul, ← pow_succ',
          show N - m + k = N - (m + 1) + (k + 1) by omega]
      rw [hmap_sum, Finset.sum_range_succ'
        (f := fun k ↦ matMulVecEuc ((A + B * K) ^ k) (w (N - (m + 1) + k))) m]
      simp only [pow_zero, one_matMulVecEuc, Nat.add_zero, show N - (m + 1) = N - 1 - m by omega]
      abel
  have hdiag : ∀ N : ℕ,
      roll N N = matMulVecEuc ((A + B * K) ^ N) e₀ +
        ∑ k ∈ Finset.range N, matMulVecEuc ((A + B * K) ^ k) (w k) := fun N ↦ by
    simpa using hroll_eq N N le_rfl
  obtain ⟨M, _, γ, hγ, hpow⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hAK
  have htend_e₀ : Tendsto (fun N : ℕ ↦ matMulVecEuc ((A + B * K) ^ N) e₀) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul (M * ‖e₀‖))
    have hk := hpow N e₀.ofLp
    have he₀_eq : WithLp.toLp 2 e₀.ofLp = e₀ := rfl
    rw [he₀_eq] at hk
    calc ‖matMulVecEuc ((A + B * K) ^ N) e₀‖
        ≤ M * γ ^ N * ‖e₀‖ := hk
      _ = M * ‖e₀‖ * γ ^ N := by ring
  have hsumm := summable_pow_matMulVecEuc_of_isCompact hAK hW hw
  have htend_tot : Tendsto (fun N : ℕ ↦ roll N N) atTop
      (𝓝 (∑' k : ℕ, matMulVecEuc ((A + B * K) ^ k) (w k))) := by
    simpa only [hdiag, zero_add] using htend_e₀.add hsumm.hasSum.tendsto_sum_nat
  exact hΩ_closed.mem_of_tendsto htend_tot (Eventually.of_forall fun N ↦ hroll_mem N N)

/-- Convexity of `mRPISet A B K 𝕎` whenever `𝕎` is convex and compact and `A + BK` is Schur
stable. -/
theorem convex_mRPISet {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {𝕎 : Set (EuclideanSpace ℝ (Fin n))}
    (hAK : (A + B * K).IsSchurStable) (hW_comp : IsCompact 𝕎) (hW_conv : Convex ℝ 𝕎) :
    Convex ℝ (mRPISet A B K 𝕎) := by
  rintro e₁ ⟨w₁, hw₁, rfl⟩ e₂ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ a • w₁ k + b • w₂ k
  have hw : ∀ k : ℕ, w k ∈ 𝕎 := fun k ↦ hW_conv (hw₁ k) (hw₂ k) ha hb hab
  have hs₁ := summable_pow_matMulVecEuc_of_isCompact hAK hW_comp hw₁
  have hs₂ := summable_pow_matMulVecEuc_of_isCompact hAK hW_comp hw₂
  refine ⟨w, hw, ?_⟩
  have hterm : ∀ k : ℕ,
      matMulVecEuc ((A + B * K) ^ k) (w k) =
        a • matMulVecEuc ((A + B * K) ^ k) (w₁ k) +
          b • matMulVecEuc ((A + B * K) ^ k) (w₂ k) := fun k ↦ by
    dsimp [w]; rw [matMulVecEuc_add, matMulVecEuc_smul, matMulVecEuc_smul]
  simp_rw [hterm]
  rw [(hs₁.const_smul a).tsum_add (hs₂.const_smul b), hs₁.tsum_const_smul a,
    hs₂.tsum_const_smul b]

/-- Compactness of `mRPISet A B K 𝕎` whenever `𝕎` is compact and `A + BK` is Schur stable,
proved via Tychonoff's theorem on `ℕ → 𝕎` and the Weierstrass M-test (`continuous_tsum`). -/
theorem isCompact_mRPISet {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {𝕎 : Set (EuclideanSpace ℝ (Fin n))}
    (hAK : (A + B * K).IsSchurStable) (hW : IsCompact 𝕎) :
    IsCompact (mRPISet A B K 𝕎) := by
  by_cases hW_ne : 𝕎.Nonempty
  · let : Nonempty {x // x ∈ 𝕎} := hW_ne.to_subtype
    let : CompactSpace {x // x ∈ 𝕎} := isCompact_iff_compactSpace.mp hW
    obtain ⟨M, hM, γ, hγ, hpow⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hAK
    obtain ⟨R₀, hR₀⟩ := hW.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let R : ℝ := max R₀ 0
    have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
    have hγ0 : 0 ≤ γ := hγ.1.le
    have hgeom : Summable (fun k : ℕ ↦ (M * R) * γ ^ k) :=
      (summable_geometric_of_lt_one hγ0 hγ.2).mul_left (M * R)
    let f : ℕ → (ℕ → {x // x ∈ 𝕎}) → EuclideanSpace ℝ (Fin n) :=
      fun k w ↦ matMulVecEuc ((A + B * K) ^ k) (w k).1
    have hf_cont : ∀ k : ℕ, Continuous (f k) := fun k ↦
      (continuous_matMulVecEuc ((A + B * K) ^ k)).comp
        (continuous_subtype_val.comp (continuous_apply k))
    have hf_bound : ∀ (k : ℕ) (w : ℕ → {x // x ∈ 𝕎}), ‖f k w‖ ≤ (M * R) * γ ^ k := by
      intro k w
      have hk := hpow k (w k).1.ofLp
      have hwk_eq : WithLp.toLp 2 (w k).1.ofLp = (w k).1 := rfl
      rw [hwk_eq] at hk
      have hw_norm : ‖(w k).1‖ ≤ R := by
        have hd : dist (w k).1 0 ≤ R₀ := by simpa using hR₀ (w k).2
        rw [dist_zero_right] at hd
        exact hd.trans (le_max_left R₀ 0)
      calc ‖f k w‖
          ≤ M * γ ^ k * ‖(w k).1‖ := hk
        _ ≤ M * γ ^ k * R := mul_le_mul_of_nonneg_left hw_norm (by positivity)
        _ = (M * R) * γ ^ k := by ring
    have hΦ_cont : Continuous (fun w : ℕ → {x // x ∈ 𝕎} ↦ ∑' k : ℕ, f k w) :=
      continuous_tsum hf_cont hgeom hf_bound
    have hrange : mRPISet A B K 𝕎 = Set.range (fun w : ℕ → {x // x ∈ 𝕎} ↦ ∑' k : ℕ, f k w) := by
      ext e
      simp only [Set.mem_ofPred_eq, mRPISet_def, Set.mem_range]
      exact ⟨fun ⟨w, hw, he⟩ ↦ ⟨fun k ↦ ⟨w k, hw k⟩, he.symm⟩,
        fun ⟨w, he⟩ ↦ ⟨fun k ↦ (w k).1, fun k ↦ (w k).2, he.symm⟩⟩
    rw [hrange]
    exact isCompact_range hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty] at hW_ne
    subst hW_ne
    have hemp : mRPISet A B K ∅ = ∅ := by ext e; simp [mRPISet_def]
    rw [hemp]
    exact isCompact_empty

/-- Positive-invariant terminal constraint set $\mathcal{X}_f$ (`\label{terminal}`, lines 263–270).
-/
def terminalSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (𝕏 : Set (EuclideanSpace ℝ (Fin n)))
    (𝕌 : Set (EuclideanSpace ℝ (Fin m))) (𝒵 : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {s | ∀ i : ℕ,
    matMulVecEuc ((A + B * K) ^ i) s ∈ pontryaginDiff 𝕏 𝒵 ∧
    matMulVecEuc K (matMulVecEuc ((A + B * K) ^ i) s) ∈
      pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵)}

/-- Definitional unfolding of `terminalSet`. -/
theorem terminalSet_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (𝕏 : Set (EuclideanSpace ℝ (Fin n)))
    (𝕌 : Set (EuclideanSpace ℝ (Fin m))) (𝒵 : Set (EuclideanSpace ℝ (Fin n))) :
    terminalSet A B K 𝕏 𝕌 𝒵 =
      {s | ∀ i : ℕ,
        matMulVecEuc ((A + B * K) ^ i) s ∈ pontryaginDiff 𝕏 𝒵 ∧
        matMulVecEuc K (matMulVecEuc ((A + B * K) ^ i) s) ∈
          pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵)} := rfl

@[simp, grind =]
theorem mem_terminalSet_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {𝕌 : Set (EuclideanSpace ℝ (Fin m))}
    {𝒵 : Set (EuclideanSpace ℝ (Fin n))} {s : EuclideanSpace ℝ (Fin n)} :
    s ∈ terminalSet A B K 𝕏 𝕌 𝒵 ↔
      ∀ i : ℕ,
        matMulVecEuc ((A + B * K) ^ i) s ∈ pontryaginDiff 𝕏 𝒵 ∧
        matMulVecEuc K (matMulVecEuc ((A + B * K) ^ i) s) ∈
          pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵) := Iff.rfl

theorem terminalSet_subset_pontryaginDiff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (𝕏 : Set (EuclideanSpace ℝ (Fin n))) (𝕌 : Set (EuclideanSpace ℝ (Fin m)))
    (𝒵 : Set (EuclideanSpace ℝ (Fin n))) :
    terminalSet A B K 𝕏 𝕌 𝒵 ⊆ pontryaginDiff 𝕏 𝒵 := fun _ hs ↦ by
  simpa using (hs 0).1

theorem matMulVecEuc_mem_pontryaginDiff_of_mem_terminalSet {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {𝕏 : Set (EuclideanSpace ℝ (Fin n))}
    {𝕌 : Set (EuclideanSpace ℝ (Fin m))} {𝒵 : Set (EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ∈ terminalSet A B K 𝕏 𝕌 𝒵) :
    matMulVecEuc K s ∈ pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵) := by
  simpa using (hs 0).2

theorem matMulVecEuc_add_mul_mem_terminalSet {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {𝕌 : Set (EuclideanSpace ℝ (Fin m))}
    {𝒵 : Set (EuclideanSpace ℝ (Fin n))} {s : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ terminalSet A B K 𝕏 𝕌 𝒵) :
    matMulVecEuc (A + B * K) s ∈ terminalSet A B K 𝕏 𝕌 𝒵 := by
  intro i
  have h1 := hs (i + 1)
  have hpow : matMulVecEuc ((A + B * K) ^ (i + 1)) s =
      matMulVecEuc ((A + B * K) ^ i) (matMulVecEuc (A + B * K) s) := by
    rw [pow_succ, matMulVecEuc_mul]
  rwa [hpow] at h1

theorem nominalStep_matMulVecEuc_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    nominalStep A B s (matMulVecEuc K s) = matMulVecEuc (A + B * K) s := by
  dsimp [nominalStep]; rw [← matMulVecEuc_mul, add_matMulVecEuc]

theorem iterate_nominalStep_matMulVecEuc_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    (fun z ↦ nominalStep A B z (matMulVecEuc K z))^[i] s =
      matMulVecEuc ((A + B * K) ^ i) s := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, nominalStep_matMulVecEuc_eq, ← matMulVecEuc_mul,
      ← pow_succ']

theorem zero_mem_terminalSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {𝕌 : Set (EuclideanSpace ℝ (Fin m))}
    {𝒵 : Set (EuclideanSpace ℝ (Fin n))}
    (hX : 𝒵 ⊆ 𝕏) (hU : matMulVecEuc K '' 𝒵 ⊆ 𝕌) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ terminalSet A B K 𝕏 𝕌 𝒵 := by
  intro i
  simp only [matMulVecEuc_zero]
  exact ⟨zero_mem_pontryaginDiff_iff.mpr hX, zero_mem_pontryaginDiff_iff.mpr hU⟩

theorem convex_terminalSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {𝕌 : Set (EuclideanSpace ℝ (Fin m))}
    (𝒵 : Set (EuclideanSpace ℝ (Fin n))) (hX : Convex ℝ 𝕏) (hU : Convex ℝ 𝕌) :
    Convex ℝ (terminalSet A B K 𝕏 𝕌 𝒵) := by
  intro x hx y hy a b ha hb hab i
  have h1 : matMulVecEuc ((A + B * K) ^ i) (a • x + b • y) =
      a • matMulVecEuc ((A + B * K) ^ i) x + b • matMulVecEuc ((A + B * K) ^ i) y := by
    rw [matMulVecEuc_add, matMulVecEuc_smul, matMulVecEuc_smul]
  refine ⟨?_, ?_⟩
  · rw [h1]; exact convex_pontryaginDiff hX (hx i).1 (hy i).1 ha hb hab
  · rw [h1, matMulVecEuc_add, matMulVecEuc_smul, matMulVecEuc_smul]
    exact convex_pontryaginDiff hU (hx i).2 (hy i).2 ha hb hab

theorem isClosed_terminalSet {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {𝕏 : Set (EuclideanSpace ℝ (Fin n))} {𝕌 : Set (EuclideanSpace ℝ (Fin m))}
    (𝒵 : Set (EuclideanSpace ℝ (Fin n))) (hX : IsClosed 𝕏) (hU : IsClosed 𝕌) :
    IsClosed (terminalSet A B K 𝕏 𝕌 𝒵) := by
  have heq : terminalSet A B K 𝕏 𝕌 𝒵 =
      ⋂ i : ℕ, ((matMulVecEuc ((A + B * K) ^ i) ⁻¹' pontryaginDiff 𝕏 𝒵) ∩
        ((fun s ↦ matMulVecEuc K (matMulVecEuc ((A + B * K) ^ i) s)) ⁻¹'
          pontryaginDiff 𝕌 (matMulVecEuc K '' 𝒵))) := by
    ext s; simp [terminalSet]
  rw [heq]
  exact isClosed_iInter fun i ↦
    ((isClosed_pontryaginDiff hX).preimage (continuous_matMulVecEuc _)).inter
      ((isClosed_pontryaginDiff hU).preimage
        ((continuous_matMulVecEuc K).comp (continuous_matMulVecEuc _)))

end MRPIAndTerminalSet

end Papers.arxiv_2502_05448
