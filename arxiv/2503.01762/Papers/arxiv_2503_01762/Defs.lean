module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Nzongani, Andrea Simonetto, Giuseppe Di
   Molfetta, "Non-unitary enhanced transfer efficiency in quantum walk search on complex
   networks", arXiv:2503.01762, https://arxiv.org/abs/2503.01762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stochastic Quantum Walk Search (arXiv:2503.01762)

This module formalizes the continuous-time walk dynamics, Lindblad master equation, Stochastic
Quantum Walk Search (SQWS) model with an absorbing sink vertex, transfer efficiency, von Neumann
entropy, $\ell_1$-norm coherence, and graph structural metrics from
Ugo Nzongani, Andrea Simonetto, and Giuseppe Di Molfetta,
*"Non-unitary enhanced transfer efficiency in quantum walk search on complex networks"*
(`arXiv:2503.01762`, `main.tex`).

## Main definitions

* **Continuous-time random and quantum walks** (`main.tex:85-106`, Eqs. 1–3):
  `IsProbDist`, `uniformDistribution`, `ctrwEvolution`, `ctqwOperator`, `ctqwState`.
* **Quantum stochastic walks and Lindblad semigroups** (`main.tex:108-120`, Eq. 4):
  `commutator`, `anticommutator`, `unitarySuperop`, `lindbladTerm`, `dissipatorSuperop`,
  `gkslGenerator`, `qswGenerator`, `liouvilleEquiv`, `superopMatrix`, `lindbladSemigroup`.
* **Spatial search operators** (`main.tex:122-142`, Eqs. 5–7):
  `literalAbsorbingAdj`, `literalAbsorbingLaplacianUnnorm`, `literalAbsorbingLaplacianNorm`,
  `literalAbsorbingLaplacian`, `absorbingLaplacian`, `searchHamiltonian`, `normalizedLaplacian`,
  `uniformSuperposition`, `ctqwSearchProb`.
* **SQWS model with sink and performance metrics** (`main.tex:148-169`, `365-368`, Eqs. 8–10, 13):
  `embedVertexOp`, `sinkProjector`, `markedProjector`, `sinkJumpOp`, `sinkSuperop`,
  `sqwsJumpOp`, `sqwsLiteralRate`, `sqwsGenerator`, `sqwsInitialVec`, `sqwsInitialState`,
  `sqwsState`, `sinkPop`, `markedPop`, `transferEfficiency`, `noSinkSuccessProb`.
* **Entropy, coherence, and graph metrics** (`main.tex:238-304`, Table 1, Eqs. 11–12):
  `l1Coherence`, `graphDensity`, `normalizedDegreeCentrality`, `IsVertexTransitive`.
-/

public section

namespace Papers.arxiv_2503_01762

open Matrix Finset
open scoped ComplexOrder

section ProbabilityAndWalks

variable {V : Type*} [Fintype V]

/-- A real vector on a finite vertex set is a valid probability distribution if all entries are
nonnegative and sum to `1` (`main.tex:94-98`). -/
@[nolint defsWithUnderscore]
def IsProbDist (p : V → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1

/-- Characterization of `IsProbDist`. -/
theorem isProbDist_iff {p : V → ℝ} :
    IsProbDist p ↔ (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 := by
  rfl

/-- Entries of a probability distribution are nonnegative. -/
theorem IsProbDist.nonneg {p : V → ℝ} (hp : IsProbDist p) (v : V) : 0 ≤ p v :=
  (isProbDist_iff.mp hp).1 v

/-- Entries of a probability distribution sum to `1`. -/
theorem IsProbDist.sum_eq_one {p : V → ℝ} (hp : IsProbDist p) : ∑ v, p v = 1 :=
  (isProbDist_iff.mp hp).2

end ProbabilityAndWalks

/-- The uniform probability distribution $\vec{p}(0) = \frac{1}{|V|}\sum_{v \in V} \vec{e}_v$
over the vertices of a finite graph (`main.tex:128`, Eq. 5). -/
@[nolint defsWithUnderscore]
noncomputable def uniformDistribution (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ (Fintype.card V : ℝ)⁻¹

section ProbabilityAndWalksCont

variable {V : Type*} [Fintype V]

@[simp]
theorem uniformDistribution_apply (v : V) :
    uniformDistribution V v = (Fintype.card V : ℝ)⁻¹ := by
  rfl

/-- The uniform distribution on a nonempty finite vertex set is a valid probability distribution. -/
theorem isProbDist_uniformDistribution [Nonempty V] :
    IsProbDist (uniformDistribution V) := by
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [uniformDistribution, sum_const, card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel₀ hpos

/-- Continuous-time random walk (CTRW) evolution $\vec{p}(t) = e^{-t L}\vec{p}(0)$ solving
$\frac{d}{dt}\vec{p}(t) = -L\vec{p}(t)$ (`main.tex:95-97`, Eq. 2). -/
@[nolint defsWithUnderscore]
noncomputable def ctrwEvolution [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℝ) (p₀ : V → ℝ) : V → ℝ :=
  NormedSpace.exp ((-t) • G.lapMatrix ℝ) *ᵥ p₀

/-- Continuous-time quantum walk (CTQW) evolution operator $U(t) = e^{-i t H}$ in units
$\hbar = 1$ (`main.tex:103-106`, Eq. 3). -/
@[nolint defsWithUnderscore]
noncomputable def ctqwOperator [DecidableEq V] (H : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

/-- Continuous-time quantum walk state $|\psi(t)\rangle = e^{-i t H}|\psi(0)\rangle$
(`main.tex:103-106`, Eq. 3). -/
@[nolint defsWithUnderscore]
noncomputable def ctqwState [DecidableEq V] (H : Matrix V V ℂ) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  (EuclideanSpace.equiv V ℂ).symm (ctqwOperator H t *ᵥ ψ₀.ofLp)

@[simp]
theorem ctqwState_ofLp [DecidableEq V] (H : Matrix V V ℂ) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ V) :
    (ctqwState H t ψ₀).ofLp = ctqwOperator H t *ᵥ ψ₀.ofLp := by
  rfl

/-- Evaluation of `ctrwEvolution` in terms of the matrix exponential of the graph Laplacian. -/
theorem ctrwEvolution_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℝ) (p₀ : V → ℝ) :
    ctrwEvolution G t p₀ = NormedSpace.exp ((-t) • G.lapMatrix ℝ) *ᵥ p₀ := by
  rfl

/-- Evaluation of `ctqwOperator` in terms of the matrix exponential. -/
theorem ctqwOperator_eq [DecidableEq V] (H : Matrix V V ℂ) (t : ℝ) :
    ctqwOperator H t = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  rfl

end ProbabilityAndWalksCont

section Superoperators

variable {ι α : Type*}

/-- Matrix commutator $[\alpha, \beta] = \alpha \beta - \beta \alpha$ (`main.tex:119`). -/
@[nolint defsWithUnderscore]
def commutator [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- Matrix anticommutator $\{\alpha, \beta\} = \alpha \beta + \beta \alpha$ (`main.tex:119`). -/
@[nolint defsWithUnderscore]
def anticommutator [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B + B * A

/-- Expansion of `commutator A B` as `A * B - B * A`. -/
theorem commutator_eq [Fintype ι] (A B : Matrix ι ι ℂ) :
    commutator A B = A * B - B * A := by
  rfl

/-- Expansion of `anticommutator A B` as `A * B + B * A`. -/
theorem anticommutator_eq [Fintype ι] (A B : Matrix ι ι ℂ) :
    anticommutator A B = A * B + B * A := by
  rfl

/-- Unitary von Neumann superoperator $\mathcal{U}_H[\rho] = -i[H, \rho]$
(`main.tex:114-115`, Eq. 4). -/
@[nolint defsWithUnderscore]
def unitarySuperop [Fintype ι] (H : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := (-Complex.I) • commutator H ρ
  map_add' ρ σ := by
    simp only [commutator, Matrix.mul_add, Matrix.add_mul]
    rw [← smul_add]
    congr 1
    abel
  map_smul' c ρ := by
    simp only [commutator, Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]
    rw [smul_comm (-Complex.I) c (H * ρ), smul_comm (-Complex.I) c (ρ * H)]

/-- Evaluation of `unitarySuperop H ρ` as `-i (H ρ - ρ H)`. -/
theorem unitarySuperop_apply [Fintype ι] (H ρ : Matrix ι ι ℂ) :
    unitarySuperop H ρ = (-Complex.I) • (H * ρ - ρ * H) := by
  rfl

/-- Single Lindblad dissipator term
$\mathcal{D}_L[\rho] = L \rho L^\dagger - \frac{1}{2}\{L^\dagger L, \rho\}$
(`main.tex:114`, `152`, Eqs. 4 and 8). -/
@[nolint defsWithUnderscore]
noncomputable def lindbladTerm [Fintype ι] (L : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := L * ρ * Lᴴ - ((2 : ℂ)⁻¹) • anticommutator (Lᴴ * L) ρ
  map_add' ρ σ := by
    simp only [anticommutator, Matrix.mul_add, Matrix.add_mul]
    have h1 : (2 : ℂ)⁻¹ • (Lᴴ * L * ρ + Lᴴ * L * σ + (ρ * (Lᴴ * L) + σ * (Lᴴ * L))) =
        (2 : ℂ)⁻¹ • (Lᴴ * L * ρ + ρ * (Lᴴ * L)) +
          (2 : ℂ)⁻¹ • (Lᴴ * L * σ + σ * (Lᴴ * L)) := by
      rw [← smul_add]
      congr 1
      abel
    rw [h1]
    abel
  map_smul' c ρ := by
    simp only [anticommutator, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub,
      RingHom.id_apply]
    rw [smul_comm ((2 : ℂ)⁻¹) c (Lᴴ * L * ρ), smul_comm ((2 : ℂ)⁻¹) c (ρ * (Lᴴ * L))]

/-- Evaluation of a single Lindblad term `lindbladTerm L ρ`. -/
theorem lindbladTerm_apply [Fintype ι] (L ρ : Matrix ι ι ℂ) :
    lindbladTerm L ρ = L * ρ * Lᴴ - ((2 : ℂ)⁻¹) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)) := by
  rfl

/-- Summed Lindblad dissipator
$\mathcal{D}_{\mathcal{L}}[\rho] =
  \sum_a (L_a \rho L_a^\dagger - \frac{1}{2}\{L_a^\dagger L_a, \rho\})$
(`main.tex:114-115`, Eq. 4). -/
@[nolint defsWithUnderscore]
noncomputable def dissipatorSuperop [Fintype ι] [Fintype α] (L : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ a : α, lindbladTerm (L a)

/-- Evaluation of the summed Lindblad dissipator `dissipatorSuperop L ρ`. -/
theorem dissipatorSuperop_apply [Fintype ι] [Fintype α] (L : α → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    dissipatorSuperop L ρ = ∑ a : α, lindbladTerm (L a) ρ := by
  simp only [dissipatorSuperop, LinearMap.sum_apply]

/-- Standard GKSL (Gorini–Kossakowski–Sudarshan–Lindblad) generator
$-i[H, \rho] + \sum_a (L_a \rho L_a^\dagger - \frac{1}{2}\{L_a^\dagger L_a, \rho\})$. -/
@[nolint defsWithUnderscore]
noncomputable def gkslGenerator [Fintype ι] [Fintype α] (H : Matrix ι ι ℂ)
    (L : α → Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  unitarySuperop H + dissipatorSuperop L

/-- Evaluation of `gkslGenerator H L ρ`. -/
theorem gkslGenerator_apply [Fintype ι] [Fintype α] (H : Matrix ι ι ℂ)
    (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    gkslGenerator H L ρ = unitarySuperop H ρ + dissipatorSuperop L ρ := by
  rfl

/-- Weighted Quantum Stochastic Walk (QSW) Lindblad generator
$(1 - \omega)\mathcal{U}_H + \omega\mathcal{D}_{\mathcal{L}}$ (`main.tex:114-115`, Eq. 4). -/
@[nolint defsWithUnderscore]
noncomputable def qswGenerator [Fintype ι] [Fintype α] (H : Matrix ι ι ℂ)
    (L : α → Matrix ι ι ℂ) (ω : ℝ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ((1 - ω : ℝ) : ℂ) • unitarySuperop H + (ω : ℂ) • dissipatorSuperop L

/-- Evaluation of `qswGenerator H L ω ρ`. -/
theorem qswGenerator_apply [Fintype ι] [Fintype α] (H : Matrix ι ι ℂ)
    (L : α → Matrix ι ι ℂ) (ω : ℝ) (ρ : Matrix ι ι ℂ) :
    qswGenerator H L ω ρ =
      ((1 - ω : ℝ) : ℂ) • unitarySuperop H ρ + (ω : ℂ) • dissipatorSuperop L ρ := by
  rfl

/-- Vectorization (Liouville-space) linear equivalence
$\mathcal{B}[\mathcal{H}] \simeq \mathbb{C}^{\iota \times \iota}$ (`main.tex:161`, Footnote 2). -/
@[nolint defsWithUnderscore]
def liouvilleEquiv (ι : Type*) : Matrix ι ι ℂ ≃ₗ[ℂ] (ι × ι → ℂ) where
  toFun ρ p := ρ p.1 p.2
  invFun v i j := v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem liouvilleEquiv_apply (ρ : Matrix ι ι ℂ) (p : ι × ι) :
    liouvilleEquiv ι ρ p = ρ p.1 p.2 := by
  rfl

@[simp]
theorem liouvilleEquiv_symm_apply (v : ι × ι → ℂ) (i j : ι) :
    (liouvilleEquiv ι).symm v i j = v (i, j) := by
  rfl

/-- The Liouville-space matrix representation of a linear superoperator
$K : M_\iota(\mathbb{C}) \to M_\iota(\mathbb{C})$. -/
@[nolint defsWithUnderscore]
def superopMatrix [DecidableEq ι] (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q ↦ K (Matrix.single q.1 q.2 1) p.1 p.2

/-- Applying the Liouville matrix of a superoperator `K` to the vectorized matrix `ρ` recovers
the vectorized matrix `K ρ`. -/
theorem superopMatrix_mulVec [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    superopMatrix K *ᵥ liouvilleEquiv ι ρ = liouvilleEquiv ι (K ρ) := by
  ext ⟨i, j⟩
  have hdecomp : ρ = ∑ a : ι, ∑ b : ι, ρ a b • Matrix.single a b (1 : ℂ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single r
      (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp only [ha, false_and, ↓reduceIte, mul_zero]),
      Fintype.sum_eq_single s
      (fun b hb ↦ by
        simp only [hb, and_false, ↓reduceIte, mul_zero])]
    simp
  conv_rhs => rw [hdecomp]
  simp only [liouvilleEquiv_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mulVec, dotProduct, Fintype.sum_prod_type, superopMatrix]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- `superopMatrix` sends the identity superoperator to the identity matrix. -/
theorem superopMatrix_id [DecidableEq ι] :
    superopMatrix (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [superopMatrix, LinearMap.id_coe, id_eq, Matrix.single, Matrix.of_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2, eq_comm]

/-- `superopMatrix` is multiplicative with respect to superoperator composition. -/
theorem superopMatrix_comp [Fintype ι] [DecidableEq ι]
    (K₁ K₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superopMatrix (K₁ ∘ₗ K₂) = superopMatrix K₁ * superopMatrix K₂ := by
  ext ⟨i, j⟩ ⟨a, b⟩
  have h := congrFun (superopMatrix_mulVec K₁ (K₂ (Matrix.single a b 1))) (i, j)
  simpa only [superopMatrix, LinearMap.comp_apply, Matrix.mul_apply, mulVec, dotProduct,
    liouvilleEquiv_apply] using h.symm

/-- `superopMatrix` is additive. -/
theorem superopMatrix_add [DecidableEq ι]
    (K₁ K₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superopMatrix (K₁ + K₂) = superopMatrix K₁ + superopMatrix K₂ := by
  ext ⟨i, j⟩ ⟨a, b⟩
  rfl

/-- `superopMatrix` respects scalar multiplication. -/
theorem superopMatrix_smul [DecidableEq ι] (c : ℂ)
    (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    superopMatrix (c • K) = c • superopMatrix K := by
  ext ⟨i, j⟩ ⟨a, b⟩
  rfl

/-- One-parameter semigroup $e^{t K}$ of a linear superoperator $K$ on $M_\iota(\mathbb{C})$,
defined via the matrix exponential of its Liouville representation (`main.tex:111-118`). -/
@[nolint defsWithUnderscore]
noncomputable def lindbladSemigroup [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ :=
    (liouvilleEquiv ι).symm (NormedSpace.exp ((t : ℂ) • superopMatrix K) *ᵥ liouvilleEquiv ι ρ)
  map_add' ρ σ := by
    simp only [map_add, Matrix.mulVec_add]
  map_smul' c ρ := by
    simp only [map_smul, Matrix.mulVec_smul, RingHom.id_apply]

/-- Vectorized form of `lindbladSemigroup K t ρ`. -/
theorem liouvilleEquiv_lindbladSemigroup [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (t : ℝ) (ρ : Matrix ι ι ℂ) :
    liouvilleEquiv ι (lindbladSemigroup K t ρ) =
      NormedSpace.exp ((t : ℂ) • superopMatrix K) *ᵥ liouvilleEquiv ι ρ := by
  rfl

end Superoperators

section VertexEmbedding

variable {V : Type*}

/-- Embed a vertex-space operator on $V$ into the extended vertex-plus-sink space `Option V`
(`some v` for $v \in V$, `none` for the sink $\phi$), vanishing on the sink (`main.tex:161`,
Footnote 2). -/
@[nolint defsWithUnderscore]
def embedVertexOp (A : Matrix V V ℂ) : Matrix (Option V) (Option V) ℂ :=
  fun x y ↦
    match x, y with
    | some i, some j => A i j
    | _, _ => 0

@[simp]
theorem embedVertexOp_some_some (A : Matrix V V ℂ) (i j : V) :
    embedVertexOp A (some i) (some j) = A i j := by
  rfl

@[simp]
theorem embedVertexOp_none_left (A : Matrix V V ℂ) (y : Option V) :
    embedVertexOp A none y = 0 := by
  rfl

@[simp]
theorem embedVertexOp_none_right (A : Matrix V V ℂ) (x : Option V) :
    embedVertexOp A x none = 0 := by
  cases x <;> rfl

/-- Embedding preserves matrix multiplication. -/
theorem embedVertexOp_mul [Fintype V] (A B : Matrix V V ℂ) :
    embedVertexOp (A * B) = embedVertexOp A * embedVertexOp B := by
  ext x y
  cases x with
  | none => simp [Matrix.mul_apply]
  | some i =>
    cases y with
    | none => simp [Matrix.mul_apply]
    | some j => simp [Matrix.mul_apply, Fintype.sum_option]

/-- Embedding commutes with conjugate transpose. -/
theorem embedVertexOp_conjTranspose (A : Matrix V V ℂ) :
    (embedVertexOp A)ᴴ = embedVertexOp Aᴴ := by
  ext x y
  cases x <;> cases y <;> simp [conjTranspose_apply]

end VertexEmbedding

section UniformStates

/-- Uniform quantum superposition $|\psi(0)\rangle = \frac{1}{\sqrt{|V|}} \sum_{v \in V} |v\rangle$
over the vertices of a finite graph (`main.tex:140`, Eq. 7). -/
@[nolint defsWithUnderscore]
noncomputable def uniformSuperposition (V : Type*) [Fintype V] : EuclideanSpace ℂ V :=
  (EuclideanSpace.equiv V ℂ).symm (fun _ ↦ ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹)

@[simp]
theorem uniformSuperposition_ofLp {V : Type*} [Fintype V] (v : V) :
    (uniformSuperposition V).ofLp v = ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ := by
  rfl

/-- The uniform superposition has unit Euclidean norm on any nonempty finite vertex set. -/
theorem norm_uniformSuperposition {V : Type*} [Fintype V] [Nonempty V] :
    ‖uniformSuperposition V‖ = 1 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖uniformSuperposition V‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformSuperposition_ofLp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcard.le, sum_const,
      card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  nlinarith [norm_nonneg (uniformSuperposition V)]

/-- Initial pure state vector $|\psi(0)\rangle$ embedded into the extended vertex-plus-sink
Hilbert space (uniform on `some v`, zero on the sink `none`; `main.tex:161`). -/
@[nolint defsWithUnderscore]
noncomputable def sqwsInitialVec (V : Type*) [Fintype V] : EuclideanSpace ℂ (Option V) :=
  (EuclideanSpace.equiv (Option V) ℂ).symm fun x ↦
    match x with
    | none => 0
    | some _ => ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹

@[simp]
theorem sqwsInitialVec_ofLp_none {V : Type*} [Fintype V] :
    (sqwsInitialVec V).ofLp none = 0 := by
  rfl

@[simp]
theorem sqwsInitialVec_ofLp_some {V : Type*} [Fintype V] (v : V) :
    (sqwsInitialVec V).ofLp (some v) = ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ := by
  rfl

/-- The embedded SQWS initial vector has unit norm on any nonempty finite vertex set. -/
theorem norm_sqwsInitialVec {V : Type*} [Fintype V] [Nonempty V] :
    ‖sqwsInitialVec V‖ = 1 := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖sqwsInitialVec V‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [sqwsInitialVec_ofLp_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, sqwsInitialVec_ofLp_some, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcard.le, sum_const,
      card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  nlinarith [norm_nonneg (sqwsInitialVec V)]

/-- Initial SQWS density matrix $\rho(0) = |\psi(0)\rangle\langle\psi(0)|$ on `Option V`
(`main.tex:161`). -/
@[nolint defsWithUnderscore]
noncomputable def sqwsInitialState (V : Type*) [Fintype V] :
    Matrix (Option V) (Option V) ℂ :=
  Cslib.Quantum.pureState (sqwsInitialVec V)

/-- Entry formula for `sqwsInitialState V`. -/
theorem sqwsInitialState_eq_pureState {V : Type*} [Fintype V] :
    sqwsInitialState V = Cslib.Quantum.pureState (sqwsInitialVec V) := by
  rfl

end UniformStates

section SpatialSearchAndSQWS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Literal modified adjacency matrix $\hat{A}$ whose $m$-th column is replaced by the
$m$-th canonical basis vector $\vec{e}_m$ (`main.tex:126`). -/
@[nolint defsWithUnderscore]
def literalAbsorbingAdj (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) : Matrix V V ℝ :=
  fun i j ↦ if j = m then (if i = m then 1 else 0) else G.adjMatrix ℝ i j

omit [Fintype V] in
/-- Entry formula for `literalAbsorbingAdj`. -/
theorem literalAbsorbingAdj_apply (G : SimpleGraph V) [DecidableRel G.Adj] (m i j : V) :
    literalAbsorbingAdj G m i j =
      if j = m then (if i = m then 1 else 0) else G.adjMatrix ℝ i j := by
  rfl

/-- Unnormalized literal absorbing Laplacian $D - \hat{A}$ (`main.tex:126`). -/
@[nolint defsWithUnderscore]
def literalAbsorbingLaplacianUnnorm (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) :
    Matrix V V ℝ :=
  G.degMatrix ℝ - literalAbsorbingAdj G m

/-- Expansion of `literalAbsorbingLaplacianUnnorm G m` as `D - Â`. -/
theorem literalAbsorbingLaplacianUnnorm_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) :
    literalAbsorbingLaplacianUnnorm G m = G.degMatrix ℝ - literalAbsorbingAdj G m := by
  rfl

/-- Spectral ($\ell^2$ operator) norm $\|D - \hat{A}\|_2$ (`main.tex:126`). -/
@[nolint defsWithUnderscore]
noncomputable def literalAbsorbingLaplacianNorm (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (literalAbsorbingLaplacianUnnorm G m)‖

/-- Evaluation of `literalAbsorbingLaplacianNorm`. -/
theorem literalAbsorbingLaplacianNorm_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) :
    literalAbsorbingLaplacianNorm G m =
      ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (literalAbsorbingLaplacianUnnorm G m)‖ := by
  rfl

/-- Literal normalized absorbing Laplacian $\hat{L} = (D - \hat{A}) / \|D - \hat{A}\|_2$
(`main.tex:126`). -/
@[nolint defsWithUnderscore]
noncomputable def literalAbsorbingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) : Matrix V V ℝ :=
  (literalAbsorbingLaplacianNorm G m)⁻¹ • literalAbsorbingLaplacianUnnorm G m

/-- Expansion of `literalAbsorbingLaplacian`. -/
theorem literalAbsorbingLaplacian_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) :
    literalAbsorbingLaplacian G m =
      (literalAbsorbingLaplacianNorm G m)⁻¹ • literalAbsorbingLaplacianUnnorm G m := by
  rfl

/-- Exact probability-preserving absorbing Laplacian $L_{\mathrm{abs}}$ obtained from $L$ by
zeroing the $m$-th column so that the marked vertex $m$ is strictly absorbing. -/
@[nolint defsWithUnderscore]
def absorbingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) : Matrix V V ℝ :=
  fun i j ↦ if j = m then 0 else G.lapMatrix ℝ i j

/-- Entry formula for `absorbingLaplacian`. -/
theorem absorbingLaplacian_apply (G : SimpleGraph V) [DecidableRel G.Adj] (m i j : V) :
    absorbingLaplacian G m i j = if j = m then 0 else G.lapMatrix ℝ i j := by
  rfl

/-- Childs–Goldstone spatial search Hamiltonian $H_{m,\gamma} = L - \gamma |m\rangle\langle m|$
(`main.tex:136`, Eq. 6). -/
@[nolint defsWithUnderscore]
def searchHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) (γ : ℝ) :
    Matrix V V ℂ :=
  G.lapMatrix ℂ - (γ : ℂ) • Matrix.single m m 1

/-- Expansion of `searchHamiltonian G m γ`. -/
theorem searchHamiltonian_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) (γ : ℝ) :
    searchHamiltonian G m γ = G.lapMatrix ℂ - (γ : ℂ) • Matrix.single m m 1 := by
  rfl

/-- Normalized graph Laplacian $I - L / \lambda_{\max}$ used in numerical simulations
(`main.tex:138`, Footnote 1). -/
@[nolint defsWithUnderscore]
noncomputable def normalizedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (lamMax : ℝ) : Matrix V V ℝ :=
  1 - lamMax⁻¹ • G.lapMatrix ℝ

/-- Expansion of `normalizedLaplacian G lamMax`. -/
theorem normalizedLaplacian_eq (G : SimpleGraph V) [DecidableRel G.Adj] (lamMax : ℝ) :
    normalizedLaplacian G lamMax = 1 - lamMax⁻¹ • G.lapMatrix ℝ := by
  rfl

/-- Continuous-time quantum walk search success probability
$|\langle m | e^{-i t H_{m,\gamma}} | \psi(0) \rangle|^2$ (`main.tex:142`). -/
@[nolint defsWithUnderscore]
noncomputable def ctqwSearchProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (γ t : ℝ) : ℝ :=
  ‖(ctqwState (searchHamiltonian G m γ) t (uniformSuperposition V)).ofLp m‖ ^ 2

/-- Evaluation of `ctqwSearchProb`. -/
theorem ctqwSearchProb_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) (γ t : ℝ) :
    ctqwSearchProb G m γ t =
      ‖(ctqwState (searchHamiltonian G m γ) t (uniformSuperposition V)).ofLp m‖ ^ 2 := by
  rfl

end SpatialSearchAndSQWS

section SinkOperators

/-- Projector $|\phi\rangle\langle\phi|$ onto the extra sink vertex `none` (`main.tex:165`). -/
@[nolint defsWithUnderscore]
def sinkProjector (V : Type*) [DecidableEq V] : Matrix (Option V) (Option V) ℂ :=
  Matrix.single none none 1

/-- Expansion of `sinkProjector V`. -/
theorem sinkProjector_eq {V : Type*} [DecidableEq V] :
    sinkProjector V = Matrix.single none none (1 : ℂ) := by
  rfl

/-- Projector $|m\rangle\langle m|$ onto the marked vertex `some m` (`main.tex:152`, `367`). -/
@[nolint defsWithUnderscore]
def markedProjector (V : Type*) [DecidableEq V] (m : V) : Matrix (Option V) (Option V) ℂ :=
  Matrix.single (some m) (some m) 1

/-- Expansion of `markedProjector V m`. -/
theorem markedProjector_eq {V : Type*} [DecidableEq V] (m : V) :
    markedProjector V m = Matrix.single (some m) (some m) (1 : ℂ) := by
  rfl

/-- Irreversible transition operator $|\phi\rangle\langle m|$ from the marked vertex $m$ to the
sink $\phi$ (`main.tex:152`, Eq. 8). -/
@[nolint defsWithUnderscore]
def sinkJumpOp (V : Type*) [DecidableEq V] (m : V) : Matrix (Option V) (Option V) ℂ :=
  Matrix.single none (some m) 1

/-- Expansion of `sinkJumpOp V m`. -/
theorem sinkJumpOp_eq {V : Type*} [DecidableEq V] (m : V) :
    sinkJumpOp V m = Matrix.single none (some m) (1 : ℂ) := by
  rfl

/-- Sink Lindblad superoperator
$\mathcal{L}_{\phi,m}[\rho] = |\phi\rangle\langle m|\rho|m\rangle\langle\phi|
  - \frac{1}{2}\{|m\rangle\langle m|, \rho\}$ (`main.tex:152`, Eq. 8). -/
@[nolint defsWithUnderscore]
noncomputable def sinkSuperop (V : Type*) [Fintype V] [DecidableEq V] (m : V) :
    Matrix (Option V) (Option V) ℂ →ₗ[ℂ] Matrix (Option V) (Option V) ℂ :=
  lindbladTerm (sinkJumpOp V m)

/-- Evaluation of `sinkSuperop V m`. -/
theorem sinkSuperop_eq {V : Type*} [Fintype V] [DecidableEq V] (m : V) :
    sinkSuperop V m = lindbladTerm (sinkJumpOp V m) := by
  rfl

end SinkOperators

section SQWSDynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Classical search Lindblad jump operators
$\mathcal{L}_{ij} = -(\mathrm{rate}\cdot(D - \hat{A})_{ij})|i\rangle\langle j|$
embedded on `Option V` (`main.tex:161`). When `rate = sqwsLiteralRate G m`, this equals
$-\hat{L}_{ij} |i\rangle\langle j|$ verbatim. -/
@[nolint defsWithUnderscore]
noncomputable def sqwsJumpOp (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) (rate : ℝ)
    (p : V × V) : Matrix (Option V) (Option V) ℂ :=
  ((-(rate * literalAbsorbingLaplacianUnnorm G m p.1 p.2) : ℝ) : ℂ) •
    Matrix.single (some p.1) (some p.2) 1

/-- Expansion of `sqwsJumpOp`. -/
theorem sqwsJumpOp_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) (rate : ℝ) (p : V × V) :
    sqwsJumpOp G m rate p =
      ((-(rate * literalAbsorbingLaplacianUnnorm G m p.1 p.2) : ℝ) : ℂ) •
        Matrix.single (some p.1) (some p.2) 1 := by
  rfl

/-- The paper's literal normalization rate $\|D - \hat{A}\|_2^{-1}$ (`main.tex:126`, `161`). -/
@[nolint defsWithUnderscore]
noncomputable def sqwsLiteralRate (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) : ℝ :=
  (literalAbsorbingLaplacianNorm G m)⁻¹

/-- Evaluation of `sqwsLiteralRate`. -/
theorem sqwsLiteralRate_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) :
    sqwsLiteralRate G m = (literalAbsorbingLaplacianNorm G m)⁻¹ := by
  rfl

/-- Total Stochastic Quantum Walk Search (SQWS) Lindblad generator
$\mathcal{E} = (1 - \omega)\mathcal{U}_{H_{m,\gamma}}
  + \omega\mathcal{D}_{\mathcal{L}} + \Gamma\mathcal{L}_{\phi,m}$ (`main.tex:157-158`, Eq. 9). -/
@[nolint defsWithUnderscore]
noncomputable def sqwsGenerator (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ : ℝ) :
    Matrix (Option V) (Option V) ℂ →ₗ[ℂ] Matrix (Option V) (Option V) ℂ :=
  qswGenerator (embedVertexOp (searchHamiltonian G m γ)) (sqwsJumpOp G m rate) ω +
    (Γ : ℂ) • sinkSuperop V m

/-- Expansion of `sqwsGenerator`. -/
theorem sqwsGenerator_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) (rate ω γ Γ : ℝ) :
    sqwsGenerator G m rate ω γ Γ =
      qswGenerator (embedVertexOp (searchHamiltonian G m γ)) (sqwsJumpOp G m rate) ω +
        (Γ : ℂ) • sinkSuperop V m := by
  rfl

/-- Evolved SQWS density matrix $\rho(t) = e^{t \mathcal{E}}[\rho(0)]$ (`main.tex:157-161`,
Eq. 9). -/
@[nolint defsWithUnderscore]
noncomputable def sqwsState (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ t : ℝ) : Matrix (Option V) (Option V) ℂ :=
  lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) t (sqwsInitialState V)

/-- Expansion of `sqwsState`. -/
theorem sqwsState_eq (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) (rate ω γ Γ t : ℝ) :
    sqwsState G m rate ω γ Γ t =
      lindbladSemigroup (sqwsGenerator G m rate ω γ Γ) t (sqwsInitialState V) := by
  rfl

/-- Sink population $\mathrm{Re}\,\mathrm{Tr}(\rho |\phi\rangle\langle\phi|)$ (`main.tex:165`). -/
@[nolint defsWithUnderscore]
def sinkPop (ρ : Matrix (Option V) (Option V) ℂ) : ℝ :=
  (ρ * sinkProjector V).trace.re

/-- The sink population equals the real part of the `(none, none)` entry of `ρ`. -/
theorem sinkPop_eq_re_entry (ρ : Matrix (Option V) (Option V) ℂ) :
    sinkPop ρ = (ρ none none).re := by
  unfold sinkPop sinkProjector
  rw [Matrix.trace]
  rw [Fintype.sum_eq_single (none : Option V)]
  · simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  · intro x hx
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hne : none ≠ x := hx.symm
      simp [hne]

/-- Marked-vertex population $\mathrm{Re}\,\mathrm{Tr}(\rho |m\rangle\langle m|)$
(`main.tex:367`). -/
@[nolint defsWithUnderscore]
def markedPop (m : V) (ρ : Matrix (Option V) (Option V) ℂ) : ℝ :=
  (ρ * markedProjector V m).trace.re

/-- The marked-vertex population equals the real part of the `(some m, some m)` entry of `ρ`. -/
theorem markedPop_eq_re_entry (m : V) (ρ : Matrix (Option V) (Option V) ℂ) :
    markedPop m ρ = (ρ (some m) (some m)).re := by
  unfold markedPop markedProjector
  rw [Matrix.trace]
  rw [Fintype.sum_eq_single (some m)]
  · simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  · intro x hx
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hne : some m ≠ x := hx.symm
      simp [hne]

/-- Transfer efficiency to the sink vertex
$E(\omega, \gamma, t) = \frac{1}{t}\int_0^t \mathrm{Tr}(\rho(\tau)|\phi\rangle\langle\phi|)\,d\tau$
(`main.tex:165`, Eq. 10). -/
@[nolint defsWithUnderscore]
noncomputable def transferEfficiency (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ t : ℝ) : ℝ :=
  t⁻¹ * ∫ τ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ τ)

/-- Expansion of `transferEfficiency`. -/
theorem transferEfficiency_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ Γ t : ℝ) :
    transferEfficiency G m rate ω γ Γ t =
      t⁻¹ * ∫ τ in (0 : ℝ)..t, sinkPop (sqwsState G m rate ω γ Γ τ) := by
  rfl

/-- Success probability on the marked vertex in the no-sink ($\Gamma = 0$) regime:
$P(\omega, \gamma, t) = \mathrm{Tr}(\rho(t)|m\rangle\langle m|)$ (`main.tex:365-369`, Eq. 13). -/
@[nolint defsWithUnderscore]
noncomputable def noSinkSuccessProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ t : ℝ) : ℝ :=
  markedPop m (sqwsState G m rate ω γ 0 t)

/-- Expansion of `noSinkSuccessProb`. -/
theorem noSinkSuccessProb_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (rate ω γ t : ℝ) :
    noSinkSuccessProb G m rate ω γ t = markedPop m (sqwsState G m rate ω γ 0 t) := by
  rfl

end SQWSDynamics

section CoherenceAndGraphMetrics

/-- $\ell_1$-norm coherence $C_{\ell_1}(\rho) = \sum_{i \neq j} |\rho_{ij}|$
(`main.tex:302`, Eq. 12). -/
@[nolint defsWithUnderscore]
noncomputable def l1Coherence {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if i ≠ j then ‖ρ i j‖ else 0

/-- Expansion of `l1Coherence`. -/
theorem l1Coherence_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    l1Coherence ρ = ∑ i : ι, ∑ j : ι, if i ≠ j then ‖ρ i j‖ else 0 := by
  rfl

/-- Global density $\frac{2|E|}{|V|(|V|-1)}$ of a finite simple graph (`main.tex:244`, Table 1). -/
@[nolint defsWithUnderscore]
noncomputable def graphDensity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Expansion of `graphDensity`. -/
theorem graphDensity_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphDensity G =
      (2 * (G.edgeFinset.card : ℝ)) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rfl

/-- Normalized degree centrality $\frac{\deg(v)}{|V| - 1}$ of a vertex $v$ in a finite simple
graph (`main.tex:244`, Table 1). -/
@[nolint defsWithUnderscore]
noncomputable def normalizedDegreeCentrality {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℝ :=
  (G.degree v : ℝ) / ((Fintype.card V : ℝ) - 1)

/-- Expansion of `normalizedDegreeCentrality`. -/
theorem normalizedDegreeCentrality_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    normalizedDegreeCentrality G v = (G.degree v : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  rfl

/-- Vertex-transitivity of a simple graph: for every pair of vertices $u, v$, there exists a graph
automorphism mapping $u$ to $v$ (`main.tex:238`, `244`). -/
@[nolint defsWithUnderscore]
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- Characterization of `IsVertexTransitive`. -/
theorem isVertexTransitive_iff {V : Type*} {G : SimpleGraph V} :
    IsVertexTransitive G ↔ ∀ u v : V, ∃ φ : G ≃g G, φ u = v := by
  rfl

end CoherenceAndGraphMetrics

end Papers.arxiv_2503_01762
