module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moysey Brio, Jean-Guy Caputo, "Numerical
   analysis of scattering on combinatorial graphs", arXiv:2508.20781 (v1),
   https://arxiv.org/abs/2508.20781v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2508_20781.WaveDispersion

/-!
# Scattering Formalism for Combinatorial Graphs with Leads

This module formalizes the lead coupling matrices, decomposed graph Helmholtz operator, block
scattering linear system, scattering matrix `S`, unitarity, energy conservation, reciprocity,
zero-frequency constant mode, and impedance rescaling from Moysey Brio and Jean-Guy Caputo,
"Numerical analysis of scattering on combinatorial graphs" (`arXiv:2508.20781v1`).

## Main declarations

- `Papers.arxiv_2508_20781.leadMatrix`, `Papers.arxiv_2508_20781.leadDegreeMatrix`,
  `Papers.arxiv_2508_20781.internalLap`, `Papers.arxiv_2508_20781.internalHelmholtz`,
  `Papers.arxiv_2508_20781.interiorMatrix`: lead incidence, lead degree, and internal graph
  Helmholtz matrices.
- `Papers.arxiv_2508_20781.SatisfiesCoupledSystem`,
  `Papers.arxiv_2508_20781.scatteringBlockMatrix`,
  `Papers.arxiv_2508_20781.scatteringBlockRhs`,
  `Papers.arxiv_2508_20781.coupledSystem_iff_scatSys`: equivalence between the coupled
  graph-lead Helmholtz equations and the block linear system.
- `Papers.arxiv_2508_20781.couplingResolvent`, `Papers.arxiv_2508_20781.scatteringDenom`,
  `Papers.arxiv_2508_20781.scatteringMatrix`: the scattering matrix `S`, invertibility of `H`
  on `(0, 2)`, unitarity (`scatteringMatrix_mem_unitaryGroup`), energy conservation
  (`scatteringMatrix_energy_conservation`), and reciprocity (`scatteringMatrix_isSymm`).
- `Papers.arxiv_2508_20781.kZero_constant_solution`,
  `Papers.arxiv_2508_20781.scatSys_impedance_rescaling`: `k = 0` constant solution and
  impedance-rescaled scattering system.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open scoped Matrix

/-! ## Lead and Laplacian Matrices -/

/-- Lead attachment incidence matrix `W : Matrix V L ℝ` with `W i l = 1` iff `i = attach l`. -/
def leadMatrix {V L : Type*} [DecidableEq V] (attach : L → V) : Matrix V L ℝ :=
  Matrix.of fun i l ↦ if i = attach l then 1 else 0

/-- Definitional unfolding of `leadMatrix`. -/
theorem leadMatrix_def {V L : Type*} [DecidableEq V] (attach : L → V) :
    leadMatrix attach = Matrix.of fun i l ↦ if i = attach l then 1 else 0 := by rfl

/-- Entrywise evaluation of `leadMatrix`. -/
@[simp]
theorem leadMatrix_apply {V L : Type*} [DecidableEq V] (attach : L → V) (i : V) (l : L) :
    leadMatrix attach i l = if i = attach l then 1 else 0 := by rfl

/-- Action of `(leadMatrix attach)ᵀ` on a complex vertex wavefunction picks out `φ (attach l)`. -/
@[simp]
theorem leadMatrix_transpose_mulVec {V L : Type*} [Fintype V] [DecidableEq V]
    (attach : L → V) (φ : V → ℂ) (l : L) :
    ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ) l = φ (attach l) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    leadMatrix_apply]
  rw [Finset.sum_eq_single (attach l)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Entrywise evaluation of `(leadMatrix attach).map Complex.ofReal *ᵥ ψ`. -/
@[simp]
theorem leadMatrix_mulVec_apply {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (ψ : L → ℂ) (i : V) :
    ((leadMatrix attach).map Complex.ofReal *ᵥ ψ) i =
      ∑ l : L, if i = attach l then ψ l else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, leadMatrix_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

/-- Orthogonality `Wᵀ * W = 1` when each lead attaches to a distinct vertex. -/
theorem leadMatrix_transpose_mul_self {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {attach : L → V} (hAttach : Function.Injective attach) :
    (leadMatrix attach)ᵀ * leadMatrix attach = 1 := by
  ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, leadMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (attach l₁)]
  · simp [hAttach.eq_iff]
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Diagonal lead-degree matrix `D̃ = W * Wᵀ`. -/
def leadDegreeMatrix {V L : Type*} [Fintype L] [DecidableEq V] (attach : L → V) :
    Matrix V V ℝ :=
  leadMatrix attach * (leadMatrix attach)ᵀ

/-- Definitional unfolding of `leadDegreeMatrix`. -/
theorem leadDegreeMatrix_def {V L : Type*} [Fintype L] [DecidableEq V] (attach : L → V) :
    leadDegreeMatrix attach = leadMatrix attach * (leadMatrix attach)ᵀ := by rfl

/-- Symmetry of `leadDegreeMatrix`. -/
theorem isSymm_leadDegreeMatrix {V L : Type*} [Fintype L] [DecidableEq V] (attach : L → V) :
    (leadDegreeMatrix attach).IsSymm := by
  rw [leadDegreeMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For an injective lead attachment, `leadDegreeMatrix` is the diagonal indicator of attached
vertices. -/
theorem leadDegreeMatrix_eq_diagonal {V L : Type*} [Fintype L] [DecidableEq V]
    {attach : L → V} (hAttach : Function.Injective attach) :
    leadDegreeMatrix attach =
      Matrix.diagonal (fun i : V ↦ if ∃ l : L, i = attach l then (1 : ℝ) else 0) := by
  ext i j
  rw [leadDegreeMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.transpose_apply, leadMatrix_apply]
    by_cases hex : ∃ l : L, i = attach l
    · obtain ⟨l₀, hl₀⟩ := hex
      have hex' : ∃ l : L, i = attach l := ⟨l₀, hl₀⟩
      simp only [hex', ↓reduceIte]
      rw [Finset.sum_eq_single l₀]
      · simp [hl₀]
      · intro l _ hl
        have hne : i ≠ attach l := fun h ↦ hl (hAttach (hl₀.symm.trans h)).symm
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · simp only [hex, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : i ≠ attach l := fun h ↦ hex ⟨l, h⟩
      simp [hne]
  · simp only [hij, ↓reduceIte, Matrix.transpose_apply, leadMatrix_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hi : i = attach l
    · have hj : j ≠ attach l := fun h ↦ hij (hi.trans h.symm)
      simp [hi, hj]
    · simp [hi]

/-- Action of `leadDegreeMatrix` on the constant-one vertex vector equals `W *ᵥ 1`. -/
theorem leadDegreeMatrix_mulVec_one {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (attach : L → V) :
    leadDegreeMatrix attach *ᵥ (1 : V → ℝ) = leadMatrix attach *ᵥ (1 : L → ℝ) := by
  rw [leadDegreeMatrix_def, ← Matrix.mulVec_mulVec]
  congr 1
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, leadMatrix_apply, Pi.one_apply,
    mul_one]
  rw [Finset.sum_eq_single (attach l)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Internal graph Laplacian `L₀ = -G.lapMatrix ℝ = -D⁰ + A⁰`. -/
def internalLap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  -(G.lapMatrix ℝ)

/-- Definitional unfolding of `internalLap`. -/
theorem internalLap_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    internalLap G = -(G.lapMatrix ℝ) := by rfl

/-- Symmetry of `internalLap`. -/
theorem isSymm_internalLap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (internalLap G).IsSymm := by
  rw [internalLap_def]
  exact (SimpleGraph.isSymm_lapMatrix ℝ G).neg

/-- Constant vectors lie in the kernel of `internalLap`. -/
theorem internalLap_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    internalLap G *ᵥ (1 : V → ℝ) = 0 := by
  rw [internalLap_def, Matrix.neg_mulVec, SimpleGraph.lapMatrix_mulVec_one_eq_zero, neg_zero]

/-- Internal Helmholtz operator `v^2 L₀ - D̃ + k^2 I` on the graph vertices. -/
def internalHelmholtz {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) : Matrix V V ℝ :=
  (v ^ 2) • internalLap G - leadDegreeMatrix attach + (k ^ 2) • 1

/-- Definitional unfolding of `internalHelmholtz`. -/
theorem internalHelmholtz_def {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    internalHelmholtz G attach v k =
      (v ^ 2) • internalLap G - leadDegreeMatrix attach + (k ^ 2) • 1 := by rfl

/-- Symmetry of `internalHelmholtz`. -/
theorem isSymm_internalHelmholtz {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    (internalHelmholtz G attach v k).IsSymm := by
  rw [internalHelmholtz_def]
  exact (((isSymm_internalLap G).smul _).sub (isSymm_leadDegreeMatrix attach)).add
    ((Matrix.isSymm_one).smul _)

/-- Interior matrix `F = -(v^2 L₀ - D̃ + k^2 I)`. -/
def interiorMatrix {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) : Matrix V V ℝ :=
  -(internalHelmholtz G attach v k)

/-- Definitional unfolding of `interiorMatrix`. -/
theorem interiorMatrix_def {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    interiorMatrix G attach v k = -(internalHelmholtz G attach v k) := by rfl

/-- Symmetry of `interiorMatrix`. -/
theorem isSymm_interiorMatrix {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    (interiorMatrix G attach v k).IsSymm := by
  rw [interiorMatrix_def]
  exact (isSymm_internalHelmholtz G attach v k).neg

/-- A real symmetric matrix becomes Hermitian when embedded into `ℂ`. -/
private theorem isHermitian_map_ofReal {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hA.eq j) i).symm

/-- Mapping real matrix multiplication to `ℂ` commutes with multiplication. -/
private theorem map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Mapping a real matrix to `ℂ` commutes with applying `*ᵥ 1`. -/
private theorem map_ofReal_mulVec_one {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    M.map Complex.ofReal *ᵥ (1 : n → ℂ) = fun i ↦ ((M *ᵥ (1 : n → ℝ)) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Complexification of `interiorMatrix` is Hermitian. -/
theorem interiorMatrix_isHermitian_complex {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    ((interiorMatrix G attach v k).map Complex.ofReal).IsHermitian :=
  isHermitian_map_ofReal (isSymm_interiorMatrix G attach v k)

/-! ## Coupled System and Block System `scatSys` -/

/-- Coupled interior and lead-interface Helmholtz equations for incident `a`, reflected `b`, and
interior wavefunction `φ`. -/
def SatisfiesCoupledSystem {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (a b : L → ℂ) (φ : V → ℂ) : Prop :=
  (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
      (leadMatrix attach).map Complex.ofReal *ᵥ leadPsi0 a b = 0 ∧
    (-2 : ℂ) • leadPsi0 a b + leadPsi1 (dispersionAlpha k) a b +
      (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ +
      ((k : ℂ) ^ 2) • leadPsi0 a b = 0

/-- Equivalence expanding `SatisfiesCoupledSystem`. -/
theorem satisfiesCoupledSystem_iff {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (a b : L → ℂ) (φ : V → ℂ) :
    SatisfiesCoupledSystem G attach v k a b φ ↔
      (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
          (leadMatrix attach).map Complex.ofReal *ᵥ leadPsi0 a b = 0 ∧
        (-2 : ℂ) • leadPsi0 a b + leadPsi1 (dispersionAlpha k) a b +
          (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ +
          ((k : ℂ) ^ 2) • leadPsi0 a b = 0 := by rfl

/-- Block matrix for the scattering linear system `scatSys`. -/
noncomputable def scatteringBlockMatrix {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    Matrix (V ⊕ L) (V ⊕ L) ℂ :=
  Matrix.fromBlocks
    ((internalHelmholtz G attach v k).map Complex.ofReal)
    ((leadMatrix attach).map Complex.ofReal)
    ((leadMatrix attach)ᵀ.map Complex.ofReal)
    ((-Complex.exp (-Complex.I * dispersionAlpha k)) • (1 : Matrix L L ℂ))

/-- Definitional unfolding of `scatteringBlockMatrix`. -/
theorem scatteringBlockMatrix_def {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    scatteringBlockMatrix G attach v k =
      Matrix.fromBlocks
        ((internalHelmholtz G attach v k).map Complex.ofReal)
        ((leadMatrix attach).map Complex.ofReal)
        ((leadMatrix attach)ᵀ.map Complex.ofReal)
        ((-Complex.exp (-Complex.I * dispersionAlpha k)) • (1 : Matrix L L ℂ)) := by rfl

/-- Block action of `scatteringBlockMatrix` on `Sum.elim φ b`. -/
@[simp]
theorem scatteringBlockMatrix_mulVec {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (φ : V → ℂ) (b : L → ℂ) :
    scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b =
      Sum.elim
        ((internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
          (leadMatrix attach).map Complex.ofReal *ᵥ b)
        ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ -
          Complex.exp (-Complex.I * dispersionAlpha k) • b) := by
  rw [scatteringBlockMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg]

/-- Right-hand side vector of the block scattering linear system `scatSys`. -/
noncomputable def scatteringBlockRhs {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) : V ⊕ L → ℂ :=
  Sum.elim
    (-((leadMatrix attach).map Complex.ofReal *ᵥ a))
    (Complex.exp (Complex.I * dispersionAlpha k) • a)

/-- Definitional unfolding of `scatteringBlockRhs`. -/
theorem scatteringBlockRhs_def {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) :
    scatteringBlockRhs attach k a =
      Sum.elim
        (-((leadMatrix attach).map Complex.ofReal *ᵥ a))
        (Complex.exp (Complex.I * dispersionAlpha k) • a) := by rfl

/-- Interior component of `scatteringBlockRhs`. -/
@[simp]
theorem scatteringBlockRhs_inl {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) (i : V) :
    scatteringBlockRhs attach k a (Sum.inl i) =
      -(∑ l : L, if i = attach l then a l else 0) := by
  simp [scatteringBlockRhs_def]

/-- Lead component of `scatteringBlockRhs`. -/
@[simp]
theorem scatteringBlockRhs_inr {V L : Type*} [Fintype L] [DecidableEq V]
    (attach : L → V) (k : ℝ) (a : L → ℂ) (l : L) :
    scatteringBlockRhs attach k a (Sum.inr l) =
      Complex.exp (Complex.I * dispersionAlpha k) * a l := by rfl

/-- Equivalence between the coupled Helmholtz system and the block matrix system `scatSys` on
the propagating band `k ∈ [0, 2]`. -/
theorem coupledSystem_iff_scatSys {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ) {k : ℝ}
    (hk : k ∈ Set.Icc 0 2) (a b : L → ℂ) (φ : V → ℂ) :
    SatisfiesCoupledSystem G attach v k a b φ ↔
      scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b = scatteringBlockRhs attach k a := by
  rw [satisfiesCoupledSystem_iff, scatteringBlockMatrix_mulVec, scatteringBlockRhs_def]
  have hdisp : Complex.exp (Complex.I * dispersionAlpha k) +
      Complex.exp (-Complex.I * dispersionAlpha k) = 2 - (k : ℂ) ^ 2 :=
    cexp_dispersionAlpha_add_neg hk.1 hk.2
  have hSum : ∀ (u₁ u₂ : V → ℂ) (v₁ v₂ : L → ℂ),
      Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, funext fun l ↦ ?_⟩
      · exact congrFun h (Sum.inl i)
      · exact congrFun h (Sum.inr l)
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hSum]
  refine and_congr ?_ ?_
  · rw [leadPsi0_def, Matrix.mulVec_add]
    constructor
    · intro h
      exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_left_comm, add_comm] using h)
    · intro h
      calc
        (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
            ((leadMatrix attach).map Complex.ofReal *ᵥ a +
              (leadMatrix attach).map Complex.ofReal *ᵥ b)
            = ((internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
                (leadMatrix attach).map Complex.ofReal *ᵥ b) +
              (leadMatrix attach).map Complex.ofReal *ᵥ a := by abel
        _ = 0 := by rw [h, neg_add_cancel]
  · have heq :
        (-2 : ℂ) • leadPsi0 a b + leadPsi1 (dispersionAlpha k) a b +
            (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ +
            ((k : ℂ) ^ 2) • leadPsi0 a b =
          ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ -
              Complex.exp (-Complex.I * dispersionAlpha k) • b) -
            Complex.exp (Complex.I * dispersionAlpha k) • a := by
      ext l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, leadPsi0_apply,
        leadPsi1_apply]
      have h1 : Complex.exp (Complex.I * dispersionAlpha k) =
          2 - (k : ℂ) ^ 2 - Complex.exp (-Complex.I * dispersionAlpha k) :=
        eq_sub_of_add_eq hdisp
      rw [h1]
      ring
    rw [heq, sub_eq_zero]

/-! ## Scattering Matrix, Unitarity, Energy Conservation, and Reciprocity -/

/-- Lead coupling resolvent `Wᵀ F⁻¹ W` over `ℂ`. -/
noncomputable def couplingResolvent {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) : Matrix L L ℂ :=
  ((leadMatrix attach)ᵀ * (interiorMatrix G attach v k)⁻¹ * leadMatrix attach).map Complex.ofReal

/-- Definitional unfolding of `couplingResolvent`. -/
theorem couplingResolvent_def {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    couplingResolvent G attach v k =
      ((leadMatrix attach)ᵀ * (interiorMatrix G attach v k)⁻¹ * leadMatrix attach).map
        Complex.ofReal := by rfl

/-- Underlying real symmetry of `Wᵀ F⁻¹ W`. -/
private theorem couplingResolvent_real_isSymm {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    ((leadMatrix attach)ᵀ * (interiorMatrix G attach v k)⁻¹ * leadMatrix attach).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, (isSymm_interiorMatrix G attach v k).eq, Matrix.mul_assoc]

/-- Symmetry of `couplingResolvent`. -/
theorem couplingResolvent_isSymm {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    (couplingResolvent G attach v k).IsSymm := by
  rw [couplingResolvent_def]
  exact (couplingResolvent_real_isSymm G attach v k).map Complex.ofReal

/-- `couplingResolvent` is Hermitian. -/
theorem couplingResolvent_isHermitian {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    (couplingResolvent G attach v k).IsHermitian := by
  rw [couplingResolvent_def]
  exact isHermitian_map_ofReal (couplingResolvent_real_isSymm G attach v k)

/-- Denominator matrix `H = e^{-i α(k)} I - Wᵀ F⁻¹ W` in the scattering equation. -/
noncomputable def scatteringDenom {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) : Matrix L L ℂ :=
  Complex.exp (-Complex.I * dispersionAlpha k) • (1 : Matrix L L ℂ) -
    couplingResolvent G attach v k

/-- Definitional unfolding of `scatteringDenom`. -/
theorem scatteringDenom_def {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    scatteringDenom G attach v k =
      Complex.exp (-Complex.I * dispersionAlpha k) • (1 : Matrix L L ℂ) -
        couplingResolvent G attach v k := by rfl

/-- Conjugate transpose of `scatteringDenom` equals `e^{i α(k)} I - Wᵀ F⁻¹ W`. -/
theorem scatteringDenom_conjTranspose_eq {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    (scatteringDenom G attach v k)ᴴ =
      Complex.exp (Complex.I * dispersionAlpha k) • (1 : Matrix L L ℂ) -
        couplingResolvent G attach v k := by
  rw [scatteringDenom_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (couplingResolvent_isHermitian G attach v k).eq]
  congr 2
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

/-- `scatteringDenom` commutes with its conjugate transpose (`H` is normal). -/
theorem commute_scatteringDenom_conjTranspose {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    Commute (scatteringDenom G attach v k) (scatteringDenom G attach v k)ᴴ := by
  rw [Commute, SemiconjBy, scatteringDenom_conjTranspose_eq, scatteringDenom_def]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul]
  rw [mul_comm (Complex.exp (-Complex.I * dispersionAlpha k))
    (Complex.exp (Complex.I * dispersionAlpha k))]
  abel

/-- Symmetry of `scatteringDenom`. -/
theorem scatteringDenom_isSymm {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    (scatteringDenom G attach v k).IsSymm := by
  rw [scatteringDenom_def]
  exact ((Matrix.isSymm_one).smul _).sub (couplingResolvent_isSymm G attach v k)

/-- Symmetry of the inverse of a symmetric invertible matrix without relying on singular cases. -/
private theorem isSymm_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hAsym : A.IsSymm) (hA : IsUnit A) : A⁻¹.IsSymm := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have htr : A⁻¹ᵀ * A = 1 := by
    have h1 := congrArg Matrix.transpose hmul
    rwa [Matrix.transpose_mul, Matrix.transpose_one, hAsym.eq] at h1
  rw [Matrix.IsSymm]
  calc
    A⁻¹ᵀ = A⁻¹ᵀ * (A * A⁻¹) := by rw [hmul, mul_one]
    _ = (A⁻¹ᵀ * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [htr, one_mul]

/-- Invertibility of `H = scatteringDenom G attach v k` in the open propagating band `(0, 2)`
when `F` is invertible. -/
theorem isUnit_scatteringDenom {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2) :
    IsUnit (scatteringDenom G attach v k) := by
  have hFinvSymm : ((interiorMatrix G attach v k)⁻¹).IsSymm :=
    isSymm_inv_of_isUnit (isSymm_interiorMatrix G attach v k) hF
  have hR : (couplingResolvent G attach v k).IsHermitian := by
    rw [couplingResolvent_def]
    refine isHermitian_map_ofReal ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hFinvSymm.eq, Matrix.mul_assoc]
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ z : L → ℂ, scatteringDenom G attach v k *ᵥ z = 0 → z = 0 := by
    intro z hz
    rw [scatteringDenom_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hz
    set R := couplingResolvent G attach v k
    set c := Complex.exp (-Complex.I * dispersionAlpha k)
    have hstarDot : ∀ u w : L → ℂ, star (u ⬝ᵥ w) = star w ⬝ᵥ star u := by
      intro u w
      simp [dotProduct, mul_comm]
    have hconj : (starRingEnd ℂ) (star z ⬝ᵥ (R *ᵥ z)) = star z ⬝ᵥ (R *ᵥ z) := by
      change star (star z ⬝ᵥ (R *ᵥ z)) = star z ⬝ᵥ (R *ᵥ z)
      rw [hstarDot, Matrix.star_mulVec, star_star, ← Matrix.dotProduct_mulVec, hR.eq]
    have him0 : (star z ⬝ᵥ (R *ᵥ z)).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hdot : star z ⬝ᵥ (R *ᵥ z) = c * ((∑ l : L, ‖z l‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hz, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hdot, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
      cexp_neg_dispersionAlpha_im, mul_eq_zero] at him0
    rcases him0 with hsin | hsum
    · exfalso
      exact sin_dispersionAlpha_ne_zero hk0 hk2 (neg_eq_zero.mp hsin)
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum
      ext l
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum l (Finset.mem_univ l)))
  intro x y hxy
  exact sub_eq_zero.mp (hker (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))

/-- Scattering matrix `S = -H⁻¹ Hᴴ`. -/
noncomputable def scatteringMatrix {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) : Matrix L L ℂ :=
  -(scatteringDenom G attach v k)⁻¹ * (scatteringDenom G attach v k)ᴴ

/-- Definitional unfolding of `scatteringMatrix`. -/
theorem scatteringMatrix_def {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    scatteringMatrix G attach v k =
      -(scatteringDenom G attach v k)⁻¹ * (scatteringDenom G attach v k)ᴴ := by rfl

/-- Right unitary identity `S * Sᴴ = 1` in the non-resonant propagating band. -/
theorem scatteringMatrix_mul_conjTranspose {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2) :
    scatteringMatrix G attach v k * (scatteringMatrix G attach v k)ᴴ = 1 := by
  set H := scatteringDenom G attach v k
  have hH : IsUnit H := isUnit_scatteringDenom hF hk0 hk2
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  have hinvH : Hᴴ * (H⁻¹)ᴴ = 1 := by
    have h1 := congrArg Matrix.conjTranspose hinv
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h1
  have hcomm : Hᴴ * H = H * Hᴴ := (commute_scatteringDenom_conjTranspose G attach v k).eq.symm
  rw [scatteringMatrix_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  calc
    H⁻¹ * Hᴴ * (H * (H⁻¹)ᴴ) = H⁻¹ * (Hᴴ * H) * (H⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
    _ = H⁻¹ * (H * Hᴴ) * (H⁻¹)ᴴ := by rw [hcomm]
    _ = (H⁻¹ * H) * (Hᴴ * (H⁻¹)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hinv, hinvH, mul_one]

/-- Left unitary identity `Sᴴ * S = 1` in the non-resonant propagating band. -/
theorem scatteringMatrix_conjTranspose_mul {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2) :
    (scatteringMatrix G attach v k)ᴴ * scatteringMatrix G attach v k = 1 := by
  set H := scatteringDenom G attach v k
  have hH : IsUnit H := isUnit_scatteringDenom hF hk0 hk2
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  have hinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  have hmulH : (H⁻¹)ᴴ * Hᴴ = 1 := by
    have h1 := congrArg Matrix.conjTranspose hmul
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h1
  have hcomm : H * Hᴴ = Hᴴ * H := (commute_scatteringDenom_conjTranspose G attach v k).eq
  have hcomm_inv : H⁻¹ * Hᴴ = Hᴴ * H⁻¹ := by
    calc
      H⁻¹ * Hᴴ = H⁻¹ * Hᴴ * (H * H⁻¹) := by rw [hmul, mul_one]
      _ = H⁻¹ * (Hᴴ * H) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * (H * Hᴴ) * H⁻¹ := by rw [hcomm]
      _ = (H⁻¹ * H) * Hᴴ * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Hᴴ * H⁻¹ := by rw [hinv, one_mul]
  have hcomm_invH : H * (H⁻¹)ᴴ = (H⁻¹)ᴴ * H := by
    have h1 := congrArg Matrix.conjTranspose hcomm_inv
    simpa [Matrix.conjTranspose_mul] using h1
  rw [scatteringMatrix_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  calc
    H * (H⁻¹)ᴴ * (H⁻¹ * Hᴴ) = (H * (H⁻¹)ᴴ) * H⁻¹ * Hᴴ := by simp only [Matrix.mul_assoc]
    _ = ((H⁻¹)ᴴ * H) * H⁻¹ * Hᴴ := by rw [hcomm_invH]
    _ = (H⁻¹)ᴴ * (H * H⁻¹) * Hᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hmul, mul_one, hmulH]

/-- The scattering matrix `S` belongs to the unitary group `Matrix.unitaryGroup L ℂ`. -/
theorem scatteringMatrix_mem_unitaryGroup {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2) :
    scatteringMatrix G attach v k ∈ Matrix.unitaryGroup L ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact scatteringMatrix_mul_conjTranspose hF hk0 hk2

/-- Energy conservation `∑ l, ‖(S *ᵥ a) l‖^2 = ∑ l, ‖a l‖^2`. -/
theorem scatteringMatrix_energy_conservation {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2) (a : L → ℂ) :
    ∑ l : L, ‖(scatteringMatrix G attach v k *ᵥ a) l‖ ^ 2 = ∑ l : L, ‖a l‖ ^ 2 := by
  set S := scatteringMatrix G attach v k
  have hS : Sᴴ * S = 1 := scatteringMatrix_conjTranspose_mul hF hk0 hk2
  have hC : ((∑ l : L, ‖(S *ᵥ a) l‖ ^ 2 : ℝ) : ℂ) = ((∑ l : L, ‖a l‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ u : L → ℂ, ((∑ l : L, ‖u l‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := by
      intro u
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hnorm (S *ᵥ a), hnorm a, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]
  exact Complex.ofReal_inj.mp hC

/-- Reciprocity: the scattering matrix `S` is complex symmetric (`Sᵀ = S`). -/
theorem scatteringMatrix_isSymm {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2) :
    (scatteringMatrix G attach v k).IsSymm := by
  set H := scatteringDenom G attach v k
  have hH : IsUnit H := isUnit_scatteringDenom hF hk0 hk2
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  have hinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hdet
  have hcomm : H * Hᴴ = Hᴴ * H := (commute_scatteringDenom_conjTranspose G attach v k).eq
  have hcomm_inv : H⁻¹ * Hᴴ = Hᴴ * H⁻¹ := by
    calc
      H⁻¹ * Hᴴ = H⁻¹ * Hᴴ * (H * H⁻¹) := by rw [hmul, mul_one]
      _ = H⁻¹ * (Hᴴ * H) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * (H * Hᴴ) * H⁻¹ := by rw [hcomm]
      _ = (H⁻¹ * H) * Hᴴ * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Hᴴ * H⁻¹ := by rw [hinv, one_mul]
  have hHsymm : H.IsSymm := scatteringDenom_isSymm G attach v k
  have hHconjT : (Hᴴ)ᵀ = Hᴴ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    congr 1
    exact congrFun (congrFun hHsymm.eq j) i
  rw [Matrix.IsSymm, scatteringMatrix_def, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.transpose_nonsing_inv, hHsymm.eq, hHconjT, Matrix.mul_neg, ← hcomm_inv,
    ← Matrix.neg_mul]

/-- Equivalence between `scatSys` and the explicit solution `b = S *ᵥ a`, `φ = F⁻¹ W (a + b)`
in the non-resonant propagating band. -/
theorem scatSys_iff_scatteringMatrix {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V} {v k : ℝ}
    (hF : IsUnit (interiorMatrix G attach v k)) (hk0 : 0 < k) (hk2 : k < 2)
    (a b : L → ℂ) (φ : V → ℂ) :
    scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b = scatteringBlockRhs attach k a ↔
      b = scatteringMatrix G attach v k *ᵥ a ∧
        φ = (interiorMatrix G attach v k)⁻¹.map Complex.ofReal *ᵥ
          ((leadMatrix attach).map Complex.ofReal *ᵥ (a + b)) := by
  set F := interiorMatrix G attach v k
  set F_C := F.map Complex.ofReal
  set Finv_C := F⁻¹.map Complex.ofReal
  set W_C := (leadMatrix attach).map Complex.ofReal
  set WT_C := (leadMatrix attach)ᵀ.map Complex.ofReal
  set H := scatteringDenom G attach v k
  have hFdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hFmul : F_C * Finv_C = 1 := by
    dsimp only [F_C, Finv_C]
    rw [← map_ofReal_mul, Matrix.mul_nonsing_inv F hFdet,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hFinv : Finv_C * F_C = 1 := by
    dsimp only [F_C, Finv_C]
    rw [← map_ofReal_mul, Matrix.nonsing_inv_mul F hFdet,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hInt : (internalHelmholtz G attach v k).map Complex.ofReal = -F_C := by
    have hneg : internalHelmholtz G attach v k = -F := by
      dsimp only [F]
      rw [interiorMatrix_def, neg_neg]
    dsimp only [F_C]
    rw [hneg, Matrix.map_neg _ Complex.ofReal_neg]
  have hH : IsUnit H := isUnit_scatteringDenom hF hk0 hk2
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHdet
  have hHinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hHdet
  have hSum : ∀ (u₁ u₂ : V → ℂ) (v₁ v₂ : L → ℂ),
      Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂
    constructor
    · intro h
      refine ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun l ↦ congrFun h (Sum.inr l)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def, hSum, hInt]
  have hRow1 : (-F_C) *ᵥ φ + W_C *ᵥ b = -(W_C *ᵥ a) ↔ φ = Finv_C *ᵥ (W_C *ᵥ (a + b)) := by
    rw [Matrix.neg_mulVec]
    have hF_eq : -(F_C *ᵥ φ) + W_C *ᵥ b = -(W_C *ᵥ a) ↔ F_C *ᵥ φ = W_C *ᵥ (a + b) := by
      rw [Matrix.mulVec_add]
      constructor
      · intro h
        calc
          F_C *ᵥ φ = -(-(F_C *ᵥ φ)) := by rw [neg_neg]
          _ = -(-(W_C *ᵥ a) - W_C *ᵥ b) := by
              congr 1
              calc
                -(F_C *ᵥ φ) = (-(F_C *ᵥ φ) + W_C *ᵥ b) - W_C *ᵥ b := by abel
                _ = -(W_C *ᵥ a) - W_C *ᵥ b := by rw [h]
          _ = W_C *ᵥ a + W_C *ᵥ b := by abel
      · intro h
        calc
          -(F_C *ᵥ φ) + W_C *ᵥ b = -(W_C *ᵥ a + W_C *ᵥ b) + W_C *ᵥ b := by rw [h]
          _ = -(W_C *ᵥ a) := by abel
    rw [hF_eq]
    constructor
    · intro h
      calc
        φ = (Finv_C * F_C) *ᵥ φ := by rw [hFinv, Matrix.one_mulVec]
        _ = Finv_C *ᵥ (F_C *ᵥ φ) := by rw [← Matrix.mulVec_mulVec]
        _ = Finv_C *ᵥ (W_C *ᵥ (a + b)) := by rw [h]
    · intro h
      calc
        F_C *ᵥ φ = (F_C * Finv_C) *ᵥ (W_C *ᵥ (a + b)) := by rw [h, Matrix.mulVec_mulVec]
        _ = W_C *ᵥ (a + b) := by rw [hFmul, Matrix.one_mulVec]
  constructor
  · rintro ⟨h1, h2⟩
    have hφ : φ = Finv_C *ᵥ (W_C *ᵥ (a + b)) := hRow1.mp h1
    have hR : WT_C *ᵥ φ = couplingResolvent G attach v k *ᵥ (a + b) := by
      rw [hφ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, couplingResolvent_def]
      congr 1
      dsimp only [WT_C, Finv_C, W_C]
      rw [← map_ofReal_mul, ← map_ofReal_mul]
    rw [hR, Matrix.mulVec_add] at h2
    have hHb : H *ᵥ b = -(Hᴴ *ᵥ a) := by
      dsimp only [H]
      rw [scatteringDenom_conjTranspose_eq, scatteringDenom_def, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.one_mulVec]
      calc
        Complex.exp (-Complex.I * dispersionAlpha k) • b - couplingResolvent G attach v k *ᵥ b
            = -(couplingResolvent G attach v k *ᵥ b -
                Complex.exp (-Complex.I * dispersionAlpha k) • b) := by abel
        _ = -(Complex.exp (Complex.I * dispersionAlpha k) • a -
              couplingResolvent G attach v k *ᵥ a) := by
            congr 1
            calc
              couplingResolvent G attach v k *ᵥ b -
                  Complex.exp (-Complex.I * dispersionAlpha k) • b
                  = (couplingResolvent G attach v k *ᵥ a +
                      couplingResolvent G attach v k *ᵥ b -
                      Complex.exp (-Complex.I * dispersionAlpha k) • b) -
                    couplingResolvent G attach v k *ᵥ a := by abel
              _ = Complex.exp (Complex.I * dispersionAlpha k) • a -
                    couplingResolvent G attach v k *ᵥ a := by rw [h2]
    have hb : b = scatteringMatrix G attach v k *ᵥ a := by
      calc
        b = (H⁻¹ * H) *ᵥ b := by rw [hHinv, Matrix.one_mulVec]
        _ = H⁻¹ *ᵥ (H *ᵥ b) := by rw [← Matrix.mulVec_mulVec]
        _ = H⁻¹ *ᵥ (-(Hᴴ *ᵥ a)) := by rw [hHb]
        _ = (-H⁻¹ * Hᴴ) *ᵥ a := by
            rw [Matrix.mulVec_neg, ← Matrix.neg_mulVec, Matrix.mulVec_mulVec]
        _ = scatteringMatrix G attach v k *ᵥ a := by rw [scatteringMatrix_def]
    exact ⟨hb, hφ⟩
  · rintro ⟨hb, hφ⟩
    refine ⟨hRow1.mpr hφ, ?_⟩
    have hR : WT_C *ᵥ φ = couplingResolvent G attach v k *ᵥ (a + b) := by
      rw [hφ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, couplingResolvent_def]
      congr 1
      dsimp only [WT_C, Finv_C, W_C]
      rw [← map_ofReal_mul, ← map_ofReal_mul]
    have hHb : H *ᵥ b = -(Hᴴ *ᵥ a) := by
      calc
        H *ᵥ b = H *ᵥ (scatteringMatrix G attach v k *ᵥ a) := by rw [hb]
        _ = (H * (-H⁻¹ * Hᴴ)) *ᵥ a := by rw [scatteringMatrix_def, Matrix.mulVec_mulVec]
        _ = -((H * H⁻¹) * Hᴴ) *ᵥ a := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Hᴴ *ᵥ a) := by rw [hHmul, Matrix.one_mul, Matrix.neg_mulVec]
    dsimp only [H] at hHb
    rw [scatteringDenom_conjTranspose_eq, scatteringDenom_def, Matrix.sub_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec] at hHb
    rw [hR, Matrix.mulVec_add]
    calc
      couplingResolvent G attach v k *ᵥ a + couplingResolvent G attach v k *ᵥ b -
          Complex.exp (-Complex.I * dispersionAlpha k) • b
          = couplingResolvent G attach v k *ᵥ a -
              (Complex.exp (-Complex.I * dispersionAlpha k) • b -
                couplingResolvent G attach v k *ᵥ b) := by abel
      _ = couplingResolvent G attach v k *ᵥ a -
            (-(Complex.exp (Complex.I * dispersionAlpha k) • a -
              couplingResolvent G attach v k *ᵥ a)) := by rw [hHb]
      _ = Complex.exp (Complex.I * dispersionAlpha k) • a := by abel

/-! ## Zero-Frequency Constant Mode and Impedance Rescaling -/

/-- At the lower band endpoint `k = 0`, the constant interior mode `φ = 1` solves the coupled
equation with `ψ₀ = 1` (`b = 1 - a`) for arbitrary incident amplitude `a`. -/
theorem kZero_constant_solution {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ) (a : L → ℂ) :
    (internalHelmholtz G attach v 0).map Complex.ofReal *ᵥ (1 : V → ℂ) +
        (leadMatrix attach).map Complex.ofReal *ᵥ (1 : L → ℂ) = 0 ∧
      scatteringBlockMatrix G attach v 0 *ᵥ Sum.elim (1 : V → ℂ) (1 - a) =
        scatteringBlockRhs attach 0 a := by
  have hreal : internalHelmholtz G attach v 0 *ᵥ (1 : V → ℝ) +
      leadMatrix attach *ᵥ (1 : L → ℝ) = 0 := by
    rw [internalHelmholtz_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, internalLap_mulVec_one, leadDegreeMatrix_mulVec_one, smul_zero,
      zero_sub, zero_pow (by norm_num), zero_smul, add_zero, neg_add_cancel]
  have h1 : (internalHelmholtz G attach v 0).map Complex.ofReal *ᵥ (1 : V → ℂ) +
      (leadMatrix attach).map Complex.ofReal *ᵥ (1 : L → ℂ) = 0 := by
    rw [map_ofReal_mulVec_one (internalHelmholtz G attach v 0),
      map_ofReal_mulVec_one (leadMatrix attach)]
    ext i
    have hi := congrFun hreal i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    exact_mod_cast hi
  refine ⟨h1, ?_⟩
  rw [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def, dispersionAlpha_zero]
  have hexp0 : Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  have hexp1 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [hexp0, hexp1, one_smul, one_smul]
  have hWT1 : (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ (1 : V → ℂ) = (1 : L → ℂ) := by
    ext l
    rw [leadMatrix_transpose_mulVec]
    rfl
  congr 1
  · rw [Matrix.mulVec_sub, ← add_sub_assoc, h1, zero_sub]
  · rw [hWT1, sub_sub_cancel]

/-- Impedance rescaling (`scatSys2`): for `v ≠ 0`, `scatSys` is equivalent to the unit-impedance
block system in `W̃ = (1 / v) • W`, `k̃ = k / v`, `ã = (1 / v : ℂ) • a`, `b̃ = (1 / v : ℂ) • b`
with phase `dispersionAlpha (v * (k / v))`. -/
theorem scatSys_impedance_rescaling {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) {v : ℝ} (hv : v ≠ 0)
    (k : ℝ) (a b : L → ℂ) (φ : V → ℂ) :
    scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b = scatteringBlockRhs attach k a ↔
      let Wtilde : Matrix V L ℝ := (1 / v) • leadMatrix attach
      let ktilde : ℝ := k / v
      let atilde : L → ℂ := (1 / (v : ℂ)) • a
      let btilde : L → ℂ := (1 / (v : ℂ)) • b
      Matrix.fromBlocks
          ((internalLap G - Wtilde * Wtildeᵀ + (ktilde ^ 2) • 1).map Complex.ofReal)
          (Wtilde.map Complex.ofReal)
          (Wtildeᵀ.map Complex.ofReal)
          ((-Complex.exp (-Complex.I * dispersionAlpha (v * ktilde))) •
            (1 : Matrix L L ℂ)) *ᵥ
        Sum.elim φ btilde =
        Sum.elim
          (-(Wtilde.map Complex.ofReal *ᵥ atilde))
          (Complex.exp (Complex.I * dispersionAlpha (v * ktilde)) • atilde) := by
  dsimp only
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hvk : v * (k / v) = k := mul_div_cancel₀ k hv
  have h1vC : (1 / (v : ℂ)) ≠ 0 := one_div_ne_zero hvC
  have h1vC2 : (1 / (v : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 h1vC
  have hSum : ∀ (u₁ u₂ : V → ℂ) (v₁ v₂ : L → ℂ),
      Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂
    constructor
    · intro h
      refine ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun l ↦ congrFun h (Sum.inr l)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, hvk, hSum]
  have hW : ((1 / v) • leadMatrix attach).map Complex.ofReal =
      (1 / (v : ℂ)) • (leadMatrix attach).map Complex.ofReal := by
    ext i l
    by_cases h : i = attach l <;> simp [h]
  have hWT : (((1 / v) • leadMatrix attach)ᵀ).map Complex.ofReal =
      (1 / (v : ℂ)) • (leadMatrix attach)ᵀ.map Complex.ofReal := by
    ext l i
    by_cases h : i = attach l <;> simp [h]
  have hD : ((1 / v) • leadMatrix attach) * ((1 / v) • leadMatrix attach)ᵀ =
      (1 / v ^ 2) • leadDegreeMatrix attach := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, leadDegreeMatrix_def]
    congr 1
    ring
  have hH : (internalLap G - ((1 / v) • leadMatrix attach) * ((1 / v) • leadMatrix attach)ᵀ +
      ((k / v) ^ 2) • 1).map Complex.ofReal =
      ((1 / (v : ℂ)) ^ 2) • (internalHelmholtz G attach v k).map Complex.ofReal := by
    rw [hD, internalHelmholtz_def]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    push_cast
    field_simp [hvC]
  have hL1 : (internalLap G - ((1 / v) • leadMatrix attach) * ((1 / v) • leadMatrix attach)ᵀ +
        ((k / v) ^ 2) • 1).map Complex.ofReal *ᵥ φ +
      ((1 / v) • leadMatrix attach).map Complex.ofReal *ᵥ ((1 / (v : ℂ)) • b) =
      ((1 / (v : ℂ)) ^ 2) • ((internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
        (leadMatrix attach).map Complex.ofReal *ᵥ b) := by
    rw [hH, hW, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, sq, smul_add]
  have hR1 : -(((1 / v) • leadMatrix attach).map Complex.ofReal *ᵥ ((1 / (v : ℂ)) • a)) =
      ((1 / (v : ℂ)) ^ 2) • (-((leadMatrix attach).map Complex.ofReal *ᵥ a)) := by
    rw [hW, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, sq, smul_neg]
  have hL2 : (((1 / v) • leadMatrix attach)ᵀ).map Complex.ofReal *ᵥ φ +
      (-Complex.exp (-Complex.I * dispersionAlpha k) • (1 : Matrix L L ℂ)) *ᵥ
        ((1 / (v : ℂ)) • b) =
      (1 / (v : ℂ)) • ((leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ -
        Complex.exp (-Complex.I * dispersionAlpha k) • b) := by
    rw [hWT, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      mul_comm (-Complex.exp _) (1 / (v : ℂ)), ← smul_smul, ← smul_add, neg_smul,
      ← sub_eq_add_neg]
  have hR2 : Complex.exp (Complex.I * dispersionAlpha k) • ((1 / (v : ℂ)) • a) =
      (1 / (v : ℂ)) • (Complex.exp (Complex.I * dispersionAlpha k) • a) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hL1, hR1, hL2, hR2, smul_right_inj h1vC2, smul_right_inj h1vC]

end Papers.arxiv_2508_20781
