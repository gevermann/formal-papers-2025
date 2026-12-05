module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Leonardo De Novellis,
   "Identifying Kronecker product factorizations", arXiv:2510.25292,
   https://arxiv.org/abs/2510.25292, DOI: https://doi.org/10.1016/j.laa.2026.07.016. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25292.DecompositionGraph
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import PaperLib.LinearAlgebra.SemiTensorProduct.Basic

/-!
# Applications of Binary Kronecker Product Factorizations

This module formalizes Section 5 of `Article.tex`
(`arXiv:2510.25292`) under standard Lean axioms:

1. **Space-time isogeometric discretizations (§5.1)**: the space-time heat-equation system
   matrix `spaceTimeSystemMatrix`, the binary sparsity envelope
   `toBinaryMatrix_spaceTimeSystemMatrix_le`, exact additivity for nonnegative factors
   `toBinaryMatrix_spaceTimeSystemMatrix_eq_of_nonneg`, bandwidth preservation under
   `Matrix.IsBanded` (`isBanded_toBinaryMatrix`, `isBanded_toBinaryMatrix_add`), binary
   projection of real Kronecker products, and `31 * 12 * 12 * 12 = 53568`.
2. **Kronecker graphs and complex-plane layout (§5.2)**: bridge between
   `SimpleGraph.tensorProd` and `kroneckerReindex` of `SimpleGraph.adjMatrix`, disproof of the
   literal `Article.tex:967` vertex-pair edge typo (`erratum_kroneckerGraph_edgeSet`), the
   recursive hierarchical complex-plane embedding (`circleNode`, `shiftedRotation`, `hierPos`)
   with norm bounds and gap-condition injectivity (`hierPos_injective_of_gap`), and the concrete
   matrices `exAdj12` and `leskovecArrowheadCube`.
3. **Quantum computing (§5.3)**: normalized Hilbert–Schmidt inner product `hsInner` and norm
   `hsNorm`, multiplicativity under `kroneckerReindex`, entangling proof for `cnotGate`, Pauli
   basis `pauliMatrix` (built from `QuantumInformation.{pauliXMatC,pauliYMat,pauliZMatC}`) and
   `pauliKron` orthonormality and expansion, rank-1 Pauli-coefficient characterization of
   separable 2-qubit gates, unitary normalization of 2-factor and 3-factor Kronecker
   decompositions, and the synthetic 6-qubit circuit `circuitV` (using
   `QuantumInformation.hadamardMat`) with unique prime factorization
   (`circuitV_primeFactorization_card`, `circuitV_unique_prime_factorization`) of sizes
   `[4, 8, 2]`.
-/

public section

namespace Papers.arxiv_2510_25292

open Matrix PaperLib.Matrix

/-! ### 5.1 Space-time isogeometric discretizations -/

section SpaceTimeIGA

/-- Space-time system matrix `B = W_t ⊗ M_s + M_t ⊗ K_s` arising from an isogeometric
discretization of the heat equation. -/
noncomputable def spaceTimeSystemMatrix {n_t n_s : ℕ}
    (W_t M_t : Matrix (Fin n_t) (Fin n_t) ℝ)
    (M_s K_s : Matrix (Fin n_s) (Fin n_s) ℝ) :
    Matrix (Fin (n_t * n_s)) (Fin (n_t * n_s)) ℝ :=
  kroneckerReindex W_t M_s + kroneckerReindex M_t K_s

theorem spaceTimeSystemMatrix_def {n_t n_s : ℕ}
    (W_t M_t : Matrix (Fin n_t) (Fin n_t) ℝ)
    (M_s K_s : Matrix (Fin n_s) (Fin n_s) ℝ) :
    spaceTimeSystemMatrix W_t M_t M_s K_s =
      kroneckerReindex W_t M_s + kroneckerReindex M_t K_s := by rfl

@[simp, grind =]
theorem spaceTimeSystemMatrix_apply {n_t n_s : ℕ}
    (W_t M_t : Matrix (Fin n_t) (Fin n_t) ℝ)
    (M_s K_s : Matrix (Fin n_s) (Fin n_s) ℝ) (i j : Fin (n_t * n_s)) :
    spaceTimeSystemMatrix W_t M_t M_s K_s i j =
      W_t i.divNat j.divNat * M_s i.modNat j.modNat +
        M_t i.divNat j.divNat * K_s i.modNat j.modNat := by
  rw [spaceTimeSystemMatrix_def, Matrix.add_apply, kroneckerReindex_apply,
    kroneckerReindex_apply]

private theorem boolSemifield_mul_add_mul_le (a b c d : BoolSemifield) :
    a * b + c * d ≤ (a + c) * (b + d) := by
  rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one d with rfl | rfl <;>
    decide

/-- Entrywise binary sparsity envelope for `spaceTimeSystemMatrix`:
`sp(W_t ⊗ M_s + M_t ⊗ K_s) ≤ (sp(W_t) + sp(M_t)) ⊗ (sp(M_s) + sp(K_s))`. -/
theorem toBinaryMatrix_spaceTimeSystemMatrix_le {n_t n_s : ℕ}
    (W_t M_t : Matrix (Fin n_t) (Fin n_t) ℝ)
    (M_s K_s : Matrix (Fin n_s) (Fin n_s) ℝ) (i j : Fin (n_t * n_s)) :
    toBinaryMatrix (spaceTimeSystemMatrix W_t M_t M_s K_s) i j ≤
      kroneckerReindex (toBinaryMatrix W_t + toBinaryMatrix M_t)
        (toBinaryMatrix M_s + toBinaryMatrix K_s) i j := by
  calc
    toBinaryMatrix (spaceTimeSystemMatrix W_t M_t M_s K_s) i j
      ≤ toBinaryMatrix (kroneckerReindex W_t M_s) i j +
          toBinaryMatrix (kroneckerReindex M_t K_s) i j := by
        rw [spaceTimeSystemMatrix_def]
        exact toBinaryMatrix_add_le _ _ i j
    _ = kroneckerReindex (toBinaryMatrix W_t) (toBinaryMatrix M_s) i j +
          kroneckerReindex (toBinaryMatrix M_t) (toBinaryMatrix K_s) i j := by
        rw [toBinaryMatrix_kroneckerReindex, toBinaryMatrix_kroneckerReindex]
    _ ≤ kroneckerReindex (toBinaryMatrix W_t + toBinaryMatrix M_t)
          (toBinaryMatrix M_s + toBinaryMatrix K_s) i j := by
        simp only [kroneckerReindex_apply, Matrix.add_apply]
        exact boolSemifield_mul_add_mul_le _ _ _ _

private theorem toBinaryMatrix_add_eq_of_nonneg {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hY : ∀ i j, 0 ≤ Y i j) :
    toBinaryMatrix (X + Y) = toBinaryMatrix X + toBinaryMatrix Y := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply]
  by_cases hx : X i j = 0 <;> by_cases hy : Y i j = 0
  · simp [hx, hy]
  · have hsum : X i j + Y i j ≠ 0 := fun h0 ↦
      hy ((add_eq_zero_iff_of_nonneg (hX i j) (hY i j)).mp h0).2
    rw [toBinaryMatrix_eq_one_iff.mpr hsum, toBinaryMatrix_eq_zero_iff.mpr hx,
      toBinaryMatrix_eq_one_iff.mpr hy, zero_add]
  · have hsum : X i j + Y i j ≠ 0 := fun h0 ↦
      hx ((add_eq_zero_iff_of_nonneg (hX i j) (hY i j)).mp h0).1
    rw [toBinaryMatrix_eq_one_iff.mpr hsum, toBinaryMatrix_eq_one_iff.mpr hx,
      toBinaryMatrix_eq_zero_iff.mpr hy, add_zero]
  · have hsum : X i j + Y i j ≠ 0 := fun h0 ↦
      hx ((add_eq_zero_iff_of_nonneg (hX i j) (hY i j)).mp h0).1
    rw [toBinaryMatrix_eq_one_iff.mpr hsum, toBinaryMatrix_eq_one_iff.mpr hx,
      toBinaryMatrix_eq_one_iff.mpr hy, BoolSemifield.one_add_one]

/-- When all four factor matrices are entrywise nonnegative, no sign cancellation occurs and
`toBinaryMatrix (spaceTimeSystemMatrix W_t M_t M_s K_s)` splits as the Boolean sum of the
two Kronecker sparsity patterns. -/
theorem toBinaryMatrix_spaceTimeSystemMatrix_eq_of_nonneg {n_t n_s : ℕ}
    {W_t M_t : Matrix (Fin n_t) (Fin n_t) ℝ}
    {M_s K_s : Matrix (Fin n_s) (Fin n_s) ℝ}
    (hW : ∀ i j, 0 ≤ W_t i j) (hMt : ∀ i j, 0 ≤ M_t i j)
    (hMs : ∀ i j, 0 ≤ M_s i j) (hK : ∀ i j, 0 ≤ K_s i j) :
    toBinaryMatrix (spaceTimeSystemMatrix W_t M_t M_s K_s) =
      kroneckerReindex (toBinaryMatrix W_t) (toBinaryMatrix M_s) +
        kroneckerReindex (toBinaryMatrix M_t) (toBinaryMatrix K_s) := by
  have h1 : ∀ i j, 0 ≤ kroneckerReindex W_t M_s i j := fun i j ↦ by
    rw [kroneckerReindex_apply]; exact mul_nonneg (hW _ _) (hMs _ _)
  have h2 : ∀ i j, 0 ≤ kroneckerReindex M_t K_s i j := fun i j ↦ by
    rw [kroneckerReindex_apply]; exact mul_nonneg (hMt _ _) (hK _ _)
  rw [spaceTimeSystemMatrix_def, toBinaryMatrix_add_eq_of_nonneg h1 h2,
    toBinaryMatrix_kroneckerReindex, toBinaryMatrix_kroneckerReindex]

/-- Witness showing the binary envelope in `toBinaryMatrix_spaceTimeSystemMatrix_le` can be
strictly larger when sign cancellation occurs (`1 * 1 + 1 * (-1) = 0`). -/
theorem toBinaryMatrix_spaceTimeSystemMatrix_strict_lt_witness :
    let W_t : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M_t : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M_s : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K_s : Matrix (Fin 1) (Fin 1) ℝ := -1
    toBinaryMatrix (spaceTimeSystemMatrix W_t M_t M_s K_s) (0 : Fin (1 * 1)) (0 : Fin (1 * 1)) <
      kroneckerReindex (toBinaryMatrix W_t + toBinaryMatrix M_t)
        (toBinaryMatrix M_s + toBinaryMatrix K_s) (0 : Fin (1 * 1)) (0 : Fin (1 * 1)) := by
  dsimp only
  have hl : toBinaryMatrix (spaceTimeSystemMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (-1))
      (0 : Fin (1 * 1)) (0 : Fin (1 * 1)) = 0 :=
    toBinaryMatrix_eq_zero_iff.mpr (by simp [spaceTimeSystemMatrix_apply])
  have h1 : toBinaryMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 :=
    toBinaryMatrix_eq_one_iff.mpr (by simp)
  have h2 : toBinaryMatrix (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 :=
    toBinaryMatrix_eq_one_iff.mpr (by simp)
  have hd : Fin.divNat (0 : Fin (1 * 1)) = 0 := Fin.eq_zero _
  have hm : Fin.modNat (0 : Fin (1 * 1)) = 0 := Fin.eq_zero _
  rw [hl, kroneckerReindex_apply, Matrix.add_apply, Matrix.add_apply,
    hd, hm, h1, h2, BoolSemifield.add_idem, mul_one]
  decide

/-- Binary projection `toBinaryMatrix M` preserves `b`-bandedness (`Matrix.IsBanded`). -/
theorem isBanded_toBinaryMatrix {n b : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsBanded b) :
    (toBinaryMatrix M).IsBanded b := by
  rw [Matrix.isBanded_iff] at hM ⊢
  intro i j hij
  rw [toBinaryMatrix_eq_zero_iff]
  exact hM i j hij

/-- The binary sparsity envelope `toBinaryMatrix M₁ + toBinaryMatrix M₂` remains `b`-banded
whenever `M₁` and `M₂` are `b`-banded (applying to both temporal `(W_t, M_t)` and spatial
`(M_s, K_s)` matrix pairs in `Article.tex:900`). -/
theorem isBanded_toBinaryMatrix_add {n b : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : M₁.IsBanded b) (h₂ : M₂.IsBanded b) :
    (toBinaryMatrix M₁ + toBinaryMatrix M₂).IsBanded b :=
  (isBanded_toBinaryMatrix h₁).add (isBanded_toBinaryMatrix h₂)

/-- A real Kronecker product `B₁ ⊗ B₂` projects under `toBinaryMatrix` to a binary matrix
admitting a length-2 factorization of sizes `(n₁, n₂)`. -/
theorem hasPairFactorization_toBinaryMatrix_of_real_kronecker {n₁ n₂ : ℕ}
    (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    HasPairFactorization (toBinaryMatrix (kroneckerReindex B₁ B₂)) n₁ n₂ := by
  rw [hasPairFactorization_def]
  exact ⟨rfl, toBinaryMatrix B₁, toBinaryMatrix B₂, by
    rw [toBinaryMatrix_kroneckerReindex, reindex_finCongr_rfl]⟩

/-- Dimension identity for the space-time IGA heat-equation example (`Article.tex:900`). -/
theorem spaceTimeIGA_dim_eq : 31 * 12 * 12 * 12 = 53568 := by norm_num

end SpaceTimeIGA

/-! ### 5.2 Kronecker graphs and complex-plane visualization -/

section KroneckerGraphs

private theorem boolSemifield_mul_eq_one_iff {a b : BoolSemifield} :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl <;>
    decide

/-- Adjacency in the tensor product `G₁.tensorProd G₂` corresponds under `finProdFinEquiv` to
entry `1` in `kroneckerReindex (G₁.adjMatrix BoolSemifield) (G₂.adjMatrix BoolSemifield)`. -/
theorem simpleGraphAdjMatrix_tensorProd {n₁ n₂ : ℕ}
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (i j : Fin (n₁ * n₂)) :
    (G₁.tensorProd G₂).Adj (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) ↔
      kroneckerReindex (G₁.adjMatrix BoolSemifield) (G₂.adjMatrix BoolSemifield) i j = 1 := by
  rcases finProdFinEquiv.surjective i with ⟨⟨i₁, i₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective j with ⟨⟨j₁, j₂⟩, rfl⟩
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, SimpleGraph.tensorProd_adj,
    kroneckerReindex_apply_finProdFinEquiv, boolSemifield_mul_eq_one_iff]
  simp only [SimpleGraph.adjMatrix_apply]
  constructor
  · rintro ⟨h1, h2⟩; simp [h1, h2]
  · rintro ⟨h1, h2⟩; split_ifs at h1 h2 <;> simp_all

/-- Counterexample refuting the literal edge-set formula at `Article.tex:967`, which writes
`(v, v') ∈ V(G₂)` rather than `(v, v') ∈ E(G₂)`. With `G₁ = ⊤` and `G₂ = ⊥` on `Fin 2`,
`G₁.Adj 0 1` and `(0, 0) ∈ V(G₂) × V(G₂)` hold, yet `G₁.tensorProd G₂` has no edges and the
Kronecker product of their adjacency matrices is identically zero. -/
theorem erratum_kroneckerGraph_edgeSet :
    let G₁ : SimpleGraph (Fin 2) := ⊤
    let G₂ : SimpleGraph (Fin 2) := ⊥
    G₁.Adj 0 1 ∧
      ((0 : Fin 2), (0 : Fin 2)) ∈ (Set.univ : Set (Fin 2)) ×ˢ (Set.univ : Set (Fin 2)) ∧
      ¬ (G₁.tensorProd G₂).Adj (0, 0) (1, 0) ∧
      kroneckerReindex (G₁.adjMatrix BoolSemifield) (G₂.adjMatrix BoolSemifield) = 0 := by
  classical
  refine ⟨by decide, by simp, by simp, ?_⟩
  have hbot : (⊥ : SimpleGraph (Fin 2)).adjMatrix BoolSemifield = 0 := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [hbot, kroneckerReindex_zero_right]

/-- Equidistant circle node `z_k = r * exp(2π i k / n)` (0-indexed `k : Fin n`). -/
noncomputable def circleNode (r : ℝ) (n : ℕ) (k : Fin n) : ℂ :=
  (r : ℂ) * Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n)

theorem circleNode_def (r : ℝ) (n : ℕ) (k : Fin n) :
    circleNode r n k = (r : ℂ) * Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / n) := by rfl

/-- Shifted rotation `r_k = exp((arg(z_k) + π/2) * i)` used at each level of the layout. -/
noncomputable def shiftedRotation (r : ℝ) (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (((Complex.arg (circleNode r n k) + Real.pi / 2 : ℝ) : ℂ) * Complex.I)

theorem shiftedRotation_def (r : ℝ) (n : ℕ) (k : Fin n) :
    shiftedRotation r n k =
      Complex.exp (((Complex.arg (circleNode r n k) + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Bottom-up recursive complex-plane vertex position `g^(1)_{(k_1, ..., k_d)}`. -/
noncomputable def hierPos :
    (ns : List ℕ) → (rs : Fin ns.length → ℝ) → (ks : ∀ j : Fin ns.length, Fin ns[j]) → ℂ
  | [], _, _ => 0
  | [n], rs, ks => circleNode (rs 0) [n][(0 : Fin 1)] (ks 0)
  | n :: m :: rest, rs, ks =>
    circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks 0) +
      shiftedRotation (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks 0) *
        hierPos (m :: rest) (fun j ↦ rs j.succ) (fun j ↦ ks j.succ)

@[simp]
theorem hierPos_nil (rs : Fin 0 → ℝ) (ks : ∀ j : Fin 0, Fin ([] : List ℕ)[j]) :
    hierPos [] rs ks = 0 := by rfl

@[simp]
theorem hierPos_singleton (n : ℕ) (rs : Fin 1 → ℝ) (ks : ∀ j : Fin 1, Fin [n][j]) :
    hierPos [n] rs ks = circleNode (rs 0) [n][(0 : Fin 1)] (ks 0) := by rfl

@[simp]
theorem hierPos_cons_cons (n m : ℕ) (rest : List ℕ)
    (rs : Fin (n :: m :: rest).length → ℝ)
    (ks : ∀ j : Fin (n :: m :: rest).length, Fin (n :: m :: rest)[j]) :
    hierPos (n :: m :: rest) rs ks =
      circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks 0) +
        shiftedRotation (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks 0) *
          hierPos (m :: rest) (fun j ↦ rs j.succ) (fun j ↦ ks j.succ) := by rfl

private theorem norm_exp_real_mul_I (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem norm_circleNode (r : ℝ) (n : ℕ) (k : Fin n) :
    ‖circleNode r n k‖ = |r| := by
  rw [circleNode_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp :
      2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I / (n : ℂ) =
        (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [hexp, norm_exp_real_mul_I, mul_one]

theorem norm_shiftedRotation (r : ℝ) (n : ℕ) (k : Fin n) :
    ‖shiftedRotation r n k‖ = 1 := by
  rw [shiftedRotation_def]; exact norm_exp_real_mul_I _

private theorem norm_hierPos_le :
    ∀ (ns : List ℕ) (rs : Fin ns.length → ℝ) (ks : ∀ j : Fin ns.length, Fin ns[j]),
      ‖hierPos ns rs ks‖ ≤ ∑ j : Fin ns.length, |rs j|
  | [], _, _ => by simp
  | [n], rs, ks => by simp [norm_circleNode]
  | n :: m :: rest, rs, ks => by
    rw [hierPos_cons_cons]
    have htri := norm_add_le
      (circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks 0))
      (shiftedRotation (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks 0) *
        hierPos (m :: rest) (fun j ↦ rs j.succ) (fun j ↦ ks j.succ))
    have hrot : ‖shiftedRotation (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)]
        (ks 0)‖ = 1 :=
      norm_shiftedRotation _ _ _
    have hmul : ‖shiftedRotation (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)]
        (ks 0) * hierPos (m :: rest) (fun j ↦ rs j.succ) (fun j ↦ ks j.succ)‖ =
        ‖hierPos (m :: rest) (fun j ↦ rs j.succ) (fun j ↦ ks j.succ)‖ := by
      rw [norm_mul, hrot, one_mul]
    have hih := norm_hierPos_le (m :: rest) (fun j ↦ rs j.succ) (fun j ↦ ks j.succ)
    have hsum : (∑ j : Fin (n :: m :: rest).length, |rs j|) =
        |rs 0| + ∑ j : Fin (m :: rest).length, |rs j.succ| := Fin.sum_univ_succ _
    have hnode : ‖circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)]
        (ks 0)‖ = |rs 0| :=
      norm_circleNode _ _ _
    linarith [htri, hmul, hih, hsum, hnode]

/-- Perturbation of `hierPos ns rs ks` away from the root circle node `z_k^(0)` is bounded by
the sum of the remaining radii. -/
theorem norm_hierPos_sub_head_le {ns : List ℕ} (hns : ns ≠ [])
    (rs : Fin ns.length → ℝ) (ks : ∀ j : Fin ns.length, Fin ns[j]) :
    ‖hierPos ns rs ks - circleNode (rs ⟨0, List.length_pos_of_ne_nil hns⟩)
        (ns[0]'(List.length_pos_of_ne_nil hns))
        (ks ⟨0, List.length_pos_of_ne_nil hns⟩)‖ ≤
      ∑ j : Fin (ns.length - 1),
        |rs ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩| := by
  rcases List.exists_cons_of_ne_nil hns with ⟨n, rest, rfl⟩
  cases rest with
  | nil => simp
  | cons m rest' =>
    change ‖hierPos (n :: m :: rest') rs ks -
        circleNode (rs 0) (n :: m :: rest')[(0 : Fin (n :: m :: rest').length)] (ks 0)‖ ≤
      ∑ j : Fin (m :: rest').length, |rs j.succ|
    rw [hierPos_cons_cons, add_sub_cancel_left, norm_mul]
    have hrot : ‖shiftedRotation (rs 0) (n :: m :: rest')[(0 : Fin (n :: m :: rest').length)]
        (ks 0)‖ = 1 :=
      norm_shiftedRotation _ _ _
    rw [hrot, one_mul]
    exact norm_hierPos_le (m :: rest') (fun j ↦ rs j.succ) (fun j ↦ ks j.succ)

private theorem norm_exp_sub_exp_mul_I (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₂ : ℂ) * Complex.I) - Complex.exp ((θ₁ : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((θ₂ - θ₁) / 2)| := by
  let α : ℝ := (θ₁ + θ₂) / 2
  let δ : ℝ := (θ₂ - θ₁) / 2
  have hθ₂ : ((θ₂ : ℂ) * Complex.I) = (α : ℂ) * Complex.I + (δ : ℂ) * Complex.I := by
    dsimp [α, δ]; push_cast; ring
  have hθ₁ : ((θ₁ : ℂ) * Complex.I) = (α : ℂ) * Complex.I + ((-δ : ℝ) : ℂ) * Complex.I := by
    dsimp [α, δ]; push_cast; ring
  have hdiff : Complex.exp ((δ : ℂ) * Complex.I) - Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.sin δ : ℝ) : ℂ)) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  calc
    ‖Complex.exp ((θ₂ : ℂ) * Complex.I) - Complex.exp ((θ₁ : ℂ) * Complex.I)‖
      = ‖Complex.exp ((α : ℂ) * Complex.I) *
          (Complex.exp ((δ : ℂ) * Complex.I) -
            Complex.exp (((-δ : ℝ) : ℂ) * Complex.I))‖ := by
          rw [hθ₂, hθ₁, Complex.exp_add, Complex.exp_add, mul_sub]
    _ = ‖Complex.exp ((α : ℂ) * Complex.I)‖ *
          ‖(((2 * Real.sin δ : ℝ) : ℂ)) * Complex.I‖ := by rw [norm_mul, hdiff]
    _ = 1 * (|2 * Real.sin δ| * 1) := by
          rw [norm_exp_real_mul_I, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
    _ = 2 * |Real.sin δ| := by
          rw [one_mul, mul_one, abs_mul, abs_of_pos (by positivity)]

private theorem sin_pi_div_le_sin_mul_div {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d < n) :
    Real.sin (Real.pi / n) ≤ Real.sin (Real.pi * d / n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hneg : -(Real.pi / 2) ≤ Real.pi / n := by
    linarith [Real.pi_pos, div_nonneg Real.pi_pos.le hn_pos.le]
  have h1 : Real.pi / n ≤ Real.pi * d / n := by
    apply div_le_div_of_nonneg_right _ hn_pos.le
    calc Real.pi = Real.pi * 1 := (mul_one _).symm
      _ ≤ Real.pi * d := mul_le_mul_of_nonneg_left (by exact_mod_cast hd1) Real.pi_pos.le
  have h2 : Real.pi * d / n ≤ Real.pi - Real.pi / n := by
    have : Real.pi - Real.pi / n = Real.pi * ((n : ℝ) - 1) / n := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hn_pos.le
    have hdn : (d : ℝ) ≤ (n : ℝ) - 1 := by
      have hsub : (d : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hd2
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hsub
    nlinarith [Real.pi_pos]
  by_cases hhalf : Real.pi * d / n ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two hneg hhalf h1
  · push Not at hhalf
    rw [← Real.sin_pi_sub (Real.pi * d / n)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hneg (by linarith) (by linarith)

private theorem norm_circleNode_sub_ge {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) :
    2 * r * Real.sin (Real.pi / n) ≤ ‖circleNode r n k₁ - circleNode r n k₂‖ := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · rw [norm_sub_rev]
    exact this hk.symm (lt_of_le_of_ne (not_lt.mp hlt) hk.symm)
  let d : ℕ := (k₂ : ℕ) - (k₁ : ℕ)
  have hd1 : 1 ≤ d := Nat.sub_pos_of_lt hlt
  have hd2 : d < n := lt_of_le_of_lt (Nat.sub_le _ _) k₂.isLt
  have hnode : ∀ k : Fin n, circleNode r n k =
      (r : ℂ) * Complex.exp (((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) := fun k ↦ by
    rw [circleNode_def]; congr 2; push_cast; ring
  rw [hnode k₁, hnode k₂, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, norm_sub_rev, norm_exp_sub_exp_mul_I]
  have hdelta : (2 * Real.pi * (k₂ : ℝ) / n - 2 * Real.pi * (k₁ : ℝ) / n) / 2 =
      Real.pi * (d : ℝ) / n := by
    have hdk : (d : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub (Fin.lt_def.mp hlt).le
    rw [hdk]; ring
  rw [hdelta]
  have hsin_le := sin_pi_div_le_sin_mul_div hn hd1 hd2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsin_pos : 0 ≤ Real.sin (Real.pi / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hn_pos.le)
      (div_le_self Real.pi_pos.le (by exact_mod_cast Nat.le_of_lt (by omega : 1 < n)))
  rw [abs_of_nonneg (hsin_pos.trans hsin_le)]
  nlinarith

private theorem sum_tail_eq_sum_succ {m : ℕ} (rs : Fin (m + 1) → ℝ) :
    (∑ k : {k : Fin (m + 1) // (0 : Fin (m + 1)) < k}, rs k.1) = ∑ j : Fin m, rs j.succ :=
  Fintype.sum_equiv
    { toFun := fun ⟨k, hk⟩ ↦ k.pred (Fin.pos_iff_ne_zero.mp hk)
      invFun := fun j ↦ ⟨j.succ, Fin.succ_pos j⟩
      left_inv := fun ⟨k, _⟩ ↦ by ext; simp
      right_inv := fun j ↦ by simp }
    _ _ (fun ⟨k, _⟩ ↦ by simp)

private theorem sum_succ_tail_eq {m : ℕ} (rs : Fin (m + 1) → ℝ) (j : Fin m) :
    (∑ k : {k : Fin m // j < k}, rs k.1.succ) =
      ∑ k : {k : Fin (m + 1) // j.succ < k}, rs k.1 :=
  Fintype.sum_equiv
    { toFun := fun ⟨k, hk⟩ ↦ ⟨k.succ, Fin.succ_lt_succ_iff.mpr hk⟩
      invFun := fun ⟨k, hk⟩ ↦
        ⟨k.pred (Fin.ne_zero_of_lt hk), Fin.succ_lt_succ_iff.mp (by simpa using hk)⟩
      left_inv := fun ⟨k, _⟩ ↦ by ext; simp
      right_inv := fun ⟨k, _⟩ ↦ by ext; simp }
    _ _ (fun ⟨_, _⟩ ↦ rfl)

/-- Under strict positivity of radii `rs`, branch sizes `ns[j] ≥ 2`, and the geometric gap
condition `∑_{m > j} r_m < r_j sin(π / n_j)`, the hierarchical complex-plane vertex embedding
`hierPos ns rs` is injective. -/
theorem hierPos_injective_of_gap :
    ∀ (ns : List ℕ) (rs : Fin ns.length → ℝ),
      (∀ j : Fin ns.length, 0 < rs j) →
      (∀ j : Fin ns.length, 2 ≤ ns[j]) →
      (∀ j : Fin ns.length,
        (∑ m : {m : Fin ns.length // j < m}, rs m.1) < rs j * Real.sin (Real.pi / ns[j])) →
      Function.Injective (hierPos ns rs)
  | [], _, _, _, _, _, _, _ => funext fun j ↦ Fin.elim0 j
  | [n], rs, hrs, hns, _, ks₁, ks₂, heq => by
    have h0 : ks₁ 0 = ks₂ 0 := by
      by_contra hne
      have hge := norm_circleNode_sub_ge (hrs 0) (hns 0) hne
      have heq' : circleNode (rs 0) [n][(0 : Fin 1)] (ks₁ 0) =
          circleNode (rs 0) [n][(0 : Fin 1)] (ks₂ 0) := by
        simpa [hierPos_singleton] using heq
      rw [heq', sub_self, norm_zero] at hge
      have hn_pos : (0 : ℝ) < ([n][(0 : Fin 1)] : ℕ) := by have := hns 0; positivity
      have hsin_pos : 0 < Real.sin (Real.pi / [n][(0 : Fin 1)]) := by
        apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
        have hn2 : (2 : ℝ) ≤ ([n][(0 : Fin 1)] : ℕ) := by exact_mod_cast hns 0
        nlinarith [Real.pi_pos, div_mul_cancel₀ Real.pi hn_pos.ne']
      linarith [mul_pos (mul_pos zero_lt_two (hrs 0)) hsin_pos]
    funext j; fin_cases j; exact h0
  | n :: m :: rest, rs, hrs, hns, hgap, ks₁, ks₂, heq => by
    have hk0 : ks₁ 0 = ks₂ 0 := by
      by_contra hne
      have hchord := norm_circleNode_sub_ge (hrs 0) (hns 0) hne
      have hsub1 : ‖hierPos (n :: m :: rest) rs ks₁ -
          circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₁ 0)‖ ≤
          ∑ j : Fin (m :: rest).length, |rs j.succ| :=
        norm_hierPos_sub_head_le (List.cons_ne_nil n (m :: rest)) rs ks₁
      have hsub2 : ‖hierPos (n :: m :: rest) rs ks₂ -
          circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₂ 0)‖ ≤
          ∑ j : Fin (m :: rest).length, |rs j.succ| :=
        norm_hierPos_sub_head_le (List.cons_ne_nil n (m :: rest)) rs ks₂
      have habs : (∑ j : Fin (m :: rest).length, |rs j.succ|) =
          ∑ k : {k : Fin (n :: m :: rest).length // (0 : Fin (n :: m :: rest).length) < k},
            rs k.1 := by
        simp_rw [abs_of_pos (hrs _)]
        exact (sum_tail_eq_sum_succ rs).symm
      have hsub_eq : circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)]
          (ks₁ 0) -
          circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₂ 0) =
          (hierPos (n :: m :: rest) rs ks₂ -
            circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₂ 0)) -
            (hierPos (n :: m :: rest) rs ks₁ -
              circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₁ 0)) := by
        rw [heq]; ring
      have htri : ‖circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)]
          (ks₁ 0) -
          circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₂ 0)‖ ≤
          ‖hierPos (n :: m :: rest) rs ks₂ -
            circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₂ 0)‖ +
            ‖hierPos (n :: m :: rest) rs ks₁ -
              circleNode (rs 0) (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₁ 0)‖ := by
        rw [hsub_eq]; exact norm_sub_le _ _
      linarith [hchord, htri, hsub1, hsub2, habs, hgap 0]
    have htail : hierPos (m :: rest) (fun j ↦ rs j.succ) (fun j ↦ ks₁ j.succ) =
        hierPos (m :: rest) (fun j ↦ rs j.succ) (fun j ↦ ks₂ j.succ) := by
      simp only [hierPos_cons_cons, hk0] at heq
      have hrot_ne : shiftedRotation (rs 0)
          (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₂ 0) ≠ 0 := by
        intro h0
        have hn1 : ‖shiftedRotation (rs 0)
            (n :: m :: rest)[(0 : Fin (n :: m :: rest).length)] (ks₂ 0)‖ = 1 :=
          norm_shiftedRotation _ _ _
        rw [h0, norm_zero] at hn1
        norm_num at hn1
      exact mul_left_cancel₀ hrot_ne (add_left_cancel heq)
    have hrest := hierPos_injective_of_gap (m :: rest) (fun j ↦ rs j.succ)
      (fun j ↦ hrs j.succ) (fun j ↦ hns j.succ)
      (fun j ↦ by rw [sum_succ_tail_eq rs j]; exact hgap j.succ) htail
    funext j
    exact Fin.cases hk0 (fun j' ↦ congrFun hrest j') j

/-- First factor `(4 × 4)` in `Article.tex` eq. `(5.2)`. -/
def exAdj12Factor1 : Matrix (Fin 4) (Fin 4) BoolSemifield :=
  Matrix.of fun
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 3 => 1
    | _, _ => 0

/-- Second factor `(3 × 3)` in `Article.tex` eq. `(5.2)`. -/
def exAdj12Factor2 : Matrix (Fin 3) (Fin 3) BoolSemifield :=
  Matrix.of fun
    | 0, 0 | 1, 0 | 1, 1 | 2, 2 => 1
    | _, _ => 0

/-- Third factor `(2 × 2)` in `Article.tex` eq. `(5.2)`. -/
def exAdj12Factor3 : Matrix (Fin 2) (Fin 2) BoolSemifield :=
  Matrix.of fun
    | 0, 1 | 1, 0 => 1
    | _, _ => 0

/-- Concrete `24 × 24` Kronecker graph adjacency matrix `A₁ ⊗ A₂ ⊗ A₃` (`Article.tex:994`). -/
def exAdj12 : Matrix (Fin 24) (Fin 24) BoolSemifield :=
  kroneckerReindex exAdj12Factor1 (kroneckerReindex exAdj12Factor2 exAdj12Factor3)

/-- Leskovec arrowhead initiator matrix (`4 × 4`, `Article.tex:1037-1043`). -/
def leskovecArrowhead : Matrix (Fin 4) (Fin 4) BoolSemifield :=
  Matrix.of fun i j ↦ if i = 0 ∨ j = 0 ∨ i = j then 1 else 0

/-- Threefold Kronecker power of `leskovecArrowhead` (`64 × 64`, `Article.tex:1035`). -/
def leskovecArrowheadCube : Matrix (Fin 64) (Fin 64) BoolSemifield :=
  kroneckerReindex leskovecArrowhead (kroneckerReindex leskovecArrowhead leskovecArrowhead)

private theorem kroneckerReindex_congr_right_aux {α : Type*} [MulZeroOneClass α] {m n₁ n₂ : ℕ}
    (h : n₁ = n₂) (A : Matrix (Fin m) (Fin m) α) (B₁ : Matrix (Fin n₁) (Fin n₁) α)
    (B₂ : Matrix (Fin n₂) (Fin n₂) α)
    (hB : Matrix.reindex (finCongr h) (finCongr h) B₁ = B₂) :
    Matrix.reindex (finCongr (congrArg (m * ·) h)) (finCongr (congrArg (m * ·) h))
        (kroneckerReindex A B₁) =
      kroneckerReindex A B₂ := by
  subst h
  simp only [reindex_finCongr_rfl] at hB ⊢
  exact congrArg (kroneckerReindex A) hB

private theorem hasFactorization_triple {n₁ n₂ n₃ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) BoolSemifield)
    (A₂ : Matrix (Fin n₂) (Fin n₂) BoolSemifield)
    (A₃ : Matrix (Fin n₃) (Fin n₃) BoolSemifield) :
    HasFactorization (kroneckerReindex A₁ (kroneckerReindex A₂ A₃)) [n₁, n₂, n₃] := by
  rw [hasFactorization_def]
  let fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) :=
    [⟨n₁, A₁⟩, ⟨n₂, A₂⟩, ⟨n₃, A₃⟩]
  have hdim : kronDim fs = n₁ * (n₂ * n₃) := by simp [fs]
  refine ⟨fs, rfl, ?_⟩
  rw [isFactorization_def]
  refine ⟨hdim, ?_⟩
  have h3 : n₃ * 1 = n₃ := Nat.mul_one n₃
  have h23 : n₂ * (n₃ * 1) = n₂ * n₃ := congrArg (n₂ * ·) h3
  have h2 : Matrix.reindex (finCongr h23) (finCongr h23)
      (kroneckerReindex A₂ (kronProd [⟨n₃, A₃⟩])) = kroneckerReindex A₂ A₃ :=
    kroneckerReindex_congr_right_aux h3 A₂ (kronProd [⟨n₃, A₃⟩]) A₃ (kronProd_singleton A₃)
  have h123 : Matrix.reindex (finCongr hdim) (finCongr hdim) (kronProd fs) =
      kroneckerReindex A₁ (kroneckerReindex A₂ A₃) := by
    dsimp [fs]
    rw [kronProd_cons, kronProd_cons, Subsingleton.elim hdim (congrArg (n₁ * ·) h23)]
    exact kroneckerReindex_congr_right_aux h23 A₁ _ _ h2
  exact h123.symm

theorem exAdj12_hasFactorization : HasFactorization exAdj12 [4, 3, 2] :=
  hasFactorization_triple exAdj12Factor1 exAdj12Factor2 exAdj12Factor3

theorem leskovecArrowheadCube_hasFactorization :
    HasFactorization leskovecArrowheadCube [4, 4, 4] :=
  hasFactorization_triple leskovecArrowhead leskovecArrowhead leskovecArrowhead

end KroneckerGraphs

/-! ### 5.3 Quantum computing -/

section QuantumComputing

/-- Normalized Hilbert–Schmidt inner product `⟨A, B⟩ = (1 / n) * trace(Aᴴ B)`. -/
noncomputable def hsInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ((n : ℂ))⁻¹ * (Aᴴ * B).trace

theorem hsInner_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    hsInner A B = ((n : ℂ))⁻¹ * (Aᴴ * B).trace := by rfl

/-- Induced normalized Hilbert–Schmidt norm `‖A‖_H = √(⟨A, A⟩.re)`. -/
noncomputable def hsNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (hsInner A A).re

theorem hsNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    hsNorm A = Real.sqrt (hsInner A A).re := by rfl

private theorem hsInner_self_eq_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    hsInner A A = (((n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [hsInner_def, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hterm : ∀ i j : Fin n, star (A j i) * A j i = ((‖A j i‖ ^ 2 : ℝ) : ℂ) :=
    fun i j ↦ by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hterm, ← Complex.ofReal_sum]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]

theorem hsInner_self_im_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (hsInner A A).im = 0 := by
  rw [hsInner_self_eq_real, Complex.ofReal_im]

theorem hsInner_self_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (hsInner A A).re := by
  rw [hsInner_self_eq_real, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem hsNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (hsNorm A) ^ 2 = (hsInner A A).re :=
  Real.sq_sqrt (hsInner_self_nonneg A)

theorem hsInner_self_eq_ofReal_hsNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    hsInner A A = ((hsNorm A ^ 2 : ℝ) : ℂ) :=
  Complex.ext (by rw [hsNorm_sq, Complex.ofReal_re])
    (by rw [hsInner_self_im_zero, Complex.ofReal_im])

theorem hsNorm_eq_zero_iff {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    hsNorm A = 0 ↔ A = 0 := by
  rw [hsNorm_def, Real.sqrt_eq_zero (hsInner_self_nonneg A), hsInner_self_eq_real,
    Complex.ofReal_re]
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
  rw [mul_eq_zero, or_iff_right hn_pos.ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h; ext j i
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl i _; simp

theorem hsInner_add_right {n : ℕ} (A B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp only [hsInner_def, Matrix.trace_add, mul_add]

theorem hsInner_smul_right {n : ℕ} (c : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp only [hsInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

theorem hsInner_smul_left {n : ℕ} (c : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    hsInner (c • A) B = star c * hsInner A B := by
  simp only [hsInner_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]; ring

theorem hsInner_sum_right {ι : Type*} {n : ℕ} (s : Finset ι)
    (A : Matrix (Fin n) (Fin n) ℂ) (f : ι → Matrix (Fin n) (Fin n) ℂ) :
    hsInner A (∑ i ∈ s, f i) = ∑ i ∈ s, hsInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsInner_def]
  | @insert a s ha ih => simp [Finset.sum_insert ha, hsInner_add_right, ih]

theorem hsNorm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    hsNorm (c • A) = ‖c‖ * hsNorm A := by
  rw [hsNorm_def, hsInner_smul_left, hsInner_smul_right]
  have hc : (starRingEnd ℂ) c * c = (‖c‖ : ℂ) ^ 2 := Complex.conj_mul' c
  have hmul : star c * (c * hsInner A A) = (((‖c‖ ^ 2 : ℝ) : ℂ)) * hsInner A A := by
    rw [← mul_assoc]
    change (starRingEnd ℂ) c * c * hsInner A A = _
    rw [hc, Complex.ofReal_pow]
  have hnn : 0 ≤ hsNorm A := Real.sqrt_nonneg _
  rw [hmul, hsInner_self_eq_ofReal_hsNorm_sq, ← Complex.ofReal_mul, Complex.ofReal_re,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c), Real.sqrt_sq hnn]

private theorem conjTranspose_kroneckerReindex {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) :
    (kroneckerReindex A B)ᴴ = kroneckerReindex Aᴴ Bᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, kroneckerReindex_apply, star_mul']

private theorem trace_kroneckerReindex {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) :
    (kroneckerReindex A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_equiv finProdFinEquiv.symm (fun i ↦ (kroneckerReindex A B) i i)
      (fun p : Fin n₁ × Fin n₂ ↦ A p.1 p.1 * B p.2 p.2)
      (fun i ↦ by
        rcases finProdFinEquiv.surjective i with ⟨⟨i₁, i₂⟩, rfl⟩
        rw [Equiv.symm_apply_apply]
        exact kroneckerReindex_apply_finProdFinEquiv A B i₁ i₂ i₁ i₂)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Multiplicativity of the normalized Hilbert–Schmidt inner product under `kroneckerReindex`. -/
theorem hsInner_kroneckerReindex {n₁ n₂ : ℕ}
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) ℂ) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) ℂ) :
    hsInner (kroneckerReindex A₁ B₁) (kroneckerReindex A₂ B₂) =
      hsInner A₁ A₂ * hsInner B₁ B₂ := by
  rw [hsInner_def, conjTranspose_kroneckerReindex, ← kroneckerReindex_mul,
    trace_kroneckerReindex, hsInner_def, hsInner_def]
  push_cast; rw [mul_inv]; ring

/-- Multiplicativity of `hsNorm` under `kroneckerReindex`. -/
theorem hsNorm_kroneckerReindex {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₂) (Fin n₂) ℂ) :
    hsNorm (kroneckerReindex A B) = hsNorm A * hsNorm B := by
  rw [hsNorm_def, hsInner_kroneckerReindex, Complex.mul_re, hsInner_self_im_zero,
    hsInner_self_im_zero, mul_zero, sub_zero, Real.sqrt_mul (hsInner_self_nonneg A),
    hsNorm_def, hsNorm_def]

/-- Controlled-NOT (`CNOT`) matrix on 2 qubits (`Article.tex:1060-1067`). -/
def cnotMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun
    | 0, 0 | 1, 1 | 2, 3 | 3, 2 => 1
    | _, _ => 0

theorem cnotMatrix_mem_unitaryGroup : cnotMatrix ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cnotMatrix, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_four]

/-- The 2-qubit `CNOT` unitary gate in `Matrix.unitaryGroup (Fin 4) ℂ`. -/
def cnotGate : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨cnotMatrix, cnotMatrix_mem_unitaryGroup⟩

theorem cnotGate_entangling :
    ¬ ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (cnotGate : Matrix (Fin 4) (Fin 4) ℂ) = kroneckerReindex A B := by
  rintro ⟨A, B, h⟩
  have hp00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) :=
    Fin.ext (by simp [finProdFinEquiv])
  have hp01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) :=
    Fin.ext (by simp [finProdFinEquiv])
  have hp10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) :=
    Fin.ext (by simp [finProdFinEquiv])
  have hp11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) :=
    Fin.ext (by simp [finProdFinEquiv])
  have h00 : A 0 0 * B 0 0 = 1 := by
    have h' := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦
      M (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
        (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))) h.symm
    rw [kroneckerReindex_apply_finProdFinEquiv, hp00] at h'
    simpa [cnotGate, cnotMatrix] using h'
  have h32 : A 1 1 * B 1 0 = 1 := by
    have h' := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦
      M (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))
        (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))) h.symm
    rw [kroneckerReindex_apply_finProdFinEquiv, hp11, hp10] at h'
    simpa [cnotGate, cnotMatrix] using h'
  have h10 : A 0 0 * B 1 0 = 0 := by
    have h' := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦
      M (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))
        (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))) h.symm
    rw [kroneckerReindex_apply_finProdFinEquiv, hp01, hp00] at h'
    simpa [cnotGate, cnotMatrix] using h'
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one h00)
    (right_ne_zero_of_mul_eq_one h32) h10

/-- Single-qubit Pauli basis `σ₁ = I, σ₂ = X, σ₃ = Y, σ₄ = Z` indexed by `Fin 4`
(`Article.tex:1070-1093`), reusing `QuantumInformation.{pauliXMatC, pauliYMat, pauliZMatC}`. -/
noncomputable def pauliMatrix : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, QuantumInformation.pauliXMatC, QuantumInformation.pauliYMat, QuantumInformation.pauliZMatC]

theorem pauliMatrix_mem_unitaryGroup (i : Fin 4) :
    pauliMatrix i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  fin_cases i
  · exact one_mem _
  · simpa [pauliMatrix, QuantumInformation.pauliXMatC_def] using
      QuantumInformation.pauliXMat_map_mem_unitaryGroup
  · simpa [pauliMatrix] using QuantumInformation.pauliYMat_mem_unitaryGroup
  · simpa [pauliMatrix, QuantumInformation.pauliZMatC_def] using
      QuantumInformation.pauliZMat_map_mem_unitaryGroup

theorem pauliMatrix_orthonormal (i₁ i₂ : Fin 4) :
    hsInner (pauliMatrix i₁) (pauliMatrix i₂) = if i₁ = i₂ then 1 else 0 := by
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp [hsInner_def, pauliMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I, QuantumInformation.pauliXMatC_apply, QuantumInformation.pauliZMatC_apply,
      QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
      QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
      QuantumInformation.pauliYMat_apply_zero_zero, QuantumInformation.pauliYMat_apply_zero_one,
      QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliYMat_apply_one_one,
      QuantumInformation.pauliZMat_apply_zero_zero, QuantumInformation.pauliZMat_apply_zero_one,
      QuantumInformation.pauliZMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_one] <;>
    norm_num

theorem pauliMatrix_expansion (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ i : Fin 4, hsInner (pauliMatrix i) A • pauliMatrix i := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Fin.sum_univ_four, hsInner_def, pauliMatrix, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, QuantumInformation.pauliXMatC_apply, QuantumInformation.pauliZMatC_apply,
      QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
      QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
      QuantumInformation.pauliYMat_apply_zero_zero, QuantumInformation.pauliYMat_apply_zero_one,
      QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliYMat_apply_one_one,
      QuantumInformation.pauliZMat_apply_zero_zero, QuantumInformation.pauliZMat_apply_zero_one,
      QuantumInformation.pauliZMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_one] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Two-qubit Pauli basis matrices `σ_i ⊗ σ_j` (`Article.tex:1094`). -/
noncomputable def pauliKron (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  kroneckerReindex (pauliMatrix i) (pauliMatrix j)

theorem pauliKron_def (i j : Fin 4) :
    pauliKron i j = kroneckerReindex (pauliMatrix i) (pauliMatrix j) := by rfl

theorem pauliKron_orthonormal (i₁ j₁ i₂ j₂ : Fin 4) :
    hsInner (pauliKron i₁ j₁) (pauliKron i₂ j₂) =
      if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
  rw [pauliKron_def, pauliKron_def, hsInner_kroneckerReindex,
    pauliMatrix_orthonormal, pauliMatrix_orthonormal]
  split_ifs <;> simp_all

theorem pauliKron_expansion (U : Matrix (Fin 4) (Fin 4) ℂ) :
    U = ∑ i : Fin 4, ∑ j : Fin 4, hsInner (pauliKron i j) U • pauliKron i j := by
  have hsingle : ∀ (r₁ c₁ r₂ c₂ : Fin 2) (z : ℂ),
      kroneckerReindex (Matrix.single r₁ c₁ z) (Matrix.single r₂ c₂ (1 : ℂ)) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          hsInner (pauliKron i j)
            (kroneckerReindex (Matrix.single r₁ c₁ z) (Matrix.single r₂ c₂ (1 : ℂ))) •
            pauliKron i j := by
    intro r₁ c₁ r₂ c₂ z
    conv_lhs =>
      rw [pauliMatrix_expansion (Matrix.single r₁ c₁ z),
        pauliMatrix_expansion (Matrix.single r₂ c₂ (1 : ℂ)), kroneckerReindex_sum_left]
    simp_rw [kroneckerReindex_sum_right, smul_kroneckerReindex, kroneckerReindex_smul,
      smul_smul, pauliKron_def, hsInner_kroneckerReindex]
  have hU : U = ∑ r : Fin 4, ∑ c : Fin 4, Matrix.single r c (U r c) := by
    apply Matrix.ext
    intro r c
    simp only [Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single c (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have h4 : ∀ k : Fin 4,
      finProdFinEquiv (Fin.divNat (m := 2) (n := 2) k,
        Fin.modNat (m := 2) (n := 2) k) = k :=
    fun k ↦ (finProdFinEquiv (m := 2) (n := 2)).apply_symm_apply k
  let T : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun r c ↦
    kroneckerReindex
      (Matrix.single (Fin.divNat (m := 2) (n := 2) r)
        (Fin.divNat (m := 2) (n := 2) c) (U r c))
      (Matrix.single (Fin.modNat (m := 2) (n := 2) r)
        (Fin.modNat (m := 2) (n := 2) c) (1 : ℂ))
  have hU' : U = ∑ r : Fin 4, ∑ c : Fin 4, T r c := by
    conv_lhs => rw [hU]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp [T]
    rw [kroneckerReindex_single, mul_one, h4 r, h4 c]
  have h1 : (∑ r : Fin 4, ∑ c : Fin 4, T r c) =
      ∑ r : Fin 4, ∑ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        hsInner (pauliKron i j) (T r c) • pauliKron i j :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ hsingle _ _ _ _ (U r c)
  have h2 : (∑ r : Fin 4, ∑ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      hsInner (pauliKron i j) (T r c) • pauliKron i j) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
        hsInner (pauliKron i j) (T r c) • pauliKron i j := by
    calc
      (∑ r : Fin 4, ∑ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          hsInner (pauliKron i j) (T r c) • pauliKron i j)
        = ∑ r : Fin 4, ∑ i : Fin 4, ∑ c : Fin 4, ∑ j : Fin 4,
            hsInner (pauliKron i j) (T r c) • pauliKron i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4, ∑ j : Fin 4,
            hsInner (pauliKron i j) (T r c) • pauliKron i j := Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ r : Fin 4, ∑ j : Fin 4, ∑ c : Fin 4,
            hsInner (pauliKron i j) (T r c) • pauliKron i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
            hsInner (pauliKron i j) (T r c) • pauliKron i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  calc
    U = ∑ r : Fin 4, ∑ c : Fin 4, T r c := hU'
    _ = ∑ r : Fin 4, ∑ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          hsInner (pauliKron i j) (T r c) • pauliKron i j := h1
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
          hsInner (pauliKron i j) (T r c) • pauliKron i j := h2
    _ = ∑ i : Fin 4, ∑ j : Fin 4, hsInner (pauliKron i j) U • pauliKron i j := by
      conv_rhs => rw [hU']
      simp_rw [hsInner_sum_right, Finset.sum_smul]

/-- A 4×4 matrix is separable (`U = A ⊗ B`) if and only if its Pauli-basis coefficient matrix
`α_{ij} = ⟨σ_i ⊗ σ_j, U⟩` has rank at most 1 (`α_{ij} = a_i b_j`). -/
theorem separable_iff_pauliCoeff_rank_le_one (U : Matrix (Fin 4) (Fin 4) ℂ) :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, U = kroneckerReindex A B) ↔
      ∃ a b : Fin 4 → ℂ, ∀ i j, hsInner (pauliKron i j) U = a i * b j := by
  constructor
  · rintro ⟨A, B, rfl⟩
    exact ⟨fun i ↦ hsInner (pauliMatrix i) A, fun j ↦ hsInner (pauliMatrix j) B,
      fun i j ↦ by rw [pauliKron_def, hsInner_kroneckerReindex]⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨∑ i : Fin 4, a i • pauliMatrix i, ∑ j : Fin 4, b j • pauliMatrix j, ?_⟩
    conv_lhs => rw [pauliKron_expansion U]
    simp_rw [hab, kroneckerReindex_sum_left, kroneckerReindex_sum_right,
      smul_kroneckerReindex, kroneckerReindex_smul, smul_smul, pauliKron_def]

/-- For a separable unitary 2-qubit gate, both rank-1 Pauli-coefficient vectors are nonzero. -/
theorem separable_unitary_pauliCoeff_ne_zero {U : Matrix (Fin 4) (Fin 4) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ) {a b : Fin 4 → ℂ}
    (hab : ∀ i j, hsInner (pauliKron i j) U = a i * b j) :
    a ≠ 0 ∧ b ≠ 0 := by
  have hUne : U ≠ 0 := fun h0 ↦ by
    rw [Matrix.mem_unitaryGroup_iff, h0, zero_mul] at hU; exact zero_ne_one hU
  exact ⟨fun ha ↦ hUne (by rw [pauliKron_expansion U]; simp [hab, ha]),
    fun hb ↦ hUne (by rw [pauliKron_expansion U]; simp [hab, hb])⟩

private theorem exists_diag_mul_self_ne_zero {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ≠ 0) : ∃ k : Fin n, (Vᴴ * V) k k ≠ 0 := by
  by_contra h
  push Not at h
  apply hV
  apply Matrix.ext
  intro r k
  rw [Matrix.zero_apply]
  have hk := h k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hk
  have hterm : ∀ i : Fin n, star (V i k) * V i k = ((‖V i k‖ ^ 2 : ℝ) : ℂ) :=
    fun i ↦ by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hterm, ← Complex.ofReal_sum] at hk
  have hsum : (∑ i : Fin n, ‖V i k‖ ^ 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp hk
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum r
    (Finset.mem_univ r)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr)

private theorem mem_unitaryGroup_of_conjTranspose_mul_eq_one {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : Wᴴ * W = 1) :
    W ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact mul_eq_one_comm.mp hW

/-- If `V₁ ⊗ V₂` is unitary (`0 < n₁, n₂`), then normalizing each factor by its
Hilbert–Schmidt norm yields unitary matrices (`Article.tex:1111`). -/
theorem unitary_kronecker_factors_normalized {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {V₁ : Matrix (Fin n₁) (Fin n₁) ℂ} {V₂ : Matrix (Fin n₂) (Fin n₂) ℂ}
    (hV : kroneckerReindex V₁ V₂ ∈ Matrix.unitaryGroup (Fin (n₁ * n₂)) ℂ) :
    ((hsNorm V₁ : ℂ)⁻¹ • V₁) ∈ Matrix.unitaryGroup (Fin n₁) ℂ ∧
      ((hsNorm V₂ : ℂ)⁻¹ • V₂) ∈ Matrix.unitaryGroup (Fin n₂) ℂ := by
  have hunit' : (kroneckerReindex V₁ V₂)ᴴ * kroneckerReindex V₁ V₂ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hV
    exact mul_eq_one_comm.mp hV
  have hkron1 : kroneckerReindex (V₁ᴴ * V₁) (V₂ᴴ * V₂) =
      kroneckerReindex (1 : Matrix (Fin n₁) (Fin n₁) ℂ) (1 : Matrix (Fin n₂) (Fin n₂) ℂ) := by
    rw [conjTranspose_kroneckerReindex, ← kroneckerReindex_mul] at hunit'
    simpa [kroneckerReindex_one_one] using hunit'
  have hhs1 : hsInner V₁ V₁ * hsInner V₂ V₂ = 1 := by
    rw [← hsInner_kroneckerReindex, hsInner_def, hunit', Matrix.trace_one, Fintype.card_fin]
    exact inv_mul_cancel₀ (by exact_mod_cast Nat.mul_ne_zero hn₁.ne' hn₂.ne')
  have hne1 : hsInner V₁ V₁ ≠ 0 := left_ne_zero_of_mul_eq_one hhs1
  have hne2 : hsInner V₂ V₂ ≠ 0 := right_ne_zero_of_mul_eq_one hhs1
  have hV1ne : V₁ ≠ 0 := fun h0 ↦ absurd (by rw [h0, hsInner_def]; simp) hne1
  have hV2ne : V₂ ≠ 0 := fun h0 ↦ absurd (by rw [h0, hsInner_def]; simp) hne2
  obtain ⟨k₂, hk₂⟩ := exists_diag_mul_self_ne_zero hV2ne
  obtain ⟨k₁, hk₁⟩ := exists_diag_mul_self_ne_zero hV1ne
  have hV1mul : V₁ᴴ * V₁ = ((hsNorm V₁ : ℂ) ^ 2) • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) := by
    have hscalar : V₁ᴴ * V₁ = ((V₂ᴴ * V₂) k₂ k₂)⁻¹ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) := by
      ext i j
      have hcomp := congrArg
        (fun M ↦ M (finProdFinEquiv (i, k₂)) (finProdFinEquiv (j, k₂))) hkron1
      simp only [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply_eq, mul_one] at hcomp
      rw [Matrix.smul_apply, smul_eq_mul, ← hcomp]; field_simp [hk₂]
    have htr : hsInner V₁ V₁ = ((V₂ᴴ * V₂) k₂ k₂)⁻¹ := by
      rw [hsInner_def, hscalar, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      have hn1_ne : (n₁ : ℂ) ≠ 0 := by exact_mod_cast hn₁.ne'
      field_simp [hn1_ne]
    rw [← htr, hsInner_self_eq_ofReal_hsNorm_sq] at hscalar
    push_cast at hscalar; exact hscalar
  have hV2mul : V₂ᴴ * V₂ = ((hsNorm V₂ : ℂ) ^ 2) • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) := by
    have hscalar : V₂ᴴ * V₂ = ((V₁ᴴ * V₁) k₁ k₁)⁻¹ • (1 : Matrix (Fin n₂) (Fin n₂) ℂ) := by
      ext i j
      have hcomp := congrArg
        (fun M ↦ M (finProdFinEquiv (k₁, i)) (finProdFinEquiv (k₁, j))) hkron1
      simp only [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply_eq, one_mul] at hcomp
      rw [Matrix.smul_apply, smul_eq_mul, ← hcomp]; field_simp [hk₁]
    have htr : hsInner V₂ V₂ = ((V₁ᴴ * V₁) k₁ k₁)⁻¹ := by
      rw [hsInner_def, hscalar, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      have hn2_ne : (n₂ : ℂ) ≠ 0 := by exact_mod_cast hn₂.ne'
      field_simp [hn2_ne]
    rw [← htr, hsInner_self_eq_ofReal_hsNorm_sq] at hscalar
    push_cast at hscalar; exact hscalar
  have hnorm1_ne : (hsNorm V₁ : ℂ) ≠ 0 := fun h0 ↦ hne1 <| by
    rw [hsInner_self_eq_ofReal_hsNorm_sq]; simp [show hsNorm V₁ = 0 from by exact_mod_cast h0]
  have hnorm2_ne : (hsNorm V₂ : ℂ) ≠ 0 := fun h0 ↦ hne2 <| by
    rw [hsInner_self_eq_ofReal_hsNorm_sq]; simp [show hsNorm V₂ = 0 from by exact_mod_cast h0]
  refine ⟨mem_unitaryGroup_of_conjTranspose_mul_eq_one ?_,
      mem_unitaryGroup_of_conjTranspose_mul_eq_one ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV1mul, smul_smul]
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [show (hsNorm V₁ : ℂ)⁻¹ * (hsNorm V₁ : ℂ)⁻¹ * (hsNorm V₁ : ℂ) ^ 2 = 1 by
      field_simp [hnorm1_ne], one_smul]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV2mul, smul_smul]
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [show (hsNorm V₂ : ℂ)⁻¹ * (hsNorm V₂ : ℂ)⁻¹ * (hsNorm V₂ : ℂ) ^ 2 = 1 by
      field_simp [hnorm2_ne], one_smul]

/-- Three-factor unitary normalization corollary (`V = V₁ ⊗ V₂ ⊗ V₃`, `Article.tex:1109-1111`). -/
theorem unitary_kronecker_three_factors_normalized {n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    {V₁ : Matrix (Fin n₁) (Fin n₁) ℂ} {V₂ : Matrix (Fin n₂) (Fin n₂) ℂ}
    {V₃ : Matrix (Fin n₃) (Fin n₃) ℂ}
    (hV : kroneckerReindex V₁ (kroneckerReindex V₂ V₃) ∈
      Matrix.unitaryGroup (Fin (n₁ * (n₂ * n₃))) ℂ) :
    ((hsNorm V₁ : ℂ)⁻¹ • V₁) ∈ Matrix.unitaryGroup (Fin n₁) ℂ ∧
      ((hsNorm V₂ : ℂ)⁻¹ • V₂) ∈ Matrix.unitaryGroup (Fin n₂) ℂ ∧
      ((hsNorm V₃ : ℂ)⁻¹ • V₃) ∈ Matrix.unitaryGroup (Fin n₃) ℂ := by
  obtain ⟨h1, h23⟩ := unitary_kronecker_factors_normalized hn₁ (Nat.mul_pos hn₂ hn₃) hV
  let c : ℝ := hsNorm (kroneckerReindex V₂ V₃)
  have hc_pos : 0 < c := by
    by_contra hle
    have hc0 : c = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
    have hmem := h23
    rw [show ((c : ℂ)⁻¹ • kroneckerReindex V₂ V₃) = 0 by simp [hc0],
      Matrix.mem_unitaryGroup_iff, zero_mul] at hmem
    have h01 := congrArg (fun M ↦ M ⟨0, Nat.mul_pos hn₂ hn₃⟩ ⟨0, Nat.mul_pos hn₂ hn₃⟩) hmem
    simp at h01
  have h23' : kroneckerReindex ((c : ℂ)⁻¹ • V₂) V₃ ∈ Matrix.unitaryGroup (Fin (n₂ * n₃)) ℂ := by
    rwa [smul_kroneckerReindex]
  obtain ⟨h2, h3⟩ := unitary_kronecker_factors_normalized hn₂ hn₃ h23'
  have h2_eq : (hsNorm ((c : ℂ)⁻¹ • V₂) : ℂ)⁻¹ • ((c : ℂ)⁻¹ • V₂) = (hsNorm V₂ : ℂ)⁻¹ • V₂ := by
    rw [hsNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, smul_smul]
    congr 1; push_cast
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    field_simp [hc_ne]
  exact ⟨h1, h2_eq ▸ h2, h3⟩

/-- Kronecker product of two unitary matrices is unitary. -/
def kroneckerUnitary {n₁ n₂ : ℕ} (U₁ : Matrix.unitaryGroup (Fin n₁) ℂ)
    (U₂ : Matrix.unitaryGroup (Fin n₂) ℂ) : Matrix.unitaryGroup (Fin (n₁ * n₂)) ℂ :=
  ⟨kroneckerReindex U₁.1 U₂.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_kroneckerReindex,
      ← kroneckerReindex_mul]
    have h1 := U₁.2; have h2 := U₂.2
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h1 h2
    rw [h1, h2, kroneckerReindex_one_one]⟩

/-- Single-qubit Hadamard gate in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def hadamardGate : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨QuantumInformation.hadamardMat, QuantumInformation.hadamardMat_mem_unitaryGroup⟩

private def toffoliSwap (i : Fin 8) : Fin 8 :=
  if i = 6 then 7 else if i = 7 then 6 else i

private theorem toffoliSwap_involutive (i : Fin 8) : toffoliSwap (toffoliSwap i) = i := by
  fin_cases i <;> rfl

/-- Three-qubit Toffoli (`CCNOT`) permutation matrix (`8 × 8`). -/
def toffoliMatrix : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j ↦ if toffoliSwap i = j then 1 else 0

theorem toffoliMatrix_mem_unitaryGroup :
    toffoliMatrix ∈ Matrix.unitaryGroup (Fin 8) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, toffoliMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hconj : ∀ k : Fin 8, star (if toffoliSwap j = k then (1 : ℂ) else 0) =
      if toffoliSwap j = k then 1 else 0 := fun k ↦ by
    split_ifs <;> simp
  simp_rw [hconj]
  rw [Finset.sum_eq_single (toffoliSwap i)
      (fun k _ hk ↦ by simp [hk.symm])
      (fun hk ↦ absurd (Finset.mem_univ _) hk)]
  have hiff : toffoliSwap j = toffoliSwap i ↔ i = j :=
    ⟨fun h ↦ by rw [← toffoliSwap_involutive i, ← toffoliSwap_involutive j, h],
     fun h ↦ h ▸ rfl⟩
  simp [hiff]

/-- Three-qubit Toffoli (`CCNOT`) unitary gate in `Matrix.unitaryGroup (Fin 8) ℂ`. -/
def toffoliGate : Matrix.unitaryGroup (Fin 8) ℂ :=
  ⟨toffoliMatrix, toffoliMatrix_mem_unitaryGroup⟩

/-- First 2-qubit block (`CNOT * (H ⊗ I₂)`) of the synthetic 6-qubit circuit (`circuit.pdf`). -/
noncomputable def circuitV₁ : Matrix.unitaryGroup (Fin 4) ℂ :=
  cnotGate * kroneckerUnitary hadamardGate (1 : Matrix.unitaryGroup (Fin 2) ℂ)

/-- Second 3-qubit block (`CCNOT * (X ⊗ I₄)`) of the synthetic 6-qubit circuit (`circuit.pdf`). -/
noncomputable def circuitV₂ : Matrix.unitaryGroup (Fin 8) ℂ :=
  toffoliGate *
    kroneckerUnitary ⟨pauliMatrix 1, pauliMatrix_mem_unitaryGroup 1⟩
      (1 : Matrix.unitaryGroup (Fin 4) ℂ)

/-- Third 1-qubit block (`Y`) of the synthetic 6-qubit circuit (`circuit.pdf`). -/
noncomputable def circuitV₃ : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauliMatrix 2, pauliMatrix_mem_unitaryGroup 2⟩

/-- Full 6-qubit synthetic quantum circuit `V = V₁ ⊗ V₂ ⊗ V₃ ∈ U(64)` (`Article.tex:1100-1110`). -/
noncomputable def circuitV : Matrix.unitaryGroup (Fin 64) ℂ :=
  kroneckerUnitary circuitV₁ (kroneckerUnitary circuitV₂ circuitV₃)

private def circuitV1_nz (r c : Fin 4) : Bool :=
  (r == 0 && (c == 0 || c == 2)) || (r == 1 && (c == 1 || c == 3)) ||
    (r == 2 && (c == 1 || c == 3)) || (r == 3 && (c == 0 || c == 2))

private def circuitV2_nz (r c : Fin 8) : Bool :=
  toffoliSwap r == finProdFinEquiv
    (1 - Fin.divNat (m := 2) (n := 4) c, Fin.modNat (m := 2) (n := 4) c)

private def circuitV_nz (r c : Fin 64) : Bool :=
  circuitV1_nz (Fin.divNat (m := 4) (n := 16) r) (Fin.divNat (m := 4) (n := 16) c) &&
    circuitV2_nz (Fin.divNat (m := 8) (n := 2) (Fin.modNat (m := 4) (n := 16) r))
      (Fin.divNat (m := 8) (n := 2) (Fin.modNat (m := 4) (n := 16) c)) &&
    (Fin.modNat (m := 8) (n := 2) (Fin.modNat (m := 4) (n := 16) r) !=
      Fin.modNat (m := 8) (n := 2) (Fin.modNat (m := 4) (n := 16) c))

private theorem circuitV₁_nonzero_iff (r c : Fin 4) :
    circuitV₁.1 r c ≠ 0 ↔ circuitV1_nz r c = true := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  have hd : ∀ k : Fin 4, Fin.divNat (m := 2) (n := 2) k = ![0, 0, 1, 1] k :=
    fun k ↦ by fin_cases k <;> decide
  have hm : ∀ k : Fin 4, Fin.modNat (m := 2) (n := 2) k = ![0, 1, 0, 1] k :=
    fun k ↦ by fin_cases k <;> decide
  have h1 : ∀ a b : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) a b = if a = b then 1 else 0 :=
    fun a b ↦ Matrix.one_apply
  fin_cases r <;> fin_cases c <;>
    simp [circuitV₁, cnotGate, cnotMatrix, kroneckerUnitary, hadamardGate,
      QuantumInformation.hadamardMat_apply, Matrix.mul_apply, Fin.sum_univ_four,
      kroneckerReindex_apply, hd, hm, h1, hsqrt, circuitV1_nz]

private theorem circuitV₂_nonzero_iff (r c : Fin 8) :
    circuitV₂.1 r c ≠ 0 ↔ circuitV2_nz r c = true := by
  let k₀ : Fin 8 := finProdFinEquiv
    (1 - Fin.divNat (m := 2) (n := 4) c, Fin.modNat (m := 2) (n := 4) c)
  have hd_eq : Fin.divNat (m := 2) (n := 4) k₀ = 1 - Fin.divNat (m := 2) (n := 4) c :=
    congrArg Prod.fst ((finProdFinEquiv (m := 2) (n := 4)).symm_apply_apply _)
  have hm_eq : Fin.modNat (m := 2) (n := 4) k₀ = Fin.modNat (m := 2) (n := 4) c :=
    congrArg Prod.snd ((finProdFinEquiv (m := 2) (n := 4)).symm_apply_apply _)
  have hpauli : ∀ a b : Fin 2, pauliMatrix 1 a b = if a = 1 - b then 1 else 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [pauliMatrix, QuantumInformation.pauliXMatC_apply,
        QuantumInformation.pauliXMat_apply_zero_zero,
        QuantumInformation.pauliXMat_apply_zero_one,
        QuantumInformation.pauliXMat_apply_one_zero,
        QuantumInformation.pauliXMat_apply_one_one]
  have hterm : ∀ k : Fin 8,
      toffoliMatrix r k *
          (pauliMatrix 1 (Fin.divNat (m := 2) (n := 4) k)
              (Fin.divNat (m := 2) (n := 4) c) *
            (1 : Matrix (Fin 4) (Fin 4) ℂ)
              (Fin.modNat (m := 2) (n := 4) k) (Fin.modNat (m := 2) (n := 4) c)) =
        if k = k₀ then toffoliMatrix r k else 0 := by
    intro k
    rw [hpauli, Matrix.one_apply]
    by_cases hk : k = k₀
    · subst hk; simp [hd_eq, hm_eq]
    · rw [ite_eq_right hk]
      by_cases hd : Fin.divNat (m := 2) (n := 4) k = 1 - Fin.divNat (m := 2) (n := 4) c
      · have hm : Fin.modNat (m := 2) (n := 4) k ≠ Fin.modNat (m := 2) (n := 4) c := by
          intro hm
          apply hk
          rw [← (finProdFinEquiv (m := 2) (n := 4)).apply_symm_apply k]
          exact congrArg (finProdFinEquiv (m := 2) (n := 4)) (Prod.ext hd hm)
        simp [hd, hm]
      · simp [hd]
  have hentry : circuitV₂.1 r c = if toffoliSwap r = k₀ then 1 else 0 := by
    change (toffoliMatrix *
        kroneckerReindex (pauliMatrix 1) (1 : Matrix (Fin 4) (Fin 4) ℂ)) r c = _
    rw [Matrix.mul_apply]
    simp_rw [kroneckerReindex_apply, hterm]
    rw [Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [hk])
      (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
    simp [toffoliMatrix, eq_comm]
  rw [hentry]
  simp only [circuitV2_nz, beq_iff_eq, k₀]
  split_ifs with h <;> simp [h]

private theorem circuitV₃_nonzero_iff (r c : Fin 2) :
    circuitV₃.1 r c ≠ 0 ↔ (r != c) = true := by
  fin_cases r <;> fin_cases c <;>
    simp [circuitV₃, pauliMatrix, QuantumInformation.pauliYMat_apply_zero_zero,
      QuantumInformation.pauliYMat_apply_zero_one,
      QuantumInformation.pauliYMat_apply_one_zero,
      QuantumInformation.pauliYMat_apply_one_one]

private theorem toBinaryMatrix_circuitV_eq_one_iff (r c : Fin 64) :
    toBinaryMatrix circuitV.1 r c = 1 ↔ circuitV_nz r c = true := by
  change toBinaryMatrix (kroneckerReindex circuitV₁.1
    (kroneckerReindex circuitV₂.1 circuitV₃.1)) r c = 1 ↔ _
  rw [toBinaryMatrix_kroneckerReindex, toBinaryMatrix_kroneckerReindex,
    kroneckerReindex_apply, kroneckerReindex_apply, boolSemifield_mul_eq_one_iff,
    boolSemifield_mul_eq_one_iff]
  simp only [toBinaryMatrix_eq_one_iff, circuitV₁_nonzero_iff, circuitV₂_nonzero_iff,
    circuitV₃_nonzero_iff, circuitV_nz, Bool.and_eq_true, and_assoc]

private theorem toBinaryMatrix_circuitV_eq_zero_iff (r c : Fin 64) :
    toBinaryMatrix circuitV.1 r c = 0 ↔ circuitV_nz r c = false := by
  rw [← BoolSemifield.ne_one_iff_eq_zero, ne_eq, toBinaryMatrix_circuitV_eq_one_iff,
    Bool.not_eq_true]

private theorem not_hasPairFactorization_of_rect {n₁ n₂ : ℕ} (hn : n₁ * n₂ = 64)
    {A : Matrix (Fin 64) (Fin 64) BoolSemifield} (i₁ j₁ i₂ j₂ : Fin 64)
    (h1 : A i₁ j₁ = 1) (h2 : A i₂ j₂ = 1)
    (h0 : A (finCongr hn (finProdFinEquiv
          ((finCongr hn.symm i₁).divNat, (finCongr hn.symm i₂).modNat)))
        (finCongr hn (finProdFinEquiv
          ((finCongr hn.symm j₁).divNat, (finCongr hn.symm j₂).modNat))) = 0) :
    ¬ HasPairFactorization A n₁ n₂ := by
  rw [hasPairFactorization_def]
  rintro ⟨h', A₁, A₂, hA⟩
  rw [Subsingleton.elim h' hn] at hA
  rw [hA] at h1 h2 h0
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerReindex_apply] at h1 h2 h0
  have hinv : ∀ x : Fin (n₁ * n₂), (finCongr hn).symm (finCongr hn x) = x := fun x ↦ by
    ext; simp
  rw [hinv, hinv] at h0
  have hd : ∀ p : Fin n₁ × Fin n₂, (finProdFinEquiv p).divNat = p.1 := fun p ↦
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)
  have hm : ∀ p : Fin n₁ × Fin n₂, (finProdFinEquiv p).modNat = p.2 := fun p ↦
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply p)
  rw [hd, hd, hm, hm] at h0
  have ha1 : A₁ ((finCongr hn).symm i₁).divNat ((finCongr hn).symm j₁).divNat = 1 :=
    (boolSemifield_mul_eq_one_iff.mp h1).1
  have hb2 : A₂ ((finCongr hn).symm i₂).modNat ((finCongr hn).symm j₂).modNat = 1 :=
    (boolSemifield_mul_eq_one_iff.mp h2).2
  change _ * _ = 0 at h0
  rw [show (finCongr hn.symm i₁).divNat = ((finCongr hn).symm i₁).divNat from rfl,
    show (finCongr hn.symm j₁).divNat = ((finCongr hn).symm j₁).divNat from rfl,
    show (finCongr hn.symm i₂).modNat = ((finCongr hn).symm i₂).modNat from rfl,
    show (finCongr hn.symm j₂).modNat = ((finCongr hn).symm j₂).modNat from rfl,
    ha1, hb2, mul_one] at h0
  exact one_ne_zero h0

private theorem compatiblePairs_64 :
    compatiblePairs 64 = {(2, 32), (4, 16), (8, 8), (16, 4), (32, 2)} := by
  ext ⟨a, b⟩
  rw [mem_compatiblePairs_iff]
  constructor
  · rintro ⟨hmul, ha, hb⟩
    have ha_le : a ≤ 32 := by nlinarith
    have hdiv : 64 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b, hmul.symm⟩
    have hdec : ∀ x ∈ Finset.Icc 2 32,
        64 % x = 0 → x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 16 ∨ x = 32 := by decide
    rcases hdec a (Finset.mem_Icc.mpr ⟨ha, ha_le⟩) hdiv with rfl | rfl | rfl | rfl | rfl <;>
      simp_all <;> omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem factorPairs_circuitV :
    factorPairs (toBinaryMatrix circuitV.1) = {(4, 16), (32, 2)} := by
  have h416 : HasPairFactorization (toBinaryMatrix circuitV.1) 4 16 := by
    rw [hasPairFactorization_def]
    refine ⟨rfl, toBinaryMatrix circuitV₁.1,
      toBinaryMatrix (kroneckerUnitary circuitV₂ circuitV₃).1, ?_⟩
    change toBinaryMatrix (kroneckerReindex circuitV₁.1
      (kroneckerUnitary circuitV₂ circuitV₃).1) = _
    rw [toBinaryMatrix_kroneckerReindex, reindex_finCongr_rfl]
  have h322 : HasPairFactorization (toBinaryMatrix circuitV.1) 32 2 := by
    rw [hasPairFactorization_def]
    refine ⟨rfl, toBinaryMatrix (kroneckerUnitary circuitV₁ circuitV₂).1,
      toBinaryMatrix circuitV₃.1, ?_⟩
    rw [reindex_finCongr_rfl, ← toBinaryMatrix_kroneckerReindex]
    congr 1
    change kroneckerReindex circuitV₁.1 (kroneckerReindex circuitV₂.1 circuitV₃.1) =
      kroneckerReindex (kroneckerReindex circuitV₁.1 circuitV₂.1) circuitV₃.1
    refine (Matrix.kroneckerReindex_assoc circuitV₁.1 circuitV₂.1 circuitV₃.1).symm.trans ?_
    ext i j; rfl
  have hnot2 : ¬ HasPairFactorization (toBinaryMatrix circuitV.1) 2 32 :=
    not_hasPairFactorization_of_rect (by norm_num : 2 * 32 = 64) 8 1 40 17
      (by rw [toBinaryMatrix_circuitV_eq_one_iff]; decide)
      (by rw [toBinaryMatrix_circuitV_eq_one_iff]; decide)
      (by rw [toBinaryMatrix_circuitV_eq_zero_iff]; decide)
  have hnot8 : ¬ HasPairFactorization (toBinaryMatrix circuitV.1) 8 8 :=
    not_hasPairFactorization_of_rect (by norm_num : 8 * 8 = 64) 8 1 6 15
      (by rw [toBinaryMatrix_circuitV_eq_one_iff]; decide)
      (by rw [toBinaryMatrix_circuitV_eq_one_iff]; decide)
      (by rw [toBinaryMatrix_circuitV_eq_zero_iff]; decide)
  have hnot16 : ¬ HasPairFactorization (toBinaryMatrix circuitV.1) 16 4 :=
    not_hasPairFactorization_of_rect (by norm_num : 16 * 4 = 64) 0 9 14 5
      (by rw [toBinaryMatrix_circuitV_eq_one_iff]; decide)
      (by rw [toBinaryMatrix_circuitV_eq_one_iff]; decide)
      (by rw [toBinaryMatrix_circuitV_eq_zero_iff]; decide)
  ext p
  rw [mem_factorPairs_iff, compatiblePairs_64]
  constructor
  · rintro ⟨hp, hfac⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact absurd hfac hnot2
    · simp
    · exact absurd hfac hnot8
    · exact absurd hfac hnot16
    · simp
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, h416⟩
    · exact ⟨by simp, h322⟩

theorem leftIndices_circuitV :
    leftIndices (toBinaryMatrix circuitV.1) = {4, 32} := by
  rw [leftIndices_def, factorPairs_circuitV, leftIndicesOf_def]
  ext x; simp

theorem branchesOf_circuitV :
    branchesOf (leftIndices (toBinaryMatrix circuitV.1)) = {[4, 32]} := by
  rw [leftIndices_circuitV, branchesOf_def]
  have hmin : minimalByDvd ({4, 32} : Finset ℕ) = {4} := by
    rw [minimalByDvd_def]; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd (h 4 (Or.inl rfl) (by decide)) (by decide)
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro y (rfl | rfl) hy
      · rfl
      · exact absurd hy (by decide)
  have hmult4 : strictMultiples ({4, 32} : Finset ℕ) 4 = {32} := by
    rw [strictMultiples_def]; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, _, hlt⟩
      · omega
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide, by decide⟩
  have hmin4 : minimalByDvd (strictMultiples ({4, 32} : Finset ℕ) 4) = {32} := by
    rw [hmult4, minimalByDvd_def]; ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, fun y hy _ ↦ hy.trans hx.symm⟩⟩
  have hmin32 : minimalByDvd (strictMultiples ({4, 32} : Finset ℕ) 32) = ∅ := by
    rw [minimalByDvd_def, strictMultiples_def]; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨rfl | rfl, _, hlt⟩ _ <;> omega
  have hb32 : branchesFrom {4, 32} 32 = {[32]} := by rw [branchesFrom_eq, hmin32]; simp
  have hb4 : branchesFrom {4, 32} 4 = {[4, 32]} := by
    rw [branchesFrom_eq, hmin4]
    simp [hb32]; rfl
  rw [hmin]
  simp [hb4]

theorem sizesOfBranch_circuitV :
    sizesOfBranch 64 [4, 32] = [4, 8, 2] := by
  rw [sizesOfBranch_cons, sizesStep_cons, sizesStep_nil]

theorem toBinaryMatrix_circuitV_ne_zero : toBinaryMatrix circuitV.1 ≠ 0 := by
  intro h0
  have h1 : toBinaryMatrix circuitV.1 (0 : Fin 64) (9 : Fin 64) = 1 :=
    (toBinaryMatrix_circuitV_eq_one_iff 0 9).mpr (by decide)
  rw [h0, Matrix.zero_apply] at h1
  exact zero_ne_one h1

/-- The synthetic 6-qubit circuit `circuitV` admits exactly `1` prime factorization
(`Article.tex:1107`). -/
theorem circuitV_primeFactorization_card :
    Nat.card {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) //
        IsPrimeFactorization (toBinaryMatrix circuitV.1) fs} = 1 := by
  rw [decompGraph_branches_card_eq_primeFactorizations toBinaryMatrix_circuitV_ne_zero,
    branchesOf_circuitV, Finset.card_singleton]

/-- Complete unique prime-factorization theorem for `circuitV` (`Article.tex:1107`): there is a
unique prime factorization of `toBinaryMatrix circuitV.1`, and every prime factorization has factor
dimensions `[4, 8, 2]`. -/
theorem circuitV_unique_prime_factorization :
    (∃! fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield),
        IsPrimeFactorization (toBinaryMatrix circuitV.1) fs) ∧
      ∀ fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield),
        IsPrimeFactorization (toBinaryMatrix circuitV.1) fs → fs.map Sigma.fst = [4, 8, 2] := by
  have hall : ∀ fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield),
      IsPrimeFactorization (toBinaryMatrix circuitV.1) fs → fs.map Sigma.fst = [4, 8, 2] := by
    intro fs hfs
    obtain ⟨b, hb, hmap⟩ :=
      exists_branch_of_isPrimeFactorization toBinaryMatrix_circuitV_ne_zero hfs
    rw [branchesOf_circuitV, Finset.mem_singleton] at hb
    rw [hmap, hb, sizesOfBranch_circuitV]
  have hb : [4, 32] ∈ branchesOf (leftIndices (toBinaryMatrix circuitV.1)) := by
    rw [branchesOf_circuitV]; exact Finset.mem_singleton_self _
  obtain ⟨_, _, hprime⟩ := recoverBranchFactors_isFactorization toBinaryMatrix_circuitV_ne_zero hb
  refine ⟨⟨recoverBranchFactors (toBinaryMatrix circuitV.1) toBinaryMatrix_circuitV_ne_zero [4, 32],
    hprime, fun fs hfs ↦ ?_⟩, hall⟩
  exact hasFactorization_unique [4, 8, 2] (by decide) toBinaryMatrix_circuitV_ne_zero
    (hall fs hfs) (hall _ hprime) ((isPrimeFactorization_def _ _).mp hfs).2.1
    ((isPrimeFactorization_def _ _).mp hprime).2.1

end QuantumComputing

end Papers.arxiv_2510_25292
