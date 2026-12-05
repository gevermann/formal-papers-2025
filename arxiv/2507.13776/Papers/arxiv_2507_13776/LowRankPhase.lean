module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh,
   "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic
   Programs", arXiv:2507.13776 (v1), https://arxiv.org/abs/2507.13776. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2507_13776.ALMFramework
public import Papers.arxiv_2507_13776.Relaxations
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Burer–Monteiro Low-Rank Phase and Joint ALM Non-Vacuity Witness

Formalizes the Burer–Monteiro low-rank factorization phase (Section 3, Subsection
`subsec-LR-phase`) and a joint non-vacuity witness on `sampleMixedBinaryProblem` for Di Hou,
Tianyun Tang, and Kim-Chuan Toh, "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of
Mixed-Binary Quadratic Programs" (`arXiv:2507.13776v1`, `main.tex`),
under standard Lean axioms.

## Main declarations

- **Burer–Monteiro factorization & algebraic varieties**: `augFactor`, `liftFactor`,
  `liftFactor_mem_psdCone`, `varietyN`, `varietyM`, `mem_sdpRltPsdSet_iff_mem_varietyN`,
  `mem_varietyN_iff_mem_varietyM`, `exists_liftFactor_eq_of_mem_sdpRltPsdSet`.
- **Low-rank subproblem equivalence**: `lrObj`, `cvxOptVal`, `cvxRealOptVal`, `lrOptVal`,
  `lrRealOptVal`, `cvxOptVal_le_lrOptVal`, `cvxOptVal_eq_lrOptVal_of_exists_rank_le`,
  `cvxRealOptVal_eq_lrRealOptVal_of_exists_rank_le`.
- **Low-rank differential calculus**: `rowSelInr`, `augZeroPart`, `liftFactorDeriv`,
  `hasFDerivAt_lrObj`, `hasGradientAt_lrObj`.
- **Joint non-vacuity witness**: `sampleLowRankFactor`, `sampleMixedBinaryProblem_alm_witness`.

## Source correspondence

From `main.tex` (`arXiv:2507.13776v1`):
- Subsection `subsec-LR-phase`: `augFactor`, `liftFactor`, `liftFactor_mem_psdCone`, `varietyN`,
  `varietyM`, `mem_sdpRltPsdSet_iff_mem_varietyN`, `mem_varietyN_iff_mem_varietyM`,
  `exists_liftFactor_eq_of_mem_sdpRltPsdSet`, `lrObj`, `cvxOptVal`, `cvxRealOptVal`, `lrOptVal`,
  `lrRealOptVal`, `cvxOptVal_le_lrOptVal`, `cvxOptVal_eq_lrOptVal_of_exists_rank_le`,
  `cvxRealOptVal_eq_lrRealOptVal_of_exists_rank_le`, `rowSelInr`, `augZeroPart`,
  `liftFactorDeriv`, `hasFDerivAt_lrObj`, `hasGradientAt_lrObj`.
- Non-vacuity witness connecting `Relaxations`, `ALMFramework`, and `LowRankPhase`:
  `sampleLowRankFactor`, `sampleMixedBinaryProblem_alm_witness`.
-/

namespace Papers.arxiv_2507_13776

@[expose] public section

open Matrix

/-! ### Burer–Monteiro low-rank phase (`subsec-LR-phase`) -/

section LowRankPhase

section FactorDefs

variable {n r : ℕ} [NeZero r]

/-- Augmented Burer–Monteiro factor $\widehat{R} = [e_1^\top; R] \in \mathbb{R}^{(n+1) \times r}$
for `R : Matrix (Fin n) (Fin r) ℝ` (`[NeZero r]`). -/
def augFactor (R : Matrix (Fin n) (Fin r) ℝ) : Matrix (Unit ⊕ Fin n) (Fin r) ℝ :=
  Matrix.of fun a j ↦ match a with
    | .inl () => (Pi.single 0 1 : Fin r → ℝ) j
    | .inr i => R i j
lemma augFactor_def (R : Matrix (Fin n) (Fin r) ℝ) :
    augFactor R = Matrix.of fun a j ↦ match a with
      | .inl () => (Pi.single 0 1 : Fin r → ℝ) j
      | .inr i => R i j := rfl
@[simp, grind =] lemma augFactor_inl (R : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    augFactor R (.inl ()) j = (Pi.single 0 1 : Fin r → ℝ) j := rfl
@[simp, grind =] lemma augFactor_inr (R : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) (j : Fin r) :
    augFactor R (.inr i) j = R i j := rfl

/-- Burer–Monteiro rank-`r` symmetric lift $\widehat{R} \widehat{R}^\top$. -/
def liftFactor (R : Matrix (Fin n) (Fin r) ℝ) : Matrix.SymmFrobenius (Unit ⊕ Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (augFactor R * (augFactor R)ᵀ)
    (by ext a b; simp [Matrix.mul_apply, mul_comm])
lemma liftFactor_def (R : Matrix (Fin n) (Fin r) ℝ) :
    liftFactor R = Matrix.SymmFrobenius.ofIsSymm (augFactor R * (augFactor R)ᵀ)
      (by ext a b; simp [Matrix.mul_apply, mul_comm]) := rfl
@[simp, grind =] lemma toMatrix_liftFactor (R : Matrix (Fin n) (Fin r) ℝ) :
    (liftFactor R).toMatrix = augFactor R * (augFactor R)ᵀ := rfl
@[simp, grind =] lemma toMatrix_liftFactor_apply (R : Matrix (Fin n) (Fin r) ℝ)
    (a b : Unit ⊕ Fin n) :
    (liftFactor R).toMatrix a b = ∑ j : Fin r, augFactor R a j * augFactor R b j := rfl

@[simp] lemma blockZ_liftFactor (R : Matrix (Fin n) (Fin r) ℝ) :
    blockZ (liftFactor R) = 1 := by simp [blockZ_def, Pi.single_apply]

@[simp] lemma blockVec_liftFactor (R : Matrix (Fin n) (Fin r) ℝ) :
    blockVec (liftFactor R) = R *ᵥ (Pi.single 0 1 : Fin r → ℝ) := by
  ext i; simp [blockVec_def, Matrix.mulVec, dotProduct]

lemma blockMat_liftFactor (R : Matrix (Fin n) (Fin r) ℝ) :
    (blockMat (liftFactor R)).toMatrix = R * Rᵀ := by ext i j; simp [Matrix.mul_apply]

/-- Every Burer–Monteiro lift `liftFactor R` belongs to `ProperCone.psdCone (Unit ⊕ Fin n)`. -/
theorem liftFactor_mem_psdCone (R : Matrix (Fin n) (Fin r) ℝ) :
    liftFactor R ∈ ProperCone.psdCone (Unit ⊕ Fin n) := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_liftFactor]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (augFactor R)

end FactorDefs

section VarietyDefs

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
  (B : Finset (Fin n)) (r : ℕ) [NeZero r]

/-- Factorized feasible set $\mathcal{N}_r$ with quadratic equations. -/
def varietyN : Set (Matrix (Fin n) (Fin r) ℝ) :=
  let e₁ : Fin r → ℝ := Pi.single 0 1
  {R | A *ᵥ (R *ᵥ e₁) = b ∧ A * (R * Rᵀ) = Matrix.vecMulVec b (R *ᵥ e₁) ∧
    ∀ i ∈ B, (R * Rᵀ) i i = R i 0}
lemma varietyN_def : varietyN A b B r =
    let e₁ : Fin r → ℝ := Pi.single 0 1
    {R | A *ᵥ (R *ᵥ e₁) = b ∧ A * (R * Rᵀ) = Matrix.vecMulVec b (R *ᵥ e₁) ∧
      ∀ i ∈ B, (R * Rᵀ) i i = R i 0} := rfl
@[simp, grind =] lemma mem_varietyN_iff (R : Matrix (Fin n) (Fin r) ℝ) :
    R ∈ varietyN A b B r ↔
      A *ᵥ (R *ᵥ (Pi.single 0 1 : Fin r → ℝ)) = b ∧
      A * (R * Rᵀ) = Matrix.vecMulVec b (R *ᵥ (Pi.single 0 1 : Fin r → ℝ)) ∧
      ∀ i ∈ B, (R * Rᵀ) i i = R i 0 := .rfl

/-- Simplified factorized algebraic variety $\mathcal{M}_r$. -/
def varietyM : Set (Matrix (Fin n) (Fin r) ℝ) :=
  let e₁ : Fin r → ℝ := Pi.single 0 1
  {R | A * R = Matrix.vecMulVec b e₁ ∧ ∀ i ∈ B, (R * Rᵀ) i i = R i 0}
lemma varietyM_def : varietyM A b B r =
    let e₁ : Fin r → ℝ := Pi.single 0 1
    {R | A * R = Matrix.vecMulVec b e₁ ∧ ∀ i ∈ B, (R * Rᵀ) i i = R i 0} := rfl
@[simp, grind =] lemma mem_varietyM_iff (R : Matrix (Fin n) (Fin r) ℝ) :
    R ∈ varietyM A b B r ↔
      A * R = Matrix.vecMulVec b (Pi.single 0 1 : Fin r → ℝ) ∧
      ∀ i ∈ B, (R * Rᵀ) i i = R i 0 := .rfl

end VarietyDefs

private lemma mulVec_e1_apply {n r : ℕ} [NeZero r] (R : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    (R *ᵥ (Pi.single 0 1 : Fin r → ℝ)) i = R i 0 := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `liftFactor R ∈ sdpRltPsdSet prob` if and only if `R ∈ varietyN prob.A prob.b prob.B r`. -/
theorem mem_sdpRltPsdSet_iff_mem_varietyN {m l n r : ℕ} [NeZero r] (prob : MBQPProblem m l n)
    (R : Matrix (Fin n) (Fin r) ℝ) :
    liftFactor R ∈ sdpRltPsdSet prob ↔ R ∈ varietyN prob.A prob.b prob.B r := by
  rw [mem_sdpRltPsdSet_iff, mem_sdpRltEqSet_iff, mem_shorEqSet_iff, mem_varietyN_iff]
  simp only [liftFactor_mem_psdCone, true_and, blockZ_liftFactor, and_true, blockVec_liftFactor,
    blockMat_liftFactor, mulVec_e1_apply]; tauto

private lemma mul_vecMulVec_transpose_eq {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin r) ℝ) (b : Fin m → ℝ) (e₁ : Fin r → ℝ)
    (h1 : A *ᵥ (R *ᵥ e₁) = b) :
    (A * R) * (Matrix.vecMulVec b e₁)ᵀ = Matrix.vecMulVec b b := by
  rw [Matrix.transpose_vecMulVec]; ext i j
  have hi : (A *ᵥ (R *ᵥ e₁)) i = b i := congrFun h1 i
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hrow : ∀ k : Fin n, (∑ x : Fin r, A i k * R k x * (e₁ x * b j)) =
      (A i k * ∑ x : Fin r, R k x * e₁ x) * b j := fun k ↦ by
    symm; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp_rw [hrow, ← Finset.sum_mul]
  simpa [Matrix.mulVec, dotProduct] using congrArg (· * b j) hi

/-- Unconditional equivalence between `varietyN A b B r` and `varietyM A b B r`. -/
theorem mem_varietyN_iff_mem_varietyM {m n r : ℕ} [NeZero r] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (R : Matrix (Fin n) (Fin r) ℝ) :
    R ∈ varietyN A b B r ↔ R ∈ varietyM A b B r := by
  let e₁ : Fin r → ℝ := Pi.single 0 1
  have he1 : e₁ ⬝ᵥ e₁ = 1 := by simp [e₁, dotProduct, Pi.single_apply]
  rw [mem_varietyN_iff, mem_varietyM_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨?_, ?_, h3⟩⟩
  · have hM : (A * R - Matrix.vecMulVec b e₁) * (A * R - Matrix.vecMulVec b e₁)ᴴ = 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have ht1 : (A * R) * (A * R)ᵀ = Matrix.vecMulVec b b := by
        calc (A * R) * (A * R)ᵀ
          _ = (A * (R * Rᵀ)) * Aᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Matrix.vecMulVec b (R *ᵥ e₁) * Aᵀ := by rw [h2]
          _ = Matrix.vecMulVec b (A *ᵥ (R *ᵥ e₁)) := by
              ext i j
              simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
                Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = Matrix.vecMulVec b b := by rw [h1]
      have ht2 := mul_vecMulVec_transpose_eq A R b e₁ h1
      have ht3 : Matrix.vecMulVec b e₁ * (A * R)ᵀ = Matrix.vecMulVec b b := by
        have hsym : (Matrix.vecMulVec b b)ᵀ = Matrix.vecMulVec b b := by
          ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
        simpa [Matrix.transpose_mul, hsym] using congrArg Matrix.transpose ht2
      have ht4 : Matrix.vecMulVec b e₁ * (Matrix.vecMulVec b e₁)ᵀ = Matrix.vecMulVec b b := by
        rw [Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, he1, one_smul]
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        ht1, ht2, ht3, ht4]
      abel
    exact sub_eq_zero.mp (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
      (by rw [hM, Matrix.trace_zero]))
  · ext i; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    calc (∑ x : Fin r, ∑ k : Fin n, A i k * (R k x * e₁ x))
      _ = ∑ x : Fin r, (∑ k : Fin n, A i k * R k x) * e₁ x :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ x : Fin r, b i * (e₁ x * e₁ x) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [← Matrix.mul_apply, h1, Matrix.vecMulVec_apply]
            ring
      _ = b i := by simpa [dotProduct, Finset.mul_sum] using congrArg (b i * ·) he1
  · calc A * (R * Rᵀ) = (A * R) * Rᵀ := (Matrix.mul_assoc A R Rᵀ).symm
      _ = Matrix.vecMulVec b e₁ * Rᵀ := by rw [h1]
      _ = Matrix.vecMulVec b (R *ᵥ e₁) := by
          ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
            Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma householder_symm_and_sq {r : ℕ} (w : Fin r → ℝ) :
    let Q : Matrix (Fin r) (Fin r) ℝ := 1 - (2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w
    Qᵀ = Q ∧ Q * Q = 1 := by
  intro Q
  refine ⟨by
    simp [Q, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec], ?_⟩
  set c : ℝ := 2 / (w ⬝ᵥ w)
  have hcc : c * (c * (w ⬝ᵥ w) - 2) = 0 := by
    by_cases hw : w ⬝ᵥ w = 0
    · simp [c, hw]
    · rw [div_mul_cancel₀ 2 hw, sub_self, mul_zero]
  ext i j
  simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hww : (Matrix.vecMulVec w w * Matrix.vecMulVec w w) i j = w i * (w ⬝ᵥ w) * w j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Matrix.vecMulVec_apply, hww]
  suffices h : (if i = j then (1 : ℝ) else 0) + (c * (c * (w ⬝ᵥ w) - 2)) * (w i * w j) =
      if i = j then (1 : ℝ) else 0 by convert h using 1; ring
  rw [hcc, zero_mul, add_zero]

private lemma householder_aligns_unit_vec {r : ℕ} [NeZero r] {u₀ : Fin r → ℝ}
    (hu₀ : u₀ ⬝ᵥ u₀ = 1) :
    let e₁ : Fin r → ℝ := Pi.single 0 1
    let w : Fin r → ℝ := u₀ - e₁
    let Q : Matrix (Fin r) (Fin r) ℝ := 1 - (2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w
    Q *ᵥ u₀ = e₁ := by
  intro e₁ w Q
  by_cases hw : w = 0
  · simp [Q, hw, sub_eq_zero.mp hw]
  · have hww_pos : 0 < w ⬝ᵥ w := by
      obtain ⟨j₀, hj₀⟩ : ∃ j : Fin r, w j ≠ 0 := by by_contra! h0; exact hw (funext h0)
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
        ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
    have he1 : e₁ ⬝ᵥ e₁ = 1 := by simp [e₁, dotProduct, Pi.single_apply]
    have hww_eq : w ⬝ᵥ w = 2 * (w ⬝ᵥ u₀) := by
      simp only [w, dotProduct_sub, sub_dotProduct, hu₀, he1, dotProduct_comm e₁ u₀]; ring
    have hcoeff : (2 / (w ⬝ᵥ w)) * (w ⬝ᵥ u₀) = 1 := by
      rw [hww_eq]; have : w ⬝ᵥ u₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hww_eq; linarith
      field_simp
    dsimp only [Q]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ k : Fin r, (Matrix.vecMulVec w w) j k * u₀ k) = w j * (w ⬝ᵥ u₀) := by
      simp only [Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    calc u₀ j - (2 / (w ⬝ᵥ w)) • (w j * (w ⬝ᵥ u₀))
      _ = u₀ j - ((2 / (w ⬝ᵥ w)) * (w ⬝ᵥ u₀)) * w j := by simp [smul_eq_mul]; ring
      _ = e₁ j := by rw [hcoeff, one_mul]; simp [w]

/-- Rank-bounded Burer–Monteiro surjectivity: every `Y ∈ sdpRltPsdSet prob` with
`Y.toMatrix.rank ≤ r` (`[NeZero r]`) is of the form `liftFactor R` for some
`R ∈ varietyM prob.A prob.b prob.B r`. -/
theorem exists_liftFactor_eq_of_mem_sdpRltPsdSet {m l n r : ℕ} [NeZero r]
    (prob : MBQPProblem m l n) {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)}
    (hY : Y ∈ sdpRltPsdSet prob) (hrank : Y.toMatrix.rank ≤ r) :
    ∃ R ∈ varietyM prob.A prob.b prob.B r, liftFactor R = Y := by
  have hrank' : Y.toMatrix.rank ≤ Fintype.card (Fin r) := by simpa using hrank
  obtain ⟨U, hU⟩ :=
    (ProperCone.mem_psdCone_iff.mp hY.1).exists_eq_conjTranspose_mul_self_of_rank_le hrank'
  let V : Matrix (Unit ⊕ Fin n) (Fin r) ℝ := Uᵀ
  have hVV : V * Vᵀ = Y.toMatrix := by
    simpa only [V, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hU.symm
  let u₀ : Fin r → ℝ := fun j ↦ V (.inl ()) j
  have hu₀ : u₀ ⬝ᵥ u₀ = 1 := by
    have hz : (V * Vᵀ) (.inl ()) (.inl ()) = 1 := by rw [hVV]; exact hY.2.1.2.2
    simpa [u₀, Matrix.mul_apply, dotProduct] using hz
  let e₁ : Fin r → ℝ := Pi.single 0 1
  let w : Fin r → ℝ := u₀ - e₁
  let Q : Matrix (Fin r) (Fin r) ℝ := 1 - (2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w
  obtain ⟨hQsymm, hQQ⟩ := householder_symm_and_sq w
  have hQu₀ : Q *ᵥ u₀ = e₁ := householder_aligns_unit_vec hu₀
  let R : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i j ↦ (V * Q) (.inr i) j
  have haug : augFactor R = V * Q := by
    ext a j; rcases a with ⟨⟨⟩⟩ | i
    · rw [augFactor_inl]; change e₁ j = (V * Q) (.inl ()) j; rw [← hQu₀]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, u₀]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Q]; conv_lhs => rw [← hQsymm]
      rw [Matrix.transpose_apply, mul_comm]
    · rfl
  have hlift : liftFactor R = Y := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_liftFactor, haug, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Qᵀ Vᵀ, hQsymm, hQQ, Matrix.one_mul, hVV]
  refine ⟨R, ?_, hlift⟩
  rw [← mem_varietyN_iff_mem_varietyM, ← mem_sdpRltPsdSet_iff_mem_varietyN, hlift]; exact hY

/-- Low-rank Burer–Monteiro augmented Lagrangian objective
$f_r(R) := L_\sigma(\widehat{R}\widehat{R}^\top; \lambda, \mu)$. -/
noncomputable def lrObj {n d₀ d₁ d₂ : ℕ}
    (P : GeneralSDP (Unit ⊕ Fin n) d₀ d₁ d₂) (σ : ℝ)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂))
    {r : ℕ} [NeZero r] (R : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  augLag P σ (liftFactor R) lam mu
lemma lrObj_def {n d₀ d₁ d₂ r : ℕ} [NeZero r]
    (P : GeneralSDP (Unit ⊕ Fin n) d₀ d₁ d₂) (σ : ℝ)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂))
    (R : Matrix (Fin n) (Fin r) ℝ) : lrObj P σ lam mu R = augLag P σ (liftFactor R) lam mu := rfl
@[simp, grind =] lemma lrObj_apply {n d₀ d₁ d₂ r : ℕ} [NeZero r]
    (P : GeneralSDP (Unit ⊕ Fin n) d₀ d₁ d₂) (σ : ℝ)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂))
    (R : Matrix (Fin n) (Fin r) ℝ) : lrObj P σ lam mu R = augLag P σ (liftFactor R) lam mu := rfl

section SubproblemOptVals

variable {m l n d₀ d₁ d₂ : ℕ} (prob : MBQPProblem m l n)
  (P : GeneralSDP (Unit ⊕ Fin n) d₀ d₁ d₂) (σ : ℝ)
  (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂))

/-- Extended-real optimal value of the convex ALM subproblem `(CVX)`. -/
noncomputable def cvxOptVal : EReal :=
  sInf ((fun Y ↦ (augLag P σ Y lam mu : EReal)) '' sdpRltPsdSet prob)
lemma cvxOptVal_def : cvxOptVal prob P σ lam mu =
    sInf ((fun Y ↦ (augLag P σ Y lam mu : EReal)) '' sdpRltPsdSet prob) := rfl

/-- Real-valued optimal value of the convex ALM subproblem `(CVX)`. -/
noncomputable def cvxRealOptVal : ℝ :=
  sInf ((fun Y ↦ augLag P σ Y lam mu) '' sdpRltPsdSet prob)
lemma cvxRealOptVal_def : cvxRealOptVal prob P σ lam mu =
    sInf ((fun Y ↦ augLag P σ Y lam mu) '' sdpRltPsdSet prob) := rfl

/-- Extended-real optimal value of the Burer–Monteiro low-rank subproblem `(LR)`. -/
noncomputable def lrOptVal (r : ℕ) [NeZero r] : EReal :=
  sInf ((fun R : Matrix (Fin n) (Fin r) ℝ ↦ (lrObj P σ lam mu R : EReal)) ''
    varietyM prob.A prob.b prob.B r)
lemma lrOptVal_def (r : ℕ) [NeZero r] : lrOptVal prob P σ lam mu r =
    sInf ((fun R : Matrix (Fin n) (Fin r) ℝ ↦ (lrObj P σ lam mu R : EReal)) ''
      varietyM prob.A prob.b prob.B r) := rfl

/-- Real-valued optimal value of the Burer–Monteiro low-rank subproblem `(LR)`. -/
noncomputable def lrRealOptVal (r : ℕ) [NeZero r] : ℝ :=
  sInf ((fun R : Matrix (Fin n) (Fin r) ℝ ↦ lrObj P σ lam mu R) ''
    varietyM prob.A prob.b prob.B r)
lemma lrRealOptVal_def (r : ℕ) [NeZero r] : lrRealOptVal prob P σ lam mu r =
    sInf ((fun R : Matrix (Fin n) (Fin r) ℝ ↦ lrObj P σ lam mu R) ''
      varietyM prob.A prob.b prob.B r) := rfl

/-- Weak relaxation bound `cvxOptVal prob P σ lam mu ≤ lrOptVal prob P σ lam mu r`. -/
theorem cvxOptVal_le_lrOptVal (r : ℕ) [NeZero r] :
    cvxOptVal prob P σ lam mu ≤ lrOptVal prob P σ lam mu r := by
  rw [cvxOptVal_def, lrOptVal_def]; refine sInf_le_sInf ?_
  rintro _ ⟨R, hR, rfl⟩
  rw [← mem_varietyN_iff_mem_varietyM, ← mem_sdpRltPsdSet_iff_mem_varietyN] at hR
  exact ⟨liftFactor R, hR, rfl⟩

/-- Exact equivalence `cvxOptVal prob P σ lam mu = lrOptVal prob P σ lam mu r` whenever `(CVX)`
admits an optimal solution `Y` of rank `≤ r` (`[NeZero r]`). -/
theorem cvxOptVal_eq_lrOptVal_of_exists_rank_le (r : ℕ) [NeZero r]
    (hOpt : ∃ Y ∈ sdpRltPsdSet prob,
      IsMinOn (fun Z ↦ augLag P σ Z lam mu) (sdpRltPsdSet prob) Y ∧ Y.toMatrix.rank ≤ r) :
    cvxOptVal prob P σ lam mu = lrOptVal prob P σ lam mu r := by
  obtain ⟨Y, hY, hmin, hrank⟩ := hOpt
  obtain ⟨R, hR, rfl⟩ := exists_liftFactor_eq_of_mem_sdpRltPsdSet prob hY hrank
  refine le_antisymm (cvxOptVal_le_lrOptVal prob P σ lam mu r) ?_
  rw [cvxOptVal_def, lrOptVal_def]; refine le_sInf ?_
  rintro _ ⟨Z, hZ, rfl⟩
  have hs : (lrObj P σ lam mu R : EReal) ∈
      (fun R' : Matrix (Fin n) (Fin r) ℝ ↦ (lrObj P σ lam mu R' : EReal)) ''
        varietyM prob.A prob.b prob.B r := ⟨R, hR, rfl⟩
  exact (sInf_le hs).trans (EReal.coe_le_coe_iff.mpr (hmin hZ))

/-- Real-valued equivalence `cvxRealOptVal prob P σ lam mu = lrRealOptVal prob P σ lam mu r`
whenever `(CVX)` admits an optimal solution `Y` of rank `≤ r` (`[NeZero r]`). -/
theorem cvxRealOptVal_eq_lrRealOptVal_of_exists_rank_le (r : ℕ) [NeZero r]
    (hOpt : ∃ Y ∈ sdpRltPsdSet prob,
      IsMinOn (fun Z ↦ augLag P σ Z lam mu) (sdpRltPsdSet prob) Y ∧ Y.toMatrix.rank ≤ r) :
    cvxRealOptVal prob P σ lam mu = lrRealOptVal prob P σ lam mu r := by
  obtain ⟨Y, hY, hmin, hrank⟩ := hOpt
  obtain ⟨R, hR, rfl⟩ := exists_liftFactor_eq_of_mem_sdpRltPsdSet prob hY hrank
  have hbdd1 : BddBelow ((fun Z ↦ augLag P σ Z lam mu) '' sdpRltPsdSet prob) := by
    refine ⟨lrObj P σ lam mu R, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩; exact hmin hZ
  have hbdd2 : BddBelow ((fun R' : Matrix (Fin n) (Fin r) ℝ ↦ lrObj P σ lam mu R') ''
      varietyM prob.A prob.b prob.B r) := by
    refine ⟨lrObj P σ lam mu R, ?_⟩
    rintro _ ⟨R', hR', rfl⟩
    rw [← mem_varietyN_iff_mem_varietyM, ← mem_sdpRltPsdSet_iff_mem_varietyN] at hR'
    exact hmin hR'
  have hcvx : cvxRealOptVal prob P σ lam mu = lrObj P σ lam mu R :=
    le_antisymm (csInf_le hbdd1 ⟨liftFactor R, hY, rfl⟩)
      (le_csInf ⟨_, ⟨liftFactor R, hY, rfl⟩⟩ (by rintro _ ⟨Z, hZ, rfl⟩; exact hmin hZ))
  have hlr : lrRealOptVal prob P σ lam mu r = lrObj P σ lam mu R :=
    le_antisymm (csInf_le hbdd2 ⟨R, hR, rfl⟩)
      (le_csInf ⟨_, ⟨R, hR, rfl⟩⟩ (by
        rintro _ ⟨R', hR', rfl⟩
        rw [← mem_varietyN_iff_mem_varietyM, ← mem_sdpRltPsdSet_iff_mem_varietyN] at hR'
        exact hmin hR'))
  exact hcvx.trans hlr.symm

end SubproblemOptVals

/-- Bottom-block row selector $[0_{n \times 1}, I_n] \in \mathbb{R}^{n \times (n+1)}$. -/
def rowSelInr (n : ℕ) : Matrix (Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.of fun i a ↦ match a with
    | .inl () => 0
    | .inr j => if i = j then 1 else 0
lemma rowSelInr_def (n : ℕ) :
    rowSelInr n = Matrix.of fun i a ↦ match a with
      | .inl () => 0
      | .inr j => if i = j then 1 else 0 := rfl
@[simp, grind =] lemma rowSelInr_apply_inl (n : ℕ) (i : Fin n) :
    rowSelInr n i (.inl ()) = 0 := rfl
@[simp, grind =] lemma rowSelInr_apply_inr (n : ℕ) (i j : Fin n) :
    rowSelInr n i (.inr j) = if i = j then 1 else 0 := rfl

@[simp] lemma rowSelInr_mul_apply {n : ℕ} {β : Type*}
    (M : Matrix (Unit ⊕ Fin n) β ℝ) (i : Fin n) (b : β) :
    (rowSelInr n * M) i b = M (.inr i) b := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, rowSelInr_def]

/-- Zero-bordered lift `[0; H]` of `H : Matrix (Fin n) (Fin r) ℝ`. -/
def augZeroPart {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Unit ⊕ Fin n) (Fin r) ℝ :=
  Matrix.of fun a j ↦ match a with
    | .inl () => 0
    | .inr i => H i j
lemma augZeroPart_def {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    augZeroPart H = Matrix.of fun a j ↦ match a with
      | .inl () => 0
      | .inr i => H i j := rfl
@[simp, grind =] lemma augZeroPart_inl {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    augZeroPart H (.inl ()) j = 0 := rfl
@[simp, grind =] lemma augZeroPart_inr {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ)
    (i : Fin n) (j : Fin r) : augZeroPart H (.inr i) j = H i j := rfl

private lemma augFactor_add_zeroPart {n r : ℕ} [NeZero r]
    (R H : Matrix (Fin n) (Fin r) ℝ) :
    augFactor (R + H) = augFactor R + augZeroPart H := by
  ext a j; rcases a with ⟨⟨⟩⟩ | i <;> simp

section LowRankCalculus

open scoped Matrix.Norms.Frobenius

/-- Fréchet derivative `H ↦ [0; H] * R̂ᵀ + R̂ * [0; H]ᵀ` of `liftFactor` at `R`. -/
noncomputable def liftFactorDeriv {n r : ℕ} [NeZero r]
    (R : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ →L[ℝ] Matrix.SymmFrobenius (Unit ⊕ Fin n) :=
  let L : Matrix (Fin n) (Fin r) ℝ →ₗ[ℝ] Matrix.SymmFrobenius (Unit ⊕ Fin n) :=
    { toFun := fun H ↦ Matrix.SymmFrobenius.ofIsSymm
        (augZeroPart H * (augFactor R)ᵀ + augFactor R * (augZeroPart H)ᵀ)
        (by
          rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm])
      map_add' := fun H₁ H₂ ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        have hadd : augZeroPart (H₁ + H₂) = augZeroPart H₁ + augZeroPart H₂ := by
          ext (⟨⟨⟩⟩ | i) j <;> simp
        simp only [map_add, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        rw [hadd, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun c H ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        have hsmul : augZeroPart (c • H) = c • augZeroPart H := by
          ext (⟨⟨⟩⟩ | i) j <;> simp
        simp only [RingHom.id_apply, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        rw [hsmul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add] }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

@[simp, grind =] lemma toMatrix_liftFactorDeriv {n r : ℕ} [NeZero r]
    (R H : Matrix (Fin n) (Fin r) ℝ) :
    (liftFactorDeriv R H).toMatrix =
      augZeroPart H * (augFactor R)ᵀ + augFactor R * (augZeroPart H)ᵀ := rfl

private lemma norm_augZeroPart_mul_transpose_le {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    ‖Matrix.SymmFrobenius.ofIsSymm (augZeroPart H * (augZeroPart H)ᵀ)
      (by ext a b; simp [Matrix.mul_apply, mul_comm])‖ ≤ ‖H‖ ^ 2 := by
  have hHsq : ‖H‖ ^ 2 = ∑ i : Fin n, ∑ k : Fin r, H i k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp only [sq]
  let M : Matrix.SymmFrobenius (Unit ⊕ Fin n) := Matrix.SymmFrobenius.ofIsSymm
    (augZeroPart H * (augZeroPart H)ᵀ) (by ext a b; simp [Matrix.mul_apply, mul_comm])
  have hM : ∀ a b, M.toMatrix a b = (augZeroPart H * (augZeroPart H)ᵀ) a b := fun _ _ ↦ rfl
  have hinl1 : ∀ b, (augZeroPart H * (augZeroPart H)ᵀ) (.inl ()) b = 0 := fun b ↦ by
    simp [Matrix.mul_apply]
  have hinl2 : ∀ a, (augZeroPart H * (augZeroPart H)ᵀ) a (.inl ()) = 0 := fun a ↦ by
    simp [Matrix.mul_apply]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n,
      (augZeroPart H * (augZeroPart H)ᵀ) (.inr i) (.inr j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin r, H i k * H j k) ^ 2 := by
    simp [Matrix.mul_apply]
  have hsq : ‖M‖ ^ 2 ≤ (‖H‖ ^ 2) ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, hHsq]; simp_rw [hM]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, hinl1, hinl2,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
      hdiag]
    have hstep1 : ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin r, H i k * H j k) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin r, H i k ^ 2) * (∑ k : Fin r, H j k ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ H i k) (fun k ↦ H j k)
    have hstep2 : (∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin r, H i k ^ 2) * (∑ k : Fin r, H j k ^ 2)) =
        (∑ i : Fin n, ∑ k : Fin r, H i k ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    exact hstep1.trans_eq hstep2
  exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp hsq

private lemma hasFDerivAt_liftFactor {n r : ℕ} [NeZero r] (R : Matrix (Fin n) (Fin r) ℝ) :
    HasFDerivAt (liftFactor (n := n) (r := r)) (liftFactorDeriv R) R := by
  open scoped Topology in
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hrem : ∀ H : Matrix (Fin n) (Fin r) ℝ,
      liftFactor (R + H) - liftFactor R - liftFactorDeriv R H =
        Matrix.SymmFrobenius.ofIsSymm (augZeroPart H * (augZeroPart H)ᵀ)
          (by ext a b; simp [Matrix.mul_apply, mul_comm]) := by
    intro H; apply Matrix.SymmFrobenius.toMatrix_injective
    simp only [map_sub, toMatrix_liftFactor, augFactor_add_zeroPart, toMatrix_liftFactorDeriv,
      Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  have hbigO : (fun H : Matrix (Fin n) (Fin r) ℝ ↦
      liftFactor (R + H) - liftFactor R - liftFactorDeriv R H) =O[𝓝 0] (fun H ↦ ‖H‖ ^ 2) :=
    Asymptotics.isBigO_of_le (𝓝 0) fun H ↦ by
      rw [hrem H, Real.norm_of_nonneg (sq_nonneg ‖H‖)]; exact norm_augZeroPart_mul_transpose_le H
  have hsqo : (fun H : Matrix (Fin n) (Fin r) ℝ ↦ ‖H‖ ^ 2) =o[𝓝 0] (fun H ↦ H) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin n) (Fin r) ℝ) hc] with H hH
    rw [Metric.mem_ball, dist_zero_right] at hH
    rw [Real.norm_of_nonneg (sq_nonneg ‖H‖), sq]
    exact mul_le_mul_of_nonneg_right hH.le (norm_nonneg H)
  exact hbigO.trans_isLittleO hsqo

private lemma rowSelInr_mul_mul_apply {n r : ℕ}
    (M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (A : Matrix (Unit ⊕ Fin n) (Fin r) ℝ)
    (i : Fin n) (j : Fin r) :
    (rowSelInr n * M * A) i j = ∑ a, M (.inr i) a * A a j := by
  rw [Matrix.mul_apply]; simp only [rowSelInr_mul_apply]

private lemma inner_liftFactorDeriv {n r : ℕ} [NeZero r]
    (M : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (R H : Matrix (Fin n) (Fin r) ℝ) :
    inner ℝ M (liftFactorDeriv R H) =
      inner ℝ ((2 : ℝ) • (rowSelInr n * M.toMatrix * augFactor R)) H := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_liftFactorDeriv, Matrix.mul_add,
    Matrix.trace_add]
  have htr1 : (M.toMatrix * (augZeroPart H * (augFactor R)ᵀ)).trace =
      (M.toMatrix * (augFactor R * (augZeroPart H)ᵀ)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, M.transpose_toMatrix,
      Matrix.trace_mul_comm (augFactor R * (augZeroPart H)ᵀ) M.toMatrix]
  rw [htr1, ← two_mul]
  have htr2 : (M.toMatrix * (augFactor R * (augZeroPart H)ᵀ)).trace =
      inner ℝ (rowSelInr n * M.toMatrix * augFactor R) H := by
    rw [← Matrix.mul_assoc, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [rowSelInr_mul_mul_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      augZeroPart_inl, augZeroPart_inr, mul_zero, Finset.sum_const_zero, zero_add]
  rw [htr2, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

/-- Exact Fréchet derivative of `R ↦ lrObj P σ lam mu R` for `0 < σ`. -/
theorem hasFDerivAt_lrObj {n d₀ d₁ d₂ r : ℕ} [NeZero r]
    (P : GeneralSDP (Unit ⊕ Fin n) d₀ d₁ d₂) {σ : ℝ} (hσ : 0 < σ)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂))
    (R : Matrix (Fin n) (Fin r) ℝ) :
    HasFDerivAt (lrObj P σ lam mu)
      ((InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Unit ⊕ Fin n))
        (P.C - P.B.adjoint (lamPlus P σ (liftFactor R) lam) -
          P.C_ineq.adjoint (muPlus P σ (liftFactor R) mu))).comp (liftFactorDeriv R)) R :=
  (hasFDerivAt_augLag P hσ (liftFactor R) lam mu).comp R (hasFDerivAt_liftFactor R)

/-- Exact gradient of `R ↦ lrObj P σ lam mu R` for `0 < σ`:
$\nabla f_r(R) =
2 \widehat{I} (C - \mathcal{B}^*(\lambda^+(R)) - \mathcal{C}^*(\mu^+(R))) \widehat{R}$. -/
theorem hasGradientAt_lrObj {n d₀ d₁ d₂ r : ℕ} [NeZero r]
    (P : GeneralSDP (Unit ⊕ Fin n) d₀ d₁ d₂) {σ : ℝ} (hσ : 0 < σ)
    (lam : EuclideanSpace ℝ (Fin d₁)) (mu : EuclideanSpace ℝ (Fin d₂))
    (R : Matrix (Fin n) (Fin r) ℝ) :
    HasGradientAt (lrObj P σ lam mu)
      ((2 : ℝ) • (rowSelInr n *
        (P.C - P.B.adjoint (lamPlus P σ (liftFactor R) lam) -
          P.C_ineq.adjoint (muPlus P σ (liftFactor R) mu)).toMatrix *
        augFactor R)) R := by
  open scoped Topology in
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (@hasFDerivAt_iff_tendsto ℝ _ (Matrix (Fin n) (Fin r) ℝ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace.toNormedSpace
    ℝ _ _ _ _ R).mpr ?_
  have h := hasFDerivAt_iff_tendsto.mp (hasFDerivAt_lrObj P hσ lam mu R)
  refine h.congr fun R' ↦ ?_
  have hval :
      ((InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Unit ⊕ Fin n))
        (P.C - P.B.adjoint (lamPlus P σ (liftFactor R) lam) -
          P.C_ineq.adjoint (muPlus P σ (liftFactor R) mu))).comp
        (liftFactorDeriv R)) (R' - R) =
      InnerProductSpace.toDual ℝ (Matrix (Fin n) (Fin r) ℝ)
        ((2 : ℝ) • (rowSelInr n *
          (P.C - P.B.adjoint (lamPlus P σ (liftFactor R) lam) -
            P.C_ineq.adjoint (muPlus P σ (liftFactor R) mu)).toMatrix *
          augFactor R)) (R' - R) := by
    rw [InnerProductSpace.toDual_apply_apply]
    exact inner_liftFactorDeriv _ R (R' - R)
  exact congrArg (fun t : ℝ ↦ ‖R' - R‖⁻¹ * ‖lrObj P σ lam mu R' - lrObj P σ lam mu R - t‖) hval

end LowRankCalculus

end LowRankPhase

/-! ### Joint non-vacuity witnesses on `sampleMixedBinaryProblem` -/

section NonVacuityWitness

/-- Concrete rank-`2` Burer–Monteiro factor lifting to `outerSelf ![1, 0, 1]` on
`sampleMixedBinaryProblem`. -/
def sampleLowRankFactor : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 0
    | 2, 0 => 1 | 2, 1 => 0
lemma sampleLowRankFactor_def :
    sampleLowRankFactor = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => 0
      | 2, 0 => 1 | 2, 1 => 0 := rfl

/-- Joint non-vacuity witness on `sampleMixedBinaryProblem`. -/
theorem sampleMixedBinaryProblem_alm_witness :
    let prob := sampleMixedBinaryProblem
    let P := mbqpToGeneralSDP prob
    let Y := liftFactor sampleLowRankFactor
    sampleLowRankFactor ∈ varietyM prob.A prob.b prob.B 2 ∧
      Y ∈ generalPrimalFeasible P ∧
      Y ∈ sdpRltPsdSet prob ∧
      phiLinearMap prob.G prob.d Y ∈ dnnPsdSet prob ∧
      lrObj P 1 0 0 sampleLowRankFactor = augLag P 1 Y 0 0 ∧
      relMaxRes P Y 0 = 0 := by
  dsimp only
  set prob := sampleMixedBinaryProblem
  set P := mbqpToGeneralSDP prob
  set Y := liftFactor sampleLowRankFactor
  have hx : ![1, 0, 1] ∈ mbqpFeasible prob := sampleMixedBinaryProblem_mem_feasible
  have hYeq : Y = blockSymm 1 (![1, 0, 1] : Fin 3 → ℝ)
      (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 ![1, 0, 1])) := by
    ext a b
    rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
    · simp [Y, augFactor, sampleLowRankFactor, Fin.sum_univ_two]
    · fin_cases j <;> simp [Y, augFactor, sampleLowRankFactor, Fin.sum_univ_two]
    · fin_cases i <;> simp [Y, augFactor, sampleLowRankFactor, Fin.sum_univ_two]
    · fin_cases i <;> fin_cases j <;> simp [Y, augFactor, sampleLowRankFactor, Fin.sum_univ_two]
  have hYfeas : Y ∈ sdpRltFeasible prob := hYeq ▸ outerSelf_mem_sdpRltFeasible prob hx
  have hYgen : Y ∈ generalPrimalFeasible P :=
    (mem_mbqpToGeneralSDP_feasible_iff prob Y).mpr hYfeas
  have hYpsd : Y ∈ sdpRltPsdSet prob := ⟨hYfeas.2.2.1, hYfeas.1⟩
  have hR : sampleLowRankFactor ∈ varietyM prob.A prob.b prob.B 2 := by
    rw [← mem_varietyN_iff_mem_varietyM, ← mem_sdpRltPsdSet_iff_mem_varietyN]; exact hYpsd
  refine ⟨hR, hYgen, hYpsd, (lemma_F1F2sub prob).mapsTo hYpsd, rfl, ?_⟩
  rw [relMaxRes_eq_zero_iff_of_mem_psdCone P hYfeas.2.2.1 0]
  exact ⟨hYgen, (ProperCone.psdCone (Unit ⊕ Fin 3)).zero_mem, inner_zero_right Y⟩

end NonVacuityWitness

end

end Papers.arxiv_2507_13776
