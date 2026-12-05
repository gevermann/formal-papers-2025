module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Renfeng Peng, Bin Gao, Xin
   Wang, "Riemannian Optimization for Holevo Capacity", arXiv:2501.11576 (v1),
   https://arxiv.org/abs/2501.11576. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11576.HolevoGradients
public import Papers.arxiv_2501_11576.DepolarizingAndCQ

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Explicit Counterexamples to Section III Gradient Formulas

Compiling counterexamples on canonical carriers (`QuantumChannel`, `HolevoManifold`, `OpenSimplex`,
`PureStateSphere`) refuting three gradient formulas printed in Section III of
`arXiv:2501.11576v1`:

1. **Proposition 1 (`prop:qq_de`, lines 146–151)**:
   - `printedProp1SimplexGrad`: the printed simplex gradient
     $q_j = 1 - D(\sigma_j \Vert \sigma) + p_j(\sum_r p_r D(\sigma_r \Vert \sigma) - 1)$.
   - `sum_printedProp1SimplexGrad_example_ne_zero` and `printedProp1SimplexGrad_example_ne_rgrad`:
     on `QuantumChannel.id (Fin 2)` at $p = (1/4, 3/4)$ and computational basis states
     $|0\rangle, |1\rangle$, the printed coordinates sum to $-1/2 - (1/4)\log_2(4/3) < 0$.
2. **Corollary 1 (lines 238–243)**:
   - `printedCor1CQGrad`: the printed classical-quantum simplex gradient
     $1 - D(\rho_x \Vert \rho) + p_x(\sum_r p_r D(\rho_x \Vert \rho) - 1)$.
   - `sum_printedCor1CQGrad_example_ne_zero` and `printedCor1CQGrad_example_ne_cqHolevoRGrad`:
     on the binary orthogonal pure-state cq channel at $p = (1/4, 3/4)$, the printed coordinates
     sum to $-1/2 - (1/4)\log_2(4/3) < 0$.
3. **Proposition 2 (`prop:2copy_qq_de`, lines 267–273)**:
   - `printedProp2KronSndGrad`: the printed product-state sphere gradient with weights
     $(1 - q_j)$ and $(1 - p_i)$.
   - `printedProp2KronSndGrad_example_ne_rgrad`: on two copies of the qubit depolarizing channel
     $\mathcal{D}_{1/2}^{(2)}$ (strictly positive definite outputs everywhere) at a two-state
     ensemble with $p = (3/8, 5/8)$ and average output $\sigma = \mathrm{diag}(5/8, 3/8)$, the
     true sphere gradient at $(0, 0)$ carries prefactor $3/8$ whereas the printed formula carries
     prefactor $5/8$.

## Main declarations

- `printedProp1SimplexGrad`, `qubitSimplexQuarterThreeQuarters`, `qubitBasisEnsemble`,
  `sum_printedProp1SimplexGrad_example_eq`, `sum_printedProp1SimplexGrad_example_ne_zero`,
  `printedProp1SimplexGrad_example_ne_rgrad`.
- `printedCor1CQGrad`, `binaryOrthogonalCQChannel`, `sum_printedCor1CQGrad_example_eq`,
  `sum_printedCor1CQGrad_example_ne_zero`, `printedCor1CQGrad_example_ne_cqHolevoRGrad`.
- `printedProp2KronSndGrad`, `qubitDepolHalf`, `qubitSimplexThreeEighthsFiveEighths`,
  `qubitSkewEnsemble`, `printedProp2KronSndGrad_example_ne_rgrad`.
-/

@[expose] public section

namespace Papers.arxiv_2501_11576

noncomputable section

open Matrix QuantumInformation
open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker MatrixOrder

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

private lemma cfc_log_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n] (μ : n → ℝ) :
    cfc Real.log (Matrix.diagonal (fun i ↦ (μ i : ℂ))) =
      Matrix.diagonal (fun i ↦ (Real.log (μ i) : ℂ)) := by
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (μ i : ℂ))
  have hD : D.IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  have heig (j : n) :
      D.toEuclideanLin (EuclideanSpace.single j 1) = (μ j : ℂ) • EuclideanSpace.single j 1 := by
    ext i; by_cases hij : i = j <;> simp [D, toLpLin_apply, Matrix.mulVec_single, hij]
  ext i j
  have h1 := congrArg (fun v : EuclideanSpace ℂ n ↦ v i)
    (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log (heig j))
  by_cases hij : i = j
  · subst hij; simpa [toLpLin_apply, Matrix.mulVec_single] using h1
  · simpa [toLpLin_apply, Matrix.mulVec_single, hij] using h1

private lemma relEntropy2Real_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n → ℝ) :
    relEntropy2Real
        (CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ (a i : ℂ))))
        (CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ (b i : ℂ)))) =
      (∑ i : n, a i * (Real.log (a i) - Real.log (b i))) / Real.log 2 := by
  rw [relEntropy2Real_def]
  change RCLike.re
      ((Matrix.diagonal (fun i ↦ (a i : ℂ)) *
        (cfc Real.log (Matrix.diagonal (fun i ↦ (a i : ℂ))) -
          cfc Real.log (Matrix.diagonal (fun i ↦ (b i : ℂ))))).trace) / Real.log 2 = _
  rw [cfc_log_diagonal_ofReal, cfc_log_diagonal_ofReal]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul :
      (a i : ℂ) * ((Real.log (a i) : ℂ) - (Real.log (b i) : ℂ)) =
        ((a i * (Real.log (a i) - Real.log (b i)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmul]
  exact Complex.ofReal_re _

/-! ### 1. Counterexample to Proposition 1 (`prop:qq_de`, simplex gradient) -/

section Prop1Counterexample

/-- Printed simplex gradient formula in Proposition 1 (`prop:qq_de`, lines 146–151 of
`arXiv:2501.11576v1`):
$$q_j = 1 - D(\sigma_j \Vert \sigma) +
p_j \Bigl(\sum_{r=0}^{N-1} p_r D(\sigma_r \Vert \sigma) - 1\Bigr).$$ -/
def printedProp1SimplexGrad {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {N : ℕ}
    (Φ : QuantumChannel n k) (m : HolevoManifold n N) (j : Fin N) : ℝ :=
  let σ := ∑ i, m.1.1 i • Φ (m.2 i).toDensityMatrix
  let σj := Φ (m.2 j).toDensityMatrix
  1 - relEntropy2Real σj σ +
    m.1.1 j * ((∑ r, m.1.1 r * relEntropy2Real (Φ (m.2 r).toDensityMatrix) σ) - 1)

/-- Concrete open-simplex distribution $p = (1/4, 3/4) \in \Delta_+^1$. -/
def qubitSimplexQuarterThreeQuarters : OpenSimplex 2 :=
  ⟨![1 / 4, 3 / 4],
   fun i ↦ by fin_cases i <;> norm_num,
   by simp [Fin.sum_univ_two]; norm_num⟩

/-- Concrete two-state qubit ensemble $\{p_i, |i\rangle\}_{i=0}^1$ with $p = (1/4, 3/4)$ and
computational basis states $|0\rangle, |1\rangle$. -/
def qubitBasisEnsemble : HolevoManifold (Fin 2) 2 :=
  ⟨qubitSimplexQuarterThreeQuarters, fun i ↦ PureStateSphere.basis (Fin 2) i⟩

private lemma basis0_toDensityMatrix_eq :
    (PureStateSphere.basis (Fin 2) 0).toDensityMatrix =
      CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin 2 ↦ ((![(1 : ℝ), 0] i : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PureStateSphere.toDensityMatrix_def, CStarMatrix.pureState_apply]

private lemma basis1_toDensityMatrix_eq :
    (PureStateSphere.basis (Fin 2) 1).toDensityMatrix =
      CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin 2 ↦ ((![0, (1 : ℝ)] i : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PureStateSphere.toDensityMatrix_def, CStarMatrix.pureState_apply]

private lemma qubitBasisEnsemble_avg_eq :
    (∑ i : Fin 2, qubitSimplexQuarterThreeQuarters.1 i •
        (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 i).toDensityMatrix) =
      CStarMatrix.ofMatrix
        (Matrix.diagonal fun i : Fin 2 ↦ ((![(1 / 4 : ℝ), (3 / 4 : ℝ)] i : ℝ) : ℂ)) := by
  simp only [Fin.sum_univ_two, QuantumChannel.id_apply, qubitBasisEnsemble,
    basis0_toDensityMatrix_eq, basis1_toDensityMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitSimplexQuarterThreeQuarters, CStarMatrix.add_apply, Complex.real_smul]

private lemma relEntropy2Real_basis0_avg :
    relEntropy2Real
        ((QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 0).toDensityMatrix)
        (∑ i : Fin 2, qubitSimplexQuarterThreeQuarters.1 i •
          (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 i).toDensityMatrix) = 2 := by
  have h0 :
      (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 0).toDensityMatrix =
        CStarMatrix.ofMatrix
          (Matrix.diagonal fun i : Fin 2 ↦ ((![(1 : ℝ), 0] i : ℝ) : ℂ)) := by
    rw [QuantumChannel.id_apply]; exact basis0_toDensityMatrix_eq
  rw [h0, qubitBasisEnsemble_avg_eq, relEntropy2Real_diagonal_ofReal]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one, zero_sub,
    one_mul, zero_mul, add_zero]
  have hlog : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h4, Real.log_rpow zero_lt_two]
  rw [hlog]; field_simp [log_two_ne_zero]

private lemma relEntropy2Real_basis1_avg :
    relEntropy2Real
        ((QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 1).toDensityMatrix)
        (∑ i : Fin 2, qubitSimplexQuarterThreeQuarters.1 i •
          (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 i).toDensityMatrix) =
      Real.logb 2 (4 / 3) := by
  have h1 :
      (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 1).toDensityMatrix =
        CStarMatrix.ofMatrix
          (Matrix.diagonal fun i : Fin 2 ↦ ((![0, (1 : ℝ)] i : ℝ) : ℂ)) := by
    rw [QuantumChannel.id_apply]; exact basis1_toDensityMatrix_eq
  rw [h1, qubitBasisEnsemble_avg_eq, relEntropy2Real_diagonal_ofReal]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one, zero_mul,
    zero_sub, one_mul, zero_add]
  have hlog : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) := by rw [← Real.log_inv]; norm_num
  rw [hlog, Real.logb]

/-- Exact sum of the printed Proposition 1 simplex coordinates on `qubitBasisEnsemble`:
$\sum_{j=0}^1 q_j = -\frac{1}{2} - \frac{1}{4}\log_2(4/3)$. -/
theorem sum_printedProp1SimplexGrad_example_eq :
    ∑ j : Fin 2, printedProp1SimplexGrad (QuantumChannel.id (Fin 2)) qubitBasisEnsemble j =
      -1 / 2 - (1 / 4) * Real.logb 2 (4 / 3) := by
  have h0 :
      relEntropy2Real ((QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 0).toDensityMatrix)
        (∑ i : Fin 2, qubitBasisEnsemble.1.1 i •
          (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 i).toDensityMatrix) = 2 :=
    relEntropy2Real_basis0_avg
  have h1 :
      relEntropy2Real ((QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 1).toDensityMatrix)
        (∑ i : Fin 2, qubitBasisEnsemble.1.1 i •
          (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 i).toDensityMatrix) =
        Real.logb 2 (4 / 3) :=
    relEntropy2Real_basis1_avg
  have houter :
      ∑ j : Fin 2, printedProp1SimplexGrad (QuantumChannel.id (Fin 2)) qubitBasisEnsemble j =
        printedProp1SimplexGrad (QuantumChannel.id (Fin 2)) qubitBasisEnsemble 0 +
          printedProp1SimplexGrad (QuantumChannel.id (Fin 2)) qubitBasisEnsemble 1 :=
    Fin.sum_univ_two _
  have hr :
      (∑ r : Fin 2, qubitBasisEnsemble.1.1 r *
        relEntropy2Real ((QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 r).toDensityMatrix)
          (∑ i : Fin 2, qubitBasisEnsemble.1.1 i •
            (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 i).toDensityMatrix)) =
      qubitBasisEnsemble.1.1 0 *
        relEntropy2Real ((QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 0).toDensityMatrix)
          (∑ i : Fin 2, qubitBasisEnsemble.1.1 i •
            (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 i).toDensityMatrix) +
      qubitBasisEnsemble.1.1 1 *
        relEntropy2Real ((QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 1).toDensityMatrix)
          (∑ i : Fin 2, qubitBasisEnsemble.1.1 i •
            (QuantumChannel.id (Fin 2)) (qubitBasisEnsemble.2 i).toDensityMatrix) :=
    Fin.sum_univ_two _
  rw [houter]
  dsimp only [printedProp1SimplexGrad]
  rw [hr, h0, h1]
  simp only [qubitBasisEnsemble, qubitSimplexQuarterThreeQuarters, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- **Counterexample 1a (Proposition 1, `prop:qq_de`, lines 146–151)**: the coordinates of
`printedProp1SimplexGrad` do not sum to `0` on `qubitBasisEnsemble` (hence do not define a
simplex tangent vector in `SimplexTangent 2`). -/
theorem sum_printedProp1SimplexGrad_example_ne_zero :
    ∑ j : Fin 2, printedProp1SimplexGrad (QuantumChannel.id (Fin 2)) qubitBasisEnsemble j ≠ 0 := by
  rw [sum_printedProp1SimplexGrad_example_eq]
  have hpos : 0 < Real.logb 2 (4 / 3) := Real.logb_pos (by norm_num) (by norm_num)
  linarith

/-- **Counterexample 1b (Proposition 1, `prop:qq_de`, lines 146–151)**: on the qubit identity
channel at `qubitBasisEnsemble`, `printedProp1SimplexGrad` disagrees with the true Riemannian
simplex gradient `(holevoCostRGrad (QuantumChannel.id (Fin 2)) qubitBasisEnsemble).1.1`. -/
theorem printedProp1SimplexGrad_example_ne_rgrad :
    printedProp1SimplexGrad (QuantumChannel.id (Fin 2)) qubitBasisEnsemble ≠
      (holevoCostRGrad (QuantumChannel.id (Fin 2)) qubitBasisEnsemble).1.1 := by
  intro h
  have hsum := congrArg (fun f : Fin 2 → ℝ ↦ ∑ j : Fin 2, f j) h
  rw [holevoCostRGrad_fst_sum_eq_zero] at hsum
  exact sum_printedProp1SimplexGrad_example_ne_zero hsum

end Prop1Counterexample

/-! ### 2. Counterexample to Corollary 1 (classical-quantum simplex gradient) -/

section Cor1Counterexample

/-- Printed classical-quantum simplex gradient formula in Corollary 1 (lines 238–243 of
`arXiv:2501.11576v1`):
$$[\mathrm{grad}\,f_{\Phi}(p)]_x =
1 - D(\rho_x \Vert \rho) + p_x \Bigl(\sum_{r} p_r D(\rho_x \Vert \rho) - 1\Bigr).$$ -/
def printedCor1CQGrad {X k : Type*} [Fintype X] [Fintype k] [DecidableEq k]
    (Φ : X → CStarMatrix k k ℂ) (p : OpenSimplex (Fintype.card X))
    (x : Fin (Fintype.card X)) : ℝ :=
  let e := (Fintype.equivFin X).symm
  let ρ := ∑ r, p.1 r • Φ (e r)
  1 - relEntropy2Real (Φ (e x)) ρ +
    p.1 x * ((∑ r, p.1 r * relEntropy2Real (Φ (e x)) ρ) - 1)

/-- Binary classical-quantum channel mapping `0 ↦ |0⟩⟨0|` and `1 ↦ |1⟩⟨1|`. -/
def binaryOrthogonalCQChannel : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ :=
  fun x ↦ (PureStateSphere.basis (Fin 2) x).toDensityMatrix

/-- Exact sum of the printed Corollary 1 coordinates on `binaryOrthogonalCQChannel` at
$p = (1/4, 3/4)$:
$\sum_{x=0}^1 [\mathrm{grad}\,f_{\Phi}(p)]_x = -\frac{1}{2} - \frac{1}{4}\log_2(4/3)$. -/
theorem sum_printedCor1CQGrad_example_eq :
    ∑ x : Fin (Fintype.card (Fin 2)),
        printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters x =
      -1 / 2 - (1 / 4) * Real.logb 2 (4 / 3) := by
  let σ : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Fintype.equivFin (Fin 2)
  have hreidx :
      ∑ x : Fin (Fintype.card (Fin 2)),
          printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters x =
        ∑ y : Fin 2,
          printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters (σ y) := by
    symm
    exact Equiv.sum_comp σ
      (printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters)
  have houter :
      ∑ y : Fin 2,
          printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters (σ y) =
        printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters (σ 0) +
          printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters (σ 1) :=
    Fin.sum_univ_two _
  rw [hreidx, houter]
  dsimp only [printedCor1CQGrad]
  simp only [σ, Equiv.symm_apply_apply]
  have hρ :
      (∑ r : Fin (Fintype.card (Fin 2)),
          qubitSimplexQuarterThreeQuarters.1 r •
            binaryOrthogonalCQChannel ((Fintype.equivFin (Fin 2)).symm r)) =
        ∑ y : Fin 2,
          qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) y) •
            binaryOrthogonalCQChannel y := by
    symm
    convert Equiv.sum_comp (Fintype.equivFin (Fin 2))
      (fun r : Fin (Fintype.card (Fin 2)) ↦
        qubitSimplexQuarterThreeQuarters.1 r •
          binaryOrthogonalCQChannel ((Fintype.equivFin (Fin 2)).symm r)) using 2 with y
    rw [Equiv.symm_apply_apply]
  rw [hρ]
  have h01 :
      (Fintype.equivFin (Fin 2) 0 = ⟨0, by decide⟩ ∧
          Fintype.equivFin (Fin 2) 1 = ⟨1, by decide⟩) ∨
        (Fintype.equivFin (Fin 2) 0 = ⟨1, by decide⟩ ∧
          Fintype.equivFin (Fin 2) 1 = ⟨0, by decide⟩) := by
    have hne : Fintype.equivFin (Fin 2) 0 ≠ Fintype.equivFin (Fin 2) 1 :=
      (Fintype.equivFin (Fin 2)).injective.ne (by decide)
    generalize h0 : Fintype.equivFin (Fin 2) 0 = x0
    generalize h1 : Fintype.equivFin (Fin 2) 1 = x1
    rw [h0, h1] at hne
    fin_cases x0 <;> fin_cases x1
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  have hpsum :
      (∑ i : Fin (Fintype.card (Fin 2)), qubitSimplexQuarterThreeQuarters.1 i) = 1 :=
    qubitSimplexQuarterThreeQuarters.2.2
  rcases h01 with ⟨he0, he1⟩ | ⟨he0, he1⟩
  · have hp0 : qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) 0) = 1 / 4 := by
      rw [he0]; rfl
    have hp1 : qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) 1) = 3 / 4 := by
      rw [he1]; rfl
    have hrel0 :
        relEntropy2Real (binaryOrthogonalCQChannel 0)
          (∑ y : Fin 2,
            qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) y) •
              binaryOrthogonalCQChannel y) = 2 := by
      rw [Fin.sum_univ_two, hp0, hp1]
      simpa [Fin.sum_univ_two, binaryOrthogonalCQChannel, qubitBasisEnsemble,
        qubitSimplexQuarterThreeQuarters] using relEntropy2Real_basis0_avg
    have hrel1 :
        relEntropy2Real (binaryOrthogonalCQChannel 1)
          (∑ y : Fin 2,
            qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) y) •
              binaryOrthogonalCQChannel y) = Real.logb 2 (4 / 3) := by
      rw [Fin.sum_univ_two, hp0, hp1]
      simpa [Fin.sum_univ_two, binaryOrthogonalCQChannel, qubitBasisEnsemble,
        qubitSimplexQuarterThreeQuarters] using relEntropy2Real_basis1_avg
    rw [hrel0, hrel1, hp0, hp1]
    simp only [← Finset.sum_mul]
    rw [hpsum]
    ring
  · have hp0 : qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) 0) = 3 / 4 := by
      rw [he0]; rfl
    have hp1 : qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) 1) = 1 / 4 := by
      rw [he1]; rfl
    have havg_swap :
        (∑ y : Fin 2,
          qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) y) •
            binaryOrthogonalCQChannel y) =
          CStarMatrix.ofMatrix
            (Matrix.diagonal fun i : Fin 2 ↦ ((![(3 / 4 : ℝ), (1 / 4 : ℝ)] i : ℝ) : ℂ)) := by
      rw [Fin.sum_univ_two, hp0, hp1]
      simp only [binaryOrthogonalCQChannel, basis0_toDensityMatrix_eq, basis1_toDensityMatrix_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [CStarMatrix.add_apply, Complex.real_smul]
    have hrel0 :
        relEntropy2Real (binaryOrthogonalCQChannel 0)
          (∑ y : Fin 2,
            qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) y) •
              binaryOrthogonalCQChannel y) = Real.logb 2 (4 / 3) := by
      rw [havg_swap]
      change relEntropy2Real (PureStateSphere.basis (Fin 2) 0).toDensityMatrix _ = _
      rw [basis0_toDensityMatrix_eq, relEntropy2Real_diagonal_ofReal]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one,
        zero_sub, one_mul, zero_mul, add_zero]
      have hlog : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) := by rw [← Real.log_inv]; norm_num
      rw [hlog, Real.logb]
    have hrel1 :
        relEntropy2Real (binaryOrthogonalCQChannel 1)
          (∑ y : Fin 2,
            qubitSimplexQuarterThreeQuarters.1 (Fintype.equivFin (Fin 2) y) •
              binaryOrthogonalCQChannel y) = 2 := by
      rw [havg_swap]
      change relEntropy2Real (PureStateSphere.basis (Fin 2) 1).toDensityMatrix _ = _
      rw [basis1_toDensityMatrix_eq, relEntropy2Real_diagonal_ofReal]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one,
        zero_mul, zero_sub, one_mul, zero_add]
      have hlog : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
        rw [h4, Real.log_rpow zero_lt_two]
      rw [hlog]; field_simp [log_two_ne_zero]
    rw [hrel0, hrel1, hp0, hp1]
    simp only [← Finset.sum_mul]
    rw [hpsum]
    ring

/-- **Counterexample 2a (Corollary 1, lines 238–243)**: the coordinates of `printedCor1CQGrad` do
not sum to `0` on `binaryOrthogonalCQChannel` at $p = (1/4, 3/4)$. -/
theorem sum_printedCor1CQGrad_example_ne_zero :
    ∑ x : Fin (Fintype.card (Fin 2)),
        printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters x ≠ 0 := by
  rw [sum_printedCor1CQGrad_example_eq]
  have hpos : 0 < Real.logb 2 (4 / 3) := Real.logb_pos (by norm_num) (by norm_num)
  linarith

/-- **Counterexample 2b (Corollary 1, lines 238–243)**: on `binaryOrthogonalCQChannel` at
$p = (1/4, 3/4)$, `printedCor1CQGrad` disagrees with the true Riemannian simplex gradient
`(cqHolevoRGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters).1`. -/
theorem printedCor1CQGrad_example_ne_cqHolevoRGrad :
    printedCor1CQGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters ≠
      (cqHolevoRGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters).1 := by
  intro h
  have hsum := congrArg (fun f : Fin (Fintype.card (Fin 2)) → ℝ ↦ ∑ x, f x) h
  rw [(cqHolevoRGrad binaryOrthogonalCQChannel qubitSimplexQuarterThreeQuarters).2] at hsum
  exact sum_printedCor1CQGrad_example_ne_zero hsum

end Cor1Counterexample

/-! ### 3. Counterexample to Proposition 2 (`prop:2copy_qq_de`, product-state sphere gradient) -/

section Prop2Counterexample

/-- Printed product-state sphere gradient formula in Proposition 2 (`prop:2copy_qq_de`,
lines 267–273 of `arXiv:2501.11576v1`) with weights $(1 - q_j)$ and $(1 - p_i)$:
$$(1 - q_j)\bigl([\mathrm{grad}\,f_{\Phi_1}(m_1)]_i \otimes |\phi_j\rangle\bigr) +
(1 - p_i)\bigl(|\psi_i\rangle \otimes [\mathrm{grad}\,f_{\Phi_2}(m_2)]_j\bigr).$$ -/
def printedProp2KronSndGrad {n₁ k₁ n₂ k₂ : Type*} [Fintype n₁] [Fintype k₁] [DecidableEq k₁]
    [Fintype n₂] [Fintype k₂] [DecidableEq k₂] {N₁ N₂ : ℕ}
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (m₁ : HolevoManifold n₁ N₁) (m₂ : HolevoManifold n₂ N₂)
    (i : Fin N₁) (j : Fin N₂) : EuclideanSpace ℂ (n₁ × n₂) :=
  (1 - m₂.1.1 j) • kronVec ((holevoCostRGrad Φ₁ m₁).2 i).1 (m₂.2 j).1 +
    (1 - m₁.1.1 i) • kronVec (m₁.2 i).1 ((holevoCostRGrad Φ₂ m₂).2 j).1

/-- Qubit depolarizing channel $\mathcal{D}_{1/2}^{(2)}$ with noise parameter $\lambda = 1/2$,
whose outputs are strictly positive definite on all density matrices. -/
def qubitDepolHalf : QuantumChannel (Fin 2) (Fin 2) :=
  depolarizingChannel (Fin 2) (1 / 2) (by norm_num) (by norm_num)

/-- Concrete open-simplex distribution $p = (3/8, 5/8) \in \Delta_+^1$. -/
def qubitSimplexThreeEighthsFiveEighths : OpenSimplex 2 :=
  ⟨![3 / 8, 5 / 8],
   fun i ↦ by fin_cases i <;> norm_num,
   by simp [Fin.sum_univ_two]; norm_num⟩

/-- Normalized pure state $|\psi_0\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$. -/
def qubitPlusState : PureStateSphere (Fin 2) :=
  ⟨WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)], by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num⟩

/-- Normalized pure state
$|\psi_1\rangle = \frac{3}{\sqrt{10}}|0\rangle - \frac{1}{\sqrt{10}}|1\rangle$. -/
def qubitSkewState : PureStateSphere (Fin 2) :=
  ⟨WithLp.toLp 2 ![(3 / Real.sqrt 10 : ℂ), (-1 / Real.sqrt 10 : ℂ)], by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num⟩

/-- Two-state qubit ensemble with $p = (3/8, 5/8)$ and pure states `qubitPlusState`,
`qubitSkewState`, chosen so that the average state $\sum_i p_i |\psi_i\rangle\langle\psi_i|$ is
diagonal (`diag(3/4, 1/4)`). -/
def qubitSkewEnsemble : HolevoManifold (Fin 2) 2 :=
  ⟨qubitSimplexThreeEighthsFiveEighths, ![qubitPlusState, qubitSkewState]⟩

private lemma toDensityMatrix_apply (ψ : PureStateSphere (Fin 2)) (i j : Fin 2) :
    ψ.toDensityMatrix i j = ψ.1.ofLp i * star (ψ.1.ofLp j) := by
  rw [PureStateSphere.toDensityMatrix_def, CStarMatrix.pureState_apply]

private lemma qubitDepolHalf_apply_ofMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix.ofMatrix.symm (qubitDepolHalf (CStarMatrix.ofMatrix M)) =
      ((1 / 2 : ℝ) : ℂ) • M +
        ((1 / 4 : ℝ) : ℂ) • (M.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  simp only [qubitDepolHalf, depolarizingChannel_apply, Fintype.card_fin,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
    CStarMatrix.ofMatrix_apply, CStarMatrix.trace_def, Equiv.symm_apply_apply,
    CStarMatrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul, smul_eq_mul]
  push_cast; ring

private lemma qubitSkewEnsemble_avg_eq :
    (∑ r : Fin 2,
        qubitSkewEnsemble.1.1 r • qubitDepolHalf (qubitSkewEnsemble.2 r).toDensityMatrix) =
      CStarMatrix.ofMatrix
        (Matrix.diagonal fun i : Fin 2 ↦ ((![(5 / 8 : ℝ), (3 / 8 : ℝ)] i : ℝ) : ℂ)) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq10 : (Real.sqrt 10 : ℂ) ^ 2 = 10 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitSkewEnsemble, qubitSimplexThreeEighthsFiveEighths, qubitPlusState, qubitSkewState,
      PureStateSphere.toDensityMatrix_def, CStarMatrix.pureState_apply, qubitDepolHalf,
      depolarizingChannel_apply, CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two] <;>
    field_simp <;> simp only [hsq2, hsq10, map_ofNat] <;> norm_num

private lemma qubitDepolHalf_plus_eigenvector :
    let σ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix.symm (qubitDepolHalf qubitPlusState.toDensityMatrix)
    σ₀.toEuclideanLin qubitPlusState.1 = ((3 / 4 : ℝ) : ℂ) • qubitPlusState.1 := by
  intro σ₀
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hmat :
      σ₀ = Matrix.of ![![((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)],
        ![((1 / 4 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [σ₀, CStarMatrix.ofMatrix_symm_apply, qubitDepolHalf, depolarizingChannel_apply,
          Fintype.card_fin, CStarMatrix.add_apply, CStarMatrix.smul_apply,
          PureStateSphere.toDensityMatrix_def, CStarMatrix.pureState_apply,
          CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two, CStarMatrix.one_apply,
          Matrix.of_apply, Complex.real_smul, smul_eq_mul]
       simp [qubitPlusState]
       field_simp
       rw [hsq2]
       norm_num)
  ext a
  rw [hmat]
  fin_cases a <;>
    simp [toLpLin_apply, qubitPlusState] <;>
    ring

private lemma applyHeisenbergDual_qubitDepolHalf_apply (X : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin 2)) (a : Fin 2) :
    (applyHeisenbergDual qubitDepolHalf X ψ).ofLp a =
      (((1 / 2 : ℝ) : ℂ) * (X *ᵥ WithLp.ofLp ψ) a +
        ((1 / 4 : ℝ) : ℂ) * X.trace * ψ.ofLp a) := by
  have heq (b : Fin 2) :
      (CStarMatrix.ofMatrix.symm (qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix X))) a b =
        ((1 / 2 : ℝ) : ℂ) * X a b +
          (if b = a then ((1 / 4 : ℝ) : ℂ) * X.trace else 0) := by
    have htr :
        (CStarMatrix.ofMatrix.symm (qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix X))) a b =
          CStarMatrix.trace
            (CStarMatrix.ofMatrix (Matrix.single b a (1 : ℂ)) *
              qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix X)) := by
      simp only [CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
    rw [htr, CompletelyPositiveMap.trace_mul_dual]
    change (CStarMatrix.ofMatrix.symm
        (qubitDepolHalf (CStarMatrix.ofMatrix (Matrix.single b a (1 : ℂ)))) * X).trace = _
    rw [qubitDepolHalf_apply_ofMatrix]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] <;> ring
  simp only [applyHeisenbergDual_def, applyMatrix_apply, heq, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_ite_eq']
  simp; ring

private lemma holevoCostRGrad_qubitSkewEnsemble_zero_ne :
    ((holevoCostRGrad qubitDepolHalf qubitSkewEnsemble).2 0).1 ≠ 0 := by
  intro hg0
  have hgrad := holevoCostRGrad_snd_apply qubitDepolHalf qubitSkewEnsemble 0
  rw [hg0] at hgrad
  let σ : Matrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix.symm
      (∑ r : Fin 2,
        qubitSkewEnsemble.1.1 r • qubitDepolHalf (qubitSkewEnsemble.2 r).toDensityMatrix)
  let σ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix.symm (qubitDepolHalf qubitPlusState.toDensityMatrix)
  have hσ_eq :
      σ = Matrix.diagonal fun i : Fin 2 ↦ ((![(5 / 8 : ℝ), (3 / 8 : ℝ)] i : ℝ) : ℂ) := by
    dsimp only [σ]; rw [qubitSkewEnsemble_avg_eq]; rfl
  have hσ₀_herm : σ₀.IsHermitian :=
    (qubitDepolHalf.map_isDensityMatrix qubitPlusState.isDensityMatrix_toDensityMatrix).isHermitian
  have hcfc_σ₀ : cfc Real.log σ₀ *ᵥ WithLp.ofLp qubitPlusState.1 =
      ((Real.log (3 / 4 : ℝ) : ℝ) : ℂ) • WithLp.ofLp qubitPlusState.1 :=
    congrArg WithLp.ofLp
      (hσ₀_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log qubitDepolHalf_plus_eigenvector)
  have hdual_σ₀ :
      applyHeisenbergDual qubitDepolHalf (cfc Real.log σ₀) qubitPlusState.1 =
        (((1 / 2 : ℝ) : ℂ) * (Real.log (3 / 4 : ℝ) : ℂ) +
          ((1 / 4 : ℝ) : ℂ) * (cfc Real.log σ₀).trace) • qubitPlusState.1 := by
    ext a
    rw [applyHeisenbergDual_qubitDepolHalf_apply, hcfc_σ₀]
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdual_σ :
      applyHeisenbergDual qubitDepolHalf (cfc Real.log σ) qubitPlusState.1 =
        WithLp.toLp 2
          ![(((3 / 4 : ℝ) * Real.log (5 / 8 : ℝ) + (1 / 4 : ℝ) * Real.log (3 / 8 : ℝ) : ℝ) : ℂ) *
              (1 / Real.sqrt 2 : ℂ),
            (((1 / 4 : ℝ) * Real.log (5 / 8 : ℝ) + (3 / 4 : ℝ) * Real.log (3 / 8 : ℝ) : ℝ) : ℂ) *
              (1 / Real.sqrt 2 : ℂ)] := by
    ext a
    rw [applyHeisenbergDual_qubitDepolHalf_apply, hσ_eq, cfc_log_diagonal_ofReal]
    fin_cases a <;>
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        ↓reduceIte, Matrix.mulVec, dotProduct, qubitPlusState, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      push_cast <;> ring
  let c : ℂ :=
    (((Real.log 2)⁻¹ : ℝ) : ℂ) *
        -(((1 / 2 : ℝ) : ℂ) * (Real.log (3 / 4 : ℝ) : ℂ) +
          ((1 / 4 : ℝ) : ℂ) * (cfc Real.log σ₀).trace) +
      (relEntropy2Real (qubitDepolHalf qubitPlusState.toDensityMatrix)
        (∑ r : Fin 2, qubitSkewEnsemble.1.1 r •
          qubitDepolHalf (qubitSkewEnsemble.2 r).toDensityMatrix) : ℂ)
  have hsum_eq :
      applyHeisenbergDual qubitDepolHalf (log2Diff σ σ₀) qubitPlusState.1 +
          (relEntropy2Real (qubitDepolHalf qubitPlusState.toDensityMatrix)
            (∑ r : Fin 2, qubitSkewEnsemble.1.1 r •
              qubitDepolHalf (qubitSkewEnsemble.2 r).toDensityMatrix) : ℂ) •
            qubitPlusState.1 =
        (((Real.log 2)⁻¹ : ℝ) : ℂ) •
            applyHeisenbergDual qubitDepolHalf (cfc Real.log σ) qubitPlusState.1 +
          c • qubitPlusState.1 := by
    have hsplit :
        applyHeisenbergDual qubitDepolHalf (log2Diff σ σ₀) qubitPlusState.1 =
          (((Real.log 2)⁻¹ : ℝ) : ℂ) •
              applyHeisenbergDual qubitDepolHalf (cfc Real.log σ) qubitPlusState.1 -
            (((Real.log 2)⁻¹ : ℝ) : ℂ) •
              applyHeisenbergDual qubitDepolHalf (cfc Real.log σ₀) qubitPlusState.1 := by
      have hlin :
          qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix (log2Diff σ σ₀)) =
            ((Real.log 2)⁻¹ : ℝ) •
              (qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix (cfc Real.log σ)) -
                qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix (cfc Real.log σ₀))) := by
        have hof :
            CStarMatrix.ofMatrix (log2Diff σ σ₀) =
              ((Real.log 2)⁻¹ : ℝ) •
                (CStarMatrix.ofMatrix (cfc Real.log σ) -
                  CStarMatrix.ofMatrix (cfc Real.log σ₀)) := rfl
        rw [hof, ← algebraMap_smul ℂ, map_smul, map_sub, algebraMap_smul]
      have hmat (a x : Fin 2) :
          (CStarMatrix.ofMatrix.symm
            (qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix (log2Diff σ σ₀)))) a x =
            (((Real.log 2)⁻¹ : ℝ) : ℂ) *
              ((CStarMatrix.ofMatrix.symm
                  (qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix (cfc Real.log σ)))) a x -
                (CStarMatrix.ofMatrix.symm
                  (qubitDepolHalf.toCP.dual (CStarMatrix.ofMatrix (cfc Real.log σ₀)))) a x) := by
        rw [hlin]; rfl
      ext a
      simp only [applyHeisenbergDual_def, applyMatrix_apply, hmat, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hsplit, hdual_σ₀]
    ext a
    simp only [c, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hgrad0 :
      (0 : EuclideanSpace ℂ (Fin 2)) =
        (2 * qubitSkewEnsemble.1.1 0) •
          (applyHeisenbergDual qubitDepolHalf (log2Diff σ σ₀) qubitPlusState.1 +
            (relEntropy2Real (qubitDepolHalf qubitPlusState.toDensityMatrix)
              (∑ r : Fin 2, qubitSkewEnsemble.1.1 r •
                qubitDepolHalf (qubitSkewEnsemble.2 r).toDensityMatrix) : ℂ) •
              qubitPlusState.1) := hgrad
  rw [hsum_eq, hdual_σ] at hgrad0
  have h0_coord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) hgrad0
  have h1_coord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) hgrad0
  simp only [qubitSkewEnsemble, qubitSimplexThreeEighthsFiveEighths, qubitPlusState,
    PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, RCLike.real_smul_eq_coe_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0_coord h1_coord
  have hdiff :
      ((2 * (3 / 8 : ℝ) : ℝ) : ℂ) *
        ((((Real.log 2)⁻¹ : ℝ) : ℂ) *
          (((1 / 2 : ℝ) * (Real.log (5 / 8 : ℝ) - Real.log (3 / 8 : ℝ)) : ℝ) : ℂ) *
          (1 / Real.sqrt 2 : ℂ)) = 0 := by
    have hsub := congrArg₂ (· - ·) h0_coord h1_coord
    rw [sub_self] at hsub
    convert hsub.symm using 1; push_cast; ring
  have hlog_ne : Real.log (5 / 8 : ℝ) - Real.log (3 / 8 : ℝ) ≠ 0 := by
    have hlt : Real.log (3 / 8 : ℝ) < Real.log (5 / 8 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h1 : ((2 * (3 / 8 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have h2 : (((Real.log 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero log_two_ne_zero)
  have h3 : (((1 / 2 : ℝ) * (Real.log (5 / 8 : ℝ) - Real.log (3 / 8 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hlog_ne)
  have h4 : (1 / Real.sqrt 2 : ℂ) ≠ 0 := one_div_ne_zero hsqrt_ne
  exact absurd hdiff (mul_ne_zero h1 (mul_ne_zero (mul_ne_zero h2 h3) h4))

/-- **Counterexample 3 (Proposition 2, `prop:2copy_qq_de`, lines 267–273)**: on two copies of
`qubitDepolHalf` (which maps every density matrix to a strictly positive definite state) at
`qubitSkewEnsemble`, the printed product-state sphere gradient `printedProp2KronSndGrad` at
`(0, 0)` disagrees with the true Riemannian sphere gradient of
`qubitDepolHalf.kronecker qubitDepolHalf` on
`kronHolevoManifold qubitSkewEnsemble qubitSkewEnsemble`. -/
theorem printedProp2KronSndGrad_example_ne_rgrad :
    printedProp2KronSndGrad qubitDepolHalf qubitDepolHalf
        qubitSkewEnsemble qubitSkewEnsemble 0 0 ≠
      ((holevoCostRGrad (qubitDepolHalf.kronecker qubitDepolHalf)
        (kronHolevoManifold qubitSkewEnsemble qubitSkewEnsemble)).2
        (finProdFinEquiv (0, 0))).1 := by
  have hpos :
      ∀ i, (CStarMatrix.ofMatrix.symm
        (qubitDepolHalf (qubitSkewEnsemble.2 i).toDensityMatrix)).PosDef := fun i ↦
    depolarizingChannel_posDef (Fin 2) (by norm_num) (by norm_num)
      (qubitSkewEnsemble.2 i).isDensityMatrix_toDensityMatrix
  rw [holevoCostRGrad_kronecker_snd_apply qubitDepolHalf qubitDepolHalf
    qubitSkewEnsemble qubitSkewEnsemble hpos hpos 0 0, printedProp2KronSndGrad]
  let g₀ : EuclideanSpace ℂ (Fin 2) :=
    ((holevoCostRGrad qubitDepolHalf qubitSkewEnsemble).2 0).1
  let v : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    kronVec g₀ qubitPlusState.1 + kronVec qubitPlusState.1 g₀
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h00 := congrArg (fun w : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ w.ofLp (0, 0)) hv0
    have h11 := congrArg (fun w : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ w.ofLp (1, 1)) hv0
    simp only [v, PiLp.add_apply, PiLp.zero_apply, kronVec_apply, qubitPlusState,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hg0_0 : g₀.ofLp 0 = 0 := by
      have : (2 : ℂ) * g₀.ofLp 0 * (1 / (Real.sqrt 2 : ℂ)) = 0 := by linear_combination h00
      simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, one_div, inv_eq_zero,
        hsqrt_ne, or_false] at this
      exact this
    have hg0_1 : g₀.ofLp 1 = 0 := by
      have : (2 : ℂ) * g₀.ofLp 1 * (1 / (Real.sqrt 2 : ℂ)) = 0 := by linear_combination h11
      simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, one_div, inv_eq_zero,
        hsqrt_ne, or_false] at this
      exact this
    apply holevoCostRGrad_qubitSkewEnsemble_zero_ne
    ext a; fin_cases a <;> assumption
  have hp0 : qubitSkewEnsemble.1.1 0 = 3 / 8 := rfl
  have hprinted :
      (1 - qubitSkewEnsemble.1.1 0) • kronVec g₀ (qubitSkewEnsemble.2 0).1 +
        (1 - qubitSkewEnsemble.1.1 0) • kronVec (qubitSkewEnsemble.2 0).1 g₀ =
      (5 / 8 : ℝ) • v := by
    change (1 - qubitSkewEnsemble.1.1 0) • kronVec g₀ qubitPlusState.1 +
      (1 - qubitSkewEnsemble.1.1 0) • kronVec qubitPlusState.1 g₀ = (5 / 8 : ℝ) • v
    rw [hp0, ← smul_add]
    congr 1
    norm_num
  have htrue :
      qubitSkewEnsemble.1.1 0 • kronVec g₀ (qubitSkewEnsemble.2 0).1 +
        qubitSkewEnsemble.1.1 0 • kronVec (qubitSkewEnsemble.2 0).1 g₀ =
      (3 / 8 : ℝ) • v := by
    change qubitSkewEnsemble.1.1 0 • kronVec g₀ qubitPlusState.1 +
      qubitSkewEnsemble.1.1 0 • kronVec qubitPlusState.1 g₀ = (3 / 8 : ℝ) • v
    rw [hp0, ← smul_add]
  change (1 - qubitSkewEnsemble.1.1 0) • kronVec g₀ (qubitSkewEnsemble.2 0).1 +
      (1 - qubitSkewEnsemble.1.1 0) • kronVec (qubitSkewEnsemble.2 0).1 g₀ ≠
    qubitSkewEnsemble.1.1 0 • kronVec g₀ (qubitSkewEnsemble.2 0).1 +
      qubitSkewEnsemble.1.1 0 • kronVec (qubitSkewEnsemble.2 0).1 g₀
  rw [hprinted, htrue]
  intro hsmul
  have hcoeff := smul_left_injective ℝ hv_ne hsmul
  norm_num at hcoeff

end Prop2Counterexample

end

end Papers.arxiv_2501_11576
