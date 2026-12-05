module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2509_16777.BlockEncodeFh
public import Papers.arxiv_2509_16777.ContinuousDilation
public import Papers.arxiv_2509_16777.Discretization
public import Papers.arxiv_2509_16777.Mottonen
public import Papers.arxiv_2509_16777.QSP
public import Papers.arxiv_2509_16777.StatePrep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Dilated Hamiltonian Block-Encoding and Evaluation Step (Sections 4.2–4.3)

Formalization of the assembly of the total dilated Hamiltonian block-encoding (Algorithm 3,
Figure 5) and the evaluation step with reflection oracles and amplitude amplification (Section 4.3,
Figure 6) of Seonggeun Park, *Explicit Quantum Circuits for Simulating Linear Differential
Equations via Dilation* (`arXiv:2509.16777`, `main.tex:1074-1261`).

## Main definitions

* `Papers.arxiv_2509_16777.kroneckerBE`, `prepTot`, `selectTot`, `uTot`: tensor-product
  block-encoding and Figure 5 LCU block-encoding of `I ⊗ H + i θ F_h ⊗ K`
  (`fig:block-encoding-total`, `alg:combine-and-simulate`).
* `Papers.arxiv_2509_16777.reflectionSChi`, `reflectionS0`, `amplitudeAmplificationOp`:
  evaluation-step reflection oracles (`fig:reflections`) and Brassard–Høyer–Mosca–Tapp amplitude
  amplification (`main.tex:1175-1261`).

## Main results

* `Papers.arxiv_2509_16777.norm_kronecker_le`, `blockEncoding_kronecker`: unconditional
  `ε₁ + ε₂ + ε₁ ε₂` tensor-product block-encoding error bound (`main.tex:1087-1099`).
* `Papers.arxiv_2509_16777.uTot_isBlockEncoding_dilatedHamiltonian`, `uTot_concrete_thetaFh`:
  Algorithm 3 (`alg:combine-and-simulate`) correctness for `dilatedHamiltonian`.
* `Papers.arxiv_2509_16777.mem_midIndices_iff_two_msbs`,
  `reflectionSChi_apply_iff_midIndices`, `reflectionS0_eq_sub_proj`,
  `amplitudeAmplification_iterate`, and `exists_quantumCircuits_witness`.
-/

public section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_16777

section TotalHamiltonianBE

/-- `L²` operator norm submultiplicativity for Kronecker products: `‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_kronecker_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsplit : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hA1 : ‖A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)‖ ≤ ‖A‖ := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) x‖ ^ 2 ≤
        (‖A‖ * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      have hslice : ∀ j : ι₂,
          (∑ i : ι₁,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) x).ofLp (i, j)‖ ^ 2) ≤
          ‖A‖ ^ 2 * ∑ i : ι₁, ‖x.ofLp (i, j)‖ ^ 2 := by
        intro j
        let xj : EuclideanSpace ℂ ι₁ := WithLp.toLp 2 fun i ↦ x.ofLp (i, j)
        have hcoord : ∀ i : ι₁,
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) x).ofLp (i, j) =
            (Matrix.toEuclideanCLM (𝕜 := ℂ) A xj).ofLp i := by
          intro i
          change ((A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) *ᵥ x.ofLp) (i, j) = (A *ᵥ xj.ofLp) i
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp [xj]
          · intro j' _ hj'; simp [Matrix.one_apply_ne (Ne.symm hj')]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hcoord]
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq (x := xj)]
        have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) xj
        rw [← Matrix.cstar_norm_def] at hle
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      calc
        ∑ j : ι₂, ∑ i : ι₁,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) x).ofLp (i, j)‖ ^ 2
          ≤ ∑ j : ι₂, ‖A‖ ^ 2 * ∑ i : ι₁, ‖x.ofLp (i, j)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hslice j
        _ = ‖A‖ ^ 2 * ∑ i : ι₁, ∑ j : ι₂, ‖x.ofLp (i, j)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = (‖A‖ * ‖x‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) x),
      mul_nonneg (norm_nonneg A) (norm_nonneg x)]
  have h1B : ‖(1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) x‖ ^ 2 ≤
        (‖B‖ * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hslice : ∀ i : ι₁,
          (∑ j : ι₂,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) x).ofLp (i, j)‖ ^ 2) ≤
          ‖B‖ ^ 2 * ∑ j : ι₂, ‖x.ofLp (i, j)‖ ^ 2 := by
        intro i
        let xi : EuclideanSpace ℂ ι₂ := WithLp.toLp 2 fun j ↦ x.ofLp (i, j)
        have hcoord : ∀ j : ι₂,
            (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) x).ofLp (i, j) =
            (Matrix.toEuclideanCLM (𝕜 := ℂ) B xi).ofLp j := by
          intro j
          change (((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) *ᵥ x.ofLp) (i, j) = (B *ᵥ xi.ofLp) j
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i]
          · simp [xi]
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ ?_
            simp [Matrix.one_apply_ne (Ne.symm hi')]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hcoord]
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq (x := xi)]
        have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) B) xi
        rw [← Matrix.cstar_norm_def] at hle
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      calc
        ∑ i : ι₁, ∑ j : ι₂,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) x).ofLp (i, j)‖ ^ 2
          ≤ ∑ i : ι₁, ‖B‖ ^ 2 * ∑ j : ι₂, ‖x.ofLp (i, j)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hslice i
        _ = ‖B‖ ^ 2 * ∑ i : ι₁, ∑ j : ι₂, ‖x.ofLp (i, j)‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = (‖B‖ * ‖x‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) x),
      mul_nonneg (norm_nonneg B) (norm_nonneg x)]
  calc
    ‖A ⊗ₖ B‖ = ‖(A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B)‖ := by rw [hsplit]
    _ ≤ ‖A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)‖ * ‖(1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B‖ := norm_mul_le _ _
    _ ≤ ‖A‖ * ‖B‖ := mul_le_mul hA1 h1B (norm_nonneg _) (norm_nonneg A)

/-- Tensor-product block-encoding `U₁ ⊗ U₂` with reordered `(ancilla₁ × ancilla₂) × (sys₁ × sys₂)`
registers (`main.tex:1087-1099`). -/
def kroneckerBE {α₁ α₂ ι₁ ι₂ : Type*}
    (U₁ : Matrix (α₁ × ι₁) (α₁ × ι₁) ℂ) (U₂ : Matrix (α₂ × ι₂) (α₂ × ι₂) ℂ) :
    Matrix ((α₁ × α₂) × (ι₁ × ι₂)) ((α₁ × α₂) × (ι₁ × ι₂)) ℂ :=
  Matrix.reindex (Equiv.prodProdProdComm α₁ ι₁ α₂ ι₂) (Equiv.prodProdProdComm α₁ ι₁ α₂ ι₂)
    (U₁ ⊗ₖ U₂)

theorem kroneckerBE_mem_unitaryGroup {α₁ α₂ ι₁ ι₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {U₁ : Matrix (α₁ × ι₁) (α₁ × ι₁) ℂ} {U₂ : Matrix (α₂ × ι₂) (α₂ × ι₂) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (α₁ × ι₁) ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup (α₂ × ι₂) ℂ) :
    kroneckerBE U₁ U₂ ∈ Matrix.unitaryGroup ((α₁ × α₂) × (ι₁ × ι₂)) ℂ :=
  reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup hU₁ hU₂)

theorem kroneckerBE_ancillaBlock {α₁ α₂ ι₁ ι₂ : Type*} (a₁ : α₁) (a₂ : α₂)
    (U₁ : Matrix (α₁ × ι₁) (α₁ × ι₁) ℂ) (U₂ : Matrix (α₂ × ι₂) (α₂ × ι₂) ℂ) :
    ancillaBlock (a₁, a₂) (kroneckerBE U₁ U₂) = ancillaBlock a₁ U₁ ⊗ₖ ancillaBlock a₂ U₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [ancillaBlock_apply, kroneckerBE, Equiv.prodProdProdComm]

/-- **Tensor-Product Block-Encoding Error Bound** (`main.tex:1087-1099`, `alg:combine-and-simulate`
step 2): if `U₁` is an `(α₁, a₁, ε₁)` block-encoding of `A₁` and `U₂` is an `(α₂, a₂, ε₂)`
block-encoding of `A₂`, then `kroneckerBE U₁ U₂` is unconditionally an
`(α₁ α₂, (a₁, a₂), ε₁ + ε₂ + ε₁ ε₂)` block-encoding of `A₁ ⊗ₖ A₂`. -/
theorem blockEncoding_kronecker {α₁ α₂ ι₁ ι₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {a₁ : α₁} {a₂ : α₂} {U₁ : Matrix (α₁ × ι₁) (α₁ × ι₁) ℂ} {U₂ : Matrix (α₂ × ι₂) (α₂ × ι₂) ℂ}
    {A₁ : Matrix ι₁ ι₁ ℂ} {A₂ : Matrix ι₂ ι₂ ℂ} {s₁ s₂ ε₁ ε₂ : ℝ}
    (h1 : IsBlockEncoding a₁ U₁ A₁ s₁ ε₁) (h2 : IsBlockEncoding a₂ U₂ A₂ s₂ ε₂) :
    IsBlockEncoding (a₁, a₂) (kroneckerBE U₁ U₂) (A₁ ⊗ₖ A₂) (s₁ * s₂) (ε₁ + ε₂ + ε₁ * ε₂) := by
  rcases (isBlockEncoding_iff _ _ _ _ _).mp h1 with ⟨hU₁, hs₁, hε₁, hE₁⟩
  rcases (isBlockEncoding_iff _ _ _ _ _).mp h2 with ⟨hU₂, hs₂, hε₂, hE₂⟩
  rw [isBlockEncoding_iff]
  refine ⟨kroneckerBE_mem_unitaryGroup hU₁ hU₂, mul_pos hs₁ hs₂, by positivity, ?_⟩
  rw [kroneckerBE_ancillaBlock]
  set B₁ := ancillaBlock a₁ U₁
  set B₂ := ancillaBlock a₂ U₂
  set E₁ := B₁ - ((s₁⁻¹ : ℝ) : ℂ) • A₁
  set E₂ := B₂ - ((s₂⁻¹ : ℝ) : ℂ) • A₂
  have hB₁ : ‖B₁‖ ≤ 1 := norm_ancillaBlock_le_one a₁ hU₁
  have hB₂ : ‖B₂‖ ≤ 1 := norm_ancillaBlock_le_one a₂ hU₂
  have hdecomp :
      B₁ ⊗ₖ B₂ - (((s₁ * s₂)⁻¹ : ℝ) : ℂ) • (A₁ ⊗ₖ A₂) =
        B₁ ⊗ₖ E₂ + E₁ ⊗ₖ B₂ - E₁ ⊗ₖ E₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
      E₁, E₂, smul_eq_mul, mul_inv]
    push_cast
    ring
  rw [hdecomp]
  calc
    ‖B₁ ⊗ₖ E₂ + E₁ ⊗ₖ B₂ - E₁ ⊗ₖ E₂‖
      ≤ ‖B₁ ⊗ₖ E₂ + E₁ ⊗ₖ B₂‖ + ‖E₁ ⊗ₖ E₂‖ := norm_sub_le _ _
    _ ≤ ‖B₁ ⊗ₖ E₂‖ + ‖E₁ ⊗ₖ B₂‖ + ‖E₁ ⊗ₖ E₂‖ := by linarith [norm_add_le (B₁ ⊗ₖ E₂) (E₁ ⊗ₖ B₂)]
    _ ≤ ‖B₁‖ * ‖E₂‖ + ‖E₁‖ * ‖B₂‖ + ‖E₁‖ * ‖E₂‖ := by
        linarith [norm_kronecker_le B₁ E₂, norm_kronecker_le E₁ B₂, norm_kronecker_le E₁ E₂]
    _ ≤ 1 * ε₂ + ε₁ * 1 + ε₁ * ε₂ := by
        have h1' : ‖B₁‖ * ‖E₂‖ ≤ 1 * ε₂ := mul_le_mul hB₁ hE₂ (norm_nonneg _) zero_le_one
        have h2' : ‖E₁‖ * ‖B₂‖ ≤ ε₁ * 1 := mul_le_mul hE₁ hB₂ (norm_nonneg _) hε₁
        have h3' : ‖E₁‖ * ‖E₂‖ ≤ ε₁ * ε₂ := mul_le_mul hE₁ hE₂ (norm_nonneg _) hε₁
        linarith
    _ = ε₁ + ε₂ + ε₁ * ε₂ := by ring

/-- Single-qubit mixer `Prep_tot = R_Y(2 arctan √(α_{FK} / α_H))` (`fig:block-encoding-total`,
`main.tex:1103`). -/
noncomputable def prepTot (αH αFK : ℝ) : Matrix Bool Bool ℂ :=
  ryGate (2 * Real.arctan (Real.sqrt (αFK / αH)))

private def equivBranch0 (αH αF αK ιA ι : Type*) :
    ((αF × αK) × ιA) × (αH × ι) ≃ (αH × (αF × αK)) × (ιA × ι) where
  toFun p := ((p.2.1, p.1.1), (p.1.2, p.2.2))
  invFun q := ((q.1.2, q.2.1), (q.1.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivBranch1 (αH αF αK ιA ι : Type*) :
    αH × ((αF × αK) × (ιA × ι)) ≃ (αH × (αF × αK)) × (ιA × ι) where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, (q.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Selector unitary `Select_tot = |0⟩⟨0| ⊗ (I ⊗ U_H) + |1⟩⟨1| ⊗ (i U_F ⊗ U_K)`
(`fig:block-encoding-total`, `main.tex:1111-1114`). -/
noncomputable def selectTot {αH αF αK ιA ι : Type*} [DecidableEq αH] [DecidableEq αF]
    [DecidableEq αK] [DecidableEq ιA]
    (UH : Matrix (αH × ι) (αH × ι) ℂ)
    (UF : Matrix (αF × ιA) (αF × ιA) ℂ)
    (UK : Matrix (αK × ι) (αK × ι) ℂ) :
    Matrix ((Bool × (αH × (αF × αK))) × (ιA × ι))
      ((Bool × (αH × (αF × αK))) × (ιA × ι)) ℂ :=
  let b0 : Matrix ((αH × (αF × αK)) × (ιA × ι)) ((αH × (αF × αK)) × (ιA × ι)) ℂ :=
    Matrix.reindex (equivBranch0 αH αF αK ιA ι) (equivBranch0 αH αF αK ιA ι)
      ((1 : Matrix ((αF × αK) × ιA) _ ℂ) ⊗ₖ UH)
  let b1 : Matrix ((αH × (αF × αK)) × (ιA × ι)) ((αH × (αF × αK)) × (ιA × ι)) ℂ :=
    Matrix.reindex (equivBranch1 αH αF αK ιA ι) (equivBranch1 αH αF αK ιA ι)
      ((1 : Matrix αH αH ℂ) ⊗ₖ (Complex.I • kroneckerBE UF UK))
  Matrix.reindex (Equiv.prodAssoc Bool (αH × (αF × αK)) (ιA × ι)).symm
    (Equiv.prodAssoc Bool (αH × (αF × αK)) (ιA × ι)).symm
    (Matrix.of fun p q ↦ if p.1 = q.1 then (if p.1 = false then b0 else b1) p.2 q.2 else 0)

/-- **Figure 5 & Algorithm 3** (`fig:block-encoding-total`, `alg:combine-and-simulate`,
`main.tex:1117`): total LCU block-encoding unitary
`U_tot = (Prep_totᴴ ⊗ I) Select_tot (Prep_tot ⊗ I)` for `I ⊗ H + i F ⊗ K`. -/
noncomputable def uTot {αH αF αK ιA ι : Type*} [Fintype αH] [Fintype αF] [Fintype αK]
    [Fintype ιA] [Fintype ι] [DecidableEq αH] [DecidableEq αF] [DecidableEq αK] [DecidableEq ιA]
    [DecidableEq ι] (αH_s αFK_s : ℝ)
    (UH : Matrix (αH × ι) (αH × ι) ℂ)
    (UF : Matrix (αF × ιA) (αF × ιA) ℂ)
    (UK : Matrix (αK × ι) (αK × ι) ℂ) :
    Matrix ((Bool × (αH × (αF × αK))) × (ιA × ι))
      ((Bool × (αH × (αF × αK))) × (ιA × ι)) ℂ :=
  let e : (Bool × (αH × (αF × αK))) × (ιA × ι) ≃
      Bool × ((αH × (αF × αK)) × (ιA × ι)) := Equiv.prodAssoc _ _ _
  let liftP : Matrix Bool Bool ℂ →
      Matrix ((Bool × (αH × (αF × αK))) × (ιA × ι))
        ((Bool × (αH × (αF × αK))) × (ιA × ι)) ℂ :=
    fun G ↦ Matrix.reindex e.symm e.symm (G ⊗ₖ (1 : Matrix _ _ ℂ))
  liftP (prepTot αH_s αFK_s)ᴴ * selectTot UH UF UK * liftP (prepTot αH_s αFK_s)

private theorem selectTot_mem_unitaryGroup {αH αF αK ιA ι : Type*} [Fintype αH] [Fintype αF]
    [Fintype αK] [Fintype ιA] [Fintype ι] [DecidableEq αH] [DecidableEq αF] [DecidableEq αK]
    [DecidableEq ιA] [DecidableEq ι]
    {UH : Matrix (αH × ι) (αH × ι) ℂ} {UF : Matrix (αF × ιA) (αF × ιA) ℂ}
    {UK : Matrix (αK × ι) (αK × ι) ℂ}
    (hUH : UH ∈ Matrix.unitaryGroup (αH × ι) ℂ)
    (hUF : UF ∈ Matrix.unitaryGroup (αF × ιA) ℂ)
    (hUK : UK ∈ Matrix.unitaryGroup (αK × ι) ℂ) :
    selectTot UH UF UK ∈ Matrix.unitaryGroup ((Bool × (αH × (αF × αK))) × (ιA × ι)) ℂ := by
  let b0 : Matrix ((αH × (αF × αK)) × (ιA × ι)) ((αH × (αF × αK)) × (ιA × ι)) ℂ :=
    Matrix.reindex (equivBranch0 αH αF αK ιA ι) (equivBranch0 αH αF αK ιA ι)
      ((1 : Matrix ((αF × αK) × ιA) _ ℂ) ⊗ₖ UH)
  let b1 : Matrix ((αH × (αF × αK)) × (ιA × ι)) ((αH × (αF × αK)) × (ιA × ι)) ℂ :=
    Matrix.reindex (equivBranch1 αH αF αK ιA ι) (equivBranch1 αH αF αK ιA ι)
      ((1 : Matrix αH αH ℂ) ⊗ₖ (Complex.I • kroneckerBE UF UK))
  have hb0 : b0 ∈ Matrix.unitaryGroup ((αH × (αF × αK)) × (ιA × ι)) ℂ :=
    reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (one_mem _) hUH)
  have hIK : Complex.I • kroneckerBE UF UK ∈ Matrix.unitaryGroup ((αF × αK) × (ιA × ι)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (kroneckerBE_mem_unitaryGroup hUF hUK)]
    have hI : star Complex.I * Complex.I = 1 := by rw [Complex.star_def, Complex.conj_I]; simp
    rw [hI, one_smul]
  have hb1 : b1 ∈ Matrix.unitaryGroup ((αH × (αF × αK)) × (ιA × ι)) ℂ :=
    reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (one_mem _) hIK)
  refine reindex_mem_unitaryGroup _
    (blockDiag_mem_unitaryGroup (fun c : Bool ↦ if c = false then b0 else b1) fun c ↦ ?_)
  cases c
  · exact hb0
  · exact hb1

theorem uTot_mem_unitaryGroup {αH αF αK ιA ι : Type*} [Fintype αH] [Fintype αF] [Fintype αK]
    [Fintype ιA] [Fintype ι] [DecidableEq αH] [DecidableEq αF] [DecidableEq αK] [DecidableEq ιA]
    [DecidableEq ι] (αH_s αFK_s : ℝ)
    {UH : Matrix (αH × ι) (αH × ι) ℂ} {UF : Matrix (αF × ιA) (αF × ιA) ℂ}
    {UK : Matrix (αK × ι) (αK × ι) ℂ}
    (hUH : UH ∈ Matrix.unitaryGroup (αH × ι) ℂ)
    (hUF : UF ∈ Matrix.unitaryGroup (αF × ιA) ℂ)
    (hUK : UK ∈ Matrix.unitaryGroup (αK × ι) ℂ) :
    uTot αH_s αFK_s UH UF UK ∈
      Matrix.unitaryGroup ((Bool × (αH × (αF × αK))) × (ιA × ι)) ℂ := by
  have hp : prepTot αH_s αFK_s ∈ Matrix.unitaryGroup Bool ℂ := ryGate_mem_unitaryGroup _
  have hpH : (prepTot αH_s αFK_s)ᴴ ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hp
  unfold uTot
  exact mul_mem (mul_mem
    (reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup hpH (one_mem _)))
    (selectTot_mem_unitaryGroup hUH hUF hUK))
    (reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup hp (one_mem _)))

/-- **Algorithm 3 & Figure 5** (`fig:block-encoding-total`, `alg:combine-and-simulate`,
`main.tex:1101-1172`): given block-encodings `UH`, `UF`, `UK` of `H`, `F`, `K` with parameters
`(α_H, a_H, ε_H)`, `(α_F, a_F, ε_F)`, `(α_K, a_K, ε_K)`, `uTot` is an
`(α_H + α_F α_K, (false, (a_H, (a_F, a_K))), ε_tot)` block-encoding of `dilatedHamiltonian F H K
= I ⊗ H + i F ⊗ K`, where
`ε_tot = (α_H / α_tot) ε_H + (α_F α_K / α_tot) (ε_F + ε_K + ε_F ε_K)`. -/
theorem uTot_isBlockEncoding_dilatedHamiltonian {αH αF αK ιA ι : Type*} [Fintype αH] [Fintype αF]
    [Fintype αK] [Fintype ιA] [Fintype ι] [DecidableEq αH] [DecidableEq αF] [DecidableEq αK]
    [DecidableEq ιA] [DecidableEq ι]
    {aH : αH} {aF : αF} {aK : αK}
    {UH : Matrix (αH × ι) (αH × ι) ℂ} {UF : Matrix (αF × ιA) (αF × ιA) ℂ}
    {UK : Matrix (αK × ι) (αK × ι) ℂ}
    {H K : Matrix ι ι ℂ} {F : Matrix ιA ιA ℂ}
    {αH_s αF_s αK_s εH εF εK : ℝ}
    (hH : IsBlockEncoding aH UH H αH_s εH)
    (hF : IsBlockEncoding aF UF F αF_s εF)
    (hK : IsBlockEncoding aK UK K αK_s εK) :
    let αTot := αH_s + αF_s * αK_s
    let εTot := (αH_s / αTot) * εH + (αF_s * αK_s / αTot) * (εF + εK + εF * εK)
    IsBlockEncoding (false, (aH, (aF, aK)))
      (uTot αH_s (αF_s * αK_s) UH UF UK) (dilatedHamiltonian F H K) αTot εTot := by
  dsimp only
  have hFK := blockEncoding_kronecker hF hK
  rcases (isBlockEncoding_iff _ _ _ _ _).mp hH with ⟨hUHu, hαH, hεH, hEH⟩
  rcases (isBlockEncoding_iff _ _ _ _ _).mp hF with ⟨hUFu, hαF, hεF, _⟩
  rcases (isBlockEncoding_iff _ _ _ _ _).mp hK with ⟨hUKu, hαK, hεK, _⟩
  rcases (isBlockEncoding_iff _ _ _ _ _).mp hFK with ⟨_, hαFK, hεFK, hEFK⟩
  set αFK := αF_s * αK_s
  set αTot := αH_s + αFK
  have hαTot : 0 < αTot := by positivity
  rw [isBlockEncoding_iff]
  refine ⟨uTot_mem_unitaryGroup αH_s αFK hUHu hUFu hUKu, hαTot, by positivity, ?_⟩
  set γ := Real.arctan (Real.sqrt (αFK / αH_s))
  have hcos_sq : Real.cos γ ^ 2 = αH_s / αTot := by
    rw [Real.cos_arctan, one_div, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [hαH.ne', hαTot.ne']
    ring
  have hsin_sq : Real.sin γ ^ 2 = αFK / αTot := by
    rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hαH.ne', hαTot.ne']
    ring
  have hblk : ancillaBlock (false, (aH, (aF, aK))) (uTot αH_s αFK UH UF UK) =
      (((αH_s / αTot : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ ancillaBlock aH UH) +
       (((αFK / αTot : ℝ) : ℂ) * Complex.I) • (ancillaBlock aF UF ⊗ₖ ancillaBlock aK UK)) := by
    set a0 : αH × (αF × αK) := (aH, (aF, aK))
    let e : (Bool × (αH × (αF × αK))) × (ιA × ι) ≃
        Bool × ((αH × (αF × αK)) × (ιA × ι)) := Equiv.prodAssoc _ _ _
    let liftP : Matrix Bool Bool ℂ →
        Matrix ((Bool × (αH × (αF × αK))) × (ιA × ι))
          ((Bool × (αH × (αF × αK))) × (ιA × ι)) ℂ :=
      fun G ↦ Matrix.reindex e.symm e.symm (G ⊗ₖ (1 : Matrix _ _ ℂ))
    have hP0 : ∀ b : Bool, prepTot αH_s αFK b false =
        if b then (Real.sin γ : ℂ) else (Real.cos γ : ℂ) := fun b ↦ by
      have hhalf : 2 * γ / 2 = γ := by ring
      cases b <;> simp [prepTot, ryGate_false_false, ryGate_true_false, hhalf, γ]
    have hP0H : ∀ b : Bool, (prepTot αH_s αFK)ᴴ false b =
        if b then (Real.sin γ : ℂ) else (Real.cos γ : ℂ) := fun b ↦ by
      rw [Matrix.conjTranspose_apply, hP0 b]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, RCLike.star_def, Complex.conj_ofReal]
    have hlift_apply : ∀ (G : Matrix Bool Bool ℂ) (c₁ c₂ : Bool)
        (r₁ r₂ : αH × (αF × αK)) (z₁ z₂ : ιA × ι),
        liftP G ((c₁, r₁), z₁) ((c₂, r₂), z₂) = if r₁ = r₂ ∧ z₁ = z₂ then G c₁ c₂ else 0 := by
      intro G c₁ c₂ r₁ r₂ z₁ z₂
      simp only [liftP, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.prodAssoc, Equiv.coe_fn_mk, Matrix.kronecker_apply]
      by_cases h : r₁ = r₂ ∧ z₁ = z₂
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : (r₁, z₁) ≠ (r₂, z₂) := fun h' ↦ h ⟨by cases h'; rfl, by cases h'; rfl⟩
        simp [h, Matrix.one_apply_ne hne]
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    have hu_eq : uTot αH_s αFK UH UF UK =
        liftP (prepTot αH_s αFK)ᴴ * selectTot UH UF UK * liftP (prepTot αH_s αFK) := rfl
    rw [ancillaBlock_apply, hu_eq, Matrix.mul_apply]
    have hmul_r : ∀ (A : Matrix ((Bool × (αH × (αF × αK))) × (ιA × ι)) _ ℂ),
        ∑ p, A ((false, a0), (x₁, y₁)) p * liftP (prepTot αH_s αFK) p ((false, a0), (x₂, y₂)) =
        A ((false, a0), (x₁, y₁)) ((false, a0), (x₂, y₂)) * (Real.cos γ : ℂ) +
        A ((false, a0), (x₁, y₁)) ((true, a0), (x₂, y₂)) * (Real.sin γ : ℂ) := by
      intro A
      rw [← Finset.sum_subset (s₁ := {((false, a0), (x₂, y₂)), ((true, a0), (x₂, y₂))})
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by intro h; cases h)]
        simp [hlift_apply, hP0]
      · rintro ⟨⟨b, r⟩, z⟩ _ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        have hne : ¬(r = a0 ∧ z = (x₂, y₂)) := by
          rintro ⟨rfl, rfl⟩
          cases b
          · exact hmem.1 rfl
          · exact hmem.2 rfl
        simp [hlift_apply, hne]
    rw [hmul_r]
    have hmul_l : ∀ c : Bool,
        (liftP (prepTot αH_s αFK)ᴴ * selectTot UH UF UK)
          ((false, a0), (x₁, y₁)) ((c, a0), (x₂, y₂)) =
        (Real.cos γ : ℂ) * selectTot UH UF UK ((false, a0), (x₁, y₁)) ((c, a0), (x₂, y₂)) +
        (Real.sin γ : ℂ) * selectTot UH UF UK ((true, a0), (x₁, y₁)) ((c, a0), (x₂, y₂)) := by
      intro c
      rw [Matrix.mul_apply, ← Finset.sum_subset
        (s₁ := {((false, a0), (x₁, y₁)), ((true, a0), (x₁, y₁))}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (by intro h; cases h)]
        simp only [hlift_apply, and_self, ↓reduceIte, hP0H, Bool.false_eq_true]
      · rintro ⟨⟨b, r⟩, z⟩ _ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        have hne : ¬(a0 = r ∧ (x₁, y₁) = z) := by
          rintro ⟨rfl, rfl⟩
          cases b
          · exact hmem.1 rfl
          · exact hmem.2 rfl
        simp [hlift_apply, hne]
    rw [hmul_l false, hmul_l true]
    have hsel_ft : selectTot UH UF UK ((false, a0), (x₁, y₁)) ((true, a0), (x₂, y₂)) = 0 := by
      simp [selectTot]
    have hsel_tf : selectTot UH UF UK ((true, a0), (x₁, y₁)) ((false, a0), (x₂, y₂)) = 0 := by
      simp [selectTot]
    have hsel_ff : selectTot UH UF UK ((false, a0), (x₁, y₁)) ((false, a0), (x₂, y₂)) =
        (1 : Matrix ιA ιA ℂ) x₁ x₂ * UH (aH, y₁) (aH, y₂) := by
      simp only [selectTot, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.prodAssoc, Equiv.coe_fn_mk, Matrix.of_apply, ↓reduceIte, equivBranch0,
        Equiv.coe_fn_symm_mk, Matrix.kronecker_apply, a0]
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · have hne : ((aF, aK), x₁) ≠ ((aF, aK), x₂) := fun h ↦ hx (by cases h; rfl)
        simp [Matrix.one_apply_ne hx, Matrix.one_apply_ne hne]
    have hsel_tt : selectTot UH UF UK ((true, a0), (x₁, y₁)) ((true, a0), (x₂, y₂)) =
        Complex.I * (UF (aF, x₁) (aF, x₂) * UK (aK, y₁) (aK, y₂)) := by
      simp [selectTot, equivBranch1, kroneckerBE, Equiv.prodProdProdComm, a0]
    rw [hsel_ft, hsel_tf, hsel_ff, hsel_tt]
    simp only [mul_zero, add_zero, zero_add, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kronecker_apply, ancillaBlock_apply, smul_eq_mul]
    have hc2 : (Real.cos γ : ℂ) * (Real.cos γ : ℂ) = ((αH_s / αTot : ℝ) : ℂ) := by
      exact_mod_cast (by rw [← sq]; exact hcos_sq : Real.cos γ * Real.cos γ = αH_s / αTot)
    have hs2 : (Real.sin γ : ℂ) * (Real.sin γ : ℂ) = ((αFK / αTot : ℝ) : ℂ) := by
      exact_mod_cast (by rw [← sq]; exact hsin_sq : Real.sin γ * Real.sin γ = αFK / αTot)
    linear_combination
      ((1 : Matrix ιA ιA ℂ) x₁ x₂ * UH (aH, y₁) (aH, y₂)) * hc2 +
      (Complex.I * (UF (aF, x₁) (aF, x₂) * UK (aK, y₁) (aK, y₂))) * hs2
  rw [hblk, dilatedHamiltonian_eq]
  have herr :
      (((αH_s / αTot : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ ancillaBlock aH UH) +
       (((αFK / αTot : ℝ) : ℂ) * Complex.I) • (ancillaBlock aF UF ⊗ₖ ancillaBlock aK UK)) -
      (((αTot⁻¹ : ℝ) : ℂ) • ((1 : Matrix ιA ιA ℂ) ⊗ₖ H + Complex.I • (F ⊗ₖ K))) =
      (((αH_s / αTot : ℝ) : ℂ) •
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ (ancillaBlock aH UH - ((αH_s⁻¹ : ℝ) : ℂ) • H))) +
      ((((αFK / αTot : ℝ) : ℂ) * Complex.I) •
        (ancillaBlock aF UF ⊗ₖ ancillaBlock aK UK - ((αFK⁻¹ : ℝ) : ℂ) • (F ⊗ₖ K))) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
      smul_eq_mul]
    push_cast
    field_simp [hαH.ne', hαFK.ne', hαTot.ne']
    ring
  rw [herr]
  rw [kroneckerBE_ancillaBlock] at hEFK
  have hnorm1 : ‖((1 : Matrix ιA ιA ℂ) ⊗ₖ (ancillaBlock aH UH - ((αH_s⁻¹ : ℝ) : ℂ) • H))‖ ≤ εH := by
    have h1 : ‖(1 : Matrix ιA ιA ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hx : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix ιA ιA ℂ) x = x := by
        ext i; change ((1 : Matrix ιA ιA ℂ) *ᵥ x.ofLp) i = x.ofLp i; simp
      rw [hx, one_mul]
    calc
      ‖(1 : Matrix ιA ιA ℂ) ⊗ₖ (ancillaBlock aH UH - ((αH_s⁻¹ : ℝ) : ℂ) • H)‖
        ≤ ‖(1 : Matrix ιA ιA ℂ)‖ * ‖ancillaBlock aH UH - ((αH_s⁻¹ : ℝ) : ℂ) • H‖ :=
          norm_kronecker_le _ _
      _ ≤ 1 * εH := mul_le_mul h1 hEH (norm_nonneg _) zero_le_one
      _ = εH := one_mul εH
  have hnorm_c1 : ‖((αH_s / αTot : ℝ) : ℂ)‖ = αH_s / αTot := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hnorm_c2 : ‖((αFK / αTot : ℝ) : ℂ) * Complex.I‖ = αFK / αTot := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Complex.norm_I, mul_one]
  calc
    ‖(((αH_s / αTot : ℝ) : ℂ) •
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ (ancillaBlock aH UH - ((αH_s⁻¹ : ℝ) : ℂ) • H))) +
      ((((αFK / αTot : ℝ) : ℂ) * Complex.I) •
        (ancillaBlock aF UF ⊗ₖ ancillaBlock aK UK - ((αFK⁻¹ : ℝ) : ℂ) • (F ⊗ₖ K)))‖
      ≤ ‖((αH_s / αTot : ℝ) : ℂ) •
          ((1 : Matrix ιA ιA ℂ) ⊗ₖ (ancillaBlock aH UH - ((αH_s⁻¹ : ℝ) : ℂ) • H))‖ +
        ‖(((αFK / αTot : ℝ) : ℂ) * Complex.I) •
          (ancillaBlock aF UF ⊗ₖ ancillaBlock aK UK - ((αFK⁻¹ : ℝ) : ℂ) • (F ⊗ₖ K))‖ :=
        norm_add_le _ _
    _ = (αH_s / αTot) * ‖(1 : Matrix ιA ιA ℂ) ⊗ₖ (ancillaBlock aH UH - ((αH_s⁻¹ : ℝ) : ℂ) • H)‖ +
        (αFK / αTot) *
          ‖ancillaBlock aF UF ⊗ₖ ancillaBlock aK UK - ((αFK⁻¹ : ℝ) : ℂ) • (F ⊗ₖ K)‖ := by
        rw [norm_smul, norm_smul, hnorm_c1, hnorm_c2]
    _ ≤ (αH_s / αTot) * εH + (αFK / αTot) * (εF + εK + εF * εK) := by
        have h1' : (αH_s / αTot) *
            ‖(1 : Matrix ιA ιA ℂ) ⊗ₖ (ancillaBlock aH UH - ((αH_s⁻¹ : ℝ) : ℂ) • H)‖ ≤
            (αH_s / αTot) * εH :=
          mul_le_mul_of_nonneg_left hnorm1 (by positivity)
        have h2' : (αFK / αTot) *
            ‖ancillaBlock aF UF ⊗ₖ ancillaBlock aK UK - ((αFK⁻¹ : ℝ) : ℂ) • (F ⊗ₖ K)‖ ≤
            (αFK / αTot) * (εF + εK + εF * εK) :=
          mul_le_mul_of_nonneg_left hEFK (by positivity)
        linarith

/-- End-to-end concrete instantiation of Algorithm 3 (`alg:combine-and-simulate`) with the
explicit `uThetaFh m a` circuit (`ε_{θF} = 0`, `α_{θF} = (θ / 2)(2M + 1)`). -/
theorem uTot_concrete_thetaFh {m a : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) {θ : ℝ} (hθ : 0 < θ)
    {αH αK ι : Type*} [Fintype αH] [Fintype αK] [Fintype ι] [DecidableEq αH] [DecidableEq αK]
    [DecidableEq ι] {aH : αH} {aK : αK}
    {UH : Matrix (αH × ι) (αH × ι) ℂ} {UK : Matrix (αK × ι) (αK × ι) ℂ}
    {H K : Matrix ι ι ℂ} {αH_s αK_s εH εK : ℝ}
    (hH : IsBlockEncoding aH UH H αH_s εH) (hK : IsBlockEncoding aK UK K αK_s εK) :
    let αTot := αH_s + alphaThetaFh m θ * αK_s
    let εTot := (αH_s / αTot) * εH + (alphaThetaFh m θ * αK_s / αTot) * εK
    IsBlockEncoding (false, (aH, (thetaFhAnc0 a, aK)))
      (uTot αH_s (alphaThetaFh m θ * αK_s) UH (uThetaFh m a) UK)
      (dilatedHamiltonian ((θ : ℂ) • opFhPow m) H K) αTot εTot := by
  have h := uTot_isBlockEncoding_dilatedHamiltonian hH (uThetaFh_isBlockEncoding hm ha hθ) hK
  simpa using h

end TotalHamiltonianBE

section EvaluationAndAA

/-- **Section 4.3 Mid-Interval Binary Characterization** (`main.tex:1198`):
when `M + 1 = 2^m` (`m ≥ 2`), an index `x : Fin (2^m)` belongs to `midIndices (2^m - 1)`
(i.e. `M / 4 ≤ x ≤ 3 M / 4`) if and only if its two most significant bits are `01` or `10`
(i.e. `testBit (m - 1) ≠ testBit (m - 2)`). -/
theorem mem_midIndices_iff_two_msbs {m : ℕ} (hm : 2 ≤ m) (x : Fin (2 ^ m)) :
    x.cast (Nat.sub_add_cancel Nat.one_le_two_pow).symm ∈ midIndices (2 ^ m - 1) ↔
      x.val.testBit (m - 1) ≠ x.val.testBit (m - 2) := by
  rw [mem_midIndices_iff, Fin.val_cast]
  have hm2 : m = (m - 2) + 2 := by omega
  have hpow2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    conv_lhs => rw [hm2]
    rw [pow_add]; ring
  have hpow1 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this, pow_succ]; ring
  have hlt : x.val < 4 * 2 ^ (m - 2) := by rw [← hpow2]; exact x.isLt
  have hrange :
      (((2 ^ m - 1 : ℕ) : ℝ) / 4 ≤ (x.val : ℝ) ∧
        (x.val : ℝ) ≤ 3 * ((2 ^ m - 1 : ℕ) : ℝ) / 4) ↔
      (2 ^ (m - 2) ≤ x.val ∧ x.val < 3 * 2 ^ (m - 2)) := by
    have hpos : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
    have hMreal : ((2 ^ m - 1 : ℕ) : ℝ) = 4 * (2 ^ (m - 2) : ℝ) - 1 := by
      have : (2 ^ m - 1) + 1 = 4 * 2 ^ (m - 2) := by omega
      have hc : (((2 ^ m - 1 : ℕ) : ℝ) + 1) = 4 * (2 ^ (m - 2) : ℝ) := by exact_mod_cast this
      linarith
    rw [hMreal]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : (2 ^ (m - 2) : ℝ) - 1 / 4 ≤ (x.val : ℝ) := by linarith
      have h2 : (x.val : ℝ) ≤ 3 * (2 ^ (m - 2) : ℝ) - 3 / 4 := by linarith
      have hn1 : 2 ^ (m - 2) ≤ x.val := by
        by_contra hlt'
        have : x.val + 1 ≤ 2 ^ (m - 2) := by omega
        have : (x.val : ℝ) + 1 ≤ (2 ^ (m - 2) : ℝ) := by exact_mod_cast this
        linarith
      have hn2 : x.val < 3 * 2 ^ (m - 2) := by
        by_contra hge
        have : 3 * 2 ^ (m - 2) ≤ x.val := by omega
        have : 3 * (2 ^ (m - 2) : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast this
        linarith
      exact ⟨hn1, hn2⟩
    · rintro ⟨h1, h2⟩
      have h1' : (2 ^ (m - 2) : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast h1
      have h2' : (x.val : ℝ) + 1 ≤ 3 * (2 ^ (m - 2) : ℝ) := by exact_mod_cast h2
      constructor <;> linarith
  rw [hrange]
  set q := 2 ^ (m - 2)
  have hq : 0 < q := by positivity
  have htb1 : x.val.testBit (m - 1) = decide (2 * q ≤ x.val) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow1]
    by_cases hge : 2 * q ≤ x.val
    · have hdiv : x.val / (2 * q) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [hge, hdiv]
    · have hdiv : x.val / (2 * q) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hdiv]
  have htb2 : x.val.testBit (m - 2) = decide ((q ≤ x.val ∧ x.val < 2 * q) ∨ 3 * q ≤ x.val) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hq4 : x.val / q < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hdm := Nat.div_add_mod x.val q
    have hrm := Nat.mod_lt x.val hq
    interval_cases hd : x.val / q
    · have : x.val < q := by omega
      simp [show ¬((q ≤ x.val ∧ x.val < 2 * q) ∨ 3 * q ≤ x.val) by omega]
    · have : q ≤ x.val ∧ x.val < 2 * q := by omega
      simp [this]
    · have : 2 * q ≤ x.val ∧ x.val < 3 * q := by omega
      simp [show ¬((q ≤ x.val ∧ x.val < 2 * q) ∨ 3 * q ≤ x.val) by omega]
    · have : 3 * q ≤ x.val := by omega
      simp [this]
  rw [htb1, htb2]
  by_cases h1 : q ≤ x.val <;> by_cases h2 : 2 * q ≤ x.val <;> by_cases h3 : 3 * q ≤ x.val <;>
    simp [h1, h2, h3] <;> omega

/-- **Figure 6(a)** (`fig:reflections`, `main.tex:1204-1228`): oracle reflection
`S_χ = Z_{m-1} Z_{m-2}` implemented using two Pauli-`Z` gates on the two most significant qubits
(`m ≥ 2`). -/
def reflectionSChi (m : ℕ) (hm : 2 ≤ m) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  pauliZOn m ⟨m - 1, by omega⟩ * pauliZOn m ⟨m - 2, by omega⟩

theorem reflectionSChi_mem_unitaryGroup (m : ℕ) (hm : 2 ≤ m) :
    reflectionSChi m hm ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ :=
  mul_mem (pauliZOn_mem_unitaryGroup m ⟨m - 1, by omega⟩)
    (pauliZOn_mem_unitaryGroup m ⟨m - 2, by omega⟩)

/-- `S_χ` flips the phase of `|x⟩` iff `x ∈ midIndices (2^m - 1)` (`main.tex:1206-1210`). -/
theorem reflectionSChi_apply_iff_midIndices {m : ℕ} (hm : 2 ≤ m) (x y : Fin (2 ^ m)) :
    reflectionSChi m hm x y =
      if x = y then
        (if x.cast (Nat.sub_add_cancel Nat.one_le_two_pow).symm ∈ midIndices (2 ^ m - 1)
          then (-1 : ℂ) else 1)
      else 0 := by
  simp only [mem_midIndices_iff_two_msbs hm]
  rw [reflectionSChi, Matrix.mul_apply, Finset.sum_eq_single x]
  · simp only [pauliZOn_apply, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      cases x.val.testBit (m - 1) <;> cases x.val.testBit (m - 2) <;> simp
    · simp [hxy]
  · intro z _ hz; simp [pauliZOn_apply, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Figure 6(b)** (`fig:reflections`, `main.tex:1212-1255`): reflection `S_0` flipping the phase
of the all-zero state `|0⟩^{⊗m}`. -/
def reflectionS0 (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.diagonal fun x ↦ if x = 0 then (-1 : ℂ) else 1

theorem reflectionS0_mem_unitaryGroup (m : ℕ) :
    reflectionS0 m ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · by_cases hx : x = 0 <;> simp [reflectionS0, Matrix.star_apply, hx]
    · intro z _ hz; simp [reflectionS0, Matrix.diagonal_apply_ne _ (Ne.symm hz)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.one_apply_ne hxy, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : x = z
    · subst hxz; simp [reflectionS0, Matrix.star_apply, Matrix.diagonal_apply_ne _ (Ne.symm hxy)]
    · simp [reflectionS0, Matrix.diagonal_apply_ne _ hxz]

/-- Matrix form `S_0 = I - 2 |0⟩⟨0|`. -/
theorem reflectionS0_eq_sub_proj (m : ℕ) :
    reflectionS0 m = 1 - (2 : ℂ) • Matrix.single (0 : Fin (2 ^ m)) 0 (1 : ℂ) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = 0
    · subst hx; simp [reflectionS0]; norm_num
    · simp [reflectionS0, hx, Ne.symm hx]
  · have hne : ¬((0 : Fin (2 ^ m)) = x ∧ (0 : Fin (2 ^ m)) = y) := by
      rintro ⟨rfl, rfl⟩; exact hxy rfl
    simp [reflectionS0, hxy, hne]

/-- Brassard–Høyer–Mosca–Tapp amplitude amplification iterate `Q = -A S_0 Aᴴ S_χ`
(`main.tex:1204-1221`). -/
def amplitudeAmplificationOp {ι : Type*} [Fintype ι]
    (A S0 SChi : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  -(A * S0 * Aᴴ * SChi)

/-- Action of the amplitude amplification operator `Q = -A S_0 Aᴴ S_χ` on a vector `v`. -/
theorem amplitudeAmplificationOp_mulVec {ι : Type*} [Fintype ι]
    (A S0 SChi : Matrix ι ι ℂ) (v : ι → ℂ) :
    amplitudeAmplificationOp A S0 SChi *ᵥ v = -(A *ᵥ (S0 *ᵥ (Aᴴ *ᵥ (SChi *ᵥ v)))) := by
  unfold amplitudeAmplificationOp
  simp only [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Brassard–Høyer–Mosca–Tapp Amplitude Amplification Theorem** (`main.tex:1198-1221`):
if `A` is unitary with `|ψ⟩ = A |0⟩ = sin θ_a |ψ_good⟩ + cos θ_a |ψ_bad⟩` for orthonormal vectors
`|ψ_good⟩, |ψ_bad⟩` with `S_χ |ψ_good⟩ = -|ψ_good⟩`, `S_χ |ψ_bad⟩ = |ψ_bad⟩`, and
`S_0 = I - 2 |0⟩⟨0|`, then for every `k : ℕ`,
`Q^k |ψ⟩ = sin((2k + 1) θ_a) |ψ_good⟩ + cos((2k + 1) θ_a) |ψ_bad⟩`. -/
theorem amplitudeAmplification_iterate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) {A S0 SChi : Matrix ι ι ℂ} (hAu : A ∈ Matrix.unitaryGroup ι ℂ)
    (hS0 : S0 = 1 - (2 : ℂ) • Matrix.single i0 i0 (1 : ℂ))
    (ψGood ψBad : ι → ℂ) (θa : ℝ)
    (hGG : star ψGood ⬝ᵥ ψGood = 1) (hBB : star ψBad ⬝ᵥ ψBad = 1)
    (hGB : star ψGood ⬝ᵥ ψBad = 0) (hBG : star ψBad ⬝ᵥ ψGood = 0)
    (hA0 : A *ᵥ Pi.single i0 (1 : ℂ) =
      (Real.sin θa : ℂ) • ψGood + (Real.cos θa : ℂ) • ψBad)
    (hSChi_good : SChi *ᵥ ψGood = -ψGood)
    (hSChi_bad : SChi *ᵥ ψBad = ψBad) :
    ∀ k : ℕ,
      (amplitudeAmplificationOp A S0 SChi ^ k) *ᵥ
          ((Real.sin θa : ℂ) • ψGood + (Real.cos θa : ℂ) • ψBad) =
        (Real.sin ((2 * (k : ℝ) + 1) * θa) : ℂ) • ψGood +
          (Real.cos ((2 * (k : ℝ) + 1) * θa) : ℂ) • ψBad := by
  set ψ : ι → ℂ := (Real.sin θa : ℂ) • ψGood + (Real.cos θa : ℂ) • ψBad
  have hQ_action : ∀ v : ι → ℂ,
      amplitudeAmplificationOp A S0 SChi *ᵥ v =
        (2 * (star ψ ⬝ᵥ (SChi *ᵥ v))) • ψ - SChi *ᵥ v := by
    intro v
    have hAA : A * Aᴴ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff.mp hAu
      rwa [Matrix.star_eq_conjTranspose] at hu
    have hproj : ∀ w : ι → ℂ,
        (A * Matrix.single i0 i0 (1 : ℂ) * Aᴴ) *ᵥ w = (star ψ ⬝ᵥ w) • ψ := by
      intro w
      ext r
      rw [Matrix.mulVec, dotProduct]
      have hψ : ∀ j, ψ j = A j i0 := fun j ↦ by
        have h := congrFun hA0 j
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h.symm
      have hentry : ∀ c : ι,
          (A * Matrix.single i0 i0 (1 : ℂ) * Aᴴ) r c = ψ r * star (ψ c) := by
        intro c
        rw [Matrix.mul_apply, Finset.sum_eq_single i0]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i0]
          · simp [Matrix.conjTranspose_apply, hψ]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          rw [Matrix.mul_apply]
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ ↦ ?_) _
          simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hentry, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul, Pi.star_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    have hQeq : amplitudeAmplificationOp A S0 SChi =
        ((2 : ℂ) • (A * Matrix.single i0 i0 (1 : ℂ) * Aᴴ) - 1) * SChi := by
      unfold amplitudeAmplificationOp
      rw [hS0, mul_sub, sub_mul, Matrix.mul_one, hAA, Matrix.mul_smul, Matrix.smul_mul,
        ← neg_mul, neg_sub]
    rw [hQeq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hproj, smul_smul]
  have hQ_good : amplitudeAmplificationOp A S0 SChi *ᵥ ψGood =
      (Real.cos (2 * θa) : ℂ) • ψGood - (Real.sin (2 * θa) : ℂ) • ψBad := by
    rw [hQ_action, hSChi_good]
    have hdot : star ψ ⬝ᵥ (-ψGood) = -(Real.sin θa : ℂ) := by
      simp only [ψ, star_add, star_smul, dotProduct_neg, add_dotProduct, smul_dotProduct,
        hGG, hBG, smul_eq_mul, mul_one, mul_zero, add_zero, Complex.star_def, Complex.conj_ofReal]
    rw [hdot, sub_neg_eq_add]
    ext r
    simp only [ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hcos2r : Real.cos (2 * θa) = 1 - 2 * Real.sin θa * Real.sin θa := by
      linarith [Real.cos_two_mul' θa, Real.cos_sq_add_sin_sq θa]
    have hcos2 : (Real.cos (2 * θa) : ℂ) = 1 - 2 * (Real.sin θa : ℂ) * (Real.sin θa : ℂ) := by
      exact_mod_cast hcos2r
    have hsin2 : (Real.sin (2 * θa) : ℂ) = 2 * (Real.sin θa : ℂ) * (Real.cos θa : ℂ) := by
      exact_mod_cast Real.sin_two_mul θa
    rw [hcos2, hsin2]
    ring
  have hQ_bad : amplitudeAmplificationOp A S0 SChi *ᵥ ψBad =
      (Real.sin (2 * θa) : ℂ) • ψGood + (Real.cos (2 * θa) : ℂ) • ψBad := by
    rw [hQ_action, hSChi_bad]
    have hdot : star ψ ⬝ᵥ ψBad = (Real.cos θa : ℂ) := by
      simp only [ψ, star_add, star_smul, add_dotProduct, smul_dotProduct,
        hGB, hBB, smul_eq_mul, mul_one, mul_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
    rw [hdot]
    ext r
    simp only [ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hcos2r : Real.cos (2 * θa) = 2 * Real.cos θa * Real.cos θa - 1 := by
      linarith [Real.cos_two_mul θa]
    have hcos2 : (Real.cos (2 * θa) : ℂ) = 2 * (Real.cos θa : ℂ) * (Real.cos θa : ℂ) - 1 := by
      exact_mod_cast hcos2r
    have hsin2 : (Real.sin (2 * θa) : ℂ) = 2 * (Real.sin θa : ℂ) * (Real.cos θa : ℂ) := by
      exact_mod_cast Real.sin_two_mul θa
    rw [hcos2, hsin2]
    ring
  intro k
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, mul_zero, zero_add, one_mul]; rfl
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hQ_good, hQ_bad]
    ext r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hang : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θa = (2 * (k : ℝ) + 1) * θa + 2 * θa := by
      push_cast; ring
    rw [hang, Real.sin_add, Real.cos_add]
    push_cast
    ring

/-- Non-degenerate concrete witness for Sections 4.2 and 4.3 (`m = 2`, `M = 3`, `a = 2`, `θ = 1/2`,
`2 × 2` Hermitian `H = Z`, negative-semidefinite `K = -I`): verifies `Prep_D` gate counts,
exact block-encodings `U_D`, `U_R`, `U_{θF}` (`7` ancilla qubits, `α_{θF} = 7/4`), exact total
block-encoding `U_tot` of `I ⊗ Z + i (1/2) F_h ⊗ (-I)`, and reflection `S_χ` on `midIndices 3 =
{1, 2}`. -/
theorem exists_quantumCircuits_witness :
    Fintype.card (ThetaFhAncilla 2) = 2 ^ 7 ∧
    ryCount (prepDCircuit 2 2) = 3 ∧
    cnotCount (prepDCircuit 2 2) = 2 ∧
    IsBlockEncoding (0 : Fin (2 ^ 2)) (uD 2 2) (opD 2 (1 / 2)) (7 / 2) 0 ∧
    IsBlockEncoding false (uShiftQFT 2) (rightShiftR 2) 1 0 ∧
    IsBlockEncoding (thetaFhAnc0 2) (uThetaFh 2 2) (((1 / 2 : ℝ) : ℂ) • opFhPow 2) (7 / 4) 0 ∧
    IsBlockEncoding (false, ((), (thetaFhAnc0 2, ())))
      (uTot 1 (7 / 4)
        (Matrix.reindex (Equiv.punitProd Bool).symm (Equiv.punitProd Bool).symm
          Cslib.Quantum.pauliZ)
        (uThetaFh 2 2)
        (Matrix.reindex (Equiv.punitProd Bool).symm (Equiv.punitProd Bool).symm (-1)))
      (dilatedHamiltonian (((1 / 2 : ℝ) : ℂ) • opFhPow 2) Cslib.Quantum.pauliZ (-1))
      (11 / 4) 0 ∧
    reflectionSChi 2 (by omega) 0 0 = 1 ∧
    reflectionSChi 2 (by omega) 1 1 = -1 ∧
    reflectionSChi 2 (by omega) 2 2 = -1 ∧
    reflectionSChi 2 (by omega) 3 3 = 1 := by
  have hm : (1 : ℕ) ≤ 2 := by omega
  have ha : 2 + 1 ≤ 2 ^ 2 := by norm_num
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαD : alphaD 2 (1 / 2) = 7 / 2 := by rw [alphaD_eq]; norm_num
  have hαF : alphaThetaFh 2 (1 / 2) = 7 / 4 := by rw [alphaThetaFh_eq_half_mul]; norm_num
  have hZ_u : Cslib.Quantum.pauliZ ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Cslib.Quantum.pauliZ_apply]
  have hH_be : IsBlockEncoding ()
      (Matrix.reindex (Equiv.punitProd Bool).symm (Equiv.punitProd Bool).symm Cslib.Quantum.pauliZ)
      Cslib.Quantum.pauliZ 1 0 := by
    rw [isBlockEncoding_zero_iff]
    exact ⟨reindex_mem_unitaryGroup _ hZ_u, zero_lt_one, by
      ext i j; simp [ancillaBlock_apply, Matrix.reindex_apply]⟩
  have hK_be : IsBlockEncoding ()
      (Matrix.reindex (Equiv.punitProd Bool).symm (Equiv.punitProd Bool).symm
        (-1 : Matrix Bool Bool ℂ))
      (-1 : Matrix Bool Bool ℂ) 1 0 := by
    rw [isBlockEncoding_zero_iff]
    refine ⟨reindex_mem_unitaryGroup _ (by
      rw [Matrix.mem_unitaryGroup_iff]; simp), zero_lt_one, by
      ext i j; simp [ancillaBlock_apply, Matrix.reindex_apply]⟩
  have htot := uTot_concrete_thetaFh hm ha hθ hH_be hK_be
  dsimp only at htot
  rw [hαF, mul_one, show (1 : ℝ) + 7 / 4 = 11 / 4 by norm_num, mul_zero, mul_zero, add_zero] at htot
  have hS : ∀ x : Fin (2 ^ 2), reflectionSChi 2 (by omega) x x =
      if x.val.testBit 1 ≠ x.val.testBit 0 then (-1 : ℂ) else 1 := fun x ↦ by
    rw [reflectionSChi_apply_iff_midIndices (by omega)]
    simp only [↓reduceIte, mem_midIndices_iff_two_msbs (m := 2) (by omega)]
  refine ⟨card_thetaFhAncilla 2,
    by norm_num [prepDCircuit_ryCount],
    by norm_num [prepDCircuit_cnotCount 2 hm],
    by rw [← hαD]; exact uD_isBlockEncoding hm ha hθ,
    uShiftQFT_isBlockEncoding 2,
    by rw [← hαF]; exact uThetaFh_isBlockEncoding hm ha hθ,
    htot,
    by rw [hS]; exact ite_eq_right (fun h ↦ absurd h (by decide)),
    by
      rw [hS]
      exact ite_eq_left (show (1 : Fin 4).val.testBit 1 ≠ (1 : Fin 4).val.testBit 0 by decide),
    by
      rw [hS]
      exact ite_eq_left (show (2 : Fin 4).val.testBit 1 ≠ (2 : Fin 4).val.testBit 0 by decide),
    by rw [hS]; exact ite_eq_right (fun h ↦ absurd h (by decide))⟩

end EvaluationAndAA

end Papers.arxiv_2509_16777
