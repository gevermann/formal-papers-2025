module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_18696.BlockEncoding
public import Papers.arxiv_2503_18696.QSVTCore
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_18696.AmpPoly
import Papers.arxiv_2503_18696.QSP
import Papers.arxiv_2503_18696.QSVT

/-!
# Uniform Singular Value Amplification — Lemma 12 (`arXiv:2503.18696`)

Self-contained, unconditional formalization under standard Lean axioms of **Lemma 12**
(`lemma: amp_amp`, `main.tex:324-340`, Gilyén–Su–Low–Wiebe 2019 Theorem 30), combining the
elementary odd amplification polynomial from `AmpPoly`, reflection-convention QSP from `QSP`,
and alternating phase modulation sequences from `QSVTCore`.

## Main definitions

* `Papers.«arxiv-2503.18696».svThresholdProj`: singular-value threshold projector
  `Π_{≤τ} = ∑_{i : σ_i ≤ τ} |v_i⟩⟨v_i|` (`main.tex:338`).

## Main results

* `lemma_amp_amp`: Lemma 12 (`lemma: amp_amp`, `main.tex:324-340`, GSLW19 Theorem 30).
* `exists_blockEncoding_amplify`: block-encoding amplification removing a subnormalization
  factor `γ > 1` up to additive operator-norm accuracy `ε` with a single additional ancilla
  qubit.
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Polynomial Complex Finset
open scoped Real ComplexOrder Kronecker

/-! ### Singular Value Threshold Projectors & Lemma 12 (`lemma: amp_amp`, `main.tex:324-340`) -/

/-- Singular-value threshold projector `Π_{≤τ} = ∑_{i : σ_i ≤ τ} |v_i⟩⟨v_i|`
(GSLW19 Definition 24, `main.tex:338`). -/
noncomputable def svThresholdProj {ι κ : Type*} [Fintype κ]
    (σ : κ → ℝ) (v : κ → EuclideanSpace ℂ ι) (τ : ℝ) : Matrix ι ι ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ σ i ≤ τ),
    Matrix.vecMulVec (v i).ofLp (star (v i).ofLp)

private theorem star_dotProduct_of_orthonormal {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {v : κ → EuclideanSpace ℂ ι} (hv : Orthonormal ℂ v) (i j : κ) :
    star (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0 := by
  have h1 : @inner ℂ (EuclideanSpace ℂ ι) _ (v i) (v j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp hv i j
  rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private theorem mulVec_vecMulVec {ι : Type*} [Fintype ι] (u w x : ι → ℂ) :
    Matrix.vecMulVec u w *ᵥ x = (w ⬝ᵥ x) • u := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Lemma 12** (`lemma: amp_amp`, `main.tex:324-340`, Gilyén–Su–Low–Wiebe 2019 Theorem 30 —
Uniform Singular Value Amplification):
Given a unitary `U` on `ι`, orthogonal projectors `P, Pt`, parameters `γ > 1`, `δ, ε ∈ (0, 1/2)`,
and a singular value decomposition `Pt * U * P = ∑ i, σ_i |w_i⟩⟨v_i|` (`σ_i ≥ 0`, orthonormal
`v, w` in the ranges of `P, Pt`), there exist odd `m ≤ 203 * (γ / δ) * Real.log (γ / ε)` and
phases `Φ : List ℝ` of length `m` such that the single-ancilla alternating phase modulation
sequence `U_Φ = qsvtAlternating P Pt U Φ` satisfies
`(⟨+| ⊗ Pt_{≤(1-δ)/γ}) U_Φ (|+⟩ ⊗ P_{≤(1-δ)/γ}) = ∑_{i : σ_i ≤ (1-δ)/γ} σ̃_i |w_i⟩⟨v_i|`
with `|σ̃_i - γ σ_i| ≤ ε γ σ_i` for every `σ_i ≤ (1 - δ) / γ` (equivalently
`|σ̃_i / (γ σ_i) - 1| ≤ ε` whenever `σ_i > 0`). -/
theorem lemma_amp_amp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hPt : IsOrthogonalProjector Pt) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {γ δ ε : ℝ} (hγ : 1 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (σ : κ → ℝ) (hσ_nn : ∀ i, 0 ≤ σ i)
    (v w : κ → EuclideanSpace ℂ ι)
    (hv_orth : Orthonormal ℂ v) (hw_orth : Orthonormal ℂ w)
    (hvP : ∀ i, P *ᵥ (v i).ofLp = (v i).ofLp)
    (hwPt : ∀ i, Pt *ᵥ (w i).ofLp = (w i).ofLp)
    (hSVD : Pt * U * P =
      ∑ i : κ, (σ i : ℂ) • Matrix.vecMulVec (w i).ofLp (star (v i).ofLp)) :
    ∃ (m : ℕ) (Φ : List ℝ) (σtilde : κ → ℝ),
      m % 2 = 1 ∧
      Φ.length = m ∧
      (m : ℝ) ≤ 203 * (γ / δ) * Real.log (γ / ε) ∧
      svThresholdProj σ w ((1 - δ) / γ) *
        blockTopLeft false
          ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) *
            qsvtAlternating P Pt U Φ *
            (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))) *
        svThresholdProj σ v ((1 - δ) / γ) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ σ i ≤ (1 - δ) / γ),
          (σtilde i : ℂ) • Matrix.vecMulVec (w i).ofLp (star (v i).ofLp) ∧
      (∀ i, σ i ≤ (1 - δ) / γ → |σtilde i - γ * σ i| ≤ ε * (γ * σ i)) ∧
      (∀ i, 0 < σ i → σ i ≤ (1 - δ) / γ → |σtilde i / (γ * σ i) - 1| ≤ ε) := by
  classical
  obtain ⟨m, Ppoly, hm_odd, hm_le, hPpar, hPbound, hPacc⟩ :=
    exists_odd_amp_polynomial hγ hδ0 hδ1 hε0 hε1
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Φ, hΦlen, hΦ⟩ := exists_qspReflectAlt_real hm1 Ppoly hPpar hPbound
  refine ⟨m, Φ, fun i ↦ Ppoly.eval (σ i), hm_odd, hΦlen, hm_le, ?_, ?_, ?_⟩
  · -- Prove SVD action on threshold subspace
    let M : Matrix ι ι ℂ := blockTopLeft false
      ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) *
        qsvtAlternating P Pt U Φ *
        (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)))
    have hUv : ∀ i : κ, Pt *ᵥ (U *ᵥ (v i).ofLp) = (σ i : ℂ) • (w i).ofLp := by
      intro i
      have h1 : Pt *ᵥ (U *ᵥ (v i).ofLp) = (Pt * U * P) *ᵥ (v i).ofLp := by
        symm; rw [← Matrix.mulVec_mulVec, hvP i, ← Matrix.mulVec_mulVec]
      rw [h1, hSVD, Matrix.sum_mulVec]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.smul_mulVec, mulVec_vecMulVec, star_dotProduct_of_orthonormal hv_orth i i]
        simp
      · intro j _ hji
        rw [Matrix.smul_mulVec, mulVec_vecMulVec, star_dotProduct_of_orthonormal hv_orth j i]
        simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hUhw : ∀ i : κ, P *ᵥ (Uᴴ *ᵥ (w i).ofLp) = (σ i : ℂ) • (v i).ofLp := by
      intro i
      have hSVDh : P * Uᴴ * Pt =
          ∑ j : κ, (σ j : ℂ) • Matrix.vecMulVec (v j).ofLp (star (w j).ofLp) := by
        have h := congr_arg Matrix.conjTranspose hSVD
        simp only [conjTranspose_mul, hP.1.eq, hPt.1.eq, conjTranspose_sum, conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal] at h
        rw [Matrix.mul_assoc, h]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        ext a b
        simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have h1 : P *ᵥ (Uᴴ *ᵥ (w i).ofLp) = (P * Uᴴ * Pt) *ᵥ (w i).ofLp := by
        symm; rw [← Matrix.mulVec_mulVec, hwPt i, ← Matrix.mulVec_mulVec]
      rw [h1, hSVDh, Matrix.sum_mulVec]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.smul_mulVec, mulVec_vecMulVec, star_dotProduct_of_orthonormal hw_orth i i]
        simp
      · intro j _ hji
        rw [Matrix.smul_mulVec, mulVec_vecMulVec, star_dotProduct_of_orthonormal hw_orth j i]
        simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hσ_le1 : ∀ i : κ, σ i ≤ 1 := by
      intro i
      have h1 : (σ i : ℂ) • (w i).ofLp = Pt *ᵥ (U *ᵥ (v i).ofLp) := (hUv i).symm
      have hnorm_lhs : ‖WithLp.toLp 2 ((σ i : ℂ) • (w i).ofLp)‖ = σ i := by
        change ‖(σ i : ℂ) • w i‖ = σ i
        rw [norm_smul, hv_orth.1 |> fun _ ↦ hw_orth.1 i, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hσ_nn i)]
      have hPt_le1 : matOpNorm Pt ≤ 1 := by
        refine matOpNorm_le_of_mulVec zero_le_one fun x ↦ ?_
        have hdot : star (Pt *ᵥ x.ofLp) ⬝ᵥ (Pt *ᵥ x.ofLp) +
            star ((1 - Pt) *ᵥ x.ofLp) ⬝ᵥ ((1 - Pt) *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
          rw [Matrix.star_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
            ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            hPt.1.eq, hPt.2, hPt.compl_isHermitian.eq, hPt.compl_sq,
            ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
        have hre := congr_arg Complex.re hdot
        have hnorm_eq : ∀ u : ι → ℂ, (star u ⬝ᵥ u).re =
            ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ ^ 2 := fun u ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [Complex.add_re, hnorm_eq, hnorm_eq, hnorm_eq] at hre
        have hsq : ‖(WithLp.toLp 2 (Pt *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          nlinarith [sq_nonneg ‖(WithLp.toLp 2 ((1 - Pt) *ᵥ x.ofLp) : EuclideanSpace ℂ ι)‖]
        rw [one_mul]
        nlinarith [norm_nonneg (WithLp.toLp 2 (Pt *ᵥ x.ofLp) : EuclideanSpace ℂ ι), norm_nonneg x]
      have hle : ‖WithLp.toLp 2 (Pt *ᵥ (U *ᵥ (v i).ofLp))‖ ≤ 1 := by
        calc
          ‖WithLp.toLp 2 (Pt *ᵥ (U *ᵥ (v i).ofLp))‖
              ≤ matOpNorm Pt * ‖WithLp.toLp 2 (U *ᵥ (v i).ofLp)‖ :=
                matOpNorm_mulVec_le Pt (WithLp.toLp 2 (U *ᵥ (v i).ofLp))
          _ ≤ 1 * (matOpNorm U * ‖v i‖) :=
                mul_le_mul hPt_le1 (matOpNorm_mulVec_le U (v i)) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (1 * 1) := by
                rw [hv_orth.1 i]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (matOpNorm_unitary_le_one ⟨U, hU⟩) zero_le_one)
                  zero_le_one
          _ = 1 := by norm_num
      rw [← hnorm_lhs, h1]
      exact hle
    have hPt_mul : svThresholdProj σ w ((1 - δ) / γ) * Pt = svThresholdProj σ w ((1 - δ) / γ) := by
      simp only [svThresholdProj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext a b
      have hwj : (star (w j).ofLp ᵥ* Pt) b = star (w j).ofLp b := by
        have h := congr_fun (congr_arg star (hwPt j)) b
        rwa [Matrix.star_mulVec, hPt.1.eq] at h
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
      exact congr_arg ((w j).ofLp a * ·) hwj
    have hact_on : ∀ i ∈ Finset.univ.filter (fun i ↦ σ i ≤ (1 - δ) / γ),
        svThresholdProj σ w ((1 - δ) / γ) *ᵥ (M *ᵥ (v i).ofLp) =
          ((Ppoly.eval (σ i) : ℝ) : ℂ) • (w i).ofLp := by
      intro i hi
      have hσIcc : σ i ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ_nn i], hσ_le1 i⟩
      have h1 := qsvtAlternating_plus_action_odd hP hPt hU hσIcc
        (by simpa using star_dotProduct_of_orthonormal hv_orth i i)
        (by simpa using star_dotProduct_of_orthonormal hw_orth i i)
        (hvP i) (hwPt i) (hUv i) (hUhw i) (by rw [hΦlen]; exact hm_odd)
      rw [hΦ (σ i) hσIcc] at h1
      calc
        svThresholdProj σ w ((1 - δ) / γ) *ᵥ (M *ᵥ (v i).ofLp)
            = (svThresholdProj σ w ((1 - δ) / γ) * Pt) *ᵥ (M *ᵥ (v i).ofLp) := by rw [hPt_mul]
        _ = svThresholdProj σ w ((1 - δ) / γ) *ᵥ (Pt *ᵥ (M *ᵥ (v i).ofLp)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = ((Ppoly.eval (σ i) : ℝ) : ℂ) • (svThresholdProj σ w ((1 - δ) / γ) *ᵥ (w i).ofLp) := by
              rw [h1, Matrix.mulVec_smul]
        _ = ((Ppoly.eval (σ i) : ℝ) : ℂ) • (w i).ofLp := by
              congr 1
              simp only [svThresholdProj, Matrix.sum_mulVec]
              rw [Finset.sum_eq_single i]
              · rw [mulVec_vecMulVec, star_dotProduct_of_orthonormal hw_orth i i]
                simp
              · intro j _ hji
                rw [mulVec_vecMulVec, star_dotProduct_of_orthonormal hw_orth j i]
                simp [hji]
              · intro h; exact absurd hi h
    -- Multiply `svThresholdProj σ w * M` onto `svThresholdProj σ v = ∑ |v_i⟩⟨v_i|`
    change svThresholdProj σ w ((1 - δ) / γ) * M * svThresholdProj σ v ((1 - δ) / γ) = _
    have hmul_rhs :
        svThresholdProj σ w ((1 - δ) / γ) * M * svThresholdProj σ v ((1 - δ) / γ) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ σ i ≤ (1 - δ) / γ),
            (svThresholdProj σ w ((1 - δ) / γ) * M) *
              Matrix.vecMulVec (v i).ofLp (star (v i).ofLp) := by
      simp only [svThresholdProj, Matrix.mul_sum]
    rw [hmul_rhs]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    ext a b
    have hmul : ((svThresholdProj σ w ((1 - δ) / γ) * M) *
        Matrix.vecMulVec (v i).ofLp (star (v i).ofLp)) a b =
        (svThresholdProj σ w ((1 - δ) / γ) *ᵥ (M *ᵥ (v i).ofLp)) a * star (v i).ofLp b := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        ← mul_assoc, ← Finset.sum_mul]
    rw [hmul, hact_on i hi]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · intro i hi
    exact hPacc (σ i) ⟨hσ_nn i, hi⟩
  · intro i hσpos hi
    have hγσ : 0 < γ * σ i := mul_pos (by linarith) hσpos
    have h := hPacc (σ i) ⟨hσ_nn i, hi⟩
    have heq : Ppoly.eval (σ i) / (γ * σ i) - 1 = (Ppoly.eval (σ i) - γ * σ i) / (γ * σ i) := by
      field_simp [hγσ.ne']
    rw [heq, abs_div, abs_of_pos hγσ, div_le_iff₀ hγσ]
    exact h

/-! ### Block-Encoding Amplification Corollary (used in Section 2 & Lemma 5) -/

/-- **Block-encoding amplification**: given an exact block encoding `U` of `(γ⁻¹ : ℂ) • A`
(`γ > 1`, `matOpNorm A ≤ 1 - δ`, `δ, ε ∈ (0, 1/2)`), there exists a `(1, a + 1, ε)`-block encoding
`Uamp` of `A` using a single extra ancilla qubit (`Bool × ι_a`) and an alternating QSVT circuit of
length `m ≤ 203 * (γ / δ) * Real.log (γ / ε)`. -/
theorem exists_blockEncoding_amplify {ι_a ι_s : Type*} [Fintype ι_a] [Fintype ι_s]
    [DecidableEq ι_a] [DecidableEq ι_s] (a₀ : ι_a)
    {A : Matrix ι_s ι_s ℂ} {γ δ ε : ℝ} (hγ : 1 < γ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hAnorm : matOpNorm A ≤ 1 - δ)
    (U : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
    (hU : IsExactBlockEncoding a₀ U (((γ⁻¹ : ℝ) : ℂ) • A)) :
    ∃ (m : ℕ) (Uamp : Matrix.unitaryGroup ((Bool × ι_a) × ι_s) ℂ),
      m % 2 = 1 ∧
      (m : ℝ) ≤ 203 * (γ / δ) * Real.log (γ / ε) ∧
      IsBlockEncoding 1 ε (false, a₀) Uamp A := by
  have hγpos : 0 < γ := by linarith
  obtain ⟨m, Ppoly, hm_odd, hm_le, hPpar, hPbound, hPacc⟩ :=
    exists_odd_amp_polynomial hγ hδ0 hδ1 hε0 hε1
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Φ, hΦlen, hΦ⟩ := exists_qspReflectAlt_real hm1 Ppoly hPpar hPbound
  let Proj := ancillaProjector (ι_s := ι_s) a₀
  have hProj := ancillaProjector_isOrthogonalProjector (ι_s := ι_s) a₀
  let Hgate : Matrix.unitaryGroup (Bool × (ι_a × ι_s)) ℂ :=
    unitaryKronecker
      ⟨Cslib.Quantum.Gate.hadamardMatrix, Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup⟩
      (1 : Matrix.unitaryGroup (ι_a × ι_s) ℂ)
  let Ualt : Matrix.unitaryGroup (Bool × (ι_a × ι_s)) ℂ :=
    ⟨qsvtAlternating Proj Proj (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ,
      qsvtAlternating_mem_unitaryGroup hProj hProj U.2 Φ⟩
  let Uamp : Matrix.unitaryGroup ((Bool × ι_a) × ι_s) ℂ :=
    unitaryReindex (Equiv.prodAssoc Bool ι_a ι_s) (Hgate * Ualt * Hgate)
  refine ⟨m, Uamp, hm_odd, hm_le, ?_⟩
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, hε0.le, ?_⟩
  simp only [Complex.ofReal_one, one_smul]
  -- SVD of `B := (γ⁻¹ : ℂ) • A` via the orthonormal eigenbasis `b` of `Bᴴ * B`
  let B : Matrix ι_s ι_s ℂ := ((γ⁻¹ : ℝ) : ℂ) • A
  have hUtop : blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) = B := by
    ext i j
    simp [B, blockTopLeft_apply, hU.entry_eq i j]
  have hBnorm : matOpNorm B ≤ (1 - δ) / γ := by
    rw [matOpNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hγpos).le,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hAnorm hγpos.le
  have hH_psd : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  set b := hH_psd.isHermitian.eigenvectorBasis
  let M : Matrix ι_s ι_s ℂ := blockTopLeft (false, a₀) (Uamp : Matrix _ _ ℂ)
  have hM_eq : M = blockTopLeft a₀ (blockTopLeft false
      ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ)) *
        qsvtAlternating Proj Proj (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) Φ *
        (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ)))) := by
    have hHgate : (Hgate : Matrix (Bool × (ι_a × ι_s)) (Bool × (ι_a × ι_s)) ℂ) =
        Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) := by
      ext p q
      simp [Hgate, unitaryKronecker_apply]
    ext i j
    simp [M, Uamp, Ualt, hHgate, blockTopLeft_apply, unitaryReindex_apply,
      Equiv.prodAssoc_apply]
  let lift (u : ι_s → ℂ) : ι_a × ι_s → ℂ := fun p ↦ if p.1 = a₀ then u p.2 else 0
  have hlift_proj : ∀ u : ι_s → ℂ, Proj *ᵥ lift u = lift u := by
    intro u; ext ⟨c, i⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Proj, ancillaProjector_apply, lift]
    by_cases hc : c = a₀
    · rw [hc]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · simp [hc]
  have hlift_top : ∀ (X : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) (u : ι_s → ℂ),
      Proj *ᵥ (X *ᵥ lift u) = lift (blockTopLeft a₀ X *ᵥ u) := by
    intro X u; ext ⟨c, i⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Proj, ancillaProjector_apply,
      lift, blockTopLeft_apply]
    by_cases hc : c = a₀
    · rw [hc]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · simp only [and_self, ↓reduceIte, one_mul]
          rw [Finset.sum_eq_single a₀]
          · simp
          · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
          · intro h; exact absurd (Finset.mem_univ a₀) h
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro c' _ hc'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc']
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · simp [hc]
  have hlift_dot : ∀ u : ι_s → ℂ, star (lift u) ⬝ᵥ lift u = star u ⬝ᵥ u := by
    intro u
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, lift]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [hc]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hinj : ∀ x y : ι_s → ℂ, lift x = lift y → x = y := fun x y hxy ↦ by
    ext i; simpa [lift] using congr_fun hxy (a₀, i)
  -- Action of `(A - M)` on each eigenbasis vector `b k`
  let σ : ι_s → ℝ := fun k ↦ Real.sqrt (hH_psd.isHermitian.eigenvalues k)
  let δcoeff : ι_s → ℝ := fun k ↦
    if σ k = 0 then 0 else (γ * σ k - Ppoly.eval (σ k)) / σ k
  have hact_diff : ∀ k : ι_s, (A - M) *ᵥ (b k).ofLp = (δcoeff k : ℂ) • (B *ᵥ (b k).ofLp) := by
    intro k
    let v : ι_s → ℂ := (b k).ofLp
    let μ : ℝ := hH_psd.isHermitian.eigenvalues k
    have hμ_nn : 0 ≤ μ := hH_psd.eigenvalues_nonneg k
    have hHv : (Bᴴ * B) *ᵥ v = (μ : ℂ) • v := hH_psd.isHermitian.mulVec_eigenvectorBasis k
    have hv_dot : star v ⬝ᵥ v = 1 := by
      simpa using star_dotProduct_of_orthonormal b.orthonormal k k
    have hBv_dot : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = (μ : ℂ) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hHv,
        dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hσ_le : σ k ≤ (1 - δ) / γ := by
      have hle := matOpNorm_mulVec_le B (b k)
      rw [b.orthonormal.1 k, mul_one] at hle
      have hnorm : ‖(WithLp.toLp 2 (B *ᵥ v) : EuclideanSpace ℂ ι_s)‖ ^ 2 = μ := by
        have hsum : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) =
            ((‖(WithLp.toLp 2 (B *ᵥ v) : EuclideanSpace ℂ ι_s)‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [hBv_dot] at hsum
        exact_mod_cast hsum.symm
      have h1 : σ k = ‖(WithLp.toLp 2 (B *ᵥ v) : EuclideanSpace ℂ ι_s)‖ := by
        dsimp only [σ, μ] at hnorm ⊢
        rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
      rw [h1]
      exact hle.trans hBnorm
    have hAv : A *ᵥ v = (γ : ℂ) • (B *ᵥ v) := by
      simp only [B, Matrix.smul_mulVec, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hγpos.ne', Complex.ofReal_one, one_smul]
    by_cases hσ0 : σ k = 0
    · have hμ0 : μ = 0 := by
        have : (σ k) ^ 2 = 0 := by rw [hσ0]; ring
        rwa [Real.sq_sqrt hμ_nn] at this
      have hBv0 : B *ᵥ v = 0 := by
        ext i
        have hsum0 : ∑ j : ι_s, ‖(B *ᵥ v) j‖ ^ 2 = 0 := by
          have hre := congr_arg Complex.re hBv_dot
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, hμ0] at hre
          exact hre
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)))
      have hUv0 : Proj *ᵥ ((U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) *ᵥ lift v) = 0 := by
        rw [hlift_top, hUtop, hBv0]; ext ⟨c, i⟩; simp [lift]
      have h1 := (qsvtBaseSeq_zero_action U.2 (hlift_proj v) hUv0 Φ).2 (by rw [hΦlen]; exact hm_odd)
      have h2 := (qsvtBaseSeq_zero_action U.2 (hlift_proj v) hUv0 (Φ.map (-·))).2
        (by rw [List.length_map, hΦlen]; exact hm_odd)
      have hMv0 : M *ᵥ v = 0 := by
        refine hinj _ _ ?_
        rw [hM_eq, ← hlift_top, blockTopLeft_hadamard_qsvtAlternating hProj hProj Φ,
          Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, h1, h2]
        ext ⟨c, i⟩; simp [lift]
      rw [Matrix.sub_mulVec, hAv, hBv0, smul_zero, hMv0, sub_self, smul_zero]
    · let w : ι_s → ℂ := (((σ k)⁻¹ : ℝ) : ℂ) • (B *ᵥ v)
      have hw_dot : star w ⬝ᵥ w = 1 := by
        simp only [w, star_smul, smul_dotProduct, dotProduct_smul, hBv_dot, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, show (σ k)⁻¹ * ((σ k)⁻¹ * μ) = 1 by
          have hsq : σ k * σ k = μ := Real.mul_self_sqrt hμ_nn
          field_simp [hσ0]; linarith]
        simp
      have hBv_eq : B *ᵥ v = (σ k : ℂ) • w := by
        simp only [w, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ0, Complex.ofReal_one,
          one_smul]
      have hBhw_eq : Bᴴ *ᵥ w = (σ k : ℂ) • v := by
        simp only [w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hHv, smul_smul]
        congr 1; rw [← Complex.ofReal_mul]; congr 1
        have hsq : σ k * σ k = μ := Real.mul_self_sqrt hμ_nn
        field_simp [hσ0]; linarith
      have hUv_eq : Proj *ᵥ ((U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ) *ᵥ lift v) =
          (σ k : ℂ) • lift w := by
        rw [hlift_top, hUtop, hBv_eq]; ext ⟨c, i⟩; by_cases hc : c = a₀ <;> simp [lift, hc]
      have hUhw_eq : Proj *ᵥ ((U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ)ᴴ *ᵥ lift w) =
          (σ k : ℂ) • lift v := by
        have htop_h : blockTopLeft a₀ (U : Matrix (ι_a × ι_s) (ι_a × ι_s) ℂ)ᴴ = Bᴴ := by
          ext i j
          rw [blockTopLeft_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
            hU.entry_eq j i]
        rw [hlift_top, htop_h, hBhw_eq]; ext ⟨c, i⟩; by_cases hc : c = a₀ <;> simp [lift, hc]
      have hσIcc : σ k ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by linarith [Real.sqrt_nonneg μ], hσ_le.trans ((div_le_one hγpos).mpr (by linarith))⟩
      have hplus := qsvtAlternating_plus_action_odd hProj hProj U.2 hσIcc
        (by rw [hlift_dot, hv_dot]) (by rw [hlift_dot, hw_dot])
        (hlift_proj v) (hlift_proj w) hUv_eq hUhw_eq (by rw [hΦlen]; exact hm_odd)
      rw [hΦ (σ k) hσIcc] at hplus
      have hMv : M *ᵥ v = ((Ppoly.eval (σ k) : ℝ) : ℂ) • w := by
        refine hinj _ _ ?_
        rw [hM_eq, ← hlift_top, hplus]
        ext ⟨c, i⟩; by_cases hc : c = a₀ <;> simp [lift, hc]
      rw [Matrix.sub_mulVec, hAv, hMv, hBv_eq, smul_smul, ← sub_smul, smul_smul]
      congr 1
      simp only [δcoeff, hσ0, ↓reduceIte]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, div_eq_mul_inv]
  -- Now bound `‖(A - M) x‖ ≤ ε * ‖x‖` by expanding `x` in the orthonormal basis `b`!
  refine matOpNorm_le_of_mulVec hε0.le fun x ↦ ?_
  have hx_exp : x.ofLp = ∑ k : ι_s, (@inner ℂ _ _ (b k) x) • (b k).ofLp := by
    ext i
    have h := congr_arg (fun u : EuclideanSpace ℂ ι_s ↦ u.ofLp i) (b.sum_repr' x).symm
    simpa using h
  have hdiff_exp : (A - M) *ᵥ x.ofLp =
      ∑ k : ι_s, (@inner ℂ _ _ (b k) x * (δcoeff k : ℂ)) • (B *ᵥ (b k).ofLp) := by
    conv_lhs => rw [hx_exp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, hact_diff k, smul_smul]
  -- Orthogonality of `{B *ᵥ (b k)}` gives `‖(A - M) x‖² = ∑ |⟨b k, x⟩|² * |δcoeff k * σ k|²`
  have hBv_orth : ∀ j k : ι_s,
      star (B *ᵥ (b j).ofLp) ⬝ᵥ (B *ᵥ (b k).ofLp) =
        if j = k then ((σ k ^ 2 : ℝ) : ℂ) else 0 := by
    intro j k
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hH_psd.isHermitian.mulVec_eigenvectorBasis k, dotProduct_smul,
      star_dotProduct_of_orthonormal b.orthonormal j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Complex.real_smul, mul_one, σ,
        Real.sq_sqrt (hH_psd.eigenvalues_nonneg j)]
    · simp [hjk]
  have hnorm_sq : ‖(WithLp.toLp 2 ((A - M) *ᵥ x.ofLp) : EuclideanSpace ℂ ι_s)‖ ^ 2 =
      ∑ k : ι_s, ‖@inner ℂ _ _ (b k) x‖ ^ 2 * (δcoeff k * σ k) ^ 2 := by
    have hdot : star ((A - M) *ᵥ x.ofLp) ⬝ᵥ ((A - M) *ᵥ x.ofLp) =
        ((∑ k : ι_s, ‖@inner ℂ _ _ (b k) x‖ ^ 2 * (δcoeff k * σ k) ^ 2 : ℝ) : ℂ) := by
      rw [hdiff_exp, star_sum, sum_dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_sum]
      rw [Finset.sum_eq_single j]
      · rw [star_smul, smul_dotProduct, dotProduct_smul, hBv_orth j j]
        simp only [↓reduceIte, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
        have h1 : (starRingEnd ℂ) (@inner ℂ _ _ (b j) x) * (@inner ℂ _ _ (b j) x) =
            ((‖@inner ℂ _ _ (b j) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
        push_cast
        calc
          ((starRingEnd ℂ) (@inner ℂ _ _ (b j) x) * (δcoeff j : ℂ)) *
              ((@inner ℂ _ _ (b j) x * (δcoeff j : ℂ)) * (σ j : ℂ) ^ 2)
              = ((starRingEnd ℂ) (@inner ℂ _ _ (b j) x) * (@inner ℂ _ _ (b j) x)) *
                  ((δcoeff j : ℂ) * (σ j : ℂ)) ^ 2 := by ring
          _ = ↑‖@inner ℂ _ _ (b j) x‖ ^ 2 * ((δcoeff j : ℂ) * (σ j : ℂ)) ^ 2 := by
                rw [h1]; push_cast; rfl
      · intro k _ hkj
        simp [star_smul, smul_dotProduct, dotProduct_smul, hBv_orth j k, Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hre := congr_arg Complex.re hdot
    have hlhs : (star ((A - M) *ᵥ x.ofLp) ⬝ᵥ ((A - M) *ᵥ x.ofLp)).re =
        ‖(WithLp.toLp 2 ((A - M) *ᵥ x.ofLp) : EuclideanSpace ℂ ι_s)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hlhs, Complex.ofReal_re] at hre
    exact hre
  have hparseval : ∑ k : ι_s, ‖@inner ℂ _ _ (b k) x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right x
    exact h
  have hcoeff_le : ∀ k : ι_s, (δcoeff k * σ k) ^ 2 ≤ ε ^ 2 := by
    intro k
    have hσ_nn : 0 ≤ σ k := Real.sqrt_nonneg _
    have hσ_le : σ k ≤ (1 - δ) / γ := by
      have hle := matOpNorm_mulVec_le B (b k)
      rw [b.orthonormal.1 k, mul_one] at hle
      have hHv : (Bᴴ * B) *ᵥ (b k).ofLp = (hH_psd.isHermitian.eigenvalues k : ℂ) • (b k).ofLp :=
        hH_psd.isHermitian.mulVec_eigenvectorBasis k
      have hBv_dot : star (B *ᵥ (b k).ofLp) ⬝ᵥ (B *ᵥ (b k).ofLp) =
          (hH_psd.isHermitian.eigenvalues k : ℂ) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hHv,
          dotProduct_smul, star_dotProduct_of_orthonormal b.orthonormal k k]
        simp
      have hnorm : ‖(WithLp.toLp 2 (B *ᵥ (b k).ofLp) : EuclideanSpace ℂ ι_s)‖ ^ 2 =
          hH_psd.isHermitian.eigenvalues k := by
        have hsum : star (B *ᵥ (b k).ofLp) ⬝ᵥ (B *ᵥ (b k).ofLp) =
            ((‖(WithLp.toLp 2 (B *ᵥ (b k).ofLp) : EuclideanSpace ℂ ι_s)‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_sum, Complex.ofReal_pow]
        rw [hBv_dot] at hsum
        exact_mod_cast hsum.symm
      have h1 : σ k = ‖(WithLp.toLp 2 (B *ᵥ (b k).ofLp) : EuclideanSpace ℂ ι_s)‖ := by
        dsimp only [σ]; rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
      rw [h1]
      exact hle.trans hBnorm
    have habs : |δcoeff k * σ k| ≤ ε := by
      dsimp only [δcoeff]
      split_ifs with hσ0
      · simp [hσ0, hε0.le]
      · rw [div_mul_cancel₀ _ hσ0, abs_sub_comm]
        have hacc := hPacc (σ k) ⟨hσ_nn, hσ_le⟩
        have hγσ : γ * σ k ≤ 1 := by
          have := (le_div_iff₀ hγpos).mp hσ_le
          linarith
        nlinarith
    nlinarith [sq_abs (δcoeff k * σ k), abs_nonneg (δcoeff k * σ k)]
  have hsq_le : ‖(WithLp.toLp 2 ((A - M) *ᵥ x.ofLp) : EuclideanSpace ℂ ι_s)‖ ^ 2 ≤
      (ε * ‖x‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, ← hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_comm (ε ^ 2)]
    exact mul_le_mul_of_nonneg_left (hcoeff_le k) (sq_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 ((A - M) *ᵥ x.ofLp) : EuclideanSpace ℂ ι_s),
    mul_nonneg hε0.le (norm_nonneg x)]

end Papers.arxiv_2503_18696
