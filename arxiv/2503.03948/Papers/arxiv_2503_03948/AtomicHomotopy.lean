module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2503_03948.Defs
public import Papers.arxiv_2503_03948.ImagRealSpectral
import PaperLib.Analysis.Matrix.BlockPerturbation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Special Orthogonal Path-Connectedness and Pfaffian Homotopy Invariance

This module formalizes the path-connectedness of $\mathrm{SO}(n)$, the spectral $\pm\lambda$
pairing and homotopy invariance of the Pfaffian sign along continuous paths of invertible
Hermitian skew-symmetric matrices, the complete homotopy classification of invertible
$2n \times 2n$ Hermitian skew-symmetric matrices via $\mathrm{sign}((-i)^n \mathrm{Pf}(M))$
together with its $4m \times 4m$ real-Pfaffian corollary and $2 \times 2$ $\sigma_y$ boundary
case (Remark SI.6) from Lee, Wong, Vaidya, Loring, and Cerjan, *Classification of Fragile
Topology Enabled by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Remark SI.6 (L757–L767): `pathConnectedSpace_specialOrthogonalGroup`,
  `connectedSpace_specialOrthogonalGroup`, `realSignInt_pfaffian_eq_of_continuous_isUnit`,
  `realSignInt_pfaffian_eq_of_isHermitian_isAlternating`,
  `isHermitian_isAlternating_eigenvalues₀_neg`, `ArePathConnectedHermitianAlt`,
  `arePathConnectedHermitianAlt_def`, `arePathConnectedHermitianAlt_refl`,
  `arePathConnectedHermitianAlt_symm`, `arePathConnectedHermitianAlt_trans`,
  `arePathConnectedHermitianAlt_iff`, `arePathConnectedHermitianAlt_fourMul_iff`,
  `remarkSI6_two_by_two_sigmaY`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator

public section

/-! ### Path-connectedness of $\mathrm{SO}(n)$ and Pfaffian homotopy invariance (Remark SI.6) -/

private noncomputable def planeRotationMat {n : ℕ} (i j : Fin n) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    if a = i ∧ b = i then Real.cos θ else if a = i ∧ b = j then -Real.sin θ
    else if a = j ∧ b = i then Real.sin θ else if a = j ∧ b = j then Real.cos θ
    else if a = b then 1 else 0

private lemma planeRotationMat_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ)
    (v : Fin n → ℝ) (a : Fin n) :
    (planeRotationMat i j θ *ᵥ v) a =
      if a = i then Real.cos θ * v i - Real.sin θ * v j
      else if a = j then Real.sin θ * v i + Real.cos θ * v j
      else v a := by
  have hji : j ≠ i := hij.symm
  simp only [Matrix.mulVec, dotProduct, planeRotationMat, Matrix.of_apply]
  by_cases hai : a = i
  · subst hai
    rw [← Finset.sum_subset (Finset.subset_univ ({a, j} : Finset (Fin n))) fun k _ hk ↦ ?_,
      Finset.sum_pair hij]
    · simp only [↓reduceIte, and_self, hji, and_false]; ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2, Ne.symm hk.1]
  · by_cases haj : a = j
    · subst haj
      rw [← Finset.sum_subset (Finset.subset_univ ({i, a} : Finset (Fin n))) fun k _ hk ↦ ?_,
        Finset.sum_pair hij]
      · simp only [hai, ↓reduceIte, false_and, true_and, and_self]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2, Ne.symm hk.2]
    · rw [Finset.sum_eq_single a (fun k _ hka ↦ by simp [hai, haj, hka.symm])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      simp [hai, haj]

private lemma planeRotationMat_transpose {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (planeRotationMat i j θ)ᵀ = planeRotationMat i j (-θ) := by
  have hji : j ≠ i := hij.symm; ext a b
  simp only [Matrix.transpose_apply, planeRotationMat, Matrix.of_apply, Real.cos_neg,
    Real.sin_neg, neg_neg]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all [eq_comm]

private lemma planeRotationMat_transpose_mul_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (planeRotationMat i j θ)ᵀ * planeRotationMat i j θ = 1 := by
  have hji : j ≠ i := hij.symm; rw [planeRotationMat_transpose hij]; ext a b
  have hmul : (planeRotationMat i j (-θ) * planeRotationMat i j θ) a b =
      (planeRotationMat i j (-θ) *ᵥ (planeRotationMat i j θ *ᵥ Pi.single b 1)) a := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul, planeRotationMat_mulVec hij, planeRotationMat_mulVec hij,
    planeRotationMat_mulVec hij, planeRotationMat_mulVec hij]
  simp only [Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add, Pi.single_apply,
    Matrix.one_apply]
  have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    linarith [Real.cos_sq_add_sin_sq θ, sq (Real.cos θ), sq (Real.sin θ)]
  by_cases hai : a = i <;> by_cases haj : a = j
  · exact absurd (hai.symm.trans haj) hij
  · by_cases hbi : b = i <;> by_cases hbj : b = j
    · exact absurd (hbi.symm.trans hbj) hij
    · simp only [hai, hbi, hji, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero]; exact hcs
    · simp only [hai, hbj, hij, hji, ↓reduceIte, mul_one, mul_zero, zero_add, zero_sub]; ring
    · simp [hai, Ne.symm hbi, Ne.symm hbj]
  · by_cases hbi : b = i <;> by_cases hbj : b = j
    · exact absurd (hbi.symm.trans hbj) hij
    · simp only [haj, hbi, hji, ↓reduceIte, mul_one, mul_zero]; ring
    · simp only [haj, hbj, hij, hji, ↓reduceIte, mul_one, mul_zero]; linarith
    · simp [haj, Ne.symm hbi, Ne.symm hbj]
  · simp only [hai, haj, ↓reduceIte]

private lemma planeRotationMat_zero {n : ℕ} (i j : Fin n) : planeRotationMat i j 0 = 1 := by
  ext a b; simp only [planeRotationMat, Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero,
    Matrix.one_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all

private lemma planeRotationMat_det {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (planeRotationMat i j θ).det = 1 := by
  let f : ℝ → ℝ := fun t ↦ (planeRotationMat i j t).det
  have hf_cont : Continuous f := Continuous.matrix_det (continuous_pi fun _ ↦ continuous_pi fun _ ↦
    by simp only [planeRotationMat, Matrix.of_apply]; split_ifs <;> fun_prop)
  have hf_sq : ∀ t : ℝ, f t ^ 2 = 1 := fun t ↦ by
    have h1 := congrArg Matrix.det (planeRotationMat_transpose_mul_self hij t)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    dsimp [f]; linarith [sq (planeRotationMat i j t).det]
  have hf0 : f 0 = 1 := by simp [f, planeRotationMat_zero]
  by_contra hne
  have hneg1 : f θ = -1 := (sq_eq_one_iff.mp (hf_sq θ)).resolve_left hne
  have hex0 : ∃ t, f t = 0 := by
    rcases le_total θ 0 with hθ | hθ
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hθ hf_cont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f θ) (f 0) by rw [hneg1, hf0]; norm_num)
      exact ⟨t, ht⟩
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hθ hf_cont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f θ) (f 0) by rw [hf0, hneg1]; norm_num)
      exact ⟨t, ht⟩
  obtain ⟨t, hft⟩ := hex0; have hsq := hf_sq t; rw [hft] at hsq; norm_num at hsq

private noncomputable def planeRotation {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  ⟨planeRotationMat i j θ, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff']
    exact ⟨planeRotationMat_transpose_mul_self hij θ, planeRotationMat_det hij θ⟩⟩

private lemma continuous_planeRotation {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Continuous (planeRotation hij) := by
  refine Continuous.subtype_mk (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_) _
  simp only [planeRotationMat, Matrix.of_apply]; split_ifs <;> fun_prop

private lemma planeRotation_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    planeRotation hij 0 = 1 := Subtype.ext (planeRotationMat_zero i j)

private lemma joined_planeRotation_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ)
    (U : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Joined U (planeRotation hij θ * U) :=
  ⟨{ toFun := fun t ↦ planeRotation hij (t * θ) * U
     continuous_toFun := ((continuous_planeRotation hij).comp (by fun_prop)).mul continuous_const
     source' := by simp [planeRotation_zero]
     target' := by simp }⟩

private lemma planeRotation_mul_col {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ)
    (U : Matrix.specialOrthogonalGroup (Fin n) ℝ) (a k : Fin n) :
    ((planeRotation hij θ * U : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) a k =
      (planeRotationMat i j θ *ᵥ fun r ↦ (U : Matrix (Fin n) (Fin n) ℝ) r k) a := by
  change (planeRotationMat i j θ * (U : Matrix (Fin n) (Fin n) ℝ)) a k = _
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma exists_cos_sin_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  let z : ℂ := ⟨a, b⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]; linarith [sq a, sq b]
  have hne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
  exact ⟨Complex.arg z, by simpa [hz] using Complex.cos_arg hne,
    by simpa [hz] using Complex.sin_arg z⟩

private lemma exists_rotation_zero_entry {a b : ℝ} :
    ∃ θ : ℝ, Real.sin θ * a + Real.cos θ * b = 0 := by
  by_cases h0 : a = 0 ∧ b = 0
  · exact ⟨0, by simp [h0.1, h0.2]⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := by rcases not_and_or.mp h0 with h | h <;> positivity
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hsq : (a / r) ^ 2 + (-b / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, neg_sq, Real.sq_sqrt hpos.le, div_self hpos.ne']
    obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hsq
    refine ⟨θ, ?_⟩; rw [hsin, hcos]; field_simp [hr.ne']; ring

private lemma joined_zero_prefix_first_col {m : ℕ} :
    ∀ k ≤ m + 1, ∀ (U : Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ),
      ∃ U' : Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ,
        Joined U U' ∧ ∀ i : Fin (m + 2), 1 ≤ i.1 → i.1 ≤ k →
          (U' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i 0 = 0
  | 0, _, U => ⟨U, Joined.refl U, fun _ h1 h0 ↦ by omega⟩
  | k + 1, hk, U => by
    obtain ⟨U₁, hU₁, hz₁⟩ := joined_zero_prefix_first_col k (by omega) U
    let idx : Fin (m + 2) := ⟨k + 1, by omega⟩
    have h0_ne : (0 : Fin (m + 2)) ≠ idx := by simp [idx, Fin.ext_iff]
    obtain ⟨θ, hθ⟩ := exists_rotation_zero_entry
      (a := (U₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) 0 0)
      (b := (U₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) idx 0)
    refine ⟨planeRotation h0_ne θ * U₁, hU₁.trans (joined_planeRotation_mul h0_ne θ U₁),
      fun i h1 hik ↦ ?_⟩
    rw [planeRotation_mul_col h0_ne, planeRotationMat_mulVec h0_ne]
    have hi0 : i ≠ 0 := fun h ↦ by simp [h] at h1
    simp only [hi0, ↓reduceIte]
    by_cases hidx : i = idx
    · subst hidx; simp [hθ]
    · simp only [hidx, ↓reduceIte]
      exact hz₁ i h1 (by have : i.1 ≠ k + 1 := fun h ↦ hidx (Fin.ext h); omega)

private def embedTailMat (m : ℕ) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    if _ : i = 0 then (if j = 0 then 1 else 0)
    else if _ : j = 0 then 0
    else B ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩

private def embedTailSO (m : ℕ) (B : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) :
    Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ :=
  ⟨embedTailMat m B.1, by
    have hmem := B.2
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff'] at hmem ⊢
    refine ⟨?_, ?_⟩
    · ext a b
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
      · simp [Matrix.mul_apply, embedTailMat]
      · simp [Matrix.mul_apply, embedTailMat, Fin.sum_univ_succ, Fin.succ_ne_zero,
          Ne.symm (Fin.succ_ne_zero b)]
      · simp [Matrix.mul_apply, embedTailMat, Fin.succ_ne_zero]
      · simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          embedTailMat, Fin.sum_univ_succ, Fin.succ_ne_zero, Matrix.one_apply, Fin.succ_inj]
          using congrFun (congrFun hmem.1 a) b
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
        show embedTailMat m B.1 0 0 = 1 by simp [embedTailMat]]
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [embedTailMat],
        show (embedTailMat m B.1).submatrix Fin.succ (0 : Fin (m + 2)).succAbove = B.1 from by
          ext i j; simp [embedTailMat], add_zero]
      simpa using hmem.2⟩

private lemma joined_specialOrthogonalGroup_one :
    ∀ (n : ℕ) (U : Matrix.specialOrthogonalGroup (Fin n) ℝ), Joined U 1 := by
  intro n
  induction n with
  | zero => intro U; rw [show U = 1 from by ext i; exact Fin.elim0 i]
  | succ n ih =>
    cases n with
    | zero =>
      intro U; rw [show U = 1 from by
        ext i j; fin_cases i; fin_cases j
        simpa [Matrix.det_fin_one] using (Matrix.mem_specialOrthogonalGroup_iff.mp U.2).2]
    | succ m =>
      intro U
      obtain ⟨U₁, hU₁, hz₁⟩ := joined_zero_prefix_first_col (m + 1) le_rfl U
      have hcol0 : ∀ i : Fin (m + 2), i ≠ 0 → U₁.1 i 0 = 0 := fun i hi ↦
        hz₁ i (Nat.one_le_iff_ne_zero.mpr fun h ↦ hi (Fin.ext h)) (by omega)
      have h00_sq : (U₁.1 0 0) ^ 2 = 1 := by
        have h00 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp U₁.2).1) 0) 0
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          star_trivial, Matrix.one_apply_eq] at h00
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 2))),
          Finset.sum_eq_zero fun i hi ↦ by simp [hcol0 i (Finset.mem_erase.mp hi).1],
          add_zero] at h00
        linarith [sq (U₁.1 0 0)]
      have hex_U₂ : ∃ U₂ : Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ, Joined U₁ U₂ ∧
          U₂.1 0 0 = 1 ∧ ∀ i : Fin (m + 2), i ≠ 0 → U₂.1 i 0 = 0 := by
        rcases sq_eq_one_iff.mp h00_sq with hpos | hneg
        · exact ⟨U₁, Joined.refl U₁, hpos, hcol0⟩
        · have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
          refine ⟨planeRotation h01 Real.pi * U₁, joined_planeRotation_mul h01 Real.pi U₁, ?_, ?_⟩
          · rw [planeRotation_mul_col h01, planeRotationMat_mulVec h01]; simp [hneg]
          · intro i hi; rw [planeRotation_mul_col h01, planeRotationMat_mulVec h01]
            simp only [hi, ↓reduceIte]
            split_ifs with hi1 <;> [simp [hcol0 1 h01.symm]; exact hcol0 i hi]
      obtain ⟨U₂, hU₁₂, hU₂_00, hU₂_col⟩ := hex_U₂
      have hrow0 : ∀ j : Fin (m + 2), j ≠ 0 → U₂.1 0 j = 0 := by
        have hmem := (Matrix.mem_specialOrthogonalGroup_iff.mp U₂.2).1
        rw [Matrix.mem_unitaryGroup_iff'] at hmem
        have hUU := mul_eq_one_comm.mp hmem; have h00 := congrFun (congrFun hUU 0) 0
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          star_trivial, Matrix.one_apply_eq] at h00
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 2))),
          hU₂_00, one_mul] at h00
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _).mp (by
          simpa only [sq] using (by linarith :
            ∑ x ∈ Finset.univ.erase (0 : Fin (m + 2)), U₂.1 0 x * U₂.1 0 x = 0))
        exact fun j hj ↦ sq_eq_zero_iff.mp (hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
      let U_tail : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ :=
        ⟨U₂.1.submatrix Fin.succ Fin.succ, by
          have hmem := U₂.2
          rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff'] at hmem ⊢
          refine ⟨by
            ext a b
            have h1 := congrFun (congrFun hmem.1 a.succ) b.succ
            simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
              star_trivial, Matrix.submatrix_apply, Matrix.one_apply] at h1 ⊢
            rw [Fin.sum_univ_succ,
              show U₂.1 0 a.succ * U₂.1 0 b.succ = 0 by simp [hrow0 a.succ (Fin.succ_ne_zero a)],
              zero_add] at h1
            simpa [Fin.succ_inj] using h1, by
            have hdet := hmem.2; rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
              Finset.sum_eq_zero fun j _ ↦ by simp [hrow0 j.succ (Fin.succ_ne_zero j)],
              add_zero, hU₂_00] at hdet
            simpa using hdet⟩⟩
      have hU₂_eq : embedTailSO m U_tail = U₂ := by
        ext a b; rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
        · simp [embedTailSO, embedTailMat, hU₂_00]
        · simp [embedTailSO, embedTailMat, hrow0 b.succ (Fin.succ_ne_zero b)]
        · simp [embedTailSO, embedTailMat, hU₂_col a.succ (Fin.succ_ne_zero a)]
        · simp [embedTailSO, embedTailMat, U_tail]; rfl
      have htail1 : embedTailSO m 1 = 1 := by
        ext a b; rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
        · simp [embedTailSO, embedTailMat]
        · simp [embedTailSO, embedTailMat, Ne.symm (Fin.succ_ne_zero b)]
        · simp [embedTailSO, embedTailMat, Fin.succ_ne_zero]
        · simp [embedTailSO, embedTailMat, Matrix.one_apply, Fin.succ_inj]; simp only [Fin.ext_iff]
      have hemp_cont : Continuous (embedTailSO m) := Continuous.subtype_mk
        (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
          simp only [embedTailMat, Matrix.of_apply]
          split_ifs <;> first | exact continuous_const |
            exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)) _
      exact (hU₁.trans hU₁₂).trans
        (by rw [← hU₂_eq, ← htail1]; exact Joined.map (ih U_tail) hemp_cont)

/-- For every $n \in \mathbb{N}$, the real special orthogonal group $\mathrm{SO}(n)$ is
path-connected. -/
theorem pathConnectedSpace_specialOrthogonalGroup (n : ℕ) :
    PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) where
  nonempty := ⟨1⟩
  joined U₁ U₂ :=
    (joined_specialOrthogonalGroup_one n U₁).trans (joined_specialOrthogonalGroup_one n U₂).symm

/-- For every $n \in \mathbb{N}$, $\mathrm{SO}(n)$ is connected. -/
theorem connectedSpace_specialOrthogonalGroup (n : ℕ) :
    ConnectedSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  have := pathConnectedSpace_specialOrthogonalGroup n; infer_instance

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_pfaffian_path {m : ℕ} {α : Type*} [TopologicalSpace α]
    (M : α → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hAlt : ∀ t, (M t).IsAlternating) (hCont : ∀ i j, Continuous fun t ↦ M t i j) :
    Continuous fun t ↦ (hAlt t).pfaffian := by
  induction m with
  | zero =>
    exact (continuous_const : Continuous fun _ : α ↦ (1 : ℂ)).congr fun t ↦
      (hAlt t).pfaffian_zero.symm
  | succ m ih =>
    let idx : Fin (2 * m + 1) → Fin (2 * m) → Fin (2 * (m + 1)) :=
      fun k j ↦ Fin.cast (by omega) ((Fin.succAbove k j).succ)
    rw [show (fun t ↦ (hAlt t).pfaffian) = fun t ↦ ∑ k : Fin (2 * m + 1),
        (-1 : ℂ) ^ (k : ℕ) * M t 0 (Fin.cast (by omega) k.succ) *
          ((hAlt t).submatrix (idx k)).pfaffian from funext fun t ↦ (hAlt t).pfaffian_succ]
    refine continuous_sum_finset Finset.univ _ fun k _ ↦
      ((continuous_const.mul (hCont 0 _)).mul (ih (fun t ↦ (M t).submatrix (idx k) (idx k))
        (fun t ↦ (hAlt t).submatrix (idx k)) (fun i j ↦ hCont _ _)))

/-- **Remark SI.6 (Homotopy invariance of the Pfaffian sign)**: Along any continuous path
$M : [0, 1] \to M_{2m}(\mathbb{C})$ of invertible alternating matrices whose Pfaffian remains
real, $\mathrm{sign}(\mathrm{Re}\,\mathrm{Pf}(M(0))) =
\mathrm{sign}(\mathrm{Re}\,\mathrm{Pf}(M(1)))$. -/
theorem realSignInt_pfaffian_eq_of_continuous_isUnit {m : ℕ}
    (M : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hAlt : ∀ t, (M t).IsAlternating) (hCont : ∀ i j, Continuous fun t ↦ M t i j)
    (hIm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (hAlt t).pfaffian.im = 0)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (M t)) :
    realSignInt (hAlt 0).pfaffian.re = realSignInt (hAlt 1).pfaffian.re := by
  let f : ℝ → ℝ := fun t ↦ (hAlt t).pfaffian.re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (continuous_pfaffian_path M hAlt hCont)
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht hre ↦ by
    have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hUnit t ht))
    have hsq := (hAlt t).pfaffian_sq_eq_det
    have hpf0 : (hAlt t).pfaffian = 0 := Complex.ext hre (hIm t ht)
    rw [hpf0, zero_pow two_ne_zero] at hsq; exact hdet hsq.symm
  rcases lt_or_gt_of_ne (hf_ne 0 ⟨le_rfl, zero_le_one⟩) with h0 | h0 <;>
    rcases lt_or_gt_of_ne (hf_ne 1 ⟨zero_le_one, le_rfl⟩) with h1 | h1
  · rw [realSignInt_of_neg h0, realSignInt_of_neg h1]
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn ⟨h0.le, h1.le⟩
    exact absurd hft (hf_ne t ht)
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn ⟨h1.le, h0.le⟩
    exact absurd hft (hf_ne t ht)
  · rw [realSignInt_of_pos h0, realSignInt_of_pos h1]

private lemma pfaffian_mul_neg_I_pow_im_eq_zero {n : ℕ}
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hHerm : M.IsHermitian) (hAlt : M.IsAlternating) :
    ((-Complex.I) ^ n * hAlt.pfaffian).im = 0 := by
  have hM_re : ∀ i j, (M i j).re = 0 := fun i j ↦ by
    have h3 : star (M i j) = -M i j := by
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
        (congrFun (congrFun hHerm.eq j) i).trans
          (congrFun (congrFun (Matrix.isAlternating_iff.mp hAlt).1 i) j)
    have hre := congrArg Complex.re h3
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.of fun i j ↦ (M i j).im
  have hMA : M = Complex.I • A.map (algebraMap ℝ ℂ) := by
    ext i j; simp [A, Complex.ext_iff, hM_re i j]
  have hA_alt : A.IsAlternating := by
    rw [Matrix.isAlternating_iff_transpose_eq_neg fun _ hx ↦
      CharZero.eq_neg_self_iff.mp (eq_neg_iff_add_eq_zero.mpr hx)]
    ext i j; simpa [A] using congrArg Complex.im (congrFun (congrFun hAlt.transpose_eq_neg i) j)
  have hpf : hAlt.pfaffian = (Complex.I ^ n) * ((hA_alt.pfaffian : ℝ) : ℂ) := by
    rw [Matrix.IsAlternating.pfaffian_eq_of_eq _ ((hA_alt.map (algebraMap ℝ ℂ)).smul Complex.I)
        rfl (fun i j ↦ congrFun (congrFun hMA i) j),
      (hA_alt.map (algebraMap ℝ ℂ)).pfaffian_smul Complex.I,
      hA_alt.map_pfaffian (algebraMap ℝ ℂ)]; rfl
  rw [hpf, ← mul_assoc, ← mul_pow, show (-Complex.I) * Complex.I = 1 by
    rw [neg_mul, Complex.I_mul_I, neg_neg], one_pow, one_mul]
  simp

private lemma pfaffian_im_eq_zero_of_isHermitian_isAlternating {m : ℕ}
    {M : Matrix (Fin (2 * (2 * m))) (Fin (2 * (2 * m))) ℂ}
    (hHerm : M.IsHermitian) (hAlt : M.IsAlternating) :
    hAlt.pfaffian.im = 0 := by
  have h := pfaffian_mul_neg_I_pow_im_eq_zero hHerm hAlt
  have hpow : (-Complex.I) ^ (2 * m) = ((((-1 : ℝ) ^ m : ℝ) : ℂ)) := by
    push_cast; rw [pow_mul, neg_sq, Complex.I_sq]
  rw [hpow] at h
  rcases neg_one_pow_eq_or ℝ m with hm | hm
  · rw [hm, Complex.ofReal_one, one_mul] at h; exact h
  · rw [hm, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.neg_im,
      neg_eq_zero] at h
    exact h

private lemma realSignInt_pfaffian_mul_neg_I_pow_eq_of_isHermitian_isAlternating {n : ℕ}
    (M : ℝ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsHermitian)
    (hAlt : ∀ t, (M t).IsAlternating) (hCont : ∀ i j, Continuous fun t ↦ M t i j)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (M t)) :
    realSignInt (((-Complex.I) ^ n * (hAlt 0).pfaffian).re) =
      realSignInt (((-Complex.I) ^ n * (hAlt 1).pfaffian).re) := by
  let f : ℝ → ℝ := fun t ↦ ((-Complex.I) ^ n * (hAlt t).pfaffian).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (continuous_const.mul (continuous_pfaffian_path M hAlt hCont))
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht hre ↦ by
    have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hUnit t ht))
    have hsq := (hAlt t).pfaffian_sq_eq_det
    have him := pfaffian_mul_neg_I_pow_im_eq_zero (hHerm t ht) (hAlt t)
    have hmul0 : (-Complex.I) ^ n * (hAlt t).pfaffian = 0 := Complex.ext hre him
    have hpf0 : (hAlt t).pfaffian = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero n (neg_ne_zero.mpr Complex.I_ne_zero))
    rw [hpf0, zero_pow two_ne_zero] at hsq; exact hdet hsq.symm
  rcases lt_or_gt_of_ne (hf_ne 0 ⟨le_rfl, zero_le_one⟩) with h0 | h0 <;>
    rcases lt_or_gt_of_ne (hf_ne 1 ⟨zero_le_one, le_rfl⟩) with h1 | h1
  · rw [realSignInt_of_neg h0, realSignInt_of_neg h1]
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn ⟨h0.le, h1.le⟩
    exact absurd hft (hf_ne t ht)
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn ⟨h1.le, h0.le⟩
    exact absurd hft (hf_ne t ht)
  · rw [realSignInt_of_pos h0, realSignInt_of_pos h1]

/-- **Remark SI.6 (Invertible Hermitian skew-symmetric $4m \times 4m$ paths)**: Along any
continuous path $M : [0, 1] \to M_{4m}(\mathbb{C})$ of invertible Hermitian alternating matrices,
the Pfaffian sign is constant:
$\mathrm{sign}(\mathrm{Re}\,\mathrm{Pf}(M(0))) = \mathrm{sign}(\mathrm{Re}\,\mathrm{Pf}(M(1)))$. -/
theorem realSignInt_pfaffian_eq_of_isHermitian_isAlternating {m : ℕ}
    (M : ℝ → Matrix (Fin (2 * (2 * m))) (Fin (2 * (2 * m))) ℂ)
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsHermitian)
    (hAlt : ∀ t, (M t).IsAlternating) (hCont : ∀ i j, Continuous fun t ↦ M t i j)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (M t)) :
    realSignInt (hAlt 0).pfaffian.re = realSignInt (hAlt 1).pfaffian.re :=
  realSignInt_pfaffian_eq_of_continuous_isUnit M hAlt hCont
    (fun t ht ↦ pfaffian_im_eq_zero_of_isHermitian_isAlternating (hHerm t ht) (hAlt t)) hUnit

/-- **Remark SI.6 (Spectral $\pm\lambda$ pairing)**: Any Hermitian alternating matrix
$M \in M_n(\mathbb{C})$ has a spectrum symmetric about $0$, so its sorted eigenvalues satisfy
$\lambda_i(M) = -\lambda_{n-1-i}(M)$. -/
theorem isHermitian_isAlternating_eigenvalues₀_neg {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hHerm : M.IsHermitian) (hAlt : M.IsAlternating)
    (i : Fin (Fintype.card (Fin n))) :
    hHerm.eigenvalues₀ i = -hHerm.eigenvalues₀ i.rev := by
  have heig : hHerm.neg.eigenvalues = hHerm.eigenvalues :=
    (hHerm.neg.eigenvalues_eq_eigenvalues_iff hHerm).mpr
      (by rw [← hAlt.transpose_eq_neg, Matrix.charpoly_transpose])
  have h0 : hHerm.neg.eigenvalues₀ i = hHerm.eigenvalues₀ i := by
    rw [← hHerm.neg.eigenvalues_apply_equivOfCardEq i, heig,
      hHerm.eigenvalues_apply_equivOfCardEq i]
  rw [← h0]; exact Matrix.IsHermitian.eigenvalues₀_neg hHerm i

/-- Two $2n \times 2n$ Hermitian alternating matrices $M_1, M_2$ are path-connected in the space of
invertible Hermitian alternating matrices if there exists a continuous path $M : [0, 1] \to
M_{2n}(\mathbb{C})$ joining $M_1$ to $M_2$ through invertible Hermitian alternating matrices. -/
def ArePathConnectedHermitianAlt {n : ℕ}
    (M₁ M₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : Prop :=
  ∃ M : ℝ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ,
    (∀ i j, Continuous fun t ↦ M t i j) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsHermitian ∧ (M t).IsAlternating ∧ IsUnit (M t)) ∧
    M 0 = M₁ ∧ M 1 = M₂

/-- Definitional unfolding of `ArePathConnectedHermitianAlt`. -/
theorem arePathConnectedHermitianAlt_def {n : ℕ}
    (M₁ M₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    ArePathConnectedHermitianAlt M₁ M₂ =
      ∃ M : ℝ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ,
        (∀ i j, Continuous fun t ↦ M t i j) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsHermitian ∧ (M t).IsAlternating ∧ IsUnit (M t)) ∧
        M 0 = M₁ ∧ M 1 = M₂ := by unfold ArePathConnectedHermitianAlt; rfl

/-- Reflexivity of path-connectedness in invertible Hermitian alternating matrices. -/
theorem arePathConnectedHermitianAlt_refl {n : ℕ}
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hH : M.IsHermitian) (hA : M.IsAlternating) (hU : IsUnit M) :
    ArePathConnectedHermitianAlt M M :=
  ⟨fun _ ↦ M, fun _ _ ↦ continuous_const, fun _ _ ↦ ⟨hH, hA, hU⟩, rfl, rfl⟩

/-- Symmetry of path-connectedness in invertible Hermitian alternating matrices. -/
theorem arePathConnectedHermitianAlt_symm {n : ℕ}
    {M₁ M₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (h : ArePathConnectedHermitianAlt M₁ M₂) : ArePathConnectedHermitianAlt M₂ M₁ := by
  obtain ⟨M, hCont, hProp, h0, h1⟩ := h
  refine ⟨fun t ↦ M (1 - t), fun i j ↦ (hCont i j).comp (continuous_const.sub continuous_id),
    fun t ht ↦ hProp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_⟩ <;> simp [h0, h1]

/-- Transitivity of path-connectedness in invertible Hermitian alternating matrices. -/
theorem arePathConnectedHermitianAlt_trans {n : ℕ}
    {M₁ M₂ M₃ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (h₁₂ : ArePathConnectedHermitianAlt M₁ M₂) (h₂₃ : ArePathConnectedHermitianAlt M₂ M₃) :
    ArePathConnectedHermitianAlt M₁ M₃ := by
  obtain ⟨M₁₂, hC₁, hP₁, h10, h11⟩ := h₁₂
  obtain ⟨M₂₃, hC₂, hP₂, h20, h21⟩ := h₂₃
  refine ⟨fun t ↦ if t ≤ 1 / 2 then M₁₂ (2 * t) else M₂₃ (2 * t - 1), fun i j ↦ ?_,
    fun t ht ↦ ?_, by simp [h10], ?_⟩
  · rw [show (fun t ↦ (if t ≤ 1 / 2 then M₁₂ (2 * t) else M₂₃ (2 * t - 1)) i j) =
        fun t ↦ if t ≤ 1 / 2 then M₁₂ (2 * t) i j else M₂₃ (2 * t - 1) i j from
      funext fun t ↦ by split_ifs <;> rfl]
    exact ((hC₁ i j).comp (by fun_prop)).if_le ((hC₂ i j).comp (by fun_prop))
      continuous_id continuous_const fun t ht ↦ by
        rw [ht]; norm_num; exact congrFun (congrFun (h11.trans h20.symm) i) j
  · dsimp only; by_cases hle : t ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      exact hP₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      exact hP₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  · dsimp only; rw [ite_eq_right_iff.mpr (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact h21

private def blockSignHermAlt {n : ℕ} (s : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  blockDiag2 (fun p ↦ imagHermitianBlock2 (s p))

private def canonicalHermAltPos (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  blockSignHermAlt (fun _ : Fin n ↦ (1 : ℝ))

private def canonicalHermAltNeg (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  blockSignHermAlt (fun p : Fin n ↦ if p.1 = 0 then (-1 : ℝ) else 1)

private lemma blockDiag2_imagHermitianBlock2_isAlternating {n : ℕ} (b : Fin n → ℝ) :
    (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))).IsAlternating := by
  rw [Matrix.isAlternating_iff]; refine ⟨blockDiag2_imagHermitianBlock2_transpose b, fun i ↦ ?_⟩
  simp only [blockDiag2_apply, ↓reduceDIte]
  rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm <;> simp [hm]

private lemma pfaffian_blockDiag2_imagHermitianBlock2 :
    ∀ {n : ℕ} (s : Fin n → ℝ),
      (blockDiag2_imagHermitianBlock2_isAlternating s).pfaffian =
        (-Complex.I) ^ n * ∏ p : Fin n, (s p : ℂ)
  | 0, _ => by rw [Matrix.IsAlternating.pfaffian_zero]; simp
  | n + 1, s => by
    rw [Matrix.IsAlternating.pfaffian_succ, Finset.sum_eq_single (0 : Fin (2 * n + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul]
      have h01 : blockDiag2 (fun p : Fin (n + 1) ↦ imagHermitianBlock2 (s p)) 0
          (Fin.cast (by omega) (0 : Fin (2 * n + 1)).succ) = -Complex.I * (s 0 : ℂ) := by
        change blockDiag2 (fun p : Fin (n + 1) ↦ imagHermitianBlock2 (s p))
            ⟨2 * (0 : Fin (n + 1)).1, by omega⟩ ⟨2 * (0 : Fin (n + 1)).1 + 1, by omega⟩ = _
        rw [blockDiag2_even_odd, imagHermitianBlock2_zero_one]
      let idx : Fin (2 * n) → Fin (2 * (n + 1)) :=
        fun j ↦ Fin.cast (by omega) ((0 : Fin (2 * n + 1)).succAbove j).succ
      have hsub : ((blockDiag2_imagHermitianBlock2_isAlternating s).submatrix idx).pfaffian =
          (blockDiag2_imagHermitianBlock2_isAlternating (fun p : Fin n ↦ s p.succ)).pfaffian := by
        refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
        have hidx (x : Fin (2 * n)) : (idx x : ℕ) = x.1 + 2 := by simp [idx]
        simp only [Matrix.submatrix_apply, blockDiag2_apply, hidx, Fin.val_cast]
        split_ifs with h1 h2 h2 <;> [skip; omega; omega; rfl]
        rw [show (⟨(a.1 + 2) / 2, by omega⟩ : Fin (n + 1)) =
            (⟨a.1 / 2, by omega⟩ : Fin n).succ from Fin.ext (by simp),
          show (⟨(a.1 + 2) % 2, by omega⟩ : Fin 2) = ⟨a.1 % 2, by omega⟩ from Fin.ext (by simp),
          show (⟨(b.1 + 2) % 2, by omega⟩ : Fin 2) = ⟨b.1 % 2, by omega⟩ from Fin.ext (by simp)]
      rw [h01, hsub, pfaffian_blockDiag2_imagHermitianBlock2 (fun p ↦ s p.succ),
        Fin.prod_univ_succ, pow_succ']; ring
    · intro k _ hk0; have : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      rw [show blockDiag2 (fun p : Fin (n + 1) ↦ imagHermitianBlock2 (s p)) 0
          (Fin.cast (by omega) k.succ) = 0 from by
        simp only [blockDiag2_apply]; exact dite_eq_right_iff.mpr fun h ↦ by simp at h; omega]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma isUnit_blockDiag2_imagHermitianBlock2 {n : ℕ} (b : Fin n → ℝ) (hb : ∀ p, b p ≠ 0) :
    IsUnit (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))) := by
  have hdet : (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))).det ≠ 0 := by
    rw [← (blockDiag2_imagHermitianBlock2_isAlternating b).pfaffian_sq_eq_det,
      pfaffian_blockDiag2_imagHermitianBlock2]
    exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun p _ ↦ Complex.ofReal_ne_zero.mpr (hb p)))
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)

private lemma blockSignHermAlt_isUnit {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ p, s p = 1 ∨ s p = -1) : IsUnit (blockSignHermAlt s) :=
  isUnit_blockDiag2_imagHermitianBlock2 s fun r ↦ by rcases hs r with hr | hr <;> simp [hr]

private lemma blockSignHermAlt_refl {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ p, s p = 1 ∨ s p = -1) :
    ArePathConnectedHermitianAlt (blockSignHermAlt s) (blockSignHermAlt s) :=
  arePathConnectedHermitianAlt_refl (blockDiag2_imagHermitianBlock2_isHermitian s)
    (blockDiag2_imagHermitianBlock2_isAlternating s) (blockSignHermAlt_isUnit hs)

private lemma so_real_cast_mul_conjTranspose {n : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    let UC : Matrix (Fin n) (Fin n) ℂ := U.1.map (algebraMap ℝ ℂ)
    UC * UCᴴ = 1 ∧ UCᴴ * UC = 1 := by
  intro UC
  have hUU' : U.1ᵀ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp U.2).1
  have h' : UCᴴ * UC = 1 := by
    rw [show UCᴴ = U.1ᵀ.map (algebraMap ℝ ℂ) from by ext i j; simp [UC],
      ← Matrix.map_mul, hUU']
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  exact ⟨mul_eq_one_comm.mp h', h'⟩

private lemma arePathConnectedHermitianAlt_soConj {n : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ)
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hH : A.IsHermitian) (hA : A.IsAlternating) (hU : IsUnit A) :
    let UC : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := U.1.map (algebraMap ℝ ℂ)
    ArePathConnectedHermitianAlt (UC * A * UCᴴ) A := by
  intro UC
  obtain ⟨γ⟩ := (pathConnectedSpace_specialOrthogonalGroup (2 * n)).joined U 1
  let γC : ℝ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    fun t ↦ (γ.extend t : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).map (algebraMap ℝ ℂ)
  have hcont_entry : ∀ i j, Continuous fun t ↦ (γC t * A * (γC t)ᴴ) i j := fun i j ↦ by
    have hγC_cont : ∀ a b, Continuous fun t ↦ γC t a b := fun a b ↦
      Complex.continuous_ofReal.comp ((continuous_apply b).comp ((continuous_apply a).comp
        γ.continuous_extend.subtype_val))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; fun_prop
  refine ⟨fun t ↦ γC t * A * (γC t)ᴴ, hcont_entry, fun t _ ↦ ?_,
    by simp [γC, γ.extend_zero, UC], by simp [γC, γ.extend_one]⟩
  obtain ⟨hγC_mul, hγC_mul'⟩ := so_real_cast_mul_conjTranspose (γ.extend t)
  have hconjT : (γC t)ᴴ = (γC t)ᵀ := by ext i j; simp [γC]
  refine ⟨by simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose (γC t) hH,
    by dsimp only
       rw [show γC t * A * (γC t)ᴴ = ((γC t)ᵀ)ᵀ * A * (γC t)ᵀ by
         rw [hconjT, Matrix.transpose_transpose]]
       exact hA.congr (γC t)ᵀ,
    ((isUnit_iff_exists_inv.mpr ⟨(γC t)ᴴ, hγC_mul⟩).mul hU).mul
      (isUnit_iff_exists_inv.mpr ⟨γC t, hγC_mul'⟩)⟩

private lemma blockSignHermAlt_soConj {n : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ)
    {s : Fin n → ℝ} (hs : ∀ p, s p = 1 ∨ s p = -1) :
    let UC : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := U.1.map (algebraMap ℝ ℂ)
    ArePathConnectedHermitianAlt (UC * blockSignHermAlt s * UCᴴ) (blockSignHermAlt s) :=
  arePathConnectedHermitianAlt_soConj U (blockDiag2_imagHermitianBlock2_isHermitian s)
    (blockDiag2_imagHermitianBlock2_isAlternating s) (blockSignHermAlt_isUnit hs)

private lemma exists_path_blockDiag2_to_sign {n : ℕ} (b : Fin n → ℝ)
    (hUnit : IsUnit (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p)))) :
    ∃ (s : Fin n → ℝ), (∀ p, s p = 1 ∨ s p = -1) ∧
      ArePathConnectedHermitianAlt
        (blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))) (blockSignHermAlt s) := by
  classical
  have hb_ne : ∀ p : Fin n, b p ≠ 0 := by
    have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
    rw [← (blockDiag2_imagHermitianBlock2_isAlternating b).pfaffian_sq_eq_det,
      pfaffian_blockDiag2_imagHermitianBlock2] at hdet
    intro p hp; exact hdet (by rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])]; simp)
  let s : Fin n → ℝ := fun p ↦ if 0 < b p then 1 else -1
  let b_t : ℝ → Fin n → ℝ := fun t p ↦ (1 - t) * b p + t * s p
  let M : ℝ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    fun t ↦ blockDiag2 (fun p ↦ imagHermitianBlock2 (b_t t p))
  refine ⟨s, fun p ↦ by dsimp [s]; split_ifs <;> simp, M, fun i j ↦ ?_, fun t ht ↦ ?_,
    by ext i j; simp [M, b_t], by ext i j; simp [M, b_t, blockSignHermAlt]⟩
  · simp only [M, blockDiag2_apply]; split_ifs
    · simp only [imagHermitianBlock2_eq_smul_sigmaY, Matrix.smul_apply, smul_eq_mul]
      exact (by dsimp [b_t]; fun_prop :
        Continuous fun t ↦ (b_t t ⟨i.1 / 2, by omega⟩ : ℂ)).mul continuous_const
    · exact continuous_const
  · refine ⟨blockDiag2_imagHermitianBlock2_isHermitian (b_t t),
      blockDiag2_imagHermitianBlock2_isAlternating (b_t t),
      isUnit_blockDiag2_imagHermitianBlock2 (b_t t) fun p ↦ ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · dsimp [b_t, s]; split_ifs <;> norm_num
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1; have ht0 : 0 ≤ t := ht.1
      rcases lt_or_gt_of_ne (hb_ne p) with hp | hp
      · exact ne_of_lt (by
          dsimp [b_t, s]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp.le)]; nlinarith)
      · exact ne_of_gt (by
          dsimp [b_t, s]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; nlinarith)

private lemma arePathConnectedHermitianAlt_flip_pair {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ p, s p = 1 ∨ s p = -1) {p q : Fin n} (hpq : p ≠ q)
    (hp : s p = -1) (hq : s q = -1) :
    let s' : Fin n → ℝ := fun r ↦ if r = p ∨ r = q then 1 else s r
    ArePathConnectedHermitianAlt (blockSignHermAlt s) (blockSignHermAlt s') := by
  intro s'
  let d : Fin (2 * n) → ℝ := fun a ↦ if a.1 = 2 * p.1 ∨ a.1 = 2 * q.1 then -1 else 1
  let D : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.diagonal d
  let a₀ : Fin (2 * n) := ⟨2 * p.1, by omega⟩
  let a₁ : Fin (2 * n) := ⟨2 * q.1, by omega⟩
  have ha01 : a₀ ≠ a₁ := fun h ↦ hpq (Fin.ext (by simp [a₀, a₁, Fin.ext_iff] at h; omega))
  let U : Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ := ⟨D, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨by
      ext a b
      simp only [D, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        star_trivial, Matrix.diagonal_apply, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero]
      by_cases hab : a = b
      · subst hab; simp [d]; split_ifs <;> norm_num
      · simp [hab, eq_comm], by
      rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
        ← Finset.mul_prod_erase (Finset.univ.erase a₀) _
          (Finset.mem_erase.mpr ⟨ha01.symm, Finset.mem_univ a₁⟩),
        Finset.prod_eq_one fun a ha ↦ by
          simp [d, show a.1 ≠ 2 * p.1 from fun h ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h),
            show a.1 ≠ 2 * q.1 from fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)]]
      simp [d, a₀, a₁]⟩⟩
  let DC : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := D.map (algebraMap ℝ ℂ)
  have hconj : DC * blockSignHermAlt s * DCᴴ = blockSignHermAlt s' := by
    have hDC : DC = Matrix.diagonal (fun a ↦ (d a : ℂ)) := by
      ext a b; by_cases hab : a = b <;> simp [DC, D, hab]
    have hDCH : DCᴴ = DC := by
      ext a b; by_cases hab : a = b <;> simp [DC, D, Matrix.conjTranspose_apply, hab, eq_comm]
    ext i j; rw [hDCH, hDC, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [blockSignHermAlt, blockDiag2_apply]
    split_ifs with hij
    · have hodd (k : Fin (2 * n)) (hk : k.1 % 2 = 1) : d k = 1 :=
        ite_eq_right_iff.mpr fun h ↦ by omega
      have heven (k : Fin (2 * n)) (hk : k.1 % 2 = 0) (hkd : k.1 / 2 = i.1 / 2) :
          (d k : ℂ) * (s ⟨i.1 / 2, by omega⟩ : ℂ) = s' ⟨i.1 / 2, by omega⟩ := by
        dsimp [d, s']
        by_cases hrp : (⟨i.1 / 2, by omega⟩ : Fin n) = p
        · simp [show k.1 = 2 * p.1 by have := congrArg Fin.val hrp; dsimp at this; omega, hrp, hp]
        · by_cases hrq : (⟨i.1 / 2, by omega⟩ : Fin n) = q
          · simp [show k.1 = 2 * q.1 by have := congrArg Fin.val hrq; dsimp at this; omega, hrq, hq]
          · simp [show ¬ (k.1 = 2 * p.1 ∨ k.1 = 2 * q.1) from fun h ↦ by
              rcases h with h | h <;> [exact hrp (Fin.ext (by dsimp; omega));
                exact hrq (Fin.ext (by dsimp; omega))], hrp, hrq]
      rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp [hi, hj]
      · simp [hodd j hj]; linear_combination Complex.I * heven i hi rfl
      · simp [hodd i hi]; linear_combination Complex.I * heven j hj hij.symm
    · simp
  have hpath : ArePathConnectedHermitianAlt (DC * blockSignHermAlt s * DCᴴ)
      (blockSignHermAlt s) := blockSignHermAlt_soConj U hs
  rw [hconj] at hpath; exact arePathConnectedHermitianAlt_symm hpath

private lemma arePathConnectedHermitianAlt_swap_zero {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ p, s p = 1 ∨ s p = -1) {p : Fin n} (hp0 : p.1 ≠ 0) :
    ArePathConnectedHermitianAlt
      (blockSignHermAlt fun r ↦ s (Equiv.swap p ⟨0, p.pos⟩ r)) (blockSignHermAlt s) := by
  let z : Fin n := ⟨0, p.pos⟩
  let s' : Fin n → ℝ := fun r ↦ s (Equiv.swap p z r)
  change ArePathConnectedHermitianAlt (blockSignHermAlt s') (blockSignHermAlt s)
  have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero hp0
  let p0 : Fin (2 * n) := ⟨2 * p.1, by omega⟩
  let p1 : Fin (2 * n) := ⟨2 * p.1 + 1, by omega⟩
  let z0 : Fin (2 * n) := ⟨0, by omega⟩
  let z1 : Fin (2 * n) := ⟨1, by omega⟩
  have hp0_ne : p0 ≠ z0 := fun h ↦ by simp [p0, z0, Fin.ext_iff] at h; omega
  have hp1_ne : p1 ≠ z1 := fun h ↦ by simp [p1, z1, Fin.ext_iff] at h; omega
  let τ : Equiv.Perm (Fin (2 * n)) := (Equiv.swap p0 z0).trans (Equiv.swap p1 z1)
  let P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).submatrix τ id
  have hP_symm : ∀ a b, P a b = if a = τ.symm b then 1 else 0 := fun a b ↦ by
    simp only [P, Matrix.submatrix_apply, id_eq, Matrix.one_apply, τ.eq_symm_apply]
  let U : Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ := ⟨P, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨by
      ext a b
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        star_trivial, hP_symm, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply, τ.symm.apply_eq_iff_eq,
        eq_comm], by
      dsimp [P]; rw [Matrix.det_permute, Matrix.det_one, mul_one,
        show τ = Equiv.swap p1 z1 * Equiv.swap p0 z0 from rfl, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hp1_ne, Equiv.Perm.sign_swap hp0_ne]; norm_num⟩⟩
  let PC : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := P.map (algebraMap ℝ ℂ)
  have hconj : PC * blockSignHermAlt s * PCᴴ = blockSignHermAlt s' := by
    have hP : ∀ a b, PC a b = if b = τ a then 1 else 0 := fun a b ↦ by
      simp only [PC, P, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, eq_comm]
      split_ifs <;> simp
    have hPH : ∀ a b, PCᴴ a b = if a = τ b then 1 else 0 := fun a b ↦ by
      simp only [PC, Matrix.conjTranspose_apply, Matrix.map_apply, hP_symm, τ.eq_symm_apply,
        eq_comm]
      split_ifs <;> simp
    have hτ_dm (k : Fin (2 * n)) :
        (τ k).1 / 2 = (Equiv.swap p z ⟨k.1 / 2, by omega⟩).1 ∧ (τ k).1 % 2 = k.1 % 2 := by
      dsimp only [τ, Equiv.trans_apply, Equiv.swap_apply_def]
      simp only [Fin.ext_iff, p0, p1, z0, z1, z]; split_ifs <;> simp_all <;> omega
    ext i j
    have hmul : (PC * blockSignHermAlt s * PCᴴ) i j = blockSignHermAlt s (τ i) (τ j) := by
      simp only [Matrix.mul_apply, hP, hPH, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    rw [hmul]; obtain ⟨hdi, hmi⟩ := hτ_dm i; obtain ⟨hdj, hmj⟩ := hτ_dm j
    simp only [blockSignHermAlt, blockDiag2_apply, s']
    split_ifs with h1 h2 h2
    · congr 1; · congr 1; exact Fin.ext hdi
      · exact Fin.ext hmi
      · exact Fin.ext hmj
    · exfalso; exact h2 (congrArg Fin.val ((Equiv.swap p z).injective (Fin.ext (hdi.symm.trans
        (h1.trans hdj)))))
    · exfalso; rw [hdi, hdj, show (⟨i.1 / 2, by omega⟩ : Fin n) = ⟨j.1 / 2, by omega⟩ from
        Fin.ext h2] at h1; exact h1 rfl
    · rfl
  have hpath : ArePathConnectedHermitianAlt (PC * blockSignHermAlt s * PCᴴ)
      (blockSignHermAlt s) := blockSignHermAlt_soConj U hs
  rwa [hconj] at hpath

private lemma blockSign_to_canonical {n : ℕ} (s : Fin n → ℝ) (hs : ∀ p, s p = 1 ∨ s p = -1) :
    ArePathConnectedHermitianAlt (blockSignHermAlt s) (canonicalHermAltPos n) ∨
      ArePathConnectedHermitianAlt (blockSignHermAlt s) (canonicalHermAltNeg n) := by
  classical
  suffices h : ∀ (k : ℕ) (s : Fin n → ℝ), (∀ p, s p = 1 ∨ s p = -1) →
      (Finset.univ.filter fun p ↦ s p = -1).card = k →
      ArePathConnectedHermitianAlt (blockSignHermAlt s) (canonicalHermAltPos n) ∨
        ArePathConnectedHermitianAlt (blockSignHermAlt s) (canonicalHermAltNeg n) from
    h _ s hs rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs hcard
    let negSet : Finset (Fin n) := Finset.univ.filter fun p ↦ s p = -1
    rcases Nat.lt_trichotomy negSet.card 1 with h0 | h1 | hgt1
    · have hempty : negSet = ∅ := Finset.card_eq_zero.mp (by omega)
      have hs1 : ∀ p, s p = 1 := fun p ↦ (hs p).resolve_right fun h ↦
        Finset.notMem_empty p (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      rw [show blockSignHermAlt s = canonicalHermAltPos n from by
        ext i j; simp [blockSignHermAlt, canonicalHermAltPos, hs1]]
      exact Or.inl (blockSignHermAlt_refl fun _ ↦ Or.inl rfl)
    · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp h1
      have hp₀_val : s p₀ = -1 :=
        (Finset.mem_filter.mp (by rw [hp₀]; exact Finset.mem_singleton_self p₀ : p₀ ∈ negSet)).2
      have hne1 : ∀ p : Fin n, p ≠ p₀ → s p = 1 := fun p hne ↦
        (hs p).resolve_right fun h ↦
          Finset.notMem_singleton.mpr hne (hp₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      let z : Fin n := ⟨0, p₀.pos⟩
      let sNeg : Fin n → ℝ := fun p ↦ if p.1 = 0 then (-1 : ℝ) else 1
      by_cases hzp : p₀.1 = 0
      · have hs_eq : s = sNeg := funext fun p ↦ by
          dsimp [sNeg]; split_ifs with h0
          · rw [show p = p₀ from Fin.ext (h0.trans hzp.symm), hp₀_val]
          · exact hne1 p fun h ↦ h0 (by rw [h, hzp])
        simpa [blockSignHermAlt, canonicalHermAltNeg, hs_eq] using
          Or.inr (blockSignHermAlt_refl fun p ↦ by dsimp [sNeg]; split_ifs <;> simp)
      · have hpath := arePathConnectedHermitianAlt_swap_zero s hs hzp
        have hs_eq : (fun r ↦ s (Equiv.swap p₀ z r)) = sNeg := funext fun p ↦ by
          dsimp [sNeg]; split_ifs with h0
          · rw [show p = z from Fin.ext h0, Equiv.swap_apply_right, hp₀_val]
          · exact hne1 _ fun h ↦ h0 (by
              have := (Equiv.swap p₀ z).injective (h.trans (Equiv.swap_apply_right p₀ z).symm)
              simp [this, z])
        rw [hs_eq] at hpath; exact Or.inr (arePathConnectedHermitianAlt_symm hpath)
    · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt1
      let s' : Fin n → ℝ := fun r ↦ if r = p ∨ r = q then 1 else s r
      have hs' : ∀ r, s' r = 1 ∨ s' r = -1 := fun r ↦ by dsimp [s']; split_ifs <;> simp [hs r]
      have hflip := arePathConnectedHermitianAlt_flip_pair s hs hpq
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
      have hlt : (Finset.univ.filter fun r ↦ s' r = -1).card < k := by
        rw [← hcard]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦ ?_,
          fun heq ↦ by have hm : p ∈ Finset.univ.filter fun r ↦ s' r = -1 := heq.symm ▸ hp
                       simp [s'] at hm; norm_num at hm⟩)
        have hsr := (Finset.mem_filter.mp hr).2
        dsimp [s'] at hsr; split_ifs at hsr <;>
          [norm_num at hsr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsr⟩]
      exact (ih _ hlt s' hs' rfl).imp (arePathConnectedHermitianAlt_trans hflip)
        (arePathConnectedHermitianAlt_trans hflip)

private lemma exists_path_to_canonicalHermAlt {n : ℕ}
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hH : M.IsHermitian) (hA : M.IsAlternating) (hU : IsUnit M) :
    ArePathConnectedHermitianAlt M (canonicalHermAltPos n) ∨
      ArePathConnectedHermitianAlt M (canonicalHermAltNeg n) := by
  have hM_re : ∀ i j, (M i j).re = 0 := fun i j ↦ by
    have hre := congrArg Complex.re (show star (M i j) = -M i j by
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
        (congrFun (congrFun hH.eq j) i).trans (congrFun (congrFun hA.transpose_eq_neg i) j))
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith
  obtain ⟨U, b, _, _, hM, _, _⟩ := exists_specialOrthogonal_conj_imag_imag_real
    hH Matrix.isHermitian_zero Matrix.isHermitian_zero hM_re (by simp) (by simp)
    (Commute.zero_right M) (Commute.zero_left M) (Commute.zero_left 0)
  let B := blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))
  let UC : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := U.1.map (algebraMap ℝ ℂ)
  obtain ⟨hUC, hUC'⟩ := so_real_cast_mul_conjTranspose U
  have hB_unit : IsUnit B := by
    rw [show B = UCᴴ * M * UC from calc
      B = (UCᴴ * UC) * B * (UCᴴ * UC) := by rw [hUC', Matrix.one_mul, Matrix.mul_one]
      _ = UCᴴ * (UC * B * UCᴴ) * UC := by simp only [Matrix.mul_assoc]
      _ = UCᴴ * M * UC := by rw [← hM]]
    exact ((isUnit_iff_exists_inv.mpr ⟨UC, hUC'⟩).mul hU).mul
      (isUnit_iff_exists_inv.mpr ⟨UCᴴ, hUC⟩)
  have h1 : ArePathConnectedHermitianAlt M B := by
    rw [hM]; exact arePathConnectedHermitianAlt_soConj U
      (blockDiag2_imagHermitianBlock2_isHermitian b)
      (blockDiag2_imagHermitianBlock2_isAlternating b) hB_unit
  obtain ⟨s, hs, h2⟩ := exists_path_blockDiag2_to_sign b hB_unit
  exact (blockSign_to_canonical s hs).imp
    (arePathConnectedHermitianAlt_trans (arePathConnectedHermitianAlt_trans h1 h2))
    (arePathConnectedHermitianAlt_trans (arePathConnectedHermitianAlt_trans h1 h2))

private lemma realSignInt_pfaffian_mul_neg_I_pow_eq_of_arePathConnected {n : ℕ}
    {M₁ M₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hA₁ : M₁.IsAlternating) (hA₂ : M₂.IsAlternating)
    (hpath : ArePathConnectedHermitianAlt M₁ M₂) :
    realSignInt (((-Complex.I) ^ n * hA₁.pfaffian).re) =
      realSignInt (((-Complex.I) ^ n * hA₂.pfaffian).re) := by
  obtain ⟨M, hCont, hProp, h0, h1⟩ := hpath
  let c : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  let M' : ℝ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := fun t ↦ M (c t)
  have hc_mem : ∀ t : ℝ, c t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hAlt' : ∀ t, (M' t).IsAlternating := fun t ↦ (hProp (c t) (hc_mem t)).2.1
  have hsign := realSignInt_pfaffian_mul_neg_I_pow_eq_of_isHermitian_isAlternating M'
    (fun t _ ↦ (hProp (c t) (hc_mem t)).1) hAlt'
    (fun i j ↦ (hCont i j).comp (continuous_const.max (continuous_const.min continuous_id)))
    (fun t _ ↦ (hProp (c t) (hc_mem t)).2.2)
  rwa [Matrix.IsAlternating.pfaffian_eq_of_eq (hAlt' 0) hA₁ rfl fun i j ↦ by simp [M', c, h0],
    Matrix.IsAlternating.pfaffian_eq_of_eq (hAlt' 1) hA₂ rfl fun i j ↦ by simp [M', c, h1]]
    at hsign

/-- **Remark SI.6 (Complete homotopy classification of invertible Hermitian alternating $2n \times
2n$ matrices)**: Two invertible Hermitian alternating matrices $M_1, M_2 \in M_{2n}(\mathbb{C})$
lie in the same path-component of invertible Hermitian alternating matrices if and only if
$\mathrm{sign}(\mathrm{Re}((-i)^n \mathrm{Pf}(M_1))) =
\mathrm{sign}(\mathrm{Re}((-i)^n \mathrm{Pf}(M_2)))$. -/
theorem arePathConnectedHermitianAlt_iff {n : ℕ}
    {M₁ M₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hH₁ : M₁.IsHermitian) (hA₁ : M₁.IsAlternating) (hU₁ : IsUnit M₁)
    (hH₂ : M₂.IsHermitian) (hA₂ : M₂.IsAlternating) (hU₂ : IsUnit M₂) :
    ArePathConnectedHermitianAlt M₁ M₂ ↔
      realSignInt (((-Complex.I) ^ n * hA₁.pfaffian).re) =
        realSignInt (((-Complex.I) ^ n * hA₂.pfaffian).re) := by
  refine ⟨realSignInt_pfaffian_mul_neg_I_pow_eq_of_arePathConnected hA₁ hA₂, fun hsign ↦ ?_⟩
  cases n with
  | zero =>
    rw [show M₂ = M₁ from by ext i; exact Fin.elim0 i]
    exact arePathConnectedHermitianAlt_refl hH₁ hA₁ hU₁
  | succ n' =>
    let sPos : Fin (n' + 1) → ℝ := fun _ ↦ 1
    let sNeg : Fin (n' + 1) → ℝ := fun p ↦ if p.1 = 0 then -1 else 1
    have hnegIsq : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have hpow_mul : (-Complex.I) ^ (n' + 1) * (-Complex.I) ^ (n' + 1) =
        ((((-1 : ℝ) ^ (n' + 1) : ℝ) : ℂ)) := by
      push_cast; rw [← mul_pow, ← sq, hnegIsq]
    have hp1 : ((-Complex.I) ^ (n' + 1) *
        (blockDiag2_imagHermitianBlock2_isAlternating sPos).pfaffian).re =
        (-1 : ℝ) ^ (n' + 1) := by
      have hprod : ∏ p : Fin (n' + 1), (sPos p : ℂ) = 1 :=
        Finset.prod_eq_one fun p _ ↦ by simp [sPos]
      rw [pfaffian_blockDiag2_imagHermitianBlock2, hprod, mul_one, hpow_mul,
        Complex.ofReal_re]
    have hp2 : ((-Complex.I) ^ (n' + 1) *
        (blockDiag2_imagHermitianBlock2_isAlternating sNeg).pfaffian).re =
        -((-1 : ℝ) ^ (n' + 1)) := by
      have hprod : ∏ p : Fin (n' + 1), (sNeg p : ℂ) = -1 := by
        let z : Fin (n' + 1) := ⟨0, by omega⟩
        have hp0 : ∀ p ∈ Finset.univ.erase z, p ≠ 0 := fun p hp h ↦
          (Finset.mem_erase.mp hp).1 (Fin.ext (by simp [z, h]))
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z),
          Finset.prod_eq_one fun p hp ↦ by simp [sNeg, hp0 p hp], mul_one]; simp [sNeg, z]
      rw [pfaffian_blockDiag2_imagHermitianBlock2, hprod, ← mul_assoc, hpow_mul, mul_neg, mul_one,
        Complex.neg_re, Complex.ofReal_re]
    have hdiff :
        realSignInt (((-Complex.I) ^ (n' + 1) *
          (blockDiag2_imagHermitianBlock2_isAlternating sPos).pfaffian).re) ≠
        realSignInt (((-Complex.I) ^ (n' + 1) *
          (blockDiag2_imagHermitianBlock2_isAlternating sNeg).pfaffian).re) := by
      rw [hp1, hp2]; rcases neg_one_pow_eq_or ℝ (n' + 1) with hm | hm <;> rw [hm] <;> norm_num
    rcases exists_path_to_canonicalHermAlt hH₁ hA₁ hU₁ with h1 | h1 <;>
      rcases exists_path_to_canonicalHermAlt hH₂ hA₂ hU₂ with h2 | h2
    · exact arePathConnectedHermitianAlt_trans h1 (arePathConnectedHermitianAlt_symm h2)
    · exact absurd ((realSignInt_pfaffian_mul_neg_I_pow_eq_of_arePathConnected hA₁ _ h1).symm.trans
        (hsign.trans (realSignInt_pfaffian_mul_neg_I_pow_eq_of_arePathConnected hA₂ _ h2))) hdiff
    · exact absurd ((realSignInt_pfaffian_mul_neg_I_pow_eq_of_arePathConnected hA₂ _ h2).symm.trans
        (hsign.symm.trans (realSignInt_pfaffian_mul_neg_I_pow_eq_of_arePathConnected hA₁ _ h1)))
        hdiff
    · exact arePathConnectedHermitianAlt_trans h1 (arePathConnectedHermitianAlt_symm h2)

/-- **Remark SI.6 ($4m \times 4m$ real-Pfaffian corollary)**: For invertible Hermitian alternating
matrices $M_1, M_2 \in M_{4m}(\mathbb{C})$, the Pfaffians are real and path-connectedness is
equivalent to equality of the ordinary real Pfaffian signs:
$\mathrm{sign}(\mathrm{Re}\,\mathrm{Pf}(M_1)) = \mathrm{sign}(\mathrm{Re}\,\mathrm{Pf}(M_2))$. -/
theorem arePathConnectedHermitianAlt_fourMul_iff {m : ℕ}
    {M₁ M₂ : Matrix (Fin (2 * (2 * m))) (Fin (2 * (2 * m))) ℂ}
    (hH₁ : M₁.IsHermitian) (hA₁ : M₁.IsAlternating) (hU₁ : IsUnit M₁)
    (hH₂ : M₂.IsHermitian) (hA₂ : M₂.IsAlternating) (hU₂ : IsUnit M₂) :
    ArePathConnectedHermitianAlt M₁ M₂ ↔
      realSignInt hA₁.pfaffian.re = realSignInt hA₂.pfaffian.re := by
  rw [arePathConnectedHermitianAlt_iff hH₁ hA₁ hU₁ hH₂ hA₂ hU₂]
  have hpow : (-Complex.I) ^ (2 * m) = ((((-1 : ℝ) ^ m : ℝ) : ℂ)) := by
    push_cast; rw [pow_mul, neg_sq, Complex.I_sq]
  have hre (z : ℂ) : ((-Complex.I) ^ (2 * m) * z).re = (-1 : ℝ) ^ m * z.re := by
    rw [hpow, Complex.re_ofReal_mul]
  rw [hre, hre]
  rcases neg_one_pow_eq_or ℝ m with hm | hm
  · simp [hm]
  · have hneg (x : ℝ) : realSignInt (-x) = -realSignInt x := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [realSignInt_of_pos (neg_pos.mpr hx), realSignInt_of_neg hx]; norm_num
      · simp
      · rw [realSignInt_of_neg (neg_lt_zero.mpr hx), realSignInt_of_pos hx]
    simp [hm, hneg]

/-- **Remark SI.6 ($2 \times 2$ boundary case $\pm\sigma_y$)**: For $2n = 2$ ($n = 1$), $\sigma_y$
is invertible, Hermitian, and alternating with $\det(\sigma_y) = -1 < 0$ and purely imaginary
Pfaffian $\mathrm{Pf}(\sigma_y) = -i \notin \mathbb{R}$, so the invariant
$\mathrm{sign}(\mathrm{Re}((-i)^1 \mathrm{Pf}))$ separates $\sigma_y$ and $-\sigma_y$ into
distinct path-components. -/
theorem remarkSI6_two_by_two_sigmaY :
    sigmaY.IsHermitian ∧ sigmaY.IsAlternating ∧ IsUnit sigmaY ∧ sigmaY.det = -1 ∧
      (∃ hA : sigmaY.IsAlternating, Matrix.IsAlternating.pfaffian (m := 1) hA = -Complex.I ∧
        ((-Complex.I) ^ 1 * Matrix.IsAlternating.pfaffian (m := 1) hA).re = -1) ∧
      ¬ ArePathConnectedHermitianAlt (n := 1) sigmaY (-sigmaY) := by
  have hH : sigmaY.IsHermitian := by
    change sigmaYᴴ = sigmaY
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaY_eq]
  have hA : sigmaY.IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [sigmaY_eq]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaY_eq]
  have hdet : sigmaY.det = -1 := by
    rw [Matrix.det_fin_two]
    simp [sigmaY_eq]
  have hU : IsUnit sigmaY := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_one.neg
  have hsigma_eq : ∀ i j : Fin 2,
      sigmaY i j = blockDiag2 (fun _ : Fin 1 ↦ imagHermitianBlock2 (1 : ℝ)) i j := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaY_eq, blockDiag2_apply, imagHermitianBlock2_def]
  have hpf : Matrix.IsAlternating.pfaffian (m := 1) hA = -Complex.I := by
    rw [Matrix.IsAlternating.pfaffian_eq_of_eq (m₁ := 1) (m₂ := 1) hA
        (blockDiag2_imagHermitianBlock2_isAlternating (fun _ : Fin 1 ↦ 1)) rfl hsigma_eq,
      pfaffian_blockDiag2_imagHermitianBlock2]
    simp
  have hre : ((-Complex.I) ^ 1 * Matrix.IsAlternating.pfaffian (m := 1) hA).re = -1 := by
    rw [pow_one, hpf, neg_mul_neg, Complex.I_mul_I]; norm_num
  have hHneg : (-sigmaY).IsHermitian := hH.neg
  have hAneg : (-sigmaY).IsAlternating := hA.neg
  have hUneg : IsUnit (-sigmaY) := hU.neg
  refine ⟨hH, hA, hU, hdet, ⟨hA, hpf, hre⟩, fun hpath ↦ ?_⟩
  have hsign := (arePathConnectedHermitianAlt_iff (n := 1) hH hA hU hHneg hAneg hUneg).mp hpath
  have hsigma_neg_eq : ∀ i j : Fin 2,
      (-sigmaY) i j = blockDiag2 (fun _ : Fin 1 ↦ imagHermitianBlock2 (-1 : ℝ)) i j := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaY_eq, blockDiag2_apply, imagHermitianBlock2_def]
  have hpf_neg : Matrix.IsAlternating.pfaffian (m := 1) hAneg = Complex.I := by
    rw [Matrix.IsAlternating.pfaffian_eq_of_eq (m₁ := 1) (m₂ := 1) hAneg
        (blockDiag2_imagHermitianBlock2_isAlternating (fun _ : Fin 1 ↦ -1)) rfl hsigma_neg_eq,
      pfaffian_blockDiag2_imagHermitianBlock2]
    simp
  have hre_neg : ((-Complex.I) ^ 1 * Matrix.IsAlternating.pfaffian (m := 1) hAneg).re = 1 := by
    rw [pow_one, hpf_neg, neg_mul, Complex.I_mul_I, neg_neg]; norm_num
  change realSignInt ((-Complex.I) ^ 1 * Matrix.IsAlternating.pfaffian (m := 1) hA).re =
      realSignInt ((-Complex.I) ^ 1 * Matrix.IsAlternating.pfaffian (m := 1) hAneg).re at hsign
  rw [hre, hre_neg] at hsign
  norm_num at hsign

end

end Papers.arxiv_2503_03948
