/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.Defs
public import Papers.arxiv_2507_01167.GaussianFullRank
public import Papers.arxiv_2507_01167.StochasticOrder
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Rectangular Real SVD, Subsequence Compactness, and Scaling Infrastructure

Establishes real rectangular singular value decomposition `exists_real_svd`, sequential compactness
along subsequences `exists_svd_stabilized_subseq`, the invertible singular-value scaling matrix
`svdScaleDiag`, measurability of sample HAC / Jacobian / orthogonalized-Jacobian statistics, and
convergence infrastructure (`tendsto_measureReal_inv_and_inv_sqrt_hacLongRunVar`,
`tendstoInDistribution_unwhitened_stackedScoreSum`) for Appendix B.5 (`eq:Qzz_n`–`eq:L`,
`lem:LemA2`) of `arXiv:2507.01167v1` under standard Lean axioms.

## Main declarations

* `exists_real_svd`, `exists_svd_stabilized_subseq`: real rectangular SVD and extraction of
  SVD-stabilized subsequences (`eq:Qzz_SVD`).
* `svdScaleDiag`, `isUnit_svdScaleDiag`, `svd_scaled_tendsto_limits`: invertible scaling matrix
  `L_n` (`eq:L`) and convergence to `svdLimDiag` and `T * diag(1_{S_fin})`.
* `empiricalMoment_smul_sqrt_eq`, `empiricalMomentJac_smul_sqrt_eq`,
  `measurable_empiricalMoment`, `measurable_hacLongRunVar`, `measurable_orthJacMatrix`,
  `tendsto_measureReal_inv_and_inv_sqrt_hacLongRunVar`,
  `tendstoInDistribution_unwhitened_stackedScoreSum`: measurability and subsequence convergence
  building blocks for `lem:LemA2` and `lem:LemA3`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Appendix B.5, `eq:Qzz_n`–`eq:L` (L1691–1765): `exists_real_svd`,
    `exists_svd_stabilized_subseq`, `svdScaleDiag`, `svd_scaled_tendsto_limits`.

-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section SubsequenceSVDInfra

variable {Ω : Type*} [MeasurableSpace Ω] {d d_β d_γ : ℕ}

/-- Every real `(d × d_γ)` matrix `Q` with `d_γ ≤ d` admits a singular value decomposition
`Q = R * Λ * Tᵀ` with `Rᵀ * R = 1`, `Tᵀ * T = 1`, nonnegative singular values `σ j ≥ 0`, and
`Λ i j = σ j` on `i = Fin.castLE hd j` and `0` elsewhere. -/
theorem exists_real_svd (Q : Matrix (Fin d) (Fin d_γ) ℝ) (hd : d_γ ≤ d) :
    ∃ (R : Matrix (Fin d) (Fin d) ℝ) (T : Matrix (Fin d_γ) (Fin d_γ) ℝ) (σ : Fin d_γ → ℝ),
      Rᵀ * R = 1 ∧ Tᵀ * T = 1 ∧ (∀ j, 0 ≤ σ j) ∧
        Q = R * (Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ j else 0) * Tᵀ := by
  classical
  let G : Matrix (Fin d_γ) (Fin d_γ) ℝ := Qᵀ * Q
  have hG : G.IsHermitian := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self Q
  have hG_psd : G.PosSemidef := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self Q
  let T : Matrix (Fin d_γ) (Fin d_γ) ℝ := (hG.eigenvectorUnitary : Matrix (Fin d_γ) (Fin d_γ) ℝ)
  have hst : (star hG.eigenvectorUnitary : Matrix (Fin d_γ) (Fin d_γ) ℝ) = Tᵀ := rfl
  have hT_orth : Tᵀ * T = 1 := by
    have h := Unitary.coe_star_mul_self hG.eigenvectorUnitary
    rwa [hst] at h
  have hTT : T * Tᵀ = 1 := mul_eq_one_comm.mp hT_orth
  let σ : Fin d_γ → ℝ := fun j ↦ Real.sqrt (hG.eigenvalues j)
  have hσ_nn : ∀ j, 0 ≤ σ j := fun j ↦ Real.sqrt_nonneg _
  have hσ_sq : ∀ j, σ j ^ 2 = hG.eigenvalues j :=
    fun j ↦ Real.sq_sqrt (hG_psd.eigenvalues_nonneg j)
  have hdiag : (Q * T)ᵀ * (Q * T) = Matrix.diagonal (fun j ↦ σ j ^ 2) := by
    have hspec : G = T * Matrix.diagonal hG.eigenvalues * Tᵀ := by
      have hs := hG.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, hst] at hs
      simpa only [T, RCLike.ofReal_real_eq_id, Function.id_comp] using hs
    have h1 : (Q * T)ᵀ * (Q * T) = Tᵀ * G * T := by simp [G, transpose_mul, Matrix.mul_assoc]
    rw [h1]
    conv_lhs => arg 1; arg 2; rw [hspec]
    calc Tᵀ * (T * Matrix.diagonal hG.eigenvalues * Tᵀ) * T
        = (Tᵀ * T) * Matrix.diagonal hG.eigenvalues * (Tᵀ * T) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ σ j ^ 2) := by
          rw [hT_orth, Matrix.one_mul, Matrix.mul_one]; ext j₁ j₂
          simp [Matrix.diagonal_apply, hσ_sq]
  let w : Fin d_γ → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 fun i ↦ (Q * T) i j
  have hw_inner : ∀ j₁ j₂, ⟪w j₁, w j₂⟫_ℝ = if j₁ = j₂ then σ j₁ ^ 2 else 0 := by
    intro j₁ j₂
    have hentry := congrArg (fun M ↦ M j₁ j₂) hdiag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at hentry
    rw [PiLp.inner_apply]; simp only [w, RCLike.inner_apply, conj_trivial]
    rw [← hentry]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.mul_apply]; ring
  have hw_norm : ∀ j, ‖w j‖ = σ j := fun j ↦ by
    have hsq : ‖w j‖ ^ 2 = σ j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hw_inner j j]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (hσ_nn j)).mp hsq
  let s : Set (Fin d) := {i : Fin d | ∃ j : Fin d_γ, Fin.castLE hd j = i ∧ 0 < σ j}
  let v : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ if hi : i.val < d_γ then (σ ⟨i.val, hi⟩)⁻¹ • w ⟨i.val, hi⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i₁, j₁, hj₁, hpos₁⟩ ⟨i₂, j₂, hj₂, _⟩
    have hi₁ : i₁.val < d_γ := by rw [← hj₁]; exact j₁.isLt
    have hi₂ : i₂.val < d_γ := by rw [← hj₂]; exact j₂.isLt
    have heq₁ : (⟨i₁.val, hi₁⟩ : Fin d_γ) = j₁ := Fin.ext (by simpa using congrArg Fin.val hj₁.symm)
    have heq₂ : (⟨i₂.val, hi₂⟩ : Fin d_γ) = j₂ := Fin.ext (by simpa using congrArg Fin.val hj₂.symm)
    simp only [Set.domRestrict_apply, v, hi₁, hi₂, ↓reduceDIte, heq₁, heq₂, Subtype.mk.injEq]
    rw [inner_smul_left, inner_smul_right, conj_trivial, hw_inner]
    by_cases hjj : j₁ = j₂
    · subst hjj
      have hi_eq : i₁ = i₂ := hj₁.symm.trans hj₂
      simp [hi_eq]; field_simp [hpos₁.ne']
    · have hii : i₁ ≠ i₂ := fun hc ↦ hjj (Fin.castLE_injective hd (hj₁.trans (hc.trans hj₂.symm)))
      simp [hjj, hii]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d))
  let R : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k ↦ (b k).ofLp i
  have hR_orth : Rᵀ * R = 1 := by
    ext k₁ k₂; have hob := orthonormal_iff_ite.mp b.orthonormal k₁ k₂; rw [PiLp.inner_apply] at hob
    simpa only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      RCLike.inner_apply, conj_trivial, mul_comm] using hob
  let Λ : Matrix (Fin d) (Fin d_γ) ℝ :=
    Matrix.of fun k j ↦ if k = Fin.castLE hd j then σ j else 0
  have hRL : R * Λ = Q * T := by
    ext i j
    rw [show (R * Λ) i j = σ j * (b (Fin.castLE hd j)).ofLp i by
      simp [R, Λ, Matrix.mul_apply, mul_comm]]
    rcases eq_or_lt_of_le (hσ_nn j) with h0 | hpos
    · rw [← h0, zero_mul]
      have hw0 : w j = 0 := norm_eq_zero.mp ((hw_norm j).trans h0.symm)
      exact (congrFun (congrArg WithLp.ofLp hw0) i).symm
    · have hbj := hb (Fin.castLE hd j) ⟨j, rfl, hpos⟩
      have hj_lt : (Fin.castLE hd j).val < d_γ := j.isLt
      simp only [v, hj_lt, ↓reduceDIte, show (⟨(Fin.castLE hd j).val, hj_lt⟩ : Fin d_γ) = j from
        Fin.ext rfl] at hbj
      rw [hbj]; simp [w, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
  exact ⟨R, T, σ, hR_orth, hT_orth, hσ_nn, by rw [hRL, Matrix.mul_assoc, hTT, Matrix.mul_one]⟩

/-- Every sequence of `(d × d_γ)` matrices (`d_γ ≤ d`) and subsequence `subseq` admits SVD
choices `(R_seq, T_seq, σ_seq)` and a further strictly increasing subsequence `τ : ℕ → ℕ` along
which `(R_seq (subseq (τ k)), T_seq (subseq (τ k)), fun j ↦ σ / (1 + σ))` converges. -/
theorem exists_svd_stabilized_subseq (Q : ℕ → Matrix (Fin d) (Fin d_γ) ℝ) (hd : d_γ ≤ d)
    (subseq : ℕ → ℕ) :
    ∃ (R_seq : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (T_seq : ℕ → Matrix (Fin d_γ) (Fin d_γ) ℝ)
      (σ_seq : ℕ → Fin d_γ → ℝ)
      (R_lim : Matrix (Fin d) (Fin d) ℝ)
      (T_lim : Matrix (Fin d_γ) (Fin d_γ) ℝ)
      (s_lim : Fin d_γ → ℝ)
      (τ : ℕ → ℕ),
      (∀ n, (R_seq n)ᵀ * R_seq n = 1 ∧ (T_seq n)ᵀ * T_seq n = 1 ∧ (∀ j, 0 ≤ σ_seq n j) ∧
        Q n = R_seq n * (Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ_seq n j else 0) *
          (T_seq n)ᵀ) ∧
      R_limᵀ * R_lim = 1 ∧ T_limᵀ * T_lim = 1 ∧
      (∀ j, s_lim j ∈ Set.Icc (0 : ℝ) 1) ∧ StrictMono τ ∧
      Tendsto (fun k ↦ R_seq (subseq (τ k))) atTop (𝓝 R_lim) ∧
      Tendsto (fun k ↦ T_seq (subseq (τ k))) atTop (𝓝 T_lim) ∧
      Tendsto (fun k j ↦ σ_seq (subseq (τ k)) j / (1 + σ_seq (subseq (τ k)) j)) atTop
        (𝓝 s_lim) := by
  let hsvd := fun n ↦ exists_real_svd (Q n) hd
  let R_seq : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ Classical.choose (hsvd n)
  let T_seq : ℕ → Matrix (Fin d_γ) (Fin d_γ) ℝ :=
    fun n ↦ Classical.choose (Classical.choose_spec (hsvd n))
  let σ_seq : ℕ → Fin d_γ → ℝ :=
    fun n ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hsvd n)))
  have hspec : ∀ n, (R_seq n)ᵀ * R_seq n = 1 ∧ (T_seq n)ᵀ * T_seq n = 1 ∧
      (∀ j, 0 ≤ σ_seq n j) ∧
      Q n = R_seq n * (Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ_seq n j else 0) *
        (T_seq n)ᵀ :=
    fun n ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsvd n)))
  have horth_compact : ∀ m : ℕ, IsCompact {U : Matrix (Fin m) (Fin m) ℝ | Uᵀ * U = 1} := fun m ↦ by
    have hbox : IsCompact {U : Matrix (Fin m) (Fin m) ℝ | ∀ i j, U i j ∈ Set.Icc (-1 : ℝ) 1} := by
      have heq : {U : Matrix (Fin m) (Fin m) ℝ | ∀ i j, U i j ∈ Set.Icc (-1 : ℝ) 1} =
          Matrix.of '' Set.pi Set.univ fun _ : Fin m ↦
            Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1 := by
        ext U
        exact ⟨fun h ↦ ⟨U, fun i _ j _ ↦ h i j, rfl⟩,
          fun ⟨V, hV, hVU⟩ i j ↦ hVU ▸ hV i trivial j trivial⟩
      rw [heq]
      exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i))
    have hsub : {U : Matrix (Fin m) (Fin m) ℝ | Uᵀ * U = 1} ⊆
        {U : Matrix (Fin m) (Fin m) ℝ | ∀ i j, U i j ∈ Set.Icc (-1 : ℝ) 1} := fun U hU i j ↦ by
      have hsq : U i j ^ 2 ≤ 1 := by
        have h1 : (Uᵀ * U) j j = 1 := by rw [hU, Matrix.one_apply_eq]
        have hle : U i j ^ 2 ≤ ∑ k : Fin m, U k j ^ 2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg (U k j)) (Finset.mem_univ i)
        have hsum1 : ∑ k : Fin m, U k j ^ 2 = 1 := by
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using h1
        exact hle.trans_eq hsum1
      exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hsq)
    exact hbox.of_isClosed_subset
      (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const) hsub
  let K := {R : Matrix (Fin d) (Fin d) ℝ | Rᵀ * R = 1} ×ˢ
    ({T : Matrix (Fin d_γ) (Fin d_γ) ℝ | Tᵀ * T = 1} ×ˢ
      Set.pi Set.univ (fun _ : Fin d_γ ↦ Set.Icc (0 : ℝ) 1))
  have hK : IsCompact K :=
    (horth_compact d).prod ((horth_compact d_γ).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  let seq : ℕ → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d_γ) (Fin d_γ) ℝ × (Fin d_γ → ℝ) :=
    fun m ↦ (R_seq (subseq m), T_seq (subseq m),
      fun j ↦ σ_seq (subseq m) j / (1 + σ_seq (subseq m) j))
  have hmem : ∀ m, seq m ∈ K := fun m ↦ ⟨(hspec (subseq m)).1, (hspec (subseq m)).2.1, fun j _ ↦ by
    have hnn := (hspec (subseq m)).2.2.1 j
    exact ⟨div_nonneg hnn (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩
  obtain ⟨⟨R_lim, T_lim, s_lim⟩, hK_lim, τ, hτ, hconv⟩ := hK.isSeqCompact hmem
  rw [Prod.tendsto_iff, Prod.tendsto_iff] at hconv
  exact ⟨R_seq, T_seq, σ_seq, R_lim, T_lim, s_lim, τ, hspec, hK_lim.1, hK_lim.2.1,
    fun j ↦ hK_lim.2.2 j (Set.mem_univ j), hτ, hconv.1, hconv.2.1, hconv.2.2⟩

/-- Diagonal singular-value scaling matrix `L_n : Matrix (Fin d_γ) (Fin d_γ) ℝ` with `(j, j)`
entry `1` on `S_fin` and `(σ j)⁻¹` (with positive fallback `1` when `σ j ≤ 0`) on `S_finᶜ`. -/
def svdScaleDiag (S_fin : Set (Fin d_γ)) (σ : Fin d_γ → ℝ) : Matrix (Fin d_γ) (Fin d_γ) ℝ :=
  Matrix.diagonal fun j ↦
    S_fin.indicator 1 j + S_finᶜ.indicator (fun l ↦ if 0 < σ l then (σ l)⁻¹ else 1) j

theorem svdScaleDiag_def (S_fin : Set (Fin d_γ)) (σ : Fin d_γ → ℝ) :
    svdScaleDiag S_fin σ = Matrix.diagonal fun j ↦
      S_fin.indicator 1 j + S_finᶜ.indicator (fun l ↦ if 0 < σ l then (σ l)⁻¹ else 1) j := by
  rfl

@[simp]
theorem svdScaleDiag_apply (S_fin : Set (Fin d_γ)) (σ : Fin d_γ → ℝ) (j₁ j₂ : Fin d_γ) :
    svdScaleDiag S_fin σ j₁ j₂ =
      if j₁ = j₂ then
        S_fin.indicator 1 j₁ + S_finᶜ.indicator (fun l ↦ if 0 < σ l then (σ l)⁻¹ else 1) j₁
      else 0 := by
  rfl

/-- `svdScaleDiag S_fin σ` has strictly positive diagonal entries and is therefore invertible for
every `S_fin` and `σ`. -/
theorem isUnit_svdScaleDiag (S_fin : Set (Fin d_γ)) (σ : Fin d_γ → ℝ) :
    IsUnit (svdScaleDiag S_fin σ) := by
  rw [svdScaleDiag_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro j _
  by_cases hj : j ∈ S_fin
  · simp [Set.indicator_of_mem hj, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj)]
  · simp only [Set.indicator_of_notMem hj, Set.indicator_of_mem (Set.mem_compl hj), zero_add]
    split_ifs with hpos
    · exact (inv_pos.mpr hpos).ne'
    · exact one_ne_zero

/-- Exact score identification `n^{1/2} ĝ_{n,0} = (stackedScoreSum ...).inl` for `1 ≤ n`. -/
theorem empiricalMoment_smul_sqrt_eq (P : ℕ → Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (i : Fin d) :
    ((n : ℝ) ^ (1 / 2 : ℝ) • empiricalMoment g n (β₀ n) (γ₀ n) ω) i =
      stackedScoreSum P g gJac β₀ γ₀ n ω (Sum.inl i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  simp only [Pi.smul_apply, smul_eq_mul, empiricalMoment_apply]
  change (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, g n t (β₀ n) (γ₀ n) ω i) =
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, pseudoResidual g β₀ γ₀ n t ω i
  have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
  rw [← mul_assoc, hrpow]; rfl

/-- Exact Jacobian expansion `n^{1/2} ĝ_{n,γ} = n^{1/2} Π_{n,γ} + ω_{n,V}` for `1 ≤ n`. -/
theorem empiricalMomentJac_smul_sqrt_eq (P : ℕ → Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (n : ℝ) ^ (1 / 2 : ℝ) • empiricalMomentJac gJac β₀ n (γ₀ n) ω =
      (n : ℝ) ^ (1 / 2 : ℝ) • piGamma (P n) gJac β₀ γ₀ n +
        Matrix.of fun i j ↦ stackedScoreSum P g gJac β₀ γ₀ n ω (Sum.inr (j, i)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
  have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
    have hc : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, empiricalMomentJac_apply, Matrix.add_apply,
    Matrix.of_apply]
  change (n : ℝ) ^ (1 / 2 : ℝ) *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, gJac n t (β₀ n) (γ₀ n) ω i j) =
    (n : ℝ) ^ (1 / 2 : ℝ) * piGamma (P n) gJac β₀ γ₀ n i j +
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, jacResidual (P n) gJac β₀ γ₀ n t ω i j
  have hsum : (∑ t ∈ Finset.Icc 1 n, gJac n t (β₀ n) (γ₀ n) ω i j) =
      (n : ℝ) * piGamma (P n) gJac β₀ γ₀ n i j +
        ∑ t ∈ Finset.Icc 1 n, jacResidual (P n) gJac β₀ γ₀ n t ω i j := by
    have hterm : ∀ t, gJac n t (β₀ n) (γ₀ n) ω i j =
        piGamma (P n) gJac β₀ γ₀ n i j + jacResidual (P n) gJac β₀ γ₀ n t ω i j :=
      fun t ↦ by rw [jacResidual_def, Matrix.sub_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsum, mul_add, mul_add]
  congr 1
  · calc (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) * piGamma (P n) gJac β₀ γ₀ n i j))
        = (n : ℝ) ^ (1 / 2 : ℝ) *
            (((n : ℝ)⁻¹ * (n : ℝ)) * piGamma (P n) gJac β₀ γ₀ n i j) := by ring
      _ = (n : ℝ) ^ (1 / 2 : ℝ) * piGamma (P n) gJac β₀ γ₀ n i j := by
          rw [inv_mul_cancel₀ hn_pos.ne', one_mul]
  · rw [← mul_assoc, hrpow]

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

/-- Measurability of the empirical moment vector `empiricalMoment g n (β₀ n) (γ₀ n)`. -/
theorem measurable_empiricalMoment
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ}
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (n : ℕ) : Measurable (empiricalMoment g n (β₀ n) (γ₀ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : empiricalMoment g 0 (β₀ 0) (γ₀ 0) = fun _ ↦ 0 := by
      funext ω; ext i; simp [empiricalMoment_apply]
    rw [hc]; exact measurable_const
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [empiricalMoment_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun t ht ↦
      (measurable_pi_apply i).comp (hMeas n t hn ht).1)

/-- Measurability of the empirical Jacobian `empiricalMomentJac gJac β₀ n (γ₀ n)`. -/
theorem measurable_empiricalMomentJac
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ}
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (n : ℕ) : Measurable (empiricalMomentJac gJac β₀ n (γ₀ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : empiricalMomentJac gJac β₀ 0 (γ₀ 0) = fun _ ↦ 0 := by
      funext ω; ext i j; simp [empiricalMomentJac_apply]
    rw [hc]; exact measurable_const
  · refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [empiricalMomentJac_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun t ht ↦ (hMeas n t hn ht).2.eval_matrix)

/-- Measurability of the HAC covariance estimator `hacLongRunVar k a g n (β₀ n) (γ₀ n)`. -/
theorem measurable_hacLongRunVar {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ}
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (n : ℕ) : Measurable (hacLongRunVar k a g n (β₀ n) (γ₀ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : hacLongRunVar k a g 0 (β₀ 0) (γ₀ 0) = fun _ ↦ 0 := by
      funext ω; ext i j; simp [hacLongRunVar_apply]
    rw [hc]; exact measurable_const
  · refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [hacLongRunVar_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun t ht ↦
      Finset.measurable_sum _ fun s hs ↦
        (measurable_const.mul ((measurable_pi_apply i).comp (hMeas n t hn ht).1)).mul
          ((measurable_pi_apply j).comp (hMeas n s hn hs).1))

private lemma measurable_lambdaHatTwo {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ}
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (n : ℕ) : Measurable (lambdaHatTwo k a g gJac β₀ n (γ₀ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : lambdaHatTwo k a g gJac β₀ 0 (γ₀ 0) = fun _ ↦ 0 := by
      funext ω; ext pq j; simp [lambdaHatTwo_def]
    rw [hc]; exact measurable_const
  · refine Measurable.of_eval_matrix _ fun pq j ↦ ?_
    simp only [lambdaHatTwo_def, Matrix.of_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun t ht ↦
      Finset.measurable_sum _ fun s hs ↦
        (measurable_const.mul (hMeas n s hn hs).2.eval_matrix).mul
          ((measurable_pi_apply pq.2).comp (hMeas n t hn ht).1))

/-- Measurability of the orthogonalized CUE Jacobian matrix `orthJacMatrix k a g gJac β₀ γ₀ n`. -/
theorem measurable_orthJacMatrix {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ}
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (n : ℕ) : Measurable (orthJacMatrix k a g gJac β₀ γ₀ n) := by
  have hg0 := measurable_empiricalMoment hMeas n
  have hgJ := measurable_empiricalMomentJac hMeas n
  have hom := measurable_hacLongRunVar (k := k) (a := a) hMeas n
  have hl2 := measurable_lambdaHatTwo (k := k) (a := a) hMeas n
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [orthJacMatrix_def, Matrix.mul_apply, Matrix.sub_apply, kronRowContract_apply, mulVec,
    dotProduct]
  exact Finset.measurable_sum _ fun l _ ↦
    ((measurable_matrix_inv.comp (Matrix.measurable_cfc_sqrt.comp hom)).eval_matrix).mul
      (hgJ.eval_matrix.sub (Finset.measurable_sum _ fun q _ ↦
        (Finset.measurable_sum _ fun r _ ↦
          ((measurable_matrix_inv.comp hom).eval_matrix).mul
            ((measurable_pi_apply r).comp hg0)).mul hl2.eval_matrix))

/-- Convergence of the rescaled SVD diagonal and right orthogonal factor under `svdScaleDiag`. -/
theorem svd_scaled_tendsto_limits {s_lim : Fin d_γ → ℝ} (hd : d_γ ≤ d)
    (hs_mem : ∀ j, s_lim j ∈ Set.Icc (0 : ℝ) 1) {T_seq : ℕ → Matrix (Fin d_γ) (Fin d_γ) ℝ}
    {σ_seq : ℕ → Fin d_γ → ℝ} {T_lim : Matrix (Fin d_γ) (Fin d_γ) ℝ} (hσ_nn : ∀ k j, 0 ≤ σ_seq k j)
    (hT_conv : Tendsto T_seq atTop (𝓝 T_lim))
    (hs_conv : Tendsto (fun k j ↦ σ_seq k j / (1 + σ_seq k j)) atTop (𝓝 s_lim)) :
    let S_fin : Set (Fin d_γ) := {j | s_lim j < 1}
    let μ : Fin d_γ → ℝ := fun j ↦ s_lim j / (1 - s_lim j)
    Tendsto (fun k ↦ (Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ_seq k j else 0) *
        svdScaleDiag S_fin (σ_seq k)) atTop (𝓝 (svdLimDiag hd S_fin μ)) ∧
      Tendsto (fun k ↦ T_seq k * svdScaleDiag S_fin (σ_seq k)) atTop
        (𝓝 (T_lim * Matrix.diagonal (S_fin.indicator 1))) := by
  classical
  intro S_fin μ
  have hs_j (j : Fin d_γ) : Tendsto (fun k ↦ σ_seq k j / (1 + σ_seq k j)) atTop (𝓝 (s_lim j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hs_conv
  have hσ_lim (j : Fin d_γ) (hj : j ∈ S_fin) : Tendsto (fun k ↦ σ_seq k j) atTop (𝓝 (μ j)) := by
    have h1 : 1 - s_lim j ≠ 0 := sub_ne_zero.mpr (ne_of_gt hj)
    refine ((hs_j j).div (tendsto_const_nhds.sub (hs_j j)) h1).congr fun k ↦ ?_
    have hden : 1 + σ_seq k j ≠ 0 := by linarith [hσ_nn k j]
    dsimp only [Pi.div_apply]; field_simp [hden]; ring
  have hinv_lim (j : Fin d_γ) (hj : j ∉ S_fin) :
      Tendsto (fun k ↦ if 0 < σ_seq k j then (σ_seq k j)⁻¹ else 1) atTop (𝓝 0) := by
    have hs1 : s_lim j = 1 := le_antisymm (hs_mem j).2 (not_lt.mp hj)
    have hev_pos : ∀ᶠ k in atTop, 0 < σ_seq k j :=
      ((hs_j j).eventually (lt_mem_nhds (by rw [hs1]; norm_num : (1 / 2 : ℝ) < s_lim j))).mono
        fun k hk ↦ by
          by_contra hle; rw [le_antisymm (not_lt.mp hle) (hσ_nn k j), zero_div] at hk
          norm_num at hk
    have hinv0 : Tendsto (fun k ↦ (1 - σ_seq k j / (1 + σ_seq k j)) /
        (σ_seq k j / (1 + σ_seq k j))) atTop (𝓝 ((1 - 1) / 1)) :=
      (tendsto_const_nhds.sub (hs1 ▸ hs_j j)).div (hs1 ▸ hs_j j) one_ne_zero
    rw [sub_self, zero_div] at hinv0
    refine hinv0.congr' (hev_pos.mono fun k hk ↦ ?_)
    have hden : 1 + σ_seq k j ≠ 0 := by linarith
    simp only [hk, ↓reduceIte]; field_simp [hk.ne', hden]; ring
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_, ?_⟩
  · by_cases hij : i = Fin.castLE hd j
    · subst hij
      by_cases hj : j ∈ S_fin
      · have hval (k : ℕ) :
            ((Matrix.of fun i' j' ↦ if i' = Fin.castLE hd j' then σ_seq k j' else 0) *
              svdScaleDiag S_fin (σ_seq k)) (Fin.castLE hd j) j = σ_seq k j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · simp [svdScaleDiag_apply, Set.indicator_of_mem hj,
              Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj)]
          · intro l _ hlj; simp [svdScaleDiag_apply, hlj]
          · intro habs; exact absurd (Finset.mem_univ j) habs
        have hlim_val : svdLimDiag hd S_fin μ (Fin.castLE hd j) j = μ j := by
          simp [svdLimDiag_apply, Set.indicator_of_mem hj,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj)]
        simpa only [hval, hlim_val] using hσ_lim j hj
      · have hs1 : s_lim j = 1 := le_antisymm (hs_mem j).2 (not_lt.mp hj)
        have hev_pos : ∀ᶠ k in atTop, 0 < σ_seq k j :=
          ((hs_j j).eventually (lt_mem_nhds (by rw [hs1]; norm_num : (1 / 2 : ℝ) < s_lim j))).mono
            fun k hk ↦ by
              by_contra hle; rw [le_antisymm (not_lt.mp hle) (hσ_nn k j), zero_div] at hk
              norm_num at hk
        have hlim_val : svdLimDiag hd S_fin μ (Fin.castLE hd j) j = 1 := by
          simp [svdLimDiag_apply, Set.indicator_of_notMem hj,
            Set.indicator_of_mem (Set.mem_compl hj)]
        rw [hlim_val]
        refine tendsto_const_nhds.congr' (hev_pos.mono fun k hk ↦ ?_)
        dsimp only
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [svdScaleDiag_apply, Set.indicator_of_notMem hj,
            Set.indicator_of_mem (Set.mem_compl hj), hk, mul_inv_cancel₀ hk.ne']
        · intro l _ hlj; simp [svdScaleDiag_apply, hlj]
        · intro habs; exact absurd (Finset.mem_univ j) habs
    · have h0 (k : ℕ) : ((Matrix.of fun i' j' ↦ if i' = Fin.castLE hd j' then σ_seq k j' else 0) *
          svdScaleDiag S_fin (σ_seq k)) i j = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [hij]
        · intro l _ hlj; simp [svdScaleDiag_apply, hlj]
        · intro habs; exact absurd (Finset.mem_univ j) habs
      have hlim_val : svdLimDiag hd S_fin μ i j = 0 := by
        simp [svdLimDiag_apply, hij]
      have hconst0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      simpa only [h0, hlim_val] using hconst0
  · have hL_conv : Tendsto (fun k ↦ svdScaleDiag S_fin (σ_seq k)) atTop
        (𝓝 (Matrix.diagonal (S_fin.indicator 1))) :=
      tendsto_pi_nhds.mpr fun j₁ ↦ tendsto_pi_nhds.mpr fun j₂ ↦ by
        by_cases hjj : j₁ = j₂
        · subst hjj
          by_cases hj : j₁ ∈ S_fin
          · simp [svdScaleDiag_apply, Set.indicator_of_mem hj,
              Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj)]
          · have heq : (fun k ↦ svdScaleDiag S_fin (σ_seq k) j₁ j₁) =
                fun k ↦ if 0 < σ_seq k j₁ then (σ_seq k j₁)⁻¹ else 1 := by
              funext k
              simp [svdScaleDiag_apply, Set.indicator_of_notMem hj,
                Set.indicator_of_mem (Set.mem_compl hj)]
            have hval_lim : (Matrix.diagonal (S_fin.indicator (1 : Fin d_γ → ℝ))) j₁ j₁ = 0 := by
              simp [Set.indicator_of_notMem hj]
            rw [heq, hval_lim]
            exact hinv_lim j₁ hj
        · simp [svdScaleDiag_apply, hjj]
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp
      (hT_conv.prodMk_nhds hL_conv)

/-- Entrywise convergence in probability of `Ω̂_{n_k,0}^{-1}` and `Ω̂_{n_k,0}^{-1/2}` to `Ω₀⁻¹`
and `(CFC.sqrt Ω₀)⁻¹`. -/
theorem tendsto_measureReal_inv_and_inv_sqrt_hacLongRunVar
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℝ → ℝ} (hk : IsStandardHACKernel k) {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ}
    {ns : ℕ → ℕ} {Ω₀ : Matrix (Fin d) (Fin d) ℝ} (hΩ₀ : Ω₀.PosDef)
    (hOmConv : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (ns m)).real {ω | ε ≤
      ‖hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω - Ω₀‖}) atTop (𝓝 0)) :
    (∀ i j : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (ns m)).real {ω | ε ≤
      |(hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ i j - Ω₀⁻¹ i j|}) atTop (𝓝 0)) ∧
    (∀ i j : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (ns m)).real {ω | ε ≤
      |(CFC.sqrt (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))⁻¹ i j -
        (CFC.sqrt Ω₀)⁻¹ i j|}) atTop (𝓝 0)) := by
  have hk_even : ∀ x : ℝ, k x = k (-x) := (isStandardHACKernel_def k ▸ hk).2.2.1
  have hInv_entry : ∀ i j : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (ns m)).real {ω | ε ≤
      |(hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ i j - Ω₀⁻¹ i j|})
      atTop (𝓝 0) := by
    intro i j ε hε
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact Fin.elim0 i
    · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
      let δ := min ((1 / 2 : ℝ) * hΩ₀.isHermitian.minEigenvalue)
        (ε * ((1 / 2 : ℝ) * hΩ₀.isHermitian.minEigenvalue ^ 2))
      have hδ_pos : 0 < δ := lt_min (mul_pos (by norm_num) hΩ₀.minEigenvalue_pos)
        (mul_pos hε (mul_pos (by norm_num) (sq_pos_of_pos hΩ₀.minEigenvalue_pos)))
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
        (hOmConv δ hδ_pos)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hlt
      have hlt' := lt_of_not_ge hlt
      have h_op : ‖Ω₀ - hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω‖ ≤
          (1 / 2 : ℝ) * hΩ₀.isHermitian.minEigenvalue := by
        rw [norm_sub_rev]; exact le_trans hlt'.le (min_le_left _ _)
      have hinv_bd := hΩ₀.l2_opNorm_inv_sub_inv_le
        (hacLongRunVar_isHermitian_of_even hk_even a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
        (by norm_num) h_op
      have habs :
          |(hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ i j - Ω₀⁻¹ i j| < ε := by
        have h1 : |(hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ i j - Ω₀⁻¹ i j| ≤
            ‖(hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ - Ω₀⁻¹‖ := by
          simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
            Matrix.norm_apply_le_l2_opNorm
              ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ - Ω₀⁻¹) i j
        have h2 : ‖Ω₀ - hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω‖ <
            ε * ((1 / 2 : ℝ) * hΩ₀.isHermitian.minEigenvalue ^ 2) := by
          rw [norm_sub_rev]; exact lt_of_lt_of_le hlt' (min_le_right _ _)
        refine lt_of_le_of_lt (h1.trans hinv_bd) ?_
        rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, div_lt_iff₀
          (mul_pos (by norm_num) (sq_pos_of_pos hΩ₀.minEigenvalue_pos))]
        exact h2
      exact not_le_of_gt habs hω
  refine ⟨hInv_entry, fun i j ε hε ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact Fin.elim0 i
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hsqrt_mul : CFC.sqrt Ω₀ * CFC.sqrt Ω₀ = Ω₀ :=
      CFC.sqrt_mul_sqrt_self Ω₀ (nonneg_iff_posSemidef.mpr hΩ₀.posSemidef)
    have hsqrt_det : (CFC.sqrt Ω₀).det ≠ 0 := fun h0 ↦ hΩ₀.det_pos.ne' (by
      rw [← hsqrt_mul, Matrix.det_mul, h0, zero_mul])
    have hcont_within : ContinuousWithinAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (CFC.sqrt M)⁻¹)
        {M | M.PosSemidef} Ω₀ :=
      (continuousAt_id.matrix_inv hsqrt_det).comp_continuousWithinAt
        (Matrix.continuousOn_cfc_sqrt Ω₀ hΩ₀.posSemidef)
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont_within
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_within ε hε
    let η := min (δ / 2) ((1 / 2 : ℝ) * hΩ₀.isHermitian.minEigenvalue)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (mul_pos (by norm_num) hΩ₀.minEigenvalue_pos)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
      (hOmConv η hη_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    have h_op : ‖Ω₀ - hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω‖ ≤
        (1 / 2 : ℝ) * hΩ₀.isHermitian.minEigenvalue := by
      rw [norm_sub_rev]; exact le_trans hlt'.le (min_le_right _ _)
    have hpsd : (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω).PosSemidef :=
      (hΩ₀.posDef_of_l2_opNorm_sub_le
        (hacLongRunVar_isHermitian_of_even hk_even a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
        (by norm_num) h_op).posSemidef
    have hdist_lt : dist (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω) Ω₀ < δ := by
      rw [dist_eq_norm]
      exact (lt_of_lt_of_le hlt' (min_le_left _ _)).trans_le (half_le_self hδ_pos.le)
    have hf_lt : ‖(CFC.sqrt (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))⁻¹ -
          (CFC.sqrt Ω₀)⁻¹‖ < ε := by
      simpa only [dist_eq_norm] using hδ hpsd hdist_lt
    have habs_lt : |(CFC.sqrt (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))⁻¹ i j -
        (CFC.sqrt Ω₀)⁻¹ i j| < ε :=
      lt_of_le_of_lt (by
        simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
          Matrix.norm_apply_le_l2_opNorm
            ((CFC.sqrt (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))⁻¹ -
              (CFC.sqrt Ω₀)⁻¹) i j) hf_lt
    exact not_le_of_gt habs_lt hω

/-- Unwhitened joint CLT: under `HoldsJointCLT`, `stackedScoreSum` converges in distribution to
`(CFC.sqrt SigmaLim).toEuclideanCLM` applied to a standard Gaussian vector. -/
theorem tendstoInDistribution_unwhitened_stackedScoreSum [NeZero d]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ} {subseq : ℕ → ℕ}
    {SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    {SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    (hsub : StrictMono subseq) (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim) :
    TendstoInDistribution (fun m ω ↦ stackedScoreSum P g gJac β₀ γ₀ (subseq m) ω) atTop
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SigmaLim))
      (fun m ↦ P (subseq m))
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) := by
  obtain ⟨bSigma, hbSigma, hS_mom, hSigLim, hSigConv, hStdCLT⟩ := hCLT
  let ι := Fin d ⊕ (Fin d_γ × Fin d)
  let W_det : ℕ → Ω → EuclideanSpace ℝ (ι × ι) :=
    fun m _ ↦ WithLp.toLp 2 (CFC.sqrt (SigmaSeq (subseq m))).vec
  let c_det : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 (CFC.sqrt SigmaLim).vec
  have hsqrt_conv : Tendsto (fun m ↦ CFC.sqrt (SigmaSeq (subseq m))) atTop
      (𝓝 (CFC.sqrt SigmaLim)) := by
    have hev_psd : ∀ᶠ m in atTop, (SigmaSeq (subseq m)).PosSemidef := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      obtain ⟨hSm, hmin, _⟩ := hS_mom (subseq m) (le_trans hm (hsub.id_le m))
      exact (hSm.posDef_iff_minEigenvalue_pos.mpr (lt_of_lt_of_le hbSigma hmin)).posSemidef
    exact (Matrix.continuousOn_cfc_sqrt SigmaLim hSigLim.posSemidef).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hSigConv, hev_psd⟩)
  have hW_vec_conv : Tendsto (fun m ↦ WithLp.toLp 2 (CFC.sqrt (SigmaSeq (subseq m))).vec) atTop
      (𝓝 c_det) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun p ↦ (continuous_apply_apply p.2 p.1).continuousAt.tendsto.comp
        hsqrt_conv)
  have hWc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P (subseq m)).real {ω | ε ≤ dist (W_det m ω) c_det}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_iff_dist_tendsto_zero.mp hW_vec_conv).eventually
      (gt_mem_nhds hε)] with m hm
    have hemp : {ω : Ω | ε ≤ dist (W_det m ω) c_det} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hm
    simp [hemp]
  let mulOp : EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι) → EuclideanSpace ℝ ι :=
    fun p ↦ (Matrix.of fun i j ↦ p.2 (j, i)).toEuclideanLin p.1
  have hmul_cont : Continuous mulOp :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      change Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (ι × ι) ↦
        ∑ j : ι, p.2 (j, i) * p.1 j
      exact continuous_finsetSum _ fun j _ ↦
        ((continuous_apply (j, i)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).mul
          ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)))
  have hcomp := hStdCLT.continuous_comp_prodMk_of_tendsto_measure_dist_ge hmul_cont
    (fun _ ↦ aemeasurable_const) hWc
  have hlim_eq : (fun z : EuclideanSpace ℝ ι ↦ mulOp (id z, c_det)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SigmaLim) := by
    funext z; ext i
    have hmat : (Matrix.of fun i' j' ↦ c_det (j', i')) = CFC.sqrt SigmaLim := by ext _ _; rfl
    simp [mulOp, hmat, toEuclideanCLM_apply]
  rw [hlim_eq] at hcomp
  refine hcomp.congr (fun m ↦ Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
  rcases Nat.eq_zero_or_pos (subseq m) with h0 | hpos
  · have hstack0 : stackedScoreSum P g gJac β₀ γ₀ (subseq m) ω = 0 := by
      ext idx; rw [h0]; change _ * ∑ t ∈ Finset.Icc 1 0, _ = 0; simp
    simp [mulOp, hstack0]
  · obtain ⟨hSm, hmin, _⟩ := hS_mom (subseq m) hpos
    have hpd : (SigmaSeq (subseq m)).PosDef :=
      hSm.posDef_iff_minEigenvalue_pos.mpr (lt_of_lt_of_le hbSigma hmin)
    have hsq_mul : CFC.sqrt (SigmaSeq (subseq m)) * CFC.sqrt (SigmaSeq (subseq m)) =
        SigmaSeq (subseq m) := CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hpd.posSemidef)
    have hsq_unit : IsUnit (CFC.sqrt (SigmaSeq (subseq m))).det :=
      isUnit_of_mul_isUnit_left (by rw [← Matrix.det_mul, hsq_mul]; exact hpd.det_pos.ne'.isUnit)
    have hinv_mul := Matrix.mul_nonsing_inv _ hsq_unit
    have hmat : (Matrix.of fun i' j' ↦ (W_det m ω) (j', i')) = CFC.sqrt (SigmaSeq (subseq m)) := by
      ext _ _; rfl
    change (Matrix.of fun i' j' ↦ (W_det m ω) (j', i')).toEuclideanLin
        ((CFC.sqrt (SigmaSeq (subseq m)))⁻¹.toEuclideanLin
          (stackedScoreSum P g gJac β₀ γ₀ (subseq m) ω)) = _
    rw [hmat, ← LinearMap.comp_apply, ← toLpLin_mul_same, hinv_mul, toLpLin_one,
      LinearMap.id_apply]

/-- Coordinatewise convergence in probability to a constant vector in `EuclideanSpace ℝ ι` implies
Euclidean-distance convergence in probability. -/
theorem tendsto_measureReal_dist_toLp_of_coord {ι : Type*} [Fintype ι]
    {P_seq : ℕ → Measure Ω} [∀ m, IsFiniteMeasure (P_seq m)]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι}
    (hcoord : ∀ idx ε, 0 < ε → Tendsto (fun m ↦ (P_seq m).real {ω | ε ≤ |X m ω idx - c idx|})
      atTop (𝓝 0)) :
    ∀ ε, 0 < ε → Tendsto (fun m ↦ (P_seq m).real {ω | ε ≤ dist (X m ω) c}) atTop (𝓝 0) := by
  intro ε hε
  let c_card : ℝ := Real.sqrt (Fintype.card ι : ℝ) + 1
  let δ := ε / c_card
  have hc_pos : 0 < c_card := by positivity
  have hδ_pos : 0 < δ := div_pos hε hc_pos
  have hsub_u (m : ℕ) :
      {ω : Ω | ε ≤ dist (X m ω) c} ⊆ ⋃ idx : ι, {ω : Ω | δ ≤ |X m ω idx - c idx|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hlt
    have hnorm_sq : ‖X m ω - c‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine (Finset.sum_le_sum fun idx _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlt idx).le 2
    have hnorm_le : ‖X m ω - c‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * δ := by
      have h1 := Real.sqrt_le_sqrt hnorm_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq hδ_pos.le] at h1
    have hnorm_lt : ‖X m ω - c‖ < ε := lt_of_le_of_lt hnorm_le (calc
      Real.sqrt (Fintype.card ι : ℝ) * δ < c_card * δ :=
        mul_lt_mul_of_pos_right (by dsimp [c_card]; linarith) hδ_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne')
    exact not_le_of_gt (dist_eq_norm (X m ω) c ▸ hnorm_lt) hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun m ↦ (measureReal_mono (hsub_u m)).trans (measureReal_iUnion_fintype_le _)) ?_
  simpa only [Finset.sum_const, nsmul_zero] using
    tendsto_finsetSum (Finset.univ : Finset ι) fun idx _ ↦ hcoord idx δ hδ_pos

end SubsequenceSVDInfra

end Papers.arxiv_2507_01167
