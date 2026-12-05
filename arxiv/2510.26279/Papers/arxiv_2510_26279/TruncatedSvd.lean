module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import PaperLib.InformationTheory.MimoCapacity.Waterfilling
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2510_26279.AdmmDecomposition
public import Papers.arxiv_2510_26279.ChannelModel

import PaperLib.NumericalAnalysis.LinearAlgebra.FrobeniusSVD
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2510_26279.SingularValueLogDet
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Truncated SVD and Rank-Free Fixed-Phase Water-Filling Precoding

This module formalizes under standard Lean axioms Section III-B, Eq. (7) of Fuying
Li, Yajun Wang, Zhuxian Lian, and Wen Chen, *"Efficient Spectral Efficiency Maximization Design for
IRS-aided MIMO Systems"* (`arXiv:2510.26279v1`), establishing the constructive rank-$M_s$ truncated
singular value decomposition (`\mathbf{H}\mathbf{V} = \mathbf{U}\boldsymbol{\Lambda}` with exact
top-$M_s$ singular-value matching and `\mathbf{H} = \mathbf{U}\boldsymbol{\Lambda}\mathbf{V}^H`
when `\mathrm{rank}(\mathbf{H}) \le M_s`), the canonical water-filling precoder construction, and
unconditional rank-free global optimality over all precoders `\|\mathbf{G}\|_F^2 \le M_s`.

## Main declarations

* `Papers.arxiv_2510_26279.exists_rankMsTruncatedSvd`,
  `Papers.arxiv_2510_26279.exists_truncatedSvd`,
  `Papers.arxiv_2510_26279.truncatedLeftFactor`,
  `Papers.arxiv_2510_26279.truncatedRightFactor`,
  `Papers.arxiv_2510_26279.truncatedSingularValues`,
  `Papers.arxiv_2510_26279.truncatedSvd_mul_right`,
  `Papers.arxiv_2510_26279.truncatedSingularValues_eq_singularValues`,
  `Papers.arxiv_2510_26279.truncatedSvd_eq_of_rank_le` — constructive rank-$M_s$ truncated SVD
  with exact singular-value identification
  `\sigma_j = (\mathrm{toEuclideanLin}\,\mathbf{H}).\mathrm{singularValues}\,j`.
* `Papers.arxiv_2510_26279.fixedPhaseWaterFillPower`,
  `Papers.arxiv_2510_26279.isWaterFillingPower_fixedPhaseWaterFillPower`,
  `Papers.arxiv_2510_26279.fixedPhaseWaterFillPower_eq_waterfillPower`,
  `Papers.arxiv_2510_26279.fixedPhaseOptimalPrecoder`,
  `Papers.arxiv_2510_26279.isTransmitPowerFeasible_fixedPhaseOptimalPrecoder` — Eq. (7)
  water-filling power selector bridged to `InformationTheory.waterfillPower` and transmit-power
  feasibility of `\mathbf{G}^* = \mathbf{V}\boldsymbol{A}^{1/2}`.
* `Papers.arxiv_2510_26279.effectiveChannel_mul_svdPrecoder_outer_of_mul_right`,
  `Papers.arxiv_2510_26279.spectralEfficiency_svdPrecoder_eq_waterfillCapacity_of_mul_right`,
  `Papers.arxiv_2510_26279.spectralEfficiency_fixedPhaseOptimalPrecoder_eq_waterfillCapacity`,
  `Papers.arxiv_2510_26279.fixedPhaseOptimalPrecoder_maximizes_spectralEfficiency` — rank-free
  outer-product and capacity bridge, and global fixed-phase spectral-efficiency optimality of
  `fixedPhaseOptimalPrecoder` without any rank restriction `\mathrm{rank}(\mathbf{H}) \le M_s`.

## Source correspondence

* `SE.tex`, Section III-B, Eq. (7):
  `Papers.arxiv_2510_26279.exists_rankMsTruncatedSvd`,
  `Papers.arxiv_2510_26279.exists_truncatedSvd`,
  `Papers.arxiv_2510_26279.truncatedSvd_mul_right`,
  `Papers.arxiv_2510_26279.truncatedSingularValues_eq_singularValues`,
  `Papers.arxiv_2510_26279.fixedPhaseWaterFillPower`,
  `Papers.arxiv_2510_26279.fixedPhaseWaterFillPower_eq_waterfillPower`,
  `Papers.arxiv_2510_26279.fixedPhaseOptimalPrecoder`,
  `Papers.arxiv_2510_26279.spectralEfficiency_fixedPhaseOptimalPrecoder_eq_waterfillCapacity`,
  `Papers.arxiv_2510_26279.fixedPhaseOptimalPrecoder_maximizes_spectralEfficiency`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_26279

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### Truncated SVD Construction and Singular-Value Identification -/

section TruncatedSvd

private def finCastAdd {m n : ℕ} (h : m ≤ n) (i : Fin (n - m)) : Fin n :=
  ⟨m + i.val, by omega⟩

private lemma fin_sum_split {M : Type*} [AddCommMonoid M] {n m : ℕ} (h : m ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i =
      (∑ i : Fin m, f (Fin.castLE h i)) + (∑ i : Fin (n - m), f (finCastAdd h i)) := by
  have h1 : (∑ i : Fin n, f i) = ∑ i : Fin (m + (n - m)), f (Fin.cast (by omega) i) :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [h1, Fin.sum_univ_add]; congr 1

private def zeroPadMatrix {Mr Mt N : ℕ} (H : Matrix (Fin Mr) (Fin Mt) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.val < Mr then if hj : j.val < Mt then H ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

private def zeroPadIsometry {m N : ℕ} (h : m ≤ N) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun x := WithLp.toLp 2 (fun i : Fin N ↦ if hi : i.val < m then x.ofLp ⟨i.val, hi⟩ else 0)
  map_add' x y := by
    apply PiLp.ext; intro i
    by_cases hi : i.val < m <;> simp [hi]
  map_smul' c x := by
    apply PiLp.ext; intro i
    by_cases hi : i.val < m <;> simp [hi]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin N,
        ‖(if hi : i.val < m then x.ofLp ⟨i.val, hi⟩ else 0)‖ ^ 2) =
      ∑ i : Fin m, ‖x.ofLp i‖ ^ 2
    rw [fin_sum_split h]
    have hhead :
        (∑ i : Fin m,
          ‖(if hi : (Fin.castLE h i).val < m then x.ofLp ⟨(Fin.castLE h i).val, hi⟩
            else 0)‖ ^ 2) =
        ∑ i : Fin m, ‖x.ofLp i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    have htail :
        (∑ i : Fin (N - m),
          ‖(if hi : (finCastAdd h i).val < m then x.ofLp ⟨(finCastAdd h i).val, hi⟩
            else 0)‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hnot : ¬ (finCastAdd h i).val < m := by simp [finCastAdd]
        simp [hnot]
    rw [hhead, htail, add_zero]

private lemma zeroPadIsometry_apply {m N : ℕ} (h : m ≤ N) (x : EuclideanSpace ℂ (Fin m))
    (i : Fin N) :
    (zeroPadIsometry h x).ofLp i = if hi : i.val < m then x.ofLp ⟨i.val, hi⟩ else 0 :=
  rfl

private def truncProj {m N : ℕ} (h : m ≤ N) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun y := WithLp.toLp 2 (fun j : Fin m ↦ y.ofLp (Fin.castLE h j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma truncProj_apply {m N : ℕ} (h : m ≤ N) (y : EuclideanSpace ℂ (Fin N)) (j : Fin m) :
    (truncProj h y).ofLp j = y.ofLp (Fin.castLE h j) :=
  rfl

private lemma adjoint_zeroPadIsometry {m N : ℕ} (h : m ≤ N) :
    LinearMap.adjoint (zeroPadIsometry h).toLinearMap = truncProj h := by
  symm
  refine (LinearMap.eq_adjoint_iff (truncProj h) (zeroPadIsometry h).toLinearMap).mpr fun x y ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply,
    LinearIsometry.coe_toLinearMap, zeroPadIsometry_apply, truncProj_apply]
  rw [fin_sum_split h]
  have hhead :
      (∑ i : Fin m,
        (if hi : (Fin.castLE h i).val < m then y.ofLp ⟨(Fin.castLE h i).val, hi⟩ else 0) *
          starRingEnd ℂ (x.ofLp (Fin.castLE h i))) =
      ∑ i : Fin m, y.ofLp i * starRingEnd ℂ (x.ofLp (Fin.castLE h i)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  have htail :
      (∑ i : Fin (N - m),
        (if hi : (finCastAdd h i).val < m then y.ofLp ⟨(finCastAdd h i).val, hi⟩ else 0) *
          starRingEnd ℂ (x.ofLp (finCastAdd h i))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hnot : ¬ (finCastAdd h i).val < m := by simp [finCastAdd]
      simp [hnot]
  rw [hhead, htail, add_zero]

private lemma singularValues_zeroPadMatrix {Mr Mt N : ℕ} (hMr : Mr ≤ N) (hMt : Mt ≤ N)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) :
    (Matrix.toEuclideanLin (zeroPadMatrix (N := N) H)).singularValues =
      (Matrix.toEuclideanLin H).singularValues := by
  have hcomp :
      Matrix.toEuclideanLin (zeroPadMatrix (N := N) H) =
        (zeroPadIsometry hMr).toLinearMap ∘ₗ Matrix.toEuclideanLin H ∘ₗ
          LinearMap.adjoint (zeroPadIsometry hMt).toLinearMap := by
    rw [adjoint_zeroPadIsometry hMt]
    refine LinearMap.ext fun y ↦ PiLp.ext fun i ↦ ?_
    change ((Matrix.toLpLin 2 2 (zeroPadMatrix (N := N) H)) y).ofLp i =
      ((zeroPadIsometry hMr) ((Matrix.toLpLin 2 2 H) (truncProj hMt y))).ofLp i
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, zeroPadIsometry_apply]
    by_cases hi : i.val < Mr
    · simp only [hi, ↓reduceDIte, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct, truncProj_apply]
      rw [fin_sum_split hMt]
      have hhead :
          (∑ j : Fin Mt, zeroPadMatrix (N := N) H i (Fin.castLE hMt j) *
            y.ofLp (Fin.castLE hMt j)) =
          ∑ j : Fin Mt, H ⟨i.val, hi⟩ j * y.ofLp (Fin.castLE hMt j) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [zeroPadMatrix, hi, j.isLt]
      have htail :
          (∑ j : Fin (N - Mt), zeroPadMatrix (N := N) H i (finCastAdd hMt j) *
            y.ofLp (finCastAdd hMt j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hnot : ¬ (finCastAdd hMt j).val < Mt := by simp [finCastAdd]
          simp [zeroPadMatrix, hi, hnot]
      rw [hhead, htail, add_zero]
    · simp only [hi, ↓reduceDIte, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [zeroPadMatrix, hi]
  rw [hcomp, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_adjoint_linearIsometry]

private lemma unitary_svd_col_action {n : ℕ}
    (M A B : Matrix (Fin n) (Fin n) ℂ) (σ : Fin n → ℝ)
    (hM : M = A * Matrix.diagonal (fun m ↦ (σ m : ℂ)) * B)
    (hB : B * Bᴴ = 1) (k : Fin n) :
    M *ᵥ (fun j : Fin n ↦ Bᴴ j k) = (σ k : ℂ) • (fun i : Fin n ↦ A i k) := by
  have h1 : B *ᵥ (fun j : Fin n ↦ Bᴴ j k) = Pi.single k (1 : ℂ) := by
    ext i
    have hij : (B * Bᴴ) i k = (1 : Matrix (Fin n) (Fin n) ℂ) i k := congrFun (congrFun hB i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    simpa only [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
  have h2 : Matrix.diagonal (fun m ↦ (σ m : ℂ)) *ᵥ Pi.single k (1 : ℂ) =
      (σ k : ℂ) • Pi.single k (1 : ℂ) := by
    ext i; by_cases hik : i = k <;> simp [hik]
  have h3 : A *ᵥ Pi.single k (1 : ℂ) = fun i : Fin n ↦ A i k := by
    ext i; simp [Matrix.mulVec_single]
  rw [hM, ← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul, h3]

private lemma orthonormal_cols_of_unitary {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ * A = 1) :
    Orthonormal ℂ (fun k : Fin n ↦ WithLp.toLp 2 (fun i : Fin n ↦ A i k)) := by
  rw [orthonormal_iff_ite]; intro a b
  have hab : (Aᴴ * A) a b = (1 : Matrix (Fin n) (Fin n) ℂ) a b := congrFun (congrFun hA a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at hab
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.conjTranspose_apply,
    RCLike.star_def] at hab ⊢
  exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans hab

private lemma orthonormal_truncated_slice {N m k : ℕ} (hmN : m ≤ N) (hkN : k ≤ N)
    (col : Fin N → Fin N → ℂ)
    (hOrth : Orthonormal ℂ (fun p : Fin N ↦ WithLp.toLp 2 (col p)))
    (hZero : ∀ a : Fin k, ∀ i : Fin (N - m), col (Fin.castLE hkN a) (finCastAdd hmN i) = 0) :
    Orthonormal ℂ
      (fun a : Fin k ↦
        WithLp.toLp 2 (fun i : Fin m ↦ col (Fin.castLE hkN a) (Fin.castLE hmN i))) := by
  rw [orthonormal_iff_ite]; intro a b
  have horig := (orthonormal_iff_ite.mp hOrth) (Fin.castLE hkN a) (Fin.castLE hkN b)
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.ext_iff, Fin.val_castLE] at horig ⊢
  rw [fin_sum_split hmN] at horig
  have htail :
      (∑ i : Fin (N - m), col (Fin.castLE hkN b) (finCastAdd hmN i) *
        starRingEnd ℂ (col (Fin.castLE hkN a) (finCastAdd hmN i))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hZero a i, map_zero, mul_zero]
  rwa [htail, add_zero] at horig

private lemma extend_orthonormal_columns {m k : ℕ} (hk : k ≤ m)
    (u : Fin k → EuclideanSpace ℂ (Fin m)) (hu : Orthonormal ℂ u) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ,
      Uᴴ * U = 1 ∧ ∀ (j : Fin k) (i : Fin m), U i (Fin.castLE hk j) = (u j).ofLp i := by
  let s : Set (Fin m) := { i : Fin m | i.val < k }
  let uExt : Fin m → EuclideanSpace ℂ (Fin m) :=
    fun i ↦ if hi : i.val < k then u ⟨i.val, hi⟩ else 0
  have huExt : Orthonormal ℂ (s.domRestrict uExt) := by
    rw [orthonormal_iff_ite]; intro a b
    have ha : a.1.val < k := a.2; have hb : b.1.val < k := b.2
    simp only [Set.domRestrict_apply, uExt, ha, ↓reduceDIte, hb]
    have hij := (orthonormal_iff_ite.mp hu) ⟨a.1.val, ha⟩ ⟨b.1.val, hb⟩
    have heq : (⟨a.1.val, ha⟩ : Fin k) = ⟨b.1.val, hb⟩ ↔ a = b := by
      simp [Fin.ext_iff, Subtype.ext_iff]
    simpa only [heq] using hij
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = Fintype.card (Fin m) := by simp
  obtain ⟨b, hb⟩ := huExt.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨Matrix.of fun i j ↦ (b j).ofLp i, ?_, fun j i ↦ ?_⟩
  · ext p q
    have hpq := (orthonormal_iff_ite.mp b.orthonormal) p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, RCLike.star_def] at hpq ⊢
    exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans hpq
  · have hbj := hb (Fin.castLE hk j) j.isLt
    simp only [Matrix.of_apply, hbj, uExt, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]

private lemma support_prefix_iff {N : ℕ} {σsq : Fin N → ℝ}
    (hσ_nonneg : ∀ k : Fin N, 0 ≤ σsq k) (hσ_anti : Antitone σsq) :
    let S : Finset (Fin N) := Finset.univ.filter (fun k ↦ σsq k ≠ 0)
    ∀ k : Fin N, k ∈ S ↔ k.val < S.card := by
  intro S
  have hdown : ∀ a b : Fin N, a ∈ S → b ≤ a → b ∈ S := by
    intro a b ha hba; rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ b,
      (lt_of_lt_of_le (lt_of_le_of_ne (hσ_nonneg a) (Ne.symm ha.2)) (hσ_anti hba)).ne'⟩
  have hsub : S = Finset.univ.filter (fun k : Fin N ↦ k.val < S.card) := by
    by_contra hne
    have hex : ∃ k : Fin N, k ∈ S ∧ S.card ≤ k.val := by
      by_contra hno; push Not at hno
      have hsub1 : S ⊆ Finset.univ.filter (fun k : Fin N ↦ k.val < S.card) :=
        fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hno k hk⟩
      have hcard_eq : (Finset.univ.filter (fun k : Fin N ↦ k.val < S.card)).card ≤ S.card := by
        have hSN : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
        have hmap : Finset.univ.filter (fun k : Fin N ↦ k.val < S.card) =
            (Finset.univ : Finset (Fin S.card)).image (Fin.castLE hSN) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.ext_iff, Fin.val_castLE]
          exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
        rw [hmap]; exact (Finset.card_image_le).trans (by simp)
      exact hne (Finset.eq_of_subset_of_card_le hsub1 hcard_eq)
    obtain ⟨k, hk, hle⟩ := hex
    have hsub2 : Finset.univ.filter (fun j : Fin N ↦ j.val ≤ k.val) ⊆ S :=
      fun j hj ↦ hdown k j hk (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2)
    have hk1 : k.val + 1 ≤ S.card := by
      have hkN : k.val + 1 ≤ N := k.isLt
      have hmap :
          (Finset.univ : Finset (Fin (k.val + 1))).image (Fin.castLE hkN) ⊆
            Finset.univ.filter (fun j : Fin N ↦ j.val ≤ k.val) := by
        rintro j hj; rw [Finset.mem_image] at hj; obtain ⟨x, _, rfl⟩ := hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp x.isLt⟩
      have hcard1 : k.val + 1 ≤ (Finset.univ.filter (fun j : Fin N ↦ j.val ≤ k.val)).card := by
        simpa [Finset.card_image_of_injective _ (Fin.castLE_injective hkN)] using
          Finset.card_le_card hmap
      exact hcard1.trans (Finset.card_le_card hsub2)
    omega
  intro k; nth_rw 1 [hsub]; simp

/-- Rank-`M_s` truncated singular value decomposition for any matrix
`\mathbf{H} \in \mathbb{C}^{M_r \times M_t}` with `M_s \le M_r` and `M_s \le M_t`:
produces semi-unitary matrices `\mathbf{U} \in \mathbb{C}^{M_r \times M_s}` and
`\mathbf{V} \in \mathbb{C}^{M_t \times M_s}` with `\mathbf{U}^{\mathrm{H}}\mathbf{U} =
\mathbf{I}_{M_s}` and `\mathbf{V}^{\mathrm{H}}\mathbf{V} = \mathbf{I}_{M_s}`, together with
descending nonnegative singular values `\sigma_0 \ge \dots \ge \sigma_{M_s - 1} \ge 0` matching
`(Matrix.toEuclideanLin H).singularValues` on `Fin M_s`, such that
`\mathbf{H}\mathbf{V} = \mathbf{U}\mathrm{diag}(\sigma)` unconditionally and
`\mathbf{H} = \mathbf{U}\mathrm{diag}(\sigma)\mathbf{V}^{\mathrm{H}}` whenever
`\mathrm{rank}(\mathbf{H}) \le M_s`. -/
theorem exists_rankMsTruncatedSvd {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    ∃ (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ) (σ : Fin Ms → ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧
      H * V = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) ∧
      (∀ j : Fin Ms, σ j = (Matrix.toEuclideanLin H).singularValues j) ∧
      (H.rank ≤ Ms → H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ) := by
  let N : ℕ := max Mr Mt
  have hMrN : Mr ≤ N := le_max_left Mr Mt
  have hMtN : Mt ≤ N := le_max_right Mr Mt
  let Hsq : Matrix (Fin N) (Fin N) ℂ := zeroPadMatrix (N := N) H
  obtain ⟨Usq, Vsq, hHsq⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Hsq
  let Um : Matrix (Fin N) (Fin N) ℂ := Usq
  let Vm : Matrix (Fin N) (Fin N) ℂ := Vsq
  have hUsqL : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp Usq.2
  have hVsqR : Vm * Vmᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp Vsq.2
  let σsq : Fin N → ℝ := fun k ↦ (Matrix.toEuclideanLin Hsq).singularValues k
  have hσ_nonneg : ∀ k : Fin N, 0 ≤ σsq k :=
    fun k ↦ LinearMap.singularValues_nonneg (Matrix.toEuclideanLin Hsq) k
  have hσ_anti : Antitone σsq :=
    fun a b hab ↦ LinearMap.singularValues_antitone (Matrix.toEuclideanLin Hsq) hab
  have hSV_eq : (Matrix.toEuclideanLin Hsq).singularValues =
      (Matrix.toEuclideanLin H).singularValues :=
    singularValues_zeroPadMatrix hMrN hMtN H
  have hHsq_eq : Hsq = Um * Matrix.diagonal (fun m ↦ (σsq m : ℂ)) * Vm := hHsq
  let colU : Fin N → Fin N → ℂ := fun k i ↦ Um i k
  let colV : Fin N → Fin N → ℂ := fun k j ↦ Vmᴴ j k
  have hHsq_colV : ∀ k : Fin N, Hsq *ᵥ colV k = (σsq k : ℂ) • colU k :=
    unitary_svd_col_action Hsq Um Vm σsq hHsq_eq hVsqR
  have hHsqH_colU : ∀ k : Fin N, Hsqᴴ *ᵥ colU k = (σsq k : ℂ) • colV k := by
    have hD : (Matrix.diagonal (fun m : Fin N ↦ (σsq m : ℂ)))ᴴ =
        Matrix.diagonal (fun m : Fin N ↦ (σsq m : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
    have hHsqH : Hsqᴴ = Vmᴴ * Matrix.diagonal (fun m ↦ (σsq m : ℂ)) * Umᴴ := by
      rw [hHsq_eq]; simp only [Matrix.conjTranspose_mul, hD, Matrix.mul_assoc]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      unitary_svd_col_action Hsqᴴ Vmᴴ Umᴴ σsq hHsqH (by simpa using hUsqL)
  let S : Finset (Fin N) := Finset.univ.filter (fun k ↦ σsq k ≠ 0)
  have hColU_orth := orthonormal_cols_of_unitary Um hUsqL
  have hColV_orth : Orthonormal ℂ (fun k : Fin N ↦ WithLp.toLp 2 (colV k)) :=
    orthonormal_cols_of_unitary Vmᴴ (by simpa using hVsqR)
  have hcolU_zero : ∀ k ∈ S, ∀ i : Fin N, Mr ≤ i.val → colU k i = 0 := by
    intro k hk i hi
    have hne : (σsq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hk).2
    have hzero : (Hsq *ᵥ colV k) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Hsq, zeroPadMatrix, not_lt.mpr hi]
    have hi_eq := congrFun (hHsq_colV k) i
    simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
    exact (mul_eq_zero.mp (hi_eq.symm.trans hzero)).resolve_left hne
  have hcolV_zero : ∀ k ∈ S, ∀ j : Fin N, Mt ≤ j.val → colV k j = 0 := by
    intro k hk j hj
    have hne : (σsq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hk).2
    have hzero : (Hsqᴴ *ᵥ colU k) j = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [Hsq, zeroPadMatrix, not_lt.mpr hj]
    have hj_eq := congrFun (hHsqH_colU k) j
    simp only [Pi.smul_apply, smul_eq_mul] at hj_eq
    exact (mul_eq_zero.mp (hj_eq.symm.trans hzero)).resolve_left hne
  have hH_mul_colV : ∀ k : Fin N,
      H *ᵥ (fun j : Fin Mt ↦ colV k (Fin.castLE hMtN j)) =
        (σsq k : ℂ) • (fun i : Fin Mr ↦ colU k (Fin.castLE hMrN i)) := by
    intro k; ext i
    have hi_eq := congrFun (hHsq_colV k) (Fin.castLE hMrN i)
    simp only [Pi.smul_apply, smul_eq_mul] at hi_eq ⊢
    rw [← hi_eq]; simp only [Matrix.mulVec, dotProduct]; rw [fin_sum_split hMtN]
    have hhead :
        (∑ j : Fin Mt, Hsq (Fin.castLE hMrN i) (Fin.castLE hMtN j) * colV k (Fin.castLE hMtN j)) =
          ∑ j : Fin Mt, H i j * colV k (Fin.castLE hMtN j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Hsq, zeroPadMatrix, i.isLt, j.isLt]
    have htail :
        (∑ j : Fin (N - Mt),
          Hsq (Fin.castLE hMrN i) (finCastAdd hMtN j) * colV k (finCastAdd hMtN j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hnot : ¬ (finCastAdd hMtN j).val < Mt := by simp [finCastAdd]
        simp [Hsq, zeroPadMatrix, hnot]
    rw [hhead, htail, add_zero]
  have hS_iff : ∀ k : Fin N, k ∈ S ↔ k.val < S.card :=
    support_prefix_iff hσ_nonneg hσ_anti
  have hSN : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hH_expand : ∀ (a : Fin Mr) (b : Fin Mt),
      H a b =
        ∑ k : Fin S.card,
          colU (Fin.castLE hSN k) (Fin.castLE hMrN a) *
            (σsq (Fin.castLE hSN k) : ℂ) *
            star (colV (Fin.castLE hSN k) (Fin.castLE hMtN b)) := by
    intro a b
    have hab_Hsq : H a b = Hsq (Fin.castLE hMrN a) (Fin.castLE hMtN b) := by
      simp [Hsq, zeroPadMatrix, a.isLt, b.isLt]
    rw [hab_Hsq, hHsq_eq, Matrix.mul_apply, fin_sum_split hSN]
    have hhead :
        (∑ k : Fin S.card,
          (Um * Matrix.diagonal (fun m ↦ (σsq m : ℂ))) (Fin.castLE hMrN a) (Fin.castLE hSN k) *
            Vm (Fin.castLE hSN k) (Fin.castLE hMtN b)) =
        ∑ k : Fin S.card,
          colU (Fin.castLE hSN k) (Fin.castLE hMrN a) *
            (σsq (Fin.castLE hSN k) : ℂ) *
            star (colV (Fin.castLE hSN k) (Fin.castLE hMtN b)) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mul_diagonal, colU, colV]
    have htail :
        (∑ k : Fin (N - S.card),
          (Um * Matrix.diagonal (fun m ↦ (σsq m : ℂ))) (Fin.castLE hMrN a) (finCastAdd hSN k) *
            Vm (finCastAdd hSN k) (Fin.castLE hMtN b)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnotS : finCastAdd hSN k ∉ S := by rw [hS_iff]; simp [finCastAdd]
      have hσ0 : σsq (finCastAdd hSN k) = 0 :=
        by_contra fun hne ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [Matrix.mul_diagonal, hσ0]
    rw [hhead, htail, add_zero]
  let k0 : ℕ := min S.card Ms
  have hk0S : k0 ≤ S.card := min_le_left S.card Ms
  have hk0Ms : k0 ≤ Ms := min_le_right S.card Ms
  have hk0N : k0 ≤ N := hk0S.trans hSN
  let u0 : Fin k0 → EuclideanSpace ℂ (Fin Mr) :=
    fun a ↦ WithLp.toLp 2 (fun i ↦ colU (Fin.castLE hk0N a) (Fin.castLE hMrN i))
  let v0 : Fin k0 → EuclideanSpace ℂ (Fin Mt) :=
    fun a ↦ WithLp.toLp 2 (fun j ↦ colV (Fin.castLE hk0N a) (Fin.castLE hMtN j))
  have hu0_orth : Orthonormal ℂ u0 :=
    orthonormal_truncated_slice hMrN hk0N colU hColU_orth fun a i ↦
      hcolU_zero _ ((hS_iff _).mpr (lt_of_lt_of_le a.isLt hk0S)) _ (by simp [finCastAdd])
  have hv0_orth : Orthonormal ℂ v0 :=
    orthonormal_truncated_slice hMtN hk0N colV hColV_orth fun a j ↦
      hcolV_zero _ ((hS_iff _).mpr (lt_of_lt_of_le a.isLt hk0S)) _ (by simp [finCastAdd])
  obtain ⟨Ufull, hUfull, hUext⟩ := extend_orthonormal_columns (hk0Ms.trans hMr) u0 hu0_orth
  obtain ⟨Vfull, hVfull, hVext⟩ := extend_orthonormal_columns (hk0Ms.trans hMt) v0 hv0_orth
  let U : Matrix (Fin Mr) (Fin Ms) ℂ := Matrix.of fun i j ↦ Ufull i (Fin.castLE hMr j)
  let V : Matrix (Fin Mt) (Fin Ms) ℂ := Matrix.of fun i j ↦ Vfull i (Fin.castLE hMt j)
  let σ : Fin Ms → ℝ :=
    fun j ↦ if hj : j.val < k0 then σsq (Fin.castLE hk0N ⟨j.val, hj⟩) else 0
  have hU_unit : Uᴴ * U = 1 := by
    ext p q
    have hpq := congrFun (congrFun hUfull (Fin.castLE hMr p)) (Fin.castLE hMr q)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.ext_iff, Fin.val_castLE] at hpq
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.ext_iff] using hpq
  have hV_unit : Vᴴ * V = 1 := by
    ext p q
    have hpq := congrFun (congrFun hVfull (Fin.castLE hMt p)) (Fin.castLE hMt q)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.ext_iff, Fin.val_castLE] at hpq
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.ext_iff] using hpq
  have hσ_nonneg' : ∀ j : Fin Ms, 0 ≤ σ j := fun j ↦ by
    dsimp [σ]; split_ifs; exacts [hσ_nonneg _, le_rfl]
  have hσ_anti' : Antitone σ := by
    intro a b hab; dsimp [σ]
    by_cases hb : b.val < k0
    · have ha : a.val < k0 := lt_of_le_of_lt hab hb
      simp only [ha, ↓reduceDIte, hb]; exact hσ_anti hab
    · simp only [hb, ↓reduceDIte]; split_ifs; exacts [hσ_nonneg _, le_rfl]
  have hU_col : ∀ (a : Fin k0) (i : Fin Mr),
      U i (Fin.castLE hk0Ms a) = colU (Fin.castLE hk0N a) (Fin.castLE hMrN i) := by
    intro a i; dsimp [U]
    rw [show Fin.castLE hMr (Fin.castLE hk0Ms a) = Fin.castLE (hk0Ms.trans hMr) a from
      Fin.ext rfl, hUext a i]
  have hV_col : ∀ (a : Fin k0) (j : Fin Mt),
      V j (Fin.castLE hk0Ms a) = colV (Fin.castLE hk0N a) (Fin.castLE hMtN j) := by
    intro a j; dsimp [V]
    rw [show Fin.castLE hMt (Fin.castLE hk0Ms a) = Fin.castLE (hk0Ms.trans hMt) a from
      Fin.ext rfl, hVext a j]
  have hHV_eq : H * V = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) := by
    ext i m
    by_cases hm : m.val < k0
    · have hm_eq : Fin.castLE hk0Ms ⟨m.val, hm⟩ = m := Fin.ext rfl
      have hcol_eq : (fun j : Fin Mt ↦ V j m) =
          fun j : Fin Mt ↦ colV (Fin.castLE hk0N ⟨m.val, hm⟩) (Fin.castLE hMtN j) := by
        ext j; simpa only [hm_eq] using hV_col ⟨m.val, hm⟩ j
      have hmulv : (H * V) i m = (H *ᵥ (fun j : Fin Mt ↦ V j m)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hmulv, hcol_eq, hH_mul_colV]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
      have hUi : U i m = colU (Fin.castLE hk0N ⟨m.val, hm⟩) (Fin.castLE hMrN i) := by
        simpa only [hm_eq] using hU_col ⟨m.val, hm⟩ i
      have hσm : σ m = σsq (Fin.castLE hk0N ⟨m.val, hm⟩) := by
        dsimp [σ]; simp only [hm, ↓reduceDIte]
      rw [hUi, hσm, mul_comm]
    · have hk0_eq : k0 = S.card := by omega
      have hσm0 : σ m = 0 := by dsimp [σ]; simp only [hm, ↓reduceDIte]
      have hrhs0 : (U * Matrix.diagonal (fun j ↦ (σ j : ℂ))) i m = 0 := by
        simp [Matrix.mul_diagonal, hσm0]
      rw [hrhs0, Matrix.mul_apply]; simp_rw [hH_expand i, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : k.val < k0 := by omega
      have hsum_j :
          (∑ j : Fin Mt,
            colU (Fin.castLE hSN k) (Fin.castLE hMrN i) * (σsq (Fin.castLE hSN k) : ℂ) *
              star (colV (Fin.castLE hSN k) (Fin.castLE hMtN j)) * V j m) =
          colU (Fin.castLE hSN k) (Fin.castLE hMrN i) * (σsq (Fin.castLE hSN k) : ℂ) *
            ((Vᴴ * V) (Fin.castLE hk0Ms ⟨k.val, hk⟩) m) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hVj : star (colV (Fin.castLE hSN k) (Fin.castLE hMtN j)) =
            Vᴴ (Fin.castLE hk0Ms ⟨k.val, hk⟩) j := by
          rw [Matrix.conjTranspose_apply, hV_col ⟨k.val, hk⟩ j]; rfl
        rw [hVj]; ring
      have hne : (Fin.castLE hk0Ms ⟨k.val, hk⟩ : Fin Ms) ≠ m := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      have hVV : (Vᴴ * V) (Fin.castLE hk0Ms ⟨k.val, hk⟩) m = 0 := by
        rw [hV_unit, Matrix.one_apply_ne hne]
      rw [hsum_j, hVV, mul_zero]
  have hσ_sv : ∀ j : Fin Ms, σ j = (Matrix.toEuclideanLin H).singularValues j := by
    intro j
    by_cases hj : j.val < k0
    · simp only [σ, hj, ↓reduceDIte]
      change (Matrix.toEuclideanLin Hsq).singularValues (Fin.castLE hk0N ⟨j.val, hj⟩ : ℕ) = _
      rw [hSV_eq]
      rfl
    · have hjMs : j.val < Ms := j.isLt
      have hk0_lt : k0 ≤ j.val := not_lt.mp hj
      have hk0_eq : k0 = S.card := by
        dsimp [k0] at hk0_lt ⊢
        omega
      have hjN : j.val < N := lt_of_lt_of_le j.isLt (hMr.trans hMrN)
      let jN : Fin N := ⟨j.val, hjN⟩
      have hnotS : jN ∉ S := by
        rw [hS_iff]
        change ¬ j.val < S.card
        omega
      have hσsq0 : σsq jN = 0 :=
        by_contra fun hne ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hsv0 : (Matrix.toEuclideanLin H).singularValues j = 0 := by
        have h1 : (Matrix.toEuclideanLin H).singularValues j = σsq jN := by
          dsimp [σsq, jN]
          rw [← hSV_eq]
        exact h1.trans hσsq0
      simp only [σ, hj, ↓reduceDIte, hsv0]
  refine ⟨U, V, σ, hU_unit, hV_unit, hσ_nonneg', hσ_anti', hHV_eq, hσ_sv, fun hRank ↦ ?_⟩
  have hS_le_Ms : S.card ≤ Ms := by
    let uSE : Fin S.card → EuclideanSpace ℂ (Fin Mr) :=
      fun k ↦ WithLp.toLp 2 (fun i ↦ colU (Fin.castLE hSN k) (Fin.castLE hMrN i))
    have huS_orth : Orthonormal ℂ uSE :=
      orthonormal_truncated_slice hMrN hSN colU hColU_orth fun a i ↦
        hcolU_zero _ ((hS_iff _).mpr a.isLt) _ (by simp [finCastAdd])
    let toFunLin : EuclideanSpace ℂ (Fin Mr) →ₗ[ℂ] (Fin Mr → ℂ) :=
      (WithLp.linearEquiv 2 ℂ (Fin Mr → ℂ)).toLinearMap
    have huS_li : LinearIndependent ℂ (fun k ↦ toFunLin (uSE k)) :=
      huS_orth.linearIndependent.map' toFunLin
        (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℂ (Fin Mr → ℂ)).injective)
    have huS_range :
        Submodule.span ℂ (Set.range (fun k ↦ toFunLin (uSE k))) ≤ LinearMap.range H.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      have hkS : Fin.castLE hSN k ∈ S := (hS_iff _).mpr k.isLt
      have hσne : (σsq (Fin.castLE hSN k) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hkS).2
      refine ⟨(σsq (Fin.castLE hSN k) : ℂ)⁻¹ •
        fun j : Fin Mt ↦ colV (Fin.castLE hSN k) (Fin.castLE hMtN j), ?_⟩
      change H *ᵥ _ = toFunLin (uSE k)
      rw [Matrix.mulVec_smul, hH_mul_colV, smul_smul, inv_mul_cancel₀ hσne, one_smul]; rfl
    have hcard_le : S.card ≤ H.rank := by
      have h1 : S.card =
          Module.finrank ℂ (Submodule.span ℂ (Set.range (fun k ↦ toFunLin (uSE k)))) :=
        ((finrank_span_eq_card huS_li).trans (Fintype.card_fin S.card)).symm
      rw [h1]; exact Submodule.finrank_mono huS_range
    exact hcard_le.trans hRank
  have hk0_eq : k0 = S.card := min_eq_left hS_le_Ms
  ext i j; rw [hH_expand i j, Matrix.mul_apply, fin_sum_split hk0Ms]
  have hhead :
      (∑ m : Fin k0, (U * Matrix.diagonal (fun n ↦ (σ n : ℂ))) i (Fin.castLE hk0Ms m) *
        Vᴴ (Fin.castLE hk0Ms m) j) =
      ∑ k : Fin k0, colU (Fin.castLE hk0N k) (Fin.castLE hMrN i) *
        (σsq (Fin.castLE hk0N k) : ℂ) * star (colV (Fin.castLE hk0N k) (Fin.castLE hMtN j)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hσ_eq : σ (Fin.castLE hk0Ms k) = σsq (Fin.castLE hk0N k) := by
      dsimp [σ]; simp only [k.isLt, ↓reduceDIte]; rfl
    simp [Matrix.mul_diagonal, hU_col k i, hV_col k j, hσ_eq]
  have htail :
      (∑ m : Fin (Ms - k0), (U * Matrix.diagonal (fun n ↦ (σ n : ℂ))) i (finCastAdd hk0Ms m) *
        Vᴴ (finCastAdd hk0Ms m) j) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hnot : ¬ (finCastAdd hk0Ms m).val < k0 := by simp [finCastAdd]
    simp [Matrix.mul_diagonal, σ, hnot]
  rw [hhead, htail, add_zero]
  refine Finset.sum_bij (fun (k : Fin S.card) _ ↦ (⟨k.val, by omega⟩ : Fin k0))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun m _ ↦ ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

/-- Existence of the exact truncated SVD `\mathbf{H} = \mathbf{U}\boldsymbol{\Lambda}
\mathbf{V}^{\mathrm{H}}` whenever `\mathrm{rank}(\mathbf{H}) \le M_s \le \min(M_t, M_r)`. -/
theorem exists_truncatedSvd {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hRank : H.rank ≤ Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    ∃ (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ) (σ : Fin Ms → ℝ),
      H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ ∧
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ j, 0 ≤ σ j) ∧ Antitone σ := by
  obtain ⟨U, V, σ, hU, hV, hσ, hanti, -, -, hEq⟩ := exists_rankMsTruncatedSvd H hMr hMt
  exact ⟨U, V, σ, hEq hRank, hU, hV, hσ, hanti⟩

/-- Selected semi-unitary left factor `\mathbf{U} \in \mathbb{C}^{M_r \times M_s}` from
`exists_rankMsTruncatedSvd`. -/
def truncatedLeftFactor {Mr Mt Ms : ℕ} (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) : Matrix (Fin Mr) (Fin Ms) ℂ :=
  Classical.choose (exists_rankMsTruncatedSvd H hMr hMt)

/-- Selected semi-unitary right factor `\mathbf{V} \in \mathbb{C}^{M_t \times M_s}` from
`exists_rankMsTruncatedSvd`. -/
def truncatedRightFactor {Mr Mt Ms : ℕ} (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) : Matrix (Fin Mt) (Fin Ms) ℂ :=
  Classical.choose (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt))

/-- Selected descending singular values `\sigma : \mathrm{Fin}\, M_s \to \mathbb{R}_{\ge 0}` from
`exists_rankMsTruncatedSvd`. -/
def truncatedSingularValues {Mr Mt Ms : ℕ} (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) : Fin Ms → ℝ :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt)))

/-- Orthonormality of the left factor columns: `\mathbf{U}^{\mathrm{H}}\mathbf{U} =
\mathbf{I}_{M_s}`. -/
theorem truncatedLeftFactor_conjTranspose_mul_self {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    (truncatedLeftFactor H hMr hMt)ᴴ * truncatedLeftFactor H hMr hMt = 1 :=
  (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt)))).1

/-- Orthonormality of the right factor columns: `\mathbf{V}^{\mathrm{H}}\mathbf{V} =
\mathbf{I}_{M_s}`. -/
theorem truncatedRightFactor_conjTranspose_mul_self {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    (truncatedRightFactor H hMr hMt)ᴴ * truncatedRightFactor H hMr hMt = 1 :=
  (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt)))).2.1

/-- Nonnegativity of `truncatedSingularValues`. -/
theorem truncatedSingularValues_nonneg {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (j : Fin Ms) :
    0 ≤ truncatedSingularValues H hMr hMt j :=
  (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt)))).2.2.1 j

/-- Descending ordering of `truncatedSingularValues`. -/
theorem truncatedSingularValues_antitone {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    Antitone (truncatedSingularValues H hMr hMt) :=
  (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt)))).2.2.2.1

/-- Unconditional right-factor truncated-SVD identity
`\mathbf{H}\mathbf{V} = \mathbf{U}\mathrm{diag}(\sigma)` for any
`\mathbf{H} \in \mathbb{C}^{M_r \times M_t}` with `M_s \le \min(M_r, M_t)`. -/
theorem truncatedSvd_mul_right {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    H * truncatedRightFactor H hMr hMt =
      truncatedLeftFactor H hMr hMt *
        Matrix.diagonal (fun j ↦ (truncatedSingularValues H hMr hMt j : ℂ)) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt)))).2.2.2.2.1

/-- Exact agreement between `truncatedSingularValues` and `(Matrix.toEuclideanLin H).singularValues`
across all `j : Fin M_s`. -/
theorem truncatedSingularValues_eq_singularValues {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (j : Fin Ms) :
    truncatedSingularValues H hMr hMt j = (Matrix.toEuclideanLin H).singularValues j :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt)))).2.2.2.2.2.1 j

/-- Exact reconstruction `\mathbf{H} = \mathbf{U}\mathrm{diag}(\sigma)\mathbf{V}^{\mathrm{H}}`
whenever `\mathrm{rank}(\mathbf{H}) \le M_s`. -/
theorem truncatedSvd_eq_of_rank_le {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (hRank : H.rank ≤ Ms) :
    H = truncatedLeftFactor H hMr hMt *
      Matrix.diagonal (fun j ↦ (truncatedSingularValues H hMr hMt j : ℂ)) *
      (truncatedRightFactor H hMr hMt)ᴴ :=
  (Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (exists_rankMsTruncatedSvd H hMr hMt)))).2.2.2.2.2.2 hRank

end TruncatedSvd

/-! ### Constructive Water-Filling Precoder and Rank-Free Optimality (Section III-B Eq. (7)) -/

section FixedPhasePrecoding

/-- Water-filling power allocation selector returning a water-filling vector when at least one
singular value is nonzero and uniform unit power `1` per stream when `\sigma = 0`. -/
@[expose] def fixedPhaseWaterFillPower {Ms : ℕ} (hMs : 0 < Ms) {C : ℝ} (hC : 0 < C)
    (σ : Fin Ms → ℝ) : Fin Ms → ℝ :=
  if h : ∃ j : Fin Ms, σ j ≠ 0 then
    Classical.choose (exists_isWaterFillingPower hC hMs σ h)
  else
    fun _ ↦ 1

/-- Definitional expansion of `fixedPhaseWaterFillPower`. -/
theorem fixedPhaseWaterFillPower_def {Ms : ℕ} (hMs : 0 < Ms) {C : ℝ} (hC : 0 < C)
    (σ : Fin Ms → ℝ) :
    fixedPhaseWaterFillPower hMs hC σ =
      if h : ∃ j : Fin Ms, σ j ≠ 0 then
        Classical.choose (exists_isWaterFillingPower hC hMs σ h)
      else
        fun _ ↦ 1 :=
  rfl

/-- Nonnegativity of `fixedPhaseWaterFillPower`. -/
theorem fixedPhaseWaterFillPower_nonneg {Ms : ℕ} (hMs : 0 < Ms) {C : ℝ} (hC : 0 < C)
    (σ : Fin Ms → ℝ) (j : Fin Ms) :
    0 ≤ fixedPhaseWaterFillPower hMs hC σ j := by
  rw [fixedPhaseWaterFillPower_def]; split_ifs with h
  · exact (Classical.choose_spec (exists_isWaterFillingPower hC hMs σ h)).1 j
  · exact zero_le_one

/-- Total power normalization `\sum_{j=1}^{M_s} p_j = M_s` of `fixedPhaseWaterFillPower`. -/
theorem fixedPhaseWaterFillPower_sum {Ms : ℕ} (hMs : 0 < Ms) {C : ℝ} (hC : 0 < C)
    (σ : Fin Ms → ℝ) :
    ∑ j : Fin Ms, fixedPhaseWaterFillPower hMs hC σ j = (Ms : ℝ) := by
  rw [fixedPhaseWaterFillPower_def]; split_ifs with h
  · exact (Classical.choose_spec (exists_isWaterFillingPower hC hMs σ h)).2.1
  · simp

/-- Whenever at least one singular value is nonzero, `fixedPhaseWaterFillPower` satisfies
`IsWaterFillingPower`. -/
theorem isWaterFillingPower_fixedPhaseWaterFillPower {Ms : ℕ} (hMs : 0 < Ms)
    {C : ℝ} (hC : 0 < C) (σ : Fin Ms → ℝ) (hnz : ∃ j : Fin Ms, σ j ≠ 0) :
    IsWaterFillingPower C σ (fixedPhaseWaterFillPower hMs hC σ) := by
  simp only [fixedPhaseWaterFillPower_def, hnz, ↓reduceDIte]
  exact Classical.choose_spec (exists_isWaterFillingPower hC hMs σ hnz)

/-- Bridge identifying `fixedPhaseWaterFillPower` with the canonical PaperLib water-filling
power allocation `InformationTheory.waterfillPower` at water level
`InformationTheory.waterfillLevel`. -/
theorem fixedPhaseWaterFillPower_eq_waterfillPower {Ms : ℕ} (hMs : 0 < Ms)
    {C : ℝ} (hC : 0 < C) (σ : Fin Ms → ℝ) (hσ : ∀ j, 0 ≤ σ j)
    (hnz : ∃ j : Fin Ms, σ j ≠ 0) :
    fixedPhaseWaterFillPower hMs hC σ =
      fun j ↦ InformationTheory.waterfillPower
        (InformationTheory.waterfillLevel (fun i ↦ C * (σ i) ^ 2) Ms)
        (C * (σ j) ^ 2) :=
  (isWaterFillingPower_iff_eq_waterfillPower hC hMs σ
    (fixedPhaseWaterFillPower hMs hC σ) hσ hnz).mp
    (isWaterFillingPower_fixedPhaseWaterFillPower hMs hC σ hnz)

/-- Constructive fixed-phase SVD water-filling transmit precoder
`\mathbf{G} = \mathbf{V}\boldsymbol{A}^{1/2}` (Eq. (7)). -/
@[expose] def fixedPhaseOptimalPrecoder {Mr Mt Ms : ℕ} (hMs : 0 < Ms) {P σnSq : ℝ}
    (hP : 0 < P) (hσn : 0 < σnSq) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) : Matrix (Fin Mt) (Fin Ms) ℂ :=
  svdPrecoder (truncatedRightFactor H hMr hMt)
    (fixedPhaseWaterFillPower hMs (snrFactor_pos hP hσn hMs) (truncatedSingularValues H hMr hMt))

/-- Definitional expansion of `fixedPhaseOptimalPrecoder`. -/
theorem fixedPhaseOptimalPrecoder_def {Mr Mt Ms : ℕ} (hMs : 0 < Ms) {P σnSq : ℝ}
    (hP : 0 < P) (hσn : 0 < σnSq) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt =
      svdPrecoder (truncatedRightFactor H hMr hMt)
        (fixedPhaseWaterFillPower hMs (snrFactor_pos hP hσn hMs)
          (truncatedSingularValues H hMr hMt)) :=
  rfl

/-- `fixedPhaseOptimalPrecoder` always satisfies the transmit power constraint
`\|\mathbf{G}\|_F^2 = M_s`. -/
theorem isTransmitPowerFeasible_fixedPhaseOptimalPrecoder {Mr Mt Ms : ℕ} (hMs : 0 < Ms)
    {P σnSq : ℝ} (hP : 0 < P) (hσn : 0 < σnSq) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    IsTransmitPowerFeasible (fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt) :=
  isTransmitPowerFeasible_svdPrecoder (truncatedRightFactor H hMr hMt) _
    (truncatedRightFactor_conjTranspose_mul_self H hMr hMt)
    (fixedPhaseWaterFillPower_nonneg hMs (snrFactor_pos hP hσn hMs) _)
    (fixedPhaseWaterFillPower_sum hMs (snrFactor_pos hP hσn hMs) _)

private lemma isHermitian_diagonal_ofReal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Rank-free outer-product identity using only the right-factor SVD relation
`\mathbf{H}\mathbf{V} = \mathbf{U}\boldsymbol{\Lambda}` (without requiring
`\mathbf{H} = \mathbf{U}\boldsymbol{\Lambda}\mathbf{V}^{\mathrm{H}}` or
`\mathbf{V}^{\mathrm{H}}\mathbf{V} = \mathbf{I}_{M_s}`):
`\mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}\mathbf{H}^{\mathrm{H}} =
\mathbf{U}\boldsymbol{\Lambda}\boldsymbol{A}\boldsymbol{\Lambda}\mathbf{U}^{\mathrm{H}}`
for `\mathbf{G} = \mathbf{V}\boldsymbol{A}^{1/2}` with `p_j \ge 0`. -/
theorem effectiveChannel_mul_svdPrecoder_outer_of_mul_right {Mr Mt Ms : ℕ}
    (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ)
    (hHV : H * V = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)))
    (hp : ∀ j, 0 ≤ p j) :
    H * svdPrecoder V p * (svdPrecoder V p)ᴴ * Hᴴ =
      U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Matrix.diagonal (fun j ↦ (p j : ℂ)) *
        Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Uᴴ := by
  set Dσ : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (σ j : ℂ))
  set Dsq : Matrix (Fin Ms) (Fin Ms) ℂ :=
    Matrix.diagonal (fun j ↦ ((Real.sqrt (p j) : ℝ) : ℂ))
  set Dp : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (p j : ℂ))
  have hDσH : Dσᴴ = Dσ := (isHermitian_diagonal_ofReal σ).eq
  have hDsqH : Dsqᴴ = Dsq := (isHermitian_diagonal_ofReal (fun j ↦ Real.sqrt (p j))).eq
  have hDsq_mul : Dsq * Dsq = Dp := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1 with j
    exact_mod_cast Real.mul_self_sqrt (hp j)
  have hHG : H * svdPrecoder V p = U * Dσ * Dsq := by
    rw [svdPrecoder_def, ← Matrix.mul_assoc, hHV]
  have hHG_H : (svdPrecoder V p)ᴴ * Hᴴ = Dsq * Dσ * Uᴴ := by
    calc (svdPrecoder V p)ᴴ * Hᴴ
        = (H * svdPrecoder V p)ᴴ := (Matrix.conjTranspose_mul H (svdPrecoder V p)).symm
      _ = (U * Dσ * Dsq)ᴴ := by rw [hHG]
      _ = Dsqᴴ * Dσᴴ * Uᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dsq * Dσ * Uᴴ := by rw [hDsqH, hDσH]
  calc H * svdPrecoder V p * (svdPrecoder V p)ᴴ * Hᴴ
      = (H * svdPrecoder V p) * ((svdPrecoder V p)ᴴ * Hᴴ) := by simp only [Matrix.mul_assoc]
    _ = (U * Dσ * Dsq) * (Dsq * Dσ * Uᴴ) := by rw [hHG, hHG_H]
    _ = U * Dσ * (Dsq * Dsq) * Dσ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * Dσ * Dp * Dσ * Uᴴ := by rw [hDsq_mul]

private lemma det_re_effectiveCovariance_svdPrecoder_of_mul_right {Mr Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ)
    (hHV : H * V = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)))
    (hU : Uᴴ * U = 1) (hp : ∀ j, 0 ≤ p j) :
    (effectiveCovariance C H (svdPrecoder V p)).det.re =
      ∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * p j) := by
  set Dσ : Matrix (Fin Ms) (Fin Ms) ℂ := Matrix.diagonal (fun j ↦ (σ j : ℂ))
  have houter : H * svdPrecoder V p * (svdPrecoder V p)ᴴ * Hᴴ =
      U * Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ :=
    effectiveChannel_mul_svdPrecoder_outer_of_mul_right H U V σ p hHV hp
  rw [effectiveCovariance_def, houter]
  have h1 : (C : ℂ) • (U * Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ) =
      U * ((C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ)) := by
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have h2 : ((C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ * Uᴴ)) * U =
      (C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ) := by
    simp only [Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [h1, Matrix.det_one_add_mul_comm, h2]
  have hdiag : (1 : Matrix (Fin Ms) (Fin Ms) ℂ) +
      (C : ℂ) • (Dσ * Matrix.diagonal (fun j ↦ (p j : ℂ)) * Dσ) =
      Matrix.diagonal (fun j ↦ ((1 + C * (σ j) ^ 2 * p j : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dσ, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.mul_diagonal, Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast
      ring
    · simp [Dσ, hij]
  rw [hdiag, Matrix.det_diagonal]
  have hprod : (∏ j : Fin Ms, ((1 + C * (σ j) ^ 2 * p j : ℝ) : ℂ)) =
      ((∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * p j) : ℝ) : ℂ) := by
    simp [Complex.ofReal_prod]
  exact (congrArg Complex.re hprod).trans (Complex.ofReal_re _)

/-- Rank-free waterfilling capacity bridge for any right-factor SVD pair
`\mathbf{H}\mathbf{V} = \mathbf{U}\mathrm{diag}(\sigma)` with
`\mathbf{U}^{\mathrm{H}}\mathbf{U} = \mathbf{I}_{M_s}` and water-filling power `p`. -/
theorem spectralEfficiency_svdPrecoder_eq_waterfillCapacity_of_mul_right {Mr Mi Mt Ms : ℕ}
    {P σnSq : ℝ} (hP : 0 < P) (hσn : 0 < σnSq) (hMs : 0 < Ms)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (U : Matrix (Fin Mr) (Fin Ms) ℂ) (V : Matrix (Fin Mt) (Fin Ms) ℂ)
    (σ p : Fin Ms → ℝ)
    (hHV : effectiveChannel H1 Hm H2 θ * V = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)))
    (hU : Uᴴ * U = 1) (hσ : ∀ j, 0 ≤ σ j)
    (hp : IsWaterFillingPower (snrFactor P σnSq Ms) σ p) :
    spectralEfficiency P σnSq H1 Hm H2 θ (svdPrecoder V p) =
      InformationTheory.waterfillCapacity (fun j ↦ snrFactor P σnSq Ms * (σ j) ^ 2) Ms := by
  set C : ℝ := snrFactor P σnSq Ms
  have hC : 0 < C := snrFactor_pos hP hσn hMs
  have hnz : ∃ j : Fin Ms, σ j ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨-, hsum, μ, hμ⟩ := hp
    have hp0 : ∀ j : Fin Ms, p j = 0 := fun j ↦ by
      rw [hμ j, waterFillPowerFun_def, ite_eq_left_iff.mpr fun hne ↦ absurd (hno j) hne]
    have h0 : (Ms : ℝ) = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero fun j _ ↦ hp0 j
    exact (Nat.cast_pos.mpr hMs).ne' h0
  have hdet :
      (effectiveCovariance C (effectiveChannel H1 Hm H2 θ) (svdPrecoder V p)).det.re =
        ∏ j : Fin Ms, (1 + C * (σ j) ^ 2 * p j) :=
    det_re_effectiveCovariance_svdPrecoder_of_mul_right C (effectiveChannel H1 Hm H2 θ)
      U V σ p hHV hU hp.1
  have hpos : ∀ j ∈ (Finset.univ : Finset (Fin Ms)), 1 + C * (σ j) ^ 2 * p j ≠ 0 := by
    intro j _
    have hterm : 0 ≤ C * (σ j) ^ 2 * p j :=
      mul_nonneg (mul_nonneg hC.le (sq_nonneg (σ j))) (hp.1 j)
    linarith
  have hp_eq := (isWaterFillingPower_iff_eq_waterfillPower hC hMs σ p hσ hnz).mp hp
  rw [spectralEfficiency_def, hdet, Real.logb, Real.log_prod hpos, Finset.sum_div,
    InformationTheory.waterfillCapacity_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.logb, congrFun hp_eq j, mul_comm (C * (σ j) ^ 2)]

/-- Exact rank-free equality between the achievable spectral efficiency of
`fixedPhaseOptimalPrecoder` and the canonical MIMO waterfilling capacity
`InformationTheory.waterfillCapacity`. -/
theorem spectralEfficiency_fixedPhaseOptimalPrecoder_eq_waterfillCapacity
    {Mr Mi Mt Ms : ℕ} (hMs : 0 < Ms) {P σnSq : ℝ} (hP : 0 < P) (hσn : 0 < σnSq)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    let H := effectiveChannel H1 Hm H2 θ
    spectralEfficiency P σnSq H1 Hm H2 θ (fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt) =
      InformationTheory.waterfillCapacity
        (fun j ↦ snrFactor P σnSq Ms * (truncatedSingularValues H hMr hMt j) ^ 2) Ms := by
  dsimp only
  set H := effectiveChannel H1 Hm H2 θ
  set C := snrFactor P σnSq Ms
  have hC : 0 < C := snrFactor_pos hP hσn hMs
  set U := truncatedLeftFactor H hMr hMt
  set V := truncatedRightFactor H hMr hMt
  set σ := truncatedSingularValues H hMr hMt
  have hU : Uᴴ * U = 1 := truncatedLeftFactor_conjTranspose_mul_self H hMr hMt
  have hHV : H * V = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) :=
    truncatedSvd_mul_right H hMr hMt
  have hσ : ∀ j, 0 ≤ σ j := truncatedSingularValues_nonneg H hMr hMt
  by_cases hnz : ∃ j : Fin Ms, σ j ≠ 0
  · rw [fixedPhaseOptimalPrecoder_def]
    exact spectralEfficiency_svdPrecoder_eq_waterfillCapacity_of_mul_right hP hσn hMs
      H1 Hm H2 θ U V σ (fixedPhaseWaterFillPower hMs hC σ) hHV hU hσ
      (isWaterFillingPower_fixedPhaseWaterFillPower hMs hC σ hnz)
  · push Not at hnz
    set p := fixedPhaseWaterFillPower hMs hC σ
    have hdet : (effectiveCovariance C H (fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt)).det.re =
        1 := by
      rw [fixedPhaseOptimalPrecoder_def,
        det_re_effectiveCovariance_svdPrecoder_of_mul_right C H U V σ p hHV hU
          (fixedPhaseWaterFillPower_nonneg hMs hC σ)]
      exact Finset.prod_eq_one fun j _ ↦ by simp [hnz j]
    have hlhs : spectralEfficiency P σnSq H1 Hm H2 θ
        (fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt) = 0 := by
      rw [spectralEfficiency_def, hdet, Real.logb_one]
    have hgain0 : (fun j : Fin Ms ↦ C * (σ j) ^ 2) = 0 := by ext j; simp [hnz j]
    have hrhs : InformationTheory.waterfillCapacity (fun j ↦ C * (σ j) ^ 2) Ms = 0 := by
      rw [hgain0, InformationTheory.waterfillCapacity_def]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    exact hlhs.trans hrhs.symm

private lemma log_det_effectiveCovariance_eq_sum_singularValues {Mr Mt Ms : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (H : Matrix (Fin Mr) (Fin Mt) ℂ) (G : Matrix (Fin Mt) (Fin Ms) ℂ) :
    Real.log (effectiveCovariance C H G).det.re =
      ∑ i : Fin Ms, Real.log (1 + C * (Matrix.toEuclideanLin (H * G)).singularValues i ^ 2) := by
  set X : Matrix (Fin Mr) (Fin Ms) ℂ := H * G
  have hstream : (effectiveCovariance C H G).det =
      (1 + (C : ℂ) • (Xᴴ * X)).det := by
    rw [det_effectiveCovariance_eq_stream]
    congr 2
    simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  set M : Matrix (Fin Ms) (Fin Ms) ℂ := Xᴴ * X
  have hM_psd : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  have hdet_eq : (1 + (C : ℂ) • M).det =
      ((∏ i : Fin Ms, (1 + C * hM_herm.eigenvalues i) : ℝ) : ℂ) := by
    have h1sub : (1 : Matrix (Fin Ms) (Fin Ms) ℂ) + (C : ℂ) • M = 1 - (-(C : ℂ)) • M := by
      rw [neg_smul, sub_neg_eq_add]
    rw [h1sub, hM_herm.det_one_sub_smul (-(C : ℂ)), Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  have hdet_re : (effectiveCovariance C H G).det.re =
      ∏ i : Fin Ms, (1 + C * hM_herm.eigenvalues i) := by
    rw [hstream, hdet_eq, Complex.ofReal_re]
  let e : Fin (Fintype.card (Fin Ms)) ≃ Fin Ms :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin Ms)))
  have heig_prod :
      (∏ i : Fin Ms, (1 + C * hM_herm.eigenvalues i)) =
        ∏ i : Fin (Fintype.card (Fin Ms)),
          (1 + C * (Matrix.toEuclideanLin X).singularValues i ^ 2) := by
    rw [← Fintype.prod_equiv e (fun i ↦ 1 + C * hM_herm.eigenvalues₀ i)
      (fun i ↦ 1 + C * hM_herm.eigenvalues i) fun i ↦ by
        rw [hM_herm.eigenvalues_apply_equivOfCardEq]]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← posSemidef_singularValues_toEuclideanLin_eq_eigenvalues₀ hM_psd i,
      singularValues_conjTranspose_mul_self X (i : ℕ)]
  let fCongr : Fin (Fintype.card (Fin Ms)) ≃ Fin Ms := finCongr (Fintype.card_fin Ms)
  have hdet_prod : (effectiveCovariance C H G).det.re =
      ∏ i : Fin Ms, (1 + C * (Matrix.toEuclideanLin X).singularValues i ^ 2) := by
    rw [hdet_re, heig_prod]
    exact Fintype.prod_equiv fCongr
      (fun i ↦ 1 + C * (Matrix.toEuclideanLin X).singularValues i ^ 2)
      (fun i ↦ 1 + C * (Matrix.toEuclideanLin X).singularValues i ^ 2)
      fun _ ↦ rfl
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin Ms)),
      1 + C * (Matrix.toEuclideanLin X).singularValues i ^ 2 ≠ 0 := fun i _ ↦ by
    have hnn : 0 ≤ C * (Matrix.toEuclideanLin X).singularValues i ^ 2 :=
      mul_nonneg hC (sq_nonneg _)
    linarith
  rw [hdet_prod, Real.log_prod hpos]

private lemma hasDerivAt_log_one_add_mul_sq {C : ℝ} (hC : 0 < C) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (1 + C * t ^ 2)) (2 * C * x / (1 + C * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t ↦ 1 + C * t ^ 2) (2 * C * x) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hmul := (hsq.const_mul C).const_add 1
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hpos : 1 + C * x ^ 2 ≠ 0 := by positivity
  simpa [div_eq_mul_inv, mul_comm] using h1.log hpos

private lemma monotoneOn_mul_deriv_log_one_add_mul_sq {C : ℝ} (hC : 0 < C) :
    MonotoneOn (fun x ↦ x * deriv (fun t ↦ Real.log (1 + C * t ^ 2)) x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hdx : deriv (fun t ↦ Real.log (1 + C * t ^ 2)) x = 2 * C * x / (1 + C * x ^ 2) :=
    (hasDerivAt_log_one_add_mul_sq hC x).deriv
  have hdy : deriv (fun t ↦ Real.log (1 + C * t ^ 2)) y = 2 * C * y / (1 + C * y ^ 2) :=
    (hasDerivAt_log_one_add_mul_sq hC y).deriv
  dsimp only
  rw [hdx, hdy]
  have h1x : 0 < 1 + C * x ^ 2 := by positivity
  have h1y : 0 < 1 + C * y ^ 2 := by positivity
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hxpos.le hxy 2
  have hden : 1 + C * x ^ 2 ≤ 1 + C * y ^ 2 := by linarith [mul_le_mul_of_nonneg_left hsq hC.le]
  have hinv : 2 / (1 + C * y ^ 2) ≤ 2 / (1 + C * x ^ 2) :=
    div_le_div_of_nonneg_left zero_le_two h1x hden
  have hfx : x * (2 * C * x / (1 + C * x ^ 2)) = 2 - 2 / (1 + C * x ^ 2) := by
    field_simp
    ring
  have hfy : y * (2 * C * y / (1 + C * y ^ 2)) = 2 - 2 / (1 + C * y ^ 2) := by
    field_simp
    ring
  rw [hfx, hfy]
  linarith

/-- Rank-free global optimality of `fixedPhaseOptimalPrecoder`: for any fixed IRS phase vector
`\boldsymbol{\theta}` and any dimensions `0 < M_s \le \min(M_t, M_r)` (without requiring
`\mathrm{rank}(\mathbf{H}(\boldsymbol{\theta})) \le M_s`), `fixedPhaseOptimalPrecoder` is
transmit-power feasible and globally maximizes the spectral efficiency over all precoders
`\|\mathbf{G}\|_F^2 \le M_s`. -/
theorem fixedPhaseOptimalPrecoder_maximizes_spectralEfficiency {Mr Mi Mt Ms : ℕ}
    (hMs : 0 < Ms) {P σnSq : ℝ} (hP : 0 < P) (hσn : 0 < σnSq)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (θ : Fin Mi → ℂ)
    (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) :
    let H := effectiveChannel H1 Hm H2 θ
    let GStar := fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt
    IsTransmitPowerFeasible GStar ∧
      ∀ G : Matrix (Fin Mt) (Fin Ms) ℂ, ‖G‖ ^ 2 ≤ (Ms : ℝ) →
        spectralEfficiency P σnSq H1 Hm H2 θ G ≤
          spectralEfficiency P σnSq H1 Hm H2 θ GStar := by
  dsimp only
  set H := effectiveChannel H1 Hm H2 θ
  set GStar := fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt
  set C := snrFactor P σnSq Ms
  have hC : 0 < C := snrFactor_pos hP hσn hMs
  set σ := truncatedSingularValues H hMr hMt
  refine ⟨isTransmitPowerFeasible_fixedPhaseOptimalPrecoder hMs hP hσn H hMr hMt, fun G hG ↦ ?_⟩
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + C * x ^ 2)
  have hf_diff_all : Differentiable ℝ f :=
    fun x ↦ (hasDerivAt_log_one_add_mul_sq hC x).differentiableAt
  have hf_cont : ContinuousOn f (Set.Ici 0) := hf_diff_all.continuous.continuousOn
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_diff_all.differentiableOn
  have hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0) :=
    monotoneOn_mul_deriv_log_one_add_mul_sq hC
  have hrearrange := sum_map_singularValues_mul_le H G Ms hf_cont hf_diff hf_mono
  have hlogG : Real.log (effectiveCovariance C H G).det.re ≤
      ∑ i : Fin Ms, Real.log (1 + ((Matrix.toEuclideanLin G).singularValues i ^ 2) *
        (C * (σ i) ^ 2)) := by
    rw [log_det_effectiveCovariance_eq_sum_singularValues hC.le H G]
    refine hrearrange.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hσi : (Matrix.toEuclideanLin H).singularValues i = σ i :=
      (truncatedSingularValues_eq_singularValues H hMr hMt i).symm
    dsimp [f]
    rw [hσi]
    ring_nf
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hspec_le : spectralEfficiency P σnSq H1 Hm H2 θ G ≤
      ∑ i : Fin Ms, Real.logb 2
        (1 + ((Matrix.toEuclideanLin G).singularValues i ^ 2) * (C * (σ i) ^ 2)) := by
    rw [spectralEfficiency_def, Real.logb]
    calc Real.log (effectiveCovariance C H G).det.re / Real.log 2
        ≤ (∑ i : Fin Ms, Real.log
            (1 + ((Matrix.toEuclideanLin G).singularValues i ^ 2) * (C * (σ i) ^ 2))) /
            Real.log 2 := div_le_div_of_nonneg_right hlogG hlog2.le
      _ = ∑ i : Fin Ms, Real.logb 2
            (1 + ((Matrix.toEuclideanLin G).singularValues i ^ 2) * (C * (σ i) ^ 2)) := by
          simp only [Real.logb, Finset.sum_div]
  let pG : Fin Ms → ℝ := fun i ↦ (Matrix.toEuclideanLin G).singularValues i ^ 2
  have hpG_sum : ∑ i : Fin Ms, pG i ≤ (Ms : ℝ) := by
    have hnorm := Matrix.frobenius_norm_sq_eq_sum_singularValues_sq G
    have hmin : min (Fintype.card (Fin Ms)) (Fintype.card (Fin Mt)) = Ms := by
      simp [min_eq_left hMt]
    have hsum_eq : ∑ i : Fin Ms, pG i = ‖G‖ ^ 2 := by
      rw [hnorm]
      exact (Fintype.sum_equiv (finCongr hmin) _ pG fun _ ↦ rfl).symm
    exact hsum_eq.trans_le hG
  have hwf_le :
      (∑ i : Fin Ms, Real.logb 2 (1 + pG i * (C * (σ i) ^ 2))) ≤
        InformationTheory.waterfillCapacity (fun j ↦ C * (σ j) ^ 2) Ms :=
    InformationTheory.sum_logb_le_waterfillCapacity
      (fun j ↦ mul_nonneg hC.le (sq_nonneg (σ j))) (Nat.cast_nonneg Ms)
      (fun j ↦ sq_nonneg _) hpG_sum
  exact hspec_le.trans (hwf_le.trans_eq
    (spectralEfficiency_fixedPhaseOptimalPrecoder_eq_waterfillCapacity hMs hP hσn
      H1 Hm H2 θ hMr hMt).symm)

end FixedPhasePrecoding

end Papers.arxiv_2510_26279
