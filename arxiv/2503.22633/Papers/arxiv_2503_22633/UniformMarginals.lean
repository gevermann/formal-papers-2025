module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.PolytopeProps

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Marginals and Semistability

This module formalizes Section 2.1 (uniform marginals characterization `theorem_uniform_marginals`,
Theorem 2.3), Remark 2.8 (`isConcise3_of_isSLSemistable3`), openness of `SL`-semistability
(`isOpen_isSLSemistable3`), and Section 3.1 (`lemma_tensor_semistability`, Lemma 3.1) of
`arXiv:2503.22633`.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix ComplexOrder
open Filter Topology

/-! ### Uniform Marginals and Spectral Equivalence -/

/-- A 3-tensor `T` has uniform marginals if `μ(T) = (I_a / a, I_b / b, I_c / c)`. -/
@[expose] noncomputable def HasUniformMarginals3 {a b c : ℕ} (T : Tensor3 a b c) : Prop :=
  momentMarginal1 T = ((a : ℂ)⁻¹) • (1 : Matrix (Fin a) (Fin a) ℂ) ∧
  momentMarginal2 T = ((b : ℂ)⁻¹) • (1 : Matrix (Fin b) (Fin b) ℂ) ∧
  momentMarginal3 T = ((c : ℂ)⁻¹) • (1 : Matrix (Fin c) (Fin c) ℂ)

theorem exists_pos_dims_of_ne_zero {a b c : ℕ} {T : Tensor3 a b c} (hT : T ≠ 0) :
    0 < a ∧ 0 < b ∧ 0 < c := by
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hle
  · have h0 : a = 0 := by omega
    apply hT; ext i; exact Fin.elim0 (h0 ▸ i)
  · have h0 : b = 0 := by omega
    apply hT; ext i j; exact Fin.elim0 (h0 ▸ j)
  · have h0 : c = 0 := by omega
    apply hT; ext i j k; exact Fin.elim0 (h0 ▸ k)

private theorem specHerm_eq_const_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (r : ℝ) :
    M = (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ↔ specHerm hM = fun _ => r := by
  constructor
  · intro h
    have hdiag : M = Matrix.diagonal (fun _ : Fin n => (r : ℂ)) := by
      rw [h]; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    have hchar : M.charpoly = (Polynomial.X - Polynomial.C (r : ℂ)) ^ n := by
      rw [hdiag, Matrix.charpoly_diagonal]
      simp [Finset.prod_const]
    have hroots : M.charpoly.roots = Multiset.replicate n (r : ℂ) := by
      rw [hchar, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
      simp [Multiset.nsmul_singleton]
    have hre : M.charpoly.roots.map RCLike.re =
        (List.replicate n r : Multiset ℝ) := by
      have hre_r : RCLike.re (r : ℂ) = r := RCLike.ofReal_re r
      rw [hroots, Multiset.map_replicate, hre_r, ← Multiset.coe_replicate]
    have hpair : (List.replicate n r).Pairwise (fun a b => decide (a ≥ b) = true) := by
      rw [List.pairwise_replicate]
      exact Or.inr (by simp)
    have hlist : List.ofFn (specHerm hM) = List.replicate n r := by
      have hofFn : List.ofFn (specHerm hM) = List.ofFn hM.eigenvalues₀ :=
        List.ext_getElem (by simp) fun i _ _ => by simp [specHerm_apply]
      rw [hofFn, ← hM.sort_roots_charpoly_eq_eigenvalues₀, hre, Multiset.coe_sort]
      exact List.mergeSort_of_pairwise hpair
    ext i
    have hget := congrArg (fun l : List ℝ => l[i.1]?) hlist
    simpa [List.getElem?_ofFn, i.isLt, List.getElem?_replicate] using hget
  · intro hspec
    rcases exists_unitary_conj_eq_diagonal_specHerm hM with ⟨V, hV1, hV2, hV⟩
    have hdiag : Vᴴ * M * V = (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hV, hspec]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    calc
      M = (V * Vᴴ) * M * (V * Vᴴ) := by rw [hV2, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * M * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * ((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * Vᴴ := by rw [hdiag]
      _ = (r : ℂ) • (V * Vᴴ) := by simp
      _ = (r : ℂ) • 1 := by rw [hV2]

theorem hasUniformMarginals3_iff_specMoment3 {a b c : ℕ} (T : Tensor3 a b c) :
    HasUniformMarginals3 T ↔ specMoment3 T = (uniformVec a, uniformVec b, uniformVec c) := by
  have hcast : ∀ n : ℕ, ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := fun n => by
    simp [Complex.ofReal_inv]
  unfold HasUniformMarginals3
  rw [specMoment3_eq, uniformVec_eq a, uniformVec_eq b, uniformVec_eq c]
  rw [hcast a, hcast b, hcast c,
    specHerm_eq_const_iff (momentMarginal1_isHermitian T) (a : ℝ)⁻¹,
    specHerm_eq_const_iff (momentMarginal2_isHermitian T) (b : ℝ)⁻¹,
    specHerm_eq_const_iff (momentMarginal3_isHermitian T) (c : ℝ)⁻¹,
    Prod.ext_iff, Prod.ext_iff]

theorem hasUniformMarginals3_map3_unitary {a b c : ℕ}
    {U : Matrix (Fin a) (Fin a) ℂ} {V : Matrix (Fin b) (Fin b) ℂ} {W : Matrix (Fin c) (Fin c) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) {T : Tensor3 a b c}
    (hT : HasUniformMarginals3 T) :
    HasUniformMarginals3 (map3 U V W T) := by
  rw [hasUniformMarginals3_iff_specMoment3] at hT ⊢
  rw [specMoment3_map3_unitary hU hV hW T, hT]

/-! ### SVD for `SL_n` and Norm Lower Bound under Uniform Marginals -/

/-- Singular value decomposition for `A ∈ SL_n(ℂ)` with strictly positive singular values
having product `1`. -/
theorem exists_svd_sl {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 < d i) ∧ (∏ i, d i = 1) ∧
      (A : Matrix (Fin n) (Fin n) ℂ) = U * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ := by
  let M : Matrix (Fin n) (Fin n) ℂ := (A : Matrix (Fin n) (Fin n) ℂ)ᴴ * A
  have hM : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have hM_psd : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hdetM : M.det = 1 := by
    simp [M, Matrix.det_mul, Matrix.det_conjTranspose]
  have hdet_ev : M.det = ∏ i, (hM.eigenvalues i : ℂ) := by
    simpa using hM.det_eq_prod_eigenvalues
  have hprod_ev : (∏ i, (hM.eigenvalues i : ℂ)) = 1 := by
    rw [← hdet_ev, hdetM]
  have hev_pos : ∀ i, 0 < hM.eigenvalues i := by
    intro i
    have hnn := hM_psd.eigenvalues_nonneg i
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hp0 : (∏ j, (hM.eigenvalues j : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← h0])
    rw [hprod_ev] at hp0
    exact one_ne_zero hp0
  have hev_prod : ∏ i, hM.eigenvalues i = 1 := by
    refine Complex.ofReal_injective ?_
    simpa [Complex.ofReal_prod] using hprod_ev
  let d : Fin n → ℝ := fun i => Real.sqrt (hM.eigenvalues i)
  have hd_pos : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (hev_pos i)
  have hd_sq : ∀ i, d i ^ 2 = hM.eigenvalues i := fun i => Real.sq_sqrt (le_of_lt (hev_pos i))
  have hd_prod : ∏ i, d i = 1 := by
    have hnonneg : 0 ≤ ∏ i, d i := Finset.prod_nonneg fun i _ => le_of_lt (hd_pos i)
    have hsq1 : (∏ i, d i) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      simpa [hd_sq] using hev_prod
    nlinarith
  let V : Matrix (Fin n) (Fin n) ℂ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin n) ℂ := hM.eigenvectorUnitary.prop
  have hV1 : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hV_mem
  have hV2 : V * Vᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hV_mem
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => ((d i : ℂ)⁻¹))
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  let U : Matrix (Fin n) (Fin n) ℂ := (A : Matrix (Fin n) (Fin n) ℂ) * V * Dinv
  have hDinv_herm : Dinvᴴ = Dinv := by
    ext i j
    simp only [Dinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hdiagM : Vᴴ * M * V = Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc, Function.comp_def] using h
  have hU1 : Uᴴ * U = 1 := by
    calc
      Uᴴ * U = Dinvᴴ * Vᴴ * (A : Matrix _ _ ℂ)ᴴ * ((A : Matrix _ _ ℂ) * V * Dinv) := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dinv * (Vᴴ * M * V) * Dinv := by
          rw [hDinv_herm]; simp only [M, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Dinv := by
          rw [hdiagM]
      _ = 1 := by
          ext i j
          simp only [Dinv, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_apply,
            Matrix.one_apply]
          split_ifs with hij
          · subst hij
            have hdi : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hd_pos i))
            have hsqc : ((hM.eigenvalues i : ℂ)) = (d i : ℂ) ^ 2 := by
              rw [← hd_sq i]; push_cast; rfl
            rw [hsqc]; field_simp [hdi]
          · simp
  have hfac : (A : Matrix (Fin n) (Fin n) ℂ) = U * D * Vᴴ := by
    have hDD : Dinv * D = 1 := by
      ext i j
      simp only [Dinv, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · have hdi : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hd_pos i))
        exact inv_mul_cancel₀ hdi
      · rfl
    symm
    calc
      U * D * Vᴴ = (A : Matrix _ _ ℂ) * V * (Dinv * D) * Vᴴ := by
          simp only [U, Matrix.mul_assoc]
      _ = (A : Matrix _ _ ℂ) * (V * Vᴴ) := by
          rw [hDD, Matrix.mul_one, Matrix.mul_assoc]
      _ = A := by rw [hV2, Matrix.mul_one]
  exact ⟨U, V, d, hU1, hV1, hd_pos, hd_prod, hfac⟩

private theorem normSq3_map3_diagonal {a b c : ℕ} (d₁ : Fin a → ℝ) (d₂ : Fin b → ℝ) (d₃ : Fin c → ℝ)
    (T : Tensor3 a b c) :
    normSq3 (map3 (Matrix.diagonal fun i => (d₁ i : ℂ))
      (Matrix.diagonal fun j => (d₂ j : ℂ)) (Matrix.diagonal fun k => (d₃ k : ℂ)) T) =
    ∑ p : Fin a × Fin b × Fin c, d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2 *
      ‖T p.1 p.2.1 p.2.2‖ ^ 2 := by
  simp only [normSq3_eq, map3_apply, Matrix.diagonal_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp),
    Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp),
    Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp)]
  simp only [↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem am_gm_diagonal_weight_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (K : Finset (Fin a × Fin b × Fin c)) (w : Fin a × Fin b × Fin c → ℝ)
    (hw_nn : ∀ p ∈ K, 0 ≤ w p) (hw_sum : ∑ p ∈ K, w p = 1)
    (hm1 : ∀ i : Fin a, ∑ p ∈ K.filter (fun p => p.1 = i), w p = (a : ℝ)⁻¹)
    (hm2 : ∀ j : Fin b, ∑ p ∈ K.filter (fun p => p.2.1 = j), w p = (b : ℝ)⁻¹)
    (hm3 : ∀ k : Fin c, ∑ p ∈ K.filter (fun p => p.2.2 = k), w p = (c : ℝ)⁻¹)
    (d₁ : Fin a → ℝ) (d₂ : Fin b → ℝ) (d₃ : Fin c → ℝ)
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) (hd₃ : ∀ k, 0 < d₃ k)
    (hp₁ : ∏ i, d₁ i = 1) (hp₂ : ∏ j, d₂ j = 1) (hp₃ : ∏ k, d₃ k = 1) :
    1 ≤ ∑ p ∈ K, w p * (d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2) := by
  let z : Fin a × Fin b × Fin c → ℝ := fun p => d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2
  have hz_pos : ∀ p, 0 < z p := fun p =>
    mul_pos (mul_pos (sq_pos_of_pos (hd₁ p.1)) (sq_pos_of_pos (hd₂ p.2.1)))
      (sq_pos_of_pos (hd₃ p.2.2))
  have hamgm := Real.geom_mean_le_arith_mean_weighted K w z hw_nn hw_sum fun p _ =>
    le_of_lt (hz_pos p)
  have hprod_split :
      (∏ p ∈ K, z p ^ w p) =
      (∏ p ∈ K, (d₁ p.1 ^ 2) ^ w p) * (∏ p ∈ K, (d₂ p.2.1 ^ 2) ^ w p) *
        (∏ p ∈ K, (d₃ p.2.2 ^ 2) ^ w p) := by
    simp only [z]
    have hmul : ∀ p : Fin a × Fin b × Fin c,
        (d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2) ^ w p =
        (d₁ p.1 ^ 2) ^ w p * (d₂ p.2.1 ^ 2) ^ w p * (d₃ p.2.2 ^ 2) ^ w p := fun p => by
      rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
        Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
    simp_rw [hmul, Finset.prod_mul_distrib]
  have h1 : (∏ p ∈ K, (d₁ p.1 ^ 2) ^ w p) = 1 := by
    have hgrp : (∏ p ∈ K, (d₁ p.1 ^ 2) ^ w p) =
        ∏ i : Fin a, ∏ p ∈ K.filter (fun p => p.1 = i), (d₁ i ^ 2) ^ w p := by
      rw [← Finset.prod_fiberwise K Prod.fst (fun p => (d₁ p.1 ^ 2) ^ w p)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hgrp]
    have hpow : ∀ i : Fin a,
        (∏ p ∈ K.filter (fun p => p.1 = i), (d₁ i ^ 2) ^ w p) = (d₁ i ^ 2) ^ (a : ℝ)⁻¹ := by
      intro i
      rw [← Real.rpow_sum_of_pos (sq_pos_of_pos (hd₁ i)), hm1 i]
    simp_rw [hpow]
    rw [Real.finsetProd_rpow Finset.univ (fun i => d₁ i ^ 2)
      (fun i _ => sq_nonneg (d₁ i)) (a : ℝ)⁻¹, Finset.prod_pow, hp₁, one_pow, Real.one_rpow]
  have h2 : (∏ p ∈ K, (d₂ p.2.1 ^ 2) ^ w p) = 1 := by
    have hgrp : (∏ p ∈ K, (d₂ p.2.1 ^ 2) ^ w p) =
        ∏ j : Fin b, ∏ p ∈ K.filter (fun p => p.2.1 = j), (d₂ j ^ 2) ^ w p := by
      rw [← Finset.prod_fiberwise K (fun p => p.2.1) (fun p => (d₂ p.2.1 ^ 2) ^ w p)]
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hgrp]
    have hpow : ∀ j : Fin b,
        (∏ p ∈ K.filter (fun p => p.2.1 = j), (d₂ j ^ 2) ^ w p) = (d₂ j ^ 2) ^ (b : ℝ)⁻¹ := by
      intro j
      rw [← Real.rpow_sum_of_pos (sq_pos_of_pos (hd₂ j)), hm2 j]
    simp_rw [hpow]
    rw [Real.finsetProd_rpow Finset.univ (fun j => d₂ j ^ 2)
      (fun j _ => sq_nonneg (d₂ j)) (b : ℝ)⁻¹, Finset.prod_pow, hp₂, one_pow, Real.one_rpow]
  have h3 : (∏ p ∈ K, (d₃ p.2.2 ^ 2) ^ w p) = 1 := by
    have hgrp : (∏ p ∈ K, (d₃ p.2.2 ^ 2) ^ w p) =
        ∏ k : Fin c, ∏ p ∈ K.filter (fun p => p.2.2 = k), (d₃ k ^ 2) ^ w p := by
      rw [← Finset.prod_fiberwise K (fun p => p.2.2) (fun p => (d₃ p.2.2 ^ 2) ^ w p)]
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hgrp]
    have hpow : ∀ k : Fin c,
        (∏ p ∈ K.filter (fun p => p.2.2 = k), (d₃ k ^ 2) ^ w p) = (d₃ k ^ 2) ^ (c : ℝ)⁻¹ := by
      intro k
      rw [← Real.rpow_sum_of_pos (sq_pos_of_pos (hd₃ k)), hm3 k]
    simp_rw [hpow]
    rw [Real.finsetProd_rpow Finset.univ (fun k => d₃ k ^ 2)
      (fun k _ => sq_nonneg (d₃ k)) (c : ℝ)⁻¹, Finset.prod_pow, hp₃, one_pow, Real.one_rpow]
  have _ := ha; have _ := hb; have _ := hc
  rw [hprod_split, h1, h2, h3, mul_one, mul_one] at hamgm
  exact hamgm

theorem normSq3_ge_of_uniform_marginals {a b c : ℕ} {S : Tensor3 a b c}
    (hS_ne : S ≠ 0) (hS : HasUniformMarginals3 S) (g : SL3 a b c) :
    normSq3 S ≤ normSq3 (slAction3 g S) := by
  rcases exists_pos_dims_of_ne_zero hS_ne with ⟨ha, hb, hc⟩
  rcases exists_svd_sl g.1 with ⟨U₁, V₁, d₁, hU₁, hV₁, hd₁_pos, hd₁_prod, hg₁⟩
  rcases exists_svd_sl g.2.1 with ⟨U₂, V₂, d₂, hU₂, hV₂, hd₂_pos, hd₂_prod, hg₂⟩
  rcases exists_svd_sl g.2.2 with ⟨U₃, V₃, d₃, hU₃, hV₃, hd₃_pos, hd₃_prod, hg₃⟩
  have hV₁' : (V₁ᴴ)ᴴ * V₁ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hV₁
  have hV₂' : (V₂ᴴ)ᴴ * V₂ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hV₂
  have hV₃' : (V₃ᴴ)ᴴ * V₃ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hV₃
  let S' : Tensor3 a b c := map3 V₁ᴴ V₂ᴴ V₃ᴴ S
  have hS'_norm : normSq3 S' = normSq3 S := normSq3_map3_unitary hV₁' hV₂' hV₃' S
  have hS'_pos : 0 < normSq3 S' := hS'_norm ▸ normSq3_pos_iff.mpr hS_ne
  have hS'_unif : HasUniformMarginals3 S' := hasUniformMarginals3_map3_unitary hV₁' hV₂' hV₃' hS
  have hdecomp : slAction3 g S =
      map3 U₁ U₂ U₃ (map3 (Matrix.diagonal fun i => (d₁ i : ℂ))
        (Matrix.diagonal fun j => (d₂ j : ℂ)) (Matrix.diagonal fun k => (d₃ k : ℂ)) S') := by
    rw [slAction3_apply, hg₁, hg₂, hg₃, map3_comp, map3_comp]
  rw [hdecomp, normSq3_map3_unitary hU₁ hU₂ hU₃, normSq3_map3_diagonal]
  let w : Fin a × Fin b × Fin c → ℝ := fun p => ‖S' p.1 p.2.1 p.2.2‖ ^ 2 / normSq3 S'
  have hw_nn : ∀ p ∈ (Finset.univ : Finset (Fin a × Fin b × Fin c)), 0 ≤ w p := fun p _ =>
    div_nonneg (sq_nonneg _) (le_of_lt hS'_pos)
  have hw_sum : ∑ p : Fin a × Fin b × Fin c, w p = 1 := by
    simp only [w, ← Finset.sum_div]
    have hnum : (∑ p : Fin a × Fin b × Fin c, ‖S' p.1 p.2.1 p.2.2‖ ^ 2) = normSq3 S' := by
      simp [normSq3_eq, Fintype.sum_prod_type]
    rw [hnum, div_self (ne_of_gt hS'_pos)]
  have hm1 : ∀ i : Fin a,
      ∑ p ∈ (Finset.univ : Finset (Fin a × Fin b × Fin c)).filter (fun p => p.1 = i), w p =
        (a : ℝ)⁻¹ := by
    intro i
    have hdiag := congr_fun (congr_fun hS'_unif.1 i) i
    simp only [momentMarginal1_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flattening1_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.star_def,
      Complex.conj_mul', Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hdiag
    have hreal : (normSq3 S')⁻¹ * ∑ j : Fin b, ∑ k : Fin c, ‖S' i j k‖ ^ 2 = (a : ℝ)⁻¹ :=
      Complex.ofReal_injective (by
        simpa [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv] using hdiag)
    have hsum_eq :
        (∑ p ∈ (Finset.univ : Finset (Fin a × Fin b × Fin c)).filter (fun p => p.1 = i), w p) =
        (normSq3 S')⁻¹ * ∑ j : Fin b, ∑ k : Fin c, ‖S' i j k‖ ^ 2 := by
      have hfil :
          (Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.1 = i)) =
            Finset.image (fun jk : Fin b × Fin c => (i, jk)) Finset.univ := by
        ext ⟨i', j, k⟩
        simp [eq_comm]
      rw [hfil, Finset.sum_image (by intro x _ y _ h; simpa using h)]
      simp only [w, Fintype.sum_prod_type, div_eq_inv_mul, Finset.mul_sum]
    rw [hsum_eq, hreal]
  have hm2 : ∀ j : Fin b,
      ∑ p ∈ (Finset.univ : Finset (Fin a × Fin b × Fin c)).filter (fun p => p.2.1 = j), w p =
        (b : ℝ)⁻¹ := by
    intro j
    have hdiag := congr_fun (congr_fun hS'_unif.2.1 j) j
    simp only [momentMarginal2_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flattening2_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.star_def,
      Complex.conj_mul', Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hdiag
    have hreal : (normSq3 S')⁻¹ * ∑ i : Fin a, ∑ k : Fin c, ‖S' i j k‖ ^ 2 = (b : ℝ)⁻¹ :=
      Complex.ofReal_injective (by
        simpa [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv] using hdiag)
    have hsum_eq :
        (∑ p ∈ (Finset.univ : Finset (Fin a × Fin b × Fin c)).filter (fun p => p.2.1 = j), w p) =
        (normSq3 S')⁻¹ * ∑ i : Fin a, ∑ k : Fin c, ‖S' i j k‖ ^ 2 := by
      have hfil :
          (Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.2.1 = j)) =
            Finset.image (fun ik : Fin a × Fin c => (ik.1, j, ik.2)) Finset.univ := by
        ext ⟨i, j', k⟩
        simp [eq_comm]
      rw [hfil, Finset.sum_image (by
        intro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.2)]
      simp only [w, Fintype.sum_prod_type, div_eq_inv_mul, Finset.mul_sum]
    rw [hsum_eq, hreal]
  have hm3 : ∀ k : Fin c,
      ∑ p ∈ (Finset.univ : Finset (Fin a × Fin b × Fin c)).filter (fun p => p.2.2 = k), w p =
        (c : ℝ)⁻¹ := by
    intro k
    have hdiag := congr_fun (congr_fun hS'_unif.2.2 k) k
    simp only [momentMarginal3_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      flattening3_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.star_def,
      Complex.conj_mul', Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hdiag
    have hreal : (normSq3 S')⁻¹ * ∑ i : Fin a, ∑ j : Fin b, ‖S' i j k‖ ^ 2 = (c : ℝ)⁻¹ :=
      Complex.ofReal_injective (by
        simpa [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv] using hdiag)
    have hsum_eq :
        (∑ p ∈ (Finset.univ : Finset (Fin a × Fin b × Fin c)).filter (fun p => p.2.2 = k), w p) =
        (normSq3 S')⁻¹ * ∑ i : Fin a, ∑ j : Fin b, ‖S' i j k‖ ^ 2 := by
      have hfil :
          (Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.2.2 = k)) =
            Finset.image (fun ij : Fin a × Fin b => (ij.1, ij.2, k)) Finset.univ := by
        ext ⟨i, j, k'⟩
        simp [eq_comm]
      rw [hfil, Finset.sum_image (by
        intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1)]
      simp only [w, Fintype.sum_prod_type, div_eq_inv_mul, Finset.mul_sum]
    rw [hsum_eq, hreal]
  have h1 := am_gm_diagonal_weight_bound ha hb hc Finset.univ w hw_nn hw_sum hm1 hm2 hm3
    d₁ d₂ d₃ hd₁_pos hd₂_pos hd₃_pos hd₁_prod hd₂_prod hd₃_prod
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hS'_pos)
  rw [mul_one, Finset.mul_sum] at hmul
  calc
    normSq3 S = normSq3 S' := hS'_norm.symm
    _ ≤ ∑ p : Fin a × Fin b × Fin c,
          normSq3 S' * (w p * (d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2)) := hmul
    _ = ∑ p : Fin a × Fin b × Fin c,
          d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2 * ‖S' p.1 p.2.1 p.2.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [w]
        field_simp [ne_of_gt hS'_pos]

theorem isSLSemistable3_of_uniform_marginals {a b c : ℕ} {S : Tensor3 a b c}
    (hS_ne : S ≠ 0) (hS : HasUniformMarginals3 S) : IsSLSemistable3 S := by
  intro hzero
  have hclosed : IsClosed {R : Tensor3 a b c | normSq3 S ≤ normSq3 R} :=
    isClosed_le continuous_const (continuous_normSq3 a b c)
  have hmin : {R : Tensor3 a b c | normSq3 S ≤ normSq3 R} ⊇ closure (slOrbit3 S) :=
    closure_minimal (by rintro _ ⟨g, rfl⟩; exact normSq3_ge_of_uniform_marginals hS_ne hS g) hclosed
  have hle : normSq3 S ≤ normSq3 (0 : Tensor3 a b c) := hmin hzero
  rw [normSq3_eq_zero_iff.mpr rfl] at hle
  exact not_lt_of_ge hle (normSq3_pos_iff.mpr hS_ne)

/-! ### Uniform Open Neighborhood Around Uniform-Marginal Tensors -/

private noncomputable def marginalVec {a b c : ℕ} (q : Fin a × Fin b × Fin c → ℝ) :
    (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ) :=
  (fun i => ∑ p ∈ Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.1 = i), q p,
   fun j => ∑ p ∈ Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.2.1 = j), q p,
   fun k => ∑ p ∈ Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.2.2 = k), q p)

private theorem isCompact_marginalSimplexImage (a b c : ℕ)
    (K : Finset (Fin a × Fin b × Fin c)) :
    IsCompact (marginalVec '' {q : Fin a × Fin b × Fin c → ℝ |
      (∀ p, 0 ≤ q p) ∧ (∀ p, p ∉ K → q p = 0) ∧ (∑ p ∈ K, q p = 1)}) := by
  let S : Set (Fin a × Fin b × Fin c → ℝ) :=
    {q | (∀ p, 0 ≤ q p) ∧ (∀ p, p ∉ K → q p = 0) ∧ (∑ p ∈ K, q p = 1)}
  have hclosed : IsClosed S := by
    have h1 : IsClosed {q : Fin a × Fin b × Fin c → ℝ | ∀ p, 0 ≤ q p} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {q : Fin a × Fin b × Fin c → ℝ | ∀ p, p ∉ K → q p = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply p) continuous_const
    have h3 : IsClosed {q : Fin a × Fin b × Fin c → ℝ | ∑ p ∈ K, q p = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun q hq => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro p
    rw [Real.norm_of_nonneg (hq.1 p)]
    by_cases hp : p ∈ K
    · calc
        q p ≤ ∑ r ∈ K, q r := Finset.single_le_sum (fun r _ => hq.1 r) hp
        _ = 1 := hq.2.2
    · rw [hq.2.1 p hp]; norm_num
  have hcomp : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  have hcont : Continuous (marginalVec (a := a) (b := b) (c := c)) := by
    unfold marginalVec
    fun_prop
  exact hcomp.image hcont

private theorem exists_uniform_heavy_support_threshold (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
      ∀ T : Tensor3 a b c, normSq3 T = 1 → HasUniformMarginals3 T →
        let K := Finset.univ.filter (fun p : Fin a × Fin b × Fin c => η₀ ≤ ‖T p.1 p.2.1 p.2.2‖ ^ 2)
        ∃ w : Fin a × Fin b × Fin c → ℝ,
          (∀ p, 0 ≤ w p) ∧ (∀ p, p ∉ K → w p = 0) ∧ (∑ p ∈ K, w p = 1) ∧
          (∀ i, ∑ p ∈ K.filter (fun p => p.1 = i), w p = (a : ℝ)⁻¹) ∧
          (∀ j, ∑ p ∈ K.filter (fun p => p.2.1 = j), w p = (b : ℝ)⁻¹) ∧
          (∀ k, ∑ p ∈ K.filter (fun p => p.2.2 = k), w p = (c : ℝ)⁻¹) := by
  classical
  let u : (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ) := (uniformVec a, uniformVec b, uniformVec c)
  let Img (K : Finset (Fin a × Fin b × Fin c)) :=
    marginalVec '' {q : Fin a × Fin b × Fin c → ℝ |
      (∀ p, 0 ≤ q p) ∧ (∀ p, p ∉ K → q p = 0) ∧ (∑ p ∈ K, q p = 1)}
  let Bad := (Finset.univ : Finset (Finset (Fin a × Fin b × Fin c))).filter
    fun K => K.Nonempty ∧ u ∉ Img K
  have hd_pos : ∀ K ∈ Bad, 0 < Metric.infDist u (Img K) := by
    intro K hK
    have hK_mem := Finset.mem_filter.mp hK
    rcases hK_mem.2 with ⟨⟨p₀, hp₀⟩, hnot⟩
    have hclosed := (isCompact_marginalSimplexImage a b c K).isClosed
    have hne : (Img K).Nonempty := by
      refine ⟨marginalVec (fun p => if p = p₀ then 1 else 0),
        ⟨_, ⟨fun _ => by split_ifs <;> norm_num, fun p hp => by
          split_ifs with h
          · exact absurd (h ▸ hp₀) hp
          · rfl,
          by
            rw [Finset.sum_eq_single p₀ (fun p _ hp => by simp [hp]) (fun hp => absurd hp₀ hp)]
            simp⟩, rfl⟩⟩
    exact (hclosed.notMem_iff_infDist_pos hne).mp hnot
  let d : ℝ := if hBad : Bad.Nonempty then Bad.inf' hBad (fun K => Metric.infDist u (Img K)) else 1
  have hd : 0 < d := by
    by_cases hBad : Bad.Nonempty
    · simp only [d, hBad, ↓reduceDIte, Finset.lt_inf'_iff]
      exact fun K hK => hd_pos K hK
    · simp [d, hBad]
  let N : ℝ := (a : ℝ) * b * c + 1
  have hN : 0 < N := by positivity
  let η₀ : ℝ := min (1 / (4 * N)) (d / (8 * N))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_le_half : η₀ ≤ 1 / 2 := (min_le_left _ _).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hN1 : (1 : ℝ) ≤ N := by
      dsimp only [N]; linarith [show (0 : ℝ) ≤ (a : ℝ) * b * c by positivity]
    linarith)
  refine ⟨η₀, hη₀_pos, hη₀_le_half, fun T hnorm hT => ?_⟩
  let K := Finset.univ.filter (fun p : Fin a × Fin b × Fin c => η₀ ≤ ‖T p.1 p.2.1 p.2.2‖ ^ 2)
  have h_out : ∑ p ∈ Kᶜ, ‖T p.1 p.2.1 p.2.2‖ ^ 2 ≤ (a * b * c : ℝ) * η₀ := by
    calc
      ∑ p ∈ Kᶜ, ‖T p.1 p.2.1 p.2.2‖ ^ 2
          ≤ ∑ _p ∈ Kᶜ, η₀ := Finset.sum_le_sum fun p hp => by
            have hnot : ¬ η₀ ≤ ‖T p.1 p.2.1 p.2.2‖ ^ 2 := by
              simpa [K] using hp
            exact le_of_lt (lt_of_not_ge hnot)
      _ = (Kᶜ.card : ℝ) * η₀ := by simp
      _ ≤ (a * b * c : ℝ) * η₀ := mul_le_mul_of_nonneg_right (by
          have hle : Kᶜ.card ≤ Fintype.card (Fin a × Fin b × Fin c) := Finset.card_le_univ _
          simp only [Fintype.card_prod, Fintype.card_fin] at hle
          rw [← mul_assoc] at hle
          exact_mod_cast hle) (le_of_lt hη₀_pos)
  have h_out_quarter : ∑ p ∈ Kᶜ, ‖T p.1 p.2.1 p.2.2‖ ^ 2 ≤ 1 / 4 := by
    calc
      ∑ p ∈ Kᶜ, ‖T p.1 p.2.1 p.2.2‖ ^ 2 ≤ (a * b * c : ℝ) * η₀ := h_out
      _ ≤ N * (1 / (4 * N)) := mul_le_mul (by dsimp only [N]; linarith)
          (min_le_left _ _) (le_of_lt hη₀_pos) (le_of_lt hN)
      _ = 1 / 4 := by field_simp [ne_of_gt hN]
  have h_out_d : ∑ p ∈ Kᶜ, ‖T p.1 p.2.1 p.2.2‖ ^ 2 ≤ d / 8 := by
    calc
      ∑ p ∈ Kᶜ, ‖T p.1 p.2.1 p.2.2‖ ^ 2 ≤ (a * b * c : ℝ) * η₀ := h_out
      _ ≤ N * (d / (8 * N)) := mul_le_mul (by dsimp only [N]; linarith)
          (min_le_right _ _) (le_of_lt hη₀_pos) (le_of_lt hN)
      _ = d / 8 := by field_simp [ne_of_gt hN]
  let M : ℝ := ∑ p ∈ K, ‖T p.1 p.2.1 p.2.2‖ ^ 2
  have hsum_all : (∑ p : Fin a × Fin b × Fin c, ‖T p.1 p.2.1 p.2.2‖ ^ 2) = 1 := by
    simpa [normSq3_eq, Fintype.sum_prod_type] using hnorm
  have hsplit : M + ∑ p ∈ Kᶜ, ‖T p.1 p.2.1 p.2.2‖ ^ 2 = 1 := by
    rw [← hsum_all]; exact Finset.sum_add_sum_compl K _
  have hM_ge : 3 / 4 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp only [M, hemp, Finset.sum_empty] at hM_ge
    linarith
  let q : Fin a × Fin b × Fin c → ℝ := fun p => if p ∈ K then ‖T p.1 p.2.1 p.2.2‖ ^ 2 / M else 0
  have hq_mem : marginalVec q ∈ Img K := by
    refine ⟨q, ⟨fun p => ?_, fun p hp => by simp [q, hp], ?_⟩, rfl⟩
    · dsimp only [q]; split_ifs
      · exact div_nonneg (sq_nonneg _) (le_of_lt hM_pos)
      · exact le_rfl
    · have hqK : (∑ p ∈ K, q p) = ∑ p ∈ K, ‖T p.1 p.2.1 p.2.2‖ ^ 2 / M :=
        Finset.sum_congr rfl fun p hp => by simp [q, hp]
      rw [hqK, ← Finset.sum_div]
      exact div_self (ne_of_gt hM_pos)
  have h_unif := (hasUniformMarginals3_iff_specMoment3 T).mp hT
  have hmarg1 : ∀ i : Fin a,
      ∑ p ∈ Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.1 = i),
        ‖T p.1 p.2.1 p.2.2‖ ^ 2 = (a : ℝ)⁻¹ := by
    intro i
    have hdiag := congr_fun (congr_fun hT.1 i) i
    simp only [momentMarginal1_eq, hnorm, inv_one, one_smul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening1_apply, Fintype.sum_prod_type, Complex.star_def,
      Complex.conj_mul'] at hdiag
    have hreal : (∑ j : Fin b, ∑ k : Fin c, ‖T i j k‖ ^ 2) = (a : ℝ)⁻¹ :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum, Complex.ofReal_inv] using hdiag)
    have hfil : (Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.1 = i)) =
        Finset.image (fun jk : Fin b × Fin c => (i, jk)) Finset.univ := by
      ext ⟨i', j, k⟩; simp [eq_comm]
    rw [hfil, Finset.sum_image (by intro x _ y _ h; simpa using h)]
    simpa [Fintype.sum_prod_type] using hreal
  have hmarg2 : ∀ j : Fin b,
      ∑ p ∈ Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.2.1 = j),
        ‖T p.1 p.2.1 p.2.2‖ ^ 2 = (b : ℝ)⁻¹ := by
    intro j
    have hdiag := congr_fun (congr_fun hT.2.1 j) j
    simp only [momentMarginal2_eq, hnorm, inv_one, one_smul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening2_apply, Fintype.sum_prod_type, Complex.star_def,
      Complex.conj_mul'] at hdiag
    have hreal : (∑ i : Fin a, ∑ k : Fin c, ‖T i j k‖ ^ 2) = (b : ℝ)⁻¹ :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum, Complex.ofReal_inv] using hdiag)
    have hfil : (Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.2.1 = j)) =
        Finset.image (fun ik : Fin a × Fin c => (ik.1, j, ik.2)) Finset.univ := by
      ext ⟨i, j', k⟩; simp [eq_comm]
    rw [hfil, Finset.sum_image (by
      intro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)]
    simpa [Fintype.sum_prod_type] using hreal
  have hmarg3 : ∀ k : Fin c,
      ∑ p ∈ Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.2.2 = k),
        ‖T p.1 p.2.1 p.2.2‖ ^ 2 = (c : ℝ)⁻¹ := by
    intro k
    have hdiag := congr_fun (congr_fun hT.2.2 k) k
    simp only [momentMarginal3_eq, hnorm, inv_one, one_smul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, flattening3_apply, Fintype.sum_prod_type, Complex.star_def,
      Complex.conj_mul'] at hdiag
    have hreal : (∑ i : Fin a, ∑ j : Fin b, ‖T i j k‖ ^ 2) = (c : ℝ)⁻¹ :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_sum, Complex.ofReal_inv] using hdiag)
    have hfil : (Finset.univ.filter (fun p : Fin a × Fin b × Fin c => p.2.2 = k)) =
        Finset.image (fun ij : Fin a × Fin b => (ij.1, ij.2, k)) Finset.univ := by
      ext ⟨i, j, k'⟩; simp [eq_comm]
    rw [hfil, Finset.sum_image (by
      intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
    simpa [Fintype.sum_prod_type] using hreal
  have hslice_dist : ∀ (F : Finset (Fin a × Fin b × Fin c)) (target : ℝ),
      (∑ p ∈ F, ‖T p.1 p.2.1 p.2.2‖ ^ 2) = target →
      |∑ p ∈ F, q p - target| < d := by
    intro F target htar
    let mK := ∑ p ∈ F ∩ K, ‖T p.1 p.2.1 p.2.2‖ ^ 2
    let mKc := ∑ p ∈ F \ K, ‖T p.1 p.2.1 p.2.2‖ ^ 2
    have hF_split : mK + mKc = target := by
      rw [← htar, ← Finset.sum_filter_add_sum_filter_not F (fun p => p ∈ K)]
      simp only [Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff, mK, mKc]
    have hqF : (∑ p ∈ F, q p) = mK / M := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun p => p ∈ K) q]
      simp only [Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
      have h1 : (∑ p ∈ F ∩ K, q p) = mK / M := by
        have h1' : (∑ p ∈ F ∩ K, q p) = ∑ p ∈ F ∩ K, ‖T p.1 p.2.1 p.2.2‖ ^ 2 / M :=
          Finset.sum_congr rfl fun p hp => by
            simp [q, (Finset.mem_inter.mp hp).2]
        rw [h1', ← Finset.sum_div]
      have h2 : (∑ p ∈ F \ K, q p) = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [q, (Finset.mem_sdiff.mp hp).2]
      rw [h1, h2, add_zero]
    have hmK_nn : 0 ≤ mK := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmK_le : mK ≤ M := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right)
      fun _ _ _ => sq_nonneg _
    have hmKc_nn : 0 ≤ mKc := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmKc_le : mKc ≤ 1 - M := by
      have hsub : F \ K ⊆ Kᶜ := fun p hp => by simp [(Finset.mem_sdiff.mp hp).2]
      calc
        mKc ≤ ∑ p ∈ Kᶜ, ‖T p.1 p.2.1 p.2.2‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ = 1 - M := by linarith
    have hdiff_eq : mK / M - (mK + mKc) = mK * (1 - M) / M - mKc := by
      field_simp [ne_of_gt hM_pos]; ring
    rw [hqF, ← hF_split, hdiff_eq]
    have h1 : mK * (1 - M) / M ≤ (1 - M) := by
      rw [div_le_iff₀ hM_pos]
      nlinarith
    have habs : |mK * (1 - M) / M - mKc| ≤ (1 - M) + mKc := by
      rw [abs_le]
      constructor <;> nlinarith [div_nonneg (mul_nonneg hmK_nn (by linarith : 0 ≤
        1 - M)) (le_of_lt hM_pos)]
    have h1M_d : 1 - M ≤ d / 8 := by linarith
    linarith
  have hdist : dist u (marginalVec q) < d := by
    rw [dist_comm, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_pi_lt_iff hd]
      intro i
      exact hslice_dist _ (uniformVec a i) (hmarg1 i)
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_pi_lt_iff hd]
        intro j
        exact hslice_dist _ (uniformVec b j) (hmarg2 j)
      · rw [dist_pi_lt_iff hd]
        intro k
        exact hslice_dist _ (uniformVec c k) (hmarg3 k)
  have hu_mem : u ∈ Img K := by
    by_contra hnot
    have hK_bad : K ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK_ne, hnot⟩
    have hle : d ≤ Metric.infDist u (Img K) := by
      have hBad : Bad.Nonempty := ⟨K, hK_bad⟩
      simp only [d, hBad, ↓reduceDIte]
      exact Finset.inf'_le _ hK_bad
    have hinf : Metric.infDist u (Img K) ≤ dist u (marginalVec q) :=
      Metric.infDist_le_dist_of_mem hq_mem
    linarith
  rcases hu_mem with ⟨w, ⟨hw_nn, hw_out, hw_sum⟩, hw_marg⟩
  refine ⟨w, hw_nn, hw_out, hw_sum, ?_, ?_, ?_⟩
  · intro i
    have h1 := congr_fun (congrArg Prod.fst hw_marg) i
    simp only [marginalVec] at h1
    rw [show (a : ℝ)⁻¹ = u.1 i from rfl, ← h1]
    refine Finset.sum_subset (fun p hp => by
      have hp' := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp'.2⟩) ?_
    intro p hp hnot
    have hp1 := (Finset.mem_filter.mp hp).2
    have hpnK : p ∉ K := fun hpK => hnot (Finset.mem_filter.mpr ⟨hpK, hp1⟩)
    exact hw_out p hpnK
  · intro j
    have h2 := congr_fun (congrArg (fun x => x.2.1) hw_marg) j
    simp only [marginalVec] at h2
    rw [show (b : ℝ)⁻¹ = u.2.1 j from rfl, ← h2]
    refine Finset.sum_subset (fun p hp => by
      have hp' := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp'.2⟩) ?_
    intro p hp hnot
    have hp2 := (Finset.mem_filter.mp hp).2
    have hpnK : p ∉ K := fun hpK => hnot (Finset.mem_filter.mpr ⟨hpK, hp2⟩)
    exact hw_out p hpnK
  · intro k
    have h3 := congr_fun (congrArg (fun x => x.2.2) hw_marg) k
    simp only [marginalVec] at h3
    rw [show (c : ℝ)⁻¹ = u.2.2 k from rfl, ← h3]
    refine Finset.sum_subset (fun p hp => by
      have hp' := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp'.2⟩) ?_
    intro p hp hnot
    have hp3 := (Finset.mem_filter.mp hp).2
    have hpnK : p ∉ K := fun hpK => hnot (Finset.mem_filter.mpr ⟨hpK, hp3⟩)
    exact hw_out p hpnK

private theorem map3_sub {a b c a' b' c' : ℕ}
    (A : Matrix (Fin a') (Fin a) ℂ) (B : Matrix (Fin b') (Fin b) ℂ)
    (C : Matrix (Fin c') (Fin c) ℂ) (S T : Tensor3 a b c) :
    map3 A B C (S - T) = map3 A B C S - map3 A B C T := by
  ext i j k
  simp [map3_apply, mul_sub, Finset.sum_sub_distrib]

theorem exists_ball_isSLSemistable3_of_uniform_marginals {a b c : ℕ} {S : Tensor3 a b c}
    (hS_ne : S ≠ 0) (hS : HasUniformMarginals3 S) :
    ∃ δ > 0, ∀ R ∈ Metric.ball S δ, IsSLSemistable3 R := by
  rcases exists_pos_dims_of_ne_zero hS_ne with ⟨ha, hb, hc⟩
  rcases exists_uniform_heavy_support_threshold a b c ha hb hc with ⟨η₀, hη₀_pos, _, hη₀⟩
  let r : ℝ := Real.sqrt (normSq3 S)
  have hS_pos : 0 < normSq3 S := normSq3_pos_iff.mpr hS_ne
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hS_pos
  let S_u : Tensor3 a b c := ((r⁻¹ : ℝ) : ℂ) • S
  have hr_ne : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (inv_pos.mpr hr_pos))
  have hSu_norm : normSq3 S_u = 1 := by
    rw [normSq3_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (inv_pos.mpr hr_pos)),
      inv_pow]
    dsimp only [r]
    rw [Real.sq_sqrt (le_of_lt hS_pos), inv_mul_cancel₀ (ne_of_gt hS_pos)]
  have hSu_unif : HasUniformMarginals3 S_u := by
    rw [hasUniformMarginals3_iff_specMoment3, specMoment3_smul hr_ne S,
      ← hasUniformMarginals3_iff_specMoment3]
    exact hS
  let δ : ℝ := r * Real.sqrt (η₀ / (4 * ((a : ℝ) * b * c + 1)))
  have hδ_pos : 0 < δ := mul_pos hr_pos (Real.sqrt_pos.mpr (by positivity))
  refine ⟨δ, hδ_pos, fun R hR => ?_⟩
  let R_u : Tensor3 a b c := ((r⁻¹ : ℝ) : ℂ) • R
  have hdiff_norm : normSq3 (R_u - S_u) < η₀ / 4 := by
    have hdist : dist R S < δ := Metric.mem_ball.mp hR
    have h_entry : ∀ i j k, ‖R_u i j k - S_u i j k‖ ^ 2 < η₀ / (4 * ((a : ℝ) * b * c + 1)) := by
      intro i j k
      have hijk : ‖R i j k - S i j k‖ < δ := by
        have h1 : ‖R i j k - S i j k‖ ≤ ‖(R - S) i j‖ :=
          norm_le_pi_norm ((R - S) i j) k
        have h2 : ‖(R - S) i j‖ ≤ ‖(R - S) i‖ := norm_le_pi_norm ((R - S) i) j
        have h3 : ‖(R - S) i‖ ≤ ‖R - S‖ := norm_le_pi_norm (R - S) i
        have h4 : ‖R - S‖ < δ := by simpa [dist_eq_norm] using hdist
        linarith
      have heq : R_u i j k - S_u i j k = ((r⁻¹ : ℝ) : ℂ) * (R i j k - S i j k) := by
        simp [R_u, S_u, mul_sub]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (inv_pos.mpr hr_pos))]
      have hlt : r⁻¹ * ‖R i j k - S i j k‖ <
          Real.sqrt (η₀ / (4 * ((a : ℝ) * b * c + 1))) := by
        calc
          r⁻¹ * ‖R i j k - S i j k‖ < r⁻¹ * δ := mul_lt_mul_of_pos_left hijk (inv_pos.mpr hr_pos)
          _ = Real.sqrt (η₀ / (4 * ((a : ℝ) * b * c + 1))) := by
              dsimp only [δ]; field_simp [ne_of_gt hr_pos]
      have hsq : (r⁻¹ * ‖R i j k - S i j k‖) ^ 2 <
          (Real.sqrt (η₀ / (4 * ((a : ℝ) * b * c + 1)))) ^ 2 := by
        nlinarith [mul_nonneg (le_of_lt (inv_pos.mpr hr_pos)) (norm_nonneg (R i j k - S i j k))]
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc
      normSq3 (R_u - S_u) = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, ‖R_u i j k - S_u i j k‖ ^ 2 :=
        rfl
      _ ≤ ∑ _i : Fin a, ∑ _j : Fin b, ∑ _k : Fin c, η₀ / (4 * ((a : ℝ) * b * c + 1)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => le_of_lt (h_entry i j k)
      _ = (a * b * c : ℝ) * (η₀ / (4 * ((a : ℝ) * b * c + 1))) := by
          simp [mul_assoc]
      _ < η₀ / 4 := by
          have habc : (a : ℝ) * b * c < (a : ℝ) * b * c + 1 := by linarith
          calc
            (a * b * c : ℝ) * (η₀ / (4 * ((a : ℝ) * b * c + 1)))
                < ((a : ℝ) * b * c + 1) * (η₀ / (4 * ((a : ℝ) * b * c + 1))) := by
                  exact mul_lt_mul_of_pos_right habc (by positivity)
            _ = η₀ / 4 := by
                  have hne : (a : ℝ) * b * c + 1 ≠ 0 := by positivity
                  field_simp [hne]
  have hlow : ∀ g : SL3 a b c, η₀ / 4 ≤ normSq3 (slAction3 g R_u) := by
    intro g
    rcases exists_svd_sl g.1 with ⟨U₁, V₁, d₁, hU₁, hV₁, hd₁_pos, hd₁_prod, hg₁⟩
    rcases exists_svd_sl g.2.1 with ⟨U₂, V₂, d₂, hU₂, hV₂, hd₂_pos, hd₂_prod, hg₂⟩
    rcases exists_svd_sl g.2.2 with ⟨U₃, V₃, d₃, hU₃, hV₃, hd₃_pos, hd₃_prod, hg₃⟩
    have hV₁' : (V₁ᴴ)ᴴ * V₁ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hV₁
    have hV₂' : (V₂ᴴ)ᴴ * V₂ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hV₂
    have hV₃' : (V₃ᴴ)ᴴ * V₃ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hV₃
    let T' : Tensor3 a b c := map3 V₁ᴴ V₂ᴴ V₃ᴴ S_u
    let R' : Tensor3 a b c := map3 V₁ᴴ V₂ᴴ V₃ᴴ R_u
    have hT'_norm : normSq3 T' = 1 := (normSq3_map3_unitary hV₁' hV₂' hV₃' S_u).trans hSu_norm
    have hT'_unif : HasUniformMarginals3 T' :=
      hasUniformMarginals3_map3_unitary hV₁' hV₂' hV₃' hSu_unif
    rcases hη₀ T' hT'_norm hT'_unif with ⟨w, hw_nn, _, hw_sum, hm1, hm2, hm3⟩
    let K := Finset.univ.filter (fun p : Fin a × Fin b × Fin c => η₀ ≤ ‖T' p.1 p.2.1 p.2.2‖ ^ 2)
    have hR'T'_norm : normSq3 (R' - T') < η₀ / 4 := by
      rw [show R' - T' = map3 V₁ᴴ V₂ᴴ V₃ᴴ (R_u - S_u) from (map3_sub V₁ᴴ V₂ᴴ V₃ᴴ R_u S_u).symm,
        normSq3_map3_unitary hV₁' hV₂' hV₃']
      exact hdiff_norm
    have hR'_heavy : ∀ p ∈ K, η₀ / 4 ≤ ‖R' p.1 p.2.1 p.2.2‖ ^ 2 := by
      intro p hp
      have hp_ge : η₀ ≤ ‖T' p.1 p.2.1 p.2.2‖ ^ 2 := (Finset.mem_filter.mp hp).2
      have hdiff_p : ‖R' p.1 p.2.1 p.2.2 - T' p.1 p.2.1 p.2.2‖ ^ 2 ≤ normSq3 (R' - T') := by
        have h1 : ‖R' p.1 p.2.1 p.2.2 - T' p.1 p.2.1 p.2.2‖ ^ 2 ≤
            ∑ k : Fin c, ‖(R' - T') p.1 p.2.1 k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖(R' - T') p.1 p.2.1 k‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ p.2.2)
        have h2 : (∑ k : Fin c, ‖(R' - T') p.1 p.2.1 k‖ ^ 2) ≤
            ∑ j : Fin b, ∑ k : Fin c, ‖(R' - T') p.1 j k‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ∑ k : Fin c, ‖(R' - T') p.1 j k‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ p.2.1)
        have h3 : (∑ j : Fin b, ∑ k : Fin c, ‖(R' - T') p.1 j k‖ ^ 2) ≤ normSq3 (R' - T') :=
          Finset.single_le_sum
            (f := fun i => ∑ j : Fin b, ∑ k : Fin c, ‖(R' - T') i j k‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p.1)
        linarith
      have hdiff_lt : ‖R' p.1 p.2.1 p.2.2 - T' p.1 p.2.1 p.2.2‖ < Real.sqrt (η₀ / 4) := by
        have hsq : ‖R' p.1 p.2.1 p.2.2 - T' p.1 p.2.1 p.2.2‖ ^ 2 < η₀ / 4 :=
          lt_of_le_of_lt hdiff_p hR'T'_norm
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      have hT'_sqrt : Real.sqrt η₀ ≤ ‖T' p.1 p.2.1 p.2.2‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hp_ge
      have hhalf : Real.sqrt (η₀ / 4) = Real.sqrt η₀ / 2 := by
        rw [Real.sqrt_div (le_of_lt hη₀_pos), show (4 : ℝ) =
          2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have htri : Real.sqrt η₀ / 2 ≤ ‖R' p.1 p.2.1 p.2.2‖ := by
        have hsub : ‖T' p.1 p.2.1 p.2.2‖ ≤
          ‖R' p.1 p.2.1 p.2.2‖ + ‖R' p.1 p.2.1 p.2.2 - T' p.1 p.2.1 p.2.2‖ :=
          norm_le_norm_add_norm_sub (R' p.1 p.2.1 p.2.2) (T' p.1 p.2.1 p.2.2)
        linarith [hhalf]
      have hsq : (Real.sqrt η₀ / 2) ^ 2 ≤ ‖R' p.1 p.2.1 p.2.2‖ ^ 2 := by
        nlinarith [div_nonneg (Real.sqrt_nonneg η₀) (by norm_num : (0 : ℝ) ≤ 2)]
      rwa [div_pow, Real.sq_sqrt (le_of_lt hη₀_pos), show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    have hdecomp : slAction3 g R_u =
        map3 U₁ U₂ U₃ (map3 (Matrix.diagonal fun i => (d₁ i : ℂ))
          (Matrix.diagonal fun j => (d₂ j : ℂ)) (Matrix.diagonal fun k => (d₃ k : ℂ)) R') := by
      rw [slAction3_apply, hg₁, hg₂, hg₃, map3_comp, map3_comp]
    rw [hdecomp, normSq3_map3_unitary hU₁ hU₂ hU₃, normSq3_map3_diagonal]
    have hw_le1_K : ∀ p ∈ K, w p ≤ 1 := fun p hp => by
      calc
        w p ≤ ∑ q ∈ K, w q := Finset.single_le_sum (fun q _ => hw_nn q) hp
        _ = 1 := hw_sum
    have hamgm := am_gm_diagonal_weight_bound ha hb hc K w (fun p _ => hw_nn p) hw_sum hm1 hm2 hm3
      d₁ d₂ d₃ hd₁_pos hd₂_pos hd₃_pos hd₁_prod hd₂_prod hd₃_prod
    calc
      η₀ / 4 ≤ (η₀ / 4) * ∑ p ∈ K, w p * (d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2) := by
          nlinarith
      _ = ∑ p ∈ K, w p * ((η₀ / 4) * (d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ K, 1 * (‖R' p.1 p.2.1 p.2.2‖ ^ 2 * (d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact mul_le_mul (hw_le1_K p hp)
            (mul_le_mul_of_nonneg_right (hR'_heavy p hp) (by positivity))
            (by positivity) (by positivity)
      _ ≤ ∑ p : Fin a × Fin b × Fin c,
            d₁ p.1 ^ 2 * d₂ p.2.1 ^ 2 * d₃ p.2.2 ^ 2 * ‖R' p.1 p.2.1 p.2.2‖ ^ 2 := by
          simp_rw [one_mul, mul_comm (‖R' _ _ _‖ ^ 2)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
            fun _ _ _ => by positivity
  intro hzero
  have hlowR : ∀ g : SL3 a b c, r ^ 2 * (η₀ / 4) ≤ normSq3 (slAction3 g R) := by
    intro g
    have hsmul : slAction3 g R_u = ((r⁻¹ : ℝ) : ℂ) • slAction3 g R := by
      rw [slAction3_apply, slAction3_apply]
      dsimp only [R_u]
      exact map3_smul _ _ _ _ _
    have hn : normSq3 (slAction3 g R_u) = r⁻¹ ^ 2 * normSq3 (slAction3 g R) := by
      rw [hsmul, normSq3_smul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (inv_pos.mpr hr_pos))]
    have hge := hlow g
    rw [hn] at hge
    calc
      r ^ 2 * (η₀ / 4) ≤ r ^ 2 * (r⁻¹ ^ 2 * normSq3 (slAction3 g R)) :=
        mul_le_mul_of_nonneg_left hge (sq_nonneg r)
      _ = normSq3 (slAction3 g R) := by field_simp [ne_of_gt hr_pos]
  have hclosed : IsClosed {Q : Tensor3 a b c | r ^ 2 * (η₀ / 4) ≤ normSq3 Q} :=
    isClosed_le continuous_const (continuous_normSq3 a b c)
  have hmin : closure (slOrbit3 R) ⊆ {Q : Tensor3 a b c | r ^ 2 * (η₀ / 4) ≤ normSq3 Q} :=
    closure_minimal (by rintro _ ⟨g, rfl⟩; exact hlowR g) hclosed
  have hle : r ^ 2 * (η₀ / 4) ≤ normSq3 (0 : Tensor3 a b c) := hmin hzero
  rw [normSq3_eq_zero_iff.mpr rfl] at hle
  have hpos : 0 < r ^ 2 * (η₀ / 4) := by positivity
  linarith


end Papers.arxiv_2503_22633
