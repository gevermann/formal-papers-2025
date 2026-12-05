/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Ke Ye, "Euclidean
   Distance Degree in Manifold Optimization", arXiv:2502.10336,
   https://arxiv.org/abs/2502.10336v1, DOI: https://doi.org/10.1137/25m1735032. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10336.SchubertVariety

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Euclidean Distance Degree and Nearest Point on Schubert Varieties (Section 4)

Formalization of Corollary 4.5, Proposition 4.6, and Corollary 4.7 in Section 4
of Lai, Lim, and Ye, *Euclidean distance degree in manifold optimization* (`arXiv:2502.10336`):
* Stationarity equivalence and block-3 Frobenius reduction (`schubert_isStationaryPoint_field_iff`,
  `schubert_isStationaryPoint_iff`, `schubert_isStationaryPoint_real_iff`,
  `frobeniusSq_sub_schubertBlockEmbed`).
* **Corollary 4.5 (`schubert_hasZariskiGenericEDDegree`, `schubert_edDegree`)**:
  `ED(Ω_{a,b}(U, W)) = Nat.choose (m - k) (l - k)`.
* **Proposition 4.6 (`schubert_real_stationary_points`, `schubert_real_stationary_points_card`,
  `schubert_complex_stationary_points`, `schubert_complex_stationary_points_card`,
  `schubert_stationary_points_real`)**: explicit parametrization of all `Nat.choose (m - k) (l - k)`
  stationary points, finite cardinality, and proof that every complex stationary point is real.
* **Corollary 4.7 (`schubert_nearest_point`)**: unique global nearest point on `Ω_{a,b}(U, W)`
  when `a > b`.

Note: in Proposition 4.6 of `main.tex`, the bottom-right block size `m - k` is misprinted as
`m - l` in two places, whereas Corollary 4.7 uses `m - k`.

## Main declarations

* `schubert_isStationaryPoint_field_iff`, `schubert_isStationaryPoint_iff`,
  `schubert_isStationaryPoint_real_iff`.
* `schubert_real_stationary_points`, `schubert_real_stationary_points_card`,
  `schubert_complex_stationary_points`, `schubert_complex_stationary_points_card`,
  `schubert_stationary_points_real` (Proposition 4.6).
* `schubert_hasZariskiGenericEDDegree`, `schubert_edDegree` (Corollary 4.5).
* `frobeniusSq_sub_schubertBlockEmbed`, `schubert_nearest_point` (Corollary 4.7).
* `schubert_nondegenerate_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:Gr}`, Corollary `\label{cor:ED Omega}` (`schubert_edDegree`,
  `frobeniusSq_sub_schubertBlockEmbed`), Proposition `\label{thm:Schubert}`
  (`schubert_real_stationary_points`, `schubert_real_stationary_points_card`,
  `schubert_complex_stationary_points`, `schubert_complex_stationary_points_card`,
  `schubert_stationary_points_real`), and Corollary `\label{cor:bestGr}` (`schubert_nearest_point`).

## Formalization notes

* Proposition 4.6 (`\label{thm:Schubert}`, `main.tex:490, 506`) writes `(m - l) × (m - l)` and
  `Perm (m - l)` for the bottom-right `(m - k) × (m - k)` block `B₃₃` and `Perm (Fin (m - k))`,
  whereas Corollary 4.7 uses `m - k`. See `Papers/arxiv_2502_10336/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix Polynomial BigOperators InnerProductSpace

namespace Papers.arxiv_2502_10336

private theorem orthogonal_conj_cancel {n : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin n) (Fin n) R} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) R)
    (M : Matrix (Fin n) (Fin n) R) : Qᵀ * (Q * M * Qᵀ) * Q = M := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) R).mp hQ
  calc Qᵀ * (Q * M * Qᵀ) * Q = (Qᵀ * Q) * M * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]

private theorem map_orthogonalGroup_field {n : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q.map (algebraMap ℝ K) ∈ Matrix.orthogonalGroup (Fin n) K := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ K))
    ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ)
  rw [Matrix.map_mul, Matrix.transpose_map] at hm
  rw [hm]; ext u v; simp [Matrix.one_apply, apply_ite]

private theorem eval₂_bind₁_apply {σ W R K : Type*} [CommSemiring R] [CommSemiring K]
    (φ : R →+* K) (y : W → K) (Q : σ → MvPolynomial W R) (f : MvPolynomial σ R) :
    MvPolynomial.eval₂ φ y (MvPolynomial.bind₁ Q f) =
      MvPolynomial.eval₂ φ (fun s ↦ MvPolynomial.eval₂ φ y (Q s)) f := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial d c =>
    simp only [MvPolynomial.bind₁_monomial, MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow]; rfl

/-! ### 2. ED degree, stationary points, and nearest point on Schubert varieties
(Corollary 4.5, Proposition 4.6, Corollary 4.7) -/

section SchubertEDDegreeAndNearestPoint

private theorem pderiv_finset_prod {ι W R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial W R) (a : W) :
    MvPolynomial.pderiv a (∏ i ∈ s, f i) =
      ∑ j ∈ s, (∏ i ∈ s.erase j, f i) * MvPolynomial.pderiv a (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, MvPolynomial.pderiv_mul, ih, Finset.sum_insert hx,
      Finset.erase_insert hx, Finset.mul_sum]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hxj : x ≠ j := fun h ↦ hx (h ▸ hj)
    rw [Finset.erase_insert_of_ne hxj,
      Finset.prod_insert (fun h ↦ hx (Finset.mem_of_mem_erase h))]
    ring

private theorem pderiv_bind₁_eq_sum {σ W R : Type*} [Fintype σ] [CommSemiring R]
    (Q : σ → MvPolynomial W R) (f : MvPolynomial σ R) (a : W) :
    MvPolynomial.pderiv a (MvPolynomial.bind₁ Q f) =
      ∑ s : σ, MvPolynomial.bind₁ Q (MvPolynomial.pderiv s f) * MvPolynomial.pderiv a (Q s) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, add_mul, Finset.sum_add_distrib]
  | monomial d c =>
    rw [MvPolynomial.bind₁_monomial, MvPolynomial.pderiv_C_mul, pderiv_finset_prod]
    simp only [MvPolynomial.pderiv_monomial, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ d.support) (fun s _ hs ↦ by
      have hds : d s = 0 := Finsupp.notMem_support_iff.1 hs
      simp [hds])]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [MvPolynomial.bind₁_monomial, MvPolynomial.C_mul, map_natCast]
    rw [Derivation.leibniz_pow]
    let d' : σ →₀ ℕ := d - Finsupp.single s 1
    have hprod_sub :
        (∏ x ∈ d'.support, Q x ^ d' x) =
          (∏ x ∈ d.support.erase s, Q x ^ d x) * Q s ^ (d s - 1) := by
      have hsupp : d'.support ⊆ d.support := Finsupp.support_tsub
      rw [Finset.prod_subset hsupp (fun x _ hx ↦ by
            have hx0 : d' x = 0 := Finsupp.notMem_support_iff.1 hx
            rw [hx0, pow_zero]),
        ← Finset.mul_prod_erase d.support _ hs, mul_comm (Q s ^ _)]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x hx ↦ ?_) (by simp [d'])
      have hxs : x ≠ s := (Finset.mem_erase.1 hx).1
      simp [d', hxs]
    rw [hprod_sub]; ring

/-- Stationarity equivalence between `schubertQuadVariety` and `grassmannVariety` on the
bottom-right `(m - k) × (m - k)` block over any field `K` extending `ℝ`. -/
theorem schubert_isStationaryPoint_field_iff {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (a b : ℝ) {K : Type*} [Field K] [Algebra ℝ K]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin (m - k)) (Fin (m - k)) K) :
    IsStationaryPoint (schubertQuadVariety hkl hlm hmn Q a b) (A.map (algebraMap ℝ K))
        (schubertBlockEmbed (le_trans hkl hlm) hmn (Q.map (algebraMap ℝ K))
          (algebraMap ℝ K a) (algebraMap ℝ K b) X) ↔
      IsStationaryPoint (grassmannVariety (Nat.sub_le_sub_right hlm k) a b)
        ((schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q)).map
          (algebraMap ℝ K)) X := by
  have hkm : k ≤ m := le_trans hkl hlm
  have hlk : l - k ≤ m - k := Nat.sub_le_sub_right hlm k
  let QK := Q.map (algebraMap ℝ K)
  have hQK : QK ∈ Matrix.orthogonalGroup (Fin n) K := map_orthogonalGroup_field hQ
  have hQQt : QK * QKᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) K).mp hQK
  let Y := schubertBlockEmbed hkm hmn QK (algebraMap ℝ K a) (algebraMap ℝ K b) X
  let X_var : Fin (m - k) × Fin (m - k) → MvPolynomial (Fin n × Fin n) ℝ := fun uv ↦
    schubertRotatedVarMatrix Q ⟨k + (n - m) + uv.1.1, by omega⟩ ⟨k + (n - m) + uv.2.1, by omega⟩
  have hpderiv_rot : ∀ (i j r c : Fin n),
      MvPolynomial.pderiv (r, c) (schubertRotatedVarMatrix Q i j) =
        MvPolynomial.C (Q r i * Q c j) := by
    intro i j r c
    have hentry : schubertRotatedVarMatrix Q i j =
        ∑ r' : Fin n, ∑ c' : Fin n, MvPolynomial.C (Q r' i * Q c' j) * MvPolynomial.X (r', c') := by
      rw [schubertRotatedVarMatrix_def]
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      simp only [map_mul]; ring
    rw [hentry, map_sum]
    simp_rw [map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single r, Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hc'.symm]
    · intro hm; exact absurd (Finset.mem_univ c) hm
    · intro r' _ hr'; refine Finset.sum_eq_zero fun c' _ ↦ by simp [hr'.symm]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  have hgrad_type1 : ∀ (i j : Fin n),
      polyGradient (schubertRotatedVarMatrix Q i j -
          MvPolynomial.C (if i = j then (if i.1 < k then a else b) else 0)) Y =
        QK * Matrix.single i j (1 : K) * QKᵀ := by
    intro i j; ext r c
    simp only [polyGradient_apply, map_sub, MvPolynomial.pderiv_C, sub_zero,
      hpderiv_rot, MvPolynomial.map_C, MvPolynomial.eval_C, QK, Matrix.mul_apply,
      Matrix.map_apply, Matrix.transpose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · simp only; rw [Finset.sum_eq_single i]
      · simp
      · intro r' _ hr'; simp [hr'.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · intro c' _ hc'; simp [hc'.symm]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hgrad_type2 : ∀ (g : MvPolynomial (Fin (m - k) × Fin (m - k)) ℝ),
      polyGradient (MvPolynomial.bind₁ X_var g) Y =
        QK * schubertBlockDiag hkm hmn (0 : K) (0 : K) (polyGradient g X) * QKᵀ := by
    intro g
    have hX_ev : ∀ uv : Fin (m - k) × Fin (m - k),
        MvPolynomial.eval₂ (algebraMap ℝ K) (fun idx ↦ Y idx.1 idx.2) (X_var uv) = X uv.1 uv.2 := by
      intro uv
      have hZuv := congrFun (congrFun (eval_schubertRotatedVarMatrix (K := K) Q Y)
        ⟨k + (n - m) + uv.1.1, by omega⟩) ⟨k + (n - m) + uv.2.1, by omega⟩
      rw [Matrix.map_apply, MvPolynomial.eval_map] at hZuv
      rw [hZuv]; dsimp only [Y]; rw [schubertBlockEmbed_def, orthogonal_conj_cancel hQK]
      exact congrFun (congrFun
        (schubertBottomRightBlock_schubertBlockDiag hkm hmn (algebraMap ℝ K a) (algebraMap ℝ K b) X)
        uv.1) uv.2
    ext r c
    rw [polyGradient_apply, pderiv_bind₁_eq_sum, MvPolynomial.eval_map, Fintype.sum_prod_type]
    have hX_ev' := hX_ev
    generalize (fun idx : Fin n × Fin n ↦ Y idx.1 idx.2) = y_fn at hX_ev' ⊢
    generalize hRHS : (QK * schubertBlockDiag hkm hmn 0 0 (polyGradient g X) * QKᵀ) r c = rhs
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, eval₂_bind₁_apply]
    simp_rw [hX_ev']; clear hgrad_type1 hX_ev hX_ev' Y; rw [← hRHS]; clear hRHS rhs
    simp_rw [X_var, hpderiv_rot, MvPolynomial.eval₂_C]
    simp only [QK, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
      schubertBlockDiag_apply]
    let embIdx : Fin (m - k) → Fin n := fun s ↦ ⟨k + (n - m) + s.1, by omega⟩
    have hemb_inj : Function.Injective embIdx := fun s₁ s₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [embIdx] at this; omega)
    have hnot_mem : ∀ j : Fin n, j ∉ Finset.univ.image embIdx → j.1 < k + (n - m) := by
      intro j hj; by_contra hge
      exact hj (Finset.mem_image.2 ⟨⟨j.1 - (k + (n - m)), by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [embIdx]; omega)⟩)
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embIdx)) (fun j _ hj ↦ by
      have hlt := hnot_mem j hj
      rw [Finset.sum_eq_zero (fun i _ ↦ ?_), zero_mul]
      by_cases h1 : i.1 < k
      · simp [h1]
      · by_cases h2 : i.1 < k + (n - m)
        · simp [h1, h2]
        · simp [h1, h2, dite_eq_right (Nat.not_le.2 hlt)]),
      Finset.sum_image (fun s₁ _ s₂ _ h ↦ hemb_inj h), Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embIdx)) (fun i _ hi ↦ by
      have hlt := hnot_mem i hi; simp [hlt]),
      Finset.sum_image (fun s₁ _ s₂ _ h ↦ hemb_inj h), Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [embIdx]
    have hu_eq : (⟨k + (n - m) + u.1 - (k + (n - m)), by omega⟩ : Fin (m - k)) = u := by ext; simp
    have hv_eq : (⟨k + (n - m) + v.1 - (k + (n - m)), by omega⟩ : Fin (m - k)) = v := by ext; simp
    simp only [show ¬ k + (n - m) + u.1 < k by omega,
      show ¬ k + (n - m) + u.1 < k + (n - m) by omega, ↓reduceIte,
      dite_eq_left (by omega : k + (n - m) ≤ k + (n - m) + v.1), hu_eq, hv_eq,
      polyGradient_apply, MvPolynomial.eval_map, map_mul]
    ring
  let conjOut : Matrix (Fin (m - k)) (Fin (m - k)) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun M ↦ QK * schubertBlockDiag hkm hmn 0 0 M * QKᵀ
      map_add' := fun M₁ M₂ ↦ by
        have hadd : schubertBlockDiag hkm hmn (0 : K) 0 (M₁ + M₂) =
            schubertBlockDiag hkm hmn 0 0 M₁ + schubertBlockDiag hkm hmn 0 0 M₂ := by
          ext i j
          simp only [schubertBlockDiag_apply, Matrix.add_apply]
          split_ifs <;> simp
        rw [hadd, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by
        have hsmul : schubertBlockDiag hkm hmn (0 : K) 0 (c • M) =
            c • schubertBlockDiag hkm hmn 0 0 M := by
          ext i j; simp only [schubertBlockDiag_apply, Matrix.smul_apply, smul_eq_mul]
          split_ifs <;> simp
        rw [hsmul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  let projIn : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin (m - k)) (Fin (m - k)) K :=
    { toFun := fun Z ↦ schubertBottomRightBlock hkm hmn (QKᵀ * Z * QK)
      map_add' := fun Z₁ Z₂ ↦ by
        ext u v; simp [schubertBottomRightBlock_apply, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Z ↦ by ext u v; simp [schubertBottomRightBlock_apply] }
  have hproj_conjOut : ∀ M, projIn (conjOut M) = M := fun M ↦ by
    simp only [projIn, conjOut, LinearMap.coe_mk, AddHom.coe_mk]
    rw [orthogonal_conj_cancel hQK, schubertBottomRightBlock_schubertBlockDiag]
  have hproj_diff : projIn (Y - A.map (algebraMap ℝ K)) =
      X - (schubertBottomRightBlock hkm hmn (Qᵀ * A * Q)).map (algebraMap ℝ K) := by
    ext u v; simp only [projIn, Y, LinearMap.coe_mk, AddHom.coe_mk]
    rw [schubertBlockEmbed_def, Matrix.mul_sub, Matrix.sub_mul, orthogonal_conj_cancel hQK]
    have h2 : QKᵀ * A.map (algebraMap ℝ K) * QK = (Qᵀ * A * Q).map (algebraMap ℝ K) := by
      dsimp only [QK]; rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    rw [h2]; simp only [schubertBottomRightBlock_apply, schubertBlockDiag_apply,
      Matrix.sub_apply, Matrix.map_apply]
    split_ifs <;> first | (exfalso; omega) | (congr 1; congr 1 <;> ext <;> simp)
  rw [IsStationaryPoint_def, IsStationaryPoint_def, ← hproj_diff]
  constructor
  · intro hmem
    refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span projIn hmem)
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [schubertQuadVariety_def] at hf
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_filter,
      Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Prod.exists] at hf
    rcases hf with ⟨i, j, hij_out, rfl⟩ | ⟨g, hg, rfl⟩
    · change projIn (polyGradient (schubertRotatedVarMatrix Q i j -
        MvPolynomial.C (if i = j then (if i.1 < k then a else b) else 0)) Y) ∈ _
      rw [hgrad_type1]
      have hzero : projIn (QK * Matrix.single i j (1 : K) * QKᵀ) = 0 := by
        ext u v
        simp only [projIn, LinearMap.coe_mk, AddHom.coe_mk]
        rw [orthogonal_conj_cancel hQK]
        simp only [schubertBottomRightBlock_apply, Matrix.single_apply, Matrix.zero_apply]
        split_ifs with h1
        · obtain ⟨hi, hj⟩ := h1; subst hi hj; dsimp at hij_out; omega
        · rfl
      rw [hzero]; exact Submodule.zero_mem _
    · change projIn (polyGradient (MvPolynomial.bind₁ X_var g) Y) ∈ _
      rw [hgrad_type2]; change projIn (conjOut (polyGradient g X)) ∈ _
      rw [hproj_conjOut]; exact Submodule.subset_span ⟨g, hg, rfl⟩
  · intro hmem
    have hsub : Submodule.span K
        (conjOut '' ((fun g ↦ polyGradient g X) ''
          ((grassmannVariety hlk a b).polys : Set (MvPolynomial (Fin (m - k) × Fin (m - k)) ℝ)))) ≤
        normalSpace (schubertQuadVariety hkl hlm hmn Q a b) Y := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      change QK * schubertBlockDiag hkm hmn 0 0 (polyGradient g X) * QKᵀ ∈ _
      rw [← hgrad_type2 g]
      exact Submodule.subset_span ⟨MvPolynomial.bind₁ X_var g,
        Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, rfl⟩)), rfl⟩
    have hconj_in : conjOut (projIn (Y - A.map (algebraMap ℝ K))) ∈
        normalSpace (schubertQuadVariety hkl hlm hmn Q a b) Y :=
      hsub (Submodule.apply_mem_span_image_of_mem_span conjOut hmem)
    have hrem : (Y - A.map (algebraMap ℝ K)) - conjOut (projIn (Y - A.map (algebraMap ℝ K))) ∈
        normalSpace (schubertQuadVariety hkl hlm hmn Q a b) Y := by
      let W := QKᵀ * (Y - A.map (algebraMap ℝ K)) * QK
      have hW_split : W =
          (∑ i : Fin n, ∑ j : Fin n,
            (if i.1 < k + (n - m) ∨ j.1 < k + (n - m) then W i j else 0) •
              Matrix.single i j (1 : K)) +
          schubertBlockDiag hkm hmn 0 0 (schubertBottomRightBlock hkm hmn W) := by
        ext r c
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
          smul_eq_mul, schubertBlockDiag_apply, schubertBottomRightBlock_apply]
        rw [Finset.sum_eq_single r, Finset.sum_eq_single c]
        · by_cases hrc : r.1 < k + (n - m) ∨ c.1 < k + (n - m)
          · simp only [hrc, ↓reduceIte, true_and, mul_one]; split_ifs
            all_goals first | (exfalso; omega) | simp
          · simp only [hrc, ↓reduceIte, true_and, mul_one, zero_add]
            rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
              dite_eq_left (by omega)]
            congr 1 <;> ext <;> dsimp <;> omega
        · intro j _ hjc; simp [hjc]
        · intro hm; exact absurd (Finset.mem_univ c) hm
        · intro i _ hir; refine Finset.sum_eq_zero fun j _ ↦ by simp [hir]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      have hdecomp : (Y - A.map (algebraMap ℝ K)) - conjOut (projIn (Y - A.map (algebraMap ℝ K))) =
          ∑ i : Fin n, ∑ j : Fin n,
            (if i.1 < k + (n - m) ∨ j.1 < k + (n - m) then W i j else 0) •
              (QK * Matrix.single i j (1 : K) * QKᵀ) := by
        calc (Y - A.map (algebraMap ℝ K)) - conjOut (projIn (Y - A.map (algebraMap ℝ K)))
            = (QK * QKᵀ) * (Y - A.map (algebraMap ℝ K)) * (QK * QKᵀ) -
                QK * schubertBlockDiag hkm hmn 0 0 (schubertBottomRightBlock hkm hmn W) * QKᵀ := by
              rw [hQQt, Matrix.one_mul, Matrix.mul_one]; rfl
          _ = QK * (W - schubertBlockDiag hkm hmn 0 0
                (schubertBottomRightBlock hkm hmn W)) * QKᵀ := by
              conv_rhs => rw [Matrix.mul_sub, Matrix.sub_mul]
              dsimp only [W]; simp only [Matrix.mul_assoc]
          _ = QK * (∑ i : Fin n, ∑ j : Fin n,
                (if i.1 < k + (n - m) ∨ j.1 < k + (n - m) then W i j else 0) •
                  Matrix.single i j (1 : K)) * QKᵀ := by
              congr 1; congr 1; exact sub_eq_of_eq_add hW_split
          _ = ∑ i : Fin n, ∑ j : Fin n,
                (if i.1 < k + (n - m) ∨ j.1 < k + (n - m) then W i j else 0) •
                  (QK * Matrix.single i j (1 : K) * QKᵀ) := by
              simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hij : i.1 < k + (n - m) ∨ j.1 < k + (n - m)
      · simp only [hij, ↓reduceIte]; refine Submodule.smul_mem _ _ ?_; rw [← hgrad_type1 i j]
        exact Submodule.subset_span ⟨_, Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩, rfl⟩)), rfl⟩
      · simp only [hij, ↓reduceIte, zero_smul]; exact Submodule.zero_mem _
    simpa only [sub_add_cancel] using Submodule.add_mem _ hrem hconj_in

/-- Stationarity equivalence between `schubertQuadVariety` and `grassmannVariety` on the
bottom-right `(m - k) × (m - k)` block over `ℂ`. -/
theorem schubert_isStationaryPoint_iff {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (a b : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin (m - k)) (Fin (m - k)) ℂ) :
    IsStationaryPoint (schubertQuadVariety hkl hlm hmn Q a b) (A.map (algebraMap ℝ ℂ))
        (schubertBlockEmbed (le_trans hkl hlm) hmn (Q.map (algebraMap ℝ ℂ))
          (algebraMap ℝ ℂ a) (algebraMap ℝ ℂ b) X) ↔
      IsStationaryPoint (grassmannVariety (Nat.sub_le_sub_right hlm k) a b)
        ((schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q)).map (algebraMap ℝ ℂ)) X :=
  schubert_isStationaryPoint_field_iff (K := ℂ) hkl hlm hmn hQ a b A X

/-- Real stationarity equivalence between `schubertQuadVariety` and `grassmannVariety` on the
bottom-right `(m - k) × (m - k)` block. -/
theorem schubert_isStationaryPoint_real_iff {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (a b : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    IsStationaryPoint (schubertQuadVariety hkl hlm hmn Q a b) A
        (schubertBlockEmbed (le_trans hkl hlm) hmn Q a b X) ↔
      IsStationaryPoint (grassmannVariety (Nat.sub_le_sub_right hlm k) a b)
        (schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q)) X := by
  have h := schubert_isStationaryPoint_field_iff (K := ℝ) hkl hlm hmn hQ a b A X
  simpa [Matrix.map_id] using h

/-- **Proposition 4.6 (Real stationary points) of `arXiv:2502.10336`**: Let `A ∈ Sym^2(ℝ^n)` be
such that the bottom-right `(m - k) × (m - k)` block `B₃₃` of `Qᵀ A Q` has distinct eigenvalues
`B₃₃ = V * diag(λ) * Vᵀ` (`V ∈ O_{m-k}(ℝ)`). Then `Y ∈ Ω_{a,b}(U, W)` is a real stationary point
of `δ_A` if and only if
`Y = schubertBlockEmbed Q a b (V * P_τ * diag(a I_{l-k}, b I_{m-l}) * P_τᵀ * Vᵀ)` for some
`τ ∈ Perm (Fin (m - k))`. -/
theorem schubert_real_stationary_points {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : a ≠ b)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin (m - k)) (Fin (m - k)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (m - k)) ℝ)
    {eig : Fin (m - k) → ℝ} (heig : Function.Injective eig)
    (hB33 : schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q) =
      V * Matrix.diagonal eig * Vᵀ)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    Y ∈ realStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A ↔
      ∃ τ : Equiv.Perm (Fin (m - k)),
        Y = schubertBlockEmbed (le_trans hkl hlm) hmn Q a b
          (V * permMatrix ℝ τ * grassmannDiagMatrix (Nat.sub_le_sub_right hlm k) a b *
            (permMatrix ℝ τ)ᵀ * Vᵀ) := by
  rw [realStationaryPoints_def, Set.mem_ofPred_eq, schubertQuadVariety_realLocus_iff hkl hlm hmn hQ]
  constructor
  · rintro ⟨⟨X, hX, rfl⟩, hstat⟩
    rw [schubert_isStationaryPoint_real_iff hkl hlm hmn hQ] at hstat
    obtain ⟨τ, rfl⟩ := (grassmann_real_stationary_points (Nat.sub_le_sub_right hlm k)
      hab hV heig hB33 _).1 ⟨hX, hstat⟩
    exact ⟨τ, rfl⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨hX, hstat⟩ := (grassmann_real_stationary_points (Nat.sub_le_sub_right hlm k)
      hab hV heig hB33 _).2 ⟨τ, rfl⟩
    exact ⟨⟨_, hX, rfl⟩, (schubert_isStationaryPoint_real_iff hkl hlm hmn hQ a b _ _).2 hstat⟩

/-- **Proposition 4.6 (Real stationary-point count) of `arXiv:2502.10336`**: Under the hypotheses
of `schubert_real_stationary_points`, the set of real stationary points of `δ_A` on
`Ω_{a,b}(U, W)` is finite of cardinality `Nat.choose (m - k) (l - k)`. -/
theorem schubert_real_stationary_points_card {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : a ≠ b)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin (m - k)) (Fin (m - k)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (m - k)) ℝ)
    {eig : Fin (m - k) → ℝ} (heig : Function.Injective eig)
    (hB33 : schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q) =
      V * Matrix.diagonal eig * Vᵀ) :
    (realStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A).Finite ∧
      (realStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A).ncard =
        Nat.choose (m - k) (l - k) := by
  have hkm : k ≤ m := le_trans hkl hlm
  have hlk : l - k ≤ m - k := Nat.sub_le_sub_right hlm k
  let B₃₃ : Matrix (Fin (m - k)) (Fin (m - k)) ℝ :=
    schubertBottomRightBlock hkm hmn (Qᵀ * A * Q)
  let emb : Matrix (Fin (m - k)) (Fin (m - k)) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    schubertBlockEmbed hkm hmn Q a b
  have himg : realStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A =
      emb '' realStationaryPoints (grassmannVariety hlk a b) B₃₃ := by
    ext Y
    rw [schubert_real_stationary_points hkl hlm hmn hab hQ hV heig hB33 Y, Set.mem_image]
    constructor
    · rintro ⟨τ, rfl⟩
      refine ⟨V * permMatrix ℝ τ * grassmannDiagMatrix hlk a b * (permMatrix ℝ τ)ᵀ * Vᵀ,
        (grassmann_real_stationary_points hlk hab hV heig hB33 _).2 ⟨τ, rfl⟩, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨τ, rfl⟩ := (grassmann_real_stationary_points hlk hab hV heig hB33 X).1 hX
      exact ⟨τ, rfl⟩
  obtain ⟨hfin, hcard⟩ := grassmann_real_stationary_points_card hlk hab hV heig hB33
  rw [himg]
  exact ⟨hfin.image emb,
    (Set.ncard_image_of_injective _ (schubertBlockEmbed_injective hkm hmn hQ a b)).trans hcard⟩

/-- **Proposition 4.6 (Complex stationary points) of `arXiv:2502.10336`**: When the symmetric part
of `B₃₃` has distinct eigenvalues `V * diag(eig) * Vᵀ`, every complex stationary point of `δ_A` on
`Ω_{a,b}(U, W)^ℂ` is the complexification of one of the `Nat.choose (m - k) (l - k)` real
stationary points. -/
theorem schubert_complex_stationary_points {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : a ≠ b)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin (m - k)) (Fin (m - k)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (m - k)) ℝ)
    {eig : Fin (m - k) → ℝ} (heig : Function.Injective eig)
    (hS33 : let B₃₃ := schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q)
      (2 : ℝ)⁻¹ • (B₃₃ + B₃₃ᵀ) = V * Matrix.diagonal eig * Vᵀ)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    Y ∈ complexStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A ↔
      ∃ τ : Equiv.Perm (Fin (m - k)),
        Y = schubertBlockEmbed (le_trans hkl hlm) hmn
          (Q.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ a) (algebraMap ℝ ℂ b)
          ((V * permMatrix ℝ τ * grassmannDiagMatrix (Nat.sub_le_sub_right hlm k) a b *
            (permMatrix ℝ τ)ᵀ * Vᵀ).map (algebraMap ℝ ℂ)) := by
  rw [complexStationaryPoints_def, Set.mem_ofPred_eq,
    schubertQuadVariety_complexLocus_iff hkl hlm hmn hQ]
  constructor
  · rintro ⟨⟨X, hX, rfl⟩, hstat⟩
    rw [schubert_isStationaryPoint_iff hkl hlm hmn hQ] at hstat
    obtain ⟨τ, rfl⟩ := (grassmann_complex_stationary_points (Nat.sub_le_sub_right hlm k)
      hab hV heig hS33 _).1 ⟨hX, hstat⟩
    exact ⟨τ, rfl⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨hX, hstat⟩ := (grassmann_complex_stationary_points (Nat.sub_le_sub_right hlm k)
      hab hV heig hS33 _).2 ⟨τ, rfl⟩
    exact ⟨⟨_, hX, rfl⟩, (schubert_isStationaryPoint_iff hkl hlm hmn hQ a b _ _).2 hstat⟩

/-- **Proposition 4.6 (Complex stationary-point count) of `arXiv:2502.10336`**: When the symmetric
part of `B₃₃` has distinct eigenvalues `V * diag(eig) * Vᵀ`, the set of complex stationary points
of `δ_A` on `Ω_{a,b}(U, W)^ℂ` is finite of cardinality `Nat.choose (m - k) (l - k)`. -/
theorem schubert_complex_stationary_points_card {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : a ≠ b)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin (m - k)) (Fin (m - k)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (m - k)) ℝ)
    {eig : Fin (m - k) → ℝ} (heig : Function.Injective eig)
    (hS33 : let B₃₃ := schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q)
      (2 : ℝ)⁻¹ • (B₃₃ + B₃₃ᵀ) = V * Matrix.diagonal eig * Vᵀ) :
    (complexStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A).Finite ∧
      (complexStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A).ncard =
        Nat.choose (m - k) (l - k) := by
  have hkm : k ≤ m := le_trans hkl hlm
  have hlk : l - k ≤ m - k := Nat.sub_le_sub_right hlm k
  let B₃₃ : Matrix (Fin (m - k)) (Fin (m - k)) ℝ :=
    schubertBottomRightBlock hkm hmn (Qᵀ * A * Q)
  let emb : Matrix (Fin (m - k)) (Fin (m - k)) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    schubertBlockEmbed hkm hmn (Q.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ a) (algebraMap ℝ ℂ b)
  have himg : complexStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A =
      emb '' complexStationaryPoints (grassmannVariety hlk a b) B₃₃ := by
    ext Y
    rw [schubert_complex_stationary_points hkl hlm hmn hab hQ hV heig hS33 Y, Set.mem_image]
    constructor
    · rintro ⟨τ, rfl⟩
      refine ⟨(V * permMatrix ℝ τ * grassmannDiagMatrix hlk a b *
          (permMatrix ℝ τ)ᵀ * Vᵀ).map (algebraMap ℝ ℂ),
        (grassmann_complex_stationary_points hlk hab hV heig hS33 _).2 ⟨τ, rfl⟩, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨τ, rfl⟩ := (grassmann_complex_stationary_points hlk hab hV heig hS33 X).1 hX
      exact ⟨τ, rfl⟩
  obtain ⟨hfin, hcard⟩ := grassmann_complex_stationary_points_card hlk hab hV heig hS33
  rw [himg]
  exact ⟨hfin.image emb,
    (Set.ncard_image_of_injective _ (schubertBlockEmbed_injective hkm hmn
      (map_orthogonalGroup_field hQ) _ _)).trans hcard⟩

/-- **Proposition 4.6 (Reality of stationary points) of `arXiv:2502.10336`**: For generic `A`
(such that the symmetric part of `B₃₃` has distinct eigenvalues) and `a ≠ b`, all complex
stationary points of `δ_A : Ω_{a,b}(U, W)^ℂ → ℂ` are contained in `Ω_{a,b}(U, W)`. -/
theorem schubert_stationary_points_real {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : a ≠ b)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hsep : let B₃₃ := schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q)
      ((2 : ℝ)⁻¹ • (B₃₃ + B₃₃ᵀ)).charpoly.Separable) :
    complexStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A ⊆
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ ℂ)) ''
        (schubertQuadVariety hkl hlm hmn Q a b).realLocus := by
  intro Y hY
  rw [complexStationaryPoints_def, Set.mem_ofPred_eq,
    schubertQuadVariety_complexLocus_iff hkl hlm hmn hQ] at hY
  rcases hY with ⟨⟨X, hX, rfl⟩, hstat⟩
  rw [schubert_isStationaryPoint_iff hkl hlm hmn hQ] at hstat
  obtain ⟨X₀, hX₀, rfl⟩ := grassmann_stationary_points_real
    (Nat.sub_le_sub_right hlm k) hab hsep ⟨hX, hstat⟩
  refine ⟨schubertBlockEmbed (le_trans hkl hlm) hmn Q a b X₀,
    (schubertQuadVariety_realLocus_iff hkl hlm hmn hQ a b _).2 ⟨X₀, hX₀, rfl⟩, ?_⟩
  rw [schubertBlockEmbed_def, schubertBlockEmbed_def]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, schubertBlockDiag_apply,
    map_sum, map_mul]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (· * _) (Finset.sum_congr rfl fun s _ ↦ ?_)
  congr 1; split_ifs <;> simp

/-- Zariski-generic ED degree witness for `schubertQuadVariety hkl hlm hmn Q a b`. -/
theorem schubert_hasZariskiGenericEDDegree {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : a ≠ b)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    HasZariskiGenericEDDegree (schubertQuadVariety hkl hlm hmn Q a b)
      (Nat.choose (m - k) (l - k)) := by
  have hkm : k ≤ m := le_trans hkl hlm
  have hlk : l - k ≤ m - k := Nat.sub_le_sub_right hlm k
  obtain ⟨g₀, hg₀_ne, hg₀⟩ := grassmann_hasZariskiGenericEDDegree hlk hab
  have hQid : Q.map (RingHom.id ℝ) = Q := by ext i j; simp
  let σ : Fin (m - k) × Fin (m - k) → MvPolynomial (Fin n × Fin n) ℝ := fun uv ↦
    schubertRotatedVarMatrix Q ⟨k + (n - m) + uv.1.1, by omega⟩ ⟨k + (n - m) + uv.2.1, by omega⟩
  have hev_σ : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (uv : Fin (m - k) × Fin (m - k)),
      MvPolynomial.eval (fun idx ↦ M idx.1 idx.2) (σ uv) =
        schubertBottomRightBlock hkm hmn (Qᵀ * M * Q) uv.1 uv.2 := by
    intro M uv
    have hZuv := congrFun (congrFun (eval_schubertRotatedVarMatrix (K := ℝ) Q M)
      ⟨k + (n - m) + uv.1.1, by omega⟩) ⟨k + (n - m) + uv.2.1, by omega⟩
    simp only [Matrix.map_apply, MvPolynomial.eval_map, Algebra.algebraMap_self,
      MvPolynomial.eval₂_id, hQid] at hZuv
    rw [hZuv]; rfl
  refine ⟨MvPolynomial.bind₁ σ g₀, ?_, ?_⟩
  · intro hbind0; apply hg₀_ne; refine MvPolynomial.funext fun x ↦ ?_
    let B₀ : Matrix (Fin (m - k)) (Fin (m - k)) ℝ := Matrix.of fun u v ↦ x (u, v)
    let A₀ : Matrix (Fin n) (Fin n) ℝ := Q * schubertBlockDiag hkm hmn 0 0 B₀ * Qᵀ
    have hev₀ : ∀ uv, MvPolynomial.eval (fun idx ↦ A₀ idx.1 idx.2) (σ uv) = x uv := by
      intro uv; rw [hev_σ]; dsimp only [A₀]; rw [orthogonal_conj_cancel hQ]
      exact congrFun (congrFun
        (schubertBottomRightBlock_schubertBlockDiag hkm hmn 0 0 B₀) uv.1) uv.2
    have h0 := congrArg (MvPolynomial.eval₂Hom (RingHom.id ℝ) fun idx ↦ A₀ idx.1 idx.2) hbind0
    rw [MvPolynomial.eval₂Hom_bind₁, map_zero] at h0
    simpa [MvPolynomial.coe_eval₂Hom, hev₀] using h0
  · intro A hA_ne
    let B₃₃ : Matrix (Fin (m - k)) (Fin (m - k)) ℝ :=
      schubertBottomRightBlock hkm hmn (Qᵀ * A * Q)
    have hB₃₃_ne : MvPolynomial.eval (fun uv ↦ B₃₃ uv.1 uv.2) g₀ ≠ 0 := by
      change (MvPolynomial.eval₂Hom (RingHom.id ℝ) fun idx ↦ A idx.1 idx.2)
        (MvPolynomial.bind₁ σ g₀) ≠ 0 at hA_ne
      rw [MvPolynomial.eval₂Hom_bind₁] at hA_ne
      simpa [MvPolynomial.coe_eval₂Hom, hev_σ A] using hA_ne
    obtain ⟨hfin, hcard⟩ := hg₀ B₃₃ hB₃₃_ne
    let emb : Matrix (Fin (m - k)) (Fin (m - k)) ℂ → Matrix (Fin n) (Fin n) ℂ :=
      schubertBlockEmbed hkm hmn (Q.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ a) (algebraMap ℝ ℂ b)
    have himg : complexStationaryPoints (schubertQuadVariety hkl hlm hmn Q a b) A =
        emb '' complexStationaryPoints (grassmannVariety hlk a b) B₃₃ := by
      ext Y
      rw [complexStationaryPoints_def, Set.mem_ofPred_eq,
        schubertQuadVariety_complexLocus_iff hkl hlm hmn hQ]
      simp only [Set.mem_image, complexStationaryPoints_def, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨X, hX, hY⟩, hstat⟩ ↦
          ⟨X, ⟨hX, (schubert_isStationaryPoint_iff hkl hlm hmn hQ a b A X).1 (hY ▸ hstat)⟩,
            hY.symm⟩,
        fun ⟨X, ⟨hX, hstat⟩, hY⟩ ↦
          ⟨⟨X, hX, hY.symm⟩,
            hY ▸ (schubert_isStationaryPoint_iff hkl hlm hmn hQ a b A X).2 hstat⟩⟩
    rw [himg]
    exact ⟨hfin.image emb,
      (Set.ncard_image_of_injective _ (schubertBlockEmbed_injective hkm hmn
        (map_orthogonalGroup_field hQ) _ _)).trans hcard⟩

/-- **Corollary 4.5 of `arXiv:2502.10336`**:
`ED(Ω_{a,b}(U, W)) = Nat.choose (m - k) (l - k)`. -/
theorem schubert_edDegree {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : a ≠ b)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    edDegree (schubertQuadVariety hkl hlm hmn Q a b) = Nat.choose (m - k) (l - k) :=
  edDegree_eq_of_hasZariskiGenericEDDegree
    (schubert_hasZariskiGenericEDDegree hkl hlm hmn hab hQ)

/-- Block-3 Frobenius reduction for symmetric matrices: for `A ∈ Sym^2(ℝ^n)`, `X ∈ Sym^2(ℝ^{m-k})`,
and `B = Qᵀ A Q` with bottom-right `(m - k) × (m - k)` block `B₃₃`, the squared distance
`frobeniusSq (A - schubertBlockEmbed hkm hmn Q a b X)` equals a constant independent of `X`
plus `frobeniusSq (B₃₃ - X)` (proof of Corollary 4.5 & Corollary 4.7 of `arXiv:2502.10336`). -/
theorem frobeniusSq_sub_schubertBlockEmbed {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (a b : ℝ) {X : Matrix (Fin (m - k)) (Fin (m - k)) ℝ} (hX : X.IsSymm) :
    let B := Qᵀ * A * Q
    let B₃₃ := schubertBottomRightBlock hkm hmn B
    frobeniusSq (A - schubertBlockEmbed hkm hmn Q a b X) =
      frobeniusSq (B.submatrix (fun i : Fin k ↦ ⟨i.1, by omega⟩)
          (fun j : Fin k ↦ ⟨j.1, by omega⟩) - a • 1) +
        2 * frobeniusSq (B.submatrix (fun i : Fin k ↦ ⟨i.1, by omega⟩)
          (fun j : Fin (n - m) ↦ ⟨k + j.1, by omega⟩)) +
        2 * frobeniusSq (B.submatrix (fun i : Fin k ↦ ⟨i.1, by omega⟩)
          (fun j : Fin (m - k) ↦ ⟨k + (n - m) + j.1, by omega⟩)) +
        frobeniusSq (B.submatrix (fun i : Fin (n - m) ↦ ⟨k + i.1, by omega⟩)
          (fun j : Fin (n - m) ↦ ⟨k + j.1, by omega⟩) - b • 1) +
        2 * frobeniusSq (B.submatrix (fun i : Fin (n - m) ↦ ⟨k + i.1, by omega⟩)
          (fun j : Fin (m - k) ↦ ⟨k + (n - m) + j.1, by omega⟩)) +
        frobeniusSq (B₃₃ - X) := by
  intro B B₃₃
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hconj : A - schubertBlockEmbed hkm hmn Q a b X =
      Q * (B - schubertBlockDiag hkm hmn a b X) * Qᵀ := by
    rw [schubertBlockEmbed_def]
    dsimp only [B]
    conv_lhs => rw [← Matrix.one_mul A, ← Matrix.mul_one A, ← hQQt]
    rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
  rw [hconj, frobeniusSq_orthogonal_conj hQ hQ]
  let e : Fin k ⊕ Fin (n - m) ⊕ Fin (m - k) ≃ Fin n :=
    { toFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr (Sum.inl j) => ⟨k + j.1, by omega⟩
        | Sum.inr (Sum.inr r) => ⟨k + (n - m) + r.1, by omega⟩
      invFun := fun i ↦
        if hi1 : i.1 < k then Sum.inl ⟨i.1, hi1⟩
        else if hi2 : i.1 < k + (n - m) then Sum.inr (Sum.inl ⟨i.1 - k, by omega⟩)
        else Sum.inr (Sum.inr ⟨i.1 - (k + (n - m)), by omega⟩)
      left_inv := fun s ↦ by
        rcases s with i | (j | r)
        · simp [i.2]
        · dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; congr 1; ext; simp
        · dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 2; ext; simp
      right_inv := fun i ↦ by dsimp only; split_ifs <;> first | rfl | (ext; dsimp; omega) }
  let M : Matrix (Fin k ⊕ Fin (n - m) ⊕ Fin (m - k)) (Fin k ⊕ Fin (n - m) ⊕ Fin (m - k)) ℝ :=
    (B - schubertBlockDiag hkm hmn a b X).submatrix e e
  have hB_symm : B.IsSymm := by
    dsimp only [B]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hD_symm : (schubertBlockDiag hkm hmn a b X).IsSymm :=
    (schubertBlockDiag_isSymm_iff hkm hmn a b X).2 hX
  have hM_symm : M.IsSymm := by
    ext s₁ s₂; simp only [M, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.sub_apply]
    rw [hB_symm.apply (e s₂) (e s₁), hD_symm.apply (e s₂) (e s₁)]
  have hfrob_reidx : frobeniusSq (B - schubertBlockDiag hkm hmn a b X) = frobeniusSq M := by
    simp only [frobeniusSq_eq_sum, M, Matrix.submatrix_apply]; symm
    exact Fintype.sum_bijective e e.bijective _ _ fun _ ↦
      Fintype.sum_bijective e e.bijective _ _ fun _ ↦ rfl
  rw [hfrob_reidx, frobeniusSq_symm_block_three hM_symm]
  iterate 5 apply congrArg₂ (· + ·)
  · congr 1; ext i j
    simp [M, e, schubertBlockDiag_apply, i.2, Fin.ext_iff, Matrix.one_apply]
  · congr 2; ext i j
    simp [M, e, schubertBlockDiag_apply, i.2, Fin.ext_iff, show i.1 ≠ k + j.1 by omega]
  · congr 2; ext i j
    simp [M, e, schubertBlockDiag_apply, i.2, Fin.ext_iff, show i.1 ≠ k + (n - m) + j.1 by omega]
  · congr 1; ext i j
    simp only [M, e, Equiv.coe_fn_mk, Matrix.submatrix_apply, Matrix.sub_apply,
      schubertBlockDiag_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff,
      show ¬ k + i.1 < k by omega, show k + i.1 < k + (n - m) by omega, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | ring
  · congr 2; ext i j
    simp [M, e, schubertBlockDiag_apply, Fin.ext_iff, show ¬ k + i.1 < k by omega,
      show k + i.1 < k + (n - m) by omega, show k + i.1 ≠ k + (n - m) + j.1 by omega]
  · congr 1; ext u v
    simp only [M, e, Equiv.coe_fn_mk, B₃₃, schubertBottomRightBlock_apply, Matrix.submatrix_apply,
      Matrix.sub_apply, schubertBlockDiag_apply]
    split_ifs with h1 h2 h3
    all_goals first | (exfalso; omega) | (congr 2 <;> ext <;> simp)

/-- **Corollary 4.7 of `arXiv:2502.10336` (Nearest point on a Schubert variety)**:
For `A ∈ Sym^2(ℝ^n)` whose bottom-right `(m - k) × (m - k)` block `B₃₃` of `Qᵀ A Q` has
eigenvalue decomposition `B₃₃ = V * diag(λ_1, …, λ_{m - k}) * Vᵀ` with `λ_1 > ⋯ > λ_{m - k}`
and `a > b`, `Y_* = schubertBlockEmbed Q a b (V * diag(a I_{l - k}, b I_{m - l}) * Vᵀ)` is the
unique global minimizer of `‖A - Y‖²` over `Y ∈ Ω_{a,b}(U, W)`. -/
theorem schubert_nearest_point {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : b < a)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {V : Matrix (Fin (m - k)) (Fin (m - k)) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin (m - k)) ℝ)
    {eig : Fin (m - k) → ℝ} (heig : StrictAnti eig)
    (hB33 : schubertBottomRightBlock (le_trans hkl hlm) hmn (Qᵀ * A * Q) =
      V * Matrix.diagonal eig * Vᵀ) :
    let Y₀ := schubertBlockEmbed (le_trans hkl hlm) hmn Q a b
      (V * grassmannDiagMatrix (Nat.sub_le_sub_right hlm k) a b * Vᵀ)
    Y₀ ∈ (schubertQuadVariety hkl hlm hmn Q a b).realLocus ∧
      ∀ Y ∈ (schubertQuadVariety hkl hlm hmn Q a b).realLocus,
        frobeniusSq (A - Y₀) ≤ frobeniusSq (A - Y) ∧
          (frobeniusSq (A - Y₀) = frobeniusSq (A - Y) → Y = Y₀) := by
  intro Y₀
  let X₀ := V * grassmannDiagMatrix (Nat.sub_le_sub_right hlm k) a b * Vᵀ
  obtain ⟨hX₀_mem, hX₀_min⟩ := grassmann_nearest_point (Nat.sub_le_sub_right hlm k) hab hV heig hB33
  refine ⟨(schubertQuadVariety_realLocus_iff hkl hlm hmn hQ a b Y₀).2 ⟨X₀, hX₀_mem, rfl⟩,
    fun Y hY ↦ ?_⟩
  obtain ⟨X, hX_mem, rfl⟩ := (schubertQuadVariety_realLocus_iff hkl hlm hmn hQ a b Y).1 hY
  have hred₀ := frobeniusSq_sub_schubertBlockEmbed (le_trans hkl hlm) hmn hQ hA a b
    ((grassmannVariety_realLocus_iff (Nat.sub_le_sub_right hlm k) a b X₀).1 hX₀_mem).1
  have hred := frobeniusSq_sub_schubertBlockEmbed (le_trans hkl hlm) hmn hQ hA a b
    ((grassmannVariety_realLocus_iff (Nat.sub_le_sub_right hlm k) a b X).1 hX_mem).1
  obtain ⟨hle, heq_imp⟩ := hX₀_min X hX_mem
  exact ⟨by dsimp only [Y₀, X₀]; linarith,
    fun heq ↦ congrArg _ (heq_imp (by dsimp only [Y₀, X₀] at heq; linarith))⟩

/-- Non-degenerate joint-hypothesis witness (`k = 1, l = 2, m = 4, n = 5`, `a = 3 > b = 1`,
`Q = I_5`, `A = diag(7, 6, 5, 4, 2)`) instantiating `schubert_edDegree` (`ED = C(3, 1) = 3`),
`schubert_real_stationary_points`, and `schubert_nearest_point` on `Ω_{3,1}(U, W)`. -/
theorem schubert_nondegenerate_witness :
    let Q : Matrix (Fin 5) (Fin 5) ℝ := 1
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![7, 6, 5, 4, 2]
    let Y₀ : Matrix (Fin 5) (Fin 5) ℝ :=
      schubertBlockEmbed (by decide : 1 ≤ 4) (by decide : 4 ≤ 5) Q 3 1
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) *
          grassmannDiagMatrix (by decide : 2 - 1 ≤ 4 - 1) 3 1 *
          (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)
    edDegree (schubertQuadVariety (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
        (by decide : 4 ≤ 5) Q 3 1) = 3 ∧
      Y₀ ∈ (schubertQuadVariety (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
        (by decide : 4 ≤ 5) Q 3 1).realLocus ∧
      ∀ Y ∈ (schubertQuadVariety (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
          (by decide : 4 ≤ 5) Q 3 1).realLocus,
        frobeniusSq (A - Y₀) ≤ frobeniusSq (A - Y) ∧
          (frobeniusSq (A - Y₀) = frobeniusSq (A - Y) → Y = Y₀) := by
  intro Q A Y₀
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 5) ℝ := OneMemClass.one_mem _
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have hV : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    OneMemClass.one_mem _
  let eig : Fin 3 → ℝ := ![5, 4, 2]
  have heig : StrictAnti eig :=
    Fin.strictAnti_iff_succ_lt.2 fun i ↦ by
      fin_cases i
      · change (4 : ℝ) < 5; norm_num
      · change (2 : ℝ) < 4; norm_num
  have hB33 : schubertBottomRightBlock (by decide : 1 ≤ 4) (by decide : 4 ≤ 5) (Qᵀ * A * Q) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal eig *
        (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    ext u v
    simp only [Q, A, eig, schubertBottomRightBlock_apply, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.diagonal_apply]
    fin_cases u <;> fin_cases v <;> simp
  have hed := schubert_edDegree (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) (by decide : 4 ≤ 5)
    (by norm_num : (3 : ℝ) ≠ 1) hQ
  have hnear := schubert_nearest_point (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
    (by decide : 4 ≤ 5) (by norm_num : (1 : ℝ) < 3) hQ hA hV heig hB33
  exact ⟨by simpa using hed, hnear⟩

end SchubertEDDegreeAndNearestPoint

end Papers.arxiv_2502_10336
