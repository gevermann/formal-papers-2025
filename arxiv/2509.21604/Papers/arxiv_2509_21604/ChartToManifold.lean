module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.Basic
public import Papers.arxiv_2509_21604.CriticalChartAsymptotics
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# Noncritical Chart Asymptotics and Riemannian Submanifold Coordinate Identity (`Section 3.4`)

Section 3.4 (`integrals_en_7_.tex` lines 501–507) of Alexey Elokhin, *Asymptotics for a class of
singular integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`):

* `Papers.arxiv_2509_21604.gram_det_orthogonal_hyperplane_eq`: exact Riemannian linear algebra
  identity comparing the induced metric Gram determinant on `v^\perp \subset \mathbb{R}^d`
  with the ambient metric determinant `\det g` and the covector norm `\|v\|_{g^{-1}}`
  (`integrals_en_7_.tex` lines 503–507).
* `Papers.arxiv_2509_21604.localChart_noncritical_asymptotic_bound_uniform` and
  `Papers.arxiv_2509_21604.localChart_noncritical_asymptotic_bound`: asymptotic bound
  `\eqref{I_a_final}` for a local chart containing no critical zeros of `\Omega`.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section OrthogonalHyperplaneGram

variable {d : ℕ}

/-- **Orthogonal hyperplane Gram determinant identity (`integrals_en_7_.tex` lines 503–507)**:
for any symmetric positive-definite matrix `G : Matrix (Fin d) (Fin d) ℝ`, nonzero vector
`v : Fin d → ℝ`, and basis `b` of the Euclidean orthogonal hyperplane
`K = (Submodule.span ℝ {WithLp.toLp 2 v})ᗮ`, the `G`-Gram determinant of `b` and the Euclidean
Gram determinant of `b` satisfy
`\sqrt{\det \mathrm{Gram}_G(b)} \cdot \|v\|_{\mathbb{R}^d} =
 \sqrt{\det G} \cdot \sqrt{v \cdot (G^{-1} *ᵥ v)} \cdot
   \sqrt{\det \mathrm{Gram}_{\mathbb{R}^d}(b)}`.
-/
theorem gram_det_orthogonal_hyperplane_eq
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    {v : Fin d → ℝ} (hv : v ≠ 0)
    (b : Module.Basis (Fin (d - 1)) ℝ
      (Submodule.span ℝ {WithLp.toLp 2 v})ᗮ) :
    Real.sqrt (Matrix.of fun i j : Fin (d - 1) ↦
        (b i).1.ofLp ⬝ᵥ (G *ᵥ (b j).1.ofLp)).det * ‖WithLp.toLp 2 v‖ =
      Real.sqrt G.det * Real.sqrt (v ⬝ᵥ (G⁻¹ *ᵥ v)) *
        Real.sqrt (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det := by
  let vE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℝ {vE})ᗮ
  have hvE : vE ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h0
  have hv_norm_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE
  have hK_eq_orth : K = (Submodule.span ℝ {vE})ᗮ := rfl
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    simp only [not_le, Nat.lt_one_iff] at hd0
    subst hd0
    exact hv (Subsingleton.elim v 0)
  have hG_symm : G.transpose = G := by
    ext i j
    simpa only [Matrix.transpose_apply, star_trivial] using (hG.isHermitian.apply j i).symm
  have hGGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have hGinv_pos : G⁻¹.PosDef := hG.inv
  let q_val : ℝ := v ⬝ᵥ (G⁻¹ *ᵥ v)
  have hq_pos : 0 < q_val := by
    let v₀ : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm v
    have hv₀ : v₀ ≠ 0 := fun h ↦ hv (by ext i; exact congrArg (fun f : Fin d →₀ ℝ ↦ f i) h)
    have h1 := hGinv_pos.2 hv₀
    simpa [q_val, v₀, Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      using h1
  let u₀ : Fin d → ℝ := G⁻¹ *ᵥ v
  let u₀E : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u₀
  have hu₀_inner_v : inner ℝ vE u₀E = q_val := by
    simp only [vE, u₀E, q_val, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hu₀_G_u₀ : u₀ ⬝ᵥ (G *ᵥ u₀) = q_val := by
    have hGu₀ : G *ᵥ u₀ = v := by
      dsimp only [u₀]
      rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec]
    rw [hGu₀, dotProduct_comm]
  have hu₀_G_K : ∀ i : Fin (d - 1), u₀ ⬝ᵥ (G *ᵥ (b i).1.ofLp) = 0 := by
    intro i
    have h1 : u₀ ⬝ᵥ (G *ᵥ (b i).1.ofLp) = (G.transpose *ᵥ u₀) ⬝ᵥ (b i).1.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, hG_symm]
    have hGu₀ : G *ᵥ u₀ = v := by
      dsimp only [u₀]
      rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec]
    rw [hGu₀]
    have hi : inner ℝ vE (b i).1 = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).2
    simp only [vE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] at hi ⊢
    simpa only [mul_comm] using hi
  -- Build the `d`-element tuple `(u₀E, b 0, ..., b (d - 2))` and prove it is a basis of `ℝ^d`.
  let vecs : Unit ⊕ Fin (d - 1) → EuclideanSpace ℝ (Fin d) :=
    Sum.elim (fun _ ↦ u₀E) (fun i ↦ (b i).1)
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hinner := congrArg (inner ℝ vE) hc
    rw [inner_zero_right, inner_sum, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton] at hinner
    have hsumK : ∑ i : Fin (d - 1), inner ℝ vE (c (Sum.inr i) • vecs (Sum.inr i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_right]
      have hi : inner ℝ vE (b i).1 = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).2
      simp [vecs, hi]
    rw [hsumK, add_zero, inner_smul_right] at hinner
    have hc0 : c (Sum.inl ()) = 0 := by
      rcases mul_eq_zero.mp hinner with h0 | hq0
      · exact h0
      · exfalso
        change inner ℝ vE u₀E = 0 at hq0
        linarith
    intro p
    rcases p with ⟨⟩ | i
    · exact hc0
    · rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hc0, zero_smul,
        zero_add] at hc
      have hK_sum : (∑ j : Fin (d - 1), c (Sum.inr j) • b j : K).1 = 0 := by
        simpa [vecs, Submodule.coe_sum] using hc
      have hK_zero : ∑ j : Fin (d - 1), c (Sum.inr j) • b j = 0 := Subtype.ext hK_sum
      exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ c (Sum.inr j)) hK_zero i
  have hcard : Fintype.card (Unit ⊕ Fin (d - 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, finrank_euclideanSpace_fin]
    omega
  let b₀ : Module.Basis (Unit ⊕ Fin (d - 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb₀_apply : ∀ p, b₀ p = vecs p := fun p ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) p
  -- Relate the `G`-Gram determinant and Euclidean Gram determinant of `b₀`:
  -- `\det \mathrm{Gram}_G(b_0) = (\det G) \cdot \det \mathrm{Gram}_{\mathbb{R}^d}(b_0)`.
  let e_idx : (Unit ⊕ Fin (d - 1)) ≃ Fin d := Fintype.equivFinOfCardEq (by
    rw [hcard, finrank_euclideanSpace_fin])
  let Bmat : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun k j ↦ (b₀ (e_idx.symm j)).ofLp k
  have hgramG_mat : (Matrix.of fun p q ↦ (b₀ p).ofLp ⬝ᵥ (G *ᵥ (b₀ q).ofLp)).det =
      (Bmat.transpose * G * Bmat).det := by
    have hsub : (Matrix.of fun p q ↦ (b₀ p).ofLp ⬝ᵥ (G *ᵥ (b₀ q).ofLp)) =
        (Bmat.transpose * G * Bmat).submatrix e_idx e_idx := by
      ext p q
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Bmat, dotProduct, Matrix.mulVec]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hgramE_mat : (Matrix.gram ℝ b₀).det = (Bmat.transpose * Bmat).det := by
    have hsub : Matrix.gram ℝ b₀ = (Bmat.transpose * Bmat).submatrix e_idx e_idx := by
      ext p q
      simp only [Matrix.gram_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.transpose_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      dsimp only [Bmat]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hdet_G_E : (Matrix.of fun p q ↦ (b₀ p).ofLp ⬝ᵥ (G *ᵥ (b₀ q).ofLp)).det =
      G.det * (Matrix.gram ℝ b₀).det := by
    rw [hgramG_mat, hgramE_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    ring
  -- Block diagonal evaluation of `\det \mathrm{Gram}_G(b_0)`.
  let M_G_K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
    Matrix.of fun i j ↦ (b i).1.ofLp ⬝ᵥ (G *ᵥ (b j).1.ofLp)
  have hdet_G_block : (Matrix.of fun p q ↦ (b₀ p).ofLp ⬝ᵥ (G *ᵥ (b₀ q).ofLp)).det =
      q_val * M_G_K.det := by
    have hblk : (Matrix.of fun p q ↦ (b₀ p).ofLp ⬝ᵥ (G *ᵥ (b₀ q).ofLp)) =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ q_val) 0 0 M_G_K := by
      ext (⟨⟩ | i) (⟨⟩ | j)
      · simp only [Matrix.of_apply, hb₀_apply, vecs, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
        exact hu₀_G_u₀
      · simp only [Matrix.of_apply, hb₀_apply, vecs, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact hu₀_G_K j
      · simp only [Matrix.of_apply, hb₀_apply, vecs, Sum.elim_inr, Sum.elim_inl,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm, dotProduct_comm]
        exact hu₀_G_K i
      · simp [hb₀_apply, vecs, M_G_K]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    simp
  -- Orthonormal frame `\tilde{b}` adapted to `\mathbb{R} vE \oplus K` to evaluate
  -- `\det \mathrm{Gram}_{\mathbb{R}^d}(b_0)`.
  let u_K : OrthonormalBasis (Fin (d - 1)) ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex (Fintype.equivFinOfCardEq (by
      have hdimK : Module.finrank ℝ K = d - 1 := by
        have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {vE})
        rw [← hK_eq_orth, finrank_span_singleton hvE, finrank_euclideanSpace_fin] at h
        omega
      rw [hdimK, Fintype.card_fin]))
  let n_v : EuclideanSpace ℝ (Fin d) := ‖vE‖⁻¹ • vE
  have hn_norm : ‖n_v‖ = 1 := by
    dsimp only [n_v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm_pos.ne']
  let orth_vecs : Unit ⊕ Fin (d - 1) → EuclideanSpace ℝ (Fin d) :=
    Sum.elim (fun _ ↦ n_v) (fun i ↦ (u_K i).1)
  have horthonorm : Orthonormal ℝ orth_vecs := by
    rw [orthonormal_iff_ite]
    rintro (⟨⟩ | i) (⟨⟩ | j)
    · simp [orth_vecs, hn_norm]
    · simp only [orth_vecs, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte, n_v,
        inner_smul_left, RCLike.conj_to_real]
      have hj : inner ℝ vE (u_K j).1 = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (u_K j).2
      rw [hj, mul_zero]
    · simp only [orth_vecs, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte, n_v,
        inner_smul_right]
      have hi : inner ℝ vE (u_K i).1 = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (u_K i).2
      rw [real_inner_comm, hi, mul_zero]
    · simp only [orth_vecs, Sum.elim_inr, Sum.inr.injEq]
      exact orthonormal_iff_ite.mp u_K.orthonormal i j
  let b_orth : OrthonormalBasis (Unit ⊕ Fin (d - 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
    OrthonormalBasis.mk horthonorm
      (horthonorm.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  have hb_orth_apply : ∀ p, b_orth p = orth_vecs p := fun p ↦ by
    dsimp only [b_orth]
    exact congrFun (OrthonormalBasis.coe_mk horthonorm _) p
  let Tmat : Matrix (Unit ⊕ Fin (d - 1)) (Unit ⊕ Fin (d - 1)) ℝ :=
    b_orth.toBasis.toMatrix b₀
  have hgramE_T : (Matrix.gram ℝ b₀).det = Tmat.det ^ 2 := by
    have h1 : Matrix.gram ℝ b₀ = Tmat.transpose * Tmat := by
      ext p q
      have hp : b₀ p = ∑ k, Tmat k p • b_orth k := by
        simpa [Tmat, Basis.toMatrix_apply] using (b_orth.toBasis.sum_repr (b₀ p)).symm
      have hq : b₀ q = ∑ l, Tmat l q • b_orth l := by
        simpa [Tmat, Basis.toMatrix_apply] using (b_orth.toBasis.sum_repr (b₀ q)).symm
      simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply]
      conv_lhs => rw [hp, hq]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        orthonormal_iff_ite.mp b_orth.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
  let T_K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := u_K.toBasis.toMatrix b
  have hT_det : Tmat.det = (q_val / ‖vE‖) * T_K.det := by
    have hT_blk : Tmat =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ q_val / ‖vE‖)
          0
          (Matrix.of fun (i : Fin (d - 1)) (_ : Unit) ↦
            b_orth.toBasis.repr (b₀ (Sum.inl ())) (Sum.inr i))
          T_K := by
      ext (⟨⟩ | i) (⟨⟩ | j)
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
        change b_orth.repr (b₀ (Sum.inl ())) (Sum.inl ()) = q_val / ‖vE‖
        rw [b_orth.repr_apply_apply, hb_orth_apply, hb₀_apply]
        simp only [orth_vecs, vecs, Sum.elim_inl, n_v, inner_smul_left, RCLike.conj_to_real,
          hu₀_inner_v]
        ring
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        change b_orth.repr (b₀ (Sum.inr j)) (Sum.inl ()) = 0
        rw [b_orth.repr_apply_apply, hb_orth_apply, hb₀_apply]
        simp only [orth_vecs, vecs, Sum.elim_inl, Sum.elim_inr, n_v, inner_smul_left,
          RCLike.conj_to_real]
        have hj : inner ℝ vE (b j).1 = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).2
        rw [hj, mul_zero]
      · rfl
      · simp only [Matrix.fromBlocks_apply₂₂]
        change b_orth.repr (b₀ (Sum.inr j)) (Sum.inr i) = u_K.repr (b j) i
        rw [b_orth.repr_apply_apply, u_K.repr_apply_apply, hb_orth_apply, hb₀_apply]
        simp only [orth_vecs, vecs, Sum.elim_inr]
        rfl
    rw [hT_blk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    simp
  have hgramE_K : (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det = T_K.det ^ 2 := by
    have h1 : Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1) = T_K.transpose * T_K := by
      ext i j
      simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have hi : b i = ∑ k, u_K.repr (b i) k • u_K k := (u_K.sum_repr (b i)).symm
      have hj : b j = ∑ l, u_K.repr (b j) l • u_K l := (u_K.sum_repr (b j)).symm
      have hi1 : (b i).1 = ∑ k, u_K.repr (b i) k • (u_K k).1 := by
        simpa [Submodule.coe_sum] using congrArg Subtype.val hi
      have hj1 : (b j).1 = ∑ l, u_K.repr (b j) l • (u_K l).1 := by
        simpa [Submodule.coe_sum] using congrArg Subtype.val hj
      conv_lhs => rw [hi1, hj1]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have horth : ∀ l : Fin (d - 1), inner ℝ (u_K l).1 (u_K k).1 = if l = k then 1 else 0 :=
        fun l ↦ by simpa [orthonormal_iff_ite] using orthonormal_iff_ite.mp u_K.orthonormal l k
      have hsum_k : ∑ l : Fin (d - 1), u_K.repr (b i) l * inner ℝ (u_K l).1 (u_K k).1 =
          u_K.repr (b i) k := by
        simp_rw [horth]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_k]
      change u_K.repr (b j) k * u_K.repr (b i) k =
        u_K.toBasis.repr (b i) k * u_K.toBasis.repr (b j) k
      exact mul_comm _ _
    rw [h1, Matrix.det_mul, Matrix.det_transpose, sq]
  have hdet_E_rel : (Matrix.gram ℝ b₀).det =
      (q_val / ‖vE‖) ^ 2 * (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det := by
    rw [hgramE_T, hT_det, hgramE_K]
    ring
  have hsq_eq : M_G_K.det =
      G.det * (q_val / ‖vE‖ ^ 2) * (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det := by
    have h1 : q_val * M_G_K.det =
        q_val * (G.det * (q_val / ‖vE‖ ^ 2) *
          (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det) := by
      calc q_val * M_G_K.det
          = G.det * (Matrix.gram ℝ b₀).det := by rw [← hdet_G_block, hdet_G_E]
        _ = G.det * ((q_val / ‖vE‖) ^ 2 *
              (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det) := by rw [hdet_E_rel]
        _ = q_val * (G.det * (q_val / ‖vE‖ ^ 2) *
              (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det) := by ring
    exact mul_left_cancel₀ hq_pos.ne' h1
  have hG_det_nn : 0 ≤ G.det := hG.det_pos.le
  have hgramE_nn : 0 ≤ (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det :=
    (Matrix.posDef_gram_of_linearIndependent (by
      have hli1 : LinearIndependent ℝ (fun i : Fin (d - 1) ↦ (b i).1) :=
        b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
      exact hli1)).det_pos.le
  calc Real.sqrt M_G_K.det * ‖vE‖
      = Real.sqrt (G.det * (q_val / ‖vE‖ ^ 2) *
          (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det) * ‖vE‖ := by rw [hsq_eq]
    _ = (Real.sqrt G.det * (Real.sqrt q_val / ‖vE‖) *
          Real.sqrt (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det) * ‖vE‖ := by
        rw [Real.sqrt_mul (mul_nonneg hG_det_nn (div_nonneg hq_pos.le (sq_nonneg _))),
          Real.sqrt_mul hG_det_nn, Real.sqrt_div hq_pos.le, Real.sqrt_sq hv_norm_pos.le]
    _ = Real.sqrt G.det * Real.sqrt q_val *
          Real.sqrt (Matrix.gram ℝ (fun i : Fin (d - 1) ↦ (b i).1)).det := by
        field_simp [hv_norm_pos.ne']

end OrthogonalHyperplaneGram

section LocalIsometryVolume

/-- If `Φ : M₁ → M₂` is an injective `C^1` open map between boundaryless Riemannian manifolds
modeled on `I := 𝓘(ℝ, Fin (d - 1) → ℝ)` that preserves the Riemannian inner product at every
point, then `Φ` preserves the Riemannian volume measure `TauCeti.riemannianVolume`. -/
lemma riemannianVolume_eq_map_of_localIsometry
    {d : ℕ}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (Fin (d - 1) → ℝ) M₁]
    [IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 M₁]
    [MeasurableSpace M₁] [BorelSpace M₁] [SecondCountableTopology M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun x : M₁ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x)]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (Fin (d - 1) → ℝ) M₂]
    [IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 M₂]
    [MeasurableSpace M₂] [BorelSpace M₂] [SecondCountableTopology M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y)]
    [IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : M₂ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y)]
    {Φ : M₁ → M₂} (hΦ_diff : ContMDiff 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) 1 Φ)
    (hΦ_inj : Function.Injective Φ) (hΦ_open : IsOpenMap Φ)
    (hΦ_iso : ∀ x : M₁, ∀ u v : TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x,
      inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ x u)
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ x v) = inner ℝ u v)
    {s : Set M₁} (hs : MeasurableSet s) :
    TauCeti.riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ) M₁ s =
      TauCeti.riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ) M₂ (Φ '' s) := by
  let I := 𝓘(ℝ, Fin (d - 1) → ℝ)
  let b := Pi.basisFun ℝ (Fin (d - 1))
  have hΦ_emb : MeasurableEmbedding Φ := by
    refine Topology.IsEmbedding.measurableEmbedding ⟨Topology.IsInducing.mk ?_, hΦ_inj⟩
      (by simpa using (hΦ_open Set.univ isOpen_univ).measurableSet)
    rw [TopologicalSpace.ext_iff]
    intro U
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨Φ '' U, hΦ_open U hU, Set.preimage_image_eq U hΦ_inj⟩, ?_⟩
    rintro ⟨V, hV, rfl⟩
    exact hV.preimage hΦ_diff.continuous
  have hchart_piece : ∀ (α₁ : M₁) {t : Set M₁}, MeasurableSet t →
      t ⊆ (chartAt (Fin (d - 1) → ℝ) α₁).source →
      Φ '' t ⊆ (chartAt (Fin (d - 1) → ℝ) (Φ α₁)).source →
      TauCeti.riemannianVolume I M₁ t = TauCeti.riemannianVolume I M₂ (Φ '' t) := by
    intro α₁ t ht ht1 _
    let e₁ := extChartAt I α₁
    have ht1' : t ⊆ e₁.source := by simpa only [e₁, extChartAt_source] using ht1
    let s_F : Set (Fin (d - 1) → ℝ) := e₁ '' t
    have hs_F_meas : MeasurableSet s_F := by
      have him : (Subtype.val : e₁.target → Fin (d - 1) → ℝ) ''
          (e₁.target.domRestrict e₁.symm ⁻¹' t) = s_F := by
        ext z
        simp only [s_F, Set.mem_image, Set.mem_preimage, Set.domRestrict_apply, Subtype.exists]
        refine ⟨?_, fun ⟨x, hxt, hxz⟩ ↦ ⟨z, hxz ▸ e₁.map_source (ht1' hxt),
          by subst hxz; rwa [e₁.left_inv (ht1' hxt)], rfl⟩⟩
        rintro ⟨w, hw_targ, hwt, rfl⟩
        exact ⟨e₁.symm w, hwt, e₁.right_inv hw_targ⟩
      rw [← him]
      exact (MeasurableEmbedding.subtype_coe
        (isOpen_extChartAt_target (I := I) α₁).measurableSet).measurableSet_image.mpr
        (ht.preimage ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
          (n := 1) α₁).continuousOn.domRestrict.measurable))
    have hs_F_sub : s_F ⊆ e₁.target :=
      (Set.image_mono ht1').trans e₁.image_source_eq_target.subset
    have him1 : e₁.symm '' s_F = t := by
      ext x
      simp only [s_F, Set.mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ by subst hxy; rwa [e₁.left_inv (ht1' hy)],
        fun hx ↦ ⟨x, hx, e₁.left_inv (ht1' hx)⟩⟩
    have him2 : (Φ ∘ e₁.symm) '' s_F = Φ '' t := by
      rw [Set.image_comp, him1]
    have hmd_symm_all : ∀ z ∈ s_F, MDifferentiableAt I I e₁.symm z := fun z hz ↦
      ((contMDiffOn_extChartAt_symm (I := I) α₁).contMDiffAt
        ((isOpen_extChartAt_target (I := I) α₁).mem_nhds (hs_F_sub hz))).mdifferentiableAt
          one_ne_zero
    have h1 := b.setLIntegral_riemannianVolume_image_of_injOn (I := I) rfl
      hs_F_meas (e₁.symm.injOn.mono hs_F_sub)
      hmd_symm_all
      (fun _ ↦ (1 : ℝ≥0∞))
    have h2 := b.setLIntegral_riemannianVolume_image_of_injOn (I := I) rfl
      hs_F_meas
      (hΦ_inj.injOn.comp (e₁.symm.injOn.mono hs_F_sub) (fun _ _ ↦ Set.mem_univ _))
      (fun z hz ↦ ((hΦ_diff (e₁.symm z)).mdifferentiableAt one_ne_zero).comp z (hmd_symm_all z hz))
      (fun _ ↦ (1 : ℝ≥0∞))
    simp only [lintegral_one, Measure.restrict_apply_univ, mul_one, him1, him2] at h1 h2
    rw [h1, h2]
    refine setLIntegral_congr_fun hs_F_meas fun z hz ↦ ?_
    congr 1
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    congr 2
    ext i j
    simp only [Matrix.gram_apply]
    have hmd_symm : MDifferentiableAt I I e₁.symm z := hmd_symm_all z hz
    have hmd_Φ : MDifferentiableAt I I Φ (e₁.symm z) :=
      (hΦ_diff (e₁.symm z)).mdifferentiableAt one_ne_zero
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (I' := I) (I'' := I) z hmd_Φ hmd_symm
    change inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I e₁.symm z (b i))
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I e₁.symm z (b j)) =
      inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I (Φ ∘ e₁.symm) z (b i))
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I (Φ ∘ e₁.symm) z (b j))
    rw [hcomp]
    change inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I e₁.symm z (b i))
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I e₁.symm z (b j)) =
      inner ℝ (mfderiv I I Φ (e₁.symm z) (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I e₁.symm z (b i)))
        (mfderiv I I Φ (e₁.symm z) (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) I e₁.symm z (b j)))
    exact (hΦ_iso (e₁.symm z) _ _).symm
  let U : M₁ → Set M₁ := fun x ↦
    (chartAt (Fin (d - 1) → ℝ) x).source ∩ Φ ⁻¹' (chartAt (Fin (d - 1) → ℝ) (Φ x)).source
  have hU_open : ∀ x : M₁, IsOpen (U x) := fun x ↦
    (chartAt (Fin (d - 1) → ℝ) x).open_source.inter
      ((chartAt (Fin (d - 1) → ℝ) (Φ x)).open_source.preimage hΦ_diff.continuous)
  have hU_nhds : ∀ x : M₁, U x ∈ 𝓝 x := fun x ↦
    (hU_open x).mem_nhds
      ⟨mem_chart_source (Fin (d - 1) → ℝ) x, mem_chart_source (Fin (d - 1) → ℝ) (Φ x)⟩
  obtain ⟨t_idx, ht_count, ht_cover⟩ := LindelofSpace.elim_nhds_subcover U hU_nhds
  rcases t_idx.eq_empty_or_nonempty with hemp | hne
  · have hs_emp : s = ∅ := by
      have huniv : (univ : Set M₁) = ∅ := by simpa [hemp] using ht_cover.symm
      exact Set.eq_empty_of_forall_notMem fun x _ ↦ by
        have : x ∈ (univ : Set M₁) := mem_univ x
        rw [huniv] at this; exact this
    simp [hs_emp]
  · obtain ⟨c, hc_range⟩ := ht_count.exists_eq_range hne
    have hcover_nat : (⋃ n : ℕ, U (c n)) = univ := by
      rw [← ht_cover, hc_range, Set.biUnion_range]
    let B : ℕ → Set M₁ := disjointed (fun n ↦ U (c n))
    have hB_meas : ∀ n, MeasurableSet (B n) :=
      MeasurableSet.disjointed fun n ↦ (hU_open (c n)).measurableSet
    have hB_disj : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
    have hB_union : (⋃ n : ℕ, B n) = univ := by
      rw [iUnion_disjointed, hcover_nat]
    have hB_sub : ∀ n, B n ⊆ U (c n) := disjointed_subset _
    have hs_split : s = ⋃ n : ℕ, (s ∩ B n) := by
      rw [← Set.inter_iUnion, hB_union, Set.inter_univ]
    have hΦs_split : Φ '' s = ⋃ n : ℕ, (Φ '' (s ∩ B n)) := by
      conv_lhs => rw [hs_split, Set.image_iUnion]
    have hpiece_eq : ∀ n : ℕ,
        TauCeti.riemannianVolume I M₁ (s ∩ B n) =
          TauCeti.riemannianVolume I M₂ (Φ '' (s ∩ B n)) := by
      intro n
      refine hchart_piece (c n) (hs.inter (hB_meas n))
        (inter_subset_right.trans ((hB_sub n).trans inter_subset_left)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ((hB_sub n) hx.2).2
    conv_lhs => rw [hs_split]
    conv_rhs => rw [hΦs_split]
    rw [measure_iUnion (fun i j hij ↦ (hB_disj hij).mono inter_subset_right inter_subset_right)
        (fun n ↦ hs.inter (hB_meas n)),
      measure_iUnion (fun i j hij ↦
        disjoint_image_of_injective hΦ_inj
          ((hB_disj hij).mono inter_subset_right inter_subset_right))
        (fun n ↦ hΦ_emb.measurableSet_image.mpr (hs.inter (hB_meas n)))]
    exact tsum_congr hpiece_eq

/-- If `Φ : M₁ → M₂` is a `C^1` bijection between boundaryless Riemannian manifolds preserving the
Riemannian inner product at every point, then `Φ` preserves Bochner integrals against
`TauCeti.riemannianVolume`. -/
lemma integral_riemannianVolume_eq_of_isometry
    {d : ℕ}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (Fin (d - 1) → ℝ) M₁]
    [IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 M₁]
    [MeasurableSpace M₁] [BorelSpace M₁] [SecondCountableTopology M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x)]
    [IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun x : M₁ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x)]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (Fin (d - 1) → ℝ) M₂]
    [IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 M₂]
    [MeasurableSpace M₂] [BorelSpace M₂] [SecondCountableTopology M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y)]
    [IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : M₂ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y)]
    {Φ : M₁ → M₂} (hΦ_diff : ContMDiff 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) 1 Φ)
    (hΦ_bij : Function.Bijective Φ) (hΦ_open : IsOpenMap Φ)
    (hΦ_iso : ∀ x : M₁, ∀ u v : TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x,
      inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ x u)
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ x v) = inner ℝ u v)
    (f : M₂ → ℝ) :
    ∫ x : M₁, f (Φ x) ∂TauCeti.riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ) M₁ =
      ∫ y : M₂, f y ∂TauCeti.riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ) M₂ := by
  let I := 𝓘(ℝ, Fin (d - 1) → ℝ)
  have hΦ_emb : MeasurableEmbedding Φ := by
    refine Topology.IsEmbedding.measurableEmbedding ⟨Topology.IsInducing.mk ?_, hΦ_bij.1⟩
      (by simpa using (hΦ_open Set.univ isOpen_univ).measurableSet)
    rw [TopologicalSpace.ext_iff]
    intro U
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨Φ '' U, hΦ_open U hU, Set.preimage_image_eq U hΦ_bij.1⟩, ?_⟩
    rintro ⟨V, hV, rfl⟩
    exact hV.preimage hΦ_diff.continuous
  have hmap : Measure.map Φ (TauCeti.riemannianVolume I M₁) =
      TauCeti.riemannianVolume I M₂ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hΦ_diff.continuous.measurable hs]
    have him : Φ '' (Φ ⁻¹' s) = s := Set.image_preimage_eq s hΦ_bij.2
    rw [riemannianVolume_eq_map_of_localIsometry hΦ_diff hΦ_bij.1 hΦ_open hΦ_iso
      (hs.preimage hΦ_diff.continuous.measurable), him]
  rw [← hmap, hΦ_emb.integral_map]

end LocalIsometryVolume

section TranslationInvariance

variable {d : ℕ}

/-- **Translation invariance of local chart integrals**: shifting coordinates by `y ↦ y + c`
preserves both `localChartSingularIntegral` and `localChartAsymptoticIntegral`. -/
lemma localChart_translation_invariant
    {D' : Set (EuclideanSpace ℝ (Fin d))} (hD' : IsOpen D')
    (c : EuclideanSpace ℝ (Fin d))
    {Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let D := (fun y ↦ y + c) '' D'
    have hD : IsOpen D := (Homeomorph.addRight c).isOpenMap D' hD'
    have hΩ' : ContDiff ℝ 5 (fun y ↦ Ω (y + c)) :=
      hΩ.comp (contDiff_id.add contDiff_const)
    (∀ ρ ν : ℝ, localChartSingularIntegral D Ω F_g ρ ν =
      localChartSingularIntegral D' (fun y ↦ Ω (y + c)) (fun y ↦ F_g (y + c)) ρ ν) ∧
    localChartAsymptoticIntegral hD hΩ F_g =
      localChartAsymptoticIntegral hD' hΩ' (fun y ↦ F_g (y + c)) := by
  intro D hD hΩ'
  refine ⟨fun ρ ν ↦ ?_, ?_⟩
  · rw [localChartSingularIntegral_def]
    dsimp only [D]
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y + c) volume volume :=
      measurePreserving_add_right volume c
    have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin d) ↦ y + c) :=
      (Homeomorph.addRight c).measurableEmbedding
    rw [← hmp.map_eq, hemb.setIntegral_map]
    congr 2
    ext y
    simp only [Set.mem_preimage, Set.mem_image, add_left_inj, exists_eq_right]
  · have hgrad_shift : ∀ y : EuclideanSpace ℝ (Fin d),
        normalVec (fun z ↦ Ω (z + c)) y = normalVec Ω (y + c) := by
      intro y
      rw [normalVec_def, normalVec_def]
      have hfd : fderiv ℝ (fun z ↦ Ω (z + c)) y = fderiv ℝ Ω (y + c) := by
        have h1 : HasFDerivAt (fun z ↦ Ω (z + c)) (fderiv ℝ Ω (y + c)) y := by
          change HasFDerivAt (Ω ∘ fun z ↦ z + c) (fderiv ℝ Ω (y + c)) y
          simpa using
            ((hΩ.differentiable (by decide)).differentiableAt (x := y + c)).hasFDerivAt.comp
              y ((hasFDerivAt_id y).add_const c)
        exact h1.fderiv
      unfold gradient
      rw [hfd]
    let Φ : regularZeroEuclidean D' (fun z ↦ Ω (z + c)) → regularZeroEuclidean D Ω :=
      fun y ↦ ⟨y.1 + c, by
        have hy2 := y.2
        rw [mem_regularZeroEuclidean] at hy2 ⊢
        refine ⟨Set.mem_image_of_mem _ hy2.1, hy2.2.1, ?_⟩
        rw [← normalVec_def, ← hgrad_shift, normalVec_def]; exact hy2.2.2⟩
    let Ψ : regularZeroEuclidean D Ω → regularZeroEuclidean D' (fun z ↦ Ω (z + c)) :=
      fun x ↦ ⟨x.1 - c, by
        have hx2 := x.2
        rw [mem_regularZeroEuclidean] at hx2 ⊢
        obtain ⟨y₀, hy₀, hxy₀⟩ := hx2.1
        have hsub : x.1 - c = y₀ := by rw [← hxy₀, add_sub_cancel_right]
        refine ⟨hsub ▸ hy₀, ?_, ?_⟩
        · simpa [sub_add_cancel] using hx2.2.1
        · rw [← normalVec_def, hgrad_shift, sub_add_cancel, normalVec_def]; exact hx2.2.2⟩
    have hΦΨ : Function.LeftInverse Ψ Φ := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 c)
    have hΨΦ : Function.RightInverse Ψ Φ := fun x ↦ Subtype.ext (sub_add_cancel x.1 c)
    let _ := euclideanHypersurfaceChartedSpace hD' hΩ'
    let _ := euclideanHypersurfaceChartedSpace hD hΩ
    have _ := isManifold_regularZeroEuclidean hD' hΩ'
    have _ := isManifold_regularZeroEuclidean hD hΩ
    have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D' (fun z ↦ Ω (z + c))) :=
      (isManifold_regularZeroEuclidean hD' hΩ').of_le (by norm_cast)
    have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
      (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
    have hemb1 := isSmoothEmbedding_coe_regularZeroEuclidean hD' hΩ'
    have hemb2 := isSmoothEmbedding_coe_regularZeroEuclidean hD hΩ
    have hΦ_cont : Continuous Φ :=
      Continuous.subtype_mk (hemb1.isEmbedding.continuous.add continuous_const) _
    have hΨ_cont : Continuous Ψ :=
      Continuous.subtype_mk (hemb2.isEmbedding.continuous.sub continuous_const) _
    have hΦ_open : IsOpenMap Φ :=
      (Homeomorph.mk ⟨Φ, Ψ, hΦΨ, hΨΦ⟩ hΦ_cont hΨ_cont).isOpenMap
    have hΦ_diff5 : ContMDiff 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) 5 Φ := by
      rw [hemb2.contMDiff_iff_comp]
      have hcomp : ((Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) ∘ Φ) =
          fun y ↦ y.1 + c := rfl
      rw [hcomp]
      exact hemb1.contMDiff.add contMDiff_const
    have hΦ_diff : ContMDiff 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) 1 Φ :=
      hΦ_diff5.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)
    let _ : MeasurableSpace (regularZeroEuclidean D' (fun z ↦ Ω (z + c))) :=
      borel (regularZeroEuclidean D' (fun z ↦ Ω (z + c)))
    let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
    have _ : BorelSpace (regularZeroEuclidean D' (fun z ↦ Ω (z + c))) := ⟨rfl⟩
    have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
    let _ : RiemannianBundle (fun y : regularZeroEuclidean D' (fun z ↦ Ω (z + c)) ↦
        TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      ⟨(euclideanHypersurfaceMetric hD' hΩ').toRiemannianMetric⟩
    let _ : RiemannianBundle (fun x : regularZeroEuclidean D Ω ↦
        TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x) :=
      ⟨(euclideanHypersurfaceMetric hD hΩ).toRiemannianMetric⟩
    have h2_1 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
        (fun y : regularZeroEuclidean D' (fun z ↦ Ω (z + c)) ↦
          TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      ⟨fun y ↦ (euclideanHypersurfaceMetric hD' hΩ').inner y,
        (euclideanHypersurfaceMetric hD' hΩ').contMDiff, fun _ _ _ ↦ rfl⟩
    have h2_2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
        (fun x : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x) :=
      ⟨fun x ↦ (euclideanHypersurfaceMetric hD hΩ).inner x,
        (euclideanHypersurfaceMetric hD hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
    have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
        (fun y : regularZeroEuclidean D' (fun z ↦ Ω (z + c)) ↦
          TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      (h2_1.of_le zero_le_two).toIsContinuousRiemannianBundle
    have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
        (fun x : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) x) :=
      (h2_2.of_le zero_le_two).toIsContinuousRiemannianBundle
    have hΦ_iso : ∀ y : regularZeroEuclidean D' (fun z ↦ Ω (z + c)),
        ∀ u v : TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y,
          inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y u)
            (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y v) = inner ℝ u v := by
      intro y u v
      change (euclideanHypersurfaceMetric hD hΩ).inner (Φ y)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y u)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y v) =
        (euclideanHypersurfaceMetric hD' hΩ').inner y u v
      rw [euclideanHypersurfaceMetric_inner hD hΩ, euclideanHypersurfaceMetric_inner hD' hΩ']
      have hmd1 : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d)
          (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) (Φ y) :=
        (hemb2.contMDiff.mdifferentiable (by norm_cast)) (Φ y)
      have hmd2 : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y :=
        (hΦ_diff y).mdifferentiableAt one_ne_zero
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
        (I' := 𝓘(ℝ, Fin (d - 1) → ℝ)) (I'' := 𝓡 d) y hmd1 hmd2
      have hval_comp : (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) ∘ Φ =
          (fun z ↦ z + c) ∘ (Subtype.val : regularZeroEuclidean D' (fun z ↦ Ω (z + c)) →
            EuclideanSpace ℝ (Fin d)) := rfl
      have hshift_md : MDifferentiableAt (𝓡 d) (𝓡 d)
          (fun z : EuclideanSpace ℝ (Fin d) ↦ z + c) y.1 :=
        (((hasFDerivAt_id y.1).add_const c).differentiableAt).mdifferentiableAt
      have hcomp' := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
        (I' := 𝓡 d) (I'' := 𝓡 d) y hshift_md
        ((hemb1.contMDiff.mdifferentiable (by norm_cast)) y)
      have hid_shift : mfderiv (𝓡 d) (𝓡 d)
          (fun z : EuclideanSpace ℝ (Fin d) ↦ z + c) y.1 =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
        have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z + c)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y.1 := by
          simpa using (hasFDerivAt_id y.1).add_const c
        rw [mfderiv_eq_fderiv]
        exact hfd.fderiv
      change inner ℝ ((mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d) Subtype.val (Φ y) ∘SL
          mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y) u)
        ((mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d) Subtype.val (Φ y) ∘SL
          mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y) v) =
        inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d) Subtype.val y u)
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d) Subtype.val y v)
      rw [← hcomp, hval_comp, hcomp', hid_shift]
      rfl
    rw [localChartAsymptoticIntegral_def, localChartAsymptoticIntegral_def]
    congr 1
    have hvol1 : euclideanHypersurfaceMeasure hD hΩ =
        TauCeti.riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ) (regularZeroEuclidean D Ω) :=
      euclideanHypersurfaceMeasure_eq_riemannianVolume hD hΩ
    have hvol2 : euclideanHypersurfaceMeasure hD' hΩ' =
        TauCeti.riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ)
          (regularZeroEuclidean D' (fun z ↦ Ω (z + c))) :=
      euclideanHypersurfaceMeasure_eq_riemannianVolume hD' hΩ'
    rw [hvol1, hvol2]
    have hint_eq := integral_riemannianVolume_eq_of_isometry hΦ_diff ⟨hΦΨ.injective, hΨΦ.surjective⟩
      hΦ_open hΦ_iso (fun x : regularZeroEuclidean D Ω ↦ F_g x.1 / ‖normalVec Ω x.1‖)
    symm
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).symm.trans hint_eq
    dsimp only [Φ]
    rw [hgrad_shift]

end TranslationInvariance

section NoncriticalChart

variable {d : ℕ}

private lemma mem_interior_tubularSlice_of_mem_interior
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hd1 : 1 ≤ d)
    {Θ : ℝ} (hΘ_pos : 0 < Θ)
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁_sub : K₁ ⊆ D)
    (hmapD_S₁ : ∀ y : regularZeroEuclidean D Ω, y.1 ∈ K₁ →
      ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_int : x₀ ∈ interior K₁)
    (hx₀_Ω : Ω x₀ = 0) (hx₀_grad : gradient Ω x₀ ≠ 0) :
    x₀ ∈ interior {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ {y : regularZeroEuclidean D Ω | y.1 ∈ K₁},
        ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x} := by
  let _ : ChartedSpace (Fin (d - 1) → ℝ) (regularZeroEuclidean D Ω) :=
    euclideanHypersurfaceChartedSpace hD_open hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 5 (regularZeroEuclidean D Ω) :=
    isManifold_regularZeroEuclidean hD_open hΩ
  have h1_man : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (d - 1) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 5
      (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) :=
    isSmoothEmbedding_coe_regularZeroEuclidean hD_open hΩ
  let y₀ : regularZeroEuclidean D Ω :=
    ⟨x₀, hK₁_sub (interior_subset hx₀_int), hx₀_Ω, hx₀_grad⟩
  let e := extChartAt 𝓘(ℝ, Fin (d - 1) → ℝ) y₀
  let u₀ : Fin (d - 1) → ℝ := e y₀
  have hu₀_target : u₀ ∈ e.target := e.map_source (mem_extChartAt_source y₀)
  let φ_val : (Fin (d - 1) → ℝ) → EuclideanSpace ℝ (Fin d) := fun u ↦ (e.symm u).1
  have hφ_val_u₀ : φ_val u₀ = x₀ := by
    dsimp only [φ_val, u₀]
    rw [e.left_inv (mem_extChartAt_source y₀)]
  have hφ_val_cd : ContDiffAt ℝ 5 φ_val u₀ := by
    refine contMDiffAt_iff_contDiffAt.mp ((hemb.contMDiff (e.symm u₀)).comp u₀ ?_)
    exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 5) y₀)
      |>.contMDiffAt ((isOpen_extChartAt_target y₀).mem_nhds hu₀_target)
  have hgrad_cd : ContDiff ℝ 4 (gradient Ω) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hΩ.fderiv_right (by norm_cast : (4 : WithTop ℕ∞) + 1 ≤ 5))
  let Φ : (Fin (d - 1) → ℝ) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ normalParamMap Ω (φ_val p.1, p.2)
  have hΦ_cd : ContDiffAt ℝ 4 Φ (u₀, 0) := by
    have h1 : ContDiffAt ℝ 4 (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ φ_val p.1) (u₀, 0) := by
      change ContDiffAt ℝ 4 (φ_val ∘ Prod.fst) (u₀, 0)
      exact (hφ_val_cd.of_le (by norm_cast : (4 : WithTop ℕ∞) ≤ 5)).comp (u₀, 0)
        ((contDiff_fst (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ)).contDiffAt (x := (u₀, (0 : ℝ))))
    have h2 : ContDiffAt ℝ 4 (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        p.2 • gradient Ω (φ_val p.1)) (u₀, 0) := by
      change ContDiffAt ℝ 4 (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        p.2 • (gradient Ω ∘ fun q : (Fin (d - 1) → ℝ) × ℝ ↦ φ_val q.1) p) (u₀, 0)
      exact ((contDiff_snd (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ)).contDiffAt
        (x := (u₀, (0 : ℝ)))).smul
        ((hgrad_cd.contDiffAt (x := φ_val u₀)).comp (u₀, (0 : ℝ)) h1)
    have hsum : ContDiffAt ℝ 4 (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        φ_val p.1 + p.2 • gradient Ω (φ_val p.1)) (u₀, 0) := h1.add h2
    simpa only [Φ, normalParamMap_def, normalVec_def] using hsum
  let L₁ : (Fin (d - 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) := fderiv ℝ φ_val u₀
  have hL₁_inj : Function.Injective L₁ := by
    have hemb_inj := hemb.isImmersion.mfderiv_injective (by norm_cast : (5 : ℕ∞ω) ≠ 0) y₀
    have hsymm_inj : Function.Injective
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e.symm u₀) := by
      have hid : (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e y₀).comp
          (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) e.symm u₀) =
          ContinuousLinearMap.id ℝ (Fin (d - 1) → ℝ) := by
        have he_md : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ)
            e (e.symm u₀) := by
          have heq : e.symm u₀ = y₀ := e.left_inv (mem_extChartAt_source y₀)
          rw [heq]
          exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1)
            (x := y₀)).mdifferentiableAt one_ne_zero
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
          (I' := 𝓘(ℝ, Fin (d - 1) → ℝ)) (I'' := 𝓘(ℝ, Fin (d - 1) → ℝ)) u₀ he_md
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) y₀).contMDiffAt
            ((isOpen_extChartAt_target y₀).mem_nhds hu₀_target)
            |>.mdifferentiableAt one_ne_zero)
        rw [e.left_inv (mem_extChartAt_source y₀)] at hcomp
        rw [← hcomp]
        have hev : e ∘ e.symm =ᶠ[𝓝 u₀] id := by
          filter_upwards [(isOpen_extChartAt_target y₀).mem_nhds hu₀_target] with u hu
          exact e.right_inv hu
        rw [hev.mfderiv_eq]
        exact mfderiv_id
      exact Function.HasLeftInverse.injective ⟨_, fun w ↦ by
        have := congrArg (fun f ↦ f w) hid
        exact this⟩
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
      (I' := 𝓘(ℝ, Fin (d - 1) → ℝ)) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) u₀
      ((hemb.contMDiff (e.symm u₀)).mdifferentiableAt (by norm_cast))
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) y₀).contMDiffAt
        ((isOpen_extChartAt_target y₀).mem_nhds hu₀_target)
        |>.mdifferentiableAt one_ne_zero)
    rw [e.left_inv (mem_extChartAt_source y₀)] at hcomp
    have hmd_comp : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (Subtype.val ∘ e.symm) u₀ :=
      ((hemb.contMDiff (e.symm u₀)).mdifferentiableAt (by norm_cast)).comp u₀
        (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 1) y₀).contMDiffAt
          ((isOpen_extChartAt_target y₀).mem_nhds hu₀_target)).mdifferentiableAt one_ne_zero)
    have hmf_val : ∀ w : Fin (d - 1) → ℝ,
        mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (Subtype.val ∘ e.symm) u₀ w = L₁ w := fun w ↦ by
      rw [mfderiv_eq_fderiv]
      rfl
    intro w₁ w₂ hw
    have hmf_eq : mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (Subtype.val ∘ e.symm) u₀ w₁ =
        mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (Subtype.val ∘ e.symm) u₀ w₂ := by
      rw [hmf_val, hmf_val]
      exact hw
    rw [hcomp] at hmf_eq
    exact hsymm_inj (hemb_inj hmf_eq)
  have hL₁_orth : ∀ du : Fin (d - 1) → ℝ, inner ℝ (normalVec Ω x₀) (L₁ du) = 0 := by
    intro du
    have hev : (Ω ∘ φ_val) =ᶠ[𝓝 u₀] 0 := by
      filter_upwards [(isOpen_extChartAt_target y₀).mem_nhds hu₀_target] with u hu
      exact (e.symm u).2.2.1
    have hfd0 : fderiv ℝ (Ω ∘ φ_val) u₀ = 0 := by rw [hev.fderiv_eq]; simp
    have hcomp := fderiv_comp u₀ ((hΩ.differentiable (by decide)).differentiableAt (x := φ_val u₀))
      (hφ_val_cd.differentiableAt (by decide))
    rw [hφ_val_u₀] at hcomp
    have h0 := congrArg (fun f ↦ f du) (hcomp.symm.trans hfd0)
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
    rw [normalVec_def, gradient, InnerProductSpace.toDual_symm_apply]
    exact h0
  let T : ((Fin (d - 1) → ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    L₁.comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ) +
      (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).smulRight (normalVec Ω x₀)
  have hΦ_fderiv : HasFDerivAt Φ T (u₀, 0) := by
    have h1 : HasFDerivAt (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ φ_val p.1)
        (L₁.comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ)) (u₀, 0) := by
      change HasFDerivAt (φ_val ∘ Prod.fst)
        (L₁.comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ)) (u₀, 0)
      exact ((hφ_val_cd.differentiableAt (by decide)).hasFDerivAt).comp (u₀, 0)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ))
    have hg_diff : DifferentiableAt ℝ
        (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ normalVec Ω (φ_val p.1)) (u₀, 0) := by
      change DifferentiableAt ℝ (gradient Ω ∘ (φ_val ∘ Prod.fst)) (u₀, 0)
      exact ((hgrad_cd.differentiable (by decide)).differentiableAt (x := φ_val u₀)).comp
        (u₀, 0) ((hφ_val_cd.differentiableAt (by decide)).comp (u₀, 0)
          (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ)).differentiableAt)
    have h2 : HasFDerivAt (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        p.2 • normalVec Ω (φ_val p.1))
        ((ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).smulRight (normalVec Ω x₀)) (u₀, 0) := by
      have hsmul :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ)).smul hg_diff.hasFDerivAt
      rw [hφ_val_u₀, zero_smul, zero_add] at hsmul
      exact hsmul
    exact h1.add h2
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, dθ⟩ h0
    have h0' : L₁ du + dθ • normalVec Ω x₀ = 0 := by simpa [T] using h0
    have hN_ne : normalVec Ω x₀ ≠ 0 := by rwa [normalVec_def]
    have hinner := congrArg (inner ℝ (normalVec Ω x₀)) h0'
    rw [inner_add_right, hL₁_orth du, zero_add, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_zero_right] at hinner
    have hdθ : dθ = 0 := by
      rcases mul_eq_zero.mp hinner with h | h
      · exact h
      · exfalso; exact hN_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
    rw [hdθ, zero_smul, add_zero] at h0'
    exact Prod.ext (hL₁_inj (h0'.trans (map_zero L₁).symm)) hdθ
  have hfin_eq : Module.finrank ℝ ((Fin (d - 1) → ℝ) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
      finrank_euclideanSpace_fin]
    omega
  let e_lin : ((Fin (d - 1) → ℝ) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofBijective T.toLinearMap
      ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hT_inj⟩
  let e_cle : ((Fin (d - 1) → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    e_lin.toContinuousLinearEquiv
  have hΦ_fderiv' : HasFDerivAt Φ (e_cle : ((Fin (d - 1) → ℝ) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) (u₀, 0) := by
    have heq_cle : (e_cle : ((Fin (d - 1) → ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) = T :=
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl
    rwa [heq_cle]
  let φ_loc : OpenPartialHomeomorph ((Fin (d - 1) → ℝ) × ℝ) (EuclideanSpace ℝ (Fin d)) :=
    hΦ_cd.toOpenPartialHomeomorph (n := 4) Φ hΦ_fderiv' (by norm_cast)
  let U_u : Set (Fin (d - 1) → ℝ) := e.target ∩ (φ_val ⁻¹' interior K₁)
  have hU_u_open : IsOpen U_u :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) y₀).isOpen_inter_preimage
      (isOpen_extChartAt_target y₀) (continuous_subtype_val.isOpen_preimage _ isOpen_interior)
  let U_good : Set ((Fin (d - 1) → ℝ) × ℝ) := φ_loc.source ∩ (U_u ×ˢ Ioo (-Θ) Θ)
  have hU_good_open : IsOpen U_good :=
    φ_loc.open_source.inter (hU_u_open.prod isOpen_Ioo)
  have hu₀_good : (u₀, (0 : ℝ)) ∈ U_good :=
    ⟨hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_fderiv' (by decide),
      ⟨hu₀_target, by simpa [Set.mem_preimage, hφ_val_u₀] using hx₀_int⟩,
      ⟨neg_lt_zero.mpr hΘ_pos, hΘ_pos⟩⟩
  let V_good : Set (EuclideanSpace ℝ (Fin d)) := φ_loc.target ∩ φ_loc.symm ⁻¹' U_good
  have hV_good_open : IsOpen V_good := φ_loc.isOpen_inter_preimage_symm hU_good_open
  have hx₀_V : x₀ ∈ V_good := by
    have hmap : φ_loc (u₀, 0) = x₀ := by
      change Φ (u₀, 0) = x₀
      simp [Φ, normalParamMap_def, hφ_val_u₀]
    rw [← hmap]
    refine ⟨φ_loc.map_source hu₀_good.1, ?_⟩
    rw [Set.mem_preimage, φ_loc.left_inv hu₀_good.1]
    exact hu₀_good
  have hV_sub : V_good ⊆ {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ {y : regularZeroEuclidean D Ω | y.1 ∈ K₁},
        ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x} := by
    intro z hz
    have hz_symm : φ_loc.symm z ∈ U_good := hz.2
    obtain ⟨hsrc, ⟨_, hu_K₁⟩, hθ⟩ := hz_symm
    have hz_eq : normalParamMap Ω ((e.symm (φ_loc.symm z).1).1, (φ_loc.symm z).2) = z :=
      φ_loc.right_inv hz.1
    have hy_K₁ : (e.symm (φ_loc.symm z).1).1 ∈ K₁ := interior_subset hu_K₁
    have hzD : z ∈ D := by
      rw [← hz_eq]
      exact hmapD_S₁ (e.symm (φ_loc.symm z).1) hy_K₁ (φ_loc.symm z).2 hθ
    exact ⟨⟨hzD, (e.symm (φ_loc.symm z).1).1, (e.symm (φ_loc.symm z).1).2,
      (φ_loc.symm z).2, hθ, hz_eq⟩, e.symm (φ_loc.symm z).1, hy_K₁,
      (φ_loc.symm z).2, hθ, hz_eq⟩
  exact mem_interior.mpr ⟨V_good, hV_sub, hV_good_open, hx₀_V⟩

private lemma localChart_noncritical_bound_of_tubular
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    {K K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    (hK₁_comp : IsCompact K₁) (hK₁_sub : K₁ ⊆ D)
    (hZ₀_int : K ∩ {x | Ω x = 0} ⊆ interior K₁)
    (hK₁_grad : ∀ x ∈ K₁, gradient Ω x ≠ 0)
    {c_low : ℝ} (hc_low : 0 < c_low)
    (hc_low_bound : ∀ y : regularZeroEuclidean D Ω, y.1 ∈ K₁ → c_low ≤ ‖normalVec Ω y.1‖)
    {Θ : ℝ} (hΘ_pos : 0 < Θ)
    (hmapD_S₁ : ∀ y : regularZeroEuclidean D Ω, y.1 ∈ K₁ →
      ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D)
    (hinj_Θ : InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ))
    (hμ_nn_Θ : ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ normalJacobianFactor Ω x₀ θ)
    (htub_Θ : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable f →
      ∫⁻ x in tubularNeighborhood D Ω Θ, f x =
        ∫⁻ y : regularZeroEuclidean D Ω,
          (∫⁻ θ in Ioo (-Θ) Θ,
            D.indicator (fun z ↦
              ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
              (normalParamMap Ω (y.1, θ)) ∂volume)
          ∂euclideanHypersurfaceMeasure hD_open hΩ)
    {M_F C_fib : ℝ} (hM_F_pos : 0 < M_F) (hC_fib_pos : 0 < C_fib)
    (hd1 : 1 ≤ d) (q : ℝ) :
    ∃ C > 0, ∀ {F_g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ 2 F_g → tsupport F_g ⊆ K → (∀ x, |F_g x| ≤ M_F) →
      (∀ x₀ ∈ D, Ω x₀ = 0 → normalVec Ω x₀ ≠ 0 → ∀ {ν ρ : ℝ}, 0 < ν →
        |fiberOscillatoryIntegral Ω F_g x₀ Θ ρ ν -
          ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g x₀ / ‖normalVec Ω x₀‖)| ≤
          C_fib * ‖normalVec Ω x₀‖ ^ (-3 : ℝ)) →
      ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
        |localChartSingularIntegral D Ω F_g ρ ν -
          ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤
          C * chiFactor (d : ℝ) (4 * q) ν := by
  have hD_sub_ball1 : D ⊆ Metric.closedBall 0 1 := fun x hx ↦
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hD_unit x hx).le)
  let S₁ : Set (regularZeroEuclidean D Ω) := {y | y.1 ∈ K₁}
  have hS₁_comp : IsCompact S₁ :=
    isCompact_regularZeroEuclidean_of_compact hD_open hΩ hK₁_comp hK₁_sub
      (fun x hx _ ↦ hK₁_grad x hx)
  let W : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ S₁, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
  have hZ₀_sub_intW : K ∩ {x | Ω x = 0} ⊆ interior W := by
    intro x₀ hx₀
    have hx₀_int : x₀ ∈ interior K₁ := hZ₀_int hx₀
    exact mem_interior_tubularSlice_of_mem_interior hD_open hΩ hd1 hΘ_pos hK₁_sub hmapD_S₁
      hx₀_int hx₀.2 (hK₁_grad x₀ (interior_subset hx₀_int))
  let K_out : Set (EuclideanSpace ℝ (Fin d)) := K \ interior W
  have hK_out_comp : IsCompact K_out := hK_comp.diff isOpen_interior
  have hΩ_ne_out : ∀ x ∈ K_out, |Ω x| ≠ 0 := by
    intro x hx hΩx
    rw [abs_eq_zero] at hΩx
    exact hx.2 (hZ₀_sub_intW ⟨hx.1, hΩx⟩)
  obtain ⟨c_Ω, hc_Ω_pos, hc_Ω_bound⟩ : ∃ c_Ω > 0, ∀ x ∈ K \ W, c_Ω ≤ |Ω x| := by
    rcases K_out.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      exfalso
      have : x ∈ K_out := ⟨hx.1, fun hint ↦ hx.2 (interior_subset hint)⟩
      rw [hemp] at this; exact this
    · obtain ⟨x_min, hx_min, hmin⟩ :=
        hK_out_comp.exists_isMinOn hne (continuous_abs.comp hΩ.continuous).continuousOn
      exact ⟨|Ω x_min|, lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hΩ_ne_out x_min hx_min)),
        fun x hx ↦ hmin ⟨hx.1, fun hint ↦ hx.2 (interior_subset hint)⟩⟩
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  let μ_S : Measure (regularZeroEuclidean D Ω) := euclideanHypersurfaceMeasure hD_open hΩ
  have _ : IsLocallyFiniteMeasure μ_S := by
    have _ := isManifold_regularZeroEuclidean hD_open hΩ
    have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
      (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
    let _ : RiemannianBundle
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      ⟨(euclideanHypersurfaceMetric hD_open hΩ).toRiemannianMetric⟩
    have h2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      Bundle.instIsContMDiffRiemannianBundle (euclideanHypersurfaceMetric hD_open hΩ)
    have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      (h2.of_le zero_le_two).toIsContinuousRiemannianBundle
    change IsLocallyFiniteMeasure (euclideanHypersurfaceMeasure hD_open hΩ)
    rw [euclideanHypersurfaceMeasure_eq_riemannianVolume hD_open hΩ]
    infer_instance
  have hS₁_meas : MeasurableSet S₁ := hS₁_comp.measurableSet
  have hS₁_fin : μ_S S₁ < ⊤ := hS₁_comp.measure_lt_top
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let C_tot : ℝ := ((M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal + 1) /
    Real.log 2
  have hC_tot_pos : 0 < C_tot := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 ≤ (M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal := by positivity
    dsimp only [C_tot]; positivity
  refine ⟨C_tot, hC_tot_pos, fun {F_g} hFg hsupp_K hF_bound hfib_bound {ν ρ} hν0 hν_half ↦ ?_⟩
  let g_osc : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (F_g x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)
  have hg_cont : Continuous g_osc := by
    refine ((hFg.continuous.mul
      (Real.continuous_cos.comp (continuous_const.mul hΩ.continuous))).div
      ((hΩ.continuous.pow 2).add continuous_const) fun x ↦ ?_)
    have : 0 < ν ^ 2 := sq_pos_of_pos hν0
    linarith [sq_nonneg (Ω x)]
  have hg_int_D : IntegrableOn g_osc D :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hD_sub_ball1
  have hg_int_tub : IntegrableOn g_osc (tubularNeighborhood D Ω Θ) :=
    hg_int_D.mono_set fun _ hx ↦ hx.1
  obtain ⟨hW_meas, hW_fub⟩ := tubular_setIntegral_eq hΩ hΘ_pos μ_S hinj_Θ hμ_nn_Θ htub_Θ
    hS₁_comp hmapD_S₁ hg_cont hg_int_tub
  have hW_sub_D : W ⊆ D := fun _ hx ↦ hx.1.1
  have hD_split : localChartSingularIntegral D Ω F_g ρ ν =
      (∫ x in D \ W, g_osc x) + (∫ x in W, g_osc x) := by
    rw [localChartSingularIntegral_def]
    change ∫ x in D, g_osc x = _
    rw [setIntegral_sdiff hW_meas hg_int_D hW_sub_D]
    ring
  have hDW_bound : |∫ x in D \ W, g_osc x| ≤ (M_F / c_Ω ^ 2) * V₁ := by
    have hfin : volume (D \ W) < ⊤ :=
      lt_of_le_of_lt (measure_mono (sdiff_subset.trans hD_sub_ball1)) measure_closedBall_lt_top
    have hpt : ∀ x ∈ D \ W, ‖g_osc x‖ ≤ M_F / c_Ω ^ 2 := by
      intro x hx
      rw [Real.norm_eq_abs]
      by_cases hxK : x ∈ K
      · have hc : c_Ω ≤ |Ω x| := hc_Ω_bound x ⟨hxK, hx.2⟩
        have hden_pos : 0 < Ω x ^ 2 + ν ^ 2 := by positivity
        dsimp only [g_osc]
        rw [abs_div, abs_mul, abs_of_pos hden_pos]
        calc |F_g x| * |Real.cos (ρ * ν⁻¹ * Ω x)| / (Ω x ^ 2 + ν ^ 2)
            ≤ M_F * 1 / c_Ω ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul (hF_bound x) (Real.abs_cos_le_one _) (abs_nonneg _) hM_F_pos.le)
                (sq_pos_of_pos hc_Ω_pos)
                (by nlinarith [sq_abs (Ω x), sq_nonneg ν])
          _ = M_F / c_Ω ^ 2 := by ring
      · have hx0 : g_osc x = 0 := by
          simp [g_osc, image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hsupp_K h)]
        rw [hx0, abs_zero]
        positivity
    have hnorm := norm_setIntegral_le_of_norm_le_const hfin hpt
    rw [Real.norm_eq_abs] at hnorm
    have hvol : (volume (D \ W)).toReal ≤ V₁ := by
      have hsub : D \ W ⊆ Metric.ball 0 1 := fun x hx ↦
        Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hD_unit x hx.1)
      exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
    calc |∫ x in D \ W, g_osc x|
        ≤ (M_F / c_Ω ^ 2) * (volume (D \ W)).toReal := hnorm
      _ ≤ (M_F / c_Ω ^ 2) * V₁ := mul_le_mul_of_nonneg_left hvol (by positivity)
  have hI₀_eq : localChartAsymptoticIntegral hD_open hΩ F_g =
      Real.pi * ∫ y in S₁, F_g y.1 / ‖normalVec Ω y.1‖ ∂μ_S := by
    rw [localChartAsymptoticIntegral_def]
    congr 1
    rw [← setIntegral_univ]
    have h_ae : ∀ᵐ y ∂μ_S, y ∈ (univ : Set (regularZeroEuclidean D Ω)) →
        (F_g y.1 / ‖normalVec Ω y.1‖) =
          S₁.indicator (fun z : regularZeroEuclidean D Ω ↦
            F_g z.1 / ‖normalVec Ω z.1‖) y := by
      refine ae_of_all _ fun y _ ↦ ?_
      by_cases hyS₁ : y ∈ S₁
      · simp [hyS₁]
      · simp only [hyS₁, not_false_eq_true, indicator_of_notMem]
        have hyK : y.1 ∉ K := fun hyK ↦ by
          have hyK₁ : y.1 ∈ K₁ := interior_subset (hZ₀_int ⟨hyK, y.2.2.1⟩)
          exact hyS₁ hyK₁
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hyK (hsupp_K h)]
    rw [setIntegral_congr_ae MeasurableSet.univ h_ae, setIntegral_indicator hS₁_meas, univ_inter]
  have hfib_int_diff : |(∫ x in W, g_osc x) -
        ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤
      C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal := by
    change |(∫ x in {x | x ∈ tubularNeighborhood D Ω Θ ∧
        ∃ y ∈ S₁, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}, g_osc x) -
      ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤ _
    rw [hW_fub, hI₀_eq]
    let f_inner : regularZeroEuclidean D Ω → ℝ := fun y ↦
      ∫ θ in (-Θ)..Θ, ‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
        g_osc (normalParamMap Ω (y.1, θ))
    let f_asymp : regularZeroEuclidean D Ω → ℝ := fun y ↦
      ν⁻¹ * Real.exp (-|ρ|) * (Real.pi * (F_g y.1 / ‖normalVec Ω y.1‖))
    have hinner_eq : ∀ y : regularZeroEuclidean D Ω,
        f_inner y = fiberOscillatoryIntegral Ω F_g y.1 Θ ρ ν := by
      intro y
      change ∫ θ in (-Θ)..Θ, ‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
        (F_g (normalParamMap Ω (y.1, θ)) * Real.cos (ρ * ν⁻¹ * Ω (normalParamMap Ω (y.1, θ))) /
          (Ω (normalParamMap Ω (y.1, θ)) ^ 2 + ν ^ 2)) =
        ∫ θ in (-Θ)..Θ, (‖normalVec Ω y.1‖ *
          (normalJacobianFactor Ω y.1 θ * F_g (normalParamMap Ω (y.1, θ))) *
          Real.cos (ρ * ν⁻¹ * Ω (normalParamMap Ω (y.1, θ)))) /
          (Ω (normalParamMap Ω (y.1, θ)) ^ 2 + ν ^ 2)
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    have hf_inner_cont : Continuous f_inner := by
      have hN_cont : Continuous (normalVec Ω) := continuous_normalVec hΩ
      have hN_p : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ ‖normalVec Ω p.1.1‖) :=
        continuous_norm.comp (hN_cont.comp (continuous_subtype_val.comp continuous_fst))
      have hμ_p : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦
          normalJacobianFactor Ω p.1.1 p.2) := by
        have hsub_prod : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ (p.1.1, p.2)) :=
          continuous_subtype_val.prodMap continuous_id
        have hμ_contOn : ContinuousOn
            ((fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ normalJacobianFactor Ω q.1 q.2) ∘
              (fun p : regularZeroEuclidean D Ω × ℝ ↦ (p.1.1, p.2))) univ :=
          (continuousOn_normalJacobianFactor hΩ).comp hsub_prod.continuousOn
            (fun p _ ↦ ⟨p.1.2.2.2, mem_univ _⟩)
        exact continuousOn_univ.mp hμ_contOn
      have hmap_p : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦
          normalParamMap Ω (p.1.1, p.2)) := by
        have heq : (fun p : regularZeroEuclidean D Ω × ℝ ↦ normalParamMap Ω (p.1.1, p.2)) =
            fun p ↦ p.1.1 + p.2 • normalVec Ω p.1.1 :=
          funext fun p ↦ normalParamMap_def Ω (p.1.1, p.2)
        rw [heq]
        exact (continuous_subtype_val.comp continuous_fst).add
          (continuous_snd.smul (hN_cont.comp (continuous_subtype_val.comp continuous_fst)))
      have hjoint : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦
          ‖normalVec Ω p.1.1‖ * normalJacobianFactor Ω p.1.1 p.2 *
            g_osc (normalParamMap Ω (p.1.1, p.2))) :=
        (hN_p.mul hμ_p).mul (hg_cont.comp hmap_p)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-Θ) Θ
    have hf_asymp_cont : Continuous f_asymp := by
      refine continuous_const.mul (continuous_const.mul
        ((hFg.continuous.comp continuous_subtype_val).div
          ((continuous_normalVec hΩ).comp continuous_subtype_val).norm fun y ↦ ?_))
      exact norm_ne_zero_iff.mpr y.2.2.2
    have hdiff_int : IntegrableOn (fun y ↦ f_inner y - f_asymp y) S₁ μ_S :=
      (hf_inner_cont.sub hf_asymp_cont).continuousOn.integrableOn_compact hS₁_comp
    have hdom_int : IntegrableOn (fun _ : regularZeroEuclidean D Ω ↦
        C_fib * c_low ^ (-3 : ℝ)) S₁ μ_S :=
      integrableOn_const hS₁_fin.ne
    have hrewrite : (∫ y in S₁, f_inner y ∂μ_S) -
        ν⁻¹ * Real.exp (-|ρ|) * (Real.pi * ∫ y in S₁, F_g y.1 / ‖normalVec Ω y.1‖ ∂μ_S) =
        ∫ y in S₁, (f_inner y - f_asymp y) ∂μ_S := by
      rw [integral_sub (hf_inner_cont.continuousOn.integrableOn_compact hS₁_comp)
        (hf_asymp_cont.continuousOn.integrableOn_compact hS₁_comp)]
      congr 1
      dsimp only [f_asymp]
      rw [integral_const_mul, integral_const_mul]
    rw [hrewrite]
    have hnorm : |∫ y in S₁, (f_inner y - f_asymp y) ∂μ_S| ≤
        ∫ y in S₁, (C_fib * c_low ^ (-3 : ℝ)) ∂μ_S := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        hdiff_int.norm hdom_int hS₁_meas fun y hyS₁ ↦ ?_)
      rw [Real.norm_eq_abs, hinner_eq]
      have hb := hfib_bound y.1 y.2.1 y.2.2.1 y.2.2.2 hν0 (ρ := ρ)
      have hring : ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g y.1 / ‖normalVec Ω y.1‖) =
          f_asymp y := by dsimp only [f_asymp]; ring
      rw [hring] at hb
      have hnorm_le : ‖normalVec Ω y.1‖ ^ (-3 : ℝ) ≤ c_low ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hc_low (hc_low_bound y hyS₁) (by norm_num)
      exact hb.trans (mul_le_mul_of_nonneg_left hnorm_le hC_fib_pos.le)
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at hnorm
    exact hnorm
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le_chi := log_two_le_chiFactor hν0 hν_half (d : ℝ) (4 * q)
  have hsum_le : |localChartSingularIntegral D Ω F_g ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤
      (M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal := by
    rw [show localChartSingularIntegral D Ω F_g ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g =
      (∫ x in D \ W, g_osc x) +
        ((∫ x in W, g_osc x) -
          ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g) by
      rw [hD_split]; ring]
    linarith only [abs_add_le (∫ x in D \ W, g_osc x)
      ((∫ x in W, g_osc x) -
        ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g),
      hDW_bound, hfib_int_diff]
  dsimp only [C_tot]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog_pos]
  calc |localChartSingularIntegral D Ω F_g ρ ν -
          ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| * Real.log 2
      ≤ ((M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hsum_le hlog_pos.le
    _ ≤ ((M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal) *
          chiFactor (d : ℝ) (4 * q) ν :=
        mul_le_mul_of_nonneg_left hlog_le_chi (by positivity)
    _ ≤ ((M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal + 1) *
          chiFactor (d : ℝ) (4 * q) ν := by
        nlinarith [chiFactor_nonneg (d : ℝ) (4 * q) ν]

/-- **Uniform local chart asymptotic bound (`\eqref{I_a_final}`) — noncritical chart**:
if `D` contains no critical zeros of `\Omega`, then for any compact `K \subseteq D` and derivative
bound `B \in \mathbb{R}`, a single constant `C > 0` controls
`|I_\nu^{\mathrm{loc}} - \nu^{-1} e^{-|\rho|} I_0^{\mathrm{loc}}|` across all `F_g \in C^2_c(D)`
supported in `K` with `C^2` derivatives bounded by `B`. -/
theorem localChart_noncritical_asymptotic_bound_uniform
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_sub : K ⊆ D)
    (hnoncrit : ∀ x ∈ D, Ω x = 0 → gradient Ω x ≠ 0)
    (q B : ℝ) :
    ∃ C > 0, ∀ {F_g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 F_g → tsupport F_g ⊆ K →
      (∀ z, ‖F_g z‖ ≤ B ∧ ‖fderiv ℝ F_g z‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ F_g) z‖ ≤ B) →
      ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
        |localChartSingularIntegral D Ω F_g ρ ν -
          ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤
          C * chiFactor (d : ℝ) (4 * q) ν := by
  have hD_sub_ball1 : D ⊆ Metric.closedBall 0 1 := fun x hx ↦
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hD_unit x hx).le)
  let M_F : ℝ := max B 1
  have hM_F_pos : 0 < M_F := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hemp_reg : IsEmpty (regularZeroEuclidean D Ω) := by
      refine ⟨fun y ↦ y.2.2.2 ?_⟩
      exact Subsingleton.elim _ _
    obtain ⟨c_Ω, hc_Ω_pos, hc_Ω_bound⟩ : ∃ c_Ω > 0, ∀ x ∈ K, c_Ω ≤ |Ω x| := by
      rcases K.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hemp] at hx; exact hx.elim⟩
      · obtain ⟨x_min, hx_min, hmin⟩ :=
          hK_comp.exists_isMinOn hne (continuous_abs.comp hΩ.continuous).continuousOn
        have hne0 : |Ω x_min| ≠ 0 := by
          intro h0
          rw [abs_eq_zero] at h0
          exact hnoncrit x_min (hK_sub hx_min) h0 (Subsingleton.elim _ _)
        exact ⟨|Ω x_min|, lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne0), fun x hx ↦ hmin hx⟩
    let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1)).toReal
    let C_tot : ℝ := ((M_F / c_Ω ^ 2) * V₁ + 1) / Real.log 2
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨C_tot, by positivity, fun {F_g} _ hsupp_K hB_F {ν ρ} hν0 hν_half ↦ ?_⟩
    have hF_bound : ∀ x, |F_g x| ≤ M_F := fun x ↦ by
      rw [← Real.norm_eq_abs]
      exact le_trans (hB_F x).1 (le_max_left B 1)
    have hI₀_zero : localChartAsymptoticIntegral hD_open hΩ F_g = 0 := by
      rw [localChartAsymptoticIntegral_def, integral_of_isEmpty, mul_zero]
    rw [hI₀_zero, mul_zero, sub_zero]
    have hfin : volume D < ⊤ :=
      lt_of_le_of_lt (measure_mono hD_sub_ball1) measure_closedBall_lt_top
    have hpt : ∀ x ∈ D,
        ‖(F_g x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)‖ ≤ M_F / c_Ω ^ 2 := by
      intro x _
      rw [Real.norm_eq_abs]
      by_cases hxK : x ∈ K
      · have hden_pos : 0 < Ω x ^ 2 + ν ^ 2 := by positivity
        rw [abs_div, abs_mul, abs_of_pos hden_pos]
        calc |F_g x| * |Real.cos (ρ * ν⁻¹ * Ω x)| / (Ω x ^ 2 + ν ^ 2)
            ≤ M_F * 1 / c_Ω ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul (hF_bound x) (Real.abs_cos_le_one _) (abs_nonneg _) hM_F_pos.le)
                (sq_pos_of_pos hc_Ω_pos)
                (by have := hc_Ω_bound x hxK; nlinarith [sq_abs (Ω x), sq_nonneg ν])
          _ = M_F / c_Ω ^ 2 := by ring
      · have hx0 : F_g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hsupp_K h)
        simp only [hx0, zero_mul, zero_div, abs_zero]
        positivity
    have hnorm := norm_setIntegral_le_of_norm_le_const hfin hpt
    rw [Real.norm_eq_abs] at hnorm
    have hvol : (volume D).toReal ≤ V₁ :=
      ENNReal.toReal_mono measure_ball_lt_top.ne
        (measure_mono fun x hx ↦ Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hD_unit x hx))
    have hlog_le_chi := log_two_le_chiFactor hν0 hν_half ((0 : ℕ) : ℝ) (4 * q)
    dsimp only [C_tot]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog_pos]
    calc |localChartSingularIntegral D Ω F_g ρ ν| * Real.log 2
        ≤ ((M_F / c_Ω ^ 2) * V₁) * Real.log 2 :=
          mul_le_mul_of_nonneg_right
            (hnorm.trans (mul_le_mul_of_nonneg_left hvol (by positivity))) hlog_pos.le
      _ ≤ ((M_F / c_Ω ^ 2) * V₁) * chiFactor ((0 : ℕ) : ℝ) (4 * q) ν :=
          mul_le_mul_of_nonneg_left hlog_le_chi (by positivity)
      _ ≤ ((M_F / c_Ω ^ 2) * V₁ + 1) * chiFactor ((0 : ℕ) : ℝ) (4 * q) ν :=
          mul_le_mul_of_nonneg_right (by linarith) (chiFactor_nonneg _ _ _)
  · have hd1 : 1 ≤ d := hd_pos
    obtain ⟨M_ray, hM_ray1, hray_all⟩ := exists_ray_deriv_bounds_of_fderiv_bounds hD_bdd hΩ B
    let Z₀ : Set (EuclideanSpace ℝ (Fin d)) := K ∩ {x | Ω x = 0}
    have hZ₀_comp : IsCompact Z₀ :=
      hK_comp.inter_right (isClosed_eq hΩ.continuous continuous_const)
    let V_reg : Set (EuclideanSpace ℝ (Fin d)) := D ∩ {x | gradient Ω x ≠ 0}
    have hV_reg_open : IsOpen V_reg :=
      hD_open.inter (isOpen_ne_fun (continuous_normalVec hΩ) continuous_const)
    have hZ₀_sub : Z₀ ⊆ V_reg := fun x hx ↦ ⟨hK_sub hx.1, hnoncrit x (hK_sub hx.1) hx.2⟩
    obtain ⟨K₁, hK₁_comp, hK₁_sub_V, hZ₀_int⟩ :
        ∃ K₁ : Set (EuclideanSpace ℝ (Fin d)), IsCompact K₁ ∧ K₁ ⊆ V_reg ∧ Z₀ ⊆ interior K₁ := by
      rcases Z₀.eq_empty_or_nonempty with hemp | hne
      · exact ⟨∅, isCompact_empty, empty_subset _, by simp [hemp]⟩
      · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
          hZ₀_comp.exists_thickening_subset_open hV_reg_open hZ₀_sub
        let K₁ := Metric.closedBall 0 1 ∩ closure (Metric.thickening (r₀ / 2) Z₀)
        refine ⟨K₁, (isCompact_closedBall 0 1).inter_right isClosed_closure, ?_, ?_⟩
        · intro x hx
          apply hr₀_sub
          rw [Metric.mem_thickening_iff]
          obtain ⟨z, hz_th, hxz⟩ := Metric.mem_closure_iff.mp hx.2 (r₀ / 2) (by positivity)
          rw [Metric.mem_thickening_iff] at hz_th
          obtain ⟨w, hwZ, hzw⟩ := hz_th
          exact ⟨w, hwZ, lt_of_le_of_lt (dist_triangle x z w) (by linarith only [hxz, hzw])⟩
        · intro x hx
          refine mem_interior.mpr ⟨Metric.ball 0 1 ∩ Metric.thickening (r₀ / 2) Z₀, ?_,
            Metric.isOpen_ball.inter Metric.isOpen_thickening, ?_⟩
          · exact fun z hz ↦ ⟨Metric.ball_subset_closedBall hz.1, subset_closure hz.2⟩
          · exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hD_unit x (hK_sub hx.1)),
              Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using half_pos hr₀_pos⟩⟩
    have hK₁_sub : K₁ ⊆ D := fun x hx ↦ (hK₁_sub_V hx).1
    have hK₁_grad : ∀ x ∈ K₁, gradient Ω x ≠ 0 := fun x hx ↦ (hK₁_sub_V hx).2
    let S₁ : Set (regularZeroEuclidean D Ω) := {y | y.1 ∈ K₁}
    have hS₁_comp : IsCompact S₁ :=
      isCompact_regularZeroEuclidean_of_compact hD_open hΩ hK₁_comp hK₁_sub
        (fun x hx _ ↦ hK₁_grad x hx)
    obtain ⟨c_low, hc_low_pos, hc_low_bound⟩ :
        ∃ c_low > 0, ∀ y : regularZeroEuclidean D Ω, y.1 ∈ K₁ → c_low ≤ ‖normalVec Ω y.1‖ := by
      rcases S₁.eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
        exfalso; have : y ∈ S₁ := hy; rw [hemp] at this; exact this
      · obtain ⟨y_min, hy_min, hmin⟩ :=
          hS₁_comp.exists_isMinOn hne
            (((continuous_normalVec hΩ).comp continuous_subtype_val).norm).continuousOn
        exact ⟨‖normalVec Ω y_min.1‖, norm_pos_iff.mpr y_min.2.2.2, fun y hy ↦ hmin hy⟩
    obtain ⟨M_g_raw, hM_g_raw⟩ :=
      hK₁_comp.exists_bound_of_continuousOn (continuous_normalVec hΩ).continuousOn
    let M_g : ℝ := max M_g_raw 1
    have hM_g_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨δ_K₁, hδ_K₁_pos, hδ_K₁_sub⟩ : ∃ δ > 0, Metric.thickening δ K₁ ⊆ D := by
      rcases K₁.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, by simp [hemp]⟩
      · exact hK₁_comp.exists_thickening_subset_open hD_open hK₁_sub
    obtain ⟨Θ₁, hΘ₁_mem, htub_all⟩ := tubular_lintegral_eq hD_open hD_bdd hΩ hd1
    obtain ⟨Θ₂, hΘ₂_mem, _, _, hμ_bounds⟩ := normalJacobianFactor_bounds hD_bdd hΩ
    obtain ⟨Θ₃, hΘ₃_mem, hfib_all⟩ :=
      fiberOscillatoryIntegral_sub_asymptotic_le_of_ray_bounds hD_bdd hΩ
    obtain ⟨Θ₄, hΘ₄_mem, hinj_all⟩ := normalParamMap_injOn hD_bdd (hΩ.of_le (by norm_cast))
    let Θ_min := min Θ₁ (min Θ₂ (min Θ₃ (min Θ₄ (δ_K₁ / (2 * M_g)))))
    let Θ := (1 / 2) * Θ_min
    have hΘ_min_pos : 0 < Θ_min :=
      lt_min hΘ₁_mem.1 (lt_min hΘ₂_mem.1 (lt_min hΘ₃_mem.1 (lt_min hΘ₄_mem (by positivity))))
    have hΘ_pos : 0 < Θ := by dsimp only [Θ]; linarith only [hΘ_min_pos]
    have hΘ_lt_min : Θ < Θ_min := by dsimp only [Θ]; linarith only [hΘ_min_pos]
    have hΘ_lt1 : Θ < Θ₁ := lt_of_lt_of_le hΘ_lt_min (min_le_left _ _)
    have hΘ_lt2 : Θ < Θ₂ :=
      lt_of_lt_of_le hΘ_lt_min (le_trans (min_le_right _ _) (min_le_left _ _))
    have hΘ_lt3 : Θ < Θ₃ :=
      lt_of_lt_of_le hΘ_lt_min
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hΘ_lt4 : Θ < Θ₄ :=
      lt_of_lt_of_le hΘ_lt_min
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hΘ_δK : Θ < δ_K₁ / (2 * M_g) :=
      lt_of_lt_of_le hΘ_lt_min
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_right _ _))))
    obtain ⟨C_fib, hC_fib_pos, hfib_bound⟩ := hfib_all Θ ⟨hΘ_pos, hΘ_lt3⟩ hM_ray1
    have hmapD_S₁ : ∀ y : regularZeroEuclidean D Ω, y.1 ∈ K₁ →
        ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D := by
      intro y hyK₁ θ hθ
      apply hδ_K₁_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨y.1, hyK₁, ?_⟩
      rw [dist_eq_norm, normalParamMap_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hθ_abs : |θ| < Θ := abs_lt.mpr hθ
      have hg_le : ‖normalVec Ω y.1‖ ≤ M_g :=
        le_trans (hM_g_raw y.1 hyK₁) (le_max_left _ _)
      calc |θ| * ‖normalVec Ω y.1‖ ≤ Θ * M_g :=
            mul_le_mul hθ_abs.le hg_le (norm_nonneg _) hΘ_pos.le
        _ < (δ_K₁ / (2 * M_g)) * M_g := mul_lt_mul_of_pos_right hΘ_δK hM_g_pos
        _ = δ_K₁ / 2 := by field_simp [hM_g_pos.ne']
        _ < δ_K₁ := by linarith only [hδ_K₁_pos]
    obtain ⟨C_all, hC_all_pos, hC_all⟩ :=
      localChart_noncritical_bound_of_tubular hD_open hD_unit hΩ hK_comp
        hK₁_comp hK₁_sub hZ₀_int hK₁_grad hc_low_pos hc_low_bound hΘ_pos hmapD_S₁
        (hinj_all Θ ⟨hΘ_pos, hΘ_lt4⟩)
        (fun x₀ hx₀ θ hθ ↦
          le_trans (inv_nonneg.mpr (by linarith)) (hμ_bounds Θ ⟨hΘ_pos, hΘ_lt2⟩ x₀ hx₀ θ hθ).1)
        (htub_all Θ ⟨hΘ_pos, hΘ_lt1⟩)
        hM_F_pos hC_fib_pos hd1 q
    refine ⟨C_all, hC_all_pos, fun {F_g} hFg hsupp_K hB_F {ν ρ} hν0 hν_half ↦ ?_⟩
    have hF_bound : ∀ x, |F_g x| ≤ M_F := fun x ↦ by
      rw [← Real.norm_eq_abs]
      exact le_trans (hB_F x).1 (le_max_left B 1)
    exact hC_all hFg hsupp_K hF_bound (hfib_bound hFg (hray_all hFg hB_F)) hν0 hν_half

/-- **Local chart asymptotic bound (`\eqref{I_a_final}`) — noncritical chart**:
if `D` contains no critical zeros of `\Omega` (`\Omega(x) = 0 \implies \nabla\Omega(x) \neq 0`),
then `|I_\nu^{\mathrm{loc}} - \nu^{-1} e^{-|\rho|} I_0^{\mathrm{loc}}| \leq C \chi_{d, 4q}(\nu)`
uniformly for `\nu \in (0, 1/2]` and `\rho \in \mathbb{R}`. -/
theorem localChart_noncritical_asymptotic_bound
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (hFg : ContDiff ℝ 2 F_g) (hsupp_sub : tsupport F_g ⊆ D)
    (hnoncrit : ∀ x ∈ D, Ω x = 0 → gradient Ω x ≠ 0)
    (q : ℝ) :
    ∃ C > 0, ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |localChartSingularIntegral D Ω F_g ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤
        C * chiFactor (d : ℝ) (4 * q) ν := by
  let K := tsupport F_g
  have hK_comp : IsCompact K :=
    hD_bdd.isCompact_closure.of_isClosed_subset (isClosed_tsupport F_g)
      (hsupp_sub.trans subset_closure)
  have hcs0 : HasCompactSupport F_g := hK_comp
  obtain ⟨B₀, hB₀⟩ := hcs0.exists_bound_of_continuous hFg.continuous
  have hcs1 : HasCompactSupport (fderiv ℝ F_g) := hcs0.fderiv ℝ
  obtain ⟨B₁, hB₁⟩ := hcs1.exists_bound_of_continuous
    (hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
  have hcs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ F_g)) := hcs1.fderiv ℝ
  obtain ⟨B₂, hB₂⟩ := hcs2.exists_bound_of_continuous
    (((hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
      (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1))).continuous
  let B := max B₀ (max B₁ B₂)
  obtain ⟨C, hC_pos, hC⟩ := localChart_noncritical_asymptotic_bound_uniform hD_open hD_bdd
    hD_unit hΩ hK_comp hsupp_sub hnoncrit q B
  refine ⟨C, hC_pos, fun {ν ρ} hν0 hν_half ↦ hC hFg Subset.rfl (fun z ↦ ⟨?_, ?_, ?_⟩) hν0 hν_half⟩
  · exact le_trans (hB₀ z) (le_max_left _ _)
  · exact le_trans (hB₁ z) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (hB₂ z) (le_trans (le_max_right _ _) (le_max_right _ _))

end NoncriticalChart

end Papers.arxiv_2509_21604
