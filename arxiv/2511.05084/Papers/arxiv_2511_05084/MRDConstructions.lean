module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Gómez-Torrecillas, F. J. Lobillo,
   Gabriel Navarro, Paolo Santonastaso, "Adjoint and duality for rank-metric codes in a skew
   polynomial framework", arXiv:2511.05084 (v1), https://arxiv.org/abs/2511.05084. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05084.SkewRankCodes
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# MRD Code Constructions: Sheekey and LSS Skew-Polynomial Codes

Formalizes Theorems 5.4 (`eq:johncodes`, Sheekey 2020 Thm 7) and 5.5
(`eq:finiteextensiontrombzhou`, Lobillo--Santonastaso--Sheekey 2025 Thm 6.1) of
*Adjoint and duality for rank-metric codes in a skew polynomial framework*
(`arXiv:2511.05084v1`, Subsec. 5.2): `norm_coeff_eq_of_dvd_centralSkewPoly`,
`sheekeyCodeSubmodule`, `finrank_sheekeyCodeSubmodule`, `sheekeyCode_minRankDist`,
`sheekeyCode_isMRDCode`, `lssCodeSubmodule`, `finrank_lssCodeSubmodule`,
`lssCode_minRankDist`, `lssCode_isMRDCode`, and `odd_card_of_not_isSquare_finiteField`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Determinant helpers and the core divisor-norm identity -/

section CoreDeterminantIdentity

private lemma pos_natDegree_of_monic_irred {F : Type*} [Field F] {F_poly : Polynomial F}
    (hm : F_poly.Monic) (hi : Irreducible F_poly) : 0 < F_poly.natDegree :=
  Nat.pos_of_ne_zero fun h ↦
    hi.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hm h ▸ isUnit_one)

private lemma det_galGen {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) :
    LinearMap.det σ.toLinearMap = (-1 : F) ^ (Module.finrank F L - 1) := by
  have hord : Module.finrank F L = orderOf σ := by
    have h1 := Nat.card_zpowers σ; rw [hσ] at h1
    rw [← IsGalois.card_aut_eq_finrank F L, ← Nat.card_univ, ← Subgroup.coe_top]; simpa using h1
  have hn_pos : 0 < Module.finrank F L := Module.finrank_pos
  have hchar : σ.toLinearMap.charpoly = Polynomial.X ^ Module.finrank F L - Polynomial.C 1 :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_X_pow_sub_C _ hn_pos.ne')
      (LinearMap.charpoly_monic _)
      (by rw [hord, ← minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ)]
          exact LinearMap.minpoly_dvd_charpoly _)
      (by rw [LinearMap.charpoly_natDegree, Polynomial.natDegree_X_pow_sub_C])
  rw [LinearMap.det_eq_sign_charpoly_coeff, hchar, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_zero, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hn_pos.ne']
  conv_lhs => rw [show Module.finrank F L = (Module.finrank F L - 1) + 1 by omega, pow_succ]
  ring

private lemma det_companionMatrix {L : Type*} [CommRing L] {m : ℕ} (hm : 0 < m) (u : Fin m → L) :
    Matrix.det (Matrix.of fun i j : Fin m ↦
      if (j : ℕ) + 1 = m then u i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) =
      (-1 : L) ^ (m - 1) * u ⟨0, hm⟩ := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  set A : Matrix (Fin (m' + 1)) (Fin (m' + 1)) L := Matrix.of fun i j ↦
    if (j : ℕ) + 1 = m' + 1 then u i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last m')]
  · have hsub : A.submatrix Fin.succ (Fin.last m').succAbove = 1 := by
      ext i k; simp only [Matrix.submatrix_apply, Fin.succAbove_last, A, Matrix.of_apply,
        Fin.val_castSucc, Fin.val_succ, Matrix.one_apply, Fin.ext_iff]
      split_ifs <;> simp_all <;> omega
    rw [show A 0 (Fin.last m') = u ⟨0, Nat.succ_pos m'⟩ by simp [A], hsub, Matrix.det_one,
      mul_one, Fin.val_last]; rfl
  · intro j _ hj; suffices A 0 j = 0 by rw [this, mul_zero, zero_mul]
    dsimp only [A, Matrix.of_apply]; split_ifs with h1 h2
    · exact absurd (Fin.ext (by simpa [Fin.val_last] using h1)) hj
    · simp at h2
    · rfl
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private lemma det_leftMul_matrix_module {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {n k : ℕ} (hn : 0 < n) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (φ : Matrix (Fin n) (Fin n) E →ₐ[E] Module.End E V)
    (hdim : Module.finrank E V = n * k) (M : Matrix (Fin n) (Fin n) E) :
    LinearMap.det ((φ M).restrictScalars F) = (Algebra.norm F M.det) ^ k := by
  let i₀ : Fin n := ⟨0, hn⟩; let e (i j : Fin n) := Matrix.single i j (1 : E)
  have he_mul (i₁ j₁ i₂ j₂ : Fin n) : e i₁ j₁ * e i₂ j₂ = if j₁ = i₂ then e i₁ j₂ else 0 := by
    by_cases h : j₁ = i₂ <;> simp [e, h, Matrix.single_mul_single_of_ne]
  have he_sum : ∑ i : Fin n, e i i = 1 := by
    ext a b; rw [Matrix.sum_apply]; simp only [e, Matrix.single_apply, Matrix.one_apply]
    by_cases hab : a = b; · subst hab; simp
    · simp only [hab, ↓reduceIte]; exact Finset.sum_eq_zero fun i _ ↦
        ite_eq_right_iff.mpr fun h ↦ (hab (h.1.symm.trans h.2)).elim
  have hM_col (j : Fin n) : M * e j i₀ = ∑ i : Fin n, M i j • e i i₀ := by
    ext a b; rw [Matrix.mul_apply, Matrix.sum_apply]; simp only [e, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]; by_cases hb : i₀ = b <;> simp [hb, eq_comm]
  let W : Submodule E V := LinearMap.range (φ (e i₀ i₀))
  have hidem : ∀ w ∈ W, φ (e i₀ i₀) w = w := by rintro w ⟨v, rfl⟩; rw [← mul_apply_eq_comp,
    ← map_mul, he_mul, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  let eΨ : (Fin n → W) ≃ₗ[E] V := LinearEquiv.ofLinearMap
    { toFun := fun w ↦ ∑ i : Fin n, φ (e i i₀) (w i).1
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
    { toFun := fun v i ↦ ⟨φ (e i₀ i) v, φ (e i₀ i) v, by rw [← mul_apply_eq_comp, ← map_mul,
        he_mul, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext fun v ↦ by
      have h1 : (∑ i : Fin n, φ (e i i₀) * φ (e i₀ i)) = 1 := by
        simp only [← map_mul, he_mul, ↓reduceIte, ← map_sum, he_sum, map_one]
      simpa [LinearMap.sum_apply, mul_apply_eq_comp] using congrArg (· v) h1)
    (LinearMap.ext fun w ↦ funext fun j ↦ Subtype.ext <| by
      change φ (e i₀ j) (∑ i : Fin n, φ (e i i₀) (w i).1) = (w j).1
      simp_rw [map_sum, ← mul_apply_eq_comp, ← map_mul, he_mul]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [ite_eq_right hij.symm]) (by simp),
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hidem _ (w j).2])
  have hW_dim : Module.finrank E W = k := Nat.eq_of_mul_eq_mul_left hn <| by
    simpa [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, hdim] using eΨ.finrank_eq
  let eW : W ≃ₗ[E] (Fin k → E) := LinearEquiv.ofFinrankEq W (Fin k → E) (by simp [hW_dim])
  let eTot : V ≃ₗ[E] (Fin k → (Fin n → E)) := eΨ.symm.trans ((LinearEquiv.piCongrRight fun _ ↦
    eW).trans ⟨⟨⟨fun x s i ↦ x i s, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun x i s ↦ x s i, fun _ ↦ rfl, fun _ ↦ rfl⟩)
  have hconj : (eTot : V →ₗ[E] _) ∘ₗ φ M ∘ₗ (eTot.symm : _ →ₗ[E] V) =
      LinearMap.pi fun s : Fin k ↦ M.mulVecLin ∘ₗ LinearMap.proj s := by
    refine LinearMap.ext fun x ↦ eTot.symm.injective ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    change φ M (∑ j : Fin n, φ (e j i₀) (eW.symm fun s ↦ x s j).1) =
      ∑ i : Fin n, φ (e i i₀) (eW.symm fun s ↦ (M *ᵥ x s) i).1
    have hbv (i : Fin n) : eW.symm (fun s ↦ (M *ᵥ x s) i) =
        ∑ j : Fin n, M i j • eW.symm fun s ↦ x s j := by
      simp_rw [← map_smul eW.symm]; rw [← map_sum]; congr 1; ext s
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hbv, Submodule.coe_sum, SetLike.val_smul, map_sum, ← mul_apply_eq_comp, ← map_mul,
      hM_col, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]; exact Finset.sum_comm
  have hdet_mulVec : LinearMap.det M.mulVecLin = M.det := by
    rw [← LinearMap.det_toMatrix' M.mulVecLin]; congr 1; ext a b
    simp [LinearMap.toMatrix'_apply, Matrix.mulVec_single]
  rw [LinearMap.det_restrictScalars, ← LinearMap.det_conj (φ M) eTot, hconj, LinearMap.det_pi,
    Finset.prod_const, Finset.card_fin, hdet_mulVec, map_pow]

private lemma pow_neg_one_mul_neg_eq {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    {n : ℕ} (hn : 0 < n) (ζ a b : K) (ha : a + 1 = 0) (hb : b + ζ = 0) :
    a ^ n * b = algebraMap F K ((-1 : F) ^ (n - 1)) * ζ := by
  rw [eq_neg_of_add_eq_zero_left ha, eq_neg_of_add_eq_zero_left hb, mul_neg,
    neg_eq_neg_one_mul ((-1 : K) ^ n * ζ), ← mul_assoc, ← pow_succ',
    show n + 1 = (n - 1) + 2 by omega, pow_add, show (-1 : K) ^ 2 = 1 by norm_num, mul_one,
    map_pow, map_neg, map_one]

private lemma det_M_RF_gen {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    (M_RF (gen (centralSkewPoly σ F_poly))).det =
      algebraMap F (CenterSubalgebra σ F_poly) ((-1 : F) ^ (Module.finrank F L - 1)) *
        ⟨gen (centralSkewPoly σ F_poly) ^ Module.finrank F L, by
          rw [← mul_one (Module.finrank F L)]
          exact gen_pow_mul_finrank_mem_center hσ F_poly 1⟩ := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; let E := CenterSubalgebra σ F_poly
  let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
  let n := Module.finrank F L; let s := F_poly.natDegree
  have hn_pos : 0 < n := Module.finrank_pos
  have hs_pos := pos_natDegree_of_monic_irred hF_monic hF_irred
  let X_M : Matrix (Fin n) (Fin n) E := M_RF (gen (centralSkewPoly σ F_poly))
  let ζ : E := ⟨gen (centralSkewPoly σ F_poly) ^ Module.finrank F L,
    by rw [← mul_one (Module.finrank F L)]; exact gen_pow_mul_finrank_mem_center hσ F_poly 1⟩
  have hev_XM : Polynomial.aeval X_M (Polynomial.X ^ n - Polynomial.C ζ) = 0 := by
    have hXM : X_M ^ n = algebraMap E (Matrix (Fin n) (Fin n) E) ζ := by
      change M_RF (gen (centralSkewPoly σ F_poly)) ^ n = algebraMap E _ ζ
      rw [← map_pow]; exact M_RF.commutes ζ
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hXM, sub_self]
  have hX_monic := Polynomial.monic_X_pow_sub_C ζ hn_pos.ne'
  have hint : IsIntegral E X_M := ⟨Polynomial.X ^ n - Polynomial.C ζ, hX_monic, hev_XM⟩
  have hn_le_min : n ≤ (minpoly E X_M).natDegree := by
    by_contra! hlt; let P := minpoly E X_M; have hltP : P.natDegree < n := hlt
    have hP_ev : ∑ i ∈ Finset.range n, P.coeff i • X_M ^ i = 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hlt)) fun i _ hi ↦ by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp (Finset.mem_range.not.mp hi)),
            zero_smul], ← Polynomial.aeval_eq_sum_range]; exact minpoly.aeval E X_M
    have hR_sum : ∑ i ∈ Finset.range n, (P.coeff i : SkewQuotRing σ F_poly) *
        gen (centralSkewPoly σ F_poly) ^ i = 0 := by
      have h1 := congrArg M_RF.symm hP_ev; rw [map_zero, map_sum] at h1; rw [← h1]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, map_pow, M_RF.symm_apply_apply, Algebra.smul_def]; rfl
    let c i j := quotCoeff hσ hF_monic (P.coeff i : SkewQuotRing σ F_poly) (n * j)
    let d t := c (t % n) (t / n)
    have hsplit (m : ℕ) (F₀ : ℕ → SkewQuotRing σ F_poly) :
        ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, F₀ (n * j + i) =
          ∑ t ∈ Finset.range (n * m), F₀ t := by
      induction m with | zero => simp | succ m ih =>
        rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
    have hR_expand : ∑ t ∈ Finset.range (n * s),
        baseHom (centralSkewPoly σ F_poly) (d t) * gen (centralSkewPoly σ F_poly) ^ t = 0 := by
      rw [← hsplit, Finset.sum_comm, ← hR_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      conv_rhs => rw [← sum_range_mul_eq_sum_range hσ hF_monic hF_irred
        (P.coeff i : SkewQuotRing σ F_poly) (P.coeff i).2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; have h := Finset.mem_range.mp hi
      rw [mul_assoc, ← pow_add]; dsimp only [d, c]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h, Nat.mul_add_div hn_pos,
        Nat.div_eq_of_lt h, add_zero]
    have hd0 : ∀ t < n * s, d t = 0 := fun t ht ↦ by
      have hc := quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic d ht
      have hz := quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic (fun _ ↦ 0) ht
      simp only [map_zero, zero_mul, Finset.sum_const_zero] at hz; rw [hR_expand, hz] at hc
      exact hc.symm
    have hcoeff0 : P.coeff P.natDegree = 0 := Subtype.ext <| by
      rw [ZeroMemClass.coe_zero, ← sum_range_mul_eq_sum_range hσ hF_monic hF_irred _
        (P.coeff P.natDegree).2]
      refine Finset.sum_eq_zero fun j hj ↦ ?_; have hj_lt : j < s := Finset.mem_range.mp hj
      have hcij : c P.natDegree j = 0 := by
        simpa [d, Nat.mod_eq_of_lt hltP, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hltP]
          using hd0 (n * j + P.natDegree) (by nlinarith)
      change baseHom (centralSkewPoly σ F_poly) (c P.natDegree j) *
        gen (centralSkewPoly σ F_poly) ^ (n * j) = 0; rw [hcij, map_zero, zero_mul]
    have hPm := minpoly.monic hint; rw [Polynomial.Monic, Polynomial.leadingCoeff, hcoeff0] at hPm
    exact one_ne_zero hPm.symm
  have hmin_eq_X : minpoly E X_M = Polynomial.X ^ n - Polynomial.C ζ :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hX_monic
      (minpoly.dvd E X_M hev_XM) (by rw [Polynomial.natDegree_X_pow_sub_C]; exact hn_le_min)).symm
  have hmin_eq_char : minpoly E X_M = X_M.charpoly :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (Matrix.charpoly_monic X_M) (Matrix.minpoly_dvd_charpoly X_M)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hn_le_min)).symm
  have h1 := Matrix.det_eq_sign_charpoly_coeff X_M
  rw [← hmin_eq_char, hmin_eq_X, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_zero, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hn_pos.ne',
    zero_sub, Fintype.card_fin] at h1
  rw [h1]; exact pow_neg_one_mul_neg_eq hn_pos ζ _ _ (neg_add_cancel 1) (neg_add_cancel ζ)

private lemma norm_center_gen_pow {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) :
    Algebra.norm F (⟨gen (centralSkewPoly σ F_poly) ^ Module.finrank F L, by
      rw [← mul_one (Module.finrank F L)]
      exact gen_pow_mul_finrank_mem_center hσ F_poly 1⟩ : CenterSubalgebra σ F_poly) =
      (-1 : F) ^ F_poly.natDegree * F_poly.coeff 0 := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; let E := CenterSubalgebra σ F_poly
  have _ : FiniteDimensional F E :=
    (centerBasisLinearEquiv hσ hF_monic hF_irred).finiteDimensional
  let ζ : E := ⟨gen (centralSkewPoly σ F_poly) ^ Module.finrank F L,
    by rw [← mul_one (Module.finrank F L)]; exact gen_pow_mul_finrank_mem_center hσ F_poly 1⟩
  have hζ : ζ = polyToCenter hσ F_poly Polynomial.X := Subtype.ext <| by
    rw [val_polyToCenter hσ F_poly Polynomial.X, Polynomial.natDegree_X, Finset.sum_range_succ,
      Finset.sum_range_one, Polynomial.coeff_X_zero, Polynomial.coeff_X_one, map_zero, map_zero,
      zero_mul, zero_add, map_one, map_one, one_mul, mul_one]
  have hmin : minpoly F ζ = F_poly := (minpoly.eq_of_irreducible_of_monic hF_irred
    (by rw [hζ, Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left, AlgHom.id_apply,
      polyToCenter_self]) hF_monic).symm
  have hchar : (Algebra.lmul F E ζ).charpoly = F_poly := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF_monic
      (LinearMap.charpoly_monic (Algebra.lmul F E ζ)) ?_
      (by rw [LinearMap.charpoly_natDegree, finrank_centerSubalgebra hσ hF_monic hF_irred])
    have hdvd := LinearMap.minpoly_dvd_charpoly (Algebra.lmul F E ζ)
    rwa [minpoly.algHom_eq (Algebra.lmul F E) Algebra.lmul_injective, hmin] at hdvd
  rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, hchar,
    finrank_centerSubalgebra hσ hF_monic hF_irred]

private lemma norm_det_M_RF_gen {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    Algebra.norm F (M_RF (gen (centralSkewPoly σ F_poly))).det =
      (-1 : F) ^ (F_poly.natDegree * Module.finrank F L) * F_poly.coeff 0 := by
  have hn_pos : 0 < Module.finrank F L := Module.finrank_pos
  rw [det_M_RF_gen hσ hF_monic hF_irred M_RF, map_mul, Algebra.norm_algebraMap,
    finrank_centerSubalgebra hσ hF_monic hF_irred, norm_center_gen_pow hσ hF_monic hF_irred,
    ← pow_mul, ← mul_assoc, ← pow_add,
    show (Module.finrank F L - 1) * F_poly.natDegree + F_poly.natDegree =
      F_poly.natDegree * Module.finrank F L by zify [hn_pos]; ring]

private lemma det_leftMul_X_quot {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {m : ℕ} (hm : 0 < m) (c : ℕ → L)
    (hcm : c m ≠ 0) :
    let g : SkewRing σ := ∑ i ∈ Finset.range (m + 1), C (c i) * (X : SkewRing σ) ^ i
    let V := SkewRing σ ⧸ Ideal.span ({g} : Set (SkewRing σ))
    let _ : Module F V := Module.compHom V (algebraMap F L)
    let _ : IsScalarTower F L V := ⟨fun r a v ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    ∀ (_hg_deg : g.natDegree = m) (_hg_ne : g ≠ 0) (T_X : V →ₗ[F] V),
      (∀ p : SkewRing σ, T_X (Submodule.Quotient.mk p) = Submodule.Quotient.mk (X * p)) →
      LinearMap.det T_X = (-1 : F) ^ (m * (Module.finrank F L - 1)) *
        ((-1 : F) ^ (m * Module.finrank F L) * (Algebra.norm F (c m))⁻¹ *
          Algebra.norm F (c 0)) := by
  intro g V _ _ hg_deg hg_ne T_X hTX
  let e_fin : (Fin m → L) ≃ₗ[L] V :=
    (LinearEquiv.funCongrLeft L L (finCongr hg_deg)).trans (quotSpanEquivFin hg_ne).symm
  have he_fin_apply (w : Fin m → L) :
      e_fin w = Submodule.Quotient.mk (∑ i : Fin m, C (w i) * (X : SkewRing σ) ^ (i : ℕ)) := by
    change (quotSpanEquivFin hg_ne).symm (fun i ↦ w (finCongr hg_deg i)) = _
    rw [quotSpanEquivFin_symm_apply hg_ne]; congr 1
    exact Fintype.sum_equiv (finCongr hg_deg) _ _ fun i ↦ by rw [C_mul_X_pow_eq_monomial]; rfl
  let shiftRep : (Fin m → L) →ₗ[L] V :=
    { toFun := fun w ↦ Submodule.Quotient.mk
        (∑ i : Fin m, C (w i) * (X : SkewRing σ) ^ ((i : ℕ) + 1))
      map_add' := fun _ _ ↦ by
        rw [← Submodule.Quotient.mk_add, ← Finset.sum_add_distrib]
        exact congrArg Submodule.Quotient.mk <| Finset.sum_congr rfl fun i _ ↦ by
          rw [Pi.add_apply, map_add, add_mul]
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Finset.smul_sum]
        exact congrArg Submodule.Quotient.mk <| Finset.sum_congr rfl fun i _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul] }
  let C_lin : (Fin m → L) →ₗ[L] (Fin m → L) := e_fin.symm.toLinearMap.comp shiftRep
  let sigmaMap : (Fin m → L) →ₗ[F] (Fin m → L) :=
    LinearMap.pi fun i ↦ σ.toLinearMap.comp (LinearMap.proj i)
  have hconj : ((e_fin.symm.restrictScalars F : V →ₗ[F] (Fin m → L)) ∘ₗ T_X ∘ₗ
      (e_fin.restrictScalars F : (Fin m → L) →ₗ[F] V)) =
      (C_lin.restrictScalars F).comp sigmaMap := by
    refine LinearMap.ext fun w ↦ ?_; change e_fin.symm (T_X (e_fin w)) = C_lin (sigmaMap w)
    apply congrArg e_fin.symm; rw [he_fin_apply w, hTX, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_assoc, skewRing_X_mul_C, mul_assoc, ← pow_succ']]; rfl
  have hXm : (Submodule.Quotient.mk ((X : SkewRing σ) ^ m) : V) = Submodule.Quotient.mk
      (∑ i : Fin m, C (-(c m)⁻¹ * c (i : ℕ)) * (X : SkewRing σ) ^ (i : ℕ)) := by
    have hg0 : (Submodule.Quotient.mk (C (c m) * (X : SkewRing σ) ^ m +
        ∑ i : Fin m, C (c (i : ℕ)) * (X : SkewRing σ) ^ (i : ℕ)) : V) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (c i) * (X : SkewRing σ) ^ i) m, add_comm,
        ← Finset.sum_range_succ (fun i ↦ C (c i) * (X : SkewRing σ) ^ i) m]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self g)
    rw [Submodule.Quotient.mk_add, add_eq_zero_iff_eq_neg] at hg0
    have hsmul := congrArg ((c m)⁻¹ • ·) hg0
    rw [← Submodule.Quotient.mk_smul, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcm,
      C_one, one_mul, ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_smul, smul_neg,
      ← neg_smul, Finset.smul_sum] at hsmul
    rw [hsmul]; exact congrArg Submodule.Quotient.mk <| Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_eq_C_mul, ← mul_assoc, ← C_mul]
  have hsingle (q : ℕ) (r : Fin m) :
      ∑ k : Fin m, C ((Pi.single r (1 : L) : Fin m → L) k) * (X : SkewRing σ) ^ ((k : ℕ) + q) =
        (X : SkewRing σ) ^ ((r : ℕ) + q) :=
    (Finset.sum_eq_single r (fun k _ hkr ↦ by rw [Pi.single_eq_of_ne hkr, map_zero, zero_mul])
      (by simp)).trans (by rw [Pi.single_eq_same, C_one, one_mul])
  have hC_mat : LinearMap.toMatrix' C_lin = Matrix.of fun i j : Fin m ↦
      if (j : ℕ) + 1 = m then -(c m)⁻¹ * c (i : ℕ)
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
    ext i j; rw [LinearMap.toMatrix'_apply]; change (e_fin.symm (shiftRep (Pi.single j 1))) i = _
    rw [show shiftRep (Pi.single j (1 : L)) = Submodule.Quotient.mk ((X : SkewRing σ) ^
      ((j : ℕ) + 1)) from by change Submodule.Quotient.mk _ = _; rw [hsingle 1 j]]
    by_cases hj : (j : ℕ) + 1 = m
    · rw [show (Submodule.Quotient.mk ((X : SkewRing σ) ^ ((j : ℕ) + 1)) : V) =
          e_fin (fun r : Fin m ↦ -(c m)⁻¹ * c (r : ℕ)) from by rw [hj, hXm, he_fin_apply],
        e_fin.symm_apply_apply]; simp [hj]
    · let j1 : Fin m := ⟨(j : ℕ) + 1, by omega⟩
      have hmk : (Submodule.Quotient.mk ((X : SkewRing σ) ^ ((j : ℕ) + 1)) : V) =
          e_fin (Pi.single j1 (1 : L)) := by
        rw [he_fin_apply]; simpa only [add_zero] using congrArg Submodule.Quotient.mk
          (hsingle 0 j1).symm
      rw [hmk, e_fin.symm_apply_apply]; simp [hj, Pi.single_apply, j1, Fin.ext_iff]
  have hdet_C_L : LinearMap.det C_lin = (-1 : L) ^ m * (c m)⁻¹ * c 0 := by
    rw [← LinearMap.det_toMatrix' C_lin, hC_mat, det_companionMatrix hm]
    change (-1 : L) ^ (m - 1) * (-(c m)⁻¹ * c 0) = (-1 : L) ^ m * (c m)⁻¹ * c 0
    rw [show (-1 : L) ^ m = (-1 : L) ^ ((m - 1) + 1) by congr 1; omega, pow_succ]; ring
  have hdet_C_F : LinearMap.det (C_lin.restrictScalars F) =
      (-1 : F) ^ (m * Module.finrank F L) * (Algebra.norm F (c m))⁻¹ * Algebra.norm F (c 0) := by
    rw [LinearMap.det_restrictScalars, hdet_C_L, map_mul, map_mul, Algebra.norm_inv,
      show (-1 : L) ^ m = algebraMap F L ((-1 : F) ^ m) by simp, Algebra.norm_algebraMap,
      ← pow_mul]
  have hdet_sigma : LinearMap.det sigmaMap = (-1 : F) ^ (m * (Module.finrank F L - 1)) := by
    rw [LinearMap.det_pi, Finset.prod_const, Finset.card_fin, det_galGen hσ, ← pow_mul, mul_comm]
  have hsymm : ((e_fin.symm.restrictScalars F : V ≃ₗ[F] (Fin m → L)).symm :
      (Fin m → L) →ₗ[F] V) = e_fin.restrictScalars F := by ext; rfl
  rw [← LinearMap.det_conj T_X (e_fin.symm.restrictScalars F), hsymm, hconj, LinearMap.det_comp,
    hdet_C_F, hdet_sigma]; ring

/-- **Core divisor-norm identity**: if $g = \sum_{i=0}^{sk} c_i x^i \in L[x;\sigma]$ represents
a nonzero codeword in $R_F$ whose matrix image has rank $\le n - k$, then $c_{sk} \neq 0$,
$c_0 \neq 0$, and $N_{L/F}(c_{sk}) \cdot ((-1)^{sk(n-1)} F_0^k) = N_{L/F}(c_0)$. -/
theorem norm_coeff_eq_of_dvd_centralSkewPoly {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (c : ℕ → L)
    (hnonzero : quotMk (centralSkewPoly σ F_poly)
      (∑ i ∈ Finset.range (F_poly.natDegree * k + 1), C (c i) * (X : SkewRing σ) ^ i) ≠ 0)
    (hrank : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      (M_RF (quotMk (centralSkewPoly σ F_poly) (∑ i ∈ Finset.range (F_poly.natDegree * k + 1),
        C (c i) * (X : SkewRing σ) ^ i))).rank ≤ Module.finrank F L - k) :
    c (F_poly.natDegree * k) ≠ 0 ∧ c 0 ≠ 0 ∧
      Algebra.norm F (c (F_poly.natDegree * k)) *
        ((-1 : F) ^ (F_poly.natDegree * k * (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) =
        Algebra.norm F (c 0) := by
  classical
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let E := CenterSubalgebra σ F_poly; let f := centralSkewPoly σ F_poly
  let n := Module.finrank F L; let s := F_poly.natDegree
  have hn_pos : 0 < n := Module.finrank_pos; have hk_lt : k < n := hk
  have hs_pos := pos_natDegree_of_monic_irred hF_monic hF_irred
  let g : SkewRing σ := ∑ i ∈ Finset.range (s * k + 1), C (c i) * (X : SkewRing σ) ^ i
  have hg_ne : g ≠ 0 := fun h0 ↦ hnonzero (by change quotMk f g = 0; rw [h0, map_zero])
  have hg_deg_le : g.natDegree ≤ s * k := natDegree_le_iff.mpr fun j hj ↦ by
    rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun i hi ↦ by
      rw [C_mul_X_pow_eq_monomial, coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (not_le_of_gt hj)
  have hrgcd_deg : s * k ≤ (rgcd g f).natDegree := by
    have hrank' : (M_RF (quotMk (centralSkewPoly σ F_poly) g)).rank ≤ n - k := hrank
    rw [natDegree_rgcd_eq_mul_sub_rank hσ hF_monic hF_irred M_RF g]
    exact Nat.mul_le_mul_left s (by omega)
  have hdg := (isRightGcd_rgcd g f).rightDvd_left.natDegree_le hg_ne
  have hg_deg : g.natDegree = s * k := le_antisymm hg_deg_le (hrgcd_deg.trans hdg)
  have hc_sk : c (s * k) ≠ 0 := by
    have hg_coeff : coeff g (s * k) = c (s * k) := by
      rw [finsetSum_coeff]; simp_rw [C_mul_X_pow_eq_monomial, coeff_monomial]
      rw [Finset.sum_eq_single (s * k) (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ (hij h).elim)
        (by simp)]; simp
    rw [← hg_coeff, ← hg_deg, ← leadingCoeff_def]; exact leadingCoeff_eq_zero.not.mpr hg_ne
  have hdvd_f : g ∣ᵣ f := by
    have hd_deg : (rgcd g f).natDegree = g.natDegree := le_antisymm hdg (hg_deg ▸ hrgcd_deg)
    obtain ⟨u, hu⟩ := (isRightGcd_rgcd g f).rightDvd_left
    have hd_ne := (isRightGcd_rgcd g f).rightDvd_left.ne_zero_of_ne_zero hg_ne
    have hu_ne : u ≠ 0 := left_ne_zero_of_mul (hu ▸ hg_ne)
    have hdeg := natDegree_mul σ.toRingHom.injective hu_ne hd_ne
    rw [← hu, hd_deg] at hdeg
    obtain ⟨u₀, rfl⟩ := isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hu_ne, by omega⟩
    exact RightDvd.trans ⟨↑u₀⁻¹, by conv_rhs => rw [hu, ← mul_assoc, Units.inv_mul, one_mul]⟩
      (isRightGcd_rgcd g f).rightDvd_right
  have hc0 : c 0 ≠ 0 := fun h0 ↦ by
    let g' : SkewRing σ := ∑ i ∈ Finset.Ico 1 (s * k + 1), C (c i) * (X : SkewRing σ) ^ (i - 1)
    have hg_split : g = g' * (X : SkewRing σ) := by
      have hins : Finset.range (s * k + 1) = insert 0 (Finset.Ico 1 (s * k + 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      dsimp only [g]; rw [hins, Finset.sum_insert (by simp), h0, map_zero, zero_mul, zero_add,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1]
    obtain ⟨q, hq⟩ := RightDvd.trans ⟨g', hg_split⟩ hdvd_f
    have hfc := congrArg (fun p ↦ coeff p 0) hq
    rw [skewRing_coeff_mul_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      show (0 : ℕ) = n * 0 from (mul_zero n).symm, coeff_centralSkewPoly_mul] at hfc
    exact hF0 ((algebraMap F L).injective (hfc.trans (map_zero _).symm))
  let V := SkewRing σ ⧸ Ideal.span ({g} : Set (SkewRing σ))
  let ρ_V_ring : SkewRing σ →+* AddMonoid.End V := Module.toAddMonoidEnd (SkewRing σ) V
  have hf_zero : ρ_V_ring f = 0 := by
    ext u; obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    change (Submodule.Quotient.mk (f * w) : V) = 0; rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨q₀, hq₀⟩ := hdvd_f; rw [← centralSkewPoly_comm hσ F_poly w]; change w * f ∈ _
    rw [hq₀, ← mul_assoc]; exact Ideal.mem_span_singleton'.mpr ⟨w * q₀, rfl⟩
  let ρ_V : SkewQuotRing σ F_poly →+* AddMonoid.End V := quotLift f ρ_V_ring hf_zero
  have hρ_V_mk (r w : SkewRing σ) :
      ρ_V (quotMk f r) (Submodule.Quotient.mk w) = Submodule.Quotient.mk (r * w) := by
    rw [quotLift_quotMk]; rfl
  let _ : Module E V := Module.compHom V (ρ_V.comp E.val.toRingHom)
  let _ : Module F V := Module.compHom V (algebraMap F L)
  have _ : IsScalarTower F E V := ⟨fun r e v ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨p, hp⟩ := quotMk_surjective f e.1
    change ρ_V (algebraMap F E r * e).1 (Submodule.Quotient.mk w) =
      (algebraMap F L r) • ρ_V e.1 (Submodule.Quotient.mk w); rw [Subalgebra.coe_mul, map_mul]
    change ρ_V (algebraMap F E r).1 (ρ_V e.1 (Submodule.Quotient.mk w)) = _
    rw [show (algebraMap F E r).1 = quotMk f (C (algebraMap F L r)) from by rw [quotMk_C]; rfl,
      ← hp, hρ_V_mk, hρ_V_mk]
    change (Submodule.Quotient.mk (C (algebraMap F L r) * (p * w)) : V) =
      (Submodule.Quotient.mk ((algebraMap F L r) • (p * w)) : V); rw [smul_eq_C_mul]⟩
  have _ : IsScalarTower F L V := ⟨fun r a v ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hdim_V_F : Module.finrank F V = n * (s * k) := by
    have hmul := Module.finrank_mul_finrank F L V
    rw [finrank_quotient_span_singleton hg_ne, hg_deg] at hmul; exact hmul.symm
  have _ : FiniteDimensional F E :=
    (centerBasisLinearEquiv hσ hF_monic hF_irred).finiteDimensional
  have _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by rw [hdim_V_F]; positivity)
  have _ : FiniteDimensional E V := FiniteDimensional.right F E V
  have hdim_V_E : Module.finrank E V = n * k := Nat.eq_of_mul_eq_mul_left hs_pos <| by
    have hmul := Module.finrank_mul_finrank F E V
    rw [finrank_centerSubalgebra hσ hF_monic hF_irred, hdim_V_F] at hmul; rw [hmul]; ring
  let φ : Matrix (Fin n) (Fin n) E →ₐ[E] Module.End E V :=
    { toFun := fun M ↦
        { toFun := fun v ↦ ρ_V (M_RF.symm M) v, map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun e v ↦ by
            change (ρ_V (M_RF.symm M) * ρ_V e.1) v = (ρ_V e.1 * ρ_V (M_RF.symm M)) v
            rw [← map_mul, ← map_mul, (Subalgebra.mem_center_iff.mp e.2 _).symm] }
      map_one' := LinearMap.ext fun _ ↦ by simp [map_one]
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_mul]
      map_zero' := LinearMap.ext fun _ ↦ by simp [map_zero]
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add]; rfl
      commutes' := fun e ↦ LinearMap.ext fun v ↦ by
        change ρ_V (M_RF.symm (algebraMap E _ e)) v = ρ_V e.1 v; rw [AlgEquiv.commutes]; rfl }
  have hLHS : LinearMap.det ((φ (M_RF (gen f))).restrictScalars F) =
      (-1 : F) ^ (s * n * k) * F_poly.coeff 0 ^ k := by
    rw [det_leftMul_matrix_module hn_pos φ hdim_V_E (M_RF (gen f))]
    change (Algebra.norm F (M_RF (gen (centralSkewPoly σ F_poly))).det) ^ k = _
    rw [norm_det_M_RF_gen hσ hF_monic hF_irred M_RF, mul_pow, ← pow_mul]
  have hRHS : LinearMap.det ((φ (M_RF (gen f))).restrictScalars F) =
      (-1 : F) ^ (s * k * (n - 1)) *
        ((-1 : F) ^ (s * k * n) * (Algebra.norm F (c (s * k)))⁻¹ * Algebra.norm F (c 0)) := by
    refine det_leftMul_X_quot hσ (Nat.mul_pos hs_pos hk0) c hc_sk hg_deg hg_ne
      ((φ (M_RF (gen f))).restrictScalars F) fun p ↦ ?_
    change ρ_V (M_RF.symm (M_RF (gen f))) (Submodule.Quotient.mk p) = _
    rw [M_RF.symm_apply_apply, ← quotMk_X, hρ_V_mk]
  have heq := hLHS.symm.trans hRHS; rw [show s * k * n = s * n * k by ring] at heq
  have hnorm_sk_ne : Algebra.norm F (c (s * k)) ≠ 0 :=
    (Algebra.norm_ne_zero_iff (R := F) (S := L)).mpr hc_sk
  have h1 : F_poly.coeff 0 ^ k =
      (-1 : F) ^ (s * k * (n - 1)) * (Algebra.norm F (c (s * k)))⁻¹ * Algebra.norm F (c 0) :=
    mul_left_cancel₀ (pow_ne_zero (s * n * k) (neg_ne_zero.mpr one_ne_zero))
      (by linear_combination heq)
  have hv : ((-1 : F) ^ (s * k * (n - 1))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2]; exact (even_two_mul _).neg_one_pow
  refine ⟨hc_sk, hc0, ?_⟩
  rw [h1, show Algebra.norm F (c (s * k)) * ((-1 : F) ^ (s * k * (n - 1)) *
      ((-1 : F) ^ (s * k * (n - 1)) * (Algebra.norm F (c (s * k)))⁻¹ * Algebra.norm F (c 0))) =
      (Algebra.norm F (c (s * k)) * (Algebra.norm F (c (s * k)))⁻¹) *
        ((-1 : F) ^ (s * k * (n - 1))) ^ 2 * Algebra.norm F (c 0) by ring,
    mul_inv_cancel₀ hnorm_sk_ne, hv, one_mul, one_mul]

end CoreDeterminantIdentity

/-! ### 2. Shared MRD/Singleton-bound helpers and Theorem 5.4 (Sheekey codes) -/

section SharedHelpers

private lemma finrank_image_eq_of_card {K : Type*} [Field K] [Fintype K]
    {A B : Type*} [AddCommGroup A] [Module K A] [Finite A] (M : Submodule K A)
    (S : Set B) (e : B ≃ A) (hM : (M : Set A) = e '' S) {m : ℕ}
    (hcard : Nat.card S = Fintype.card K ^ m) : Module.finrank K M = m := by
  let _ := Fintype.ofFinite M
  refine Nat.pow_right_injective (Fintype.one_lt_card (α := K)) ?_; dsimp only
  rw [← Module.card_eq_pow_finrank, ← Nat.card_eq_fintype_card,
    show Nat.card M = (M : Set A).ncard from Nat.card_coe_set_eq (M : Set A),
    hM, Set.ncard_image_of_injective _ e.injective, ← Nat.card_coe_set_eq, hcard]

private lemma skewCode_minRankDist_and_isMRD {F L : Type*} [Field F] [Field L] [Algebra F L]
    [Finite L] [Fintype F] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    [Fintype (CenterSubalgebra σ F_poly)]
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (S : AddSubgroup (SkewQuotRing σ F_poly))
    (hcardS : Nat.card S = Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k))
    (hno_low : ∀ z ∈ S, z ≠ 0 → (M_RF z).rank ≤ Module.finrank F L - k → False) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    minRankDist (M_RF '' (S : Set (SkewQuotRing σ F_poly))) = Module.finrank F L - k + 1 ∧
      IsMRDCode (M_RF '' (S : Set (SkewQuotRing σ F_poly))) := by
  let _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let n := Module.finrank F L; let s := F_poly.natDegree
  have hn : 0 < n := Module.finrank_pos; have hs := pos_natDegree_of_monic_irred hF_monic hF_irred
  let code := M_RF '' (S : Set (SkewQuotRing σ F_poly))
  have hcardC : code.ncard = Fintype.card F ^ (n * s * k) := by
    rw [Set.ncard_image_of_injective _ M_RF.injective, ← Nat.card_coe_set_eq]; exact hcardS
  have hC2 : 2 ≤ code.ncard := by
    rw [hcardC]; exact (Fintype.one_lt_card (α := F)).trans_le (by
      simpa using Nat.pow_le_pow_right (Fintype.one_lt_card (α := F)).le
        (Nat.mul_pos (Nat.mul_pos hn hs) hk0))
  have hge : n - k + 1 ≤ minRankDist code := by
    by_contra! hlt
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, hrank⟩ :=
      exists_sub_rank_eq_minRankDist (Set.toFinite code) hC2
    exact hno_low (a - b) (S.sub_mem ha hb) (sub_ne_zero.mpr fun h ↦ hne (congrArg M_RF h))
      (by rw [map_sub, hrank]; omega)
  have hle : minRankDist code ≤ n - k + 1 := by
    have hbound := card_le_singletonBound hn hn code hC2
    rw [max_self, min_self, hcardC, card_centerSubalgebra hσ hF_monic hF_irred,
      ← pow_mul] at hbound
    have hexp := (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := F))).mp hbound
    have hk_le : k ≤ n - minRankDist code + 1 :=
      Nat.le_of_mul_le_mul_left (by linarith) (Nat.mul_pos hs hn)
    have hd_le_n := (minRankDist_le_min (Set.toFinite code) hC2).trans (min_le_right _ _)
    omega
  have hd : minRankDist code = n - k + 1 := le_antisymm hle hge
  refine ⟨hd, hC2, ?_⟩
  rw [hcardC, hd, card_centerSubalgebra hσ hF_monic hF_irred, ← pow_mul,
    show n - (n - k + 1) + 1 = k by omega]; congr 1; ring

private lemma sum_range_succ_eq_split {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (m : ℕ) (hm : 0 < m) (a₀ b : L) (v : ℕ → L) :
    (∑ i ∈ Finset.range (m + 1),
        C (if i = 0 then a₀ else if i < m then v i else b) * (X : SkewRing σ) ^ i) =
      C a₀ + (∑ i ∈ Finset.Ico 1 m, C (v i) * (X : SkewRing σ) ^ i) +
        C b * (X : SkewRing σ) ^ m := by
  rw [Finset.sum_range_succ, show Finset.range m = insert 0 (Finset.Ico 1 m) by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  simp only [↓reduceIte, pow_zero, mul_one, hm.ne', lt_self_iff_false]
  congr 2; exact Finset.sum_congr rfl fun i hi ↦ by
    have h := Finset.mem_Ico.mp hi; simp [show i ≠ 0 by omega, h.2]

end SharedHelpers

section CodeResults

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite L]
  {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
  {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
  (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
      (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))

section SheekeyMRD

/-- The matrix image `M_RF '' S_{n,s,k}(η, ρ, F)` as a `K`-submodule of `M_n(E_F)`, where
`K = Fix(ρ) ∩ F`. -/
@[expose] def sheekeyCodeSubmodule (k : ℕ) (η : L) (ρ : L ≃+* L) :
    let _ : Algebra (fixSubfield F ρ) (CenterSubalgebra σ F_poly) :=
      Algebra.compHom (CenterSubalgebra σ F_poly) (fixSubfield F ρ).subtype
    Submodule (fixSubfield F ρ) (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) :=
  let _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ : Algebra (fixSubfield F ρ) (CenterSubalgebra σ F_poly) :=
    Algebra.compHom (CenterSubalgebra σ F_poly) (fixSubfield F ρ).subtype
  { carrier := M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly))
    zero_mem' := ⟨0, (sheekeyCode σ F_poly k η ρ).zero_mem, map_zero M_RF⟩
    add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b,
      (sheekeyCode σ F_poly k η ρ).add_mem ha hb, map_add M_RF a b⟩
    smul_mem' := by
      rintro c _ ⟨a, ha, rfl⟩; refine ⟨c.1 • a, ?_, ?_⟩
      · obtain ⟨v, rfl⟩ := (mem_sheekeyCode_def σ F_poly k η ρ a).mp ha
        refine (mem_sheekeyCode_def σ F_poly k η ρ _).mpr ⟨fun i ↦ algebraMap F L c.1 * v i, ?_⟩
        change baseHom _ (algebraMap F L c.1) * quotMk _ _ = _
        rw [← quotMk_C, ← map_mul]; congr 1
        simp only [mul_add, ← mul_assoc, ← C_mul, Finset.mul_sum]
        have hc_fix := (mem_fixSubfield_iff ρ c.1).mp c.2
        rw [mul_comm (algebraMap F L c.1) η, mul_assoc η, ← hc_fix, ← ρ.map_mul, hc_fix]
      · let e : CenterSubalgebra σ F_poly := algebraMap (fixSubfield F ρ) _ c
        have hsm : c • M_RF a = e • M_RF a := Matrix.ext fun _ _ ↦ rfl
        rw [hsm, ← map_smul M_RF e a]; rfl }

/-- Underlying set of `sheekeyCodeSubmodule`. -/
theorem coe_sheekeyCodeSubmodule (k : ℕ) (η : L) (ρ : L ≃+* L) :
    let _ : Algebra (fixSubfield F ρ) (CenterSubalgebra σ F_poly) :=
      Algebra.compHom (CenterSubalgebra σ F_poly) (fixSubfield F ρ).subtype
    (sheekeyCodeSubmodule hσ hF_monic hF_irred M_RF k η ρ :
      Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))) =
      M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)) := rfl

/-- Membership characterization for `sheekeyCodeSubmodule`. -/
@[simp] theorem mem_sheekeyCodeSubmodule_iff (k : ℕ) (η : L) (ρ : L ≃+* L)
    (A : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) :
    let _ : Algebra (fixSubfield F ρ) (CenterSubalgebra σ F_poly) :=
      Algebra.compHom (CenterSubalgebra σ F_poly) (fixSubfield F ρ).subtype
    A ∈ sheekeyCodeSubmodule hσ hF_monic hF_irred M_RF k η ρ ↔
      ∃ z ∈ sheekeyCode σ F_poly k η ρ, M_RF z = A := Iff.rfl

/-- Dimension formula in Theorem 5.4 (`eq:johncodes`):
$\dim_{\mathbb{K}}(\mathcal{C}) = [L : \mathbb{K}] s k$. -/
theorem finrank_sheekeyCodeSubmodule {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    (η : L) (ρ : L ≃+* L) :
    let _ := fixSubfieldAlgebraL F ρ
    let _ : Algebra (fixSubfield F ρ) (CenterSubalgebra σ F_poly) :=
      Algebra.compHom (CenterSubalgebra σ F_poly) (fixSubfield F ρ).subtype
    Module.finrank (fixSubfield F ρ) (sheekeyCodeSubmodule hσ hF_monic hF_irred M_RF k η ρ) =
      Module.finrank (fixSubfield F ρ) L * (F_poly.natDegree * k) := by
  let _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  let _ := fixSubfieldAlgebraL F ρ
  let _ : Algebra (fixSubfield F ρ) (CenterSubalgebra σ F_poly) :=
    Algebra.compHom (CenterSubalgebra σ F_poly) (fixSubfield F ρ).subtype
  have _ : Finite F := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite L
  let K := fixSubfield F ρ; let _ := Fintype.ofFinite K
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  have hdeg_L : Module.finrank K L = Module.finrank K F * Module.finrank F L :=
    Nat.pow_right_injective (Fintype.one_lt_card (α := K)) <| by
      dsimp only; rw [← Module.card_eq_pow_finrank, pow_mul, ← Module.card_eq_pow_finrank,
        ← Module.card_eq_pow_finrank]
  refine finrank_image_eq_of_card (sheekeyCodeSubmodule hσ hF_monic hF_irred M_RF k η ρ)
    (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)) M_RF.toEquiv rfl ?_
  rw [show Nat.card (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly)) =
      Nat.card (sheekeyCode σ F_poly k η ρ) from rfl,
    card_sheekeyCode hσ hF_monic hF_irred hk0 hk η ρ,
    Module.card_eq_pow_finrank (K := K) (V := F), ← pow_mul, hdeg_L]; congr 1; ring

/-- Cardinality of the matrix image `M_RF '' S_{n,s,k}(η, ρ, F)`. -/
theorem ncard_sheekeyCode_image [Fintype F] {k : ℕ} (hk0 : 0 < k)
    (hk : k < Module.finrank F L) (η : L) (ρ : L ≃+* L) :
    (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly))).ncard =
      Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k) := by
  rw [Set.ncard_image_of_injective _ M_RF.injective, ← Nat.card_coe_set_eq]
  exact card_sheekeyCode hσ hF_monic hF_irred hk0 hk η ρ

private lemma sheekeyCode_minRankDist_and_isMRD [Fintype (CenterSubalgebra σ F_poly)]
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    (η : L) (ρ : L ≃+* L)
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    minRankDist (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly))) =
      Module.finrank F L - k + 1 ∧
      IsMRDCode (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly))) := by
  have _ := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  let _ := Fintype.ofFinite F
  refine skewCode_minRankDist_and_isMRD hσ hF_monic hF_irred M_RF hk0 hk
    (sheekeyCode σ F_poly k η ρ) (card_sheekeyCode hσ hF_monic hF_irred hk0 hk η ρ) ?_
  intro z hz hz0 hrank_le; obtain ⟨v, hv⟩ := (mem_sheekeyCode_def σ F_poly k η ρ z).mp hz
  let s := F_poly.natDegree
  have hsk_pos : 0 < s * k := Nat.mul_pos (pos_natDegree_of_monic_irred hF_monic hF_irred) hk0
  let c : ℕ → L := fun i ↦ if i = 0 then v 0 else if i < s * k then v i else η * ρ (v 0)
  rw [hv, ← sum_range_succ_eq_split σ (s * k) hsk_pos (v 0) (η * ρ (v 0)) v] at hz0 hrank_le
  obtain ⟨_, hv0_ne, hdet⟩ :=
    norm_coeff_eq_of_dvd_centralSkewPoly hσ hF_monic hF_irred hF0 M_RF hk0 hk c hz0 hrank_le
  rw [show c (s * k) = η * ρ (v 0) by simp [c, hsk_pos.ne']] at hdet
  let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
  have _ : Finite K := Subtype.finite
  let ρ_eq : L ≃ₐ[K] L := { __ := ρ, commutes' := fun x ↦ (mem_fixSubfield_iff ρ x.1).mp x.2 }
  have hnorm_trans : ∀ y : L, Algebra.norm K (Algebra.norm F y) = Algebra.norm K y := fun y ↦
    @Algebra.norm_norm K F _ _ _ _ L _ _ _ ⟨fun c a b ↦ smul_assoc c.1 a b⟩ _ y
  have hnorm_K := congrArg (Algebra.norm K) hdet
  rw [map_mul (Algebra.norm K), hnorm_trans, hnorm_trans, map_mul (Algebra.norm K),
    show ρ (v 0) = ρ_eq (v 0) from rfl, Algebra.norm_eq_of_algEquiv ρ_eq (v 0)] at hnorm_K
  exact hnorm (mul_right_cancel₀ ((Algebra.norm_ne_zero_iff (R := K) (S := L)).mpr hv0_ne)
    (by rw [one_mul, mul_right_comm]; simpa [c] using hnorm_K))

/-- **Theorem 5.4 (`eq:johncodes`, Sheekey 2020 Theorem 7)** — minimum rank distance:
`minRankDist (M_RF '' S_{n,s,k}(η, ρ, F)) = n - k + 1`. -/
theorem sheekeyCode_minRankDist (hF0 : F_poly.coeff 0 ≠ 0)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (η : L) (ρ : L ≃+* L)
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    minRankDist (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly))) =
      Module.finrank F L - k + 1 := by
  have _ := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  exact (sheekeyCode_minRankDist_and_isMRD hσ hF_monic hF_irred M_RF hF0 hk0 hk η ρ hnorm).1

/-- **Theorem 5.4 (`eq:johncodes`, Sheekey 2020 Theorem 7)** — MRD property:
`M_RF '' S_{n,s,k}(η, ρ, F)` is an MRD code in `M_n(E_F)`. -/
theorem sheekeyCode_isMRDCode [Fintype (CenterSubalgebra σ F_poly)]
    (hF0 : F_poly.coeff 0 ≠ 0) {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    (η : L) (ρ : L ≃+* L)
    (hnorm : let K := fixSubfield F ρ; let _ : Algebra K L := Algebra.compHom L K.subtype
      Algebra.norm K η * Algebra.norm K ((-1 : F) ^ (F_poly.natDegree * k *
        (Module.finrank F L - 1)) * F_poly.coeff 0 ^ k) ≠ 1) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    IsMRDCode (M_RF '' (sheekeyCode σ F_poly k η ρ : Set (SkewQuotRing σ F_poly))) :=
  (sheekeyCode_minRankDist_and_isMRD hσ hF_monic hF_irred M_RF hF0 hk0 hk η ρ hnorm).2

end SheekeyMRD

/-! ### 3. Theorem 5.5: LSS codes `D_{n,s,k}(γ, F)` -/

section LSSMRD

/-- The matrix image `M_RF '' D_{n,s,k}(γ, F)` as an `F`-submodule of `M_n(E_F)`. -/
@[expose] def lssCodeSubmodule (k : ℕ) (γ : L) :
    Submodule F (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) :=
  let _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  { carrier := M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))
    zero_mem' := ⟨0, (lssCode σ F_poly k γ).zero_mem, map_zero M_RF⟩
    add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b,
      (lssCode σ F_poly k γ).add_mem ha hb, map_add M_RF a b⟩
    smul_mem' := by
      rintro c _ ⟨a, ha, rfl⟩; refine ⟨c • a, ?_, ?_⟩
      · obtain ⟨a₀', a₀'', v, rfl⟩ := (mem_lssCode_def σ F_poly k γ a).mp ha
        refine (mem_lssCode_def σ F_poly k γ _).mpr
          ⟨c • a₀', c • a₀'', fun i ↦ algebraMap F L c * v i, ?_⟩
        change baseHom _ (algebraMap F L c) * quotMk _ _ = _; rw [← quotMk_C, ← map_mul]; congr 1
        simp only [Algebra.smul_def, IntermediateField.coe_mul,
          IntermediateField.coe_algebraMap_apply, mul_add, ← mul_assoc, ← C_mul, Finset.mul_sum]
        rw [mul_comm (algebraMap F L c) γ]
      · let e : CenterSubalgebra σ F_poly := algebraMap F _ c
        have hsm : c • M_RF a = e • M_RF a := Matrix.ext fun _ _ ↦ rfl
        rw [hsm, ← map_smul M_RF e a]; rfl }

/-- Underlying set of `lssCodeSubmodule`. -/
theorem coe_lssCodeSubmodule (k : ℕ) (γ : L) :
    (lssCodeSubmodule hσ hF_monic hF_irred M_RF k γ :
      Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))) =
      M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly)) := rfl

/-- Membership characterization for `lssCodeSubmodule`. -/
@[simp] theorem mem_lssCodeSubmodule_iff (k : ℕ) (γ : L)
    (A : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) :
    A ∈ lssCodeSubmodule hσ hF_monic hF_irred M_RF k γ ↔
      ∃ z ∈ lssCode σ F_poly k γ, M_RF z = A := Iff.rfl

/-- Dimension formula in Theorem 5.5 (`eq:finiteextensiontrombzhou`):
$\dim_{\mathbb{F}_q}(\mathcal{C}) = n s k$. -/
theorem finrank_lssCodeSubmodule (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) {γ : L} (hγ : γ ≠ 0) :
    Module.finrank F (lssCodeSubmodule hσ hF_monic hF_irred M_RF k γ) =
      Module.finrank F L * F_poly.natDegree * k := by
  let _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ : Finite F := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  let _ := Fintype.ofFinite F
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  exact finrank_image_eq_of_card (lssCodeSubmodule hσ hF_monic hF_irred M_RF k γ)
    (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly)) M_RF.toEquiv rfl
    (by rw [show Nat.card (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly)) =
          Nat.card (lssCode σ F_poly k γ) from rfl,
        card_lssCode hσ hF_monic hF_irred hn_even hk0 hk hγ])

/-- Cardinality of the matrix image `M_RF '' D_{n,s,k}(γ, F)`. -/
theorem ncard_lssCode_image [Fintype F] (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) {γ : L} (hγ : γ ≠ 0) :
    (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))).ncard =
      Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k) := by
  rw [Set.ncard_image_of_injective _ M_RF.injective, ← Nat.card_coe_set_eq]
  exact card_lssCode hσ hF_monic hF_irred hn_even hk0 hk hγ

private lemma lssCode_minRankDist_and_isMRD [Fintype (CenterSubalgebra σ F_poly)]
    (hF0 : F_poly.coeff 0 ≠ 0) (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (γ : L)
    (hnonsq : ¬ IsSquare ((-1 : F) ^ (k * F_poly.natDegree) * F_poly.coeff 0 ^ k *
      Algebra.norm F γ)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    minRankDist (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))) =
      Module.finrank F L - k + 1 ∧
      IsMRDCode (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))) := by
  have _ := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  let _ := Fintype.ofFinite F
  have hγ : γ ≠ 0 := fun h ↦ hnonsq (by rw [h, Algebra.norm_zero, mul_zero]; exact ⟨0, by simp⟩)
  refine skewCode_minRankDist_and_isMRD hσ hF_monic hF_irred M_RF hk0 hk
    (lssCode σ F_poly k γ) (card_lssCode hσ hF_monic hF_irred hn_even hk0 hk hγ) ?_
  intro z hz hz0 hrank_le; obtain ⟨a₀', a₀'', v, hv⟩ := (mem_lssCode_def σ F_poly k γ z).mp hz
  let s := F_poly.natDegree
  have hsk_pos : 0 < s * k := Nat.mul_pos (pos_natDegree_of_monic_irred hF_monic hF_irred) hk0
  let c : ℕ → L := fun i ↦ if i = 0 then (a₀' : L) else if i < s * k then v i else γ * (a₀'' : L)
  rw [hv, ← sum_range_succ_eq_split σ (s * k) hsk_pos (a₀' : L) (γ * (a₀'' : L)) v]
    at hz0 hrank_le
  obtain ⟨hcsk_ne, _, hdet⟩ :=
    norm_coeff_eq_of_dvd_centralSkewPoly hσ hF_monic hF_irred hF0 M_RF hk0 hk c hz0 hrank_le
  rw [show c (s * k) = γ * (a₀'' : L) by simp [c, hsk_pos.ne']] at hcsk_ne hdet
  have ha0''_ne : a₀'' ≠ 0 := fun h ↦ hcsk_ne (by simp [h])
  have _ : Finite (midSubfield σ) := Subtype.finite
  have ha0''_norm_ne : Algebra.norm F a₀'' ≠ 0 :=
    (Algebra.norm_ne_zero_iff (R := F) (S := midSubfield σ)).mpr ha0''_ne
  change Algebra.norm F (γ * (a₀'' : L)) * _ = Algebra.norm F (a₀' : L) at hdet
  rw [map_mul (Algebra.norm F), norm_mem_midSubfield_eq_sq hσ hn_even a₀',
    norm_mem_midSubfield_eq_sq hσ hn_even a₀''] at hdet
  have hodd : Odd (Module.finrank F L - 1) := by
    rcases hn_even with ⟨t, ht⟩; have := Module.finrank_pos (R := F) (M := L)
    exact ⟨t - 1, by omega⟩
  rw [show (-1 : F) ^ (s * k * (Module.finrank F L - 1)) = (-1 : F) ^ (k * s) by
    rw [mul_comm s k, mul_comm (k * s), pow_mul, hodd.neg_one_pow]] at hdet
  refine hnonsq ⟨Algebra.norm F a₀' / Algebra.norm F a₀'', ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 ha0''_norm_ne)]; linear_combination hdet

/-- **Theorem 5.5 (`eq:finiteextensiontrombzhou`, LSS 2025 Theorem 6.1)** — minimum rank distance:
`minRankDist (M_RF '' D_{n,s,k}(γ, F)) = n - k + 1`. -/
theorem lssCode_minRankDist (hF0 : F_poly.coeff 0 ≠ 0)
    (hn_even : Even (Module.finrank F L)) {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    (γ : L) (hnonsq : ¬ IsSquare ((-1 : F) ^ (k * F_poly.natDegree) * F_poly.coeff 0 ^ k *
      Algebra.norm F γ)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    minRankDist (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))) =
      Module.finrank F L - k + 1 := by
  have _ := Finite.of_injective (algebraMap F L) (algebraMap F L).injective
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  exact (lssCode_minRankDist_and_isMRD hσ hF_monic hF_irred M_RF hF0 hn_even hk0 hk γ hnonsq).1

/-- **Theorem 5.5 (`eq:finiteextensiontrombzhou`, LSS 2025 Theorem 6.1)** — MRD property:
`M_RF '' D_{n,s,k}(γ, F)` is an MRD code in `M_n(E_F)`. -/
theorem lssCode_isMRDCode [Fintype (CenterSubalgebra σ F_poly)]
    (hF0 : F_poly.coeff 0 ≠ 0) (hn_even : Even (Module.finrank F L))
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (γ : L)
    (hnonsq : ¬ IsSquare ((-1 : F) ^ (k * F_poly.natDegree) * F_poly.coeff 0 ^ k *
      Algebra.norm F γ)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    IsMRDCode (M_RF '' (lssCode σ F_poly k γ : Set (SkewQuotRing σ F_poly))) :=
  (lssCode_minRankDist_and_isMRD hσ hF_monic hF_irred M_RF hF0 hn_even hk0 hk γ hnonsq).2

end LSSMRD

end CodeResults

/-- If a finite field contains a non-square element, then its cardinality is odd. -/
theorem odd_card_of_not_isSquare_finiteField {F : Type*} [Field F] [Fintype F] {x : F}
    (hx : ¬ IsSquare x) : Odd (Fintype.card F) := by
  obtain ⟨p, _, m, hp_prime, hcard⟩ := FiniteField.card' (K := F)
  have hp_ne2 : p ≠ 2 := fun hp2 ↦
    hx (FiniteField.isSquare_of_char_two ((ringChar.eq F p).symm ▸ hp2) x)
  rw [hcard]; exact (hp_prime.odd_of_ne_two hp_ne2).pow

end Papers.arxiv_2511_05084
