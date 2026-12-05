module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2508_02412.TobiSampleRegularity

import Mathlib.Algebra.Polynomial.Inductions

/-!
# Polynomial Numerator and Regular-Simplex Perturbation Curve for Sample TOBI

This module constructs the multivariate polynomial numerator matrix `tobiNumPoly` of the whitened
sample TOBI matrix and the explicit linear perturbation curve `curveVec` around a degenerate
centered regular $p$-simplex ($p \ge 2$, $n \ge p + 2$), proving the first-order matrix
expansion `tobiCurveMat_coeffs` needed for generic spectral simplicity.

## Source correspondence

Supports the almost-sure simple-eigenvalue step in `\label{lem:tobi_ae}` (Section 5 and
Appendix A, `main.tex` lines 356–363 and 1530–1534 of `arXiv:2508.02412v1`).

## Formalization Notes

See `TobiSampleRegularity` and `README.md#formalization-notes` (Erratum #2:
`\label{lem:tobi_ae}` requires $n \ge p + 2$ when $p \ge 2$).
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators MatrixOrder Polynomial

/-! ### 1. Polynomial Numerator Matrix and Characteristic-Polynomial Scaling -/

section PolynomialNumerator

private lemma det_add_vecMulVec_adjugate {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (a b : m → R) :
    (A + Matrix.vecMulVec a b).det = A.det + ∑ i, ∑ j, A.adjugate j i * a i * b j := by
  let a' : m → m → R := fun i j ↦ A i j
  let u : m → m → R := fun i ↦ a i • b
  have hAu : Matrix.detRowAlternating (A + Matrix.vecMulVec a b) =
      Matrix.detRowAlternating (a' + u) := rfl
  rw [Matrix.det, hAu, AlternatingMap.map_add_univ]
  have hvanish : ∀ s : Finset m, 2 ≤ sᶜ.card →
      Matrix.detRowAlternating (s.piecewise a' u) = 0 := by
    intro s hs
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hs)
    have hsmul : s.piecewise a' u =
        fun k : m ↦ (if k ∈ s then (1 : R) else a k) • (if k ∈ s then a' k else b) := by
      ext k l
      by_cases hk : k ∈ s <;> simp [hk, a', u]
    rw [hsmul, AlternatingMap.map_smul_univ]
    have hzero : Matrix.detRowAlternating (fun k : m ↦ if k ∈ s then a' k else b) = 0 := by
      refine Matrix.detRowAlternating.map_eq_zero_of_eq _ ?_ hij
      have his : i ∉ s := Finset.mem_compl.mp hi
      have hjs : j ∉ s := Finset.mem_compl.mp hj
      simp [his, hjs]
    rw [hzero, smul_zero]
  have hsub : ∑ s : Finset m, Matrix.detRowAlternating (s.piecewise a' u) =
      Matrix.detRowAlternating (Finset.univ.piecewise a' u) +
        ∑ i : m, Matrix.detRowAlternating (({i}ᶜ : Finset m).piecewise a' u) := by
    have hsplit : ∑ s : Finset m, Matrix.detRowAlternating (s.piecewise a' u) =
        ∑ s : Finset m with sᶜ.card ≤ 1,
          Matrix.detRowAlternating (s.piecewise a' u) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro s _ hs
      rw [Finset.mem_filter] at hs
      push Not at hs
      exact hvanish s (hs (Finset.mem_univ s))
    rw [hsplit]
    have hle1 : Finset.filter (fun s : Finset m ↦ sᶜ.card ≤ 1) Finset.univ =
        insert Finset.univ (Finset.univ.image fun i : m ↦ ({i}ᶜ : Finset m)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · intro hs
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
        · left
          rwa [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at h0
        · right
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact ⟨i, compl_inj_iff.mp (by simp [hi])⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    rw [hle1, Finset.sum_insert, Finset.sum_image]
    · intro i _ j _ hij
      exact Finset.singleton_injective (compl_inj_iff.mp (by simpa using hij))
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨i, hi⟩
      have h1 := congr_arg compl hi
      simp at h1
  rw [hsub]
  congr 1
  · simp [Matrix.det, a']
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdet_upd : Matrix.detRowAlternating (({i}ᶜ : Finset m).piecewise a' u) =
        (A.updateRow i (a i • b)).det := by
      rw [Matrix.det]
      congr 1
      ext k l
      by_cases hk : k = i
      · subst hk; simp [u]
      · simp [hk, a']
    rw [hdet_upd, Matrix.det_eq_sum_mul_adjugate_row _ i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadj : (A.updateRow i (a i • b)).adjugate j i = A.adjugate j i := by
      rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]
    rw [hadj, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
    ring

/-- Rank-one determinant identity over any commutative ring:
$\det(A + t(a \otimes b)) = \det A + t \sum_{i, j} (\mathrm{adj}\, A)_{ji} a_i b_j$. -/
theorem det_add_smul_vecMulVec_adjugate {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (a b : m → R) (t : R) :
    (A + t • Matrix.vecMulVec a b).det =
      A.det + t * ∑ i, ∑ j, A.adjugate j i * a i * b j := by
  rw [← Matrix.smul_vecMulVec, det_add_vecMulVec_adjugate]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem adjugate_smul_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} (hp : 1 ≤ p) {c : R} (hc : c ≠ 0) {M : Matrix (Fin p) (Fin p) R} (hM : M.det ≠ 0) :
    (c • M).adjugate = c ^ (p - 1) • M.adjugate := by
  have h1 : (c • M) * (c • M).adjugate = (c ^ p * M.det) • (1 : Matrix (Fin p) (Fin p) R) := by
    rw [Matrix.mul_adjugate, Matrix.det_smul, Fintype.card_fin]
  have h2 : (c • M) * (c ^ (p - 1) • M.adjugate) =
      (c ^ p * M.det) • (1 : Matrix (Fin p) (Fin p) R) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, smul_smul]
    congr 1
    have hpow : c * c ^ (p - 1) = c ^ p := by
      nth_rw 1 [← pow_one c]; rw [← pow_add, Nat.add_sub_cancel' hp]
    rw [hpow]
  have h3 := congrArg (M.adjugate * ·) (h1.trans h2.symm)
  simp only [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul] at h3
  have hcmd : M.det * c ≠ 0 := mul_ne_zero hM hc
  ext i j
  have hij := congrArg (fun X ↦ X i j) h3
  simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
  have hij' :
      (M.det * c) * (c • M).adjugate i j = (M.det * c) * (c ^ (p - 1) * M.adjugate i j) := by
    linear_combination hij
  exact mul_left_cancel₀ hcmd hij'

private lemma adjugate_eval_posDef {p : ℕ} (hp : 1 ≤ p) {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • C).adjugate = (c ^ (p - 1) * C.det) • C⁻¹ := by
  rw [adjugate_smul_of_det_ne_zero hp hc hC.det_pos.ne']
  have hinv : C.adjugate = C.det • C⁻¹ := by
    rw [Matrix.inv_def, smul_smul,
      Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'), one_smul]
  rw [hinv, smul_smul]

/-- Multivariate polynomial numerator matrix of the whitened sample TOBI matrix prior to determinant
scaling. -/
noncomputable def tobiNumPoly (p n : ℕ) :
    Matrix (Fin p) (Fin p) (MvPolynomial (Fin n × Fin p) ℝ) :=
  let xc := xcPoly p n
  let adjCov := (covNumPoly p n).adjugate
  let K := ∑ i : Fin n, ∑ j : Fin n,
    ((dotProduct (xc i) (adjCov *ᵥ xc j)) ^ 2) • Matrix.vecMulVec (xc i) (xc j)
  K * adjCov

theorem tobiNumPoly_def (p n : ℕ) :
    tobiNumPoly p n =
      (∑ i : Fin n, ∑ j : Fin n,
        ((dotProduct (xcPoly p n i) ((covNumPoly p n).adjugate *ᵥ xcPoly p n j)) ^ 2) •
          Matrix.vecMulVec (xcPoly p n i) (xcPoly p n j)) * (covNumPoly p n).adjugate := by
  rfl

theorem eval_tobiNumPoly {p n : ℕ} (hp : 1 ≤ p) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (hC : (sampleCovMatrix x).PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ((tobiNumPoly p n).map
        (MvPolynomial.eval (Function.uncurry fun j s ↦ (x j).ofLp s))).charpoly =
        (c • sampleTobiMatrix (whitenSample x)).charpoly := by
  set φ := MvPolynomial.eval (Function.uncurry fun j s ↦ (x j).ofLp s)
  set C := sampleCovMatrix x
  set W := posDefInvSqrt C
  have hW_symm : Wᵀ = W := hC.isSymm_posDefInvSqrt.eq
  have hWW : W * W = C⁻¹ := hC.posDefInvSqrt_mul_self
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn3_ne : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hn_pos.ne'
  set α : ℝ := ((n : ℝ) ^ 3) ^ (p - 1) * C.det
  have hα_pos : 0 < α := mul_pos (pow_pos (pow_pos hn_pos 3) (p - 1)) hC.det_pos
  have hcov_ev : (covNumPoly p n).map φ = (n : ℝ) ^ 3 • C := eval_covNumPoly hn x
  have hadj_ev : (covNumPoly p n).adjugate.map φ = α • C⁻¹ := by
    have hmap := RingHom.map_adjugate φ (covNumPoly p n)
    change (covNumPoly p n).adjugate.map φ = ((covNumPoly p n).map φ).adjugate at hmap
    rw [hmap, hcov_ev, adjugate_eval_posDef hp hC hn3_ne]
  have hxc_ev (i : Fin n) : (fun r ↦ φ (xcPoly p n i r)) =
      (n : ℝ) • (x i - sampleMeanVec x).ofLp := by
    ext r; exact eval_xcPoly hn x i r
  set d : Fin n → Fin p → ℝ := fun i ↦ (x i - sampleMeanVec x).ofLp
  set K0 : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ ^ 2 • ∑ i : Fin n, ∑ j : Fin n,
    ((d i ⬝ᵥ (C⁻¹ *ᵥ d j)) ^ 2) • Matrix.vecMulVec (d i) (d j)
  have hT_eq : sampleTobiMatrix (whitenSample x) = W * K0 * W := by
    ext r s
    rw [sampleTobiMatrix_def, Matrix.mul_assoc]
    have hz_eq (i : Fin n) : (whitenSample x i).ofLp = W *ᵥ d i := by
      rw [whitenSample_def]
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) W (x i - sampleMeanVec x)
    have hz_dot (i j : Fin n) : (whitenSample x i).ofLp ⬝ᵥ (whitenSample x j).ofLp =
        d i ⬝ᵥ (C⁻¹ *ᵥ d j) := by
      rw [hz_eq i, hz_eq j, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hW_symm, Matrix.mulVec_mulVec, hWW, dotProduct_comm]
    have hvec_W (u v : Fin p → ℝ) :
        (W * (Matrix.vecMulVec u v * W)) r s = (W *ᵥ u) r * (W *ᵥ v) s := by
      change (∑ a : Fin p, W r a * ∑ b : Fin p, (u a * v b) * W b s) =
        (∑ a : Fin p, W r a * u a) * (∑ b : Fin p, W s b * v b)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hWsb : W b s = W s b := (congrArg (fun X ↦ X b s) hW_symm).symm
      rw [hWsb]; ring
    have hRHS : (W * (K0 * W)) r s =
        ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          ((d i ⬝ᵥ (C⁻¹ *ᵥ d j)) ^ 2) * ((W *ᵥ d i) r * (W *ᵥ d j) s) := by
      dsimp only [K0]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hvec_W]
    have hLHS :
        ((((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec
            (fun kl : Fin p × Fin p ↦ (whitenSample x i).ofLp kl.1 * (whitenSample x i).ofLp kl.2)
            (whitenSample x i).ofLp)ᵀ *
          ((n : ℝ)⁻¹ • ∑ j : Fin n, Matrix.vecMulVec
            (fun kl : Fin p × Fin p ↦ (whitenSample x j).ofLp kl.1 * (whitenSample x j).ofLp kl.2)
            (whitenSample x j).ofLp)) r s) =
        ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          ((whitenSample x i).ofLp ⬝ᵥ (whitenSample x j).ofLp) ^ 2 *
            ((whitenSample x i).ofLp r * (whitenSample x j).ofLp s) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Fintype.sum_prod_type]
      have hexp (i j : Fin n) :
          ((whitenSample x i).ofLp ⬝ᵥ (whitenSample x j).ofLp) ^ 2 *
            ((whitenSample x i).ofLp r * (whitenSample x j).ofLp s) =
          ∑ a : Fin p, ∑ b : Fin p,
            ((whitenSample x i).ofLp a * (whitenSample x i).ofLp b * (whitenSample x i).ofLp r) *
              ((whitenSample x j).ofLp a * (whitenSample x j).ofLp b *
                (whitenSample x j).ofLp s) := by
        simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hL :
          ∑ a : Fin p, ∑ b : Fin p,
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (whitenSample x i).ofLp a * (whitenSample x i).ofLp b *
              (whitenSample x i).ofLp r) *
            ((n : ℝ)⁻¹ * ∑ j : Fin n, (whitenSample x j).ofLp a * (whitenSample x j).ofLp b *
              (whitenSample x j).ofLp s) =
          ∑ a : Fin p, ∑ b : Fin p, ∑ i : Fin n, ∑ j : Fin n,
            ((n : ℝ)⁻¹) ^ 2 *
              (((whitenSample x i).ofLp a * (whitenSample x i).ofLp b *
                  (whitenSample x i).ofLp r) *
                ((whitenSample x j).ofLp a * (whitenSample x j).ofLp b *
                  (whitenSample x j).ofLp s)) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mul_mul_mul_comm, ← sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      rw [hL]
      conv_lhs => enter [2, a]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, i, 2, a]; rw [Finset.sum_comm]
      conv_lhs => enter [2, i]; rw [Finset.sum_comm]
      simp_rw [hexp, Finset.mul_sum]
    rw [hLHS, hRHS]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hz_dot i j, hz_eq i, hz_eq j]
  have hK_ev : ((tobiNumPoly p n).map φ) = ((n : ℝ) ^ 8 * α ^ 3) • (K0 * C⁻¹) := by
    have hmul_map : (tobiNumPoly p n).map φ =
        (∑ i : Fin n, ∑ j : Fin n,
          ((dotProduct (fun r ↦ φ (xcPoly p n i r))
            (((covNumPoly p n).adjugate.map φ) *ᵥ (fun r ↦ φ (xcPoly p n j r)))) ^ 2) •
          Matrix.vecMulVec (fun r ↦ φ (xcPoly p n i r)) (fun r ↦ φ (xcPoly p n j r))) *
        ((covNumPoly p n).adjugate.map φ) := by
      rw [tobiNumPoly_def, ← φ.mapMatrix_apply, map_mul, φ.mapMatrix_apply, φ.mapMatrix_apply]
      congr 1; ext a b
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2; simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, ← Matrix.map_apply]
    rw [hmul_map, hadj_ev]; simp_rw [hxc_ev]
    have hterm (i j : Fin n) :
        ((dotProduct ((n : ℝ) • d i) ((α • C⁻¹) *ᵥ ((n : ℝ) • d j))) ^ 2) •
          Matrix.vecMulVec ((n : ℝ) • d i) ((n : ℝ) • d j) =
        ((n : ℝ) ^ 6 * α ^ 2 * (d i ⬝ᵥ (C⁻¹ *ᵥ d j)) ^ 2) • Matrix.vecMulVec (d i) (d j) := by
      have hdot : dotProduct ((n : ℝ) • d i) ((α • C⁻¹) *ᵥ ((n : ℝ) • d j)) =
          (n : ℝ) ^ 2 * α * (d i ⬝ᵥ (C⁻¹ *ᵥ d j)) := by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]; ring
      rw [hdot, mul_pow]
      ext a b; simp [Matrix.vecMulVec_apply]; ring
    simp_rw [show ∀ i : Fin n, (x i - sampleMeanVec x).ofLp = d i from fun _ ↦ rfl, hterm]
    have hsum_K : (∑ i : Fin n, ∑ j : Fin n,
          ((n : ℝ) ^ 6 * α ^ 2 * (d i ⬝ᵥ (C⁻¹ *ᵥ d j)) ^ 2) • Matrix.vecMulVec (d i) (d j)) =
        ((n : ℝ) ^ 8 * α ^ 2) • K0 := by
      dsimp only [K0]
      simp_rw [mul_smul, ← Finset.smul_sum, smul_smul]
      congr 1; field_simp [hn_pos.ne']
    rw [hsum_K, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hchar : ((tobiNumPoly p n).map φ).charpoly =
      (((n : ℝ) ^ 8 * α ^ 3) • sampleTobiMatrix (whitenSample x)).charpoly := by
    have h1 : (tobiNumPoly p n).map φ = ((((n : ℝ) ^ 8 * α ^ 3) • K0) * W) * W := by
      rw [hK_ev, ← hWW, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.smul_mul]
    have h2 : W * ((((n : ℝ) ^ 8 * α ^ 3) • K0) * W) =
        ((n : ℝ) ^ 8 * α ^ 3) • sampleTobiMatrix (whitenSample x) := by
      rw [hT_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [h1, Matrix.charpoly_mul_comm, h2]
  exact ⟨(n : ℝ) ^ 8 * α ^ 3, by positivity, hchar⟩

theorem separable_of_charpoly_smul {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : c ≠ 0)
    {M : Matrix (Fin p) (Fin p) ℝ} (hsep : (c • M).charpoly.Separable) :
    M.charpoly.Separable := by
  let g := (c • M).charpoly
  let f := M.charpoly
  have hcomp : g.comp (Polynomial.C c * Polynomial.X) = Polynomial.C (c ^ p) * f := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, g, f]
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin p) (c * t) - c • M = c • (Matrix.scalar (Fin p) t - M) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.scalar_apply]; ring
      · simp [Matrix.scalar_apply, hij]
    rw [hsc, Matrix.det_smul, Fintype.card_fin]
  have hder : (Polynomial.derivative g).comp (Polynomial.C c * Polynomial.X) * Polynomial.C c =
      Polynomial.C (c ^ p) * Polynomial.derivative f := by
    have h1 := congrArg Polynomial.derivative hcomp
    simp only [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C] at h1
    linear_combination h1
  rw [Polynomial.separable_def] at hsep ⊢
  obtain ⟨a, b, hab⟩ := hsep
  have hsub := congrArg (fun q : ℝ[X] ↦ q.comp (Polynomial.C c * Polynomial.X)) hab
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.one_comp, hcomp]
    at hsub
  have hc_pow : Polynomial.C (c ^ p) = Polynomial.C c * Polynomial.C (c ^ (p - 1)) := by
    rw [← map_mul]; congr 1
    cases p with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have hb_eq : (b.comp (Polynomial.C c * Polynomial.X)) *
        ((Polynomial.derivative g).comp (Polynomial.C c * Polynomial.X)) =
      (b.comp (Polynomial.C c * Polynomial.X) * Polynomial.C (c ^ (p - 1))) *
        Polynomial.derivative f := by
    have hcinv : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    calc (b.comp (Polynomial.C c * Polynomial.X)) *
          ((Polynomial.derivative g).comp (Polynomial.C c * Polynomial.X))
        = (b.comp (Polynomial.C c * Polynomial.X)) *
            (((Polynomial.derivative g).comp (Polynomial.C c * Polynomial.X) * Polynomial.C c) *
              Polynomial.C c⁻¹) := by
            rw [mul_assoc _ (Polynomial.C c), hcinv, mul_one]
      _ = (b.comp (Polynomial.C c * Polynomial.X)) *
            ((Polynomial.C c * Polynomial.C (c ^ (p - 1)) * Polynomial.derivative f) *
              Polynomial.C c⁻¹) := by
            rw [hder, hc_pow]
      _ = (b.comp (Polynomial.C c * Polynomial.X) * Polynomial.C (c ^ (p - 1))) *
            (Polynomial.derivative f * (Polynomial.C c * Polynomial.C c⁻¹)) := by ring
      _ = (b.comp (Polynomial.C c * Polynomial.X) * Polynomial.C (c ^ (p - 1))) *
            Polynomial.derivative f := by rw [hcinv, mul_one]
  rw [hb_eq] at hsub
  refine ⟨a.comp (Polynomial.C c * Polynomial.X) * Polynomial.C (c ^ p),
    b.comp (Polynomial.C c * Polynomial.X) * Polynomial.C (c ^ (p - 1)), ?_⟩
  linear_combination hsub

theorem separable_charpoly_smul_iff {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : c ≠ 0)
    (M : Matrix (Fin p) (Fin p) ℝ) :
    (c • M).charpoly.Separable ↔ M.charpoly.Separable :=
  ⟨separable_of_charpoly_smul hp hc, fun hM ↦
    separable_of_charpoly_smul hp (inv_ne_zero hc) (M := c • M) (by
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hM)⟩

end PolynomialNumerator

/-! ### 2. Explicit Polynomial Curve and Separability for $p \ge 2, n \ge p + 2$ -/

section CurveConstruction

private lemma coeff_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma coeff_zero_mul_local (f g : ℝ[X]) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]

private lemma coeff_one_mul_local (f g : ℝ[X]) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, Nat.zero_add]

private lemma coeff_one_sq_local (f : ℝ[X]) : (f ^ 2).coeff 1 = 2 * f.coeff 0 * f.coeff 1 := by
  rw [sq, coeff_one_mul_local]; ring

private lemma coeff_zero_sq_local (f : ℝ[X]) : (f ^ 2).coeff 0 = f.coeff 0 ^ 2 := by
  rw [sq, coeff_zero_mul_local, sq]

private lemma coeff_one_one_eq_zero : (1 : ℝ[X]).coeff 1 = 0 := by
  rw [Polynomial.coeff_one]; simp

private lemma coeff_X_sq_mul_zero (f : ℝ[X]) : (Polynomial.X ^ 2 * f).coeff 0 = 0 := by
  rw [Polynomial.coeff_X_pow_mul']; simp

private lemma coeff_X_sq_mul_one (f : ℝ[X]) : (Polynomial.X ^ 2 * f).coeff 1 = 0 := by
  rw [Polynomial.coeff_X_pow_mul']; simp

private lemma sum_fin_eq_sum_lt_add_two {n p : ℕ} {M : Type*} [AddCommMonoid M]
    (hpn : p + 2 ≤ n) (f : Fin n → M) (hf : ∀ i : Fin n, p + 2 ≤ (i : ℕ) → f i = 0) :
    ∑ i : Fin n, f i =
      (∑ k : Fin p, f ⟨k.1, by omega⟩) + f ⟨p, by omega⟩ + f ⟨p + 1, by omega⟩ := by
  let g : ℕ → M := fun m ↦ if h : m < n then f ⟨m, h⟩ else 0
  have h1 : ∑ i : Fin n, f i = ∑ m ∈ Finset.range n, g m := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, i.isLt]
  have hn_split : n = (p + 2) + (n - (p + 2)) := by omega
  have htail : ∑ m ∈ Finset.range (n - (p + 2)), g (p + 2 + m) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm' : m < n - (p + 2) := Finset.mem_range.mp hm
    simp only [g, show p + 2 + m < n by omega, ↓reduceDIte]
    exact hf ⟨p + 2 + m, by omega⟩ (by simp)
  have hp_sum : ∑ m ∈ Finset.range p, g m = ∑ k : Fin p, f ⟨k.1, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range g p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, show (k : ℕ) < n by omega]
  rw [h1]
  conv_lhs => rw [hn_split, Finset.sum_range_add]
  rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, hp_sum]
  simp [g, show p < n by omega, show p + 1 < n by omega]

/-- Distinct positive perturbation coordinates $a_r := r + 1$ for $r \in \{0, \dots, p - 1\}$. -/
noncomputable def aCurve {p : ℕ} (r : Fin p) : ℝ := (r : ℝ) + 1

@[simp] theorem aCurve_apply {p : ℕ} (r : Fin p) : aCurve r = (r : ℝ) + 1 := by rfl

/-- Coordinate sum $s_p := \sum_{r=0}^{p-1} a_r$ of the perturbation direction `aCurve`. -/
noncomputable def sCurve (p : ℕ) : ℝ := ∑ r : Fin p, aCurve r

theorem sCurve_def (p : ℕ) : sCurve p = ∑ r : Fin p, aCurve r := by rfl

/-- Zero-order determinant constant $d_0 := p + 1$ of the regular-simplex Gram matrix. -/
noncomputable def d0Curve (p : ℕ) : ℝ := (p : ℝ) + 1

theorem d0Curve_def (p : ℕ) : d0Curve p = (p : ℝ) + 1 := by rfl

/-- All-ones vector $(1, \dots, 1)^\top \in \mathbb{R}^p$ appearing in the rank-one perturbation. -/
noncomputable def uCurve (p : ℕ) : Fin p → ℝ := fun _ ↦ 1

@[simp] theorem uCurve_apply (p : ℕ) (r : Fin p) : uCurve p r = 1 := by rfl

/-- Distinct diagonal entries $s_p - (p + 1) a_r$ of the first-order TOBI perturbation matrix. -/
noncomputable def dEigCurve (p : ℕ) (r : Fin p) : ℝ := sCurve p - d0Curve p * aCurve r

@[simp] theorem dEigCurve_apply {p : ℕ} (r : Fin p) :
    dEigCurve p r = sCurve p - d0Curve p * aCurve r := by rfl

theorem aCurve_pos {p : ℕ} (r : Fin p) : 0 < aCurve r := by dsimp only [aCurve]; positivity
theorem d0Curve_pos (p : ℕ) : 0 < d0Curve p := by dsimp only [d0Curve]; positivity
theorem sCurve_pos {p : ℕ} (hp : 1 ≤ p) : 0 < sCurve p := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  exact Finset.sum_pos (fun r _ ↦ aCurve_pos r) Finset.univ_nonempty

private def w0Vec (p n : ℕ) (i : Fin n) (r : Fin p) : ℝ :=
  if (i : ℕ) < p then (if (i : ℕ) = (r : ℕ) then 1 else 0)
  else if (i : ℕ) = p then -1
  else 0

private noncomputable def w1Vec (p n : ℕ) (i : Fin n) (r : Fin p) : ℝ :=
  if (i : ℕ) = p then -(aCurve r)
  else if (i : ℕ) = p + 1 then aCurve r
  else 0

/-- One-parameter affine polynomial sample curve $w_0 + X w_1 \in \mathbb{R}[X]^{n \times p}$
perturbing a centered regular $p$-simplex along `aCurve`. -/
noncomputable def curveVec (p n : ℕ) (i : Fin n) (r : Fin p) : ℝ[X] :=
  Polynomial.C (w0Vec p n i r) + Polynomial.X * Polynomial.C (w1Vec p n i r)

private lemma coeff_curveVec {p n : ℕ} (i : Fin n) (r : Fin p) :
    (curveVec p n i r).coeff 0 = w0Vec p n i r ∧
      (curveVec p n i r).coeff 1 = w1Vec p n i r := by
  simp [curveVec]

private lemma curveVec_succ {p n : ℕ} (hpn : p + 2 ≤ n) (r : Fin p) :
    curveVec p n ⟨p + 1, by omega⟩ r = Polynomial.X * Polynomial.C (aCurve r) := by
  simp [curveVec, w0Vec, w1Vec]

private lemma curveVec_eq_zero_of_ge {p n : ℕ} {i : Fin n} (hi : p + 2 ≤ (i : ℕ)) (r : Fin p) :
    curveVec p n i r = 0 := by
  simp [curveVec, w0Vec, w1Vec, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega,
    show (i : ℕ) ≠ p + 1 by omega]

private lemma sum_w0Vec_eq_zero {p n : ℕ} (hpn : p + 2 ≤ n) (r : Fin p) :
    ∑ i : Fin n, w0Vec p n i r = 0 := by
  rw [sum_fin_eq_sum_lt_add_two hpn _ (fun i hi ↦ by
    simp [w0Vec, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega])]
  have hlt : ∑ k : Fin p, w0Vec p n ⟨k.1, by omega⟩ r = 1 := by
    rw [Finset.sum_eq_single r]
    · simp [w0Vec, r.isLt]
    · intro k _ hk; simp [w0Vec, k.isLt, Fin.ext_iff.ne.mp hk]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hp_val : w0Vec p n ⟨p, by omega⟩ r = -1 := by simp [w0Vec]
  have hp1_val : w0Vec p n ⟨p + 1, by omega⟩ r = 0 := by simp [w0Vec]
  rw [hlt, hp_val, hp1_val]; ring

theorem sum_curveVec_eq_zero {p n : ℕ} (hpn : p + 2 ≤ n) (r : Fin p) :
    ∑ i : Fin n, curveVec p n i r = 0 := by
  rw [sum_fin_eq_sum_lt_add_two hpn _ (fun i hi ↦ curveVec_eq_zero_of_ge hi r)]
  have hlt : ∑ k : Fin p, curveVec p n ⟨k.1, by omega⟩ r = 1 := by
    rw [Finset.sum_eq_single r]
    · simp [curveVec, w0Vec, w1Vec, r.isLt, show (r : ℕ) ≠ p by omega,
        show (r : ℕ) ≠ p + 1 by omega]
    · intro k _ hk; simp [curveVec, w0Vec, w1Vec, k.isLt, Fin.ext_iff.ne.mp hk,
        show (k : ℕ) ≠ p by omega, show (k : ℕ) ≠ p + 1 by omega]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hp_val : curveVec p n ⟨p, by omega⟩ r = -(1 + Polynomial.X * Polynomial.C (aCurve r)) := by
    simp [curveVec, w0Vec, w1Vec]; ring
  rw [hlt, hp_val, curveVec_succ hpn]; ring

private lemma curveC_eq_P_add_ww {p n : ℕ} (hpn : p + 2 ≤ n) :
    let curveC : Matrix (Fin p) (Fin p) ℝ[X] :=
      ∑ i : Fin n, Matrix.vecMulVec (curveVec p n i) (curveVec p n i)
    let Pmat : Matrix (Fin p) (Fin p) ℝ[X] :=
      (1 : Matrix (Fin p) (Fin p) ℝ[X]) +
        (Polynomial.X : ℝ[X]) ^ 2 • Matrix.vecMulVec (fun r ↦ Polynomial.C (aCurve r))
          (fun r ↦ Polynomial.C (aCurve r))
    let w : Fin p → ℝ[X] := fun r ↦ 1 + Polynomial.X * Polynomial.C (aCurve r)
    curveC = Pmat + (1 : ℝ[X]) • Matrix.vecMulVec w w := by
  intro curveC Pmat w
  dsimp only [curveC]
  rw [sum_fin_eq_sum_lt_add_two hpn _ (fun i hi ↦ by
    ext r s; simp [Matrix.vecMulVec_apply, curveVec_eq_zero_of_ge hi])]
  have hlt : ∑ k : Fin p, Matrix.vecMulVec (curveVec p n ⟨k.1, by omega⟩)
      (curveVec p n ⟨k.1, by omega⟩) = (1 : Matrix (Fin p) (Fin p) ℝ[X]) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single r]
    · by_cases hrs : r = s
      · subst hrs
        simp [curveVec, w0Vec, w1Vec, r.isLt, show (r : ℕ) ≠ p by omega,
          show (r : ℕ) ≠ p + 1 by omega]
      · have hrs' : (r : ℕ) ≠ (s : ℕ) := Fin.ext_iff.ne.mp hrs
        simp [curveVec, w0Vec, w1Vec, r.isLt, hrs, hrs', show (r : ℕ) ≠ p by omega,
          show (r : ℕ) ≠ p + 1 by omega]
    · intro k _ hk
      simp [curveVec, w0Vec, w1Vec, k.isLt, Fin.ext_iff.ne.mp hk,
        show (k : ℕ) ≠ p by omega, show (k : ℕ) ≠ p + 1 by omega]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hp_val : Matrix.vecMulVec (curveVec p n ⟨p, by omega⟩) (curveVec p n ⟨p, by omega⟩) =
      Matrix.vecMulVec w w := by
    ext r s
    have hv (x : Fin p) : curveVec p n ⟨p, by omega⟩ x = -w x := by
      simp [curveVec, w0Vec, w1Vec, w]; ring
    simp only [Matrix.vecMulVec_apply, hv, neg_mul_neg]
  have hp1_val : Matrix.vecMulVec (curveVec p n ⟨p + 1, by omega⟩)
      (curveVec p n ⟨p + 1, by omega⟩) =
      (Polynomial.X : ℝ[X]) ^ 2 • Matrix.vecMulVec (fun r ↦ Polynomial.C (aCurve r))
        (fun r ↦ Polynomial.C (aCurve r)) := by
    ext r s; simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      curveVec_succ hpn]
    rw [mul_mul_mul_comm, ← sq]
  rw [hlt, hp_val, hp1_val, one_smul]; dsimp only [Pmat]; abel

theorem curveC_coeffs_and_det {p n : ℕ} (hpn : p + 2 ≤ n) :
    let curveC : Matrix (Fin p) (Fin p) ℝ[X] :=
      ∑ i : Fin n, Matrix.vecMulVec (curveVec p n i) (curveVec p n i)
    let M0 : Matrix (Fin p) (Fin p) ℝ := 1 + Matrix.vecMulVec (uCurve p) (uCurve p)
    let M1 : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.vecMulVec (uCurve p) aCurve + Matrix.vecMulVec aCurve (uCurve p)
    (∀ r s, (curveC r s).coeff 0 = M0 r s ∧ (curveC r s).coeff 1 = M1 r s) ∧
      (curveC.det.coeff 0 = d0Curve p ∧ curveC.det.coeff 1 = 2 * sCurve p) := by
  intro curveC M0 M1
  let Pmat : Matrix (Fin p) (Fin p) ℝ[X] :=
    (1 : Matrix (Fin p) (Fin p) ℝ[X]) +
      (Polynomial.X : ℝ[X]) ^ 2 • Matrix.vecMulVec (fun r ↦ Polynomial.C (aCurve r))
        (fun r ↦ Polynomial.C (aCurve r))
  let w : Fin p → ℝ[X] := fun r ↦ 1 + Polynomial.X * Polynomial.C (aCurve r)
  have hC_eq : curveC = Pmat + (1 : ℝ[X]) • Matrix.vecMulVec w w := curveC_eq_P_add_ww hpn
  have hC_coeff : ∀ r s, (curveC r s).coeff 0 = M0 r s ∧ (curveC r s).coeff 1 = M1 r s := by
    intro r s; rw [hC_eq]
    have hP01 : (Pmat r s).coeff 0 = (1 : Matrix (Fin p) (Fin p) ℝ) r s ∧
        (Pmat r s).coeff 1 = 0 := by
      by_cases hrs : r = s
      · subst hrs
        simp [Pmat, Matrix.vecMulVec_apply, coeff_one_one_eq_zero, coeff_X_sq_mul_one]
      · simp [Pmat, Matrix.vecMulVec_apply, hrs, coeff_X_sq_mul_one]
    have hw01 : ((1 : ℝ[X]) * (w r * w s)).coeff 0 = 1 ∧
        ((1 : ℝ[X]) * (w r * w s)).coeff 1 = aCurve r + aCurve s := by
      have hw_c (q : Fin p) : (w q).coeff 0 = 1 ∧ (w q).coeff 1 = aCurve q := by
        simp [w, coeff_one_one_eq_zero]
      rw [one_mul, coeff_zero_mul_local, coeff_one_mul_local, (hw_c r).1, (hw_c r).2,
        (hw_c s).1, (hw_c s).2]
      constructor <;> ring
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Polynomial.coeff_add, hP01.1, hP01.2, hw01.1, hw01.2]
    exact ⟨by simp [M0, Matrix.vecMulVec_apply], by simp [M1, Matrix.vecMulVec_apply]; ring⟩
  have hP_det : Pmat.det = 1 + Polynomial.X ^ 2 * Polynomial.C (∑ r : Fin p, aCurve r ^ 2) := by
    dsimp only [Pmat]
    rw [det_add_smul_vecMulVec_adjugate, Matrix.det_one, Matrix.adjugate_one]
    have hsum_C : Polynomial.C (∑ r : Fin p, aCurve r ^ 2) =
        ∑ r : Fin p, Polynomial.C (aCurve r ^ 2) := map_sum Polynomial.C _ _
    congr 2
    rw [hsum_C]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp [sq, Polynomial.C_mul]
    · intro s _ hs; simp [hs]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hP_adj : ∀ r s, (Pmat.adjugate r s).coeff 0 = (1 : Matrix (Fin p) (Fin p) ℝ) r s ∧
      (Pmat.adjugate r s).coeff 1 = 0 := by
    have h0 : Pmat.adjugate.map (Polynomial.eval 0) = 1 := by
      have hm := (Polynomial.evalRingHom (0 : ℝ)).map_adjugate Pmat
      change Pmat.adjugate.map (Polynomial.eval 0) = (Pmat.map (Polynomial.eval 0)).adjugate at hm
      have hP0 : Pmat.map (Polynomial.eval 0) = 1 := by
        ext r s; by_cases hrs : r = s
        · subst hrs; simp [Pmat]
        · simp [Pmat, hrs]
      rw [hm, hP0, Matrix.adjugate_one]
    have hc0 (r s : Fin p) : (Pmat.adjugate r s).coeff 0 = (1 : Matrix (Fin p) (Fin p) ℝ) r s := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      have h0rs := congrArg (fun X ↦ X r s) h0
      by_cases hrs : r = s <;> simpa [hrs] using h0rs
    have hmul := Matrix.mul_adjugate Pmat
    have hc1 (r s : Fin p) : (Pmat.adjugate r s).coeff 1 = 0 := by
      have hij := congrArg (fun X ↦ X r s) hmul
      have h1 := congrArg (fun q : ℝ[X] ↦ q.coeff 1) hij
      rw [Matrix.mul_apply, coeff_sum_local] at h1
      have hLHS : ∑ k : Fin p, (Pmat r k * Pmat.adjugate k s).coeff 1 =
          (Pmat.adjugate r s).coeff 1 := by
        rw [Finset.sum_eq_single r]
        · rw [coeff_one_mul_local]
          have hP0 : (Pmat r r).coeff 0 = 1 := by simp [Pmat]
          have hP1 : (Pmat r r).coeff 1 = 0 := by
            simp [Pmat, coeff_one_one_eq_zero, coeff_X_sq_mul_one]
          rw [hP0, hP1]; ring
        · intro k _ hkr
          rw [coeff_one_mul_local]
          have hP0 : (Pmat r k).coeff 0 = 0 := by simp [Pmat, Ne.symm hkr]
          have hP1 : (Pmat r k).coeff 1 = 0 := by
            simp [Pmat, Ne.symm hkr, coeff_X_sq_mul_one]
          rw [hP0, hP1]; ring
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hRHS : ((Pmat.det • (1 : Matrix (Fin p) (Fin p) ℝ[X])) r s).coeff 1 = 0 := by
        rw [Matrix.smul_apply, smul_eq_mul, hP_det]
        by_cases hrs : r = s
        · subst hrs; simp [coeff_one_one_eq_zero, coeff_X_sq_mul_one]
        · simp [hrs]
      linarith
    exact fun r s ↦ ⟨hc0 r s, hc1 r s⟩
  have hdet_eq :
      curveC.det = Pmat.det + ∑ i : Fin p, ∑ j : Fin p, Pmat.adjugate j i * w i * w j := by
    rw [hC_eq, det_add_smul_vecMulVec_adjugate, one_mul]
  have hdet0 : curveC.det.coeff 0 = d0Curve p := by
    rw [hdet_eq, Polynomial.coeff_add, coeff_sum_local]
    have hP0 : Pmat.det.coeff 0 = 1 := by rw [hP_det]; simp
    have hsum0 : ∑ i : Fin p, (∑ j : Fin p, Pmat.adjugate j i * w i * w j).coeff 0 = (p : ℝ) := by
      have hterm (i : Fin p) : (∑ j : Fin p, Pmat.adjugate j i * w i * w j).coeff 0 = 1 := by
        rw [coeff_sum_local, Finset.sum_eq_single i]
        · rw [coeff_zero_mul_local, coeff_zero_mul_local, (hP_adj i i).1]
          simp [w]
        · intro j _ hji
          rw [coeff_zero_mul_local, coeff_zero_mul_local, (hP_adj j i).1]
          simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hP0, hsum0, d0Curve_def]; ring
  have hdet1 : curveC.det.coeff 1 = 2 * sCurve p := by
    rw [hdet_eq, Polynomial.coeff_add, coeff_sum_local]
    have hP1 : Pmat.det.coeff 1 = 0 := by
      rw [hP_det, Polynomial.coeff_add, coeff_one_one_eq_zero, coeff_X_sq_mul_one, add_zero]
    have hsum1 : ∑ i : Fin p, (∑ j : Fin p, Pmat.adjugate j i * w i * w j).coeff 1 =
        2 * sCurve p := by
      have hterm (i : Fin p) : (∑ j : Fin p, Pmat.adjugate j i * w i * w j).coeff 1 =
          2 * aCurve i := by
        rw [coeff_sum_local, Finset.sum_eq_single i]
        · have hw_c : (w i).coeff 0 = 1 ∧ (w i).coeff 1 = aCurve i := by
            simp [w, coeff_one_one_eq_zero]
          rw [coeff_one_mul_local, coeff_zero_mul_local, coeff_one_mul_local,
            (hP_adj i i).1, (hP_adj i i).2, hw_c.1, hw_c.2]
          simp; ring
        · intro j _ hji
          rw [coeff_one_mul_local, coeff_zero_mul_local, coeff_one_mul_local,
            (hP_adj j i).1, (hP_adj j i).2]
          simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hterm, ← Finset.mul_sum, ← sCurve_def]
    rw [hP1, hsum1, zero_add]
  exact ⟨hC_coeff, hdet0, hdet1⟩

private lemma adjC_coeffs {p n : ℕ} (hpn : p + 2 ≤ n) :
    let curveC : Matrix (Fin p) (Fin p) ℝ[X] :=
      ∑ i : Fin n, Matrix.vecMulVec (curveVec p n i) (curveVec p n i)
    let B0 : Matrix (Fin p) (Fin p) ℝ :=
      d0Curve p • (1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec (uCurve p) (uCurve p)
    let B1 : Matrix (Fin p) (Fin p) ℝ :=
      (2 * sCurve p) • (1 : Matrix (Fin p) (Fin p) ℝ) -
        (Matrix.vecMulVec (uCurve p) aCurve + Matrix.vecMulVec aCurve (uCurve p))
    ∀ r s, (curveC.adjugate r s).coeff 0 = B0 r s ∧ (curveC.adjugate r s).coeff 1 = B1 r s := by
  intro curveC B0 B1
  let M0 : Matrix (Fin p) (Fin p) ℝ := 1 + Matrix.vecMulVec (uCurve p) (uCurve p)
  let M1 : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.vecMulVec (uCurve p) aCurve + Matrix.vecMulVec aCurve (uCurve p)
  obtain ⟨hC_c, hdet0, hdet1⟩ := curveC_coeffs_and_det hpn
  let A0 : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun r s ↦ (curveC.adjugate r s).coeff 0
  let A1 : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun r s ↦ (curveC.adjugate r s).coeff 1
  have hB0M0 : B0 * M0 = d0Curve p • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext r s
    simp only [B0, M0, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, uCurve_apply, d0Curve_def, mul_ite,
      mul_one, mul_zero]
    have hexp (a b : ℝ) : (a - 1) * (b + 1) = a * b + a - b - 1 := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hd : ∑ x : Fin p, (if r = x then (p : ℝ) + 1 else 0) * (if x = s then 1 else 0) =
        if r = s then (p : ℝ) + 1 else 0 := by
      rw [Finset.sum_eq_single s] <;> simp (config := {contextual := true}) [Ne.symm]
    have hl : ∑ x : Fin p, (if r = x then (p : ℝ) + 1 else 0) = (p : ℝ) + 1 := by
      rw [Finset.sum_eq_single r] <;> simp (config := {contextual := true}) [Ne.symm]
    have hr : ∑ x : Fin p, (if x = s then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single s] <;> simp (config := {contextual := true})
    rw [hd, hl, hr]; split_ifs <;> ring
  have hmul := Matrix.mul_adjugate curveC
  have hC0 (a b : Fin p) : (curveC a b).coeff 0 = M0 a b := (hC_c a b).1
  have hC1 (a b : Fin p) : (curveC a b).coeff 1 = M1 a b := (hC_c a b).2
  have hM0A0 : M0 * A0 = d0Curve p • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext r s
    have h0 := congrArg (fun q : ℝ[X] ↦ q.coeff 0) (congrArg (fun X ↦ X r s) hmul)
    rw [Matrix.mul_apply, coeff_sum_local, Matrix.smul_apply, smul_eq_mul,
      coeff_zero_mul_local, hdet0] at h0
    simp only [coeff_zero_mul_local, hC0] at h0
    have h1_c0 : ((1 : Matrix (Fin p) (Fin p) ℝ[X]) r s).coeff 0 =
        (1 : Matrix (Fin p) (Fin p) ℝ) r s := by
      by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
    rw [h1_c0] at h0
    exact h0
  have hA0_eq : A0 = B0 := by
    have h1 := congrArg (fun X ↦ (d0Curve p)⁻¹ • (B0 * X)) hM0A0
    rw [← Matrix.mul_assoc, hB0M0, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, smul_smul, inv_mul_cancel₀ (d0Curve_pos p).ne', one_smul,
      one_smul] at h1
    exact h1
  have hM0A1 : M0 * A1 + M1 * A0 = (2 * sCurve p) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext r s
    have h1 := congrArg (fun q : ℝ[X] ↦ q.coeff 1) (congrArg (fun X ↦ X r s) hmul)
    rw [Matrix.mul_apply, coeff_sum_local, Matrix.smul_apply, smul_eq_mul,
      coeff_one_mul_local, hdet0, hdet1] at h1
    simp only [coeff_one_mul_local, hC0, hC1] at h1
    have h1_c0 : ((1 : Matrix (Fin p) (Fin p) ℝ[X]) r s).coeff 0 =
        (1 : Matrix (Fin p) (Fin p) ℝ) r s := by
      by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
    have h1_c1 : ((1 : Matrix (Fin p) (Fin p) ℝ[X]) r s).coeff 1 = 0 := by
      by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs, coeff_one_one_eq_zero]
    rw [h1_c0, h1_c1, mul_zero, zero_add, Finset.sum_add_distrib] at h1
    exact h1
  have hB0M1B0 : B0 * M1 * B0 =
      d0Curve p • M1 - (2 * sCurve p) • Matrix.vecMulVec (uCurve p) (uCurve p) := by
    have hBu : B0 *ᵥ uCurve p = uCurve p := by
      ext r; simp [B0, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, d0Curve_def]
    have hBa : B0 *ᵥ aCurve = d0Curve p • aCurve - sCurve p • uCurve p := by
      ext r; simp only [B0, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        uCurve_apply, one_mul, mul_ite, mul_one, mul_zero, Pi.sub_apply, Pi.smul_apply]
      have hd : ∑ x : Fin p, (if r = x then d0Curve p else 0) * aCurve x =
          d0Curve p * aCurve r := by
        rw [Finset.sum_eq_single r] <;> simp (config := {contextual := true}) [Ne.symm]
      rw [hd, ← sCurve_def]
    have hB0_symm : B0ᵀ = B0 := by
      ext r s; simp [B0, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm]
    have hmul_uv (x y : Fin p → ℝ) :
        B0 * Matrix.vecMulVec x y * B0 = Matrix.vecMulVec (B0 *ᵥ x) (B0 *ᵥ y) := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hBsk : B0 k s = B0 s k := congrArg (fun X ↦ X s k) hB0_symm
      rw [hBsk]; ring
    rw [show M1 = Matrix.vecMulVec (uCurve p) aCurve + Matrix.vecMulVec aCurve (uCurve p) from rfl,
      Matrix.mul_add, Matrix.add_mul, hmul_uv, hmul_uv, hBu, hBa]
    ext r s; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply]; ring
  have hA1_eq : A1 = B1 := by
    have h1 := congrArg (fun X ↦ B0 * X) hM0A1
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hB0M0, Matrix.smul_mul, Matrix.one_mul,
      hA0_eq, ← Matrix.mul_assoc, hB0M1B0, Matrix.mul_smul, Matrix.mul_one] at h1
    have h2 : d0Curve p • (A1 + M1) = d0Curve p • ((2 * sCurve p) •
        (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      dsimp only [B0] at h1
      rw [smul_sub, smul_comm (2 * sCurve p) (d0Curve p), ← add_sub_assoc] at h1
      rw [smul_add]
      exact sub_left_inj.mp h1
    have h3 := congrArg (fun X ↦ (d0Curve p)⁻¹ • X) h2
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (d0Curve_pos p).ne', one_smul, one_smul] at h3
    dsimp only [B1]
    exact eq_sub_of_add_eq h3
  intro r s
  refine ⟨?_, ?_⟩
  · simpa [A0] using congrArg (fun X ↦ X r s) hA0_eq
  · simpa [A1] using congrArg (fun X ↦ X r s) hA1_eq

end CurveConstruction

/-! ### 3. Linear Expansion of `N(t)`, Distinct Eigenvalues of `M_A`, and IVT -/

section EigenvaluePerturbation

/-- Specialization of the polynomial TOBI numerator matrix along the univariate sample curve
`curveVec`. -/
noncomputable def tobiCurveMat (p n : ℕ) : Matrix (Fin p) (Fin p) ℝ[X] :=
  let v := curveVec p n
  let curveC := ∑ i : Fin n, Matrix.vecMulVec (v i) (v i)
  let adjC := curveC.adjugate
  let K := ∑ i : Fin n, ∑ j : Fin n,
    ((dotProduct (v i) (adjC *ᵥ v j)) ^ 2) • Matrix.vecMulVec (v i) (v j)
  K * adjC

theorem tobiCurveMat_def (p n : ℕ) :
    tobiCurveMat p n =
      (∑ i : Fin n, ∑ j : Fin n,
        ((dotProduct (curveVec p n i)
          ((∑ a : Fin n, Matrix.vecMulVec (curveVec p n a) (curveVec p n a)).adjugate *ᵥ
            curveVec p n j)) ^ 2) • Matrix.vecMulVec (curveVec p n i) (curveVec p n j)) *
        (∑ a : Fin n, Matrix.vecMulVec (curveVec p n a) (curveVec p n a)).adjugate := by
  rfl

theorem tobiCurveMat_coeffs {p n : ℕ} (hpn : p + 2 ≤ n) :
    let N := tobiCurveMat p n
    let M_A : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (dEigCurve p) + Matrix.vecMulVec aCurve (uCurve p)
    let n0 : ℝ := ((p : ℝ) ^ 2 - 1) * d0Curve p
    let kappa : ℝ := 3 * (2 * sCurve p) * ((p : ℝ) ^ 2 - 1)
    (∀ r s, (N r s).coeff 0 = (n0 • (1 : Matrix (Fin p) (Fin p) ℝ)) r s) ∧
      (∀ r s, (N r s).coeff 1 = (kappa • (1 : Matrix (Fin p) (Fin p) ℝ) +
        (4 * d0Curve p) • M_A) r s) := by
  intro N M_A n0 kappa
  let v := curveVec p n
  let curveC : Matrix (Fin p) (Fin p) ℝ[X] := ∑ i : Fin n, Matrix.vecMulVec (v i) (v i)
  let adjC := curveC.adjugate
  let K : Matrix (Fin p) (Fin p) ℝ[X] := ∑ i : Fin n, ∑ j : Fin n,
    ((dotProduct (v i) (adjC *ᵥ v j)) ^ 2) • Matrix.vecMulVec (v i) (v j)
  let B0 : Matrix (Fin p) (Fin p) ℝ :=
    d0Curve p • (1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec (uCurve p) (uCurve p)
  let B1 : Matrix (Fin p) (Fin p) ℝ :=
    (2 * sCurve p) • (1 : Matrix (Fin p) (Fin p) ℝ) -
      (Matrix.vecMulVec (uCurve p) aCurve + Matrix.vecMulVec aCurve (uCurve p))
  let M0 : Matrix (Fin p) (Fin p) ℝ := 1 + Matrix.vecMulVec (uCurve p) (uCurve p)
  let M1 : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.vecMulVec (uCurve p) aCurve + Matrix.vecMulVec aCurve (uCurve p)
  have hB_c := adjC_coeffs hpn
  have hB0_c (a b : Fin p) : (adjC a b).coeff 0 = B0 a b := (hB_c a b).1
  have hB1_c (a b : Fin p) : (adjC a b).coeff 1 = B1 a b := (hB_c a b).2
  have hM0B0 : M0 * B0 = d0Curve p • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext r s; simp only [M0, B0, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, uCurve_apply,
      d0Curve_def, mul_ite, mul_one, mul_zero]
    have hexp (a b : ℝ) : (a + 1) * (b - 1) = a * b - a + b - 1 := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hd : ∑ x : Fin p, (if r = x then (1 : ℝ) else 0) * (if x = s then (p : ℝ) + 1 else 0) =
        if r = s then (p : ℝ) + 1 else 0 := by
      rw [Finset.sum_eq_single r] <;> simp (config := {contextual := true}) [Ne.symm]
    have hl : ∑ x : Fin p, (if r = x then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single r] <;> simp (config := {contextual := true}) [Ne.symm]
    have hr : ∑ x : Fin p, (if x = s then (p : ℝ) + 1 else 0) = (p : ℝ) + 1 := by
      rw [Finset.sum_eq_single s] <;> simp (config := {contextual := true})
    rw [hd, hl, hr]; split_ifs <;> ring
  let ai_fn : Fin n → ℝ := fun i ↦ if h : (i : ℕ) < p then aCurve ⟨i.1, h⟩ else 0
  have hdp_coeff (i j : Fin n) (hi : (i : ℕ) ≤ p) (hj : (j : ℕ) ≤ p) :
      let d_p := dotProduct (v i) (adjC *ᵥ v j)
      let d0ij : ℝ := (if i = j then (p : ℝ) + 1 else 0) - 1
      let d1ij : ℝ := (if i = j then 2 * sCurve p else 0) - ai_fn i - ai_fn j
      d_p.coeff 0 = d0ij ∧ d_p.coeff 1 = d1ij := by
    intro d_p d0ij d1ij
    have hdot0 : d_p.coeff 0 = dotProduct (w0Vec p n i) (B0 *ᵥ w0Vec p n j) := by
      dsimp only [d_p, dotProduct, Matrix.mulVec, v]
      rw [coeff_sum_local]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coeff_zero_mul_local, (coeff_curveVec i r).1, coeff_sum_local]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [coeff_zero_mul_local, hB0_c r s, (coeff_curveVec j s).1]
    have hdot1 : d_p.coeff 1 = dotProduct (w1Vec p n i) (B0 *ᵥ w0Vec p n j) +
        dotProduct (w0Vec p n i) (B1 *ᵥ w0Vec p n j) +
        dotProduct (w0Vec p n i) (B0 *ᵥ w1Vec p n j) := by
      dsimp only [d_p, dotProduct, Matrix.mulVec, v]
      rw [coeff_sum_local]
      simp only [coeff_one_mul_local, coeff_sum_local, coeff_zero_mul_local,
        (coeff_curveVec _ _).1, (coeff_curveVec _ _).2, hB0_c, hB1_c]
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      abel
    have hB0_w0 (k : Fin n) (hk : (k : ℕ) ≤ p) (r : Fin p) :
        (B0 *ᵥ w0Vec p n k) r =
          if (k : ℕ) < p then (if (k : ℕ) = r.1 then d0Curve p else 0) - 1 else -1 := by
      simp only [Matrix.mulVec, dotProduct, B0, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, uCurve_apply, mul_one]
      by_cases hkp : (k : ℕ) < p
      · simp only [hkp, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨k.1, hkp⟩]
        · simp only [w0Vec, hkp, ↓reduceIte, mul_one]
          by_cases hkr : (k : ℕ) = r.1 <;> simp [hkr, Fin.ext_iff, eq_comm]
        · intro x _ hx
          have hkx : (k : ℕ) ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
          simp [w0Vec, hkp, hkx]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      · have hkp_eq : (k : ℕ) = p := by omega
        simp only [w0Vec, hkp_eq, lt_irrefl, ↓reduceIte, mul_neg, mul_one,
          Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd : ∑ x : Fin p, (if r = x then d0Curve p else 0) = d0Curve p := by
          rw [Finset.sum_eq_single r] <;> simp (config := {contextual := true}) [Ne.symm]
        rw [hd, d0Curve_def]; ring
    have h0_eq : d_p.coeff 0 = d0ij := by
      rw [hdot0, dotProduct]
      by_cases hi_lt : (i : ℕ) < p <;> by_cases hj_lt : (j : ℕ) < p
      · rw [Finset.sum_eq_single ⟨i.1, hi_lt⟩]
        · simp only [w0Vec, hi_lt, ↓reduceIte, one_mul, hB0_w0 j hj, hj_lt, d0ij, d0Curve_def]
          by_cases hij : i = j
          · subst hij; simp
          · have hij_val : (j : ℕ) ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
            simp [hij, hij_val]
        · intro r _ hr
          have hir : (i : ℕ) ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
          simp [w0Vec, hi_lt, hir]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · have hj_eq : (j : ℕ) = p := by omega
        rw [Finset.sum_eq_single ⟨i.1, hi_lt⟩]
        · have hne : i ≠ j := fun h ↦ hj_lt (h ▸ hi_lt)
          simp [w0Vec, hi_lt, hB0_w0 j hj, hj_lt, d0ij, hne]
        · intro r _ hr
          have hir : (i : ℕ) ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
          simp [w0Vec, hi_lt, hir]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · have hi_eq : (i : ℕ) = p := by omega
        have hne : i ≠ j := fun h ↦ hi_lt (h.symm ▸ hj_lt)
        simp only [w0Vec, hi_eq, lt_irrefl, ↓reduceIte, hB0_w0 j hj, hj_lt, d0ij, hne,
          neg_one_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hd : ∑ r : Fin p, (if (j : ℕ) = r.1 then d0Curve p else 0) = d0Curve p := by
          rw [Finset.sum_eq_single ⟨j.1, hj_lt⟩]
          · simp
          · intro r _ hr
            have hjr : (j : ℕ) ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
            simp [hjr]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        rw [hd, d0Curve_def]; ring
      · have hi_eq : (i : ℕ) = p := by omega
        have hj_eq : (j : ℕ) = p := by omega
        have hij : i = j := Fin.ext (hi_eq.trans hj_eq.symm)
        simp [w0Vec, hB0_w0 j hj, hj_eq, d0ij, hij]
    have h1_eq : d_p.coeff 1 = d1ij := by
      have hB0_a (r : Fin p) : (B0 *ᵥ aCurve) r = d0Curve p * aCurve r - sCurve p := by
        simp only [Matrix.mulVec, dotProduct, B0, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, uCurve_apply, mul_one, one_mul,
          sub_mul, mul_ite, mul_zero, Finset.sum_sub_distrib]
        have hd : ∑ x : Fin p, (if r = x then d0Curve p else 0) * aCurve x =
            d0Curve p * aCurve r := by
          rw [Finset.sum_eq_single r] <;> simp (config := {contextual := true}) [Ne.symm]
        rw [hd, ← sCurve_def]
      have hB1_w0 (k : Fin n) (hk : (k : ℕ) ≤ p) (r : Fin p) :
          (B1 *ᵥ w0Vec p n k) r =
            if (k : ℕ) < p then
              (if r.1 = (k : ℕ) then 2 * sCurve p else 0) - ai_fn k - aCurve r
            else (p : ℝ) * aCurve r - sCurve p := by
        simp only [Matrix.mulVec, dotProduct, B1, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, uCurve_apply,
          mul_one, one_mul]
        by_cases hkp : (k : ℕ) < p
        · simp only [hkp, ↓reduceIte, ai_fn]
          rw [Finset.sum_eq_single ⟨k.1, hkp⟩]
          · simp only [w0Vec, hkp, ↓reduceIte, mul_one]
            by_cases hrk : r.1 = (k : ℕ)
            · have hrk' : r = ⟨k.1, hkp⟩ := Fin.ext hrk
              simp [hrk']; ring
            · have hrk' : r ≠ ⟨k.1, hkp⟩ := fun h ↦ hrk (congrArg Fin.val h)
              simp [hrk, hrk']; ring
          · intro x _ hx
            have hkx : (k : ℕ) ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
            simp [w0Vec, hkp, hkx]
          · intro hx; exact absurd (Finset.mem_univ _) hx
        · have hkp_eq : (k : ℕ) = p := by omega
          simp only [w0Vec, hkp_eq, lt_irrefl, ↓reduceIte, mul_neg, mul_one,
            Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
            mul_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd : ∑ x : Fin p, (if r = x then 2 * sCurve p else 0) = 2 * sCurve p := by
            rw [Finset.sum_eq_single r] <;> simp (config := {contextual := true}) [Ne.symm]
          rw [hd, ← sCurve_def]; ring
      rw [hdot1]
      by_cases hi_lt : (i : ℕ) < p <;> by_cases hj_lt : (j : ℕ) < p
      · have hwi : w1Vec p n i = 0 := by
          ext r; simp [w1Vec, show (i : ℕ) ≠ p by omega, show (i : ℕ) ≠ p + 1 by omega]
        have hwj : w1Vec p n j = 0 := by
          ext r; simp [w1Vec, show (j : ℕ) ≠ p by omega, show (j : ℕ) ≠ p + 1 by omega]
        simp only [hwi, hwj, zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero, zero_add,
          add_zero]
        rw [dotProduct, Finset.sum_eq_single ⟨i.1, hi_lt⟩]
        · simp only [w0Vec, hi_lt, ↓reduceIte, one_mul, hB1_w0 j hj, hj_lt, d1ij]
          by_cases hij : i = j
          · subst hij; simp [ai_fn, hi_lt]
          · have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
            simp [hij, hij_val, ai_fn, hi_lt, hj_lt]; ring
        · intro r _ hr
          have hir : (i : ℕ) ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
          simp [w0Vec, hi_lt, hir]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · have hj_eq : (j : ℕ) = p := by omega
        have hwi : w1Vec p n i = 0 := by
          ext r; simp [w1Vec, show (i : ℕ) ≠ p by omega, show (i : ℕ) ≠ p + 1 by omega]
        have hwj : w1Vec p n j = -aCurve := by ext r; simp [w1Vec, hj_eq]
        have hne : i ≠ j := fun h ↦ hj_lt (h ▸ hi_lt)
        simp only [hwi, hwj, zero_dotProduct, Matrix.mulVec_neg, dotProduct_neg, zero_add]
        rw [dotProduct, dotProduct, Finset.sum_eq_single ⟨i.1, hi_lt⟩,
          Finset.sum_eq_single ⟨i.1, hi_lt⟩]
        · simp [w0Vec, hi_lt, hB1_w0 j hj, hj_lt, hB0_a, d1ij, ai_fn, hne, d0Curve_def]; ring
        · intro r _ hr
          have hir : (i : ℕ) ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
          simp [w0Vec, hi_lt, hir]
        · intro hr; exact absurd (Finset.mem_univ _) hr
        · intro r _ hr
          have hir : (i : ℕ) ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
          simp [w0Vec, hi_lt, hir]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · have hi_eq : (i : ℕ) = p := by omega
        have hwi : w1Vec p n i = -aCurve := by ext r; simp [w1Vec, hi_eq]
        have hwj : w1Vec p n j = 0 := by
          ext r; simp [w1Vec, show (j : ℕ) ≠ p by omega, show (j : ℕ) ≠ p + 1 by omega]
        have hne : i ≠ j := fun h ↦ hi_lt (h.symm ▸ hj_lt)
        simp only [hwi, hwj, Matrix.mulVec_zero, dotProduct_zero, add_zero, neg_dotProduct]
        have h1 : dotProduct aCurve (B0 *ᵥ w0Vec p n j) =
            d0Curve p * aCurve ⟨j.1, hj_lt⟩ - sCurve p := by
          simp only [dotProduct, hB0_w0 j hj, hj_lt, ↓reduceIte, mul_sub, mul_one,
            Finset.sum_sub_distrib, ← sCurve_def]
          congr 1
          rw [Finset.sum_eq_single ⟨j.1, hj_lt⟩]
          · simp [mul_comm]
          · intro r _ hr
            have hjr : (j : ℕ) ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
            simp [hjr]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        have h2 : dotProduct (w0Vec p n i) (B1 *ᵥ w0Vec p n j) =
            (p : ℝ) * aCurve ⟨j.1, hj_lt⟩ - sCurve p := by
          simp only [dotProduct, w0Vec, hi_eq, lt_irrefl, ↓reduceIte, hB1_w0 j hj, hj_lt, ai_fn,
            ↓reduceDIte, neg_one_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sCurve_def]
          have hd : ∑ x : Fin p, (if x.1 = (j : ℕ) then 2 * sCurve p else 0) = 2 * sCurve p := by
            rw [Finset.sum_eq_single ⟨j.1, hj_lt⟩]
            · simp
            · intro r _ hr
              have hrj : r.1 ≠ (j : ℕ) := fun h ↦ hr (Fin.ext h)
              simp [hrj]
            · intro hr; exact absurd (Finset.mem_univ _) hr
          rw [hd]; ring
        rw [h1, h2]; simp [d1ij, ai_fn, hi_lt, hj_lt, hne, d0Curve_def]; ring
      · have hi_eq : (i : ℕ) = p := by omega
        have hj_eq : (j : ℕ) = p := by omega
        have hij : i = j := Fin.ext (hi_eq.trans hj_eq.symm)
        have hwi : w1Vec p n i = -aCurve := by ext r; simp [w1Vec, hi_eq]
        have hwj : w1Vec p n j = -aCurve := by ext r; simp [w1Vec, hj_eq]
        simp only [hwi, hwj, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
        have h1 : dotProduct aCurve (B0 *ᵥ w0Vec p n j) = -sCurve p := by
          simp only [dotProduct, hB0_w0 j hj, hj_lt, ↓reduceIte, mul_neg, mul_one,
            Finset.sum_neg_distrib, ← sCurve_def]
        have h2 : dotProduct (w0Vec p n i) (B1 *ᵥ w0Vec p n j) = 0 := by
          simp only [dotProduct, w0Vec, hi_eq, lt_irrefl, ↓reduceIte, hB1_w0 j hj, hj_lt,
            neg_one_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sCurve_def]
          ring
        have h3 : dotProduct (w0Vec p n i) (B0 *ᵥ aCurve) = -sCurve p := by
          simp only [dotProduct, w0Vec, hi_eq, lt_irrefl, ↓reduceIte, hB0_a, neg_one_mul,
            Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sCurve_def, d0Curve_def]
          ring
        rw [h1, h2, h3]; simp [d1ij, ai_fn, hj_lt, hij]; ring
    exact ⟨h0_eq, h1_eq⟩
  have hvanish_p1 : ∀ i j : Fin n, ((i : ℕ) ≥ p + 1 ∨ (j : ℕ) ≥ p + 1) →
      ∀ r s : Fin p,
        (((dotProduct (v i) (adjC *ᵥ v j)) ^ 2) * (v i r * v j s)).coeff 0 = 0 ∧
        (((dotProduct (v i) (adjC *ᵥ v j)) ^ 2) * (v i r * v j s)).coeff 1 = 0 := by
    intro i j hij r s
    have hd0 : (dotProduct (v i) (adjC *ᵥ v j)).coeff 0 = 0 := by
      rcases hij with hi | hj
      · by_cases hi2 : p + 2 ≤ (i : ℕ)
        · have hv0 : v i = 0 := funext fun q ↦ curveVec_eq_zero_of_ge hi2 q
          simp [hv0]
        · have hi1 : i = ⟨p + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hi1]
          simp [v, dotProduct, curveVec_succ hpn]
      · by_cases hj2 : p + 2 ≤ (j : ℕ)
        · have hv0 : v j = 0 := funext fun q ↦ curveVec_eq_zero_of_ge hj2 q
          simp [hv0]
        · have hj1 : j = ⟨p + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hj1]
          simp [v, dotProduct, Matrix.mulVec, curveVec_succ hpn]
    have hsq0 : ((dotProduct (v i) (adjC *ᵥ v j)) ^ 2).coeff 0 = 0 := by
      rw [coeff_zero_sq_local, hd0, zero_pow two_ne_zero]
    have hsq1 : ((dotProduct (v i) (adjC *ᵥ v j)) ^ 2).coeff 1 = 0 := by
      rw [coeff_one_sq_local, hd0, mul_zero, zero_mul]
    rw [coeff_zero_mul_local, coeff_one_mul_local, hsq0, hsq1]; simp
  have hK0 (r s : Fin p) : (K r s).coeff 0 = ((p : ℝ) ^ 2 - 1) * M0 r s := by
    dsimp only [K]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      coeff_sum_local]
    have hkill (i j : Fin n) (hij : ¬ ((i : ℕ) ≤ p ∧ (j : ℕ) ≤ p)) :
        (((dotProduct (v i) (adjC *ᵥ v j)) ^ 2) * (v i r * v j s)).coeff 0 = 0 := by
      have : (i : ℕ) ≥ p + 1 ∨ (j : ℕ) ≥ p + 1 := by omega
      exact (hvanish_p1 i j this r s).1
    have hterm (i j : Fin n) (hi : (i : ℕ) ≤ p) (hj : (j : ℕ) ≤ p) :
        (((dotProduct (v i) (adjC *ᵥ v j)) ^ 2) * (v i r * v j s)).coeff 0 =
          (1 + if i = j then (p : ℝ) ^ 2 - 1 else 0) * (w0Vec p n i r * w0Vec p n j s) := by
      rw [coeff_zero_mul_local, coeff_zero_sq_local, (hdp_coeff i j hi hj).1,
        coeff_zero_mul_local, (coeff_curveVec i r).1, (coeff_curveVec j s).1]
      congr 1; split_ifs <;> ring
    have hsum_ij :
        ∑ i : Fin n, ∑ j : Fin n,
          (((dotProduct (v i) (adjC *ᵥ v j)) ^ 2) * (v i r * v j s)).coeff 0 =
        ∑ i : Fin n, ∑ j : Fin n,
          (1 + if i = j then (p : ℝ) ^ 2 - 1 else 0) * (w0Vec p n i r * w0Vec p n j s) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p
      · exact hterm i j hij.1 hij.2
      · rw [hkill i j hij]
        rcases not_and_or.mp hij with hi | hj
        · simp [w0Vec, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega]
        · simp [w0Vec, show ¬ (j : ℕ) < p by omega, show (j : ℕ) ≠ p by omega]
    rw [hsum_ij]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, 1 * (w0Vec p n i r * w0Vec p n j s) = 0 := by
      simp [one_mul, ← Finset.mul_sum, sum_w0Vec_eq_zero hpn s]
    have h2 : ∑ i : Fin n, ∑ j : Fin n,
        (if i = j then (p : ℝ) ^ 2 - 1 else 0) * (w0Vec p n i r * w0Vec p n j s) =
        ((p : ℝ) ^ 2 - 1) * M0 r s := by
      have hi_eq (i : Fin n) : ∑ j : Fin n,
          (if i = j then (p : ℝ) ^ 2 - 1 else 0) * (w0Vec p n i r * w0Vec p n j s) =
          ((p : ℝ) ^ 2 - 1) * (w0Vec p n i r * w0Vec p n i s) := by
        rw [Finset.sum_eq_single i] <;> simp (config := {contextual := true}) [Ne.symm]
      simp_rw [hi_eq, ← Finset.mul_sum]
      congr 1
      rw [sum_fin_eq_sum_lt_add_two hpn _ (fun i hi ↦ by
        simp [w0Vec, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega])]
      have hlt : ∑ k : Fin p, w0Vec p n ⟨k.1, by omega⟩ r * w0Vec p n ⟨k.1, by omega⟩ s =
          if r = s then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single r]
        · simp only [w0Vec, r.isLt, ↓reduceIte, one_mul]
          by_cases hrs : r = s
          · subst hrs; simp
          · have hrs' : r.1 ≠ s.1 := Fin.ext_iff.ne.mp hrs
            simp [hrs, hrs']
        · intro k _ hk; simp [w0Vec, k.isLt, Fin.ext_iff.ne.mp hk]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hlt]
      simp [w0Vec, M0, Matrix.one_apply, Matrix.vecMulVec_apply]
    rw [h1, zero_add, h2]
  have hK1 (r s : Fin p) : (K r s).coeff 1 =
      ((((p : ℝ) ^ 2 - 1) • M1 + (4 * (p : ℝ) * sCurve p) • M0 -
        (4 * d0Curve p) • Matrix.diagonal (aCurve (p := p)) : Matrix (Fin p) (Fin p) ℝ)) r s := by
    dsimp only [K]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      coeff_sum_local]
    have hsum_ij :
        ∑ i : Fin n, ∑ j : Fin n,
          (((dotProduct (v i) (adjC *ᵥ v j)) ^ 2) * (v i r * v j s)).coeff 1 =
        ∑ i : Fin n, ∑ j : Fin n,
          (if (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p then
            (let d0ij := (if i = j then (p : ℝ) + 1 else 0) - 1
             let d1ij := (if i = j then 2 * sCurve p else 0) - ai_fn i - ai_fn j
             (2 * d0ij * d1ij) * (w0Vec p n i r * w0Vec p n j s) +
               (1 + if i = j then (p : ℝ) ^ 2 - 1 else 0) *
                 (w1Vec p n i r * w0Vec p n j s + w0Vec p n i r * w1Vec p n j s))
           else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p
      · simp only [hij]
        have hdp := hdp_coeff i j hij.1 hij.2
        rw [coeff_one_mul_local, coeff_one_sq_local, coeff_zero_sq_local, hdp.1, hdp.2,
          coeff_zero_mul_local, coeff_one_mul_local, (coeff_curveVec i r).1, (coeff_curveVec i r).2,
          (coeff_curveVec j s).1, (coeff_curveVec j s).2]
        by_cases hij_eq : i = j <;> simp [hij_eq] <;> ring
      · simp only [hij]
        have : (i : ℕ) ≥ p + 1 ∨ (j : ℕ) ≥ p + 1 := by omega
        exact (hvanish_p1 i j this r s).2
    rw [hsum_ij]
    have hsplit_term (i j : Fin n) :
        (if (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p then
          ((2 * ((if i = j then (p : ℝ) + 1 else 0) - 1) *
            ((if i = j then 2 * sCurve p else 0) - ai_fn i - ai_fn j)) *
              (w0Vec p n i r * w0Vec p n j s) +
            (1 + if i = j then (p : ℝ) ^ 2 - 1 else 0) *
              (w1Vec p n i r * w0Vec p n j s + w0Vec p n i r * w1Vec p n j s))
         else 0) =
        ((if (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p then
            2 * (ai_fn i + ai_fn j) * (w0Vec p n i r * w0Vec p n j s) else 0) +
         (if i = j ∧ (i : ℕ) ≤ p then (4 * (p : ℝ) * sCurve p - 4 * d0Curve p * ai_fn i) *
            (w0Vec p n i r * w0Vec p n i s) else 0)) +
        ((1 : ℝ) * (if (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p then
            w1Vec p n i r * w0Vec p n j s + w0Vec p n i r * w1Vec p n j s else 0) +
         (if i = j ∧ (i : ℕ) = p then ((p : ℝ) ^ 2 - 1) *
            (w1Vec p n i r * w0Vec p n i s + w0Vec p n i r * w1Vec p n i s) else 0)) := by
      by_cases hi : (i : ℕ) ≤ p <;> by_cases hj : (j : ℕ) ≤ p
      · by_cases hij : i = j
        · subst hij
          by_cases hip : (i : ℕ) = p
          · have hai0 : ai_fn i = 0 := by simp [ai_fn, hip]
            simp [hai0, hip, d0Curve_def]; ring
          · have hw1_0 : w1Vec p n i r = 0 ∧ w1Vec p n i s = 0 := by
              simp [w1Vec, hip, show (i : ℕ) ≠ p + 1 by omega]
            simp [hi, hip, hw1_0.1, hw1_0.2, d0Curve_def]; ring
        · simp [hi, hj, hij]; ring
      · have hnot1 : ¬ ((i : ℕ) ≤ p ∧ (j : ℕ) ≤ p) := fun h ↦ hj h.2
        have hnot2 : ¬ (i = j ∧ (i : ℕ) ≤ p) := fun h ↦ hj (h.1 ▸ h.2)
        have hnot3 : ¬ (i = j ∧ (i : ℕ) = p) := fun h ↦ hj (by omega)
        simp [hnot1, hnot2, hnot3]
      · have hnot1 : ¬ ((i : ℕ) ≤ p ∧ (j : ℕ) ≤ p) := fun h ↦ hi h.1
        have hnot2 : ¬ (i = j ∧ (i : ℕ) ≤ p) := fun h ↦ hi h.2
        have hnot3 : ¬ (i = j ∧ (i : ℕ) = p) := fun h ↦ hi (by omega)
        simp [hnot1, hnot2, hnot3]
      · have hnot1 : ¬ ((i : ℕ) ≤ p ∧ (j : ℕ) ≤ p) := fun h ↦ hi h.1
        have hnot2 : ¬ (i = j ∧ (i : ℕ) ≤ p) := fun h ↦ hi h.2
        have hnot3 : ¬ (i = j ∧ (i : ℕ) = p) := fun h ↦ hi (by omega)
        simp [hnot1, hnot2, hnot3]
    simp_rw [hsplit_term, Finset.sum_add_distrib]
    have hA1 : ∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p then
        2 * (ai_fn i + ai_fn j) * (w0Vec p n i r * w0Vec p n j s) else 0) = 0 := by
      have heq (i j : Fin n) : (if (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p then
          2 * (ai_fn i + ai_fn j) * (w0Vec p n i r * w0Vec p n j s) else 0) =
          2 * (ai_fn i * w0Vec p n i r) * w0Vec p n j s +
          2 * w0Vec p n i r * (ai_fn j * w0Vec p n j s) := by
        split_ifs with h
        · ring
        · rcases not_and_or.mp h with hi | hj
          · have : w0Vec p n i r = 0 := by
              simp [w0Vec, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega]
            simp [this]
          · have : w0Vec p n j s = 0 := by
              simp [w0Vec, show ¬ (j : ℕ) < p by omega, show (j : ℕ) ≠ p by omega]
            simp [this]
      simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_w0Vec_eq_zero hpn s, mul_zero,
        Finset.sum_const_zero, zero_add]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_w0Vec_eq_zero hpn r]; ring
    have hA2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j ∧ (i : ℕ) ≤ p then
        (4 * (p : ℝ) * sCurve p - 4 * d0Curve p * ai_fn i) *
          (w0Vec p n i r * w0Vec p n i s) else 0) =
        (4 * (p : ℝ) * sCurve p) * M0 r s -
          (4 * d0Curve p) * (Matrix.diagonal (aCurve (p := p)) r s) := by
      have hinner (i : Fin n) : ∑ j : Fin n, (if i = j ∧ (i : ℕ) ≤ p then
          (4 * (p : ℝ) * sCurve p - 4 * d0Curve p * ai_fn i) *
            (w0Vec p n i r * w0Vec p n i s) else 0) =
          if (i : ℕ) ≤ p then (4 * (p : ℝ) * sCurve p - 4 * d0Curve p * ai_fn i) *
            (w0Vec p n i r * w0Vec p n i s) else 0 := by
        rw [Finset.sum_eq_single i] <;> simp (config := {contextual := true}) [Ne.symm]
      simp_rw [hinner]
      rw [sum_fin_eq_sum_lt_add_two hpn _ (fun i hi ↦ by simp [show ¬ (i : ℕ) ≤ p by omega])]
      have hlt : ∑ k : Fin p, (if ((⟨k.1, by omega⟩ : Fin n) : ℕ) ≤ p then
          (4 * (p : ℝ) * sCurve p - 4 * d0Curve p * ai_fn ⟨k.1, by omega⟩) *
            (w0Vec p n ⟨k.1, by omega⟩ r * w0Vec p n ⟨k.1, by omega⟩ s) else 0) =
          (if r = s then 4 * (p : ℝ) * sCurve p - 4 * d0Curve p * aCurve r else 0) := by
        rw [Finset.sum_eq_single r]
        · simp only [w0Vec, ai_fn, r.isLt, r.isLt.le, ↓reduceIte, ↓reduceDIte, one_mul]
          by_cases hrs : r = s
          · subst hrs; simp
          · have hrs' : r.1 ≠ s.1 := Fin.ext_iff.ne.mp hrs
            simp [hrs, hrs']
        · intro k _ hk; simp [w0Vec, k.isLt, Fin.ext_iff.ne.mp hk]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      have hp_t : (if p ≤ p then (4 * (p : ℝ) * sCurve p - 4 * d0Curve p * ai_fn ⟨p, by omega⟩) *
          (w0Vec p n ⟨p, by omega⟩ r * w0Vec p n ⟨p, by omega⟩ s) else 0) =
          4 * (p : ℝ) * sCurve p := by
        simp [ai_fn, w0Vec]
      simp only [hlt, hp_t, M0, Matrix.diagonal_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, uCurve_apply]
      have hp1 : ¬ (p + 1 ≤ p) := by omega
      simp only [hp1, ↓reduceIte, add_zero]
      split_ifs <;> ring
    have hB1 : ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) * (if (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p then
        w1Vec p n i r * w0Vec p n j s + w0Vec p n i r * w1Vec p n j s else 0) = 0 := by
      have heq (i j : Fin n) : (1 : ℝ) * (if (i : ℕ) ≤ p ∧ (j : ℕ) ≤ p then
          w1Vec p n i r * w0Vec p n j s + w0Vec p n i r * w1Vec p n j s else 0) =
          (if (i : ℕ) ≤ p then w1Vec p n i r else 0) * w0Vec p n j s +
          w0Vec p n i r * (if (j : ℕ) ≤ p then w1Vec p n j s else 0) := by
        by_cases hi : (i : ℕ) ≤ p <;> by_cases hj : (j : ℕ) ≤ p
        · simp [hi, hj]
        · have hw0 : w0Vec p n j s = 0 := by
            simp [w0Vec, show ¬ (j : ℕ) < p by omega, show (j : ℕ) ≠ p by omega]
          simp [hi, hj, hw0]
        · have hw0 : w0Vec p n i r = 0 := by
            simp [w0Vec, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega]
          simp [hi, hj, hw0]
        · have hw0 : w0Vec p n i r = 0 := by
            simp [w0Vec, show ¬ (i : ℕ) < p by omega, show (i : ℕ) ≠ p by omega]
          simp [hi, hj, hw0]
      simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_w0Vec_eq_zero hpn s, mul_zero,
        Finset.sum_const_zero, zero_add]
      rw [← Finset.sum_mul, sum_w0Vec_eq_zero hpn r, zero_mul]
    have hB2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j ∧ (i : ℕ) = p then ((p : ℝ) ^ 2 - 1) *
        (w1Vec p n i r * w0Vec p n i s + w0Vec p n i r * w1Vec p n i s) else 0) =
        ((p : ℝ) ^ 2 - 1) * M1 r s := by
      rw [Finset.sum_eq_single ⟨p, by omega⟩]
      · rw [Finset.sum_eq_single ⟨p, by omega⟩]
        · simp only [and_self, ↓reduceIte, w0Vec, lt_irrefl, w1Vec, M1, Matrix.add_apply,
            Matrix.vecMulVec_apply, uCurve_apply]; ring
        · intro j _ hj; simp [Ne.symm hj]
        · intro hp; exact absurd (Finset.mem_univ _) hp
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by
          have : ¬ (i = j ∧ (i : ℕ) = p) := fun h ↦ hi (Fin.ext h.2)
          simp [this]
      · intro hp; exact absurd (Finset.mem_univ _) hp
    rw [hA1, hA2, hB1, hB2]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hN_eq : N = K * adjC := rfl
  refine ⟨fun r s ↦ ?_, fun r s ↦ ?_⟩
  · rw [hN_eq, Matrix.mul_apply, coeff_sum_local]
    simp only [coeff_zero_mul_local, hK0, hB0_c]
    have hsum : ∑ k : Fin p, ((p : ℝ) ^ 2 - 1) * M0 r k * B0 k s =
        ((p : ℝ) ^ 2 - 1) * (M0 * B0) r s := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, hM0B0]; simp [n0]; ring
  · rw [hN_eq, Matrix.mul_apply, coeff_sum_local]
    simp only [coeff_one_mul_local, hK0, hK1, hB0_c, hB1_c]
    rw [Finset.sum_add_distrib]
    have hKB1 : ∑ k : Fin p, ((p : ℝ) ^ 2 - 1) * M0 r k * B1 k s =
        ((p : ℝ) ^ 2 - 1) * (M0 * B1) r s := by
      rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hM0B1_eq : (M0 * B1) r s =
        ((2 * sCurve p) • (1 : Matrix (Fin p) (Fin p) ℝ) - M1 * B0) r s := by
      obtain ⟨hC_c, hdet0, hdet1⟩ := curveC_coeffs_and_det hpn
      have hC0 (a b : Fin p) : (curveC a b).coeff 0 = M0 a b := (hC_c a b).1
      have hC1 (a b : Fin p) : (curveC a b).coeff 1 = M1 a b := (hC_c a b).2
      have hB0_c' (a b : Fin p) : (curveC.adjugate a b).coeff 0 = B0 a b := (hB_c a b).1
      have hB1_c' (a b : Fin p) : (curveC.adjugate a b).coeff 1 = B1 a b := (hB_c a b).2
      have hc := congrArg (fun X ↦ X r s) (Matrix.mul_adjugate curveC)
      have hc1 := congrArg (fun q : ℝ[X] ↦ q.coeff 1) hc
      rw [Matrix.mul_apply, coeff_sum_local, Matrix.smul_apply, smul_eq_mul,
        coeff_one_mul_local, hdet0, hdet1] at hc1
      simp only [coeff_one_mul_local, hC0, hC1, hB0_c', hB1_c'] at hc1
      have h1_c0 : ((1 : Matrix (Fin p) (Fin p) ℝ[X]) r s).coeff 0 =
          (1 : Matrix (Fin p) (Fin p) ℝ) r s := by
        by_cases hrs : r = s
        · subst hrs; simp
        · simp [hrs]
      have h1_c1 : ((1 : Matrix (Fin p) (Fin p) ℝ[X]) r s).coeff 1 = 0 := by
        by_cases hrs : r = s
        · subst hrs; simp [coeff_one_one_eq_zero]
        · simp [hrs]
      rw [h1_c0, h1_c1, mul_zero, zero_add, Finset.sum_add_distrib] at hc1
      have hsub : ∑ x : Fin p, M0 r x * B1 x s =
          (2 * sCurve p * (1 : Matrix (Fin p) (Fin p) ℝ) r s) - ∑ x : Fin p, M1 r x * B0 x s := by
        linarith
      simpa [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply] using hsub
    have hdiagB0 : (Matrix.diagonal (aCurve (p := p)) * B0) r s =
        (d0Curve p • Matrix.diagonal (aCurve (p := p)) -
          Matrix.vecMulVec (aCurve (p := p)) (uCurve p)) r s := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, B0, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, uCurve_apply, mul_one, mul_sub,
        mul_ite, mul_zero, Finset.sum_sub_distrib]
      have hd1 : ∑ x : Fin p,
          (if x = s then (if r = x then aCurve r else 0) * d0Curve p else 0) =
          (if r = s then aCurve r else 0) * d0Curve p := by
        rw [Finset.sum_eq_single s] <;> simp (config := {contextual := true})
      have hd2 : ∑ x : Fin p, (if r = x then aCurve r else 0) = aCurve r := by
        rw [Finset.sum_eq_single r] <;> simp (config := {contextual := true}) [Ne.symm]
      rw [hd1, hd2]; split_ifs <;> ring
    have hK1B0 : ∑ k : Fin p,
          (((p : ℝ) ^ 2 - 1) • M1 + (4 * (p : ℝ) * sCurve p) • M0 -
            (4 * d0Curve p) • Matrix.diagonal (aCurve (p := p))) r k * B0 k s =
        (((p : ℝ) ^ 2 - 1) * (M1 * B0) r s + (4 * (p : ℝ) * sCurve p) * (M0 * B0) r s -
          (4 * d0Curve p) * (Matrix.diagonal (aCurve (p := p)) * B0) r s) := by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
        add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        Matrix.mul_apply]
    rw [hKB1, hM0B1_eq, hK1B0, hM0B0, hdiagB0]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul, M_A, dEigCurve_apply,
      uCurve_apply, kappa, d0Curve_def]
    have hp_id : ((p : ℝ) ^ 2 - 1) = ((p : ℝ) - 1) * ((p : ℝ) + 1) := by ring
    split_ifs <;> linear_combination (2 * sCurve p) * hp_id

end EigenvaluePerturbation

end Papers.arxiv_2508_02412
