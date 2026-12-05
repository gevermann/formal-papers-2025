module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05853.OneDimPosDefAtoms

import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sylvester Measure Existence and Orthogonal-Polynomial Divided-Difference Identities

This module provides Sylvester's PSD criterion and Borel measure existence on `ℝ≥0` for any
positive-definite Stieltjes sequence `IsPosDefStieltjesSeq`, together with the divided-difference,
orthogonality, and exact degree identities for constant-atom Stieltjes polynomials `P_k^+, Q_k^+`.

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `sylvester_posSemidef_of_leadingPrincipal_pos`, `exists_measure_of_isPosDefStieltjesSeq`:
  Sylvester positivity criterion and existence of a finite Borel measure on `ℝ≥0` realizing any
  `IsPosDefStieltjesSeq`.
* `polyDivDiff`, `X_sub_C_mul_polyDivDiff`, `eval_polyDivDiff_mul`, `natDegree_polyDivDiff_le`:
  divided-difference polynomial `(P(X) - P(y)) / (X - y)` and degree bound.
* `integrable_poly_eval`, `rational_invPowerAsymptotic_identities`,
  `integral_mul_eq_zero_of_orthog`: Laurent expansion extraction of the Stieltjes numerator `Q` and
  orthogonality against lower-degree polynomials.
* `stieltjesPlus_const_natDegree`: exact degree and nonvanishing of constant-atom Stieltjes
  polynomials `P_k^+, Q_k^+`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix MeasureTheory Polynomial Set Topology
open scoped ENNReal NNReal

/-! ### 1. Sylvester Criterion and Measure Existence on `ℝ≥0` -/

section SylvesterExistence

/-- **Sylvester criterion (PSD form)**: if a symmetric real `n × n` matrix has positive leading
principal minors of all orders `1 ≤ k ≤ n`, then its quadratic form is positive semidefinite. -/
theorem sylvester_posSemidef_of_leadingPrincipal_pos :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
      (∀ k : ℕ, 1 ≤ k → (hkn : k ≤ n) →
        0 < (M.submatrix (Fin.castLE hkn) (Fin.castLE hkn)).det) →
      ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)
  | 0, _, _, _, v => by simp [dotProduct]
  | m + 1, M, hsymm, hdet, v => by
    let M₀ : Matrix (Fin m) (Fin m) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    have hM₀_symm : M₀.IsSymm := by ext i j; exact congr_fun (congr_fun hsymm _) _
    have hM₀_det : ∀ k : ℕ, 1 ≤ k → (hkm : k ≤ m) →
        0 < (M₀.submatrix (Fin.castLE hkm) (Fin.castLE hkm)).det := fun k hk1 hkm ↦ by
      have hsub : M₀.submatrix (Fin.castLE hkm) (Fin.castLE hkm) =
          M.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by
        ext i j; rfl
      rw [hsub]
      exact hdet k hk1 (by omega)
    have hIH := sylvester_posSemidef_of_leadingPrincipal_pos M₀ hM₀_symm hM₀_det
    have hM₀_pos : 0 < M₀.det := by
      rcases m with _ | m'
      · simp
      · simpa [M₀] using hM₀_det (m' + 1) (Nat.succ_pos _) le_rfl
    let b : Fin m → ℝ := fun i ↦ M (Fin.castSucc i) (Fin.last m)
    let d : ℝ := M (Fin.last m) (Fin.last m)
    let B : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ b i
    let C : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ b j
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ d
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    have hblocks : M.submatrix e e = Matrix.fromBlocks M₀ B C D := by
      ext x y
      rcases x with i | i <;> rcases y with j | j
      · change M (Fin.castSucc i) (Fin.castSucc j) = M₀ i j; rfl
      · fin_cases j; change M (Fin.castSucc i) (Fin.last m) = b i; rfl
      · fin_cases i
        change M (Fin.last m) (Fin.castSucc j) = b j
        exact congr_fun (congr_fun hsymm (Fin.castSucc j)) (Fin.last m)
      · fin_cases i; fin_cases j; change M (Fin.last m) (Fin.last m) = d; rfl
    let instM₀ : Invertible M₀ :=
      Matrix.invertibleOfIsUnitDet M₀ (isUnit_iff_ne_zero.mpr hM₀_pos.ne')
    let u : Fin m → ℝ := (⅟M₀) *ᵥ b
    have hM₀u : M₀ *ᵥ u = b := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
    have hS_eq : (D - C * ⅟M₀ * B) 0 0 = d - b ⬝ᵥ u := by
      rw [Matrix.sub_apply, Matrix.mul_assoc]
      simp only [Matrix.of_apply, D, Matrix.mul_apply, C, B, dotProduct, u, Matrix.mulVec]
    have hM_det : M.det = M₀.det * (d - b ⬝ᵥ u) := by
      have hd := congrArg Matrix.det hblocks
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁,
        Matrix.det_unique (D - C * ⅟M₀ * B)] at hd
      change M.det = M₀.det * (D - C * ⅟M₀ * B) 0 0 at hd
      rwa [hS_eq] at hd
    have hM_pos : 0 < M.det := by simpa using hdet (m + 1) (Nat.succ_pos _) le_rfl
    have hschur_pos : 0 < d - b ⬝ᵥ u := by nlinarith
    let w : Fin m → ℝ := fun i ↦ v (Fin.castSucc i)
    let c : ℝ := v (Fin.last m)
    have hquad : v ⬝ᵥ (M *ᵥ v) =
        (w + c • u) ⬝ᵥ (M₀ *ᵥ (w + c • u)) + c ^ 2 * (d - b ⬝ᵥ u) := by
      have hwb : w ⬝ᵥ b = u ⬝ᵥ (M₀ *ᵥ w) := by
        rw [← hM₀u, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM₀_symm.eq,
          dotProduct_comm]
      have hbu : b ⬝ᵥ u = u ⬝ᵥ (M₀ *ᵥ u) := by
        rw [← hM₀u, dotProduct_comm]
      have hquad_exp : v ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ (M₀ *ᵥ w) + 2 * c * (w ⬝ᵥ b) + c ^ 2 * d := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, w, c]
        have hM_symm : ∀ j : Fin m, M (Fin.last m) (Fin.castSucc j) = b j := fun j ↦
          congr_fun (congr_fun hsymm (Fin.castSucc j)) (Fin.last m)
        simp_rw [hM_symm]
        have hsum_split1 : ∑ i : Fin m, v (Fin.castSucc i) *
            ((∑ j : Fin m, M (Fin.castSucc i) (Fin.castSucc j) * v (Fin.castSucc j)) +
              M (Fin.castSucc i) (Fin.last m) * v (Fin.last m)) =
            (∑ i : Fin m, v (Fin.castSucc i) *
              ∑ j : Fin m, M₀ i j * v (Fin.castSucc j)) +
              v (Fin.last m) * ∑ i : Fin m, v (Fin.castSucc i) * b i := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [b]; ring
        have hsum_comm : ∑ x : Fin m, b x * v (Fin.castSucc x) =
            ∑ x : Fin m, v (Fin.castSucc x) * b x :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hsum_split1, mul_add, hsum_comm]
        simp only [d]; ring
      have hcomp_exp : (w + c • u) ⬝ᵥ (M₀ *ᵥ (w + c • u)) =
          w ⬝ᵥ (M₀ *ᵥ w) + 2 * c * (u ⬝ᵥ (M₀ *ᵥ w)) + c ^ 2 * (u ⬝ᵥ (M₀ *ᵥ u)) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hwu : w ⬝ᵥ (M₀ *ᵥ u) = u ⬝ᵥ (M₀ *ᵥ w) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM₀_symm.eq, dotProduct_comm]
        rw [hwu]; ring
      rw [hquad_exp, hcomp_exp, hwb, hbu]; ring
    rw [hquad]
    exact add_nonneg (hIH (w + c • u)) (mul_nonneg (sq_nonneg c) hschur_pos.le)

/-- Under `IsPosDefStieltjesSeq s`, there exists a finite Borel measure `σ` on `ℝ≥0` realizing all
moments `s` (`HasFullMoments1D σ s`). -/
theorem exists_measure_of_isPosDefStieltjesSeq {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) :
    ∃ σ : Measure ℝ≥0, IsFiniteMeasure σ ∧ HasFullMoments1D σ s := by
  have h0 : ∀ (N : ℕ) (c : Fin N → ℝ),
      0 ≤ ∑ j : Fin N, ∑ k : Fin N, s (j.1 + k.1) * c j * c k := fun N c ↦ by
    have hquad := sylvester_posSemidef_of_leadingPrincipal_pos (hankelMatrix s N)
      (isSymm_hankelMatrix s N) (fun k hk1 hkn ↦ by
        have hsub : (hankelMatrix s N).submatrix (Fin.castLE hkn) (Fin.castLE hkn) =
            hankelMatrix s k := by ext i j; simp
        rw [hsub, ← hankelDet_def]
        exact (isPosDefStieltjesSeq_iff.mp hs k hk1).1) c
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm,
      Finset.sum_mul] using hquad
  have h1 : ∀ (N : ℕ) (c : Fin N → ℝ),
      0 ≤ ∑ j : Fin N, ∑ k : Fin N, s (j.1 + k.1 + 1) * c j * c k := fun N c ↦ by
    have hquad := sylvester_posSemidef_of_leadingPrincipal_pos (shiftedHankelMatrix s N)
      (isSymm_shiftedHankelMatrix s N) (fun k hk1 hkn ↦ by
        have hsub : (shiftedHankelMatrix s N).submatrix (Fin.castLE hkn) (Fin.castLE hkn) =
            shiftedHankelMatrix s k := by ext i j; simp
        rw [hsub, ← shiftedHankelDet_def]
        exact (isPosDefStieltjesSeq_iff.mp hs k hk1).2) c
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm,
      Finset.sum_mul] using hquad
  obtain ⟨σ₀, _, hIio, hmom₀⟩ :=
    (exists_measure_Ici_stieltjes_moments_iff (s := s)).mpr ⟨h0, h1⟩
  refine ⟨σ₀.map Real.toNNReal, inferInstance, ?_⟩
  rw [hasFullMoments1D_iff]
  intro j
  have hcont : Continuous Real.toNNReal := continuous_real_toNNReal
  have hnonneg : ∀ᵐ x ∂σ₀, 0 ≤ x := by
    rw [ae_iff]
    convert hIio using 2
    ext x; simp
  have hae : (fun x : ℝ ↦ (x.toNNReal : ℝ) ^ j) =ᵐ[σ₀] fun x ↦ x ^ j :=
    hnonneg.mono fun x hx ↦ congrArg (· ^ j) (Real.coe_toNNReal x hx)
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (by fun_prop) hcont.aemeasurable]
    exact (hmom₀ j).1.congr hae.symm
  · rw [integral_map hcont.aemeasurable (by fun_prop)]
    exact (integral_congr_ae hae).trans (hmom₀ j).2

end SylvesterExistence

/-! ### 2. Divided Differences, Laurent Orthogonality, and Exact Degree Bounds -/

section PolyOrthogIdentities

/-- Polynomial divided-difference quotient `(P(X) - P(y)) / (X - y)`. -/
def polyDivDiff (P : ℝ[X]) (y : ℝ) : ℝ[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff r) *
      ∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)

theorem polyDivDiff_def (P : ℝ[X]) (y : ℝ) :
    polyDivDiff P y = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r) *
        ∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j) := by
  simp only [polyDivDiff]

private lemma X_sub_C_mul_geom (y : ℝ) (r : ℕ) :
    (Polynomial.X - Polynomial.C y) *
        (∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)) =
      Polynomial.X ^ r - Polynomial.C (y ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : (∑ j ∈ Finset.range (r + 1),
          Polynomial.C (y ^ j) * Polynomial.X ^ (r + 1 - 1 - j)) =
        Polynomial.X * (∑ j ∈ Finset.range r,
          Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)) + Polynomial.C (y ^ r) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, add_left_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      rw [show r - j = (r - 1 - j) + 1 by omega, pow_succ']; ring
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (Polynomial.X - Polynomial.C y) Polynomial.X,
      mul_assoc, ih]
    simp only [Polynomial.C_pow]; ring

theorem X_sub_C_mul_polyDivDiff (P : ℝ[X]) (y : ℝ) :
    (Polynomial.X - Polynomial.C y) * polyDivDiff P y = P - Polynomial.C (P.eval y) := by
  rw [polyDivDiff_def, Finset.mul_sum]
  have hP : P = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r :=
    Polynomial.as_sum_range_C_mul_X_pow P
  have hev : Polynomial.C (P.eval y) =
      ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.C (y ^ r) := by
    rw [Polynomial.eval_eq_sum_range y, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Polynomial.C_mul, Polynomial.C_pow]
  calc
    ∑ r ∈ Finset.range (P.natDegree + 1), (Polynomial.X - Polynomial.C y) *
        (Polynomial.C (P.coeff r) *
          ∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j))
      = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) *
          ((Polynomial.X - Polynomial.C y) *
            ∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)) := by
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ r ∈ Finset.range (P.natDegree + 1),
          (Polynomial.C (P.coeff r) * Polynomial.X ^ r -
            Polynomial.C (P.coeff r) * Polynomial.C (y ^ r)) := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [X_sub_C_mul_geom, mul_sub]
    _ = P - Polynomial.C (P.eval y) := by
        rw [Finset.sum_sub_distrib, ← hP, ← hev]

theorem eval_polyDivDiff_mul (P : ℝ[X]) (y t : ℝ) :
    (t - y) * (polyDivDiff P y).eval t = P.eval t - P.eval y := by
  have h := congrArg (Polynomial.eval t) (X_sub_C_mul_polyDivDiff P y)
  simpa using h

theorem natDegree_polyDivDiff_le (P : ℝ[X]) (y : ℝ) :
    (polyDivDiff P y).natDegree ≤ P.natDegree - 1 := by
  rw [polyDivDiff_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
  have hrle : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjr : j < r := Finset.mem_range.mp hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_X_pow_le _).trans (by omega)

theorem integrable_poly_eval {σ : Measure ℝ≥0} {s : ℕ → ℝ}
    (R : ℝ[X]) (hmom : HasMomentsUpTo1D σ s R.natDegree) :
    Integrable (fun t : ℝ≥0 ↦ R.eval (t : ℝ)) σ ∧
      ∫ t : ℝ≥0, R.eval (t : ℝ) ∂σ = ∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k * s k := by
  have hm := hasMomentsUpTo1D_iff.mp hmom
  have hterm : ∀ k ∈ Finset.range (R.natDegree + 1),
      Integrable (fun t : ℝ≥0 ↦ R.coeff k * (t : ℝ) ^ k) σ ∧
      ∫ t : ℝ≥0, R.coeff k * (t : ℝ) ^ k ∂σ = R.coeff k * s k := fun k hk ↦ by
    have hkle : k ≤ R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨(hm k hkle).1.const_mul _, ?_⟩
    rw [integral_const_mul, (hm k hkle).2]
  have heq : (fun t : ℝ≥0 ↦ R.eval (t : ℝ)) =
      fun t : ℝ≥0 ↦ ∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k * (t : ℝ) ^ k := by
    ext t; exact Polynomial.eval_eq_sum_range (t : ℝ)
  rw [heq]
  exact ⟨integrable_finsetSum _ fun k hk ↦ (hterm k hk).1,
    (integral_finsetSum _ fun k hk ↦ (hterm k hk).1).trans
      (Finset.sum_congr rfl fun k hk ↦ (hterm k hk).2)⟩

private lemma poly_eq_zero_of_isLittleO_one {α : Type*} {ℱ : Filter α} [ℱ.NeBot] {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) {R : ℝ[X]}
    (hR : (fun x ↦ Polynomial.aeval (w x) R) =o[ℱ] (fun _ ↦ (1 : ℂ))) : R = 0 := by
  by_contra hne
  let d := R.natDegree
  have hlc : (R.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
  have hpos : 0 < ‖(R.leadingCoeff : ℂ)‖ / 3 := by positivity
  have hrest : (fun x ↦ ∑ k ∈ Finset.range d, (R.coeff k : ℂ) * w x ^ k) =o[ℱ]
      (fun x ↦ w x ^ d) := by
    rcases d with _ | d'
    · simp
    · refine IsLittleO.fun_sum fun k hk ↦ ?_
      have hklt : k < d' + 1 := Finset.mem_range.mp hk
      rw [isLittleO_iff]
      intro ε hε
      filter_upwards [hw.eventually (eventually_ge_atTop (max 1 ((|R.coeff k| + 1) / ε)))]
        with x hx
      have hx1 : 1 ≤ ‖w x‖ := le_trans (le_max_left _ _) hx
      have hxb : (|R.coeff k| + 1) / ε ≤ ‖w x‖ := le_trans (le_max_right _ _) hx
      have hpow : ‖w x‖ ^ (k + 1) ≤ ‖w x‖ ^ (d' + 1) := pow_le_pow_right₀ hx1 hklt
      have h1 : |R.coeff k| ≤ ε * ‖w x‖ := by
        have := (div_le_iff₀ hε).mp hxb; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow]
      calc
        |R.coeff k| * ‖w x‖ ^ k ≤ (ε * ‖w x‖) * ‖w x‖ ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) k)
        _ = ε * ‖w x‖ ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ ε * ‖w x‖ ^ (d' + 1) := mul_le_mul_of_nonneg_left hpow hε.le
  obtain ⟨x, hxR, hxr, hx1⟩ := ((hR.bound hpos).and
    ((hrest.bound hpos).and (hw.eventually (eventually_ge_atTop (1 : ℝ))))).exists
  have hsplit : Polynomial.aeval (w x) R =
      (R.leadingCoeff : ℂ) * w x ^ d + ∑ k ∈ Finset.range d, (R.coeff k : ℂ) * w x ^ k := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
    congr 1
  have hpow1 : 1 ≤ ‖w x‖ ^ d := one_le_pow₀ hx1
  have htri : ‖(R.leadingCoeff : ℂ)‖ * ‖w x‖ ^ d ≤
      ‖Polynomial.aeval (w x) R‖ + ‖∑ k ∈ Finset.range d, (R.coeff k : ℂ) * w x ^ k‖ := by
    rw [hsplit]
    have h1 := norm_sub_le ((R.leadingCoeff : ℂ) * w x ^ d +
      ∑ k ∈ Finset.range d, (R.coeff k : ℂ) * w x ^ k)
      (∑ k ∈ Finset.range d, (R.coeff k : ℂ) * w x ^ k)
    simpa [norm_mul, norm_pow, add_sub_cancel_right] using h1
  have hR_le : ‖Polynomial.aeval (w x) R‖ ≤ (‖(R.leadingCoeff : ℂ)‖ / 3) * ‖w x‖ ^ d := by
    have hxR' : ‖Polynomial.aeval (w x) R‖ ≤ ‖(R.leadingCoeff : ℂ)‖ / 3 := by simpa using hxR
    exact hxR'.trans (le_mul_of_one_le_right (by positivity) hpow1)
  have hr_le : ‖∑ k ∈ Finset.range d, (R.coeff k : ℂ) * w x ^ k‖ ≤
      (‖(R.leadingCoeff : ℂ)‖ / 3) * ‖w x‖ ^ d := by
    simpa [norm_pow] using hxr
  have hlc_pos : 0 < ‖(R.leadingCoeff : ℂ)‖ := norm_pos_iff.mpr hlc
  have : 0 < ‖(R.leadingCoeff : ℂ)‖ * ‖w x‖ ^ d := mul_pos hlc_pos (by linarith)
  linarith

private lemma aeval_poly_isBigO_pow {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (P : ℝ[X]) :
    (fun x ↦ Polynomial.aeval (w x) P) =O[ℱ] (fun x ↦ w x ^ P.natDegree) := by
  refine IsBigO.of_bound (∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r|) ?_
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with x hx1
  rw [Polynomial.aeval_eq_sum_range, norm_pow]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hrle : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [norm_smul, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hrle) (abs_nonneg _)

theorem rational_invPowerAsymptotic_identities {s : ℕ → ℝ} {M : ℕ} {P Q : ℝ[X]}
    (hP1 : 1 ≤ P.natDegree) (hdM : P.natDegree ≤ M + 1)
    (hF : HasInvPowerAsymptotic (nontangentialFilter (Real.pi / 4)) id s M
      (fun z ↦ Polynomial.aeval z Q / Polynomial.aeval z P)) :
    (∀ (σ : Measure ℝ≥0) [IsFiniteMeasure σ], HasMomentsUpTo1D σ s (P.natDegree - 1) →
      ∀ y : ℝ, Q.eval y = -∫ t : ℝ≥0, (polyDivDiff P y).eval (t : ℝ) ∂σ) ∧
    (P.natDegree ≤ M → ∀ k ≤ M - P.natDegree,
      ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * s (k + r) = 0) := by
  let ℱ := nontangentialFilter (Real.pi / 4)
  have hpi0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpipi : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have : ℱ.NeBot := nontangentialFilter_neBot hpi0 hpipi
  have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := tendsto_norm_nontangentialFilter (Real.pi / 4)
  let d := P.natDegree
  let A : ℝ[X] := -∑ r ∈ Finset.range (d + 1), Polynomial.C (P.coeff r) *
    ∑ j ∈ Finset.range r, Polynomial.C (s j) * Polynomial.X ^ (r - 1 - j)
  let c : ℕ → ℝ := fun k ↦ ∑ r ∈ Finset.range (d + 1), P.coeff r * s (k + r)
  have hPne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP1
  have hP_ev_ne : ∀ᶠ z in ℱ, Polynomial.aeval z P ≠ 0 := by
    have hlc : (P.leadingCoeff : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPne)
    have hrest : (fun z ↦ ∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k) =o[ℱ]
        (fun z ↦ z ^ d) := by
      obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hP1
      rw [show d = d' + 1 by omega]
      refine IsLittleO.fun_sum fun k hk ↦ ?_
      have hklt : k < d' + 1 := Finset.mem_range.mp hk
      rw [isLittleO_iff]
      intro ε hε
      filter_upwards [hw.eventually (eventually_ge_atTop (max 1 ((|P.coeff k| + 1) / ε)))]
        with z hz
      have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
      have hzb : (|P.coeff k| + 1) / ε ≤ ‖z‖ := le_trans (le_max_right _ _) hz
      have h1 : |P.coeff k| ≤ ε * ‖z‖ := by have := (div_le_iff₀ hε).mp hzb; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow]
      calc
        |P.coeff k| * ‖z‖ ^ k ≤ (ε * ‖z‖) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) k)
        _ = ε * ‖z‖ ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ ε * ‖z‖ ^ (d' + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hklt) hε.le
    filter_upwards [hrest.bound (half_pos (norm_pos_iff.mpr hlc)),
      hw.eventually (eventually_ge_atTop (1 : ℝ))] with z hzr hz1 h0
    have hsplit : Polynomial.aeval z P =
        (P.leadingCoeff : ℂ) * z ^ d + ∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      congr 1
    have hlead : (P.leadingCoeff : ℂ) * z ^ d =
        -(∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k) :=
      eq_neg_of_add_eq_zero_left (hsplit.symm.trans h0)
    have hnorm : ‖(P.leadingCoeff : ℂ)‖ * ‖z‖ ^ d =
        ‖∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k‖ := by
      rw [← norm_pow, ← norm_mul, hlead, norm_neg]
    have hzr' : ‖∑ k ∈ Finset.range d, (P.coeff k : ℂ) * z ^ k‖ ≤
        (‖(P.leadingCoeff : ℂ)‖ / 2) * ‖z‖ ^ d := by simpa [norm_pow] using hzr
    have hpow : 0 < ‖z‖ ^ d := pow_pos (by linarith) d
    have hlc_pos : 0 < ‖(P.leadingCoeff : ℂ)‖ := norm_pos_iff.mpr hlc
    nlinarith
  have hP_mul :
      (fun z ↦ Polynomial.aeval z Q - Polynomial.aeval z P * invPowerPartialSum s M z) =o[ℱ]
        (fun z ↦ 1 / z ^ (M + 1 - d)) := by
    have hbase := (aeval_poly_isBigO_pow hw P).mul_isLittleO (hasInvPowerAsymptotic_iff.mp hF)
    refine hbase.congr' ?_ ?_
    · filter_upwards [hP_ev_ne] with z hz
      simp only [id_eq]
      rw [mul_sub, mul_div_cancel₀ _ hz]
    · filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with z hz1
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; linarith
      dsimp only [id]
      rw [mul_one_div, div_eq_div_iff (pow_ne_zero _ hz0) (pow_ne_zero _ hz0), one_mul,
        ← pow_add, show d + (M + 1 - d) = M + 1 by omega]
  have hprod_id : ∀ z : ℂ, z ≠ 0 →
      Polynomial.aeval z P * invPowerPartialSum s M z =
        Polynomial.aeval z A -
          ∑ k ∈ Finset.range (M + 1 - d), (c k : ℂ) / z ^ (k + 1) -
          ∑ r ∈ Finset.range (d + 1),
            ∑ j ∈ Finset.Ico (r + (M + 1 - d)) (M + 1),
              (P.coeff r * s j : ℂ) * z ^ r / z ^ (j + 1) := by
    intro z hz0
    rw [Polynomial.aeval_eq_sum_range, invPowerPartialSum_def, mul_neg, Finset.sum_mul]
    have hsplit : ∀ r ∈ Finset.range (d + 1),
        (∑ j ∈ Finset.range (M + 1), (P.coeff r * s j : ℂ) * z ^ r / z ^ (j + 1)) =
          (∑ j ∈ Finset.range r, (P.coeff r * s j : ℂ) * z ^ (r - 1 - j)) +
          (∑ k ∈ Finset.range (M + 1 - d), (P.coeff r * s (k + r) : ℂ) / z ^ (k + 1)) +
          (∑ j ∈ Finset.Ico (r + (M + 1 - d)) (M + 1),
            (P.coeff r * s j : ℂ) * z ^ r / z ^ (j + 1)) := by
      intro r hr
      have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hle1 : r ≤ r + (M + 1 - d) := Nat.le_add_right _ _
      have hle2 : r + (M + 1 - d) ≤ M + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle2, ← Finset.sum_range_add_sum_Ico _ hle1]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j < r := Finset.mem_range.mp hj
        rw [div_eq_iff (pow_ne_zero _ hz0), mul_assoc, mul_assoc, ← pow_add,
          show r - 1 - j + (j + 1) = r by omega]; ring
      · refine Finset.sum_bij (fun j _ ↦ j - r) ?_ ?_ ?_ ?_
        · intro j hj
          obtain ⟨_, h2⟩ := Finset.mem_Ico.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_Ico.mp hj₁).1
          have h2 := (Finset.mem_Ico.mp hj₂).1
          omega
        · intro k hk
          have hklt := Finset.mem_range.mp hk
          exact ⟨k + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have h1 := (Finset.mem_Ico.mp hj).1
          rw [show j - r + r = j by omega,
            div_eq_div_iff (pow_ne_zero _ hz0) (pow_ne_zero _ hz0), mul_assoc, ← pow_add,
            show r + (j - r + 1) = j + 1 by omega]
    have hsum_A : Polynomial.aeval z A =
        -∑ r ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range r, (P.coeff r * s j : ℂ) * z ^ (r - 1 - j) := by
      dsimp only [A]
      rw [map_neg, map_sum]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_assoc]
    have hsum_c : ∑ k ∈ Finset.range (M + 1 - d), (c k : ℂ) / z ^ (k + 1) =
        ∑ r ∈ Finset.range (d + 1),
          ∑ k ∈ Finset.range (M + 1 - d), (P.coeff r * s (k + r) : ℂ) / z ^ (k + 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c]; rw [ofReal_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [ofReal_mul]
    have hprod_raw : ∑ r ∈ Finset.range (d + 1), (P.coeff r • z ^ r) *
          ∑ j ∈ Finset.range (M + 1), (s j : ℂ) / z ^ (j + 1) =
        ∑ r ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (M + 1), (P.coeff r * s j : ℂ) * z ^ r / z ^ (j + 1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Complex.coe_algebraMap]; ring
    rw [hprod_raw, Finset.sum_congr rfl hsplit]
    calc
      -(∑ r ∈ Finset.range (d + 1),
          ((∑ j ∈ Finset.range r, (P.coeff r * s j : ℂ) * z ^ (r - 1 - j)) +
           (∑ k ∈ Finset.range (M + 1 - d), (P.coeff r * s (k + r) : ℂ) / z ^ (k + 1)) +
           (∑ j ∈ Finset.Ico (r + (M + 1 - d)) (M + 1),
             (P.coeff r * s j : ℂ) * z ^ r / z ^ (j + 1))))
        = -((∑ r ∈ Finset.range (d + 1),
              ∑ j ∈ Finset.range r, (P.coeff r * s j : ℂ) * z ^ (r - 1 - j)) +
            (∑ r ∈ Finset.range (d + 1),
              ∑ k ∈ Finset.range (M + 1 - d), (P.coeff r * s (k + r) : ℂ) / z ^ (k + 1)) +
            (∑ r ∈ Finset.range (d + 1),
              ∑ j ∈ Finset.Ico (r + (M + 1 - d)) (M + 1),
                (P.coeff r * s j : ℂ) * z ^ r / z ^ (j + 1))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = Polynomial.aeval z A -
            ∑ k ∈ Finset.range (M + 1 - d), (c k : ℂ) / z ^ (k + 1) -
            ∑ r ∈ Finset.range (d + 1),
              ∑ j ∈ Finset.Ico (r + (M + 1 - d)) (M + 1),
                (P.coeff r * s j : ℂ) * z ^ r / z ^ (j + 1) := by
          rw [hsum_A, hsum_c]; ring
  have htail_o : (fun z : ℂ ↦ ∑ r ∈ Finset.range (d + 1),
      ∑ j ∈ Finset.Ico (r + (M + 1 - d)) (M + 1),
        (P.coeff r * s j : ℂ) * z ^ r / z ^ (j + 1)) =o[ℱ]
      (fun z ↦ 1 / z ^ (M + 1 - d)) := by
    refine IsLittleO.fun_sum fun r hr ↦ IsLittleO.fun_sum fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hd_pow : M + 1 - d + 1 ≤ j + 1 - r := by omega
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [hw.eventually (eventually_ge_atTop (max 1 ((|P.coeff r * s j| + 1) / ε)))]
      with z hz
    have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hzb : (|P.coeff r * s j| + 1) / ε ≤ ‖z‖ := le_trans (le_max_right _ _) hz
    have hcoeff : |P.coeff r * s j| ≤ ε * ‖z‖ := by have := (div_le_iff₀ hε).mp hzb; linarith
    rw [← ofReal_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow,
      norm_div, norm_one, norm_pow]
    have hfrac : ‖z‖ ^ r / ‖z‖ ^ (j + 1) = 1 / (‖z‖ * ‖z‖ ^ (j - r)) := by
      have hjn : j + 1 = r + 1 + (j - r) := by omega
      rw [hjn, pow_add, pow_add, pow_one]; field_simp [show ‖z‖ ≠ 0 by linarith]
    have hdiff_pow : ‖z‖ ^ (M + 1 - d) ≤ ‖z‖ ^ (j - r) :=
      pow_le_pow_right₀ hz1 (by omega)
    rw [mul_div_assoc, hfrac, mul_one_div]
    have hpos_z : 0 < ‖z‖ := by linarith
    have hpos_den : 0 < ‖z‖ * ‖z‖ ^ (j - r) := mul_pos hpos_z (pow_pos hpos_z _)
    rw [div_le_iff₀ hpos_den]
    calc
      |P.coeff r * s j| ≤ ε * ‖z‖ := hcoeff
      _ = ε * (1 / ‖z‖ ^ (M + 1 - d)) * (‖z‖ * ‖z‖ ^ (M + 1 - d)) := by
        field_simp [show ‖z‖ ^ (M + 1 - d) ≠ 0 by positivity]
      _ ≤ ε * (1 / ‖z‖ ^ (M + 1 - d)) * (‖z‖ * ‖z‖ ^ (j - r)) := by gcongr
  have hmid : (fun z ↦ Polynomial.aeval z (Q - A) +
      ∑ k ∈ Finset.range (M + 1 - d), (c k : ℂ) / z ^ (k + 1)) =o[ℱ]
      (fun z ↦ 1 / z ^ (M + 1 - d)) := by
    refine (hP_mul.sub htail_o).congr' ?_ EventuallyEq.rfl
    filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with z hz1
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; linarith
    rw [map_sub, hprod_id z hz0]; ring
  have h1_bigO : (fun z ↦ 1 / z ^ (M + 1 - d)) =O[ℱ] (fun _ : ℂ ↦ (1 : ℂ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ))] with z hz1
    simp only [norm_div, norm_one, norm_pow, one_mul]
    exact div_le_one_of_le₀ (one_le_pow₀ hz1) (by positivity)
  have hsum_o1 : (fun z ↦ ∑ k ∈ Finset.range (M + 1 - d), (c k : ℂ) / z ^ (k + 1)) =o[ℱ]
      (fun _ ↦ (1 : ℂ)) := by
    refine IsLittleO.fun_sum fun k _ ↦ ?_
    rw [isLittleO_one_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hpow0 : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹ ^ (k + 1)) ℱ (𝓝 (0 ^ (k + 1))) :=
      (tendsto_inv_atTop_zero.comp hw).pow (k + 1)
    rw [zero_pow (Nat.succ_ne_zero k)] at hpow0
    have h0 : Tendsto (fun z : ℂ ↦ |c k| * ‖z‖⁻¹ ^ (k + 1)) ℱ (𝓝 0) := by
      simpa using hpow0.const_mul |c k|
    exact h0.congr fun z ↦ by simp [div_eq_mul_inv, inv_pow]
  have hQA_o1 : (fun z ↦ Polynomial.aeval z (Q - A)) =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
    ((hmid.trans_isBigO h1_bigO).sub hsum_o1).congr_left fun z ↦ by ring
  have hQA : Q = A := sub_eq_zero.mp (poly_eq_zero_of_isLittleO_one hw hQA_o1)
  refine ⟨?_, ?_⟩
  · intro σ _ hmom y
    rw [hQA]
    have hm := hasMomentsUpTo1D_iff.mp hmom
    have hevA : A.eval y = -∑ r ∈ Finset.range (d + 1),
        P.coeff r * ∑ j ∈ Finset.range r, s j * y ^ (r - 1 - j) := by
      dsimp only [A]
      rw [Polynomial.eval_neg, show ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
        (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y from
        fun s f ↦ map_sum (Polynomial.evalRingHom y) f s]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        show ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
          (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y from
          fun s f ↦ map_sum (Polynomial.evalRingHom y) f s]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hevInt : ∫ t : ℝ≥0, (polyDivDiff P y).eval (t : ℝ) ∂σ =
        ∑ r ∈ Finset.range (d + 1),
          P.coeff r * ∑ j ∈ Finset.range r, s j * y ^ (r - 1 - j) := by
      rw [polyDivDiff_def]
      have hint_r : ∀ r ∈ Finset.range (d + 1),
          Integrable (fun t : ℝ≥0 ↦ (Polynomial.C (P.coeff r) *
            ∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval (t : ℝ))
            σ ∧
          ∫ t : ℝ≥0, (Polynomial.C (P.coeff r) *
            ∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval (t : ℝ)
            ∂σ = P.coeff r * ∑ j ∈ Finset.range r, s j * y ^ (r - 1 - j) := fun r hr ↦ by
        have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hint_j : ∀ j ∈ Finset.range r,
            Integrable (fun t : ℝ≥0 ↦ y ^ j * (t : ℝ) ^ (r - 1 - j)) σ ∧
            ∫ t : ℝ≥0, y ^ j * (t : ℝ) ^ (r - 1 - j) ∂σ = y ^ j * s (r - 1 - j) := fun j hj ↦ by
          have hjr : j < r := Finset.mem_range.mp hj
          refine ⟨(hm (r - 1 - j) (by omega)).1.const_mul _, ?_⟩
          rw [integral_const_mul, (hm (r - 1 - j) (by omega)).2]
        have hev_term : ∀ t : ℝ≥0,
            (Polynomial.C (P.coeff r) * ∑ j ∈ Finset.range r,
              Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval (t : ℝ) =
            P.coeff r * ∑ j ∈ Finset.range r, y ^ j * (t : ℝ) ^ (r - 1 - j) := fun t ↦ by
          rw [Polynomial.eval_mul, Polynomial.eval_C,
            show ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
              (∑ i ∈ s, f i).eval (t : ℝ) = ∑ i ∈ s, (f i).eval (t : ℝ) from
              fun s f ↦ map_sum (Polynomial.evalRingHom (t : ℝ)) f s]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp
        have hstep1 : Integrable (fun t : ℝ≥0 ↦
            P.coeff r * ∑ j ∈ Finset.range r, y ^ j * (t : ℝ) ^ (r - 1 - j)) σ :=
          (integrable_finsetSum _ fun j hj ↦ (hint_j j hj).1).const_mul _
        refine ⟨hstep1.congr (Eventually.of_forall fun t ↦ (hev_term t).symm), ?_⟩
        simp_rw [hev_term]
        rw [integral_const_mul, integral_finsetSum _ fun j hj ↦ (hint_j j hj).1]
        congr 1
        have hsum_j : ∑ j ∈ Finset.range r, ∫ t : ℝ≥0, y ^ j * (t : ℝ) ^ (r - 1 - j) ∂σ =
            ∑ j ∈ Finset.range r, y ^ j * s (r - 1 - j) :=
          Finset.sum_congr rfl fun j hj ↦ (hint_j j hj).2
        rw [hsum_j, ← Finset.sum_range_reflect (fun j ↦ s j * y ^ (r - 1 - j)) r]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j < r := Finset.mem_range.mp hj
        rw [show r - 1 - (r - 1 - j) = j by omega]; ring
      have hev_full : (fun t : ℝ≥0 ↦ (∑ r ∈ Finset.range (d + 1), Polynomial.C (P.coeff r) *
          ∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval (t : ℝ)) =
          fun t : ℝ≥0 ↦ ∑ r ∈ Finset.range (d + 1), (Polynomial.C (P.coeff r) *
            ∑ j ∈ Finset.range r, Polynomial.C (y ^ j) * Polynomial.X ^ (r - 1 - j)).eval
            (t : ℝ) := by
        ext t; exact map_sum (Polynomial.evalRingHom (t : ℝ)) _ _
      rw [hev_full, integral_finsetSum _ fun r hr ↦ (hint_r r hr).1]
      exact Finset.sum_congr rfl fun r hr ↦ (hint_r r hr).2
    rw [hevA, hevInt]
  · intro hdM' k hk
    have hck : HasInvPowerAsymptotic ℱ id c (M - d) (fun _ ↦ (0 : ℂ)) := by
      rw [hasInvPowerAsymptotic_iff]
      have heq_sub : M + 1 - d = M - d + 1 := by omega
      have hzero_asymp : (fun z : ℂ ↦ 0 - invPowerPartialSum c (M - d) z) =o[ℱ]
          (fun z ↦ 1 / z ^ (M - d + 1)) := by
        refine hmid.congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
        · dsimp only
          rw [hQA, sub_self, map_zero, zero_add, invPowerPartialSum_def, heq_sub]; ring
        · dsimp only; rw [heq_sub]
      simpa using hzero_asymp
    have h0_asymp : HasInvPowerAsymptotic ℱ id (fun _ ↦ (0 : ℝ)) (M - d) (fun _ ↦ (0 : ℂ)) := by
      rw [hasInvPowerAsymptotic_iff]
      simp [invPowerPartialSum_def]
    exact hck.unique_moments h0_asymp hw k hk

theorem integral_mul_eq_zero_of_orthog {σ : Measure ℝ≥0} {s : ℕ → ℝ}
    {P R : ℝ[X]} {M : ℕ} (hmom : HasMomentsUpTo1D σ s M) (hPR : R.natDegree + P.natDegree ≤ M)
    (horth : ∀ k ≤ M - P.natDegree,
      ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * s (k + r) = 0) :
    ∫ t : ℝ≥0, R.eval (t : ℝ) * P.eval (t : ℝ) ∂σ = 0 := by
  have hm := hasMomentsUpTo1D_iff.mp hmom
  have hint_term : ∀ k ∈ Finset.range (R.natDegree + 1),
      Integrable (fun t : ℝ≥0 ↦ (R.coeff k * (t : ℝ) ^ k) * P.eval (t : ℝ)) σ ∧
      ∫ t : ℝ≥0, (R.coeff k * (t : ℝ) ^ k) * P.eval (t : ℝ) ∂σ = 0 := fun k hk ↦ by
    have hkle : k ≤ R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hint_r : ∀ r ∈ Finset.range (P.natDegree + 1),
        Integrable (fun t : ℝ≥0 ↦ (R.coeff k * P.coeff r) * (t : ℝ) ^ (k + r)) σ ∧
        ∫ t : ℝ≥0, (R.coeff k * P.coeff r) * (t : ℝ) ^ (k + r) ∂σ =
          R.coeff k * (P.coeff r * s (k + r)) := fun r hr ↦ by
      have hrle : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine ⟨(hm (k + r) (by omega)).1.const_mul _, ?_⟩
      rw [integral_const_mul, (hm (k + r) (by omega)).2]; ring
    have heq_t : (fun t : ℝ≥0 ↦ (R.coeff k * (t : ℝ) ^ k) * P.eval (t : ℝ)) =
        fun t : ℝ≥0 ↦ ∑ r ∈ Finset.range (P.natDegree + 1),
          (R.coeff k * P.coeff r) * (t : ℝ) ^ (k + r) := by
      ext t; rw [Polynomial.eval_eq_sum_range (t : ℝ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add]; ring
    rw [heq_t]
    refine ⟨integrable_finsetSum _ fun r hr ↦ (hint_r r hr).1, ?_⟩
    rw [integral_finsetSum _ fun r hr ↦ (hint_r r hr).1,
      Finset.sum_congr rfl fun r hr ↦ (hint_r r hr).2, ← Finset.mul_sum,
      horth k (by omega), mul_zero]
  have heq : (fun t : ℝ≥0 ↦ R.eval (t : ℝ) * P.eval (t : ℝ)) =
      fun t : ℝ≥0 ↦ ∑ k ∈ Finset.range (R.natDegree + 1),
        (R.coeff k * (t : ℝ) ^ k) * P.eval (t : ℝ) := by
    ext t; rw [Polynomial.eval_eq_sum_range (t : ℝ), Finset.sum_mul]
  rw [heq, integral_finsetSum _ fun k hk ↦ (hint_term k hk).1]
  exact Finset.sum_eq_zero fun k hk ↦ (hint_term k hk).2

private lemma jPoly_natDegree {a : ℕ → Polynomial ℝ} {b : ℕ → ℝ}
    (ha : ∀ i, (a i).Monic ∧ (a i).natDegree = 1) (i : ℕ) :
    ((jPolyP a b i).Monic ∧ (jPolyP a b i).natDegree = i) ∧
      (jPolyQ a b i).natDegree ≤ i - 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | k
    · simp
    · simp [(ha 0).1, (ha 0).2]
    · obtain ⟨⟨hP1_m, hP1_d⟩, hQ1_d⟩ := ih (k + 1) (by omega)
      obtain ⟨⟨hP0_m, hP0_d⟩, hQ0_d⟩ := ih k (by omega)
      have hlead_P : (a (k + 1) * jPolyP a b (k + 1)).Monic := (ha (k + 1)).1.mul hP1_m
      have hdeg_P1 : (a (k + 1) * jPolyP a b (k + 1)).natDegree = k + 2 := by
        rw [((ha (k + 1)).1.natDegree_mul hP1_m), (ha (k + 1)).2, hP1_d]; ring
      have hdeg_P0 : (Polynomial.C (b (k + 1)) * jPolyP a b k).natDegree <
          (a (k + 1) * jPolyP a b (k + 1)).natDegree := by
        rw [hdeg_P1]; exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega)
      have hP2_m : (jPolyP a b (k + 2)).Monic := by
        rw [jPolyP_succ_succ]; exact hlead_P.sub_of_left (Polynomial.degree_lt_degree hdeg_P0)
      have hP2_d : (jPolyP a b (k + 2)).natDegree = k + 2 := by
        rw [jPolyP_succ_succ, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_P0, hdeg_P1]
      have hQ2_d : (jPolyQ a b (k + 2)).natDegree ≤ k + 1 := by
        rw [jPolyQ_succ_succ]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_mul_le).trans (by rw [(ha (k + 1)).2]; omega)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
      exact ⟨⟨hP2_m, hP2_d⟩, hQ2_d⟩

/-- Exact degree bounds for constant-atom Stieltjes polynomials `P_k^+, Q_k^+`. -/
theorem stieltjesPlus_const_natDegree {mConst lConst : ℕ → ℝ}
    (hml : ∀ j ≥ 1, mConst j ≠ 0 ∧ lConst j ≠ 0) :
    let m := fun j ↦ Polynomial.C (mConst j)
    let l := fun j ↦ Polynomial.C (lConst j)
    (∀ N, (stieltjesPPlus m l (2 * N)).natDegree = N ∧
      stieltjesPPlus m l (2 * N) ≠ 0 ∧
      (N ≥ 1 → (stieltjesQPlus m l (2 * N)).natDegree < N)) ∧
    (∀ N ≥ 1, (stieltjesPPlus m l (2 * N - 1)).natDegree = N ∧
      stieltjesPPlus m l (2 * N - 1) ≠ 0 ∧
      (stieltjesQPlus m l (2 * N - 1)).natDegree < N) := by
  intro m l
  have ha : ∀ i, (contractedJA mConst lConst i).Monic ∧
      (contractedJA mConst lConst i).natDegree = 1 := fun i ↦ by
    cases i with
    | zero =>
      rw [contractedJA_zero]; exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩
    | succ k =>
      rw [contractedJA_succ]; exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩
  have hev : ∀ N, (stieltjesPPlus m l (2 * N)).natDegree = N ∧
      stieltjesPPlus m l (2 * N) ≠ 0 ∧
      (N ≥ 1 → (stieltjesQPlus m l (2 * N)).natDegree < N) := fun N ↦ by
    have hs := contractionScale_ne_zero hml N
    have hP_eq := jPolyP_contracted_eq_scale_mul_stieltjesPPlus hml N
    have hQ_eq := jPolyQ_contracted_eq_scale_mul_stieltjesQPlus hml N
    obtain ⟨⟨hPm, hPd⟩, hQd⟩ := jPoly_natDegree (b := contractedJB mConst lConst) ha N
    have hPne : stieltjesPPlus m l (2 * N) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hP_eq
      exact hPm.ne_zero hP_eq
    have hPdeg : (stieltjesPPlus m l (2 * N)).natDegree = N := by
      have h1 := congrArg Polynomial.natDegree hP_eq
      rw [Polynomial.natDegree_C_mul hs] at h1
      exact h1.symm.trans hPd
    refine ⟨hPdeg, hPne, fun hN ↦ ?_⟩
    by_cases hQ0 : stieltjesQPlus m l (2 * N) = 0
    · rw [hQ0, Polynomial.natDegree_zero]; omega
    · have h1 := congrArg Polynomial.natDegree hQ_eq
      rw [Polynomial.natDegree_C_mul hs] at h1
      rw [← h1]; omega
  refine ⟨hev, fun N hN ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero =>
    have h1 : 2 * (0 + 1) - 1 = 1 := rfl
    rw [h1, stieltjesPPlus_one, stieltjesQPlus_one]
    have hm1 : mConst 1 ≠ 0 := (hml 1 le_rfl).1
    have hne : -Polynomial.X * m 1 ≠ 0 := by
      dsimp only [m]
      rw [neg_mul, neg_ne_zero]
      exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr hm1)
    have hdeg : (-Polynomial.X * m 1).natDegree = 1 := by
      dsimp only [m]
      rw [neg_mul, Polynomial.natDegree_neg, mul_comm, Polynomial.natDegree_C_mul hm1,
        Polynomial.natDegree_X]
    exact ⟨hdeg, hne, by simp⟩
  | succ k ih =>
    obtain ⟨ihPd, ihPne, ihQd⟩ := ih (by omega)
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega, stieltjesPPlus_odd_succ,
      stieltjesQPlus_odd_succ]
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1] at ihPd ihPne ihQd
    have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h2]
    obtain ⟨hPev_d, hPev_ne, _⟩ := hev (k + 1)
    have hm2 : mConst (k + 2) ≠ 0 := (hml (k + 2) (by omega)).1
    have hm2_eq : m (k + 2) = Polynomial.C (mConst (k + 2)) := rfl
    have hm2_ne : m (k + 2) * stieltjesPPlus m l (2 * (k + 1)) ≠ 0 := by
      rw [hm2_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hm2) hPev_ne
    have hdeg_term : (Polynomial.X * m (k + 2) *
        stieltjesPPlus m l (2 * (k + 1))).natDegree = k + 2 := by
      rw [mul_assoc, Polynomial.natDegree_X_mul hm2_ne, hm2_eq,
        Polynomial.natDegree_C_mul hm2, hPev_d]
    have hlt_deg : (stieltjesPPlus m l (2 * k + 1)).natDegree <
        (Polynomial.X * m (k + 2) * stieltjesPPlus m l (2 * (k + 1))).natDegree := by
      rw [ihPd, hdeg_term]; omega
    have hPd : (stieltjesPPlus m l (2 * k + 1) -
        Polynomial.X * m (k + 2) * stieltjesPPlus m l (2 * (k + 1))).natDegree = k + 2 := by
      rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt_deg, hdeg_term]
    have hPne : stieltjesPPlus m l (2 * k + 1) -
        Polynomial.X * m (k + 2) * stieltjesPPlus m l (2 * (k + 1)) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hPd; omega
    have hQd : (stieltjesQPlus m l (2 * k + 1) -
        Polynomial.X * m (k + 2) * stieltjesQPlus m l (2 * (k + 1))).natDegree < k + 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (ihQd.trans (by omega)) ?_)
      have hQev_d := (hev (k + 1)).2.2 (Nat.succ_pos k)
      have hX_le : (Polynomial.X * m (k + 2)).natDegree ≤ 1 := by
        rw [hm2_eq]; exact Polynomial.natDegree_mul_le.trans (by simp)
      exact Polynomial.natDegree_mul_le.trans_lt (by omega)
    exact ⟨hPd, hPne, hQd⟩

end PolyOrthogIdentities

end Papers.arxiv_2501_05853

end
end
