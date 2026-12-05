module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas,
   "Increasing delay as a strategy to prove stability", arXiv:2505.11372v2,
   https://arxiv.org/abs/2505.11372, DOI: https://doi.org/10.1080/10236198.2025.2508263.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.DiscreteStability.Basic

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Stein-Lyapunov Cone Instability and Hyperbolic Local Stability Equivalence

This module develops spectral cone instability for discrete-time dynamical systems on `Fin d → ℝ`
in Lean under standard Lean axioms, supporting Section 4 (Theorem 4.1) and Section 5 of
Ziyad AlSharawi and Jose S. Cánovas, *Increasing delay as a strategy to prove stability*
(`arXiv:2505.11372v2`):

1. **Stein quadratic cone construction**: given a real matrix `A` with a complex eigenvalue
   `‖μ‖ > 1`, splits `A.charpoly = ps * pu` into `‖z‖ ≤ 1` and `1 < ‖z‖` factors, constructs
   complementary spectral projections `P, Qp` and Schur-stable rescaled operators `Bs, Bu`, and
   derives an expanding unstable Stein cone `(ns, nu)`.
2. **Lyapunov instability and hyperbolic LAS equivalence**: proves that any fixed point `p` of a
   differentiable map `G` with an eigenvalue `1 < ‖μ‖` fails discrete-time Lyapunov stability
   (`not_isDiscreteLyapunovStable_of_exists_norm_gt_one`), yielding exact equivalence between
   topological LAS and spectral attraction at hyperbolic fixed points
   (`isDiscreteLocallyLAS_iff_isDiscreteAttractingPt_of_hyperbolic`).
3. **Non-global-attractivity of spectrally unstable open `C¹` maps**: combines the Stein cone
   difference estimate (via the mean-value theorem on a convex ball around `p`) with the Baire
   category theorem to prove that a spectrally unstable fixed point of a `C¹` open map on an open
   invariant set `U` cannot be globally attracting on `U`
   (`not_globallyAttracting_of_isOpenMap_of_exists_norm_gt_one`).

## Main declarations

- `Papers.«arxiv-2505.11372».not_isDiscreteLyapunovStable_of_exists_norm_gt_one`,
- `Papers.«arxiv-2505.11372».not_globallyAttracting_of_isOpenMap_of_exists_norm_gt_one`,
- `Papers.«arxiv-2505.11372».isDiscreteLocallyLAS_iff_isDiscreteAttractingPt_of_hyperbolic`.

## Source correspondence

Supports `DelayAndStabilityV4RevisedV2.tex`, Section 4 (Theorem 4.1) and Section 5 instability
counterexamples.
-/

public section

open Filter Topology
open scoped Matrix Polynomial

namespace Papers.arxiv_2505_11372

section ConeInstability

private lemma irreducible_norm_eq_of_aeval_eq_zero {p : ℝ[X]} (hp : Irreducible p) {z w : ℂ}
    (hz : Polynomial.aeval z p = 0) (hw : Polynomial.aeval w p = 0) : ‖z‖ = ‖w‖ := by
  have hdvd {q : ℝ[X]} (hq : ¬ IsUnit q) (hqp : q ∣ p) : Polynomial.aeval w q = 0 := by
    obtain ⟨r, rfl⟩ := hqp
    rw [map_mul] at hw
    exact (mul_eq_zero.mp hw).resolve_right
      (((hp.isUnit_or_isUnit rfl).resolve_left hq).map (Polynomial.aeval w)).ne_zero
  by_cases him : z.im = 0
  · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hwq := hdvd (Polynomial.not_isUnit_X_sub_C _) <| by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← Complex.ofReal_eq_zero,
        ← Complex.coe_algebraMap, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
        Complex.coe_algebraMap, ← hzr, hz]
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap, sub_eq_zero] at hwq
    rw [hwq, hzr, Complex.ofReal_re]
  · have hQ (u : ℂ) : Polynomial.aeval u (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) *
        Polynomial.X + Polynomial.C (‖z‖ ^ 2) : ℝ[X]) = (u - z) * (u - (starRingEnd ℂ) z) := by
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap, Complex.ofReal_ofNat]
      have hsum : (2 : ℂ) * (z.re : ℂ) = z + (starRingEnd ℂ) z := by
        apply Complex.ext <;> simp; ring
      rw [hsum, show (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]]
      ring
    have hunit : ¬ IsUnit (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X +
        Polynomial.C (‖z‖ ^ 2) : ℝ[X]) :=
      fun hu ↦ (hu.map (Polynomial.aeval z)).ne_zero (by rw [hQ, sub_self, zero_mul])
    rcases mul_eq_zero.mp ((hQ w).symm.trans
        (hdvd hunit (Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero p hz him))) with h | h
    · rw [sub_eq_zero.mp h]
    · rw [sub_eq_zero.mp h, Complex.norm_conj]

private lemma exists_isCoprime_mul_eq_norm_le_one (p : ℝ[X]) (hp0 : p ≠ 0) :
    ∃ ps pu : ℝ[X], IsCoprime ps pu ∧ ps * pu = p ∧
      (∀ z : ℂ, Polynomial.aeval z ps = 0 → ‖z‖ ≤ 1) ∧
      (∀ z : ℂ, Polynomial.aeval z pu = 0 → 1 < ‖z‖) := by
  classical
  let S : ℝ[X] → Prop := fun q ↦ ∀ z : ℂ, Polynomial.aeval z q = 0 → ‖z‖ ≤ 1
  let F := UniqueFactorizationMonoid.normalizedFactors p
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp0
  have hroot (s : Multiset ℝ[X]) (z : ℂ) (h : Polynomial.aeval z s.prod = 0) :
      ∃ q ∈ s, Polynomial.aeval z q = 0 := by
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    exact h
  have hs (z : ℂ) (h : Polynomial.aeval z ((F.filter S).prod * (u : ℝ[X])) = 0) : ‖z‖ ≤ 1 := by
    rw [map_mul] at h
    obtain ⟨q, hq, hqz⟩ :=
      hroot _ z ((mul_eq_zero.mp h).resolve_right (u.isUnit.map (Polynomial.aeval z)).ne_zero)
    exact (Multiset.mem_filter.mp hq).2 z hqz
  have hu' (z : ℂ) (h : Polynomial.aeval z (F.filter (¬ S ·)).prod = 0) : 1 < ‖z‖ := by
    obtain ⟨q, hq, hqz⟩ := hroot _ z h
    obtain ⟨hqF, hqS⟩ := Multiset.mem_filter.mp hq
    have hnot : ¬ ∀ w : ℂ, Polynomial.aeval w q = 0 → ‖w‖ ≤ 1 := hqS
    push Not at hnot
    obtain ⟨w, hw, _⟩ := hnot
    rwa [irreducible_norm_eq_of_aeval_eq_zero
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqF) hqz hw]
  refine ⟨(F.filter S).prod * (u : ℝ[X]), (F.filter (¬ S ·)).prod, ?_, ?_, hs, hu'⟩
  · refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦ ?_
    by_cases hz : Polynomial.aeval z ((F.filter S).prod * (u : ℝ[X])) = 0
    · exact .inr fun hz' ↦ (hs z hz).not_gt (hu' z hz')
    · exact .inl hz
  · rw [mul_right_comm, Multiset.prod_filter_mul_prod_filter_not, hu]

private lemma aeval_map_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : ℝ[X])
    {μ : ℂ} {v : Fin d → ℂ} (hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    (Polynomial.aeval A p).map (algebraMap ℝ ℂ) *ᵥ v = (Polynomial.aeval μ p) • v := by
  induction p using Polynomial.induction_on with
  | C r =>
    ext i
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Pi.smul_apply, Complex.coe_algebraMap]
    rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [eq_comm]
  | add p q ihp ihq =>
    rw [map_add (Polynomial.aeval A), show (Polynomial.aeval A p + Polynomial.aeval A q).map
      (algebraMap ℝ ℂ) = (Polynomial.aeval A p).map (algebraMap ℝ ℂ) +
        (Polynomial.aeval A q).map (algebraMap ℝ ℂ) from by ext i j; simp,
      Matrix.add_mulVec, ihp, ihq, map_add (Polynomial.aeval μ), add_smul]
  | monomial n r ih =>
    rw [show Polynomial.C r * Polynomial.X ^ (n + 1) = (Polynomial.C r * Polynomial.X ^ n) *
        Polynomial.X by ring, map_mul (Polynomial.aeval A), Polynomial.aeval_X,
      show (Polynomial.aeval A (Polynomial.C r * Polynomial.X ^ n) * A).map (algebraMap ℝ ℂ) =
        (Polynomial.aeval A (Polynomial.C r * Polynomial.X ^ n)).map (algebraMap ℝ ℂ) *
          A.map (algebraMap ℝ ℂ) from by ext i j; simp [Matrix.mul_apply],
      ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul, mul_comm μ]
    conv_rhs => rw [map_mul, Polynomial.aeval_X]

private lemma isSchurStable_of_aeval_eq_zero {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    {q : ℝ[X]} (hq : Polynomial.aeval B q = 0)
    (hroots : ∀ z : ℂ, Polynomial.aeval z q = 0 → ‖z‖ < 1) : B.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  obtain ⟨v, hv_ne, hBv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hqμ := aeval_map_mulVec B q hBv
  rw [show (Polynomial.aeval B q).map (algebraMap ℝ ℂ) = 0 from by rw [hq]; ext i j; simp,
    Matrix.zero_mulVec] at hqμ
  exact hroots μ ((smul_eq_zero.mp hqμ.symm).resolve_right hv_ne)

private lemma aeval_mul_proj_comp_scale {d : ℕ} {A P B : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsIdempotentElem P) (hAP : Commute A P) {r : ℝ} (hr : r ≠ 0)
    (hB : B = r • (A * P)) (p : ℝ[X]) :
    Polynomial.aeval B (p.comp (Polynomial.C r⁻¹ * Polynomial.X)) * P =
      Polynomial.aeval A p * P := by
  rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    show r⁻¹ • B = A * P from by rw [hB, smul_smul, inv_mul_cancel₀ hr, one_smul]]
  induction p using Polynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one]
  | add p q ihp ihq => simp only [map_add, Matrix.add_mul, ihp, ihq]
  | monomial n c ih =>
    rw [show Polynomial.C c * Polynomial.X ^ (n + 1) = (Polynomial.C c * Polynomial.X ^ n) *
        Polynomial.X by ring, map_mul (Polynomial.aeval (A * P)), Polynomial.aeval_X]
    calc (Polynomial.aeval (A * P) (Polynomial.C c * Polynomial.X ^ n) * (A * P)) * P
        = Polynomial.aeval (A * P) (Polynomial.C c * Polynomial.X ^ n) * (P * A) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc A P P, hP.eq]
            conv_lhs => arg 2; rw [hAP.eq]
      _ = (Polynomial.aeval (A * P) (Polynomial.C c * Polynomial.X ^ n) * P) * A :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (Polynomial.aeval A (Polynomial.C c * Polynomial.X ^ n) * A) * P := by
            rw [ih, Matrix.mul_assoc, ← hAP.eq, ← Matrix.mul_assoc]
      _ = Polynomial.aeval A (Polynomial.C c * Polynomial.X ^ n * Polynomial.X) * P := by
            conv_rhs => rw [map_mul, Polynomial.aeval_X]

private lemma matrix_reverse_annihilate {d : ℕ} {A P B : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsIdempotentElem P) (hAP : Commute A P) (hBAP : B * (A * P) = P)
    (hAPB : (A * P) * B = P) {pu : ℝ[X]} (hpu : Polynomial.aeval A pu * P = 0) :
    Polynomial.aeval B pu.reverse * P = 0 := by
  set N := pu.natDegree
  have hstep : ∀ i ≤ N, B ^ i * (A ^ N * P) = A ^ (N - i) * P := fun i ↦ by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [pow_succ', Matrix.mul_assoc, ih (Nat.le_of_succ_le hi),
        show N - i = N - (i + 1) + 1 by omega, pow_succ', Matrix.mul_assoc, show A *
          (A ^ (N - (i + 1)) * P) = (A * P) * A ^ (N - (i + 1)) by
            rw [Matrix.mul_assoc, (hAP.pow_left _).eq, ← Matrix.mul_assoc],
        ← Matrix.mul_assoc, hBAP, (hAP.pow_left _).eq]
  have hprod0 : (Polynomial.aeval B pu.reverse * P) * (A ^ N * P) = 0 := by
    rw [Matrix.mul_assoc, show P * (A ^ N * P) = A ^ N * P by
      rw [← Matrix.mul_assoc, ← (hAP.pow_left N).eq, Matrix.mul_assoc, hP.eq]]
    conv_lhs => rw [pu.reverse.as_sum_range' (N + 1) (Nat.lt_succ_of_le pu.reverse_natDegree_le),
      map_sum, Finset.sum_mul]
    have hm (X : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (c : ℝ) :
        Polynomial.aeval X (Polynomial.monomial k c) = c • X ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hsum1 : (∑ i ∈ Finset.range (N + 1), Polynomial.aeval B
        (Polynomial.monomial i (pu.reverse.coeff i)) * (A ^ N * P)) =
        ∑ i ∈ Finset.range (N + 1), pu.coeff (N - i) • (A ^ (N - i) * P) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hiN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hm, Matrix.smul_mul, hstep i hiN, pu.coeff_reverse, Polynomial.revAt_le hiN]
    have hrefl := Finset.sum_range_reflect (fun j ↦ pu.coeff j • (A ^ j * P)) (N + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    have hpu_sum : (∑ j ∈ Finset.range (N + 1), pu.coeff j • (A ^ j * P)) =
        Polynomial.aeval A pu * P := by
      conv_rhs => rw [pu.as_sum_range' (N + 1) (Nat.lt_succ_self N), map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hm, Matrix.smul_mul]
    rw [hsum1, hrefl, hpu_sum, hpu]
  have hANP_B : (A ^ N * P) * B ^ N = P := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [pow_succ A m, pow_succ' B m]
      calc ((A ^ m * A) * P) * (B * B ^ m) = A ^ m * ((A * P) * B) * B ^ m := by
            simp only [Matrix.mul_assoc]
        _ = P := by rw [hAPB, ih]
  calc Polynomial.aeval B pu.reverse * P
      = (Polynomial.aeval B pu.reverse * P) * P := by rw [Matrix.mul_assoc, hP.eq]
    _ = (Polynomial.aeval B pu.reverse * P) * ((A ^ N * P) * B ^ N) := by rw [hANP_B]
    _ = ((Polynomial.aeval B pu.reverse * P) * (A ^ N * P)) * B ^ N := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hprod0, Matrix.zero_mul]

private lemma pi_norm_sq_le_dotProduct {d : ℕ} (z : Fin d → ℝ) : ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by
  cases d with
  | zero => simp [Subsingleton.elim z 0]
  | succ d' =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : Fin (d' + 1) ↦ |z i|)
      Finset.univ_nonempty
    have hnorm : ‖z‖ ≤ |z i₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
    exact (sq_le_sq' (by linarith [norm_nonneg z]) hnorm).trans <| by
      rw [sq_abs, sq]
      exact Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (z i)) (Finset.mem_univ i₀)

private lemma quadNorm_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (x : Fin d → ℝ) :
    @norm (Fin d → ℝ) (Q.toNormedAddCommGroup hQ).toNorm x = Real.sqrt (x ⬝ᵥ (Q *ᵥ x)) := by
  change Real.sqrt (RCLike.re ((Q *ᵥ x) ⬝ᵥ star x)) = _
  rw [RCLike.re_to_real, star_trivial, dotProduct_comm]

private lemma sqrt_quadForm_mulVec_le {d : ℕ} (Q P : Matrix (Fin d) (Fin d) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin d → ℝ, Real.sqrt ((P *ᵥ z) ⬝ᵥ (Q *ᵥ (P *ᵥ z))) ≤ C * ‖z‖ := by
  let M := Pᵀ * (Q * P)
  let S : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, |M i j|
  have hS_pos : 0 < S := by
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨Real.sqrt S, Real.sqrt_pos.mpr hS_pos, fun z ↦ ?_⟩
  have hV_eq : (P *ᵥ z) ⬝ᵥ (Q *ᵥ (P *ᵥ z)) = z ⬝ᵥ (M *ᵥ z) := by
    dsimp [M]
    calc (P *ᵥ z) ⬝ᵥ (Q *ᵥ (P *ᵥ z)) = (z ᵥ* Pᵀ) ⬝ᵥ (Q *ᵥ (P *ᵥ z)) := by
          rw [Matrix.vecMul_transpose]
      _ = z ⬝ᵥ (Pᵀ *ᵥ (Q *ᵥ (P *ᵥ z))) := (Matrix.dotProduct_mulVec z Pᵀ _).symm
      _ = z ⬝ᵥ ((Pᵀ * (Q * P)) *ᵥ z) := by simp only [Matrix.mulVec_mulVec]
  have hle : z ⬝ᵥ (M *ᵥ z) ≤ S * ‖z‖ ^ 2 := by
    have hterm (i j : Fin d) : z i * (M i j * z j) ≤ |M i j| * ‖z‖ ^ 2 := by
      have hi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
      have hj : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
      have h1 : |z i| * |z j| ≤ ‖z‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg z)
      exact (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    calc z ⬝ᵥ (M *ᵥ z) = ∑ i : Fin d, ∑ j : Fin d, z i * (M i j * z j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ (∑ i : Fin d, ∑ j : Fin d, |M i j|) * ‖z‖ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ hterm i j
      _ ≤ S * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [S]; linarith) (sq_nonneg _)
  rw [hV_eq]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z), ?_⟩
  rw [mul_pow, Real.sq_sqrt hS_pos.le]
  exact hle

private lemma quadNorm_stein_le {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSchurStable)
    (v : Fin d → ℝ) : (B *ᵥ v) ⬝ᵥ (Matrix.steinSeries B 1 *ᵥ (B *ᵥ v)) ≤
      v ⬝ᵥ (Matrix.steinSeries B 1 *ᵥ v) := by
  have hdiff := Matrix.dotProduct_steinLinearMap_mulVec B (Matrix.steinSeries B 1) v
  rw [hB.steinLinearMap_steinSeries 1] at hdiff
  have hvv : 0 ≤ v ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v) := by
    rw [Matrix.one_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  linarith

private lemma norm_mulVec_le_sqrt_stein {d : ℕ} {B P : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSchurStable) (z : Fin d → ℝ) :
    ‖P *ᵥ z‖ ≤ Real.sqrt ((P *ᵥ z) ⬝ᵥ (Matrix.steinSeries B 1 *ᵥ (P *ᵥ z))) := by
  have hpsd := (hB.posSemidef_steinSeries_sub_self
    Matrix.PosDef.one.posSemidef).dotProduct_mulVec_nonneg (P *ᵥ z)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hpsd
  simp only [star_trivial] at hpsd
  exact Real.le_sqrt_of_sq_le ((pi_norm_sq_le_dotProduct _).trans (by linarith))

private lemma hasFDerivAt_jacobianMatrix {d : ℕ} {G : (Fin d → ℝ) → Fin d → ℝ} {p : Fin d → ℝ}
    (hd : DifferentiableAt ℝ G p) :
    HasFDerivAt G (Matrix.toLin' (Dynamics.jacobianMatrix G p)).toContinuousLinearMap p :=
  (show fderiv ℝ G p = (Matrix.toLin' (Dynamics.jacobianMatrix G p)).toContinuousLinearMap from
    ContinuousLinearMap.ext fun v ↦ by
      change (fderiv ℝ G p).toLinearMap v = Matrix.toLin' (Dynamics.jacobianMatrix G p) v
      rw [Dynamics.toLin'_jacobianMatrix]) ▸ hd.hasFDerivAt

/-- Shared Stein-Lyapunov unstable cone construction for any real matrix `A` having a complex
eigenvalue strictly outside the closed unit disk. -/
private lemma exists_steinCone_step {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (heig : ∃ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A), 1 < ‖μ‖) :
    ∃ (ns nu : (Fin d → ℝ) → ℝ) (γ ε Cu : ℝ) (v₀ : Fin d → ℝ),
      1 < γ ∧ 0 < ε ∧ 0 < Cu ∧ v₀ ≠ 0 ∧
      (∀ c : ℝ, 0 < c → ns (c • v₀) = 0 ∧ 0 < nu (c • v₀)) ∧
      (∀ z : Fin d → ℝ, nu z ≤ Cu * ‖z‖) ∧
      (∀ z r : Fin d → ℝ, ns z ≤ nu z → ‖r‖ ≤ ε * ‖z‖ →
        ns (A *ᵥ z + r) ≤ nu (A *ᵥ z + r) ∧ γ * nu z ≤ nu (A *ᵥ z + r)) := by
  classical
  obtain ⟨μ₀, hμ₀_spec, hμ₀_gt⟩ := heig
  have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  obtain ⟨ps, pu, ⟨a, b, hab⟩, hmul, hps_roots, hpu_roots⟩ :=
    exists_isCoprime_mul_eq_norm_le_one A.charpoly hchar_ne
  let P := Polynomial.aeval A (b * pu)
  let Qp := Polynomial.aeval A (a * ps)
  have hvanish (c : ℝ[X]) : Polynomial.aeval A (c * A.charpoly) = 0 := by
    rw [map_mul, Matrix.aeval_self_charpoly A, mul_zero]
  have hP_add : P + Qp = 1 := by dsimp [P, Qp]; rw [← map_add, add_comm, hab, map_one]
  have hQp_eq : Qp = 1 - P := eq_sub_of_add_eq' hP_add
  have hPQp : P * Qp = 0 := by
    dsimp [P, Qp]
    rw [← map_mul, show b * pu * (a * ps) = a * b * A.charpoly by rw [← hmul]; ring, hvanish]
  have hP_idem : IsIdempotentElem P := by
    have h0 : P * (1 - P) = 0 := hQp_eq ▸ hPQp
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  have hQp_idem : IsIdempotentElem Qp := hQp_eq ▸ hP_idem.one_sub
  have hAP : Commute A P := by
    simpa only [Polynomial.aeval_X] using
      (Commute.all Polynomial.X (b * pu)).map (Polynomial.aeval A)
  have hAQp : Commute A Qp := hQp_eq ▸ (Commute.one_right A).sub_right hAP
  have hpsP : Polynomial.aeval A ps * P = 0 := by
    dsimp [P]
    rw [← map_mul, show ps * (b * pu) = b * A.charpoly by rw [← hmul]; ring, hvanish]
  have hpuQp : Polynomial.aeval A pu * Qp = 0 := by
    dsimp [Qp]
    rw [← map_mul, show pu * (a * ps) = a * A.charpoly by rw [← hmul]; ring, hvanish]
  have hQp_ne : Qp ≠ 0 := fun h0 ↦ by
    have hAps0 : Polynomial.aeval A ps = 0 := by
      simpa [show P = 1 by simpa [h0] using hP_add] using hpsP
    rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly] at hμ₀_spec
    have hμ_spec : μ₀ ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map]
      change (A.charpoly.map (algebraMap ℝ ℂ)).eval μ₀ = 0
      rwa [Polynomial.eval_map_algebraMap]
    obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
    have hmulv := aeval_map_mulVec A ps hAv
    rw [show (Polynomial.aeval A ps).map (algebraMap ℝ ℂ) = 0 from by rw [hAps0]; ext i j; simp,
      Matrix.zero_mulVec] at hmulv
    exact hμ₀_gt.not_ge (hps_roots μ₀ ((smul_eq_zero.mp hmulv.symm).resolve_right hv_ne))
  let Rgt := ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset).filter (fun z : ℂ ↦ 1 < ‖z‖)
  have hRgt_mem (z : ℂ) (hz : Polynomial.aeval z A.charpoly = 0) (hgt : 1 < ‖z‖) : z ∈ Rgt :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr <| by
      rw [Polynomial.mem_roots ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero,
        Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact hz, hgt⟩
  have hRgt_ne : Rgt.Nonempty := ⟨μ₀, hRgt_mem μ₀
    ((Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly A μ₀).mp hμ₀_spec) hμ₀_gt⟩
  let r₁ := Rgt.inf' hRgt_ne (fun z ↦ ‖z‖)
  have hr₁_gt : 1 < r₁ := (Finset.lt_inf'_iff hRgt_ne).mpr fun z hz ↦ (Finset.mem_filter.mp hz).2
  have hpu_ge (z : ℂ) (hz : Polynomial.aeval z pu = 0) : r₁ ≤ ‖z‖ :=
    Finset.inf'_le _ (hRgt_mem z (by rw [← hmul, map_mul, hz, mul_zero]) (hpu_roots z hz))
  let ρ₀ := (2 + r₁) / 3
  let ρ₁ := (1 + 2 * r₁) / 3
  have hρ₀_gt : 1 < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀_lt : ρ₀ < ρ₁ := by dsimp [ρ₀, ρ₁]; linarith
  have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans hρ₀_gt
  have hρ₁_pos : 0 < ρ₁ := zero_lt_one.trans (hρ₀_gt.trans hρ₀_lt)
  let Bs := ρ₀⁻¹ • (A * P)
  have hBs_schur : Bs.IsSchurStable := by
    let qs := (ps.comp (Polynomial.C ρ₀ * Polynomial.X)) * Polynomial.X
    have hBsP : P * Bs = Bs := by
      dsimp [Bs]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hAP.eq, Matrix.mul_assoc, hP_idem.eq]
    have h1 := aeval_mul_proj_comp_scale hP_idem hAP (inv_ne_zero hρ₀_pos.ne') rfl ps
    rw [inv_inv] at h1
    have hBs_ann : Polynomial.aeval Bs qs = 0 := by
      dsimp [qs]
      rw [map_mul, Polynomial.aeval_X]
      calc Polynomial.aeval Bs (ps.comp (Polynomial.C ρ₀ * Polynomial.X)) * Bs
          = Polynomial.aeval Bs (ps.comp (Polynomial.C ρ₀ * Polynomial.X)) * (P * Bs) := by
              rw [hBsP]
        _ = (Polynomial.aeval Bs (ps.comp (Polynomial.C ρ₀ * Polynomial.X)) * P) * Bs := by
              rw [Matrix.mul_assoc]
        _ = 0 := by rw [h1, hpsP, Matrix.zero_mul]
    refine isSchurStable_of_aeval_eq_zero hBs_ann fun z hz ↦ ?_
    rcases (by simpa [qs] using hz : Polynomial.aeval z
        (ps.comp (Polynomial.C ρ₀ * Polynomial.X)) = 0 ∨ z = 0) with hz | rfl
    · rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Complex.coe_algebraMap] at hz
      have hnorm := hps_roots _ hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₀_pos.le] at hnorm
      exact ((le_inv_mul_iff₀ hρ₀_pos).mpr (by simpa using hnorm)).trans_lt
        (by simpa using inv_lt_one_of_one_lt₀ hρ₀_gt)
    · simp
  let c₀ := pu.coeff 0
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have h0' : Polynomial.aeval (0 : ℂ) pu = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      exact congrArg (algebraMap ℝ ℂ) h0
    have hgt := hpu_roots 0 h0'
    rw [norm_zero] at hgt
    exact absurd hgt (by norm_num)
  let Cinv := (-c₀⁻¹) • Polynomial.aeval A pu.divX
  have hcommQp : Commute Cinv Qp :=
    ((Commute.all pu.divX (a * ps)).map (Polynomial.aeval A)).smul_left (-c₀⁻¹)
  have hcommA : Commute Cinv A := by
    simpa only [Polynomial.aeval_X] using
      ((Commute.all pu.divX Polynomial.X).map (Polynomial.aeval A)).smul_left (-c₀⁻¹)
  have hCinv_left : (Cinv * Qp) * (A * Qp) = Qp := by
    have hX : Polynomial.aeval A (Polynomial.X * pu.divX) * Qp = (-c₀) • Qp := by
      rw [eq_sub_of_add_eq (Polynomial.X_mul_divX_add pu), map_sub, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.sub_mul, hpuQp, Matrix.smul_mul, Matrix.one_mul,
        zero_sub, neg_smul]
    have hX1 : Qp * (A * Qp) = A * Qp := by
      rw [← Matrix.mul_assoc, ← hAQp.eq, Matrix.mul_assoc, hQp_idem.eq]
    have hX2 : Polynomial.aeval A pu.divX * A = Polynomial.aeval A (Polynomial.X * pu.divX) := by
      rw [mul_comm Polynomial.X, map_mul, Polynomial.aeval_X]
    rw [show (Cinv * Qp) * (A * Qp) = (-c₀⁻¹) • (Polynomial.aeval A (Polynomial.X * pu.divX) * Qp)
      from by dsimp [Cinv]; simp only [Matrix.smul_mul]; rw [Matrix.mul_assoc _ Qp, hX1,
        ← Matrix.mul_assoc, hX2], hX, smul_smul, neg_mul_neg, inv_mul_cancel₀ hc₀_ne, one_smul]
  have hCinv_right : (A * Qp) * (Cinv * Qp) = Qp := by
    have hswap : (A * Qp) * (Cinv * Qp) = (Cinv * Qp) * (A * Qp) := by
      calc (A * Qp) * (Cinv * Qp)
          = A * (Qp * Cinv) * Qp := by simp only [Matrix.mul_assoc]
        _ = A * (Cinv * Qp) * Qp := by rw [← hcommQp.eq]
        _ = (A * Cinv) * (Qp * Qp) := by simp only [Matrix.mul_assoc]
        _ = (Cinv * A) * (Qp * Qp) := by rw [← hcommA.eq]
        _ = Cinv * (A * Qp) * Qp := by simp only [Matrix.mul_assoc]
        _ = Cinv * (Qp * A) * Qp := by rw [hAQp.eq]
        _ = (Cinv * Qp) * (A * Qp) := by simp only [Matrix.mul_assoc]
    rw [hswap, hCinv_left]
  let Bu := ρ₁ • (Cinv * Qp)
  have hBu_schur : Bu.IsSchurStable := by
    let qu := (pu.reverse.comp (Polynomial.C ρ₁⁻¹ * Polynomial.X)) * Polynomial.X
    have hrev := matrix_reverse_annihilate hQp_idem hAQp hCinv_left hCinv_right hpuQp
    have hQpBu : Qp * Bu = Bu := by
      dsimp [Bu]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hcommQp.eq, Matrix.mul_assoc, hQp_idem.eq]
    have hBu_ann : Polynomial.aeval Bu qu = 0 := by
      dsimp [qu]
      rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        show ρ₁⁻¹ • Bu = Cinv * Qp from by
          dsimp [Bu]; rw [smul_smul, inv_mul_cancel₀ hρ₁_pos.ne', one_smul]]
      calc Polynomial.aeval (Cinv * Qp) pu.reverse * Bu
          = Polynomial.aeval (Cinv * Qp) pu.reverse * (Qp * Bu) := by rw [hQpBu]
        _ = (Polynomial.aeval (Cinv * Qp) pu.reverse * Qp) * Bu := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hrev, Matrix.zero_mul]
    refine isSchurStable_of_aeval_eq_zero hBu_ann fun z hz ↦ ?_
    rcases (by simpa [qu] using hz : Polynomial.aeval z
        (pu.reverse.comp (Polynomial.C ρ₁⁻¹ * Polynomial.X)) = 0 ∨ z = 0) with hz | rfl
    · rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Complex.coe_algebraMap] at hz
      set w : ℂ := ((ρ₁⁻¹ : ℝ) : ℂ) * z
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        have hzw : (Polynomial.aeval w) pu.reverse = 0 := hz
        rw [hw0, Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_reverse]
          at hzw
        exact hchar_ne (by
          rw [← hmul, Polynomial.leadingCoeff_eq_zero.mp (Complex.ofReal_eq_zero.mp hzw),
            mul_zero])
      let _ : Invertible w := invertibleOfNonzero hw_ne
      have hw_ge : r₁ ≤ ‖⅟w‖ := hpu_ge (⅟w) <| (Polynomial.eval₂_reverse_eq_zero_iff
        (algebraMap ℝ ℂ) (⅟w) pu).mp (by simpa [Polynomial.aeval_def, w] using hz)
      rw [invOf_eq_inv, norm_inv] at hw_ge
      have hw_le := (le_inv_comm₀ (zero_lt_one.trans hr₁_gt) (norm_pos_iff.mpr hw_ne)).mp hw_ge
      have hz_norm : ‖z‖ = ρ₁ * ‖w‖ := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ₁_pos.le),
          ← mul_assoc, mul_inv_cancel₀ hρ₁_pos.ne', one_mul]
      rw [hz_norm]
      exact (mul_le_mul_of_nonneg_left hw_le hρ₁_pos.le).trans_lt
        ((mul_inv_lt_iff₀ (zero_lt_one.trans hr₁_gt)).mpr (by dsimp [ρ₀, ρ₁]; linarith))
    · simp
  let Qs := Matrix.steinSeries Bs 1
  let Qu := Matrix.steinSeries Bu 1
  have hQs_pos := hBs_schur.posDef_steinSeries Matrix.PosDef.one
  have hQu_pos := hBu_schur.posDef_steinSeries Matrix.PosDef.one
  let Ns := Qs.toNormedAddCommGroup hQs_pos
  let Nu := Qu.toNormedAddCommGroup hQu_pos
  let ns (z : Fin d → ℝ) : ℝ := Real.sqrt ((P *ᵥ z) ⬝ᵥ (Qs *ᵥ (P *ᵥ z)))
  let nu (z : Fin d → ℝ) : ℝ := Real.sqrt ((Qp *ᵥ z) ⬝ᵥ (Qu *ᵥ (Qp *ᵥ z)))
  have hns_add (x y : Fin d → ℝ) : ns (x + y) ≤ ns x + ns y := by
    dsimp [ns]
    rw [Matrix.mulVec_add, ← quadNorm_eq hQs_pos, ← quadNorm_eq hQs_pos, ← quadNorm_eq hQs_pos]
    exact @norm_add_le _ Ns.toSeminormedAddCommGroup.toSeminormedAddGroup _ _
  have hnu_sub (x y : Fin d → ℝ) : |nu x - nu y| ≤ nu (x - y) := by
    dsimp [nu]
    rw [Matrix.mulVec_sub, ← quadNorm_eq hQu_pos, ← quadNorm_eq hQu_pos, ← quadNorm_eq hQu_pos]
    exact @abs_norm_sub_norm_le _ Nu.toSeminormedAddCommGroup _ _
  have hns_contr (z : Fin d → ℝ) : ns (A *ᵥ z) ≤ ρ₀ * ns z := by
    have hle := quadNorm_stein_le hBs_schur (P *ᵥ z)
    have hBw : Bs *ᵥ (P *ᵥ z) = ρ₀⁻¹ • (P *ᵥ (A *ᵥ z)) := by
      dsimp [Bs]
      rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc A P P,
        hP_idem.eq, hAP.eq, ← Matrix.mulVec_mulVec]
    rw [hBw, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq] at hle
    have hs := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hρ₀_pos.le)] at hs
    simpa [ns, ← mul_assoc, mul_inv_cancel₀ hρ₀_pos.ne'] using
      mul_le_mul_of_nonneg_left hs hρ₀_pos.le
  have hnu_exp (z : Fin d → ℝ) : ρ₁ * nu z ≤ nu (A *ᵥ z) := by
    have hle := quadNorm_stein_le hBu_schur (Qp *ᵥ (A *ᵥ z))
    have hBuy : Bu *ᵥ (Qp *ᵥ (A *ᵥ z)) = ρ₁ • (Qp *ᵥ z) := by
      dsimp [Bu]
      rw [show Qp *ᵥ (A *ᵥ z) = (A * Qp) *ᵥ z from by rw [Matrix.mulVec_mulVec, hAQp.eq],
        Matrix.smul_mulVec, Matrix.mulVec_mulVec, hCinv_left]
    rw [hBuy, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq] at hle
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ₁_pos.le] at hs
  have hnorm_le_sum (z : Fin d → ℝ) : ‖z‖ ≤ ns z + nu z :=
    (calc ‖z‖ = ‖P *ᵥ z + Qp *ᵥ z‖ := by rw [← Matrix.add_mulVec, hP_add, Matrix.one_mulVec]
      _ ≤ ‖P *ᵥ z‖ + ‖Qp *ᵥ z‖ := norm_add_le _ _).trans
      (add_le_add (norm_mulVec_le_sqrt_stein hBs_schur z) (norm_mulVec_le_sqrt_stein hBu_schur z))
  obtain ⟨Cs, hCs_pos, hns_bd⟩ := sqrt_quadForm_mulVec_le Qs P
  obtain ⟨Cu, hCu_pos, hnu_bd⟩ := sqrt_quadForm_mulVec_le Qu Qp
  let Ctot := Cs + Cu
  have hCtot_pos : 0 < Ctot := add_pos hCs_pos hCu_pos
  let ε := (ρ₁ - ρ₀) / (5 * Ctot)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hρ₀_lt) (by positivity)
  let γ := (2 * ρ₀ + 3 * ρ₁) / 5
  have hγ_gt : 1 < γ := by dsimp [γ]; linarith
  obtain ⟨j₀, e, hj₀⟩ : ∃ j₀ e : Fin d, Qp j₀ e ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hQp_ne (Matrix.ext fun j e ↦ hno j e)
  let v₀ := Qp *ᵥ (Pi.single e (1 : ℝ))
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hj₀ <| by
    simpa [v₀, Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun h0 j₀
  have hPv₀ : P *ᵥ v₀ = 0 := by dsimp [v₀]; rw [Matrix.mulVec_mulVec, hPQp, Matrix.zero_mulVec]
  have hQpv₀ : Qp *ᵥ v₀ = v₀ := by dsimp [v₀]; rw [Matrix.mulVec_mulVec, hQp_idem.eq]
  refine ⟨ns, nu, γ, ε, Cu, v₀, hγ_gt, hε_pos, hCu_pos, hv₀_ne, ?_, hnu_bd, ?_⟩
  · intro c hc
    refine ⟨?_, ?_⟩
    · dsimp [ns]
      rw [Matrix.mulVec_smul, hPv₀, smul_zero, zero_dotProduct, Real.sqrt_zero]
    · dsimp [nu]
      rw [Matrix.mulVec_smul, hQpv₀]
      exact Real.sqrt_pos.mpr (hQu_pos.dotProduct_mulVec_pos (smul_ne_zero hc.ne' hv₀_ne))
  · intro z r hcone hr
    have hnr : ε * ‖z‖ ≤ 2 * ε * nu z := by nlinarith [hnorm_le_sum z, hε_pos]
    have hns_r : ns r ≤ 2 * Cs * ε * nu z := (hns_bd r).trans <| by nlinarith [hr, hCs_pos]
    have hnu_r : nu r ≤ 2 * Cu * ε * nu z := (hnu_bd r).trans <| by nlinarith [hr, hCu_pos]
    have hCε : 2 * Ctot * ε = (2 / 5 : ℝ) * (ρ₁ - ρ₀) := by dsimp [ε]; field_simp [hCtot_pos.ne']
    have hnu_nn : 0 ≤ nu z := Real.sqrt_nonneg _
    have hns_next : ns (A *ᵥ z + r) ≤ (ρ₀ + 2 * Ctot * ε) * nu z := by
      have h1 : ns (A *ᵥ z + r) ≤ ρ₀ * nu z + 2 * Cs * ε * nu z :=
        (hns_add _ _).trans (add_le_add ((hns_contr z).trans (by nlinarith [hρ₀_pos, hcone])) hns_r)
      have h2 : 2 * Cs * ε * nu z ≤ 2 * Ctot * ε * nu z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [Ctot]; linarith)
          (by norm_num)) hε_pos.le) hnu_nn
      linarith
    have hnu_next : γ * nu z ≤ nu (A *ᵥ z + r) := by
      have habs := hnu_sub (A *ᵥ z + r) (A *ᵥ z)
      rw [add_sub_cancel_left] at habs
      have h1 : nu (A *ᵥ z) - nu r ≤ nu (A *ᵥ z + r) := by linarith [(abs_le.mp habs).1]
      have h2 : nu r ≤ 2 * Ctot * ε * nu z := hnu_r.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [Ctot]; linarith)
          (by norm_num)) hε_pos.le) hnu_nn
      have h3 := hnu_exp z
      have h4 : 2 * Ctot * ε * nu z = 2 / 5 * (ρ₁ - ρ₀) * nu z := by rw [hCε]
      have h5 : γ * nu z = (ρ₁ - 2 / 5 * (ρ₁ - ρ₀)) * nu z := by dsimp [γ]; ring
      linarith
    exact ⟨hns_next.trans ((mul_le_mul_of_nonneg_right (by dsimp [γ]; linarith [hCε, hρ₀_lt])
      hnu_nn).trans hnu_next), hnu_next⟩

/-- **Stein-Lyapunov cone instability theorem**: if `G` fixes `p`, `HasFDerivAt G (toLin' A) p`,
and `toLin' A` has a complex eigenvalue `μ` with `1 < ‖μ‖`, `p` is not Lyapunov stable. -/
theorem not_isDiscreteLyapunovStable_of_exists_norm_gt_one {d : ℕ}
    {G : (Fin d → ℝ) → (Fin d → ℝ)} {p : Fin d → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hfix : G p = p) (hderiv : HasFDerivAt G (Matrix.toLin' A).toContinuousLinearMap p)
    (heig : ∃ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A), 1 < ‖μ‖) :
    ¬ Dynamics.IsDiscreteLyapunovStable G p := by
  obtain ⟨ns, nu, γ, ε, Cu, v₀, hγ_gt, hε_pos, hCu_pos, hv₀_ne, hv₀_cone, hnu_bd, hstep⟩ :=
    exists_steinCone_step heig
  obtain ⟨δ₀, hδ₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hderiv.isLittleO.bound hε_pos)
  have hrem_bd (z : Fin d → ℝ) (hz : ‖z‖ < δ₀) : ‖G (p + z) - p - A *ᵥ z‖ ≤ ε * ‖z‖ := by
    simpa [hfix, Matrix.toLin'_apply] using hrem (y := p + z) (by simpa [dist_eq_norm] using hz)
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := (Dynamics.isDiscreteLyapunovStable_iff_norm.mp hstab) δ₀ hδ₀_pos
  have hv₀_norm_pos := norm_pos_iff.mpr hv₀_ne
  let c := min (δ / (2 * ‖v₀‖)) 1
  have hc_pos : 0 < c := lt_min (div_pos hδ_pos (by positivity)) one_pos
  let x₀ := p + c • v₀
  have hx₀_ball : ‖x₀ - p‖ < δ := by
    rw [show x₀ - p = c • v₀ from by dsimp [x₀]; abel, norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc c * ‖v₀‖ ≤ (δ / (2 * ‖v₀‖)) * ‖v₀‖ := mul_le_mul_of_nonneg_right (min_le_left _ _)
          hv₀_norm_pos.le
      _ = δ / 2 := by field_simp [hv₀_norm_pos.ne']
      _ < δ := half_lt_self hδ_pos
  have hiter : ∀ n : ℕ, ns (G^[n] x₀ - p) ≤ nu (G^[n] x₀ - p) ∧
      γ ^ n * nu (x₀ - p) ≤ nu (G^[n] x₀ - p) := fun n ↦ by
    induction n with
    | zero =>
      rw [Function.iterate_zero, id_eq, show x₀ - p = c • v₀ from by dsimp [x₀]; abel,
        (hv₀_cone c hc_pos).1]
      exact ⟨(hv₀_cone c hc_pos).2.le, by simp⟩
    | succ n ih =>
      set z := G^[n] x₀ - p
      set r := G (p + z) - p - A *ᵥ z
      have hsplit : G^[n + 1] x₀ - p = A *ᵥ z + r := by
        rw [Function.iterate_succ_apply']
        have hpz : p + z = G^[n] x₀ := by dsimp [z]; abel
        dsimp [r]
        rw [hpz]
        abel
      have hs := hstep z r ih.1 (hrem_bd z (hδ x₀ hx₀_ball n))
      rw [← hsplit] at hs
      exact ⟨hs.1, (mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans'
        (by ring_nf; exact le_rfl) |>.trans hs.2⟩
  have hnu0_pos : 0 < nu (x₀ - p) := by
    rw [show x₀ - p = c • v₀ from by dsimp [x₀]; abel]
    exact (hv₀_cone c hc_pos).2
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt).atTop_mul_const hnu0_pos)) (Cu * δ₀ + 1)
  have hbd_N : nu (G^[N] x₀ - p) ≤ Cu * δ₀ :=
    (hnu_bd _).trans (mul_le_mul_of_nonneg_left (hδ x₀ hx₀_ball N).le hCu_pos.le)
  linarith [hN N le_rfl, (hiter N).2]

/-- **Baire-category cone non-global-attractivity theorem**: if `G` is `C¹` near a fixed point
`p ∈ U` on an open `G`-invariant set `U`, `G` maps open subsets of `U` to open sets, and
`jacobianMatrix G p` has a complex eigenvalue `1 < ‖μ‖`, then `p` is not globally attracting
on `U`. -/
theorem not_globallyAttracting_of_isOpenMap_of_exists_norm_gt_one {d : ℕ}
    {G : (Fin d → ℝ) → (Fin d → ℝ)} {U : Set (Fin d → ℝ)} {p : Fin d → ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ}
    (hU_open : IsOpen U) (hpU : p ∈ U) (hU_maps : Set.MapsTo G U U)
    (hcontU : ContinuousOn G U) (hopenU : ∀ s ⊆ U, IsOpen s → IsOpen (G '' s))
    (hC1 : ContDiffAt ℝ 1 G p)
    (hderiv : HasFDerivAt G (Matrix.toLin' A).toContinuousLinearMap p)
    (heig : ∃ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A), 1 < ‖μ‖) :
    ∃ x₀ ∈ U, ¬ Tendsto (fun n : ℕ ↦ G^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨ns, nu, γ, ε, Cu, v₀, hγ_gt, hε_pos, hCu_pos, hv₀_ne, hv₀_cone, hnu_bd, hstep⟩ :=
    exists_steinCone_step heig
  have hfderiv_p : fderiv ℝ G p = (Matrix.toLin' A).toContinuousLinearMap := hderiv.fderiv
  have hfderiv_cont : ContinuousAt (fderiv ℝ G) p :=
    (hC1.continuousAt_fderiv one_ne_zero)
  have hdiff_ev : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ G z :=
    hC1.eventually (by norm_num) |>.mono fun z hz ↦ hz.differentiableAt one_ne_zero
  have hnorm_ev : ∀ᶠ z in 𝓝 p, ‖fderiv ℝ G z - (Matrix.toLin' A).toContinuousLinearMap‖ < ε := by
    have hmem : Metric.ball (Matrix.toLin' A).toContinuousLinearMap ε ∈ 𝓝 (fderiv ℝ G p) := by
      rw [hfderiv_p]
      exact Metric.ball_mem_nhds _ hε_pos
    have hpre : ∀ᶠ z in 𝓝 p,
        fderiv ℝ G z ∈ Metric.ball (Matrix.toLin' A).toContinuousLinearMap ε :=
      hfderiv_cont.preimage_mem_nhds hmem
    exact hpre.mono fun z hz ↦ by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hU_ev : ∀ᶠ z in 𝓝 p, z ∈ U := hU_open.mem_nhds hpU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU_ev.and (hdiff_ev.and hnorm_ev))
  have hmvt {x y : Fin d → ℝ} (hx : x ∈ Metric.closedBall p r) (hy : y ∈ Metric.closedBall p r) :
      ‖G y - G x - A *ᵥ (y - x)‖ ≤ ε * ‖y - x‖ := by
    have h := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz ↦ (hr_sub hz).2.1) (fun z hz ↦ (hr_sub hz).2.2.le) hx hy
    simpa [Matrix.toLin'_apply] using h
  by_contra hall
  push Not at hall
  let K : Set (Fin d → ℝ) := Metric.closedBall p r
  have hK_sub_U : K ⊆ U := fun z hz ↦ (hr_sub hz).1
  have hK_complete : CompleteSpace K := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty K := ⟨⟨p, Metric.mem_closedBall_self hr_pos.le⟩⟩
  have hGn_maps (n : ℕ) : Set.MapsTo (G^[n]) U U := by
    induction n with
    | zero => exact Set.mapsTo_id U
    | succ n ih => intro z hz; rw [Function.iterate_succ_apply']; exact hU_maps (ih hz)
  have hGn_cont (n : ℕ) : ContinuousOn (G^[n]) U := by
    induction n with
    | zero => exact continuousOn_id
    | succ n ih =>
      have : G^[n + 1] = G ∘ G^[n] := Function.iterate_succ' G n
      rw [this]
      exact hcontU.comp ih (hGn_maps n)
  have hGn_open (n : ℕ) : ∀ s ⊆ U, IsOpen s → IsOpen (G^[n] '' s) := by
    induction n with
    | zero => intro s _ hs; simpa using hs
    | succ n ih =>
      intro s hsU hs_open
      rw [show G^[n + 1] '' s = G '' (G^[n] '' s) from by
        rw [Function.iterate_succ', Set.image_comp]]
      exact hopenU _ (Set.image_subset_iff.mpr fun z hz ↦ hGn_maps n (hsU hz)) (ih s hsU hs_open)
  let Aset : ℕ → Set K := fun N ↦ {u : K | ∀ n ≥ N, G^[n] u.1 ∈ K}
  have hA_closed (N : ℕ) : IsClosed (Aset N) := by
    have hEq : Aset N = ⋂ (n : ℕ) (_ : N ≤ n),
        (fun u : K ↦ G^[n] u.1) ⁻¹' K := by
      ext u
      simp [Aset]
    rw [hEq]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall.preimage ?_
    exact (hGn_cont n).comp_continuous continuous_subtype_val fun u ↦ hK_sub_U u.2
  have hA_cover : (⋃ N : ℕ, Aset N) = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hlim := hall u.1 (hK_sub_U u.2)
    have hmem : ∀ᶠ n in atTop, G^[n] u.1 ∈ Metric.closedBall p r :=
      hlim (Metric.closedBall_mem_nhds p hr_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
    exact ⟨N, hN⟩
  obtain ⟨N, ⟨u₀, hu₀_int⟩⟩ := nonempty_interior_of_iUnion_of_closed hA_closed hA_cover
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := Aset N))
  have hu₀_W : u₀.1 ∈ W := by
    have : u₀ ∈ (Subtype.val : K → Fin d → ℝ) ⁻¹' W := hW_eq.symm ▸ hu₀_int
    exact this
  have hW_ball_sub : ∃ δ₀ > 0, Metric.ball u₀.1 δ₀ ⊆ W := Metric.isOpen_iff.mp hW_open u₀.1 hu₀_W
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hW_ball_sub
  let S₀ : Set (Fin d → ℝ) := Metric.ball p r ∩ Metric.ball u₀.1 δ₀
  have hS₀_open : IsOpen S₀ := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hS₀_nonempty : S₀.Nonempty := by
    by_cases hlt : dist u₀.1 p < r
    · exact ⟨u₀.1, hlt, Metric.mem_ball_self hδ₀_pos⟩
    · have hle : dist u₀.1 p ≤ r := Metric.mem_closedBall.mp u₀.2
      have hdist_pos : 0 < dist u₀.1 p := lt_of_lt_of_le hr_pos (le_of_not_gt hlt)
      let t := min (δ₀ / (2 * r)) (1 / 2)
      have ht_pos : 0 < t := lt_min (div_pos hδ₀_pos (by positivity)) (by norm_num)
      have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
      let w := u₀.1 + t • (p - u₀.1)
      refine ⟨w, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm,
          show w - p = (1 - t) • (u₀.1 - p) from by dsimp [w]; module,
          norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        nlinarith
      · rw [Metric.mem_ball, dist_eq_norm,
          show w - u₀.1 = t • (p - u₀.1) from by dsimp [w]; abel,
          norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev, ← dist_eq_norm]
        calc t * dist u₀.1 p ≤ (δ₀ / (2 * r)) * r :=
              mul_le_mul (min_le_left _ _) hle (dist_nonneg) (by positivity)
          _ = δ₀ / 2 := by field_simp [hr_pos.ne']
          _ < δ₀ := half_lt_self hδ₀_pos
  have hS₀_sub_K : S₀ ⊆ K := fun z hz ↦ Metric.ball_subset_closedBall hz.1
  have hS₀_sub_U : S₀ ⊆ U := hS₀_sub_K.trans hK_sub_U
  have hS₀_in_A (z : Fin d → ℝ) (hz : z ∈ S₀) : ∀ n ≥ N, G^[n] z ∈ K := by
    have hzK : (⟨z, hS₀_sub_K hz⟩ : K) ∈ interior (Aset N) := by
      rw [← hW_eq]
      exact hδ₀_sub hz.2
    exact interior_subset hzK
  obtain ⟨w₀, hw₀⟩ := hS₀_nonempty
  let V := G^[N] '' S₀
  have hV_open : IsOpen V := hGn_open N S₀ hS₀_sub_U hS₀_open
  let z₀ := G^[N] w₀
  have hz₀_V : z₀ ∈ V := ⟨w₀, hw₀, rfl⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀_V
  have hV_stay (z : Fin d → ℝ) (hz : z ∈ V) (n : ℕ) : G^[n] z ∈ K := by
    obtain ⟨w, hw, rfl⟩ := hz
    rw [← Function.iterate_add_apply]
    exact hS₀_in_A w hw (n + N) (Nat.le_add_left N n)
  have hv₀_norm_pos := norm_pos_iff.mpr hv₀_ne
  let c := min (δ₁ / (2 * ‖v₀‖)) 1
  have hc_pos : 0 < c := lt_min (div_pos hδ₁_pos (by positivity)) one_pos
  let z₁ := z₀ + c • v₀
  have hz₁_V : z₁ ∈ V := hδ₁_sub <| by
    rw [Metric.mem_ball, dist_eq_norm, show z₁ - z₀ = c • v₀ from by dsimp [z₁]; abel,
      norm_smul, Real.norm_of_nonneg hc_pos.le]
    calc c * ‖v₀‖ ≤ (δ₁ / (2 * ‖v₀‖)) * ‖v₀‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hv₀_norm_pos.le
      _ = δ₁ / 2 := by field_simp [hv₀_norm_pos.ne']
      _ < δ₁ := half_lt_self hδ₁_pos
  have hiter : ∀ n : ℕ, ns (G^[n] z₁ - G^[n] z₀) ≤ nu (G^[n] z₁ - G^[n] z₀) ∧
      γ ^ n * nu (z₁ - z₀) ≤ nu (G^[n] z₁ - G^[n] z₀) := fun n ↦ by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [show z₁ - z₀ = c • v₀ from by dsimp [z₁]; abel, (hv₀_cone c hc_pos).1]
      exact ⟨(hv₀_cone c hc_pos).2.le, by simp⟩
    | succ n ih =>
      set d_n := G^[n] z₁ - G^[n] z₀
      set r_n := G (G^[n] z₁) - G (G^[n] z₀) - A *ᵥ d_n
      have hsplit : G^[n + 1] z₁ - G^[n + 1] z₀ = A *ᵥ d_n + r_n := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        dsimp [r_n]
        abel
      have hs := hstep d_n r_n ih.1 (hmvt (hV_stay z₀ hz₀_V n) (hV_stay z₁ hz₁_V n))
      rw [← hsplit] at hs
      exact ⟨hs.1, (mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans'
        (by ring_nf; exact le_rfl) |>.trans hs.2⟩
  have hnu0_pos : 0 < nu (z₁ - z₀) := by
    rw [show z₁ - z₀ = c • v₀ from by dsimp [z₁]; abel]
    exact (hv₀_cone c hc_pos).2
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt).atTop_mul_const hnu0_pos)) (Cu * (2 * r) + 1)
  have hnorm_diff : ‖G^[M] z₁ - G^[M] z₀‖ ≤ 2 * r := by
    have h1 : ‖G^[M] z₁ - p‖ ≤ r := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hV_stay z₁ hz₁_V M)
    have h0 : ‖G^[M] z₀ - p‖ ≤ r := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hV_stay z₀ hz₀_V M)
    calc ‖G^[M] z₁ - G^[M] z₀‖ = ‖(G^[M] z₁ - p) - (G^[M] z₀ - p)‖ := by abel_nf
      _ ≤ ‖G^[M] z₁ - p‖ + ‖G^[M] z₀ - p‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  have hbd_M : nu (G^[M] z₁ - G^[M] z₀) ≤ Cu * (2 * r) :=
    (hnu_bd _).trans (mul_le_mul_of_nonneg_left hnorm_diff hCu_pos.le)
  linarith [hM M le_rfl, (hiter M).2]

private lemma isDiscreteLocallyLAS_of_isDiscreteAttractingPt {d : ℕ}
    {G : (Fin d → ℝ) → (Fin d → ℝ)} {p : Fin d → ℝ}
    (hatt : Dynamics.IsDiscreteAttractingPt G p) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable G p := by
  have hschur : (Dynamics.jacobianMatrix G p).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff]
    intro z hz
    rw [← Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
      ← Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix] at hz
    exact hatt.isDiscreteAttracting z hz
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable
    hatt.isFixedPt hatt.differentiableAt.hasFDerivAt (fun v ↦ by
      change (fderiv ℝ G p).toLinearMap v = Matrix.toLin' (Dynamics.jacobianMatrix G p) v
      rw [Dynamics.toLin'_jacobianMatrix]) hschur

/-- Under discrete hyperbolicity at `p`, topological LAS is equivalent to spectral attraction. -/
theorem isDiscreteLocallyLAS_iff_isDiscreteAttractingPt_of_hyperbolic {d : ℕ}
    {G : (Fin d → ℝ) → (Fin d → ℝ)} {p : Fin d → ℝ}
    (hhyp : Dynamics.IsDiscreteHyperbolicPt G p) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable G p ↔ Dynamics.IsDiscreteAttractingPt G p := by
  refine ⟨fun hlas ↦ ?_, isDiscreteLocallyLAS_of_isDiscreteAttractingPt⟩
  rw [Dynamics.isDiscreteAttractingPt_iff]
  refine ⟨hhyp.isFixedPt, hhyp.differentiableAt, ?_⟩
  intro z hz
  by_contra hlt
  push Not at hlt
  have hgt : 1 < ‖z‖ := lt_of_le_of_ne hlt (hhyp.isDiscreteHyperbolic z hz).symm
  have heig : ∃ μ ∈ Dynamics.complexifiedSpectrum
      (Matrix.toLin' (Dynamics.jacobianMatrix G p)), 1 < ‖μ‖ := by
    rw [← Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix]
    exact ⟨z, hz, hgt⟩
  exact not_isDiscreteLyapunovStable_of_exists_norm_gt_one hhyp.isFixedPt
    (hasFDerivAt_jacobianMatrix hhyp.differentiableAt) heig hlas.isDiscreteLyapunovStable

end ConeInstability

end Papers.arxiv_2505_11372
