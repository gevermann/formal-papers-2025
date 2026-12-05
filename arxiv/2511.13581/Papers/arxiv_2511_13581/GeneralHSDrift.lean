module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.UntransformedRealSDE

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Unconditional Proof of Lehmann's General Hubbard–Stratonovich Drift Theorem

Formalizes Section 5.3 (eq. `3.63`, `tex:2700-2712`) of Detlef Lehmann, *"Thermodynamics of the
Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation"*,
`arXiv:2511.13581v1`:

1. Exact Clifford degree-4 Pfaffian minor projection (`trace_majoranaQuadRaw_sq_mul_quartic`)
   and skew-symmetric Wick drift (`skew_wick_drift_entry`).
2. Second-moment (`lehmann_general_hs_drift_theorem`) and exponential-factorization
   (`lehmann_general_hs_drift_of_exp_factorization`) drift theorems under exponential-moment
   integrability `∃ c > 0, Integrable (fun ω ↦ Real.exp (c * ‖B₀ ω‖)) P`.
3. Gaussian exponential integrability for `mainStepDB` under `hubbardStepMeasure Γ`
   (`integrable_exp_mainStepDB`) and direct instantiation
   (`mainStepDB_general_hs_drift_of_exp_factorization`).

All results are proved under standard Lean axioms. Formalization notes: see `README.md`.
-/

public section

namespace Papers.arxiv_2511_13581

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped ENNReal NNReal

section UpstreamRef
private lemma majoranaQuadRaw_eq_raw {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : majoranaQuadRaw h =
    (4⁻¹ : ℂ) • ∑ x, ∑ y, h x y • (majoranaOp x * majoranaOp y) := rfl

private lemma siteGaussianMeasure_eq_raw (Γ : Type*) [Fintype Γ] :
    siteGaussianMeasure Γ = Measure.pi fun _ : Γ ↦ gaussianReal 0 1 := rfl

private lemma hubbardStepMeasure_eq_raw (Γ : Type*) [Fintype Γ] :
    hubbardStepMeasure Γ =
      (siteGaussianMeasure Γ).prod ((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ)) := rfl
end UpstreamRef

/-! ### Section 1: Unconditional Proof of Lehmann's General HS Drift Theorem -/

section GeneralHSDriftConjecture

private lemma skew_diag_zero_loc {ι : Type*} {M : Matrix ι ι ℂ} (hM : Mᵀ = -M) (i : ι) :
    M i i = 0 := by
  have h : M i i = -M i i := by simpa using congr_fun (congr_fun hM i) i
  exact (mul_eq_zero.mp (by linear_combination h)).resolve_left two_ne_zero

private lemma skew_entry_loc {ι : Type*} {M : Matrix ι ι ℂ} (hM : Mᵀ = -M) (i j : ι) :
    M j i = -M i j := by simpa using congr_fun (congr_fun hM i) j

private lemma trace_majorana_pair {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (x y : MajoranaIdx Γ) : Matrix.trace (majoranaOp x * majoranaOp y) =
      if x = y then (4 : ℂ) ^ Fintype.card Γ else 0 := by
  by_cases hxy : x = y
  · subst hxy; rw [majoranaOp_sq, fock_trace_one]; simp
  · simp only [hxy, ↓reduceIte]
    have htr : Matrix.trace (majoranaOp x * majoranaOp y) =
        -Matrix.trace (majoranaOp x * majoranaOp y) := by
      conv_lhs => rw [Matrix.trace_mul_comm (majoranaOp x), majoranaOp_mul_swap (Ne.symm hxy),
        Matrix.trace_neg]
    exact (mul_eq_zero.mp (by linear_combination htr)).resolve_left two_ne_zero

private lemma maj_aba {Γ : Type*} [Fintype Γ] [LinearOrder Γ] {a b : MajoranaIdx Γ} (h : a ≠ b) :
    majoranaOp a * majoranaOp b * majoranaOp a = -majoranaOp b := by
  rw [mul_assoc, majoranaOp_mul_swap h.symm, mul_neg, ← mul_assoc, majoranaOp_sq, one_mul]

private lemma trace_majorana_four {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (a b c d : MajoranaIdx Γ) :
    Matrix.trace (majoranaOp a * majoranaOp b * majoranaOp c * majoranaOp d) =
      ((if a = b then (1 : ℂ) else 0) * (if c = d then 1 else 0) -
        (if a = c then (1 : ℂ) else 0) * (if b = d then 1 else 0) +
        (if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0)) * (4 : ℂ) ^ Fintype.card Γ := by
  by_cases hab : a = b
  · subst hab; rw [majoranaOp_sq, one_mul, trace_majorana_pair c d]
    by_cases hcd : c = d <;> by_cases hac : a = c <;> by_cases had : a = d <;> simp_all [mul_comm]
  · by_cases hac : a = c
    · subst hac; rw [maj_aba hab, neg_mul, Matrix.trace_neg, trace_majorana_pair b d]
      by_cases hbd : b = d <;> by_cases had : a = d <;> by_cases hbc : b = a <;>
        simp_all [eq_comm]
    · by_cases had : a = d
      · subst had; rw [Matrix.trace_mul_comm _ (majoranaOp a), ← mul_assoc, ← mul_assoc,
          majoranaOp_sq, one_mul, trace_majorana_pair b c]; by_cases hbc : b = c <;> simp_all
      · by_cases hbc : b = c
        · subst hbc; rw [show majoranaOp a * majoranaOp b * majoranaOp b = majoranaOp a from by
            rw [mul_assoc, majoranaOp_sq, mul_one], trace_majorana_pair a d]; simp [hab, had]
        · by_cases hbd : b = d
          · subst hbd; rw [show majoranaOp a * majoranaOp b * majoranaOp c * majoranaOp b =
              majoranaOp a * (majoranaOp b * majoranaOp c * majoranaOp b) by simp only [mul_assoc],
              maj_aba hbc, mul_neg, Matrix.trace_neg, trace_majorana_pair a c]; simp [hab, hac]
          · by_cases hcd : c = d
            · subst hcd; rw [mul_assoc (majoranaOp a * majoranaOp b), majoranaOp_sq, mul_one,
                trace_majorana_pair a b]; simp [hab, hac]
            · have htr : Matrix.trace (majoranaOp a * majoranaOp b * majoranaOp c * majoranaOp d) =
                  -Matrix.trace (majoranaOp a * majoranaOp b * majoranaOp c * majoranaOp d) := by
                calc _ = Matrix.trace (majoranaOp d * (majoranaOp a * majoranaOp b *
                          majoranaOp c)) := Matrix.trace_mul_comm _ (majoranaOp d)
                  _ = -Matrix.trace (majoranaOp a * (majoranaOp d * majoranaOp b) *
                        majoranaOp c) := by
                      rw [← mul_assoc, ← mul_assoc, majoranaOp_mul_swap (Ne.symm had)]
                      simp only [neg_mul, Matrix.trace_neg, mul_assoc]
                  _ = Matrix.trace (majoranaOp a * majoranaOp b * (majoranaOp d * majoranaOp c)) :=
                      by rw [majoranaOp_mul_swap (Ne.symm hbd)]
                         simp only [mul_neg, neg_mul, Matrix.trace_neg, neg_neg, mul_assoc]
                  _ = -Matrix.trace (majoranaOp a * majoranaOp b * majoranaOp c *
                        majoranaOp d) := by
                      rw [majoranaOp_mul_swap (Ne.symm hcd)]
                      simp only [mul_neg, Matrix.trace_neg, ← mul_assoc]
              have h0 : Matrix.trace (majoranaOp a * majoranaOp b * majoranaOp c *
                  majoranaOp d) = 0 :=
                (mul_eq_zero.mp (by linear_combination htr)).resolve_left two_ne_zero
              rw [h0]; simp [hab, hac, had, hbc, hbd, hcd]

private lemma trace_majoranaQuadRaw_mul_pair {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {K : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hK : Kᵀ = -K) (a b : MajoranaIdx Γ) :
    Matrix.trace (majoranaQuadRaw K * (majoranaOp a * majoranaOp b)) =
      -(1 / 2 : ℂ) * K a b * (4 : ℂ) ^ Fintype.card Γ := by
  rw [majoranaQuadRaw_eq_raw, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
    Matrix.trace_sum]
  simp_rw [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, trace_majorana_four]
  have h2 (x y : MajoranaIdx Γ) :
      K x y * (((if x = y then (1 : ℂ) else 0) * (if a = b then 1 else 0) -
        (if x = a then (1 : ℂ) else 0) * (if y = b then 1 else 0) +
        (if x = b then (1 : ℂ) else 0) * (if y = a then 1 else 0)) * (4 : ℂ) ^ Fintype.card Γ) =
      (-(if x = a then (if y = b then K x y else 0) else 0) +
        (if x = b then (if y = a then K x y else 0) else 0)) * (4 : ℂ) ^ Fintype.card Γ := by
    rw [← mul_assoc]; by_cases hxy : x = y
    · subst hxy; rw [skew_diag_zero_loc hK x]; simp
    · simp only [hxy, ↓reduceIte, zero_mul, zero_sub]; split_ifs <;> simp
  simp_rw [h2, ← Finset.sum_mul]
  rw [show (∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ, (-(if x = a then (if y = b then K x y else 0)
      else 0) + (if x = b then (if y = a then K x y else 0) else 0))) = -K a b + K b a from by
    simp [Finset.sum_add_distrib, Finset.sum_neg_distrib], skew_entry_loc hK a b]; ring

/-- Exact Clifford degree-4 Pfaffian minor projection of `(majoranaQuadRaw K)^2` on Fock space:
for any skew-symmetric matrix $K^T = -K$ and pairwise distinct indices $x, y, z, w$,
$\mathrm{Tr}_{\mathcal{F}}((a^T K a / 4)^2 \, a_w a_z a_y a_x) =
\frac{1}{2}(K_{xy} K_{zw} - K_{xz} K_{yw} + K_{xw} K_{yz}) 4^{|\Gamma|}$. -/
theorem trace_majoranaQuadRaw_sq_mul_quartic {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {K : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hK : Kᵀ = -K)
    {x y z w : MajoranaIdx Γ} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    Matrix.trace ((majoranaQuadRaw K * majoranaQuadRaw K) *
        (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) =
      (1 / 2 : ℂ) * (K x y * K z w - K x z * K y w + K x w * K y z) *
        (4 : ℂ) ^ Fintype.card Γ := by
  let H := majoranaQuadRaw K
  have hc : H * majoranaOp w = majoranaOp w * H - ∑ u : MajoranaIdx Γ, K w u • majoranaOp u := by
    rw [← neg_majoranaQuadRaw_comm hK w]; simp only [neg_mul, mul_neg, H]; abel
  have hcomm_H2 : H * H * majoranaOp w = majoranaOp w * (H * H) -
      ∑ u : MajoranaIdx Γ, K w u • (majoranaOp u * H + H * majoranaOp u) := by
    have hm := congrArg (H * ·) hc; rw [← mul_assoc] at hm
    rw [hm, mul_sub, ← mul_assoc, hc, sub_mul, Finset.sum_mul, Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, Finset.sum_add_distrib, sub_add_eq_sub_sub,
      mul_assoc, H]
  have hanti_w : (majoranaOp z * majoranaOp y * majoranaOp x) * majoranaOp w =
      -(majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x) := by
    rw [mul_assoc (majoranaOp z * majoranaOp y), majoranaOp_mul_swap hxw, mul_neg,
      ← mul_assoc _ (majoranaOp w), mul_assoc (majoranaOp z), majoranaOp_mul_swap hyw, mul_neg,
      neg_mul, neg_neg, ← mul_assoc (majoranaOp z), majoranaOp_mul_swap hzw, neg_mul, neg_mul]
  have hstep : (2 : ℂ) * Matrix.trace ((H * H) *
        (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) =
      -∑ u : MajoranaIdx Γ, K w u * Matrix.trace (H * (majoranaOp z * majoranaOp y * majoranaOp x *
        majoranaOp u + majoranaOp u * majoranaOp z * majoranaOp y * majoranaOp x)) := by
    have h1 := congrArg (fun M ↦ Matrix.trace (M * (majoranaOp z * majoranaOp y * majoranaOp x)))
      hcomm_H2
    rw [sub_mul, Matrix.trace_sub, mul_assoc (majoranaOp w), Matrix.trace_mul_comm (majoranaOp w),
      mul_assoc (H * H) (majoranaOp z * majoranaOp y * majoranaOp x) (majoranaOp w), hanti_w,
      mul_neg, Matrix.trace_neg, Finset.sum_mul, Matrix.trace_sum] at h1
    simp_rw [show ∀ u : MajoranaIdx Γ, Matrix.trace (K w u • (majoranaOp u * H + H *
        majoranaOp u) * (majoranaOp z * majoranaOp y * majoranaOp x)) = K w u * Matrix.trace (H *
        (majoranaOp z * majoranaOp y * majoranaOp x * majoranaOp u +
          majoranaOp u * majoranaOp z * majoranaOp y * majoranaOp x)) from fun u ↦ by
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, add_mul, Matrix.trace_add,
        mul_assoc (majoranaOp u) H, Matrix.trace_mul_comm (majoranaOp u), Matrix.mul_add,
        Matrix.trace_add]; simp only [mul_assoc]] at h1
    simp only [mul_assoc] at h1 ⊢; linear_combination h1
  have hanti_u (u : MajoranaIdx Γ) : majoranaOp z * majoranaOp y * majoranaOp x * majoranaOp u +
      majoranaOp u * majoranaOp z * majoranaOp y * majoranaOp x =
      (if x = u then (2 : ℂ) else 0) • (majoranaOp z * majoranaOp y) -
      (if y = u then (2 : ℂ) else 0) • (majoranaOp z * majoranaOp x) +
      (if z = u then (2 : ℂ) else 0) • (majoranaOp y * majoranaOp x) := by
    rw [mul_assoc (majoranaOp z * majoranaOp y), eq_sub_of_add_eq (majoranaOp_clifford x u),
      mul_sub, mul_smul_comm, mul_one, ← mul_assoc (majoranaOp z * majoranaOp y),
      mul_assoc (majoranaOp z) (majoranaOp y), eq_sub_of_add_eq (majoranaOp_clifford y u)]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    rw [← mul_assoc (majoranaOp z) (majoranaOp u), eq_sub_of_add_eq (majoranaOp_clifford z u)]
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc]; abel
  have htr_u (u : MajoranaIdx Γ) : K w u * Matrix.trace (H * ((if x = u then (2 : ℂ) else 0) •
        (majoranaOp z * majoranaOp y) - (if y = u then (2 : ℂ) else 0) •
        (majoranaOp z * majoranaOp x) + (if z = u then (2 : ℂ) else 0) •
        (majoranaOp y * majoranaOp x))) = ((if u = x then -(K w u * K z y) else 0) -
        (if u = y then -(K w u * K z x) else 0) + (if u = z then -(K w u * K y x) else 0)) *
        (4 : ℂ) ^ Fintype.card Γ := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]; dsimp only [H]
    rw [trace_majoranaQuadRaw_mul_pair hK z y, trace_majoranaQuadRaw_mul_pair hK z x,
      trace_majoranaQuadRaw_mul_pair hK y x]
    by_cases hux : u = x
    · subst hux; simp [hxy, hxy.symm, hxz, hxz.symm]; ring
    · by_cases huy : u = y
      · subst huy; simp [hxy, hxy.symm, hyz, hyz.symm]; ring
      · by_cases huz : u = z
        · subst huz; simp [hxz, hxz.symm, hyz, hyz.symm]; ring
        · simp [hux, huy, huz, Ne.symm hux, Ne.symm huy, Ne.symm huz]
  simp_rw [hanti_u, htr_u, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ] at hstep
  simp only [↓reduceIte] at hstep
  rw [skew_entry_loc hK x w, skew_entry_loc hK y w, skew_entry_loc hK z w,
    skew_entry_loc hK y z, skew_entry_loc hK x z, skew_entry_loc hK x y] at hstep
  linear_combination hstep / 2

/-- Exact skew-symmetric Wick drift identity: for any $K^T = -K$ and $G^T = -G$,
$(K G K - \frac{1}{2}\mathrm{Tr}[G K]\,K)_{xw} = \frac{1}{2} \sum_{y, z}
(K_{xy} K_{zw} - K_{xz} K_{yw} + K_{xw} K_{yz}) G_{yz}$, where only indices $(x, y, z, w)$
with $x \ne w$, $y \ne z$, and $\{y, z\} \cap \{x, w\} = \emptyset$ contribute. -/
theorem skew_wick_drift_entry {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {K G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hK : Kᵀ = -K) (hG : Gᵀ = -G)
    (x w : MajoranaIdx Γ) :
    (K * G * K - (1 / 2 : ℂ) • (G * K).trace • K) x w =
      (1 / 2 : ℂ) * ∑ y : MajoranaIdx Γ, ∑ z : MajoranaIdx Γ,
        (if x ≠ w ∧ y ≠ z ∧ y ≠ x ∧ y ≠ w ∧ z ≠ x ∧ z ≠ w then
          (K x y * K z w - K x z * K y w + K x w * K y z) * G y z else 0) := by
  have h1 : ∑ y : MajoranaIdx Γ, ∑ z : MajoranaIdx Γ, (K x y * K z w) * G y z =
      (K * G * K) x w := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ y : MajoranaIdx Γ, ∑ z : MajoranaIdx Γ, (K x z * K y w) * G y z =
      -(K * G * K) x w := by
    rw [Finset.sum_comm]; simp_rw [show ∀ z y, (K x z * K y w) * G y z =
      -((K x z * K y w) * G z y) from fun z y ↦ by rw [skew_entry_loc hG y z]; ring,
      Finset.sum_neg_distrib, ← h1]
  have htr : ∑ y : MajoranaIdx Γ, ∑ z : MajoranaIdx Γ, K y z * G y z = -(G * K).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by
      rw [skew_entry_loc hG y z]; ring
  have hraw : (K * G * K - (1 / 2 : ℂ) • (G * K).trace • K) x w =
      (1 / 2 : ℂ) * ∑ y : MajoranaIdx Γ, ∑ z : MajoranaIdx Γ,
        (K x y * K z w - K x z * K y w + K x w * K y z) * G y z := by
    simp_rw [show ∀ y z, (K x y * K z w - K x z * K y w + K x w * K y z) * G y z =
      (K x y * K z w) * G y z - (K x z * K y w) * G y z + K x w * (K y z * G y z) from
      fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, htr]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hraw]; congr 1; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with h
  · rfl
  · simp only [not_and_or, ne_eq, not_not] at h
    rcases h with hxw | hyz | hyx | hyw | hzx | hzw
    · rw [hxw, skew_diag_zero_loc hK, skew_entry_loc hK w z, skew_entry_loc hK w y]; ring
    · rw [hyz, skew_diag_zero_loc hG, mul_zero]
    · rw [hyx, skew_diag_zero_loc hK]; ring
    · rw [hyw, skew_diag_zero_loc hK, skew_entry_loc hK z w]; ring
    · rw [hzx, skew_diag_zero_loc hK, skew_entry_loc hK x y]; ring
    · rw [hzw, skew_diag_zero_loc hK]; ring

private lemma trace_majoranaQuadRaw_sq_mul_hubbardInt {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {K G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hK : Kᵀ = -K) (hG : Gᵀ = -G)
    {x w : MajoranaIdx Γ} (hxw : x ≠ w) :
    ∑ y : MajoranaIdx Γ, ∑ z : MajoranaIdx Γ,
        (if x ≠ w ∧ y ≠ z ∧ y ≠ x ∧ y ≠ w ∧ z ≠ x ∧ z ≠ w then
          Matrix.trace ((majoranaQuadRaw K * majoranaQuadRaw K) *
            (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) * G y z else 0) =
      ((4 : ℂ) ^ Fintype.card Γ) * (K * G * K - (1 / 2 : ℂ) • (G * K).trace • K) x w := by
  have h1 (y z : MajoranaIdx Γ) :
      (if x ≠ w ∧ y ≠ z ∧ y ≠ x ∧ y ≠ w ∧ z ≠ x ∧ z ≠ w then
        Matrix.trace ((majoranaQuadRaw K * majoranaQuadRaw K) *
          (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) * G y z else 0) =
      ((4 : ℂ) ^ Fintype.card Γ * (1 / 2 : ℂ)) * (if x ≠ w ∧ y ≠ z ∧ y ≠ x ∧ y ≠ w ∧ z ≠ x ∧
        z ≠ w then (K x y * K z w - K x z * K y w + K x w * K y z) * G y z else 0) := by
    split_ifs with h
    · rw [trace_majoranaQuadRaw_sq_mul_quartic hK h.2.2.1.symm h.2.2.2.2.1.symm hxw
        h.2.1 h.2.2.2.1 h.2.2.2.2.2]; ring
    · simp
  simp_rw [h1, ← Finset.mul_sum]; rw [skew_wick_drift_entry hK hG x w, mul_assoc]

private lemma hubbardInt_eq_majoranaQuadRaw_sq {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (u : ℝ) :
    (hubbardInt (Γ := Γ) u) = ((u : ℂ) / 4 * (Fintype.card Γ : ℂ)) • (1 : FockMat Γ) +
      ((u : ℂ) / 2) • ∑ j : Γ, majoranaQuadRaw (chanD 1 1 j) * majoranaQuadRaw (chanD 1 1 j) := by
  have hq (j : Γ) : majoranaQuadRaw (chanD (Γ := Γ) 1 1 j) = (2⁻¹ : ℂ) • hsSiteOp1 1 j := by
    apply smul_right_injective (FockMat Γ) Complex.I_ne_zero
    have hch := majoranaQuad_chanD_eq (Γ := Γ) 1 1 j; simp only [Complex.ofReal_one, one_mul] at hch
    change Complex.I • majoranaQuadRaw (chanD (Γ := Γ) 1 1 j) = Complex.I • ((2⁻¹ : ℂ) •
      hsSiteOp1 1 j); rw [← majoranaQuadRaw_smul, ← majoranaQuad_eq_majoranaQuadRaw, hch, smul_smul]
    congr 1
  have hsq (j : Γ) :
      majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j) =
        (2 : ℂ) • (majoranaQuadRaw (chanD 1 1 j) * majoranaQuadRaw (chanD 1 1 j)) + 1 := by
    have hhs : hsSiteOp1 (Γ := Γ) 1 j = (2 : ℂ) • majoranaQuadRaw (chanD 1 1 j) := by
      rw [hq j, smul_smul]; norm_num
    rw [quartic_eq_hsSiteOp1 (Γ := Γ) (by norm_num : (1 : ℝ) ^ 2 = 1) j, hhs, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_smul]; norm_num
  rw [hubbardInt_eq_majorana]; simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum, smul_add, smul_smul]
  rw [add_comm]; congr 2; ring

private lemma trace_hubbardInt_weighted_G {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G)
    (u : ℝ) {x w : MajoranaIdx Γ} (hxw : x ≠ w) :
    ∑ y : MajoranaIdx Γ, ∑ z : MajoranaIdx Γ,
        (if x ≠ w ∧ y ≠ z ∧ y ≠ x ∧ y ≠ w ∧ z ≠ x ∧ z ≠ w then
          Matrix.trace (hubbardInt u *
            (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) * G y z else 0) =
      ((u : ℂ) / 2) * ((4 : ℂ) ^ Fintype.card Γ) * (DG G) x w := by
  have hterm (y z : MajoranaIdx Γ) :
      (if x ≠ w ∧ y ≠ z ∧ y ≠ x ∧ y ≠ w ∧ z ≠ x ∧ z ≠ w then
        Matrix.trace (hubbardInt u *
          (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) * G y z else 0) =
      ((u : ℂ) / 2) * ∑ j : Γ, (if x ≠ w ∧ y ≠ z ∧ y ≠ x ∧ y ≠ w ∧ z ≠ x ∧ z ≠ w then
        Matrix.trace ((majoranaQuadRaw (chanD 1 1 j) * majoranaQuadRaw (chanD 1 1 j)) *
          (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) * G y z else 0) := by
    split_ifs with h
    · have h1_tr : Matrix.trace ((1 : FockMat Γ) *
          (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) = 0 := by
        rw [Matrix.one_mul, trace_majorana_four w z y x]
        simp [hxw.symm, h.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2.symm]
      rw [hubbardInt_eq_majoranaQuadRaw_sq u, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        h1_tr, mul_zero, zero_add, Finset.sum_mul, Matrix.trace_sum, mul_assoc, Finset.sum_mul]
    · simp
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  simp_rw [trace_majoranaQuadRaw_sq_mul_hubbardInt (chanD_transpose 1 1 _) hG hxw, ← Finset.mul_sum]
  have hc := congr_fun (congr_fun ((chan_girsanov_cancel (Γ := Γ) (ν := (1 : ℂ)) (ε := (1 : ℂ))
    (by ring : (1 : ℂ) ^ 2 = 1) hG).1) x) w
  simp only [one_pow, one_mul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum] at hc
  rw [show ∑ j : Γ, (chanD 1 1 j * G * chanD 1 1 j - (1 / 2 : ℂ) • (G * chanD 1 1 j).trace •
      chanD 1 1 j) x w = DG G x w from by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]; exact hc]
  ring

section DriftTheoremIntegrals
open scoped Matrix.Norms.Operator

/-- Local `ENormedAddCommMonoid` instance on matrices from the operator norm. -/
private noncomputable local instance instENormFockDrift {α : Type*} [Fintype α] :
    ENormedAddCommMonoid (Matrix α α ℂ) := NormedAddCommGroup.toENormedAddCommMonoid

private lemma matrix_entry_norm_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) : ‖M i j‖ ≤ ‖M‖ := by
  have h1 : ‖(Pi.single j (1 : ℂ) : ι → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by by_cases hk : k = j <;> simp [hk]
  simpa [Matrix.mulVec_single] using (norm_le_pi_norm (M *ᵥ Pi.single j (1 : ℂ)) i).trans
    ((Matrix.linfty_opNorm_mulVec M (Pi.single j (1 : ℂ))).trans
      (mul_le_of_le_one_right (norm_nonneg M) h1))

private lemma norm_majoranaQuadRaw_le {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : ‖majoranaQuadRaw M‖ ≤
      ((4⁻¹ : ℝ) * ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
        ‖majoranaOp (Γ := Γ) x * majoranaOp y‖) * ‖M‖ := by
  rw [majoranaQuadRaw_eq_raw, norm_smul, show ‖(4⁻¹ : ℂ)‖ = (4⁻¹ : ℝ) by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ‖∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ, M x y • (majoranaOp x * majoranaOp y)‖
      ≤ ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ, ‖M x y • (majoranaOp x * majoranaOp y)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ, ‖majoranaOp x * majoranaOp y‖ * ‖M‖ :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left
            (matrix_entry_norm_le_opNorm M x y) (norm_nonneg _)
    _ = _ := by simp_rw [← Finset.sum_mul]

private lemma norm_drift_term_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    ‖B * G * B - (1 / 2 : ℂ) • (G * B).trace • B‖ ≤
      (‖G‖ + (1 / 2 : ℝ) * (Fintype.card (MajoranaIdx Γ) : ℝ) * ‖G‖) * ‖B‖ ^ 2 := by
  have htr : ‖(G * B).trace‖ ≤ (Fintype.card (MajoranaIdx Γ) : ℝ) * ‖G * B‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      matrix_entry_norm_le_opNorm _ i i).trans (by simp))
  have h1 : ‖B * G * B‖ ≤ ‖G‖ * ‖B‖ ^ 2 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_mul_le B G, norm_nonneg B, norm_nonneg G])
  have h2 : ‖(1 / 2 : ℂ) • (G * B).trace • B‖ ≤
      ((1 / 2 : ℝ) * (Fintype.card (MajoranaIdx Γ) : ℝ) * ‖G‖) * ‖B‖ ^ 2 := by
    rw [norm_smul, norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have htr' := htr.trans (mul_le_mul_of_nonneg_left (norm_mul_le G B) (Nat.cast_nonneg _))
    nlinarith [norm_nonneg B, htr']
  exact (norm_sub_le _ _).trans (by linear_combination h1 + h2)

private lemma continuous_majoranaQuadRaw {Γ : Type*} [Fintype Γ] [LinearOrder Γ] :
    Continuous (majoranaQuadRaw : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ → FockMat Γ) := by
  rw [show (majoranaQuadRaw : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ → FockMat Γ) =
      fun M ↦ (4⁻¹ : ℂ) • ∑ x, ∑ y, M x y • (majoranaOp x * majoranaOp y) from
    funext majoranaQuadRaw_eq_raw]
  exact Continuous.const_smul (continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦
    ((continuous_apply y).comp (continuous_apply (ι := MajoranaIdx Γ)
      (A := fun _ ↦ MajoranaIdx Γ → ℂ) x)).smul continuous_const) (4⁻¹ : ℂ)

private lemma continuous_drift_term {Γ : Type*} [Fintype Γ]
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : Continuous fun B :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ ↦ B * G * B - (1 / 2 : ℂ) • (G * B).trace • B :=
  ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id).sub
    (((continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp ((continuous_apply i).comp
      (continuous_const.matrix_mul continuous_id))).smul continuous_id).const_smul (1 / 2 : ℂ))

private noncomputable def quarticProj {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (x w : MajoranaIdx Γ) : FockMat Γ →L[ℝ] ℂ :=
  { toFun := fun M ↦ ∑ y : MajoranaIdx Γ, ∑ z : MajoranaIdx Γ,
      (if x ≠ w ∧ y ≠ z ∧ y ≠ x ∧ y ≠ w ∧ z ≠ x ∧ z ≠ w then
        Matrix.trace (M * (majoranaOp w * majoranaOp z * majoranaOp y * majoranaOp x)) * G y z
      else 0)
    map_add' := fun _ _ ↦ by
      simp_rw [Matrix.add_mul, Matrix.trace_add, add_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    map_smul' := fun _ _ ↦ by
      simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    cont := continuous_finsetSum _ fun y _ ↦ continuous_finsetSum _ fun z _ ↦ by
      split_ifs with h
      · exact (continuous_finsetSum _ fun i₁ _ ↦ continuous_finsetSum _ fun i₂ _ ↦
          ((continuous_apply i₂).comp (continuous_apply (ι := Finset (SpinSite Γ))
            (A := fun _ ↦ Finset (SpinSite Γ) → ℂ) i₁)).mul continuous_const).mul continuous_const
      · exact continuous_const }

private lemma quarticProj_smul {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (x w : MajoranaIdx Γ) (a : ℂ) (M : FockMat Γ) :
    quarticProj G x w (a • M) = a * quarticProj G x w M := by
  dsimp only [quarticProj, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma quarticProj_one {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) {x w : MajoranaIdx Γ} (hxw : x ≠ w) :
    quarticProj G x w (1 : FockMat Γ) = 0 :=
  Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ by
    split_ifs with h
    · rw [Matrix.one_mul, trace_majorana_four w z y x]
      simp [Ne.symm hxw, h.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2.symm]
    · rfl

/-- General Hubbard–Stratonovich drift identity: for any measure space `(Ω, P)` and
square-integrable random skew-symmetric matrix `B : Ω → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ`
whose quadratic Majorana operator $dQ(\omega) = i\sqrt{u}\,\frac{1}{4} a^T B(\omega) a$ matches
$-dt\,H_{\mathrm{int}}$ in second moment up to a scalar multiple of the identity,
$\mathbb{E}[B G B - \frac{1}{2}\mathrm{Tr}[G B] B] = dt\,D G$ for every skew-symmetric $G$. -/
theorem lehmann_general_hs_drift_theorem {Γ Ω : Type*} [Fintype Γ] [LinearOrder Γ]
    [MeasurableSpace Ω] (P : Measure Ω)
    {B : Ω → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ}
    (hB_meas : AEStronglyMeasurable B P) (hB_sq : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P)
    (hskew : ∀ ω, (B ω)ᵀ = -B ω)
    {u : ℝ} (hu : u ≠ 0) {sqrtU dt c : ℂ} (hsu : sqrtU ^ 2 = (u : ℂ))
    (hdQ : let dQ : Ω → FockMat Γ := fun ω ↦ (Complex.I * sqrtU) • majoranaQuadRaw (B ω)
      (1 / 2 : ℂ) • ∫ ω, dQ ω * dQ ω ∂P = -(dt : ℂ) • hubbardInt u + c • (1 : FockMat Γ))
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    ∫ ω, (B ω * G * B ω - (1 / 2 : ℂ) • (G * B ω).trace • B ω) ∂P = dt • DG G := by
  let dQ : Ω → FockMat Γ := fun ω ↦ (Complex.I * sqrtU) • majoranaQuadRaw (B ω)
  let Cq : ℝ := (4⁻¹ : ℝ) * ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
    ‖majoranaOp (Γ := Γ) x * majoranaOp y‖
  have hdQ_int : Integrable (fun ω ↦ dQ ω * dQ ω) P := by
    refine (hB_sq.const_mul ((‖Complex.I * sqrtU‖ * Cq) ^ 2)).mono'
      (((continuous_majoranaQuadRaw.const_smul (Complex.I * sqrtU)).mul
        (continuous_majoranaQuadRaw.const_smul (Complex.I * sqrtU))).comp_aestronglyMeasurable
        hB_meas) (.of_forall fun ω ↦ ?_)
    have hn : ‖dQ ω‖ ≤ (‖Complex.I * sqrtU‖ * Cq) * ‖B ω‖ := by
      dsimp only [dQ]; rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_majoranaQuadRaw_le (B ω)) (norm_nonneg _)
    exact (norm_mul_le _ _).trans (by
      rw [← mul_pow, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have hdrift_int : Integrable (fun ω ↦ B ω * G * B ω - (1 / 2 : ℂ) • (G * B ω).trace • B ω) P :=
    (hB_sq.const_mul (‖G‖ + (1 / 2 : ℝ) * (Fintype.card (MajoranaIdx Γ) : ℝ) * ‖G‖)).mono'
      ((continuous_drift_term G).comp_aestronglyMeasurable hB_meas)
      (.of_forall fun ω ↦ norm_drift_term_le (B ω) G)
  have hdQ_sq (ω : Ω) :
      dQ ω * dQ ω = (-u : ℂ) • (majoranaQuadRaw (B ω) * majoranaQuadRaw (B ω)) := by
    dsimp only [dQ]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1
    rw [show (Complex.I * sqrtU) * (Complex.I * sqrtU) = Complex.I ^ 2 * sqrtU ^ 2 by ring,
      Complex.I_sq, hsu]; ring
  ext x w
  let proj : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M x w, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply w).comp (continuous_apply x) }
  by_cases hxw : x = w
  · subst hxw
    have hL_zero : ∀ ω, (B ω * G * B ω - (1 / 2 : ℂ) • (G * B ω).trace • B ω) x x = 0 := fun ω ↦
      skew_diag_zero_loc (by
        rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
          Matrix.transpose_mul, Matrix.transpose_mul, hskew ω, hG]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, smul_neg, Matrix.mul_assoc]; module) x
    rw [Matrix.smul_apply, skew_diag_zero_loc (DG_transpose G) x, smul_zero]
    change proj (∫ ω, (B ω * G * B ω - (1 / 2 : ℂ) • (G * B ω).trace • B ω) ∂P) = 0
    exact (proj.integral_comp_comm hdrift_int).symm.trans
      (integral_eq_zero_of_ae (.of_forall hL_zero))
  · have h0 : quarticProj G x w ((1 / 2 : ℂ) • ∫ ω, dQ ω * dQ ω ∂P) =
        quarticProj G x w (-(dt : ℂ) • hubbardInt u + c • (1 : FockMat Γ)) :=
      congrArg (quarticProj G x w) hdQ
    have hQeq : (1 / 2 : ℂ) * ∫ ω, quarticProj G x w (dQ ω * dQ ω) ∂P =
        -(dt : ℂ) * quarticProj G x w (hubbardInt u) := by
      rw [quarticProj_smul, map_add, quarticProj_smul, quarticProj_smul, quarticProj_one G hxw,
        mul_zero, add_zero] at h0
      exact (congrArg ((1 / 2 : ℂ) * ·) ((quarticProj G x w).integral_comp_comm hdQ_int)).trans h0
    have hterm (ω : Ω) : quarticProj G x w (dQ ω * dQ ω) = ((-u : ℂ) * (4 : ℂ) ^ Fintype.card Γ) *
        (B ω * G * B ω - (1 / 2 : ℂ) • (G * B ω).trace • B ω) x w := by
      rw [hdQ_sq ω, quarticProj_smul]
      dsimp only [quarticProj, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [trace_majoranaQuadRaw_sq_mul_hubbardInt (hskew ω) hG hxw]; ring
    simp_rw [hterm, integral_const_mul] at hQeq
    dsimp only [quarticProj, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at hQeq
    have hproj : (∫ ω, (B ω * G * B ω - (1 / 2 : ℂ) • (G * B ω).trace • B ω) x w ∂P) =
        (∫ ω, (B ω * G * B ω - (1 / 2 : ℂ) • (G * B ω).trace • B ω) ∂P) x w :=
      (proj.integral_comp_comm hdrift_int : _)
    rw [hproj, trace_hubbardInt_weighted_G hG u hxw] at hQeq
    have hQeq' : (-(u : ℂ) / 2 * (4 : ℂ) ^ Fintype.card Γ) *
          (∫ ω, (B ω * G * B ω - (1 / 2 : ℂ) • (G * B ω).trace • B ω) ∂P) x w =
        (-(u : ℂ) / 2 * (4 : ℂ) ^ Fintype.card Γ) * (dt • DG G) x w := by
      simp only [Matrix.smul_apply, smul_eq_mul] at hQeq ⊢; linear_combination hQeq
    exact mul_left_cancel₀ (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr hu)) two_ne_zero) (pow_ne_zero _ (by norm_num))) hQeq'

private lemma unit_opNorm_le_one {α : Type*} [Fintype α] [DecidableEq α] :
    ‖(1 : Matrix α α ℂ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]; exact_mod_cast Finset.sup_le fun i _ ↦ by
    simpa [Matrix.one_apply] using (Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : i = j <;> simp [Matrix.one_apply, h] :
      ∑ j : α, ‖(1 : Matrix α α ℂ) i j‖₊ = ∑ j : α, if i = j then (1 : ℝ≥0) else 0).le

private lemma cexp_smul_one_eq_exp_matrix {α : Type*} [Fintype α] [DecidableEq α] (z : ℂ) :
    Complex.exp z • (1 : Matrix α α ℂ) = NormedSpace.exp (z • (1 : Matrix α α ℂ)) := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  ext a b; by_cases hab : a = b <;> simp [hab, Pi.exp_def, Complex.exp_eq_exp_ℂ]

private lemma exp_rem_tendsto_of_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rem : ℝ → Matrix ι ι ℂ} {δ₀ K : ℝ} (hδ₀ : 0 < δ₀) (g : ℝ → ℝ)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hb : ∀ dt ∈ Set.Ioo (0 : ℝ) (min δ₀ 1), ‖rem dt‖ ≤ K * (dt * g dt)) :
    Tendsto (fun dt : ℝ ↦ (dt : ℂ)⁻¹ • rem dt) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  change Tendsto (fun dt : ℝ ↦ ((dt : ℂ)⁻¹ • rem dt) i j) (𝓝[>] 0) (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hg.const_mul K)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ zero_lt_one)] with dt hdt
  refine (matrix_entry_norm_le_opNorm _ i j).trans ?_
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hdt.1.le]
  exact (mul_le_mul_of_nonneg_left (hb dt hdt) (inv_nonneg.mpr hdt.1.le)).trans_eq
    (by field_simp [hdt.1.ne'])

private lemma norm_exp_sub_quadratic_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (X : 𝔸) :
    ‖NormedSpace.exp X - (1 + X + (2⁻¹ : ℂ) • (X * X))‖ ≤ ‖X‖ ^ 3 * Real.exp ‖X‖ := by
  let f : ℕ → 𝔸 := fun n ↦ ((Nat.factorial n : ℂ)⁻¹) • X ^ n
  have hf_sum : HasSum f (NormedSpace.exp X) := by
    simpa only [f] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X)
  have hf3 : HasSum (fun n ↦ f (n + 3)) (NormedSpace.exp X - ∑ m ∈ Finset.range 3, f m) :=
    (hasSum_nat_add_iff' 3).mpr hf_sum
  have hpart : ∑ m ∈ Finset.range 3, f m = 1 + X + (2⁻¹ : ℂ) • (X * X) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one, Nat.factorial_two,
      Nat.cast_ofNat, pow_two]
  rw [← hpart, ← hf3.tsum_eq]
  have hnorm_sum : Summable fun n ↦ ‖f (n + 3)‖ :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).comp_injective (add_left_injective 3)
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  have hrhs : HasSum (fun n : ℕ ↦ ‖X‖ ^ 3 * (((Nat.factorial n : ℝ)⁻¹) * ‖X‖ ^ n))
      (‖X‖ ^ 3 * Real.exp ‖X‖) := by
    have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
    rw [← Real.exp_eq_exp_ℝ] at hr
    simpa only [smul_eq_mul] using hr.mul_left (‖X‖ ^ 3)
  refine (hnorm_sum.tsum_le_tsum (fun n ↦ ?_) hrhs.summable).trans_eq hrhs.tsum_eq
  have hpow : ‖X ^ (n + 3)‖ ≤ ‖X‖ ^ 3 * ‖X‖ ^ n := by
    rw [add_comm n 3, pow_add]
    refine (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le' X (Nat.succ_pos 2)) ?_
      (norm_nonneg _) (pow_nonneg (norm_nonneg _) 3))
    cases n with
    | zero => simpa only [pow_zero] using h1
    | succ m => exact norm_pow_le' X m.succ_pos
  have hfac : Nat.factorial n ≤ Nat.factorial (n + 3) := Nat.factorial_le (Nat.le_add_right n 3)
  have hrat : ‖((Nat.factorial (n + 3) : ℂ)⁻¹)‖ = ((Nat.factorial (n + 3) : ℝ)⁻¹) := by
    rw [norm_inv, Complex.norm_natCast]
  calc ‖f (n + 3)‖
      = ‖((Nat.factorial (n + 3) : ℂ)⁻¹)‖ * ‖X ^ (n + 3)‖ := norm_smul _ _
    _ = ((Nat.factorial (n + 3) : ℝ)⁻¹) * ‖X ^ (n + 3)‖ := by rw [hrat]
    _ ≤ ((Nat.factorial n : ℝ)⁻¹) * (‖X‖ ^ 3 * ‖X‖ ^ n) := by
        refine mul_le_mul ?_ hpow (norm_nonneg _) (by positivity)
        exact inv_anti₀ (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast hfac)
    _ = ‖X‖ ^ 3 * (((Nat.factorial n : ℝ)⁻¹) * ‖X‖ ^ n) := by ring

private lemma integrable_norm_pow_of_exp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) {f : Ω → E} (hf : AEStronglyMeasurable f P)
    {c : ℝ} (hc : 0 < c) (hexp : Integrable (fun ω ↦ Real.exp (c * ‖f ω‖)) P) (p : ℕ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
  refine (hexp.const_mul (((p : ℝ) / c) ^ p)).mono' (hf.norm.pow p) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
  have h := rpow_abs_le_mul_exp_abs ‖f ω‖ (Nat.cast_nonneg p) hc.ne'
  simpa only [abs_norm, abs_of_pos hc, Real.rpow_natCast] using h

private lemma integrable_norm_pow_mul_exp_half_of_exp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) {f : Ω → E} (hf : AEStronglyMeasurable f P)
    {c : ℝ} (hc : 0 < c) (hexp : Integrable (fun ω ↦ Real.exp (c * ‖f ω‖)) P) (p : ℕ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ p * Real.exp ((c / 2) * ‖f ω‖)) P := by
  have hc2 : 0 < c / 2 := half_pos hc
  refine (hexp.const_mul (((p : ℝ) / (c / 2)) ^ p)).mono'
    ((hf.norm.pow p).mul (Real.continuous_exp.comp_aestronglyMeasurable
      (hf.norm.const_mul (c / 2)))) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) p) (Real.exp_pos _).le)]
  have h := rpow_abs_le_mul_exp_abs ‖f ω‖ (Nat.cast_nonneg p) hc2.ne'
  simp only [abs_norm, abs_of_pos hc2, Real.rpow_natCast] at h
  calc ‖f ω‖ ^ p * Real.exp ((c / 2) * ‖f ω‖)
      ≤ (((p : ℝ) / (c / 2)) ^ p * Real.exp ((c / 2) * ‖f ω‖)) * Real.exp ((c / 2) * ‖f ω‖) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = ((p : ℝ) / (c / 2)) ^ p * Real.exp (c * ‖f ω‖) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Asymptotic exponential-factorization form of the general Hubbard–Stratonovich drift identity:
for any random skew-symmetric matrix `B₀` with finite exponential moment
`∃ c > 0, Integrable (fun ω ↦ Real.exp (c * ‖B₀ ω‖)) P` on a probability space `(Ω, P)` whose
exponential factorization $\mathbb{E}[\exp(-\sqrt{dt}\,dQ_0)]$ matches
$e^{c_0 dt} e^{-dt H_{\mathrm{int}}}$ up to $o(dt)$ as $dt \to 0^+$, the limiting Girsanov drift
$\mathbb{E}[B_0 G B_0 - \frac{1}{2}\mathrm{Tr}[G B_0] B_0]$ equals $DG$ unconditionally. -/
theorem lehmann_general_hs_drift_of_exp_factorization {Γ Ω : Type*} [Fintype Γ] [LinearOrder Γ]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {B₀ : Ω → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ}
    (hB_meas : AEStronglyMeasurable B₀ P)
    (hB_exp : ∃ c : ℝ, 0 < c ∧ Integrable (fun ω ↦ Real.exp (c * ‖B₀ ω‖)) P)
    (hskew : ∀ ω, (B₀ ω)ᵀ = -B₀ ω)
    {u : ℝ} (hu : u ≠ 0) {sqrtU c₀ : ℂ} (hsu : sqrtU ^ 2 = (u : ℂ))
    (hlim : let dQ₀ : Ω → FockMat Γ := fun ω ↦ (Complex.I * sqrtU) • majoranaQuadRaw (B₀ ω)
      Tendsto (fun dt : ℝ ↦ (dt : ℂ)⁻¹ •
          (∫ ω, NormedSpace.exp (-((Real.sqrt dt : ℂ) • dQ₀ ω)) ∂P -
            Complex.exp (c₀ * (dt : ℂ)) • NormedSpace.exp (-(dt : ℂ) • hubbardInt u)))
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    ∫ ω, (B₀ ω * G * B₀ ω - (1 / 2 : ℂ) • (G * B₀ ω).trace • B₀ ω) ∂P = DG G := by
  let dQ₀ : Ω → FockMat Γ := fun ω ↦ (Complex.I * sqrtU) • majoranaQuadRaw (B₀ ω)
  obtain ⟨cB, hcB_pos, hcB_exp⟩ := hB_exp
  let Cq : ℝ := (4⁻¹ : ℝ) * ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ,
    ‖majoranaOp (Γ := Γ) x * majoranaOp y‖
  let Kq : ℝ := max (‖Complex.I * sqrtU‖ * Cq) 1
  have hKq_pos : 0 < Kq := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdQ_meas : AEStronglyMeasurable dQ₀ P :=
    (continuous_majoranaQuadRaw.const_smul (Complex.I * sqrtU)).comp_aestronglyMeasurable hB_meas
  have hdQ_norm (ω : Ω) : ‖dQ₀ ω‖ ≤ Kq * ‖B₀ ω‖ := by
    dsimp only [dQ₀]; rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_majoranaQuadRaw_le (B₀ ω)) (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hB_pow_int (p : ℕ) : Integrable (fun ω ↦ ‖B₀ ω‖ ^ p) P :=
    integrable_norm_pow_of_exp P hB_meas hcB_pos hcB_exp p
  have hB_sq_int : Integrable (fun ω ↦ ‖B₀ ω‖ ^ 2) P := hB_pow_int 2
  have hdQ_int : Integrable dQ₀ P :=
    ((hB_pow_int 1).const_mul Kq).mono' hdQ_meas (.of_forall fun ω ↦ by
      simpa only [pow_one] using hdQ_norm ω)
  have hdQ_sq_int : Integrable (fun ω ↦ dQ₀ ω * dQ₀ ω) P :=
    ((hB_pow_int 2).const_mul (Kq ^ 2)).mono' (hdQ_meas.mul hdQ_meas) (.of_forall fun ω ↦
      (norm_mul_le _ _).trans (by
        rw [← sq]; exact (pow_le_pow_left₀ (norm_nonneg _) (hdQ_norm ω) 2).trans_eq
          (mul_pow _ _ 2)))
  let A : FockMat Γ := c₀ • (1 : FockMat Γ) - hubbardInt u
  let δ₀ : ℝ := (cB / (2 * Kq)) ^ 2
  have hδ₀_pos : 0 < δ₀ := pow_pos (div_pos hcB_pos (by positivity)) 2
  let rem₁ : ℝ → FockMat Γ := fun dt ↦ ∫ ω, (NormedSpace.exp (-((Real.sqrt dt : ℂ) • dQ₀ ω)) -
    ((1 : FockMat Γ) - (Real.sqrt dt : ℂ) • dQ₀ ω +
      ((2⁻¹ * dt : ℝ) : ℂ) • (dQ₀ ω * dQ₀ ω))) ∂P
  let rem₂ : ℝ → FockMat Γ :=
    fun dt ↦ NormedSpace.exp ((dt : ℂ) • A) - ((1 : FockMat Γ) + (dt : ℂ) • A)
  have hsqrt_le {dt : ℝ} (hdt : dt ∈ Set.Ioo 0 (min δ₀ 1)) : Real.sqrt dt * Kq ≤ cB / 2 := by
    have hlt : Real.sqrt dt < cB / (2 * Kq) := by
      rw [← Real.sqrt_sq (div_pos hcB_pos (by positivity)).le]
      exact Real.sqrt_lt_sqrt hdt.1.le (lt_of_lt_of_le hdt.2 (min_le_left _ _))
    have hmul := (mul_lt_mul_of_pos_right hlt hKq_pos).le
    rwa [show cB / (2 * Kq) * Kq = cB / 2 by field_simp] at hmul
  have hexp_dom_int {dt : ℝ} (hdt : dt ∈ Set.Ioo 0 (min δ₀ 1)) :
      Integrable (fun ω ↦ Real.exp (Real.sqrt dt * Kq * ‖B₀ ω‖)) P := by
    refine (hcB_exp.add (integrable_const (1 : ℝ))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        (hB_meas.norm.const_mul (Real.sqrt dt * Kq))) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    have hle : Real.sqrt dt * Kq * ‖B₀ ω‖ ≤ cB * ‖B₀ ω‖ :=
      mul_le_mul_of_nonneg_right ((hsqrt_le hdt).trans (half_le_self hcB_pos.le)) (norm_nonneg _)
    exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right zero_le_one)
  have hdiff_eq : ∀ dt ∈ Set.Ioo (0 : ℝ) (min δ₀ 1),
      (∫ ω, NormedSpace.exp (-((Real.sqrt dt : ℂ) • dQ₀ ω)) ∂P -
          Complex.exp (c₀ * (dt : ℂ)) • NormedSpace.exp (-(dt : ℂ) • hubbardInt u)) =
        rem₁ dt - (Real.sqrt dt : ℂ) • ∫ ω, dQ₀ ω ∂P +
          (dt : ℂ) • ((1 / 2 : ℂ) • ∫ ω, dQ₀ ω * dQ₀ ω ∂P - A) - rem₂ dt := by
    intro dt hdt
    have hexp_int : Integrable (fun ω ↦ NormedSpace.exp (-((Real.sqrt dt : ℂ) • dQ₀ ω))) P := by
      refine (hexp_dom_int hdt).mono'
        (((NormedSpace.contDiff_exp (k := (⊤ : ℕ∞)) ℂ (A := FockMat Γ)).continuous
          ).comp_aestronglyMeasurable (hdQ_meas.const_smul (Real.sqrt dt : ℂ)).neg)
        (.of_forall fun ω ↦ (TauCeti.norm_exp_le_exp_norm unit_opNorm_le_one _).trans ?_)
      rw [Real.exp_le_exp, norm_neg, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg dt), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdQ_norm ω) (Real.sqrt_nonneg dt)
    have hrem₁_eq : rem₁ dt = (∫ ω, NormedSpace.exp (-((Real.sqrt dt : ℂ) • dQ₀ ω)) ∂P) -
        ((1 : FockMat Γ) - (Real.sqrt dt : ℂ) • ∫ ω, dQ₀ ω ∂P +
          (dt : ℂ) • ((1 / 2 : ℂ) • ∫ ω, dQ₀ ω * dQ₀ ω ∂P)) := by
      have hf₁ : Integrable (fun ω ↦ (Real.sqrt dt : ℂ) • dQ₀ ω) P :=
        Integrable.smul (Real.sqrt dt : ℂ) hdQ_int
      have hf₂ : Integrable (fun ω ↦ ((2⁻¹ * dt : ℝ) : ℂ) • (dQ₀ ω * dQ₀ ω)) P :=
        Integrable.smul ((2⁻¹ * dt : ℝ) : ℂ) hdQ_sq_int
      have hsub : Integrable (fun ω ↦ (1 : FockMat Γ) - (Real.sqrt dt : ℂ) • dQ₀ ω) P :=
        (integrable_const _).sub hf₁
      dsimp only [rem₁]
      rw [integral_sub hexp_int (by exact hsub.add hf₂), integral_add hsub hf₂,
        integral_sub (integrable_const _) hf₁]
      simp only [integral_const, probReal_univ, one_smul, integral_smul, smul_smul]
      congr 2; congr 1; push_cast; ring
    have hRHS_exp : Complex.exp (c₀ * (dt : ℂ)) • NormedSpace.exp (-(dt : ℂ) • hubbardInt u) =
        NormedSpace.exp ((dt : ℂ) • A) := by
      have hcomm : Commute ((c₀ * (dt : ℂ)) • (1 : FockMat Γ)) (-(dt : ℂ) • hubbardInt u) := by
        rw [Commute, SemiconjBy, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      rw [← smul_one_mul (Complex.exp (c₀ * (dt : ℂ))), cexp_smul_one_eq_exp_matrix,
        ← Matrix.exp_add_of_commute _ _ hcomm]
      congr 1; ext i j
      simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hrem₁_eq, hRHS_exp]; dsimp only [rem₂]; simp only [smul_sub]; abel
  let M3 : ℝ := ∫ ω, ‖B₀ ω‖ ^ 3 * Real.exp ((cB / 2) * ‖B₀ ω‖) ∂P
  have hM3_int : Integrable (fun ω ↦ ‖B₀ ω‖ ^ 3 * Real.exp ((cB / 2) * ‖B₀ ω‖)) P :=
    integrable_norm_pow_mul_exp_half_of_exp P hB_meas hcB_pos hcB_exp 3
  have hrem₁_tendsto : Tendsto (fun dt : ℝ ↦ (dt : ℂ)⁻¹ • rem₁ dt) (𝓝[>] 0) (𝓝 0) := by
    refine exp_rem_tendsto_of_bound (K := Kq ^ 3 * M3) hδ₀_pos Real.sqrt (by simpa using
      ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds))
      fun dt hdt ↦ ?_
    have hsq_half := hsqrt_le hdt
    have hae : ∀ ω, ‖NormedSpace.exp (-((Real.sqrt dt : ℂ) • dQ₀ ω)) - ((1 : FockMat Γ) -
          (Real.sqrt dt : ℂ) • dQ₀ ω + ((2⁻¹ * dt : ℝ) : ℂ) • (dQ₀ ω * dQ₀ ω))‖ ≤
        (Kq ^ 3 * (dt * Real.sqrt dt)) * (‖B₀ ω‖ ^ 3 * Real.exp ((cB / 2) * ‖B₀ ω‖)) := fun ω ↦ by
      let X : FockMat Γ := -((Real.sqrt dt : ℂ) • dQ₀ ω)
      have hXn : ‖X‖ ≤ Real.sqrt dt * Kq * ‖B₀ ω‖ := by
        dsimp only [X]; rw [norm_neg, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg dt), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hdQ_norm ω) (Real.sqrt_nonneg dt)
      have hXX : (2⁻¹ : ℂ) • (X * X) = ((2⁻¹ * dt : ℝ) : ℂ) • (dQ₀ ω * dQ₀ ω) := by
        dsimp only [X]; rw [neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_smul, mul_assoc (2⁻¹ : ℂ), show (Real.sqrt dt : ℂ) * (Real.sqrt dt : ℂ) =
            (dt : ℂ) from by exact_mod_cast Real.mul_self_sqrt hdt.1.le]; push_cast; rfl
      have hT := norm_exp_sub_quadratic_le unit_opNorm_le_one X
      rw [hXX, show (1 : FockMat Γ) + X = 1 - (Real.sqrt dt : ℂ) • dQ₀ ω from
        sub_eq_add_neg _ _] at hT
      have hpow : ‖X‖ ^ 3 ≤ (Real.sqrt dt * Kq * ‖B₀ ω‖) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg X) hXn 3
      have hexp_le : Real.exp ‖X‖ ≤ Real.exp ((cB / 2) * ‖B₀ ω‖) := by
        rw [Real.exp_le_exp]
        exact hXn.trans (mul_le_mul_of_nonneg_right hsq_half (norm_nonneg _))
      refine hT.trans ((mul_le_mul hpow hexp_le (Real.exp_pos _).le (by positivity)).trans_eq ?_)
      rw [mul_pow, mul_pow, pow_succ (Real.sqrt dt) 2, pow_two, Real.mul_self_sqrt hdt.1.le]; ring
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (hM3_int.const_mul _) (.of_forall hae)).trans_eq (by
        rw [integral_const_mul]; dsimp only [M3]; ring))
  have hrem₂_tendsto : Tendsto (fun dt : ℝ ↦ (dt : ℂ)⁻¹ • rem₂ dt) (𝓝[>] 0) (𝓝 0) := by
    refine exp_rem_tendsto_of_bound
      (K := ‖A‖ ^ 3 * Real.exp ‖A‖ + (2⁻¹ : ℝ) * ‖A‖ ^ 2) hδ₀_pos id
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := (0 : ℝ))).tendsto)
      fun dt hdt ↦ ?_
    let X : FockMat Γ := (dt : ℂ) • A
    have hXn : ‖X‖ = dt * ‖A‖ := by
      dsimp only [X]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hdt.1.le]
    have hdt_le : dt ≤ 1 := (lt_of_lt_of_le hdt.2 (min_le_right _ _)).le
    have h2 : ‖(2⁻¹ : ℂ) • (X * X)‖ ≤ (2⁻¹ : ℝ) * (dt * ‖A‖) ^ 2 := by
      rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num, ← hXn]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (by rw [sq])) (by norm_num)
    have hexp_le : Real.exp (dt * ‖A‖) ≤ Real.exp ‖A‖ := by
      rw [Real.exp_le_exp]; exact mul_le_of_le_one_left (norm_nonneg A) hdt_le
    calc ‖rem₂ dt‖ = ‖(NormedSpace.exp X - (1 + X + (2⁻¹ : ℂ) • (X * X))) +
          (2⁻¹ : ℂ) • (X * X)‖ := by dsimp only [rem₂, X]; congr 1; abel
      _ ≤ ‖X‖ ^ 3 * Real.exp ‖X‖ + (2⁻¹ : ℝ) * (dt * ‖A‖) ^ 2 :=
          (norm_add_le _ _).trans (add_le_add (norm_exp_sub_quadratic_le unit_opNorm_le_one X) h2)
      _ = (dt * ‖A‖) ^ 3 * Real.exp (dt * ‖A‖) + (2⁻¹ : ℝ) * (dt * ‖A‖) ^ 2 := by rw [hXn]
      _ ≤ (dt ^ 2 * ‖A‖ ^ 3) * Real.exp ‖A‖ + (2⁻¹ : ℝ) * (dt ^ 2 * ‖A‖ ^ 2) := by
          rw [mul_pow, mul_pow (dt : ℝ)]
          exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right
            (by nlinarith [hdt.1, hdt_le]) (by positivity)) hexp_le (Real.exp_pos _).le
            (by positivity)) (by ring_nf; rfl)
      _ = (‖A‖ ^ 3 * Real.exp ‖A‖ + (2⁻¹ : ℝ) * ‖A‖ ^ 2) * (dt * id dt) := by
          simp only [id]; ring
  have hsqrt_tendsto : Tendsto (fun dt : ℝ ↦ (Real.sqrt dt : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((Complex.continuous_ofReal.comp
      Real.continuous_sqrt).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdQ_zero : ∫ ω, dQ₀ ω ∂P = 0 := by
    have hq := hsqrt_tendsto.smul (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ (1 / 2 : ℂ) • ∫ ω, dQ₀ ω * dQ₀ ω ∂P - A) (𝓝[>] 0) (𝓝 _))
    rw [zero_smul] at hq
    have hcomb := ((((hsqrt_tendsto.smul hlim).sub (hsqrt_tendsto.smul hrem₁_tendsto)).sub
      hq).add (hsqrt_tendsto.smul hrem₂_tendsto))
    simp only [zero_smul, sub_zero, add_zero] at hcomb
    exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (hcomb.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos zero_lt_one)] with dt hdt
      have hdt_ne : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt.1.ne'
      have hsq : (Real.sqrt dt : ℂ) * (Real.sqrt dt : ℂ) = (dt : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hdt.1.le
      rw [hdiff_eq dt hdt]; simp only [smul_add, smul_sub, smul_smul]
      rw [show (Real.sqrt dt : ℂ) * ((dt : ℂ)⁻¹ * (Real.sqrt dt : ℂ)) = 1 by
          rw [← mul_assoc, mul_comm (Real.sqrt dt : ℂ) (dt : ℂ)⁻¹, mul_assoc, hsq,
            inv_mul_cancel₀ hdt_ne], show (Real.sqrt dt : ℂ) * ((dt : ℂ)⁻¹ * (dt : ℂ)) =
          (Real.sqrt dt : ℂ) by rw [inv_mul_cancel₀ hdt_ne, mul_one], show (Real.sqrt dt : ℂ) *
          ((dt : ℂ)⁻¹ * ((dt : ℂ) * (1 / 2 : ℂ))) = (Real.sqrt dt : ℂ) * (1 / 2 : ℂ) by
          rw [← mul_assoc (dt : ℂ)⁻¹, inv_mul_cancel₀ hdt_ne, one_mul], one_smul]; module)))
  have hmoment : (1 / 2 : ℂ) • ∫ ω, dQ₀ ω * dQ₀ ω ∂P =
      -(1 : ℂ) • hubbardInt u + c₀ • (1 : FockMat Γ) := by
    have hconst_lim : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℂ) • ∫ ω, dQ₀ ω * dQ₀ ω ∂P - A) (𝓝[>] 0)
        (𝓝 0) := by
      have hcomb := (hlim.sub hrem₁_tendsto).add hrem₂_tendsto
      simp only [sub_zero, add_zero] at hcomb
      exact hcomb.congr' (by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos zero_lt_one)] with dt hdt
        have hdt_ne : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt.1.ne'
        rw [hdiff_eq dt hdt, hdQ_zero, smul_zero, sub_zero]
        simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hdt_ne, one_smul]
        rw [show (dt : ℂ)⁻¹ * ((dt : ℂ) * (1 / 2 : ℂ)) = (1 / 2 : ℂ) by
          rw [← mul_assoc, inv_mul_cancel₀ hdt_ne, one_mul]]; module)
    have hsub0 := eq_add_of_sub_eq (tendsto_nhds_unique tendsto_const_nhds hconst_lim)
    rw [zero_add] at hsub0; simpa [A, sub_eq_add_neg, add_comm] using hsub0
  simpa using lehmann_general_hs_drift_theorem P hB_meas hB_sq_int hskew hu hsu hmoment hG

end DriftTheoremIntegrals

section MainStepGaussianInstantiation
open scoped Matrix.Norms.Operator

private lemma continuous_mainStepDB {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dt : ℝ) :
    Continuous (mainStepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt) := by
  simp_rw [mainStepDB_def, dBMatrix_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hc (sel : HubbardStepNoise Γ → Γ → ℝ) (hs : Continuous sel) :
      Continuous fun st : HubbardStepNoise Γ ↦ ((Real.sqrt dt * sel st j : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_apply j).comp hs))
  exact (((hc (·.1) continuous_fst).smul continuous_const).add
      ((hc (·.2.1) (continuous_fst.comp continuous_snd)).smul continuous_const)).add
    ((hc (·.2.2) (continuous_snd.comp continuous_snd)).smul continuous_const)

private lemma integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) :=
  integrable_exp_mul_abs (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))

private lemma integrable_exp_sum_abs_siteGaussianMeasure {Γ : Type*} [Fintype Γ] (c : ℝ) :
    Integrable (fun φ : Γ → ℝ ↦ Real.exp (∑ j : Γ, c * |φ j|)) (siteGaussianMeasure Γ) := by
  rw [siteGaussianMeasure_eq_raw]
  refine (Integrable.fintype_prod (μ := fun _ : Γ ↦ gaussianReal 0 1)
    (fun _ ↦ integrable_exp_abs_gaussianReal c)).congr (.of_forall fun φ ↦ ?_)
  simp [Real.exp_sum]

private lemma integrable_exp_hubbardStepMeasure_abs_sum {Γ : Type*} [Fintype Γ] (c : ℝ) :
    Integrable (fun st : HubbardStepNoise Γ ↦ Real.exp (∑ j : Γ,
      c * (|st.1 j| + |st.2.1 j| + |st.2.2 j|))) (hubbardStepMeasure Γ) := by
  rw [hubbardStepMeasure_eq_raw]
  refine ((integrable_exp_sum_abs_siteGaussianMeasure c).mul_prod
    ((integrable_exp_sum_abs_siteGaussianMeasure c).mul_prod
      (integrable_exp_sum_abs_siteGaussianMeasure c))).congr (.of_forall fun st ↦ ?_)
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_mainStepDB_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (st : HubbardStepNoise Γ) :
    let M : ℝ := max (∑ j : Γ, ‖chanD (Γ := Γ) ν₁ ε₁ j‖)
      (max (∑ j : Γ, ‖chanE (Γ := Γ) ν₂ ε₂ j‖) (∑ j : Γ, ‖chanF (Γ := Γ) ν₃ ε₃ j‖))
    ‖mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st‖ ≤
      M * ∑ j : Γ, (|st.1 j| + |st.2.1 j| + |st.2.2 j|) := by
  intro M
  rw [mainStepDB_apply, dBMatrix_def]
  have h1 : ‖∑ j : Γ, (((Real.sqrt 1 * st.1 j : ℝ) : ℂ) • chanD ν₁ ε₁ j +
      ((Real.sqrt 1 * st.2.1 j : ℝ) : ℂ) • chanE ν₂ ε₂ j +
      ((Real.sqrt 1 * st.2.2 j : ℝ) : ℂ) • chanF ν₃ ε₃ j)‖ ≤
      ∑ j : Γ, (|st.1 j| * ‖chanD ν₁ ε₁ j‖ + |st.2.1 j| * ‖chanE ν₂ ε₂ j‖ +
        |st.2.2 j| * ‖chanF ν₃ ε₃ j‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hD : ‖((Real.sqrt 1 * st.1 j : ℝ) : ℂ) • chanD ν₁ ε₁ j‖ =
        |st.1 j| * ‖chanD ν₁ ε₁ j‖ := by
      rw [norm_smul, Complex.norm_real, Real.sqrt_one, one_mul, Real.norm_eq_abs]
    have hE : ‖((Real.sqrt 1 * st.2.1 j : ℝ) : ℂ) • chanE ν₂ ε₂ j‖ =
        |st.2.1 j| * ‖chanE ν₂ ε₂ j‖ := by
      rw [norm_smul, Complex.norm_real, Real.sqrt_one, one_mul, Real.norm_eq_abs]
    have hF : ‖((Real.sqrt 1 * st.2.2 j : ℝ) : ℂ) • chanF ν₃ ε₃ j‖ =
        |st.2.2 j| * ‖chanF ν₃ ε₃ j‖ := by
      rw [norm_smul, Complex.norm_real, Real.sqrt_one, one_mul, Real.norm_eq_abs]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hD.le hE.le)) hF.le)
  have hM1 : ∀ j : Γ, ‖chanD (Γ := Γ) ν₁ ε₁ j‖ ≤ M := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans (le_max_left _ _)
  have hM2 : ∀ j : Γ, ‖chanE (Γ := Γ) ν₂ ε₂ j‖ ≤ M := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hM3 : ∀ j : Γ, ‖chanF (Γ := Γ) ν₃ ε₃ j‖ ≤ M := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  refine h1.trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
  calc |st.1 j| * ‖chanD ν₁ ε₁ j‖ + |st.2.1 j| * ‖chanE ν₂ ε₂ j‖ +
        |st.2.2 j| * ‖chanF ν₃ ε₃ j‖
      ≤ |st.1 j| * M + |st.2.1 j| * M + |st.2.2 j| * M := by
        gcongr <;> [exact hM1 j; exact hM2 j; exact hM3 j]
    _ = M * (|st.1 j| + |st.2.1 j| + |st.2.2 j|) := by ring

/-- Exponential-moment integrability of the operator norm `‖mainStepDB ... 1 st‖` under
`hubbardStepMeasure Γ` for arbitrary real parameter `t : ℝ`. -/
theorem integrable_exp_mainStepDB {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (t : ℝ) :
    Integrable (fun st : HubbardStepNoise Γ ↦
      Real.exp (t * ‖mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st‖)) (hubbardStepMeasure Γ) := by
  let M : ℝ := max (∑ j : Γ, ‖chanD (Γ := Γ) ν₁ ε₁ j‖)
    (max (∑ j : Γ, ‖chanE (Γ := Γ) ν₂ ε₂ j‖) (∑ j : Γ, ‖chanF (Γ := Γ) ν₃ ε₃ j‖))
  have hM : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (le_max_left _ _)
  have hmeas : AEStronglyMeasurable (fun st : HubbardStepNoise Γ ↦
      Real.exp (t * ‖mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st‖)) (hubbardStepMeasure Γ) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1).norm)).aestronglyMeasurable
  refine (integrable_exp_hubbardStepMeasure_abs_sum (|t| * M)).mono' hmeas (.of_forall fun st ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc t * ‖mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st‖
      ≤ |t| * ‖mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)
    _ ≤ |t| * (M * ∑ j : Γ, (|st.1 j| + |st.2.1 j| + |st.2.2 j|)) :=
        mul_le_mul_of_nonneg_left (norm_mainStepDB_le ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st) (abs_nonneg t)
    _ = ∑ j : Γ, |t| * M * (|st.1 j| + |st.2.1 j| + |st.2.2 j|) := by
        rw [← mul_assoc, Finset.mul_sum]

/-- Direct instantiation of `lehmann_general_hs_drift_of_exp_factorization` on the Gaussian
unit-step increment `mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1` under `hubbardStepMeasure Γ`. -/
theorem mainStepDB_general_hs_drift_of_exp_factorization {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) {u : ℝ} (hu : u ≠ 0) {sqrtU c₀ : ℂ} (hsu : sqrtU ^ 2 = (u : ℂ))
    (hlim : let B₀ : HubbardStepNoise Γ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
        mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1
      let dQ₀ : HubbardStepNoise Γ → FockMat Γ :=
        fun st ↦ (Complex.I * sqrtU) • majoranaQuadRaw (B₀ st)
      Tendsto (fun dt : ℝ ↦ (dt : ℂ)⁻¹ •
          (∫ st, NormedSpace.exp (-((Real.sqrt dt : ℂ) • dQ₀ st)) ∂(hubbardStepMeasure Γ) -
            Complex.exp (c₀ * (dt : ℂ)) • NormedSpace.exp (-(dt : ℂ) • hubbardInt u)))
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    let B₀ := mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1
    ∫ st, (B₀ st * G * B₀ st - (1 / 2 : ℂ) • (G * B₀ st).trace • B₀ st)
      ∂(hubbardStepMeasure Γ) = DG G := by
  have hskew (st : HubbardStepNoise Γ) :
      (mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st)ᵀ = -mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1 st := by
    rw [mainStepDB_apply, dBMatrix_def, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, chanD_transpose, chanE_transpose,
        chanF_transpose, smul_neg]; abel
  have hmeas : AEStronglyMeasurable (mainStepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1)
      (hubbardStepMeasure Γ) := by
    have hcomp (sel : HubbardStepNoise Γ → Γ → ℝ) (hs : Continuous sel) (j : Γ)
        (C : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
        AEStronglyMeasurable (fun st : HubbardStepNoise Γ ↦
          ((Real.sqrt 1 * sel st j : ℝ) : ℂ) • C) (hubbardStepMeasure Γ) :=
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_apply j).comp hs))).measurable.aestronglyMeasurable
        ).smul_const C
    rw [mainStepDB_def]; simp_rw [dBMatrix_def]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact ((hcomp (·.1) continuous_fst j (chanD ν₁ ε₁ j)).add
        (hcomp (·.2.1) (continuous_fst.comp continuous_snd) j (chanE ν₂ ε₂ j))).add
      (hcomp (·.2.2) (continuous_snd.comp continuous_snd) j (chanF ν₃ ε₃ j))
  exact lehmann_general_hs_drift_of_exp_factorization (hubbardStepMeasure Γ) hmeas
    ⟨1, zero_lt_one, integrable_exp_mainStepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ 1⟩ hskew hu hsu hlim hG

end MainStepGaussianInstantiation

end GeneralHSDriftConjecture
end Papers.arxiv_2511_13581
