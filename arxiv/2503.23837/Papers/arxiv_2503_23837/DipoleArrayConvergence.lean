module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.ResonantPotential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of Dipole Arrays and Explicit Resonant Potential Family

Formalization of Theorem 6 (`\label{PotentialVeps}`, `main.tex:974-1003`) and the explicit
polynomial-rational resonant potential family $(V_\theta, u_\theta)$ (`main.tex:1007-1020`,
eqs. `(5.14)`–`(5.15)`) in Section 5 of `arXiv:2503.23837v1` under standard Lean axioms, together
with a counterexample showing that $V_{-1}$ has a pole in $(0, 1)$ (`main.tex:1011`).

## Main declarations

- `dipoleArrayTransmissionProb`: transmission probability $T_{n,\varepsilon}(V; k)$ through an
  $n$-dipole array.
- `arrayDipoleTransferMatrix_sub_combTransferMatrix_norm_le`: entrywise transfer-matrix norm
  bound $\|M_{n,\varepsilon}(V; k) - M_n(\theta, k)\| \le C' n |k| \varepsilon$.
- `thm6_dipoleArray_transmissionProb_tendsto`: convergence
  $\lim_{\varepsilon \to 0^+} T_{n,\varepsilon}(V; k) = T_n(\theta, k)$ (`Theorem 6`).
- `explicitHalfBoundState`, `explicitResonantPotential`,
  `explicitPotential_isZeroEnergyResonant`, `explicitPotential_neg_one_pole`: explicit family
  $(V_\theta, u_\theta)$ with $\mathrm{supp}\, V_\theta \subseteq [-1, 1]$ and contrast
  $\theta > 0$, plus the $\theta = -1$ pole counterexample.

## Source correspondence

- `main.tex`, Section 5 (`\label{sec:example}`,
  Theorem 6 `\label{PotentialVeps}`, lines 974–1020, eqs. `(5.12)`–`(5.15)`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter MeasureTheory Topology

private lemma ite_true_eq' {α : Type*} (p : Prop) [Decidable p] (a b : α) (hp : p) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun hnp => False.elim (hnp hp)

private lemma ite_false_eq' {α : Type*} (p : Prop) [Decidable p] (a b : α) (hnp : ¬ p) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => False.elim (hnp hp)

/-! ### Theorem 6: Convergence of the $n$-dipole transmission probability -/

/-- Transmission probability $T_{n,\varepsilon}(V; k) = |(M_{n,\varepsilon}(V; k))_{1,1}|^{-2}$
through an $n$-dipole array (`main.tex`, eq. `(5.13)` and lines 975–1000). -/
@[expose] noncomputable def dipoleArrayTransmissionProb (θ η eps k : ℝ) (n : ℕ) : ℝ :=
  Complex.normSq ((arrayDipoleTransferMatrix θ η eps k n 1 1)⁻¹)

theorem dipoleArrayTransmissionProb_def :
    dipoleArrayTransmissionProb = fun (θ η eps k : ℝ) (n : ℕ) =>
      Complex.normSq ((arrayDipoleTransferMatrix θ η eps k n 1 1)⁻¹) :=
  rfl

@[simp]
theorem dipoleArrayTransmissionProb_apply (θ η eps k : ℝ) (n : ℕ) :
    dipoleArrayTransmissionProb θ η eps k n =
      Complex.normSq ((arrayDipoleTransferMatrix θ η eps k n 1 1)⁻¹) :=
  rfl

private lemma norm_exp_mul_I_eq_one {z : ℂ} (t : ℝ) (hz : z = (t : ℂ) * Complex.I) :
    ‖Complex.exp z‖ = 1 := by
  rw [hz, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_real_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  let f : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * Complex.I)
  have hf : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivAt f (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) Complex.I s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const Complex.I
    simpa [f, mul_comm] using h1.cexp
  have hbound : ∀ s ∈ (Set.univ : Set ℝ),
      ‖Complex.I * Complex.exp ((s : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun s _ => by
    rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa [f, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hf s hs).hasDerivWithinAt) hbound convex_univ (Set.mem_univ (0 : ℝ))
    (Set.mem_univ t)

/-- Entrywise transfer-matrix approximation $\|M_\varepsilon(V; x_0, k) - M(\theta, k x_0)\| \le
C |k| \varepsilon$ (`main.tex`, eq. `(5.12)`). -/
theorem singleDipoleTransferMatrix_sub_singleTransferMatrix_norm_le
    {θ : ℝ} (hθ : θ ≠ 0) (η x₀ k : ℝ) {eps : ℝ} (heps : 0 ≤ eps) (i j : Fin 2) :
    ‖singleDipoleTransferMatrix θ η eps x₀ k i j - singleTransferMatrix θ (k * x₀) i j‖ ≤
      (|1 / (2 * θ)| * (2 * (θ ^ 2 + 1) + |η|)) * |k| * eps := by
  have hc_pos : 0 < |1 / (2 * θ)| := abs_pos.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hθ))
  have hc_nonneg : 0 ≤ |1 / (2 * θ)| := hc_pos.le
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  have hexp_bound : ‖Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1‖ ≤ 2 * |k| * eps := by
    rw [show -2 * Complex.I * (eps : ℂ) * (k : ℂ) = (((-2 * eps * k : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    refine (norm_exp_I_mul_real_sub_one_le (-2 * eps * k)).trans ?_
    rw [abs_mul, abs_mul, abs_neg, h2, abs_of_nonneg heps]; linarith [abs_nonneg k]
  have hexp_bound2 : ‖Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1‖ ≤ 2 * |k| * eps := by
    rw [show 2 * Complex.I * (eps : ℂ) * (k : ℂ) = (((2 * eps * k : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    refine (norm_exp_I_mul_real_sub_one_le (2 * eps * k)).trans ?_
    rw [abs_mul, abs_mul, h2, abs_of_nonneg heps]; linarith [abs_nonneg k]
  have hnorm_e1 : ‖Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (-2 * eps * k) (by push_cast; ring)
  have hnorm_e2 : ‖Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (2 * eps * k) (by push_cast; ring)
  have hnorm_ex1 : ‖Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (-2 * k * x₀) (by push_cast; ring)
  have hnorm_ex2 : ‖Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (2 * k * x₀) (by push_cast; ring)
  have hS_norm : ‖Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)‖ = |η| * |k| * eps := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg heps]; ring
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, singleDipoleTransferMatrix_apply_00, singleTransferMatrix_apply_00]
    have hsplit :
        ((1 / (2 * θ) : ℝ) : ℂ) *
            (((θ ^ 2 + 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
            Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) -
          ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 + 1 : ℝ) : ℂ)
        = ((1 / (2 * θ) : ℝ) : ℂ) *
            (((θ ^ 2 + 1 : ℝ) : ℂ) * (Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1) +
              (Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
                Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))) := by ring
    have hinner :
        ‖((θ ^ 2 + 1 : ℝ) : ℂ) * (Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1) +
            (Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
              Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))‖ ≤
          (2 * (θ ^ 2 + 1) + |η|) * |k| * eps := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < θ ^ 2 + 1), hnorm_e1, mul_one, hS_norm]
      have := mul_le_mul_of_nonneg_left hexp_bound (by positivity : 0 ≤ θ ^ 2 + 1)
      linarith
    rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |1 / (2 * θ)| * _ ≤ |1 / (2 * θ)| * ((2 * (θ ^ 2 + 1) + |η|) * |k| * eps) :=
        mul_le_mul_of_nonneg_left hinner hc_nonneg
      _ = |1 / (2 * θ)| * (2 * (θ ^ 2 + 1) + |η|) * |k| * eps := by ring
  · simp only [Fin.zero_eta, Fin.mk_one, singleDipoleTransferMatrix_apply_01,
      singleTransferMatrix_apply_01, Complex.ofReal_mul]
    rw [← mul_assoc (-2 * Complex.I) (k : ℂ) (x₀ : ℂ)]
    have hsplit :
        ((1 / (2 * θ) : ℝ) : ℂ) *
            (((θ ^ 2 - 1 : ℝ) : ℂ) - Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
            Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) -
          ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 - 1 : ℝ) : ℂ) *
            Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
        = -(((1 / (2 * θ) : ℝ) : ℂ) * (Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
            Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ))) := by ring
    rw [hsplit, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hS_norm, hnorm_ex1, mul_one]
    have hpos : 0 ≤ (θ ^ 2 + 1) * |k| * eps := by positivity
    nlinarith
  · simp only [Fin.zero_eta, Fin.mk_one, singleDipoleTransferMatrix_apply_10,
      singleTransferMatrix_apply_10, Complex.ofReal_mul]
    rw [← mul_assoc (2 * Complex.I) (k : ℂ) (x₀ : ℂ)]
    have hsplit :
        ((1 / (2 * θ) : ℝ) : ℂ) *
            (((θ ^ 2 - 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
            Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) -
          ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
        = ((1 / (2 * θ) : ℝ) : ℂ) * (Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
            Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) := by ring
    rw [hsplit, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hS_norm, hnorm_ex2, mul_one]
    have hpos : 0 ≤ (θ ^ 2 + 1) * |k| * eps := by positivity
    nlinarith
  · simp only [Fin.mk_one, singleDipoleTransferMatrix_apply_11, singleTransferMatrix_apply_11]
    have hsplit :
        ((1 / (2 * θ) : ℝ) : ℂ) *
            (((θ ^ 2 + 1 : ℝ) : ℂ) - Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
            Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) -
          ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 + 1 : ℝ) : ℂ)
        = ((1 / (2 * θ) : ℝ) : ℂ) *
            (((θ ^ 2 + 1 : ℝ) : ℂ) * (Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1) -
              (Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
                Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ))) := by ring
    have hinner :
        ‖((θ ^ 2 + 1 : ℝ) : ℂ) * (Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) - 1) -
            (Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
              Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ))‖ ≤
          (2 * (θ ^ 2 + 1) + |η|) * |k| * eps := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < θ ^ 2 + 1), hnorm_e2, mul_one, hS_norm]
      have := mul_le_mul_of_nonneg_left hexp_bound2 (by positivity : 0 ≤ θ ^ 2 + 1)
      linarith
    rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |1 / (2 * θ)| * _ ≤ |1 / (2 * θ)| * ((2 * (θ ^ 2 + 1) + |η|) * |k| * eps) :=
        mul_le_mul_of_nonneg_left hinner hc_nonneg
      _ = |1 / (2 * θ)| * (2 * (θ ^ 2 + 1) + |η|) * |k| * eps := by ring

private lemma singleTransferMatrix_entry_norm_le (θ z : ℝ) (i j : Fin 2) :
    ‖singleTransferMatrix θ z i j‖ ≤ |1 / (2 * θ)| * (θ ^ 2 + 1) := by
  have hc : 0 ≤ |1 / (2 * θ)| := abs_nonneg _
  have h1 : |θ ^ 2 - 1| ≤ θ ^ 2 + 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg θ]
  have h2 : |θ ^ 2 + 1| = θ ^ 2 + 1 := abs_of_pos (by positivity)
  have hexp1 : ‖Complex.exp (-2 * Complex.I * (z : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (-2 * z) (by push_cast; ring)
  have hexp2 : ‖Complex.exp (2 * Complex.I * (z : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (2 * z) (by push_cast; ring)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, singleTransferMatrix_apply_00,
      singleTransferMatrix_apply_01, singleTransferMatrix_apply_10,
      singleTransferMatrix_apply_11, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hexp1, hexp2, h2, mul_one]
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left h1 hc
  · exact mul_le_mul_of_nonneg_left h1 hc
  · exact le_rfl

private lemma singleDipoleTransferMatrix_entry_norm_le
    (θ η x₀ k : ℝ) {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (i j : Fin 2) :
    ‖singleDipoleTransferMatrix θ η eps x₀ k i j‖ ≤
      |1 / (2 * θ)| * (θ ^ 2 + 1 + |k| * |η|) := by
  have hc : 0 ≤ |1 / (2 * θ)| := abs_nonneg _
  have h1 : |θ ^ 2 - 1| ≤ θ ^ 2 + 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg θ]
  have h2 : |θ ^ 2 + 1| = θ ^ 2 + 1 := abs_of_pos (by positivity)
  have hS : ‖Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)‖ ≤ |k| * |η| := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg heps0]
    nlinarith [mul_nonneg (abs_nonneg k) (abs_nonneg η)]
  have hexp1 : ‖Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (-2 * eps * k) (by push_cast; ring)
  have hexp2 : ‖Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (2 * eps * k) (by push_cast; ring)
  have hexp3 : ‖Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (-2 * k * x₀) (by push_cast; ring)
  have hexp4 : ‖Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))‖ = 1 :=
    norm_exp_mul_I_eq_one (2 * k * x₀) (by push_cast; ring)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, singleDipoleTransferMatrix_apply_00,
      singleDipoleTransferMatrix_apply_01, singleDipoleTransferMatrix_apply_10,
      singleDipoleTransferMatrix_apply_11, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hexp1, hexp2, hexp3, hexp4, mul_one]
  · refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hc
    rw [Complex.norm_real, Real.norm_eq_abs, h2]; linarith
  · refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hc
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  · refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hc
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  · refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hc
    rw [Complex.norm_real, Real.norm_eq_abs, h2]; linarith

private lemma matrix_mul_entry_norm_le' {A B : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (ha0 : 0 ≤ a) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ 2 * a * b := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h0 : ‖A i 0‖ * ‖B 0 j‖ ≤ a * b := mul_le_mul (ha i 0) (hb 0 j) (norm_nonneg _) ha0
  have h1 : ‖A i 1‖ * ‖B 1 j‖ ≤ a * b := mul_le_mul (ha i 1) (hb 1 j) (norm_nonneg _) ha0
  linarith

/-- Inductive $n$-site transfer-matrix norm bound
$\|M_{n,\varepsilon}(V; k) - M_n(\theta, k)\| \le C' n |k| \varepsilon$ (`main.tex:995-997`). -/
theorem arrayDipoleTransferMatrix_sub_combTransferMatrix_norm_le
    {θ : ℝ} (hθ : θ ≠ 0) (η k : ℝ) (n : ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {eps : ℝ}, 0 ≤ eps → eps ≤ 1 → ∀ i j : Fin 2,
      ‖arrayDipoleTransferMatrix θ η eps k n i j - combTransferMatrix θ k n i j‖ ≤
        C' * (n : ℝ) * |k| * eps := by
  let B : ℝ := 2 * |1 / (2 * θ)| * (θ ^ 2 + 1 + |k| * |η|) + 1
  let C₁ : ℝ := |1 / (2 * θ)| * (2 * (θ ^ 2 + 1) + |η|)
  let D : ℝ := 2 * C₁ + 2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) + B + 1
  have hB_ge : 1 ≤ B := by
    dsimp [B]; have : 0 ≤ 2 * |1 / (2 * θ)| * (θ ^ 2 + 1 + |k| * |η|) := by positivity
    linarith
  have hD_ge : 1 ≤ D := by
    dsimp [D, C₁]; have : 0 ≤ 2 * C₁ + 2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) := by positivity
    linarith
  have hA_bound : ∀ m : ℕ, ∀ {eps : ℝ}, 0 ≤ eps → eps ≤ 1 → ∀ i j : Fin 2,
      ‖arrayDipoleTransferMatrix θ η eps k m i j‖ ≤ B ^ m := by
    intro m
    induction m with
    | zero => intro eps _ _ i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      intro eps heps0 heps1 i j
      rw [arrayDipoleTransferMatrix_succ]
      have h1 := matrix_mul_entry_norm_le'
        (singleDipoleTransferMatrix_entry_norm_le θ η (m : ℝ) k heps0 heps1)
        (ih heps0 heps1) (by positivity) i j
      have h2 : 2 * (|1 / (2 * θ)| * (θ ^ 2 + 1 + |k| * |η|)) * B ^ m ≤ B * B ^ m := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [B]; linarith
      simpa [pow_succ'] using h1.trans h2
  refine ⟨D ^ n, by positivity, ?_⟩
  induction n with
  | zero => intro eps _ _ i j; simp
  | succ n ih =>
    intro eps heps0 heps1 i j
    rw [arrayDipoleTransferMatrix_succ, combTransferMatrix_succ]
    have hsplit :
        (singleDipoleTransferMatrix θ η eps (n : ℝ) k * arrayDipoleTransferMatrix θ η eps k n) i j -
          (singleTransferMatrix θ ((n : ℝ) * k) * combTransferMatrix θ k n) i j =
        ((singleDipoleTransferMatrix θ η eps (n : ℝ) k -
            singleTransferMatrix θ ((n : ℝ) * k)) * arrayDipoleTransferMatrix θ η eps k n) i j +
          (singleTransferMatrix θ ((n : ℝ) * k) *
            (arrayDipoleTransferMatrix θ η eps k n - combTransferMatrix θ k n)) i j := by
      simp [Matrix.sub_mul, Matrix.mul_sub]
    rw [hsplit]
    have hC₁_nonneg : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hS_nonneg : 0 ≤ |1 / (2 * θ)| * (θ ^ 2 + 1) := by positivity
    have hterm1 :
        ‖((singleDipoleTransferMatrix θ η eps (n : ℝ) k -
            singleTransferMatrix θ ((n : ℝ) * k)) * arrayDipoleTransferMatrix θ η eps k n) i j‖ ≤
          2 * (C₁ * |k| * eps) * B ^ n := by
      refine matrix_mul_entry_norm_le' ?_ (hA_bound n heps0 heps1) (by positivity) i j
      intro r s
      simpa [C₁, mul_comm (n : ℝ) k] using
        singleDipoleTransferMatrix_sub_singleTransferMatrix_norm_le hθ η (n : ℝ) k heps0 r s
    have hterm2 :
        ‖(singleTransferMatrix θ ((n : ℝ) * k) *
            (arrayDipoleTransferMatrix θ η eps k n - combTransferMatrix θ k n)) i j‖ ≤
          2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) * (D ^ n * (n : ℝ) * |k| * eps) :=
      matrix_mul_entry_norm_le'
        (singleTransferMatrix_entry_norm_le θ ((n : ℝ) * k)) (ih heps0 heps1) hS_nonneg i j
    have hBD : B ^ n ≤ D ^ n := by
      gcongr; dsimp [D, C₁]
      have : 0 ≤ 2 * C₁ + 2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) + 1 := by positivity
      linarith
    have hke : 0 ≤ |k| * eps := by positivity
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 2 * (C₁ * |k| * eps) * B ^ n ≤ 2 * C₁ * D ^ n * ((n : ℝ) + 1) * (|k| * eps) := by
      nlinarith [mul_nonneg hC₁_nonneg hke,
        mul_nonneg (mul_nonneg hC₁_nonneg (by positivity : 0 ≤ D ^ n)) hke]
    have h2 :
        2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) * (D ^ n * (n : ℝ) * |k| * eps) ≤
          2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) * D ^ n * ((n : ℝ) + 1) * (|k| * eps) := by
      nlinarith [mul_nonneg (mul_nonneg hS_nonneg (by positivity : 0 ≤ D ^ n)) hke]
    have hsum_coeff : 2 * C₁ + 2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) ≤ D := by dsimp [D]; linarith
    have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hstep :
        2 * (C₁ * |k| * eps) * B ^ n +
          2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) * (D ^ n * (n : ℝ) * |k| * eps) ≤
        D ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * |k| * eps := by
      rw [hn1, pow_succ' D n]
      calc
        2 * (C₁ * |k| * eps) * B ^ n +
            2 * (|1 / (2 * θ)| * (θ ^ 2 + 1)) * (D ^ n * (n : ℝ) * |k| * eps)
          ≤ (2 * C₁ + 2 * (|1 / (2 * θ)| * (θ ^ 2 + 1))) *
              (D ^ n * ((n : ℝ) + 1) * (|k| * eps)) := by linarith [h1, h2]
        _ ≤ D * (D ^ n * ((n : ℝ) + 1) * (|k| * eps)) :=
            mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
        _ = D * D ^ n * ((n : ℝ) + 1) * |k| * eps := by ring
    exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans hstep

/-- **Theorem 6** (`\label{PotentialVeps}`, `main.tex:974-1003`): for $\theta \neq 0$,
$\eta \in \mathbb{R}$, $n \ge 1$, and $k \in \mathbb{R}$, the transmission probability
$T_{n,\varepsilon}(V; k)$ of the $n$-dipole array converges as $\varepsilon \to 0^+$ to the
$\delta'_\theta$-comb transmission probability $T_n(\theta, k)$. -/
theorem thm6_dipoleArray_transmissionProb_tendsto
    {θ : ℝ} (hθ : θ ≠ 0) (η : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Tendsto (fun eps => dipoleArrayTransmissionProb θ η eps k n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (transmissionProb θ k n)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  obtain ⟨C', _, hbound⟩ := arrayDipoleTransferMatrix_sub_combTransferMatrix_norm_le hθ η k (m + 1)
  have h11_tendsto :
      Tendsto (fun eps => arrayDipoleTransferMatrix θ η eps k (m + 1) 1 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (invTransmissionAmp θ k (m + 1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hid : Tendsto (id : ℝ → ℝ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hzero :
        Tendsto (fun eps : ℝ => C' * ((m + 1 : ℕ) : ℝ) * |k| * eps)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hid.const_mul (C' * ((m + 1 : ℕ) : ℝ) * |k|)
    refine squeeze_zero' ?_ ?_ hzero
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with eps (heps0 : 0 < eps)
        (heps1 : eps < 1)
      exact hbound (le_of_lt heps0) (le_of_lt heps1) 1 1
  have hinv_tendsto :
      Tendsto (fun eps => (arrayDipoleTransferMatrix θ η eps k (m + 1) 1 1)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (transmissionAmp θ k (m + 1))) := by
    rw [transmissionAmp_def]
    exact h11_tendsto.inv₀ (invTransmissionAmp_ne_zero hθ k (m + 1))
  rw [transmissionProb_def]
  exact Complex.continuous_normSq.continuousAt.tendsto.comp hinv_tendsto

/-! ### Explicit resonant potential family $(V_\theta, u_\theta)$ -/

/-- Explicit half-bound state $u_\theta(x)$ (`main.tex`, eq. `(5.15)`):
$u_\theta(x) = 1$ for $x < -1$,
$u_\theta(x) = \frac{1}{4}(x+1)^2(4x^2 - (\theta+7)x + 2(\theta+1)) + 1$ for $|x| \le 1$, and
$u_\theta(x) = \theta$ for $x > 1$. -/
@[expose] noncomputable def explicitHalfBoundState (θ x : ℝ) : ℝ :=
  if x < -1 then 1
  else if x ≤ 1 then
    (1 / 4 : ℝ) * (x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 1
  else θ

theorem explicitHalfBoundState_def :
    explicitHalfBoundState = fun (θ x : ℝ) =>
      if x < -1 then 1
      else if x ≤ 1 then
        (1 / 4 : ℝ) * (x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 1
      else θ :=
  rfl

@[simp]
theorem explicitHalfBoundState_apply (θ x : ℝ) :
    explicitHalfBoundState θ x =
      if x < -1 then 1
      else if x ≤ 1 then
        (1 / 4 : ℝ) * (x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 1
      else θ :=
  rfl

/-- Explicit compactly supported resonant potential $V_\theta(x)$ (`main.tex`, eq. `(5.14)`):
$V_\theta(x) = \frac{48x^2 + 6(1-\theta)x - 16}{(x+1)^2(4x^2 - (\theta+7)x + 2(\theta+1)) + 4}$
for $|x| \le 1$, and $V_\theta(x) = 0$ for $|x| > 1$. -/
@[expose] noncomputable def explicitResonantPotential (θ x : ℝ) : ℝ :=
  if x < -1 then 0
  else if x ≤ 1 then
    (48 * x ^ 2 + 6 * (1 - θ) * x - 16) /
      ((x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 4)
  else 0

theorem explicitResonantPotential_def :
    explicitResonantPotential = fun (θ x : ℝ) =>
      if x < -1 then 0
      else if x ≤ 1 then
        (48 * x ^ 2 + 6 * (1 - θ) * x - 16) /
          ((x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 4)
      else 0 :=
  rfl

@[simp]
theorem explicitResonantPotential_apply (θ x : ℝ) :
    explicitResonantPotential θ x =
      if x < -1 then 0
      else if x ≤ 1 then
        (48 * x ^ 2 + 6 * (1 - θ) * x - 16) /
          ((x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 4)
      else 0 :=
  rfl

private noncomputable def explicitPoly (θ x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 1

private noncomputable def explicitPolyDeriv (θ x : ℝ) : ℝ :=
  (x ^ 2 - 1) * (4 * x + (3 / 4 : ℝ) * (1 - θ))

private noncomputable def explicitPolySecondDeriv (θ x : ℝ) : ℝ :=
  12 * x ^ 2 + (3 / 2 : ℝ) * (1 - θ) * x - 4

private lemma explicitPoly_pos {θ x : ℝ} (hθ : 0 < θ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    0 < explicitPoly θ x := by
  have hdecomp :
      explicitPoly θ x =
        (x - 1) ^ 2 * ((x + 9 / 8) ^ 2 + 15 / 64) + (θ / 4) * (x + 1) ^ 2 * (2 - x) := by
    dsimp [explicitPoly]; ring
  rw [hdecomp]
  by_cases h1 : x = 1
  · subst h1; linarith
  · have hterm1 : 0 < (x - 1) ^ 2 * ((x + 9 / 8) ^ 2 + 15 / 64) := by
      have : x - 1 ≠ 0 := sub_ne_zero.mpr h1
      positivity
    have hterm2 : 0 ≤ (θ / 4) * (x + 1) ^ 2 * (2 - x) := by
      have : 0 ≤ 2 - x := by linarith
      positivity
    linarith

private lemma explicitPoly_hasDerivAt (θ x : ℝ) :
    HasDerivAt (explicitPoly θ) (explicitPolyDeriv θ x) x := by
  have hpoly :
      explicitPoly θ = fun y : ℝ =>
        y ^ 4 + ((1 - θ) / 4) * y ^ 3 - 2 * y ^ 2 + (3 * (θ - 1) / 4) * y + (θ + 3) / 2 := by
    ext y; dsimp [explicitPoly]; ring
  rw [hpoly]
  have hd := (((((hasDerivAt_pow 4 x).add
      ((hasDerivAt_pow 3 x).const_mul ((1 - θ) / 4))).sub
      ((hasDerivAt_pow 2 x).const_mul 2)).add
      ((hasDerivAt_id x).const_mul (3 * (θ - 1) / 4))).add_const ((θ + 3) / 2))
  simp only [Pi.add_apply, Pi.sub_apply, id_eq] at hd
  convert hd using 1; norm_num; dsimp [explicitPolyDeriv]; ring

private lemma explicitPolyDeriv_hasDerivAt (θ x : ℝ) :
    HasDerivAt (explicitPolyDeriv θ) (explicitPolySecondDeriv θ x) x := by
  have hpoly :
      explicitPolyDeriv θ = fun y : ℝ =>
        4 * y ^ 3 + (3 * (1 - θ) / 4) * y ^ 2 - 4 * y + 3 * (θ - 1) / 4 := by
    ext y; dsimp [explicitPolyDeriv]; ring
  rw [hpoly]
  have hd := (((((hasDerivAt_pow 3 x).const_mul 4).add
      ((hasDerivAt_pow 2 x).const_mul (3 * (1 - θ) / 4))).sub
      ((hasDerivAt_id x).const_mul 4)).add_const (3 * (θ - 1) / 4))
  simp only [Pi.add_apply, Pi.sub_apply, id_eq] at hd
  convert hd using 1; norm_num; dsimp [explicitPolySecondDeriv]; ring

private noncomputable def explicitHalfBoundStateDeriv (θ x : ℝ) : ℝ :=
  if -1 ≤ x then (if x ≤ 1 then explicitPolyDeriv θ x else 0) else 0

private lemma explicitHalfBoundStateDeriv_of_lt {θ x : ℝ} (hx : x < -1) :
    explicitHalfBoundStateDeriv θ x = 0 :=
  ite_false_eq' _ _ _ (not_le.mpr hx)

private lemma explicitHalfBoundStateDeriv_of_gt {θ x : ℝ} (hx : 1 < x) :
    explicitHalfBoundStateDeriv θ x = 0 := by
  dsimp [explicitHalfBoundStateDeriv]
  rw [ite_true_eq' _ _ _ (by linarith), ite_false_eq' _ _ _ (not_le.mpr hx)]

private lemma explicitHalfBoundStateDeriv_of_Icc {θ x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    explicitHalfBoundStateDeriv θ x = explicitPolyDeriv θ x := by
  dsimp [explicitHalfBoundStateDeriv]
  rw [ite_true_eq' _ _ _ hx1, ite_true_eq' _ _ _ hx2]

/-- Verification that for every $\theta > 0$, $(V_\theta, u_\theta)$ in eqs. `(5.14)`–`(5.15)`
forms a zero-energy resonant pair with contrast $\theta$ (`main.tex:1007-1020`). -/
theorem explicitPotential_isZeroEnergyResonant {θ : ℝ} (hθ : 0 < θ) :
    IsZeroEnergyResonant (explicitResonantPotential θ) (explicitHalfBoundState θ) ∧
      resonanceContrast (explicitHalfBoundState θ) = θ := by
  have hu_m1 : explicitHalfBoundState θ (-1) = 1 := by
    rw [explicitHalfBoundState_apply, ite_false_eq' _ _ _ (by norm_num),
      ite_true_eq' _ _ _ (by norm_num)]; ring
  have hu_1 : explicitHalfBoundState θ 1 = θ := by
    rw [explicitHalfBoundState_apply, ite_false_eq' _ _ _ (by norm_num),
      ite_true_eq' _ _ _ le_rfl]; ring
  have hu_left : ∀ x : ℝ, x < -1 → explicitHalfBoundState θ x = explicitHalfBoundState θ (-1) :=
    fun x hx => by rw [hu_m1, explicitHalfBoundState_apply, ite_true_eq' _ _ _ hx]
  have hu_right : ∀ x : ℝ, 1 < x → explicitHalfBoundState θ x = explicitHalfBoundState θ 1 :=
    fun x hx => by
      rw [hu_1, explicitHalfBoundState_apply, ite_false_eq' _ _ _ (by linarith),
        ite_false_eq' _ _ _ (not_le.mpr hx)]
  have hu_mid_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, explicitHalfBoundState θ x = explicitPoly θ x :=
    fun x hx => by
      rw [explicitHalfBoundState_apply, explicitPoly, ite_false_eq' _ _ _ (not_lt.mpr hx.1),
        ite_true_eq' _ _ _ hx.2]
  have hsupp : Function.support (explicitResonantPotential θ) ⊆ Set.Icc (-1) 1 := by
    intro x hx
    rw [Function.mem_support, ne_eq] at hx
    by_contra hx_not
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx_not
    rcases hx_not with hlt | hgt
    · exact hx (by rw [explicitResonantPotential_apply, ite_true_eq' _ _ _ hlt])
    · exact hx (by
        rw [explicitResonantPotential_apply, ite_false_eq' _ _ _ (by linarith),
          ite_false_eq' _ _ _ (not_le.mpr hgt)])
  have hint : Integrable (explicitResonantPotential θ) volume := by
    let R : ℝ → ℝ := fun x =>
      (48 * x ^ 2 + 6 * (1 - θ) * x - 16) /
        ((x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 4)
    have hR_cont : ContinuousOn R (Set.Icc (-1) 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
        have hP := explicitPoly_pos hθ hx.1 hx.2; dsimp [explicitPoly] at hP; linarith
    have hR_int : Integrable (Set.indicator (Set.Icc (-1) 1) R) volume :=
      (integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset).mp
        (hR_cont.integrableOn_Icc.congr_fun
          (fun x hx => (Set.indicator_of_mem hx R).symm) measurableSet_Icc)
    refine hR_int.congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx, explicitResonantPotential_apply,
        ite_false_eq' _ _ _ (not_lt.mpr hx.1), ite_true_eq' _ _ _ hx.2]
    · rw [Set.indicator_of_notMem hx]
      exact (by_contra fun hne => hx (hsupp (Function.mem_support.mpr (Ne.symm hne))) :
        (0 : ℝ) = explicitResonantPotential θ x)
  have hu'_cont : Continuous (explicitHalfBoundStateDeriv θ) := by
    have hP_cont : Continuous (explicitPolyDeriv θ) := by unfold explicitPolyDeriv; fun_prop
    have h1 : Continuous (fun x : ℝ => if x ≤ 1 then explicitPolyDeriv θ x else 0) :=
      Continuous.if_le hP_cont continuous_const continuous_id continuous_const fun x hx => by
        rw [hx]; dsimp [explicitPolyDeriv]; ring
    exact Continuous.if_le h1 continuous_const continuous_const continuous_id fun x hx => by
      rw [← hx, ite_true_eq' _ _ _ (by norm_num)]; dsimp [explicitPolyDeriv]; ring
  have hu_hasDeriv : ∀ x : ℝ,
      HasDerivAt (explicitHalfBoundState θ) (explicitHalfBoundStateDeriv θ x) x := by
    intro x
    by_cases hlt : x < -1
    · rw [explicitHalfBoundStateDeriv_of_lt hlt]
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun _ hy => by
          rw [explicitHalfBoundState_apply]; exact ite_true_eq' _ _ _ hy)
    · by_cases hgt : 1 < x
      · rw [explicitHalfBoundStateDeriv_of_gt hgt]
        exact (hasDerivAt_const x θ).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun _ hy => by
            rw [explicitHalfBoundState_apply, ite_false_eq' _ _ _ (by linarith [hy.out]),
              ite_false_eq' _ _ _ (not_le.mpr hy)])
      · have hx1 : -1 ≤ x := not_lt.mp hlt
        have hx2 : x ≤ 1 := not_lt.mp hgt
        by_cases hm1 : x = -1
        · subst hm1
          have hL : HasDerivWithinAt (explicitHalfBoundState θ) 0 (Set.Iic (-1)) (-1) :=
            (hasDerivWithinAt_const (-1) _ (1 : ℝ)).congr (fun y (hy : y ≤ -1) => by
              rcases lt_or_eq_of_le hy with hy' | rfl
              · rw [explicitHalfBoundState_apply]; exact ite_true_eq' _ _ _ hy'
              · exact hu_m1) hu_m1
          have hR1 : HasDerivWithinAt (explicitHalfBoundState θ) 0 (Set.Icc (-1) 1) (-1) :=
            ((explicitPoly_hasDerivAt θ (-1)).hasDerivWithinAt.congr hu_mid_eq
              (hu_mid_eq (-1) ⟨le_rfl, by norm_num⟩)).congr_deriv
              (by dsimp [explicitPolyDeriv]; ring)
          have hfull : HasDerivAt (explicitHalfBoundState θ) 0 (-1) := by
            rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
            exact hL.union
              (hR1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1)))
          have hu'm1 : explicitHalfBoundStateDeriv θ (-1) = 0 := by
            rw [explicitHalfBoundStateDeriv_of_Icc le_rfl (by norm_num)]
            dsimp [explicitPolyDeriv]; ring
          rwa [hu'm1]
        · by_cases hp1 : x = 1
          · subst hp1
            have hL1 : HasDerivWithinAt (explicitHalfBoundState θ) 0 (Set.Icc (-1) 1) 1 :=
              ((explicitPoly_hasDerivAt θ 1).hasDerivWithinAt.congr hu_mid_eq
                (hu_mid_eq 1 ⟨by norm_num, le_rfl⟩)).congr_deriv
                (by dsimp [explicitPolyDeriv]; ring)
            have hR : HasDerivWithinAt (explicitHalfBoundState θ) 0 (Set.Ici 1) 1 :=
              (hasDerivWithinAt_const (1 : ℝ) _ θ).congr (fun y (hy : 1 ≤ y) => by
                rcases lt_or_eq_of_le hy with hy' | rfl
                · rw [explicitHalfBoundState_apply, ite_false_eq' _ _ _ (by linarith),
                    ite_false_eq' _ _ _ (not_le.mpr hy')]
                · exact hu_1) hu_1
            have hfull : HasDerivAt (explicitHalfBoundState θ) 0 1 := by
              rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
              exact (hL1.mono_of_mem_nhdsWithin
                (Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1))).union hR
            have hu'1 : explicitHalfBoundStateDeriv θ 1 = 0 := by
              rw [explicitHalfBoundStateDeriv_of_Icc (by norm_num) le_rfl]
              dsimp [explicitPolyDeriv]; ring
            rwa [hu'1]
          · rw [explicitHalfBoundStateDeriv_of_Icc hx1 hx2]
            exact (explicitPoly_hasDerivAt θ x).congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem
                (Ioo_mem_nhds (lt_of_le_of_ne hx1 (Ne.symm hm1)) (lt_of_le_of_ne hx2 hp1))
                fun y hy => hu_mid_eq y ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
  have hderiv_eq : deriv (explicitHalfBoundState θ) = explicitHalfBoundStateDeriv θ :=
    funext fun x => (hu_hasDeriv x).deriv
  have hu_C1 : ContDiff ℝ 1 (explicitHalfBoundState θ) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hu_hasDeriv x).differentiableAt, hderiv_eq ▸ hu'_cont⟩
  refine ⟨Iff.mpr isZeroEnergyResonant_iff
    ⟨hsupp, hint, hu_C1, hu_left, hu_right, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu_m1]; exact one_ne_zero
  · rw [hu_1]; exact hθ.ne'
  · intro x hx; rw [hu_mid_eq x hx]; exact (explicitPoly_pos hθ hx.1 hx.2).ne'
  · intro x hm1 hp1
    rw [hderiv_eq]
    by_cases hlt : x < -1
    · rw [explicitResonantPotential_apply, ite_true_eq' _ _ _ hlt, zero_mul]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun _ hy =>
          explicitHalfBoundStateDeriv_of_lt hy)
    · by_cases hgt : 1 < x
      · rw [explicitResonantPotential_apply, ite_false_eq' _ _ _ (by linarith),
          ite_false_eq' _ _ _ (not_le.mpr hgt), zero_mul]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun _ hy =>
            explicitHalfBoundStateDeriv_of_gt hy)
      · have hx1 : -1 < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hm1)
        have hx2 : x < 1 := lt_of_le_of_ne (not_lt.mp hgt) hp1
        have hPpos := explicitPoly_pos hθ (le_of_lt hx1) (le_of_lt hx2)
        have hdenom : (x + 1) ^ 2 * (4 * x ^ 2 - (θ + 7) * x + 2 * (θ + 1)) + 4 ≠ 0 := by
          dsimp [explicitPoly] at hPpos; linarith
        have hval :
            explicitResonantPotential θ x * explicitHalfBoundState θ x =
              explicitPolySecondDeriv θ x := by
          rw [explicitResonantPotential_apply, explicitHalfBoundState_apply,
            ite_false_eq' _ _ _ hlt, ite_true_eq' _ _ _ (le_of_lt hx2),
            ite_false_eq' _ _ _ hlt, ite_true_eq' _ _ _ (le_of_lt hx2),
            div_mul_eq_mul_div, div_eq_iff hdenom]
          dsimp [explicitPolySecondDeriv]; ring
        rw [hval]
        exact (explicitPolyDeriv_hasDerivAt θ x).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx1 hx2) fun _ hy =>
            explicitHalfBoundStateDeriv_of_Icc (le_of_lt hy.1) (le_of_lt hy.2))
  · rw [resonanceContrast_apply, hu_m1, hu_1, div_one]

/-- Counterexample to `main.tex:1011`: at $\theta = -1 \ne 0$, the denominator of
$V_{-1}(x)$ in eq. `(5.14)` vanishes at a point $x_* \in (0, 1)$ while its numerator is nonzero,
so $V_{-1}$ has a non-removable pole in $(-1, 1)$ and is not a regular resonant potential. -/
theorem explicitPotential_neg_one_pole :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      (x + 1) ^ 2 * (4 * x ^ 2 - (-1 + 7) * x + 2 * (-1 + 1)) + 4 = 0 ∧
      48 * x ^ 2 + 6 * (1 - (-1)) * x - 16 ≠ 0 := by
  let P : ℝ → ℝ := fun x => (x + 1) ^ 2 * (4 * x ^ 2 - (-1 + 7) * x + 2 * (-1 + 1)) + 4
  have hP_cont : Continuous P := by unfold P; fun_prop
  have hP0 : P 0 = 4 := by dsimp [P]; norm_num
  have hP1 : P 1 = -4 := by dsimp [P]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P 1) (P 0) := ⟨by linarith, by linarith⟩
  obtain ⟨x, hxIcc, hxP⟩ := intermediate_value_Icc' zero_le_one hP_cont.continuousOn h0_mem
  have hx0 : x ≠ 0 := fun h => by subst h; linarith
  have hx1 : x ≠ 1 := fun h => by subst h; linarith
  refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hx1⟩, hxP, fun hxN => ?_⟩
  have hid :
      576 * ((x + 1) ^ 2 * (4 * x ^ 2 - (-1 + 7) * x + 2 * (-1 + 1)) + 4) -
        (48 * x ^ 2 + 12 * x - 83) * (48 * x ^ 2 + 6 * (1 - (-1)) * x - 16) =
      -2268 * x + 976 := by
    ring
  dsimp [P] at hxP
  rw [hxP, hxN] at hid
  have hxval : x = 244 / 567 := by linarith
  rw [hxval] at hxN
  norm_num at hxN

end Papers.arxiv_2503_23837
