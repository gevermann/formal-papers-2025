module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Hatifi, "Geometry-Controlled
   Freezing and Revival of Bell Nonlocality through Environmental Memory", arXiv:2508.07046
   (v2), https://arxiv.org/abs/2508.07046, DOI: https://doi.org/10.1103/mycc-r3bx. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_07046.DiscreteModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete-Mode Poincaré Recurrences, Trace Distance, and Backflow (`arXiv:2508.07046v2`)

Formalizes discrete-mode Poincaré revivals `T_P = 2π / δω` (`= 2L / v`), exact single-excitation
trace distance `D(t) = 2 |a(t) s(t)|`, non-negativity, Markovian vanishing, and strict positivity
under backflow for the Breuer–Laine–Piilo (BLP) trace-distance backflow functional `𝒩` and Bell
nonlocality backflow witness `𝒩_B`, the separable initial-state freezing/revival regime of
Figure 1 (`|eg⟩`, `d = λ₀ / 4`), and geometry-controlled dark-Bell-state nonlocality freezing at
nodal separations (`bellNonlocality_freezing_antisym` and `bellNonlocality_freezing_sym`).

## Main declarations
- `poincareTime`, `poincareTime_waveguide`, `rotatingPhase_periodic_poincareTime`: Poincaré revival
  period `T_P = 2π / δω = 2L / v` and rotating-frame phase periodicity.
- `normalModeState`, `normalModeState_poincare_revival`, `normalModeState_population_revival`:
  exact normal-mode state and population revivals on uniformly spaced discrete mode lattices.
- `traceDist_singleExcitation_pair`, `traceDist_singleExcitation_evolution`,
  `traceDist_singleExcitation_general_d_counterexample`, `two_mul_norm_mul_le_normSq_add`,
  `two_mul_norm_mul_le_one`, `two_mul_norm_mul_eq_one_iff`: closed-form single-excitation trace
  distance `D(t) = 2 |a(t) s(t)|` under the node symmetry `sin(2 k₀ d) = 0`, explicit off-node
  counterexample at `k₀ d = π / 4`, and optimal distinguishability bounds.
- `blpBackflow`, `bellBackflow`, `blpBackflow_nonneg`, `bellBackflow_nonneg`,
  `blpBackflow_eq_zero_of_antitoneOn`, `bellBackflow_eq_zero_of_antitoneOn`,
  `blpBackflow_pos_of_lt`, `bellBackflow_pos_of_lt`: BLP and Bell backflow functionals,
  Markovian vanishing, and strict positivity whenever backflow occurs.
- `fig1_separable_initial_state`: analytical verification of the Figure 1 separable initial state
  `|eg⟩` (`s(0) = a(0) = 1/√2`, `S_max(1, 0) = 2`, `D(0) = 1`, and frozen `‖s(t)‖² = 1/2` at
  `cos(k₀ d) = 0`).
- `bellNonlocality_freezing_antisym`, `bellNonlocality_freezing_sym`: exact dark-Bell-state
  nonlocality freezing (`S_max = 2 √2`, `𝒩_B = 0`) at nodal separations `sin(k₀ d) = 0` for `|A⟩`
  and `cos(k₀ d) = 0` for `|S⟩`.

## Source correspondence
- `Manuscript.tex` lines 98–166, Fig. 1 and lines 134–145 (`arXiv:2508.07046v2`).

## Formalization Notes
- `Manuscript.tex:131` (`arXiv:2508.07046v2`) states `D(t) = 2 |a(t) s(t)|` for the evolved
  orthogonal pair `{|eg⟩⟨eg|, |ge⟩⟨ge|}` without restricting `k₀ d`. At off-node separations such
  as `k₀ d = π / 4`, the single-mode exact solution yields `D(t) = 0 ≠ 1 / 2 = 2 |a(t) s(t)|`
  (`traceDist_singleExcitation_general_d_counterexample`). The sharp repair
  (`traceDist_singleExcitation_evolution`) proves `D(t) = 2 |a(t) s(t)|` for all `t` under the
  node symmetry condition `sin(2 k₀ d) = 0`.
-/

namespace Papers.arxiv_2508_07046

open Complex
open scoped ComplexOrder Interval MatrixOrder

public section

/-- Poincaré recurrence time `T_P = 2π / δω` (`= 2L / v`) for a discrete bath with uniform mode
spacing `δω` (`Manuscript.tex`, line 160). -/
@[expose] noncomputable def poincareTime (δω : ℝ) : ℝ :=
  2 * Real.pi / δω

theorem poincareTime_def (δω : ℝ) :
    poincareTime δω = 2 * Real.pi / δω := rfl

/-- Equivalence `T_P = 2L / v` when the waveguide mode spacing is `δω = π v / L`. -/
theorem poincareTime_waveguide {L v : ℝ} (hL : L ≠ 0) (hv : v ≠ 0) :
    poincareTime (Real.pi * v / L) = 2 * L / v := by
  rw [poincareTime_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hL, hv, hpi]

/-- Exact periodicity of rotating-frame phase factors `exp(-i (ω_k - ω₀) t)` at integer multiples
of the Poincaré time `T_P = 2π / δω` when `ω_k = ω₀ + m_k δω`. -/
theorem rotatingPhase_periodic_poincareTime {ω₀ δω ωk : ℝ} {m n : ℤ}
    (hδω : δω ≠ 0) (hω : ωk = ω₀ + (m : ℝ) * δω) (t : ℝ) :
    Complex.exp (-I * (((ωk - ω₀) * (t + (n : ℝ) * poincareTime δω) : ℝ) : ℂ)) =
      Complex.exp (-I * (((ωk - ω₀) * t : ℝ) : ℂ)) := by
  have harg :
      -I * (((ωk - ω₀) * (t + (n : ℝ) * poincareTime δω) : ℝ) : ℂ) =
        -I * (((ωk - ω₀) * t : ℝ) : ℂ) + ((-m * n : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hω, poincareTime_def]
    push_cast
    field_simp [hδω]
    ring
  have hper : Complex.exp (((-m * n : ℤ) : ℂ) * (2 * Real.pi * I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (-m * n)
  rw [harg, Complex.exp_add, hper, mul_one]

/-- Exact normal-mode superposition `Ψ(t) = ∑_j c_j e^{-i E_j t} v_j` in the single-excitation
sector. -/
@[expose] noncomputable def normalModeState {Nm : ℕ} {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (c : ι → ℂ) (v : ι → (Unit ⊕ Unit ⊕ Fin Nm → ℂ)) (t : ℝ) :
    Unit ⊕ Unit ⊕ Fin Nm → ℂ :=
  fun idx ↦ ∑ j : ι, c j * Complex.exp (-I * ((E j * t : ℝ) : ℂ)) * v j idx

theorem normalModeState_def {Nm : ℕ} {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (c : ι → ℂ) (v : ι → (Unit ⊕ Unit ⊕ Fin Nm → ℂ)) (t : ℝ) :
    normalModeState E c v t =
      fun idx ↦ ∑ j : ι, c j * Complex.exp (-I * ((E j * t : ℝ) : ℂ)) * v j idx := rfl

/-- Exact Poincaré recurrence of any quantized-lattice normal-mode state `Ψ(t)` at integer
multiples `t + n T_P` of the Poincaré time (`Manuscript.tex`, lines 160–162):
`Ψ(t + n T_P) = exp(-i ω₀ n T_P) • Ψ(t)` and all qubit and bath populations revive identically. -/
theorem normalModeState_poincare_revival {Nm : ℕ} {ι : Type*} [Fintype ι]
    {ω₀ δω : ℝ} (hδω : δω ≠ 0) {E : ι → ℝ}
    (hlattice : ∀ j : ι, ∃ m : ℤ, E j = ω₀ + (m : ℝ) * δω)
    (c : ι → ℂ) (v : ι → (Unit ⊕ Unit ⊕ Fin Nm → ℂ)) (t : ℝ) (n : ℤ) :
    normalModeState E c v (t + (n : ℝ) * poincareTime δω) =
      Complex.exp (-I * ((ω₀ * ((n : ℝ) * poincareTime δω) : ℝ) : ℂ)) •
        normalModeState E c v t := by
  ext idx
  simp only [normalModeState_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨m, hm⟩ := hlattice j
  have hphase :
      Complex.exp (-I * ((E j * (t + (n : ℝ) * poincareTime δω) : ℝ) : ℂ)) =
        Complex.exp (-I * ((ω₀ * ((n : ℝ) * poincareTime δω) : ℝ) : ℂ)) *
          Complex.exp (-I * ((E j * t : ℝ) : ℂ)) := by
    have hsplit :
        -I * ((E j * (t + (n : ℝ) * poincareTime δω) : ℝ) : ℂ) =
          -I * ((ω₀ * ((n : ℝ) * poincareTime δω) : ℝ) : ℂ) +
            (-I * ((E j * t : ℝ) : ℂ) +
              -I * (((E j - ω₀) * (0 + (n : ℝ) * poincareTime δω) : ℝ) : ℂ)) := by
      push_cast; ring
    have hzero_phase :
        Complex.exp (-I * (((E j - ω₀) * (0 + (n : ℝ) * poincareTime δω) : ℝ) : ℂ)) = 1 := by
      rw [rotatingPhase_periodic_poincareTime hδω hm 0]
      simp
    rw [hsplit, Complex.exp_add, Complex.exp_add, hzero_phase, mul_one]
  rw [hphase]
  ring

/-- Exact population revival of qubits and total bath occupation at Poincaré times `t + n T_P`. -/
theorem normalModeState_population_revival {Nm : ℕ} {ι : Type*} [Fintype ι]
    {ω₀ δω : ℝ} (hδω : δω ≠ 0) {E : ι → ℝ}
    (hlattice : ∀ j : ι, ∃ m : ℤ, E j = ω₀ + (m : ℝ) * δω)
    (c : ι → ℂ) (v : ι → (Unit ⊕ Unit ⊕ Fin Nm → ℂ)) (t : ℝ) (n : ℤ) :
    let Ψ := normalModeState E c v
    let t' := t + (n : ℝ) * poincareTime δω
    ‖Ψ t' (Sum.inl ())‖ ^ 2 = ‖Ψ t (Sum.inl ())‖ ^ 2 ∧
    ‖Ψ t' (Sum.inr (Sum.inl ()))‖ ^ 2 = ‖Ψ t (Sum.inr (Sum.inl ()))‖ ^ 2 ∧
    ∑ k : Fin Nm, ‖Ψ t' (Sum.inr (Sum.inr k))‖ ^ 2 =
      ∑ k : Fin Nm, ‖Ψ t (Sum.inr (Sum.inr k))‖ ^ 2 := by
  intro Ψ t'
  have hrev := congrFun (normalModeState_poincare_revival hδω hlattice c v t n)
  have hnorm : ‖Complex.exp (-I * ((ω₀ * ((n : ℝ) * poincareTime δω) : ℝ) : ℂ))‖ = 1 := by
    have : -I * ((ω₀ * ((n : ℝ) * poincareTime δω) : ℝ) : ℂ) =
        (((-(ω₀ * ((n : ℝ) * poincareTime δω)) : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Ψ, t']
    rw [hrev (Sum.inl ()), Pi.smul_apply, smul_eq_mul, norm_mul, hnorm, one_mul]
  · dsimp only [Ψ, t']
    rw [hrev (Sum.inr (Sum.inl ())), Pi.smul_apply, smul_eq_mul, norm_mul, hnorm, one_mul]
  · dsimp only [Ψ, t']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrev (Sum.inr (Sum.inr k)), Pi.smul_apply, smul_eq_mul, norm_mul, hnorm, one_mul]

private lemma singleExcitationState_diff_apply (s a : ℂ) (i j : Fin 2 × Fin 2) :
    (singleExcitationState (alphaOne s a) (alphaTwo s a) -
        singleExcitationState (alphaOne s (-a)) (alphaTwo s (-a))) i j =
      if i = (1, 0) ∧ j = (1, 0) then ((2 * (s * star a).re : ℝ) : ℂ)
      else if i = (1, 0) ∧ j = (0, 1) then a * star s - s * star a
      else if i = (0, 1) ∧ j = (1, 0) then s * star a - a * star s
      else if i = (0, 1) ∧ j = (0, 1) then ((-2 * (s * star a).re : ℝ) : ℂ)
      else 0 := by
  simp only [Matrix.sub_apply, singleExcitationState_apply, alphaOne_def, alphaTwo_def]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm_pos :
      ‖(s + a) / ((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (‖s‖ ^ 2 + ‖a‖ ^ 2 + 2 * (s * star a).re) / 2 := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs2,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hnorm_neg :
      ‖(s - a) / ((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (‖s‖ ^ 2 + ‖a‖ ^ 2 - 2 * (s * star a).re) / 2 := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs2,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hnorm_neg_a :
      ‖(s + -a) / ((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 =
        (‖s‖ ^ 2 + ‖a‖ ^ 2 - 2 * (s * star a).re) / 2 := by
    rw [← sub_eq_add_neg]; exact hnorm_neg
  have hnorm_sub_neg_a :
      ‖(s - -a) / ((Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 =
        (‖s‖ ^ 2 + ‖a‖ ^ 2 + 2 * (s * star a).re) / 2 := by
    rw [sub_neg_eq_add]; exact hnorm_pos
  have hcross :
      (s + a) / ((Real.sqrt 2 : ℝ) : ℂ) * star ((s - a) / ((Real.sqrt 2 : ℝ) : ℂ)) -
        (s + -a) / ((Real.sqrt 2 : ℝ) : ℂ) * star ((s - -a) / ((Real.sqrt 2 : ℝ) : ℂ)) =
      a * star s - s * star a := by
    simp only [map_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    simp only [map_sub, map_neg]
    field_simp
    ring
  have hcross_symm :
      (s - a) / ((Real.sqrt 2 : ℝ) : ℂ) * star ((s + a) / ((Real.sqrt 2 : ℝ) : ℂ)) -
        (s - -a) / ((Real.sqrt 2 : ℝ) : ℂ) * star ((s + -a) / ((Real.sqrt 2 : ℝ) : ℂ)) =
      s * star a - a * star s := by
    simp only [map_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    simp only [map_add, map_neg]
    field_simp
    ring
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, and_self, ↓reduceIte, one_ne_zero, and_false, and_true,
      sub_self, hnorm_pos, hnorm_neg, hnorm_neg_a, hnorm_sub_neg_a, hcross, hcross_symm] <;>
    push_cast <;> ring

private lemma block2x2_mem_unitaryGroup (u₁₁ u₁₂ u₂₁ u₂₂ : ℂ)
    (h1 : u₁₁ * star u₁₁ + u₁₂ * star u₁₂ = 1)
    (h2 : u₂₁ * star u₂₁ + u₂₂ * star u₂₂ = 1)
    (h3 : u₁₁ * star u₂₁ + u₁₂ * star u₂₂ = 0)
    (h4 : u₂₁ * star u₁₁ + u₂₂ * star u₁₂ = 0) :
    Matrix.of (fun i j : Fin 2 × Fin 2 ↦
      if i = (0, 0) ∧ j = (0, 0) then (1 : ℂ)
      else if i = (1, 1) ∧ j = (1, 1) then 1
      else if i = (1, 0) ∧ j = (1, 0) then u₁₁
      else if i = (1, 0) ∧ j = (0, 1) then u₁₂
      else if i = (0, 1) ∧ j = (1, 0) then u₂₁
      else if i = (0, 1) ∧ j = (0, 1) then u₂₂
      else 0) ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.isValue, one_ne_zero,
      zero_ne_one, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add, star_zero, star_one, mul_one] <;>
    rw [add_comm]
  · exact h2
  · exact h4
  · exact h3
  · exact h1

/-- Exact closed-form trace distance `D(t) = (1/2) ‖ρ₁(t) - ρ₂(t)‖₁ = 2 |a(t) s(t)|` for any
two single-excitation states with equal symmetric amplitude `s` and opposite antisymmetric
amplitudes `±a`, matching the evolved orthogonal pair `{|eg⟩⟨eg|, |ge⟩⟨ge|}` whenever
`sin(2 k₀ d) = 0` (`Manuscript.tex`, line 131). -/
theorem traceDist_singleExcitation_pair (s a : ℂ) :
    Matrix.schattenNorm 1
      (singleExcitationState (alphaOne s a) (alphaTwo s a) -
        singleExcitationState (alphaOne s (-a)) (alphaTwo s (-a))) / 2 =
    2 * ‖a * s‖ := by
  let Δ := singleExcitationState (alphaOne s a) (alphaTwo s a) -
    singleExcitationState (alphaOne s (-a)) (alphaTwo s (-a))
  change Matrix.schattenNorm 1 Δ / 2 = 2 * ‖a * s‖
  by_cases h0 : a * s = 0
  · have hΔ0 : Δ = 0 := by
      ext i j
      dsimp only [Δ]
      rw [singleExcitationState_diff_apply]
      rcases mul_eq_zero.mp h0 with rfl | rfl <;> split_ifs <;> simp
    rw [hΔ0, h0, Matrix.schattenNorm_zero (by norm_num)]
    simp
  · set r : ℝ := ‖a * s‖
    have hr : 0 < r := norm_pos_iff.mpr h0
    have hw_norm : ‖s * star a‖ = r := by
      rw [norm_mul, norm_star, mul_comm, ← norm_mul]
    have hw_sq : (s * star a).re ^ 2 + (s * star a).im ^ 2 = r ^ 2 := by
      have h1 : Complex.normSq (s * star a) = r ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hw_norm]
      simpa [Complex.normSq_apply, sq] using h1
    let x : ℝ := (s * star a).re
    let y : ℝ := (s * star a).im
    have him1 : (a * star s - s * star a) = -2 * I * (y : ℂ) := by
      apply Complex.ext <;> simp [y, Complex.mul_re, Complex.mul_im] <;> ring
    have him2 : (s * star a - a * star s) = 2 * I * (y : ℂ) := by
      apply Complex.ext <;> simp [y, Complex.mul_re, Complex.mul_im] <;> ring
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hsqC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = (r : ℂ) ^ 2 := by
      exact_mod_cast hw_sq
    have hΔ_apply (i j : Fin 2 × Fin 2) :
        Δ i j =
          if i = (1, 0) ∧ j = (1, 0) then ((2 * x : ℝ) : ℂ)
          else if i = (1, 0) ∧ j = (0, 1) then a * star s - s * star a
          else if i = (0, 1) ∧ j = (1, 0) then s * star a - a * star s
          else if i = (0, 1) ∧ j = (0, 1) then ((-2 * x : ℝ) : ℂ)
          else 0 :=
      singleExcitationState_diff_apply s a i j
    have hΔ1010 : Δ (1, 0) (1, 0) = ((2 * x : ℝ) : ℂ) := by simp [hΔ_apply]
    have hΔ1001 : Δ (1, 0) (0, 1) = -2 * I * (y : ℂ) := by
      rw [hΔ_apply]
      simp only [Prod.mk.injEq, Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false,
        ↓reduceIte]
      exact him1
    have hΔ0110 : Δ (0, 1) (1, 0) = 2 * I * (y : ℂ) := by
      rw [hΔ_apply]
      simp only [Prod.mk.injEq, Fin.isValue, one_ne_zero, zero_ne_one, and_self, false_and,
        ↓reduceIte]
      exact him2
    have hΔ0101 : Δ (0, 1) (0, 1) = ((-2 * x : ℝ) : ℂ) := by simp [hΔ_apply]
    have hΔ_zero_row00 : ∀ p : Fin 2 × Fin 2, Δ (0, 0) p = 0 := by
      intro p; rw [hΔ_apply]; split_ifs with h1 h2 h3 h4 <;> simp_all
    have hΔ_zero_row11 : ∀ p : Fin 2 × Fin 2, Δ (1, 1) p = 0 := by
      intro p; rw [hΔ_apply]; split_ifs with h1 h2 h3 h4 <;> simp_all
    have hΔ_zero_col00 : ∀ p : Fin 2 × Fin 2, Δ p (0, 0) = 0 := by
      intro p; rw [hΔ_apply]; split_ifs with h1 h2 h3 h4 <;> simp_all
    have hΔ_zero_col11 : ∀ p : Fin 2 × Fin 2, Δ p (1, 1) = 0 := by
      intro p; rw [hΔ_apply]; split_ifs with h1 h2 h3 h4 <;> simp_all
    let u₁₁ : ℂ := (x : ℂ) / (r : ℂ)
    let u₁₂ : ℂ := -I * ((y : ℂ) / (r : ℂ))
    let u₂₁ : ℂ := I * ((y : ℂ) / (r : ℂ))
    let u₂₂ : ℂ := -(x : ℂ) / (r : ℂ)
    let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = (0, 0) ∧ j = (0, 0) then 1
        else if i = (1, 1) ∧ j = (1, 1) then 1
        else if i = (1, 0) ∧ j = (1, 0) then u₁₁
        else if i = (1, 0) ∧ j = (0, 1) then u₁₂
        else if i = (0, 1) ∧ j = (1, 0) then u₂₁
        else if i = (0, 1) ∧ j = (0, 1) then u₂₂
        else 0
    have hU_apply (i j : Fin 2 × Fin 2) :
        U i j =
          if i = (0, 0) ∧ j = (0, 0) then 1
          else if i = (1, 1) ∧ j = (1, 1) then 1
          else if i = (1, 0) ∧ j = (1, 0) then u₁₁
          else if i = (1, 0) ∧ j = (0, 1) then u₁₂
          else if i = (0, 1) ∧ j = (1, 0) then u₂₁
          else if i = (0, 1) ∧ j = (0, 1) then u₂₂
          else 0 := rfl
    have hU_norm : u₁₁ * star u₁₁ + u₁₂ * star u₁₂ = 1 := by
      simp only [u₁₁, u₁₂, star_div₀, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I, neg_neg]
      field_simp [hr_ne]
      linear_combination hsqC - (y : ℂ) ^ 2 * I_sq
    have hU_norm2 : u₂₁ * star u₂₁ + u₂₂ * star u₂₂ = 1 := by
      simp only [u₂₁, u₂₂, star_div₀, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I]
      field_simp [hr_ne]
      linear_combination hsqC - (y : ℂ) ^ 2 * I_sq
    have hU_orth1 : u₁₁ * star u₂₁ + u₁₂ * star u₂₂ = 0 := by
      simp only [u₁₁, u₁₂, u₂₁, u₂₂, star_div₀, star_mul, star_neg, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      field_simp [hr_ne]
      ring
    have hU_orth2 : u₂₁ * star u₁₁ + u₂₂ * star u₁₂ = 0 := by
      simp only [u₁₁, u₁₂, u₂₁, u₂₂, star_div₀, star_mul, star_neg, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      field_simp [hr_ne]
      ring
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
      block2x2_mem_unitaryGroup u₁₁ u₁₂ u₂₁ u₂₂ hU_norm hU_norm2 hU_orth1 hU_orth2
    have hΔU_diag :
        Δ * U = Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦
          if p = (1, 0) ∨ p = (0, 1) then ((2 * r : ℝ) : ℂ) else 0) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hU_apply]
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero,
          and_self, and_false, false_and, or_self, or_false, or_true, ↓reduceIte,
          hΔ_zero_row00, hΔ_zero_row11, hΔ_zero_col00, hΔ_zero_col11,
          hΔ1010, hΔ1001, hΔ0110, hΔ0101,
          mul_zero, zero_mul, add_zero, zero_add, u₁₁, u₁₂, u₂₁, u₂₂]
      · push_cast; field_simp [hr_ne]; linear_combination hsqC - (y : ℂ) ^ 2 * I_sq
      · push_cast; field_simp [hr_ne]; ring
      · push_cast; field_simp [hr_ne]; ring
      · push_cast; field_simp [hr_ne]; linear_combination hsqC - (y : ℂ) ^ 2 * I_sq
    have hΔU_psd : (Δ * U).PosSemidef := by
      rw [hΔU_diag, Matrix.posSemidef_diagonal_iff]
      intro p
      split_ifs
      · exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 * r)
      · exact le_rfl
    have hΔU_tr : (Δ * U).trace.re = 4 * r := by
      rw [hΔU_diag, Matrix.trace_diagonal]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq, Fin.isValue,
        zero_ne_one, one_ne_zero, and_self, and_false, false_and, or_self, or_false, or_true,
        ↓reduceIte, add_zero, zero_add, Complex.add_re, Complex.ofReal_re]
      ring
    have hschatten : Matrix.schattenNorm 1 Δ = 4 * r := by
      rw [← Matrix.schattenNorm_mul_unitary 1 Δ ⟨U, hU_mem⟩,
        Matrix.schattenNorm_eq_re_trace_rpow 1 (Δ * U),
        CFC.rpow_eq_cfc_real (CFC.abs_nonneg _),
        show (fun t : ℝ ↦ t ^ (1 : ℝ)) = fun t ↦ t from funext Real.rpow_one,
        Matrix.abs_of_posSemidef hΔU_psd,
        cfc_id' ℝ (Δ * U) hΔU_psd.isHermitian.isSelfAdjoint]
      simpa using hΔU_tr
    rw [hschatten]
    ring

/-- Upper bound `2 |a s| ≤ ‖s‖^2 + ‖a‖^2` on the single-excitation trace distance. -/
theorem two_mul_norm_mul_le_normSq_add (s a : ℂ) :
    2 * ‖a * s‖ ≤ ‖s‖ ^ 2 + ‖a‖ ^ 2 := by
  rw [norm_mul]
  nlinarith [sq_nonneg (‖s‖ - ‖a‖)]

/-- Upper bound `2 |a s| ≤ 1` when `‖s‖^2 + ‖a‖^2 ≤ 1`. -/
theorem two_mul_norm_mul_le_one {s a : ℂ} (h : ‖s‖ ^ 2 + ‖a‖ ^ 2 ≤ 1) :
    2 * ‖a * s‖ ≤ 1 :=
  (two_mul_norm_mul_le_normSq_add s a).trans h

/-- Equality `2 |a s| = 1` holds on normalized single-excitation states `‖s‖^2 + ‖a‖^2 ≤ 1`
if and only if `‖s‖^2 = 1/2` and `‖a‖^2 = 1/2`. -/
theorem two_mul_norm_mul_eq_one_iff {s a : ℂ} (h : ‖s‖ ^ 2 + ‖a‖ ^ 2 ≤ 1) :
    2 * ‖a * s‖ = 1 ↔ ‖s‖ ^ 2 = 1 / 2 ∧ ‖a‖ ^ 2 = 1 / 2 := by
  constructor
  · intro heq
    have hsq : (‖s‖ - ‖a‖) ^ 2 ≤ 0 := by
      rw [norm_mul] at heq
      nlinarith
    have hdiff : ‖s‖ - ‖a‖ = 0 := by nlinarith [sq_nonneg (‖s‖ - ‖a‖)]
    have hnorm_eq : ‖s‖ = ‖a‖ := sub_eq_zero.mp hdiff
    rw [norm_mul, ← hnorm_eq, ← sq] at heq
    have hs2 : ‖s‖ ^ 2 = 1 / 2 := by linarith
    have ha2 : ‖a‖ ^ 2 = 1 / 2 := by rw [← hnorm_eq, hs2]
    exact ⟨hs2, ha2⟩
  · rintro ⟨hs2, ha2⟩
    have hs : ‖s‖ = Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq (norm_nonneg s), hs2]
    have ha : ‖a‖ = Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq (norm_nonneg a), ha2]
    rw [norm_mul, ha, hs, Real.mul_self_sqrt (by norm_num)]
    ring

private lemma isSingleExcitationSchrodingerAt_sub {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ α₁' α₂' : ℝ → ℂ} {β β' : ℝ → Fin Nm → ℂ} {t : ℝ}
    (h1 : IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t)
    (h2 : IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁' α₂' β' t) :
    IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g
      (fun r ↦ α₁ r - α₁' r) (fun r ↦ α₂ r - α₂' r) (fun r k ↦ β r k - β' r k) t := by
  rcases h1 with ⟨ha1, ha2, hb⟩
  rcases h2 with ⟨ha1', ha2', hb'⟩
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · convert ha1.sub ha1' using 1
    simp only [Finset.sum_sub_distrib, mul_sub]
    ring
  · convert ha2.sub ha2' using 1
    simp only [Finset.sum_sub_distrib, mul_sub]
    ring
  · convert (hb k).sub (hb' k) using 1
    ring

private lemma isSingleExcitationSchrodingerAt_swap {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ} {t : ℝ}
    (hnode : Real.sin (2 * (k₀ * d)) = 0)
    (hsol : IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) :
    let σ : ℂ := if Real.cos (k₀ * d) = 0 then -1 else 1
    IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₂ α₁ (fun r k ↦ σ * β r k) t := by
  intro σ
  rcases hsol with ⟨ha1, ha2, hb⟩
  have hzero : Real.sin (k₀ * d) = 0 ∨ Real.cos (k₀ * d) = 0 := by
    have h2 := Real.sin_two_mul (k₀ * d)
    rw [hnode] at h2
    rcases mul_eq_zero.mp h2.symm with h | hcos
    · left; exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    · right; exact hcos
  have hphase :
      Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * σ = Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) ∧
      Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * σ = Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) := by
    have hsum : Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) =
        ((Real.cos (k₀ * d) : ℝ) : ℂ) + I * ((Real.sin (k₀ * d) : ℝ) : ℂ) := by
      rw [mul_comm I, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hdiff : Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) =
        ((Real.cos (k₀ * d) : ℝ) : ℂ) - I * ((Real.sin (k₀ * d) : ℝ) : ℂ) := by
      have : -I * ((k₀ * d : ℝ) : ℂ) = (((-(k₀ * d) : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rcases hzero with hsin | hcos
    · by_cases hc : Real.cos (k₀ * d) = 0
      · have h1 := Real.sin_sq_add_cos_sq (k₀ * d)
        rw [hsin, hc] at h1
        norm_num at h1
      · simp only [σ, hc, ↓reduceIte, mul_one, hsum, hdiff, hsin, Complex.ofReal_zero, mul_zero,
          add_zero, sub_zero, and_self]
    · simp only [σ, hcos, ↓reduceIte, mul_neg_one, hsum, hdiff, Complex.ofReal_zero, zero_add,
        zero_sub, neg_neg, and_self]
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · convert ha2 using 1
    congr 1
    have hsum :
        ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * β t k =
          ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * (σ * β t k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * β t k
          = (g k : ℂ) * (Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * σ) * β t k := by
            rw [hphase.1]
        _ = (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * (σ * β t k) := by ring
    rw [hsum]
    ring
  · convert ha1 using 1
    congr 1
    have hsum :
        ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * β t k =
          ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * (σ * β t k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * β t k
          = (g k : ℂ) * (Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * σ) * β t k := by
            rw [hphase.2]
        _ = (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * (σ * β t k) := by ring
    rw [hsum]
    ring
  · convert (hb k).const_mul σ using 1
    symm
    calc σ * (-I * ((ω k : ℂ) * β t k +
          (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * α₁ t +
          (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * α₂ t))
        = -I * ((ω k : ℂ) * (σ * β t k) +
            (g k : ℂ) * (Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * σ) * α₁ t +
            (g k : ℂ) * (Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * σ) * α₂ t) := by ring
      _ = -I * ((ω k : ℂ) * (σ * β t k) +
            (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * α₂ t +
            (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * α₁ t) := by
          rw [hphase.1, hphase.2]; ring

/-- Dynamical justification of `D(t) = 2 |a(t) s(t)|` (`Manuscript.tex`, line 131) under the
geometric node condition `sin(2 k₀ d) = 0`: for any two solutions `(α₁, α₂, β)` starting from
`|eg, {0}⟩` and `(α₁', α₂', β')` starting from `|ge, {0}⟩`, symmetry gives `s'(t) = s(t)` and
`a'(t) = -a(t)`, so `(1/2) ‖ρ₁(t) - ρ₂(t)‖₁ = 2 |a(t) s(t)|` identically for all `t`. -/
theorem traceDist_singleExcitation_evolution {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    (hnode : Real.sin (2 * (k₀ * d)) = 0)
    {α₁ α₂ α₁' α₂' : ℝ → ℂ} {β β' : ℝ → Fin Nm → ℂ}
    (hinit1 : α₁ 0 = 1 ∧ α₂ 0 = 0 ∧ β 0 = 0)
    (hinit2 : α₁' 0 = 0 ∧ α₂' 0 = 1 ∧ β' 0 = 0)
    (hsol1 : ∀ t : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t)
    (hsol2 : ∀ t : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁' α₂' β' t)
    (t : ℝ) :
    Matrix.schattenNorm 1
      (singleExcitationState (α₁ t) (α₂ t) - singleExcitationState (α₁' t) (α₂' t)) / 2 =
      2 * ‖antisymAmp (α₁ t) (α₂ t) * symAmp (α₁ t) (α₂ t)‖ := by
  let σ : ℂ := if Real.cos (k₀ * d) = 0 then -1 else 1
  let δα₁ : ℝ → ℂ := fun r ↦ α₁' r - α₂ r
  let δα₂ : ℝ → ℂ := fun r ↦ α₂' r - α₁ r
  let δβ : ℝ → Fin Nm → ℂ := fun r k ↦ β' r k - σ * β r k
  let N : ℝ → ℝ := fun r ↦ ‖δα₁ r‖ ^ 2 + ‖δα₂ r‖ ^ 2 + ∑ k : Fin Nm, ‖δβ r k‖ ^ 2
  have hderiv : ∀ r : ℝ, HasDerivAt N 0 r := fun r ↦
    singleExcitation_normSq_deriv_zero
      (isSingleExcitationSchrodingerAt_sub (hsol2 r)
        (isSingleExcitationSchrodingerAt_swap hnode (hsol1 r)))
  have hconst : N t = N 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t 0
  have hN0 : N 0 = 0 := by
    simp [N, δα₁, δα₂, δβ, hinit1.1, hinit1.2.1, hinit1.2.2, hinit2.1, hinit2.2.1, hinit2.2.2]
  have hNt : N t = 0 := hconst.trans hN0
  have h1 : ‖δα₁ t‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ‖δα₂ t‖ ^ 2 + ∑ k : Fin Nm, ‖δβ t k‖ ^ 2 := by positivity
    linarith [sq_nonneg ‖δα₁ t‖]
  have h2 : ‖δα₂ t‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ‖δα₁ t‖ ^ 2 + ∑ k : Fin Nm, ‖δβ t k‖ ^ 2 := by positivity
    linarith [sq_nonneg ‖δα₂ t‖]
  have hα₁' : α₁' t = α₂ t := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
  have hα₂' : α₂' t = α₁ t := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  have hpair1 : α₁ t = alphaOne (symAmp (α₁ t) (α₂ t)) (antisymAmp (α₁ t) (α₂ t)) ∧
      α₂ t = alphaTwo (symAmp (α₁ t) (α₂ t)) (antisymAmp (α₁ t) (α₂ t)) :=
    ⟨(alphaOne_symAmp_antisymAmp _ _).symm, (alphaTwo_symAmp_antisymAmp _ _).symm⟩
  have hpair2 : α₁' t = alphaOne (symAmp (α₁ t) (α₂ t)) (-antisymAmp (α₁ t) (α₂ t)) ∧
      α₂' t = alphaTwo (symAmp (α₁ t) (α₂ t)) (-antisymAmp (α₁ t) (α₂ t)) := by
    rw [hα₁', hα₂']
    constructor
    · rw [alphaOne_def, symAmp_def, antisymAmp_def]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
      field_simp [hne]; rw [hsq]; ring
    · rw [alphaTwo_def, symAmp_def, antisymAmp_def]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
      field_simp [hne]; rw [hsq]; ring
  have htr := traceDist_singleExcitation_pair (symAmp (α₁ t) (α₂ t)) (antisymAmp (α₁ t) (α₂ t))
  rw [← hpair1.1, ← hpair1.2, ← hpair2.1, ← hpair2.2] at htr
  exact htr

/-- Counterexample showing that `D(t) = 2 |a(t) s(t)|` (`Manuscript.tex`, line 131) requires
the node condition `sin(2 k₀ d) = 0`: for a single resonant mode (`Nm = 1, ω₀ = 0, J = 0, ω = 0,`
`g = 1`) at `k₀ d = π / 4`, exact solutions from `|eg, {0}⟩` and `|ge, {0}⟩` satisfy
`ρ₁(t) = ρ₂(t)` at `t = π / (2 √2)` (`D(t) = 0`), while `2 |a(t) s(t)| = 1 / 2 ≠ 0`. -/
theorem traceDist_singleExcitation_general_d_counterexample :
    let Nm := 1
    let ω₀ : ℝ := 0
    let J : ℝ := 0
    let k₀ : ℝ := 1
    let d : ℝ := Real.pi / 4
    let ω : Fin Nm → ℝ := fun _ ↦ 0
    let g : Fin Nm → ℝ := fun _ ↦ 1
    let α₁ : ℝ → ℂ := fun t ↦ ((1 + Real.cos (Real.sqrt 2 * t)) / 2 : ℝ)
    let α₂ : ℝ → ℂ := fun t ↦ I * ((1 - Real.cos (Real.sqrt 2 * t)) / 2 : ℝ)
    let β : ℝ → Fin Nm → ℂ := fun t _ ↦
      -I * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) *
        ((Real.sin (Real.sqrt 2 * t) : ℝ) : ℂ)
    let α₁' : ℝ → ℂ := fun t ↦ -I * ((1 - Real.cos (Real.sqrt 2 * t)) / 2 : ℝ)
    let α₂' : ℝ → ℂ := fun t ↦ ((1 + Real.cos (Real.sqrt 2 * t)) / 2 : ℝ)
    let β' : ℝ → Fin Nm → ℂ := fun t _ ↦
      -I * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) *
        ((Real.sin (Real.sqrt 2 * t) : ℝ) : ℂ)
    let t := Real.pi / (2 * Real.sqrt 2)
    (α₁ 0 = 1 ∧ α₂ 0 = 0 ∧ β 0 = 0) ∧
    (α₁' 0 = 0 ∧ α₂' 0 = 1 ∧ β' 0 = 0) ∧
    (∀ r : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β r) ∧
    (∀ r : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁' α₂' β' r) ∧
    Matrix.schattenNorm 1
      (singleExcitationState (α₁ t) (α₂ t) - singleExcitationState (α₁' t) (α₂' t)) / 2 = 0 ∧
    2 * ‖antisymAmp (α₁ t) (α₂ t) * symAmp (α₁ t) (α₂ t)‖ = 1 / 2 := by
  intro Nm ω₀ J k₀ d ω g α₁ α₂ β α₁' α₂' β' t
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcos_d : ∀ r : ℝ, HasDerivAt (fun s ↦ ((Real.cos (Real.sqrt 2 * s) : ℝ) : ℂ))
      ((-Real.sqrt 2 * Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) r := by
    intro r
    have h1 := ((Real.hasDerivAt_cos (Real.sqrt 2 * r)).comp r
      (by simpa using (hasDerivAt_id r).const_mul (Real.sqrt 2))).ofReal_comp
    have h2 : -Real.sin (Real.sqrt 2 * r) * Real.sqrt 2 =
        -Real.sqrt 2 * Real.sin (Real.sqrt 2 * r) := by ring
    simpa only [Function.comp_def, h2] using h1
  have hsin_d : ∀ r : ℝ, HasDerivAt (fun s ↦ ((Real.sin (Real.sqrt 2 * s) : ℝ) : ℂ))
      ((Real.sqrt 2 * Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ) r := by
    intro r
    have h1 := ((Real.hasDerivAt_sin (Real.sqrt 2 * r)).comp r
      (by simpa using (hasDerivAt_id r).const_mul (Real.sqrt 2))).ofReal_comp
    have h2 : Real.cos (Real.sqrt 2 * r) * Real.sqrt 2 =
        Real.sqrt 2 * Real.cos (Real.sqrt 2 * r) := mul_comm _ _
    simpa only [Function.comp_def, h2] using h1
  have hexp_mul :
      Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : I * ((k₀ * d : ℝ) : ℂ) + -I * ((k₀ * d : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hphase_sq : Complex.exp (2 * (I * ((k₀ * d : ℝ) : ℂ))) = I := by
    have harg : 2 * (I * ((k₀ * d : ℝ) : ℂ)) = (((Real.pi / 2 : ℝ) : ℂ) * I) := by
      simp only [k₀, d]
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hexp_sq1 :
      Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) = I := by
    rw [← Complex.exp_add, show I * ((k₀ * d : ℝ) : ℂ) + I * ((k₀ * d : ℝ) : ℂ) =
      2 * (I * ((k₀ * d : ℝ) : ℂ)) by ring, hphase_sq]
  have hexp_sq2 :
      Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) = -I := by
    have h1 : Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) ^ 2 = I := by
      simpa [sq] using hexp_sq1
    have hmul := congrArg (· * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) ^ 2) h1
    have hprod :
        Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) ^ 2 *
          Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) ^ 2 = 1 := by
      rw [← mul_pow, hexp_mul, one_pow]
    rw [hprod] at hmul
    have h2 := congrArg (I * ·) hmul
    simp only [mul_one, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at h2
    rw [← sq]
    linear_combination h2
  have hsol1_all : ∀ r : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β r := by
    intro r
    have hmul_s2 : ((-Real.sqrt 2 * Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) =
        -((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_neg]
    have hmul_c2 : ((Real.sqrt 2 * Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
    refine ⟨?_, ?_, fun k ↦ ?_⟩
    · have hfn : α₁ = fun s ↦ ((1 : ℂ) + ((Real.cos (Real.sqrt 2 * s) : ℝ) : ℂ)) / 2 := by
        ext s
        simp only [α₁, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
          Complex.ofReal_ofNat]
      rw [hfn]
      convert ((hasDerivAt_const r (1 : ℂ)).add (hcos_d r)).div_const (2 : ℂ) using 1
      simp only [Nm, ω₀, J, g, Fin.sum_univ_one, β, zero_add, zero_mul, one_mul,
        Complex.ofReal_zero, Complex.ofReal_one, hmul_s2]
      have h1 : Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
          (-I * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) =
          -I / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) := by
        calc _ = (-I / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) *
              (Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
                Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hexp_mul, mul_one]
      rw [h1]
      field_simp [hs2_ne]
      ring_nf
      rw [hs2_sq, Complex.I_sq]
      ring
    · have hfn : α₂ = fun s ↦ I * (((1 : ℂ) - ((Real.cos (Real.sqrt 2 * s) : ℝ) : ℂ)) / 2) := by
        ext s
        simp only [α₂, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_ofNat]
      rw [hfn]
      convert (((hasDerivAt_const r (1 : ℂ)).sub (hcos_d r)).div_const (2 : ℂ)).const_mul I using 1
      simp only [Nm, ω₀, J, g, Fin.sum_univ_one, β, zero_add, zero_mul, one_mul,
        Complex.ofReal_zero, Complex.ofReal_one, hmul_s2]
      have h2 : Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
          (-I * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) =
          (-1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) := by
        calc _ = (-I / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) *
              (Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
                Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) := by ring
          _ = (-I / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) * (-I) := by
              rw [hexp_sq2]
          _ = _ := by ring_nf; rw [Complex.I_sq]; ring
      rw [h2]
      field_simp [hs2_ne]
      ring_nf
      rw [hs2_sq]
    · have hfn : (fun s ↦ β s k) = fun s ↦
          (-I * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ)) *
            ((Real.sin (Real.sqrt 2 * s) : ℝ) : ℂ) := rfl
      rw [hfn]
      convert (hsin_d r).const_mul _ using 1
      simp only [ω, g, α₁, α₂, zero_add, zero_mul, one_mul, Complex.ofReal_zero,
        Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_ofNat, hmul_c2]
      have hI : Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
          (I * ((1 - ((Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ)) / 2)) =
          -Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
            ((1 - ((Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ)) / 2) := by
        have h := congrArg (Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * ·) hexp_sq2
        rw [← mul_assoc, hexp_mul, one_mul] at h
        have hI0 : Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * I =
            -Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) := by linear_combination h
        rw [← mul_assoc, hI0]
      rw [hI]
      field_simp [hs2_ne]
      ring
  have hsol2_all : ∀ r : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁' α₂' β' r := by
    intro r
    have hmul_s2 : ((-Real.sqrt 2 * Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) =
        -((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_neg]
    have hmul_c2 : ((Real.sqrt 2 * Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
    refine ⟨?_, ?_, fun k ↦ ?_⟩
    · have hfn : α₁' = fun s ↦ -I * (((1 : ℂ) - ((Real.cos (Real.sqrt 2 * s) : ℝ) : ℂ)) / 2) := by
        ext s
        simp only [α₁', Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_ofNat]
      rw [hfn]
      convert (((hasDerivAt_const r (1 : ℂ)).sub (hcos_d r)).div_const (2 : ℂ)).const_mul (-I)
        using 1
      simp only [Nm, ω₀, J, g, Fin.sum_univ_one, β', zero_add, zero_mul, one_mul,
        Complex.ofReal_zero, Complex.ofReal_one, hmul_s2]
      have h1 : Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
          (-I * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) =
          (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) := by
        calc _ = (-I / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) *
              (Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
                Complex.exp (I * ((k₀ * d : ℝ) : ℂ))) := by ring
          _ = (-I / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) * I := by
              rw [hexp_sq1]
          _ = _ := by ring_nf; rw [Complex.I_sq]; ring
      rw [h1]
      field_simp [hs2_ne]
      ring_nf
      rw [hs2_sq]
    · have hfn : α₂' = fun s ↦ ((1 : ℂ) + ((Real.cos (Real.sqrt 2 * s) : ℝ) : ℂ)) / 2 := by
        ext s
        simp only [α₂', Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
          Complex.ofReal_ofNat]
      rw [hfn]
      convert ((hasDerivAt_const r (1 : ℂ)).add (hcos_d r)).div_const (2 : ℂ) using 1
      simp only [Nm, ω₀, J, g, Fin.sum_univ_one, β', zero_add, zero_mul, one_mul,
        Complex.ofReal_zero, Complex.ofReal_one, hmul_s2]
      have h1 : Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
          (-I * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) =
          -I / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ) := by
        calc _ = (-I / ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.sqrt 2 * r) : ℝ) : ℂ)) *
              (Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
                Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hexp_mul, mul_one]
      rw [h1]
      field_simp [hs2_ne]
      ring_nf
      rw [hs2_sq, Complex.I_sq]
      ring
    · have hfn : (fun s ↦ β' s k) = fun s ↦
          (-I * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ)) *
            ((Real.sin (Real.sqrt 2 * s) : ℝ) : ℂ) := rfl
      rw [hfn]
      convert (hsin_d r).const_mul _ using 1
      simp only [ω, g, α₁', α₂', zero_add, zero_mul, one_mul, Complex.ofReal_zero,
        Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_ofNat, hmul_c2]
      have hI : Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
          (-I * ((1 - ((Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ)) / 2)) =
          -Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
            ((1 - ((Real.cos (Real.sqrt 2 * r) : ℝ) : ℂ)) / 2) := by
        have h := congrArg (· * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) hexp_sq1
        rw [mul_assoc, hexp_mul, mul_one] at h
        have hI0 : Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * (-I) =
            -Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) := by linear_combination h
        rw [← mul_assoc, hI0]
      rw [hI]
      field_simp [hs2_ne]
      ring
  have hcos_t : Real.cos (Real.sqrt 2 * t) = 0 := by
    have : Real.sqrt 2 * t = Real.pi / 2 := by
      simp only [t]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [this, Real.cos_pi_div_two]
  have hstate_eq : singleExcitationState (α₁ t) (α₂ t) =
      singleExcitationState (α₁' t) (α₂' t) := by
    have hα₁ : α₁ t = 1 / 2 := by dsimp only [α₁]; rw [hcos_t]; norm_num
    have hα₂ : α₂ t = I / 2 := by dsimp only [α₂]; rw [hcos_t]; norm_num; ring
    have hα₁' : α₁' t = -I / 2 := by dsimp only [α₁']; rw [hcos_t]; norm_num; ring
    have hα₂' : α₂' t = 1 / 2 := by dsimp only [α₂']; rw [hcos_t]; norm_num
    ext i j
    simp only [singleExcitationState_apply, hα₁, hα₂, hα₁', hα₂']
    have hn1 : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
    have hn2 : ‖I / 2‖ ^ 2 = 1 / 4 := by norm_num
    have hn3 : ‖-I / 2‖ ^ 2 = 1 / 4 := by norm_num
    have hc1 : (1 / 2 : ℂ) * star (I / 2) = -I / 4 := by
      simp; ring
    have hc2 : (-I / 2 : ℂ) * star (1 / 2 : ℂ) = -I / 4 := by
      simp; ring
    have hc3 : (I / 2 : ℂ) * star (1 / 2 : ℂ) = I / 4 := by
      simp; ring
    have hc4 : (1 / 2 : ℂ) * star (-I / 2) = I / 4 := by
      simp; ring
    simp only [hn1, hn2, hn3, hc1, hc2, hc3, hc4]
  refine ⟨⟨by simp [α₁], by simp [α₂], funext fun _ ↦ by simp [β]⟩,
    ⟨by simp [α₁'], by simp [α₂'], funext fun _ ↦ by simp [β']⟩,
    hsol1_all, hsol2_all, ?_, ?_⟩
  · rw [hstate_eq, sub_self, Matrix.schattenNorm_zero (by norm_num), zero_div]
  · have hα₁ : α₁ t = 1 / 2 := by dsimp only [α₁]; rw [hcos_t]; norm_num
    have hα₂ : α₂ t = I / 2 := by dsimp only [α₂]; rw [hcos_t]; norm_num; ring
    rw [hα₁, hα₂, antisymAmp_def, symAmp_def]
    have hmul : (((1 / 2 : ℂ) - I / 2) / ((Real.sqrt 2 : ℝ) : ℂ)) *
        (((1 / 2 : ℂ) + I / 2) / ((Real.sqrt 2 : ℝ) : ℂ)) = 1 / 4 := by
      field_simp [hs2_ne]
      rw [hs2_sq]
      linear_combination -(4 : ℂ) * Complex.I_sq
    rw [hmul]
    norm_num

/-- Breuer–Laine–Piilo (BLP) non-Markovianity backflow functional
`𝒩 = ∫_{t₀}^{t₁} max(0, dD/dt) dt` (`Manuscript.tex`, lines 134–137). -/
@[expose] noncomputable def blpBackflow (D : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, max 0 (deriv D t)

theorem blpBackflow_def (D : ℝ → ℝ) (t₀ t₁ : ℝ) :
    blpBackflow D t₀ t₁ = ∫ t in t₀..t₁, max 0 (deriv D t) := rfl

/-- Bell nonlocality backflow witness `𝒩_B = ∫_{t₀}^{t₁} max(0, dℬ/dt) dt`
(`Manuscript.tex`, lines 142–145). -/
@[expose] noncomputable def bellBackflow (B : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, max 0 (deriv B t)

theorem bellBackflow_def (B : ℝ → ℝ) (t₀ t₁ : ℝ) :
    bellBackflow B t₀ t₁ = ∫ t in t₀..t₁, max 0 (deriv B t) := rfl

/-- Non-negativity of the BLP backflow functional on `[t₀, t₁]`. -/
theorem blpBackflow_nonneg (D : ℝ → ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    0 ≤ blpBackflow D t₀ t₁ := by
  rw [blpBackflow_def]
  exact intervalIntegral.integral_nonneg ht fun _ _ ↦ le_max_left 0 _

/-- Non-negativity of the Bell backflow functional on `[t₀, t₁]`. -/
theorem bellBackflow_nonneg (B : ℝ → ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    0 ≤ bellBackflow B t₀ t₁ := by
  rw [bellBackflow_def]
  exact intervalIntegral.integral_nonneg ht fun _ _ ↦ le_max_left 0 _

private lemma max_zero_deriv_eq_zero_of_antitoneOn {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : AntitoneOn f (Set.Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Set.Ioo t₀ t₁) :
    max 0 (deriv f t) = 0 := by
  rw [max_eq_left_iff]
  by_cases hdiff : DifferentiableAt ℝ f t
  · have hslope : ∀ᶠ s in nhdsWithin t (Set.Ioi t \ {t}), slope f t s ≤ 0 := by
      have hIoo : Set.Ioo t₀ t₁ ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
      filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with s hs hsmem
      have hsgt : t < s := hsmem.1
      rw [slope_def_field]
      have hsub_pos : 0 < s - t := sub_pos.mpr hsgt
      have hf_le : f s ≤ f t :=
        hf ⟨ht.1.le, ht.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hsgt.le
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf_le) hsub_pos.le
    have hderiv_within : HasDerivWithinAt f (deriv f t) (Set.Ioi t) t :=
      hdiff.hasDerivAt.hasDerivWithinAt
    have hne : (nhdsWithin t (Set.Ioi t \ {t})).NeBot := by
      have hdiff_mem : (Set.Ioi t \ {t}) = Set.Ioi t := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro hx
        exact hx.ne'
      rw [hdiff_mem]
      exact nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_within) hslope
  · rw [deriv_zero_of_not_differentiableAt hdiff]

/-- Vanishing of the BLP backflow functional (`𝒩 = 0`) whenever `D(t)` is monotonically
non-increasing on `[t₀, t₁]`, as holds for every CP-divisible (Markovian) channel. -/
theorem blpBackflow_eq_zero_of_antitoneOn {D : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hD : AntitoneOn D (Set.Icc t₀ t₁)) :
    blpBackflow D t₀ t₁ = 0 := by
  rw [blpBackflow_def]
  have hae : ∀ t ∈ Set.uIoc t₀ t₁, t ≠ t₁ → max 0 (deriv D t) = 0 := by
    intro t ht_mem hne
    rw [Set.uIoc_of_le ht] at ht_mem
    exact max_zero_deriv_eq_zero_of_antitoneOn hD ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 hne⟩
  have hae' : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc t₀ t₁ → max 0 (deriv D t) = 0 := by
    have hne : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ≠ t₁ :=
      MeasureTheory.ae_iff.mpr
        (MeasureTheory.measure_mono_null (fun t ht' ↦ by simpa using ht')
          (MeasureTheory.measure_singleton t₁))
    filter_upwards [hne] with t ht_ne ht_mem
    exact hae t ht_mem ht_ne
  rw [intervalIntegral.integral_congr_ae hae', intervalIntegral.integral_zero]

/-- Vanishing of the Bell backflow functional (`𝒩_B = 0`) whenever `ℬ(t)` is monotonically
non-increasing on `[t₀, t₁]`. -/
theorem bellBackflow_eq_zero_of_antitoneOn {B : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hB : AntitoneOn B (Set.Icc t₀ t₁)) :
    bellBackflow B t₀ t₁ = 0 := by
  rw [bellBackflow_def]
  have hae : ∀ t ∈ Set.uIoc t₀ t₁, t ≠ t₁ → max 0 (deriv B t) = 0 := by
    intro t ht_mem hne
    rw [Set.uIoc_of_le ht] at ht_mem
    exact max_zero_deriv_eq_zero_of_antitoneOn hB ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 hne⟩
  have hae' : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc t₀ t₁ → max 0 (deriv B t) = 0 := by
    have hne : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ≠ t₁ :=
      MeasureTheory.ae_iff.mpr
        (MeasureTheory.measure_mono_null (fun t ht' ↦ by simpa using ht')
          (MeasureTheory.measure_singleton t₁))
    filter_upwards [hne] with t ht_ne ht_mem
    exact hae t ht_mem ht_ne
  rw [intervalIntegral.integral_congr_ae hae', intervalIntegral.integral_zero]

private lemma integral_max_zero_deriv_pos_of_lt {F : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hlt : F t₀ < F t₁)
    (hcont_deriv : ContinuousOn (deriv F) (Set.Icc t₀ t₁))
    (hdiff : ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ F t) :
    0 < ∫ t in t₀..t₁, max 0 (deriv F t) := by
  have ht_lt : t₀ < t₁ := by
    rcases eq_or_lt_of_le ht with rfl | h
    · exact absurd hlt (lt_irrefl _)
    · exact h
  have hcont_F : ContinuousOn F (Set.Icc t₀ t₁) :=
    fun t ht_mem ↦ (hdiff t ht_mem).continuousAt.continuousWithinAt
  have hmvt : ∀ x ∈ Set.Ioo t₀ t₁, HasDerivAt F (deriv F x) x :=
    fun x hx ↦ (hdiff x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F (deriv F) ht_lt hcont_F hmvt
  have hc_pos : 0 < deriv F c := by
    rw [hc_eq]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr ht_lt)
  have hcont_max : ContinuousOn (fun t ↦ max 0 (deriv F t)) (Set.Icc t₀ t₁) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc t₀ t₁)).sup hcont_deriv
  refine intervalIntegral.integral_pos ht_lt hcont_max (fun _ _ ↦ le_max_left 0 _) ?_
  refine ⟨c, ⟨hc_mem.1.le, hc_mem.2.le⟩, lt_of_lt_of_le hc_pos (le_max_right 0 _)⟩

/-- Strict positivity of the BLP non-Markovianity backflow functional (`0 < 𝒩`) whenever
`D(t₀) < D(t₁)` on `[t₀, t₁]` with continuous derivative. -/
theorem blpBackflow_pos_of_lt {D : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hlt : D t₀ < D t₁)
    (hcont : ContinuousOn (deriv D) (Set.Icc t₀ t₁))
    (hdiff : ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ D t) :
    0 < blpBackflow D t₀ t₁ := by
  rw [blpBackflow_def]
  exact integral_max_zero_deriv_pos_of_lt ht hlt hcont hdiff

/-- Strict positivity of the Bell nonlocality backflow witness (`0 < 𝒩_B`) whenever
`ℬ(t₀) < ℬ(t₁)` on `[t₀, t₁]` with continuous derivative. -/
theorem bellBackflow_pos_of_lt {B : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hlt : B t₀ < B t₁)
    (hcont : ContinuousOn (deriv B) (Set.Icc t₀ t₁))
    (hdiff : ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ B t) :
    0 < bellBackflow B t₀ t₁ := by
  rw [bellBackflow_def]
  exact integral_max_zero_deriv_pos_of_lt ht hlt hcont hdiff

/-- Analytical verification of the Figure 1 separable initial state `|eg⟩` (`α₁(0) = 1`,
`α₂(0) = 0`, `Manuscript.tex`, lines 106 and 155–164):
1. `s(0) = 1 / √2` and `a(0) = 1 / √2`, so `‖s(0)‖² = 1/2` and `‖a(0)‖² = 1/2`.
2. Initial maximal CHSH parameter `S_max(1, 0) = 2` (no initial Bell violation) and initial
   trace distance `D(0) = 1`.
3. At `cos(k₀ d) = 0` (`d = λ₀ / 4`), the symmetric component remains frozen at `‖s(t)‖² = 1/2`
   for all `t`. -/
theorem fig1_separable_initial_state {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ}
    (h01 : α₁ 0 = 1) (h02 : α₂ 0 = 0)
    (hcos : Real.cos (k₀ * d) = 0)
    (hsol : ∀ t : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) :
    symAmp (α₁ 0) (α₂ 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
    antisymAmp (α₁ 0) (α₂ 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
    ‖symAmp (α₁ 0) (α₂ 0)‖ ^ 2 = 1 / 2 ∧
    ‖antisymAmp (α₁ 0) (α₂ 0)‖ ^ 2 = 1 / 2 ∧
    singleExcitationSmax (‖α₁ 0‖ ^ 2) (‖α₂ 0‖ ^ 2) = 2 ∧
    Matrix.schattenNorm 1
      (singleExcitationState (alphaOne (symAmp (α₁ 0) (α₂ 0)) (antisymAmp (α₁ 0) (α₂ 0)))
          (alphaTwo (symAmp (α₁ 0) (α₂ 0)) (antisymAmp (α₁ 0) (α₂ 0))) -
        singleExcitationState (alphaOne (symAmp (α₁ 0) (α₂ 0)) (-antisymAmp (α₁ 0) (α₂ 0)))
          (alphaTwo (symAmp (α₁ 0) (α₂ 0)) (-antisymAmp (α₁ 0) (α₂ 0)))) / 2 = 1 ∧
    ∀ t : ℝ, ‖symAmp (α₁ t) (α₂ t)‖ ^ 2 = 1 / 2 := by
  have hs0 : symAmp (α₁ 0) (α₂ 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [symAmp_def, h01, h02, add_zero, one_div]
  have ha0 : antisymAmp (α₁ 0) (α₂ 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [antisymAmp_def, h01, h02, sub_zero, one_div]
  have hnorm_inv_sqrt2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  have hs0_sq : ‖symAmp (α₁ 0) (α₂ 0)‖ ^ 2 = 1 / 2 := hs0 ▸ hnorm_inv_sqrt2
  have ha0_sq : ‖antisymAmp (α₁ 0) (α₂ 0)‖ ^ 2 = 1 / 2 := ha0 ▸ hnorm_inv_sqrt2
  have hsmax0 : singleExcitationSmax (‖α₁ 0‖ ^ 2) (‖α₂ 0‖ ^ 2) = 2 := by
    rw [h01, h02, norm_one, one_pow, norm_zero, zero_pow (by norm_num), singleExcitationSmax_def]
    norm_num
  have htd0 :
      Matrix.schattenNorm 1
        (singleExcitationState (alphaOne (symAmp (α₁ 0) (α₂ 0)) (antisymAmp (α₁ 0) (α₂ 0)))
            (alphaTwo (symAmp (α₁ 0) (α₂ 0)) (antisymAmp (α₁ 0) (α₂ 0))) -
          singleExcitationState (alphaOne (symAmp (α₁ 0) (α₂ 0)) (-antisymAmp (α₁ 0) (α₂ 0)))
            (alphaTwo (symAmp (α₁ 0) (α₂ 0)) (-antisymAmp (α₁ 0) (α₂ 0)))) / 2 = 1 := by
    rw [traceDist_singleExcitation_pair]
    exact (two_mul_norm_mul_eq_one_iff (by linarith)).mpr ⟨hs0_sq, ha0_sq⟩
  have hfreeze : ∀ t : ℝ, ‖symAmp (α₁ t) (α₂ t)‖ ^ 2 = 1 / 2 := by
    intro t
    rw [(symAmp_eq_of_cos_eq_zero hcos hsol t).2, hs0_sq]
  exact ⟨hs0, ha0, hs0_sq, ha0_sq, hsmax0, htd0, hfreeze⟩

/-- Geometry-controlled nonlocality freezing for the antisymmetric Bell state `|A⟩` at a nodal
separation `sin(k₀ d) = 0` (`Manuscript.tex`, line 164): initialized in `|A⟩` with empty bath
(`s(0) = 0`, `‖a(0)‖² = 1`, `β(0) = 0`), the antisymmetric amplitude evolves by a pure phase
`a(t) = a(0) exp(-i(ω₀ - J) t)`, the symmetric and bath amplitudes remain identically zero, the
qubit populations stay frozen at `1/2`, the maximal CHSH value stays frozen at `2 √2`, and the
Bell backflow witness vanishes on every interval `[t₀, t₁]`. -/
theorem bellNonlocality_freezing_antisym {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ}
    (hsin : Real.sin (k₀ * d) = 0)
    (hsol : ∀ t : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t)
    (hs0 : symAmp (α₁ 0) (α₂ 0) = 0)
    (ha0 : ‖antisymAmp (α₁ 0) (α₂ 0)‖ ^ 2 = 1)
    (hβ0 : ∀ k : Fin Nm, β 0 k = 0) :
    (∀ t : ℝ,
      antisymAmp (α₁ t) (α₂ t) =
        antisymAmp (α₁ 0) (α₂ 0) * Complex.exp (-I * ((ω₀ - J : ℝ) : ℂ) * (t : ℂ)) ∧
      symAmp (α₁ t) (α₂ t) = 0 ∧
      (∀ k : Fin Nm, β t k = 0) ∧
      ‖α₁ t‖ ^ 2 = 1 / 2 ∧
      ‖α₂ t‖ ^ 2 = 1 / 2 ∧
      singleExcitationSmax (‖α₁ t‖ ^ 2) (‖α₂ t‖ ^ 2) = 2 * Real.sqrt 2) ∧
    (∀ {t₀ t₁ : ℝ}, t₀ ≤ t₁ →
      bellBackflow (fun r ↦ singleExcitationSmax (‖α₁ r‖ ^ 2) (‖α₂ r‖ ^ 2)) t₀ t₁ = 0) := by
  let N : ℝ → ℝ := fun r ↦ ‖α₁ r‖ ^ 2 + ‖α₂ r‖ ^ 2 + ∑ k : Fin Nm, ‖β r k‖ ^ 2
  have hderiv : ∀ r : ℝ, HasDerivAt N 0 r := fun r ↦
    singleExcitation_normSq_deriv_zero (hsol r)
  have hN_const : ∀ t : ℝ, N t = N 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t 0
  have hN0 : N 0 = 1 := by
    dsimp only [N]
    rw [← normSq_symAmp_add_antisymAmp, hs0, norm_zero, zero_pow (by norm_num), ha0, zero_add]
    have hβ0_sum : ∑ k : Fin Nm, ‖β 0 k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hβ0 k, norm_zero, zero_pow (by norm_num)]
    rw [hβ0_sum, add_zero]
  have hall : ∀ t : ℝ,
      antisymAmp (α₁ t) (α₂ t) =
        antisymAmp (α₁ 0) (α₂ 0) * Complex.exp (-I * ((ω₀ - J : ℝ) : ℂ) * (t : ℂ)) ∧
      symAmp (α₁ t) (α₂ t) = 0 ∧
      (∀ k : Fin Nm, β t k = 0) ∧
      ‖α₁ t‖ ^ 2 = 1 / 2 ∧
      ‖α₂ t‖ ^ 2 = 1 / 2 ∧
      singleExcitationSmax (‖α₁ t‖ ^ 2) (‖α₂ t‖ ^ 2) = 2 * Real.sqrt 2 := by
    intro t
    obtain ⟨ha_ev, ha_norm⟩ := antisymAmp_eq_of_sin_eq_zero hsin hsol t
    have ha_sq : ‖antisymAmp (α₁ t) (α₂ t)‖ ^ 2 = 1 := ha_norm.trans ha0
    have hNt : ‖symAmp (α₁ t) (α₂ t)‖ ^ 2 + ‖antisymAmp (α₁ t) (α₂ t)‖ ^ 2 +
        ∑ k : Fin Nm, ‖β t k‖ ^ 2 = 1 := by
      have h1 := (hN_const t).trans hN0
      dsimp only [N] at h1
      rwa [← normSq_symAmp_add_antisymAmp] at h1
    have hsum_nn : 0 ≤ ∑ k : Fin Nm, ‖β t k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs_sq : ‖symAmp (α₁ t) (α₂ t)‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖symAmp (α₁ t) (α₂ t)‖]
    have hs_t : symAmp (α₁ t) (α₂ t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs_sq)
    have hβ_sum : ∑ k : Fin Nm, ‖β t k‖ ^ 2 = 0 := by linarith
    have hβ_t : ∀ k : Fin Nm, β t k = 0 := by
      intro k
      have hle : ‖β t k‖ ^ 2 ≤ ∑ j : Fin Nm, ‖β t j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖β t j‖) (Finset.mem_univ k)
      have hk_sq : ‖β t k‖ ^ 2 = 0 := le_antisymm (hle.trans hβ_sum.le) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk_sq)
    have hα₁_sq : ‖α₁ t‖ ^ 2 = 1 / 2 := by
      rw [← alphaOne_symAmp_antisymAmp (α₁ t) (α₂ t), hs_t, alphaOne_def, zero_add, norm_div,
        div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num), ha_sq]
    have hα₂_sq : ‖α₂ t‖ ^ 2 = 1 / 2 := by
      rw [← alphaTwo_symAmp_antisymAmp (α₁ t) (α₂ t), hs_t, alphaTwo_def, zero_sub, norm_div,
        norm_neg, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num), ha_sq]
    have hsmax : singleExcitationSmax (‖α₁ t‖ ^ 2) (‖α₂ t‖ ^ 2) = 2 * Real.sqrt 2 := by
      rw [hα₁_sq, hα₂_sq, singleExcitationSmax_def]
      norm_num
    exact ⟨ha_ev, hs_t, hβ_t, hα₁_sq, hα₂_sq, hsmax⟩
  refine ⟨hall, fun {t₀ t₁} ht ↦ bellBackflow_eq_zero_of_antitoneOn ht ?_⟩
  intro x _ y _ _
  exact ((hall y).2.2.2.2.2.trans (hall x).2.2.2.2.2.symm).le

/-- Geometry-controlled nonlocality freezing for the symmetric Bell state `|S⟩` at a nodal
separation `cos(k₀ d) = 0` (`Manuscript.tex`, line 164): initialized in `|S⟩` with empty bath
(`a(0) = 0`, `‖s(0)‖² = 1`, `β(0) = 0`), the symmetric amplitude evolves by a pure phase
`s(t) = s(0) exp(-i(ω₀ + J) t)`, the antisymmetric and bath amplitudes remain identically zero,
the qubit populations stay frozen at `1/2`, the maximal CHSH value stays frozen at `2 √2`, and
the Bell backflow witness vanishes on every interval `[t₀, t₁]`. -/
theorem bellNonlocality_freezing_sym {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ}
    (hcos : Real.cos (k₀ * d) = 0)
    (hsol : ∀ t : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t)
    (ha0 : antisymAmp (α₁ 0) (α₂ 0) = 0)
    (hs0 : ‖symAmp (α₁ 0) (α₂ 0)‖ ^ 2 = 1)
    (hβ0 : ∀ k : Fin Nm, β 0 k = 0) :
    (∀ t : ℝ,
      symAmp (α₁ t) (α₂ t) =
        symAmp (α₁ 0) (α₂ 0) * Complex.exp (-I * ((ω₀ + J : ℝ) : ℂ) * (t : ℂ)) ∧
      antisymAmp (α₁ t) (α₂ t) = 0 ∧
      (∀ k : Fin Nm, β t k = 0) ∧
      ‖α₁ t‖ ^ 2 = 1 / 2 ∧
      ‖α₂ t‖ ^ 2 = 1 / 2 ∧
      singleExcitationSmax (‖α₁ t‖ ^ 2) (‖α₂ t‖ ^ 2) = 2 * Real.sqrt 2) ∧
    (∀ {t₀ t₁ : ℝ}, t₀ ≤ t₁ →
      bellBackflow (fun r ↦ singleExcitationSmax (‖α₁ r‖ ^ 2) (‖α₂ r‖ ^ 2)) t₀ t₁ = 0) := by
  let N : ℝ → ℝ := fun r ↦ ‖α₁ r‖ ^ 2 + ‖α₂ r‖ ^ 2 + ∑ k : Fin Nm, ‖β r k‖ ^ 2
  have hderiv : ∀ r : ℝ, HasDerivAt N 0 r := fun r ↦
    singleExcitation_normSq_deriv_zero (hsol r)
  have hN_const : ∀ t : ℝ, N t = N 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t 0
  have hN0 : N 0 = 1 := by
    dsimp only [N]
    rw [← normSq_symAmp_add_antisymAmp, ha0, norm_zero, zero_pow (by norm_num), hs0, add_zero]
    have hβ0_sum : ∑ k : Fin Nm, ‖β 0 k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hβ0 k, norm_zero, zero_pow (by norm_num)]
    rw [hβ0_sum, add_zero]
  have hall : ∀ t : ℝ,
      symAmp (α₁ t) (α₂ t) =
        symAmp (α₁ 0) (α₂ 0) * Complex.exp (-I * ((ω₀ + J : ℝ) : ℂ) * (t : ℂ)) ∧
      antisymAmp (α₁ t) (α₂ t) = 0 ∧
      (∀ k : Fin Nm, β t k = 0) ∧
      ‖α₁ t‖ ^ 2 = 1 / 2 ∧
      ‖α₂ t‖ ^ 2 = 1 / 2 ∧
      singleExcitationSmax (‖α₁ t‖ ^ 2) (‖α₂ t‖ ^ 2) = 2 * Real.sqrt 2 := by
    intro t
    obtain ⟨hs_ev, hs_norm⟩ := symAmp_eq_of_cos_eq_zero hcos hsol t
    have hs_sq : ‖symAmp (α₁ t) (α₂ t)‖ ^ 2 = 1 := hs_norm.trans hs0
    have hNt : ‖symAmp (α₁ t) (α₂ t)‖ ^ 2 + ‖antisymAmp (α₁ t) (α₂ t)‖ ^ 2 +
        ∑ k : Fin Nm, ‖β t k‖ ^ 2 = 1 := by
      have h1 := (hN_const t).trans hN0
      dsimp only [N] at h1
      rwa [← normSq_symAmp_add_antisymAmp] at h1
    have hsum_nn : 0 ≤ ∑ k : Fin Nm, ‖β t k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ha_sq : ‖antisymAmp (α₁ t) (α₂ t)‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖antisymAmp (α₁ t) (α₂ t)‖]
    have ha_t : antisymAmp (α₁ t) (α₂ t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha_sq)
    have hβ_sum : ∑ k : Fin Nm, ‖β t k‖ ^ 2 = 0 := by linarith
    have hβ_t : ∀ k : Fin Nm, β t k = 0 := by
      intro k
      have hle : ‖β t k‖ ^ 2 ≤ ∑ j : Fin Nm, ‖β t j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖β t j‖) (Finset.mem_univ k)
      have hk_sq : ‖β t k‖ ^ 2 = 0 := le_antisymm (hle.trans hβ_sum.le) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk_sq)
    have hα₁_sq : ‖α₁ t‖ ^ 2 = 1 / 2 := by
      rw [← alphaOne_symAmp_antisymAmp (α₁ t) (α₂ t), ha_t, alphaOne_def, add_zero, norm_div,
        div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num), hs_sq]
    have hα₂_sq : ‖α₂ t‖ ^ 2 = 1 / 2 := by
      rw [← alphaTwo_symAmp_antisymAmp (α₁ t) (α₂ t), ha_t, alphaTwo_def, sub_zero, norm_div,
        div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num), hs_sq]
    have hsmax : singleExcitationSmax (‖α₁ t‖ ^ 2) (‖α₂ t‖ ^ 2) = 2 * Real.sqrt 2 := by
      rw [hα₁_sq, hα₂_sq, singleExcitationSmax_def]
      norm_num
    exact ⟨hs_ev, ha_t, hβ_t, hα₁_sq, hα₂_sq, hsmax⟩
  refine ⟨hall, fun {t₀ t₁} ht ↦ bellBackflow_eq_zero_of_antitoneOn ht ?_⟩
  intro x _ y _ _
  exact ((hall y).2.2.2.2.2.trans (hall x).2.2.2.2.2.symm).le

end

end Papers.arxiv_2508_07046
