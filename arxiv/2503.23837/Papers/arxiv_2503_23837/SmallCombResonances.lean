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

public import Papers.arxiv_2503_23837.SmallComb
public import Papers.arxiv_2503_23837.ChebyshevResonances
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Transmission Probabilities, Resonance Sets, and Asymptotics for $n = 3$ and $n = 4$

Formalization of the explicit formulas, exact resonance sets $\mathcal{R}_3^\theta$ and
$\mathcal{R}_4^\theta$, and $O(\theta^5)$ small-$\theta$ Taylor expansions for $n = 3$ and
$n = 4$ in Subsection 4.1 (`main.tex:516-556`) of `arXiv:2503.23837` under standard Lean axioms:
- Hyperbolic-parameter amplitudes $1 / t_3(\theta, k)$ and $r_3(\theta, k) / t_3(\theta, k)$
  (`main.tex`, eq. `\label{t3}`, lines 518–521) and $r_4(\theta, k) / t_4(\theta, k)$
  (`main.tex:547`).
- Explicit rational and hyperbolic formulas for $T_3(\theta, k)$ (`main.tex:524-530`).
- Exact resonance sets $\mathcal{R}_3^\theta$ (`main.tex:535-538`) and $\mathcal{R}_4^\theta$
  (`main.tex:550-552`) for all $\theta > 0$, $\theta \ne 1$.
- Fifth-order Taylor expansion of $\arcsin x$ at $x = 0$ and the resulting $O(\theta^5)$
  asymptotic expansions of the moving resonance frequencies for $n = 3$ (`main.tex:541`) and
  $n = 4$ (`main.tex:555`).

## Source correspondence

- `main.tex`, Subsection 4.1 (`main.tex:516-556`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter Topology Asymptotics

/-! ### Explicit $n = 3$ and $n = 4$ amplitudes and $T_3(\theta, k)$ (`main.tex:518-530, 547`) -/

private lemma exp_two_I_mul_cos_sq_aux (k : ℝ) :
    4 * ((Real.cos k : ℝ) : ℂ) ^ 2 * Complex.exp (2 * Complex.I * k) =
      (Complex.exp (2 * Complex.I * k) + 1) ^ 2 := by
  have hcos : ((Real.cos k : ℝ) : ℂ) =
      (Complex.exp (Complex.I * k) + Complex.exp (-Complex.I * k)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1
    ring
  set a := Complex.exp (Complex.I * (k : ℂ))
  set b := Complex.exp (-Complex.I * (k : ℂ))
  have ha : a * a = Complex.exp (2 * Complex.I * (k : ℂ)) := by
    dsimp only [a]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hab : a * b = 1 := by
    dsimp only [a, b]
    rw [← Complex.exp_add]
    simp
  rw [hcos, ← ha]
  calc
    4 * ((a + b) / 2) ^ 2 * (a * a)
        = (a * a) ^ 2 + 2 * (a * a) * (a * b) + (a * b) ^ 2 := by ring
    _ = (a * a) ^ 2 + 2 * (a * a) * 1 + 1 ^ 2 := by rw [hab]
    _ = (a * a + 1) ^ 2 := by ring

/-- Hyperbolic-parameter scattering amplitudes for $n = 3$ with $\kappa = \log \theta$
(`main.tex`, eq. `\label{t3}`, lines 518–521):
$$1 / t_3(\theta, k) = \sinh^2\kappa \cosh\kappa (e^{2ik} + 1)^2 + \cosh\kappa,$$
$$r_3(\theta, k) / t_3(\theta, k) = -\cosh^2\kappa \sinh\kappa (e^{2ik} + 1)^2 +
e^{2ik} \sinh\kappa.$$ -/
theorem amplitudes_three_cosh {θ : ℝ} (hθ : 0 < θ) (k : ℝ) :
    invTransmissionAmp θ k 3 =
        ((Real.sinh (Real.log θ) : ℝ) : ℂ) ^ 2 * ((Real.cosh (Real.log θ) : ℝ) : ℂ) *
          (Complex.exp (2 * Complex.I * k) + 1) ^ 2 +
        ((Real.cosh (Real.log θ) : ℝ) : ℂ) ∧
      reflOverTransAmp θ k 3 =
        -((Real.cosh (Real.log θ) : ℝ) : ℂ) ^ 2 * ((Real.sinh (Real.log θ) : ℝ) : ℂ) *
          (Complex.exp (2 * Complex.I * k) + 1) ^ 2 +
        Complex.exp (2 * Complex.I * k) * ((Real.sinh (Real.log θ) : ℝ) : ℂ) := by
  have hne : θ ≠ 0 := ne_of_gt hθ
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have hcosh : (((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ) = ((Real.cosh (Real.log θ) : ℝ) : ℂ) := by
    exact_mod_cast (cosh_log_eq hθ).symm
  have hsinh : (((θ ^ 2 - 1) / (2 * θ) : ℝ) : ℂ) = ((Real.sinh (Real.log θ) : ℝ) : ℂ) := by
    exact_mod_cast (sinh_log_eq hθ).symm
  refine ⟨?_, ?_⟩
  · rw [invTransmissionAmp_def, combTransferMatrix_succ, combTransferMatrix_succ,
      combTransferMatrix_one]
    simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, Matrix.mul_apply, Fin.sum_univ_two,
      singleTransferMatrix_apply_00, singleTransferMatrix_apply_01,
      singleTransferMatrix_apply_10, singleTransferMatrix_apply_11,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [← hcosh, ← hsinh]
    push_cast
    have hexp2 : Complex.exp (2 * Complex.I * (2 * (k : ℂ))) =
        Complex.exp (2 * Complex.I * k) * Complex.exp (2 * Complex.I * k) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hexp_pm : Complex.exp (2 * Complex.I * k) * Complex.exp (-2 * Complex.I * k) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [hexp2]
    set E := Complex.exp (2 * Complex.I * (k : ℂ))
    set Em := Complex.exp (-2 * Complex.I * (k : ℂ))
    calc
      1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (E * E) *
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) +
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * Em *
                (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1))) +
          1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * E *
                (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) +
              1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
                (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)))
        = (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
            (E * (E * Em) + E + E ^ 2) +
          (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 3 := by ring
      _ = (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
            (2 * E + E ^ 2) +
          (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 3 := by rw [hexp_pm]; ring
      _ = (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
            (E + 1) ^ 2 + ((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ)) := by
          field_simp [hθC]
          ring
  · rw [reflOverTransAmp_three hne k, ← hcosh, ← hsinh]
    have hcos_eq := exp_two_I_mul_cos_sq_aux k
    push_cast at hcos_eq ⊢
    set E := Complex.exp (2 * Complex.I * (k : ℂ))
    set C := Complex.cos (k : ℂ)
    have hcos_subst : C ^ 2 * E = (E + 1) ^ 2 / 4 := by
      linear_combination (1 / 4 : ℂ) * hcos_eq
    calc
      (1 - (θ : ℂ) ^ 2) / (2 * (θ : ℂ)) * E *
          ((((θ : ℂ) ^ 2 + 1) / (θ : ℂ)) ^ 2 * C ^ 2 - 1)
        = (1 - (θ : ℂ) ^ 2) / (2 * (θ : ℂ)) *
            ((((θ : ℂ) ^ 2 + 1) / (θ : ℂ)) ^ 2 * (C ^ 2 * E) - E) := by ring
      _ = (1 - (θ : ℂ) ^ 2) / (2 * (θ : ℂ)) *
            ((((θ : ℂ) ^ 2 + 1) / (θ : ℂ)) ^ 2 * ((E + 1) ^ 2 / 4) - E) := by rw [hcos_subst]
      _ = -(((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) *
            (E + 1) ^ 2 + E * (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) := by
          field_simp [hθC]
          ring

/-- Hyperbolic-parameter factorization of $r_4(\theta, k) / t_4(\theta, k)$ with
$\kappa = \log \theta$ (`main.tex:547`):
$$r_4(\theta, k) / t_4(\theta, k) = 2 e^{2ik} \sinh\kappa \cosh\kappa (e^{2ik} + 1)
(1 - 2\cosh^2\kappa \cos^2 k).$$ -/
theorem reflOverTransAmp_four_cosh {θ : ℝ} (hθ : 0 < θ) (k : ℝ) :
    reflOverTransAmp θ k 4 =
      2 * Complex.exp (2 * Complex.I * k) *
        ((Real.sinh (Real.log θ) : ℝ) : ℂ) * ((Real.cosh (Real.log θ) : ℝ) : ℂ) *
        (Complex.exp (2 * Complex.I * k) + 1) *
        (1 - 2 * ((Real.cosh (Real.log θ) : ℝ) : ℂ) ^ 2 * ((Real.cos k : ℝ) : ℂ) ^ 2) := by
  have hcosh : (((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ) = ((Real.cosh (Real.log θ) : ℝ) : ℂ) := by
    exact_mod_cast (cosh_log_eq hθ).symm
  have hsinh : (((θ ^ 2 - 1) / (2 * θ) : ℝ) : ℂ) = ((Real.sinh (Real.log θ) : ℝ) : ℂ) := by
    exact_mod_cast (sinh_log_eq hθ).symm
  rw [reflOverTransAmp_four (ne_of_gt hθ) k, hcosh, hsinh]

/-- Explicit rational formula for $T_3(\theta, k)$ (`main.tex:528-530`):
$$T_3(\theta, k) = \frac{4\theta^6}{(1 + \theta^2)^2 \bigl((1 - \theta^4)^2 \cos^4 k -
2\theta^2 (1 - \theta^2)^2 \cos^2 k + \theta^4\bigr)}.$$ -/
theorem transmissionProb_three {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) :
    transmissionProb θ k 3 =
      (4 * θ ^ 6) /
        ((1 + θ ^ 2) ^ 2 *
          ((1 - θ ^ 4) ^ 2 * Real.cos k ^ 4 - 2 * θ ^ 2 * (1 - θ ^ 2) ^ 2 * Real.cos k ^ 2 +
            θ ^ 4)) := by
  rw [transmissionProb_eq_inv_one_add_normSq hθ k 3, reflOverTransAmp_three hθ k]
  have hfactor :
      (((((θ ^ 2 + 1) / θ : ℝ) : ℂ)) ^ 2 * ((Real.cos k : ℝ) : ℂ) ^ 2 - 1) =
        ((((θ ^ 2 + 1) / θ) ^ 2 * Real.cos k ^ 2 - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hfactor]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  have hexp : Complex.normSq (Complex.exp (2 * Complex.I * (k : ℂ))) = 1 := by
    have : 2 * Complex.I * (k : ℂ) = ((2 * k : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hexp, mul_one]
  set r : ℝ :=
    (1 - θ ^ 2) / (2 * θ) * ((1 - θ ^ 2) / (2 * θ)) *
      (((θ ^ 2 + 1) / θ) ^ 2 * Real.cos k ^ 2 - 1) *
      (((θ ^ 2 + 1) / θ) ^ 2 * Real.cos k ^ 2 - 1)
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    have h1 : 0 ≤ ((1 - θ ^ 2) / (2 * θ)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (((θ ^ 2 + 1) / θ) ^ 2 * Real.cos k ^ 2 - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hden1 : 1 + r ≠ 0 := by linarith
  have hid :
      (1 + θ ^ 2) ^ 2 *
          ((1 - θ ^ 4) ^ 2 * Real.cos k ^ 4 - 2 * θ ^ 2 * (1 - θ ^ 2) ^ 2 * Real.cos k ^ 2 +
            θ ^ 4) =
        4 * θ ^ 6 * (1 + r) := by
    simp only [r]
    field_simp [hθ]
    ring
  have hnum_pos : 0 < 4 * θ ^ 6 := by positivity
  rw [hid]
  field_simp [ne_of_gt hnum_pos]
  dsimp [r]
  field_simp [hθ]

/-- Hyperbolic-parameter formula for $T_3(\theta, k)$ with $\kappa = \log \theta$
(`main.tex:524-526`):
$$T_3(\theta, k) = \frac{1}{\cosh^2\kappa \bigl(16\sinh^2\kappa \cosh^2\kappa \cos^4 k -
8\sinh^2\kappa \cos^2 k + 1\bigr)}.$$ -/
theorem transmissionProb_three_cosh {θ : ℝ} (hθ : 0 < θ) (k : ℝ) :
    transmissionProb θ k 3 =
      1 /
        (Real.cosh (Real.log θ) ^ 2 *
          (16 * Real.sinh (Real.log θ) ^ 2 * Real.cosh (Real.log θ) ^ 2 * Real.cos k ^ 4 -
            8 * Real.sinh (Real.log θ) ^ 2 * Real.cos k ^ 2 + 1)) := by
  have hne : θ ≠ 0 := ne_of_gt hθ
  rw [transmissionProb_three hne k, cosh_log_eq hθ, sinh_log_eq hθ]
  have hnum_pos : 0 < 4 * θ ^ 6 := by positivity
  have hid :
      ((θ ^ 2 + 1) / (2 * θ)) ^ 2 *
          (16 * ((θ ^ 2 - 1) / (2 * θ)) ^ 2 * ((θ ^ 2 + 1) / (2 * θ)) ^ 2 * Real.cos k ^ 4 -
            8 * ((θ ^ 2 - 1) / (2 * θ)) ^ 2 * Real.cos k ^ 2 + 1) *
        (4 * θ ^ 6) =
      (1 + θ ^ 2) ^ 2 *
          ((1 - θ ^ 4) ^ 2 * Real.cos k ^ 4 - 2 * θ ^ 2 * (1 - θ ^ 2) ^ 2 * Real.cos k ^ 2 +
            θ ^ 4) := by
    field_simp [hne]
    ring
  rw [← hid]
  field_simp [ne_of_gt hnum_pos]

/-! ### Exact resonance sets $\mathcal{R}_3^\theta$ and $\mathcal{R}_4^\theta$
(`main.tex:535-538, 550-552`) -/

private lemma transmissionProb_inv {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    transmissionProb θ⁻¹ k n = transmissionProb θ k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [transmissionProb_def, transmissionAmp_def, invTransmissionAmp_def]
  · rw [thm3_chebyshev_transmissionProb (inv_ne_zero hθ) k hn,
      thm3_chebyshev_transmissionProb hθ k hn]
    have h1 : (1 - (θ⁻¹) ^ 2) ^ 2 / (4 * (θ⁻¹) ^ 2) = (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2) := by
      field_simp [hθ]
      ring
    have h2 : (1 + (θ⁻¹) ^ 2) / (2 * θ⁻¹) = (1 + θ ^ 2) / (2 * θ) := by
      field_simp [hθ]
      ring
    rw [h1, h2]

private lemma resonanceSet_inv {θ : ℝ} (hθ : θ ≠ 0) (n : ℕ) :
    resonanceSet θ⁻¹ n = resonanceSet θ n := by
  have hfn : (fun x => transmissionProb θ⁻¹ x n) = (fun x => transmissionProb θ x n) :=
    funext fun x => transmissionProb_inv hθ x n
  ext k
  simp only [mem_resonanceSet_iff]
  rw [hfn]

private lemma resonanceFreq_inv {θ : ℝ} (hθ : θ ≠ 0) (n j : ℕ) :
    resonanceFreq θ⁻¹ n j = resonanceFreq θ n j := by
  simp only [resonanceFreq_def]
  congr 2
  field_simp [hθ]
  ring

private lemma resonanceSet_eq_image_of_ne_one
    {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≠ 1) :
    resonanceSet θ n = (fun j : ℕ => resonanceFreq θ n j) '' Set.Icc 1 (n - 1) := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · exact resonanceSet_eq_image hn hθ0 hlt
  · exact False.elim (hθ1 rfl)
  · have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
    have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    rw [← resonanceSet_inv (ne_of_gt hθ0) n, resonanceSet_eq_image hn hinv0 hinv1]
    ext k
    simp only [Set.mem_image, resonanceFreq_inv (ne_of_gt hθ0)]

/-- Exact resonance set for $n = 3$ and $\theta > 0$, $\theta \ne 1$ (`main.tex:535-538`):
$$\mathcal{R}_3^\theta = \left\{\arccos \frac{\theta}{1 + \theta^2},\;
\pi - \arccos \frac{\theta}{1 + \theta^2}\right\}.$$ -/
theorem resonanceSet_three {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≠ 1) :
    resonanceSet θ 3 =
      {Real.arccos (θ / (1 + θ ^ 2)), Real.pi - Real.arccos (θ / (1 + θ ^ 2))} := by
  rw [resonanceSet_eq_image_of_ne_one (by norm_num : 2 ≤ 3) hθ0 hθ1]
  have hIcc : Set.Icc (1 : ℕ) (3 - 1) = {1, 2} := by
    ext j; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  rw [hIcc, Set.image_pair]
  have hk1 : resonanceFreq θ 3 1 = Real.arccos (θ / (1 + θ ^ 2)) := by
    rw [resonanceFreq_def, show Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 by
      push_cast; ring, Real.cos_pi_div_three]
    congr 1; ring
  have hk2 : resonanceFreq θ 3 2 = Real.pi - Real.arccos (θ / (1 + θ ^ 2)) := by
    rw [resonanceFreq_def, show Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hneg : (2 * θ / (θ ^ 2 + 1)) * -(1 / 2) = -(θ / (1 + θ ^ 2)) := by ring
    rw [hneg, Real.arccos_neg]
  rw [hk1, hk2]

/-- Exact resonance set for $n = 4$ and $\theta > 0$, $\theta \ne 1$ (`main.tex:550-552`):
$$\mathcal{R}_4^\theta = \left\{\arccos \frac{\sqrt{2}\theta}{1 + \theta^2},\;
\frac{\pi}{2},\; \pi - \arccos \frac{\sqrt{2}\theta}{1 + \theta^2}\right\}.$$ -/
theorem resonanceSet_four {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≠ 1) :
    resonanceSet θ 4 =
      {Real.arccos (Real.sqrt 2 * θ / (1 + θ ^ 2)), Real.pi / 2,
        Real.pi - Real.arccos (Real.sqrt 2 * θ / (1 + θ ^ 2))} := by
  rw [resonanceSet_eq_image_of_ne_one (by norm_num : 2 ≤ 4) hθ0 hθ1]
  have hIcc : Set.Icc (1 : ℕ) (4 - 1) = {1, 2, 3} := by
    ext j; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  rw [hIcc, Set.image_insert_eq, Set.image_pair]
  have hk1 : resonanceFreq θ 4 1 = Real.arccos (Real.sqrt 2 * θ / (1 + θ ^ 2)) := by
    rw [resonanceFreq_def, show Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 4 by
      push_cast; ring, Real.cos_pi_div_four]
    congr 1; ring
  have hk2 : resonanceFreq θ 4 2 = Real.pi / 2 := by
    rw [resonanceFreq_def, show Real.pi * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by
      push_cast; ring, Real.cos_pi_div_two, mul_zero, Real.arccos_zero]
  have hk3 : resonanceFreq θ 4 3 = Real.pi - Real.arccos (Real.sqrt 2 * θ / (1 + θ ^ 2)) := by
    rw [resonanceFreq_def, show Real.pi * ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi - Real.pi / 4 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hneg :
        (2 * θ / (θ ^ 2 + 1)) * -(Real.sqrt 2 / 2) = -(Real.sqrt 2 * θ / (1 + θ ^ 2)) := by
      ring
    rw [hneg, Real.arccos_neg]
  rw [hk1, hk2, hk3]

/-! ### Fifth-order Taylor expansions for $n = 3$ and $n = 4$ (`main.tex:541, 555`) -/

private lemma arcsin_nonneg_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.arcsin x ≤ 2 * x := by
  have h2x_nonneg : 0 ≤ 2 * x := by linarith
  have h2x_le_one : 2 * x ≤ 1 := by linarith
  rw [Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩]
  have hsin := Real.sin_bound (x := 2 * x) (by rw [abs_of_nonneg h2x_nonneg]; exact h2x_le_one)
  rw [abs_of_nonneg h2x_nonneg, abs_le] at hsin
  have hpow3 : (2 * x) ^ 3 / 6 ≤ x / 3 := by nlinarith [sq_nonneg x]
  have hpow5 : (2 * x) ^ 5 / 100 ≤ x / 50 := by
    have hx4 : x ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
    nlinarith
  linarith [hsin.1]

private lemma abs_arcsin_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.arcsin x| ≤ 2 * |x| := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    rw [abs_of_nonneg (Real.arcsin_nonneg.mpr hx0)]
    exact arcsin_nonneg_le_two_mul hx0 hx
  · have hnx0 : 0 ≤ -x := neg_nonneg.mpr hx0
    rw [abs_of_nonpos hx0] at hx ⊢
    have hneg : Real.arcsin x = -Real.arcsin (-x) := by rw [Real.arcsin_neg, neg_neg]
    rw [hneg, abs_neg, abs_of_nonneg (Real.arcsin_nonneg.mpr hnx0)]
    exact arcsin_nonneg_le_two_mul hnx0 hx

/-- Fifth-order Taylor approximation $\arcsin x = x + \frac{1}{6} x^3 + O(x^5)$ as $x \to 0$. -/
theorem arcsin_taylor_order_five :
    (fun x : ℝ => Real.arcsin x - (x + x ^ 3 / 6)) =O[nhds 0] fun x => x ^ 5 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero] at hx
  have hx_half : |x| ≤ 1 / 2 := le_of_lt hx
  set u : ℝ := Real.arcsin x
  have hu_le : |u| ≤ 2 * |x| := abs_arcsin_le_two_mul_abs hx_half
  have hu_one : |u| ≤ 1 := by linarith
  have hsin_u : Real.sin u = x :=
    Real.sin_arcsin (by linarith [(abs_le.mp hx_half).1]) (by linarith [(abs_le.mp hx_half).2])
  have hbound := Real.sin_bound hu_one
  rw [hsin_u] at hbound
  have hrem1 : |u - u ^ 3 / 6 - x| ≤ |u| ^ 5 / 100 := by simpa [abs_sub_comm] using hbound
  have hu3_le : |u| ^ 3 ≤ 8 * |x| ^ 3 := by
    calc
      |u| ^ 3 ≤ (2 * |x|) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_le 3
      _ = 8 * |x| ^ 3 := by ring
  have hu5_le : |u| ^ 5 ≤ 32 * |x| ^ 5 := by
    calc
      |u| ^ 5 ≤ (2 * |x|) ^ 5 := pow_le_pow_left₀ (abs_nonneg u) hu_le 5
      _ = 32 * |x| ^ 5 := by ring
  have hux : |u - x| ≤ 2 * |u| ^ 3 := by
    have hsplit : u - x = (u - u ^ 3 / 6 - x) + u ^ 3 / 6 := by ring
    have hu5_le_u3 : |u| ^ 5 ≤ |u| ^ 3 := by
      have : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
      nlinarith [pow_nonneg (abs_nonneg u) 3]
    calc
      |u - x| = |(u - u ^ 3 / 6 - x) + u ^ 3 / 6| := by rw [hsplit]
      _ ≤ |u - u ^ 3 / 6 - x| + |u ^ 3 / 6| := abs_add_le _ _
      _ = |u - u ^ 3 / 6 - x| + |u| ^ 3 / 6 := by
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      _ ≤ 2 * |u| ^ 3 := by linarith [pow_nonneg (abs_nonneg u) 3]
  have hquad : |u ^ 2 + u * x + x ^ 2| ≤ 7 * |x| ^ 2 := by
    calc
      |u ^ 2 + u * x + x ^ 2| ≤ |u ^ 2| + |u * x| + |x ^ 2| := by
        linarith [abs_add_le (u ^ 2 + u * x) (x ^ 2), abs_add_le (u ^ 2) (u * x)]
      _ = |u| ^ 2 + |u| * |x| + |x| ^ 2 := by simp only [abs_pow, abs_mul]
      _ ≤ (2 * |x|) ^ 2 + (2 * |x|) * |x| + |x| ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg x]
      _ = 7 * |x| ^ 2 := by ring
  have hcube_diff : |u ^ 3 - x ^ 3| ≤ 112 * |x| ^ 5 := by
    rw [show u ^ 3 - x ^ 3 = (u - x) * (u ^ 2 + u * x + x ^ 2) by ring, abs_mul]
    calc
      |u - x| * |u ^ 2 + u * x + x ^ 2|
          ≤ (2 * |u| ^ 3) * (7 * |x| ^ 2) := mul_le_mul hux hquad (abs_nonneg _) (by positivity)
      _ ≤ (2 * (8 * |x| ^ 3)) * (7 * |x| ^ 2) := by nlinarith [pow_nonneg (abs_nonneg x) 2]
      _ = 112 * |x| ^ 5 := by ring
  have hmain_split : u - (x + x ^ 3 / 6) = (u - u ^ 3 / 6 - x) + (u ^ 3 - x ^ 3) / 6 := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, hmain_split]
  calc
    |(u - u ^ 3 / 6 - x) + (u ^ 3 - x ^ 3) / 6|
        ≤ |u - u ^ 3 / 6 - x| + |(u ^ 3 - x ^ 3) / 6| := abs_add_le _ _
    _ = |u - u ^ 3 / 6 - x| + |u ^ 3 - x ^ 3| / 6 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    _ ≤ (32 * |x| ^ 5) / 100 + (112 * |x| ^ 5) / 6 := by linarith
    _ ≤ 20 * |x| ^ 5 := by linarith [pow_nonneg (abs_nonneg x) 5]

private lemma arccos_scaled_div_one_add_sq_isBigO (c : ℝ) :
    (fun θ : ℝ =>
        Real.arccos (c * θ / (1 + θ ^ 2)) - (Real.pi / 2 - c * θ + (c - c ^ 3 / 6) * θ ^ 3))
      =O[nhds 0] fun θ => θ ^ 5 := by
  let g : ℝ → ℝ := fun θ => c * θ / (1 + θ ^ 2)
  have hg_cont : Continuous g :=
    (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
  have hg_tendsto : Tendsto g (nhds 0) (nhds 0) := by
    simpa [g] using hg_cont.tendsto 0
  have hcomp1 : (fun θ : ℝ => Real.arcsin (g θ) - (g θ + (g θ) ^ 3 / 6)) =O[nhds 0]
      fun θ => (g θ) ^ 5 :=
    arcsin_taylor_order_five.comp_tendsto hg_tendsto
  have hg5 : (fun θ : ℝ => (g θ) ^ 5) =O[nhds 0] fun θ => θ ^ 5 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|c| ^ 5, Filter.Eventually.of_forall fun θ => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hden : 1 ≤ (1 + θ ^ 2) ^ 5 := one_le_pow₀ (by linarith [sq_nonneg θ])
    calc
      |(g θ) ^ 5| = |c| ^ 5 * |θ ^ 5| / (1 + θ ^ 2) ^ 5 := by
        dsimp [g]
        rw [abs_pow, abs_div, abs_mul, abs_pow, abs_of_pos (show 0 < 1 + θ ^ 2 by positivity),
          div_pow, mul_pow]
      _ ≤ |c| ^ 5 * |θ ^ 5| / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = |c| ^ 5 * |θ ^ 5| := div_one _
  have hcomp := hcomp1.trans hg5
  have hpoly1 : (fun θ : ℝ => g θ - (c * θ - c * θ ^ 3)) =O[nhds 0] fun θ => θ ^ 5 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|c|, Filter.Eventually.of_forall fun θ => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hid : g θ - (c * θ - c * θ ^ 3) = c * θ ^ 5 / (1 + θ ^ 2) := by
      dsimp [g]
      have hne : 1 + θ ^ 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hid, abs_div, abs_mul, abs_of_pos (show 0 < 1 + θ ^ 2 by positivity)]
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one
      (by linarith [sq_nonneg θ])).trans_eq (div_one _)
  have hpoly2 : (fun θ : ℝ => ((g θ) ^ 3 - c ^ 3 * θ ^ 3) / 6) =O[nhds 0] fun θ => θ ^ 5 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨7 * |c| ^ 3 / 6,
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun θ hθ => ?_⟩
    rw [Real.dist_eq, sub_zero] at hθ
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hid :
        ((g θ) ^ 3 - c ^ 3 * θ ^ 3) / 6 =
          -(c ^ 3 * (3 + 3 * θ ^ 2 + θ ^ 4) * θ ^ 5) / (6 * (1 + θ ^ 2) ^ 3) := by
      dsimp [g]
      have hne : 1 + θ ^ 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hq_bound : |3 + 3 * θ ^ 2 + θ ^ 4| ≤ 7 := by
      have hθ_le : |θ| ≤ 1 := le_of_lt hθ
      have hθ2 : θ ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ, sq_abs θ]
      have hθ4 : θ ^ 4 ≤ 1 := by nlinarith [sq_nonneg (θ ^ 2)]
      rw [abs_of_pos (by positivity)]; linarith
    rw [hid, abs_div, abs_neg, abs_mul, abs_mul, abs_pow,
      abs_of_pos (show 0 < 6 * (1 + θ ^ 2) ^ 3 by positivity)]
    have hnum_le : |c| ^ 3 * |3 + 3 * θ ^ 2 + θ ^ 4| * |θ ^ 5| ≤ 7 * |c| ^ 3 * |θ ^ 5| :=
      mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (abs_nonneg c) 3]) (abs_nonneg _)
    calc
      |c| ^ 3 * |3 + 3 * θ ^ 2 + θ ^ 4| * |θ ^ 5| / (6 * (1 + θ ^ 2) ^ 3)
          ≤ (7 * |c| ^ 3 * |θ ^ 5|) / (6 * (1 + θ ^ 2) ^ 3) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (7 * |c| ^ 3 * |θ ^ 5|) / 6 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num)
              (by linarith [one_le_pow₀ (show 1 ≤ 1 + θ ^ 2 by linarith [sq_nonneg θ]) (n := 3)])
      _ = 7 * |c| ^ 3 / 6 * |θ ^ 5| := by ring
  refine ((hcomp.add hpoly1).add hpoly2).neg_left.congr'
    (Filter.Eventually.of_forall fun θ => ?_) (Filter.Eventually.of_forall fun _ => rfl)
  dsimp only [g]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- Fifth-order asymptotic expansion of $k_1(\theta) = \arccos \frac{\theta}{1 + \theta^2}$ for
$n = 3$ as $\theta \to 0$ (`main.tex:541`):
$$k_1(\theta) = \frac{\pi}{2} - \theta + \frac{5}{6} \theta^3 + O(\theta^5).$$ -/
theorem resonanceFreq_three_one_isBigO :
    (fun θ : ℝ => Real.arccos (θ / (1 + θ ^ 2)) - (Real.pi / 2 - θ + (5 / 6) * θ ^ 3))
      =O[nhds 0] fun θ => θ ^ 5 := by
  refine (arccos_scaled_div_one_add_sq_isBigO 1).congr'
    (Filter.Eventually.of_forall fun θ => ?_) (Filter.Eventually.of_forall fun _ => rfl)
  ring

/-- Fifth-order asymptotic expansion of $k_2(\theta) = \pi - \arccos \frac{\theta}{1 + \theta^2}$
for $n = 3$ as $\theta \to 0$ (`main.tex:541`):
$$k_2(\theta) = \frac{\pi}{2} + \theta - \frac{5}{6} \theta^3 + O(\theta^5).$$ -/
theorem resonanceFreq_three_two_isBigO :
    (fun θ : ℝ =>
        (Real.pi - Real.arccos (θ / (1 + θ ^ 2))) - (Real.pi / 2 + θ - (5 / 6) * θ ^ 3))
      =O[nhds 0] fun θ => θ ^ 5 := by
  refine resonanceFreq_three_one_isBigO.neg_left.congr'
    (Filter.Eventually.of_forall fun θ => ?_) (Filter.Eventually.of_forall fun _ => rfl)
  ring

/-- Fifth-order asymptotic expansion of
$k_1(\theta) = \arccos \frac{\sqrt{2}\theta}{1 + \theta^2}$ for $n = 4$ as $\theta \to 0$
(`main.tex:555`):
$$k_1(\theta) = \frac{\pi}{2} - \sqrt{2}\theta + \frac{2\sqrt{2}}{3} \theta^3 + O(\theta^5).$$ -/
theorem resonanceFreq_four_one_isBigO :
    (fun θ : ℝ =>
        Real.arccos (Real.sqrt 2 * θ / (1 + θ ^ 2)) -
          (Real.pi / 2 - Real.sqrt 2 * θ + (2 * Real.sqrt 2 / 3) * θ ^ 3))
      =O[nhds 0] fun θ => θ ^ 5 := by
  have hsq2 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    calc
      (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hcoeff : Real.sqrt 2 - (Real.sqrt 2) ^ 3 / 6 = 2 * Real.sqrt 2 / 3 := by
    rw [hsq2]
    ring
  simpa [hcoeff] using arccos_scaled_div_one_add_sq_isBigO (Real.sqrt 2)

/-- Fifth-order asymptotic expansion of
$k_3(\theta) = \pi - \arccos \frac{\sqrt{2}\theta}{1 + \theta^2}$ for $n = 4$ as $\theta \to 0$
(`main.tex:555`):
$$k_3(\theta) = \frac{\pi}{2} + \sqrt{2}\theta - \frac{2\sqrt{2}}{3} \theta^3 + O(\theta^5).$$ -/
theorem resonanceFreq_four_three_isBigO :
    (fun θ : ℝ =>
        (Real.pi - Real.arccos (Real.sqrt 2 * θ / (1 + θ ^ 2))) -
          (Real.pi / 2 + Real.sqrt 2 * θ - (2 * Real.sqrt 2 / 3) * θ ^ 3))
      =O[nhds 0] fun θ => θ ^ 5 := by
  refine resonanceFreq_four_one_isBigO.neg_left.congr'
    (Filter.Eventually.of_forall fun θ => ?_) (Filter.Eventually.of_forall fun _ => rfl)
  ring

end Papers.arxiv_2503_23837
