module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "On the
   Analysis of Qualitative Nyquist Plots", arXiv:2503.23805 (v1),
   https://arxiv.org/abs/2503.23805, DOI: https://doi.org/10.1016/j.sysconle.2025.106164.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23805.HighFrequency

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Complex.Norm

/-!
# Counterexamples for Source Statement Discrepancies

Formalizes explicit, Hurwitz-stable rational transfer-function counterexamples (all satisfying
every standing assumption $a_0 \neq 0$, $b_0 \neq 0$, $a_m \neq 0$, $b_n \neq 0$ of Section 2)
demonstrating why the paper's statements require the repairs proved in `PowerSeriesRecursion`,
`LowFrequency`, and `HighFrequency` for Tebaldi and Zanasi (2025), *On the Analysis of
Qualitative Nyquist Plots* (`arXiv:2503.23805v1`):

1. **Property 3 at $k = 0$**: for every $A, B \in \mathbb{R}[X]$ with
   $a_0 \neq 0, b_0 \neq 0$, the right-hand side of Eq. (20) vanishes at $k = 0$ while
   $G_0 = a_0 / b_0 \neq 0$ (`prop3_zero_counterexample`).
2. **Theorem 2**:
   - At $k = 0$: $\Delta_{\tau_0} = 1 > 0$ identically, yet $G(s) = 1/(s+1)$ has strictly
     decreasing modulus (`thm2_zero_counterexample`).
   - Dropped $(\omega G_{\mathrm{od}}(\omega))^2$ term when $2k < h$: $G(s) = 1/(s^2 + s + 1)$
     has $\Delta_{\tau_2} = 0$, $\Delta_{\tau_4} = -1 < 0$, yet strictly increasing $|G(j\omega)|$
     near $0^+$ (`thm2_two_mul_lt_counterexample`).
   - Dropped $(\omega G_{\mathrm{od}}(\omega))^2$ term at $h = 2k$: $G(s) = 1/(3s^2 + 2s + 1)$
     has $\Delta_{\tau_2} = -1 < 0$ and $2\Delta_{\tau_2} + \Delta_{\tau_1}^2 = 2 > 0$, giving
     strictly increasing $|G(j\omega)|$ near $0^+$ (`thm2_eq_two_mul_counterexample`).
3. **Theorem 4**:
   - At $k = 0$: $\tilde{\Delta}_{\tau_0} = 1 > 0$ identically, yet $G(s) = (s+2)/(s+1)$ has
     strictly decreasing modulus (`thm4_zero_counterexample`).
   - Reversed monotonicity orientation for $h \ge 2$ ($m = n = 2$, $\tilde{\Delta}_{\tau_1} = 0$):
     $(s^2 + s + 1)/(s^2 + s + 2)$ has $\tilde{\Delta}_{\tau_2} = 1 > 0$ yet strictly decreasing
     $|G(j\omega)|$ on $[M, \infty)$, and its reciprocal $(s^2 + s + 2)/(s^2 + s + 1)$ has
     $\tilde{\Delta}_{\tau_2} = -1 < 0$ yet strictly increasing $|G(j\omega)|$ on $[M, \infty)$
     (`thm4_reversed_orientation_counterexamples`).
   - Dropped odd term at $h = 2k$: $(s^2 + 1)/(s^2 + 2s + 4)$ has
     $\tilde{\Delta}_{\tau_2} = -1 < 0$ and $2\tilde{\Delta}_{\tau_2} + \tilde{\Delta}_{\tau_1}^2 =
     2 > 0$, giving strictly decreasing $|G(j\omega)|$ on $[M, \infty)$
     (`thm4_eq_two_mul_counterexample`).
-/

@[expose] public section

open Complex Polynomial

namespace Papers.arxiv_2503_23805

private lemma not_strictMonoOn_Icc_of_anti {f : ℝ → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hanti : StrictAntiOn f (Set.Icc 0 δ₁)) :
    ∀ δ : ℝ, 0 < δ → ¬ StrictMonoOn f (Set.Icc 0 δ) := by
  intro δ hδ hmono
  set y : ℝ := min δ δ₁
  have hy : 0 < y := lt_min hδ hδ₁
  have h1 : f y < f 0 := hanti ⟨le_rfl, hδ₁.le⟩ ⟨hy.le, min_le_right _ _⟩ hy
  have h2 : f 0 < f y := hmono ⟨le_rfl, hδ.le⟩ ⟨hy.le, min_le_left _ _⟩ hy
  linarith

private lemma not_strictAntiOn_Icc_of_mono {f : ℝ → ℝ} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hmono : StrictMonoOn f (Set.Icc 0 δ₁)) :
    ∀ δ : ℝ, 0 < δ → ¬ StrictAntiOn f (Set.Icc 0 δ) := by
  intro δ hδ hanti
  set y : ℝ := min δ δ₁
  have hy : 0 < y := lt_min hδ hδ₁
  have h1 : f 0 < f y := hmono ⟨le_rfl, hδ₁.le⟩ ⟨hy.le, min_le_right _ _⟩ hy
  have h2 : f y < f 0 := hanti ⟨le_rfl, hδ.le⟩ ⟨hy.le, min_le_left _ _⟩ hy
  linarith

private lemma not_strictMonoOn_Ici_of_anti {f : ℝ → ℝ} {M₁ : ℝ}
    (hanti : StrictAntiOn f (Set.Ici M₁)) :
    ∀ M : ℝ, ¬ StrictMonoOn f (Set.Ici M) := by
  intro M hmono
  set x : ℝ := max M M₁
  have h1 : f (x + 1) < f x := hanti (le_max_right _ _)
    ((le_max_right M M₁).trans (lt_add_one x).le) (lt_add_one x)
  have h2 : f x < f (x + 1) := hmono (le_max_left _ _)
    ((le_max_left M M₁).trans (lt_add_one x).le) (lt_add_one x)
  linarith

private lemma not_strictAntiOn_Ici_of_mono {f : ℝ → ℝ} {M₁ : ℝ}
    (hmono : StrictMonoOn f (Set.Ici M₁)) :
    ∀ M : ℝ, ¬ StrictAntiOn f (Set.Ici M) := by
  intro M hanti
  set x : ℝ := max M M₁
  have h1 : f x < f (x + 1) := hmono (le_max_right _ _)
    ((le_max_right M M₁).trans (lt_add_one x).le) (lt_add_one x)
  have h2 : f (x + 1) < f x := hanti (le_max_left _ _)
    ((le_max_left M M₁).trans (lt_add_one x).le) (lt_add_one x)
  linarith

private lemma monic_quad_hurwitz {a₁ a₀ : ℝ} (ha₁ : 0 < a₁) (ha₀ : 0 < a₀) :
    ∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → z.re < 0 :=
  (ODE.forall_re_neg_of_quadratic_iff a₁ a₀).mpr ⟨ha₁, ha₀⟩

private lemma quad_coeff_id (c2 c1 c0 : ℝ) (k : ℕ) :
    (C c2 * X ^ 2 + C c1 * X + C c0).coeff k =
      match k with | 0 => c0 | 1 => c1 | 2 => c2 | _ + 3 => 0 := by
  rcases k with _ | _ | _ | k <;> simp

private lemma quad_natDegree_two {c2 c1 c0 : ℝ} (hc2 : c2 ≠ 0) :
    (C c2 * X ^ 2 + C c1 * X + C c0).natDegree = 2 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (by rw [quad_coeff_id]; exact hc2)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [quad_coeff_id]

private lemma quad_reverse_eq {c2 c1 c0 : ℝ} (hc2 : c2 ≠ 0) :
    (C c2 * X ^ 2 + C c1 * X + C c0).reverse = C c0 * X ^ 2 + C c1 * X + C c2 := by
  set P : ℝ[X] := C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg : P.natDegree = 2 := quad_natDegree_two hc2
  ext k
  by_cases hk : k ≤ 2
  · rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hk]
    rcases k with _ | _ | _ | k <;> simp [P]
    omega
  · have hlt : P.reverse.natDegree < k :=
      lt_of_le_of_lt P.reverse_natDegree_le (by rw [hdeg]; omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    rw [quad_coeff_id]

private lemma taylorCoeff_sum1 (A : ℝ[X]) {B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    taylorCoeff A B 1 * B.coeff 0 + taylorCoeff A B 0 * B.coeff 1 = A.coeff 1 := by
  simpa [Finset.sum_range_succ] using sum_taylorCoeff_mul_coeff (A := A) hB 1

private lemma taylorCoeff_sum2 (A : ℝ[X]) {B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    taylorCoeff A B 2 * B.coeff 0 + taylorCoeff A B 1 * B.coeff 1 +
      taylorCoeff A B 0 * B.coeff 2 = A.coeff 2 := by
  simpa [Finset.sum_range_succ, add_assoc] using sum_taylorCoeff_mul_coeff (A := A) hB 2

private lemma taylorCoeff_sum3 (A : ℝ[X]) {B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    taylorCoeff A B 3 * B.coeff 0 + taylorCoeff A B 2 * B.coeff 1 +
      taylorCoeff A B 1 * B.coeff 2 + taylorCoeff A B 0 * B.coeff 3 = A.coeff 3 := by
  simpa [Finset.sum_range_succ, add_assoc] using sum_taylorCoeff_mul_coeff (A := A) hB 3

private lemma taylorCoeff_sum4 (A : ℝ[X]) {B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    taylorCoeff A B 4 * B.coeff 0 + taylorCoeff A B 3 * B.coeff 1 +
      taylorCoeff A B 2 * B.coeff 2 + taylorCoeff A B 1 * B.coeff 3 +
      taylorCoeff A B 0 * B.coeff 4 = A.coeff 4 := by
  simpa [Finset.sum_range_succ, add_assoc] using sum_taylorCoeff_mul_coeff (A := A) hB 4

/-! ### 1. Property 3 at $k = 0$ -/

/-- Disproof of Property 3 at $k = 0$: for every transfer function
$G = A/B$ with $a_0 \neq 0$ and $b_0 \neq 0$, the right-hand side of Eq. (20) evaluates to $0$
whereas $G_0 = a_0 / b_0 \neq 0$ (witnessed explicitly on $A = 1, B = 1$). -/
theorem prop3_zero_counterexample :
    (∀ {A B : ℝ[X]}, A.coeff 0 ≠ 0 → B.coeff 0 ≠ 0 →
      taylorCoeff A B 0 ≠ (1 / B.coeff 0 ^ 2) * (detCoeff A B 0 0 -
        B.coeff 0 * ∑ j ∈ Finset.Icc 1 (0 - 1), taylorCoeff A B (0 - j) * B.coeff j)) ∧
    ((1 : ℝ[X]).coeff 0 ≠ 0 ∧ (1 : ℝ[X]).coeff 0 ≠ 0 ∧ taylorCoeff 1 1 0 = 1) := by
  refine ⟨fun {A B} hA hB heq ↦ ?_, by simp [staticGain_def]⟩
  have h1 : taylorCoeff A B 0 ≠ 0 := by
    rw [taylorCoeff_zero]
    exact staticGain_ne_zero hA hB
  simp only [Nat.zero_sub, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero,
    sub_zero, detCoeff_self] at heq
  exact h1 heq

/-! ### 2. Theorem 2 counterexamples -/

/-- Counterexample for Theorem 2 at $k = 0$: for the Hurwitz-stable
system $G(s) = 1 / (s + 1)$, $\Delta_{\tau_0} = 1 > 0$ yet $|G(j\omega)|$ is strictly decreasing
on $[0, \infty)$ (hence not increasing on any $[0, \delta]$). -/
theorem thm2_zero_counterexample :
    let A : ℝ[X] := 1
    let B : ℝ[X] := X + 1
    A.coeff 0 ≠ 0 ∧ B.coeff 0 ≠ 0 ∧
    (∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0) ∧
    deltaTau A B 0 = 1 ∧
    StrictAntiOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Ici 0) ∧
    ∀ δ : ℝ, 0 < δ → ¬ StrictMonoOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) := by
  intro A B
  have hA0 : A.coeff 0 ≠ 0 := by simp [A]
  have hB0 : B.coeff 0 ≠ 0 := by simp [B]
  have hhur : ∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := fun z hz ↦ by
    have hz1 : z + 1 = 0 := by simpa [B] using hz
    have : z = -1 := eq_neg_of_add_eq_zero_left hz1
    simp [this]
  have hd0 : deltaTau A B 0 = 1 := by
    rw [deltaTau_def, taylorCoeff_zero, staticGain_def]
    simp [A, B]
  have hnorm_eq : ∀ ω : ℝ, ‖freqResp A B ω‖ = (Real.sqrt (1 + ω ^ 2))⁻¹ := by
    intro ω
    rw [freqResp_def, evalComplex_def]
    have h1 : (A.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) = 1 := by simp [A]
    have h2 : (B.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) = (1 : ℂ) + (ω : ℂ) * I := by
      simp [B]
      ring
    rw [h1, h2, norm_div, norm_one, one_div, Complex.norm_def, Complex.normSq_apply]
    congr 2
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, mul_one, zero_add]
    ring
  have hanti : StrictAntiOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp only
    rw [hnorm_eq x, hnorm_eq y]
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hsq : 1 + x ^ 2 < 1 + y ^ 2 := by
      linarith [pow_lt_pow_left₀ hxy hx0 (by norm_num : 2 ≠ 0)]
    have hrt : Real.sqrt (1 + x ^ 2) < Real.sqrt (1 + y ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hsq
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hrt
  refine ⟨hA0, hB0, hhur, hd0, hanti, fun δ hδ hmono ↦ ?_⟩
  exact not_strictMonoOn_Icc_of_anti zero_lt_one (fun x hx y hy hxy ↦
    hanti hx.1 hy.1 hxy) δ hδ hmono

/-- Counterexample for Theorem 2 when $2k < h$: for the Hurwitz-stable
system $G(s) = 1 / (s^2 + s + 1)$, $\Delta_{\tau_2} = 0$ and the first non-zero even parameter with
$h \ge 2$ is $\Delta_{\tau_4} = -1 < 0$, yet $|G(j\omega)|$ is strictly increasing near $0^+$
because $\Delta_{\tau_1} = -1 \neq 0$ gives $2k = 2 < 4 = h$. -/
theorem thm2_two_mul_lt_counterexample :
    let A : ℝ[X] := 1
    let B : ℝ[X] := C 1 * X ^ 2 + C 1 * X + C 1
    A.coeff 0 ≠ 0 ∧ B.coeff 0 ≠ 0 ∧
    (∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0) ∧
    deltaTau A B 1 = -1 ∧ deltaTau A B 2 = 0 ∧ deltaTau A B 4 = -1 ∧
    (∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ)) ∧
    ∀ δ : ℝ, 0 < δ → ¬ StrictAntiOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) := by
  intro A B
  have hA_coeff : ∀ k : ℕ, A.coeff k = if k = 0 then 1 else 0 := fun k ↦ by
    simp [A, Polynomial.coeff_one]
  have hB_coeff : ∀ k : ℕ, B.coeff k =
      match k with | 0 => 1 | 1 => 1 | 2 => 1 | _ + 3 => 0 :=
    fun k ↦ quad_coeff_id 1 1 1 k
  have hA0 : A.coeff 0 ≠ 0 := by rw [hA_coeff]; norm_num
  have hB0 : B.coeff 0 ≠ 0 := by rw [hB_coeff]; norm_num
  have hhur : ∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := fun z hz ↦ by
    have hz' : z ^ 2 + (1 : ℂ) * z + (1 : ℂ) = 0 := by
      simpa [B] using hz
    exact monic_quad_hurwitz zero_lt_one zero_lt_one z hz'
  have hs0 : staticGain A B = 1 := by
    rw [staticGain_def, hA_coeff, hB_coeff]
    norm_num
  have hg0 : taylorCoeff A B 0 = 1 := by rw [taylorCoeff_zero, hs0]
  have hg1 : taylorCoeff A B 1 = -1 := by
    have h := taylorCoeff_sum1 A hB0
    rw [hg0, hB_coeff 0, hB_coeff 1, hA_coeff 1] at h
    norm_num at h; linarith
  have hg2 : taylorCoeff A B 2 = 0 := by
    have h := taylorCoeff_sum2 A hB0
    rw [hg0, hg1, hB_coeff 0, hB_coeff 1, hB_coeff 2, hA_coeff 2] at h
    norm_num at h; linarith
  have hg3 : taylorCoeff A B 3 = 1 := by
    have h := taylorCoeff_sum3 A hB0
    rw [hg0, hg1, hg2, hB_coeff 0, hB_coeff 1, hB_coeff 2, hB_coeff 3, hA_coeff 3] at h
    norm_num at h; linarith
  have hg4 : taylorCoeff A B 4 = -1 := by
    have h := taylorCoeff_sum4 A hB0
    rw [hg0, hg1, hg2, hg3, hB_coeff 0, hB_coeff 1, hB_coeff 2, hB_coeff 3, hB_coeff 4,
      hA_coeff 4] at h
    norm_num at h; linarith
  have hd1 : deltaTau A B 1 = -1 := by rw [deltaTau_def, hg1, hs0]; norm_num
  have hd2 : deltaTau A B 2 = 0 := by rw [deltaTau_def, hg2, hs0]; norm_num
  have hd4 : deltaTau A B 4 = -1 := by rw [deltaTau_def, hg4, hs0]; norm_num
  have hmono : ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) :=
    strictMonoOn_norm_freqResp_of_two_mul_lt hA0 hB0 (h := 4) (by decide) (by norm_num)
      (k := 1) (by decide) (by norm_num)
      (fun j hev h2 hlt ↦ by
        rcases hev with ⟨m, rfl⟩
        have hm : m = 1 := by omega
        subst hm
        exact hd2)
      (fun j ⟨m, hm⟩ hlt ↦ by omega)
      (by rw [hd1]; norm_num)
  refine ⟨hA0, hB0, hhur, hd1, hd2, hd4, hmono, ?_⟩
  obtain ⟨δ₁, hδ₁, hm⟩ := hmono
  exact not_strictAntiOn_Icc_of_mono hδ₁ hm

/-- Counterexample for Theorem 2 at the boundary $h = 2k$: for the
Hurwitz-stable system $G(s) = 1 / (3s^2 + 2s + 1)$, $\Delta_{\tau_2} = -1 < 0$ yet
$2\Delta_{\tau_2} + \Delta_{\tau_1}^2 = 2 > 0$, so $|G(j\omega)|$ is strictly increasing near
$0^+$. -/
theorem thm2_eq_two_mul_counterexample :
    let A : ℝ[X] := 1
    let B : ℝ[X] := C 3 * X ^ 2 + C 2 * X + C 1
    A.coeff 0 ≠ 0 ∧ B.coeff 0 ≠ 0 ∧
    (∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0) ∧
    deltaTau A B 1 = -2 ∧ deltaTau A B 2 = -1 ∧
    (∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ)) ∧
    ∀ δ : ℝ, 0 < δ → ¬ StrictAntiOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) := by
  intro A B
  have hA_coeff : ∀ k : ℕ, A.coeff k = if k = 0 then 1 else 0 := fun k ↦ by
    simp [A, Polynomial.coeff_one]
  have hB_coeff : ∀ k : ℕ, B.coeff k =
      match k with | 0 => 1 | 1 => 2 | 2 => 3 | _ + 3 => 0 :=
    fun k ↦ quad_coeff_id 3 2 1 k
  have hA0 : A.coeff 0 ≠ 0 := by rw [hA_coeff]; norm_num
  have hB0 : B.coeff 0 ≠ 0 := by rw [hB_coeff]; norm_num
  have hhur : ∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := fun z hz ↦ by
    have hfac : (B.map (algebraMap ℝ ℂ)).eval z =
        (3 : ℂ) * (z ^ 2 + ((2 / 3 : ℝ) : ℂ) * z + ((1 / 3 : ℝ) : ℂ)) := by
      simp only [B, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      push_cast
      ring
    rw [hfac, mul_eq_zero] at hz
    exact monic_quad_hurwitz (by norm_num) (by norm_num) z (hz.resolve_left (by norm_num))
  have hs0 : staticGain A B = 1 := by
    rw [staticGain_def, hA_coeff, hB_coeff]
    norm_num
  have hg0 : taylorCoeff A B 0 = 1 := by rw [taylorCoeff_zero, hs0]
  have hg1 : taylorCoeff A B 1 = -2 := by
    have h := taylorCoeff_sum1 A hB0
    rw [hg0, hB_coeff 0, hB_coeff 1, hA_coeff 1] at h
    norm_num at h; linarith
  have hg2 : taylorCoeff A B 2 = 1 := by
    have h := taylorCoeff_sum2 A hB0
    rw [hg0, hg1, hB_coeff 0, hB_coeff 1, hB_coeff 2, hA_coeff 2] at h
    norm_num at h; linarith
  have hd1 : deltaTau A B 1 = -2 := by rw [deltaTau_def, hg1, hs0]; norm_num
  have hd2 : deltaTau A B 2 = -1 := by rw [deltaTau_def, hg2, hs0]; norm_num
  have hmono : ∃ δ : ℝ, 0 < δ ∧ StrictMonoOn (fun ω ↦ ‖freqResp A B ω‖) (Set.Icc 0 δ) :=
    strictMonoOn_norm_freqResp_of_eq_two_mul hA0 hB0 (h := 2) (by decide) le_rfl
      (k := 1) (by decide) rfl
      (fun j _ h2 hlt ↦ by omega) (fun j ⟨m, hm⟩ hlt ↦ by omega)
      (by rw [hd1, hd2]; norm_num)
  refine ⟨hA0, hB0, hhur, hd1, hd2, hmono, ?_⟩
  obtain ⟨δ₁, hδ₁, hm⟩ := hmono
  exact not_strictAntiOn_Icc_of_mono hδ₁ hm

/-! ### 3. Theorem 4 counterexamples -/

/-- Counterexample for Theorem 4 at $k = 0$: for the Hurwitz-stable
system $G(s) = (s + 2) / (s + 1)$, $\tilde{\Delta}_{\tau_0} = 1 > 0$ yet $|G(j\omega)|$ is
strictly decreasing on $[0, \infty)$ (hence not increasing on any $[M, \infty)$). -/
theorem thm4_zero_counterexample :
    let A : ℝ[X] := X + 2
    let B : ℝ[X] := X + 1
    A.coeff 0 ≠ 0 ∧ B.coeff 0 ≠ 0 ∧
    (∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0) ∧
    dualDeltaTau A B 0 = 1 ∧
    StrictAntiOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Ici 0) ∧
    ∀ M : ℝ, ¬ StrictMonoOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Ici M) := by
  intro A B
  have hA0 : A.coeff 0 ≠ 0 := by simp [A]
  have hB0 : B.coeff 0 ≠ 0 := by simp [B]
  have hhur : ∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := fun z hz ↦ by
    have hz1 : z + 1 = 0 := by simpa [B] using hz
    have : z = -1 := eq_neg_of_add_eq_zero_left hz1
    simp [this]
  have hd0 : dualDeltaTau A B 0 = 1 := by
    have hAne : A ≠ 0 := coeff_zero_ne_zero_imp_ne_zero hA0
    have hBne : B ≠ 0 := coeff_zero_ne_zero_imp_ne_zero hB0
    rw [dualDeltaTau_def, deltaTau_def, taylorCoeff_zero, staticGain_dual]
    have hG : highFreqGain A B ≠ 0 := highFreqGain_ne_zero hAne hBne
    simp [hG]
  have hnorm_sq : ∀ ω : ℝ, ‖freqResp A B ω‖ ^ 2 = 1 + 3 / (1 + ω ^ 2) := by
    intro ω
    rw [freqResp_def, evalComplex_def, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have hA_ev : (A.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) = ((2 : ℝ) : ℂ) + (ω : ℂ) * I := by
      simp [A]
      ring
    have hB_ev : (B.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) = ((1 : ℝ) : ℂ) + (ω : ℂ) * I := by
      simp [B]
      ring
    have hA_sq : Complex.normSq (((2 : ℝ) : ℂ) + (ω : ℂ) * I) = 4 + ω ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hB_sq : Complex.normSq (((1 : ℝ) : ℂ) + (ω : ℂ) * I) = 1 + ω ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hA_ev, hB_ev, hA_sq, hB_sq]
    have hden : (1 + ω ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hanti : StrictAntiOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hxy_sq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx0 (by norm_num)
    have hsq_lt : ‖freqResp A B y‖ ^ 2 < ‖freqResp A B x‖ ^ 2 := by
      rw [hnorm_sq x, hnorm_sq y]
      have hdiv : 3 / (1 + y ^ 2) < 3 / (1 + x ^ 2) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hrt
  exact ⟨hA0, hB0, hhur, hd0, hanti, not_strictMonoOn_Ici_of_anti hanti⟩

/-- Counterexamples for the orientation of Theorem 4 at $h = 2$:
1. $G_+(s) = (s^2 + s + 1) / (s^2 + s + 2)$ has $\tilde{\Delta}_{\tau_1} = 0$ and
   $\tilde{\Delta}_{\tau_2} = 1 > 0$, yet $|G_+(j\omega)|$ is strictly decreasing on $[M, \infty)$.
2. $G_-(s) = (s^2 + s + 2) / (s^2 + s + 1)$ has $\tilde{\Delta}_{\tau_1} = 0$ and
   $\tilde{\Delta}_{\tau_2} = -1 < 0$, yet $|G_-(j\omega)|$ is strictly increasing on
   $[M, \infty)$. -/
theorem thm4_reversed_orientation_counterexamples :
    let P₁ : ℝ[X] := C 1 * X ^ 2 + C 1 * X + C 1
    let P₂ : ℝ[X] := C 1 * X ^ 2 + C 1 * X + C 2
    (P₁.coeff 0 ≠ 0 ∧ P₂.coeff 0 ≠ 0 ∧
      (∀ z : ℂ, (P₂.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0) ∧
      dualDeltaTau P₁ P₂ 1 = 0 ∧ dualDeltaTau P₁ P₂ 2 = 1 ∧
      (∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω : ℝ ↦ ‖freqResp P₁ P₂ ω‖) (Set.Ici M)) ∧
      ∀ M : ℝ, ¬ StrictMonoOn (fun ω : ℝ ↦ ‖freqResp P₁ P₂ ω‖) (Set.Ici M)) ∧
    (P₂.coeff 0 ≠ 0 ∧ P₁.coeff 0 ≠ 0 ∧
      (∀ z : ℂ, (P₁.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0) ∧
      dualDeltaTau P₂ P₁ 1 = 0 ∧ dualDeltaTau P₂ P₁ 2 = -1 ∧
      (∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω : ℝ ↦ ‖freqResp P₂ P₁ ω‖) (Set.Ici M)) ∧
      ∀ M : ℝ, ¬ StrictAntiOn (fun ω : ℝ ↦ ‖freqResp P₂ P₁ ω‖) (Set.Ici M)) := by
  intro P₁ P₂
  have h1_coeff : ∀ k : ℕ, P₁.coeff k =
      match k with | 0 => 1 | 1 => 1 | 2 => 1 | _ + 3 => 0 :=
    fun k ↦ quad_coeff_id 1 1 1 k
  have h2_coeff : ∀ k : ℕ, P₂.coeff k =
      match k with | 0 => 2 | 1 => 1 | 2 => 1 | _ + 3 => 0 :=
    fun k ↦ quad_coeff_id 1 1 2 k
  have h1_0 : P₁.coeff 0 ≠ 0 := by rw [h1_coeff]; norm_num
  have h2_0 : P₂.coeff 0 ≠ 0 := by rw [h2_coeff]; norm_num
  have h1_ne : P₁ ≠ 0 := coeff_zero_ne_zero_imp_ne_zero h1_0
  have h2_ne : P₂ ≠ 0 := coeff_zero_ne_zero_imp_ne_zero h2_0
  have hdeg1 : P₁.natDegree = 2 := quad_natDegree_two one_ne_zero
  have hdeg2 : P₂.natDegree = 2 := quad_natDegree_two one_ne_zero
  have hhur1 : ∀ z : ℂ, (P₁.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := fun z hz ↦
    monic_quad_hurwitz zero_lt_one zero_lt_one z (by simpa [P₁] using hz)
  have hhur2 : ∀ z : ℂ, (P₂.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := fun z hz ↦ by
    have hz' : z ^ 2 + ((1 : ℝ) : ℂ) * z + ((2 : ℝ) : ℂ) = 0 := by
      simp only [P₂, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at hz
      push_cast
      simpa using hz
    exact monic_quad_hurwitz zero_lt_one (by norm_num) z hz'
  have hd1 : dualNumer P₁ = C 1 * X ^ 2 + C 1 * X + C 1 := by
    rw [dualNumer_def]
    exact quad_reverse_eq one_ne_zero
  have hd2 : dualDenom P₂ = C 2 * X ^ 2 + C 1 * X + C 1 := by
    rw [dualDenom_def]
    exact quad_reverse_eq one_ne_zero
  have hd2n : dualNumer P₂ = C 2 * X ^ 2 + C 1 * X + C 1 := by
    rw [dualNumer_def]
    exact quad_reverse_eq one_ne_zero
  have hd1d : dualDenom P₁ = C 1 * X ^ 2 + C 1 * X + C 1 := by
    rw [dualDenom_def]
    exact quad_reverse_eq one_ne_zero
  have hd1_coeff : ∀ k : ℕ, (dualNumer P₁).coeff k =
      match k with | 0 => 1 | 1 => 1 | 2 => 1 | _ + 3 => 0 := fun k ↦ by
    rw [hd1, quad_coeff_id]
  have hd2_coeff : ∀ k : ℕ, (dualDenom P₂).coeff k =
      match k with | 0 => 1 | 1 => 1 | 2 => 2 | _ + 3 => 0 := fun k ↦ by
    rw [hd2, quad_coeff_id]
  have hd2n_coeff : ∀ k : ℕ, (dualNumer P₂).coeff k =
      match k with | 0 => 1 | 1 => 1 | 2 => 2 | _ + 3 => 0 := fun k ↦ by
    rw [hd2n, quad_coeff_id]
  have hd1d_coeff : ∀ k : ℕ, (dualDenom P₁).coeff k =
      match k with | 0 => 1 | 1 => 1 | 2 => 1 | _ + 3 => 0 := fun k ↦ by
    rw [hd1d, quad_coeff_id]
  have hB1 : (dualDenom P₁).coeff 0 ≠ 0 := by rw [hd1d_coeff]; norm_num
  have hB2 : (dualDenom P₂).coeff 0 ≠ 0 := by rw [hd2_coeff]; norm_num
  have hg12_0 : dualTaylorCoeff P₁ P₂ 0 = 1 := by
    rw [dualTaylorCoeff_zero, highFreqGain_def, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
      hdeg1, hdeg2, h1_coeff 2, h2_coeff 2]
    norm_num
  have hg12_1 : dualTaylorCoeff P₁ P₂ 1 = 0 := by
    have h := taylorCoeff_sum1 (dualNumer P₁) hB2
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, hg12_0, hd2_coeff 0, hd2_coeff 1,
      hd1_coeff 1] at h
    norm_num at h; linarith
  have hg12_2 : dualTaylorCoeff P₁ P₂ 2 = -1 := by
    have h := taylorCoeff_sum2 (dualNumer P₁) hB2
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, ← dualTaylorCoeff_def,
      hg12_0, hg12_1, hd2_coeff 0, hd2_coeff 1, hd2_coeff 2, hd1_coeff 2] at h
    norm_num at h; linarith
  have hg12_3 : dualTaylorCoeff P₁ P₂ 3 = 1 := by
    have h := taylorCoeff_sum3 (dualNumer P₁) hB2
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, ← dualTaylorCoeff_def,
      ← dualTaylorCoeff_def, hg12_0, hg12_1, hg12_2, hd2_coeff 0, hd2_coeff 1, hd2_coeff 2,
      hd2_coeff 3, hd1_coeff 3] at h
    norm_num at h; linarith
  have hd12_1 : dualDeltaTau P₁ P₂ 1 = 0 := by
    rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, hg12_1, zero_div, mul_zero]
  have hd12_2 : dualDeltaTau P₁ P₂ 2 = 1 := by
    rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hg12_2]
    have hhf : highFreqGain P₁ P₂ = 1 := by rw [← dualTaylorCoeff_zero, hg12_0]
    rw [hhf]
    norm_num
  have hd12_3 : dualDeltaTau P₁ P₂ 3 = -1 := by
    rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hg12_3]
    have hhf : highFreqGain P₁ P₂ = 1 := by rw [← dualTaylorCoeff_zero, hg12_0]
    rw [hhf]
    norm_num
  have hg21_0 : dualTaylorCoeff P₂ P₁ 0 = 1 := by
    rw [dualTaylorCoeff_zero, highFreqGain_def, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
      hdeg1, hdeg2, h1_coeff 2, h2_coeff 2]
    norm_num
  have hg21_1 : dualTaylorCoeff P₂ P₁ 1 = 0 := by
    have h := taylorCoeff_sum1 (dualNumer P₂) hB1
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, hg21_0, hd1d_coeff 0, hd1d_coeff 1,
      hd2n_coeff 1] at h
    norm_num at h; linarith
  have hg21_2 : dualTaylorCoeff P₂ P₁ 2 = 1 := by
    have h := taylorCoeff_sum2 (dualNumer P₂) hB1
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, ← dualTaylorCoeff_def,
      hg21_0, hg21_1, hd1d_coeff 0, hd1d_coeff 1, hd1d_coeff 2, hd2n_coeff 2] at h
    norm_num at h; linarith
  have hg21_3 : dualTaylorCoeff P₂ P₁ 3 = -1 := by
    have h := taylorCoeff_sum3 (dualNumer P₂) hB1
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, ← dualTaylorCoeff_def,
      ← dualTaylorCoeff_def, hg21_0, hg21_1, hg21_2, hd1d_coeff 0, hd1d_coeff 1, hd1d_coeff 2,
      hd1d_coeff 3, hd2n_coeff 3] at h
    norm_num at h; linarith
  have hd21_1 : dualDeltaTau P₂ P₁ 1 = 0 := by
    rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, hg21_1, zero_div, mul_zero]
  have hd21_2 : dualDeltaTau P₂ P₁ 2 = -1 := by
    rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hg21_2]
    have hhf : highFreqGain P₂ P₁ = 1 := by rw [← dualTaylorCoeff_zero, hg21_0]
    rw [hhf]
    norm_num
  have hd21_3 : dualDeltaTau P₂ P₁ 3 = 1 := by
    rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hg21_3]
    have hhf : highFreqGain P₂ P₁ = 1 := by rw [← dualTaylorCoeff_zero, hg21_0]
    rw [hhf]
    norm_num
  have hanti12 : ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω : ℝ ↦ ‖freqResp P₁ P₂ ω‖) (Set.Ici M) :=
    strictAntiOn_norm_freqResp_atTop_of_lt_two_mul h1_ne h2_ne (by rw [hdeg1, hdeg2])
      (h := 2) (by decide) le_rfl (k := 3) (by decide) (by norm_num)
      (fun j _ h2 hlt ↦ by omega)
      (fun j ⟨m, hm⟩ hlt ↦ by
        have hm0 : m = 0 := by omega
        subst hm0
        simpa [hm] using hd12_1)
      (by rw [hd12_2]; norm_num)
  have hmono21 : ∃ M : ℝ, 0 < M ∧ StrictMonoOn (fun ω : ℝ ↦ ‖freqResp P₂ P₁ ω‖) (Set.Ici M) :=
    strictMonoOn_norm_freqResp_atTop_of_lt_two_mul h2_ne h1_ne (by rw [hdeg1, hdeg2])
      (h := 2) (by decide) le_rfl (k := 3) (by decide) (by norm_num)
      (fun j _ h2 hlt ↦ by omega)
      (fun j ⟨m, hm⟩ hlt ↦ by
        have hm0 : m = 0 := by omega
        subst hm0
        simpa [hm] using hd21_1)
      (by rw [hd21_2]; norm_num)
  have ⟨M₁, _, ha₁⟩ := hanti12
  have ⟨M₂, _, hm₂⟩ := hmono21
  exact ⟨⟨h1_0, h2_0, hhur2, hd12_1, hd12_2, hanti12, not_strictMonoOn_Ici_of_anti ha₁⟩,
    ⟨h2_0, h1_0, hhur1, hd21_1, hd21_2, hmono21, not_strictAntiOn_Ici_of_mono hm₂⟩⟩

/-- Counterexample for Theorem 4 at the boundary $h = 2k$: for the
Hurwitz-stable system $G(s) = (s^2 + 1) / (s^2 + 2s + 4)$, $\tilde{\Delta}_{\tau_2} = -1 < 0$ yet
$2\tilde{\Delta}_{\tau_2} + \tilde{\Delta}_{\tau_1}^2 = 2 > 0$, so $|G(j\omega)|$ is strictly
decreasing on $[M, \infty)$. -/
theorem thm4_eq_two_mul_counterexample :
    let A : ℝ[X] := C 1 * X ^ 2 + C 0 * X + C 1
    let B : ℝ[X] := C 1 * X ^ 2 + C 2 * X + C 4
    A.coeff 0 ≠ 0 ∧ B.coeff 0 ≠ 0 ∧
    (∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0) ∧
    dualDeltaTau A B 1 = -2 ∧ dualDeltaTau A B 2 = -1 ∧
    (∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Ici M)) ∧
    ∀ M : ℝ, ¬ StrictMonoOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Ici M) := by
  intro A B
  have hA_coeff : ∀ k : ℕ, A.coeff k =
      match k with | 0 => 1 | 1 => 0 | 2 => 1 | _ + 3 => 0 :=
    fun k ↦ quad_coeff_id 1 0 1 k
  have hB_coeff : ∀ k : ℕ, B.coeff k =
      match k with | 0 => 4 | 1 => 2 | 2 => 1 | _ + 3 => 0 :=
    fun k ↦ quad_coeff_id 1 2 4 k
  have hA0 : A.coeff 0 ≠ 0 := by rw [hA_coeff]; norm_num
  have hB0 : B.coeff 0 ≠ 0 := by rw [hB_coeff]; norm_num
  have hAne : A ≠ 0 := coeff_zero_ne_zero_imp_ne_zero hA0
  have hBne : B ≠ 0 := coeff_zero_ne_zero_imp_ne_zero hB0
  have hdegA : A.natDegree = 2 := quad_natDegree_two one_ne_zero
  have hdegB : B.natDegree = 2 := quad_natDegree_two one_ne_zero
  have hhur : ∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := fun z hz ↦ by
    have hz' : z ^ 2 + ((2 : ℝ) : ℂ) * z + ((4 : ℝ) : ℂ) = 0 := by
      simp only [B, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at hz
      push_cast
      simpa using hz
    exact monic_quad_hurwitz (by norm_num) (by norm_num) z hz'
  have hdA : dualNumer A = C 1 * X ^ 2 + C 0 * X + C 1 := by
    rw [dualNumer_def]
    exact quad_reverse_eq one_ne_zero
  have hdB : dualDenom B = C 4 * X ^ 2 + C 2 * X + C 1 := by
    rw [dualDenom_def]
    exact quad_reverse_eq one_ne_zero
  have hdA_coeff : ∀ k : ℕ, (dualNumer A).coeff k =
      match k with | 0 => 1 | 1 => 0 | 2 => 1 | _ + 3 => 0 := fun k ↦ by
    rw [hdA, quad_coeff_id]
  have hdB_coeff : ∀ k : ℕ, (dualDenom B).coeff k =
      match k with | 0 => 1 | 1 => 2 | 2 => 4 | _ + 3 => 0 := fun k ↦ by
    rw [hdB, quad_coeff_id]
  have hdB0 : (dualDenom B).coeff 0 ≠ 0 := by rw [hdB_coeff]; norm_num
  have hg0 : dualTaylorCoeff A B 0 = 1 := by
    rw [dualTaylorCoeff_zero, highFreqGain_def, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
      hdegA, hdegB, hA_coeff 2, hB_coeff 2]
    norm_num
  have hg1 : dualTaylorCoeff A B 1 = -2 := by
    have h := taylorCoeff_sum1 (dualNumer A) hdB0
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, hg0, hdB_coeff 0, hdB_coeff 1,
      hdA_coeff 1] at h
    norm_num at h; linarith
  have hg2 : dualTaylorCoeff A B 2 = 1 := by
    have h := taylorCoeff_sum2 (dualNumer A) hdB0
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, ← dualTaylorCoeff_def,
      hg0, hg1, hdB_coeff 0, hdB_coeff 1, hdB_coeff 2, hdA_coeff 2] at h
    norm_num at h; linarith
  have hd1 : dualDeltaTau A B 1 = -2 := by
    rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hg1]
    have hhf : highFreqGain A B = 1 := by rw [← dualTaylorCoeff_zero, hg0]
    rw [hhf]
    norm_num
  have hd2 : dualDeltaTau A B 2 = -1 := by
    rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hg2]
    have hhf : highFreqGain A B = 1 := by rw [← dualTaylorCoeff_zero, hg0]
    rw [hhf]
    norm_num
  have hanti : ∃ M : ℝ, 0 < M ∧ StrictAntiOn (fun ω : ℝ ↦ ‖freqResp A B ω‖) (Set.Ici M) :=
    strictAntiOn_norm_freqResp_atTop_of_eq_two_mul hAne hBne (by rw [hdegA, hdegB])
      (h := 2) (by decide) le_rfl (k := 1) (by decide) rfl
      (fun j _ h2 hlt ↦ by omega) (fun j ⟨m, hm⟩ hlt ↦ by omega)
      (by rw [hd1, hd2]; norm_num)
  have ⟨M₁, _, ha₁⟩ := hanti
  exact ⟨hA0, hB0, hhur, hd1, hd2, hanti, not_strictMonoOn_Ici_of_anti ha₁⟩

end Papers.arxiv_2503_23805
