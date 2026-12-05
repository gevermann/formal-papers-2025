module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2509_07937.Pauli
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Time-Evolution Operator and Bell Sampling Identity Probability Bounds

This module defines the Hamiltonian time-evolution unitary `U(t) = exp(-i H t)` and formalizes
Section 2 `Theorem 1` (`thm:identity_bounds`, `main.tex:240-281`) of S. D. Sinha and Y. Tong,
*Improved Hamiltonian learning and sparsity testing through Bell sampling* (`arXiv:2509.07937`).

## Main definitions

* `Papers.arxiv_2509_07937.timeEvol`: time-evolution operator `U(t) = exp(-i t H)`.
* `Papers.arxiv_2509_07937.tStar`: unique root `t*(c) ∈ (0, 2π)` of `cos(t) = 1 - c t²` for
  `c ∈ (0, 1/2)`.

## Main results

* `Papers.arxiv_2509_07937.timeEvol_mem_unitaryGroup`: `U(t)` is unitary for Hermitian `H`.
* `Papers.arxiv_2509_07937.bellSampling_id_prob_eq_sum_cos`:
  `Pr[I] = (1 / 4ⁿ) ∑_{j, k} cos((λ_j - λ_k) t)`.
* `Papers.arxiv_2509_07937.thm_identity_bounds_lower`:
  `1 - ‖H‖_F² t² ≤ Pr[I]` and `0 ≤ Pr[I]` for all `t : ℝ`.
* `Papers.arxiv_2509_07937.thm_identity_bounds_upper`:
  `Pr[I] ≤ 1 - 2 c ‖H‖_F² t²` for `c ∈ (0, 1/2)` and `|t| ≤ t*(c) / (2 L)`.
* `Papers.arxiv_2509_07937.thm_identity_bounds`: sharp repaired Theorem 1 (where
  `0 ≤ 1 - ‖H‖_F² t²` holds iff `‖H‖_F |t| ≤ 1`, in particular for `|t| ≤ 1 / L`).
* `Papers.arxiv_2509_07937.thm_identity_bounds_left_counterexample`: counterexample showing
  that the literal leftmost inequality `0 ≤ 1 - ‖H‖_F² t²` in `main.tex:242` fails under the
  stated hypotheses (`H = Z`, `L = 1`, `c = 2/π²`, `t* = π`, `t = 3/2 < t*/(2L)`).
-/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Real Set
open scoped ComplexOrder

/-! ### Hamiltonian time-evolution operator -/

/-- The time-evolution operator `U(t) = exp(-i H t)` of an `n`-qubit Hamiltonian `H`. -/
noncomputable def timeEvol {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp (((-Complex.I * (t : ℂ)) : ℂ) • H)

/-- Explicit exponential expression for `timeEvol H t`. -/
theorem timeEvol_eq_exp {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    timeEvol H t = NormedSpace.exp (((-Complex.I * (t : ℂ)) : ℂ) • H) := by
  rw [timeEvol]

@[simp]
theorem timeEvol_zero {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    timeEvol H 0 = 1 := by
  simp [timeEvol]

@[simp]
theorem timeEvol_zero_ham {n : ℕ} (t : ℝ) :
    timeEvol (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) t = 1 := by
  simp [timeEvol]

/-- Conjugation by a unitary commutes with `timeEvol`. -/
theorem timeEvol_conj_unitary {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ)
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    timeEvol (U * H * Uᴴ) t = U * timeEvol H t * Uᴴ := by
  have hmul : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  have hmul' : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, hmul, hmul'⟩, rfl⟩
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hmul
  rw [timeEvol, timeEvol, ← hinv]
  have hsmul : ((-Complex.I * (t : ℂ)) : ℂ) • (U * H * U⁻¹) =
      U * (((-Complex.I * (t : ℂ)) : ℂ) • H) * U⁻¹ := by
    simp
  rw [hsmul, Matrix.exp_conj U _ hunit]

/-- Additivity of `timeEvol` in `t`: `U(s + t) = U(s) U(t)`. -/
theorem timeEvol_add {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (s t : ℝ) :
    timeEvol H (s + t) = timeEvol H s * timeEvol H t := by
  rw [timeEvol, timeEvol, timeEvol]
  have hadd : ((-Complex.I * ((s + t : ℝ) : ℂ)) : ℂ) • H =
      ((-Complex.I * (s : ℂ)) : ℂ) • H + ((-Complex.I * (t : ℂ)) : ℂ) • H := by
    rw [← add_smul]; congr 1; push_cast; ring
  have hcomm : Commute (((-Complex.I * (s : ℂ)) : ℂ) • H)
      (((-Complex.I * (t : ℂ)) : ℂ) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  rw [hadd]
  exact Matrix.exp_add_of_commute _ _ hcomm

/-- `timeEvol H t` is unitary whenever `H` is Hermitian. -/
theorem timeEvol_mem_unitaryGroup {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeEvol H t ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, timeEvol,
    ← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  have hstar : star ((-Complex.I * (t : ℂ)) : ℂ) = -((-Complex.I * (t : ℂ)) : ℂ) := by simp
  rw [hstar, neg_smul]
  have hcomm : Commute (((-Complex.I * (t : ℂ)) : ℂ) • H)
      (-(((-Complex.I * (t : ℂ)) : ℂ) • H)) :=
    (Commute.refl _).neg_right
  rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel, NormedSpace.exp_zero]

/-- Conjugate transpose of `timeEvol H t` is `timeEvol H (-t)` for Hermitian `H`. -/
theorem conjTranspose_timeEvol {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (timeEvol H t)ᴴ = timeEvol H (-t) := by
  rw [timeEvol, timeEvol, ← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  congr 1
  simp

/-- `timeEvol (-H) t = timeEvol H (-t)`. -/
theorem timeEvol_neg_ham {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    timeEvol (-H) t = timeEvol H (-t) := by
  rw [timeEvol, timeEvol, smul_neg, ← neg_smul]
  congr 1
  simp

/-- `timeEvol H (r * t) = (timeEvol H t) ^ r`. -/
theorem timeEvol_nat_mul {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (r : ℕ) (t : ℝ) :
    timeEvol H (r * t) = (timeEvol H t) ^ r := by
  induction r with
  | zero => simp [timeEvol_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, timeEvol_add, ih, pow_succ]

/-- Sylvester's formula for the spectral decomposition of `timeEvol H t` (`main.tex:257`). -/
theorem timeEvol_spectral {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeEvol H t =
      (hH.eigenvectorUnitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        Matrix.diagonal (fun j ↦ Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) *
        (hH.eigenvectorUnitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  conv_lhs => rw [hspec]
  rw [timeEvol_conj_unitary _ t hH.eigenvectorUnitary.prop, timeEvol]
  have hdiag :
      ((-Complex.I * (t : ℂ)) : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
        Matrix.diagonal (fun j ↦ -Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hdiag, Matrix.exp_diagonal]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [Complex.exp_eq_exp_ℂ]
  · simp [h]

/-- Trace of `timeEvol H t` equals `∑ j, exp(-i λ_j t)` (`main.tex:259`). -/
theorem trace_timeEvol_eq_sum_exp {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (timeEvol H t).trace =
      ∑ j : Fin n → Bool, Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) := by
  rw [timeEvol_spectral hH t, Matrix.trace_mul_cycle]
  have hUU : (hH.eigenvectorUnitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  rw [hUU, one_mul, trace_diagonal]

/-- Exact Bell sampling identity probability formula (`main.tex:264`):
`Pr[I] = (1 / 4ⁿ) ∑_{j, k} cos((λ_j - λ_k) t)`. -/
theorem bellSampling_id_prob_eq_sum_cos {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal =
      (∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
        Real.cos ((hH.eigenvalues j - hH.eigenvalues k) * t)) / (4 : ℝ) ^ n := by
  rw [bellSampling_id_prob_eq_trace, trace_timeEvol_eq_sum_exp hH t]
  congr 1
  have hexp_re (j : Fin n → Bool) :
      (Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))).re =
        Real.cos (hH.eigenvalues j * t) := by
    have harg : -Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ) =
        ((-(hH.eigenvalues j * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hexp_im (j : Fin n → Bool) :
      (Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))).im =
        -Real.sin (hH.eigenvalues j * t) := by
    have harg : -Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ) =
        ((-(hH.eigenvalues j * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp_rw [hexp_re, hexp_im, Finset.sum_neg_distrib, neg_mul_neg, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_mul, Real.cos_sub]

/-! ### Elementary cosine inequalities and root `t*(c)` -/

/-- For all `x : ℝ`, `1 - x² / 2 ≤ cos x` (`main.tex:278`). -/
theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hhalf : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h1 : Real.cos (x / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    rw [show 2 * (x / 2) = x by ring] at h
    linarith
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
  linarith

/-- For all `x : ℝ`, `cos x ≤ 1 - x² / 2 + x⁴ / 24`. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four_div_24 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have h := hnonneg (-x) (neg_nonneg.mpr hx)
      rw [Real.cos_neg] at h
      linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring]
  intro y hy
  let f : ℝ → ℝ := fun u ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u
  let f' : ℝ → ℝ := fun u ↦ -u + u ^ 3 / 6 + Real.sin u
  have hf'_mono : MonotoneOn f' (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · exact (Differentiable.differentiableOn (by fun_prop))
    · intro u _
      have hd : HasDerivAt f' (-1 + u ^ 2 / 2 + Real.cos u) u := by
        have h1 : HasDerivAt (fun v : ℝ ↦ -v) (-1) u := (hasDerivAt_id' u).neg
        have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 3 / 6) (u ^ 2 / 2) u := by
          simpa [show (3 : ℝ) * u ^ 2 / 6 = u ^ 2 / 2 by ring] using
            (hasDerivAt_pow 3 u).div_const (6 : ℝ)
        have h3 := Real.hasDerivAt_sin u
        exact (h1.add h2).add h3
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos u]
  have hf'_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ f' u := fun u hu ↦ by
    have h0 : f' 0 = 0 := by simp [f']
    rw [← h0]
    exact hf'_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · exact (Differentiable.differentiableOn (by fun_prop))
    · intro u hu
      have hd : HasDerivAt f (f' u) u := by
        have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 2) (-u) u := by
          simpa [show -(2 * u ^ 1 / 2) = -u by ring] using
            ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).const_sub 1
        have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 4 / 24) (u ^ 3 / 6) u := by
          simpa [show (4 : ℝ) * u ^ 3 / 24 = u ^ 3 / 6 by ring] using
            (hasDerivAt_pow 4 u).div_const (24 : ℝ)
        have h3 := Real.hasDerivAt_cos u
        exact ((h1.add h2).sub h3).congr_deriv (by simp [f'])
      rw [hd.deriv]
      exact hf'_nn u (interior_subset hu)
  have h0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f y := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy
  rw [h0] at hle
  simp only [f] at hle
  linarith

/-- On `(0, π)`, `u ↦ sin u / u` is strictly decreasing. -/
private theorem strictAntiOn_sin_div_id :
    StrictAntiOn (fun u : ℝ ↦ Real.sin u / u) (Ioo 0 Real.pi) := by
  have hnum : ∀ u ∈ Ioo (0 : ℝ) Real.pi, u * Real.cos u - Real.sin u < 0 := by
    let g : ℝ → ℝ := fun v ↦ v * Real.cos v - Real.sin v
    have hg : StrictAntiOn g (Icc 0 Real.pi) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) ?_ ?_
      · fun_prop
      · intro v hv
        rw [interior_Icc] at hv
        have hd : HasDerivAt g (-(v * Real.sin v)) v := by
          have h1 := (hasDerivAt_id' v).mul (Real.hasDerivAt_cos v)
          have h2 := Real.hasDerivAt_sin v
          exact (h1.sub h2).congr_deriv (by ring)
        rw [hd.deriv]
        have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
        nlinarith [hv.1]
    intro u hu
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) ?_ ?_
  · exact ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id
      fun u hu ↦ hu.1.ne'
  · intro u hu
    rw [interior_Ioo] at hu
    have hd : HasDerivAt (fun v : ℝ ↦ Real.sin v / v)
        ((u * Real.cos u - Real.sin u) / u ^ 2) u := by
      exact ((Real.hasDerivAt_sin u).div (hasDerivAt_id' u) hu.1.ne').congr_deriv (by ring)
    rw [hd.deriv]
    exact div_neg_of_neg_of_pos (hnum u hu) (pow_pos hu.1 2)

/-- The function `x ↦ (1 - cos x) / x²` is strictly decreasing on `(0, 2π)`. -/
theorem strictAntiOn_one_sub_cos_div_sq :
    StrictAntiOn (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (Ioo 0 (2 * Real.pi)) := by
  intro x hx y hy hxy
  dsimp only
  have hrewrite (z : ℝ) :
      (1 - Real.cos z) / z ^ 2 = (1 / 2) * (Real.sin (z / 2) / (z / 2)) ^ 2 := by
    have h := Real.cos_two_mul (z / 2)
    have h1 : Real.cos (z / 2) ^ 2 = 1 - Real.sin (z / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (z / 2)]
    rw [show 2 * (z / 2) = z by ring] at h
    have h2 : 1 - Real.cos z = 2 * Real.sin (z / 2) ^ 2 := by linarith
    rw [h2, div_pow]
    ring
  rw [hrewrite x, hrewrite y]
  have hx' : x / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hlt : Real.sin (y / 2) / (y / 2) < Real.sin (x / 2) / (x / 2) :=
    strictAntiOn_sin_div_id hx' hy' (by linarith)
  have hpos : 0 ≤ Real.sin (y / 2) / (y / 2) :=
    div_nonneg (Real.sin_pos_of_pos_of_lt_pi hy'.1 hy'.2).le hy'.1.le
  have hsq : (Real.sin (y / 2) / (y / 2)) ^ 2 < (Real.sin (x / 2) / (x / 2)) ^ 2 :=
    pow_lt_pow_left₀ hlt hpos (by norm_num)
  linarith

/-- For every `c ∈ (0, 1/2)`, there exists a unique `t* ∈ (0, 2π)` satisfying
`cos t* = 1 - c (t*)²` (`main.tex:243, 320`). -/
theorem existsUnique_tStar {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃! t : ℝ, t ∈ Ioo 0 (2 * Real.pi) ∧ Real.cos t = 1 - c * t ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (1 - Real.cos x) / x ^ 2
  have heq : ∀ t : ℝ, t ≠ 0 → (Real.cos t = 1 - c * t ^ 2 ↔ f t = c) := fun t ht ↦ by
    simp only [f]
    rw [div_eq_iff (pow_ne_zero 2 ht)]
    constructor <;> intro h <;> linarith
  set x₀ : ℝ := Real.sqrt (12 * (1 / 2 - c)) / 2 with hx₀_def
  have hx₀_pos : 0 < x₀ := by
    have : 0 < 12 * (1 / 2 - c) := by linarith
    positivity
  have hx₀_sq : x₀ ^ 2 = 3 * (1 / 2 - c) := by
    rw [hx₀_def, div_pow, Real.sq_sqrt (by linarith)]
    ring
  have hx₀_lt : x₀ < 2 * Real.pi := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq_lt : x₀ ^ 2 < 2 := by nlinarith
    nlinarith
  have hfx₀ : c < f x₀ := by
    have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div_24 x₀
    have h1 : 1 - Real.cos x₀ ≥ x₀ ^ 2 / 2 - x₀ ^ 4 / 24 := by linarith
    have h2 : f x₀ ≥ 1 / 2 - x₀ ^ 2 / 24 := by
      simp only [f]
      rw [ge_iff_le, le_div_iff₀ (pow_pos hx₀_pos 2)]
      nlinarith
    nlinarith [hx₀_sq]
  have hf2pi : f (2 * Real.pi) = 0 := by
    simp [f, Real.cos_two_pi]
  have hcont : ContinuousOn f (Icc x₀ (2 * Real.pi)) := by
    refine ContinuousOn.div (continuousOn_const.sub Real.continuous_cos.continuousOn)
      (continuousOn_pow 2) fun x hx ↦ pow_ne_zero 2 (lt_of_lt_of_le hx₀_pos hx.1).ne'
  have hmem : c ∈ Icc (f (2 * Real.pi)) (f x₀) := ⟨by linarith, hfx₀.le⟩
  obtain ⟨t, ht_icc, hft⟩ := intermediate_value_Icc' hx₀_lt.le hcont hmem
  have ht_pos : 0 < t := lt_of_lt_of_le hx₀_pos ht_icc.1
  have ht_lt : t < 2 * Real.pi := by
    rcases eq_or_lt_of_le ht_icc.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨t, ⟨⟨ht_pos, ht_lt⟩, (heq t ht_pos.ne').mpr hft⟩, ?_⟩
  intro s ⟨hs_ioo, hs_eq⟩
  have hfs : f s = c := (heq s hs_ioo.1.ne').mp hs_eq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictAntiOn_one_sub_cos_div_sq hs_ioo ⟨ht_pos, ht_lt⟩ hlt
    linarith
  · have := strictAntiOn_one_sub_cos_div_sq ⟨ht_pos, ht_lt⟩ hs_ioo hgt
    linarith

/-- The unique root `t*(c) ∈ (0, 2π)` of `cos(t) = 1 - c t²` for `c ∈ (0, 1/2)`. -/
noncomputable def tStar (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1 / 2) : ℝ :=
  (existsUnique_tStar hc0 hc1).choose

theorem tStar_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    tStar c hc0 hc1 ∈ Ioo 0 (2 * Real.pi) :=
  (existsUnique_tStar hc0 hc1).choose_spec.1.1

theorem cos_tStar {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Real.cos (tStar c hc0 hc1) = 1 - c * tStar c hc0 hc1 ^ 2 :=
  (existsUnique_tStar hc0 hc1).choose_spec.1.2

/-- Key cosine upper bound (`main.tex:267`): if `c ∈ (0, 1/2)` and `t* ∈ (0, 2π)` satisfies
`cos t* = 1 - c (t*)²`, then `cos x ≤ 1 - c x²` for all `|x| ≤ t*`. -/
theorem cos_le_one_sub_mul_sq_of_abs_le {c t_star x : ℝ}
    (ht0 : 0 < t_star) (ht2pi : t_star < 2 * Real.pi)
    (hcos : Real.cos t_star = 1 - c * t_star ^ 2) (hx : |x| ≤ t_star) :
    Real.cos x ≤ 1 - c * x ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hxne
  · simp
  have habs_pos : 0 < |x| := abs_pos.mpr hxne
  have habs_lt : |x| < 2 * Real.pi := lt_of_le_of_lt hx ht2pi
  have hfx : (1 - Real.cos t_star) / t_star ^ 2 ≤ (1 - Real.cos |x|) / |x| ^ 2 := by
    rcases eq_or_lt_of_le hx with heq | hlt
    · rw [heq]
    · exact (strictAntiOn_one_sub_cos_div_sq ⟨habs_pos, habs_lt⟩ ⟨ht0, ht2pi⟩ hlt).le
  have hft : (1 - Real.cos t_star) / t_star ^ 2 = c := by
    rw [hcos]
    field_simp [ht0.ne']
    ring
  rw [hft, le_div_iff₀ (pow_pos habs_pos 2), Real.cos_abs, sq_abs] at hfx
  linarith

/-- Explicit lower bound `√(24 (1/2 - c)) ≤ t*(c)` used in Theorem 3 (`thm:tol_empt`) and
Theorem 5 (`thm:intol_sparse`). -/
theorem sqrt_le_tStar {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Real.sqrt (24 * (1 / 2 - c)) ≤ tStar c hc0 hc1 := by
  set x := Real.sqrt (24 * (1 / 2 - c)) with hx_def
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hx_sq : x ^ 2 = 24 * (1 / 2 - c) := Real.sq_sqrt (by linarith)
  have hx_lt : x < 2 * Real.pi := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have : x ^ 2 < 12 := by linarith
    nlinarith
  have hfx : c ≤ (1 - Real.cos x) / x ^ 2 := by
    rw [le_div_iff₀ (pow_pos hx_pos 2)]
    have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div_24 x
    have hx4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
    nlinarith
  have hft : (1 - Real.cos (tStar c hc0 hc1)) / tStar c hc0 hc1 ^ 2 = c := by
    rw [cos_tStar hc0 hc1]
    field_simp [(tStar_mem_Ioo hc0 hc1).1.ne']
    ring
  by_contra hlt
  push Not at hlt
  have hanti := strictAntiOn_one_sub_cos_div_sq (tStar_mem_Ioo hc0 hc1) ⟨hx_pos, hx_lt⟩ hlt
  linarith

/-! ### Eigenvalue sum identity and Theorem 1 (`thm:identity_bounds`) -/

/-- For a traceless Hermitian `n`-qubit Hamiltonian `H`,
`∑_{j, k} (λ_j - λ_k)² = 2 · 4ⁿ ‖H‖_F²` (`main.tex:273`). -/
private theorem sum_sub_eigenvalues_sq {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0) :
    ∑ j : Fin n → Bool, ∑ k : Fin n → Bool, (hH.eigenvalues j - hH.eigenvalues k) ^ 2 =
      2 * (4 : ℝ) ^ n * normFrob H ^ 2 := by
  have hsum0 : ∑ j : Fin n → Bool, hH.eigenvalues j = 0 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hTr] at ht
    have hre := congrArg Complex.re ht.symm
    rw [Complex.re_sum, Complex.zero_re] at hre
    simpa using hre
  have hsumsq := sum_eigenvalues_sq_eq_normFrob_sq hH
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hcross :
      ∑ j : Fin n → Bool, ∑ k : Fin n → Bool, 2 * hH.eigenvalues j * hH.eigenvalues k =
        2 * (∑ j : Fin n → Bool, hH.eigenvalues j) * (∑ k : Fin n → Bool, hH.eigenvalues k) := by
    rw [Finset.mul_sum (a := 2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hexp :
      ∑ j : Fin n → Bool, ∑ k : Fin n → Bool, (hH.eigenvalues j - hH.eigenvalues k) ^ 2 =
        (∑ j : Fin n → Bool, ∑ k : Fin n → Bool, hH.eigenvalues j ^ 2) +
        (∑ j : Fin n → Bool, ∑ k : Fin n → Bool, hH.eigenvalues k ^ 2) -
        2 * (∑ j : Fin n → Bool, hH.eigenvalues j) * (∑ k : Fin n → Bool, hH.eigenvalues k) := by
    have hpt (j k : Fin n → Bool) :
        (hH.eigenvalues j - hH.eigenvalues k) ^ 2 =
          hH.eigenvalues j ^ 2 + hH.eigenvalues k ^ 2 -
            2 * hH.eigenvalues j * hH.eigenvalues k := by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcross]
  simp only [hexp, hsum0, mul_zero, sub_zero]
  have h1 : ∑ j : Fin n → Bool, ∑ _k : Fin n → Bool, hH.eigenvalues j ^ 2 =
      (2 : ℝ) ^ n * ∑ j : Fin n → Bool, hH.eigenvalues j ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  have h2 : ∑ _j : Fin n → Bool, ∑ k : Fin n → Bool, hH.eigenvalues k ^ 2 =
      (2 : ℝ) ^ n * ∑ k : Fin n → Bool, hH.eigenvalues k ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rw [h1, h2, hsumsq]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h4]
  ring

/-- **Theorem 1, lower bound** (`thm:identity_bounds`, `main.tex:242, 277-280`):
for any traceless Hermitian `H` and any `t : ℝ`,
`0 ≤ Pr[I]` and `1 - ‖H‖_F² t² ≤ Pr[I]`. -/
theorem thm_identity_bounds_lower {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    (t : ℝ) :
    0 ≤ (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal ∧
      1 - normFrob H ^ 2 * t ^ 2 ≤
        (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [bellSampling_id_prob_eq_sum_cos hH t]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ h4pos]
  have hcard : ∑ _j : Fin n → Bool, ∑ _k : Fin n → Bool, (1 : ℝ) = (4 : ℝ) ^ n := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, ← mul_pow]
    norm_num
  have hsum_le :
      (∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
          (1 - ((hH.eigenvalues j - hH.eigenvalues k) * t) ^ 2 / 2)) ≤
        ∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
          Real.cos ((hH.eigenvalues j - hH.eigenvalues k) * t) :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ one_sub_sq_div_two_le_cos _
  have hsimp :
      ∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
          (1 - ((hH.eigenvalues j - hH.eigenvalues k) * t) ^ 2 / 2) =
        (4 : ℝ) ^ n -
          (t ^ 2 / 2) * ∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
            (hH.eigenvalues j - hH.eigenvalues k) ^ 2 := by
    simp_rw [Finset.sum_sub_distrib, hcard]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsimp, sum_sub_eigenvalues_sq hH hTr] at hsum_le
  linarith

/-- **Theorem 1, upper bound** (`thm:identity_bounds`, `main.tex:240-244, 266-275`):
for a traceless Hermitian `H` with `‖H‖₂ ≤ L` (`L > 0`), any `c ∈ (0, 1/2)`, `t* ∈ (0, 2π)` with
`cos t* = 1 - c (t*)²`, and `|t| ≤ t* / (2 L)`, we have
`Pr[I] ≤ 1 - 2 c ‖H‖_F² t²`. -/
theorem thm_identity_bounds_upper {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {L : ℝ} (hL : 0 < L) (hspec : specNorm H ≤ L)
    {c t_star t : ℝ} (ht0 : 0 < t_star) (ht2pi : t_star < 2 * Real.pi)
    (hcos : Real.cos t_star = 1 - c * t_star ^ 2)
    (ht : |t| ≤ t_star / (2 * L)) :
    (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal ≤
      1 - 2 * c * normFrob H ^ 2 * t ^ 2 := by
  rw [bellSampling_id_prob_eq_sum_cos hH t]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ h4pos]
  have hcard : ∑ _j : Fin n → Bool, ∑ _k : Fin n → Bool, (1 : ℝ) = (4 : ℝ) ^ n := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, ← mul_pow]
    norm_num
  have hbound : ∀ j k : Fin n → Bool,
      |(hH.eigenvalues j - hH.eigenvalues k) * t| ≤ t_star := by
    intro j k
    rw [abs_mul]
    have hdiff : |hH.eigenvalues j - hH.eigenvalues k| ≤ 2 * L := by
      have hj := (abs_eigenvalue_le_specNorm hH j).trans hspec
      have hk := (abs_eigenvalue_le_specNorm hH k).trans hspec
      calc |hH.eigenvalues j - hH.eigenvalues k|
          ≤ |hH.eigenvalues j| + |hH.eigenvalues k| := abs_sub _ _
        _ ≤ 2 * L := by linarith
    have h2L : 0 < 2 * L := by positivity
    calc |hH.eigenvalues j - hH.eigenvalues k| * |t|
        ≤ (2 * L) * (t_star / (2 * L)) :=
          mul_le_mul hdiff ht (abs_nonneg t) h2L.le
      _ = t_star := mul_div_cancel₀ _ h2L.ne'
  have hsum_le :
      ∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
          Real.cos ((hH.eigenvalues j - hH.eigenvalues k) * t) ≤
        ∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
          (1 - c * ((hH.eigenvalues j - hH.eigenvalues k) * t) ^ 2) :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      cos_le_one_sub_mul_sq_of_abs_le ht0 ht2pi hcos (hbound j k)
  have hsimp :
      ∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
          (1 - c * ((hH.eigenvalues j - hH.eigenvalues k) * t) ^ 2) =
        (4 : ℝ) ^ n -
          (c * t ^ 2) * ∑ j : Fin n → Bool, ∑ k : Fin n → Bool,
            (hH.eigenvalues j - hH.eigenvalues k) ^ 2 := by
    simp_rw [Finset.sum_sub_distrib, hcard]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsimp, sum_sub_eigenvalues_sq hH hTr] at hsum_le
  linarith

/-- **Theorem 1 (sharp repaired statement)** (`thm:identity_bounds`, `main.tex:240-244`):
for a traceless Hermitian `H` with `‖H‖₂ ≤ L` (`L > 0`), any `c ∈ (0, 1/2)`, `t* ∈ (0, 2π)` with
`cos t* = 1 - c (t*)²`, and `|t| ≤ t* / (2 L)`:
1. `0 ≤ Pr[I]` and `1 - ‖H‖_F² t² ≤ Pr[I] ≤ 1 - 2 c ‖H‖_F² t²`;
2. the additional leftmost inequality `0 ≤ 1 - ‖H‖_F² t²` holds iff `‖H‖_F |t| ≤ 1` (in particular
   whenever `|t| ≤ 1 / L`). -/
theorem thm_identity_bounds {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {L : ℝ} (hL : 0 < L) (hspec : specNorm H ≤ L)
    {c t_star t : ℝ} (ht0 : 0 < t_star) (ht2pi : t_star < 2 * Real.pi)
    (hcos : Real.cos t_star = 1 - c * t_star ^ 2)
    (ht : |t| ≤ t_star / (2 * L)) :
    (0 ≤ (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal ∧
      1 - normFrob H ^ 2 * t ^ 2 ≤
        (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal ∧
      (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal ≤
        1 - 2 * c * normFrob H ^ 2 * t ^ 2) ∧
    (0 ≤ 1 - normFrob H ^ 2 * t ^ 2 ↔ normFrob H * |t| ≤ 1) := by
  have hlow := thm_identity_bounds_lower hH hTr t
  have hup := thm_identity_bounds_upper hH hTr hL hspec ht0 ht2pi hcos ht
  refine ⟨⟨hlow.1, hlow.2, hup⟩, ?_⟩
  have hsq : (normFrob H * |t|) ^ 2 = normFrob H ^ 2 * t ^ 2 := by
    rw [mul_pow, sq_abs]
  constructor
  · intro h0
    have hle : (normFrob H * |t|) ^ 2 ≤ 1 ^ 2 := by linarith
    exact (sq_le_sq₀ (mul_nonneg (normFrob_nonneg H) (abs_nonneg t)) zero_le_one).mp hle
  · intro hle
    have hle2 := pow_le_pow_left₀ (mul_nonneg (normFrob_nonneg H) (abs_nonneg t)) hle 2
    linarith

/-- **Counterexample to the literal leftmost inequality `0 ≤ 1 - ‖H‖_F² t²` of Theorem 1**
(`main.tex:240-244`): on `1` qubit, taking the traceless Hermitian Hamiltonian `H = Z` (`‖H‖₂ = 1`,
`L = 1 > 0`), `c = 2 / π² ∈ (0, 1/2)`, `t* = π ∈ (0, 2π)` (satisfying `cos t* = 1 - c (t*)²`),
and `t = 3/2 ∈ (0, t* / (2 L))`, we have `1 - ‖H‖_F² t² = -5/4 < 0`. -/
theorem thm_identity_bounds_left_counterexample :
    ∃ (H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (L c t_star t : ℝ),
      H.IsHermitian ∧ H.trace = 0 ∧ 0 < L ∧ specNorm H ≤ L ∧
      0 < c ∧ c < 1 / 2 ∧ 0 < t_star ∧ t_star < 2 * Real.pi ∧
      Real.cos t_star = 1 - c * t_star ^ 2 ∧
      0 < t ∧ t < t_star / (2 * L) ∧
      1 - normFrob H ^ 2 * t ^ 2 < 0 := by
  let xZ : PauliIdx 1 := (0, fun _ ↦ true)
  refine ⟨pauliOp xZ, 1, 2 / Real.pi ^ 2, Real.pi, 3 / 2,
    pauliOp_isHermitian xZ, ?_, zero_lt_one, ?_, ?_, ?_, Real.pi_pos, by linarith [Real.pi_pos],
    ?_, by norm_num, ?_, ?_⟩
  · rw [trace_pauliOp]
    have hne : xZ ≠ 0 := by
      intro h0
      have := congrArg (fun p : PauliIdx 1 ↦ p.2 0) h0
      simp [xZ] at this
    simp [hne]
  · rw [specNorm_pauliOp]
  · positivity
  · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_lt_div_iff₀ (pow_pos Real.pi_pos 2) zero_lt_two]
    nlinarith
  · rw [Real.cos_pi]
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hpi]
    ring
  · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  · have hfrob : normFrob (pauliOp xZ) = 1 := by
      rw [← mul_one (pauliOp xZ), normFrob_mul_unitary_left (pauliOp_mem_unitaryGroup xZ),
        normFrob_one]
    rw [hfrob]
    norm_num

end Papers.arxiv_2509_07937
