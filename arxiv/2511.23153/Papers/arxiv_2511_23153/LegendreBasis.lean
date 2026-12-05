module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, Michael Redle, Manuel
   Torrilhon, "Moment Approximations to Magnetic Rotating Shallow Flows", arXiv:2511.23153,
   https://arxiv.org/abs/2511.23153. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shifted Legendre Basis and Moment Integrals

This module develops the shifted Legendre polynomial basis `phi n` on `[0, 1]` normalized by
`phi n 0 = 1`, together with its derivatives, antiderivatives, orthogonality relations, finite
moment expansions, coupling tensors `coeffA`, `coeffB`, `coeffGamma`, integration-by-parts
identities, concrete low-order evaluations, and parity-vanishing properties.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2511_23153

open MeasureTheory intervalIntegral Polynomial Quadrature
open scoped BigOperators

public section

noncomputable section

/-! ### Shifted Legendre basis, derivative, and antiderivative -/

/-- The `n`-th shifted Legendre basis polynomial evaluated on `ℝ`, normalized by `phi n 0 = 1`. -/
def phi (n : ℕ) (ζ : ℝ) : ℝ :=
  (shiftedLegendreReal n).eval ζ

/-- Function-level definitional equation for `phi`. -/
theorem phi_def (n : ℕ) : phi n = fun ζ ↦ (shiftedLegendreReal n).eval ζ := by rfl

/-- Evaluation formula for `phi`. -/
theorem phi_apply (n : ℕ) (ζ : ℝ) : phi n ζ = (shiftedLegendreReal n).eval ζ := by rfl

/-- The derivative of the `n`-th shifted Legendre basis polynomial `phi n`. -/
def phiDeriv (n : ℕ) (ζ : ℝ) : ℝ :=
  (shiftedLegendreReal n).derivative.eval ζ

/-- Function-level definitional equation for `phiDeriv`. -/
theorem phiDeriv_def (n : ℕ) :
    phiDeriv n = fun ζ ↦ (shiftedLegendreReal n).derivative.eval ζ := by rfl

/-- Evaluation formula for `phiDeriv`. -/
theorem phiDeriv_apply (n : ℕ) (ζ : ℝ) :
    phiDeriv n ζ = (shiftedLegendreReal n).derivative.eval ζ := by rfl

/-- The antiderivative of the `n`-th shifted Legendre basis polynomial normalized at `0`. -/
def phiAntideriv (n : ℕ) (ζ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..ζ, phi n τ

/-- Function-level definitional equation for `phiAntideriv`. -/
theorem phiAntideriv_def (n : ℕ) :
    phiAntideriv n = fun ζ ↦ ∫ τ in (0 : ℝ)..ζ, phi n τ := by rfl

/-- Evaluation formula for `phiAntideriv`. -/
theorem phiAntideriv_apply (n : ℕ) (ζ : ℝ) :
    phiAntideriv n ζ = ∫ τ in (0 : ℝ)..ζ, phi n τ := by rfl

/-- Continuity of the shifted Legendre basis function `phi n`. -/
theorem continuous_phi (n : ℕ) : Continuous (phi n) :=
  (shiftedLegendreReal n).continuous

/-- Continuity of the derivative `phiDeriv n`. -/
theorem continuous_phiDeriv (n : ℕ) : Continuous (phiDeriv n) :=
  (shiftedLegendreReal n).derivative.continuous

/-- Derivative relation `d/dζ (phi n ζ) = phiDeriv n ζ`. -/
theorem hasDerivAt_phi (n : ℕ) (ζ : ℝ) : HasDerivAt (phi n) (phiDeriv n ζ) ζ :=
  (shiftedLegendreReal n).hasDerivAt ζ

/-- Derivative relation `d/dζ (phiAntideriv n ζ) = phi n ζ`. -/
theorem hasDerivAt_phiAntideriv (n : ℕ) (ζ : ℝ) : HasDerivAt (phiAntideriv n) (phi n ζ) ζ :=
  integral_hasDerivAt_right ((continuous_phi n).intervalIntegrable 0 ζ)
    ((continuous_phi n).stronglyMeasurableAtFilter volume (nhds ζ))
    (continuous_phi n).continuousAt

/-- Continuity of the antiderivative `phiAntideriv n`. -/
theorem continuous_phiAntideriv (n : ℕ) : Continuous (phiAntideriv n) :=
  continuous_iff_continuousAt.mpr fun ζ ↦ (hasDerivAt_phiAntideriv n ζ).continuousAt

/-- The antiderivative `phiAntideriv n` vanishes at `0`. -/
@[simp]
theorem phiAntideriv_zero (n : ℕ) : phiAntideriv n 0 = 0 := by
  rw [phiAntideriv_apply, integral_same]

private theorem phi_eq_aeval (n : ℕ) (ζ : ℝ) :
    phi n ζ = Polynomial.aeval ζ (Polynomial.shiftedLegendre n) := by
  rw [phi_apply, shiftedLegendreReal_def, Polynomial.eval_map, Polynomial.aeval_def]
  rfl

/-- Explicit formula for the zeroth shifted Legendre basis polynomial. -/
theorem phi_zero (ζ : ℝ) : phi 0 ζ = 1 := by
  rw [phi_apply, Polynomial.eval_eq_sum_range, natDegree_shiftedLegendreReal,
    shiftedLegendreReal_def]
  simp

/-- Explicit formula for the first shifted Legendre basis polynomial. -/
theorem phi_one (ζ : ℝ) : phi 1 ζ = 1 - 2 * ζ := by
  rw [phi_apply, Polynomial.eval_eq_sum_range, natDegree_shiftedLegendreReal,
    shiftedLegendreReal_def]
  simp [Finset.sum_range_succ, Polynomial.coeff_shiftedLegendre]
  ring

/-- Explicit formula for the second shifted Legendre basis polynomial. -/
theorem phi_two (ζ : ℝ) : phi 2 ζ = 1 - 6 * ζ + 6 * ζ ^ 2 := by
  rw [phi_apply, Polynomial.eval_eq_sum_range, natDegree_shiftedLegendreReal,
    shiftedLegendreReal_def]
  simp [Finset.sum_range_succ, Polynomial.coeff_shiftedLegendre]
  norm_num [Nat.choose]
  ring

/-- Explicit formula for the third shifted Legendre basis polynomial. -/
theorem phi_three (ζ : ℝ) : phi 3 ζ = 1 - 12 * ζ + 30 * ζ ^ 2 - 20 * ζ ^ 3 := by
  rw [phi_apply, Polynomial.eval_eq_sum_range, natDegree_shiftedLegendreReal,
    shiftedLegendreReal_def]
  simp [Finset.sum_range_succ, Polynomial.coeff_shiftedLegendre]
  norm_num [Nat.choose]
  ring

/-- Normalization of the shifted Legendre basis at the left endpoint `ζ = 0`. -/
@[simp]
theorem phi_eval_zero (n : ℕ) : phi n 0 = 1 := by
  rw [phi_apply, shiftedLegendreReal_def, Polynomial.eval_map, Polynomial.eval₂_at_zero,
    Polynomial.coeff_shiftedLegendre]
  simp

/-- Reflection symmetry of `phi n` about `ζ = 1 / 2`. -/
theorem phi_one_sub (n : ℕ) (ζ : ℝ) : phi n (1 - ζ) = (-1 : ℝ) ^ n * phi n ζ := by
  rw [phi_eq_aeval, phi_eq_aeval]
  have h := Polynomial.shiftedLegendre_eval_symm n (1 - ζ)
  simpa [sub_sub_cancel] using h

/-- Value of the shifted Legendre basis at the right endpoint `ζ = 1`. -/
@[simp]
theorem phi_eval_one (n : ℕ) : phi n 1 = (-1 : ℝ) ^ n := by
  have h := phi_one_sub n 0
  simpa [phi_eval_zero] using h

/-- Relation between `Polynomial.shiftedLegendreOrthonormal` and `phi`. -/
theorem shiftedLegendreOrthonormal_eq_phi (n : ℕ) (ζ : ℝ) :
    Polynomial.shiftedLegendreOrthonormal n ζ =
      (-1 : ℝ) ^ n * Real.sqrt (2 * (n : ℝ) + 1) * phi n ζ := by
  rw [Polynomial.shiftedLegendreOrthonormal_apply,
    Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two, phi_eq_aeval]
  have harg : (2 * ζ - 1 + 1) / 2 = ζ := by ring
  rw [harg]
  ring

/-- Orthogonality of the shifted Legendre basis `phi` on `[0, 1]`. -/
theorem integral_phi_mul_phi (i j : ℕ) :
    ∫ ζ in (0 : ℝ)..1, phi i ζ * phi j ζ =
      if i = j then 1 / (2 * (i : ℝ) + 1) else 0 := by
  have hnorm := Polynomial.integral_shiftedLegendreOrthonormal_mul i j
  have hrew :
      (fun ζ ↦ Polynomial.shiftedLegendreOrthonormal i ζ *
        Polynomial.shiftedLegendreOrthonormal j ζ) =
      fun ζ ↦ ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j *
        (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1))) *
        (phi i ζ * phi j ζ) := by
    funext ζ
    rw [shiftedLegendreOrthonormal_eq_phi, shiftedLegendreOrthonormal_eq_phi]
    ring
  rw [hrew, intervalIntegral.integral_const_mul] at hnorm
  have hpos_i : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
  have hpos_j : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at hnorm ⊢
    have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i *
        (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1)) = 2 * (i : ℝ) + 1 := by
      rw [Real.mul_self_sqrt hpos_i.le, ← mul_pow]
      norm_num
    rw [hsq] at hnorm
    have hne : (2 * (i : ℝ) + 1) ≠ 0 := hpos_i.ne'
    rw [eq_div_iff hne]
    linarith
  · simp only [hij, ↓reduceIte] at hnorm ⊢
    have hcoeff_ne :
        (-1 : ℝ) ^ i * (-1 : ℝ) ^ j *
          (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
      · exact pow_ne_zero i (by norm_num)
      · exact pow_ne_zero j (by norm_num)
      · exact (Real.sqrt_pos.mpr hpos_i).ne'
      · exact (Real.sqrt_pos.mpr hpos_j).ne'
    exact (mul_eq_zero.mp hnorm).resolve_left hcoeff_ne

/-- Integral of a single shifted Legendre basis polynomial over `[0, 1]`. -/
theorem integral_phi (i : ℕ) :
    ∫ ζ in (0 : ℝ)..1, phi i ζ = if i = 0 then 1 else 0 := by
  have h := integral_phi_mul_phi i 0
  have hfun : (fun ζ ↦ phi i ζ * phi 0 ζ) = fun ζ ↦ phi i ζ := by
    funext ζ
    rw [phi_zero, mul_one]
  rw [hfun] at h
  by_cases hi : i = 0
  · subst hi
    simpa using h
  · simpa [hi] using h

/-- For `n ≥ 1`, the antiderivative `phiAntideriv n` vanishes at `ζ = 1`. -/
theorem phiAntideriv_one {n : ℕ} (hn : 1 ≤ n) : phiAntideriv n 1 = 0 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [phiAntideriv_apply, integral_phi]
  simp [hn0]

/-- Reflection symmetry of `phiDeriv n` about `ζ = 1 / 2`. -/
theorem phiDeriv_one_sub (n : ℕ) (ζ : ℝ) :
    phiDeriv n (1 - ζ) = (-1 : ℝ) ^ (n + 1) * phiDeriv n ζ := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ζ := by
    simpa using (hasDerivAt_const ζ (1 : ℝ)).fun_sub (hasDerivAt_id' ζ)
  have h1 : HasDerivAt (fun t ↦ phi n (1 - t)) (-phiDeriv n (1 - ζ)) ζ := by
    have hcomp := (hasDerivAt_phi n (1 - ζ)).comp ζ hsub
    convert hcomp using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun t ↦ (-1 : ℝ) ^ n * phi n t) ((-1 : ℝ) ^ n * phiDeriv n ζ) ζ :=
    (hasDerivAt_phi n ζ).const_mul ((-1 : ℝ) ^ n)
  have heq : (fun t ↦ phi n (1 - t)) = fun t ↦ (-1 : ℝ) ^ n * phi n t := by
    funext t
    exact phi_one_sub n t
  rw [heq] at h1
  have hd := h1.unique h2
  calc
    phiDeriv n (1 - ζ) = -((-1 : ℝ) ^ n * phiDeriv n ζ) := by linarith
    _ = (-1 : ℝ) ^ (n + 1) * phiDeriv n ζ := by rw [pow_succ]; ring

/-- Reflection symmetry of `phiAntideriv n` about `ζ = 1 / 2` for `n ≥ 1`. -/
theorem phiAntideriv_one_sub {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) :
    phiAntideriv n (1 - ζ) = (-1 : ℝ) ^ (n + 1) * phiAntideriv n ζ := by
  let g : ℝ → ℝ := fun t ↦ phiAntideriv n (1 - t) - (-1 : ℝ) ^ (n + 1) * phiAntideriv n t
  have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hsub1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun s ↦ phiAntideriv n (1 - s)) (-phi n (1 - t)) t := by
      have hcomp := (hasDerivAt_phiAntideriv n (1 - t)).comp t hsub1
      convert hcomp using 1
      · rfl
      · ring
    have h2 : HasDerivAt (fun s ↦ (-1 : ℝ) ^ (n + 1) * phiAntideriv n s)
        ((-1 : ℝ) ^ (n + 1) * phi n t) t :=
      (hasDerivAt_phiAntideriv n t).const_mul ((-1 : ℝ) ^ (n + 1))
    have hsub := h1.fun_sub h2
    have hzero : -phi n (1 - t) - (-1 : ℝ) ^ (n + 1) * phi n t = 0 := by
      rw [phi_one_sub, pow_succ]
      ring
    simpa [g, hzero] using hsub
  have hconst : g ζ = g 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv) ζ 0
  have hg0 : g 0 = 0 := by
    simp [g, phiAntideriv_one hn]
  have hgζ : g ζ = 0 := hconst.trans hg0
  linarith [show phiAntideriv n (1 - ζ) - (-1 : ℝ) ^ (n + 1) * phiAntideriv n ζ = 0 from hgζ]

/-! ### Polynomial moment expansions and coupling tensors -/

private theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun ζ ↦ ∑ i ∈ s, f i ζ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun ζ ↦ ∑ i ∈ insert a s, f i ζ) = fun ζ ↦ f a ζ + ∑ i ∈ s, f i ζ := by
      funext ζ; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun ζ ↦ ∑ i ∈ s, f i ζ) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hfun : (fun ζ ↦ ∑ i ∈ insert k s, f i ζ) = fun ζ ↦ f k ζ + ∑ i ∈ s, f i ζ := by
      funext ζ; exact Finset.sum_insert hk
    rw [hfun]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ ζ in a..b, ∑ i ∈ s, f i ζ = ∑ i ∈ s, ∫ ζ in a..b, f i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hfun : (fun ζ ↦ ∑ i ∈ insert k s, f i ζ) = fun ζ ↦ f k ζ + ∑ i ∈ s, f i ζ := by
      funext ζ; exact Finset.sum_insert hk
    have hsum_int := intervalIntegrable_finset_sum' s fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum_int,
      Finset.sum_insert hk, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The `M`-th order Legendre vertical profile expansion with mean `w_m` and moments `ψ`. -/
def momentExpansion (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) (ζ : ℝ) : ℝ :=
  w_m + ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * phi ℓ ζ

/-- Function-level definitional equation for `momentExpansion`. -/
theorem momentExpansion_def (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) :
    momentExpansion M w_m ψ = fun ζ ↦ w_m + ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * phi ℓ ζ := by rfl

/-- Evaluation formula for `momentExpansion`. -/
theorem momentExpansion_apply (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) (ζ : ℝ) :
    momentExpansion M w_m ψ ζ = w_m + ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * phi ℓ ζ := by rfl

/-- Continuity of `momentExpansion M w_m ψ`. -/
theorem continuous_momentExpansion (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) :
    Continuous (momentExpansion M w_m ψ) := by
  rw [momentExpansion_def]
  refine continuous_const.add (continuous_finset_sum' _ fun ℓ _ ↦ ?_)
  exact continuous_const.mul (continuous_phi ℓ)

/-- Depth average of a moment expansion recovers its mean value `w_m`. -/
theorem integral_momentExpansion (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) :
    ∫ ζ in (0 : ℝ)..1, momentExpansion M w_m ψ ζ = w_m := by
  have hint_sum : IntervalIntegrable (fun ζ ↦ ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * phi ℓ ζ) volume 0 1 :=
    (continuous_finset_sum' _ fun ℓ _ ↦ continuous_const.mul (continuous_phi ℓ)).intervalIntegrable
      0 1
  simp_rw [momentExpansion_apply]
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_sum,
    intervalIntegral.integral_const, intervalIntegral_finset_sum']
  · have hsum : ∑ ℓ ∈ Finset.Icc 1 M, ∫ ζ in (0 : ℝ)..1, ψ ℓ * phi ℓ ζ = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hℓ0 : ℓ ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hℓ).1
      rw [intervalIntegral.integral_const_mul, integral_phi]
      simp [hℓ0]
    rw [hsum]
    norm_num
  · intro ℓ _
    exact (continuous_const.mul (continuous_phi ℓ)).intervalIntegrable 0 1

/-- Projecting a moment expansion against `phi i` extracts the `i`-th moment coefficient. -/
theorem integral_phi_mul_momentExpansion (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) {i : ℕ}
    (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    ∫ ζ in (0 : ℝ)..1, phi i ζ * momentExpansion M w_m ψ ζ = ψ i / (2 * (i : ℝ) + 1) := by
  have hi0 : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi1
  have hfun : (fun ζ ↦ phi i ζ * momentExpansion M w_m ψ ζ) =
      fun ζ ↦ w_m * phi i ζ + ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * (phi i ζ * phi ℓ ζ) := by
    funext ζ
    rw [momentExpansion_apply, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, integral_phi]
    simp only [hi0, ↓reduceIte, mul_zero, zero_add]
    rw [intervalIntegral_finset_sum']
    · have hterm : ∀ ℓ ∈ Finset.Icc 1 M,
          ∫ ζ in (0 : ℝ)..1, ψ ℓ * (phi i ζ * phi ℓ ζ) =
            if ℓ = i then ψ i / (2 * (i : ℝ) + 1) else 0 := by
        intro ℓ _
        rw [intervalIntegral.integral_const_mul, integral_phi_mul_phi]
        by_cases h : ℓ = i
        · subst h
          simp [div_eq_mul_inv]
        · have hne : i ≠ ℓ := fun heq ↦ h heq.symm
          simp [h, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 M) i]
      simp [Finset.mem_Icc.mpr ⟨hi1, hiM⟩]
    · intro ℓ _
      exact (continuous_const.mul ((continuous_phi i).mul (continuous_phi ℓ))).intervalIntegrable
        0 1
  · exact (continuous_const.mul (continuous_phi i)).intervalIntegrable 0 1
  · exact (continuous_finset_sum' _ fun ℓ _ ↦
      continuous_const.mul ((continuous_phi i).mul (continuous_phi ℓ))).intervalIntegrable 0 1

/-- Depth average of a product of two moment expansions. -/
theorem integral_momentExpansion_mul (M : ℕ) (u_m v_m : ℝ) (α β : ℕ → ℝ) :
    ∫ ζ in (0 : ℝ)..1, momentExpansion M u_m α ζ * momentExpansion M v_m β ζ =
      u_m * v_m + ∑ ℓ ∈ Finset.Icc 1 M, α ℓ * β ℓ / (2 * (ℓ : ℝ) + 1) := by
  have hfun : (fun ζ ↦ momentExpansion M u_m α ζ * momentExpansion M v_m β ζ) =
      fun ζ ↦ u_m * momentExpansion M v_m β ζ +
        ∑ ℓ ∈ Finset.Icc 1 M, α ℓ * (phi ℓ ζ * momentExpansion M v_m β ζ) := by
    funext ζ
    rw [momentExpansion_apply M u_m α ζ, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, integral_momentExpansion,
      intervalIntegral_finset_sum']
    · congr 1
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ' := Finset.mem_Icc.mp hℓ
      rw [intervalIntegral.integral_const_mul,
        integral_phi_mul_momentExpansion M v_m β hℓ'.1 hℓ'.2]
      ring
    · intro ℓ _
      exact (continuous_const.mul
        ((continuous_phi ℓ).mul (continuous_momentExpansion M v_m β))).intervalIntegrable 0 1
  · exact (continuous_const.mul (continuous_momentExpansion M v_m β)).intervalIntegrable 0 1
  · exact (continuous_finset_sum' _ fun ℓ _ ↦ continuous_const.mul
      ((continuous_phi ℓ).mul (continuous_momentExpansion M v_m β))).intervalIntegrable 0 1

/-- Triple-product flux coupling coefficient `A_{i ℓ n}` for the shifted Legendre basis. -/
def coeffA (i ℓ n : ℕ) : ℝ :=
  (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ * phi ℓ ζ * phi n ζ

/-- Definitional equation for `coeffA`. -/
theorem coeffA_def (i ℓ n : ℕ) :
    coeffA i ℓ n = (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phi i ζ * phi ℓ ζ * phi n ζ := by rfl

/-- Vertical coupling coefficient `B_{i ℓ n}` involving derivative and antiderivative factors. -/
def coeffB (i ℓ n : ℕ) : ℝ :=
  (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phiDeriv i ζ * phiAntideriv ℓ ζ * phi n ζ

/-- Definitional equation for `coeffB`. -/
theorem coeffB_def (i ℓ n : ℕ) :
    coeffB i ℓ n =
      (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, phiDeriv i ζ * phiAntideriv ℓ ζ * phi n ζ := by rfl

/-- Magnetic divergence coupling coefficient `Γ_{i ℓ}` for the shifted Legendre basis. -/
def coeffGamma (i ℓ : ℕ) : ℝ :=
  (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, ζ * phi i ζ * phiDeriv ℓ ζ

/-- Definitional equation for `coeffGamma`. -/
theorem coeffGamma_def (i ℓ : ℕ) :
    coeffGamma i ℓ = (2 * (i : ℝ) + 1) * ∫ ζ in (0 : ℝ)..1, ζ * phi i ζ * phiDeriv ℓ ζ := by rfl

/-- Projection of a product of two moment expansions against `phi i`. -/
theorem integral_phi_mul_momentExpansion_mul (M : ℕ) (u_m v_m : ℝ) (α β : ℕ → ℝ) {i : ℕ}
    (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    ∫ ζ in (0 : ℝ)..1, phi i ζ * momentExpansion M u_m α ζ * momentExpansion M v_m β ζ =
      (1 / (2 * (i : ℝ) + 1)) * (u_m * β i + v_m * α i +
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffA i ℓ n * α ℓ * β n) := by
  have hi0 : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi1
  have hpos : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
  have hne : (2 * (i : ℝ) + 1) ≠ 0 := hpos.ne'
  have hfun :
      (fun ζ ↦ phi i ζ * momentExpansion M u_m α ζ * momentExpansion M v_m β ζ) =
      fun ζ ↦
        (u_m * v_m * phi i ζ + u_m * (phi i ζ * ∑ n ∈ Finset.Icc 1 M, β n * phi n ζ)) +
        (v_m * (phi i ζ * ∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ) +
          ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
            (α ℓ * β n) * (phi i ζ * phi ℓ ζ * phi n ζ)) := by
    funext ζ
    simp only [momentExpansion_apply]
    have hmul :
        (∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ) * (∑ n ∈ Finset.Icc 1 M, β n * phi n ζ) =
          ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
            (α ℓ * β n) * (phi ℓ ζ * phi n ζ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hdist :
        phi i ζ * ((∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ) *
          (∑ n ∈ Finset.Icc 1 M, β n * phi n ζ)) =
          ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
            (α ℓ * β n) * (phi i ζ * phi ℓ ζ * phi n ζ) := by
      rw [hmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    calc
      phi i ζ * (u_m + ∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ) *
          (v_m + ∑ n ∈ Finset.Icc 1 M, β n * phi n ζ)
        = u_m * v_m * phi i ζ + u_m * (phi i ζ * ∑ n ∈ Finset.Icc 1 M, β n * phi n ζ) +
            v_m * (phi i ζ * ∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ) +
            phi i ζ * ((∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ) *
              (∑ n ∈ Finset.Icc 1 M, β n * phi n ζ)) := by ring
      _ = (u_m * v_m * phi i ζ + u_m * (phi i ζ * ∑ n ∈ Finset.Icc 1 M, β n * phi n ζ)) +
            (v_m * (phi i ζ * ∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ) +
              ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
                (α ℓ * β n) * (phi i ζ * phi ℓ ζ * phi n ζ)) := by
          rw [hdist]
          ring
  have hcont1 : Continuous (fun ζ ↦ u_m * v_m * phi i ζ) :=
    continuous_const.mul (continuous_phi i)
  have hcont2 : Continuous (fun ζ ↦ u_m * (phi i ζ * ∑ n ∈ Finset.Icc 1 M, β n * phi n ζ)) :=
    continuous_const.mul ((continuous_phi i).mul
      (continuous_finset_sum' _ fun n _ ↦ continuous_const.mul (continuous_phi n)))
  have hcont3 : Continuous (fun ζ ↦ v_m * (phi i ζ * ∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ)) :=
    continuous_const.mul ((continuous_phi i).mul
      (continuous_finset_sum' _ fun ℓ _ ↦ continuous_const.mul (continuous_phi ℓ)))
  have hcont4 : Continuous (fun ζ ↦ ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
      (α ℓ * β n) * (phi i ζ * phi ℓ ζ * phi n ζ)) :=
    continuous_finset_sum' _ fun ℓ _ ↦ continuous_finset_sum' _ fun n _ ↦
      continuous_const.mul (((continuous_phi i).mul (continuous_phi ℓ)).mul (continuous_phi n))
  have hint1 : ∫ ζ in (0 : ℝ)..1, u_m * v_m * phi i ζ = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_phi]
    simp [hi0]
  have hint_lin : ∀ c : ℝ, ∀ γ : ℕ → ℝ,
      ∫ ζ in (0 : ℝ)..1, c * (phi i ζ * ∑ n ∈ Finset.Icc 1 M, γ n * phi n ζ) =
        c * γ i / (2 * (i : ℝ) + 1) := by
    intro c γ
    have hproj := integral_phi_mul_momentExpansion M 0 γ hi1 hiM
    have hzero : (fun ζ ↦ phi i ζ * momentExpansion M 0 γ ζ) =
        fun ζ ↦ phi i ζ * ∑ n ∈ Finset.Icc 1 M, γ n * phi n ζ := by
      funext ζ
      simp [momentExpansion_apply]
    rw [hzero] at hproj
    rw [intervalIntegral.integral_const_mul, hproj]
    ring
  have hint4 :
      ∫ ζ in (0 : ℝ)..1, ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
        (α ℓ * β n) * (phi i ζ * phi ℓ ζ * phi n ζ) =
      (1 / (2 * (i : ℝ) + 1)) *
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffA i ℓ n * α ℓ * β n := by
    rw [intervalIntegral_finset_sum']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [intervalIntegral_finset_sum']
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, coeffA_def]
        field_simp [hne]
      · intro n _
        exact (continuous_const.mul
          (((continuous_phi i).mul (continuous_phi ℓ)).mul (continuous_phi n))).intervalIntegrable
          0 1
    · intro ℓ _
      exact (continuous_finset_sum' _ fun n _ ↦ continuous_const.mul
        (((continuous_phi i).mul (continuous_phi ℓ)).mul (continuous_phi n))).intervalIntegrable
        0 1
  have hint12 : IntervalIntegrable
      (fun ζ ↦ u_m * v_m * phi i ζ + u_m * (phi i ζ * ∑ n ∈ Finset.Icc 1 M, β n * phi n ζ))
      volume 0 1 := (hcont1.add hcont2).intervalIntegrable 0 1
  have hint34 : IntervalIntegrable
      (fun ζ ↦ v_m * (phi i ζ * ∑ ℓ ∈ Finset.Icc 1 M, α ℓ * phi ℓ ζ) +
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          (α ℓ * β n) * (phi i ζ * phi ℓ ζ * phi n ζ))
      volume 0 1 := (hcont3.add hcont4).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_add hint12 hint34,
    intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1),
    intervalIntegral.integral_add (hcont3.intervalIntegrable 0 1) (hcont4.intervalIntegrable 0 1),
    hint1, hint_lin u_m β, hint_lin v_m α, hint4]
  field_simp [hne]
  ring

/-! ### Integration-by-parts identities and Appendix B counterexample -/

/-- Integration-by-parts orthogonality between `phiDeriv i` and `phiAntideriv n`. -/
theorem integral_phiDeriv_mul_phiAntideriv (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ζ in (0 : ℝ)..1, phiDeriv i ζ * phiAntideriv n ζ =
      if i = n then -(1 / (2 * (i : ℝ) + 1)) else 0 := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := phiAntideriv n) (v := phi i) (u' := phi n) (v' := phiDeriv i)
    (fun ζ _ ↦ hasDerivAt_phiAntideriv n ζ)
    (fun ζ _ ↦ hasDerivAt_phi i ζ)
    ((continuous_phi n).intervalIntegrable 0 1)
    ((continuous_phiDeriv i).intervalIntegrable 0 1)
  have hcomm1 : (fun ζ ↦ phiDeriv i ζ * phiAntideriv n ζ) =
      fun ζ ↦ phiAntideriv n ζ * phiDeriv i ζ := by
    funext ζ; ring
  have hcomm2 : (fun ζ ↦ phi n ζ * phi i ζ) = fun ζ ↦ phi i ζ * phi n ζ := by
    funext ζ; ring
  rw [hcomm1, hibp, hcomm2, phiAntideriv_one hn, phiAntideriv_zero, integral_phi_mul_phi]
  split_ifs <;> ring

/-- Integration-by-parts identity `∫_0^1 ζ φ_i'(ζ) dζ = φ_i(1)` for `i ≥ 1`. -/
theorem integral_id_mul_phiDeriv {i : ℕ} (hi : 1 ≤ i) :
    ∫ ζ in (0 : ℝ)..1, ζ * phiDeriv i ζ = phi i 1 := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun ζ : ℝ ↦ ζ) (v := phi i) (u' := fun _ : ℝ ↦ (1 : ℝ)) (v' := phiDeriv i)
    (fun ζ _ ↦ hasDerivAt_id ζ)
    (fun ζ _ ↦ hasDerivAt_phi i ζ)
    intervalIntegrable_const
    ((continuous_phiDeriv i).intervalIntegrable 0 1)
  have hi0 : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi
  simpa [integral_phi, hi0] using hibp

/-- Repaired integration-by-parts identity for `∫_0^1 ζ φ_i'(ζ) φ_n(ζ) dζ` with Kronecker delta. -/
theorem integral_id_mul_phiDeriv_mul_phi (i n : ℕ) :
    ∫ ζ in (0 : ℝ)..1, ζ * phiDeriv i ζ * phi n ζ =
      phi i 1 * phi n 1 - (if i = n then 1 / (2 * (i : ℝ) + 1) else 0) -
        coeffGamma i n / (2 * (i : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
  have hne : (2 * (i : ℝ) + 1) ≠ 0 := hpos.ne'
  have hu : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t * phi n t) (1 * phi n ζ + ζ * phiDeriv n ζ) ζ :=
    fun ζ _ ↦ (hasDerivAt_id ζ).mul (hasDerivAt_phi n ζ)
  have hu' : IntervalIntegrable (fun ζ ↦ 1 * phi n ζ + ζ * phiDeriv n ζ) volume 0 1 :=
    ((continuous_const.mul (continuous_phi n)).add
      (continuous_id.mul (continuous_phiDeriv n))).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun ζ : ℝ ↦ ζ * phi n ζ) (v := phi i)
    (u' := fun ζ : ℝ ↦ 1 * phi n ζ + ζ * phiDeriv n ζ) (v' := phiDeriv i)
    hu
    (fun ζ _ ↦ hasDerivAt_phi i ζ)
    hu'
    ((continuous_phiDeriv i).intervalIntegrable 0 1)
  have hlhs : (fun ζ ↦ ζ * phiDeriv i ζ * phi n ζ) =
      fun ζ ↦ (ζ * phi n ζ) * phiDeriv i ζ := by
    funext ζ; ring
  have hrhs : (fun ζ ↦ (1 * phi n ζ + ζ * phiDeriv n ζ) * phi i ζ) =
      fun ζ ↦ phi i ζ * phi n ζ + ζ * phi i ζ * phiDeriv n ζ := by
    funext ζ; ring
  have hint_a : IntervalIntegrable (fun ζ ↦ phi i ζ * phi n ζ) volume 0 1 :=
    ((continuous_phi i).mul (continuous_phi n)).intervalIntegrable 0 1
  have hint_b : IntervalIntegrable (fun ζ ↦ ζ * phi i ζ * phiDeriv n ζ) volume 0 1 :=
    ((continuous_id.mul (continuous_phi i)).mul (continuous_phiDeriv n)).intervalIntegrable 0 1
  rw [hlhs, hibp, hrhs, intervalIntegral.integral_add hint_a hint_b,
    integral_phi_mul_phi, coeffGamma_def]
  field_simp [hne]
  ring

/-- Counterexample showing that omitting the Kronecker delta in the identity for
`∫_0^1 ζ φ_i'(ζ) φ_n(ζ) dζ` fails at `(i, n) = (1, 2)`. -/
theorem counterexample_appendixB_missing_kronecker :
    ∫ ζ in (0 : ℝ)..1, ζ * phiDeriv 1 ζ * phi 2 ζ ≠
      phi 1 1 * phi 2 1 - 1 / (2 * (1 : ℝ) + 1) - coeffGamma 1 2 / (2 * (1 : ℝ) + 1) := by
  rw [integral_id_mul_phiDeriv_mul_phi]
  norm_num

/-! ### Parity vanishing and concrete low-order evaluations -/

private theorem integral_eq_zero_of_anti_symm {f : ℝ → ℝ}
    (hsym : ∀ ζ : ℝ, f (1 - ζ) = -f ζ) :
    ∫ ζ in (0 : ℝ)..1, f ζ = 0 := by
  have hneg : ∫ ζ in (0 : ℝ)..1, f (1 - ζ) = -(∫ ζ in (0 : ℝ)..1, f ζ) := by
    simp_rw [hsym]
    exact intervalIntegral.integral_neg
  have heq : ∫ ζ in (0 : ℝ)..1, f (1 - ζ) = ∫ ζ in (0 : ℝ)..1, f ζ := by
    simp [intervalIntegral.integral_comp_sub_left]
  linarith

/-- Parity vanishing of `coeffA i ℓ n` when `i` is odd and `ℓ`, `n` are even. -/
theorem coeffA_eq_zero_of_odd_even_even {i ℓ n : ℕ}
    (hi : Odd i) (hℓ : Even ℓ) (hn : Even n) : coeffA i ℓ n = 0 := by
  rw [coeffA_def]
  have hint : ∫ ζ in (0 : ℝ)..1, phi i ζ * phi ℓ ζ * phi n ζ = 0 := by
    refine integral_eq_zero_of_anti_symm fun ζ ↦ ?_
    rw [phi_one_sub, phi_one_sub, phi_one_sub,
      hi.neg_one_pow, hℓ.neg_one_pow, hn.neg_one_pow]
    ring
  rw [hint, mul_zero]

/-- Parity vanishing of `coeffB i ℓ n` when `i` is odd, `ℓ ≥ 1` is even, and `n` is even. -/
theorem coeffB_eq_zero_of_odd_even_even {i ℓ n : ℕ}
    (hi : Odd i) (hℓ : Even ℓ) (hℓ1 : 1 ≤ ℓ) (hn : Even n) : coeffB i ℓ n = 0 := by
  rw [coeffB_def]
  have hi_succ : Even (i + 1) := hi.add_one
  have hℓ_succ : Odd (ℓ + 1) := hℓ.add_one
  have hint : ∫ ζ in (0 : ℝ)..1, phiDeriv i ζ * phiAntideriv ℓ ζ * phi n ζ = 0 := by
    refine integral_eq_zero_of_anti_symm fun ζ ↦ ?_
    rw [phiDeriv_one_sub, phiAntideriv_one_sub hℓ1, phi_one_sub,
      hi_succ.neg_one_pow, hℓ_succ.neg_one_pow, hn.neg_one_pow]
    ring
  rw [hint, mul_zero]

private theorem phiDeriv_one (ζ : ℝ) : phiDeriv 1 ζ = -2 := by
  have h1 : HasDerivAt (phi 1) (phiDeriv 1 ζ) ζ := hasDerivAt_phi 1 ζ
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) ζ := by
    simpa using (hasDerivAt_const ζ (1 : ℝ)).fun_sub ((hasDerivAt_id ζ).const_mul (2 : ℝ))
  have heq : phi 1 = fun t : ℝ ↦ 1 - 2 * t := funext phi_one
  rw [heq] at h1
  exact h1.unique h2

private theorem phiAntideriv_one_poly (ζ : ℝ) : phiAntideriv 1 ζ = ζ - ζ ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) ζ, HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (phi 1 t) t := by
    intro t _
    rw [phi_one]
    have hd := (hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)
    convert hd using 1
    norm_num
  rw [phiAntideriv_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_phi 1).intervalIntegrable 0 ζ)]
  ring

private theorem phiAntideriv_two_poly (ζ : ℝ) :
    phiAntideriv 2 ζ = ζ - 3 * ζ ^ 2 + 2 * ζ ^ 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) ζ,
      HasDerivAt (fun s : ℝ ↦ s - 3 * s ^ 2 + 2 * s ^ 3) (phi 2 t) t := by
    intro t _
    rw [phi_two]
    have hd := ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))).fun_add
      ((hasDerivAt_pow 3 t).const_mul (2 : ℝ))
    convert hd using 1
    norm_num
    ring
  rw [phiAntideriv_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_phi 2).intervalIntegrable 0 ζ)]
  ring

/-- Concrete evaluation `A_{111} = 0`. -/
theorem coeffA_111 : coeffA 1 1 1 = 0 := by
  rw [coeffA_def]
  have hint : ∫ ζ in (0 : ℝ)..1, phi 1 ζ * phi 1 ζ * phi 1 ζ = 0 := by
    refine integral_eq_zero_of_anti_symm fun ζ ↦ ?_
    rw [phi_one_sub]
    norm_num
  rw [hint, mul_zero]

/-- Concrete evaluation `B_{111} = 0`. -/
theorem coeffB_111 : coeffB 1 1 1 = 0 := by
  rw [coeffB_def]
  have hint : ∫ ζ in (0 : ℝ)..1, phiDeriv 1 ζ * phiAntideriv 1 ζ * phi 1 ζ = 0 := by
    refine integral_eq_zero_of_anti_symm fun ζ ↦ ?_
    rw [phiDeriv_one_sub, phiAntideriv_one_sub (by norm_num), phi_one_sub]
    norm_num
  rw [hint, mul_zero]

/-- Concrete evaluation `Γ_{11} = 1`. -/
theorem coeffGamma_11 : coeffGamma 1 1 = 1 := by
  rw [coeffGamma_def]
  have hderiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -s ^ 2 + (4 / 3 : ℝ) * s ^ 3) (ζ * phi 1 ζ * phiDeriv 1 ζ) ζ := by
    intro ζ _
    rw [phi_one, phiDeriv_one]
    have hd := (hasDerivAt_pow 2 ζ).fun_neg.fun_add ((hasDerivAt_pow 3 ζ).const_mul (4 / 3 : ℝ))
    convert hd using 1
    ring
  have hint : ∫ ζ in (0 : ℝ)..1, ζ * phi 1 ζ * phiDeriv 1 ζ = 1 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_id.mul (continuous_phi 1)).mul (continuous_phiDeriv 1)).intervalIntegrable
        0 1)]
    norm_num
  rw [hint]
  norm_num

/-- Concrete evaluation `B_{112} = 1 / 5`. -/
theorem coeffB_112 : coeffB 1 1 2 = 1 / 5 := by
  rw [coeffB_def]
  have hderiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun s : ℝ ↦ -s ^ 2 + (14 / 3 : ℝ) * s ^ 3 - 6 * s ^ 4 + (12 / 5 : ℝ) * s ^ 5)
        (phiDeriv 1 ζ * phiAntideriv 1 ζ * phi 2 ζ) ζ := by
    intro ζ _
    rw [phiDeriv_one, phiAntideriv_one_poly, phi_two]
    have hd := (((hasDerivAt_pow 2 ζ).fun_neg.fun_add
      ((hasDerivAt_pow 3 ζ).const_mul (14 / 3 : ℝ))).fun_sub
      ((hasDerivAt_pow 4 ζ).const_mul (6 : ℝ))).fun_add
      ((hasDerivAt_pow 5 ζ).const_mul (12 / 5 : ℝ))
    convert hd using 1
    ring
  have hint : ∫ ζ in (0 : ℝ)..1, phiDeriv 1 ζ * phiAntideriv 1 ζ * phi 2 ζ = 1 / 15 := by
    have hint_int : IntervalIntegrable
        (fun ζ ↦ phiDeriv 1 ζ * phiAntideriv 1 ζ * phi 2 ζ) volume 0 1 :=
      (((continuous_phiDeriv 1).mul (continuous_phiAntideriv 1)).mul
        (continuous_phi 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
    norm_num
  rw [hint]
  norm_num

/-- Concrete evaluation `B_{121} = -(1 / 5)`. -/
theorem coeffB_121 : coeffB 1 2 1 = -(1 / 5) := by
  rw [coeffB_def]
  have hderiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun s : ℝ ↦ -s ^ 2 + (10 / 3 : ℝ) * s ^ 3 - 4 * s ^ 4 + (8 / 5 : ℝ) * s ^ 5)
        (phiDeriv 1 ζ * phiAntideriv 2 ζ * phi 1 ζ) ζ := by
    intro ζ _
    rw [phiDeriv_one, phiAntideriv_two_poly, phi_one]
    have hd := (((hasDerivAt_pow 2 ζ).fun_neg.fun_add
      ((hasDerivAt_pow 3 ζ).const_mul (10 / 3 : ℝ))).fun_sub
      ((hasDerivAt_pow 4 ζ).const_mul (4 : ℝ))).fun_add
      ((hasDerivAt_pow 5 ζ).const_mul (8 / 5 : ℝ))
    convert hd using 1
    ring
  have hint : ∫ ζ in (0 : ℝ)..1, phiDeriv 1 ζ * phiAntideriv 2 ζ * phi 1 ζ = -(1 / 15) := by
    have hint_int : IntervalIntegrable
        (fun ζ ↦ phiDeriv 1 ζ * phiAntideriv 2 ζ * phi 1 ζ) volume 0 1 :=
      (((continuous_phiDeriv 1).mul (continuous_phiAntideriv 2)).mul
        (continuous_phi 1)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
    norm_num
  rw [hint]
  norm_num

/-- The vertical coupling coefficients `B_{112}` and `B_{121}` are distinct. -/
theorem coeffB_112_ne_coeffB_121 : coeffB 1 1 2 ≠ coeffB 1 2 1 := by
  rw [coeffB_112, coeffB_121]
  norm_num

end

end

end Papers.arxiv_2511_23153
