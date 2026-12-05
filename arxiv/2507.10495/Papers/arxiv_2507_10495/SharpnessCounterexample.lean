module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On bow-up
   conditions for systems of higher order differential inequalities", arXiv:2507.10495,
   https://arxiv.org/abs/2507.10495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10495.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sharpness Construction for Critical Logarithmic Nonlinearities (Example 2.2)

This module formalizes the convexity of logarithmic nonlinearities `ζ ↦ ζ * (log (e + ζ)) ^ ν`
(`ν ≥ 0`) and constructs explicit non-trivial weak solutions demonstrating the sharpness of the
critical condition `ν₁ + ν₂ > m₁ + m₂` when `ν₁ + ν₂ ≤ m₁ + m₂` (Example 2.2 of A. A. Kon'kov
and A. E. Shishkov, `arXiv:2507.10495`).

## Main declarations

- `Papers.arxiv_2507_10495.isConvexNonlinearity_id_mul_log_rpow`:
  proof that `ζ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν` satisfies `IsConvexNonlinearity` for `ν ≥ 0`.
- `Papers.arxiv_2507_10495.example_2_2_sharpness`:
  construction of Carathéodory coefficients and non-trivial weak solutions for `ν₁ + ν₂ ≤ m₁ + m₂`.
- `Papers.arxiv_2507_10495.example_2_2_literal_formula_fails`:
  counterexample showing that the literal radial exponent `(m₁ - ν₁ + m₂) |x₁|` in `u₂` fails the
  first differential inequality at large `|x₁|` when `u₁(x₁) = |x₁|^{m₁} exp(exp |x₁|)`.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter

section LogarithmicNonlinearity

private lemma exp_one_add_pos {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 < Real.exp 1 + ζ := by
  linarith [Real.exp_pos 1]

private lemma one_le_log_exp_one_add {ζ : ℝ} (hζ : 0 ≤ ζ) : 1 ≤ Real.log (Real.exp 1 + ζ) := by
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + ζ) := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hζ)

private lemma one_lt_log_exp_one_add {ζ : ℝ} (hζ : 0 < ζ) : 1 < Real.log (Real.exp 1 + ζ) := by
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.exp 1 + ζ) := Real.log_lt_log (Real.exp_pos 1) (lt_add_of_pos_right _ hζ)

private lemma hasDerivAt_log_rpow_exp_one_add (ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (fun t : ℝ ↦ (Real.log (Real.exp 1 + t)) ^ ν)
      (ν * (Real.log (Real.exp 1 + ζ)) ^ (ν - 1) * (Real.exp 1 + ζ)⁻¹) ζ := by
  have hu : HasDerivAt (fun t : ℝ ↦ Real.exp 1 + t) 1 ζ := (hasDerivAt_id ζ).const_add _
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp 1 + t)) ((Real.exp 1 + ζ)⁻¹) ζ := by
    simpa using hu.log (exp_one_add_pos hζ.le).ne'
  have hlog_pos : 0 < Real.log (Real.exp 1 + ζ) := lt_trans zero_lt_one (one_lt_log_exp_one_add hζ)
  convert hlog.rpow_const (Or.inl hlog_pos.ne') using 1; ring

private lemma hasDerivAt_id_mul_log_rpow (ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (fun t : ℝ ↦ t * (Real.log (Real.exp 1 + t)) ^ ν)
      ((Real.log (Real.exp 1 + ζ)) ^ ν +
        ν * ζ * (Real.log (Real.exp 1 + ζ)) ^ (ν - 1) * (Real.exp 1 + ζ)⁻¹) ζ := by
  convert (hasDerivAt_id ζ).mul (hasDerivAt_log_rpow_exp_one_add ν hζ) using 1
  · ext t; simp [add_comm]
  · dsimp only [id_eq]; ring

private lemma hasDerivAt_id_mul_log_rpow_deriv (ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt
      (fun t : ℝ ↦ (Real.log (Real.exp 1 + t)) ^ ν +
        ν * t * (Real.log (Real.exp 1 + t)) ^ (ν - 1) * (Real.exp 1 + t)⁻¹)
      (ν * (Real.log (Real.exp 1 + ζ)) ^ (ν - 1) * (Real.exp 1 + ζ)⁻¹ +
        (ν * (Real.log (Real.exp 1 + ζ)) ^ (ν - 1) * (Real.exp 1 + ζ)⁻¹ +
          ν * ζ * ((ν - 1) * (Real.log (Real.exp 1 + ζ)) ^ (ν - 1 - 1) *
            (Real.exp 1 + ζ)⁻¹) * (Real.exp 1 + ζ)⁻¹ +
          ν * ζ * (Real.log (Real.exp 1 + ζ)) ^ (ν - 1) *
            (-1 / (Real.exp 1 + ζ) ^ 2))) ζ := by
  have hu : HasDerivAt (fun t : ℝ ↦ Real.exp 1 + t) 1 ζ := (hasDerivAt_id ζ).const_add _
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.exp 1 + t)⁻¹) (-1 / (Real.exp 1 + ζ) ^ 2) ζ := by
    convert hu.inv (exp_one_add_pos hζ.le).ne' using 1
  have hlin : HasDerivAt (fun t : ℝ ↦ ν * t) ν ζ := by simpa using (hasDerivAt_id ζ).const_mul ν
  convert (hasDerivAt_log_rpow_exp_one_add ν hζ).add
    ((hlin.mul (hasDerivAt_log_rpow_exp_one_add (ν - 1) hζ)).mul hinv) using 1
  dsimp only [Pi.mul_apply, Pi.add_apply]; ring

/-- For `ν ≥ 0`, `f(ζ) = ζ * (log (exp 1 + ζ)) ^ ν` is a convex nonlinearity on `[0, ∞)`
(Example 2.2 of `arXiv:2507.10495`). -/
theorem isConvexNonlinearity_id_mul_log_rpow (ν : ℝ) (hν : 0 ≤ ν) :
    IsConvexNonlinearity (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν) := by
  set f : ℝ → ℝ := fun ζ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν
  refine ⟨?_, ?_, ?_⟩
  · intro ζ hζ
    exact mul_nonneg hζ
      (Real.rpow_nonneg (le_trans zero_le_one (one_le_log_exp_one_add hζ)) ν)
  · intro ζ₁ hζ₁ ζ₂ hζ₂ hle
    have hlog1 : 0 ≤ Real.log (Real.exp 1 + ζ₁) :=
      le_trans zero_le_one (one_le_log_exp_one_add hζ₁)
    have hlog_le : Real.log (Real.exp 1 + ζ₁) ≤ Real.log (Real.exp 1 + ζ₂) :=
      Real.log_le_log (exp_one_add_pos hζ₁) (by linarith)
    exact mul_le_mul hle (Real.rpow_le_rpow hlog1 hlog_le hν) (Real.rpow_nonneg hlog1 ν) hζ₂
  · let g : ℝ → ℝ := fun t ↦
      (Real.log (Real.exp 1 + t)) ^ ν +
        ν * t * (Real.log (Real.exp 1 + t)) ^ (ν - 1) * (Real.exp 1 + t)⁻¹
    have hcont : ContinuousOn f (Set.Ici 0) :=
      continuousOn_id.mul (ContinuousOn.rpow_const
        ((continuous_const.add continuous_id).continuousOn.log
          (fun x hx ↦ (exp_one_add_pos hx).ne')) (fun _ _ ↦ Or.inr hν))
    have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
    have hdiff1 : DifferentiableOn ℝ f (interior (Set.Ici 0)) := by
      rw [hint]
      exact fun x hx ↦ (hasDerivAt_id_mul_log_rpow ν hx).differentiableAt.differentiableWithinAt
    have hderiv_eq : EqOn (deriv f) g (Set.Ioi 0) :=
      fun x hx ↦ (hasDerivAt_id_mul_log_rpow ν hx).deriv
    have hdiff2 : DifferentiableOn ℝ (deriv f) (interior (Set.Ici 0)) := by
      rw [hint]
      intro x hx
      have hev : deriv f =ᶠ[nhds x] g := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hderiv_eq
      exact ((hasDerivAt_id_mul_log_rpow_deriv ν hx).congr_of_eventuallyEq hev).differentiableAt
        |>.differentiableWithinAt
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont hdiff1 hdiff2 ?_
    rw [hint]
    intro x hx
    have hev : deriv f =ᶠ[nhds x] g := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hderiv_eq
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hev.deriv_eq,
      (hasDerivAt_id_mul_log_rpow_deriv ν hx).deriv]
    set L : ℝ := Real.log (Real.exp 1 + x)
    set u : ℝ := Real.exp 1 + x
    have hL1 : 1 < L := one_lt_log_exp_one_add hx
    have hL0 : 0 < L := lt_trans zero_lt_one hL1
    have hu_ne : u ≠ 0 := (exp_one_add_pos hx.le).ne'
    have hpow1 : L ^ (ν - 1) = L ^ (ν - 2) * L := by
      have : ν - 1 = (ν - 2) + 1 := by ring
      rw [this, Real.rpow_add hL0, Real.rpow_one]
    have hpow2 : L ^ (ν - 1 - 1) = L ^ (ν - 2) := by ring_nf
    have hfactor :
        ν * L ^ (ν - 1) * u⁻¹ +
          (ν * L ^ (ν - 1) * u⁻¹ +
            ν * x * ((ν - 1) * L ^ (ν - 1 - 1) * u⁻¹) * u⁻¹ +
            ν * x * L ^ (ν - 1) * (-1 / u ^ 2)) =
        (ν * L ^ (ν - 2) / u ^ 2) * ((L - 1) * x + 2 * Real.exp 1 * L + ν * x) := by
      rw [hpow1, hpow2]; dsimp [u]; field_simp [hu_ne]; ring
    rw [hfactor]
    have hpref : 0 ≤ ν * L ^ (ν - 2) / u ^ 2 :=
      div_nonneg (mul_nonneg hν (Real.rpow_nonneg hL0.le _)) (sq_nonneg u)
    have hbrack : 0 ≤ (L - 1) * x + 2 * Real.exp 1 * L + ν * x := by
      have h1 : 0 ≤ (L - 1) * x := mul_nonneg (sub_nonneg.mpr hL1.le) hx.le
      have h2 : 0 ≤ 2 * Real.exp 1 * L := by positivity
      have h3 : 0 ≤ ν * x := mul_nonneg hν hx.le
      linarith
    exact mul_nonneg hpref hbrack

end LogarithmicNonlinearity

section RadialProfileDerivatives

private noncomputable def expExpProfile (c t : ℝ) : ℝ :=
  Real.exp (c * t + Real.exp t)

private noncomputable def oneDimProfilePos (m p : ℕ) (c t : ℝ) : ℝ :=
  t ^ m * (1 + t) ^ p * expExpProfile c t

private noncomputable def oneDimProfileNeg (m p : ℕ) (c t : ℝ) : ℝ :=
  t ^ m * (1 - t) ^ p * expExpProfile c (-t)

private noncomputable def oneDimRadialWeight (m p : ℕ) (c t : ℝ) : ℝ :=
  (Real.sign t) ^ m * (|t| ^ m * (1 + |t|) ^ p * Real.exp (c * |t| + Real.exp |t|))

private lemma oneDimRadialWeight_eq_pos {m p : ℕ} {c t : ℝ} (ht : 0 ≤ t) :
    oneDimRadialWeight m p c t = oneDimProfilePos m p c t := by
  unfold oneDimRadialWeight oneDimProfilePos expExpProfile
  rw [abs_of_nonneg ht, ← mul_assoc, ← mul_assoc, ← mul_pow]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [Real.sign_of_pos ht_pos, one_mul]

private lemma oneDimRadialWeight_eq_neg {m p : ℕ} {c t : ℝ} (ht : t ≤ 0) :
    oneDimRadialWeight m p c t = oneDimProfileNeg m p c t := by
  unfold oneDimRadialWeight oneDimProfileNeg expExpProfile
  rw [abs_of_nonpos ht, ← mul_assoc, ← mul_assoc, ← mul_pow, sub_eq_add_neg]
  rcases eq_or_lt_of_le ht with rfl | ht_neg
  · simp
  · rw [Real.sign_of_neg ht_neg]; ring_nf

private lemma oneDimProfileNeg_eq (m p : ℕ) (c t : ℝ) :
    oneDimProfileNeg m p c t = (-1 : ℝ) ^ m * oneDimProfilePos m p c (-t) := by
  unfold oneDimProfileNeg oneDimProfilePos
  have ht : t ^ m = (-1 : ℝ) ^ m * (-t) ^ m := by rw [← mul_pow]; ring_nf
  rw [ht, sub_eq_add_neg]; ring

private lemma contDiff_expExpProfile (c : ℝ) : ContDiff ℝ ⊤ (expExpProfile c) := by
  unfold expExpProfile; exact ((contDiff_const.mul contDiff_id).add Real.contDiff_exp).exp

private lemma contDiff_oneDimProfilePos (m p : ℕ) (c : ℝ) : ContDiff ℝ ⊤ (oneDimProfilePos m p c) :=
  ((contDiff_id.pow m).mul ((contDiff_const.add contDiff_id).pow p)).mul (contDiff_expExpProfile c)

private lemma contDiff_oneDimProfileNeg (m p : ℕ) (c : ℝ) : ContDiff ℝ ⊤ (oneDimProfileNeg m p c) :=
  ((contDiff_id.pow m).mul ((contDiff_const.sub contDiff_id).pow p)).mul
    ((contDiff_expExpProfile c).comp contDiff_neg)

private lemma iteratedDeriv_pow_mul_zero_of_lt {m k : ℕ} (hkm : k < m) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⊤ g) : iteratedDeriv k (fun t : ℝ ↦ t ^ m * g t) 0 = 0 := by
  have hpow : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ m) 0 := ((contDiff_id.pow m).of_le le_top).contDiffAt
  change iteratedDeriv k ((fun t : ℝ ↦ t ^ m) * g) 0 = 0
  rw [iteratedDeriv_mul hpow (hg.of_le le_top).contDiffAt]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjm : j < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkm
  rw [iteratedDeriv_pow, zero_pow (Nat.sub_ne_zero_of_lt hjm)]; ring

private lemma iteratedDeriv_oneDimProfilePos_zero_of_lt {m p k : ℕ} (hkm : k < m) (c : ℝ) :
    iteratedDeriv k (oneDimProfilePos m p c) 0 = 0 := by
  have hfn : oneDimProfilePos m p c = fun t : ℝ ↦ t ^ m * ((1 + t) ^ p * expExpProfile c t) := by
    ext t; unfold oneDimProfilePos; ring
  rw [hfn]; exact iteratedDeriv_pow_mul_zero_of_lt hkm
    (((contDiff_const.add contDiff_id).pow p).mul (contDiff_expExpProfile c))

private lemma iteratedDeriv_oneDimProfileNeg_zero_of_lt {m p k : ℕ} (hkm : k < m) (c : ℝ) :
    iteratedDeriv k (oneDimProfileNeg m p c) 0 = 0 := by
  have hfn : oneDimProfileNeg m p c = fun t : ℝ ↦ t ^ m * ((1 - t) ^ p * expExpProfile c (-t)) := by
    ext t; unfold oneDimProfileNeg; ring
  rw [hfn]; exact iteratedDeriv_pow_mul_zero_of_lt hkm
    (((contDiff_const.sub contDiff_id).pow p).mul ((contDiff_expExpProfile c).comp contDiff_neg))

private lemma deriv_expExpProfile (c : ℝ) :
    deriv (expExpProfile c) = fun t : ℝ ↦ (c + Real.exp t) * expExpProfile c t := by
  ext t
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s + Real.exp s) (c + Real.exp t) t := by
    convert ((hasDerivAt_id t).const_mul c).add (Real.hasDerivAt_exp t) using 1
    · ext s; simp
    · ring
  unfold expExpProfile
  rw [h1.exp.deriv, mul_comm]

private lemma iteratedDeriv_const_add_exp_nonneg {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (s : ℝ) :
    0 ≤ iteratedDeriv j (fun t : ℝ ↦ c + Real.exp t) s := by
  cases j with
  | zero => simp only [iteratedDeriv_zero]; linarith [Real.exp_pos s]
  | succ k =>
    have hd : deriv (fun t : ℝ ↦ c + Real.exp t) = Real.exp := by ext t; simp
    have hexp : iteratedDeriv k Real.exp s = Real.exp s := by
      simpa using congrFun (iteratedDeriv_exp_const_mul k 1) s
    rw [iteratedDeriv_succ', hd, hexp]
    exact (Real.exp_pos s).le

private lemma iteratedDeriv_expExpProfile_bounds {c : ℝ} (hc : 0 ≤ c) (j : ℕ) (s : ℝ) :
    0 ≤ iteratedDeriv j (expExpProfile c) s ∧
      (Real.exp s) ^ j * expExpProfile c s ≤ iteratedDeriv j (expExpProfile c) s := by
  induction j using Nat.strong_induction_on generalizing s with
  | ind j ih =>
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, one_mul]
      exact ⟨(Real.exp_pos _).le, le_rfl⟩
    | succ j =>
      have hf : ContDiffAt ℝ j (fun t : ℝ ↦ c + Real.exp t) s :=
        ((contDiff_const.add Real.contDiff_exp).of_le le_top).contDiffAt
      have hg : ContDiffAt ℝ j (expExpProfile c) s :=
        ((contDiff_expExpProfile c).of_le le_top).contDiffAt
      have hleib : iteratedDeriv (j + 1) (expExpProfile c) s =
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ c + Real.exp t) s *
              iteratedDeriv (j - i) (expExpProfile c) s := by
        rw [iteratedDeriv_succ', deriv_expExpProfile]; exact iteratedDeriv_mul hf hg
      have hterm_nonneg : ∀ i ∈ Finset.range (j + 1),
          0 ≤ (j.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ c + Real.exp t) s *
            iteratedDeriv (j - i) (expExpProfile c) s := fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (iteratedDeriv_const_add_exp_nonneg hc i s))
          (ih (j - i) (Nat.lt_succ_of_le (Nat.sub_le j i)) s).1
      rw [hleib]
      refine ⟨Finset.sum_nonneg hterm_nonneg, ?_⟩
      have h0_le := Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (Nat.succ_pos j))
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
        Nat.sub_zero] at h0_le
      calc
        (Real.exp s) ^ (j + 1) * expExpProfile c s
          = Real.exp s * ((Real.exp s) ^ j * expExpProfile c s) := by ring
        _ ≤ (c + Real.exp s) * iteratedDeriv j (expExpProfile c) s :=
          mul_le_mul (by linarith) (ih j (Nat.lt_succ_self j) s).2
            (mul_nonneg (pow_nonneg (Real.exp_pos s).le _) (Real.exp_pos _).le)
            (by linarith [Real.exp_pos s])
        _ ≤ _ := h0_le

private lemma iteratedDeriv_one_add_pow_nonneg (p j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ iteratedDeriv j (fun t : ℝ ↦ (1 + t) ^ p) s := by
  have hcomp : (fun t : ℝ ↦ (1 + t) ^ p) = (fun t : ℝ ↦ (t + 1) ^ p) := by ext t; ring
  rw [hcomp, iteratedDeriv_comp_add_const (f := fun u : ℝ ↦ u ^ p) (s := 1)]
  dsimp only; rw [iteratedDeriv_pow]
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

private lemma iteratedDeriv_oneDimProfilePos_lower {m p : ℕ} (hm : 1 ≤ m)
    {c : ℝ} (hc : 0 ≤ c) {s : ℝ} (hs : 0 < s) :
    (1 + s ^ m * Real.exp (m * s)) * (1 + s) ^ p * expExpProfile c s ≤
      iteratedDeriv m (oneDimProfilePos m p c) s := by
  set G : ℝ → ℝ := fun t ↦ (1 + t) ^ p * expExpProfile c t
  have hG_diff : ContDiff ℝ ⊤ G :=
    ((contDiff_const.add contDiff_id).pow p).mul (contDiff_expExpProfile c)
  have hG_bounds : ∀ k : ℕ,
      0 ≤ iteratedDeriv k G s ∧
        (1 + s) ^ p * iteratedDeriv k (expExpProfile c) s ≤ iteratedDeriv k G s := by
    intro k
    have hf : ContDiffAt ℝ k (fun t : ℝ ↦ (1 + t) ^ p) s :=
      (((contDiff_const.add contDiff_id).pow p).of_le le_top).contDiffAt
    have hg : ContDiffAt ℝ k (expExpProfile c) s :=
      ((contDiff_expExpProfile c).of_le le_top).contDiffAt
    have hleib : iteratedDeriv k G s =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ (1 + t) ^ p) s *
            iteratedDeriv (k - i) (expExpProfile c) s := iteratedDeriv_mul hf hg
    have hterm : ∀ i ∈ Finset.range (k + 1),
        0 ≤ (k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ (1 + t) ^ p) s *
          iteratedDeriv (k - i) (expExpProfile c) s := fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (iteratedDeriv_one_add_pow_nonneg p i hs.le))
        (iteratedDeriv_expExpProfile_bounds hc (k - i) s).1
    rw [hleib]
    refine ⟨Finset.sum_nonneg hterm, ?_⟩
    have h0_le := Finset.single_le_sum hterm (Finset.mem_range.mpr (Nat.succ_pos k))
    simpa [Nat.choose_zero_right, iteratedDeriv_zero, Nat.sub_zero] using h0_le
  have hW : oneDimProfilePos m p c = (fun t : ℝ ↦ t ^ m) * G := by
    ext t; simp [oneDimProfilePos, G, mul_assoc]
  have hfW : ContDiffAt ℝ m (fun t : ℝ ↦ t ^ m) s :=
    ((contDiff_id.pow m).of_le le_top).contDiffAt
  have hgW : ContDiffAt ℝ m G s := (hG_diff.of_le le_top).contDiffAt
  rw [hW, iteratedDeriv_mul hfW hgW]
  have htermW : ∀ j ∈ Finset.range (m + 1),
      0 ≤ (m.choose j : ℝ) * iteratedDeriv j (fun t : ℝ ↦ t ^ m) s *
        iteratedDeriv (m - j) G s := fun j _ ↦ by
    rw [iteratedDeriv_pow]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.le _))) (hG_bounds (m - j)).1
  have hpair_le := Finset.add_le_sum htermW
    (Finset.mem_range.mpr (Nat.succ_pos m)) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    (Nat.one_le_iff_ne_zero.mp hm).symm
  have h0_term :
      s ^ m * Real.exp (m * s) * (1 + s) ^ p * expExpProfile c s ≤
        (m.choose 0 : ℝ) * iteratedDeriv 0 (fun t : ℝ ↦ t ^ m) s * iteratedDeriv (m - 0) G s := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
    rw [Real.exp_nat_mul]
    calc
      s ^ m * (Real.exp s) ^ m * (1 + s) ^ p * expExpProfile c s
        = s ^ m * ((1 + s) ^ p * ((Real.exp s) ^ m * expExpProfile c s)) := by ring
      _ ≤ s ^ m * ((1 + s) ^ p * iteratedDeriv m (expExpProfile c) s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (iteratedDeriv_expExpProfile_bounds hc m s).2
            (pow_nonneg (by linarith) _)) (pow_nonneg hs.le _)
      _ ≤ s ^ m * iteratedDeriv m G s :=
        mul_le_mul_of_nonneg_left (hG_bounds m).2 (pow_nonneg hs.le _)
  have hm_term :
      (1 + s) ^ p * expExpProfile c s ≤
        (m.choose m : ℝ) * iteratedDeriv m (fun t : ℝ ↦ t ^ m) s * iteratedDeriv (m - m) G s := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_pow, Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one, iteratedDeriv_zero, G]
    have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    calc
      (1 + s) ^ p * expExpProfile c s = 1 * ((1 + s) ^ p * expExpProfile c s) := by ring
      _ ≤ (m.factorial : ℝ) * ((1 + s) ^ p * expExpProfile c s) :=
        mul_le_mul_of_nonneg_right hfac
          (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
  calc
    (1 + s ^ m * Real.exp (m * s)) * (1 + s) ^ p * expExpProfile c s
      = s ^ m * Real.exp (m * s) * (1 + s) ^ p * expExpProfile c s +
          (1 + s) ^ p * expExpProfile c s := by ring
    _ ≤ _ := le_trans (add_le_add h0_term hm_term) hpair_le

private lemma iteratedDeriv_oneDimProfileNeg_eq_reflect (m p : ℕ) (c t : ℝ) :
    iteratedDeriv m (oneDimProfileNeg m p c) t =
      iteratedDeriv m (oneDimProfilePos m p c) (-t) := by
  have hfn : oneDimProfileNeg m p c =
      fun s : ℝ ↦ (-1 : ℝ) ^ m * oneDimProfilePos m p c (-s) := by
    ext s; exact oneDimProfileNeg_eq m p c s
  rw [hfn, iteratedDeriv_const_mul, iteratedDeriv_comp_neg, smul_eq_mul,
    ← mul_assoc, ← mul_pow]
  · norm_num
  · exact (((contDiff_oneDimProfilePos m p c).comp contDiff_neg).of_le le_top).contDiffAt

end RadialProfileDerivatives

section PointwiseDomination

private lemma log_exp_one_add_profile_le (m₁ m₂ : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {s : ℝ} (hs : 0 < s) :
    Real.log (Real.exp 1 + s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s)) ≤
      (2 + 2 * (m₁ : ℝ) + (m₂ : ℝ) + c₂) * Real.exp s := by
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hs_le_exp : s ≤ Real.exp s := le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp s)
  have h1s_le : 1 + s ≤ Real.exp 1 * Real.exp s := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      1 + s ≤ Real.exp s + Real.exp s := add_le_add (Real.one_le_exp hs.le) hs_le_exp
      _ = 2 * Real.exp s := by ring
      _ ≤ Real.exp 1 * Real.exp s := mul_le_mul_of_nonneg_right h2e hexp_pos.le
  have hpow1 : s ^ m₂ ≤ Real.exp ((m₂ : ℝ) * s) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hs.le hs_le_exp m₂
  have hpow2 : (1 + s) ^ m₁ ≤ Real.exp ((m₁ : ℝ) + (m₁ : ℝ) * s) := by
    calc
      (1 + s) ^ m₁ ≤ (Real.exp 1 * Real.exp s) ^ m₁ :=
        pow_le_pow_left₀ (by linarith) h1s_le m₁
      _ = (Real.exp 1) ^ m₁ * (Real.exp s) ^ m₁ := mul_pow _ _ _
      _ = Real.exp ((m₁ : ℝ) * 1) * Real.exp ((m₁ : ℝ) * s) := by
        rw [Real.exp_nat_mul, Real.exp_nat_mul]
      _ = Real.exp ((m₁ : ℝ) + (m₁ : ℝ) * s) := by
        rw [← Real.exp_add]
        ring_nf
  set B : ℝ := (m₁ : ℝ) + ((m₁ : ℝ) + (m₂ : ℝ) + c₂) * s + Real.exp s
  have hU_le : s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s) ≤ Real.exp B := by
    calc
      s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s)
        ≤ Real.exp ((m₂ : ℝ) * s) * Real.exp ((m₁ : ℝ) + (m₁ : ℝ) * s) *
            Real.exp (c₂ * s + Real.exp s) := by
          gcongr
      _ = Real.exp B := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          dsimp [B]
          ring
  have he_le : Real.exp 1 ≤ Real.exp B := by
    apply Real.exp_le_exp.mpr
    dsimp [B]
    have hnonneg : 0 ≤ (m₁ : ℝ) + ((m₁ : ℝ) + (m₂ : ℝ) + c₂) * s := by positivity
    linarith [Real.one_le_exp hs.le]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hsum_le :
      Real.exp 1 + s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s) ≤ Real.exp (1 + B) := by
    calc
      Real.exp 1 + s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s)
        ≤ 2 * Real.exp B := by linarith
      _ ≤ Real.exp 1 * Real.exp B := mul_le_mul_of_nonneg_right h2e (Real.exp_pos B).le
      _ = Real.exp (1 + B) := (Real.exp_add 1 B).symm
  have hpos_lhs :
      0 < Real.exp 1 + s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s) := by positivity
  calc
    Real.log (Real.exp 1 + s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s))
      ≤ Real.log (Real.exp (1 + B)) := Real.log_le_log hpos_lhs hsum_le
    _ = 1 + B := Real.log_exp _
    _ ≤ (2 + 2 * (m₁ : ℝ) + (m₂ : ℝ) + c₂) * Real.exp s := by
      dsimp [B]
      have h1 : (1 + (m₁ : ℝ)) * 1 ≤ (1 + (m₁ : ℝ)) * Real.exp s :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp hs.le) (by positivity)
      have h2 : ((m₁ : ℝ) + (m₂ : ℝ) + c₂) * s ≤ ((m₁ : ℝ) + (m₂ : ℝ) + c₂) * Real.exp s :=
        mul_le_mul_of_nonneg_left hs_le_exp (by positivity)
      linarith

private lemma poly_exp_domination (m₁ m₂ : ℕ) {s : ℝ} (hs : 0 < s) :
    s ^ m₂ * (1 + s) ^ m₁ * Real.exp (m₁ * s) ≤
      (2 * Real.exp 1) ^ m₁ * (1 + s ^ m₁ * Real.exp (m₁ * s)) * (1 + s) ^ m₂ := by
  by_cases hs1 : s ≤ 1
  · have h1 : s ^ m₂ ≤ 1 := pow_le_one₀ hs.le hs1
    have h2 : (1 + s) ^ m₁ ≤ 2 ^ m₁ := pow_le_pow_left₀ (by linarith) (by linarith) m₁
    have h3 : Real.exp (m₁ * s) ≤ (Real.exp 1) ^ m₁ := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos s).le (Real.exp_le_exp.mpr hs1) m₁
    have h4 : (1 : ℝ) ≤ (1 + s ^ m₁ * Real.exp (m₁ * s)) * (1 + s) ^ m₂ := by
      have ha : (1 : ℝ) ≤ 1 + s ^ m₁ * Real.exp (m₁ * s) :=
        le_add_of_nonneg_right (by positivity)
      have hb : (1 : ℝ) ≤ (1 + s) ^ m₂ := one_le_pow₀ (by linarith)
      nlinarith
    calc
      s ^ m₂ * (1 + s) ^ m₁ * Real.exp (m₁ * s)
        ≤ 1 * 2 ^ m₁ * (Real.exp 1) ^ m₁ := by gcongr
      _ = (2 * Real.exp 1) ^ m₁ * 1 := by rw [mul_pow]; ring
      _ ≤ (2 * Real.exp 1) ^ m₁ * ((1 + s ^ m₁ * Real.exp (m₁ * s)) * (1 + s) ^ m₂) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (2 * Real.exp 1) ^ m₁ * (1 + s ^ m₁ * Real.exp (m₁ * s)) * (1 + s) ^ m₂ := by ring
  · push Not at hs1
    have h1 : s ^ m₂ ≤ (1 + s) ^ m₂ := pow_le_pow_left₀ hs.le (by linarith) m₂
    have h2 : (1 + s) ^ m₁ ≤ 2 ^ m₁ * s ^ m₁ := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) m₁
    have h3 : (2 : ℝ) ^ m₁ ≤ (2 * Real.exp 1) ^ m₁ :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.one_le_exp zero_le_one]) m₁
    have h4 : s ^ m₁ * Real.exp (m₁ * s) ≤ 1 + s ^ m₁ * Real.exp (m₁ * s) := by linarith
    calc
      s ^ m₂ * (1 + s) ^ m₁ * Real.exp (m₁ * s)
        ≤ (1 + s) ^ m₂ * (2 ^ m₁ * s ^ m₁) * Real.exp (m₁ * s) := by gcongr
      _ = 2 ^ m₁ * (s ^ m₁ * Real.exp (m₁ * s)) * (1 + s) ^ m₂ := by ring
      _ ≤ (2 * Real.exp 1) ^ m₁ * (1 + s ^ m₁ * Real.exp (m₁ * s)) * (1 + s) ^ m₂ := by gcongr

private lemma pointwise_nonlin_le_profilePos {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    {ν₁ c₁ c₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hmatch : c₂ + ν₁ ≤ (m₁ : ℝ) + c₁) {s : ℝ} (hs : 0 < s) :
    let U₂ := s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s)
    let a₀ := (2 + 2 * (m₁ : ℝ) + (m₂ : ℝ) + c₂) ^ ν₁ * (2 * Real.exp 1) ^ m₁
    U₂ * (Real.log (Real.exp 1 + U₂)) ^ ν₁ ≤
      a₀ * iteratedDeriv m₁ (oneDimProfilePos m₁ m₂ c₁) s := by
  intro U₂ a₀
  have hU₂_pos : 0 < U₂ := by dsimp [U₂]; positivity
  have hlog_pos : 0 ≤ Real.log (Real.exp 1 + U₂) :=
    le_trans zero_le_one (one_le_log_exp_one_add hU₂_pos.le)
  set K₁ : ℝ := 2 + 2 * (m₁ : ℝ) + (m₂ : ℝ) + c₂
  have hK₁_pos : 0 < K₁ := by positivity
  have hrpow_le : (Real.log (Real.exp 1 + U₂)) ^ ν₁ ≤ K₁ ^ ν₁ * Real.exp (ν₁ * s) := by
    calc
      (Real.log (Real.exp 1 + U₂)) ^ ν₁ ≤ (K₁ * Real.exp s) ^ ν₁ :=
        Real.rpow_le_rpow hlog_pos (log_exp_one_add_profile_le m₁ m₂ hc₂ hs) hν₁
      _ = K₁ ^ ν₁ * (Real.exp s) ^ ν₁ := Real.mul_rpow hK₁_pos.le (Real.exp_pos s).le
      _ = K₁ ^ ν₁ * Real.exp (ν₁ * s) := by rw [← Real.exp_mul, mul_comm s ν₁]
  have hexp_match : Real.exp ((c₂ + ν₁) * s) ≤ Real.exp (c₁ * s) * Real.exp ((m₁ : ℝ) * s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    U₂ * (Real.log (Real.exp 1 + U₂)) ^ ν₁
      ≤ (s ^ m₂ * (1 + s) ^ m₁ * Real.exp (c₂ * s + Real.exp s)) *
          (K₁ ^ ν₁ * Real.exp (ν₁ * s)) := mul_le_mul_of_nonneg_left hrpow_le hU₂_pos.le
    _ = K₁ ^ ν₁ * (s ^ m₂ * (1 + s) ^ m₁) *
          (Real.exp (c₂ * s) * Real.exp (ν₁ * s)) * Real.exp (Real.exp s) := by
        rw [Real.exp_add (c₂ * s) (Real.exp s)]; ring
    _ = K₁ ^ ν₁ * (s ^ m₂ * (1 + s) ^ m₁) * Real.exp ((c₂ + ν₁) * s) * Real.exp (Real.exp s) := by
        rw [← Real.exp_add (c₂ * s) (ν₁ * s)]; ring_nf
    _ ≤ K₁ ^ ν₁ * (s ^ m₂ * (1 + s) ^ m₁) *
          (Real.exp (c₁ * s) * Real.exp ((m₁ : ℝ) * s)) * Real.exp (Real.exp s) := by gcongr
    _ = K₁ ^ ν₁ * (s ^ m₂ * (1 + s) ^ m₁ * Real.exp ((m₁ : ℝ) * s)) *
          (Real.exp (c₁ * s) * Real.exp (Real.exp s)) := by ring
    _ = K₁ ^ ν₁ * (s ^ m₂ * (1 + s) ^ m₁ * Real.exp ((m₁ : ℝ) * s)) * expExpProfile c₁ s := by
        unfold expExpProfile; rw [Real.exp_add]
    _ ≤ K₁ ^ ν₁ * ((2 * Real.exp 1) ^ m₁ * (1 + s ^ m₁ * Real.exp ((m₁ : ℝ) * s)) *
          (1 + s) ^ m₂) * expExpProfile c₁ s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (poly_exp_domination m₁ m₂ hs) (by positivity))
          (Real.exp_pos _).le
    _ = a₀ * ((1 + s ^ m₁ * Real.exp ((m₁ : ℝ) * s)) * (1 + s) ^ m₂ * expExpProfile c₁ s) := by
        dsimp [a₀, K₁]; ring
    _ ≤ a₀ * iteratedDeriv m₁ (oneDimProfilePos m₁ m₂ c₁) s :=
        mul_le_mul_of_nonneg_left (iteratedDeriv_oneDimProfilePos_lower hm₁ hc₁ hs) (by positivity)

end PointwiseDomination

section IntegrationAndFubini

private lemma contDiff_iteratedDeriv_smooth {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv k u) :=
  contDiff_of_differentiable_iteratedDeriv fun j _ ↦ by
    have hd : ∀ m : ℕ, iteratedDeriv m (iteratedDeriv k u) = iteratedDeriv (m + k) u := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [iteratedDeriv_succ, ihm, ← iteratedDeriv_succ, Nat.succ_add]
    rw [hd]
    exact hu.differentiable_iteratedDeriv (j + k)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (j + k)))

private lemma intervalIntegral_mul_iteratedDeriv {u v : ℝ → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) (a b : ℝ) (k : ℕ) :
    (∫ t in a..b, u t * iteratedDeriv k v t) =
      (∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ j *
          (iteratedDeriv j u b * iteratedDeriv (k - 1 - j) v b -
            iteratedDeriv j u a * iteratedDeriv (k - 1 - j) v a)) +
      (-1 : ℝ) ^ k * ∫ t in a..b, iteratedDeriv k u t * v t := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hu_deriv : ∀ t ∈ uIcc a b, HasDerivAt u (iteratedDeriv 1 u t) t := fun t _ ↦ by
      rw [iteratedDeriv_one]
      exact (hu.differentiable_iteratedDeriv 0
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 0)) t).hasDerivAt
    have hv_deriv : ∀ t ∈ uIcc a b,
        HasDerivAt (iteratedDeriv k v) (iteratedDeriv (k + 1) v t) t := fun t _ ↦ by
      rw [iteratedDeriv_succ]
      exact (hv.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)) t).hasDerivAt
    have hu_int : IntervalIntegrable (iteratedDeriv 1 u) volume a b :=
      (hu.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable a b
    have hv_int : IntervalIntegrable (iteratedDeriv (k + 1) v) volume a b :=
      (hv.continuous_iteratedDeriv (k + 1) (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable a b
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int hv_int,
      ih (contDiff_iteratedDeriv_smooth hu 1)]
    have hshift :
        (∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ j *
            (iteratedDeriv j (iteratedDeriv 1 u) b * iteratedDeriv (k - 1 - j) v b -
              iteratedDeriv j (iteratedDeriv 1 u) a * iteratedDeriv (k - 1 - j) v a)) =
        ∑ j ∈ Finset.range k,
          -((-1 : ℝ) ^ (j + 1) *
            (iteratedDeriv (j + 1) u b * iteratedDeriv (k + 1 - 1 - (j + 1)) v b -
              iteratedDeriv (j + 1) u a * iteratedDeriv (k + 1 - 1 - (j + 1)) v a)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hd : iteratedDeriv j (iteratedDeriv 1 u) = iteratedDeriv (j + 1) u := by
          rw [iteratedDeriv_one, ← iteratedDeriv_succ']
        have hidx : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
        rw [hd, hidx, pow_succ]; ring
    have hsum_split :
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j *
            (iteratedDeriv j u b * iteratedDeriv (k + 1 - 1 - j) v b -
              iteratedDeriv j u a * iteratedDeriv (k + 1 - 1 - j) v a)) =
        (u b * iteratedDeriv k v b - u a * iteratedDeriv k v a) +
          ∑ j ∈ Finset.range k,
            (-1 : ℝ) ^ (j + 1) *
              (iteratedDeriv (j + 1) u b * iteratedDeriv (k + 1 - 1 - (j + 1)) v b -
                iteratedDeriv (j + 1) u a * iteratedDeriv (k + 1 - 1 - (j + 1)) v a) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hd_k : iteratedDeriv k (iteratedDeriv 1 u) = iteratedDeriv (k + 1) u := by
      rw [iteratedDeriv_one, ← iteratedDeriv_succ']
    rw [hshift, hsum_split, hd_k, pow_succ]
    simp only [Finset.sum_neg_distrib]; ring

private lemma oneDim_ibp_across_zero {m p : ℕ} (c : ℝ)
    {ψ : ℝ → ℝ} (hψ_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ) :
    (-1 : ℝ) ^ m * ∫ t : ℝ, oneDimRadialWeight m p c t * iteratedDeriv m ψ t =
      (∫ t in Set.Iio (0 : ℝ), iteratedDeriv m (oneDimProfileNeg m p c) t * ψ t) +
        (∫ t in Set.Ioi (0 : ℝ), iteratedDeriv m (oneDimProfilePos m p c) t * ψ t) := by
  obtain ⟨R₀, hR₀⟩ := (hψ_supp.isBounded).subset_ball (0 : ℝ)
  set R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max R₀ 1 := le_trans zero_le_one (le_max_right _ _)
    dsimp [R]; linarith
  have hvanish_out : ∀ t : ℝ, max R₀ 1 < |t| → ∀ j : ℕ, iteratedDeriv j ψ t = 0 := by
    intro t ht j
    have hnot : t ∉ tsupport ψ := fun hmem ↦ by
      have hb := hR₀ hmem; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
      linarith [le_max_left R₀ 1]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedDeriv_eq]; simp
  have hvanish_R : ∀ j : ℕ, iteratedDeriv j ψ R = 0 :=
    hvanish_out R (by rw [abs_of_pos hR_pos]; dsimp [R]; linarith)
  have hvanish_negR : ∀ j : ℕ, iteratedDeriv j ψ (-R) = 0 :=
    hvanish_out (-R) (by rw [abs_neg, abs_of_pos hR_pos]; dsimp [R]; linarith)
  have hzero_outside : ∀ t : ℝ, t ∉ Set.Ioc (-R) R →
      oneDimRadialWeight m p c t * iteratedDeriv m ψ t = 0 := by
    intro t ht
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have habs : max R₀ 1 < |t| := by
      rcases ht with hle | hgt
      · have h1 : R ≤ -t := by linarith
        have h2 : -t ≤ |t| := neg_le_abs t
        dsimp [R] at h1; linarith
      · have h1 : t ≤ |t| := le_abs_self t
        dsimp [R] at hgt; linarith
    rw [hvanish_out t habs m, mul_zero]
  have hint_eq_Ioc :
      (∫ t : ℝ, oneDimRadialWeight m p c t * iteratedDeriv m ψ t) =
        ∫ t in (-R)..R, oneDimRadialWeight m p c t * iteratedDeriv m ψ t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_outside).symm
  have hψm_cont : Continuous (iteratedDeriv m ψ) :=
    hψ_diff.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top)
  have hint_pos : IntervalIntegrable
      (fun t : ℝ ↦ oneDimRadialWeight m p c t * iteratedDeriv m ψ t) volume 0 R := by
    refine (((contDiff_oneDimProfilePos m p c).continuous.mul hψm_cont).intervalIntegrable
      0 R).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hR_pos.le] at ht
    simp [oneDimRadialWeight_eq_pos ht.1.le]
  have hint_neg : IntervalIntegrable
      (fun t : ℝ ↦ oneDimRadialWeight m p c t * iteratedDeriv m ψ t) volume (-R) 0 := by
    refine (((contDiff_oneDimProfileNeg m p c).continuous.mul hψm_cont).intervalIntegrable
      (-R) 0).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    simp [oneDimRadialWeight_eq_neg ht.2]
  have hsplit :
      (∫ t in (-R)..R, oneDimRadialWeight m p c t * iteratedDeriv m ψ t) =
        (∫ t in (-R)..0, oneDimProfileNeg m p c t * iteratedDeriv m ψ t) +
          (∫ t in 0..R, oneDimProfilePos m p c t * iteratedDeriv m ψ t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht; rw [oneDimRadialWeight_eq_neg ht.2]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR_pos.le] at ht; rw [oneDimRadialWeight_eq_pos ht.1]
  have hibp_pos :
      (∫ t in 0..R, oneDimProfilePos m p c t * iteratedDeriv m ψ t) =
        (-1 : ℝ) ^ m * ∫ t in 0..R, iteratedDeriv m (oneDimProfilePos m p c) t * ψ t := by
    rw [intervalIntegral_mul_iteratedDeriv ((contDiff_oneDimProfilePos m p c).of_le le_top)
      hψ_diff 0 R m]
    have hsum0 :
        (∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ j *
            (iteratedDeriv j (oneDimProfilePos m p c) R * iteratedDeriv (m - 1 - j) ψ R -
              iteratedDeriv j (oneDimProfilePos m p c) 0 * iteratedDeriv (m - 1 - j) ψ 0)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hvanish_R, iteratedDeriv_oneDimProfilePos_zero_of_lt (Finset.mem_range.mp hj) c]; ring
    rw [hsum0, zero_add]
  have hibp_neg :
      (∫ t in (-R)..0, oneDimProfileNeg m p c t * iteratedDeriv m ψ t) =
        (-1 : ℝ) ^ m * ∫ t in (-R)..0, iteratedDeriv m (oneDimProfileNeg m p c) t * ψ t := by
    rw [intervalIntegral_mul_iteratedDeriv ((contDiff_oneDimProfileNeg m p c).of_le le_top)
      hψ_diff (-R) 0 m]
    have hsum0 :
        (∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ j *
            (iteratedDeriv j (oneDimProfileNeg m p c) 0 * iteratedDeriv (m - 1 - j) ψ 0 -
              iteratedDeriv j (oneDimProfileNeg m p c) (-R) *
                iteratedDeriv (m - 1 - j) ψ (-R))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hvanish_negR, iteratedDeriv_oneDimProfileNeg_zero_of_lt (Finset.mem_range.mp hj) c]
        ring
    rw [hsum0, zero_add]
  have hIoi_eq :
      (∫ t in 0..R, iteratedDeriv m (oneDimProfilePos m p c) t * ψ t) =
        ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv m (oneDimProfilePos m p c) t * ψ t := by
    rw [intervalIntegral.integral_of_le hR_pos.le]
    have hzero_comp : ∀ t ∉ Set.Ioc (0 : ℝ) R,
        (Set.Ioi (0 : ℝ)).indicator (fun s ↦ iteratedDeriv m (oneDimProfilePos m p c) s * ψ s) t =
          0 := by
      intro t ht
      by_cases ht0 : 0 < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0)]
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with hle | hgt
        · exact absurd ht0 (not_lt.mpr hle)
        · have habs : max R₀ 1 < |t| := by rw [abs_of_pos ht0]; dsimp [R] at hgt; linarith
          have hψ0 := hvanish_out t habs 0; rw [iteratedDeriv_zero] at hψ0; rw [hψ0, mul_zero]
      · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht0)]
    rw [← integral_indicator measurableSet_Ioi,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_comp]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      (Set.indicator_of_mem (Set.Ioc_subset_Ioi_self ht)
        (fun s ↦ iteratedDeriv m (oneDimProfilePos m p c) s * ψ s)).symm
  have hIio_eq :
      (∫ t in (-R)..0, iteratedDeriv m (oneDimProfileNeg m p c) t * ψ t) =
        ∫ t in Set.Iio (0 : ℝ), iteratedDeriv m (oneDimProfileNeg m p c) t * ψ t := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    have hzero_comp : ∀ t ∉ Set.Ioo (-R) (0 : ℝ),
        (Set.Iio (0 : ℝ)).indicator (fun s ↦ iteratedDeriv m (oneDimProfileNeg m p c) s * ψ s) t =
          0 := by
      intro t ht
      by_cases ht0 : t < 0
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr ht0)]
        simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with hle | hge
        · have habs : max R₀ 1 < |t| := by
            have h1 : R ≤ -t := by linarith
            have h2 : -t ≤ |t| := neg_le_abs t
            dsimp [R] at h1; linarith
          have hψ0 := hvanish_out t habs 0; rw [iteratedDeriv_zero] at hψ0; rw [hψ0, mul_zero]
        · exact absurd ht0 (not_lt.mpr hge)
      · rw [Set.indicator_of_notMem (Set.mem_Iio.not.mpr ht0)]
    rw [← integral_indicator measurableSet_Iio,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_comp]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      (Set.indicator_of_mem (Set.Ioo_subset_Iio_self ht)
        (fun s ↦ iteratedDeriv m (oneDimProfileNeg m p c) s * ψ s)).symm
  rw [hint_eq_Ioc, hsplit, hibp_neg, hibp_pos, hIio_eq, hIoi_eq]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (-1 : ℝ) ^ m *
        (((-1 : ℝ) ^ m * ∫ t in Set.Iio (0 : ℝ), iteratedDeriv m (oneDimProfileNeg m p c) t * ψ t) +
          ((-1 : ℝ) ^ m * ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv m (oneDimProfilePos m p c) t * ψ t))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          ((∫ t in Set.Iio (0 : ℝ), iteratedDeriv m (oneDimProfileNeg m p c) t * ψ t) +
            (∫ t in Set.Ioi (0 : ℝ), iteratedDeriv m (oneDimProfilePos m p c) t * ψ t)) := by ring
    _ = _ := by rw [hsign, one_mul]

private def singleMultiIndex (n : ℕ) (i₀ : Fin n) (m : ℕ) : MultiIndex n :=
  fun j ↦ if j = i₀ then m else 0

private lemma multiIndexOrder_singleMultiIndex (n : ℕ) (i₀ : Fin n) (m : ℕ) :
    multiIndexOrder (singleMultiIndex n i₀ m) = m := by
  simp [multiIndexOrder_def, singleMultiIndex]

private lemma multiIndexVec_singleMultiIndex (n : ℕ) (i₀ : Fin n) (m : ℕ)
    (k : Fin (multiIndexOrder (singleMultiIndex n i₀ m))) :
    multiIndexVec (singleMultiIndex n i₀ m) k = EuclideanSpace.single i₀ (1 : ℝ) := by
  let hcard : Fintype.card ((i : Fin n) × Fin (singleMultiIndex n i₀ m i)) =
      multiIndexOrder (singleMultiIndex n i₀ m) :=
    (Fintype.card_sigma (α := fun i : Fin n ↦ Fin (singleMultiIndex n i₀ m i))).trans
      (by simp [multiIndexOrder_def])
  let p : (i : Fin n) × Fin (singleMultiIndex n i₀ m i) :=
    (Fintype.equivFinOfCardEq hcard).symm k
  have hdef : multiIndexVec (singleMultiIndex n i₀ m) k = EuclideanSpace.single p.1 (1 : ℝ) := rfl
  rw [hdef]; congr 1
  by_contra hne
  have hlt := p.2.isLt
  simp [singleMultiIndex, hne] at hlt

private lemma iteratedDeriv_line_eq_iteratedFDeriv {n : ℕ} (i₀ : Fin n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i₀ (1 : ℝ))) t =
      iteratedFDeriv ℝ k φ (x + t • EuclideanSpace.single i₀ (1 : ℝ))
        (fun _ ↦ EuclideanSpace.single i₀ (1 : ℝ)) := by
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  induction k generalizing x t with
  | zero => simp
  | succ k ih =>
    have hfn : (iteratedDeriv k fun s : ℝ ↦ φ (x + s • e₀)) =
        fun s : ℝ ↦ iteratedFDeriv ℝ k φ (x + s • e₀) (fun _ ↦ e₀) := by
      ext s; exact ih x s
    rw [iteratedDeriv_succ, hfn, iteratedFDeriv_succ_apply_left]
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • e₀) e₀ t := by
      simpa using ((hasDerivAt_id t).smul_const e₀).const_add x
    have hfderiv : HasFDerivAt (iteratedFDeriv ℝ k φ)
        (fderiv ℝ (iteratedFDeriv ℝ k φ) (x + t • e₀)) (x + t • e₀) :=
      (hφ.differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)) _).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k φ (x + s • e₀))
        (fderiv ℝ (iteratedFDeriv ℝ k φ) (x + t • e₀) e₀) t :=
      hfderiv.comp_hasDerivAt t hline
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ℝ
      (fun _ : Fin k ↦ e₀)
    exact (ev.hasFDerivAt.comp_hasDerivAt t hcomp).deriv

private def coordEmbed (n : ℕ) (i₀ : Fin n)
    (y : {j : Fin n // j ≠ i₀} → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((Equiv.piSplitAt i₀ (fun _ : Fin n ↦ ℝ)).symm (t, y))

private lemma coordEmbed_apply_self (n : ℕ) (i₀ : Fin n)
    (y : {j : Fin n // j ≠ i₀} → ℝ) (t : ℝ) :
    coordEmbed n i₀ y t i₀ = t := by
  simp [coordEmbed, Equiv.piSplitAt_symm_apply]

private lemma coordEmbed_eq_add_smul (n : ℕ) (i₀ : Fin n)
    (y : {j : Fin n // j ≠ i₀} → ℝ) (t : ℝ) :
    coordEmbed n i₀ y t = coordEmbed n i₀ y 0 + t • EuclideanSpace.single i₀ (1 : ℝ) := by
  ext j
  by_cases hj : j = i₀
  · subst hj; simp [coordEmbed, Equiv.piSplitAt_symm_apply]
  · simp [coordEmbed, Equiv.piSplitAt_symm_apply, hj]

private lemma partialMultiIndex_singleMultiIndex_coordEmbed {n : ℕ} (i₀ : Fin n) (m : ℕ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (y : {j : Fin n // j ≠ i₀} → ℝ) (t : ℝ) :
    partialMultiIndex (singleMultiIndex n i₀ m) φ (coordEmbed n i₀ y t) =
      iteratedDeriv m (fun s : ℝ ↦ φ (coordEmbed n i₀ y s)) t := by
  rw [partialMultiIndex_def]
  have hvec : multiIndexVec (singleMultiIndex n i₀ m) =
      fun _ : Fin (multiIndexOrder (singleMultiIndex n i₀ m)) ↦
        EuclideanSpace.single i₀ (1 : ℝ) := by
    funext k; exact multiIndexVec_singleMultiIndex n i₀ m k
  have horder : multiIndexOrder (singleMultiIndex n i₀ m) = m :=
    multiIndexOrder_singleMultiIndex n i₀ m
  have hline : (fun s : ℝ ↦ φ (coordEmbed n i₀ y s)) =
      fun s : ℝ ↦ φ (coordEmbed n i₀ y 0 + s • EuclideanSpace.single i₀ (1 : ℝ)) := by
    ext s; rw [coordEmbed_eq_add_smul]
  rw [hline, iteratedDeriv_line_eq_iteratedFDeriv i₀ hφ m (coordEmbed n i₀ y 0) t,
    ← coordEmbed_eq_add_smul, hvec]
  generalize multiIndexOrder (singleMultiIndex n i₀ m) = d at horder
  subst horder; rfl

private noncomputable def piLpMeasEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv

private def piSplitMeasEquiv (n : ℕ) (i₀ : Fin n) :
    (Fin n → ℝ) ≃ᵐ ℝ × ({j : Fin n // j ≠ i₀} → ℝ) where
  toEquiv := Equiv.piSplitAt i₀ (fun _ : Fin n ↦ ℝ)
  measurable_toFun := Measurable.prodMk (measurable_pi_apply i₀)
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simp only [Equiv.piSplitAt_symm_apply, ↓reduceDIte]; exact measurable_fst
    · simp only [Equiv.piSplitAt_symm_apply, hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : {j : Fin n // j ≠ i₀})).comp measurable_snd

private noncomputable def splitCoordMeasEquiv (n : ℕ) (i₀ : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ᵐ ℝ × ({j : Fin n // j ≠ i₀} → ℝ) :=
  (piLpMeasEquiv n).trans (piSplitMeasEquiv n i₀)

private lemma splitCoordMeasEquiv_symm_apply (n : ℕ) (i₀ : Fin n)
    (p : ℝ × ({j : Fin n // j ≠ i₀} → ℝ)) :
    (splitCoordMeasEquiv n i₀).symm p = coordEmbed n i₀ p.2 p.1 := rfl

private lemma measurePreserving_splitCoordMeasEquiv (n : ℕ) (i₀ : Fin n) :
    MeasurePreserving (splitCoordMeasEquiv n i₀) volume (volume.prod volume) :=
  (PiLp.volume_preserving_ofLp (Fin n)).trans
    (TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ (volume : Measure ℝ)) i₀)

private lemma integrable_comp_coordEmbed {n : ℕ} (i₀ : Fin n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Integrable F volume) :
    Integrable (fun p : ℝ × ({j : Fin n // j ≠ i₀} → ℝ) ↦
      F (coordEmbed n i₀ p.2 p.1)) (volume.prod volume) := by
  have hmp := (measurePreserving_splitCoordMeasEquiv n i₀).symm
  simpa [Function.comp_def, splitCoordMeasEquiv_symm_apply] using
    (hmp.integrable_comp_emb (splitCoordMeasEquiv n i₀).symm.measurableEmbedding).mpr hF

private lemma integral_eq_integral_coordEmbed {n : ℕ} (i₀ : Fin n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Integrable F volume) :
    (∫ x : EuclideanSpace ℝ (Fin n), F x) =
      ∫ y : {j : Fin n // j ≠ i₀} → ℝ, ∫ t : ℝ, F (coordEmbed n i₀ y t) := by
  have hmp := (measurePreserving_splitCoordMeasEquiv n i₀).symm
  rw [← hmp.integral_comp']
  simp only [splitCoordMeasEquiv_symm_apply]
  rw [integral_prod _ (integrable_comp_coordEmbed i₀ hF),
    integral_integral_swap (integrable_comp_coordEmbed i₀ hF)]

private lemma hasCompactSupport_slice {n : ℕ} (i₀ : Fin n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_supp : HasCompactSupport φ)
    (y : {j : Fin n // j ≠ i₀} → ℝ) :
    HasCompactSupport (fun t : ℝ ↦ φ (coordEmbed n i₀ y t)) := by
  obtain ⟨R, hR⟩ := (hφ_supp.isBounded).subset_ball (0 : EuclideanSpace ℝ (Fin n))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R)) fun t ht ↦ ?_
  have hb := hR (subset_tsupport φ (Function.mem_support.mp ht))
  rw [Metric.mem_ball, dist_zero_right] at hb
  have habs : |t| ≤ ‖coordEmbed n i₀ y t‖ := by
    have h1 : ‖(coordEmbed n i₀ y t).ofLp i₀‖ ≤ ‖coordEmbed n i₀ y t‖ :=
      PiLp.norm_apply_le (coordEmbed n i₀ y t) i₀
    have h2 : (coordEmbed n i₀ y t).ofLp i₀ = t := coordEmbed_apply_self n i₀ y t
    rwa [h2, Real.norm_eq_abs] at h1
  rw [Set.mem_Icc, ← abs_le]; linarith

private lemma contDiff_slice {n : ℕ} (i₀ : Fin n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (y : {j : Fin n // j ≠ i₀} → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ φ (coordEmbed n i₀ y t)) := by
  have hline : (fun t : ℝ ↦ φ (coordEmbed n i₀ y t)) =
      fun t : ℝ ↦ φ (coordEmbed n i₀ y 0 + t • EuclideanSpace.single i₀ (1 : ℝ)) := by
    ext t; rw [coordEmbed_eq_add_smul]
  rw [hline]
  exact hφ_diff.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).of_le le_top)

private lemma measurable_real_sign : Measurable Real.sign := by
  have hfn : Real.sign = fun t : ℝ ↦ if 0 < t then (1 : ℝ) else if t < 0 then -1 else 0 := by
    ext t
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · rw [Real.sign_of_neg hneg, ite_eq_right_iff.mpr (fun h ↦ absurd hneg (not_lt.mpr h.le)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]
    · simp
    · rw [Real.sign_of_pos hpos, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
  rw [hfn]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma continuous_oneDimRadialWeight {m p : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    Continuous (oneDimRadialWeight m p c) := by
  have heq : oneDimRadialWeight m p c =
      fun t : ℝ ↦ if 0 ≤ t then oneDimProfilePos m p c t else oneDimProfileNeg m p c t := by
    ext t
    split_ifs with ht
    · exact oneDimRadialWeight_eq_pos ht
    · exact oneDimRadialWeight_eq_neg (le_of_not_ge ht)
  rw [heq]
  refine Continuous.if (fun t ht ↦ ?_) (contDiff_oneDimProfilePos m p c).continuous
    (contDiff_oneDimProfileNeg m p c).continuous
  have hfr : frontier (Set.Ici (0 : ℝ)) = {0} := frontier_Ici
  have ht0 : t = 0 := Set.mem_singleton_iff.mp (hfr ▸ ht)
  subst ht0; unfold oneDimProfilePos oneDimProfileNeg
  rw [zero_pow (Nat.one_le_iff_ne_zero.mp hm)]; ring

private lemma continuous_partialMultiIndex_single {n m : ℕ} (i₀ : Fin n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    Continuous (partialMultiIndex (singleMultiIndex n i₀ m) φ) := by
  have hvec : multiIndexVec (singleMultiIndex n i₀ m) =
      fun _ : Fin (multiIndexOrder (singleMultiIndex n i₀ m)) ↦
        EuclideanSpace.single i₀ (1 : ℝ) := by
    funext k; exact multiIndexVec_singleMultiIndex n i₀ m k
  have hfn : partialMultiIndex (singleMultiIndex n i₀ m) φ =
      fun x ↦ iteratedFDeriv ℝ (multiIndexOrder (singleMultiIndex n i₀ m)) φ x
        (multiIndexVec (singleMultiIndex n i₀ m)) := rfl
  rw [hfn, hvec]
  let ev := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin (multiIndexOrder (singleMultiIndex n i₀ m)) ↦ EuclideanSpace ℝ (Fin n)) ℝ
    (fun _ ↦ EuclideanSpace.single i₀ (1 : ℝ))
  exact ev.continuous.comp (hφ_diff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))

private lemma hasCompactSupport_partialMultiIndex_single {n m : ℕ} (i₀ : Fin n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_supp : HasCompactSupport φ) :
    HasCompactSupport (partialMultiIndex (singleMultiIndex n i₀ m) φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have hev : φ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hder : iteratedFDeriv ℝ (multiIndexOrder (singleMultiIndex n i₀ m)) φ x = 0 := by
    rw [(hev.iteratedFDeriv ℝ (multiIndexOrder (singleMultiIndex n i₀ m))).eq_of_nhds]
    simp [Pi.zero_def]; rfl
  apply hx
  rw [partialMultiIndex_def, hder, zero_apply]

private lemma oneDim_rhs_slice_eq {n m p : ℕ} (i₀ : Fin n) (a₀ c : ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (y : {j : Fin n // j ≠ i₀} → ℝ) :
    ((-1 : ℝ) ^ m * ∫ t : ℝ, a₀ * oneDimRadialWeight m p c (coordEmbed n i₀ y t i₀) *
        partialMultiIndex (singleMultiIndex n i₀ m) φ (coordEmbed n i₀ y t)) =
      (∫ t in Set.Iio (0 : ℝ), a₀ * iteratedDeriv m (oneDimProfileNeg m p c) t *
          φ (coordEmbed n i₀ y t)) +
        (∫ t in Set.Ioi (0 : ℝ), a₀ * iteratedDeriv m (oneDimProfilePos m p c) t *
          φ (coordEmbed n i₀ y t)) := by
  simp_rw [coordEmbed_apply_self]
  simp_rw [partialMultiIndex_singleMultiIndex_coordEmbed i₀ m hφ_diff y]
  have hmul : (fun t : ℝ ↦ a₀ * oneDimRadialWeight m p c t *
      iteratedDeriv m (fun s : ℝ ↦ φ (coordEmbed n i₀ y s)) t) =
      fun t : ℝ ↦ a₀ * (oneDimRadialWeight m p c t *
        iteratedDeriv m (fun s : ℝ ↦ φ (coordEmbed n i₀ y s)) t) := by
    ext t; ring
  rw [hmul, integral_const_mul, ← mul_assoc, mul_comm ((-1 : ℝ) ^ m) a₀, mul_assoc,
    oneDim_ibp_across_zero c
      (contDiff_slice i₀ hφ_diff y) (hasCompactSupport_slice i₀ hφ_supp y),
    mul_add, ← integral_const_mul, ← integral_const_mul]
  congr 1 <;> refine setIntegral_congr_fun (by measurability) fun t _ ↦ by ring

private lemma weak_rhs_ibp_identity {n m p : ℕ} (hm : 1 ≤ m) (i₀ : Fin n) (a₀ c : ℝ)
    {a : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha_def : ∀ α x ζ, a α x ζ =
      if α = singleMultiIndex n i₀ m then (Real.sign (x i₀)) ^ m * a₀ * ζ else 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_def : ∀ x,
      u x = |x i₀| ^ m * (1 + |x i₀|) ^ p * Real.exp (c * |x i₀| + Real.exp |x i₀|))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    ((-1 : ℝ) ^ m * ∫ x, ∑ α ∈ multiIndices n m, a α x (u x) * partialMultiIndex α φ x) =
      ∫ y : {j : Fin n // j ≠ i₀} → ℝ,
        ((∫ t in Set.Iio (0 : ℝ), a₀ * iteratedDeriv m (oneDimProfileNeg m p c) t *
            φ (coordEmbed n i₀ y t)) +
          (∫ t in Set.Ioi (0 : ℝ), a₀ * iteratedDeriv m (oneDimProfilePos m p c) t *
            φ (coordEmbed n i₀ y t))) := by
  let α₀ : MultiIndex n := singleMultiIndex n i₀ m
  have hα₀_mem : α₀ ∈ multiIndices n m :=
    mem_multiIndices.mpr (multiIndexOrder_singleMultiIndex n i₀ m)
  have hsum_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ α ∈ multiIndices n m, a α x (u x) * partialMultiIndex α φ x) =
        a₀ * oneDimRadialWeight m p c (x i₀) * partialMultiIndex α₀ φ x := by
    intro x
    rw [Finset.sum_eq_single α₀]
    · rw [ha_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hu_def]
      unfold oneDimRadialWeight; ring
    · intro α _ hne
      rw [ha_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · exact fun hnot ↦ absurd hα₀_mem hnot
  simp_rw [hsum_eq]
  have hRHS_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      a₀ * oneDimRadialWeight m p c (x i₀) * partialMultiIndex α₀ φ x) volume := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        a₀ * oneDimRadialWeight m p c (x i₀) * partialMultiIndex α₀ φ x) :=
      (continuous_const.mul
        ((continuous_oneDimRadialWeight hm c).comp (EuclideanSpace.proj i₀).continuous)).mul
        (continuous_partialMultiIndex_single i₀ hφ_diff)
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_partialMultiIndex_single i₀ hφ_supp).mul_left
  rw [integral_eq_integral_coordEmbed i₀ hRHS_int, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    oneDim_rhs_slice_eq i₀ a₀ c hφ_diff hφ_supp y)

private lemma weak_inequality_of_pointwise_domination {n m p : ℕ} (hm : 1 ≤ m) (i₀ : Fin n)
    {a₀ c : ℝ}
    {a : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha_def : ∀ α x ζ, a α x ζ =
      if α = singleMultiIndex n i₀ m then (Real.sign (x i₀)) ^ m * a₀ * ζ else 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_def : ∀ x,
      u x = |x i₀| ^ m * (1 + |x i₀|) ^ p * Real.exp (c * |x i₀| + Real.exp |x i₀|))
    {rhs : EuclideanSpace ℝ (Fin n) → ℝ} (hrhs_cont : Continuous rhs)
    (hrhs_pos : ∀ t : ℝ, 0 < t →
      rhs (coordEmbed n i₀ (fun _ ↦ 0) t) ≤ a₀ * iteratedDeriv m (oneDimProfilePos m p c) t)
    (hrhs_radial : ∀ x : EuclideanSpace ℝ (Fin n),
      rhs x = rhs (coordEmbed n i₀ (fun _ ↦ 0) |x i₀|))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) :
    (∫ x, rhs x * φ x) ≤
      (-1 : ℝ) ^ m * ∫ x, ∑ α ∈ multiIndices n m, a α x (u x) * partialMultiIndex α φ x := by
  have hLHS_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ rhs x * φ x) volume :=
    (hrhs_cont.mul hφ_diff.continuous).integrable_of_hasCompactSupport hφ_supp.mul_left
  let α₀ : MultiIndex n := singleMultiIndex n i₀ m
  have hRHS_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      a₀ * oneDimRadialWeight m p c (x i₀) * partialMultiIndex α₀ φ x) volume := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        a₀ * oneDimRadialWeight m p c (x i₀) * partialMultiIndex α₀ φ x) :=
      (continuous_const.mul
        ((continuous_oneDimRadialWeight hm c).comp (EuclideanSpace.proj i₀).continuous)).mul
        (continuous_partialMultiIndex_single i₀ hφ_diff)
    exact hc.integrable_of_hasCompactSupport
      (hasCompactSupport_partialMultiIndex_single i₀ hφ_supp).mul_left
  rw [integral_eq_integral_coordEmbed i₀ hLHS_int,
    weak_rhs_ibp_identity hm i₀ a₀ c ha_def hu_def hφ_diff hφ_supp]
  have hRHS_y_int : Integrable (fun y : {j : Fin n // j ≠ i₀} → ℝ ↦
      (∫ t in Set.Iio (0 : ℝ), a₀ * iteratedDeriv m (oneDimProfileNeg m p c) t *
        φ (coordEmbed n i₀ y t)) +
      (∫ t in Set.Ioi (0 : ℝ), a₀ * iteratedDeriv m (oneDimProfilePos m p c) t *
        φ (coordEmbed n i₀ y t))) volume := by
    have heq_y : (fun y : {j : Fin n // j ≠ i₀} → ℝ ↦
        (∫ t in Set.Iio (0 : ℝ), a₀ * iteratedDeriv m (oneDimProfileNeg m p c) t *
          φ (coordEmbed n i₀ y t)) +
        (∫ t in Set.Ioi (0 : ℝ), a₀ * iteratedDeriv m (oneDimProfilePos m p c) t *
          φ (coordEmbed n i₀ y t))) =
        fun y : {j : Fin n // j ≠ i₀} → ℝ ↦
          (-1 : ℝ) ^ m * ∫ t : ℝ, a₀ * oneDimRadialWeight m p c (coordEmbed n i₀ y t i₀) *
            partialMultiIndex α₀ φ (coordEmbed n i₀ y t) := by
      ext y; exact (oneDim_rhs_slice_eq i₀ a₀ c hφ_diff hφ_supp y).symm
    rw [heq_y]
    exact (integrable_comp_coordEmbed i₀ hRHS_int).integral_prod_right.const_mul _
  refine integral_mono (integrable_comp_coordEmbed i₀ hLHS_int).integral_prod_right hRHS_y_int
    fun y ↦ ?_
  dsimp only
  have hcont_emb : Continuous (coordEmbed n i₀ y) := by
    have hline : coordEmbed n i₀ y =
        fun t : ℝ ↦ coordEmbed n i₀ y 0 + t • EuclideanSpace.single i₀ (1 : ℝ) := by
      funext t; exact coordEmbed_eq_add_smul n i₀ y t
    rw [hline]; fun_prop
  have hslice_int : Integrable (fun t : ℝ ↦ rhs (coordEmbed n i₀ y t) * φ (coordEmbed n i₀ y t))
      volume :=
    ((hrhs_cont.comp hcont_emb).mul
      (contDiff_slice i₀ hφ_diff y).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_slice i₀ hφ_supp y).mul_left
  have hsplit_lhs :
      (∫ t : ℝ, rhs (coordEmbed n i₀ y t) * φ (coordEmbed n i₀ y t)) =
        (∫ t in Set.Iio (0 : ℝ), rhs (coordEmbed n i₀ y t) * φ (coordEmbed n i₀ y t)) +
          (∫ t in Set.Ioi (0 : ℝ), rhs (coordEmbed n i₀ y t) * φ (coordEmbed n i₀ y t)) := by
    rw [← setIntegral_univ, ← Set.Iio_union_Ici,
      setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hslice_int.integrableOn
        hslice_int.integrableOn, integral_Ici_eq_integral_Ioi]
  rw [hsplit_lhs]
  refine add_le_add ?_ ?_
  · have hpos_int : IntegrableOn (fun t : ℝ ↦
        a₀ * iteratedDeriv m (oneDimProfileNeg m p c) t * φ (coordEmbed n i₀ y t))
        (Set.Iio (0 : ℝ)) volume :=
      ((continuous_const.mul ((contDiff_oneDimProfileNeg m p c).continuous_iteratedDeriv m
        le_top)).mul (contDiff_slice i₀ hφ_diff y).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_slice i₀ hφ_supp y).mul_left |>.integrableOn
    refine setIntegral_mono_on hslice_int.integrableOn hpos_int measurableSet_Iio fun t ht ↦ ?_
    have hpt : rhs (coordEmbed n i₀ y t) ≤ a₀ * iteratedDeriv m (oneDimProfileNeg m p c) t := by
      rw [hrhs_radial (coordEmbed n i₀ y t), coordEmbed_apply_self, abs_of_neg (Set.mem_Iio.mp ht),
        iteratedDeriv_oneDimProfileNeg_eq_reflect]
      exact hrhs_pos (-t) (neg_pos.mpr (Set.mem_Iio.mp ht))
    exact mul_le_mul_of_nonneg_right hpt (hφ_nonneg _)
  · have hpos_int : IntegrableOn (fun t : ℝ ↦
        a₀ * iteratedDeriv m (oneDimProfilePos m p c) t * φ (coordEmbed n i₀ y t))
        (Set.Ioi (0 : ℝ)) volume :=
      ((continuous_const.mul ((contDiff_oneDimProfilePos m p c).continuous_iteratedDeriv m
        le_top)).mul (contDiff_slice i₀ hφ_diff y).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_slice i₀ hφ_supp y).mul_left |>.integrableOn
    refine setIntegral_mono_on hslice_int.integrableOn hpos_int measurableSet_Ioi fun t ht ↦ ?_
    have hpt : rhs (coordEmbed n i₀ y t) ≤ a₀ * iteratedDeriv m (oneDimProfilePos m p c) t := by
      rw [hrhs_radial (coordEmbed n i₀ y t), coordEmbed_apply_self, abs_of_pos (Set.mem_Ioi.mp ht)]
      exact hrhs_pos t (Set.mem_Ioi.mp ht)
    exact mul_le_mul_of_nonneg_right hpt (hφ_nonneg _)

end IntegrationAndFubini

section SharpnessAndCounterexample

private lemma singleAxisCoeff_caratheodory {n m : ℕ} (i₀ : Fin n) {a₀ A : ℝ}
    (ha₀ : 0 < a₀) (ha₀A : a₀ ≤ A) (hA : 0 < A) (α : MultiIndex n) :
    (∀ ζ : ℝ, Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      if α = singleMultiIndex n i₀ m then (Real.sign (x i₀)) ^ m * a₀ * ζ else 0)) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), Continuous (fun ζ : ℝ ↦
      if α = singleMultiIndex n i₀ m then (Real.sign (x i₀)) ^ m * a₀ * ζ else 0)) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (ζ : ℝ),
      |if α = singleMultiIndex n i₀ m then (Real.sign (x i₀)) ^ m * a₀ * ζ else 0| ≤ A * |ζ|) := by
  refine ⟨fun ζ ↦ ?_, fun x ↦ ?_, fun x ζ ↦ ?_⟩
  · split_ifs
    · exact (((measurable_real_sign.comp
        (EuclideanSpace.proj i₀).continuous.measurable).pow_const m).mul
        measurable_const).mul measurable_const
    · exact measurable_const
  · split_ifs
    · exact continuous_const.mul continuous_id
    · exact continuous_const
  · split_ifs
    · rw [abs_mul, abs_mul, abs_pow, abs_of_pos ha₀]
      have hsign_le : |Real.sign (x i₀)| ≤ 1 := by
        rcases lt_trichotomy (x i₀) 0 with hneg | hzero | hpos
        · rw [Real.sign_of_neg hneg, abs_neg, abs_one]
        · rw [hzero, Real.sign_zero, abs_zero]; exact zero_le_one
        · rw [Real.sign_of_pos hpos, abs_one]
      calc
        |Real.sign (x i₀)| ^ m * a₀ * |ζ|
          ≤ 1 ^ m * a₀ * |ζ| := by gcongr
        _ = a₀ * |ζ| := by ring
        _ ≤ A * |ζ| := mul_le_mul_of_nonneg_right ha₀A (abs_nonneg ζ)
    · rw [abs_zero]
      exact mul_nonneg hA.le (abs_nonneg ζ)

/-- Sharpness of the critical condition `ν₁ + ν₂ > m₁ + m₂` (Example 2.2 of `arXiv:2507.10495`):
for all integers `n, m₁, m₂ ≥ 1` and real numbers `ν₁, ν₂ ≥ 0` satisfying `ν₁ + ν₂ ≤ m₁ + m₂`,
there exist linear Carathéodory coefficients `a, b` and a non-trivial weak solution `(u₁, u₂)`
of the system with logarithmic nonlinearities `f_i(ζ) = ζ * (log(e + ζ))^{ν_i}`. -/
theorem example_2_2_sharpness (n m₁ m₂ : ℕ) (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (ν₁ ν₂ : ℝ) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    (hsum : ν₁ + ν₂ ≤ (m₁ : ℝ) + (m₂ : ℝ)) :
    ∃ (a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
      (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ)
      (a₀ b₀ A : ℝ),
      0 < a₀ ∧ 0 < b₀ ∧ 0 < A ∧
      HasLinearCaratheodoryBound n m₁ m₂ a b A ∧
      IsWeakSolution n m₁ m₂ a b
        (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν₁)
        (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν₂)
        u₁ u₂ ∧
      ¬ IsTrivialSolution u₁ u₂ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let c₁ : ℝ := max 0 (ν₁ - (m₁ : ℝ))
  let c₂ : ℝ := max 0 ((m₁ : ℝ) - ν₁)
  have hc₁ : 0 ≤ c₁ := le_max_left 0 _
  have hc₂ : 0 ≤ c₂ := le_max_left 0 _
  have hc_diff : c₂ - c₁ = (m₁ : ℝ) - ν₁ := by
    dsimp [c₁, c₂]
    rcases le_or_gt ν₁ (m₁ : ℝ) with hle | hgt
    · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_right (sub_nonneg.mpr hgt.le), max_eq_left (sub_nonpos.mpr hgt.le)]; ring
  have hmatch₁ : c₂ + ν₁ ≤ (m₁ : ℝ) + c₁ := by linarith
  have hmatch₂ : c₁ + ν₂ ≤ (m₂ : ℝ) + c₂ := by linarith
  let a₀ : ℝ := (2 + 2 * (m₁ : ℝ) + (m₂ : ℝ) + c₂) ^ ν₁ * (2 * Real.exp 1) ^ m₁
  let b₀ : ℝ := (2 + 2 * (m₂ : ℝ) + (m₁ : ℝ) + c₁) ^ ν₂ * (2 * Real.exp 1) ^ m₂
  let A : ℝ := max a₀ b₀
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; positivity
  have hA_pos : 0 < A := lt_of_lt_of_le ha₀_pos (le_max_left a₀ b₀)
  let α₀ : MultiIndex n := singleMultiIndex n i₀ m₁
  let β₀ : MultiIndex n := singleMultiIndex n i₀ m₂
  let a : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun α x ζ ↦ if α = α₀ then (Real.sign (x i₀)) ^ m₁ * a₀ * ζ else 0
  let b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun β x ζ ↦ if β = β₀ then (Real.sign (x i₀)) ^ m₂ * b₀ * ζ else 0
  let U₁ : ℝ → ℝ := fun t ↦ |t| ^ m₁ * (1 + |t|) ^ m₂ * Real.exp (c₁ * |t| + Real.exp |t|)
  let U₂ : ℝ → ℝ := fun t ↦ |t| ^ m₂ * (1 + |t|) ^ m₁ * Real.exp (c₂ * |t| + Real.exp |t|)
  let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ U₁ (x i₀)
  let u₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ U₂ (x i₀)
  let f₁ : ℝ → ℝ := fun ζ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν₁
  let f₂ : ℝ → ℝ := fun ζ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ ν₂
  refine ⟨a, b, u₁, u₂, a₀, b₀, A, ha₀_pos, hb₀_pos, hA_pos, ?_, ?_, ?_⟩
  · refine ⟨hA_pos,
      fun α _ ↦ ⟨(singleAxisCoeff_caratheodory i₀ ha₀_pos (le_max_left _ _) hA_pos α).1,
        Filter.Eventually.of_forall
          (singleAxisCoeff_caratheodory i₀ ha₀_pos (le_max_left _ _) hA_pos α).2.1⟩,
      fun β _ ↦ ⟨(singleAxisCoeff_caratheodory i₀ hb₀_pos (le_max_right _ _) hA_pos β).1,
        Filter.Eventually.of_forall
          (singleAxisCoeff_caratheodory i₀ hb₀_pos (le_max_right _ _) hA_pos β).2.1⟩,
      Filter.Eventually.of_forall fun x ζ ↦
        ⟨fun α _ ↦ (singleAxisCoeff_caratheodory i₀ ha₀_pos (le_max_left _ _) hA_pos α).2.2 x ζ,
         fun β _ ↦ (singleAxisCoeff_caratheodory i₀ hb₀_pos (le_max_right _ _) hA_pos β).2.2 x ζ⟩⟩
  · have hU₁_cont : Continuous U₁ := by unfold U₁; fun_prop
    have hU₂_cont : Continuous U₂ := by unfold U₂; fun_prop
    have hu₁_cont : Continuous u₁ := hU₁_cont.comp (EuclideanSpace.proj i₀).continuous
    have hu₂_cont : Continuous u₂ := hU₂_cont.comp (EuclideanSpace.proj i₀).continuous
    have hf₁_cont : Continuous (fun x ↦ f₁ |u₂ x|) :=
      (isConvexNonlinearity_id_mul_log_rpow ν₁ hν₁).continuousOn.comp_continuous hu₂_cont.abs
        (fun x ↦ Set.mem_Ici.mpr (abs_nonneg _))
    have hf₂_cont : Continuous (fun x ↦ f₂ |u₁ x|) :=
      (isConvexNonlinearity_id_mul_log_rpow ν₂ hν₂).continuousOn.comp_continuous hu₁_cont.abs
        (fun x ↦ Set.mem_Ici.mpr (abs_nonneg _))
    refine ⟨hu₁_cont.locallyIntegrable, hu₂_cont.locallyIntegrable,
      hf₁_cont.locallyIntegrable, hf₂_cont.locallyIntegrable, ?_, ?_⟩
    · intro φ hφ_diff hφ_supp hφ_nonneg
      refine weak_inequality_of_pointwise_domination hm₁ i₀ (fun _ _ _ ↦ rfl)
        (fun _ ↦ rfl) hf₁_cont (fun t ht ↦ ?_) (fun x ↦ ?_) hφ_diff hφ_supp hφ_nonneg
      · have hU₂_eq : |u₂ (coordEmbed n i₀ (fun _ ↦ 0) t)| =
            t ^ m₂ * (1 + t) ^ m₁ * Real.exp (c₂ * t + Real.exp t) := by
          dsimp [u₂, U₂]; rw [coordEmbed_apply_self, abs_of_pos ht, abs_of_pos (by positivity)]
        dsimp [f₁]; rw [hU₂_eq]
        exact pointwise_nonlin_le_profilePos hm₁ hν₁ hc₁ hc₂ hmatch₁ ht
      · dsimp [u₂, U₂]; rw [coordEmbed_apply_self, abs_abs]
    · intro φ hφ_diff hφ_supp hφ_nonneg
      refine weak_inequality_of_pointwise_domination hm₂ i₀ (fun _ _ _ ↦ rfl)
        (fun _ ↦ rfl) hf₂_cont (fun t ht ↦ ?_) (fun x ↦ ?_) hφ_diff hφ_supp hφ_nonneg
      · have hU₁_eq : |u₁ (coordEmbed n i₀ (fun _ ↦ 0) t)| =
            t ^ m₁ * (1 + t) ^ m₂ * Real.exp (c₁ * t + Real.exp t) := by
          dsimp [u₁, U₁]; rw [coordEmbed_apply_self, abs_of_pos ht, abs_of_pos (by positivity)]
        dsimp [f₂]; rw [hU₁_eq]
        exact pointwise_nonlin_le_profilePos hm₂ hν₂ hc₂ hc₁ hmatch₂ ht
      · dsimp [u₁, U₁]; rw [coordEmbed_apply_self, abs_abs]
  · rintro ⟨hu₁_zero, _⟩
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    let boxPi : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (-r) r)
    let boxEuc : Set (EuclideanSpace ℝ (Fin n)) := (piLpMeasEquiv n) ⁻¹' boxPi
    have hbox_pos : 0 < volume boxEuc := by
      have hmp : MeasurePreserving (piLpMeasEquiv n) volume volume :=
        PiLp.volume_preserving_ofLp (Fin n)
      rw [hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
        Real.volume_pi_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)))
    have hae_pos : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ∈ boxEuc → 0 < u₁ x := by
      have hnull : volume {x : EuclideanSpace ℝ (Fin n) | x i₀ = 0} = 0 := by
        have hpre : {x : EuclideanSpace ℝ (Fin n) | x i₀ = 0} =
            (splitCoordMeasEquiv n i₀) ⁻¹' ({0} ×ˢ Set.univ) := by
          ext x; change (x i₀ = 0) ↔ (x i₀ ∈ ({0} : Set ℝ) ∧ _); simp
        rw [hpre, (measurePreserving_splitCoordMeasEquiv n i₀).measure_preimage
          ((MeasurableSet.singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
          Measure.prod_prod, Real.volume_singleton, zero_mul]
      have hae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x i₀ ≠ 0 := by
        rw [ae_iff]; simpa only [Classical.not_not] using hnull
      filter_upwards [hae_ne] with x hx _
      dsimp [u₁, U₁]; have habs : 0 < |x i₀| := abs_pos.mpr hx; positivity
    have hae_eq0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ∈ boxEuc → u₁ x = 0 := by
      filter_upwards [hu₁_zero] with x hx _; exact hx
    have hempty : volume boxEuc = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (hae_pos.and hae_eq0))
      exact fun himp ↦ (himp.1 hx).ne' (himp.2 hx)
    exact hbox_pos.ne' hempty

/-- Counterexample to the literal radial exponent `(m₁ - ν₁ + m₂) |x₁|` stated in Example 2.2
of `arXiv:2507.10495` (lines 440–459): for `n = m₁ = m₂ = 1`, `ν₁ = ν₂ = 0`, and any `a₀ > 0`,
`u₁(x₁) = |x₁| exp(exp |x₁|)` and `u₂(x₁) = |x₁| exp(2 |x₁|) exp(exp |x₁|)` cannot satisfy
the first weak differential inequality `(1.2)` because `a₀ (1 + x₁ exp x₁) < x₁ exp(2 x₁)` for
sufficiently large `x₁ > 0`. -/
theorem example_2_2_literal_formula_fails (a₀ : ℝ) (ha₀ : 0 < a₀) :
    let i₀ : Fin 1 := 0
    let a : MultiIndex 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun α x ζ ↦
        if α = (fun j : Fin 1 ↦ if j = i₀ then 1 else 0) then
          (if 0 < x i₀ then (1 : ℝ) else if x i₀ < 0 then -1 else 0) * a₀ * ζ
        else 0
    let b : MultiIndex 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun β x ζ ↦
        if β = (fun j : Fin 1 ↦ if j = i₀ then 1 else 0) then
          (if 0 < x i₀ then (1 : ℝ) else if x i₀ < 0 then -1 else 0) * ζ
        else 0
    let u₁ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ |x i₀| * Real.exp (Real.exp |x i₀|)
    let u₂ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ |x i₀| * Real.exp (((1 : ℝ) - 0 + 1) * |x i₀|) * Real.exp (Real.exp |x i₀|)
    ¬ IsWeakSolution 1 1 1 a b
      (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ (0 : ℝ))
      (fun ζ : ℝ ↦ ζ * (Real.log (Real.exp 1 + ζ)) ^ (0 : ℝ))
      u₁ u₂ := by
  intro i₀ a b u₁ u₂ hweak
  obtain ⟨_, _, _, _, hfirst, _⟩ := hweak
  set x₀ : ℝ := max 2 (2 * a₀ + 2)
  have hx₀_ge2 : 2 ≤ x₀ := le_max_left _ _
  have hx₀_ge_a : 2 * a₀ + 2 ≤ x₀ := le_max_right _ _
  let center : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ x₀)
  let bump : ContDiffBump center := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    bump.contDiff
  have hweak_bump := hfirst bump hb_diff bump.hasCompactSupport (fun _ ↦ bump.nonneg)
  have ha_eq : ∀ α x ζ, a α x ζ =
      if α = singleMultiIndex 1 i₀ 1 then (Real.sign (x i₀)) ^ 1 * a₀ * ζ else 0 := by
    intro α x ζ
    by_cases hα : α = singleMultiIndex 1 i₀ 1
    · have hα' : α = (fun j : Fin 1 ↦ if j = i₀ then 1 else 0) := hα
      dsimp [a]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα' h), ite_eq_left_iff.mpr (fun h ↦ absurd hα h)]
      rcases lt_trichotomy (x i₀) 0 with hneg | hzero | hpos
      · rw [Real.sign_of_neg hneg, ite_eq_right_iff.mpr (fun h ↦ absurd hneg (not_lt.mpr h.le)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]; ring
      · rw [hzero, Real.sign_zero]; simp
      · rw [Real.sign_of_pos hpos, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]; ring
    · have hα' : α ≠ (fun j : Fin 1 ↦ if j = i₀ then 1 else 0) := hα
      dsimp [a]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα'), ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]
  have hu₁_eq : ∀ x,
      u₁ x = |x i₀| ^ 1 * (1 + |x i₀|) ^ 0 * Real.exp (0 * |x i₀| + Real.exp |x i₀|) := fun x ↦ by
    dsimp [u₁]; ring_nf
  rw [weak_rhs_ibp_identity le_rfl i₀ a₀ 0 ha_eq hu₁_eq hb_diff bump.hasCompactSupport]
    at hweak_bump
  have heq_f : ∀ x : EuclideanSpace ℝ (Fin 1),
      |u₂ x| * (Real.log (Real.exp 1 + |u₂ x|)) ^ (0 : ℝ) * bump x =
        |x i₀| * Real.exp (2 * |x i₀|) * Real.exp (Real.exp |x i₀|) * bump x := fun x ↦ by
    have hu₂_nonneg : 0 ≤ u₂ x := by dsimp [u₂]; positivity
    rw [abs_of_nonneg hu₂_nonneg, Real.rpow_zero, mul_one]; dsimp [u₂]; ring_nf
  simp_rw [heq_f] at hweak_bump
  let y₀ : {j : Fin 1 // j ≠ i₀} → ℝ := fun j ↦ absurd (Fin.eq_zero j.1) j.2
  have hLHS_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      |x i₀| * Real.exp (2 * |x i₀|) * Real.exp (Real.exp |x i₀|) * bump x) volume := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
        |x i₀| * Real.exp (2 * |x i₀|) * Real.exp (Real.exp |x i₀|) * bump x) := by fun_prop
    exact hc.integrable_of_hasCompactSupport bump.hasCompactSupport.mul_left
  rw [integral_eq_integral_coordEmbed i₀ hLHS_int] at hweak_bump
  have hunique : ∀ g : ({j : Fin 1 // j ≠ i₀} → ℝ) → ℝ,
      (∫ y : {j : Fin 1 // j ≠ i₀} → ℝ, g y) = g y₀ := fun g ↦ by
    have : IsEmpty {j : Fin 1 // j ≠ i₀} := ⟨fun j ↦ j.2 (Fin.eq_zero j.1)⟩
    have huniv : volume.real (Set.univ : Set ({j : Fin 1 // j ≠ i₀} → ℝ)) = 1 := by
      simp [Measure.real, volume_pi]
    rw [integral_unique, huniv, one_smul]
    congr 1
  rw [hunique, hunique] at hweak_bump
  simp_rw [coordEmbed_apply_self] at hweak_bump
  have hbump_vanish_le : ∀ t : ℝ, t ≤ x₀ - 1 → bump (coordEmbed 1 i₀ y₀ t) = 0 := by
    intro t ht
    have hnot : coordEmbed 1 i₀ y₀ t ∉ Metric.ball center 1 := by
      rw [Metric.mem_ball, not_lt]
      have hcomp : ‖(coordEmbed 1 i₀ y₀ t - center).ofLp i₀‖ ≤
          ‖coordEmbed 1 i₀ y₀ t - center‖ := PiLp.norm_apply_le (coordEmbed 1 i₀ y₀ t - center) i₀
      rw [Real.norm_eq_abs, PiLp.sub_apply, coordEmbed_apply_self, abs_sub_comm] at hcomp
      rw [dist_eq_norm]
      have hc0 : center i₀ = x₀ := rfl
      rw [hc0] at hcomp
      linarith [le_abs_self (x₀ - t)]
    exact Function.notMem_support.mp fun hmem ↦ hnot (bump.support_eq ▸ hmem)
  have hIio_zero : (∫ t in Set.Iio (0 : ℝ), a₀ * iteratedDeriv 1 (oneDimProfileNeg 1 0 0) t *
      bump (coordEmbed 1 i₀ y₀ t)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [hbump_vanish_le t (by linarith [Set.mem_Iio.mp ht]), mul_zero]
  rw [hIio_zero, zero_add] at hweak_bump
  let lhs : ℝ → ℝ := fun t ↦
    |t| * Real.exp (2 * |t|) * Real.exp (Real.exp |t|) * bump (coordEmbed 1 i₀ y₀ t)
  let rhs : ℝ → ℝ := fun t ↦
    a₀ * iteratedDeriv 1 (oneDimProfilePos 1 0 0) t * bump (coordEmbed 1 i₀ y₀ t)
  have hlhs_cont : Continuous lhs := by
    dsimp [lhs]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      |t| * Real.exp (2 * |t|) * Real.exp (Real.exp |t|)).mul
      (contDiff_slice i₀ hb_diff y₀).continuous
  have hlhs_int : Integrable lhs volume :=
    hlhs_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_slice i₀ bump.hasCompactSupport y₀).mul_left
  have hLHS_Ioi : (∫ t : ℝ, lhs t) = ∫ t in Set.Ioi (0 : ℝ), lhs t := by
    have hneg_zero : (∫ t in Set.Iio (0 : ℝ), lhs t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        dsimp [lhs]; rw [hbump_vanish_le t (by linarith [Set.mem_Iio.mp ht]), mul_zero]
    rw [← setIntegral_univ, ← Set.Iio_union_Ici,
      setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
        hlhs_int.integrableOn hlhs_int.integrableOn,
      hneg_zero, zero_add, integral_Ici_eq_integral_Ioi]
  change (∫ t : ℝ, lhs t) ≤ ∫ t in Set.Ioi (0 : ℝ), rhs t at hweak_bump
  rw [hLHS_Ioi] at hweak_bump
  have hderiv1_eq : ∀ t : ℝ,
      iteratedDeriv 1 (oneDimProfilePos 1 0 0) t =
        (1 + t * Real.exp t) * Real.exp (Real.exp t) := fun t ↦ by
    rw [iteratedDeriv_one]
    have hfn : oneDimProfilePos 1 0 0 = fun s : ℝ ↦ s * Real.exp (Real.exp s) := by
      ext s; simp [oneDimProfilePos, expExpProfile]
    rw [hfn]
    have hd : HasDerivAt (fun s : ℝ ↦ s * Real.exp (Real.exp s))
        (1 * Real.exp (Real.exp t) + t * (Real.exp (Real.exp t) * Real.exp t)) t :=
      (hasDerivAt_id t).mul ((Real.hasDerivAt_exp (Real.exp t)).comp t (Real.hasDerivAt_exp t))
    rw [hd.deriv]; ring
  have hrhs_cont : Continuous rhs :=
    (continuous_const.mul ((contDiff_oneDimProfilePos 1 0 0).continuous_iteratedDeriv 1 le_top)).mul
      (contDiff_slice i₀ hb_diff y₀).continuous
  have hrhs_int : IntegrableOn rhs (Set.Ioi (0 : ℝ)) volume :=
    (hrhs_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_slice i₀ bump.hasCompactSupport y₀).mul_left).integrableOn
  have hgap_pos : ∀ {t : ℝ}, 2 * a₀ + 1 < t →
      a₀ * (1 + t * Real.exp t) < t * Real.exp (2 * t) := by
    intro t ht
    have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
    have hexp_gt : 2 * a₀ + 1 < Real.exp t :=
      lt_of_lt_of_le ht (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp t))
    have h1 : 1 + t * Real.exp t ≤ 2 * (t * Real.exp t) := by nlinarith
    have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add, two_mul]
    rw [h2]; nlinarith
  have hdiff_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (lhs - rhs) t := by
    intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    dsimp [lhs, rhs]
    by_cases ht_small : t ≤ x₀ - 1
    · simp [hbump_vanish_le t ht_small]
    · push Not at ht_small
      rw [abs_of_pos ht_pos, hderiv1_eq t]
      have hfac :
          t * Real.exp (2 * t) * Real.exp (Real.exp t) * bump (coordEmbed 1 i₀ y₀ t) -
            a₀ * ((1 + t * Real.exp t) * Real.exp (Real.exp t)) * bump (coordEmbed 1 i₀ y₀ t) =
          (t * Real.exp (2 * t) - a₀ * (1 + t * Real.exp t)) *
            Real.exp (Real.exp t) * bump (coordEmbed 1 i₀ y₀ t) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hgap_pos (by linarith)).le)
        (Real.exp_pos _).le) bump.nonneg
  have hdiff_int_le : (∫ t in Set.Ioi (0 : ℝ), (lhs - rhs) t) ≤ 0 := by
    have hsub : (∫ t in Set.Ioi (0 : ℝ), (lhs - rhs) t) =
        (∫ t in Set.Ioi (0 : ℝ), lhs t) - (∫ t in Set.Ioi (0 : ℝ), rhs t) :=
      integral_sub hlhs_int.integrableOn hrhs_int
    linarith
  have hdiff_ae0 : (lhs - rhs) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hlhs_int.integrableOn.sub hrhs_int)).mp
      (le_antisymm hdiff_int_le (setIntegral_nonneg measurableSet_Ioi hdiff_nonneg))
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall hdiff_nonneg
  have hx₀_mem : x₀ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hzero_at_x₀ : (lhs - rhs) x₀ = 0 := by
    by_contra hne
    have hpos0 : 0 < (lhs - rhs) x₀ := lt_of_le_of_ne (hdiff_nonneg x₀ hx₀_mem) (Ne.symm hne)
    have hev_pos : ∀ᶠ t in nhds x₀, t ∈ Set.Ioi (0 : ℝ) ∧ 0 < (lhs - rhs) t :=
      (isOpen_Ioi.eventually_mem hx₀_mem).and
        (continuousAt_const.eventually_lt (hlhs_cont.sub hrhs_cont).continuousAt hpos0)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_pos
    have hnull : volume (Metric.ball x₀ δ) = 0 := by
      have hsub_ae : Metric.ball x₀ δ ⊆ Set.Ioi (0 : ℝ) ∩ {t | (lhs - rhs) t ≠ 0} := fun t ht ↦
        ⟨(hball (Real.dist_eq t x₀ ▸ ht)).1, (hball (Real.dist_eq t x₀ ▸ ht)).2.ne'⟩
      have hae0 : volume (Set.Ioi (0 : ℝ) ∩ {t | (lhs - rhs) t ≠ 0}) = 0 := by
        have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) {t | (lhs - rhs) t ≠ 0} = 0 := hdiff_ae0
        rwa [Measure.restrict_apply' measurableSet_Ioi, Set.inter_comm] at h1
      exact measure_mono_null hsub_ae hae0
    exact (Metric.measure_ball_pos volume x₀ hδ).ne' hnull
  have hbump_pos : 0 < bump (coordEmbed 1 i₀ y₀ x₀) := by
    have heq_c : coordEmbed 1 i₀ y₀ x₀ = center := by ext j; fin_cases j; rfl
    rw [heq_c]; exact bump.pos_of_mem_ball (Metric.mem_ball_self zero_lt_one)
  dsimp [lhs, rhs] at hzero_at_x₀
  rw [abs_of_pos hx₀_mem, hderiv1_eq x₀] at hzero_at_x₀
  have hfactor0 :
      (x₀ * Real.exp (2 * x₀) - a₀ * (1 + x₀ * Real.exp x₀)) *
        Real.exp (Real.exp x₀) * bump (coordEmbed 1 i₀ y₀ x₀) = 0 := by linarith
  have hpos_prod :
      0 < (x₀ * Real.exp (2 * x₀) - a₀ * (1 + x₀ * Real.exp x₀)) *
        Real.exp (Real.exp x₀) * bump (coordEmbed 1 i₀ y₀ x₀) :=
    mul_pos (mul_pos (sub_pos.mpr (hgap_pos (by linarith))) (Real.exp_pos _)) hbump_pos
  linarith

end SharpnessAndCounterexample

end Papers.arxiv_2507_10495

end
