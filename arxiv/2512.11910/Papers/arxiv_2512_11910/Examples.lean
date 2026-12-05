module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import Papers.arxiv_2512_11910.AlgebraicIdentities
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Worked Examples: Gaussian Moments and Example 1

Formalizes the Gaussian moment helpers and Section 3, Example 1 (Equations (15)–(18)) of
`arXiv:2512.11910v1`:

- `integral_sq_mul_exp_neg_mul_sq`: `∫ x, x^2 * exp (-b * x^2) = √(π / b) / (2 * b)` for `b > 0`.
- `integral_pow_four_mul_exp_neg_mul_sq`:
  `∫ x, x^4 * exp (-b * x^2) = 3 * √(π / b) / (4 * b^2)` for `b > 0`.
- `example1_partial_fraction`: partial-fraction decomposition
  `t * (t^2 - a) / (t^2 - b) = t - ((a - b)/2)/(t - √b) - ((a - b)/2)/(t + √b)`.
- `example1_integral_eq_reduced`: reduction of `I_1` to
  `∫ t, t^2 * exp(-(t - ((a-b)/2)/(t - √b) - ((a-b)/2)/(t + √b))^2)` via `x = v^2` and `v = 1/t`.
- `example1_integral_I1`: evaluation
  `I_1 = ∫_{0}^{∞} x^{-5/2} exp(-x^{-1} ((1 - a x) / (1 - b x))^2) dx = √π (a - b + 1/2)`
  for `0 < b < a`.

## Main declarations

- `Papers.«arxiv-2512.11910».integral_sq_mul_exp_neg_mul_sq`: second Gaussian moment.
- `Papers.«arxiv-2512.11910».integral_pow_four_mul_exp_neg_mul_sq`: fourth Gaussian moment.
- `Papers.«arxiv-2512.11910».example1A`: residues `((a - b) / 2, (a - b) / 2)` for Example 1.
- `Papers.«arxiv-2512.11910».example1B`: poles `(-√b, √b)` for Example 1.
- `Papers.«arxiv-2512.11910».example1_partial_fraction`: partial-fraction identity (Equation (17)).
- `Papers.«arxiv-2512.11910».example1_integral_eq_reduced`: reduction of `I_1` to the full-line
  meromorphic-reduction integral (Equations (15)–(17)).
- `Papers.«arxiv-2512.11910».example1_integral_I1`: evaluation of `I_1` (Equations (15)–(18)).

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 3, Example 1
  (Equations (15)–(18)).

## Source discrepancies

None.
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology Real

public section

private lemma integrable_pow_two_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)

private lemma integrable_pow_four_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 4 * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 4) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp

private lemma integrable_pow_three_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 3 * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 3) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp

private lemma integrable_id_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 1) (by norm_num)

private lemma continuous_deriv_glasserBranch {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) :
    Continuous (deriv (glasserBranch a b ha hb j)) := by
  have heq : deriv (glasserBranch a b ha hb j) =
      fun u : ℝ =>
        (1 + ∑ k : Fin n, a k / (glasserBranch a b ha hb j u - b k) ^ 2)⁻¹ := by
    ext u
    exact (hasDerivAt_glasserBranch ha hb j u).deriv
  rw [heq]
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun u : ℝ => ∑ k ∈ s, a k / (glasserBranch a b ha hb j u - b k) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k t hk ih =>
      have hterm : Continuous (fun u : ℝ => a k / (glasserBranch a b ha hb j u - b k) ^ 2) :=
        continuous_const.div (((continuous_glasserBranch ha hb j).sub continuous_const).pow 2)
          fun u => pow_ne_zero 2 (sub_ne_zero.mpr (notMem_range_of_mem_glasserInterval hb
            (glasserBranch_mem_interval ha hb j u) k))
      have heq_s : (fun u : ℝ => ∑ i ∈ insert k t, a i / (glasserBranch a b ha hb j u - b i) ^ 2) =
          fun u : ℝ => a k / (glasserBranch a b ha hb j u - b k) ^ 2 +
            ∑ i ∈ t, a i / (glasserBranch a b ha hb j u - b i) ^ 2 := by
        ext u; exact Finset.sum_insert hk
      rw [heq_s]
      exact hterm.add ih
  refine Continuous.inv₀ (continuous_const.add (hsum Finset.univ)) fun u => ?_
  have hpos : 0 < 1 + ∑ k : Fin n, a k / (glasserBranch a b ha hb j u - b k) ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ =>
      div_nonneg (le_of_lt (ha k)) (sq_nonneg _))
  exact ne_of_gt hpos

/-- Second Gaussian moment `∫ x, x^2 * exp (-b * x^2) = √(π / b) / (2 * b)` for `b > 0`. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  let u : ℝ → ℝ := fun x => x
  let u' : ℝ → ℝ := fun _ => 1
  let v : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2)
  let v' : ℝ → ℝ := fun x => -2 * b * x * Real.exp (-b * x ^ 2)
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => hasDerivAt_id x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (-b)
    convert h1.exp using 1
    dsimp [v']; ring
  have huv' : Integrable (u * v') := by
    have heq : (u * v') = fun x : ℝ => (-2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
      ext x; dsimp [u, v']; ring
    rw [heq]; exact (integrable_pow_two_mul_exp_neg_mul_sq hb).const_mul _
  have hu'v : Integrable (u' * v) := by
    have heq : (u' * v) = fun x : ℝ => Real.exp (-b * x ^ 2) := by
      ext x; dsimp [u', v]; ring
    rw [heq]; exact integrable_exp_neg_mul_sq hb
  have huv : Integrable (u * v) := integrable_id_mul_exp_neg_mul_sq hb
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : ∫ x : ℝ, u x * v' x = (-2 * b) * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) := by
    have heq : (fun x : ℝ => u x * v' x) =
        fun x : ℝ => (-2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
      ext x; dsimp [u, v']; ring
    rw [heq, integral_const_mul]
  have hrhs : ∫ x : ℝ, u' x * v x = Real.sqrt (Real.pi / b) := by
    have heq : (fun x : ℝ => u' x * v x) = fun x : ℝ => Real.exp (-b * x ^ 2) := by
      ext x; dsimp [u', v]; ring
    rw [heq, integral_gaussian b]
  rw [hlhs, hrhs] at hibp
  have hb_ne : b ≠ 0 := ne_of_gt hb
  field_simp at hibp ⊢
  linarith

/-- Fourth Gaussian moment `∫ x, x^4 * exp (-b * x^2) = 3 * √(π / b) / (4 * b^2)` for `b > 0`. -/
theorem integral_pow_four_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = 3 * Real.sqrt (Real.pi / b) / (4 * b ^ 2) := by
  let u : ℝ → ℝ := fun x => x ^ 3
  let u' : ℝ → ℝ := fun x => 3 * x ^ 2
  let v : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2)
  let v' : ℝ → ℝ := fun x => -2 * b * x * Real.exp (-b * x ^ 2)
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := by
    intro x _
    convert hasDerivAt_pow 3 x using 1
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (-b)
    convert h1.exp using 1
    dsimp [v']; ring
  have huv' : Integrable (u * v') := by
    have heq : (u * v') = fun x : ℝ => (-2 * b) * (x ^ 4 * Real.exp (-b * x ^ 2)) := by
      ext x; dsimp [u, v']; ring
    rw [heq]; exact (integrable_pow_four_mul_exp_neg_mul_sq hb).const_mul _
  have hu'v : Integrable (u' * v) := by
    have heq : (u' * v) = fun x : ℝ => 3 * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
      ext x; dsimp [u', v]; ring
    rw [heq]; exact (integrable_pow_two_mul_exp_neg_mul_sq hb).const_mul _
  have huv : Integrable (u * v) := integrable_pow_three_mul_exp_neg_mul_sq hb
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : ∫ x : ℝ, u x * v' x = (-2 * b) * ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) := by
    have heq : (fun x : ℝ => u x * v' x) =
        fun x : ℝ => (-2 * b) * (x ^ 4 * Real.exp (-b * x ^ 2)) := by
      ext x; dsimp [u, v']; ring
    rw [heq, integral_const_mul]
  have hrhs : ∫ x : ℝ, u' x * v x = 3 * (Real.sqrt (Real.pi / b) / (2 * b)) := by
    have heq : (fun x : ℝ => u' x * v x) = fun x : ℝ => 3 * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
      ext x; dsimp [u', v]; ring
    rw [heq, integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb]
  rw [hlhs, hrhs] at hibp
  have hb_ne : b ≠ 0 := ne_of_gt hb
  field_simp at hibp ⊢
  linarith

/-! ### Section 3, Example 1 (Equations (15)–(18)) -/

/-- Residues `((a - b) / 2, (a - b) / 2)` for Example 1 (`EIMT.tex`, Equation (17)). -/
noncomputable def example1A (a b : ℝ) : Fin 2 → ℝ := fun _ => (a - b) / 2

/-- Poles `(-√b, √b)` for Example 1 (`EIMT.tex`, Equation (17)). -/
noncomputable def example1B (b : ℝ) : Fin 2 → ℝ := ![-Real.sqrt b, Real.sqrt b]

private lemma example1A_pos {a b : ℝ} (hba : b < a) : ∀ k : Fin 2, 0 < example1A a b k := by
  intro _; dsimp [example1A]; linarith

private lemma example1B_strictMono {b : ℝ} (hb : 0 < b) : StrictMono (example1B b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example1B]

/-- Partial-fraction decomposition in Example 1 (Equation (17) of `EIMT.tex`):
`t * (t^2 - a) / (t^2 - b) = t - ((a - b)/2)/(t - √b) - ((a - b)/2)/(t + √b)`. -/
theorem example1_partial_fraction {a b t : ℝ} (hb : 0 < b) (ht1 : t ≠ Real.sqrt b)
    (ht2 : t ≠ -Real.sqrt b) :
    t * ((t ^ 2 - a) / (t ^ 2 - b)) =
      glasserMap 2 (example1A a b) (example1B b) t := by
  rw [glasserMap_apply, Fin.sum_univ_two]
  dsimp [example1A, example1B]
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
  have h1 : t - Real.sqrt b ≠ 0 := sub_ne_zero.mpr ht1
  have h2 : t - -Real.sqrt b ≠ 0 := sub_ne_zero.mpr ht2
  have hden : t ^ 2 - b ≠ 0 := by
    have hfac : t ^ 2 - b = (t - Real.sqrt b) * (t - -Real.sqrt b) := by
      calc
        t ^ 2 - b = t ^ 2 - Real.sqrt b ^ 2 := by rw [hsq]
        _ = (t - Real.sqrt b) * (t - -Real.sqrt b) := by ring
    rw [hfac]; exact mul_ne_zero h1 h2
  field_simp
  linear_combination 2 * t * (a - b) * hsq

private lemma example1_integrable {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Integrable
      (fun t : ℝ => t ^ 2 * Real.exp (-glasserMap 2 (example1A a b) (example1B b) t ^ 2)) := by
  have heq : (fun t : ℝ => t ^ 2 * Real.exp (-glasserMap 2 (example1A a b) (example1B b) t ^ 2)) =
      fun t : ℝ => t ^ 2 * Real.exp (-1 * (glasserMap 2 (example1A a b) (example1B b) t) ^ 2) := by
    ext t; ring_nf
  rw [heq]
  have ha := example1A_pos hba
  have hb_mono := example1B_strictMono hb
  rw [integrable_iff_integrableOn_glasserInterval hb_mono]
  intro j
  rw [integrableOn_glasserInterval_iff ha hb_mono j]
  have hdom : Integrable (fun u : ℝ =>
      deriv (glasserBranch (example1A a b) (example1B b) ha hb_mono j) u *
        (glasserBranch (example1A a b) (example1B b) ha hb_mono j u ^ 2 *
          Real.exp (-1 * u ^ 2))) := by
    refine Integrable.mono'
      ((integrable_pow_two_mul_exp_neg_mul_sq zero_lt_one).add
        ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (a - b)))
      ?_ ?_
    · refine ((continuous_deriv_glasserBranch ha hb_mono j).mul
        (((continuous_glasserBranch ha hb_mono j).pow 2).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u => ?_
      have hterm_nonneg : ∀ i : Fin 3,
          0 ≤ glasserBranch (example1A a b) (example1B b) ha hb_mono i u ^ 2 *
            deriv (glasserBranch (example1A a b) (example1B b) ha hb_mono i) u := fun i =>
        mul_nonneg (sq_nonneg _) (le_of_lt (deriv_glasserBranch_pos ha hb_mono i u))
      have hle_sum : glasserBranch (example1A a b) (example1B b) ha hb_mono j u ^ 2 *
          deriv (glasserBranch (example1A a b) (example1B b) ha hb_mono j) u ≤
          ∑ i : Fin 3, glasserBranch (example1A a b) (example1B b) ha hb_mono i u ^ 2 *
            deriv (glasserBranch (example1A a b) (example1B b) ha hb_mono i) u :=
        Finset.single_le_sum (fun i _ => hterm_nonneg i) (Finset.mem_univ j)
      rw [sum_branch_pow_mul_deriv_eq_weightPoly ha hb_mono 2 u,
        glasserWeightPoly_two_eq, glasserCoeffAlpha_one] at hle_sum
      simp only [eval_add, eval_pow, eval_X, eval_C, Fin.sum_univ_two, example1A] at hle_sum
      have hab : (a - b) / 2 + (a - b) / 2 = a - b := by ring
      rw [hab] at hle_sum
      have hnonneg_prod : 0 ≤ deriv (glasserBranch (example1A a b) (example1B b) ha hb_mono j) u *
          (glasserBranch (example1A a b) (example1B b) ha hb_mono j u ^ 2 *
            Real.exp (-1 * u ^ 2)) :=
        mul_nonneg (le_of_lt (deriv_glasserBranch_pos ha hb_mono j u))
          (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_prod]
      dsimp only [Pi.add_apply]
      nlinarith [Real.exp_pos (-1 * u ^ 2)]
  refine hdom.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [glasserMap_glasserBranch]

/-- **Example 1 reduction (Equations (15)–(17) of `EIMT.tex`)**:
For `0 < b < a`, the substitutions `x = v^2` and `v = 1/t` together with evenness reduce `I_1`
to the full-line meromorphic-reduction integral
`∫ t, t^2 * exp(-(t - ((a-b)/2)/(t - √b) - ((a-b)/2)/(t + √b))^2)`. -/
theorem example1_integral_eq_reduced {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (∫ x : ℝ in Ioi 0,
      x ^ (-(5 : ℝ) / 2) * Real.exp (-x⁻¹ * ((1 - a * x) / (1 - b * x)) ^ 2)) =
      ∫ t : ℝ, t ^ 2 * Real.exp (-glasserMap 2 (example1A a b) (example1B b) t ^ 2) := by
  have hint_full := example1_integrable hb hba
  -- Step 1 (Equation (17)): half-line integral is half of the even full-line integral
  have hhalf_t : 2 * ∫ t : ℝ in Ioi 0,
      t ^ 2 * Real.exp (-glasserMap 2 (example1A a b) (example1B b) t ^ 2) =
      ∫ t : ℝ, t ^ 2 * Real.exp (-glasserMap 2 (example1A a b) (example1B b) t ^ 2) := by
    have hfull_split := (integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_full).symm
    rw [compl_Iic] at hfull_split
    have heven_u : ∀ t : ℝ,
        glasserMap 2 (example1A a b) (example1B b) (-t) =
          -glasserMap 2 (example1A a b) (example1B b) t := by
      intro t
      simp only [glasserMap_apply, Fin.sum_univ_two, example1A, example1B,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiv1 : (a - b) / 2 / (-t - -Real.sqrt b) =
          -((a - b) / 2 / (t - Real.sqrt b)) := by
        rw [← div_neg]; congr 1; ring
      have hdiv2 : (a - b) / 2 / (-t - Real.sqrt b) =
          -((a - b) / 2 / (t - -Real.sqrt b)) := by
        rw [← div_neg]; congr 1; ring
      rw [hdiv1, hdiv2]
      ring
    have hic_eq : (∫ t : ℝ in Iic 0,
        t ^ 2 * Real.exp (-glasserMap 2 (example1A a b) (example1B b) t ^ 2)) =
        ∫ t : ℝ in Ioi 0,
          t ^ 2 * Real.exp (-glasserMap 2 (example1A a b) (example1B b) t ^ 2) := by
      rw [← neg_zero, ← integral_comp_neg_Ioi]
      congr 1
      · simp
      · ext t; rw [heven_u]; ring_nf
    linarith
  -- Step 2 (Equations (16) -> (17)): substitution v = 1 / t on Ioi 0
  have hstep_vt : (∫ v : ℝ in Ioi 0,
      2 * (v ^ (-(4 : ℝ)) * Real.exp (-((1 - a * v ^ 2) / (v * (1 - b * v ^ 2))) ^ 2))) =
      2 * ∫ t : ℝ in Ioi 0,
        t ^ 2 * Real.exp (-glasserMap 2 (example1A a b) (example1B b) t ^ 2) := by
    rw [integral_const_mul]
    congr 1
    let φ : ℝ → ℝ := fun t => -t⁻¹
    have himg : φ '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext y; simp only [mem_image, mem_Ioi, mem_Iio, φ]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact neg_lt_zero.mpr (inv_pos.mpr ht)
      · intro hy; refine ⟨-y⁻¹, neg_pos.mpr (inv_lt_zero.mpr hy), ?_⟩; simp
    have hmono : MonotoneOn φ (Ioi 0) := by
      intro x hx y hy hxy
      dsimp [φ]
      exact neg_le_neg (inv_anti₀ hx hxy)
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (t ^ (-2 : ℤ)) (Ioi 0) t := by
      intro t ht
      have h1 := (hasDerivAt_inv (ne_of_gt ht)).neg
      convert h1.hasDerivWithinAt using 1
      rw [zpow_neg, zpow_two]; ring
    let g : ℝ → ℝ := fun y =>
      (-y) ^ (-(4 : ℝ)) * Real.exp (-((1 - a * (-y) ^ 2) / ((-y) * (1 - b * (-y) ^ 2))) ^ 2)
    have hjac :=
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hderiv hmono g
    rw [himg] at hjac
    have hiio_eq : ∫ y : ℝ in Iio 0, g y =
        ∫ v : ℝ in Ioi 0, v ^ (-(4 : ℝ)) *
          Real.exp (-((1 - a * v ^ 2) / (v * (1 - b * v ^ 2))) ^ 2) := by
      have hiic : Iio (0 : ℝ) =ᵐ[volume] Iic (0 : ℝ) := Iio_ae_eq_Iic
      rw [setIntegral_congr_set hiic, ← neg_zero, ← integral_comp_neg_Ioi]
      congr 1
      · simp
      · ext v
        change (- -v) ^ (-(4 : ℝ)) *
          Real.exp (-((1 - a * (- -v) ^ 2) / ((- -v) * (1 - b * (- -v) ^ 2))) ^ 2) = _
        simp only [neg_neg]
    rw [← hiio_eq, hjac]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hne_sqrt : ({Real.sqrt b} : Set ℝ)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [hne_sqrt] with t ht_ne ht_pos
    have ht0 : t ≠ 0 := ne_of_gt ht_pos
    have htsq : t ≠ Real.sqrt b := by simpa using ht_ne
    have ht_gt : 0 < t := ht_pos
    have htsq_neg : t ≠ -Real.sqrt b := by linarith [Real.sqrt_nonneg b]
    dsimp [g, φ]
    simp only [neg_neg]
    have hpow4 : (t⁻¹) ^ (-(4 : ℝ)) = t ^ (4 : ℕ) := by
      rw [show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, inv_zpow, zpow_neg,
        inv_inv]
      norm_cast
    have hzpow2 : t ^ (-2 : ℤ) = (t ^ (2 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hpow4, hzpow2]
    have hrat : (1 - a * t⁻¹ ^ 2) / (t⁻¹ * (1 - b * t⁻¹ ^ 2)) =
        t * ((t ^ 2 - a) / (t ^ 2 - b)) := by
      have hden1 : t ^ 2 - b ≠ 0 := by
        have hfac : t ^ 2 - b = (t - Real.sqrt b) * (t - -Real.sqrt b) := by
          calc
            t ^ 2 - b = t ^ 2 - Real.sqrt b ^ 2 := by rw [Real.sq_sqrt (le_of_lt hb)]
            _ = (t - Real.sqrt b) * (t - -Real.sqrt b) := by ring
        rw [hfac]; exact mul_ne_zero (sub_ne_zero.mpr htsq) (sub_ne_zero.mpr htsq_neg)
      field_simp
    rw [hrat, example1_partial_fraction hb htsq htsq_neg]
    have ht2_ne : t ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 ht0
    field_simp
  -- Step 3 (Equation (15) -> (16)): substitution x = v^2 on Ioi 0
  have hstep_xv : (∫ x : ℝ in Ioi 0,
      x ^ (-(5 : ℝ) / 2) * Real.exp (-x⁻¹ * ((1 - a * x) / (1 - b * x)) ^ 2)) =
      ∫ v : ℝ in Ioi 0,
        2 * (v ^ (-(4 : ℝ)) * Real.exp (-((1 - a * v ^ 2) / (v * (1 - b * v ^ 2))) ^ 2)) := by
    let ψ : ℝ → ℝ := fun v => v ^ 2
    have himg : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext x; simp only [mem_image, mem_Ioi, ψ]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact sq_pos_of_pos hv
      · intro hx; exact ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, Real.sq_sqrt (le_of_lt hx)⟩
    have hmono : MonotoneOn ψ (Ioi 0) := by
      intro x hx y hy hxy; dsimp [ψ]; nlinarith [le_of_lt hx]
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (2 * v) (Ioi 0) v := by
      intro v _; convert (hasDerivAt_pow 2 v).hasDerivWithinAt using 1; ring
    have hjac := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hderiv hmono
      (fun x : ℝ => x ^ (-(5 : ℝ) / 2) * Real.exp (-x⁻¹ * ((1 - a * x) / (1 - b * x)) ^ 2))
    rw [himg] at hjac
    rw [hjac]
    refine setIntegral_congr_ae measurableSet_Ioi (Filter.Eventually.of_forall fun v hv => ?_)
    have hv_pos : 0 < v := hv
    have hv_ne : v ≠ 0 := ne_of_gt hv_pos
    change (2 * v) * ((v ^ 2) ^ (-(5 : ℝ) / 2) *
      Real.exp (-(v ^ 2)⁻¹ * ((1 - a * v ^ 2) / (1 - b * v ^ 2)) ^ 2)) = _
    have hrpow : (v ^ 2) ^ (-(5 : ℝ) / 2) = v ^ (-(5 : ℝ)) := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_mul (le_of_lt hv_pos)]
      norm_num
    have hrpow_mul : v * v ^ (-(5 : ℝ)) = v ^ (-(4 : ℝ)) := by
      calc
        v * v ^ (-(5 : ℝ)) = v ^ (1 : ℝ) * v ^ (-(5 : ℝ)) := by rw [Real.rpow_one]
        _ = v ^ ((1 : ℝ) + -(5 : ℝ)) := (Real.rpow_add hv_pos 1 (-5)).symm
        _ = v ^ (-(4 : ℝ)) := by norm_num
    rw [hrpow]
    have hexp_arg : -(v ^ 2)⁻¹ * ((1 - a * v ^ 2) / (1 - b * v ^ 2)) ^ 2 =
        -((1 - a * v ^ 2) / (v * (1 - b * v ^ 2))) ^ 2 := by
      field_simp
    rw [hexp_arg]
    calc
      2 * v * (v ^ (-(5 : ℝ)) * Real.exp (-((1 - a * v ^ 2) / (v * (1 - b * v ^ 2))) ^ 2)) =
          2 * ((v * v ^ (-(5 : ℝ))) *
            Real.exp (-((1 - a * v ^ 2) / (v * (1 - b * v ^ 2))) ^ 2)) := by ring
      _ = 2 * (v ^ (-(4 : ℝ)) *
            Real.exp (-((1 - a * v ^ 2) / (v * (1 - b * v ^ 2))) ^ 2)) := by rw [hrpow_mul]
  rw [hstep_xv, hstep_vt, hhalf_t]

/-- **Example 1 of `EIMT.tex` (Equations (15)–(18))**:
For `0 < b < a`,
`I_1 = ∫_{x ∈ (0, ∞)} x^(-5/2) * exp(-x⁻¹ * ((1 - a * x) / (1 - b * x))^2) = √π * (a - b + 1/2)`. -/
theorem example1_integral_I1 {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (∫ x : ℝ in Ioi 0,
      x ^ (-(5 : ℝ) / 2) * Real.exp (-x⁻¹ * ((1 - a * x) / (1 - b * x)) ^ 2)) =
      Real.sqrt Real.pi * (a - b + 1 / 2) := by
  have ha := example1A_pos hba
  have hint_full := example1_integrable hb hba
  have hred := glasser_integral_deg_two (fun k => le_of_lt (ha k))
    (F := fun y : ℝ => Real.exp (-y ^ 2)) hint_full
  have halpha : ∑ k : Fin 2, example1A a b k = a - b := by
    simp [example1A]; ring
  rw [halpha] at hred
  have hsplit : ∫ x : ℝ, (x ^ 2 + (a - b)) * Real.exp (-x ^ 2) =
      (∫ x : ℝ, x ^ 2 * Real.exp (-1 * x ^ 2)) +
        (a - b) * ∫ x : ℝ, Real.exp (-1 * x ^ 2) := by
    have h1 : (fun x : ℝ => (x ^ 2 + (a - b)) * Real.exp (-x ^ 2)) =
        fun x : ℝ => x ^ 2 * Real.exp (-1 * x ^ 2) + (a - b) * Real.exp (-1 * x ^ 2) := by
      ext x; ring_nf
    rw [h1, integral_add (integrable_pow_two_mul_exp_neg_mul_sq zero_lt_one)
      ((integrable_exp_neg_mul_sq zero_lt_one).const_mul _), integral_const_mul]
  rw [example1_integral_eq_reduced hb hba, hred, hsplit,
    integral_sq_mul_exp_neg_mul_sq zero_lt_one, integral_gaussian 1, div_one]
  ring

end

end Papers.arxiv_2512_11910
