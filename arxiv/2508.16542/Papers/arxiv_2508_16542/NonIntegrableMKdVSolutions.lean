module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "A Novel Approach to
   find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and
   Integrable mKdV Equations", arXiv:2508.16542 (v1), https://arxiv.org/abs/2508.16542v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16542.NonIntegrableMKdV
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Section 4.1 (Solutions): Exact Coupled Non-Integrable mKdV Solutions

This module completes Section 4.1 (`Example 1`) of Prakash Kumar Das, *A Novel Approach to find
Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and Integrable
mKdV Equations* (`arXiv:2508.16542v1`, `mvp.tex:426-515`) under standard Lean axioms:

- Exact closed-form solutions `Solution-1`, `Solution-2`, and `Solution-3` (`\eqref{mip4}`–
  `\eqref{mip6}`, `ex1Sol1`–`ex1Sol3`) with strict denominator positivity;
- Exact `PowerSeriesInverse` truncation and geometric-tail summation (`ex1Set1_trunc_sol`,
  `ex1Set2_trunc_sol`, `ex1Set3_trunc_sol`, `\eqref{mip3}`);
- Smoothness (`ContDiff ℝ ⊤`), exact ODE verification (`IsNonIntegrableMKdVODE`), exact PDE
  verification (`IsNonIntegrableMKdVPDE`), Case 1 localized decay (`\sigma_1 > 0`), and Case 2
  reflection invariance (`\xi \mapsto -\xi`, `mvp.tex:514-515`).

## Main declarations

- `Papers.arxiv_2508_16542.ex1Sol1`, `ex1Sol2`, `ex1Sol3`,
  `ex1Sol1_denom_pos`, `ex1Sol2_denom_pos`, `ex1Sol3_denom_pos`.
- `Papers.arxiv_2508_16542.ex1Set1_trunc_sol`, `ex1Set2_trunc_sol`, `ex1Set3_trunc_sol`.
- `Papers.arxiv_2508_16542.ex1Sol1_contDiff`, `ex1Sol2_contDiff`, `ex1Sol3_contDiff`,
  `ex1Sol1_ode`, `ex1Sol2_ode`, `ex1Sol3_ode`, `ex1Sol1_pde`, `ex1Sol2_pde`, `ex1Sol3_pde`.
- `Papers.arxiv_2508_16542.ex1Sol1_tendsto_atBot`–`ex1Sol3_tendsto_atTop`,
  `isNonIntegrableMKdVODE_neg`, `isNonIntegrableMKdVPDE_neg`,
  `ex1Sol1_neg_ode`–`ex1Sol3_neg_ode`, `ex1Sol1_neg_pde`–`ex1Sol3_neg_pde`,
  `ex1Sol1_neg_tendsto_atTop`–`ex1Sol3_neg_tendsto_atBot`.

## Source correspondence

- `\eqref{mip3}` (`mvp.tex:426-451`): `ex1Set1_trunc_sol`, `ex1Set2_trunc_sol`,
  `ex1Set3_trunc_sol`.
- `\eqref{mip4}`–`\eqref{mip6}` (`mvp.tex:453-513`): `ex1Sol1`–`ex1Sol3`,
  `ex1Sol1_ode`–`ex1Sol3_ode`, `ex1Sol1_pde`–`ex1Sol3_pde`.
- Case 2 reflection (`mvp.tex:514-515`): `isNonIntegrableMKdVODE_neg`, `isNonIntegrableMKdVPDE_neg`,
  `ex1Sol1_neg_ode`–`ex1Sol3_neg_ode`, `ex1Sol1_neg_pde`–`ex1Sol3_neg_pde`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16542

open Filter Topology

private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private lemma contDiff_deriv_of_three {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    ContDiff ℝ 2 (deriv F) := by
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hF
  exact hF.2.2

private lemma contDiff_deriv2_of_three {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) :
    ContDiff ℝ 1 (deriv (deriv F)) := by
  have hF' := contDiff_deriv_of_three hF
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hF'
  exact hF'.2.2

private lemma deriv_comp_affine {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (a b t : ℝ) :
    deriv (fun s ↦ F (a * s + b)) t = a * deriv F (a * t + b) := by
  have h1 : HasDerivAt F (deriv F (a * t + b)) (a * t + b) :=
    (hF.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s ↦ a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using (h1.comp t h2).deriv

private lemma iteratedDeriv3_comp_affine {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) (a b x : ℝ) :
    iteratedDeriv 3 (fun s ↦ F (a * s + b)) x = a ^ 3 * iteratedDeriv 3 F (a * x + b) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hF'1 : ContDiff ℝ 1 (deriv F) := (contDiff_deriv_of_three hF).of_le (by norm_num)
  have hd1 : deriv (fun s ↦ F (a * s + b)) = fun s ↦ a * deriv F (a * s + b) := by
    ext s; exact deriv_comp_affine hF1 a b s
  have hd2 : deriv (deriv (fun s ↦ F (a * s + b))) =
      fun s ↦ a ^ 2 * deriv (deriv F) (a * s + b) := by
    ext s; rw [hd1, deriv_const_mul_field, deriv_comp_affine hF'1 a b s]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    hd2, deriv_const_mul_field, deriv_comp_affine (contDiff_deriv2_of_three hF) a b x]
  ring

/-! ### Exact closed-form solutions `\eqref{mip4}`–`\eqref{mip6}` and Case 1 / Case 2 decay -/

/-- Exact solution `Solution-1` (`\eqref{mip4}`, `mvp.tex:453-471`) from `Set-1`. -/
noncomputable def ex1Sol1 (α σ₁ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      (-4 * α ^ 2 * σ₁ ^ 2 - 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
    8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      -(4 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
    4 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      (4 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁))]

@[simp]
theorem ex1Sol1_apply (α σ₁ c₃ ξ : ℝ) :
    ex1Sol1 α σ₁ c₃ ξ =
      ![8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          (-4 * α ^ 2 * σ₁ ^ 2 - 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
        8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          -(4 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
        4 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          (4 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁))] := by rfl

/-- Exact solution `Solution-2` (`\eqref{mip5}`, `mvp.tex:474-495`) from `Set-2`. -/
noncomputable def ex1Sol2 (α σ₁ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      (16 * α ^ 2 * σ₁ ^ 2 + 7 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
    144 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      (48 * α ^ 2 * σ₁ ^ 2 + 21 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
    16 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      (16 * α ^ 2 * σ₁ ^ 2 + 7 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁))]

@[simp]
theorem ex1Sol2_apply (α σ₁ c₃ ξ : ℝ) :
    ex1Sol2 α σ₁ c₃ ξ =
      ![8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          (16 * α ^ 2 * σ₁ ^ 2 + 7 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
        144 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          (48 * α ^ 2 * σ₁ ^ 2 + 21 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
        16 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          (16 * α ^ 2 * σ₁ ^ 2 + 7 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁))] := by rfl

/-- Exact solution `Solution-3` (`\eqref{mip6}`, `mvp.tex:498-511`) from `Set-3`. -/
noncomputable def ex1Sol3 (α σ₁ c₃ ξ : ℝ) : Fin 3 → ℝ :=
  ![8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      (8 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
    8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      (8 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
    8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
      (8 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁))]

@[simp]
theorem ex1Sol3_apply (α σ₁ c₃ ξ : ℝ) :
    ex1Sol3 α σ₁ c₃ ξ =
      ![8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          (8 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
        8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          (8 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)),
        8 * α ^ 2 * σ₁ ^ 2 * c₃ * Real.exp (ξ * σ₁) /
          (8 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁))] := by rfl

/-- Strict positivity of the denominator in `ex1Sol1` (`\eqref{mip4}`). -/
theorem ex1Sol1_denom_pos {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    0 < 4 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁) :=
  add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- Strict positivity of the denominators in `ex1Sol2` (`\eqref{mip5}`). -/
theorem ex1Sol2_denom_pos {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    0 < 16 * α ^ 2 * σ₁ ^ 2 + 7 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁) ∧
    0 < 48 * α ^ 2 * σ₁ ^ 2 + 21 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁) :=
  ⟨add_pos_of_pos_of_nonneg (by positivity) (by positivity),
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)⟩

/-- Strict positivity of the denominator in `ex1Sol3` (`\eqref{mip6}`). -/
theorem ex1Sol3_denom_pos {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    0 < 8 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁) :=
  add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-! ### Exact `PowerSeriesInverse` truncation and summation (`\eqref{mip3}`) -/

private lemma quadInv_bridge {c r : ℝ} (hc : c ≠ 0) :
    let b₀ : ℝ := c⁻¹
    let b₂ : ℝ := -c⁻¹ * r
    let a : ℕ → ℝ := fun n ↦ if Even n then c * r ^ (n / 2) else 0
    let B : PowerSeries ℝ := PowerSeries.C b₀ + PowerSeries.C b₂ * PowerSeries.X ^ 2
    PowerSeries.IsMultInverse (PowerSeries.mk a) B ∧
      (∀ n ≥ 3, multInvRec a c⁻¹ n = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n B⁻¹ = a n) ∧
      (∀ ζ : ℝ, |r * ζ ^ 2| < 1 →
        HasSum (fun k : ℕ ↦ c * r ^ k * ζ ^ (2 * k + 1)) (ζ / (b₀ + b₂ * ζ ^ 2))) := by
  intro b₀ b₂ a B
  let b : ℕ → ℝ := fun n ↦ if n = 0 then b₀ else if n = 2 then b₂ else 0
  have hB_sum : B = ∑ n ∈ Finset.range 3, PowerSeries.C (b n) * PowerSeries.X ^ n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp [B, b]
  have hAB : PowerSeries.mk a * B = 1 := by
    ext m
    have hsplit : PowerSeries.mk a * B = PowerSeries.C b₀ * PowerSeries.mk a +
        PowerSeries.C b₂ * (PowerSeries.X ^ 2 * PowerSeries.mk a) := by dsimp [B]; ring
    rw [hsplit, map_add]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    rcases m with _ | _ | k
    · dsimp [a, b₀]; simp [hc]
    · simp [a]
    · have hle : 2 ≤ k + 1 + 1 := by omega
      have hzero : (if k + 1 + 1 = 0 then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ by omega
      have hsub : k + 1 + 1 - 2 = k := by omega
      simp only [hle, ↓reduceIte, hsub, hzero]
      by_cases hk : Even k
      · have hk2 : Even (k + 1 + 1) := by
          rw [add_assoc]; exact Nat.even_add.mpr (iff_of_true hk (by decide : Even 2))
        have hdiv : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
        dsimp [a, b₀, b₂]; simp only [hk, hk2, ↓reduceIte, hdiv, pow_succ]
        field_simp [hc]; ring
      · have hk2 : ¬ Even (k + 1 + 1) := fun h ↦
          hk (by rw [add_assoc] at h; exact (Nat.even_add.mp h).mpr (by decide))
        simp [a, hk, hk2]
  have hca : PowerSeries.constantCoeff (PowerSeries.mk a) ≠ 0 := by simpa [a] using hc
  have hInv : PowerSeries.IsMultInverse (PowerSeries.mk a) B :=
    (PowerSeries.isMultInverse_iff (PowerSeries.mk a) B).mpr ⟨isUnit_iff_ne_zero.mpr hca, hAB⟩
  have hB_eq : B = (PowerSeries.mk a)⁻¹ := eq_inv_of_isMultInverse hInv
  have hRec : ∀ n : ℕ, multInvRec a c⁻¹ n = b n := fun n ↦ by
    have hinv := coeff_inv_eq_multInvRec (PowerSeries.mk a) hca n
    simp only [PowerSeries.coeff_mk, show PowerSeries.constantCoeff (PowerSeries.mk a) = c by
      simp [a]] at hinv
    rw [← hinv, ← hB_eq, hB_sum, map_sum]
    simp_rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases hn : n < 3
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; exact ite_eq_right_iff.mpr fun h ↦ (hkn h.symm).elim
      · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
    · have hbn : b n = 0 := by dsimp [b]; split_ifs <;> first | rfl | omega
      rw [hbn]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk3 : k < 3 := Finset.mem_range.mp hk
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hA_eq : PowerSeries.mk a = B⁻¹ := eq_inv_of_isMultInverse
    ((PowerSeries.isMultInverse_iff B (PowerSeries.mk a)).mpr
      ⟨isUnit_iff_ne_zero.mpr (by simp [B, b₀, inv_ne_zero hc]), by rw [mul_comm, hAB]⟩)
  refine ⟨hInv, fun n hn ↦ by rw [hRec n]; dsimp [b]; split_ifs <;> first | rfl | omega,
    fun n ↦ by rw [← hA_eq, PowerSeries.coeff_mk], fun ζ hrζ ↦ ?_⟩
  have hden_ne : 1 - r * ζ ^ 2 ≠ 0 := sub_ne_zero.mpr (lt_of_abs_lt hrζ).ne'
  have hsum_eq : (∑ n ∈ Finset.range 3, b n * ζ ^ n) = b₀ + b₂ * ζ ^ 2 := by
    simp [Finset.sum_range_succ, b]
  have hBζ_ne : (∑ n ∈ Finset.range 3, b n * ζ ^ n) ≠ 0 := by
    rw [hsum_eq]; dsimp [b₀, b₂]
    rw [show c⁻¹ + (-c⁻¹ * r) * ζ ^ 2 = c⁻¹ * (1 - r * ζ ^ 2) by ring]
    exact mul_ne_zero (inv_ne_zero hc) hden_ne
  have hgeom : HasSum (fun k : ℕ ↦ c * r ^ k * ζ ^ (2 * k)) (c / (1 - r * ζ ^ 2)) := by
    convert (hasSum_geometric_of_abs_lt_one hrζ).mul_left c using 1
    · ext k; rw [mul_pow, pow_mul]; ring
    · rw [div_eq_mul_inv]
  have ha_sum : HasSum (fun n : ℕ ↦ a n * ζ ^ n) (c / (1 - r * ζ ^ 2)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
      mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro n hn
      have hne : ¬ Even n := by rw [even_iff_two_dvd]; rintro ⟨k, rfl⟩; exact hn ⟨k, rfl⟩
      simp [a, hne]
    · convert hgeom using 1; ext k; simp [a]
  have hS := hasSum_eq_inv_sum_range 2
    (fun n hn ↦ by dsimp [b]; split_ifs <;> first | rfl | omega)
    ha_sum (hB_sum ▸ hAB) hBζ_ne
  rw [hsum_eq] at hS
  have hgoal := hgeom.mul_right ζ; rw [hS] at hgoal
  convert hgoal using 1 <;> [ext k; rw [div_eq_mul_inv, mul_comm]]
  rw [pow_succ]; ring

private lemma ex1Set_trunc_of_formulas (α σ₁ c₁ c₂ c₃ : ℝ)
    (hc : ∀ i : Fin 3, ![c₁, c₂, c₃] i ≠ 0) (r : ℝ)
    (sol : ℝ → Fin 3 → ℝ) (ξ : ℝ)
    (ht1 : ∀ i : Fin 3,
      ex1Term1 α σ₁ c₁ c₂ c₃ ξ i = (![c₁, c₂, c₃] i * r) * Real.exp (3 * σ₁ * ξ))
    (ht2 : ∀ i : Fin 3,
      ex1Term2 α σ₁ c₁ c₂ c₃ ξ i = (![c₁, c₂, c₃] i * r ^ 2) * Real.exp (5 * σ₁ * ξ))
    (ht3 : ∀ i : Fin 3,
      ex1Term3 α σ₁ c₁ c₂ c₃ ξ i = (![c₁, c₂, c₃] i * r ^ 3) * Real.exp (7 * σ₁ * ξ))
    (hsol : ∀ i : Fin 3,
      sol ξ i = Real.exp (σ₁ * ξ) /
        ((![c₁, c₂, c₃] i)⁻¹ + (-(![c₁, c₂, c₃] i)⁻¹ * r) * Real.exp (σ₁ * ξ) ^ 2))
    (i : Fin 3) :
    let c : ℝ := ![c₁, c₂, c₃] i
    let a : ℕ → ℝ := fun n ↦ if Even n then c * r ^ (n / 2) else 0
    let B : PowerSeries ℝ := PowerSeries.C c⁻¹ + PowerSeries.C (-c⁻¹ * r) * PowerSeries.X ^ 2
    let ζ : ℝ := Real.exp (σ₁ * ξ)
    let q : ℕ → ℝ := ![ex1QuotCoeffU α σ₁ c₁ c₂ c₃,
      ex1QuotCoeffV α σ₁ c₁ c₂ c₃, ex1QuotCoeffW α σ₁ c₁ c₂ c₃] i
    (∀ k < 4, ex1SeriesVec α σ₁ c₁ c₂ c₃ k ξ i = a (2 * k) * ζ ^ (2 * k + 1)) ∧
      PowerSeries.IsMultInverse (PowerSeries.mk a) B ∧
      (∀ n ≥ 3, multInvRec a c⁻¹ n = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n B⁻¹ = a n) ∧
      sol ξ i = ζ / (c⁻¹ + (-c⁻¹ * r) * ζ ^ 2) ∧
      (|r * ζ ^ 2| < 1 →
        HasSum (fun k : ℕ ↦ a (2 * k) * ζ ^ (2 * k + 1)) (sol ξ i)) ∧
      (∀ n < 5, q n = a n) := by
  obtain ⟨hInv, hRec, hCoeff, hHas⟩ := quadInv_bridge (r := r) (hc i)
  refine ⟨fun k hk ↦ ?_, hInv, hRec, hCoeff, hsol i, fun hrζ ↦ ?_, fun n hn ↦ ?_⟩
  · have hex3 : Real.exp (3 * σ₁ * ξ) = Real.exp (σ₁ * ξ) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hex5 : Real.exp (5 * σ₁ * ξ) = Real.exp (σ₁ * ξ) ^ 5 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hex7 : Real.exp (7 * σ₁ * ξ) = Real.exp (σ₁ * ξ) ^ 7 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · fin_cases i <;> simp [ex1Term0_apply]
    · rw [ex1SeriesVec_one, ht1 i, hex3]; ring
    · rw [ex1SeriesVec_two, ht2 i, hex5]
    · rw [ex1SeriesVec_three, ht3 i, hex7]
  · rw [hsol i]
    convert hHas (Real.exp (σ₁ * ξ)) hrζ using 2 with k; simp
  · have hq2 : ![ex1QuotCoeffU α σ₁ c₁ c₂ c₃, ex1QuotCoeffV α σ₁ c₁ c₂ c₃,
        ex1QuotCoeffW α σ₁ c₁ c₂ c₃] i 2 = ![c₁, c₂, c₃] i * r := by
      have h := ht1 i
      fin_cases i <;>
        exact mul_right_cancel₀ (Real.exp_ne_zero (3 * σ₁ * ξ)) (by simpa [ex1Term1_apply] using h)
    have hq4 : ![ex1QuotCoeffU α σ₁ c₁ c₂ c₃, ex1QuotCoeffV α σ₁ c₁ c₂ c₃,
        ex1QuotCoeffW α σ₁ c₁ c₂ c₃] i 4 = ![c₁, c₂, c₃] i * r ^ 2 := by
      have h := ht2 i
      fin_cases i <;>
        exact mul_right_cancel₀ (Real.exp_ne_zero (5 * σ₁ * ξ)) (by simpa [ex1Term2_apply] using h)
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl
    · fin_cases i <;> simp [ex1QuotCoeffU_apply, ex1QuotCoeffV_apply, ex1QuotCoeffW_apply]
    · fin_cases i <;> simp [ex1QuotCoeffU_apply, ex1QuotCoeffV_apply, ex1QuotCoeffW_apply]
    · simpa using hq2
    · have h3 : ![ex1QuotCoeffU α σ₁ c₁ c₂ c₃, ex1QuotCoeffV α σ₁ c₁ c₂ c₃,
          ex1QuotCoeffW α σ₁ c₁ c₂ c₃] i 3 = 0 := by
        fin_cases i <;> simp [ex1QuotCoeffU_apply, ex1QuotCoeffV_apply, ex1QuotCoeffW_apply]
      rw [h3]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).symm
    · rw [hq4]; exact (ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Even 4) h).symm

/-- `Set-1` (`c₁ = -2c₃`, `c₂ = -2c₃`) truncation and summation bridge via
`PowerSeriesInverse` (`\eqref{ex2eq10}`–`\eqref{mip4}`). -/
theorem ex1Set1_trunc_sol {α σ₁ c₃ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (i : Fin 3) (ξ : ℝ) :
    let c : ℝ := ![-2 * c₃, -2 * c₃, c₃] i
    let r : ℝ := -3 * c₃ ^ 2 / (4 * α ^ 2 * σ₁ ^ 2)
    let a : ℕ → ℝ := fun n ↦ if Even n then c * r ^ (n / 2) else 0
    let B : PowerSeries ℝ := PowerSeries.C c⁻¹ + PowerSeries.C (-c⁻¹ * r) * PowerSeries.X ^ 2
    let ζ : ℝ := Real.exp (σ₁ * ξ)
    let q : ℕ → ℝ := ![ex1QuotCoeffU α σ₁ (-2 * c₃) (-2 * c₃) c₃,
      ex1QuotCoeffV α σ₁ (-2 * c₃) (-2 * c₃) c₃,
      ex1QuotCoeffW α σ₁ (-2 * c₃) (-2 * c₃) c₃] i
    (∀ k < 4, ex1SeriesVec α σ₁ (-2 * c₃) (-2 * c₃) c₃ k ξ i = a (2 * k) * ζ ^ (2 * k + 1)) ∧
      PowerSeries.IsMultInverse (PowerSeries.mk a) B ∧
      (∀ n ≥ 3, multInvRec a c⁻¹ n = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n B⁻¹ = a n) ∧
      ex1Sol1 α σ₁ c₃ ξ i = ζ / (c⁻¹ + (-c⁻¹ * r) * ζ ^ 2) ∧
      (|r * ζ ^ 2| < 1 →
        HasSum (fun k : ℕ ↦ a (2 * k) * ζ ^ (2 * k + 1)) (ex1Sol1 α σ₁ c₃ ξ i)) ∧
      (∀ n < 5, q n = a n) := by
  have hd := (ex1Sol1_denom_pos hα hσ c₃ ξ).ne'
  have hexsq : Real.exp (2 * ξ * σ₁) = Real.exp (σ₁ * ξ) ^ 2 := by
    rw [show 2 * ξ * σ₁ = (2 : ℕ) * (σ₁ * ξ) by push_cast; ring, Real.exp_nat_mul]
  have hnd1 : -4 * α ^ 2 * σ₁ ^ 2 - 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁) ≠ 0 := fun h ↦
    hd (by linarith)
  have hnd2 : -(4 * α ^ 2 * σ₁ ^ 2 + 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁)) ≠ 0 := neg_ne_zero.mpr hd
  rw [hexsq] at hd hnd1 hnd2
  refine ex1Set_trunc_of_formulas α σ₁ (-2 * c₃) (-2 * c₃) c₃
    (fun j ↦ by fin_cases j <;> simp [hc₃])
    (-3 * c₃ ^ 2 / (4 * α ^ 2 * σ₁ ^ 2)) (ex1Sol1 α σ₁ c₃) ξ
    (fun j ↦ by fin_cases j <;> { simp [ex1Term1_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by fin_cases j <;> { simp [ex1Term2_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by fin_cases j <;> { simp [ex1Term3_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by
      fin_cases j
      · simp only [ex1Sol1_apply, Fin.zero_eta, Matrix.cons_val_zero]
        rw [mul_comm ξ σ₁, hexsq]
        have hnd1' : -(α ^ 2 * σ₁ ^ 2 * 4) - c₃ ^ 2 * Real.exp (σ₁ * ξ) ^ 2 * 3 ≠ 0 := by
          convert hnd1 using 1; ring
        have hd' : -(α ^ 2 * σ₁ ^ 2 * 4) + -(c₃ ^ 2 * Real.exp (σ₁ * ξ) ^ 2 * 3) ≠ 0 := by
          convert hnd2 using 1; ring
        field_simp [hα, hσ, hc₃, hd, hnd1', hd']; ring
      · simp only [ex1Sol1_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_comm ξ σ₁, hexsq]
        have hnd2' : -(c₃ ^ 2 * Real.exp (σ₁ * ξ) ^ 2 * 3) + -(α ^ 2 * σ₁ ^ 2 * 4) ≠ 0 := by
          convert hnd2 using 1; ring
        have hd' : -(α ^ 2 * σ₁ ^ 2 * 4) + -(c₃ ^ 2 * Real.exp (σ₁ * ξ) ^ 2 * 3) ≠ 0 := by
          convert hnd2 using 1; ring
        field_simp [hα, hσ, hc₃, hd, hnd2', hd']; ring
      · simp only [ex1Sol1_apply, Fin.reduceFinMk, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [mul_comm ξ σ₁, hexsq]
        field_simp [hα, hσ, hc₃, hd]) i

/-- `Set-2` (`c₁ = c₃/2`, `c₂ = 3c₃`) truncation and summation bridge via
`PowerSeriesInverse` (`\eqref{ex2eq10}`–`\eqref{mip5}`). -/
theorem ex1Set2_trunc_sol {α σ₁ c₃ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (i : Fin 3) (ξ : ℝ) :
    let c : ℝ := ![c₃ / 2, 3 * c₃, c₃] i
    let r : ℝ := -7 * c₃ ^ 2 / (16 * α ^ 2 * σ₁ ^ 2)
    let a : ℕ → ℝ := fun n ↦ if Even n then c * r ^ (n / 2) else 0
    let B : PowerSeries ℝ := PowerSeries.C c⁻¹ + PowerSeries.C (-c⁻¹ * r) * PowerSeries.X ^ 2
    let ζ : ℝ := Real.exp (σ₁ * ξ)
    let q : ℕ → ℝ := ![ex1QuotCoeffU α σ₁ (c₃ / 2) (3 * c₃) c₃,
      ex1QuotCoeffV α σ₁ (c₃ / 2) (3 * c₃) c₃,
      ex1QuotCoeffW α σ₁ (c₃ / 2) (3 * c₃) c₃] i
    (∀ k < 4, ex1SeriesVec α σ₁ (c₃ / 2) (3 * c₃) c₃ k ξ i = a (2 * k) * ζ ^ (2 * k + 1)) ∧
      PowerSeries.IsMultInverse (PowerSeries.mk a) B ∧
      (∀ n ≥ 3, multInvRec a c⁻¹ n = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n B⁻¹ = a n) ∧
      ex1Sol2 α σ₁ c₃ ξ i = ζ / (c⁻¹ + (-c⁻¹ * r) * ζ ^ 2) ∧
      (|r * ζ ^ 2| < 1 →
        HasSum (fun k : ℕ ↦ a (2 * k) * ζ ^ (2 * k + 1)) (ex1Sol2 α σ₁ c₃ ξ i)) ∧
      (∀ n < 5, q n = a n) := by
  obtain ⟨hd1, hd2⟩ := ex1Sol2_denom_pos hα hσ c₃ ξ
  have hexsq : Real.exp (2 * ξ * σ₁) = Real.exp (σ₁ * ξ) ^ 2 := by
    rw [show 2 * ξ * σ₁ = (2 : ℕ) * (σ₁ * ξ) by push_cast; ring, Real.exp_nat_mul]
  have h1 := hd1.ne'; have h2 := hd2.ne'; rw [hexsq] at h1 h2
  refine ex1Set_trunc_of_formulas α σ₁ (c₃ / 2) (3 * c₃) c₃
    (fun j ↦ by fin_cases j <;> simp [hc₃])
    (-7 * c₃ ^ 2 / (16 * α ^ 2 * σ₁ ^ 2)) (ex1Sol2 α σ₁ c₃) ξ
    (fun j ↦ by fin_cases j <;> { simp [ex1Term1_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by fin_cases j <;> { simp [ex1Term2_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by fin_cases j <;> { simp [ex1Term3_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by
      fin_cases j
      · simp only [ex1Sol2_apply, Fin.zero_eta, Matrix.cons_val_zero]
        rw [mul_comm ξ σ₁, hexsq]; field_simp [hα, hσ, hc₃, h1, h2]; ring
      · simp only [ex1Sol2_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_comm ξ σ₁, hexsq]; field_simp [hα, hσ, hc₃, h1, h2]; ring
      · simp only [ex1Sol2_apply, Fin.reduceFinMk, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [mul_comm ξ σ₁, hexsq]; field_simp [hα, hσ, hc₃, h1, h2]) i

/-- `Set-3` (`c₁ = c₃`, `c₂ = c₃`) truncation and summation bridge via
`PowerSeriesInverse` (`\eqref{ex2eq10}`–`\eqref{mip6}`). -/
theorem ex1Set3_trunc_sol {α σ₁ c₃ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (hc₃ : c₃ ≠ 0)
    (i : Fin 3) (ξ : ℝ) :
    let r : ℝ := -3 * c₃ ^ 2 / (8 * α ^ 2 * σ₁ ^ 2)
    let a : ℕ → ℝ := fun n ↦ if Even n then c₃ * r ^ (n / 2) else 0
    let B : PowerSeries ℝ := PowerSeries.C c₃⁻¹ + PowerSeries.C (-c₃⁻¹ * r) * PowerSeries.X ^ 2
    let ζ : ℝ := Real.exp (σ₁ * ξ)
    let q : ℕ → ℝ := ![ex1QuotCoeffU α σ₁ c₃ c₃ c₃,
      ex1QuotCoeffV α σ₁ c₃ c₃ c₃, ex1QuotCoeffW α σ₁ c₃ c₃ c₃] i
    (∀ k < 4, ex1SeriesVec α σ₁ c₃ c₃ c₃ k ξ i = a (2 * k) * ζ ^ (2 * k + 1)) ∧
      PowerSeries.IsMultInverse (PowerSeries.mk a) B ∧
      (∀ n ≥ 3, multInvRec a c₃⁻¹ n = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n B⁻¹ = a n) ∧
      ex1Sol3 α σ₁ c₃ ξ i = ζ / (c₃⁻¹ + (-c₃⁻¹ * r) * ζ ^ 2) ∧
      (|r * ζ ^ 2| < 1 →
        HasSum (fun k : ℕ ↦ a (2 * k) * ζ ^ (2 * k + 1)) (ex1Sol3 α σ₁ c₃ ξ i)) ∧
      (∀ n < 5, q n = a n) := by
  have hd := (ex1Sol3_denom_pos hα hσ c₃ ξ).ne'
  have hexsq : Real.exp (2 * ξ * σ₁) = Real.exp (σ₁ * ξ) ^ 2 := by
    rw [show 2 * ξ * σ₁ = (2 : ℕ) * (σ₁ * ξ) by push_cast; ring, Real.exp_nat_mul]
  rw [hexsq] at hd
  have hc_eq : ![c₃, c₃, c₃] i = c₃ := by fin_cases i <;> rfl
  have h := ex1Set_trunc_of_formulas α σ₁ c₃ c₃ c₃
    (fun j ↦ by fin_cases j <;> simp [hc₃])
    (-3 * c₃ ^ 2 / (8 * α ^ 2 * σ₁ ^ 2)) (ex1Sol3 α σ₁ c₃) ξ
    (fun j ↦ by fin_cases j <;> { simp [ex1Term1_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by fin_cases j <;> { simp [ex1Term2_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by fin_cases j <;> { simp [ex1Term3_apply]; field_simp [hα, hσ]; ring })
    (fun j ↦ by
      fin_cases j
      · simp only [ex1Sol3_apply, Fin.zero_eta, Matrix.cons_val_zero]
        rw [mul_comm ξ σ₁, hexsq]; field_simp [hα, hσ, hc₃, hd]
      · simp only [ex1Sol3_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_comm ξ σ₁, hexsq]; field_simp [hα, hσ, hc₃, hd]
      · simp only [ex1Sol3_apply, Fin.reduceFinMk, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [mul_comm ξ σ₁, hexsq]; field_simp [hα, hσ, hc₃, hd]) i
  simpa only [hc_eq] using h

private noncomputable def sechProfile (A B C σ₁ ξ : ℝ) : ℝ :=
  A * C * Real.exp (σ₁ * ξ) / (A + B * Real.exp (2 * σ₁ * ξ))

private lemma sechProfile_denom_pos {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (σ₁ ξ : ℝ) :
    0 < A + B * Real.exp (2 * σ₁ * ξ) :=
  add_pos_of_pos_of_nonneg hA (by positivity)

private lemma sechProfile_contDiff {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (C σ₁ : ℝ) :
    ContDiff ℝ ⊤ (sechProfile A B C σ₁) :=
  (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).div
    (contDiff_const.add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))))
    (fun ξ ↦ (sechProfile_denom_pos hA hB σ₁ ξ).ne')

private lemma sechProfile_deriv {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (C σ₁ : ℝ) :
    deriv (sechProfile A B C σ₁) = fun ξ ↦
      let z := Real.exp (σ₁ * ξ)
      σ₁ * A * C * z * (A - B * z ^ 2) / (A + B * z ^ 2) ^ 2 := by
  ext ξ
  have hd := (sechProfile_denom_pos hA hB σ₁ ξ).ne'
  have hexp2 : Real.exp (2 * σ₁ * ξ) = Real.exp (σ₁ * ξ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hnum := (((hasDerivAt_id' ξ).const_mul σ₁).exp.const_mul (A * C))
  have hden := (((hasDerivAt_id' ξ).const_mul (2 * σ₁)).exp.const_mul B).const_add A
  have hdq := (hnum.fun_div hden hd).deriv
  change deriv (sechProfile A B C σ₁) ξ = _
  unfold sechProfile
  rw [hdq, hexp2]; field_simp [hd]; ring

private lemma sechProfile_deriv2 {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (C σ₁ : ℝ) :
    deriv (deriv (sechProfile A B C σ₁)) = fun ξ ↦
      let z := Real.exp (σ₁ * ξ)
      σ₁ ^ 2 * A * C * z * (A ^ 2 - 6 * A * B * z ^ 2 + B ^ 2 * z ^ 4) / (A + B * z ^ 2) ^ 3 := by
  rw [sechProfile_deriv hA hB]; ext ξ
  have hd0 : 0 < A + B * Real.exp (σ₁ * ξ) ^ 2 := add_pos_of_pos_of_nonneg hA (by positivity)
  have hz := ((hasDerivAt_id' ξ).const_mul σ₁).exp
  have hz2 := (hasDerivAt_pow 2 (Real.exp (σ₁ * ξ))).comp ξ hz
  have hnum := (hz.const_mul (σ₁ * A * C)).fun_mul
    ((hasDerivAt_const ξ A).fun_sub (hz2.const_mul B))
  have hden := (hasDerivAt_pow 2 (A + B * Real.exp (σ₁ * ξ) ^ 2)).comp ξ
    ((hasDerivAt_const ξ A).fun_add (hz2.const_mul B))
  simp only [Function.comp_def] at hnum hden
  rw [(hnum.fun_div hden (pow_ne_zero 2 hd0.ne')).deriv]; field_simp [hd0.ne']; ring

private lemma sechProfile_scalar_ode {A B C σ₁ α k : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hα : α ≠ 0) (hk : k * A * C ^ 2 = 24 * σ₁ ^ 2 * B * α ^ 2)
    (ξ : ℝ) :
    iteratedDeriv 3 (sechProfile A B C σ₁) ξ - σ₁ ^ 2 * deriv (sechProfile A B C σ₁) ξ +
      k * sechProfile A B C σ₁ ξ ^ 2 * deriv (sechProfile A B C σ₁) ξ / α ^ 2 = 0 := by
  by_cases hC : C = 0
  · subst hC; have hf0 : sechProfile A B 0 σ₁ = fun _ ↦ 0 := by ext s; simp [sechProfile]
    simp [hf0]
  have hd0 : 0 < A + B * Real.exp (σ₁ * ξ) ^ 2 := add_pos_of_pos_of_nonneg hA (by positivity)
  have hexp2 : Real.exp (2 * σ₁ * ξ) = Real.exp (σ₁ * ξ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hd3 : iteratedDeriv 3 (sechProfile A B C σ₁) ξ =
      let z := Real.exp (σ₁ * ξ)
      σ₁ ^ 3 * A * C * z *
        (A ^ 3 - 23 * A ^ 2 * B * z ^ 2 + 23 * A * B ^ 2 * z ^ 4 - B ^ 3 * z ^ 6) /
        (A + B * z ^ 2) ^ 4 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, sechProfile_deriv2 hA hB]
    have hz := ((hasDerivAt_id' ξ).const_mul σ₁).exp
    have hz2 := (hasDerivAt_pow 2 (Real.exp (σ₁ * ξ))).comp ξ hz
    have hz4 := (hasDerivAt_pow 4 (Real.exp (σ₁ * ξ))).comp ξ hz
    have hnum := (hz.const_mul (σ₁ ^ 2 * A * C)).fun_mul
      (((hasDerivAt_const ξ (A ^ 2)).fun_sub (hz2.const_mul (6 * A * B))).fun_add
        (hz4.const_mul (B ^ 2)))
    have hden := (hasDerivAt_pow 3 (A + B * Real.exp (σ₁ * ξ) ^ 2)).comp ξ
      ((hasDerivAt_const ξ A).fun_add (hz2.const_mul B))
    simp only [Function.comp_def] at hnum hden
    rw [(hnum.fun_div hden (pow_ne_zero 3 hd0.ne')).deriv]; field_simp [hd0.ne']; ring
  have hode : A * C ^ 2 * (iteratedDeriv 3 (sechProfile A B C σ₁) ξ -
        σ₁ ^ 2 * deriv (sechProfile A B C σ₁) ξ) +
      24 * σ₁ ^ 2 * B * sechProfile A B C σ₁ ξ ^ 2 * deriv (sechProfile A B C σ₁) ξ = 0 := by
    rw [hd3, sechProfile_deriv hA hB]; dsimp only [sechProfile]; rw [hexp2]
    field_simp [hd0.ne']; ring
  have h1 : A * C ^ 2 * (iteratedDeriv 3 (sechProfile A B C σ₁) ξ -
      σ₁ ^ 2 * deriv (sechProfile A B C σ₁) ξ +
      k * sechProfile A B C σ₁ ξ ^ 2 * deriv (sechProfile A B C σ₁) ξ / α ^ 2) = 0 := by
    have h2 : A * C ^ 2 * (iteratedDeriv 3 (sechProfile A B C σ₁) ξ -
        σ₁ ^ 2 * deriv (sechProfile A B C σ₁) ξ +
        k * sechProfile A B C σ₁ ξ ^ 2 * deriv (sechProfile A B C σ₁) ξ / α ^ 2) =
        (A * C ^ 2 * (iteratedDeriv 3 (sechProfile A B C σ₁) ξ -
          σ₁ ^ 2 * deriv (sechProfile A B C σ₁) ξ) +
          24 * σ₁ ^ 2 * B * sechProfile A B C σ₁ ξ ^ 2 * deriv (sechProfile A B C σ₁) ξ) +
        (k * A * C ^ 2 - 24 * σ₁ ^ 2 * B * α ^ 2) *
          (sechProfile A B C σ₁ ξ ^ 2 * deriv (sechProfile A B C σ₁) ξ / α ^ 2) := by
      field_simp [hα]; ring
    rw [h2, hode, hk, sub_self, zero_mul, add_zero]
  exact mul_left_cancel₀ (mul_ne_zero hA.ne' (pow_ne_zero 2 hC)) (h1.trans (mul_zero _).symm)

private lemma sechProfile_tendsto_atBot (A B : ℝ) (hA : 0 < A) (C : ℝ) {σ₁ : ℝ} (hσ : 0 < σ₁) :
    Tendsto (sechProfile A B C σ₁) atBot (nhds 0) := by
  have hnum : Tendsto (fun ξ ↦ A * C * Real.exp (σ₁ * ξ)) atBot (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atBot hσ tendsto_id)).const_mul (A * C)
  have hden : Tendsto (fun ξ ↦ A + B * Real.exp (2 * σ₁ * ξ)) atBot (nhds A) := by
    simpa using tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atBot (by linarith) tendsto_id)).const_mul B)
  have heq : sechProfile A B C σ₁ =
      fun ξ ↦ A * C * Real.exp (σ₁ * ξ) / (A + B * Real.exp (2 * σ₁ * ξ)) := rfl
  rw [heq]; simpa [Pi.div_def, zero_div] using hnum.div hden hA.ne'

private lemma sechProfile_tendsto_atTop (A B : ℝ) (hB : 0 < B) (C : ℝ) {σ₁ : ℝ} (hσ : 0 < σ₁) :
    Tendsto (sechProfile A B C σ₁) atTop (nhds 0) := by
  have heq : sechProfile A B C σ₁ =
      fun ξ ↦ (A * C) / (A * Real.exp (-σ₁ * ξ) + B * Real.exp (σ₁ * ξ)) := by
    ext ξ
    have hneg : Real.exp (-σ₁ * ξ) * Real.exp (σ₁ * ξ) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have htwo : Real.exp (2 * σ₁ * ξ) = Real.exp (σ₁ * ξ) * Real.exp (σ₁ * ξ) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [sechProfile]
    rw [← mul_div_mul_right (A * C) _ (Real.exp_ne_zero (σ₁ * ξ))]
    congr 1; calc
      A + B * Real.exp (2 * σ₁ * ξ)
        = A * (Real.exp (-σ₁ * ξ) * Real.exp (σ₁ * ξ)) +
            B * (Real.exp (σ₁ * ξ) * Real.exp (σ₁ * ξ)) := by rw [hneg, mul_one, htwo]
      _ = (A * Real.exp (-σ₁ * ξ) + B * Real.exp (σ₁ * ξ)) * Real.exp (σ₁ * ξ) := by ring
  rw [heq]
  have ht1 : Tendsto (fun ξ ↦ A * Real.exp (-σ₁ * ξ)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ) tendsto_id)).const_mul A
  have ht2 : Tendsto (fun ξ ↦ B * Real.exp (σ₁ * ξ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hB
      (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hσ tendsto_id))
  exact tendsto_const_nhds.div_atTop (ht1.add_atTop ht2)

private lemma ex1Sol1_eq_sech {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ : ℝ) :
    ((fun ξ ↦ ex1Sol1 α σ₁ c₃ ξ 0) =
      fun ξ ↦ -2 * sechProfile (4 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) c₃ σ₁ ξ) ∧
    ((fun ξ ↦ ex1Sol1 α σ₁ c₃ ξ 1) =
      fun ξ ↦ -2 * sechProfile (4 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) c₃ σ₁ ξ) ∧
    ((fun ξ ↦ ex1Sol1 α σ₁ c₃ ξ 2) =
      fun ξ ↦ 1 * sechProfile (4 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) c₃ σ₁ ξ) := by
  refine ⟨funext fun ξ ↦ ?_, funext fun ξ ↦ ?_, funext fun ξ ↦ ?_⟩
  · have hd := (ex1Sol1_denom_pos hα hσ c₃ ξ).ne'
    have hnd : -4 * α ^ 2 * σ₁ ^ 2 - 3 * c₃ ^ 2 * Real.exp (2 * ξ * σ₁) ≠ 0 := fun h ↦
      hd (by linarith)
    simp only [ex1Sol1_apply, vec3_zero, sechProfile, mul_comm ξ σ₁]
    rw [show 2 * ξ * σ₁ = 2 * σ₁ * ξ by ring] at hd hnd ⊢
    rw [← mul_div_assoc, div_eq_div_iff hnd hd]; ring
  · have hd := (ex1Sol1_denom_pos hα hσ c₃ ξ).ne'
    simp only [ex1Sol1_apply, vec3_one, sechProfile, mul_comm ξ σ₁]
    rw [show 2 * ξ * σ₁ = 2 * σ₁ * ξ by ring] at hd ⊢
    rw [← mul_div_assoc, div_eq_div_iff (neg_ne_zero.mpr hd) hd]; ring
  · simp only [ex1Sol1_apply, vec3_two, sechProfile, mul_comm ξ σ₁,
      show 2 * ξ * σ₁ = 2 * σ₁ * ξ by ring]; ring

private lemma ex1Sol2_eq_sech {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ : ℝ) :
    ((fun ξ ↦ ex1Sol2 α σ₁ c₃ ξ 0) =
      fun ξ ↦ 1 * sechProfile (16 * α ^ 2 * σ₁ ^ 2) (7 * c₃ ^ 2) (c₃ / 2) σ₁ ξ) ∧
    ((fun ξ ↦ ex1Sol2 α σ₁ c₃ ξ 1) =
      fun ξ ↦ 6 * sechProfile (16 * α ^ 2 * σ₁ ^ 2) (7 * c₃ ^ 2) (c₃ / 2) σ₁ ξ) ∧
    ((fun ξ ↦ ex1Sol2 α σ₁ c₃ ξ 2) =
      fun ξ ↦ 2 * sechProfile (16 * α ^ 2 * σ₁ ^ 2) (7 * c₃ ^ 2) (c₃ / 2) σ₁ ξ) := by
  refine ⟨funext fun ξ ↦ ?_, funext fun ξ ↦ ?_, funext fun ξ ↦ ?_⟩
  · simp only [ex1Sol2_apply, vec3_zero, sechProfile, mul_comm ξ σ₁,
      show 2 * ξ * σ₁ = 2 * σ₁ * ξ by ring]; ring
  · obtain ⟨hd1, hd2⟩ := ex1Sol2_denom_pos hα hσ c₃ ξ
    simp only [ex1Sol2_apply, vec3_one, sechProfile, mul_comm ξ σ₁]
    rw [show 2 * ξ * σ₁ = 2 * σ₁ * ξ by ring] at hd1 hd2 ⊢
    rw [← mul_div_assoc, div_eq_div_iff hd2.ne' hd1.ne']; ring
  · simp only [ex1Sol2_apply, vec3_two, sechProfile, mul_comm ξ σ₁,
      show 2 * ξ * σ₁ = 2 * σ₁ * ξ by ring]; ring

private lemma ex1Sol3_eq_sech (α σ₁ c₃ : ℝ) :
    ((fun ξ ↦ ex1Sol3 α σ₁ c₃ ξ 0) =
      fun ξ ↦ 1 * sechProfile (8 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) c₃ σ₁ ξ) ∧
    ((fun ξ ↦ ex1Sol3 α σ₁ c₃ ξ 1) =
      fun ξ ↦ 1 * sechProfile (8 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) c₃ σ₁ ξ) ∧
    ((fun ξ ↦ ex1Sol3 α σ₁ c₃ ξ 2) =
      fun ξ ↦ 1 * sechProfile (8 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) c₃ σ₁ ξ) := by
  refine ⟨funext fun ξ ↦ ?_, funext fun ξ ↦ ?_, funext fun ξ ↦ ?_⟩ <;>
    · simp only [ex1Sol3_apply, vec3_zero, vec3_one, vec3_two, sechProfile, mul_comm ξ σ₁,
        show 2 * ξ * σ₁ = 2 * σ₁ * ξ by ring]; ring

private lemma contDiff_of_sech_eq {S : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {k0 k1 k2 : ℝ}
    (hf : ContDiff ℝ ⊤ f)
    (heq : ((fun ξ ↦ S ξ 0) = fun ξ ↦ k0 * f ξ) ∧ ((fun ξ ↦ S ξ 1) = fun ξ ↦ k1 * f ξ) ∧
      ((fun ξ ↦ S ξ 2) = fun ξ ↦ k2 * f ξ)) (i : Fin 3) :
    ContDiff ℝ ⊤ (fun ξ ↦ S ξ i) := by
  rcases heq with ⟨h0, h1, h2⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [h0]; exact contDiff_const.mul hf
  · rw [h1]; exact contDiff_const.mul hf
  · rw [h2]; exact contDiff_const.mul hf

/-- Smoothness (`ContDiff ℝ ⊤`) of `ex1Sol1`, `ex1Sol2`, and `ex1Sol3`. -/
theorem ex1Sol1_contDiff {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ : ℝ) (i : Fin 3) :
    ContDiff ℝ ⊤ (fun ξ ↦ ex1Sol1 α σ₁ c₃ ξ i) :=
  contDiff_of_sech_eq
    (sechProfile_contDiff (by positivity) (by positivity) c₃ σ₁) (ex1Sol1_eq_sech hα hσ c₃) i

theorem ex1Sol2_contDiff {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ : ℝ) (i : Fin 3) :
    ContDiff ℝ ⊤ (fun ξ ↦ ex1Sol2 α σ₁ c₃ ξ i) :=
  contDiff_of_sech_eq
    (sechProfile_contDiff (by positivity) (by positivity) (c₃ / 2) σ₁)
    (ex1Sol2_eq_sech hα hσ c₃) i

theorem ex1Sol3_contDiff {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ : ℝ) (i : Fin 3) :
    ContDiff ℝ ⊤ (fun ξ ↦ ex1Sol3 α σ₁ c₃ ξ i) :=
  contDiff_of_sech_eq
    (sechProfile_contDiff (by positivity) (by positivity) c₃ σ₁) (ex1Sol3_eq_sech α σ₁ c₃) i

private lemma deriv_const_mul_fn (c : ℝ) (f : ℝ → ℝ) :
    deriv (fun ξ ↦ c * f ξ) = fun ξ ↦ c * deriv f ξ := by
  ext ξ; exact deriv_const_mul_field c

private lemma iteratedDeriv3_const_mul_fn (c : ℝ) (f : ℝ → ℝ) :
    iteratedDeriv 3 (fun ξ ↦ c * f ξ) = fun ξ ↦ c * iteratedDeriv 3 f ξ := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_const_mul_fn, deriv_const_mul_fn, deriv_const_mul_fn]

/-- Exact verification that `ex1Sol1` (`\eqref{mip4}`) solves `IsNonIntegrableMKdVODE`. -/
theorem ex1Sol1_ode {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ (fun s ↦ ex1Sol1 α σ₁ c₃ s 0)
      (fun s ↦ ex1Sol1 α σ₁ c₃ s 1) (fun s ↦ ex1Sol1 α σ₁ c₃ s 2) ξ := by
  obtain ⟨h0, h1, h2⟩ := ex1Sol1_eq_sech hα hσ c₃
  have hsc := sechProfile_scalar_ode (by positivity : 0 < 4 * α ^ 2 * σ₁ ^ 2)
    (by positivity : 0 ≤ 3 * c₃ ^ 2) hα
    (by ring : 18 * (4 * α ^ 2 * σ₁ ^ 2) * c₃ ^ 2 = 24 * σ₁ ^ 2 * (3 * c₃ ^ 2) * α ^ 2) ξ
  rw [isNonIntegrableMKdVODE_iff, h0, h1, h2, congr_fun h0 ξ, congr_fun h1 ξ, congr_fun h2 ξ]
  simp_rw [deriv_const_mul_fn, iteratedDeriv3_const_mul_fn]
  exact ⟨by linear_combination -2 * hsc,
    by linear_combination -2 * hsc, by linear_combination hsc⟩

/-- Exact verification that `ex1Sol2` (`\eqref{mip5}`) solves `IsNonIntegrableMKdVODE`. -/
theorem ex1Sol2_ode {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ (fun s ↦ ex1Sol2 α σ₁ c₃ s 0)
      (fun s ↦ ex1Sol2 α σ₁ c₃ s 1) (fun s ↦ ex1Sol2 α σ₁ c₃ s 2) ξ := by
  obtain ⟨h0, h1, h2⟩ := ex1Sol2_eq_sech hα hσ c₃
  have hsc := sechProfile_scalar_ode (by positivity : 0 < 16 * α ^ 2 * σ₁ ^ 2)
    (by positivity : 0 ≤ 7 * c₃ ^ 2) hα
    (by ring : 42 * (16 * α ^ 2 * σ₁ ^ 2) * (c₃ / 2) ^ 2 =
      24 * σ₁ ^ 2 * (7 * c₃ ^ 2) * α ^ 2) ξ
  rw [isNonIntegrableMKdVODE_iff, h0, h1, h2, congr_fun h0 ξ, congr_fun h1 ξ, congr_fun h2 ξ]
  simp_rw [deriv_const_mul_fn, iteratedDeriv3_const_mul_fn]
  exact ⟨by linear_combination hsc, by linear_combination 6 * hsc, by linear_combination 2 * hsc⟩

/-- Exact verification that `ex1Sol3` (`\eqref{mip6}`) solves `IsNonIntegrableMKdVODE`. -/
theorem ex1Sol3_ode {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ (fun s ↦ ex1Sol3 α σ₁ c₃ s 0)
      (fun s ↦ ex1Sol3 α σ₁ c₃ s 1) (fun s ↦ ex1Sol3 α σ₁ c₃ s 2) ξ := by
  obtain ⟨h0, h1, h2⟩ := ex1Sol3_eq_sech α σ₁ c₃
  have hsc := sechProfile_scalar_ode (by positivity : 0 < 8 * α ^ 2 * σ₁ ^ 2)
    (by positivity : 0 ≤ 3 * c₃ ^ 2) hα
    (by ring : 9 * (8 * α ^ 2 * σ₁ ^ 2) * c₃ ^ 2 = 24 * σ₁ ^ 2 * (3 * c₃ ^ 2) * α ^ 2) ξ
  rw [isNonIntegrableMKdVODE_iff, h0, h1, h2, congr_fun h0 ξ, congr_fun h1 ξ, congr_fun h2 ξ]
  simp_rw [deriv_const_mul_fn, iteratedDeriv3_const_mul_fn]
  exact ⟨by linear_combination hsc, by linear_combination hsc, by linear_combination hsc⟩

private lemma ex1Sol_pde_of_ode {α β σ₁ : ℝ} {S : ℝ → Fin 3 → ℝ}
    (hα : α ≠ 0) (hσ : σ₁ ^ 2 = -β / α ^ 3)
    (hcd : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun ξ ↦ S ξ i))
    (hode : ∀ ξ, IsNonIntegrableMKdVODE α σ₁
      (fun s ↦ S s 0) (fun s ↦ S s 1) (fun s ↦ S s 2) ξ) :
    IsNonIntegrableMKdVPDE (fun x t ↦ S (α * x + β * t) 0)
      (fun x t ↦ S (α * x + β * t) 1) (fun x t ↦ S (α * x + β * t) 2) :=
  (travelingWave_iff_isNonIntegrableMKdVODE (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    ((hcd 0).of_le le_top) ((hcd 1).of_le le_top) ((hcd 2).of_le le_top) hα hσ).mpr hode

/-- Exact PDE solutions (`mvp.tex:512`) from `ex1Sol1`, `ex1Sol2`, and `ex1Sol3`. -/
theorem ex1Sol1_pde {α β σ₁ : ℝ} (hα : α ≠ 0) (hσ0 : σ₁ ≠ 0) (hσ : σ₁ ^ 2 = -β / α ^ 3)
    (c₃ : ℝ) :
    IsNonIntegrableMKdVPDE
      (fun x t ↦ ex1Sol1 α σ₁ c₃ (α * x + β * t) 0)
      (fun x t ↦ ex1Sol1 α σ₁ c₃ (α * x + β * t) 1)
      (fun x t ↦ ex1Sol1 α σ₁ c₃ (α * x + β * t) 2) :=
  ex1Sol_pde_of_ode hα hσ (ex1Sol1_contDiff hα hσ0 c₃) (ex1Sol1_ode hα hσ0 c₃)

theorem ex1Sol2_pde {α β σ₁ : ℝ} (hα : α ≠ 0) (hσ0 : σ₁ ≠ 0) (hσ : σ₁ ^ 2 = -β / α ^ 3)
    (c₃ : ℝ) :
    IsNonIntegrableMKdVPDE
      (fun x t ↦ ex1Sol2 α σ₁ c₃ (α * x + β * t) 0)
      (fun x t ↦ ex1Sol2 α σ₁ c₃ (α * x + β * t) 1)
      (fun x t ↦ ex1Sol2 α σ₁ c₃ (α * x + β * t) 2) :=
  ex1Sol_pde_of_ode hα hσ (ex1Sol2_contDiff hα hσ0 c₃) (ex1Sol2_ode hα hσ0 c₃)

theorem ex1Sol3_pde {α β σ₁ : ℝ} (hα : α ≠ 0) (hσ0 : σ₁ ≠ 0) (hσ : σ₁ ^ 2 = -β / α ^ 3)
    (c₃ : ℝ) :
    IsNonIntegrableMKdVPDE
      (fun x t ↦ ex1Sol3 α σ₁ c₃ (α * x + β * t) 0)
      (fun x t ↦ ex1Sol3 α σ₁ c₃ (α * x + β * t) 1)
      (fun x t ↦ ex1Sol3 α σ₁ c₃ (α * x + β * t) 2) :=
  ex1Sol_pde_of_ode hα hσ (ex1Sol3_contDiff hα hσ0 c₃) (ex1Sol3_ode hα hσ0 c₃)

private lemma tendsto_of_sech_eq {S : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {l : Filter ℝ} {k0 k1 k2 : ℝ}
    (hf : Tendsto f l (nhds 0))
    (heq : ((fun ξ ↦ S ξ 0) = fun ξ ↦ k0 * f ξ) ∧ ((fun ξ ↦ S ξ 1) = fun ξ ↦ k1 * f ξ) ∧
      ((fun ξ ↦ S ξ 2) = fun ξ ↦ k2 * f ξ)) (i : Fin 3) :
    Tendsto (fun ξ ↦ S ξ i) l (nhds 0) := by
  rcases heq with ⟨h0, h1, h2⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [h0]; simpa using hf.const_mul k0
  · rw [h1]; simpa using hf.const_mul k1
  · rw [h2]; simpa using hf.const_mul k2

/-- Case 1 localized decay (`mvp.tex:288-295`): for $\sigma_1 > 0$, `ex1Sol1`, `ex1Sol2`, and
`ex1Sol3` vanish as $\xi \to -\infty$ (`atBot`), and for $c_3 \ne 0$ also as $\xi \to +\infty$
(`atTop`). -/
theorem ex1Sol1_tendsto_atBot {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (c₃ : ℝ) (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol1 α σ₁ c₃ ξ i) atBot (nhds 0) :=
  tendsto_of_sech_eq
    (sechProfile_tendsto_atBot (4 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) (by positivity) c₃ hσ)
    (ex1Sol1_eq_sech hα hσ.ne' c₃) i

theorem ex1Sol1_tendsto_atTop {α σ₁ c₃ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (hc : c₃ ≠ 0)
    (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol1 α σ₁ c₃ ξ i) atTop (nhds 0) :=
  tendsto_of_sech_eq
    (sechProfile_tendsto_atTop (4 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) (by positivity) c₃ hσ)
    (ex1Sol1_eq_sech hα hσ.ne' c₃) i

theorem ex1Sol2_tendsto_atBot {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (c₃ : ℝ) (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol2 α σ₁ c₃ ξ i) atBot (nhds 0) :=
  tendsto_of_sech_eq
    (sechProfile_tendsto_atBot (16 * α ^ 2 * σ₁ ^ 2) (7 * c₃ ^ 2)
      (by positivity) (c₃ / 2) hσ)
    (ex1Sol2_eq_sech hα hσ.ne' c₃) i

theorem ex1Sol2_tendsto_atTop {α σ₁ c₃ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (hc : c₃ ≠ 0)
    (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol2 α σ₁ c₃ ξ i) atTop (nhds 0) :=
  tendsto_of_sech_eq
    (sechProfile_tendsto_atTop (16 * α ^ 2 * σ₁ ^ 2) (7 * c₃ ^ 2)
      (by positivity) (c₃ / 2) hσ)
    (ex1Sol2_eq_sech hα hσ.ne' c₃) i

theorem ex1Sol3_tendsto_atBot {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (c₃ : ℝ) (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol3 α σ₁ c₃ ξ i) atBot (nhds 0) :=
  tendsto_of_sech_eq
    (sechProfile_tendsto_atBot (8 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) (by positivity) c₃ hσ)
    (ex1Sol3_eq_sech α σ₁ c₃) i

theorem ex1Sol3_tendsto_atTop {α σ₁ c₃ : ℝ} (hσ : 0 < σ₁) (hc : c₃ ≠ 0) (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol3 α σ₁ c₃ ξ i) atTop (nhds 0) :=
  tendsto_of_sech_eq
    (sechProfile_tendsto_atTop (8 * α ^ 2 * σ₁ ^ 2) (3 * c₃ ^ 2) (by positivity) c₃ hσ)
    (ex1Sol3_eq_sech α σ₁ c₃) i

private lemma deriv_comp_neg {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (ξ : ℝ) :
    deriv (fun s ↦ F (-s)) ξ = -deriv F (-ξ) := by
  simpa [neg_one_mul, add_zero] using deriv_comp_affine hF (-1) 0 ξ

private lemma iteratedDeriv3_comp_neg {F : ℝ → ℝ} (hF : ContDiff ℝ 3 F) (ξ : ℝ) :
    iteratedDeriv 3 (fun s ↦ F (-s)) ξ = -iteratedDeriv 3 F (-ξ) := by
  have h := iteratedDeriv3_comp_affine hF (-1) 0 ξ
  simp only [neg_one_mul, add_zero, show (-1 : ℝ) ^ 3 = -1 by norm_num] at h
  exact h

/-- Case 2 reflection invariance (`mvp.tex:514-515`): reversing $\xi \mapsto -\xi$ preserves
solutions of `\eqref{ex2eq3}` and exchanges the asymptotic conditions at $-\infty$ and
$+\infty$. -/
theorem isNonIntegrableMKdVODE_neg {α σ₁ : ℝ} {U V W : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hV : ContDiff ℝ 3 V) (hW : ContDiff ℝ 3 W)
    (hode : ∀ ξ : ℝ, IsNonIntegrableMKdVODE α σ₁ U V W ξ) (ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ (fun s ↦ U (-s)) (fun s ↦ V (-s)) (fun s ↦ W (-s)) ξ := by
  obtain ⟨e1, e2, e3⟩ := (isNonIntegrableMKdVODE_iff α σ₁ U V W (-ξ)).mp (hode (-ξ))
  rw [isNonIntegrableMKdVODE_iff,
    deriv_comp_neg (hU.of_le (by norm_num)) ξ, deriv_comp_neg (hV.of_le (by norm_num)) ξ,
    deriv_comp_neg (hW.of_le (by norm_num)) ξ, iteratedDeriv3_comp_neg hU ξ,
    iteratedDeriv3_comp_neg hV ξ, iteratedDeriv3_comp_neg hW ξ]
  exact ⟨by linear_combination -e1, by linear_combination -e2, by linear_combination -e3⟩

/-- Case 2 spacetime reflection invariance of the coupled PDE `\eqref{ex2eq1}` under
$(x, t) \mapsto (-x, -t)$. -/
theorem isNonIntegrableMKdVPDE_neg {u v w : ℝ → ℝ → ℝ}
    (hut : ∀ x, ContDiff ℝ 1 (fun t ↦ u x t)) (hvt : ∀ x, ContDiff ℝ 1 (fun t ↦ v x t))
    (hwt : ∀ x, ContDiff ℝ 1 (fun t ↦ w x t)) (hux : ∀ t, ContDiff ℝ 3 (fun x ↦ u x t))
    (hvx : ∀ t, ContDiff ℝ 3 (fun x ↦ v x t)) (hwx : ∀ t, ContDiff ℝ 3 (fun x ↦ w x t))
    (hpde : IsNonIntegrableMKdVPDE u v w) :
    IsNonIntegrableMKdVPDE (fun x t ↦ u (-x) (-t)) (fun x t ↦ v (-x) (-t))
      (fun x t ↦ w (-x) (-t)) := by
  rw [isNonIntegrableMKdVPDE_iff]
  intro x t
  obtain ⟨e1, e2, e3⟩ := (isNonIntegrableMKdVPDE_iff u v w).mp hpde (-x) (-t)
  rw [deriv_comp_neg (hut (-x)) t, deriv_comp_neg (hvt (-x)) t, deriv_comp_neg (hwt (-x)) t,
    deriv_comp_neg ((hux (-t)).of_le (by norm_num)) x,
    deriv_comp_neg ((hvx (-t)).of_le (by norm_num)) x,
    deriv_comp_neg ((hwx (-t)).of_le (by norm_num)) x,
    iteratedDeriv3_comp_neg (hux (-t)) x, iteratedDeriv3_comp_neg (hvx (-t)) x,
    iteratedDeriv3_comp_neg (hwx (-t)) x]
  exact ⟨by linear_combination -e1, by linear_combination -e2, by linear_combination -e3⟩

private lemma ex1Sol_neg_ode_of {α σ₁ : ℝ} {S : ℝ → Fin 3 → ℝ}
    (hcd : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun ξ ↦ S ξ i))
    (hode : ∀ ξ : ℝ, IsNonIntegrableMKdVODE α σ₁
      (fun s ↦ S s 0) (fun s ↦ S s 1) (fun s ↦ S s 2) ξ) (ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ (fun s ↦ S (-s) 0)
      (fun s ↦ S (-s) 1) (fun s ↦ S (-s) 2) ξ :=
  isNonIntegrableMKdVODE_neg ((hcd 0).of_le le_top) ((hcd 1).of_le le_top)
    ((hcd 2).of_le le_top) hode ξ

/-- Case 2 exact ODE solutions (`mvp.tex:514-515`) obtained from `ex1Sol1`–`ex1Sol3` under
$\xi \mapsto -\xi$. -/
theorem ex1Sol1_neg_ode {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ (fun s ↦ ex1Sol1 α σ₁ c₃ (-s) 0)
      (fun s ↦ ex1Sol1 α σ₁ c₃ (-s) 1) (fun s ↦ ex1Sol1 α σ₁ c₃ (-s) 2) ξ :=
  ex1Sol_neg_ode_of (ex1Sol1_contDiff hα hσ c₃) (ex1Sol1_ode hα hσ c₃) ξ

theorem ex1Sol2_neg_ode {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ (fun s ↦ ex1Sol2 α σ₁ c₃ (-s) 0)
      (fun s ↦ ex1Sol2 α σ₁ c₃ (-s) 1) (fun s ↦ ex1Sol2 α σ₁ c₃ (-s) 2) ξ :=
  ex1Sol_neg_ode_of (ex1Sol2_contDiff hα hσ c₃) (ex1Sol2_ode hα hσ c₃) ξ

theorem ex1Sol3_neg_ode {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : σ₁ ≠ 0) (c₃ ξ : ℝ) :
    IsNonIntegrableMKdVODE α σ₁ (fun s ↦ ex1Sol3 α σ₁ c₃ (-s) 0)
      (fun s ↦ ex1Sol3 α σ₁ c₃ (-s) 1) (fun s ↦ ex1Sol3 α σ₁ c₃ (-s) 2) ξ :=
  ex1Sol_neg_ode_of (ex1Sol3_contDiff hα hσ c₃) (ex1Sol3_ode hα hσ c₃) ξ

/-- Case 2 exact PDE solutions (`mvp.tex:514-515`) under $\xi = -(\alpha x + \beta t)$. -/
theorem ex1Sol1_neg_pde {α β σ₁ : ℝ} (hα : α ≠ 0) (hσ0 : σ₁ ≠ 0) (hσ : σ₁ ^ 2 = -β / α ^ 3)
    (c₃ : ℝ) :
    IsNonIntegrableMKdVPDE
      (fun x t ↦ ex1Sol1 α σ₁ c₃ (-(α * x + β * t)) 0)
      (fun x t ↦ ex1Sol1 α σ₁ c₃ (-(α * x + β * t)) 1)
      (fun x t ↦ ex1Sol1 α σ₁ c₃ (-(α * x + β * t)) 2) :=
  ex1Sol_pde_of_ode hα hσ (fun i ↦ (ex1Sol1_contDiff hα hσ0 c₃ i).comp contDiff_neg)
    (ex1Sol1_neg_ode hα hσ0 c₃)

theorem ex1Sol2_neg_pde {α β σ₁ : ℝ} (hα : α ≠ 0) (hσ0 : σ₁ ≠ 0) (hσ : σ₁ ^ 2 = -β / α ^ 3)
    (c₃ : ℝ) :
    IsNonIntegrableMKdVPDE
      (fun x t ↦ ex1Sol2 α σ₁ c₃ (-(α * x + β * t)) 0)
      (fun x t ↦ ex1Sol2 α σ₁ c₃ (-(α * x + β * t)) 1)
      (fun x t ↦ ex1Sol2 α σ₁ c₃ (-(α * x + β * t)) 2) :=
  ex1Sol_pde_of_ode hα hσ (fun i ↦ (ex1Sol2_contDiff hα hσ0 c₃ i).comp contDiff_neg)
    (ex1Sol2_neg_ode hα hσ0 c₃)

theorem ex1Sol3_neg_pde {α β σ₁ : ℝ} (hα : α ≠ 0) (hσ0 : σ₁ ≠ 0) (hσ : σ₁ ^ 2 = -β / α ^ 3)
    (c₃ : ℝ) :
    IsNonIntegrableMKdVPDE
      (fun x t ↦ ex1Sol3 α σ₁ c₃ (-(α * x + β * t)) 0)
      (fun x t ↦ ex1Sol3 α σ₁ c₃ (-(α * x + β * t)) 1)
      (fun x t ↦ ex1Sol3 α σ₁ c₃ (-(α * x + β * t)) 2) :=
  ex1Sol_pde_of_ode hα hσ (fun i ↦ (ex1Sol3_contDiff hα hσ0 c₃ i).comp contDiff_neg)
    (ex1Sol3_neg_ode hα hσ0 c₃)

/-- Case 2 localized decay (`mvp.tex:514-515`) for $\xi \mapsto \mathbf{y}(-\xi)$ with
$\sigma_1 > 0$: as $\xi \to +\infty$ (`atTop`), and for $c_3 \ne 0$ also as $\xi \to -\infty$
(`atBot`). -/
theorem ex1Sol1_neg_tendsto_atTop {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (c₃ : ℝ) (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol1 α σ₁ c₃ (-ξ) i) atTop (nhds 0) :=
  (ex1Sol1_tendsto_atBot hα hσ c₃ i).comp Filter.tendsto_neg_atTop_atBot

theorem ex1Sol1_neg_tendsto_atBot {α σ₁ c₃ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (hc : c₃ ≠ 0)
    (i : Fin 3) : Tendsto (fun ξ ↦ ex1Sol1 α σ₁ c₃ (-ξ) i) atBot (nhds 0) :=
  (ex1Sol1_tendsto_atTop hα hσ hc i).comp Filter.tendsto_neg_atBot_atTop

theorem ex1Sol2_neg_tendsto_atTop {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (c₃ : ℝ) (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol2 α σ₁ c₃ (-ξ) i) atTop (nhds 0) :=
  (ex1Sol2_tendsto_atBot hα hσ c₃ i).comp Filter.tendsto_neg_atTop_atBot

theorem ex1Sol2_neg_tendsto_atBot {α σ₁ c₃ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (hc : c₃ ≠ 0)
    (i : Fin 3) : Tendsto (fun ξ ↦ ex1Sol2 α σ₁ c₃ (-ξ) i) atBot (nhds 0) :=
  (ex1Sol2_tendsto_atTop hα hσ hc i).comp Filter.tendsto_neg_atBot_atTop

theorem ex1Sol3_neg_tendsto_atTop {α σ₁ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ₁) (c₃ : ℝ) (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol3 α σ₁ c₃ (-ξ) i) atTop (nhds 0) :=
  (ex1Sol3_tendsto_atBot hα hσ c₃ i).comp Filter.tendsto_neg_atTop_atBot

theorem ex1Sol3_neg_tendsto_atBot {α σ₁ c₃ : ℝ} (hσ : 0 < σ₁) (hc : c₃ ≠ 0) (i : Fin 3) :
    Tendsto (fun ξ ↦ ex1Sol3 α σ₁ c₃ (-ξ) i) atBot (nhds 0) :=
  (ex1Sol3_tendsto_atTop hσ hc i).comp Filter.tendsto_neg_atBot_atTop

end Papers.arxiv_2508_16542
