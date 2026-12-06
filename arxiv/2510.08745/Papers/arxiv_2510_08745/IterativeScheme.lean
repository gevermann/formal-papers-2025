module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timir Karmakar, Amrita Mandal, "Intelligent
   backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity
   in a composite porous channel filled with an anisotropic porous layer", arXiv:2510.08745
   (v1), https://arxiv.org/abs/2510.08745v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2510_08745.IterativeSchemeProfiles
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linearizing Iterative Approximation Scheme: Contraction and Convergence

Formalization of fixed-point contraction convergence for the linearizing iterative approximation
scheme (`\Phi`, `\Omega` re-exported from `IterativeSchemeProfiles`) on `[0, 1]`, including the
concrete Figure 1 `[0, 1]` self-mapping, strict derivative contraction bounds
`|∂_u \Phi| \le 1 / 2 < 1` and `|∂_u \Omega| \le 1 / 2 < 1`, geometric convergence with
`< 10^{-5}` stopping criterion, and coupled PDE/interface witness guarantees, following Section 5
and Figure 1 of Karmakar and Mandal (`arXiv:2510.08745v1`).

## Main declarations
- `iterIterate`, `iter_contraction_convergence`: Fixed-point iteration `u_{n+1}(y) = T(y, u_n(y))`,
  Banach contraction convergence on `[0, 1]`, `q^n` error bounds, and `< 10^{-5}` stopping bound.
- `fig1_iterPorousMap_contraction`, `fig1_iterFluidMap_contraction`: Formal `[0, 1]` self-mapping
  and uniform `1 / 2`-contraction derivative bounds for the Figure 1 maps `\Phi` and `\Omega`.
- `fig1_contraction_convergence`: Concrete Banach contraction convergence for both Figure 1
  iteration maps starting from `iterPorousInit` / `iterFluidInit`.
- `fig1_iterative_nonvacuity_witness`: Verification of strict determinant positivity, smoothness in
  `u`, `[0, 1]` self-mapping, `1 / 2`-contraction bounds, coupled boundary/interface conditions,
  and linearized ODEs on the Figure 1 parameters.

## Source correspondence
- Eq. (53) & Figure 1: `iterIterate`, `iter_contraction_convergence`,
  `fig1_iterPorousMap_contraction`, `fig1_iterFluidMap_contraction`,
  `fig1_contraction_convergence`, `fig1_iterative_nonvacuity_witness`.

## Formalization Notes
None.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2510_08745

/-! ### Fixed-Point Iteration and Banach Contraction Convergence -/

/-- Pointwise fixed-point iteration `u_{n+1}(y) = T y (u_n(y))` starting from `u₀ : ℝ → ℝ`. -/
@[expose] def iterIterate (T : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, y => u₀ y
  | n + 1, y => T y (iterIterate T u₀ n y)

/-- Base-case evaluation lemma for `iterIterate`. -/
@[simp, grind =]
theorem iterIterate_zero (T : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (y : ℝ) :
    iterIterate T u₀ 0 y = u₀ y := rfl

/-- Inductive-step evaluation lemma for `iterIterate`. -/
@[simp, grind =]
theorem iterIterate_succ (T : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    iterIterate T u₀ (n + 1) y = T y (iterIterate T u₀ n y) := rfl

/-- Identification of `iterIterate T u₀ n y` with `(T y)^[n] (u₀ y)`. -/
theorem iterIterate_eq_iterate (T : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    iterIterate T u₀ n y = (T y)^[n] (u₀ y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterIterate_succ, Function.iterate_succ_apply', ih]

private lemma abs_sub_le_of_deriv_Icc {g : ℝ → ℝ} {q a b : ℝ} (hab : a < b)
    (hdiff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, |deriv g u| ≤ q)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |g b - g a| ≤ q * (b - a) := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab
    (hdiff.continuousOn.mono hsub) (hdiff.mono (Set.Ioo_subset_Icc_self.trans hsub))
  have hderiv_c : |deriv g c| ≤ q := hderiv c (hsub (Set.Ioo_subset_Icc_self hc))
  have hba : 0 < b - a := sub_pos.2 hab
  rwa [hslope, abs_div, abs_of_pos hba, div_le_iff₀ hba] at hderiv_c

private lemma lipschitzOnWith_Icc_of_deriv {g : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (hdiff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, |deriv g u| ≤ q) :
    LipschitzOnWith (⟨q, hq0⟩ : NNReal) g (Set.Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm x y, abs_of_pos (sub_pos.2 hlt), abs_sub_comm (g x) (g y)]
    exact abs_sub_le_of_deriv_Icc hlt hdiff hderiv hx hy
  · simp
  · rw [abs_of_pos (sub_pos.2 hgt)]
    exact abs_sub_le_of_deriv_Icc hgt hdiff hderiv hy hx

private lemma iter_contraction_convergence_core
    {I : Set ℝ} {T : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmaps : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, T y u ∈ Set.Icc 0 1)
    (hlip : ∀ y ∈ I, LipschitzOnWith (⟨q, hq0⟩ : NNReal) (T y) (Set.Icc 0 1))
    (hu₀ : ∀ y ∈ I, u₀ y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ uStar : ℝ → ℝ,
      (∀ y ∈ I, uStar y ∈ Set.Icc (0 : ℝ) 1 ∧ T y (uStar y) = uStar y ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, T y v = v → v = uStar y) ∧
      (∀ y ∈ I, ∀ n : ℕ,
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n * |u₀ y - uStar y| ∧
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n ∧
        |iterIterate T u₀ (n + 1) y - uStar y| ≤
          (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| ∧
        (q ≤ 1 / 2 →
          |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| < (10 : ℝ) ^ (-5 : ℤ) →
          |iterIterate T u₀ (n + 1) y - uStar y| < (10 : ℝ) ^ (-5 : ℤ))) := by
  classical
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  have : Nonempty ↥S := ⟨⟨0, Set.left_mem_Icc.2 zero_le_one⟩⟩
  have : CompleteSpace ↥S := isClosed_Icc.isComplete.completeSpace_coe
  have hq_nn : (⟨q, hq0⟩ : NNReal) < 1 := hq1
  let step : ∀ y ∈ I, ↥S → ↥S := fun y hy u ↦ ⟨T y u.1, hmaps y hy u.1 u.2⟩
  have hcontract : ∀ (y : ℝ) (hy : y ∈ I),
      ContractingWith (⟨q, hq0⟩ : NNReal) (step y hy) :=
    fun y hy ↦ ⟨hq_nn, fun (u v : ↥S) ↦ hlip y hy u.2 v.2⟩
  let uStar : ℝ → ℝ := fun y ↦
    if hy : y ∈ I then ((hcontract y hy).fixedPoint (step y hy)).1 else 0
  have huStar_spec : ∀ (y : ℝ) (hy : y ∈ I),
      uStar y ∈ S ∧ T y (uStar y) = uStar y ∧ ∀ v ∈ S, T y v = v → v = uStar y := by
    intro y hy
    have huStar_eq : uStar y = ((hcontract y hy).fixedPoint (step y hy)).1 := by
      simp only [uStar, hy, ↓reduceDIte]
    have huStar_mem : uStar y ∈ S := by
      rw [huStar_eq]; exact ((hcontract y hy).fixedPoint (step y hy)).2
    have hfp : T y (uStar y) = uStar y := by
      rw [huStar_eq]; exact Subtype.ext_iff.1 (hcontract y hy).fixedPoint_isFixedPt
    refine ⟨huStar_mem, hfp, fun v hv hTv ↦ ?_⟩
    rw [huStar_eq]
    exact congrArg Subtype.val
      ((hcontract y hy).fixedPoint_unique (x := ⟨v, hv⟩) (Subtype.ext hTv))
  refine ⟨uStar, huStar_spec, fun y hy ↦ ?_⟩
  rcases huStar_spec y hy with ⟨huStar_mem, hfp, _⟩
  have hmem : ∀ m : ℕ, iterIterate T u₀ m y ∈ S := fun m ↦ by
    induction m with | zero => exact hu₀ y hy | succ m ihm => exact hmaps y hy _ ihm
  have hstep : ∀ m : ℕ,
      |iterIterate T u₀ (m + 1) y - uStar y| ≤ q * |iterIterate T u₀ m y - uStar y| := fun m ↦ by
    rw [iterIterate_succ, ← Real.dist_eq, ← Real.dist_eq]
    calc dist (T y (iterIterate T u₀ m y)) (uStar y)
        = dist (T y (iterIterate T u₀ m y)) (T y (uStar y)) := by rw [hfp]
      _ ≤ q * dist (iterIterate T u₀ m y) (uStar y) :=
        (hlip y hy).dist_le_mul (iterIterate T u₀ m y) (hmem m) (uStar y) huStar_mem
  have hgeom : ∀ m : ℕ, |iterIterate T u₀ m y - uStar y| ≤ q ^ m * |u₀ y - uStar y| := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      calc |iterIterate T u₀ (m + 1) y - uStar y|
          ≤ q * |iterIterate T u₀ m y - uStar y| := hstep m
        _ ≤ q * (q ^ m * |u₀ y - uStar y|) := mul_le_mul_of_nonneg_left ihm hq0
        _ = q ^ (m + 1) * |u₀ y - uStar y| := by ring
  intro n
  have hgeom_n := hgeom n
  have hdiff_le : |u₀ y - uStar y| ≤ 1 := by
    rcases hu₀ y hy with ⟨_, _⟩; rcases huStar_mem with ⟨_, _⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hunif_n : |iterIterate T u₀ n y - uStar y| ≤ q ^ n :=
    hgeom_n.trans (mul_le_of_le_one_right (pow_nonneg hq0 n) hdiff_le)
  have hapost_n : |iterIterate T u₀ (n + 1) y - uStar y| ≤
      (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| := by
    have htri : |iterIterate T u₀ n y - uStar y| ≤
        |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| +
          |iterIterate T u₀ (n + 1) y - uStar y| := by
      rw [abs_sub_comm (iterIterate T u₀ (n + 1) y) (iterIterate T u₀ n y)]
      exact abs_sub_le (iterIterate T u₀ n y) (iterIterate T u₀ (n + 1) y) (uStar y)
    have hstep_n := hstep n
    have h1q : 0 < 1 - q := sub_pos.2 hq1
    rw [div_mul_eq_mul_div, le_div_iff₀ h1q]
    nlinarith
  refine ⟨hgeom_n, hunif_n, hapost_n, fun _ hstop ↦ ?_⟩
  have hq_div_le : q / (1 - q) ≤ 1 := (div_le_one (sub_pos.2 hq1)).2 (by linarith)
  calc |iterIterate T u₀ (n + 1) y - uStar y|
      ≤ (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| := hapost_n
    _ ≤ 1 * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| :=
      mul_le_mul_of_nonneg_right hq_div_le (abs_nonneg _)
    _ = |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| := one_mul _
    _ < (10 : ℝ) ^ (-5 : ℤ) := hstop

/-- Banach contraction convergence theorem for `u_{n+1}(y) = T y (u_n(y))` on `[0, 1]`:
proves existence and uniqueness of `uStar y ∈ [0, 1]`, geometric convergence
`|u_n(y) - uStar(y)| ≤ q ^ n |u₀(y) - uStar(y)|`, uniform bound `|u_n(y) - uStar(y)| ≤ q ^ n`,
and the a posteriori stopping bound `< 10 ^ (-5)` when `q ≤ 1 / 2`. -/
theorem iter_contraction_convergence
    {I : Set ℝ} {T : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmaps : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, T y u ∈ Set.Icc 0 1)
    (hdiff : ∀ y ∈ I, DifferentiableOn ℝ (T y) (Set.Icc 0 1))
    (hderiv : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, |deriv (T y) u| ≤ q)
    (hu₀ : ∀ y ∈ I, u₀ y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ uStar : ℝ → ℝ,
      (∀ y ∈ I, uStar y ∈ Set.Icc (0 : ℝ) 1 ∧ T y (uStar y) = uStar y ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, T y v = v → v = uStar y) ∧
      (∀ y ∈ I, ∀ n : ℕ,
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n * |u₀ y - uStar y| ∧
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n ∧
        |iterIterate T u₀ (n + 1) y - uStar y| ≤
          (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| ∧
        (q ≤ 1 / 2 →
          |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| < (10 : ℝ) ^ (-5 : ℤ) →
          |iterIterate T u₀ (n + 1) y - uStar y| < (10 : ℝ) ^ (-5 : ℤ))) :=
  iter_contraction_convergence_core hq0 hq1 hmaps
    (fun y hy ↦ lipschitzOnWith_Icc_of_deriv hq0 (hdiff y hy) (hderiv y hy)) hu₀

/-- Variant of `iter_contraction_convergence` using explicit `HasDerivAt` derivatives. -/
theorem iter_contraction_convergence_of_hasDerivAt
    {I : Set ℝ} {T dT : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmaps : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, T y u ∈ Set.Icc 0 1)
    (hderiv : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (T y) (dT y u) u)
    (hbound : ∀ y ∈ I, ∀ u ∈ Set.Icc (0 : ℝ) 1, |dT y u| ≤ q)
    (hu₀ : ∀ y ∈ I, u₀ y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ uStar : ℝ → ℝ,
      (∀ y ∈ I, uStar y ∈ Set.Icc (0 : ℝ) 1 ∧ T y (uStar y) = uStar y ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, T y v = v → v = uStar y) ∧
      (∀ y ∈ I, ∀ n : ℕ,
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n * |u₀ y - uStar y| ∧
        |iterIterate T u₀ n y - uStar y| ≤ q ^ n ∧
        |iterIterate T u₀ (n + 1) y - uStar y| ≤
          (q / (1 - q)) * |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| ∧
        (q ≤ 1 / 2 →
          |iterIterate T u₀ (n + 1) y - iterIterate T u₀ n y| < (10 : ℝ) ^ (-5 : ℤ) →
          |iterIterate T u₀ (n + 1) y - uStar y| < (10 : ℝ) ^ (-5 : ℤ))) :=
  iter_contraction_convergence hq0 hq1 hmaps
    (fun y hy u hu ↦ (hderiv y hy u hu).differentiableAt.differentiableWithinAt)
    (fun y hy u hu ↦ by rw [(hderiv y hy u hu).deriv]; exact hbound y hy u hu)
    hu₀

private lemma fig1_log_three_div_two_bounds :
    (2 / 5 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < 1 / 2 := by
  have h1_lt := Real.exp_one_lt_d9
  have h1_gt := Real.exp_one_gt_d9
  have h0 := Real.exp_pos 1
  constructor
  · have hexp2 : Real.exp 2 < (3 / 2 : ℝ) ^ 5 := by
      have hsq : Real.exp 1 ^ 2 < (3 / 2 : ℝ) ^ 5 := by nlinarith only [h1_lt, h0]
      calc
        Real.exp 2 = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
        _ = Real.exp 1 ^ 2 := Real.exp_nat_mul 1 2
        _ < (3 / 2 : ℝ) ^ 5 := hsq
    have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
    rw [Real.log_exp, Real.log_pow] at hlog
    linarith
  · have hsq_lt : (3 / 2 : ℝ) ^ 2 < Real.exp 1 := by linarith only [h1_gt]
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < (3 / 2) ^ 2) hsq_lt
    rw [Real.log_exp, Real.log_pow] at hlog
    linarith

private lemma fig1_coeff_bounds {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let A := 100 * (1 + u)
    let κ := Real.sqrt A
    let Ep := Real.exp (κ / 2)
    let det := iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (100 * u)
    let F₁ := iterF₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u)
    let F₂ := iterF₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u)
    (100 ≤ A ∧ A ≤ 200) ∧
    (10 ≤ κ ∧ κ ≤ 15) ∧
    (0 < det ∧ (7 * Ep ≤ det)) ∧
    F₁ < 0 ∧
    0 < F₂ ∧
    F₂ * Ep < 2 / 5 := by
  intro A κ Ep det F₁ F₂
  let L := Real.log (3 / 2)
  let Em := Real.exp (-κ / 2)
  obtain ⟨hL_gt, hL_lt⟩ := fig1_log_three_div_two_bounds
  have hL_pos : 0 < L := by linarith
  have hA_lo : 100 ≤ A := by dsimp only [A]; linarith [hu.1]
  have hA_hi : A ≤ 200 := by dsimp only [A]; linarith [hu.2]
  have hκ_lo : 10 ≤ κ := by
    have h : (10 : ℝ) ^ 2 ≤ A := by linarith
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)).symm.trans_le (Real.sqrt_le_sqrt h)
  have hκ_hi : κ ≤ 15 := by
    have h : A ≤ (15 : ℝ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15))
  have hEp_pos : 0 < Ep := Real.exp_pos _
  have hEm_pos : 0 < Em := Real.exp_pos _
  have hEp_gt_two : 2 < Ep := by
    have h1 := Real.exp_one_gt_d9
    have h5_le : (5 : ℝ) ≤ κ / 2 := by linarith
    have hexp5_le : Real.exp 5 ≤ Ep := Real.exp_le_exp.mpr h5_le
    have hexp5_gt : (2 : ℝ) < Real.exp 5 := by
      have h5eq : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h5eq]
      have hp1 : (2 : ℝ) < Real.exp 1 := by linarith
      have hp2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      have hp4 : (16 : ℝ) < Real.exp 1 ^ 4 := by nlinarith
      nlinarith
    linarith
  have hEm_lt_one : Em < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  let c₁ : ℝ := 1 / L - 5
  let c₂ : ℝ := -(3 / 2) / L + 1
  have hc₁_lo : -3 < c₁ := by
    have : (1 : ℝ) / L > 2 := by rw [gt_iff_lt, lt_div_iff₀ hL_pos]; linarith
    dsimp only [c₁]; linarith
  have hc₁_hi : c₁ < -5 / 2 := by
    have : (1 : ℝ) / L < 5 / 2 := by rw [div_lt_iff₀ hL_pos]; linarith
    dsimp only [c₁]; linarith
  have hc₂_lo : -11 / 4 < c₂ := by
    have h : (3 / 2 : ℝ) / L < 15 / 4 := by rw [div_lt_iff₀ hL_pos]; linarith
    have hneg : -(3 / 2 : ℝ) / L = -((3 / 2) / L) := neg_div _ _
    dsimp only [c₂]; linarith
  have hc₂_hi : c₂ < -2 := by
    have h : (3 / 2 : ℝ) / L > 3 := by rw [gt_iff_lt, lt_div_iff₀ hL_pos]; linarith
    have hneg : -(3 / 2 : ℝ) / L = -((3 / 2) / L) := neg_div _ _
    dsimp only [c₂]; linarith
  have hL_eq : Real.log ((1 : ℝ) * (1 - 1 / 2) + 1) = L := by
    rw [show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by norm_num]
  have hA_eq : (1 : ℝ) * 10 ^ 2 + 100 * u = A := by dsimp only [A]; ring
  have hdet_eq : det = (κ + c₁) * Ep + (κ - c₁) * Em := by
    dsimp only [det, c₁]
    rw [iterDet_def, hL_eq]
    have hsq : Real.sqrt (((1 : ℝ) * 10 ^ 2 + 100 * u) / 1) = κ := by
      rw [div_one, hA_eq]
    rw [hsq]
    have hmul1 : κ * (1 / 2) = κ / 2 := by ring
    have hmul2 : -κ * (1 / 2) = -κ / 2 := by ring
    rw [hmul1, hmul2]
    dsimp only [Ep, Em]; ring
  have hdet_ge : 7 * Ep ≤ det := by
    rw [hdet_eq]
    have h1 : 7 * Ep ≤ (κ + c₁) * Ep := mul_le_mul_of_nonneg_right (by linarith) hEp_pos.le
    have h2 : 0 ≤ (κ - c₁) * Em := mul_nonneg (by linarith) hEm_pos.le
    linarith
  have hdet_pos : 0 < det := by linarith
  have hF₁_eq : F₁ * det = (-(c₁ + κ) / A) * Ep + c₁ / A + c₂ := by
    dsimp only [F₁, c₁, c₂]
    rw [iterF₁_def, hL_eq]
    have hsq : Real.sqrt (((1 : ℝ) * 10 ^ 2 + 100 * u) / 1) = κ := by
      rw [div_one, hA_eq]
    rw [hsq]
    have hmul1 : κ * (1 / 2) = κ / 2 := by ring
    rw [hmul1]
    have hnum_eq :
        ((1 : ℝ) / L - 10 * (1 / 2) * 1) * (1 - Ep) / ((1 : ℝ) * 10 ^ 2 + 100 * u) -
            1 * κ * Ep / ((1 : ℝ) * 10 ^ 2 + 100 * u) -
            ((1 : ℝ) * 1 + 1 * (1 - 1 / 2)) / L + 1 / 1 =
          (-(c₁ + κ) / A) * Ep + c₁ / A + c₂ := by
      dsimp only [c₁, c₂]
      rw [hA_eq]
      field_simp [show A ≠ 0 by linarith, hL_pos.ne']
      ring
    rw [show iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (100 * u) = det from rfl]
    rw [div_mul_cancel₀ _ hdet_pos.ne', hnum_eq]
  have hF₁_neg : F₁ < 0 := by
    have hprod : F₁ * det < 0 := by
      rw [hF₁_eq]
      have t1 : (-(c₁ + κ) / A) * Ep < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by linarith)) hEp_pos
      have t2 : c₁ / A < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    exact ((mul_neg_iff.mp hprod).resolve_left (fun h ↦ absurd h.2 hdet_pos.not_gt)).1
  have hF₂_eq : F₂ = -F₁ - 1 / A := by
    dsimp only [F₂, F₁]
    rw [iterF₂_def, hA_eq]
  have hF₂_det : F₂ * det = -c₂ - c₁ / A - ((κ - c₁) / A) * Em := by
    rw [hF₂_eq]
    have h1 : (-F₁ - 1 / A) * det = -(F₁ * det) - det / A := by ring
    rw [h1, hF₁_eq, hdet_eq]
    field_simp [show A ≠ 0 by linarith]
    ring
  have hF₂_pos : 0 < F₂ := by
    have hprod : 0 < F₂ * det := by
      rw [hF₂_det]
      have hkc : (κ - c₁) / A < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have hkc_Em : ((κ - c₁) / A) * Em < 1 :=
        lt_of_le_of_lt
          (mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith)) hEm_lt_one.le) hkc
      have hc₁_div : 0 < -c₁ / A := div_pos (by linarith) (by linarith)
      have hneg : -c₁ / A = -(c₁ / A) := neg_div A c₁
      linarith
    exact ((mul_pos_iff.mp hprod).resolve_right (fun h ↦ hdet_pos.not_gt h.2)).1
  have hF₂_Ep : F₂ * Ep < 2 / 5 := by
    have hnum_le : F₂ * det ≤ -c₂ - c₁ / A := by
      rw [hF₂_det]
      have hterm : 0 ≤ ((κ - c₁) / A) * Em :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) hEm_pos.le
      linarith
    have hmul_Ep : (F₂ * Ep) * (7 * Ep) ≤ (F₂ * det) * Ep := by
      calc (F₂ * Ep) * (7 * Ep) = F₂ * (7 * Ep) * Ep := by ring
        _ ≤ F₂ * det * Ep :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdet_ge hF₂_pos.le) hEp_pos.le
        _ = (F₂ * det) * Ep := by ring
    have hRHS_lt : (-c₂ - c₁ / A) * Ep < (2 / 5) * (7 * Ep) := by
      have hc₁_bound : -c₁ / A ≤ 3 / 100 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hneg : -c₁ / A = -(c₁ / A) := neg_div A c₁
      have hcoef : -c₂ - c₁ / A < 14 / 5 := by linarith
      nlinarith
    have hprod_lt : (F₂ * Ep) * (7 * Ep) < (2 / 5) * (7 * Ep) := by
      have hle2 : (F₂ * det) * Ep ≤ (-c₂ - c₁ / A) * Ep :=
        mul_le_mul_of_nonneg_right hnum_le hEp_pos.le
      linarith
    exact lt_of_mul_lt_mul_right hprod_lt (by positivity)
  exact ⟨⟨hA_lo, hA_hi⟩, ⟨hκ_lo, hκ_hi⟩, ⟨hdet_pos, hdet_ge⟩, hF₁_neg, hF₂_pos, hF₂_Ep⟩

private lemma fig1_porous_bounds {y u : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let p := iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u
    0 ≤ p ∧ p < 1 / 2 := by
  intro p
  obtain ⟨⟨hA_lo, _⟩, ⟨hκ_lo, _⟩, ⟨hdet_pos, _⟩, hF₁_neg, hF₂_pos, hF₂_Ep⟩ :=
    fig1_coeff_bounds hu
  have hA_pos : (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u := by linarith [hu.1]
  have hL_pos : (0 : ℝ) < Real.log ((1 : ℝ) * (1 - 1 / 2) + 1) := by
    rw [show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by norm_num]
    exact Real.log_pos (by norm_num)
  have hdet_ne : iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u) ≠ 0 := by
    rw [show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
    exact hdet_pos.ne'
  obtain ⟨h0, _, _, _⟩ := iterMap_boundaryConds (Q := 1) (U := 1) hA_pos.ne' one_ne_zero
    hL_pos.ne' hdet_ne
  let F₁ := iterF₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u)
  let F₂ := iterF₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u)
  let κ := Real.sqrt (100 * (1 + u))
  have hp_fn : (fun t ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u) =
      iterPorousProfile 1 1 10 (100 * u) F₁ F₂ := by
    ext t
    dsimp only [F₁, F₂]
    rw [iterPorousMap_def, show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
  have hmono : Monotone (fun t ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u) := by
    rw [hp_fn]
    refine monotone_of_deriv_nonneg ?_ (fun t ↦ ?_)
    · rw [show iterPorousProfile 1 1 10 (100 * u) F₁ F₂ = fun t ↦
          F₂ * Real.exp (Real.sqrt ((1 * 10 ^ 2 + 100 * u) / 1) * t) +
            F₁ * Real.exp (-Real.sqrt ((1 * 10 ^ 2 + 100 * u) / 1) * t) +
            1 / (1 * 10 ^ 2 + 100 * u) from funext (iterPorousProfile_def _ _ _ _ _ _)]
      fun_prop
    · rw [deriv_iterPorousProfile]
      have hsq : Real.sqrt ((1 * 10 ^ 2 + 100 * u) / 1) = κ := by
        dsimp only [κ]; rw [div_one, show (1 : ℝ) * 10 ^ 2 + 100 * u = 100 * (1 + u) by ring]
      rw [hsq]
      have ht1 : 0 ≤ F₂ * κ * Real.exp (κ * t) :=
        mul_nonneg (mul_nonneg hF₂_pos.le (by linarith)) (Real.exp_pos _).le
      have ht2 : F₁ * κ * Real.exp (-κ * t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hF₁_neg.le (by linarith))
          (Real.exp_pos _).le
      linarith
  have hp_ge : 0 ≤ p := by
    calc (0 : ℝ) = iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 0 u := h0.symm
      _ ≤ p := hmono hy.1
  have hp_lam_lt : iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u < 1 / 2 := by
    rw [congrFun hp_fn (1 / 2), iterPorousProfile_apply]
    have hsq : Real.sqrt ((1 * 10 ^ 2 + 100 * u) / 1) = κ := by
      dsimp only [κ]; rw [div_one, show (1 : ℝ) * 10 ^ 2 + 100 * u = 100 * (1 + u) by ring]
    rw [hsq]
    have hF₁_term : F₁ * Real.exp (-κ * (1 / 2)) < 0 :=
      mul_neg_of_neg_of_pos hF₁_neg (Real.exp_pos _)
    have hinv_le : 1 / ((1 : ℝ) * 10 ^ 2 + 100 * u) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hEp_eq : Real.exp (κ * (1 / 2)) = Real.exp (κ / 2) := by ring_nf
    rw [hEp_eq]
    linarith
  have hp_le_lam : p ≤ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u :=
    hmono hy.2
  exact ⟨hp_ge, lt_of_le_of_lt hp_le_lam hp_lam_lt⟩

private lemma fig1_fluid_bounds {y u : ℝ}
    (hy : y ∈ Set.Icc (1 / 2 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, _, ⟨hdet_pos, _⟩, _, _, _⟩ := fig1_coeff_bounds hu
  have hA_pos : (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u := by linarith [hu.1]
  have hL_pos : (0 : ℝ) < Real.log ((1 : ℝ) * (1 - 1 / 2) + 1) := by
    rw [show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by norm_num]
    exact Real.log_pos (by norm_num)
  have hdet_ne : iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u) ≠ 0 := by
    rw [show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
    exact hdet_pos.ne'
  obtain ⟨_, hlam, _, h1⟩ := iterMap_boundaryConds (Q := 1) (U := 1) hA_pos.ne' one_ne_zero
    hL_pos.ne' hdet_ne
  obtain ⟨hp_ge, hp_lt⟩ := fig1_porous_bounds ⟨by norm_num, le_rfl⟩ hu
  obtain ⟨hL_gt, hL_lt⟩ := fig1_log_three_div_two_bounds
  let E₁ := iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u)
  let E₂ := iterE₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u)
  have hf_fn : (fun t ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u) =
      iterFluidProfile 1 1 (1 / 2) E₁ E₂ := by
    ext t
    dsimp only [E₁, E₂]
    rw [iterFluidMap_def, show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
  have hderiv_pos : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      0 ≤ deriv (fun s ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 s u) t := by
    intro t ht
    rw [hf_fn, deriv_iterFluidProfile one_ne_zero (by linarith [ht.1])]
    have hE₁_eq : 1 * (1 / 2) - E₁ - 1 / 1 =
        -(1 / Real.log (3 / 2)) *
          (3 / 2 - iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u) := by
      dsimp only [E₁]
      rw [iterE₁_def, show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by norm_num]
      simp only [iterPorousMap_def, show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
      ring
    rw [hE₁_eq]
    have hnum_gt : 3 / 2 - iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u > 1 := by
      linarith
    have hquo_gt : 2 < (1 / Real.log (3 / 2)) *
        (3 / 2 - iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u) := by
      have h1L : 2 < 1 / Real.log (3 / 2) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      nlinarith
    have hden_pos : 0 < (1 : ℝ) * (t - 1 / 2) + 1 := by linarith [ht.1]
    have hden_le : (1 : ℝ) * (t - 1 / 2) + 1 ≤ 3 / 2 := by linarith [ht.2]
    have hdiv_ge : 1 ≤ ((1 / Real.log (3 / 2)) *
        (3 / 2 - iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u)) /
        ((1 : ℝ) * (t - 1 / 2) + 1) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    have hmain : -1 / (1 : ℝ) -
        (-(1 / Real.log (3 / 2)) *
          (3 / 2 - iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u)) /
          ((1 : ℝ) * (t - 1 / 2) + 1) =
        ((1 / Real.log (3 / 2)) *
          (3 / 2 - iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u)) /
          ((1 : ℝ) * (t - 1 / 2) + 1) - 1 := by ring
    rw [hmain]
    linarith
  have hmono : MonotoneOn (fun s ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 s u)
      (Set.Icc (1 / 2 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ fun t ht ↦ ?_
    · rw [hf_fn]
      refine ContinuousOn.add (ContinuousOn.sub (by fun_prop) ?_) continuousOn_const
      refine ContinuousOn.mul
        (ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ one_ne_zero) continuousOn_const
      exact ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1]
    · intro t ht
      rw [interior_Icc] at ht ⊢
      rw [hf_fn, funext (iterFluidProfile_def 1 1 (1 / 2) E₁ E₂)]
      have harg : (1 : ℝ) * (t - 1 / 2) + 1 ≠ 0 := by linarith [ht.1]
      have hlin_diff : DifferentiableAt ℝ (fun s : ℝ ↦ (1 : ℝ) * (s - 1 / 2) + 1) t := by fun_prop
      have hlog_diff : DifferentiableAt ℝ (fun s : ℝ ↦ Real.log ((1 : ℝ) * (s - 1 / 2) + 1)) t :=
        hlin_diff.log harg
      exact ((((differentiableAt_id.const_mul (-1 : ℝ)).div_const 1).sub
        ((hlog_diff.div_const 1).mul_const _)).add
          (differentiableAt_const _)).differentiableWithinAt
    · rw [interior_Icc] at ht
      exact hderiv_pos t ⟨ht.1.le, ht.2.le⟩
  have hlo : 0 ≤ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u := by
    calc (0 : ℝ) ≤ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u := hp_ge
      _ = iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) u := hlam.symm
      _ ≤ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u :=
        hmono ⟨le_rfl, by norm_num⟩ hy hy.1
  have hhi : iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u ≤ 1 := by
    calc iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u
        ≤ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 1 u :=
          hmono hy ⟨by norm_num, le_rfl⟩ hy.2
      _ = 1 := h1
  exact ⟨hlo, hhi⟩

private lemma fig1_barrier_bounds :
    let φ : ℝ → ℝ := fun y ↦ Real.exp ((7 / 2 : ℝ) * y) + Real.exp (-(7 / 2 : ℝ) * y)
    (∀ y : ℝ, 2 ≤ φ y) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), φ y ≤ φ (1 / 2)) ∧
    3 * φ (1 / 2) < (7 / 2 : ℝ) * (Real.exp (7 / 4) - Real.exp (-7 / 4)) ∧
    φ (1 / 2) < 7 ∧
    (100 / (100 - 49 / 4 : ℝ)) * (2 / 5 + (1 / 100) * (φ (1 / 2) / 2)) ≤ 1 / 2 := by
  intro φ
  have h1_lt := Real.exp_one_lt_d9
  have h1_gt := Real.exp_one_gt_d9
  have h0 := Real.exp_pos 1
  have hge2 : ∀ y : ℝ, 2 ≤ φ y := fun y ↦ by
    dsimp only [φ]
    have hmul : Real.exp ((7 / 2 : ℝ) * y) * Real.exp (-(7 / 2 : ℝ) * y) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq : 0 ≤ (Real.exp ((7 / 2 : ℝ) * y) - 1) ^ 2 := sq_nonneg _
    have hpos : 0 < Real.exp ((7 / 2 : ℝ) * y) := Real.exp_pos _
    nlinarith
  have hmono_φ : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), φ y ≤ φ (1 / 2) := by
    intro y hy
    dsimp only [φ]
    have hpow : Real.exp ((7 / 2 : ℝ) * y) ≤ Real.exp (7 / 4) := by
      rw [Real.exp_le_exp]; linarith [hy.2]
    have hexp_inv : ∀ t : ℝ, Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg
    have h1 : 1 ≤ Real.exp ((7 / 2 : ℝ) * y) := by
      rw [Real.one_le_exp_iff]; linarith [hy.1]
    have hdiff : (Real.exp ((7 / 2 : ℝ) * y) + Real.exp (-(7 / 2 : ℝ) * y)) ≤
        (Real.exp ((7 / 2 : ℝ) * (1 / 2)) + Real.exp (-(7 / 2 : ℝ) * (1 / 2))) := by
      rw [show (7 / 2 : ℝ) * (1 / 2) = 7 / 4 by ring,
        show -(7 / 2 : ℝ) * y = -((7 / 2 : ℝ) * y) by ring,
        show -(7 / 2 : ℝ) * (1 / 2) = -(7 / 4 : ℝ) by ring,
        Real.exp_neg, Real.exp_neg]
      have ha : 1 ≤ Real.exp ((7 / 2 : ℝ) * y) := h1
      have hb : Real.exp ((7 / 2 : ℝ) * y) ≤ Real.exp (7 / 4) := hpow
      have hposa : 0 < Real.exp ((7 / 2 : ℝ) * y) := Real.exp_pos _
      have hposb : 0 < Real.exp (7 / 4) := Real.exp_pos _
      have hsub : (Real.exp (7 / 4) - Real.exp ((7 / 2 : ℝ) * y)) *
          (Real.exp (7 / 4) * Real.exp ((7 / 2 : ℝ) * y) - 1) ≥ 0 :=
        mul_nonneg (by linarith) (by nlinarith)
      have hid : (Real.exp (7 / 4) + (Real.exp (7 / 4))⁻¹) -
          (Real.exp ((7 / 2 : ℝ) * y) + (Real.exp ((7 / 2 : ℝ) * y))⁻¹) =
          ((Real.exp (7 / 4) - Real.exp ((7 / 2 : ℝ) * y)) *
            (Real.exp (7 / 4) * Real.exp ((7 / 2 : ℝ) * y) - 1)) /
            (Real.exp (7 / 4) * Real.exp ((7 / 2 : ℝ) * y)) := by
        field_simp [hposa.ne', hposb.ne']; ring
      linarith [div_nonneg hsub (mul_pos hposb hposa).le]
    exact hdiff
  have hexp7_gt : 169 < Real.exp 7 := by
    have hp7 : (169 : ℝ) < Real.exp 1 ^ 7 := by
      have hp2 : (7 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      have hp4 : (49 : ℝ) < Real.exp 1 ^ 4 := by nlinarith
      have hp6 : (343 : ℝ) < Real.exp 1 ^ 6 := by nlinarith
      nlinarith
    have h7eq : Real.exp 7 = Real.exp 1 ^ 7 := by
      rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    linarith
  have hexp72_gt : 13 < Real.exp (7 / 2) := by
    have hsq : Real.exp (7 / 2) ^ 2 = Real.exp 7 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (7 / 2)]
  have hrobin : 3 * φ (1 / 2) < (7 / 2 : ℝ) * (Real.exp (7 / 4) - Real.exp (-7 / 4)) := by
    dsimp only [φ]
    rw [show (7 / 2 : ℝ) * (1 / 2) = 7 / 4 by ring,
      show -(7 / 2 : ℝ) * (1 / 2) = -(7 / 4 : ℝ) by ring]
    have hprod : Real.exp (7 / 4) * Real.exp (-(7 / 4)) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq : Real.exp (7 / 4) ^ 2 = Real.exp (7 / 2) := by
      rw [sq, ← Real.exp_add]; norm_num
    have hpos_m : 0 < Real.exp (-(7 / 4)) := Real.exp_pos _
    nlinarith
  have hφ_lt : φ (1 / 2) < 7 := by
    have hexp7_lt : Real.exp 7 < 1296 := by
      have hp2 : Real.exp 1 ^ 2 < (74 / 10 : ℝ) := by nlinarith
      have hp4 : Real.exp 1 ^ 4 < (55 : ℝ) := by nlinarith
      have hp6 : Real.exp 1 ^ 6 < (407 : ℝ) := by nlinarith
      have hp7 : Real.exp 1 ^ 7 < (1110 : ℝ) := by nlinarith
      have h7eq : Real.exp 7 = Real.exp 1 ^ 7 := by
        rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      linarith
    have hexp74_lt : Real.exp (7 / 4) < 6 := by
      have h4 : Real.exp (7 / 4) ^ 4 = Real.exp 7 := by
        calc Real.exp (7 / 4) ^ 4 = Real.exp ((4 : ℕ) * (7 / 4 : ℝ)) := (Real.exp_nat_mul _ 4).symm
          _ = Real.exp 7 := by norm_num
      have hpos4 : 0 < Real.exp (7 / 4) := Real.exp_pos _
      by_contra hge
      push Not at hge
      have : (6 : ℝ) ^ 4 ≤ Real.exp (7 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    have hem_lt : Real.exp (-(7 / 4)) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    dsimp only [φ]
    rw [show (7 / 2 : ℝ) * (1 / 2) = 7 / 4 by ring,
      show -(7 / 2 : ℝ) * (1 / 2) = -(7 / 4 : ℝ) by ring]
    linarith
  have hbound : (100 / (100 - 49 / 4 : ℝ)) * (2 / 5 + (1 / 100) * (φ (1 / 2) / 2)) ≤ 1 / 2 := by
    linarith
  exact ⟨hge2, hmono_φ, hrobin, hφ_lt, hbound⟩

private lemma fig1_rem_pos {u₁ u₂ z₀ p2 φ₀ φh : ℝ}
    (hu₁ : 0 ≤ u₁) (hφ₀ : 0 < φ₀) (hφh : 0 < φh) (hz₀ : (1 / 2) * |u₁ - u₂| / φh < z₀)
    (hp2_ge : 0 ≤ p2) (hp2_le : p2 / φ₀ ≤ (2 / 5) / φh + (1 / 100) / 2)
    (hb : (100 / (100 - 49 / 4 : ℝ)) * (2 / 5 + (1 / 100) * (φh / 2)) ≤ 1 / 2) :
    0 < (100 * (1 + u₁) - 49 / 4) * z₀ + 100 * (u₁ - u₂) * (p2 / φ₀) := by
  have hz_pos : 0 < z₀ := lt_of_le_of_lt (div_nonneg (by positivity) hφh.le) hz₀
  have h1 : (100 - 49 / 4 : ℝ) * ((1 / 2) * |u₁ - u₂| / φh) < (100 * (1 + u₁) - 49 / 4) * z₀ :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hz₀ (by norm_num))
      (mul_le_mul_of_nonneg_right (by linarith) hz_pos.le)
  have hprod : 100 * (p2 / φ₀) ≤ (100 - 49 / 4) * ((1 / 2) / φh) := by
    have hA : 100 * (p2 / φ₀) ≤ 100 * ((2 / 5) / φh + (1 / 100) / 2) :=
      mul_le_mul_of_nonneg_left hp2_le (by norm_num)
    have hmul : (100 / (100 - 49 / 4 : ℝ)) * (2 / 5 + (1 / 100) * (φh / 2)) * (1 / φh) ≤
        (1 / 2) * (1 / φh) :=
      mul_le_mul_of_nonneg_right hb (one_div_nonneg.mpr hφh.le)
    have hEq : (100 / (100 - 49 / 4 : ℝ)) * (2 / 5 + (1 / 100) * (φh / 2)) * (1 / φh) =
        (100 * ((2 / 5) / φh + (1 / 100) / 2)) / (100 - 49 / 4) := by
      field_simp [hφh.ne']
    rw [hEq, div_le_iff₀ (by norm_num : (0 : ℝ) < 100 - 49 / 4)] at hmul
    linarith [show (1 / 2 : ℝ) * (1 / φh) = (1 / 2) / φh by ring]
  have h2 : 100 * |u₁ - u₂| * (p2 / φ₀) ≤ (100 - 49 / 4) * ((1 / 2) * |u₁ - u₂| / φh) := by
    calc 100 * |u₁ - u₂| * (p2 / φ₀) = (100 * (p2 / φ₀)) * |u₁ - u₂| := by ring
      _ ≤ (100 - 49 / 4) * ((1 / 2) / φh) * |u₁ - u₂| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = (100 - 49 / 4) * ((1 / 2) * |u₁ - u₂| / φh) := by ring
  have h3 : -100 * (u₁ - u₂) * (p2 / φ₀) ≤ 100 * |u₁ - u₂| * (p2 / φ₀) :=
    mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (u₁ - u₂)])
      (div_nonneg hp2_ge hφ₀.le)
  linarith

private lemma fig1_porous_lipschitz_le {y u₁ u₂ : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u₁ -
        iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u₂ ≤
      (1 / 2) * |u₁ - u₂| := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp ((7 / 2 : ℝ) * t) + Real.exp (-(7 / 2 : ℝ) * t)
  obtain ⟨hφ_ge2, hφ_mono, hrobin, _, hbound⟩ := fig1_barrier_bounds
  have hφ_pos : ∀ t : ℝ, 0 < φ t := fun t ↦ by linarith [hφ_ge2 t]
  let p₁ : ℝ → ℝ := fun t ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₁
  let p₂ : ℝ → ℝ := fun t ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₂
  let δ : ℝ → ℝ := fun t ↦ p₁ t - p₂ t
  let z : ℝ → ℝ := fun t ↦ δ t / φ t
  let B : ℝ := (1 / 2) * |u₁ - u₂| / φ (1 / 2)
  have hB_nonneg : 0 ≤ B := div_nonneg (by positivity) (hφ_pos _).le
  by_contra hgt
  push Not at hgt
  have hz_gt : B < z y := by
    have h1 : B * φ y < δ y := by
      have hle : (1 / 2 : ℝ) * |u₁ - u₂| * (φ y / φ (1 / 2)) ≤ (1 / 2) * |u₁ - u₂| :=
        mul_le_of_le_one_right (by positivity) ((div_le_one (hφ_pos _)).mpr (hφ_mono y hy))
      have : B * φ y = (1 / 2) * |u₁ - u₂| * (φ y / φ (1 / 2)) := by
        dsimp only [B]; ring
      linarith only [hle, hgt, this]
    rwa [lt_div_iff₀ (hφ_pos y)]
  have hce : ∀ c : ℝ, ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (c * t)) :=
    fun c ↦ ContDiff.exp (ContDiff.mul contDiff_const contDiff_id)
  have hφ_cd : ContDiff ℝ 2 φ := (hce _).add (hce _)
  have hp₁_cd : ContDiff ℝ 2 p₁ := by
    let F₁ := iterF₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₁)
    let F₂ := iterF₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₁)
    have hfn : p₁ = iterPorousProfile 1 1 10 (100 * u₁) F₁ F₂ := by
      ext t
      dsimp only [p₁, F₁, F₂]
      rw [iterPorousMap_def, show (10 : ℝ) * 1 * 10 * u₁ = 100 * u₁ by ring]
    rw [hfn, funext (iterPorousProfile_def 1 1 10 (100 * u₁) F₁ F₂)]
    exact ((ContDiff.mul contDiff_const (hce _)).add
      (ContDiff.mul contDiff_const (hce _))).add contDiff_const
  have hp₂_cd : ContDiff ℝ 2 p₂ := by
    let F₁ := iterF₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂)
    let F₂ := iterF₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂)
    have hfn : p₂ = iterPorousProfile 1 1 10 (100 * u₂) F₁ F₂ := by
      ext t
      dsimp only [p₂, F₁, F₂]
      rw [iterPorousMap_def, show (10 : ℝ) * 1 * 10 * u₂ = 100 * u₂ by ring]
    rw [hfn, funext (iterPorousProfile_def 1 1 10 (100 * u₂) F₁ F₂)]
    exact ((ContDiff.mul contDiff_const (hce _)).add
      (ContDiff.mul contDiff_const (hce _))).add contDiff_const
  have hδ_cd : ContDiff ℝ 2 δ := hp₁_cd.sub hp₂_cd
  have hz_cd : ContDiff ℝ 2 z := hδ_cd.div hφ_cd (fun t ↦ (hφ_pos t).ne')
  obtain ⟨y₀, hy₀, hy₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩
    hz_cd.continuous.continuousOn
  have hz₀_gt : B < z y₀ := lt_of_lt_of_le hz_gt (hy₀_max hy)
  have hz₀_pos : 0 < z y₀ := lt_of_le_of_lt hB_nonneg hz₀_gt
  have hA₁_pos : (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u₁ := by linarith only [hu₁.1]
  have hA₂_pos : (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u₂ := by linarith only [hu₂.1]
  have hL_pos : (0 : ℝ) < Real.log ((1 : ℝ) * (1 - 1 / 2) + 1) := by
    rw [show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by norm_num]
    exact Real.log_pos (by norm_num)
  obtain ⟨_, _, ⟨hdet₁_pos, _⟩, _, _, _⟩ := fig1_coeff_bounds hu₁
  obtain ⟨_, ⟨hκ₂_lo, _⟩, ⟨hdet₂_pos, _⟩, hF₁₂_neg, hF₂₂_pos, hF₂₂_Ep⟩ := fig1_coeff_bounds hu₂
  have hdet₁_ne : iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u₁) ≠ 0 := by
    rw [show (10 : ℝ) * 1 * 10 * u₁ = 100 * u₁ by ring]; exact hdet₁_pos.ne'
  have hdet₂_ne : iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u₂) ≠ 0 := by
    rw [show (10 : ℝ) * 1 * 10 * u₂ = 100 * u₂ by ring]; exact hdet₂_pos.ne'
  obtain ⟨h10, h1lam, h1jump, h1U⟩ := iterMap_boundaryConds (Q := 1) (U := 1)
    hA₁_pos.ne' one_ne_zero hL_pos.ne' hdet₁_ne
  obtain ⟨h20, h2lam, h2jump, h2U⟩ := iterMap_boundaryConds (Q := 1) (U := 1)
    hA₂_pos.ne' one_ne_zero hL_pos.ne' hdet₂_ne
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ ((7 / 2 : ℝ) * (Real.exp ((7 / 2 : ℝ) * t) - Real.exp (-(7 / 2 : ℝ) * t))) t :=
    fun t ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ Real.exp ((7 / 2 : ℝ) * s))
          ((7 / 2 : ℝ) * Real.exp ((7 / 2 : ℝ) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (7 / 2 : ℝ)).exp
      have hb : HasDerivAt (fun s : ℝ ↦ Real.exp (-(7 / 2 : ℝ) * s))
          (-(7 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-(7 / 2 : ℝ))).exp
      convert ha.add hb using 1; ring
  have hφ_deriv2 : ∀ t : ℝ, deriv (deriv φ) t = (49 / 4 : ℝ) * φ t := fun t ↦ by
    have hfn : deriv φ = fun s ↦
        (7 / 2 : ℝ) * (Real.exp ((7 / 2 : ℝ) * s) - Real.exp (-(7 / 2 : ℝ) * s)) :=
      funext fun s ↦ (hφ_deriv s).deriv
    rw [hfn]
    have ha : HasDerivAt (fun s : ℝ ↦ Real.exp ((7 / 2 : ℝ) * s))
        ((7 / 2 : ℝ) * Real.exp ((7 / 2 : ℝ) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (7 / 2 : ℝ)).exp
    have hb : HasDerivAt (fun s : ℝ ↦ Real.exp (-(7 / 2 : ℝ) * s))
        (-(7 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-(7 / 2 : ℝ))).exp
    have hc : HasDerivAt
        (fun s : ℝ ↦ (7 / 2 : ℝ) * (Real.exp ((7 / 2 : ℝ) * s) - Real.exp (-(7 / 2 : ℝ) * s)))
        ((49 / 4 : ℝ) * φ t) t := by
      convert (ha.sub hb).const_mul (7 / 2 : ℝ) using 1
      dsimp only [φ]; ring
    exact hc.deriv
  rcases eq_or_lt_of_le hy₀.1 with hy₀_0 | hy₀_gt
  · have hp1_0 : p₁ 0 = 0 := h10
    have hp2_0 : p₂ 0 = 0 := h20
    have hz0 : z y₀ = 0 := by
      dsimp only [z, δ]; rw [← hy₀_0, hp1_0, hp2_0]; simp
    linarith only [hz0, hz₀_pos]
  rcases eq_or_lt_of_le hy₀.2 with hy₀_top | hy₀_lt
  · have hδ_top : deriv δ (1 / 2) = (5 - 1 / Real.log (3 / 2)) * δ (1 / 2) := by
      have hdiff1 : DifferentiableAt ℝ p₁ (1 / 2) := hp₁_cd.differentiable two_ne_zero (1 / 2)
      have hdiff2 : DifferentiableAt ℝ p₂ (1 / 2) := hp₂_cd.differentiable two_ne_zero (1 / 2)
      have hderiv_sub : deriv δ (1 / 2) = deriv p₁ (1 / 2) - deriv p₂ (1 / 2) :=
        deriv_sub hdiff1 hdiff2
      have huf1 : deriv (fun t ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₁) (1 / 2) =
          iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₁) - 1 * (1 / 2) := by
        have h := deriv_iterFluidProfile_at_lam (Q := 1) (f := 1) (lam := 1 / 2)
          (E₁ := iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₁))
          (E₂ := iterE₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₁)) one_ne_zero
        have hfn : (fun t ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₁) =
            iterFluidProfile 1 1 (1 / 2)
              (iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₁))
              (iterE₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₁)) := by
          ext t; rw [iterFluidMap_def, show (10 : ℝ) * 1 * 10 * u₁ = 100 * u₁ by ring]
        rw [hfn]; exact h
      have huf2 : deriv (fun t ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₂) (1 / 2) =
          iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂) - 1 * (1 / 2) := by
        have h := deriv_iterFluidProfile_at_lam (Q := 1) (f := 1) (lam := 1 / 2)
          (E₁ := iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂))
          (E₂ := iterE₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂)) one_ne_zero
        have hfn : (fun t ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₂) =
            iterFluidProfile 1 1 (1 / 2)
              (iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂))
              (iterE₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂)) := by
          ext t; rw [iterFluidMap_def, show (10 : ℝ) * 1 * 10 * u₂ = 100 * u₂ by ring]
        rw [hfn]; exact h
      have hE1_diff :
          iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₁) -
            iterE₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂) =
          -(1 / Real.log (3 / 2)) * δ (1 / 2) := by
        dsimp only [δ, p₁, p₂]
        simp only [iterE₁_def, iterPorousMap_def,
          show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by norm_num,
          show (10 : ℝ) * 1 * 10 * u₁ = 100 * u₁ by ring,
          show (10 : ℝ) * 1 * 10 * u₂ = 100 * u₂ by ring]
        ring
      have hp1_eq : 1 * deriv p₁ (1 / 2) -
          deriv (fun t ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₁) (1 / 2) =
          10 * (1 / 2) * 1 * p₁ (1 / 2) := h1jump
      have hp2_eq : 1 * deriv p₂ (1 / 2) -
          deriv (fun t ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₂) (1 / 2) =
          10 * (1 / 2) * 1 * p₂ (1 / 2) := h2jump
      have hδ_val : δ (1 / 2) = p₁ (1 / 2) - p₂ (1 / 2) := rfl
      rw [hderiv_sub]
      linarith only [hp1_eq, hp2_eq, huf1, huf2, hE1_diff, hδ_val]
    have hz_deriv_neg : deriv z (1 / 2) < 0 := by
      have hδd : HasDerivAt δ (deriv δ (1 / 2)) (1 / 2) :=
        (hδ_cd.differentiable two_ne_zero (1 / 2)).hasDerivAt
      have hφd := hφ_deriv (1 / 2)
      have hdiv := hδd.div hφd (hφ_pos (1 / 2)).ne'
      change deriv (δ / φ) (1 / 2) < 0
      rw [hdiv.deriv, hδ_top]
      have hL_lt := fig1_log_three_div_two_bounds.2
      have hL_pos2 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
      have hc1_lt3 : 5 - 1 / Real.log (3 / 2) < 3 := by
        have : 2 < 1 / Real.log (3 / 2) := by
          rw [lt_div_iff₀ hL_pos2]; linarith only [hL_lt]
        linarith only [this]
      have hδ_pos : 0 < δ (1 / 2) := by
        have : z (1 / 2) = δ (1 / 2) / φ (1 / 2) := rfl
        rw [hy₀_top] at hz₀_pos
        exact (div_pos_iff.mp hz₀_pos).resolve_right (fun h ↦ (hφ_pos _).not_gt h.2) |>.1
      have hnum_neg : (5 - 1 / Real.log (3 / 2)) * δ (1 / 2) * φ (1 / 2) -
          δ (1 / 2) * ((7 / 2 : ℝ) * (Real.exp ((7 / 2 : ℝ) * (1 / 2)) -
            Real.exp (-(7 / 2 : ℝ) * (1 / 2)))) < 0 := by
        rw [show (7 / 2 : ℝ) * (1 / 2) = 7 / 4 by ring,
          show -(7 / 2 : ℝ) * (1 / 2) = -(7 / 4 : ℝ) by ring]
        have h1 : (5 - 1 / Real.log (3 / 2)) * φ (1 / 2) < 3 * φ (1 / 2) :=
          mul_lt_mul_of_pos_right hc1_lt3 (hφ_pos _)
        have h2 : (5 - 1 / Real.log (3 / 2)) * φ (1 / 2) <
            (7 / 2 : ℝ) * (Real.exp (7 / 4) - Real.exp (-7 / 4)) := lt_trans h1 hrobin
        have h3 := mul_lt_mul_of_pos_left h2 hδ_pos
        linarith only [h3]
      exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (hφ_pos _))
    have hz_nonneg : 0 ≤ deriv z (1 / 2) := by
      have hslope := hasDerivAt_iff_tendsto_slope.mp
        (hz_cd.differentiable two_ne_zero (1 / 2)).hasDerivAt
      have hne : Filter.NeBot (nhdsWithin (1 / 2 : ℝ) (Set.Ioo 0 (1 / 2))) :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]; exact ⟨by norm_num, le_rfl⟩)
      refine ge_of_tendsto
        (hslope.mono_left
          (nhdsWithin_mono (1 / 2) (s := Set.Ioo 0 (1 / 2)) (t := {1 / 2}ᶜ) fun _ h ↦ h.2.ne))
        ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field]
      have hle : z t ≤ z (1 / 2) := hy₀_top ▸ hy₀_max ⟨ht.1.le, ht.2.le⟩
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr ht.2.le)
    linarith only [hz_deriv_neg, hz_nonneg]
  · have hloc_max : IsLocalMax z y₀ :=
      hy₀_max.isLocalMax (Icc_mem_nhds hy₀_gt hy₀_lt)
    have hz'_0 : deriv z y₀ = 0 := hloc_max.deriv_eq_zero
    have hz_cd1 : ContDiff ℝ 1 (deriv z) := by
      have hfn : deriv z = fun t ↦ fderiv ℝ z t (1 : ℝ) := by
        ext t; exact ((hz_cd.differentiable two_ne_zero t).hasFDerivAt.hasDerivAt).deriv
      rw [hfn]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hz_cd.fderiv_right (by norm_num))
    have hz''_nonpos : deriv (deriv z) y₀ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hdz_at : HasDerivAt (deriv z) (deriv (deriv z) y₀) y₀ :=
        (hz_cd1.differentiable one_ne_zero y₀).hasDerivAt
      have hlt_nhds : ∀ᶠ t in nhdsWithin y₀ (Set.Ioi y₀), 0 < deriv z t := by
        have hslope := hasDerivAt_iff_tendsto_slope.mp hdz_at
        have hslope_gt : ∀ᶠ t in nhdsWithin y₀ (Set.Ioi y₀), 0 < slope (deriv z) y₀ t :=
          (hslope.mono_left
            (nhdsWithin_mono y₀ (s := Set.Ioi y₀) (t := {y₀}ᶜ) fun _ h ↦ ne_of_gt h)).eventually
            (lt_mem_nhds hpos)
        filter_upwards [hslope_gt, self_mem_nhdsWithin] with t ht hty
        have hsub : 0 < t - y₀ := sub_pos.mpr hty
        rw [slope_def_field] at ht
        have hmul := mul_pos hsub ht
        rw [mul_div_cancel₀ _ hsub.ne', hz'_0, sub_zero] at hmul
        exact hmul
      obtain ⟨b, hb_gt, hb_pos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlt_nhds
      let b' := min b ((y₀ + 1 / 2) / 2)
      have hb'_gt : y₀ < b' := lt_min hb_gt (by linarith only [hy₀_lt])
      have hb'_le : b' ≤ 1 / 2 := le_trans (min_le_right _ _) (by linarith only [hy₀_lt])
      have hmono_z : StrictMonoOn z (Set.Icc y₀ b') := by
        refine strictMonoOn_of_deriv_pos (convex_Icc y₀ b')
          hz_cd.continuous.continuousOn fun t ht ↦ ?_
        rw [interior_Icc] at ht
        exact hb_pos ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have hlt_z : z y₀ < z b' :=
        hmono_z ⟨le_rfl, hb'_gt.le⟩ ⟨hb'_gt.le, le_rfl⟩ hb'_gt
      have hmax_z : z b' ≤ z y₀ := hy₀_max ⟨by linarith only [hy₀.1, hb'_gt], hb'_le⟩
      linarith only [hlt_z, hmax_z]
    have hδ_eq : δ = fun t ↦ φ t * z t := by
      ext t; dsimp only [z]; rw [mul_div_cancel₀ _ (hφ_pos t).ne']
    have hδ''_eq : deriv (deriv δ) y₀ = φ y₀ * deriv (deriv z) y₀ + (49 / 4 : ℝ) * δ y₀ := by
      have hδ'_fn : deriv δ = fun t ↦ deriv φ t * z t + φ t * deriv z t := by
        ext t
        rw [hδ_eq]
        exact deriv_mul (hφ_cd.differentiable two_ne_zero t)
          (hz_cd.differentiable two_ne_zero t)
      have hφ_cd1 : ContDiff ℝ 1 (deriv φ) := by
        have hfn : deriv φ = fun s ↦
            (7 / 2 : ℝ) * (Real.exp ((7 / 2 : ℝ) * s) - Real.exp (-(7 / 2 : ℝ) * s)) :=
          funext fun s ↦ (hφ_deriv s).deriv
        rw [hfn]
        exact ContDiff.mul contDiff_const
          (ContDiff.sub (ContDiff.exp (ContDiff.mul contDiff_const contDiff_id))
            (ContDiff.exp (ContDiff.mul contDiff_const contDiff_id)))
      have h1 : HasDerivAt (fun t ↦ deriv φ t * z t)
          (deriv (deriv φ) y₀ * z y₀ + deriv φ y₀ * deriv z y₀) y₀ :=
        ((hφ_cd1.differentiable one_ne_zero y₀).hasDerivAt).mul
          ((hz_cd.differentiable two_ne_zero y₀).hasDerivAt)
      have h2 : HasDerivAt (fun t ↦ φ t * deriv z t)
          (deriv φ y₀ * deriv z y₀ + φ y₀ * deriv (deriv z) y₀) y₀ :=
        ((hφ_cd.differentiable two_ne_zero y₀).hasDerivAt).mul
          ((hz_cd1.differentiable one_ne_zero y₀).hasDerivAt)
      have hsum : HasDerivAt (fun t ↦ deriv φ t * z t + φ t * deriv z t)
          ((deriv (deriv φ) y₀ * z y₀ + deriv φ y₀ * deriv z y₀) +
            (deriv φ y₀ * deriv z y₀ + φ y₀ * deriv (deriv z) y₀)) y₀ := h1.add h2
      rw [hδ'_fn, hsum.deriv, hφ_deriv2 y₀, hz'_0]
      have hdz_eq : z y₀ * φ y₀ = δ y₀ := by dsimp only [z]; field_simp [(hφ_pos y₀).ne']
      rw [show (49 / 4 : ℝ) * φ y₀ * z y₀ + deriv φ y₀ * 0 +
          (deriv φ y₀ * 0 + φ y₀ * deriv (deriv z) y₀) =
          φ y₀ * deriv (deriv z) y₀ + (49 / 4 : ℝ) * (z y₀ * φ y₀) by ring, hdz_eq]
    have hp₁_ode := iterPorousMap_ode (Q := 1) (f := 1) (lam := 1 / 2)
      (M := 1) (a := 1) (ε := 10) (β := 1 / 2) (b := 1) (F := 10) (U := 1)
      one_pos hA₁_pos y₀
    have hp₂_ode := iterPorousMap_ode (Q := 1) (f := 1) (lam := 1 / 2)
      (M := 1) (a := 1) (ε := 10) (β := 1 / 2) (b := 1) (F := 10) (U := 1)
      one_pos hA₂_pos y₀
    simp only [iterLinearPorousOp_apply, one_mul] at hp₁_ode hp₂_ode
    have hp₁'' : deriv (deriv p₁) y₀ = (100 * (1 + u₁)) * p₁ y₀ - 1 := by
      have hp1_eq : (fun t ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₁) = p₁ := rfl
      rw [hp1_eq] at hp₁_ode
      linarith only [hp₁_ode]
    have hp₂'' : deriv (deriv p₂) y₀ = (100 * (1 + u₂)) * p₂ y₀ - 1 := by
      have hp2_eq : (fun t ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 t u₂) = p₂ := rfl
      rw [hp2_eq] at hp₂_ode
      linarith only [hp₂_ode]
    have hδ''_ode : deriv (deriv δ) y₀ =
        100 * (1 + u₁) * δ y₀ + 100 * (u₁ - u₂) * p₂ y₀ := by
      have hdiff_sub : deriv (deriv δ) y₀ = deriv (deriv p₁) y₀ - deriv (deriv p₂) y₀ := by
        have hp1' : ContDiff ℝ 1 (deriv p₁) := by
          have hfn : deriv p₁ = fun t ↦ fderiv ℝ p₁ t (1 : ℝ) := by
            ext t; exact ((hp₁_cd.differentiable two_ne_zero t).hasFDerivAt.hasDerivAt).deriv
          rw [hfn]
          exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
            (hp₁_cd.fderiv_right (by norm_num))
        have hp2' : ContDiff ℝ 1 (deriv p₂) := by
          have hfn : deriv p₂ = fun t ↦ fderiv ℝ p₂ t (1 : ℝ) := by
            ext t; exact ((hp₂_cd.differentiable two_ne_zero t).hasFDerivAt.hasDerivAt).deriv
          rw [hfn]
          exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
            (hp₂_cd.fderiv_right (by norm_num))
        have hfn : deriv δ = fun t ↦ deriv p₁ t - deriv p₂ t := funext fun t ↦
          deriv_sub (hp₁_cd.differentiable two_ne_zero t) (hp₂_cd.differentiable two_ne_zero t)
        rw [hfn]
        exact deriv_sub (hp1'.differentiable one_ne_zero y₀) (hp2'.differentiable one_ne_zero y₀)
      have hδ_val : δ y₀ = p₁ y₀ - p₂ y₀ := rfl
      rw [hdiff_sub, hp₁'', hp₂'', hδ_val]
      ring
    have hp₂_bound : p₂ y₀ / φ y₀ ≤ (2 / 5) / φ (1 / 2) + (1 / 100) / 2 := by
      let F₁₂ := iterF₁ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂)
      let F₂₂ := iterF₂ 1 1 (1 / 2) 1 1 10 (1 / 2) 1 1 (100 * u₂)
      let κ₂ := Real.sqrt (100 * (1 + u₂))
      have hp2_eq : p₂ y₀ = F₂₂ * Real.exp (κ₂ * y₀) + F₁₂ * Real.exp (-κ₂ * y₀) +
          1 / (100 * (1 + u₂)) := by
        dsimp only [p₂, F₁₂, F₂₂, κ₂]
        rw [iterPorousMap_def, iterPorousProfile_def]
        have h100 : (10 : ℝ) * 1 * 10 * u₂ = 100 * u₂ := by ring
        have hA' : (1 : ℝ) * 10 ^ 2 + 100 * u₂ = 100 * (1 + u₂) := by ring
        have hAdiv : ((1 : ℝ) * 10 ^ 2 + 100 * u₂) / 1 = 100 * (1 + u₂) := by ring
        rw [h100, hAdiv, hA']
      have hexp_ratio : Real.exp (κ₂ * y₀) / φ y₀ ≤ Real.exp (κ₂ / 2) / φ (1 / 2) := by
        let g : ℝ → ℝ := fun t ↦ Real.exp (κ₂ * t) / φ t
        have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
              (by dsimp only [φ]; fun_prop) fun t _ ↦ (hφ_pos t).ne')
            (fun t _ ↦ (((hasDerivAt_id' t).const_mul κ₂).exp.div
              (hφ_deriv t) (hφ_pos t).ne').differentiableAt.differentiableWithinAt)
            fun t ht ↦ ?_
          have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (κ₂ * s)) (κ₂ * Real.exp (κ₂ * t)) t := by
            simpa [mul_comm] using ((hasDerivAt_id' t).const_mul κ₂).exp
          have hdiv := h1.div (hφ_deriv t) (hφ_pos t).ne'
          change 0 ≤ deriv ((fun s ↦ Real.exp (κ₂ * s)) / φ) t
          rw [hdiv.deriv]
          refine div_nonneg ?_ (sq_nonneg _)
          have hκφ : (7 / 2 : ℝ) * (Real.exp ((7 / 2 : ℝ) * t) - Real.exp (-(7 / 2 : ℝ) * t)) ≤
              κ₂ * φ t := by
            dsimp only [φ]
            have h72 : (7 / 2 : ℝ) ≤ κ₂ := by linarith only [hκ₂_lo]
            have he1 := Real.exp_pos ((7 / 2 : ℝ) * t)
            have he2 := Real.exp_pos (-(7 / 2 : ℝ) * t)
            nlinarith only [h72, he1, he2]
          have he3 := Real.exp_pos (κ₂ * t)
          nlinarith only [hκφ, he3]
        have hle := hg_mono ⟨hy₀.1, hy₀.2⟩ ⟨by norm_num, le_rfl⟩ hy₀.2
        dsimp only [g] at hle
        rwa [show κ₂ * (1 / 2) = κ₂ / 2 by ring] at hle
      have hF₁_le : F₁₂ * Real.exp (-κ₂ * y₀) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hF₁₂_neg.le (Real.exp_pos _).le
      have hinv_le : 1 / (100 * (1 + u₂)) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by linarith only [hu₂.1]) (by norm_num)]; linarith only [hu₂.1]
      have hφ2_ge : 2 ≤ φ y₀ := hφ_ge2 y₀
      have h1 : F₂₂ * Real.exp (κ₂ * y₀) / φ y₀ ≤ (2 / 5) / φ (1 / 2) := by
        have hmul := mul_le_mul_of_nonneg_left hexp_ratio hF₂₂_pos.le
        have h2 : F₂₂ * Real.exp (κ₂ / 2) / φ (1 / 2) ≤ (2 / 5) / φ (1 / 2) :=
          div_le_div_of_nonneg_right hF₂₂_Ep.le (hφ_pos _).le
        linarith only [hmul, h2,
          show F₂₂ * Real.exp (κ₂ * y₀) / φ y₀ = F₂₂ * (Real.exp (κ₂ * y₀) / φ y₀) by ring,
          show F₂₂ * (Real.exp (κ₂ / 2) / φ (1 / 2)) = F₂₂ * Real.exp (κ₂ / 2) / φ (1 / 2) by ring]
      have h2 : (1 / (100 * (1 + u₂))) / φ y₀ ≤ (1 / 100) / 2 := by
        calc (1 / (100 * (1 + u₂))) / φ y₀ ≤ (1 / 100) / φ y₀ :=
              div_le_div_of_nonneg_right hinv_le (hφ_pos _).le
          _ ≤ (1 / 100) / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hφ2_ge
      rw [hp2_eq]
      have hsplit : (F₂₂ * Real.exp (κ₂ * y₀) + F₁₂ * Real.exp (-κ₂ * y₀) +
          1 / (100 * (1 + u₂))) / φ y₀ =
          F₂₂ * Real.exp (κ₂ * y₀) / φ y₀ + F₁₂ * Real.exp (-κ₂ * y₀) / φ y₀ +
          (1 / (100 * (1 + u₂))) / φ y₀ := by ring
      have hneg_div : F₁₂ * Real.exp (-κ₂ * y₀) / φ y₀ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hF₁_le (hφ_pos _).le
      linarith only [hsplit, h1, hneg_div, h2]
    have hp₂_nonneg : 0 ≤ p₂ y₀ := (fig1_porous_bounds ⟨hy₀.1, hy₀.2⟩ hu₂).1
    have hrem : 0 < (100 * (1 + u₁) - 49 / 4) * z y₀ + 100 * (u₁ - u₂) * (p₂ y₀ / φ y₀) :=
      fig1_rem_pos hu₁.1 (hφ_pos y₀) (hφ_pos (1 / 2)) hz₀_gt hp₂_nonneg hp₂_bound hbound
    have hmul_pos : 0 < φ y₀ * deriv (deriv z) y₀ := by
      have hdz : φ y₀ * z y₀ = δ y₀ := by dsimp only [z]; field_simp [(hφ_pos y₀).ne']
      have hp2z : φ y₀ * (p₂ y₀ / φ y₀) = p₂ y₀ := by field_simp [(hφ_pos y₀).ne']
      have hid : φ y₀ * ((100 * (1 + u₁) - 49 / 4) * z y₀ + 100 * (u₁ - u₂) * (p₂ y₀ / φ y₀)) =
          φ y₀ * deriv (deriv z) y₀ := by
        calc φ y₀ * ((100 * (1 + u₁) - 49 / 4) * z y₀ + 100 * (u₁ - u₂) * (p₂ y₀ / φ y₀))
            = (100 * (1 + u₁) - 49 / 4) * (φ y₀ * z y₀) +
                100 * (u₁ - u₂) * (φ y₀ * (p₂ y₀ / φ y₀)) := by ring
          _ = (100 * (1 + u₁) - 49 / 4) * δ y₀ + 100 * (u₁ - u₂) * p₂ y₀ := by rw [hdz, hp2z]
          _ = φ y₀ * deriv (deriv z) y₀ := by linarith only [hδ''_eq, hδ''_ode]
      rw [← hid]
      exact mul_pos (hφ_pos y₀) hrem
    have hdz_pos : 0 < deriv (deriv z) y₀ :=
      (mul_pos_iff.mp hmul_pos).resolve_right (fun h ↦ (hφ_pos y₀).not_gt h.1) |>.2
    linarith only [hz''_nonpos, hdz_pos]

/-- **Figure 1 concrete porous contraction and self-mapping**: for the Figure 1 parameters
(`Q = 1, M = 1, f = 1, β = 1 / 2, K = 1, φ = 0, λ = 1 / 2, F = 10, Da = 1 / 100, U = 1`, giving
`a = 1, b = 1, ε = 10`), the porous iteration map `Φ(u)(y) = iterPorousMap ... y u` maps
`[0, 1]` into `[0, 1]` for every `y ∈ [0, λ]` and satisfies the strict contraction derivative bound
`|∂_u Φ(u)(y)| ≤ 1 / 2 < 1` uniformly on `[0, λ] × [0, 1]`. -/
theorem fig1_iterPorousMap_contraction :
    ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u ∈ Set.Icc (0 : ℝ) 1 ∧
      |deriv (fun v ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y v) u| ≤ 1 / 2 := by
  intro y hy u hu
  refine ⟨⟨(fig1_porous_bounds hy hu).1, (fig1_porous_bounds hy hu).2.le.trans (by norm_num)⟩, ?_⟩
  have hA_pos : (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u := by linarith [hu.1]
  obtain ⟨_, _, ⟨hdet_pos, _⟩, _, _, _⟩ := fig1_coeff_bounds hu
  have hdet_ne : iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u) ≠ 0 := by
    rw [show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
    exact hdet_pos.ne'
  have hcd := contDiffAt_iterPorousMap (Q := 1) (f := 1) (lam := 1 / 2) (M := 1) (a := 1)
    (ε := 10) (β := 1 / 2) (b := 1) (F := 10) (U := 1) (y := y) (u := u)
    one_pos hA_pos hdet_ne
  have hdiff := (hcd.differentiableAt (by simp)).hasDerivAt
  rw [abs_le]
  let g : ℝ → ℝ := fun v ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y v
  have hbound : ∀ v ∈ Set.Icc (0 : ℝ) 1, |g v - g u| ≤ (1 / 2) * |v - u| := fun v hv ↦
    abs_sub_le_iff.mpr ⟨fig1_porous_lipschitz_le hy hv hu,
      by rw [abs_sub_comm v u]; exact fig1_porous_lipschitz_le hy hu hv⟩
  have htend_abs : Filter.Tendsto (fun v : ℝ ↦ |(g v - g u) / (v - u)|)
      (nhdsWithin u {u}ᶜ) (nhds |deriv g u|) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hdiff).abs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v _
    simp only [slope_def_field]
    rfl
  have hnorm : |deriv g u| ≤ 1 / 2 := by
    rcases lt_or_eq_of_le hu.2 with hu_lt | rfl
    · have hne : Filter.NeBot (nhdsWithin u (Set.Ioo u 1)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hu_lt.ne]; exact ⟨le_rfl, hu_lt.le⟩)
      refine le_of_tendsto
        (htend_abs.mono_left (nhdsWithin_mono u (s := Set.Ioo u 1) (t := {u}ᶜ) fun _ h ↦ h.1.ne'))
        ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hv.1.ne'))]
      exact hbound v ⟨le_trans hu.1 hv.1.le, hv.2.le⟩
    · have hne : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
      refine le_of_tendsto
        (htend_abs.mono_left
          (nhdsWithin_mono 1 (s := Set.Ioo 0 1) (t := {1}ᶜ) fun _ h ↦ h.2.ne))
        ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hv.2.ne))]
      exact hbound v ⟨hv.1.le, hv.2.le⟩
  exact abs_le.mp hnorm

/-- **Figure 1 concrete fluid contraction and self-mapping**: for the Figure 1 parameters, the
fluid iteration map `Ω(u)(y) = iterFluidMap ... y u` maps `[0, 1]` into `[0, 1]` for every
`y ∈ [λ, 1]` and satisfies the strict contraction derivative bound `|∂_u Ω(u)(y)| ≤ 1 / 2 < 1`
uniformly on `[λ, 1] × [0, 1]`. -/
theorem fig1_iterFluidMap_contraction :
    ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y u ∈ Set.Icc (0 : ℝ) 1 ∧
      |deriv (fun v ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y v) u| ≤ 1 / 2 := by
  intro y hy u hu
  refine ⟨fig1_fluid_bounds hy hu, ?_⟩
  let α : ℝ := Real.log (y + 1 / 2) / Real.log (3 / 2)
  have hL_pos : 0 < Real.log (3 / 2) := by linarith [fig1_log_three_div_two_bounds.1]
  have hα_nonneg : 0 ≤ α :=
    div_nonneg (Real.log_nonneg (by linarith [hy.1])) hL_pos.le
  have hα_le_one : α ≤ 1 := by
    rw [div_le_one hL_pos]
    exact Real.log_le_log (by linarith [hy.1]) (by linarith [hy.2])
  let g_p : ℝ → ℝ := fun v ↦ iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 (1 / 2) v
  let g_f : ℝ → ℝ := fun v ↦ iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1 y v
  have hgf_eq : ∀ v : ℝ,
      g_f v = (1 - α) * g_p v + α * (3 / 2) + 1 / 2 - y := by
    intro v
    dsimp only [g_f, g_p, α]
    simp only [iterFluidMap_def, iterFluidProfile_apply, iterE₁_def, iterE₂_def,
      iterPorousMap_def]
    rw [show (1 : ℝ) * (y - 1 / 2) + 1 = y + 1 / 2 by ring,
      show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by ring]
    field_simp [hL_pos.ne']
    ring
  have hgf_fn : g_f = fun v ↦ (1 - α) * g_p v + (α * (3 / 2) + 1 / 2 - y) := by
    ext v; linarith [hgf_eq v]
  have hA_pos : (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u := by linarith [hu.1]
  obtain ⟨_, _, ⟨hdet_pos, _⟩, _, _, _⟩ := fig1_coeff_bounds hu
  have hdet_ne : iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u) ≠ 0 := by
    rw [show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
    exact hdet_pos.ne'
  have hgp_diff : DifferentiableAt ℝ g_p u :=
    (contDiffAt_iterPorousMap (Q := 1) (f := 1) (lam := 1 / 2) (M := 1) (a := 1)
      (ε := 10) (β := 1 / 2) (b := 1) (F := 10) (U := 1) (y := 1 / 2) (u := u)
      one_pos hA_pos hdet_ne).differentiableAt (by simp)
  have hderiv_eq : deriv g_f u = (1 - α) * deriv g_p u := by
    rw [hgf_fn]
    exact (((hgp_diff.hasDerivAt.const_mul (1 - α)).add_const (α * (3 / 2) + 1 / 2 - y)).deriv)
  have hgp_bound : |deriv g_p u| ≤ 1 / 2 :=
    (fig1_iterPorousMap_contraction (1 / 2) ⟨by norm_num, le_rfl⟩ u hu).2
  rw [hderiv_eq, abs_mul, abs_of_nonneg (by linarith)]
  calc (1 - α) * |deriv g_p u| ≤ 1 * (1 / 2) :=
        mul_le_mul (by linarith) hgp_bound (abs_nonneg _) (by norm_num)
    _ = 1 / 2 := one_mul _

/-- **Figure 1 concrete Banach contraction convergence**: instantiates
`iter_contraction_convergence` on the concrete Figure 1 porous map `iterPorousMap` (for
`y ∈ [0, λ]`) and fluid map `iterFluidMap` (for `y ∈ [λ, 1]`) with contraction factor
`q = 1 / 2 < 1` starting from the `P = 0` initial guesses (`u_{p_0}`, `u_{f_0}`), proving
existence and uniqueness of fixed points in `[0, 1]`, geometric convergence `(1 / 2) ^ n`, and the
`< 10 ^ (-5)` stopping criterion. -/
theorem fig1_contraction_convergence :
    let Φ : ℝ → ℝ → ℝ := iterPorousMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1
    let Ω : ℝ → ℝ → ℝ := iterFluidMap 1 1 (1 / 2) 1 1 10 (1 / 2) 1 10 1
    let up₀ : ℝ → ℝ := fun y ↦ Φ y 0
    let uf₀ : ℝ → ℝ := fun y ↦ Ω y 0
    (∃ uStarP : ℝ → ℝ,
      (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), uStarP y ∈ Set.Icc (0 : ℝ) 1 ∧ Φ y (uStarP y) = uStarP y ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, Φ y v = v → v = uStarP y) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ n : ℕ,
        |iterIterate Φ up₀ n y - uStarP y| ≤ (1 / 2 : ℝ) ^ n * |up₀ y - uStarP y| ∧
        |iterIterate Φ up₀ n y - uStarP y| ≤ (1 / 2 : ℝ) ^ n ∧
        (|iterIterate Φ up₀ (n + 1) y - iterIterate Φ up₀ n y| < (10 : ℝ) ^ (-5 : ℤ) →
          |iterIterate Φ up₀ (n + 1) y - uStarP y| < (10 : ℝ) ^ (-5 : ℤ)))) ∧
    (∃ uStarF : ℝ → ℝ,
      (∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, uStarF y ∈ Set.Icc (0 : ℝ) 1 ∧ Ω y (uStarF y) = uStarF y ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, Ω y v = v → v = uStarF y) ∧
      (∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ n : ℕ,
        |iterIterate Ω uf₀ n y - uStarF y| ≤ (1 / 2 : ℝ) ^ n * |uf₀ y - uStarF y| ∧
        |iterIterate Ω uf₀ n y - uStarF y| ≤ (1 / 2 : ℝ) ^ n ∧
        (|iterIterate Ω uf₀ (n + 1) y - iterIterate Ω uf₀ n y| < (10 : ℝ) ^ (-5 : ℤ) →
          |iterIterate Ω uf₀ (n + 1) y - uStarF y| < (10 : ℝ) ^ (-5 : ℤ)))) := by
  intro Φ Ω up₀ uf₀
  have hΦ_diff : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), DifferentiableOn ℝ (Φ y) (Set.Icc (0 : ℝ) 1) := by
    intro y _ u hu
    have hA : (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u := by linarith [hu.1]
    obtain ⟨_, _, ⟨hdet_pos, _⟩, _, _, _⟩ := fig1_coeff_bounds hu
    have hdet_ne : iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u) ≠ 0 := by
      rw [show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
      exact hdet_pos.ne'
    exact (contDiffAt_iterPorousMap one_pos hA hdet_ne).differentiableAt
      (by simp) |>.differentiableWithinAt
  have hΩ_diff : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, DifferentiableOn ℝ (Ω y) (Set.Icc (0 : ℝ) 1) := by
    intro y _ u hu
    have hA : (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u := by linarith [hu.1]
    obtain ⟨_, _, ⟨hdet_pos, _⟩, _, _, _⟩ := fig1_coeff_bounds hu
    have hdet_ne : iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u) ≠ 0 := by
      rw [show (10 : ℝ) * 1 * 10 * u = 100 * u by ring]
      exact hdet_pos.ne'
    exact (contDiffAt_iterFluidMap one_pos hA hdet_ne).differentiableAt
      (by simp) |>.differentiableWithinAt
  obtain ⟨uStarP, hP_fix, hP_conv⟩ := iter_contraction_convergence (I := Set.Icc 0 (1 / 2))
    (T := Φ) (u₀ := up₀) (q := 1 / 2) (by norm_num) (by norm_num)
    (fun y hy u hu ↦ (fig1_iterPorousMap_contraction y hy u hu).1)
    hΦ_diff
    (fun y hy u hu ↦ (fig1_iterPorousMap_contraction y hy u hu).2)
    (fun y hy ↦ (fig1_iterPorousMap_contraction y hy 0 ⟨le_rfl, zero_le_one⟩).1)
  obtain ⟨uStarF, hF_fix, hF_conv⟩ := iter_contraction_convergence (I := Set.Icc (1 / 2) 1)
    (T := Ω) (u₀ := uf₀) (q := 1 / 2) (by norm_num) (by norm_num)
    (fun y hy u hu ↦ (fig1_iterFluidMap_contraction y hy u hu).1)
    hΩ_diff
    (fun y hy u hu ↦ (fig1_iterFluidMap_contraction y hy u hu).2)
    (fun y hy ↦ (fig1_iterFluidMap_contraction y hy 0 ⟨le_rfl, zero_le_one⟩).1)
  refine ⟨⟨uStarP, hP_fix, fun y hy n ↦ ?_⟩, ⟨uStarF, hF_fix, fun y hy n ↦ ?_⟩⟩
  · obtain ⟨h1, h2, _, h4⟩ := hP_conv y hy n
    exact ⟨h1, h2, h4 le_rfl⟩
  · obtain ⟨h1, h2, _, h4⟩ := hF_conv y hy n
    exact ⟨h1, h2, h4 le_rfl⟩

/-! ### Figure 1 Benchmark Non-Vacuity Witness -/

/-- Non-vacuity witness on the Figure 1 benchmark parameter set
(`Q = 1, M = 1, f = 1, β = 1 / 2, K = 1, φ = 0, λ = 1 / 2, F = 10, Da = 1 / 100, U = 1`,
giving `a = 1, b = 1, ε = 10`): verifies strict positivity of `iterDet` for all `u ∈ [0, 1]`,
`C ^ ∞` smoothness in `u` of `iterPorousMap` and `iterFluidMap` on `[0, 1]`, coupled wall and
Ochoa-Tapia interface conditions, linearized porous and fluid ODEs, `[0, 1]` self-mapping of `Φ`
and `Ω`, and the concrete derivative contraction bounds `|∂_u Φ| ≤ 1 / 2 < 1` and
`|∂_u Ω| ≤ 1 / 2 < 1`. -/
theorem fig1_iterative_nonvacuity_witness :
    let Q : ℝ := 1
    let M : ℝ := 1
    let f : ℝ := 1
    let β : ℝ := 1 / 2
    let K : ℝ := 1
    let φ : ℝ := 0
    let lam : ℝ := 1 / 2
    let F : ℝ := 10
    let Da : ℝ := 1 / 100
    let U : ℝ := 1
    let a : ℝ := Real.sin φ ^ 2 + K * Real.cos φ ^ 2
    let b : ℝ := Real.sin φ ^ 2 + Real.sqrt K * Real.cos φ ^ 2
    let ε : ℝ := 1 / Real.sqrt Da
    (a = 1 ∧ b = 1 ∧ ε = 10) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < iterDet M a ε β b f lam (F * b * ε * u)) ∧
    (∀ y : ℝ, ContDiffOn ℝ ⊤
      (fun u ↦ iterPorousMap Q f lam M a ε β b F U y u) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ y : ℝ, ContDiffOn ℝ ⊤
      (fun u ↦ iterFluidMap Q f lam M a ε β b F U y u) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      let u_p := fun t ↦ iterPorousMap Q f lam M a ε β b F U t u
      let u_f := fun t ↦ iterFluidMap Q f lam M a ε β b F U t u
      u_p 0 = 0 ∧
      u_f lam = u_p lam ∧
      M * deriv u_p lam - deriv u_f lam = ε * β * b * u_p lam ∧
      u_f 1 = U ∧
      (∀ y : ℝ, iterLinearPorousOp M a ε (F * b * ε * u) u_p y = 0) ∧
      (∀ y ∈ Set.Icc lam 1,
        deriv (fun t ↦ (1 + f * (t - lam)) * deriv u_f t) y + Q = 0)) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) lam, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iterPorousMap Q f lam M a ε β b F U y u ∈ Set.Icc (0 : ℝ) 1 ∧
      |deriv (fun v ↦ iterPorousMap Q f lam M a ε β b F U y v) u| ≤ 1 / 2) ∧
    (∀ y ∈ Set.Icc lam 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iterFluidMap Q f lam M a ε β b F U y u ∈ Set.Icc (0 : ℝ) 1 ∧
      |deriv (fun v ↦ iterFluidMap Q f lam M a ε β b F U y v) u| ≤ 1 / 2) := by
  dsimp only
  have ha : Real.sin 0 ^ 2 + (1 : ℝ) * Real.cos 0 ^ 2 = 1 := by
    rw [Real.sin_zero, Real.cos_zero]; norm_num
  have hb : Real.sin 0 ^ 2 + Real.sqrt 1 * Real.cos 0 ^ 2 = 1 := by
    rw [Real.sin_zero, Real.cos_zero, Real.sqrt_one]; norm_num
  have hε : (1 : ℝ) / Real.sqrt (1 / 100) = 10 := by
    have hsq : Real.sqrt ((1 : ℝ) / 100) = 1 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num
    rw [hsq]; norm_num
  rw [ha, hb, hε]
  have hA_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) < 1 * 10 ^ 2 + 10 * 1 * 10 * u := fun u hu ↦ by
    linarith [hu.1]
  have hL_pos : (0 : ℝ) < Real.log ((1 : ℝ) * (1 - 1 / 2) + 1) := by
    rw [show (1 : ℝ) * (1 - 1 / 2) + 1 = 3 / 2 by norm_num]
    exact Real.log_pos (by norm_num)
  have hdet_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < iterDet 1 1 10 (1 / 2) 1 1 (1 / 2) (10 * 1 * 10 * u) := by
    intro u hu
    refine iterDet_pos one_pos (hA_pos u hu) (by norm_num) (by norm_num) one_pos ?_
    have h100 : (10 : ℝ) ≤ Real.sqrt ((1 * 10 ^ 2 + 10 * 1 * 10 * u) / 1) := by
      have hge : (10 : ℝ) ^ 2 ≤ (1 * 10 ^ 2 + 10 * 1 * 10 * u) / 1 := by linarith [hu.1]
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)).symm.trans_le (Real.sqrt_le_sqrt hge)
    have hdiv_pos : 0 < (1 : ℝ) / Real.log ((1 : ℝ) * (1 - 1 / 2) + 1) :=
      div_pos one_pos hL_pos
    linarith
  refine ⟨⟨rfl, rfl, rfl⟩, hdet_pos, ?_, ?_, ?_, fig1_iterPorousMap_contraction,
    fig1_iterFluidMap_contraction⟩
  · intro y u hu
    exact (contDiffAt_iterPorousMap one_pos (hA_pos u hu)
      (hdet_pos u hu).ne').contDiffWithinAt
  · intro y u hu
    exact (contDiffAt_iterFluidMap one_pos (hA_pos u hu)
      (hdet_pos u hu).ne').contDiffWithinAt
  · intro u hu
    obtain ⟨h0, hlam, hjump, h1⟩ := iterMap_boundaryConds (Q := 1) (U := 1)
      (hA_pos u hu).ne' one_ne_zero hL_pos.ne' (hdet_pos u hu).ne'
    refine ⟨h0, hlam, hjump, h1, fun y ↦ iterPorousMap_ode one_pos (hA_pos u hu) y,
      fun y hy ↦ iterFluidMap_ode one_ne_zero (by linarith [hy.1] : 0 < (1 : ℝ) * (y - 1 / 2) + 1)⟩

attribute [nolint defsWithUnderscore] iterIterate

end Papers.arxiv_2510_08745
