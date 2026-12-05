module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bart Rosenzweig and Jonathan Stanfill,
"An elementary approach to integral inequalities involving higher order derivatives",
arXiv:2509.14513 (v1), https://arxiv.org/abs/2509.14513. Original paper copyright (c) 2025
Bart Rosenzweig, Jonathan Stanfill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import Papers.arxiv_2509_14513.MainInequality

/-!
# First-Order Power-Weighted and Logarithmic Hardy Refinements

This file formalizes first-order (`n = 1`) power-weighted and logarithmic integral inequalities on
`(0, ∞)`, `(a, b)`, and `(0, R)` via differential operator factorizations and the Cole–Hopf
Sturm–Liouville reduction:
1. The parameterized power-weight family on `(0, ∞)`, its quadratic maximization at
   `α = (γ - 1) / 2`, the optimal power-weighted Hardy inequality, and the classical `γ = 0` Hardy
   inequality.
2. The finite-interval Sturm–Liouville equation and sharp `π² / (log(b / a))²` refinement of the
   power-weighted Hardy inequality on `(a, b) ⊆ (0, ∞)`.
3. The iterated exponential tower `iteratedExpTower`, the iterated-logarithm Sturm–Liouville
   solution `logRefinementSol`, and the multi-term iterated-logarithm Hardy
   refinement on `(0, R)` for `η ≥ e_N R`.
4. Positivity of `Real.besselJ 0` up to its first positive zero `j_{0, 1}`, the log-Bessel
   Sturm–Liouville solution `logBesselSol`, positivity of the logarithmic weight
   kernels, and the log-weighted Bessel-zero Hardy-type inequality on `(0, R)` for `η ≥ R`.

## Main declarations

* `iteratedExpTower`, `iteratedExpTower_def`, `iteratedExpTower_zero`,
  `iteratedExpTower_one`, `iteratedExpTower_succ`,
  `iteratedExpTower_eq_iteratedExp_zero`, `iteratedExpTower_pos`,
  `iteratedExpTower_lt_div_of_mem_Ioo`, `iteratedLog_div_pos_of_mem_Ioo`: the exponential
  tower `e_1 = 1`, `e_{k + 1} = \exp(e_k)` and positivity of `Real.iteratedLog p (η / x)` on
  `(0, R)` when `e_N R ≤ η`.
* `besselJ_zero_pos_of_mem_Ico`, `besselJ_zero_pos_of_mem_Ioo`: strict positivity of
  `Real.besselJ 0` before its first positive zero `Real.besselJOrderZero 0 1`.
* `mul_sub_one_sub_sq_le`, `mul_sub_one_sub_sq_eq_iff`,
  `integral_rpow_hardy_param_le`,
  `integral_rpow_hardy_param_le_testFunction`,
  `integral_rpow_hardy_le`, `integral_rpow_hardy_le_testFunction`,
  `integral_hardy_le`, `integral_hardy_le_testFunction`: parameterized,
  power-weighted, and classical Hardy inequalities on `(0, ∞)`.
* `rpow_mul_sin_log_sturmLiouville_ode`,
  `rpow_mul_sin_log_pos_of_mem_Ioo`, `integral_rpow_hardy_Ioo_le`,
  `integral_rpow_hardy_Ioo_le_testFunction`: finite-interval logarithmic-sine
  Sturm–Liouville solution and refined power-weighted Hardy inequality on `(a, b)`.
* `logRefinementSol`, `logRefinementSol_def`,
  `logRefinementSol_zero`, `logRefinementSol_succ`,
  `logRefinementSol_pos`, `logRefinementSol_sturmLiouville_ode`,
  `integral_iteratedLog_hardy_le`,
  `integral_iteratedLog_hardy_le_testFunction`: iterated-logarithm Sturm–Liouville
  solution and refined power-weighted Hardy inequality on `(0, R)`.
* `logBesselSol`, `logBesselSol_def`,
  `logBesselSol_zero_right`, `logBesselSol_sturmLiouville_ode`,
  `logBesselSol_pos`, `inv_log_div_pos_of_mem_Ioo`,
  `log_bessel_weight_pos_of_mem_Ioo`,
  `integral_log_bessel_hardy_le`,
  `integral_log_bessel_hardy_le_testFunction`: log-weighted Bessel Sturm–Liouville
  solution, positive weights, and Bessel-zero integral inequality on `(0, R)`.

## Source correspondence

* `RS-Factorizations1D.tex` (`arXiv:2509.14513v1`):
  * Eq. `\label{eq:hardy}` (`integral_hardy_le`,
    `integral_hardy_le_testFunction`)
  * Eq. `\label{eq:weighthardy}`, lines 702–708 (`mul_sub_one_sub_sq_le`,
    `mul_sub_one_sub_sq_eq_iff`, `integral_rpow_hardy_param_le`,
    `integral_rpow_hardy_param_le_testFunction`,
    `integral_rpow_hardy_le`, `integral_rpow_hardy_le_testFunction`)
  * Lines 714–725 (`rpow_mul_sin_log_sturmLiouville_ode`,
    `rpow_mul_sin_log_pos_of_mem_Ioo`, `integral_rpow_hardy_Ioo_le`,
    `integral_rpow_hardy_Ioo_le_testFunction`)
  * Example `\label{ex4.2}`, Eqs. `\label{4.17a}` and `\label{4.18a}`, lines 727–745
    (`iteratedExpTower`, `iteratedExpTower_lt_div_of_mem_Ioo`,
    `iteratedLog_div_pos_of_mem_Ioo`, `logRefinementSol`,
    `logRefinementSol_pos`, `logRefinementSol_sturmLiouville_ode`,
    `integral_iteratedLog_hardy_le`,
    `integral_iteratedLog_hardy_le_testFunction`)
  * Lines 842–859 (`besselJ_zero_pos_of_mem_Ico`, `besselJ_zero_pos_of_mem_Ioo`,
    `logBesselSol`, `logBesselSol_sturmLiouville_ode`,
    `logBesselSol_pos`, `inv_log_div_pos_of_mem_Ioo`,
    `log_bessel_weight_pos_of_mem_Ioo`,
    `integral_log_bessel_hardy_le`,
    `integral_log_bessel_hardy_le_testFunction`)
-/

@[expose] public section

open scoped ContDiff Distributions Topology

/-! ### Iterated exponential tower and positivity of `J_0` before its first positive zero -/

namespace Papers.arxiv_2509_14513

open MeasureTheory Polynomial Real

/-- Tower of iterated natural exponentials anchored at `e_0 = 0`, `e_1 = 1`, and
`e_{k + 1} = \exp(e_k)`. -/
noncomputable def iteratedExpTower : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => exp (iteratedExpTower (k + 1))

/-- Explicit pattern-matching characterization of `iteratedExpTower`. -/
theorem iteratedExpTower_def (k : ℕ) :
    iteratedExpTower k = match k with
      | 0 => 0
      | 1 => 1
      | m + 2 => exp (iteratedExpTower (m + 1)) := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Anchor value `iteratedExpTower 0 = 0`. -/
@[simp, grind =]
theorem iteratedExpTower_zero : iteratedExpTower 0 = 0 :=
  rfl

/-- Unit value `iteratedExpTower 1 = 1`. -/
@[simp, grind =]
theorem iteratedExpTower_one : iteratedExpTower 1 = 1 :=
  rfl

/-- Exponential recurrence `iteratedExpTower (k + 1) = Real.exp (iteratedExpTower k)`. -/
@[simp, grind =]
theorem iteratedExpTower_succ (k : ℕ) :
    iteratedExpTower (k + 1) = exp (iteratedExpTower k) := by
  cases k with
  | zero => simp [iteratedExpTower]
  | succ m => rfl

/-- Agreement with `Real.iteratedExp k 0` for every `k : ℕ`. -/
theorem iteratedExpTower_eq_iteratedExp_zero (k : ℕ) :
    iteratedExpTower k = iteratedExp k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedExpTower_succ, iteratedExp_succ, ih]

/-- Strict positivity `0 < iteratedExpTower N` for all `1 ≤ N`. -/
theorem iteratedExpTower_pos {N : ℕ} (hN : 1 ≤ N) : 0 < iteratedExpTower N := by
  rw [iteratedExpTower_eq_iteratedExp_zero]
  exact iteratedExp_pos hN 0

/-- For `1 ≤ N`, `iteratedExpTower N * R ≤ η`, and `x ∈ (0, R)`, the quotient `η / x`
strictly exceeds `iteratedExpTower N`. -/
theorem iteratedExpTower_lt_div_of_mem_Ioo {N : ℕ} (hN : 1 ≤ N) {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) {x : ℝ} (hx : x ∈ Set.Ioo 0 R) :
    iteratedExpTower N < η / x := by
  have he_pos : 0 < iteratedExpTower N := iteratedExpTower_pos hN
  refine (lt_div_iff₀ hx.1).mpr ?_
  calc
    iteratedExpTower N * x < iteratedExpTower N * R :=
      mul_lt_mul_of_pos_left hx.2 he_pos
    _ ≤ η := hη

/-- For `iteratedExpTower N * R ≤ η`, `x ∈ (0, R)`, and `p ∈ {1, …, N}`, the `p`-fold
iterated logarithm `Real.iteratedLog p (η / x)` is strictly positive. -/
theorem iteratedLog_div_pos_of_mem_Ioo {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) {x : ℝ} (hx : x ∈ Set.Ioo 0 R)
    {p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    0 < iteratedLog p (η / x) := by
  obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hp
  have hlt : iteratedExp N 0 < η / x := by
    rw [← iteratedExpTower_eq_iteratedExp_zero]
    exact iteratedExpTower_lt_div_of_mem_Ioo (hp1.trans hpN) hη hx
  exact iteratedLog_pos_of_iteratedExp_lt hpN hlt

/-- Strict positivity of `Real.besselJ 0` on `[0, j_{0, 1})`, where `j_{0, 1}` is the first
positive zero `Real.besselJOrderZero 0 1`. -/
theorem besselJ_zero_pos_of_mem_Ico {z : ℝ} (hz : z ∈ Set.Ico 0 (besselJOrderZero 0 1)) :
    0 < besselJ 0 z := by
  rcases hz.1.eq_or_lt with rfl | hz_pos
  · simp
  · by_contra! hle
    have hcont : ContinuousOn (besselJ 0) (Set.Icc 0 z) := by
      simpa using (continuous_besselJ_natCast 0).continuousOn
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hz_pos.le hcont ⟨hle, by simp⟩
    have hr_ne : r ≠ 0 := fun h ↦ by simp [h] at hr0
    have hr_pos : 0 < r := lt_of_le_of_ne hr.1 hr_ne.symm
    obtain ⟨m, hm1, rfl⟩ :=
      (besselJ_eq_zero_iff_exists_besselJOrderZero (by norm_num : (-1 : ℝ) < 0) hr_pos).mp hr0
    have hmono := (strictMono_besselJOrderZero (by norm_num : (-1 : ℝ) < 0)).monotone hm1
    linarith [hr.2, hz.2]

/-- Strict positivity of `Real.besselJ 0` on `(0, j_{0, 1})`. -/
theorem besselJ_zero_pos_of_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo 0 (besselJOrderZero 0 1)) :
    0 < besselJ 0 z :=
  besselJ_zero_pos_of_mem_Ico ⟨hz.1.le, hz.2⟩





/-! ### Private analytic and algebraic helpers -/

private lemma integrableOn_mul_norm_sq_of_continuousOn {U : Set ℝ} (hU : IsOpen U)
    {g : ℝ → ℝ} (hg : ContinuousOn g U) {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {f : ℝ → 𝕜}
    (hf : Continuous f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ U) :
    IntegrableOn (fun x ↦ g x * ‖f x‖ ^ 2) U := by
  have hcont : Continuous (fun x ↦ g x * ‖f x‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact (hg.continuousAt (hU.mem_nhds hx)).mul ((hf.norm.pow 2).continuousAt)
    · have hx_not : x ∉ tsupport f := fun hxt ↦ hx (ht hxt)
      have hev : (fun y ↦ g y * ‖f y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_not] with y hy
        simp [hy]
      exact continuousAt_const.congr hev.symm
  have hcs : HasCompactSupport (fun x ↦ g x * ‖f x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦
      subset_tsupport f fun hfx ↦ hx (by simp [hfx])
  exact hcont.integrable_of_hasCompactSupport hcs |>.integrableOn

private lemma contDiffOn_one_of_hasDerivAt {U : Set ℝ} (hU : IsOpen U) {u u' : ℝ → ℝ}
    (hd : ∀ x ∈ U, HasDerivAt u (u' x) x) (hc : ContinuousOn u' U) :
    ContDiffOn ℝ 1 u U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr (hc.congr fun x hx ↦ (hd x hx).deriv)

private lemma integral_first_order_of_sturmLiouville_Ioo {a b : ℝ} (hab : a < b)
    {a₁ g u : ℝ → ℝ} (ha₁ : ContinuousOn a₁ (Set.Ioo a b))
    (hg : ContinuousOn g (Set.Ioo a b)) (hu : ContDiffOn ℝ 1 u (Set.Ioo a b))
    (hu_ne : ∀ x ∈ Set.Ioo a b, u x ≠ 0)
    (hdiff : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x) (Set.Ioo a b))
    (hode : ∀ x ∈ Set.Ioo a b, -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioo a b) :
    IntegrableOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2) (Set.Ioo a b) ∧
      ∫ x in Set.Ioo a b, g x * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioo a b, a₁ x ^ 2 * ‖deriv f x‖ ^ 2 := by
  have hab_er : (a : EReal) < (b : EReal) := EReal.coe_lt_coe_iff.mpr hab
  have ha₁' : ContinuousOn a₁ (erealOpenInterval (a : EReal) (b : EReal)) := by
    rwa [erealOpenInterval_coe_coe]
  have hg' : ContinuousOn g (erealOpenInterval (a : EReal) (b : EReal)) := by
    rwa [erealOpenInterval_coe_coe]
  have hu' : ContDiffOn ℝ 1 u (erealOpenInterval (a : EReal) (b : EReal)) := by
    rwa [erealOpenInterval_coe_coe]
  have hu_ne' : ∀ x ∈ erealOpenInterval (a : EReal) (b : EReal), u x ≠ 0 := by
    rwa [erealOpenInterval_coe_coe]
  have hdiff' : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x)
      (erealOpenInterval (a : EReal) (b : EReal)) := by
    rwa [erealOpenInterval_coe_coe]
  have hode' : ∀ x ∈ erealOpenInterval (a : EReal) (b : EReal),
      -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
    rwa [erealOpenInterval_coe_coe]
  have ht' : tsupport f ⊆ erealOpenInterval (a : EReal) (b : EReal) := by
    rwa [erealOpenInterval_coe_coe]
  obtain ⟨_, hint_rhs, hineq⟩ :=
    integral_first_order_of_sturmLiouville hab_er ha₁' hg' hu' hu_ne' hdiff' hode' hf hsupp ht'
  rw [erealOpenInterval_coe_coe] at hint_rhs hineq
  exact ⟨hint_rhs, hineq⟩

private lemma contDiffOn_rpow_const_of_subset_Ioi {U : Set ℝ} (hU : U ⊆ Set.Ioi 0) (p : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ p) U :=
  fun _ hx ↦ (contDiffAt_id.rpow_const_of_ne (Set.mem_Ioi.mp (hU hx)).ne').contDiffWithinAt

private lemma continuousOn_rpow_const_of_subset_Ioi {U : Set ℝ} (hU : U ⊆ Set.Ioi 0) (p : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) U :=
  (contDiffOn_rpow_const_of_subset_Ioi hU p).continuousOn

private lemma rpow_half_sq {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    (x ^ (γ / 2)) ^ 2 = x ^ γ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1; ring

/-! ### Parameterized, power-weighted, and classical Hardy inequalities on `(0, ∞)` -/

/-- Quadratic upper bound `α * (γ - 1) - α ^ 2 ≤ (1 - γ) ^ 2 / 4` for all `α, γ : ℝ`. -/
theorem mul_sub_one_sub_sq_le (α γ : ℝ) :
    α * (γ - 1) - α ^ 2 ≤ (1 - γ) ^ 2 / 4 := by
  nlinarith [sq_nonneg (α - (γ - 1) / 2)]

/-- Equality `α * (γ - 1) - α ^ 2 = (1 - γ) ^ 2 / 4` holds if and only if `α = (γ - 1) / 2`. -/
@[grind =]
theorem mul_sub_one_sub_sq_eq_iff (α γ : ℝ) :
    α * (γ - 1) - α ^ 2 = (1 - γ) ^ 2 / 4 ↔ α = (γ - 1) / 2 := by
  constructor
  · intro h
    have hsq : (α - (γ - 1) / 2) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl; ring

/-- Parameterized power-weighted Hardy family on `(0, ∞)`: for all `α, γ : ℝ` and every smooth
compactly supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, ∞)`, both weighted `L²` integrals are
finite and
`(α * (γ - 1) - α ^ 2) * ∫_{(0, ∞)} x ^ (γ - 2) ‖f x‖ ^ 2 dx ≤ ∫_{(0, ∞)} x ^ γ ‖f' x‖ ^ 2 dx`. -/
theorem integral_rpow_hardy_param_le (α γ : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioi (0 : ℝ)) :
    IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      (α * (γ - 1) - α ^ 2) * ∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 2) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioi (0 : ℝ), x ^ γ * ‖deriv f x‖ ^ 2 := by
  let a₀ : ℝ → ℝ := fun x ↦ α * x ^ (γ / 2 - 1)
  let a₁ : ℝ → ℝ := fun x ↦ x ^ (γ / 2)
  have ha₁ : ContinuousOn a₁ (Set.Ioi (0 : ℝ)) :=
    continuousOn_rpow_const_of_subset_Ioi Set.Subset.rfl (γ / 2)
  have ha₀ : ContinuousOn a₀ (Set.Ioi (0 : ℝ)) :=
    (continuousOn_rpow_const_of_subset_Ioi Set.Subset.rfl (γ / 2 - 1)).const_mul α
  have hprod_eq : Set.EqOn (fun x ↦ a₀ x * a₁ x) (fun x ↦ α * x ^ (γ - 1)) (Set.Ioi (0 : ℝ)) := by
    intro x (hx : 0 < x)
    dsimp only [a₀, a₁]
    rw [mul_assoc, ← Real.rpow_add hx, show γ / 2 - 1 + γ / 2 = γ - 1 by ring]
  have hprod : ContDiffOn ℝ 1 (fun x ↦ a₀ x * a₁ x) (Set.Ioi (0 : ℝ)) :=
    ((contDiffOn_const.mul
      (contDiffOn_rpow_const_of_subset_Ioi Set.Subset.rfl (γ - 1))).of_le (by simp)).congr
      hprod_eq
  have hab : ((0 : ℝ) : EReal) < ⊤ := EReal.coe_lt_top 0
  have ha₀' : ContinuousOn a₀ (erealOpenInterval ((0 : ℝ) : EReal) ⊤) := by
    rwa [erealOpenInterval_coe_top]
  have ha₁' : ContinuousOn a₁ (erealOpenInterval ((0 : ℝ) : EReal) ⊤) := by
    rwa [erealOpenInterval_coe_top]
  have hprod' : ContDiffOn ℝ 1 (fun x ↦ a₀ x * a₁ x) (erealOpenInterval ((0 : ℝ) : EReal) ⊤) := by
    rwa [erealOpenInterval_coe_top]
  have ht' : tsupport f ⊆ erealOpenInterval ((0 : ℝ) : EReal) ⊤ := by
    rwa [erealOpenInterval_coe_top]
  obtain ⟨_, hint_rhs, hineq⟩ :=
    integral_first_order_factorization_le hab ha₀' ha₁' hprod' hf hsupp ht'
  rw [erealOpenInterval_coe_top] at hint_rhs hineq
  have hrhs_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
    dsimp only [a₁]; rw [rpow_half_sq hx γ]
  have hlhs_eq : Set.EqOn
      (fun x ↦ (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x) * ‖f x‖ ^ 2)
      (fun x ↦ (α * (γ - 1) - α ^ 2) * (x ^ (γ - 2) * ‖f x‖ ^ 2)) (Set.Ioi (0 : ℝ)) := by
    intro x (hx : 0 < x)
    dsimp only
    have hev : (fun y ↦ a₀ y * a₁ y) =ᶠ[𝓝 x] fun y ↦ α * y ^ (γ - 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hprod_eq
    have hder : deriv (fun y ↦ a₀ y * a₁ y) x = α * ((γ - 1) * x ^ (γ - 2)) := by
      rw [hev.deriv_eq]
      have hd := (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hx.ne')).const_mul α
      rw [show γ - 1 - 1 = γ - 2 by ring] at hd
      exact hd.deriv
    have ha₀_sq : a₀ x ^ 2 = α ^ 2 * x ^ (γ - 2) := by
      dsimp only [a₀]
      rw [mul_pow, ← Real.rpow_natCast (x ^ (γ / 2 - 1)) 2, ← Real.rpow_mul hx.le]
      congr 2; ring
    rw [hder, ha₀_sq]; ring
  have hint_f : IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioi
      (continuousOn_rpow_const_of_subset_Ioi Set.Subset.rfl (γ - 2)) hf.continuous hsupp ht
  refine ⟨hint_f, hint_rhs.congr_fun hrhs_eq measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hlhs_eq,
    setIntegral_congr_fun measurableSet_Ioi hrhs_eq, integral_const_mul] at hineq
  exact hineq

/-- Parameterized power-weighted Hardy family on `(0, ∞)` for complex test functions
`f ∈ 𝓓(⟨Set.Ioi 0, isOpen_Ioi⟩, ℂ)`. -/
theorem integral_rpow_hardy_param_le_testFunction (α γ : ℝ)
    (f : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    (α * (γ - 1) - α ^ 2) * ∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 2) * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in Set.Ioi (0 : ℝ), x ^ γ * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_rpow_hardy_param_le α γ f.contDiff f.hasCompactSupport f.tsupport_subset).2.2

/-- Power-weighted Hardy inequality on `(0, ∞)`: for every `γ : ℝ` and every smooth compactly
supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, ∞)`, both weighted `L²` integrals are finite and
`((1 - γ) ^ 2 / 4) * ∫_{(0, ∞)} x ^ (γ - 2) ‖f x‖ ^ 2 dx ≤ ∫_{(0, ∞)} x ^ γ ‖f' x‖ ^ 2 dx`. -/
theorem integral_rpow_hardy_le (γ : ℝ) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioi (0 : ℝ)) :
    IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      ((1 - γ) ^ 2 / 4) * ∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 2) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioi (0 : ℝ), x ^ γ * ‖deriv f x‖ ^ 2 := by
  obtain ⟨hint_lhs, hint_rhs, hineq⟩ :=
    integral_rpow_hardy_param_le ((γ - 1) / 2) γ hf hsupp ht
  rw [(mul_sub_one_sub_sq_eq_iff ((γ - 1) / 2) γ).mpr rfl] at hineq
  exact ⟨hint_lhs, hint_rhs, hineq⟩

/-- Power-weighted Hardy inequality on `(0, ∞)` for complex test functions
`f ∈ 𝓓(⟨Set.Ioi 0, isOpen_Ioi⟩, ℂ)`. -/
theorem integral_rpow_hardy_le_testFunction (γ : ℝ)
    (f : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ((1 - γ) ^ 2 / 4) * ∫ x in Set.Ioi (0 : ℝ), x ^ (γ - 2) * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in Set.Ioi (0 : ℝ), x ^ γ * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_rpow_hardy_le γ f.contDiff f.hasCompactSupport f.tsupport_subset).2.2

/-- Classical Hardy inequality on `(0, ∞)`: for every smooth compactly supported `f : ℝ → 𝕜` with
`tsupport f ⊆ (0, ∞)`, both `|x| ^ (-2) ‖f x‖ ^ 2` and `‖f' x‖ ^ 2` are integrable on `(0, ∞)` and
`(1 / 4) * ∫_{(0, ∞)} |x| ^ (-2 : ℝ) ‖f x‖ ^ 2 dx ≤ ∫_{(0, ∞)} ‖f' x‖ ^ 2 dx`. -/
theorem integral_hardy_le {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioi (0 : ℝ)) :
    IntegrableOn (fun x ↦ |x| ^ (-2 : ℝ) * ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      (1 / 4 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), |x| ^ (-2 : ℝ) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioi (0 : ℝ), ‖deriv f x‖ ^ 2 := by
  obtain ⟨hint_lhs, hint_rhs, hineq⟩ := integral_rpow_hardy_le 0 hf hsupp ht
  have hlhs : Set.EqOn (fun x ↦ x ^ ((0 : ℝ) - 2) * ‖f x‖ ^ 2)
      (fun x ↦ |x| ^ (-2 : ℝ) * ‖f x‖ ^ 2) (Set.Ioi (0 : ℝ)) := fun x (hx : 0 < x) ↦ by
    dsimp only; rw [abs_of_pos hx, zero_sub]
  have hrhs : Set.EqOn (fun x ↦ x ^ (0 : ℝ) * ‖deriv f x‖ ^ 2)
      (fun x ↦ ‖deriv f x‖ ^ 2) (Set.Ioi (0 : ℝ)) := fun x _ ↦ by
    dsimp only; rw [Real.rpow_zero, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hlhs,
    setIntegral_congr_fun measurableSet_Ioi hrhs,
    show ((1 - (0 : ℝ)) ^ 2 / 4) = (1 / 4 : ℝ) by ring] at hineq
  exact ⟨hint_lhs.congr_fun hlhs measurableSet_Ioi,
    hint_rhs.congr_fun hrhs measurableSet_Ioi, hineq⟩

/-- Classical Hardy inequality on `(0, ∞)` for complex test functions
`f ∈ 𝓓(⟨Set.Ioi 0, isOpen_Ioi⟩, ℂ)`. -/
theorem integral_hardy_le_testFunction (f : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    (1 / 4 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), |x| ^ (-2 : ℝ) * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in Set.Ioi (0 : ℝ), ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_hardy_le f.contDiff f.hasCompactSupport f.tsupport_subset).2.2

/-! ### Finite-interval refinement of the power-weighted Hardy inequality -/

private lemma hasDerivAt_rpow_mul_sin_log (γ : ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z ↦ z ^ ((1 - γ) / 2) * Real.sin (√c * Real.log (z / a)))
      (y ^ (-(1 + γ) / 2) *
        (((1 - γ) / 2) * Real.sin (√c * Real.log (y / a)) +
          √c * Real.cos (√c * Real.log (y / a)))) y := by
  have hd_div : HasDerivAt (fun z ↦ z / a) (1 / a) y := by
    simpa [one_div] using (hasDerivAt_id y).div_const a
  have hd_log : HasDerivAt (fun z ↦ Real.log (z / a)) (1 / y) y := by
    refine (hd_div.log (div_ne_zero hy.ne' ha.ne')).congr_deriv ?_
    field_simp [ha.ne', hy.ne']
  have hd_sin : HasDerivAt (fun z ↦ Real.sin (√c * Real.log (z / a)))
      (Real.cos (√c * Real.log (y / a)) * (√c / y)) y := by
    refine ((hd_log.const_mul √c).sin).congr_deriv ?_
    ring
  have hd_pow : HasDerivAt (fun z ↦ z ^ ((1 - γ) / 2))
      (((1 - γ) / 2) * y ^ (-(1 + γ) / 2)) y := by
    refine (Real.hasDerivAt_rpow_const (x := y) (p := (1 - γ) / 2) (Or.inl hy.ne')).congr_deriv ?_
    rw [show (1 - γ) / 2 - 1 = -(1 + γ) / 2 by ring]
  refine (hd_pow.mul hd_sin).congr_deriv ?_
  have hdiv : y ^ ((1 - γ) / 2) / y = y ^ (-(1 + γ) / 2) := by
    rw [← Real.rpow_sub_one hy.ne']
    congr 1; ring
  calc
    (1 - γ) / 2 * y ^ (-(1 + γ) / 2) * Real.sin (√c * Real.log (y / a)) +
        y ^ ((1 - γ) / 2) * (Real.cos (√c * Real.log (y / a)) * (√c / y))
      = (1 - γ) / 2 * y ^ (-(1 + γ) / 2) * Real.sin (√c * Real.log (y / a)) +
          (y ^ ((1 - γ) / 2) / y) * √c * Real.cos (√c * Real.log (y / a)) := by ring
    _ = y ^ (-(1 + γ) / 2) *
          (((1 - γ) / 2) * Real.sin (√c * Real.log (y / a)) +
            √c * Real.cos (√c * Real.log (y / a))) := by
        rw [hdiv]; ring

private lemma eqOn_rpow_mul_deriv_sin_log (γ : ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Set.EqOn
      (fun y ↦ y ^ γ * deriv (fun z ↦ z ^ ((1 - γ) / 2) * Real.sin (√c * Real.log (z / a))) y)
      (fun y ↦ y ^ ((γ - 1) / 2) *
        (((1 - γ) / 2) * Real.sin (√c * Real.log (y / a)) +
          √c * Real.cos (√c * Real.log (y / a))))
      (Set.Ioi (0 : ℝ)) := by
  intro y (hy : 0 < y)
  dsimp only
  rw [(hasDerivAt_rpow_mul_sin_log γ ha c hy).deriv, ← mul_assoc, ← Real.rpow_add hy]
  congr 2; ring

/-- Sturm–Liouville differential equation on `(0, ∞)` for
`u(z) = z ^ ((1 - γ) / 2) * Real.sin (√c * Real.log (z / a))` when `0 < a` and `0 < c`:
`-(y ^ γ u'(y))'(x) - ((1 - γ) ^ 2 / 4 + c) * x ^ (γ - 2) * u(x) = 0`. -/
theorem rpow_mul_sin_log_sturmLiouville_ode (γ : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    -deriv (fun y ↦ y ^ γ *
        deriv (fun z ↦ z ^ ((1 - γ) / 2) * Real.sin (√c * Real.log (z / a))) y) x -
      ((1 - γ) ^ 2 / 4 + c) * x ^ (γ - 2) *
        (x ^ ((1 - γ) / 2) * Real.sin (√c * Real.log (x / a))) = 0 := by
  have hx0 : 0 < x := hx
  have hev : (fun y ↦ y ^ γ *
      deriv (fun z ↦ z ^ ((1 - γ) / 2) * Real.sin (√c * Real.log (z / a))) y) =ᶠ[𝓝 x]
      fun y ↦ y ^ ((γ - 1) / 2) *
        (((1 - γ) / 2) * Real.sin (√c * Real.log (y / a)) +
          √c * Real.cos (√c * Real.log (y / a))) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx0) (eqOn_rpow_mul_deriv_sin_log γ ha c)
  rw [hev.deriv_eq]
  have hd_arg : HasDerivAt (fun z ↦ √c * Real.log (z / a)) (√c / x) x := by
    have hd_div : HasDerivAt (fun z ↦ z / a) (1 / a) x := by
      simpa [one_div] using (hasDerivAt_id x).div_const a
    refine (((hd_div.log (div_ne_zero hx0.ne' ha.ne')).const_mul √c)).congr_deriv ?_
    field_simp [ha.ne', hx0.ne']
  have hd_trig : HasDerivAt
      (fun y ↦ ((1 - γ) / 2) * Real.sin (√c * Real.log (y / a)) +
        √c * Real.cos (√c * Real.log (y / a)))
      ((((1 - γ) / 2) * Real.cos (√c * Real.log (x / a)) -
        √c * Real.sin (√c * Real.log (x / a))) * (√c / x)) x := by
    refine (((hd_arg.sin).const_mul ((1 - γ) / 2)).add
      ((hd_arg.cos).const_mul √c)).congr_deriv ?_
    ring
  have hd_pow : HasDerivAt (fun y ↦ y ^ ((γ - 1) / 2))
      (((γ - 1) / 2) * x ^ ((γ - 3) / 2)) x := by
    refine (Real.hasDerivAt_rpow_const (x := x) (p := (γ - 1) / 2) (Or.inl hx0.ne')).congr_deriv ?_
    rw [show (γ - 1) / 2 - 1 = (γ - 3) / 2 by ring]
  rw [(hd_pow.fun_mul hd_trig).deriv]
  have hdiv : x ^ ((γ - 1) / 2) / x = x ^ ((γ - 3) / 2) := by
    rw [← Real.rpow_sub_one hx0.ne']
    congr 1; ring
  have hmul : x ^ (γ - 2) * x ^ ((1 - γ) / 2) = x ^ ((γ - 3) / 2) := by
    rw [← Real.rpow_add hx0]
    congr 1; ring
  have hsq : √c * √c = c := Real.mul_self_sqrt hc.le
  calc
    -(((γ - 1) / 2 * x ^ ((γ - 3) / 2)) *
          ((1 - γ) / 2 * Real.sin (√c * Real.log (x / a)) +
            √c * Real.cos (√c * Real.log (x / a))) +
        x ^ ((γ - 1) / 2) *
          ((((1 - γ) / 2) * Real.cos (√c * Real.log (x / a)) -
            √c * Real.sin (√c * Real.log (x / a))) * (√c / x))) -
        ((1 - γ) ^ 2 / 4 + c) * x ^ (γ - 2) *
          (x ^ ((1 - γ) / 2) * Real.sin (√c * Real.log (x / a)))
      = -(((γ - 1) / 2 * x ^ ((γ - 3) / 2)) *
            ((1 - γ) / 2 * Real.sin (√c * Real.log (x / a)) +
              √c * Real.cos (√c * Real.log (x / a))) +
          (x ^ ((γ - 1) / 2) / x) *
            ((((1 - γ) / 2) * Real.cos (√c * Real.log (x / a)) -
              √c * Real.sin (√c * Real.log (x / a))) * √c)) -
          ((1 - γ) ^ 2 / 4 + √c * √c) * (x ^ (γ - 2) * x ^ ((1 - γ) / 2)) *
            Real.sin (√c * Real.log (x / a)) := by
        rw [hsq]; ring
    _ = 0 := by
        rw [hdiv, hmul]; ring

/-- For `0 < a` and `x ∈ (a, b)`, the Sturm–Liouville mode
`x ^ ((1 - γ) / 2) * Real.sin (√((π / log (b / a)) ^ 2) * Real.log (x / a))` is strictly
positive. -/
theorem rpow_mul_sin_log_pos_of_mem_Ioo (γ : ℝ) {a b : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    0 < x ^ ((1 - γ) / 2) *
      Real.sin (√((Real.pi / Real.log (b / a)) ^ 2) * Real.log (x / a)) := by
  have hx0 : 0 < x := ha.trans hx.1
  have hab : a < b := hx.1.trans hx.2
  have hba_gt : 1 < b / a := (one_lt_div ha).mpr hab
  have hxa_gt : 1 < x / a := (one_lt_div ha).mpr hx.1
  have hlog_ba : 0 < Real.log (b / a) := Real.log_pos hba_gt
  have hlog_xa : 0 < Real.log (x / a) := Real.log_pos hxa_gt
  have hlog_lt : Real.log (x / a) < Real.log (b / a) :=
    Real.log_lt_log (div_pos hx0 ha) (div_lt_div_of_pos_right hx.2 ha)
  have hk_pos : 0 < Real.pi / Real.log (b / a) := div_pos Real.pi_pos hlog_ba
  rw [Real.sqrt_sq hk_pos.le]
  have harg_pos : 0 < Real.pi / Real.log (b / a) * Real.log (x / a) :=
    mul_pos hk_pos hlog_xa
  have harg_lt : Real.pi / Real.log (b / a) * Real.log (x / a) < Real.pi := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog_ba]
    exact mul_lt_mul_of_pos_left hlog_lt Real.pi_pos
  exact mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- Finite-interval refinement of the power-weighted Hardy inequality on `(a, b)` (`0 < a < b`):
for every `γ : ℝ` and every smooth compactly supported `f : ℝ → 𝕜` with `tsupport f ⊆ (a, b)`,
both weighted `L²` integrals are finite and
`((1 - γ) ^ 2 / 4 + π ^ 2 / (log (b / a)) ^ 2) * ∫_{(a, b)} x ^ (γ - 2) ‖f x‖ ^ 2 dx ≤
∫_{(a, b)} x ^ γ ‖f' x‖ ^ 2 dx`. -/
theorem integral_rpow_hardy_Ioo_le (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioo a b) :
    IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioo a b) ∧
      IntegrableOn (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo a b) ∧
      ((1 - γ) ^ 2 / 4 + Real.pi ^ 2 / (Real.log (b / a)) ^ 2) *
          ∫ x in Set.Ioo a b, x ^ (γ - 2) * ‖f x‖ ^ 2 ≤
        ∫ x in Set.Ioo a b, x ^ γ * ‖deriv f x‖ ^ 2 := by
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ ha.trans hx.1
  let c : ℝ := (Real.pi / Real.log (b / a)) ^ 2
  have hlog_ba : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hc_pos : 0 < c := sq_pos_of_pos (div_pos Real.pi_pos hlog_ba)
  let a₁ : ℝ → ℝ := fun x ↦ x ^ (γ / 2)
  let g : ℝ → ℝ := fun x ↦ ((1 - γ) ^ 2 / 4 + c) * x ^ (γ - 2)
  let u : ℝ → ℝ := fun x ↦ x ^ ((1 - γ) / 2) * Real.sin (√c * Real.log (x / a))
  have ha₁ : ContinuousOn a₁ (Set.Ioo a b) :=
    continuousOn_rpow_const_of_subset_Ioi hsub (γ / 2)
  have hg : ContinuousOn g (Set.Ioo a b) :=
    (continuousOn_rpow_const_of_subset_Ioi hsub (γ - 2)).const_mul _
  have hlog_cont : ContinuousOn (fun y ↦ √c * Real.log (y / a)) (Set.Ioo a b) :=
    continuousOn_const.mul ((continuousOn_id.div_const a).log fun y hy ↦
      div_ne_zero (hsub hy).ne' ha.ne')
  have hu : ContDiffOn ℝ 1 u (Set.Ioo a b) :=
    contDiffOn_one_of_hasDerivAt isOpen_Ioo
      (fun x hx ↦ hasDerivAt_rpow_mul_sin_log γ ha c (hsub hx))
      ((continuousOn_rpow_const_of_subset_Ioi hsub _).mul
        ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hlog_cont)).add
          (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hlog_cont))))
  have hu_ne : ∀ x ∈ Set.Ioo a b, u x ≠ 0 :=
    fun x hx ↦ (rpow_mul_sin_log_pos_of_mem_Ioo γ ha hx).ne'
  have hw_eq : Set.EqOn (fun y ↦ a₁ y ^ 2 * deriv u y)
      (fun y ↦ y ^ ((γ - 1) / 2) *
        (((1 - γ) / 2) * Real.sin (√c * Real.log (y / a)) +
          √c * Real.cos (√c * Real.log (y / a)))) (Set.Ioi (0 : ℝ)) := by
    intro y (hy : 0 < y)
    dsimp only [a₁, u]
    rw [rpow_half_sq hy γ]
    exact eqOn_rpow_mul_deriv_sin_log γ ha c hy
  have hdiff : DifferentiableOn ℝ (fun y ↦ a₁ y ^ 2 * deriv u y) (Set.Ioo a b) := by
    refine DifferentiableOn.congr (f := fun y ↦ y ^ ((γ - 1) / 2) *
        (((1 - γ) / 2) * Real.sin (√c * Real.log (y / a)) +
          √c * Real.cos (√c * Real.log (y / a)))) ?_ (hw_eq.mono hsub)
    have hlog : DifferentiableOn ℝ (fun y ↦ √c * Real.log (y / a)) (Set.Ioo a b) :=
      ((differentiableOn_id.div_const a).log fun y hy ↦
        div_ne_zero (hsub hy).ne' ha.ne').const_mul √c
    exact ((contDiffOn_rpow_const_of_subset_Ioi hsub _).differentiableOn (by simp)).mul
      (((hlog.sin).const_mul _).add ((hlog.cos).const_mul _))
  have hode : ∀ x ∈ Set.Ioo a b, -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
    intro x hx
    have hx0 : x ∈ Set.Ioi (0 : ℝ) := hsub hx
    have hev : (fun y ↦ a₁ y ^ 2 * deriv u y) =ᶠ[𝓝 x]
        fun y ↦ y ^ γ * deriv u y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx0] with y (hy : 0 < y)
      dsimp only [a₁]; rw [rpow_half_sq hy γ]
    rw [hev.deriv_eq]
    exact rpow_mul_sin_log_sturmLiouville_ode γ ha hc_pos hx0
  obtain ⟨hint_rhs, hineq⟩ :=
    integral_first_order_of_sturmLiouville_Ioo hab ha₁ hg hu hu_ne hdiff hode hf hsupp ht
  have hrhs_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo a b) := fun x hx ↦ by
    dsimp only [a₁]; rw [rpow_half_sq (hsub hx) γ]
  have hlhs_eq : Set.EqOn (fun x ↦ g x * ‖f x‖ ^ 2)
      (fun x ↦ ((1 - γ) ^ 2 / 4 + Real.pi ^ 2 / (Real.log (b / a)) ^ 2) *
        (x ^ (γ - 2) * ‖f x‖ ^ 2)) (Set.Ioo a b) := fun x _ ↦ by
    dsimp only [g, c]; rw [div_pow]; ring
  have hint_f : IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioo a b) :=
    integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo
      (continuousOn_rpow_const_of_subset_Ioi hsub (γ - 2)) hf.continuous hsupp ht
  refine ⟨hint_f, hint_rhs.congr_fun hrhs_eq measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hlhs_eq,
    setIntegral_congr_fun measurableSet_Ioo hrhs_eq, integral_const_mul] at hineq
  exact hineq

/-- Finite-interval refinement of the power-weighted Hardy inequality on `(a, b)` (`0 < a < b`) for
complex test functions `f ∈ 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℂ)`. -/
theorem integral_rpow_hardy_Ioo_le_testFunction (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℂ)) :
    ((1 - γ) ^ 2 / 4 + Real.pi ^ 2 / (Real.log (b / a)) ^ 2) *
        ∫ x in Set.Ioo a b, x ^ (γ - 2) * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
      ∫ x in Set.Ioo a b, x ^ γ * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_rpow_hardy_Ioo_le γ ha hab f.contDiff f.hasCompactSupport f.tsupport_subset).2.2

/-! ### Power-weighted Hardy inequality with iterated-logarithm refinement -/

/-- Sturm–Liouville mode for the `N`-fold iterated-logarithm Hardy refinement:
`logRefinementSol γ η N x = x ^ ((1 - γ) / 2)` times
`∏ p ∈ Finset.Icc 1 N, (iteratedLog p (η / x)) ^ (1 / 2)`. -/
noncomputable def logRefinementSol (γ η : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  x ^ ((1 - γ) / 2) * ∏ p ∈ Finset.Icc 1 N, (Real.iteratedLog p (η / x)) ^ (1 / 2 : ℝ)

/-- Explicit unfolding of `logRefinementSol`. -/
theorem logRefinementSol_def (γ η : ℝ) (N : ℕ) (x : ℝ) :
    logRefinementSol γ η N x =
      x ^ ((1 - γ) / 2) * ∏ p ∈ Finset.Icc 1 N, (Real.iteratedLog p (η / x)) ^ (1 / 2 : ℝ) :=
  rfl

/-- At order `N = 0`, `logRefinementSol γ η 0 x = x ^ ((1 - γ) / 2)`. -/
@[simp, grind =]
theorem logRefinementSol_zero (γ η x : ℝ) :
    logRefinementSol γ η 0 x = x ^ ((1 - γ) / 2) := by
  simp [logRefinementSol_def]

/-- Stepwise product recurrence for `logRefinementSol`. -/
@[grind =]
theorem logRefinementSol_succ (γ η : ℝ) (N : ℕ) (x : ℝ) :
    logRefinementSol γ η (N + 1) x =
      logRefinementSol γ η N x * (Real.iteratedLog (N + 1) (η / x)) ^ (1 / 2 : ℝ) := by
  rw [logRefinementSol_def, logRefinementSol_def, Finset.prod_Icc_succ_top (by omega), ← mul_assoc]

/-- Strict positivity `0 < logRefinementSol γ η N x` on `(0, R)` when
`iteratedExpTower N * R ≤ η`. -/
theorem logRefinementSol_pos (γ : ℝ) {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) {x : ℝ} (hx : x ∈ Set.Ioo 0 R) :
    0 < logRefinementSol γ η N x := by
  rw [logRefinementSol_def]
  refine mul_pos (Real.rpow_pos_of_pos hx.1 _) (Finset.prod_pos fun p hp ↦ ?_)
  exact Real.rpow_pos_of_pos (iteratedLog_div_pos_of_mem_Ioo hη hx hp) _

private noncomputable def invIteratedLogProd (η : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x))⁻¹

private lemma two_mul_sum_mul_prefix_sub_sq (N : ℕ) (s : ℕ → ℝ) :
    2 * (∑ k ∈ Finset.Icc 1 N, s k * ∑ p ∈ Finset.Icc 1 k, s p) -
        (∑ k ∈ Finset.Icc 1 N, s k) ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, s k ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    linear_combination ih

private lemma hasDerivAt_iteratedLog_div {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) {y : ℝ} (hy : y ∈ Set.Ioo 0 R)
    {p : ℕ} (hp : p ∈ Finset.Icc 1 N) :
    HasDerivAt (fun z ↦ Real.iteratedLog p (η / z))
      (-y⁻¹ * invIteratedLogProd η p y * Real.iteratedLog p (η / y)) y := by
  obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp1
  have hN1 : 1 ≤ N := hp1.trans hpN
  have hdiv_gt : Real.iteratedExp N 0 < η / y := by
    rw [← iteratedExpTower_eq_iteratedExp_zero]
    exact iteratedExpTower_lt_div_of_mem_Ioo hN1 hη hy
  have hm_lt : Real.iteratedExp m 0 < η / y :=
    ((Real.iteratedExp_lt_iteratedExp_succ m 0).trans_le
      (Real.iteratedExp_le_of_le hpN 0)).trans hdiv_gt
  have hη_pos : 0 < η :=
    (mul_pos (iteratedExpTower_pos hN1) (hy.1.trans hy.2)).trans_le hη
  have hd_quot : HasDerivAt (fun z ↦ η / z) (-η / y ^ 2) y := by
    simpa [div_eq_mul_inv, pow_two, mul_assoc] using (hasDerivAt_inv hy.1.ne').const_mul η
  have hd_log := (Real.hasDerivAt_iteratedLog m hm_lt).comp y hd_quot
  have hLp_pos : 0 < Real.iteratedLog (m + 1) (η / y) :=
    iteratedLog_div_pos_of_mem_Ioo hη hy hp
  refine hd_log.congr_deriv ?_
  rw [Real.prod_range_inv_iteratedLog_eq, Real.iteratedLogProduct_def, invIteratedLogProd,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.prod_inv_distrib]
  have hy_ne : y ≠ 0 := hy.1.ne'
  have hη_ne : η ≠ 0 := hη_pos.ne'
  have hLp_ne : Real.iteratedLog (m + 1) (η / y) ≠ 0 := hLp_pos.ne'
  field_simp [hy_ne, hη_ne, hLp_ne]

private lemma hasDerivAt_invIteratedLogProd {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) {y : ℝ} (hy : y ∈ Set.Ioo 0 R)
    {k : ℕ} (hk : k ≤ N) :
    HasDerivAt (invIteratedLogProd η k)
      (y⁻¹ * invIteratedLogProd η k y * ∑ p ∈ Finset.Icc 1 k, invIteratedLogProd η p y) y := by
  have hfn : invIteratedLogProd η k =
      fun z ↦ ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / z))⁻¹ := rfl
  rw [hfn]
  refine (HasDerivAt.fun_finsetProd (u := Finset.Icc 1 k)
    (f := fun p z ↦ (Real.iteratedLog p (η / z))⁻¹)
    (f' := fun p ↦ y⁻¹ * invIteratedLogProd η p y * (Real.iteratedLog p (η / y))⁻¹)
    fun p hp ↦ ?_).congr_deriv ?_
  · have hpN : p ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2.trans hk⟩
    have hLp_pos := iteratedLog_div_pos_of_mem_Ioo hη hy hpN
    refine ((hasDerivAt_iteratedLog_div hη hy hpN).inv hLp_pos.ne').congr_deriv ?_
    have hLp_ne : Real.iteratedLog p (η / y) ≠ 0 := hLp_pos.ne'
    field_simp [hLp_ne]
  · simp only [smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have herase :
        (Real.iteratedLog p (η / y))⁻¹ *
          (∏ q ∈ (Finset.Icc 1 k).erase p, (Real.iteratedLog q (η / y))⁻¹) =
        ∏ q ∈ Finset.Icc 1 k, (Real.iteratedLog q (η / y))⁻¹ :=
      Finset.mul_prod_erase (Finset.Icc 1 k) (fun q ↦ (Real.iteratedLog q (η / y))⁻¹) hp
    linear_combination y⁻¹ * invIteratedLogProd η p y * herase

private lemma hasDerivAt_logRefinementSol (γ : ℝ) {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) {y : ℝ} (hy : y ∈ Set.Ioo 0 R) :
    HasDerivAt (logRefinementSol γ η N)
      (y⁻¹ * logRefinementSol γ η N y *
        ((1 - γ) / 2 - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y)) y := by
  have hd_prod : HasDerivAt
      (fun z ↦ ∏ p ∈ Finset.Icc 1 N, (Real.iteratedLog p (η / z)) ^ (1 / 2 : ℝ))
      (-(1 / 2 : ℝ) * y⁻¹ *
        (∏ p ∈ Finset.Icc 1 N, (Real.iteratedLog p (η / y)) ^ (1 / 2 : ℝ)) *
        ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y) y := by
    refine (HasDerivAt.fun_finsetProd (u := Finset.Icc 1 N)
      (f := fun p z ↦ (Real.iteratedLog p (η / z)) ^ (1 / 2 : ℝ))
      (f' := fun p ↦ -(1 / 2 : ℝ) * y⁻¹ * invIteratedLogProd η p y *
        (Real.iteratedLog p (η / y)) ^ (1 / 2 : ℝ))
      fun p hp ↦ ?_).congr_deriv ?_
    · have hLp_pos := iteratedLog_div_pos_of_mem_Ioo hη hy hp
      refine ((hasDerivAt_iteratedLog_div hη hy hp).rpow_const
        (Or.inl hLp_pos.ne')).congr_deriv ?_
      have hpow : (Real.iteratedLog p (η / y)) ^ ((1 / 2 : ℝ) - 1) *
          Real.iteratedLog p (η / y) = (Real.iteratedLog p (η / y)) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_sub_one hLp_pos.ne', div_mul_cancel₀ _ hLp_pos.ne']
      linear_combination -(1 / 2 : ℝ) * y⁻¹ * invIteratedLogProd η p y * hpow
    · simp only [smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have herase := Finset.mul_prod_erase (Finset.Icc 1 N)
        (fun p ↦ (Real.iteratedLog p (η / y)) ^ (1 / 2 : ℝ)) hk
      linear_combination -(1 / 2 : ℝ) * y⁻¹ * invIteratedLogProd η k y * herase
  have hd_pow : HasDerivAt (fun z ↦ z ^ ((1 - γ) / 2))
      (((1 - γ) / 2) * y⁻¹ * y ^ ((1 - γ) / 2)) y := by
    refine (Real.hasDerivAt_rpow_const (x := y) (p := (1 - γ) / 2)
      (Or.inl hy.1.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hy.1.ne']; ring
  have hfn : logRefinementSol γ η N = fun z ↦
      z ^ ((1 - γ) / 2) * ∏ p ∈ Finset.Icc 1 N, (Real.iteratedLog p (η / z)) ^ (1 / 2 : ℝ) :=
    funext (logRefinementSol_def γ η N)
  rw [hfn]
  refine (hd_pow.mul hd_prod).congr_deriv ?_
  dsimp only [logRefinementSol_def]; ring

private lemma eqOn_rpow_mul_deriv_logRefinementSol (γ : ℝ) {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) :
    Set.EqOn (fun y ↦ y ^ γ * deriv (logRefinementSol γ η N) y)
      (fun y ↦ logRefinementSol γ η N y * y ^ (γ - 1) *
        ((1 - γ) / 2 - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y))
      (Set.Ioo 0 R) := by
  intro y hy
  dsimp only
  rw [(hasDerivAt_logRefinementSol γ hη hy).deriv, Real.rpow_sub_one hy.1.ne']
  ring

private lemma eqOn_sum_invIteratedLogProd_sq {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) :
    Set.EqOn (fun x ↦ ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k x ^ 2)
      (fun x ↦ ∑ k ∈ Finset.Icc 1 N,
        ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x)) ^ (-2 : ℝ))
      (Set.Ioo 0 R) := by
  intro x hx
  dsimp only
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  unfold invIteratedLogProd
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpN : p ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1,
      (Finset.mem_Icc.mp hp).2.trans (Finset.mem_Icc.mp hk).2⟩
  have hLp_pos := iteratedLog_div_pos_of_mem_Ioo hη hx hpN
  rw [inv_pow, Real.rpow_neg hLp_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- Sturm–Liouville differential equation on `(0, R)` for `logRefinementSol` when
`iteratedExpTower N * R ≤ η`:
`-(y ^ γ u'(y))'(x) - (1 / 4) * x ^ (γ - 2) *
((1 - γ) ^ 2 + ∑_{k = 1}^N ∏_{p = 1}^k (iteratedLog p (η / x)) ^ (-2)) * u(x) = 0`. -/
theorem logRefinementSol_sturmLiouville_ode (γ : ℝ) {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) {x : ℝ} (hx : x ∈ Set.Ioo 0 R) :
    -deriv (fun y ↦ y ^ γ * deriv (logRefinementSol γ η N) y) x -
      (1 / 4 : ℝ) * x ^ (γ - 2) *
        ((1 - γ) ^ 2 +
          ∑ k ∈ Finset.Icc 1 N,
            ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x)) ^ (-2 : ℝ)) *
        logRefinementSol γ η N x = 0 := by
  have hev : (fun y ↦ y ^ γ * deriv (logRefinementSol γ η N) y) =ᶠ[𝓝 x]
      fun y ↦ logRefinementSol γ η N y * y ^ (γ - 1) *
        ((1 - γ) / 2 - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
      (eqOn_rpow_mul_deriv_logRefinementSol γ hη)
  rw [hev.deriv_eq]
  have hd_u := hasDerivAt_logRefinementSol γ hη hx
  have hd_pow : HasDerivAt (fun y ↦ y ^ (γ - 1)) ((γ - 1) * x⁻¹ * x ^ (γ - 1)) x := by
    refine (Real.hasDerivAt_rpow_const (x := x) (p := γ - 1) (Or.inl hx.1.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hx.1.ne']; ring
  have hd_sum : HasDerivAt
      (fun y ↦ (1 - γ) / 2 - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y)
      (-(1 / 2 : ℝ) * x⁻¹ *
        ∑ k ∈ Finset.Icc 1 N,
          invIteratedLogProd η k x * ∑ p ∈ Finset.Icc 1 k, invIteratedLogProd η p x) x := by
    have hd_s : HasDerivAt (fun y ↦ ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y)
        (∑ k ∈ Finset.Icc 1 N,
          x⁻¹ * invIteratedLogProd η k x * ∑ p ∈ Finset.Icc 1 k, invIteratedLogProd η p x) x :=
      HasDerivAt.fun_sum fun k hk ↦ hasDerivAt_invIteratedLogProd hη hx (Finset.mem_Icc.mp hk).2
    refine ((hasDerivAt_const x ((1 - γ) / 2)).sub (hd_s.const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [zero_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [((hd_u.fun_mul hd_pow).fun_mul hd_sum).deriv]
  have hx_pow : x ^ (γ - 1) = x * x ^ (γ - 2) := by
    rw [mul_comm, ← Real.rpow_add_one hx.1.ne']
    congr 1; ring
  have hsq_eq : (∑ k ∈ Finset.Icc 1 N,
        ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x)) ^ (-2 : ℝ)) =
      ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k x ^ 2 :=
    (eqOn_sum_invIteratedLogProd_sq hη hx).symm
  have halg := two_mul_sum_mul_prefix_sub_sq N (fun k ↦ invIteratedLogProd η k x)
  have hx_ne : x ≠ 0 := hx.1.ne'
  rw [hsq_eq, ← halg, hx_pow]
  field_simp [hx_ne]
  ring

private lemma continuousOn_invIteratedLog_rpow {N : ℕ} {R η : ℝ}
    (hη : iteratedExpTower N * R ≤ η) :
    ContinuousOn
      (fun x ↦ ∑ k ∈ Finset.Icc 1 N,
        ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x)) ^ (-2 : ℝ))
      (Set.Ioo 0 R) := by
  refine ContinuousOn.congr (f := fun x ↦ ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k x ^ 2)
    (fun x hx ↦ ?_) (eqOn_sum_invIteratedLogProd_sq hη).symm
  exact (HasDerivAt.fun_sum fun k hk ↦
    (hasDerivAt_invIteratedLogProd hη hx (Finset.mem_Icc.mp hk).2).pow 2
    ).continuousAt.continuousWithinAt

/-- Power-weighted Hardy inequality with `N`-fold iterated-logarithm refinement on `(0, R)`: for
`γ : ℝ`, `0 < R`, `iteratedExpTower N * R ≤ η`, and every smooth compactly supported
`f : ℝ → 𝕜` with `tsupport f ⊆ (0, R)`, all three weighted `L²` integrals are finite and
`((1 - γ) ^ 2 / 4) * ∫_{(0, R)} x ^ (γ - 2) ‖f x‖ ^ 2 dx +
4⁻¹ * ∫_{(0, R)} x ^ (γ - 2) (∑_{k = 1}^N ∏_{p = 1}^k (iteratedLog p (η / x)) ^ (-2)) ‖f x‖ ^ 2 dx
≤ ∫_{(0, R)} x ^ γ ‖f' x‖ ^ 2 dx`. -/
theorem integral_iteratedLog_hardy_le (γ : ℝ) {N : ℕ} {R η : ℝ} (hR : 0 < R)
    (hη : iteratedExpTower N * R ≤ η) {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioo 0 R) :
    IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioo 0 R) ∧
      IntegrableOn
        (fun x ↦ x ^ (γ - 2) *
          (∑ k ∈ Finset.Icc 1 N,
            ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x)) ^ (-2 : ℝ)) * ‖f x‖ ^ 2)
        (Set.Ioo 0 R) ∧
      IntegrableOn (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo 0 R) ∧
      ((1 - γ) ^ 2 / 4) * (∫ x in Set.Ioo 0 R, x ^ (γ - 2) * ‖f x‖ ^ 2) +
          4⁻¹ * (∫ x in Set.Ioo 0 R, x ^ (γ - 2) *
            (∑ k ∈ Finset.Icc 1 N,
              ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x)) ^ (-2 : ℝ)) * ‖f x‖ ^ 2) ≤
        ∫ x in Set.Ioo 0 R, x ^ γ * ‖deriv f x‖ ^ 2 := by
  have hsub : Set.Ioo 0 R ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  let a₁ : ℝ → ℝ := fun x ↦ x ^ (γ / 2)
  let Ssum : ℝ → ℝ := fun x ↦
    ∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x)) ^ (-2 : ℝ)
  let g : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x ^ (γ - 2) * ((1 - γ) ^ 2 + Ssum x)
  let u : ℝ → ℝ := logRefinementSol γ η N
  have ha₁ : ContinuousOn a₁ (Set.Ioo 0 R) :=
    continuousOn_rpow_const_of_subset_Ioi hsub (γ / 2)
  have hS_cont : ContinuousOn Ssum (Set.Ioo 0 R) := continuousOn_invIteratedLog_rpow hη
  have hg : ContinuousOn g (Set.Ioo 0 R) :=
    ((continuousOn_rpow_const_of_subset_Ioi hsub (γ - 2)).const_mul (1 / 4 : ℝ)).mul
      (continuousOn_const.add hS_cont)
  have hu_cont : ContinuousOn u (Set.Ioo 0 R) :=
    fun x hx ↦ (hasDerivAt_logRefinementSol γ hη hx).continuousAt.continuousWithinAt
  have hsum_inv_cont : ContinuousOn (fun y ↦ ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y)
      (Set.Ioo 0 R) := fun x hx ↦
    (HasDerivAt.fun_sum fun k hk ↦
      hasDerivAt_invIteratedLogProd hη hx (Finset.mem_Icc.mp hk).2).continuousAt.continuousWithinAt
  have hinv_id : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Set.Ioo 0 R) :=
    continuousOn_id.inv₀ fun _ hx ↦ hx.1.ne'
  have hu : ContDiffOn ℝ 1 u (Set.Ioo 0 R) :=
    contDiffOn_one_of_hasDerivAt isOpen_Ioo
      (fun x hx ↦ hasDerivAt_logRefinementSol γ hη hx)
      ((hinv_id.mul hu_cont).mul (continuousOn_const.sub (continuousOn_const.mul hsum_inv_cont)))
  have hu_ne : ∀ x ∈ Set.Ioo 0 R, u x ≠ 0 :=
    fun x hx ↦ (logRefinementSol_pos γ hη hx).ne'
  have hdiff : DifferentiableOn ℝ (fun y ↦ a₁ y ^ 2 * deriv u y) (Set.Ioo 0 R) := by
    refine DifferentiableOn.congr
      (f := fun y ↦ u y * y ^ (γ - 1) *
        ((1 - γ) / 2 - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y)) ?_ ?_
    · intro x hx
      have hd_sum : HasDerivAt
          (fun y ↦ (1 - γ) / 2 - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, invIteratedLogProd η k y)
          ((0 : ℝ) - (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
            x⁻¹ * invIteratedLogProd η k x * ∑ p ∈ Finset.Icc 1 k, invIteratedLogProd η p x) x :=
        (hasDerivAt_const x ((1 - γ) / 2)).sub
          ((HasDerivAt.fun_sum fun k hk ↦
            hasDerivAt_invIteratedLogProd hη hx (Finset.mem_Icc.mp hk).2).const_mul (1 / 2 : ℝ))
      exact (((hasDerivAt_logRefinementSol γ hη hx).fun_mul
        (Real.hasDerivAt_rpow_const (x := x) (p := γ - 1) (Or.inl hx.1.ne'))).fun_mul
        hd_sum).differentiableAt.differentiableWithinAt
    · intro y hy
      dsimp only [a₁, u]
      rw [rpow_half_sq hy.1 γ]
      exact eqOn_rpow_mul_deriv_logRefinementSol γ hη hy
  have hode : ∀ x ∈ Set.Ioo 0 R, -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
    intro x hx
    have hev : (fun y ↦ a₁ y ^ 2 * deriv u y) =ᶠ[𝓝 x] fun y ↦ y ^ γ * deriv u y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      dsimp only [a₁]; rw [rpow_half_sq hy.1 γ]
    rw [hev.deriv_eq]
    exact logRefinementSol_sturmLiouville_ode γ hη hx
  obtain ⟨hint_rhs, hineq⟩ :=
    integral_first_order_of_sturmLiouville_Ioo hR ha₁ hg hu hu_ne hdiff hode hf hsupp ht
  have hrhs_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ x ^ γ * ‖deriv f x‖ ^ 2) (Set.Ioo 0 R) := fun x hx ↦ by
    dsimp only [a₁]; rw [rpow_half_sq hx.1 γ]
  have hint_1 : IntegrableOn (fun x ↦ x ^ (γ - 2) * ‖f x‖ ^ 2) (Set.Ioo 0 R) :=
    integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo
      (continuousOn_rpow_const_of_subset_Ioi hsub (γ - 2)) hf.continuous hsupp ht
  have hint_2 : IntegrableOn (fun x ↦ x ^ (γ - 2) * Ssum x * ‖f x‖ ^ 2) (Set.Ioo 0 R) :=
    integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo
      ((continuousOn_rpow_const_of_subset_Ioi hsub (γ - 2)).mul hS_cont) hf.continuous hsupp ht
  have hlhs_eq : (fun x ↦ g x * ‖f x‖ ^ 2) =
      fun x ↦ ((1 - γ) ^ 2 / 4) * (x ^ (γ - 2) * ‖f x‖ ^ 2) +
        4⁻¹ * (x ^ (γ - 2) * Ssum x * ‖f x‖ ^ 2) := by
    ext x; dsimp only [g]; ring
  refine ⟨hint_1, hint_2, hint_rhs.congr_fun hrhs_eq measurableSet_Ioo, ?_⟩
  rw [hlhs_eq, integral_add (hint_1.const_mul _) (hint_2.const_mul _),
    integral_const_mul, integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioo hrhs_eq] at hineq
  exact hineq

/-- Power-weighted Hardy inequality with `N`-fold iterated-logarithm refinement on `(0, R)` for
complex test functions `f ∈ 𝓓(⟨Set.Ioo 0 R, isOpen_Ioo⟩, ℂ)`. -/
theorem integral_iteratedLog_hardy_le_testFunction (γ : ℝ) {N : ℕ} {R η : ℝ}
    (hR : 0 < R) (hη : iteratedExpTower N * R ≤ η)
    (f : 𝓓(⟨Set.Ioo 0 R, isOpen_Ioo⟩, ℂ)) :
    ((1 - γ) ^ 2 / 4) * (∫ x in Set.Ioo 0 R, x ^ (γ - 2) * ‖(f : ℝ → ℂ) x‖ ^ 2) +
        4⁻¹ * (∫ x in Set.Ioo 0 R, x ^ (γ - 2) *
          (∑ k ∈ Finset.Icc 1 N,
            ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / x)) ^ (-2 : ℝ)) *
          ‖(f : ℝ → ℂ) x‖ ^ 2) ≤
      ∫ x in Set.Ioo 0 R, x ^ γ * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  (integral_iteratedLog_hardy_le γ hR hη f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

/-! ### Log-weighted Bessel-zero Hardy refinement on `(0, R)` -/

/-- Sturm–Liouville mode for the log-weighted Bessel-zero Hardy refinement:
`logBesselSol η c x = x ^ (1 / 2) * (Real.log (η / x)) ^ (1 / 2) * Real.besselJ 0 (x * √c)`. -/
noncomputable def logBesselSol (η c x : ℝ) : ℝ :=
  x ^ (1 / 2 : ℝ) * (Real.log (η / x)) ^ (1 / 2 : ℝ) * Real.besselJ 0 (x * √c)

/-- Explicit unfolding of `logBesselSol`. -/
theorem logBesselSol_def (η c x : ℝ) :
    logBesselSol η c x =
      x ^ (1 / 2 : ℝ) * (Real.log (η / x)) ^ (1 / 2 : ℝ) * Real.besselJ 0 (x * √c) :=
  rfl

/-- Vanishing at the origin `logBesselSol η c 0 = 0`. -/
@[simp, grind =]
theorem logBesselSol_zero_right (η c : ℝ) : logBesselSol η c 0 = 0 := by
  simp [logBesselSol_def]

private lemma log_div_pos_of_mem_Ioo {R η : ℝ} (hη : R ≤ η) {x : ℝ} (hx : x ∈ Set.Ioo 0 R) :
    0 < Real.log (η / x) :=
  Real.log_pos ((one_lt_div hx.1).mpr (hx.2.trans_le hη))

/-- Positivity of the logarithmic derivative weight `1 / Real.log (η / x)` on `(0, R)` when
`R ≤ η`. -/
theorem inv_log_div_pos_of_mem_Ioo {R η : ℝ} (hη : R ≤ η) {x : ℝ} (hx : x ∈ Set.Ioo 0 R) :
    0 < 1 / Real.log (η / x) :=
  one_div_pos.mpr (log_div_pos_of_mem_Ioo hη hx)

/-- Positivity of the lower-order logarithmic kernel
`(log(η / x) ^ 2 - 2 log(η / x) + 3) / (4 x ^ 2 log(η / x) ^ 3)` on `(0, R)` when `R ≤ η`. -/
theorem log_bessel_weight_pos_of_mem_Ioo {R η : ℝ} (hη : R ≤ η) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 R) :
    0 < (Real.log (η / x) ^ 2 - 2 * Real.log (η / x) + 3) /
      (4 * x ^ 2 * Real.log (η / x) ^ 3) := by
  have hx0 : 0 < x := hx.1
  have hL : 0 < Real.log (η / x) := log_div_pos_of_mem_Ioo hη hx
  have hnum : 0 < Real.log (η / x) ^ 2 - 2 * Real.log (η / x) + 3 := by
    nlinarith [sq_nonneg (Real.log (η / x) - 1)]
  exact div_pos hnum (by positivity)

private lemma hasDerivAt_log_div {R η : ℝ} (hη : R ≤ η) {y : ℝ} (hy : y ∈ Set.Ioo 0 R) :
    HasDerivAt (fun z ↦ Real.log (η / z)) (-y⁻¹) y := by
  have hη_pos : 0 < η := (hy.1.trans hy.2).trans_le hη
  have hd_quot : HasDerivAt (fun z ↦ η / z) (-η / y ^ 2) y := by
    simpa [div_eq_mul_inv, pow_two, mul_assoc] using (hasDerivAt_inv hy.1.ne').const_mul η
  refine (hd_quot.log (div_ne_zero hη_pos.ne' hy.1.ne')).congr_deriv ?_
  have hy_ne : y ≠ 0 := hy.1.ne'
  have hη_ne : η ≠ 0 := hη_pos.ne'
  field_simp [hy_ne, hη_ne]

private lemma hasDerivAt_rpow_half_mul_besselJ_zero (c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z ↦ z ^ (1 / 2 : ℝ) * Real.besselJ 0 (z * √c))
      ((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * Real.besselJ 0 (y * √c) +
        y ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (y * √c))) y := by
  have hd_pow : HasDerivAt (fun z ↦ z ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ)) y := by
    refine (Real.hasDerivAt_rpow_const (x := y) (p := (1 / 2 : ℝ)) (Or.inl hy.ne')).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by ring]
  have hd_J0 : DifferentiableAt ℝ (Real.besselJ 0) (y * √c) := by
    simpa using (Real.analyticAt_besselJ_natCast 0 (y * √c)).differentiableAt
  have hd_lin : HasDerivAt (fun z ↦ z * √c) √c y := by
    simpa using (hasDerivAt_id y).mul_const √c
  have hd_comp : HasDerivAt (fun z ↦ Real.besselJ 0 (z * √c))
      (√c * deriv (Real.besselJ 0) (y * √c)) y := by
    simpa [Function.comp_def, mul_comm] using hd_J0.hasDerivAt.comp y hd_lin
  exact hd_pow.mul hd_comp

private lemma hasDerivAt_deriv_rpow_half_mul_besselJ_zero {c : ℝ} (hc : 0 < c)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt
      (fun z ↦ (1 / 2 : ℝ) * z ^ (-1 / 2 : ℝ) * Real.besselJ 0 (z * √c) +
        z ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (z * √c)))
      (-(1 / (4 * y ^ 2) + c) * (y ^ (1 / 2 : ℝ) * Real.besselJ 0 (y * √c))) y := by
  have hd_lin : HasDerivAt (fun z ↦ z * √c) √c y := by
    simpa using (hasDerivAt_id y).mul_const √c
  have hd_J0 : HasDerivAt (fun z ↦ Real.besselJ 0 (z * √c))
      (√c * deriv (Real.besselJ 0) (y * √c)) y := by
    have h0 : DifferentiableAt ℝ (Real.besselJ 0) (y * √c) := by
      simpa using (Real.analyticAt_besselJ_natCast 0 (y * √c)).differentiableAt
    simpa [Function.comp_def, mul_comm] using h0.hasDerivAt.comp y hd_lin
  have hd_dJ0 : HasDerivAt (fun z ↦ deriv (Real.besselJ 0) (z * √c))
      (√c * deriv (deriv (Real.besselJ 0)) (y * √c)) y := by
    have h1 : DifferentiableAt ℝ (Real.besselJ 1) (y * √c) := by
      simpa using (Real.analyticAt_besselJ_natCast 1 (y * √c)).differentiableAt
    have hd_d : DifferentiableAt ℝ (deriv (Real.besselJ 0)) (y * √c) := by
      rw [funext Real.deriv_besselJ_zero]
      exact h1.neg
    simpa [Function.comp_def, mul_comm] using hd_d.hasDerivAt.comp y hd_lin
  have hd_p1 : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * z ^ (-1 / 2 : ℝ))
      (-(1 / 4 : ℝ) * y ^ (-3 / 2 : ℝ)) y := by
    refine ((Real.hasDerivAt_rpow_const (x := y) (p := (-1 / 2 : ℝ))
      (Or.inl hy.ne')).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [show (-1 / 2 : ℝ) - 1 = (-3 / 2 : ℝ) by ring]; ring
  have hd_p2 : HasDerivAt (fun z ↦ z ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ)) y := by
    refine (Real.hasDerivAt_rpow_const (x := y) (p := (1 / 2 : ℝ)) (Or.inl hy.ne')).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by ring]
  refine ((hd_p1.fun_mul hd_J0).fun_add (hd_p2.fun_mul (hd_dJ0.const_mul √c))).congr_deriv ?_
  set k : ℝ := √c
  have ho := Real.besselJ_zero_ode (y * k)
  have hsq : k ^ 2 = c := Real.sq_sqrt hc.le
  have hp_neg1 : y ^ (-1 / 2 : ℝ) = y ^ (-3 / 2 : ℝ) * y := by
    rw [← Real.rpow_add_one hy.ne', show (-3 / 2 : ℝ) + 1 = (-1 / 2 : ℝ) by ring]
  have hp_pos1 : y ^ (1 / 2 : ℝ) = y ^ (-3 / 2 : ℝ) * y ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hy,
      show (-3 / 2 : ℝ) + ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num]
  have hy_ne : y ≠ 0 := hy.ne'
  have hy2 : 1 / (4 * y ^ 2) * (y ^ (-3 / 2 : ℝ) * y ^ 2) =
      (1 / 4 : ℝ) * y ^ (-3 / 2 : ℝ) := by
    field_simp [hy_ne]
  rw [hp_neg1, hp_pos1, ← hsq]
  linear_combination y * y ^ (-3 / 2 : ℝ) * k * ho +
    Real.besselJ 0 (y * k) * hy2

private lemma hasDerivAt_logBesselSol {R η : ℝ} (hη : R ≤ η) (c : ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 R) :
    HasDerivAt (logBesselSol η c)
      (-(1 / 2 : ℝ) * y⁻¹ * (Real.log (η / y)) ^ (-1 / 2 : ℝ) *
          (y ^ (1 / 2 : ℝ) * Real.besselJ 0 (y * √c)) +
        (Real.log (η / y)) ^ (1 / 2 : ℝ) *
          ((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * Real.besselJ 0 (y * √c) +
            y ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (y * √c)))) y := by
  have hL_pos := log_div_pos_of_mem_Ioo hη hy
  have hd_L : HasDerivAt (fun z ↦ (Real.log (η / z)) ^ (1 / 2 : ℝ))
      (-(1 / 2 : ℝ) * y⁻¹ * (Real.log (η / y)) ^ (-1 / 2 : ℝ)) y := by
    refine ((hasDerivAt_log_div hη hy).rpow_const (Or.inl hL_pos.ne')).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by ring]; ring
  have hfn : logBesselSol η c = fun z ↦
      (Real.log (η / z)) ^ (1 / 2 : ℝ) * (z ^ (1 / 2 : ℝ) * Real.besselJ 0 (z * √c)) := by
    ext z; rw [logBesselSol_def]; ring
  rw [hfn]
  exact hd_L.mul (hasDerivAt_rpow_half_mul_besselJ_zero c hy.1)

private lemma eqOn_inv_log_mul_deriv_logBesselSol {R η : ℝ} (hη : R ≤ η) (c : ℝ) :
    Set.EqOn (fun y ↦ (1 / Real.log (η / y)) * deriv (logBesselSol η c) y)
      (fun y ↦ -(1 / 2 : ℝ) * y⁻¹ * (Real.log (η / y)) ^ (-3 / 2 : ℝ) *
          (y ^ (1 / 2 : ℝ) * Real.besselJ 0 (y * √c)) +
        (Real.log (η / y)) ^ (-1 / 2 : ℝ) *
          ((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * Real.besselJ 0 (y * √c) +
            y ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (y * √c))))
      (Set.Ioo 0 R) := by
  intro y hy
  dsimp only
  have hL_pos := log_div_pos_of_mem_Ioo hη hy
  rw [(hasDerivAt_logBesselSol hη c hy).deriv]
  have hL1 : (1 / Real.log (η / y)) * (Real.log (η / y)) ^ (-1 / 2 : ℝ) =
      (Real.log (η / y)) ^ (-3 / 2 : ℝ) := by
    rw [one_div_mul_eq_div, ← Real.rpow_sub_one hL_pos.ne',
      show (-1 / 2 : ℝ) - 1 = (-3 / 2 : ℝ) by ring]
  have hL2 : (1 / Real.log (η / y)) * (Real.log (η / y)) ^ (1 / 2 : ℝ) =
      (Real.log (η / y)) ^ (-1 / 2 : ℝ) := by
    rw [one_div_mul_eq_div, ← Real.rpow_sub_one hL_pos.ne',
      show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by ring]
  linear_combination
    -(1 / 2 : ℝ) * y⁻¹ * (y ^ (1 / 2 : ℝ) * Real.besselJ 0 (y * √c)) * hL1 +
      ((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * Real.besselJ 0 (y * √c) +
        y ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (y * √c))) * hL2

/-- Sturm–Liouville differential equation on `(0, R)` for `logBesselSol` when
`R ≤ η` and `0 < c`:
`-((1 / log(η / y)) u'(y))'(x) - ((log(η / x)^2 - 2 log(η / x) + 3) / (4 x^2 log(η / x)^3)) u(x)
- c u(x) / log(η / x) = 0`. -/
theorem logBesselSol_sturmLiouville_ode {R η c : ℝ} (hη : R ≤ η) (hc : 0 < c)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 R) :
    -deriv (fun y ↦ (1 / Real.log (η / y)) * deriv (logBesselSol η c) y) x -
      ((Real.log (η / x) ^ 2 - 2 * Real.log (η / x) + 3) /
        (4 * x ^ 2 * Real.log (η / x) ^ 3)) * logBesselSol η c x -
      c * logBesselSol η c x / Real.log (η / x) = 0 := by
  have hev : (fun y ↦ (1 / Real.log (η / y)) * deriv (logBesselSol η c) y) =ᶠ[𝓝 x]
      fun y ↦ -(1 / 2 : ℝ) * y⁻¹ * (Real.log (η / y)) ^ (-3 / 2 : ℝ) *
          (y ^ (1 / 2 : ℝ) * Real.besselJ 0 (y * √c)) +
        (Real.log (η / y)) ^ (-1 / 2 : ℝ) *
          ((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * Real.besselJ 0 (y * √c) +
            y ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (y * √c))) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
      (eqOn_inv_log_mul_deriv_logBesselSol hη c)
  rw [hev.deriv_eq]
  have hL_pos := log_div_pos_of_mem_Ioo hη hx
  have hd_inv : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * y⁻¹) ((1 / 2 : ℝ) / x ^ 2) x := by
    refine ((hasDerivAt_inv hx.1.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    ring
  have hd_L32 : HasDerivAt (fun y ↦ (Real.log (η / y)) ^ (-3 / 2 : ℝ))
      ((3 / 2 : ℝ) * x⁻¹ * (Real.log (η / x)) ^ (-5 / 2 : ℝ)) x := by
    refine ((hasDerivAt_log_div hη hx).rpow_const (Or.inl hL_pos.ne')).congr_deriv ?_
    rw [show (-3 / 2 : ℝ) - 1 = (-5 / 2 : ℝ) by ring]; ring
  have hd_L12 : HasDerivAt (fun y ↦ (Real.log (η / y)) ^ (-1 / 2 : ℝ))
      ((1 / 2 : ℝ) * x⁻¹ * (Real.log (η / x)) ^ (-3 / 2 : ℝ)) x := by
    refine ((hasDerivAt_log_div hη hx).rpow_const (Or.inl hL_pos.ne')).congr_deriv ?_
    rw [show (-1 / 2 : ℝ) - 1 = (-3 / 2 : ℝ) by ring]; ring
  have hd_v := hasDerivAt_rpow_half_mul_besselJ_zero c hx.1
  have hd_dv := hasDerivAt_deriv_rpow_half_mul_besselJ_zero hc hx.1
  rw [(((hd_inv.fun_mul hd_L32).fun_mul hd_v).fun_add (hd_L12.fun_mul hd_dv)).deriv]
  set L : ℝ := Real.log (η / x)
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hpow1 : L ^ (-1 / 2 : ℝ) = L ^ (1 / 2 : ℝ) / L := by
    rw [← Real.rpow_sub_one hL_ne, show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by ring]
  have hpow3 : L ^ (-3 / 2 : ℝ) = L ^ (1 / 2 : ℝ) / L ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hL_ne), ← Real.rpow_natCast, ← Real.rpow_add hL_pos]
    congr 1; norm_num
  have hpow5 : L ^ (-5 / 2 : ℝ) = L ^ (1 / 2 : ℝ) / L ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hL_ne), ← Real.rpow_natCast, ← Real.rpow_add hL_pos]
    congr 1; norm_num
  rw [logBesselSol_def]
  change -((((1 / 2 : ℝ) / x ^ 2 * L ^ (-3 / 2 : ℝ) +
          -(1 / 2 : ℝ) * x⁻¹ * ((3 / 2 : ℝ) * x⁻¹ * L ^ (-5 / 2 : ℝ))) *
          (x ^ (1 / 2 : ℝ) * Real.besselJ 0 (x * √c)) +
        -(1 / 2 : ℝ) * x⁻¹ * L ^ (-3 / 2 : ℝ) *
          ((1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) * Real.besselJ 0 (x * √c) +
            x ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (x * √c)))) +
      ((1 / 2 : ℝ) * x⁻¹ * L ^ (-3 / 2 : ℝ) *
          ((1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) * Real.besselJ 0 (x * √c) +
            x ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (x * √c))) +
        L ^ (-1 / 2 : ℝ) *
          (-(1 / (4 * x ^ 2) + c) * (x ^ (1 / 2 : ℝ) * Real.besselJ 0 (x * √c))))) -
    (L ^ 2 - 2 * L + 3) / (4 * x ^ 2 * L ^ 3) *
      (x ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * Real.besselJ 0 (x * √c)) -
    c * (x ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * Real.besselJ 0 (x * √c)) / L = 0
  rw [hpow1, hpow3, hpow5]
  field_simp [hx_ne, hL_ne]
  ring

/-- Strict positivity `0 < logBesselSol η ((Real.besselJOrderZero 0 1) ^ 2 / R ^ 2) x` on `(0, R)`
when `R ≤ η`. -/
theorem logBesselSol_pos {R η : ℝ} (hη : R ≤ η) {x : ℝ} (hx : x ∈ Set.Ioo 0 R) :
    0 < logBesselSol η ((Real.besselJOrderZero 0 1) ^ 2 / R ^ 2) x := by
  have hR_pos : 0 < R := hx.1.trans hx.2
  have hj_pos : 0 < Real.besselJOrderZero 0 1 :=
    Real.besselJOrderZero_pos (by norm_num : (-1 : ℝ) < 0) le_rfl
  have hk_pos : 0 < Real.besselJOrderZero 0 1 / R := div_pos hj_pos hR_pos
  have hsqrt : √((Real.besselJOrderZero 0 1) ^ 2 / R ^ 2) = Real.besselJOrderZero 0 1 / R := by
    rw [← div_pow, Real.sqrt_sq hk_pos.le]
  rw [logBesselSol_def, hsqrt]
  have harg_mem : x * (Real.besselJOrderZero 0 1 / R) ∈ Set.Ioo 0 (Real.besselJOrderZero 0 1) := by
    refine ⟨mul_pos hx.1 hk_pos, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ hR_pos, mul_comm]
    exact mul_lt_mul_of_pos_left hx.2 hj_pos
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (log_div_pos_of_mem_Ioo hη hx) _))
    (besselJ_zero_pos_of_mem_Ioo harg_mem)

/-- Log-weighted Bessel-zero Hardy inequality on `(0, R)`: for `0 < R`, `R ≤ η`, and every smooth
compactly supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, R)`, all three logarithmic `L²` integrals
are finite and
`∫_{(0, R)} ((log(η / x)^2 - 2 log(η / x) + 3) / (4 x^2 log(η / x)^3)) ‖f x‖^2 dx +
(j_{0, 1}^2 / R^2) * ∫_{(0, R)} ‖f x‖^2 / log(η / x) dx ≤ ∫_{(0, R)} ‖f' x‖^2 / log(η / x) dx`. -/
theorem integral_log_bessel_hardy_le {R η : ℝ} (hR : 0 < R) (hη : R ≤ η)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ Set.Ioo 0 R) :
    IntegrableOn
        (fun x ↦ ((Real.log (η / x) ^ 2 - 2 * Real.log (η / x) + 3) /
          (4 * x ^ 2 * Real.log (η / x) ^ 3)) * ‖f x‖ ^ 2)
        (Set.Ioo 0 R) ∧
      IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.log (η / x)) (Set.Ioo 0 R) ∧
      IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2 / Real.log (η / x)) (Set.Ioo 0 R) ∧
      (∫ x in Set.Ioo 0 R,
          ((Real.log (η / x) ^ 2 - 2 * Real.log (η / x) + 3) /
            (4 * x ^ 2 * Real.log (η / x) ^ 3)) * ‖f x‖ ^ 2) +
        ((Real.besselJOrderZero 0 1) ^ 2 / R ^ 2) *
          (∫ x in Set.Ioo 0 R, ‖f x‖ ^ 2 / Real.log (η / x)) ≤
        ∫ x in Set.Ioo 0 R, ‖deriv f x‖ ^ 2 / Real.log (η / x) := by
  have hsub : Set.Ioo 0 R ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  let c : ℝ := (Real.besselJOrderZero 0 1) ^ 2 / R ^ 2
  have hj_pos : 0 < Real.besselJOrderZero 0 1 :=
    Real.besselJOrderZero_pos (by norm_num : (-1 : ℝ) < 0) le_rfl
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hj_pos) (sq_pos_of_pos hR)
  let a₁ : ℝ → ℝ := fun x ↦ (Real.log (η / x)) ^ (-1 / 2 : ℝ)
  let g₁ : ℝ → ℝ := fun x ↦
    (Real.log (η / x) ^ 2 - 2 * Real.log (η / x) + 3) / (4 * x ^ 2 * Real.log (η / x) ^ 3)
  let g : ℝ → ℝ := fun x ↦ g₁ x + c / Real.log (η / x)
  let u : ℝ → ℝ := logBesselSol η c
  have hL_cont : ContinuousOn (fun x ↦ Real.log (η / x)) (Set.Ioo 0 R) :=
    fun x hx ↦ (hasDerivAt_log_div hη hx).continuousAt.continuousWithinAt
  have ha₁ : ContinuousOn a₁ (Set.Ioo 0 R) :=
    hL_cont.rpow_const fun x hx ↦ Or.inl (log_div_pos_of_mem_Ioo hη hx).ne'
  have hg₁_cont : ContinuousOn g₁ (Set.Ioo 0 R) := by
    refine ((hL_cont.pow 2 |>.sub (continuousOn_const.mul hL_cont)).add continuousOn_const).div
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hL_cont.pow 3)) fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    have hL0 := log_div_pos_of_mem_Ioo hη hx
    positivity
  have hinvL_cont : ContinuousOn (fun x ↦ (Real.log (η / x))⁻¹) (Set.Ioo 0 R) :=
    hL_cont.inv₀ fun x hx ↦ (log_div_pos_of_mem_Ioo hη hx).ne'
  have hg : ContinuousOn g (Set.Ioo 0 R) :=
    hg₁_cont.add (continuousOn_const.mul hinvL_cont)
  have hJ0_cont : ContinuousOn (fun y ↦ Real.besselJ 0 (y * √c)) (Set.Ioo 0 R) := by
    have hc0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
    exact hc0.comp_continuousOn (continuousOn_id.mul continuousOn_const)
  have hdJ0_cont : ContinuousOn (fun y ↦ deriv (Real.besselJ 0) (y * √c)) (Set.Ioo 0 R) := by
    rw [funext Real.deriv_besselJ_zero]
    have hc1 : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
    exact (hc1.comp_continuousOn (continuousOn_id.mul continuousOn_const)).neg
  have hinv_id : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Set.Ioo 0 R) :=
    continuousOn_id.inv₀ fun _ hx ↦ hx.1.ne'
  have hL_half : ContinuousOn (fun y ↦ (Real.log (η / y)) ^ (1 / 2 : ℝ)) (Set.Ioo 0 R) :=
    hL_cont.rpow_const fun _ hx ↦ Or.inl (log_div_pos_of_mem_Ioo hη hx).ne'
  have hu : ContDiffOn ℝ 1 u (Set.Ioo 0 R) :=
    contDiffOn_one_of_hasDerivAt isOpen_Ioo
      (fun x hx ↦ hasDerivAt_logBesselSol hη c hx)
      ((((continuousOn_const.mul hinv_id).mul ha₁).mul
        ((continuousOn_rpow_const_of_subset_Ioi hsub _).mul hJ0_cont)).add
        (hL_half.mul
          (((continuousOn_const.mul (continuousOn_rpow_const_of_subset_Ioi hsub _)).mul
            hJ0_cont).add ((continuousOn_rpow_const_of_subset_Ioi hsub _).mul
              (continuousOn_const.mul hdJ0_cont)))))
  have hu_ne : ∀ x ∈ Set.Ioo 0 R, u x ≠ 0 :=
    fun x hx ↦ (logBesselSol_pos hη hx).ne'
  have ha₁_sq : ∀ y ∈ Set.Ioo 0 R, a₁ y ^ 2 = 1 / Real.log (η / y) := fun y hy ↦ by
    dsimp only [a₁]
    have hL_pos := log_div_pos_of_mem_Ioo hη hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le,
      show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hdiff : DifferentiableOn ℝ (fun y ↦ a₁ y ^ 2 * deriv u y) (Set.Ioo 0 R) := by
    refine DifferentiableOn.congr
      (f := fun y ↦ -(1 / 2 : ℝ) * y⁻¹ * (Real.log (η / y)) ^ (-3 / 2 : ℝ) *
          (y ^ (1 / 2 : ℝ) * Real.besselJ 0 (y * √c)) +
        (Real.log (η / y)) ^ (-1 / 2 : ℝ) *
          ((1 / 2 : ℝ) * y ^ (-1 / 2 : ℝ) * Real.besselJ 0 (y * √c) +
            y ^ (1 / 2 : ℝ) * (√c * deriv (Real.besselJ 0) (y * √c)))) ?_ ?_
    · intro x hx
      have hL_pos := log_div_pos_of_mem_Ioo hη hx
      have hd_inv : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * y⁻¹) ((1 / 2 : ℝ) / x ^ 2) x := by
        refine ((hasDerivAt_inv hx.1.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_; ring
      have hd_L32 := (hasDerivAt_log_div hη hx).rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hL_pos.ne')
      have hd_L12 := (hasDerivAt_log_div hη hx).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hL_pos.ne')
      exact (((hd_inv.mul hd_L32).mul (hasDerivAt_rpow_half_mul_besselJ_zero c hx.1)).add
        (hd_L12.mul (hasDerivAt_deriv_rpow_half_mul_besselJ_zero hc_pos hx.1))
        ).differentiableAt.differentiableWithinAt
    · intro y hy
      dsimp only [u]
      rw [ha₁_sq y hy]
      exact eqOn_inv_log_mul_deriv_logBesselSol hη c hy
  have hode : ∀ x ∈ Set.Ioo 0 R, -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
    intro x hx
    have hev : (fun y ↦ a₁ y ^ 2 * deriv u y) =ᶠ[𝓝 x]
        fun y ↦ (1 / Real.log (η / y)) * deriv u y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [ha₁_sq y hy]
    rw [hev.deriv_eq]
    have hode_raw := logBesselSol_sturmLiouville_ode hη hc_pos hx
    dsimp only [g, g₁, u]
    linear_combination hode_raw
  obtain ⟨hint_rhs, hineq⟩ :=
    integral_first_order_of_sturmLiouville_Ioo hR ha₁ hg hu hu_ne hdiff hode hf hsupp ht
  have hrhs_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ ‖deriv f x‖ ^ 2 / Real.log (η / x)) (Set.Ioo 0 R) := fun x hx ↦ by
    dsimp only; rw [ha₁_sq x hx, one_div_mul_eq_div]
  have hint_1 : IntegrableOn (fun x ↦ g₁ x * ‖f x‖ ^ 2) (Set.Ioo 0 R) :=
    integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo hg₁_cont hf.continuous hsupp ht
  have hint_2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2 / Real.log (η / x)) (Set.Ioo 0 R) := by
    have h := integrableOn_mul_norm_sq_of_continuousOn isOpen_Ioo hinvL_cont hf.continuous hsupp ht
    exact h.congr_fun (fun x _ ↦ by dsimp only; rw [inv_mul_eq_div]) measurableSet_Ioo
  have hlhs_eq : (fun x ↦ g x * ‖f x‖ ^ 2) =
      fun x ↦ g₁ x * ‖f x‖ ^ 2 + c * (‖f x‖ ^ 2 / Real.log (η / x)) := by
    ext x; dsimp only [g]; ring
  refine ⟨hint_1, hint_2, hint_rhs.congr_fun hrhs_eq measurableSet_Ioo, ?_⟩
  rw [hlhs_eq, integral_add hint_1 (hint_2.const_mul c), integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioo hrhs_eq] at hineq
  exact hineq

/-- Log-weighted Bessel-zero Hardy inequality on `(0, R)` (`0 < R ≤ η`) for complex test functions
`f ∈ 𝓓(⟨Set.Ioo 0 R, isOpen_Ioo⟩, ℂ)`. -/
theorem integral_log_bessel_hardy_le_testFunction {R η : ℝ} (hR : 0 < R) (hη : R ≤ η)
    (f : 𝓓(⟨Set.Ioo 0 R, isOpen_Ioo⟩, ℂ)) :
    (∫ x in Set.Ioo 0 R,
        ((Real.log (η / x) ^ 2 - 2 * Real.log (η / x) + 3) /
          (4 * x ^ 2 * Real.log (η / x) ^ 3)) * ‖(f : ℝ → ℂ) x‖ ^ 2) +
      ((Real.besselJOrderZero 0 1) ^ 2 / R ^ 2) *
        (∫ x in Set.Ioo 0 R, ‖(f : ℝ → ℂ) x‖ ^ 2 / Real.log (η / x)) ≤
      ∫ x in Set.Ioo 0 R, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 / Real.log (η / x) :=
  (integral_log_bessel_hardy_le hR hη f.contDiff f.hasCompactSupport f.tsupport_subset).2.2.2

end Papers.arxiv_2509_14513
