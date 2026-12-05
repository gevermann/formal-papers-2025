module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Arul
   Joseph Gnanaprakasam, "Stability of quadratic functional equation in modular spaces",
   arXiv:2505.07822, https://arxiv.org/abs/2505.07822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ModularSpace.Instances
public import Papers.arxiv_2505_07822.ModularStability

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hyers–Ulam and Rassias Corollaries and Non-Δ₂ Witnesses

This module formalizes the constant-bound Hyers–Ulam stability corollary and the $p$-homogeneous
Hyers–Ulam–Rassias stability corollary of Abderrahman Baza, Mohamed Rossafi, and Arul Joseph
Gnanaprakasam, "Stability of quadratic functional equation in modular spaces"
(`arXiv:2505.07822`, Section 2), together with an infinite-dimensional non-$\Delta_2$ Orlicz
sequence witness and discrepancy counterexamples, proved under standard Lean axioms.

## Main declarations

- `corollary2_1`, `corollary2_1_real`: classical Hyers–Ulam stability with constant residual
  bound `ε ≥ 0` and sharp approximation bound `ε / 3` in $\rho$-complete convex modular spaces
  without assuming $\Delta_2$.
- `corollary2_2_general`, `corollary2_2_literal_of_lt_one`, `corollary2_2_real_general`:
  Hyers–Ulam–Rassias stability under a $p$-homogeneous norm bound
  `θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)` for `0 < p < 2` with sharp denominator `4 - 2 ^ p`, plus
  the looser denominator `2 - 2 ^ p` valid for `0 < p < 1`.
- `witness_theorem2_1_expOrlicz`: intended-domain witness instantiating `corollary2_1` on the
  infinite-dimensional exponential Orlicz sequence modular `expOrliczSeqModular` (which is
  convex, complete, fails $\Delta_2$ for every `τ`, and has proper modular subspace
  `ℓ¹(ℕ) ⊊ (ℕ → ℝ)`).
- `counterexample_theorem2_1_noneven`, `counterexample_corollary2_2_literal_gt_one`: genuine
  discrepancy counterexamples on `normModular ℝ ℝ`.

## Source correspondence

- `main.tex` (Section 2, lines 269–294):
  - Corollary 2.1 (lines 271–281): `corollary2_1`, `corollary2_1_real`,
    `witness_theorem2_1_expOrlicz`.
  - Corollary 2.2 (lines 283–294): `corollary2_2_general`, `corollary2_2_literal_of_lt_one`,
    `corollary2_2_real_general`, `counterexample_corollary2_2_literal_gt_one`.
  - Proof of Theorem 2.1 (`\label{Theorem2.1}`, line 154):
    `counterexample_theorem2_1_noneven`.

## Formalization Notes

1. **Diagonal specialization without evenness (`main.tex:154`)**:
   `counterexample_theorem2_1_noneven` exhibits `φ : ℝ → ℝ` with `φ 0 = 0` on `normModular ℝ ℝ`
   whose unique quadratic approximation `h = 0` violates
   `ρ (φ 1 - h 1) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α 1 1 0)`.
2. **Rassias denominator for `1 ≤ p < 2` (`main.tex:292`)**: the printed denominator `2 - 2 ^ p`
   is nonpositive for `1 ≤ p < 2` (`counterexample_corollary2_2_literal_gt_one` at `p = 3 / 2`);
   the direct-method series evaluates to the sharp denominator `4 - 2 ^ p` for all `0 < p < 2`
   (`corollary2_2_general`), while `2 - 2 ^ p` holds as a looser upper bound on `0 < p < 1`
   (`corollary2_2_literal_of_lt_one`).
-/

public section

namespace Papers.arxiv_2505_07822

open Filter Topology FunctionalEquation FunctionModular
open scoped ENNReal NNReal

/-! ### Classical Hyers–Ulam and p-Homogeneous Rassias Corollaries Without Δ₂ -/

section Corollaries

/-- Classical Hyers–Ulam stability of the three-variable quadratic functional equation in a
$\rho$-complete convex modular space without assuming $\Delta_2$, with constant residual bound
`ENNReal.ofReal ε` (`0 ≤ ε`) and approximation error bound `ENNReal.ofReal (ε / 3)` (without
requiring `φ 0 = 0`). -/
theorem corollary2_1 {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex]
    (hcomp : ρ.IsCompleteSpace) {ε : ℝ} (hε : 0 ≤ ε)
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z : X, ρ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal ε) :
    ∃! h : X → Y, IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
      ∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (ε / 3) := by
  have hsum : ∀ x y z : X, Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * ε := fun _ _ _ ↦ by
    rw [show (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * ε) =
        (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ j * ((4 : ℝ)⁻¹ * ε)) by ext j; rw [pow_succ']; ring]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  obtain ⟨h, ⟨hq, hmem, hb, _⟩, _⟩ :=
    theorem2_1_general hcomp (fun _ _ _ ↦ hε) hsum hφ_mem hφ_ineq
  have hb' : ∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (ε / 3) := fun x ↦ by
    simpa only [modularSeriesNonDelta2_const] using hb x
  have hM_tend : ∀ x : X,
      Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k * (ε / 3)) Filter.atTop (𝓝 0) := fun _ ↦ by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)).mul_const (ε / 3)
  refine ⟨h, ⟨hq, hmem, hb'⟩, ?_⟩
  rintro h' ⟨hq', _, hb''⟩
  exact unique_of_tendsto_bound ρ (fun _ ↦ ε / 3) hM_tend hq' hq hb'' hb'

/-- Finite real-valued modular specialization of `corollary2_1` via `IsRealConvexModular`. -/
theorem corollary2_1_real {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ₀ : Y → ℝ} (hρ₀ : IsRealConvexModular 𝕜 ρ₀)
    (hcomp : hρ₀.toFunctionModular.IsCompleteSpace) {ε : ℝ} (hε : 0 ≤ ε)
    {φ : X → Y} (hφ_ineq : ∀ x y z : X, ρ₀ (threeVarQuadraticResidual φ x y z) ≤ ε) :
    ∃! h : X → Y, IsQuadraticMap h ∧ ∀ x : X, ρ₀ (φ x - h x) ≤ ε / 3 := by
  have hε3 : 0 ≤ ε / 3 := div_nonneg hε (by norm_num)
  obtain ⟨h, ⟨hq, _, hb⟩, huniq⟩ := corollary2_1 hcomp hε (fun _ ↦ by simp)
    fun x y z ↦ (hρ₀.toFunctionModular_le_ofReal_iff hε).2 (hφ_ineq x y z)
  refine ⟨h, ⟨hq, fun x ↦ (hρ₀.toFunctionModular_le_ofReal_iff hε3).1 (hb x)⟩, ?_⟩
  rintro h' ⟨hq', hb'⟩
  exact huniq h' ⟨hq', fun _ ↦ by simp,
    fun x ↦ (hρ₀.toFunctionModular_le_ofReal_iff hε3).2 (hb' x)⟩

private lemma tendsto_rpow_bound_zero (𝕜X : Type*) {X : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] (θ d p : ℝ) (hp2 : p < 2) (x : X) :
    Filter.Tendsto
      (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k * (2 * θ * ‖2 ^ k • x‖ ^ p / d)) Filter.atTop (𝓝 0) := by
  rw [show (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k * (2 * θ * ‖2 ^ k • x‖ ^ p / d)) =
      (fun k : ℕ ↦ ((2 : ℝ) ^ p / 4) ^ k * (2 * θ * ‖x‖ ^ p / d)) by
    ext k; rw [norm_two_pow_nsmul_rpow 𝕜X k x p, div_pow, inv_pow]; ring]
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one (by norm_num)).mpr (rpow_two_lt_four hp2))).mul_const _

/-- Hyers–Ulam–Rassias stability of the three-variable quadratic functional equation in a
$\rho$-complete convex modular space without assuming $\Delta_2$ under a `p`-homogeneous norm
bound `θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)` for `0 < p < 2`, with sharp denominator `4 - 2 ^ p`. -/
theorem corollary2_2_general (𝕜X : Type*) {X 𝕜 Y : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] (hcomp : ρ.IsCompleteSpace)
    {θ p : ℝ} (hθ : 0 < θ) (hp0 : 0 < p) (hp2 : p < 2)
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z : X,
      ρ (threeVarQuadraticResidual φ x y z) ≤
        ENNReal.ofReal (θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))) :
    ∃! h : X → Y, IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
      ∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (2 * θ * ‖x‖ ^ p / (4 - 2 ^ p)) := by
  have hα_nn : ∀ x y z : X, 0 ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p) :=
    fun x y z ↦ mul_nonneg hθ.le
      (add_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg x) p)
        (Real.rpow_nonneg (norm_nonneg y) p)) (Real.rpow_nonneg (norm_nonneg z) p))
  obtain ⟨h, ⟨hq, hmem, hb, _⟩, _⟩ := theorem2_1_general hcomp hα_nn
    (summable_modularSeriesNonDelta2_rpow 𝕜X θ hp2) hφ_mem hφ_ineq
  have hb' : ∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (2 * θ * ‖x‖ ^ p / (4 - 2 ^ p)) :=
    fun x ↦ by simpa only [modularSeriesNonDelta2_rpow 𝕜X θ hp0 hp2 x] using hb x
  refine ⟨h, ⟨hq, hmem, hb'⟩, ?_⟩
  rintro h' ⟨hq', _, hb''⟩
  exact unique_of_tendsto_bound ρ (fun x ↦ 2 * θ * ‖x‖ ^ p / (4 - 2 ^ p))
    (tendsto_rpow_bound_zero 𝕜X θ (4 - 2 ^ p) p hp2) hq' hq hb'' hb'

/-- Sub-linear exponent specialization of `corollary2_2_general` with denominator `2 - 2 ^ p`,
valid whenever `0 < p < 1`. -/
theorem corollary2_2_literal_of_lt_one (𝕜X : Type*) {X 𝕜 Y : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] (hcomp : ρ.IsCompleteSpace)
    {θ p : ℝ} (hθ : 0 < θ) (hp0 : 0 < p) (hp1 : p < 1)
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z : X,
      ρ (threeVarQuadraticResidual φ x y z) ≤
        ENNReal.ofReal (θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))) :
    ∃! h : X → Y, IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
      ∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (2 * θ * ‖x‖ ^ p / (2 - 2 ^ p)) := by
  have hp2 : p < 2 := hp1.trans one_lt_two
  obtain ⟨h, ⟨hq, hmem, hb⟩, _⟩ :=
    corollary2_2_general 𝕜X hcomp hθ hp0 hp2 hφ_mem hφ_ineq
  have h2_lt : (2 : ℝ) ^ p < 2 := by
    have h2 : (2 : ℝ) ^ (1 : ℝ) = 2 := by norm_num
    simpa only [h2] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp1
  have hb' : ∀ x : X, ρ (φ x - h x) ≤ ENNReal.ofReal (2 * θ * ‖x‖ ^ p / (2 - 2 ^ p)) :=
    fun x ↦ (hb x).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr h2_lt) (by linarith)))
  refine ⟨h, ⟨hq, hmem, hb'⟩, ?_⟩
  rintro h' ⟨hq', _, hb''⟩
  exact unique_of_tendsto_bound ρ (fun x ↦ 2 * θ * ‖x‖ ^ p / (2 - 2 ^ p))
    (tendsto_rpow_bound_zero 𝕜X θ (2 - 2 ^ p) p hp2) hq' hq hb'' hb'

/-- Finite real-valued modular specialization of `corollary2_2_general` via
`IsRealConvexModular`. -/
theorem corollary2_2_real_general (𝕜X : Type*) {X 𝕜 Y : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ρ₀ : Y → ℝ} (hρ₀ : IsRealConvexModular 𝕜 ρ₀)
    (hcomp : hρ₀.toFunctionModular.IsCompleteSpace)
    {θ p : ℝ} (hθ : 0 < θ) (hp0 : 0 < p) (hp2 : p < 2)
    {φ : X → Y}
    (hφ_ineq : ∀ x y z : X,
      ρ₀ (threeVarQuadraticResidual φ x y z) ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) :
    ∃! h : X → Y, IsQuadraticMap h ∧
      ∀ x : X, ρ₀ (φ x - h x) ≤ 2 * θ * ‖x‖ ^ p / (4 - 2 ^ p) := by
  have hα_nn : ∀ x y z : X, 0 ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p) :=
    fun x y z ↦ mul_nonneg hθ.le
      (add_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg x) p)
        (Real.rpow_nonneg (norm_nonneg y) p)) (Real.rpow_nonneg (norm_nonneg z) p))
  have hM_nn : ∀ x : X, 0 ≤ 2 * θ * ‖x‖ ^ p / (4 - 2 ^ p) := fun x ↦
    div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg x) p))
      (sub_pos.mpr (rpow_two_lt_four hp2)).le
  obtain ⟨h, ⟨hq, _, hb⟩, huniq⟩ := corollary2_2_general 𝕜X hcomp hθ hp0 hp2
    (fun _ ↦ by simp) fun x y z ↦ (hρ₀.toFunctionModular_le_ofReal_iff (hα_nn x y z)).2
      (hφ_ineq x y z)
  refine ⟨h, ⟨hq, fun x ↦ (hρ₀.toFunctionModular_le_ofReal_iff (hM_nn x)).1 (hb x)⟩, ?_⟩
  rintro h' ⟨hq', hb'⟩
  exact huniq h' ⟨hq', fun _ ↦ by simp,
    fun x ↦ (hρ₀.toFunctionModular_le_ofReal_iff (hM_nn x)).2 (hb' x)⟩

end Corollaries

/-! ### Non-Δ₂ Intended-Domain Witness and Discrepancy Counterexamples -/

section Witnesses

private lemma abs_threeVarQuadraticResidual_le_sum (f : ℝ → ℝ) (x y z : ℝ) :
    |threeVarQuadraticResidual f x y z| ≤
      |f (x + y - z)| + |f (x + z - y)| + |f (y + z - x)| + |f (x - y)| + |f (x - z)| +
        |f (z - y)| + |f x| + |f y| + |f z| := by
  rw [threeVarQuadraticResidual_def]
  have ha := abs_add_le (f (x + y - z) + f (x + z - y)) (f (y + z - x))
  have hb := abs_add_le (f (x + y - z)) (f (x + z - y))
  have hc : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v ↦
    (abs_sub_le u 0 v).trans (by simp only [sub_zero, zero_sub, abs_neg]; exact le_rfl)
  linarith [hc (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y) - f (x - z) -
      f (z - y) - f x - f y) (f z),
    hc (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y) - f (x - z) -
      f (z - y) - f x) (f y),
    hc (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y) - f (x - z) - f (z - y)) (f x),
    hc (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y) - f (x - z)) (f (z - y)),
    hc (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y)) (f (x - z)),
    hc (f (x + y - z) + f (x + z - y) + f (y + z - x)) (f (x - y))]

/-- Intended-domain non-$\Delta_2$ witness on the exponential Orlicz sequence modular
`expOrliczSeqModular : FunctionModular ℝ (ℕ → ℝ)`: `expOrliczSeqModular` is convex, complete,
fails `HasDelta2 τ` for every `τ : ℝ`, and has a proper modular subspace
`expOrliczSeqModular.space ≠ ⊤`, while `corollary2_1` applies to the non-quadratic map
`φ x := Pi.single 0 (x ^ 2 + if x = 0 then 0 else 1)` to produce a unique quadratic approximation
in `expOrliczSeqModular.space` within modular error `ENNReal.ofReal ((Real.exp 9 - 1) / 3)`. -/
theorem witness_theorem2_1_expOrlicz :
    expOrliczSeqModular.IsConvex ∧
      expOrliczSeqModular.IsCompleteSpace ∧
      (∀ τ : ℝ, ¬ expOrliczSeqModular.HasDelta2 τ) ∧
      expOrliczSeqModular.space ≠ ⊤ ∧
      ∃ φ : ℝ → (ℕ → ℝ),
        (∀ x : ℝ, φ x ∈ expOrliczSeqModular.space) ∧
        ¬ IsQuadraticMap φ ∧
        φ 0 = 0 ∧
        (∀ x y z : ℝ,
          expOrliczSeqModular (threeVarQuadraticResidual φ x y z) ≤
            ENNReal.ofReal (Real.exp 9 - 1)) ∧
        ∃! h : ℝ → (ℕ → ℝ), IsQuadraticMap h ∧
          (∀ x : ℝ, h x ∈ expOrliczSeqModular.space) ∧
          ∀ x : ℝ, expOrliczSeqModular (φ x - h x) ≤
            ENNReal.ofReal ((Real.exp 9 - 1) / 3) := by
  have hproper : expOrliczSeqModular.space ≠ ⊤ := by
    intro htop
    have hmem : (fun _ : ℕ ↦ (1 : ℝ)) ∈ expOrliczSeqModular.space := by rw [htop]; trivial
    have hsum := (mem_space_expOrliczSeqModular_iff.1 hmem).tendsto_atTop_zero
    norm_num at hsum
  refine ⟨inferInstance, isCompleteSpace_expOrliczSeqModular,
    not_hasDelta2_expOrliczSeqModular, hproper, ?_⟩
  let δ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 + δ x
  let φ : ℝ → ℕ → ℝ := fun x ↦ Pi.single 0 (ψ x)
  have hφ_mem : ∀ x : ℝ, φ x ∈ expOrliczSeqModular.space := fun x ↦
    mem_space_expOrliczSeqModular_iff.2 <| summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := Finset.notMem_singleton.1 hn
      simp [φ, Pi.single_eq_of_ne hn0]
  have hnot_quad : ¬ IsQuadraticMap φ := by
    intro hq
    have h0 := congrFun ((isQuadraticMap_iff _).mp hq 1 1) 0
    simp only [φ, ψ, δ, show (1 : ℝ) + 1 ≠ 0 by norm_num, ↓reduceIte, sub_self, one_ne_zero,
      Pi.add_apply, Pi.single_eq_same, nsmul_eq_mul] at h0
    norm_num at h0
  have hφ0 : φ 0 = 0 := by simp [φ, ψ, δ]
  have hres_le : ∀ x y z : ℝ,
      expOrliczSeqModular (threeVarQuadraticResidual φ x y z) ≤
        ENNReal.ofReal (Real.exp 9 - 1) := by
    intro x y z
    have hcoord0 : threeVarQuadraticResidual φ x y z 0 = threeVarQuadraticResidual ψ x y z := by
      simp [φ]
    have hcoord_ne : ∀ n : ℕ, n ≠ 0 → threeVarQuadraticResidual φ x y z n = 0 := fun n hn ↦ by
      simp [φ, Pi.single_eq_of_ne hn]
    have htsum : expOrliczSeqModular (threeVarQuadraticResidual φ x y z) =
        ENNReal.ofReal (Real.exp |threeVarQuadraticResidual ψ x y z| - 1) := by
      rw [expOrliczSeqModular_apply, tsum_eq_single 0]
      · rw [hcoord0]
      · intro n hn; simp [hcoord_ne n hn]
    have hsq : threeVarQuadraticResidual (fun t : ℝ ↦ t ^ 2) x y z = 0 :=
      (isThreeVarQuadratic_iff_residual_eq_zero _).mp isThreeVarQuadratic_sq_real x y z
    have hsum := threeVarQuadraticResidual_add (fun t : ℝ ↦ t ^ 2) δ x y z
    change threeVarQuadraticResidual ψ x y z = _ at hsum
    have hδ : ∀ t : ℝ, |δ t| ≤ 1 := fun t ↦ by dsimp only [δ]; split_ifs <;> norm_num
    have habs : |threeVarQuadraticResidual ψ x y z| ≤ 9 := by
      rw [hsum, hsq, zero_add]
      linarith [abs_threeVarQuadraticResidual_le_sum δ x y z, hδ (x + y - z), hδ (x + z - y),
        hδ (y + z - x), hδ (x - y), hδ (x - z), hδ (z - y), hδ x, hδ y, hδ z]
    rw [htsum]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (Real.exp_le_exp.mpr habs) 1)
  exact ⟨φ, hφ_mem, hnot_quad, hφ0, hres_le,
    corollary2_1 isCompleteSpace_expOrliczSeqModular
      (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) hφ_mem hres_le⟩

/-- Discrepancy counterexample for `(x, x, 0)` without evenness: on `normModular ℝ ℝ`, there exist
`α ≥ 0` with summable dyadic majorant series and `φ : ℝ → ℝ` with `φ 0 = 0` and
`normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z)` whose unique
approximating quadratic map `h` fails
`normModular ℝ ℝ (φ 1 - h 1) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α 1 1 0)`. -/
theorem counterexample_theorem2_1_noneven :
    ∃ (α : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ),
      (∀ x y z : ℝ, 0 ≤ α x y z) ∧
      (∀ x y z : ℝ,
        Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)) ∧
      φ 0 = 0 ∧
      (∀ x : ℝ, φ x ∈ (normModular ℝ ℝ).space) ∧
      (∀ x y z : ℝ,
        normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z)) ∧
      ∃! h : ℝ → ℝ, IsQuadraticMap h ∧
        (∀ x : ℝ, h x ∈ (normModular ℝ ℝ).space) ∧
        (∀ x : ℝ, normModular ℝ ℝ (φ x - h x) ≤
          ENNReal.ofReal (modularSeriesNonDelta2 α x 0 x)) ∧
        (∀ x : ℝ, (normModular ℝ ℝ).Tendsto
          (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n • φ (2 ^ n • x)) Filter.atTop (h x)) ∧
        ¬ (normModular ℝ ℝ (φ 1 - h 1) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α 1 1 0)) := by
  classical
  let φ : ℝ → ℝ := fun x ↦ if x = 1 then 1 else if x = -1 then -3 else 0
  let α : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ ‖threeVarQuadraticResidual φ x y z‖
  have hval : ∀ r : ℝ, 1 < |r| → φ r = 0 := fun r hr ↦ by
    have h1 : r ≠ 1 := fun h ↦ by linarith [h ▸ hr, show |(1 : ℝ)| = 1 by norm_num]
    have h2 : r ≠ -1 := fun h ↦ by linarith [h ▸ hr, show |(-1 : ℝ)| = 1 by norm_num]
    simp only [φ, h1, ↓reduceIte, h2]
  have hφ_ev : ∀ t : ℝ, ∀ᶠ j : ℕ in Filter.atTop, φ (2 ^ j • t) = 0 := by
    intro t; by_cases ht : t = 0
    · exact Filter.Eventually.of_forall fun j ↦ by simp [ht, φ]
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / |t|)
      refine eventually_atTop.mpr ⟨N + 1, fun j hj ↦ hval _ ?_⟩
      have hNj : (N : ℝ) < ((2 ^ j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N < j).trans_le (Nat.lt_two_pow_self (n := j)).le
      rw [nsmul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
      exact (div_lt_iff₀ (abs_pos.mpr ht)).mp (hN.trans hNj)
  have hα_sum : ∀ x y z : ℝ,
      Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) := by
    intro x y z
    have hev : ∀ᶠ j : ℕ in Filter.atTop,
        (4 : ℝ)⁻¹ ^ (j + 1) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) = 0 := by
      filter_upwards [hφ_ev (x + y - z), hφ_ev (x + z - y), hφ_ev (y + z - x), hφ_ev (x - y),
        hφ_ev (x - z), hφ_ev (z - y), hφ_ev x, hφ_ev y, hφ_ev z] with
        j h1 h2 h3 h4 h5 h6 h7 h8 h9
      dsimp only [α]; rw [threeVarQuadraticResidual_def]
      simp only [smul_add, smul_sub] at h1 h2 h3 h4 h5 h6
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; simp
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦
      hN j (not_lt.mp (Finset.mem_range.not.mp hj))
  have hφ_mem : ∀ x : ℝ, φ x ∈ (normModular ℝ ℝ).space := fun _ ↦ by simp
  have hφ_ineq : ∀ x y z : ℝ,
      normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤ ENNReal.ofReal (α x y z) :=
    fun _ _ _ ↦ by simp [α, normModular_apply]
  refine ⟨α, φ, fun _ _ _ ↦ norm_nonneg _, hα_sum, by simp [φ], hφ_mem, hφ_ineq, ?_⟩
  obtain ⟨h, ⟨hq, hmem, hb, htend⟩, huniq⟩ :=
    theorem2_1_general (ρ := normModular ℝ ℝ) (isCompleteSpace_normModular ℝ ℝ)
      (fun _ _ _ ↦ norm_nonneg _) hα_sum hφ_mem hφ_ineq
  have hh0 : h = 0 := by
    funext x; obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ_ev x)
    have ht0 : (normModular ℝ ℝ).Tendsto
        (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n • φ (2 ^ n • x)) Filter.atTop (0 : ℝ) := by
      rw [tendsto_normModular_iff]
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by rw [hN n hn, smul_zero]
    exact (normModular ℝ ℝ).tendsto_unique (htend x) ht0
  have hα_zero : ∀ j : ℕ, α (2 ^ j • 1) (2 ^ j • 1) 0 = 0 := fun j ↦ by
    dsimp only [α]; rw [threeVarQuadraticResidual_self_self_zero]
    rcases eq_or_ne j 0 with rfl | hj
    · norm_num [φ]
    · have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_iff_ne_zero.mpr hj)
      rw [hval (2 • (2 ^ j • (1 : ℝ))) (by
          rw [nsmul_eq_mul, nsmul_eq_mul, mul_one]; push_cast
          rw [abs_of_nonneg (by positivity)]; linarith),
        hval (2 ^ j • (1 : ℝ)) (by
          rw [nsmul_eq_mul, mul_one]; push_cast; rw [abs_of_nonneg (by positivity)]; linarith),
        hval (-(2 ^ j • (1 : ℝ))) (by
          rw [abs_neg, nsmul_eq_mul, mul_one]; push_cast
          rw [abs_of_nonneg (by positivity)]; linarith)]
      simp
  have hser0 : modularSeriesNonDelta2 α 1 1 0 = 0 := by
    rw [modularSeriesNonDelta2_def]; simp_rw [smul_zero, hα_zero, mul_zero, tsum_zero]
  have hnot_even_bound :
      ¬ (normModular ℝ ℝ (φ 1 - h 1) ≤ ENNReal.ofReal (modularSeriesNonDelta2 α 1 1 0)) := by
    rw [hser0, hh0, normModular_apply]; norm_num [φ]
  refine ⟨h, ⟨hq, hmem, hb, htend, hnot_even_bound⟩, ?_⟩
  rintro h' ⟨hq', _, hb', _, _⟩; exact huniq h' hq' hb'

/-- Discrepancy counterexample for `p`-homogeneous stability when `1 < p < 2`: on
`normModular ℝ ℝ` at `p = 3 / 2`, `φ x := |x| ^ (3 / 2)` satisfies `φ 0 = 0` and
`normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤
  ENNReal.ofReal (54 * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))` with unique approximating quadratic map
`h = 0`, yet `2 - 2 ^ p < 0` and both the modular and real norm bounds with denominator
`2 - 2 ^ p` fail at `x = 1`. -/
theorem counterexample_corollary2_2_literal_gt_one :
    ∃ (θ p : ℝ) (φ : ℝ → ℝ),
      0 < θ ∧ 1 < p ∧ p < 2 ∧ φ 0 = 0 ∧
      (∀ x : ℝ, φ x ∈ (normModular ℝ ℝ).space) ∧
      (∀ x y z : ℝ,
        normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤
          ENNReal.ofReal (θ * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p))) ∧
      ∃! h : ℝ → ℝ, IsQuadraticMap h ∧
        (∀ x : ℝ, h x ∈ (normModular ℝ ℝ).space) ∧
        (∀ x : ℝ, normModular ℝ ℝ (φ x - h x) ≤
          ENNReal.ofReal (2 * θ * ‖x‖ ^ p / (4 - 2 ^ p))) ∧
        2 - (2 : ℝ) ^ p < 0 ∧
        ¬ (‖φ 1 - h 1‖ ≤ 2 * θ * ‖(1 : ℝ)‖ ^ p / (2 - 2 ^ p)) ∧
        ¬ (normModular ℝ ℝ (φ 1 - h 1) ≤
          ENNReal.ofReal (2 * θ * ‖(1 : ℝ)‖ ^ p / (2 - 2 ^ p))) := by
  let p : ℝ := 3 / 2
  let φ : ℝ → ℝ := fun x ↦ |x| ^ p
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : 1 < p := by norm_num [p]
  have hp2 : p < 2 := by norm_num [p]
  have hineq : ∀ x y z : ℝ,
      normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤
        ENNReal.ofReal (54 * (‖x‖ ^ p + ‖y‖ ^ p + ‖z‖ ^ p)) := by
    intro x y z
    rw [normModular_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    let M : ℝ := max |x| (max |y| |z|)
    have hxM : |x| ≤ M := le_max_left _ _
    have hyM : |y| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hzM : |z| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hM0 : 0 ≤ M := (abs_nonneg x).trans hxM
    have hM_sum : M ^ p ≤ |x| ^ p + |y| ^ p + |z| ^ p := by
      have hnn := fun t : ℝ ↦ Real.rpow_nonneg (abs_nonneg t) p
      dsimp only [M]
      rcases max_choice |x| (max |y| |z|) with h | h
      · rw [h]; linarith [hnn y, hnn z]
      · rcases max_choice |y| |z| with h' | h' <;> rw [h, h'] <;> linarith [hnn x, hnn y, hnn z]
    have h3p : (3 : ℝ) ^ p ≤ 6 := (Real.rpow_le_rpow_iff (by positivity) (by norm_num)
      (by norm_num : (0 : ℝ) < 2)).mp (by
        rw [← Real.rpow_mul (by norm_num), show p * 2 = 3 by norm_num [p]]; norm_num)
    have hterm : ∀ t : ℝ, |t| ≤ 3 * M → |φ t| ≤ 6 * (|x| ^ p + |y| ^ p + |z| ^ p) := fun t ht ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
      calc |t| ^ p ≤ (3 * M) ^ p := Real.rpow_le_rpow (abs_nonneg t) ht hp0.le
        _ = (3 : ℝ) ^ p * M ^ p := Real.mul_rpow (by norm_num) hM0
        _ ≤ 6 * (|x| ^ p + |y| ^ p + |z| ^ p) :=
            mul_le_mul h3p hM_sum (Real.rpow_nonneg hM0 p) (by norm_num)
    have h9 : ∀ a b c : ℝ, |a| ≤ M → |b| ≤ M → |c| ≤ M → |a + b - c| ≤ 3 * M :=
      fun a b c ha hb hc ↦ (abs_sub_le (a + b) 0 c).trans (by
        simp only [sub_zero, zero_sub, abs_neg]; linarith [abs_add_le a b])
    have h2 : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |a - b| ≤ 3 * M := fun a b ha hb ↦
      (abs_sub_le a 0 b).trans (by simp only [sub_zero, zero_sub, abs_neg]; linarith)
    simp only [Real.norm_eq_abs]
    linarith [abs_threeVarQuadraticResidual_le_sum φ x y z,
      hterm _ (h9 x y z hxM hyM hzM), hterm _ (h9 x z y hxM hzM hyM),
      hterm _ (h9 y z x hyM hzM hxM), hterm _ (h2 x y hxM hyM),
      hterm _ (h2 x z hxM hzM), hterm _ (h2 z y hzM hyM),
      hterm _ (by linarith : |x| ≤ 3 * M), hterm _ (by linarith : |y| ≤ 3 * M),
      hterm _ (by linarith : |z| ≤ 3 * M)]
  have hφ_mem : ∀ x : ℝ, φ x ∈ (normModular ℝ ℝ).space := fun _ ↦ by simp
  obtain ⟨h, ⟨hq, hmem, hb⟩, huniq⟩ :=
    corollary2_2_general ℝ (ρ := normModular ℝ ℝ) (isCompleteSpace_normModular ℝ ℝ)
      (by norm_num : (0 : ℝ) < 54) hp0 hp2 hφ_mem hineq
  have hh0 : h = 0 := (huniq 0 ⟨(isQuadraticMap_iff _).mpr fun x y ↦ by simp,
    fun _ ↦ Submodule.zero_mem _, fun x ↦ by
      rw [normModular_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      have hden_pos : 0 < 4 - (2 : ℝ) ^ p := sub_pos.mpr (rpow_two_lt_four hp2)
      have hcoeff : (1 : ℝ) ≤ 2 * 54 / (4 - (2 : ℝ) ^ p) :=
        (one_le_div hden_pos).mpr (by linarith [Real.rpow_nonneg zero_le_two p])
      have hmul := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (abs_nonneg x) p)
      rw [div_mul_eq_mul_div, one_mul] at hmul
      simpa only [φ, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)] using hmul⟩).symm
  have h2_lt : (2 : ℝ) < (2 : ℝ) ^ p := by
    have h2 : (2 : ℝ) ^ (1 : ℝ) = 2 := by norm_num
    simpa only [h2] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp1
  have hden_neg : 2 - (2 : ℝ) ^ p < 0 := sub_neg.mpr h2_lt
  have hrhs_neg : 2 * 54 * ‖(1 : ℝ)‖ ^ p / (2 - (2 : ℝ) ^ p) < 0 :=
    div_neg_of_pos_of_neg (by norm_num) hden_neg
  have hfail_real : ¬ ‖φ 1 - h 1‖ ≤ 2 * 54 * ‖(1 : ℝ)‖ ^ p / (2 - 2 ^ p) := by
    rw [hh0]; norm_num [φ, p] at hrhs_neg ⊢; linarith
  have hfail_mod : ¬ normModular ℝ ℝ (φ 1 - h 1) ≤
      ENNReal.ofReal (2 * 54 * ‖(1 : ℝ)‖ ^ p / (2 - 2 ^ p)) := by
    rw [ENNReal.ofReal_of_nonpos hrhs_neg.le, hh0, normModular_apply]
    norm_num [φ, p]
  refine ⟨54, p, φ, by norm_num, hp1, hp2, by simp [φ, Real.zero_rpow hp0.ne'], hφ_mem, hineq,
    h, ⟨hq, hmem, hb, hden_neg, hfail_real, hfail_mod⟩, ?_⟩
  rintro h' ⟨hq', hmem', hb', _, _, _⟩; exact huniq h' ⟨hq', hmem', hb'⟩

end Witnesses

end Papers.arxiv_2505_07822
