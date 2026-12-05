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

public import Papers.arxiv_2505_07822.Delta2Stability

/-!
# Homogeneous Norm Stability Corollaries, Mixed-Nakano Witness, and Δ₂ Counterexamples

This module formalizes the $r$-homogeneous Hyers–Ulam–Rassias stability corollary (Corollary 3.2)
under the $\Delta_2$-condition in Section 3 of Abderrahman Baza, Mohamed Rossafi, and Arul Joseph
Gnanaprakasam, "Stability of quadratic functional equation in modular spaces"
(`arXiv:2505.07822`), together with a non-homogeneous mixed-exponent Nakano modular witness and
genuine discrepancy counterexamples on `normModular ℝ ℝ`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_07822.corollary3_1_sharp`: sharp $r$-homogeneous norm stability in
  $\rho$-complete convex $\Delta_2$ modular spaces for `Real.logb 2 (τ ^ 3 / 2) < r`, with error
  bound `ENNReal.ofReal (θ * τ ^ 2 * ‖x‖ ^ r / (2 ^ (r + 1) - τ ^ 3))`.
- `Papers.arxiv_2505_07822.corollary3_1`, `corollary3_1_real`: $r$-homogeneous norm stability
  with the paper's constant factor `3 * θ * τ ^ 2 * ‖x‖ ^ r / (2 * (2 ^ (r + 1) - τ ^ 3))` on
  `FunctionModular` and on finite real-valued convex modulars (`IsRealConvexModular`).
- `Papers.arxiv_2505_07822.witness_corollary3_1_mixedNakano`: intended-domain witness
  instantiating both `corollary3_1_sharp` and `corollary3_1` on the non-homogeneous modular
  `mixedNakanoModular : FunctionModular ℝ (Fin 2 → ℝ)` (`τ = 8`, `r = 9 > 8`) with genuinely
  nonzero quadratic and non-quadratic components in both coordinates.
- `Papers.arxiv_2505_07822.counterexample_theorem3_1_diagonal`,
  `counterexample_theorem3_1_noneven`, `counterexample_theorem3_1_z_div_four`,
  `counterexample_corollary3_1_printed_lhs`: genuine discrepancy counterexamples on
  `normModular ℝ ℝ` (`τ = 2`).

## Source correspondence

- `main.tex` (Section 3, lines 296–416):
  - Corollary 3.2 (`lines 404–416`): `corollary3_1_sharp`, `corollary3_1`, `corollary3_1_real`,
    `witness_corollary3_1_mixedNakano`, `counterexample_corollary3_1_printed_lhs`.
  - Theorem 3.1 (`lines 296–403`): `counterexample_theorem3_1_diagonal`,
    `counterexample_theorem3_1_noneven`, `counterexample_theorem3_1_z_div_four`.
-/

public section

namespace Papers.arxiv_2505_07822

open Filter FunctionalEquation FunctionModular
open scoped ENNReal Topology

/-! ### Homogeneous Norm Stability under the Δ₂-Condition -/

section Corollaries

private lemma tau_sq_div_two_rpow_lt_one {τ r : ℝ} (hτ : 0 < τ) (hτ2 : 2 ≤ τ)
    (hr : Real.logb 2 (τ ^ 3 / 2) < r) : τ ^ 2 / (2 : ℝ) ^ r < 1 :=
  (div_lt_one (Real.rpow_pos_of_pos two_pos r)).mpr
    ((by nlinarith [sq_nonneg τ] : τ ^ 2 ≤ τ ^ 3 / 2).trans_lt
      (tau_cube_div_two_lt_two_rpow hτ hr))

private lemma two_lt_of_two_le_tau {τ r : ℝ} (hτ : 0 < τ) (hτ2 : 2 ≤ τ)
    (hr : Real.logb 2 (τ ^ 3 / 2) < r) : 2 < r := by
  have h4 : (2 : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ r := by
    calc (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      _ ≤ τ ^ 3 / 2 := by nlinarith [sq_nonneg τ]
      _ < (2 : ℝ) ^ r := tau_cube_div_two_lt_two_rpow hτ hr
  exact (Real.rpow_lt_rpow_left_iff one_lt_two).mp h4

private lemma tendsto_delta2_rpow_bound_zero (𝕜X : Type*) {X : Type*} [RCLike 𝕜X]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜X X] {τ r : ℝ} (hτ : 0 < τ) (hτ2 : 2 ≤ τ)
    (hr : Real.logb 2 (τ ^ 3 / 2) < r) (c d : ℝ) (x : X) :
    Filter.Tendsto
      (fun n : ℕ ↦ τ ^ (2 * n + 1) * (c * ‖((2⁻¹ : 𝕜X) ^ n) • x‖ ^ r / d)) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ τ ^ (2 * n + 1) * (c * ‖((2⁻¹ : 𝕜X) ^ n) • x‖ ^ r / d)) =
      (fun n : ℕ ↦ (τ ^ 2 / (2 : ℝ) ^ r) ^ n * (τ * c * ‖x‖ ^ r / d)) := by
    ext n; rw [norm_inv_two_pow_smul_rpow 𝕜X n x r, div_pow, inv_pow, pow_succ, pow_mul]
    ring
  rw [heq]
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (tau_sq_div_two_rpow_lt_one hτ hτ2 hr)).mul_const _

/-- Sharp Hyers–Ulam–Rassias stability of the three-variable quadratic functional equation in a
`ρ`-complete convex modular space satisfying `HasDelta2 τ` under the `r`-homogeneous norm majorant
`θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r)` for `Real.logb 2 (τ ^ 3 / 2) < r`, achieving the sharp error
bound `ENNReal.ofReal (θ * τ ^ 2 * ‖x‖ ^ r / (2 ^ (r + 1) - τ ^ 3))`. -/
theorem corollary3_1_sharp (𝕜X : Type*) {X 𝕜 Y : Type*} [RCLike 𝕜X] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] (hcomp : ρ.IsCompleteSpace) {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) {θ r : ℝ} (hθ : 0 < θ) (hr : Real.logb 2 (τ ^ 3 / 2) < r)
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z : X,
      ρ (threeVarQuadraticResidual φ x y z) ≤
        ENNReal.ofReal (θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r))) :
    ∃! h : X → Y, IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
      ∀ x : X, ρ (φ x - h x) ≤
        ENNReal.ofReal (θ * τ ^ 2 * ‖x‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 3)) := by
  have htau : 0 < τ := hΔ.pos
  have hden : 0 < (2 : ℝ) ^ (r + 1) - τ ^ 3 :=
    sub_pos.mpr (tau_cube_lt_two_rpow_add_one htau hr)
  rcases subsingleton_or_nontrivial ρ.space with hsub | hnt
  · have hφ0 : ∀ t : X, φ t = 0 := fun t ↦
      congrArg Subtype.val (Subsingleton.elim (⟨φ t, hφ_mem t⟩ : ρ.space) 0)
    refine ⟨0, ⟨(isQuadraticMap_iff _).2 fun _ _ ↦ by simp, fun _ ↦ ρ.space.zero_mem,
      fun x ↦ by simp [hφ0 x]⟩, fun h' ⟨_, hmem', _⟩ ↦ funext fun x ↦ ?_⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨h' x, hmem' x⟩ : ρ.space) 0)
  · have hτ2 : 2 ≤ τ := @hasDelta2_two_le_of_nontrivial _ _ _ _ _ ρ _ hnt τ hΔ
    have hr0 : 0 < r := by linarith [two_lt_of_two_le_tau htau hτ2 hr]
    let α : X → X → X → ℝ := fun a b c ↦ θ * (‖a‖ ^ r + ‖b‖ ^ r + ‖c‖ ^ r)
    have hα_nn : ∀ a b c : X, 0 ≤ α a b c := fun a b c ↦
      mul_nonneg hθ.le (add_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg a) r)
        (Real.rpow_nonneg (norm_nonneg b) r)) (Real.rpow_nonneg (norm_nonneg c) r))
    have hα_lim : ∀ x y z : X, Filter.Tendsto (fun n : ℕ ↦ τ ^ (2 * n) *
        α (((2⁻¹ : 𝕜X) ^ n) • x) (((2⁻¹ : 𝕜X) ^ n) • y) (((2⁻¹ : 𝕜X) ^ n) • z)) atTop (𝓝 0) :=
      fun x y z ↦ by
        have heq : (fun n : ℕ ↦ τ ^ (2 * n) *
            α (((2⁻¹ : 𝕜X) ^ n) • x) (((2⁻¹ : 𝕜X) ^ n) • y) (((2⁻¹ : 𝕜X) ^ n) • z)) =
            (fun n : ℕ ↦ (τ ^ 2 / (2 : ℝ) ^ r) ^ n * (θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r))) := by
          ext n; dsimp only [α]
          rw [norm_inv_two_pow_smul_rpow 𝕜X n x r, norm_inv_two_pow_smul_rpow 𝕜X n y r,
            norm_inv_two_pow_smul_rpow 𝕜X n z r, div_pow, inv_pow, pow_mul]
          field_simp [(Real.rpow_pos_of_pos two_pos r).ne']
        rw [heq]
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (tau_sq_div_two_rpow_lt_one htau hτ2 hr)).mul_const _
    obtain ⟨h, ⟨hq, hmem, hb, _⟩, _⟩ := theorem3_1_general 𝕜X hcomp hΔ hα_nn
      (summable_modularSeriesDelta2_rpow 𝕜X htau θ hr) hα_lim hφ_mem hφ_ineq
    have hb' : ∀ x : X, ρ (φ x - h x) ≤
        ENNReal.ofReal (θ * τ ^ 2 * ‖x‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 3)) := fun x ↦
      (hb x).trans_eq <| congrArg ENNReal.ofReal <| by
        rw [modularSeriesDelta2_rpow 𝕜X htau θ hr0 hr x]
        field_simp [htau.ne', hden.ne']
    refine ⟨h, ⟨hq, hmem, hb'⟩, fun h' ⟨hq', _, hb''⟩ ↦ ?_⟩
    exact isQuadraticMap_eq_of_delta2_bound 𝕜X hΔ
      (fun x ↦ θ * τ ^ 2 * ‖x‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 3))
      (tendsto_delta2_rpow_bound_zero 𝕜X htau hτ2 hr (θ * τ ^ 2) ((2 : ℝ) ^ (r + 1) - τ ^ 3))
      hq' hq hb'' hb'

/-- Hyers–Ulam–Rassias stability of the three-variable quadratic functional equation in a
`ρ`-complete convex modular space satisfying `HasDelta2 τ` under the `r`-homogeneous norm majorant
`θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r)` for `Real.logb 2 (τ ^ 3 / 2) < r`, with error bound
`ENNReal.ofReal (3 * θ * τ ^ 2 * ‖x‖ ^ r / (2 * (2 ^ (r + 1) - τ ^ 3)))`. -/
theorem corollary3_1 (𝕜X : Type*) {X 𝕜 Y : Type*} [RCLike 𝕜X] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] (hcomp : ρ.IsCompleteSpace) {τ : ℝ}
    (hΔ : ρ.HasDelta2 τ) {θ r : ℝ} (hθ : 0 < θ) (hr : Real.logb 2 (τ ^ 3 / 2) < r)
    {φ : X → Y} (hφ_mem : ∀ x : X, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z : X,
      ρ (threeVarQuadraticResidual φ x y z) ≤
        ENNReal.ofReal (θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r))) :
    ∃! h : X → Y, IsQuadraticMap h ∧ (∀ x : X, h x ∈ ρ.space) ∧
      ∀ x : X, ρ (φ x - h x) ≤
        ENNReal.ofReal (3 * θ * τ ^ 2 * ‖x‖ ^ r / (2 * ((2 : ℝ) ^ (r + 1) - τ ^ 3))) := by
  have htau : 0 < τ := hΔ.pos
  have hden : 0 < (2 : ℝ) ^ (r + 1) - τ ^ 3 :=
    sub_pos.mpr (tau_cube_lt_two_rpow_add_one htau hr)
  obtain ⟨h, ⟨hq, hmem, hb⟩, _⟩ := corollary3_1_sharp 𝕜X hcomp hΔ hθ hr hφ_mem hφ_ineq
  have hb' : ∀ x : X, ρ (φ x - h x) ≤
      ENNReal.ofReal (3 * θ * τ ^ 2 * ‖x‖ ^ r / (2 * ((2 : ℝ) ^ (r + 1) - τ ^ 3))) := fun x ↦ by
    refine (hb x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnn : 0 ≤ θ * τ ^ 2 * ‖x‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 3) :=
      div_nonneg (mul_nonneg (mul_nonneg hθ.le (sq_nonneg τ))
        (Real.rpow_nonneg (norm_nonneg x) r)) hden.le
    have heq : (3 / 2 : ℝ) * (θ * τ ^ 2 * ‖x‖ ^ r / ((2 : ℝ) ^ (r + 1) - τ ^ 3)) =
        3 * θ * τ ^ 2 * ‖x‖ ^ r / (2 * ((2 : ℝ) ^ (r + 1) - τ ^ 3)) := by
      field_simp [hden.ne']
    linarith
  refine ⟨h, ⟨hq, hmem, hb'⟩, fun h' ⟨hq', hmem', hb''⟩ ↦ ?_⟩
  rcases subsingleton_or_nontrivial ρ.space with hsub | hnt
  · exact funext fun x ↦ congrArg Subtype.val
      (Subsingleton.elim (⟨h' x, hmem' x⟩ : ρ.space) ⟨h x, hmem x⟩)
  · have hτ2 : 2 ≤ τ := @hasDelta2_two_le_of_nontrivial _ _ _ _ _ ρ _ hnt τ hΔ
    exact isQuadraticMap_eq_of_delta2_bound 𝕜X hΔ
      (fun x ↦ 3 * θ * τ ^ 2 * ‖x‖ ^ r / (2 * ((2 : ℝ) ^ (r + 1) - τ ^ 3)))
      (tendsto_delta2_rpow_bound_zero 𝕜X htau hτ2 hr (3 * θ * τ ^ 2)
        (2 * ((2 : ℝ) ^ (r + 1) - τ ^ 3))) hq' hq hb'' hb'

/-- Finite real-valued modular specialization of the `r`-homogeneous $\Delta_2$ stability
corollary via `IsRealConvexModular`. -/
theorem corollary3_1_real (𝕜X : Type*) {X 𝕜 Y : Type*} [RCLike 𝕜X] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜X X] [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ρ₀ : Y → ℝ} (hρ : IsRealConvexModular 𝕜 ρ₀) (hcomp : hρ.toFunctionModular.IsCompleteSpace)
    {τ : ℝ} (hτ : 0 < τ) (hΔ : ∀ u : Y, ρ₀ ((2 : 𝕜) • u) ≤ τ * ρ₀ u)
    {θ r : ℝ} (hθ : 0 < θ) (hr : Real.logb 2 (τ ^ 3 / 2) < r)
    {φ : X → Y} (hφ_ineq : ∀ x y z : X,
      ρ₀ (threeVarQuadraticResidual φ x y z) ≤ θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r)) :
    ∃! h : X → Y, IsQuadraticMap h ∧
      ∀ x : X, ρ₀ (φ x - h x) ≤
        3 * θ * τ ^ 2 * ‖x‖ ^ r / (2 * ((2 : ℝ) ^ (r + 1) - τ ^ 3)) := by
  have hΔ' : hρ.toFunctionModular.HasDelta2 τ := hρ.hasDelta2_toFunctionModular_iff.2 ⟨hτ, hΔ⟩
  have hden : 0 < (2 : ℝ) ^ (r + 1) - τ ^ 3 :=
    sub_pos.mpr (tau_cube_lt_two_rpow_add_one hτ hr)
  have hα_nn : ∀ x y z : X, 0 ≤ θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r) := fun x y z ↦
    mul_nonneg hθ.le (add_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg x) r)
      (Real.rpow_nonneg (norm_nonneg y) r)) (Real.rpow_nonneg (norm_nonneg z) r))
  have hbd_nn : ∀ x : X,
      0 ≤ 3 * θ * τ ^ 2 * ‖x‖ ^ r / (2 * ((2 : ℝ) ^ (r + 1) - τ ^ 3)) := fun x ↦
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg τ))
      (Real.rpow_nonneg (norm_nonneg x) r)) (by positivity)
  obtain ⟨h, ⟨hq, _, hb⟩, huniq⟩ := corollary3_1 𝕜X hcomp hΔ' hθ hr (fun _ ↦ by simp)
    fun x y z ↦ (hρ.toFunctionModular_le_ofReal_iff (hα_nn x y z)).2 (hφ_ineq x y z)
  refine ⟨h, ⟨hq, fun x ↦ (hρ.toFunctionModular_le_ofReal_iff (hbd_nn x)).1 (hb x)⟩, ?_⟩
  rintro h' ⟨hq', hb'⟩
  exact huniq h' ⟨hq', fun _ ↦ by simp,
    fun x ↦ (hρ.toFunctionModular_le_ofReal_iff (hbd_nn x)).2 (hb' x)⟩

end Corollaries

/-! ### Non-Homogeneous Mixed-Nakano Witness and Source-Discrepancy Counterexamples -/

section Witnesses

private lemma abs_threeVarQuadraticResidual_le_sum (f : ℝ → ℝ) (x y z : ℝ) :
    |threeVarQuadraticResidual f x y z| ≤
      |f (x + y - z)| + |f (x + z - y)| + |f (y + z - x)| + |f (x - y)| + |f (x - z)| +
        |f (z - y)| + |f x| + |f y| + |f z| := by
  rw [threeVarQuadraticResidual_apply]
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

private lemma rpow_nine_halves_sq {t : ℝ} (ht : 0 ≤ t) : (t ^ (9 / 2 : ℝ)) ^ 2 = t ^ 9 := by
  rw [← Real.rpow_natCast (t ^ (9 / 2 : ℝ)) 2, ← Real.rpow_mul ht,
    show (9 / 2 : ℝ) * (2 : ℕ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma max3_pow_le_sum (p : ℕ) (x y z : ℝ) :
    (max |x| (max |y| |z|)) ^ p ≤ |x| ^ p + |y| ^ p + |z| ^ p := by
  have hnn : ∀ t : ℝ, 0 ≤ |t| ^ p := fun t ↦ pow_nonneg (abs_nonneg t) p
  rcases max_choice |x| (max |y| |z|) with h | h
  · rw [h]; linarith [hnn y, hnn z]
  · rcases max_choice |y| |z| with h' | h' <;> rw [h, h'] <;> linarith [hnn x, hnn y, hnn z]

/-- Non-homogeneous intended-domain witness instantiating both `corollary3_1_sharp` and
`corollary3_1` on `mixedNakanoModular : FunctionModular ℝ (Fin 2 → ℝ)` (`τ = 8`,
`r = 9 > Real.logb 2 (8 ^ 3 / 2) = 8`): the map
`φ x := ![x ^ 2 + |x| ^ (9 / 2 : ℝ), x ^ 2 + |x| ^ 3]` is non-quadratic with genuinely nonzero
perturbations in both coordinates, satisfies the `r = 9` residual bound with `θ = 10 * 3 ^ 13`,
and has unique quadratic approximation `x ↦ ![x ^ 2, x ^ 2]` under both bounds. -/
theorem witness_corollary3_1_mixedNakano :
    let φ : ℝ → Fin 2 → ℝ := fun x ↦ ![x ^ 2 + |x| ^ (9 / 2 : ℝ), x ^ 2 + |x| ^ 3]
    let θ : ℝ := 10 * 3 ^ 13
    (¬ ∃ p : ℝ, ∀ (c : ℝ) (u : Fin 2 → ℝ),
      mixedNakanoModular (c • u) = ENNReal.ofReal (|c| ^ p) * mixedNakanoModular u) ∧
    (¬ IsQuadraticMap φ) ∧
    Real.logb 2 ((8 : ℝ) ^ 3 / 2) < 9 ∧
    (∀ x y z : ℝ, mixedNakanoModular (threeVarQuadraticResidual φ x y z) ≤
      ENNReal.ofReal (θ * (‖x‖ ^ (9 : ℝ) + ‖y‖ ^ (9 : ℝ) + ‖z‖ ^ (9 : ℝ)))) ∧
    (∃! h : ℝ → Fin 2 → ℝ, IsQuadraticMap h ∧ (∀ x : ℝ, h x ∈ mixedNakanoModular.space) ∧
      (∀ x : ℝ, mixedNakanoModular (φ x - h x) ≤
        ENNReal.ofReal (θ * 8 ^ 2 * ‖x‖ ^ (9 : ℝ) / ((2 : ℝ) ^ (9 + 1 : ℝ) - 8 ^ 3))) ∧
      h = fun x ↦ ![x ^ 2, x ^ 2]) ∧
    (∃! h : ℝ → Fin 2 → ℝ, IsQuadraticMap h ∧ (∀ x : ℝ, h x ∈ mixedNakanoModular.space) ∧
      (∀ x : ℝ, mixedNakanoModular (φ x - h x) ≤
        ENNReal.ofReal (3 * θ * 8 ^ 2 * ‖x‖ ^ (9 : ℝ) /
          (2 * ((2 : ℝ) ^ (9 + 1 : ℝ) - 8 ^ 3)))) ∧
      h = fun x ↦ ![x ^ 2, x ^ 2]) := by
  intro φ θ
  let q : ℝ → Fin 2 → ℝ := fun x ↦ ![x ^ 2, x ^ 2]
  have hnotq : ¬ IsQuadraticMap φ := fun hq ↦ by
    have h11 := congrFun ((isQuadraticMap_iff _).1 hq 1 1) 1
    simp only [φ, Pi.add_apply, two_nsmul, Matrix.cons_val_one, Matrix.cons_val_zero] at h11
    norm_num at h11
  have hlog : Real.logb 2 ((8 : ℝ) ^ 3 / 2) < 9 := by
    rw [show (8 : ℝ) ^ 3 / 2 = (2 : ℝ) ^ (8 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
    norm_num
  have hineq : ∀ x y z : ℝ, mixedNakanoModular (threeVarQuadraticResidual φ x y z) ≤
      ENNReal.ofReal (θ * (‖x‖ ^ (9 : ℝ) + ‖y‖ ^ (9 : ℝ) + ‖z‖ ^ (9 : ℝ))) := by
    intro x y z
    let ψ₀ : ℝ → ℝ := fun t ↦ |t| ^ (9 / 2 : ℝ)
    let ψ₁ : ℝ → ℝ := fun t ↦ |t| ^ 3
    have hsq : threeVarQuadraticResidual (fun t : ℝ ↦ t ^ 2) x y z = 0 :=
      (isThreeVarQuadratic_iff_residual_eq_zero _).1 isThreeVarQuadratic_sq_real x y z
    have h0 : (threeVarQuadraticResidual φ x y z) 0 = threeVarQuadraticResidual ψ₀ x y z := by
      simp only [threeVarQuadraticResidual_apply, φ, ψ₀, Pi.sub_apply, Pi.add_apply,
        Matrix.cons_val_zero] at hsq ⊢; linarith
    have h1 : (threeVarQuadraticResidual φ x y z) 1 = threeVarQuadraticResidual ψ₁ x y z := by
      simp only [threeVarQuadraticResidual_apply, φ, ψ₁, Pi.sub_apply, Pi.add_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hsq ⊢; linarith
    let M : ℝ := max |x| (max |y| |z|)
    have hxM : |x| ≤ M := le_max_left _ _
    have hyM : |y| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hzM : |z| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hM0 : 0 ≤ M := (abs_nonneg x).trans hxM
    have h9 : ∀ a b c : ℝ, |a| ≤ M → |b| ≤ M → |c| ≤ M → |a + b - c| ≤ 3 * M :=
      fun a b c ha hb hc ↦ (abs_sub_le (a + b) 0 c).trans (by
        simp only [sub_zero, zero_sub, abs_neg]; linarith [abs_add_le a b, abs_nonneg a])
    have h2 : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |a - b| ≤ 3 * M := fun a b ha hb ↦
      (abs_sub_le a 0 b).trans (by
        simp only [sub_zero, zero_sub, abs_neg]; linarith [abs_nonneg a])
    have ht0 : ∀ t : ℝ, |t| ≤ 3 * M → |ψ₀ t| ≤ (3 * M) ^ (9 / 2 : ℝ) := fun t ht ↦ by
      dsimp only [ψ₀]; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
      exact Real.rpow_le_rpow (abs_nonneg t) ht (by norm_num)
    have ht1 : ∀ t : ℝ, |t| ≤ 3 * M → |ψ₁ t| ≤ 27 * M ^ 3 := fun t ht ↦ by
      dsimp only [ψ₁]; rw [abs_of_nonneg (pow_nonneg (abs_nonneg t) 3)]
      exact (pow_le_pow_left₀ (abs_nonneg t) ht 3).trans_eq (by ring)
    have hr0_le : |threeVarQuadraticResidual ψ₀ x y z| ≤ 9 * (3 * M) ^ (9 / 2 : ℝ) := by
      linarith [abs_threeVarQuadraticResidual_le_sum ψ₀ x y z,
        ht0 _ (h9 x y z hxM hyM hzM), ht0 _ (h9 x z y hxM hzM hyM),
        ht0 _ (h9 y z x hyM hzM hxM), ht0 _ (h2 x y hxM hyM), ht0 _ (h2 x z hxM hzM),
        ht0 _ (h2 z y hzM hyM), ht0 _ (by linarith : |x| ≤ 3 * M),
        ht0 _ (by linarith : |y| ≤ 3 * M), ht0 _ (by linarith : |z| ≤ 3 * M)]
    have hr1_le : |threeVarQuadraticResidual ψ₁ x y z| ≤ 243 * M ^ 3 := by
      linarith [abs_threeVarQuadraticResidual_le_sum ψ₁ x y z,
        ht1 _ (h9 x y z hxM hyM hzM), ht1 _ (h9 x z y hxM hzM hyM),
        ht1 _ (h9 y z x hyM hzM hxM), ht1 _ (h2 x y hxM hyM), ht1 _ (h2 x z hxM hzM),
        ht1 _ (h2 z y hzM hyM), ht1 _ (by linarith : |x| ≤ 3 * M),
        ht1 _ (by linarith : |y| ≤ 3 * M), ht1 _ (by linarith : |z| ≤ 3 * M)]
    have hsq0 : |threeVarQuadraticResidual ψ₀ x y z| ^ 2 ≤ 3 ^ 13 * M ^ 9 := by
      calc |threeVarQuadraticResidual ψ₀ x y z| ^ 2
          ≤ (9 * (3 * M) ^ (9 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr0_le 2
        _ = 81 * ((3 * M) ^ (9 / 2 : ℝ)) ^ 2 := by ring
        _ = 81 * (3 * M) ^ 9 := by rw [rpow_nine_halves_sq (by positivity)]
        _ = 3 ^ 13 * M ^ 9 := by ring
    have hcb1 : |threeVarQuadraticResidual ψ₁ x y z| ^ 3 ≤ 9 * 3 ^ 13 * M ^ 9 :=
      (pow_le_pow_left₀ (abs_nonneg _) hr1_le 3).trans_eq (by ring)
    rw [mixedNakanoModular_apply, h0, h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM9 : M ^ 9 ≤ ‖x‖ ^ (9 : ℝ) + ‖y‖ ^ (9 : ℝ) + ‖z‖ ^ (9 : ℝ) := by
      simpa only [Real.norm_eq_abs, ← Real.rpow_natCast, Nat.cast_ofNat] using
        max3_pow_le_sum 9 x y z
    dsimp only [θ]; linarith
  have hq_quad : IsQuadraticMap q := (isQuadraticMap_iff _).2 fun x y ↦ by
    ext i; fin_cases i <;> simp [q] <;> ring
  have hq_sharp : ∀ x : ℝ, mixedNakanoModular (φ x - q x) ≤
      ENNReal.ofReal (θ * 8 ^ 2 * ‖x‖ ^ (9 : ℝ) / ((2 : ℝ) ^ (9 + 1 : ℝ) - 8 ^ 3)) := fun x ↦ by
    have h0 : (φ x - q x) 0 = |x| ^ (9 / 2 : ℝ) := by simp [φ, q]
    have h1 : (φ x - q x) 1 = |x| ^ 3 := by simp [φ, q]
    rw [mixedNakanoModular_apply, h0, h1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), rpow_nine_halves_sq (abs_nonneg x),
      abs_of_nonneg (pow_nonneg (abs_nonneg x) 3), ← pow_mul, show 3 * 3 = 9 from rfl,
      ← Real.norm_eq_abs, ← Real.rpow_natCast ‖x‖ 9, Nat.cast_ofNat,
      show (9 + 1 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnn : 0 ≤ ‖x‖ ^ (9 : ℝ) := Real.rpow_nonneg (norm_nonneg x) 9
    dsimp only [θ]; linarith
  have hq_lit : ∀ x : ℝ, mixedNakanoModular (φ x - q x) ≤
      ENNReal.ofReal (3 * θ * 8 ^ 2 * ‖x‖ ^ (9 : ℝ) /
        (2 * ((2 : ℝ) ^ (9 + 1 : ℝ) - 8 ^ 3))) := fun x ↦
    (hq_sharp x).trans <| ENNReal.ofReal_le_ofReal <| by
      rw [show (9 + 1 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hnn : 0 ≤ ‖x‖ ^ (9 : ℝ) := Real.rpow_nonneg (norm_nonneg x) 9
      dsimp only [θ]; linarith
  obtain ⟨hs, _, huniq_s⟩ := corollary3_1_sharp ℝ isCompleteSpace_mixedNakanoModular
    hasDelta2_mixedNakanoModular (by positivity : 0 < θ) hlog (fun _ ↦ by simp) hineq
  obtain ⟨hl, _, huniq_l⟩ := corollary3_1 ℝ isCompleteSpace_mixedNakanoModular
    hasDelta2_mixedNakanoModular (by positivity : 0 < θ) hlog (fun _ ↦ by simp) hineq
  have heq_s : hs = q := (huniq_s q ⟨hq_quad, fun _ ↦ by simp, hq_sharp⟩).symm
  have heq_l : hl = q := (huniq_l q ⟨hq_quad, fun _ ↦ by simp, hq_lit⟩).symm
  refine ⟨not_homogeneous_mixedNakanoModular, hnotq, hlog, hineq,
    ⟨q, ⟨hq_quad, fun _ ↦ by simp, hq_sharp, rfl⟩,
      fun h' ⟨hq', hm', hb', _⟩ ↦ (huniq_s h' ⟨hq', hm', hb'⟩).trans heq_s⟩,
    ⟨q, ⟨hq_quad, fun _ ↦ by simp, hq_lit, rfl⟩,
      fun h' ⟨hq', hm', hb', _⟩ ↦ (huniq_l h' ⟨hq', hm', hb'⟩).trans heq_l⟩⟩

private lemma eventually_inv_two_pow_smul_eq_zero {φ : ℝ → ℝ} (h0 : φ 0 = 0) {c : ℝ}
    (hc : 0 < c) (hval : ∀ r : ℝ, |r| < c → φ r = 0) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, φ (((2⁻¹ : ℝ) ^ n) • t) = 0 := by
  by_cases ht : t = 0
  · exact Filter.Eventually.of_forall fun n ↦ by simp [ht, h0]
  · obtain ⟨N, hN⟩ := exists_nat_gt (|t| / c)
    refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hval _ ?_⟩
    have hN2 : (N : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast (by omega : N < n).trans_le (Nat.lt_two_pow_self (n := n)).le
    have hlt : |t| < (2 : ℝ) ^ n * c := (div_lt_iff₀ hc).mp (hN.trans hN2)
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (by positivity), inv_pow,
      inv_mul_lt_iff₀ (by positivity)]
    linarith

private lemma counterexample_norm_base {φ : ℝ → ℝ} (h0 : φ 0 = 0) {c : ℝ} (hc : 0 < c)
    (hval : ∀ r : ℝ, |r| < c → φ r = 0) :
    let α : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ ‖threeVarQuadraticResidual φ x y z‖
    (∀ x y z : ℝ, Summable fun j : ℕ ↦ ((2 : ℝ) ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : ℝ) ^ (j + 1)) • x) (((2⁻¹ : ℝ) ^ (j + 1)) • y) (((2⁻¹ : ℝ) ^ (j + 1)) • z)) ∧
    (∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
      α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) (((2⁻¹ : ℝ) ^ n) • z)) atTop (𝓝 0)) ∧
    ∃! h : ℝ → ℝ, IsQuadraticMap h ∧ (∀ x : ℝ, h x ∈ (normModular ℝ ℝ).space) ∧
      (∀ x : ℝ, normModular ℝ ℝ (φ x - h x) ≤
        ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α x 0 x)) ∧ h = 0 := by
  intro α
  have hφ_ev := eventually_inv_two_pow_smul_eq_zero h0 hc hval
  have hα_ev : ∀ x y z : ℝ, ∀ᶠ n : ℕ in atTop,
      α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) (((2⁻¹ : ℝ) ^ n) • z) = 0 := fun x y z ↦ by
    filter_upwards [hφ_ev (x + y - z), hφ_ev (x + z - y), hφ_ev (y + z - x), hφ_ev (x - y),
      hφ_ev (x - z), hφ_ev (z - y), hφ_ev x, hφ_ev y, hφ_ev z] with
      n h1 h2 h3 h4 h5 h6 h7 h8 h9
    dsimp only [α]; rw [threeVarQuadraticResidual_apply]
    simp only [smul_add, smul_sub] at h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; simp
  have hα_sum : ∀ x y z : ℝ, Summable fun j : ℕ ↦ ((2 : ℝ) ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : ℝ) ^ (j + 1)) • x) (((2⁻¹ : ℝ) ^ (j + 1)) • y)
        (((2⁻¹ : ℝ) ^ (j + 1)) • z) := fun x y z ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hα_ev x y z)
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    have hjN : N ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    rw [hN (j + 1) (by omega), mul_zero]
  have hα_lim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
      α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) (((2⁻¹ : ℝ) ^ n) • z)) atTop (𝓝 0) :=
    fun x y z ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hα_ev x y z)
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by rw [hN n hn, mul_zero]
  obtain ⟨h, ⟨hq, hmem, hb, htend⟩, huniq⟩ := theorem3_1_general ℝ
    (isCompleteSpace_normModular ℝ ℝ) (hasDelta2_normModular ℝ ℝ) (fun _ _ _ ↦ norm_nonneg _)
    hα_sum hα_lim (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [normModular_apply])
  have hh0 : h = 0 := by
    funext x; obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ_ev x)
    have ht0 : (normModular ℝ ℝ).Tendsto
        (fun n : ℕ ↦ (4 : ℝ) ^ n • φ (((2⁻¹ : ℝ) ^ n) • x)) atTop (0 : ℝ) :=
      (tendsto_normModular_iff ℝ ℝ).2 <| tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
        rw [hN n hn, smul_zero]
    exact (normModular ℝ ℝ).tendsto_unique (htend x) ht0
  exact ⟨hα_sum, hα_lim, h, ⟨hq, hmem, hb, hh0⟩, fun h' ⟨hq', _, hb', _⟩ ↦ huniq h' hq' hb'⟩

/-- Discrepancy counterexample refuting the diagonal `(x, x, x)` series bound on `normModular ℝ ℝ`
(`τ = 2`): the even map `φ x := if |x| = 1 then 1 else 0` (`φ 0 = 0`) and
`α x y z := ‖threeVarQuadraticResidual φ x y z‖` (`α 0 0 0 = 0`) satisfy all hypotheses with
unique `(x, 0, x)` quadratic approximation `h = 0`, yet `h` violates the `(1, 1, 1)` bound and no
quadratic map `Q : ℝ → ℝ` satisfies the `(x, x, x)` bound for all `x`. -/
theorem counterexample_theorem3_1_diagonal :
    let φ : ℝ → ℝ := fun x ↦ if |x| = 1 then 1 else 0
    let α : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ ‖threeVarQuadraticResidual φ x y z‖
    φ 0 = 0 ∧ (∀ x : ℝ, φ (-x) = φ x) ∧ α 0 0 0 = 0 ∧ (∀ x y z : ℝ, 0 ≤ α x y z) ∧
    (∀ x y z : ℝ, Summable fun j : ℕ ↦ ((2 : ℝ) ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : ℝ) ^ (j + 1)) • x) (((2⁻¹ : ℝ) ^ (j + 1)) • y) (((2⁻¹ : ℝ) ^ (j + 1)) • z)) ∧
    (∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
      α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) (((2⁻¹ : ℝ) ^ n) • z)) atTop (𝓝 0)) ∧
    (∀ x y z : ℝ, normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤
      ENNReal.ofReal (α x y z)) ∧
    (∃! h : ℝ → ℝ, IsQuadraticMap h ∧ (∀ x : ℝ, h x ∈ (normModular ℝ ℝ).space) ∧
      (∀ x : ℝ, normModular ℝ ℝ (φ x - h x) ≤
        ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α x 0 x)) ∧
      h = 0 ∧ ¬ (normModular ℝ ℝ (φ 1 - h 1) ≤
        ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α 1 1 1))) ∧
    ¬ ∃ Q : ℝ → ℝ, IsQuadraticMap Q ∧ ∀ x : ℝ, normModular ℝ ℝ (φ x - Q x) ≤
      ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α x x x) := by
  intro φ α
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hval : ∀ r : ℝ, |r| < 1 → φ r = 0 := fun r hr ↦ by simp only [φ, hr.ne, ↓reduceIte]
  obtain ⟨hα_sum, hα_lim, h, ⟨hq, hmem, hb, hh0⟩, huniq⟩ :=
    counterexample_norm_base hφ0 one_pos hval
  have hα_diag : ∀ a : ℝ, α a a a = 0 := fun a ↦ by
    dsimp only [α]; rw [threeVarQuadraticResidual_apply]
    simp only [add_sub_cancel_right, sub_self, hφ0]
    rw [show φ a + φ a + φ a - 0 - 0 - 0 - φ a - φ a - φ a = 0 by ring, norm_zero]
  have hser0 : ∀ x : ℝ, modularSeriesDelta2 ℝ 2 α x x x = 0 := fun x ↦ by
    rw [modularSeriesDelta2_apply]; simp_rw [hα_diag, mul_zero, tsum_zero]
  have hfail : ¬ (normModular ℝ ℝ (φ 1 - h 1) ≤
      ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α 1 1 1)) := by
    rw [hh0, hser0 1, normModular_apply]; norm_num [φ]
  have hnoQ : ¬ ∃ Q : ℝ → ℝ, IsQuadraticMap Q ∧ ∀ x : ℝ, normModular ℝ ℝ (φ x - Q x) ≤
      ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α x x x) := by
    rintro ⟨Q, hQq, hQb⟩
    have hQeq : Q = φ := funext fun x ↦ by
      have hx := hQb x; rw [hser0 x, mul_zero, ENNReal.ofReal_zero] at hx
      exact (sub_eq_zero.1
        (((normModular ℝ ℝ).map_eq_zero_iff _).1 (nonpos_iff_eq_zero.1 hx))).symm
    have h11 := (isQuadraticMap_iff _).1 (hQeq ▸ hQq) 1 1
    norm_num [φ] at h11
  refine ⟨hφ0, fun x ↦ by simp [φ], by simp [α, hφ0],
    fun _ _ _ ↦ norm_nonneg _, hα_sum, hα_lim, fun _ _ _ ↦ by rw [normModular_apply],
    ⟨h, ⟨hq, hmem, hb, hh0, hfail⟩, fun h' ⟨hq', hmem', hb', hh0', _⟩ ↦
      huniq h' ⟨hq', hmem', hb', hh0'⟩⟩, hnoQ⟩

/-- Discrepancy counterexample refuting the `(x, x, 0)` series bound without evenness on
`normModular ℝ ℝ` (`τ = 2`): the non-even map
`φ x := if x = 1 then 1 else if x = -1 / 2 then 1 else 0` (`φ 0 = 0`) and
`α x y z := ‖threeVarQuadraticResidual φ x y z‖` (`α 0 0 0 = 0`) satisfy all hypotheses with
unique `(x, 0, x)` quadratic approximation `h = 0`, yet `h` violates the `(1, 1, 0)` bound and no
quadratic map `Q : ℝ → ℝ` satisfies the `(x, x, 0)` bound for all `x`. -/
theorem counterexample_theorem3_1_noneven :
    let φ : ℝ → ℝ := fun x ↦ if x = 1 then 1 else if x = -1 / 2 then 1 else 0
    let α : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ ‖threeVarQuadraticResidual φ x y z‖
    φ 0 = 0 ∧ (¬ ∀ x : ℝ, φ (-x) = φ x) ∧ α 0 0 0 = 0 ∧ (∀ x y z : ℝ, 0 ≤ α x y z) ∧
    (∀ x y z : ℝ, Summable fun j : ℕ ↦ ((2 : ℝ) ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : ℝ) ^ (j + 1)) • x) (((2⁻¹ : ℝ) ^ (j + 1)) • y) (((2⁻¹ : ℝ) ^ (j + 1)) • z)) ∧
    (∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
      α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) (((2⁻¹ : ℝ) ^ n) • z)) atTop (𝓝 0)) ∧
    (∀ x y z : ℝ, normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤
      ENNReal.ofReal (α x y z)) ∧
    (∃! h : ℝ → ℝ, IsQuadraticMap h ∧ (∀ x : ℝ, h x ∈ (normModular ℝ ℝ).space) ∧
      (∀ x : ℝ, normModular ℝ ℝ (φ x - h x) ≤
        ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α x 0 x)) ∧
      h = 0 ∧ ¬ (normModular ℝ ℝ (φ 1 - h 1) ≤
        ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α 1 1 0))) ∧
    ¬ ∃ Q : ℝ → ℝ, IsQuadraticMap Q ∧ ∀ x : ℝ, normModular ℝ ℝ (φ x - Q x) ≤
      ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α x x 0) := by
  intro φ α
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  have hnot_even : ¬ ∀ x : ℝ, φ (-x) = φ x := fun hev ↦ by
    have h1 := hev 1; norm_num [φ] at h1
  have hval : ∀ r : ℝ, |r| < 1 / 2 → φ r = 0 := fun r hr ↦ by
    have h1 : r ≠ 1 := fun h ↦ by linarith [h ▸ hr, show |(1 : ℝ)| = 1 by norm_num]
    have h2 : r ≠ -1 / 2 := fun h ↦ by linarith [h ▸ hr, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    simp only [φ, h1, ↓reduceIte, h2]
  have hmid : ∀ t : ℝ, -1 / 4 ≤ t → t ≤ 1 / 2 → φ t = 0 := fun t hlo hhi ↦ by
    have h1 : t ≠ 1 := by linarith
    have h2 : t ≠ -1 / 2 := by linarith
    simp only [φ, h1, ↓reduceIte, h2]
  obtain ⟨hα_sum, hα_lim, h, ⟨hq, hmem, hb, hh0⟩, huniq⟩ :=
    counterexample_norm_base hφ0 (by norm_num : (0 : ℝ) < 1 / 2) hval
  have hα_small : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 4 → α r r 0 = 0 := fun r hr0 hr4 ↦ by
    dsimp only [α]; rw [threeVarQuadraticResidual_self_self_zero]
    have h2 : φ (2 • r) = 0 := hmid _ (by rw [nsmul_eq_mul]; linarith)
      (by rw [nsmul_eq_mul]; linarith)
    have h1 : φ r = 0 := hmid _ (by linarith) (by linarith)
    have hn : φ (-r) = 0 := hmid _ (by linarith) (by linarith)
    rw [h2, h1, hn]; simp
  have hpow_le : ∀ k : ℕ, (2⁻¹ : ℝ) ^ (k + 2) ≤ 1 / 4 := fun k ↦
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ k + 2)).trans_eq
      (by norm_num)
  have hser_1 : modularSeriesDelta2 ℝ 2 α 1 1 0 = 0 := by
    rw [modularSeriesDelta2_apply]
    have hj0 : ∀ j : ℕ, α (((2⁻¹ : ℝ) ^ (j + 1)) • 1) (((2⁻¹ : ℝ) ^ (j + 1)) • 1)
        (((2⁻¹ : ℝ) ^ (j + 1)) • 0) = 0 := fun j ↦ by
      rw [smul_zero]
      rcases j with _ | j
      · dsimp only [α]; rw [threeVarQuadraticResidual_self_self_zero]; norm_num [φ]
      · rw [smul_eq_mul, mul_one]; exact hα_small _ (by positivity) (hpow_le j)
    simp_rw [hj0, mul_zero, tsum_zero]
  have hser_half : modularSeriesDelta2 ℝ 2 α (1 / 2) (1 / 2) 0 = 0 := by
    rw [modularSeriesDelta2_apply]
    have hj0 : ∀ j : ℕ, α (((2⁻¹ : ℝ) ^ (j + 1)) • (1 / 2)) (((2⁻¹ : ℝ) ^ (j + 1)) • (1 / 2))
        (((2⁻¹ : ℝ) ^ (j + 1)) • 0) = 0 := fun j ↦ by
      rw [smul_zero, smul_eq_mul, show (1 / 2 : ℝ) = (2⁻¹ : ℝ) by norm_num, ← pow_succ]
      exact hα_small _ (by positivity) (hpow_le j)
    simp_rw [hj0, mul_zero, tsum_zero]
  have hfail : ¬ (normModular ℝ ℝ (φ 1 - h 1) ≤
      ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α 1 1 0)) := by
    rw [hh0, hser_1, normModular_apply]; norm_num [φ]
  have hnoQ : ¬ ∃ Q : ℝ → ℝ, IsQuadraticMap Q ∧ ∀ x : ℝ, normModular ℝ ℝ (φ x - Q x) ≤
      ENNReal.ofReal ((1 / (2 * 2)) * modularSeriesDelta2 ℝ 2 α x x 0) := by
    rintro ⟨Q, hQq, hQb⟩
    have hQ1 : Q 1 = 1 := by
      have hx := hQb 1; rw [hser_1, mul_zero, ENNReal.ofReal_zero] at hx
      have heq := sub_eq_zero.1 (((normModular ℝ ℝ).map_eq_zero_iff _).1 (nonpos_iff_eq_zero.1 hx))
      norm_num [φ] at heq; linarith
    have hQhalf : Q (1 / 2) = 0 := by
      have hx := hQb (1 / 2); rw [hser_half, mul_zero, ENNReal.ofReal_zero] at hx
      have heq := sub_eq_zero.1 (((normModular ℝ ℝ).map_eq_zero_iff _).1 (nonpos_iff_eq_zero.1 hx))
      norm_num [φ] at heq; linarith
    have hscale := hQq.map_nsmul 2 (1 / 2)
    norm_num [nsmul_eq_mul, hQ1, hQhalf] at hscale
  refine ⟨hφ0, hnot_even, by simp [α, hφ0], fun _ _ _ ↦ norm_nonneg _, hα_sum, hα_lim,
    fun _ _ _ ↦ by rw [normModular_apply],
    ⟨h, ⟨hq, hmem, hb, hh0, hfail⟩, fun h' ⟨hq', hmem', hb', hh0', _⟩ ↦
      huniq h' ⟨hq', hmem', hb', hh0'⟩⟩, hnoQ⟩

/-- Discrepancy counterexample for the fixed exponent `z / 2 ^ 2` in Eq. (3.2) on
`normModular ℝ ℝ` (`τ = 2`): `φ x := |x| ^ 3` and
`α x y z := 243 * (‖x‖ ^ 3 + ‖y‖ ^ 3 + ‖z‖ ^ 3)` satisfy `φ 0 = 0`, `α 0 0 0 = 0`, nonnegativity,
dyadic series summability, the residual bound, and the dyadic `z / 2 ^ n` limit, yet violate the
literal fixed-`2 ^ 2` limit `(2 : ℝ) ^ (2 * n) * α (2⁻ⁿ • 0) (2⁻ⁿ • 0) (2⁻² • 1) → 0`. -/
theorem counterexample_theorem3_1_z_div_four :
    let φ : ℝ → ℝ := fun x ↦ |x| ^ 3
    let α : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ 243 * (‖x‖ ^ (3 : ℝ) + ‖y‖ ^ (3 : ℝ) + ‖z‖ ^ (3 : ℝ))
    φ 0 = 0 ∧ α 0 0 0 = 0 ∧ (∀ x y z : ℝ, 0 ≤ α x y z) ∧
    (∀ x y z : ℝ, normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤
      ENNReal.ofReal (α x y z)) ∧
    (∀ x y z : ℝ, Summable fun j : ℕ ↦ ((2 : ℝ) ^ 3 / 2) ^ (j + 1) *
      α (((2⁻¹ : ℝ) ^ (j + 1)) • x) (((2⁻¹ : ℝ) ^ (j + 1)) • y) (((2⁻¹ : ℝ) ^ (j + 1)) • z)) ∧
    (∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
      α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) (((2⁻¹ : ℝ) ^ n) • z)) atTop (𝓝 0)) ∧
    ¬ Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
      α (((2⁻¹ : ℝ) ^ n) • (0 : ℝ)) (((2⁻¹ : ℝ) ^ n) • (0 : ℝ)) (((2⁻¹ : ℝ) ^ 2) • (1 : ℝ)))
      atTop (𝓝 0) := by
  intro φ α
  have hlog : Real.logb 2 ((2 : ℝ) ^ 3 / 2) < 3 := by
    rw [show (2 : ℝ) ^ 3 / 2 = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
    norm_num
  have hsum := summable_modularSeriesDelta2_rpow ℝ (X := ℝ) two_pos 243 hlog
  have hlim : ∀ x y z : ℝ, Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
      α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) (((2⁻¹ : ℝ) ^ n) • z)) atTop (𝓝 0) :=
    fun x y z ↦ by
      have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
          α (((2⁻¹ : ℝ) ^ n) • x) (((2⁻¹ : ℝ) ^ n) • y) (((2⁻¹ : ℝ) ^ n) • z)) =
          (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n *
            (243 * (‖x‖ ^ (3 : ℝ) + ‖y‖ ^ (3 : ℝ) + ‖z‖ ^ (3 : ℝ)))) :=
        funext fun n ↦ by
          have hp : (2 : ℝ) ^ (2 * n) * (((2 : ℝ) ^ (3 : ℝ))⁻¹) ^ n = (1 / 2 : ℝ) ^ n := by
            rw [pow_mul, ← mul_pow]; norm_num
          dsimp only [α]
          rw [norm_inv_two_pow_smul_rpow ℝ n x 3, norm_inv_two_pow_smul_rpow ℝ n y 3,
            norm_inv_two_pow_smul_rpow ℝ n z 3]
          calc (2 : ℝ) ^ (2 * n) * (243 * ((((2 : ℝ) ^ (3 : ℝ))⁻¹) ^ n * ‖x‖ ^ (3 : ℝ) +
                (((2 : ℝ) ^ (3 : ℝ))⁻¹) ^ n * ‖y‖ ^ (3 : ℝ) +
                (((2 : ℝ) ^ (3 : ℝ))⁻¹) ^ n * ‖z‖ ^ (3 : ℝ)))
              = ((2 : ℝ) ^ (2 * n) * (((2 : ℝ) ^ (3 : ℝ))⁻¹) ^ n) *
                  (243 * (‖x‖ ^ (3 : ℝ) + ‖y‖ ^ (3 : ℝ) + ‖z‖ ^ (3 : ℝ))) := by ring
            _ = (1 / 2 : ℝ) ^ n *
                  (243 * (‖x‖ ^ (3 : ℝ) + ‖y‖ ^ (3 : ℝ) + ‖z‖ ^ (3 : ℝ))) := by rw [hp]
      rw [heq]
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const _
  have hineq : ∀ x y z : ℝ, normModular ℝ ℝ (threeVarQuadraticResidual φ x y z) ≤
      ENNReal.ofReal (α x y z) := fun x y z ↦ by
    rw [normModular_apply, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    let M : ℝ := max |x| (max |y| |z|)
    have hxM : |x| ≤ M := le_max_left _ _
    have hyM : |y| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hzM : |z| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hM0 : 0 ≤ M := (abs_nonneg x).trans hxM
    have h9 : ∀ a b c : ℝ, |a| ≤ M → |b| ≤ M → |c| ≤ M → |a + b - c| ≤ 3 * M :=
      fun a b c ha hb hc ↦ (abs_sub_le (a + b) 0 c).trans (by
        simp only [sub_zero, zero_sub, abs_neg]; linarith [abs_add_le a b, abs_nonneg a])
    have h2 : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |a - b| ≤ 3 * M := fun a b ha hb ↦
      (abs_sub_le a 0 b).trans (by simp only [sub_zero, zero_sub, abs_neg]; linarith [abs_nonneg a])
    have ht : ∀ t : ℝ, |t| ≤ 3 * M → |φ t| ≤ 27 * M ^ 3 := fun t ht ↦ by
      dsimp only [φ]; rw [abs_of_nonneg (pow_nonneg (abs_nonneg t) 3)]
      exact (pow_le_pow_left₀ (abs_nonneg t) ht 3).trans_eq (by ring)
    have hr_le : |threeVarQuadraticResidual φ x y z| ≤ 243 * M ^ 3 := by
      linarith [abs_threeVarQuadraticResidual_le_sum φ x y z,
        ht _ (h9 x y z hxM hyM hzM), ht _ (h9 x z y hxM hzM hyM),
        ht _ (h9 y z x hyM hzM hxM), ht _ (h2 x y hxM hyM), ht _ (h2 x z hxM hzM),
        ht _ (h2 z y hzM hyM), ht _ (by linarith : |x| ≤ 3 * M),
        ht _ (by linarith : |y| ≤ 3 * M), ht _ (by linarith : |z| ≤ 3 * M)]
    have hM3 : M ^ 3 ≤ ‖x‖ ^ (3 : ℝ) + ‖y‖ ^ (3 : ℝ) + ‖z‖ ^ (3 : ℝ) := by
      simpa only [Real.norm_eq_abs, ← Real.rpow_natCast, Nat.cast_ofNat] using
        max3_pow_le_sum 3 x y z
    dsimp only [α]; linarith
  have hnot_lim : ¬ Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n) *
      α (((2⁻¹ : ℝ) ^ n) • (0 : ℝ)) (((2⁻¹ : ℝ) ^ n) • (0 : ℝ)) (((2⁻¹ : ℝ) ^ 2) • (1 : ℝ)))
      atTop (𝓝 0) := fun ht ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds one_pos))
    have hge : 1 ≤ (2 : ℝ) ^ (2 * N) *
        α (((2⁻¹ : ℝ) ^ N) • (0 : ℝ)) (((2⁻¹ : ℝ) ^ N) • (0 : ℝ))
          (((2⁻¹ : ℝ) ^ 2) • (1 : ℝ)) := by
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * N) := one_le_pow₀ (by norm_num)
      have ha : α (((2⁻¹ : ℝ) ^ N) • (0 : ℝ)) (((2⁻¹ : ℝ) ^ N) • (0 : ℝ))
          (((2⁻¹ : ℝ) ^ 2) • (1 : ℝ)) = 243 / 64 := by
        dsimp only [α]; rw [smul_zero, norm_zero, smul_eq_mul, mul_one, Real.norm_eq_abs]
        norm_num
      rw [ha]; nlinarith
    linarith [Set.mem_Iio.mp (hN N le_rfl)]
  exact ⟨by norm_num [φ], by norm_num [α],
    fun x y z ↦ mul_nonneg (by norm_num) (add_nonneg (add_nonneg
      (Real.rpow_nonneg (norm_nonneg x) 3) (Real.rpow_nonneg (norm_nonneg y) 3))
      (Real.rpow_nonneg (norm_nonneg z) 3)),
    hineq, hsum, hlim, hnot_lim⟩

/-- Discrepancy counterexample for the display typos `\phi(x+z-z)` and `\|z\|^r + \|y\|^r + \|z\|^r`
in Corollary 3.2: on `normModular ℝ ℝ` (`τ = 2`) with `r = 3 > Real.logb 2 (2 ^ 3 / 2)`
and `θ = 1`, the exact quadratic map `φ x := x ^ 2` satisfies `threeVarQuadraticResidual φ = 0`
identically yet violates the literal printed inequality at `(x, y, z) = (1, 1, 0)`. -/
theorem counterexample_corollary3_1_printed_lhs :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    IsQuadraticMap φ ∧ (∀ x y z : ℝ, threeVarQuadraticResidual φ x y z = 0) ∧
    Real.logb 2 ((2 : ℝ) ^ 3 / 2) < 3 ∧
    ¬ (normModular ℝ ℝ (φ ((1 : ℝ) + 0 - 0) + φ (1 + 0 - 1) + φ (1 + 0 - 1) -
        φ (1 - 1) - φ (1 - 0) - φ (0 - 1) - φ 1 - φ 1 - φ 0) ≤
      ENNReal.ofReal
        (1 * (‖(0 : ℝ)‖ ^ (3 : ℝ) + ‖(1 : ℝ)‖ ^ (3 : ℝ) + ‖(0 : ℝ)‖ ^ (3 : ℝ)))) := by
  intro φ
  have hlog : Real.logb 2 ((2 : ℝ) ^ 3 / 2) < 3 := by
    rw [show (2 : ℝ) ^ 3 / 2 = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
    norm_num
  refine ⟨isQuadraticMap_sq_real, (isThreeVarQuadratic_iff_residual_eq_zero _).1
    isThreeVarQuadratic_sq_real, hlog, ?_⟩
  rw [normModular_apply]; norm_num [φ]

end Witnesses

end Papers.arxiv_2505_07822
