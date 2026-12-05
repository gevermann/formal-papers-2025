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

public import PaperLib.Analysis.ModularSpace.LuxemburgSpace
public import Papers.arxiv_2505_07822.Preliminaries
public import Papers.arxiv_2505_07822.FNormStability

/-!
# Luxemburg $F$-Norms and Stability in Convex Modular Spaces

This module formalizes the Luxemburg $F$-norm structure on convex modular vector spaces and the
induced Găvruța-type and classical Hyers–Ulam stability theorems for the three-variable quadratic
functional equation in Abderrahman Baza, Mohamed Rossafi, and Arul Joseph Gnanaprakasam,
"Stability of quadratic functional equation in modular spaces" (`arXiv:2505.07822`), proved under
standard Lean axioms on `FunctionModular` and `FunctionModular.LuxemburgSpace`.

## Main declarations

- `Papers.arxiv_2505_07822.remark4_2_luxemburg_fnorm`, `remark4_2_luxemburg_one`,
  `remark4_2_luxemburg_complete`, `remark4_2_luxemburg_exponent_sharpness`: the $k$-homogeneous
  Luxemburg $F$-norm on `ρ.LuxemburgSpace k` for `0 < k ≤ 1`, specialization at `k = 1` to the
  Luxemburg norm, metric completeness from `ρ.IsCompleteSpace`, and sharpness counterexamples at
  `k = 2`, `k = 0`, and `k = -1` on `normModular ℝ ℝ`.
- `Papers.arxiv_2505_07822.isQuadraticMap_eq_of_luxemburgFGauge_sub_le_betaSeries`,
  `theorem4_1_luxemburgSpace_general`, `theorem4_1_luxemburgSpace_even`,
  `corollary4_1_luxemburgSpace`, `corollary4_1_luxemburgSpace_complex`: uniqueness, Găvruța
  stability (unconditional at `(x, 0, x)` and for even `φ` at `(x, x, 0)`), and Hyers–Ulam
  stability on `ρ.space` with respect to `ρ.luxemburgFGauge k`.
- `Papers.arxiv_2505_07822.space_nakanoVarSeqModular_lt_top`,
  `completeSpace_luxemburgSpace_mixedNakano`, `not_normedSpace_luxemburgSpace_mixedNakano_half`,
  `witness_luxemburgSpace_nakanoVar_half`, `witness_luxemburgSpace_mixedNakano_half`: intended-
  domain non-normable `(1 / 2)`-homogeneous Luxemburg-space stability witnesses on
  `nakanoVarSeqModular` (failing $\Delta_2$, with `nakanoVarSeqModular.space < ⊤`) and
  `mixedNakanoModular`.

## Source correspondence

- `main.tex` (Section 4, lines 432–534):
  - Remark 4.2 (`lines 432–440`): `remark4_2_luxemburg_fnorm`, `remark4_2_luxemburg_one`,
    `remark4_2_luxemburg_complete`, `remark4_2_luxemburg_exponent_sharpness`.
  - Theorem 4.1 specialized via Remark 4.2 (`lines 432–523`):
    `isQuadraticMap_eq_of_luxemburgFGauge_sub_le_betaSeries`,
    `theorem4_1_luxemburgSpace_general`, `theorem4_1_luxemburgSpace_even`.
  - Corollary 4.1 specialized via Remark 4.2 (`lines 432–440, 526–534`):
    `corollary4_1_luxemburgSpace`, `corollary4_1_luxemburgSpace_complex`,
    `witness_luxemburgSpace_nakanoVar_half`, `witness_luxemburgSpace_mixedNakano_half`.

## Formalization Notes

1. **Unspecified exponent range `0 < k ≤ 1` in Remark 4.2 (`main.tex:432–440`)**: The
   $k$-homogeneous Luxemburg gauge defines an $F$-norm on `ρ.space` for `0 < k ≤ 1`
   (`remark4_2_luxemburg_fnorm`). On `normModular ℝ ℝ`, subadditivity fails at `k = 2`, vanishing
   at `0` fails at `k = 0`, and definiteness fails at `k = -1`
   (`remark4_2_luxemburg_exponent_sharpness`).
2. **Evaluation triple without evenness in Theorem 4.1 (`main.tex:453–463`)**: As in
   `FNormStability`, `theorem4_1_luxemburgSpace_general` proves the unconditional `(x, 0, x)`
   error bound `betaSeries k α x 0 x`, while `theorem4_1_luxemburgSpace_even` proves the
   `(x, x, 0)` bound `betaSeries k α x x 0` for even `φ`.
-/

public section

namespace Papers.arxiv_2505_07822

open Filter FunctionalEquation ModularSpace FunctionModular
open scoped ENNReal NNReal Topology FunctionModular

/-! ### Luxemburg $F$-Norms, Completeness, and Exponent Sharpness -/

section Remark4_2

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- For a convex function modular `ρ : FunctionModular 𝕜 Y` and exponent `0 < k ≤ 1`, the bundled
carrier `ρ.LuxemburgSpace k` carries an $F$-norm that is $k$-homogeneous over `𝕜` with
`‖x‖ = ρ.luxemburgFGauge k x.val`, and at `k = 1` the gauge `ρ.luxemburgFGauge 1` coincides with
`ρ.luxemburgNorm`. -/
theorem remark4_2_luxemburg_fnorm (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {k : ℝ}
    [IsConcaveExponent k] :
    IsFNorm 𝕜 (ρ.LuxemburgSpace k) ∧
      IsBetaHomogeneousFNorm 𝕜 (ρ.LuxemburgSpace k) k ∧
      (∀ x : ρ.LuxemburgSpace k, ‖x‖ = ρ.luxemburgFGauge k x.val) ∧
      ρ.luxemburgFGauge 1 = ρ.luxemburgNorm :=
  ⟨ρ.isFNorm_luxemburgSpace, ρ.isBetaHomogeneousFNorm_luxemburgSpace,
    LuxemburgSpace.norm_def, funext ρ.luxemburgFGauge_one⟩

/-- At `k = 1`, `ρ.luxemburgFGauge 1` equals the Luxemburg norm `ρ.luxemburgNorm`, and
`ρ.LuxemburgSpace 1` carries a `1`-homogeneous $F$-norm induced by its `NormedSpace 𝕜`
structure. -/
theorem remark4_2_luxemburg_one (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] :
    ρ.luxemburgFGauge 1 = ρ.luxemburgNorm ∧
      (∀ x : ρ.LuxemburgSpace 1, ‖x‖ = ρ.luxemburgNorm x.val) ∧
      IsBetaHomogeneousFNorm 𝕜 (ρ.LuxemburgSpace 1) 1 :=
  ⟨funext ρ.luxemburgFGauge_one, LuxemburgSpace.norm_one_eq_luxemburgNorm,
    IsBetaHomogeneousFNorm.of_normedSpace 𝕜 (ρ.LuxemburgSpace 1)⟩

/-- Metric completeness of the $k$-homogeneous Luxemburg $F$-space `ρ.LuxemburgSpace k`
(`0 < k ≤ 1`) whenever `ρ` is a sequentially complete convex modular space (`ρ.IsCompleteSpace`),
without assuming $\Delta_2$ or the Fatou property. -/
theorem remark4_2_luxemburg_complete {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {k : ℝ}
    [IsConcaveExponent k] (hcomp : ρ.IsCompleteSpace) :
    CompleteSpace (ρ.LuxemburgSpace k) :=
  ρ.completeSpace_luxemburgSpace hcomp

/-- Sharpness of the exponent interval `0 < k ≤ 1` for the $k$-homogeneous Luxemburg gauge on the
convex modular `normModular ℝ ℝ`: subadditivity fails at `k = 2 > 1`, vanishing at `0` fails at
`k = 0` (`luxemburgFGauge 0 0 = 1`), and definiteness on `(normModular ℝ ℝ).space` fails at
`k = -1 < 0` (`luxemburgFGauge (-1) 1 = 0`). -/
theorem remark4_2_luxemburg_exponent_sharpness :
    (normModular ℝ ℝ).IsConvex ∧
      (¬ ∀ u v : ℝ,
        (normModular ℝ ℝ).luxemburgFGauge 2 (u + v) ≤
          (normModular ℝ ℝ).luxemburgFGauge 2 u + (normModular ℝ ℝ).luxemburgFGauge 2 v) ∧
      (normModular ℝ ℝ).luxemburgFGauge 0 (0 : ℝ) = 1 ∧
      ((1 : ℝ) ∈ (normModular ℝ ℝ).space ∧ (1 : ℝ) ≠ 0 ∧
        (normModular ℝ ℝ).luxemburgFGauge (-1) (1 : ℝ) = 0) :=
  ⟨inferInstance, not_subadditive_luxemburgFGauge_two, luxemburgFGauge_normModular_zero_zero,
    by simp [space_normModular], one_ne_zero, luxemburgFGauge_normModular_neg_one_one⟩

end Remark4_2

/-! ### Luxemburg-Space Stability Bridges for Convex Modular Spaces -/

section LuxemburgStability

private lemma isQuadraticMap_ofMem_iff {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} {k : ℝ} {f : X → Y}
    (hf_mem : ∀ x, f x ∈ ρ.space) :
    IsQuadraticMap (fun x ↦ (LuxemburgSpace.ofMem (f x) (hf_mem x) : ρ.LuxemburgSpace k)) ↔
      IsQuadraticMap f := by
  rw [isQuadraticMap_iff, isQuadraticMap_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ LuxemburgSpace.ext_val ?_⟩
  · simpa only [LuxemburgSpace.add_val, LuxemburgSpace.nsmul_val, LuxemburgSpace.val_ofMem]
      using congrArg LuxemburgSpace.val (h x y)
  · simpa only [LuxemburgSpace.add_val, LuxemburgSpace.nsmul_val, LuxemburgSpace.val_ofMem]
      using h x y

private lemma isQuadraticMap_val_of_luxemburgSpace {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} {k : ℝ}
    {f : X → ρ.LuxemburgSpace k} (hf : IsQuadraticMap f) :
    IsQuadraticMap (fun x ↦ (f x).val) := by
  rw [isQuadraticMap_iff] at hf ⊢
  intro x y
  simpa only [LuxemburgSpace.add_val, LuxemburgSpace.nsmul_val] using
    congrArg LuxemburgSpace.val (hf x y)

private lemma threeVarQuadraticResidual_ofMem_val {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} {k : ℝ} {φ : X → Y}
    (hφ_mem : ∀ x, φ x ∈ ρ.space) (x y z : X) :
    (threeVarQuadraticResidual
        (fun t ↦ (LuxemburgSpace.ofMem (φ t) (hφ_mem t) : ρ.LuxemburgSpace k)) x y z).val =
      threeVarQuadraticResidual φ x y z := by
  simp [threeVarQuadraticResidual_apply]

/-- Uniqueness of quadratic maps taking values in `ρ.space` that approximate `φ` (`φ x ∈ ρ.space`)
within `betaSeries k α x (y₀ x) (z₀ x)` in `ρ.luxemburgFGauge k` (`0 < k ≤ 1`), for evaluation
maps `y₀, z₀ : X → X` commuting with doubling (`2 • ·`). -/
theorem isQuadraticMap_eq_of_luxemburgFGauge_sub_le_betaSeries {X 𝕜 Y : Type*} [AddCommGroup X]
    [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {k : ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) {α : X → X → X → ℝ} {y₀ z₀ : X → X}
    (hy₀ : ∀ x, y₀ (2 • x) = 2 • y₀ x) (hz₀ : ∀ x, z₀ (2 • x) = 2 • z₀ x)
    (hα_sum : ∀ x, Summable fun j : ℕ ↦
      (4 : ℝ) ^ (-k * (j + 1)) * α (2 ^ j • x) (2 ^ j • y₀ x) (2 ^ j • z₀ x))
    {φ h₁ h₂ : X → Y} (hφ_mem : ∀ x, φ x ∈ ρ.space)
    (hh₁_mem : ∀ x, h₁ x ∈ ρ.space) (hh₂_mem : ∀ x, h₂ x ∈ ρ.space)
    (hq₁ : IsQuadraticMap h₁) (hq₂ : IsQuadraticMap h₂)
    (hb₁ : ∀ x, ρ.luxemburgFGauge k (φ x - h₁ x) ≤ betaSeries k α x (y₀ x) (z₀ x))
    (hb₂ : ∀ x, ρ.luxemburgFGauge k (φ x - h₂ x) ≤ betaSeries k α x (y₀ x) (z₀ x)) :
    h₁ = h₂ := by
  let _ : IsConcaveExponent k := ⟨hk0, hk1⟩
  let φ' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (φ x) (hφ_mem x)
  let h₁' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (h₁ x) (hh₁_mem x)
  let h₂' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (h₂ x) (hh₂_mem x)
  have heq : h₁' = h₂' :=
    isQuadraticMap_eq_of_norm_sub_le_betaSeries (φ := φ')
      (ρ.isBetaHomogeneousFNorm_luxemburgSpace (k := k)) hy₀ hz₀ hα_sum
      ((isQuadraticMap_ofMem_iff hh₁_mem).2 hq₁) ((isQuadraticMap_ofMem_iff hh₂_mem).2 hq₂)
      (fun x ↦ by simpa [φ', h₁'] using hb₁ x) (fun x ↦ by simpa [φ', h₂'] using hb₂ x)
  funext x
  simpa [h₁', h₂'] using congrArg (fun f : X → ρ.LuxemburgSpace k ↦ (f x).val) heq

/-- General Găvruța-type stability of the three-variable quadratic functional equation in the
$k$-homogeneous Luxemburg $F$-gauge (`0 < k ≤ 1`) of a complete convex modular space `ρ.space`:
for `φ : X → Y` with `∀ x, φ x ∈ ρ.space` and residual bounded by `α x y z`, there exists a
unique quadratic map `h : X → Y` taking values in `ρ.space` within `betaSeries k α x 0 x` of `φ`,
given as the dyadic limit `(4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)` both in `ρ.luxemburgFGauge k` and in
modular convergence `ρ.Tendsto`. -/
theorem theorem4_1_luxemburgSpace_general {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {k : ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hcomp : ρ.IsCompleteSpace)
    {α : X → X → X → ℝ} (hα_nn : ∀ x y z, 0 ≤ α x y z)
    (hα_sum : ∀ x y z,
      Summable fun j : ℕ ↦ (4 : ℝ) ^ (-k * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (hφ_mem : ∀ x, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z, ρ.luxemburgFGauge k (threeVarQuadraticResidual φ x y z) ≤ α x y z) :
    ∃ h : X → Y,
      (IsQuadraticMap h ∧ (∀ x, h x ∈ ρ.space) ∧
        (∀ x, ρ.luxemburgFGauge k (φ x - h x) ≤ betaSeries k α x 0 x) ∧
        (∀ x, Tendsto
          (fun n : ℕ ↦ ρ.luxemburgFGauge k ((4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x) - h x))
          atTop (𝓝 0)) ∧
        (∀ x, ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) atTop (h x))) ∧
      ∀ h' : X → Y, IsQuadraticMap h' → (∀ x, h' x ∈ ρ.space) →
        (∀ x, ρ.luxemburgFGauge k (φ x - h' x) ≤ betaSeries k α x 0 x) → h' = h := by
  let _ : IsConcaveExponent k := ⟨hk0, hk1⟩
  let _ : CompleteSpace (ρ.LuxemburgSpace k) := ρ.completeSpace_luxemburgSpace hcomp
  let φ' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (φ x) (hφ_mem x)
  have hφ'_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ' x y z‖ ≤ α x y z := fun x y z ↦ by
    rw [LuxemburgSpace.norm_def, threeVarQuadraticResidual_ofMem_val]
    exact hφ_ineq x y z
  obtain ⟨h', ⟨hq', hb', hlim'⟩, huniq'⟩ :=
    theorem4_1_general (ρ.isBetaHomogeneousFNorm_luxemburgSpace (k := k)) hα_nn hα_sum hφ'_ineq
  let h : X → Y := fun x ↦ (h' x).val
  refine ⟨h, ⟨isQuadraticMap_val_of_luxemburgSpace hq', fun x ↦ (h' x).mem_space,
    fun x ↦ by simpa [φ', h] using hb' x,
    fun x ↦ by simpa [φ', h] using tendsto_iff_norm_sub_tendsto_zero.mp (hlim' x),
    fun x ↦ by simpa [φ', h] using ρ.tendsto_modular_of_tendsto_luxemburgSpace (hlim' x)⟩, ?_⟩
  intro g hgq hg_mem hgb
  let g' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (g x) (hg_mem x)
  have hg'_eq : g' = h' :=
    huniq' g' ((isQuadraticMap_ofMem_iff hg_mem).2 hgq) (fun x ↦ by simpa [φ', g'] using hgb x)
  funext x
  simpa [g', h] using congrArg (fun f : X → ρ.LuxemburgSpace k ↦ (f x).val) hg'_eq

/-- Găvruța-type stability of the three-variable quadratic functional equation for an even map `φ`
(`∀ x, φ (-x) = φ x`) taking values in a complete convex modular space `ρ.space` with respect to
`ρ.luxemburgFGauge k` (`0 < k ≤ 1`), yielding the `(x, x, 0)` error bound
`betaSeries k α x x 0`. -/
theorem theorem4_1_luxemburgSpace_even {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {k : ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hcomp : ρ.IsCompleteSpace)
    {α : X → X → X → ℝ} (hα_nn : ∀ x y z, 0 ≤ α x y z)
    (hα_sum : ∀ x y z,
      Summable fun j : ℕ ↦ (4 : ℝ) ^ (-k * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (hφ_mem : ∀ x, φ x ∈ ρ.space) (heven : ∀ x, φ (-x) = φ x)
    (hφ_ineq : ∀ x y z, ρ.luxemburgFGauge k (threeVarQuadraticResidual φ x y z) ≤ α x y z) :
    ∃ h : X → Y,
      (IsQuadraticMap h ∧ (∀ x, h x ∈ ρ.space) ∧
        (∀ x, ρ.luxemburgFGauge k (φ x - h x) ≤ betaSeries k α x x 0) ∧
        (∀ x, Tendsto
          (fun n : ℕ ↦ ρ.luxemburgFGauge k ((4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x) - h x))
          atTop (𝓝 0)) ∧
        (∀ x, ρ.Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) atTop (h x))) ∧
      ∀ h' : X → Y, IsQuadraticMap h' → (∀ x, h' x ∈ ρ.space) →
        (∀ x, ρ.luxemburgFGauge k (φ x - h' x) ≤ betaSeries k α x x 0) → h' = h := by
  let _ : IsConcaveExponent k := ⟨hk0, hk1⟩
  let _ : CompleteSpace (ρ.LuxemburgSpace k) := ρ.completeSpace_luxemburgSpace hcomp
  let φ' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (φ x) (hφ_mem x)
  have heven' : ∀ x, φ' (-x) = φ' x :=
    fun x ↦ LuxemburgSpace.ext_val (by simpa [φ'] using heven x)
  have hφ'_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ' x y z‖ ≤ α x y z := fun x y z ↦ by
    rw [LuxemburgSpace.norm_def, threeVarQuadraticResidual_ofMem_val]
    exact hφ_ineq x y z
  obtain ⟨h', ⟨hq', hb', hlim'⟩, huniq'⟩ :=
    theorem4_1_even (ρ.isBetaHomogeneousFNorm_luxemburgSpace (k := k)) hα_nn hα_sum heven'
      hφ'_ineq
  let h : X → Y := fun x ↦ (h' x).val
  refine ⟨h, ⟨isQuadraticMap_val_of_luxemburgSpace hq', fun x ↦ (h' x).mem_space,
    fun x ↦ by simpa [φ', h] using hb' x,
    fun x ↦ by simpa [φ', h] using tendsto_iff_norm_sub_tendsto_zero.mp (hlim' x),
    fun x ↦ by simpa [φ', h] using ρ.tendsto_modular_of_tendsto_luxemburgSpace (hlim' x)⟩, ?_⟩
  intro g hgq hg_mem hgb
  let g' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (g x) (hg_mem x)
  have hg'_eq : g' = h' :=
    huniq' g' ((isQuadraticMap_ofMem_iff hg_mem).2 hgq) (fun x ↦ by simpa [φ', g'] using hgb x)
  funext x
  simpa [g', h] using congrArg (fun f : X → ρ.LuxemburgSpace k ↦ (f x).val) hg'_eq

/-- Classical Hyers–Ulam stability of the three-variable quadratic functional equation in the
$k$-homogeneous Luxemburg $F$-gauge (`0 < k ≤ 1`) of a complete convex modular space `ρ.space`
over `𝕜` (`[RCLike 𝕜]`) with uniform residual bound `ε ≥ 0`, producing a unique quadratic map
`h : X → Y` in `ρ.space` within `ε / (4 ^ k - 1)` of `φ`. -/
theorem corollary4_1_luxemburgSpace {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] {ρ : FunctionModular 𝕜 Y} [ρ.IsConvex] {k ε : ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hcomp : ρ.IsCompleteSpace) (hε : 0 ≤ ε)
    {φ : X → Y} (hφ_mem : ∀ x, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z, ρ.luxemburgFGauge k (threeVarQuadraticResidual φ x y z) ≤ ε) :
    ∃! h : X → Y, IsQuadraticMap h ∧ (∀ x, h x ∈ ρ.space) ∧
      ∀ x, ρ.luxemburgFGauge k (φ x - h x) ≤ ε / ((4 : ℝ) ^ k - 1) := by
  let _ : IsConcaveExponent k := ⟨hk0, hk1⟩
  let _ : CompleteSpace (ρ.LuxemburgSpace k) := ρ.completeSpace_luxemburgSpace hcomp
  let φ' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (φ x) (hφ_mem x)
  have hφ'_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ' x y z‖ ≤ ε := fun x y z ↦ by
    rw [LuxemburgSpace.norm_def, threeVarQuadraticResidual_ofMem_val]
    exact hφ_ineq x y z
  obtain ⟨h', ⟨hq', hb'⟩, huniq'⟩ :=
    corollary4_1_general (ρ.isBetaHomogeneousFNorm_luxemburgSpace (k := k)) hε hφ'_ineq
  let h : X → Y := fun x ↦ (h' x).val
  refine ⟨h, ⟨isQuadraticMap_val_of_luxemburgSpace hq', fun x ↦ (h' x).mem_space,
    fun x ↦ by simpa [φ', h] using hb' x⟩, ?_⟩
  rintro g ⟨hgq, hg_mem, hgb⟩
  let g' : X → ρ.LuxemburgSpace k := fun x ↦ LuxemburgSpace.ofMem (g x) (hg_mem x)
  have hg'_eq : g' = h' :=
    huniq' g' ⟨(isQuadraticMap_ofMem_iff hg_mem).2 hgq, fun x ↦ by simpa [φ', g'] using hgb x⟩
  funext x
  simpa [g', h] using congrArg (fun f : X → ρ.LuxemburgSpace k ↦ (f x).val) hg'_eq

/-- Specialization of `Papers.arxiv_2505_07822.corollary4_1_luxemburgSpace` to a complex
complete convex modular space (`𝕜 = ℂ`). -/
theorem corollary4_1_luxemburgSpace_complex {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Module ℂ Y] {ρ : FunctionModular ℂ Y} [ρ.IsConvex] {k ε : ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hcomp : ρ.IsCompleteSpace) (hε : 0 ≤ ε)
    {φ : X → Y} (hφ_mem : ∀ x, φ x ∈ ρ.space)
    (hφ_ineq : ∀ x y z, ρ.luxemburgFGauge k (threeVarQuadraticResidual φ x y z) ≤ ε) :
    ∃! h : X → Y, IsQuadraticMap h ∧ (∀ x, h x ∈ ρ.space) ∧
      ∀ x, ρ.luxemburgFGauge k (φ x - h x) ≤ ε / ((4 : ℝ) ^ k - 1) :=
  corollary4_1_luxemburgSpace hk0 hk1 hcomp hε hφ_mem hφ_ineq

end LuxemburgStability

/-! ### Non-Normable Intended-Domain Luxemburg-Space Witnesses -/

section Witnesses

private lemma abs_threeVarQuadraticResidual_indicator_le {X : Type*} [AddCommGroup X]
    (δ : X → ℝ) (hδ : ∀ x, |δ x| ≤ 1) (x y z : X) :
    |threeVarQuadraticResidual δ x y z| ≤ 9 := by
  rw [threeVarQuadraticResidual_apply]
  linarith [abs_sub (δ (x + y - z) + δ (x + z - y) + δ (y + z - x) - δ (x - y) -
      δ (x - z) - δ (z - y) - δ x - δ y) (δ z),
    abs_sub (δ (x + y - z) + δ (x + z - y) + δ (y + z - x) - δ (x - y) -
      δ (x - z) - δ (z - y) - δ x) (δ y),
    abs_sub (δ (x + y - z) + δ (x + z - y) + δ (y + z - x) - δ (x - y) -
      δ (x - z) - δ (z - y)) (δ x),
    abs_sub (δ (x + y - z) + δ (x + z - y) + δ (y + z - x) - δ (x - y) - δ (x - z))
      (δ (z - y)),
    abs_sub (δ (x + y - z) + δ (x + z - y) + δ (y + z - x) - δ (x - y)) (δ (x - z)),
    abs_sub (δ (x + y - z) + δ (x + z - y) + δ (y + z - x)) (δ (x - y)),
    abs_add_le (δ (x + y - z) + δ (x + z - y)) (δ (y + z - x)),
    abs_add_le (δ (x + y - z)) (δ (x + z - y)),
    hδ (x + y - z), hδ (x + z - y), hδ (y + z - x), hδ (x - y), hδ (x - z), hδ (z - y),
    hδ x, hδ y, hδ z]

private lemma single_mem_space_nakanoVarSeqModular (n : ℕ) (c : ℝ) :
    Pi.single n c ∈ nakanoVarSeqModular.space := by
  refine nakanoVarSeqModular.mem_space_of_ne_top ?_
  rw [nakanoVarSeqModular_apply, tsum_eq_single n]
  · exact ENNReal.ofReal_ne_top
  · intro m hm
    simp [Pi.single_eq_of_ne hm]

private lemma luxemburgFGauge_nakanoVarSeqModular_single_half (n : ℕ) (c : ℝ) :
    nakanoVarSeqModular.luxemburgFGauge (1 / 2) (Pi.single n c) = |c| ^ (1 / 2 : ℝ) := by
  rw [nakanoVarSeqModular.luxemburgFGauge_eq_luxemburgNorm_rpow (by norm_num),
    luxemburgNorm_nakanoVarSeqModular_single]

/-- The modular vector space `nakanoVarSeqModular.space` is a strict submodule of the ambient
sequence space `ℕ → ℝ` (`fun n ↦ (n : ℝ) ∉ nakanoVarSeqModular.space`). -/
theorem space_nakanoVarSeqModular_lt_top : nakanoVarSeqModular.space < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  let w : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hw : w ∈ nakanoVarSeqModular.space := by simp [htop]
  obtain ⟨r, hr, hne⟩ := nakanoVarSeqModular.mem_space_iff_exists_smul_ne_top.1 hw
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hne
  obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
  have hrN : 1 ≤ r * (N : ℝ) :=
    (by simpa [mul_inv_cancel₀ hr.ne'] using mul_lt_mul_of_pos_left hN hr : 1 < r * (N : ℝ)).le
  obtain ⟨K, hK⟩ := exists_nat_gt (nakanoVarSeqModular (r • w)).toReal
  have hle : (K : ℝ≥0∞) ≤ nakanoVarSeqModular (r • w) := by
    rw [nakanoVarSeqModular_apply]
    calc
      (K : ℝ≥0∞) = ∑ _m ∈ Finset.Ico N (N + K), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ m ∈ Finset.Ico N (N + K), ENNReal.ofReal (|(r • w) m| ^ (m + 1)) := by
        refine Finset.sum_le_sum fun m hm ↦ ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_)
        have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hm).1
        have hrm : 1 ≤ r * (m : ℝ) := hrN.trans (mul_le_mul_of_nonneg_left hNm hr.le)
        simpa [w, Pi.smul_apply, smul_eq_mul] using hrm.trans (le_abs_self _)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (|(r • w) m| ^ (m + 1)) := sum_le_tsum _
  have hK' : (K : ℝ) ≤ (nakanoVarSeqModular (r • w)).toReal := by
    simpa using ENNReal.toReal_mono hne hle
  linarith

/-- Metric completeness of `mixedNakanoModular.LuxemburgSpace k` for every `0 < k ≤ 1`. -/
theorem completeSpace_luxemburgSpace_mixedNakano (k : ℝ) [IsConcaveExponent k] :
    CompleteSpace (mixedNakanoModular.LuxemburgSpace k) :=
  mixedNakanoModular.completeSpace_luxemburgSpace isCompleteSpace_mixedNakanoModular

/-- At `k = 1 / 2`, `mixedNakanoModular.LuxemburgSpace (1 / 2)` admits no `NormedSpace ℝ`
structure compatible with its `NormedAddCommGroup` metric. -/
theorem not_normedSpace_luxemburgSpace_mixedNakano_half :
    ¬ ∃ (_ : NormedSpace ℝ (mixedNakanoModular.LuxemburgSpace (1 / 2))), True :=
  not_normedSpace_luxemburgSpace (by norm_num)

/-- Non-normable Luxemburg-space stability witness on the variable-exponent Nakano sequence
modular `nakanoVarSeqModular` at `k = 1 / 2`: `nakanoVarSeqModular` fails $\Delta_2$ and has a
proper modular subspace `nakanoVarSeqModular.space < ⊤`, its Luxemburg space at `k = 1 / 2` is a
complete non-normable `(1 / 2)`-homogeneous $F$-space, and `corollary4_1_luxemburgSpace` recovers
`x ↦ Pi.single 0 (x ^ 2)` as the unique quadratic map in `nakanoVarSeqModular.space` within
`3 / (4 ^ (1 / 2) - 1)` of `x ↦ Pi.single 0 (x ^ 2 + if x = 0 then 0 else 1)`. -/
theorem witness_luxemburgSpace_nakanoVar_half :
    let φ : ℝ → ℕ → ℝ := fun x ↦ Pi.single 0 (x ^ 2 + if x = 0 then (0 : ℝ) else 1)
    let q : ℝ → ℕ → ℝ := fun x ↦ Pi.single 0 (x ^ 2)
    (∀ τ : ℝ, ¬ nakanoVarSeqModular.HasDelta2 τ) ∧
      nakanoVarSeqModular.space < ⊤ ∧
      CompleteSpace (nakanoVarSeqModular.LuxemburgSpace (1 / 2)) ∧
      IsBetaHomogeneousFNorm ℝ (nakanoVarSeqModular.LuxemburgSpace (1 / 2)) (1 / 2) ∧
      (¬ ∃ (_ : NormedSpace ℝ (nakanoVarSeqModular.LuxemburgSpace (1 / 2))), True) ∧
      φ 0 = 0 ∧ (∀ x, φ x ∈ nakanoVarSeqModular.space) ∧ (¬ IsQuadraticMap φ) ∧
      (∀ x y z, nakanoVarSeqModular.luxemburgFGauge (1 / 2)
        (threeVarQuadraticResidual φ x y z) ≤ (3 : ℝ)) ∧
      ∃! h : ℝ → ℕ → ℝ,
        IsQuadraticMap h ∧ (∀ x, h x ∈ nakanoVarSeqModular.space) ∧
          (∀ x, nakanoVarSeqModular.luxemburgFGauge (1 / 2) (φ x - h x) ≤
            (3 : ℝ) / ((4 : ℝ) ^ (1 / 2 : ℝ) - 1)) ∧
          h = q := by
  intro φ q
  have hφ0 : φ 0 = 0 := by ext i; by_cases hi : i = 0 <;> simp [φ, hi]
  have hφ_mem : ∀ x, φ x ∈ nakanoVarSeqModular.space :=
    fun x ↦ single_mem_space_nakanoVarSeqModular 0 _
  have hq_mem : ∀ x, q x ∈ nakanoVarSeqModular.space :=
    fun x ↦ single_mem_space_nakanoVarSeqModular 0 _
  have hnotq : ¬ IsQuadraticMap φ := fun hq ↦ by
    have h0 := congrFun ((isQuadraticMap_iff _).mp hq 1 1) 0
    simp [φ] at h0
    norm_num at h0
  let δ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
  have hδ_le : ∀ x : ℝ, |δ x| ≤ 1 := fun x ↦ by dsimp only [δ]; split_ifs <;> norm_num
  have hq_quad : IsQuadraticMap q := by
    rw [isQuadraticMap_iff]
    intro x y; ext i; by_cases hi : i = 0 <;> simp [q, hi]; ring
  have hres_eq : ∀ x y z : ℝ,
      threeVarQuadraticResidual φ x y z = Pi.single 0 (threeVarQuadraticResidual δ x y z) := by
    intro x y z
    have hsq3 : threeVarQuadraticResidual (fun t : ℝ ↦ t ^ 2) x y z = 0 :=
      (isThreeVarQuadratic_iff_residual_eq_zero _).mp isThreeVarQuadratic_sq_real x y z
    have hadd : (fun t : ℝ ↦ t ^ 2 + δ t) = (fun t : ℝ ↦ t ^ 2) + δ := rfl
    have hsingle : threeVarQuadraticResidual φ x y z =
        Pi.single 0 (threeVarQuadraticResidual (fun t : ℝ ↦ t ^ 2 + δ t) x y z) := by
      ext i; by_cases hi : i = 0 <;> simp [φ, δ, threeVarQuadraticResidual_apply, hi]
    rw [hsingle, hadd, threeVarQuadraticResidual_add, hsq3, zero_add]
  have hres_le : ∀ x y z : ℝ,
      nakanoVarSeqModular.luxemburgFGauge (1 / 2) (threeVarQuadraticResidual φ x y z) ≤ 3 := by
    intro x y z
    rw [hres_eq, luxemburgFGauge_nakanoVarSeqModular_single_half]
    have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    exact (Real.rpow_le_rpow (abs_nonneg _)
      (abs_threeVarQuadraticResidual_indicator_le δ hδ_le x y z) (by norm_num)).trans_eq h9
  obtain ⟨h, _, huniq⟩ :=
    corollary4_1_luxemburgSpace (ρ := nakanoVarSeqModular) (k := 1 / 2) (ε := 3)
      (by norm_num) (by norm_num) isCompleteSpace_nakanoVarSeqModular (by norm_num)
      hφ_mem hres_le
  have hq_bd : ∀ x : ℝ, nakanoVarSeqModular.luxemburgFGauge (1 / 2) (φ x - q x) ≤
      (3 : ℝ) / ((4 : ℝ) ^ (1 / 2 : ℝ) - 1) := fun x ↦ by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) - 1 = 1 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hdiff : φ x - q x = Pi.single 0 (δ x) := by
      ext i; by_cases hi : i = 0 <;> simp [φ, q, δ, hi]
    rw [h4, div_one, hdiff, luxemburgFGauge_nakanoVarSeqModular_single_half]
    exact (Real.rpow_le_rpow (abs_nonneg _) (hδ_le x) (by norm_num)).trans (by norm_num)
  have heq : h = q := (huniq q ⟨hq_quad, hq_mem, hq_bd⟩).symm
  refine ⟨not_hasDelta2_nakanoVarSeqModular, space_nakanoVarSeqModular_lt_top,
    completeSpace_luxemburgSpace_nakanoVar (1 / 2),
    isBetaHomogeneousFNorm_luxemburgSpace_nakanoVar_half,
    not_normedSpace_luxemburgSpace_nakanoVar_half, hφ0, hφ_mem, hnotq, hres_le, q,
    ⟨hq_quad, hq_mem, hq_bd, rfl⟩, fun h' ⟨hq', hmem', hbd', _⟩ ↦ ?_⟩
  exact (huniq h' ⟨hq', hmem', hbd'⟩).trans heq

private lemma luxemburgFGauge_mixedNakanoModular_diag_half_le (a : ℝ) :
    mixedNakanoModular.luxemburgFGauge (1 / 2) ![a, a] ≤ (2 * |a|) ^ (1 / 2 : ℝ) := by
  have h11 : mixedNakanoModular.luxemburgNorm ![1, 1] ≤ 2 := by
    refine mixedNakanoModular.luxemburgNorm_le_of_le_one two_pos ?_
    rw [mixedNakanoModular_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    norm_num
  have hdiag : (![a, a] : Fin 2 → ℝ) = a • ![1, 1] := by ext i; fin_cases i <;> simp
  rw [hdiag, mixedNakanoModular.luxemburgFGauge_eq_luxemburgNorm_rpow (by norm_num),
    mixedNakanoModular.luxemburgNorm_smul, Real.norm_eq_abs]
  refine Real.rpow_le_rpow
    (mul_nonneg (abs_nonneg a) (mixedNakanoModular.luxemburgNorm_nonneg _)) ?_ (by norm_num)
  linarith [mul_le_mul_of_nonneg_left h11 (abs_nonneg a)]

/-- Non-normable Luxemburg-space stability witness on the non-homogeneous mixed-exponent Nakano
modular `mixedNakanoModular` (`u ↦ ENNReal.ofReal (|u 0| ^ 2 + |u 1| ^ 3)`) at `k = 1 / 2`: for
the even two-coordinate perturbation
`φ x = ![x ^ 2 + if x = 0 then 0 else 1, x ^ 2 + if x = 0 then 0 else 1]`,
`theorem4_1_luxemburgSpace_even` and `corollary4_1_luxemburgSpace` recover `q x = ![x ^ 2, x ^ 2]`
with both the `(x, x, 0)` gauge error bound and dyadic modular convergence
`mixedNakanoModular.Tendsto`. -/
theorem witness_luxemburgSpace_mixedNakano_half :
    let φ : ℝ → Fin 2 → ℝ :=
      fun x ↦ ![x ^ 2 + if x = 0 then (0 : ℝ) else 1, x ^ 2 + if x = 0 then (0 : ℝ) else 1]
    let q : ℝ → Fin 2 → ℝ := fun x ↦ ![x ^ 2, x ^ 2]
    (¬ ∃ p : ℝ, ∀ (c : ℝ) (u : Fin 2 → ℝ),
        mixedNakanoModular (c • u) = ENNReal.ofReal (|c| ^ p) * mixedNakanoModular u) ∧
      CompleteSpace (mixedNakanoModular.LuxemburgSpace (1 / 2)) ∧
      IsBetaHomogeneousFNorm ℝ (mixedNakanoModular.LuxemburgSpace (1 / 2)) (1 / 2) ∧
      (¬ ∃ (_ : NormedSpace ℝ (mixedNakanoModular.LuxemburgSpace (1 / 2))), True) ∧
      φ 0 = 0 ∧ (∀ x, φ (-x) = φ x) ∧ (¬ IsQuadraticMap φ) ∧
      (∀ x y z, mixedNakanoModular.luxemburgFGauge (1 / 2)
        (threeVarQuadraticResidual φ x y z) ≤ (5 : ℝ)) ∧
      ∃! h : ℝ → Fin 2 → ℝ,
        IsQuadraticMap h ∧ (∀ x, h x ∈ mixedNakanoModular.space) ∧
          (∀ x, mixedNakanoModular.luxemburgFGauge (1 / 2) (φ x - h x) ≤
            (5 : ℝ) / ((4 : ℝ) ^ (1 / 2 : ℝ) - 1)) ∧
          (∀ x, mixedNakanoModular.Tendsto
            (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n • φ (2 ^ n • x)) atTop (h x)) ∧
          h = q := by
  intro φ q
  have hφ0 : φ 0 = 0 := by ext i; fin_cases i <;> simp [φ]
  have heven : ∀ x, φ (-x) = φ x := fun x ↦ by ext i; fin_cases i <;> simp [φ, neg_eq_zero]
  have hφ_mem : ∀ x, φ x ∈ mixedNakanoModular.space := fun _ ↦ by simp
  have hq_mem : ∀ x, q x ∈ mixedNakanoModular.space := fun _ ↦ by simp
  have hnotq : ¬ IsQuadraticMap φ := fun hq ↦ by
    have h0 := congrFun ((isQuadraticMap_iff _).mp hq 1 1) 0
    simp [φ] at h0
    norm_num at h0
  let δ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
  have hδ_le : ∀ x : ℝ, |δ x| ≤ 1 := fun x ↦ by dsimp only [δ]; split_ifs <;> norm_num
  have hq_quad : IsQuadraticMap q := by
    rw [isQuadraticMap_iff]
    intro x y; ext i; fin_cases i <;> simp [q] <;> ring
  have hres_eq : ∀ x y z : ℝ, threeVarQuadraticResidual φ x y z =
      ![threeVarQuadraticResidual δ x y z, threeVarQuadraticResidual δ x y z] := by
    intro x y z
    have hsq3 : threeVarQuadraticResidual (fun t : ℝ ↦ t ^ 2) x y z = 0 :=
      (isThreeVarQuadratic_iff_residual_eq_zero _).mp isThreeVarQuadratic_sq_real x y z
    have hadd : (fun t : ℝ ↦ t ^ 2 + δ t) = (fun t : ℝ ↦ t ^ 2) + δ := rfl
    have hdiag : threeVarQuadraticResidual φ x y z =
        ![threeVarQuadraticResidual (fun t : ℝ ↦ t ^ 2 + δ t) x y z,
          threeVarQuadraticResidual (fun t : ℝ ↦ t ^ 2 + δ t) x y z] := by
      ext i; fin_cases i <;> simp [φ, δ, threeVarQuadraticResidual_apply]
    rw [hdiag, hadd, threeVarQuadraticResidual_add, hsq3, zero_add]
  have h25 : (25 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hres_le : ∀ x y z : ℝ,
      mixedNakanoModular.luxemburgFGauge (1 / 2) (threeVarQuadraticResidual φ x y z) ≤ 5 := by
    intro x y z
    rw [hres_eq]
    have hle25 : 2 * |threeVarQuadraticResidual δ x y z| ≤ 25 := by
      linarith [abs_threeVarQuadraticResidual_indicator_le δ hδ_le x y z]
    exact (luxemburgFGauge_mixedNakanoModular_diag_half_le _).trans
      ((Real.rpow_le_rpow (by positivity) hle25 (by norm_num)).trans_eq h25)
  have hsum5 : Summable fun j : ℕ ↦ (4 : ℝ) ^ (-(1 / 2 : ℝ) * (j + 1)) * (5 : ℝ) := by
    have hpow : ∀ j : ℕ, (4 : ℝ) ^ (-(1 / 2 : ℝ) * (j + 1)) * (5 : ℝ) =
        ((2⁻¹ : ℝ) ^ j) * (5 / 2 : ℝ) := fun j ↦ by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * (-(1 / 2 : ℝ) * ((j : ℝ) + 1)) = -((j : ℝ) + 1) by ring,
        Real.rpow_neg (by norm_num),
        show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_succ, mul_inv, inv_pow]
      ring
    simp_rw [hpow]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  obtain ⟨h, ⟨hq, hmem, _, _, hmod_lim⟩, huniq⟩ :=
    theorem4_1_luxemburgSpace_even (ρ := mixedNakanoModular) (k := 1 / 2)
      (α := fun _ _ _ ↦ (5 : ℝ)) (by norm_num) (by norm_num)
      isCompleteSpace_mixedNakanoModular (fun _ _ _ ↦ by norm_num)
      (fun _ _ _ ↦ hsum5) hφ_mem heven hres_le
  have hconst : ∀ x : ℝ, betaSeries (1 / 2) (fun _ _ _ : ℝ ↦ (5 : ℝ)) x x 0 =
      (5 : ℝ) / ((4 : ℝ) ^ (1 / 2 : ℝ) - 1) :=
    fun x ↦ betaSeries_const (by norm_num) 5 x x 0
  have hq_bd_const : ∀ x : ℝ, mixedNakanoModular.luxemburgFGauge (1 / 2) (φ x - q x) ≤
      (5 : ℝ) / ((4 : ℝ) ^ (1 / 2 : ℝ) - 1) := fun x ↦ by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) - 1 = 1 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hdiff : φ x - q x = ![δ x, δ x] := by ext i; fin_cases i <;> simp [φ, q, δ]
    have hle25 : 2 * |δ x| ≤ 25 := by linarith [hδ_le x]
    rw [h4, div_one, hdiff]
    exact (luxemburgFGauge_mixedNakanoModular_diag_half_le _).trans
      ((Real.rpow_le_rpow (by positivity) hle25 (by norm_num)).trans_eq h25)
  have heq : h = q :=
    (huniq q hq_quad hq_mem (fun x ↦ (hq_bd_const x).trans_eq (hconst x).symm)).symm
  subst heq
  refine ⟨not_homogeneous_mixedNakanoModular, completeSpace_luxemburgSpace_mixedNakano (1 / 2),
    mixedNakanoModular.isBetaHomogeneousFNorm_luxemburgSpace,
    not_normedSpace_luxemburgSpace_mixedNakano_half, hφ0, heven, hnotq, hres_le, q,
    ⟨hq, hmem, hq_bd_const, hmod_lim, rfl⟩, fun h' ⟨hq', hmem', hbd', _, _⟩ ↦ ?_⟩
  exact huniq h' hq' hmem' (fun x ↦ (hbd' x).trans_eq (hconst x).symm)

end Witnesses

end Papers.arxiv_2505_07822
