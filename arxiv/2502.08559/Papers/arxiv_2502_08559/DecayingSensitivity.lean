module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Sperl, Luca Saluzzi, Dante Kalise,
   Lars Grüne, "Separable Approximations of Optimal Value Functions and Their Representation by
   Neural Networks", arXiv:2502.08559, https://arxiv.org/abs/2502.08559v2, DOI:
   https://doi.org/10.1137/25m173346x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.MetricGirth
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Graph-Based Decaying Sensitivity, Block State Spaces, and Hessian Criteria

This module formalizes the foundational framework of graph-based decaying sensitivity for
multi-agent functions from *Separable approximations of high-dimensional functions with decaying
sensitivity* (`arXiv:2502.08559`, Sections 1.3, 2, and 3.1):

1. **Comparison class `ℒ`, extended distance evaluation, and guarded norms**:
   `IsClassL`, extended `ℕ∞` evaluation `evalClassLENat` (`0` at `⊤`), `supNormOn`, `c1NormOn`.
2. **Multi-agent Euclidean block state spaces and coordinate zeroing**:
   `AgentState`, linear isometries `agentStateSigmaEquiv` and `agentStateFlatEquiv`, `updateBlock`,
   `blockZero`, `subsetZero`, `anchorSubst`, `IsBlockZeroClosed`, and `agentCube`.
3. **Influence maps and `γ`-decaying sensitivity**:
   `influenceMap`, `influenceMap_sub_blockZero_comm`, `HasDecayingSensitivity`, monotonicity,
   unreachable-node invariance, and `abs_influenceMap_sub_blockZero_le_min`.
4. **Mixed-block Hessians and spatially exponentially decaying quadratic forms**:
   `blockIncl`, `hessianBlock`, `hessianBlockUniv`, Hessian sufficient criteria, `matrixBlock`,
   `IsSED`, `quadValue`, exact quadratic difference identity, repaired quadratic sensitivity bounds,
   and compiling counterexamples for both source discrepancies.

## Main declarations

- `DecayingSensitivity.IsClassL`, `DecayingSensitivity.isClassL_exp_decay`,
  `DecayingSensitivity.isClassL_poly_decay`, `DecayingSensitivity.evalClassLENat`,
  `DecayingSensitivity.supNormOn`, `DecayingSensitivity.c1NormOn`
- `DecayingSensitivity.AgentState`, `DecayingSensitivity.agentStateSigmaEquiv`,
  `DecayingSensitivity.agentStateFlatEquiv`, `DecayingSensitivity.updateBlock`,
  `DecayingSensitivity.blockZero`, `DecayingSensitivity.subsetZero`,
  `DecayingSensitivity.anchorSubst`, `DecayingSensitivity.IsBlockZeroClosed`,
  `DecayingSensitivity.agentCube`
- `DecayingSensitivity.influenceMap`, `DecayingSensitivity.influenceMap_sub_blockZero_comm`,
  `DecayingSensitivity.HasDecayingSensitivity`,
  `DecayingSensitivity.abs_influenceMap_sub_blockZero_le_min`
- `DecayingSensitivity.blockIncl`, `DecayingSensitivity.hessianBlock`,
  `DecayingSensitivity.hessianBlockUniv`,
  `DecayingSensitivity.hasDecayingSensitivity_of_hessianBlock_le`,
  `DecayingSensitivity.hasDecayingSensitivity_univ_of_hessianBlockUniv_le`,
  `DecayingSensitivity.matrixBlock`, `DecayingSensitivity.IsSED`, `DecayingSensitivity.quadValue`,
  `DecayingSensitivity.influenceMap_quadValue_sub_updateBlock`,
  `DecayingSensitivity.hasDecayingSensitivity_half_quadValue_of_isSymm`,
  `DecayingSensitivity.hasDecayingSensitivity_quadValue_of_isSymm`,
  `DecayingSensitivity.hasDecayingSensitivity_quadValue_of_isSymmetric`

## Source correspondence

- `sections/introduction.tex` (lines 22–30):
  `IsClassL`, `supNormOn`, `c1NormOn`.
- `sections/setting.tex`:
  `AgentState`, `agentStateSigmaEquiv`, `agentStateFlatEquiv`, `blockZero`, `influenceMap`,
  `evalClassLENat`, `HasDecayingSensitivity`.
- `sections/anchored.tex` (line 12): `subsetZero`, `anchorSubst`.
- `sections/separableApproximation.tex`
  (`\label{prop:Decay_Hessian}`, SED matrices): `hessianBlock`,
  `hasDecayingSensitivity_of_hessianBlock_le`, `hasDecayingSensitivity_univ_of_hessianBlockUniv_le`,
  `matrixBlock`, `IsSED`, `quadValue`, `hasDecayingSensitivity_half_quadValue_of_isSymm`,
  `hasDecayingSensitivity_quadValue_of_isSymm`, `hasDecayingSensitivity_quadValue_of_isSymmetric`.

## Formalization Notes

1. **Missing `IsBlockZeroClosed Ω` in `\label{prop:Decay_Hessian}`**
   (`separableApproximation.tex`, lines 6–29): line 22 applies the mean value theorem between
   `Λ_j x` and `x` inside `Ω`, requiring `IsBlockZeroClosed Ω` (and `UniqueDiffOn ℝ Ω` for unique
   second partials within `Ω`). Counterexample:
   `exists_counterexample_hessianBlock_without_blockZeroClosed`. Sharp repairs:
   `hasDecayingSensitivity_of_hessianBlock_le` and
   `hasDecayingSensitivity_univ_of_hessianBlockUniv_le`.
2. **Missing factor of `2` in `\label{cor:decay_P}` for `V(x) = xᵀ P x`**
   (`separableApproximation.tex`, lines 40–51): the Hessian of `xᵀ P x` is `P + Pᵀ` (`= 2 P` when
   `P` is symmetric), not `P`. Counterexample: `exists_counterexample_isSED_quadValue_unscaled`.
   Sharp repairs: `hasDecayingSensitivity_half_quadValue_of_isSymm` (exact `γ` for `(1/2) xᵀ P x`),
   `hasDecayingSensitivity_quadValue_of_isSymm`, and
   `hasDecayingSensitivity_quadValue_of_isSymmetric` (`2 γ` for `xᵀ P x`).
-/

@[expose] public section

namespace Papers.arxiv_2502_08559

open Filter Finset Function Matrix Set Topology
open scoped Matrix.Norms.L2Operator

namespace DecayingSensitivity

/-! ### 1. Comparison Space `ℒ`, Extended Distance Evaluation, and Function Norms -/

section ComparisonSpace

/-- Membership in the comparison space `ℒ`: continuous, nonnegative, strictly decreasing functions
on `[0, ∞)` tending to `0` at `+∞`. -/
def IsClassL (γ : ℝ → ℝ) : Prop :=
  (∀ τ ≥ 0, 0 ≤ γ τ) ∧ ContinuousOn γ (Set.Ici 0) ∧
    StrictAntiOn γ (Set.Ici 0) ∧ Filter.Tendsto γ Filter.atTop (𝓝 0)

lemma isClassL_def (γ : ℝ → ℝ) :
    IsClassL γ = ((∀ τ ≥ 0, 0 ≤ γ τ) ∧ ContinuousOn γ (Set.Ici 0) ∧
      StrictAntiOn γ (Set.Ici 0) ∧ Filter.Tendsto γ Filter.atTop (𝓝 0)) := rfl

@[simp, grind =] theorem isClassL_iff {γ : ℝ → ℝ} :
    IsClassL γ ↔ (∀ τ ≥ 0, 0 ≤ γ τ) ∧ ContinuousOn γ (Set.Ici 0) ∧
      StrictAntiOn γ (Set.Ici 0) ∧ Filter.Tendsto γ Filter.atTop (𝓝 0) := .rfl

/-- Every `γ ∈ ℒ` is nonnegative on `[0, ∞)`. -/
theorem IsClassL.nonneg {γ : ℝ → ℝ} (hγ : IsClassL γ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ γ τ := hγ.1 τ hτ
/-- Every `γ ∈ ℒ` is continuous on `[0, ∞)`. -/
theorem IsClassL.continuousOn {γ : ℝ → ℝ} (hγ : IsClassL γ) : ContinuousOn γ (Set.Ici 0) := hγ.2.1
/-- Every `γ ∈ ℒ` is strictly decreasing on `[0, ∞)`. -/
theorem IsClassL.strictAntiOn {γ : ℝ → ℝ} (hγ : IsClassL γ) : StrictAntiOn γ (Set.Ici 0) :=
  hγ.2.2.1
/-- Every `γ ∈ ℒ` is antitone on `[0, ∞)`. -/
theorem IsClassL.antitoneOn {γ : ℝ → ℝ} (hγ : IsClassL γ) : AntitoneOn γ (Set.Ici 0) :=
  hγ.strictAntiOn.antitoneOn
/-- Every `γ ∈ ℒ` tends to `0` at `+∞`. -/
theorem IsClassL.tendsto_atTop {γ : ℝ → ℝ} (hγ : IsClassL γ) :
    Filter.Tendsto γ Filter.atTop (𝓝 0) := hγ.2.2.2

/-- Every `γ ∈ ℒ` is strictly positive at every nonnegative real argument `τ ≥ 0`. -/
theorem IsClassL.pos {γ : ℝ → ℝ} (hγ : IsClassL γ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 < γ τ :=
  (hγ.nonneg (τ := τ + 1) (by linarith)).trans_lt
    (hγ.strictAntiOn (Set.mem_Ici.mpr hτ) (Set.mem_Ici.mpr (by linarith)) (by linarith))

/-- Positive pointwise scaling preserves membership in `ℒ`. -/
theorem IsClassL.const_mul {γ : ℝ → ℝ} (hγ : IsClassL γ) {c : ℝ} (hc : 0 < c) :
    IsClassL (fun τ ↦ c * γ τ) :=
  ⟨fun _ hτ ↦ mul_nonneg hc.le (hγ.nonneg hτ), continuousOn_const.mul hγ.continuousOn,
    fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left (hγ.strictAntiOn hx hy hxy) hc,
    by simpa using hγ.tendsto_atTop.const_mul c⟩

/-- Positive scalar multiplication `c • γ` preserves membership in `ℒ`. -/
theorem IsClassL.smul {γ : ℝ → ℝ} (hγ : IsClassL γ) {c : ℝ} (hc : 0 < c) : IsClassL (c • γ) :=
  hγ.const_mul hc

/-- Pointwise lambda-sum of two functions in `ℒ` belongs to `ℒ`. -/
theorem IsClassL.add_fn {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassL γ₁) (h₂ : IsClassL γ₂) :
    IsClassL (fun τ ↦ γ₁ τ + γ₂ τ) :=
  ⟨fun _ hτ ↦ add_nonneg (h₁.nonneg hτ) (h₂.nonneg hτ), h₁.continuousOn.add h₂.continuousOn,
    fun _ hx _ hy hxy ↦ add_lt_add (h₁.strictAntiOn hx hy hxy) (h₂.strictAntiOn hx hy hxy),
    by simpa using h₁.tendsto_atTop.add h₂.tendsto_atTop⟩

/-- Pointwise addition of two functions in `ℒ` belongs to `ℒ`. -/
theorem IsClassL.add {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassL γ₁) (h₂ : IsClassL γ₂) :
    IsClassL (γ₁ + γ₂) := h₁.add_fn h₂

/-- Exponential decay functions `τ ↦ C * ρ ^ τ` with `0 < C` and `ρ ∈ (0, 1)` belong to `ℒ`. -/
theorem isClassL_exp_decay {C ρ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1) :
    IsClassL (fun τ ↦ C * ρ ^ τ) := by
  have hbase : IsClassL (fun τ ↦ ρ ^ τ) :=
    ⟨fun τ _ ↦ Real.rpow_nonneg hρ.1.le τ, (Real.continuous_const_rpow hρ.1.ne').continuousOn,
      fun _ _ _ _ hxy ↦ Real.rpow_lt_rpow_of_exponent_gt hρ.1 hρ.2 hxy,
      tendsto_rpow_atTop_of_base_lt_one ρ (by linarith [hρ.1]) hρ.2⟩
  exact hbase.const_mul hC

/-- Polynomial decay functions `τ ↦ C * (τ + 1) ^ (-α)` with `0 < C` and `0 < α` belong to `ℒ`. -/
theorem isClassL_poly_decay {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    IsClassL (fun τ ↦ C * (τ + 1) ^ (-α)) := by
  have hbase : IsClassL (fun τ ↦ (τ + 1) ^ (-α)) := by
    refine ⟨fun τ hτ ↦ Real.rpow_nonneg (by linarith) (-α), ?_, ?_,
      (tendsto_rpow_neg_atTop hα).comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)⟩
    · refine ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun τ hτ ↦ Or.inl ?_
      have hτ0 : 0 ≤ τ := Set.mem_Ici.mp hτ
      linarith
    · intro x hx y _ hxy
      have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
      dsimp only
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith) α)
        (Real.rpow_lt_rpow (by linarith) (by linarith) hα)
  exact hbase.const_mul hC

/-- Nontrivial positive witness for `IsClassL`. -/
theorem exists_isClassL : ∃ γ : ℝ → ℝ, IsClassL γ :=
  ⟨fun τ ↦ 1 * (1 / 2 : ℝ) ^ τ, isClassL_exp_decay zero_lt_one ⟨by norm_num, by norm_num⟩⟩

/-- Nontrivial negative witness for `IsClassL`. -/
theorem exists_not_isClassL : ∃ γ : ℝ → ℝ, ¬ IsClassL γ :=
  ⟨fun _ ↦ 1, fun h ↦ lt_irrefl (1 : ℝ)
    (h.strictAntiOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one)⟩

/-- Evaluation of `γ : ℝ → ℝ` at an extended natural distance `d : ℕ∞`, returning `0` at `d = ⊤`
and `γ m` at `d = (m : ℕ)`. -/
def evalClassLENat (γ : ℝ → ℝ) (d : ℕ∞) : ℝ := ENat.recTopCoe 0 (fun m : ℕ ↦ γ (m : ℝ)) d
lemma evalClassLENat_def (γ : ℝ → ℝ) (d : ℕ∞) :
    evalClassLENat γ d = ENat.recTopCoe 0 (fun m : ℕ ↦ γ (m : ℝ)) d := rfl
@[simp, grind =] theorem evalClassLENat_top (γ : ℝ → ℝ) : evalClassLENat γ ⊤ = 0 := rfl
@[simp, grind =] theorem evalClassLENat_coe (γ : ℝ → ℝ) (m : ℕ) :
    evalClassLENat γ (m : ℕ) = γ (m : ℝ) := rfl
@[simp, grind =] theorem evalClassLENat_zero (γ : ℝ → ℝ) : evalClassLENat γ 0 = γ 0 := by
  rw [← Nat.cast_zero (R := ℕ∞), evalClassLENat_coe, Nat.cast_zero]
@[simp, grind =] theorem evalClassLENat_one (γ : ℝ → ℝ) : evalClassLENat γ 1 = γ 1 := by
  rw [← Nat.cast_one (R := ℕ∞), evalClassLENat_coe, Nat.cast_one]

/-- Extended distance evaluation of `γ ∈ ℒ` is nonnegative for every `d : ℕ∞`. -/
theorem IsClassL.evalClassLENat_nonneg {γ : ℝ → ℝ} (hγ : IsClassL γ) (d : ℕ∞) :
    0 ≤ evalClassLENat γ d := by
  induction d using ENat.recTopCoe with
  | top => simp
  | coe m => exact hγ.nonneg (Nat.cast_nonneg m)

/-- Extended distance evaluation of `γ ∈ ℒ` is strictly positive if and only if `d ≠ ⊤`. -/
theorem IsClassL.evalClassLENat_pos_iff {γ : ℝ → ℝ} (hγ : IsClassL γ) {d : ℕ∞} :
    0 < evalClassLENat γ d ↔ d ≠ ⊤ := by
  induction d using ENat.recTopCoe with
  | top => simp
  | coe m => simp [hγ.pos (Nat.cast_nonneg m)]

/-- Extended distance evaluation of `γ ∈ ℒ` is antitone on `ℕ∞`. -/
theorem IsClassL.evalClassLENat_anti {γ : ℝ → ℝ} (hγ : IsClassL γ) {d₁ d₂ : ℕ∞} (hd : d₁ ≤ d₂) :
    evalClassLENat γ d₂ ≤ evalClassLENat γ d₁ := by
  induction d₁ using ENat.recTopCoe with
  | top => rw [top_le_iff.mp hd]
  | coe m₁ =>
    induction d₂ using ENat.recTopCoe with
    | top => simpa using hγ.nonneg (Nat.cast_nonneg m₁)
    | coe m₂ =>
      exact hγ.antitoneOn (Set.mem_Ici.mpr (Nat.cast_nonneg m₁))
        (Set.mem_Ici.mpr (Nat.cast_nonneg m₂)) (by exact_mod_cast ENat.natCast_le_natCast.mp hd)

@[simp] theorem evalClassLENat_const_mul (c : ℝ) (γ : ℝ → ℝ) (d : ℕ∞) :
    evalClassLENat (fun τ ↦ c * γ τ) d = c * evalClassLENat γ d := by
  induction d using ENat.recTopCoe <;> simp
@[simp, grind =] theorem evalClassLENat_smul (c : ℝ) (γ : ℝ → ℝ) (d : ℕ∞) :
    evalClassLENat (c • γ) d = c * evalClassLENat γ d := evalClassLENat_const_mul c γ d
@[simp, grind =] theorem evalClassLENat_add (γ₁ γ₂ : ℝ → ℝ) (d : ℕ∞) :
    evalClassLENat (γ₁ + γ₂) d = evalClassLENat γ₁ d + evalClassLENat γ₂ d := by
  induction d using ENat.recTopCoe <;> simp

/-- Pointwise dominance on `[0, ∞)` transfers to `evalClassLENat`. -/
theorem evalClassLENat_mono_fn {γ₁ γ₂ : ℝ → ℝ} (hle : ∀ τ ≥ 0, γ₁ τ ≤ γ₂ τ) (d : ℕ∞) :
    evalClassLENat γ₁ d ≤ evalClassLENat γ₂ d := by
  induction d using ENat.recTopCoe with
  | top => simp
  | coe m => exact hle (m : ℝ) (Nat.cast_nonneg m)

end ComparisonSpace

section SupNorm
variable {α F : Type*} [NormedAddCommGroup F]

/-- Guarded supremum norm `sup_{x ∈ Ω} ‖f x‖` on a subset `Ω : Set α`. -/
noncomputable def supNormOn (Ω : Set α) (f : α → F) : ℝ := sSup ((fun x ↦ ‖f x‖) '' Ω)
lemma supNormOn_def (Ω : Set α) (f : α → F) : supNormOn Ω f = sSup ((fun x ↦ ‖f x‖) '' Ω) := rfl
@[simp, grind =] theorem supNormOn_empty (f : α → F) : supNormOn (∅ : Set α) f = 0 := by
  simp [supNormOn_def]
@[simp, grind =] theorem supNormOn_zero (Ω : Set α) : supNormOn Ω (0 : α → F) = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne <;> simp [supNormOn_def, *]

/-- `supNormOn Ω f` is always nonnegative. -/
theorem supNormOn_nonneg (Ω : Set α) (f : α → F) : 0 ≤ supNormOn Ω f :=
  Real.sSup_nonneg fun _ ⟨x, _, h⟩ ↦ h ▸ norm_nonneg (f x)

/-- Pointwise norm bound by `supNormOn Ω f` when the norm image is bounded above. -/
theorem norm_le_supNormOn {Ω : Set α} {f : α → F}
    (hbdd : BddAbove ((fun x ↦ ‖f x‖) '' Ω)) {x : α} (hx : x ∈ Ω) : ‖f x‖ ≤ supNormOn Ω f :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- `supNormOn Ω f ≤ M` whenever `0 ≤ M` bounds `‖f x‖` at every `x ∈ Ω`. -/
theorem supNormOn_le {Ω : Set α} {f : α → F} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ Ω, ‖f x‖ ≤ M) :
    supNormOn Ω f ≤ M := Real.sSup_le (fun _ ⟨x, hx, h⟩ ↦ h ▸ hf x hx) hM

/-- Subadditivity of `supNormOn` for bounded functions on `Ω`. -/
theorem supNormOn_add_le {Ω : Set α} {f g : α → F}
    (hf : BddAbove ((fun x ↦ ‖f x‖) '' Ω)) (hg : BddAbove ((fun x ↦ ‖g x‖) '' Ω)) :
    supNormOn Ω (f + g) ≤ supNormOn Ω f + supNormOn Ω g :=
  supNormOn_le (add_nonneg (supNormOn_nonneg Ω f) (supNormOn_nonneg Ω g)) fun x hx ↦
    (norm_add_le (f x) (g x)).trans
      (add_le_add (norm_le_supNormOn hf hx) (norm_le_supNormOn hg hx))

/-- Real scalar homogeneity of `supNormOn`. -/
theorem supNormOn_smul [NormedSpace ℝ F] (Ω : Set α) (c : ℝ) (f : α → F) :
    supNormOn Ω (c • f) = |c| * supNormOn Ω f := by
  rw [supNormOn_def, supNormOn_def]
  have himg : ((fun x ↦ ‖(c • f) x‖) '' Ω) = (|c| * ·) '' ((fun x ↦ ‖f x‖) '' Ω) := by
    ext y; simp [Pi.smul_apply, norm_smul, Set.mem_image]
  rw [himg, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]; rfl

end SupNorm

section C1Norm
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Guarded `C¹(Ω)` norm `‖f‖_{∞, Ω} + sup_{x ∈ Ω} ‖Df|_Ω(x)‖`. -/
noncomputable def c1NormOn (Ω : Set E) (f : E → F) : ℝ :=
  supNormOn Ω f + sSup ((fun x ↦ ‖fderivWithin ℝ f Ω x‖) '' Ω)
lemma c1NormOn_def (Ω : Set E) (f : E → F) :
    c1NormOn Ω f = supNormOn Ω f + sSup ((fun x ↦ ‖fderivWithin ℝ f Ω x‖) '' Ω) := rfl
/-- Representation of `c1NormOn` as `supNormOn Ω f + supNormOn Ω (fderivWithin ℝ f Ω)`. -/
theorem c1NormOn_eq_add_supNormOn_fderivWithin (Ω : Set E) (f : E → F) :
    c1NormOn Ω f = supNormOn Ω f + supNormOn Ω (fderivWithin ℝ f Ω) := rfl

@[simp, grind =] theorem c1NormOn_empty (f : E → F) : c1NormOn (∅ : Set E) f = 0 := by
  simp [c1NormOn_eq_add_supNormOn_fderivWithin]
@[simp, grind =] theorem c1NormOn_zero (Ω : Set E) : c1NormOn Ω (0 : E → F) = 0 := by
  rw [c1NormOn_eq_add_supNormOn_fderivWithin, supNormOn_zero, zero_add]
  rcases Ω.eq_empty_or_nonempty with rfl | hne <;> simp [supNormOn_def, *]

/-- `c1NormOn Ω f` is always nonnegative. -/
theorem c1NormOn_nonneg (Ω : Set E) (f : E → F) : 0 ≤ c1NormOn Ω f :=
  add_nonneg (supNormOn_nonneg Ω f) (supNormOn_nonneg Ω (fderivWithin ℝ f Ω))
/-- `supNormOn Ω f` is bounded above by `c1NormOn Ω f`. -/
theorem supNormOn_le_c1NormOn (Ω : Set E) (f : E → F) : supNormOn Ω f ≤ c1NormOn Ω f :=
  le_add_of_nonneg_right (supNormOn_nonneg Ω (fderivWithin ℝ f Ω))

/-- Pointwise bound `‖f x‖ ≤ c1NormOn Ω f` under `BddAbove`. -/
theorem norm_le_c1NormOn {Ω : Set E} {f : E → F}
    (hbdd : BddAbove ((fun x ↦ ‖f x‖) '' Ω)) {x : E} (hx : x ∈ Ω) : ‖f x‖ ≤ c1NormOn Ω f :=
  (norm_le_supNormOn hbdd hx).trans (supNormOn_le_c1NormOn Ω f)

/-- Pointwise derivative bound `‖fderivWithin ℝ f Ω x‖ ≤ c1NormOn Ω f` under `BddAbove`. -/
theorem norm_fderivWithin_le_c1NormOn {Ω : Set E} {f : E → F}
    (hbdd : BddAbove ((fun x ↦ ‖fderivWithin ℝ f Ω x‖) '' Ω)) {x : E} (hx : x ∈ Ω) :
    ‖fderivWithin ℝ f Ω x‖ ≤ c1NormOn Ω f :=
  (norm_le_supNormOn hbdd hx).trans (le_add_of_nonneg_left (supNormOn_nonneg Ω f))

/-- Upper bound for `c1NormOn` from pointwise value and derivative bounds. -/
theorem c1NormOn_le {Ω : Set E} {f : E → F} {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hf₀ : ∀ x ∈ Ω, ‖f x‖ ≤ M₀) (hf₁ : ∀ x ∈ Ω, ‖fderivWithin ℝ f Ω x‖ ≤ M₁) :
    c1NormOn Ω f ≤ M₀ + M₁ := add_le_add (supNormOn_le hM₀ hf₀) (supNormOn_le hM₁ hf₁)

/-- Subadditivity of `c1NormOn` on a domain with unique differentials. -/
theorem c1NormOn_add_le {Ω : Set E} (hU : UniqueDiffOn ℝ Ω) {f g : E → F}
    (hdf : DifferentiableOn ℝ f Ω) (hdg : DifferentiableOn ℝ g Ω)
    (hbf : BddAbove ((fun x ↦ ‖f x‖) '' Ω)) (hbg : BddAbove ((fun x ↦ ‖g x‖) '' Ω))
    (hbdf : BddAbove ((fun x ↦ ‖fderivWithin ℝ f Ω x‖) '' Ω))
    (hbdg : BddAbove ((fun x ↦ ‖fderivWithin ℝ g Ω x‖) '' Ω)) :
    c1NormOn Ω (f + g) ≤ c1NormOn Ω f + c1NormOn Ω g := by
  have h0 := supNormOn_add_le hbf hbg
  have h1 : supNormOn Ω (fderivWithin ℝ (f + g) Ω) ≤
      supNormOn Ω (fderivWithin ℝ f Ω) + supNormOn Ω (fderivWithin ℝ g Ω) := by
    refine supNormOn_le (add_nonneg (supNormOn_nonneg _ _) (supNormOn_nonneg _ _)) fun x hx ↦ ?_
    rw [fderivWithin_add (hU x hx) (hdf x hx) (hdg x hx)]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_le_supNormOn hbdf hx) (norm_le_supNormOn hbdg hx))
  rw [c1NormOn_eq_add_supNormOn_fderivWithin, c1NormOn_eq_add_supNormOn_fderivWithin,
    c1NormOn_eq_add_supNormOn_fderivWithin]; linarith

/-- Real scalar homogeneity of `c1NormOn` on a domain with unique differentials. -/
theorem c1NormOn_smul {Ω : Set E} (hU : UniqueDiffOn ℝ Ω) (c : ℝ) (f : E → F) :
    c1NormOn Ω (c • f) = |c| * c1NormOn Ω f := by
  rw [c1NormOn_eq_add_supNormOn_fderivWithin, c1NormOn_eq_add_supNormOn_fderivWithin,
    supNormOn_smul, mul_add]; congr 1
  have himg : ((fun x ↦ ‖fderivWithin ℝ (c • f) Ω x‖) '' Ω) =
      ((fun x ↦ ‖(c • fderivWithin ℝ f Ω) x‖) '' Ω) := by
    ext y; simp only [Set.mem_image, Pi.smul_apply]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, by rwa [← fderivWithin_const_smul_field c (hU x hx)]⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, by rwa [fderivWithin_const_smul_field c (hU x hx)]⟩⟩
  rw [← supNormOn_smul]; simp only [supNormOn_def, himg]

/-- A `C¹` function on a compact domain with unique differentials has bounded value and derivative
norms, so `c1NormOn Ω f` dominates both pointwise on `Ω`. -/
theorem contDiffOn_c1NormOn_bounds {Ω : Set E} (hK : IsCompact Ω) (hU : UniqueDiffOn ℝ Ω)
    {f : E → F} (hf : ContDiffOn ℝ 1 f Ω) :
    BddAbove ((fun x ↦ ‖f x‖) '' Ω) ∧ BddAbove ((fun x ↦ ‖fderivWithin ℝ f Ω x‖) '' Ω) ∧
      (∀ x ∈ Ω, ‖f x‖ ≤ c1NormOn Ω f) ∧ (∀ x ∈ Ω, ‖fderivWithin ℝ f Ω x‖ ≤ c1NormOn Ω f) := by
  have hb₀ := (hK.image_of_continuousOn hf.continuousOn.norm).bddAbove
  have hb₁ := (hK.image_of_continuousOn (hf.continuousOn_fderivWithin hU le_rfl).norm).bddAbove
  exact ⟨hb₀, hb₁, fun _ hx ↦ norm_le_c1NormOn hb₀ hx,
    fun _ hx ↦ norm_fderivWithin_le_c1NormOn hb₁ hx⟩

end C1Norm

/-! ### 2. Multi-Agent Block State Space and Coordinate Zeroing -/

/-- Combined Euclidean state space `ℝ^{n₁} ×₂ ⋯ ×₂ ℝ^{n_s}` of `s` agents with block dimensions
`n : Fin s → ℕ`, equipped with the joint `ℓ²` norm. -/
abbrev AgentState {s : ℕ} (n : Fin s → ℕ) : Type :=
  PiLp 2 (fun j : Fin s ↦ EuclideanSpace ℝ (Fin (n j)))

section BlockStateSpace
variable {s : ℕ} {n : Fin s → ℕ}

/-- Squared Euclidean norm decomposition across agent subsystems. -/
theorem agentState_norm_sq (x : AgentState n) : ‖x‖ ^ 2 = ∑ j : Fin s, ‖x j‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ x
/-- Each subsystem state has norm at most the joint state norm. -/
theorem norm_block_le (x : AgentState n) (j : Fin s) : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j

/-- Canonical linear isometry between `AgentState n` and `EuclideanSpace ℝ (Σ j, Fin (n j))`. -/
noncomputable def agentStateSigmaEquiv :
    AgentState n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun j (_ : Fin (n j)) ↦ ℝ)).symm
lemma agentStateSigmaEquiv_def :
    agentStateSigmaEquiv (n := n) =
      (LinearIsometryEquiv.piLpCurry ℝ 2 (fun j (_ : Fin (n j)) ↦ ℝ)).symm := rfl
@[simp, grind =] theorem agentStateSigmaEquiv_apply (x : AgentState n)
    (p : Σ j : Fin s, Fin (n j)) : (agentStateSigmaEquiv x).ofLp p = (x p.1).ofLp p.2 := rfl
@[simp, grind =] theorem agentStateSigmaEquiv_symm_apply
    (y : EuclideanSpace ℝ (Σ j : Fin s, Fin (n j))) (j : Fin s) (r : Fin (n j)) :
    ((agentStateSigmaEquiv (n := n)).symm y j).ofLp r = y.ofLp ⟨j, r⟩ := rfl

/-- Canonical linear isometry flattening `AgentState n` onto `EuclideanSpace ℝ (Fin (∑ j, n j))`
via `finSigmaFinEquiv`. -/
noncomputable def agentStateFlatEquiv :
    AgentState n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (∑ j : Fin s, n j)) :=
  agentStateSigmaEquiv.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSigmaFinEquiv)
lemma agentStateFlatEquiv_def :
    agentStateFlatEquiv (n := n) =
      agentStateSigmaEquiv.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSigmaFinEquiv) := rfl
@[simp, grind =] theorem agentStateFlatEquiv_apply_finSigmaFinEquiv (x : AgentState n)
    (j : Fin s) (r : Fin (n j)) :
    (agentStateFlatEquiv x).ofLp (finSigmaFinEquiv ⟨j, r⟩) = (x j).ofLp r := by
  simp [agentStateFlatEquiv_def, Equiv.piCongrLeft']
@[simp, grind =] theorem agentStateFlatEquiv_symm_apply
    (y : EuclideanSpace ℝ (Fin (∑ j : Fin s, n j))) (j : Fin s) (r : Fin (n j)) :
    ((agentStateFlatEquiv (n := n)).symm y j).ofLp r = y.ofLp (finSigmaFinEquiv ⟨j, r⟩) := by
  simp [agentStateFlatEquiv_def, Equiv.piCongrLeft']

/-- Replace block `i` of `x : AgentState n` with `z : EuclideanSpace ℝ (Fin (n i))`. -/
def updateBlock (x : AgentState n) (i : Fin s) (z : EuclideanSpace ℝ (Fin (n i))) : AgentState n :=
  WithLp.toLp 2 (Function.update x.ofLp i z)
lemma updateBlock_def (x : AgentState n) (i : Fin s) (z : EuclideanSpace ℝ (Fin (n i))) :
    updateBlock x i z = WithLp.toLp 2 (Function.update x.ofLp i z) := rfl
@[simp, grind =] theorem updateBlock_same (x : AgentState n) (i : Fin s)
    (z : EuclideanSpace ℝ (Fin (n i))) : updateBlock x i z i = z := by simp [updateBlock_def]
@[simp, grind =] theorem updateBlock_ne (x : AgentState n) {i j : Fin s}
    (z : EuclideanSpace ℝ (Fin (n i))) (h : j ≠ i) : updateBlock x i z j = x j := by
  simp [updateBlock_def, h]
@[simp, grind =] theorem updateBlock_self (x : AgentState n) (i : Fin s) :
    updateBlock x i (x i) = x := by ext j r; rcases eq_or_ne j i with rfl | hji <;> simp [*]
@[simp, grind =] theorem updateBlock_idem (x : AgentState n) (i : Fin s)
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n i))) :
    updateBlock (updateBlock x i z₁) i z₂ = updateBlock x i z₂ := by
  ext j r; rcases eq_or_ne j i with rfl | hji <;> simp [*]

/-- Updating distinct agent blocks commutes. -/
theorem updateBlock_comm {i j : Fin s} (hij : i ≠ j) (x : AgentState n)
    (zi : EuclideanSpace ℝ (Fin (n i))) (zj : EuclideanSpace ℝ (Fin (n j))) :
    updateBlock (updateBlock x i zi) j zj = updateBlock (updateBlock x j zj) i zi := by
  ext k r; rcases eq_or_ne k i with rfl | hki
  · simp [hij]
  · rcases eq_or_ne k j with rfl | hkj <;> simp [*]

@[simp, grind =] theorem norm_sub_updateBlock (x : AgentState n) (i : Fin s)
    (z : EuclideanSpace ℝ (Fin (n i))) : ‖x - updateBlock x i z‖ = ‖x i - z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), agentState_norm_sq]
  have hsum : ∑ j : Fin s, ‖(x - updateBlock x i z) j‖ ^ 2 = ‖(x - updateBlock x i z) i‖ ^ 2 :=
    Fintype.sum_eq_single i fun k hki ↦ by simp [hki]
  rw [hsum]; simp

@[simp, grind =] theorem norm_updateBlock_sub (x : AgentState n) (i : Fin s)
    (z : EuclideanSpace ℝ (Fin (n i))) : ‖updateBlock x i z - x‖ = ‖z - x i‖ := by
  rw [norm_sub_rev, norm_sub_updateBlock, norm_sub_rev]

/-- Continuous linear projection `Λ_j` setting agent block `j` to `0` and leaving `i ≠ j`
unchanged. -/
noncomputable def blockZero (j : Fin s) : AgentState n →L[ℝ] AgentState n :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (Function.update x.ofLp j 0)
      map_add' := fun x y ↦ by
        ext k r; rcases eq_or_ne k j with rfl | hkj <;> simp [Function.update, *]
      map_smul' := fun c x ↦ by
        ext k r; rcases eq_or_ne k j with rfl | hkj <;> simp [Function.update, *] }
    1 (fun x ↦ by
      dsimp only
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), agentState_norm_sq,
        agentState_norm_sq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rcases eq_or_ne k j with rfl | hkj <;> simp [*])

lemma blockZero_def (j : Fin s) (x : AgentState n) :
    blockZero j x = WithLp.toLp 2 (Function.update x.ofLp j 0) := rfl
@[simp, grind =] theorem updateBlock_zero_eq_blockZero (x : AgentState n) (j : Fin s) :
    updateBlock x j 0 = blockZero j x := rfl
@[simp, grind =] theorem blockZero_same (j : Fin s) (x : AgentState n) : blockZero j x j = 0 := by
  simp [blockZero_def]
@[simp, grind =] theorem blockZero_ne {j i : Fin s} (x : AgentState n) (h : i ≠ j) :
    blockZero j x i = x i := by simp [blockZero_def, h]

/-- `blockZero j` is norm-nonexpansive on `AgentState n`. -/
theorem norm_blockZero_apply_le (j : Fin s) (x : AgentState n) : ‖blockZero j x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), agentState_norm_sq, agentState_norm_sq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases eq_or_ne k j with rfl | hkj <;> simp [*]

/-- The operator norm of `blockZero j` is at most `1`. -/
theorem opNorm_blockZero_le (j : Fin s) : ‖(blockZero j : AgentState n →L[ℝ] AgentState n)‖ ≤ 1 :=
  (blockZero j).opNorm_le_bound zero_le_one fun x ↦ by simpa using norm_blockZero_apply_le j x

@[simp, grind =] theorem blockZero_idem (j : Fin s) (x : AgentState n) :
    blockZero j (blockZero j x) = blockZero j x := by
  rw [← updateBlock_zero_eq_blockZero, ← updateBlock_zero_eq_blockZero, updateBlock_idem]

/-- Coordinate-zeroing projections `blockZero i` and `blockZero j` commute. -/
theorem blockZero_comm (i j : Fin s) (x : AgentState n) :
    blockZero i (blockZero j x) = blockZero j (blockZero i x) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [← updateBlock_zero_eq_blockZero, ← updateBlock_zero_eq_blockZero,
      ← updateBlock_zero_eq_blockZero, ← updateBlock_zero_eq_blockZero]
    exact updateBlock_comm hij.symm x 0 0

@[simp, grind =] theorem norm_sub_blockZero (x : AgentState n) (j : Fin s) :
    ‖x - blockZero j x‖ = ‖x j‖ := by simpa using norm_sub_updateBlock x j 0
@[simp, grind =] theorem blockZero_updateBlock_same (x : AgentState n) (j : Fin s)
    (z : EuclideanSpace ℝ (Fin (n j))) : blockZero j (updateBlock x j z) = blockZero j x := by
  rw [← updateBlock_zero_eq_blockZero, updateBlock_idem, updateBlock_zero_eq_blockZero]
theorem blockZero_updateBlock_of_ne {i j : Fin s} (hij : i ≠ j) (x : AgentState n)
    (z : EuclideanSpace ℝ (Fin (n i))) :
    blockZero j (updateBlock x i z) = updateBlock (blockZero j x) i z := by
  rw [← updateBlock_zero_eq_blockZero, ← updateBlock_zero_eq_blockZero, updateBlock_comm hij]

/-- Continuous linear coordinate-subset projection retaining blocks `i ∈ u` and zeroing `i ∉ u`. -/
noncomputable def subsetZero (u : Finset (Fin s)) : AgentState n →L[ℝ] AgentState n :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin s ↦ if i ∈ u then x i else 0)
      map_add' := fun x y ↦ by ext i r; by_cases hi : i ∈ u <;> simp [hi]
      map_smul' := fun c x ↦ by ext i r; by_cases hi : i ∈ u <;> simp [hi] }
    1 (fun x ↦ by
      dsimp only
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), agentState_norm_sq,
        agentState_norm_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ u <;> simp [hi])

lemma subsetZero_def (u : Finset (Fin s)) (x : AgentState n) :
    subsetZero u x = WithLp.toLp 2 (fun i : Fin s ↦ if i ∈ u then x i else 0) := rfl
theorem subsetZero_apply (u : Finset (Fin s)) (x : AgentState n) (i : Fin s) :
    subsetZero u x i = if i ∈ u then x i else 0 := rfl
@[simp, grind =] theorem subsetZero_apply_of_mem {u : Finset (Fin s)} {i : Fin s} (hi : i ∈ u)
    (x : AgentState n) : subsetZero u x i = x i := by simp [subsetZero_apply, hi]
@[simp, grind =] theorem subsetZero_apply_of_notMem {u : Finset (Fin s)} {i : Fin s} (hi : i ∉ u)
    (x : AgentState n) : subsetZero u x i = 0 := by simp [subsetZero_apply, hi]
@[simp, grind =] theorem subsetZero_univ (x : AgentState n) : subsetZero Finset.univ x = x := by
  ext i r; simp
@[simp, grind =] theorem subsetZero_empty (x : AgentState n) :
    subsetZero (∅ : Finset (Fin s)) x = 0 := by ext i r; simp
@[simp, grind =] theorem blockZero_subsetZero (j : Fin s) (u : Finset (Fin s)) (x : AgentState n) :
    blockZero j (subsetZero u x) = subsetZero (u.erase j) x := by
  ext i r; rcases eq_or_ne i j with rfl | hij <;> simp [subsetZero_apply, *]
@[simp, grind =] theorem subsetZero_blockZero (u : Finset (Fin s)) (j : Fin s) (x : AgentState n) :
    subsetZero u (blockZero j x) = subsetZero (u.erase j) x := by
  ext i r; rcases eq_or_ne i j with rfl | hij <;> simp [subsetZero_apply, *]
@[simp, grind =] theorem subsetZero_subsetZero (u v : Finset (Fin s)) (x : AgentState n) :
    subsetZero u (subsetZero v x) = subsetZero (u ∩ v) x := by
  ext i r; by_cases hi : i ∈ u <;> by_cases hv : i ∈ v <;> simp [hi, hv]

/-- Inserting `i` into `u` updates block `i` of `subsetZero u x` to `x i`. -/
theorem subsetZero_insert (i : Fin s) (u : Finset (Fin s)) (x : AgentState n) :
    subsetZero (insert i u) x = updateBlock (subsetZero u x) i (x i) := by
  ext k r; rcases eq_or_ne k i with rfl | hki <;> simp [subsetZero_apply, *]

/-- `subsetZero u` is norm-nonexpansive on `AgentState n`. -/
theorem norm_subsetZero_apply_le (u : Finset (Fin s)) (x : AgentState n) :
    ‖subsetZero u x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), agentState_norm_sq, agentState_norm_sq]
  refine Finset.sum_le_sum fun i _ ↦ ?_; by_cases hi : i ∈ u <;> simp [hi]

/-- The operator norm of `subsetZero u` is at most `1`. -/
theorem opNorm_subsetZero_le (u : Finset (Fin s)) :
    ‖(subsetZero u : AgentState n →L[ℝ] AgentState n)‖ ≤ 1 :=
  (subsetZero u).opNorm_le_bound zero_le_one fun x ↦ by simpa using norm_subsetZero_apply_le u x

/-- Anchored substitution `(x_u; c)`, selecting `x i` for `i ∈ u` and `c i` for `i ∉ u`. -/
def anchorSubst (u : Finset (Fin s)) (x c : AgentState n) : AgentState n :=
  WithLp.toLp 2 (fun i : Fin s ↦ if i ∈ u then x i else c i)
lemma anchorSubst_def (u : Finset (Fin s)) (x c : AgentState n) :
    anchorSubst u x c = WithLp.toLp 2 (fun i : Fin s ↦ if i ∈ u then x i else c i) := rfl
theorem anchorSubst_apply (u : Finset (Fin s)) (x c : AgentState n) (i : Fin s) :
    anchorSubst u x c i = if i ∈ u then x i else c i := rfl
@[simp, grind =] theorem anchorSubst_apply_of_mem {u : Finset (Fin s)} {i : Fin s} (hi : i ∈ u)
    (x c : AgentState n) : anchorSubst u x c i = x i := by simp [anchorSubst_apply, hi]
@[simp, grind =] theorem anchorSubst_apply_of_notMem {u : Finset (Fin s)} {i : Fin s} (hi : i ∉ u)
    (x c : AgentState n) : anchorSubst u x c i = c i := by simp [anchorSubst_apply, hi]
@[simp, grind =] theorem anchorSubst_zero (u : Finset (Fin s)) (x : AgentState n) :
    anchorSubst u x 0 = subsetZero u x := by ext i r; by_cases hi : i ∈ u <;> simp [hi]
@[simp, grind =] theorem anchorSubst_univ (x c : AgentState n) :
    anchorSubst Finset.univ x c = x := by ext i r; simp
@[simp, grind =] theorem anchorSubst_empty (x c : AgentState n) :
    anchorSubst (∅ : Finset (Fin s)) x c = c := by ext i r; simp
@[simp, grind =] theorem anchorSubst_self (u : Finset (Fin s)) (x : AgentState n) :
    anchorSubst u x x = x := by ext i r; by_cases hi : i ∈ u <;> simp [hi]

/-- Decomposition of anchored substitution into complementary `subsetZero` projections. -/
theorem anchorSubst_eq_add_subsetZero (u : Finset (Fin s)) (x c : AgentState n) :
    anchorSubst u x c = subsetZero u x + subsetZero uᶜ c := by
  ext i r; by_cases hi : i ∈ u <;> simp [hi]

/-- Inserting `i` into `u` updates block `i` of `anchorSubst u x c` to `x i`. -/
theorem anchorSubst_insert (i : Fin s) (u : Finset (Fin s)) (x c : AgentState n) :
    anchorSubst (insert i u) x c = updateBlock (anchorSubst u x c) i (x i) := by
  ext k r; rcases eq_or_ne k i with rfl | hki <;> simp [anchorSubst_apply, *]

/-- Erasing `j` from `u` updates block `j` of `anchorSubst u x c` to the anchor block `c j`. -/
theorem anchorSubst_erase (j : Fin s) (u : Finset (Fin s)) (x c : AgentState n) :
    anchorSubst (u.erase j) x c = updateBlock (anchorSubst u x c) j (c j) := by
  ext k r; rcases eq_or_ne k j with rfl | hkj <;> simp [anchorSubst_apply, *]

/-- Closure of a domain `Ω ⊆ AgentState n` under all single-subsystem coordinate zeroings. -/
def IsBlockZeroClosed (Ω : Set (AgentState n)) : Prop := ∀ j : Fin s, ∀ x ∈ Ω, blockZero j x ∈ Ω
lemma isBlockZeroClosed_def (Ω : Set (AgentState n)) :
    IsBlockZeroClosed Ω = ∀ j : Fin s, ∀ x ∈ Ω, blockZero j x ∈ Ω := rfl
@[simp, grind =] theorem isBlockZeroClosed_iff {Ω : Set (AgentState n)} :
    IsBlockZeroClosed Ω ↔ ∀ j : Fin s, ∀ x ∈ Ω, blockZero j x ∈ Ω := .rfl

variable (n) in
/-- Centered hypercube `[-R, R]^n` inside `AgentState n`. -/
def agentCube (R : ℝ) : Set (AgentState n) :=
  {x | ∀ j : Fin s, ∀ r : Fin (n j), (x j).ofLp r ∈ Set.Icc (-R) R}
variable (n) in
lemma agentCube_def (R : ℝ) :
    agentCube n R = {x | ∀ j : Fin s, ∀ r : Fin (n j), (x j).ofLp r ∈ Set.Icc (-R) R} := rfl
@[simp, grind =] theorem mem_agentCube_iff {R : ℝ} {x : AgentState n} :
    x ∈ agentCube n R ↔ ∀ j : Fin s, ∀ r : Fin (n j), (x j).ofLp r ∈ Set.Icc (-R) R := .rfl

/-- The ambient space `Set.univ` is closed under block zeroing. -/
theorem isBlockZeroClosed_univ : IsBlockZeroClosed (Set.univ : Set (AgentState n)) :=
  fun _ _ _ ↦ trivial
/-- The empty set is closed under block zeroing. -/
theorem isBlockZeroClosed_empty : IsBlockZeroClosed (∅ : Set (AgentState n)) :=
  fun _ _ hx ↦ hx.elim

/-- Every centered Euclidean closed ball `Metric.closedBall 0 R` is closed under block zeroing. -/
theorem isBlockZeroClosed_closedBall (R : ℝ) :
    IsBlockZeroClosed (Metric.closedBall (0 : AgentState n) R) := fun j x hx ↦ by
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  exact (norm_blockZero_apply_le j x).trans hx

/-- Every centered hypercube `agentCube n R` is closed under block zeroing. -/
theorem isBlockZeroClosed_agentCube (R : ℝ) : IsBlockZeroClosed (agentCube n R) := by
  intro j x hx k r; rcases eq_or_ne k j with rfl | hkj
  · have hkr := hx k r
    simp only [blockZero_same, WithLp.ofLp_zero, Pi.zero_apply, Set.mem_Icc] at hkr ⊢
    exact ⟨by linarith [hkr.1, hkr.2], by linarith [hkr.1, hkr.2]⟩
  · simpa [hkj] using hx k r

/-- For `0 ≤ R`, the origin belongs to `agentCube n R`. -/
theorem zero_mem_agentCube {R : ℝ} (hR : 0 ≤ R) : (0 : AgentState n) ∈ agentCube n R :=
  fun _ _ ↦ ⟨neg_nonpos.mpr hR, hR⟩
/-- Every hypercube `agentCube n R` is convex. -/
theorem convex_agentCube (R : ℝ) : Convex ℝ (agentCube n R) :=
  fun _ hx _ hy _ _ ha hb hab j r ↦ convex_Icc (-R) R (hx j r) (hy j r) ha hb hab

/-- Every hypercube `agentCube n R` is compact. -/
theorem isCompact_agentCube (R : ℝ) : IsCompact (agentCube n R) := by
  have heq : agentCube n R =
      agentStateFlatEquiv ⁻¹' (WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ ↦ Set.Icc (-R) R)) := by
    ext x
    simp only [mem_agentCube_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h k ↦ by obtain ⟨⟨j, r⟩, rfl⟩ := finSigmaFinEquiv.surjective k; simpa using h j r,
      fun h j r ↦ by simpa using h (finSigmaFinEquiv ⟨j, r⟩)⟩
  rw [heq]
  exact agentStateFlatEquiv.toHomeomorph.isCompact_preimage.mpr
    ((PiLp.homeomorph 2 (fun _ : Fin (∑ j, n j) ↦ ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))

/-- For `0 < R`, `agentCube n R` has unique differentials (`UniqueDiffOn ℝ (agentCube n R)`). -/
theorem uniqueDiffOn_agentCube {R : ℝ} (hR : 0 < R) : UniqueDiffOn ℝ (agentCube n R) := by
  let e : AgentState n ≃L[ℝ] (Fin (∑ j : Fin s, n j) → ℝ) :=
    agentStateFlatEquiv.toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (∑ j, n j) ↦ ℝ))
  have heq : agentCube n R = e.symm '' Set.pi Set.univ (fun _ ↦ Set.Icc (-R) R) := by
    ext x; refine ⟨fun h ↦ ⟨e x, fun k _ ↦ ?_, e.symm_apply_apply x⟩, ?_⟩
    · obtain ⟨⟨j, r⟩, rfl⟩ := finSigmaFinEquiv.surjective k; simpa [e] using h j r
    · rintro ⟨y, hy, rfl⟩ j r; simpa [e] using hy (finSigmaFinEquiv ⟨j, r⟩) trivial
  rw [heq]
  exact e.symm.uniqueDiffOn_image (UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc (by linarith))

/-- Any domain closed under `blockZero` is closed under `subsetZero u` for every `u`. -/
theorem IsBlockZeroClosed.subsetZero_mem {Ω : Set (AgentState n)} (hΩ : IsBlockZeroClosed Ω)
    {x : AgentState n} (hx : x ∈ Ω) (u : Finset (Fin s)) : subsetZero u x ∈ Ω := by
  suffices ∀ v : Finset (Fin s), subsetZero vᶜ x ∈ Ω by simpa only [compl_compl] using this uᶜ
  intro v; induction v using Finset.induction with
  | empty => simpa using hx
  | insert j w _ ih =>
    have hc : (insert j w)ᶜ = wᶜ.erase j := by ext k; simp
    rw [hc, ← blockZero_subsetZero]; exact hΩ j _ ih

/-- Every nonempty domain closed under `blockZero` contains the origin `0`. -/
theorem IsBlockZeroClosed.zero_mem {Ω : Set (AgentState n)} (hne : Ω.Nonempty)
    (hΩ : IsBlockZeroClosed Ω) : (0 : AgentState n) ∈ Ω := by
  obtain ⟨x, hx⟩ := hne; simpa using hΩ.subsetZero_mem hx ∅

end BlockStateSpace

/-! ### 3. Influence Maps and `γ`-Decaying Sensitivity -/

section DecayingSensitivityDef
variable {s : ℕ} {n : Fin s → ℕ}

/-- Subsystem influence map `g_j(x) = V(x) - V(Λ_j x)` comparing `V(x)` against anchor `0` in
agent block `j`. -/
noncomputable def influenceMap (V : AgentState n → ℝ) (j : Fin s) (x : AgentState n) : ℝ :=
  V x - V (blockZero j x)
lemma influenceMap_def (V : AgentState n → ℝ) (j : Fin s) (x : AgentState n) :
    influenceMap V j x = V x - V (blockZero j x) := rfl
@[simp, grind =] theorem influenceMap_blockZero_self (V : AgentState n → ℝ) (j : Fin s)
    (x : AgentState n) : influenceMap V j (blockZero j x) = 0 := by simp [influenceMap_def]
@[simp, grind =] theorem influenceMap_zero_state (V : AgentState n → ℝ) (j : Fin s) :
    influenceMap V j 0 = 0 := by simp [influenceMap_def]
@[simp] theorem influenceMap_const (c : ℝ) (j : Fin s) (x : AgentState n) :
    influenceMap (fun _ : AgentState n ↦ c) j x = 0 := by simp [influenceMap_def]
@[simp, grind =] theorem influenceMap_subsetZero_of_notMem (V : AgentState n → ℝ)
    {u : Finset (Fin s)} {j : Fin s} (hj : j ∉ u) (x : AgentState n) :
    influenceMap V j (subsetZero u x) = 0 := by
  simp [influenceMap_def, Finset.erase_eq_of_notMem hj]
theorem influenceMap_add (V₁ V₂ : AgentState n → ℝ) (j : Fin s) (x : AgentState n) :
    influenceMap (fun y ↦ V₁ y + V₂ y) j x = influenceMap V₁ j x + influenceMap V₂ j x := by
  simp only [influenceMap_def]; ring
theorem influenceMap_const_mul (c : ℝ) (V : AgentState n → ℝ) (j : Fin s) (x : AgentState n) :
    influenceMap (fun y ↦ c * V y) j x = c * influenceMap V j x := by
  simp only [influenceMap_def]; ring

/-- **Fundamental symmetry identity for mixed coordinate zeroing**: for any `V`, `i`, `j`, and `w`,
`g_j(w) - g_j(Λ_i w) = g_i(w) - g_i(Λ_j w)`. -/
theorem influenceMap_sub_blockZero_comm (V : AgentState n → ℝ) (i j : Fin s) (w : AgentState n) :
    influenceMap V j w - influenceMap V j (blockZero i w) =
      influenceMap V i w - influenceMap V i (blockZero j w) := by
  rw [influenceMap_def, influenceMap_def, influenceMap_def, influenceMap_def, blockZero_comm j i w]
  ring

/-- A function `V : AgentState n → ℝ` has `γ`-decaying sensitivity with respect to `G` on `Ω` if
`γ ∈ ℒ` and, for all `i ≠ j` and `x ∈ Ω`, `influenceMap V j` is Lipschitz in block `i` at `x`
within `Ω` with constant `γ(edist_G(i, j)) * ‖x j‖`. -/
def HasDecayingSensitivity (G : Digraph (Fin s)) (Ω : Set (AgentState n)) (γ : ℝ → ℝ)
    (V : AgentState n → ℝ) : Prop :=
  IsClassL γ ∧ ∀ i j : Fin s, i ≠ j → ∀ x ∈ Ω, ∀ z_i : EuclideanSpace ℝ (Fin (n i)),
    updateBlock x i z_i ∈ Ω →
      |influenceMap V j x - influenceMap V j (updateBlock x i z_i)| ≤
        evalClassLENat γ (G.edist i j) * ‖x j‖ * ‖x i - z_i‖

lemma hasDecayingSensitivity_def (G : Digraph (Fin s)) (Ω : Set (AgentState n)) (γ : ℝ → ℝ)
    (V : AgentState n → ℝ) :
    HasDecayingSensitivity G Ω γ V =
      (IsClassL γ ∧ ∀ i j : Fin s, i ≠ j → ∀ x ∈ Ω, ∀ z_i : EuclideanSpace ℝ (Fin (n i)),
        updateBlock x i z_i ∈ Ω →
          |influenceMap V j x - influenceMap V j (updateBlock x i z_i)| ≤
            evalClassLENat γ (G.edist i j) * ‖x j‖ * ‖x i - z_i‖) := rfl

@[grind =] theorem hasDecayingSensitivity_iff {G : Digraph (Fin s)} {Ω : Set (AgentState n)}
    {γ : ℝ → ℝ} {V : AgentState n → ℝ} :
    HasDecayingSensitivity G Ω γ V ↔
      IsClassL γ ∧ ∀ i j : Fin s, i ≠ j → ∀ x ∈ Ω, ∀ z_i : EuclideanSpace ℝ (Fin (n i)),
        updateBlock x i z_i ∈ Ω →
          |influenceMap V j x - influenceMap V j (updateBlock x i z_i)| ≤
            evalClassLENat γ (G.edist i j) * ‖x j‖ * ‖x i - z_i‖ := .rfl

/-- `HasDecayingSensitivity` implies `IsClassL γ`. -/
theorem HasDecayingSensitivity.isClassL {G : Digraph (Fin s)} {Ω : Set (AgentState n)} {γ : ℝ → ℝ}
    {V : AgentState n → ℝ} (h : HasDecayingSensitivity G Ω γ V) : IsClassL γ := h.1

/-- Pointwise Lipschitz bound on `influenceMap V j` from `HasDecayingSensitivity`. -/
theorem HasDecayingSensitivity.abs_influenceMap_sub_le {G : Digraph (Fin s)}
    {Ω : Set (AgentState n)} {γ : ℝ → ℝ} {V : AgentState n → ℝ}
    (h : HasDecayingSensitivity G Ω γ V) {i j : Fin s} (hij : i ≠ j) {x : AgentState n}
    (hx : x ∈ Ω) {z_i : EuclideanSpace ℝ (Fin (n i))} (hz : updateBlock x i z_i ∈ Ω) :
    |influenceMap V j x - influenceMap V j (updateBlock x i z_i)| ≤
      evalClassLENat γ (G.edist i j) * ‖x j‖ * ‖x i - z_i‖ := h.2 i j hij x hx z_i hz

/-- Restricting `Ω` to any subset `Ω' ⊆ Ω` preserves `γ`-decaying sensitivity. -/
theorem HasDecayingSensitivity.mono_set {G : Digraph (Fin s)} {Ω' Ω : Set (AgentState n)}
    {γ : ℝ → ℝ} {V : AgentState n → ℝ} (hsub : Ω' ⊆ Ω) (h : HasDecayingSensitivity G Ω γ V) :
    HasDecayingSensitivity G Ω' γ V :=
  ⟨h.isClassL, fun _ _ hij _ hx _ hz ↦ h.abs_influenceMap_sub_le hij (hsub hx) (hsub hz)⟩

/-- Replacing `γ₁` by a pointwise larger `γ₂ ∈ ℒ` preserves decaying sensitivity. -/
theorem HasDecayingSensitivity.mono_decay {G : Digraph (Fin s)} {Ω : Set (AgentState n)}
    {γ₁ γ₂ : ℝ → ℝ} {V : AgentState n → ℝ} (hγ₂ : IsClassL γ₂) (hle : ∀ τ ≥ 0, γ₁ τ ≤ γ₂ τ)
    (h : HasDecayingSensitivity G Ω γ₁ V) : HasDecayingSensitivity G Ω γ₂ V :=
  ⟨hγ₂, fun i j hij _ hx _ hz ↦ (h.abs_influenceMap_sub_le hij hx hz).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (evalClassLENat_mono_fn hle (G.edist i j)) (norm_nonneg _))
      (norm_nonneg _)⟩

/-- Adding arcs to `G` (`G₁ ≤ G₂`) decreases `edist` and preserves `γ`-decaying sensitivity. -/
theorem HasDecayingSensitivity.mono_digraph {G₁ G₂ : Digraph (Fin s)} {Ω : Set (AgentState n)}
    {γ : ℝ → ℝ} {V : AgentState n → ℝ} (hG : G₁ ≤ G₂) (h : HasDecayingSensitivity G₁ Ω γ V) :
    HasDecayingSensitivity G₂ Ω γ V :=
  ⟨h.isClassL, fun i j hij _ hx _ hz ↦ (h.abs_influenceMap_sub_le hij hx hz).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.isClassL.evalClassLENat_anti (Digraph.edist_anti hG i j))
        (norm_nonneg _)) (norm_nonneg _)⟩

/-- Positive scalar multiplication of `V` scales its decaying sensitivity rate `γ` by `c`. -/
theorem HasDecayingSensitivity.const_mul {G : Digraph (Fin s)} {Ω : Set (AgentState n)}
    {γ : ℝ → ℝ} {V : AgentState n → ℝ} {c : ℝ} (hc : 0 < c)
    (h : HasDecayingSensitivity G Ω γ V) :
    HasDecayingSensitivity G Ω (fun τ ↦ c * γ τ) (fun x ↦ c * V x) := by
  refine ⟨h.isClassL.const_mul hc, fun i j hij x hx z_i hz ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (h.abs_influenceMap_sub_le hij hx hz) hc.le
  rw [influenceMap_const_mul, influenceMap_const_mul, ← mul_sub, abs_mul, abs_of_pos hc]
  simpa [evalClassLENat_const_mul, mul_assoc] using h1

/-- When node `j` is unreachable from node `i` (`G.edist i j = ⊤`), `influenceMap V j` is invariant
under changing block `i` within `Ω`. -/
theorem HasDecayingSensitivity.influenceMap_eq_of_edist_eq_top {G : Digraph (Fin s)}
    {Ω : Set (AgentState n)} {γ : ℝ → ℝ} {V : AgentState n → ℝ}
    (h : HasDecayingSensitivity G Ω γ V) {i j : Fin s} (hd : G.edist i j = ⊤) {x : AgentState n}
    (hx : x ∈ Ω) {z_i : EuclideanSpace ℝ (Fin (n i))} (hz : updateBlock x i z_i ∈ Ω) :
    influenceMap V j x = influenceMap V j (updateBlock x i z_i) := by
  have hij : i ≠ j := by rintro rfl; simp at hd
  have hle := h.abs_influenceMap_sub_le hij hx hz
  rw [hd, evalClassLENat_top, zero_mul, zero_mul] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **Symmetrized zeroing bound**: on a block-zero-closed domain `Ω`, `HasDecayingSensitivity`
bounds `|g_j(x) - g_j(Λ_i x)|` by
`min (γ(edist_G(i, j))) (γ(edist_G(j, i))) * ‖x i‖ * ‖x j‖`. -/
theorem abs_influenceMap_sub_blockZero_le_min {G : Digraph (Fin s)}
    {Ω : Set (AgentState n)} {γ : ℝ → ℝ} {V : AgentState n → ℝ}
    (h : HasDecayingSensitivity G Ω γ V) (hΩ : IsBlockZeroClosed Ω) {i j : Fin s} (hij : i ≠ j)
    {x : AgentState n} (hx : x ∈ Ω) :
    |influenceMap V j x - influenceMap V j (blockZero i x)| ≤
      min (evalClassLENat γ (G.edist i j)) (evalClassLENat γ (G.edist j i)) * ‖x i‖ * ‖x j‖ := by
  have hb₁ : |influenceMap V j x - influenceMap V j (blockZero i x)| ≤
      evalClassLENat γ (G.edist i j) * ‖x i‖ * ‖x j‖ := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      h.abs_influenceMap_sub_le hij hx (z_i := 0) (by simpa using hΩ i x hx)
  have hb₂ : |influenceMap V j x - influenceMap V j (blockZero i x)| ≤
      evalClassLENat γ (G.edist j i) * ‖x i‖ * ‖x j‖ := by
    rw [influenceMap_sub_blockZero_comm V i j x]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      h.abs_influenceMap_sub_le hij.symm hx (z_i := 0) (by simpa using hΩ j x hx)
  rw [min_mul_of_nonneg _ _ (norm_nonneg _), min_mul_of_nonneg _ _ (norm_nonneg _)]
  exact le_min hb₁ hb₂

end DecayingSensitivityDef

/-! ### 4. Hessian Criterion and Spatially Exponentially Decaying Quadratic Forms -/

section HessianCriterion
variable {s : ℕ} {n : Fin s → ℕ}

private lemma norm_euclidean_fin_one (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w.ofLp 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_one, sq_abs]

/-- Canonical isometric continuous linear inclusion of block `i` (`z ↦ updateBlock 0 i z`). -/
noncomputable def blockIncl (i : Fin s) : EuclideanSpace ℝ (Fin (n i)) →L[ℝ] AgentState n :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ updateBlock 0 i z
      map_add' := fun z₁ z₂ ↦ by
        ext k r; rcases eq_or_ne k i with rfl | hki <;> simp [updateBlock_def, Function.update, *]
      map_smul' := fun c z ↦ by
        ext k r; rcases eq_or_ne k i with rfl | hki <;> simp [updateBlock_def, Function.update, *] }
    1 (fun z ↦ by
      have h := norm_updateBlock_sub (0 : AgentState n) i z
      simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at h
      exact (one_mul ‖z‖).symm ▸ h.le)

lemma blockIncl_def (i : Fin s) (z : EuclideanSpace ℝ (Fin (n i))) :
    blockIncl i z = updateBlock 0 i z := rfl
@[simp, grind =] theorem blockIncl_same (i : Fin s) (z : EuclideanSpace ℝ (Fin (n i))) :
    blockIncl (n := n) i z i = z := by simp [blockIncl_def]
@[simp, grind =] theorem blockIncl_ne {i j : Fin s} (z : EuclideanSpace ℝ (Fin (n i)))
    (h : j ≠ i) : blockIncl (n := n) i z j = 0 := by simp [blockIncl_def, h]
@[simp, grind =] theorem norm_blockIncl (i : Fin s) (z : EuclideanSpace ℝ (Fin (n i))) :
    ‖blockIncl (n := n) i z‖ = ‖z‖ := by
  simpa [blockIncl_def] using norm_updateBlock_sub (0 : AgentState n) i z

/-- The operator norm of `blockIncl i` is at most `1`. -/
theorem opNorm_blockIncl_le (i : Fin s) :
    ‖(blockIncl i : EuclideanSpace ℝ (Fin (n i)) →L[ℝ] AgentState n)‖ ≤ 1 :=
  (blockIncl i).opNorm_le_bound zero_le_one fun z ↦ by simp

/-- Adding `blockIncl i (z - x i)` to `x` updates block `i` to `z`. -/
@[grind =] theorem add_blockIncl_sub (x : AgentState n) (i : Fin s)
    (z : EuclideanSpace ℝ (Fin (n i))) : x + blockIncl i (z - x i) = updateBlock x i z := by
  ext k r; rcases eq_or_ne k i with rfl | hki <;> simp [*]
@[simp, grind =] theorem add_sub_blockIncl (x : AgentState n) (i : Fin s)
    (z : EuclideanSpace ℝ (Fin (n i))) :
    x + (blockIncl i z - blockIncl i (x i)) = updateBlock x i z := by
  rw [← map_sub, add_blockIncl_sub]
@[simp, grind =] theorem blockZero_add_blockIncl (x : AgentState n) (i : Fin s)
    (z : EuclideanSpace ℝ (Fin (n i))) : blockZero i x + blockIncl i z = updateBlock x i z := by
  ext k r; rcases eq_or_ne k i with rfl | hki <;> simp [*]
@[simp, grind =] theorem blockZero_comp_blockIncl_same (i : Fin s) :
    (blockZero i).comp (blockIncl (n := n) i) = 0 := by
  ext z k r; rcases eq_or_ne k i with rfl | hki <;> simp [*]
theorem blockZero_comp_blockIncl_of_ne {i j : Fin s} (hij : i ≠ j) :
    (blockZero j).comp (blockIncl (n := n) i) = blockIncl i := by
  ext z k r; rcases eq_or_ne k j with rfl | hkj <;> simp [hij.symm, *]

/-- Mixed partial Hessian block `(∂²V / ∂z_j ∂z_i)|_Ω(x)` on `Ω ⊆ AgentState n`. -/
noncomputable def hessianBlock (V : AgentState n → ℝ) (Ω : Set (AgentState n)) (i j : Fin s)
    (x : AgentState n) :
    EuclideanSpace ℝ (Fin (n j)) →L[ℝ] (EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ) :=
  (fderivWithin ℝ (fun y ↦ (fderivWithin ℝ V Ω y).comp (blockIncl i)) Ω x).comp (blockIncl j)
lemma hessianBlock_def (V : AgentState n → ℝ) (Ω : Set (AgentState n)) (i j : Fin s)
    (x : AgentState n) :
    hessianBlock V Ω i j x =
      (fderivWithin ℝ (fun y ↦ (fderivWithin ℝ V Ω y).comp (blockIncl i)) Ω x).comp
        (blockIncl j) := rfl

/-- Global mixed partial Hessian block `(∂²V / ∂z_j ∂z_i)(x)` using unrestricted `fderiv ℝ`. -/
noncomputable def hessianBlockUniv (V : AgentState n → ℝ) (i j : Fin s) (x : AgentState n) :
    EuclideanSpace ℝ (Fin (n j)) →L[ℝ] (EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ) :=
  (fderiv ℝ (fun y ↦ (fderiv ℝ V y).comp (blockIncl i)) x).comp (blockIncl j)
lemma hessianBlockUniv_def (V : AgentState n → ℝ) (i j : Fin s) (x : AgentState n) :
    hessianBlockUniv V i j x =
      (fderiv ℝ (fun y ↦ (fderiv ℝ V y).comp (blockIncl i)) x).comp (blockIncl j) := rfl
@[simp, grind =] theorem hessianBlock_univ (V : AgentState n → ℝ) (i j : Fin s)
    (x : AgentState n) : hessianBlock V Set.univ i j x = hessianBlockUniv V i j x := by
  simp [hessianBlock_def, hessianBlockUniv_def]

/-- On an open domain `Ω`, `hessianBlock V Ω i j x` agrees with `hessianBlockUniv V i j x`. -/
theorem hessianBlock_eq_hessianBlockUniv_of_isOpen {Ω : Set (AgentState n)} (hΩ : IsOpen Ω)
    (V : AgentState n → ℝ) (i j : Fin s) {x : AgentState n} (hx : x ∈ Ω) :
    hessianBlock V Ω i j x = hessianBlockUniv V i j x := by
  rw [hessianBlock_def, hessianBlockUniv_def, fderivWithin_of_isOpen hΩ hx]
  congr 1; refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [fderivWithin_of_isOpen hΩ hy]

/-- On any domain `Ω` with unique differentials, a globally `C²` function `V` satisfies
`hessianBlock V Ω i j x = hessianBlockUniv V i j x` at every `x ∈ Ω`. -/
theorem hessianBlock_eq_hessianBlockUniv_of_contDiff {Ω : Set (AgentState n)}
    (hU : UniqueDiffOn ℝ Ω) {V : AgentState n → ℝ} (hV : ContDiff ℝ 2 V) (i j : Fin s)
    {x : AgentState n} (hx : x ∈ Ω) :
    hessianBlock V Ω i j x = hessianBlockUniv V i j x := by
  rw [hessianBlock_def, hessianBlockUniv_def]
  have hdV : Differentiable ℝ V := hV.differentiable (by decide)
  have hcongr : Set.EqOn (fun y ↦ (fderivWithin ℝ V Ω y).comp (blockIncl i))
      (fun y ↦ (fderiv ℝ V y).comp (blockIncl i)) Ω := fun y hy ↦ by
    dsimp only; rw [(hdV y).fderivWithin (hU y hy)]
  let pre_i : (AgentState n →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ (blockIncl i)
  have hdf1 : Differentiable ℝ (fderiv ℝ V) := by
    rw [← differentiableOn_univ]
    simpa [fderivWithin_univ] using
      (hV.contDiffOn.fderivWithin uniqueDiffOn_univ (m := 1) le_rfl).differentiableOn one_ne_zero
  have hdf' : DifferentiableAt ℝ (fun y ↦ (fderiv ℝ V y).comp (blockIncl i)) x :=
    pre_i.differentiableAt.comp x (hdf1 x)
  rw [fderivWithin_congr hcongr (hcongr hx), hdf'.fderivWithin (hU x hx)]

/-- **Hessian sufficient condition for decaying sensitivity**: if `Ω` is convex, has unique
differentials, and is closed under block zeroing, and `V ∈ C²(Ω)` has off-diagonal mixed Hessian
blocks bounded by `γ(edist_G(i, j))` on `Ω` for `γ ∈ ℒ`, then `V` has `γ`-decaying sensitivity on
`Ω`. -/
theorem hasDecayingSensitivity_of_hessianBlock_le {G : Digraph (Fin s)} {Ω : Set (AgentState n)}
    (hconv : Convex ℝ Ω) (hU : UniqueDiffOn ℝ Ω) (hclosed : IsBlockZeroClosed Ω) {γ : ℝ → ℝ}
    (hγ : IsClassL γ) {V : AgentState n → ℝ} (hV : ContDiffOn ℝ 2 V Ω)
    (hH : ∀ i j : Fin s, i ≠ j → ∀ x ∈ Ω,
      ‖hessianBlock V Ω i j x‖ ≤ evalClassLENat γ (G.edist i j)) :
    HasDecayingSensitivity G Ω γ V := by
  refine ⟨hγ, fun i j hij x hx z_i hz ↦ ?_⟩
  have hdV : DifferentiableOn ℝ V Ω := hV.differentiableOn (by decide)
  let pre_i : (AgentState n →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ (blockIncl i)
  let Φ : AgentState n → (EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ) :=
    fun y ↦ (fderivWithin ℝ V Ω y).comp (blockIncl i)
  have hdΦ : DifferentiableOn ℝ Φ Ω :=
    pre_i.differentiable.comp_differentiableOn
      ((hV.fderivWithin hU (m := 1) le_rfl).differentiableOn one_ne_zero)
  have hstep1 : ∀ y ∈ Ω, ‖Φ y - Φ (blockZero j y)‖ ≤ evalClassLENat γ (G.edist i j) * ‖y j‖ := by
    intro y hy
    let ψ : EuclideanSpace ℝ (Fin (n j)) → AgentState n := fun w ↦ blockZero j y + blockIncl j w
    let Sj : Set (EuclideanSpace ℝ (Fin (n j))) := segment ℝ 0 (y j)
    have hmaps_j : Set.MapsTo ψ Sj Ω := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      have hψ : ψ (a • 0 + b • y j) = a • blockZero j y + b • y := by
        ext k r; rcases eq_or_ne k j with rfl | hkj
        · simp [ψ]
        · have hlin := add_mul a b ((y k).ofLp r)
          simp only [ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, blockZero_ne y hkj, blockIncl_ne _ hkj, add_zero, ← hlin, hab, one_mul]
      rw [hψ]; exact hconv (hclosed j y hy) hy ha hb hab
    have hderiv_j : ∀ w ∈ Sj, HasFDerivWithinAt (Φ ∘ ψ) (hessianBlock V Ω i j (ψ w)) Sj w := by
      intro w hw
      have hψ_at : HasFDerivAt ψ (blockIncl j) w := by
        simpa [ψ] using (blockIncl j).hasFDerivAt.const_add (blockZero j y)
      exact (hdΦ (ψ w) (hmaps_j hw)).hasFDerivWithinAt.comp w hψ_at.hasFDerivWithinAt hmaps_j
    have hmvt_j := (convex_segment (0 : EuclideanSpace ℝ (Fin (n j))) (y j))
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv_j
      (fun w hw ↦ hH i j hij (ψ w) (hmaps_j hw))
      (left_mem_segment ℝ 0 (y j)) (right_mem_segment ℝ 0 (y j))
    have hψ0 : ψ 0 = blockZero j y := by simp [ψ]
    have hψy : ψ (y j) = y := by simp [ψ]
    simpa [Function.comp_apply, hψ0, hψy] using hmvt_j
  let φ : EuclideanSpace ℝ (Fin (n i)) → AgentState n := fun u ↦ blockZero i x + blockIncl i u
  let Si : Set (EuclideanSpace ℝ (Fin (n i))) := segment ℝ z_i (x i)
  have hmaps_i : Set.MapsTo φ Si Ω := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    have hφ : φ (a • z_i + b • x i) = a • updateBlock x i z_i + b • x := by
      ext k r; rcases eq_or_ne k i with rfl | hki
      · simp [φ]
      · have hlin := add_mul a b ((x k).ofLp r)
        simp only [φ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          blockZero_ne x hki, blockIncl_ne _ hki, updateBlock_ne x z_i hki, add_zero, ← hlin, hab,
          one_mul]
    rw [hφ]; exact hconv hz hx ha hb hab
  have hmaps_i0 : Set.MapsTo (blockZero j ∘ φ) Si Ω := fun u hu ↦ hclosed j (φ u) (hmaps_i hu)
  let gSlice : EuclideanSpace ℝ (Fin (n i)) → ℝ := fun u ↦ influenceMap V j (φ u)
  have hderiv_i : ∀ u ∈ Si,
      HasFDerivWithinAt gSlice (Φ (φ u) - Φ (blockZero j (φ u))) Si u := by
    intro u hu
    have hφ_at : HasFDerivAt φ (blockIncl i) u := by
      simpa [φ] using (blockIncl i).hasFDerivAt.const_add (blockZero i x)
    have hφ0_at : HasFDerivAt (blockZero j ∘ φ) (blockIncl i) u := by
      have hc := (blockZero (n := n) j).hasFDerivAt.comp u hφ_at
      rwa [blockZero_comp_blockIncl_of_ne hij] at hc
    exact ((hdV (φ u) (hmaps_i hu)).hasFDerivWithinAt.comp u hφ_at.hasFDerivWithinAt hmaps_i).sub
      ((hdV (blockZero j (φ u)) (hmaps_i0 hu)).hasFDerivWithinAt.comp u
        hφ0_at.hasFDerivWithinAt hmaps_i0)
  have hbound_i : ∀ u ∈ Si,
      ‖Φ (φ u) - Φ (blockZero j (φ u))‖ ≤ evalClassLENat γ (G.edist i j) * ‖x j‖ := fun u hu ↦ by
    have hφj : φ u j = x j := by simp [φ, hij.symm]
    simpa [hφj] using hstep1 (φ u) (hmaps_i hu)
  have hmvt_i := (convex_segment z_i (x i))
    |>.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv_i hbound_i
    (left_mem_segment ℝ z_i (x i)) (right_mem_segment ℝ z_i (x i))
  have hφx : φ (x i) = x := by simp [φ]
  have hφz : φ z_i = updateBlock x i z_i := by simp [φ]
  simpa [gSlice, hφx, hφz, Real.norm_eq_abs] using hmvt_i

/-- **Global Hessian sufficient condition on `Set.univ`**: if `V : AgentState n → ℝ` is `C²` and
every off-diagonal mixed Hessian block `hessianBlockUniv V i j x` has operator norm at most
`γ(edist_G(i, j))` for `γ ∈ ℒ`, then `V` has `γ`-decaying sensitivity on `Set.univ`. -/
theorem hasDecayingSensitivity_univ_of_hessianBlockUniv_le {G : Digraph (Fin s)} {γ : ℝ → ℝ}
    (hγ : IsClassL γ) {V : AgentState n → ℝ} (hV : ContDiff ℝ 2 V)
    (hH : ∀ i j : Fin s, i ≠ j → ∀ x : AgentState n,
      ‖hessianBlockUniv V i j x‖ ≤ evalClassLENat γ (G.edist i j)) :
    HasDecayingSensitivity G Set.univ γ V :=
  hasDecayingSensitivity_of_hessianBlock_le convex_univ uniqueDiffOn_univ isBlockZeroClosed_univ
    hγ hV.contDiffOn fun i j hij x _ ↦ by rw [hessianBlock_univ]; exact hH i j hij x

end HessianCriterion

section QuadraticAndSED
variable {s : ℕ} {n : Fin s → ℕ}

/-- Extract the `(i, j)` submatrix block `P[i, j] ∈ ℝ^{n_i × n_j}` of a sigma-indexed matrix `P`. -/
def matrixBlock (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (i j : Fin s) :
    Matrix (Fin (n i)) (Fin (n j)) ℝ := P.submatrix (fun r ↦ ⟨i, r⟩) (fun c ↦ ⟨j, c⟩)
lemma matrixBlock_def (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i j : Fin s) : matrixBlock P i j = P.submatrix (fun r ↦ ⟨i, r⟩) (fun c ↦ ⟨j, c⟩) := rfl
@[simp, grind =] theorem matrixBlock_apply
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (i j : Fin s)
    (r : Fin (n i)) (c : Fin (n j)) : matrixBlock P i j r c = P ⟨i, r⟩ ⟨j, c⟩ := rfl
@[simp, grind =] theorem matrixBlock_transpose
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (i j : Fin s) :
    matrixBlock Pᵀ i j = (matrixBlock P j i)ᵀ := rfl
@[simp, grind =] theorem matrixBlock_add
    (P Q : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (i j : Fin s) :
    matrixBlock (P + Q) i j = matrixBlock P i j + matrixBlock Q i j := rfl
@[simp, grind =] theorem matrixBlock_smul (c : ℝ)
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (i j : Fin s) :
    matrixBlock (c • P) i j = c • matrixBlock P i j := rfl

/-- For a symmetric sigma-indexed matrix `P`, `(P[j, i])ᵀ = P[i, j]`. -/
theorem matrixBlock_transpose_of_isSymm
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ} (hP : P.IsSymm)
    (i j : Fin s) : (matrixBlock P j i)ᵀ = matrixBlock P i j := by
  rw [← matrixBlock_transpose, hP.eq]

@[simp] theorem norm_matrixBlock_transpose
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (i j : Fin s) :
    ‖(matrixBlock P i j)ᵀ‖ = ‖matrixBlock P i j‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Convert a flat matrix on `Fin (∑ j, n j)` to a sigma-indexed block matrix. -/
def sigmaMatrixOfFlat (P : Matrix (Fin (∑ j : Fin s, n j)) (Fin (∑ j : Fin s, n j)) ℝ) :
    Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ :=
  P.submatrix finSigmaFinEquiv finSigmaFinEquiv
lemma sigmaMatrixOfFlat_def (P : Matrix (Fin (∑ j : Fin s, n j)) (Fin (∑ j : Fin s, n j)) ℝ) :
    sigmaMatrixOfFlat P = P.submatrix finSigmaFinEquiv finSigmaFinEquiv := rfl

/-- Convert a sigma-indexed block matrix to a flat matrix on `Fin (∑ j, n j)`. -/
def flatMatrixOfSigma (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) :
    Matrix (Fin (∑ j : Fin s, n j)) (Fin (∑ j : Fin s, n j)) ℝ :=
  P.submatrix finSigmaFinEquiv.symm finSigmaFinEquiv.symm
lemma flatMatrixOfSigma_def (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) :
    flatMatrixOfSigma P = P.submatrix finSigmaFinEquiv.symm finSigmaFinEquiv.symm := rfl
@[simp, grind =] theorem sigmaMatrixOfFlat_flatMatrixOfSigma
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) :
    sigmaMatrixOfFlat (flatMatrixOfSigma P) = P := by
  ext p q; simp [sigmaMatrixOfFlat_def, flatMatrixOfSigma_def]
@[simp, grind =] theorem flatMatrixOfSigma_sigmaMatrixOfFlat
    (P : Matrix (Fin (∑ j : Fin s, n j)) (Fin (∑ j : Fin s, n j)) ℝ) :
    flatMatrixOfSigma (sigmaMatrixOfFlat P) = P := by
  ext a b; simp [sigmaMatrixOfFlat_def, flatMatrixOfSigma_def]
@[simp, grind =] theorem isSymm_sigmaMatrixOfFlat_iff
    {P : Matrix (Fin (∑ j : Fin s, n j)) (Fin (∑ j : Fin s, n j)) ℝ} :
    (sigmaMatrixOfFlat P).IsSymm ↔ P.IsSymm :=
  ⟨fun h ↦ flatMatrixOfSigma_sigmaMatrixOfFlat P ▸ h.submatrix finSigmaFinEquiv.symm,
    fun h ↦ h.submatrix finSigmaFinEquiv⟩

/-- `(C, ρ)`-spatially exponentially decaying (`SED`) property of a block-partitioned matrix `P`
with respect to `G : Digraph (Fin s)` in the `ℓ²` operator norm. -/
def IsSED (G : Digraph (Fin s)) (C ρ : ℝ)
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) : Prop :=
  0 < C ∧ ρ ∈ Set.Ioo 0 1 ∧
    ∀ i j : Fin s, ‖matrixBlock P i j‖ ≤ evalClassLENat (fun τ ↦ C * ρ ^ τ) (G.edist i j)
lemma isSED_def (G : Digraph (Fin s)) (C ρ : ℝ)
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) :
    IsSED G C ρ P = (0 < C ∧ ρ ∈ Set.Ioo 0 1 ∧
      ∀ i j : Fin s, ‖matrixBlock P i j‖ ≤ evalClassLENat (fun τ ↦ C * ρ ^ τ) (G.edist i j)) := rfl
@[simp, grind =] theorem isSED_iff {G : Digraph (Fin s)} {C ρ : ℝ}
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ} :
    IsSED G C ρ P ↔ 0 < C ∧ ρ ∈ Set.Ioo 0 1 ∧
      ∀ i j : Fin s, ‖matrixBlock P i j‖ ≤ evalClassLENat (fun τ ↦ C * ρ ^ τ) (G.edist i j) :=
  .rfl

/-- Associated exponential comparison function `τ ↦ C * ρ ^ τ` of an `(C, ρ)`-SED matrix belongs to
`ℒ`. -/
theorem IsSED.isClassL {G : Digraph (Fin s)} {C ρ : ℝ}
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ} (h : IsSED G C ρ P) :
    IsClassL (fun τ ↦ C * ρ ^ τ) := isClassL_exp_decay h.1 h.2.1

/-- Quadratic value function `V(x) = xᵀ P x` on `AgentState n`. -/
noncomputable def quadValue
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (x : AgentState n) : ℝ :=
  (agentStateSigmaEquiv x).ofLp ⬝ᵥ (P *ᵥ (agentStateSigmaEquiv x).ofLp)
lemma quadValue_def
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (x : AgentState n) :
    quadValue P x = (agentStateSigmaEquiv x).ofLp ⬝ᵥ (P *ᵥ (agentStateSigmaEquiv x).ofLp) := rfl
@[simp, grind =] theorem quadValue_zero_state
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) : quadValue P 0 = 0 := by
  simp [quadValue_def]
theorem quadValue_smul (c : ℝ)
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (x : AgentState n) :
    quadValue (c • P) x = c * quadValue P x := by
  simp [quadValue_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Compatibility of `quadValue` with `sigmaMatrixOfFlat` and `agentStateFlatEquiv`. -/
theorem quadValue_sigmaMatrixOfFlat
    (P : Matrix (Fin (∑ j : Fin s, n j)) (Fin (∑ j : Fin s, n j)) ℝ) (x : AgentState n) :
    quadValue (sigmaMatrixOfFlat P) x =
      (agentStateFlatEquiv x).ofLp ⬝ᵥ (P *ᵥ (agentStateFlatEquiv x).ofLp) := by
  have hv : ∀ p : Σ j : Fin s, Fin (n j),
      (agentStateSigmaEquiv x).ofLp p = (agentStateFlatEquiv x).ofLp (finSigmaFinEquiv p) := by
    rintro ⟨j, r⟩; simp
  rw [quadValue_def]; simp only [dotProduct, mulVec, sigmaMatrixOfFlat_def, submatrix_apply]
  refine Fintype.sum_equiv finSigmaFinEquiv _ _ fun p ↦ ?_
  rw [hv p]; congr 1; exact Fintype.sum_equiv finSigmaFinEquiv _ _ fun q ↦ by rw [hv q]

/-- Block-sum expansion `xᵀ P x = ∑_{a, b} x_aᵀ P[a, b] x_b` across agent subsystems. -/
theorem quadValue_eq_sum_matrixBlock
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (x : AgentState n) :
    quadValue P x =
      ∑ a : Fin s, ∑ b : Fin s, (x a).ofLp ⬝ᵥ (matrixBlock P a b *ᵥ (x b).ofLp) := by
  rw [quadValue_def]
  simp only [dotProduct, mulVec, Fintype.sum_sigma, agentStateSigmaEquiv_apply, matrixBlock_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _

/-- **Exact algebraic difference identity for quadratic value functions**: for `i ≠ j`,
`g_j(x) - g_j(updateBlock x i z_i) = (x_i - z_i)ᵀ (P[i, j] + P[j, i]ᵀ) x_j`. -/
theorem influenceMap_quadValue_sub_updateBlock
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) {i j : Fin s} (hij : i ≠ j)
    (x : AgentState n) (z_i : EuclideanSpace ℝ (Fin (n i))) :
    influenceMap (quadValue P) j x - influenceMap (quadValue P) j (updateBlock x i z_i) =
      (x i - z_i).ofLp ⬝ᵥ ((matrixBlock P i j + (matrixBlock P j i)ᵀ) *ᵥ (x j).ofLp) := by
  let x' := updateBlock x i z_i
  let B : ∀ a b : Fin s, EuclideanSpace ℝ (Fin (n a)) → EuclideanSpace ℝ (Fin (n b)) → ℝ :=
    fun a b u v ↦ u.ofLp ⬝ᵥ (matrixBlock P a b *ᵥ v.ofLp)
  let Δ : Fin s → Fin s → ℝ := fun a b ↦
    (B a b (x a) (x b) - B a b (blockZero j x a) (blockZero j x b)) -
      (B a b (x' a) (x' b) - B a b (blockZero j x' a) (blockZero j x' b))
  have hsum : influenceMap (quadValue P) j x - influenceMap (quadValue P) j x' =
      ∑ a : Fin s, ∑ b : Fin s, Δ a b := by
    simp only [influenceMap_def, quadValue_eq_sum_matrixBlock, ← Finset.sum_sub_distrib, Δ, B]
  have hrow : ∀ a : Fin s, a ≠ i → a ≠ j → ∑ b : Fin s, Δ a b = 0 := fun a hai haj ↦
    Finset.sum_eq_zero fun b _ ↦ by
      rcases eq_or_ne b j with rfl | hbj
      · simp [Δ, B, x', hai, hij.symm]
      · simp [Δ, blockZero_ne _ haj, blockZero_ne _ hbj]
  have hsum2 : ∑ a : Fin s, ∑ b : Fin s, Δ a b =
      (∑ b : Fin s, Δ i b) + (∑ b : Fin s, Δ j b) := by
    rw [← Finset.sum_pair (f := fun a ↦ ∑ b : Fin s, Δ a b) hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact hrow a ha.1 ha.2
  have h_i : ∑ b : Fin s, Δ i b = (x i - z_i).ofLp ⬝ᵥ (matrixBlock P i j *ᵥ (x j).ofLp) := by
    rw [Fintype.sum_eq_single j]
    · simp only [Δ, B, x', blockZero_same, WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, sub_zero,
        updateBlock_same, updateBlock_ne _ _ hij.symm, ← sub_dotProduct, WithLp.ofLp_sub]
    · intro b hbj; simp [Δ, blockZero_ne _ hij, blockZero_ne _ hbj]
  have h_j : ∑ b : Fin s, Δ j b = (x i - z_i).ofLp ⬝ᵥ ((matrixBlock P j i)ᵀ *ᵥ (x j).ofLp) := by
    rw [Fintype.sum_eq_single i]
    · dsimp only [Δ, B, x']
      rw [blockZero_same, blockZero_same, WithLp.ofLp_zero, zero_dotProduct, zero_dotProduct,
        sub_zero, sub_zero, updateBlock_same, updateBlock_ne _ _ hij.symm, ← dotProduct_sub,
        ← mulVec_sub, ← WithLp.ofLp_sub, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    · intro b hbi; rcases eq_or_ne b j with rfl | hbj <;> simp [Δ, B, x', hij.symm, *]
  rw [hsum, hsum2, h_i, h_j, add_mulVec, dotProduct_add]

private lemma abs_dotProduct_mulVec_le {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin l)) :
    |u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ ‖M‖ * ‖v‖ * ‖u‖ := by
  let w : EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm (M *ᵥ v.ofLp)
  have hinner : u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = inner ℝ w u := by simp [PiLp.inner_apply, dotProduct, w]
  calc
    |u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| = |inner ℝ w u| := by rw [hinner]
    _ ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
    _ ≤ (‖M‖ * ‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right (M.l2_opNorm_mulVec v) (norm_nonneg u)
    _ = ‖M‖ * ‖v‖ * ‖u‖ := by ring

/-- **Master quadratic sensitivity criterion**: if `γ ∈ ℒ` bounds the symmetrized off-diagonal
blocks `‖P[i, j] + P[j, i]ᵀ‖ ≤ γ(edist_G(i, j))` for all `i ≠ j`, then `quadValue P` has
`γ`-decaying sensitivity on **every** subset `Ω ⊆ AgentState n`. -/
theorem hasDecayingSensitivity_quadValue_of_symm_block_le {G : Digraph (Fin s)}
    (Ω : Set (AgentState n)) {γ : ℝ → ℝ} (hγ : IsClassL γ)
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ}
    (hP : ∀ i j : Fin s, i ≠ j →
      ‖matrixBlock P i j + (matrixBlock P j i)ᵀ‖ ≤ evalClassLENat γ (G.edist i j)) :
    HasDecayingSensitivity G Ω γ (quadValue P) := by
  refine ⟨hγ, fun i j hij x _ z_i _ ↦ ?_⟩
  rw [influenceMap_quadValue_sub_updateBlock P hij x z_i]
  exact (abs_dotProduct_mulVec_le _ (x i - z_i) (x j)).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hP i j hij) (norm_nonneg _)) (norm_nonneg _)

/-- **Half-quadratic exact `γ`-decaying sensitivity**: for symmetric `P`, if `γ ∈ ℒ` bounds
`‖P[i, j]‖ ≤ γ(edist_G(i, j))`, then `(1/2) xᵀ P x` has exact `γ`-decaying sensitivity on every
domain `Ω` and on **any** directed graph `G` (without requiring `G.IsSymmetric`). -/
theorem hasDecayingSensitivity_half_quadValue_of_isSymm {G : Digraph (Fin s)}
    (Ω : Set (AgentState n)) {γ : ℝ → ℝ} (hγ : IsClassL γ)
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ} (hPsymm : P.IsSymm)
    (hP : ∀ i j : Fin s, ‖matrixBlock P i j‖ ≤ evalClassLENat γ (G.edist i j)) :
    HasDecayingSensitivity G Ω γ (fun x ↦ (1 / 2 : ℝ) * quadValue P x) := by
  have heq : (fun x ↦ (1 / 2 : ℝ) * quadValue P x) = quadValue ((1 / 2 : ℝ) • P) := by
    ext x; rw [quadValue_smul]
  rw [heq]; refine hasDecayingSensitivity_quadValue_of_symm_block_le Ω hγ fun i j _ ↦ ?_
  rw [matrixBlock_smul, matrixBlock_smul, transpose_smul, matrixBlock_transpose_of_isSymm hPsymm,
    ← add_smul]
  norm_num; exact hP i j

/-- **Sharp symmetric-matrix `2γ`-decaying sensitivity for `xᵀ P x`**: if `P` is symmetric and
`‖P[i, j]‖ ≤ γ(edist_G(i, j))` for `γ ∈ ℒ`, then `quadValue P` has `(2 γ)`-decaying sensitivity on
every domain `Ω` and on **any** directed graph `G` (without requiring `G.IsSymmetric`). -/
theorem hasDecayingSensitivity_quadValue_of_isSymm {G : Digraph (Fin s)}
    (Ω : Set (AgentState n)) {γ : ℝ → ℝ} (hγ : IsClassL γ)
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ} (hPsymm : P.IsSymm)
    (hP : ∀ i j : Fin s, ‖matrixBlock P i j‖ ≤ evalClassLENat γ (G.edist i j)) :
    HasDecayingSensitivity G Ω (fun τ ↦ 2 * γ τ) (quadValue P) := by
  have htwo := (hasDecayingSensitivity_half_quadValue_of_isSymm Ω hγ hPsymm hP).const_mul
    (c := 2) zero_lt_two
  have hfn : (fun x ↦ (2 : ℝ) * ((1 / 2 : ℝ) * quadValue P x)) = quadValue P := by ext x; ring
  rwa [hfn] at htwo

/-- **Symmetric-digraph `2γ`-decaying sensitivity for `xᵀ P x`**: on a symmetric digraph `G`, any
matrix `P` satisfying `‖P[i, j]‖ ≤ γ(edist_G(i, j))` for `γ ∈ ℒ` yields `(2 γ)`-decaying
sensitivity of `quadValue P` on every domain `Ω`. -/
theorem hasDecayingSensitivity_quadValue_of_isSymmetric {G : Digraph (Fin s)} (hG : G.IsSymmetric)
    (Ω : Set (AgentState n)) {γ : ℝ → ℝ} (hγ : IsClassL γ)
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ}
    (hP : ∀ i j : Fin s, ‖matrixBlock P i j‖ ≤ evalClassLENat γ (G.edist i j)) :
    HasDecayingSensitivity G Ω (fun τ ↦ 2 * γ τ) (quadValue P) := by
  refine hasDecayingSensitivity_quadValue_of_symm_block_le Ω (hγ.const_mul zero_lt_two)
    fun i j _ ↦ ?_
  have hed : G.edist j i = G.edist i j := by
    rw [← G.edist_reverse i j, Digraph.isSymmetric_iff_reverse_eq.mp hG]
  calc
    ‖matrixBlock P i j + (matrixBlock P j i)ᵀ‖
      ≤ ‖matrixBlock P i j‖ + ‖(matrixBlock P j i)ᵀ‖ := norm_add_le _ _
    _ = ‖matrixBlock P i j‖ + ‖matrixBlock P j i‖ := by rw [norm_matrixBlock_transpose]
    _ ≤ evalClassLENat γ (G.edist i j) + evalClassLENat γ (G.edist j i) :=
      add_le_add (hP i j) (hP j i)
    _ = 2 * evalClassLENat γ (G.edist i j) := by rw [hed, two_mul]
    _ = evalClassLENat (fun τ ↦ 2 * γ τ) (G.edist i j) := (evalClassLENat_const_mul _ _ _).symm

/-- For symmetric `(C, ρ)`-SED `P` on any directed graph `G`, `(1/2) xᵀ P x` has exact
`(τ ↦ C * ρ ^ τ)`-decaying sensitivity on every domain `Ω`. -/
theorem IsSED.hasDecayingSensitivity_half_quadValue_of_isSymm {G : Digraph (Fin s)} {C ρ : ℝ}
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ} (hSED : IsSED G C ρ P)
    (hPsymm : P.IsSymm) (Ω : Set (AgentState n)) :
    HasDecayingSensitivity G Ω (fun τ ↦ C * ρ ^ τ) (fun x ↦ (1 / 2 : ℝ) * quadValue P x) :=
  DecayingSensitivity.hasDecayingSensitivity_half_quadValue_of_isSymm Ω hSED.isClassL hPsymm
    hSED.2.2

/-- For symmetric `(C, ρ)`-SED `P` on any directed graph `G`, `quadValue P` has
`(τ ↦ (2 * C) * ρ ^ τ)`-decaying sensitivity on every domain `Ω`. -/
theorem IsSED.hasDecayingSensitivity_quadValue_of_isSymm {G : Digraph (Fin s)} {C ρ : ℝ}
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ} (hSED : IsSED G C ρ P)
    (hPsymm : P.IsSymm) (Ω : Set (AgentState n)) :
    HasDecayingSensitivity G Ω (fun τ ↦ (2 * C) * ρ ^ τ) (quadValue P) := by
  simpa [mul_assoc] using
    DecayingSensitivity.hasDecayingSensitivity_quadValue_of_isSymm Ω hSED.isClassL hPsymm hSED.2.2

/-- On a symmetric digraph `G`, any `(C, ρ)`-SED matrix `P` yields `(τ ↦ (2 * C) * ρ ^ τ)`-decaying
sensitivity of `quadValue P` on every domain `Ω`. -/
theorem IsSED.hasDecayingSensitivity_quadValue_of_isSymmetric {G : Digraph (Fin s)}
    (hG : G.IsSymmetric) {C ρ : ℝ}
    {P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ} (hSED : IsSED G C ρ P)
    (Ω : Set (AgentState n)) :
    HasDecayingSensitivity G Ω (fun τ ↦ (2 * C) * ρ ^ τ) (quadValue P) := by
  simpa [mul_assoc] using
    DecayingSensitivity.hasDecayingSensitivity_quadValue_of_isSymmetric hG Ω hSED.isClassL hSED.2.2

private lemma norm_matrix_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  have hdiag : M = Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]; simp

/-- Nontrivial coupled positive witness for `HasDecayingSensitivity` on `Fin 2`. -/
theorem exists_hasDecayingSensitivity_witness :
    ∃ (G : Digraph (Fin 2)) (γ : ℝ → ℝ) (V : AgentState (fun _ : Fin 2 ↦ 1) → ℝ),
      (∃ x, V x ≠ 0) ∧ HasDecayingSensitivity G Set.univ γ V := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  let P : Matrix (Σ j : Fin 2, Fin (n j)) (Σ j : Fin 2, Fin (n j)) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then 0 else (1 / 2 : ℝ)
  have hPsymm : P.IsSymm := by ext p q; simp [P, eq_comm]
  have hSED : IsSED (⊤ : Digraph (Fin 2)) 1 (1 / 2) P := by
    refine ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩, fun i j ↦ ?_⟩
    rw [norm_matrix_fin_one]; rcases eq_or_ne i j with rfl | hij
    · simp [P]
    · rw [Digraph.edist_eq_one_of_adj_of_ne trivial hij, evalClassLENat_one]; simp [P, hij]
  refine ⟨⊤, fun τ ↦ (2 * 1) * (1 / 2 : ℝ) ^ τ, quadValue P,
    ⟨WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))), ?_⟩,
    hSED.hasDecayingSensitivity_quadValue_of_isSymm hPsymm Set.univ⟩
  simp [quadValue_def, dotProduct, mulVec, Fintype.sum_sigma, P]

/-- Nontrivial negative witness for `HasDecayingSensitivity` on `Fin 2`. -/
theorem exists_not_hasDecayingSensitivity_witness :
    ∃ V : AgentState (fun _ : Fin 2 ↦ 1) → ℝ,
      ∀ γ : ℝ → ℝ, ¬ HasDecayingSensitivity (⊥ : Digraph (Fin 2)) Set.univ γ V := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  let V : AgentState n → ℝ := fun x ↦ (x 0).ofLp 0 * (x 1).ofLp 0
  refine ⟨V, fun γ h ↦ ?_⟩
  let x : AgentState n := WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
  have hle := h.abs_influenceMap_sub_le (i := 0) (j := 1) Fin.zero_ne_one (x := x) trivial
    (z_i := 0) trivial
  rw [Digraph.edist_bot_of_ne Fin.zero_ne_one, evalClassLENat_top, zero_mul, zero_mul] at hle
  have hg1 : influenceMap V 1 x = 1 := by simp [influenceMap_def, V, x]
  have hg2 : influenceMap V 1 (updateBlock x 0 0) = 0 := by simp [influenceMap_def, V]
  rw [hg1, hg2] at hle; norm_num at hle

/-- **Erratum counterexample for missing `IsBlockZeroClosed`**: on the open convex half-space
`Ω = {x ∈ ℝ² | 1 < x₂}`, there exists `V ∈ C²(Ω)` with identically zero mixed Hessian blocks on
`Ω` that fails `γ`-decaying sensitivity on `Ω` for every `γ` with respect to `⊥ : Digraph (Fin 2)`.
-/
theorem exists_counterexample_hessianBlock_without_blockZeroClosed :
    ∃ (Ω : Set (AgentState (fun _ : Fin 2 ↦ 1))) (V : AgentState (fun _ : Fin 2 ↦ 1) → ℝ),
      IsOpen Ω ∧ Convex ℝ Ω ∧ UniqueDiffOn ℝ Ω ∧ Ω.Nonempty ∧ ContDiffOn ℝ 2 V Ω ∧
      (∀ i j : Fin 2, i ≠ j → ∀ x ∈ Ω, hessianBlock V Ω i j x = 0) ∧
      ∀ γ : ℝ → ℝ, ¬ HasDecayingSensitivity (⊥ : Digraph (Fin 2)) Ω γ V := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  let coord1 : AgentState n →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (PiLp.proj 2 (fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin (n j))) 1)
  let Ω : Set (AgentState n) := {x | 1 < coord1 x}
  let V : AgentState n → ℝ := fun x ↦ if coord1 x ≤ 1 / 2 then (x 0).ofLp 0 else 0
  have hopen : IsOpen Ω := isOpen_lt continuous_const coord1.continuous
  have hconv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    change 1 < coord1 x at hx; change 1 < coord1 y at hy
    change 1 < coord1 (a • x + b • y); simp only [map_add, map_smul, smul_eq_mul]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · linarith [add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
        (mul_le_mul_of_nonneg_left hy.le hb)]
    · simp only [zero_add] at hab; subst hab; simpa using hy
  have hEqZero : Set.EqOn V (fun _ ↦ (0 : ℝ)) Ω := fun x hx ↦ by
    change 1 < coord1 x at hx; dsimp only [V]
    split_ifs with hc <;> linarith
  have hV : ContDiffOn ℝ 2 V Ω := (contDiffOn_const (c := (0 : ℝ))).congr hEqZero
  have hH : ∀ i j : Fin 2, i ≠ j → ∀ x ∈ Ω, hessianBlock V Ω i j x = 0 := by
    intro i j _ x hx; rw [hessianBlock_def]
    have hf1 : Set.EqOn (fun y ↦ (fderivWithin ℝ V Ω y).comp (blockIncl i)) 0 Ω := fun y hy ↦ by
      dsimp only [Pi.zero_apply]; rw [fderivWithin_congr hEqZero (hEqZero hy)]; simp
    rw [fderivWithin_congr hf1 (hf1 hx)]; simp
  let x₀ : AgentState n :=
    WithLp.toLp 2 (fun j ↦ WithLp.toLp 2 (fun _ ↦ if j = 0 then (1 : ℝ) else 2))
  have hx₀ : x₀ ∈ Ω := by change (1 : ℝ) < 2; norm_num
  refine ⟨Ω, V, hopen, hconv, hopen.uniqueDiffOn, ⟨x₀, hx₀⟩, hV, hH, fun γ h ↦ ?_⟩
  have hz₀ : updateBlock x₀ 0 0 ∈ Ω := by
    change (1 : ℝ) < (updateBlock x₀ 0 0 1).ofLp 0
    rw [updateBlock_ne x₀ 0 Fin.zero_ne_one.symm]; exact hx₀
  have hle := h.abs_influenceMap_sub_le (i := 0) (j := 1) Fin.zero_ne_one hx₀ hz₀
  rw [Digraph.edist_bot_of_ne Fin.zero_ne_one, evalClassLENat_top, zero_mul, zero_mul] at hle
  have hg1 : influenceMap V 1 x₀ = -1 := by
    have hv1 : V x₀ = 0 := hEqZero hx₀
    have hv2 : V (blockZero 1 x₀) = 1 := by
      have hc : coord1 (blockZero 1 x₀) = 0 := by simp [coord1]
      dsimp only [V]; rw [hc]; norm_num [x₀]
    rw [influenceMap_def, hv1, hv2]; norm_num
  have hg2 : influenceMap V 1 (updateBlock x₀ 0 0) = 0 := by
    have hv1 : V (updateBlock x₀ 0 0) = 0 := hEqZero hz₀
    have hv2 : V (blockZero 1 (updateBlock x₀ 0 0)) = 0 := by
      have hc : coord1 (blockZero 1 (updateBlock x₀ 0 0)) = 0 := by simp [coord1]
      dsimp only [V]; rw [hc]; simp
    rw [influenceMap_def, hv1, hv2, sub_self]
  rw [hg1, hg2] at hle; norm_num at hle

/-- **Erratum counterexample for the missing factor of `2` in `\label{cor:decay_P}`** (also serving
as a nontrivial coupled positive witness for `IsSED`): on `⊤ : Digraph (Fin 2)`, the symmetric
matrix `P = [[0, 1/2], [1/2, 0]]` satisfies `IsSED ⊤ 1 (1/2) P`, yet `quadValue P` fails
`(τ ↦ 1 * (1/2)^τ)`-decaying sensitivity on `Set.univ`. -/
theorem exists_counterexample_isSED_quadValue_unscaled :
    ∃ P : Matrix (Σ j : Fin 2, Fin ((fun _ : Fin 2 ↦ 1) j))
        (Σ j : Fin 2, Fin ((fun _ : Fin 2 ↦ 1) j)) ℝ,
      P.IsSymm ∧ (⊤ : Digraph (Fin 2)).IsSymmetric ∧ IsSED (⊤ : Digraph (Fin 2)) 1 (1 / 2) P ∧
      ¬ HasDecayingSensitivity (⊤ : Digraph (Fin 2)) Set.univ
          (fun τ ↦ 1 * (1 / 2 : ℝ) ^ τ) (quadValue P) := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  let P : Matrix (Σ j : Fin 2, Fin (n j)) (Σ j : Fin 2, Fin (n j)) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then 0 else (1 / 2 : ℝ)
  have hPsymm : P.IsSymm := by ext p q; simp [P, eq_comm]
  have hSED : IsSED (⊤ : Digraph (Fin 2)) 1 (1 / 2) P := by
    refine ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩, fun i j ↦ ?_⟩
    rw [norm_matrix_fin_one]; rcases eq_or_ne i j with rfl | hij
    · simp [P]
    · rw [Digraph.edist_eq_one_of_adj_of_ne trivial hij, evalClassLENat_one]; simp [P, hij]
  refine ⟨P, hPsymm, Digraph.isSymmetric_top, hSED, fun h ↦ ?_⟩
  let x : AgentState n := WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
  have hle := h.abs_influenceMap_sub_le (i := 0) (j := 1) Fin.zero_ne_one (x := x) trivial
    (z_i := 0) trivial
  rw [influenceMap_quadValue_sub_updateBlock P Fin.zero_ne_one x 0] at hle
  have hlhs : |(x 0 - 0).ofLp ⬝ᵥ ((matrixBlock P 0 1 + (matrixBlock P 1 0)ᵀ) *ᵥ (x 1).ofLp)| =
      1 := by simp [dotProduct, mulVec, P, x]; norm_num
  have hrhs : evalClassLENat (fun τ ↦ 1 * (1 / 2 : ℝ) ^ τ) ((⊤ : Digraph (Fin 2)).edist 0 1) *
      ‖x 1‖ * ‖x 0 - 0‖ = 1 / 2 := by
    rw [Digraph.edist_eq_one_of_adj_of_ne trivial Fin.zero_ne_one, evalClassLENat_one, sub_zero,
      norm_euclidean_fin_one]
    norm_num [x]
  rw [hlhs, hrhs] at hle; norm_num at hle

/-- Nontrivial negative witness for `IsSED` on `Fin 2`. -/
theorem exists_not_isSED_witness :
    ∃ P : Matrix (Σ j : Fin 2, Fin ((fun _ : Fin 2 ↦ 1) j))
        (Σ j : Fin 2, Fin ((fun _ : Fin 2 ↦ 1) j)) ℝ,
      ∀ C ρ : ℝ, ¬ IsSED (⊥ : Digraph (Fin 2)) C ρ P := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  let P : Matrix (Σ j : Fin 2, Fin (n j)) (Σ j : Fin 2, Fin (n j)) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨P, fun C ρ h ↦ ?_⟩
  have hle := h.2.2 0 1
  rw [Digraph.edist_bot_of_ne Fin.zero_ne_one, evalClassLENat_top, norm_matrix_fin_one] at hle
  simp [P] at hle; linarith

end QuadraticAndSED

end DecayingSensitivity

end Papers.arxiv_2502_08559
