module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. O. Ariyo, M. E. Egwe, "Equivalence of
   Quaternionic Heisenberg Homogeneous Quasi-norms", arXiv:2509.06961v1,
   https://arxiv.org/abs/2509.06961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.QuaternionicHeisenberg.CarnotMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Homogeneous Quasi-Norms and Equivalence on the Quaternionic Heisenberg Group

This module formalizes Section 2 (definitions, examples, norm comparisons, and verified errata
disproofs and sharp repairs) of Ariyo and Egwe's preprint on homogeneous quasi-norms on the
$(4n + 3)$-dimensional quaternionic Heisenberg group `QuaternionicHeisenberg n` under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.06961».IsQuasiNormOfOrder`,
  `Papers.«arxiv-2509.06961».IsDilationInvariantQuasiNorm`,
  `Papers.«arxiv-2509.06961».AreEquivalent`: homogeneous quasi-norms of order $Q$, dilation
  invariant quasi-norms (order $1$), equivalence of quasi-norms (with reflexivity, symmetry, and
  transitivity), and bidirectional bridges to `HomogeneousGroup.IsQuasiNorm`.
- Examples 1–6 connected to canonical `QuaternionicHeisenberg` declarations:
  `koranyiNorm` (including $C^\infty$ smoothness away from the identity on coordinate charts and
  as a `ChartedSpace` manifold), `follandSteinGauge`, `alphaNorm α`, `boxNorm` (Euclidean
  triangle inequality and homogeneity vs. parabolic non-homogeneity), `maxNorm` (with explicit
  `maxNorm p ≤ koranyiNorm p ≤ 2 ^ (1 / 4) * maxNorm p` bounds), and `subRiemannianDist 1` for
  $n \ge 1$ (with Ball–Box equivalence).
- Verified Section 2 errata disproofs and sharp repairs (all proved under standard Lean axioms):
  - `not_deg_homDim_koranyiNorm` and `not_isQuasiNormOfOrder_homDim_koranyiNorm` vs. Haar Jacobian
    exponent `4 * n + 6`;
  - `not_typoMul_eq_mul`, `not_typoMul_mul_one`, `not_typoMul_assoc`, and
    `not_mul_eq_swapped_quatDot` vs. `QuaternionicHeisenberg.mul_vert` (`mul_vert_eq`);
  - `not_norm_add_sq_le_add` and sharp repair `norm_add_sq_le_two_mul`;
  - `not_koranyiNorm_pow_four_le_mul_sum` and sharp repair `koranyiNorm_mul_pow_four_le`;
  - `not_exists_const_mul_koranyiNorm_eq_follandSteinGauge` and
    `not_exists_const_mul_follandSteinGauge_eq_koranyiNorm` (for $n \ge 1$) vs. two-sided
    equivalence `equiv_follandSteinGauge_koranyiNorm`;
  - `not_quartic_vert_eq_koranyiNorm` and `not_quartic_vert_le_rpow_two_mul_maxNorm` vs.
    `koranyiNorm_le_rpow_two_mul_maxNorm`.
-/

public section

namespace Papers.arxiv_2509_06961

open Filter Function MeasureTheory Metric Set Topology QuaternionicHeisenberg
open scoped ContDiff ENNReal Manifold Quaternion

/-! ### 1. Homogeneous Quasi-Norms, Dilation Invariance, and Equivalence -/

section Definitions

/-- A **homogeneous quasi-norm of order `Q`** on `QuaternionicHeisenberg n`: a nonnegative,
inversion-symmetric function vanishing solely at the identity `1` that scales as `ρ ^ Q` under
positive parabolic dilations `QuaternionicHeisenberg.dilation ρ` and satisfies the quasi-triangle
inequality with constant `K ≥ 1`. -/
def IsQuasiNormOfOrder (n : ℕ) (Q : ℝ) (N : QuaternionicHeisenberg n → ℝ) : Prop :=
  (∀ {ρ : ℝ}, 0 < ρ → ∀ ν, N (dilation ρ ν) = ρ ^ Q * N ν) ∧
    ((∀ ν, 0 ≤ N ν) ∧ (∀ ν, N ν = 0 ↔ ν = 1)) ∧
    (∀ ν, N ν⁻¹ = N ν) ∧
    (∃ K : ℝ, 1 ≤ K ∧ ∀ ν₁ ν₂, N (ν₁ * ν₂) ≤ K * (N ν₁ + N ν₂))

/-- Definitional unfolding of `IsQuasiNormOfOrder`. -/
theorem isQuasiNormOfOrder_def (n : ℕ) (Q : ℝ) (N : QuaternionicHeisenberg n → ℝ) :
    IsQuasiNormOfOrder n Q N =
      ((∀ {ρ : ℝ}, 0 < ρ → ∀ ν, N (dilation ρ ν) = ρ ^ Q * N ν) ∧
        ((∀ ν, 0 ≤ N ν) ∧ (∀ ν, N ν = 0 ↔ ν = 1)) ∧
        (∀ ν, N ν⁻¹ = N ν) ∧
        (∃ K : ℝ, 1 ≤ K ∧ ∀ ν₁ ν₂, N (ν₁ * ν₂) ≤ K * (N ν₁ + N ν₂))) := by
  rfl

/-- Characterization of `IsQuasiNormOfOrder`. -/
@[simp, grind =]
theorem isQuasiNormOfOrder_iff (n : ℕ) (Q : ℝ) (N : QuaternionicHeisenberg n → ℝ) :
    IsQuasiNormOfOrder n Q N ↔
      (∀ {ρ : ℝ}, 0 < ρ → ∀ ν, N (dilation ρ ν) = ρ ^ Q * N ν) ∧
        ((∀ ν, 0 ≤ N ν) ∧ (∀ ν, N ν = 0 ↔ ν = 1)) ∧
        (∀ ν, N ν⁻¹ = N ν) ∧
        (∃ K : ℝ, 1 ≤ K ∧ ∀ ν₁ ν₂, N (ν₁ * ν₂) ≤ K * (N ν₁ + N ν₂)) :=
  Iff.rfl

/-- Any quasi-triangle inequality with `K ≥ 1` on a nonnegative function also holds for a strict
constant `K' > 1` (specifically `K' = max K 2`), matching the convention with `K > 1`. -/
theorem exists_strict_quasiTriangleConst_of_le {n : ℕ}
    {N : QuaternionicHeisenberg n → ℝ} (hnn : ∀ ν, 0 ≤ N ν)
    (h : ∃ K : ℝ, 1 ≤ K ∧ ∀ ν₁ ν₂, N (ν₁ * ν₂) ≤ K * (N ν₁ + N ν₂)) :
    ∃ K' : ℝ, 1 < K' ∧ ∀ ν₁ ν₂, N (ν₁ * ν₂) ≤ K' * (N ν₁ + N ν₂) := by
  obtain ⟨K, _, hK⟩ := h
  refine ⟨max K 2, lt_of_lt_of_le (by norm_num) (le_max_right K 2), fun ν₁ ν₂ ↦ ?_⟩
  exact (hK ν₁ ν₂).trans
    (mul_le_mul_of_nonneg_right (le_max_left K 2) (add_nonneg (hnn ν₁) (hnn ν₂)))

/-- Variant characterization of `IsQuasiNormOfOrder` using a strict quasi-triangle constant
`K' > 1`. -/
theorem isQuasiNormOfOrder_iff_strict_const (n : ℕ) (Q : ℝ)
    (N : QuaternionicHeisenberg n → ℝ) :
    IsQuasiNormOfOrder n Q N ↔
      (∀ {ρ : ℝ}, 0 < ρ → ∀ ν, N (dilation ρ ν) = ρ ^ Q * N ν) ∧
        ((∀ ν, 0 ≤ N ν) ∧ (∀ ν, N ν = 0 ↔ ν = 1)) ∧
        (∀ ν, N ν⁻¹ = N ν) ∧
        (∃ K' : ℝ, 1 < K' ∧ ∀ ν₁ ν₂, N (ν₁ * ν₂) ≤ K' * (N ν₁ + N ν₂)) := by
  constructor
  · rintro ⟨hdil, ⟨hnn, hzero⟩, hinv, htri⟩
    exact ⟨hdil, ⟨hnn, hzero⟩, hinv, exists_strict_quasiTriangleConst_of_le hnn htri⟩
  · rintro ⟨hdil, hdef, hinv, ⟨K', hK', htri⟩⟩
    exact ⟨hdil, hdef, hinv, ⟨K', hK'.le, htri⟩⟩

/-- A **dilation-invariant quasi-norm** on `QuaternionicHeisenberg n` is a homogeneous
quasi-norm of order `1`. -/
def IsDilationInvariantQuasiNorm (n : ℕ) (N : QuaternionicHeisenberg n → ℝ) : Prop :=
  IsQuasiNormOfOrder n 1 N

/-- Definitional unfolding of `IsDilationInvariantQuasiNorm`. -/
theorem isDilationInvariantQuasiNorm_def (n : ℕ) (N : QuaternionicHeisenberg n → ℝ) :
    IsDilationInvariantQuasiNorm n N = IsQuasiNormOfOrder n 1 N := by
  rfl

/-- `IsDilationInvariantQuasiNorm` is `IsQuasiNormOfOrder` of order `1`. -/
theorem isDilationInvariantQuasiNorm_iff_order_one (n : ℕ)
    (N : QuaternionicHeisenberg n → ℝ) :
    IsDilationInvariantQuasiNorm n N ↔ IsQuasiNormOfOrder n 1 N :=
  Iff.rfl

/-- Expanded characterization of `IsDilationInvariantQuasiNorm`. -/
@[simp, grind =]
theorem isDilationInvariantQuasiNorm_iff (n : ℕ) (N : QuaternionicHeisenberg n → ℝ) :
    IsDilationInvariantQuasiNorm n N ↔
      (∀ {ρ : ℝ}, 0 < ρ → ∀ ν, N (dilation ρ ν) = ρ * N ν) ∧
        ((∀ ν, 0 ≤ N ν) ∧ (∀ ν, N ν = 0 ↔ ν = 1)) ∧
        (∀ ν, N ν⁻¹ = N ν) ∧
        (∃ K : ℝ, 1 ≤ K ∧ ∀ ν₁ ν₂, N (ν₁ * ν₂) ≤ K * (N ν₁ + N ν₂)) := by
  simp only [isDilationInvariantQuasiNorm_def, isQuasiNormOfOrder_iff, Real.rpow_one]

/-- Every `HomogeneousGroup.IsQuasiNorm` on `QuaternionicHeisenberg n` satisfies
`IsDilationInvariantQuasiNorm`. -/
theorem isDilationInvariantQuasiNorm_of_isQuasiNorm {n : ℕ}
    (N : QuaternionicHeisenberg n → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N] :
    IsDilationInvariantQuasiNorm n N := by
  refine (isDilationInvariantQuasiNorm_iff n N).mpr ⟨fun {ρ} hρ ν ↦ ?_, ⟨hN.nonneg, fun ν ↦ ?_⟩,
    hN.norm_inv, HomogeneousGroup.IsQuasiNorm.exists_quasiTriangleConst (N := N)⟩
  · rw [← homogeneousGroup_dilation_eq]
    exact hN.norm_dilation hρ ν
  · exact hN.eq_zero_iff

/-- Conversely, any continuous `IsDilationInvariantQuasiNorm` equips `QuaternionicHeisenberg n`
with a `HomogeneousGroup.IsQuasiNorm` instance. -/
theorem isQuasiNorm_of_continuous_isDilationInvariant {n : ℕ}
    {N : QuaternionicHeisenberg n → ℝ} (hcont : Continuous N)
    (hN : IsDilationInvariantQuasiNorm n N) :
    HomogeneousGroup.IsQuasiNorm N := by
  obtain ⟨hdil, ⟨hnn, hzero⟩, hinv, _⟩ := (isDilationInvariantQuasiNorm_iff n N).mp hN
  exact
    { continuous_norm := hcont
      nonneg := hnn
      norm_inv := hinv
      norm_dilation := fun {r} hr ν ↦ by
        rw [homogeneousGroup_dilation_eq]
        exact hdil hr ν
      eq_zero_iff := fun {ν} ↦ hzero ν }

/-- Two functions `N₁, N₂ : QuaternionicHeisenberg n → ℝ` are **equivalent** if there exist
positive constants `k₁, k₂ > 0` such that `k₁ * N₁ ν ≤ N₂ ν ≤ k₂ * N₁ ν` for all `ν`. -/
def AreEquivalent (n : ℕ) (N₁ N₂ : QuaternionicHeisenberg n → ℝ) : Prop :=
  ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
    ∀ ν : QuaternionicHeisenberg n, k₁ * N₁ ν ≤ N₂ ν ∧ N₂ ν ≤ k₂ * N₁ ν

/-- Definitional unfolding of `AreEquivalent`. -/
theorem areEquivalent_def (n : ℕ) (N₁ N₂ : QuaternionicHeisenberg n → ℝ) :
    AreEquivalent n N₁ N₂ =
      (∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
        ∀ ν : QuaternionicHeisenberg n, k₁ * N₁ ν ≤ N₂ ν ∧ N₂ ν ≤ k₂ * N₁ ν) := by
  rfl

/-- Characterization of `AreEquivalent`. -/
@[simp, grind =]
theorem areEquivalent_iff (n : ℕ) (N₁ N₂ : QuaternionicHeisenberg n → ℝ) :
    AreEquivalent n N₁ N₂ ↔
      ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
        ∀ ν : QuaternionicHeisenberg n, k₁ * N₁ ν ≤ N₂ ν ∧ N₂ ν ≤ k₂ * N₁ ν :=
  Iff.rfl

/-- Equivalence of quasi-norms is reflexive. -/
theorem areEquivalent_refl (n : ℕ) (N : QuaternionicHeisenberg n → ℝ) :
    AreEquivalent n N N :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun ν ↦ by simp⟩

/-- Equivalence of quasi-norms is symmetric. -/
theorem areEquivalent_symm {n : ℕ} {N₁ N₂ : QuaternionicHeisenberg n → ℝ}
    (h : AreEquivalent n N₁ N₂) : AreEquivalent n N₂ N₁ := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hbound⟩ := h
  refine ⟨k₂⁻¹, k₁⁻¹, inv_pos.mpr hk₂, inv_pos.mpr hk₁, fun ν ↦ ⟨?_, ?_⟩⟩
  · have hup := (hbound ν).2
    calc k₂⁻¹ * N₂ ν ≤ k₂⁻¹ * (k₂ * N₁ ν) := mul_le_mul_of_nonneg_left hup (inv_pos.mpr hk₂).le
      _ = N₁ ν := by rw [← mul_assoc, inv_mul_cancel₀ hk₂.ne', one_mul]
  · have hlo := (hbound ν).1
    calc N₁ ν = k₁⁻¹ * (k₁ * N₁ ν) := by rw [← mul_assoc, inv_mul_cancel₀ hk₁.ne', one_mul]
      _ ≤ k₁⁻¹ * N₂ ν := mul_le_mul_of_nonneg_left hlo (inv_pos.mpr hk₁).le

/-- Equivalence of quasi-norms is transitive. -/
theorem areEquivalent_trans {n : ℕ} {N₁ N₂ N₃ : QuaternionicHeisenberg n → ℝ}
    (h₁₂ : AreEquivalent n N₁ N₂) (h₂₃ : AreEquivalent n N₂ N₃) :
    AreEquivalent n N₁ N₃ := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hbound₁₂⟩ := h₁₂
  obtain ⟨m₁, m₂, hm₁, hm₂, hbound₂₃⟩ := h₂₃
  refine ⟨m₁ * k₁, m₂ * k₂, mul_pos hm₁ hk₁, mul_pos hm₂ hk₂, fun ν ↦ ⟨?_, ?_⟩⟩
  · calc (m₁ * k₁) * N₁ ν = m₁ * (k₁ * N₁ ν) := mul_assoc _ _ _
      _ ≤ m₁ * N₂ ν := mul_le_mul_of_nonneg_left (hbound₁₂ ν).1 hm₁.le
      _ ≤ N₃ ν := (hbound₂₃ ν).1
  · calc N₃ ν ≤ m₂ * N₂ ν := (hbound₂₃ ν).2
      _ ≤ m₂ * (k₂ * N₁ ν) := mul_le_mul_of_nonneg_left (hbound₁₂ ν).2 hm₂.le
      _ = (m₂ * k₂) * N₁ ν := (mul_assoc _ _ _).symm

/-- Bridge from `HomogeneousGroup.IsQuasiNorm.equiv`: any two `HomogeneousGroup.IsQuasiNorm`
functions on `QuaternionicHeisenberg n` satisfy `AreEquivalent`. -/
theorem areEquivalent_of_isQuasiNorm {n : ℕ}
    (N₁ N₂ : QuaternionicHeisenberg n → ℝ)
    [HomogeneousGroup.IsQuasiNorm N₁] [HomogeneousGroup.IsQuasiNorm N₂] :
    AreEquivalent n N₁ N₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, h⟩ := HomogeneousGroup.IsQuasiNorm.equiv N₁ N₂
  exact ⟨c₁, c₂, hc₁, hc₁.trans_le hc₁₂, h⟩

end Definitions

/-! ### 2. Examples 1–6 of Quaternionic Quasi-Norms and Comparisons -/

section Examples

variable {n : ℕ}

/-- **Example 1**: `koranyiNorm` is a dilation-invariant homogeneous quasi-norm on
`QuaternionicHeisenberg n`. -/
theorem isDilationInvariant_koranyiNorm :
    IsDilationInvariantQuasiNorm n koranyiNorm :=
  isDilationInvariantQuasiNorm_of_isQuasiNorm koranyiNorm

/-- Strict-constant (`K = 2 > 1`) form of Cygan's triangle inequality for `koranyiNorm`. -/
theorem koranyiNorm_mul_le_two (p q : QuaternionicHeisenberg n) :
    koranyiNorm (p * q) ≤ 2 * (koranyiNorm p + koranyiNorm q) := by
  have h1 := koranyiNorm_mul_le p q
  linarith [koranyiNorm_nonneg p, koranyiNorm_nonneg q]

/-- Fourth-power triangle bound `‖u + v‖ ^ 4 ≤ 8 * (‖u‖ ^ 4 + ‖v‖ ^ 4)` in any seminormed
additive group. -/
theorem norm_add_pow_four_le {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 4 ≤ 8 * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
  have h1 : ‖u + v‖ ^ 4 ≤ (‖u‖ + ‖v‖) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 4
  have h2 : (‖u‖ + ‖v‖) ^ 4 ≤ 8 * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
    have hsq : 0 ≤ (‖u‖ - ‖v‖) ^ 2 * (7 * ‖u‖ ^ 2 + 10 * ‖u‖ * ‖v‖ + 7 * ‖v‖ ^ 2) :=
      mul_nonneg (sq_nonneg _)
        (by positivity [norm_nonneg u, norm_nonneg v])
    linarith
  exact h1.trans h2

private noncomputable def modelFstCLM (n : ℕ) :
    ModelSpace n →L[ℝ] PiLp 2 (fun _ : Fin n ↦ ℍ) :=
  (ContinuousLinearMap.fst ℝ (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap

private noncomputable def modelSndCLM (n : ℕ) :
    ModelSpace n →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.snd ℝ (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).toContinuousLinearMap

private theorem koranyiNorm_pow_four_comp_toModel_symm (x : ModelSpace n) :
    koranyiNorm (toModel.symm x) ^ 4 = ‖modelFstCLM n x‖ ^ 4 + ‖modelSndCLM n x‖ ^ 2 := by
  rw [toModel_symm_apply, koranyiNorm_pow_four]
  rfl

/-- The fourth power `koranyiNorm (toModel.symm x) ^ 4` is everywhere `C^∞` (in fact analytic)
on the model coordinate space `ModelSpace n`. -/
theorem contDiff_koranyiNorm_pow_four_comp_toModel_symm :
    ContDiff ℝ ∞ (fun x : ModelSpace n ↦ koranyiNorm (toModel.symm x) ^ 4) := by
  have h_eq : (fun x : ModelSpace n ↦ koranyiNorm (toModel.symm x) ^ 4) =
      fun x ↦ (‖modelFstCLM n x‖ ^ 2) ^ 2 + ‖modelSndCLM n x‖ ^ 2 := by
    funext x
    rw [koranyiNorm_pow_four_comp_toModel_symm]
    ring
  rw [h_eq]
  exact (((modelFstCLM n).contDiff.norm_sq ℝ).pow 2).add ((modelSndCLM n).contDiff.norm_sq ℝ)

/-- **Example 1 (smoothness away from the identity, model chart)**: `koranyiNorm ∘ toModel.symm`
is `C^∞` at every `x : ModelSpace n` with `toModel.symm x ≠ 1`. -/
theorem contDiffAt_koranyiNorm_comp_toModel_symm {x : ModelSpace n}
    (hx : toModel.symm x ≠ 1) :
    ContDiffAt ℝ ∞ (koranyiNorm ∘ (toModel (n := n)).symm) x := by
  have h_eq : (koranyiNorm ∘ (toModel (n := n)).symm) =
      fun y ↦ Real.sqrt (Real.sqrt (koranyiNorm (toModel.symm y) ^ 4)) := by
    funext y
    rw [Function.comp_apply, koranyiNorm_pow_four, ← koranyiNorm_def]
  rw [h_eq]
  have hkn : koranyiNorm (toModel.symm x) ≠ 0 :=
    mt koranyiNorm_eq_zero_iff.mp hx
  have h4_ne : koranyiNorm (toModel.symm x) ^ 4 ≠ 0 := pow_ne_zero 4 hkn
  have h2_ne : Real.sqrt (koranyiNorm (toModel.symm x) ^ 4) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (pow_nonneg (koranyiNorm_nonneg _) 4) h4_ne.symm)).ne'
  exact ((contDiff_koranyiNorm_pow_four_comp_toModel_symm.contDiffAt).sqrt h4_ne).sqrt h2_ne

/-- `koranyiNorm ∘ toModel.symm` is `C^∞` on the open punctured model space
`{x : ModelSpace n | toModel.symm x ≠ 1}`. -/
theorem contDiffOn_koranyiNorm_comp_toModel_symm :
    ContDiffOn ℝ ∞ (koranyiNorm ∘ (toModel (n := n)).symm)
      {x : ModelSpace n | toModel.symm x ≠ 1} :=
  fun _ hx ↦ (contDiffAt_koranyiNorm_comp_toModel_symm hx).contDiffWithinAt

private noncomputable def euclidHorizCLM (n : ℕ) :
    ((Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      PiLp 2 (fun _ : Fin n ↦ ℍ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℍ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun j : Fin n ↦
      Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 4)) j)).comp
      (ContinuousLinearMap.fst ℝ (Fin n → EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3))))

private noncomputable def euclidVertCLM (n : ℕ) :
    ((Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.snd ℝ (Fin n → EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3))

/-- **Example 1 (smoothness away from the identity, Euclidean coordinates)**:
`koranyiNorm ∘ homeomorphEuclideanProd.symm` is `C^∞` at every point outside `1`. -/
theorem contDiffAt_koranyiNorm_comp_homeomorphEuclideanProd_symm
    {x : (Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3)}
    (hx : homeomorphEuclideanProd.symm x ≠ 1) :
    ContDiffAt ℝ ∞ (koranyiNorm ∘ (homeomorphEuclideanProd (n := n)).symm) x := by
  have h4 : ContDiff ℝ ∞
      (fun y ↦ koranyiNorm (homeomorphEuclideanProd (n := n).symm y) ^ 4) := by
    have h_eq : (fun y ↦ koranyiNorm (homeomorphEuclideanProd (n := n).symm y) ^ 4) =
        fun y ↦ (‖euclidHorizCLM n y‖ ^ 2) ^ 2 + ‖euclidVertCLM n y‖ ^ 2 := by
      funext y
      rw [koranyiNorm_pow_four, homeomorphEuclideanProd_symm_apply]
      ring_nf
      rfl
    rw [h_eq]
    exact (((euclidHorizCLM n).contDiff.norm_sq ℝ).pow 2).add
      ((euclidVertCLM n).contDiff.norm_sq ℝ)
  have h_eq : (koranyiNorm ∘ (homeomorphEuclideanProd (n := n)).symm) =
      fun y ↦ Real.sqrt (Real.sqrt (koranyiNorm (homeomorphEuclideanProd.symm y) ^ 4)) := by
    funext y
    rw [Function.comp_apply, koranyiNorm_pow_four, ← koranyiNorm_def]
  rw [h_eq]
  have hkn : koranyiNorm (homeomorphEuclideanProd.symm x) ≠ 0 :=
    mt koranyiNorm_eq_zero_iff.mp hx
  have h4_ne : koranyiNorm (homeomorphEuclideanProd.symm x) ^ 4 ≠ 0 := pow_ne_zero 4 hkn
  have h2_ne : Real.sqrt (koranyiNorm (homeomorphEuclideanProd.symm x) ^ 4) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (pow_nonneg (koranyiNorm_nonneg _) 4) h4_ne.symm)).ne'
  exact ((h4.contDiffAt).sqrt h4_ne).sqrt h2_ne

/-- `koranyiNorm ∘ homeomorphEuclideanProd.symm` is `C^∞` on the punctured Euclidean
coordinate space `{x | homeomorphEuclideanProd.symm x ≠ 1}`. -/
theorem contDiffOn_koranyiNorm_comp_homeomorphEuclideanProd_symm :
    ContDiffOn ℝ ∞ (koranyiNorm ∘ (homeomorphEuclideanProd (n := n)).symm)
      {x : (Fin n → EuclideanSpace ℝ (Fin 4)) × EuclideanSpace ℝ (Fin 3) |
        homeomorphEuclideanProd.symm x ≠ 1} :=
  fun _ hx ↦ (contDiffAt_koranyiNorm_comp_homeomorphEuclideanProd_symm hx).contDiffWithinAt

/-- **Example 1 (intrinsic manifold smoothness away from the identity)**: on the manifold
`QuaternionicHeisenberg n`, `koranyiNorm` is `C^∞` at every `p ≠ 1`. -/
theorem contMDiffAt_koranyiNorm {p : QuaternionicHeisenberg n} (hp : p ≠ 1) :
    ContMDiffAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ℝ) ∞ (koranyiNorm (n := n)) p := by
  have hp' : toModel.symm (toModel p) ≠ 1 := by simpa using hp
  have hcd : ContMDiffAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ℝ) ∞
      (koranyiNorm ∘ (toModel (n := n)).symm) (toModelDiffeo p) := by
    rw [toModelDiffeo_apply]
    exact (contDiffAt_koranyiNorm_comp_toModel_symm hp').contMDiffAt
  have hcomp := hcd.comp p ((toModelDiffeo (n := n)).contMDiff.of_le le_top).contMDiffAt
  simpa [Function.comp_def, toModelDiffeo_apply] using hcomp

/-- **Example 1 (intrinsic manifold smoothness on `QuaternionicHeisenberg n \ {1}`)**:
`koranyiNorm` is `C^∞` on `{p : QuaternionicHeisenberg n | p ≠ 1}`. -/
theorem contMDiffOn_koranyiNorm :
    ContMDiffOn 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ℝ) ∞ (koranyiNorm (n := n))
      {p : QuaternionicHeisenberg n | p ≠ 1} :=
  fun _ hp ↦ (contMDiffAt_koranyiNorm hp).contMDiffWithinAt

/-- **Example 2**: `follandSteinGauge` is a dilation-invariant homogeneous quasi-norm on
`QuaternionicHeisenberg n`. -/
theorem isDilationInvariant_follandSteinGauge :
    IsDilationInvariantQuasiNorm n follandSteinGauge :=
  isDilationInvariantQuasiNorm_of_isQuasiNorm follandSteinGauge

/-- **Example 2 (explicit quasi-triangle constant `√2 > 1`)**: `follandSteinGauge` satisfies
the quasi-triangle inequality with explicit constant `√2`. -/
theorem follandSteinGauge_quasiTriangle :
    1 < Real.sqrt 2 ∧ ∀ p q : QuaternionicHeisenberg n,
      follandSteinGauge (p * q) ≤ Real.sqrt 2 * (follandSteinGauge p + follandSteinGauge q) :=
  ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two,
    follandSteinGauge_mul_le⟩

/-- **Example 2 (explicit two-sided equivalence)**:
`1 * koranyiNorm p ≤ follandSteinGauge p ≤ √2 * koranyiNorm p` for all `p`. -/
theorem equiv_follandSteinGauge_koranyiNorm (p : QuaternionicHeisenberg n) :
    1 * koranyiNorm p ≤ follandSteinGauge p ∧
      follandSteinGauge p ≤ Real.sqrt 2 * koranyiNorm p :=
  ⟨by rw [one_mul]; exact koranyiNorm_le_follandSteinGauge p,
    follandSteinGauge_le_sqrt_two_mul_koranyiNorm p⟩

/-- **Example 2**: `koranyiNorm` and `follandSteinGauge` satisfy `AreEquivalent`. -/
theorem areEquivalent_koranyiNorm_follandSteinGauge :
    AreEquivalent n koranyiNorm follandSteinGauge :=
  ⟨1, Real.sqrt 2, zero_lt_one, Real.sqrt_pos.mpr zero_lt_two,
    equiv_follandSteinGauge_koranyiNorm⟩

/-- **Example 3**: For every `α > 0`, `alphaNorm α` is a dilation-invariant homogeneous
quasi-norm on `QuaternionicHeisenberg n` (coinciding with `koranyiNorm` when `α = 4`). -/
theorem isDilationInvariant_alphaNorm {α : ℝ} (hα : 0 < α) :
    IsDilationInvariantQuasiNorm n (alphaNorm α) := by
  have : HomogeneousGroup.IsQuasiNorm (alphaNorm (n := n) α) := isQuasiNorm_alphaNorm hα
  exact isDilationInvariantQuasiNorm_of_isQuasiNorm (alphaNorm α)

/-- **Example 3 (explicit two-sided equivalence)**: for every `α > 0`,
`2 ^ (-(1 / 4 : ℝ)) * koranyiNorm p ≤ alphaNorm α p ≤ 2 ^ (1 / α) * koranyiNorm p`. -/
theorem equiv_alphaNorm_koranyiNorm {α : ℝ} (hα : 0 < α) (p : QuaternionicHeisenberg n) :
    (2 : ℝ) ^ (-(1 / 4 : ℝ)) * koranyiNorm p ≤ alphaNorm α p ∧
      alphaNorm α p ≤ (2 : ℝ) ^ (1 / α) * koranyiNorm p := by
  constructor
  · have hk := koranyiNorm_le_rpow_two_mul_maxNorm p
    have hm := maxNorm_le_alphaNorm hα p
    have hmul : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * koranyiNorm p ≤ maxNorm p := by
      calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * koranyiNorm p
          ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm p) :=
            mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg zero_le_two _)
        _ = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / 4)) * maxNorm p := by ring
        _ = maxNorm p := by
            rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, one_mul]
    exact hmul.trans hm
  · exact (alphaNorm_le_rpow_two_mul_maxNorm hα p).trans
      (mul_le_mul_of_nonneg_left (maxNorm_le_koranyiNorm p) (Real.rpow_nonneg zero_le_two _))

/-- **Example 3**: For every `α > 0`, `koranyiNorm` and `alphaNorm α` satisfy
`AreEquivalent`. -/
theorem areEquivalent_koranyiNorm_alphaNorm {α : ℝ} (hα : 0 < α) :
    AreEquivalent n koranyiNorm (alphaNorm α) :=
  ⟨(2 : ℝ) ^ (-(1 / 4 : ℝ)), (2 : ℝ) ^ (1 / α),
    Real.rpow_pos_of_pos zero_lt_two _, Real.rpow_pos_of_pos zero_lt_two _,
    equiv_alphaNorm_koranyiNorm hα⟩

/-- **Example 4**: `boxNorm` fails to be a dilation-invariant quasi-norm on
`QuaternionicHeisenberg n`. -/
theorem not_isDilationInvariant_boxNorm :
    ¬ IsDilationInvariantQuasiNorm n boxNorm := by
  intro h
  refine not_homogeneous_boxNorm (n := n) fun r hr p ↦ ?_
  exact ((isDilationInvariantQuasiNorm_iff n boxNorm).mp h).1 hr p

/-- **Example 4**: `boxNorm` and `koranyiNorm` do not satisfy `AreEquivalent`. -/
theorem not_areEquivalent_boxNorm_koranyiNorm :
    ¬ AreEquivalent n boxNorm koranyiNorm := by
  intro h
  exact not_equiv_boxNorm_koranyiNorm (n := n) (areEquivalent_symm h)

/-- **Example 5**: `maxNorm` is a dilation-invariant homogeneous quasi-norm on
`QuaternionicHeisenberg n`. -/
theorem isDilationInvariant_maxNorm :
    IsDilationInvariantQuasiNorm n maxNorm :=
  isDilationInvariantQuasiNorm_of_isQuasiNorm maxNorm

/-- **Example 5 (explicit comparison)**:
`maxNorm p ≤ koranyiNorm p ≤ 2 ^ (1 / 4) * maxNorm p` for all `p`. -/
theorem equiv_maxNorm_koranyiNorm (p : QuaternionicHeisenberg n) :
    maxNorm p ≤ koranyiNorm p ∧
      koranyiNorm p ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm p :=
  ⟨maxNorm_le_koranyiNorm p, koranyiNorm_le_rpow_two_mul_maxNorm p⟩

/-- **Example 5**: `maxNorm` and `koranyiNorm` satisfy `AreEquivalent`. -/
theorem areEquivalent_maxNorm_koranyiNorm :
    AreEquivalent n maxNorm koranyiNorm :=
  ⟨1, (2 : ℝ) ^ ((1 : ℝ) / 4), zero_lt_one, Real.rpow_pos_of_pos zero_lt_two _,
    fun p ↦ ⟨by rw [one_mul]; exact (equiv_maxNorm_koranyiNorm p).1,
      (equiv_maxNorm_koranyiNorm p).2⟩⟩

/-- **Example 6**: For `n ≥ 1` (`[NeZero n]`), the Carnot–Carathéodory distance from the
identity `fun p ↦ subRiemannianDist 1 p` is a dilation-invariant homogeneous quasi-norm. -/
theorem isDilationInvariant_subRiemannianDist [NeZero n] :
    IsDilationInvariantQuasiNorm n (fun p ↦ subRiemannianDist 1 p) :=
  isDilationInvariantQuasiNorm_of_isQuasiNorm (fun p ↦ subRiemannianDist 1 p)

/-- **Example 6 (Ball–Box / Korányi equivalence)**: for `n ≥ 1`,
`(1 / 2) * koranyiNorm p ≤ subRiemannianDist 1 p ≤ 7 * koranyiNorm p`. -/
theorem equiv_subRiemannianDist_koranyiNorm [NeZero n] (p : QuaternionicHeisenberg n) :
    (1 / 2 : ℝ) * koranyiNorm p ≤ subRiemannianDist 1 p ∧
      subRiemannianDist 1 p ≤ 7 * koranyiNorm p := by
  have hlo := koranyiNorm_div_two_le_subRiemannianDist (1 : QuaternionicHeisenberg n) p
  have hhi := subRiemannianDist_le_seven_mul_koranyiNorm (1 : QuaternionicHeisenberg n) p
  simp only [inv_one, one_mul] at hlo hhi
  exact ⟨by linarith, hhi⟩

/-- **Example 6**: For `n ≥ 1`, `koranyiNorm` and `fun p ↦ subRiemannianDist 1 p` satisfy
`AreEquivalent`. -/
theorem areEquivalent_koranyiNorm_subRiemannianDist [NeZero n] :
    AreEquivalent n koranyiNorm (fun p ↦ subRiemannianDist 1 p) :=
  ⟨(1 / 2 : ℝ), 7, by norm_num, by norm_num, equiv_subRiemannianDist_koranyiNorm⟩

end Examples

/-! ### 3. Verified Section 2 Errata Disproofs and Sharp Repairs -/

section Errata

/-- **Erratum (conflation of quasi-norm homogeneity degree with `Q = 4n + 6`)**: for every
`n : ℕ`, `koranyiNorm` is NOT homogeneous of degree `(4 * n + 6 : ℝ)`. -/
theorem not_deg_homDim_koranyiNorm (n : ℕ) :
    ¬ (∀ {r : ℝ}, 0 < r → ∀ p : QuaternionicHeisenberg n,
      koranyiNorm (dilation r p) = r ^ (4 * n + 6 : ℝ) * koranyiNorm p) := by
  intro h
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 1]⟩
  have hvert : ‖p.vert‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg p.vert), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [p]
  have hp : koranyiNorm p = 1 := by
    rw [koranyiNorm_def, show p.horiz = 0 from rfl, norm_zero, hvert]
    norm_num
  have h2 := h (by norm_num : (0 : ℝ) < 2) p
  rw [koranyiNorm_dilation, abs_of_pos (by norm_num : (0 : ℝ) < 2), hp, mul_one, mul_one] at h2
  have hexp : (6 : ℝ) ≤ 4 * (n : ℝ) + 6 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ (4 * (n : ℝ) + 6) := by
    calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * (n : ℝ) + 6) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  linarith

/-- For every `n : ℕ`, `koranyiNorm` is NOT a quasi-norm of order `4 * n + 6`. -/
theorem not_isQuasiNormOfOrder_homDim_koranyiNorm (n : ℕ) :
    ¬ IsQuasiNormOfOrder n (4 * n + 6 : ℝ) koranyiNorm := by
  intro h
  exact not_deg_homDim_koranyiNorm n h.1

/-- **Sharp clarification of the degree `4 * n + 6`**: `koranyiNorm` is a quasi-norm of order
`1`, while `4 * n + 6` is the homogeneous dimension governing Haar measure scaling under
`dilation r`. -/
theorem koranyiNorm_homDim_clarification (n : ℕ) {r : ℝ} (hr : 0 < r)
    (s : Set (QuaternionicHeisenberg n)) :
    IsQuasiNormOfOrder n 1 koranyiNorm ∧
      volume (dilation r '' s) = ENNReal.ofReal (r ^ (4 * n + 6 : ℝ)) * volume s :=
  ⟨isDilationInvariant_koranyiNorm, volume_image_dilation hr s⟩

/-- **Erratum (product typo `t + t + 2 Im(q · \bar{q'})`)**: the literal formula with `p.vert +
p.vert` and `quatDot p.horiz q.horiz` does not coincide with group multiplication on
`QuaternionicHeisenberg n` for any `n : ℕ`. -/
theorem not_typoMul_eq_mul (n : ℕ) :
    ¬ (∀ p q : QuaternionicHeisenberg n,
      (⟨p.horiz + q.horiz,
        p.vert + p.vert + (2 : ℝ) • quatIm (quatDot p.horiz q.horiz)⟩ :
          QuaternionicHeisenberg n) = p * q) := by
  intro h
  let q : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 1]⟩
  have h1q := congrArg (fun x : QuaternionicHeisenberg n ↦ x.vert 2) (h 1 q)
  simp [q] at h1q

/-- The literal typo product with `p.vert + p.vert` fails to have `1` as a right identity. -/
theorem not_typoMul_mul_one (n : ℕ) :
    ¬ (∀ p : QuaternionicHeisenberg n,
      (⟨p.horiz + (1 : QuaternionicHeisenberg n).horiz,
        p.vert + p.vert +
          (2 : ℝ) • quatIm (quatDot p.horiz (1 : QuaternionicHeisenberg n).horiz)⟩ :
          QuaternionicHeisenberg n) = p) := by
  intro h
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 1]⟩
  have hp := congrArg (fun x : QuaternionicHeisenberg n ↦ x.vert 2) (h p)
  simp [p] at hp

/-- The literal typo product with `p.vert + p.vert` is not associative for any `n : ℕ`. -/
theorem not_typoMul_assoc (n : ℕ) :
    ¬ (∀ p q r : QuaternionicHeisenberg n,
      let f : QuaternionicHeisenberg n → QuaternionicHeisenberg n → QuaternionicHeisenberg n :=
        fun x y ↦
          ⟨x.horiz + y.horiz, x.vert + x.vert + (2 : ℝ) • quatIm (quatDot x.horiz y.horiz)⟩
      f (f p q) r = f p (f q r)) := by
  intro h
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 1]⟩
  have hp := congrArg (fun x : QuaternionicHeisenberg n ↦ x.vert 2) (h p 1 1)
  simp [p] at hp

/-- Even after fixing `t + t` to `t + t'`, the reversed `quatDot p.horiz q.horiz` term does not
agree with `QuaternionicHeisenberg` multiplication when `n ≥ 1`. -/
theorem not_mul_eq_swapped_quatDot (n : ℕ) [NeZero n] :
    ¬ (∀ p q : QuaternionicHeisenberg n,
      (⟨p.horiz + q.horiz,
        p.vert + q.vert + (2 : ℝ) • quatIm (quatDot p.horiz q.horiz)⟩ :
          QuaternionicHeisenberg n) = p * q) := by
  intro h
  let p : QuaternionicHeisenberg n :=
    ⟨WithLp.toLp 2 (fun k : Fin n ↦ if k = 0 then (1 : ℍ) else 0), 0⟩
  let q : QuaternionicHeisenberg n :=
    ⟨WithLp.toLp 2 (fun k : Fin n ↦ if k = 0 then (⟨0, 1, 0, 0⟩ : ℍ) else 0), 0⟩
  have hdot : quatDot p.horiz q.horiz = (⟨0, -1, 0, 0⟩ : ℍ) := by
    rw [quatDot_def, Finset.sum_eq_single (0 : Fin n)]
    · simp [p, q]
    · intro k _ hk; simp [p, hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  have hdot_swap : quatDot q.horiz p.horiz = (⟨0, 1, 0, 0⟩ : ℍ) := by
    rw [← star_quatDot p.horiz q.horiz, hdot]
    ext <;> simp
  have hv := congrArg (fun x : QuaternionicHeisenberg n ↦ x.vert 0) (h p q)
  simp only [mul_vert, hdot, hdot_swap, show p.vert = 0 from rfl, show q.vert = 0 from rfl,
    zero_add, PiLp.smul_apply, smul_eq_mul, quatIm_apply_zero] at hv
  norm_num at hv

/-- **Sharp repair of the group multiplication formula**: vertical multiplication uses
`p.vert + q.vert + 2 • quatIm (quatDot q.horiz p.horiz)`. -/
private lemma mul_vert_eq {n : ℕ} (p q : QuaternionicHeisenberg n) :
    (p * q).vert = p.vert + q.vert + (2 : ℝ) • quatIm (quatDot q.horiz p.horiz) :=
  QuaternionicHeisenberg.mul_vert p q

/-- **Erratum (missing factor `2` in `‖t + t'‖ ^ 2 ≤ ‖t‖ ^ 2 + ‖t'‖ ^ 2`)**: the inequality
without the factor `2` fails on `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_norm_add_sq_le_add :
    ¬ (∀ t t' : EuclideanSpace ℝ (Fin 3), ‖t + t'‖ ^ 2 ≤ ‖t‖ ^ 2 + ‖t'‖ ^ 2) := by
  intro h
  let t : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have ht : ‖t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [t]
  have htt : ‖t + t‖ ^ 2 = 4 := by
    rw [← two_smul ℝ t, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow, ht]
    norm_num
  linarith [h t t]

/-- **Sharp repair of `‖t + t'‖ ^ 2` bound**: `‖t + t'‖ ^ 2 ≤ 2 * (‖t‖ ^ 2 + ‖t'‖ ^ 2)` in any
seminormed additive group. -/
theorem norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (t t' : E) :
    ‖t + t'‖ ^ 2 ≤ 2 * (‖t‖ ^ 2 + ‖t'‖ ^ 2) := by
  have h1 : ‖t + t'‖ ^ 2 ≤ (‖t‖ + ‖t'‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le t t') 2
  have h2 : (‖t‖ + ‖t'‖) ^ 2 ≤ 2 * (‖t‖ ^ 2 + ‖t'‖ ^ 2) := by
    nlinarith [sq_nonneg (‖t‖ - ‖t'‖)]
  exact h1.trans h2

/-- Repaired fourth-power product bound `koranyiNorm (p * q) ^ 4 ≤ 8 * (koranyiNorm p ^ 4 +
koranyiNorm q ^ 4)` (also directly following from Cygan's triangle inequality). -/
theorem koranyiNorm_mul_pow_four_le_eight_mul {n : ℕ} (p q : QuaternionicHeisenberg n) :
    koranyiNorm (p * q) ^ 4 ≤ 8 * (koranyiNorm p ^ 4 + koranyiNorm q ^ 4) := by
  have h1 : koranyiNorm (p * q) ^ 4 ≤ (koranyiNorm p + koranyiNorm q) ^ 4 :=
    pow_le_pow_left₀ (koranyiNorm_nonneg _) (koranyiNorm_mul_le p q) 4
  have h2 :
      (koranyiNorm p + koranyiNorm q) ^ 4 ≤ 8 * (koranyiNorm p ^ 4 + koranyiNorm q ^ 4) := by
    have hsq : 0 ≤ (koranyiNorm p - koranyiNorm q) ^ 2 *
        (7 * koranyiNorm p ^ 2 + 10 * koranyiNorm p * koranyiNorm q + 7 * koranyiNorm q ^ 2) :=
      mul_nonneg (sq_nonneg _)
        (by positivity [koranyiNorm_nonneg p, koranyiNorm_nonneg q])
    linarith
  exact h1.trans h2

/-- **Erratum (missing fourth power on RHS of `koranyiNorm (p * q) ^ 4`)**: for every `n : ℕ`,
there is NO `K : ℝ` such that `koranyiNorm (p * q) ^ 4 ≤ K * (koranyiNorm p + koranyiNorm q)` for
all `p, q`. -/
theorem not_koranyiNorm_pow_four_le_mul_sum (n : ℕ) :
    ¬ (∃ K : ℝ, ∀ p q : QuaternionicHeisenberg n,
      koranyiNorm (p * q) ^ 4 ≤ K * (koranyiNorm p + koranyiNorm q)) := by
  rintro ⟨K, hK⟩
  let R : ℝ := max |K| 1 + 1
  have hR2 : 2 ≤ R := by
    have : 1 ≤ max |K| 1 := le_max_right _ _
    linarith
  have hR_pos : 0 < R := by linarith
  have hKR : K < R := lt_of_le_of_lt (le_abs_self K) (by
    have : |K| ≤ max |K| 1 := le_max_left _ _
    linarith)
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, R ^ 2]⟩
  have hp_vert : ‖p.vert‖ = R ^ 2 := by
    rw [← Real.sqrt_sq (norm_nonneg p.vert), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (sq_nonneg R)]
  have hpK : koranyiNorm p = R := by
    rw [koranyiNorm_def, show p.horiz = 0 from rfl, norm_zero, hp_vert]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (sq_nonneg R), Real.sqrt_sq hR_pos.le]
  have hpp_vert : ‖(p * p).vert‖ = 2 * R ^ 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (p * p).vert), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [mul_vert, quatDot_zero_left, map_zero, smul_zero, add_zero, PiLp.add_apply, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_add, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    rw [show (R ^ 2 + R ^ 2) ^ 2 = (2 * R ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hpp4 : koranyiNorm (p * p) ^ 4 = 4 * R ^ 4 := by
    rw [koranyiNorm_pow_four, mul_horiz, show p.horiz = 0 from rfl, add_zero, norm_zero, hpp_vert]
    ring
  have hbad := hK p p
  rw [hpp4, hpK] at hbad
  have h1 : K * (R + R) ≤ R * (R + R) := mul_le_mul_of_nonneg_right hKR.le (by linarith)
  have hR_sq : 4 ≤ R ^ 2 := by nlinarith
  have h2 : R * (R + R) < 4 * R ^ 4 := by nlinarith [sq_nonneg R]
  linarith

/-- **Sharp repair of the fourth-power product bound**:
`koranyiNorm (p * q) ^ 4 ≤ (koranyiNorm p + koranyiNorm q) ^ 4` via `koranyiNorm_mul_le`. -/
theorem koranyiNorm_mul_pow_four_le {n : ℕ} (p q : QuaternionicHeisenberg n) :
    koranyiNorm (p * q) ^ 4 ≤ (koranyiNorm p + koranyiNorm q) ^ 4 :=
  pow_le_pow_left₀ (koranyiNorm_nonneg _) (koranyiNorm_mul_le p q) 4

/-- **Erratum (`follandSteinGauge` does NOT differ from `koranyiNorm` merely by scaling)**:
for every `n ≥ 1` (`[NeZero n]`), there is no constant `c : ℝ` with
`follandSteinGauge p = c * koranyiNorm p` for all `p`. -/
theorem not_exists_const_mul_koranyiNorm_eq_follandSteinGauge (n : ℕ) [NeZero n] :
    ¬ (∃ c : ℝ, ∀ p : QuaternionicHeisenberg n, follandSteinGauge p = c * koranyiNorm p) := by
  rintro ⟨c, hc⟩
  let e₀ : PiLp 2 (fun _ : Fin n ↦ ℍ) := WithLp.toLp 2 (fun k : Fin n ↦ if k = 0 then 1 else 0)
  have he₀ : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₀), PiLp.norm_sq_eq_of_L2,
      Finset.sum_eq_single (0 : Fin n)]
    · simp [e₀]
    · intro k _ hk; simp [e₀, hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hv₀ : ‖v₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg v₀), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [v₀]
  let p₁ : QuaternionicHeisenberg n := ⟨e₀, 0⟩
  let p₂ : QuaternionicHeisenberg n := ⟨e₀, v₀⟩
  have hp1_fs : follandSteinGauge p₁ = 1 := by
    rw [follandSteinGauge_def]
    simp [p₁, he₀]
  have hp1_k : koranyiNorm p₁ = 1 := by
    rw [koranyiNorm_def]
    simp [p₁, he₀]
  have hc1 : c = 1 := by
    have h1 := hc p₁
    rw [hp1_fs, hp1_k, mul_one] at h1
    exact h1.symm
  have h2 := hc p₂
  rw [hc1, one_mul] at h2
  have h2_pow4 := congrArg (fun x : ℝ ↦ x ^ 4) h2
  have hfs2 : follandSteinGauge p₂ ^ 2 = 2 := by
    rw [follandSteinGauge_def, Real.sq_sqrt (by positivity)]
    simp [p₂, he₀, hv₀]
    norm_num
  have hfs4 : follandSteinGauge p₂ ^ 4 = 4 := by
    rw [show follandSteinGauge p₂ ^ 4 = (follandSteinGauge p₂ ^ 2) ^ 2 by ring, hfs2]
    norm_num
  have hk4 : koranyiNorm p₂ ^ 4 = 2 := by
    rw [koranyiNorm_pow_four]
    simp [p₂, he₀, hv₀]
    norm_num
  rw [hfs4, hk4] at h2_pow4
  norm_num at h2_pow4

/-- Similarly, for every `n ≥ 1`, there is no constant `c : ℝ` with
`koranyiNorm p = c * follandSteinGauge p` for all `p`. -/
theorem not_exists_const_mul_follandSteinGauge_eq_koranyiNorm (n : ℕ) [NeZero n] :
    ¬ (∃ c : ℝ, ∀ p : QuaternionicHeisenberg n, koranyiNorm p = c * follandSteinGauge p) := by
  rintro ⟨c, hc⟩
  refine not_exists_const_mul_koranyiNorm_eq_follandSteinGauge n ⟨c⁻¹, fun p ↦ ?_⟩
  by_cases hp : p = 1
  · simp [hp]
  · have hk_pos : 0 < koranyiNorm p :=
      lt_of_le_of_ne (koranyiNorm_nonneg p) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hp))
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h0 := hc p
      rw [hc0, zero_mul] at h0
      exact hk_pos.ne' h0
    have h := hc p
    rw [h, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

/-- Sharpness of `[NeZero n]` in the `follandSteinGauge` vs. `koranyiNorm` scaling disproof:
when `n = 0`, the horizontal factor vanishes and the two gauges coincide identically. -/
theorem follandSteinGauge_eq_koranyiNorm_zero (p : QuaternionicHeisenberg 0) :
    follandSteinGauge p = koranyiNorm p := by
  have hp_horiz : p.horiz = 0 := PiLp.ext fun i ↦ i.elim0
  rw [follandSteinGauge_def, koranyiNorm_def, hp_horiz, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [Real.sqrt_sq (norm_nonneg _)]

/-- **Erratum (`(|q|^4 + |t|^4)^{1/4}` exponent typo)**: replacing `‖t‖ ^ 2` by `‖t‖ ^ 4` in
`koranyiNorm` produces a different function for every `n : ℕ`. -/
theorem not_quartic_vert_eq_koranyiNorm (n : ℕ) :
    ¬ (∀ p : QuaternionicHeisenberg n,
      Real.sqrt (Real.sqrt (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 4)) = koranyiNorm p) := by
  intro h
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 4]⟩
  have hvert : ‖p.vert‖ = 4 := by
    rw [← Real.sqrt_sq (norm_nonneg p.vert), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [p]
  have hp := h p
  rw [show p.horiz = 0 from rfl, norm_zero, hvert, koranyiNorm_def, show p.horiz = 0 from rfl,
    norm_zero, hvert] at hp
  have h1 : Real.sqrt (Real.sqrt ((0 : ℝ) ^ 4 + (4 : ℝ) ^ 4)) = 4 := by
    rw [zero_pow (by norm_num), zero_add, show (4 : ℝ) ^ 4 = 16 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (Real.sqrt ((0 : ℝ) ^ 4 + (4 : ℝ) ^ 2)) = 2 := by
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2] at hp
  norm_num at hp

/-- With `‖t‖ ^ 4` in place of `‖t‖ ^ 2`, even the `2 ^ (1 / 4) * maxNorm p` upper bound fails
for every `n : ℕ` (witness `p = ⟨0, ![0, 0, 4]⟩`). -/
theorem not_quartic_vert_le_rpow_two_mul_maxNorm (n : ℕ) :
    ¬ (∀ p : QuaternionicHeisenberg n,
      Real.sqrt (Real.sqrt (‖p.horiz‖ ^ 4 + ‖p.vert‖ ^ 4)) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 4) * maxNorm p) := by
  intro h
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 4]⟩
  have hvert : ‖p.vert‖ = 4 := by
    rw [← Real.sqrt_sq (norm_nonneg p.vert), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [p]
  have hmax : maxNorm p = 2 := by
    rw [maxNorm_def, show p.horiz = 0 from rfl, norm_zero, hvert,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hbad := h p
  rw [show p.horiz = 0 from rfl, norm_zero, hvert, hmax] at hbad
  have hlhs : Real.sqrt (Real.sqrt ((0 : ℝ) ^ 4 + (4 : ℝ) ^ 4)) = 4 := by
    rw [zero_pow (by norm_num), zero_add, show (4 : ℝ) ^ 4 = 16 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hlhs] at hbad
  have hpow4 := pow_le_pow_left₀ (by norm_num) hbad 4
  have hrhs4 : ((2 : ℝ) ^ ((1 : ℝ) / 4) * 2) ^ 4 = 32 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul zero_le_two]
    norm_num
  rw [hrhs4] at hpow4
  norm_num at hpow4

end Errata

end Papers.arxiv_2509_06961
