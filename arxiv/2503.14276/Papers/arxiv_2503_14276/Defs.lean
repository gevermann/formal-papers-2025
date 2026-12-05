module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkeun Oh, "On decoupling and
   restriction estimates", arXiv:2503.14276 (arXiv:2503.14276v1),
   https://arxiv.org/abs/2503.14276, DOI: https://doi.org/10.1017/s030500412510145x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Conjecture
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Projection
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Anisotropic Decoupling Predicates and Block Coordinate Geometry

Foundational definitions, statement predicates, and two-block coordinate geometry on
`EuclideanSpace ℝ (Fin (2 * m + 1))` for `arXiv:2503.14276v1`.

## Main declarations

* `Papers.arxiv_2503_14276.halfScaleVec`, `Papers.arxiv_2503_14276.unitScaleVec`,
  `Papers.arxiv_2503_14276.IsAnisotropicLpDecoupling`,
  `Papers.arxiv_2503_14276.HpLpDecouplingFor`, `Papers.arxiv_2503_14276.HpLpDecouplingAt`:
  scale-exponent vectors and anisotropic/parabolic `ℓ^p(L^p)` decoupling predicates.
* `Papers.arxiv_2503_14276.leftBlockIdx`, `Papers.arxiv_2503_14276.rightBlockIdx`,
  `Papers.arxiv_2503_14276.leftSignBlock`, `Papers.arxiv_2503_14276.rightSignBlock`,
  `Papers.arxiv_2503_14276.blockScaleVec`, `Papers.arxiv_2503_14276.alphaIterVec`:
  two-block indices, sign restrictions, scale vectors, and iteration schedule.
* `Papers.arxiv_2503_14276.blockSwapEquiv`, `Papers.arxiv_2503_14276.swapSignVec`,
  `Papers.arxiv_2503_14276.blockSwapAmbientLIE`,
  `Papers.arxiv_2503_14276.blockSwapAmbientCLE`: coordinate-block swap, ambient linear isometry,
  and decoupling symmetry `isAnisotropicLpDecoupling_swapSignVec_iff`.
* `Papers.arxiv_2503_14276.hpSplitLeft`, `Papers.arxiv_2503_14276.hpSplitRight`,
  `Papers.arxiv_2503_14276.hpSplitJoin`, `Papers.arxiv_2503_14276.hpSplitMeasEquiv`,
  `Papers.arxiv_2503_14276.hpQuadForm_eq_left_add_right`: `ℝ^m × ℝ^{m+1}` splitting and
  quadratic-form additivity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14276v1`):
* Section 1:
  `halfScaleVec`, `IsAnisotropicLpDecoupling`, `HpLpDecouplingFor`, `HpLpDecouplingAt`,
  `criticalExp_eq_two_mul`.
* Section 2 (`\label{0224.prop21}`, equations `(2.2)` and `(2.5)`):
  `unitScaleVec`, `leftBlockIdx`, `rightBlockIdx`, `leftSignBlock`, `rightSignBlock`,
  `blockScaleVec`, `alphaIterVec`, `blockSwapEquiv`, `swapSignVec`, `blockSwapAmbientLIE`,
  `blockSwapAmbientCLE`, `hpSplitLeft`, `hpSplitRight`, `hpSplitJoin`,
  `hpQuadForm_eq_left_add_right`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2503_14276

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

/-! ### Exponent vectors and anisotropic decoupling predicates -/

/-- Constant scale-exponent vector `(1 / 2, ..., 1 / 2)` on `Fin m`. -/
def halfScaleVec (m : ℕ) : Fin m → ℝ := fun _ ↦ 1 / 2
theorem halfScaleVec_def (m : ℕ) : halfScaleVec m = fun _ ↦ (1 / 2 : ℝ) := by
  unfold halfScaleVec; rfl
@[simp, grind =] theorem halfScaleVec_apply {m : ℕ} (i : Fin m) : halfScaleVec m i = 1 / 2 := by
  rw [halfScaleVec_def]
/-- Every entry of `halfScaleVec m` lies in `[0, 1]`. -/
theorem halfScaleVec_mem_Icc {m : ℕ} (i : Fin m) : halfScaleVec m i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [halfScaleVec_apply]; exact ⟨by norm_num, by norm_num⟩

/-- Constant scale-exponent vector `(1, ..., 1)` on `Fin m`. -/
def unitScaleVec (m : ℕ) : Fin m → ℝ := fun _ ↦ 1
theorem unitScaleVec_def (m : ℕ) : unitScaleVec m = fun _ ↦ (1 : ℝ) := by
  unfold unitScaleVec; rfl
@[simp, grind =] theorem unitScaleVec_apply {m : ℕ} (i : Fin m) : unitScaleVec m i = 1 := by
  rw [unitScaleVec_def]
/-- Every entry of `unitScaleVec m` lies in `[0, 1]`. -/
theorem unitScaleVec_mem_Icc {m : ℕ} (i : Fin m) : unitScaleVec m i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitScaleVec_apply]; exact ⟨zero_le_one, le_rfl⟩

/-- Anisotropic `ℓ^p(L^p)` decoupling estimate on `EuclideanSpace ℝ (Fin (m + 1))` for
`hpNbhd v R⁻¹` over `hpGridCollection v α R`, with scale loss `R ^ expR`. -/
def IsAnisotropicLpDecoupling {m : ℕ} (v α : Fin m → ℝ) (p expR : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
    ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
      HasFourierSupport (hpNbhd v R⁻¹) F →
        eLpNorm F (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C * R ^ expR) *
          (∑ θ ∈ (hpGridCollection v α R).attach,
            eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
              (ENNReal.ofReal p) volume ^ p) ^ (1 / p)

theorem isAnisotropicLpDecoupling_def {m : ℕ} (v α : Fin m → ℝ) (p expR : ℝ) :
    IsAnisotropicLpDecoupling v α p expR = (∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
          eLpNorm F (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C * R ^ expR) *
            (∑ θ ∈ (hpGridCollection v α R).attach,
              eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
                (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) := by
  unfold IsAnisotropicLpDecoupling; rfl
@[simp, grind =] theorem isAnisotropicLpDecoupling_iff {m : ℕ} (v α : Fin m → ℝ) (p expR : ℝ) :
    IsAnisotropicLpDecoupling v α p expR ↔ ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        HasFourierSupport (hpNbhd v R⁻¹) F →
          eLpNorm F (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C * R ^ expR) *
            (∑ θ ∈ (hpGridCollection v α R).attach,
              eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
                (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by rw [isAnisotropicLpDecoupling_def]

/-- Monotonicity of `IsAnisotropicLpDecoupling` in `expR` (using `1 ≤ R`). -/
theorem IsAnisotropicLpDecoupling.mono_exp {m : ℕ} {v α : Fin m → ℝ} {p exp₁ exp₂ : ℝ}
    (h : IsAnisotropicLpDecoupling v α p exp₁) (hle : exp₁ ≤ exp₂) :
    IsAnisotropicLpDecoupling v α p exp₂ := by
  rw [isAnisotropicLpDecoupling_iff] at h ⊢; rcases h with ⟨C, hC, hest⟩
  exact ⟨C, hC, fun {R} hR F hF ↦ (hest hR F hF).trans (by gcongr)⟩

/-- Hyperbolic paraboloid `ℓ^p(L^p)` decoupling property for `(m, v)` in `ℝ^{m + 1}`. -/
def HpLpDecouplingFor (m : ℕ) (v : Fin m → ℝ) : Prop :=
  1 ≤ m → IsSignVec v → ∀ {p ε : ℝ}, 2 ≤ p → p ≤ 2 + 4 / (m : ℝ) → 0 < ε →
    IsAnisotropicLpDecoupling v (halfScaleVec m) p ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε)
theorem hpLpDecouplingFor_def (m : ℕ) (v : Fin m → ℝ) :
    HpLpDecouplingFor m v = (1 ≤ m → IsSignVec v → ∀ {p ε : ℝ}, 2 ≤ p →
      p ≤ 2 + 4 / (m : ℝ) → 0 < ε → IsAnisotropicLpDecoupling v (halfScaleVec m) p
        ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε)) := by unfold HpLpDecouplingFor; rfl
@[simp, grind =] theorem hpLpDecouplingFor_iff (m : ℕ) (v : Fin m → ℝ) :
    HpLpDecouplingFor m v ↔ (1 ≤ m → IsSignVec v → ∀ {p ε : ℝ}, 2 ≤ p →
      p ≤ 2 + 4 / (m : ℝ) → 0 < ε → IsAnisotropicLpDecoupling v (halfScaleVec m) p
        ((1 / 2 : ℝ) * (m : ℝ) * (1 / 2 - 1 / p) + ε)) := by rw [hpLpDecouplingFor_def]

/-- Hyperbolic paraboloid `ℓ^p(L^p)` decoupling in `ℝ^{m + 1}` for all sign vectors `v`. -/
def HpLpDecouplingAt (m : ℕ) : Prop := ∀ v : Fin m → ℝ, HpLpDecouplingFor m v
theorem hpLpDecouplingAt_def (m : ℕ) :
    HpLpDecouplingAt m = (∀ v : Fin m → ℝ, HpLpDecouplingFor m v) := by
  unfold HpLpDecouplingAt; rfl
@[simp, grind =] theorem hpLpDecouplingAt_iff (m : ℕ) :
    HpLpDecouplingAt m ↔ ∀ v : Fin m → ℝ, HpLpDecouplingFor m v := by rw [hpLpDecouplingAt_def]

/-- Equality of critical exponents between restriction in `ℝ^{m + 1}` and decoupling in
`ℝ^{2 * m + 1}` for `1 ≤ m`. -/
theorem criticalExp_eq_two_mul {m : ℕ} (hm : 1 ≤ m) :
    2 + 4 / ((2 * m : ℕ) : ℝ) = 2 + 2 / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hm0]; ring
/-- Scale-exponent simplification `(1 / 2) * (2 * m) * (1 / 2 - 1 / p) = m * (1 / 2 - 1 / p)`. -/
theorem decouplingExp_two_mul (m : ℕ) (p : ℝ) :
    (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) * (1 / 2 - 1 / p) = (m : ℝ) * (1 / 2 - 1 / p) := by
  push_cast; ring

/-! ### Two-block coordinate indices, scale vectors, and iteration schedule -/

/-- Embedding of the left block `Fin m` into the first `m` indices of `Fin (2 * m)`. -/
def leftBlockIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := Fin.cast (two_mul m).symm (Fin.castAdd m i)
theorem leftBlockIdx_def {m : ℕ} (i : Fin m) :
    leftBlockIdx i = Fin.cast (two_mul m).symm (Fin.castAdd m i) := by unfold leftBlockIdx; rfl
@[simp, grind =] theorem val_leftBlockIdx {m : ℕ} (i : Fin m) : (leftBlockIdx i : ℕ) = i := by
  simp [leftBlockIdx_def]

/-- Embedding of the right block `Fin m` into the last `m` indices of `Fin (2 * m)`. -/
def rightBlockIdx {m : ℕ} (i : Fin m) : Fin (2 * m) := Fin.cast (two_mul m).symm (Fin.natAdd m i)
theorem rightBlockIdx_def {m : ℕ} (i : Fin m) :
    rightBlockIdx i = Fin.cast (two_mul m).symm (Fin.natAdd m i) := by unfold rightBlockIdx; rfl
@[simp, grind =] theorem val_rightBlockIdx {m : ℕ} (i : Fin m) : (rightBlockIdx i : ℕ) = m + i := by
  simp [rightBlockIdx_def, Nat.add_comm]

/-- `leftBlockIdx` is injective. -/
theorem leftBlockIdx_injective (m : ℕ) : Function.Injective (leftBlockIdx (m := m)) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
/-- `rightBlockIdx` is injective. -/
theorem rightBlockIdx_injective (m : ℕ) : Function.Injective (rightBlockIdx (m := m)) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
@[simp, grind =] theorem leftBlockIdx_inj {m : ℕ} {i j : Fin m} :
    leftBlockIdx i = leftBlockIdx j ↔ i = j := (leftBlockIdx_injective m).eq_iff
@[simp, grind =] theorem rightBlockIdx_inj {m : ℕ} {i j : Fin m} :
    rightBlockIdx i = rightBlockIdx j ↔ i = j := (rightBlockIdx_injective m).eq_iff
@[simp] theorem leftBlockIdx_ne_rightBlockIdx {m : ℕ} (i j : Fin m) :
    leftBlockIdx i ≠ rightBlockIdx j := by
  intro h; have hval : (i : ℕ) = m + (j : ℕ) := by simpa using congrArg Fin.val h
  omega
@[simp] theorem rightBlockIdx_ne_leftBlockIdx {m : ℕ} (i j : Fin m) :
    rightBlockIdx i ≠ leftBlockIdx j := (leftBlockIdx_ne_rightBlockIdx j i).symm

/-- Canonical equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)` mapping `inl`/`inr` to
`leftBlockIdx`/`rightBlockIdx`. -/
def finTwoMulSumEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)
@[simp] theorem finTwoMulSumEquiv_inl {m : ℕ} (i : Fin m) :
    finTwoMulSumEquiv m (Sum.inl i) = leftBlockIdx i := by
  unfold finTwoMulSumEquiv leftBlockIdx; rfl
@[simp] theorem finTwoMulSumEquiv_inr {m : ℕ} (i : Fin m) :
    finTwoMulSumEquiv m (Sum.inr i) = rightBlockIdx i := by
  unfold finTwoMulSumEquiv rightBlockIdx; rfl
@[simp] theorem finTwoMulSumEquiv_symm_left {m : ℕ} (i : Fin m) :
    (finTwoMulSumEquiv m).symm (leftBlockIdx i) = Sum.inl i := by
  rw [← finTwoMulSumEquiv_inl]; exact (finTwoMulSumEquiv m).symm_apply_apply _
@[simp] theorem finTwoMulSumEquiv_symm_right {m : ℕ} (i : Fin m) :
    (finTwoMulSumEquiv m).symm (rightBlockIdx i) = Sum.inr i := by
  rw [← finTwoMulSumEquiv_inr]; exact (finTwoMulSumEquiv m).symm_apply_apply _

/-- Dependent case eliminator splitting `Fin (2 * m)` into `leftBlockIdx` and `rightBlockIdx`. -/
def finTwoMulCases {m : ℕ} {P : Fin (2 * m) → Sort*}
    (hL : ∀ i : Fin m, P (leftBlockIdx i)) (hR : ∀ i : Fin m, P (rightBlockIdx i))
    (k : Fin (2 * m)) : P k :=
  have hk : Fin.cast (two_mul m).symm (Fin.cast (two_mul m) k) = k := by ext; rfl
  hk ▸ Fin.addCases (motive := fun j : Fin (m + m) ↦ P (Fin.cast (two_mul m).symm j))
    hL hR (Fin.cast (two_mul m) k)
@[simp] theorem finTwoMulCases_left {m : ℕ} {P : Fin (2 * m) → Sort*}
    (hL : ∀ i : Fin m, P (leftBlockIdx i)) (hR : ∀ i : Fin m, P (rightBlockIdx i)) (i : Fin m) :
    finTwoMulCases hL hR (leftBlockIdx i) = hL i := by
  unfold finTwoMulCases leftBlockIdx; simp only [Fin.cast_cast, Fin.cast_eq_self]
  exact Fin.addCases_left i
@[simp] theorem finTwoMulCases_right {m : ℕ} {P : Fin (2 * m) → Sort*}
    (hL : ∀ i : Fin m, P (leftBlockIdx i)) (hR : ∀ i : Fin m, P (rightBlockIdx i)) (i : Fin m) :
    finTwoMulCases hL hR (rightBlockIdx i) = hR i := by
  unfold finTwoMulCases rightBlockIdx; simp only [Fin.cast_cast, Fin.cast_eq_self]
  exact Fin.addCases_right i

/-- Universal quantification on `Fin (2 * m)` splits across `leftBlockIdx` and `rightBlockIdx`. -/
theorem forall_fin_two_mul {m : ℕ} {P : Fin (2 * m) → Prop} :
    (∀ k : Fin (2 * m), P k) ↔
      (∀ i : Fin m, P (leftBlockIdx i)) ∧ (∀ i : Fin m, P (rightBlockIdx i)) :=
  ⟨fun h ↦ ⟨fun _ ↦ h _, fun _ ↦ h _⟩, fun ⟨hL, hR⟩ k ↦ finTwoMulCases hL hR k⟩
/-- Finite product splitting over `Fin (2 * m)` into left and right `Fin m` blocks. -/
theorem prod_fin_two_mul {α : Type*} [CommMonoid α] {m : ℕ} (f : Fin (2 * m) → α) :
    (∏ k : Fin (2 * m), f k) =
      (∏ i : Fin m, f (leftBlockIdx i)) * (∏ i : Fin m, f (rightBlockIdx i)) := by
  rw [← Equiv.prod_comp (finTwoMulSumEquiv m) f, Fintype.prod_sum_type]
  simp only [finTwoMulSumEquiv_inl, finTwoMulSumEquiv_inr]
/-- Finite sum splitting over `Fin (2 * m)` into left and right `Fin m` blocks. -/
theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin (2 * m) → α) :
    (∑ k : Fin (2 * m), f k) =
      (∑ i : Fin m, f (leftBlockIdx i)) + (∑ i : Fin m, f (rightBlockIdx i)) := by
  rw [← Equiv.sum_comp (finTwoMulSumEquiv m) f, Fintype.sum_sum_type]
  simp only [finTwoMulSumEquiv_inl, finTwoMulSumEquiv_inr]

/-- Left `Fin m` block of `v : Fin (2 * m) → ℝ`. -/
def leftSignBlock {m : ℕ} (v : Fin (2 * m) → ℝ) : Fin m → ℝ := fun i ↦ v (leftBlockIdx i)
theorem leftSignBlock_def {m : ℕ} (v : Fin (2 * m) → ℝ) :
    leftSignBlock v = fun i ↦ v (leftBlockIdx i) := by unfold leftSignBlock; rfl
@[simp, grind =] theorem leftSignBlock_apply {m : ℕ} (v : Fin (2 * m) → ℝ) (i : Fin m) :
    leftSignBlock v i = v (leftBlockIdx i) := by rw [leftSignBlock_def]

/-- Right `Fin m` block of `v : Fin (2 * m) → ℝ`. -/
def rightSignBlock {m : ℕ} (v : Fin (2 * m) → ℝ) : Fin m → ℝ := fun i ↦ v (rightBlockIdx i)
theorem rightSignBlock_def {m : ℕ} (v : Fin (2 * m) → ℝ) :
    rightSignBlock v = fun i ↦ v (rightBlockIdx i) := by unfold rightSignBlock; rfl
@[simp, grind =] theorem rightSignBlock_apply {m : ℕ} (v : Fin (2 * m) → ℝ) (i : Fin m) :
    rightSignBlock v i = v (rightBlockIdx i) := by rw [rightSignBlock_def]
/-- Restricting a sign vector `v : Fin (2 * m) → ℝ` to `leftSignBlock v` preserves `IsSignVec`. -/
theorem isSignVec_leftSignBlock {m : ℕ} {v : Fin (2 * m) → ℝ} (hv : IsSignVec v) :
    IsSignVec (leftSignBlock v) := fun i ↦ hv (leftBlockIdx i)
/-- Restricting a sign vector `v : Fin (2 * m) → ℝ` to `rightSignBlock v` preserves `IsSignVec`. -/
theorem isSignVec_rightSignBlock {m : ℕ} {v : Fin (2 * m) → ℝ} (hv : IsSignVec v) :
    IsSignVec (rightSignBlock v) := fun i ↦ hv (rightBlockIdx i)

/-- Two-block scale-exponent vector `(a₁, ..., a₁, a₂, ..., a₂)` on `Fin (2 * m)`. -/
def blockScaleVec {m : ℕ} (a₁ a₂ : ℝ) (k : Fin (2 * m)) : ℝ := if (k : ℕ) < m then a₁ else a₂
theorem blockScaleVec_def {m : ℕ} (a₁ a₂ : ℝ) (k : Fin (2 * m)) :
    blockScaleVec a₁ a₂ k = if (k : ℕ) < m then a₁ else a₂ := by unfold blockScaleVec; rfl
@[simp, grind =] theorem blockScaleVec_left {m : ℕ} (a₁ a₂ : ℝ) (i : Fin m) :
    blockScaleVec a₁ a₂ (leftBlockIdx i) = a₁ := by simp [blockScaleVec_def, i.isLt]
@[simp, grind =] theorem blockScaleVec_right {m : ℕ} (a₁ a₂ : ℝ) (i : Fin m) :
    blockScaleVec a₁ a₂ (rightBlockIdx i) = a₂ := by simp [blockScaleVec_def]
/-- When `a₁ = a₂ = 1 / 2`, `blockScaleVec` equals `halfScaleVec (2 * m)`. -/
theorem blockScaleVec_same_eq_half (m : ℕ) :
    blockScaleVec (m := m) (1 / 2) (1 / 2) = halfScaleVec (2 * m) := by
  ext k; rw [blockScaleVec_def, halfScaleVec_apply]; split_ifs <;> rfl
/-- If `a₁, a₂ ∈ [0, 1]`, then every entry of `blockScaleVec a₁ a₂` lies in `[0, 1]`. -/
theorem blockScaleVec_mem_Icc {m : ℕ} {a₁ a₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (k : Fin (2 * m)) :
    blockScaleVec a₁ a₂ k ∈ Set.Icc (0 : ℝ) 1 := by rw [blockScaleVec_def]; split_ifs <;> assumption

/-- Product of `R ^ blockScaleVec a₁ a₂ k` over `Fin (2 * m)` equals `R ^ (m * (a₁ + a₂))`. -/
theorem prod_rpow_blockScaleVec {m : ℕ} (a₁ a₂ : ℝ) {R : ℝ} (hR : 0 < R) :
    (∏ k : Fin (2 * m), R ^ blockScaleVec a₁ a₂ k) = R ^ ((m : ℝ) * (a₁ + a₂)) := by
  rw [prod_fin_two_mul]
  simp only [blockScaleVec_left, blockScaleVec_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.rpow_natCast]
  rw [← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]; congr 1; ring

/-- Alternating scale-exponent sequence `α_n : Fin (2 * m) → ℝ` (equation `(2.5)`). -/
def alphaIterVec (m : ℕ) (ε : ℝ) (n : ℕ) : Fin (2 * m) → ℝ :=
  if Even n then blockScaleVec (((n : ℝ) - 1) * ε) ((n : ℝ) * ε)
  else blockScaleVec ((n : ℝ) * ε) (((n : ℝ) - 1) * ε)
theorem alphaIterVec_def (m : ℕ) (ε : ℝ) (n : ℕ) :
    alphaIterVec m ε n = if Even n then blockScaleVec (((n : ℝ) - 1) * ε) ((n : ℝ) * ε)
      else blockScaleVec ((n : ℝ) * ε) (((n : ℝ) - 1) * ε) := by unfold alphaIterVec; rfl
@[simp] theorem alphaIterVec_one (m : ℕ) (ε : ℝ) : alphaIterVec m ε 1 = blockScaleVec ε 0 := by
  simp [alphaIterVec_def]
/-- Formula for `alphaIterVec m ε n` when `Even n`. -/
theorem alphaIterVec_even {m : ℕ} (ε : ℝ) {n : ℕ} (hn : Even n) :
    alphaIterVec m ε n = blockScaleVec (((n : ℝ) - 1) * ε) ((n : ℝ) * ε) := by
  simp [alphaIterVec_def, hn]
/-- Formula for `alphaIterVec m ε n` when `Odd n`. -/
theorem alphaIterVec_odd {m : ℕ} (ε : ℝ) {n : ℕ} (hn : Odd n) :
    alphaIterVec m ε n = blockScaleVec ((n : ℝ) * ε) (((n : ℝ) - 1) * ε) := by
  simp [alphaIterVec_def, Nat.not_even_iff_odd.mpr hn]
/-- For `0 ≤ ε`, `1 ≤ n`, and `n * ε ≤ 1`, every entry of `alphaIterVec m ε n` lies in `[0, 1]`. -/
theorem alphaIterVec_mem_Icc {m : ℕ} {ε : ℝ} {n : ℕ} (hε : 0 ≤ ε) (hn1 : 1 ≤ n)
    (hn_ub : (n : ℝ) * ε ≤ 1) (k : Fin (2 * m)) :
    alphaIterVec m ε n k ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have ha : ((n : ℝ) - 1) * ε ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by linarith) hε, (mul_le_mul_of_nonneg_right (by linarith) hε).trans hn_ub⟩
  have hb : (n : ℝ) * ε ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg (by linarith) hε, hn_ub⟩
  rw [alphaIterVec_def]; split_ifs
  · exact blockScaleVec_mem_Icc ha hb k
  · exact blockScaleVec_mem_Icc hb ha k

/-! ### Coordinate-block swap equivalence and ambient linear isometry -/

/-- Involutive permutation of `Fin (2 * m)` swapping `leftBlockIdx i` and `rightBlockIdx i`. -/
def blockSwapEquiv (m : ℕ) : Fin (2 * m) ≃ Fin (2 * m) :=
  (finTwoMulSumEquiv m).symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans (finTwoMulSumEquiv m))
@[simp, grind =] theorem blockSwapEquiv_left {m : ℕ} (i : Fin m) :
    blockSwapEquiv m (leftBlockIdx i) = rightBlockIdx i := by simp [blockSwapEquiv]
@[simp, grind =] theorem blockSwapEquiv_right {m : ℕ} (i : Fin m) :
    blockSwapEquiv m (rightBlockIdx i) = leftBlockIdx i := by simp [blockSwapEquiv]
/-- `blockSwapEquiv m` is an involution. -/
theorem blockSwapEquiv_involutive (m : ℕ) : Function.Involutive (blockSwapEquiv m) :=
  forall_fin_two_mul.mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
@[simp, grind =] theorem blockSwapEquiv_apply_apply {m : ℕ} (k : Fin (2 * m)) :
    blockSwapEquiv m (blockSwapEquiv m k) = k := blockSwapEquiv_involutive m k
@[simp] theorem blockSwapEquiv_symm (m : ℕ) : (blockSwapEquiv m).symm = blockSwapEquiv m :=
  Equiv.ext fun k ↦ (blockSwapEquiv m).injective (by simp)
@[simp, grind =] theorem blockScaleVec_blockSwapEquiv_apply {m : ℕ} (a₁ a₂ : ℝ) (k : Fin (2 * m)) :
    blockScaleVec a₁ a₂ (blockSwapEquiv m k) = blockScaleVec a₂ a₁ k := by
  revert k; rw [forall_fin_two_mul]; exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
@[simp] theorem blockScaleVec_comp_blockSwapEquiv {m : ℕ} (a₁ a₂ : ℝ) :
    blockScaleVec a₁ a₂ ∘ blockSwapEquiv m = blockScaleVec a₂ a₁ :=
  funext (blockScaleVec_blockSwapEquiv_apply a₁ a₂)

/-- Swaps the left and right `Fin m` blocks of `v : Fin (2 * m) → ℝ`. -/
def swapSignVec {m : ℕ} (v : Fin (2 * m) → ℝ) : Fin (2 * m) → ℝ := v ∘ blockSwapEquiv m
theorem swapSignVec_def {m : ℕ} (v : Fin (2 * m) → ℝ) :
    swapSignVec v = v ∘ blockSwapEquiv m := by unfold swapSignVec; rfl
@[simp, grind =] theorem swapSignVec_apply {m : ℕ} (v : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    swapSignVec v k = v (blockSwapEquiv m k) := by rw [swapSignVec_def]; rfl
/-- `swapSignVec` preserves `IsSignVec`. -/
theorem isSignVec_swapSignVec {m : ℕ} {v : Fin (2 * m) → ℝ} (hv : IsSignVec v) :
    IsSignVec (swapSignVec v) := fun k ↦ by rw [swapSignVec_apply]; exact hv _
@[simp, grind =] theorem leftSignBlock_swapSignVec {m : ℕ} (v : Fin (2 * m) → ℝ) :
    leftSignBlock (swapSignVec v) = rightSignBlock v := by ext i; simp
@[simp, grind =] theorem rightSignBlock_swapSignVec {m : ℕ} (v : Fin (2 * m) → ℝ) :
    rightSignBlock (swapSignVec v) = leftSignBlock v := by ext i; simp
/-- `swapSignVec` is an involution. -/
theorem swapSignVec_involutive (m : ℕ) : Function.Involutive (swapSignVec (m := m)) :=
  fun _ ↦ funext fun _ ↦ by simp
@[simp, grind =] theorem swapSignVec_swapSignVec {m : ℕ} (v : Fin (2 * m) → ℝ) :
    swapSignVec (swapSignVec v) = v := swapSignVec_involutive m v

private def blockSwapAmbientIdx (m : ℕ) : Fin (2 * m + 1) ≃ Fin (2 * m + 1) where
  toFun := Fin.lastCases (Fin.last (2 * m)) (fun k ↦ (blockSwapEquiv m k).castSucc)
  invFun := Fin.lastCases (Fin.last (2 * m)) (fun k ↦ (blockSwapEquiv m k).castSucc)
  left_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)
private def blockSwapHorizLIE (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (blockSwapEquiv m)
private theorem blockSwapHorizLIE_apply {m : ℕ} (ξ' : EuclideanSpace ℝ (Fin (2 * m)))
    (k : Fin (2 * m)) : blockSwapHorizLIE m ξ' k = ξ' (blockSwapEquiv m k) := by
  simp [blockSwapHorizLIE, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Ambient linear isometry on `EuclideanSpace ℝ (Fin (2 * m + 1))` swapping the two horizontal
`Fin m` blocks and fixing `Fin.last (2 * m)`. -/
def blockSwapAmbientLIE (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (blockSwapAmbientIdx m)
/-- Continuous linear equivalence underlying `blockSwapAmbientLIE m`. -/
def blockSwapAmbientCLE (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
  (blockSwapAmbientLIE m).toContinuousLinearEquiv
theorem blockSwapAmbientCLE_def (m : ℕ) :
    blockSwapAmbientCLE m = (blockSwapAmbientLIE m).toContinuousLinearEquiv := by
  unfold blockSwapAmbientCLE; rfl
/-- Coercion of `blockSwapAmbientCLE m` agrees with `blockSwapAmbientLIE m`. -/
theorem coe_blockSwapAmbientCLE (m : ℕ) :
    (blockSwapAmbientCLE m :
      EuclideanSpace ℝ (Fin (2 * m + 1)) → EuclideanSpace ℝ (Fin (2 * m + 1))) =
      blockSwapAmbientLIE m := by rw [blockSwapAmbientCLE_def]; rfl

@[simp, grind =] theorem blockSwapAmbientLIE_castSucc {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) (k : Fin (2 * m)) :
    blockSwapAmbientLIE m ξ k.castSucc = ξ (blockSwapEquiv m k).castSucc := by
  unfold blockSwapAmbientLIE; rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  change ξ (blockSwapAmbientIdx m k.castSucc) = _; simp [blockSwapAmbientIdx]
@[simp, grind =] theorem blockSwapAmbientLIE_last {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    blockSwapAmbientLIE m ξ (Fin.last (2 * m)) = ξ (Fin.last (2 * m)) := by
  unfold blockSwapAmbientLIE; rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  change ξ (blockSwapAmbientIdx m (Fin.last (2 * m))) = _; simp [blockSwapAmbientIdx]
@[simp, grind =] theorem blockSwapAmbientCLE_castSucc {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) (k : Fin (2 * m)) :
    blockSwapAmbientCLE m ξ k.castSucc = ξ (blockSwapEquiv m k).castSucc :=
  blockSwapAmbientLIE_castSucc ξ k
@[simp, grind =] theorem blockSwapAmbientCLE_last {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    blockSwapAmbientCLE m ξ (Fin.last (2 * m)) = ξ (Fin.last (2 * m)) :=
  blockSwapAmbientLIE_last ξ

/-- `blockSwapAmbientLIE m` is an involution. -/
theorem blockSwapAmbientLIE_involutive (m : ℕ) : Function.Involutive (blockSwapAmbientLIE m) :=
  fun _ ↦ by ext j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
@[simp] theorem blockSwapAmbientLIE_symm (m : ℕ) :
    (blockSwapAmbientLIE m).symm = blockSwapAmbientLIE m :=
  LinearIsometryEquiv.ext fun ξ ↦ (blockSwapAmbientLIE m).injective (by
    rw [(blockSwapAmbientLIE m).apply_symm_apply, blockSwapAmbientLIE_involutive m ξ])
@[simp, grind =] theorem blockSwapAmbientLIE_apply_apply {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    blockSwapAmbientLIE m (blockSwapAmbientLIE m ξ) = ξ := blockSwapAmbientLIE_involutive m ξ

/-- `blockSwapAmbientCLE m` is an involution. -/
theorem blockSwapAmbientCLE_involutive (m : ℕ) : Function.Involutive (blockSwapAmbientCLE m) :=
  fun ξ ↦ blockSwapAmbientLIE_involutive m ξ
@[simp] theorem blockSwapAmbientCLE_symm (m : ℕ) :
    (blockSwapAmbientCLE m).symm = blockSwapAmbientCLE m :=
  ContinuousLinearEquiv.ext <| funext fun ξ ↦ (blockSwapAmbientCLE m).injective (by
    rw [(blockSwapAmbientCLE m).apply_symm_apply, blockSwapAmbientCLE_involutive m ξ])
@[simp, grind =] theorem blockSwapAmbientCLE_apply_apply {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    blockSwapAmbientCLE m (blockSwapAmbientCLE m ξ) = ξ := blockSwapAmbientCLE_involutive m ξ

/-- `blockSwapAmbientCLE m` is unimodular: `|det (blockSwapAmbientCLE m)| = 1`. -/
theorem abs_det_blockSwapAmbientCLE (m : ℕ) :
    |LinearMap.det (blockSwapAmbientCLE m).toLinearEquiv.toLinearMap| = 1 := by
  let L := (blockSwapAmbientCLE m).toLinearEquiv.toLinearMap
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    simpa only [LinearMap.det_comp, LinearMap.det_id] using congrArg LinearMap.det
      (LinearMap.ext (blockSwapAmbientCLE_involutive m) : L ∘ₗ L = LinearMap.id)
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, sq, hdet, one_pow])

@[simp, grind =] theorem hpLastCoord_blockSwapAmbientLIE {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpLastCoord (blockSwapAmbientLIE m ξ) = hpLastCoord ξ := by simp [hpLastCoord_apply]
private theorem hpHorizProj_blockSwapAmbientLIE {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpHorizProj (blockSwapAmbientLIE m ξ) = blockSwapHorizLIE m (hpHorizProj ξ) := by
  ext k; simp [blockSwapHorizLIE_apply]

/-- `blockSwapAmbientCLE m` maps `hpParaboloid (swapSignVec v)` onto `hpParaboloid v`. -/
@[simp] theorem blockSwapAmbientCLE_image_hpParaboloid {m : ℕ} (v : Fin (2 * m) → ℝ) :
    blockSwapAmbientCLE m '' hpParaboloid (swapSignVec v) = hpParaboloid v := by
  have hquad : ∀ ξ', hpQuadForm v (blockSwapHorizLIE m ξ') = hpQuadForm (swapSignVec v) ξ' := by
    intro ξ'; simp only [hpQuadForm_def, blockSwapHorizLIE_apply, swapSignVec_apply]
    rw [← Equiv.sum_comp (blockSwapEquiv m) fun k ↦ v k * ξ' (blockSwapEquiv m k) ^ 2]
    simp only [blockSwapEquiv_apply_apply]
  have hlift : ∀ ξ',
      blockSwapAmbientLIE m (hpLift (swapSignVec v) ξ') = hpLift v (blockSwapHorizLIE m ξ') := by
    intro ξ'
    rw [← hpSnoc_hpHorizProj_hpLastCoord (blockSwapAmbientLIE m (hpLift (swapSignVec v) ξ')),
      hpHorizProj_blockSwapAmbientLIE, hpLastCoord_blockSwapAmbientLIE, hpHorizProj_hpLift,
      hpLastCoord_hpLift, hpLift_def, hquad]
  have hcube : ∀ ξ', blockSwapHorizLIE m ξ' ∈ hpUnitCube (2 * m) ↔ ξ' ∈ hpUnitCube (2 * m) := by
    intro ξ'; simp only [mem_hpUnitCube_iff, blockSwapHorizLIE_apply]
    exact ⟨fun h i ↦ by simpa using h (blockSwapEquiv m i), fun h _ ↦ h _⟩
  ext ξ; simp only [coe_blockSwapAmbientCLE, hpParaboloid_def, Set.mem_image]
  refine ⟨by rintro ⟨_, ⟨η', hη', rfl⟩, rfl⟩; exact ⟨_, (hcube η').mpr hη', (hlift η').symm⟩, ?_⟩
  rintro ⟨η', hη', rfl⟩
  refine ⟨hpLift (swapSignVec v) (blockSwapHorizLIE m η'), ⟨_, (hcube η').mpr hη', rfl⟩, ?_⟩
  rw [hlift]; congr 1; ext k; simp [blockSwapHorizLIE_apply]

/-- `blockSwapAmbientCLE m` maps `hpNbhd (swapSignVec v) δ` onto `hpNbhd v δ`. -/
@[simp] theorem blockSwapAmbientCLE_image_hpNbhd {m : ℕ} (v : Fin (2 * m) → ℝ) (δ : ℝ) :
    blockSwapAmbientCLE m '' hpNbhd (swapSignVec v) δ = hpNbhd v δ := by
  have hpar : blockSwapAmbientLIE m '' hpParaboloid (swapSignVec v) = hpParaboloid v := by
    simpa only [coe_blockSwapAmbientCLE] using blockSwapAmbientCLE_image_hpParaboloid v
  ext ξ; simp only [coe_blockSwapAmbientCLE, Set.mem_image, mem_hpNbhd_iff]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have hd := Metric.infDist_image (blockSwapAmbientLIE m).isometry
      (x := ζ) (t := hpParaboloid (swapSignVec v))
    rw [hpar] at hd; rwa [hd]
  · intro hξ; refine ⟨blockSwapAmbientLIE m ξ, ?_, blockSwapAmbientLIE_involutive m ξ⟩
    have hd := Metric.infDist_image (blockSwapAmbientLIE m).isometry
      (x := blockSwapAmbientLIE m ξ) (t := hpParaboloid (swapSignVec v))
    rw [blockSwapAmbientLIE_apply_apply, hpar] at hd; rwa [← hd]

/-- General equivariance of `hpGridPiece` under `blockSwapAmbientCLE m`. -/
theorem blockSwapAmbientCLE_image_hpGridPiece_comp {m : ℕ} (v α : Fin (2 * m) → ℝ) (R : ℝ)
    (c : Fin (2 * m) → ℤ) :
    blockSwapAmbientCLE m '' hpGridPiece (swapSignVec v) α R c =
      hpGridPiece v (α ∘ blockSwapEquiv m) R (c ∘ blockSwapEquiv m) := by
  have hbox : ∀ α' c' ξ', blockSwapHorizLIE m ξ' ∈ hpGridBox α' R c' ↔
      ξ' ∈ hpGridBox (α' ∘ blockSwapEquiv m) R (c' ∘ blockSwapEquiv m) := by
    intro α' c' ξ'; simp only [mem_hpGridBox_iff, blockSwapHorizLIE_apply, Function.comp_apply]
    exact ⟨fun h j ↦ by simpa using h (blockSwapEquiv m j),
      fun h k ↦ by simpa using h (blockSwapEquiv m k)⟩
  have hnbhd : ∀ ξ, blockSwapAmbientLIE m ξ ∈ hpNbhd (swapSignVec v) R⁻¹ ↔ ξ ∈ hpNbhd v R⁻¹ := by
    intro ξ; rw [← blockSwapAmbientCLE_image_hpNbhd v R⁻¹]; simp only [coe_blockSwapAmbientCLE,
      Set.mem_image]
    exact ⟨fun h ↦ ⟨_, h, blockSwapAmbientLIE_involutive m ξ⟩,
      by rintro ⟨ζ, hζ, rfl⟩; simpa using hζ⟩
  ext ξ; simp only [coe_blockSwapAmbientCLE, Set.mem_image, mem_hpGridPiece_iff]
  constructor
  · rintro ⟨ζ, ⟨hb, hnb⟩, rfl⟩; refine ⟨?_, (hnbhd _).mp (by simpa using hnb)⟩
    rw [hpHorizProj_blockSwapAmbientLIE, hbox]; simpa [Function.comp_def] using hb
  · rintro ⟨hb, hnb⟩
    refine ⟨blockSwapAmbientLIE m ξ, ⟨?_, (hnbhd ξ).mpr hnb⟩, blockSwapAmbientLIE_involutive m ξ⟩
    rwa [hpHorizProj_blockSwapAmbientLIE, hbox]

@[simp] theorem blockSwapAmbientCLE_image_hpGridPiece {m : ℕ} (v : Fin (2 * m) → ℝ) (a₁ a₂ R : ℝ)
    (c : Fin (2 * m) → ℤ) :
    blockSwapAmbientCLE m '' hpGridPiece (swapSignVec v) (blockScaleVec a₁ a₂) R c =
      hpGridPiece v (blockScaleVec a₂ a₁) R (c ∘ blockSwapEquiv m) := by
  rw [blockSwapAmbientCLE_image_hpGridPiece_comp, blockScaleVec_comp_blockSwapEquiv]

private theorem image_blockSwapAmbientCLE_involutive {m : ℕ}
    (θ : Set (EuclideanSpace ℝ (Fin (2 * m + 1)))) :
    blockSwapAmbientCLE m '' (blockSwapAmbientCLE m '' θ) = θ := by
  simp only [← Set.image_comp, Function.comp_def, blockSwapAmbientCLE_apply_apply, Set.image_id']
private def blockSwapSetEmb (m : ℕ) :
    Set (EuclideanSpace ℝ (Fin (2 * m + 1))) ↪ Set (EuclideanSpace ℝ (Fin (2 * m + 1))) :=
  ⟨fun θ ↦ blockSwapAmbientCLE m '' θ, fun _ _ h ↦ by
    simpa only [image_blockSwapAmbientCLE_involutive] using
      congrArg (Set.image (blockSwapAmbientCLE m)) h⟩

/-- Membership equivariance of `hpGridCollection` under `blockSwapAmbientCLE m` (`0 < R`). -/
theorem mem_hpGridCollection_swapSignVec_iff {m : ℕ} (v α : Fin (2 * m) → ℝ) {R : ℝ} (hR : 0 < R)
    {θ : Set (EuclideanSpace ℝ (Fin (2 * m + 1)))} :
    θ ∈ hpGridCollection v (α ∘ blockSwapEquiv m) R ↔
      blockSwapAmbientCLE m '' θ ∈ hpGridCollection (swapSignVec v) α R := by
  rw [mem_hpGridCollection_iff hR, mem_hpGridCollection_iff hR]
  refine ⟨fun ⟨c, hc, hθ⟩ ↦ ?_, fun ⟨c, hc, hθ⟩ ↦ ?_⟩
  · have himg : blockSwapAmbientCLE m '' hpGridPiece v (α ∘ blockSwapEquiv m) R c =
        hpGridPiece (swapSignVec v) α R (c ∘ blockSwapEquiv m) := by
      simpa [Function.comp_def] using
        blockSwapAmbientCLE_image_hpGridPiece_comp (swapSignVec v) (α ∘ blockSwapEquiv m) R c
    exact ⟨c ∘ blockSwapEquiv m, himg ▸ hc.image _, hθ.symm ▸ himg.symm ▸ rfl⟩
  · have hθ_eq : θ = blockSwapAmbientCLE m '' hpGridPiece (swapSignVec v) α R c := by
      simpa only [image_blockSwapAmbientCLE_involutive] using
        congrArg (Set.image (blockSwapAmbientCLE m)) hθ
    exact ⟨c ∘ blockSwapEquiv m,
      (blockSwapAmbientCLE_image_hpGridPiece_comp v α R c) ▸ hc.image _,
      hθ_eq.trans (blockSwapAmbientCLE_image_hpGridPiece_comp v α R c)⟩

private theorem hpGridCollection_swapSignVec_map {m : ℕ} (v : Fin (2 * m) → ℝ) (a₁ a₂ : ℝ)
    {R : ℝ} (hR : 0 < R) :
    hpGridCollection v (blockScaleVec a₂ a₁) R =
      (hpGridCollection (swapSignVec v) (blockScaleVec a₁ a₂) R).map (blockSwapSetEmb m) := by
  ext θ; rw [← blockScaleVec_comp_blockSwapEquiv a₁ a₂, mem_hpGridCollection_swapSignVec_iff v _ hR,
    Finset.mem_map]
  refine ⟨fun h ↦ ⟨blockSwapAmbientCLE m '' θ, h, image_blockSwapAmbientCLE_involutive θ⟩, ?_⟩
  rintro ⟨τ, hτ, rfl⟩; change blockSwapAmbientCLE m '' (blockSwapAmbientCLE m '' τ) ∈ _
  rwa [image_blockSwapAmbientCLE_involutive]

/-- Set-level equivariance of `hpGridCollection` under `blockSwapAmbientCLE m` (`0 < R`). -/
theorem hpGridCollection_swapSignVec {m : ℕ} (v : Fin (2 * m) → ℝ) (a₁ a₂ : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (hpGridCollection v (blockScaleVec a₂ a₁) R : Set (Set (EuclideanSpace ℝ (Fin (2 * m + 1))))) =
      (fun θ ↦ blockSwapAmbientCLE m '' θ) ''
        (hpGridCollection (swapSignVec v) (blockScaleVec a₁ a₂) R :
          Set (Set (EuclideanSpace ℝ (Fin (2 * m + 1))))) := by
  rw [hpGridCollection_swapSignVec_map v a₁ a₂ hR, Finset.coe_map]; rfl

@[simp] theorem eLpNorm_freqAffinePullback_blockSwapAmbientCLE {m : ℕ} {q : ℝ≥0∞}
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1))))) :
    eLpNorm (freqAffinePullback (blockSwapAmbientCLE m) 0 F) q volume = eLpNorm F q volume := by
  rw [eLpNorm_freqAffinePullback, abs_det_blockSwapAmbientCLE, Real.one_rpow, ENNReal.ofReal_one,
    one_mul]

/-- `freqAffinePullback (blockSwapAmbientCLE m) 0` maps `HasFourierSupport (hpNbhd v δ)` to
`HasFourierSupport (hpNbhd (swapSignVec v) δ)`. -/
theorem hasFourierSupport_freqAffinePullback_blockSwapAmbientCLE {m : ℕ} {v : Fin (2 * m) → ℝ}
    {δ : ℝ} {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1))))}
    (hF : HasFourierSupport (hpNbhd v δ) F) :
    HasFourierSupport (hpNbhd (swapSignVec v) δ)
      (freqAffinePullback (blockSwapAmbientCLE m) 0 F) := by
  refine (hasFourierSupport_freqAffinePullback (blockSwapAmbientCLE m) 0 hF).mono fun ξ hξ ↦ ?_
  have hnb : blockSwapAmbientCLE m '' hpNbhd v δ = hpNbhd (swapSignVec v) δ := by
    simpa only [swapSignVec_swapSignVec] using blockSwapAmbientCLE_image_hpNbhd (swapSignVec v) δ
  rw [← hnb, ← blockSwapAmbientCLE_apply_apply ξ]
  exact ⟨blockSwapAmbientCLE m ξ, by simpa only [Set.mem_preimage, add_zero] using hξ, rfl⟩

/-- Coordinate-block symmetry of `IsAnisotropicLpDecoupling`. -/
theorem isAnisotropicLpDecoupling_swapSignVec_iff {m : ℕ} (v : Fin (2 * m) → ℝ)
    (a₁ a₂ p expR : ℝ) :
    IsAnisotropicLpDecoupling (swapSignVec v) (blockScaleVec a₁ a₂) p expR ↔
      IsAnisotropicLpDecoupling v (blockScaleVec a₂ a₁) p expR := by
  have hdir : ∀ w : Fin (2 * m) → ℝ, ∀ b₁ b₂ : ℝ,
      IsAnisotropicLpDecoupling (swapSignVec w) (blockScaleVec b₁ b₂) p expR →
        IsAnisotropicLpDecoupling w (blockScaleVec b₂ b₁) p expR := by
    rintro w b₁ b₂ ⟨C, hC, hdec⟩; refine ⟨C, hC, fun {R} hR F hF ↦ ?_⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hmap : ∀ {τ}, τ ∈ hpGridCollection (swapSignVec w) (blockScaleVec b₁ b₂) R →
        blockSwapAmbientCLE m '' τ ∈ hpGridCollection w (blockScaleVec b₂ b₁) R := fun hτ ↦ by
      rw [hpGridCollection_swapSignVec_map w b₁ b₂ hR0]; exact Finset.mem_map.mpr ⟨_, hτ, rfl⟩
    have hbound := hdec hR (freqAffinePullback (blockSwapAmbientCLE m) 0 F)
      (hasFourierSupport_freqAffinePullback_blockSwapAmbientCLE hF)
    rw [eLpNorm_freqAffinePullback_blockSwapAmbientCLE] at hbound
    have hsum : (∑ τ ∈ (hpGridCollection (swapSignVec w) (blockScaleVec b₁ b₂) R).attach,
          eLpNorm (freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2)
            (freqAffinePullback (blockSwapAmbientCLE m) 0 F)) (ENNReal.ofReal p) volume ^ p) =
        ∑ θ ∈ (hpGridCollection w (blockScaleVec b₂ b₁) R).attach,
          eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
            (ENNReal.ofReal p) volume ^ p := by
      refine Finset.sum_bij (fun τ _ ↦ ⟨blockSwapAmbientCLE m '' τ.1, hmap τ.2⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext ((blockSwapSetEmb m).injective (congrArg Subtype.val h)))
        (fun θ _ ↦ ?_) (fun τ _ ↦ ?_)
      · have hθ : θ.1 ∈ hpGridCollection w (blockScaleVec b₁ b₂ ∘ blockSwapEquiv m) R := by
          simpa only [blockScaleVec_comp_blockSwapEquiv] using θ.2
        exact ⟨⟨_, (mem_hpGridCollection_swapSignVec_iff w _ hR0).mp hθ⟩, Finset.mem_attach _ _,
          Subtype.ext (image_blockSwapAmbientCLE_involutive θ.1)⟩
      · dsimp only; congr 1
        have hmeasE := measurableSet_of_mem_hpGridCollection (hmap τ.2)
        have hpre :
            (fun ξ ↦ blockSwapAmbientCLE m ξ + 0) ⁻¹' (blockSwapAmbientCLE m '' τ.1) = τ.1 := by
          ext ξ; simp only [Set.mem_preimage, add_zero, Set.mem_image]
          exact ⟨by rintro ⟨ζ, hζ, h⟩; rwa [(blockSwapAmbientCLE m).injective h] at hζ,
            fun hξ ↦ ⟨ξ, hξ, rfl⟩⟩
        have hproj : freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2)
            (freqAffinePullback (blockSwapAmbientCLE m) 0 F) =
            freqAffinePullback (blockSwapAmbientCLE m) 0
              (freqProj (blockSwapAmbientCLE m '' τ.1) hmeasE F) := by
          rw [← freqProj_freqAffinePullback (blockSwapAmbientCLE m) 0 hmeasE F]; congr 1
          exact freqProj_congr_ae (measurableSet_of_mem_hpGridCollection τ.2) _ (by rw [hpre]; simp)
        rw [hproj, eLpNorm_freqAffinePullback_blockSwapAmbientCLE]
    rwa [hsum] at hbound
  exact ⟨hdir v a₁ a₂, fun h ↦ hdir (swapSignVec v) a₂ a₁ (by simpa using h)⟩

/-! ### Ambient coordinate splitting `ℝ^{2m + 1} ≃ ℝ^m × ℝ^{m + 1}` -/

/-- Projection onto the left horizontal block `(ξ₁, ..., ξₘ)` of `ξ ∈ ℝ^{2m + 1}`. -/
def hpSplitLeft {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ ξ (leftBlockIdx i).castSucc
theorem hpSplitLeft_def {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpSplitLeft ξ = WithLp.toLp 2 fun i : Fin m ↦ ξ (leftBlockIdx i).castSucc := by
  unfold hpSplitLeft; rfl
@[simp, grind =] theorem hpSplitLeft_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (i : Fin m) : hpSplitLeft ξ i = ξ (leftBlockIdx i).castSucc := by rw [hpSplitLeft_def]
/-- `hpSplitLeft` is continuous. -/
theorem continuous_hpSplitLeft {m : ℕ} : Continuous (hpSplitLeft (m := m)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp <| continuous_pi fun i ↦
    PiLp.continuous_apply 2 (fun _ : Fin (2 * m + 1) ↦ ℝ) (leftBlockIdx i).castSucc

/-- Projection onto the right `(m + 1)`-dimensional block `(ξ_{m+1}, ..., ξ_{2m}, ξ_{2m+1})`. -/
def hpSplitRight {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  hpSnoc (WithLp.toLp 2 fun i : Fin m ↦ ξ (rightBlockIdx i).castSucc) (hpLastCoord ξ)
theorem hpSplitRight_def {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpSplitRight ξ =
      hpSnoc (WithLp.toLp 2 fun i : Fin m ↦ ξ (rightBlockIdx i).castSucc) (hpLastCoord ξ) := by
  unfold hpSplitRight; rfl
@[simp, grind =] theorem hpSplitRight_castSucc {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (i : Fin m) : hpSplitRight ξ i.castSucc = ξ (rightBlockIdx i).castSucc := by
  simp [hpSplitRight_def]
@[simp, grind =] theorem hpSplitRight_last {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpSplitRight ξ (Fin.last m) = ξ (Fin.last (2 * m)) := by
  simp [hpSplitRight_def, hpLastCoord_apply]
@[simp, grind =] theorem hpLastCoord_hpSplitRight {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpLastCoord (hpSplitRight ξ) = hpLastCoord ξ := by simp [hpSplitRight_def]
/-- `hpSplitRight` is continuous. -/
theorem continuous_hpSplitRight {m : ℕ} : Continuous (hpSplitRight (m := m)) :=
  continuous_hpSnoc.comp <| Continuous.prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp <| continuous_pi fun i ↦
      PiLp.continuous_apply 2 (fun _ : Fin (2 * m + 1) ↦ ℝ) (rightBlockIdx i).castSucc)
    hpLastCoord.continuous

/-- Joins `ξL ∈ EuclideanSpace ℝ (Fin m)` and `ξR ∈ EuclideanSpace ℝ (Fin (m + 1))`. -/
def hpSplitJoin {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (2 * m + 1)) :=
  hpSnoc (WithLp.toLp 2 fun k : Fin (2 * m) ↦
    Sum.elim (fun i ↦ ξL i) (fun i ↦ ξR i.castSucc) ((finTwoMulSumEquiv m).symm k))
    (hpLastCoord ξR)
theorem hpSplitJoin_def {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) :
    hpSplitJoin ξL ξR = hpSnoc (WithLp.toLp 2 fun k : Fin (2 * m) ↦
      Sum.elim (fun i ↦ ξL i) (fun i ↦ ξR i.castSucc) ((finTwoMulSumEquiv m).symm k))
      (hpLastCoord ξR) := by unfold hpSplitJoin; rfl
@[simp, grind =] theorem hpSplitJoin_left_castSucc {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    hpSplitJoin ξL ξR (leftBlockIdx i).castSucc = ξL i := by simp [hpSplitJoin_def]
@[simp, grind =] theorem hpSplitJoin_right_castSucc {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    hpSplitJoin ξL ξR (rightBlockIdx i).castSucc = ξR i.castSucc := by simp [hpSplitJoin_def]
@[simp, grind =] theorem hpSplitJoin_last {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) :
    hpSplitJoin ξL ξR (Fin.last (2 * m)) = ξR (Fin.last m) := by
  simp [hpSplitJoin_def, hpLastCoord_apply]
@[simp, grind =] theorem hpLastCoord_hpSplitJoin {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) :
    hpLastCoord (hpSplitJoin ξL ξR) = hpLastCoord ξR := by simp [hpSplitJoin_def]
@[simp, grind =] theorem hpSplitLeft_hpSplitJoin {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) :
    hpSplitLeft (hpSplitJoin ξL ξR) = ξL := by ext i; simp
@[simp, grind =] theorem hpSplitRight_hpSplitJoin {m : ℕ} (ξL : EuclideanSpace ℝ (Fin m))
    (ξR : EuclideanSpace ℝ (Fin (m + 1))) :
    hpSplitRight (hpSplitJoin ξL ξR) = ξR := by
  ext j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp
@[simp, grind =] theorem hpSplitJoin_hpSplitLeft_hpSplitRight {m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpSplitJoin (hpSplitLeft ξ) (hpSplitRight ξ) = ξ := by
  ext j; refine Fin.lastCases (by simp) (fun k ↦ ?_) j
  revert k; rw [forall_fin_two_mul]; exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- `hpSplitJoin` is continuous on the product space. -/
theorem continuous_hpSplitJoin {m : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hpSplitJoin p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦ hpSplitJoin p.1 p.2)
      = fun p ↦ hpSnoc (WithLp.toLp 2 fun k : Fin (2 * m) ↦
        Sum.elim (fun i ↦ p.1 i) (fun i ↦ p.2 i.castSucc) ((finTwoMulSumEquiv m).symm k))
        (hpLastCoord p.2) from funext fun p ↦ hpSplitJoin_def p.1 p.2]
  refine continuous_hpSnoc.comp (Continuous.prodMk ?_ (hpLastCoord.continuous.comp continuous_snd))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * m) ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  rcases hs : (finTwoMulSumEquiv m).symm k with i | i
  · have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        p.1 i) := (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_fst
    simpa only [hs, Sum.elim_inl] using h1
  · have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        p.2 i.castSucc) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i.castSucc).comp continuous_snd
    simpa only [hs, Sum.elim_inr] using h2

/-- Additive splitting of `hpQuadForm v (hpHorizProj ξ)` into left and right `Fin m` blocks. -/
theorem hpQuadForm_eq_left_add_right {m : ℕ} (v : Fin (2 * m) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpQuadForm v (hpHorizProj ξ) = hpQuadForm (leftSignBlock v) (hpSplitLeft ξ) +
      hpQuadForm (rightSignBlock v) (hpHorizProj (hpSplitRight ξ)) := by
  rw [hpQuadForm_def, sum_fin_two_mul, hpQuadForm_def, hpQuadForm_def]
  simp only [hpHorizProj_apply, leftSignBlock_apply, rightSignBlock_apply, hpSplitLeft_apply,
    hpSplitRight_castSucc]

private def hpSplitIdxEquiv (m : ℕ) : Fin m ⊕ Fin (m + 1) ≃ Fin (2 * m + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv.symm).trans <|
    (Equiv.sumAssoc (Fin m) (Fin m) (Fin 1)).symm.trans <|
      (Equiv.sumCongr (finTwoMulSumEquiv m) (Equiv.refl (Fin 1))).trans finSumFinEquiv

/-- Measurable equivalence splitting `ℝ^{2m + 1}` into `ℝ^m × ℝ^{m + 1}`. -/
def hpSplitMeasEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m + 1)) ≃ᵐ
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1)) where
  toFun ξ := (hpSplitLeft ξ, hpSplitRight ξ)
  invFun p := hpSplitJoin p.1 p.2
  left_inv := hpSplitJoin_hpSplitLeft_hpSplitRight
  right_inv p := Prod.ext (hpSplitLeft_hpSplitJoin p.1 p.2) (hpSplitRight_hpSplitJoin p.1 p.2)
  measurable_toFun := continuous_hpSplitLeft.measurable.prodMk continuous_hpSplitRight.measurable
  measurable_invFun := continuous_hpSplitJoin.measurable
@[simp] theorem hpSplitMeasEquiv_apply {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    hpSplitMeasEquiv m ξ = (hpSplitLeft ξ, hpSplitRight ξ) := by unfold hpSplitMeasEquiv; rfl
@[simp] theorem hpSplitMeasEquiv_symm_apply {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + 1))) :
    (hpSplitMeasEquiv m).symm p = hpSplitJoin p.1 p.2 := by unfold hpSplitMeasEquiv; rfl

/-- `hpSplitMeasEquiv m` preserves Lebesgue measure. -/
theorem measurePreserving_hpSplitMeasEquiv (m : ℕ) :
    MeasurePreserving (hpSplitMeasEquiv m) volume (volume.prod volume) := by
  have hinl : ∀ i : Fin m, hpSplitIdxEquiv m (Sum.inl i) = (leftBlockIdx i).castSucc := fun i ↦ by
    ext; simp [hpSplitIdxEquiv]
  have hcs : ∀ i : Fin m, hpSplitIdxEquiv m (Sum.inr i.castSucc) = (rightBlockIdx i).castSucc := by
    intro i; have hi : (i.castSucc : Fin (m + 1)) = finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin 1) := by
      ext; simp
    rw [hi]; ext; simp [hpSplitIdxEquiv]
  have hlast : hpSplitIdxEquiv m (Sum.inr (Fin.last m)) = Fin.last (2 * m) := by
    have hl : (Fin.last m : Fin (m + 1)) =
        finSumFinEquiv (Sum.inr (0 : Fin 1) : Fin m ⊕ Fin 1) := by ext; simp
    rw [hl]; ext; simp [hpSplitIdxEquiv]
  convert ((PiLp.volume_preserving_toLp (Fin m)).prod (PiLp.volume_preserving_toLp (Fin (m + 1)))
    |>.comp <| (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (m + 1) ↦ ℝ)).comp <|
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (2 * m + 1) ↦ ℝ)
        (hpSplitIdxEquiv m)).symm.comp <|
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (2 * m + 1))) using 1
  funext ξ; rw [hpSplitMeasEquiv_apply]
  refine Prod.ext (by ext i; simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, hinl]) (by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
      simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
        hlast, hcs])

/-- `(hpSplitMeasEquiv m).symm` (`hpSplitJoin`) preserves Lebesgue measure. -/
theorem measurePreserving_hpSplitMeasEquiv_symm (m : ℕ) :
    MeasurePreserving (hpSplitMeasEquiv m).symm (volume.prod volume) volume :=
  (measurePreserving_hpSplitMeasEquiv m).symm

/-- Non-vacuity witness in dimension `3` (`m = 1`, saddle signature `![1, -1]`). -/
theorem saddle_block_geometry_witness :
    let v : Fin (2 * 1) → ℝ := ![1, -1]
    let ξ : EuclideanSpace ℝ (Fin (2 * 1 + 1)) := WithLp.toLp 2 ![2, 3, 7]
    IsSignVec (swapSignVec v) ∧ leftSignBlock v 0 = 1 ∧ rightSignBlock v 0 = -1 ∧
      blockSwapAmbientCLE 1 ξ = WithLp.toLp 2 ![3, 2, 7] ∧
      hpQuadForm v (hpHorizProj ξ) = -5 := by
  let v : Fin (2 * 1) → ℝ := ![1, -1]
  let ξ : EuclideanSpace ℝ (Fin (2 * 1 + 1)) := WithLp.toLp 2 ![2, 3, 7]
  refine ⟨isSignVec_swapSignVec isSignVec_saddle, rfl, rfl, ?_, ?_⟩
  · ext j; refine Fin.lastCases (by rw [blockSwapAmbientCLE_last]; rfl) (fun k ↦ ?_) j
    revert k; rw [forall_fin_two_mul]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
      simp only [blockSwapAmbientCLE_castSucc, blockSwapEquiv_left, blockSwapEquiv_right] <;> rfl
  · rw [hpQuadForm_eq_left_add_right v ξ]; simp only [hpQuadForm_def, Fin.sum_univ_one]
    change 1 * (2 : ℝ) ^ 2 + (-1) * (3 : ℝ) ^ 2 = -5; norm_num

end Papers.arxiv_2503_14276
end
