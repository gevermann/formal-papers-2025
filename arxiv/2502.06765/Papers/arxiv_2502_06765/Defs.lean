module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Distribution-Free Model Falsification Definitions

Core definitions and foundational API for distribution-free empirical model falsification:

- **Population and empirical risks (`sec:setting_and_notation`, `app:a-tighter-bound`)**:
  `modelRisk`, `modelClassRisk`, `empiricalRisk`, `empiricalClassRisk`, `truncEmpiricalRisk`,
  `truncEmpiricalClassRisk`, and `Interpolates`.
- **Distribution-free bounds (`def:L_U_DF`, Footnote 1, `eqn:trivial_alpha`)**:
  `unifUnitInterval`, `DFLowerBound`, `DFUpperBound`, `RandDFLowerBound`, `RandDFUpperBound`, and
  `trivialRandLowerBound`.
- **Interpolation capacities (`sec:extremes`)**: `interpolationCapacity` and
  `posInterpolationCapacity`, together with monotonicity (`N(F, P) ≤ N_+(F, P)`) and Fubini
  downward closure.

## Main declarations

- `Papers.arxiv_2502_06765.modelRisk`, `Papers.arxiv_2502_06765.modelClassRisk`
- `Papers.arxiv_2502_06765.empiricalRisk`, `Papers.arxiv_2502_06765.empiricalClassRisk`
- `Papers.arxiv_2502_06765.truncEmpiricalRisk`,
  `Papers.arxiv_2502_06765.truncEmpiricalClassRisk`
- `Papers.arxiv_2502_06765.Interpolates`
- `Papers.arxiv_2502_06765.unifUnitInterval`
- `Papers.arxiv_2502_06765.DFLowerBound`, `Papers.arxiv_2502_06765.DFUpperBound`
- `Papers.arxiv_2502_06765.RandDFLowerBound`, `Papers.arxiv_2502_06765.RandDFUpperBound`
- `Papers.arxiv_2502_06765.trivialRandLowerBound`
- `Papers.arxiv_2502_06765.interpolationCapacity`,
  `Papers.arxiv_2502_06765.posInterpolationCapacity`
- `Papers.arxiv_2502_06765.interpolationCapacity_le_posInterpolationCapacity`
- `Papers.arxiv_2502_06765.ae_interpolates_of_le_interpolationCapacity`
- `Papers.arxiv_2502_06765.not_pos_interpolates_of_posInterpolationCapacity_lt`

## Source correspondence

Formalizes `main.tex` (Section `sec:background`, lines 183–218;
Section `sec:extremes`, lines 264–274) and `supp.tex` (line 30).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2502_06765

/-! ### 1. Risk, Empirical Risk, Truncated Risk, and Interpolation -/

section Risk

variable {M Z : Type*}

/-- The population risk `R_P(f) = \E_P[\ell(f, Z)]` in `ℝ≥0∞` for a distribution `P` on `Z` and
nonnegative loss function `loss : M → Z → ℝ`. -/
def modelRisk [MeasurableSpace Z] (P : ProbabilityMeasure Z) (loss : M → Z → ℝ) (f : M) :
    ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (loss f z) ∂(P : Measure Z)

/-- Definitional unfolding of `modelRisk`. -/
theorem modelRisk_def [MeasurableSpace Z] (P : ProbabilityMeasure Z) (loss : M → Z → ℝ)
    (f : M) :
    modelRisk P loss f = ∫⁻ z, ENNReal.ofReal (loss f z) ∂(P : Measure Z) := rfl

/-- The model class risk `R_P(\Fcal) = \inf_{f ∈ \Fcal} R_P(f)` in `ℝ≥0∞`. -/
def modelClassRisk [MeasurableSpace Z] (F : Set M) (P : ProbabilityMeasure Z)
    (loss : M → Z → ℝ) : ℝ≥0∞ :=
  ⨅ f ∈ F, modelRisk P loss f

/-- Definitional unfolding of `modelClassRisk`. -/
theorem modelClassRisk_def [MeasurableSpace Z] (F : Set M) (P : ProbabilityMeasure Z)
    (loss : M → Z → ℝ) :
    modelClassRisk F P loss = ⨅ f ∈ F, modelRisk P loss f := rfl

/-- The empirical risk `\hat{R}(f, \sample_n) = n⁻¹ ∑_{i=1}^n \ell(f, Z_i)` in `ℝ≥0∞`. -/
def empiricalRisk {n : ℕ} (loss : M → Z → ℝ) (D : Fin n → Z) (f : M) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (loss f (D i))

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} (loss : M → Z → ℝ) (D : Fin n → Z) (f : M) :
    empiricalRisk loss D f = (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (loss f (D i)) := rfl

/-- The empirical model class risk
`\hat{R}(\Fcal, \sample_n) = \inf_{f ∈ \Fcal} \hat{R}(f, \sample_n)`. -/
def empiricalClassRisk {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (D : Fin n → Z) : ℝ≥0∞ :=
  ⨅ f ∈ F, empiricalRisk loss D f

/-- Definitional unfolding of `empiricalClassRisk`. -/
theorem empiricalClassRisk_def {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (D : Fin n → Z) :
    empiricalClassRisk F loss D = ⨅ f ∈ F, empiricalRisk loss D f := rfl

/-- The truncated empirical risk `\hat{R}(f, \sample_n; B) = n⁻¹ ∑_{i=1}^n min(\ell(f, Z_i), B)`. -/
def truncEmpiricalRisk {n : ℕ} (loss : M → Z → ℝ) (D : Fin n → Z) (B : ℝ) (f : M) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (min (loss f (D i)) B)

/-- Definitional unfolding of `truncEmpiricalRisk`. -/
theorem truncEmpiricalRisk_def {n : ℕ} (loss : M → Z → ℝ) (D : Fin n → Z) (B : ℝ) (f : M) :
    truncEmpiricalRisk loss D B f =
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (min (loss f (D i)) B) := rfl

/-- The truncated empirical model class risk `\hat{R}(\Fcal, \sample_n; B)`. -/
def truncEmpiricalClassRisk {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (D : Fin n → Z) (B : ℝ) :
    ℝ≥0∞ :=
  ⨅ f ∈ F, truncEmpiricalRisk loss D B f

/-- Definitional unfolding of `truncEmpiricalClassRisk`. -/
theorem truncEmpiricalClassRisk_def {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (D : Fin n → Z)
    (B : ℝ) :
    truncEmpiricalClassRisk F loss D B = ⨅ f ∈ F, truncEmpiricalRisk loss D B f := rfl

/-- A model class `F` interpolates data `D` when its empirical class risk is `0`. -/
def Interpolates {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (D : Fin n → Z) : Prop :=
  empiricalClassRisk F loss D = 0

/-- Unfolding characterization of `Interpolates`. -/
@[simp, grind =]
theorem interpolates_iff {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (D : Fin n → Z) :
    Interpolates F loss D ↔ empiricalClassRisk F loss D = 0 := Iff.rfl

theorem modelClassRisk_le [MeasurableSpace Z] {F : Set M} {P : ProbabilityMeasure Z}
    {loss : M → Z → ℝ} {f : M} (hf : f ∈ F) :
    modelClassRisk F P loss ≤ modelRisk P loss f :=
  biInf_le (fun g ↦ modelRisk P loss g) hf

theorem le_modelClassRisk_iff [MeasurableSpace Z] {F : Set M} {P : ProbabilityMeasure Z}
    {loss : M → Z → ℝ} {r : ℝ≥0∞} :
    r ≤ modelClassRisk F P loss ↔ ∀ f ∈ F, r ≤ modelRisk P loss f :=
  le_iInf₂_iff

theorem empiricalClassRisk_le {n : ℕ} {F : Set M} {loss : M → Z → ℝ} {D : Fin n → Z}
    {f : M} (hf : f ∈ F) :
    empiricalClassRisk F loss D ≤ empiricalRisk loss D f :=
  biInf_le (fun g ↦ empiricalRisk loss D g) hf

theorem le_empiricalClassRisk_iff {n : ℕ} {F : Set M} {loss : M → Z → ℝ} {D : Fin n → Z}
    {r : ℝ≥0∞} :
    r ≤ empiricalClassRisk F loss D ↔ ∀ f ∈ F, r ≤ empiricalRisk loss D f :=
  le_iInf₂_iff

theorem truncEmpiricalClassRisk_le {n : ℕ} {F : Set M} {loss : M → Z → ℝ} {D : Fin n → Z}
    {B : ℝ} {f : M} (hf : f ∈ F) :
    truncEmpiricalClassRisk F loss D B ≤ truncEmpiricalRisk loss D B f :=
  biInf_le (fun g ↦ truncEmpiricalRisk loss D B g) hf

theorem le_truncEmpiricalClassRisk_iff {n : ℕ} {F : Set M} {loss : M → Z → ℝ} {D : Fin n → Z}
    {B : ℝ} {r : ℝ≥0∞} :
    r ≤ truncEmpiricalClassRisk F loss D B ↔ ∀ f ∈ F, r ≤ truncEmpiricalRisk loss D B f :=
  le_iInf₂_iff

theorem modelClassRisk_antitone [MeasurableSpace Z] {F₁ F₂ : Set M} (hsub : F₁ ⊆ F₂)
    (P : ProbabilityMeasure Z) (loss : M → Z → ℝ) :
    modelClassRisk F₂ P loss ≤ modelClassRisk F₁ P loss :=
  biInf_mono hsub

theorem empiricalClassRisk_antitone {n : ℕ} {F₁ F₂ : Set M} (hsub : F₁ ⊆ F₂)
    (loss : M → Z → ℝ) (D : Fin n → Z) :
    empiricalClassRisk F₂ loss D ≤ empiricalClassRisk F₁ loss D :=
  biInf_mono hsub

theorem truncEmpiricalClassRisk_antitone {n : ℕ} {F₁ F₂ : Set M} (hsub : F₁ ⊆ F₂)
    (loss : M → Z → ℝ) (D : Fin n → Z) (B : ℝ) :
    truncEmpiricalClassRisk F₂ loss D B ≤ truncEmpiricalClassRisk F₁ loss D B :=
  biInf_mono hsub

theorem truncEmpiricalRisk_le_empiricalRisk {n : ℕ} (loss : M → Z → ℝ) (D : Fin n → Z)
    (B : ℝ) (f : M) :
    truncEmpiricalRisk loss D B f ≤ empiricalRisk loss D f := by
  rw [truncEmpiricalRisk_def, empiricalRisk_def]
  gcongr
  exact min_le_left _ _

theorem truncEmpiricalClassRisk_le_empiricalClassRisk {n : ℕ} (F : Set M) (loss : M → Z → ℝ)
    (D : Fin n → Z) (B : ℝ) :
    truncEmpiricalClassRisk F loss D B ≤ empiricalClassRisk F loss D := by
  refine le_empiricalClassRisk_iff.mpr fun f hf ↦ ?_
  exact (truncEmpiricalClassRisk_le hf).trans (truncEmpiricalRisk_le_empiricalRisk loss D B f)

theorem empiricalRisk_ne_top {n : ℕ} (hn : 0 < n) (loss : M → Z → ℝ) (D : Fin n → Z) (f : M) :
    empiricalRisk loss D f ≠ ⊤ := by
  rw [empiricalRisk_def]
  refine ENNReal.mul_ne_top ?_ ?_
  · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne')
  · exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top

theorem truncEmpiricalRisk_ne_top {n : ℕ} (hn : 0 < n) (loss : M → Z → ℝ) (D : Fin n → Z)
    (B : ℝ) (f : M) :
    truncEmpiricalRisk loss D B f ≠ ⊤ := by
  rw [truncEmpiricalRisk_def]
  refine ENNReal.mul_ne_top ?_ ?_
  · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne')
  · exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top

theorem empiricalClassRisk_ne_top {n : ℕ} {F : Set M} (hF : F.Nonempty) (hn : 0 < n)
    (loss : M → Z → ℝ) (D : Fin n → Z) :
    empiricalClassRisk F loss D ≠ ⊤ := by
  obtain ⟨f, hf⟩ := hF
  exact ne_top_of_le_ne_top (empiricalRisk_ne_top hn loss D f) (empiricalClassRisk_le hf)

theorem truncEmpiricalClassRisk_ne_top {n : ℕ} {F : Set M} (hF : F.Nonempty) (hn : 0 < n)
    (loss : M → Z → ℝ) (D : Fin n → Z) (B : ℝ) :
    truncEmpiricalClassRisk F loss D B ≠ ⊤ := by
  obtain ⟨f, hf⟩ := hF
  exact ne_top_of_le_ne_top (truncEmpiricalRisk_ne_top hn loss D B f)
    (truncEmpiricalClassRisk_le hf)

theorem truncEmpiricalRisk_le_of_nonneg {n : ℕ} (hn : 0 < n) (loss : M → Z → ℝ)
    (D : Fin n → Z) (B : ℝ) (f : M) :
    truncEmpiricalRisk loss D B f ≤ ENNReal.ofReal B := by
  rw [truncEmpiricalRisk_def]
  calc
    (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (min (loss f (D i)) B)
        ≤ (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, ENNReal.ofReal B := by
          gcongr
          exact min_le_right _ _
    _ = (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) * ENNReal.ofReal B := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = ENNReal.ofReal B := by
          rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n),
            one_mul]

theorem truncEmpiricalClassRisk_le_of_nonneg {n : ℕ} {F : Set M} (hF : F.Nonempty)
    (hn : 0 < n) (loss : M → Z → ℝ) (D : Fin n → Z) (B : ℝ) :
    truncEmpiricalClassRisk F loss D B ≤ ENNReal.ofReal B := by
  obtain ⟨f, hf⟩ := hF
  exact (truncEmpiricalClassRisk_le hf).trans (truncEmpiricalRisk_le_of_nonneg hn loss D B f)

theorem truncEmpiricalClassRisk_eq_empiricalClassRisk_of_le {n : ℕ} {F : Set M}
    {loss : M → Z → ℝ} {B : ℝ} (h_le : ∀ f ∈ F, ∀ z, loss f z ≤ B) (D : Fin n → Z) :
    truncEmpiricalClassRisk F loss D B = empiricalClassRisk F loss D := by
  simp only [truncEmpiricalClassRisk_def, empiricalClassRisk_def]
  refine iInf_congr fun f ↦ iInf_congr fun hf ↦ ?_
  rw [truncEmpiricalRisk_def, empiricalRisk_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [min_eq_left (h_le f hf (D i))]

@[simp]
theorem empiricalRisk_perm {n : ℕ} (loss : M → Z → ℝ) (D : Fin n → Z) (σ : Equiv.Perm (Fin n))
    (f : M) :
    empiricalRisk loss (D ∘ σ) f = empiricalRisk loss D f := by
  simp only [empiricalRisk_def, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ ENNReal.ofReal (loss f (D i))

@[simp]
theorem empiricalClassRisk_perm {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (D : Fin n → Z)
    (σ : Equiv.Perm (Fin n)) :
    empiricalClassRisk F loss (D ∘ σ) = empiricalClassRisk F loss D := by
  simp [empiricalClassRisk_def]

@[simp]
theorem truncEmpiricalRisk_perm {n : ℕ} (loss : M → Z → ℝ) (D : Fin n → Z) (B : ℝ)
    (σ : Equiv.Perm (Fin n)) (f : M) :
    truncEmpiricalRisk loss (D ∘ σ) B f = truncEmpiricalRisk loss D B f := by
  simp only [truncEmpiricalRisk_def, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ ENNReal.ofReal (min (loss f (D i)) B)

@[simp]
theorem truncEmpiricalClassRisk_perm {n : ℕ} (F : Set M) (loss : M → Z → ℝ) (D : Fin n → Z)
    (B : ℝ) (σ : Equiv.Perm (Fin n)) :
    truncEmpiricalClassRisk F loss (D ∘ σ) B = truncEmpiricalClassRisk F loss D B := by
  simp [truncEmpiricalClassRisk_def]

theorem empiricalRisk_sub_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (loss : M → Z → ℝ)
    (D : Fin n → Z) (f : M) :
    empiricalRisk loss (fun i : Fin m ↦ D (Fin.castLE hmn i)) f ≤
      ((n : ℝ≥0∞) / (m : ℝ≥0∞)) * empiricalRisk loss D f := by
  rw [empiricalRisk_def, empiricalRisk_def]
  have hsum : ∑ i : Fin m, ENNReal.ofReal (loss f (D (Fin.castLE hmn i))) ≤
      ∑ i : Fin n, ENNReal.ofReal (loss f (D i)) := by
    have hinj : Function.Injective (Fin.castLE hmn) := Fin.castLE_injective hmn
    calc
      ∑ i : Fin m, ENNReal.ofReal (loss f (D (Fin.castLE hmn i)))
          = ∑ j ∈ Finset.univ.image (Fin.castLE hmn), ENNReal.ofReal (loss f (D j)) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      _ ≤ ∑ i : Fin n, ENNReal.ofReal (loss f (D i)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
  have hn_pos : 0 < n := hm.trans_le hmn
  have hm_cancel : (m : ℝ≥0∞)⁻¹ = ((n : ℝ≥0∞) / (m : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn_pos.ne') (ENNReal.natCast_ne_top n),
      one_mul]
  calc
    (m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, ENNReal.ofReal (loss f (D (Fin.castLE hmn i)))
        ≤ (m : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (loss f (D i)) := by gcongr
    _ = ((n : ℝ≥0∞) / (m : ℝ≥0∞)) * ((n : ℝ≥0∞)⁻¹ *
          ∑ i : Fin n, ENNReal.ofReal (loss f (D i))) := by
          rw [hm_cancel, mul_assoc]

theorem empiricalClassRisk_sub_eq_zero {m n : ℕ} {F : Set M} (hmn : m ≤ n) (loss : M → Z → ℝ)
    {D : Fin n → Z} (h0 : empiricalClassRisk F loss D = 0) :
    empiricalClassRisk F loss (fun i : Fin m ↦ D (Fin.castLE hmn i)) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hF_ne : F.Nonempty := by
      by_contra hF
      rw [Set.not_nonempty_iff_eq_empty] at hF
      simp [empiricalClassRisk_def, hF] at h0
    obtain ⟨f, hf⟩ := hF_ne
    have hle := empiricalClassRisk_le (D := fun i : Fin 0 ↦ D (Fin.castLE hmn i)) (loss := loss) hf
    simp only [empiricalRisk_def, Nat.cast_zero, ENNReal.inv_zero, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, nonpos_iff_eq_zero] at hle
    exact hle
  · refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hmn_pos : (0 : ℝ≥0∞) < (m : ℝ≥0∞) / (n : ℝ≥0∞) :=
      ENNReal.div_pos (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top n)
    have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * ((m : ℝ≥0∞) / (n : ℝ≥0∞)) :=
      ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hε.ne') hmn_pos.ne'
    have hlt : empiricalClassRisk F loss D < (ε : ℝ≥0∞) * ((m : ℝ≥0∞) / (n : ℝ≥0∞)) := by
      rw [h0]; exact hδ
    rw [empiricalClassRisk_def, iInf_lt_iff] at hlt
    obtain ⟨f, hf⟩ := hlt
    rw [iInf_lt_iff] at hf
    obtain ⟨hfF, hf_lt⟩ := hf
    refine (empiricalClassRisk_le hfF).trans
      ((empiricalRisk_sub_le hm hmn loss D f).trans ?_)
    have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (hm.trans_le hmn).ne'
    have hcancel : ((n : ℝ≥0∞) / (m : ℝ≥0∞)) * ((m : ℝ≥0∞) / (n : ℝ≥0∞)) = 1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc
        (n : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)
            = (n : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹ := by ring
        _ = (n : ℝ≥0∞) * 1 * (n : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top m)]
        _ = (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by rw [mul_one]
        _ = 1 := ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n)
    calc
      ((n : ℝ≥0∞) / (m : ℝ≥0∞)) * empiricalRisk loss D f
          ≤ ((n : ℝ≥0∞) / (m : ℝ≥0∞)) * ((ε : ℝ≥0∞) * ((m : ℝ≥0∞) / (n : ℝ≥0∞))) := by
            gcongr
      _ = (ε : ℝ≥0∞) * (((n : ℝ≥0∞) / (m : ℝ≥0∞)) * ((m : ℝ≥0∞) / (n : ℝ≥0∞))) := by ring
      _ = (ε : ℝ≥0∞) := by rw [hcancel, mul_one]

section MeasurableRisk

variable [MeasurableSpace Z]

@[fun_prop]
theorem measurable_empiricalRisk {n : ℕ} {loss : M → Z → ℝ} {f : M}
    (hf : Measurable (loss f)) :
    Measurable (fun D : Fin n → Z ↦ empiricalRisk loss D f) := by
  simp only [empiricalRisk_def]
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (hf.comp (measurable_pi_apply i)).ennreal_ofReal

@[fun_prop]
theorem measurable_truncEmpiricalRisk {n : ℕ} {loss : M → Z → ℝ} {f : M}
    (hf : Measurable (loss f)) (B : ℝ) :
    Measurable (fun D : Fin n → Z ↦ truncEmpiricalRisk loss D B f) := by
  simp only [truncEmpiricalRisk_def]
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((hf.comp (measurable_pi_apply i)).min measurable_const).ennreal_ofReal

theorem measurable_empiricalClassRisk_of_countable {n : ℕ} {F : Set M} (hF : F.Countable)
    {loss : M → Z → ℝ} (hf : ∀ f ∈ F, Measurable (loss f)) :
    Measurable (empiricalClassRisk (n := n) F loss) := by
  have : Encodable F := hF.toEncodable
  have h_eq : empiricalClassRisk (n := n) F loss =
      fun D ↦ ⨅ f : F, empiricalRisk loss D f.1 := by
    ext D
    simp [empiricalClassRisk_def, iInf_subtype]
  rw [h_eq]
  exact Measurable.iInf fun f ↦ measurable_empiricalRisk (hf f.1 f.2)

theorem lintegral_empiricalRisk {n : ℕ} (hn : 0 < n) (P : ProbabilityMeasure Z)
    {loss : M → Z → ℝ} {f : M} (hf : Measurable (loss f)) :
    ∫⁻ D : Fin n → Z, empiricalRisk loss D f ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)) =
      modelRisk P loss f := by
  simp only [empiricalRisk_def]
  have hterm : ∀ i : Fin n, Measurable fun D : Fin n → Z ↦ ENNReal.ofReal (loss f (D i)) :=
    fun i ↦ (hf.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ hterm i),
    lintegral_finsetSum Finset.univ fun i _ ↦ hterm i]
  have heval : ∀ i : Fin n,
      ∫⁻ D : Fin n → Z, ENNReal.ofReal (loss f (D i))
          ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)) =
        modelRisk P loss f := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ (P : Measure Z)) i
    have hf' : Measurable fun z : Z ↦ ENNReal.ofReal (loss f z) := hf.ennreal_ofReal
    simpa [modelRisk_def] using hmp.lintegral_comp hf'
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n), one_mul]

theorem lintegral_truncEmpiricalRisk_le {n : ℕ} (hn : 0 < n) (P : ProbabilityMeasure Z)
    {loss : M → Z → ℝ} {f : M} (hf : Measurable (loss f)) (B : ℝ) :
    ∫⁻ D : Fin n → Z, truncEmpiricalRisk loss D B f
        ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)) ≤
      modelRisk P loss f := by
  calc
    ∫⁻ D : Fin n → Z, truncEmpiricalRisk loss D B f
        ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z))
      ≤ ∫⁻ D : Fin n → Z, empiricalRisk loss D f
          ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)) :=
        lintegral_mono fun D ↦ truncEmpiricalRisk_le_empiricalRisk loss D B f
    _ = modelRisk P loss f := lintegral_empiricalRisk hn P hf

end MeasurableRisk

end Risk

/-! ### 2. Distribution-Free Lower and Upper Bounds -/

section Bounds

/-- The uniform probability measure on `[0, 1]`, modeling an auxiliary random seed `ξ`. -/
def unifUnitInterval : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unifUnitInterval_def :
    unifUnitInterval = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `unifUnitInterval` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_unifUnitInterval : IsProbabilityMeasure unifUnitInterval := by
  refine ⟨?_⟩
  rw [unifUnitInterval_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc]
  norm_num

variable {M Z : Type*} [MeasurableSpace Z]

/-- A measurable statistic `L : (Fin n → Z) → ℝ≥0∞` is a valid distribution-free `1 - α` lower
bound on `R_P(F)` when `P^n {D | L D ≤ R_P(F)} ≥ 1 - α` for every probability measure `P`. -/
def DFLowerBound (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (n : ℕ)
    (L : (Fin n → Z) → ℝ≥0∞) : Prop :=
  Measurable L ∧
    ∀ P : ProbabilityMeasure Z,
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | L D ≤ modelClassRisk F P loss}

/-- Definitional unfolding of `DFLowerBound`. -/
theorem dfLowerBound_iff (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (n : ℕ)
    (L : (Fin n → Z) → ℝ≥0∞) :
    DFLowerBound F loss α n L ↔
      Measurable L ∧
        ∀ P : ProbabilityMeasure Z,
          ENNReal.ofReal (1 - α) ≤
            (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | L D ≤ modelClassRisk F P loss} :=
  Iff.rfl

/-- A measurable statistic `U : (Fin n → Z) → ℝ≥0∞` is a valid distribution-free `1 - α` upper
bound on `R_P(F)` when `P^n {D | R_P(F) ≤ U D} ≥ 1 - α` for every probability measure `P`. -/
def DFUpperBound (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (n : ℕ)
    (U : (Fin n → Z) → ℝ≥0∞) : Prop :=
  Measurable U ∧
    ∀ P : ProbabilityMeasure Z,
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | modelClassRisk F P loss ≤ U D}

/-- Definitional unfolding of `DFUpperBound`. -/
theorem dfUpperBound_iff (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (n : ℕ)
    (U : (Fin n → Z) → ℝ≥0∞) :
    DFUpperBound F loss α n U ↔
      Measurable U ∧
        ∀ P : ProbabilityMeasure Z,
          ENNReal.ofReal (1 - α) ≤
            (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | modelClassRisk F P loss ≤ U D} :=
  Iff.rfl

/-- A randomized statistic `L : (Fin n → Z) → ℝ → ℝ≥0∞` is a valid distribution-free `1 - α`
lower bound on `R_P(F)` when `(P^n ⊗ unifUnitInterval) {(D, ξ) | L D ξ ≤ R_P(F)} ≥ 1 - α`
for every probability measure `P`. -/
def RandDFLowerBound (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (n : ℕ)
    (L : (Fin n → Z) → ℝ → ℝ≥0∞) : Prop :=
  Measurable (Function.uncurry L) ∧
    ∀ P : ProbabilityMeasure Z,
      ENNReal.ofReal (1 - α) ≤
        ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
          {p | L p.1 p.2 ≤ modelClassRisk F P loss}

/-- Definitional unfolding of `RandDFLowerBound`. -/
theorem randDFLowerBound_iff (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (n : ℕ)
    (L : (Fin n → Z) → ℝ → ℝ≥0∞) :
    RandDFLowerBound F loss α n L ↔
      Measurable (Function.uncurry L) ∧
        ∀ P : ProbabilityMeasure Z,
          ENNReal.ofReal (1 - α) ≤
            ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
              {p | L p.1 p.2 ≤ modelClassRisk F P loss} :=
  Iff.rfl

/-- A randomized statistic `U : (Fin n → Z) → ℝ → ℝ≥0∞` is a valid distribution-free `1 - α`
upper bound on `R_P(F)` when `(P^n ⊗ unifUnitInterval) {(D, ξ) | R_P(F) ≤ U D ξ} ≥ 1 - α`
for every probability measure `P`. -/
def RandDFUpperBound (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (n : ℕ)
    (U : (Fin n → Z) → ℝ → ℝ≥0∞) : Prop :=
  Measurable (Function.uncurry U) ∧
    ∀ P : ProbabilityMeasure Z,
      ENNReal.ofReal (1 - α) ≤
        ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
          {p | modelClassRisk F P loss ≤ U p.1 p.2}

/-- Definitional unfolding of `RandDFUpperBound`. -/
theorem randDFUpperBound_iff (F : Set M) (loss : M → Z → ℝ) (α : ℝ) (n : ℕ)
    (U : (Fin n → Z) → ℝ → ℝ≥0∞) :
    RandDFUpperBound F loss α n U ↔
      Measurable (Function.uncurry U) ∧
        ∀ P : ProbabilityMeasure Z,
          ENNReal.ofReal (1 - α) ≤
            ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
              {p | modelClassRisk F P loss ≤ U p.1 p.2} :=
  Iff.rfl

theorem DFLowerBound.measurable {F : Set M} {loss : M → Z → ℝ} {α : ℝ} {n : ℕ}
    {L : (Fin n → Z) → ℝ≥0∞} (hL : DFLowerBound F loss α n L) : Measurable L :=
  hL.1

theorem DFLowerBound.coverage {F : Set M} {loss : M → Z → ℝ} {α : ℝ} {n : ℕ}
    {L : (Fin n → Z) → ℝ≥0∞} (hL : DFLowerBound F loss α n L) (P : ProbabilityMeasure Z) :
    ENNReal.ofReal (1 - α) ≤
      (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | L D ≤ modelClassRisk F P loss} :=
  hL.2 P

private lemma one_sub_ofReal_one_sub {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - ENNReal.ofReal (1 - α) = ENNReal.ofReal α := by
  rw [ENNReal.ofReal_sub 1 hα0, ENNReal.ofReal_one]
  have hle : ENNReal.ofReal α ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hα1
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]

theorem DFLowerBound.measure_gt_le {F : Set M} {loss : M → Z → ℝ} {α : ℝ} {n : ℕ}
    {L : (Fin n → Z) → ℝ≥0∞} (hL : DFLowerBound F loss α n L) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (P : ProbabilityMeasure Z) :
    (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | modelClassRisk F P loss < L D} ≤
      ENNReal.ofReal α := by
  let μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ (P : Measure Z)
  have hmeas : MeasurableSet {D : Fin n → Z | L D ≤ modelClassRisk F P loss} :=
    hL.1 measurableSet_Iic
  have hcompl : {D : Fin n → Z | modelClassRisk F P loss < L D} =
      {D : Fin n → Z | L D ≤ modelClassRisk F P loss}ᶜ := by
    ext D; simp [not_le]
  rw [hcompl, prob_compl_eq_one_sub hmeas]
  have hcov : ENNReal.ofReal (1 - α) ≤ μ {D | L D ≤ modelClassRisk F P loss} := hL.2 P
  calc
    1 - μ {D | L D ≤ modelClassRisk F P loss} ≤ 1 - ENNReal.ofReal (1 - α) :=
      tsub_le_tsub_left hcov 1
    _ = ENNReal.ofReal α := one_sub_ofReal_one_sub hα0 hα1

theorem RandDFLowerBound.measurable {F : Set M} {loss : M → Z → ℝ} {α : ℝ} {n : ℕ}
    {L : (Fin n → Z) → ℝ → ℝ≥0∞} (hL : RandDFLowerBound F loss α n L) :
    Measurable (Function.uncurry L) :=
  hL.1

theorem RandDFLowerBound.coverage {F : Set M} {loss : M → Z → ℝ} {α : ℝ} {n : ℕ}
    {L : (Fin n → Z) → ℝ → ℝ≥0∞} (hL : RandDFLowerBound F loss α n L)
    (P : ProbabilityMeasure Z) :
    ENNReal.ofReal (1 - α) ≤
      ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
        {p | L p.1 p.2 ≤ modelClassRisk F P loss} :=
  hL.2 P

theorem RandDFLowerBound.measure_gt_le {F : Set M} {loss : M → Z → ℝ} {α : ℝ} {n : ℕ}
    {L : (Fin n → Z) → ℝ → ℝ≥0∞} (hL : RandDFLowerBound F loss α n L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (P : ProbabilityMeasure Z) :
    ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
        {p | modelClassRisk F P loss < L p.1 p.2} ≤ ENNReal.ofReal α := by
  let μ : Measure ((Fin n → Z) × ℝ) :=
    (Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval
  have hmeas : MeasurableSet {p : (Fin n → Z) × ℝ | L p.1 p.2 ≤ modelClassRisk F P loss} :=
    hL.1 measurableSet_Iic
  have hcompl : {p : (Fin n → Z) × ℝ | modelClassRisk F P loss < L p.1 p.2} =
      {p : (Fin n → Z) × ℝ | L p.1 p.2 ≤ modelClassRisk F P loss}ᶜ := by
    ext p; simp [not_le]
  rw [hcompl, prob_compl_eq_one_sub hmeas]
  have hcov : ENNReal.ofReal (1 - α) ≤ μ {p | L p.1 p.2 ≤ modelClassRisk F P loss} := hL.2 P
  calc
    1 - μ {p | L p.1 p.2 ≤ modelClassRisk F P loss} ≤ 1 - ENNReal.ofReal (1 - α) :=
      tsub_le_tsub_left hcov 1
    _ = ENNReal.ofReal α := one_sub_ofReal_one_sub hα0 hα1

/-- Any deterministic lower bound `L` embeds as a randomized lower bound independent of `ξ`. -/
theorem DFLowerBound.toRand {F : Set M} {loss : M → Z → ℝ} {α : ℝ} {n : ℕ}
    {L : (Fin n → Z) → ℝ≥0∞} (hL : DFLowerBound F loss α n L) :
    RandDFLowerBound F loss α n (fun D _ ↦ L D) := by
  refine ⟨hL.1.comp measurable_fst, fun P ↦ ?_⟩
  have hset : {p : (Fin n → Z) × ℝ | L p.1 ≤ modelClassRisk F P loss} =
      {D : Fin n → Z | L D ≤ modelClassRisk F P loss} ×ˢ Set.univ := by
    ext p; simp
  rw [hset, Measure.prod_prod, measure_univ, mul_one]
  exact hL.2 P

/-- Any deterministic upper bound `U` embeds as a randomized upper bound independent of `ξ`. -/
theorem DFUpperBound.toRand {F : Set M} {loss : M → Z → ℝ} {α : ℝ} {n : ℕ}
    {U : (Fin n → Z) → ℝ≥0∞} (hU : DFUpperBound F loss α n U) :
    RandDFUpperBound F loss α n (fun D _ ↦ U D) := by
  refine ⟨hU.1.comp measurable_fst, fun P ↦ ?_⟩
  have hset : {p : (Fin n → Z) × ℝ | modelClassRisk F P loss ≤ U p.1} =
      {D : Fin n → Z | modelClassRisk F P loss ≤ U D} ×ˢ Set.univ := by
    ext p; simp
  rw [hset, Measure.prod_prod, measure_univ, mul_one]
  exact hU.2 P

/-- Trivial randomized lower bound returning `⊤` with probability `α` and `0` with probability
`1 - α`. -/
def trivialRandLowerBound {n : ℕ} (α : ℝ) (_D : Fin n → Z) (ξ : ℝ) : ℝ≥0∞ :=
  if ξ ≤ α then ⊤ else 0

omit [MeasurableSpace Z] in
/-- Definitional unfolding of `trivialRandLowerBound`. -/
theorem trivialRandLowerBound_def {n : ℕ} (α : ℝ) (D : Fin n → Z) (ξ : ℝ) :
    trivialRandLowerBound α D ξ = if ξ ≤ α then ⊤ else 0 := rfl

theorem randDFLowerBound_trivialRandLowerBound (F : Set M) (loss : M → Z → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (n : ℕ) :
    RandDFLowerBound F loss α n (trivialRandLowerBound α) := by
  refine ⟨?_, fun P ↦ ?_⟩
  · change Measurable fun p : (Fin n → Z) × ℝ ↦ if p.2 ≤ α then (⊤ : ℝ≥0∞) else 0
    exact Measurable.ite (measurable_snd measurableSet_Iic) measurable_const measurable_const
  · have hsub : (Set.univ : Set (Fin n → Z)) ×ˢ Set.Ioc α 1 ⊆
        {p : (Fin n → Z) × ℝ | trivialRandLowerBound α p.1 p.2 ≤ modelClassRisk F P loss} := by
      rintro ⟨D, ξ⟩ ⟨_, hξ, _⟩
      simp [trivialRandLowerBound_def, not_le.mpr hξ]
    calc
      ENNReal.ofReal (1 - α)
          = (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) Set.univ *
              unifUnitInterval (Set.Ioc α 1) := by
            rw [measure_univ, one_mul, unifUnitInterval_def,
              Measure.restrict_apply measurableSet_Ioc]
            have hinter : Set.Ioc α 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc α 1 :=
              Set.inter_eq_left.mpr fun x ⟨hx1, hx2⟩ ↦ ⟨hα0.trans hx1.le, hx2⟩
            rw [hinter, Real.volume_Ioc]
      _ = ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
            ((Set.univ : Set (Fin n → Z)) ×ˢ Set.Ioc α 1) := by
          rw [Measure.prod_prod]
      _ ≤ ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
            {p | trivialRandLowerBound α p.1 p.2 ≤ modelClassRisk F P loss} :=
          measure_mono hsub

theorem prod_unifUnitInterval_trivialRandLowerBound_pos {n : ℕ} (P : ProbabilityMeasure Z)
    {α : ℝ} (hα1 : α ≤ 1) :
    ((Measure.pi fun _ : Fin n ↦ (P : Measure Z)).prod unifUnitInterval)
        {p | 0 < trivialRandLowerBound α p.1 p.2} = ENNReal.ofReal α := by
  have hset : {p : (Fin n → Z) × ℝ | 0 < trivialRandLowerBound α p.1 p.2} =
      (Set.univ : Set (Fin n → Z)) ×ˢ Set.Iic α := by
    ext ⟨D, ξ⟩
    by_cases h : ξ ≤ α <;> simp [trivialRandLowerBound_def, h]
  rw [hset, Measure.prod_prod, measure_univ, one_mul, unifUnitInterval_def,
    Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic α ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 α := by
    ext x
    constructor
    · rintro ⟨hxα, hx0, _⟩; exact ⟨hx0, hxα⟩
    · rintro ⟨hx0, hxα⟩; exact ⟨hxα, hx0, hxα.trans hα1⟩
  rw [hinter, Real.volume_Icc, sub_zero]

end Bounds

/-! ### 3. Interpolation Capacities -/

section Capacity

variable {M Z : Type*} [MeasurableSpace Z]

/-- Almost-sure interpolation capacity `N(\Fcal, P)` in `ℕ∞`. -/
def interpolationCapacity (F : Set M) (P : ProbabilityMeasure Z) (loss : M → Z → ℝ) : ℕ∞ :=
  ⨆ (n : ℕ)
    (_ : ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)), empiricalClassRisk F loss D = 0),
    (n : ℕ∞)

/-- Definitional unfolding of `interpolationCapacity`. -/
theorem interpolationCapacity_def (F : Set M) (P : ProbabilityMeasure Z) (loss : M → Z → ℝ) :
    interpolationCapacity F P loss =
      ⨆ (n : ℕ)
        (_ : ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)), empiricalClassRisk F loss D = 0),
        (n : ℕ∞) :=
  rfl

/-- Positive-probability interpolation capacity `N_+(\Fcal, P)` in `ℕ∞`. -/
def posInterpolationCapacity (F : Set M) (P : ProbabilityMeasure Z) (loss : M → Z → ℝ) : ℕ∞ :=
  ⨆ (n : ℕ)
    (_ : 0 < (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | empiricalClassRisk F loss D = 0}),
    (n : ℕ∞)

/-- Definitional unfolding of `posInterpolationCapacity`. -/
theorem posInterpolationCapacity_def (F : Set M) (P : ProbabilityMeasure Z) (loss : M → Z → ℝ) :
    posInterpolationCapacity F P loss =
      ⨆ (n : ℕ)
        (_ : 0 <
          (Measure.pi fun _ : Fin n ↦ (P : Measure Z)) {D | empiricalClassRisk F loss D = 0}),
        (n : ℕ∞) :=
  rfl

private lemma ae_interpolates_pred {F : Set M} {P : ProbabilityMeasure Z} {loss : M → Z → ℝ}
    {m : ℕ}
    (hm : ∀ᵐ D ∂(Measure.pi fun _ : Fin (m + 1) ↦ (P : Measure Z)),
      empiricalClassRisk F loss D = 0) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ (P : Measure Z)), empiricalClassRisk F loss D = 0 := by
  let νm : Measure (Fin m → Z) := Measure.pi fun _ : Fin m ↦ (P : Measure Z)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Z) (Fin.last m)
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin (m + 1) ↦ (P : Measure Z))
      ((P : Measure Z).prod νm) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (P : Measure Z)) (Fin.last m)
  let bad : Set (Fin (m + 1) → Z) := {D | empiricalClassRisk F loss D ≠ 0}
  have hbad_null : (Measure.pi fun _ : Fin (m + 1) ↦ (P : Measure Z)) bad = 0 := ae_iff.mp hm
  let S : Set (Fin (m + 1) → Z) :=
    toMeasurable (Measure.pi fun _ : Fin (m + 1) ↦ (P : Measure Z)) bad
  have hS_sub : bad ⊆ S := subset_toMeasurable _ _
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS_null : (Measure.pi fun _ : Fin (m + 1) ↦ (P : Measure Z)) S = 0 := by
    simpa only [S, measure_toMeasurable] using hbad_null
  let S' : Set (Z × (Fin m → Z)) := e.symm ⁻¹' S
  have hS'_meas : MeasurableSet S' := e.symm.measurable hS_meas
  have hS'_null : ((P : Measure Z).prod νm) S' = 0 := by
    rw [← hmp.map_eq, Measure.map_apply e.measurable hS'_meas]
    convert hS_null using 2
    ext D; simp [S']
  have hFub : ∫⁻ D' : Fin m → Z, (P : Measure Z) {z | (z, D') ∈ S'} ∂νm = 0 := by
    have hprod_swap := Measure.prod_apply_symm hS'_meas (μ := (P : Measure Z)) (ν := νm)
    rw [hS'_null] at hprod_swap
    exact hprod_swap.symm
  have hae_slice : ∀ᵐ D' ∂νm, (P : Measure Z) {z | (z, D') ∈ S'} = 0 := by
    refine (lintegral_eq_zero_iff ?_).mp hFub
    exact measurable_measure_prodMk_right hS'_meas
  filter_upwards [hae_slice] with D' hD'
  have hne : ∃ z : Z, (z, D') ∉ S' := by
    by_contra hall
    push Not at hall
    have hset : {z : Z | (z, D') ∈ S'} = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [hset, measure_univ] at hD'
    exact one_ne_zero hD'
  obtain ⟨z, hz⟩ := hne
  have h0 : empiricalClassRisk F loss (e.symm (z, D')) = 0 := by
    by_contra hne0
    exact hz (hS_sub hne0)
  have hsub := empiricalClassRisk_sub_eq_zero (Nat.le_succ m) loss h0
  have hfun : (fun i : Fin m ↦ e.symm (z, D') (Fin.castLE (Nat.le_succ m) i)) = D' := by
    ext i
    have hcast : Fin.castLE (Nat.le_succ m) i = (Fin.last m).succAbove i :=
      Fin.ext (by simp [Fin.succAbove_last])
    rw [hcast]
    simp [e, MeasurableEquiv.piFinSuccAbove]
  rwa [hfun] at hsub

theorem ae_interpolates_mono {m n : ℕ} (hmn : m ≤ n) {F : Set M} {P : ProbabilityMeasure Z}
    {loss : M → Z → ℝ}
    (hn : ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)),
      empiricalClassRisk F loss D = 0) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ (P : Measure Z)), empiricalClassRisk F loss D = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simpa using hn
  | succ k ih =>
      rw [← add_assoc] at hn
      exact ih (ae_interpolates_pred hn)

/-- If `1 ≤ N` and `N ≤ interpolationCapacity F P loss`, then `F` interpolates an i.i.d. sample
of size `N` from `P` almost surely. -/
theorem ae_interpolates_of_le_interpolationCapacity {N : ℕ} (hN : 1 ≤ N) {F : Set M}
    {P : ProbabilityMeasure Z} {loss : M → Z → ℝ}
    (hcap : (N : ℕ∞) ≤ interpolationCapacity F P loss) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin N ↦ (P : Measure Z)), empiricalClassRisk F loss D = 0 := by
  let S : Set ℕ := {n : ℕ |
    ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)), empiricalClassRisk F loss D = 0}
  have hex : ∃ n ∈ S, N ≤ n := by
    by_contra hno
    push Not at hno
    have hcap_le : interpolationCapacity F P loss ≤ ((N - 1 : ℕ) : ℕ∞) := by
      rw [interpolationCapacity_def]
      refine iSup₂_le fun n hnS ↦ ?_
      exact_mod_cast Nat.le_sub_one_of_lt (hno n hnS)
    have hbad : N ≤ N - 1 := by exact_mod_cast hcap.trans hcap_le
    omega
  obtain ⟨n, hnS, hNn⟩ := hex
  exact ae_interpolates_mono hNn hnS

/-- Almost-sure interpolation capacity is bounded above by positive-probability interpolation
capacity: `interpolationCapacity F P loss ≤ posInterpolationCapacity F P loss`. -/
theorem interpolationCapacity_le_posInterpolationCapacity (F : Set M) (P : ProbabilityMeasure Z)
    (loss : M → Z → ℝ) :
    interpolationCapacity F P loss ≤ posInterpolationCapacity F P loss := by
  rw [interpolationCapacity_def, posInterpolationCapacity_def]
  refine iSup_mono fun n ↦ ?_
  refine iSup_mono' fun hn ↦ ?_
  refine ⟨?_, le_rfl⟩
  let μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ (P : Measure Z)
  have hc : μ {D | empiricalClassRisk F loss D = 0}ᶜ = 0 := ae_iff.mp hn
  have h1 : (1 : ℝ≥0∞) ≤ μ {D | empiricalClassRisk F loss D = 0} := by
    calc
      (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ {D | empiricalClassRisk F loss D = 0} +
            μ {D | empiricalClassRisk F loss D = 0}ᶜ := by
          simpa using measure_union_le (μ := μ) {D | empiricalClassRisk F loss D = 0}
            {D | empiricalClassRisk F loss D = 0}ᶜ
      _ = μ {D | empiricalClassRisk F loss D = 0} := by rw [hc, add_zero]
  exact zero_lt_one.trans_le h1

/-- If `posInterpolationCapacity F P loss < n`, then the empirical model class risk on an i.i.d.
sample of size `n` from `P` is strictly positive almost surely. -/
theorem not_pos_interpolates_of_posInterpolationCapacity_lt {n : ℕ} {F : Set M}
    {P : ProbabilityMeasure Z} {loss : M → Z → ℝ}
    (hlt : posInterpolationCapacity F P loss < n) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ (P : Measure Z)), 0 < empiricalClassRisk F loss D := by
  have h0 : (Measure.pi fun _ : Fin n ↦ (P : Measure Z))
      {D | empiricalClassRisk F loss D = 0} = 0 := by
    by_contra hpos
    have hgt : 0 < (Measure.pi fun _ : Fin n ↦ (P : Measure Z))
        {D | empiricalClassRisk F loss D = 0} := pos_iff_ne_zero.mpr hpos
    have hle : (n : ℕ∞) ≤ posInterpolationCapacity F P loss := by
      rw [posInterpolationCapacity_def]
      exact le_trans
        (le_iSup (fun _ : 0 < (Measure.pi fun _ : Fin n ↦ (P : Measure Z))
          {D | empiricalClassRisk F loss D = 0} ↦ (n : ℕ∞)) hgt)
        (le_iSup (fun k : ℕ ↦
          ⨆ (_ : 0 < (Measure.pi fun _ : Fin k ↦ (P : Measure Z))
            {D | empiricalClassRisk F loss D = 0}), (k : ℕ∞)) n)
    exact absurd hle (not_le.mpr hlt)
  rw [ae_iff]
  simpa only [not_lt, nonpos_iff_eq_zero] using h0

end Capacity

end Papers.arxiv_2502_06765
