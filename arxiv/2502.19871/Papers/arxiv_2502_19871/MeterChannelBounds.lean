module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Carmeli, T. Heinosaari, A. Toigo,
   "Postponing the choice: advantage of deferred measurements in quantum information
   processing", arXiv:2502.19871 (v1), https://arxiv.org/abs/2502.19871v1, DOI:
   https://doi.org/10.1088/1367-2630/adf87c. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19871.Definitions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Necessary and Sufficient Bounds for Meter–Channel Compatibility

Section 5 proofs of the main meter–channel compatibility theorems for `Papers/arxiv-2502.19871`
(Carmeli, Heinosaari, Toigo, *Postponing the choice: advantage of deferred measurements in quantum
information processing*, `arXiv:2502.19871v1`): unitary reduction to `Matrix.stdProj d`,
Weyl–Heisenberg symmetrization, the measure equations `(★)`, Fourier-slice bounds `sMin d t ≤ s
≤ sMax d t`, explicit boundary
vector measures (`tildeMeasureStd` and internal `minus`/`corner` measures), Theorems 2 and 4
(`thm_main`, `thm_main_neg`), covariant uniqueness at `sMax d t`, and extended-region properties.

## Main declarations

- Unitary & symmetrization:
  `isCompatibleMeterChannel_uniformNoisyMeter_depolarizingMap_iff_stdProj`,
  `exists_weylCovariant_jointInstrument`.
- Measure equations `(★)`: `SatisfiesMeasureEquations`, `satisfiesMeasureEquations_def`,
  `satisfiesMeasureEquations_iff`, `isJointInstrument_weylCovariantInstrumentOfMeasure_iff`,
  `isCompatibleMeterChannel_stdProj_iff_exists_measure`.
- Bounds, attainability & uniqueness: `sMin_le_and_le_sMax_of_satisfiesMeasureEquations`,
  `tildeMeasureStd`, `tildeMeasureStd_def`, `satisfiesMeasureEquations_tildeMeasureStd`,
  `isCompatibleMeterChannel_stdProj_of_bounds`, `unique_weylCovariant_jointInstrument_at_sMax`.
- Main theorems & corollaries: `isCompatibleMeterChannel_iff_sMin_le_sMax`, `thm_main_neg`,
  `thm_main`, `mem_compatibilityRegionMeterChannel_iff`,
  `mem_extCompatibilityRegionMeterChannel_iff`, `corner_mem_extCompatibilityRegionMeterChannel_iff`,
  `neg_fst_mem_extCompatibilityRegionMeterChannel_of_card_two`,
  `not_symm_extCompatibilityRegionMeterChannel_of_three_le`,
  `not_swap_extCompatibilityRegionMeterChannel_of_three_le`.

## Source correspondence

Corresponds to `CHT_postponing_choice.tex`:
- Section 3.1: `thm_main`, `mem_compatibilityRegionMeterChannel_iff`.
- Section 4.1: `thm_main_neg` and extended-region corollaries above.
- Section 5: remaining
  reduction, measure-equation, necessity/sufficiency, and `sMax`-uniqueness declarations above.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2502_19871

/-! ### 1. Unitary Invariance and Weyl–Heisenberg Symmetrization -/

section UnitaryAndSymmetrization

private lemma isCompatibleMeterChannel_depolarizingMap_of_conj
    {X Y n₁ n₂ : Type*} [Fintype X] [Fintype Y] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] {U : Matrix n₁ n₂ ℂ}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (e : X ≃ Y)
    {M₁ : X → Matrix n₁ n₁ ℂ} {M₂ : Y → Matrix n₂ n₂ ℂ}
    (hM : ∀ x, M₁ x = U * M₂ (e x) * Uᴴ) {t : ℝ}
    (hcomp : Matrix.IsCompatibleMeterChannel M₂ (Matrix.depolarizingMap n₂ t)) :
    Matrix.IsCompatibleMeterChannel M₁ (Matrix.depolarizingMap n₁ t) := by
  obtain ⟨J₂, hJ₂⟩ := (Matrix.isCompatibleMeterChannel_iff M₂ _).mp hcomp
  have hcard : Fintype.card n₁ = Fintype.card n₂ := Nat.cast_injective (R := ℂ) <| by
    simpa [hU2, hU1] using Matrix.trace_mul_comm U Uᴴ
  let J₁ : X → (Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) :=
    fun x ↦ Matrix.unitaryChannel U ∘ₗ J₂ (e x) ∘ₗ Matrix.unitaryChannel Uᴴ
  have hsum : ∑ x : X, J₁ x = Matrix.depolarizingMap n₁ t := by
    ext ρ i j; refine congrFun (congrFun ?_ i) j
    have htr : (Uᴴ * ρ * U).trace = ρ.trace := by rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    calc (∑ x : X, J₁ x) ρ
        = U * ((∑ x : X, J₂ (e x)) (Uᴴ * ρ * U)) * Uᴴ := by
          simp only [J₁, LinearMap.sum_apply, LinearMap.comp_apply, Matrix.unitaryChannel_apply,
            Matrix.conjTranspose_conjTranspose, ← Matrix.sum_mul, ← Matrix.mul_sum]
      _ = Matrix.depolarizingMap n₁ t ρ := by
          rw [Equiv.sum_comp e J₂, hJ₂.sum_eq]
          simp only [Matrix.depolarizingMap_apply, hcard, htr, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hU2,
            Matrix.one_mul]
          simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
  refine (Matrix.isCompatibleMeterChannel_iff M₁ _).mpr ⟨J₁,
    (Matrix.isJointInstrument_iff J₁ M₁ _).mpr ⟨(Matrix.isQuantumInstrument_iff J₁).mpr
      ⟨fun x ↦ (Matrix.IsCompletelyPositiveMap.unitaryChannel U).comp
        ((hJ₂.isQuantumInstrument.isCompletelyPositiveMap (e x)).comp
          (Matrix.IsCompletelyPositiveMap.unitaryChannel Uᴴ)),
        hsum ▸ Matrix.isTracePreservingMap_depolarizingMap n₁ t⟩,
      fun x ↦ by simp [J₁, Matrix.adjointMap_comp, hU1, hJ₂.adjointMap_one (e x), hM x],
      hsum⟩⟩

/-- Compatibility of `Matrix.uniformNoisyMeter Q s` and `Matrix.depolarizingMap n t` for an
arbitrary sharp meter `Q : X → Matrix n n ℂ` is equivalent to compatibility of the canonical pair
`(Matrix.uniformNoisyMeter (Matrix.stdProj d) s, Matrix.depolarizingMap (ZMod d) t)` where
`d = Fintype.card n`. -/
theorem isCompatibleMeterChannel_uniformNoisyMeter_depolarizingMap_iff_stdProj
    {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n] [NeZero (Fintype.card n)]
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (s t : ℝ) :
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s)
        (Matrix.depolarizingMap n t) ↔
      Matrix.IsCompatibleMeterChannel
        (Matrix.uniformNoisyMeter (Matrix.stdProj (Fintype.card n)) s)
        (Matrix.depolarizingMap (ZMod (Fintype.card n)) t) := by
  obtain ⟨e, U, hU1, hU2, hconj⟩ := exists_unitary_conj_eq_stdProj hQ
  have hQ_noisy : ∀ x, Matrix.uniformNoisyMeter Q s x =
      U * Matrix.uniformNoisyMeter (Matrix.stdProj (Fintype.card n)) s (e x) * Uᴴ := fun x ↦ by
    simp only [Matrix.uniformNoisyMeter_apply, Fintype.card_congr e, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2, hconj x]
  have hstd_noisy : ∀ z, Matrix.uniformNoisyMeter (Matrix.stdProj (Fintype.card n)) s z =
      Uᴴ * Matrix.uniformNoisyMeter Q s (e.symm z) * (Uᴴ)ᴴ := fun z ↦ by
    rw [Matrix.conjTranspose_conjTranspose, hQ_noisy (e.symm z), Equiv.apply_symm_apply]
    simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]; simp only [Matrix.mul_assoc, hU1,
      Matrix.mul_one]
  exact ⟨fun h ↦ isCompatibleMeterChannel_depolarizingMap_of_conj
      (by simpa using hU2) (by simpa using hU1) e.symm hstd_noisy h,
    fun h ↦ isCompatibleMeterChannel_depolarizingMap_of_conj hU1 hU2 e hQ_noisy h⟩

/-- **Weyl symmetrization trick**: whenever
`Matrix.uniformNoisyMeter (Matrix.stdProj d) s` and `Matrix.depolarizingMap (ZMod d) t` are
compatible, there exists a Weyl–Heisenberg covariant joint quantum instrument for them. -/
theorem exists_weylCovariant_jointInstrument (d : ℕ) [NeZero d] (s t : ℝ)
    (hcomp : Matrix.IsCompatibleMeterChannel
      (Matrix.uniformNoisyMeter (Matrix.stdProj d) s) (Matrix.depolarizingMap (ZMod d) t)) :
    ∃ J, Matrix.IsJointInstrument J (Matrix.uniformNoisyMeter (Matrix.stdProj d) s)
      (Matrix.depolarizingMap (ZMod d) t) ∧ Matrix.IsWeylCovariantInstrument d J := by
  obtain ⟨J', hJ'⟩ := (Matrix.isCompatibleMeterChannel_iff _ _).mp hcomp
  have hM : ∀ x y z : ZMod d,
      Matrix.weylHeisenberg x y * Matrix.uniformNoisyMeter (Matrix.stdProj d) s z *
          (Matrix.weylHeisenberg x y)ᴴ =
        Matrix.uniformNoisyMeter (Matrix.stdProj d) s (x + z) := fun x y z ↦ by
    simp only [Matrix.uniformNoisyMeter_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.weylHeisenberg_mul_conjTranspose_self,
      Matrix.weylHeisenberg_conj_stdProj]
  have hΦ : ∀ (x y : ZMod d) (ρ : Matrix (ZMod d) (ZMod d) ℂ),
      Matrix.weylHeisenberg x y * Matrix.depolarizingMap (ZMod d) t ρ *
          (Matrix.weylHeisenberg x y)ᴴ =
        Matrix.depolarizingMap (ZMod d) t
          (Matrix.weylHeisenberg x y * ρ * (Matrix.weylHeisenberg x y)ᴴ) := fun x y ρ ↦ by
    have htr : (Matrix.weylHeisenberg x y * ρ * (Matrix.weylHeisenberg x y)ᴴ).trace = ρ.trace := by
      rw [Matrix.trace_mul_cycle, Matrix.weylHeisenberg_conjTranspose_mul_self, Matrix.one_mul]
    simp only [Matrix.depolarizingMap_apply, htr, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.weylHeisenberg_mul_conjTranspose_self]
  obtain ⟨h1, h2, h3, h4⟩ := Matrix.isJointInstrument_weylSymmetrizeInstrument
    hJ'.isQuantumInstrument hJ'.adjointMap_one hJ'.sum_eq hM hΦ
  exact ⟨Matrix.weylSymmetrizeInstrument d J',
    (Matrix.isJointInstrument_iff _ _ _).mpr ⟨h1, h3, h4⟩, h2⟩

end UnitaryAndSymmetrization

/-! ### 2. Operator-Valued Measure Equations (★) -/

section MeasureEquations

/-- The Section 5 operator-valued measure conditions `(★)`:
`S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ` is positive semidefinite and reproduces the standard
meter marginals `s δ_{z,0} + (1 - s)/d` and Fourier Weyl-weights `t δ_{x,0} δ_{z,0} + (1 - t)/d^2`.
-/
def SatisfiesMeasureEquations (d : ℕ) [NeZero d] (s t : ℝ)
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) : Prop :=
  (∀ x : ZMod d, (S x).PosSemidef) ∧
    (∀ z : ZMod d, (Matrix.stdProj d z * ∑ x : ZMod d, S x).trace =
      (((if z = 0 then s else 0) + (1 - s) / (d : ℝ) : ℝ) : ℂ)) ∧
    (∀ x z : ZMod d, (Matrix.fourierProj d z * S x).trace =
      (((if (x, z) = (0, 0) then t else 0) + (1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ))

/-- Definitional expansion of `SatisfiesMeasureEquations`. -/
theorem satisfiesMeasureEquations_def (d : ℕ) [NeZero d] (s t : ℝ)
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) :
    SatisfiesMeasureEquations d s t S =
      ((∀ x : ZMod d, (S x).PosSemidef) ∧
        (∀ z : ZMod d, (Matrix.stdProj d z * ∑ x : ZMod d, S x).trace =
          (((if z = 0 then s else 0) + (1 - s) / (d : ℝ) : ℝ) : ℂ)) ∧
        (∀ x z : ZMod d, (Matrix.fourierProj d z * S x).trace =
          (((if (x, z) = (0, 0) then t else 0) + (1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ))) := by rfl

/-- Characterization of `SatisfiesMeasureEquations`. -/
theorem satisfiesMeasureEquations_iff (d : ℕ) [NeZero d] (s t : ℝ)
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) :
    SatisfiesMeasureEquations d s t S ↔
      (∀ x : ZMod d, (S x).PosSemidef) ∧
        (∀ z : ZMod d, (Matrix.stdProj d z * ∑ x : ZMod d, S x).trace =
          (((if z = 0 then s else 0) + (1 - s) / (d : ℝ) : ℝ) : ℂ)) ∧
        (∀ x z : ZMod d, (Matrix.fourierProj d z * S x).trace =
          (((if (x, z) = (0, 0) then t else 0) + (1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ)) := by rfl

private lemma trace_fourierProj_mul_eq_re {d : ℕ} [NeZero d]
    {A : Matrix (ZMod d) (ZMod d) ℂ} (hA : A.PosSemidef) (z : ZMod d) :
    ((Complex.re (Matrix.fourierProj d z * A).trace : ℝ) : ℂ) =
      (Matrix.fourierProj d z * A).trace := by
  have hnonneg : (0 : ℂ) ≤ (Matrix.fourierProj d z * A).trace := by
    rw [Matrix.fourierProj_def, Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.stdProj_eq_single,
      Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul]
    exact (hA.mul_mul_conjTranspose_same (Matrix.fourierMatrix d)).diag_nonneg
  exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp hnonneg).2)

private lemma sum_trace_eq_one_of_stdProj_eq {d : ℕ} [NeZero d] {s : ℝ}
    {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (hQ : ∀ z : ZMod d, (Matrix.stdProj d z * ∑ x : ZMod d, S x).trace =
      (((if z = 0 then s else 0) + (1 - s) / (d : ℝ) : ℝ) : ℂ)) :
    ∑ x : ZMod d, (S x).trace = 1 := by
  have hL : ∑ z : ZMod d, (Matrix.stdProj d z * ∑ x : ZMod d, S x).trace =
      ∑ x : ZMod d, (S x).trace := by
    rw [← Matrix.trace_sum, ← Matrix.sum_mul,
      (Matrix.isSharpPOVM_stdProj d).isPOVM.sum_eq_one, Matrix.one_mul, Matrix.trace_sum]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hR : ∑ z : ZMod d, (((if z = 0 then s else 0) + (1 - s) / (d : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]; norm_cast
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
      ZMod.card d, nsmul_eq_mul]; simp only [Finset.mem_univ, ↓reduceIte]; field_simp [hd]; ring
  exact hL.symm.trans ((Finset.sum_congr rfl fun z _ ↦ hQ z).trans hR)

private lemma uniformNoisyMeter_stdProj_eq_sum {d : ℕ} [NeZero d] (s : ℝ) (z : ZMod d) :
    Matrix.uniformNoisyMeter (Matrix.stdProj d) s z =
      ∑ u : ZMod d,
        (((if z - u = 0 then s else 0) + (1 - s) / (d : ℝ) : ℝ) : ℂ) • Matrix.stdProj d u := by
  rw [Matrix.uniformNoisyMeter_apply, ZMod.card d,
    ← (Matrix.isSharpPOVM_stdProj d).isPOVM.sum_eq_one]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hL : (s : ℂ) * Matrix.stdProj d z i j =
      ∑ u : ZMod d, (if z - u = 0 then (s : ℂ) else 0) * Matrix.stdProj d u i j := by
    rw [Finset.sum_eq_single z _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · simp
    · exact fun u _ hu ↦ by simp [sub_ne_zero.mpr hu.symm]
  rw [Finset.mul_sum, hL, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hzu : z - u = 0 <;> simp only [hzu, ↓reduceIte] <;> push_cast <;> ring

/-- A Weyl-covariant instrument `Matrix.weylCovariantInstrumentOfMeasure d S` is a joint
instrument for `(Matrix.uniformNoisyMeter (Matrix.stdProj d) s, Matrix.depolarizingMap (ZMod d) t)`
if and only if `S` satisfies the vector-measure equations `(★)`. -/
theorem isJointInstrument_weylCovariantInstrumentOfMeasure_iff (d : ℕ) [NeZero d]
    (s t : ℝ) (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix.IsJointInstrument (Matrix.weylCovariantInstrumentOfMeasure d S)
        (Matrix.uniformNoisyMeter (Matrix.stdProj d) s) (Matrix.depolarizingMap (ZMod d) t) ↔
      SatisfiesMeasureEquations d s t S := by
  constructor
  · intro hJ
    obtain ⟨S', hS'_psd, _, hSeq⟩ := (Matrix.isWeylCovariantInstrument_iff_exists_measure _).mp
      ⟨hJ.isQuantumInstrument,
        Matrix.isWeylCovariantInstrument_weylCovariantInstrumentOfMeasure d S⟩
    have hS : ∀ x : ZMod d, (S x).PosSemidef :=
      fun x ↦ Matrix.eq_of_weylCovariantInstrumentOfMeasure_eq hSeq ▸ hS'_psd x
    refine (satisfiesMeasureEquations_iff d s t S).mpr ⟨hS, fun z ↦ ?_, fun x z ↦ ?_⟩
    · have htr := hJ.adjointMap_one z
      rw [Matrix.weylCovariantInstrumentOfMeasure_adjointMap_one,
        uniformNoisyMeter_stdProj_eq_sum] at htr
      have hent := congr_fun₂ htr 0 0
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hent
      have hsum0 : ∀ f : ZMod d → ℂ, (∑ u : ZMod d, f u * Matrix.stdProj d u 0 0) = f 0 :=
        fun f ↦ by
          rw [Finset.sum_eq_single 0 _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · simp [Matrix.stdProj_apply]
          · exact fun u _ hu ↦ by simp [Matrix.stdProj_apply, hu]
      rwa [hsum0, hsum0, sub_zero] at hent
    · have hch := hJ.sum_eq
      rw [Matrix.weylCovariantInstrumentOfMeasure_sum_eq_weylCovariantChannel hS,
        Matrix.depolarizingMap_eq_weylCovariantChannel] at hch
      rw [← trace_fourierProj_mul_eq_re (hS x) z,
        congr_fun (Matrix.weylCovariantChannel_injective d hch) (x, z)]
  · intro hS; rcases (satisfiesMeasureEquations_iff d s t S).mp hS with ⟨hpsd, hQ, hP⟩
    refine (Matrix.isJointInstrument_iff _ _ _).mpr
      ⟨Matrix.isQuantumInstrument_weylCovariantInstrumentOfMeasure_of hpsd
        (sum_trace_eq_one_of_stdProj_eq hQ), fun z ↦ ?_, ?_⟩
    · rw [Matrix.weylCovariantInstrumentOfMeasure_adjointMap_one,
        uniformNoisyMeter_stdProj_eq_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hQ (z - u)]
    · rw [Matrix.weylCovariantInstrumentOfMeasure_sum_eq_weylCovariantChannel hpsd,
        Matrix.depolarizingMap_eq_weylCovariantChannel]
      congr 1; funext ⟨x, z⟩
      have hre := congrArg Complex.re (hP x z); rwa [Complex.ofReal_re] at hre

/-- Compatibility of `Matrix.uniformNoisyMeter (Matrix.stdProj d) s` and
`Matrix.depolarizingMap (ZMod d) t` is equivalent to existence of a matrix family `S` satisfying
`(★)`. -/
theorem isCompatibleMeterChannel_stdProj_iff_exists_measure (d : ℕ) [NeZero d] (s t : ℝ) :
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter (Matrix.stdProj d) s)
        (Matrix.depolarizingMap (ZMod d) t) ↔
      ∃ S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ, SatisfiesMeasureEquations d s t S := by
  constructor
  · intro hcomp; obtain ⟨J, hJ, hcov⟩ := exists_weylCovariant_jointInstrument d s t hcomp
    obtain ⟨S, _, _, rfl⟩ :=
      (Matrix.isWeylCovariantInstrument_iff_exists_measure J).mp ⟨hJ.isQuantumInstrument, hcov⟩
    exact ⟨S, (isJointInstrument_weylCovariantInstrumentOfMeasure_iff d s t S).mp hJ⟩
  · rintro ⟨S, hS⟩; exact (Matrix.isCompatibleMeterChannel_iff _ _).mpr
      ⟨Matrix.weylCovariantInstrumentOfMeasure d S,
        (isJointInstrument_weylCovariantInstrumentOfMeasure_iff d s t S).mpr hS⟩

end MeasureEquations

/-! ### 3. Fourier-Slice Norm Bounds and Necessity -/

section NecessityBounds

private lemma card_sub_one_ne_zero {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) - 1 ≠ 0 :=
  sub_ne_zero.mpr <| by exact_mod_cast (by omega : d ≠ 1)

private lemma sqrt_conj_mul_sqrt {d : ℕ} [NeZero d] {A : Matrix (ZMod d) (ZMod d) ℂ}
    (hA : A.PosSemidef) : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

private def sliceVec {d : ℕ} [NeZero d] (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ)
    (x u : ZMod d) : EuclideanSpace ℂ (ZMod d) :=
  WithLp.toLp 2 (fun k ↦ (CFC.sqrt (S x) * (Matrix.fourierMatrix d)ᴴ) k u)

private lemma inner_sliceVec {d : ℕ} [NeZero d] {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (hpsd : ∀ x, (S x).PosSemidef) (x u v : ZMod d) :
    ⟪sliceVec S x u, sliceVec S x v⟫_ℂ =
      (Matrix.fourierMatrix d * S x * (Matrix.fourierMatrix d)ᴴ) u v := by
  let B := CFC.sqrt (S x)
  simp only [sliceVec, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  have hconj : ∀ k, star ((B * (Matrix.fourierMatrix d)ᴴ) k u) =
      (Matrix.fourierMatrix d * Bᴴ) u k := fun k ↦ by
    change (B * (Matrix.fourierMatrix d)ᴴ)ᴴ u k = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc ∑ k : ZMod d, (B * (Matrix.fourierMatrix d)ᴴ) k v *
        star ((B * (Matrix.fourierMatrix d)ᴴ) k u)
      = ∑ k : ZMod d, (Matrix.fourierMatrix d * Bᴴ) u k * (B * (Matrix.fourierMatrix d)ᴴ) k v :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hconj k, mul_comm]
    _ = (Matrix.fourierMatrix d * S x * (Matrix.fourierMatrix d)ᴴ) u v := by
        rw [← Matrix.mul_apply]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Bᴴ B, sqrt_conj_mul_sqrt (hpsd x)]

private lemma norm_sq_sliceVec {d : ℕ} [NeZero d] {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (hpsd : ∀ x, (S x).PosSemidef) (x u : ZMod d) :
    ‖sliceVec S x u‖ ^ 2 = Complex.re (Matrix.fourierProj d u * S x).trace := by
  have hself : ((‖sliceVec S x u‖ ^ 2 : ℝ) : ℂ) = ⟪sliceVec S x u, sliceVec S x u⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have htr : (Matrix.fourierMatrix d * S x * (Matrix.fourierMatrix d)ᴴ) u u =
      (Matrix.fourierProj d u * S x).trace := by
    rw [Matrix.fourierProj_def, Matrix.mul_assoc ((Matrix.fourierMatrix d)ᴴ),
      Matrix.trace_mul_cycle, Matrix.stdProj_eq_single, Matrix.trace_mul_comm,
      Matrix.mul_assoc (Matrix.single u u 1), Matrix.trace_single_mul, one_smul,
      ← Matrix.mul_assoc]
  rw [← Complex.ofReal_re (‖sliceVec S x u‖ ^ 2), hself, inner_sliceVec hpsd, htr]

private lemma norm_sliceVec_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d) {s t : ℝ}
    (hm : m₂ d ≤ t) (ht : t ≤ 1) {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (hS : SatisfiesMeasureEquations d s t S) (x u : ZMod d) :
    ‖sliceVec S x u‖ =
      (if x = 0 ∧ u = 0 then paramA 2 d t else 0) + (1 / (d : ℝ)) * paramB t := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hm' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ t := by simpa [m₂_def] using hm
  have hrad := (radicands_nonneg (by decide : 1 ≤ 2) hd hm' ht).1
  have hsq : ‖sliceVec S x u‖ ^ 2 =
      ((if x = 0 ∧ u = 0 then paramA 2 d t else 0) + (1 / (d : ℝ)) * paramB t) ^ 2 := by
    rw [norm_sq_sliceVec hS.1 x u, hS.2.2 x u, Complex.ofReal_re]
    by_cases hxu : x = 0 ∧ u = 0
    · rcases hxu with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
      have hsum := paramA_add_inv_sqrt_mul_paramB_eq 2 d t
      rw [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq hd_pos.le] at hsum
      rw [hsum, div_pow, Real.sq_sqrt hrad]; field_simp [hd_pos.ne']; ring
    · have hpair : (x, u) ≠ (0, 0) := fun h ↦ hxu ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simp only [hxu, hpair, ↓reduceIte, zero_add, mul_pow, paramB_sq ht]; ring
  have hrhs : 0 ≤ (if x = 0 ∧ u = 0 then paramA 2 d t else 0) + (1 / (d : ℝ)) * paramB t := by
    by_cases hxu : x = 0 ∧ u = 0
    · simp only [hxu]; have h0 := paramA_add_inv_sqrt_mul_paramB_nonneg 2 d t
      rwa [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring,
        Real.sqrt_sq (Nat.cast_nonneg d)] at h0
    · simp only [hxu, ↓reduceIte, zero_add]; exact mul_nonneg (by positivity) (paramB_nonneg t)
  exact (sq_eq_sq₀ (norm_nonneg _) hrhs).mp hsq

private lemma sum_norm_sliceVec_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d) {s t : ℝ}
    (hm : m₂ d ≤ t) (ht : t ≤ 1) {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (hS : SatisfiesMeasureEquations d s t S) (x : ZMod d) :
    ∑ u : ZMod d, ‖sliceVec S x u‖ = (if x = 0 then paramA 2 d t else 0) + paramB t := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  simp_rw [norm_sliceVec_eq hd hm ht hS x, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card d, nsmul_eq_mul]
  rw [show (d : ℝ) * ((1 / (d : ℝ)) * paramB t) = paramB t by field_simp [hd_pos.ne']]
  by_cases hx : x = 0 <;> simp [hx]

private lemma sum_sq_add_paramB_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d) {t : ℝ}
    (hm : m₂ d ≤ t) (ht : t ≤ 1) :
    ∑ x : ZMod d, ((if x = 0 then paramA 2 d t else 0) + paramB t) ^ 2 =
      ((d : ℝ) - 1) * sMax d t + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod d))]; simp only [↓reduceIte]
  have hcon : ∀ x ∈ Finset.univ.erase (0 : ZMod d),
      ((if x = 0 then paramA 2 d t else 0) + paramB t) ^ 2 = paramB t ^ 2 :=
    fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
  rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card d, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
    sMax_eq_div_add_sq hd hm ht]
  field_simp [card_sub_one_ne_zero hd]; ring

private lemma sum_sliceVec_eq {d : ℕ} [NeZero d] (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ)
    (x : ZMod d) :
    ∑ u : ZMod d, sliceVec S x u =
      (Real.sqrt (d : ℝ) : ℂ) • WithLp.toLp 2 (fun k ↦ CFC.sqrt (S x) k 0) := by
  ext k
  have hsum_k : ∀ s : Finset (ZMod d),
      (∑ u ∈ s, sliceVec S x u) k = ∑ u ∈ s, sliceVec S x u k := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum_k Finset.univ, PiLp.smul_apply, smul_eq_mul]
  have hsqrt : (Real.sqrt (d : ℝ) : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  calc ∑ u : ZMod d, sliceVec S x u k
      = (Real.sqrt (d : ℝ) : ℂ) * ∑ u : ZMod d,
          (CFC.sqrt (S x) * (Matrix.fourierMatrix d)ᴴ) k u * Matrix.fourierMatrix d u 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.fourierMatrix_apply, mul_zero, WeylHeisenberg.rootOfUnity_zero, mul_one,
          mul_left_comm, hsqrt, mul_one]; rfl
    _ = (Real.sqrt (d : ℝ) : ℂ) * CFC.sqrt (S x) k 0 := by
        rw [← Matrix.mul_apply, Matrix.mul_assoc,
          Matrix.fourierMatrix_conjTranspose_mul_self, Matrix.mul_one]

private lemma sum_norm_sq_sum_sliceVec {d : ℕ} [NeZero d] {s t : ℝ}
    {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ} (hS : SatisfiesMeasureEquations d s t S) :
    ∑ x : ZMod d, ‖∑ u : ZMod d, sliceVec S x u‖ ^ 2 = ((d : ℝ) - 1) * s + 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hx : ∀ x : ZMod d,
      ‖∑ u : ZMod d, sliceVec S x u‖ ^ 2 = (d : ℝ) * Complex.re (S x 0 0) := fun x ↦ by
    rw [sum_sliceVec_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.norm_sq_eq]
    congr 1; let B := CFC.sqrt (S x)
    have hS00 : S x 0 0 = ((∑ k : ZMod d, ‖B k 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [← sqrt_conj_mul_sqrt (hS.1 x), Matrix.mul_apply]; push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.conjTranspose_apply, mul_comm, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hS00, Complex.ofReal_re]
  simp_rw [hx, ← Finset.mul_sum, ← Complex.re_sum]
  have htr0 : (∑ x : ZMod d, S x) 0 0 = (Matrix.stdProj d 0 * ∑ x : ZMod d, S x).trace := by
    rw [Matrix.stdProj_eq_single, Matrix.trace_single_mul, one_smul]
  rw [← Matrix.sum_apply, htr0, hS.2.1 0, ite_eq_left_iff.mpr (by simp), Complex.ofReal_re]
  field_simp [hd_ne]; ring

/-- **Section 5 necessity bounds**: any solution `S` to `(★)` for `2 ≤ d` and `m₂ d ≤ t ≤ 1`
satisfies `sMin d t ≤ s ∧ s ≤ sMax d t`. -/
theorem sMin_le_and_le_sMax_of_satisfiesMeasureEquations (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {s t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (hS : SatisfiesMeasureEquations d s t S) :
    sMin d t ≤ s ∧ s ≤ sMax d t := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd_pos : (0 : ℝ) < d := by linarith
  have hnorm := norm_sliceVec_eq hd hm ht hS; have hs_sum := sum_norm_sq_sum_sliceVec hS
  have hupp : s ≤ sMax d t := by
    have hle : ∑ x : ZMod d, ‖∑ u : ZMod d, sliceVec S x u‖ ^ 2 ≤
        ∑ x : ZMod d, ((if x = 0 then paramA 2 d t else 0) + paramB t) ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ by
        rw [← sum_norm_sliceVec_eq hd hm ht hS x]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    rw [hs_sum, sum_sq_add_paramB_eq hd hm ht] at hle
    exact le_of_mul_le_mul_left (by linarith) hd1_pos
  refine ⟨?_, hupp⟩
  by_cases hcase : d = 2 ∨ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ t
  · have hth : tThresh d t = t := hcase.elim (fun h ↦ h ▸ tThresh_of_two t) tThresh_of_ge
    have h0_le : (paramA 2 d t + (1 / (d : ℝ)) * paramB t -
        ((d : ℝ) - 1) / (d : ℝ) * paramB t) ^ 2 ≤ ‖∑ u : ZMod d, sliceVec S 0 u‖ ^ 2 := by
      have h00 : ‖sliceVec S 0 0‖ = paramA 2 d t + (1 / (d : ℝ)) * paramB t := by
        simpa using hnorm 0 0
      rcases hcase with rfl | hge
      · have h01 : ‖sliceVec S 0 1‖ = (1 / 2 : ℝ) * paramB t := by
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simpa [h10] using hnorm 0 1
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (by
          simpa [sub_neg_eq_add] using abs_norm_sub_norm_le (sliceVec S 0 0) (-sliceVec S 0 1)) 2
        have hsum2 : ∑ u : ZMod 2, sliceVec S 0 u = sliceVec S 0 0 + sliceVec S 0 1 :=
          Fin.sum_univ_two (sliceVec S 0)
        rw [sq_abs, h00, h01] at hsq; rw [hsum2]; norm_num at hsq ⊢; linarith
      · have hcmp : ((d : ℝ) - 1) / (d : ℝ) * paramB t ≤
            paramA 2 d t + (1 / (d : ℝ)) * paramB t := by
          have hsum_a := paramA_add_inv_sqrt_mul_paramB_eq 2 d t
          rw [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq hd_pos.le] at hsum_a
          rw [hsum_a, paramB_def]
          have hle : ((d : ℝ) - 1) * Real.sqrt (1 - t) ≤ Real.sqrt (t * ((d : ℝ) ^ 2 - 1) + 1) :=
            Real.le_sqrt_of_sq_le <| by
              rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht)]
              have hdiff : t * ((d : ℝ) ^ 2 - 1) + 1 - ((d : ℝ) - 1) ^ 2 * (1 - t) =
                  (d : ℝ) * (2 * ((d : ℝ) - 1) * t - ((d : ℝ) - 2)) := by ring
              have hpos : 0 ≤ 2 * ((d : ℝ) - 1) * t - ((d : ℝ) - 2) := by
                have := mul_le_mul_of_nonneg_left hge (by linarith : 0 ≤ 2 * ((d : ℝ) - 1))
                rw [mul_div_cancel₀ _ (by linarith)] at this; linarith
              nlinarith
          exact (div_le_div_of_nonneg_right hle hd_pos.le).trans_eq' (by ring)
        let w : EuclideanSpace ℂ (ZMod d) := ∑ u ∈ Finset.univ.erase (0 : ZMod d), sliceVec S 0 u
        have hw_le : ‖w‖ ≤ ((d : ℝ) - 1) / (d : ℝ) * paramB t := by
          have htri := norm_sum_le (Finset.univ.erase (0 : ZMod d)) (sliceVec S 0)
          have hcon : ∀ u ∈ Finset.univ.erase (0 : ZMod d),
              ‖sliceVec S 0 u‖ = (1 / (d : ℝ)) * paramB t := fun u hu ↦ by
            simp [hnorm 0 u, (Finset.mem_erase.mp hu).1]
          rwa [Finset.sum_congr rfl hcon, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card d,
            nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc, mul_one_div] at htri
        have hrev : ‖sliceVec S 0 0‖ - ‖w‖ ≤ ‖sliceVec S 0 0 + w‖ := by
          simpa [sub_neg_eq_add] using norm_sub_norm_le (sliceVec S 0 0) (-w)
        rw [← Finset.add_sum_erase Finset.univ (sliceVec S 0) (Finset.mem_univ (0 : ZMod d))]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hcmp) (by linarith) 2
    have hsingle : ‖∑ u : ZMod d, sliceVec S 0 u‖ ^ 2 ≤
        ∑ x : ZMod d, ‖∑ u : ZMod d, sliceVec S x u‖ ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖∑ u : ZMod d, sliceVec S x u‖)
        (Finset.mem_univ (0 : ZMod d))
    rw [hs_sum] at hsingle; rw [sMin_eq_div_sub_sq hd hm ht hth]
    have hdiv := mul_le_mul_of_nonneg_left (by linarith :
      (paramA 2 d t + 1 / (d : ℝ) * paramB t - ((d : ℝ) - 1) / (d : ℝ) * paramB t) ^ 2 - 1 ≤
        ((d : ℝ) - 1) * s) (by positivity : 0 ≤ 1 / ((d : ℝ) - 1))
    rwa [show 1 / ((d : ℝ) - 1) * (((d : ℝ) - 1) * s) = s by field_simp [hd1_pos.ne']] at hdiv
  · push Not at hcase; rw [sMin_of_le (by omega) hcase.2.le, m₁_def]
    have h00 : (0 : ℝ) ≤ Complex.re ((∑ x : ZMod d, S x) 0 0) :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_sum _ fun x _ ↦ hS.1 x).diag_nonneg
        (i := (0 : ZMod d)))).1
    have htr0 : (∑ x : ZMod d, S x) 0 0 = (Matrix.stdProj d 0 * ∑ x : ZMod d, S x).trace := by
      rw [Matrix.stdProj_eq_single, Matrix.trace_single_mul, one_smul]
    rw [htr0, hS.2.1 0, ite_eq_left_iff.mpr (by simp), Complex.ofReal_re] at h00
    have hmul : 0 ≤ (d : ℝ) * s + (1 - s) := by
      have := mul_nonneg hd_pos.le h00; field_simp [hd_pos.ne'] at this; linarith
    have hmul' : -1 ≤ ((d : ℝ) - 1) * s := by linarith
    calc -(1 / ((d : ℝ) - 1)) = (-1) / ((d : ℝ) - 1) := by ring
      _ ≤ (((d : ℝ) - 1) * s) / ((d : ℝ) - 1) := div_le_div_of_nonneg_right hmul' hd1_pos.le
      _ = s := by field_simp [hd1_pos.ne']

end NecessityBounds

/-! ### 4. Optimal Boundary Vector Measures, Sufficiency, and Uniqueness at `sMax` -/

section OptimalMeasuresAndSufficiency

private def stdVec (d : ℕ) [NeZero d] (z : ZMod d) : EuclideanSpace ℂ (ZMod d) :=
  EuclideanSpace.basisFun (ZMod d) ℂ z

private def fourierVec (d : ℕ) [NeZero d] (z : ZMod d) : EuclideanSpace ℂ (ZMod d) :=
  WithLp.toLp 2 ((Matrix.fourierMatrix d)ᴴ *ᵥ ⇑(stdVec d z))

private lemma stdVec_apply (d : ℕ) [NeZero d] (z i : ZMod d) :
    stdVec d z i = if i = z then 1 else 0 := by
  simp [stdVec, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private lemma fourierVec_apply (d : ℕ) [NeZero d] (z i : ZMod d) :
    fourierVec d z i = (Matrix.fourierMatrix d)ᴴ i z := by
  change ((Matrix.fourierMatrix d)ᴴ *ᵥ ⇑(stdVec d z)) i = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · simp [stdVec_apply]
  · intro j _ hj; simp [stdVec_apply, hj]

private lemma stdProj_eq_ketBraProj (d : ℕ) [NeZero d] (z : ZMod d) :
    Matrix.stdProj d z = Matrix.ketBraProj (stdVec d z) := Matrix.stdProj_def d z

private lemma fourierProj_eq_ketBraProj (d : ℕ) [NeZero d] (z : ZMod d) :
    Matrix.fourierProj d z = Matrix.ketBraProj (fourierVec d z) := by
  rw [Matrix.fourierProj_def, stdProj_eq_ketBraProj]
  nth_rw 2 [← Matrix.conjTranspose_conjTranspose (Matrix.fourierMatrix d)]
  rw [Matrix.conj_ketBraProj]; rfl

private lemma inner_fourierVec_stdVec (d : ℕ) [NeZero d] (z w : ZMod d) :
    ⟪fourierVec d z, stdVec d w⟫_ℂ =
      ((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-z * w) := by
  have hsum : ⟪fourierVec d z, stdVec d w⟫_ℂ = star (fourierVec d z w) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, stdVec_apply]
  rw [hsum, fourierVec_apply, Matrix.conjTranspose_apply, star_star, Matrix.fourierMatrix_apply]

private lemma inner_stdVec_fourierVec (d : ℕ) [NeZero d] (w z : ZMod d) :
    ⟪stdVec d w, fourierVec d z⟫_ℂ =
      ((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (z * w) := by
  rw [← inner_conj_symm, inner_fourierVec_stdVec, starRingEnd_apply, star_mul',
    WeylHeisenberg.rootOfUnity_star, neg_mul, neg_neg]
  congr 1; rw [← Complex.ofReal_inv, RCLike.star_def, Complex.conj_ofReal]

private lemma inner_fourierVec_fourierVec (d : ℕ) [NeZero d] (z y : ZMod d) :
    ⟪fourierVec d z, fourierVec d y⟫_ℂ = if z = y then 1 else 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, fourierVec_apply]
  have hcon : ∀ k : ZMod d,
      (Matrix.fourierMatrix d)ᴴ k y * star ((Matrix.fourierMatrix d)ᴴ k z) =
        Matrix.fourierMatrix d z k * (Matrix.fourierMatrix d)ᴴ k y := fun k ↦ by
    rw [mul_comm]; congr 1; rw [Matrix.conjTranspose_apply, star_star]
  rw [Finset.sum_congr rfl fun k _ ↦ hcon k, ← Matrix.mul_apply,
    Matrix.fourierMatrix_mul_conjTranspose_self, Matrix.one_apply]

private lemma inner_stdVec_stdVec (d : ℕ) [NeZero d] (z w : ZMod d) :
    ⟪stdVec d z, stdVec d w⟫_ℂ = if z = w then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (ZMod d) ℂ).orthonormal z w

private lemma inv_sqrt_mul_inv_sqrt_real (d : ℕ) :
    ((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ) = ((d : ℝ)⁻¹ : ℂ) := by
  exact_mod_cast (by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)] :
    (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹)

private lemma inv_sqrt_mul_sqrt_complex (d : ℕ) [NeZero d] :
    ((Real.sqrt d : ℝ)⁻¹ : ℂ) * (Real.sqrt d : ℂ) = 1 := by
  exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'

private lemma inv_sqrt_mul_two_div_sqrt_complex (d : ℕ) :
    ((Real.sqrt d : ℝ)⁻¹ : ℂ) * (2 / (Real.sqrt d : ℂ)) = 2 / (d : ℂ) := by
  simpa using congrArg Complex.ofReal (by
    rw [div_eq_mul_inv, mul_left_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]; ring :
    (Real.sqrt d)⁻¹ * (2 / Real.sqrt d) = 2 / (d : ℝ))

private lemma norm_sq_rootOfUnity_mul {d : ℕ} [NeZero d] (c : ℝ) (a : ZMod d) :
    ‖(c : ℂ) * WeylHeisenberg.rootOfUnity a‖ ^ 2 = c ^ 2 := by
  have hw2 : ‖WeylHeisenberg.rootOfUnity a‖ ^ 2 = 1 := by
    have hm : star (WeylHeisenberg.rootOfUnity a) * WeylHeisenberg.rootOfUnity a = 1 := by
      rw [WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add, neg_add_cancel,
        WeylHeisenberg.rootOfUnity_zero]
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hm
    simpa [← Complex.ofReal_pow] using congrArg Complex.re hm
  rw [norm_mul, mul_pow, hw2, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Optimal boundary vector measure `\tilde{S}^{(t)}` (Section 5, line 1426) on `ZMod d`
achieving `s = sMax d t`. -/
def tildeMeasureStd (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  let T : Matrix (ZMod d) (ZMod d) ℂ := (paramB t : ℂ) • 1 +
    ((if x = 0 then (d : ℝ) * paramA 2 d t else 0 : ℝ) : ℂ) • Matrix.fourierProj d 0
  ((d : ℝ)⁻¹ : ℂ) • (T * Matrix.stdProj d 0 * T)

/-- Definitional expansion of `tildeMeasureStd`. -/
theorem tildeMeasureStd_def (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) :
    tildeMeasureStd d t x =
      let T : Matrix (ZMod d) (ZMod d) ℂ :=
        (paramB t : ℂ) • 1 +
          ((if x = 0 then (d : ℝ) * paramA 2 d t else 0 : ℝ) : ℂ) • Matrix.fourierProj d 0
      ((d : ℝ)⁻¹ : ℂ) • (T * Matrix.stdProj d 0 * T) := by rfl

private lemma tildeMeasureStd_eq_ketBraProj (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) :
    tildeMeasureStd d t x =
      Matrix.ketBraProj (((Real.sqrt d : ℝ)⁻¹ : ℂ) • ((paramB t : ℂ) • stdVec d 0 +
        ((if x = 0 then Real.sqrt d * paramA 2 d t else 0 : ℝ) : ℂ) • fourierVec d 0)) := by
  let c : ℝ := if x = 0 then (d : ℝ) * paramA 2 d t else 0
  let T : Matrix (ZMod d) (ZMod d) ℂ := (paramB t : ℂ) • 1 + (c : ℂ) • Matrix.fourierProj d 0
  have hTH : Tᴴ = T := by simp [T, (Matrix.posSemidef_fourierProj d 0).isHermitian.eq]
  have hvec : WithLp.toLp 2 (T *ᵥ ⇑(stdVec d 0)) = (paramB t : ℂ) • stdVec d 0 +
      ((if x = 0 then Real.sqrt d * paramA 2 d t else 0 : ℝ) : ℂ) • fourierVec d 0 := by
    have hPmul : Matrix.fourierProj d 0 *ᵥ ⇑(stdVec d 0) =
        ((Real.sqrt d : ℝ)⁻¹ : ℂ) • ⇑(fourierVec d 0) := by
      rw [fourierProj_eq_ketBraProj, Matrix.ketBraProj_mulVec, inner_fourierVec_stdVec,
        neg_zero, zero_mul, WeylHeisenberg.rootOfUnity_zero, mul_one]
    ext i; simp only [T, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hPmul,
      PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    by_cases hx : x = 0
    · subst hx; simp only [↓reduceIte]
      have hd_sq : ((d : ℝ) : ℂ) * (paramA 2 d t : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ) =
          ((Real.sqrt d : ℝ) : ℂ) * (paramA 2 d t : ℂ) := by
        have hpos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
        exact_mod_cast (by
          calc (d : ℝ) * paramA 2 d t * (Real.sqrt d)⁻¹
              = Real.sqrt d * Real.sqrt d * paramA 2 d t * (Real.sqrt d)⁻¹ := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
            _ = Real.sqrt d * paramA 2 d t := by field_simp [hpos.ne'] :
          (d : ℝ) * paramA 2 d t * (Real.sqrt d)⁻¹ = Real.sqrt d * paramA 2 d t)
      push_cast; linear_combination (fourierVec d 0).ofLp i * hd_sq
    · simp [hx]
  rw [tildeMeasureStd_def]; change ((d : ℝ)⁻¹ : ℂ) • (T * Matrix.stdProj d 0 * T) = _
  conv_lhs => rhs; rhs; rw [← hTH]
  rw [stdProj_eq_ketBraProj, Matrix.conj_ketBraProj, hvec, Matrix.ketBraProj_smul,
    show (‖((Real.sqrt d : ℝ)⁻¹ : ℂ)‖ : ℂ) ^ 2 = ((d : ℝ)⁻¹ : ℂ) by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Complex.ofReal_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv, Complex.ofReal_natCast]]

/-- `tildeMeasureStd d t` satisfies `(★)` at `s = sMax d t` whenever `2 ≤ d` and `m₂ d ≤ t ≤ 1`.
-/
theorem satisfiesMeasureEquations_tildeMeasureStd (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) :
    SatisfiesMeasureEquations d (sMax d t) t (tildeMeasureStd d t) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d); have hd_ne : (d : ℝ) ≠ 0 :=
    hd_pos.ne'
  have hm' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ t := by simpa [m₂_def] using hm
  have hrad := (radicands_nonneg (by decide : 1 ≤ 2) hd hm' ht).1
  have hsd := inv_sqrt_mul_sqrt_complex d; have hss := inv_sqrt_mul_inv_sqrt_real d
  let v : ZMod d → EuclideanSpace ℂ (ZMod d) := fun x ↦
    ((Real.sqrt d : ℝ)⁻¹ : ℂ) • ((paramB t : ℂ) • stdVec d 0 +
      ((if x = 0 then Real.sqrt d * paramA 2 d t else 0 : ℝ) : ℂ) • fourierVec d 0)
  have hv_eq : ∀ x, tildeMeasureStd d t x = Matrix.ketBraProj (v x) :=
    tildeMeasureStd_eq_ketBraProj d t
  refine (satisfiesMeasureEquations_iff d (sMax d t) t (tildeMeasureStd d t)).mpr
    ⟨fun x ↦ (hv_eq x) ▸ Matrix.posSemidef_ketBraProj (v x), fun z ↦ ?_, fun x z ↦ ?_⟩
  · rw [Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ x : ZMod d, (Matrix.stdProj d z * tildeMeasureStd d t x).trace =
        (((Real.sqrt d : ℝ)⁻¹ * ((if z = 0 then paramB t else 0) +
          (if x = 0 then paramA 2 d t else 0))) ^ 2 : ℝ) := fun x ↦ by
      rw [stdProj_eq_ketBraProj, hv_eq x, Matrix.trace_ketBraProj_mul_ketBraProj]
      have hinn : ⟪stdVec d z, v x⟫_ℂ =
          ((((Real.sqrt d : ℝ)⁻¹ * ((if z = 0 then paramB t else 0) +
            (if x = 0 then paramA 2 d t else 0))) : ℝ) : ℂ) := by
        simp only [v, inner_smul_right, inner_add_right, inner_stdVec_stdVec,
          inner_stdVec_fourierVec, zero_mul, WeylHeisenberg.rootOfUnity_zero, mul_one]
        by_cases hx : x = 0 <;> by_cases hz : z = 0 <;>
          simp only [hx, hz, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add,
            Complex.ofReal_zero] <;> push_cast
        · linear_combination ((Real.sqrt d : ℝ)⁻¹ : ℂ) * (paramA 2 d t : ℂ) * hsd
        · linear_combination ((Real.sqrt d : ℝ)⁻¹ : ℂ) * (paramA 2 d t : ℂ) * hsd
        · rfl
      rw [hinn, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    simp_rw [hterm, ← Complex.ofReal_sum]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod d))]; simp only [↓reduceIte]
    have hcon : ∀ x ∈ Finset.univ.erase (0 : ZMod d),
        ((Real.sqrt d : ℝ)⁻¹ * ((if z = 0 then paramB t else 0) +
          (if x = 0 then paramA 2 d t else 0))) ^ 2 =
          (if z = 0 then (d : ℝ)⁻¹ * paramB t ^ 2 else 0) := fun x hx ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1, add_zero]
      by_cases hz : z = 0 <;> simp [hz, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card d, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    by_cases hz : z = 0
    · subst hz; simp only [↓reduceIte, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
      rw [sMax_eq_div_add_sq hd hm ht]; field_simp [hd_ne, card_sub_one_ne_zero hd]; ring
    · simp only [hz, ↓reduceIte, zero_add, mul_zero, add_zero, mul_pow, inv_pow,
        Real.sq_sqrt hd_pos.le, ← one_sub_paramA_sq_eq_sMax hd hm ht]; ring
  · rw [fourierProj_eq_ketBraProj, hv_eq x, Matrix.trace_ketBraProj_mul_ketBraProj]
    have hinn : ⟪fourierVec d z, v x⟫_ℂ =
        (((paramB t / (d : ℝ) + if x = 0 ∧ z = 0 then paramA 2 d t else 0 : ℝ) : ℂ)) := by
      simp only [v, inner_smul_right, inner_add_right, inner_fourierVec_stdVec,
        inner_fourierVec_fourierVec, mul_zero, WeylHeisenberg.rootOfUnity_zero, mul_one]
      by_cases hx : x = 0 <;> by_cases hz : z = 0 <;>
        simp only [hx, hz, and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero,
          add_zero, Complex.ofReal_zero] <;> push_cast
      · linear_combination (paramB t : ℂ) * hss + (paramA 2 d t : ℂ) * hsd
      all_goals linear_combination (paramB t : ℂ) * hss
    rw [hinn, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; congr 1
    by_cases hxz : (x, z) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hxz; simp only [and_self, ↓reduceIte]
      have hsum := paramA_add_inv_sqrt_mul_paramB_eq 2 d t
      rw [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq hd_pos.le] at hsum
      rw [show paramB t / (d : ℝ) + paramA 2 d t =
          Real.sqrt (t * ((d : ℝ) ^ 2 - 1) + 1) / (d : ℝ) by linear_combination hsum,
        div_pow, Real.sq_sqrt hrad]; field_simp [hd_ne]; ring
    · simp [hxz, show ¬(x = 0 ∧ z = 0) from fun ⟨hx, hz⟩ ↦ hxz (Prod.ext hx hz),
        div_pow, paramB_sq ht]

private def minusVec (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) : EuclideanSpace ℂ (ZMod d) :=
  ((Real.sqrt d : ℝ)⁻¹ : ℂ) • ((paramB t : ℂ) • stdVec d (-x) -
    ((if x = 0 then Real.sqrt d * paramA 2 d t + 2 / Real.sqrt d * paramB t else 0 : ℝ) : ℂ) •
      fourierVec d 0)

private def minusMeasureStd (d : ℕ) [NeZero d] (t : ℝ) (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.ketBraProj (minusVec d t x)

private lemma satisfiesMeasureEquations_minusMeasureStd (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) (hth : tThresh d t = t) :
    SatisfiesMeasureEquations d (sMin d t) t (minusMeasureStd d t) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hm' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ t := by simpa [m₂_def] using hm
  have hrad := (radicands_nonneg (by decide : 1 ≤ 2) hd hm' ht).1
  have hss := inv_sqrt_mul_inv_sqrt_real d; have hsd := inv_sqrt_mul_sqrt_complex d
  have h2d := inv_sqrt_mul_two_div_sqrt_complex d
  refine (satisfiesMeasureEquations_iff d (sMin d t) t (minusMeasureStd d t)).mpr
    ⟨fun x ↦ Matrix.posSemidef_ketBraProj (minusVec d t x), fun z ↦ ?_, fun x z ↦ ?_⟩
  · rw [Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ x : ZMod d, (Matrix.stdProj d z * minusMeasureStd d t x).trace =
        (((if x = 0 then (d : ℝ)⁻¹ * ((if z = 0 then paramB t else 0) - paramA 2 d t -
            2 / (d : ℝ) * paramB t) ^ 2
          else if z = -x then (d : ℝ)⁻¹ * paramB t ^ 2 else 0) : ℝ) : ℂ) := fun x ↦ by
      rw [stdProj_eq_ketBraProj, minusMeasureStd, Matrix.trace_ketBraProj_mul_ketBraProj]
      by_cases hx : x = 0
      · subst hx; simp only [↓reduceIte]
        have hinn : ⟪stdVec d z, minusVec d t 0⟫_ℂ = (((Real.sqrt d : ℝ)⁻¹ *
            ((if z = 0 then paramB t else 0) - paramA 2 d t -
              2 / (d : ℝ) * paramB t) : ℝ) : ℂ) := by
          simp only [minusVec, neg_zero, inner_smul_right, inner_sub_right, inner_stdVec_stdVec,
            inner_stdVec_fourierVec, zero_mul, WeylHeisenberg.rootOfUnity_zero, mul_one, ↓reduceIte]
          by_cases hz : z = 0 <;> simp only [hz, ↓reduceIte, mul_one, mul_zero, zero_sub] <;>
            push_cast <;> linear_combination -((Real.sqrt d : ℝ)⁻¹ : ℂ) *
              ((paramA 2 d t : ℂ) * hsd + (paramB t : ℂ) * h2d)
        rw [hinn, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
        congr 1; rw [mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        have hinn : ⟪stdVec d z, minusVec d t x⟫_ℂ =
            (((Real.sqrt d : ℝ)⁻¹ * paramB t * (if z = -x then 1 else 0) : ℝ) : ℂ) := by
          simp only [minusVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), Complex.ofReal_zero,
            zero_smul, sub_zero, inner_smul_right, inner_stdVec_stdVec]
          by_cases hzx : z = -x <;> simp [hzx]
        rw [hinn, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
        congr 1; by_cases hzx : z = -x <;> simp [hzx, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
    simp_rw [hterm, ← Complex.ofReal_sum]; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod d))]; simp only [↓reduceIte]
    by_cases hz : z = 0
    · subst hz; simp only [↓reduceIte]
      rw [Finset.sum_eq_zero (fun x hx ↦ by
        have hx0 := (Finset.mem_erase.mp hx).1
        simp [hx0, show (0 : ZMod d) ≠ -x from fun h ↦ hx0 (neg_eq_zero.mp h.symm)]),
        add_zero, sMin_eq_div_sub_sq hd hm ht hth]; field_simp [hd_ne, hd1_ne]; ring
    · simp only [hz, ↓reduceIte]
      have her : ∑ x ∈ Finset.univ.erase (0 : ZMod d),
          (if x = 0 then (d : ℝ)⁻¹ * (0 - paramA 2 d t - 2 / (d : ℝ) * paramB t) ^ 2
            else if z = -x then (d : ℝ)⁻¹ * paramB t ^ 2 else 0) = (d : ℝ)⁻¹ * paramB t ^ 2 := by
        rw [Finset.sum_eq_single (-z) _ (fun hm0 ↦
          (hm0 (Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hz, Finset.mem_univ _⟩)).elim)]
        · simp [neg_ne_zero.mpr hz]
        · exact fun x hx hxz ↦ by
            simp [(Finset.mem_erase.mp hx).1,
              show z ≠ -x from fun h ↦ hxz (by rw [← neg_neg x, ← h])]
      have hell := paramA_sq_add_paramB_sq_add (by decide : 1 ≤ 2) hd hm' ht
      rw [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq hd_pos.le] at hell
      rw [her, ← neg_two_div_mul_paramB_mul_eq_sMin hd hm ht hth, ← hell]; field_simp [hd_ne]; ring
  · rw [fourierProj_eq_ketBraProj, minusMeasureStd, Matrix.trace_ketBraProj_mul_ketBraProj]
    by_cases hx : x = 0
    · subst hx
      have hinn : ⟪fourierVec d z, minusVec d t 0⟫_ℂ =
          (((paramB t / (d : ℝ) - if z = 0 then paramA 2 d t + 2 / (d : ℝ) * paramB t else 0 :
            ℝ) : ℂ)) := by
        simp only [minusVec, neg_zero, inner_smul_right, inner_sub_right, inner_fourierVec_stdVec,
          inner_fourierVec_fourierVec, mul_zero, WeylHeisenberg.rootOfUnity_zero, mul_one,
          ↓reduceIte]
        by_cases hz : z = 0 <;>
          simp only [hz, ↓reduceIte, mul_one, mul_zero, sub_zero] <;> push_cast
        · linear_combination (paramB t : ℂ) * hss - (paramA 2 d t : ℂ) * hsd - (paramB t : ℂ) * h2d
        · linear_combination (paramB t : ℂ) * hss
      rw [hinn, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; congr 1
      by_cases hz : z = 0
      · subst hz; simp only [↓reduceIte]
        have hsum := paramA_add_inv_sqrt_mul_paramB_eq 2 d t
        rw [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq hd_pos.le] at hsum
        rw [show paramB t / (d : ℝ) - (paramA 2 d t + 2 / (d : ℝ) * paramB t) =
          -(Real.sqrt (t * ((d : ℝ) ^ 2 - 1) + 1) / (d : ℝ)) by linear_combination -hsum,
          neg_sq, div_pow, Real.sq_sqrt hrad]; field_simp [hd_ne]; ring
      · simp [hz, show ((0 : ZMod d), z) ≠ (0, 0) from fun h ↦ hz (congrArg Prod.snd h),
          div_pow, paramB_sq ht]
    · have hpair : (x, z) ≠ (0, 0) := fun h ↦ hx (congrArg Prod.fst h)
      have hinn : ⟪fourierVec d z, minusVec d t x⟫_ℂ =
          ((paramB t / (d : ℝ) : ℝ) : ℂ) * WeylHeisenberg.rootOfUnity (z * x) := by
        simp only [minusVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), Complex.ofReal_zero,
          zero_smul, sub_zero, inner_smul_right, inner_fourierVec_stdVec]
        rw [show -z * (-x) = z * x by ring]; push_cast
        linear_combination (paramB t : ℂ) * WeylHeisenberg.rootOfUnity (z * x) * hss
      rw [hinn, ← Complex.ofReal_pow, norm_sq_rootOfUnity_mul]; simp [hpair, div_pow, paramB_sq ht]

private def cornerProj (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  (((d : ℝ) / ((d : ℝ) - 1) : ℝ) : ℂ) • (Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2

private lemma ketBraProj_sandwich {n : Type*} [Fintype n] (v w : EuclideanSpace ℂ n) :
    Matrix.ketBraProj v * Matrix.ketBraProj w * Matrix.ketBraProj v =
      ((‖⟪v, w⟫_ℂ‖ : ℂ) ^ 2) • Matrix.ketBraProj v := by
  ext i j; rw [Matrix.ketBraProj_mul_ketBraProj, Matrix.smul_mul]
  change (⟪v, w⟫_ℂ • (Matrix.vecMulVec v (star ⇑w) * Matrix.ketBraProj v)) i j = _
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have hsum : (∑ k : n, Matrix.vecMulVec v (star ⇑w) i k * Matrix.ketBraProj v k j) =
      (star ⟪v, w⟫_ℂ) * (v i * star (v j)) := by
    simp only [Matrix.vecMulVec_apply, Matrix.ketBraProj_apply, Pi.star_apply, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul', star_star, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsq : ⟪v, w⟫_ℂ * star ⟪v, w⟫_ℂ = (‖⟪v, w⟫_ℂ‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hsum, ← mul_assoc, hsq, Matrix.smul_apply, Matrix.ketBraProj_apply, smul_eq_mul]

private lemma proj_zero_sandwich {d : ℕ} [NeZero d] (A B : Matrix (ZMod d) (ZMod d) ℂ)
    (v w : EuclideanSpace ℂ (ZMod d)) (hA : A = Matrix.ketBraProj v)
    (hB : B = Matrix.ketBraProj w) (hinn : ⟪v, w⟫_ℂ = ((Real.sqrt d : ℝ)⁻¹ : ℂ)) :
    A * B * A = ((d : ℝ)⁻¹ : ℂ) • A := by
  rw [hA, hB, ketBraProj_sandwich, hinn, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma stdProj_zero_mul_fourierProj_zero_mul (d : ℕ) [NeZero d] :
    Matrix.stdProj d 0 * Matrix.fourierProj d 0 * Matrix.stdProj d 0 =
      ((d : ℝ)⁻¹ : ℂ) • Matrix.stdProj d 0 :=
  proj_zero_sandwich _ _ _ _ (stdProj_eq_ketBraProj d 0) (fourierProj_eq_ketBraProj d 0)
    (by rw [inner_stdVec_fourierVec, zero_mul, WeylHeisenberg.rootOfUnity_zero, mul_one])

private lemma fourierProj_zero_mul_stdProj_zero_mul (d : ℕ) [NeZero d] :
    Matrix.fourierProj d 0 * Matrix.stdProj d 0 * Matrix.fourierProj d 0 =
      ((d : ℝ)⁻¹ : ℂ) • Matrix.fourierProj d 0 :=
  proj_zero_sandwich _ _ _ _ (fourierProj_eq_ketBraProj d 0) (stdProj_eq_ketBraProj d 0)
    (by rw [inner_fourierVec_stdVec, neg_zero, zero_mul,
      WeylHeisenberg.rootOfUnity_zero, mul_one])

private lemma cornerProj_idem {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    cornerProj d * cornerProj d = cornerProj d := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1_ne : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast card_sub_one_ne_zero hd
  let Q := Matrix.stdProj d 0; let P := Matrix.fourierProj d 0
  have hQ2 : Q * Q = Q := (Matrix.isSharpPOVM_stdProj d).mul_self 0
  have hP2 : P * P = P := (Matrix.isSharpPOVM_fourierProj d).mul_self 0
  have h4 : (Q - P) ^ 2 * (Q - P) ^ 2 = (((d : ℝ) - 1) / (d : ℝ) : ℂ) • (Q - P) ^ 2 := by
    have hQQ : ∀ M, Q * (Q * M) = Q * M := fun M ↦ by rw [← Matrix.mul_assoc, hQ2]
    have hPP : ∀ M, P * (P * M) = P * M := fun M ↦ by rw [← Matrix.mul_assoc, hP2]
    rw [show (Q - P) ^ 2 = Q + P - Q * P - P * Q by
      rw [sq, sub_mul, mul_sub, mul_sub, hQ2, hP2]; abel]
    rw [show (Q + P - Q * P - P * Q) * (Q + P - Q * P - P * Q) = Q + P - Q * P - P * Q -
        (Q * P * Q + P * Q * P - Q * P * Q * P - P * Q * P * Q) by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
        hQ2, hP2, hQQ, hPP]; abel]
    rw [stdProj_zero_mul_fourierProj_zero_mul d, fourierProj_zero_mul_stdProj_zero_mul d]
    simp only [Matrix.smul_mul, smul_add, smul_sub]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; rw [← show ((1 : ℂ) - (d : ℂ)⁻¹) = ((d : ℂ) - 1) / (d : ℂ) by field_simp [hd_ne]]
    ring
  rw [cornerProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4, smul_smul]
  congr 1; push_cast; field_simp [hd_ne, hd1_ne]

private lemma cornerProj_posSemidef_one_sub {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (1 - cornerProj d).PosSemidef := by
  have hQ := ((Matrix.isSharpPOVM_stdProj d).isPOVM.posSemidef 0).isHermitian.eq
  have hP := (Matrix.posSemidef_fourierProj d 0).isHermitian.eq
  have hQP : ((Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2).IsHermitian := by
    rw [Matrix.IsHermitian, sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hQ, hP]
  have hH : (cornerProj d).IsHermitian := by
    rw [Matrix.IsHermitian, cornerProj, Matrix.conjTranspose_smul, hQP.eq, RCLike.star_def,
      Complex.conj_ofReal]
  rw [← show (1 - cornerProj d)ᴴ * (1 - cornerProj d) = 1 - cornerProj d by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, cornerProj_idem hd]; abel]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma stdProj_mul_fourierProj_trace (d : ℕ) [NeZero d] (z w : ZMod d) :
    (Matrix.stdProj d z * Matrix.fourierProj d w).trace = (d : ℂ)⁻¹ := by
  simpa [ZMod.card d] using
    (Matrix.areMutuallyUnbiasedPOVMs_iff _ _).mp
      (Matrix.areMutuallyUnbiasedPOVMs_stdProj_fourierProj d) z w

private lemma stdProj_mul_stdProj_of_ne {d : ℕ} [NeZero d] {a b : ZMod d} (hab : a ≠ b) :
    Matrix.stdProj d a * Matrix.stdProj d b = 0 := by
  rw [Matrix.stdProj_eq_single, Matrix.stdProj_eq_single,
    Matrix.single_mul_single_of_ne (1 : ℂ) a a b hab (1 : ℂ)]

private lemma fourierProj_mul_fourierProj_of_ne {d : ℕ} [NeZero d] {a b : ZMod d} (hab : a ≠ b) :
    Matrix.fourierProj d a * Matrix.fourierProj d b = 0 := by
  rw [Matrix.fourierProj_def, Matrix.fourierProj_def]
  calc (Matrix.fourierMatrix d)ᴴ * Matrix.stdProj d a * Matrix.fourierMatrix d *
        ((Matrix.fourierMatrix d)ᴴ * Matrix.stdProj d b * Matrix.fourierMatrix d)
      = (Matrix.fourierMatrix d)ᴴ * (Matrix.stdProj d a *
          (Matrix.fourierMatrix d * (Matrix.fourierMatrix d)ᴴ) * Matrix.stdProj d b) *
          Matrix.fourierMatrix d := by simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [Matrix.fourierMatrix_mul_conjTranspose_self, Matrix.mul_one,
          stdProj_mul_stdProj_of_ne hab, Matrix.mul_zero, Matrix.zero_mul]

private lemma cornerProj_sq_expand (d : ℕ) [NeZero d] :
    (Matrix.stdProj d 0 - Matrix.fourierProj d 0) ^ 2 =
      Matrix.stdProj d 0 + Matrix.fourierProj d 0 -
        Matrix.stdProj d 0 * Matrix.fourierProj d 0 -
        Matrix.fourierProj d 0 * Matrix.stdProj d 0 := by
  rw [sq, sub_mul, mul_sub, mul_sub, (Matrix.isSharpPOVM_stdProj d).mul_self 0,
    (Matrix.isSharpPOVM_fourierProj d).mul_self 0]; abel

private lemma trace_corner_sub_std (d : ℕ) [NeZero d] (hd : 2 ≤ d) (z : ZMod d) :
    (Matrix.stdProj d z * (1 - cornerProj d)).trace =
      if z = 0 then 0 else (((d : ℝ) - 2) / ((d : ℝ) - 1) : ℂ) := by
  have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1_c : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast card_sub_one_ne_zero hd
  have hQ0 := (Matrix.isSharpPOVM_stdProj d).mul_self 0
  have hQ_tr := (Matrix.isSharpPOVM_stdProj d).trace_eq_one
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hQ_tr z, cornerProj, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, cornerProj_sq_expand, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    stdProj_mul_fourierProj_trace d z 0]
  by_cases hz : z = 0
  · subst hz
    rw [show (Matrix.stdProj d 0 * Matrix.stdProj d 0).trace = 1 by rw [hQ0, hQ_tr 0],
      show (Matrix.stdProj d 0 * (Matrix.stdProj d 0 * Matrix.fourierProj d 0)).trace =
        (d : ℂ)⁻¹ by rw [← Matrix.mul_assoc, hQ0, stdProj_mul_fourierProj_trace d 0 0],
      show (Matrix.stdProj d 0 * (Matrix.fourierProj d 0 * Matrix.stdProj d 0)).trace = (d : ℂ)⁻¹
        by rw [← Matrix.mul_assoc, stdProj_zero_mul_fourierProj_zero_mul, Matrix.trace_smul,
          smul_eq_mul, hQ_tr 0, mul_one]; simp]
    simp only [↓reduceIte]; push_cast; field_simp [hd_c, hd1_c]; ring
  · rw [show (Matrix.stdProj d z * Matrix.stdProj d 0).trace = 0 by
        rw [stdProj_mul_stdProj_of_ne hz, Matrix.trace_zero],
      show (Matrix.stdProj d z * (Matrix.stdProj d 0 * Matrix.fourierProj d 0)).trace = 0 by
        rw [← Matrix.mul_assoc, stdProj_mul_stdProj_of_ne hz, Matrix.zero_mul, Matrix.trace_zero],
      show (Matrix.stdProj d z * (Matrix.fourierProj d 0 * Matrix.stdProj d 0)).trace = 0 by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, stdProj_mul_stdProj_of_ne (Ne.symm hz),
          Matrix.zero_mul, Matrix.trace_zero]]
    simp only [hz, ↓reduceIte]; push_cast; field_simp [hd_c, hd1_c]; ring

private lemma trace_corner_sub_fourier (d : ℕ) [NeZero d] (hd : 2 ≤ d) (z : ZMod d) :
    (Matrix.fourierProj d z * (1 - cornerProj d)).trace =
      if z = 0 then 0 else (((d : ℝ) - 2) / ((d : ℝ) - 1) : ℂ) := by
  have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1_c : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast card_sub_one_ne_zero hd
  have hP0 := (Matrix.isSharpPOVM_fourierProj d).mul_self 0
  have hP_tr := (Matrix.isSharpPOVM_fourierProj d).trace_eq_one
  have h1 : (Matrix.fourierProj d z * Matrix.stdProj d 0).trace = (d : ℂ)⁻¹ := by
    rw [Matrix.trace_mul_comm, stdProj_mul_fourierProj_trace d 0 z]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hP_tr z, cornerProj, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, cornerProj_sq_expand, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, h1]
  by_cases hz : z = 0
  · subst hz
    rw [show (Matrix.fourierProj d 0 * Matrix.fourierProj d 0).trace = 1 by rw [hP0, hP_tr 0],
      show (Matrix.fourierProj d 0 * (Matrix.stdProj d 0 * Matrix.fourierProj d 0)).trace =
        (d : ℂ)⁻¹ by rw [← Matrix.mul_assoc, fourierProj_zero_mul_stdProj_zero_mul,
          Matrix.trace_smul, smul_eq_mul, hP_tr 0, mul_one]; simp,
      show (Matrix.fourierProj d 0 * (Matrix.fourierProj d 0 * Matrix.stdProj d 0)).trace =
        (d : ℂ)⁻¹ by rw [← Matrix.mul_assoc, hP0, h1]]
    simp only [↓reduceIte]; push_cast; field_simp [hd_c, hd1_c]; ring
  · rw [show (Matrix.fourierProj d z * Matrix.fourierProj d 0).trace = 0 by
        rw [fourierProj_mul_fourierProj_of_ne hz, Matrix.trace_zero],
      show (Matrix.fourierProj d z * (Matrix.stdProj d 0 * Matrix.fourierProj d 0)).trace = 0 by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle,
          fourierProj_mul_fourierProj_of_ne (Ne.symm hz), Matrix.zero_mul, Matrix.trace_zero],
      show (Matrix.fourierProj d z * (Matrix.fourierProj d 0 * Matrix.stdProj d 0)).trace = 0 by
        rw [← Matrix.mul_assoc, fourierProj_mul_fourierProj_of_ne hz, Matrix.zero_mul,
          Matrix.trace_zero]]
    simp only [hz, ↓reduceIte]; push_cast; field_simp [hd_c, hd1_c]; ring

private def cornerMeasureStd (d : ℕ) [NeZero d] (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  ((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
    (if x = 0 then ((((d : ℝ) - 2)⁻¹ : ℝ) : ℂ) • (1 - cornerProj d)
    else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ) • (1 - Matrix.stdProj d 0))

private lemma satisfiesMeasureEquations_cornerMeasureStd (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    SatisfiesMeasureEquations d (m₁ d) (m₂ d) (cornerMeasureStd d) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hd_ne, hd1_ne, hd2_ne, hdp1_ne, hdsq_ne⟩ :
      (d : ℝ) ≠ 0 ∧ (d : ℝ) - 1 ≠ 0 ∧ (d : ℝ) - 2 ≠ 0 ∧ (d : ℝ) + 1 ≠ 0 ∧
        (d : ℝ) ^ 2 - 1 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by nlinarith⟩
  have hd2 : 2 ≤ d := Nat.le_of_succ_le hd
  have hQ1 : ∀ z : ZMod d, (Matrix.stdProj d z * (1 - Matrix.stdProj d 0)).trace =
      if z = 0 then 0 else 1 := fun z ↦ by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      (Matrix.isSharpPOVM_stdProj d).trace_eq_one z]
    by_cases hz : z = 0 <;> simp [hz, (Matrix.isSharpPOVM_stdProj d).mul_self 0,
      (Matrix.isSharpPOVM_stdProj d).trace_eq_one 0, stdProj_mul_stdProj_of_ne]
  have hP1 : ∀ z : ZMod d, (Matrix.fourierProj d z * (1 - Matrix.stdProj d 0)).trace =
      1 - (d : ℂ)⁻¹ := fun z ↦ by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      (Matrix.isSharpPOVM_fourierProj d).trace_eq_one z, Matrix.trace_mul_comm,
      stdProj_mul_fourierProj_trace d 0 z]
  refine (satisfiesMeasureEquations_iff d (m₁ d) (m₂ d) (cornerMeasureStd d)).mpr
    ⟨fun x ↦ ?_, fun z ↦ ?_, fun x z ↦ ?_⟩
  · have h1Q : (1 - Matrix.stdProj d 0).PosSemidef := by
      rw [← Matrix.le_iff]; exact (Matrix.isSharpPOVM_stdProj d).isPOVM.le_one 0
    rw [cornerMeasureStd]; by_cases hx : x = 0 <;> simp only [hx, ↓reduceIte]
    · exact ((cornerProj_posSemidef_one_sub hd2).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr
        (by linarith)))).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (by linarith)))
    · exact (h1Q.smul (Complex.zero_le_real.mpr (by positivity))).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr (by linarith)))
  · rw [Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ x : ZMod d, (Matrix.stdProj d z * cornerMeasureStd d x).trace =
        ((((d : ℝ) + 1)⁻¹ : ℝ) : ℂ) * if x = 0 then
          ((((d : ℝ) - 2)⁻¹ : ℝ) : ℂ) * (Matrix.stdProj d z * (1 - cornerProj d)).trace
        else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ) *
          (Matrix.stdProj d z * (1 - Matrix.stdProj d 0)).trace := fun x ↦ by
      rw [cornerMeasureStd]; by_cases hx : x = 0 <;> simp [hx, Matrix.trace_smul]
    simp_rw [hterm, ← Finset.mul_sum, trace_corner_sub_std d hd2 z, hQ1 z]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod d))]; simp only [↓reduceIte]
    by_cases hz : z = 0
    · subst hz; simp only [↓reduceIte, mul_zero, m₁_def]
      rw [Finset.sum_eq_zero (fun x _ ↦ by split_ifs <;> rfl), add_zero, mul_zero]
      exact_mod_cast (by field_simp [hd_ne, hd1_ne]; ring :
        (0 : ℝ) = -(1 / ((d : ℝ) - 1)) + (1 - -(1 / ((d : ℝ) - 1))) / (d : ℝ))
    · have her : ∑ x ∈ Finset.univ.erase (0 : ZMod d),
          (if x = 0 then ((((d : ℝ) - 2)⁻¹ : ℝ) : ℂ) * (((d : ℝ) - 2) / ((d : ℝ) - 1) : ℂ)
            else (((d : ℝ) / ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ) * 1) =
          ((((d : ℝ) - 1) * ((d : ℝ) / ((d : ℝ) - 1) ^ 2) : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl (fun x hx ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1, mul_one]),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card d, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]; push_cast; rfl
      simp only [hz, ↓reduceIte, her, m₁_def, zero_add]
      simpa using congrArg Complex.ofReal (by
        field_simp [hd_ne, hd1_ne, hd2_ne, hdp1_ne]; ring :
        ((d : ℝ) + 1)⁻¹ * (((d : ℝ) - 2)⁻¹ * (((d : ℝ) - 2) / ((d : ℝ) - 1)) +
          ((d : ℝ) - 1) * ((d : ℝ) / ((d : ℝ) - 1) ^ 2)) = (1 - -(1 / ((d : ℝ) - 1))) / (d : ℝ))
  · rw [cornerMeasureStd]
    by_cases hx : x = 0
    · subst hx; simp only [↓reduceIte, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_corner_sub_fourier d hd2 z, m₂_def]
      by_cases hz : z = 0
      · subst hz; simp only [↓reduceIte, mul_zero]
        simpa using congrArg Complex.ofReal (by field_simp [hd_ne, hdsq_ne]; ring :
          (0 : ℝ) = -(1 / ((d : ℝ) ^ 2 - 1)) + (1 - -(1 / ((d : ℝ) ^ 2 - 1))) / (d : ℝ) ^ 2)
      · simp only [hz, show ((0 : ZMod d), z) ≠ (0, 0) from fun h ↦ hz (congrArg Prod.snd h),
          ↓reduceIte, zero_add]
        simpa using congrArg Complex.ofReal (by
          field_simp [hd_ne, hd1_ne, hd2_ne, hdp1_ne, hdsq_ne]; ring :
          ((d : ℝ) + 1)⁻¹ * (((d : ℝ) - 2)⁻¹ * (((d : ℝ) - 2) / ((d : ℝ) - 1))) =
            (1 - -(1 / ((d : ℝ) ^ 2 - 1))) / (d : ℝ) ^ 2)
    · simp only [hx, show (x, z) ≠ (0, 0) from fun h ↦ hx (congrArg Prod.fst h), ↓reduceIte,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hP1 z, m₂_def, zero_add]
      simpa using congrArg Complex.ofReal (by field_simp [hd_ne, hd1_ne, hdp1_ne, hdsq_ne]; ring :
        ((d : ℝ) + 1)⁻¹ * ((d : ℝ) / ((d : ℝ) - 1) ^ 2 * (1 - (d : ℝ)⁻¹)) =
          (1 - -(1 / ((d : ℝ) ^ 2 - 1))) / (d : ℝ) ^ 2)

private lemma isCompatibleMeterChannel_uniformNoisy_convex {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} {s₁ s₂ t₁ t₂ : ℝ}
    (h₁ : Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s₁)
      (Matrix.depolarizingMap n t₁))
    (h₂ : Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s₂)
      (Matrix.depolarizingMap n t₂))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q (a * s₁ + b * s₂))
      (Matrix.depolarizingMap n (a * t₁ + b * t₂)) := by
  have hc := h₁.convex h₂ ha hb hab; have h1c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have hM : a • Matrix.uniformNoisyMeter Q s₁ + b • Matrix.uniformNoisyMeter Q s₂ =
      Matrix.uniformNoisyMeter Q (a * s₁ + b * s₂) := by
    ext x i j; simp only [Pi.add_apply, Pi.smul_apply, Matrix.uniformNoisyMeter_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.one_apply]
    push_cast; by_cases hij : i = j <;> simp only [hij, ↓reduceIte, mul_one, mul_zero, add_zero]
    · linear_combination ((Fintype.card X : ℂ))⁻¹ * h1c
    · ring
  have hΦ : a • Matrix.depolarizingMap n t₁ + b • Matrix.depolarizingMap n t₂ =
      Matrix.depolarizingMap n (a * t₁ + b * t₂) := by
    ext ρ i j; simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.depolarizingMap_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.one_apply]
    push_cast; by_cases hij : i = j <;> simp only [hij, ↓reduceIte, mul_one, mul_zero, add_zero]
    · linear_combination ρ.trace * ((Fintype.card n : ℂ))⁻¹ * h1c
    · ring
  rwa [hM, hΦ] at hc

private lemma isCompatibleMeterChannel_convex_seg {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} {s₁ s₂ t₁ t₂ s t x₀ x₁ x : ℝ} (h₀ : x₀ ≤ x)
    (h₁ : x ≤ x₁) (hx : x₀ < x₁)
    (hs : s = ((x₁ - x) / (x₁ - x₀)) * s₁ + ((x - x₀) / (x₁ - x₀)) * s₂)
    (ht : t = ((x₁ - x) / (x₁ - x₀)) * t₁ + ((x - x₀) / (x₁ - x₀)) * t₂)
    (hc₁ : Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s₁)
      (Matrix.depolarizingMap n t₁))
    (hc₂ : Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s₂)
      (Matrix.depolarizingMap n t₂)) :
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s)
      (Matrix.depolarizingMap n t) := by
  have hden : 0 < x₁ - x₀ := sub_pos.mpr hx
  have hab : (x₁ - x) / (x₁ - x₀) + (x - x₀) / (x₁ - x₀) = 1 := by field_simp [hden.ne']; ring
  simpa [← hs, ← ht] using isCompatibleMeterChannel_uniformNoisy_convex hc₁ hc₂
    (div_nonneg (sub_nonneg.mpr h₁) hden.le) (div_nonneg (sub_nonneg.mpr h₀) hden.le) hab

/-- **Section 5 sufficiency**: for `2 ≤ d`, `m₂ d ≤ t ≤ 1`, and `sMin d t ≤ s ≤ sMax d t`, the
standard meter `Matrix.uniformNoisyMeter (Matrix.stdProj d) s` and
`Matrix.depolarizingMap (ZMod d) t` are compatible. -/
theorem isCompatibleMeterChannel_stdProj_of_bounds (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {s t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) (hmin : sMin d t ≤ s) (hmax : s ≤ sMax d t) :
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter (Matrix.stdProj d) s)
      (Matrix.depolarizingMap (ZMod d) t) := by
  have h_sMax := (isCompatibleMeterChannel_stdProj_iff_exists_measure d (sMax d t) t).mpr
    ⟨tildeMeasureStd d t, satisfiesMeasureEquations_tildeMeasureStd d hd hm ht⟩
  have h_sMin : Matrix.IsCompatibleMeterChannel
      (Matrix.uniformNoisyMeter (Matrix.stdProj d) (sMin d t))
      (Matrix.depolarizingMap (ZMod d) t) := by
    by_cases hcase : d = 2 ∨ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ t
    · exact (isCompatibleMeterChannel_stdProj_iff_exists_measure d (sMin d t) t).mpr
        ⟨minusMeasureStd d t, satisfiesMeasureEquations_minusMeasureStd d hd hm ht
          (hcase.elim (fun h ↦ h ▸ tThresh_of_two t) tThresh_of_ge)⟩
    · push Not at hcase; have hd3 : 3 ≤ d := by omega
      have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      let t₀ : ℝ := ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))
      have ht₀_le1 : t₀ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have ht₀_gt : m₂ d < t₀ := (m₂_lt_zero hd).trans_le (div_nonneg (by linarith) (by linarith))
      have h_corner := (isCompatibleMeterChannel_stdProj_iff_exists_measure d (m₁ d) (m₂ d)).mpr
        ⟨cornerMeasureStd d, satisfiesMeasureEquations_cornerMeasureStd d hd3⟩
      have h_t0 : Matrix.IsCompatibleMeterChannel
          (Matrix.uniformNoisyMeter (Matrix.stdProj d) (m₁ d))
          (Matrix.depolarizingMap (ZMod d) t₀) := by
        rw [← sMin_of_le hd3 le_rfl]
        exact (isCompatibleMeterChannel_stdProj_iff_exists_measure d (sMin d t₀) t₀).mpr
          ⟨minusMeasureStd d t₀, satisfiesMeasureEquations_minusMeasureStd d hd ht₀_gt.le ht₀_le1
            (tThresh_of_ge le_rfl)⟩
      rw [sMin_of_le hd3 hcase.2.le]; have hden := (sub_pos.mpr ht₀_gt).ne'
      exact isCompatibleMeterChannel_convex_seg (s₁ := m₁ d) (s₂ := m₁ d) (t₁ := m₂ d) (t₂ := t₀)
        hm hcase.2.le ht₀_gt
        (by rw [← add_mul, ← add_div, sub_add_sub_cancel, div_self hden, one_mul])
        (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden]; ring)
        h_corner h_t0
  rcases eq_or_lt_of_le (sMin_le_sMax hd hm ht) with heq | hlt
  · rwa [le_antisymm hmax (heq ▸ hmin)]
  · have hden := (sub_pos.mpr hlt).ne'
    exact isCompatibleMeterChannel_convex_seg (s₁ := sMin d t) (s₂ := sMax d t) (t₁ := t)
      (t₂ := t) hmin hmax hlt
      (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden]; ring)
      (by rw [← add_mul, ← add_div, sub_add_sub_cancel, div_self hden, one_mul]) h_sMin h_sMax

private lemma fourier_conj_eq_of_satisfiesMeasureEquations_sMax (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (hS : SatisfiesMeasureEquations d (sMax d t) t S) (x u v : ZMod d) :
    (Matrix.fourierMatrix d * S x * (Matrix.fourierMatrix d)ᴴ) u v =
      ((((if x = 0 ∧ u = 0 then paramA 2 d t else 0) + (1 / (d : ℝ)) * paramB t) *
        ((if x = 0 ∧ v = 0 then paramA 2 d t else 0) + (1 / (d : ℝ)) * paramB t) : ℝ) : ℂ) := by
  have hnorm := norm_sliceVec_eq hd hm ht hS
  have hdiff_zero : ∑ x' : ZMod d, ((∑ u' : ZMod d, ‖sliceVec S x' u'‖) ^ 2 -
      ‖∑ u' : ZMod d, sliceVec S x' u'‖ ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]; simp_rw [sum_norm_sliceVec_eq hd hm ht hS,
      sum_sq_add_paramB_eq hd hm ht, sum_norm_sq_sum_sliceVec hS, sub_self]
  have heach_x : (∑ u' : ZMod d, ‖sliceVec S x u'‖) ^ 2 = ‖∑ u' : ZMod d, sliceVec S x u'‖ ^ 2 :=
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)).mp
        hdiff_zero x (Finset.mem_univ x))
  have hL : (∑ u' : ZMod d, ‖sliceVec S x u'‖) ^ 2 =
      ∑ u' : ZMod d, ∑ v' : ZMod d, ‖sliceVec S x u'‖ * ‖sliceVec S x v'‖ := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u' _ ↦ Finset.mul_sum _ _ _
  have hR : ‖∑ u' : ZMod d, sliceVec S x u'‖ ^ 2 =
      ∑ u' : ZMod d, ∑ v' : ZMod d, Complex.re ⟪sliceVec S x u', sliceVec S x v'⟫_ℂ := by
    have hself : ((‖∑ u' : ZMod d, sliceVec S x u'‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ u' : ZMod d, sliceVec S x u', ∑ v' : ZMod d, sliceVec S x v'⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← Complex.ofReal_re (‖∑ u' : ZMod d, sliceVec S x u'‖ ^ 2), hself, sum_inner]
    simp_rw [inner_sum, Complex.re_sum]
  have hcs : ∀ u' v' : ZMod d,
      0 ≤ ‖sliceVec S x u'‖ * ‖sliceVec S x v'‖ - Complex.re ⟪sliceVec S x u', sliceVec S x v'⟫_ℂ :=
    fun u' v' ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  have hsum_uv : ∑ u' : ZMod d, ∑ v' : ZMod d, (‖sliceVec S x u'‖ * ‖sliceVec S x v'‖ -
      Complex.re ⟪sliceVec S x u', sliceVec S x v'⟫_ℂ) = 0 := by
    simp_rw [Finset.sum_sub_distrib]; rw [← hL, ← hR, heach_x, sub_self]
  have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
    Finset.sum_nonneg fun v' _ ↦ hcs u' v').mp hsum_uv u (Finset.mem_univ u)
  have hre : Complex.re ⟪sliceVec S x u, sliceVec S x v⟫_ℂ =
      ‖sliceVec S x u‖ * ‖sliceVec S x v‖ := by
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦ hcs u v').mp hu0 v (Finset.mem_univ v)]
  have him2 : (⟪sliceVec S x u, sliceVec S x v⟫_ℂ).im ^ 2 = 0 := by
    have hns := Complex.normSq_eq_norm_sq ⟪sliceVec S x u, sliceVec S x v⟫_ℂ
    have hns_def : Complex.normSq ⟪sliceVec S x u, sliceVec S x v⟫_ℂ =
        (⟪sliceVec S x u, sliceVec S x v⟫_ℂ).re ^ 2 +
        (⟪sliceVec S x u, sliceVec S x v⟫_ℂ).im ^ 2 := by simp [Complex.normSq_apply, sq]
    have hcs_n : ‖⟪sliceVec S x u, sliceVec S x v⟫_ℂ‖ ≤ ‖sliceVec S x u‖ * ‖sliceVec S x v‖ :=
      norm_inner_le_norm _ _
    have hle := pow_le_pow_left₀ (norm_nonneg _) hcs_n 2
    rw [← hns, hns_def, hre] at hle; nlinarith [sq_nonneg (⟪sliceVec S x u, sliceVec S x v⟫_ℂ).im]
  rw [← inner_sliceVec hS.1 x u v,
    show ⟪sliceVec S x u, sliceVec S x v⟫_ℂ = ((‖sliceVec S x u‖ * ‖sliceVec S x v‖ : ℝ) : ℂ) from
      Complex.ext hre (sq_eq_zero_iff.mp him2), hnorm x u, hnorm x v]

/-- **Covariant uniqueness at the upper boundary** (Section 5, lines 1529–1533): for `2 ≤ d` and
`m₂ d ≤ t ≤ 1`, `Matrix.weylCovariantInstrumentOfMeasure d (tildeMeasureStd d t)` is the unique
Weyl–Heisenberg covariant joint quantum instrument for
`(Matrix.uniformNoisyMeter (Matrix.stdProj d) (sMax d t), Matrix.depolarizingMap (ZMod d) t)`. -/
theorem unique_weylCovariant_jointInstrument_at_sMax (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1)
    {J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)}
    (hJ : Matrix.IsJointInstrument J (Matrix.uniformNoisyMeter (Matrix.stdProj d) (sMax d t))
      (Matrix.depolarizingMap (ZMod d) t))
    (hcov : Matrix.IsWeylCovariantInstrument d J) :
    J = Matrix.weylCovariantInstrumentOfMeasure d (tildeMeasureStd d t) := by
  obtain ⟨S, _, _, rfl⟩ :=
    (Matrix.isWeylCovariantInstrument_iff_exists_measure J).mp ⟨hJ.isQuantumInstrument, hcov⟩
  have hS := (isJointInstrument_weylCovariantInstrumentOfMeasure_iff d (sMax d t) t S).mp hJ
  have hT := satisfiesMeasureEquations_tildeMeasureStd d hd hm ht
  have hSeq : S = tildeMeasureStd d t := funext fun x ↦ by
    have hF : Matrix.fourierMatrix d * S x * (Matrix.fourierMatrix d)ᴴ =
        Matrix.fourierMatrix d * tildeMeasureStd d t x * (Matrix.fourierMatrix d)ᴴ := by
      ext u v; rw [fourier_conj_eq_of_satisfiesMeasureEquations_sMax d hd hm ht hS x u v,
        fourier_conj_eq_of_satisfiesMeasureEquations_sMax d hd hm ht hT x u v]
    have hinv : ∀ A : Matrix (ZMod d) (ZMod d) ℂ,
        (Matrix.fourierMatrix d)ᴴ * (Matrix.fourierMatrix d * A * (Matrix.fourierMatrix d)ᴴ) *
          Matrix.fourierMatrix d = A := fun A ↦ by
      simp only [Matrix.mul_assoc, Matrix.fourierMatrix_conjTranspose_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Matrix.fourierMatrix_conjTranspose_mul_self, Matrix.one_mul]
    calc S x = _ := (hinv (S x)).symm
      _ = _ := by rw [hF]
      _ = tildeMeasureStd d t x := hinv _
  rw [hSeq]

end OptimalMeasuresAndSufficiency

/-! ### 5. Main Theorems (Theorems 2 & 4) and Boundary / Symmetry Corollaries -/

section MainTheorems

/-- Extended compatibility characterization in terms of `sMin` and `sMax`: for `2 ≤ d`, sharp `Q`,
and `(s, t) ∈ [m₁ d, 1] × [m₂ d, 1]`, `uniformNoisyMeter Q s` and `depolarizingMap n t` are
compatible iff `sMin d t ≤ s ∧ s ≤ sMax d t`. -/
theorem isCompatibleMeterChannel_iff_sMin_le_sMax {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {s t : ℝ} (ht1 : m₂ (Fintype.card n) ≤ t) (ht2 : t ≤ 1) :
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s)
        (Matrix.depolarizingMap n t) ↔
      sMin (Fintype.card n) t ≤ s ∧ s ≤ sMax (Fintype.card n) t := by
  have : NeZero (Fintype.card n) := ⟨by omega⟩
  rw [isCompatibleMeterChannel_uniformNoisyMeter_depolarizingMap_iff_stdProj hQ s t]
  refine ⟨fun h ↦ let ⟨_, hS⟩ := (isCompatibleMeterChannel_stdProj_iff_exists_measure _ s t).mp h
      sMin_le_and_le_sMax_of_satisfiesMeasureEquations _ hcard ht1 ht2 hS,
    fun ⟨hmin, hmax⟩ ↦ isCompatibleMeterChannel_stdProj_of_bounds _ hcard ht1 ht2 hmin hmax⟩

/-- **Theorem 4**: for `(s, t) ∈ [m₁ d, 1] × [m₂ d, 1]` and any sharp
meter `Q`, `Matrix.uniformNoisyMeter Q s` and `Matrix.depolarizingMap n t` are compatible iff
`-2 * (1 - t_d + √((1 - d^2) t_d^2 + (d^2 - 2) t_d + 1)) ≤ d^2 * s ≤ (d^2 - 2)(1 - t) +`
`2 √((1 - d^2) t^2 + (d^2 - 2) t + 1)`. -/
theorem thm_main_neg {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {s t : ℝ} (_hs1 : m₁ (Fintype.card n) ≤ s) (_hs2 : s ≤ 1)
    (ht1 : m₂ (Fintype.card n) ≤ t) (ht2 : t ≤ 1) :
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s)
        (Matrix.depolarizingMap n t) ↔
      let d : ℝ := Fintype.card n;
      let td : ℝ := tThresh (Fintype.card n) t;
      (-2 * (1 - td + Real.sqrt ((1 - d ^ 2) * td ^ 2 + (d ^ 2 - 2) * td + 1)) ≤
          d ^ 2 * s ∧
        d ^ 2 * s ≤
          (d ^ 2 - 2) * (1 - t) +
            2 * Real.sqrt ((1 - d ^ 2) * t ^ 2 + (d ^ 2 - 2) * t + 1)) := by
  rw [isCompatibleMeterChannel_iff_sMin_le_sMax hcard hQ ht1 ht2, sMin_def, sMax_def]
  set d : ℝ := (Fintype.card n : ℝ); have hd2_pos : 0 < d ^ 2 := by positivity
  rw [show -(2 / d ^ 2) = (-2) / d ^ 2 by ring, div_mul_eq_mul_div,
    show (1 / d ^ 2) = 1 / d ^ 2 by rfl, one_div_mul_eq_div, div_le_iff₀ hd2_pos,
    le_div_iff₀ hd2_pos, mul_comm s (d ^ 2)]

/-- **Theorem 2**: for `(s, t) ∈ [0, 1] × [0, 1]` and any sharp meter `Q`,
`Matrix.uniformNoisyMeter Q s` and `Matrix.depolarizingMap n t` are compatible iff
`s + t - 1 ≤ (2 / d) * √((1 - s) * (1 - t))`. -/
theorem thm_main {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s)
        (Matrix.depolarizingMap n t) ↔
      s + t - 1 ≤ (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t)) := by
  have hm₂ := (m₂_lt_zero hcard).le.trans ht0
  rw [isCompatibleMeterChannel_iff_sMin_le_sMax hcard hQ hm₂ ht1,
    and_iff_right ((sMin_nonpos hcard ht1).trans hs0), ← one_sub_paramA_sq_eq_sMax hcard hm₂ ht1]
  set d : ℝ := (Fintype.card n : ℝ); have hd_pos : 0 < d := by positivity
  have hpa : 0 ≤ paramA 2 (Fintype.card n) t :=
    (paramA_nonneg_iff (by decide : 1 ≤ 2) hcard (by simpa [m₂_def] using hm₂) ht1).mpr ht0
  have hut : 0 ≤ t * (d ^ 2 - 1) + 1 :=
    (radicands_nonneg (by decide : 1 ≤ 2) hcard (by simpa [m₂_def] using hm₂) ht1).1
  have h1 : s ≤ 1 - paramA 2 (Fintype.card n) t ^ 2 ↔ paramA 2 (Fintype.card n) t ≤ paramB s :=
    have hsq : paramA 2 (Fintype.card n) t ^ 2 ≤ 1 - s ↔ paramA 2 (Fintype.card n) t ≤ paramB s :=
      by rw [← paramB_sq hs1, sq_le_sq₀ hpa (paramB_nonneg s)]
    ⟨fun h ↦ hsq.mp (by linarith), fun h ↦ by linarith [hsq.mpr h]⟩
  have h2 : paramA 2 (Fintype.card n) t ≤ paramB s ↔
      Real.sqrt (t * (d ^ 2 - 1) + 1) ≤ Real.sqrt (1 - t) + d * Real.sqrt (1 - s) := by
    rw [paramA_def, paramB_def, show ((Fintype.card n : ℝ) ^ (2 : ℕ)) = d ^ 2 by ring,
      Real.sqrt_sq hd_pos.le, div_le_iff₀ hd_pos, sub_le_iff_le_add',
      mul_comm (Real.sqrt (1 - s)) d]
  have h3 : Real.sqrt (t * (d ^ 2 - 1) + 1) ≤ Real.sqrt (1 - t) + d * Real.sqrt (1 - s) ↔
      t * (d ^ 2 - 1) + 1 ≤ (Real.sqrt (1 - t) + d * Real.sqrt (1 - s)) ^ 2 :=
    ⟨fun h ↦ (Real.sq_sqrt hut).symm ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2,
      fun h ↦ le_of_sq_le_sq (by rwa [Real.sq_sqrt hut]) (by positivity)⟩
  have h4 : t * (d ^ 2 - 1) + 1 ≤ (Real.sqrt (1 - t) + d * Real.sqrt (1 - s)) ^ 2 ↔
      s + t - 1 ≤ (2 / d) * Real.sqrt ((1 - s) * (1 - t)) := by
    rw [add_sq, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht1), Real.sq_sqrt (sub_nonneg.mpr hs1),
      Real.sqrt_mul (sub_nonneg.mpr hs1)]
    have halg : (1 - t + d ^ 2 * (1 - s) + 2 * Real.sqrt (1 - t) * (d * Real.sqrt (1 - s))) -
          (t * (d ^ 2 - 1) + 1) =
        d ^ 2 * ((2 / d) * (Real.sqrt (1 - s) * Real.sqrt (1 - t)) - (s + t - 1)) := by
      field_simp [hd_pos.ne']; ring
    have hd2_pos : 0 < d ^ 2 := pow_pos hd_pos 2
    exact ⟨fun h ↦ by
        have h' : 0 ≤ d ^ 2 * ((2 / d) * (Real.sqrt (1 - s) * Real.sqrt (1 - t)) - (s + t - 1)) :=
          by linarith
        linarith [nonneg_of_mul_nonneg_right h' hd2_pos],
      fun h ↦ by linarith [mul_nonneg hd2_pos.le (sub_nonneg.mpr h)]⟩
  exact h1.trans (h2.trans (h3.trans h4))

/-- Membership characterization for `compatibilityRegionMeterChannel Q`. -/
theorem mem_compatibilityRegionMeterChannel_iff {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) (s t : ℝ) :
    (s, t) ∈ compatibilityRegionMeterChannel Q ↔
      0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        s + t - 1 ≤ (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t)) := by
  rw [mem_compatibilityRegionMeterChannel]
  exact ⟨fun ⟨h1, h2, h3, h4, hc⟩ ↦ ⟨h1, h2, h3, h4, (thm_main hcard hQ h1 h2 h3 h4).mp hc⟩,
    fun ⟨h1, h2, h3, h4, hi⟩ ↦ ⟨h1, h2, h3, h4, (thm_main hcard hQ h1 h2 h3 h4).mpr hi⟩⟩

/-- Membership characterization for `extCompatibilityRegionMeterChannel Q`. -/
theorem mem_extCompatibilityRegionMeterChannel_iff {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) (s t : ℝ) :
    (s, t) ∈ extCompatibilityRegionMeterChannel Q ↔
      m₁ (Fintype.card n) ≤ s ∧ s ≤ 1 ∧ m₂ (Fintype.card n) ≤ t ∧ t ≤ 1 ∧
        sMin (Fintype.card n) t ≤ s ∧ s ≤ sMax (Fintype.card n) t := by
  rw [mem_extCompatibilityRegionMeterChannel]
  exact ⟨fun ⟨h1, h2, h3, h4, hc⟩ ↦
      ⟨h1, h2, h3, h4, (isCompatibleMeterChannel_iff_sMin_le_sMax hcard hQ h3 h4).mp hc⟩,
    fun ⟨h1, h2, h3, h4, hb⟩ ↦
      ⟨h1, h2, h3, h4, (isCompatibleMeterChannel_iff_sMin_le_sMax hcard hQ h3 h4).mpr hb⟩⟩

/-- The corner point `(m₁ d, m₂ d)` lies in `extCompatibilityRegionMeterChannel Q` iff `3 ≤ d`. -/
theorem corner_mem_extCompatibilityRegionMeterChannel_iff {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    (m₁ (Fintype.card n), m₂ (Fintype.card n)) ∈ extCompatibilityRegionMeterChannel Q ↔
      3 ≤ Fintype.card n := by
  rw [mem_extCompatibilityRegionMeterChannel_iff hcard hQ]
  have hm₁_1 : m₁ (Fintype.card n) ≤ 1 := (m₁_lt_zero hcard).le.trans zero_le_one
  have hm₂_1 : m₂ (Fintype.card n) ≤ 1 := (m₂_lt_zero hcard).le.trans zero_le_one
  refine ⟨fun ⟨_, _, _, _, hmin, _⟩ ↦ ?_, fun hd3 ↦ ⟨le_rfl, hm₁_1, le_rfl, hm₂_1, ?_,
      (m₁_lt_zero hcard).le.trans (sMax_nonneg hcard le_rfl hm₂_1)⟩⟩
  · by_contra hlt3; have hd2 : Fintype.card n = 2 := by omega
    rw [hd2, sMin_of_two, sMax_def, m₁_def, m₂_def] at hmin; norm_num at hmin
  · have hd3' : (3 : ℝ) ≤ Fintype.card n := by exact_mod_cast hd3
    exact (sMin_of_le hd3 ((m₂_lt_zero hcard).le.trans (div_nonneg (by linarith)
      (by linarith)))).le

/-- In qubit dimension (`Fintype.card n = 2`), `extCompatibilityRegionMeterChannel Q` is symmetric
under the reflection `s ↦ -s`. -/
theorem neg_fst_mem_extCompatibilityRegionMeterChannel_of_card_two {X n : Type*} [Fintype X]
    [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) (s t : ℝ) :
    (-s, t) ∈ extCompatibilityRegionMeterChannel Q ↔
      (s, t) ∈ extCompatibilityRegionMeterChannel Q := by
  have h2 : 2 ≤ Fintype.card n := by omega
  rw [mem_extCompatibilityRegionMeterChannel_iff h2 hQ,
    mem_extCompatibilityRegionMeterChannel_iff h2 hQ, hcard, sMin_of_two, m₁_def]; norm_num
  exact ⟨fun ⟨_, _, _, _, _, _⟩ ↦ ⟨by linarith, by linarith, ‹_›, ‹_›, by linarith, by linarith⟩,
    fun ⟨_, _, _, _, _, _⟩ ↦ ⟨by linarith, by linarith, ‹_›, ‹_›, by linarith, by linarith⟩⟩

/-- For `3 ≤ Fintype.card n`, `extCompatibilityRegionMeterChannel Q` is not symmetric under
`s ↦ -s` (even inside the admissible rectangle, e.g. at `(1 / (d - 1), 1 / 2)` vs `(m₁ d, 1 / 2)`).
-/
theorem not_symm_extCompatibilityRegionMeterChannel_of_three_le {X n : Type*} [Fintype X]
    [Fintype n] [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    ∃ s t : ℝ, (s, t) ∈ extCompatibilityRegionMeterChannel Q ∧
      (-s, t) ∉ extCompatibilityRegionMeterChannel Q := by
  let d : ℕ := Fintype.card n; have h2 : 2 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hcard
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hquad : (1 - (d : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2 + ((d : ℝ) ^ 2 - 2) * (1 / 2) + 1 =
      ((d : ℝ) ^ 2 + 1) / 4 := by ring
  refine ⟨1 / ((d : ℝ) - 1), 1 / 2, ?_, ?_⟩
  · rw [mem_extCompatibilityRegionMeterChannel_iff h2 hQ]
    have hs0 : 0 ≤ 1 / ((d : ℝ) - 1) := div_nonneg zero_le_one hd1_pos.le
    have hs_half : 1 / ((d : ℝ) - 1) ≤ (1 / 2 : ℝ) :=
      (div_le_div_iff₀ hd1_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    have hhalf_max : (1 / 2 : ℝ) ≤ sMax d (1 / 2) := by
      rw [sMax_def, hquad]
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (((d : ℝ) ^ 2 + 1) / 4) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      exact (show (1 / 2 : ℝ) = (1 / (d : ℝ) ^ 2) * ((d : ℝ) ^ 2 / 2) by
        field_simp [hd_pos.ne']).trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact ⟨(m₁_lt_zero h2).le.trans hs0, hs_half.trans (by norm_num), (m₂_lt_zero h2).le.trans
      (by norm_num), by norm_num, (sMin_nonpos h2 (by norm_num)).trans hs0, hs_half.trans hhalf_max⟩
  · rw [mem_extCompatibilityRegionMeterChannel_iff h2 hQ]; rintro ⟨_, _, _, _, hmin, _⟩
    have hgt : ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) < 1 / 2 :=
      (div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    have hbound : Real.sqrt (((d : ℝ) ^ 2 + 1) / 4) <
        (d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1)) - (1 - 1 / 2) :=
      (Real.sqrt_lt (by positivity) (by
        rw [show (d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1)) - (1 - (1 / 2 : ℝ)) =
          ((d : ℝ) ^ 2 - (d : ℝ) + 1) / (2 * ((d : ℝ) - 1)) by field_simp [hd1_pos.ne']; ring]
        exact div_nonneg (by nlinarith) (by linarith))).mpr (by
        have hdiff : ((d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1)) - (1 - (1 / 2 : ℝ))) ^ 2 -
            ((d : ℝ) ^ 2 + 1) / 4 = (d : ℝ) ^ 2 / (4 * ((d : ℝ) - 1) ^ 2) := by
          field_simp [hd1_pos.ne']; ring
        linarith [show 0 < (d : ℝ) ^ 2 / (4 * ((d : ℝ) - 1) ^ 2) by positivity])
    have hlt_sMin : -(1 / ((d : ℝ) - 1)) < sMin d (1 / 2) := by
      rw [sMin_def, tThresh_of_ge hgt.le, hquad, ← show -(2 / (d : ℝ) ^ 2) *
          ((d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1))) = -(1 / ((d : ℝ) - 1)) by
        field_simp [hd_pos.ne', hd1_pos.ne']]
      exact mul_lt_mul_of_neg_left (by linarith) (neg_lt_zero.mpr (by positivity))
    linarith

/-- For `3 ≤ Fintype.card n`, `extCompatibilityRegionMeterChannel Q` is not symmetric under the
coordinate swap `(s, t) ↦ (t, s)` (witnessed by `(m₁ d, m₂ d)`). -/
theorem not_swap_extCompatibilityRegionMeterChannel_of_three_le {X n : Type*} [Fintype X]
    [Fintype n] [DecidableEq n] (hcard : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    ∃ s t : ℝ, (s, t) ∈ extCompatibilityRegionMeterChannel Q ∧
      (t, s) ∉ extCompatibilityRegionMeterChannel Q := by
  have h2 : 2 ≤ Fintype.card n := by omega
  refine ⟨m₁ (Fintype.card n), m₂ (Fintype.card n),
    (corner_mem_extCompatibilityRegionMeterChannel_iff h2 hQ).mpr hcard, ?_⟩
  rw [mem_extCompatibilityRegionMeterChannel]; rintro ⟨_, _, hle, _⟩
  exact absurd hle (not_le_of_gt (m₁_lt_m₂ h2))

end MainTheorems

end Papers.arxiv_2502_19871
