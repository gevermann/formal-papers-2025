module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.ExcisedCompactness
public import TauCeti.Analysis.Fredholm.CompactPerturbation

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Remark 2: Excised Integral Operators, Compactness, and Fredholm Index Zero

This module formalizes **Remark 2** (`main.tex:1799`) of S. V. Gryshchuk and S. A. Plaksa,
"A hypercomplex method for solving piecewise continuous biharmonic problem in domains with corner
points" (`arXiv:2504.17351v1`), under standard Lean axioms.

Replacing circle integration along `Γ = sphere 0 1` by integration over the excised contour
`Γ \ Γ_δ⟨X⟩` for `0 < δ < mathcalR0 X / 4` (extending `f : ↥(sphere 0 1 \ Γ_δ⟨X⟩) →ᵇ ℝ` by
zero on `Γ_δ⟨X⟩` inside the singular and Schwarz integrals), the four excised singular integral
operators and the rank-`≤ 1` Schwarz constant term map `C_b(Γ \ Γ_δ⟨X⟩; ℝ)` compactly into
itself. Consequently, the coupled excised integral system operator is Fredholm of index `0` on
`(↥(excisedContourOpen X δ) →ᵇ ℝ) × (↥(excisedContourOpen X δ) →ᵇ ℝ)`.

## Main declarations

* `excisedSchwarzConstCLM`: the rank-`≤ 1` continuous linear operator
  `f ↦ BoundedContinuousFunction.const _ (schwarzConst (excisedZeroExt f)).re` and its
  compactness (`isCompactOperator_excisedSchwarzConstCLM`).
* `excisedSystemKernelOp`, `excisedSystemOperator`: continuous linear realizations of the
  off-diagonal compact operator `K_sys` and the full coupled system operator
  `T_sys = (1 / 2 : ℝ) • 1 + K_sys` matching `SolvesBiharmonicIntegralSystem`
  (`\eqref{BVC13-circCorPo}`).
* `remark2_excisedSystemOperator_isFredholm`: **Remark 2** (`main.tex:1799`), constructing the
  excised singular integral operators and proving compactness of each component operator and
  `K_sys`, `ContinuousLinearMap.IsFredholm T_sys`, and `ContinuousLinearMap.index T_sys = 0`
  under the Lemma 10 geometric/regularity hypotheses.

## Source correspondence

Formalizes Remark 2 (`main.tex:1799`) of `main.tex`
(`arXiv:2504.17351v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real BoundedContinuousFunction

/-! ### Section 1: Compactness of the Excised Schwarz Constant Term -/

section ExcisedSchwarz

private def excisedSchwarzFunctional {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) :
    (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ] ℝ :=
  let lm : (↥(excisedContourOpen X δ) →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ (schwarzConst (excisedZeroExt f)).re
      map_add' := fun f g ↦ by
        simp only [schwarzConst_re]
        have hf := circleIntegrable_excisedZeroExt f
        have hg := circleIntegrable_excisedZeroExt g
        rw [show excisedZeroExt (f + g) = fun S ↦ excisedZeroExt f S + excisedZeroExt g S from
          funext (excisedZeroExt_add f g), Real.circleAverage_fun_add hf hg]
        ring
      map_smul' := fun c f ↦ by
        simp only [schwarzConst_re, RingHom.id_apply, smul_eq_mul]
        rw [show excisedZeroExt (c • f) = fun S ↦ c * excisedZeroExt f S from
          funext (excisedZeroExt_smul c f)]
        have hsm := Real.circleAverage_fun_smul (a := c) (f := excisedZeroExt f) (c := 0) (R := 1)
        simp only [smul_eq_mul] at hsm
        rw [hsm]; ring }
  lm.mkContinuous (1 / 2 : ℝ) fun f ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, lm, Real.norm_eq_abs, schwarzConst_re]
    have hbd : |Real.circleAverage (excisedZeroExt f) 0 1| ≤ ‖f‖ := by
      have h1 : |Real.circleAverage (excisedZeroExt f) 0 1| ≤
          Real.circleAverage (fun S ↦ |excisedZeroExt f S|) 0 1 :=
        Real.abs_circleAverage_le_circleAverage_abs
      have h2 : Real.circleAverage (fun S ↦ |excisedZeroExt f S|) 0 1 ≤ ‖f‖ :=
        Real.circleAverage_mono_on_of_le_circle (circleIntegrable_excisedZeroExt f).abs
          fun S _ ↦ abs_excisedZeroExt_le_norm f S
      exact h1.trans h2
    calc |Real.circleAverage (excisedZeroExt f) 0 1 / 2|
        = |Real.circleAverage (excisedZeroExt f) 0 1| / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ ‖f‖ / 2 := div_le_div_of_nonneg_right hbd zero_le_two
      _ = (1 / 2 : ℝ) * ‖f‖ := by ring

private def excisedConstInclusion {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) :
    ℝ →L[ℝ] (↥(excisedContourOpen X δ) →ᵇ ℝ) :=
  let lm : ℝ →ₗ[ℝ] (↥(excisedContourOpen X δ) →ᵇ ℝ) :=
    { toFun := fun r ↦ BoundedContinuousFunction.const _ r
      map_add' := fun a b ↦ by ext x; simp
      map_smul' := fun c a ↦ by ext x; simp }
  lm.mkContinuous 1 fun r ↦ by
    rw [one_mul]
    exact BoundedContinuousFunction.norm_const_le r

/-- Rank-`≤ 1` continuous linear operator sending `f : ↥(excisedContourOpen X δ) →ᵇ ℝ` to the
constant function `(schwarzConst (excisedZeroExt f)).re`. -/
def excisedSchwarzConstCLM {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) :
    (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ] (↥(excisedContourOpen X δ) →ᵇ ℝ) :=
  (excisedConstInclusion X δ).comp (excisedSchwarzFunctional X δ)

theorem excisedSchwarzConstCLM_apply {m : ℕ} (X : Fin m → ℂ) (δ : ℝ)
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) (x : ↥(excisedContourOpen X δ)) :
    excisedSchwarzConstCLM X δ f x = (schwarzConst (excisedZeroExt f)).re := by
  simp [excisedSchwarzConstCLM, excisedConstInclusion, excisedSchwarzFunctional]

/-- The rank-`≤ 1` Schwarz constant operator `excisedSchwarzConstCLM` factors through `ℝ` and is
therefore compact (`IsCompactOperator`). -/
theorem isCompactOperator_excisedSchwarzConstCLM {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) :
    IsCompactOperator (excisedSchwarzConstCLM X δ) := by
  change IsCompactOperator ⇑(excisedSchwarzConstCLM X δ).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (excisedSchwarzConstCLM X δ).toLinearMap zero_lt_one]
  let S : Set (↥(excisedContourOpen X δ) →ᵇ ℝ) :=
    (excisedConstInclusion X δ) '' Metric.closedBall (0 : ℝ) (1 / 2)
  have hS_comp : IsCompact S := (isCompact_closedBall (0 : ℝ) (1 / 2)).image
    (excisedConstInclusion X δ).continuous
  have himg_sub : (excisedSchwarzConstCLM X δ) '' Metric.closedBall 0 1 ⊆ S := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨(excisedSchwarzFunctional X δ) f, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖(excisedSchwarzFunctional X δ) f‖
        ≤ ‖excisedSchwarzFunctional X δ‖ * ‖f‖ :=
          (excisedSchwarzFunctional X δ).le_opNorm f
      _ ≤ (1 / 2 : ℝ) * 1 := by
          have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
          have hfn : ‖excisedSchwarzFunctional X δ‖ ≤ 1 / 2 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun g ↦ ?_
            simp only [excisedSchwarzFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
              AddHom.coe_mk, Real.norm_eq_abs, schwarzConst_re]
            have h1 : |Real.circleAverage (excisedZeroExt g) 0 1| ≤
                Real.circleAverage (fun S ↦ |excisedZeroExt g S|) 0 1 :=
              Real.abs_circleAverage_le_circleAverage_abs
            have h2 : Real.circleAverage (fun S ↦ |excisedZeroExt g S|) 0 1 ≤ ‖g‖ :=
              Real.circleAverage_mono_on_of_le_circle (circleIntegrable_excisedZeroExt g).abs
                fun S _ ↦ abs_excisedZeroExt_le_norm g S
            calc |Real.circleAverage (excisedZeroExt g) 0 1 / 2|
                = |Real.circleAverage (excisedZeroExt g) 0 1| / 2 := by
                    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ ≤ ‖g‖ / 2 := div_le_div_of_nonneg_right (h1.trans h2) zero_le_two
              _ = (1 / 2 : ℝ) * ‖g‖ := by ring
          exact mul_le_mul hfn hf1 (norm_nonneg f) (by norm_num)
      _ = 1 / 2 := mul_one _
  exact hS_comp.of_isClosed_subset isClosed_closure
    (hS_comp.isClosed.closure_subset_iff.mpr himg_sub)

end ExcisedSchwarz

/-! ### Section 2: Remark 2 — Compactness and Fredholm Index Zero of the Excised System -/

section Remark2Fredholm

private lemma kernelOmega1_excised_eq {m : ℕ} {X : Fin m → ℂ} {δ : ℝ} (σ σ'Γ : ℂ → ℂ)
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) (S T : ℂ) :
    kernelOmega1 (excisedZeroExt f) σ σ'Γ S T =
      (excisedZeroExt f S : ℂ) * kernelOmega1 (fun _ ↦ 1) σ σ'Γ S T := by
  simp only [kernelOmega1_apply, Complex.ofReal_one, one_mul]

private lemma kernelOmega2_excised_eq {m : ℕ} {X : Fin m → ℂ} {δ : ℝ} (σ σ'Γ : ℂ → ℂ)
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) (S T : ℂ) :
    kernelOmega2 (excisedZeroExt f) σ σ'Γ S T =
      (excisedZeroExt f S : ℂ) * kernelOmega2 (fun _ ↦ 1) σ σ'Γ S T := by
  simp only [kernelOmega2_apply, Complex.ofReal_one]; ring

/-- Componentwise coupled excised integral system operator on
`C_b(Γ \ Γ_δ⟨X⟩; ℝ) × C_b(Γ \ Γ_δ⟨X⟩; ℝ)` built from three real continuous linear operators
representing `Re I[Ω₁]`, `Im I[Ω₂]`, and `Re I[Ω₂]`. -/
def excisedSystemKernelOp {m : ℕ} (X : Fin m → ℂ) (δ : ℝ)
    (K₁ K₂Im K₂Re : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ]
      (↥(excisedContourOpen X δ) →ᵇ ℝ)) :
    ((↥(excisedContourOpen X δ) →ᵇ ℝ) × (↥(excisedContourOpen X δ) →ᵇ ℝ)) →L[ℝ]
      ((↥(excisedContourOpen X δ) →ᵇ ℝ) × (↥(excisedContourOpen X δ) →ᵇ ℝ)) :=
  (ContinuousLinearMap.inl ℝ _ _).comp
      ((K₁ - (2 : ℝ) • K₂Im + excisedSchwarzConstCLM X δ).comp
          (ContinuousLinearMap.fst ℝ _ _) -
        ((2 : ℝ) • K₂Re).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (ContinuousLinearMap.inr ℝ _ _).comp
      ((-((2 : ℝ) • K₂Re)).comp (ContinuousLinearMap.fst ℝ _ _) +
        (K₁ + (2 : ℝ) • K₂Im + excisedSchwarzConstCLM X δ).comp
          (ContinuousLinearMap.snd ℝ _ _))

/-- The full coupled excised system operator `(1 / 2 : ℝ) • id + K_sys` corresponding to the left
hand side of `\eqref{BVC13-circCorPo}` on `C_b(Γ \ Γ_δ⟨X⟩; ℝ) × C_b(Γ \ Γ_δ⟨X⟩; ℝ)`. -/
def excisedSystemOperator {m : ℕ} (X : Fin m → ℂ) (δ : ℝ)
    (K₁ K₂Im K₂Re : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ]
      (↥(excisedContourOpen X δ) →ᵇ ℝ)) :
    ((↥(excisedContourOpen X δ) →ᵇ ℝ) × (↥(excisedContourOpen X δ) →ᵇ ℝ)) →L[ℝ]
      ((↥(excisedContourOpen X δ) →ᵇ ℝ) × (↥(excisedContourOpen X δ) →ᵇ ℝ)) :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _ + excisedSystemKernelOp X δ K₁ K₂Im K₂Re

theorem excisedSystemOperator_apply {m : ℕ} (X : Fin m → ℂ) (δ : ℝ)
    (K₁ K₂Im K₂Re : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ]
      (↥(excisedContourOpen X δ) →ᵇ ℝ))
    (p : (↥(excisedContourOpen X δ) →ᵇ ℝ) × (↥(excisedContourOpen X δ) →ᵇ ℝ))
    (x : ↥(excisedContourOpen X δ)) :
    (excisedSystemOperator X δ K₁ K₂Im K₂Re p).1 x =
      (1 / 2 : ℝ) * p.1 x + K₁ p.1 x - 2 * K₂Im p.1 x - 2 * K₂Re p.2 x +
        (schwarzConst (excisedZeroExt p.1)).re ∧
    (excisedSystemOperator X δ K₁ K₂Im K₂Re p).2 x =
      (1 / 2 : ℝ) * p.2 x + K₁ p.2 x + 2 * K₂Im p.2 x - 2 * K₂Re p.1 x +
        (schwarzConst (excisedZeroExt p.2)).re := by
  rw [excisedSystemOperator, excisedSystemKernelOp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.id_apply, add_apply, sub_apply, smul_apply, neg_apply, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_zero, zero_add, smul_eq_mul,
    excisedSchwarzConstCLM_apply]
  constructor <;> ring

private lemma isCompactOperator_comp_right {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : F →L[ℝ] G} (hA : IsCompactOperator A) (B : E →L[ℝ] F) :
    IsCompactOperator (A.comp B) := by
  rw [ContinuousLinearMap.coe_comp]
  exact hA.comp_clm B

private lemma isCompactOperator_comp_left {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : F →L[ℝ] G) {B : E →L[ℝ] F} (hB : IsCompactOperator B) :
    IsCompactOperator (A.comp B) := by
  rw [ContinuousLinearMap.coe_comp]
  exact hB.clm_comp A

private lemma isCompactOperator_add_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : E →L[ℝ] F} (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    IsCompactOperator (A + B) := by
  change IsCompactOperator (⇑A + ⇑B)
  exact hA.add hB

private lemma isCompactOperator_sub_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : E →L[ℝ] F} (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    IsCompactOperator (A - B) := by
  change IsCompactOperator (⇑A - ⇑B)
  exact hA.sub hB

private lemma isCompactOperator_smul_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {A : E →L[ℝ] F} (hA : IsCompactOperator A) :
    IsCompactOperator (c • A) := by
  change IsCompactOperator (c • ⇑A)
  exact hA.smul c

private lemma isCompactOperator_neg_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] F} (hA : IsCompactOperator A) :
    IsCompactOperator (-A) := by
  change IsCompactOperator (-⇑A)
  exact hA.neg

private lemma isCompactOperator_excisedSystemKernelOp {m : ℕ} (X : Fin m → ℂ) (δ : ℝ)
    {K₁ K₂Im K₂Re : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ]
      (↥(excisedContourOpen X δ) →ᵇ ℝ)}
    (hK₁ : IsCompactOperator K₁) (hK₂Im : IsCompactOperator K₂Im)
    (hK₂Re : IsCompactOperator K₂Re) :
    IsCompactOperator (excisedSystemKernelOp X δ K₁ K₂Im K₂Re) := by
  let E := ↥(excisedContourOpen X δ) →ᵇ ℝ
  have hS₀ : IsCompactOperator (excisedSchwarzConstCLM X δ) :=
    isCompactOperator_excisedSchwarzConstCLM X δ
  have heq1 : IsCompactOperator
      ((K₁ - (2 : ℝ) • K₂Im + excisedSchwarzConstCLM X δ).comp
          (ContinuousLinearMap.fst ℝ E E) -
        ((2 : ℝ) • K₂Re).comp (ContinuousLinearMap.snd ℝ E E)) :=
    isCompactOperator_sub_clm
      (isCompactOperator_comp_right
        (isCompactOperator_add_clm
          (isCompactOperator_sub_clm hK₁ (isCompactOperator_smul_clm 2 hK₂Im)) hS₀) _)
      (isCompactOperator_comp_right (isCompactOperator_smul_clm 2 hK₂Re) _)
  have heq3 : IsCompactOperator
      ((-((2 : ℝ) • K₂Re)).comp (ContinuousLinearMap.fst ℝ E E) +
        (K₁ + (2 : ℝ) • K₂Im + excisedSchwarzConstCLM X δ).comp
          (ContinuousLinearMap.snd ℝ E E)) :=
    isCompactOperator_add_clm
      (isCompactOperator_comp_right (isCompactOperator_neg_clm
        (isCompactOperator_smul_clm 2 hK₂Re)) _)
      (isCompactOperator_comp_right
        (isCompactOperator_add_clm
          (isCompactOperator_add_clm hK₁ (isCompactOperator_smul_clm 2 hK₂Im)) hS₀) _)
  exact isCompactOperator_add_clm
    (isCompactOperator_comp_left (ContinuousLinearMap.inl ℝ E E) heq1)
    (isCompactOperator_comp_left (ContinuousLinearMap.inr ℝ E E) heq3)

private lemma exists_excisedKernelOmega1Op {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {r₀ δ β₀ C_unit : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ) (hδ_lt : δ < mathcalR0 X / 4)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_lt : β₀ < 1) (hC_nn : 0 ≤ C_unit)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (h1_pt : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
      ‖kernelOmega1 (fun _ ↦ 1) σ σ'Γ S T‖ ≤ (C_unit / (mathcalR X S) ^ β₀) *
        min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
          cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1)
    (h1_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
      ‖kernelOmega1 (fun _ ↦ 1) σ σ'Γ S T - kernelOmega1 (fun _ ↦ 1) σ σ'Γ S Z₀‖ ≤
        (C_unit / ((mathcalR X S) ^ β₀ * (mathcalR X Z₀) ^ β₀)) *
          min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
            cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
          (‖T - Z₀‖ / ‖S - Z₀‖)) :
    ∃ K₁ : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ] (↥(excisedContourOpen X δ) →ᵇ ℝ),
      (∀ f (x : ↥(excisedContourOpen X δ)),
        K₁ f x = (cauchyBoundaryPV (kernelOmega1 (excisedZeroExt f) σ σ'Γ) x.1).re) ∧
      IsCompactOperator K₁ := by
  have h1_add : ∀ f g : ↥(excisedContourOpen X δ) →ᵇ ℝ, ∀ S T : ℂ,
      kernelOmega1 (excisedZeroExt (f + g)) σ σ'Γ S T =
        kernelOmega1 (excisedZeroExt f) σ σ'Γ S T +
          kernelOmega1 (excisedZeroExt g) σ σ'Γ S T := fun f g S T ↦ by
    simp only [kernelOmega1_apply, excisedZeroExt_add, Complex.ofReal_add]; ring
  have h1_smul : ∀ (c : ℝ) (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) (S T : ℂ),
      kernelOmega1 (excisedZeroExt (c • f)) σ σ'Γ S T =
        (c : ℂ) * kernelOmega1 (excisedZeroExt f) σ σ'Γ S T := fun c f S T ↦ by
    simp only [kernelOmega1_apply, excisedZeroExt_smul, Complex.ofReal_mul]; ring
  have h1_meas : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ),
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ kernelOmega1 (excisedZeroExt f) σ σ'Γ (circleMap 0 1 θ) T)
        volume := fun f T _ ↦
    aestronglyMeasurable_kernelOmega1_of_aestronglyMeasurable (X := X)
      (aestronglyMeasurable_excisedZeroExt_circleMap f) hσ_cont hσ'Γ_cont T
  have h1_pt' : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ),
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
        ‖kernelOmega1 (excisedZeroExt f) σ σ'Γ S T‖ ≤
          ‖f‖ * ‖kernelOmega1 (fun _ ↦ 1) σ σ'Γ S T‖ := fun f S _ T _ _ ↦ by
    rw [kernelOmega1_excised_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_excisedZeroExt_le_norm f S) (norm_nonneg _)
  have h1_diff' : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ),
      ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ → S ≠ T₀ →
        ‖kernelOmega1 (excisedZeroExt f) σ σ'Γ S T -
            kernelOmega1 (excisedZeroExt f) σ σ'Γ S T₀‖ ≤
          ‖f‖ * ‖kernelOmega1 (fun _ ↦ 1) σ σ'Γ S T -
            kernelOmega1 (fun _ ↦ 1) σ σ'Γ S T₀‖ := fun f T₀ _ T _ S _ _ _ ↦ by
    rw [kernelOmega1_excised_eq, kernelOmega1_excised_eq, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_excisedZeroExt_le_norm f S) (norm_nonneg _)
  exact isCompactOperator_of_excisedCauchy hm hX hX_inj hr₀_pos hδ_pos hδ_lt hβ₀_nn hβ₀_lt
    hC_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
    (kernelOmega1 (fun _ ↦ 1) σ σ'Γ) (fun ψ S T ↦ kernelOmega1 ψ σ σ'Γ S T) h1_add h1_smul
    h1_meas h1_pt' h1_diff' h1_pt h1_diff Complex.re (fun x y ↦ Complex.add_re x y)
    (fun c x ↦ by simp) Complex.continuous_re Complex.abs_re_le_norm

private lemma exists_excisedKernelOmega2Op {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {r₀ δ β₀ C_unit : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ) (hδ_lt : δ < mathcalR0 X / 4)
    (hβ₀_nn : 0 ≤ β₀) (hβ₀_lt : β₀ < 1) (hC_nn : 0 ≤ C_unit)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (h2_pt : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
      ‖kernelOmega2 (fun _ ↦ 1) σ σ'Γ S T‖ ≤ (C_unit / (mathcalR X S) ^ β₀) *
        min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
          cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1)
    (h2_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
      ‖kernelOmega2 (fun _ ↦ 1) σ σ'Γ S T - kernelOmega2 (fun _ ↦ 1) σ σ'Γ S Z₀‖ ≤
        (C_unit / ((mathcalR X S) ^ β₀ * (mathcalR X Z₀) ^ β₀)) *
          min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
            cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
          (‖T - Z₀‖ / ‖S - Z₀‖)) :
    (∃ K₂Im : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ] (↥(excisedContourOpen X δ) →ᵇ ℝ),
      (∀ f (x : ↥(excisedContourOpen X δ)),
        K₂Im f x = (cauchyBoundaryPV (kernelOmega2 (excisedZeroExt f) σ σ'Γ) x.1).im) ∧
      IsCompactOperator K₂Im) ∧
    (∃ K₂Re : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ] (↥(excisedContourOpen X δ) →ᵇ ℝ),
      (∀ f (x : ↥(excisedContourOpen X δ)),
        K₂Re f x = (cauchyBoundaryPV (kernelOmega2 (excisedZeroExt f) σ σ'Γ) x.1).re) ∧
      IsCompactOperator K₂Re) := by
  have h2_add : ∀ f g : ↥(excisedContourOpen X δ) →ᵇ ℝ, ∀ S T : ℂ,
      kernelOmega2 (excisedZeroExt (f + g)) σ σ'Γ S T =
        kernelOmega2 (excisedZeroExt f) σ σ'Γ S T +
          kernelOmega2 (excisedZeroExt g) σ σ'Γ S T := fun f g S T ↦ by
    simp only [kernelOmega2_apply, excisedZeroExt_add, Complex.ofReal_add]; ring
  have h2_smul : ∀ (c : ℝ) (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) (S T : ℂ),
      kernelOmega2 (excisedZeroExt (c • f)) σ σ'Γ S T =
        (c : ℂ) * kernelOmega2 (excisedZeroExt f) σ σ'Γ S T := fun c f S T ↦ by
    simp only [kernelOmega2_apply, excisedZeroExt_smul, Complex.ofReal_mul]; ring
  have h2_meas : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ),
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ kernelOmega2 (excisedZeroExt f) σ σ'Γ (circleMap 0 1 θ) T)
        volume := fun f T _ ↦
    aestronglyMeasurable_kernelOmega2_of_aestronglyMeasurable (X := X)
      (aestronglyMeasurable_excisedZeroExt_circleMap f) hσ_cont hσ'Γ_cont T
  have h2_pt' : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ),
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
        ‖kernelOmega2 (excisedZeroExt f) σ σ'Γ S T‖ ≤
          ‖f‖ * ‖kernelOmega2 (fun _ ↦ 1) σ σ'Γ S T‖ := fun f S _ T _ _ ↦ by
    rw [kernelOmega2_excised_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_excisedZeroExt_le_norm f S) (norm_nonneg _)
  have h2_diff' : ∀ (f : ↥(excisedContourOpen X δ) →ᵇ ℝ),
      ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ → S ≠ T₀ →
        ‖kernelOmega2 (excisedZeroExt f) σ σ'Γ S T -
            kernelOmega2 (excisedZeroExt f) σ σ'Γ S T₀‖ ≤
          ‖f‖ * ‖kernelOmega2 (fun _ ↦ 1) σ σ'Γ S T -
            kernelOmega2 (fun _ ↦ 1) σ σ'Γ S T₀‖ := fun f T₀ _ T _ S _ _ _ ↦ by
    rw [kernelOmega2_excised_eq, kernelOmega2_excised_eq, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_excisedZeroExt_le_norm f S) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · exact isCompactOperator_of_excisedCauchy hm hX hX_inj hr₀_pos hδ_pos hδ_lt hβ₀_nn hβ₀_lt
      hC_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
      (kernelOmega2 (fun _ ↦ 1) σ σ'Γ) (fun ψ S T ↦ kernelOmega2 ψ σ σ'Γ S T) h2_add h2_smul
      h2_meas h2_pt' h2_diff' h2_pt h2_diff Complex.im (fun x y ↦ Complex.add_im x y)
      (fun c x ↦ by simp) Complex.continuous_im Complex.abs_im_le_norm
  · exact isCompactOperator_of_excisedCauchy hm hX hX_inj hr₀_pos hδ_pos hδ_lt hβ₀_nn hβ₀_lt
      hC_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
      (kernelOmega2 (fun _ ↦ 1) σ σ'Γ) (fun ψ S T ↦ kernelOmega2 ψ σ σ'Γ S T) h2_add h2_smul
      h2_meas h2_pt' h2_diff' h2_pt h2_diff Complex.re (fun x y ↦ Complex.add_re x y)
      (fun c x ↦ by simp) Complex.continuous_re Complex.abs_re_le_norm

private lemma fredholm_half_id_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : E →L[ℝ] E} (hK : IsCompactOperator K) :
    ContinuousLinearMap.IsFredholm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + K) ∧
      ContinuousLinearMap.index ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + K) = 0 := by
  have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have heq : (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E + K =
      (1 / 2 : ℝ) • ((1 : E →L[ℝ] E) + (2 : ℝ) • K) := by
    ext p
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, one_apply_eq_self,
      smul_add, smul_smul]
    norm_num
  have h2K : IsCompactOperator ((2 : ℝ) • K) := isCompactOperator_smul_clm 2 hK
  rw [heq]
  refine ⟨(TauCeti.isFredholm_one_add h2K).smul hhalf_ne, ?_⟩
  rw [ContinuousLinearMap.index_smul _ hhalf_ne]
  exact ContinuousLinearMap.index_one_add_eq_zero h2K

/-- **Remark 2 (`main.tex:1799`)**: for every `0 < δ < mathcalR0 X / 4` under Conditions (a)–(c)
of Lemma 10, the excised singular integral operators `K₁` (`Re I[Ω₁]`), `K₂Im` (`Im I[Ω₂]`),
`K₂Re` (`Re I[Ω₂]`), and the excised Schwarz constant operator `excisedSchwarzConstCLM` are compact
continuous linear operators on `C_b(Γ \ Γ_δ⟨X⟩; ℝ)`. Consequently, the coupled excised integral
system operator `excisedSystemOperator X δ K₁ K₂Im K₂Re` (realizing `\eqref{BVC13-circCorPo}` with
zero-extended densities on `Γ \ Γ_δ⟨X⟩`) is a compact perturbation of `(1 / 2 : ℝ) • 1`, hence
Fredholm of index `0`. -/
theorem remark2_excisedSystemOperator_isFredholm {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β : Fin m → ℝ} {r₀ c₁ c₂ δ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_sub : IsSubadditiveOnPos ω₁') (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁)
    (hδ_pos : 0 < δ) (hδ_lt : δ < mathcalR0 X / 4) :
    ∃ (K₁ K₂Im K₂Re : (↥(excisedContourOpen X δ) →ᵇ ℝ) →L[ℝ]
        (↥(excisedContourOpen X δ) →ᵇ ℝ)),
      (∀ f (x : ↥(excisedContourOpen X δ)),
        K₁ f x = (cauchyBoundaryPV (kernelOmega1 (excisedZeroExt f) σ σ'Γ) x.1).re ∧
        K₂Im f x = (cauchyBoundaryPV (kernelOmega2 (excisedZeroExt f) σ σ'Γ) x.1).im ∧
        K₂Re f x = (cauchyBoundaryPV (kernelOmega2 (excisedZeroExt f) σ σ'Γ) x.1).re) ∧
      IsCompactOperator K₁ ∧ IsCompactOperator K₂Im ∧ IsCompactOperator K₂Re ∧
      IsCompactOperator (excisedSystemKernelOp X δ K₁ K₂Im K₂Re) ∧
      ContinuousLinearMap.IsFredholm (excisedSystemOperator X δ K₁ K₂Im K₂Re) ∧
      ContinuousLinearMap.index (excisedSystemOperator X δ K₁ K₂Im K₂Re) = 0 ∧
      (∀ (f₁ f₃ : ↥(excisedContourOpen X δ) →ᵇ ℝ) (x : ↥(excisedContourOpen X δ)),
        (excisedSystemOperator X δ K₁ K₂Im K₂Re (f₁, f₃)).1 x =
          (1 / 2 : ℝ) * (excisedZeroExt f₁) x.1 +
            (cauchyBoundaryPV (kernelOmega1 (excisedZeroExt f₁) σ σ'Γ) x.1).re -
            2 * (cauchyBoundaryPV (kernelOmega2 (excisedZeroExt f₁) σ σ'Γ) x.1).im -
            2 * (cauchyBoundaryPV (kernelOmega2 (excisedZeroExt f₃) σ σ'Γ) x.1).re +
            (schwarzConst (excisedZeroExt f₁)).re ∧
        (excisedSystemOperator X δ K₁ K₂Im K₂Re (f₁, f₃)).2 x =
          (1 / 2 : ℝ) * (excisedZeroExt f₃) x.1 +
            (cauchyBoundaryPV (kernelOmega1 (excisedZeroExt f₃) σ σ'Γ) x.1).re +
            2 * (cauchyBoundaryPV (kernelOmega2 (excisedZeroExt f₃) σ σ'Γ) x.1).im -
            2 * (cauchyBoundaryPV (kernelOmega2 (excisedZeroExt f₁) σ σ'Γ) x.1).re +
            (schwarzConst (excisedZeroExt f₃)).re) := by
  obtain ⟨hβ₀_nn, hβ₀_lt, C_unit, hC_nn, h1_pt, h1_diff, h2_pt, h2_diff⟩ :=
    exists_unit_kernel_bounds hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont hσ'Γ_ne
      hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁'_pos hω₁'_mono
      hω₁'_sub h_mod_near h_mod_far
  obtain ⟨K₁, hK₁_eq, hK₁_comp⟩ := exists_excisedKernelOmega1Op hm hX hX_inj hσ_cont hσ'Γ_cont
    hr₀_pos hδ_pos hδ_lt hβ₀_nn hβ₀_lt hC_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos
    hω₁'_mono hω₁'_bdd hω₁'_int h1_pt h1_diff
  obtain ⟨⟨K₂Im, hK₂Im_eq, hK₂Im_comp⟩, ⟨K₂Re, hK₂Re_eq, hK₂Re_comp⟩⟩ :=
    exists_excisedKernelOmega2Op hm hX hX_inj hσ_cont hσ'Γ_cont hr₀_pos hδ_pos hδ_lt hβ₀_nn
      hβ₀_lt hC_nn hω₁_pos hω₁_mono hω₁_bdd hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
      h2_pt h2_diff
  have hK_sys_comp : IsCompactOperator (excisedSystemKernelOp X δ K₁ K₂Im K₂Re) :=
    isCompactOperator_excisedSystemKernelOp X δ hK₁_comp hK₂Im_comp hK₂Re_comp
  obtain ⟨hFred_T, hIdx_T⟩ := fredholm_half_id_add hK_sys_comp
  refine ⟨K₁, K₂Im, K₂Re, fun f x ↦ ⟨hK₁_eq f x, hK₂Im_eq f x, hK₂Re_eq f x⟩,
    hK₁_comp, hK₂Im_comp, hK₂Re_comp, hK_sys_comp, hFred_T, hIdx_T, fun f₁ f₃ x ↦ ?_⟩
  obtain ⟨h1, h3⟩ := excisedSystemOperator_apply X δ K₁ K₂Im K₂Re (f₁, f₃) x
  dsimp only at h1 h3
  rw [hK₁_eq f₁ x, hK₂Im_eq f₁ x, hK₂Re_eq f₃ x] at h1
  rw [hK₁_eq f₃ x, hK₂Im_eq f₃ x, hK₂Re_eq f₁ x] at h3
  rw [excisedZeroExt_eq_of_mem f₁ x.2, excisedZeroExt_eq_of_mem f₃ x.2]
  exact ⟨h1, h3⟩

end Remark2Fredholm

end Papers.arxiv_2504_17351
