module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2511_11110.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Stationary Fields, Self-Similar Fields, and the Multi-Parameter Lamperti Transformation

This module formalizes multi-parameter stationary random fields, `Θ`-self-similar random fields on
the positive orthant `(0, ∞)^N`, stationary-increment random fields, the multi-parameter Lamperti
transformation, almost-sure sample-path continuity, proper-coordinate decompositions of functions
with vanishing rectangular increments, `Θ`-equivalence, boundary-condition uniqueness, and a smooth
non-degenerate stationary random field witness on `AddCircle (2 * π)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11110.PosOrthant`, `Papers.arxiv_2511_11110.expPos`,
  `Papers.arxiv_2511_11110.logPos`, `Papers.arxiv_2511_11110.expPosHomeomorph`, and
  `Papers.arxiv_2511_11110.expPosMeasurableEquiv`: positive orthant `(0, ∞)^N` and exponential
  coordinate homeomorphism / measurable equivalence with `Fin N → ℝ`.
* `Papers.arxiv_2511_11110.IsStationaryField`, `Papers.arxiv_2511_11110.IsSelfSimilarField`,
  `Papers.arxiv_2511_11110.lampertiTransform`, `Papers.arxiv_2511_11110.lampertiInv`, and
  `Papers.arxiv_2511_11110.lampertiEquiv`: stationary and `Θ`-self-similar finite-dimensional
  laws, multiplicative scaling (`isSelfSimilarField_iff_mul_scaling`), Lamperti correspondence
  (`IsStationaryField.lampertiTransform`, `IsSelfSimilarField.lampertiInv`), and corner decay in
  measure (`IsSelfSimilarField.tendstoInMeasure_coordSplice_neg_atTop`).
* `Papers.arxiv_2511_11110.fieldRectIncrement` and
  `Papers.arxiv_2511_11110.HasStationaryIncrements`: samplewise rectangular increments and
  anchored-increment equivalence (`hasStationaryIncrements_iff_anchored`).
* `Papers.arxiv_2511_11110.HasAEContinuousPaths`,
  `Papers.arxiv_2511_11110.FieldsIndistinguishable`,
  `Papers.arxiv_2511_11110.IsProperCoordDecomp`,
  `Papers.arxiv_2511_11110.IsNonemptyProperCoordDecomp`, and
  `Papers.arxiv_2511_11110.ThetaEquivalent`: path continuity, indistinguishability, proper
  coordinate decompositions, boundary recovery
  (`sum_neg_one_pow_coordSplice_zero_eq_of_isProperCoordDecomp`), and `Θ`-equivalence.
* `Papers.arxiv_2511_11110.harmonicStationaryField`: smooth stationary witness on
  `AddCircle (2 * π)` with non-vanishing rectangular increments.

## Source correspondence

* Definitions 2.3–2.5, Remark 2.6, Theorem 2.7 (`\label{defi:stationarity}`,
  `versio6.tex`, lines 154–188): `PosOrthant`, `IsStationaryField`, `IsSelfSimilarField`,
  `isSelfSimilarField_iff_mul_scaling`, `lampertiTransform`, `lampertiInv`.
* Definition 2.11, Remark 2.12, line 247 (`\label{defi:stationaryincrements}`, lines 219–247):
  `fieldRectIncrement`, `HasStationaryIncrements`,
  `hasStationaryIncrements_iff_anchored`, `HasAEContinuousPaths`, `FieldsIndistinguishable`.
* Definition 2.26, Lemma 4.2, Theorem 4.3 (`\label{defi:GH}`,
  lines 445–450, 1244–1246, 1270–1278): `IsSelfSimilarField.tendstoInMeasure_coordSplice_neg_atTop`,
  `IsNonemptyProperCoordDecomp`, `rectIncrement_eq_zero_iff_isNonemptyProperCoordDecomp`.
* Definition 4.7, Remark 4.9, Theorem 4.10 (`\label{defi:uniqueness}`, lines 1407–1421,
  1486–1496, 1532–1565): `IsProperCoordDecomp`,
  `rectIncrement_eq_zero_iff_isProperCoordDecomp`,
  `sum_neg_one_pow_coordSplice_zero_eq_of_isProperCoordDecomp`, `ThetaEquivalent`,
  `thetaEquivalent_iff_ae_isProperCoordDecomp`, `fieldsIndistinguishable_of_thetaEquivalent_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_11110

private theorem continuous_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ I, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a I ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem map_eq_of_comp_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : MeasureTheory.Measure Ω} {f g : Ω → α} {f' g' : Ω → β} {Φ : α → β}
    (hΦ : Measurable Φ) (hf : AEMeasurable f P) (hg : AEMeasurable g P) (hfg : P.map f = P.map g)
    (hf' : f' = Φ ∘ f) (hg' : g' = Φ ∘ g) : P.map f' = P.map g' := by
  rw [hf', hg', ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hf,
    ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hg, hfg]

/-! ### Exponential coordinate homeomorphism on the positive orthant -/

section PosOrthant

/-- The `N`-dimensional open positive orthant `(0, ∞)^N` modeled as `Fin N → Set.Ioi (0 : ℝ)`. -/
abbrev PosOrthant (N : ℕ) : Type := Fin N → Set.Ioi (0 : ℝ)

/-- Coordinatewise exponential map sending `t : Fin N → ℝ` to `(e^{t_1}, …, e^{t_N})` in
`PosOrthant N`. -/
noncomputable def expPos {N : ℕ} (t : Fin N → ℝ) : PosOrthant N :=
  fun i ↦ ⟨Real.exp (t i), Real.exp_pos (t i)⟩

theorem expPos_def {N : ℕ} (t : Fin N → ℝ) :
    expPos t = fun i ↦ ⟨Real.exp (t i), Real.exp_pos (t i)⟩ := by rfl

@[grind =] theorem expPos_apply {N : ℕ} (t : Fin N → ℝ) (i : Fin N) :
    expPos t i = ⟨Real.exp (t i), Real.exp_pos (t i)⟩ := by rfl

@[simp, grind =] theorem coe_expPos_apply {N : ℕ} (t : Fin N → ℝ) (i : Fin N) :
    (expPos t i : ℝ) = Real.exp (t i) := by rfl

/-- Coordinatewise natural logarithm sending `y : PosOrthant N` to `(log y_1, …, log y_N)` in
`Fin N → ℝ`. -/
noncomputable def logPos {N : ℕ} (y : PosOrthant N) : Fin N → ℝ := fun i ↦ Real.log (y i).1

theorem logPos_def {N : ℕ} (y : PosOrthant N) : logPos y = fun i ↦ Real.log (y i).1 := by rfl

@[simp, grind =] theorem logPos_apply {N : ℕ} (y : PosOrthant N) (i : Fin N) :
    logPos y i = Real.log (y i).1 := by rfl

@[simp, grind =] theorem logPos_expPos {N : ℕ} (t : Fin N → ℝ) : logPos (expPos t) = t := by
  ext i; exact Real.log_exp (t i)

@[simp, grind =] theorem expPos_logPos {N : ℕ} (y : PosOrthant N) : expPos (logPos y) = y := by
  ext i; exact Real.exp_log (y i).2

theorem expPos_injective {N : ℕ} : Function.Injective (expPos (N := N)) :=
  Function.LeftInverse.injective logPos_expPos

theorem logPos_injective {N : ℕ} : Function.Injective (logPos (N := N)) :=
  Function.LeftInverse.injective expPos_logPos

theorem expPos_surjective {N : ℕ} : Function.Surjective (expPos (N := N)) :=
  Function.RightInverse.surjective expPos_logPos

theorem logPos_surjective {N : ℕ} : Function.Surjective (logPos (N := N)) :=
  Function.RightInverse.surjective logPos_expPos

/-- Coordinatewise exponential converts vector addition on `Fin N → ℝ` into componentwise
multiplication on `PosOrthant N`. -/
theorem expPos_add {N : ℕ} (t s : Fin N → ℝ) :
    expPos (t + s) =
      fun i ↦ ⟨(expPos t i).1 * (expPos s i).1, mul_pos (expPos t i).2 (expPos s i).2⟩ := by
  ext i; exact Real.exp_add (t i) (s i)

/-- Coordinatewise logarithm converts componentwise multiplication on `PosOrthant N` into vector
addition on `Fin N → ℝ`. -/
theorem logPos_mul {N : ℕ} (c y : PosOrthant N) :
    logPos (fun i ↦ ⟨(c i).1 * (y i).1, mul_pos (c i).2 (y i).2⟩) = logPos c + logPos y := by
  ext i; exact Real.log_mul (c i).2.ne' (y i).2.ne'

@[fun_prop] theorem continuous_expPos {N : ℕ} : Continuous (expPos (N := N)) :=
  continuous_pi fun i ↦ (Real.continuous_exp.comp (continuous_apply i)).subtype_mk _

@[fun_prop] theorem continuous_logPos {N : ℕ} : Continuous (logPos (N := N)) :=
  continuous_pi fun i ↦
    Real.continuousOn_log.comp_continuous (continuous_subtype_val.comp (continuous_apply i))
      fun y ↦ (y i).2.ne'

@[fun_prop] theorem measurable_expPos {N : ℕ} : Measurable (expPos (N := N)) :=
  .of_eval fun i ↦ (Real.measurable_exp.comp (measurable_pi_apply i)).subtype_mk

@[fun_prop] theorem measurable_logPos {N : ℕ} : Measurable (logPos (N := N)) :=
  .of_eval fun i ↦ Real.measurable_log.comp (measurable_subtype_coe.comp (measurable_pi_apply i))

/-- Bundled homeomorphism between `Fin N → ℝ` and `PosOrthant N` via coordinatewise exponential and
logarithm. -/
noncomputable def expPosHomeomorph {N : ℕ} : (Fin N → ℝ) ≃ₜ PosOrthant N where
  toFun := expPos
  invFun := logPos
  left_inv := logPos_expPos
  right_inv := expPos_logPos
  continuous_toFun := continuous_expPos
  continuous_invFun := continuous_logPos

@[simp] theorem expPosHomeomorph_apply {N : ℕ} (t : Fin N → ℝ) :
    expPosHomeomorph t = expPos t := by rfl

@[simp] theorem expPosHomeomorph_symm_apply {N : ℕ} (y : PosOrthant N) :
    expPosHomeomorph.symm y = logPos y := by rfl

/-- Bundled measurable equivalence between `Fin N → ℝ` and `PosOrthant N` via coordinatewise
exponential and logarithm. -/
noncomputable def expPosMeasurableEquiv {N : ℕ} : (Fin N → ℝ) ≃ᵐ PosOrthant N where
  toEquiv := expPosHomeomorph.toEquiv
  measurable_toFun := measurable_expPos
  measurable_invFun := measurable_logPos

@[simp] theorem expPosMeasurableEquiv_apply {N : ℕ} (t : Fin N → ℝ) :
    expPosMeasurableEquiv t = expPos t := by rfl

@[simp] theorem expPosMeasurableEquiv_symm_apply {N : ℕ} (y : PosOrthant N) :
    expPosMeasurableEquiv.symm y = logPos y := by rfl

end PosOrthant

/-! ### Stationary fields, self-similar fields, and the Lamperti transformation -/

section Lamperti

private theorem forall_finset_map_eq_iff_forall_fin_map_eq {ι Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {A B : ι → Ω → ℝ} (hA : ∀ t, AEMeasurable (A t) P)
    (hB : ∀ t, AEMeasurable (B t) P) :
    (∀ I : Finset ι, P.map (fun ω (t : I) ↦ A t.1 ω) = P.map (fun ω (t : I) ↦ B t.1 ω)) ↔
      ∀ (n : ℕ) (ts : Fin n → ι),
        P.map (fun ω i ↦ A (ts i) ω) = P.map (fun ω i ↦ B (ts i) ω) := by
  classical
  refine ⟨fun h n ts ↦ ?_, fun h I ↦ ?_⟩
  · let I : Finset ι := Finset.univ.image ts
    let π : (I → ℝ) → (Fin n → ℝ) :=
      fun f i ↦ f ⟨ts i, Finset.mem_image_of_mem ts (Finset.mem_univ i)⟩
    have hπ : Measurable π := .of_eval fun _ ↦ measurable_pi_apply _
    exact map_eq_of_comp_eq hπ (.of_eval fun t ↦ hA t.1) (.of_eval fun t ↦ hB t.1) (h I) rfl rfl
  · let e : Fin I.card ≃ I := I.equivFin.symm
    let ts : Fin I.card → ι := fun i ↦ (e i).1
    let π : (Fin I.card → ℝ) → (I → ℝ) := fun f t ↦ f (e.symm t)
    have hπ : Measurable π := .of_eval fun _ ↦ measurable_pi_apply _
    refine map_eq_of_comp_eq hπ (.of_eval fun i ↦ hA (ts i)) (.of_eval fun i ↦ hB (ts i))
      (h I.card ts) ?_ ?_ <;> ext ω t <;> simp [π, ts]

section StochasticLamperti

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}

/-- A real-valued random field `X : (Fin N → ℝ) → Ω → ℝ` on `(Ω, P)` is stationary if each marginal
`X t` is `P`-a.e. measurable and all finite-dimensional distributions of `t ↦ X (t + s)` coincide
with those of `X` for every shift `s : Fin N → ℝ`. -/
def IsStationaryField (X : (Fin N → ℝ) → Ω → ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  (∀ t, AEMeasurable (X t) P) ∧
    ∀ (s : Fin N → ℝ) (I : Finset (Fin N → ℝ)),
      P.map (fun ω (t : I) ↦ X (t.1 + s) ω) = P.map (fun ω (t : I) ↦ X t.1 ω)

theorem isStationaryField_def (X : (Fin N → ℝ) → Ω → ℝ) (P : MeasureTheory.Measure Ω) :
    IsStationaryField X P =
      ((∀ t, AEMeasurable (X t) P) ∧
        ∀ (s : Fin N → ℝ) (I : Finset (Fin N → ℝ)),
          P.map (fun ω (t : I) ↦ X (t.1 + s) ω) = P.map (fun ω (t : I) ↦ X t.1 ω)) := by rfl

theorem IsStationaryField.aemeasurable {X : (Fin N → ℝ) → Ω → ℝ} (hX : IsStationaryField X P)
    (t : Fin N → ℝ) : AEMeasurable (X t) P := hX.1 t

theorem IsStationaryField.map_finset_eq {X : (Fin N → ℝ) → Ω → ℝ} (hX : IsStationaryField X P)
    (s : Fin N → ℝ) (I : Finset (Fin N → ℝ)) :
    P.map (fun ω (t : I) ↦ X (t.1 + s) ω) = P.map (fun ω (t : I) ↦ X t.1 ω) := hX.2 s I

/-- Tuple-indexed finite-dimensional distribution characterization of `IsStationaryField`. -/
theorem isStationaryField_iff_fin_fdd {X : (Fin N → ℝ) → Ω → ℝ} :
    IsStationaryField X P ↔
      (∀ t, AEMeasurable (X t) P) ∧
        ∀ (n : ℕ) (s : Fin N → ℝ) (ts : Fin n → Fin N → ℝ),
          P.map (fun ω i ↦ X (ts i + s) ω) = P.map (fun ω i ↦ X (ts i) ω) := by
  refine and_congr_right fun hX ↦ ⟨fun h n s ts ↦ ?_, fun h s ↦ ?_⟩
  · exact (forall_finset_map_eq_iff_forall_fin_map_eq (fun t ↦ hX (t + s)) hX).mp (h s) n ts
  · exact (forall_finset_map_eq_iff_forall_fin_map_eq (fun t ↦ hX (t + s)) hX).mpr (h · s)

theorem IsStationaryField.map_fin_eq {X : (Fin N → ℝ) → Ω → ℝ} (hX : IsStationaryField X P)
    (n : ℕ) (s : Fin N → ℝ) (ts : Fin n → Fin N → ℝ) :
    P.map (fun ω i ↦ X (ts i + s) ω) = P.map (fun ω i ↦ X (ts i) ω) :=
  (isStationaryField_iff_fin_fdd.mp hX).2 n s ts

theorem IsStationaryField.map_single_eq {X : (Fin N → ℝ) → Ω → ℝ} (hX : IsStationaryField X P)
    (t s : Fin N → ℝ) : P.map (X (t + s)) = P.map (X t) :=
  map_eq_of_comp_eq (Φ := fun f : Fin 1 → ℝ ↦ f 0) (measurable_pi_apply 0)
    (.of_eval fun _ ↦ hX.1 (t + s)) (.of_eval fun _ ↦ hX.1 t)
    (hX.map_fin_eq 1 s fun _ ↦ t) rfl rfl

theorem IsStationaryField.congr_ae {X X' : (Fin N → ℝ) → Ω → ℝ} (hX : IsStationaryField X P)
    (h : ∀ t, X t =ᵐ[P] X' t) : IsStationaryField X' P := by
  refine ⟨fun t ↦ (hX.1 t).congr (h t), fun s I ↦ ?_⟩
  have hae : ∀ A B : (Fin N → ℝ) → Ω → ℝ, (∀ t, A t =ᵐ[P] B t) →
      P.map (fun ω (t : I) ↦ A t.1 ω) = P.map (fun ω (t : I) ↦ B t.1 ω) := fun A B hAB ↦ by
    refine MeasureTheory.Measure.map_congr ?_
    filter_upwards [MeasureTheory.ae_all_iff.mpr fun t : I ↦ hAB t.1] with ω hω using funext hω
  exact (hae _ _ fun t ↦ h (t + s)).symm.trans ((hX.2 s I).trans (hae _ _ h))

/-- A real-valued random field `Y : PosOrthant N → Ω → ℝ` on `(0, ∞)^N` is `Θ`-self-similar if each
marginal `Y y` is `P`-a.e. measurable and for every shift `s : Fin N → ℝ`, the finite-dimensional
distributions of `t ↦ Y (expPos (t + s))` coincide with those of
`t ↦ exp (∑ i, Θ i * s i) * Y (expPos t)`. -/
def IsSelfSimilarField (Θ : Fin N → ℝ) (Y : PosOrthant N → Ω → ℝ)
    (P : MeasureTheory.Measure Ω) : Prop :=
  (∀ y, AEMeasurable (Y y) P) ∧
    ∀ (s : Fin N → ℝ) (I : Finset (Fin N → ℝ)),
      P.map (fun ω (t : I) ↦ Y (expPos (t.1 + s)) ω) =
        P.map (fun ω (t : I) ↦ Real.exp (∑ i, Θ i * s i) * Y (expPos t.1) ω)

theorem isSelfSimilarField_def (Θ : Fin N → ℝ) (Y : PosOrthant N → Ω → ℝ)
    (P : MeasureTheory.Measure Ω) :
    IsSelfSimilarField Θ Y P =
      ((∀ y, AEMeasurable (Y y) P) ∧
        ∀ (s : Fin N → ℝ) (I : Finset (Fin N → ℝ)),
          P.map (fun ω (t : I) ↦ Y (expPos (t.1 + s)) ω) =
            P.map (fun ω (t : I) ↦ Real.exp (∑ i, Θ i * s i) * Y (expPos t.1) ω)) := by rfl

theorem IsSelfSimilarField.aemeasurable {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) (y : PosOrthant N) : AEMeasurable (Y y) P := hY.1 y

theorem IsSelfSimilarField.map_finset_eq {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) (s : Fin N → ℝ) (I : Finset (Fin N → ℝ)) :
    P.map (fun ω (t : I) ↦ Y (expPos (t.1 + s)) ω) =
      P.map (fun ω (t : I) ↦ Real.exp (∑ i, Θ i * s i) * Y (expPos t.1) ω) := hY.2 s I

/-- Tuple-indexed finite-dimensional distribution characterization of `IsSelfSimilarField`. -/
theorem isSelfSimilarField_iff_fin_fdd {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ} :
    IsSelfSimilarField Θ Y P ↔
      (∀ y, AEMeasurable (Y y) P) ∧
        ∀ (n : ℕ) (s : Fin N → ℝ) (ts : Fin n → Fin N → ℝ),
          P.map (fun ω i ↦ Y (expPos (ts i + s)) ω) =
            P.map (fun ω i ↦ Real.exp (∑ j, Θ j * s j) * Y (expPos (ts i)) ω) := by
  refine and_congr_right fun hY ↦ ⟨fun h n s ts ↦ ?_, fun h s ↦ ?_⟩
  · exact (forall_finset_map_eq_iff_forall_fin_map_eq (fun t ↦ hY (expPos (t + s)))
      (fun t ↦ (hY (expPos t)).const_mul _)).mp (h s) n ts
  · exact (forall_finset_map_eq_iff_forall_fin_map_eq (fun t ↦ hY (expPos (t + s)))
      (fun t ↦ (hY (expPos t)).const_mul _)).mpr (h · s)

theorem IsSelfSimilarField.map_fin_eq {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) (n : ℕ) (s : Fin N → ℝ) (ts : Fin n → Fin N → ℝ) :
    P.map (fun ω i ↦ Y (expPos (ts i + s)) ω) =
      P.map (fun ω i ↦ Real.exp (∑ j, Θ j * s j) * Y (expPos (ts i)) ω) :=
  (isSelfSimilarField_iff_fin_fdd.mp hY).2 n s ts

theorem IsSelfSimilarField.map_single_eq {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) (t s : Fin N → ℝ) :
    P.map (Y (expPos (t + s))) =
      P.map (fun ω ↦ Real.exp (∑ i, Θ i * s i) * Y (expPos t) ω) :=
  map_eq_of_comp_eq (Φ := fun f : Fin 1 → ℝ ↦ f 0) (measurable_pi_apply 0)
    (.of_eval fun _ ↦ hY.1 (expPos (t + s))) (.of_eval fun _ ↦ (hY.1 (expPos t)).const_mul _)
    (hY.map_fin_eq 1 s fun _ ↦ t) rfl rfl

private theorem exp_sum_mul_logPos_eq_prod_rpow (Θ : Fin N → ℝ) (c : PosOrthant N) :
    Real.exp (∑ i, Θ i * logPos c i) = ∏ i, (c i).1 ^ Θ i := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [logPos_apply, Real.rpow_def_of_pos (c i).2, mul_comm]

/-- Equivalence of `IsSelfSimilarField` with multiplicative componentwise scaling on
`PosOrthant N`, matching `(c_1 y_1, …, c_N y_N) ↦ (∏_i c_i^{Θ_i}) Y(y)`. -/
theorem isSelfSimilarField_iff_mul_scaling {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ} :
    IsSelfSimilarField Θ Y P ↔
      (∀ y, AEMeasurable (Y y) P) ∧
        ∀ (c : PosOrthant N) (J : Finset (PosOrthant N)),
          P.map (fun ω (y : J) ↦
            Y (fun i ↦ ⟨(c i).1 * (y.1 i).1, mul_pos (c i).2 (y.1 i).2⟩) ω) =
          P.map (fun ω (y : J) ↦ (∏ i, (c i).1 ^ Θ i) * Y y.1 ω) := by
  rw [isSelfSimilarField_iff_fin_fdd]
  refine and_congr_right fun hY ↦ ?_
  have hmul_eq : ∀ c y : PosOrthant N,
      (fun i ↦ (⟨(c i).1 * (y i).1, mul_pos (c i).2 (y i).2⟩ : Set.Ioi (0 : ℝ))) =
        expPos (logPos y + logPos c) := fun c y ↦ by
    ext i; simp [Real.exp_add, Real.exp_log (c i).2, Real.exp_log (y i).2, mul_comm]
  constructor
  · intro h c
    refine (forall_finset_map_eq_iff_forall_fin_map_eq
      (fun y ↦ hY fun i ↦ ⟨(c i).1 * (y i).1, mul_pos (c i).2 (y i).2⟩)
      (fun y ↦ (hY y).const_mul _)).mpr fun n ys ↦ ?_
    have hstep := h n (logPos c) (fun k ↦ logPos (ys k))
    rw [exp_sum_mul_logPos_eq_prod_rpow Θ c] at hstep
    convert hstep using 2 <;> ext ω k
    · rw [hmul_eq c (ys k)]
    · rw [expPos_logPos]
  · intro h n s ts
    have hfin := (forall_finset_map_eq_iff_forall_fin_map_eq
      (fun y ↦ hY fun i ↦ ⟨(expPos s i).1 * (y i).1, mul_pos (expPos s i).2 (y i).2⟩)
      (fun y ↦ (hY y).const_mul _)).mp (h (expPos s)) n (fun k ↦ expPos (ts k))
    have hprod : (∏ i, (expPos s i).1 ^ Θ i) = Real.exp (∑ i, Θ i * s i) := by
      rw [← exp_sum_mul_logPos_eq_prod_rpow, logPos_expPos]
    convert hfin using 2 <;> ext ω k
    · rw [hmul_eq (expPos s) (expPos (ts k)), logPos_expPos, logPos_expPos]
    · rw [hprod]

/-- Tuple-indexed multiplicative scaling characterization of `IsSelfSimilarField`. -/
theorem isSelfSimilarField_iff_mul_scaling_fin_fdd {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ} :
    IsSelfSimilarField Θ Y P ↔
      (∀ y, AEMeasurable (Y y) P) ∧
        ∀ (n : ℕ) (c : PosOrthant N) (ys : Fin n → PosOrthant N),
          P.map (fun ω k ↦
            Y (fun i ↦ ⟨(c i).1 * (ys k i).1, mul_pos (c i).2 (ys k i).2⟩) ω) =
          P.map (fun ω k ↦ (∏ i, (c i).1 ^ Θ i) * Y (ys k) ω) := by
  rw [isSelfSimilarField_iff_mul_scaling]
  refine and_congr_right fun hY ↦ ⟨fun h n c ys ↦ ?_, fun h c ↦ ?_⟩
  · exact (forall_finset_map_eq_iff_forall_fin_map_eq
      (fun y ↦ hY fun i ↦ ⟨(c i).1 * (y i).1, mul_pos (c i).2 (y i).2⟩)
      (fun y ↦ (hY y).const_mul _)).mp (h c) n ys
  · exact (forall_finset_map_eq_iff_forall_fin_map_eq
      (fun y ↦ hY fun i ↦ ⟨(c i).1 * (y i).1, mul_pos (c i).2 (y i).2⟩)
      (fun y ↦ (hY y).const_mul _)).mpr (h · c)

end StochasticLamperti

/-- The multi-parameter Lamperti transformation `(𝓛_Θ X)(y) = exp (∑ i, Θ i * log y_i) * X(log y)`
mapping a random field on `Fin N → ℝ` to a random field on `PosOrthant N`. -/
noncomputable def lampertiTransform {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (X : (Fin N → ℝ) → Ω → ℝ) : PosOrthant N → Ω → ℝ :=
  fun y ω ↦ Real.exp (∑ i, Θ i * logPos y i) * X (logPos y) ω

theorem lampertiTransform_def {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ) (X : (Fin N → ℝ) → Ω → ℝ) :
    lampertiTransform Θ X = fun y ω ↦ Real.exp (∑ i, Θ i * logPos y i) * X (logPos y) ω := by rfl

@[grind =] theorem lampertiTransform_apply {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (X : (Fin N → ℝ) → Ω → ℝ) (y : PosOrthant N) (ω : Ω) :
    lampertiTransform Θ X y ω = Real.exp (∑ i, Θ i * logPos y i) * X (logPos y) ω := by rfl

@[simp, grind =] theorem lampertiTransform_expPos {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (X : (Fin N → ℝ) → Ω → ℝ) (t : Fin N → ℝ) (ω : Ω) :
    lampertiTransform Θ X (expPos t) ω = Real.exp (∑ i, Θ i * t i) * X t ω := by
  simp [lampertiTransform]

theorem lampertiTransform_eq_rpow_prod {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (X : (Fin N → ℝ) → Ω → ℝ) (y : PosOrthant N) (ω : Ω) :
    lampertiTransform Θ X y ω = (∏ i, (y i).1 ^ Θ i) * X (logPos y) ω := by
  rw [lampertiTransform_apply, exp_sum_mul_logPos_eq_prod_rpow]

/-- The inverse multi-parameter Lamperti transformation `(𝓛_Θ⁻¹ Y)(t) = exp (-∑ i, Θ i * t_i) *
Y(expPos t)` mapping a random field on `PosOrthant N` back to `Fin N → ℝ`. -/
noncomputable def lampertiInv {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (Y : PosOrthant N → Ω → ℝ) : (Fin N → ℝ) → Ω → ℝ :=
  fun t ω ↦ Real.exp (-∑ i, Θ i * t i) * Y (expPos t) ω

theorem lampertiInv_def {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ) (Y : PosOrthant N → Ω → ℝ) :
    lampertiInv Θ Y = fun t ω ↦ Real.exp (-∑ i, Θ i * t i) * Y (expPos t) ω := by rfl

@[simp, grind =] theorem lampertiInv_apply {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (Y : PosOrthant N → Ω → ℝ) (t : Fin N → ℝ) (ω : Ω) :
    lampertiInv Θ Y t ω = Real.exp (-∑ i, Θ i * t i) * Y (expPos t) ω := by rfl

@[simp] theorem lampertiInv_lampertiTransform {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (X : (Fin N → ℝ) → Ω → ℝ) : lampertiInv Θ (lampertiTransform Θ X) = X := by
  ext t ω; rw [lampertiInv_apply, lampertiTransform_expPos, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

@[simp] theorem lampertiTransform_lampertiInv {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (Y : PosOrthant N → Ω → ℝ) : lampertiTransform Θ (lampertiInv Θ Y) = Y := by
  ext y ω; rw [lampertiTransform_apply, lampertiInv_apply, expPos_logPos, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Bundled equivalence between random fields on `Fin N → ℝ` and random fields on `PosOrthant N`
induced by the Lamperti transformation `𝓛_Θ` and its inverse `𝓛_Θ⁻¹`. -/
noncomputable def lampertiEquiv {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ) :
    ((Fin N → ℝ) → Ω → ℝ) ≃ (PosOrthant N → Ω → ℝ) where
  toFun := lampertiTransform Θ
  invFun := lampertiInv Θ
  left_inv := lampertiInv_lampertiTransform Θ
  right_inv := lampertiTransform_lampertiInv Θ

@[simp] theorem lampertiEquiv_apply {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (X : (Fin N → ℝ) → Ω → ℝ) : lampertiEquiv Θ X = lampertiTransform Θ X := by rfl

@[simp] theorem lampertiEquiv_symm_apply {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (Y : PosOrthant N → Ω → ℝ) : (lampertiEquiv Θ).symm Y = lampertiInv Θ Y := by rfl

section LampertiTheorems

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}

/-- The Lamperti transformation maps every stationary random field to a `Θ`-self-similar random
field. -/
theorem IsStationaryField.lampertiTransform {X : (Fin N → ℝ) → Ω → ℝ} (Θ : Fin N → ℝ)
    (hX : IsStationaryField X P) :
    IsSelfSimilarField Θ (Papers.arxiv_2511_11110.lampertiTransform Θ X) P := by
  refine ⟨fun y ↦ (hX.1 (logPos y)).const_mul _, fun s I ↦ ?_⟩
  let Φ : (I → ℝ) → (I → ℝ) :=
    fun f t ↦ Real.exp (∑ i, Θ i * s i) * (Real.exp (∑ i, Θ i * t.1 i) * f t)
  have hΦ : Measurable Φ := .of_eval fun t ↦
    measurable_const.mul (measurable_const.mul (measurable_pi_apply t))
  refine map_eq_of_comp_eq hΦ (.of_eval fun t ↦ hX.1 (t.1 + s)) (.of_eval fun t ↦ hX.1 t.1)
    (hX.2 s I) ?_ ?_ <;> ext ω t
  · simp only [lampertiTransform_expPos, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Real.exp_add, Function.comp_apply, Φ]; ring
  · simp [Φ]

/-- The inverse Lamperti transformation maps every `Θ`-self-similar random field to a stationary
random field. -/
theorem IsSelfSimilarField.lampertiInv {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) :
    IsStationaryField (Papers.arxiv_2511_11110.lampertiInv Θ Y) P := by
  refine ⟨fun t ↦ (hY.1 (expPos t)).const_mul _, fun s I ↦ ?_⟩
  let Ψ : (I → ℝ) → (I → ℝ) := fun f t ↦ Real.exp (-∑ i, Θ i * (t.1 i + s i)) * f t
  have hΨ : Measurable Ψ := .of_eval fun t ↦ measurable_const.mul (measurable_pi_apply t)
  refine map_eq_of_comp_eq hΨ (.of_eval fun t ↦ hY.1 (expPos (t.1 + s)))
    (.of_eval fun t ↦ (hY.1 (expPos t.1)).const_mul _) (hY.2 s I) ?_ ?_ <;> ext ω t
  · simp [Ψ]
  · simp only [lampertiInv_apply, Function.comp_apply, Ψ, mul_add, Finset.sum_add_distrib,
      neg_add_rev, Real.exp_add]
    have hcancel : Real.exp (-∑ i, Θ i * s i) * Real.exp (-∑ i, Θ i * t.1 i) *
        (Real.exp (∑ i, Θ i * s i) * Y (expPos t.1) ω) =
        Real.exp (-∑ i, Θ i * s i + ∑ i, Θ i * s i) *
          (Real.exp (-∑ i, Θ i * t.1 i) * Y (expPos t.1) ω) := by rw [Real.exp_add]; ring
    rw [hcancel, neg_add_cancel, Real.exp_zero, one_mul]

@[simp] theorem isSelfSimilarField_lampertiTransform_iff {Θ : Fin N → ℝ}
    {X : (Fin N → ℝ) → Ω → ℝ} :
    IsSelfSimilarField Θ (lampertiTransform Θ X) P ↔ IsStationaryField X P :=
  ⟨fun h ↦ lampertiInv_lampertiTransform Θ X ▸ h.lampertiInv, fun h ↦ h.lampertiTransform Θ⟩

@[simp] theorem isStationaryField_lampertiInv_iff {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ} :
    IsStationaryField (lampertiInv Θ Y) P ↔ IsSelfSimilarField Θ Y P :=
  ⟨fun h ↦ lampertiTransform_lampertiInv Θ Y ▸ h.lampertiTransform Θ, fun h ↦ h.lampertiInv⟩

private theorem tendstoInMeasure_const_mul_zero {ι : Type*} [MeasureTheory.IsFiniteMeasure P]
    {l : Filter ι} {c : ι → ℝ} (hc : Filter.Tendsto c l (nhds 0)) {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) : MeasureTheory.TendstoInMeasure P (fun u ω ↦ c u * Z ω) l 0 := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm]; intro ε hε
  let A : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) ≤ ‖Z ω‖}
  have hA_meas : ∀ n, MeasureTheory.NullMeasurableSet (A n) P := fun _ ↦
    hZ.norm.nullMeasurable measurableSet_Ici
  have hA_anti : Antitone A := fun _ _ hmn _ hω ↦ by
    simp only [A, Set.mem_ofPred_eq] at hω ⊢; exact (Nat.cast_le.mpr hmn).trans hω
  have hA_inter : (⋂ n : ℕ, A n) = ∅ := by
    ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_le]; exact exists_nat_gt ‖Z ω‖
  have hA_tendsto : Filter.Tendsto (fun n : ℕ ↦ P (A n)) Filter.atTop (nhds 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop hA_meas hA_anti
      ⟨0, MeasureTheory.measure_ne_top P _⟩
    rwa [hA_inter, MeasureTheory.measure_empty] at h
  rw [ENNReal.tendsto_nhds_zero] at hA_tendsto ⊢; intro δ hδ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hA_tendsto δ hδ)
  have hc_lt : ∀ᶠ u in l, ‖c u‖ * (M : ℝ) < ε := by
    by_cases hM0 : M = 0
    · subst hM0; simp [hε]
    · exact (show Filter.Tendsto (fun u ↦ ‖c u‖ * (M : ℝ)) l (nhds 0) by
        simpa using hc.norm.mul_const (M : ℝ)).eventually (gt_mem_nhds hε)
  filter_upwards [hc_lt] with u hu
  refine le_trans (MeasureTheory.measure_mono fun ω hω ↦ ?_) (hM M le_rfl)
  simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq, norm_mul] at hω
  simp only [A, Set.mem_ofPred_eq]; by_contra! hlt
  linarith [mul_le_mul_of_nonneg_left hlt.le (norm_nonneg (c u))]

/-- For a `Θ`-self-similar field `Y` with positive parameter `Θ ∈ (0, ∞)^N` on a finite measure
space, sending a nonempty subset `v` of coordinates to `-u` drives
`Y (expPos (coordSplice v (-u) t))` to `0` in `P`-measure as `u → ∞`. -/
theorem IsSelfSimilarField.tendstoInMeasure_coordSplice_neg_atTop [MeasureTheory.IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {Y : PosOrthant N → Ω → ℝ}
    (hY : IsSelfSimilarField Θ Y P) {v : Finset (Fin N)} (hv : v.Nonempty) (t : Fin N → ℝ) :
    MeasureTheory.TendstoInMeasure P
      (fun u : ℝ ↦ fun ω ↦ Y (expPos (coordSplice v (fun _ ↦ -u) t)) ω) Filter.atTop 0 := by
  let t' : Fin N → ℝ := coordSplice v 0 t
  let s : ℝ → Fin N → ℝ := fun u ↦ coordSplice v (fun _ ↦ -u) 0
  let c : ℝ → ℝ := fun u ↦ Real.exp (∑ i, Θ i * s u i)
  have hts : ∀ u : ℝ, t' + s u = coordSplice v (fun _ ↦ -u) t := fun u ↦ by
    ext i; by_cases hi : i ∈ v <;> simp [t', s, hi]
  have hsum : ∀ u : ℝ, (∑ i, Θ i * s u i) = -(∑ i ∈ v, Θ i) * u := fun u ↦ by
    have hterm : ∀ i : Fin N, Θ i * s u i = if i ∈ v then -(Θ i * u) else 0 := fun i ↦ by
      by_cases hi : i ∈ v <;> simp [s, hi]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib,
      ← Finset.sum_mul, neg_mul]
  have hc_zero : Filter.Tendsto c Filter.atTop (nhds 0) := by
    have hlin := (Filter.tendsto_const_mul_atBot_of_neg
      (neg_lt_zero.mpr (Finset.sum_pos (fun i _ ↦ hΘ.pos i) hv))).mpr Filter.tendsto_id
    change Filter.Tendsto (fun u ↦ Real.exp (∑ i, Θ i * s u i)) Filter.atTop (nhds 0)
    simp_rw [hsum]; exact Real.tendsto_exp_atBot.comp hlin
  have hscaled := tendstoInMeasure_const_mul_zero hc_zero (hY.1 (expPos t'))
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at hscaled ⊢
  intro ε hε; convert hscaled ε hε using 2 with u
  have hlaw := hts u ▸ hY.map_single_eq t' (s u)
  let S : Set ℝ := {x : ℝ | ε ≤ ‖x‖}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have heq : P (Y (expPos (coordSplice v (fun _ ↦ -u) t)) ⁻¹' S) =
      P ((fun ω ↦ c u * Y (expPos t') ω) ⁻¹' S) := by
    rw [← MeasureTheory.Measure.map_apply_of_aemeasurable
        (hY.1 (expPos (coordSplice v (fun _ ↦ -u) t))) hS,
      ← MeasureTheory.Measure.map_apply_of_aemeasurable ((hY.1 (expPos t')).const_mul (c u)) hS]
    exact congrArg (· S) hlaw
  simpa [S, sub_zero] using heq

/-- As `u → ∞`, the rectangular increment `[Y(e^r)]_{-ū}^t` of a `Θ`-self-similar field with
`Θ ∈ (0, ∞)^N` converges in `P`-measure to `Y(e^t)`. -/
theorem IsSelfSimilarField.tendstoInMeasure_rectIncrement_neg_atTop
    [MeasureTheory.IsFiniteMeasure P] {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ)
    {Y : PosOrthant N → Ω → ℝ} (hY : IsSelfSimilarField Θ Y P) (t : Fin N → ℝ) :
    MeasureTheory.TendstoInMeasure P
      (fun u : ℝ ↦ fun ω ↦ rectIncrement (fun r ↦ Y (expPos r) ω) (fun _ ↦ -u) t)
      Filter.atTop (Y (expPos t)) := by
  have hsum_zero : ∀ (s : Finset (Finset (Fin N))) (F : Finset (Fin N) → ℝ → Ω → ℝ),
      (∀ v ∈ s, MeasureTheory.TendstoInMeasure P (F v) Filter.atTop 0) →
        MeasureTheory.TendstoInMeasure P (fun u ω ↦ ∑ v ∈ s, F v u ω) Filter.atTop 0 := by
    intro s F hs
    classical
    induction s using Finset.induction_on with
    | empty =>
        rw [MeasureTheory.tendstoInMeasure_iff_norm]
        intro ε hε; simp [hε.not_ge]
    | insert a s ha ih =>
        have ha0 := hs a (Finset.mem_insert_self a s)
        have hs0 := ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)
        rw [MeasureTheory.tendstoInMeasure_iff_norm] at ha0 hs0 ⊢
        intro ε hε
        have hhalf : 0 < ε / 2 := half_pos hε
        have h00 : Filter.Tendsto (fun u : ℝ ↦
            P {ω | ε / 2 ≤ ‖F a u ω - 0‖} + P {ω | ε / 2 ≤ ‖(∑ v ∈ s, F v u ω) - 0‖})
            Filter.atTop (nhds 0) := by
          simpa using (ha0 (ε / 2) hhalf).add (hs0 (ε / 2) hhalf)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h00
          (fun _ ↦ zero_le) fun u ↦ le_trans (MeasureTheory.measure_mono fun ω hω ↦ ?_)
            (MeasureTheory.measure_union_le _ _)
        simp only [Finset.sum_insert ha, Pi.zero_apply, sub_zero, Set.mem_ofPred_eq,
          Set.mem_union] at hω ⊢
        by_contra! hlt
        linarith [norm_add_le (F a u ω) (∑ v ∈ s, F v u ω), hlt.1, hlt.2]
  let rem : Finset (Fin N) → ℝ → Ω → ℝ :=
    fun v u ω ↦ (-1 : ℝ) ^ v.card * Y (expPos (coordSplice v (fun _ ↦ -u) t)) ω
  have hrem : ∀ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
      MeasureTheory.TendstoInMeasure P (rem v) Filter.atTop 0 := fun v hv ↦ by
    have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
    have hbase := hY.tendstoInMeasure_coordSplice_neg_atTop hΘ hv_ne t
    rw [MeasureTheory.tendstoInMeasure_iff_norm] at hbase ⊢
    intro ε hε; convert hbase ε hε using 2 with u; congr 1; ext ω; simp [rem]
  have htot := hsum_zero ((Finset.univ : Finset (Finset (Fin N))).erase ∅) rem hrem
  rw [MeasureTheory.tendstoInMeasure_iff_norm] at htot ⊢
  intro ε hε; convert htot ε hε using 2 with u; congr 1; ext ω
  have hsplit : rectIncrement (fun r ↦ Y (expPos r) ω) (fun _ ↦ -u) t - Y (expPos t) ω =
      ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, rem v u ω := by
    rw [rectIncrement_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin N)))]
    simp [rem]
  simp [hsplit]

end LampertiTheorems

end Lamperti

/-! ### Stationary increment fields and the anchored-increment characterization -/

section StationaryIncrements

/-- Samplewise rectangular increment `[X]_s^t(ω)` of a random field `X` between `s` and `t`. -/
def fieldRectIncrement {N : ℕ} {Ω : Type*} (X : (Fin N → ℝ) → Ω → ℝ) (s t : Fin N → ℝ)
    (ω : Ω) : ℝ := rectIncrement (fun r ↦ X r ω) s t

theorem fieldRectIncrement_def {N : ℕ} {Ω : Type*} (X : (Fin N → ℝ) → Ω → ℝ) (s t : Fin N → ℝ) :
    fieldRectIncrement X s t = fun ω ↦ rectIncrement (fun r ↦ X r ω) s t := by rfl

@[simp, grind =]
theorem fieldRectIncrement_apply {N : ℕ} {Ω : Type*} (X : (Fin N → ℝ) → Ω → ℝ)
    (s t : Fin N → ℝ) (ω : Ω) : fieldRectIncrement X s t ω = rectIncrement (fun r ↦ X r ω) s t := by
  rfl

theorem aemeasurable_fieldRectIncrement {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : (Fin N → ℝ) → Ω → ℝ} {P : MeasureTheory.Measure Ω} (hX : ∀ t, AEMeasurable (X t) P)
    (s t : Fin N → ℝ) : AEMeasurable (fieldRectIncrement X s t) P := by
  simp_rw [fieldRectIncrement_def, rectIncrement_def]
  exact Finset.aemeasurable_fun_sum Finset.univ fun v _ ↦ (hX (coordSplice v s t)).const_mul _

/-- Adding a shift vector `h` commutes with `coordSplice`. -/
theorem coordSplice_add_right {N : ℕ} (u : Finset (Fin N)) (s t h : Fin N → ℝ) :
    coordSplice u s t + h = coordSplice u (s + h) (t + h) := by
  ext i; by_cases hi : i ∈ u <;> simp [hi]

/-- Translating the argument of `f` by `h` shifts the endpoints of `rectIncrement` by `h`. -/
theorem rectIncrement_add_right {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t h : Fin N → ℝ) :
    rectIncrement (fun r ↦ f (r + h)) s t = rectIncrement f (s + h) (t + h) := by
  simp only [rectIncrement_def, coordSplice_add_right]

/-- Taking the rectangular increment over `[s, t]` of the anchored increment `r ↦ [f]_h^{r + h}`
recovers `[f]_{s + h}^{t + h}`, since all lower-dimensional face terms vanish. -/
theorem rectIncrement_anchored_shift {N : ℕ} (f : (Fin N → ℝ) → ℝ) (h s t : Fin N → ℝ) :
    rectIncrement (fun r ↦ rectIncrement f h (r + h)) s t = rectIncrement f (s + h) (t + h) := by
  have hexpand : (fun r ↦ rectIncrement f h (r + h)) =
      fun r ↦ ∑ u : Finset (Fin N), (-1 : ℝ) ^ u.card * f (coordSplice u h (r + h)) :=
    funext fun r ↦ rectIncrement_def f h (r + h)
  rw [hexpand, rectIncrement_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin N)))]
  have hempty : rectIncrement (fun r ↦ (-1 : ℝ) ^ (∅ : Finset (Fin N)).card *
      f (coordSplice ∅ h (r + h))) s t = rectIncrement f (s + h) (t + h) := by
    simpa using rectIncrement_add_right f s t h
  have hvanish : ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
      rectIncrement (fun r ↦ (-1 : ℝ) ^ u.card * f (coordSplice u h (r + h))) s t = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    obtain ⟨j, hju⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hu).1
    refine rectIncrement_eq_zero_of_indep j (fun x c ↦ ?_) s t
    exact congrArg ((-1 : ℝ) ^ u.card * f ·) <| coordSplice_congr (fun _ _ ↦ rfl) fun k hku ↦ by
      simp [Function.update, show k ≠ j from fun hEq ↦ hku (hEq ▸ hju)]
  rw [hempty, hvanish, add_zero]

/-- Specializing `rectIncrement_anchored_shift` to `h = 0` recovers `[f]_s^t` from `[f]_0^r`. -/
theorem rectIncrement_anchored_zero {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rectIncrement (fun r ↦ rectIncrement f 0 r) s t = rectIncrement f s t := by
  simpa using rectIncrement_anchored_shift f 0 s t

section StochasticStationaryIncrements

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}

/-- A random field `X : (Fin N → ℝ) → Ω → ℝ` on `(Ω, P)` is a stationary increment field if every
marginal `X t` is `P`-a.e. measurable and for every `n : ℕ`, shift `h : Fin N → ℝ`, and endpoint
tuples `s, t : Fin n → Fin N → ℝ`, the joint law of `([X]_{s_i + h}^{t_i + h})_{i = 1}^n` coincides
with that of `([X]_{s_i}^{t_i})_{i = 1}^n`. -/
def HasStationaryIncrements (X : (Fin N → ℝ) → Ω → ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  (∀ t, AEMeasurable (X t) P) ∧
    ∀ (n : ℕ) (h : Fin N → ℝ) (s t : Fin n → Fin N → ℝ),
      P.map (fun ω i ↦ fieldRectIncrement X (s i + h) (t i + h) ω) =
        P.map (fun ω i ↦ fieldRectIncrement X (s i) (t i) ω)

theorem hasStationaryIncrements_def (X : (Fin N → ℝ) → Ω → ℝ) (P : MeasureTheory.Measure Ω) :
    HasStationaryIncrements X P =
      ((∀ t, AEMeasurable (X t) P) ∧
        ∀ (n : ℕ) (h : Fin N → ℝ) (s t : Fin n → Fin N → ℝ),
          P.map (fun ω i ↦ fieldRectIncrement X (s i + h) (t i + h) ω) =
            P.map (fun ω i ↦ fieldRectIncrement X (s i) (t i) ω)) := by rfl

theorem HasStationaryIncrements.aemeasurable {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : HasStationaryIncrements X P) (t : Fin N → ℝ) : AEMeasurable (X t) P := hX.1 t

theorem HasStationaryIncrements.map_fin_eq {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : HasStationaryIncrements X P) (n : ℕ) (h : Fin N → ℝ) (s t : Fin n → Fin N → ℝ) :
    P.map (fun ω i ↦ fieldRectIncrement X (s i + h) (t i + h) ω) =
      P.map (fun ω i ↦ fieldRectIncrement X (s i) (t i) ω) := hX.2 n h s t

theorem HasStationaryIncrements.map_single_eq {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : HasStationaryIncrements X P) (h s t : Fin N → ℝ) :
    P.map (fieldRectIncrement X (s + h) (t + h)) = P.map (fieldRectIncrement X s t) :=
  map_eq_of_comp_eq (Φ := fun f : Fin 1 → ℝ ↦ f 0) (measurable_pi_apply 0)
    (.of_eval fun _ ↦ aemeasurable_fieldRectIncrement hX.1 (s + h) (t + h))
    (.of_eval fun _ ↦ aemeasurable_fieldRectIncrement hX.1 s t)
    (hX.map_fin_eq 1 h (fun _ ↦ s) (fun _ ↦ t)) rfl rfl

private theorem map_corner_sum_eq {n : ℕ} (s t : Fin n → Fin N → ℝ)
    {A B : (Fin N → ℝ) → Ω → ℝ} (hA : ∀ r, AEMeasurable (A r) P)
    (hB : ∀ r, AEMeasurable (B r) P)
    (hI : ∀ I : Finset (Fin N → ℝ),
      P.map (fun ω (r : I) ↦ A r.1 ω) = P.map (fun ω (r : I) ↦ B r.1 ω)) :
    P.map (fun ω k ↦ ∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card * A (coordSplice v (s k) (t k)) ω) =
      P.map (fun ω k ↦
        ∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card * B (coordSplice v (s k) (t k)) ω) := by
  classical
  let I : Finset (Fin N → ℝ) := Finset.univ.biUnion fun k : Fin n ↦
    Finset.univ.image fun v : Finset (Fin N) ↦ coordSplice v (s k) (t k)
  have hmem : ∀ (k : Fin n) (v : Finset (Fin N)), coordSplice v (s k) (t k) ∈ I := fun k v ↦
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  let Φ : (I → ℝ) → (Fin n → ℝ) := fun g k ↦
    ∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card * g ⟨coordSplice v (s k) (t k), hmem k v⟩
  have hΦ : Measurable Φ := .of_eval fun _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.mul (measurable_pi_apply _)
  exact map_eq_of_comp_eq hΦ (.of_eval fun r ↦ hA r.1) (.of_eval fun r ↦ hB r.1) (hI I) rfl rfl

/-- Every stationary random field has stationary rectangular increments. -/
theorem IsStationaryField.hasStationaryIncrements {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : IsStationaryField X P) : HasStationaryIncrements X P := by
  refine ⟨hX.1, fun n h s t ↦ ?_⟩
  convert map_corner_sum_eq s t (fun r ↦ hX.1 (r + h)) hX.1 (hX.2 h) using 2 <;> ext ω k
  · simp [fieldRectIncrement, rectIncrement_def, coordSplice_add_right]
  · simp [fieldRectIncrement, rectIncrement_def]

/-- Equivalence between `HasStationaryIncrements X P` and equality of finite-dimensional
distributions of the anchored increments `{[X]_h^{t + h}}_{t ∈ ℝ^N}` and `{[X]_0^t}_{t ∈ ℝ^N}` for
all `h : Fin N → ℝ`. -/
theorem hasStationaryIncrements_iff_anchored {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : ∀ t, AEMeasurable (X t) P) :
    HasStationaryIncrements X P ↔
      ∀ (h : Fin N → ℝ) (I : Finset (Fin N → ℝ)),
        P.map (fun ω (t : I) ↦ fieldRectIncrement X h (t.1 + h) ω) =
          P.map (fun ω (t : I) ↦ fieldRectIncrement X 0 t.1 ω) := by
  refine ⟨fun hinc h ↦ (forall_finset_map_eq_iff_forall_fin_map_eq
    (fun t ↦ aemeasurable_fieldRectIncrement hX h (t + h))
    (fun t ↦ aemeasurable_fieldRectIncrement hX 0 t)).mpr fun n ts ↦ ?_,
    fun hanch ↦ ⟨hX, fun n h s t ↦ ?_⟩⟩
  · simpa [zero_add] using hinc.2 n h (fun _ ↦ 0) ts
  · convert map_corner_sum_eq s t (fun r ↦ aemeasurable_fieldRectIncrement hX h (r + h))
      (fun r ↦ aemeasurable_fieldRectIncrement hX 0 r) (hanch h) using 2 <;> ext ω k
    · simp only [fieldRectIncrement_apply]
      rw [← rectIncrement_def (fun r ↦ rectIncrement (fun u ↦ X u ω) h (r + h)) (s k) (t k)]
      exact (rectIncrement_anchored_shift (fun u ↦ X u ω) h (s k) (t k)).symm
    · simp only [fieldRectIncrement_apply]
      rw [← rectIncrement_def (fun r ↦ rectIncrement (fun u ↦ X u ω) 0 r) (s k) (t k)]
      exact (rectIncrement_anchored_zero (fun u ↦ X u ω) (s k) (t k)).symm

end StochasticStationaryIncrements

end StationaryIncrements

/-! ### Path continuity, indistinguishability, proper decompositions, and Θ-equivalence -/

section ContinuityAndEquivalence

section PathContinuity

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}

/-- Almost-sure sample-path continuity for a random field `X : (Fin N → ℝ) → Ω → ℝ` together with
marginal `P`-a.e. measurability. -/
def HasAEContinuousPaths (X : (Fin N → ℝ) → Ω → ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  (∀ t, AEMeasurable (X t) P) ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω

theorem hasAEContinuousPaths_def (X : (Fin N → ℝ) → Ω → ℝ) (P : MeasureTheory.Measure Ω) :
    HasAEContinuousPaths X P =
      ((∀ t, AEMeasurable (X t) P) ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) := by rfl

theorem HasAEContinuousPaths.aemeasurable {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : HasAEContinuousPaths X P) (t : Fin N → ℝ) : AEMeasurable (X t) P := hX.1 t

theorem HasAEContinuousPaths.ae_continuous {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : HasAEContinuousPaths X P) : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := hX.2

/-- Almost-sure sample-path continuity for a random field `Y : PosOrthant N → Ω → ℝ` on `(0, ∞)^N`
together with marginal `P`-a.e. measurability. -/
def HasAEContinuousPosPaths (Y : PosOrthant N → Ω → ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  (∀ y, AEMeasurable (Y y) P) ∧ ∀ᵐ ω ∂P, Continuous fun y ↦ Y y ω

theorem hasAEContinuousPosPaths_def (Y : PosOrthant N → Ω → ℝ) (P : MeasureTheory.Measure Ω) :
    HasAEContinuousPosPaths Y P =
      ((∀ y, AEMeasurable (Y y) P) ∧ ∀ᵐ ω ∂P, Continuous fun y ↦ Y y ω) := by rfl

theorem HasAEContinuousPaths.lampertiTransform {X : (Fin N → ℝ) → Ω → ℝ} (Θ : Fin N → ℝ)
    (hX : HasAEContinuousPaths X P) :
    HasAEContinuousPosPaths (Papers.arxiv_2511_11110.lampertiTransform Θ X) P := by
  refine ⟨fun y ↦ (hX.1 (logPos y)).const_mul _, ?_⟩
  filter_upwards [hX.2] with ω hω
  exact (Real.continuous_exp.comp <| continuous_finset_sum_aux Finset.univ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_logPos)).mul
      (hω.comp continuous_logPos)

theorem HasAEContinuousPosPaths.lampertiInv {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hY : HasAEContinuousPosPaths Y P) :
    HasAEContinuousPaths (Papers.arxiv_2511_11110.lampertiInv Θ Y) P := by
  refine ⟨fun t ↦ (hY.1 (expPos t)).const_mul _, ?_⟩
  filter_upwards [hY.2] with ω hω
  exact (Real.continuous_exp.comp <| (continuous_finset_sum_aux Finset.univ fun i _ ↦
    continuous_const.mul (continuous_apply i)).neg).mul (hω.comp continuous_expPos)

@[simp] theorem hasAEContinuousPosPaths_lampertiTransform_iff {Θ : Fin N → ℝ}
    {X : (Fin N → ℝ) → Ω → ℝ} :
    HasAEContinuousPosPaths (lampertiTransform Θ X) P ↔ HasAEContinuousPaths X P :=
  ⟨fun h ↦ lampertiInv_lampertiTransform Θ X ▸ h.lampertiInv, fun h ↦ h.lampertiTransform Θ⟩

@[simp] theorem hasAEContinuousPaths_lampertiInv_iff {Θ : Fin N → ℝ} {Y : PosOrthant N → Ω → ℝ} :
    HasAEContinuousPaths (lampertiInv Θ Y) P ↔ HasAEContinuousPosPaths Y P :=
  ⟨fun h ↦ lampertiTransform_lampertiInv Θ Y ▸ h.lampertiTransform Θ, fun h ↦ h.lampertiInv⟩

end PathContinuity

/-- Two random fields `X` and `Y` indexed by `ι` are indistinguishable under `P` if almost every
realization agrees simultaneously across all parameters `t : ι`. -/
def FieldsIndistinguishable {ι Ω : Type*} [MeasurableSpace Ω] (X Y : ι → Ω → ℝ)
    (P : MeasureTheory.Measure Ω) : Prop := ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω

theorem fieldsIndistinguishable_def {ι Ω : Type*} [MeasurableSpace Ω] (X Y : ι → Ω → ℝ)
    (P : MeasureTheory.Measure Ω) : FieldsIndistinguishable X Y P = ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω :=
  by rfl

theorem FieldsIndistinguishable.refl {ι Ω : Type*} [MeasurableSpace Ω] (X : ι → Ω → ℝ)
    (P : MeasureTheory.Measure Ω) : FieldsIndistinguishable X X P :=
  Filter.Eventually.of_forall fun _ _ ↦ rfl

theorem FieldsIndistinguishable.symm {ι Ω : Type*} [MeasurableSpace Ω] {X Y : ι → Ω → ℝ}
    {P : MeasureTheory.Measure Ω} (h : FieldsIndistinguishable X Y P) :
    FieldsIndistinguishable Y X P := by filter_upwards [h] with ω hω t; exact (hω t).symm

theorem FieldsIndistinguishable.trans {ι Ω : Type*} [MeasurableSpace Ω] {X Y Z : ι → Ω → ℝ}
    {P : MeasureTheory.Measure Ω} (hXY : FieldsIndistinguishable X Y P)
    (hYZ : FieldsIndistinguishable Y Z P) : FieldsIndistinguishable X Z P := by
  filter_upwards [hXY, hYZ] with ω h1 h2 t; exact (h1 t).trans (h2 t)

/-- Setoid of random fields modulo `P`-indistinguishability. -/
def fieldsIndistinguishableSetoid (ι : Type*) {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) : Setoid (ι → Ω → ℝ) where
  r X Y := FieldsIndistinguishable X Y P
  iseqv := ⟨fun X ↦ FieldsIndistinguishable.refl X P, FieldsIndistinguishable.symm,
    FieldsIndistinguishable.trans⟩

theorem FieldsIndistinguishable.ae_eq {ι Ω : Type*} [MeasurableSpace Ω] {X Y : ι → Ω → ℝ}
    {P : MeasureTheory.Measure Ω} (h : FieldsIndistinguishable X Y P) (t : ι) : X t =ᵐ[P] Y t :=
  by filter_upwards [h] with ω hω; exact hω t

private theorem denseRange_ratCast_pi (N : ℕ) :
    DenseRange (fun (q : Fin N → ℚ) (i : Fin N) ↦ (q i : ℝ)) :=
  DenseRange.piMap fun _ ↦ Rat.denseRange_cast

/-- Two fields on `Fin N → ℝ` with a.e. continuous paths that agree almost surely at every rational
grid point `q : Fin N → ℚ` are indistinguishable. -/
theorem fieldsIndistinguishable_of_rat_ae_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X Y : (Fin N → ℝ) → Ω → ℝ} {P : MeasureTheory.Measure Ω}
    (hX : HasAEContinuousPaths X P) (hY : HasAEContinuousPaths Y P)
    (hq : ∀ q : Fin N → ℚ, X (fun i ↦ (q i : ℝ)) =ᵐ[P] Y (fun i ↦ (q i : ℝ))) :
    FieldsIndistinguishable X Y P := by
  filter_upwards [hX.2, hY.2, MeasureTheory.ae_all_iff.mpr hq] with ω hcontX hcontY hωq
  exact congrFun ((denseRange_ratCast_pi N).equalizer hcontX hcontY (funext hωq))

/-- Two modifications on `Fin N → ℝ` with a.e. continuous sample paths are indistinguishable. -/
theorem fieldsIndistinguishable_of_forall_ae_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X Y : (Fin N → ℝ) → Ω → ℝ} {P : MeasureTheory.Measure Ω}
    (hX : HasAEContinuousPaths X P) (hY : HasAEContinuousPaths Y P)
    (h : ∀ t : Fin N → ℝ, X t =ᵐ[P] Y t) : FieldsIndistinguishable X Y P :=
  fieldsIndistinguishable_of_rat_ae_eq hX hY fun q ↦ h fun i ↦ (q i : ℝ)

/-- A deterministic function `W : (Fin N → ℝ) → ℝ` admits a proper-coordinate decomposition if it
can be written as `∑_{u ⊊ {1, …, N}} H^{(u)}(t_u)`, where each summand omits at least one
coordinate. -/
def IsProperCoordDecomp {N : ℕ} (W : (Fin N → ℝ) → ℝ) : Prop :=
  ∃ H : ∀ u : Finset (Fin N), ((u → ℝ) → ℝ),
    ∀ t, W t =
      ∑ u ∈ (Finset.univ : Finset (Fin N)).powerset.erase Finset.univ, H u (fun j ↦ t j.1)

theorem isProperCoordDecomp_def {N : ℕ} (W : (Fin N → ℝ) → ℝ) :
    IsProperCoordDecomp W =
      ∃ H : ∀ u : Finset (Fin N), ((u → ℝ) → ℝ),
        ∀ t, W t =
          ∑ u ∈ (Finset.univ : Finset (Fin N)).powerset.erase Finset.univ,
            H u (fun j ↦ t j.1) := by rfl

/-- A deterministic function `F : (Fin N → ℝ) → ℝ` admits a nonempty-proper-coordinate
decomposition if it can be written as `∑_{∅ ≠ v ⊊ {1, …, N}} f^{(v)}(t_v)`. -/
def IsNonemptyProperCoordDecomp {N : ℕ} (F : (Fin N → ℝ) → ℝ) : Prop :=
  ∃ f : ∀ v : Finset (Fin N), ((v → ℝ) → ℝ),
    ∀ t, F t =
      ∑ v ∈ ((Finset.univ : Finset (Fin N)).powerset.erase Finset.univ).erase ∅,
        f v (fun j ↦ t j.1)

theorem isNonemptyProperCoordDecomp_def {N : ℕ} (F : (Fin N → ℝ) → ℝ) :
    IsNonemptyProperCoordDecomp F =
      ∃ f : ∀ v : Finset (Fin N), ((v → ℝ) → ℝ),
        ∀ t, F t =
          ∑ v ∈ ((Finset.univ : Finset (Fin N)).powerset.erase Finset.univ).erase ∅,
            f v (fun j ↦ t j.1) := by rfl

theorem IsNonemptyProperCoordDecomp.isProperCoordDecomp {N : ℕ} {F : (Fin N → ℝ) → ℝ}
    (hF : IsNonemptyProperCoordDecomp F) : IsProperCoordDecomp F := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun u x ↦ if u = ∅ then 0 else f u x, fun t ↦ ?_⟩
  rw [hf t]
  by_cases hempty : (∅ : Finset (Fin N)) ∈
      (Finset.univ : Finset (Fin N)).powerset.erase Finset.univ
  · rw [← Finset.add_sum_erase _ _ hempty]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
  · rw [Finset.erase_eq_of_notMem hempty]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [show u ≠ ∅ from fun h ↦ hempty (h ▸ hu)]

private def extendSubvecZero {N : ℕ} (u : Finset (Fin N)) (x : u → ℝ) : Fin N → ℝ :=
  fun i ↦ if hi : i ∈ u then x ⟨i, hi⟩ else 0

private theorem extendSubvecZero_restrict {N : ℕ} (u : Finset (Fin N)) (t : Fin N → ℝ) :
    extendSubvecZero u (fun j : u ↦ t j.1) = coordSplice uᶜ 0 t := by
  ext i; by_cases hi : i ∈ u <;> simp [extendSubvecZero, hi]

private theorem eq_sum_erase_empty_of_rectIncrement_zero {N : ℕ} {W : (Fin N → ℝ) → ℝ}
    {t : Fin N → ℝ} (h0 : rectIncrement W 0 t = 0) :
    ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (-1 : ℝ) ^ (v.card + 1) * W (coordSplice v 0 t) = W t := by
  have hpow : rectIncrement W 0 t =
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset, (-1 : ℝ) ^ v.card * W (coordSplice v 0 t) := by
    simp [rectIncrement_def, Finset.powerset_univ]
  rw [hpow, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Finset.univ)] at h0
  simp only [Finset.card_empty, pow_zero, coordSplice_empty, one_mul] at h0
  have hneg :
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ (v.card + 1) * W (coordSplice v 0 t) =
        -∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
          (-1 : ℝ) ^ v.card * W (coordSplice v 0 t) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [pow_succ]; ring
  linarith

/-- A function `W : (Fin N → ℝ) → ℝ` has vanishing rectangular increments on all rectangles if and
only if it admits a proper-coordinate decomposition `∑_{u ⊊ {1, …, N}} H^{(u)}(t_u)`. -/
theorem rectIncrement_eq_zero_iff_isProperCoordDecomp {N : ℕ} {W : (Fin N → ℝ) → ℝ} :
    (∀ s t, rectIncrement W s t = 0) ↔ IsProperCoordDecomp W := by
  constructor
  · intro hW
    refine ⟨fun u x ↦ (-1 : ℝ) ^ (uᶜ.card + 1) * W (extendSubvecZero u x), fun t ↦ ?_⟩
    rw [← eq_sum_erase_empty_of_rectIncrement_zero (hW 0 t)]
    refine Finset.sum_bij (fun v _ ↦ vᶜ) ?_ ?_ ?_ fun v _ ↦ by simp [extendSubvecZero_restrict]
    · intro v hv
      refine Finset.mem_erase.mpr ⟨fun hc ↦ (Finset.mem_erase.mp hv).1
        (by simpa [hc] using (compl_compl v).symm), Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    · intro v₁ _ v₂ _ hEq; simpa using congrArg Compl.compl hEq
    · intro u hu
      refine ⟨uᶜ, Finset.mem_erase.mpr ⟨fun hc ↦ (Finset.mem_erase.mp hu).1
        (by simpa [hc] using (compl_compl u).symm),
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, compl_compl u⟩
  · rintro ⟨H, hH⟩ s t
    rw [funext hH, rectIncrement_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hcompl_ne : uᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hc ↦
      (Finset.mem_erase.mp hu).1 (by simpa [hc] using (compl_compl u).symm)
    obtain ⟨i, hiu⟩ := hcompl_ne
    refine rectIncrement_eq_zero_of_indep i (fun x c ↦ ?_) s t
    congr 1; ext ⟨j, hju⟩
    simp [Function.update, show j ≠ i from fun hEq ↦ Finset.mem_compl.mp hiu (hEq ▸ hju)]

/-- If `F 0 = 0`, then `F` has vanishing rectangular increments everywhere if and only if `F`
admits a nonempty-proper-coordinate decomposition `∑_{∅ ≠ v ⊊ {1, …, N}} f^{(v)}(t_v)`. -/
theorem rectIncrement_eq_zero_iff_isNonemptyProperCoordDecomp {N : ℕ} {F : (Fin N → ℝ) → ℝ}
    (hF0 : F 0 = 0) : (∀ s t, rectIncrement F s t = 0) ↔ IsNonemptyProperCoordDecomp F := by
  refine ⟨fun hF ↦ ?_,
    fun h ↦ rectIncrement_eq_zero_iff_isProperCoordDecomp.mpr h.isProperCoordDecomp⟩
  refine ⟨fun u x ↦ (-1 : ℝ) ^ (uᶜ.card + 1) * F (extendSubvecZero u x), fun t ↦ ?_⟩
  have hbase' : F t =
      ∑ v ∈ ((Finset.univ : Finset (Fin N)).powerset.erase ∅).erase Finset.univ,
        (-1 : ℝ) ^ (v.card + 1) * F (coordSplice v 0 t) := by
    rw [← eq_sum_erase_empty_of_rectIncrement_zero (hF 0 t)]
    by_cases huniv : (Finset.univ : Finset (Fin N)) ∈
        (Finset.univ : Finset (Fin N)).powerset.erase ∅
    · rw [← Finset.add_sum_erase _ _ huniv]; simp [hF0]
    · rw [Finset.erase_eq_of_notMem huniv]
  rw [hbase']
  refine Finset.sum_bij (fun v _ ↦ vᶜ) ?_ ?_ ?_ fun v _ ↦ by simp [extendSubvecZero_restrict]
  · intro v hv
    refine Finset.mem_erase.mpr ⟨fun hc ↦ (Finset.mem_erase.mp hv).1
      (by simpa [hc] using (compl_compl v).symm), Finset.mem_erase.mpr
      ⟨fun hc ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        (by simpa [hc] using (compl_compl v).symm), Finset.mem_powerset.mpr (Finset.subset_univ _)⟩⟩
  · intro v₁ _ v₂ _ hEq; simpa using congrArg Compl.compl hEq
  · intro u hu
    refine ⟨uᶜ, Finset.mem_erase.mpr ⟨fun hc ↦ (Finset.mem_erase.mp hu).1
      (by simpa [hc] using (compl_compl u).symm), Finset.mem_erase.mpr
      ⟨fun hc ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        (by simpa [hc] using (compl_compl u).symm),
      Finset.mem_powerset.mpr (Finset.subset_univ _)⟩⟩, compl_compl u⟩

/-- Specialization of `rectIncrement_eq_zero_iff_isNonemptyProperCoordDecomp` when `F` vanishes on
the zero-sum hyperplane `{t | ∑ i, t i = 0}`. -/
theorem rectIncrement_eq_zero_iff_isNonemptyProperCoordDecomp_of_sum_zero {N : ℕ}
    {F : (Fin N → ℝ) → ℝ} (hF : ∀ t, ∑ i, t i = 0 → F t = 0) :
    (∀ s t, rectIncrement F s t = 0) ↔ IsNonemptyProperCoordDecomp F :=
  rectIncrement_eq_zero_iff_isNonemptyProperCoordDecomp (hF 0 (by simp))

/-- Alternating boundary-sum recovery formula: for every proper-coordinate decomposition `W`,
`W t` equals `∑_{∅ ≠ v ⊆ {1, …, N}} (-1)^{|v| + 1} W(0_v : t_{-v})`. -/
theorem sum_neg_one_pow_coordSplice_zero_eq_of_isProperCoordDecomp {N : ℕ} {W : (Fin N → ℝ) → ℝ}
    (hW : IsProperCoordDecomp W) (t : Fin N → ℝ) :
    ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (-1 : ℝ) ^ (v.card + 1) * W (coordSplice v 0 t) = W t :=
  eq_sum_erase_empty_of_rectIncrement_zero
    ((rectIncrement_eq_zero_iff_isProperCoordDecomp.mpr hW) 0 t)

/-- Single-summand boundary recovery identity for any function `H` depending only on a proper
coordinate subset `u ≠ Finset.univ`. -/
theorem sum_neg_one_pow_coordSplice_zero_proper_term {N : ℕ} {u : Finset (Fin N)}
    (hu : u ≠ Finset.univ) (H : (u → ℝ) → ℝ) (t : Fin N → ℝ) :
    ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (-1 : ℝ) ^ (v.card + 1) * H (fun j ↦ coordSplice v 0 t j.1) = H (fun j ↦ t j.1) := by
  classical
  have hW : IsProperCoordDecomp fun x : Fin N → ℝ ↦ H fun j ↦ x j.1 := by
    refine ⟨fun w x ↦ if hw : w = u then H (hw ▸ x) else 0, fun x ↦ ?_⟩
    have hu_mem : u ∈ (Finset.univ : Finset (Fin N)).powerset.erase Finset.univ :=
      Finset.mem_erase.mpr ⟨hu, Finset.mem_powerset.mpr (Finset.subset_univ u)⟩
    rw [← Finset.add_sum_erase _ _ hu_mem]
    simp only [↓reduceDIte]
    rw [Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_erase.mp hw).1], add_zero]
  exact sum_neg_one_pow_coordSplice_zero_eq_of_isProperCoordDecomp hW t

/-- Deterministic boundary-uniqueness principle: if `W` has zero rectangular increments everywhere
and vanishes whenever at least one coordinate is zero, then `W` vanishes identically. -/
theorem eq_zero_of_rectIncrement_eq_zero_of_boundary_zero {N : ℕ} {W : (Fin N → ℝ) → ℝ}
    (hrect : ∀ s t, rectIncrement W s t = 0)
    (hbd : ∀ t, (∃ l, t l = 0) → W t = 0) (t : Fin N → ℝ) : W t = 0 := by
  rw [← sum_neg_one_pow_coordSplice_zero_eq_of_isProperCoordDecomp
    (rectIncrement_eq_zero_iff_isProperCoordDecomp.mp hrect) t]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  obtain ⟨l, hlv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
  rw [hbd (coordSplice v 0 t) ⟨l, by simp [hlv]⟩, mul_zero]

section ThetaEquiv

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}

/-- Two random fields `X` and `Y` are equivalent with respect to parameter `Θ` if for all
`s, t : Fin N → ℝ`, the rectangular increment of `r ↦ exp (∑ i, Θ i * r i) * (X r ω - Y r ω)`
between `s` and `t` vanishes `P`-almost surely. -/
def ThetaEquivalent (Θ : Fin N → ℝ) (X Y : (Fin N → ℝ) → Ω → ℝ)
    (P : MeasureTheory.Measure Ω) : Prop :=
  ∀ s t : Fin N → ℝ,
    (fun ω ↦ rectIncrement (fun r ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω)) s t) =ᵐ[P] 0

theorem thetaEquivalent_def (Θ : Fin N → ℝ) (X Y : (Fin N → ℝ) → Ω → ℝ)
    (P : MeasureTheory.Measure Ω) :
    ThetaEquivalent Θ X Y P =
      ∀ s t : Fin N → ℝ,
        (fun ω ↦ rectIncrement (fun r ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω)) s t)
          =ᵐ[P] 0 := by rfl

theorem ThetaEquivalent.refl (Θ : Fin N → ℝ) (X : (Fin N → ℝ) → Ω → ℝ)
    (P : MeasureTheory.Measure Ω) : ThetaEquivalent Θ X X P := fun s t ↦
  Filter.Eventually.of_forall fun _ ↦ by
    simp only [sub_self, mul_zero]; exact rectIncrement_zero s t

theorem ThetaEquivalent.symm {Θ : Fin N → ℝ} {X Y : (Fin N → ℝ) → Ω → ℝ}
    (h : ThetaEquivalent Θ X Y P) : ThetaEquivalent Θ Y X P := fun s t ↦ by
  filter_upwards [h s t] with ω hω
  have hneg : (fun r ↦ Real.exp (∑ i, Θ i * r i) * (Y r ω - X r ω)) =
      fun r ↦ -(Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω)) := funext fun _ ↦ by ring
  rw [hneg, rectIncrement_neg]
  simpa using neg_eq_zero.mpr hω

theorem ThetaEquivalent.trans {Θ : Fin N → ℝ} {X Y Z : (Fin N → ℝ) → Ω → ℝ}
    (hXY : ThetaEquivalent Θ X Y P) (hYZ : ThetaEquivalent Θ Y Z P) :
    ThetaEquivalent Θ X Z P := fun s t ↦ by
  filter_upwards [hXY s t, hYZ s t] with ω h1 h2
  have hsplit : (fun r ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Z r ω)) =
      fun r ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω) +
        Real.exp (∑ i, Θ i * r i) * (Y r ω - Z r ω) := funext fun _ ↦ by ring
  rw [hsplit, rectIncrement_add]
  change rectIncrement _ s t + rectIncrement _ s t = 0
  linarith [show rectIncrement (fun r ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω)) s t = 0
      from h1,
    show rectIncrement (fun r ↦ Real.exp (∑ i, Θ i * r i) * (Y r ω - Z r ω)) s t = 0 from h2]

/-- Setoid of random fields on `Fin N → ℝ` modulo `ThetaEquivalent Θ · · P`. -/
def thetaEquivalentSetoid (Θ : Fin N → ℝ) (P : MeasureTheory.Measure Ω) :
    Setoid ((Fin N → ℝ) → Ω → ℝ) where
  r X Y := ThetaEquivalent Θ X Y P
  iseqv := ⟨fun X ↦ ThetaEquivalent.refl Θ X P, ThetaEquivalent.symm, ThetaEquivalent.trans⟩

theorem FieldsIndistinguishable.thetaEquivalent {X Y : (Fin N → ℝ) → Ω → ℝ} (Θ : Fin N → ℝ)
    (h : FieldsIndistinguishable X Y P) : ThetaEquivalent Θ X Y P := fun s t ↦ by
  filter_upwards [h] with ω hω
  have hzero : (fun r ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω)) = 0 :=
    funext fun r ↦ by simp [hω r]
  rw [hzero, rectIncrement_zero]; rfl

/-- Almost-sure proper-coordinate decomposition of `t ↦ exp (∑ i, Θ i * t i) * (X t ω - Y t ω)`
implies `ThetaEquivalent Θ X Y P`. -/
theorem thetaEquivalent_of_ae_isProperCoordDecomp {Θ : Fin N → ℝ} {X Y : (Fin N → ℝ) → Ω → ℝ}
    (h : ∀ᵐ ω ∂P,
      IsProperCoordDecomp (fun t ↦ Real.exp (∑ i, Θ i * t i) * (X t ω - Y t ω))) :
    ThetaEquivalent Θ X Y P := fun s t ↦ by
  filter_upwards [h] with ω hω
  exact rectIncrement_eq_zero_iff_isProperCoordDecomp.mpr hω s t

/-- Under almost-sure path continuity of `X` and `Y`, `ThetaEquivalent Θ X Y P` holds if and only
if for `P`-almost every `ω`, `t ↦ exp (∑ i, Θ i * t i) * (X t ω - Y t ω)` admits a
proper-coordinate decomposition `∑_{|u| ≠ N} H^{(u)}(t_u)`. -/
theorem thetaEquivalent_iff_ae_isProperCoordDecomp {Θ : Fin N → ℝ} {X Y : (Fin N → ℝ) → Ω → ℝ}
    (hX : HasAEContinuousPaths X P) (hY : HasAEContinuousPaths Y P) :
    ThetaEquivalent Θ X Y P ↔
      ∀ᵐ ω ∂P, IsProperCoordDecomp (fun t ↦ Real.exp (∑ i, Θ i * t i) * (X t ω - Y t ω)) := by
  refine ⟨fun hXY ↦ ?_, thetaEquivalent_of_ae_isProperCoordDecomp⟩
  have hrat : ∀ p : (Fin N → ℚ) × (Fin N → ℚ),
      (fun ω ↦ rectIncrement (fun r ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω))
        (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ))) =ᵐ[P] 0 :=
    fun p ↦ hXY (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ))
  have hdense : DenseRange
      (fun p : (Fin N → ℚ) × (Fin N → ℚ) ↦ ((fun i ↦ (p.1 i : ℝ)), (fun i ↦ (p.2 i : ℝ)))) :=
    (denseRange_ratCast_pi N).prodMap (denseRange_ratCast_pi N)
  filter_upwards [hX.2, hY.2, MeasureTheory.ae_all_iff.mpr hrat] with ω hcontX hcontY hωq
  refine rectIncrement_eq_zero_iff_isProperCoordDecomp.mp fun s t ↦ ?_
  have hcontZ : Continuous fun r : Fin N → ℝ ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω) :=
    (Real.continuous_exp.comp <|
      continuous_finset_sum_aux Finset.univ fun i _ ↦
        continuous_const.mul (continuous_apply i)).mul (hcontX.sub hcontY)
  have hcontRect : Continuous fun st : (Fin N → ℝ) × (Fin N → ℝ) ↦
      rectIncrement (fun r ↦ Real.exp (∑ i, Θ i * r i) * (X r ω - Y r ω)) st.1 st.2 := by
    simp_rw [rectIncrement_def]
    exact continuous_finset_sum_aux Finset.univ fun v _ ↦
      continuous_const.mul (hcontZ.comp (continuous_coordSplice v continuous_fst continuous_snd))
  exact congrFun (hdense.equalizer hcontRect continuous_const (funext hωq)) (s, t)

/-- Stochastic boundary-uniqueness theorem: two path-continuous fields `X` and `Y` that are
`Θ`-equivalent and agree a.e. at every point having at least one zero coordinate are
indistinguishable. -/
theorem fieldsIndistinguishable_of_thetaEquivalent_of_boundary_ae_eq {Θ : Fin N → ℝ}
    {X Y : (Fin N → ℝ) → Ω → ℝ} (hX : HasAEContinuousPaths X P) (hY : HasAEContinuousPaths Y P)
    (hXY : ThetaEquivalent Θ X Y P) (hbd : ∀ t : Fin N → ℝ, (∃ l, t l = 0) → X t =ᵐ[P] Y t) :
    FieldsIndistinguishable X Y P := by
  have hrat_bd : ∀ p : Fin N × (Fin N → ℚ),
      X (Function.update (fun i ↦ (p.2 i : ℝ)) p.1 0) =ᵐ[P]
        Y (Function.update (fun i ↦ (p.2 i : ℝ)) p.1 0) :=
    fun p ↦ hbd _ ⟨p.1, Function.update_self p.1 0 _⟩
  filter_upwards [hX.2, hY.2, MeasureTheory.ae_all_iff.mpr hrat_bd,
    (thetaEquivalent_iff_ae_isProperCoordDecomp hX hY).mp hXY] with ω hcontX hcontY hωbd hωW t
  have hW_bd : ∀ x : Fin N → ℝ, (∃ l, x l = 0) →
      Real.exp (∑ i, Θ i * x i) * (X x ω - Y x ω) = 0 := by
    rintro x ⟨l, hxl⟩
    have hEq := congrFun ((denseRange_ratCast_pi N).equalizer
      (hcontX.comp (continuous_id.update l continuous_const))
      (hcontY.comp (continuous_id.update l continuous_const))
      (funext fun q ↦ hωbd (l, q))) x
    change X (Function.update x l 0) ω = Y (Function.update x l 0) ω at hEq
    have hupd : Function.update x l 0 = x := by
      ext j; by_cases hj : j = l
      · subst hj; simp [hxl]
      · simp [Function.update, hj]
    rw [hupd] at hEq; simp [hEq]
  have hW_zero := eq_zero_of_rectIncrement_eq_zero_of_boundary_zero
    (rectIncrement_eq_zero_iff_isProperCoordDecomp.mpr hωW) hW_bd t
  exact sub_eq_zero.mp ((mul_eq_zero.mp hW_zero).resolve_left (Real.exp_ne_zero _))

/-- One-dimensional (`N = 1`) uniqueness up to modification: if `X 0 =ᵐ[P] Y 0` and `X, Y` are
`Θ`-equivalent, then `X t =ᵐ[P] Y t` for every `t : Fin 1 → ℝ`. -/
theorem thetaEquivalent_one_ae_eq {Θ : Fin 1 → ℝ} {X Y : (Fin 1 → ℝ) → Ω → ℝ}
    (h0 : X 0 =ᵐ[P] Y 0) (hXY : ThetaEquivalent Θ X Y P) (t : Fin 1 → ℝ) : X t =ᵐ[P] Y t := by
  filter_upwards [h0, hXY 0 t] with ω hω0 hωt
  have hrect :
      rectIncrement (fun r ↦ Real.exp (∑ i : Fin 1, Θ i * r i) * (X r ω - Y r ω)) 0 t =
        Real.exp (Θ 0 * t 0) * (X t ω - Y t ω) := by
    have hsub := subRectIncrement_singleton (0 : Fin 1)
      (fun r ↦ Real.exp (∑ i : Fin 1, Θ i * r i) * (X r ω - Y r ω)) 0 t t
    have huniv : ({0} : Finset (Fin 1)) = Finset.univ := by ext i; fin_cases i; simp
    rw [huniv, subRectIncrement_univ] at hsub
    rw [hsub, coordDiff_apply]
    simp only [Pi.zero_apply]
    have hupd_t : Function.update t (0 : Fin 1) (t 0) = t := Function.update_eq_self _ _
    have hupd_0 : Function.update t (0 : Fin 1) 0 = 0 := by ext i; fin_cases i; simp
    rw [hupd_t, hupd_0]; simp [hω0]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hrect ▸ hωt)).resolve_left (Real.exp_ne_zero _))

/-- One-dimensional (`N = 1`) classical uniqueness: if `X, Y` have a.e. continuous paths,
`X 0 =ᵐ[P] Y 0`, and `ThetaEquivalent Θ X Y P`, then `X` and `Y` are indistinguishable. -/
theorem fieldsIndistinguishable_of_thetaEquivalent_one {Θ : Fin 1 → ℝ}
    {X Y : (Fin 1 → ℝ) → Ω → ℝ} (hX : HasAEContinuousPaths X P) (hY : HasAEContinuousPaths Y P)
    (h0 : X 0 =ᵐ[P] Y 0) (hXY : ThetaEquivalent Θ X Y P) : FieldsIndistinguishable X Y P :=
  fieldsIndistinguishable_of_forall_ae_eq hX hY (thetaEquivalent_one_ae_eq h0 hXY)

end ThetaEquiv

end ContinuityAndEquivalence

/-! ### Non-degenerate smooth stationary random field witness on `AddCircle (2 * π)` -/

section HarmonicWitness

scoped instance instFactTwoMulPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Smooth `N`-parameter stationary random field `X(t, ω) = cos(ω + ∑ i, t i)` on the probability
space `(AddCircle (2 * π), AddCircle.haarAddCircle)`. -/
noncomputable def harmonicStationaryField (N : ℕ) (t : Fin N → ℝ)
    (ω : AddCircle (2 * Real.pi)) : ℝ := Real.cos_periodic.lift (ω + ↑(∑ i, t i))

theorem harmonicStationaryField_def (N : ℕ) (t : Fin N → ℝ) (ω : AddCircle (2 * Real.pi)) :
    harmonicStationaryField N t ω = Real.cos_periodic.lift (ω + ↑(∑ i, t i)) := by rfl

@[simp] theorem harmonicStationaryField_coe (N : ℕ) (t : Fin N → ℝ) (φ : ℝ) :
    harmonicStationaryField N t (φ : AddCircle (2 * Real.pi)) = Real.cos (φ + ∑ i, t i) := by
  rw [harmonicStationaryField, ← AddCircle.coe_add, Function.Periodic.lift_coe]

theorem harmonicStationaryField_add (N : ℕ) (t s : Fin N → ℝ) (ω : AddCircle (2 * Real.pi)) :
    harmonicStationaryField N (t + s) ω = harmonicStationaryField N t (ω + ↑(∑ i, s i)) := by
  simp only [harmonicStationaryField, Pi.add_apply, Finset.sum_add_distrib, AddCircle.coe_add]
  congr 1; abel

private theorem continuous_cos_lift :
    Continuous (Real.cos_periodic.lift : AddCircle (2 * Real.pi) → ℝ) :=
  continuous_coinduced_dom.mpr Real.continuous_cos

@[fun_prop] theorem continuous_harmonicStationaryField (N : ℕ) :
    Continuous fun p : (Fin N → ℝ) × AddCircle (2 * Real.pi) ↦
      harmonicStationaryField N p.1 p.2 :=
  continuous_cos_lift.comp <| continuous_snd.add <|
    (AddCircle.continuous_mk' (2 * Real.pi)).comp <|
      continuous_finset_sum_aux Finset.univ fun i _ ↦ (continuous_apply i).comp continuous_fst

theorem continuous_harmonicStationaryField_paths (N : ℕ) (ω : AddCircle (2 * Real.pi)) :
    Continuous fun t : Fin N → ℝ ↦ harmonicStationaryField N t ω :=
  (continuous_harmonicStationaryField N).comp (continuous_id.prodMk continuous_const)

theorem continuous_harmonicStationaryField_marginals (N : ℕ) (t : Fin N → ℝ) :
    Continuous (harmonicStationaryField N t) :=
  (continuous_harmonicStationaryField N).comp (continuous_const.prodMk continuous_id)

/-- `harmonicStationaryField N` is a stationary random field under the normalized Haar probability
measure `AddCircle.haarAddCircle`. -/
theorem isStationaryField_harmonicStationaryField (N : ℕ) :
    IsStationaryField (harmonicStationaryField N) AddCircle.haarAddCircle := by
  refine ⟨fun t ↦ (continuous_harmonicStationaryField_marginals N t).measurable.aemeasurable,
    fun s I ↦ ?_⟩
  let c : AddCircle (2 * Real.pi) := ↑(∑ i, s i)
  let F : AddCircle (2 * Real.pi) → (I → ℝ) := fun ω t ↦ harmonicStationaryField N t.1 ω
  have hF : Measurable F := .of_eval fun t ↦
    (continuous_harmonicStationaryField_marginals N t.1).measurable
  have hshift : (fun ω (t : I) ↦ harmonicStationaryField N (t.1 + s) ω) = F ∘ (· + c) :=
    funext fun ω ↦ funext fun t ↦ harmonicStationaryField_add N t.1 s ω
  rw [hshift, ← MeasureTheory.Measure.map_map hF (measurable_add_const c),
    (MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle c).map_eq]

/-- `harmonicStationaryField N` has continuous (hence almost-surely continuous) sample paths. -/
theorem hasAEContinuousPaths_harmonicStationaryField (N : ℕ) :
    HasAEContinuousPaths (harmonicStationaryField N) AddCircle.haarAddCircle :=
  ⟨fun t ↦ (continuous_harmonicStationaryField_marginals N t).measurable.aemeasurable,
    Filter.Eventually.of_forall (continuous_harmonicStationaryField_paths N)⟩

/-- Applying `lampertiTransform Θ` to `harmonicStationaryField N` produces a concrete
`Θ`-self-similar field on `PosOrthant N` with a.e. continuous paths. -/
theorem isSelfSimilarField_lampertiTransform_harmonicStationaryField (N : ℕ) (Θ : Fin N → ℝ) :
    IsSelfSimilarField Θ (lampertiTransform Θ (harmonicStationaryField N))
      AddCircle.haarAddCircle :=
  (isStationaryField_harmonicStationaryField N).lampertiTransform Θ

private theorem cos_add_nat_mul_pi (φ : ℝ) :
    ∀ k : ℕ, Real.cos (φ + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.cos φ
  | 0 => by simp
  | k + 1 => by
      have hsplit : φ + ((k + 1 : ℕ) : ℝ) * Real.pi = φ + (k : ℝ) * Real.pi + Real.pi := by
        push_cast; ring
      rw [hsplit, Real.cos_add_pi, cos_add_nat_mul_pi φ k, pow_succ]; ring

/-- Explicit evaluation of the rectangular increment of `harmonicStationaryField N` on `[0, π]^N`
at `(φ : AddCircle (2 * π))`: every corner contributes `(-1)^N * cos φ`, totaling
`(-2)^N * cos φ`. -/
theorem fieldRectIncrement_harmonicStationaryField_zero_pi_coe (N : ℕ) (φ : ℝ) :
    fieldRectIncrement (harmonicStationaryField N) 0 (fun _ ↦ Real.pi)
        (φ : AddCircle (2 * Real.pi)) = (-2 : ℝ) ^ N * Real.cos φ := by
  rw [fieldRectIncrement_apply, rectIncrement_def]
  have hterm : ∀ v : Finset (Fin N), (-1 : ℝ) ^ v.card *
      harmonicStationaryField N (coordSplice v 0 fun _ ↦ Real.pi) (φ : AddCircle (2 * Real.pi)) =
        (-1 : ℝ) ^ N * Real.cos φ := fun v ↦ by
    rw [harmonicStationaryField_coe]
    have hite : (fun i : Fin N ↦ coordSplice v 0 (fun _ ↦ Real.pi) i) =
        fun i ↦ if i ∈ vᶜ then Real.pi else 0 := by ext i; by_cases hi : i ∈ v <;> simp [hi]
    have hsum : (∑ i : Fin N, coordSplice v 0 (fun _ ↦ Real.pi) i) = (vᶜ.card : ℝ) * Real.pi := by
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcard : v.card + vᶜ.card = N := by simp
    rw [hsum, cos_add_nat_mul_pi, ← mul_assoc, ← pow_add, hcard]
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow]; ring

/-- Non-degeneracy of `harmonicStationaryField N`: its rectangular increment on `[0, π]^N` is not
`AddCircle.haarAddCircle`-almost-everywhere zero. -/
theorem fieldRectIncrement_harmonicStationaryField_not_ae_zero (N : ℕ) :
    ¬ (fieldRectIncrement (harmonicStationaryField N) 0 (fun _ ↦ Real.pi)
        =ᵐ[AddCircle.haarAddCircle] 0) := by
  intro hae
  have hcont : Continuous (fieldRectIncrement (harmonicStationaryField N) 0 (fun _ ↦ Real.pi)) := by
    simp_rw [fieldRectIncrement_def, rectIncrement_def]
    exact continuous_finset_sum_aux Finset.univ fun _ _ ↦
      continuous_const.mul (continuous_harmonicStationaryField_marginals N _)
  have h0 := congrFun ((hcont.ae_eq_iff_eq AddCircle.haarAddCircle continuous_const).mp hae)
    ((0 : ℝ) : AddCircle (2 * Real.pi))
  rw [fieldRectIncrement_harmonicStationaryField_zero_pi_coe, Real.cos_zero, mul_one] at h0
  exact pow_ne_zero N (by norm_num) h0

/-- For every positive dimension `N` (`[NeZero N]`) and every `ω : AddCircle (2 * π)`, the sample
path `t ↦ harmonicStationaryField N t ω` is non-constant. -/
theorem harmonicStationaryField_not_const_paths (N : ℕ) [NeZero N]
    (ω : AddCircle (2 * Real.pi)) :
    ¬ ∀ t s : Fin N → ℝ, harmonicStationaryField N t ω = harmonicStationaryField N s ω := by
  induction ω using QuotientAddGroup.induction_on with | H φ =>
  intro hconst; let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have h1 := hconst 0 (Function.update 0 i₀ Real.pi)
  have h2 := hconst 0 (Function.update 0 i₀ (Real.pi / 2))
  simp only [harmonicStationaryField_coe, Pi.zero_apply, Finset.sum_const_zero, add_zero,
    Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase] at h1 h2
  rw [Real.cos_add_pi] at h1; rw [Real.cos_add_pi_div_two] at h2
  have hpyth := Real.cos_sq_add_sin_sq φ
  rw [show Real.cos φ = 0 by linarith, show Real.sin φ = 0 by linarith] at hpyth
  norm_num at hpyth

end HarmonicWitness

end Papers.arxiv_2511_11110
