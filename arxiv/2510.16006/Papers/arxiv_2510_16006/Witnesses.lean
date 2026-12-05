module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. Kozyreva, V. V. Ryzhikov, "Generic
   extensions are recurrent for aperiodic probability automorphisms", arXiv:2510.16006,
   https://arxiv.org/abs/2510.16006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16006.RecurrenceGeneric

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.ProductMeasure

/-!
# Domain-Authentic Non-Vacuity and Separation Witnesses

This module verifies that the hypotheses of Theorems 1 and 2 of Kozyreva and Ryzhikov
(`arXiv:2510.16006v1`, `kr.tex`) are jointly inhabited on canonical,
non-degenerate standard probability spaces, and that the recurrent extension class `Rec(S)` is a
nontrivial proper subset of `Ext(S)`:
1. `exists_irrationalCircleRotation_recurrent_witnesses` and
   `exists_ergodic_irrationalCircleRotation_witnesses`: on `(UnitAddCircle,
   AddCircle.haarAddCircle)` with irrational rotation `S` by `√2` (aperiodic and ergodic on an
   atomless standard probability space) and a proper positive-measure arc
   `A = Metric.closedBall 0 (1 / 8)` (`0 < μ A < 1`), all hypotheses of Theorems 1 and 2 (and
   their ergodic corollaries) hold jointly, so `Rec(S)` and `Rec(S, A)` are generic and nonempty.
2. `exists_nonrecurrent_skewExtension_witness`: on the two-sided Bernoulli shift `(ℤ → Bool)`
   with fair product measure and shift automorphism `S`, `S` is aperiodic, `Rec(S)` is generic and
   nonempty, and the direct product `prodHom S S` (`S × S`) is not recurrent
   (`prodHom S S ∉ Rec(S)`), proving `Rec(S) ≠ Set.univ`.

## Main declarations

- `Papers.«arxiv-2510.16006».exists_irrationalCircleRotation_recurrent_witnesses`: joint
  non-vacuity witness for Theorems 1 and 2 on `(UnitAddCircle, AddCircle.haarAddCircle)`.
- `Papers.«arxiv-2510.16006».exists_ergodic_irrationalCircleRotation_witnesses`: joint
  non-vacuity witness for the ergodic corollaries (`theorem_1_recurrent_generic_of_ergodic`,
  `theorem_2_recurrentOn_generic_of_ergodic`) on `(UnitAddCircle, AddCircle.haarAddCircle)`.
- `Papers.«arxiv-2510.16006».exists_nonrecurrent_skewExtension_witness`: separation witness
  showing `recurrentExtensions a s S ≠ Set.univ` for an aperiodic Bernoulli shift `S`.

## Source correspondence

`kr.tex` (`arXiv:2510.16006v1`):
- Section 1, Theorem 1 (`kr.tex:95, 103`) and Section 3, Theorem 2 (`kr.tex:190-192`):
  non-vacuity and proper-subset separation witnesses on standard probability spaces.
-/

public section

namespace Papers.arxiv_2510_16006

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal symmDiff Topology

section CircleWitness

private lemma nontrivial_unitAddCircle : Nontrivial UnitAddCircle := by
  refine ⟨0, ↑((1 : ℝ) / 2), fun h ↦ ?_⟩
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm) (by norm_num)

private lemma iterate_add_left_unitAddCircle (α : UnitAddCircle) (n : ℕ) (x : UnitAddCircle) :
    (α + ·)^[n] x = n • α + x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, succ_nsmul]
    abel

private lemma periodicPts_irrational_rotation_unitAddCircle :
    Function.periodicPts (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·) = ∅ := by
  ext x
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    mem_empty_iff_false, iff_false, not_exists, not_and]
  intro n hn hfix
  rw [iterate_add_left_unitAddCircle, add_eq_right, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    AddCircle.coe_eq_zero_iff] at hfix
  rcases hfix with ⟨k, hk⟩
  rw [zsmul_eq_mul, mul_one] at hk
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrat : Real.sqrt 2 = ((k : ℚ) / (n : ℚ) : ℚ) := by
    push_cast
    exact eq_div_of_mul_eq hn0 (by linarith)
  exact irrational_sqrt_two ⟨(k : ℚ) / (n : ℚ), hrat.symm⟩

/-- **Intended-domain non-vacuity witness**: on `(UnitAddCircle, AddCircle.haarAddCircle)` with
irrational rotation `S` by `√2` and a proper positive-measure arc `A = Metric.closedBall 0 (1 / 8)`,
all hypotheses of Theorems 1 and 2 hold jointly, so `Rec(S)` and `Rec(S, A)` are generic and
nonempty. -/
theorem exists_irrationalCircleRotation_recurrent_witnesses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : ℕ → MeasureAlgebra μ) (S : MeasureAlgebraAut μ) (s : Ω → Ω)
      (hs : MeasurePreserving s μ μ) (A : Set Ω),
      (∀ (B : Set Ω) (hB : MeasurableSet B),
        MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB)) ∧
      MeasureAlgebraAut.IsAperiodic S ∧
      MeasurableSet A ∧ DenseRange a ∧ 0 < μ A ∧ μ A < 1 ∧
      IsGeneric (recurrentExtensions a s S) ∧
      (recurrentExtensions a s S).Nonempty ∧
      IsGeneric (recurrentExtensionsOn a s S A) ∧
      (recurrentExtensionsOn a s S A).Nonempty := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hvol : (volume : Measure UnitAddCircle) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  let α : UnitAddCircle := (Real.sqrt 2 : ℝ)
  let s : UnitAddCircle → UnitAddCircle := (α + ·)
  let s_inv : UnitAddCircle → UnitAddCircle := (-α + ·)
  have hs : MeasurePreserving s μ μ := measurePreserving_add_left μ α
  have hs_inv : MeasurePreserving s_inv μ μ := measurePreserving_add_left μ (-α)
  have hss : s_inv ∘ s =ᵐ[μ] id := EventuallyEq.of_eq <| by ext x; simp [s, s_inv]
  have hs's : s ∘ s_inv =ᵐ[μ] id := EventuallyEq.of_eq <| by ext x; simp [s, s_inv]
  have hsap : MeasureTheory.IsAperiodic s μ :=
    MeasureTheory.IsAperiodic.of_periodicPts_eq_empty
      periodicPts_irrational_rotation_unitAddCircle
  let S : MeasureAlgebraAut μ :=
    MeasureAlgebraAut.ofMeasurePreserving s s_inv hs hs_inv hss hs's
  have hSap : MeasureAlgebraAut.IsAperiodic S :=
    (MeasureAlgebraAut.isAperiodic_ofMeasurePreserving_iff s s_inv hs hs_inv hss hs's).mpr hsap
  have hs_alg : ∀ (B : Set UnitAddCircle) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB) :=
    fun B hB ↦ (MeasureAlgebraAut.ofMeasurePreserving_apply s s_inv hs hs_inv hss hs's B hB).symm
  let a : ℕ → MeasureAlgebra μ := denseSeq (MeasureAlgebra μ)
  have ha : DenseRange a := denseRange_denseSeq (MeasureAlgebra μ)
  let A : Set UnitAddCircle := Metric.closedBall (0 : UnitAddCircle) (1 / 8)
  have hA : MeasurableSet A := measurableSet_closedBall
  have hA_vol : μ A = 1 / 4 := by
    rw [← hvol, AddCircle.volume_closedBall,
      show min (1 : ℝ) (2 * (1 / 8)) = (4 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hA_pos : 0 < μ A := by rw [hA_vol]; norm_num
  have hA_lt_one : μ A < 1 := by rw [hA_vol]; norm_num
  exact ⟨UnitAddCircle, inferInstance, inferInstance, nontrivial_unitAddCircle, μ, hprob,
    a, S, s, hs, A, hs_alg, hSap, hA, ha, hA_pos, hA_lt_one,
    theorem_1_recurrent_generic a hs hs_alg,
    theorem_1_recurrent_nonempty a hs hs_alg,
    theorem_2_recurrentOn_generic a hs hs_alg hA hA_pos,
    theorem_2_recurrentOn_nonempty a hs hs_alg hA hA_pos⟩

/-- **Intended-domain ergodic non-vacuity witness**: on `(UnitAddCircle, AddCircle.haarAddCircle)`
with irrational rotation `s` by `√2` and a proper positive-measure arc
`A = Metric.closedBall 0 (1 / 8)`, all hypotheses of the ergodic corollaries
(`theorem_1_recurrent_generic_of_ergodic` and `theorem_2_recurrentOn_generic_of_ergodic`) hold
jointly, including `NullSingletonClass μ` and `Ergodic s μ`. -/
theorem exists_ergodic_irrationalCircleRotation_witnesses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (a : ℕ → MeasureAlgebra μ) (S : MeasureAlgebraAut μ) (s : Ω → Ω)
      (A : Set Ω),
      ∃ (hs : Ergodic s μ),
        (∀ (B : Set Ω) (hB : MeasurableSet B),
          MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB)) ∧
        MeasurableSet A ∧ DenseRange a ∧ 0 < μ A ∧ μ A < 1 ∧
        IsGeneric (recurrentExtensions a s S) ∧
        IsGeneric (recurrentExtensionsOn a s S A) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hvol : (volume : Measure UnitAddCircle) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  let α : UnitAddCircle := (Real.sqrt 2 : ℝ)
  let s : UnitAddCircle → UnitAddCircle := (α + ·)
  let s_inv : UnitAddCircle → UnitAddCircle := (-α + ·)
  have hs_mp : MeasurePreserving s μ μ := measurePreserving_add_left μ α
  have hs_inv : MeasurePreserving s_inv μ μ := measurePreserving_add_left μ (-α)
  have hss : s_inv ∘ s =ᵐ[μ] id := EventuallyEq.of_eq <| by ext x; simp [s, s_inv]
  have hs's : s ∘ s_inv =ᵐ[μ] id := EventuallyEq.of_eq <| by ext x; simp [s, s_inv]
  have hsap : MeasureTheory.IsAperiodic s μ :=
    MeasureTheory.IsAperiodic.of_periodicPts_eq_empty
      periodicPts_irrational_rotation_unitAddCircle
  have hnull : NullSingletonClass μ := hsap.nullSingletonClass hs_mp
  have hord : addOrderOf α = 0 := by
    rw [addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, hnsmul⟩
    have hper : (0 : UnitAddCircle) ∈ Function.periodicPts s := by
      refine ⟨n, hn, ?_⟩
      change s^[n] 0 = 0
      rw [iterate_add_left_unitAddCircle, add_zero, hnsmul]
    rw [periodicPts_irrational_rotation_unitAddCircle] at hper
    exact hper
  have hs_erg : Ergodic s μ := by
    rw [← hvol]
    exact AddCircle.ergodic_add_left.mpr hord
  let S : MeasureAlgebraAut μ :=
    MeasureAlgebraAut.ofMeasurePreserving s s_inv hs_mp hs_inv hss hs's
  have hs_alg : ∀ (B : Set UnitAddCircle) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs_erg.measurable hB) = S (MeasureAlgebra.mk μ B hB) :=
    fun B hB ↦ (MeasureAlgebraAut.ofMeasurePreserving_apply s s_inv hs_mp hs_inv hss hs's B hB).symm
  let a : ℕ → MeasureAlgebra μ := denseSeq (MeasureAlgebra μ)
  have ha : DenseRange a := denseRange_denseSeq (MeasureAlgebra μ)
  let A : Set UnitAddCircle := Metric.closedBall (0 : UnitAddCircle) (1 / 8)
  have hA : MeasurableSet A := measurableSet_closedBall
  have hA_vol : μ A = 1 / 4 := by
    rw [← hvol, AddCircle.volume_closedBall,
      show min (1 : ℝ) (2 * (1 / 8)) = (4 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hA_pos : 0 < μ A := by rw [hA_vol]; norm_num
  have hA_lt_one : μ A < 1 := by rw [hA_vol]; norm_num
  exact ⟨UnitAddCircle, inferInstance, inferInstance, nontrivial_unitAddCircle, μ, hprob, hnull,
    a, S, s, A, hs_erg, hs_alg, hA, ha, hA_pos, hA_lt_one,
    theorem_1_recurrent_generic_of_ergodic a hs_erg hs_alg,
    theorem_2_recurrentOn_generic_of_ergodic a hs_erg hs_alg hA hA_pos⟩

end CircleWitness

section BernoulliSeparationWitness

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoinMeasure :=
  ⟨by
    simp only [fairCoinMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩

private lemma fairCoinMeasure_singleton (b : Bool) : fairCoinMeasure {b} = 1 / 2 := by
  cases b <;> simp [fairCoinMeasure]

private noncomputable def bernoulliShiftMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure)

private instance instIsProbabilityMeasureBernoulliShift :
    IsProbabilityMeasure bernoulliShiftMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure)))

private noncomputable def bernoulliShiftEquiv : (ℤ → Bool) ≃ᵐ (ℤ → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) (Equiv.addRight (1 : ℤ))

private lemma bernoulliShiftEquiv_symm_apply (ω : ℤ → Bool) (k : ℤ) :
    bernoulliShiftEquiv.symm ω k = ω (k + 1) := by
  simp [bernoulliShiftEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.addRight]

private lemma bernoulliShiftEquiv_symm_iterate_apply (n : ℕ) (ω : ℤ → Bool) (k : ℤ) :
    (bernoulliShiftEquiv.symm : (ℤ → Bool) → (ℤ → Bool))^[n] ω k = ω (k + n) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', bernoulliShiftEquiv_symm_apply, ih]
    congr 1
    push_cast
    ring

private lemma measurePreserving_bernoulliShift :
    MeasurePreserving bernoulliShiftEquiv bernoulliShiftMeasure bernoulliShiftMeasure :=
  ⟨bernoulliShiftEquiv.measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦ fairCoinMeasure) (Equiv.addRight (1 : ℤ))⟩

private lemma measurePreserving_bernoulliShift_symm :
    MeasurePreserving bernoulliShiftEquiv.symm bernoulliShiftMeasure bernoulliShiftMeasure :=
  measurePreserving_bernoulliShift.symm

private lemma bernoulli_coord_true_measure (i : ℤ) :
    bernoulliShiftMeasure {ω : ℤ → Bool | ω i = true} = 1 / 2 := by
  have hpi : {ω : ℤ → Bool | ω i = true} =
      Set.pi (({i} : Finset ℤ) : Set ℤ) (fun _ ↦ ({true} : Set Bool)) := by
    ext ω
    simp
  rw [hpi, bernoulliShiftMeasure,
    Measure.infinitePi_pi (fun _ : ℤ ↦ fairCoinMeasure) (fun _ _ ↦ measurableSet_singleton true)]
  simp [fairCoinMeasure_singleton]

private lemma bernoulli_two_coord_true_measure (i j : ℤ) (hij : i ≠ j) :
    bernoulliShiftMeasure {ω : ℤ → Bool | ω i = true ∧ ω j = true} = 1 / 4 := by
  classical
  let S : Finset ℤ := {i, j}
  have hpi : {ω : ℤ → Bool | ω i = true ∧ ω j = true} =
      Set.pi (S : Set ℤ) (fun _ ↦ ({true} : Set Bool)) := by
    ext ω
    simp [S]
  rw [hpi, bernoulliShiftMeasure,
    Measure.infinitePi_pi (fun _ : ℤ ↦ fairCoinMeasure) (fun _ _ ↦ measurableSet_singleton true),
    Finset.prod_pair hij]
  simp only [fairCoinMeasure_singleton, one_div]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma isAperiodic_bernoulliShift_symm :
    MeasureTheory.IsAperiodic (bernoulliShiftEquiv.symm : (ℤ → Bool) → (ℤ → Bool))
      bernoulliShiftMeasure := by
  classical
  refine ⟨measure_mono_null
    (t := ⋃ n : ℕ, ⋃ (_ : 1 ≤ n),
      {ω : ℤ → Bool |
        Function.IsPeriodicPt (bernoulliShiftEquiv.symm : (ℤ → Bool) → (ℤ → Bool)) n ω})
    (fun ω ⟨n, hn, hx⟩ ↦ mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, hx⟩⟩)
    (measure_iUnion_null fun n ↦ measure_iUnion_null fun hn1 ↦ ?_)⟩
  have hn : n ≠ 0 := by omega
  let P : Set (ℤ → Bool) :=
    {ω : ℤ → Bool |
      Function.IsPeriodicPt (bernoulliShiftEquiv.symm : (ℤ → Bool) → (ℤ → Bool)) n ω}
  have hper_mul : ∀ (ω : ℤ → Bool), ω ∈ P → ∀ k : ℕ, ω ((k : ℤ) * n) = ω 0 := by
    intro ω hω k
    induction k with
    | zero => simp
    | succ k ih =>
      have hfix : (bernoulliShiftEquiv.symm : (ℤ → Bool) → (ℤ → Bool))^[n] ω = ω := hω
      have hval := congrFun hfix ((k : ℤ) * n)
      rw [bernoulliShiftEquiv_symm_iterate_apply] at hval
      have hidx : ((k : ℤ) * n) + (n : ℤ) = (((k + 1 : ℕ) : ℤ) * n) := by push_cast; ring
      rw [hidx] at hval
      exact hval.trans ih
  have hbound : ∀ K : ℕ, bernoulliShiftMeasure P ≤ (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ K := by
    intro K
    let f : Fin K → ℤ := fun k ↦ (k.1 : ℤ) * n
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
      have h1 : (k₁.1 : ℤ) = (k₂.1 : ℤ) := mul_right_cancel₀ hn0 heq
      exact Fin.ext (by omega)
    let S : Finset ℤ := Finset.univ.image f
    have hcard : S.card = K := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    let Ctrue : Set (ℤ → Bool) := Set.pi (S : Set ℤ) (fun _ ↦ ({true} : Set Bool))
    let Cfalse : Set (ℤ → Bool) := Set.pi (S : Set ℤ) (fun _ ↦ ({false} : Set Bool))
    have hsub : P ⊆ Ctrue ∪ Cfalse := by
      intro ω hω
      cases h0 : ω 0
      · refine Or.inr ?_
        simp only [Cfalse, S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_pi,
          mem_range, mem_singleton_iff, forall_exists_index, forall_apply_eq_imp_iff]
        intro k
        rw [hper_mul ω hω k.1, h0]
      · refine Or.inl ?_
        simp only [Ctrue, S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_pi,
          mem_range, mem_singleton_iff, forall_exists_index, forall_apply_eq_imp_iff]
        intro k
        rw [hper_mul ω hω k.1, h0]
    have hmeas_b : ∀ b : Bool,
        bernoulliShiftMeasure (Set.pi (S : Set ℤ) (fun _ ↦ ({b} : Set Bool))) =
          (1 / 2 : ℝ≥0∞) ^ K := by
      intro b
      rw [bernoulliShiftMeasure,
        Measure.infinitePi_pi (fun _ : ℤ ↦ fairCoinMeasure) (fun _ _ ↦ measurableSet_singleton b)]
      simp [fairCoinMeasure_singleton, hcard]
    calc bernoulliShiftMeasure P
        ≤ bernoulliShiftMeasure (Ctrue ∪ Cfalse) := measure_mono hsub
      _ ≤ bernoulliShiftMeasure Ctrue + bernoulliShiftMeasure Cfalse := measure_union_le _ _
      _ = (1 / 2 : ℝ≥0∞) ^ K + (1 / 2 : ℝ≥0∞) ^ K := by
          rw [hmeas_b true, hmeas_b false]
      _ = (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ K := by ring
  have htend : Tendsto (fun K : ℕ ↦ (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ K) atTop (𝓝 0) := by
    have hlt : (1 / 2 : ℝ≥0∞) < 1 := by
      rw [one_div]
      exact ENNReal.inv_lt_one.mpr (by norm_num)
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  exact le_antisymm (ge_of_tendsto' htend hbound) zero_le

private lemma skewCocycle_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Ω → Ω) (Φ : MeasureAlgebraAut μ) (x : Ω) (n : ℕ) :
    MeasureAlgebraAut.skewCocycle s (fun _ ↦ Φ) x n = Φ ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MeasureAlgebraAut.skewCocycle_succ, ih, pow_succ']

/-- **Separation witness**: on the two-sided Bernoulli shift `(ℤ → Bool)` with fair product
measure and shift automorphism `S`, `S` is aperiodic, `Rec(S)` is generic and nonempty, and the
direct product `prodHom S S` (`S × S`) is not recurrent (`prodHom S S ∉ Rec(S)`), proving
`Rec(S) ≠ Set.univ`. -/
theorem exists_nonrecurrent_skewExtension_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : ℕ → MeasureAlgebra μ) (S : MeasureAlgebraAut μ) (s : Ω → Ω)
      (hs : MeasurePreserving s μ μ)
      (R : ↥(MeasureAlgebraAut.skewExtensions S)),
      (∀ (B : Set Ω) (hB : MeasurableSet B),
        MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB)) ∧
      MeasureAlgebraAut.IsAperiodic S ∧
      DenseRange a ∧
      IsGeneric (recurrentExtensions a s S) ∧
      (recurrentExtensions a s S).Nonempty ∧
      R ∉ recurrentExtensions a s S ∧
      recurrentExtensions a s S ≠ Set.univ := by
  let μ : Measure (ℤ → Bool) := bernoulliShiftMeasure
  have hprob : IsProbabilityMeasure μ := inferInstance
  let s : (ℤ → Bool) → (ℤ → Bool) := bernoulliShiftEquiv.symm
  let s_inv : (ℤ → Bool) → (ℤ → Bool) := bernoulliShiftEquiv
  have hs : MeasurePreserving s μ μ := measurePreserving_bernoulliShift_symm
  have hs_inv : MeasurePreserving s_inv μ μ := measurePreserving_bernoulliShift
  have hss : s_inv ∘ s =ᵐ[μ] id := EventuallyEq.of_eq <| funext fun ω ↦
    bernoulliShiftEquiv.apply_symm_apply ω
  have hs's : s ∘ s_inv =ᵐ[μ] id := EventuallyEq.of_eq <| funext fun ω ↦
    bernoulliShiftEquiv.symm_apply_apply ω
  let S : MeasureAlgebraAut μ :=
    MeasureAlgebraAut.ofMeasurePreserving s s_inv hs hs_inv hss hs's
  have hSap : MeasureAlgebraAut.IsAperiodic S :=
    (MeasureAlgebraAut.isAperiodic_ofMeasurePreserving_iff s s_inv hs hs_inv hss hs's).mpr
      isAperiodic_bernoulliShift_symm
  have hs_alg : ∀ (B : Set (ℤ → Bool)) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB) :=
    fun B hB ↦ (MeasureAlgebraAut.ofMeasurePreserving_apply s s_inv hs hs_inv hss hs's B hB).symm
  let E₀ : Set (ℤ → Bool) := {ω | ω 0 = true}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_eq_fun (measurable_pi_apply (0 : ℤ)) measurable_const
  let b₀ : MeasureAlgebra μ := MeasureAlgebra.mk μ E₀ hE₀_meas
  let a : ℕ → MeasureAlgebra μ := fun k ↦ Nat.rec b₀ (fun m _ ↦ denseSeq (MeasureAlgebra μ) m) k
  have ha : DenseRange a := by
    rw [denseRange_iff_closure_range]
    refine Subset.antisymm (subset_univ _) ?_
    rw [← (denseRange_denseSeq (MeasureAlgebra μ)).closure_eq]
    exact closure_mono fun y ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩
  let R : ↥(MeasureAlgebraAut.skewExtensions S) :=
    ⟨MeasureAlgebraAut.prodHom S S, MeasureAlgebraAut.prodHom_mem_skewExtensions S S⟩
  have hR_not_rec : R ∉ recurrentExtensions a s S := by
    intro hR
    rw [mem_recurrentExtensions_iff] at hR
    obtain ⟨n, hn, hpos⟩ := hR 1 Nat.one_pos 0
    have hcoc_ae : (fun x : ℤ → Bool ↦ extensionCocycle s R x n) =ᵐ[μ] fun _ ↦ S ^ n := by
      have hsp : MeasureAlgebraAut.skewProdAut S (fun _ : ℤ → Bool ↦ S) measurable_const =
          (R : MeasureAlgebraAut (μ.prod μ)) :=
        MeasureAlgebraAut.skewProdAut_const S S
      have hfib : fiberAut R =ᵐ[μ] fun _ : ℤ → Bool ↦ S :=
        MeasureAlgebraAut.ae_eq_of_skewProdAut_eq (S := S) (measurable_fiberAut R) measurable_const
          ((skewProdAut_fiberAut R).trans hsp.symm)
      filter_upwards [MeasureAlgebraAut.skewCocycle_congr_ae hs hfib n] with x hx
      rw [extensionCocycle_def, hx, skewCocycle_const]
    have hdist_ge : ∀ m : ℕ, 1 ≤ m → 1 ≤ MeasureAlgebraAut.halmosDist a (S ^ m) 1 := by
      intro m hm
      have hne0 : (0 : ℤ) ≠ (m : ℤ) := by omega
      have hpre_eq : s^[m] ⁻¹' E₀ = {ω : ℤ → Bool | ω m = true} := by
        ext ω
        simp only [E₀, mem_preimage, mem_ofPred_eq, s, bernoulliShiftEquiv_symm_iterate_apply,
          zero_add]
      have hsymm_eq : (s^[m] ⁻¹' E₀) ∆ E₀ =
          ({ω : ℤ → Bool | ω m = true} \ {ω | ω 0 = true}) ∪
            ({ω : ℤ → Bool | ω 0 = true} \ {ω | ω m = true}) := by
        rw [hpre_eq, symmDiff_def]
      have hmeas_E₀ : μ E₀ = 1 / 2 := bernoulli_coord_true_measure 0
      have hmeas_Em : μ {ω : ℤ → Bool | ω m = true} = 1 / 2 := bernoulli_coord_true_measure m
      have hmeas_inter : μ ({ω : ℤ → Bool | ω m = true} ∩ {ω | ω 0 = true}) = 1 / 4 := by
        have hinter : ({ω : ℤ → Bool | ω m = true} ∩ {ω | ω 0 = true}) =
            {ω : ℤ → Bool | ω 0 = true ∧ ω m = true} := by ext ω; simp [and_comm]
        rw [hinter]
        exact bernoulli_two_coord_true_measure 0 m hne0
      have h24 : (1 / 2 : ℝ≥0∞) = 1 / 4 + 1 / 4 := by
        rw [one_div, one_div, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      have h14 : (1 / 4 : ℝ≥0∞) ≠ ∞ := by norm_num
      have hdiff1 : μ ({ω : ℤ → Bool | ω m = true} \ {ω | ω 0 = true}) = 1 / 4 := by
        have hsum : μ ({ω : ℤ → Bool | ω m = true} \ {ω | ω 0 = true}) +
            μ ({ω : ℤ → Bool | ω m = true} ∩ {ω | ω 0 = true}) =
            μ {ω : ℤ → Bool | ω m = true} :=
          measure_sdiff_add_inter _ hE₀_meas
        rw [hmeas_inter, hmeas_Em, h24] at hsum
        exact (ENNReal.add_left_inj h14).mp hsum
      have hdiff2 : μ ({ω : ℤ → Bool | ω 0 = true} \ {ω | ω m = true}) = 1 / 4 := by
        have hmeas_m : MeasurableSet {ω : ℤ → Bool | ω m = true} :=
          measurableSet_eq_fun (measurable_pi_apply (m : ℤ)) measurable_const
        have hsum : μ ({ω : ℤ → Bool | ω 0 = true} \ {ω | ω m = true}) +
            μ ({ω : ℤ → Bool | ω 0 = true} ∩ {ω | ω m = true}) =
            μ {ω : ℤ → Bool | ω 0 = true} :=
          measure_sdiff_add_inter _ hmeas_m
        rw [inter_comm, hmeas_inter] at hsum
        change μ ({ω : ℤ → Bool | ω 0 = true} \ {ω | ω m = true}) + 1 / 4 = μ E₀ at hsum
        rw [hmeas_E₀, h24] at hsum
        exact (ENNReal.add_left_inj h14).mp hsum
      have hdisj_diff : Disjoint
          ({ω : ℤ → Bool | ω m = true} \ {ω | ω 0 = true})
          ({ω : ℤ → Bool | ω 0 = true} \ {ω | ω m = true}) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact h1.2 h2.1
      have hsymm_meas : μ ((s^[m] ⁻¹' E₀) ∆ E₀) = 1 / 2 := by
        rw [hsymm_eq, measure_union hdisj_diff (hE₀_meas.diff
          (measurableSet_eq_fun (measurable_pi_apply (m : ℤ)) measurable_const)), hdiff1, hdiff2,
          ← h24]
      have hpow_apply : ∀ (k : ℕ) (E : Set (ℤ → Bool)) (hE : MeasurableSet E),
          (S ^ k) (MeasureAlgebra.mk μ E hE) =
            MeasureAlgebra.mk μ (s^[k] ⁻¹' E) ((hs.iterate k).measurable hE) := by
        intro k
        induction k with
        | zero => intro E hE; rfl
        | succ k ih =>
          intro E hE
          rw [pow_succ', MeasureAlgebraAut.mul_apply, ← hs_alg E hE,
            ih (s ⁻¹' E) (hs.measurable hE)]
          simp only [Function.iterate_succ', Set.preimage_comp]
      have hfwd : dist ((S ^ m) b₀) b₀ = 1 / 2 := by
        dsimp only [b₀]
        rw [hpow_apply m E₀ hE₀_meas, MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff,
          MeasureAlgebra.measure_mk, hsymm_meas]
        norm_num
      have hinv : dist ((S ^ m)⁻¹ b₀) b₀ = 1 / 2 := by
        rw [← (S ^ m).dist_apply, MeasureAlgebraAut.apply_inv_apply, dist_comm, hfwd]
      have h0 := MeasureAlgebraAut.halmosDist_term_le a (S ^ m) 1 0
      change (1 / 2 : ℝ) ^ 0 *
        (dist ((S ^ m) b₀) ((1 : MeasureAlgebraAut μ) b₀) +
          dist ((S ^ m)⁻¹ b₀) ((1 : MeasureAlgebraAut μ)⁻¹ b₀)) ≤ _ at h0
      simp only [pow_zero, one_mul, MeasureAlgebraAut.one_apply, inv_one, hfwd, hinv] at h0
      linarith
    have hnull : μ (recurrenceFiberSet a s 1 n R Set.univ) = 0 := by
      rw [← nonpos_iff_eq_zero]
      have hsub_ae : recurrenceFiberSet a s 1 n R Set.univ ≤ᵐ[μ] (∅ : Set (ℤ → Bool)) := by
        filter_upwards [hcoc_ae] with x hx hmem
        simp only [mem_recurrenceFiberSet_iff, mem_univ, true_and, Nat.cast_one, div_one,
          hx] at hmem
        linarith [hdist_ge n hn]
      exact (measure_mono_ae hsub_ae).trans (by simp)
    exact hpos.ne' hnull
  have hne_univ : recurrentExtensions a s S ≠ Set.univ := fun huniv ↦
    hR_not_rec (huniv.symm ▸ mem_univ R)
  have hnontriv : Nontrivial (ℤ → Bool) :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩
  exact ⟨ℤ → Bool, inferInstance, inferInstance, hnontriv, μ, hprob, a, S, s, hs, R,
    hs_alg, hSap, ha, theorem_1_recurrent_generic a hs hs_alg,
    theorem_1_recurrent_nonempty a hs hs_alg, hR_not_rec, hne_univ⟩

end BernoulliSeparationWitness

end Papers.arxiv_2510_16006

end
