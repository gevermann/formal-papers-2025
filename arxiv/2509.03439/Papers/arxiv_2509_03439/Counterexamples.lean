module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03439.Basic
public import Papers.arxiv_2509_03439.MartingaleAnalysis

import all Papers.arxiv_2509_03439.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Standing Non-Vacuity Witnesses and Counterexamples to Literal Section 5–6 Claims

This module provides:
1. Remark bridges for Definition 2.3 (`\label{def:2.3}`), confirming that the Euclidean norm
   `‖z‖`, orthogonal projection seminorms `‖S.starProjection z‖`, and linear marginals
   `|⟪z, v⟫|` are Euclidean functions.
2. `standing_nonvacuity_witness`: an explicit nontrivial (`n = 2, d = 2`) independent Rademacher
   simple random tensor witnessing `IsClassSAlpha`, `IsSimpleRandomTensor`,
   `IsEuclideanFunction`, positive probability of `goodEvent`, nonvanishing `effectiveMatrix`, and
   the quadratic martingale decomposition `lem_5_2_quadratic_decomposition` simultaneously.
3. Three faithful, standard-Lean-axioms Case-2 refutations of the irreparably false literal
   statements in Sections 5 and 6 of `arXiv:2509.03439v2`:
   * `thm_5_3_literal_false` (`\label{thm:5.3}`, `main.tex:358-367`),
   * `prop_5_4_literal_false` (`\label{prop:5.4}`, `main.tex:404-409`),
   * `thm_6_1_literal_false` and `thm_6_1_literal_conjunction_false` (`\label{thm:6.1}`,
     `main.tex:465-471`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator unitInterval

namespace Papers.arxiv_2509_03439

/-! ### Remark Bridges for Definition 2.3 and Shared Helpers -/

/-- The standard Euclidean norm `z ↦ ‖z‖` is a Euclidean function via the identity map
(`def:2.3` remark, `main.tex:155-157`). -/
theorem norm_isEuclideanFunctionOf (n d : ℕ) :
    IsEuclideanFunctionOf
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d → Fin n)))
      (fun z ↦ ‖z‖) :=
  fun _ ↦ rfl

/-- The standard Euclidean norm `z ↦ ‖z‖` satisfies `IsEuclideanFunction` (`def:2.3` remark). -/
theorem norm_isEuclideanFunction (n d : ℕ) :
    IsEuclideanFunction (fun z : EuclideanSpace ℝ (Fin d → Fin n) ↦ ‖z‖) :=
  (norm_isEuclideanFunctionOf n d).isEuclideanFunction

/-- For any subspace `S` of `EuclideanSpace ℝ (Fin d → Fin n)`, the orthogonal projection
seminorm `z ↦ ‖S.starProjection z‖` is a Euclidean function (`def:2.3` remark,
`main.tex:155-157`). -/
theorem proj_isEuclideanFunction {n d : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d → Fin n))) :
    IsEuclideanFunction (fun z ↦ ‖S.starProjection z‖) :=
  IsEuclideanFunctionOf.isEuclideanFunction (A := S.starProjection) fun _ ↦ rfl

/-- Any linear marginal `z ↦ |⟪z, v⟫|` is a Euclidean function (`def:2.3` remark,
`main.tex:155-157`). -/
theorem abs_inner_isEuclideanFunction {n d : ℕ} (v : EuclideanSpace ℝ (Fin d → Fin n)) :
    IsEuclideanFunction (fun z ↦ |inner ℝ z v|) := by
  refine IsEuclideanFunctionOf.isEuclideanFunction
    (A := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d → Fin n)) v) ?_
  intro z; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, Real.norm_eq_abs]

private lemma norm_id_euclideanSpace_eq_one {n d : ℕ} (hn : 1 ≤ n) :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d → Fin n))‖ = 1 := by
  refine le_antisymm ContinuousLinearMap.norm_id_le ?_
  let e : EuclideanSpace ℝ (Fin d → Fin n) := EuclideanSpace.single (fun _ ↦ ⟨0, hn⟩) (1 : ℝ)
  have he : ‖e‖ = 1 := by rw [PiLp.norm_single, norm_one]
  simpa [he] using (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d → Fin n))).le_opNorm e

private lemma id_euclideanSpace_ne_zero {n d : ℕ} (hn : 1 ≤ n) :
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d → Fin n)) ≠ 0 := by
  intro h; have hnorm := norm_id_euclideanSpace_eq_one (n := n) (d := d) hn
  rw [h, norm_zero] at hnorm; norm_num at hnorm

private lemma integral_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma memOrliczPsi_of_ae_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α C : ℝ} (hα : 0 < α) (hC : 0 < C) {X : Ω → ℝ}
    (hle : ∀ᵐ ω ∂μ, |X ω| ≤ C) :
    MemOrliczPsi α X μ ∧ psiOrliczNorm α X μ ≤ C / (Real.log 2) ^ (1 / α) := by
  have hmono : eOrliczPsiNorm α X μ ≤ eOrliczPsiNorm α (fun _ ↦ C) μ :=
    eOrliczPsiNorm_mono_ae hα (hle.mono fun ω hω ↦ by rw [abs_of_pos hC]; exact hω)
  have hconst : eOrliczPsiNorm α (fun _ ↦ C) μ =
      ENNReal.ofReal (C / (Real.log 2) ^ (1 / α)) := by
    rw [eOrliczPsiNorm_const hα C μ, abs_of_pos hC]
  have hbound := hmono.trans_eq hconst
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg hC.le (Real.rpow_nonneg (Real.log_pos one_lt_two).le _)) hbound⟩

private lemma pi_pi_indep_coord {d n : ℕ} (ν : Fin d → Fin n → Measure ℝ)
    [∀ k i, IsProbabilityMeasure (ν k i)] (k : Fin d) :
    iIndepFun (fun (i : Fin n) (ω : Fin d → Fin n → ℝ) ↦ (WithLp.toLp 2 (ω k)) i)
      (Measure.pi fun k ↦ Measure.pi (ν k)) := by
  let μ := Measure.pi fun k ↦ Measure.pi (ν k)
  have hmp : MeasurePreserving (fun ω : Fin d → Fin n → ℝ ↦ ω k) μ (Measure.pi (ν k)) :=
    measurePreserving_eval (fun k ↦ Measure.pi (ν k)) k
  have hind_k : iIndepFun (fun (i : Fin n) (v : Fin n → ℝ) ↦ v i) (Measure.pi (ν k)) :=
    iIndepFun_pi (μ := ν k) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω : Fin d → Fin n → ℝ ↦ ω k i) ⁻¹' sets i) =
      (fun ω : Fin d → Fin n → ℝ ↦ ω k) ⁻¹'
        (⋂ i ∈ S, (fun v : Fin n → ℝ ↦ v i) ⁻¹' sets i) := by ext ω; simp
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun v : Fin n → ℝ ↦ v i) ⁻¹' sets i) :=
    MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
  have hterm : ∀ i ∈ S,
      μ ((fun ω : Fin d → Fin n → ℝ ↦ ω k i) ⁻¹' sets i) =
        Measure.pi (ν k) ((fun v : Fin n → ℝ ↦ v i) ⁻¹' sets i) := fun i hi ↦
    hmp.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet
  change μ (⋂ i ∈ S, (fun ω : Fin d → Fin n → ℝ ↦ ω k i) ⁻¹' sets i) =
    ∏ i ∈ S, μ ((fun ω : Fin d → Fin n → ℝ ↦ ω k i) ⁻¹' sets i)
  rw [hpre, hmp.measure_preimage hmeas_inter.nullMeasurableSet,
    hind_k.measure_inter_preimage_eq_mul S hsets]
  exact (Finset.prod_congr rfl hterm).symm

private lemma pi_pi_measurePreserving_coord {d n : ℕ} (ν : Fin d → Fin n → Measure ℝ)
    [∀ k i, IsProbabilityMeasure (ν k i)] (k : Fin d) (i : Fin n) :
    MeasurePreserving (fun ω : Fin d → Fin n → ℝ ↦ ω k i)
      (Measure.pi fun k ↦ Measure.pi (ν k)) (ν k i) :=
  (measurePreserving_eval (ν k) i).comp (measurePreserving_eval (fun k ↦ Measure.pi (ν k)) k)

private lemma isSimpleRandomTensor_pi_pi {n d : ℕ} (ν : Fin d → Fin n → Measure ℝ)
    [∀ k i, IsProbabilityMeasure (ν k i)] {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hmean : ∀ k i, ∫ y, y ∂ν k i = 0) (hsq : ∀ k i, ∫ y, y ^ 2 ∂ν k i = 1)
    (hbd : ∀ k i, ∀ᵐ y ∂ν k i, |y| ≤ C) :
    IsSimpleRandomTensor (Measure.pi fun k ↦ Measure.pi (ν k)) n d α
      (C / (Real.log 2) ^ (1 / α)) (fun k ω ↦ WithLp.toLp 2 (ω k)) := by
  let μ := Measure.pi fun k ↦ Measure.pi (ν k)
  let x : Fin d → (Fin d → Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun k ω ↦ WithLp.toLp 2 (ω k)
  have hmp := pi_pi_measurePreserving_coord ν
  have horlicz : ∀ k i,
      MemOrliczPsi α (fun ω ↦ x k ω i) μ ∧
        psiOrliczNorm α (fun ω ↦ x k ω i) μ ≤ C / (Real.log 2) ^ (1 / α) := fun k i ↦
    memOrliczPsi_of_ae_le_const hα hC ((hmp k i).quasiMeasurePreserving.ae (hbd k i))
  exact
    { indep_vec :=
        (iIndepFun_pi (μ := fun k ↦ Measure.pi (ν k)) (X := fun _ ↦ id)
          fun _ ↦ aemeasurable_id).comp
          (fun _ (v : Fin n → ℝ) ↦ WithLp.toLp 2 v)
          fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
      indep_coord := pi_pi_indep_coord ν
      measurable_vec := fun k ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp (measurable_pi_apply k)
      integral_eq_zero := fun k i ↦
        (integral_measurePreserving (hmp k i) measurable_id).trans (hmean k i)
      integral_sq_eq_one := fun k i ↦
        (integral_measurePreserving (hmp k i) (measurable_id.pow_const 2)).trans (hsq k i)
      memOrliczPsi := fun k i ↦ (horlicz k i).1
      psiOrliczNorm_le := fun k i ↦ (horlicz k i).2 }

/-! ### 1. Standing Non-Vacuity Witness (`n = 2, d = 2`) -/

/-- Unconditional non-degenerate standing non-vacuity witness (`n = 2, d = 2`) on the product
Rademacher space `Fin 2 → Fin 2 → ℝ`, showing `IsClassSAlpha`, `IsSimpleRandomTensor`,
`IsEuclideanFunction`, `0 < μ.real (goodEvent 2 x)`, nonvanishing `effectiveMatrix`, and
`lem_5_2_quadratic_decomposition` simultaneously. -/
theorem standing_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (x : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2 → Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 → Fin 2))
      (f : EuclideanSpace ℝ (Fin 2 → Fin 2) → ℝ),
      (∀ k i, IsClassSAlpha 1 (fun ω ↦ x k ω i) μ) ∧
      IsSimpleRandomTensor μ 2 2 1 (1 / Real.log 2) x ∧
      IsEuclideanFunctionOf A f ∧ IsEuclideanFunction f ∧ A ≠ 0 ∧
      0 < μ.real (goodEvent 2 x) ∧
      (∀ k : Fin 2, ∃ ω : Ω, effectiveMatrix μ A x k ω ≠ 0) ∧
      (∀ (k : Fin 2) (hmeas : ∀ j, Measurable (x j)),
        tensorMartingaleDiff μ x hmeas (fun ω ↦ f (simpleRandomTensor x ω) ^ 2) k =ᵐ[μ]
          fun ω ↦ ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω)
              (fun i ω' ↦ x k ω' i) ω -
            ∫ ω', ProbabilityTheory.quadForm (effectiveMatrix μ A x k ω)
              (fun i ω'' ↦ x k ω'' i) ω' ∂μ) := by
  let ν : Fin 2 → Fin 2 → Measure ℝ := fun _ _ ↦ TauCeti.Probability.rademacherMeasure
  let Ω := Fin 2 → Fin 2 → ℝ
  let μ : Measure Ω := Measure.pi fun k ↦ Measure.pi (ν k)
  let x : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ WithLp.toLp 2 (ω k)
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2 → Fin 2))
  let f : EuclideanSpace ℝ (Fin 2 → Fin 2) → ℝ := fun z ↦ ‖z‖
  have hnt : Nontrivial Ω := ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; norm_num at h0⟩⟩
  have hbd_rad : ∀ᵐ y ∂TauCeti.Probability.rademacherMeasure, |y| ≤ (1 : ℝ) :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id).mono fun y hy ↦ by rcases hy with rfl | rfl <;> norm_num
  have hx : IsSimpleRandomTensor μ 2 2 1 (1 / Real.log 2) x := by
    simpa only [div_one, Real.rpow_one] using isSimpleRandomTensor_pi_pi ν zero_lt_one
      zero_lt_one (fun _ _ ↦ TauCeti.Probability.integral_id_rademacherMeasure)
      (fun _ _ ↦ TauCeti.Probability.integral_pow_rademacherMeasure 2) (fun _ _ ↦ hbd_rad)
  let ω₀ : Ω := fun _ _ ↦ 1
  have hnorm_x_ω₀ : ∀ j : Fin 2, ‖x j ω₀‖ = Real.sqrt 2 := fun j ↦ by
    have hsq : ‖x j ω₀‖ ^ 2 = 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [x, ω₀]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hω₀_mem : ω₀ ∈ goodEvent 2 x := by
    rw [mem_goodEvent_iff]; intro k
    have herase : Finset.univ.erase k = {1 - k} := by fin_cases k <;> decide
    rw [herase, Finset.prod_singleton, hnorm_x_ω₀ (1 - k), Nat.cast_ofNat,
      show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    linarith [Real.sqrt_nonneg 2]
  have hgood_pos : 0 < μ.real (goodEvent 2 x) := by
    have hbox : ({ω₀} : Set Ω) = Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ {(1 : ℝ)} := by
      ext ω; exact ⟨fun h k _ i _ ↦ Set.mem_singleton_iff.mpr (by rw [Set.mem_singleton_iff.mp h]),
        fun h ↦ Set.mem_singleton_iff.mpr (funext fun k ↦ funext fun i ↦ h k trivial i trivial)⟩
    have hpos : 0 < μ.real {ω₀} := by
      rw [measureReal_def, hbox, Measure.pi_pi]
      simp only [Measure.pi_pi, ν, TauCeti.Probability.rademacherMeasure_singleton,
        or_true, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat]
      norm_num
    exact hpos.trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr hω₀_mem) (measure_ne_top μ _))
  have heff_ne : ∀ k : Fin 2, effectiveMatrix μ A x k ω₀ ≠ 0 := fun k h0 ↦ by
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hu_norm : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
    have hq_zero : ProbabilityTheory.QuadraticConc.quadFormVec (effectiveMatrix μ A x k ω₀) u =
        0 := by rw [h0, ProbabilityTheory.QuadraticConc.quadFormVec_zero_matrix]
    have hq_int := quadFormVec_effectiveMatrix_eq_integral (μ := μ) zero_lt_one hx A k ω₀ u
    have hval : ∫ ω', ‖A (simpleTensorSlice x k u ω₀ ω')‖ ^ 2 ∂μ = 2 := by
      have hint_eq : (fun ω' ↦ ‖A (simpleTensorSlice x k u ω₀ ω')‖ ^ 2) =
          fun ω' ↦ if k = 0 then ‖x 1 ω'‖ ^ 2 else (2 : ℝ) := by
        ext ω'; change ‖simpleTensorSlice x k u ω₀ ω'‖ ^ 2 = _
        rw [norm_sq_simpleTensorSlice, Fin.prod_univ_two]
        fin_cases k <;> simp [hu_norm, hnorm_x_ω₀, Real.sq_sqrt zero_le_two]
      rw [hint_eq]; fin_cases k
      · change ∫ ω', ‖x 1 ω'‖ ^ 2 ∂μ = 2; simp_rw [EuclideanSpace.real_norm_sq_eq]
        rw [integral_finsetSum Finset.univ fun i _ ↦ by
          simpa using ((hx.memOrliczPsi 1 i).memLp zero_lt_one
            (hx.measurable_coord 1 i).aestronglyMeasurable 2).integrable_sq]
        simp [hx.integral_sq_eq_one]
      · change ∫ _ω', (2 : ℝ) ∂μ = 2; simp
    linarith
  refine ⟨Ω, inferInstance, hnt, μ, inferInstance, x, A, f,
    fun k i ↦ ⟨le_rfl, hx.memOrliczPsi k i⟩, hx, norm_isEuclideanFunctionOf 2 2,
    norm_isEuclideanFunction 2 2, id_euclideanSpace_ne_zero (n := 2) (d := 2) (by omega),
    hgood_pos, fun k ↦ ⟨ω₀, heff_ne k⟩, fun k _ ↦ ?_⟩
  simpa using lem_5_2_quadratic_decomposition zero_lt_one hx (norm_isEuclideanFunctionOf 2 2) k

/-! ### 2. Literal Refutation of Theorem 5.3 (`thm:5.3`, `main.tex:358-367`) -/

private lemma factorial_le_pow_self : ∀ m : ℕ, (m.factorial : ℝ) ≤ (m : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hpow : (m : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by norm_cast; omega) m
    exact mul_le_mul_of_nonneg_left ((factorial_le_pow_self m).trans hpow) (Nat.cast_nonneg (m + 1))

private lemma two_mul_le_two_pow : ∀ d : ℕ, 3 ≤ d → 2 * d ≤ 2 ^ d
  | 3, _ => by norm_num
  | d + 4, _ => by
    have ih := two_mul_le_two_pow (d + 3) (by omega)
    calc 2 * (d + 4) = 2 * (d + 3) + 2 := by ring
      _ ≤ 2 ^ (d + 3) + 2 ^ (d + 3) := Nat.add_le_add ih (by linarith)
      _ = 2 ^ (d + 4) := by ring
  | 0, hd | 1, hd | 2, hd => absurd hd (by omega)

private lemma one_sub_inv_pow_ge_one_eighth {d : ℕ} (hd : 2 ≤ d) :
    (1 / 8 : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ d := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1d_pos : 0 < 1 - 1 / (d : ℝ) := by rw [sub_pos, div_lt_one hd_pos]; linarith
  have hexp1 : Real.exp 1 ≤ 11 / 4 := by
    have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 4) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  have hexp2 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    linarith [pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 2,
      show ((11 / 4 : ℝ) ^ 2 : ℝ) < 8 by norm_num]
  have hinv_le : (1 + 1 / ((d : ℝ) - 1)) ^ d ≤ 8 := by
    calc (1 + 1 / ((d : ℝ) - 1)) ^ d
        ≤ (Real.exp (1 / ((d : ℝ) - 1))) ^ d := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (1 / ((d : ℝ) - 1))]) d
      _ = Real.exp ((d : ℝ) * (1 / ((d : ℝ) - 1))) := (Real.exp_nat_mul _ d).symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by rw [mul_one_div, div_le_iff₀ hd_sub_pos]; linarith)
      _ ≤ 8 := hexp2.le
  have hinv_eq : (1 - 1 / (d : ℝ))⁻¹ = 1 + 1 / ((d : ℝ) - 1) := by
    field_simp [hd_pos.ne', hd_sub_pos.ne']; ring
  have hinv_pow : ((1 - 1 / (d : ℝ)) ^ d)⁻¹ ≤ 8 := by rw [← inv_pow, hinv_eq]; exact hinv_le
  have hpos_inv : 0 < ((1 - 1 / (d : ℝ)) ^ d)⁻¹ := inv_pos.mpr (pow_pos h1d_pos d)
  rw [one_div]; simpa only [inv_inv] using inv_anti₀ hpos_inv hinv_pow

private lemma prod_one_sub_ge_one_sub_sum {m : ℕ} (a : ℕ → ℝ)
    (ha0 : ∀ i < m, 0 ≤ a i) (ha1 : ∀ i < m, a i ≤ 1) :
    1 - ∑ i ∈ Finset.range m, a i ≤ ∏ i ∈ Finset.range m, (1 - a i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 := mul_le_mul_of_nonneg_right
      (ih (fun i hi ↦ ha0 i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ ha1 i (Nat.lt_succ_of_lt hi)))
      (sub_nonneg.mpr (ha1 m (Nat.lt_succ_self m)))
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range m, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    nlinarith [mul_nonneg hsum_nn (ha0 m (Nat.lt_succ_self m))]

private lemma binomial_choose_lower_bound {m d : ℕ} (hm : 4 ≤ m) (hd : 8 * m ^ 2 ≤ d) :
    1 / (16 * (m.factorial : ℝ)) ≤
      (d.choose m : ℝ) * (1 / (d : ℝ)) ^ m * (1 - 1 / (d : ℝ)) ^ (d - m) := by
  have hm_le_sq : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
  have hm_le_d : m ≤ d := hm_le_sq.trans ((Nat.le_mul_of_pos_left (m ^ 2) (by decide)).trans hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1d_ge : 0 ≤ 1 - 1 / (d : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) hd_pos.le)
  have htail_pow : (1 / 8 : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ (d - m) :=
    (one_sub_inv_pow_ge_one_eighth (by omega)).trans
      (pow_le_pow_of_le_one h1d_ge (sub_le_self _ (by positivity)) (Nat.sub_le d m))
  have hdesc : (d.choose m : ℝ) * (m.factorial : ℝ) = ∏ i ∈ Finset.range m, ((d : ℝ) - i) := by
    have hcast : (d.choose m : ℝ) * (m.factorial : ℝ) = (d.descFactorial m : ℝ) := by
      exact_mod_cast (mul_comm m.factorial (d.choose m) ▸
        (Nat.descFactorial_eq_factorial_mul_choose d m).symm)
    rw [hcast, Nat.descFactorial_eq_prod_range]; push_cast
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hm_le_d)]
  have hmfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hprod_div : (d.choose m : ℝ) * (1 / (d : ℝ)) ^ m =
      (∏ i ∈ Finset.range m, (1 - (i : ℝ) / (d : ℝ))) / (m.factorial : ℝ) := by
    have hpow : (1 / (d : ℝ)) ^ m = ∏ _i ∈ Finset.range m, (1 / (d : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [eq_div_iff hmfac.ne', mul_right_comm, hdesc, hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [sub_mul, mul_one_div_cancel hd_pos.ne', mul_one_div]
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (d : ℝ)) := by
    have hbern := prod_one_sub_ge_one_sub_sum (m := m) (fun i ↦ (i : ℝ) / (d : ℝ))
      (fun _ _ ↦ by positivity)
      (fun i hi ↦ div_le_one_of_le₀ (by exact_mod_cast hi.le.trans hm_le_d) hd_pos.le)
    have hsum_le : ∑ i ∈ Finset.range m, (i : ℝ) / (d : ℝ) ≤ 1 / 2 := by
      calc ∑ i ∈ Finset.range m, (i : ℝ) / (d : ℝ)
          ≤ ∑ _i ∈ Finset.range m, (m : ℝ) / (d : ℝ) := Finset.sum_le_sum fun i hi ↦
            div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) hd_pos.le
        _ = (m : ℝ) ^ 2 / (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hd_pos]
            linarith [show (8 : ℝ) * (m : ℝ) ^ 2 ≤ (d : ℝ) by exact_mod_cast hd]
    linarith
  have hmain_ge : 1 / (2 * (m.factorial : ℝ)) ≤ (d.choose m : ℝ) * (1 / (d : ℝ)) ^ m := by
    rw [hprod_div, show 1 / (2 * (m.factorial : ℝ)) = (1 / 2) / (m.factorial : ℝ) by ring]
    exact div_le_div_of_nonneg_right hprod_ge hmfac.le
  calc 1 / (16 * (m.factorial : ℝ)) = (1 / (2 * (m.factorial : ℝ))) * (1 / 8) := by ring
    _ ≤ ((d.choose m : ℝ) * (1 / (d : ℝ)) ^ m) * (1 - 1 / (d : ℝ)) ^ (d - m) :=
        mul_le_mul hmain_ge htail_pow (by norm_num) (by positivity)

private lemma exp_neg_sq_fourth_lt_inv_factorial {m : ℕ} (hm : 250 ≤ m) :
    2 * Real.exp (-((m : ℝ) - 2) ^ 2 / 4) < 1 / (32 * (m.factorial : ℝ)) := by
  have hm_real : (250 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one]
  have h64 : (64 : ℝ) < Real.exp 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) hexp1 5,
      show (64 : ℝ) < (5 / 2 : ℝ) ^ 5 by norm_num]
  let y : ℝ := ((m : ℝ) - 2) / 10
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hm_le_exp : (m : ℝ) ≤ Real.exp y :=
    (show (m : ℝ) ≤ y ^ 2 / 2 by dsimp [y]; nlinarith).trans
      (by linarith [Real.quadratic_le_exp_of_nonneg hy0])
  have hm_fac_exp : (m.factorial : ℝ) ≤ Real.exp ((m : ℝ) * y) :=
    (factorial_le_pow_self m).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_exp m).trans_eq (Real.exp_nat_mul y m).symm)
  have hbound : 64 * (m.factorial : ℝ) < Real.exp (((m : ℝ) - 2) ^ 2 / 4) := by
    have h1 := mul_lt_mul_of_pos_right h64 (by positivity : (0 : ℝ) < (m.factorial : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hm_fac_exp (Real.exp_nonneg 5)
    have h3 : Real.exp 5 * Real.exp ((m : ℝ) * y) ≤ Real.exp (((m : ℝ) - 2) ^ 2 / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [y]; nlinarith)
    linarith
  rw [one_div, show -((m : ℝ) - 2) ^ 2 / 4 = -(((m : ℝ) - 2) ^ 2 / 4) by ring, Real.exp_neg,
    mul_inv_lt_iff₀ (Real.exp_pos _), lt_inv_mul_iff₀ (by positivity : (0 : ℝ) < 32 * m.factorial)]
  linarith

private lemma pi_bernoulli_card_true_prob {d m : ℕ} (p : unitInterval) :
    (Measure.pi fun _ : Fin d ↦ Ber(true, false, p)).real
      {ω : Fin d → Bool | (Finset.univ.filter fun k : Fin d ↦ ω k = true).card = m} =
      (d.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (d - m) := by
  let ν : Measure Bool := Ber(true, false, p)
  let μ : Measure (Fin d → Bool) := Measure.pi fun _ : Fin d ↦ ν
  let E : Set (Fin d → Bool) :=
    {ω | (Finset.univ.filter fun k : Fin d ↦ ω k = true).card = m}
  let cyl : Finset (Fin d) → Set (Fin d → Bool) := fun S ↦
    Set.univ.pi fun k ↦ if k ∈ S then {(true : Bool)} else {(false : Bool)}
  have hE_eq : E = ⋃ S ∈ (Finset.univ : Finset (Fin d)).powersetCard m, cyl S := by
    ext ω; constructor
    · intro hcard
      refine Set.mem_iUnion₂.mpr ⟨Finset.univ.filter (fun k : Fin d ↦ ω k = true),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, fun k _ ↦ ?_⟩
      by_cases hk : ω k = true <;> simp [hk]
    · intro h; obtain ⟨S, hS, hmem⟩ := Set.mem_iUnion₂.mp h
      change (Finset.univ.filter fun k : Fin d ↦ ω k = true).card = m
      rw [← (Finset.mem_powersetCard.mp hS).2]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hk := hmem k trivial; by_cases hm : k ∈ S <;> simp_all
  have hcyl_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin d)).powersetCard m : Set _)
      cyl := fun S₁ _ S₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; apply hne; ext k
    have hk1 := h1 k trivial; have hk2 := h2 k trivial
    by_cases hm1 : k ∈ S₁ <;> by_cases hm2 : k ∈ S₂ <;> simp_all
  have hν_true : ν {true} = (unitInterval.toNNReal p : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl
      fun h ↦ Bool.noConfusion h
  have hν_false : ν {false} = (unitInterval.toNNReal (σ p) : ℝ≥0∞) :=
    bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _)
      (fun h ↦ Bool.noConfusion h) rfl
  have hcyl_val : ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
      μ (cyl S) = (unitInterval.toNNReal p : ℝ≥0∞) ^ m *
        (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ (d - m) := fun S hS ↦ by
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    have hcomp_card : (Finset.univ \ S).card = d - m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    have hp1 : (∏ k ∈ S, ν (if k ∈ S then {(true : Bool)} else {(false : Bool)})) =
        (unitInterval.toNNReal p : ℝ≥0∞) ^ m := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ (unitInterval.toNNReal p : ℝ≥0∞))
          fun k (hk : k ∈ S) ↦ by simp [hk, hν_true],
        Finset.prod_const, hScard]
    have hp2 : (∏ k ∈ Finset.univ \ S, ν (if k ∈ S then {(true : Bool)} else {(false : Bool)})) =
        (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ (d - m) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ (unitInterval.toNNReal (σ p) : ℝ≥0∞))
          fun k (hk : k ∈ Finset.univ \ S) ↦ by simp [(Finset.mem_sdiff.mp hk).2, hν_false],
        Finset.prod_const, hcomp_card]
    rw [show μ (cyl S) = ∏ k : Fin d, ν (if k ∈ S then {(true : Bool)} else {(false : Bool)}) from
      Measure.pi_pi _ _,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d)) (fun k ↦ k ∈ S),
      show Finset.univ.filter (fun k : Fin d ↦ k ∈ S) = S by ext k; simp,
      show Finset.univ.filter (fun k : Fin d ↦ ¬ k ∈ S) = Finset.univ \ S by ext k; simp, hp1, hp2]
  have hE_meas : μ E = (d.choose m : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) ^ m *
      (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ (d - m) := by
    rw [hE_eq, measure_biUnion_finset hcyl_disj fun _ _ ↦
        MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_singleton _,
      Finset.sum_congr rfl hcyl_val, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  change μ.real E = _
  rw [measureReal_def, hE_meas, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

private noncomputable def bernoulliDiffFiltration (d : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin d → Bool)) :=
  { seq := fun r ↦ ⨆ (j : Fin d) (_ : (j : ℕ) < r),
      MeasurableSpace.comap (fun ω : Fin d → Bool ↦ ω j) inferInstance
    mono' := fun _ _ hkl ↦ iSup_mono fun _ ↦ iSup_le fun hjk ↦
      le_iSup_of_le (lt_of_lt_of_le hjk hkl) le_rfl
    le' := fun _ ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le }

private noncomputable def bernoulliDiff (d : ℕ) (k : Fin d) (ω : Fin d → Bool) : ℝ :=
  (if ω k then (1 : ℝ) else 0) - 1 / (d : ℝ)

private lemma bernoulliDiff_hypotheses {d : ℕ} (hd8 : 8 ≤ d) (p : unitInterval)
    (hp : (p : ℝ) = 1 / (d : ℝ)) :
    let μ := Measure.pi fun _ : Fin d ↦ Ber(true, false, p)
    let ℱ := bernoulliDiffFiltration d
    let Δ := bernoulliDiff d
    let K := 2 / Real.log (2 * (d : ℝ))
    0 < K ∧
    (∀ k : Fin d, Measurable[ℱ ((k : ℕ) + 1)] (Δ k) ∧ μ[Δ k | ℱ (k : ℕ)] =ᵐ[μ] 0) ∧
    (∀ k : Fin d, MemOrliczPsi 1 (Δ k) μ ∧ psiOrliczNorm 1 (Δ k) μ ≤ K) ∧
    (∀ᵐ ω ∂μ, ∑ k : Fin d, μ[(fun ω' ↦ Δ k ω' ^ 2) | ℱ (k : ℕ)] ω ≤ 1) ∧
    (∀ k : Fin d, ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂μ,
      μ[(Set.indicator {ω' | u < |Δ k ω'|} (1 : (Fin d → Bool) → ℝ)) | ℱ (k : ℕ)] ω ≤
        2 * Real.exp (-(u / K) ^ (1 : ℝ))) := by
  have hd_r8 : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd8
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have h1d_nonneg : 0 ≤ 1 / (d : ℝ) := by positivity
  have h1d_le1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hd_pos.le
  let ν : Measure Bool := Ber(true, false, p)
  let Ω := Fin d → Bool
  let μ : Measure Ω := Measure.pi fun _ : Fin d ↦ ν
  let ℱ := bernoulliDiffFiltration d
  let g₂ : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else 0) - 1 / (d : ℝ)
  let Δ := bernoulliDiff d
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by linarith)
  let K : ℝ := 2 / Real.log (2 * (d : ℝ))
  have hK_pos : 0 < K := div_pos zero_lt_two hlog2d_pos
  have hind_pi : iIndepFun (fun (j : Fin d) (ω : Ω) ↦ ω j) μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hind_k (k : Fin d) :
      Indep (MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance) (ℱ (k : ℕ)) μ :=
    indep_of_indep_of_le_left
      (indep_biSup_compl (fun j ↦ (measurable_pi_apply j).comap_le)
        hind_pi.iIndep {j : Fin d | (j : ℕ) < (k : ℕ)}).symm
      (le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance) k
        (lt_irrefl (k : ℕ)))
  have hcond_eval (k : Fin d) (g : Bool → ℝ) :
      μ[fun ω ↦ g (ω k) | ℱ (k : ℕ)] =ᵐ[μ] fun _ ↦ (1 / (d : ℝ)) * g true +
        (1 - 1 / (d : ℝ)) * g false := by
    have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance]
        (fun ω ↦ g (ω k)) :=
      ((Measurable.of_discrete (f := g)).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce := condExp_indep_eq (measurable_pi_apply k).comap_le (ℱ.le (k : ℕ)) hsm (hind_k k)
    have hint_eq := integral_measurePreserving (measurePreserving_eval (fun _ : Fin d ↦ ν) k)
      (g := g) Measurable.of_discrete
    have hber : ∫ b : Bool, g b ∂ν = (1 / (d : ℝ)) * g true + (1 - 1 / (d : ℝ)) * g false := by
      rw [show ν = Ber(true, false, p) from rfl, integral_bernoulliMeasure]; simp [hp]
    filter_upwards [hce] with ω hω
    change μ[fun ω' ↦ g (ω' k) | ℱ (k : ℕ)] ω = _
    rw [hω, show μ[fun ω' ↦ g (ω' k)] = ∫ ω', g (ω' k) ∂μ from rfl, hint_eq, hber]
  have hlog_le_d : Real.log (2 * (d : ℝ)) ≤ (d : ℝ) * Real.log 2 :=
    (Real.log_le_log (by positivity)
      (by exact_mod_cast two_mul_le_two_pow d (by omega))).trans_eq (Real.log_pow 2 d)
  have hmart : ∀ k : Fin d, Measurable[ℱ ((k : ℕ) + 1)] (Δ k) ∧ μ[Δ k | ℱ (k : ℕ)] =ᵐ[μ] 0 :=
    fun k ↦ ⟨(Measurable.of_discrete (f := g₂)).comp (Measurable.of_comap_le (le_iSup₂
      (f := fun j _ ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance) k
      (Nat.lt_succ_self (k : ℕ)))), (hcond_eval k g₂).mono fun ω hω ↦ by
        change μ[fun ω' ↦ g₂ (ω' k) | ℱ (k : ℕ)] ω = 0
        rw [hω]; simp only [g₂, ↓reduceIte, Bool.false_eq_true]; ring⟩
  have horlicz : ∀ k : Fin d, MemOrliczPsi 1 (Δ k) μ ∧ psiOrliczNorm 1 (Δ k) μ ≤ K := by
    intro k
    let Knn : ℝ≥0 := ⟨K, hK_pos.le⟩
    have hKnn : 0 < Knn := NNReal.coe_pos.mp hK_pos
    have hΔm : AEStronglyMeasurable (Δ k) μ :=
      ((Measurable.of_discrete (f := g₂)).comp (measurable_pi_apply k)).aestronglyMeasurable
    have hint_exp : ∫ ω, Real.exp (|Δ k ω| / K) ∂μ ≤ 2 := by
      have hint_eq := integral_measurePreserving
        (measurePreserving_eval (fun _ : Fin d ↦ ν) k)
        (g := fun b : Bool ↦ Real.exp (|g₂ b| / K)) Measurable.of_discrete
      change ∫ ω, Real.exp (|Δ k ω| / K) ∂μ = ∫ b : Bool, Real.exp (|g₂ b| / K) ∂ν at hint_eq
      rw [hint_eq, show ν = Ber(true, false, p) from rfl, integral_bernoulliMeasure]
      simp only [smul_eq_mul, hp, g₂, ↓reduceIte, Bool.false_eq_true]
      have htrue_exp : Real.exp (|1 - 1 / (d : ℝ)| / K) ≤ Real.sqrt (2 * (d : ℝ)) := by
        have htrue_abs : |1 - 1 / (d : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr h1d_le1)]; linarith
        have harg : |1 - 1 / (d : ℝ)| / K ≤ Real.log (2 * (d : ℝ)) / 2 := by
          dsimp [K]; rw [div_div_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_left hlog2d_pos.le htrue_abs) zero_le_two
        exact (Real.exp_le_exp.mpr harg).trans_eq (by
          rw [div_eq_mul_one_div, Real.exp_mul, Real.exp_log (by positivity), Real.sqrt_eq_rpow])
      have hfalse_exp : Real.exp (|(0 : ℝ) - 1 / (d : ℝ)| / K) ≤ 3 / 2 := by
        have harg : |(0 : ℝ) - 1 / (d : ℝ)| / K ≤ Real.log 2 / 2 := by
          rw [zero_sub, abs_neg, abs_of_nonneg h1d_nonneg]
          dsimp [K]; rw [div_div_eq_mul_div, div_le_div_iff₀ zero_lt_two zero_lt_two]
          linarith [(mul_le_mul_of_nonneg_left hlog_le_d h1d_nonneg).trans_eq
            (by rw [one_div, inv_mul_cancel_left₀ hd_pos.ne'] :
              1 / (d : ℝ) * ((d : ℝ) * Real.log 2) = Real.log 2)]
        exact (Real.exp_le_exp.mpr harg).trans
          ((by rw [Real.sqrt_le_left (by norm_num)]; norm_num : Real.sqrt 2 ≤ 3 / 2).trans_eq'
            (by rw [div_eq_mul_one_div, Real.exp_mul, Real.exp_log zero_lt_two,
              Real.sqrt_eq_rpow]))
      have hterm1 : (1 / (d : ℝ)) * Real.exp (|1 - 1 / (d : ℝ)| / K) ≤ 1 / 2 := by
        calc (1 / (d : ℝ)) * Real.exp (|1 - 1 / (d : ℝ)| / K)
            ≤ (1 / (d : ℝ)) * Real.sqrt (2 * (d : ℝ)) :=
              mul_le_mul_of_nonneg_left htrue_exp h1d_nonneg
          _ = Real.sqrt (2 / (d : ℝ)) := by
              rw [← Real.sqrt_sq h1d_nonneg, ← Real.sqrt_mul (sq_nonneg _), div_pow, one_pow, sq,
                div_mul_eq_mul_div, one_mul, mul_div_mul_right _ _ hd_pos.ne']
          _ ≤ Real.sqrt (2 / 8) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two (by norm_num) hd_r8)
          _ = 1 / 2 := by rw [show (2 / 8 : ℝ) =
            (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hterm2 : (1 - 1 / (d : ℝ)) * Real.exp (|(0 : ℝ) - 1 / (d : ℝ)| / K) ≤ 3 / 2 :=
        (mul_le_mul (sub_le_self _ h1d_nonneg) hfalse_exp (Real.exp_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      linarith
    have hint_int : Integrable (fun ω ↦ Real.exp ((|Δ k ω| / (Knn : ℝ)) ^ (1 : ℝ))) μ := by
      have hmeas : Measurable (fun ω ↦ Real.exp ((|Δ k ω| / (Knn : ℝ)) ^ (1 : ℝ))) := by
        simp only [Real.rpow_one]
        exact (((Measurable.of_discrete (f := fun b : Bool ↦ |g₂ b|)).comp
          (measurable_pi_apply k)).div_const _).exp
      refine (integrable_const (Real.exp (1 / K))).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      simp only [Real.rpow_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hK_pos.le)
      dsimp [Δ, bernoulliDiff]
      cases ω k <;> simp only [↓reduceIte, Bool.false_eq_true]
      · rw [zero_sub, abs_neg, abs_of_nonneg h1d_nonneg]; exact h1d_le1
      · rw [abs_of_nonneg (sub_nonneg.mpr h1d_le1)]; linarith
    have he_le : eOrliczPsiNorm 1 (Δ k) μ ≤ (Knn : ℝ≥0∞) := by
      rw [eOrliczPsiNorm_le_iff_integral_exp_le_two zero_lt_one hΔm hKnn]
      exact ⟨hint_int, by simp only [Real.rpow_one]; exact hint_exp⟩
    exact ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he_le,
      ENNReal.toReal_le_of_le_ofReal hK_pos.le (he_le.trans_eq ENNReal.ofReal_coe_nnreal.symm)⟩
  have hvar : ∀ᵐ ω ∂μ, ∑ k : Fin d, μ[(fun ω' ↦ Δ k ω' ^ 2) | ℱ (k : ℕ)] ω ≤ 1 := by
    have hpt : ∀ k : Fin d, ∀ᵐ ω ∂μ,
        μ[(fun ω' ↦ Δ k ω' ^ 2) | ℱ (k : ℕ)] ω ≤ 1 / (d : ℝ) := fun k ↦ by
      filter_upwards [hcond_eval k (fun b ↦ g₂ b ^ 2)] with ω hω
      change μ[fun ω' ↦ g₂ (ω' k) ^ 2 | ℱ (k : ℕ)] ω ≤ 1 / (d : ℝ)
      rw [hω]; simp only [g₂, ↓reduceIte, Bool.false_eq_true]
      rw [show (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ 2 +
        (1 - 1 / (d : ℝ)) * (0 - 1 / (d : ℝ)) ^ 2 = (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) by ring]
      exact mul_le_of_le_one_right h1d_nonneg (sub_le_self _ h1d_nonneg)
    filter_upwards [ae_all_iff.mpr hpt] with ω hω
    exact (Finset.sum_le_sum fun k _ ↦ hω k).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hd_pos.ne'])
  have htail : ∀ k : Fin d, ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂μ,
      μ[(Set.indicator {ω' | u < |Δ k ω'|} (1 : Ω → ℝ)) | ℱ (k : ℕ)] ω ≤
        2 * Real.exp (-(u / K) ^ (1 : ℝ)) := by
    intro k u hu
    let g₃ : Bool → ℝ := fun b ↦ if u < |g₂ b| then (1 : ℝ) else 0
    have hind_eq : Set.indicator {ω' | u < |Δ k ω'|} (1 : Ω → ℝ) = fun ω' ↦ g₃ (ω' k) := by
      ext ω'; simp [Set.indicator, g₃, Δ, bernoulliDiff, g₂]
    rw [hind_eq]
    filter_upwards [hcond_eval k g₃] with ω hω
    rw [hω, Real.rpow_one]
    have ht_le : g₃ true ≤ 1 := by dsimp [g₃]; split_ifs <;> norm_num
    have hf_le : g₃ false ≤ 1 := by dsimp [g₃]; split_ifs <;> norm_num
    have hf0 : 1 / (d : ℝ) ≤ u → g₃ false = 0 := fun hud ↦ ite_eq_right_iff.mpr fun h ↦ by
      simp only [g₂, Bool.false_eq_true, ↓reduceIte] at h
      rw [zero_sub, abs_neg, abs_of_nonneg h1d_nonneg] at h; linarith
    by_cases hu1 : 1 ≤ u
    · have ht0 : g₃ true = 0 := ite_eq_right_iff.mpr fun h ↦ by
        simp only [g₂, ↓reduceIte] at h
        rw [abs_of_nonneg (sub_nonneg.mpr h1d_le1)] at h; linarith
      rw [ht0, hf0 (h1d_le1.trans hu1)]; norm_num; positivity
    · push Not at hu1
      by_cases hud : 1 / (d : ℝ) ≤ u
      · have hsum_le : (1 / (d : ℝ)) * g₃ true + (1 - 1 / (d : ℝ)) * g₃ false ≤ 1 / (d : ℝ) := by
          rw [hf0 hud, mul_zero, add_zero]; exact mul_le_of_le_one_right h1d_nonneg ht_le
        have h1 : u / K ≤ Real.log (2 * (d : ℝ)) / 2 := by
          dsimp [K]; rw [div_div_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_left hlog2d_pos.le hu1.le) zero_le_two
        have hexp_ge : 1 / Real.sqrt (2 * (d : ℝ)) ≤ Real.exp (-(u / K)) := by
          rw [one_div, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), ← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by linarith)
        have hsqrt_cmp : 1 / (d : ℝ) ≤ 2 * (1 / Real.sqrt (2 * (d : ℝ))) := by
          have hsq : Real.sqrt (2 * (d : ℝ)) ≤ 2 * (d : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]
            exact (le_mul_of_one_le_right (by positivity)
              (by linarith : (1 : ℝ) ≤ 2 * (d : ℝ))).trans_eq (sq _).symm
          rw [mul_one_div, div_le_div_iff₀ hd_pos (Real.sqrt_pos.mpr (by positivity))]; linarith
        linarith
      · push Not at hud
        have hle1 : (1 / (d : ℝ)) * g₃ true + (1 - 1 / (d : ℝ)) * g₃ false ≤ 1 :=
          (add_le_add (mul_le_mul_of_nonneg_left ht_le h1d_nonneg)
            (mul_le_mul_of_nonneg_left hf_le (sub_nonneg.mpr h1d_le1))).trans_eq (by ring)
        have h1 : u / K ≤ Real.log 2 := by
          dsimp [K]; rw [div_div_eq_mul_div]
          calc u * Real.log (2 * (d : ℝ)) / 2
              ≤ (1 / (d : ℝ)) * ((d : ℝ) * Real.log 2) / 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hud.le hlog_le_d hlog2d_pos.le h1d_nonneg) zero_le_two
            _ = Real.log 2 / 2 := by rw [one_div, inv_mul_cancel_left₀ hd_pos.ne']
            _ ≤ Real.log 2 := by linarith [Real.log_pos one_lt_two]
        have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(u / K)) := by
          calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
                rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
            _ ≤ Real.exp (-(u / K)) := Real.exp_le_exp.mpr (by linarith)
        linarith
  exact ⟨hK_pos, hmart, horlicz, hvar, htail⟩

/-- **Literal refutation of Theorem 5.3 (`thm:5.3`, `main.tex:358-367`)**: for every claimed
universal constant `c > 0`, choosing `β = 1`, `V = 1`, `K = 2 / log(2 d)`, and i.i.d. centered
`Bernoulli(1/d)` martingale differences `Δ_k` on `Ω = Fin d → Bool` satisfies every hypothesis
of `thm:5.3` (adaptedness, martingale-difference property, `‖Δ_k‖_{ψ_1} ≤ K`, conditional
variance sum `≤ 1`, and conditional tail bound `≤ 2 exp(-(u/K)^β)` a.s.) while violating the
literal concentration bound at `t = m - 2` for large `m, d`. -/
theorem thm_5_3_literal_false :
    ∀ c : ℝ, 0 < c →
      ∃ (d : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ mΩ) (Δ : Fin d → Ω → ℝ)
        (V K β : ℝ),
        0 < V ∧ 0 < K ∧ 0 < β ∧ β ≤ 1 ∧
        (∀ k : Fin d, Measurable[ℱ ((k : ℕ) + 1)] (Δ k) ∧ μ[Δ k | ℱ (k : ℕ)] =ᵐ[μ] 0) ∧
        (∀ k : Fin d, MemOrliczPsi β (Δ k) μ ∧ psiOrliczNorm β (Δ k) μ ≤ K) ∧
        (∀ᵐ ω ∂μ, ∑ k : Fin d, μ[(fun ω' ↦ Δ k ω' ^ 2) | ℱ (k : ℕ)] ω ≤ V) ∧
        (∀ k : Fin d, ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂μ,
          μ[(Set.indicator {ω' | u < |Δ k ω'|} (1 : Ω → ℝ)) | ℱ (k : ℕ)] ω ≤
            2 * Real.exp (-(u / K) ^ β)) ∧
        ∃ t : ℝ, 0 < t ∧
          2 * Real.exp (-t ^ 2 / (4 * V)) + 2 * (d : ℝ) * Real.exp (-c * (t / K) ^ β) <
            μ.real {ω | t < |∑ k : Fin d, Δ k ω|} := by
  intro c hc
  let m : ℕ := max 250 (Nat.ceil (4 / c) + 2)
  have hm250 : 250 ≤ m := le_max_left _ _
  have hcm : 4 / c ≤ (m : ℝ) - 2 := by
    have hceil : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil _
    have hm_real : (Nat.ceil (4 / c) : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast le_max_right 250 _
    linarith
  let d : ℕ := max (8 * m ^ 2) (16 * m.factorial + 1)
  have hd_sq : 8 * m ^ 2 ≤ d := le_max_left _ _
  have hd_fac : 16 * m.factorial < d :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right (8 * m ^ 2) (16 * m.factorial + 1))
  have hd8 : 8 ≤ d := le_trans (Nat.mul_le_mul_left 8 (one_le_pow₀ (by omega))) hd_sq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let p : unitInterval := ⟨1 / (d : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) hd_pos.le⟩
  let μ : Measure (Fin d → Bool) := Measure.pi fun _ : Fin d ↦ Ber(true, false, p)
  let ℱ := bernoulliDiffFiltration d
  let Δ := bernoulliDiff d
  let K : ℝ := 2 / Real.log (2 * (d : ℝ))
  obtain ⟨hK_pos, hmart, horlicz, hvar, htail⟩ := bernoulliDiff_hypotheses hd8 p rfl
  refine ⟨d, Fin d → Bool, inferInstance, μ, inferInstance, ℱ, Δ, 1, K, 1,
    zero_lt_one, hK_pos, zero_lt_one, le_rfl, hmart, horlicz, hvar, htail, ?_⟩
  let t : ℝ := (m : ℝ) - 2
  have ht_pos : 0 < t := by
    have : (250 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm250
    dsimp [t]; linarith
  refine ⟨t, ht_pos, ?_⟩
  have hgauss_lt : 2 * Real.exp (-t ^ 2 / (4 * 1)) < 1 / (32 * (m.factorial : ℝ)) := by
    simpa only [mul_one, t] using exp_neg_sq_fourth_lt_inv_factorial hm250
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) :=
    Real.log_pos (by linarith [show (8 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd8])
  have htail_lt : 2 * (d : ℝ) * Real.exp (-c * (t / K) ^ (1 : ℝ)) <
      1 / (32 * (m.factorial : ℝ)) := by
    rw [Real.rpow_one]
    have h4 : 4 ≤ c * t := by
      have := mul_le_mul_of_nonneg_left hcm hc.le; rwa [mul_div_cancel₀ _ hc.ne'] at this
    have hexp_le : Real.exp (-c * (t / K)) ≤ 1 / (4 * (d : ℝ) ^ 2) := by
      have h1 : -c * (t / K) = -(c * t / 2) * Real.log (2 * (d : ℝ)) := by
        dsimp [K]; rw [div_div_eq_mul_div]; ring
      calc Real.exp (-c * (t / K))
          ≤ Real.exp (-2 * Real.log (2 * (d : ℝ))) := Real.exp_le_exp.mpr
            (by rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith) hlog2d_pos.le)
        _ = ((2 * (d : ℝ)) ^ 2)⁻¹ := by
            rw [show -2 * Real.log (2 * (d : ℝ)) = -((2 : ℕ) * Real.log (2 * (d : ℝ))) by norm_num,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
        _ = 1 / (4 * (d : ℝ) ^ 2) := by rw [one_div]; ring
    have h2d_le : 2 * (d : ℝ) * Real.exp (-c * (t / K)) ≤ 1 / (2 * (d : ℝ)) :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by
        rw [mul_one_div, show 4 * (d : ℝ) ^ 2 = (2 * (d : ℝ)) * (2 * (d : ℝ)) by ring,
          div_mul_cancel_left₀ (by positivity), one_div])
    exact h2d_le.trans_lt (div_lt_div_of_pos_left zero_lt_one (by positivity)
      (by linarith [show 16 * (m.factorial : ℝ) < (d : ℝ) by exact_mod_cast hd_fac]))
  let E : Set (Fin d → Bool) := {ω | (Finset.univ.filter fun k : Fin d ↦ ω k = true).card = m}
  have hE_real : 1 / (16 * (m.factorial : ℝ)) ≤ μ.real E := by
    have hprob := pi_bernoulli_card_true_prob (d := d) (m := m) p
    change μ.real E = (d.choose m : ℝ) * (1 / (d : ℝ)) ^ m * (1 - 1 / (d : ℝ)) ^ (d - m) at hprob
    rw [hprob]; exact binomial_choose_lower_bound (by omega) hd_sq
  have hE_sub : E ⊆ {ω | t < |∑ k : Fin d, Δ k ω|} := by
    intro ω hω
    have hcard : (Finset.univ.filter fun k : Fin d ↦ ω k = true).card = m := hω
    have hsum : ∑ k : Fin d, Δ k ω = (m : ℝ) - 1 := by
      have h1 : (∑ k : Fin d, if ω k = true then (1 : ℝ) else 0) = (m : ℝ) := by
        rw [Finset.sum_boole, ← hcard]
      calc ∑ k : Fin d, Δ k ω
          = (∑ k : Fin d, if ω k = true then (1 : ℝ) else 0) - ∑ _k : Fin d, 1 / (d : ℝ) := by
            simp only [Δ, bernoulliDiff, Finset.sum_sub_distrib]
        _ = (m : ℝ) - (d : ℝ) * (1 / (d : ℝ)) := by
            rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (m : ℝ) - 1 := by rw [mul_one_div_cancel hd_pos.ne']
    change t < |∑ k : Fin d, Δ k ω|
    rw [hsum, abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) - 1)]; dsimp [t]; linarith
  have hprob_ge : 1 / (16 * (m.factorial : ℝ)) ≤ μ.real {ω | t < |∑ k : Fin d, Δ k ω|} :=
    hE_real.trans (measureReal_mono hE_sub (measure_ne_top μ _))
  linarith [show 1 / (32 * (m.factorial : ℝ)) + 1 / (32 * (m.factorial : ℝ)) =
    1 / (16 * (m.factorial : ℝ)) by ring]

/-! ### 3. Literal Refutation of Proposition 5.4 (`prop:5.4`, `main.tex:404-409`) -/

private noncomputable def threePointMeasure (a p₁ p₀ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₁ • Measure.dirac (-a) +
    ENNReal.ofReal p₀ • Measure.dirac 0 +
    ENNReal.ofReal p₁ • Measure.dirac a

private lemma isProbabilityMeasure_threePointMeasure {a p₁ p₀ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀) (hsum : 2 * p₁ + p₀ = 1) :
    IsProbabilityMeasure (threePointMeasure a p₁ p₀) := by
  refine ⟨?_⟩
  simp only [threePointMeasure, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show p₁ + p₀ + p₁ = 1 by linarith, ENNReal.ofReal_one]

private lemma integral_threePointMeasure {a p₁ p₀ : ℝ} (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀)
    (g : ℝ → ℝ) :
    ∫ y, g y ∂threePointMeasure a p₁ p₀ = p₁ * g (-a) + p₀ * g 0 + p₁ * g a := by
  have hint (c x : ℝ) : Integrable g (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [threePointMeasure, integral_add_measure ((hint p₁ (-a)).add_measure (hint p₀ 0)) (hint p₁ a),
    integral_add_measure (hint p₁ (-a)) (hint p₀ 0)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₀,
    integral_dirac, smul_eq_mul]

private lemma ae_mem_threePointMeasure (a p₁ p₀ : ℝ) :
    ∀ᵐ y ∂threePointMeasure a p₁ p₀, y = -a ∨ y = 0 ∨ y = a := by
  rw [ae_iff]
  have hmeas : MeasurableSet {y : ℝ | ¬ (y = -a ∨ y = 0 ∨ y = a)} := by
    convert (((measurableSet_singleton (-a)).union (measurableSet_singleton 0)).union
      (measurableSet_singleton a)).compl using 1; ext y; simp; tauto
  rw [threePointMeasure, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, _root_.smul_apply, Measure.dirac_apply' _ hmeas,
    Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
  simp

private lemma threePointMeasure_singleton_pos {a p₁ p₀ : ℝ} (ha : 0 < a) :
    threePointMeasure a p₁ p₀ {-a} = ENNReal.ofReal p₁ ∧
      threePointMeasure a p₁ p₀ {0} = ENNReal.ofReal p₀ ∧
      threePointMeasure a p₁ p₀ {a} = ENNReal.ofReal p₁ := by
  have hna0 : -a ≠ 0 := by linarith
  have hnaa : -a ≠ a := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp [threePointMeasure, _root_.add_apply, _root_.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), hna0, ha.ne', hnaa, hna0.symm, ha.ne'.symm,
    hnaa.symm]

/-- **Literal refutation of Proposition 5.4 (`prop:5.4`, `main.tex:404-409`)**: for all
`α ∈ [1, 2]` and `C₀ > 1`, there exist `K > 0`, `n = 1`, `d = 3`, a simple random tensor `x` of
class `S_α` with `‖x‖_{ψ_α} ≤ K`, `f(z) = ‖z‖` (`A = id`, `‖A‖ = 1`), mode `k = 1`, and a
positive-probability measurable event `S ⊆ goodEvent C₀ x` on which
`‖A‖^2 * C₀^2 * n^{d-1} < ‖effectiveMatrix μ A x k ω‖` pointwise. -/
theorem prop_5_4_literal_false :
    ∀ {α C₀ : ℝ}, 1 ≤ α → α ≤ 2 → 1 < C₀ →
      ∃ (K : ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ)
        (x : Fin 3 → Ω → EuclideanSpace ℝ (Fin 1))
        (A : EuclideanSpace ℝ (Fin 3 → Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3 → Fin 1))
        (f : EuclideanSpace ℝ (Fin 3 → Fin 1) → ℝ) (k : Fin 3) (S : Set Ω),
        0 < K ∧ IsSimpleRandomTensor μ 1 3 α K x ∧
        IsEuclideanFunctionOf A f ∧ IsEuclideanFunction f ∧ A ≠ 0 ∧ ‖A‖ = 1 ∧
        (∀ z w, |f z - f w| ≤ 1 * ‖z - w‖) ∧
        MeasurableSet S ∧ S ⊆ goodEvent C₀ x ∧ 0 < μ.real S ∧
        ∀ ω ∈ S, ‖A‖ ^ 2 * C₀ ^ 2 * ((1 : ℕ) : ℝ) ^ (3 - 1) <
          ‖effectiveMatrix μ A x k ω‖ := by
  intro α C₀ hα1 _hα2 hC₀
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  let M : ℝ := 2 * C₀
  have hM2 : 2 < M := by dsimp [M]; linarith
  have hM_pos : 0 < M := zero_lt_two.trans hM2
  let p₁ : ℝ := 1 / (2 * M ^ 2)
  let p₀ : ℝ := 1 - 1 / M ^ 2
  have hp₁_pos : 0 < p₁ := by dsimp [p₁]; positivity
  have hp₀_pos : 0 < p₀ := by
    dsimp [p₀]
    have hM2_gt4 : 4 < M ^ 2 :=
      (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ pow_lt_pow_left₀ hM2 zero_le_two two_ne_zero
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  let ν₀ : Measure ℝ := threePointMeasure M p₁ p₀
  have _instProb_ν₀ : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_threePointMeasure hp₁_pos.le hp₀_pos.le (by dsimp [p₁, p₀]; ring)
  let ν : Fin 3 → Fin 1 → Measure ℝ := fun _ _ ↦ ν₀
  let Ω := Fin 3 → Fin 1 → ℝ
  let μ : Measure Ω := Measure.pi fun k ↦ Measure.pi (ν k)
  let x : Fin 3 → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ WithLp.toLp 2 (ω k)
  let K : ℝ := M / (Real.log 2) ^ (1 / α)
  have hK_pos : 0 < K := div_pos hM_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  have hbd_ν₀ : ∀ᵐ y ∂ν₀, |y| ≤ M := (ae_mem_threePointMeasure M p₁ p₀).mono fun y hy ↦ by
    rcases hy with rfl | rfl | rfl <;> simp [abs_of_pos hM_pos, hM_pos.le]
  have hx : IsSimpleRandomTensor μ 1 3 α K x :=
    isSimpleRandomTensor_pi_pi ν hα0 hM_pos
      (fun _ _ ↦ by rw [integral_threePointMeasure hp₁_pos.le hp₀_pos.le]; ring)
      (fun _ _ ↦ by
        rw [integral_threePointMeasure hp₁_pos.le hp₀_pos.le]; dsimp [p₁]
        calc (1 / (2 * M ^ 2)) * (-M) ^ 2 + p₀ * 0 ^ 2 + (1 / (2 * M ^ 2)) * M ^ 2
            = M ^ 2 / M ^ 2 := by ring
          _ = 1 := div_self (pow_ne_zero 2 hM_pos.ne'))
      (fun _ _ ↦ hbd_ν₀)
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3 → Fin 1))
  let f : EuclideanSpace ℝ (Fin 3 → Fin 1) → ℝ := fun z ↦ ‖z‖
  have hA_norm : ‖A‖ = 1 := norm_id_euclideanSpace_eq_one (n := 1) (d := 3) le_rfl
  have hLip : ∀ z w, |f z - f w| ≤ 1 * ‖z - w‖ := fun z w ↦ by
    simpa only [one_mul] using abs_norm_sub_norm_le z w
  let ω₀ : Ω := fun k _ ↦ if k = 0 then -M else 0
  let S : Set Ω := {ω₀}
  have hnorm_ω₀ : ∀ j : Fin 3, ‖x j ω₀‖ = if j = 0 then M else 0 := fun j ↦ by
    have hsq : ‖x j ω₀‖ ^ 2 = (if j = 0 then M else 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp only [x, ω₀]; split_ifs <;> ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by split_ifs <;> linarith)]
  have hS_sub : S ⊆ goodEvent C₀ x := by
    intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω; rw [mem_goodEvent_iff]
    intro m; let j₀ : Fin 3 := if m = 1 then 2 else 1
    have hzero : ∏ j ∈ Finset.univ.erase m, ‖x j ω₀‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by fin_cases m <;> dsimp [j₀] <;> decide,
        Finset.mem_univ j₀⟩) (by fin_cases m <;> simp [j₀, hnorm_ω₀])
    rw [hzero]; positivity
  have hS_pos : 0 < μ.real S := by
    have hsing := threePointMeasure_singleton_pos (p₁ := p₁) (p₀ := p₀) hM_pos
    have hbox : S = Set.univ.pi fun k ↦ Set.univ.pi fun _ : Fin 1 ↦ {if k = 0 then -M else 0} := by
      ext ω; exact ⟨fun h k _ _ _ ↦ Set.mem_singleton_iff.mpr (by rw [Set.mem_singleton_iff.mp h]),
        fun h ↦ Set.mem_singleton_iff.mpr (funext fun k ↦ funext fun i ↦ h k trivial i trivial)⟩
    have hinner (k : Fin 3) : Measure.pi (ν k) (Set.univ.pi fun _ : Fin 1 ↦
        {if k = 0 then -M else 0}) = ν₀ {if k = 0 then -M else 0} := by
      rw [Measure.pi_pi]; dsimp [ν]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_one]
    have hμS : μ S = ENNReal.ofReal (p₁ * p₀ ^ 2) := by
      have h0 : (if (0 : Fin 3) = 0 then -M else 0) = -M := rfl
      have h1 : (if (1 : Fin 3) = 0 then -M else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      have h2 : (if (2 : Fin 3) = 0 then -M else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      rw [hbox, Measure.pi_pi, Fin.prod_univ_three, hinner 0, hinner 1, hinner 2, h0, h1, h2]
      dsimp only [ν₀]
      rw [hsing.1, hsing.2.1, ← ENNReal.ofReal_mul hp₁_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hp₁_pos.le hp₀_pos.le)]; congr 1; ring
    rw [measureReal_def, hμS, ENNReal.toReal_ofReal (by positivity)]; positivity
  have heff_gt : ∀ ω ∈ S,
      ‖A‖ ^ 2 * C₀ ^ 2 * ((1 : ℕ) : ℝ) ^ (3 - 1) < ‖effectiveMatrix μ A x 1 ω‖ := by
    intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hu_norm : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
    have hq_eq : ProbabilityTheory.QuadraticConc.quadFormVec (effectiveMatrix μ A x 1 ω₀) u =
        effectiveMatrix μ A x 1 ω₀ 0 0 := by
      rw [ProbabilityTheory.QuadraticConc.quadFormVec_eq_sum]; simp [u, PiLp.single_apply]
    have hq_int := quadFormVec_effectiveMatrix_eq_integral (μ := μ) hα0 hx A 1 ω₀ u
    have hval : ∫ ω', ‖A (simpleTensorSlice x 1 u ω₀ ω')‖ ^ 2 ∂μ = M ^ 2 := by
      have hint_eq : (fun ω' ↦ ‖A (simpleTensorSlice x 1 u ω₀ ω')‖ ^ 2) =
          fun ω' ↦ M ^ 2 * ‖x 2 ω'‖ ^ 2 := by
        ext ω'; change ‖simpleTensorSlice x 1 u ω₀ ω'‖ ^ 2 = _
        rw [norm_sq_simpleTensorSlice, Fin.prod_univ_three]; simp [hnorm_ω₀, hu_norm]
      have h2sq : ∫ ω', ‖x 2 ω'‖ ^ 2 ∂μ = 1 := by
        simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; exact hx.integral_sq_eq_one 2 0
      rw [hint_eq, integral_const_mul, h2sq, mul_one]
    have hentry : effectiveMatrix μ A x 1 ω₀ 0 0 = M ^ 2 := by linarith
    have hdiag : M ^ 2 ≤ ‖effectiveMatrix μ A x 1 ω₀‖ := by
      have hle := Matrix.abs_diag_le_l2_opNorm (effectiveMatrix μ A x 1 ω₀) 0
      rwa [hentry, abs_of_pos (sq_pos_of_pos hM_pos)] at hle
    have hcmp : ‖A‖ ^ 2 * C₀ ^ 2 * ((1 : ℕ) : ℝ) ^ (3 - 1) < M ^ 2 := by
      have hCsq : 0 < C₀ ^ 2 := sq_pos_of_pos (zero_lt_one.trans hC₀)
      rw [hA_norm]; dsimp [M]; norm_num; linarith [show (2 * C₀) ^ 2 = 4 * C₀ ^ 2 by ring]
    exact hcmp.trans_le hdiag
  exact ⟨K, Ω, inferInstance, μ, inferInstance, x, A, f, 1, S,
    hK_pos, hx, norm_isEuclideanFunctionOf 1 3, norm_isEuclideanFunction 1 3,
    id_euclideanSpace_ne_zero (n := 1) (d := 3) le_rfl, hA_norm, hLip,
    measurableSet_singleton ω₀, hS_sub, hS_pos, heff_gt⟩

/-! ### 4. Literal Refutation of Theorem 6.1 (`thm:6.1`, `main.tex:465-471`) -/

private lemma threePointMeasure_sqrt2_map_sq_sub_one :
    (threePointMeasure (Real.sqrt 2) (1 / 4) (1 / 2)).map (fun y : ℝ ↦ y ^ 2 - 1) =
      TauCeti.Probability.rademacherMeasure := by
  have hm : Measurable (fun y : ℝ ↦ y ^ 2 - 1) := (measurable_id.pow_const 2).sub measurable_const
  rw [threePointMeasure, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm]
  have h1 : (-Real.sqrt 2) ^ 2 - 1 = (1 : ℝ) := by rw [neg_sq, Real.sq_sqrt zero_le_two]; norm_num
  have h2 : (0 : ℝ) ^ 2 - 1 = (-1 : ℝ) := by norm_num
  have h3 : (Real.sqrt 2) ^ 2 - 1 = (1 : ℝ) := by rw [Real.sq_sqrt zero_le_two]; norm_num
  rw [h1, h2, h3, add_right_comm, ← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, TauCeti.Probability.rademacherMeasure_eq,
    add_comm]
  simp only [ENNReal.smul_def, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]

private lemma rademacher_pi_integrable_sum_pow {m : ℕ} (T : Finset (Fin m)) (k : ℕ) :
    Integrable (fun u : Fin m → ℝ ↦ (∑ q ∈ T, u q) ^ k)
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) := by
  let μ := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure
  have hae : ∀ q : Fin m, ∀ᵐ u ∂μ, |u q| ≤ (1 : ℝ) := fun q ↦
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)
        q).map_eq).mono fun u hu ↦ by rcases hu with h | h <;> simp [h]
  refine (integrable_const ((T.card : ℝ) ^ k)).mono'
    ((Finset.measurable_fun_sum T fun q _ ↦ measurable_pi_apply q).pow_const k).aestronglyMeasurable
    ?_
  filter_upwards [ae_all_iff.mpr hae] with u hu
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  calc |∑ q ∈ T, u q| ≤ ∑ q ∈ T, |u q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ T, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ hu q
    _ = (T.card : ℝ) := by simp

private lemma rademacher_finset_sum_moments {m : ℕ} (T : Finset (Fin m)) :
    let μ := Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)
    let S : (Fin m → ℝ) → ℝ := fun u ↦ ∑ q ∈ T, u q
    (∫ u, S u ∂μ = 0) ∧
    (∫ u, S u ^ 2 ∂μ = (T.card : ℝ)) ∧
    (∫ u, S u ^ 4 ∂μ ≤ 3 * (T.card : ℝ) ^ 2) := by
  classical
  let μ := Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)
  have hindep_pi : iIndepFun (fun (q : Fin m) (u : Fin m → ℝ) ↦ u q) μ :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hx_pow_int (a : Fin m) (l : ℕ) :
      ∫ u : Fin m → ℝ, u a ^ l ∂μ = if Even l then 1 else 0 :=
    (integral_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) a)
      (measurable_id.pow_const l)).trans (TauCeti.Probability.integral_pow_rademacherMeasure l)
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rcases ih with ⟨ih1, ih2, ih4⟩
    let S' : (Fin m → ℝ) → ℝ := fun u ↦ ∑ q ∈ T, u q
    let X : (Fin m → ℝ) → ℝ := fun u ↦ u a
    have hS_eq : (fun u : Fin m → ℝ ↦ ∑ q ∈ insert a T, u q) = fun u ↦ S' u + X u := by
      ext u; simp [Finset.sum_insert ha, S', X, add_comm]
    have hind : S' ⟂ᵢ[μ] X := by
      simpa [S', X, Finset.sum_fn] using
        hindep_pi.indepFun_finsetSum_of_notMem (fun q ↦ measurable_pi_apply q) ha
    let hintX (l : ℕ) : Integrable (fun u ↦ X u ^ l) μ := by
      simpa [X] using rademacher_pi_integrable_sum_pow {a} l
    have hcross (k l : ℕ) :
        Integrable (fun u ↦ S' u ^ k * X u ^ l) μ ∧
        ∫ u, S' u ^ k * X u ^ l ∂μ = (∫ u, S' u ^ k ∂μ) * ∫ u, X u ^ l ∂μ := by
      have hind_kl := hind.comp (measurable_id.pow_const k) (measurable_id.pow_const l)
      have hSk := rademacher_pi_integrable_sum_pow T k
      exact ⟨hind_kl.integrable_mul hSk (hintX l),
        hind_kl.integral_fun_mul_eq_mul_integral
          hSk.aestronglyMeasurable (hintX l).aestronglyMeasurable⟩
    have hX1 : ∫ u, X u ∂μ = 0 := by simpa [X] using hx_pow_int a 1
    have hX2 : ∫ u, X u ^ 2 ∂μ = 1 := by simpa [X] using hx_pow_int a 2
    have hX3 : ∫ u, X u ^ 3 ∂μ = 0 := by
      change ∫ u, u a ^ 3 ∂μ = 0; simp only [hx_pow_int a 3, Nat.even_iff]; norm_num
    have hX4 : ∫ u, X u ^ 4 ∂μ = 1 := by
      change ∫ u, u a ^ 4 ∂μ = 1; simp only [hx_pow_int a 4, Nat.even_iff]; norm_num
    have hmean : ∫ u, (S' u + X u) ∂μ = 0 := by
      rw [integral_add (by simpa only [pow_one] using rademacher_pi_integrable_sum_pow T 1)
          (by simpa only [pow_one] using hintX 1), ih1, hX1, add_zero]
    have hsq : ∫ u, (S' u + X u) ^ 2 ∂μ = ((insert a T).card : ℝ) := by
      have hmid : Integrable (fun u ↦ 2 * (S' u ^ 1 * X u ^ 1) + X u ^ 2) μ :=
        ((hcross 1 1).1.const_mul 2).add (hintX 2)
      have heq : (fun u ↦ (S' u + X u) ^ 2) =
          fun u ↦ S' u ^ 2 + (2 * (S' u ^ 1 * X u ^ 1) + X u ^ 2) := by ext u; ring
      rw [heq, integral_add (rademacher_pi_integrable_sum_pow T 2) hmid,
        integral_add ((hcross 1 1).1.const_mul 2) (hintX 2), integral_const_mul, (hcross 1 1).2]
      simp only [pow_one, hX1, mul_zero, zero_add, ih2, hX2,
        Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hquad : ∫ u, (S' u + X u) ^ 4 ∂μ ≤ 3 * ((insert a T).card : ℝ) ^ 2 := by
      have hih2 : ∫ u, S' u ^ 2 ∂μ = (T.card : ℝ) := ih2
      have hih4 : ∫ u, S' u ^ 4 ∂μ ≤ 3 * (T.card : ℝ) ^ 2 := ih4
      have hS4 : Integrable (fun u ↦ S' u ^ 4) μ := rademacher_pi_integrable_sum_pow T 4
      have h31 := (hcross 3 1).1.const_mul 4; have h22 := (hcross 2 2).1.const_mul 6
      have h13 := (hcross 1 3).1.const_mul 4
      have h134 : Integrable (fun u ↦ 4 * (S' u ^ 1 * X u ^ 3) + X u ^ 4) μ := h13.add (hintX 4)
      have h224 : Integrable (fun u ↦ 6 * (S' u ^ 2 * X u ^ 2) +
          (4 * (S' u ^ 1 * X u ^ 3) + X u ^ 4)) μ := h22.add h134
      have h31224 : Integrable (fun u ↦ 4 * (S' u ^ 3 * X u ^ 1) +
          (6 * (S' u ^ 2 * X u ^ 2) + (4 * (S' u ^ 1 * X u ^ 3) + X u ^ 4))) μ := h31.add h224
      have heq : (fun u ↦ (S' u + X u) ^ 4) = fun u ↦ S' u ^ 4 + (4 * (S' u ^ 3 * X u ^ 1) +
          (6 * (S' u ^ 2 * X u ^ 2) + (4 * (S' u ^ 1 * X u ^ 3) + X u ^ 4))) := by ext u; ring
      rw [heq, integral_add hS4 h31224, integral_add h31 h224, integral_add h22 h134,
        integral_add h13 (hintX 4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        (hcross 3 1).2, (hcross 2 2).2, (hcross 1 3).2, hih2]
      simp only [pow_one, hX1, mul_zero, zero_add, hX2, mul_one, hX3, hX4,
        Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      linarith [hih4, show 3 * ((T.card : ℝ) + 1) ^ 2 =
        3 * (T.card : ℝ) ^ 2 + 6 * (T.card : ℝ) + 3 by ring]
    rw [hS_eq]; exact ⟨hmean, hsq, hquad⟩

private lemma rademacher_block_prob_ge {s : ℕ} (hs : 1 ≤ s) :
    (3 / 32 : ℝ) ≤
      (Measure.pi (fun _ : Fin (s ^ 2) ↦ TauCeti.Probability.rademacherMeasure)).real
        {u : Fin (s ^ 2) → ℝ | (s : ℝ) / 2 ≤ ∑ q : Fin (s ^ 2), u q} := by
  let μ := Measure.pi (fun _ : Fin (s ^ 2) ↦ TauCeti.Probability.rademacherMeasure)
  let S : (Fin (s ^ 2) → ℝ) → ℝ := fun u ↦ ∑ q : Fin (s ^ 2), u q
  have hS_meas : Measurable S :=
    Finset.measurable_fun_sum Finset.univ fun q _ ↦ measurable_pi_apply q
  have hmom := rademacher_finset_sum_moments (m := s ^ 2) Finset.univ
  have hEs2 : ∫ u, S u ^ 2 ∂μ = (s : ℝ) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using hmom.2.1
  have hEs4 : ∫ u, S u ^ 4 ∂μ ≤ 3 * (s : ℝ) ^ 4 := by
    have h4 := hmom.2.2; simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_pow] at h4
    linarith [show ((s : ℝ) ^ 2) ^ 2 = (s : ℝ) ^ 4 by ring]
  have hint_sq := rademacher_pi_integrable_sum_pow (m := s ^ 2) Finset.univ 2
  have hint_quad := rademacher_pi_integrable_sum_pow (m := s ^ 2) Finset.univ 4
  let A : Set (Fin (s ^ 2) → ℝ) := {u | (s : ℝ) / 2 ≤ |S u|}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hS_meas)
  have hAc_le : ∫ u in Aᶜ, S u ^ 2 ∂μ ≤ (s : ℝ) ^ 2 / 4 := by
    have hmono := setIntegral_mono_on hint_sq.integrableOn
      (integrableOn_const (C := (s : ℝ) ^ 2 / 4) (hs := measure_ne_top μ _)) hA_meas.compl
      fun u hu ↦ by
        have hsq := pow_le_pow_left₀ (abs_nonneg (S u)) (not_le.mp hu).le 2
        rw [sq_abs] at hsq; linarith
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hprob1 : μ.real Aᶜ ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (Set.subset_univ Aᶜ) (measure_ne_top μ _)
    exact hmono.trans ((mul_le_mul_of_nonneg_right hprob1 (by positivity)).trans_eq (one_mul _))
  have hsplit := integral_add_compl hA_meas hint_sq
  have hIntA_ge : (3 / 4 : ℝ) * (s : ℝ) ^ 2 ≤ ∫ u in A, S u ^ 2 ∂μ := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hA_pos : 0 < μ.real A := by
    by_contra hle; push Not at hle
    have hint0 := setIntegral_measure_zero (fun u ↦ S u ^ 2)
      ((measureReal_eq_zero_iff (measure_ne_top μ A)).mp (le_antisymm hle measureReal_nonneg))
    linarith [sq_pos_of_pos hs_pos]
  have hProd_eq : (fun u ↦ A.indicator (fun _ ↦ (1 : ℝ)) u * S u ^ 2) =
      A.indicator (fun u ↦ S u ^ 2) := by ext u; by_cases hu : u ∈ A <;> simp [hu]
  have hCS : (∫ u in A, S u ^ 2 ∂μ) ^ 2 ≤ μ.real A * (∫ u, S u ^ 4 ∂μ) := by
    let c : ℝ := (∫ u in A, S u ^ 2 ∂μ) / μ.real A
    have hnonneg : 0 ≤ ∫ u, (c * A.indicator (fun _ ↦ (1 : ℝ)) u - S u ^ 2) ^ 2 ∂μ :=
      integral_nonneg fun u ↦ sq_nonneg _
    have hexp : (fun u ↦ (c * A.indicator (fun _ ↦ (1 : ℝ)) u - S u ^ 2) ^ 2) =
        fun u ↦ c ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) u -
          2 * c * (A.indicator (fun _ ↦ (1 : ℝ)) u * S u ^ 2) + S u ^ 4 := by
      ext u; by_cases hu : u ∈ A <;> simp [hu] <;> ring
    have hint1 : Integrable (fun u ↦ c ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) u) μ :=
      ((integrable_const (1 : ℝ)).indicator hA_meas).const_mul _
    have hint2 : Integrable (fun u ↦ 2 * c * (A.indicator (fun _ ↦ (1 : ℝ)) u * S u ^ 2)) μ :=
      (by rw [hProd_eq]; exact hint_sq.indicator hA_meas : Integrable _ μ).const_mul _
    have hint12 : Integrable (fun u ↦ c ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) u -
        2 * c * (A.indicator (fun _ ↦ (1 : ℝ)) u * S u ^ 2)) μ := hint1.sub hint2
    have hint4 : Integrable (fun u ↦ S u ^ 4) μ := hint_quad
    rw [hexp, integral_add hint12 hint4, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, integral_indicator hA_meas, setIntegral_const,
      smul_eq_mul, mul_one, hProd_eq, integral_indicator hA_meas] at hnonneg
    have hsimp : c ^ 2 * μ.real A - 2 * c * (∫ u in A, S u ^ 2 ∂μ) =
        -((∫ u in A, S u ^ 2 ∂μ) ^ 2 / μ.real A) := by dsimp [c]; field_simp [hA_pos.ne']; ring
    rw [hsimp] at hnonneg
    have hdiv : (∫ u in A, S u ^ 2 ∂μ) ^ 2 / μ.real A ≤ ∫ u, S u ^ 4 ∂μ := by linarith
    exact ((div_le_iff₀ hA_pos).mp hdiv).trans_eq (mul_comm _ _)
  have hA_ge : (3 / 16 : ℝ) ≤ μ.real A := by
    have h1 := (pow_le_pow_left₀ (by positivity) hIntA_ge 2).trans
      (hCS.trans (mul_le_mul_of_nonneg_left hEs4 measureReal_nonneg))
    rw [← div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (s : ℝ) ^ 4)] at h1
    linarith [calc ((3 / 4 : ℝ) * (s : ℝ) ^ 2) ^ 2 / (3 * (s : ℝ) ^ 4)
        = (3 / 16 : ℝ) * ((s : ℝ) ^ 4 / (s : ℝ) ^ 4) := by ring
      _ = 3 / 16 := by rw [div_self (pow_ne_zero 4 hs_pos.ne'), mul_one]]
  let negMap : (Fin (s ^ 2) → ℝ) → (Fin (s ^ 2) → ℝ) := fun u q ↦ -u q
  have hneg_mp : MeasurePreserving negMap μ μ := by
    refine ⟨measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q).neg, ?_⟩
    simpa [μ, negMap, TauCeti.Probability.rademacherMeasure_map_neg] using
      Measure.pi_map_pi (μ := fun _ : Fin (s ^ 2) ↦ TauCeti.Probability.rademacherMeasure)
        (fun _ ↦ measurable_neg.aemeasurable)
  let Apos : Set (Fin (s ^ 2) → ℝ) := {u | (s : ℝ) / 2 ≤ S u}
  let Aneg : Set (Fin (s ^ 2) → ℝ) := {u | (s : ℝ) / 2 ≤ -S u}
  have hpre : negMap ⁻¹' Apos = Aneg := by
    ext u; change (s : ℝ) / 2 ≤ ∑ q, -u q ↔ (s : ℝ) / 2 ≤ -S u
    simp only [S, Finset.sum_neg_distrib]
  have hsym : μ.real Aneg = μ.real Apos := by
    rw [← hpre, hneg_mp.measureReal_preimage
      (measurableSet_le measurable_const hS_meas).nullMeasurableSet]
  have hsub_union : A ⊆ Apos ∪ Aneg := fun u _ ↦ by
    rcases le_total 0 (S u) with h0 | h0
    · exact Or.inl (by change (s : ℝ) / 2 ≤ S u; rwa [← abs_of_nonneg h0])
    · exact Or.inr (by change (s : ℝ) / 2 ≤ -S u; rwa [← abs_of_nonpos h0])
  have hunion_le :=
    (measureReal_mono hsub_union (measure_ne_top μ _)).trans (measureReal_union_le Apos Aneg)
  linarith

private lemma sub_four_thirds_sq_le_log_one_add {x : ℝ} (hx : -1 / 4 ≤ x) :
    x - (4 / 3) * x ^ 2 ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1x)
  rw [one_div, Real.log_inv, ← one_div] at hlog
  have hdiv : x / (1 + x) ≤ Real.log (1 + x) := by
    have heq : 1 / (1 + x) - 1 = -(x / (1 + x)) := by field_simp [h1x.ne']; ring
    linarith
  have halg : x - (4 / 3) * x ^ 2 ≤ x / (1 + x) := by
    rw [le_div_iff₀ h1x]
    have hsq : 0 ≤ x ^ 2 * (1 + 4 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith [show (x - 4 / 3 * x ^ 2) * (1 + x) = x - x ^ 2 * (1 + 4 * x) / 3 by ring]
  exact halg.trans hdiv

private lemma neg_one_fourth_le_pm1_div {n : ℕ} (hn4 : 4 ≤ n) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    -1 / 4 ≤ y / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  rcases hy with rfl | rfl
  · linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  · rw [show (-1 : ℝ) / (n : ℝ) = -(1 / (n : ℝ)) by ring]
    linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 4) hn4_r]

private lemma prod_one_add_ge_exp_of_blocks {R s : ℕ} (hs : 1 ≤ s)
    (ε : Fin (R * s ^ 2) → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hblocks : ∀ r : Fin R, (s : ℝ) / 2 ≤ ∑ q : Fin (s ^ 2), ε (finProdFinEquiv (r, q))) :
    Real.exp ((R : ℝ) / 24) ≤ ∏ j : Fin (R * s ^ 2), (1 + ε j / ((4 * s : ℕ) : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  let n : ℕ := 4 * s
  have hterm_pos : ∀ j : Fin (R * s ^ 2), 0 < 1 + ε j / (n : ℝ) := fun j ↦ by
    linarith [neg_one_fourth_le_pm1_div (by omega : 4 ≤ n) (hε j)]
  have hlog_eq : Real.log (∏ j : Fin (R * s ^ 2), (1 + ε j / (n : ℝ))) =
      ∑ r : Fin R, ∑ q : Fin (s ^ 2), Real.log (1 + ε (finProdFinEquiv (r, q)) / (n : ℝ)) := by
    rw [Real.log_prod fun j _ ↦ (hterm_pos j).ne', ← Fintype.sum_prod_type'
      (fun r q ↦ Real.log (1 + ε (finProdFinEquiv (r, q)) / (n : ℝ)))]
    exact (Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin R × Fin (s ^ 2) ↦ Real.log (1 + ε (finProdFinEquiv p) / (n : ℝ)))
      (fun j : Fin (R * s ^ 2) ↦ Real.log (1 + ε j / (n : ℝ))) (fun _ ↦ rfl)).symm
  have hblock_ge : ∀ r : Fin R,
      (1 / 24 : ℝ) ≤ ∑ q : Fin (s ^ 2), Real.log (1 + ε (finProdFinEquiv (r, q)) / (n : ℝ)) := by
    intro r
    have hsum_pt := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦
      sub_four_thirds_sq_le_log_one_add
        (neg_one_fourth_le_pm1_div (by omega : 4 ≤ n) (hε (finProdFinEquiv (r, q))))
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum_pt
    have hsq_sum : ∑ q : Fin (s ^ 2), (ε (finProdFinEquiv (r, q)) / (n : ℝ)) ^ 2 =
        ((s : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      simp_rw [show ∀ q : Fin (s ^ 2), (ε (finProdFinEquiv (r, q)) / (n : ℝ)) ^ 2 =
          1 / (n : ℝ) ^ 2 from fun q ↦ by
            rcases hε (finProdFinEquiv (r, q)) with h | h <;> rw [h] <;> ring,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring
    have hn_eq : (n : ℝ) = 4 * (s : ℝ) := by dsimp [n]; push_cast; ring
    have hfirst : (1 / 8 : ℝ) ≤ (∑ q : Fin (s ^ 2), ε (finProdFinEquiv (r, q))) / (n : ℝ) := by
      rw [hn_eq, le_div_iff₀ (by positivity)]; linarith [hblocks r]
    have hsecond : (4 / 3 : ℝ) * ((s : ℝ) ^ 2 / (n : ℝ) ^ 2) = 1 / 12 := by
      rw [hn_eq, calc (4 / 3 : ℝ) * ((s : ℝ) ^ 2 / (4 * (s : ℝ)) ^ 2)
          = (1 / 12 : ℝ) * ((s : ℝ) ^ 2 / (s : ℝ) ^ 2) := by ring
        _ = 1 / 12 := by rw [div_self (pow_ne_zero 2 hs_pos.ne'), mul_one]]
    rw [hsq_sum] at hsum_pt; linarith
  have hlog_ge : (R : ℝ) / 24 ≤ Real.log (∏ j : Fin (R * s ^ 2), (1 + ε j / (n : ℝ))) := by
    rw [hlog_eq]
    calc (R : ℝ) / 24 = ∑ _r : Fin R, (1 / 24 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ r : Fin R, ∑ q : Fin (s ^ 2), Real.log (1 + ε (finProdFinEquiv (r, q)) / (n : ℝ)) :=
          Finset.sum_le_sum fun r _ ↦ hblock_ge r
  exact (Real.exp_le_exp.mpr hlog_ge).trans_eq
    (Real.exp_log (Finset.prod_pos fun j _ ↦ hterm_pos j))

private lemma thm_6_1_tensor_bad_event_ge {α C₀ : ℝ} (hα1 : 1 ≤ α)
    {R s : ℕ} (hs : 1 ≤ s) (hC₀R : C₀ ^ 2 < Real.exp ((R : ℝ) / 24)) :
    let n : ℕ := 4 * s
    let d : ℕ := R * s ^ 2 + 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (x : Fin d → Ω → EuclideanSpace ℝ (Fin n)),
      IsSimpleRandomTensor μ n d α (Real.sqrt 2 / (Real.log 2) ^ (1 / α)) x ∧
      (3 / 32 : ℝ) ^ R ≤ μ.real (goodEvent C₀ x)ᶜ := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  let n : ℕ := 4 * s; let d : ℕ := R * s ^ 2 + 1; have hn1 : 1 ≤ n := by omega
  let i₀ : Fin n := ⟨0, hn1⟩
  let ν₀ : Measure ℝ := threePointMeasure (Real.sqrt 2) (1 / 4) (1 / 2)
  have _instProb_ν₀ : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_threePointMeasure (by norm_num) (by norm_num) (by norm_num)
  let ν_coord : Fin n → Measure ℝ :=
    fun i ↦ if i = i₀ then ν₀ else TauCeti.Probability.rademacherMeasure
  have hν0 : ν_coord i₀ = ν₀ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hν1 {i : Fin n} (hi : i ≠ i₀) : ν_coord i = TauCeti.Probability.rademacherMeasure :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have _instProb_coord : ∀ i : Fin n, IsProbabilityMeasure (ν_coord i) := fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi, hν0]; exact _instProb_ν₀
    · rw [hν1 hi]; infer_instance
  let ν : Fin d → Fin n → Measure ℝ := fun _ ↦ ν_coord
  let Ω := Fin d → Fin n → ℝ
  let μ : Measure Ω := Measure.pi fun k ↦ Measure.pi (ν k)
  let x : Fin d → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ WithLp.toLp 2 (ω k)
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num)
  have hbd_ν_coord : ∀ i : Fin n, ∀ᵐ y ∂ν_coord i, |y| ≤ Real.sqrt 2 := fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi, hν0]; exact (ae_mem_threePointMeasure (Real.sqrt 2) (1 / 4) (1 / 2)).mono
        fun y hy ↦ by
          rcases hy with rfl | rfl | rfl <;> simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
    · rw [hν1 hi]; exact (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        Measure.map_id).mono fun y hy ↦ by
          rcases hy with rfl | rfl
          · rw [abs_one]; exact h1_le_sqrt2
          · rw [abs_neg, abs_one]; exact h1_le_sqrt2
  have hx : IsSimpleRandomTensor μ n d α (Real.sqrt 2 / (Real.log 2) ^ (1 / α)) x :=
    isSimpleRandomTensor_pi_pi ν hα0 (Real.sqrt_pos.mpr zero_lt_two)
      (fun _ i ↦ by
        dsimp [ν, ν_coord]; split_ifs
        · rw [integral_threePointMeasure (by norm_num) (by norm_num)]; ring
        · exact TauCeti.Probability.integral_id_rademacherMeasure)
      (fun _ i ↦ by
        dsimp [ν, ν_coord]; split_ifs
        · rw [integral_threePointMeasure (by norm_num) (by norm_num), neg_sq,
            Real.sq_sqrt zero_le_two]; norm_num
        · exact TauCeti.Probability.integral_pow_rademacherMeasure 2)
      (fun _ i ↦ hbd_ν_coord i)
  have hmp := pi_pi_measurePreserving_coord ν
  have hae_coord : ∀ (k : Fin d) (i : Fin n), ∀ᵐ ω ∂μ,
      (i = i₀ → x k ω i₀ = -Real.sqrt 2 ∨ x k ω i₀ = 0 ∨ x k ω i₀ = Real.sqrt 2) ∧
      (i ≠ i₀ → x k ω i = 1 ∨ x k ω i = -1) := fun k i ↦ by
    by_cases hi : i = i₀
    · subst hi
      exact ((hmp k i₀).quasiMeasurePreserving.ae (by
        rw [show ν k i₀ = ν₀ from hν0]; exact ae_mem_threePointMeasure _ _ _)).mono
        fun _ hω ↦ ⟨fun _ ↦ hω, fun hne ↦ absurd rfl hne⟩
    · have hmap := (hmp k i).map_eq; rw [show ν k i = _ from hν1 hi] at hmap
      exact (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap).mono
        fun _ hω ↦ ⟨fun h0 ↦ absurd h0 hi, fun _ ↦ hω⟩
  let ε : Fin d → Ω → ℝ := fun k ω ↦ (x k ω i₀) ^ 2 - 1
  have hε_meas : ∀ k : Fin d, Measurable (ε k) := fun k ↦
    ((hx.measurable_coord k i₀).pow_const 2).sub measurable_const
  have hε_law : ∀ k : Fin d, μ.map (ε k) = TauCeti.Probability.rademacherMeasure := fun k ↦ by
    have hm1 : Measurable (fun y : ℝ ↦ y ^ 2 - 1) :=
      (measurable_id.pow_const 2).sub measurable_const
    rw [show ε k = (fun y : ℝ ↦ y ^ 2 - 1) ∘ (fun ω : Ω ↦ x k ω i₀) from rfl,
      ← Measure.map_map hm1 (hx.measurable_coord k i₀)]
    have hmp0 := (hmp k i₀).map_eq; rw [show ν k i₀ = ν₀ from hν0] at hmp0
    rw [hmp0, threePointMeasure_sqrt2_map_sq_sub_one]
  have hε_indep : iIndepFun ε μ :=
    hx.indep_vec.comp (fun _ (v : EuclideanSpace ℝ (Fin n)) ↦ v i₀ ^ 2 - 1) fun _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀).measurable.pow_const 2).sub measurable_const
  let Ψ : Ω → Fin R → Fin (s ^ 2) → ℝ := fun ω r q ↦
    ε (Fin.castSucc (finProdFinEquiv (r, q))) ω
  have hΨ_mp : MeasurePreserving Ψ μ (Measure.pi fun _ : Fin R ↦
      Measure.pi fun _ : Fin (s ^ 2) ↦ TauCeti.Probability.rademacherMeasure) := by
    let Φ : Ω → Fin R × Fin (s ^ 2) → ℝ := fun ω p ↦ ε (Fin.castSucc (finProdFinEquiv p)) ω
    have hΦ_ind := hε_indep.precomp ((Fin.castSucc_injective _).comp finProdFinEquiv.injective)
    have hΦ_map : μ.map Φ = Measure.pi (fun _ : Fin R × Fin (s ^ 2) ↦
        TauCeti.Probability.rademacherMeasure) := by
      change μ.map (fun ω p ↦ ε ((Fin.castSucc ∘ finProdFinEquiv) p) ω) = _
      rw [hΦ_ind.map_fun_eq_pi_map fun _ ↦ (hε_meas _).aemeasurable]
      congr 1; funext p; exact hε_law _
    exact (TauCeti.measurePreserving_curry
      (fun (_ : Fin R) (_ : Fin (s ^ 2)) ↦ TauCeti.Probability.rademacherMeasure)).comp
      ⟨measurable_pi_iff.mpr fun _ ↦ hε_meas _, hΦ_map⟩
  let B_set : Set (Fin (s ^ 2) → ℝ) := {u | (s : ℝ) / 2 ≤ ∑ q : Fin (s ^ 2), u q}
  have hB_meas : MeasurableSet B_set := measurableSet_le measurable_const
    (Finset.measurable_fun_sum Finset.univ fun q _ ↦ measurable_pi_apply q)
  let E_blocks : Set Ω := Ψ ⁻¹' (Set.univ.pi fun _ : Fin R ↦ B_set)
  have hE_blocks_prob : (3 / 32 : ℝ) ^ R ≤ μ.real E_blocks := by
    rw [hΨ_mp.measureReal_preimage (MeasurableSet.univ_pi fun _ ↦ hB_meas).nullMeasurableSet,
      measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (rademacher_block_prob_ge hs) R
  let E_supp : Set Ω := {ω | ∀ (k : Fin d) (i : Fin n),
      (i = i₀ → x k ω i₀ = -Real.sqrt 2 ∨ x k ω i₀ = 0 ∨ x k ω i₀ = Real.sqrt 2) ∧
      (i ≠ i₀ → x k ω i = 1 ∨ x k ω i = -1)}
  have hinter_eq : μ.real (E_blocks ∩ E_supp) = μ.real E_blocks := by
    rw [measureReal_def, measureReal_def,
      measure_inter_conull (ae_iff.mp (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hae_coord k)))]
  have hE_sub : E_blocks ∩ E_supp ⊆ (goodEvent C₀ x)ᶜ := by
    intro ω ⟨hblk, hsup⟩
    have hε_pm : ∀ j : Fin (R * s ^ 2), ε j.castSucc ω = 1 ∨ ε j.castSucc ω = -1 := fun j ↦ by
      rcases (hsup j.castSucc i₀).1 rfl with h | h | h
      · left; dsimp [ε]; rw [h, neg_sq, Real.sq_sqrt zero_le_two]; norm_num
      · right; dsimp [ε]; rw [h]; norm_num
      · left; dsimp [ε]; rw [h, Real.sq_sqrt zero_le_two]; norm_num
    have hprod_ge := prod_one_add_ge_exp_of_blocks hs (fun j ↦ ε j.castSucc ω) hε_pm
      fun r ↦ by simpa [Ψ, B_set] using hblk r trivial
    have hnorm_sq : ∀ k : Fin d, ‖x k ω‖ ^ 2 = (n : ℝ) + ε k ω := fun k ↦ by
      rw [EuclideanSpace.real_norm_sq_eq,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ x k ω i ^ 2) (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, x k ω i ^ 2 = ((n - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ by
            rcases (hsup k i).2 (Finset.ne_of_mem_erase hi) with h | h <;> simp [h]]
        simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [hrest, Nat.cast_sub hn1, Nat.cast_one]; dsimp [ε]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hprod_lt : C₀ ^ 2 < ∏ j : Fin (R * s ^ 2), (‖x j.castSucc ω‖ ^ 2 / (n : ℝ)) := by
      rw [Finset.prod_congr rfl (g := fun j ↦ 1 + ε j.castSucc ω / (n : ℝ)) fun j _ ↦ by
        rw [hnorm_sq j.castSucc, add_div, div_self hn_pos.ne']]
      exact hC₀R.trans_le hprod_ge
    have hprod_sq_lt : C₀ ^ 2 * (n : ℝ) ^ (R * s ^ 2) <
        (∏ j : Fin (R * s ^ 2), ‖x j.castSucc ω‖) ^ 2 := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        lt_div_iff₀ (pow_pos hn_pos _)] at hprod_lt
      simpa [Finset.prod_pow] using hprod_lt
    have hpow_eq : (C₀ * (n : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ 2 = C₀ ^ 2 * (n : ℝ) ^ (R * s ^ 2) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (((d : ℝ) - 1) / 2)) 2,
        ← Real.rpow_mul hn_pos.le, show ((d : ℝ) - 1) / 2 * (2 : ℕ) = ((R * s ^ 2 : ℕ) : ℝ) by
          dsimp [d]; push_cast; ring, Real.rpow_natCast]
    rw [← hpow_eq] at hprod_sq_lt
    have hprod_erase : ∏ j ∈ Finset.univ.erase (Fin.last (R * s ^ 2)), ‖x j ω‖ =
        ∏ j : Fin (R * s ^ 2), ‖x j.castSucc ω‖ := by
      rw [Fin.univ_succAbove (R * s ^ 2) (Fin.last (R * s ^ 2)), Finset.erase_cons, Finset.prod_map]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.succAbove_last]
    rw [Set.mem_compl_iff, mem_goodEvent_iff, not_forall]
    exact ⟨Fin.last (R * s ^ 2), by
      rw [not_le, hprod_erase]
      exact lt_of_pow_lt_pow_left₀ 2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod_sq_lt⟩
  exact ⟨Ω, inferInstance, μ, inferInstance, x, hx,
    hE_blocks_prob.trans_eq hinter_eq.symm |>.trans (measureReal_mono hE_sub (measure_ne_top μ _))⟩

/-- **Literal refutation of Theorem 6.1 (`thm:6.1`, `main.tex:465-471`)**: for all `α ∈ [1, 2]`
and `C₀ > 1`, there exists `K > 0` such that for every claimed constant `c > 0`, there exist
`n ≥ 1`, `d ≥ 2`, a simple random tensor `x` of class `S_α` with `‖x‖_{ψ_α} ≤ K`, and a
1-Lipschitz Euclidean function `f(z) = ‖z‖` (`A = id`, `‖A‖ = 1`) satisfying
`2 * d * exp(-c * n^{α/2}) < μ.real (goodEvent C₀ x)ᶜ`. -/
theorem thm_6_1_literal_false :
    ∀ {α C₀ : ℝ}, 1 ≤ α → α ≤ 2 → 1 < C₀ →
      ∃ K : ℝ, 0 < K ∧ ∀ c : ℝ, 0 < c →
        ∃ (n d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (_ : IsProbabilityMeasure μ)
          (x : Fin d → Ω → EuclideanSpace ℝ (Fin n))
          (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d → Fin n))
          (f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ),
          1 ≤ n ∧ 2 ≤ d ∧ IsSimpleRandomTensor μ n d α K x ∧
          IsEuclideanFunctionOf A f ∧ IsEuclideanFunction f ∧ A ≠ 0 ∧ ‖A‖ = 1 ∧
          (∀ z w, |f z - f w| ≤ 1 * ‖z - w‖) ∧
          2 * (d : ℝ) * Real.exp (-c * (n : ℝ) ^ (α / 2)) < μ.real (goodEvent C₀ x)ᶜ := by
  intro α C₀ hα1 _hα2 hC₀
  let K : ℝ := Real.sqrt 2 / (Real.log 2) ^ (1 / α)
  refine ⟨K, div_pos (Real.sqrt_pos.mpr zero_lt_two)
    (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _), fun c hc ↦ ?_⟩
  let R : ℕ := Nat.floor (48 * Real.log C₀) + 1
  have hR_pos : 1 ≤ R := Nat.succ_le_succ (Nat.zero_le _)
  have hC₀_sq_lt : C₀ ^ 2 < Real.exp ((R : ℝ) / 24) := by
    have hlt : 48 * Real.log C₀ < (R : ℝ) := by
      simpa [R] using Nat.lt_floor_add_one (48 * Real.log C₀)
    rw [← Real.exp_log (sq_pos_of_pos (zero_lt_one.trans hC₀)), Real.log_pow, Nat.cast_ofNat]
    exact Real.exp_lt_exp.mpr (by linarith)
  let B : ℝ := (32 / 3 : ℝ) ^ R * 30 * ((R : ℝ) + 1) / (4 * c ^ 5)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let s : ℕ := max 1 (Nat.ceil (B ^ 2) + 1)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hB_lt_sqrt : B < Real.sqrt (s : ℝ) := by
    have : (Nat.ceil (B ^ 2) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast le_max_right 1 _
    rw [← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith [Nat.le_ceil (B ^ 2)])
  let n : ℕ := 4 * s; let d : ℕ := R * s ^ 2 + 1
  have hn1 : 1 ≤ n := by omega
  have hd2 : 2 ≤ d := Nat.succ_le_succ (Nat.mul_pos hR_pos (pow_pos hs1 2))
  have hexp_lt : 2 * (d : ℝ) * Real.exp (-c * (n : ℝ) ^ (α / 2)) < (3 / 32 : ℝ) ^ R := by
    have hrpow_ge : 2 * Real.sqrt (s : ℝ) ≤ (n : ℝ) ^ (α / 2) := by
      have hhalf : (n : ℝ) ^ (1 / 2 : ℝ) = 2 * Real.sqrt (s : ℝ) := by
        rw [← Real.sqrt_eq_rpow, show (n : ℝ) = 4 * (s : ℝ) by dsimp [n]; push_cast; ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [← hhalf]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    let y : ℝ := 2 * c * Real.sqrt (s : ℝ)
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hexp_y : (4 * c ^ 5 / 15) * (s : ℝ) ^ 2 * Real.sqrt (s : ℝ) ≤ Real.exp y := by
      have h5 := Real.pow_div_factorial_le_exp y hy0 5
      have hsqrt5 : (Real.sqrt (s : ℝ)) ^ 5 = (s : ℝ) ^ 2 * Real.sqrt (s : ℝ) := by
        rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_add, pow_mul, Real.sq_sqrt hs_pos.le, pow_one]
      have hy5 : y ^ 5 / (Nat.factorial 5 : ℝ) =
          (4 * c ^ 5 / 15) * (s : ℝ) ^ 2 * Real.sqrt (s : ℝ) := by
        dsimp [y]; rw [mul_pow, mul_pow, hsqrt5]; norm_num [Nat.factorial]; ring
      linarith
    have hmul_lt : (32 / 3 : ℝ) ^ R * (2 * (d : ℝ)) < Real.exp (c * (n : ℝ) ^ (α / 2)) := by
      have hd_le : (d : ℝ) ≤ ((R : ℝ) + 1) * (s : ℝ) ^ 2 := by
        have hs2_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hs1)
        have hsq_id : ((R : ℝ) + 1) * (s : ℝ) ^ 2 = (R : ℝ) * (s : ℝ) ^ 2 + (s : ℝ) ^ 2 := by ring
        dsimp [d]; push_cast; linarith
      have hB_mul := mul_lt_mul_of_pos_left hB_lt_sqrt
        (by positivity : 0 < (4 * c ^ 5 / 15) * (s : ℝ) ^ 2)
      have hB_eq : (4 * c ^ 5 / 15) * (s : ℝ) ^ 2 * B =
          (32 / 3 : ℝ) ^ R * (2 * ((R : ℝ) + 1) * (s : ℝ) ^ 2) := by
        dsimp [B]
        rw [show (4 * c ^ 5 / 15) * (s : ℝ) ^ 2 *
              ((32 / 3 : ℝ) ^ R * 30 * ((R : ℝ) + 1) / (4 * c ^ 5)) =
            ((4 * c ^ 5) / (4 * c ^ 5)) * ((32 / 3 : ℝ) ^ R * (2 * ((R : ℝ) + 1) * (s : ℝ) ^ 2))
            by ring, div_self (by positivity), one_mul]
      calc (32 / 3 : ℝ) ^ R * (2 * (d : ℝ))
          ≤ (32 / 3 : ℝ) ^ R * (2 * ((R : ℝ) + 1) * (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ < (4 * c ^ 5 / 15) * (s : ℝ) ^ 2 * Real.sqrt (s : ℝ) := hB_eq ▸ hB_mul
        _ ≤ Real.exp y := hexp_y
        _ ≤ Real.exp (c * (n : ℝ) ^ (α / 2)) := Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_left hrpow_ge hc.le).trans_eq' (by dsimp [y]; ring))
    calc 2 * (d : ℝ) * Real.exp (-c * (n : ℝ) ^ (α / 2))
        = (2 * (d : ℝ)) / Real.exp (c * (n : ℝ) ^ (α / 2)) := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      _ < (2 * (d : ℝ)) / ((32 / 3 : ℝ) ^ R * (2 * (d : ℝ))) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hmul_lt
      _ = (3 / 32 : ℝ) ^ R := by
          rw [mul_comm ((32 / 3 : ℝ) ^ R), div_mul_eq_div_div,
            div_self (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))), one_div,
            ← inv_pow]
          congr 1; norm_num
  obtain ⟨Ω, mΩ, μ, hprob, x, hx, hbad_ge⟩ := thm_6_1_tensor_bad_event_ge hα1 hs1 hC₀_sq_lt
  exact ⟨n, d, Ω, mΩ, μ, hprob, x,
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d → Fin n)), fun z ↦ ‖z‖,
    hn1, hd2, hx, norm_isEuclideanFunctionOf n d, norm_isEuclideanFunction n d,
    id_euclideanSpace_ne_zero (n := n) (d := d) hn1,
    norm_id_euclideanSpace_eq_one (n := n) (d := d) hn1,
    fun z w ↦ by simpa only [one_mul] using abs_norm_sub_norm_le z w,
    hexp_lt.trans_le hbad_ge⟩

/-- Direct negation of the literal conjunction of Theorem 6.1 (`thm:6.1`, `main.tex:465-471`)
obtained from `thm_6_1_literal_false`. -/
theorem thm_6_1_literal_conjunction_false :
    ∀ {α C₀ : ℝ}, 1 ≤ α → α ≤ 2 → 1 < C₀ →
      ∃ K : ℝ, 0 < K ∧ ¬ ∃ c : ℝ, 0 < c ∧
        ∀ (n d : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (x : Fin d → Ω → EuclideanSpace ℝ (Fin n))
          (A : EuclideanSpace ℝ (Fin d → Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d → Fin n))
          (f : EuclideanSpace ℝ (Fin d → Fin n) → ℝ),
          1 ≤ n → 2 ≤ d → IsSimpleRandomTensor μ n d α K x →
          IsEuclideanFunctionOf A f → (∀ z w, |f z - f w| ≤ 1 * ‖z - w‖) →
          (∀ t : ℝ, 0 ≤ t →
            μ.real {ω | t ≤ |f (simpleRandomTensor x ω) -
                Real.sqrt (∫ ω', f (simpleRandomTensor x ω') ^ 2 ∂μ)|} ≤
              2 * Real.exp (-c * min (t ^ 2 / ((d : ℝ) * (n : ℝ) ^ (d - 1) * 1 ^ 2))
                (t ^ α / ((d : ℝ) ^ (α / 2) * (n : ℝ) ^ (((d : ℝ) - 1) * α / 2) * 1 ^ α))) +
                μ.real (goodEvent C₀ x)ᶜ) ∧
          μ.real (goodEvent C₀ x)ᶜ ≤ 2 * (d : ℝ) * Real.exp (-c * (n : ℝ) ^ (α / 2)) := by
  intro α C₀ hα1 hα2 hC₀
  obtain ⟨K, hK, hcounter⟩ := thm_6_1_literal_false hα1 hα2 hC₀
  refine ⟨K, hK, ?_⟩
  rintro ⟨c, hc, hthm⟩
  obtain ⟨n, d, Ω, mΩ, μ, hprob, x, A, f, hn1, hd2, hx, hf_of, _hf, _hA0, _hAnorm, hLip, hgt⟩ :=
    hcounter c hc
  have hle := (hthm n d Ω μ x A f hn1 hd2 hx hf_of hLip).2
  linarith

end Papers.arxiv_2509_03439
