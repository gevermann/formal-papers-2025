module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18796.HaarMoments
public import Papers.arxiv_2507_18796.PRUDecomp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Concentration of small subsystems of parallel-query states (`col:pru_haar`, `col:pru_design`)

This module combines the pointwise Frobenius decomposition (`PRUDecomp.lean`) with single-block
Haar and approximate unitary `2`-design moment bounds (`HaarMoments.lean`, `PageConcentration.lean`)
to prove **Corollary `col:pru_haar`** and **Corollary `col:pru_design`** of `arXiv:2507.18796`
in both expectation and Markov tail-probability forms.

## Main results

* `Papers.arxiv_2507_18796.expected_traceNorm_reducedState_pru_haar_le`,
  `Papers.arxiv_2507_18796.measure_bad_reducedState_pru_haar_le`: **Corollary `col:pru_haar`**.
* `Papers.arxiv_2507_18796.expected_traceNorm_reducedState_pru_design_le`,
  `Papers.arxiv_2507_18796.prob_bad_reducedState_pru_design_le`: **Corollary `col:pru_design`**.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal BigOperators

/-! ### Active-block sum inequality and single-block Haar / unitary `2`-design bounds -/

/-- For any `f : Fin t → ℕ`, the sum of `2^{f(τ)/2}` over active blocks (`f τ ≥ 1`) is at most
`3 * 2^{(∑ τ, f τ) / 2}`. -/
private theorem sum_two_pow_half_active_le {t : ℕ} (f : Fin t → ℕ) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => 1 ≤ f τ), (2 : ℝ) ^ ((f τ : ℝ) / 2) ≤
      3 * (2 : ℝ) ^ (((∑ τ : Fin t, f τ : ℕ) : ℝ) / 2) := by
  let S := Finset.univ.filter (fun τ : Fin t => 1 ≤ f τ)
  let S₁ := S.filter (fun τ : Fin t => f τ = 1)
  let S₂ := S.filter (fun τ : Fin t => f τ ≠ 1)
  have hsplit : ∑ τ ∈ S, (2 : ℝ) ^ ((f τ : ℝ) / 2) =
      ∑ τ ∈ S₁, (2 : ℝ) ^ ((f τ : ℝ) / 2) + ∑ τ ∈ S₂, (2 : ℝ) ^ ((f τ : ℝ) / 2) :=
    (Finset.sum_filter_add_sum_filter_not S (fun τ => f τ = 1) _).symm
  have hS1_sum : S₁.card ≤ ∑ τ : Fin t, f τ := by
    calc
      S₁.card = ∑ _τ ∈ S₁, 1 := by simp
      _ = ∑ τ ∈ S₁, f τ := Finset.sum_congr rfl fun τ hτ => (Finset.mem_filter.mp hτ).2.symm
      _ ≤ ∑ τ : Fin t, f τ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hS1_le : ∑ τ ∈ S₁, (2 : ℝ) ^ ((f τ : ℝ) / 2) ≤
      2 * (2 : ℝ) ^ (((∑ τ : Fin t, f τ : ℕ) : ℝ) / 2) := by
    have hsq_nat : ∀ s : ℕ, s ^ 2 ≤ 2 * 2 ^ s := fun s => by
      induction s with
      | zero => decide
      | succ m ih =>
        rcases le_or_gt m 2 with hm | hm
        · interval_cases m <;> decide
        · calc
            (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
            _ ≤ 2 * (2 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
            _ = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    have h1 : ∑ τ ∈ S₁, (2 : ℝ) ^ ((f τ : ℝ) / 2) = (S₁.card : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      have hcon : ∀ τ ∈ S₁, (2 : ℝ) ^ ((f τ : ℝ) / 2) = (2 : ℝ) ^ ((1 : ℝ) / 2) := fun τ hτ => by
        rw [(Finset.mem_filter.mp hτ).2, Nat.cast_one]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have hsq : ((S₁.card : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤
        (2 * (2 : ℝ) ^ ((S₁.card : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ ((S₁.card : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
      have h21 : (1 : ℝ) / 2 * (2 : ℕ) = 1 := by norm_num
      have h2s : (S₁.card : ℝ) / 2 * (2 : ℕ) = (S₁.card : ℝ) := by push_cast; ring
      rw [h21, h2s, Real.rpow_one, Real.rpow_natCast]
      have hnat : ((S₁.card : ℝ)) ^ 2 ≤ 2 * (2 : ℝ) ^ S₁.card := by exact_mod_cast hsq_nat S₁.card
      nlinarith
    have hle_s : (S₁.card : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ ((S₁.card : ℝ) / 2) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg S₁.card)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)),
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((S₁.card : ℝ) / 2))]
    refine hle_s.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (by exact_mod_cast hS1_sum) (by norm_num)))
      (by norm_num)
  have hS2_ge2 : ∀ τ ∈ S₂, 2 ≤ f τ := fun τ hτ => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
    have h2 := (Finset.mem_filter.mp hτ).2
    omega
  have hge2_ind : ∀ T : Finset (Fin t), (∀ τ ∈ T, 2 ≤ f τ) →
      ∑ τ ∈ T, (2 : ℝ) ^ ((f τ : ℝ) / 2) ≤ (2 : ℝ) ^ (((∑ τ ∈ T, f τ : ℕ) : ℝ) / 2) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha2 : 2 ≤ f a := hT a (Finset.mem_insert_self a T)
      have hT' : ∀ τ ∈ T, 2 ≤ f τ := fun τ hτ => hT τ (Finset.mem_insert_of_mem hτ)
      rcases T.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simp
      · have hsum_ge2 : 2 ≤ ∑ τ ∈ T, f τ :=
          (hT' b hb).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb)
        have hxa : (2 : ℝ) ≤ (2 : ℝ) ^ ((f a : ℝ) / 2) := by
          have h1 : (1 : ℝ) ≤ (f a : ℝ) / 2 := by
            have : (2 : ℝ) ≤ (f a : ℝ) := by exact_mod_cast ha2
            linarith
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤
            2) h1
        have hyT : (2 : ℝ) ≤ (2 : ℝ) ^ (((∑ τ ∈ T, f τ : ℕ) : ℝ) / 2) := by
          have h1 : (1 : ℝ) ≤ ((∑ τ ∈ T, f τ : ℕ) : ℝ) / 2 := by
            have : (2 : ℝ) ≤ ((∑ τ ∈ T, f τ : ℕ) : ℝ) := by exact_mod_cast hsum_ge2
            linarith
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤
            2) h1
        have hprod : (2 : ℝ) ^ ((f a : ℝ) / 2) * (2 : ℝ) ^ (((∑ τ ∈ T, f τ : ℕ) : ℝ) / 2) =
            (2 : ℝ) ^ (((f a + ∑ τ ∈ T, f τ : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        have hih := ih hT'
        nlinarith
  have hS2_le : ∑ τ ∈ S₂, (2 : ℝ) ^ ((f τ : ℝ) / 2) ≤
      (2 : ℝ) ^ (((∑ τ : Fin t, f τ : ℕ) : ℝ) / 2) := by
    refine (hge2_ind S₂ hS2_ge2).trans ?_
    have hle : ∑ τ ∈ S₂, f τ ≤ ∑ τ : Fin t, f τ :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num))
  linarith

/-- Conjugating `ketBra v w` by a unitary matrix `U` equals `ketBra (U v) (U w)`. -/
private theorem unitary_mul_ketBra_mul_conj {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (v w : Cslib.Quantum.Qubits n) :
    (U : Matrix _ _ ℂ) * ketBra v w * (U : Matrix _ _ ℂ)ᴴ =
      ketBra (Cslib.Quantum.unitaryEquiv U v) (Cslib.Quantum.unitaryEquiv U w) := by
  ext x y
  simp only [Matrix.mul_apply, ketBra_apply, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Every unit vector `v : Qubits n` is the image of `ketZero n` under some unitary `V`. -/
private theorem exists_unitary_map_ketZero {n : ℕ} {v : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) :
    ∃ V : Matrix.unitaryGroup (Fin n → Bool) ℂ, Cslib.Quantum.unitaryEquiv V (ketZero n) = v := by
  let ι := Fin n → Bool
  let s : Set ι := {bitZero n}
  let f : ι → Cslib.Quantum.Qubits n := fun _ => v
  have hon : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : a = b := by
      simp only [s, Set.mem_singleton_iff] at ha hb; rw [ha, hb]
    have hsub : (⟨a, ha⟩ : s) = ⟨b, hb⟩ := Subtype.ext hab
    simp [hsub, f, inner_self_eq_norm_sq_to_K, hv]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let U : Matrix ι ι ℂ := Matrix.of fun row col => (b col).ofLp row
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext c₁ c₂
    simpa [U, Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Matrix.one_apply, mul_comm] using (orthonormal_iff_ite.mp b.orthonormal) c₁ c₂
  refine ⟨⟨U, hU⟩, ?_⟩
  ext row
  have h0 : b (bitZero n) = v := by simpa [f] using hb (bitZero n) (Set.mem_singleton _)
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, ketZero_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U,
    Matrix.of_apply, h0]

/-- Continuity of `U ↦ frobNorm (reducedState S (ketBra (U v) (U w)))`. -/
private theorem continuous_frobNorm_reducedState_ketBra {n : ℕ} (S : Finset (Fin n))
    (v w : Cslib.Quantum.Qubits n) :
    Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      frobNorm (reducedState S
        (ketBra (Cslib.Quantum.unitaryEquiv U v) (Cslib.Quantum.unitaryEquiv U w))) := by
  have hc : ∀ (ψ : Cslib.Quantum.Qubits n) (z : Fin n → Bool),
      Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        (Cslib.Quantum.unitaryEquiv U ψ).ofLp z := fun ψ z => by
    have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          (Cslib.Quantum.unitaryEquiv U ψ).ofLp z) =
        fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          ∑ y : Fin n → Bool, (U : Matrix _ _ ℂ) z y * ψ.ofLp y := by
      funext U; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine continuous_finsetSum _ fun y _ => Continuous.mul ?_ continuous_const
    exact ((continuous_apply y).comp
      (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
      continuous_subtype_val
  have hfr : ∀ X : Matrix ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∈ S} → Bool) ℂ,
      frobNorm X = Real.sqrt (frobNormSq X) := fun X => by
    rw [← frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg X)]
  simp_rw [hfr]
  refine Real.continuous_sqrt.comp ?_
  simp_rw [frobNormSq_eq_sum_norm_sq, reducedState_apply, ketBra_apply]
  refine continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ => ?_
  refine (Continuous.norm ?_).pow 2
  exact continuous_finsetSum _ fun b _ => (hc v _).mul (continuous_star.comp (hc w _))

/-- Continuity of `U ↦ frobNorm (reducedState S (pureState (U v)) - maxMixed)`. -/
private theorem continuous_frobNorm_reducedState_sub_maxMixed {n : ℕ} (S : Finset (Fin n))
    (v : Cslib.Quantum.Qubits n) :
    Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      frobNorm (reducedState S (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool)) := by
  have hc : ∀ z : Fin n → Bool,
      Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        (Cslib.Quantum.unitaryEquiv U v).ofLp z := fun z => by
    have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          (Cslib.Quantum.unitaryEquiv U v).ofLp z) =
        fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          ∑ y : Fin n → Bool, (U : Matrix _ _ ℂ) z y * v.ofLp y := by
      funext U; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine continuous_finsetSum _ fun y _ => Continuous.mul ?_ continuous_const
    exact ((continuous_apply y).comp
      (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
      continuous_subtype_val
  have hfr : ∀ X : Matrix ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∈ S} → Bool) ℂ,
      frobNorm X = Real.sqrt (frobNormSq X) := fun X => by
    rw [← frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg X)]
  simp_rw [hfr]
  refine Real.continuous_sqrt.comp ?_
  simp_rw [frobNormSq_eq_sum_norm_sq, Matrix.sub_apply, reducedState_apply,
    Cslib.Quantum.pureState_apply]
  refine continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ => ?_
  refine (Continuous.norm (Continuous.sub ?_ continuous_const)).pow 2
  exact continuous_finsetSum _ fun b _ => (hc _).mul (continuous_star.comp (hc _))

/-- Single-block Haar expected squared Frobenius distance from `maxMixed` for a unit vector `v`. -/
private theorem expected_frobNormSq_sub_maxMixed_unitary_haar_le {n : ℕ} (S : Finset (Fin n))
    {v : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) :
    (∫ U, frobNormSq (reducedState S (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool))
      ∂(haarUnitaryMeasure (Fin n → Bool))) ≤ (2 : ℝ) ^ S.card / (2 : ℝ) ^ n := by
  have : Measure.IsMulRightInvariant (haarUnitaryMeasure (Fin n → Bool)) :=
    isMulRightInvariant_haarUnitary (Fin n → Bool)
  obtain ⟨V, hV⟩ := exists_unitary_map_ketZero hv
  have hrew : (∫ U, frobNormSq (reducedState S
        (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
          maxMixed ({i : Fin n // i ∈ S} → Bool))
      ∂(haarUnitaryMeasure (Fin n → Bool))) =
      ∫ U, frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool))
      ∂(haarUnitaryMeasure (Fin n → Bool)) := by
    have hr := MeasureTheory.integral_mul_right_eq_self (μ := haarUnitaryMeasure (Fin n → Bool))
      (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U)) -
          maxMixed ({i : Fin n // i ∈ S} → Bool))) V
    rw [← hr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [haarState_eq, Cslib.Quantum.unitaryEquiv_mul, hV]
  rw [hrew]
  exact expected_frobNormSq_sub_maxMixed_haar_le S

/-- Every continuous real-valued function on `U(2^n)` is integrable under the Haar measure. -/
private theorem integrable_of_continuous_haar {n : ℕ}
    {f : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ} (hf : Continuous f) :
    Integrable f (haarUnitaryMeasure (Fin n → Bool)) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Jensen bound `∫ f ∂μ ≤ √(∫ f² ∂μ)` for continuous `f` on `unitaryGroup`. -/
private theorem integral_le_sqrt_integral_sq {n : ℕ}
    {f : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ} (hf : Continuous f) :
    (∫ U, f U ∂(haarUnitaryMeasure (Fin n → Bool))) ≤
      Real.sqrt (∫ U, f U ^ 2 ∂(haarUnitaryMeasure (Fin n → Bool))) := by
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  let μ := haarUnitaryMeasure (Fin n → Bool)
  have hint : Integrable f μ := integrable_of_continuous_haar hf
  have hint2 : Integrable (fun U => f U ^ 2) μ := integrable_of_continuous_haar (hf.pow 2)
  set m := ∫ U, f U ∂μ
  have hvar : 0 ≤ ∫ U, (f U - m) ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg _
  have hexp : ∫ U, (f U - m) ^ 2 ∂μ = (∫ U, f U ^ 2 ∂μ) - m ^ 2 := by
    have h1 : (fun U => (f U - m) ^ 2) = fun U => (f U ^ 2 - (2 * m) * f U) + m ^ 2 := by
      funext U; ring
    have hint_sub : Integrable (fun U => f U ^ 2 - (2 * m) * f U) μ :=
      hint2.sub (hint.const_mul (2 * m))
    rw [h1, integral_add hint_sub (integrable_const (m ^ 2)),
      integral_sub hint2 (hint.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [smul_eq_mul, MeasureTheory.probReal_univ, one_mul, m]
    ring
  have hsq : m ^ 2 ≤ ∫ U, f U ^ 2 ∂μ := by linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Discrete Jensen bound `E.expectReal f ≤ √(E.expectReal (f^2))`. -/
private theorem expectReal_le_sqrt_expectReal_sq {n : ℕ} (E : UnitaryEnsemble n)
    {f : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ} :
    E.expectReal f ≤ Real.sqrt (E.expectReal fun U => f U ^ 2) := by
  have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
    have h := E.weight.tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
  set m := E.expectReal f
  have hvar : 0 ≤ ∑ i : E.Index, (E.weight i).toReal * (f (E.unitary i) - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hexp : ∑ i : E.Index, (E.weight i).toReal * (f (E.unitary i) - m) ^ 2 =
      E.expectReal (fun U => f U ^ 2) - m ^ 2 := by
    have hterm : ∀ i : E.Index, (E.weight i).toReal * (f (E.unitary i) - m) ^ 2 =
        (E.weight i).toReal * f (E.unitary i) ^ 2 -
          2 * m * ((E.weight i).toReal * f (E.unitary i)) +
          (E.weight i).toReal * m ^ 2 := fun i => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum1, one_mul]
    rw [UnitaryEnsemble.expectReal_eq]
    have hm : ∑ i : E.Index, (E.weight i).toReal * f (E.unitary i) = m :=
      (UnitaryEnsemble.expectReal_eq E f).symm
    rw [hm]
    ring
  have hsq : m ^ 2 ≤ E.expectReal (fun U => f U ^ 2) := by linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Single-block Haar expected Frobenius distance from `maxMixed` for any unit vector `v`. -/
private theorem expected_frobNorm_sub_maxMixed_unitary_haar_le {n : ℕ} (S : Finset (Fin n))
    {v : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) :
    (∫ U, frobNorm (reducedState S (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool))
      ∂(haarUnitaryMeasure (Fin n → Bool))) ≤
      (2 : ℝ) ^ ((S.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) := by
  have h1 := integral_le_sqrt_integral_sq (continuous_frobNorm_reducedState_sub_maxMixed S v)
  simp_rw [frobNorm_sq] at h1
  refine h1.trans ((Real.sqrt_le_sqrt (expected_frobNormSq_sub_maxMixed_unitary_haar_le S hv)).trans
    (le_of_eq ?_))
  rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

/-- Single-block Haar expected Frobenius norm of orthogonal cross term `Tr_{Sᶜ}(U |v⟩⟨w| U†)`. -/
private theorem expected_frobNorm_orth_unitary_haar_le {n : ℕ} (S : Finset (Fin n))
    {v w : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (horth : inner ℂ v w = 0) :
    (∫ U, frobNorm (reducedState S
        (ketBra (Cslib.Quantum.unitaryEquiv U v) (Cslib.Quantum.unitaryEquiv U w)))
      ∂(haarUnitaryMeasure (Fin n → Bool))) ≤
      (2 : ℝ) ^ ((S.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) := by
  have h1 := integral_le_sqrt_integral_sq (continuous_frobNorm_reducedState_ketBra S v w)
  simp_rw [frobNorm_sq] at h1
  refine h1.trans ((Real.sqrt_le_sqrt
    (expected_frobNormSq_reducedState_orth_haar S hv hw horth)).trans (le_of_eq ?_))
  rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

/-- Single-block approximate unitary `2`-design expected Frobenius distance from `maxMixed`. -/
private theorem expect_frobNorm_sub_maxMixed_unitary_design_le {n : ℕ}
    {E : UnitaryEnsemble n} {ε : ℝ} (hε : 0 ≤ ε) (hE : IsApproxUnitaryDesign E 2 ε)
    (S : Finset (Fin n)) {v : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) :
    E.expectReal (fun U =>
        frobNorm (reducedState S (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
          maxMixed ({i : Fin n // i ∈ S} → Bool))) ≤
      (2 : ℝ) ^ ((S.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
  have h1 := expectReal_le_sqrt_expectReal_sq E (f := fun U =>
      frobNorm (reducedState S (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool)))
  simp_rw [frobNorm_sq] at h1
  have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
    have h := E.weight.tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
  have hcard : (Fintype.card ({i : Fin n // i ∈ S} → Bool) : ℝ) = (2 : ℝ) ^ S.card := by
    simp [Fintype.card_bool]
  have hsq_eq : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      frobNormSq (reducedState S (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool)) =
      frobNormSq (reducedState S ((U : Matrix _ _ ℂ) * ketBra v v * (U : Matrix _ _ ℂ)ᴴ)) -
        ((2 : ℝ) ^ S.card)⁻¹ := fun U => by
    have hdm := isDensityMatrix_reducedState S
      (Cslib.Quantum.isDensityMatrix_pureState
        (by rw [(Cslib.Quantum.unitaryEquiv U).norm_map, hv]))
    rw [frobNormSq_sub_maxMixed hdm.posSemidef.isHermitian hdm.trace_eq_one, hcard,
      unitary_mul_ketBra_mul_conj, ketBra_self, frobNormSq_eq_re_trace_conjTranspose_mul,
      hdm.posSemidef.isHermitian.eq]
  have hexp_sq : E.expectReal (fun U =>
      frobNormSq (reducedState S (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool))) ≤ (2 : ℝ) ^ S.card / (2 : ℝ) ^ n + ε := by
    have hL : E.expectReal (fun U =>
        frobNormSq (reducedState S (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
          maxMixed ({i : Fin n // i ∈ S} → Bool))) =
        E.expectReal (fun U =>
          frobNormSq (reducedState S ((U : Matrix _ _ ℂ) * ketBra v v * (U : Matrix _ _ ℂ)ᴴ))) -
          ((2 : ℝ) ^ S.card)⁻¹ := by
      rw [UnitaryEnsemble.expectReal_eq, UnitaryEnsemble.expectReal_eq]
      simp_rw [hsq_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    have hR : (∫ U, frobNormSq (reducedState S
            ((U : Matrix _ _ ℂ) * ketBra v v * (U : Matrix _ _ ℂ)ᴴ))
          ∂(haarUnitaryMeasure (Fin n → Bool))) - ((2 : ℝ) ^ S.card)⁻¹ =
        ∫ U, frobNormSq (reducedState S
          (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U v)) -
            maxMixed ({i : Fin n // i ∈ S} → Bool))
          ∂(haarUnitaryMeasure (Fin n → Bool)) := by
      have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
        isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
      have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
        isProbabilityMeasure_haarUnitary (Fin n → Bool)
      have hint : Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          frobNormSq (reducedState S ((U : Matrix _ _ ℂ) * ketBra v v * (U : Matrix _ _ ℂ)ᴴ)))
          (haarUnitaryMeasure (Fin n → Bool)) := by
        have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            frobNormSq (reducedState S ((U : Matrix _ _ ℂ) * ketBra v v * (U : Matrix _ _ ℂ)ᴴ))
              := by
          simp_rw [unitary_mul_ketBra_mul_conj, ← frobNorm_sq]
          exact (continuous_frobNorm_reducedState_ketBra S v v).pow 2
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hsq_eq]
      rw [integral_sub hint (integrable_const _)]
      simp [integral_const]
    have hdes := expect_frobNormSq_reducedState_ketBra_le_of_approxUnitaryDesign hE S hv hv
    have hhaar := expected_frobNormSq_sub_maxMixed_unitary_haar_le S hv
    linarith
  have hle_prod : (2 : ℝ) ^ S.card / (2 : ℝ) ^ n + ε ≤
    (2 : ℝ) ^ S.card * (ε + ((2 : ℝ) ^ n)⁻¹) := by
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
    rw [div_eq_mul_inv, mul_add]
    nlinarith
  refine h1.trans ((Real.sqrt_le_sqrt (hexp_sq.trans hle_prod)).trans (le_of_eq ?_))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((2 : ℝ) ^ S.card), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

/-- Single-block approximate unitary `2`-design expected Frobenius norm of orthogonal cross term. -/
private theorem expect_frobNorm_orth_unitary_design_le {n : ℕ}
    {E : UnitaryEnsemble n} {ε : ℝ} (hε : 0 ≤ ε) (hE : IsApproxUnitaryDesign E 2 ε)
    (S : Finset (Fin n)) {v w : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (horth : inner ℂ v w = 0) :
    E.expectReal (fun U =>
        frobNorm (reducedState S
          (ketBra (Cslib.Quantum.unitaryEquiv U v) (Cslib.Quantum.unitaryEquiv U w)))) ≤
      (2 : ℝ) ^ ((S.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
  have h1 := expectReal_le_sqrt_expectReal_sq E (f := fun U =>
      frobNorm (reducedState S
        (ketBra (Cslib.Quantum.unitaryEquiv U v) (Cslib.Quantum.unitaryEquiv U w))))
  simp_rw [frobNorm_sq] at h1
  have hdes := expect_frobNormSq_reducedState_ketBra_le_of_approxUnitaryDesign hE S hv hw
  simp_rw [unitary_mul_ketBra_mul_conj] at hdes
  have hhaar := expected_frobNormSq_reducedState_orth_haar S hv hw horth
  have hle_prod : (2 : ℝ) ^ S.card / (2 : ℝ) ^ n + ε ≤
    (2 : ℝ) ^ S.card * (ε + ((2 : ℝ) ^ n)⁻¹) := by
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
    rw [div_eq_mul_inv, mul_add]
    nlinarith
  have hexp_le : E.expectReal (fun U =>
      frobNormSq (reducedState S
        (ketBra (Cslib.Quantum.unitaryEquiv U v) (Cslib.Quantum.unitaryEquiv U w)))) ≤
      (2 : ℝ) ^ S.card * (ε + ((2 : ℝ) ^ n)⁻¹) := by linarith
  refine h1.trans ((Real.sqrt_le_sqrt hexp_le).trans (le_of_eq ?_))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((2 : ℝ) ^ S.card), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

/-! ### Corollaries `col:pru_haar` and `col:pru_design` -/

/-- **Corollary `col:pru_haar` (expectation form)** (`main.tex` L818):
for a `(t * n)`-qubit state `ψ` admitting a `RecursiveSchmidtDecomp` of rank `r` and any
`k`-qubit subsystem `A` (`k = A.card`),
`𝔼_U[‖ρ_A(U) - 2⁻ᵏ I‖₁] ≤ 3 * (r + 1) * 2^k / √(2^n)`. -/
theorem expected_traceNorm_reducedState_pru_haar_le {t n r : ℕ}
    {ψ : Cslib.Quantum.Qubits (t * n)} (D : RecursiveSchmidtDecomp t n r ψ)
    (A : Finset (Fin (t * n))) :
    (∫ U, (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm
      ∂(haarUnitaryMeasure (Fin n → Bool))) ≤
      3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card / Real.sqrt ((2 : ℝ) ^ n) := by
  let μ := haarUnitaryMeasure (Fin n → Bool)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_haarUnitary (Fin n → Bool)
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have hcard : (Fintype.card ({w : Fin (t * n) // w ∈ A} → Bool) : ℝ) = (2 : ℝ) ^ A.card := by
    simp [Fintype.card_bool]
  have htn_le : ∀ U, (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ≤
      (2 : ℝ) ^ ((A.card : ℝ) / 2) *
        frobNorm (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) := fun U => by
    have h1 := traceNorm_le_sqrt_card_mul_frobNorm
      (reducedState A (parallelQueryState t U ψ) - maxMixed ({w : Fin (t * n) // w ∈ A} → Bool))
    rw [hcard, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      at h1
    simpa [mul_comm, div_eq_mul_inv] using h1
  let rhsF (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : ℝ :=
    (∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
        frobNorm (reducedState (copySlice A τ)
          (Cslib.Quantum.pureState
            (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
          maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) +
    (∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
      ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
        rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
          rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
          frobNorm (reducedState (copySlice A τ)
            (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
              (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b))))))
  have hint_diag : ∀ i τ, Integrable (fun U =>
      frobNorm (reducedState (copySlice A τ)
        (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
        maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) μ := fun i τ =>
    (continuous_frobNorm_reducedState_sub_maxMixed _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_off : ∀ τ q a b, Integrable (fun U =>
      frobNorm (reducedState (copySlice A τ)
        (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
          (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b)))))) μ :=
    fun τ q a b => (continuous_frobNorm_reducedState_ketBra _ _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable rhsF μ := by
    refine Integrable.add ?_ ?_
    · exact integrable_finsetSum _ fun i _ =>
        (integrable_finsetSum _ fun τ _ => hint_diag i τ).const_mul _
    · exact integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun q _ =>
        integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
          (hint_off τ q a b).const_mul _
  have hsum_active : ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
      (2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2) ≤ 3 * (2 : ℝ) ^ ((A.card : ℝ) / 2) := by
    have hflt : Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty) =
        Finset.univ.filter (fun τ : Fin t => 1 ≤ (copySlice A τ).card) := by
      ext τ; simp [Finset.nonempty_iff_ne_empty]
    rw [hflt, ← sum_card_copySlice A]
    exact sum_two_pow_half_active_le (fun τ => (copySlice A τ).card)
  have hint_rhs_le : ∫ U, rhsF U ∂μ ≤
      3 * ((r : ℝ) + 1) * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) := by
    dsimp only [rhsF]
    rw [integral_add
      (integrable_finsetSum _ fun i _ =>
        (integrable_finsetSum _ fun τ _ => hint_diag i τ).const_mul _)
      (integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun q _ =>
        integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
          (hint_off τ q a b).const_mul _)]
    have hD_int : ∫ U, (∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
            frobNorm (reducedState (copySlice A τ)
              (Cslib.Quantum.pureState
                (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
              maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) ∂μ ≤
        3 * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) := by
      rw [integral_finsetSum _ fun i _ =>
        (integrable_finsetSum _ fun τ _ => hint_diag i τ).const_mul _]
      calc
        ∑ i : Fin t → Fin r, ∫ U, (‖D.coeff i‖ ^ 2 *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              frobNorm (reducedState (copySlice A τ)
                (Cslib.Quantum.pureState
                  (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
                maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) ∂μ
            = ∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
                  ∫ U, frobNorm (reducedState (copySlice A τ)
                    (Cslib.Quantum.pureState
                      (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
                    maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool)) ∂μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, integral_finsetSum _ fun τ _ => hint_diag i τ]
        _ ≤ ∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
                (2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun τ _ =>
              expected_frobNorm_sub_maxMixed_unitary_haar_le (copySlice A τ) (D.norm_vec _ _))
            (sq_nonneg _)
        _ = (∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              (2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2)) / Real.sqrt ((2 : ℝ) ^ n) := by
          rw [← Finset.sum_mul, D.sum_norm_sq, one_mul, ← Finset.sum_div]
        _ ≤ 3 * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) :=
          div_le_div_of_nonneg_right hsum_active (Real.sqrt_nonneg _)
    have hO_int : ∫ U, (∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
          ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
            rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
              rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
              frobNorm (reducedState (copySlice A τ)
                (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                  (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b)))))) ∂μ ≤
        3 * (r : ℝ) * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) := by
      rw [integral_finsetSum _ fun τ _ => integrable_finsetSum _ fun q _ =>
        integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
          (hint_off τ q a b).const_mul _]
      calc
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
            ∫ U, (∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
              rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                frobNorm (reducedState (copySlice A τ)
                  (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                    (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b)))))) ∂μ
            = ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
                ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
                  rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                    rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                    ∫ U, frobNorm (reducedState (copySlice A τ)
                      (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                        (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ :=
                          τ) q b))))) ∂μ := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ =>
            integrable_finsetSum _ fun b _ => (hint_off τ q a b).const_mul _]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [integral_finsetSum _ fun a _ =>
            integrable_finsetSum _ fun b _ => (hint_off τ q a b).const_mul _]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finsetSum _ fun b _ => (hint_off τ q a b).const_mul _]
          refine Finset.sum_congr rfl fun b _ => integral_const_mul _ _
        _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
                rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                  rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                  ((2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n)) := by
          refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
          refine mul_le_mul_of_nonneg_left
            (expected_frobNorm_orth_unitary_haar_le (copySlice A τ) (D.norm_vec _ _)
              (D.norm_vec _ _) (D.orth_vec τ _ _
                (fun j => by rw [snocBranch_lt _ _ _ j.isLt, snocBranch_lt _ _ _ j.isLt])
                (by rw [snocBranch_last,
                  snocBranch_last]; exact Ne.symm (Finset.mem_filter.mp hb).2)))
            (mul_nonneg (rsdPrefixNorm_nonneg _ _ _) (rsdPrefixNorm_nonneg _ _ _))
        _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              (r : ℝ) * ((2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n)) := by
          refine Finset.sum_le_sum fun τ _ => ?_
          simp_rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_rsdPrefixNorm_mul_le D τ) (by positivity)
        _ = (r : ℝ) * (∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              (2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2)) / Real.sqrt ((2 : ℝ) ^ n) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
        _ ≤ 3 * (r : ℝ) * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_active (Nat.cast_nonneg r)
          exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hadd_eq : 3 * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) +
        3 * (r : ℝ) * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) =
        3 * ((r : ℝ) + 1) * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n) := by ring
    linarith
  have hpow2 : (2 : ℝ) ^ ((A.card : ℝ) / 2) * (2 : ℝ) ^ ((A.card : ℝ) / 2) = (2 : ℝ) ^ A.card := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
    congr 1; ring
  calc
    ∫ U, (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ∂μ
        ≤ ∫ U, (2 : ℝ) ^ ((A.card : ℝ) / 2) * rhsF U ∂μ := by
      refine integral_mono
        ((continuous_traceNorm_reducedState_parallelQuery D A).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hint_rhs.const_mul _) fun U => ?_
      exact (htn_le U).trans (mul_le_mul_of_nonneg_left
        (frobNorm_reducedState_parallelQuery_sub_maxMixed_le D U A) (by positivity))
    _ = (2 : ℝ) ^ ((A.card : ℝ) / 2) * ∫ U, rhsF U ∂μ := integral_const_mul _ _
    _ ≤ (2 : ℝ) ^ ((A.card : ℝ) / 2) *
          (3 * ((r : ℝ) + 1) * (2 : ℝ) ^ ((A.card : ℝ) / 2) / Real.sqrt ((2 : ℝ) ^ n)) :=
      mul_le_mul_of_nonneg_left hint_rhs_le (by positivity)
    _ = 3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card / Real.sqrt ((2 : ℝ) ^ n) := by
      rw [← mul_div_assoc]; congr 1; rw [← hpow2]; ring

/-- **Corollary `col:pru_haar` (Markov concentration form)** (`main.tex` L766):
for any `(t * n)`-qubit state `ψ` admitting a `RecursiveSchmidtDecomp` of rank `r`, any subsystem
`A` of size `k = A.card`, and any `δ > 0`,
`Pr_{U ~ Haar}[‖ρ_A(U) - 2⁻ᵏ I‖₁ > δ] ≤ 3 * (r + 1) * 2^k / (√(2^n) * δ)`. -/
theorem measure_bad_reducedState_pru_haar_le {t n r : ℕ}
    {ψ : Cslib.Quantum.Qubits (t * n)} (D : RecursiveSchmidtDecomp t n r ψ)
    (A : Finset (Fin (t * n))) {δ : ℝ} (hδ : 0 < δ) :
    (haarUnitaryMeasure (Fin n → Bool)).real
        {U : Matrix.unitaryGroup (Fin n → Bool) ℂ |
          δ < (reducedState A (parallelQueryState t U ψ) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm} ≤
      3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card / (Real.sqrt ((2 : ℝ) ^ n) * δ) := by
  let μ := haarUnitaryMeasure (Fin n → Bool)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_haarUnitary (Fin n → Bool)
  let g : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ := fun U =>
    (reducedState A (parallelQueryState t U ψ) -
      maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm
  have hg_cont : Continuous g := continuous_traceNorm_reducedState_parallelQuery D A
  let S_bad : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) := {U | δ < g U}
  have hmeas : MeasurableSet S_bad := (isOpen_lt continuous_const hg_cont).measurableSet
  have hmarkov : δ * μ.real S_bad ≤ ∫ U, g U ∂μ := by
    have hpt : ∀ U, S_bad.indicator (fun _ => δ) U ≤ g U := fun U => by
      by_cases hU : U ∈ S_bad
      · rw [Set.indicator_of_mem hU]; exact hU.le
      · rw [Set.indicator_of_notMem hU]; exact Matrix.traceNorm_nonneg _
    have hint_g : Integrable g μ := integrable_of_continuous_haar hg_cont
    have hint_ind : Integrable (S_bad.indicator fun _ => δ) μ :=
      (integrable_const δ).indicator hmeas
    have hle := integral_mono hint_ind hint_g hpt
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm] at hle
    exact hle
  have hexp := expected_traceNorm_reducedState_pru_haar_le D A
  have h1 := (le_div_iff₀' hδ).mpr (hmarkov.trans hexp)
  exact h1.trans_eq (by rw [div_div])

/-- **Corollary `col:pru_design` (expectation form)** (`main.tex` L822):
for an `ε`-approximate unitary `2`-design `E` on `n` qubits, a `(t * n)`-qubit state `ψ` with
`RecursiveSchmidtDecomp` of rank `r`, and any `k`-qubit subsystem `A` (`k = A.card`),
`𝔼_i[‖ρ_A(U_i) - 2⁻ᵏ I‖₁] ≤ 3 * (r + 1) * 2^k * √(ε + 2⁻ⁿ)`. -/
theorem expected_traceNorm_reducedState_pru_design_le {t n r : ℕ}
    {E : UnitaryEnsemble n} {ε : ℝ} (hε : 0 ≤ ε) (hE : IsApproxUnitaryDesign E 2 ε)
    {ψ : Cslib.Quantum.Qubits (t * n)} (D : RecursiveSchmidtDecomp t n r ψ)
    (A : Finset (Fin (t * n))) :
    E.expectReal (fun U =>
        (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm) ≤
      3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
  have hcard : (Fintype.card ({w : Fin (t * n) // w ∈ A} → Bool) : ℝ) = (2 : ℝ) ^ A.card := by
    simp [Fintype.card_bool]
  have htn_le : ∀ U, (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ≤
      (2 : ℝ) ^ ((A.card : ℝ) / 2) *
        frobNorm (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) := fun U => by
    have h1 := traceNorm_le_sqrt_card_mul_frobNorm
      (reducedState A (parallelQueryState t U ψ) - maxMixed ({w : Fin (t * n) // w ∈ A} → Bool))
    rw [hcard, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      at h1
    simpa [mul_comm, div_eq_mul_inv] using h1
  have hsum_active : ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
      (2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2) ≤ 3 * (2 : ℝ) ^ ((A.card : ℝ) / 2) := by
    have hflt : Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty) =
        Finset.univ.filter (fun τ : Fin t => 1 ≤ (copySlice A τ).card) := by
      ext τ; simp [Finset.nonempty_iff_ne_empty]
    rw [hflt, ← sum_card_copySlice A]
    exact sum_two_pow_half_active_le (fun τ => (copySlice A τ).card)
  let rhsF (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : ℝ :=
    (∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
        frobNorm (reducedState (copySlice A τ)
          (Cslib.Quantum.pureState
            (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
          maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) +
    (∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
      ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
        rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
          rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
          frobNorm (reducedState (copySlice A τ)
            (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
              (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b))))))
  have hexp_rhs : E.expectReal rhsF ≤
      3 * ((r : ℝ) + 1) * (2 : ℝ) ^ ((A.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
    rw [UnitaryEnsemble.expectReal_eq]
    simp_rw [rhsF, mul_add, Finset.sum_add_distrib]
    have hD_part : (∑ idx : E.Index, (E.weight idx).toReal *
          ∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              frobNorm (reducedState (copySlice A τ)
                (Cslib.Quantum.pureState
                  (Cslib.Quantum.unitaryEquiv (E.unitary idx) (D.vec τ (branchPrefix i τ)))) -
                maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) ≤
        3 * (2 : ℝ) ^ ((A.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
      have hswap : (∑ idx : E.Index, (E.weight idx).toReal *
            ∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
                frobNorm (reducedState (copySlice A τ)
                  (Cslib.Quantum.pureState
                    (Cslib.Quantum.unitaryEquiv (E.unitary idx) (D.vec τ (branchPrefix i τ)))) -
                  maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) =
          ∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              E.expectReal (fun U =>
                frobNorm (reducedState (copySlice A τ)
                  (Cslib.Quantum.pureState
                    (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
                  maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) := by
        simp_rw [UnitaryEnsemble.expectReal_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun idx _ => by ring
      rw [hswap]
      calc
        ∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              E.expectReal (fun U =>
                frobNorm (reducedState (copySlice A τ)
                  (Cslib.Quantum.pureState
                    (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
                  maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool)))
            ≤ ∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
                ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
                  (2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun τ _ =>
              expect_frobNorm_sub_maxMixed_unitary_design_le hε hE (copySlice A τ) (D.norm_vec _ _))
            (sq_nonneg _)
        _ = (∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              (2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2)) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
          rw [← Finset.sum_mul, D.sum_norm_sq, one_mul, ← Finset.sum_mul]
        _ ≤ 3 * (2 : ℝ) ^ ((A.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_right hsum_active (Real.sqrt_nonneg _)
    have hO_part : (∑ idx : E.Index, (E.weight idx).toReal *
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
            ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
              rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                frobNorm (reducedState (copySlice A τ)
                  (ketBra (Cslib.Quantum.unitaryEquiv (E.unitary idx)
                      (D.vec τ (snocBranch (τ := τ) q a)))
                    (Cslib.Quantum.unitaryEquiv (E.unitary idx)
                      (D.vec τ (snocBranch (τ := τ) q b)))))) ≤
        3 * (r : ℝ) * (2 : ℝ) ^ ((A.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
      have hswap : (∑ idx : E.Index, (E.weight idx).toReal *
            ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
                rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                  rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                  frobNorm (reducedState (copySlice A τ)
                    (ketBra (Cslib.Quantum.unitaryEquiv (E.unitary idx)
                        (D.vec τ (snocBranch (τ := τ) q a)))
                      (Cslib.Quantum.unitaryEquiv (E.unitary idx)
                        (D.vec τ (snocBranch (τ := τ) q b)))))) =
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
            ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
              rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                E.expectReal (fun U =>
                  frobNorm (reducedState (copySlice A τ)
                    (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                      (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b)))))) := by
        simp_rw [UnitaryEnsemble.expectReal_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun idx _ => by ring
      rw [hswap]
      calc
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
            ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
              rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                E.expectReal (fun U =>
                  frobNorm (reducedState (copySlice A τ)
                    (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                      (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b))))))
            ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
                ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
                  rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                    rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                    ((2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2) *
                      Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹)) := by
          refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
          refine mul_le_mul_of_nonneg_left
            (expect_frobNorm_orth_unitary_design_le hε hE (copySlice A τ) (D.norm_vec _ _)
              (D.norm_vec _ _) (D.orth_vec τ _ _
                (fun j => by rw [snocBranch_lt _ _ _ j.isLt, snocBranch_lt _ _ _ j.isLt])
                (by rw [snocBranch_last,
                  snocBranch_last]; exact Ne.symm (Finset.mem_filter.mp hb).2)))
            (mul_nonneg (rsdPrefixNorm_nonneg _ _ _) (rsdPrefixNorm_nonneg _ _ _))
        _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              (r : ℝ) * ((2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2) *
                Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹)) := by
          refine Finset.sum_le_sum fun τ _ => ?_
          simp_rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_rsdPrefixNorm_mul_le D τ) (by positivity)
        _ = (r : ℝ) * (∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
              (2 : ℝ) ^ (((copySlice A τ).card : ℝ) / 2)) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
          simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ 3 * (r : ℝ) * (2 : ℝ) ^ ((A.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_active (Nat.cast_nonneg r)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hpow2 : (2 : ℝ) ^ ((A.card : ℝ) / 2) * (2 : ℝ) ^ ((A.card : ℝ) / 2) = (2 : ℝ) ^ A.card := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
    congr 1; ring
  calc
    E.expectReal (fun U => (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm)
        ≤ (2 : ℝ) ^ ((A.card : ℝ) / 2) * E.expectReal rhsF := by
      rw [UnitaryEnsemble.expectReal_eq, UnitaryEnsemble.expectReal_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun idx _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((htn_le (E.unitary idx)).trans
        (mul_le_mul_of_nonneg_left
          (frobNorm_reducedState_parallelQuery_sub_maxMixed_le D (E.unitary idx) A)
          (by positivity))) ENNReal.toReal_nonneg
    _ ≤ (2 : ℝ) ^ ((A.card : ℝ) / 2) *
          (3 * ((r : ℝ) + 1) * (2 : ℝ) ^ ((A.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹)) :=
      mul_le_mul_of_nonneg_left hexp_rhs (by positivity)
    _ = 3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
      have : (2 : ℝ) ^ ((A.card : ℝ) / 2) *
          (3 * ((r : ℝ) + 1) * (2 : ℝ) ^ ((A.card : ℝ) / 2) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹)) =
          3 * ((r : ℝ) + 1) * ((2 : ℝ) ^ ((A.card : ℝ) / 2) * (2 : ℝ) ^ ((A.card : ℝ) / 2)) *
            Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by ring
      rw [this, hpow2]

/-- **Corollary `col:pru_design` (Markov concentration form)** (`main.tex` L822):
for an `ε`-approximate unitary `2`-design `E` on `n` qubits, a `(t * n)`-qubit state `ψ` with
`RecursiveSchmidtDecomp` of rank `r`, any `k`-qubit subsystem `A` (`k = A.card`), and any `δ > 0`,
`Pr_i[‖ρ_A(U_i) - 2⁻ᵏ I‖₁ > δ] ≤ 3 * (r + 1) * 2^k * √(ε + 2⁻ⁿ) / δ`. -/
theorem prob_bad_reducedState_pru_design_le {t n r : ℕ}
    {E : UnitaryEnsemble n} {ε : ℝ} (hε : 0 ≤ ε) (hE : IsApproxUnitaryDesign E 2 ε)
    {ψ : Cslib.Quantum.Qubits (t * n)} (D : RecursiveSchmidtDecomp t n r ψ)
    (A : Finset (Fin (t * n))) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i ∈ Finset.univ.filter (fun i : E.Index =>
        δ < (reducedState A (parallelQueryState t (E.unitary i) ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm),
      (E.weight i).toReal ≤
      3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
  classical
  let bad := Finset.univ.filter (fun i : E.Index =>
    δ < (reducedState A (parallelQueryState t (E.unitary i) ψ) -
      maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm)
  have hmarkov : δ * ∑ i ∈ bad, (E.weight i).toReal ≤
      E.expectReal (fun U => (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm) := by
    rw [UnitaryEnsemble.expectReal_eq, Finset.mul_sum]
    calc
      ∑ i ∈ bad, δ * (E.weight i).toReal
          ≤ ∑ i ∈ bad, (E.weight i).toReal *
              (reducedState A (parallelQueryState t (E.unitary i) ψ) -
                maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hlt := (Finset.mem_filter.mp hi).2
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hlt.le ENNReal.toReal_nonneg
      _ ≤ ∑ i : E.Index, (E.weight i).toReal *
            (reducedState A (parallelQueryState t (E.unitary i) ψ) -
              maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm :=
        Finset.sum_le_univ_sum_of_nonneg fun i =>
          mul_nonneg ENNReal.toReal_nonneg (Matrix.traceNorm_nonneg _)
  exact (le_div_iff₀' hδ).mpr
    (hmarkov.trans (expected_traceNorm_reducedState_pru_design_le hε hE D A))

end Papers.arxiv_2507_18796
