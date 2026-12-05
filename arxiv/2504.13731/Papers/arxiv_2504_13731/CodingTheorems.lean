module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Fanhui Meng, Xiao Ma,
   "Systematic Bernoulli Generator Matrix Codes", arXiv:2504.13731 (v1),
   https://arxiv.org/abs/2504.13731. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2504_13731.Assortativity
public import Papers.arxiv_2504_13731.BIOSChannel
public import Papers.arxiv_2504_13731.BlockDecoding
public import Papers.arxiv_2504_13731.FiniteLengthBounds
public import Papers.arxiv_2504_13731.PartialErrorExponent
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.InformationTheory.Coding.RowOperations
import TauCeti.InformationTheory.Coding.Systematic.RowReduction
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coding Theorems for Systematic BGM and BPC Codes

Formalization of the ensemble IOWEF/BPC weight enumerator identities (Section V-A, eqs. (40) and
(42)) and Theorem 1 (`\label{general_theorem}`, Section II-B) for Wang, Meng, and Ma,
"Systematic Bernoulli Generator Matrix Codes" (`arXiv:2504.13731v1`).

## Main declarations

- **Ensemble IOWEF & BPC weight enumerator (Section V-A)**: `ensembleIOWEF`,
  `ensembleBPCWeightEnum`, `expectation_matrixIOWEF`, `eval₂_ensembleIOWEF_X_zero`,
  `expectation_bpcWeightEnum`.
- **Theorem 1 (`\label{general_theorem}`, Section II-B)**: `coset_codeword_uniform`,
  `coset_codeword_pairwise_indep`, `frameErrorRate_coset_eq_linear`,
  `frameErrorRate_ge_half_of_rank_lt`, `exists_sysMatrix_eq_frameErrorRate_of_rank_eq`,
  `general_theorem`, `general_theorem_fromCols`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2504_13731

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

lemma condFrameError_def {M Z : Type*} [MeasurableSpace Z] (μ : MeasureTheory.Measure Z)
    (W : M → Z → ℝ) (dec : Z → M) (m : M) :
    condFrameError μ W dec m = ∫ z, ({z : Z | dec z ≠ m}).indicator (W m) z ∂μ := rfl

lemma frameErrorRate_def {M Z : Type*} [Fintype M] [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (W : M → Z → ℝ) (dec : Z → M) :
    frameErrorRate μ W dec = (∑ m : M, condFrameError μ W dec m) / (Fintype.card M : ℝ) := rfl

lemma bernoulliVectorPMF_eq_of_eq (n : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p = q) :
    bernoulliVectorPMF n p hp0 hp1 = bernoulliVectorPMF n q hq0 hq1 := by
  subst hpq; rfl

lemma exists_le_of_pmf_filtered {α : Type*} [Fintype α] (p : PMF α)
    {P : α → Prop} [DecidablePred P] {f : α → ℝ} (hf_nn : ∀ a, 0 ≤ f a)
    {δ B : ℝ} (hδ0 : 0 < δ) (hsum_P : δ ≤ ∑ a, if P a then (p a).toReal else 0)
    (havg : ∑ a, (p a).toReal * f a ≤ δ * B) : ∃ a, P a ∧ f a ≤ B := by
  by_contra hno; push Not at hno
  have hpos : ∃ a₀, P a₀ ∧ 0 < (p a₀).toReal := by
    by_contra h0; push Not at h0
    have hz : ∑ a, (if P a then (p a).toReal else 0) = 0 := Finset.sum_eq_zero fun a _ ↦ by
      split_ifs with ha <;> [exact le_antisymm (h0 a ha) ENNReal.toReal_nonneg; rfl]
    linarith
  obtain ⟨a₀, ha₀P, ha₀⟩ := hpos
  have hsum_nn : 0 ≤ ∑ a, (p a).toReal * f a :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn a)
  have hB_nn : 0 ≤ B := by nlinarith
  have hB : 0 < B := by
    by_contra hBle; push Not at hBle
    have hB0 : B = 0 := le_antisymm hBle hB_nn
    have hpos_sum : 0 < ∑ a, (p a).toReal * f a :=
      lt_of_lt_of_le (mul_pos ha₀ (by linarith [hno a₀ ha₀P]))
        (Finset.single_le_sum (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn a))
          (Finset.mem_univ a₀))
    rw [hB0, mul_zero] at havg
    linarith
  have hgt : (∑ a, if P a then (p a).toReal else 0) * B <
      ∑ a, if P a then (p a).toReal * f a else 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · by_cases ha : P a
      · simp only [ha, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hno a ha).le ENNReal.toReal_nonneg
      · simp [ha]
    · simp only [ha₀P, ↓reduceIte]; exact mul_lt_mul_of_pos_left (hno a₀ ha₀P) ha₀
  have hsub : ∑ a, (if P a then (p a).toReal * f a else 0) ≤ ∑ a, (p a).toReal * f a :=
    Finset.sum_le_sum fun a _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg (hf_nn a)]
  nlinarith [mul_le_mul_of_nonneg_right hsum_P hB.le]

lemma frameErrorRate_densityMLDecoder_eq_of_equiv
    {M₁ M₂ Z₁ Z₂ : Type*} [Fintype M₁] [Fintype M₂] [Nonempty M₁] [Nonempty M₂]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    {μ₁ : Measure Z₁} {μ₂ : Measure Z₂} (eZ : Z₁ ≃ᵐ Z₂)
    (heZ : MeasurePreserving eZ μ₁ μ₂) (eM : M₁ ≃ M₂)
    {W₁ : M₁ → Z₁ → ℝ} {W₂ : M₂ → Z₂ → ℝ}
    (hW₁_meas : ∀ m, Measurable (W₁ m)) (hW₂_meas : ∀ m, Measurable (W₂ m))
    (hW₁_int : ∀ m, ∫ z, W₁ m z ∂μ₁ = 1) (hW₂_int : ∀ m, ∫ z, W₂ m z ∂μ₂ = 1)
    (hW_eq : ∀ m z, W₁ m z = W₂ (eM m) (eZ z)) :
    frameErrorRate μ₁ W₁ (densityMLDecoder W₁) =
      frameErrorRate μ₂ W₂ (densityMLDecoder W₂) := by
  classical
  let _ : MeasurableSpace M₁ := ⊤; let _ : MeasurableSingletonClass M₁ := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace M₂ := ⊤; let _ : MeasurableSingletonClass M₂ := ⟨fun _ ↦ trivial⟩
  have hcard : Fintype.card M₁ = Fintype.card M₂ := Fintype.card_congr eM
  have hpull : ∀ (d₂ : Z₂ → M₂), Measurable d₂ →
      frameErrorRate μ₁ W₁ (fun z ↦ eM.symm (d₂ (eZ z))) = frameErrorRate μ₂ W₂ d₂ :=
    fun d₂ _ ↦ by
      rw [frameErrorRate_def, frameErrorRate_def, hcard]; congr 1
      rw [← eM.sum_comp]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [condFrameError_def, condFrameError_def, ← heZ.integral_comp' (f := eZ)
        (fun z₂ ↦ ({z₂ : Z₂ | d₂ z₂ ≠ eM m}).indicator (W₂ (eM m)) z₂)]
      refine integral_congr_ae (ae_of_all μ₁ fun z ↦ ?_)
      have hne : eM.symm (d₂ (eZ z)) ≠ m ↔ d₂ (eZ z) ≠ eM m := not_congr eM.symm_apply_eq
      by_cases h : d₂ (eZ z) ≠ eM m
      · simp [Set.indicator, hne.mpr h, h, hW_eq m z]
      · simp [Set.indicator, mt hne.mp h, h]
  have hpush : ∀ (d₁ : Z₁ → M₁), Measurable d₁ →
      frameErrorRate μ₂ W₂ (fun z₂ ↦ eM (d₁ (eZ.symm z₂))) = frameErrorRate μ₁ W₁ d₁ :=
    fun d₁ _ ↦ by
      rw [frameErrorRate_def, frameErrorRate_def, hcard]; congr 1
      rw [← eM.symm.sum_comp]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [condFrameError_def, condFrameError_def, ← heZ.symm.integral_comp' (f := eZ.symm)
        (fun z₁ ↦ ({z₁ : Z₁ | d₁ z₁ ≠ eM.symm m₂}).indicator (W₁ (eM.symm m₂)) z₁)]
      refine integral_congr_ae (ae_of_all μ₂ fun z₂ ↦ ?_)
      have hne : eM (d₁ (eZ.symm z₂)) ≠ m₂ ↔ d₁ (eZ.symm z₂) ≠ eM.symm m₂ :=
        not_congr eM.eq_symm_apply.symm
      by_cases h : d₁ (eZ.symm z₂) ≠ eM.symm m₂
      · have hw := hW_eq (eM.symm m₂) (eZ.symm z₂)
        simp only [Equiv.apply_symm_apply] at hw
        simp [Set.indicator, hne.mpr h, h, hw]
      · simp [Set.indicator, mt hne.mp h, h]
  have hd1_meas : Measurable (densityMLDecoder W₁) := measurable_densityMLDecoder W₁ hW₁_meas
  have hd2_meas : Measurable (densityMLDecoder W₂) := measurable_densityMLDecoder W₂ hW₂_meas
  refine le_antisymm ?_ ?_
  · rw [← hpull (densityMLDecoder W₂) hd2_meas]
    exact frameErrorRate_le_of_isDensityMLDecoder μ₁ W₁ hW₁_int hd1_meas
      (isDensityMLDecoder_densityMLDecoder W₁)
      ((measurable_of_countable _).comp (hd2_meas.comp eZ.measurable))
  · rw [← hpush (densityMLDecoder W₁) hd1_meas]
    exact frameErrorRate_le_of_isDensityMLDecoder μ₂ W₂ hW₂_int hd2_meas
      (isDensityMLDecoder_densityMLDecoder W₂)
      ((measurable_of_countable _).comp (hd1_meas.comp eZ.symm.measurable))

/-! ### 1. Ensemble IOWEF and BPC Weight Enumerator (Section V-A) -/

section EnsembleIOWEF

/-- Ensemble-average IOWEF of the systematic BGM ensemble `[I_k | G(ρ)]` (Section V-A,
eq. (40)): $A(X, Y) = \sum_{\omega = 0}^{k} \binom{k}{\omega} X^\omega
(1 - \rho_\omega + \rho_\omega Y)^m$. -/
def ensembleIOWEF (k m : ℕ) (ρ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ ω ∈ Finset.range (k + 1), (Nat.choose k ω : ℝ) •
    (MvPolynomial.X 0 ^ ω * (MvPolynomial.C (1 - paritySuccessProb ρ ω) +
      MvPolynomial.C (paritySuccessProb ρ ω) * MvPolynomial.X 1) ^ m)

lemma ensembleIOWEF_def (k m : ℕ) (ρ : ℝ) :
    ensembleIOWEF k m ρ = ∑ ω ∈ Finset.range (k + 1), (Nat.choose k ω : ℝ) •
      (MvPolynomial.X 0 ^ ω * (MvPolynomial.C (1 - paritySuccessProb ρ ω) +
        MvPolynomial.C (paritySuccessProb ρ ω) * MvPolynomial.X 1) ^ m) := rfl

/-- Ensemble-average weight enumerator of the Bernoulli parity-check (BPC) code ensemble
(Section V-A, eq. (42)): $A(X) = \sum_{\omega = 0}^{k} \binom{k}{\omega}
(1 - \rho_\omega)^m X^\omega$. -/
def ensembleBPCWeightEnum (k m : ℕ) (ρ : ℝ) : Polynomial ℝ :=
  ∑ ω ∈ Finset.range (k + 1),
    Polynomial.C ((Nat.choose k ω : ℝ) * (1 - paritySuccessProb ρ ω) ^ m) * Polynomial.X ^ ω

lemma ensembleBPCWeightEnum_def (k m : ℕ) (ρ : ℝ) :
    ensembleBPCWeightEnum k m ρ = ∑ ω ∈ Finset.range (k + 1),
      Polynomial.C ((Nat.choose k ω : ℝ) * (1 - paritySuccessProb ρ ω) ^ m) *
        Polynomial.X ^ ω := rfl

lemma card_filter_hammingNorm_eq (k ω : ℕ) :
    (Finset.univ.filter fun u : Fin k → ZMod 2 ↦ hammingNorm u = ω).card = Nat.choose k ω := by
  let S : Finset (Fin k → ZMod 2) := Finset.univ.filter fun u ↦ hammingNorm u = ω
  let T : Finset (Finset (Fin k)) := Finset.univ.powersetCard ω
  have hbij : S.card = T.card := Finset.card_bij
    (fun u _ ↦ Finset.univ.filter fun i ↦ u i ≠ 0)
    (fun u hu ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩)
    (fun u _ v _ heq ↦ funext fun i ↦ by
      have hi : (u i ≠ 0) ↔ (v i ≠ 0) := by
        simpa using Finset.ext_iff.mp heq i
      rcases zmod2_cases (u i) with hui | hui <;>
        rcases zmod2_cases (v i) with hvi | hvi <;> simp_all)
    (fun A hA ↦ ⟨fun i ↦ if i ∈ A then 1 else 0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [hammingNorm, show (1 : ZMod 2) ≠ 0 by decide] using
          (Finset.mem_powersetCard.mp hA).2⟩,
      Finset.ext fun i ↦ by by_cases hi : i ∈ A <;> simp [hi]⟩)
  simpa [T, Finset.card_powersetCard, Fintype.card_fin] using hbij

/-- **Ensemble expectation of `matrixIOWEF` (Section V-A, eq. (40))**:
$\mathbb{E}_{\mathbf{G} \sim \mathrm{Bernoulli}(\rho)^{k \times m}}[A_{\mathbf{G}}(X, Y)] =
\sum_{\omega = 0}^{k} \binom{k}{\omega} X^\omega (1 - \rho_\omega + \rho_\omega Y)^m$. -/
theorem expectation_matrixIOWEF (k m : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal •
          MvPolynomial.map (Int.castRingHom ℝ) (matrixIOWEF G) =
      ensembleIOWEF k m ρ := by
  classical
  have hterm : ∀ u : Fin k → ZMod 2,
      ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
          (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal •
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ hammingNorm (u ᵥ* G) =
        (MvPolynomial.C (1 - paritySuccessProb ρ (hammingNorm u)) +
          MvPolynomial.C (paritySuccessProb ρ (hammingNorm u)) * MvPolynomial.X 1) ^ m := by
    intro u
    let pᵤ := paritySuccessProb ρ (hammingNorm u)
    have hp0 : 0 ≤ pᵤ := paritySuccessProb_nonneg hρ0 hρ1 _
    have hp1 : pᵤ ≤ 1 := paritySuccessProb_le_one hρ0 hρ1 _
    have hmap := bernoulliMatrixPMF_map_vecMul k m ρ hρ0 hρ1 u
    have hpush : ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
          (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal •
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ hammingNorm (u ᵥ* G) =
        ∑ x : Fin m → ZMod 2, (bernoulliVectorPMF m pᵤ hp0 hp1 x).toReal •
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ hammingNorm x := by
      rw [show (∑ x : Fin m → ZMod 2, (bernoulliVectorPMF m pᵤ hp0 hp1 x).toReal •
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ hammingNorm x) =
          ∑ x : Fin m → ZMod 2,
            (∑ G : Matrix (Fin k) (Fin m) (ZMod 2), if x = u ᵥ* G then
              (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal else 0) •
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ hammingNorm x from by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
        rw [← hmap, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun G _ ↦ by
            split_ifs <;> [exact PMF.apply_ne_top _ G; exact ENNReal.zero_ne_top]]
        exact Finset.sum_congr rfl fun G _ ↦ by split_ifs <;> simp]
      simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [Finset.sum_eq_single (u ᵥ* G)
        (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hpush]
    let g : Fin m → ZMod 2 → MvPolynomial (Fin 2) ℝ := fun _ a ↦
      MvPolynomial.C (bernoulliZMod2PMF pᵤ hp0 hp1 a).toReal *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (if a ≠ 0 then 1 else 0)
    have hprod_sum : ∀ x : Fin m → ZMod 2,
        (bernoulliVectorPMF m pᵤ hp0 hp1 x).toReal •
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ hammingNorm x =
          ∏ j : Fin m, g j (x j) := fun x ↦ by
      rw [bernoulliVectorPMF_apply, ENNReal.toReal_prod, hammingNorm, Finset.card_filter,
        ← Finset.prod_pow_eq_pow_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_prod,
        ← Finset.prod_mul_distrib]
    have hsum_prod : (∑ x : Fin m → ZMod 2, ∏ j : Fin m, g j (x j)) =
        ∏ j : Fin m, ∑ a : ZMod 2, g j a := (Fintype.prod_sum g).symm
    have hg0 : ∀ j, g j 0 = MvPolynomial.C (1 - pᵤ) := fun j ↦ by
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (by decide), pow_zero, mul_one, toReal_bernoulliZMod2PMF_zero]
    have hg1 : ∀ j, g j 1 = MvPolynomial.C pᵤ * MvPolynomial.X 1 := fun j ↦ by
      dsimp only [g]
      rw [ite_eq_left_iff.mpr (by decide), pow_one, toReal_bernoulliZMod2PMF_one]
    rw [Finset.sum_congr rfl (fun x _ ↦ hprod_sum x), hsum_prod,
      Finset.prod_congr rfl (g := fun _ ↦
        MvPolynomial.C (1 - pᵤ) + MvPolynomial.C pᵤ * MvPolynomial.X 1) fun j _ ↦ by
        rw [← Equiv.sum_comp zmod2EquivBool.symm, Fintype.sum_bool, zmod2EquivBool_symm_false,
          zmod2EquivBool_symm_true, hg1 j, hg0 j, add_comm],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [matrixIOWEF_def, map_sum, map_mul, map_pow, MvPolynomial.map_X, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_smul_comm, ← Finset.mul_sum, hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin k → ZMod 2 ↦ hammingNorm u)
    (t := Finset.range (k + 1)) fun u _ ↦ Finset.mem_range_succ_iff.mpr
      ((hammingNorm_le_card_fintype (x := u)).trans_eq (Fintype.card_fin k))]
  rw [ensembleIOWEF_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ ω *
      (MvPolynomial.C (1 - paritySuccessProb ρ ω) +
        MvPolynomial.C (paritySuccessProb ρ ω) * MvPolynomial.X 1) ^ m) fun u hu ↦ by
      rw [(Finset.mem_filter.mp hu).2],
    Finset.sum_const, nsmul_eq_mul, card_filter_hammingNorm_eq,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]

/-- Setting `Y = 0` (`X 1 ↦ 0`) in `ensembleIOWEF k m ρ` yields `ensembleBPCWeightEnum k m ρ`
(Section V-A, eq. (42)). -/
theorem eval₂_ensembleIOWEF_X_zero (k m : ℕ) (ρ : ℝ) :
    (ensembleIOWEF k m ρ).eval₂ Polynomial.C ![Polynomial.X, 0] =
      ensembleBPCWeightEnum k m ρ := by
  rw [ensembleIOWEF_def, MvPolynomial.eval₂_sum, ensembleBPCWeightEnum_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hv0 : (![Polynomial.X, (0 : Polynomial ℝ)] : Fin 2 → Polynomial ℝ) 0 = Polynomial.X := rfl
  have hv1 : (![Polynomial.X, (0 : Polynomial ℝ)] : Fin 2 → Polynomial ℝ) 1 = 0 := rfl
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_add, hv0, hv1]
  simp only [mul_zero, add_zero, map_mul, map_pow, map_natCast]
  ring

/-- **Ensemble expectation of the BPC weight enumerator (Section V-A, eq. (42))**:
$\mathbb{E}_{\mathbf{G}}[\sum_{\bm u \mathbf{G} = \bm 0} X^{W_H(\bm u)}] =
\sum_{\omega = 0}^{k} \binom{k}{\omega} (1 - \rho_\omega)^m X^\omega$. -/
theorem expectation_bpcWeightEnum (k m : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal •
          (∑ u ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ u ᵥ* G = 0),
            (Polynomial.X : Polynomial ℝ) ^ hammingNorm u) =
      ensembleBPCWeightEnum k m ρ := by
  have hev := congrArg (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, (0 : Polynomial ℝ)])
    (expectation_matrixIOWEF k m ρ hρ0 hρ1)
  rw [MvPolynomial.eval₂_sum, eval₂_ensembleIOWEF_X_zero] at hev
  rw [← hev]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [← eval₂_map_matrixIOWEF_X_zero G]
  conv_rhs =>
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [Algebra.smul_def]
  rfl

end EnsembleIOWEF

/-! ### 2. Coset Ensemble, Rank Lower Bound, and Theorem 1 (Section II-B) -/

section Theorem1General

/-- Uniform marginal distribution of each coset codeword `u ᵥ* A + v` when `v` is uniform. -/
theorem coset_codeword_uniform (k n : ℕ) (u : Fin k → ZMod 2) :
    (bernoulliMatrixPMF k n (1 / 2) (by norm_num) (by norm_num)).bind
      (fun A ↦ (bernoulliVectorPMF n (1 / 2) (by norm_num) (by norm_num)).map
        fun v ↦ u ᵥ* A + v) =
      bernoulliVectorPMF n (1 / 2) (by norm_num) (by norm_num) := by
  have hshift : ∀ a : Fin n → ZMod 2,
      (bernoulliVectorPMF n (1 / 2) (by norm_num) (by norm_num)).map (fun v ↦ a + v) =
        bernoulliVectorPMF n (1 / 2) (by norm_num) (by norm_num) := fun a ↦ by
    ext c; rw [PMF.map_apply, tsum_eq_single (a + c)]
    · have ha : a + (a + c) = c := by
        ext i; simp only [Pi.add_apply]; rw [← add_assoc,
          TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (a i), zero_add]
      split_ifs with h
      · exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)).mp
          (by rw [toReal_bernoulliVectorPMF_half, toReal_bernoulliVectorPMF_half])
      · exact absurd ha.symm h
    · intro v hv
      split_ifs with hc
      · exfalso; apply hv; rw [hc]; ext i; simp only [Pi.add_apply]
        rw [← add_assoc, TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (a i), zero_add]
      · rfl
  simp_rw [hshift, PMF.bind_const]

/-- Pairwise independence of distinct codewords `u₁ ᵥ* A + v` and `u₂ ᵥ* A + v` in the
totally random coset ensemble (`u₁ ≠ u₂`). -/
theorem coset_codeword_pairwise_indep {k n : ℕ} {u₁ u₂ : Fin k → ZMod 2} (hne : u₁ ≠ u₂)
    (c₁ c₂ : Fin n → ZMod 2) :
    ∑ A : Matrix (Fin k) (Fin n) (ZMod 2), ∑ v : Fin n → ZMod 2,
        (if u₁ ᵥ* A + v = c₁ ∧ u₂ ᵥ* A + v = c₂ then
          (bernoulliMatrixPMF k n (1 / 2) (by norm_num) (by norm_num) A).toReal *
            (bernoulliVectorPMF n (1 / 2) (by norm_num) (by norm_num) v).toReal
        else 0) =
      (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n := by
  let pA := bernoulliMatrixPMF k n (1 / 2) (by norm_num) (by norm_num)
  let pv := bernoulliVectorPMF n (1 / 2) (by norm_num) (by norm_num)
  have hinner : ∀ A : Matrix (Fin k) (Fin n) (ZMod 2),
      (∑ v : Fin n → ZMod 2, if u₁ ᵥ* A + v = c₁ ∧ u₂ ᵥ* A + v = c₂ then
        (pA A).toReal * (pv v).toReal else 0) =
      if (u₁ - u₂) ᵥ* A = c₁ - c₂ then (pA A).toReal * (2 : ℝ)⁻¹ ^ n else 0 := fun A ↦ by
    by_cases hA : (u₁ - u₂) ᵥ* A = c₁ - c₂
    · simp only [hA, ↓reduceIte]
      have huniq : ∀ v : Fin n → ZMod 2,
          (u₁ ᵥ* A + v = c₁ ∧ u₂ ᵥ* A + v = c₂) ↔ v = c₁ - u₁ ᵥ* A := fun v ↦ by
        constructor
        · rintro ⟨h1, _⟩; exact eq_sub_of_add_eq' h1
        · rintro rfl; refine ⟨add_sub_cancel _ _, ?_⟩
          have hsub : (u₁ - u₂) ᵥ* A = u₁ ᵥ* A - u₂ ᵥ* A := by rw [Matrix.sub_vecMul]
          rw [hsub] at hA; linear_combination -hA
      simp_rw [huniq]
      rw [Finset.sum_eq_single (c₁ - u₁ ᵥ* A) (fun v _ hv ↦ by simp [hv])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]; congr 1
      exact toReal_bernoulliVectorPMF_half n (c₁ - u₁ ᵥ* A)
    · simp only [hA, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exfalso; apply hA
      rw [Matrix.sub_vecMul]; linear_combination h1 - h2
  have hinner' : ∀ A : Matrix (Fin k) (Fin n) (ZMod 2),
      (∑ v : Fin n → ZMod 2, if u₁ ᵥ* A + v = c₁ ∧ u₂ ᵥ* A + v = c₂ then
        (pA A).toReal * (pv v).toReal else 0) =
      (if (u₁ - u₂) ᵥ* A = c₁ - c₂ then (pA A).toReal else 0) * (2 : ℝ)⁻¹ ^ n := fun A ↦ by
    rw [hinner A]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun A _ ↦ hinner' A, ← Finset.sum_mul, ← Finset.sum_filter]
  have hsumA : ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin k) (Fin n) (ZMod 2) ↦
      (u₁ - u₂) ᵥ* A = c₁ - c₂), (pA A).toReal = (2 : ℝ)⁻¹ ^ n := by
    have hmap := bernoulliMatrixPMF_map_vecMul k n (1 / 2) (by norm_num) (by norm_num) (u₁ - u₂)
    have hwt : 1 ≤ hammingNorm (u₁ - u₂) := hammingNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [bernoulliVectorPMF_eq_of_eq n _ _ (by norm_num) (by norm_num)
      (paritySuccessProb_half hwt)] at hmap
    have hval := congrArg (fun p : PMF (Fin n → ZMod 2) ↦ (p (c₁ - c₂)).toReal) hmap
    rw [toReal_bernoulliVectorPMF_half, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun A _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ A; exact ENNReal.zero_ne_top]] at hval
    rw [← hval, Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _ ↦ by
      dsimp only [pA]; split_ifs with h1 <;> first
        | rfl
        | (simp; done)
        | (exfalso; exact ‹¬c₁ - c₂ = (u₁ - u₂) ᵥ* A› h1.symm)
        | (exfalso; exact h1 ‹c₁ - c₂ = (u₁ - u₂) ᵥ* A›.symm)
  rw [hsumA]

/-- Coset equivalence for MLD over any BIOS channel: translating all codewords of `A` by
`v : Fin n → ZMod 2` leaves the optimal MLD frame error rate unchanged. -/
theorem frameErrorRate_coset_eq_linear {Y : Type*} [MeasurableSpace Y] (C : BIOSChannel Y)
    {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    frameErrorRate (C.blockMeasure (Fin n)) (fun u y ↦ C.blockDensity (u ᵥ* A + v) y)
        (densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A + v) y) =
      frameErrorRate (C.blockMeasure (Fin n)) (fun u y ↦ C.blockDensity (u ᵥ* A) y)
        (densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y) :=
  frameErrorRate_densityMLDecoder_eq_of_equiv (C.blockSymm_MeasurableEquiv v)
    (C.measurePreserving_blockSymm v) (Equiv.refl (Fin k → ZMod 2))
    (fun u ↦ C.measurable_blockDensity (u ᵥ* A + v))
    (fun u ↦ C.measurable_blockDensity (u ᵥ* A))
    (fun u ↦ C.integral_blockDensity_eq_one (u ᵥ* A + v))
    (fun u ↦ C.integral_blockDensity_eq_one (u ᵥ* A))
    (fun u y ↦ C.blockDensity_add (u ᵥ* A) v y)

/-- **Full-rank necessity (Theorem 1 outline proof)**: if `A : Matrix (Fin k) (Fin n) (ZMod 2)`
has rank strictly less than `k`, then EVERY measurable decoder suffers `frameErrorRate ≥ 1 / 2`. -/
theorem frameErrorRate_ge_half_of_rank_lt {Y : Type*} [MeasurableSpace Y] (C : BIOSChannel Y)
    {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (hrank : A.rank < k)
    {dec : (Fin n → Y) → (Fin k → ZMod 2)} (hdec : Measurable dec) :
    (1 / 2 : ℝ) ≤
      frameErrorRate (C.blockMeasure (Fin n)) (fun u y ↦ C.blockDensity (u ᵥ* A) y) dec := by
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker A.vecMulLinear) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.generatedBy_def,
      Matrix.finrank_generatedBy] at hdim
    omega
  have hnt : Nontrivial (LinearMap.ker A.vecMulLinear) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (0 : LinearMap.ker A.vecMulLinear)
  have hw_ne : w ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hwA : w ᵥ* A = 0 := LinearMap.mem_ker.mp hw
  have hpair : ∀ u : Fin k → ZMod 2,
      (1 : ℝ) ≤ condFrameError (C.blockMeasure (Fin n))
          (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) dec u +
        condFrameError (C.blockMeasure (Fin n))
          (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) dec (u + w) := fun u ↦ by
    have hW : ∀ y, C.blockDensity ((u + w) ᵥ* A) y = C.blockDensity (u ᵥ* A) y := fun y ↦ by
      rw [Matrix.add_vecMul, hwA, add_zero]
    rw [condFrameError_def, condFrameError_def]
    simp_rw [hW]
    have hint1 : Integrable
        (({z : Fin n → Y | dec z ≠ u}).indicator fun y ↦ C.blockDensity (u ᵥ* A) y)
        (C.blockMeasure (Fin n)) :=
      (C.integrable_blockDensity _).indicator ((measurableSet_singleton u).compl.preimage hdec)
    have hint2 : Integrable
        (({z : Fin n → Y | dec z ≠ u + w}).indicator fun y ↦ C.blockDensity (u ᵥ* A) y)
        (C.blockMeasure (Fin n)) :=
      (C.integrable_blockDensity _).indicator
        ((measurableSet_singleton (u + w)).compl.preimage hdec)
    rw [← MeasureTheory.integral_add hint1 hint2, ← C.integral_blockDensity_eq_one (u ᵥ* A)]
    refine MeasureTheory.integral_mono (C.integrable_blockDensity _) (hint1.add hint2) fun y ↦ ?_
    have huw : u ≠ u + w := fun h ↦ hw_ne (by
      have h0 : (0 : Fin k → ZMod 2) = w := by simpa using congrArg (· - u) h
      exact h0.symm)
    by_cases h1 : dec y = u
    · have h2 : dec y ≠ u + w := fun h2 ↦ huw (h1.symm.trans h2)
      rw [Set.indicator_of_notMem (by simp [h1]), Set.indicator_of_mem h2, zero_add]
    · by_cases h2 : dec y = u + w
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (by simp [h2]), add_zero]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        linarith [C.blockDensity_nonneg (u ᵥ* A) y]
  have hsum_ge : (Fintype.card (Fin k → ZMod 2) : ℝ) ≤
      2 * ∑ u : Fin k → ZMod 2, condFrameError (C.blockMeasure (Fin n))
        (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) dec u := by
    have hshift_sum : ∑ u : Fin k → ZMod 2, condFrameError (C.blockMeasure (Fin n))
        (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) dec (u + w) =
        ∑ u : Fin k → ZMod 2, condFrameError (C.blockMeasure (Fin n))
          (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) dec u :=
      Equiv.sum_comp (Equiv.addRight w) _
    calc (Fintype.card (Fin k → ZMod 2) : ℝ) = ∑ _u : Fin k → ZMod 2, (1 : ℝ) := by simp
      _ ≤ ∑ u : Fin k → ZMod 2, (condFrameError (C.blockMeasure (Fin n))
            (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) dec u +
          condFrameError (C.blockMeasure (Fin n))
            (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) dec (u + w)) :=
          Finset.sum_le_sum fun u _ ↦ hpair u
      _ = 2 * ∑ u : Fin k → ZMod 2, condFrameError (C.blockMeasure (Fin n))
            (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) dec u := by
          rw [Finset.sum_add_distrib, hshift_sum, two_mul]
  rw [frameErrorRate_def]
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin k → ZMod 2) := by positivity
  rw [le_div_iff₀ hcard_pos]; linarith

/-- **Systematic row-and-column reduction of a full-rank generator matrix (Theorem 1)**:
if `A : Matrix (Fin k) (Fin (k + m)) (ZMod 2)` has full row rank `A.rank = k`, then choosing an
information set (`TauCeti.exists_isInformationSet`) and performing row reduction + column
permutation yields a systematic generator matrix `[I_k | G]` with the exact same MLD frame error
rate. -/
theorem exists_sysMatrix_eq_frameErrorRate_of_rank_eq {Y : Type*} [MeasurableSpace Y]
    (C : BIOSChannel Y) {k m : ℕ} (A : Matrix (Fin k) (Fin (k + m)) (ZMod 2))
    (hrank : A.rank = k) :
    ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
      frameErrorRate (C.blockMeasure (Fin (k + m)))
          (fun u y ↦ C.blockDensity (Fin.append u (u ᵥ* G)) y)
          (densityMLDecoder fun u y ↦ C.blockDensity (Fin.append u (u ᵥ* G)) y) =
        frameErrorRate (C.blockMeasure (Fin (k + m)))
          (fun u y ↦ C.blockDensity (u ᵥ* A) y)
          (densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y) := by
  classical
  let C_A := A.generatedBy
  have hdim_CA : Module.finrank (ZMod 2) C_A = k := by
    rw [Matrix.finrank_generatedBy, hrank]
  have hA_inj : Function.Injective (fun u : Fin k → ZMod 2 ↦ u ᵥ* A) := by
    rw [show (fun u : Fin k → ZMod 2 ↦ u ᵥ* A) = A.vecMulLinear from rfl]
    refine LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_)
    have hdim := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.generatedBy_def,
      hdim_CA] at hdim
    omega
  obtain ⟨s, hs_fin, hs⟩ := TauCeti.exists_isInformationSet C_A
  let _ : Fintype ↥s := hs_fin.fintype
  have hs_card : Fintype.card ↥s = k := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank, hdim_CA]
  have hsc_card : Fintype.card ↥sᶜ = m := by
    have hsum := Fintype.card_sum (α := ↥s) (β := ↥sᶜ)
    rw [Fintype.card_congr (Equiv.Set.sumCompl s), Fintype.card_fin, hs_card] at hsum
    omega
  let es : ↥s ≃ Fin k := Fintype.equivFinOfCardEq hs_card
  let esc : ↥sᶜ ≃ Fin m := Fintype.equivFinOfCardEq hsc_card
  let G : Matrix (Fin k) (Fin m) (ZMod 2) :=
    (hs.generatorMatrix.submatrix id (Subtype.val : ↥sᶜ → Fin (k + m))).submatrix es.symm esc.symm
  refine ⟨G, ?_⟩
  let eProd := finAddProdMeasurableEquiv Y k m
  have hmp_prod := measurePreserving_finAddProdMeasurableEquiv C k m
  have heq1 : frameErrorRate (C.blockMeasure (Fin (k + m)))
        (fun u z ↦ C.blockDensity (Fin.append u (u ᵥ* G)) z)
        (densityMLDecoder fun u z ↦ C.blockDensity (Fin.append u (u ᵥ* G)) z) =
      frameErrorRate (sysBlockMeasure C C k m) (sysBlockDensity C C G)
        (densityMLDecoder (sysBlockDensity C C G)) :=
    frameErrorRate_densityMLDecoder_eq_of_equiv eProd hmp_prod (Equiv.refl _)
      (fun u ↦ C.measurable_blockDensity (Fin.append u (u ᵥ* G)))
      (fun u ↦ measurable_sysBlockDensity C C G u)
      (fun u ↦ C.integral_blockDensity_eq_one (Fin.append u (u ᵥ* G)))
      (fun u ↦ integral_sysBlockDensity_eq_one C C G u)
      (fun u z ↦ blockDensity_append_eq_sysBlockDensity C G u z)
  let σ : Fin (k + m) ≃ Fin k ⊕ Fin m :=
    (Equiv.Set.sumCompl s).symm.trans (Equiv.sumCongr es esc)
  let eZ : (Fin (k + m) → Y) ≃ᵐ ((Fin k → Y) × (Fin m → Y)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + m) ↦ Y) σ.symm).symm.trans
      (sumProdMeasurableEquiv Y k m)
  have heZ_mp : MeasurePreserving eZ (C.blockMeasure (Fin (k + m))) (sysBlockMeasure C C k m) :=
    (measurePreserving_sumProdMeasurableEquiv C k m).comp
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (k + m) ↦ C.baseMeasure)
        σ.symm).symm
  let encA : (Fin k → ZMod 2) ≃ C_A := Equiv.ofBijective
    (fun u ↦ ⟨u ᵥ* A, Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u₁ u₂ h ↦
        hA_inj (congrArg Subtype.val h), by
      have hc : Nat.card C_A = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) C_A := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C_A)
      have hcard_Z : Fintype.card C_A = Fintype.card (ZMod 2) ^ k := by
        rw [← Nat.card_eq_fintype_card, hc, hdim_CA, Nat.card_eq_fintype_card]
      rw [hcard_Z, Fintype.card_fun, Fintype.card_fin]⟩)
  let eU_s : (↥s → ZMod 2) ≃ (Fin k → ZMod 2) :=
    ⟨fun f i ↦ f (es.symm i), fun g x ↦ g (es x),
      fun f ↦ funext fun x ↦ by simp, fun g ↦ funext fun i ↦ by simp⟩
  let eU : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
    (encA.trans hs.equiv.toEquiv).trans eU_s
  have heq2 : frameErrorRate (C.blockMeasure (Fin (k + m)))
        (fun u z ↦ C.blockDensity (u ᵥ* A) z)
        (densityMLDecoder fun u z ↦ C.blockDensity (u ᵥ* A) z) =
      frameErrorRate (sysBlockMeasure C C k m) (sysBlockDensity C C G)
        (densityMLDecoder (sysBlockDensity C C G)) := by
    refine frameErrorRate_densityMLDecoder_eq_of_equiv eZ heZ_mp eU
      (fun u ↦ C.measurable_blockDensity (u ᵥ* A))
      (fun u ↦ measurable_sysBlockDensity C C G u)
      (fun u ↦ C.integral_blockDensity_eq_one (u ᵥ* A))
      (fun u ↦ integral_sysBlockDensity_eq_one C C G u) fun u z ↦ ?_
    have hcw : ∀ t : Fin k ⊕ Fin m,
        ((eU u) ᵥ* Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) G) t =
          (u ᵥ* A) (σ.symm t) := fun t ↦ by
      cases t with
      | inl i =>
        simp only [Matrix.vecMul_fromCols, Matrix.vecMul_one, Sum.elim_inl, σ]
        have heq : eU u i = (hs.equiv (encA u)) (es.symm i) := rfl
        rw [heq, hs.equiv_apply]; rfl
      | inr j =>
        simp only [Matrix.vecMul_fromCols, Sum.elim_inr, σ]
        have hvm : ((eU u) ᵥ* G) j =
            ((hs.equiv (encA u)) ᵥ* hs.generatorMatrix) (esc.symm j : Fin (k + m)) := by
          rw [Matrix.vecMul, Matrix.vecMul]
          refine Finset.sum_bij (fun i _ ↦ es.symm i) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ es.symm.injective h)
            (fun r _ ↦ ⟨es r, Finset.mem_univ _, by simp⟩) fun i _ ↦ ?_
          have heq : eU u i = (hs.equiv (encA u)) (es.symm i) := rfl
          rw [heq]; rfl
        rw [hvm, hs.vecMul_generatorMatrix, LinearEquiv.symm_apply_apply]; rfl
    have hez_eq : eZ z = sumProdMeasurableEquiv Y k m (fun t : Fin k ⊕ Fin m ↦ z (σ.symm t)) := rfl
    rw [hez_eq, ← blockDensity_fromCols_one C G (eU u), BIOSChannel.blockDensity_def,
      BIOSChannel.blockDensity_def, ← σ.symm.prod_comp]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [hcw t]
  exact heq1.trans heq2.symm

private lemma random_matrix_ensemble_fer_le {Y : Type*} [MeasurableSpace Y] (C : BIOSChannel Y)
    {k n : ℕ} (hk : 1 ≤ k) :
    ∑ A : Matrix (Fin k) (Fin n) (ZMod 2),
        (bernoulliMatrixPMF k n (1 / 2) (by norm_num) (by norm_num) A).toReal *
          frameErrorRate (C.blockMeasure (Fin n)) (fun u y ↦ C.blockDensity (u ᵥ* A) y)
            (densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y) ≤
      (2 : ℝ) ^ (-(n : ℝ) * partialErrorExponent C (1 / 2) ((k : ℝ) / n)) := by
  classical
  let pA := bernoulliMatrixPMF k n (1 / 2) (by norm_num) (by norm_num)
  let _ : MeasurableSpace (Matrix (Fin k) (Fin n) (ZMod 2)) := ⊤
  let _ : MeasurableSingletonClass (Matrix (Fin k) (Fin n) (ZMod 2)) := ⟨fun _ ↦ trivial⟩
  let μ := pA.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure pA
  let nzFin : Finset (Fin k → ZMod 2) := Finset.univ.erase 0
  have hnz_card : nzFin.card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  let eW : Fin (2 ^ k - 1) ≃ nzFin := (Finset.equivFinOfCardEq hnz_card).symm
  let xVec : Fin (2 ^ k - 1) → Matrix (Fin k) (Fin n) (ZMod 2) → (Fin n → ZMod 2) :=
    fun i A ↦ (eW i).1 ᵥ* A
  have hx_meas : ∀ i, Measurable (xVec i) := fun _ _ _ ↦ trivial
  have hx_dist : ∀ i, μ.map (xVec i) =
      (bernoulliVectorPMF n (1 / 2) (by norm_num) (by norm_num)).toMeasure := fun i ↦ by
    have hne : (eW i).1 ≠ 0 := Finset.ne_of_mem_erase (eW i).2
    have hmap := bernoulliMatrixPMF_map_vecMul k n (1 / 2) (by norm_num) (by norm_num) (eW i).1
    rw [bernoulliVectorPMF_eq_of_eq n _ _ (by norm_num) (by norm_num)
        (paritySuccessProb_half (hammingNorm_pos_iff.mpr hne))] at hmap
    rw [← hmap]; exact PMF.toMeasure_map (xVec i) pA (hx_meas i)
  have hzero_meas : ∀ A : Matrix (Fin k) (Fin n) (ZMod 2),
      MeasurableSet {y : Fin n → Y | ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
        C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y} := fun A ↦ by
    rw [show {y : Fin n → Y | ∃ w, w ≠ 0 ∧ C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y} =
        ⋃ w ∈ nzFin, {y | C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y} by
      ext y; simp [nzFin]]
    exact MeasurableSet.biUnion nzFin.countable_toSet fun w _ ↦
      measurableSet_le (C.measurable_blockDensity 0) (C.measurable_blockDensity (w ᵥ* A))
  have hfer_bd : ∀ A : Matrix (Fin k) (Fin n) (ZMod 2),
      frameErrorRate (C.blockMeasure (Fin n)) (fun u y ↦ C.blockDensity (u ᵥ* A) y)
          (densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y) ≤
        ∫ y, (if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y
          then C.blockDensity 0 y else 0) ∂C.blockMeasure (Fin n) := fun A ↦ by
    let decA := densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y
    have hdec_m : Measurable decA :=
      measurable_densityMLDecoder _ fun u ↦ C.measurable_blockDensity _
    have hML := isDensityMLDecoder_densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y
    have hcond : ∀ u : Fin k → ZMod 2,
        condFrameError (C.blockMeasure (Fin n)) (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) decA u ≤
          ∫ y, (if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y
            then C.blockDensity 0 y else 0) ∂C.blockMeasure (Fin n) := fun u ↦ by
      let φ := C.blockSymm_MeasurableEquiv (u ᵥ* A)
      have hcomp := (C.measurePreserving_blockSymm (u ᵥ* A)).integral_comp' (f := φ) fun y ↦
        if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y
          then C.blockDensity 0 y else 0
      have hshift : (∫ y, (if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ C.blockDensity 0 (φ y) ≤
            C.blockDensity (w ᵥ* A) (φ y) then C.blockDensity 0 (φ y) else 0)
            ∂C.blockMeasure (Fin n)) =
          ∫ y, (if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ C.blockDensity (u ᵥ* A) y ≤
            C.blockDensity ((u + w) ᵥ* A) y then C.blockDensity (u ᵥ* A) y else 0)
            ∂C.blockMeasure (Fin n) :=
        MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ by
          have h0 : C.blockDensity 0 (φ y) = C.blockDensity (u ᵥ* A) y := by
            simpa [φ] using (C.blockDensity_add 0 (u ᵥ* A) y).symm
          have hw : ∀ w : Fin k → ZMod 2,
              C.blockDensity (w ᵥ* A) (φ y) = C.blockDensity ((u + w) ᵥ* A) y := fun w ↦ by
            simpa [φ, Matrix.add_vecMul, add_comm] using
              (C.blockDensity_add (w ᵥ* A) (u ᵥ* A) y).symm
          simp_rw [h0, hw])
      rw [← hcomp, hshift, condFrameError_def]
      have hpre_m : MeasurableSet (φ ⁻¹' {y | ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
          C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y}) := (hzero_meas A).preimage φ.measurable
      have hpre_eq : {y | ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ C.blockDensity (u ᵥ* A) y ≤
            C.blockDensity ((u + w) ᵥ* A) y} =
          φ ⁻¹' {y | ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
            C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ,
          BIOSChannel.blockSymm_MeasurableEquiv_apply]
        refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
        rw [← C.blockDensity_add 0 (u ᵥ* A) y, zero_add,
          ← C.blockDensity_add (w ᵥ* A) (u ᵥ* A) y, add_comm (w ᵥ* A), Matrix.add_vecMul]
      have hint_l : Integrable (({y | decA y ≠ u}).indicator fun y ↦ C.blockDensity (u ᵥ* A) y)
          (C.blockMeasure (Fin n)) :=
        (C.integrable_blockDensity (u ᵥ* A)).indicator
          ((measurableSet_singleton u).compl.preimage hdec_m)
      have hint_r : Integrable (fun y ↦ if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
          C.blockDensity (u ᵥ* A) y ≤ C.blockDensity ((u + w) ᵥ* A) y
          then C.blockDensity (u ᵥ* A) y else 0) (C.blockMeasure (Fin n)) :=
        ((C.integrable_blockDensity (u ᵥ* A)).indicator (hpre_eq ▸ hpre_m)).congr
          (ae_of_all _ fun y ↦ by simp [Set.indicator])
      refine MeasureTheory.integral_mono hint_l hint_r fun y ↦ ?_
      by_cases hy : decA y = u
      · rw [Set.indicator_of_notMem (by simp [hy])]
        split_ifs <;> [exact C.blockDensity_nonneg _ _; exact le_rfl]
      · rw [Set.indicator_of_mem hy]
        have hex : ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
            C.blockDensity (u ᵥ* A) y ≤ C.blockDensity ((u + w) ᵥ* A) y :=
          ⟨decA y - u, sub_ne_zero.mpr hy, by rw [add_sub_cancel]; exact hML y u⟩
        simp only [hex, ↓reduceIte, le_rfl]
    rw [frameErrorRate_def]
    have hcard : (0 : ℝ) < Fintype.card (Fin k → ZMod 2) := by positivity
    rw [div_le_iff₀ hcard]
    calc ∑ u : Fin k → ZMod 2,
          condFrameError (C.blockMeasure (Fin n)) (fun u' y ↦ C.blockDensity (u' ᵥ* A) y) decA u
        ≤ ∑ _u : Fin k → ZMod 2, ∫ y, (if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
            C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y then C.blockDensity 0 y else 0)
            ∂C.blockMeasure (Fin n) := Finset.sum_le_sum fun u _ ↦ hcond u
      _ = (∫ y, (if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
            C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y then C.blockDensity 0 y else 0)
            ∂C.blockMeasure (Fin n)) * (Fintype.card (Fin k → ZMod 2) : ℝ) := by
          simp [mul_comm]
  have hsum_le : ∑ A : Matrix (Fin k) (Fin n) (ZMod 2), (pA A).toReal *
        frameErrorRate (C.blockMeasure (Fin n)) (fun u y ↦ C.blockDensity (u ᵥ* A) y)
          (densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y) ≤
      ∫ y, μ.real {A | ∃ i : Fin (2 ^ k - 1), C.blockDensity 0 y ≤ C.blockDensity (xVec i A) y} *
        C.blockDensity 0 y ∂C.blockMeasure (Fin n) := by
    have hint_A : ∀ A : Matrix (Fin k) (Fin n) (ZMod 2), Integrable (fun y ↦ (pA A).toReal *
        if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y
          then C.blockDensity 0 y else 0) (C.blockMeasure (Fin n)) := fun A ↦
      (((C.integrable_blockDensity 0).indicator (hzero_meas A)).congr
        (ae_of_all _ fun y ↦ by simp [Set.indicator])).const_mul _
    calc ∑ A, (pA A).toReal * frameErrorRate (C.blockMeasure (Fin n))
            (fun u y ↦ C.blockDensity (u ᵥ* A) y)
            (densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y)
        ≤ ∑ A, (pA A).toReal * ∫ y, (if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
            C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y then C.blockDensity 0 y else 0)
            ∂C.blockMeasure (Fin n) := Finset.sum_le_sum fun A _ ↦
          mul_le_mul_of_nonneg_left (hfer_bd A) ENNReal.toReal_nonneg
      _ = ∫ y, μ.real {A | ∃ i : Fin (2 ^ k - 1),
              C.blockDensity 0 y ≤ C.blockDensity (xVec i A) y} *
          C.blockDensity 0 y ∂C.blockMeasure (Fin n) := by
          simp_rw [← MeasureTheory.integral_const_mul]
          rw [← MeasureTheory.integral_finsetSum _ fun A _ ↦ hint_A A]
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          have hprob : μ.real
              {A | ∃ i : Fin (2 ^ k - 1), C.blockDensity 0 y ≤ C.blockDensity (xVec i A) y} =
              ∑ A : Matrix (Fin k) (Fin n) (ZMod 2),
                if ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y
                then (pA A).toReal else 0 := by
            let S : Set (Matrix (Fin k) (Fin n) (ZMod 2)) :=
              {A | ∃ i : Fin (2 ^ k - 1), C.blockDensity 0 y ≤ C.blockDensity (xVec i A) y}
            rw [Measure.real_def, show μ = pA.toMeasure from rfl,
              PMF.toMeasure_apply_fintype,
              ENNReal.toReal_sum fun A _ ↦ by
                by_cases hA : A ∈ S
                · rw [Set.indicator_of_mem hA]; exact pA.apply_ne_top A
                · rw [Set.indicator_of_notMem hA]; simp]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            have hiff : A ∈ S ↔ ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
                C.blockDensity 0 y ≤ C.blockDensity (w ᵥ* A) y := by
              constructor
              · rintro ⟨i, hi⟩
                exact ⟨(eW i).1, Finset.ne_of_mem_erase (eW i).2, hi⟩
              · rintro ⟨w, hw, hwle⟩
                obtain ⟨i, hi⟩ := eW.surjective ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩
                exact ⟨i, by simpa [xVec, hi] using hwle⟩
            by_cases hA : A ∈ S
            · rw [Set.indicator_of_mem hA, ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hA) h]
            · rw [Set.indicator_of_notMem hA, ENNReal.toReal_zero,
                ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hA]
          dsimp only; rw [hprob, Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          split_ifs <;> ring
  have hpee := partial_error_exponent C (by norm_num) (by norm_num) μ
    xVec hx_meas hx_dist
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hL_pos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h2k_ge
  have hL_le : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]; push_cast; linarith
  have hlog_le : Real.logb 2 ((2 ^ k - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (k : ℝ) / n := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    calc Real.logb 2 ((2 ^ k - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
          Real.logb_le_logb_of_le (by norm_num) hL_pos hL_le
      _ = k := by rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  have hant := partialErrorExponent_antitone C (p := 1 / 2) (by norm_num) (by norm_num) hlog_le
  have hexp_le : (2 : ℝ) ^ (-(n : ℝ) *
        partialErrorExponent C (1 / 2) (Real.logb 2 ((2 ^ k - 1 : ℕ) : ℝ) / n)) ≤
      (2 : ℝ) ^ (-(n : ℝ) * partialErrorExponent C (1 / 2) ((k : ℝ) / n)) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by nlinarith)
  exact hsum_le.trans (hpee.trans hexp_le)

/-- **Theorem 1 (`\label{general_theorem}`, Section II-B)**: For any BIOS channel `C` and arbitrary
`0 < ε`, `0 < δ < C.biosCapacity`, for all sufficiently large `k` with
`m = ⌊k (1 - C + δ) / (C - δ)⌋`, there exists a systematic binary generator matrix `[I_k | G]`
satisfying `m / k ≤ (1 - C + δ) / (C - δ)` and MLD frame error rate `≤ ε`. -/
theorem general_theorem {Y : Type*} [MeasurableSpace Y] (C : BIOSChannel Y)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδC : δ < C.biosCapacity) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ))
      ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (m : ℝ) / k ≤ (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) ∧
        frameErrorRate (C.blockMeasure (Fin (k + m)))
            (fun u y ↦ C.blockDensity (Fin.append u (u ᵥ* G)) y)
            (densityMLDecoder fun u y ↦ C.blockDensity (Fin.append u (u ᵥ* G)) y) ≤ ε := by
  have hC1 : C.biosCapacity ≤ 1 := C.biosCapacity_le_one
  have hCmδ : 0 < C.biosCapacity - δ := sub_pos.mpr hδC
  have hnum_nn : 0 ≤ 1 - C.biosCapacity + δ := by linarith
  have hR_lt : C.biosCapacity - δ / 2 < C.partialMutualInfo0 (1 / 2) := by
    rw [← C.biosCapacity_eq_partialMutualInfo0_one_half]; linarith
  have hE_pos : 0 < partialErrorExponent C (1 / 2) (C.biosCapacity - δ / 2) :=
    partialErrorExponent_pos C (by norm_num) (by norm_num) hR_lt
  let E := partialErrorExponent C (1 / 2) (C.biosCapacity - δ / 2)
  have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-E)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
        (Or.inl ⟨by norm_num, neg_lt_zero.mpr hE_pos⟩))
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))))
  let k₂ : ℕ := Nat.ceil (2 / δ) + 1
  refine ⟨max k₁ k₂, fun k hk ↦ ?_⟩
  have hk₁' : k₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk₂' : k₂ ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : 1 ≤ k := lt_of_lt_of_le (Nat.succ_pos _) hk₂'
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let m := Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ))
  let n := k + m
  have hm_le : (m : ℝ) / k ≤ (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) := by
    rw [div_le_iff₀ hk_r]
    exact (Nat.floor_le (div_nonneg (mul_nonneg hk_r.le hnum_nn) hCmδ.le)).trans_eq (by ring)
  have hR_le : (k : ℝ) / n ≤ C.biosCapacity - δ / 2 := by
    have hm_gt : (k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ))]
    have hk_2δ : 2 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk₂')
    have hkδ : 2 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hk_2δ
    have hCmδ2 : C.biosCapacity - δ / 2 ≤ 1 := by linarith
    have hCmδ1 : C.biosCapacity - δ ≤ 1 := by linarith
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hn_pos]
    have hm_mul : (k : ℝ) * (1 - C.biosCapacity + δ) - (C.biosCapacity - δ) ≤
        (C.biosCapacity - δ) * m := by
      have h1 := mul_lt_mul_of_pos_left hm_gt hCmδ
      rw [mul_sub_one, mul_div_cancel₀ _ hCmδ.ne'] at h1; linarith
    have hkey : (k : ℝ) ≤ (C.biosCapacity - δ / 2) * (k + m) := by
      have hdiff : (C.biosCapacity - δ) * ((C.biosCapacity - δ / 2) * (k + m) - k) ≥
          (C.biosCapacity - δ / 2) * ((k : ℝ) * (1 - C.biosCapacity + δ) - (C.biosCapacity - δ)) +
            (C.biosCapacity - δ) * ((C.biosCapacity - δ / 2) * k - k) := by
        nlinarith [hm_mul]
      have hid2 : (C.biosCapacity - δ / 2) *
            ((k : ℝ) * (1 - C.biosCapacity + δ) - (C.biosCapacity - δ)) +
          (C.biosCapacity - δ) * ((C.biosCapacity - δ / 2) * k - k) =
          (k : ℝ) * (δ / 2) - (C.biosCapacity - δ) * (C.biosCapacity - δ / 2) := by ring
      have hpos_rhs : 0 ≤ (k : ℝ) * (δ / 2) - (C.biosCapacity - δ) * (C.biosCapacity - δ / 2) := by
        nlinarith [mul_le_mul hCmδ1 hCmδ2 (by linarith : 0 ≤ C.biosCapacity - δ / 2) zero_le_one]
      have hprod : 0 ≤ (C.biosCapacity - δ) * ((C.biosCapacity - δ / 2) * (k + m) - k) := by
        linarith
      nlinarith [(mul_nonneg_iff_of_pos_left hCmδ).mp hprod]
    simpa [n, Nat.cast_add] using hkey
  have hE_ge : E ≤ partialErrorExponent C (1 / 2) ((k : ℝ) / n) :=
    partialErrorExponent_antitone C (by norm_num) (by norm_num) hR_le
  have hpow_le : (2 : ℝ) ^ (-(n : ℝ) * partialErrorExponent C (1 / 2) ((k : ℝ) / n)) ≤
      min ε (1 / 4) := by
    have hk_le_n : (k : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    have hpow1 : (2 : ℝ) ^ (-(n : ℝ) * partialErrorExponent C (1 / 2) ((k : ℝ) / n)) ≤
        (2 : ℝ) ^ (-(k : ℝ) * E) :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr
        (by nlinarith [hE_ge, hE_pos])
    have hpow2 : (2 : ℝ) ^ (-(k : ℝ) * E) = ((2 : ℝ) ^ (-E)) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-E)) k, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    exact hpow1.trans (hpow2 ▸ (hk₁ k hk₁').le)
  let pA := bernoulliMatrixPMF k n (1 / 2) (by norm_num) (by norm_num)
  have hsum_P : (1 : ℝ) ≤
      ∑ _A : Matrix (Fin k) (Fin n) (ZMod 2), if True then (pA _A).toReal else 0 := by
    simp [PMF.sum_toReal_eq_one]
  have havg : ∑ A : Matrix (Fin k) (Fin n) (ZMod 2), (pA A).toReal *
        frameErrorRate (C.blockMeasure (Fin n)) (fun u y ↦ C.blockDensity (u ᵥ* A) y)
          (densityMLDecoder fun u y ↦ C.blockDensity (u ᵥ* A) y) ≤
      1 * min ε (1 / 4) := by
    rw [one_mul]
    exact (random_matrix_ensemble_fer_le C hk_pos).trans hpow_le
  obtain ⟨A, _, hA_fer⟩ := exists_le_of_pmf_filtered pA (P := fun _ ↦ True)
    (fun A ↦ frameErrorRate_nonneg _ _ (fun u y ↦ C.blockDensity_nonneg (u ᵥ* A) y) _)
    one_pos hsum_P havg
  have hrank_le : A.rank ≤ k := by
    have hdim := LinearMap.finrank_range_le A.vecMulLinear
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.generatedBy_def,
      Matrix.finrank_generatedBy] at hdim
    exact hdim
  have hnot_lt : ¬ (A.rank < k) := fun hlt ↦ by
    have hlb := frameErrorRate_ge_half_of_rank_lt C A hlt
      (measurable_densityMLDecoder (fun u y ↦ C.blockDensity (u ᵥ* A) y) fun u ↦
        C.measurable_blockDensity (u ᵥ* A))
    linarith [min_le_right ε (1 / 4 : ℝ)]
  have hrank : A.rank = k := Nat.le_antisymm hrank_le (not_lt.mp hnot_lt)
  obtain ⟨G, hG⟩ := exists_sysMatrix_eq_frameErrorRate_of_rank_eq C A hrank
  exact ⟨G, hm_le, hG ▸ hA_fer.trans (min_le_left _ _)⟩

/-- `sysBlockMeasure` / `sysBlockDensity` formulation of Theorem 1. -/
theorem general_theorem_fromCols {Y : Type*} [MeasurableSpace Y] (C : BIOSChannel Y)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδC : δ < C.biosCapacity) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ) / (C.biosCapacity - δ))
      ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (m : ℝ) / k ≤ (1 - C.biosCapacity + δ) / (C.biosCapacity - δ) ∧
        frameErrorRate (sysBlockMeasure C C k m) (sysBlockDensity C C G)
            (densityMLDecoder (sysBlockDensity C C G)) ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := general_theorem C hε hδ hδC
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨G, hm_le, hfer⟩ := hk₀ k hk
  refine ⟨G, hm_le, ?_⟩
  rw [← frameErrorRate_densityMLDecoder_eq_of_equiv (finAddProdMeasurableEquiv Y k _)
    (measurePreserving_finAddProdMeasurableEquiv C k _) (Equiv.refl _)
    (fun u ↦ C.measurable_blockDensity (Fin.append u (u ᵥ* G)))
    (fun u ↦ measurable_sysBlockDensity C C G u)
    (fun u ↦ C.integral_blockDensity_eq_one (Fin.append u (u ᵥ* G)))
    (fun u ↦ integral_sysBlockDensity_eq_one C C G u)
    (fun u z ↦ blockDensity_append_eq_sysBlockDensity C G u z)]
  exact hfer

end Theorem1General
end Papers.arxiv_2504_13731
end
