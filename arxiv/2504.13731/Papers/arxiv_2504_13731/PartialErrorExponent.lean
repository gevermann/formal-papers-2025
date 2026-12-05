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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2504_13731.BIOSChannel
public import Papers.arxiv_2504_13731.BlockDecoding

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.Hamming
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Matrix Density, Parity Success Probability, Partial Error Exponent, and List Coset Decoding

Formalization of Definition 1, Lemma 2 (`\label{lemma_for_rho}` and Appendix), Theorem 6, and
Theorem 7 from
`arXiv:2504.13731v1`.

## Main declarations

- Matrix ensemble & density: `matrixDensity`, `bernoulliVectorPMF`, `bernoulliMatrixPMF`,
  `expectation_matrixDensity`, `variance_matrixDensity`, `chebyshev_matrixDensity`,
  `prob_abs_matrixDensity_sub_le`.
- Parity-check distribution (Lemma 2): `paritySuccessProb`, `bernoulliVectorPMF_map_dotProduct`,
  `bernoulliMatrixPMF_map_vecMul`, `lemma_for_rho`.
- Partial error exponent (Theorem 6): `partialGallagerIntegrand`, `partialGallagerIntegral`,
  `partialGallagerE0`, `partialErrorExponent`, `continuousOn_partialGallagerE0`,
  `hasDerivWithinAt_partialGallagerE0_zero`, `partialErrorExponent_pos`, `partial_error_exponent`,
  `partial_error_exponent_of_msg`.
- List coset decoding (Theorem 7): `cosetOf`, `lcdaPick`, `lcdaList`, `measurable_lcdaList`,
  `lcda_cond_miss_le_zero_coset`, `lcda_random_zero_coset_miss_le`, `theorem_for_SBGMC`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_13731

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter MeasureTheory Set

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [← Equiv.sum_comp zmod2EquivBool.symm, Fintype.sum_bool, add_comm]; simp
private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a (by simp))
      (Finset.prod_nonneg fun i hi ↦ hf i (by simp [hi])), ih fun i hi ↦ hf i (by simp [hi])]
private lemma sum_toReal_pmfPi_mul_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (g : ι → α → ℝ) :
    ∑ f : ι → α, ((PMF.pi p) f).toReal * ∏ i, g i (f i) =
      ∏ i, ∑ a : α, (p i a).toReal * g i a := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i a ↦ (p i a).toReal * g i a).symm
private lemma exists_le_of_sum_toReal_mul_le {α : Type*} [Fintype α] (p : PMF α)
    {f : α → ℝ} {B : ℝ} (h : ∑ a : α, (p a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hlt; push Not at hlt
  obtain ⟨a₀, ha₀⟩ : ∃ a : α, 0 < (p a).toReal := by
    by_contra h0; push Not at h0
    linarith [PMF.sum_toReal_eq_one p, Finset.sum_eq_zero (s := Finset.univ)
      fun a _ ↦ le_antisymm (h0 a) ENNReal.toReal_nonneg]
  have h1 : B = ∑ a : α, (p a).toReal * B := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  linarith [Finset.sum_lt_sum (s := Finset.univ) (fun a _ ↦
    mul_le_mul_of_nonneg_left (hlt a).le ENNReal.toReal_nonneg)
    ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hlt a₀) ha₀⟩]
private lemma min_one_le_rpow {u γ : ℝ} (hu : 0 ≤ u) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    min (1 : ℝ) u ≤ u ^ γ := by
  by_cases hu1 : u ≤ 1
  · rw [min_eq_right hu1]; rcases eq_or_lt_of_le hu with rfl | hpos
    · exact Real.rpow_nonneg le_rfl γ
    · exact (Real.rpow_one u).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hpos hu1 hγ1)
  · rw [min_eq_left (le_of_not_ge hu1)]; exact Real.one_le_rpow (le_of_not_ge hu1) hγ0
private lemma rpow_inv_one_add_mul_rpow {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) :
    a ^ (1 / (1 + γ)) * (a ^ (1 / (1 + γ))) ^ γ = a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow (div_pos one_pos (by linarith)).ne', zero_mul]
  · rw [← Real.rpow_mul ha, ← Real.rpow_add ha_pos]
    convert Real.rpow_one a using 2; field_simp [(by linarith : (1 + γ) ≠ 0)]
private lemma measurable_of_singleton_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Finite β] {f : α → β} (hf : ∀ b, MeasurableSet (f ⁻¹' {b})) :
    Measurable f := fun s _ ↦ by
  rw [show f ⁻¹' s = ⋃ b ∈ s, f ⁻¹' {b} by ext a; simp]
  exact MeasurableSet.biUnion (Set.toFinite s).countable fun b _ ↦ hf b
private lemma measurable_comp_blockDensity_le {Y α : Type*} [MeasurableSpace Y]
    [MeasurableSpace α] {n : ℕ} (C : BIOSChannel Y) (g : Finset (Fin n → ZMod 2) → α) :
    Measurable fun y ↦
      g (Finset.univ.filter fun u ↦ C.blockDensity 0 y ≤ C.blockDensity u y) := by
  let T : (Fin n → Y) → Finset (Fin n → ZMod 2) := fun y ↦
    Finset.univ.filter fun u ↦ C.blockDensity 0 y ≤ C.blockDensity u y
  have hpt : ∀ R, MeasurableSet (T ⁻¹' {R}) := fun R ↦ by
    rw [show T ⁻¹' {R} = (⋂ u ∈ R, {y | C.blockDensity 0 y ≤ C.blockDensity u y}) ∩
        (⋂ u ∈ Rᶜ, {y | ¬ C.blockDensity 0 y ≤ C.blockDensity u y}) by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_compl, Finset.ext_iff, T, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun hR ↦ ⟨fun u hu ↦ (hR u).mpr hu, fun u hu ↦ by simpa using (hR u).not.mpr hu⟩,
        fun ⟨h1, h2⟩ u ↦ ⟨fun h ↦ by_contra fun hc ↦ h2 u hc h, fun hu ↦ h1 u hu⟩⟩]
    exact (MeasurableSet.biInter R.countable_toSet fun u _ ↦ measurableSet_le
      (C.measurable_blockDensity 0) (C.measurable_blockDensity u)).inter (MeasurableSet.biInter
      Rᶜ.countable_toSet fun u _ ↦ (measurableSet_le (C.measurable_blockDensity 0)
      (C.measurable_blockDensity u)).compl)
  intro s _; rw [show (fun y ↦ g (T y)) ⁻¹' s = ⋃ R ∈ g ⁻¹' s, T ⁻¹' {R} by ext y; simp]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun R _ ↦ hpt R

private lemma blockDensity_blockSymm_add {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (C : BIOSChannel Y) (u x : Fin n → ZMod 2) (v : Fin n → Y) :
    C.blockDensity x (C.blockSymm u v) = C.blockDensity (u + x) v := by
  simpa [add_comm] using (C.blockDensity_add x u v).symm

/-! ### 1. Matrix Density and Bernoulli Matrix Ensemble -/
section MatrixDensityAndEnsemble

/-- Density $S(\mathbf{G})$ of a $k \times m$ binary matrix $\mathbf{G}$ (Definition 1). -/
def matrixDensity {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) : ℝ :=
  (((Finset.univ : Finset (Fin k × Fin m)).filter fun p ↦ G p.1 p.2 ≠ 0).card : ℝ) /
    ((k * m : ℕ) : ℝ)
lemma matrixDensity_def {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    matrixDensity G = (((Finset.univ : Finset (Fin k × Fin m)).filter
      fun p ↦ G p.1 p.2 ≠ 0).card : ℝ) / ((k * m : ℕ) : ℝ) := rfl
theorem matrixDensity_nonneg {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    0 ≤ matrixDensity G := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem matrixDensity_le_one {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    matrixDensity G ≤ 1 := by
  rw [matrixDensity_def]; by_cases hkm : (k * m : ℕ) = 0
  · simp [hkm]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkm))).mpr
      (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp))
theorem matrixDensity_eq_sum_hammingNorm {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    matrixDensity G = (∑ i : Fin k, (hammingNorm (G.row i) : ℝ)) / ((k * m : ℕ) : ℝ) := by
  rw [matrixDensity_def]; congr 1; exact_mod_cast (by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hammingNorm, Finset.card_filter]; rfl :
    ((Finset.univ : Finset (Fin k × Fin m)).filter fun p ↦ G p.1 p.2 ≠ 0).card =
      ∑ i : Fin k, hammingNorm (G.row i))
/-- Product Bernoulli($\rho$) distribution on length-`n` binary vectors `Fin n → ZMod 2`. -/
def bernoulliVectorPMF (n : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : PMF (Fin n → ZMod 2) :=
  PMF.pi fun _ : Fin n ↦ bernoulliZMod2PMF ρ hρ0 hρ1
@[simp] theorem bernoulliVectorPMF_apply (n : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : Fin n → ZMod 2) :
    bernoulliVectorPMF n ρ hρ0 hρ1 x = ∏ i : Fin n, bernoulliZMod2PMF ρ hρ0 hρ1 (x i) := rfl
private lemma toReal_bernoulliZMod2PMF_ite (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (a : ZMod 2) :
    (bernoulliZMod2PMF ρ hρ0 hρ1 a).toReal = if a = 0 then 1 - ρ else ρ := by
  rcases zmod2_cases a with rfl | rfl <;>
    [rw [toReal_bernoulliZMod2PMF_zero]; rw [toReal_bernoulliZMod2PMF_one]] <;> simp
theorem toReal_bernoulliVectorPMF_apply (n : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : Fin n → ZMod 2) :
    (bernoulliVectorPMF n ρ hρ0 hρ1 x).toReal =
      (1 - ρ) ^ (n - hammingNorm x) * ρ ^ hammingNorm x := by
  rw [bernoulliVectorPMF_apply, ENNReal.toReal_prod]
  simp_rw [toReal_bernoulliZMod2PMF_ite, TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm,
    Fintype.card_fin]
theorem toReal_bernoulliVectorPMF_zero (n : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (bernoulliVectorPMF n ρ hρ0 hρ1 0).toReal = (1 - ρ) ^ n := by
  rw [toReal_bernoulliVectorPMF_apply, hammingNorm_zero]; simp
theorem toReal_bernoulliVectorPMF_half (n : ℕ) (x : Fin n → ZMod 2) :
    (bernoulliVectorPMF n (1 / 2) (by norm_num) (by norm_num) x).toReal = (2 : ℝ)⁻¹ ^ n := by
  rw [toReal_bernoulliVectorPMF_apply, show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
    show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ← pow_add,
    Nat.sub_add_cancel (by simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := x)))]
/-- Bernoulli($\rho$) random matrix ensemble on $k \times m$ binary matrices. -/
def bernoulliMatrixPMF (k m : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    PMF (Matrix (Fin k) (Fin m) (ZMod 2)) :=
  (PMF.pi fun _ : Fin k × Fin m ↦ bernoulliZMod2PMF ρ hρ0 hρ1).map
    fun f ↦ Matrix.of fun i j ↦ f (i, j)
@[simp] theorem bernoulliMatrixPMF_apply (k m : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    bernoulliMatrixPMF k m ρ hρ0 hρ1 G =
      ∏ p : Fin k × Fin m, bernoulliZMod2PMF ρ hρ0 hρ1 (G p.1 p.2) := by
  rw [bernoulliMatrixPMF, PMF.map_apply, tsum_eq_single (fun p ↦ G p.1 p.2)]
  · split_ifs with h <;> [rw [PMF.pi_apply]; exact absurd (by ext; rfl) h]
  · intro f hf; simp [show G ≠ Matrix.of fun i j ↦ f (i, j) from
      fun h ↦ hf (funext fun p ↦ (congr_fun (congr_fun h p.1) p.2).symm)]
theorem toReal_bernoulliMatrixPMF_apply (k m : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal =
      (1 - ρ) ^ (k * m -
        ((Finset.univ : Finset (Fin k × Fin m)).filter fun p ↦ G p.1 p.2 ≠ 0).card) *
        ρ ^ ((Finset.univ : Finset (Fin k × Fin m)).filter fun p ↦ G p.1 p.2 ≠ 0).card := by
  rw [bernoulliMatrixPMF_apply, ENNReal.toReal_prod]
  let x : Fin k × Fin m → ZMod 2 := fun p ↦ G p.1 p.2
  change (∏ p : Fin k × Fin m, (bernoulliZMod2PMF ρ hρ0 hρ1 (x p)).toReal) = _
  simp_rw [toReal_bernoulliZMod2PMF_ite,
    TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm (x := x)]; simp [x, hammingNorm]
theorem bernoulliMatrixPMF_map_col (k m : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (bernoulliMatrixPMF k m ρ hρ0 hρ1).map (fun G (j : Fin m) (i : Fin k) ↦ G i j) =
      PMF.pi fun _ : Fin m ↦ bernoulliVectorPMF k ρ hρ0 hρ1 := by
  ext C; rw [PMF.map_apply, tsum_eq_single (Matrix.of fun i j ↦ C j i)]
  · split_ifs with h
    · rw [bernoulliMatrixPMF_apply, PMF.pi_apply, Fintype.prod_prod_type, Finset.prod_comm]; rfl
    · exact absurd rfl h
  · intro G hG; simp [show C ≠ fun j i ↦ G i j from
      fun h ↦ hG (by ext i j; exact (congr_fun (congr_fun h j) i).symm)]
private lemma expectation_matrix_prod_indicator {k m : ℕ} (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (S : Finset (Fin k × Fin m)) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal *
      ∏ p ∈ S, (if G p.1 p.2 ≠ 0 then (1 : ℝ) else 0) = ρ ^ S.card := by
  let e : (Fin k × Fin m → ZMod 2) ≃ Matrix (Fin k) (Fin m) (ZMod 2) :=
    ⟨fun f ↦ Matrix.of fun i j ↦ f (i, j), fun G p ↦ G p.1 p.2, fun _ ↦ rfl, fun G ↦ by ext; rfl⟩
  let g : Fin k × Fin m → ZMod 2 → ℝ := fun q a ↦ if q ∈ S then (if a ≠ 0 then 1 else 0) else 1
  rw [← Equiv.sum_comp e, Finset.sum_congr rfl fun f _ ↦ by
    rw [show bernoulliMatrixPMF k m ρ hρ0 hρ1 (e f) = (PMF.pi fun _ ↦
        bernoulliZMod2PMF ρ hρ0 hρ1) f from by rw [bernoulliMatrixPMF_apply, PMF.pi_apply]; rfl,
      show (∏ p ∈ S, if (e f) p.1 p.2 ≠ 0 then (1 : ℝ) else 0) = ∏ q, g q (f q) from by
        dsimp [g, e]; rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]; rfl],
    sum_toReal_pmfPi_mul_prod]
  simp_rw [show ∀ q, (∑ a : ZMod 2, (bernoulliZMod2PMF ρ hρ0 hρ1 a).toReal * g q a) =
      if q ∈ S then ρ else 1 from fun q ↦ by
    rw [sum_zmod2, toReal_bernoulliZMod2PMF_zero, toReal_bernoulliZMod2PMF_one]
    by_cases hq : q ∈ S <;> simp [g, hq, show (1 : ZMod 2) ≠ 0 by decide],
    Finset.prod_ite_mem Finset.univ S, Finset.univ_inter, Finset.prod_const]
theorem expectation_matrixDensity {k m : ℕ} (hkm : 0 < k * m) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
      (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal * matrixDensity G = ρ := by
  simp_rw [show ∀ G : Matrix (Fin k) (Fin m) (ZMod 2), matrixDensity G =
      (∑ p : Fin k × Fin m, if G p.1 p.2 ≠ 0 then (1 : ℝ) else 0) / ((k * m : ℕ) : ℝ)
      from fun G ↦ by rw [matrixDensity_def]; simp [Finset.card_filter],
    ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [show ∀ p : Fin k × Fin m, ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
      (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal * (if G p.1 p.2 ≠ 0 then (1 : ℝ) else 0) = ρ
    from fun p ↦ by simpa using expectation_matrix_prod_indicator ρ hρ0 hρ1 {p},
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr hkm.ne')]
theorem variance_matrixDensity {k m : ℕ} (hkm : 0 < k * m) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
      (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal * (matrixDensity G - ρ) ^ 2 =
        ρ * (1 - ρ) / ((k * m : ℕ) : ℝ) := by
  set pG := bernoulliMatrixPMF k m ρ hρ0 hρ1; set N : ℝ := ((k * m : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hkm
  let X : Fin k × Fin m → Matrix (Fin k) (Fin m) (ZMod 2) → ℝ :=
    fun p G ↦ if G p.1 p.2 ≠ 0 then 1 else 0
  let Y : Fin k × Fin m → Matrix (Fin k) (Fin m) (ZMod 2) → ℝ := fun p G ↦ X p G - ρ
  have h1 : ∀ p, ∑ G, (pG G).toReal * X p G = ρ :=
    fun p ↦ by simpa [X, pG] using expectation_matrix_prod_indicator ρ hρ0 hρ1 {p}
  have hcov : ∀ p q, ∑ G, (pG G).toReal * (Y p G * Y q G) =
      if p = q then ρ * (1 - ρ) else 0 := fun p q ↦ by
    simp_rw [show ∀ G, (pG G).toReal * (Y p G * Y q G) = (pG G).toReal * (X p G * X q G) -
        ρ * ((pG G).toReal * X p G) - ρ * ((pG G).toReal * X q G) + (pG G).toReal * (ρ * ρ)
      from fun G ↦ by dsimp [Y]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, h1]
    by_cases hpq : p = q
    · subst hpq; simp_rw [show ∀ G, X p G * X p G = X p G from fun G ↦ by
        dsimp [X]; split_ifs <;> norm_num, h1]; simp; ring
    · have h2 := expectation_matrix_prod_indicator ρ hρ0 hρ1 {p, q}
      simp_rw [Finset.prod_pair hpq] at h2
      rw [show ∑ G, (pG G).toReal * (X p G * X q G) = ρ ^ 2 from by
        simpa [X, pG, mul_assoc, Finset.card_pair hpq] using h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpq]; ring
  simp_rw [show ∀ G, (pG G).toReal * (matrixDensity G - ρ) ^ 2 =
      (∑ p, ∑ q, (pG G).toReal * (Y p G * Y q G)) / N ^ 2 from fun G ↦ by
      rw [show matrixDensity G - ρ = (∑ p, Y p G) / N by
        rw [show matrixDensity G = (∑ p, X p G) / N by
          rw [matrixDensity_def]; simp [X, N, Finset.card_filter]]
        simp [Y, Finset.sum_sub_distrib, nsmul_eq_mul, sub_div, show ((k * m : ℕ) : ℝ) = N from rfl,
          mul_div_cancel_left₀ ρ hN.ne'], div_pow, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, mul_div_assoc], ← Finset.sum_div]
  rw [Finset.sum_comm, show (∑ p : Fin k × Fin m, ∑ G, ∑ q, (pG G).toReal * (Y p G * Y q G)) =
      (k : ℝ) * m * (ρ * (1 - ρ)) from by
    simp_rw [Finset.sum_congr rfl fun p _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ ↦ hcov p q)]
    simp [nsmul_eq_mul, Nat.cast_mul], show N = (k : ℝ) * m by simp only [N, Nat.cast_mul]]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_right hkm).ne'),
    (Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hkm).ne')]
theorem chebyshev_matrixDensity {k m : ℕ} (hkm : 0 < k * m) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
      (if η < |matrixDensity G - ρ| then (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal else 0) ≤
        ρ * (1 - ρ) / (((k * m : ℕ) : ℝ) * η ^ 2) :=
  (Finset.sum_le_sum fun G _ ↦ by
    split_ifs with h
    · exact le_mul_of_one_le_right ENNReal.toReal_nonneg ((one_le_div (sq_pos_of_pos hη)).mpr
        ((sq_abs (matrixDensity G - ρ)) ▸ pow_le_pow_left₀ hη.le h.le 2))
    · positivity).trans_eq (by
    simp_rw [← mul_div_assoc, ← Finset.sum_div, variance_matrixDensity hkm ρ hρ0 hρ1, div_div])
/-- Weak law of large numbers for `matrixDensity`. -/
theorem prob_abs_matrixDensity_sub_le (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ {k m : ℕ}, N ≤ k * m →
      1 - η ≤ ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (if |matrixDensity G - ρ| ≤ η then (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal else 0) := by
  refine ⟨Nat.ceil (1 / (4 * η ^ 3)) + 1, fun {k m} hkm ↦ ?_⟩
  have hkm_pos : 0 < k * m := lt_of_lt_of_le (Nat.succ_pos _) hkm
  have hkm_ge : 1 / (4 * η ^ 3) ≤ ((k * m : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hkm)
  have htail : ρ * (1 - ρ) / (((k * m : ℕ) : ℝ) * η ^ 2) ≤ η := by
    rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hkm_pos) (sq_pos_of_pos hη)),
      div_le_iff₀ (by positivity : (0 : ℝ) < 4 * η ^ 3)] at *
    nlinarith [sq_nonneg (ρ - 1 / 2)]
  have hsplit : (∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        (if |matrixDensity G - ρ| ≤ η then (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal else 0)) +
      (∑ G : Matrix (Fin k) (Fin m) (ZMod 2), (if η < |matrixDensity G - ρ| then
        (bernoulliMatrixPMF k m ρ hρ0 hρ1 G).toReal else 0)) = 1 := by
    rw [← Finset.sum_add_distrib, ← PMF.sum_toReal_eq_one (bernoulliMatrixPMF k m ρ hρ0 hρ1)]
    exact Finset.sum_congr rfl fun G _ ↦ by
      by_cases h : |matrixDensity G - ρ| ≤ η <;> simp [h, not_lt_of_ge, lt_of_not_ge]
  linarith [chebyshev_matrixDensity hkm_pos ρ hρ0 hρ1 hη]
end MatrixDensityAndEnsemble

/-! ### 2. Lemma 2: Parity-Check Success Probability and Weight Bounds -/
section ParitySuccessProbAndLemma2

/-- Parity-check bit success probability $\rho_\omega = \frac{1 - (1 - 2\rho)^\omega}{2}$. -/
def paritySuccessProb (ρ : ℝ) (ω : ℕ) : ℝ := (1 - (1 - 2 * ρ) ^ ω) / 2
lemma paritySuccessProb_def (ρ : ℝ) (ω : ℕ) :
    paritySuccessProb ρ ω = (1 - (1 - 2 * ρ) ^ ω) / 2 := rfl
@[simp] theorem paritySuccessProb_zero (ρ : ℝ) : paritySuccessProb ρ 0 = 0 := by
  simp [paritySuccessProb_def]
@[simp] theorem paritySuccessProb_one (ρ : ℝ) : paritySuccessProb ρ 1 = ρ := by
  rw [paritySuccessProb_def, pow_one]; ring
theorem one_sub_paritySuccessProb (ρ : ℝ) (ω : ℕ) :
    1 - paritySuccessProb ρ ω = (1 + (1 - 2 * ρ) ^ ω) / 2 := by rw [paritySuccessProb_def]; ring

private lemma abs_one_sub_two_mul_pow_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ω : ℕ) :
    |(1 - 2 * ρ) ^ ω| ≤ 1 := by
  rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith, by linarith⟩) ω).trans_eq (one_pow ω)
theorem paritySuccessProb_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ω : ℕ) :
    0 ≤ paritySuccessProb ρ ω := by
  rw [paritySuccessProb_def]; linarith [(abs_le.mp (abs_one_sub_two_mul_pow_le_one hρ0 hρ1 ω)).2]
theorem paritySuccessProb_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ω : ℕ) :
    paritySuccessProb ρ ω ≤ 1 := by
  rw [paritySuccessProb_def]; linarith [(abs_le.mp (abs_one_sub_two_mul_pow_le_one hρ0 hρ1 ω)).1]
theorem paritySuccessProb_le_half {ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) (ω : ℕ) :
    paritySuccessProb ρ ω ≤ 1 / 2 := by
  rw [paritySuccessProb_def]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - 2 * ρ) ω]
theorem paritySuccessProb_mono {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) {ω₁ ω₂ : ℕ}
    (hω : ω₁ ≤ ω₂) : paritySuccessProb ρ ω₁ ≤ paritySuccessProb ρ ω₂ := by
  rw [paritySuccessProb_def, paritySuccessProb_def]
  linarith [pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - 2 * ρ) (by linarith : 1 - 2 * ρ ≤ 1) hω]
theorem le_paritySuccessProb {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) {ω : ℕ} (hω : 1 ≤ ω) :
    ρ ≤ paritySuccessProb ρ ω := by
  simpa only [paritySuccessProb_one] using paritySuccessProb_mono hρ0 hρ1 hω
theorem paritySuccessProb_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {ω : ℕ} (hω : 1 ≤ ω) :
    0 < paritySuccessProb ρ ω := lt_of_lt_of_le hρ0 (le_paritySuccessProb hρ0.le hρ1 hω)
theorem paritySuccessProb_half {ω : ℕ} (hω : 1 ≤ ω) :
    paritySuccessProb (1 / 2) ω = 1 / 2 := by
  rw [paritySuccessProb_def, show 1 - 2 * (1 / 2 : ℝ) = 0 by ring,
    zero_pow (Nat.pos_iff_ne_zero.mp hω)]; ring
theorem paritySuccessProb_tendsto_half {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (paritySuccessProb ρ) atTop (𝓝 (1 / 2)) := by
  have hpow : Tendsto (fun ω : ℕ ↦ (1 - 2 * ρ) ^ ω) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨by linarith, by linarith⟩)
  change Tendsto (fun ω ↦ (1 - (1 - 2 * ρ) ^ ω) / 2) atTop (𝓝 (1 / 2))
  convert ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const 2 using 1; norm_num

private lemma sum_bernoulliVector_dotProduct_eq_one (k : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (u : Fin k → ZMod 2) :
    ∑ g : Fin k → ZMod 2, (bernoulliVectorPMF k ρ hρ0 hρ1 g).toReal *
      (if u ⬝ᵥ g = 1 then (1 : ℝ) else 0) = paritySuccessProb ρ (hammingNorm u) := by
  induction k with
  | zero =>
    rw [Subsingleton.elim u 0, Fintype.sum_unique, bernoulliVectorPMF_apply, Fin.prod_univ_zero,
      ENNReal.toReal_one, one_mul, hammingNorm_zero, paritySuccessProb_zero]
    simp [dotProduct, show (0 : ZMod 2) ≠ 1 by decide]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) ↦ ZMod 2)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hwt : hammingNorm u = (if u 0 = 0 then 0 else 1) + hammingNorm (Fin.tail u) := by
      simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ]
      change (if u 0 ≠ 0 then 1 else 0) + _ = (if u 0 = 0 then 0 else 1) + _
      by_cases hu0 : u 0 = 0 <;> simp [hu0] <;> rfl
    simp_rw [show ∀ b g', (bernoulliVectorPMF (k + 1) ρ hρ0 hρ1 (e (b, g'))).toReal =
        (bernoulliZMod2PMF ρ hρ0 hρ1 b).toReal * (bernoulliVectorPMF k ρ hρ0 hρ1 g').toReal from
      fun b g' ↦ by rw [bernoulliVectorPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succ,
        bernoulliVectorPMF_apply, ENNReal.toReal_prod]; rfl,
      show ∀ b g', u ⬝ᵥ e (b, g') = u 0 * b + Fin.tail u ⬝ᵥ g' from fun b g' ↦ by
        rw [dotProduct, Fin.sum_univ_succ]; simp [e, dotProduct]; rfl,
      mul_assoc, ← Finset.mul_sum, sum_zmod2, toReal_bernoulliZMod2PMF_zero,
      toReal_bernoulliZMod2PMF_one]
    rcases zmod2_cases (u 0) with hu0 | hu0
    · simp only [hu0, zero_mul, zero_add, hwt, ↓reduceIte, ih (Fin.tail u)]; ring
    · have hsum_ne : ∑ g', (bernoulliVectorPMF k ρ hρ0 hρ1 g').toReal *
            (if Fin.tail u ⬝ᵥ g' ≠ 1 then (1 : ℝ) else 0) =
          1 - paritySuccessProb ρ (hammingNorm (Fin.tail u)) := by
        have h1 : ∑ g', ((bernoulliVectorPMF k ρ hρ0 hρ1 g').toReal * (if Fin.tail u ⬝ᵥ g' = 1
            then (1 : ℝ) else 0) + (bernoulliVectorPMF k ρ hρ0 hρ1 g').toReal *
            (if Fin.tail u ⬝ᵥ g' ≠ 1 then (1 : ℝ) else 0)) = 1 :=
          (Finset.sum_congr rfl fun g' _ ↦ by by_cases h : Fin.tail u ⬝ᵥ g' = 1 <;> simp [h]).trans
            (PMF.sum_toReal_eq_one (bernoulliVectorPMF k ρ hρ0 hρ1))
        rw [Finset.sum_add_distrib, ih (Fin.tail u)] at h1; linarith
      simp_rw [hu0, one_mul, zero_add, show ∀ g', (if (1 : ZMod 2) + Fin.tail u ⬝ᵥ g' = 1
          then (1 : ℝ) else 0) = if Fin.tail u ⬝ᵥ g' ≠ 1 then (1 : ℝ) else 0 from fun g' ↦ by
          rcases zmod2_cases (Fin.tail u ⬝ᵥ g') with h | h <;> simp [h],
        ih (Fin.tail u), hsum_ne, show hammingNorm u = 1 + hammingNorm (Fin.tail u) from by
          simp [hwt, hu0], paritySuccessProb_def, add_comm 1 _, pow_succ]; ring
theorem bernoulliVectorPMF_map_dotProduct (k : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (u : Fin k → ZMod 2) :
    (bernoulliVectorPMF k ρ hρ0 hρ1).map (fun g ↦ u ⬝ᵥ g) =
      bernoulliZMod2PMF (paritySuccessProb ρ (hammingNorm u))
        (paritySuccessProb_nonneg hρ0 hρ1 _) (paritySuccessProb_le_one hρ0 hρ1 _) := by
  have h1 : ((bernoulliVectorPMF k ρ hρ0 hρ1).map (fun g ↦ u ⬝ᵥ g) 1).toReal =
      paritySuccessProb ρ (hammingNorm u) := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun g _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ g; exact ENNReal.zero_ne_top]]
    exact (Finset.sum_congr rfl fun g _ ↦ by by_cases h : u ⬝ᵥ g = 1 <;> simp [h, eq_comm]).trans
      (sum_bernoulliVector_dotProduct_eq_one k ρ hρ0 hρ1 u)
  have hsum : (((bernoulliVectorPMF k ρ hρ0 hρ1).map (fun g ↦ u ⬝ᵥ g)) 0).toReal +
      (((bernoulliVectorPMF k ρ hρ0 hρ1).map (fun g ↦ u ⬝ᵥ g)) 1).toReal = 1 := by
    rw [← sum_zmod2 (fun x ↦ (((bernoulliVectorPMF k ρ hρ0 hρ1).map (fun g ↦ u ⬝ᵥ g)) x).toReal)]
    exact PMF.sum_toReal_eq_one _
  ext x; rcases zmod2_cases x with rfl | rfl <;>
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  · rw [toReal_bernoulliZMod2PMF_zero]; linarith
  · rw [toReal_bernoulliZMod2PMF_one, h1]
/-- **Lemma 2 (distribution)**: For fixed message `u` and `G ~ bernoulliMatrixPMF k m ρ`,
`u ᵥ* G` follows `bernoulliVectorPMF m (paritySuccessProb ρ (hammingNorm u))`. -/
theorem bernoulliMatrixPMF_map_vecMul (k m : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (u : Fin k → ZMod 2) :
    (bernoulliMatrixPMF k m ρ hρ0 hρ1).map (fun G ↦ u ᵥ* G) =
      bernoulliVectorPMF m (paritySuccessProb ρ (hammingNorm u))
        (paritySuccessProb_nonneg hρ0 hρ1 _) (paritySuccessProb_le_one hρ0 hρ1 _) := by
  classical
  rw [show (fun G : Matrix (Fin k) (Fin m) (ZMod 2) ↦ u ᵥ* G) =
      (fun C : Fin m → Fin k → ZMod 2 ↦ fun j ↦ u ⬝ᵥ C j) ∘ (fun G j i ↦ G i j) from by
    funext G j; change (u ᵥ* G) j = u ⬝ᵥ fun i ↦ G i j; simp [Matrix.vecMul, dotProduct],
    ← PMF.map_comp, bernoulliMatrixPMF_map_col]
  ext y; rw [PMF.map_apply, bernoulliVectorPMF_apply, tsum_fintype]
  rw [show (∏ j : Fin m, bernoulliZMod2PMF (paritySuccessProb ρ (hammingNorm u))
          (paritySuccessProb_nonneg hρ0 hρ1 _) (paritySuccessProb_le_one hρ0 hρ1 _) (y j)) =
      ∏ j : Fin m, ∑ g, if y j = u ⬝ᵥ g then bernoulliVectorPMF k ρ hρ0 hρ1 g else 0 from
    Finset.prod_congr rfl fun j _ ↦ by
      rw [← bernoulliVectorPMF_map_dotProduct k ρ hρ0 hρ1 u, PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun g _ ↦ by simp, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_; by_cases hy : y = fun j ↦ u ⬝ᵥ C j
  · subst hy; simp [PMF.pi_apply]
  · obtain ⟨j, hj⟩ : ∃ j, y j ≠ u ⬝ᵥ C j := by by_contra h; push Not at h; exact hy (funext h)
    simp only [hy, ↓reduceIte]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)).symm
theorem toReal_bernoulliVectorPMF_paritySuccessProb_le {m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1 / 2) {ω T : ℕ} (hT : T ≤ ω) (x : Fin m → ZMod 2) :
    (bernoulliVectorPMF m (paritySuccessProb ρ ω)
        (paritySuccessProb_nonneg hρ0 (hρ1.trans (by norm_num)) ω)
        (paritySuccessProb_le_one hρ0 (hρ1.trans (by norm_num)) ω) x).toReal ≤
      (bernoulliVectorPMF m (paritySuccessProb ρ ω)
        (paritySuccessProb_nonneg hρ0 (hρ1.trans (by norm_num)) ω)
        (paritySuccessProb_le_one hρ0 (hρ1.trans (by norm_num)) ω) 0).toReal ∧
    (bernoulliVectorPMF m (paritySuccessProb ρ ω)
        (paritySuccessProb_nonneg hρ0 (hρ1.trans (by norm_num)) ω)
        (paritySuccessProb_le_one hρ0 (hρ1.trans (by norm_num)) ω) 0).toReal ≤
      (1 - paritySuccessProb ρ T) ^ m := by
  have h0 : 0 ≤ paritySuccessProb ρ ω := paritySuccessProb_nonneg hρ0 (hρ1.trans (by norm_num)) ω
  have hhalf : paritySuccessProb ρ ω ≤ 1 / 2 := paritySuccessProb_le_half hρ1 ω
  rw [toReal_bernoulliVectorPMF_apply, toReal_bernoulliVectorPMF_zero]
  have hwt : hammingNorm x ≤ m := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := x))
  refine ⟨?_, pow_le_pow_left₀ (by linarith) (by linarith [paritySuccessProb_mono hρ0 hρ1 hT]) m⟩
  calc (1 - paritySuccessProb ρ ω) ^ (m - hammingNorm x) * paritySuccessProb ρ ω ^ hammingNorm x
      ≤ (1 - paritySuccessProb ρ ω) ^ (m - hammingNorm x) *
          (1 - paritySuccessProb ρ ω) ^ hammingNorm x :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) _) (pow_nonneg (by linarith) _)
    _ = (1 - paritySuccessProb ρ ω) ^ m := by rw [← pow_add, Nat.sub_add_cancel hwt]
/-- **Lemma 2 (`lemma_for_rho`)**: For `0 ≤ ρ ≤ 1 / 2` and `T ≤ hammingNorm u`,
`Pr{u ᵥ* G = x} ≤ Pr{u ᵥ* G = 0} ≤ (1 - paritySuccessProb ρ T) ^ m`. -/
theorem lemma_for_rho {k m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    {u : Fin k → ZMod 2} {T : ℕ} (hT : T ≤ hammingNorm u) (x : Fin m → ZMod 2) :
    ((bernoulliMatrixPMF k m ρ hρ0 (hρ1.trans (by norm_num))).map (fun G ↦ u ᵥ* G) x).toReal ≤
      ((bernoulliMatrixPMF k m ρ hρ0 (hρ1.trans (by norm_num))).map (fun G ↦ u ᵥ* G) 0).toReal ∧
    ((bernoulliMatrixPMF k m ρ hρ0 (hρ1.trans (by norm_num))).map (fun G ↦ u ᵥ* G) 0).toReal ≤
      (1 - paritySuccessProb ρ T) ^ m := by
  rw [bernoulliMatrixPMF_map_vecMul]
  exact toReal_bernoulliVectorPMF_paritySuccessProb_le hρ0 hρ1 hT x
end ParitySuccessProbAndLemma2

/-! ### 3. Partial Error Exponent and Theorem 6 -/

section PartialErrorExponentSection

section IntegrandAndE0
variable {Y : Type*} [MeasurableSpace Y]

/-- Integrand of Gallager's partial exponent function for BIOS channel `C`. -/
def partialGallagerIntegrand (C : BIOSChannel Y) (p γ : ℝ) (y : Y) : ℝ :=
  (C.condDensity 0 y) ^ (1 / (1 + γ)) * ((1 - p) * (C.condDensity 0 y) ^ (1 / (1 + γ)) +
    p * (C.condDensity 1 y) ^ (1 / (1 + γ))) ^ γ
lemma partialGallagerIntegrand_def (C : BIOSChannel Y) (p γ : ℝ) (y : Y) :
    partialGallagerIntegrand C p γ y = (C.condDensity 0 y) ^ (1 / (1 + γ)) *
      ((1 - p) * (C.condDensity 0 y) ^ (1 / (1 + γ)) +
        p * (C.condDensity 1 y) ^ (1 / (1 + γ))) ^ γ := rfl
/-- Integral inside Gallager's partial exponent `partialGallagerE0`. -/
def partialGallagerIntegral (C : BIOSChannel Y) (p γ : ℝ) : ℝ :=
  ∫ y, partialGallagerIntegrand C p γ y ∂C.baseMeasure
lemma partialGallagerIntegral_def (C : BIOSChannel Y) (p γ : ℝ) :
    partialGallagerIntegral C p γ = ∫ y, partialGallagerIntegrand C p γ y ∂C.baseMeasure := rfl
/-- Gallager partial error exponent function $E_0(p, \gamma)$ (base 2). -/
def partialGallagerE0 (C : BIOSChannel Y) (p γ : ℝ) : ℝ :=
  -Real.logb 2 (partialGallagerIntegral C p γ)
lemma partialGallagerE0_def (C : BIOSChannel Y) (p γ : ℝ) :
    partialGallagerE0 C p γ = -Real.logb 2 (partialGallagerIntegral C p γ) := rfl
/-- Partial error exponent $E(p, R) = \sup_{0 \le \gamma \le 1} (E_0(p, \gamma) - \gamma R)$. -/
def partialErrorExponent (C : BIOSChannel Y) (p R : ℝ) : ℝ :=
  sSup ((fun γ ↦ partialGallagerE0 C p γ - γ * R) '' Set.Icc 0 1)
lemma partialErrorExponent_def (C : BIOSChannel Y) (p R : ℝ) :
    partialErrorExponent C p R =
      sSup ((fun γ ↦ partialGallagerE0 C p γ - γ * R) '' Set.Icc 0 1) := rfl
private lemma partialGallagerIntegrand_eq_zero_of_eq_zero (C : BIOSChannel Y) (p : ℝ) {γ : ℝ}
    (hγ : -1 < γ) {y : Y} (hy : C.condDensity 0 y = 0) :
    partialGallagerIntegrand C p γ y = 0 := by
  rw [partialGallagerIntegrand_def, hy, Real.zero_rpow (div_pos one_pos (by linarith)).ne',
    zero_mul]
theorem measurable_partialGallagerIntegrand (C : BIOSChannel Y) (p γ : ℝ) :
    Measurable (partialGallagerIntegrand C p γ) :=
  ((C.measurable_condDensity 0).pow_const _).mul
    ((((C.measurable_condDensity 0).pow_const _).const_mul (1 - p)).add
      (((C.measurable_condDensity 1).pow_const _).const_mul p) |>.pow_const _)
theorem partialGallagerIntegrand_nonneg (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (γ : ℝ) (y : Y) : 0 ≤ partialGallagerIntegrand C p γ y :=
  mul_nonneg (Real.rpow_nonneg (C.condDensity_nonneg 0 y) _) (Real.rpow_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg (C.condDensity_nonneg 0 y) _))
    (mul_nonneg hp0 (Real.rpow_nonneg (C.condDensity_nonneg 1 y) _))) _)
@[simp] theorem partialGallagerIntegrand_zero (C : BIOSChannel Y) (p : ℝ) (y : Y) :
    partialGallagerIntegrand C p 0 y = C.condDensity 0 y := by simp [partialGallagerIntegrand_def]
private lemma partialGallagerIntegrand_le_weighted (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (y : Y) :
    partialGallagerIntegrand C p γ y ≤
      (1 / (1 + γ)) * C.condDensity 0 y + (γ / (1 + γ)) * C.outputDensity p y := by
  let a := C.condDensity 0 y; let b := C.condDensity 1 y; let s : ℝ := 1 / (1 + γ)
  have ha := C.condDensity_nonneg 0 y; have hb := C.condDensity_nonneg 1 y
  have h1γ_pos : 0 < 1 + γ := by linarith
  rcases eq_or_lt_of_le hγ0 with rfl | _
  · simp [partialGallagerIntegrand_def]
  · have hmean : ((1 - p) * a ^ s + p * b ^ s) ^ (1 + γ) ≤ (1 - p) * a + p * b := by
      have hm := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset Bool)
        (fun i ↦ cond i (1 - p) p) (fun i ↦ cond i (a ^ s) (b ^ s))
        (fun i _ ↦ by cases i <;> [exact hp0; exact sub_nonneg.mpr hp1]) (by simp)
        (fun i _ ↦ by cases i <;> [exact Real.rpow_nonneg hb _; exact Real.rpow_nonneg ha _])
        (by linarith : (1 : ℝ) ≤ 1 + γ)
      simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at hm
      rwa [← Real.rpow_mul ha, ← Real.rpow_mul hb,
        show s * (1 + γ) = 1 by dsimp [s]; field_simp [h1γ_pos.ne'],
        Real.rpow_one, Real.rpow_one] at hm
    have hz_nn : 0 ≤ (1 - p) * a ^ s + p * b ^ s := add_nonneg
      (mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg ha _))
      (mul_nonneg hp0 (Real.rpow_nonneg hb _))
    have hz_pow : ((1 - p) * a ^ s + p * b ^ s) ^ γ ≤ (C.outputDensity p y) ^ (γ / (1 + γ)) := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hz_nn _) hmean (div_nonneg hγ0 h1γ_pos.le)
      rw [← Real.rpow_mul hz_nn, show (1 + γ) * (γ / (1 + γ)) = γ by field_simp [h1γ_pos.ne']] at hp
      simpa [BIOSChannel.outputDensity_def, a, b] using hp
    calc partialGallagerIntegrand C p γ y ≤ a ^ s * (C.outputDensity p y) ^ (γ / (1 + γ)) :=
          mul_le_mul_of_nonneg_left hz_pow (Real.rpow_nonneg ha _)
      _ ≤ s * a + (γ / (1 + γ)) * C.outputDensity p y := Real.geom_mean_le_arith_mean2_weighted
          (div_pos one_pos h1γ_pos).le (div_nonneg hγ0 h1γ_pos.le) ha
          (C.outputDensity_nonneg hp0 hp1 y) (by dsimp [s]; field_simp [h1γ_pos.ne'])
theorem partialGallagerIntegrand_le_add (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (y : Y) :
    partialGallagerIntegrand C p γ y ≤ 2 * C.condDensity 0 y + C.condDensity 1 y := by
  have h1 := partialGallagerIntegrand_le_weighted C hp0 hp1 hγ0 y
  have ha := C.condDensity_nonneg 0 y; have hb := C.condDensity_nonneg 1 y
  have h1γ : 0 < 1 + γ := by linarith
  have hs : 1 / (1 + γ) ≤ 1 := div_le_one_of_le₀ (by linarith) h1γ.le
  have ht : γ / (1 + γ) ≤ 1 := (div_le_one h1γ).mpr (by linarith)
  have hP : C.outputDensity p y ≤ C.condDensity 0 y + C.condDensity 1 y := by
    rw [BIOSChannel.outputDensity_def]; nlinarith
  nlinarith [C.outputDensity_nonneg hp0 hp1 y]
theorem integrable_partialGallagerIntegrand (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    Integrable (partialGallagerIntegrand C p γ) C.baseMeasure :=
  Integrable.mono' (((C.integrable_condDensity 0).const_mul 2).add (C.integrable_condDensity 1))
    (measurable_partialGallagerIntegrand C p γ).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (partialGallagerIntegrand_nonneg C hp0 hp1 γ y)]
      exact partialGallagerIntegrand_le_add C hp0 hp1 hγ0 y)
@[simp] theorem partialGallagerIntegral_zero (C : BIOSChannel Y) (p : ℝ) :
    partialGallagerIntegral C p 0 = 1 := by
  simp [partialGallagerIntegral_def, C.integral_condDensity_eq_one 0]
theorem partialGallagerIntegral_nonneg (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (γ : ℝ) : 0 ≤ partialGallagerIntegral C p γ :=
  MeasureTheory.integral_nonneg (partialGallagerIntegrand_nonneg C hp0 hp1 γ)
theorem partialGallagerIntegral_pos (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) : 0 < partialGallagerIntegral C p γ := by
  refine lt_of_le_of_ne (partialGallagerIntegral_nonneg C hp0 hp1.le γ) (Ne.symm fun h0 ↦ ?_)
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (partialGallagerIntegrand_nonneg C hp0
    hp1.le γ) (integrable_partialGallagerIntegrand C hp0 hp1.le hγ0)).mp h0
  have hae0 : C.condDensity 0 =ᵐ[C.baseMeasure] 0 := by
    filter_upwards [hae] with y hy; rcases eq_or_lt_of_le (C.condDensity_nonneg 0 y) with h | h
    · exact h.symm
    · exfalso; have ha_pow : 0 < (C.condDensity 0 y) ^ (1 / (1 + γ)) := Real.rpow_pos_of_pos h _
      have hz : 0 < (1 - p) * (C.condDensity 0 y) ^ (1 / (1 + γ)) +
          p * (C.condDensity 1 y) ^ (1 / (1 + γ)) := by
        linarith [mul_pos (sub_pos.mpr hp1) ha_pow,
          mul_nonneg hp0 (Real.rpow_nonneg (C.condDensity_nonneg 1 y) (1 / (1 + γ)))]
      exact (mul_pos ha_pow (Real.rpow_pos_of_pos hz γ)).ne' hy
  linarith [C.integral_condDensity_eq_one 0, MeasureTheory.integral_eq_zero_of_ae hae0]
theorem partialGallagerIntegral_le_one (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) : partialGallagerIntegral C p γ ≤ 1 := by
  have h1γ_pos : 0 < 1 + γ := by linarith
  refine (MeasureTheory.integral_mono (integrable_partialGallagerIntegrand C hp0 hp1 hγ0)
    (((C.integrable_condDensity 0).const_mul (1 / (1 + γ))).add
      ((C.integrable_outputDensity p).const_mul (γ / (1 + γ))))
    (partialGallagerIntegrand_le_weighted C hp0 hp1 hγ0)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [MeasureTheory.integral_add ((C.integrable_condDensity 0).const_mul _)
    ((C.integrable_outputDensity p).const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, C.integral_condDensity_eq_one 0,
    C.integral_outputDensity_eq_one p, mul_one, mul_one]; field_simp [h1γ_pos.ne']
@[simp] theorem partialGallagerE0_zero (C : BIOSChannel Y) (p : ℝ) :
    partialGallagerE0 C p 0 = 0 := by simp [partialGallagerE0_def]
theorem partialGallagerE0_nonneg (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) : 0 ≤ partialGallagerE0 C p γ := by
  rw [partialGallagerE0_def, neg_nonneg]
  rcases eq_or_lt_of_le (partialGallagerIntegral_nonneg C hp0 hp1 γ) with h0 | hpos
  · simp [← h0]
  · rw [Real.logb]; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos.le
      (partialGallagerIntegral_le_one C hp0 hp1 hγ0)) log_two_pos.le
private lemma continuousOn_rpow_inv_one_add {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun γ : ℝ ↦ a ^ (1 / (1 + γ))) (Set.Icc 0 1) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact continuousOn_const.congr fun γ hγ ↦ by
      rw [Real.zero_rpow (div_pos one_pos (by linarith [hγ.1])).ne']
  · exact ContinuousOn.rpow continuousOn_const (continuousOn_const.div
      (continuousOn_const.add continuousOn_id) (fun γ hγ ↦ by linarith [hγ.1]))
      (fun _ _ ↦ Or.inl ha_pos.ne')
theorem continuousOn_partialGallagerIntegral (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) : ContinuousOn (partialGallagerIntegral C p) (Set.Icc 0 1) := fun γ₀ hγ₀ ↦ by
  refine MeasureTheory.continuousWithinAt_of_dominated
    (bound := fun y ↦ 2 * C.condDensity 0 y + C.condDensity 1 y) (Filter.Eventually.of_forall
      fun γ ↦ (measurable_partialGallagerIntegrand C p γ).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with γ hγ; exact ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (partialGallagerIntegrand_nonneg C hp0 hp1.le γ y)]
          exact partialGallagerIntegrand_le_add C hp0 hp1.le hγ.1 y)
    (((C.integrable_condDensity 0).const_mul 2).add (C.integrable_condDensity 1))
    (ae_of_all _ fun y ↦ ?_)
  have ha := C.condDensity_nonneg 0 y; have hb := C.condDensity_nonneg 1 y
  rcases eq_or_lt_of_le ha with ha_eq | ha_pos
  · have hc : Set.EqOn (fun γ ↦ partialGallagerIntegrand C p γ y) (fun _ ↦ 0) (Set.Icc 0 1) :=
      fun γ hγ ↦ partialGallagerIntegrand_eq_zero_of_eq_zero C p (by linarith [hγ.1]) ha_eq.symm
    exact (continuousWithinAt_const (b := (0 : ℝ))).congr hc (hc hγ₀)
  · have hca := continuousOn_rpow_inv_one_add ha γ₀ hγ₀
    have hne : (1 - p) * (C.condDensity 0 y) ^ (1 / (1 + γ₀)) +
        p * (C.condDensity 1 y) ^ (1 / (1 + γ₀)) ≠ 0 := by
      linarith [mul_pos (sub_pos.mpr hp1) (Real.rpow_pos_of_pos ha_pos (1 / (1 + γ₀))),
        mul_nonneg hp0 (Real.rpow_nonneg hb (1 / (1 + γ₀)))]
    exact hca.mul (((continuousWithinAt_const.mul hca).add
      (continuousWithinAt_const.mul (continuousOn_rpow_inv_one_add hb γ₀ hγ₀))).rpow
        continuousWithinAt_id (Or.inl hne))
theorem continuousOn_partialGallagerE0 (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ContinuousOn (partialGallagerE0 C p) (Set.Icc 0 1) :=
  ((continuousOn_partialGallagerIntegral C hp0 hp1).logb
    (fun _ hγ ↦ (partialGallagerIntegral_pos C hp0 hp1 hγ.1).ne')).neg

private lemma partialGallagerIntegrand_eq_mul_rpow (C : BIOSChannel Y) {p γ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hγ0 : 0 ≤ γ) {y : Y} (ha_pos : 0 < C.condDensity 0 y) :
    partialGallagerIntegrand C p γ y = C.condDensity 0 y *
      ((1 - p) + p * (C.condDensity 1 y / C.condDensity 0 y) ^ (1 / (1 + γ))) ^ γ := by
  let a := C.condDensity 0 y; let b := C.condDensity 1 y; let t := b / a; let s := 1 / (1 + γ)
  have hr_pos : 0 < (1 - p) + p * t ^ s := by
    linarith [sub_pos.mpr hp1,
      mul_nonneg hp0 (Real.rpow_nonneg (div_nonneg (C.condDensity_nonneg 1 y) ha_pos.le) s)]
  have hdiv : b ^ s = a ^ s * t ^ s := by
    dsimp [t]; rw [Real.div_rpow (C.condDensity_nonneg 1 y) ha_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha_pos s).ne']
  rw [partialGallagerIntegrand_def]; change a ^ s * ((1 - p) * a ^ s + p * b ^ s) ^ γ = _
  rw [show (1 - p) * a ^ s + p * b ^ s = a ^ s * ((1 - p) + p * t ^ s) by rw [hdiv]; ring,
    Real.mul_rpow (Real.rpow_nonneg ha_pos.le s) hr_pos.le, ← mul_assoc,
    rpow_inv_one_add_mul_rpow ha_pos.le hγ0]
private lemma tendsto_exp_mul_sub_one_div {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[Set.Ioi 0] 0) (𝓝 L)) :
    Tendsto (fun γ : ℝ ↦ (Real.exp (γ * f γ) - 1) / γ) (𝓝[Set.Ioi 0] 0) (𝓝 L) := by
  have hid : Tendsto (fun γ : ℝ ↦ γ) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ γ in 𝓝[Set.Ioi 0] 0, ‖(Real.exp (γ * f γ) - 1) / γ - f γ‖ ≤ 2 * γ * (f γ) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, (by simpa using hid.mul hf :
        Tendsto (fun γ ↦ γ * f γ) (𝓝[Set.Ioi 0] 0) (𝓝 0)).eventually (gt_mem_nhds (by norm_num :
        (0 : ℝ) < 1 / 2))] with γ (hγ_pos : 0 < γ) hlt
    let u := γ * f γ; have h1u : 0 < 1 - u := by linarith
    have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
      have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      rw [Real.exp_neg] at h2; exact (le_inv_comm₀ h1u (Real.exp_pos u)).mp h2
    have h4 : Real.exp u - 1 - u ≤ 2 * u ^ 2 := by
      have h3 : (1 - u)⁻¹ - 1 - u = u ^ 2 / (1 - u) := by field_simp [h1u.ne']; ring
      have h5 : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by rw [div_le_iff₀ h1u]; nlinarith [sq_nonneg u]
      linarith
    rw [show (Real.exp u - 1) / γ - f γ = (Real.exp u - 1 - u) / γ by
        dsimp [u]; field_simp [hγ_pos.ne'],
      Real.norm_of_nonneg (div_nonneg (by linarith [Real.add_one_le_exp u]) hγ_pos.le)]
    exact (div_le_div_of_nonneg_right h4 hγ_pos.le).trans_eq (by dsimp [u]; field_simp [hγ_pos.ne'])
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hev (by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hid).mul (hf.pow 2)))).add hf
private lemma slope_partialGallagerIntegrand_bound (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (y : Y) :
    ‖(partialGallagerIntegrand C p γ y - C.condDensity 0 y) / γ‖ ≤
      (-Real.log (1 - p)) * C.condDensity 0 y + p * C.condDensity 1 y := by
  let a := C.condDensity 0 y; let b := C.condDensity 1 y
  have ha := C.condDensity_nonneg 0 y; have hb := C.condDensity_nonneg 1 y
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hnl_nn : 0 ≤ -Real.log (1 - p) := neg_nonneg.mpr (Real.log_nonpos h1p_pos.le (by linarith))
  rcases eq_or_lt_of_le ha with ha_eq | ha_pos
  · rw [partialGallagerIntegrand_eq_zero_of_eq_zero C p (by linarith) ha_eq.symm, ← ha_eq]
    simpa using mul_nonneg hp0 hb
  · let t := b / a; let s := 1 / (1 + γ); let r := (1 - p) + p * t ^ s
    have ht_nn : 0 ≤ t := div_nonneg hb ha_pos.le
    have hr_ge : 1 - p ≤ r := by dsimp [r]; linarith [mul_nonneg hp0 (Real.rpow_nonneg ht_nn s)]
    have hr_pos : 0 < r := lt_of_lt_of_le h1p_pos hr_ge
    rw [show partialGallagerIntegrand C p γ y - C.condDensity 0 y = a * (r ^ γ - 1) by
        change partialGallagerIntegrand C p γ y - a = _
        rw [partialGallagerIntegrand_eq_mul_rpow C hp0 hp1 hγ0.le ha_pos]; ring,
      mul_div_assoc, norm_mul, Real.norm_of_nonneg ha_pos.le, Real.norm_eq_abs]
    have hquot : |(r ^ γ - 1) / γ| ≤ max (-Real.log (1 - p)) (p * t) := by
      by_cases hr1 : r ≤ 1
      · have hexp : 1 - r ^ γ ≤ -(γ * Real.log r) := by
          rw [Real.rpow_def_of_pos hr_pos, mul_comm (Real.log r) γ]
          linarith [Real.add_one_le_exp (γ * Real.log r)]
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
            linarith [Real.rpow_le_one hr_pos.le hr1 hγ0.le]) hγ0.le),
          show -((r ^ γ - 1) / γ) = (1 - r ^ γ) / γ by ring]
        exact ((div_le_div_of_nonneg_right hexp hγ0.le).trans_eq (by field_simp [hγ0.ne'])).trans
          ((neg_le_neg (Real.log_le_log h1p_pos hr_ge)).trans (le_max_left _ _))
      · have hr1_gt : 1 < r := lt_of_not_ge hr1
        have hts_le : t ^ s ≤ t := by
          by_cases ht1 : t ≤ 1
          · exfalso; have hts1 : t ^ s ≤ 1 := Real.rpow_le_one ht_nn ht1
              (div_pos one_pos (by linarith : 0 < 1 + γ)).le
            exact hr1_gt.not_ge (by dsimp [r]; nlinarith)
          · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht1)
              ((div_le_one (by linarith)).mpr (by linarith))).trans_eq (Real.rpow_one t)
        have hyoung : r ^ γ ≤ γ * r + (1 - γ) * 1 := by
          simpa using Real.geom_mean_le_arith_mean2_weighted hγ0.le (sub_nonneg.mpr hγ1)
            hr_pos.le zero_le_one (by ring)
        have hsub : r ^ γ - 1 ≤ γ * (p * t) := (by linarith : r ^ γ - 1 ≤ γ * (r - 1)).trans
          (mul_le_mul_of_nonneg_left (by dsimp [r]; nlinarith) hγ0.le)
        rw [abs_of_nonneg (div_nonneg (by linarith [Real.one_le_rpow hr1_gt.le hγ0.le]) hγ0.le)]
        exact ((div_le_div_of_nonneg_right hsub hγ0.le).trans_eq
          (by field_simp [hγ0.ne'])).trans (le_max_right _ _)
    calc a * |(r ^ γ - 1) / γ| ≤ a * (-Real.log (1 - p) + p * t) := mul_le_mul_of_nonneg_left
          (hquot.trans (max_le (le_add_of_nonneg_right (mul_nonneg hp0 ht_nn))
            (le_add_of_nonneg_left hnl_nn))) ha_pos.le
      _ = (-Real.log (1 - p)) * a + p * b := by
          dsimp [t]; rw [mul_add, mul_left_comm a p, mul_div_cancel₀ _ ha_pos.ne', mul_comm a]
/-- Right-hand derivative of `partialGallagerE0 C p` at `γ = 0` equals `C.partialMutualInfo0 p`. -/
theorem hasDerivWithinAt_partialGallagerE0_zero (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) :
    HasDerivWithinAt (partialGallagerE0 C p) (C.partialMutualInfo0 p) (Set.Ici 0) 0 := by
  have hI0 : HasDerivWithinAt (partialGallagerIntegral C p)
      (-Real.log 2 * C.partialMutualInfo0 p) (Set.Ici 0) 0 := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
    let G : ℝ → Y → ℝ := fun γ y ↦ (partialGallagerIntegrand C p γ y - C.condDensity 0 y) / γ
    let g : Y → ℝ :=
      fun y ↦ -(C.condDensity 0 y * Real.log (C.condDensity 0 y / C.outputDensity p y))
    let bound : Y → ℝ := fun y ↦ (-Real.log (1 - p)) * C.condDensity 0 y + p * C.condDensity 1 y
    have hnhds : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[Set.Ioi 0 \ {0}] 0 := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio 1, Iio_mem_nhds one_pos, fun γ hγ ↦ ⟨hγ.2.1, hγ.1.le⟩⟩
    have hIoi : (Set.Ioi (0 : ℝ) \ {0}) = Set.Ioi 0 := Set.sdiff_singleton_eq_self (lt_irrefl 0)
    have htend_int := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (F := G) (f := g) (l := 𝓝[Set.Ioi 0 \ {0}] 0)
      (Filter.Eventually.of_forall fun γ ↦ (((measurable_partialGallagerIntegrand C p γ).sub
        (C.measurable_condDensity 0)).div_const γ).aestronglyMeasurable)
      (by filter_upwards [hnhds] with γ hγ; exact ae_of_all _ fun y ↦
          slope_partialGallagerIntegrand_bound C hp0 hp1 hγ.1 hγ.2 y)
      (((C.integrable_condDensity 0).const_mul _).add
        ((C.integrable_condDensity 1).const_mul _)) (ae_of_all _ fun y ↦ by
        rw [hIoi]; rcases eq_or_lt_of_le (C.condDensity_nonneg 0 y) with ha_eq | ha_pos
        · rw [show g y = 0 by dsimp [g]; rw [← ha_eq]; simp]
          exact tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
            simp [G, partialGallagerIntegrand_eq_zero_of_eq_zero C p (by linarith) ha_eq.symm,
              ← ha_eq])
        · have hb := C.condDensity_nonneg 1 y; let t := C.condDensity 1 y / C.condDensity 0 y
          let r : ℝ → ℝ := fun γ ↦ (1 - p) + p * t ^ (1 / (1 + γ))
          have ht_nn : 0 ≤ t := div_nonneg hb ha_pos.le
          have hs_tend : Tendsto (fun γ : ℝ ↦ 1 / (1 + γ)) (𝓝[Set.Ioi 0] 0) (𝓝 1) :=
            ((continuousAt_const.div (continuousAt_const.add continuousAt_id)
              (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
              (by norm_num)
          have hr_tend :
              Tendsto r (𝓝[Set.Ioi 0] 0) (𝓝 (C.outputDensity p y / C.condDensity 0 y)) := by
            have hpow : Tendsto (fun γ : ℝ ↦ t ^ (1 / (1 + γ))) (𝓝[Set.Ioi 0] 0) (𝓝 t) := by
              rcases eq_or_lt_of_le ht_nn with ht_eq | ht_pos
              · rw [← ht_eq]; refine tendsto_const_nhds.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
                rw [Real.zero_rpow (div_pos one_pos (by linarith : 0 < 1 + γ)).ne']
              · simpa using (tendsto_const_nhds.rpow hs_tend (Or.inl ht_pos.ne'))
            convert (tendsto_const_nhds (x := 1 - p)).add ((tendsto_const_nhds (x := p)).mul hpow)
              using 2; simp only [BIOSChannel.outputDensity_def, t]; field_simp [ha_pos.ne']
          have hP_pos : 0 < C.outputDensity p y := by
            rw [BIOSChannel.outputDensity_def]
            linarith [mul_pos (sub_pos.mpr hp1) ha_pos, mul_nonneg hp0 hb]
          have hexp := (tendsto_exp_mul_sub_one_div
            ((Real.continuousAt_log (div_pos hP_pos ha_pos).ne').tendsto.comp hr_tend)).const_mul
            (C.condDensity 0 y)
          rw [show C.condDensity 0 y * Real.log (C.outputDensity p y / C.condDensity 0 y) = g y by
            dsimp [g]; rw [Real.log_div hP_pos.ne' ha_pos.ne', Real.log_div ha_pos.ne' hP_pos.ne']
            ring] at hexp
          refine hexp.congr' ?_; filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
          have hr_pos : 0 < r γ := by
            dsimp [r]; linarith [sub_pos.mpr hp1,
              mul_nonneg hp0 (Real.rpow_nonneg ht_nn (1 / (1 + γ)))]
          dsimp only [G, Function.comp_apply]
          rw [partialGallagerIntegrand_eq_mul_rpow C hp0 hp1 hγ.le ha_pos,
            Real.rpow_def_of_pos hr_pos, mul_comm (Real.log (r γ)) γ]; ring)
    rw [show ∫ y, g y ∂C.baseMeasure = -Real.log 2 * C.partialMutualInfo0 p by
      rw [BIOSChannel.partialMutualInfo0_def, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp [g]; rw [Real.logb]; field_simp [log_two_pos.ne'])] at htend_int
    refine htend_int.congr' ?_; filter_upwards [hnhds] with γ hγ
    rw [slope_def_field, sub_zero, partialGallagerIntegral_zero, partialGallagerIntegral_def,
      ← C.integral_condDensity_eq_one 0, ← MeasureTheory.integral_sub
        (integrable_partialGallagerIntegrand C hp0 hp1.le hγ.1.le) (C.integrable_condDensity 0),
      ← MeasureTheory.integral_div]
  have hlog : HasDerivAt (fun x : ℝ ↦ -Real.logb 2 x) (-(1 / Real.log 2))
      (partialGallagerIntegral C p 0) := by
    rw [partialGallagerIntegral_zero]
    change HasDerivAt (fun x : ℝ ↦ -(Real.log x / Real.log 2)) (-(1 / Real.log 2)) 1
    convert ((Real.hasDerivAt_log (x := (1 : ℝ)) one_ne_zero).div_const (Real.log 2)).neg using 1
    norm_num
  exact (hlog.comp_hasDerivWithinAt (0 : ℝ) hI0).congr_deriv (by field_simp [log_two_pos.ne'])
end IntegrandAndE0

section ErrorExponentProperties
variable {Y : Type*} [MeasurableSpace Y]
private lemma partialGallagerE0_bddAbove_Icc (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∃ M : ℝ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, partialGallagerE0 C p γ ≤ M := by
  by_cases hp_lt : p < 1
  · refine ⟨-Real.logb 2 (1 - p), fun γ hγ ↦ ?_⟩; have h1mp : 0 < 1 - p := sub_pos.mpr hp_lt
    have hlb : 1 - p ≤ partialGallagerIntegral C p γ := by
      have h0 : 1 - p = ∫ y, (1 - p) * C.condDensity 0 y ∂C.baseMeasure := by
        rw [MeasureTheory.integral_const_mul, C.integral_condDensity_eq_one 0, mul_one]
      refine h0.trans_le (MeasureTheory.integral_mono ((C.integrable_condDensity 0).const_mul _)
        (integrable_partialGallagerIntegrand C hp0 hp1 hγ.1) fun y ↦ ?_)
      have ha := C.condDensity_nonneg 0 y; let s : ℝ := 1 / (1 + γ)
      calc (1 - p) * C.condDensity 0 y ≤ (1 - p) ^ γ * C.condDensity 0 y :=
            mul_le_mul_of_nonneg_right ((Real.rpow_one (1 - p)).symm.trans_le
              (Real.rpow_le_rpow_of_exponent_ge h1mp (by linarith) hγ.2)) ha
        _ = C.condDensity 0 y ^ s * ((1 - p) * C.condDensity 0 y ^ s) ^ γ := by
            rw [Real.mul_rpow h1mp.le (Real.rpow_nonneg ha s), mul_left_comm,
              rpow_inv_one_add_mul_rpow ha hγ.1, mul_comm]
        _ ≤ partialGallagerIntegrand C p γ y := by
            rw [partialGallagerIntegrand_def]; exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (mul_nonneg h1mp.le (Real.rpow_nonneg ha _))
                (le_add_of_nonneg_right (mul_nonneg hp0
                  (Real.rpow_nonneg (C.condDensity_nonneg 1 y) _))) hγ.1) (Real.rpow_nonneg ha _)
    rw [partialGallagerE0_def, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (Real.log_le_log h1mp hlb) log_two_pos.le
  · have hp_eq : p = 1 := le_antisymm hp1 (le_of_not_gt hp_lt); subst hp_eq
    let mFun : Y → ℝ := fun y ↦ min (C.condDensity 0 y) (C.condDensity 1 y)
    have hm_nn : ∀ y, 0 ≤ mFun y :=
      fun y ↦ le_min (C.condDensity_nonneg 0 y) (C.condDensity_nonneg 1 y)
    have hm_int : Integrable mFun C.baseMeasure := Integrable.mono' (C.integrable_condDensity 0)
      ((C.measurable_condDensity 0).min (C.measurable_condDensity 1)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hm_nn y)]; exact min_le_left _ _)
    rcases eq_or_lt_of_le (MeasureTheory.integral_nonneg (f := mFun) hm_nn) with hm0_eq | hm0_pos
    · refine ⟨0, fun γ hγ ↦ ?_⟩; rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
      · simp
      · have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg hm_nn hm_int).mp hm0_eq.symm
        have hae_int : partialGallagerIntegrand C 1 γ =ᵐ[C.baseMeasure] 0 := by
          filter_upwards [hae] with y hy; rcases min_eq_iff.mp hy with ⟨ha0, _⟩ | ⟨hb0, _⟩
          · exact partialGallagerIntegrand_eq_zero_of_eq_zero C 1 (by linarith [hγ.1]) ha0
          · have h0pow : (0 : ℝ) ^ (1 / (1 + γ)) = 0 :=
              Real.zero_rpow (div_pos one_pos (by linarith [hγ.1])).ne'
            change C.condDensity 1 y = 0 at hb0
            change partialGallagerIntegrand C 1 γ y = 0
            rw [partialGallagerIntegrand_def, hb0, h0pow, sub_self, zero_mul, zero_add,
              one_mul, Real.zero_rpow hγ_pos.ne', mul_zero]
        simp [partialGallagerE0_def, partialGallagerIntegral_def,
          MeasureTheory.integral_eq_zero_of_ae hae_int]
    · refine ⟨-Real.logb 2 (∫ y, mFun y ∂C.baseMeasure), fun γ hγ ↦ ?_⟩
      have hlb : ∫ y, mFun y ∂C.baseMeasure ≤ partialGallagerIntegral C 1 γ :=
        MeasureTheory.integral_mono hm_int (integrable_partialGallagerIntegrand C hp0 hp1 hγ.1)
          fun y ↦ by
          let s := 1 / (1 + γ); have hs_nn : 0 ≤ s := (div_pos one_pos (by linarith [hγ.1])).le
          calc mFun y = mFun y ^ s * (mFun y ^ s) ^ γ :=
                (rpow_inv_one_add_mul_rpow (hm_nn y) hγ.1).symm
            _ ≤ (C.condDensity 0 y) ^ s * ((C.condDensity 1 y) ^ s) ^ γ := mul_le_mul
                (Real.rpow_le_rpow (hm_nn y) (min_le_left _ _) hs_nn)
                (Real.rpow_le_rpow (Real.rpow_nonneg (hm_nn y) _)
                  (Real.rpow_le_rpow (hm_nn y) (min_le_right _ _) hs_nn) hγ.1)
                (Real.rpow_nonneg (Real.rpow_nonneg (hm_nn y) _) _)
                (Real.rpow_nonneg (C.condDensity_nonneg 0 y) _)
            _ = partialGallagerIntegrand C 1 γ y := by simp [partialGallagerIntegrand_def, s]
      rw [partialGallagerE0_def, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (Real.log_le_log hm0_pos hlb) log_two_pos.le
theorem bddAbove_partialErrorExponent_set (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (R : ℝ) :
    BddAbove ((fun γ ↦ partialGallagerE0 C p γ - γ * R) '' Set.Icc 0 1) := by
  obtain ⟨M, hM⟩ := partialGallagerE0_bddAbove_Icc C hp0 hp1; refine ⟨M + |R|, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have hγR : -(γ * R) ≤ |R| := (neg_le_abs _).trans
    (by rw [abs_mul, abs_of_nonneg hγ.1]; exact mul_le_of_le_one_left (abs_nonneg R) hγ.2)
  linarith [hM γ hγ]
theorem partialErrorExponent_nonneg (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (R : ℝ) : 0 ≤ partialErrorExponent C p R :=
  le_csSup (bddAbove_partialErrorExponent_set C hp0 hp1 R) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
theorem le_partialErrorExponent (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (R : ℝ) :
    partialGallagerE0 C p γ - γ * R ≤ partialErrorExponent C p R :=
  le_csSup (bddAbove_partialErrorExponent_set C hp0 hp1 R) ⟨γ, ⟨hγ0, hγ1⟩, rfl⟩
theorem partialErrorExponent_antitone (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : partialErrorExponent C p R₂ ≤ partialErrorExponent C p R₁ := by
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_; rintro _ ⟨γ, hγ, rfl⟩
  exact (by nlinarith [hγ.1] : partialGallagerE0 C p γ - γ * R₂ ≤
    partialGallagerE0 C p γ - γ * R₁).trans (le_partialErrorExponent C hp0 hp1 hγ.1 hγ.2 R₁)
theorem exists_isMaxOn_partialErrorExponent (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) (R : ℝ) :
    ∃ γ ∈ Set.Icc (0 : ℝ) 1, partialErrorExponent C p R = partialGallagerE0 C p γ - γ * R ∧
      ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
        partialGallagerE0 C p γ' - γ' * R ≤ partialGallagerE0 C p γ - γ * R := by
  obtain ⟨γ, hγ, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
    ((continuousOn_partialGallagerE0 C hp0 hp1).sub (continuousOn_id.mul continuousOn_const))
  exact ⟨γ, hγ, le_antisymm (csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    (by rintro _ ⟨γ', hγ', rfl⟩; exact hmax hγ'))
    (le_partialErrorExponent C hp0 hp1.le hγ.1 hγ.2 R), hmax⟩
/-- Strict positivity of `partialErrorExponent C p R` for `0 ≤ p < 1` and
`R < C.partialMutualInfo0 p`. -/
theorem partialErrorExponent_pos (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {R : ℝ} (hR : R < C.partialMutualInfo0 p) : 0 < partialErrorExponent C p R := by
  have hd : HasDerivWithinAt (fun γ ↦ partialGallagerE0 C p γ - γ * R)
      (C.partialMutualInfo0 p - R) (Set.Ioi 0) 0 :=
    ((hasDerivWithinAt_Ioi_iff_Ici.mpr (hasDerivWithinAt_partialGallagerE0_zero C hp0 hp1)).sub
      ((hasDerivWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).mul_const R)).congr_deriv (by ring)
  have hslope :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds (sub_pos.mpr hR))
  have hIoc : ∀ᶠ γ in 𝓝[Set.Ioi (0 : ℝ) \ {0}] 0, γ ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds one_pos] with γ hγ1 hmem; exact ⟨hmem.1, hγ1.le⟩
  rw [show (Set.Ioi (0 : ℝ) \ {0}) = Set.Ioi 0 from Set.sdiff_singleton_eq_self (lt_irrefl 0)]
    at hIoc hslope
  obtain ⟨γ, hγ_Ioc, hslope_pos⟩ := (hIoc.and hslope).exists
  rw [slope_def_field, show partialGallagerE0 C p 0 - 0 * R = 0 by simp, sub_zero] at hslope_pos
  have hg_pos : 0 < partialGallagerE0 C p γ - γ * R := by
    rcases div_pos_iff.mp hslope_pos with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1; linarith [hγ_Ioc.1]]
  exact hg_pos.trans_le (le_partialErrorExponent C hp0 hp1.le hγ_Ioc.1.le hγ_Ioc.2 R)
end ErrorExponentProperties

section Theorem6
variable {Y : Type*} [MeasurableSpace Y]
private lemma partialGallagerIntegrand_prod_bound {n : ℕ} (C : BIOSChannel Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {M γ : ℝ} (hM0 : 0 ≤ M) (hγ0 : 0 ≤ γ)
    {f : (Fin n → Y) → ℝ} (hf_bd : ∀ y, 0 < C.blockDensity 0 y →
      f y ≤ M ^ γ * (∑ x : Fin n → ZMod 2, (bernoulliVectorPMF n p hp0 hp1 x).toReal *
        (C.blockDensity x y / C.blockDensity 0 y) ^ (1 / (1 + γ))) ^ γ) (y : Fin n → Y) :
    f y * C.blockDensity 0 y ≤ M ^ γ * ∏ j : Fin n, partialGallagerIntegrand C p γ (y j) := by
  let s : ℝ := 1 / (1 + γ); have h1γ_pos : 0 < 1 + γ := by linarith
  rcases eq_or_lt_of_le (C.blockDensity_nonneg 0 y) with hw0_eq | hw0_pos
  · rw [← hw0_eq, mul_zero]; exact mul_nonneg (Real.rpow_nonneg hM0 _)
      (Finset.prod_nonneg fun j _ ↦ partialGallagerIntegrand_nonneg C hp0 hp1 γ (y j))
  · have hsum_nn : 0 ≤ ∑ x : Fin n → ZMod 2, (bernoulliVectorPMF n p hp0 hp1 x).toReal *
        (C.blockDensity x y) ^ s := Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (C.blockDensity_nonneg x y) _)
    have hpull : ∑ x : Fin n → ZMod 2, (bernoulliVectorPMF n p hp0 hp1 x).toReal *
        (C.blockDensity x y / C.blockDensity 0 y) ^ s = (C.blockDensity 0 y) ^ (-s) *
          ∑ x, (bernoulliVectorPMF n p hp0 hp1 x).toReal * (C.blockDensity x y) ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.div_rpow (C.blockDensity_nonneg x y) hw0_pos.le, Real.rpow_neg hw0_pos.le,
        div_eq_mul_inv]; ring
    have hw_exp : C.blockDensity 0 y ^ (-s * γ) * C.blockDensity 0 y = C.blockDensity 0 y ^ s := by
      conv_lhs => rhs; rw [← Real.rpow_one (C.blockDensity 0 y)]
      rw [← Real.rpow_add hw0_pos]; congr 1; dsimp [s]; field_simp [h1γ_pos.ne']; ring
    have hprod_sum : ∑ x : Fin n → ZMod 2, (bernoulliVectorPMF n p hp0 hp1 x).toReal *
          (C.blockDensity x y) ^ s = ∏ j : Fin n,
        ((1 - p) * (C.condDensity 0 (y j)) ^ s + p * (C.condDensity 1 (y j)) ^ s) := by
      simp_rw [show ∀ x : Fin n → ZMod 2, (bernoulliVectorPMF n p hp0 hp1 x).toReal *
          (C.blockDensity x y) ^ s = ∏ j : Fin n, (bernoulliZMod2PMF p hp0 hp1 (x j)).toReal *
            (C.condDensity (x j) (y j)) ^ s from fun x ↦ by
        rw [bernoulliVectorPMF_apply, ENNReal.toReal_prod, BIOSChannel.blockDensity_def,
          finset_prod_rpow _ _ (fun j _ ↦ C.condDensity_nonneg (x j) (y j)),
          ← Finset.prod_mul_distrib]]
      rw [← Fintype.prod_sum fun j a ↦
        (bernoulliZMod2PMF p hp0 hp1 a).toReal * (C.condDensity a (y j)) ^ s]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [sum_zmod2, toReal_bernoulliZMod2PMF_zero, toReal_bernoulliZMod2PMF_one]
    have h0_rpow : (C.blockDensity 0 y) ^ s = ∏ j : Fin n, (C.condDensity 0 (y j)) ^ s := by
      simp only [BIOSChannel.blockDensity_def, Pi.zero_apply]
      exact finset_prod_rpow _ _ (fun j _ ↦ C.condDensity_nonneg 0 (y j)) s
    calc f y * C.blockDensity 0 y ≤ M ^ γ * (C.blockDensity 0 y ^ (-s) *
          ∑ x, (bernoulliVectorPMF n p hp0 hp1 x).toReal * C.blockDensity x y ^ s) ^ γ *
            C.blockDensity 0 y := by
          rw [← hpull]; exact mul_le_mul_of_nonneg_right (hf_bd y hw0_pos) hw0_pos.le
      _ = M ^ γ * ((C.blockDensity 0 y ^ (-s * γ) * C.blockDensity 0 y) *
            (∑ x, (bernoulliVectorPMF n p hp0 hp1 x).toReal * C.blockDensity x y ^ s) ^ γ) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hw0_pos.le _) hsum_nn, ← Real.rpow_mul hw0_pos.le]
          ring
      _ = M ^ γ * ∏ j : Fin n, partialGallagerIntegrand C p γ (y j) := by
          rw [hw_exp, hprod_sum, h0_rpow, finset_prod_rpow _ _ (fun j _ ↦ add_nonneg
            (mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg (C.condDensity_nonneg 0 (y j)) _))
            (mul_nonneg hp0 (Real.rpow_nonneg (C.condDensity_nonneg 1 (y j)) _))),
            ← Finset.prod_mul_distrib]; rfl
/-- Reusable Gallager partial-error-exponent integral bound. -/
theorem partialErrorExponent_integral_bound (C : BIOSChannel Y) {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {M R : ℝ} (hM0 : 0 ≤ M) (hMR : 0 < n → M ≤ (2 : ℝ) ^ ((n : ℝ) * R))
    {f : (Fin n → Y) → ℝ} (hf_meas : Measurable f) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    (hf_bd : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ y, 0 < C.blockDensity 0 y →
      f y ≤ M ^ γ * (∑ x : Fin n → ZMod 2, (bernoulliVectorPMF n p hp0 hp1 x).toReal *
        (C.blockDensity x y / C.blockDensity 0 y) ^ (1 / (1 + γ))) ^ γ) :
    ∫ y, f y * C.blockDensity 0 y ∂C.blockMeasure (Fin n) ≤
      (2 : ℝ) ^ (-(n : ℝ) * partialErrorExponent C p R) := by
  have hf_int : Integrable (fun y ↦ f y * C.blockDensity 0 y) (C.blockMeasure (Fin n)) :=
    Integrable.mono' (C.integrable_blockDensity 0)
      (hf_meas.mul (C.measurable_blockDensity 0)).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf0 y) (C.blockDensity_nonneg 0 y))]
        exact mul_le_of_le_one_left (C.blockDensity_nonneg 0 y) (hf1 y))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ((MeasureTheory.integral_mono hf_int (C.integrable_blockDensity 0) fun y ↦
      mul_le_of_le_one_left (C.blockDensity_nonneg 0 y) (hf1 y)).trans_eq
      (C.integral_blockDensity_eq_one 0)).trans_eq (by simp)
  have hLHS_nn : 0 ≤ ∫ y, f y * C.blockDensity 0 y ∂C.blockMeasure (Fin n) :=
    MeasureTheory.integral_nonneg fun y ↦ mul_nonneg (hf0 y) (C.blockDensity_nonneg 0 y)
  rcases eq_or_lt_of_le hLHS_nn with h0 | hLHS_pos
  · rw [← h0]; positivity
  have hgamma_bound : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      ∫ y, f y * C.blockDensity 0 y ∂C.blockMeasure (Fin n) ≤
        M ^ γ * (partialGallagerIntegral C p γ) ^ n := fun γ hγ ↦
    (MeasureTheory.integral_mono hf_int (by
      rw [BIOSChannel.blockMeasure_def]; exact (MeasureTheory.Integrable.fintype_prod
        (f := fun (_ : Fin n) (z : Y) ↦ partialGallagerIntegrand C p γ z)
        fun _ ↦ integrable_partialGallagerIntegrand C hp0 hp1 hγ.1).const_mul (M ^ γ))
      (partialGallagerIntegrand_prod_bound C hp0 hp1 hM0 hγ.1 (hf_bd γ hγ))).trans_eq (by
        rw [MeasureTheory.integral_const_mul, BIOSChannel.blockMeasure_def,
          MeasureTheory.integral_fintype_prod_eq_pow]; simp [partialGallagerIntegral_def])
  have hsup : partialErrorExponent C p R ≤
      -(Real.logb 2 (∫ y, f y * C.blockDensity 0 y ∂C.blockMeasure (Fin n))) / (n : ℝ) := by
    refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_; rintro _ ⟨γ, hγ, rfl⟩
    have hbd := hgamma_bound γ hγ
    have hI_pos : 0 < partialGallagerIntegral C p γ := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle (partialGallagerIntegral_nonneg C hp0 hp1 γ), zero_pow hn.ne', mul_zero]
        at hbd; linarith
    have hM_pos : 0 < M := by
      by_contra hle; push Not at hle; have h1 := hgamma_bound 1 ⟨zero_le_one, le_rfl⟩
      simp [le_antisymm hle hM0] at h1; linarith
    have hbd2 : ∫ y, f y * C.blockDensity 0 y ∂C.blockMeasure (Fin n) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (partialGallagerE0 C p γ - γ * R)) := by
      have hM_pow : M ^ γ ≤ (2 : ℝ) ^ (γ * (n : ℝ) * R) :=
        (Real.rpow_le_rpow hM0 (hMR hn) hγ.1).trans_eq
          (by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring)
      have hI_pow : (partialGallagerIntegral C p γ) ^ n =
          (2 : ℝ) ^ (-(n : ℝ) * partialGallagerE0 C p γ) := by
        rw [← Real.rpow_natCast (partialGallagerIntegral C p γ) n,
          ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hI_pos,
          ← Real.rpow_mul (by norm_num), partialGallagerE0_def]; ring_nf
      exact hbd.trans ((mul_le_mul hM_pow hI_pow.le (pow_nonneg hI_pos.le n)
        (by positivity)).trans_eq (by rw [← Real.rpow_add (by norm_num)]; congr 1; ring))
    have hlog2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hLHS_pos hbd2
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog2
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]; linarith
  have hexp_le : Real.logb 2 (∫ y, f y * C.blockDensity 0 y ∂C.blockMeasure (Fin n)) ≤
      -(n : ℝ) * partialErrorExponent C p R := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)] at hsup; linarith
  exact (Real.rpow_logb (by norm_num) (by norm_num) hLHS_pos).symm.trans_le
    ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp_le)
/-- **Theorem 6 (`partial_error_exponent`)**: Random list error exponent bound without pairwise
independence. -/
theorem partial_error_exponent {Ω : Type*} [MeasurableSpace Ω] (C : BIOSChannel Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {L n : ℕ} (x : Fin L → Ω → (Fin n → ZMod 2))
    (hx_meas : ∀ i, Measurable (x i))
    (hx_dist : ∀ i, μ.map (x i) = (bernoulliVectorPMF n p hp0 hp1).toMeasure) :
    ∫ y, μ.real {ω | ∃ i : Fin L, C.blockDensity 0 y ≤ C.blockDensity (x i ω) y} *
        C.blockDensity 0 y ∂C.blockMeasure (Fin n) ≤
      (2 : ℝ) ^ (-(n : ℝ) * partialErrorExponent C p (Real.logb 2 L / n)) := by
  let f : (Fin n → Y) → ℝ := fun y ↦
    μ.real {ω | ∃ i : Fin L, C.blockDensity 0 y ≤ C.blockDensity (x i ω) y}
  have hf1 : ∀ y, f y ≤ 1 := fun y ↦
    (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hf_meas : Measurable f := by
    let g : Finset (Fin n → ZMod 2) → ℝ := fun S ↦ μ.real {ω | ∃ i : Fin L, x i ω ∈ S}
    rw [show f = fun y ↦ g (Finset.univ.filter fun u ↦ C.blockDensity 0 y ≤ C.blockDensity u y)
      from funext fun y ↦ by simp [f, g]]
    exact measurable_comp_blockDensity_le C g
  refine partialErrorExponent_integral_bound C hp0 hp1 (Nat.cast_nonneg L) (fun hn ↦ by
      rcases Nat.eq_zero_or_pos L with hL0 | hL
      · rw [hL0, Nat.cast_zero]; positivity
      · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
          Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hL)])
    hf_meas (fun _ ↦ ENNReal.toReal_nonneg) hf1 fun γ hγ y hw0 ↦ ?_
  let s : ℝ := 1 / (1 + γ); have hs_pos : 0 < s := div_pos one_pos (by linarith [hγ.1])
  let A : Fin L → Set Ω := fun i ↦ {ω | C.blockDensity 0 y ≤ C.blockDensity (x i ω) y}
  let q : ℝ := ∑ u : Fin n → ZMod 2, (bernoulliVectorPMF n p hp0 hp1 u).toReal *
    (C.blockDensity u y / C.blockDensity 0 y) ^ s
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (div_nonneg (C.blockDensity_nonneg u y) hw0.le) _)
  have hq_le : ∀ i : Fin L, μ.real (A i) ≤ q := fun i ↦ by
    let S : Set (Fin n → ZMod 2) := {u | C.blockDensity 0 y ≤ C.blockDensity u y}
    rw [show μ.real (A i) = ((bernoulliVectorPMF n p hp0 hp1).toMeasure).real S from by
          rw [← hx_dist i, Measure.real_def, Measure.real_def,
            Measure.map_apply (hx_meas i) (Set.toFinite S).measurableSet]; rfl,
      Measure.real_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun u _ ↦ by
        by_cases hu : u ∈ S <;> [simpa [Set.indicator, hu] using
          (bernoulliVectorPMF n p hp0 hp1).apply_ne_top u; simp [Set.indicator, hu]]]
    refine Finset.sum_le_sum fun u _ ↦ ?_; by_cases hu : C.blockDensity 0 y ≤ C.blockDensity u y
    · rw [Set.indicator_of_mem hu]; simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.one_le_rpow ((one_le_div hw0).mpr hu) hs_pos.le) ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hu, ENNReal.toReal_zero]
      exact mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (div_nonneg (C.blockDensity_nonneg u y) hw0.le) _)
  have hunion_le : f y ≤ min 1 ((L : ℝ) * q) := le_min (hf1 y) (by
    dsimp only [f]; rw [show {ω | ∃ i : Fin L, C.blockDensity 0 y ≤ C.blockDensity (x i ω) y} =
      ⋃ i : Fin L, A i by ext ω; simp [A]]
    exact (MeasureTheory.measureReal_iUnion_fintype_le A).trans
      ((Finset.sum_le_sum fun i _ ↦ hq_le i).trans_eq (by simp)))
  exact (hunion_le.trans
    (min_one_le_rpow (mul_nonneg (Nat.cast_nonneg L) hq_nn) hγ.1 hγ.2)).trans_eq
    (Real.mul_rpow (Nat.cast_nonneg L) hq_nn)
/-- Shifted version of Theorem 6 over `BIOSChannel.blockDensity` for any transmitted message `u`.
-/
theorem partial_error_exponent_of_msg {Ω : Type*} [MeasurableSpace Ω] (C : BIOSChannel Y)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {L n : ℕ} (u : Fin n → ZMod 2)
    (x : Fin L → Ω → (Fin n → ZMod 2)) (hx_meas : ∀ i, Measurable (x i))
    (hx_dist : ∀ i, μ.map (x i) = (bernoulliVectorPMF n p hp0 hp1).toMeasure) :
    ∫ y, μ.real {ω | ∃ i : Fin L, C.blockDensity u y ≤ C.blockDensity (u + x i ω) y} *
        C.blockDensity u y ∂C.blockMeasure (Fin n) ≤
      (2 : ℝ) ^ (-(n : ℝ) * partialErrorExponent C p (Real.logb 2 L / n)) := by
  let φ := C.blockSymm_MeasurableEquiv u
  have hcomp := (C.measurePreserving_blockSymm u).integral_comp' (f := φ) fun y ↦
    μ.real {ω | ∃ i : Fin L, C.blockDensity 0 y ≤ C.blockDensity (x i ω) y} * C.blockDensity 0 y
  have hcongr : (∫ y, μ.real {ω | ∃ i : Fin L, C.blockDensity 0 (φ y) ≤
        C.blockDensity (x i ω) (φ y)} * C.blockDensity 0 (φ y) ∂C.blockMeasure (Fin n)) =
      ∫ y, μ.real {ω | ∃ i : Fin L, C.blockDensity u y ≤ C.blockDensity (u + x i ω) y} *
        C.blockDensity u y ∂C.blockMeasure (Fin n) :=
    MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ by
      simp only [φ, BIOSChannel.blockSymm_MeasurableEquiv_apply, blockDensity_blockSymm_add,
        add_zero])
  rw [← hcongr, hcomp]; exact partial_error_exponent C hp0 hp1 μ x hx_meas hx_dist
end Theorem6
end PartialErrorExponentSection

/-! ### 4. List Coset Decoding Algorithm (LCDA) and Theorem 7 -/
section LCDASection
variable {V : Type*} [MeasurableSpace V]

/-- Linear coset `{x | x ᵥ* A = z}` determined by `A` and syndrome `z`. -/
def cosetOf {k mT : ℕ} (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (z : Fin mT → ZMod 2) :
    Set (Fin k → ZMod 2) := {x | x ᵥ* A = z}
lemma cosetOf_def {k mT : ℕ} (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (z : Fin mT → ZMod 2) :
    cosetOf A z = {x | x ᵥ* A = z} := rfl
@[simp] theorem mem_cosetOf_iff {k mT : ℕ} (A : Matrix (Fin k) (Fin mT) (ZMod 2))
    (z : Fin mT → ZMod 2) (x : Fin k → ZMod 2) : x ∈ cosetOf A z ↔ x ᵥ* A = z := Iff.rfl

/-- Finset version of `cosetOf A z`. -/
def cosetFinset {k mT : ℕ} (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (z : Fin mT → ZMod 2) :
    Finset (Fin k → ZMod 2) := Finset.univ.filter fun x ↦ x ᵥ* A = z
@[simp] theorem mem_cosetFinset_iff {k mT : ℕ} (A : Matrix (Fin k) (Fin mT) (ZMod 2))
    (z : Fin mT → ZMod 2) (x : Fin k → ZMod 2) :
    x ∈ cosetFinset A z ↔ x ᵥ* A = z := by simp [cosetFinset]

/-- Coset representative `u(z)` selected by LCDA maximizing `x ↦ C.blockDensity x v`. -/
def lcdaPick {k mT : ℕ} (C : BIOSChannel V) (A : Matrix (Fin k) (Fin mT) (ZMod 2))
    (v : Fin k → V) (z : Fin mT → ZMod 2) : Fin k → ZMod 2 := by
  classical
  exact if hz : (cosetFinset A z).Nonempty then
    let e := (Fintype.equivFin (Fin k → ZMod 2)).symm
    e (Fin.find (fun i ↦ e i ∈ cosetFinset A z ∧
      ∀ w ∈ cosetFinset A z, C.blockDensity w v ≤ C.blockDensity (e i) v) (by
        obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image _ (fun w ↦ C.blockDensity w v) hz
        exact ⟨Fintype.equivFin _ w₀, by simpa [e] using hw₀,
          fun w hw ↦ by simpa [e] using hmax w hw⟩))
  else 0

private lemma lcdaPick_spec {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (v : Fin k → V) {z : Fin mT → ZMod 2}
    (hz : (cosetOf A z).Nonempty) : lcdaPick C A v z ∈ cosetOf A z ∧
      ∀ w ∈ cosetOf A z, C.blockDensity w v ≤ C.blockDensity (lcdaPick C A v z) v := by
  classical
  obtain ⟨x, hx⟩ := hz
  have hz' : (cosetFinset A z).Nonempty := ⟨x, (mem_cosetFinset_iff A z x).mpr hx⟩
  let e := (Fintype.equivFin (Fin k → ZMod 2)).symm
  have hspec := Fin.find_spec (p := fun i : Fin (Fintype.card (Fin k → ZMod 2)) ↦
    e i ∈ cosetFinset A z ∧ ∀ w ∈ cosetFinset A z, C.blockDensity w v ≤ C.blockDensity (e i) v)
    (by obtain ⟨w₀, hw₀, hmax⟩ := Finset.exists_max_image _ (fun w ↦ C.blockDensity w v) hz'
        exact ⟨Fintype.equivFin _ w₀, by simpa [e] using hw₀,
          fun w hw ↦ by simpa [e] using hmax w hw⟩)
  exact ⟨by simpa [lcdaPick, hz'] using (mem_cosetFinset_iff A z _).mp hspec.1,
    fun w hw ↦ by simpa [lcdaPick, hz'] using hspec.2 w ((mem_cosetFinset_iff A z w).mpr hw)⟩
theorem lcdaPick_mem_cosetOf {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (v : Fin k → V) {z : Fin mT → ZMod 2}
    (hz : (cosetOf A z).Nonempty) : lcdaPick C A v z ∈ cosetOf A z :=
  (lcdaPick_spec C A v hz).1
theorem le_blockDensity_lcdaPick {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (v : Fin k → V) {z : Fin mT → ZMod 2}
    {w : Fin k → ZMod 2} (hw : w ∈ cosetOf A z) :
    C.blockDensity w v ≤ C.blockDensity (lcdaPick C A v z) v :=
  (lcdaPick_spec C A v ⟨w, hw⟩).2 w hw
theorem measurable_lcdaPick {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (z : Fin mT → ZMod 2) :
    Measurable (fun v ↦ lcdaPick C A v z) := by
  classical
  by_cases hz : (cosetFinset A z).Nonempty
  · let e := (Fintype.equivFin (Fin k → ZMod 2)).symm
    refine measurable_of_singleton_preimage fun u ↦ ?_
    by_cases hu : u ∈ cosetFinset A z
    · let i := Fintype.equivFin (Fin k → ZMod 2) u
      rw [show (fun v ↦ lcdaPick C A v z) ⁻¹' {u} =
          (⋂ w ∈ cosetFinset A z, {v | C.blockDensity w v ≤ C.blockDensity u v}) ∩
          (⋂ j, ⋂ (_ : j < i), ⋂ (_ : e j ∈ cosetFinset A z),
            (⋂ w ∈ cosetFinset A z, {v | C.blockDensity w v ≤ C.blockDensity (e j) v})ᶜ) from by
        ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, lcdaPick, hz, ↓reduceDIte]
        rw [Equiv.symm_apply_eq, Fin.find_eq_iff]
        simp only [e, i, Equiv.symm_apply_apply, hu, true_and, not_and]]
      exact (MeasurableSet.biInter (cosetFinset A z).countable_toSet fun w _ ↦ measurableSet_le
        (C.measurable_blockDensity w) (C.measurable_blockDensity u)).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
          (MeasurableSet.biInter (cosetFinset A z).countable_toSet fun w _ ↦ measurableSet_le
            (C.measurable_blockDensity w) (C.measurable_blockDensity (e j))).compl)
    · rw [show (fun v ↦ lcdaPick C A v z) ⁻¹' {u} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        fun v h ↦ hu ((mem_cosetFinset_iff A z u).mpr (h ▸ lcdaPick_mem_cosetOf C A v
          (by obtain ⟨x, hx⟩ := hz; exact ⟨x, (mem_cosetFinset_iff A z x).mp hx⟩)))]
      exact MeasurableSet.empty
  · rw [show (fun v ↦ lcdaPick C A v z) = fun _ ↦ 0 from funext fun v ↦ by simp [lcdaPick, hz]]
    exact measurable_const
/-- List $\mathscr{L}$ delivered by the List Coset Decoding Algorithm (LCDA). -/
def lcdaList {k mT : ℕ} (C : BIOSChannel V) (A : Matrix (Fin k) (Fin mT) (ZMod 2))
    (v : Fin k → V) : Finset (Fin k → ZMod 2) :=
  ((Finset.univ : Finset (Fin mT → ZMod 2)).filter fun z ↦ (cosetFinset A z).Nonempty).image
    fun z ↦ lcdaPick C A v z
theorem mem_lcdaList_iff {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (v : Fin k → V) (u : Fin k → ZMod 2) :
    u ∈ lcdaList C A v ↔ lcdaPick C A v (u ᵥ* A) = u := by
  constructor
  · intro hu; rw [lcdaList, Finset.mem_image] at hu; obtain ⟨z, hz, hpick⟩ := hu
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hz).2
    have hmem := lcdaPick_mem_cosetOf C A v ⟨x, (mem_cosetFinset_iff A z x).mp hx⟩
    rw [hpick, mem_cosetOf_iff] at hmem; rwa [hmem]
  · intro hpick; rw [lcdaList, Finset.mem_image]
    exact ⟨u ᵥ* A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨u, (mem_cosetFinset_iff A (u ᵥ* A) u).mpr rfl⟩⟩, hpick⟩
theorem lcdaList_card_le {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (v : Fin k → V) : (lcdaList C A v).card ≤ 2 ^ mT :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (by simp [ZMod.card]))
theorem lcdaList_card_le_exp2 {k : ℕ} (C : BIOSChannel V) {δ : ℝ} (_hδ : 0 < δ)
    (A : Matrix (Fin k) (Fin (Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ)))) (ZMod 2))
    (v : Fin k → V) :
    ((lcdaList C A v).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (1 - C.biosCapacity + δ)) :=
  (by exact_mod_cast lcdaList_card_le C A v : ((lcdaList C A v).card : ℝ) ≤
    (2 : ℝ) ^ ((Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ)) : ℕ) : ℝ)).trans
    ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (by linarith [C.biosCapacity_le_one]))))
theorem measurableSet_mem_lcdaList {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (u : Fin k → ZMod 2) :
    MeasurableSet {v : Fin k → V | u ∈ lcdaList C A v} := by
  simp_rw [mem_lcdaList_iff]
  exact (measurableSet_singleton u).preimage (measurable_lcdaPick C A (u ᵥ* A))
theorem measurableSet_lcdaList_eq {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (S : Finset (Fin k → ZMod 2)) :
    MeasurableSet {v : Fin k → V | lcdaList C A v = S} := by
  rw [show {v : Fin k → V | lcdaList C A v = S} =
      (⋂ u ∈ S, {v | u ∈ lcdaList C A v}) ∩ (⋂ u ∈ Sᶜ, {v | u ∉ lcdaList C A v}) from by
    ext v; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_compl]
    exact ⟨fun h ↦ h ▸ ⟨fun _ hu ↦ hu, fun _ hu ↦ hu⟩, fun ⟨h1, h2⟩ ↦ Finset.ext fun u ↦
      ⟨fun hu ↦ by_contra fun hc ↦ h2 u hc hu, fun hu ↦ h1 u hu⟩⟩]
  exact (MeasurableSet.biInter S.countable_toSet fun u _ ↦
    measurableSet_mem_lcdaList C A u).inter (MeasurableSet.biInter Sᶜ.countable_toSet
    fun u _ ↦ (measurableSet_mem_lcdaList C A u).compl)
theorem measurable_lcdaList {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) :
    @Measurable (Fin k → V) (Finset (Fin k → ZMod 2)) inferInstance ⊤ (lcdaList C A) :=
  @measurable_of_singleton_preimage _ _ inferInstance ⊤ _ _ (measurableSet_lcdaList_eq C A)
private lemma measurableSet_zero_coset_miss {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) :
    MeasurableSet {v : Fin k → V | ∃ x : Fin k → ZMod 2, x ≠ 0 ∧ x ᵥ* A = 0 ∧
      C.blockDensity 0 v ≤ C.blockDensity x v} := by
  classical
  rw [show {v : Fin k → V | ∃ x, x ≠ 0 ∧ x ᵥ* A = 0 ∧ C.blockDensity 0 v ≤ C.blockDensity x v} =
      ⋃ x ∈ (Finset.univ : Finset (Fin k → ZMod 2)).filter (fun x ↦ x ≠ 0 ∧ x ᵥ* A = 0),
        {v | C.blockDensity 0 v ≤ C.blockDensity x v} by ext v; simp [and_assoc]]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ ↦
    measurableSet_le (C.measurable_blockDensity 0) (C.measurable_blockDensity x)
/-- By coset symmetry of BIOS channels, the conditional miss probability for any message `u` is
bounded above by the pessimistic zero-coset miss probability. -/
theorem lcda_cond_miss_le_zero_coset {k mT : ℕ} (C : BIOSChannel V)
    (A : Matrix (Fin k) (Fin mT) (ZMod 2)) (u : Fin k → ZMod 2) :
    ∫ v, (if u ∉ lcdaList C A v then C.blockDensity u v else 0) ∂C.blockMeasure (Fin k) ≤
      ∫ v, (if ∃ x : Fin k → ZMod 2, x ≠ 0 ∧ x ᵥ* A = 0 ∧
            C.blockDensity 0 v ≤ C.blockDensity x v
          then C.blockDensity 0 v else 0) ∂C.blockMeasure (Fin k) := by
  classical
  let φ := C.blockSymm_MeasurableEquiv u
  let E0 : Set (Fin k → V) :=
    {v | ∃ x, x ≠ 0 ∧ x ᵥ* A = 0 ∧ C.blockDensity 0 v ≤ C.blockDensity x v}
  have hcomp := (C.measurePreserving_blockSymm u).integral_comp' (f := φ) fun v ↦
    if ∃ x, x ≠ 0 ∧ x ᵥ* A = 0 ∧ C.blockDensity 0 v ≤ C.blockDensity x v
      then C.blockDensity 0 v else 0
  have hcongr : (∫ v, (if ∃ x, x ≠ 0 ∧ x ᵥ* A = 0 ∧ C.blockDensity 0 (φ v) ≤
        C.blockDensity x (φ v) then C.blockDensity 0 (φ v) else 0) ∂C.blockMeasure (Fin k)) =
      ∫ v, (if ∃ x, x ≠ 0 ∧ x ᵥ* A = 0 ∧ C.blockDensity u v ≤ C.blockDensity (u + x) v
        then C.blockDensity u v else 0) ∂C.blockMeasure (Fin k) :=
    MeasureTheory.integral_congr_ae (ae_of_all _ fun v ↦ by
      simp only [φ, BIOSChannel.blockSymm_MeasurableEquiv_apply, blockDensity_blockSymm_add,
        add_zero])
  rw [← hcomp, hcongr]
  have hint_l : Integrable (fun v ↦ if u ∉ lcdaList C A v then C.blockDensity u v else 0)
      (C.blockMeasure (Fin k)) :=
    ((C.integrable_blockDensity u).indicator (measurableSet_mem_lcdaList C A u).compl).congr
      (ae_of_all _ fun v ↦ by simp [Set.indicator])
  have hint_r : Integrable (fun v ↦ if ∃ x, x ≠ 0 ∧ x ᵥ* A = 0 ∧
      C.blockDensity u v ≤ C.blockDensity (u + x) v then C.blockDensity u v else 0)
      (C.blockMeasure (Fin k)) := by
    have hpre : {v : Fin k → V | ∃ x, x ≠ 0 ∧ x ᵥ* A = 0 ∧
        C.blockDensity u v ≤ C.blockDensity (u + x) v} = φ ⁻¹' E0 := by
      ext v; simp [E0, φ, blockDensity_blockSymm_add]
    exact ((C.integrable_blockDensity u).indicator
      (hpre ▸ (measurableSet_zero_coset_miss C A).preimage φ.measurable)).congr
      (ae_of_all _ fun v ↦ by simp [Set.indicator])
  refine MeasureTheory.integral_mono hint_l hint_r fun v ↦ ?_
  by_cases hu : u ∉ lcdaList C A v
  · let w := lcdaPick C A v (u ᵥ* A)
    have hex : ∃ x', x' ≠ 0 ∧ x' ᵥ* A = 0 ∧ C.blockDensity u v ≤ C.blockDensity (u + x') v :=
      ⟨w - u, sub_ne_zero.mpr fun h ↦ hu ((mem_lcdaList_iff C A v u).mpr h),
        by rw [Matrix.sub_vecMul, lcdaPick_mem_cosetOf C A v ⟨u, rfl⟩, sub_self], by
        rw [show u + (w - u) = w by abel]
        exact le_blockDensity_lcdaPick C A v (show u ∈ cosetOf A (u ᵥ* A) from rfl)⟩
    simp only [hu, not_false_eq_true, ↓reduceIte, hex, le_rfl]
  · simp only [hu, ↓reduceIte]; split_ifs <;> [exact C.blockDensity_nonneg u v; exact le_rfl]
private lemma sum_bernoulliMatrix_vecMul_zero {k mT : ℕ} {x : Fin k → ZMod 2} (hx : x ≠ 0) :
    (∑ A : Matrix (Fin k) (Fin mT) (ZMod 2), if x ᵥ* A = 0 then
      (bernoulliMatrixPMF k mT (1 / 2) (by norm_num) (by norm_num) A).toReal else 0) =
      (2 : ℝ)⁻¹ ^ mT := by
  let pA := bernoulliMatrixPMF k mT (1 / 2) (by norm_num) (by norm_num)
  have h0 : ((pA.map (fun A ↦ x ᵥ* A)) 0).toReal = (2 : ℝ)⁻¹ ^ mT := by
    have hp := paritySuccessProb_half (hammingNorm_pos_iff.mpr hx)
    have hmap : pA.map (fun A ↦ x ᵥ* A) =
        bernoulliVectorPMF mT (1 / 2) (by norm_num) (by norm_num) := by
      dsimp [pA]; rw [bernoulliMatrixPMF_map_vecMul]; congr 1
    rw [hmap, toReal_bernoulliVectorPMF_half]
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun A _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ A; exact ENNReal.zero_ne_top]] at h0
  rw [← h0]; exact Finset.sum_congr rfl fun A _ ↦ by
    by_cases hA : x ᵥ* A = 0 <;> simp [hA, eq_comm, pA]
/-- Intermediate random-`A` zero-coset miss bound via `partialErrorExponent`. -/
theorem lcda_random_zero_coset_miss_le (C : BIOSChannel V) (k mT : ℕ) :
    ∑ A : Matrix (Fin k) (Fin mT) (ZMod 2),
      (bernoulliMatrixPMF k mT (1 / 2) (by norm_num) (by norm_num) A).toReal *
        ∫ v, (if ∃ x : Fin k → ZMod 2, x ≠ 0 ∧ x ᵥ* A = 0 ∧
              C.blockDensity 0 v ≤ C.blockDensity x v
            then C.blockDensity 0 v else 0) ∂C.blockMeasure (Fin k) ≤
      (2 : ℝ) ^ (-(k : ℝ) * partialErrorExponent C (1 / 2) (((k : ℝ) - mT) / k)) := by
  classical
  let pA := bernoulliMatrixPMF k mT (1 / 2) (by norm_num) (by norm_num)
  let p2 := bernoulliVectorPMF k (1 / 2) (by norm_num) (by norm_num)
  let pred : (Fin k → ZMod 2) → Matrix (Fin k) (Fin mT) (ZMod 2) → (Fin k → V) → Prop :=
    fun x A v ↦ x ≠ 0 ∧ x ᵥ* A = 0 ∧ C.blockDensity 0 v ≤ C.blockDensity x v
  let f : (Fin k → V) → ℝ := fun v ↦ ∑ A, if ∃ x, pred x A v then (pA A).toReal else 0
  rw [show ∑ A, (pA A).toReal * ∫ v, (if ∃ x, pred x A v then C.blockDensity 0 v else 0)
        ∂C.blockMeasure (Fin k) = ∫ v, f v * C.blockDensity 0 v ∂C.blockMeasure (Fin k) from by
    have hintA : ∀ A, Integrable (fun v ↦ (pA A).toReal *
        (if ∃ x, pred x A v then C.blockDensity 0 v else 0)) (C.blockMeasure (Fin k)) := fun A ↦
      (((C.integrable_blockDensity 0).indicator (measurableSet_zero_coset_miss C A)).congr
        (ae_of_all _ fun v ↦ by simp [Set.indicator, pred])).const_mul _
    simp_rw [← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_finsetSum _ fun A _ ↦ hintA A]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp [f]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring]
  have hf1 : ∀ v, f v ≤ 1 := fun v ↦ (Finset.sum_le_sum fun A _ ↦ by
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans_eq (PMF.sum_toReal_eq_one pA)
  let M : ℝ := (2 : ℝ) ^ ((k : ℝ) - (mT : ℝ))
  have hM0 : 0 ≤ M := by positivity
  have hMR : 0 < k → M ≤ (2 : ℝ) ^ ((k : ℝ) * (((k : ℝ) - mT) / k)) := fun hk ↦ by
    dsimp [M]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  have hf_meas : Measurable f := by
    let g : Finset (Fin k → ZMod 2) → ℝ := fun S ↦
      ∑ A, if ∃ x ∈ S, x ≠ 0 ∧ x ᵥ* A = 0 then (pA A).toReal else 0
    rw [show f = fun v ↦ g (Finset.univ.filter fun u ↦
        C.blockDensity 0 v ≤ C.blockDensity u v) from funext fun v ↦
      Finset.sum_congr rfl fun A _ ↦ by simp [pred, and_left_comm, and_comm]]
    exact measurable_comp_blockDensity_le C g
  refine partialErrorExponent_integral_bound C (by norm_num) (by norm_num) hM0 hMR hf_meas
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl])
    hf1 fun γ hγ v hw0 ↦ ?_
  let s : ℝ := 1 / (1 + γ); have hs_pos : 0 < s := div_pos one_pos (by linarith [hγ.1])
  let q : ℝ := ∑ x : Fin k → ZMod 2,
    if x ≠ 0 ∧ C.blockDensity 0 v ≤ C.blockDensity x v then (2 : ℝ)⁻¹ ^ mT else 0
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun x _ ↦ by split_ifs <;> positivity
  have hunion : f v ≤ min 1 q := le_min (hf1 v) (by
    calc f v ≤ ∑ A, ∑ x, if pred x A v then (pA A).toReal else 0 := Finset.sum_le_sum fun A _ ↦ by
          split_ifs with h
          · obtain ⟨x, hx⟩ := h
            exact (Finset.single_le_sum (fun y _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg;
              exact le_rfl]) (Finset.mem_univ x)).trans_eq' (by simp [hx])
          · exact Finset.sum_nonneg fun y _ ↦ by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      _ = ∑ x, ∑ A, if pred x A v then (pA A).toReal else 0 := Finset.sum_comm
      _ = q := Finset.sum_congr rfl fun x _ ↦ by
          by_cases hx : x ≠ 0 ∧ C.blockDensity 0 v ≤ C.blockDensity x v
          · have hif : ∀ A, (if pred x A v then (pA A).toReal else 0) =
                if x ᵥ* A = 0 then (pA A).toReal else 0 := fun A ↦ ite_congr
              (propext ⟨fun h ↦ h.2.1, fun h ↦ ⟨hx.1, h, hx.2⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
            simp_rw [hif]; rw [sum_bernoulliMatrix_vecMul_zero hx.1, ite_eq_left_iff.mpr fun h ↦
              absurd hx h]
          · simp [show ∀ A, (if pred x A v then (pA A).toReal else 0) = 0 from fun A ↦ by
              split_ifs with h <;> [exact False.elim (hx ⟨h.1, h.2.2⟩); rfl], hx])
  have hM_eq : M * (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ mT := by
    dsimp [M]; rw [inv_pow, inv_pow, ← one_div, ← one_div, one_div, one_div,
      ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast (2 : ℝ) mT,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  have hq_bd : q ≤ M * ∑ x, (p2 x).toReal * (C.blockDensity x v / C.blockDensity 0 v) ^ s := by
    calc q ≤ (2 : ℝ)⁻¹ ^ mT * ∑ x, (C.blockDensity x v / C.blockDensity 0 v) ^ s := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_; split_ifs with hx
          · simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (Real.one_le_rpow ((one_le_div hw0).mpr hx.2) hs_pos.le) (by positivity)
          · exact mul_nonneg (by positivity)
              (Real.rpow_nonneg (div_nonneg (C.blockDensity_nonneg x v) hw0.le) _)
      _ = M * ∑ x, (p2 x).toReal * (C.blockDensity x v / C.blockDensity 0 v) ^ s := by
          rw [← hM_eq, mul_assoc, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun x _ ↦ by rw [toReal_bernoulliVectorPMF_half]
  have hsum_nn : 0 ≤ ∑ x, (p2 x).toReal * (C.blockDensity x v / C.blockDensity 0 v) ^ s :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (div_nonneg (C.blockDensity_nonneg x v) hw0.le) _)
  exact (hunion.trans (min_one_le_rpow hq_nn hγ.1 hγ.2)).trans
    ((Real.rpow_le_rpow hq_nn hq_bd hγ.1).trans_eq (Real.mul_rpow (by positivity) hsum_nn))
/-- **Theorem 7 (`theorem_for_SBGMC`)**: Existence of LCDA matrices with exponential miss-rate decay
and list size `≤ 2 ^ (k * (1 - C + δ))` uniformly over all messages `u`. -/
theorem theorem_for_SBGMC (C : BIOSChannel V) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ A : Matrix (Fin k) (Fin (Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ)))) (ZMod 2),
        (∀ v : Fin k → V,
          ((lcdaList C A v).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (1 - C.biosCapacity + δ))) ∧
        (∀ u : Fin k → ZMod 2,
          ∫ v, (if u ∉ lcdaList C A v then C.blockDensity u v else 0)
            ∂C.blockMeasure (Fin k) ≤ ε) := by
  let k₁ : ℕ := Nat.ceil (4 / δ) + 1
  have hR_le : ∀ k : ℕ, k₁ ≤ k →
      ((k : ℝ) - (Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ)) : ℝ)) / k ≤
        C.biosCapacity - 3 * δ / 4 := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hk)
    have h4 : 4 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hk)
    rw [div_le_iff₀ hδ] at h4
    have hk1 : 1 / (k : ℝ) ≤ δ / 4 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have hmT_gt := Nat.lt_floor_add_one ((k : ℝ) * (1 - C.biosCapacity + δ))
    calc ((k : ℝ) - (Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ)) : ℝ)) / k
        ≤ ((k : ℝ) * (C.biosCapacity - δ) + 1) / k :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
      _ = C.biosCapacity - δ + 1 / k := by field_simp [hk_pos.ne']
      _ ≤ C.biosCapacity - 3 * δ / 4 := by linarith
  have hE_ex : ∃ E_min : ℝ, 0 < E_min ∧ ∀ k : ℕ, k₁ ≤ k → E_min ≤ partialErrorExponent C (1 / 2)
      (((k : ℝ) - (Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ)) : ℝ)) / k) := by
    by_cases hC_le : C.biosCapacity ≤ δ / 2
    · refine ⟨δ / 4, by linarith, fun k hk ↦ ?_⟩
      have hR := (hR_le k hk).trans (by linarith : C.biosCapacity - 3 * δ / 4 ≤ -δ / 4)
      have hE0 := partialGallagerE0_nonneg C (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_le_one
      exact (by linarith : δ / 4 ≤ partialGallagerE0 C (1 / 2) 1 - 1 * _).trans
        (le_partialErrorExponent C (by norm_num) (by norm_num) zero_le_one le_rfl _)
    · have hR_lt : C.biosCapacity - 3 * δ / 4 < C.partialMutualInfo0 (1 / 2) := by
        rw [← C.biosCapacity_eq_partialMutualInfo0_one_half]; linarith
      exact ⟨_, partialErrorExponent_pos C (by norm_num) (by norm_num) hR_lt,
        fun k hk ↦ partialErrorExponent_antitone C (by norm_num) (by norm_num) (hR_le k hk)⟩
  obtain ⟨E_min, hE_min, hE_lb⟩ := hE_ex
  have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-E_min)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
        (Or.inl ⟨by norm_num, neg_lt_zero.mpr hE_min⟩))
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max k₁ k₂, fun k hk ↦ ?_⟩; let mT := Nat.floor ((k : ℝ) * (1 - C.biosCapacity + δ))
  have hpow_le : (2 : ℝ) ^ (-(k : ℝ) * partialErrorExponent C (1 / 2) (((k : ℝ) - mT) / k)) ≤ ε :=
    ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr
      (by nlinarith [hE_lb k (le_trans (le_max_left _ _) hk)])).trans
      ((show (2 : ℝ) ^ (-(k : ℝ) * E_min) = ((2 : ℝ) ^ (-E_min)) ^ k by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-E_min)) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring).symm ▸ (hk₂ k (le_trans (le_max_right _ _) hk)).le)
  obtain ⟨A, hA⟩ := exists_le_of_sum_toReal_mul_le
    (bernoulliMatrixPMF k mT (1 / 2) (by norm_num) (by norm_num))
    ((lcda_random_zero_coset_miss_le C k mT).trans hpow_le)
  exact ⟨A, fun v ↦ lcdaList_card_le_exp2 C hδ A v,
    fun u ↦ (lcda_cond_miss_le_zero_coset C A u).trans hA⟩
end LCDASection

end Papers.arxiv_2504_13731
end
