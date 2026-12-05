module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_14347.Defs

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Algebra.CharP.Two
import TauCeti.InformationTheory.Hamming

/-!
# Test Distributions, Fourier Identities, and Algorithms

Formalizes the distributions `D` and `D_C`, their normalization and Fourier identities, and the
decision and search algorithms of Section 3 (`algo.tex:73-218, 463-498`) of Bogdanov, Chatterjee,
Li, and Vasudevan, *Decoding Balanced Linear Codes With Preprocessing* (`arXiv:2510.14347`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_14347.unitVec`, `flipBit`: standard basis vectors and single-bit flips.
* `Papers.arxiv_2510_14347.distD`, `distDPM`: XOR of `ℓ` uniform standard basis vectors.
* `Papers.arxiv_2510_14347.normFactor`: normalization factor `Z_C = D(C⊥)` (`eq:norm_zc`).
* `Papers.arxiv_2510_14347.distDC`, `distDCPM`: distribution `D` conditioned on `C⊥`.
* `Papers.arxiv_2510_14347.fourierCoeff`: Fourier transform `E[(-1)^⟨h, w⟩]`.
* `Papers.arxiv_2510_14347.fourierCoeff_distD`: explicit formula `(1 - 2 * wt(w) / m)^ℓ`
  (`eq:val_fourier`).
* `Papers.arxiv_2510_14347.fourierCoeff_distDC_eq`, `normFactor_eq_sum_fourierCoeff`,
  `fourierCoeff_distDC_eq_div`: dual Fourier identities (`eq:fourier_expand`, `eq:norm_factor`,
  `eq:hat_DC`).
* `Papers.arxiv_2510_14347.decideEval`, `searchErrorEst`, `searchSolve`, `decideAlgo`,
  `searchAlgo`: decision and search algorithms (`alg:decideNCP`, `alg:searchNCP`).

## Source correspondence

* `algo.tex:73-108` — preprocessing sampling (`alg:pre`), distributions `D` and `D_C`.
* `algo.tex:120-157` — decision algorithm (`alg:decideNCP`).
* `algo.tex:165-218` — normalization `Z_C` (`eq:norm_zc`), Fourier identities
  (`eq:fourier_expand`, `eq:norm_factor`, `eq:hat_DC`, `eq:val_fourier`).
* `algo.tex:463-498` — search algorithm (`alg:searchNCP`).
-/

public section

namespace Papers.arxiv_2510_14347

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Matrix TauCeti

local instance instFactNatPrimeTwoDist : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zMod_two_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

/-! ### Helper identities for `(-1 : ℝ) ^ (z : ZMod 2).val` -/

lemma negOnePow_bit_eq_ite (z : ZMod 2) :
    (-1 : ℝ) ^ z.val = if z = 0 then 1 else -1 := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases zMod_two_eq_zero_or_one z with rfl | rfl
  · simp
  · simp [h1]

lemma negOnePow_bit_zero : (-1 : ℝ) ^ (0 : ZMod 2).val = 1 := by norm_num

@[simp]
lemma negOnePow_bit_one : (-1 : ℝ) ^ (1 : ZMod 2).val = -1 := by
  rw [show (1 : ZMod 2).val = 1 from rfl]
  norm_num

lemma negOnePow_bit_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zMod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zMod_two_eq_zero_or_one b with rfl | rfl
  · simp
  · simp [h1]
  · simp [h1]
  · simp [h2, h1]

lemma negOnePow_bit_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, (-1 : ℝ) ^ (f j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, negOnePow_bit_add, ih]

lemma negOnePow_bit_abs (z : ZMod 2) : |(-1 : ℝ) ^ z.val| = 1 := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases zMod_two_eq_zero_or_one z with rfl | rfl
  · simp
  · simp [h1]

/-! ### Unit vectors and bit flips (`algo.tex:104, 486`) -/

/-- The `i`-th standard basis vector in `𝔽₂^m`. -/
def unitVec {m : ℕ} (i : Fin m) : Fin m → ZMod 2 :=
  Pi.single i 1

lemma unitVec_def {m : ℕ} (i : Fin m) : unitVec i = Pi.single i 1 := by rfl

@[simp]
lemma unitVec_apply {m : ℕ} (i j : Fin m) :
    unitVec i j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ZMod 2) j

lemma unitVec_self {m : ℕ} (i : Fin m) : unitVec i i = 1 := by simp

lemma unitVec_of_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) : unitVec i j = 0 := by simp [h]

@[simp]
lemma bitInner_unitVec_left {m : ℕ} (i : Fin m) (w : Fin m → ZMod 2) :
    bitInner (unitVec i) w = w i := by
  rw [bitInner_def, dotProduct]
  calc ∑ j : Fin m, unitVec i j * w j
      = ∑ j : Fin m, if j = i then w i else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : j = i <;> simp [h]
    _ = w i := by simp

@[simp]
lemma bitInner_unitVec_right {m : ℕ} (w : Fin m → ZMod 2) (i : Fin m) :
    bitInner w (unitVec i) = w i := by
  rw [bitInner_comm, bitInner_unitVec_left]

@[simp]
lemma hammingNorm_unitVec {m : ℕ} (i : Fin m) : hammingNorm (unitVec i) = 1 := by
  rw [hammingNorm]
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ unitVec i j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, unitVec_apply]
    by_cases h : j = i <;> simp [h]
  rw [hfilt, Finset.card_singleton]

/-- Flipping the `i`-th coordinate of `w ∈ 𝔽₂^m` (`w^{(i)}` in `algo.tex:486`). -/
def flipBit {m : ℕ} (w : Fin m → ZMod 2) (i : Fin m) : Fin m → ZMod 2 :=
  w + unitVec i

lemma flipBit_def {m : ℕ} (w : Fin m → ZMod 2) (i : Fin m) :
    flipBit w i = w + unitVec i := by rfl

@[simp]
lemma flipBit_apply {m : ℕ} (w : Fin m → ZMod 2) (i j : Fin m) :
    flipBit w i j = w j + if j = i then 1 else 0 := by
  simp [flipBit_def]

lemma flipBit_apply_self {m : ℕ} (w : Fin m → ZMod 2) (i : Fin m) :
    flipBit w i i = w i + 1 := by simp

lemma flipBit_apply_of_ne {m : ℕ} (w : Fin m → ZMod 2) {i j : Fin m} (h : j ≠ i) :
    flipBit w i j = w j := by simp [h]

@[simp]
lemma flipBit_flipBit {m : ℕ} (w : Fin m → ZMod 2) (i : Fin m) :
    flipBit (flipBit w i) i = w := by
  ext j
  by_cases h : j = i
  · subst h
    have h2 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    simp [add_assoc, h2]
  · simp [h]

lemma flipBit_add_left {m : ℕ} (v w : Fin m → ZMod 2) (i : Fin m) :
    flipBit (v + w) i = v + flipBit w i := by
  ext j
  simp [add_assoc]

lemma add_flipBit_left {m : ℕ} (v w : Fin m → ZMod 2) (i : Fin m) :
    flipBit v i + w = flipBit (v + w) i := by
  ext j
  simp only [flipBit_apply, Pi.add_apply]
  ring

lemma bitInner_flipBit_right {m : ℕ} (h w : Fin m → ZMod 2) (i : Fin m) :
    bitInner h (flipBit w i) = bitInner h w + h i := by
  rw [flipBit_def, bitInner_add_right, bitInner_unitVec_right]

lemma bitInner_flipBit_left {m : ℕ} (w v : Fin m → ZMod 2) (i : Fin m) :
    bitInner (flipBit w i) v = bitInner w v + v i := by
  rw [flipBit_def, bitInner_add_left, bitInner_unitVec_left]

lemma hammingNorm_flipBit_of_eq_zero {m : ℕ} {w : Fin m → ZMod 2} {i : Fin m}
    (hw : w i = 0) :
    hammingNorm (flipBit w i) = hammingNorm w + 1 := by
  rw [flipBit_def]
  have hdisj : Disjoint (Function.support w) (Function.support (unitVec i)) := by
    rw [Set.disjoint_iff]
    intro j ⟨hjw, hju⟩
    have hji : j = i := by
      by_contra hne
      exact hju (unitVec_of_ne hne)
    subst hji
    exact hjw hw
  rw [TauCeti.hammingNorm_add_of_disjoint hdisj, hammingNorm_unitVec]

lemma hammingNorm_flipBit_of_eq_one {m : ℕ} {w : Fin m → ZMod 2} {i : Fin m}
    (hw : w i = 1) :
    hammingNorm (flipBit w i) + 1 = hammingNorm w := by
  have h0 : flipBit w i i = 0 := by
    rw [flipBit_apply_self, hw]
    exact CharTwo.add_self_eq_zero 1
  have h := hammingNorm_flipBit_of_eq_zero h0
  rw [flipBit_flipBit] at h
  exact h.symm

lemma hammingNorm_flipBit_sub_one {m : ℕ} {w : Fin m → ZMod 2} {i : Fin m}
    (hw : w i = 1) :
    hammingNorm (flipBit w i) = hammingNorm w - 1 := by
  have h := hammingNorm_flipBit_of_eq_one hw
  omega

lemma one_le_hammingNorm_of_eq_one {m : ℕ} {w : Fin m → ZMod 2} {i : Fin m}
    (hw : w i = 1) :
    1 ≤ hammingNorm w := by
  have h := hammingNorm_flipBit_of_eq_one hw
  omega

/-! ### Distributions `D` and `D_C` (`algo.tex:104-108, 166-172`) -/

private noncomputable def uniformFinFunPMF (m ℓ : ℕ) (hm : 0 < m) : PMF (Fin ℓ → Fin m) :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  PMF.ofFintype (fun _ : Fin ℓ → Fin m ↦ (Fintype.card (Fin ℓ → Fin m) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

private lemma uniformFinFunPMF_apply (m ℓ : ℕ) (hm : 0 < m) (idx : Fin ℓ → Fin m) :
    uniformFinFunPMF m ℓ hm idx = ((m : ℝ≥0∞) ^ ℓ)⁻¹ := by
  rw [uniformFinFunPMF, PMF.ofFintype_apply, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  norm_cast

/-- The `PMF` underlying distribution `D`: for `m > 0`, the distribution of `u₁ + ⋯ + u_ℓ`
where `u₁, ..., u_ℓ` are i.i.d. uniform length-`m` standard basis vectors (`algo.tex:104`).
For `m = 0`, `Fin 0 → ZMod 2` is a singleton `{0}` so `PMF.pure 0` is canonical. -/
noncomputable def distDPM (m ℓ : ℕ) : PMF (Fin m → ZMod 2) :=
  if hm : 0 < m then
    (uniformFinFunPMF m ℓ hm).map (fun idx : Fin ℓ → Fin m ↦ ∑ j : Fin ℓ, unitVec (idx j))
  else
    PMF.pure 0

private lemma distDPM_def_of_pos {m ℓ : ℕ} (hm : 0 < m) :
    distDPM m ℓ =
      (uniformFinFunPMF m ℓ hm).map (fun idx : Fin ℓ → Fin m ↦ ∑ j : Fin ℓ, unitVec (idx j)) := by
  dsimp only [distDPM]
  split_ifs
  rfl

@[simp]
lemma distDPM_apply_of_pos {m ℓ : ℕ} (hm : 0 < m) (h : Fin m → ZMod 2) :
    distDPM m ℓ h =
      ((Finset.univ.filter fun idx : Fin ℓ → Fin m ↦ ∑ j, unitVec (idx j) = h).card : ℝ≥0∞) *
        ((m : ℝ≥0∞) ^ ℓ)⁻¹ := by
  classical
  rw [distDPM_def_of_pos hm, PMF.map_apply,
    tsum_eq_sum (s := Finset.univ) (fun _ hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp_rw [uniformFinFunPMF_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt :
      (Finset.univ.filter fun idx : Fin ℓ → Fin m ↦ h = ∑ j, unitVec (idx j)) =
        Finset.univ.filter fun idx : Fin ℓ → Fin m ↦ ∑ j, unitVec (idx j) = h := by
    ext idx
    simp [eq_comm]
  rw [hfilt]

/-- The probability measure `D` on `𝔽₂^m` (`algo.tex:104`). -/
noncomputable def distD (m ℓ : ℕ) : Measure (Fin m → ZMod 2) :=
  (distDPM m ℓ).toMeasure

lemma distD_def (m ℓ : ℕ) : distD m ℓ = (distDPM m ℓ).toMeasure := by rfl

instance instIsProbabilityMeasureDistD (m ℓ : ℕ) : IsProbabilityMeasure (distD m ℓ) := by
  dsimp only [distD]
  infer_instance

lemma distD_real_singleton (m ℓ : ℕ) (h : Fin m → ZMod 2) :
    (distD m ℓ).real {h} = (distDPM m ℓ h).toReal := by
  rw [distD_def, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton h)]

lemma distDPM_zero_pos {m ℓ : ℕ} (hm : 0 < m) (hℓ : Even ℓ) :
    0 < distDPM m ℓ 0 := by
  obtain ⟨k, hk⟩ := hℓ
  let i₀ : Fin m := ⟨0, hm⟩
  let idx₀ : Fin ℓ → Fin m := fun _ ↦ i₀
  have hsum0 : ∑ _j : Fin ℓ, unitVec i₀ = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, add_nsmul]
    ext a
    exact CharTwo.add_self_eq_zero _
  have hmem : idx₀ ∈ Finset.univ.filter fun idx : Fin ℓ → Fin m ↦ ∑ j, unitVec (idx j) = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum0⟩
  have hcard : 0 < (Finset.univ.filter
      fun idx : Fin ℓ → Fin m ↦ ∑ j, unitVec (idx j) = 0).card :=
    Finset.card_pos.mpr ⟨idx₀, hmem⟩
  rw [distDPM_apply_of_pos hm 0]
  have hm0 : (m : ℝ≥0∞) ^ ℓ ≠ ⊤ := by
    rw [← ENNReal.coe_natCast]
    exact ENNReal.pow_ne_top ENNReal.coe_ne_top
  exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.inv_ne_zero.mpr hm0)

lemma distD_real_zero_pos {m ℓ : ℕ} (hm : 0 < m) (hℓ : Even ℓ) :
    0 < (distD m ℓ).real {0} := by
  rw [distD_real_singleton]
  exact ENNReal.toReal_pos (distDPM_zero_pos hm hℓ).ne' (PMF.apply_ne_top _ _)

/-- Normalization factor `Z_C = D(C⊥) = ∑_{h ∈ C⊥} D(h)` (`algo.tex:166-172`, `eq:norm_zc`). -/
noncomputable def normFactor {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ) : ℝ :=
  (distD m ℓ).real (dualCodeOfMatrix C : Set (Fin m → ZMod 2))

lemma normFactor_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ) :
    normFactor C ℓ = (distD m ℓ).real (dualCodeOfMatrix C : Set (Fin m → ZMod 2)) := by rfl

lemma normFactor_nonneg {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ) :
    0 ≤ normFactor C ℓ := by
  rw [normFactor_def]
  exact measureReal_nonneg

lemma normFactor_le_one {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ) :
    normFactor C ℓ ≤ 1 := by
  rw [normFactor_def]
  exact measureReal_le_one

/-- `eq:norm_zc`: `Z_C = ∑_{h ∈ C⊥} D(h)`. -/
theorem normFactor_eq_sum {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ)
    [DecidablePred (· ∈ dualCodeOfMatrix C)] :
    normFactor C ℓ =
      ∑ h ∈ Finset.univ.filter (· ∈ dualCodeOfMatrix C), (distD m ℓ).real {h} := by
  let s : Finset (Fin m → ZMod 2) := Finset.univ.filter (· ∈ dualCodeOfMatrix C)
  have hs_coe : (s : Set (Fin m → ZMod 2)) = (dualCodeOfMatrix C : Set (Fin m → ZMod 2)) := by
    ext h; simp [s]
  rw [normFactor_def, ← hs_coe, distD_def, measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun h _ ↦ PMF.apply_ne_top _ h)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← distD_def, distD_real_singleton]

lemma normFactor_eq_sum_ite {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ)
    [DecidablePred (· ∈ dualCodeOfMatrix C)] :
    normFactor C ℓ =
      ∑ h : Fin m → ZMod 2,
        (distD m ℓ).real {h} * (if h ∈ dualCodeOfMatrix C then 1 else 0) := by
  rw [normFactor_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  split_ifs <;> simp

/-- For `m > 0` and even `ℓ`, `0^m ∈ C⊥` has positive probability under `D`, so `Z_C > 0`
(`algo.tex:108`). -/
theorem normFactor_pos {m n : ℕ} (hm : 0 < m) (C : Matrix (Fin m) (Fin n) (ZMod 2))
    {ℓ : ℕ} (hℓ : Even ℓ) :
    0 < normFactor C ℓ := by
  have hmem : (0 : Fin m → ZMod 2) ∈ (dualCodeOfMatrix C : Set (Fin m → ZMod 2)) :=
    (dualCodeOfMatrix C).zero_mem
  have hle : (distD m ℓ).real {0} ≤ normFactor C ℓ := by
    rw [normFactor_def]
    exact measureReal_mono (Set.singleton_subset_iff.mpr hmem)
  exact lt_of_lt_of_le (distD_real_zero_pos hm hℓ) hle

private lemma exists_dual_in_support_of_normFactor_pos {m n : ℕ}
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} {ℓ : ℕ} (hZ : 0 < normFactor C ℓ) :
    ∃ a ∈ (dualCodeOfMatrix C : Set (Fin m → ZMod 2)), a ∈ (distDPM m ℓ).support := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : normFactor C ℓ = 0 := by
    rw [normFactor_eq_sum]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hmem : h ∈ (dualCodeOfMatrix C : Set (Fin m → ZMod 2)) := (Finset.mem_filter.mp hh).2
    have hnot : h ∉ (distDPM m ℓ).support := hnone h hmem
    rw [distD_real_singleton, (PMF.apply_eq_zero_iff _ _).mpr hnot, ENNReal.toReal_zero]
  linarith

/-- The `PMF` underlying the conditional distribution `D_C` (`algo.tex:105, 166`): conditioning
`D` on `C⊥` whenever `D(C⊥) > 0` (which always holds when `m > 0` and `ℓ` is even). -/
noncomputable def distDCPM {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ) :
    PMF (Fin m → ZMod 2) := by
  classical
  exact
    if h : ∃ a ∈ (dualCodeOfMatrix C : Set (Fin m → ZMod 2)), a ∈ (distDPM m ℓ).support then
      (distDPM m ℓ).filter (dualCodeOfMatrix C : Set (Fin m → ZMod 2)) h
    else
      PMF.pure 0

/-- The conditional distribution `D_C` on `𝔽₂^m` (`algo.tex:105, 166`). -/
noncomputable def distDC {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ) :
    Measure (Fin m → ZMod 2) :=
  (distDCPM C ℓ).toMeasure

lemma distDC_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ) :
    distDC C ℓ = (distDCPM C ℓ).toMeasure := by rfl

instance instIsProbabilityMeasureDistDC {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (ℓ : ℕ) : IsProbabilityMeasure (distDC C ℓ) := by
  dsimp only [distDC]
  infer_instance

lemma distDC_real_singleton_of_normFactor_pos {m n : ℕ}
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} {ℓ : ℕ} (hZ : 0 < normFactor C ℓ)
    (h : Fin m → ZMod 2) [Decidable (h ∈ dualCodeOfMatrix C)] :
    (distDC C ℓ).real {h} =
      (if h ∈ dualCodeOfMatrix C then (1 : ℝ) else 0) / normFactor C ℓ *
        (distD m ℓ).real {h} := by
  classical
  have hex : ∃ a ∈ (dualCodeOfMatrix C : Set (Fin m → ZMod 2)), a ∈ (distDPM m ℓ).support :=
    exists_dual_in_support_of_normFactor_pos hZ
  have hd_eq :
      distDCPM C ℓ = (distDPM m ℓ).filter (dualCodeOfMatrix C : Set (Fin m → ZMod 2)) hex := by
    dsimp only [distDCPM]
    split_ifs
    rfl
  have hsum_eq :
      (∑' a' : Fin m → ZMod 2,
        (dualCodeOfMatrix C : Set (Fin m → ZMod 2)).indicator (distDPM m ℓ) a').toReal =
      normFactor C ℓ := by
    have hmeas : MeasurableSet (dualCodeOfMatrix C : Set (Fin m → ZMod 2)) :=
      (Set.toFinite _).measurableSet
    have hm_eq := PMF.toMeasure_apply (distDPM m ℓ) hmeas
    rw [← distD_def] at hm_eq
    rw [← hm_eq, normFactor_def, measureReal_def]
  rw [distDC_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton h), hd_eq, PMF.filter_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, hsum_eq]
  by_cases hh : h ∈ dualCodeOfMatrix C
  · have hind :
        (dualCodeOfMatrix C : Set (Fin m → ZMod 2)).indicator (distDPM m ℓ) h =
          distDPM m ℓ h :=
      Set.indicator_of_mem hh _
    rw [hind, ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot, ← distD_real_singleton]
    ring
  · have hind :
        (dualCodeOfMatrix C : Set (Fin m → ZMod 2)).indicator (distDPM m ℓ) h = 0 :=
      Set.indicator_of_notMem hh _
    rw [hind, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hh]
    simp

/-- Point-mass formula for the conditional distribution `D_C` (`algo.tex:166`):
`D_C(h) = (1[h ∈ C⊥] / Z_C) * D(h)` for `m > 0` and even `ℓ`. -/
theorem distDC_real_singleton {m n : ℕ} (hm : 0 < m)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) {ℓ : ℕ} (hℓ : Even ℓ) (h : Fin m → ZMod 2)
    [Decidable (h ∈ dualCodeOfMatrix C)] :
    (distDC C ℓ).real {h} =
      (if h ∈ dualCodeOfMatrix C then (1 : ℝ) else 0) / normFactor C ℓ *
        (distD m ℓ).real {h} :=
  distDC_real_singleton_of_normFactor_pos (normFactor_pos hm C hℓ) h

lemma distDC_real_singleton_of_mem {m n : ℕ} (hm : 0 < m)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) {ℓ : ℕ} (hℓ : Even ℓ) {h : Fin m → ZMod 2}
    (hh : h ∈ dualCodeOfMatrix C) :
    (distDC C ℓ).real {h} = (normFactor C ℓ)⁻¹ * (distD m ℓ).real {h} := by
  classical
  rw [distDC_real_singleton hm C hℓ h, ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot, one_div]

lemma distDC_real_singleton_of_notMem {m n : ℕ} (hm : 0 < m)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) {ℓ : ℕ} (hℓ : Even ℓ) {h : Fin m → ZMod 2}
    (hh : h ∉ dualCodeOfMatrix C) :
    (distDC C ℓ).real {h} = 0 := by
  classical
  rw [distDC_real_singleton hm C hℓ h, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hh]
  simp

/-! ### Fourier coefficients and identities (`algo.tex:174-218`) -/

/-- The Fourier coefficient `E_{h ← μ}[(-1)^⟨h, w⟩]` (`algo.tex:161, 176`). -/
noncomputable def fourierCoeff {m : ℕ} (μ : Measure (Fin m → ZMod 2))
    (w : Fin m → ZMod 2) : ℝ :=
  ∫ h, (-1 : ℝ) ^ (bitInner h w).val ∂μ

lemma fourierCoeff_def {m : ℕ} (μ : Measure (Fin m → ZMod 2)) (w : Fin m → ZMod 2) :
    fourierCoeff μ w = ∫ h, (-1 : ℝ) ^ (bitInner h w).val ∂μ := by rfl

lemma fourierCoeff_eq_sum {m : ℕ} (μ : Measure (Fin m → ZMod 2)) [IsFiniteMeasure μ]
    (w : Fin m → ZMod 2) :
    fourierCoeff μ w =
      ∑ h : Fin m → ZMod 2, μ.real {h} * (-1 : ℝ) ^ (bitInner h w).val := by
  rw [fourierCoeff_def, integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

lemma fourierCoeff_eq_sum_pmf {m : ℕ} (p : PMF (Fin m → ZMod 2)) (w : Fin m → ZMod 2) :
    fourierCoeff p.toMeasure w =
      ∑ h : Fin m → ZMod 2, (p h).toReal * (-1 : ℝ) ^ (bitInner h w).val := by
  rw [fourierCoeff_def, PMF.integral_eq_sum]
  simp [smul_eq_mul]

@[simp]
lemma fourierCoeff_zero {m : ℕ} (μ : Measure (Fin m → ZMod 2)) [IsProbabilityMeasure μ] :
    fourierCoeff μ 0 = 1 := by
  simp [fourierCoeff_def]

lemma abs_fourierCoeff_le_one {m : ℕ} (μ : Measure (Fin m → ZMod 2))
    [IsProbabilityMeasure μ] (w : Fin m → ZMod 2) :
    |fourierCoeff μ w| ≤ 1 := by
  rw [fourierCoeff_def]
  calc |∫ h, (-1 : ℝ) ^ (bitInner h w).val ∂μ|
      ≤ ∫ h, |(-1 : ℝ) ^ (bitInner h w).val| ∂μ := abs_integral_le_integral_abs
    _ = ∫ _ : Fin m → ZMod 2, (1 : ℝ) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ negOnePow_bit_abs _)
    _ = 1 := by simp

private lemma sum_negOnePow_bit_eq {m : ℕ} (w : Fin m → ZMod 2) :
    ∑ i : Fin m, (-1 : ℝ) ^ (w i).val = (m : ℝ) - 2 * (hammingNorm w : ℝ) := by
  classical
  have hterm : ∀ i : Fin m,
      (-1 : ℝ) ^ (w i).val = 1 - 2 * (if w i ≠ 0 then (1 : ℝ) else 0) := by
    intro i
    rcases zMod_two_eq_zero_or_one (w i) with h | h <;> simp [h]; norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hwt : ∑ i : Fin m, (if w i ≠ 0 then (1 : ℝ) else 0) = (hammingNorm w : ℝ) := by
    rw [← Finset.sum_filter (p := fun i : Fin m ↦ w i ≠ 0), Finset.sum_const, nsmul_eq_mul,
      mul_one, hammingNorm]
  rw [hwt]

/-- `eq:val_fourier` (`algo.tex:213`): for `m > 0`,
`D̂(w) = (1 - 2 * wt(w) / m)^ℓ`. -/
theorem fourierCoeff_distD {m ℓ : ℕ} (hm : 0 < m) (w : Fin m → ZMod 2) :
    fourierCoeff (distD m ℓ) w = (1 - 2 * (hammingNorm w : ℝ) / (m : ℝ)) ^ ℓ := by
  let g : (Fin ℓ → Fin m) → (Fin m → ZMod 2) := fun idx ↦ ∑ j : Fin ℓ, unitVec (idx j)
  have hmeas_g : Measurable g := measurable_of_countable _
  have hD_map : distD m ℓ = (uniformFinFunPMF m ℓ hm).toMeasure.map g := by
    rw [distD_def, distDPM_def_of_pos hm,
      (PMF.toMeasure_map g (uniformFinFunPMF m ℓ hm) hmeas_g).symm]
  rw [fourierCoeff_def, hD_map,
    integral_map hmeas_g.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    PMF.integral_eq_sum]
  have hcard : ∀ idx : Fin ℓ → Fin m,
      (uniformFinFunPMF m ℓ hm idx).toReal = ((m : ℝ)⁻¹) ^ ℓ := by
    intro idx
    rw [uniformFinFunPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      inv_pow]
  have hprod : ∀ idx : Fin ℓ → Fin m,
      (-1 : ℝ) ^ (bitInner (g idx) w).val = ∏ j : Fin ℓ, (-1 : ℝ) ^ (w (idx j)).val := by
    intro idx
    have hlin : bitInner (g idx) w = ∑ j : Fin ℓ, w (idx j) := by
      dsimp only [g]
      rw [bitInner_def, dotProduct]
      simp only [Finset.sum_apply]
      calc ∑ i : Fin m, (∑ j : Fin ℓ, unitVec (idx j) i) * w i
          = ∑ j : Fin ℓ, ∑ i : Fin m, unitVec (idx j) i * w i := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ = ∑ j : Fin ℓ, bitInner (unitVec (idx j)) w := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [bitInner_def, dotProduct]
        _ = ∑ j : Fin ℓ, w (idx j) := by
            refine Finset.sum_congr rfl fun j _ ↦ bitInner_unitVec_left (idx j) w
    rw [hlin, negOnePow_bit_sum]
  simp_rw [smul_eq_mul, hcard, hprod, ← Finset.mul_sum]
  have hswap :
      ∑ idx : Fin ℓ → Fin m, ∏ j : Fin ℓ, (-1 : ℝ) ^ (w (idx j)).val =
        ∏ _j : Fin ℓ, ∑ i : Fin m, (-1 : ℝ) ^ (w i).val :=
    (Fintype.prod_sum (fun (_j : Fin ℓ) (i : Fin m) ↦ (-1 : ℝ) ^ (w i).val)).symm
  rw [hswap, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow,
    sum_negOnePow_bit_eq]
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  congr 1
  field_simp [hm0]

lemma fourierCoeff_distD_nonneg {m ℓ : ℕ} (hm : 0 < m) (hℓ : Even ℓ)
    (w : Fin m → ZMod 2) :
    0 ≤ fourierCoeff (distD m ℓ) w := by
  rw [fourierCoeff_distD hm w]
  exact Even.pow_nonneg hℓ _

private lemma filter_codeOfMatrix_eq_image {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) [DecidablePred (· ∈ codeOfMatrix C)] :
    Finset.univ.filter (· ∈ codeOfMatrix C) = Finset.image C.mulVecLin Finset.univ := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_codeOfMatrix_iff,
    Finset.mem_image, Matrix.mulVecLin_apply]

/-- Dual indicator identity over message space `𝔽₂^n` (`algo.tex:191`), without requiring `C`
to have full rank. -/
theorem dualCode_indicator_eq_sum_mulVec {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) (h : Fin m → ZMod 2)
    [Decidable (h ∈ dualCodeOfMatrix C)] :
    (if h ∈ dualCodeOfMatrix C then (1 : ℝ) else 0) =
      (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val := by
  by_cases hh : h ∈ dualCodeOfMatrix C
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot]
    have hterm : ∀ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val = 1 := by
      intro x
      have hx : C *ᵥ x ∈ codeOfMatrix C := (mem_codeOfMatrix_iff C _).mpr ⟨x, rfl⟩
      rw [(mem_dualCodeOfMatrix_iff C h).mp hh _ hx, negOnePow_bit_zero]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hh]
    rw [mem_dualCodeOfMatrix_iff] at hh
    push Not at hh
    obtain ⟨v', hv'C, hv'ne⟩ := hh
    obtain ⟨x', rfl⟩ := (mem_codeOfMatrix_iff C v').mp hv'C
    have hx'1 : bitInner h (C *ᵥ x') = 1 :=
      (zMod_two_eq_zero_or_one _).resolve_left hv'ne
    have hbij :
        ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val =
          ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ (x + x'))).val :=
      (Equiv.sum_comp (Equiv.addRight x')
        (fun y : Fin n → ZMod 2 ↦ (-1 : ℝ) ^ (bitInner h (C *ᵥ y)).val)).symm
    have hneg :
        ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ (x + x'))).val =
          -∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mulVec_add, bitInner_add_right, negOnePow_bit_add, hx'1, negOnePow_bit_one, mul_neg_one]
    have hsum0 : ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val = 0 := by
      linarith [hbij, hneg]
    rw [hsum0, mul_zero]

/-- Dual indicator identity over the code `codeOfMatrix C` (`algo.tex:191`) when `C` has full
column rank. -/
theorem dualCode_indicator_eq_sum_codeword {m n : ℕ}
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C) (h : Fin m → ZMod 2)
    [Decidable (h ∈ dualCodeOfMatrix C)] [DecidablePred (· ∈ codeOfMatrix C)] :
    (if h ∈ dualCodeOfMatrix C then (1 : ℝ) else 0) =
      (2 : ℝ)⁻¹ ^ n *
        ∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), (-1 : ℝ) ^ (bitInner h v).val := by
  rw [filter_codeOfMatrix_eq_image C,
    Finset.sum_image (fun x _ y _ hxy ↦ (isFullRank_def C).mp hFR hxy)]
  exact dualCode_indicator_eq_sum_mulVec C h

/-- `eq:norm_factor` (`algo.tex:201`) in message-space form, without requiring `IsFullRank`. -/
theorem normFactor_eq_sum_fourierCoeff_mulVec {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) (ℓ : ℕ) :
    normFactor C ℓ = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ x) := by
  classical
  rw [normFactor_eq_sum_ite]
  simp_rw [dualCode_indicator_eq_sum_mulVec C]
  calc ∑ h : Fin m → ZMod 2,
        (distD m ℓ).real {h} *
          ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val)
      = (2 : ℝ)⁻¹ ^ n * ∑ h : Fin m → ZMod 2, ∑ x : Fin n → ZMod 2,
          (distD m ℓ).real {h} * (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [← mul_assoc]
        conv_lhs => rw [mul_comm ((distD m ℓ).real {h}) ((2 : ℝ)⁻¹ ^ n), mul_assoc,
          Finset.mul_sum]
    _ = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (C *ᵥ x) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [fourierCoeff_eq_sum]

/-- `eq:norm_factor` (`algo.tex:201`): `Z_C = 2^{-n} ∑_{v ∈ C} D̂(v)`. -/
theorem normFactor_eq_sum_fourierCoeff {m n : ℕ}
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C) (ℓ : ℕ)
    [DecidablePred (· ∈ codeOfMatrix C)] :
    normFactor C ℓ =
      (2 : ℝ)⁻¹ ^ n *
        ∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), fourierCoeff (distD m ℓ) v := by
  rw [filter_codeOfMatrix_eq_image C,
    Finset.sum_image (fun x _ y _ hxy ↦ (isFullRank_def C).mp hFR hxy)]
  exact normFactor_eq_sum_fourierCoeff_mulVec C ℓ

/-- Positivity / lower bound for the sum of `D`'s Fourier coefficients over `codeOfMatrix C`:
for `m > 0` and even `ℓ`, `1 ≤ ∑_{v ∈ C} D̂(v)`. -/
theorem one_le_sum_fourierCoeff_distD {m n : ℕ} (hm : 0 < m)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) {ℓ : ℕ} (hℓ : Even ℓ)
    [DecidablePred (· ∈ codeOfMatrix C)] :
    1 ≤ ∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), fourierCoeff (distD m ℓ) v := by
  have h0_mem : (0 : Fin m → ZMod 2) ∈ Finset.univ.filter (· ∈ codeOfMatrix C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (codeOfMatrix C).zero_mem⟩
  have hle := Finset.single_le_sum
    (f := fun v ↦ fourierCoeff (distD m ℓ) v)
    (fun v _ ↦ fourierCoeff_distD_nonneg hm hℓ v) h0_mem
  simpa using hle

/-- Strict positivity `0 < ∑_{v ∈ C} D̂(v)` for `m > 0` and even `ℓ`. -/
theorem sum_fourierCoeff_distD_pos {m n : ℕ} (hm : 0 < m)
    (C : Matrix (Fin m) (Fin n) (ZMod 2)) {ℓ : ℕ} (hℓ : Even ℓ)
    [DecidablePred (· ∈ codeOfMatrix C)] :
    0 < ∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), fourierCoeff (distD m ℓ) v :=
  lt_of_lt_of_le zero_lt_one (one_le_sum_fourierCoeff_distD hm C hℓ)

/-- `eq:fourier_expand` (`algo.tex:186-187`) in message-space form when `Z_C > 0`. -/
theorem fourierCoeff_distDC_eq_mulVec_of_normFactor_pos {m n : ℕ}
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} {ℓ : ℕ} (hZ : 0 < normFactor C ℓ)
    (w : Fin m → ZMod 2) :
    fourierCoeff (distDC C ℓ) w =
      (normFactor C ℓ * (2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → ZMod 2, fourierCoeff (distD m ℓ) (w + C *ᵥ x) := by
  classical
  rw [fourierCoeff_eq_sum]
  simp_rw [distDC_real_singleton_of_normFactor_pos hZ, dualCode_indicator_eq_sum_mulVec C]
  have hterm : ∀ h : Fin m → ZMod 2,
      ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val) /
          normFactor C ℓ *
        (distD m ℓ).real {h} * (-1 : ℝ) ^ (bitInner h w).val =
      (normFactor C ℓ * (2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → ZMod 2,
          (distD m ℓ).real {h} * (-1 : ℝ) ^ (bitInner h (w + C *ᵥ x)).val := by
    intro h
    have hcoeff :
        ((2 : ℝ)⁻¹ ^ n) / normFactor C ℓ = (normFactor C ℓ * (2 : ℝ) ^ n)⁻¹ := by
      rw [inv_pow, div_eq_mul_inv, mul_inv, mul_comm]
    calc ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val) /
          normFactor C ℓ * (distD m ℓ).real {h} * (-1 : ℝ) ^ (bitInner h w).val
        = ((2 : ℝ)⁻¹ ^ n / normFactor C ℓ) *
            ∑ x : Fin n → ZMod 2,
              (distD m ℓ).real {h} *
                ((-1 : ℝ) ^ (bitInner h w).val * (-1 : ℝ) ^ (bitInner h (C *ᵥ x)).val) := by
          have hfact : ∀ S : ℝ, ((2 : ℝ)⁻¹ ^ n * S) / normFactor C ℓ *
                (distD m ℓ).real {h} * (-1 : ℝ) ^ (bitInner h w).val =
              (((2 : ℝ)⁻¹ ^ n / normFactor C ℓ) * (distD m ℓ).real {h} *
                (-1 : ℝ) ^ (bitInner h w).val) * S := fun S ↦ by ring
          rw [hfact, Finset.mul_sum]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
      _ = (normFactor C ℓ * (2 : ℝ) ^ n)⁻¹ *
            ∑ x : Fin n → ZMod 2,
              (distD m ℓ).real {h} * (-1 : ℝ) ^ (bitInner h (w + C *ᵥ x)).val := by
          rw [hcoeff]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [bitInner_add_right, negOnePow_bit_add]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fourierCoeff_eq_sum]

/-- `eq:fourier_expand` (`algo.tex:187`):
`D̂_C(w) = (Z_C · 2^n)⁻¹ ∑_{v ∈ C} D̂(w + v)`. -/
theorem fourierCoeff_distDC_eq {m n : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C) {ℓ : ℕ} (hℓ : Even ℓ)
    (w : Fin m → ZMod 2) [DecidablePred (· ∈ codeOfMatrix C)] :
    fourierCoeff (distDC C ℓ) w =
      (normFactor C ℓ * (2 : ℝ) ^ n)⁻¹ *
        ∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), fourierCoeff (distD m ℓ) (w + v) := by
  rw [filter_codeOfMatrix_eq_image C,
    Finset.sum_image (fun x _ y _ hxy ↦ (isFullRank_def C).mp hFR hxy)]
  exact fourierCoeff_distDC_eq_mulVec_of_normFactor_pos (normFactor_pos hm C hℓ) w

/-- `eq:hat_DC` (`algo.tex:206`):
`D̂_C(w) = (∑_{v ∈ C} D̂(v + w)) / (∑_{v ∈ C} D̂(v))`. -/
theorem fourierCoeff_distDC_eq_div {m n : ℕ} (hm : 0 < m)
    {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C) {ℓ : ℕ} (hℓ : Even ℓ)
    (w : Fin m → ZMod 2) [DecidablePred (· ∈ codeOfMatrix C)] :
    fourierCoeff (distDC C ℓ) w =
      (∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), fourierCoeff (distD m ℓ) (v + w)) /
        (∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), fourierCoeff (distD m ℓ) v) := by
  rw [fourierCoeff_distDC_eq hm hFR hℓ w]
  have hZ : normFactor C ℓ * (2 : ℝ) ^ n =
      ∑ v ∈ Finset.univ.filter (· ∈ codeOfMatrix C), fourierCoeff (distD m ℓ) v := by
    rw [normFactor_eq_sum_fourierCoeff hFR ℓ, inv_pow]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2]
  rw [hZ, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [add_comm]

/-! ### Decision and search algorithms (`algo.tex:120-157, 463-498`) -/

/-- Online decision evaluator (`alg:decideNCP`, `algo.tex:149`): returns `true` (`YES`) iff
`∑_k (-1)^⟨h_k, w⟩ > t · N`. -/
noncomputable def decideEval {m : ℕ} (N : ℕ) (t : ℝ)
    (H : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) : Bool := by
  classical
  exact decide (t * (N : ℝ) < ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w).val)

@[simp]
lemma decideEval_eq_true_iff {m : ℕ} (N : ℕ) (t : ℝ)
    (H : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) :
    decideEval N t H w = true ↔ t * (N : ℝ) < ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w).val := by
  classical
  dsimp only [decideEval]
  simp

lemma decideEval_eq_false_iff {m : ℕ} (N : ℕ) (t : ℝ)
    (H : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) :
    decideEval N t H w = false ↔ ∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w).val ≤ t * (N : ℝ) := by
  rw [Bool.eq_false_iff, ne_eq, decideEval_eq_true_iff, not_lt]

/-- Online error-vector estimator (`alg:searchNCP`, `algo.tex:484-494`):
sets `ê_i = 0` if `∑_k (-1)^⟨h_k, w^{(i)}⟩ < ∑_k (-1)^⟨h_k, w⟩`, and `ê_i = 1` otherwise. -/
noncomputable def searchErrorEst {m : ℕ} (N : ℕ)
    (H : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) : Fin m → ZMod 2 := by
  classical
  exact fun i ↦
    if (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) (flipBit w i)).val) <
        (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w).val) then 0 else 1

lemma searchErrorEst_apply_of_lt {m : ℕ} {N : ℕ}
    {H : Fin N → Fin m → ZMod 2} {w : Fin m → ZMod 2} {i : Fin m}
    (hlt : (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) (flipBit w i)).val) <
        (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w).val)) :
    searchErrorEst N H w i = 0 := by
  classical
  dsimp only [searchErrorEst]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot

lemma searchErrorEst_apply_of_le {m : ℕ} {N : ℕ}
    {H : Fin N → Fin m → ZMod 2} {w : Fin m → ZMod 2} {i : Fin m}
    (hle : (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w).val) ≤
        (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) (flipBit w i)).val)) :
    searchErrorEst N H w i = 1 := by
  classical
  dsimp only [searchErrorEst]
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hle (not_le_of_gt hlt)

lemma searchErrorEst_eq_zero_iff {m : ℕ} (N : ℕ)
    (H : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) (i : Fin m) :
    searchErrorEst N H w i = 0 ↔
      (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) (flipBit w i)).val) <
        (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w).val) := by
  constructor
  · intro h0
    by_contra hnot
    have h1 := searchErrorEst_apply_of_le (le_of_not_gt hnot)
    rw [h0] at h1
    exact absurd h1 (by decide)
  · exact searchErrorEst_apply_of_lt

lemma searchErrorEst_eq_one_iff {m : ℕ} (N : ℕ)
    (H : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) (i : Fin m) :
    searchErrorEst N H w i = 1 ↔
      (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) w).val) ≤
        (∑ k : Fin N, (-1 : ℝ) ^ (bitInner (H k) (flipBit w i)).val) := by
  constructor
  · intro h1
    by_contra hnot
    have h0 := searchErrorEst_apply_of_lt (lt_of_not_ge hnot)
    rw [h1] at h0
    exact absurd h0 (by decide)
  · exact searchErrorEst_apply_of_le

/-- Online message recovery step (`alg:searchNCP`, `algo.tex:495-496`): solves `C *ᵥ x̂ + ê = w`
(equivalently `C *ᵥ x̂ = w + ê`) for `x̂`, returning `0` if inconsistent. -/
noncomputable def searchSolve {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2))
    (N : ℕ) (H : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) : Fin n → ZMod 2 := by
  classical
  exact
    if h : ∃ x : Fin n → ZMod 2, C *ᵥ x = w + searchErrorEst N H w then
      Classical.choose h
    else
      0

lemma searchSolve_mulVec_eq {m n : ℕ} {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    {N : ℕ} {H : Fin N → Fin m → ZMod 2} {w : Fin m → ZMod 2}
    (hex : ∃ x : Fin n → ZMod 2, C *ᵥ x = w + searchErrorEst N H w) :
    C *ᵥ searchSolve C N H w = w + searchErrorEst N H w := by
  classical
  dsimp only [searchSolve]
  split_ifs
  exact Classical.choose_spec hex

lemma searchSolve_eq_zero_of_not_exists {m n : ℕ} {C : Matrix (Fin m) (Fin n) (ZMod 2)}
    {N : ℕ} {H : Fin N → Fin m → ZMod 2} {w : Fin m → ZMod 2}
    (hno : ¬ ∃ x : Fin n → ZMod 2, C *ᵥ x = w + searchErrorEst N H w) :
    searchSolve C N H w = 0 := by
  classical
  dsimp only [searchSolve]
  split_ifs
  rfl

/-- Correctness of linear-system recovery (`alg:searchNCP`, `algo.tex:495`): if `C` is full rank,
`searchErrorEst N H w = e`, and `C *ᵥ x + e = w`, then `searchSolve C N H w = x`. -/
theorem searchSolve_spec {m n : ℕ} {C : Matrix (Fin m) (Fin n) (ZMod 2)} (hFR : IsFullRank C)
    {N : ℕ} {H : Fin N → Fin m → ZMod 2} {w e : Fin m → ZMod 2} {x : Fin n → ZMod 2}
    (he : searchErrorEst N H w = e) (hw : C *ᵥ x + e = w) :
    searchSolve C N H w = x := by
  have hsol : C *ᵥ x = w + searchErrorEst N H w := by
    rw [he]
    have hee : e + e = 0 := by
      ext i
      exact CharTwo.add_self_eq_zero (e i)
    calc C *ᵥ x = (C *ᵥ x + e) + e := by rw [add_assoc, hee, add_zero]
      _ = w + e := by rw [hw]
  exact (isFullRank_def C).mp hFR ((searchSolve_mulVec_eq ⟨x, hsol⟩).trans hsol.symm)

/-- Decision preprocessing algorithm (`alg:decideNCP`) packaged as a `PreprocessingAlgo`. -/
noncomputable def decideAlgo {m n : ℕ} (N : ℕ) (t : ℝ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    PreprocessingAlgo m n (Fin N → Fin m → ZMod 2) Bool where
  advice := H
  eval := fun h w ↦ decideEval N t h w
  adviceBits := adviceBits
  timeSteps := timeSteps

lemma decideAlgo_def {m n : ℕ} (N : ℕ) (t : ℝ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    decideAlgo N t H adviceBits timeSteps =
      { advice := H
        eval := fun h w ↦ decideEval N t h w
        adviceBits := adviceBits
        timeSteps := timeSteps } := by rfl

@[simp]
lemma decideAlgo_advice {m n : ℕ} (N : ℕ) (t : ℝ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    (decideAlgo N t H adviceBits timeSteps).advice = H := by rfl

@[simp]
lemma decideAlgo_eval {m n : ℕ} (N : ℕ) (t : ℝ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) (h : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) :
    (decideAlgo N t H adviceBits timeSteps).eval h w = decideEval N t h w := by rfl

@[simp]
lemma decideAlgo_adviceBits {m n : ℕ} (N : ℕ) (t : ℝ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    (decideAlgo N t H adviceBits timeSteps).adviceBits = adviceBits := by rfl

@[simp]
lemma decideAlgo_timeSteps {m n : ℕ} (N : ℕ) (t : ℝ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    (decideAlgo N t H adviceBits timeSteps).timeSteps = timeSteps := by rfl

/-- Search preprocessing algorithm (`alg:searchNCP`) for generator matrix `C` packaged as a
`PreprocessingAlgo`. -/
noncomputable def searchAlgo {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    PreprocessingAlgo m n (Fin N → Fin m → ZMod 2) (Fin n → ZMod 2) where
  advice := H
  eval := fun h w ↦ searchSolve C N h w
  adviceBits := adviceBits
  timeSteps := timeSteps

lemma searchAlgo_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    searchAlgo C N H adviceBits timeSteps =
      { advice := H
        eval := fun h w ↦ searchSolve C N h w
        adviceBits := adviceBits
        timeSteps := timeSteps } := by rfl

@[simp]
lemma searchAlgo_advice {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    (searchAlgo C N H adviceBits timeSteps).advice = H := by rfl

@[simp]
lemma searchAlgo_eval {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) (h : Fin N → Fin m → ZMod 2) (w : Fin m → ZMod 2) :
    (searchAlgo C N H adviceBits timeSteps).eval h w = searchSolve C N h w := by rfl

@[simp]
lemma searchAlgo_adviceBits {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    (searchAlgo C N H adviceBits timeSteps).adviceBits = adviceBits := by rfl

@[simp]
lemma searchAlgo_timeSteps {m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ)
    (H : Matrix (Fin m) (Fin n) (ZMod 2) → Fin N → Fin m → ZMod 2)
    (adviceBits timeSteps : ℕ) :
    (searchAlgo C N H adviceBits timeSteps).timeSteps = timeSteps := by rfl

end Papers.arxiv_2510_14347
