module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2501_10025.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card

/-!
# Star-Shaped Zero-Lower-Bound Density Class and Local Entropy Lower Bound

Constructs the fixed sample-size-independent star-shaped density class `zeroLowerStarClass` on the
compact unit interval `Set.Icc (0 : ℝ) 1` equipped with `unitIntervalProbMeasure`, verifies all
standing and structural hypotheses of Proposition `Extending results to zero lower bound`
(`main.tex:605-607`) and Condition 1 (`Condition: L_2 and TV`, `main.tex:128-134`) of
`arXiv:2501.10025v1`, proves that `constOneDensity ∈ zeroLowerStarClass` is not a star center, and
establishes the dyadic local packing lower bound `(s * log 2) / (2 * N_s) ≤ min (tauStar^2) (d^2)`.
-/

public section

namespace Papers.arxiv_2501_10025

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Base Densities and Disjoint Dyadic Spike Family on `[0, 1]` -/

lemma integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g) (B : ℝ) (hb : ∀ ω, |g ω| ≤ B) :
    Integrable g P := by
  exact Integrable.of_bound hg.aestronglyMeasurable B
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hb ω))

lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) P) :
    (∫ ω, (∑ i ∈ s, g i ω) ∂P) = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a t))
      (integrable_finset_sum_real t g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

lemma integral_le_add_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g₁ g₂ : Ω → ℝ} (hf : Integrable f P) (hg₁ : Integrable g₁ P) (hg₂ : Integrable g₂ P)
    (hpt : ∀ ω, f ω ≤ g₁ ω + g₂ ω) :
    (∫ ω, f ω ∂P) ≤ (∫ ω, g₁ ω ∂P) + ∫ ω, g₂ ω ∂P := by
  exact (integral_mono (g := fun ω ↦ g₁ ω + g₂ ω) hf (hg₁.add hg₂) hpt).trans_eq
    (integral_add hg₁ hg₂)

lemma integrable_indicator_unitInterval {A : Set ℝ} (hA : MeasurableSet A) (c : ℝ) :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ A.indicator (fun _ ↦ c) (x : ℝ))
      unitIntervalProbMeasure := by
  refine integrable_of_bounded ((measurable_const.indicator hA).comp measurable_subtype_coe) |c|
    fun x ↦ ?_
  by_cases hx : (x : ℝ) ∈ A
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg c

lemma integral_indicator_unitInterval {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    (∫ x : Set.Icc (0 : ℝ) 1, A.indicator (fun _ ↦ c) (x : ℝ) ∂unitIntervalProbMeasure) =
      (volume A).toReal * c := by
  rw [integral_unitIntervalProbMeasure (measurable_const.indicator hA), setIntegral_indicator hA,
    Set.inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul]; rfl

private lemma integral_two_indicators_unitInterval (A B : Set ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ Set.Icc (0 : ℝ) 1) (hBsub : B ⊆ Set.Icc (0 : ℝ) 1) (a b : ℝ)
    {φ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hpt : ∀ x : Set.Icc (0 : ℝ) 1,
      φ x = A.indicator (fun _ ↦ a) (x : ℝ) + B.indicator (fun _ ↦ b) (x : ℝ)) :
    (∫ x, φ x ∂unitIntervalProbMeasure) = (volume A).toReal * a + (volume B).toReal * b := by
  rw [show φ = fun x : Set.Icc (0 : ℝ) 1 ↦
      A.indicator (fun _ ↦ a) (x : ℝ) + B.indicator (fun _ ↦ b) (x : ℝ) from funext hpt,
    integral_add (integrable_indicator_unitInterval hA a) (integrable_indicator_unitInterval hB b),
    integral_indicator_unitInterval hA hAsub a, integral_indicator_unitInterval hB hBsub b]

private lemma volume_toReal_Ioc {a b : ℝ} (hab : a ≤ b) :
    (volume (Set.Ioc a b)).toReal = b - a := by
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma volume_toReal_Icc {a b : ℝ} (hab : a ≤ b) :
    (volume (Set.Icc a b)).toReal = b - a := by
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Piecewise-constant star-center density on `[0, 1]`, equal to `2` on `[0, 1/2]` and `0` on
`(1/2, 1]`. -/
noncomputable def zeroCenterDensity (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  if (x : ℝ) ≤ 1 / 2 then 2 else 0

lemma zeroCenterDensity_def :
    zeroCenterDensity = fun x : Set.Icc (0 : ℝ) 1 ↦ if (x : ℝ) ≤ 1 / 2 then 2 else 0 := by rfl

@[simp]
theorem zeroCenterDensity_apply (x : Set.Icc (0 : ℝ) 1) :
    zeroCenterDensity x = if (x : ℝ) ≤ 1 / 2 then 2 else 0 := by rfl

theorem measurable_zeroCenterDensity : Measurable zeroCenterDensity := by
  exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
    measurable_const measurable_const

theorem zeroCenterDensity_mem_ambient :
    zeroCenterDensity ∈ ambientDensityClass unitIntervalProbMeasure 0 2 := by
  rw [mem_ambientDensityClass_iff]
  refine ⟨measurable_zeroCenterDensity, fun x ↦ by rw [zeroCenterDensity_apply]; split_ifs <;>
    norm_num, ?_⟩
  have heq : zeroCenterDensity = fun x : Set.Icc (0 : ℝ) 1 ↦
      (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (2 : ℝ)) (x : ℝ) := by
    ext x; simp only [zeroCenterDensity_apply, Set.indicator_apply, Set.mem_Icc, x.2.1, true_and]
  rw [heq, integral_indicator_unitInterval measurableSet_Icc
    (Set.Icc_subset_Icc_right (by norm_num)) 2, volume_toReal_Icc (by norm_num)]; ring

/-- Uniform strictly positive density equal to `1` everywhere on `[0, 1]`. -/
def constOneDensity : Set.Icc (0 : ℝ) 1 → ℝ := fun _ ↦ 1

lemma constOneDensity_def : constOneDensity = fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ) := by rfl

@[simp]
theorem constOneDensity_apply (x : Set.Icc (0 : ℝ) 1) : constOneDensity x = 1 := by rfl

theorem measurable_constOneDensity : Measurable constOneDensity := by exact measurable_const

theorem constOneDensity_mem_ambient_one_two :
    constOneDensity ∈ ambientDensityClass unitIntervalProbMeasure 1 2 := by
  rw [mem_ambientDensityClass_iff]
  exact ⟨measurable_constOneDensity, fun _ ↦ ⟨by norm_num, by norm_num⟩, by
    simp [constOneDensity_def, probReal_univ]⟩

theorem constOneDensity_mem_ambient :
    constOneDensity ∈ ambientDensityClass unitIntervalProbMeasure 0 2 := by
  rw [mem_ambientDensityClass_iff]
  exact ⟨measurable_constOneDensity, fun _ ↦ ⟨by norm_num, by norm_num⟩, by
    simp [constOneDensity_def, probReal_univ]⟩

theorem l2Norm_constOne_sub_zeroCenter :
    l2Norm unitIntervalProbMeasure (constOneDensity - zeroCenterDensity) = 1 := by
  rw [l2Norm_def]
  have hsq : (fun x : Set.Icc (0 : ℝ) 1 ↦ (constOneDensity x - zeroCenterDensity x) ^ 2) =
      fun _ ↦ (1 : ℝ) := by
    ext x; simp only [constOneDensity_apply, zeroCenterDensity_apply]; split_ifs <;> norm_num
  simp only [Pi.sub_apply]; rw [hsq]; simp [probReal_univ]

/-- Width `4^{-(s + 1)}` of each dyadic spike interval at scale `s`. -/
noncomputable def spikeWidth (s : ℕ) : ℝ := (1 / 4 : ℝ) ^ (s + 1)

lemma spikeWidth_def (s : ℕ) : spikeWidth s = (1 / 4 : ℝ) ^ (s + 1) := by rfl

theorem spikeWidth_pos (s : ℕ) : 0 < spikeWidth s := by rw [spikeWidth_def]; positivity

theorem spikeWidth_le_inv_sixteen {s : ℕ} (hs : 1 ≤ s) : spikeWidth s ≤ 1 / 16 := by
  rw [spikeWidth_def]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ s + 1)).trans_eq
    (by norm_num)

private lemma spikeWidth_le_quarter (s : ℕ) : spikeWidth s ≤ 1 / 4 := by
  rw [spikeWidth_def]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ s + 1)).trans_eq
    (by norm_num)

lemma two_pow_mul_spikeWidth (s : ℕ) :
    (2 : ℝ) ^ s * spikeWidth s = (1 / 2 : ℝ) ^ (s + 2) := by
  rw [spikeWidth_def, pow_succ (1 / 4 : ℝ) s, ← mul_assoc, ← mul_pow]; norm_num; ring

/-- Left endpoint of the `k`-th dyadic spike interval at scale `s`. -/
noncomputable def spikeLeft (s : ℕ) (k : Fin (2 ^ s)) : ℝ :=
  1 - (1 / 2 : ℝ) ^ (s + 1) + (k.1 : ℝ) * spikeWidth s

lemma spikeLeft_def (s : ℕ) (k : Fin (2 ^ s)) :
    spikeLeft s k = 1 - (1 / 2 : ℝ) ^ (s + 1) + (k.1 : ℝ) * spikeWidth s := by rfl

/-- Right endpoint of the `k`-th dyadic spike interval at scale `s`. -/
noncomputable def spikeRight (s : ℕ) (k : Fin (2 ^ s)) : ℝ :=
  1 - (1 / 2 : ℝ) ^ (s + 1) + ((k.1 + 1 : ℕ) : ℝ) * spikeWidth s

lemma spikeRight_def (s : ℕ) (k : Fin (2 ^ s)) :
    spikeRight s k = 1 - (1 / 2 : ℝ) ^ (s + 1) + ((k.1 + 1 : ℕ) : ℝ) * spikeWidth s := by rfl

/-- Half-open dyadic spike interval `(spikeLeft s k, spikeRight s k]`. -/
noncomputable def spikeInterval (s : ℕ) (k : Fin (2 ^ s)) : Set ℝ :=
  Set.Ioc (spikeLeft s k) (spikeRight s k)

lemma spikeInterval_def (s : ℕ) (k : Fin (2 ^ s)) :
    spikeInterval s k = Set.Ioc (spikeLeft s k) (spikeRight s k) := by rfl

/-- Classical decidability instance for membership in `spikeInterval s k`. -/
noncomputable scoped instance instDecidableMemSpikeInterval (s : ℕ) (k : Fin (2 ^ s)) (y : ℝ) :
    Decidable (y ∈ spikeInterval s k) :=
  Classical.propDecidable _

theorem measurableSet_spikeInterval (s : ℕ) (k : Fin (2 ^ s)) :
    MeasurableSet (spikeInterval s k) := by rw [spikeInterval_def]; exact measurableSet_Ioc

theorem spikeRight_sub_spikeLeft (s : ℕ) (k : Fin (2 ^ s)) :
    spikeRight s k - spikeLeft s k = spikeWidth s := by
  rw [spikeRight_def, spikeLeft_def]; push_cast; ring

theorem spikeLeft_lt_spikeRight (s : ℕ) (k : Fin (2 ^ s)) :
    spikeLeft s k < spikeRight s k := by linarith [spikeRight_sub_spikeLeft s k, spikeWidth_pos s]

lemma volume_toReal_spikeInterval (s : ℕ) (k : Fin (2 ^ s)) :
    (volume (spikeInterval s k)).toReal = spikeWidth s := by
  rw [spikeInterval_def, volume_toReal_Ioc (spikeLeft_lt_spikeRight s k).le,
    spikeRight_sub_spikeLeft]

private lemma spikeInterval_shell_bounds {s : ℕ} {k : Fin (2 ^ s)} {y : ℝ}
    (hy : y ∈ spikeInterval s k) :
    1 - (1 / 2 : ℝ) ^ (s + 1) < y ∧ y ≤ 1 - (1 / 2 : ℝ) ^ (s + 2) := by
  rw [spikeInterval_def, Set.mem_Ioc, spikeLeft_def, spikeRight_def] at hy
  have h0 : 0 ≤ (k.1 : ℝ) * spikeWidth s := mul_nonneg (Nat.cast_nonneg _) (spikeWidth_pos s).le
  have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.succ_le_of_lt k.2
  have hmul : ((k.1 + 1 : ℕ) : ℝ) * spikeWidth s ≤ (1 / 2 : ℝ) ^ (s + 2) :=
    (mul_le_mul_of_nonneg_right hk_le (spikeWidth_pos s).le).trans_eq (two_pow_mul_spikeWidth s)
  have hpow : (1 / 2 : ℝ) ^ (s + 1) = 2 * (1 / 2 : ℝ) ^ (s + 2) := by
    rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]; ring
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem spikeInterval_subset_Ioc {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 ^ s)) :
    spikeInterval s k ⊆ Set.Ioc (3 / 4 : ℝ) 1 := by
  intro y hy
  obtain ⟨hlo, hhi⟩ := spikeInterval_shell_bounds hy
  have hpow1 : (1 / 2 : ℝ) ^ (s + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow2 : 0 ≤ (1 / 2 : ℝ) ^ (s + 2) := by positivity
  exact ⟨by linarith, by linarith⟩

theorem spikeInterval_subset_Icc {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 ^ s)) :
    spikeInterval s k ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  exact ⟨by linarith [(spikeInterval_subset_Ioc hs k hy).1], (spikeInterval_subset_Ioc hs k hy).2⟩

theorem disjoint_spikeInterval {s₁ s₂ : ℕ} {k₁ : Fin (2 ^ s₁)} {k₂ : Fin (2 ^ s₂)}
    (hne : (⟨s₁, k₁⟩ : Σ s : ℕ, Fin (2 ^ s)) ≠ ⟨s₂, k₂⟩) :
    Disjoint (spikeInterval s₁ k₁) (spikeInterval s₂ k₂) := by
  rw [Set.disjoint_left]; intro y hy₁ hy₂
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by omega : s₁ + 2 ≤ s₂ + 1)
    linarith [(spikeInterval_shell_bounds hy₁).2, (spikeInterval_shell_bounds hy₂).1]
  · have hkne : k₁ ≠ k₂ := fun hk ↦ hne (by subst hk; rfl)
    rw [spikeInterval_def, Set.mem_Ioc] at hy₁ hy₂
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hklt | hkgt
    · have hle : ((k₁.1 + 1 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast hklt
      rw [spikeRight_def] at hy₁; rw [spikeLeft_def] at hy₂
      nlinarith [spikeWidth_pos s₁, hy₁.2, hy₂.1]
    · have hle : ((k₂.1 + 1 : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast hkgt
      rw [spikeRight_def] at hy₂; rw [spikeLeft_def] at hy₁
      nlinarith [spikeWidth_pos s₁, hy₂.2, hy₁.1]
  · have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by omega : s₂ + 2 ≤ s₁ + 1)
    linarith [(spikeInterval_shell_bounds hy₁).1, (spikeInterval_shell_bounds hy₂).2]

/-- Perturbed spike density `(1 - 2 w_s) f_0 + 2 · 1_{I_{s, k}}` on `[0, 1]`. -/
noncomputable def spikeDensity (s : ℕ) (k : Fin (2 ^ s)) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  (1 - 2 * spikeWidth s) * zeroCenterDensity x + if (x : ℝ) ∈ spikeInterval s k then 2 else 0

lemma spikeDensity_def (s : ℕ) (k : Fin (2 ^ s)) :
    spikeDensity s k = fun x : Set.Icc (0 : ℝ) 1 ↦
      (1 - 2 * spikeWidth s) * zeroCenterDensity x +
        if (x : ℝ) ∈ spikeInterval s k then 2 else 0 := by rfl

@[simp]
theorem spikeDensity_apply (s : ℕ) (k : Fin (2 ^ s)) (x : Set.Icc (0 : ℝ) 1) :
    spikeDensity s k x =
      (1 - 2 * spikeWidth s) * zeroCenterDensity x +
        if (x : ℝ) ∈ spikeInterval s k then 2 else 0 := by rfl

private lemma not_mem_spikeInterval_of_le_half {s : ℕ} {k : Fin (2 ^ s)} {y : ℝ}
    (hy : y ≤ 1 / 2) : y ∉ spikeInterval s k := fun hmem ↦ by
  have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (by omega : 1 ≤ s + 1)
  linarith [(spikeInterval_shell_bounds hmem).1]

theorem measurable_spikeDensity (s : ℕ) (k : Fin (2 ^ s)) :
    Measurable (spikeDensity s k) := by
  have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ if (x : ℝ) ∈ spikeInterval s k then (2 : ℝ) else 0) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ (spikeInterval s k).indicator (fun _ ↦ (2 : ℝ)) (x : ℝ) := by
    ext x; simp [Set.indicator_apply]
  rw [spikeDensity_def]
  exact (measurable_zeroCenterDensity.const_mul _).add (heq ▸
    ((measurable_const.indicator (measurableSet_spikeInterval s k)).comp measurable_subtype_coe))

theorem spikeDensity_mem_ambient {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 ^ s)) :
    spikeDensity s k ∈ ambientDensityClass unitIntervalProbMeasure 0 2 := by
  rw [mem_ambientDensityClass_iff]
  refine ⟨measurable_spikeDensity s k, fun x ↦ ?_, ?_⟩
  · rw [spikeDensity_apply, zeroCenterDensity_apply]
    by_cases hx : (x : ℝ) ≤ 1 / 2
    · simp only [hx, ↓reduceIte, not_mem_spikeInterval_of_le_half hx]
      exact ⟨by linarith [spikeWidth_le_quarter s], by linarith [spikeWidth_pos s]⟩
    · simp only [hx, ↓reduceIte, mul_zero, zero_add]; split_ifs <;> norm_num
  · rw [integral_two_indicators_unitInterval (Set.Icc 0 (1 / 2)) (spikeInterval s k)
        measurableSet_Icc (measurableSet_spikeInterval s k)
        (Set.Icc_subset_Icc_right (by norm_num)) (spikeInterval_subset_Icc hs k)
        ((1 - 2 * spikeWidth s) * 2) 2 (fun x ↦ by
          rw [spikeDensity_apply, zeroCenterDensity_apply]
          by_cases hx : (x : ℝ) ≤ 1 / 2
          · rw [Set.indicator_of_mem (s := Set.Icc 0 (1 / 2)) ⟨x.2.1, hx⟩,
              Set.indicator_of_notMem (not_mem_spikeInterval_of_le_half hx)]
            simp only [hx, ↓reduceIte, not_mem_spikeInterval_of_le_half hx]
          · rw [Set.indicator_of_notMem (s := Set.Icc 0 (1 / 2)) (fun h ↦ hx h.2),
              Set.indicator_apply]
            simp only [hx, ↓reduceIte]; split_ifs <;> ring),
      volume_toReal_Icc (by norm_num), volume_toReal_spikeInterval]; ring

theorem l2Norm_spikeDensity_sub_zeroCenter_sq {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 ^ s)) :
    l2Norm unitIntervalProbMeasure (spikeDensity s k - zeroCenterDensity) ^ 2 =
      8 * spikeWidth s ^ 2 + 4 * spikeWidth s := by
  rw [l2Norm_sq]; simp only [Pi.sub_apply]
  rw [integral_two_indicators_unitInterval (Set.Icc 0 (1 / 2)) (spikeInterval s k)
      measurableSet_Icc (measurableSet_spikeInterval s k)
      (Set.Icc_subset_Icc_right (by norm_num)) (spikeInterval_subset_Icc hs k)
      (16 * spikeWidth s ^ 2) 4 (fun x ↦ by
        rw [spikeDensity_apply, zeroCenterDensity_apply]
        by_cases hx : (x : ℝ) ≤ 1 / 2
        · rw [Set.indicator_of_mem (s := Set.Icc 0 (1 / 2)) ⟨x.2.1, hx⟩,
            Set.indicator_of_notMem (not_mem_spikeInterval_of_le_half hx)]
          simp only [hx, ↓reduceIte, not_mem_spikeInterval_of_le_half hx]; ring
        · rw [Set.indicator_of_notMem (s := Set.Icc 0 (1 / 2)) (fun h ↦ hx h.2),
            Set.indicator_apply]
          simp only [hx, ↓reduceIte]; split_ifs <;> ring),
    volume_toReal_Icc (by norm_num), volume_toReal_spikeInterval]; ring

theorem l2Norm_spikeDensity_sub_zeroCenter_sq_le {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 ^ s)) :
    l2Norm unitIntervalProbMeasure (spikeDensity s k - zeroCenterDensity) ^ 2 ≤
      (9 / 2 : ℝ) * spikeWidth s := by
  rw [l2Norm_spikeDensity_sub_zeroCenter_sq hs k]
  nlinarith [spikeWidth_pos s, spikeWidth_le_inv_sixteen hs]

theorem probTvDist_spikeDensity_zeroCenter {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 ^ s)) :
    probTvDist (densityMeasure unitIntervalProbMeasure (spikeDensity s k))
        (densityMeasure unitIntervalProbMeasure zeroCenterDensity) = 2 * spikeWidth s := by
  have hg := spikeDensity_mem_ambient hs k; have hf := zeroCenterDensity_mem_ambient
  rw [probTvDist_densityMeasure_eq hg.1 hf.1 (fun x ↦ (hg.2.1 x).1) (fun x ↦ (hf.2.1 x).1)
    (integrable_of_integral_eq_one hg.2.2) (integrable_of_integral_eq_one hf.2.2),
    integral_two_indicators_unitInterval (Set.Icc 0 (1 / 2)) (spikeInterval s k)
      measurableSet_Icc (measurableSet_spikeInterval s k)
      (Set.Icc_subset_Icc_right (by norm_num)) (spikeInterval_subset_Icc hs k)
      (4 * spikeWidth s) 2 (fun x ↦ by
        rw [spikeDensity_apply, zeroCenterDensity_apply]
        by_cases hx : (x : ℝ) ≤ 1 / 2
        · rw [Set.indicator_of_mem (s := Set.Icc 0 (1 / 2)) ⟨x.2.1, hx⟩,
            Set.indicator_of_notMem (not_mem_spikeInterval_of_le_half hx), add_zero]
          simp only [hx, ↓reduceIte, not_mem_spikeInterval_of_le_half hx, add_zero]
          rw [show (1 - 2 * spikeWidth s) * 2 - 2 = -(4 * spikeWidth s) by ring, abs_neg,
            abs_of_nonneg (by linarith [spikeWidth_pos s])]
        · rw [Set.indicator_of_notMem (s := Set.Icc 0 (1 / 2)) (fun h ↦ hx h.2),
            Set.indicator_apply, zero_add]
          simp only [hx, ↓reduceIte, mul_zero, zero_add]; split_ifs <;> norm_num),
    volume_toReal_Icc (by norm_num), volume_toReal_spikeInterval]; ring

theorem l2Norm_spikeDensity_sub_spikeDensity_sq {s : ℕ} (hs : 1 ≤ s)
    {k₁ k₂ : Fin (2 ^ s)} (hne : k₁ ≠ k₂) :
    l2Norm unitIntervalProbMeasure (spikeDensity s k₁ - spikeDensity s k₂) ^ 2 =
      8 * spikeWidth s := by
  have hdisj : Disjoint (spikeInterval s k₁) (spikeInterval s k₂) :=
    disjoint_spikeInterval fun h ↦ hne (eq_of_heq (Sigma.mk.inj h).2)
  rw [l2Norm_sq]; simp only [Pi.sub_apply]
  rw [integral_two_indicators_unitInterval (spikeInterval s k₁) (spikeInterval s k₂)
      (measurableSet_spikeInterval s k₁) (measurableSet_spikeInterval s k₂)
      (spikeInterval_subset_Icc hs k₁) (spikeInterval_subset_Icc hs k₂) 4 4 (fun x ↦ by
        rw [spikeDensity_apply, spikeDensity_apply]
        by_cases h1 : (x : ℝ) ∈ spikeInterval s k₁
        · have h2 : (x : ℝ) ∉ spikeInterval s k₂ := Set.disjoint_left.mp hdisj h1
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
          simp only [h1, h2, ↓reduceIte]; ring
        · rw [Set.indicator_of_notMem h1, Set.indicator_apply]
          simp only [h1, ↓reduceIte]; split_ifs <;> ring),
    volume_toReal_spikeInterval, volume_toReal_spikeInterval]; ring

/-! ### 2. Star-Shaped Density Class `zeroLowerStarClass` and Standing Hypotheses -/

/-- Star-shaped density class on `[0, 1]` formed by unioning `[f_0, 1]` with all dyadic spike
segments `[f_0, g_{s, k}]` (`s ≥ 1`, `k < 2^s`) around `zeroCenterDensity`. -/
noncomputable def zeroLowerStarClass : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
  {f | (∃ u ∈ Set.Icc (0 : ℝ) 1, f = (1 - u) • zeroCenterDensity + u • constOneDensity) ∨
    (∃ s : ℕ, 1 ≤ s ∧ ∃ k : Fin (2 ^ s), ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      f = (1 - θ) • zeroCenterDensity + θ • spikeDensity s k)}

lemma zeroLowerStarClass_def :
    zeroLowerStarClass =
      {f | (∃ u ∈ Set.Icc (0 : ℝ) 1, f = (1 - u) • zeroCenterDensity + u • constOneDensity) ∨
        (∃ s : ℕ, 1 ≤ s ∧ ∃ k : Fin (2 ^ s), ∃ θ ∈ Set.Icc (0 : ℝ) 1,
          f = (1 - θ) • zeroCenterDensity + θ • spikeDensity s k)} := by rfl

@[simp]
theorem mem_zeroLowerStarClass_iff {f : Set.Icc (0 : ℝ) 1 → ℝ} :
    f ∈ zeroLowerStarClass ↔
      (∃ u ∈ Set.Icc (0 : ℝ) 1, f = (1 - u) • zeroCenterDensity + u • constOneDensity) ∨
        (∃ s : ℕ, 1 ≤ s ∧ ∃ k : Fin (2 ^ s), ∃ θ ∈ Set.Icc (0 : ℝ) 1,
          f = (1 - θ) • zeroCenterDensity + θ • spikeDensity s k) := by rfl

private lemma convex_comb_mem_ambient {B : Type*} [MeasurableSpace B] {μ : Measure B}
    {α β : ℝ} {f g : B → ℝ} (hf : f ∈ ambientDensityClass μ α β)
    (hg : g ∈ ambientDensityClass μ α β) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • f + b • g ∈ ambientDensityClass μ α β := by
  rw [mem_ambientDensityClass_iff] at hf hg ⊢
  have hb_eq : b = 1 - a := by linarith
  refine ⟨(hf.1.const_mul a).add (hg.1.const_mul b), fun x ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb_eq]
    exact ⟨by nlinarith [(hf.2.1 x).1, (hg.2.1 x).1], by nlinarith [(hf.2.1 x).2, (hg.2.1 x).2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((integrable_of_integral_eq_one hf.2.2).const_mul a)
      ((integrable_of_integral_eq_one hg.2.2).const_mul b), integral_const_mul, integral_const_mul,
      hf.2.2, hg.2.2]; linarith

theorem zeroLowerStarClass_subset :
    zeroLowerStarClass ⊆ ambientDensityClass unitIntervalProbMeasure 0 2 := by
  rintro f (⟨u, hu, rfl⟩ | ⟨s, hs, k, θ, hθ, rfl⟩)
  · exact convex_comb_mem_ambient zeroCenterDensity_mem_ambient constOneDensity_mem_ambient
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  · exact convex_comb_mem_ambient zeroCenterDensity_mem_ambient (spikeDensity_mem_ambient hs k)
      (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)

theorem zeroCenterDensity_mem_zeroLowerStarClass : zeroCenterDensity ∈ zeroLowerStarClass := by
  exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by ext x; simp⟩

theorem constOneDensity_mem_zeroLowerStarClass : constOneDensity ∈ zeroLowerStarClass := by
  exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by ext x; simp⟩

theorem spikeDensity_mem_zeroLowerStarClass {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 ^ s)) :
    spikeDensity s k ∈ zeroLowerStarClass := by
  exact Or.inr ⟨s, hs, k, 1, ⟨zero_le_one, le_rfl⟩, by ext x; simp⟩

theorem starConvex_zeroLowerStarClass : StarConvex ℝ zeroCenterDensity zeroLowerStarClass := by
  rintro f (⟨u, hu, rfl⟩ | ⟨s, hs, k, θ, hθ, rfl⟩) a b ha hb hab
  · refine Or.inl ⟨b * u, ⟨mul_nonneg hb hu.1, by nlinarith [hu.2]⟩, ?_⟩
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [congrArg (· * zeroCenterDensity x) hab]
  · refine Or.inr ⟨s, hs, k, b * θ, ⟨mul_nonneg hb hθ.1, by nlinarith [hθ.2]⟩, ?_⟩
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [congrArg (· * zeroCenterDensity x) hab]

/-- Although `constOneDensity ∈ zeroLowerStarClass` is uniformly lower bounded by `1`, it is not a
star center of `zeroLowerStarClass`. -/
theorem not_starConvex_constOneDensity_zeroLowerStarClass :
    ¬ StarConvex ℝ constOneDensity zeroLowerStarClass := by
  intro hstar
  let k₀ : Fin (2 ^ 1) := 0
  have hmem := hstar (spikeDensity_mem_zeroLowerStarClass le_rfl k₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨5 / 8, by norm_num, by norm_num⟩
  let x₂ : Set.Icc (0 : ℝ) 1 := ⟨25 / 32, by norm_num, by norm_num⟩
  have hx₁_gt : ¬ ((x₁ : ℝ) ≤ 1 / 2) := by change ¬ ((5 / 8 : ℝ) ≤ 1 / 2); norm_num
  have hx₂_gt : ¬ ((x₂ : ℝ) ≤ 1 / 2) := by change ¬ ((25 / 32 : ℝ) ≤ 1 / 2); norm_num
  have hx₁_not : ∀ {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 ^ s)), (x₁ : ℝ) ∉ spikeInterval s k :=
    fun hs k h ↦ by
      have hlo := (spikeInterval_subset_Ioc hs k h).1
      change (3 / 4 : ℝ) < 5 / 8 at hlo; linarith
  have hx₂_mem : (x₂ : ℝ) ∈ spikeInterval 1 k₀ := by
    rw [spikeInterval_def, spikeLeft_def, spikeRight_def, spikeWidth_def, Set.mem_Ioc]
    change 1 - (1 / 2 : ℝ) ^ 2 + ((0 : ℕ) : ℝ) * (1 / 4) ^ 2 < 25 / 32 ∧
      (25 / 32 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 2 + ((0 + 1 : ℕ) : ℝ) * (1 / 4) ^ 2; norm_num
  have hval₁ : ((1 / 2 : ℝ) • constOneDensity + (1 / 2 : ℝ) • spikeDensity 1 k₀) x₁ = 1 / 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOneDensity_apply, spikeDensity_apply,
      zeroCenterDensity_apply, hx₁_gt, hx₁_not le_rfl k₀, ↓reduceIte]; ring
  have hval₂ : ((1 / 2 : ℝ) • constOneDensity + (1 / 2 : ℝ) • spikeDensity 1 k₀) x₂ = 3 / 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constOneDensity_apply, spikeDensity_apply,
      zeroCenterDensity_apply, hx₂_gt, hx₂_mem, ↓reduceIte]; ring
  rcases hmem with ⟨u, -, heq⟩ | ⟨s, hs, k, θ, -, heq⟩
  · have h1 := congrFun heq x₁; have h2 := congrFun heq x₂; rw [hval₁] at h1; rw [hval₂] at h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroCenterDensity_apply, hx₁_gt, hx₂_gt,
      ↓reduceIte, constOneDensity_apply] at h1 h2; linarith
  · have h1 := congrFun heq x₁; rw [hval₁] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroCenterDensity_apply,
      spikeDensity_apply, hx₁_gt, hx₁_not hs k, ↓reduceIte] at h1; linarith

theorem one_le_l2Diam_zeroLowerStarClass :
    1 ≤ l2Diam unitIntervalProbMeasure zeroLowerStarClass := by
  exact l2Norm_constOne_sub_zeroCenter.symm.trans_le (l2Norm_sub_le_l2Diam zeroLowerStarClass_subset
    constOneDensity_mem_zeroLowerStarClass zeroCenterDensity_mem_zeroLowerStarClass)

theorem l2Diam_zeroLowerStarClass_le_two :
    l2Diam unitIntervalProbMeasure zeroLowerStarClass ≤ 2 := by
  simpa using l2Diam_le_sub (by norm_num : (0 : ℝ) ≤ 2) zeroLowerStarClass_subset

theorem isConditionOptimal_zeroLowerStarClass_of_lt {N : ℕ} {ε c₀ k : ℝ}
    (hc₀ : 0 < c₀) (hk : 7 < k) (hε : ε < k / (N : ℝ)) :
    IsConditionOptimal unitIntervalProbMeasure zeroLowerStarClass N ε c₀ k := by
  rw [isConditionOptimal_iff]; exact ⟨hk, hc₀, fun hle ↦ (not_le_of_gt hε hle).elim⟩

/-- `zeroLowerStarClass` satisfies the optimality modulus condition uniformly across `ε ≤ 1 / 3`. -/
theorem isConditionOptimal_zeroLowerStarClass {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : ε ≤ 1 / 3) :
    IsConditionOptimal unitIntervalProbMeasure zeroLowerStarClass N ε (1 / 4) 8 := by
  rw [isConditionOptimal_iff]
  refine ⟨by norm_num, by norm_num, fun hεk ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hεk
  let ε' : ℝ := ε - 1 / (N : ℝ)
  have hNinv_le : 1 / (N : ℝ) ≤ ε / 8 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 8)]; linarith [(div_le_iff₀ hNpos).mp hεk]
  have hε'_lo : (7 / 8 : ℝ) * ε ≤ ε' := by dsimp [ε']; linarith
  have hε'_lt : ε' < 1 := by dsimp [ε']; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  let t : ℝ := ε' / (1 - ε')
  have ht_lo : (7 / 8 : ℝ) * ε ≤ t := by
    dsimp [t]; rw [le_div_iff₀ (sub_pos.mpr hε'_lt)]; nlinarith [hε0, hε'_lo]
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  have hbd := bddAbove_xiEpsilon_set zeroLowerStarClass_subset N ε
  by_cases ht_big : 1 / 8 ≤ t
  · let k₀ : Fin (2 ^ 1) := 0
    have htv : probTvDist (densityMeasure unitIntervalProbMeasure (spikeDensity 1 k₀))
        (densityMeasure unitIntervalProbMeasure zeroCenterDensity) ≤ t := by
      rw [probTvDist_spikeDensity_zeroCenter le_rfl k₀, spikeWidth_def]
      linarith [show 2 * (1 / 4 : ℝ) ^ 2 = 1 / 8 by norm_num]
    have hl2 : (1 / 4 : ℝ) * ε ≤
        l2Norm unitIntervalProbMeasure (spikeDensity 1 k₀ - zeroCenterDensity) ^ 2 := by
      rw [l2Norm_spikeDensity_sub_zeroCenter_sq le_rfl k₀, spikeWidth_def]
      linarith [show 8 * ((1 / 4 : ℝ) ^ 2) ^ 2 + 4 * (1 / 4 : ℝ) ^ 2 = 9 / 32 by norm_num]
    exact hl2.trans (le_csSup hbd ⟨spikeDensity 1 k₀, spikeDensity_mem_zeroLowerStarClass le_rfl k₀,
      zeroCenterDensity, zeroCenterDensity_mem_zeroLowerStarClass, htv, rfl⟩)
  · push Not at ht_big; classical
    have hex : ∃ m : ℕ, (1 / 4 : ℝ) ^ m ≤ t / 2 := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos ht_pos) (by norm_num : (1 / 4 : ℝ) < 1)
      exact ⟨m, hm.le⟩
    let m := Nat.find hex
    have hm_spec : (1 / 4 : ℝ) ^ m ≤ t / 2 := Nat.find_spec hex
    have hm_ge : 3 ≤ m := by
      by_contra hlt
      linarith [(show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num).trans_le
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : m ≤ 2))]
    let s : ℕ := m - 1
    have hs1 : 1 ≤ s := by omega
    have hgt : t / 2 < (1 / 4 : ℝ) ^ s := not_le.mp (Nat.find_min hex (by omega : s < m))
    let k₀ : Fin (2 ^ s) := ⟨0, Nat.two_pow_pos s⟩
    have htv : probTvDist (densityMeasure unitIntervalProbMeasure (spikeDensity s k₀))
        (densityMeasure unitIntervalProbMeasure zeroCenterDensity) ≤ t := by
      rw [probTvDist_spikeDensity_zeroCenter hs1 k₀, spikeWidth_def, show s + 1 = m by omega]
      linarith
    have hl2 : (1 / 4 : ℝ) * ε ≤
        l2Norm unitIntervalProbMeasure (spikeDensity s k₀ - zeroCenterDensity) ^ 2 := by
      rw [l2Norm_spikeDensity_sub_zeroCenter_sq hs1 k₀]
      have hw_gt : t / 8 < spikeWidth s := by rw [spikeWidth_def, pow_succ]; linarith
      have hsq : 0 ≤ 8 * spikeWidth s ^ 2 := by positivity
      linarith
    exact hl2.trans (le_csSup hbd ⟨spikeDensity s k₀, spikeDensity_mem_zeroLowerStarClass hs1 k₀,
      zeroCenterDensity, zeroCenterDensity_mem_zeroLowerStarClass, htv, rfl⟩)

/-! ### 3. Local Metric Entropy and Critical Radius `tauStar` Lower Bound -/

/-- Radius `√((9/2) w_s)` enclosing all scale-`s` dyadic spikes around `zeroCenterDensity`. -/
noncomputable def spikeScaleTau (s : ℕ) : ℝ := Real.sqrt ((9 / 2 : ℝ) * spikeWidth s)

lemma spikeScaleTau_def (s : ℕ) : spikeScaleTau s = Real.sqrt ((9 / 2 : ℝ) * spikeWidth s) := by rfl

theorem spikeScaleTau_pos (s : ℕ) : 0 < spikeScaleTau s := by
  rw [spikeScaleTau_def]; exact Real.sqrt_pos.mpr (by linarith [spikeWidth_pos s])

theorem spikeScaleTau_sq (s : ℕ) : spikeScaleTau s ^ 2 = (9 / 2 : ℝ) * spikeWidth s := by
  rw [spikeScaleTau_def]; exact Real.sq_sqrt (by linarith [spikeWidth_pos s])

theorem two_pow_le_localPackingNumber_zeroLowerStarClass {s : ℕ} (hs : 1 ≤ s)
    {c : ℝ} (hc : 1 ≤ c) :
    ((2 ^ s : ℕ) : ℕ∞) ≤
      localPackingNumber unitIntervalProbMeasure zeroLowerStarClass (spikeScaleTau s) c := by
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos hc
  have hτ_pos : 0 < spikeScaleTau s := spikeScaleTau_pos s
  let p : Fin (2 ^ s) → L2Member unitIntervalProbMeasure := fun k ↦
    toL2Member unitIntervalProbMeasure (spikeDensity s k)
      (memLp_two_of_mem_ambientDensityClass le_rfl (spikeDensity_mem_ambient hs k))
  have hp_mem : ∀ k : Fin (2 ^ s), p k ∈ toL2MemSet unitIntervalProbMeasure
      (zeroLowerStarClass ∩
        l2ClosedBall unitIntervalProbMeasure zeroCenterDensity (spikeScaleTau s)) := fun k ↦
    ⟨spikeDensity_mem_zeroLowerStarClass hs k, by
      rw [mem_l2ClosedBall_iff, toL2Member_toFun, spikeScaleTau_def]
      exact Real.le_sqrt_of_sq_le (l2Norm_spikeDensity_sub_zeroCenter_sq_le hs k)⟩
  have hp_inj : Function.Injective p := fun k₁ k₂ heq ↦ by
    by_contra hne
    have hdist : dist (p k₁) (p k₂) ^ 2 = 8 * spikeWidth s := by
      rw [dist_l2Member_eq, toL2Member_toFun, toL2Member_toFun,
        l2Norm_spikeDensity_sub_spikeDensity_sq hs hne]
    rw [heq, dist_self, zero_pow two_ne_zero] at hdist; linarith [spikeWidth_pos s]
  have hp_sep : Metric.IsSeparated (spikeScaleTau s / c).toNNReal (Set.range p) := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne_p
    have hne : k₁ ≠ k₂ := fun h ↦ hne_p (congrArg p h)
    rw [edist_dist, ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, NNReal.coe_mk, Real.coe_toNNReal _ (div_nonneg hτ_pos.le hc_pos.le)]
    have hsq_lt : (spikeScaleTau s / c) ^ 2 < dist (p k₁) (p k₂) ^ 2 :=
      calc
        (spikeScaleTau s / c) ^ 2 ≤ spikeScaleTau s ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hτ_pos.le hc_pos.le) (div_le_self hτ_pos.le hc) 2
        _ = (9 / 2 : ℝ) * spikeWidth s := spikeScaleTau_sq s
        _ < 8 * spikeWidth s := by linarith [spikeWidth_pos s]
        _ = dist (p k₁) (p k₂) ^ 2 := by
          rw [dist_l2Member_eq, toL2Member_toFun, toL2Member_toFun,
            l2Norm_spikeDensity_sub_spikeDensity_sq hs hne]
    by_contra! hle; exact hsq_lt.not_ge (pow_le_pow_left₀ dist_nonneg hle 2)
  rw [localPackingNumber_def]
  refine le_iSup₂_of_le zeroCenterDensity zeroCenterDensity_mem_zeroLowerStarClass ?_
  calc
    ((2 ^ s : ℕ) : ℕ∞) = (Set.univ : Set (Fin (2 ^ s))).encard := by simp
    _ = (Set.range p).encard := by rw [← Set.image_univ]; exact hp_inj.injOn.encard_image.symm
    _ ≤ _ :=
      Metric.IsSeparated.encard_le_packingNumber (by rintro _ ⟨k, rfl⟩; exact hp_mem k) hp_sep

theorem mul_log_two_le_localMetricEntropy_zeroLowerStarClass {s : ℕ} (hs : 1 ≤ s)
    {c : ℝ} (hc : 1 ≤ c) :
    (((s : ℝ) * Real.log 2 : ℝ) : EReal) ≤
      localMetricEntropy unitIntervalProbMeasure zeroLowerStarClass (spikeScaleTau s) c := by
  rw [localMetricEntropy_def]
  have hlog := monotone_enatLog (two_pow_le_localPackingNumber_zeroLowerStarClass hs hc)
  rwa [enatLog_coe_pos (Nat.two_pow_pos s), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog

/-- Sample size `N_s = ⌊(s log 2) / τ_s^2⌋` calibrated to scale `s`. -/
noncomputable def spikeSampleSize (s : ℕ) : ℕ :=
  Nat.floor ((s : ℝ) * Real.log 2 / spikeScaleTau s ^ 2)

lemma spikeSampleSize_def (s : ℕ) :
    spikeSampleSize s = Nat.floor ((s : ℝ) * Real.log 2 / spikeScaleTau s ^ 2) := by rfl

theorem two_le_spikeSampleSize {s : ℕ} (hs : 1 ≤ s) : 2 ≤ spikeSampleSize s := by
  rw [spikeSampleSize_def]; refine Nat.le_floor ?_
  have hs_real : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hτ_le : spikeScaleTau s ^ 2 ≤ 9 / 32 := by
    rw [spikeScaleTau_sq]; linarith [spikeWidth_le_inv_sixteen hs]
  have hτ_pos : 0 < spikeScaleTau s ^ 2 := by positivity [spikeScaleTau_pos s]
  rw [le_div_iff₀ hτ_pos]; push_cast; nlinarith

theorem spikeScaleTau_le_tauStar_zeroLowerStarClass {s : ℕ} (hs : 1 ≤ s)
    {c : ℝ} (hc : 1 ≤ c) :
    spikeScaleTau s ≤
      tauStar unitIntervalProbMeasure zeroLowerStarClass (spikeSampleSize s) c := by
  have hN1 : 1 ≤ spikeSampleSize s := by linarith [two_le_spikeSampleSize hs]
  have hbd := bddAbove_tauStar_set le_rfl zeroLowerStarClass_subset
    ⟨zeroCenterDensity, zeroCenterDensity_mem_zeroLowerStarClass⟩ hN1 (lt_of_lt_of_le one_pos hc)
  refine le_csSup hbd ⟨spikeScaleTau_pos s, ?_⟩
  have hτ_pos : 0 < spikeScaleTau s ^ 2 := by positivity [spikeScaleTau_pos s]
  have hfl : (spikeSampleSize s : ℝ) ≤ (s : ℝ) * Real.log 2 / spikeScaleTau s ^ 2 := by
    rw [spikeSampleSize_def]
    exact Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      hτ_pos.le)
  exact (EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hτ_pos).mp hfl)).trans
    (mul_log_two_le_localMetricEntropy_zeroLowerStarClass hs hc)

theorem mul_log_two_div_le_min_tauStar_sq_zeroLowerStarClass {s : ℕ} (hs : 1 ≤ s)
    {c : ℝ} (hc : 1 ≤ c) :
    ((s : ℝ) * Real.log 2) / (2 * (spikeSampleSize s : ℝ)) ≤
      min (tauStar unitIntervalProbMeasure zeroLowerStarClass (spikeSampleSize s) c ^ 2)
        (l2Diam unitIntervalProbMeasure zeroLowerStarClass ^ 2) := by
  have hN2 : (2 : ℝ) ≤ spikeSampleSize s := by exact_mod_cast two_le_spikeSampleSize hs
  have hτ_pos : 0 < spikeScaleTau s ^ 2 := by positivity [spikeScaleTau_pos s]
  have hlt : (s : ℝ) * Real.log 2 / spikeScaleTau s ^ 2 < 2 * (spikeSampleSize s : ℝ) := by
    linarith [show (s : ℝ) * Real.log 2 / spikeScaleTau s ^ 2 < (spikeSampleSize s : ℝ) + 1 by
      rw [spikeSampleSize_def]; exact Nat.lt_floor_add_one _]
  have hbound : ((s : ℝ) * Real.log 2) / (2 * (spikeSampleSize s : ℝ)) ≤ spikeScaleTau s ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith [(div_lt_iff₀ hτ_pos).mp hlt]
  refine le_min (hbound.trans (pow_le_pow_left₀ (spikeScaleTau_pos s).le
    (spikeScaleTau_le_tauStar_zeroLowerStarClass hs hc) 2)) ?_
  have hτ_le_one : spikeScaleTau s ^ 2 ≤ 1 := by
    rw [spikeScaleTau_sq]; linarith [spikeWidth_le_inv_sixteen hs]
  exact hbound.trans (hτ_le_one.trans (by nlinarith [one_le_l2Diam_zeroLowerStarClass]))

end Papers.arxiv_2501_10025
