module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2505_02685.Defs

import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Papers.arxiv_2505_02685.ApproximateFKG

/-!
# Approximate FKG Inequality for Monotone Subsets of the Hypercube

Classical Harris–Kleitman / FKG inequality on $\{0, 1\}^n$, the $\{0, 1\}$-valued monotone
correlation bound on an upper set $A \subseteq \{0, 1\}^n$, the uniform-measure covariance bridge
producing the approximate FKG covariance inequality
$\mathrm{Cov}_A[f, g] \ge -\sqrt{(1 - \mu(A))\,\mathrm{Var}_A[f]\,\mathrm{Var}_A[g]}$, the
approximate FKG ratio lower bound $\delta(A) \ge -\sqrt{1 - \mu(A)}$, and the full-cube classical
FKG corollaries.

## Main declarations

- `cubeDensity_mul_le_cubeDensity_inter`: Harris–Kleitman inequality
  $\mu(B)\,\mu(C) \le \mu(B \cap C)$ for upper sets $B, C \subseteq \{0, 1\}^n$.
- `cubeDensity_mul_subsetExpect_le_subsetExpect_mul`: $\{0, 1\}$-valued monotone correlation bound
  $\mu(A)\,\mathbb{E}_A[f]\,\mathbb{E}_A[g] \le \mathbb{E}_A[fg]$ on a nonempty upper set $A$.
- `neg_sqrt_one_sub_cubeDensity_mul_le_subsetCov`: covariance form of the approximate FKG
  inequality on a nonempty upper set $A \subseteq \{0, 1\}^n$.
- `neg_sqrt_one_sub_cubeDensity_le_approxFKGRatio`: approximate FKG ratio lower bound
  $-\sqrt{1 - \mu(A)} \le \delta(A)$ for every upper set $A \subseteq \{0, 1\}^n$ with
  $|A| \ge 2$.
- `zero_le_subsetCov_univ`, `approxFKGRatio_univ`: full-cube classical FKG covariance
  nonnegativity and exact evaluation $\delta(\{0, 1\}^n) = 0$ for $n > 0$.

## Source correspondence

- Section 2 (`\label{lem:FKG-zo}`): `cubeDensity_mul_le_cubeDensity_inter`,
  `cubeDensity_mul_subsetExpect_le_subsetExpect_mul`.
- Section 1 (`\label{thm:approximate-FKG}`) and Section 2 (proof assuming `\label{thm:FKG}`):
  `neg_sqrt_one_sub_cubeDensity_mul_le_subsetCov`,
  `neg_sqrt_one_sub_cubeDensity_le_approxFKGRatio`,
  `zero_le_subsetCov_univ`, `approxFKGRatio_univ`.
-/

public section

namespace Papers.arxiv_2505_02685

open BooleanFunction MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### Classical Harris–Kleitman Inequality on the Boolean Hypercube -/

section HarrisKleitmanCube

private def boolCubeOrderIsoFinset (n : ℕ) : (Fin n → Bool) ≃o Finset (Fin n) where
  toFun x := Finset.univ.filter fun i ↦ x i = true
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp
  map_rel_iff' {x y} := by
    constructor
    · intro h i
      cases hx : x i
      · exact Bool.false_le _
      · have hy : y i = true :=
          (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩))).2
        rw [hy]
    · intro h i hi
      simp only [Equiv.coe_fn_mk, Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      have hi' : x i ≤ y i := h i
      rw [hi.2] at hi'
      cases hy : y i
      · rw [hy] at hi'; exact absurd hi' (by decide)
      · rfl

/-- Classical Harris–Kleitman / FKG inequality on $\{0, 1\}^n$: any two upper sets
$B, C \subseteq \{0, 1\}^n$ satisfy $\mu(B)\,\mu(C) \le \mu(B \cap C)$. -/
theorem cubeDensity_mul_le_cubeDensity_inter {n : ℕ} {B C : Finset (Fin n → Bool)}
    (hB : IsUpperSet (B : Set (Fin n → Bool))) (hC : IsUpperSet (C : Set (Fin n → Bool))) :
    cubeDensity B * cubeDensity C ≤ cubeDensity (B ∩ C) := by
  let e := boolCubeOrderIsoFinset n
  let B' : Finset (Finset (Fin n)) := B.map e.toEquiv.toEmbedding
  let C' : Finset (Finset (Fin n)) := C.map e.toEquiv.toEmbedding
  have hmap_upper : ∀ {S : Finset (Fin n → Bool)}, IsUpperSet (S : Set (Fin n → Bool)) →
      IsUpperSet ((S.map e.toEquiv.toEmbedding : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := fun {S} hS s t hst hs ↦ by
    rw [Finset.mem_coe, Finset.mem_map] at hs ⊢
    rcases hs with ⟨x, hx, rfl⟩
    exact ⟨e.symm t, hS (e.le_symm_apply.mpr hst) hx, e.apply_symm_apply t⟩
  have hhk : B'.card * C'.card ≤ 2 ^ Fintype.card (Fin n) * (B' ∩ C').card :=
    IsUpperSet.le_card_inter_finset (hmap_upper hB) (hmap_upper hC)
  have hB' : B'.card = B.card := Finset.card_map _
  have hC' : C'.card = C.card := Finset.card_map _
  have hBC_eq : B' ∩ C' = (B ∩ C).map e.toEquiv.toEmbedding := by
    ext s
    simp only [B', C', Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      exact ⟨x, ⟨hx, e.injective hyx ▸ hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩
  have hBC' : (B' ∩ C').card = (B ∩ C).card := by rw [hBC_eq, Finset.card_map]
  rw [hB', hC', hBC', Fintype.card_fin] at hhk
  have hhkR : (B.card : ℝ) * (C.card : ℝ) ≤ (2 : ℝ) ^ n * ((B ∩ C).card : ℝ) := by
    exact_mod_cast hhk
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [cubeDensity_def, cubeDensity_def, cubeDensity_def, div_mul_div_comm]
  calc
    (B.card : ℝ) * (C.card : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)
      ≤ ((2 : ℝ) ^ n * ((B ∩ C).card : ℝ)) / ((2 : ℝ) ^ n * (2 : ℝ) ^ n) :=
        div_le_div_of_nonneg_right hhkR (by positivity)
    _ = ((B ∩ C).card : ℝ) / (2 : ℝ) ^ n := mul_div_mul_left _ _ h2pos.ne'

/-- Monotone $\{0, 1\}$-valued correlation bound on a nonempty upper set
$A \subseteq \{0, 1\}^n$: if $f, g : A \to \{0, 1\}$ are monotone, then
$\mu(A)\,\mathbb{E}_A[f]\,\mathbb{E}_A[g] \le \mathbb{E}_A[fg]$. -/
theorem cubeDensity_mul_subsetExpect_le_subsetExpect_mul {n : ℕ}
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool))) (hA : A.Nonempty)
    {f g : A → ℝ} (hf_mono : Monotone f) (hg_mono : Monotone g)
    (hf01 : ∀ x, f x = 0 ∨ f x = 1) (hg01 : ∀ x, g x = 0 ∨ g x = 1) :
    cubeDensity A * subsetExpect A f * subsetExpect A g ≤ subsetExpect A (fun x ↦ f x * g x) := by
  classical
  let B : Finset (Fin n → Bool) := A.filter fun x ↦ ∃ h : x ∈ A, f ⟨x, h⟩ = 1
  let C : Finset (Fin n → Bool) := A.filter fun x ↦ ∃ h : x ∈ A, g ⟨x, h⟩ = 1
  have hupper : ∀ {h : A → ℝ}, Monotone h → (∀ x, h x = 0 ∨ h x = 1) →
      IsUpperSet ((A.filter fun x ↦ ∃ hx : x ∈ A, h ⟨x, hx⟩ = 1 : Finset (Fin n → Bool)) :
        Set (Fin n → Bool)) := by
    intro h hh_mono hh01 x y hxy hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxA, _, hhx⟩
    have hyA : y ∈ A := hmono hxy hxA
    refine ⟨hyA, hyA, ?_⟩
    have hle : h ⟨x, hxA⟩ ≤ h ⟨y, hyA⟩ := hh_mono hxy
    rw [hhx] at hle
    rcases hh01 ⟨y, hyA⟩ with h0 | h1
    · linarith
    · exact h1
  have hB : IsUpperSet (B : Set (Fin n → Bool)) := hupper hf_mono hf01
  have hC : IsUpperSet (C : Set (Fin n → Bool)) := hupper hg_mono hg01
  have hsum_eq : ∀ (S : Finset (Fin n → Bool)), S ⊆ A →
      ∀ (h : A → ℝ), (∀ x : A, h x = if x.1 ∈ S then 1 else 0) →
        subsetExpect A h = cubeDensity S / cubeDensity A := by
    intro S hSA h hh
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [subsetExpect_def, cubeDensity_def, cubeDensity_def, div_div_div_cancel_right₀ h2pos.ne']
    congr 1
    calc
      ∑ x : A, h x = ∑ x : A, if x.1 ∈ S then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ hh x
      _ = ∑ x ∈ A, if x ∈ S then (1 : ℝ) else 0 :=
        Finset.sum_coe_sort A fun x ↦ if x ∈ S then (1 : ℝ) else 0
      _ = ((A ∩ S).card : ℝ) := by simp
      _ = (S.card : ℝ) := by rw [Finset.inter_eq_right.mpr hSA]
  have hf_eq : subsetExpect A f = cubeDensity B / cubeDensity A := by
    refine hsum_eq B (Finset.filter_subset _ A) f fun x ↦ ?_
    split_ifs with hxB
    · obtain ⟨_, hfx⟩ := (Finset.mem_filter.mp hxB).2
      exact hfx
    · rcases hf01 x with h0 | h1
      · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨x.2, x.2, h1⟩) hxB
  have hg_eq : subsetExpect A g = cubeDensity C / cubeDensity A := by
    refine hsum_eq C (Finset.filter_subset _ A) g fun x ↦ ?_
    split_ifs with hxC
    · obtain ⟨_, hgx⟩ := (Finset.mem_filter.mp hxC).2
      exact hgx
    · rcases hg01 x with h0 | h1
      · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨x.2, x.2, h1⟩) hxC
  have hfg_eq : subsetExpect A (fun x ↦ f x * g x) = cubeDensity (B ∩ C) / cubeDensity A := by
    refine hsum_eq (B ∩ C) (Finset.inter_subset_left.trans (Finset.filter_subset _ A))
      (fun x ↦ f x * g x) fun x ↦ ?_
    split_ifs with hxBC
    · obtain ⟨hxB, hxC⟩ := Finset.mem_inter.mp hxBC
      obtain ⟨_, hfx⟩ := (Finset.mem_filter.mp hxB).2
      obtain ⟨_, hgx⟩ := (Finset.mem_filter.mp hxC).2
      rw [hfx, hgx, mul_one]
    · rcases hf01 x with hf0 | hf1
      · rw [hf0, zero_mul]
      · rcases hg01 x with hg0 | hg1
        · rw [hg0, mul_zero]
        · exact absurd (Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨x.2, x.2, hf1⟩, Finset.mem_filter.mpr ⟨x.2, x.2, hg1⟩⟩) hxBC
  have hμA : 0 < cubeDensity A := cubeDensity_pos_iff.mpr hA
  have hhk := cubeDensity_mul_le_cubeDensity_inter hB hC
  rw [hf_eq, hg_eq, hfg_eq]
  calc
    cubeDensity A * (cubeDensity B / cubeDensity A) * (cubeDensity C / cubeDensity A)
      = cubeDensity B * cubeDensity C / cubeDensity A := by
        rw [mul_div_cancel₀ _ hμA.ne', mul_div_assoc]
    _ ≤ cubeDensity (B ∩ C) / cubeDensity A := div_le_div_of_nonneg_right hhk hμA.le

end HarrisKleitmanCube

/-! ### Uniform Measure Bridge and Approximate FKG Inequality on Monotone Subsets -/

section UniformMeasureBridge

variable {α : Type*}

private noncomputable def uniformMeasure (A : Finset α) [MeasurableSpace A] : Measure A :=
  (A.card : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_uniformMeasure {A : Finset α} (hA : A.Nonempty)
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    IsProbabilityMeasure (uniformMeasure A) := by
  constructor
  rw [uniformMeasure, smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset, Finset.card_univ, Fintype.card_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hA.card_pos.ne') (ENNReal.natCast_ne_top _)

private lemma integral_uniformMeasure (A : Finset α)
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (f : A → ℝ) :
    (∫ x, f x ∂(uniformMeasure A)) = subsetExpect A f := by
  rw [uniformMeasure, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, subsetExpect_def, div_eq_inv_mul]

private lemma memLp_uniformMeasure {A : Finset α} (hA : A.Nonempty)
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (f : A → ℝ) :
    MemLp f 2 (uniformMeasure A) := by
  have _ : IsProbabilityMeasure (uniformMeasure A) := isProbabilityMeasure_uniformMeasure hA
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ y : A, ‖f y‖) ?_
  exact Filter.Eventually.of_forall fun x ↦
    Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) (Finset.mem_univ x)

private lemma covariance_uniformMeasure (A : Finset α)
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (f g : A → ℝ) :
    cov[f, g; uniformMeasure A] = subsetCov A f g := by
  rw [covariance, subsetCov_def]
  simp_rw [integral_uniformMeasure]

private lemma variance_uniformMeasure (A : Finset α)
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (f : A → ℝ) :
    Var[f; uniformMeasure A] = subsetVar A f := by
  rw [← covariance_self Measurable.of_discrete.aemeasurable, covariance_uniformMeasure,
    subsetVar_def]

private lemma measureReal_uniformMeasure_eq_subsetExpect (A : Finset α)
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (S : Set A) :
    (uniformMeasure A).real S = subsetExpect A (S.indicator (fun _ ↦ (1 : ℝ))) := by
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have h1 : (uniformMeasure A).real S =
      ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(uniformMeasure A) := by
    rw [integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]
  rw [h1, integral_uniformMeasure]

private theorem neg_sqrt_one_sub_mul_subsetVar_le_subsetCov_of_tail
    {A : Finset α} (hA : A.Nonempty) {f g : A → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (htail : ∀ a b : ℝ,
      c * subsetExpect A ({x : A | a ≤ f x}.indicator (fun _ ↦ (1 : ℝ))) *
          subsetExpect A ({x : A | b ≤ g x}.indicator (fun _ ↦ (1 : ℝ))) ≤
        subsetExpect A ({x : A | a ≤ f x ∧ b ≤ g x}.indicator (fun _ ↦ (1 : ℝ)))) :
    -Real.sqrt ((1 - c) * subsetVar A f * subsetVar A g) ≤ subsetCov A f g := by
  let _ : MeasurableSpace A := ⊤
  have _ : DiscreteMeasurableSpace A := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (uniformMeasure A) := isProbabilityMeasure_uniformMeasure hA
  have hfL2 : MemLp f 2 (uniformMeasure A) := memLp_uniformMeasure hA f
  have hgL2 : MemLp g 2 (uniformMeasure A) := memLp_uniformMeasure hA g
  have htailP : ∀ a b : ℝ,
      c * (uniformMeasure A).real {x | a ≤ f x} * (uniformMeasure A).real {x | b ≤ g x} ≤
        (uniformMeasure A).real {x | a ≤ f x ∧ b ≤ g x} := by
    intro a b
    rw [measureReal_uniformMeasure_eq_subsetExpect A {x : A | a ≤ f x},
      measureReal_uniformMeasure_eq_subsetExpect A {x : A | b ≤ g x},
      measureReal_uniformMeasure_eq_subsetExpect A {x : A | a ≤ f x ∧ b ≤ g x}]
    exact htail a b
  have hcov := neg_sqrt_one_sub_mul_variance_le_covariance_of_le_one
    (uniformMeasure A) hfL2 hgL2 hc0 hc1 htailP
  rwa [variance_uniformMeasure, variance_uniformMeasure, covariance_uniformMeasure] at hcov

end UniformMeasureBridge

section MonotoneApproximateFKG

/-- Covariance form of the approximate FKG inequality on a nonempty upper set
$A \subseteq \{0, 1\}^n$: any two monotone functions $f, g : A \to \mathbb{R}$ satisfy
$\mathrm{Cov}_A[f, g] \ge -\sqrt{(1 - \mu(A))\,\mathrm{Var}_A[f]\,\mathrm{Var}_A[g]}$. -/
theorem neg_sqrt_one_sub_cubeDensity_mul_le_subsetCov {n : ℕ}
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA : A.Nonempty) {f g : A → ℝ} (hf : Monotone f) (hg : Monotone g) :
    -Real.sqrt ((1 - cubeDensity A) * subsetVar A f * subsetVar A g) ≤ subsetCov A f g := by
  refine neg_sqrt_one_sub_mul_subsetVar_le_subsetCov_of_tail hA
    (cubeDensity_nonneg A) (cubeDensity_le_one A) fun a b ↦ ?_
  let fa : A → ℝ := {x : A | a ≤ f x}.indicator (fun _ ↦ (1 : ℝ))
  let gb : A → ℝ := {x : A | b ≤ g x}.indicator (fun _ ↦ (1 : ℝ))
  have hfa_mono : Monotone fa := by
    intro x y hxy
    by_cases hx : a ≤ f x
    · have hy : a ≤ f y := hx.trans (hf hxy)
      simp [fa, hx, hy]
    · by_cases hy : a ≤ f y <;> simp [fa, hx, hy]
  have hgb_mono : Monotone gb := by
    intro x y hxy
    by_cases hx : b ≤ g x
    · have hy : b ≤ g y := hx.trans (hg hxy)
      simp [gb, hx, hy]
    · by_cases hy : b ≤ g y <;> simp [gb, hx, hy]
  have hfa01 : ∀ x, fa x = 0 ∨ fa x = 1 := fun x ↦ by
    by_cases hx : a ≤ f x <;> simp [fa, hx]
  have hgb01 : ∀ x, gb x = 0 ∨ gb x = 1 := fun x ↦ by
    by_cases hx : b ≤ g x <;> simp [gb, hx]
  have hprod : (fun x : A ↦ fa x * gb x) = {x : A | a ≤ f x ∧ b ≤ g x}.indicator (fun _ ↦ 1) := by
    funext x
    by_cases hx : a ≤ f x <;> by_cases hy : b ≤ g x <;> simp [fa, gb, Set.indicator, hx, hy]
  have hzo := cubeDensity_mul_subsetExpect_le_subsetExpect_mul
    hmono hA hfa_mono hgb_mono hfa01 hgb01
  rwa [hprod] at hzo

/-- Approximate FKG inequality on monotone subsets of the Boolean hypercube: for every upper set
$A \subseteq \{0, 1\}^n$ with $|A| \ge 2$, the approximate FKG ratio satisfies
$-\sqrt{1 - \mu(A)} \le \delta(A)$. -/
theorem neg_sqrt_one_sub_cubeDensity_le_approxFKGRatio {n : ℕ}
    {A : Finset (Fin n → Bool)} (hmono : IsUpperSet (A : Set (Fin n → Bool)))
    (hA2 : 2 ≤ A.card) :
    -Real.sqrt (1 - cubeDensity A) ≤ approxFKGRatio A := by
  have hneg : -Real.sqrt (1 - cubeDensity A) ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
  rw [le_approxFKGRatio_iff hA2 hneg]
  intro f g hf hf_nc hg hg_nc
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hvf : 0 < subsetVar A f := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hf_nc
  have hvg : 0 < subsetVar A g := (subsetVar_pos_iff_not_isConstOnSubset hA).mpr hg_nc
  have hden : 0 < Real.sqrt (subsetVar A f * subsetVar A g) :=
    Real.sqrt_pos.mpr (mul_pos hvf hvg)
  rw [subsetCorr_def, le_div_iff₀ hden, neg_mul,
    ← Real.sqrt_mul (sub_nonneg.mpr (cubeDensity_le_one A)), ← mul_assoc]
  exact neg_sqrt_one_sub_cubeDensity_mul_le_subsetCov hmono hA hf hg

/-- Classical FKG inequality on the full Boolean hypercube $\{0, 1\}^n$: any two monotone
real-valued functions on $\{0, 1\}^n$ are nonnegatively correlated. -/
theorem zero_le_subsetCov_univ {n : ℕ}
    {f g : ↥(Finset.univ : Finset (Fin n → Bool)) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    0 ≤ subsetCov Finset.univ f g := by
  have hmono : IsUpperSet ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    simp [isUpperSet_univ]
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  have h := neg_sqrt_one_sub_cubeDensity_mul_le_subsetCov hmono hne hf hg
  simpa [cubeDensity_univ] using h

/-- For every $n > 0$, the approximate FKG ratio of the full Boolean hypercube $\{0, 1\}^n$
equals $0$. -/
theorem approxFKGRatio_univ {n : ℕ} (hn : 0 < n) :
    approxFKGRatio (Finset.univ : Finset (Fin n → Bool)) = 0 := by
  have hmono : IsUpperSet ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    simp [isUpperSet_univ]
  have hA2 : 2 ≤ (Finset.univ : Finset (Fin n → Bool)).card := by
    have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    rw [hcard]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hlo := neg_sqrt_one_sub_cubeDensity_le_approxFKGRatio hmono hA2
  rw [cubeDensity_univ, sub_self, Real.sqrt_zero, neg_zero] at hlo
  exact le_antisymm (approxFKGRatio_le_zero _) hlo

end MonotoneApproximateFKG

end Papers.arxiv_2505_02685
