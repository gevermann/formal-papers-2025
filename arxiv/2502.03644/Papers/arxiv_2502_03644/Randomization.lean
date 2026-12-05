module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2502_03644.DigitalNet
public import Papers.arxiv_2502_03644.DigitalXor
public import Papers.arxiv_2502_03644.Keister
public import Papers.arxiv_2502_03644.Lattice

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomization Methods for Low-Discrepancy Node Sets

Formalization of Section 4 ("Randomization") of Fred J. Hickernell, Nathan Kirk, and Aleksei G.
Sorokin, *Quasi-Monte Carlo Methods: What, Why, and How?* (`arXiv:2502.03644`).

## Main declarations

* **Modulo-$1$ shifts (`\label{sec:shifts}`, `\eqref{eq:sh_extensiblelattice}`)**:
  `shiftedLatticeSeq`, `shiftedLatticeNodeSet`, `shiftedLatticeSeq_range_eq_coset`,
  `mem_shiftedLatticeNodeSet_iff_modOneSub_mem`, `shiftedLatticeNodeSet_eq_iff`,
  `shiftedLatticeNodeSet_eq_or_disjoint`, `measurePreserving_fract_add`,
  `measurePreserving_modOneAdd_left`, `ae_modOneAdd_mem_Ioo_uniformCubeMeasure`,
  `integral_cubatureMean_modOneAdd_uniformCubeMeasure`, `integral_cubatureMean_shiftedLatticeSeq`.
* **Digital shifts (`\label{sec:shifts}`, `\eqref{eq:sh_digital}`)**: `digitallyShiftedSeq`,
  `isTMDNet_binaryDigitXorVec_iff`, `isTMDNet_digitallyShiftedSeq_iff`,
  `measurePreserving_binaryDigitXor_of_isDyadicBounded`, `measurePreserving_binaryDigitXor`,
  `measurePreserving_binaryDigitXorVec_of_isDyadicBounded`, `measurePreserving_binaryDigitXorVec`,
  `integral_cubatureMean_binaryDigitXorVec_uniformCubeMeasure`,
  `integral_cubatureMean_digitallyShiftedSeq`.
* **Linear matrix scrambling (`\label{sec:scrambles}`, `\eqref{eq:scr_lattice}`)**:
  `IsUnitLowerTriangular`, `linearMatrixScramble`, `scrambledDigitalSeq`,
  `isFinColSupported_linearMatrixScramble_of_fin`, `genMatrixIndepCond_linearMatrixScramble_iff`,
  `isDigitalTMDNet_linearMatrixScramble_iff`, `isTMDNet_scrambledDigitalSeq_iff`,
  `integral_cubatureMean_scrambledDigitalSeq`.
* **Randomized Halton (`\label{sec:randHalton}`, `\eqref{eq:gen_vdc}`)**: `genRadicalInverse`,
  `genHaltonSeq`, `genRadicalInverse_one_eq`, `genHaltonSeq_one_eq`, `genRadicalInverse_addRight`,
  `genRadicalInverse_two_addRight_eq_binaryDigitXor`, `uniformPermMeasure`,
  `uniformPermSeqMeasure`, `uniformHaltonPermMeasure`, `measurePreserving_genRadicalInverse`,
  `measurePreserving_genHaltonSeq`, `integral_cubatureMean_genHaltonSeq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set NumberTheory.Discrepancy QMC PaperLib
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2502_03644

private lemma isProb_volume_Icc : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma isProb_map_of_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (Measure.map f μ) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma volume_restrict_Icc_Iic (t : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic t) = ENNReal.ofReal (min t 1) := by
  rw [Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min t 1) by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩,
    Real.volume_Icc, sub_zero]

private lemma integral_cubatureMean_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d n : ℕ} (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f (uniformCubeMeasure d)) {T : ℕ → Ω → Fin d → ℝ}
    (hT : ∀ i < n, MeasurePreserving (T i) μ (uniformCubeMeasure d)) :
    ∫ ω, cubatureMean n f (fun i ↦ T i ω) ∂μ = ∫ u, f u ∂uniformCubeMeasure d := by
  simp_rw [cubatureMean_def]
  refine integral_mcSampleMean_eq hn
    (fun i hi ↦ (hT i hi).integrable_comp_of_integrable hf) fun i hi ↦ ?_
  have hmp := hT i hi
  have haesm : AEStronglyMeasurable f (Measure.map (T i) μ) :=
    hmp.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable haesm]

private lemma summable_b_adic {b : ℕ} (hb : 1 < b) (ξ : ℕ → ℕ) (hξ : ∀ r, ξ r < b) :
    Summable fun r : ℕ ↦ (ξ r : ℝ) / (b : ℝ) ^ (r + 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hb)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) hinv_lt)
  have hle : (ξ r : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hξ r).le
  calc (ξ r : ℝ) / (b : ℝ) ^ (r + 1) ≤ (b : ℝ) / (b : ℝ) ^ (r + 1) := by gcongr
    _ = ((b : ℝ)⁻¹) ^ r := by rw [pow_succ', div_mul_eq_div_div, div_self hbpos.ne', one_div,
        inv_pow]

private lemma tsum_b_adic_tail_le {b : ℕ} (hb : 1 < b) (M : ℕ) (ξ : ℕ → ℕ) (hξ : ∀ r, ξ r < b) :
    ∑' r : ℕ, (ξ (r + M) : ℝ) / (b : ℝ) ^ (r + M + 1) ≤ 1 / (b : ℝ) ^ M := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  have hgeom : Summable (fun r : ℕ ↦ (((b : ℝ) - 1) / (b : ℝ) ^ (M + 1)) * ((b : ℝ)⁻¹) ^ r) :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
  have hle : ∑' r : ℕ, (ξ (r + M) : ℝ) / (b : ℝ) ^ (r + M + 1) ≤
      ∑' r : ℕ, (((b : ℝ) - 1) / (b : ℝ) ^ (M + 1)) * ((b : ℝ)⁻¹) ^ r := by
    refine Summable.tsum_le_tsum (fun r ↦ ?_)
      ((summable_b_adic hb ξ hξ).comp_injective (add_left_injective M)) hgeom
    have hξle : (ξ (r + M) : ℝ) ≤ (b : ℝ) - 1 := by
      have hnat : ξ (r + M) + 1 ≤ b := hξ (r + M)
      linarith [show ((ξ (r + M) : ℝ) + 1) ≤ (b : ℝ) by exact_mod_cast hnat]
    calc (ξ (r + M) : ℝ) / (b : ℝ) ^ (r + M + 1)
        ≤ ((b : ℝ) - 1) / (b : ℝ) ^ (r + M + 1) := by gcongr
      _ = (((b : ℝ) - 1) / (b : ℝ) ^ (M + 1)) * ((b : ℝ)⁻¹) ^ r := by
          rw [inv_pow, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, ← pow_add,
            show r + (M + 1) = r + M + 1 by omega]
  refine hle.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt, pow_succ]
  have hbsub : (b : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hbpos.ne', hbsub]

private lemma sum_reversed_digit {b M c : ℕ} (hb : 1 < b) (hc : c < b ^ M) :
    ∑ r ∈ Finset.range M, (digit b c (M - 1 - r) : ℝ) / (b : ℝ) ^ (r + 1) =
      (c : ℝ) / (b : ℝ) ^ M := by
  have hcongr : ∀ r ∈ Finset.range M, (digit b c (M - 1 - r) : ℝ) / (b : ℝ) ^ (r + 1) =
      (digit b (digitRev b M c) r : ℝ) / (b : ℝ) ^ (r + 1) := fun r hr ↦ by
    rw [digit_digitRev hb (Finset.mem_range.mp hr)]
  have hlt := digitRev_lt_pow hb M c
  rw [Finset.sum_congr rfl hcongr, ← radicalInverse_eq_sum_digit hb hlt,
    radicalInverse_eq_digitRev_div hb hlt, digitRev_involutive hb hc]

/-! ### 1. Modulo-1 Random Shifts -/

/-- Randomly shifted extensible lattice sequence
$\boldsymbol{x}_i^{\boldsymbol{\Delta}\text{-lat}} = \phi_b(i)\boldsymbol{h} + \boldsymbol{\Delta}
\bmod \boldsymbol{1}$. -/
noncomputable def shiftedLatticeSeq {d : ℕ} (b : ℕ) (h : Fin d → ℤ) (Δ : Fin d → ℝ)
    (i : ℕ) : Fin d → ℝ :=
  modOneAdd (extensibleLatticeSeq b h i) Δ

lemma shiftedLatticeSeq_def {d : ℕ} (b : ℕ) (h : Fin d → ℤ) (Δ : Fin d → ℝ) (i : ℕ) :
    shiftedLatticeSeq b h Δ i = modOneAdd (extensibleLatticeSeq b h i) Δ := by rfl

@[simp, grind =] lemma shiftedLatticeSeq_apply {d : ℕ} (b : ℕ) (h : Fin d → ℤ) (Δ : Fin d → ℝ)
    (i : ℕ) (j : Fin d) :
    shiftedLatticeSeq b h Δ i j = Int.fract (extensibleLatticeSeq b h i j + Δ j) := by
  rw [shiftedLatticeSeq_def, modOneAdd_apply]

lemma shiftedLatticeSeq_mem_unitCube {d : ℕ} (b : ℕ) (h : Fin d → ℤ) (Δ : Fin d → ℝ) (i : ℕ) :
    shiftedLatticeSeq b h Δ i ∈ MeasureTheory.unitCube d :=
  modOneAdd_mem_unitCube _ _

/-- Coset of a finite rank-$1$ lattice node set under a modulo-$1$ shift $\boldsymbol{\Delta}$. -/
noncomputable def shiftedLatticeNodeSet {d : ℕ} (n : ℕ) (h : Fin d → ℤ) (Δ : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  (fun x ↦ modOneAdd x Δ) '' latticeNodeSet n h

lemma shiftedLatticeNodeSet_def {d : ℕ} (n : ℕ) (h : Fin d → ℤ) (Δ : Fin d → ℝ) :
    shiftedLatticeNodeSet n h Δ = (fun x ↦ modOneAdd x Δ) '' latticeNodeSet n h := by rfl

@[simp, grind =] lemma mem_shiftedLatticeNodeSet {d n : ℕ} {h : Fin d → ℤ} {Δ y : Fin d → ℝ} :
    y ∈ shiftedLatticeNodeSet n h Δ ↔ ∃ x ∈ latticeNodeSet n h, modOneAdd x Δ = y := by
  simp [shiftedLatticeNodeSet_def]

lemma shiftedLatticeNodeSet_subset_unitCube {d : ℕ} (n : ℕ) (h : Fin d → ℤ) (Δ : Fin d → ℝ) :
    shiftedLatticeNodeSet n h Δ ⊆ MeasureTheory.unitCube d := by
  rintro y ⟨x, _, rfl⟩; exact modOneAdd_mem_unitCube x Δ

/-- For $b > 1$ and $m \in \mathbb{N}$, the first $b^m$ nodes of `shiftedLatticeSeq b h Δ` form the
lattice coset `shiftedLatticeNodeSet (b ^ m) h Δ`. -/
theorem shiftedLatticeSeq_range_eq_coset {d b : ℕ} (hb : 1 < b) (h : Fin d → ℤ)
    (Δ : Fin d → ℝ) (m : ℕ) :
    (shiftedLatticeSeq b h Δ) '' (Finset.range (b ^ m) : Set ℕ) =
      shiftedLatticeNodeSet (b ^ m) h Δ := by
  rw [shiftedLatticeNodeSet_def, ← image_extensibleLatticeSeq_range hb h m, ← Set.image_comp]; rfl

/-- A point $\boldsymbol{y} \in [0, 1)^d$ lies in the shifted lattice coset if and only if
$\boldsymbol{y} - \boldsymbol{\Delta} \bmod \boldsymbol{1}$ belongs to `latticeNodeSet n h`. -/
theorem mem_shiftedLatticeNodeSet_iff_modOneSub_mem {d n : ℕ} {h : Fin d → ℤ} {Δ y : Fin d → ℝ}
    (hy : y ∈ MeasureTheory.unitCube d) :
    y ∈ shiftedLatticeNodeSet n h Δ ↔ modOneSub y Δ ∈ latticeNodeSet n h := by
  constructor
  · rintro ⟨x, hx, rfl⟩; obtain ⟨i, _, rfl⟩ := mem_latticeNodeSet.mp hx
    rwa [modOneSub_modOneAdd_cancel, modOneVec_eq_self (latticeNode_mem_unitCube n h i)]
  · intro hsub
    exact ⟨modOneSub y Δ, hsub, by dsimp; rw [modOneAdd_modOneSub_cancel, modOneVec_eq_self hy]⟩

private lemma modOneAdd_modOneSub_modOneSub {d : ℕ} (y Δ₁ Δ₂ : Fin d → ℝ) :
    modOneAdd (modOneSub y Δ₁) (modOneSub Δ₁ Δ₂) = modOneSub y Δ₂ := by
  ext j; simp only [modOneAdd_apply, modOneSub_apply, Int.fract_fract_add, Int.fract_add_fract,
    sub_add_sub_cancel]

/-- Two shifted lattice cosets coincide if and only if the difference of shifts belongs to the
unshifted lattice node set. -/
theorem shiftedLatticeNodeSet_eq_iff {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ)
    (Δ₁ Δ₂ : Fin d → ℝ) :
    shiftedLatticeNodeSet n h Δ₁ = shiftedLatticeNodeSet n h Δ₂ ↔
      modOneSub Δ₁ Δ₂ ∈ latticeNodeSet n h := by
  constructor
  · intro heq
    have hmem : modOneVec Δ₁ ∈ shiftedLatticeNodeSet n h Δ₁ :=
      ⟨0, zero_mem_latticeNodeSet hn h, by ext j; simp⟩
    rw [heq, mem_shiftedLatticeNodeSet_iff_modOneSub_mem (modOneVec_mem_unitCube Δ₁),
      modOneSub_eq_modOneAdd_modOneNeg, modOneAdd_modOneVec_left,
      ← modOneSub_eq_modOneAdd_modOneNeg] at hmem
    exact hmem
  · intro hdiff; ext y
    by_cases hy : y ∈ MeasureTheory.unitCube d
    · rw [mem_shiftedLatticeNodeSet_iff_modOneSub_mem hy,
        mem_shiftedLatticeNodeSet_iff_modOneSub_mem hy]
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · rw [← modOneAdd_modOneSub_modOneSub y Δ₁ Δ₂]
        exact modOneAdd_mem_latticeNodeSet hn h h1 hdiff
      · rw [← modOneAdd_modOneSub_modOneSub y Δ₂ Δ₁, ← modOneNeg_modOneSub Δ₁ Δ₂]
        exact modOneAdd_mem_latticeNodeSet hn h h2 (modOneNeg_mem_latticeNodeSet hn h hdiff)
    · exact ⟨fun h1 ↦ False.elim (hy (shiftedLatticeNodeSet_subset_unitCube n h Δ₁ h1)),
        fun h2 ↦ False.elim (hy (shiftedLatticeNodeSet_subset_unitCube n h Δ₂ h2))⟩

/-- Any two modulo-$1$ shifts of a rank-$1$ lattice node set ($n \ge 1$) are either identical or
disjoint. -/
theorem shiftedLatticeNodeSet_eq_or_disjoint {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ)
    (Δ₁ Δ₂ : Fin d → ℝ) :
    shiftedLatticeNodeSet n h Δ₁ = shiftedLatticeNodeSet n h Δ₂ ∨
      Disjoint (shiftedLatticeNodeSet n h Δ₁) (shiftedLatticeNodeSet n h Δ₂) := by
  by_cases hdisj : Disjoint (shiftedLatticeNodeSet n h Δ₁) (shiftedLatticeNodeSet n h Δ₂)
  · exact Or.inr hdisj
  · left; rw [Set.not_disjoint_iff] at hdisj; obtain ⟨y, hy₁, hy₂⟩ := hdisj
    have hy := shiftedLatticeNodeSet_subset_unitCube n h Δ₁ hy₁
    rw [mem_shiftedLatticeNodeSet_iff_modOneSub_mem hy] at hy₁ hy₂
    have hsub : modOneSub (modOneSub y Δ₂) (modOneSub y Δ₁) = modOneSub Δ₁ Δ₂ := by
      rw [modOneSub_eq_modOneAdd_modOneNeg, modOneNeg_modOneSub, modOneAdd_comm,
        modOneAdd_modOneSub_modOneSub]
    rw [shiftedLatticeNodeSet_eq_iff hn h Δ₁ Δ₂, ← hsub]
    exact modOneSub_mem_latticeNodeSet hn h hy₂ hy₁

/-- One-dimensional modulo-$1$ translation preserves uniform Lebesgue measure on $[0, 1]$. -/
theorem measurePreserving_fract_add (c : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ Int.fract (c + u))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun u : ℝ ↦ Int.fract (c + u)) :=
    (measurable_const.add measurable_id).fract
  refine ⟨hmeas, ?_⟩
  set a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c; have ha1 : a < 1 := Int.fract_lt_one c
  have hfeq : ∀ u : ℝ, Int.fract (c + u) = Int.fract (a + u) := fun u ↦
    (Int.fract_fract_add c u).symm
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]; ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hpre1 : (fun u : ℝ ↦ Int.fract (c + u)) ⁻¹' s ∩ Set.Ico 0 (1 - a) =
      (fun u : ℝ ↦ u + a) ⁻¹' (s ∩ Set.Ico a 1) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, hfeq]
    have hfr : 0 ≤ u → u < 1 - a → Int.fract (a + u) = u + a := fun h0 h1 ↦ by
      rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; ring
    exact ⟨fun ⟨hu, h0, h1⟩ ↦ ⟨hfr h0 h1 ▸ hu, by linarith, by linarith⟩,
      fun ⟨hu, h0, h1⟩ ↦ ⟨(hfr (by linarith) (by linarith)).symm ▸ hu, by linarith, by linarith⟩⟩
  have hpre2 : (fun u : ℝ ↦ Int.fract (c + u)) ⁻¹' s ∩ Set.Ico (1 - a) 1 =
      (fun u : ℝ ↦ u + (a - 1)) ⁻¹' (s ∩ Set.Ico 0 a) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, hfeq]
    have hfr : 1 - a ≤ u → u < 1 → Int.fract (a + u) = u + (a - 1) := fun h0 h1 ↦ by
      rw [show a + u = (u + (a - 1)) + 1 by ring, Int.fract_add_one,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨fun ⟨hu, h0, h1⟩ ↦ ⟨hfr h0 h1 ▸ hu, by linarith, by linarith⟩,
      fun ⟨hu, h0, h1⟩ ↦ ⟨(hfr (by linarith) (by linarith)).symm ▸ hu, by linarith, by linarith⟩⟩
  have hd1 : Disjoint ((fun u : ℝ ↦ Int.fract (c + u)) ⁻¹' s ∩ Set.Ico 0 (1 - a))
      ((fun u : ℝ ↦ Int.fract (c + u)) ⁻¹' s ∩ Set.Ico (1 - a) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.1]
  have hd2 : Disjoint (s ∩ Set.Ico 0 a) (s ∩ Set.Ico a 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.1]
  calc volume ((fun u : ℝ ↦ Int.fract (c + u)) ⁻¹' s ∩ Set.Ico 0 1)
      = volume (((fun u : ℝ ↦ Int.fract (c + u)) ⁻¹' s ∩ Set.Ico 0 (1 - a)) ∪
          ((fun u : ℝ ↦ Int.fract (c + u)) ⁻¹' s ∩ Set.Ico (1 - a) 1)) := by
        rw [← Set.inter_union_distrib_left, Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
    _ = volume (s ∩ Set.Ico a 1) + volume (s ∩ Set.Ico 0 a) := by
        rw [measure_union hd1 ((hmeas hs).inter measurableSet_Ico), hpre1, hpre2,
          measure_preimage_add_right, measure_preimage_add_right]
    _ = volume ((s ∩ Set.Ico 0 a) ∪ (s ∩ Set.Ico a 1)) := by
        rw [add_comm, ← measure_union hd2 (hs.inter measurableSet_Ico)]
    _ = volume (s ∩ Set.Ico 0 1) := by
        rw [← Set.inter_union_distrib_left, Set.Ico_union_Ico_eq_Ico ha0 ha1.le]

/-- $d$-dimensional modulo-$1$ translation preserves `ProbabilityTheory.uniformCubeMeasure d`. -/
theorem measurePreserving_modOneAdd_left {d : ℕ} (x : Fin d → ℝ) :
    MeasurePreserving (fun Δ ↦ modOneAdd x Δ) (uniformCubeMeasure d) (uniformCubeMeasure d) := by
  have hfun : (fun Δ ↦ modOneAdd x Δ) = fun Δ j ↦ Int.fract (x j + Δ j) :=
    funext fun Δ ↦ modOneAdd_def x Δ
  rw [hfun, uniformCubeMeasure_def]
  exact measurePreserving_pi _ _ fun j ↦ measurePreserving_fract_add (x j)

/-- Boundary avoidance under modulo-$1$ random shifts: for any deterministic sequence $x$ and
horizon $n$, almost surely every shifted node $\boldsymbol{x}_i + \boldsymbol{\Delta} \bmod
\boldsymbol{1}$ ($i < n$) lies strictly in $(0, 1)^d$. -/
theorem ae_modOneAdd_mem_Ioo_uniformCubeMeasure {d : ℕ} (x : ℕ → Fin d → ℝ) (n : ℕ) :
    ∀ᵐ Δ ∂uniformCubeMeasure d, ∀ i < n, ∀ j : Fin d,
      modOneAdd (x i) Δ j ∈ Set.Ioo (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProb_volume_Icc
  have h1d : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have hcube : ∀ᵐ u ∂uniformCubeMeasure d, ∀ j : Fin d, u j ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro j
    have heval : MeasurePreserving (Function.eval j) (uniformCubeMeasure d)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      rw [uniformCubeMeasure_def]; exact measurePreserving_eval _ j
    exact heval.quasiMeasurePreserving.ae h1d
  have hall : ∀ᵐ Δ ∂uniformCubeMeasure d, ∀ i : ℕ, ∀ j : Fin d,
      modOneAdd (x i) Δ j ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_modOneAdd_left (x i)).quasiMeasurePreserving.ae hcube
  filter_upwards [hall] with Δ hΔ i _ j using hΔ i j

/-- Unbiasedness of modulo-$1$ randomly shifted cubature for any deterministic nodes $x$ and
$f \in L^1(\mathcal{U}[0, 1]^d)$. -/
theorem integral_cubatureMean_modOneAdd_uniformCubeMeasure {d n : ℕ} (hn : 1 ≤ n)
    (x : ℕ → Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (uniformCubeMeasure d)) :
    ∫ Δ, cubatureMean n f (fun i ↦ modOneAdd (x i) Δ) ∂uniformCubeMeasure d =
      ∫ u, f u ∂uniformCubeMeasure d :=
  integral_cubatureMean_of_measurePreserving hn hf fun i _ ↦ measurePreserving_modOneAdd_left (x i)

/-- Specialization of modulo-$1$ shift unbiasedness to `shiftedLatticeSeq b h`. -/
theorem integral_cubatureMean_shiftedLatticeSeq {d n : ℕ} (hn : 1 ≤ n) (b : ℕ) (h : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (uniformCubeMeasure d)) :
    ∫ Δ, cubatureMean n f (shiftedLatticeSeq b h Δ) ∂uniformCubeMeasure d =
      ∫ u, f u ∂uniformCubeMeasure d :=
  integral_cubatureMean_modOneAdd_uniformCubeMeasure hn (extensibleLatticeSeq b h) hf

/-! ### 2. Digital Shifts -/

/-- Base-$2$ digitally shifted digital sequence
$\boldsymbol{x}_i^{\boldsymbol{\Delta}\text{-dig}} = \boldsymbol{x}_i^{\mathrm{dig}} \oplus
\boldsymbol{\Delta}$. -/
noncomputable def digitallyShiftedSeq {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2)
    (Δ : Fin d → ℝ) (i : ℕ) : Fin d → ℝ :=
  binaryDigitXorVec (digitalSeq C i) Δ

lemma digitallyShiftedSeq_def {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2) (Δ : Fin d → ℝ) (i : ℕ) :
    digitallyShiftedSeq C Δ i = binaryDigitXorVec (digitalSeq C i) Δ := by rfl

@[simp, grind =] lemma digitallyShiftedSeq_apply {d : ℕ} (C : Fin d → ℕ → ℕ → ZMod 2)
    (Δ : Fin d → ℝ) (i : ℕ) (j : Fin d) :
    digitallyShiftedSeq C Δ i j = binaryDigitXor (digitalSeq C i j) (Δ j) := by
  rw [digitallyShiftedSeq_def, binaryDigitXorVec_apply]

/-- Digital shifts preserve the $(t, m, d)$-net property in both directions for any dyadic-bounded
point set $P$ and any shift $\boldsymbol{\Delta} \in [0, 1)^d$, leaving the $t$-value unaltered. -/
theorem isTMDNet_binaryDigitXorVec_iff {d t m M : ℕ} {P : Fin (2 ^ m) → Fin d → ℝ}
    (hM : ∀ i j, IsDyadicBounded M (P i j))
    {Δ : Fin d → ℝ} (hΔ : Δ ∈ MeasureTheory.unitCube d) :
    IsTMDNet t m (fun i ↦ binaryDigitXorVec (P i) Δ) ↔ IsTMDNet t m P := by
  classical
  simp only [isTMDNet_def]
  have hcnt : ∀ (k a : Fin d → ℕ), (∀ j, a j < 2 ^ (k j)) →
      pointCount (fun i ↦ binaryDigitXorVec (P i) Δ) (elementaryDyadicBox k a) =
        pointCount P (elementaryDyadicBox k (fun j ↦ a j ^^^ ⌊Δ j * (2 : ℝ) ^ (k j)⌋₊)) := by
    intro k a ha
    let cΔ : Fin d → ℕ := fun j ↦ ⌊Δ j * (2 : ℝ) ^ (k j)⌋₊
    have hcΔ : ∀ j, cΔ j < 2 ^ (k j) ∧ Δ j ∈ Set.Ico ((cΔ j : ℝ) / (2 : ℝ) ^ (k j))
        (((cΔ j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k j)) := fun j ↦
      mem_floor_cell (k j) (MeasureTheory.mem_unitCube.mp hΔ j)
    let a' : Fin d → ℕ := fun j ↦ a j ^^^ cΔ j
    have ha' : ∀ j, a' j < 2 ^ (k j) := fun j ↦ Nat.xor_lt_two_pow (ha j) (hcΔ j).1
    have hmem_iff : ∀ i : Fin (2 ^ m),
        binaryDigitXorVec (P i) Δ ∈ elementaryDyadicBox k a ↔ P i ∈ elementaryDyadicBox k a' := by
      intro i; simp only [mem_elementaryDyadicBox, binaryDigitXorVec_apply]
      refine forall_congr' fun j ↦ ?_
      have hΔj := MeasureTheory.mem_unitCube.mp hΔ j
      rw [mem_dyadicCell_iff_realDigit (ha j)
          (binaryDigitXor_mem_Ico_of_isDyadicBounded (hM i j) hΔj),
        mem_dyadicCell_iff_realDigit (ha' j) (isDyadicBounded_iff.mp (hM i j)).1]
      refine forall_congr' fun ℓ ↦ imp_congr_right fun hℓ ↦ ?_
      rw [realDigit_binaryDigitXor_of_isDyadicBounded (hM i j) hΔj ℓ,
        realDigit_of_mem_cell (b := 2) (by omega) hℓ (hcΔ j).2.1 (hcΔ j).2.2,
        show a' j = a j ^^^ cΔ j from rfl, digit_two_xor]
      have h1 := realDigit_lt (b := 2) (by omega) (P i j) ℓ
      have h2 := digit_lt (b := 2) (by omega) (cΔ j) (k j - 1 - ℓ)
      have h3 := digit_lt (b := 2) (by omega) (a j) (k j - 1 - ℓ); omega
    simp only [pointCount_eq_card_filter]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff i]; rfl
  constructor
  · rintro ⟨htm, h⟩
    refine ⟨htm, fun k a ha hk ↦ ?_⟩
    let cΔ : Fin d → ℕ := fun j ↦ ⌊Δ j * (2 : ℝ) ^ (k j)⌋₊
    have hcΔ : ∀ j, cΔ j < 2 ^ (k j) := fun j ↦
      (mem_floor_cell (k j) (MeasureTheory.mem_unitCube.mp hΔ j)).1
    let a' : Fin d → ℕ := fun j ↦ a j ^^^ cΔ j
    have ha' : ∀ j, a' j < 2 ^ (k j) := fun j ↦ Nat.xor_lt_two_pow (ha j) (hcΔ j)
    have hinv : (fun j ↦ a' j ^^^ cΔ j) = a := funext fun j ↦ by
      change (a j ^^^ cΔ j) ^^^ cΔ j = a j
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have heq := hcnt k a' ha'
    rw [show (fun j ↦ a' j ^^^ ⌊Δ j * (2 : ℝ) ^ (k j)⌋₊) = a from hinv] at heq
    rw [← heq]
    exact h k a' ha' hk
  · rintro ⟨htm, h⟩
    refine ⟨htm, fun k a ha hk ↦ ?_⟩
    rw [hcnt k a ha]
    exact h k _ (fun j ↦ Nat.xor_lt_two_pow (ha j)
      (mem_floor_cell (k j) (MeasureTheory.mem_unitCube.mp hΔ j)).1) hk

/-- Applying any digital shift $\boldsymbol{\Delta} \in [0, 1)^d$ to a base-$2$ digital net
preserves the $(t, m, d)$-net property in both directions, leaving its $t$-value unaltered. -/
theorem isTMDNet_digitallyShiftedSeq_iff {d t m : ℕ} {C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) {Δ : Fin d → ℝ} (hΔ : Δ ∈ MeasureTheory.unitCube d) :
    IsTMDNet t m (fun i : Fin (2 ^ m) ↦ digitallyShiftedSeq C Δ i.val) ↔
      IsDigitalTMDNet t m C := by
  rw [isDigitalTMDNet_def]
  obtain ⟨M, hM⟩ := exists_dyadicBound_digitalSeq_prefix hC m
  have hfun : (fun i : Fin (2 ^ m) ↦ digitallyShiftedSeq C Δ i.val) =
      fun i ↦ binaryDigitXorVec (digitalNetPrefix C m i) Δ :=
    funext fun i ↦ by rw [digitallyShiftedSeq_def, digitalNetPrefix_apply]
  rw [hfun]
  exact isTMDNet_binaryDigitXorVec_iff
    (fun i j ↦ by rw [digitalNetPrefix_apply]; exact hM i.val i.isLt j) hΔ

private lemma measurable_binaryDigitXor (x : ℝ) : Measurable (binaryDigitXor x) := by
  have hlim : ∀ y : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ a ∈ Finset.range N,
        (((realDigit 2 x a + realDigit 2 y a) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (a + 1))
      Filter.atTop (nhds (binaryDigitXor x y)) := fun y ↦ by
    rw [binaryDigitXor_def]
    exact (summable_two_adic _ fun _ ↦ Nat.mod_lt _ (by omega)).hasSum.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (fun N ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  refine Finset.measurable_sum _ fun a _ ↦ ?_
  have hdig : Measurable (fun y : ℝ ↦ realDigit 2 y a) := by
    have hf : (fun y : ℝ ↦ realDigit 2 y a) = fun y : ℝ ↦ ⌊y * (2 : ℝ) ^ (a + 1)⌋₊ % 2 := by
      ext y; rw [realDigit_def]; norm_num
    rw [hf]
    exact (measurable_from_top (f := fun n : ℕ ↦ n % 2)).comp
      ((measurable_id.mul_const ((2 : ℝ) ^ (a + 1))).nat_floor)
  exact (measurable_from_top
    (f := fun n : ℕ ↦ (((realDigit 2 x a + n) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (a + 1))).comp hdig

/-- For any dyadic-bounded $x$, `binaryDigitXor x` preserves uniform Lebesgue measure on
$[0, 1]$. -/
theorem measurePreserving_binaryDigitXor_of_isDyadicBounded {M : ℕ} {x : ℝ}
    (hx : IsDyadicBounded M x) :
    MeasurePreserving (binaryDigitXor x)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨c_x, hcx, rfl⟩ := isDyadicBounded_iff_exists_lt_pow.mp hx
  have hmeas := measurable_binaryDigitXor ((c_x : ℝ) / (2 : ℝ) ^ M)
  refine ⟨hmeas, ?_⟩
  let cell : ℕ → Set ℝ := fun k ↦
    Set.Ico ((k : ℝ) / (2 : ℝ) ^ M) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)
  have hcell_sub : ∀ k < 2 ^ M, cell k ⊆ Set.Ico (0 : ℝ) 1 := fun k hk u hu ↦
    ⟨le_trans (by positivity) hu.1,
      hu.2.trans_le ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))⟩
  have hcell_union : (⋃ k ∈ Finset.range (2 ^ M), cell k) = Set.Ico (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨k, hk, hu⟩ ↦ hcell_sub k hk hu, fun hu ↦
      ⟨⌊u * (2 : ℝ) ^ M⌋₊, (mem_floor_cell M hu).1, (mem_floor_cell M hu).2⟩⟩
  have hcell_disj : Set.PairwiseDisjoint (Finset.range (2 ^ M) : Set ℕ) cell := by
    intro k₁ _ k₂ _ hne; refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    have h1 : k₁ < k₂ + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp (hu₁.1.trans_lt hu₂.2)
    have h2 : k₂ < k₁ + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp (hu₂.1.trans_lt hu₁.2)
    omega
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]; ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hdecomp : ∀ (t : Set ℝ), MeasurableSet t →
      volume (t ∩ Set.Ico (0 : ℝ) 1) = ∑ k ∈ Finset.range (2 ^ M), volume (t ∩ cell k) := by
    intro t ht; rw [← hcell_union, Set.inter_iUnion₂]
    exact measure_biUnion_finset
      (fun k₁ hk₁ k₂ hk₂ hne ↦ (hcell_disj hk₁ hk₂ hne).mono Set.inter_subset_right
        Set.inter_subset_right)
      fun _ _ ↦ ht.inter measurableSet_Ico
  rw [hdecomp _ (hmeas hs), hdecomp s hs]
  have hshift : ∀ k ∈ Finset.range (2 ^ M),
      volume (binaryDigitXor ((c_x : ℝ) / (2 : ℝ) ^ M) ⁻¹' s ∩ cell k) =
        volume (s ∩ cell (c_x ^^^ k)) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    let shift : ℝ := ((c_x ^^^ k : ℕ) : ℝ) / (2 : ℝ) ^ M - (k : ℝ) / (2 : ℝ) ^ M
    have hpre : binaryDigitXor ((c_x : ℝ) / (2 : ℝ) ^ M) ⁻¹' s ∩ cell k =
        (fun y : ℝ ↦ y + shift) ⁻¹' (s ∩ cell (c_x ^^^ k)) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hy_s, hy_c⟩
        have haff := binaryDigitXor_eq_affine_on_cell hcx hk hy_c
        rw [show y + shift = binaryDigitXor ((c_x : ℝ) / (2 : ℝ) ^ M) y by dsimp [shift]; linarith]
        refine ⟨hy_s, ?_⟩
        rw [binaryDigitXor_mem_cell_iff hcx (c_x ^^^ k) (hcell_sub k hk hy_c),
          Nat.xor_comm (c_x ^^^ k) c_x, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        exact hy_c
      · rintro ⟨hy_s, hy_c⟩
        have hy_cell : y ∈ cell k := by
          dsimp only [cell, Set.mem_Ico] at hy_c ⊢
          have h1 : (((c_x ^^^ k) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M =
              ((c_x ^^^ k : ℕ) : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by push_cast; ring
          have h2 : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M =
              (k : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by push_cast; ring
          rw [h1] at hy_c; rw [h2]; dsimp [shift] at hy_c
          exact ⟨by linarith [hy_c.1], by linarith [hy_c.2]⟩
        have haff := binaryDigitXor_eq_affine_on_cell hcx hk hy_cell
        rw [show binaryDigitXor ((c_x : ℝ) / (2 : ℝ) ^ M) y = y + shift by dsimp [shift]; linarith]
        exact ⟨hy_s, hy_cell⟩
    rw [hpre, measure_preimage_add_right]
  rw [Finset.sum_congr rfl hshift]
  refine Finset.sum_nbij (fun k ↦ c_x ^^^ k)
    (fun k hk ↦ Finset.mem_range.mpr (Nat.xor_lt_two_pow hcx (Finset.mem_range.mp hk)))
    (fun k₁ _ k₂ _ heq ↦ by simpa [← Nat.xor_assoc] using congrArg (c_x ^^^ ·) heq)
    (fun k hk ↦ ⟨c_x ^^^ k, Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Nat.xor_lt_two_pow hcx (Finset.mem_range.mp hk))),
      by simp [← Nat.xor_assoc]⟩)
    fun _ _ ↦ rfl

/-- For every $x \in \mathbb{R}$, the base-$2$ digital shift `binaryDigitXor x` preserves uniform
Lebesgue measure on $[0, 1]$. -/
theorem measurePreserving_binaryDigitXor (x : ℝ) :
    MeasurePreserving (binaryDigitXor x)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hmeas := measurable_binaryDigitXor x
  refine ⟨hmeas, ?_⟩
  set μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := isProb_volume_Icc
  have : IsProbabilityMeasure (Measure.map (binaryDigitXor x) μ) := isProb_map_of_meas hmeas
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have happrox : ∀ M : ℕ, ∃ xM : ℝ, IsDyadicBounded M xM ∧
      ∀ y : ℝ, |binaryDigitXor x y - binaryDigitXor xM y| ≤ 1 / (2 : ℝ) ^ M := by
    intro M
    let ξ : ℕ → ℕ := fun r ↦ if r < M then realDigit 2 x r else 0
    have hξ : ∀ r < M, ξ r < 2 := fun r hr ↦ by
      simp only [ξ, hr, ↓reduceIte]; exact realDigit_lt (b := 2) (by omega) x r
    let xM : ℝ := ∑ r ∈ Finset.range M, (ξ r : ℝ) / (2 : ℝ) ^ (r + 1)
    have hdig : ∀ r, realDigit 2 xM r = ξ r :=
      realDigit_sum_b_adic (b := 2) (by omega) ξ hξ fun r hr ↦ by simp [ξ, Nat.not_lt.mpr hr]
    have hxM : IsDyadicBounded M xM := isDyadicBounded_iff.mpr
      ⟨sum_b_adic_mem_Ico (b := 2) (by omega) ξ hξ,
        fun r hr ↦ by rw [hdig]; simp [ξ, Nat.not_lt.mpr hr]⟩
    refine ⟨xM, hxM, fun y ↦ ?_⟩
    let d₁ : ℕ → ℕ := fun r ↦ (realDigit 2 x r + realDigit 2 y r) % 2
    let d₂ : ℕ → ℕ := fun r ↦ (realDigit 2 xM r + realDigit 2 y r) % 2
    have hd₁ : ∀ r, d₁ r < 2 := fun _ ↦ Nat.mod_lt _ (by omega)
    have hd₂ : ∀ r, d₂ r < 2 := fun _ ↦ Nat.mod_lt _ (by omega)
    have hf₁ : Summable fun r ↦ (d₁ r : ℝ) / (2 : ℝ) ^ (r + 1) := summable_two_adic d₁ hd₁
    have hf₂ : Summable fun r ↦ (d₂ r : ℝ) / (2 : ℝ) ^ (r + 1) := summable_two_adic d₂ hd₂
    have hhead : ∑ r ∈ Finset.range M, (d₁ r : ℝ) / (2 : ℝ) ^ (r + 1) =
        ∑ r ∈ Finset.range M, (d₂ r : ℝ) / (2 : ℝ) ^ (r + 1) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_range] at hr; dsimp [d₁, d₂]; rw [hdig r]; simp [ξ, hr]
    have hdiff : binaryDigitXor x y - binaryDigitXor xM y =
        (∑' r : ℕ, (d₁ (r + M) : ℝ) / (2 : ℝ) ^ (r + M + 1)) -
          (∑' r : ℕ, (d₂ (r + M) : ℝ) / (2 : ℝ) ^ (r + M + 1)) := by
      rw [binaryDigitXor_def, binaryDigitXor_def, ← hf₁.sum_add_tsum_nat_add M,
        ← hf₂.sum_add_tsum_nat_add M, hhead]; ring
    have ht1_nn : 0 ≤ ∑' r : ℕ, (d₁ (r + M) : ℝ) / (2 : ℝ) ^ (r + M + 1) :=
      tsum_nonneg fun _ ↦ by positivity
    have ht2_nn : 0 ≤ ∑' r : ℕ, (d₂ (r + M) : ℝ) / (2 : ℝ) ^ (r + M + 1) :=
      tsum_nonneg fun _ ↦ by positivity
    have ht1_le := tsum_b_adic_tail_le (b := 2) (by omega) M d₁ hd₁
    have ht2_le := tsum_b_adic_tail_le (b := 2) (by omega) M d₂ hd₂
    simp only [Nat.cast_ofNat] at ht1_le ht2_le
    rw [hdiff, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  have hlo : ∀ M : ℕ, μ (Set.Iic (a - 1 / (2 : ℝ) ^ M)) ≤ μ (binaryDigitXor x ⁻¹' Set.Iic a) := by
    intro M; obtain ⟨xM, hxM, hclose⟩ := happrox M
    rw [← (measurePreserving_binaryDigitXor_of_isDyadicBounded hxM).measure_preimage
      measurableSet_Iic.nullMeasurableSet]
    exact measure_mono fun y hy ↦ by
      simp only [Set.mem_preimage, Set.mem_Iic] at hy ⊢; linarith [(abs_sub_le_iff.mp (hclose y)).1]
  have hhi : ∀ M : ℕ, μ (binaryDigitXor x ⁻¹' Set.Iic a) ≤ μ (Set.Iic (a + 1 / (2 : ℝ) ^ M)) := by
    intro M; obtain ⟨xM, hxM, hclose⟩ := happrox M
    rw [← (measurePreserving_binaryDigitXor_of_isDyadicBounded hxM).measure_preimage
      measurableSet_Iic.nullMeasurableSet]
    exact measure_mono fun y hy ↦ by
      simp only [Set.mem_preimage, Set.mem_Iic] at hy ⊢; linarith [(abs_sub_le_iff.mp (hclose y)).2]
  have hpow : Filter.Tendsto (fun M : ℕ ↦ 1 / (2 : ℝ) ^ M) Filter.atTop (nhds 0) := by
    simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
  have hcont : Continuous (fun t : ℝ ↦ ENNReal.ofReal (min t 1)) :=
    ENNReal.continuous_ofReal.comp (continuous_id.min continuous_const)
  have htend_lo : Filter.Tendsto (fun M : ℕ ↦ μ (Set.Iic (a - 1 / (2 : ℝ) ^ M)))
      Filter.atTop (nhds (μ (Set.Iic a))) := by
    simp_rw [μ, volume_restrict_Icc_Iic]
    exact (hcont.tendsto a).comp (by simpa using tendsto_const_nhds.sub hpow)
  have htend_hi : Filter.Tendsto (fun M : ℕ ↦ μ (Set.Iic (a + 1 / (2 : ℝ) ^ M)))
      Filter.atTop (nhds (μ (Set.Iic a))) := by
    simp_rw [μ, volume_restrict_Icc_Iic]
    exact (hcont.tendsto a).comp (by simpa using tendsto_const_nhds.add hpow)
  exact le_antisymm
    (ge_of_tendsto htend_hi (Filter.Eventually.of_forall hhi))
    (le_of_tendsto htend_lo (Filter.Eventually.of_forall hlo))

/-- For any dyadic-bounded vector $x \in [0, 1)^d$, `binaryDigitXorVec x` preserves
`ProbabilityTheory.uniformCubeMeasure d`. -/
theorem measurePreserving_binaryDigitXorVec_of_isDyadicBounded {d M : ℕ} {x : Fin d → ℝ}
    (hx : ∀ j, IsDyadicBounded M (x j)) :
    MeasurePreserving (binaryDigitXorVec x) (uniformCubeMeasure d) (uniformCubeMeasure d) := by
  have hfun : binaryDigitXorVec x = fun Δ j ↦ binaryDigitXor (x j) (Δ j) :=
    funext fun Δ ↦ binaryDigitXorVec_def x Δ
  rw [hfun, uniformCubeMeasure_def]
  exact measurePreserving_pi _ _ fun j ↦ measurePreserving_binaryDigitXor_of_isDyadicBounded (hx j)

/-- For every vector $x \in \mathbb{R}^d$, coordinatewise digital shift `binaryDigitXorVec x`
preserves `ProbabilityTheory.uniformCubeMeasure d`. -/
theorem measurePreserving_binaryDigitXorVec {d : ℕ} (x : Fin d → ℝ) :
    MeasurePreserving (binaryDigitXorVec x) (uniformCubeMeasure d) (uniformCubeMeasure d) := by
  have hfun : binaryDigitXorVec x = fun Δ j ↦ binaryDigitXor (x j) (Δ j) :=
    funext fun Δ ↦ binaryDigitXorVec_def x Δ
  rw [hfun, uniformCubeMeasure_def]
  exact measurePreserving_pi _ _ fun j ↦ measurePreserving_binaryDigitXor (x j)

/-- Unbiasedness of digitally shifted cubature for any deterministic nodes $x$ and
$f \in L^1(\mathcal{U}[0, 1]^d)$. -/
theorem integral_cubatureMean_binaryDigitXorVec_uniformCubeMeasure {d n : ℕ} (hn : 1 ≤ n)
    (x : ℕ → Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (uniformCubeMeasure d)) :
    ∫ Δ, cubatureMean n f (fun i ↦ binaryDigitXorVec (x i) Δ) ∂uniformCubeMeasure d =
      ∫ u, f u ∂uniformCubeMeasure d :=
  integral_cubatureMean_of_measurePreserving hn hf fun i _ ↦
    measurePreserving_binaryDigitXorVec (x i)

/-- Specialization of digital-shift unbiasedness to `digitallyShiftedSeq C`. -/
theorem integral_cubatureMean_digitallyShiftedSeq {d n : ℕ} (hn : 1 ≤ n)
    (C : Fin d → ℕ → ℕ → ZMod 2) {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f (uniformCubeMeasure d)) :
    ∫ Δ, cubatureMean n f (digitallyShiftedSeq C Δ) ∂uniformCubeMeasure d =
      ∫ u, f u ∂uniformCubeMeasure d :=
  integral_cubatureMean_binaryDigitXorVec_uniformCubeMeasure hn (digitalSeq C) hf

/-! ### 3. Linear Matrix Scrambling -/

/-- Predicate stating that an infinite $\mathbb{F}_2$-matrix is unit lower triangular: $1$ on the
diagonal and $0$ strictly above the diagonal. -/
def IsUnitLowerTriangular (L : ℕ → ℕ → ZMod 2) : Prop :=
  (∀ r, L r r = 1) ∧ (∀ r c, r < c → L r c = 0)

@[simp, grind =] lemma isUnitLowerTriangular_iff (L : ℕ → ℕ → ZMod 2) :
    IsUnitLowerTriangular L ↔ (∀ r, L r r = 1) ∧ (∀ r c, r < c → L r c = 0) := by rfl

/-- Left multiplication of base-$2$ generator matrices $C_j$ by lower-triangular scrambling
matrices $L_j$ over $\mathbb{Z}/2\mathbb{Z}$. -/
def linearMatrixScramble {d : ℕ} (L C : Fin d → ℕ → ℕ → ZMod 2) : Fin d → ℕ → ℕ → ZMod 2 :=
  fun j ℓ r ↦ ∑ k ∈ Finset.range (ℓ + 1), L j ℓ k * C j k r

lemma linearMatrixScramble_def {d : ℕ} (L C : Fin d → ℕ → ℕ → ZMod 2) :
    linearMatrixScramble L C =
      fun j ℓ r ↦ ∑ k ∈ Finset.range (ℓ + 1), L j ℓ k * C j k r := by rfl

@[simp, grind =] lemma linearMatrixScramble_apply {d : ℕ} (L C : Fin d → ℕ → ℕ → ZMod 2)
    (j : Fin d) (ℓ r : ℕ) :
    linearMatrixScramble L C j ℓ r = ∑ k ∈ Finset.range (ℓ + 1), L j ℓ k * C j k r := by rfl

/-- Linearly matrix-scrambled and digitally shifted digital sequence
$\boldsymbol{x}_i^{\mathrm{scr\text{-}net}} = (\mathsf{L}\mathsf{C}\boldsymbol{i}) \oplus
\boldsymbol{\Delta}$. -/
noncomputable def scrambledDigitalSeq {d : ℕ} (L C : Fin d → ℕ → ℕ → ZMod 2) (Δ : Fin d → ℝ)
    (i : ℕ) : Fin d → ℝ :=
  binaryDigitXorVec (digitalSeq (linearMatrixScramble L C) i) Δ

lemma scrambledDigitalSeq_def {d : ℕ} (L C : Fin d → ℕ → ℕ → ZMod 2) (Δ : Fin d → ℝ) (i : ℕ) :
    scrambledDigitalSeq L C Δ i = binaryDigitXorVec (digitalSeq (linearMatrixScramble L C) i) Δ :=
  by rfl

@[simp, grind =] lemma scrambledDigitalSeq_apply {d : ℕ} (L C : Fin d → ℕ → ℕ → ZMod 2)
    (Δ : Fin d → ℝ) (i : ℕ) (j : Fin d) :
    scrambledDigitalSeq L C Δ i j =
      binaryDigitXor (digitalSeq (linearMatrixScramble L C) i j) (Δ j) := by
  rw [scrambledDigitalSeq_def, binaryDigitXorVec_apply]

/-- Column-finiteness is preserved when scrambling a column-finite generator family $C$ by a
column-finite matrix family $L$. -/
theorem isFinColSupported_linearMatrixScramble_of_fin {d : ℕ} {L C : Fin d → ℕ → ℕ → ZMod 2}
    (hL : IsFinColSupported L) (hC : IsFinColSupported C) :
    IsFinColSupported (linearMatrixScramble L C) := by
  rw [isFinColSupported_def] at hL hC ⊢
  intro j r; obtain ⟨MC, hMC⟩ := hC j r
  choose ML hML using fun k : ℕ ↦ hL j k
  refine ⟨(Finset.range MC).sup ML, fun ℓ hℓ ↦ ?_⟩
  rw [linearMatrixScramble_apply, Finset.sum_eq_zero]; intro k _
  by_cases hk : k < MC
  · exact mul_eq_zero_of_left
      (hML k ℓ ((Finset.le_sup (f := ML) (Finset.mem_range.mpr hk)).trans hℓ)) _
  · exact mul_eq_zero_of_right _ (hMC k (Nat.not_lt.mp hk))

/-- Linear-algebraic invariance under unit-lower-triangular scrambling: left multiplication by
`L` preserves the $\mathbb{F}_2$-linear independence condition `GenMatrixIndepCond` for every
$m$ and $\boldsymbol{k}$. -/
theorem genMatrixIndepCond_linearMatrixScramble_iff {d : ℕ} {L C : Fin d → ℕ → ℕ → ZMod 2}
    (hL : ∀ j, IsUnitLowerTriangular (L j)) (m : ℕ) (k : Fin d → ℕ) :
    GenMatrixIndepCond (linearMatrixScramble L C) m k ↔ GenMatrixIndepCond C m k := by
  let T : ((Σ j : Fin d, Fin (k j)) → ZMod 2) → ((Σ j : Fin d, Fin (k j)) → ZMod 2) :=
    fun u p ↦ ∑ ℓ : Fin (k p.1), u ⟨p.1, ℓ⟩ * L p.1 ℓ.val p.2.val
  have hT_zero : ∀ u, T u = 0 → u = 0 := by
    intro u hTu
    suffices ∀ (j : Fin d) (t : ℕ) (s : Fin (k j)), k j - s.val ≤ t → u ⟨j, s⟩ = 0 by
      ext ⟨j, s⟩; exact this j (k j - s.val) s le_rfl
    intro j t; induction t with
    | zero => intro s hs; omega
    | succ t ih =>
      intro s hs
      have h0 : ∑ ℓ : Fin (k j), u ⟨j, ℓ⟩ * L j ℓ.val s.val = 0 := congr_fun hTu ⟨j, s⟩
      have hsingle : ∑ ℓ : Fin (k j), u ⟨j, ℓ⟩ * L j ℓ.val s.val = u ⟨j, s⟩ := by
        rw [Finset.sum_eq_single s]
        · rw [(hL j).1 s.val, mul_one]
        · intro ℓ _ hne
          rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
          · rw [(hL j).2 ℓ.val s.val hlt, mul_zero]
          · rw [ih ℓ (by omega), zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ s))
      exact hsingle.symm.trans h0
  have hT_sub : ∀ u₁ u₂, T (u₁ - u₂) = T u₁ - T u₂ := fun u₁ u₂ ↦ by
    ext p; simp only [T, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hT_surj : Function.Surjective T := Finite.injective_iff_surjective.mp fun u₁ u₂ heq ↦
    sub_eq_zero.mp <| hT_zero (u₁ - u₂) (by rw [hT_sub, heq, sub_self])
  have hT_sum : ∀ (u : (Σ j : Fin d, Fin (k j)) → ZMod 2) (c : Fin m),
      ∑ p, u p * linearMatrixScramble L C p.1 p.2.val c.val =
        ∑ p, T u p * C p.1 p.2.val c.val := fun u c ↦ by
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrow : ∀ ℓ : Fin (k j), linearMatrixScramble L C j ℓ.val c.val =
        ∑ s : Fin (k j), L j ℓ.val s.val * C j s.val c.val := fun ℓ ↦ by
      rw [linearMatrixScramble_apply, Fin.sum_univ_eq_sum_range (fun s ↦ L j ℓ.val s * C j s c.val)]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt ℓ.isLt)) fun s _ hs ↦ ?_
      rw [Finset.mem_range, not_lt] at hs; rw [(hL j).2 ℓ.val s (by omega), zero_mul]
    simp_rw [hrow, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [T, Finset.sum_mul]
  simp only [genMatrixIndepCond_def, Fintype.linearIndependent_iff]
  refine ⟨fun hLC w hw ↦ ?_, fun hC u hu ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hT_surj w
    have hu : ∑ p, u p • genMatrixRows (linearMatrixScramble L C) m k p = 0 := by
      ext c
      have hwc : ∑ p, T u p * C p.1 p.2.val c.val = 0 := by
        simpa [Finset.sum_apply, genMatrixRows_apply] using congr_fun hw c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, genMatrixRows_apply, Pi.zero_apply]
      rw [hT_sum u c, hwc]
    have hu0 := hLC u hu; intro p; simp [T, hu0]
  · have hTu : ∑ p, T u p • genMatrixRows C m k p = 0 := by
      ext c
      have huc : ∑ p, u p * linearMatrixScramble L C p.1 p.2.val c.val = 0 := by
        simpa [Finset.sum_apply, genMatrixRows_apply] using congr_fun hu c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, genMatrixRows_apply, Pi.zero_apply]
      rw [← hT_sum u c, huc]
    exact congr_fun (hT_zero u (funext (hC (T u) hTu)))

/-- Invariance of the digital $(t, m, d)$-net property under unit-lower-triangular linear matrix
scrambling. -/
theorem isDigitalTMDNet_linearMatrixScramble_iff {d t m : ℕ} {L C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (hLC : IsFinColSupported (linearMatrixScramble L C))
    (hL : ∀ j, IsUnitLowerTriangular (L j)) :
    IsDigitalTMDNet t m (linearMatrixScramble L C) ↔ IsDigitalTMDNet t m C := by
  by_cases htm : t ≤ m
  · rw [isDigitalTMDNet_iff_genMatrixIndepCond hLC htm,
      isDigitalTMDNet_iff_genMatrixIndepCond hC htm]
    simp_rw [genMatrixIndepCond_linearMatrixScramble_iff hL]
  · simp only [isDigitalTMDNet_def, isTMDNet_def, htm, false_and]

/-- Combining unit-lower-triangular linear matrix scrambling with any digital shift
$\boldsymbol{\Delta} \in [0, 1)^d$ preserves the $(t, m, d)$-net property in both directions,
leaving the $t$-value unaltered. -/
theorem isTMDNet_scrambledDigitalSeq_iff {d t m : ℕ} {L C : Fin d → ℕ → ℕ → ZMod 2}
    (hC : IsFinColSupported C) (hLC : IsFinColSupported (linearMatrixScramble L C))
    (hL : ∀ j, IsUnitLowerTriangular (L j))
    {Δ : Fin d → ℝ} (hΔ : Δ ∈ MeasureTheory.unitCube d) :
    IsTMDNet t m (fun i : Fin (2 ^ m) ↦ scrambledDigitalSeq L C Δ i.val) ↔
      IsDigitalTMDNet t m C :=
  (isTMDNet_digitallyShiftedSeq_iff hLC hΔ).trans
    (isDigitalTMDNet_linearMatrixScramble_iff hC hLC hL)

/-- Unbiasedness of linearly matrix-scrambled and digitally shifted digital sequences for any
$f \in L^1(\mathcal{U}[0, 1]^d)$. -/
theorem integral_cubatureMean_scrambledDigitalSeq {d n : ℕ} (hn : 1 ≤ n)
    (L C : Fin d → ℕ → ℕ → ZMod 2) {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f (uniformCubeMeasure d)) :
    ∫ Δ, cubatureMean n f (scrambledDigitalSeq L C Δ) ∂uniformCubeMeasure d =
      ∫ u, f u ∂uniformCubeMeasure d :=
  integral_cubatureMean_digitallyShiftedSeq hn (linearMatrixScramble L C) hf

/-! ### 4. Generalized Van der Corput and Randomized Halton Sequences -/

/-- Generalized base-$b$ van der Corput radical inverse $\phi_b^\Sigma(i)$ under digit
permutations $\Sigma = (\sigma_r)_{r \ge 0}$ of $\mathrm{Fin}\,b$ (taking value $0$ for
$b \le 1$). -/
noncomputable def genRadicalInverse (b : ℕ) (σ : ℕ → Equiv.Perm (Fin b)) (i : ℕ) : ℝ :=
  if hb : 1 < b then
    ∑' r : ℕ, ((σ r ⟨digit b i r, digit_lt (by omega) i r⟩).val : ℝ) / (b : ℝ) ^ (r + 1)
  else 0

lemma genRadicalInverse_def (b : ℕ) (σ : ℕ → Equiv.Perm (Fin b)) (i : ℕ) :
    genRadicalInverse b σ i =
      if hb : 1 < b then
        ∑' r : ℕ, ((σ r ⟨digit b i r, digit_lt (by omega) i r⟩).val : ℝ) / (b : ℝ) ^ (r + 1)
      else 0 := by rfl

lemma genRadicalInverse_of_one_lt {b : ℕ} (hb : 1 < b) (σ : ℕ → Equiv.Perm (Fin b)) (i : ℕ) :
    genRadicalInverse b σ i =
      ∑' r : ℕ, ((σ r ⟨digit b i r, digit_lt (by omega) i r⟩).val : ℝ) / (b : ℝ) ^ (r + 1) := by
  rw [genRadicalInverse_def, dite_eq_left hb]

lemma genRadicalInverse_of_le_one {b : ℕ} (hb : b ≤ 1) (σ : ℕ → Equiv.Perm (Fin b)) (i : ℕ) :
    genRadicalInverse b σ i = 0 := by
  rw [genRadicalInverse_def, dite_eq_right (by omega)]

/-- Generalized $d$-dimensional Halton sequence with bases $b$ and coordinatewise permutation
sequences $\sigma$. -/
noncomputable def genHaltonSeq {d : ℕ} (b : Fin d → ℕ)
    (σ : (j : Fin d) → ℕ → Equiv.Perm (Fin (b j))) (i : ℕ) : Fin d → ℝ :=
  fun j ↦ genRadicalInverse (b j) (σ j) i

lemma genHaltonSeq_def {d : ℕ} (b : Fin d → ℕ)
    (σ : (j : Fin d) → ℕ → Equiv.Perm (Fin (b j))) (i : ℕ) :
    genHaltonSeq b σ i = fun j ↦ genRadicalInverse (b j) (σ j) i := by rfl

@[simp, grind =] lemma genHaltonSeq_apply {d : ℕ} (b : Fin d → ℕ)
    (σ : (j : Fin d) → ℕ → Equiv.Perm (Fin (b j))) (i : ℕ) (j : Fin d) :
    genHaltonSeq b σ i j = genRadicalInverse (b j) (σ j) i := by rfl

/-- Choosing the identity permutation at every digit recovers the ordinary van der Corput
sequence `radicalInverse b`. -/
theorem genRadicalInverse_one_eq (b i : ℕ) :
    genRadicalInverse b (fun _ ↦ 1) i = radicalInverse b i := by
  by_cases hb : 1 < b
  · rw [genRadicalInverse_of_one_lt hb, radicalInverse_eq_tsum_digit hb]; simp
  · rw [genRadicalInverse_of_le_one (by omega), radicalInverse_of_le_one (by omega)]

/-- Choosing identity permutations in every coordinate recovers `haltonSeqWithBases b`. -/
theorem genHaltonSeq_one_eq {d : ℕ} (b : Fin d → ℕ) (i : ℕ) :
    genHaltonSeq b (fun _ _ ↦ 1) i = haltonSeqWithBases b i := by
  ext j; rw [genHaltonSeq_apply, haltonSeqWithBases_apply]; exact genRadicalInverse_one_eq (b j) i

/-- Cyclic-shift permutations $\sigma_r(a) = a + \delta_r \pmod{b}$ realize a base-$b$ digitwise
shift of the van der Corput sequence. -/
theorem genRadicalInverse_addRight {b : ℕ} [NeZero b] (hb : 1 < b) (δ : ℕ → Fin b) (i : ℕ) :
    genRadicalInverse b (fun r ↦ Equiv.addRight (δ r)) i =
      ∑' r : ℕ, (((digit b i r + (δ r).val) % b : ℕ) : ℝ) / (b : ℝ) ^ (r + 1) := by
  rw [genRadicalInverse_of_one_lt hb]; exact tsum_congr fun r ↦ by simp [Fin.val_add]

/-- In base $2$, cyclic-shift permutations with digits of $\Delta$ coincide with
`binaryDigitXor (radicalInverse 2 i) Δ`. -/
theorem genRadicalInverse_two_addRight_eq_binaryDigitXor (Δ : ℝ) (i : ℕ) :
    genRadicalInverse 2
        (fun r ↦ Equiv.addRight (⟨realDigit 2 Δ r, realDigit_lt (by omega) Δ r⟩ : Fin 2)) i =
      binaryDigitXor (radicalInverse 2 i) Δ := by
  rw [genRadicalInverse_addRight (by omega), binaryDigitXor_def]
  exact tsum_congr fun r ↦ by rw [realDigit_radicalInverse (by omega) i r]; norm_num

/-- Discrete measurable space on the finite symmetric group `Equiv.Perm (Fin b)`. -/
scoped instance instMeasurableSpacePermFin (b : ℕ) : MeasurableSpace (Equiv.Perm (Fin b)) := ⊤

/-- Every subset of `Equiv.Perm (Fin b)` is measurable under `instMeasurableSpacePermFin`. -/
scoped instance instDiscreteMeasurableSpacePermFin (b : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin b)) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `Equiv.Perm (Fin b)`. -/
noncomputable def uniformPermMeasure (b : ℕ) : Measure (Equiv.Perm (Fin b)) :=
  (Fintype.card (Equiv.Perm (Fin b)) : ℝ≥0∞)⁻¹ • Measure.count

lemma uniformPermMeasure_def (b : ℕ) :
    uniformPermMeasure b = (Fintype.card (Equiv.Perm (Fin b)) : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `uniformPermMeasure b` is a probability measure for every $b \in \mathbb{N}$. -/
instance instIsProbabilityMeasureUniformPermMeasure (b : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure b) := by
  constructor
  rw [uniformPermMeasure_def, smul_apply, smul_eq_mul,
    show (Set.univ : Set (Equiv.Perm (Fin b))) = (Finset.univ : Finset (Equiv.Perm (Fin b))) by
      simp, Measure.count_apply_finset' MeasurableSet.of_discrete, Finset.card_univ]
  have hpos : 0 < Fintype.card (Equiv.Perm (Fin b)) := Fintype.card_pos
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)

/-- Infinite product probability measure of i.i.d. uniform permutations of `Fin b`. -/
noncomputable def uniformPermSeqMeasure (b : ℕ) : Measure (ℕ → Equiv.Perm (Fin b)) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformPermMeasure b

lemma uniformPermSeqMeasure_def (b : ℕ) :
    uniformPermSeqMeasure b = Measure.infinitePi fun _ : ℕ ↦ uniformPermMeasure b := by rfl

/-- `uniformPermSeqMeasure b` is a probability measure for every $b \in \mathbb{N}$. -/
instance instIsProbabilityMeasureUniformPermSeqMeasure (b : ℕ) :
    IsProbabilityMeasure (uniformPermSeqMeasure b) := by
  rw [uniformPermSeqMeasure_def]; infer_instance

/-- Joint product probability measure over $d$ independent sequences of i.i.d. uniform digit
permutations for a randomized Halton sequence. -/
noncomputable def uniformHaltonPermMeasure {d : ℕ} (b : Fin d → ℕ) :
    Measure ((j : Fin d) → ℕ → Equiv.Perm (Fin (b j))) :=
  Measure.pi fun j : Fin d ↦ uniformPermSeqMeasure (b j)

lemma uniformHaltonPermMeasure_def {d : ℕ} (b : Fin d → ℕ) :
    uniformHaltonPermMeasure b = Measure.pi fun j : Fin d ↦ uniformPermSeqMeasure (b j) := by rfl

/-- `uniformHaltonPermMeasure b` is a probability measure. -/
instance instIsProbabilityMeasureUniformHaltonPermMeasure {d : ℕ} (b : Fin d → ℕ) :
    IsProbabilityMeasure (uniformHaltonPermMeasure b) := by
  rw [uniformHaltonPermMeasure_def]; infer_instance

private lemma uniformPermMeasure_eval_eq {b : ℕ} (x y : Fin b) :
    uniformPermMeasure b {π : Equiv.Perm (Fin b) | π x = y} = (b : ℝ≥0∞)⁻¹ := by
  classical
  have hcard_eq : ∀ y₁ y₂ : Fin b,
      (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π x = y₁).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π x = y₂).card := fun y₁ y₂ ↦ by
    refine Finset.card_bij (fun π _ ↦ Equiv.swap y₁ y₂ * π)
      (fun π hπ ↦ by rw [Finset.mem_filter] at hπ ⊢
                     exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hπ.2]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h) fun π hπ ↦ by
        rw [Finset.mem_filter] at hπ
        exact ⟨Equiv.swap y₁ y₂ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [Equiv.Perm.mul_apply, hπ.2]⟩, by simp [← mul_assoc]⟩
  set c : ℕ := (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π x = y).card
  have hsum : b * c = Fintype.card (Equiv.Perm (Fin b)) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin b) ↦ π x)
      (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_univ, Finset.sum_congr rfl fun y' _ ↦ hcard_eq y' y, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfib
    exact hfib.symm
  have hb_ne : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt).ne'
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mul_pos_left (hsum ▸ Fintype.card_pos)).ne'
  have hset : {π : Equiv.Perm (Fin b) | π x = y} =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π x = y) : Set (Equiv.Perm (Fin b))) := by
    ext π; simp
  rw [uniformPermMeasure_def, smul_apply, smul_eq_mul, hset,
    Measure.count_apply_finset' MeasurableSet.of_discrete, ← hsum, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hb_ne) (Or.inl (ENNReal.natCast_ne_top b)), mul_assoc,
    ENNReal.inv_mul_cancel hc_ne (ENNReal.natCast_ne_top c), mul_one]

/-- Under i.i.d. uniform digit permutations, every node `genRadicalInverse b σ i` ($b > 1$) is
uniformly distributed on $[0, 1]$. -/
theorem measurePreserving_genRadicalInverse {b : ℕ} (hb : 1 < b) (i : ℕ) :
    MeasurePreserving (fun σ ↦ genRadicalInverse b σ i)
      (uniformPermSeqMeasure b) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let d : ℕ → Fin b := fun r ↦ ⟨digit b i r, digit_lt (by omega) i r⟩
  let g : (ℕ → Equiv.Perm (Fin b)) → ℝ := fun σ ↦ genRadicalInverse b σ i
  have hmeas : Measurable g := by
    have hlim : ∀ σ, Filter.Tendsto
        (fun N : ℕ ↦ ∑ r ∈ Finset.range N, ((σ r (d r)).val : ℝ) / (b : ℝ) ^ (r + 1))
        Filter.atTop (nhds (g σ)) := fun σ ↦ by
      simp only [g, genRadicalInverse_of_one_lt hb]
      exact (summable_b_adic hb (fun r ↦ (σ r (d r)).val) fun r ↦ (σ r (d r)).isLt).hasSum
        |>.tendsto_sum_nat
    refine measurable_of_tendsto_metrizable (fun N ↦ ?_) (tendsto_pi_nhds.mpr hlim)
    refine Finset.measurable_sum _ fun r _ ↦ ?_
    exact (Measurable.of_discrete
      (f := fun π : Equiv.Perm (Fin b) ↦ ((π (d r)).val : ℝ) / (b : ℝ) ^ (r + 1))).comp
      (measurable_pi_apply r)
  refine ⟨hmeas, ?_⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProb_volume_Icc
  have : IsProbabilityMeasure (Measure.map g (uniformPermSeqMeasure b)) := isProb_map_of_meas hmeas
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hg_bounds : ∀ σ, 0 ≤ g σ ∧ g σ ≤ 1 := fun σ ↦ by
    simp only [g, genRadicalInverse_of_one_lt hb]
    exact ⟨tsum_nonneg fun _ ↦ by positivity,
      by simpa using tsum_b_adic_tail_le hb 0 (fun r ↦ (σ r (d r)).val) fun r ↦ (σ r (d r)).isLt⟩
  by_cases ha0 : a < 0
  · have hempty : g ⁻¹' Set.Iic a = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦
      not_le.mpr ha0 ((hg_bounds σ).1.trans hσ)
    rw [hempty, measure_empty, volume_restrict_Icc_Iic, min_eq_left (by linarith),
      ENNReal.ofReal_eq_zero.mpr ha0.le]
  · push Not at ha0
    by_cases ha1 : 1 ≤ a
    · have huniv : g ⁻¹' Set.Iic a = Set.univ := Set.eq_univ_iff_forall.mpr fun σ ↦
        (hg_bounds σ).2.trans ha1
      rw [huniv, measure_univ, volume_restrict_Icc_Iic, min_eq_right ha1, ENNReal.ofReal_one]
    · push Not at ha1
      have hbounds : ∀ M : ℕ,
          ENNReal.ofReal (a - 1 / (b : ℝ) ^ M) ≤ uniformPermSeqMeasure b (g ⁻¹' Set.Iic a) ∧
          uniformPermSeqMeasure b (g ⁻¹' Set.Iic a) ≤ ENNReal.ofReal (a + 1 / (b : ℝ) ^ M) := by
        intro M
        have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        let K : ℕ := ⌊a * (b : ℝ) ^ M⌋₊
        have hK_lt : K < b ^ M := (Nat.floor_lt (by positivity)).mpr <| by
          calc a * (b : ℝ) ^ M < 1 * (b : ℝ) ^ M := mul_lt_mul_of_pos_right ha1 (by positivity)
            _ = ((b ^ M : ℕ) : ℝ) := by push_cast; ring
        let cyl : ℕ → Set (ℕ → Equiv.Perm (Fin b)) := fun c ↦
          Set.pi (Finset.range M) fun r ↦ {π | (π (d r)).val = digit b c (M - 1 - r)}
        have hcyl_meas : ∀ c, MeasurableSet (cyl c) := fun _ ↦
          MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
        have hcyl_disj : Set.PairwiseDisjoint (Finset.range (b ^ M) : Set ℕ) cyl := by
          intro c₁ hc₁ c₂ hc₂ hne; rw [Finset.mem_coe, Finset.mem_range] at hc₁ hc₂
          refine Set.disjoint_left.mpr fun σ h₁ h₂ ↦ hne <| nat_eq_of_digit_eq hb fun j ↦ ?_
          by_cases hj : j < M
          · have hr : M - 1 - j ∈ (Finset.range M : Set ℕ) :=
              Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            have e1 := h₁ (M - 1 - j) hr; have e2 := h₂ (M - 1 - j) hr
            simp only [Set.mem_ofPred_eq, show M - 1 - (M - 1 - j) = j by omega] at e1 e2
            exact e1.symm.trans e2
          · push Not at hj
            rw [digit_eq_zero_of_lt (hc₁.trans_le (Nat.pow_le_pow_right (by omega) hj)),
              digit_eq_zero_of_lt (hc₂.trans_le (Nat.pow_le_pow_right (by omega) hj))]
        have hcyl_vol : ∀ c < b ^ M,
            uniformPermSeqMeasure b (cyl c) = ENNReal.ofReal (1 / (b : ℝ) ^ M) := fun c _ ↦ by
          rw [uniformPermSeqMeasure_def,
            Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
          have hterm : ∀ r ∈ Finset.range M,
              uniformPermMeasure b
                {π : Equiv.Perm (Fin b) | (π (d r)).val = digit b c (M - 1 - r)} =
                  (b : ℝ≥0∞)⁻¹ := fun r _ ↦ by
            have hset : {π : Equiv.Perm (Fin b) | (π (d r)).val = digit b c (M - 1 - r)} =
                {π : Equiv.Perm (Fin b) |
                  π (d r) = ⟨digit b c (M - 1 - r), digit_lt (by omega) c _⟩} := by
              ext π; simp [Fin.ext_iff]
            rw [hset, uniformPermMeasure_eval_eq]
          rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, one_div, ← inv_pow,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hbpos,
            ENNReal.ofReal_natCast]
        have hcyl_val : ∀ {c : ℕ}, c < b ^ M → ∀ {σ}, σ ∈ cyl c →
            (c : ℝ) / (b : ℝ) ^ M ≤ g σ ∧ g σ ≤ (c : ℝ) / (b : ℝ) ^ M + 1 / (b : ℝ) ^ M := by
          intro c hc σ hσ
          have hsplit := (summable_b_adic hb (fun r ↦ (σ r (d r)).val)
            fun r ↦ (σ r (d r)).isLt).sum_add_tsum_nat_add M
          have hhead : ∑ r ∈ Finset.range M, ((σ r (d r)).val : ℝ) / (b : ℝ) ^ (r + 1) =
              (c : ℝ) / (b : ℝ) ^ M := by
            rw [← sum_reversed_digit hb hc]
            exact Finset.sum_congr rfl fun r hr ↦ by
              have hmem := hσ r (Finset.mem_coe.mpr hr); simp only [Set.mem_ofPred_eq] at hmem
              rw [hmem]
          have htail_nn : 0 ≤ ∑' r : ℕ,
              ((σ (r + M) (d (r + M))).val : ℝ) / (b : ℝ) ^ (r + M + 1) :=
            tsum_nonneg fun _ ↦ by positivity
          have htail_le := tsum_b_adic_tail_le hb M (fun r ↦ (σ r (d r)).val)
            fun r ↦ (σ r (d r)).isLt
          have hg_eq : g σ = (c : ℝ) / (b : ℝ) ^ M +
              ∑' r : ℕ, ((σ (r + M) (d (r + M))).val : ℝ) / (b : ℝ) ^ (r + M + 1) := by
            simp only [g, genRadicalInverse_of_one_lt hb]; rw [← hsplit, hhead]
          exact ⟨by linarith, by linarith⟩
        have hlo_sub : (⋃ c ∈ Finset.range K, cyl c) ⊆ g ⁻¹' Set.Iic a := by
          intro σ hσ; simp only [Set.mem_iUnion, Finset.mem_range] at hσ
          obtain ⟨c, hcK, hσc⟩ := hσ
          have hc1 : ((c + 1 : ℕ) : ℝ) ≤ a * (b : ℝ) ^ M :=
            (show ((c + 1 : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast hcK).trans
              (Nat.floor_le (by positivity))
          exact (hcyl_val (hcK.trans hK_lt) hσc).2.trans <| by
            rw [← add_div, div_le_iff₀ (by positivity)]
            simpa [Nat.cast_add, Nat.cast_one] using hc1
        have hhi_sub : g ⁻¹' Set.Iic a ⊆ ⋃ c ∈ Finset.range (K + 1), cyl c := by
          intro σ hσ
          let c : ℕ := ∑ j ∈ Finset.range M, (σ (M - 1 - j) (d (M - 1 - j))).val * b ^ j
          have hc_lt : c < b ^ M := sum_lt_pow_of_digits_lt (by omega) fun j _ ↦ (σ _ _).isLt
          have hσc : σ ∈ cyl c := fun r hr ↦ by
            rw [Finset.mem_coe, Finset.mem_range] at hr
            simp only [Set.mem_ofPred_eq, c,
              digit_sum_mul_pow (by omega) (fun j _ ↦ (σ _ _).isLt) (show M - 1 - r < M by omega),
              show M - 1 - (M - 1 - r) = r by omega]
          have hc_le_K : c ≤ K := Nat.le_floor ((div_le_iff₀ (by positivity)).mp
            ((hcyl_val hc_lt hσc).1.trans hσ))
          exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_range.mpr (Nat.lt_succ_of_le hc_le_K), hσc⟩
        have hvol_range : ∀ N ≤ b ^ M,
            uniformPermSeqMeasure b (⋃ c ∈ Finset.range N, cyl c) =
              ENNReal.ofReal ((N : ℝ) / (b : ℝ) ^ M) := fun N hN ↦ by
          rw [measure_biUnion_finset
            (hcyl_disj.subset (Finset.coe_subset.mpr (Finset.range_mono hN)))
            (fun c _ ↦ hcyl_meas c),
            Finset.sum_congr rfl fun c hc ↦ hcyl_vol c ((Finset.mem_range.mp hc).trans_le hN),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_one_div]
        refine ⟨?_, ?_⟩
        · have h1 : a - 1 / (b : ℝ) ^ M ≤ (K : ℝ) / (b : ℝ) ^ M := by
            rw [le_div_iff₀ (by positivity), sub_mul, one_div_mul_cancel (by positivity)]
            linarith [(Nat.lt_floor_add_one (a * (b : ℝ) ^ M)).le]
          exact (ENNReal.ofReal_le_ofReal h1).trans
            ((hvol_range K hK_lt.le).symm.trans_le (measure_mono hlo_sub))
        · have h2 : ((K + 1 : ℕ) : ℝ) / (b : ℝ) ^ M ≤ a + 1 / (b : ℝ) ^ M := by
            rw [Nat.cast_add, Nat.cast_one, add_div]
            gcongr; exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
          exact ((measure_mono hhi_sub).trans_eq (hvol_range (K + 1) hK_lt)).trans
            (ENNReal.ofReal_le_ofReal h2)
      have hpow : Filter.Tendsto (fun M : ℕ ↦ 1 / (b : ℝ) ^ M) Filter.atTop (nhds 0) := by
        simp_rw [one_div, ← inv_pow]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hb))
      have hlo_lim : Filter.Tendsto (fun M : ℕ ↦ a - 1 / (b : ℝ) ^ M) Filter.atTop (nhds a) := by
        simpa using tendsto_const_nhds.sub hpow
      have hhi_lim : Filter.Tendsto (fun M : ℕ ↦ a + 1 / (b : ℝ) ^ M) Filter.atTop (nhds a) := by
        simpa using tendsto_const_nhds.add hpow
      rw [volume_restrict_Icc_Iic, min_eq_left ha1.le]
      exact le_antisymm
        (ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto a).comp hhi_lim)
          (Filter.Eventually.of_forall fun M ↦ (hbounds M).2))
        (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto a).comp hlo_lim)
          (Filter.Eventually.of_forall fun M ↦ (hbounds M).1))

/-- Under independent uniform digit permutations across coordinates, every $d$-dimensional
randomized Halton node `genHaltonSeq b σ i` has law `ProbabilityTheory.uniformCubeMeasure d`. -/
theorem measurePreserving_genHaltonSeq {d : ℕ} {b : Fin d → ℕ} (hb : ∀ j, 1 < b j) (i : ℕ) :
    MeasurePreserving (fun σ ↦ genHaltonSeq b σ i)
      (uniformHaltonPermMeasure b) (uniformCubeMeasure d) := by
  have hfun : (fun σ ↦ genHaltonSeq b σ i) = fun σ j ↦ genRadicalInverse (b j) (σ j) i :=
    funext fun σ ↦ genHaltonSeq_def b σ i
  rw [hfun, uniformHaltonPermMeasure_def, uniformCubeMeasure_def]
  exact measurePreserving_pi _ _ fun j ↦ measurePreserving_genRadicalInverse (hb j) i

/-- Unbiasedness of randomized Halton cubature for $n \ge 1$, bases $b_j > 1$, and
$f \in L^1(\mathcal{U}[0, 1]^d)$. -/
theorem integral_cubatureMean_genHaltonSeq {d n : ℕ} (hn : 1 ≤ n) {b : Fin d → ℕ}
    (hb : ∀ j, 1 < b j) {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (uniformCubeMeasure d)) :
    ∫ σ, cubatureMean n f (genHaltonSeq b σ) ∂uniformHaltonPermMeasure b =
      ∫ u, f u ∂uniformCubeMeasure d :=
  integral_cubatureMean_of_measurePreserving hn hf fun i _ ↦ measurePreserving_genHaltonSeq hb i

end Papers.arxiv_2502_03644
