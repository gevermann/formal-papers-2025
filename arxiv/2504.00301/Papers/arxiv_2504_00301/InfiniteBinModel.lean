module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Analysis.Subadditive.Basic
public import TauCeti.Probability.Process.MarkovChain
public import Papers.arxiv_2504_00301.BinDynamics
public import Papers.arxiv_2504_00301.FrontSpeed

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete Infinite Bin Model, Subadditive Speed, and Hydrodynamic Conjecture

This module formalizes Subsection 1.1 (`\label{subsec:IBMLBM}`, `main.tex` lines 141–180) of
`arXiv:2504.00301` under standard Lean axioms:

1. **Discrete infinite bin configurations (`IBMConfig`)**: configurations on $\mathbb{Z}$ with a
   front bin and infinitely many particles (`IsAdmissibleIBMConfig`, `IBMConfig`), front
   `IBMConfig.front`, tail count `IBMConfig.tailSum`, shift `shiftIBM`, and `ibmBaseConfig`.
2. **Cursor and step dynamics**: `ibmCursor`, `ibmStep`, front evolution, tail-sum monotonicity
   coupling (`ibmStep_tailSum_mono`), and shift equivariance (`ibmStep_shiftIBM`).
3. **Markov kernel and path law**: `ibmKernel`, `ibmLaw` (`TauCeti.Probability.markovChainLaw`),
   product noise law `ibmNoiseLaw`, and trajectory coupling `hasLaw_ibmTraj_eq_ibmLaw`.
4. **Superadditivity and linear speed**: `subadditive_neg_ibmBaseMeanFront`, `ibmMeanSpeed`,
   positivity and upper bound `ibmMeanSpeed μ ∈ (0, 1]`, agreement with `IsIBMSpeed`
   (`eq_ibmMeanSpeed_of_isIBMSpeed`), and deterministic formula `ibmMeanSpeed_pure`.
5. **Rescaled IBM, Terlat hydrodynamic limit, and Conjecture 1.1**: `rescaledIBMMeasure`,
   `IsTerlatHydrodynamicLimit`, `InfBinHydrodynamicSpeedConjecture`, and the $N = 1$ proof
   `infBinHydrodynamicSpeedConjecture_one`.

## Main declarations

- `Papers.arxiv_2504_00301.IsAdmissibleIBMConfig`, `Papers.arxiv_2504_00301.IBMConfig`,
  `Papers.arxiv_2504_00301.IBMConfig.front`, `Papers.arxiv_2504_00301.IBMConfig.tailSum`,
  `Papers.arxiv_2504_00301.shiftIBM`, `Papers.arxiv_2504_00301.ibmBaseConfig`
- `Papers.arxiv_2504_00301.ibmCursor`, `Papers.arxiv_2504_00301.ibmStep`,
  `Papers.arxiv_2504_00301.ibmStep_tailSum_mono`, `Papers.arxiv_2504_00301.ibmStep_shiftIBM`
- `Papers.arxiv_2504_00301.ibmKernel`, `Papers.arxiv_2504_00301.ibmLaw`,
  `Papers.arxiv_2504_00301.ibmNoiseLaw`, `Papers.arxiv_2504_00301.ibmTraj`,
  `Papers.arxiv_2504_00301.hasLaw_ibmTraj_eq_ibmLaw`
- `Papers.arxiv_2504_00301.ibmBaseMeanFront`, `Papers.arxiv_2504_00301.ibmMeanSpeed`,
  `Papers.arxiv_2504_00301.subadditive_neg_ibmBaseMeanFront`,
  `Papers.arxiv_2504_00301.tendsto_ibmBaseMeanFront_div`,
  `Papers.arxiv_2504_00301.ibmMeanSpeed_pos`, `Papers.arxiv_2504_00301.ibmMeanSpeed_le_one`,
  `Papers.arxiv_2504_00301.IsIBMSpeed`, `Papers.arxiv_2504_00301.eq_ibmMeanSpeed_of_isIBMSpeed`,
  `Papers.arxiv_2504_00301.ibmMeanSpeed_pure`
- `Papers.arxiv_2504_00301.rescaledIBMMeasure`,
  `Papers.arxiv_2504_00301.rescaledIBMMeasure_apply`,
  `Papers.arxiv_2504_00301.IsTerlatHydrodynamicLimit`,
  `Papers.arxiv_2504_00301.InfBinHydrodynamicSpeedConjecture`,
  `Papers.arxiv_2504_00301.infBinHydrodynamicSpeedConjecture_one`

## Source correspondence

- `main.tex`:
  - `\label{subsec:IBMLBM}` (lines 141–156): `IsAdmissibleIBMConfig`–`ibmMeanSpeed_pure`.
  - Hydrodynamic limit & Conjecture 1.1 (lines 175–179):
    `rescaledIBMMeasure`–`infBinHydrodynamicSpeedConjecture_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-- Discrete measurable space on `ℕ+` scoped to `Papers.arxiv_2504_00301`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Discrete measurable space witness for `instMeasurableSpacePNat`. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ := ⟨fun _ ↦ trivial⟩

/-! ### 1. Discrete infinite bin configurations (`IBMConfig`) -/

section IBMConfigurations

/-- A discrete particle configuration `x : ℤ → ℕ` is admissible for the infinite bin model if it
has a rightmost nonempty bin (a front) and contains infinitely many particles in total. -/
def IsAdmissibleIBMConfig (x : ℤ → ℕ) : Prop :=
  (∃ f : ℤ, x f ≠ 0 ∧ ∀ k > f, x k = 0) ∧
    ∀ M : ℕ, ∃ m : ℤ, ∀ f : ℤ, (∀ k > f, x k = 0) → M ≤ ∑ k ∈ Finset.Icc m f, x k

/-- Definitional equality for `IsAdmissibleIBMConfig`. -/
theorem isAdmissibleIBMConfig_def (x : ℤ → ℕ) :
    IsAdmissibleIBMConfig x =
      ((∃ f : ℤ, x f ≠ 0 ∧ ∀ k > f, x k = 0) ∧
        ∀ M : ℕ, ∃ m : ℤ, ∀ f : ℤ, (∀ k > f, x k = 0) → M ≤ ∑ k ∈ Finset.Icc m f, x k) := by
  rfl

/-- Unfolding equivalence for `IsAdmissibleIBMConfig`. -/
@[simp, grind =]
theorem isAdmissibleIBMConfig_iff {x : ℤ → ℕ} :
    IsAdmissibleIBMConfig x ↔
      (∃ f : ℤ, x f ≠ 0 ∧ ∀ k > f, x k = 0) ∧
        ∀ M : ℕ, ∃ m : ℤ, ∀ f : ℤ, (∀ k > f, x k = 0) → M ≤ ∑ k ∈ Finset.Icc m f, x k :=
  Iff.rfl

/-- State space of admissible infinite bin configurations. -/
abbrev IBMConfig : Type := { x : ℤ → ℕ // IsAdmissibleIBMConfig x }

/-- Extensionality for `IBMConfig`. -/
@[ext]
theorem IBMConfig.ext {x y : IBMConfig} (h : ∀ k : ℤ, x.val k = y.val k) : x = y :=
  Subtype.ext (funext h)

/-- Front bin `x.front` of `x : IBMConfig`: largest bin index containing at least one particle. -/
noncomputable def IBMConfig.front (x : IBMConfig) : ℤ :=
  sSup { k : ℤ | x.val k ≠ 0 }

/-- Definitional formula for `IBMConfig.front`. -/
theorem IBMConfig.front_def (x : IBMConfig) :
    x.front = sSup { k : ℤ | x.val k ≠ 0 } := by rfl

private lemma ibm_support_nonempty (x : IBMConfig) : { k : ℤ | x.val k ≠ 0 }.Nonempty := by
  obtain ⟨f, hf, _⟩ := x.property.1
  exact ⟨f, hf⟩

private lemma ibm_support_bddAbove (x : IBMConfig) : BddAbove { k : ℤ | x.val k ≠ 0 } := by
  obtain ⟨f, _, hgt⟩ := x.property.1
  refine ⟨f, fun k hk ↦ ?_⟩
  by_contra hlt
  exact hk (hgt k (not_le.mp hlt))

/-- Characterization of `IBMConfig.front`. -/
@[simp]
theorem IBMConfig.front_eq_iff {x : IBMConfig} {f : ℤ} :
    x.front = f ↔ x.val f ≠ 0 ∧ ∀ k > f, x.val k = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hgt⟩ ↦ ?_⟩
  · subst h
    refine ⟨Int.csSup_mem (ibm_support_nonempty x) (ibm_support_bddAbove x), fun k hk ↦ ?_⟩
    by_contra hne
    exact (not_le_of_gt hk) (le_csSup (ibm_support_bddAbove x) hne)
  · refine le_antisymm ?_ (le_csSup (ibm_support_bddAbove x) hf)
    refine csSup_le (ibm_support_nonempty x) fun k hk ↦ ?_
    by_contra hlt
    exact hk (hgt k (not_le.mp hlt))

/-- The front bin of `x : IBMConfig` is nonempty. -/
theorem IBMConfig.front_ne_zero (x : IBMConfig) : x.val x.front ≠ 0 :=
  (IBMConfig.front_eq_iff.mp rfl).1

/-- The front bin of `x : IBMConfig` contains at least one particle. -/
@[simp]
theorem IBMConfig.front_pos (x : IBMConfig) : 0 < x.val x.front :=
  Nat.pos_of_ne_zero x.front_ne_zero

/-- Rewriting `x.val x.front = 0` to `False`. -/
@[simp]
theorem IBMConfig.front_eq_zero_iff (x : IBMConfig) : x.val x.front = 0 ↔ False :=
  iff_false_intro x.front_ne_zero

/-- All bins strictly to the right of `x.front` are empty. -/
@[simp]
theorem IBMConfig.eq_zero_of_front_lt (x : IBMConfig) {k : ℤ} (hk : x.front < k) :
    x.val k = 0 :=
  (IBMConfig.front_eq_iff.mp rfl).2 k hk

/-- Every nonempty bin lies at or to the left of `x.front`. -/
theorem IBMConfig.le_front_of_ne_zero {x : IBMConfig} {k : ℤ} (hk : x.val k ≠ 0) :
    k ≤ x.front :=
  le_csSup (ibm_support_bddAbove x) hk

/-- Any upper bound on the nonempty bins bounds `x.front` from above. -/
theorem IBMConfig.front_le_of_forall_eq_zero {x : IBMConfig} {f : ℤ}
    (hf : ∀ k > f, x.val k = 0) : x.front ≤ f := by
  by_contra hlt
  exact x.front_ne_zero (hf x.front (not_le.mp hlt))

/-- Measurability of `IBMConfig.front`. -/
@[fun_prop]
theorem measurable_front : Measurable IBMConfig.front := by
  refine measurable_to_countable' fun f ↦ ?_
  have hpre : IBMConfig.front ⁻¹' {f} =
      { x : IBMConfig | x.val f ≠ 0 } ∩
        ⋂ k : ℤ, ⋂ (_ : f < k), { x : IBMConfig | x.val k = 0 } := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, IBMConfig.front_eq_iff, mem_inter_iff,
      mem_ofPred_eq, mem_iInter, gt_iff_lt]
  rw [hpre]
  have hcoord : ∀ k : ℤ, Measurable (fun x : IBMConfig ↦ x.val k) := fun k ↦
    (measurable_pi_apply k).comp measurable_subtype_coe
  exact ((hcoord f (MeasurableSet.singleton 0)).compl).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      hcoord k (MeasurableSet.singleton 0))

/-- Tail particle sum `x.tailSum m` counting particles in bins `≥ m`. -/
noncomputable def IBMConfig.tailSum (x : IBMConfig) (m : ℤ) : ℕ :=
  ∑ k ∈ Finset.Icc m x.front, x.val k

/-- Definitional formula for `IBMConfig.tailSum`. -/
theorem IBMConfig.tailSum_def (x : IBMConfig) (m : ℤ) :
    x.tailSum m = ∑ k ∈ Finset.Icc m x.front, x.val k := by rfl

/-- Tail sums vanish strictly to the right of `x.front`. -/
@[simp, grind =]
theorem IBMConfig.tailSum_eq_zero_of_front_lt (x : IBMConfig) {m : ℤ} (hm : x.front < m) :
    x.tailSum m = 0 := by
  rw [IBMConfig.tailSum_def, Finset.Icc_eq_empty (not_le.mpr hm), Finset.sum_empty]

/-- For any upper bound `f ≥ x.front`, `x.tailSum m` equals the interval sum over `[m, f]`. -/
theorem IBMConfig.tailSum_eq_sum_Icc_of_front_le (x : IBMConfig) (m : ℤ) {f : ℤ}
    (hf : x.front ≤ f) : x.tailSum m = ∑ k ∈ Finset.Icc m f, x.val k := by
  rw [IBMConfig.tailSum_def]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hf) fun k hk hkn ↦ ?_
  rw [Finset.mem_Icc] at hk hkn
  exact x.eq_zero_of_front_lt (by omega)

/-- One-bin recurrence `x.tailSum m = x.val m + x.tailSum (m + 1)`. -/
theorem IBMConfig.tailSum_eq_add_succ (x : IBMConfig) (m : ℤ) :
    x.tailSum m = x.val m + x.tailSum (m + 1) := by
  by_cases hm : m ≤ x.front
  · have hset : Finset.Icc m x.front = insert m (Finset.Icc (m + 1) x.front) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [IBMConfig.tailSum_def, IBMConfig.tailSum_def, hset, Finset.sum_insert (by simp)]
  · have hlt : x.front < m := not_le.mp hm
    rw [x.tailSum_eq_zero_of_front_lt hlt, x.tailSum_eq_zero_of_front_lt (by omega),
      x.eq_zero_of_front_lt hlt, add_zero]

/-- Antitonicity of `x.tailSum`. -/
theorem IBMConfig.tailSum_antitone (x : IBMConfig) : Antitone x.tailSum := by
  intro m₁ m₂ hm
  rw [IBMConfig.tailSum_def, IBMConfig.tailSum_def]
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hm)

/-- Tail sum positivity characterization: `0 < x.tailSum m ↔ m ≤ x.front`. -/
@[simp, grind =]
theorem IBMConfig.tailSum_pos_iff_le_front (x : IBMConfig) (m : ℤ) :
    0 < x.tailSum m ↔ m ≤ x.front := by
  refine ⟨fun hpos ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hlt; exact hpos.ne' (x.tailSum_eq_zero_of_front_lt (not_le.mp hlt))
  · have hmem : x.front ∈ Finset.Icc m x.front := Finset.mem_Icc.mpr ⟨hm, le_rfl⟩
    exact Nat.pos_of_ne_zero fun h0 ↦ x.front_ne_zero <|
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem).trans_eq h0)

/-- Divergence `x.tailSum m → +∞` as `m → -∞`. -/
theorem IBMConfig.tendsto_tailSum_atBot_atTop (x : IBMConfig) :
    Tendsto x.tailSum atBot atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨m₀, hm₀⟩ := x.property.2 M
  refine eventually_atBot.mpr ⟨m₀, fun m hm ↦ ?_⟩
  exact (hm₀ x.front fun _ hk ↦ x.eq_zero_of_front_lt hk).trans (x.tailSum_antitone hm)

/-- Measurability of `x ↦ x.tailSum m` for each fixed `m : ℤ`. -/
@[fun_prop]
theorem measurable_tailSum (m : ℤ) : Measurable (fun x : IBMConfig ↦ x.tailSum m) := by
  refine measurable_to_countable' fun s ↦ ?_
  have hpre : (fun x : IBMConfig ↦ x.tailSum m) ⁻¹' {s} =
      ⋃ f : ℤ, ({ x : IBMConfig | x.front = f } ∩
        { x : IBMConfig | ∑ k ∈ Finset.Icc m f, x.val k = s }) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨x.front, rfl, hx⟩, fun ⟨f, hf, hsum⟩ ↦ ?_⟩
    rwa [← hf] at hsum
  rw [hpre]
  refine MeasurableSet.iUnion fun f ↦ ?_
  have hsum_meas : Measurable (fun x : IBMConfig ↦ ∑ k ∈ Finset.Icc m f, x.val k) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).comp measurable_subtype_coe
  exact (measurable_front (MeasurableSet.singleton f)).inter (hsum_meas (MeasurableSet.singleton s))

private lemma isAdmissibleIBMConfig_shift_aux (d : ℤ) (x : IBMConfig) :
    IsAdmissibleIBMConfig (fun k : ℤ ↦ x.val (k - d)) := by
  refine ⟨⟨x.front + d, by simp, fun k hk ↦ x.eq_zero_of_front_lt (by omega)⟩, fun M ↦ ?_⟩
  obtain ⟨m, hm⟩ := x.property.2 M
  refine ⟨m + d, fun f hf ↦ ?_⟩
  have hf' : ∀ k > f - d, x.val k = 0 := fun k hk ↦ by simpa using hf (k + d) (by omega)
  refine (hm (f - d) hf').trans_eq ?_
  exact Finset.sum_bij (fun k _ ↦ k + d)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - d, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
    (fun k _ ↦ by simp)

/-- Integer shift `shiftIBM d x` translating every bin index `k` from `k - d`. -/
def shiftIBM (d : ℤ) (x : IBMConfig) : IBMConfig :=
  ⟨fun k ↦ x.val (k - d), isAdmissibleIBMConfig_shift_aux d x⟩

/-- Definitional formula for `(shiftIBM d x).val`. -/
theorem shiftIBM_val_def (d : ℤ) (x : IBMConfig) :
    (shiftIBM d x).val = fun k ↦ x.val (k - d) := by rfl

/-- Pointwise evaluation of `shiftIBM`. -/
@[simp, grind =]
theorem shiftIBM_val_apply (d : ℤ) (x : IBMConfig) (k : ℤ) :
    (shiftIBM d x).val k = x.val (k - d) := by rfl

/-- Front bin of a shifted configuration. -/
@[simp, grind =]
theorem shiftIBM_front (d : ℤ) (x : IBMConfig) : (shiftIBM d x).front = x.front + d := by
  rw [IBMConfig.front_eq_iff]
  refine ⟨by simp, fun k hk ↦ ?_⟩
  rw [shiftIBM_val_apply]
  exact x.eq_zero_of_front_lt (by omega)

/-- Tail sum of a shifted configuration. -/
@[simp, grind =]
theorem shiftIBM_tailSum (d : ℤ) (x : IBMConfig) (m : ℤ) :
    (shiftIBM d x).tailSum m = x.tailSum (m - d) := by
  rw [IBMConfig.tailSum_def, shiftIBM_front, IBMConfig.tailSum_def]
  exact Finset.sum_bij (fun k _ ↦ k - d)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j + d, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
    (fun k _ ↦ rfl)

/-- Measurability of `shiftIBM d`. -/
@[fun_prop]
theorem measurable_shiftIBM (d : ℤ) : Measurable (shiftIBM d) :=
  Measurable.subtype_mk (p := IsAdmissibleIBMConfig)
    (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k - d)).comp measurable_subtype_coe)

private lemma isAdmissibleIBMConfig_base_aux :
    IsAdmissibleIBMConfig (fun k : ℤ ↦ if k ≤ 0 then 1 else 0) := by
  refine ⟨⟨0, by simp, fun k hk ↦ by simp [not_le.mpr hk]⟩, fun M ↦ ?_⟩
  refine ⟨1 - (M : ℤ), fun f hf ↦ ?_⟩
  have hf0 : 0 ≤ f := by
    by_contra hlt
    have h0 : (if (0 : ℤ) ≤ 0 then (1 : ℕ) else 0) = 0 := hf 0 (not_le.mp hlt)
    simp at h0
  have hsub : Finset.Icc (1 - (M : ℤ)) 0 ⊆ Finset.Icc (1 - (M : ℤ)) f :=
    Finset.Icc_subset_Icc_right hf0
  have hsum : ∑ k ∈ Finset.Icc (1 - (M : ℤ)) 0, (if k ≤ 0 then 1 else 0) = M := by
    have hconst : ∀ k ∈ Finset.Icc (1 - (M : ℤ)) 0, (if k ≤ 0 then (1 : ℕ) else 0) = 1 :=
      fun k hk ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_Icc.mp hk).2 hnot
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
    omega
  exact hsum.symm.trans_le (Finset.sum_le_sum_of_subset hsub)

/-- Canonical base configuration placing one particle in every bin `k ≤ 0` and zero for `k > 0`. -/
def ibmBaseConfig : IBMConfig :=
  ⟨fun k : ℤ ↦ if k ≤ 0 then 1 else 0, isAdmissibleIBMConfig_base_aux⟩

/-- Definitional formula for `ibmBaseConfig.val`. -/
theorem ibmBaseConfig_val_def :
    ibmBaseConfig.val = fun k : ℤ ↦ if k ≤ 0 then 1 else 0 := by rfl

/-- Pointwise evaluation of `ibmBaseConfig`. -/
@[simp, grind =]
theorem ibmBaseConfig_val_apply (k : ℤ) :
    ibmBaseConfig.val k = if k ≤ 0 then 1 else 0 := by rfl

/-- Front bin of `ibmBaseConfig`. -/
@[simp, grind =]
theorem ibmBaseConfig_front : ibmBaseConfig.front = 0 := by
  rw [IBMConfig.front_eq_iff]
  refine ⟨by simp, fun k hk ↦ by simp [not_le.mpr hk]⟩

/-- Tail sum of `ibmBaseConfig` at any nonpositive index `m ≤ 0`. -/
theorem ibmBaseConfig_tailSum_of_nonpos {m : ℤ} (hm : m ≤ 0) :
    ibmBaseConfig.tailSum m = (1 - m).toNat := by
  rw [IBMConfig.tailSum_def, ibmBaseConfig_front]
  have hconst : ∀ k ∈ Finset.Icc m 0, ibmBaseConfig.val k = 1 := fun k hk ↦ by
    simp [ibmBaseConfig_val_apply, (Finset.mem_Icc.mp hk).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc]
  omega

end IBMConfigurations

/-! ### 2. Discrete cursor and single-step dynamics -/

section IBMDynamics

/-- Discrete cursor `ibmCursor x r`: largest bin index `m` with `r ≤ x.tailSum m`. -/
noncomputable def ibmCursor (x : IBMConfig) (r : ℕ+) : ℤ :=
  sSup { m : ℤ | (r : ℕ) ≤ x.tailSum m }

/-- Definitional formula for `ibmCursor`. -/
theorem ibmCursor_def (x : IBMConfig) (r : ℕ+) :
    ibmCursor x r = sSup { m : ℤ | (r : ℕ) ≤ x.tailSum m } := by rfl

private lemma ibmCursor_set_nonempty (x : IBMConfig) (r : ℕ+) :
    { m : ℤ | (r : ℕ) ≤ x.tailSum m }.Nonempty := by
  rcases eventually_atBot.mp ((tendsto_atTop.mp x.tendsto_tailSum_atBot_atTop) (r : ℕ)) with
    ⟨m, hm⟩
  exact ⟨m, hm m le_rfl⟩

private lemma ibmCursor_set_bddAbove (x : IBMConfig) (r : ℕ+) :
    BddAbove { m : ℤ | (r : ℕ) ≤ x.tailSum m } :=
  ⟨x.front, fun _ hm ↦ (x.tailSum_pos_iff_le_front _).mp (lt_of_lt_of_le r.pos hm)⟩

/-- `ibmCursor x r` is the greatest integer `m` with `r ≤ x.tailSum m`. -/
theorem isGreatest_ibmCursor (x : IBMConfig) (r : ℕ+) :
    IsGreatest { m : ℤ | (r : ℕ) ≤ x.tailSum m } (ibmCursor x r) :=
  ⟨Int.csSup_mem (ibmCursor_set_nonempty x r) (ibmCursor_set_bddAbove x r),
    fun _ hm ↦ le_csSup (ibmCursor_set_bddAbove x r) hm⟩

/-- Equivalence `m ≤ ibmCursor x r ↔ r ≤ x.tailSum m`. -/
theorem le_ibmCursor_iff (x : IBMConfig) (r : ℕ+) {m : ℤ} :
    m ≤ ibmCursor x r ↔ (r : ℕ) ≤ x.tailSum m :=
  ⟨fun hm ↦ (isGreatest_ibmCursor x r).1.trans (x.tailSum_antitone hm),
    fun hm ↦ (isGreatest_ibmCursor x r).2 hm⟩

/-- Equivalence `ibmCursor x r < m ↔ x.tailSum m < r`. -/
theorem ibmCursor_lt_iff (x : IBMConfig) (r : ℕ+) {m : ℤ} :
    ibmCursor x r < m ↔ x.tailSum m < (r : ℕ) := by
  rw [← not_le, le_ibmCursor_iff, not_le]

/-- Sandwich inequality `x.tailSum (ibmCursor x r + 1) < r ≤ x.tailSum (ibmCursor x r)`. -/
theorem ibmCursor_sandwich (x : IBMConfig) (r : ℕ+) :
    x.tailSum (ibmCursor x r + 1) < (r : ℕ) ∧ (r : ℕ) ≤ x.tailSum (ibmCursor x r) :=
  ⟨(ibmCursor_lt_iff x r).mp (lt_add_one _), (le_ibmCursor_iff x r).mp le_rfl⟩

/-- Unique sandwich characterization of `ibmCursor x r`. -/
theorem ibmCursor_eq_iff (x : IBMConfig) (r : ℕ+) {c : ℤ} :
    ibmCursor x r = c ↔ x.tailSum (c + 1) < (r : ℕ) ∧ (r : ℕ) ≤ x.tailSum c := by
  rw [← ibmCursor_lt_iff, ← le_ibmCursor_iff]
  omega

/-- Upper bound `ibmCursor x r ≤ x.front`. -/
theorem ibmCursor_le_front (x : IBMConfig) (r : ℕ+) : ibmCursor x r ≤ x.front :=
  (x.tailSum_pos_iff_le_front _).mp (lt_of_lt_of_le r.pos (ibmCursor_sandwich x r).2)

/-- Antitonicity `r₁ ≤ r₂ → ibmCursor x r₂ ≤ ibmCursor x r₁`. -/
theorem ibmCursor_antitone (x : IBMConfig) : Antitone (ibmCursor x) := fun _ _ hr ↦
  (le_ibmCursor_iff x _).mpr ((show (_ : ℕ) ≤ _ from hr).trans (ibmCursor_sandwich x _).2)

/-- Shift equivariance of `ibmCursor`. -/
@[simp, grind =]
theorem ibmCursor_shiftIBM (d : ℤ) (x : IBMConfig) (r : ℕ+) :
    ibmCursor (shiftIBM d x) r = ibmCursor x r + d := by
  rw [ibmCursor_eq_iff, shiftIBM_tailSum, shiftIBM_tailSum,
    show ibmCursor x r + d + 1 - d = ibmCursor x r + 1 by ring,
    show ibmCursor x r + d - d = ibmCursor x r by ring]
  exact ibmCursor_sandwich x r

/-- Measurability of `x ↦ ibmCursor x r`. -/
@[fun_prop]
theorem measurable_ibmCursor (r : ℕ+) : Measurable (fun x : IBMConfig ↦ ibmCursor x r) := by
  refine measurable_to_countable' fun c ↦ ?_
  have hpre : (fun x : IBMConfig ↦ ibmCursor x r) ⁻¹' {c} =
      { x : IBMConfig | x.tailSum (c + 1) < (r : ℕ) } ∩
        { x : IBMConfig | (r : ℕ) ≤ x.tailSum c } := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, ibmCursor_eq_iff, mem_inter_iff, mem_ofPred_eq]
  rw [hpre]
  exact ((measurable_tailSum (c + 1)) measurableSet_Iio).inter
    ((measurable_tailSum c) measurableSet_Ici)

private lemma isAdmissibleIBMConfig_step_aux (x : IBMConfig) (r : ℕ+) :
    IsAdmissibleIBMConfig
      (fun k : ℤ ↦ x.val k + if k = ibmCursor x r + 1 then 1 else 0) := by
  let x' : ℤ → ℕ := fun k ↦ x.val k + if k = ibmCursor x r + 1 then 1 else 0
  have hc_le : ibmCursor x r + 1 ≤ x.front + 1 :=
    Int.add_le_add_right (ibmCursor_le_front x r) 1
  refine ⟨?_, fun M ↦ ?_⟩
  · by_cases hc : ibmCursor x r = x.front
    · have hk_ne : ∀ k > x.front + 1, k ≠ x.front + 1 := fun k hk ↦ by omega
      refine ⟨x.front + 1, by simp [hc], fun k hk ↦ ?_⟩
      dsimp [x']
      simp [hc, x.eq_zero_of_front_lt (by omega : x.front < k), hk_ne k hk]
    · refine ⟨x.front, ?_, fun k hk ↦ ?_⟩
      · have hx := x.front_ne_zero; dsimp [x']; omega
      · have hk1 : k ≠ ibmCursor x r + 1 := by omega
        dsimp [x']; simp [x.eq_zero_of_front_lt hk, hk1]
  · obtain ⟨m, hm⟩ := x.property.2 M
    refine ⟨m, fun f hf ↦ ?_⟩
    have hfx : ∀ k > f, x.val k = 0 := fun k hk ↦ by
      have h0 : x' k = 0 := hf k hk
      dsimp [x'] at h0; omega
    exact (hm f hfx).trans (Finset.sum_le_sum fun k _ ↦ Nat.le_add_right _ _)

/-- Single-step transition `ibmStep x r`: adds one particle in bin `ibmCursor x r + 1`. -/
noncomputable def ibmStep (x : IBMConfig) (r : ℕ+) : IBMConfig :=
  ⟨fun k ↦ x.val k + if k = ibmCursor x r + 1 then 1 else 0,
    isAdmissibleIBMConfig_step_aux x r⟩

/-- Definitional formula for `(ibmStep x r).val`. -/
theorem ibmStep_val_def (x : IBMConfig) (r : ℕ+) :
    (ibmStep x r).val = fun k ↦ x.val k + if k = ibmCursor x r + 1 then 1 else 0 := by rfl

/-- Pointwise evaluation of `(ibmStep x r).val`. -/
@[simp, grind =]
theorem ibmStep_val_apply (x : IBMConfig) (r : ℕ+) (k : ℤ) :
    (ibmStep x r).val k = x.val k + if k = ibmCursor x r + 1 then 1 else 0 := by rfl

/-- Exact front bin update under `ibmStep`. -/
@[simp, grind =]
theorem ibmStep_front (x : IBMConfig) (r : ℕ+) :
    (ibmStep x r).front = if ibmCursor x r = x.front then x.front + 1 else x.front := by
  have hc_le := ibmCursor_le_front x r
  rw [IBMConfig.front_eq_iff]
  split_ifs with hc
  · refine ⟨by simp [hc], fun k hk ↦ ?_⟩
    rw [ibmStep_val_apply, x.eq_zero_of_front_lt (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [ibmStep_val_apply]; have := x.front_ne_zero; omega
    · rw [ibmStep_val_apply, x.eq_zero_of_front_lt hk,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- The front bin never moves left under `ibmStep`. -/
theorem front_le_ibmStep_front (x : IBMConfig) (r : ℕ+) : x.front ≤ (ibmStep x r).front := by
  rw [ibmStep_front]; split_ifs <;> omega

/-- The front bin advances by at most one bin under `ibmStep`. -/
theorem ibmStep_front_le (x : IBMConfig) (r : ℕ+) : (ibmStep x r).front ≤ x.front + 1 := by
  rw [ibmStep_front]; split_ifs <;> omega

/-- Tail sum update formula under `ibmStep`. -/
theorem ibmStep_tailSum (x : IBMConfig) (r : ℕ+) (m : ℤ) :
    (ibmStep x r).tailSum m = x.tailSum m + if m ≤ ibmCursor x r + 1 then 1 else 0 := by
  have hle : x.front ≤ (ibmStep x r).front := front_le_ibmStep_front x r
  have hcl : ibmCursor x r + 1 ≤ (ibmStep x r).front := by
    have := ibmCursor_le_front x r
    rw [ibmStep_front]; split_ifs <;> omega
  rw [IBMConfig.tailSum_def, x.tailSum_eq_sum_Icc_of_front_le m hle]
  simp only [ibmStep_val_apply, Finset.sum_add_distrib]
  congr 1
  split_ifs with hm
  · have hmem : ibmCursor x r + 1 ∈ Finset.Icc m (ibmStep x r).front :=
      Finset.mem_Icc.mpr ⟨hm, hcl⟩
    rw [Finset.sum_eq_single (ibmCursor x r + 1)
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
      (fun hnot ↦ absurd hmem hnot), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ge := (Finset.mem_Icc.mp hk).1
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Tail-sum monotonicity of `ibmStep`. -/
theorem ibmStep_tailSum_mono {x y : IBMConfig} (hxy : ∀ m : ℤ, x.tailSum m ≤ y.tailSum m)
    (r : ℕ+) (m : ℤ) : (ibmStep x r).tailSum m ≤ (ibmStep y r).tailSum m := by
  rw [ibmStep_tailSum, ibmStep_tailSum]
  split_ifs with hx hy hy
  · exact Nat.add_le_add_right (hxy m) 1
  · exfalso
    have hcx : ibmCursor x r ≤ ibmCursor y r :=
      (le_ibmCursor_iff y r).mpr ((ibmCursor_sandwich x r).2.trans (hxy (ibmCursor x r)))
    omega
  · exact (hxy m).trans (Nat.le_add_right _ 1)
  · exact hxy m

/-- Shift equivariance of `ibmStep`. -/
@[simp, grind =]
theorem ibmStep_shiftIBM (d : ℤ) (x : IBMConfig) (r : ℕ+) :
    ibmStep (shiftIBM d x) r = shiftIBM d (ibmStep x r) := by
  ext k
  simp only [ibmStep_val_apply, shiftIBM_val_apply, ibmCursor_shiftIBM]
  congr 1
  exact if_congr (by omega) rfl rfl

/-- Measurability of `x ↦ ibmStep x r` for fixed `r : ℕ+`. -/
@[fun_prop]
theorem measurable_ibmStep_fst (r : ℕ+) : Measurable (fun x : IBMConfig ↦ ibmStep x r) := by
  refine Measurable.subtype_mk (p := IsAdmissibleIBMConfig)
    (measurable_pi_iff.mpr fun k ↦ ?_)
  have h1 : Measurable (fun x : IBMConfig ↦ x.val k) :=
    (measurable_pi_apply k).comp measurable_subtype_coe
  have h2 : Measurable (fun x : IBMConfig ↦ if k = ibmCursor x r + 1 then (1 : ℕ) else 0) :=
    (measurable_of_countable fun c : ℤ ↦ if k = c + 1 then (1 : ℕ) else 0).comp
      (measurable_ibmCursor r)
  exact h1.add h2

/-- Joint measurability of `ibmStep` on `IBMConfig × ℕ+`. -/
@[fun_prop]
theorem measurable_ibmStep : Measurable (fun p : IBMConfig × ℕ+ ↦ ibmStep p.1 p.2) := by
  intro s hs
  have hpre : (fun p : IBMConfig × ℕ+ ↦ ibmStep p.1 p.2) ⁻¹' s =
      ⋃ r : ℕ+, ((fun x : IBMConfig ↦ ibmStep x r) ⁻¹' s) ×ˢ ({r} : Set ℕ+) := by
    ext ⟨x, q⟩
    simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun hq ↦ ⟨q, hq, rfl⟩, fun ⟨r, hr, hqr⟩ ↦ by subst hqr; exact hr⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun r ↦
    ((measurable_ibmStep_fst r) hs).prod (MeasurableSet.singleton r)

end IBMDynamics

/-! ### 3. Markov kernel, path law, and i.i.d. coupling -/

section IBMMarkovChain

/-- Markov transition kernel `ibmKernel μ` of the infinite bin model with move distribution `μ`. -/
noncomputable def ibmKernel (μ : PMF ℕ+) : Kernel IBMConfig IBMConfig where
  toFun x := μ.toMeasure.map (ibmStep x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    classical
    have heq : (fun x : IBMConfig ↦ (μ.toMeasure.map (ibmStep x)) s) =
        fun x : IBMConfig ↦ ∑' r : ℕ+, if ibmStep x r ∈ s then μ r else 0 := by
      ext x
      have hmap : Measurable (ibmStep x) := measurable_of_countable (ibmStep x)
      rw [Measure.map_apply hmap hs, PMF.toMeasure_apply μ (hmap hs)]
      refine tsum_congr fun r ↦ ?_
      simp [Set.indicator_apply]
    rw [heq]
    exact Measurable.tsum fun r ↦
      Measurable.ite ((measurable_ibmStep_fst r) hs) measurable_const measurable_const

/-- Evaluation formula for `ibmKernel`. -/
@[simp, grind =]
theorem ibmKernel_apply (μ : PMF ℕ+) (x : IBMConfig) :
    ibmKernel μ x = μ.toMeasure.map (ibmStep x) := by rfl

/-- `ibmKernel μ` is a Markov kernel for every `μ : PMF ℕ+`. -/
instance instIsMarkovKernelIbmKernel (μ : PMF ℕ+) : IsMarkovKernel (ibmKernel μ) :=
  ⟨fun x ↦ (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable (ibmStep x)).aemeasurable).mpr inferInstance⟩

/-- Path law of the infinite bin model with move distribution `μ` and initial law `ν`. -/
noncomputable def ibmLaw (μ : PMF ℕ+) (ν : Measure IBMConfig) : Measure (ℕ → IBMConfig) :=
  TauCeti.Probability.markovChainLaw ν (ibmKernel μ)

/-- Definitional formula for `ibmLaw`. -/
theorem ibmLaw_def (μ : PMF ℕ+) (ν : Measure IBMConfig) :
    ibmLaw μ ν = TauCeti.Probability.markovChainLaw ν (ibmKernel μ) := by rfl

/-- `ibmLaw μ ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureIbmLaw (μ : PMF ℕ+) (ν : Measure IBMConfig)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (ibmLaw μ ν) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw ν (ibmKernel μ)))

/-- Product law `ibmNoiseLaw μ` on i.i.d. move sequences `ℕ → ℕ+`. -/
noncomputable def ibmNoiseLaw (μ : PMF ℕ+) : Measure (ℕ → ℕ+) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ.toMeasure)

/-- Definitional formula for `ibmNoiseLaw`. -/
theorem ibmNoiseLaw_def (μ : PMF ℕ+) :
    ibmNoiseLaw μ = Measure.infinitePi (fun _ : ℕ ↦ μ.toMeasure) := by rfl

/-- `ibmNoiseLaw μ` is a probability measure for every `μ : PMF ℕ+`. -/
instance instIsProbabilityMeasureIbmNoiseLaw (μ : PMF ℕ+) :
    IsProbabilityMeasure (ibmNoiseLaw μ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ μ.toMeasure)))

/-- Deterministic trajectory map `ibmTraj x₀ ξ n` driven by a noise sequence `ξ : ℕ → ℕ+`. -/
noncomputable def ibmTraj (x₀ : IBMConfig) (ξ : ℕ → ℕ+) : ℕ → IBMConfig
  | 0 => x₀
  | n + 1 => ibmStep (ibmTraj x₀ ξ n) (ξ n)

/-- Initial value of `ibmTraj`. -/
@[simp, grind =]
theorem ibmTraj_zero (x₀ : IBMConfig) (ξ : ℕ → ℕ+) : ibmTraj x₀ ξ 0 = x₀ := by rfl

/-- Recursive step of `ibmTraj`. -/
@[simp, grind =]
theorem ibmTraj_succ (x₀ : IBMConfig) (ξ : ℕ → ℕ+) (n : ℕ) :
    ibmTraj x₀ ξ (n + 1) = ibmStep (ibmTraj x₀ ξ n) (ξ n) := by rfl

/-- Measurability of `ξ ↦ ibmTraj x₀ ξ n` for every `x₀` and `n`. -/
@[fun_prop]
theorem measurable_ibmTraj (x₀ : IBMConfig) :
    ∀ n : ℕ, Measurable (fun ξ : ℕ → ℕ+ ↦ ibmTraj x₀ ξ n)
  | 0 => measurable_const
  | n + 1 => measurable_ibmStep.comp ((measurable_ibmTraj x₀ n).prodMk (measurable_pi_apply n))

private lemma ibmTraj_eq_of_eq_lt (x₀ : IBMConfig) {ξ₁ ξ₂ : ℕ → ℕ+} :
    ∀ n : ℕ, (∀ j < n, ξ₁ j = ξ₂ j) → ibmTraj x₀ ξ₁ n = ibmTraj x₀ ξ₂ n
  | 0, _ => rfl
  | n + 1, h => by
    rw [ibmTraj_succ, ibmTraj_succ, ibmTraj_eq_of_eq_lt x₀ n fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
      h n (Nat.lt_succ_self n)]

private lemma indepFun_prefix_eval_ibmNoiseLaw (μ : PMF ℕ+) (x₀ : IBMConfig) (n : ℕ) :
    IndepFun (fun ω (i : Fin (n + 1)) ↦ ibmTraj x₀ ω i.1) (fun ω ↦ ω n) (ibmNoiseLaw μ) := by
  have hdisj : Disjoint (Set.Iio n) ({n} : Set ℕ) :=
    Set.disjoint_left.mpr fun j hj hjn ↦ (Set.mem_Iio.mp hj).ne (Set.mem_singleton_iff.mp hjn)
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ μ.toMeasure) hdisj
  let φ : (↥(Set.Iio n) → ℕ+) → (Fin (n + 1) → IBMConfig) := fun u i ↦
    ibmTraj x₀ (fun j ↦ if hj : j < n then u ⟨j, hj⟩ else 1) i.1
  let ψ : (↥({n} : Set ℕ) → ℕ+) → ℕ+ := fun v ↦ v ⟨n, Set.mem_singleton n⟩
  have hφ : Measurable φ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine (measurable_ibmTraj x₀ i.1).comp (measurable_pi_iff.mpr fun j ↦ ?_)
    by_cases hj : j < n
    · simp only [hj, ↓reduceDIte]
      exact measurable_pi_apply (⟨j, hj⟩ : ↥(Set.Iio n))
    · simp only [hj, ↓reduceDIte]; exact measurable_const
  have hψ : Measurable ψ := measurable_pi_apply (⟨n, Set.mem_singleton n⟩ : ↥({n} : Set ℕ))
  have hcomp : IndepFun (φ ∘ fun ω : ℕ → ℕ+ ↦ (Set.Iio n).domRestrict ω)
      (ψ ∘ fun ω : ℕ → ℕ+ ↦ ({n} : Set ℕ).domRestrict ω) (ibmNoiseLaw μ) :=
    hind.comp hφ hψ
  refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  refine funext fun i ↦ ?_
  dsimp [φ, Function.comp_apply]
  refine ibmTraj_eq_of_eq_lt x₀ i.1 fun j hj ↦ ?_
  have hj_n : j < n := hj.trans_le (Nat.lt_succ_iff.mp i.2)
  simp [hj_n]

/-- Exact law coupling: under `ibmNoiseLaw μ`, `ibmTraj x₀` has path law
`ibmLaw μ (Measure.dirac x₀)`. -/
theorem hasLaw_ibmTraj_eq_ibmLaw (μ : PMF ℕ+) (x₀ : IBMConfig) :
    HasLaw (fun ω n ↦ ibmTraj x₀ ω n) (ibmLaw μ (Measure.dirac x₀)) (ibmNoiseLaw μ) := by
  rw [ibmLaw_def, TauCeti.Probability.hasLaw_markovChainLaw_iff (Measure.dirac x₀) (ibmKernel μ)
    (fun n ↦ (measurable_ibmTraj x₀ n).aemeasurable)]
  refine ⟨by simp [ibmTraj], fun n ↦ ?_⟩
  let P := ibmNoiseLaw μ
  let X : ℕ → (ℕ → ℕ+) → IBMConfig := fun k ω ↦ ibmTraj x₀ ω k
  have hX : ∀ k, Measurable (X k) := measurable_ibmTraj x₀
  have hpre : Measurable fun ω (i : Fin (n + 1)) ↦ X i ω := measurable_pi_iff.mpr fun i ↦ hX i
  have hmap_prod :
      P.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), ω n)) =
        (TauCeti.Probability.prefixLaw P X (n + 1)).prod μ.toMeasure := by
    have hind := indepFun_prefix_eval_ibmNoiseLaw μ x₀ n
    rw [hind.map_prod_eq_prod_map_map hpre.aemeasurable (measurable_pi_apply n).aemeasurable,
      TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    congr 1
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ.toMeasure) n
  let stepPair : (Fin (n + 1) → IBMConfig) × ℕ+ → (Fin (n + 1) → IBMConfig) × IBMConfig :=
    fun p ↦ (p.1, ibmStep (p.1 (Fin.last n)) p.2)
  have hstepPair : Measurable stepPair := by
    have hg : Measurable (fun p : (Fin (n + 1) → IBMConfig) × ℕ+ ↦ (p.1 (Fin.last n), p.2)) :=
      ((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd
    exact measurable_fst.prodMk (measurable_ibmStep.comp hg)
  have hlhs :
      P.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
        (P.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), ω n))).map stepPair := by
    rw [Measure.map_map hstepPair (hpre.prodMk (measurable_pi_apply n))]
    congr 1
  rw [hlhs, hmap_prod]
  have hfin : IsProbabilityMeasure (TauCeti.Probability.prefixLaw P X (n + 1)) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hpre.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  rw [Measure.map_apply hstepPair (hA.prod hC)]
  have hpre_eq : stepPair ⁻¹' (A ×ˢ C) =
      { p : (Fin (n + 1) → IBMConfig) × ℕ+ | p.1 ∈ A ∧ ibmStep (p.1 (Fin.last n)) p.2 ∈ C } :=
    rfl
  rw [hpre_eq, Measure.prod_apply (hpre_eq ▸ hstepPair (hA.prod hC))]
  have hcomp_prod' :
      (TauCeti.Probability.prefixLaw P X (n + 1) ⊗ₘ
          (ibmKernel μ).comap (fun w : Fin (n + 1) → IBMConfig ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n))) (A ×ˢ C) =
        ∫⁻ w in A, (ibmKernel μ) (w (Fin.last n)) C
          ∂(TauCeti.Probability.prefixLaw P X (n + 1)) := by
    rw [Measure.compProd_apply_prod hA hC]
    exact setLIntegral_congr_fun hA fun _ _ ↦ rfl
  rw [hcomp_prod', ← lintegral_indicator hA]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ A
  · simp only [Set.indicator_of_mem hw, ibmKernel_apply,
      Measure.map_apply (measurable_of_countable _) hC]
    congr 1; ext r; simp [hw]
  · simp only [Set.indicator_of_notMem hw]
    have hempty : Prod.mk w ⁻¹' { p : (Fin (n + 1) → IBMConfig) × ℕ+ |
        p.1 ∈ A ∧ ibmStep (p.1 (Fin.last n)) p.2 ∈ C } = ∅ := by ext r; simp [hw]
    simp [hempty]

end IBMMarkovChain

/-! ### 4. Superadditivity and linear speed `ibmMeanSpeed μ ∈ (0, 1]` -/

section IBMSuperadditivityAndSpeed

/-- Every bin up to the front of `ibmTraj ibmBaseConfig ω n` contains at least one particle. -/
theorem one_le_ibmTraj_baseConfig (ω : ℕ → ℕ+) :
    ∀ (n : ℕ) {k : ℤ}, k ≤ (ibmTraj ibmBaseConfig ω n).front →
      1 ≤ (ibmTraj ibmBaseConfig ω n).val k
  | 0, k, hk => by
    rw [ibmTraj_zero, ibmBaseConfig_front] at hk
    simp [ibmTraj_zero, ibmBaseConfig_val_apply, hk]
  | n + 1, k, hk => by
    have ih := fun {j : ℤ} hj ↦ one_le_ibmTraj_baseConfig ω n (k := j) hj
    rw [ibmTraj_succ, ibmStep_front] at hk
    rw [ibmTraj_succ, ibmStep_val_apply]
    split_ifs at hk with hc
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · simp [hc]
      · exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · exact (ih hk).trans (Nat.le_add_right _ _)

/-- Domination by the shifted base configuration. -/
theorem shiftIBM_ibmBaseConfig_tailSum_le_ibmTraj (ω : ℕ → ℕ+) (n : ℕ) (m : ℤ) :
    (shiftIBM (ibmTraj ibmBaseConfig ω n).front ibmBaseConfig).tailSum m ≤
      (ibmTraj ibmBaseConfig ω n).tailSum m := by
  let y := ibmTraj ibmBaseConfig ω n
  rw [IBMConfig.tailSum_def, shiftIBM_front, ibmBaseConfig_front, zero_add, IBMConfig.tailSum_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_le : k ≤ y.front := (Finset.mem_Icc.mp hk).2
  have hk0 : k - y.front ≤ 0 := by omega
  rw [shiftIBM_val_apply, ibmBaseConfig_val_apply,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hk0 hnot]
  exact one_le_ibmTraj_baseConfig ω n hk_le

/-- Monotonicity of tail sums along `ibmTraj` for any common noise sequence `ξ`. -/
theorem ibmTraj_tailSum_mono {x y : IBMConfig} (hxy : ∀ m : ℤ, x.tailSum m ≤ y.tailSum m)
    (ξ : ℕ → ℕ+) : ∀ (n : ℕ) (m : ℤ), (ibmTraj x ξ n).tailSum m ≤ (ibmTraj y ξ n).tailSum m
  | 0, m => hxy m
  | n + 1, m => by
    rw [ibmTraj_succ, ibmTraj_succ]
    exact ibmStep_tailSum_mono (ibmTraj_tailSum_mono hxy ξ n) (ξ n) m

/-- Shift equivariance of `ibmTraj`. -/
@[simp, grind =]
theorem ibmTraj_shiftIBM (d : ℤ) (x : IBMConfig) (ξ : ℕ → ℕ+) :
    ∀ n : ℕ, ibmTraj (shiftIBM d x) ξ n = shiftIBM d (ibmTraj x ξ n)
  | 0 => rfl
  | n + 1 => by
    rw [ibmTraj_succ, ibmTraj_shiftIBM d x ξ n, ibmStep_shiftIBM, ibmTraj_succ]

/-- Cocycle property of `ibmTraj` under time translation of the noise sequence. -/
theorem ibmTraj_add (x₀ : IBMConfig) (ω : ℕ → ℕ+) (m : ℕ) :
    ∀ n : ℕ, ibmTraj x₀ ω (m + n) = ibmTraj (ibmTraj x₀ ω m) (fun k ↦ ω (m + k)) n
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, ibmTraj_succ, ibmTraj_add x₀ ω m n, ibmTraj_succ]

/-- Tail-sum domination implies front-bin inequality. -/
theorem front_le_of_tailSum_le {x y : IBMConfig} (hxy : ∀ m : ℤ, x.tailSum m ≤ y.tailSum m) :
    x.front ≤ y.front :=
  (y.tailSum_pos_iff_le_front x.front).mp
    (lt_of_lt_of_le ((x.tailSum_pos_iff_le_front x.front).mpr le_rfl) (hxy x.front))

/-- Pointwise superadditivity of the front along `ibmTraj ibmBaseConfig`. -/
theorem ibmTraj_baseConfig_front_superadditive (ω : ℕ → ℕ+) (m n : ℕ) :
    (ibmTraj ibmBaseConfig ω m).front +
        (ibmTraj ibmBaseConfig (fun k ↦ ω (m + k)) n).front ≤
      (ibmTraj ibmBaseConfig ω (m + n)).front := by
  have hmono := ibmTraj_tailSum_mono (shiftIBM_ibmBaseConfig_tailSum_le_ibmTraj ω m)
    (fun k ↦ ω (m + k)) n
  have hfront := front_le_of_tailSum_le hmono
  rw [ibmTraj_shiftIBM, shiftIBM_front, ← ibmTraj_add] at hfront
  linarith

/-- Front bounds along `ibmTraj x₀ ω n`: `x₀.front ≤ (ibmTraj x₀ ω n).front ≤ x₀.front + n`. -/
theorem ibmTraj_front_bounds (x₀ : IBMConfig) (ω : ℕ → ℕ+) :
    ∀ n : ℕ, x₀.front ≤ (ibmTraj x₀ ω n).front ∧ (ibmTraj x₀ ω n).front ≤ x₀.front + n
  | 0 => by simp [ibmTraj_zero]
  | n + 1 => by
    obtain ⟨hlo, hhi⟩ := ibmTraj_front_bounds x₀ ω n
    rw [ibmTraj_succ]
    exact ⟨hlo.trans (front_le_ibmStep_front _ _),
      (ibmStep_front_le _ _).trans (by push_cast; linarith)⟩

/-- Expected front at time `n` starting from `ibmBaseConfig`. -/
noncomputable def ibmBaseMeanFront (μ : PMF ℕ+) (n : ℕ) : ℝ :=
  ∫ ω, ((ibmTraj ibmBaseConfig ω n).front : ℝ) ∂(ibmNoiseLaw μ)

/-- Definitional formula for `ibmBaseMeanFront`. -/
theorem ibmBaseMeanFront_def (μ : PMF ℕ+) (n : ℕ) :
    ibmBaseMeanFront μ n =
      ∫ ω, ((ibmTraj ibmBaseConfig ω n).front : ℝ) ∂(ibmNoiseLaw μ) := by rfl

/-- Integrability of the real-cast front along `ibmTraj ibmBaseConfig`. -/
theorem integrable_ibmTraj_front (μ : PMF ℕ+) (n : ℕ) :
    Integrable (fun ω ↦ ((ibmTraj ibmBaseConfig ω n).front : ℝ)) (ibmNoiseLaw μ) := by
  have hmeas : Measurable (fun ω : ℕ → ℕ+ ↦ ((ibmTraj ibmBaseConfig ω n).front : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_front.comp (measurable_ibmTraj ibmBaseConfig n))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨hlo, hhi⟩ := ibmTraj_front_bounds ibmBaseConfig ω n
  rw [ibmBaseConfig_front] at hlo hhi
  rw [zero_add] at hhi
  rw [Real.norm_eq_abs, abs_of_nonneg (Int.cast_nonneg_iff.mpr hlo)]
  exact_mod_cast hhi

/-- Measure preservation of time shifts on `ibmNoiseLaw μ`. -/
theorem measurePreserving_shift_ibmNoiseLaw (μ : PMF ℕ+) (m : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℕ+ ↦ fun k ↦ ω (m + k)) (ibmNoiseLaw μ) (ibmNoiseLaw μ) := by
  refine ⟨measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (m + k), ?_⟩
  rw [ibmNoiseLaw_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ.toMeasure) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (m + k))
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  have hpre :
      (fun (ω : ℕ → ℕ+) (k : ℕ) ↦ ω (m + k)) ⁻¹' ((s : Set ℕ).pi t) =
        ((s.image (m + ·) : Finset ℕ) : Set ℕ).pi fun j ↦ t (j - m) := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Nat.add_sub_cancel_left]
  rw [hpre, Measure.infinitePi_pi _ (fun j _ ↦ ht (j - m)),
    Finset.prod_image fun a _ b _ hab ↦ Nat.add_left_cancel hab]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.add_sub_cancel_left]

/-- Nonnegativity and linear upper bound `0 ≤ ibmBaseMeanFront μ n ≤ n`. -/
theorem ibmBaseMeanFront_bounds (μ : PMF ℕ+) (n : ℕ) :
    0 ≤ ibmBaseMeanFront μ n ∧ ibmBaseMeanFront μ n ≤ n := by
  rw [ibmBaseMeanFront_def]
  have hint := integrable_ibmTraj_front μ n
  refine ⟨integral_nonneg fun ω ↦ ?_, ?_⟩
  · have h0 := (ibmTraj_front_bounds ibmBaseConfig ω n).1
    rw [ibmBaseConfig_front] at h0
    change (0 : ℝ) ≤ _
    exact_mod_cast h0
  · have hle : ∀ ω : ℕ → ℕ+, ((ibmTraj ibmBaseConfig ω n).front : ℝ) ≤ (n : ℝ) := fun ω ↦ by
      have hhi := (ibmTraj_front_bounds ibmBaseConfig ω n).2
      rw [ibmBaseConfig_front, zero_add] at hhi
      exact_mod_cast hhi
    simpa [Measure.real, measure_univ] using integral_mono hint (integrable_const (n : ℝ)) hle

/-- Subadditivity of `n ↦ - ibmBaseMeanFront μ n`. -/
theorem subadditive_neg_ibmBaseMeanFront (μ : PMF ℕ+) :
    Subadditive (fun n ↦ - ibmBaseMeanFront μ n) := by
  intro m n
  have hm := integrable_ibmTraj_front μ m
  have hshift_meas := measurePreserving_shift_ibmNoiseLaw μ m
  have hmeas_n : Measurable (fun ω : ℕ → ℕ+ ↦ ((ibmTraj ibmBaseConfig ω n).front : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_front.comp (measurable_ibmTraj ibmBaseConfig n))
  have hn_int :
      Integrable (fun ω ↦ ((ibmTraj ibmBaseConfig (fun k ↦ ω (m + k)) n).front : ℝ))
        (ibmNoiseLaw μ) :=
    (hshift_meas.integrable_comp hmeas_n.aestronglyMeasurable).mpr (integrable_ibmTraj_front μ n)
  have hn_shift :
      ibmBaseMeanFront μ n =
        ∫ ω, ((ibmTraj ibmBaseConfig (fun k ↦ ω (m + k)) n).front : ℝ) ∂(ibmNoiseLaw μ) := by
    rw [ibmBaseMeanFront_def]
    conv_lhs => rw [← hshift_meas.map_eq]
    rw [integral_map hshift_meas.measurable.aemeasurable
      (by rw [hshift_meas.map_eq]; exact hmeas_n.aestronglyMeasurable)]
  have hmn := integrable_ibmTraj_front μ (m + n)
  have hmono :
      ∫ ω, (((ibmTraj ibmBaseConfig ω m).front : ℝ) +
          ((ibmTraj ibmBaseConfig (fun k ↦ ω (m + k)) n).front : ℝ)) ∂(ibmNoiseLaw μ) ≤
        ibmBaseMeanFront μ (m + n) := by
    refine integral_mono (hm.add hn_int) hmn fun ω ↦ ?_
    exact_mod_cast ibmTraj_baseConfig_front_superadditive ω m n
  rw [integral_add hm hn_int, ← ibmBaseMeanFront_def, ← hn_shift] at hmono
  linarith

/-- Linear front speed `ibmMeanSpeed μ` via Fekete's subadditive limit. -/
noncomputable def ibmMeanSpeed (μ : PMF ℕ+) : ℝ :=
  - (subadditive_neg_ibmBaseMeanFront μ).lim

/-- Definitional formula for `ibmMeanSpeed`. -/
theorem ibmMeanSpeed_def (μ : PMF ℕ+) :
    ibmMeanSpeed μ = - (subadditive_neg_ibmBaseMeanFront μ).lim := by rfl

private lemma bddBelow_neg_ibmBaseMeanFront_div (μ : PMF ℕ+) :
    BddBelow (Set.range fun n : ℕ ↦ (- ibmBaseMeanFront μ n) / n) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle := (ibmBaseMeanFront_bounds μ n).2
    rw [neg_div, neg_le_neg_iff, div_le_one hn_pos]
    exact hle

/-- Convergence of `ibmBaseMeanFront μ n / n` to `ibmMeanSpeed μ`. -/
theorem tendsto_ibmBaseMeanFront_div (μ : PMF ℕ+) :
    Tendsto (fun n : ℕ ↦ ibmBaseMeanFront μ n / n) atTop (𝓝 (ibmMeanSpeed μ)) := by
  have hlim := (subadditive_neg_ibmBaseMeanFront μ).tendsto_lim
    (bddBelow_neg_ibmBaseMeanFront_div μ)
  simpa [ibmMeanSpeed_def, neg_div] using hlim.neg

private lemma ibmTraj_pure_val_le (k : ℕ+) :
    ∀ (n : ℕ) (j : ℤ), (ibmTraj ibmBaseConfig (fun _ ↦ k) n).val j ≤ k
  | 0, j => by
    rw [ibmTraj_zero, ibmBaseConfig_val_apply]
    split_ifs
    · exact k.pos
    · exact Nat.zero_le _
  | n + 1, j => by
    have ih := ibmTraj_pure_val_le k n
    rw [ibmTraj_succ, ibmStep_val_apply]
    split_ifs with hj
    · have htail := (ibmCursor_sandwich (ibmTraj ibmBaseConfig (fun _ ↦ k) n) k).1
      rw [← hj, IBMConfig.tailSum_eq_add_succ] at htail
      omega
    · rw [add_zero]; exact ih j

private lemma ibmTraj_pure_tailSum_shift (k : ℕ+) :
    ∀ n : ℕ, (ibmTraj ibmBaseConfig (fun _ ↦ k) n).tailSum (-(k : ℤ) + 1) = (k : ℕ) + n
  | 0 => by
    have hk : 1 ≤ (k : ℕ) := k.pos
    rw [ibmTraj_zero, ibmBaseConfig_tailSum_of_nonpos (by omega)]
    omega
  | n + 1 => by
    have ih := ibmTraj_pure_tailSum_shift k n
    have hle : -(k : ℤ) + 1 ≤ ibmCursor (ibmTraj ibmBaseConfig (fun _ ↦ k) n) k :=
      (le_ibmCursor_iff _ k).mpr (by omega)
    rw [ibmTraj_succ, ibmStep_tailSum, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, ih]
    omega

private lemma ibmTraj_pure_front_lower_bound (k : ℕ+) (n : ℕ) :
    ((k : ℤ) + n) ≤ ((ibmTraj ibmBaseConfig (fun _ ↦ k) n).front + k) * k := by
  let x := ibmTraj ibmBaseConfig (fun _ ↦ k) n
  have hsum := ibmTraj_pure_tailSum_shift k n
  have hle : x.tailSum (-(k : ℤ) + 1) ≤
      ∑ _j ∈ Finset.Icc (-(k : ℤ) + 1) x.front, (k : ℕ) :=
    Finset.sum_le_sum fun j _ ↦ ibmTraj_pure_val_le k n j
  rw [hsum, Finset.sum_const, smul_eq_mul, Int.card_Icc] at hle
  have hfront0 : 0 ≤ x.front := by
    have := (ibmTraj_front_bounds ibmBaseConfig (fun _ ↦ k) n).1
    rwa [ibmBaseConfig_front] at this
  have hcard : ((x.front + 1 - (-(k : ℤ) + 1)).toNat : ℤ) = x.front + k := by omega
  have hleZ : ((k : ℤ) + n) ≤ ((x.front + 1 - (-(k : ℤ) + 1)).toNat : ℤ) * k := by
    exact_mod_cast hle
  rwa [hcard] at hleZ

private lemma ibmTraj_pure_val_ge_of_lt_front (k : ℕ+) :
    ∀ (n : ℕ) {j : ℤ}, 0 ≤ j → j < (ibmTraj ibmBaseConfig (fun _ ↦ k) n).front →
      (k : ℕ) ≤ (ibmTraj ibmBaseConfig (fun _ ↦ k) n).val j
  | 0, j, hj0, hjf => by rw [ibmTraj_zero, ibmBaseConfig_front] at hjf; omega
  | n + 1, j, hj0, hjf => by
    have ih := fun {m : ℤ} hm0 hmf ↦ ibmTraj_pure_val_ge_of_lt_front k n (j := m) hm0 hmf
    rw [ibmTraj_succ, ibmStep_front] at hjf
    rw [ibmTraj_succ, ibmStep_val_apply]
    set x := ibmTraj ibmBaseConfig (fun _ ↦ k) n
    split_ifs at hjf with hc
    · rcases lt_or_eq_of_le (by omega : j ≤ x.front) with hlt | rfl
      · exact (ih hj0 hlt).trans (Nat.le_add_right _ _)
      · have htail := (ibmCursor_sandwich x k).2
        rw [hc, IBMConfig.tailSum_eq_add_succ,
          x.tailSum_eq_zero_of_front_lt (lt_add_one _), add_zero] at htail
        exact htail.trans (Nat.le_add_right _ _)
    · exact (ih hj0 hjf).trans (Nat.le_add_right _ _)

private lemma ibmTraj_pure_tailSum_zero_le (k : ℕ+) :
    ∀ n : ℕ, (ibmTraj ibmBaseConfig (fun _ ↦ k) n).tailSum 0 ≤ 1 + n
  | 0 => by rw [ibmTraj_zero, ibmBaseConfig_tailSum_of_nonpos le_rfl]; omega
  | n + 1 => by
    have ih := ibmTraj_pure_tailSum_zero_le k n
    rw [ibmTraj_succ, ibmStep_tailSum]
    split_ifs <;> omega

private lemma ibmTraj_pure_front_upper_bound (k : ℕ+) (n : ℕ) :
    (ibmTraj ibmBaseConfig (fun _ ↦ k) n).front * k ≤ n := by
  let x := ibmTraj ibmBaseConfig (fun _ ↦ k) n
  have hfront0 : 0 ≤ x.front := by
    have := (ibmTraj_front_bounds ibmBaseConfig (fun _ ↦ k) n).1
    rwa [ibmBaseConfig_front] at this
  rcases eq_or_lt_of_le hfront0 with hf0 | hf_pos
  · rw [← hf0, zero_mul]; exact Int.natCast_nonneg n
  · have hsplit : Finset.Icc 0 x.front = insert x.front (Finset.Icc 0 (x.front - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have htail_ge : (x.front).toNat * (k : ℕ) + 1 ≤ x.tailSum 0 := by
      rw [IBMConfig.tailSum_def, hsplit, Finset.sum_insert (by simp)]
      have hge1 : 1 ≤ x.val x.front := x.front_pos
      have hsum_ge : (x.front).toNat * (k : ℕ) ≤
          ∑ j ∈ Finset.Icc 0 (x.front - 1), x.val j := by
        have hconst : (x.front).toNat * (k : ℕ) =
            ∑ _j ∈ Finset.Icc 0 (x.front - 1), (k : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, Int.card_Icc]; congr 1; omega
        rw [hconst]
        exact Finset.sum_le_sum fun j hj ↦
          ibmTraj_pure_val_ge_of_lt_front k n (Finset.mem_Icc.mp hj).1
            (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (sub_one_lt _))
      omega
    have hupper := htail_ge.trans (ibmTraj_pure_tailSum_zero_le k n)
    have hupperZ : ((x.front).toNat : ℤ) * k ≤ n := by omega
    rwa [Int.toNat_of_nonneg hfront0] at hupperZ

/-- Strict positivity `0 < ibmMeanSpeed μ` for every `μ : PMF ℕ+`. -/
theorem ibmMeanSpeed_pos (μ : PMF ℕ+) : 0 < ibmMeanSpeed μ := by
  have hex : ∃ r : ℕ+, 0 < μ r := by
    by_contra! hle
    have h0 : ∀ r : ℕ+, μ r = 0 := fun r ↦ le_antisymm (hle r) bot_le
    have htsum := μ.tsum_coe
    simp [h0] at htsum
  obtain ⟨r, hr_pos⟩ := hex
  let M : ℕ := (r : ℕ) * (r : ℕ)
  have hM_pos : 0 < M := Nat.mul_pos r.pos r.pos
  let E : Set (ℕ → ℕ+) := ((Finset.range M : Finset ℕ) : Set ℕ).pi fun _ ↦ ({r} : Set ℕ+)
  have hE_meas : (ibmNoiseLaw μ) E = (μ r) ^ M := by
    rw [ibmNoiseLaw_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.singleton r,
      Finset.prod_const, Finset.card_range, PMF.toMeasure_apply μ (MeasurableSet.singleton r)]
    simp [Set.indicator_apply]
  have hr_ne_top : μ r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.coe_le_one r)
  have hE_pos : 0 < (ibmNoiseLaw μ).real E := by
    rw [measureReal_def, hE_meas, ENNReal.toReal_pow]
    exact pow_pos (ENNReal.toReal_pos hr_pos.ne' hr_ne_top) M
  have hfront_ge : ∀ ω ∈ E, 1 ≤ (ibmTraj ibmBaseConfig ω M).front := fun ω hω ↦ by
    have heq : ibmTraj ibmBaseConfig ω M = ibmTraj ibmBaseConfig (fun _ ↦ r) M :=
      ibmTraj_eq_of_eq_lt ibmBaseConfig M fun j hj ↦ by
        simpa using hω j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
    rw [heq]
    have hlb := ibmTraj_pure_front_lower_bound r M
    have hrk : ((r : ℤ) + M) = (1 + (r : ℤ)) * (r : ℤ) := by
      dsimp [M]; ring
    rw [hrk] at hlb
    have hle_sum : 1 + (r : ℤ) ≤ (ibmTraj ibmBaseConfig (fun _ ↦ r) M).front + r :=
      le_of_mul_le_mul_right hlb (Int.natCast_pos.mpr r.pos)
    omega
  have hint_ind : Integrable (E.indicator fun _ : ℕ → ℕ+ ↦ (1 : ℝ)) (ibmNoiseLaw μ) :=
    (integrable_const (1 : ℝ)).indicator
      (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.singleton r)
  have hmean_ge : (ibmNoiseLaw μ).real E ≤ ibmBaseMeanFront μ M := by
    have hind_eq : ∫ ω, E.indicator (fun _ : ℕ → ℕ+ ↦ (1 : ℝ)) ω ∂(ibmNoiseLaw μ) =
        (ibmNoiseLaw μ).real E := by
      rw [integral_indicator (MeasurableSet.pi (Finset.countable_toSet _)
        fun _ _ ↦ MeasurableSet.singleton r), setIntegral_const, smul_eq_mul, mul_one]
    rw [← hind_eq, ibmBaseMeanFront_def]
    refine integral_mono hint_ind (integrable_ibmTraj_front μ M) fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; exact_mod_cast hfront_ge ω hω
    · rw [Set.indicator_of_notMem hω]
      have h0 := (ibmTraj_front_bounds ibmBaseConfig ω M).1
      rw [ibmBaseConfig_front] at h0
      exact_mod_cast h0
  have hlim_le := (subadditive_neg_ibmBaseMeanFront μ).lim_le_div
    (bddBelow_neg_ibmBaseMeanFront_div μ) hM_pos.ne'
  rw [neg_div] at hlim_le
  have hdiv_le : ibmBaseMeanFront μ M / M ≤ ibmMeanSpeed μ := by
    rw [ibmMeanSpeed_def]; linarith
  exact (div_pos (hE_pos.trans_le hmean_ge) (Nat.cast_pos.mpr hM_pos)).trans_le hdiv_le

/-- Upper bound `ibmMeanSpeed μ ≤ 1` for every `μ : PMF ℕ+`. -/
theorem ibmMeanSpeed_le_one (μ : PMF ℕ+) : ibmMeanSpeed μ ≤ 1 := by
  refine le_of_tendsto (tendsto_ibmBaseMeanFront_div μ) ?_
  refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (ibmBaseMeanFront_bounds μ n).2

/-- Range containment `ibmMeanSpeed μ ∈ Set.Ioc 0 1`. -/
theorem ibmMeanSpeed_mem_Ioc (μ : PMF ℕ+) : ibmMeanSpeed μ ∈ Set.Ioc 0 1 :=
  ⟨ibmMeanSpeed_pos μ, ibmMeanSpeed_le_one μ⟩

/-- Almost-sure linear speed predicate for the infinite bin model with move law `μ`. -/
def IsIBMSpeed (μ : PMF ℕ+) (v : ℝ) : Prop :=
  ∀ x₀ : IBMConfig, ∀ᵐ traj ∂(ibmLaw μ (Measure.dirac x₀)),
    Tendsto (fun n : ℕ ↦ (((traj n).front - x₀.front : ℤ) : ℝ) / n) atTop (𝓝 v)

/-- Definitional formula for `IsIBMSpeed`. -/
theorem isIBMSpeed_def (μ : PMF ℕ+) (v : ℝ) :
    IsIBMSpeed μ v =
      (∀ x₀ : IBMConfig, ∀ᵐ traj ∂(ibmLaw μ (Measure.dirac x₀)),
        Tendsto (fun n : ℕ ↦ (((traj n).front - x₀.front : ℤ) : ℝ) / n) atTop (𝓝 v)) := by rfl

/-- Unfolding equivalence for `IsIBMSpeed`. -/
@[simp, grind =]
theorem isIBMSpeed_iff (μ : PMF ℕ+) (v : ℝ) :
    IsIBMSpeed μ v ↔
      ∀ x₀ : IBMConfig, ∀ᵐ traj ∂(ibmLaw μ (Measure.dirac x₀)),
        Tendsto (fun n : ℕ ↦ (((traj n).front - x₀.front : ℤ) : ℝ) / n) atTop (𝓝 v) :=
  Iff.rfl

/-- Any almost-sure linear speed `v` satisfying `IsIBMSpeed μ v` coincides with `ibmMeanSpeed μ`. -/
theorem eq_ibmMeanSpeed_of_isIBMSpeed {μ : PMF ℕ+} {v : ℝ} (hv : IsIBMSpeed μ v) :
    v = ibmMeanSpeed μ := by
  have hae := hv ibmBaseConfig
  have hlaw := hasLaw_ibmTraj_eq_ibmLaw μ ibmBaseConfig
  have hset_meas : MeasurableSet
      { traj : ℕ → IBMConfig |
        Tendsto (fun n : ℕ ↦ (((traj n).front - ibmBaseConfig.front : ℤ) : ℝ) / n)
          atTop (𝓝 v) } := by
    have hfun : ∀ n : ℕ, Measurable (fun traj : ℕ → IBMConfig ↦
        (((traj n).front - ibmBaseConfig.front : ℤ) : ℝ) / n) := fun n ↦
      (measurable_of_countable fun f : ℤ ↦ ((f - ibmBaseConfig.front : ℤ) : ℝ) / n).comp
        (measurable_front.comp (measurable_pi_apply n))
    exact measurableSet_tendsto_fun hfun measurable_const
  have hae_noise :
      ∀ᵐ ω ∂(ibmNoiseLaw μ),
        Tendsto (fun n : ℕ ↦ ((ibmTraj ibmBaseConfig ω n).front : ℝ) / n) atTop (𝓝 v) := by
    rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable hset_meas] at hae
    simpa [ibmBaseConfig_front] using hae
  have hF_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun ω : ℕ → ℕ+ ↦ ((ibmTraj ibmBaseConfig ω n).front : ℝ) / n)
        (ibmNoiseLaw μ) := fun n ↦
    ((measurable_of_countable fun f : ℤ ↦ (f : ℝ) / n).comp
      (measurable_front.comp (measurable_ibmTraj ibmBaseConfig n))).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ ω ∂(ibmNoiseLaw μ),
      ‖((ibmTraj ibmBaseConfig ω n).front : ℝ) / n‖ ≤ (1 : ℝ) := fun n ↦
    Eventually.of_forall fun ω ↦ by
      obtain ⟨hlo, hhi⟩ := ibmTraj_front_bounds ibmBaseConfig ω n
      rw [ibmBaseConfig_front] at hlo hhi
      rw [zero_add] at hhi
      have hnn : 0 ≤ ((ibmTraj ibmBaseConfig ω n).front : ℝ) / n :=
        div_nonneg (Int.cast_nonneg_iff.mpr hlo) (Nat.cast_nonneg n)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hhi)
  have hdc := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
    (integrable_const (1 : ℝ)) hF_bound hae_noise
  have hlim_v : Tendsto (fun n : ℕ ↦ ibmBaseMeanFront μ n / n) atTop (𝓝 v) := by
    have heq : (fun n : ℕ ↦ ∫ ω, ((ibmTraj ibmBaseConfig ω n).front : ℝ) / n ∂(ibmNoiseLaw μ)) =
        fun n : ℕ ↦ ibmBaseMeanFront μ n / n := by
      ext n
      rw [integral_div, ← ibmBaseMeanFront_def]
    have hconst : ∫ _ω : ℕ → ℕ+, v ∂(ibmNoiseLaw μ) = v := by
      simp [Measure.real, measure_univ]
    rwa [heq, hconst] at hdc
  exact tendsto_nhds_unique hlim_v (tendsto_ibmBaseMeanFront_div μ)

/-- Any almost-sure linear speed `v` satisfying `IsIBMSpeed μ v` lies in `(0, 1]`. -/
theorem mem_Ioc_of_isIBMSpeed {μ : PMF ℕ+} {v : ℝ} (hv : IsIBMSpeed μ v) :
    v ∈ Set.Ioc 0 1 := by
  rw [eq_ibmMeanSpeed_of_isIBMSpeed hv]
  exact ibmMeanSpeed_mem_Ioc μ

/-- Exact deterministic speed formula `ibmMeanSpeed (PMF.pure k) = 1 / k` for every `k : ℕ+`. -/
theorem ibmMeanSpeed_pure (k : ℕ+) : ibmMeanSpeed (PMF.pure k) = 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
  have hlaw : ibmNoiseLaw (PMF.pure k) = Measure.dirac (fun _ : ℕ ↦ k) := by
    rw [ibmNoiseLaw_def]
    simp_rw [PMF.toMeasure_pure]
    exact Measure.infinitePi_dirac (fun _ : ℕ ↦ k)
  have hmean : ∀ n : ℕ, ibmBaseMeanFront (PMF.pure k) n =
      ((ibmTraj ibmBaseConfig (fun _ ↦ k) n).front : ℝ) := fun n ↦ by
    rw [ibmBaseMeanFront_def, hlaw, integral_dirac]
  have hlo : Tendsto (fun n : ℕ ↦ (1 : ℝ) / k - (k : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (k : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hdiv
  have hhi : Tendsto (fun _ : ℕ ↦ (1 : ℝ) / k) atTop (𝓝 (1 / (k : ℝ))) := tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ ↦ ibmBaseMeanFront (PMF.pure k) n / n) atTop
      (𝓝 (1 / (k : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      rw [hmean n]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlb : ((k : ℝ) + n) ≤
          (((ibmTraj ibmBaseConfig (fun _ ↦ k) n).front : ℝ) + k) * k := by
        exact_mod_cast ibmTraj_pure_front_lower_bound k n
      have h1 : (n : ℝ) / k - k ≤ ((ibmTraj ibmBaseConfig (fun _ ↦ k) n).front : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
        linarith
      calc (1 : ℝ) / k - (k : ℝ) / n = ((n : ℝ) / k - k) / n := by
            field_simp [hk_pos.ne', hn_pos.ne']
        _ ≤ ((ibmTraj ibmBaseConfig (fun _ ↦ k) n).front : ℝ) / n :=
            div_le_div_of_nonneg_right h1 hn_pos.le
    · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      rw [hmean n]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hub : ((ibmTraj ibmBaseConfig (fun _ ↦ k) n).front : ℝ) * k ≤ n := by
        exact_mod_cast ibmTraj_pure_front_upper_bound k n
      have h2 : ((ibmTraj ibmBaseConfig (fun _ ↦ k) n).front : ℝ) ≤ n / k :=
        (le_div_iff₀ hk_pos).mpr hub
      calc ((ibmTraj ibmBaseConfig (fun _ ↦ k) n).front : ℝ) / n ≤ (n / k) / n :=
            div_le_div_of_nonneg_right h2 hn_pos.le
        _ = 1 / (k : ℝ) := by field_simp [hk_pos.ne', hn_pos.ne']
  exact tendsto_nhds_unique (tendsto_ibmBaseMeanFront_div (PMF.pure k)) hlim

end IBMSuperadditivityAndSpeed

/-! ### 5. Rescaled IBM, Terlat hydrodynamic limit, and Conjecture 1.1 -/

section HydrodynamicLimitAndConjecture

/-- Strict positivity of `⌊s * w.loc i⌋₊` for `s ≥ 1 / w.loc 0`. -/
theorem floor_mul_loc_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : ℝ}
    (hs : 1 / w.loc ⟨0, hN⟩ ≤ s) (i : Fin N) : 0 < Nat.floor (s * w.loc i) := by
  have ha0 := w.loc_pos ⟨0, hN⟩
  have hs_pos : 0 < s := lt_of_lt_of_le (one_div_pos.mpr ha0) hs
  have h1 : (1 : ℝ) ≤ s * w.loc ⟨0, hN⟩ := (div_le_iff₀ ha0).mp hs
  have hle : w.loc ⟨0, hN⟩ ≤ w.loc i :=
    w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  exact Nat.le_floor (by
    norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left hle hs_pos.le))

/-- Positive integer wrapper `⌊s * w.loc i⌋₊` as an element of `ℕ+`. -/
noncomputable def rescaledLocPNat {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : ℝ}
    (hs : 1 / w.loc ⟨0, hN⟩ ≤ s) (i : Fin N) : ℕ+ :=
  ⟨Nat.floor (s * w.loc i), floor_mul_loc_pos w hN hs i⟩

/-- Underlying natural number of `rescaledLocPNat`. -/
@[simp, grind =]
theorem coe_rescaledLocPNat {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {s : ℝ}
    (hs : 1 / w.loc ⟨0, hN⟩ ≤ s) (i : Fin N) :
    ((rescaledLocPNat w hN hs i : ℕ+) : ℕ) = Nat.floor (s * w.loc i) := by rfl

private noncomputable def rescaledRulePMF {N : ℕ} (w : ParamSpace N)
    (hw_sum : ∑ i : Fin N, w.rate i = 1) : PMF (Fin N) :=
  PMF.ofFintype (fun i : Fin N ↦ ENNReal.ofReal (w.rate i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (w.rate_pos i).le, hw_sum, ENNReal.ofReal_one]

/-- Rescaled move probability distribution $\mu^{(s)} = \sum_{i=1}^N p_i \delta_{\lfloor s a_i
\rfloor}$ on `ℕ+` for $s \ge 1 / a_1$. -/
noncomputable def rescaledIBMMeasure {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (hw_sum : ∑ i : Fin N, w.rate i = 1) (s : ℝ) (hs : 1 / w.loc ⟨0, hN⟩ ≤ s) : PMF ℕ+ :=
  (rescaledRulePMF w hw_sum).map (rescaledLocPNat w hN hs)

/-- Definitional formula for `rescaledIBMMeasure`. -/
theorem rescaledIBMMeasure_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (hw_sum : ∑ i : Fin N, w.rate i = 1) (s : ℝ) (hs : 1 / w.loc ⟨0, hN⟩ ≤ s) :
    rescaledIBMMeasure w hN hw_sum s hs =
      (PMF.ofFintype (fun i : Fin N ↦ ENNReal.ofReal (w.rate i))
          (by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (w.rate_pos i).le,
            hw_sum, ENNReal.ofReal_one])).map (rescaledLocPNat w hN hs) := by rfl

/-- Explicit point-mass evaluation $\mu^{(s)}(k) = \sum_{i=1}^N p_i \mathbf{1}_{\lfloor s a_i
\rfloor = k}$ of `rescaledIBMMeasure`. -/
@[simp, grind =]
theorem rescaledIBMMeasure_apply {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (hw_sum : ∑ i : Fin N, w.rate i = 1) (s : ℝ) (hs : 1 / w.loc ⟨0, hN⟩ ≤ s) (k : ℕ+) :
    rescaledIBMMeasure w hN hw_sum s hs k =
      ∑ i : Fin N, if Nat.floor (s * w.loc i) = (k : ℕ) then ENNReal.ofReal (w.rate i) else 0 := by
  rw [rescaledIBMMeasure, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (k = rescaledLocPNat w hN hs i) ↔ Nat.floor (s * w.loc i) = (k : ℕ) := by
    rw [← PNat.coe_inj, coe_rescaledLocPNat]; exact eq_comm
  simp [rescaledRulePMF, heq]

/-- Measure expansion $\mu^{(s)} = \sum_{i=1}^N p_i \delta_{\lfloor s a_i \rfloor}$ for
`rescaledIBMMeasure`. -/
theorem rescaledIBMMeasure_toMeasure {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (hw_sum : ∑ i : Fin N, w.rate i = 1) (s : ℝ) (hs : 1 / w.loc ⟨0, hN⟩ ≤ s) :
    (rescaledIBMMeasure w hN hw_sum s hs).toMeasure =
      ∑ i : Fin N, ENNReal.ofReal (w.rate i) • Measure.dirac (rescaledLocPNat w hN hs i) := by
  classical
  ext A hA
  rw [PMF.toMeasure_apply _ hA]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]
  have heq :
      (fun k : ℕ+ ↦ if k ∈ A then rescaledIBMMeasure w hN hw_sum s hs k else 0) =
        fun k : ℕ+ ↦ ∑ i : Fin N,
          if k = rescaledLocPNat w hN hs i ∧ k ∈ A then ENNReal.ofReal (w.rate i) else 0 := by
    ext k
    rw [rescaledIBMMeasure_apply]
    by_cases hkA : k ∈ A
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkA h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heqi : (k = rescaledLocPNat w hN hs i) ↔ Nat.floor (s * w.loc i) = (k : ℕ) := by
        rw [← PNat.coe_inj, coe_rescaledLocPNat]; exact eq_comm
      simp [hkA, heqi]
    · simp [hkA]
  rw [heq, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let ki : ℕ+ := rescaledLocPNat w hN hs i
  by_cases hki : ki ∈ A
  · have hfun : (fun k : ℕ+ ↦ if k = ki ∧ k ∈ A then ENNReal.ofReal (w.rate i) else 0) =
        fun k : ℕ+ ↦ if k = ki then ENNReal.ofReal (w.rate i) else 0 := by
      ext k; split_ifs <;> simp_all
    rw [hfun, tsum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hki h, mul_one]
  · have hfun : (fun k : ℕ+ ↦ if k = ki ∧ k ∈ A then ENNReal.ofReal (w.rate i) else 0) =
        fun _ ↦ 0 := by
      ext k; split_ifs with h
      · exact absurd h.2 (h.1 ▸ hki)
      · rfl
    rw [hfun, tsum_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hki, mul_zero]

/-- For $N = 1$, `rescaledIBMMeasure` reduces to the Dirac point mass at
$\lfloor s a_0 \rfloor$. -/
@[simp, grind =]
theorem rescaledIBMMeasure_one (w : ParamSpace 1) (hw_sum : ∑ i : Fin 1, w.rate i = 1) (s : ℝ)
    (hs : 1 / w.loc ⟨0, Nat.one_pos⟩ ≤ s) :
    rescaledIBMMeasure w Nat.one_pos hw_sum s hs =
      PMF.pure (rescaledLocPNat w Nat.one_pos hs 0) := by
  ext k
  have hr0 : w.rate 0 = 1 := by simpa using hw_sum
  rw [rescaledIBMMeasure_apply, Fin.sum_univ_one, hr0, ENNReal.ofReal_one, PMF.pure_apply]
  have heq : Nat.floor (s * w.loc 0) = (k : ℕ) ↔
      k = rescaledLocPNat w Nat.one_pos hs 0 := by
    rw [← PNat.coe_inj, coe_rescaledLocPNat]; exact eq_comm
  simp [heq]

/-- Hydrodynamic limit theorem of Benjamin Terlat (`[Ter24]`, PhD thesis, Université Paris-Saclay,
2024; `main.tex` line 175): convergence in distribution (in probability to the deterministic
limit) of `(1 / s) * X^{(s)}(⌊s t⌋)` in the sup norm on compact intervals `[a, b] ⊆ [0, ∞)`
to `binDyn w hN t · xLim`. -/
def IsTerlatHydrodynamicLimit : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (w : ParamSpace N) (hw_sum : ∑ i : Fin N, w.rate i = 1)
    (x₀ : ℝ → IBMConfig) (xLim : BinConfig),
    (∀ ε > 0, ∀ᶠ s in atTop, ∀ k : ℤ, |((x₀ s).val k : ℝ) / s - xLim.val k| ≤ ε) →
    ∀ (a b : ℝ) (_ha : 0 ≤ a) (_hab : a ≤ b) (ε : ℝ), 0 < ε →
      Tendsto (fun s : ℝ ↦
        if hs : 1 / w.loc ⟨0, hN⟩ ≤ s then
          (ibmLaw (rescaledIBMMeasure w hN hw_sum s hs) (Measure.dirac (x₀ s))).real
            { traj : ℕ → IBMConfig | ∃ (t : ℝ) (ht : 0 ≤ t), t ∈ Set.Icc a b ∧
              ∃ k : ℤ, ε ≤ |((traj (Nat.floor (s * t))).val k : ℝ) / s -
                (binDyn w hN t ht xLim).val k| }
        else 0) atTop (𝓝 0)

/-- Definitional formula for `IsTerlatHydrodynamicLimit`. -/
theorem isTerlatHydrodynamicLimit_def :
    IsTerlatHydrodynamicLimit =
      ∀ (N : ℕ) (hN : 0 < N) (w : ParamSpace N) (hw_sum : ∑ i : Fin N, w.rate i = 1)
        (x₀ : ℝ → IBMConfig) (xLim : BinConfig),
        (∀ ε > 0, ∀ᶠ s in atTop, ∀ k : ℤ, |((x₀ s).val k : ℝ) / s - xLim.val k| ≤ ε) →
        ∀ (a b : ℝ) (_ha : 0 ≤ a) (_hab : a ≤ b) (ε : ℝ), 0 < ε →
          Tendsto (fun s : ℝ ↦
            if hs : 1 / w.loc ⟨0, hN⟩ ≤ s then
              (ibmLaw (rescaledIBMMeasure w hN hw_sum s hs) (Measure.dirac (x₀ s))).real
                { traj : ℕ → IBMConfig | ∃ (t : ℝ) (ht : 0 ≤ t), t ∈ Set.Icc a b ∧
                  ∃ k : ℤ, ε ≤ |((traj (Nat.floor (s * t))).val k : ℝ) / s -
                    (binDyn w hN t ht xLim).val k| }
            else 0) atTop (𝓝 0) := by rfl

/-- Unfolding equivalence for `IsTerlatHydrodynamicLimit`. -/
@[simp]
theorem isTerlatHydrodynamicLimit_iff :
    IsTerlatHydrodynamicLimit ↔
      ∀ (N : ℕ) (hN : 0 < N) (w : ParamSpace N) (hw_sum : ∑ i : Fin N, w.rate i = 1)
        (x₀ : ℝ → IBMConfig) (xLim : BinConfig),
        (∀ ε > 0, ∀ᶠ s in atTop, ∀ k : ℤ, |((x₀ s).val k : ℝ) / s - xLim.val k| ≤ ε) →
        ∀ (a b : ℝ) (_ha : 0 ≤ a) (_hab : a ≤ b) (ε : ℝ), 0 < ε →
          Tendsto (fun s : ℝ ↦
            if hs : 1 / w.loc ⟨0, hN⟩ ≤ s then
              (ibmLaw (rescaledIBMMeasure w hN hw_sum s hs) (Measure.dirac (x₀ s))).real
                { traj : ℕ → IBMConfig | ∃ (t : ℝ) (ht : 0 ≤ t), t ∈ Set.Icc a b ∧
                  ∃ k : ℤ, ε ≤ |((traj (Nat.floor (s * t))).val k : ℝ) / s -
                    (binDyn w hN t ht xLim).val k| }
            else 0) atTop (𝓝 0) := Iff.rfl

/-- Conjecture 1.1 (`main.tex` lines 177–179): as $s \to \infty$, the rescaled speed
$s \cdot v_{\mu^{(s)}}$ of the infinite bin model converges to the front speed
$1 / z_1(\underline{a}, \underline{p})$ of the liquid bin model. -/
def InfBinHydrodynamicSpeedConjecture (N : ℕ) (hN : 0 < N) : Prop :=
  ∀ (w : ParamSpace N) (hw_sum : ∑ i : Fin N, w.rate i = 1),
    Tendsto (fun s : ℝ ↦
      if hs : 1 / w.loc ⟨0, hN⟩ ≤ s then
        s * ibmMeanSpeed (rescaledIBMMeasure w hN hw_sum s hs)
      else 0) atTop (𝓝 (1 / zParam w hN ⟨0, hN⟩))

/-- Definitional formula for `InfBinHydrodynamicSpeedConjecture`. -/
theorem infBinHydrodynamicSpeedConjecture_def (N : ℕ) (hN : 0 < N) :
    InfBinHydrodynamicSpeedConjecture N hN =
      ∀ (w : ParamSpace N) (hw_sum : ∑ i : Fin N, w.rate i = 1),
        Tendsto (fun s : ℝ ↦
          if hs : 1 / w.loc ⟨0, hN⟩ ≤ s then
            s * ibmMeanSpeed (rescaledIBMMeasure w hN hw_sum s hs)
          else 0) atTop (𝓝 (1 / zParam w hN ⟨0, hN⟩)) := by rfl

/-- Unfolding equivalence for `InfBinHydrodynamicSpeedConjecture`. -/
@[simp, grind =]
theorem infBinHydrodynamicSpeedConjecture_iff (N : ℕ) (hN : 0 < N) :
    InfBinHydrodynamicSpeedConjecture N hN ↔
      ∀ (w : ParamSpace N) (hw_sum : ∑ i : Fin N, w.rate i = 1),
        Tendsto (fun s : ℝ ↦
          if hs : 1 / w.loc ⟨0, hN⟩ ≤ s then
            s * ibmMeanSpeed (rescaledIBMMeasure w hN hw_sum s hs)
          else 0) atTop (𝓝 (1 / zParam w hN ⟨0, hN⟩)) := Iff.rfl

/-- Unconditional verification of Conjecture 1.1 for `N = 1`: when $p_1 = 1$,
$\mu^{(s)} = \delta_{\lfloor s a_1 \rfloor}$ has speed $1 / \lfloor s a_1 \rfloor$, so
$s v_{\mu^{(s)}} = s / \lfloor s a_1 \rfloor \to 1 / a_1 = 1 / z_1(w)$. -/
theorem infBinHydrodynamicSpeedConjecture_one :
    InfBinHydrodynamicSpeedConjecture 1 Nat.one_pos := by
  intro w hw_sum
  have hz : zParam w Nat.one_pos ⟨0, Nat.one_pos⟩ = w.loc 0 := by
    have hloc := loc_eq_sum_stationaryInv w Nat.one_pos ⟨0, Nat.one_pos⟩
    have hr0 : w.rate 0 = 1 := by simpa using hw_sum
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
    have hnn : 0 ≤ stationaryInv w Nat.one_pos (w.loc 0) :=
      stationaryInv_nonneg w Nat.one_pos (w.loc 0)
    rw [Fin.sum_univ_one] at hloc
    simp only [h0, hr0, one_mul, sub_self, zero_add, max_eq_left hnn] at hloc
    rw [zParam_mk_zero, h0, ← hloc]
  let a := w.loc 0
  have ha_pos : 0 < a := w.loc_pos 0
  have hfloor_tend : Tendsto (fun s : ℝ ↦ (Nat.floor (s * a) : ℝ) / s) atTop (𝓝 a) := by
    have hlo : Tendsto (fun s : ℝ ↦ a - 1 / s) atTop (𝓝 a) := by
      have h0 : Tendsto (fun s : ℝ ↦ (1 : ℝ) / s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · refine eventually_atTop.mpr ⟨1 / a, fun s hs ↦ ?_⟩
      have hs_pos : 0 < s := lt_of_lt_of_le (one_div_pos.mpr ha_pos) hs
      have hlt : s * a - 1 < (Nat.floor (s * a) : ℝ) := by
        linarith [Nat.lt_floor_add_one (R := ℝ) (s * a)]
      calc a - 1 / s = (s * a - 1) / s := by field_simp [hs_pos.ne']
        _ ≤ (Nat.floor (s * a) : ℝ) / s := div_le_div_of_nonneg_right hlt.le hs_pos.le
    · refine eventually_atTop.mpr ⟨1 / a, fun s hs ↦ ?_⟩
      have hs_pos : 0 < s := lt_of_lt_of_le (one_div_pos.mpr ha_pos) hs
      have hle : (Nat.floor (s * a) : ℝ) ≤ s * a := Nat.floor_le (mul_nonneg hs_pos.le ha_pos.le)
      calc (Nat.floor (s * a) : ℝ) / s ≤ (s * a) / s := div_le_div_of_nonneg_right hle hs_pos.le
        _ = a := by field_simp [hs_pos.ne']
  have hinv_tend : Tendsto (fun s : ℝ ↦ ((Nat.floor (s * a) : ℝ) / s)⁻¹) atTop (𝓝 (1 / a)) := by
    simpa [one_div] using hfloor_tend.inv₀ ha_pos.ne'
  rw [hz]
  refine hinv_tend.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / a)] with s hs
  split_ifs with hs'
  · rw [rescaledIBMMeasure_one w hw_sum s hs', ibmMeanSpeed_pure, coe_rescaledLocPNat]
    dsimp [a]
    rw [inv_div, one_div]
    exact div_eq_mul_inv _ _
  · exact absurd hs hs'

end HydrodynamicLimitAndConjecture

end Papers.arxiv_2504_00301

end
