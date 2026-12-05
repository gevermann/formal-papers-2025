module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2504_04308.GlaWpgd
public import Papers.arxiv_2504_04308.WpgdConvexity

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Task Delimiter Prompt, Context Gating, and Weight Realization for One-Layer GLA

This module formalizes the multi-task delimiter prompt construction, extended attention matrices,
general GLA-to-WPGD reduction on delimiter prompts, context-only scalar and vector gating
parameterizations, block-averaging risk reduction, and weight-space approximation and exact
realization theorems for one-layer Gated Linear Attention from `sec/gla_landscape.tex` and
`supp/supp_gla_optim.tex` of `arXiv:2504.04308v1`, under standard Lean axioms.

## Main declarations

* `sampleOffset`, `taskOfSample`, `blockExpand`: cumulative block offsets, unique task-block
  lookup, and block-constant vector expansion.
* `samplePos`, `delimPos`, `promptPosEquiv`, `mtlPrompt`: sample and delimiter positions,
  non-query position bijection, and multi-task prompt encoding.
* `extBlockMatrix`, `extPadZeroMatrix`, `extUnitLastMatrix`, `extColLastMatrix`,
  `glaOutput_mtlPrompt_extColLast_coord`, `glaOutput_mtlPrompt_scalar`,
  `glaOutput_mtlPrompt_vector`: extended attention matrices and general reduction of single-layer
  GLA on delimiter prompts to feature-wise and sample-wise WPGD.
* `IsDelimiterGateAssum`, `contextScalarGate`, `contextVectorGate`, `contextScalarWeights`,
  `monotoneWeightSet`, `scalarGateWeightSet`, `blockConstWeightSet`: delimiter-gate assumption,
  context-only gates, data-independent cumulative sample weights, and constrained weight spaces.
* `IsBlockMultitask`, `blockAvgVec`, `blockAvgWeight`, `wpgdRisk_blockAvgWeight_le`,
  `exists_contextScalarWeights_approx`, `exists_contextScalarWeights_eq`: block-constant task
  structure, monotone-preserving block averaging, risk dominance, uniform density on
  `scalarGateWeightSet`, and exact realization when `0` and `1` lie in `Set.range ϕ`.

## Source correspondence

* Section `Multi-task prompt model` and `Loss landscape of one-layer GLA` (`sec/gla_landscape.tex`):
  `mtl prompt`, `att mtx res delimiter`, `assum delimiter gate`, `K task X y`, `thm:gla optim`,
  and `thm:gla optim vector`.
* Appendix `Loss landscape of 1-layer GLA` (`supp/supp_gla_optim.tex`): Steps 1–3 of the scalar
  gating landscape proof (`app:proof gla optim`) and vector gating decomposition
  (`app:gla optim vector`).
-/

namespace Papers.arxiv_2504_04308

public section

noncomputable section

open Matrix
open scoped BigOperators

/-! ### 1. Multi-Task Block Indexing -/

/-- Cumulative sample count preceding task block `k`. -/
def sampleOffset {K : ℕ} (taskLen : Fin K → ℕ) (k : Fin K) : ℕ :=
  ∑ j ∈ Finset.Iio k, taskLen j

/-- Defining formula for `sampleOffset`. -/
theorem sampleOffset_def {K : ℕ} (taskLen : Fin K → ℕ) (k : Fin K) :
    sampleOffset taskLen k = ∑ j ∈ Finset.Iio k, taskLen j := by rfl

/-- Adding `taskLen k` to `sampleOffset taskLen k` yields the sum over `Finset.Iic k`. -/
theorem sampleOffset_add_taskLen_eq_sum_Iic {K : ℕ} (taskLen : Fin K → ℕ) (k : Fin K) :
    sampleOffset taskLen k + taskLen k = ∑ j ∈ Finset.Iic k, taskLen j := by
  have hins : insert k (Finset.Iio k) = Finset.Iic k := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_Iic, Fin.ext_iff,
      Fin.lt_def, Fin.le_def]; omega
  rw [← hins, Finset.sum_insert (by simp), sampleOffset_def, add_comm]

/-- Monotonicity of `sampleOffset`. -/
theorem sampleOffset_mono {K : ℕ} (taskLen : Fin K → ℕ) : Monotone (sampleOffset taskLen) :=
  fun _ _ hk ↦ Finset.sum_le_sum_of_subset fun _ hj ↦
    Finset.mem_Iio.mpr (lt_of_lt_of_le (Finset.mem_Iio.mp hj) hk)

/-- For `k₁ < k₂`, the end of block `k₁` is at most the start of block `k₂`. -/
theorem sampleOffset_add_taskLen_le_of_lt {K : ℕ} (taskLen : Fin K → ℕ) {k₁ k₂ : Fin K}
    (hk : k₁ < k₂) : sampleOffset taskLen k₁ + taskLen k₁ ≤ sampleOffset taskLen k₂ := by
  rw [sampleOffset_add_taskLen_eq_sum_Iic, sampleOffset_def]
  exact Finset.sum_le_sum_of_subset fun _ hj ↦
    Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hj) hk)

/-- Every block end is bounded by the total sample count. -/
theorem sampleOffset_add_taskLen_le_sum {K : ℕ} (taskLen : Fin K → ℕ) (k : Fin K) :
    sampleOffset taskLen k + taskLen k ≤ ∑ j : Fin K, taskLen j := by
  rw [sampleOffset_add_taskLen_eq_sum_Iic]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Existence and uniqueness of the task block containing sample `i : Fin n`. -/
theorem existsUnique_taskOfSample {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (i : Fin n) :
    ∃! k : Fin K, sampleOffset taskLen k ≤ i.val ∧ i.val < sampleOffset taskLen k + taskLen k := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hn; subst hn; exact i.elim0
  let kLast : Fin K := ⟨K - 1, by omega⟩
  have hLast : sampleOffset taskLen kLast + taskLen kLast = n := by
    rw [sampleOffset_add_taskLen_eq_sum_Iic, ← hn]
    exact Finset.sum_congr (by ext m; simp [Fin.le_def, kLast]; omega) fun _ _ ↦ rfl
  let T := Finset.univ.filter (fun k : Fin K ↦ i.val < sampleOffset taskLen k + taskLen k)
  have hT : T.Nonempty := ⟨kLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let k := T.min' hT
  have hk_lt : i.val < sampleOffset taskLen k + taskLen k :=
    (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
  have hk_le : sampleOffset taskLen k ≤ i.val := by
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · rw [sampleOffset_def]; convert Nat.zero_le i.val
      exact Finset.sum_eq_zero fun m hm ↦ absurd (Finset.mem_Iio.mp hm) (by simp [Fin.lt_def, hk0])
    · let k' : Fin K := ⟨k.val - 1, by omega⟩
      have hk'not : k' ∉ T := fun hmem ↦
        not_lt_of_ge (Finset.min'_le T k' hmem) (by simp [Fin.lt_def, k']; omega)
      have hle : sampleOffset taskLen k' + taskLen k' ≤ i.val :=
        le_of_not_gt fun hgt ↦ hk'not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have heq : sampleOffset taskLen k' + taskLen k' = sampleOffset taskLen k := by
        rw [sampleOffset_add_taskLen_eq_sum_Iic, sampleOffset_def]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m; simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def, k']; omega
      exact heq ▸ hle
  refine ⟨k, ⟨hk_le, hk_lt⟩, fun k' hk' ↦ ?_⟩
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · have := sampleOffset_add_taskLen_le_of_lt taskLen hlt; omega
  · rfl
  · have := sampleOffset_add_taskLen_le_of_lt taskLen hgt; omega

/-- Unique task index `k : Fin K` to which concatenated sample `i : Fin n` belongs. -/
def taskOfSample {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (i : Fin n) : Fin K :=
  (existsUnique_taskOfSample taskLen hn i).choose

section TaskIndexing

variable {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)

/-- Lower interval bound `sampleOffset taskLen (taskOfSample taskLen hn i) ≤ i.val`. -/
theorem sampleOffset_taskOfSample_le (i : Fin n) :
    sampleOffset taskLen (taskOfSample taskLen hn i) ≤ i.val :=
  (existsUnique_taskOfSample taskLen hn i).choose_spec.1.1

/-- Upper interval bound `i.val < sampleOffset ... + taskLen ...` for `taskOfSample`. -/
theorem lt_sampleOffset_add_taskLen_taskOfSample (i : Fin n) :
    i.val < sampleOffset taskLen (taskOfSample taskLen hn i) +
      taskLen (taskOfSample taskLen hn i) :=
  (existsUnique_taskOfSample taskLen hn i).choose_spec.1.2

/-- Defining characterization of `taskOfSample`. -/
theorem taskOfSample_eq_iff {i : Fin n} {k : Fin K} :
    taskOfSample taskLen hn i = k ↔
      sampleOffset taskLen k ≤ i.val ∧ i.val < sampleOffset taskLen k + taskLen k :=
  ⟨by rintro rfl; exact ⟨sampleOffset_taskOfSample_le taskLen hn i,
      lt_sampleOffset_add_taskLen_taskOfSample taskLen hn i⟩,
    fun hk ↦ ((existsUnique_taskOfSample taskLen hn i).choose_spec.2 k hk).symm⟩

/-- The task containing sample `i` has strictly positive sample count. -/
theorem taskLen_taskOfSample_pos (i : Fin n) : 0 < taskLen (taskOfSample taskLen hn i) := by
  have := sampleOffset_taskOfSample_le taskLen hn i
  have := lt_sampleOffset_add_taskLen_taskOfSample taskLen hn i; omega

/-- Monotonicity of `taskOfSample`. -/
theorem taskOfSample_mono : Monotone (taskOfSample taskLen hn) := fun i j hij ↦ by
  by_contra hlt
  have := sampleOffset_taskOfSample_le taskLen hn i
  have := lt_sampleOffset_add_taskLen_taskOfSample taskLen hn j
  have := sampleOffset_add_taskLen_le_of_lt taskLen (lt_of_not_ge hlt)
  have hij' : i.val ≤ j.val := hij; omega

/-- Number of samples belonging to task `k` equals `taskLen k`. -/
theorem card_filter_taskOfSample_eq (k : Fin K) :
    (Finset.univ.filter (fun i : Fin n ↦ taskOfSample taskLen hn i = k)).card = taskLen k := by
  have hbound : sampleOffset taskLen k + taskLen k ≤ n :=
    hn ▸ sampleOffset_add_taskLen_le_sum taskLen k
  let f : Fin (taskLen k) → Fin n := fun r ↦ ⟨sampleOffset taskLen k + r.val, by omega⟩
  have hinj : Function.Injective f := fun _ _ h ↦ by simp only [f, Fin.mk.injEq] at h; ext; omega
  have hset : Finset.univ.filter (fun i : Fin n ↦ taskOfSample taskLen hn i = k) =
      Finset.univ.image f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, taskOfSample_eq_iff,
      Finset.mem_image, f]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.val - sampleOffset taskLen k, by omega⟩, by ext; simp; omega⟩,
      by rintro ⟨r, rfl⟩; simp⟩
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]

end TaskIndexing

/-- Fiberwise sum identity over concatenated samples grouped by `taskOfSample`. -/
theorem sum_comp_taskOfSample {K n : ℕ} {M : Type*} [AddCommMonoid M]
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (f : Fin K → M) :
    ∑ i : Fin n, f (taskOfSample taskLen hn i) = ∑ k : Fin K, taskLen k • f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := taskOfSample taskLen hn)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
    Finset.sum_const, card_filter_taskOfSample_eq]

/-- Expands a task-level vector `w : Fin K → ℝ` into a block-constant sample vector in `ℝ^n`. -/
def blockExpand {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (w : Fin K → ℝ) : Fin n → ℝ :=
  fun i ↦ w (taskOfSample taskLen hn i)

/-- Unfolding formula for `blockExpand`. -/
theorem blockExpand_def {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (w : Fin K → ℝ) :
    blockExpand taskLen hn w = fun i ↦ w (taskOfSample taskLen hn i) := by rfl

/-- Coordinate evaluation of `blockExpand`. -/
@[simp] theorem blockExpand_apply {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (w : Fin K → ℝ) (i : Fin n) :
    blockExpand taskLen hn w i = w (taskOfSample taskLen hn i) := by rfl

/-- Sum of entries of `blockExpand taskLen hn w`. -/
theorem sum_blockExpand {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (w : Fin K → ℝ) :
    ∑ i : Fin n, blockExpand taskLen hn w i = ∑ k : Fin K, (taskLen k : ℝ) * w k := by
  simp only [blockExpand_apply, sum_comp_taskOfSample, nsmul_eq_mul]

/-- Dot product of two block-constant sample vectors expanded from `Fin K → ℝ`. -/
theorem blockExpand_dotProduct_blockExpand {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (u v : Fin K → ℝ) :
    blockExpand taskLen hn u ⬝ᵥ blockExpand taskLen hn v =
      ∑ k : Fin K, (taskLen k : ℝ) * (u k * v k) :=
  (sum_comp_taskOfSample taskLen hn (fun k ↦ u k * v k)).trans (by simp [nsmul_eq_mul])

/-! ### 2. Multi-Task Delimiter Prompt and Extended Attention Matrices -/

/-- Prompt position of sample `i : Fin n` in the `(n + K + 1)`-token delimiter prompt. -/
def samplePos {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (i : Fin n) : Fin (n + K + 1) :=
  ⟨i.val + (taskOfSample taskLen hn i).val,
    by have := i.isLt; have := (taskOfSample taskLen hn i).isLt; omega⟩

/-- Prompt position of delimiter `k : Fin K` in the `(n + K + 1)`-token delimiter prompt. -/
def delimPos {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (k : Fin K) : Fin (n + K + 1) :=
  ⟨(∑ m ∈ Finset.Iic k, taskLen m) + k.val, by
    have : ∑ m ∈ Finset.Iic k, taskLen m ≤ n :=
      hn ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have := k.isLt; omega⟩

section PromptPositions

variable {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)

/-- Defining formula for `samplePos`. -/
theorem samplePos_def (i : Fin n) :
    samplePos taskLen hn i = ⟨i.val + (taskOfSample taskLen hn i).val,
      by have := i.isLt; have := (taskOfSample taskLen hn i).isLt; omega⟩ := by rfl

/-- Value of `samplePos`. -/
@[simp] theorem samplePos_val (i : Fin n) :
    (samplePos taskLen hn i).val = i.val + (taskOfSample taskLen hn i).val := by rfl

/-- Every sample position strictly precedes `Fin.last (n + K)`. -/
theorem samplePos_lt_last (i : Fin n) : samplePos taskLen hn i < Fin.last (n + K) := by
  rw [Fin.lt_def, samplePos_val, Fin.val_last]
  have := i.isLt; have := (taskOfSample taskLen hn i).isLt; omega

/-- Defining formula for `delimPos`. -/
theorem delimPos_def (k : Fin K) :
    delimPos taskLen hn k = ⟨(∑ m ∈ Finset.Iic k, taskLen m) + k.val, by
      have : ∑ m ∈ Finset.Iic k, taskLen m ≤ n :=
        hn ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have := k.isLt; omega⟩ := by rfl

/-- Value of `delimPos`. -/
@[simp] theorem delimPos_val (k : Fin K) :
    (delimPos taskLen hn k).val = (∑ m ∈ Finset.Iic k, taskLen m) + k.val := by rfl

/-- Every delimiter position strictly precedes `Fin.last (n + K)`. -/
theorem delimPos_lt_last (k : Fin K) : delimPos taskLen hn k < Fin.last (n + K) := by
  rw [Fin.lt_def, delimPos_val, Fin.val_last]
  have : ∑ m ∈ Finset.Iic k, taskLen m ≤ n :=
    hn ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have := k.isLt; omega

/-- Ordering equivalence `samplePos ... i ≤ samplePos ... j ↔ i ≤ j`. -/
@[simp] theorem samplePos_le_samplePos_iff {i j : Fin n} :
    samplePos taskLen hn i ≤ samplePos taskLen hn j ↔ i ≤ j := by
  rw [Fin.le_def, samplePos_val, samplePos_val]
  refine ⟨fun h ↦ ?_, fun hij ↦ ?_⟩
  · by_contra hji; have hlt : j < i := lt_of_not_ge hji
    have hm : (taskOfSample taskLen hn j).val ≤ (taskOfSample taskLen hn i).val :=
      taskOfSample_mono taskLen hn hlt.le
    have hlt' : j.val < i.val := hlt; omega
  · have hm : (taskOfSample taskLen hn i).val ≤ (taskOfSample taskLen hn j).val :=
      taskOfSample_mono taskLen hn hij
    have hij' : i.val ≤ j.val := hij; omega

/-- Strict ordering equivalence `samplePos ... i < samplePos ... j ↔ i < j`. -/
@[simp] theorem samplePos_lt_samplePos_iff {i j : Fin n} :
    samplePos taskLen hn i < samplePos taskLen hn j ↔ i < j := by
  rw [lt_iff_not_ge, samplePos_le_samplePos_iff, lt_iff_not_ge]

/-- Injectivity of `samplePos`. -/
theorem samplePos_injective : Function.Injective (samplePos taskLen hn) :=
  fun _ _ h ↦ le_antisymm ((samplePos_le_samplePos_iff taskLen hn).mp h.le)
    ((samplePos_le_samplePos_iff taskLen hn).mp h.ge)

/-- Strict ordering equivalence `delimPos ... k₁ < delimPos ... k₂ ↔ k₁ < k₂`. -/
@[simp] theorem delimPos_lt_delimPos_iff {k₁ k₂ : Fin K} :
    delimPos taskLen hn k₁ < delimPos taskLen hn k₂ ↔ k₁ < k₂ := by
  have hmono : ∀ {a b : Fin K}, a < b → delimPos taskLen hn a < delimPos taskLen hn b := by
    intro a b hab; rw [Fin.lt_def, delimPos_val, delimPos_val]
    have hsum : ∑ m ∈ Finset.Iic a, taskLen m ≤ ∑ m ∈ Finset.Iic b, taskLen m :=
      Finset.sum_le_sum_of_subset fun _ hm ↦
        Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hm) hab.le)
    have hab' : a.val < b.val := hab; omega
  refine ⟨fun h ↦ ?_, hmono⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (lt_irrefl _)
  · exact absurd (lt_trans h (hmono hgt)) (lt_irrefl _)

/-- Ordering equivalence `delimPos ... k₁ ≤ delimPos ... k₂ ↔ k₁ ≤ k₂`. -/
@[simp] theorem delimPos_le_delimPos_iff {k₁ k₂ : Fin K} :
    delimPos taskLen hn k₁ ≤ delimPos taskLen hn k₂ ↔ k₁ ≤ k₂ := by
  rw [← not_lt, delimPos_lt_delimPos_iff, not_lt]

/-- Injectivity of `delimPos`. -/
theorem delimPos_injective : Function.Injective (delimPos taskLen hn) :=
  fun _ _ h ↦ le_antisymm ((delimPos_le_delimPos_iff taskLen hn).mp h.le)
    ((delimPos_le_delimPos_iff taskLen hn).mp h.ge)

private lemma samplePos_lt_delimPos_of_le {i : Fin n} {k : Fin K}
    (hk : taskOfSample taskLen hn i ≤ k) : samplePos taskLen hn i < delimPos taskLen hn k := by
  rw [Fin.lt_def, samplePos_val, delimPos_val, ← sampleOffset_add_taskLen_eq_sum_Iic]
  have hi := lt_sampleOffset_add_taskLen_taskOfSample taskLen hn i
  have hsum : sampleOffset taskLen (taskOfSample taskLen hn i) +
      taskLen (taskOfSample taskLen hn i) ≤ sampleOffset taskLen k + taskLen k := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact le_trans (sampleOffset_add_taskLen_le_of_lt taskLen hlt) (Nat.le_add_right _ _)
  have hk' : (taskOfSample taskLen hn i).val ≤ k.val := hk; omega

private lemma delimPos_lt_samplePos_of_lt {k : Fin K} {i : Fin n}
    (hk : k < taskOfSample taskLen hn i) : delimPos taskLen hn k < samplePos taskLen hn i := by
  rw [Fin.lt_def, delimPos_val, samplePos_val, ← sampleOffset_add_taskLen_eq_sum_Iic]
  have hi := sampleOffset_taskOfSample_le taskLen hn i
  have hsum := sampleOffset_add_taskLen_le_of_lt taskLen hk
  have hk' : k.val < (taskOfSample taskLen hn i).val := hk; omega

/-- Sample positions and delimiter positions are disjoint. -/
theorem samplePos_ne_delimPos (i : Fin n) (k : Fin K) :
    samplePos taskLen hn i ≠ delimPos taskLen hn k := by
  rcases le_or_gt (taskOfSample taskLen hn i) k with hle | hgt
  · exact (samplePos_lt_delimPos_of_le taskLen hn hle).ne
  · exact (delimPos_lt_samplePos_of_lt taskLen hn hgt).ne'

/-- Sample `i` precedes delimiter `k` if and only if `taskOfSample ... i ≤ k`. -/
@[simp] theorem samplePos_lt_delimPos_iff {i : Fin n} {k : Fin K} :
    samplePos taskLen hn i < delimPos taskLen hn k ↔ taskOfSample taskLen hn i ≤ k :=
  ⟨fun h ↦ by
    by_contra hgt; exact lt_asymm h (delimPos_lt_samplePos_of_lt taskLen hn (lt_of_not_ge hgt)),
    samplePos_lt_delimPos_of_le taskLen hn⟩

/-- Delimiter `k` precedes sample `i` if and only if `k < taskOfSample ... i`. -/
@[simp] theorem delimPos_lt_samplePos_iff {k : Fin K} {i : Fin n} :
    delimPos taskLen hn k < samplePos taskLen hn i ↔ k < taskOfSample taskLen hn i :=
  ⟨fun h ↦ by
    by_contra hge; exact lt_asymm h (samplePos_lt_delimPos_of_le taskLen hn (le_of_not_gt hge)),
    delimPos_lt_samplePos_of_lt taskLen hn⟩

end PromptPositions

private def promptPosMap {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    Fin n ⊕ Fin K → Fin (n + K)
  | Sum.inl i => ⟨(samplePos taskLen hn i).val, samplePos_lt_last taskLen hn i⟩
  | Sum.inr k => ⟨(delimPos taskLen hn k).val, delimPos_lt_last taskLen hn k⟩

private lemma promptPosMap_bijective {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    Function.Bijective (promptPosMap taskLen hn) := by
  rw [Fintype.bijective_iff_injective_and_card]; refine ⟨?_, by simp⟩
  rintro (i₁ | k₁) (i₂ | k₂) h <;> simp only [promptPosMap, Fin.mk.injEq] at h
  · exact congrArg Sum.inl (samplePos_injective taskLen hn (Fin.ext h))
  · exact absurd (Fin.ext h) (samplePos_ne_delimPos taskLen hn i₁ k₂)
  · exact absurd (Fin.ext h.symm) (samplePos_ne_delimPos taskLen hn i₂ k₁)
  · exact congrArg Sum.inr (delimPos_injective taskLen hn (Fin.ext h))

/-- Bijection between `Fin n ⊕ Fin K` and non-query prompt positions `Fin (n + K)`. -/
def promptPosEquiv {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    Fin n ⊕ Fin K ≃ Fin (n + K) :=
  Equiv.ofBijective (promptPosMap taskLen hn) (promptPosMap_bijective taskLen hn)

/-- Evaluation of `promptPosEquiv` on `Sum.inl i`. -/
@[simp] theorem promptPosEquiv_inl {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (i : Fin n) : promptPosEquiv taskLen hn (Sum.inl i) =
      ⟨(samplePos taskLen hn i).val, samplePos_lt_last taskLen hn i⟩ := by rfl

/-- Evaluation of `promptPosEquiv` on `Sum.inr k`. -/
@[simp] theorem promptPosEquiv_inr {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (k : Fin K) : promptPosEquiv taskLen hn (Sum.inr k) =
      ⟨(delimPos taskLen hn k).val, delimPos_lt_last taskLen hn k⟩ := by rfl

/-- Every prompt position strictly before `Fin.last (n + K)` is either a unique sample position
or a unique delimiter position. -/
theorem eq_samplePos_or_delimPos_of_lt_last {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) {t : Fin (n + K + 1)} (ht : t < Fin.last (n + K)) :
    (∃! i : Fin n, t = samplePos taskLen hn i) ∨ (∃! k : Fin K, t = delimPos taskLen hn k) := by
  rcases hsym : (promptPosEquiv taskLen hn).symm ⟨t.val, ht⟩ with i | k
  · have happ := congrArg (promptPosEquiv taskLen hn) hsym
    rw [Equiv.apply_symm_apply, promptPosEquiv_inl] at happ
    have hti : t = samplePos taskLen hn i := Fin.ext (congrArg (Fin.val : Fin (n + K) → ℕ) happ)
    exact Or.inl ⟨i, hti, fun _ hj ↦ samplePos_injective taskLen hn (hj.symm.trans hti)⟩
  · have happ := congrArg (promptPosEquiv taskLen hn) hsym
    rw [Equiv.apply_symm_apply, promptPosEquiv_inr] at happ
    have htk : t = delimPos taskLen hn k := Fin.ext (congrArg (Fin.val : Fin (n + K) → ℕ) happ)
    exact Or.inr ⟨k, htk, fun _ hm ↦ delimPos_injective taskLen hn (hm.symm.trans htk)⟩

/-- Multi-task delimiter prompt matrix encoding sample pairs `(X i, y i)` with context `c₀`,
delimiters `[0; cDelim k]`, and query `[x; 0; c₀]`. -/
def mtlPrompt {K n d p : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ)
    (t : Fin (n + K + 1)) : Fin ((d + 1) + p) → ℝ :=
  if ht : t.val < n + K then
    match (promptPosEquiv taskLen hn).symm ⟨t.val, ht⟩ with
    | Sum.inl i => Fin.append (Fin.snoc (X i) (y i)) c₀
    | Sum.inr k => Fin.append 0 (cDelim k)
  else Fin.append (Fin.snoc x 0) c₀

/-- Defining formula for `mtlPrompt`. -/
theorem mtlPrompt_def {K n d p : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (t : Fin (n + K + 1)) :
    mtlPrompt taskLen hn c₀ cDelim X y x t =
      if ht : t.val < n + K then
        match (promptPosEquiv taskLen hn).symm ⟨t.val, ht⟩ with
        | Sum.inl i => Fin.append (Fin.snoc (X i) (y i)) c₀
        | Sum.inr k => Fin.append 0 (cDelim k)
      else Fin.append (Fin.snoc x 0) c₀ := by rfl

/-- Token of `mtlPrompt` at sample position `samplePos taskLen hn i`. -/
@[simp] theorem mtlPrompt_samplePos {K n d p : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    mtlPrompt taskLen hn c₀ cDelim X y x (samplePos taskLen hn i) =
      Fin.append (Fin.snoc (X i) (y i)) c₀ := by
  have ht : (samplePos taskLen hn i).val < n + K := samplePos_lt_last taskLen hn i
  rw [mtlPrompt_def]; simp only [ht, ↓reduceDIte]
  rw [show (⟨(samplePos taskLen hn i).val, ht⟩ : Fin (n + K)) =
    promptPosEquiv taskLen hn (Sum.inl i) from rfl, Equiv.symm_apply_apply]

/-- Token of `mtlPrompt` at delimiter position `delimPos taskLen hn k`. -/
@[simp] theorem mtlPrompt_delimPos {K n d p : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (k : Fin K) :
    mtlPrompt taskLen hn c₀ cDelim X y x (delimPos taskLen hn k) = Fin.append 0 (cDelim k) := by
  have ht : (delimPos taskLen hn k).val < n + K := delimPos_lt_last taskLen hn k
  rw [mtlPrompt_def]; simp only [ht, ↓reduceDIte]
  rw [show (⟨(delimPos taskLen hn k).val, ht⟩ : Fin (n + K)) =
    promptPosEquiv taskLen hn (Sum.inr k) from rfl, Equiv.symm_apply_apply]

/-- Query token of `mtlPrompt` at `Fin.last (n + K)`. -/
@[simp] theorem mtlPrompt_last {K n d p : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    mtlPrompt taskLen hn c₀ cDelim X y x (Fin.last (n + K)) = Fin.append (Fin.snoc x 0) c₀ := by
  rw [mtlPrompt_def]; simp

private lemma sum_prompt_split {K n : ℕ} {M : Type*} [AddCommMonoid M]
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (f : Fin (n + K + 1) → M) :
    ∑ t : Fin (n + K + 1), f t = (∑ i : Fin n, f (samplePos taskLen hn i)) +
      ((∑ k : Fin K, f (delimPos taskLen hn k)) + f (Fin.last (n + K))) := by
  rw [Fin.sum_univ_castSucc, ← (promptPosEquiv taskLen hn).sum_comp (fun t ↦ f t.castSucc),
    Fintype.sum_sum_type]
  simp only [promptPosEquiv_inl, promptPosEquiv_inr, Fin.castSucc_mk, Fin.eta, add_assoc]

/-- Pads a `(d + 1) × (d + 1)` matrix with zeros on the last `p` rows and `p` columns. -/
def extBlockMatrix {d p : ℕ} (W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ :=
  Matrix.of (Fin.append (fun i ↦ Fin.append (W i) 0) 0)

/-- Defining formula for `extBlockMatrix`. -/
theorem extBlockMatrix_def {d p : ℕ} (W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    extBlockMatrix (p := p) W = Matrix.of (Fin.append (fun i ↦ Fin.append (W i) 0) 0) := by rfl

/-- Top-left `(d + 1) × (d + 1)` block of `extBlockMatrix`. -/
@[simp] theorem extBlockMatrix_castAdd_castAdd {d p : ℕ}
    (W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (i j : Fin (d + 1)) :
    extBlockMatrix (p := p) W (Fin.castAdd p i) (Fin.castAdd p j) = W i j := by
  simp [extBlockMatrix]

/-- Top-right `(d + 1) × p` zero block of `extBlockMatrix`. -/
@[simp] theorem extBlockMatrix_castAdd_natAdd {d p : ℕ}
    (W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (i : Fin (d + 1)) (j : Fin p) :
    extBlockMatrix (p := p) W (Fin.castAdd p i) (Fin.natAdd (d + 1) j) = 0 := by
  simp [extBlockMatrix]

/-- Bottom `p` rows of `extBlockMatrix` are zero. -/
@[simp] theorem extBlockMatrix_natAdd_left {d p : ℕ}
    (W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (i : Fin p) (b : Fin ((d + 1) + p)) :
    extBlockMatrix (p := p) W (Fin.natAdd (d + 1) i) b = 0 := by simp [extBlockMatrix]

/-- Action of `(extBlockMatrix W)ᵀ` on an extended token vector. -/
@[simp] theorem extBlockMatrix_transpose_mulVec {d p : ℕ}
    (W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (z : Fin ((d + 1) + p) → ℝ) :
    (extBlockMatrix (p := p) W)ᵀ *ᵥ z = Fin.append (Wᵀ *ᵥ fun i ↦ z (Fin.castAdd p i)) 0 := by
  ext b; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) b <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Extended key/query matrix padding `padZeroMatrix P` with `p` trailing zero rows and columns. -/
def extPadZeroMatrix {d p : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ :=
  extBlockMatrix (padZeroMatrix P)

/-- Defining formula for `extPadZeroMatrix`. -/
theorem extPadZeroMatrix_def {d p : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    extPadZeroMatrix (p := p) P = extBlockMatrix (padZeroMatrix P) := by rfl

/-- Action of `(extPadZeroMatrix P)ᵀ` on an extended token vector. -/
@[simp] theorem extPadZeroMatrix_transpose_mulVec {d p : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin ((d + 1) + p) → ℝ) :
    (extPadZeroMatrix (p := p) P)ᵀ *ᵥ z =
      Fin.append (Fin.snoc (Pᵀ *ᵥ fun r : Fin d ↦ z (Fin.castAdd p r.castSucc)) 0) 0 := by
  rw [extPadZeroMatrix_def, extBlockMatrix_transpose_mulVec, padZeroMatrix_transpose_mulVec]; rfl

/-- Extended value matrix with `1` at `(Fin.castAdd p (Fin.last d), Fin.castAdd p (Fin.last d))`
and `0` elsewhere. -/
def extUnitLastMatrix {d p : ℕ} : Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ :=
  extBlockMatrix unitLastMatrix

/-- Defining formula for `extUnitLastMatrix`. -/
theorem extUnitLastMatrix_def {d p : ℕ} :
    extUnitLastMatrix (d := d) (p := p) = extBlockMatrix unitLastMatrix := by rfl

/-- Extended rank-one row value matrix placing `u` in row `Fin.castAdd p (Fin.last d)` and `0`
elsewhere. -/
def extColLastMatrix {d p : ℕ} (u : Fin ((d + 1) + p) → ℝ) :
    Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ :=
  Matrix.of fun a b ↦ if a = Fin.castAdd p (Fin.last d) then u b else 0

/-- Defining formula for `extColLastMatrix`. -/
theorem extColLastMatrix_def {d p : ℕ} (u : Fin ((d + 1) + p) → ℝ) :
    extColLastMatrix u =
      Matrix.of fun a b ↦ if a = Fin.castAdd p (Fin.last d) then u b else 0 := by rfl

/-- Entry formula for `extColLastMatrix`. -/
@[simp] theorem extColLastMatrix_apply {d p : ℕ} (u : Fin ((d + 1) + p) → ℝ)
    (a b : Fin ((d + 1) + p)) :
    extColLastMatrix u a b = if a = Fin.castAdd p (Fin.last d) then u b else 0 := by rfl

/-- Action of `(extColLastMatrix u)ᵀ` on an extended token vector. -/
@[simp] theorem extColLastMatrix_transpose_mulVec {d p : ℕ} (u z : Fin ((d + 1) + p) → ℝ) :
    (extColLastMatrix u)ᵀ *ᵥ z = z (Fin.castAdd p (Fin.last d)) • u := by
  ext b; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Identification of `extUnitLastMatrix` as `extColLastMatrix` with standard basis vector. -/
theorem extUnitLastMatrix_eq_extColLastMatrix {d p : ℕ} :
    extUnitLastMatrix (d := d) (p := p) =
      extColLastMatrix (Pi.single (Fin.castAdd p (Fin.last d)) 1) := by
  ext a b; rw [extUnitLastMatrix_def]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
    · simp only [extBlockMatrix_castAdd_castAdd, unitLastMatrix_apply, extColLastMatrix_apply,
        Pi.single_apply, (Fin.castAdd_injective (d + 1) p).eq_iff, eq_comm]; split_ifs <;> tauto
    · simp [show Fin.natAdd (d + 1) j ≠ Fin.castAdd p (Fin.last d) from
        fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega]
  · simp [show Fin.natAdd (d + 1) i ≠ Fin.castAdd p (Fin.last d) from
      fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega]

private lemma sampleWpgdPred_smul {n d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (ω : Fin n → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    sampleWpgdPred P (c • ω) X y = c • sampleWpgdPred P ω X y := by
  rw [sampleWpgdPred_def, sampleWpgdPred_def, smul_mul_assoc, Matrix.mulVec_smul,
    Matrix.mulVec_smul]

private lemma sampleWpgdPred_sum {n d : ℕ} {ι : Type*} (P : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset ι) (ω : ι → Fin n → ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    sampleWpgdPred P (∑ a ∈ s, ω a) X y = ∑ a ∈ s, sampleWpgdPred P (ω a) X y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sampleWpgdPred_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, sampleWpgdPred_def, add_mul, Matrix.mulVec_add, Matrix.mulVec_add,
      ← sampleWpgdPred_def, ← sampleWpgdPred_def, ih, Finset.sum_insert ha]

/-- General coordinatewise GLA-to-WPGD reduction on `mtlPrompt` for any gating function `G`. -/
theorem glaOutput_mtlPrompt_extColLast_coord {K n d p : ℕ}
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (u : Fin ((d + 1) + p) → ℝ)
    (G : (Fin ((d + 1) + p) → ℝ) → Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (a : Fin ((d + 1) + p)) :
    let Z := mtlPrompt taskLen hn c₀ cDelim X y x
    glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) (extColLastMatrix u) G Z
        (Fin.last (n + K)) a =
      x ⬝ᵥ wpgdFeaturePred P_k P_q (u a • Matrix.of fun i r ↦
        ∏ t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)),
          G (Z t) a (Fin.castAdd p r.castSucc)) X y := by
  intro Z
  have hIic : Finset.Iic (Fin.last (n + K)) = Finset.univ := by ext t; simp [Fin.le_last]
  have hsum_mat : ∀ (s : Finset (Fin (n + K + 1)))
      (A : Fin (n + K + 1) → Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ)
      (v : Fin ((d + 1) + p) → ℝ),
      ((∑ t ∈ s, A t) *ᵥ v) a = ∑ t ∈ s, (A t *ᵥ v) a := fun s A v ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
  rw [glaOutput_apply, glaState_eq_sum, hIic, extPadZeroMatrix_transpose_mulVec, hsum_mat,
    sum_prompt_split taskLen hn]
  have hZlast : (fun r : Fin d ↦ Z (Fin.last (n + K)) (Fin.castAdd p r.castSucc)) = x := by
    ext r; simp [Z]
  have hzero_term : ∀ t : Fin (n + K + 1), Z t (Fin.castAdd p (Fin.last d)) = 0 →
      ((gateMatProd G Z t (Fin.last (n + K)) ⊙
        Matrix.vecMulVec ((extColLastMatrix u)ᵀ *ᵥ Z t) ((extPadZeroMatrix P_k)ᵀ *ᵥ Z t)) *ᵥ
        Fin.append (Fin.snoc (P_qᵀ *ᵥ x) 0) 0) a = 0 := fun t hz ↦ by
    simp [extColLastMatrix_transpose_mulVec, hz]
  rw [hZlast,
    Finset.sum_eq_zero fun (k : Fin K) _ ↦ hzero_term (delimPos taskLen hn k) (by simp [Z]),
    hzero_term (Fin.last (n + K)) (by simp [Z]), add_zero, add_zero, wpgdFeaturePred_smul,
    dotProduct_smul, smul_eq_mul, wpgdFeaturePred_def]
  have hdot : x ⬝ᵥ (P_q *ᵥ (((X * P_k) ⊙ Matrix.of fun i r ↦
      ∏ t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)),
        G (Z t) a (Fin.castAdd p r.castSucc))ᵀ *ᵥ y)) =
      ∑ r : Fin d, (P_qᵀ *ᵥ x) r * ∑ i : Fin n,
        (∏ t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)),
          G (Z t) a (Fin.castAdd p r.castSucc)) * y i * (P_kᵀ *ᵥ X i) r := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.hadamard_apply,
      Matrix.of_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [show (∑ s : Fin d, X i s * P_k s r) = ∑ s : Fin d, P_k s r * X i s from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
  rw [hdot]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmv : ∀ M : Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ,
      (M *ᵥ Fin.append (Fin.snoc (P_qᵀ *ᵥ x) 0) 0) a =
        ∑ r : Fin d, M a (Fin.castAdd p r.castSucc) * (P_qᵀ *ᵥ x) r := fun M ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_castSucc]
  rw [hmv]
  have hZi_y : Z (samplePos taskLen hn i) (Fin.castAdd p (Fin.last d)) = y i := by simp [Z]
  have hZi_x : (fun r : Fin d ↦ Z (samplePos taskLen hn i) (Fin.castAdd p r.castSucc)) = X i := by
    ext r; simp [Z]
  simp only [Matrix.hadamard_apply, gateMatProd_apply, Matrix.vecMulVec_apply,
    extColLastMatrix_transpose_mulVec, extPadZeroMatrix_transpose_mulVec, hZi_y, hZi_x,
    Pi.smul_apply, smul_eq_mul, Fin.append_left, Fin.snoc_castSucc]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar-gating GLA-to-WPGD reduction on `mtlPrompt`. -/
theorem glaOutput_mtlPrompt_scalar {K n d p : ℕ}
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (gs : (Fin ((d + 1) + p) → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    let Z := mtlPrompt taskLen hn c₀ cDelim X y x
    let G := fun z ↦ Matrix.of fun (_ _ : Fin ((d + 1) + p)) ↦ gs z
    glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix G Z
        (Fin.last (n + K)) (Fin.castAdd p (Fin.last d)) =
      x ⬝ᵥ sampleWpgdPred (P_q * P_kᵀ)
        (fun i ↦ ∏ t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)), gs (Z t)) X y := by
  intro Z G; rw [extUnitLastMatrix_eq_extColLastMatrix, glaOutput_mtlPrompt_extColLast_coord]
  simp only [Pi.single_eq_same, one_smul, G, Matrix.of_apply, wpgdFeaturePred_replicateCol]; rfl

/-- Vector-gating GLA-to-WPGD reduction on `mtlPrompt` with linear prediction head `h`. -/
theorem glaOutput_mtlPrompt_vector {K n d p : ℕ}
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (u h : Fin ((d + 1) + p) → ℝ)
    (gv : (Fin ((d + 1) + p) → ℝ) → Fin ((d + 1) + p) → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    let Z := mtlPrompt taskLen hn c₀ cDelim X y x
    let G := fun z ↦ Matrix.of fun (a _ : Fin ((d + 1) + p)) ↦ gv z a
    h ⬝ᵥ glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) (extColLastMatrix u) G Z
        (Fin.last (n + K)) =
      x ⬝ᵥ sampleWpgdPred (P_q * P_kᵀ) (∑ a : Fin ((d + 1) + p), (h a * u a) •
        fun i ↦ ∏ t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)), gv (Z t) a) X y := by
  intro Z G; rw [sampleWpgdPred_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [glaOutput_mtlPrompt_extColLast_coord, wpgdFeaturePred_smul, dotProduct_smul, smul_eq_mul,
    sampleWpgdPred_smul, dotProduct_smul, smul_eq_mul]
  simp only [G, Matrix.of_apply, wpgdFeaturePred_replicateCol, mul_assoc]; rfl

/-! ### 3. Delimiter-Gate Assumptions, Context Gates, and Weight Spaces -/

/-- Delimiter-gate regularity assumption: linear independence of `(c₀, cDelim)` and continuous
`[0, 1]`-valued activation `ϕ` tending to `0` at `-∞` and `1` at `+∞`. -/
def IsDelimiterGateAssum {K p : ℕ} (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (ϕ : ℝ → ℝ) : Prop :=
  LinearIndependent ℝ (Fin.cons c₀ cDelim) ∧ Continuous ϕ ∧ (∀ z, ϕ z ∈ Set.Icc 0 1) ∧
    Filter.Tendsto ϕ Filter.atBot (nhds 0) ∧ Filter.Tendsto ϕ Filter.atTop (nhds 1)

/-- Characterization of `IsDelimiterGateAssum`. -/
@[simp] theorem isDelimiterGateAssum_iff {K p : ℕ} (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (ϕ : ℝ → ℝ) :
    IsDelimiterGateAssum c₀ cDelim ϕ ↔
      LinearIndependent ℝ (Fin.cons c₀ cDelim) ∧ Continuous ϕ ∧ (∀ z, ϕ z ∈ Set.Icc 0 1) ∧
        Filter.Tendsto ϕ Filter.atBot (nhds 0) ∧ Filter.Tendsto ϕ Filter.atTop (nhds 1) := by rfl

namespace IsDelimiterGateAssum

variable {K p : ℕ} {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}

/-- Linear independence projection of `IsDelimiterGateAssum`. -/
theorem linearIndependent (h : IsDelimiterGateAssum c₀ cDelim ϕ) :
    LinearIndependent ℝ (Fin.cons c₀ cDelim) := h.1

/-- Continuity projection of `IsDelimiterGateAssum`. -/
theorem continuous (h : IsDelimiterGateAssum c₀ cDelim ϕ) : Continuous ϕ := h.2.1

/-- `[0, 1]`-range bound projection of `IsDelimiterGateAssum`. -/
theorem mem_Icc (h : IsDelimiterGateAssum c₀ cDelim ϕ) (z : ℝ) : ϕ z ∈ Set.Icc 0 1 := h.2.2.1 z

/-- Left asymptotic limit projection of `IsDelimiterGateAssum`. -/
theorem tendsto_atBot (h : IsDelimiterGateAssum c₀ cDelim ϕ) :
    Filter.Tendsto ϕ Filter.atBot (nhds 0) := h.2.2.2.1

/-- Right asymptotic limit projection of `IsDelimiterGateAssum`. -/
theorem tendsto_atTop (h : IsDelimiterGateAssum c₀ cDelim ϕ) :
    Filter.Tendsto ϕ Filter.atTop (nhds 1) := h.2.2.2.2

/-- Context dimension lower bound `K + 1 ≤ p`. -/
theorem card_le (h : IsDelimiterGateAssum c₀ cDelim ϕ) : K + 1 ≤ p := by
  simpa [Module.finrank_fin_fun] using h.linearIndependent.fintype_card_le_finrank

/-- Strict dimension bound `K < (d + 1) + p`. -/
theorem card_lt {d : ℕ} (h : IsDelimiterGateAssum c₀ cDelim ϕ) : K < (d + 1) + p := by
  have := h.card_le; omega

/-- Under `IsDelimiterGateAssum`, `ϕ` attains every value in `Set.Ioo 0 1`. -/
theorem Ioo_subset_range (h : IsDelimiterGateAssum c₀ cDelim ϕ) :
    Set.Ioo (0 : ℝ) 1 ⊆ Set.range ϕ := by
  rintro y ⟨hy0, hy1⟩
  obtain ⟨a, ha⟩ := (h.tendsto_atBot.eventually (Iio_mem_nhds hy0)).exists
  obtain ⟨b, hb⟩ := (h.tendsto_atTop.eventually (Ioi_mem_nhds hy1)).exists
  rcases le_total a b with hab | hba
  · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab h.continuous.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨z, hz⟩
  · obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hba h.continuous.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨z, hz⟩

end IsDelimiterGateAssum

/-- Context-only scalar gate matrix evaluating `ϕ (w_g ⬝ᵥ c)` on the last `p` token coordinates. -/
def contextScalarGate {d p : ℕ} (ϕ : ℝ → ℝ) (w_g : Fin p → ℝ)
    (z : Fin ((d + 1) + p) → ℝ) : Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ :=
  Matrix.of fun _ _ ↦ ϕ (w_g ⬝ᵥ fun b ↦ z (Fin.natAdd (d + 1) b))

/-- Unapplied formula for `contextScalarGate`. -/
theorem contextScalarGate_def {d p : ℕ} (ϕ : ℝ → ℝ) (w_g : Fin p → ℝ) :
    contextScalarGate (d := d) ϕ w_g =
      fun z ↦ Matrix.of fun _ _ ↦ ϕ (w_g ⬝ᵥ fun b ↦ z (Fin.natAdd (d + 1) b)) := by rfl

/-- Entry formula for `contextScalarGate`. -/
@[simp] theorem contextScalarGate_apply {d p : ℕ} (ϕ : ℝ → ℝ) (w_g : Fin p → ℝ)
    (z : Fin ((d + 1) + p) → ℝ) (a b : Fin ((d + 1) + p)) :
    contextScalarGate (d := d) ϕ w_g z a b = ϕ (w_g ⬝ᵥ fun r ↦ z (Fin.natAdd (d + 1) r)) := by rfl

/-- Context-only vector gate matrix `ϕ(W_g c) 1ᵀ` acting on the last `p` token coordinates. -/
def contextVectorGate {d p : ℕ} (ϕ : ℝ → ℝ) (W_g : Matrix (Fin ((d + 1) + p)) (Fin p) ℝ)
    (z : Fin ((d + 1) + p) → ℝ) : Matrix (Fin ((d + 1) + p)) (Fin ((d + 1) + p)) ℝ :=
  Matrix.of fun a _ ↦ ϕ ((W_g *ᵥ fun b ↦ z (Fin.natAdd (d + 1) b)) a)

/-- Unapplied formula for `contextVectorGate`. -/
theorem contextVectorGate_def {d p : ℕ} (ϕ : ℝ → ℝ) (W_g : Matrix (Fin ((d + 1) + p)) (Fin p) ℝ) :
    contextVectorGate ϕ W_g =
      fun z ↦ Matrix.of fun a _ ↦ ϕ ((W_g *ᵥ fun b ↦ z (Fin.natAdd (d + 1) b)) a) := by rfl

/-- Entry formula for `contextVectorGate`. -/
@[simp] theorem contextVectorGate_apply {d p : ℕ} (ϕ : ℝ → ℝ)
    (W_g : Matrix (Fin ((d + 1) + p)) (Fin p) ℝ) (z : Fin ((d + 1) + p) → ℝ)
    (a b : Fin ((d + 1) + p)) :
    contextVectorGate ϕ W_g z a b = ϕ ((W_g *ᵥ fun r ↦ z (Fin.natAdd (d + 1) r)) a) := by rfl

/-- Data-independent sample weight vector induced by `contextScalarGate ϕ w_g` on `mtlPrompt`. -/
def contextScalarWeights {K n p : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ) (w_g : Fin p → ℝ) : Fin n → ℝ :=
  fun i ↦ ϕ (w_g ⬝ᵥ c₀) ^ (n - i.val) *
    ∏ m ∈ Finset.Ici (taskOfSample taskLen hn i), ϕ (w_g ⬝ᵥ cDelim m)

/-- Unapplied formula for `contextScalarWeights`. -/
theorem contextScalarWeights_def {K n p : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ) (w_g : Fin p → ℝ) :
    contextScalarWeights taskLen hn c₀ cDelim ϕ w_g = fun i ↦
      ϕ (w_g ⬝ᵥ c₀) ^ (n - i.val) *
        ∏ m ∈ Finset.Ici (taskOfSample taskLen hn i), ϕ (w_g ⬝ᵥ cDelim m) := by rfl

/-- Coordinate formula for `contextScalarWeights`. -/
@[simp] theorem contextScalarWeights_apply {K n p : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (ϕ : ℝ → ℝ) (w_g : Fin p → ℝ) (i : Fin n) :
    contextScalarWeights taskLen hn c₀ cDelim ϕ w_g i =
      ϕ (w_g ⬝ᵥ c₀) ^ (n - i.val) *
        ∏ m ∈ Finset.Ici (taskOfSample taskLen hn i), ϕ (w_g ⬝ᵥ cDelim m) := by rfl

/-- The cumulative gate product along `mtlPrompt` after sample `i` is data-independent and equals
`contextScalarWeights taskLen hn c₀ cDelim ϕ w_g i`. -/
theorem prod_Ioc_mtlPrompt_contextScalar {K n d p : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (ϕ : ℝ → ℝ) (w_g : Fin p → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    (∏ t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)),
      ϕ (w_g ⬝ᵥ fun b ↦ mtlPrompt taskLen hn c₀ cDelim X y x t (Fin.natAdd (d + 1) b))) =
      contextScalarWeights taskLen hn c₀ cDelim ϕ w_g i := by
  let g : Fin (n + K + 1) → ℝ := fun t ↦
    ϕ (w_g ⬝ᵥ fun b ↦ mtlPrompt taskLen hn c₀ cDelim X y x t (Fin.natAdd (d + 1) b))
  have hfilter : Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)) =
      Finset.univ.filter (fun t ↦ samplePos taskLen hn i < t) := by
    ext t; simp [Fin.le_last]
  change (∏ t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)), g t) = _
  rw [hfilter, Finset.prod_filter, Fin.prod_univ_castSucc,
    ← (promptPosEquiv taskLen hn).prod_comp
      (fun t : Fin (n + K) ↦ if samplePos taskLen hn i < t.castSucc then g t.castSucc else 1),
    Fintype.prod_sum_type]
  simp only [promptPosEquiv_inl, promptPosEquiv_inr, Fin.castSucc_mk, Fin.eta,
    samplePos_lt_samplePos_iff, samplePos_lt_delimPos_iff, samplePos_lt_last, ↓reduceIte, g,
    mtlPrompt_samplePos, mtlPrompt_delimPos, mtlPrompt_last, Fin.append_right,
    ← Finset.prod_filter]
  have hIoi : Finset.univ.filter (fun j : Fin n ↦ i < j) = Finset.Ioi i := by ext; simp
  have hIci : Finset.univ.filter (fun m : Fin K ↦ taskOfSample taskLen hn i ≤ m) =
      Finset.Ici (taskOfSample taskLen hn i) := by ext; simp
  have hexp : n - 1 - i.val + 1 = n - i.val := by have := i.isLt; omega
  rw [hIoi, hIci, Finset.prod_const, Fin.card_Ioi, contextScalarWeights_apply,
    mul_right_comm, ← pow_succ, hexp]

/-- Reduction of `contextScalarGate` GLA on `mtlPrompt` to sample-wise WPGD with
`contextScalarWeights`. -/
theorem glaOutput_mtlPrompt_contextScalarGate {K n d p : ℕ}
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (ϕ : ℝ → ℝ) (w_g : Fin p → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) extUnitLastMatrix
        (contextScalarGate ϕ w_g) (mtlPrompt taskLen hn c₀ cDelim X y x)
        (Fin.last (n + K)) (Fin.castAdd p (Fin.last d)) =
      x ⬝ᵥ sampleWpgdPred (P_q * P_kᵀ)
        (contextScalarWeights taskLen hn c₀ cDelim ϕ w_g) X y := by
  rw [contextScalarGate_def, glaOutput_mtlPrompt_scalar]
  simp_rw [prod_Ioc_mtlPrompt_contextScalar]

/-- Reduction of `contextVectorGate` GLA on `mtlPrompt` with head `h` to sample-wise WPGD with
linear combination of row-induced `contextScalarWeights`. -/
theorem glaOutput_mtlPrompt_contextVectorGate {K n d p : ℕ}
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    (P_k P_q : Matrix (Fin d) (Fin d) ℝ) (u h : Fin ((d + 1) + p) → ℝ)
    (ϕ : ℝ → ℝ) (W_g : Matrix (Fin ((d + 1) + p)) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    h ⬝ᵥ glaOutput (extPadZeroMatrix P_k) (extPadZeroMatrix P_q) (extColLastMatrix u)
        (contextVectorGate ϕ W_g) (mtlPrompt taskLen hn c₀ cDelim X y x) (Fin.last (n + K)) =
      x ⬝ᵥ sampleWpgdPred (P_q * P_kᵀ) (∑ a : Fin ((d + 1) + p),
        (h a * u a) • contextScalarWeights taskLen hn c₀ cDelim ϕ (W_g a)) X y := by
  rw [contextVectorGate_def, glaOutput_mtlPrompt_vector]
  have hrow : ∀ (v : Fin p → ℝ) (a : Fin ((d + 1) + p)), (W_g *ᵥ v) a = W_g a ⬝ᵥ v :=
    fun _ _ ↦ rfl
  simp_rw [hrow, prod_Ioc_mtlPrompt_contextScalar]

/-- Set of `[0, 1]`-valued monotonically nondecreasing sample weight vectors in `ℝ^n`. -/
def monotoneWeightSet (n : ℕ) : Set (Fin n → ℝ) := {ω | (∀ i, ω i ∈ Set.Icc 0 1) ∧ Monotone ω}

/-- Defining formula for `monotoneWeightSet`. -/
theorem monotoneWeightSet_def (n : ℕ) :
    monotoneWeightSet n = {ω | (∀ i, ω i ∈ Set.Icc 0 1) ∧ Monotone ω} := by rfl

/-- Membership characterization for `monotoneWeightSet`. -/
@[simp] theorem mem_monotoneWeightSet_iff {n : ℕ} {ω : Fin n → ℝ} :
    ω ∈ monotoneWeightSet n ↔ (∀ i, ω i ∈ Set.Icc 0 1) ∧ Monotone ω := by rfl

/-- Set of block-constant `[0, 1]`-valued monotonically nondecreasing sample weight vectors. -/
def scalarGateWeightSet {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    Set (Fin n → ℝ) :=
  {ω | ∃ w : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧ Monotone w ∧ ω = blockExpand taskLen hn w}

/-- Defining formula for `scalarGateWeightSet`. -/
theorem scalarGateWeightSet_def {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    scalarGateWeightSet taskLen hn =
      {ω | ∃ w : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧ Monotone w ∧
        ω = blockExpand taskLen hn w} := by rfl

/-- Membership characterization for `scalarGateWeightSet`. -/
@[simp] theorem mem_scalarGateWeightSet_iff {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) {ω : Fin n → ℝ} :
    ω ∈ scalarGateWeightSet taskLen hn ↔
      ∃ w : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧ Monotone w ∧
        ω = blockExpand taskLen hn w := by rfl

/-- Set of arbitrary unconstrained block-constant sample weight vectors. -/
def blockConstWeightSet {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    Set (Fin n → ℝ) :=
  {ω | ∃ w : Fin K → ℝ, ω = blockExpand taskLen hn w}

/-- Defining formula for `blockConstWeightSet`. -/
theorem blockConstWeightSet_def {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    blockConstWeightSet taskLen hn = {ω | ∃ w : Fin K → ℝ, ω = blockExpand taskLen hn w} := by rfl

/-- Membership characterization for `blockConstWeightSet`. -/
@[simp] theorem mem_blockConstWeightSet_iff {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) {ω : Fin n → ℝ} :
    ω ∈ blockConstWeightSet taskLen hn ↔ ∃ w : Fin K → ℝ, ω = blockExpand taskLen hn w := by rfl

/-- Inclusion `scalarGateWeightSet ⊆ monotoneWeightSet`. -/
theorem scalarGateWeightSet_subset_monotoneWeightSet {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) : scalarGateWeightSet taskLen hn ⊆ monotoneWeightSet n := by
  rintro _ ⟨w, hw, hmono, rfl⟩
  exact ⟨fun i ↦ hw (taskOfSample taskLen hn i),
    fun _ _ hij ↦ hmono (taskOfSample_mono taskLen hn hij)⟩

/-- Inclusion `scalarGateWeightSet ⊆ blockConstWeightSet`. -/
theorem scalarGateWeightSet_subset_blockConstWeightSet {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) :
    scalarGateWeightSet taskLen hn ⊆ blockConstWeightSet taskLen hn := by
  rintro _ ⟨w, _, _, rfl⟩; exact ⟨w, rfl⟩

private lemma finset_prod_mem_Icc_zero_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ x ∈ s, f x ∈ Set.Icc 0 1) : (∏ x ∈ s, f x) ∈ Set.Icc 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_mem := hf a (Finset.mem_insert_self a s)
    have hs_mem := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact ⟨mul_nonneg ha_mem.1 hs_mem.1, (mul_le_of_le_one_right ha_mem.1 hs_mem.2).trans ha_mem.2⟩

/-- Any `[0, 1]`-valued activation `ϕ` induces `contextScalarWeights` inside `monotoneWeightSet`. -/
theorem contextScalarWeights_mem_monotoneWeightSet {K n p : ℕ}
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ)
    {ϕ : ℝ → ℝ} (hϕ : ∀ z, ϕ z ∈ Set.Icc 0 1) (w_g : Fin p → ℝ) :
    contextScalarWeights taskLen hn c₀ cDelim ϕ w_g ∈ monotoneWeightSet n := by
  rw [mem_monotoneWeightSet_iff, Monotone]
  let g : Fin (n + K + 1) → ℝ := fun t ↦ ϕ (w_g ⬝ᵥ fun b ↦
    mtlPrompt taskLen hn c₀ cDelim (0 : Matrix (Fin n) (Fin 0) ℝ) 0 0 t (Fin.natAdd (0 + 1) b))
  have hEq : ∀ i : Fin n, contextScalarWeights taskLen hn c₀ cDelim ϕ w_g i =
      ∏ t ∈ Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)), g t :=
    fun i ↦ (prod_Ioc_mtlPrompt_contextScalar taskLen hn c₀ cDelim ϕ w_g 0 0 0 i).symm
  simp_rw [hEq]
  have hg : ∀ s : Finset (Fin (n + K + 1)), (∏ t ∈ s, g t) ∈ Set.Icc 0 1 :=
    fun s ↦ finset_prod_mem_Icc_zero_one s fun _ _ ↦ hϕ _
  refine ⟨fun _ ↦ hg _, fun i j hij ↦ ?_⟩
  have hAB : Finset.Ioc (samplePos taskLen hn j) (Fin.last (n + K)) ⊆
      Finset.Ioc (samplePos taskLen hn i) (Fin.last (n + K)) :=
    Finset.Ioc_subset_Ioc_left ((samplePos_le_samplePos_iff taskLen hn).mpr hij)
  rw [← Finset.union_sdiff_of_subset hAB, Finset.prod_union Finset.disjoint_sdiff]
  exact mul_le_of_le_one_right (hg _).1 (hg _).2

/-- Zero vector belongs to `scalarGateWeightSet`. -/
theorem zero_mem_scalarGateWeightSet {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    (0 : Fin n → ℝ) ∈ scalarGateWeightSet taskLen hn :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, monotone_const, by ext; simp⟩

/-- All-ones vector belongs to `scalarGateWeightSet`. -/
theorem one_mem_scalarGateWeightSet {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    (1 : Fin n → ℝ) ∈ scalarGateWeightSet taskLen hn :=
  ⟨1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, monotone_const, by ext; simp⟩

/-- Nonemptiness of `scalarGateWeightSet`. -/
theorem scalarGateWeightSet_nonempty {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    (scalarGateWeightSet taskLen hn).Nonempty :=
  ⟨0, zero_mem_scalarGateWeightSet taskLen hn⟩

/-- Compactness of `monotoneWeightSet n`. -/
theorem isCompact_monotoneWeightSet (n : ℕ) : IsCompact (monotoneWeightSet n) := by
  have heq : monotoneWeightSet n = (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {ω : Fin n → ℝ | ω i ≤ ω j} := by
    ext ω; simp only [mem_monotoneWeightSet_iff, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iInter,
      Set.mem_ofPred, Monotone]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j))

/-- Compactness of `scalarGateWeightSet`. -/
theorem isCompact_scalarGateWeightSet {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    IsCompact (scalarGateWeightSet taskLen hn) := by
  have heq : scalarGateWeightSet taskLen hn = blockExpand taskLen hn '' monotoneWeightSet K := by
    ext ω; simp only [mem_scalarGateWeightSet_iff, Set.mem_image, mem_monotoneWeightSet_iff]
    exact ⟨fun ⟨w, h1, h2, h3⟩ ↦ ⟨w, ⟨h1, h2⟩, h3.symm⟩,
      fun ⟨w, ⟨h1, h2⟩, h3⟩ ↦ ⟨w, h1, h2, h3.symm⟩⟩
  rw [heq]
  exact (isCompact_monotoneWeightSet K).image
    (continuous_pi fun i ↦ continuous_apply (taskOfSample taskLen hn i))

/-! ### 4. Multi-Task Block Structure and Block-Averaging Risk Reduction -/

/-- Samples belonging to the same task block share an identical latent task vector `S.θ`. -/
def IsBlockMultitask {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) : Prop :=
  ∀ i j : Fin n, taskOfSample taskLen hn i = taskOfSample taskLen hn j →
    S.θ i.castSucc = S.θ j.castSucc

/-- Characterization of `IsBlockMultitask`. -/
@[simp] theorem isBlockMultitask_iff {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n) :
    IsBlockMultitask S taskLen hn ↔
      ∀ i j : Fin n, taskOfSample taskLen hn i = taskOfSample taskLen hn j →
        S.θ i.castSucc = S.θ j.castSucc := by rfl

namespace IsBlockMultitask

variable {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {S : MultitaskSpace n d Ω}
  {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}

/-- Equal query correlations within a task block. -/
theorem taskCorrVec_eq (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    {i j : Fin n} (hij : taskOfSample taskLen hn i = taskOfSample taskLen hn j) :
    S.taskCorrVec i = S.taskCorrVec j := by
  simp only [MultitaskSpace.taskCorrVec_apply, hC.taskCorrFull_eq, hB i j hij]

/-- Equal rows of `taskCorrMat` within a task block. -/
theorem taskCorrMat_row_eq (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    {i j : Fin n} (hij : taskOfSample taskLen hn i = taskOfSample taskLen hn j) (m : Fin n) :
    S.taskCorrMat i m = S.taskCorrMat j m := by
  simp only [MultitaskSpace.taskCorrMat_apply, hC.taskCorrFull_eq, hB i j hij]

/-- Equal columns of `taskCorrMat` within a task block. -/
theorem taskCorrMat_col_eq (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    {i j : Fin n} (hij : taskOfSample taskLen hn i = taskOfSample taskLen hn j) (m : Fin n) :
    S.taskCorrMat m i = S.taskCorrMat m j := by
  simp only [MultitaskSpace.taskCorrMat_apply, hC.taskCorrFull_eq, hB i j hij]

/-- Unit correlation between any two samples in the same task block. -/
theorem taskCorrMat_eq_one (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    {i j : Fin n} (hij : taskOfSample taskLen hn i = taskOfSample taskLen hn j) :
    S.taskCorrMat i j = 1 := by
  rw [hB.taskCorrMat_row_eq hC hij j, hC.taskCorrMat_diag j]

end IsBlockMultitask

/-- Difference of `wpgdRiskGradW` coordinates for two samples in the same task block. -/
theorem wpgdRiskGradW_sub_of_taskOfSample_eq {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hC : IsCorrelatedTaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    {i j : Fin n} (hij : taskOfSample taskLen hn i = taskOfSample taskLen hn j) :
    wpgdRiskGradW S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω i -
        wpgdRiskGradW S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω j =
      2 * ((S.covX.trace + S.noiseStd ^ 2) * (S.covX * Pᵀ * S.covX * P).trace +
        (S.covX * S.covX * Pᵀ * S.covX * P).trace) * (ω i - ω j) := by
  have hr : S.taskCorrVec i = S.taskCorrVec j := hB.taskCorrVec_eq hC hij
  have hRω : (S.taskCorrMat *ᵥ ω) i = (S.taskCorrMat *ᵥ ω) j := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hB.taskCorrMat_row_eq hC hij m]
  rw [wpgdRiskGradW_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.one_mulVec,
    hr, hRω]; ring

/-- Task-level block average of `ω : Fin n → ℝ`, carrying forward the last nonempty block average
(or `0` before the first nonempty block) so monotonicity is preserved when `taskLen k = 0`. -/
def blockAvgVec {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (ω : Fin n → ℝ) (k : Fin K) : ℝ :=
  let S := (Finset.Iic k).filter (fun m ↦ 0 < taskLen m)
  if hS : S.Nonempty then
    let m := S.max' hS
    (∑ i ∈ Finset.univ.filter (fun i ↦ taskOfSample taskLen hn i = m), ω i) / (taskLen m : ℝ)
  else 0

/-- Defining formula for `blockAvgVec`. -/
theorem blockAvgVec_def {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (ω : Fin n → ℝ) (k : Fin K) :
    blockAvgVec taskLen hn ω k =
      if hS : ((Finset.Iic k).filter (fun m ↦ 0 < taskLen m)).Nonempty then
        let m := ((Finset.Iic k).filter (fun m ↦ 0 < taskLen m)).max' hS
        (∑ i ∈ Finset.univ.filter (fun i ↦ taskOfSample taskLen hn i = m), ω i) / (taskLen m : ℝ)
      else 0 := by rfl

/-- On any nonempty task block (`0 < taskLen k`), `blockAvgVec` equals the block arithmetic mean. -/
theorem blockAvgVec_of_pos {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (ω : Fin n → ℝ) {k : Fin K} (hk : 0 < taskLen k) :
    blockAvgVec taskLen hn ω k =
      (∑ i ∈ Finset.univ.filter (fun i ↦ taskOfSample taskLen hn i = k), ω i) /
        (taskLen k : ℝ) := by
  let S := (Finset.Iic k).filter (fun m ↦ 0 < taskLen m)
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, hk⟩
  have hS : S.Nonempty := ⟨k, hkS⟩
  have hmax : S.max' hS = k := le_antisymm
    (Finset.max'_le S hS k fun _ hm ↦ Finset.mem_Iic.mp (Finset.mem_filter.mp hm).1)
    (Finset.le_max' S k hkS)
  rw [blockAvgVec_def]; simp only [S, hS, ↓reduceDIte, hmax]

/-- Expanded block-averaged sample weight vector `blockExpand taskLen hn (blockAvgVec ... ω)`. -/
def blockAvgWeight {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (ω : Fin n → ℝ) : Fin n → ℝ :=
  blockExpand taskLen hn (blockAvgVec taskLen hn ω)

/-- Defining formula for `blockAvgWeight`. -/
theorem blockAvgWeight_def {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (ω : Fin n → ℝ) :
    blockAvgWeight taskLen hn ω = blockExpand taskLen hn (blockAvgVec taskLen hn ω) := by rfl

/-- Coordinate evaluation of `blockAvgWeight`. -/
@[simp] theorem blockAvgWeight_apply {K n : ℕ} (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (ω : Fin n → ℝ) (i : Fin n) :
    blockAvgWeight taskLen hn ω i =
      (∑ j ∈ Finset.univ.filter (fun j ↦ taskOfSample taskLen hn j = taskOfSample taskLen hn i),
        ω j) / (taskLen (taskOfSample taskLen hn i) : ℝ) :=
  blockAvgVec_of_pos taskLen hn ω (taskLen_taskOfSample_pos taskLen hn i)

/-- Every `blockAvgWeight` vector belongs to `blockConstWeightSet`. -/
theorem blockAvgWeight_mem_blockConstWeightSet {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) (ω : Fin n → ℝ) :
    blockAvgWeight taskLen hn ω ∈ blockConstWeightSet taskLen hn :=
  ⟨blockAvgVec taskLen hn ω, blockAvgWeight_def taskLen hn ω⟩

/-- Block averaging maps `monotoneWeightSet n` into `scalarGateWeightSet taskLen hn`. -/
theorem blockAvgWeight_mem_scalarGateWeightSet {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) {ω : Fin n → ℝ} (hω : ω ∈ monotoneWeightSet n) :
    blockAvgWeight taskLen hn ω ∈ scalarGateWeightSet taskLen hn := by
  obtain ⟨hbnd, hmono⟩ := mem_monotoneWeightSet_iff.mp hω
  let F := fun m : Fin K ↦ Finset.univ.filter (fun i : Fin n ↦ taskOfSample taskLen hn i = m)
  have havg_bnd : ∀ m : Fin K, 0 < taskLen m →
      (∑ i ∈ F m, ω i) / (taskLen m : ℝ) ∈ Set.Icc 0 1 := fun m hm ↦ by
    have hmR : (0 : ℝ) < taskLen m := Nat.cast_pos.mpr hm
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hbnd i).1) hmR.le, (div_le_one hmR).mpr ?_⟩
    exact (Finset.sum_le_sum fun i _ ↦ (hbnd i).2).trans_eq
      (by simp [F, card_filter_taskOfSample_eq])
  have havg_mono : ∀ {m₁ m₂ : Fin K}, 0 < taskLen m₁ → 0 < taskLen m₂ → m₁ ≤ m₂ →
      (∑ i ∈ F m₁, ω i) / (taskLen m₁ : ℝ) ≤ (∑ j ∈ F m₂, ω j) / (taskLen m₂ : ℝ) := by
    intro m₁ m₂ hm₁ hm₂ hmle
    rcases eq_or_lt_of_le hmle with rfl | hmlt
    · exact le_rfl
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm₁) (Nat.cast_pos.mpr hm₂)]
    have h1 : (∑ i ∈ F m₁, ω i) * (taskLen m₂ : ℝ) = ∑ i ∈ F m₁, ∑ _j ∈ F m₂, ω i := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_const, card_filter_taskOfSample_eq taskLen hn m₂, nsmul_eq_mul, mul_comm]
    have h2 : (∑ j ∈ F m₂, ω j) * (taskLen m₁ : ℝ) = ∑ _i ∈ F m₁, ∑ j ∈ F m₂, ω j := by
      rw [Finset.sum_const, card_filter_taskOfSample_eq taskLen hn m₁, nsmul_eq_mul, mul_comm]
    rw [h1, h2]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hmono ?_
    by_contra hji
    have hle := taskOfSample_mono taskLen hn (lt_of_not_ge hji).le
    rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2] at hle
    exact not_lt_of_ge hle hmlt
  refine ⟨blockAvgVec taskLen hn ω, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_, blockAvgWeight_def taskLen hn ω⟩
  · rw [blockAvgVec_def]; split_ifs with hS
    · exact havg_bnd _ (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
    · exact ⟨le_rfl, zero_le_one⟩
  · have hsub : (Finset.Iic k₁).filter (fun m ↦ 0 < taskLen m) ⊆
        (Finset.Iic k₂).filter (fun m ↦ 0 < taskLen m) := fun _ hm ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp (Finset.mem_filter.mp hm).1) hk),
          (Finset.mem_filter.mp hm).2⟩
    rw [blockAvgVec_def]; split_ifs with hS₁
    · have hS₂ := hS₁.mono hsub
      rw [blockAvgVec_def]; simp only [hS₂, ↓reduceDIte]
      exact havg_mono (Finset.mem_filter.mp (Finset.max'_mem _ hS₁)).2
        (Finset.mem_filter.mp (Finset.max'_mem _ hS₂)).2
        (Finset.le_max' _ _ (hsub (Finset.max'_mem _ hS₁)))
    · rw [blockAvgVec_def]; split_ifs with hS₂
      · exact (havg_bnd _ (Finset.mem_filter.mp (Finset.max'_mem _ hS₂)).2).1
      · exact le_rfl

private lemma dotProduct_blockAvgWeight_of_blockConst {K n : ℕ} (taskLen : Fin K → ℕ)
    (hn : ∑ k, taskLen k = n) (ω : Fin n → ℝ) {f : Fin n → ℝ}
    (hf : ∀ i j : Fin n, taskOfSample taskLen hn i = taskOfSample taskLen hn j → f i = f j) :
    blockAvgWeight taskLen hn ω ⬝ᵥ f = ω ⬝ᵥ f := by
  simp only [dotProduct]
  rw [← Finset.sum_fiberwise_of_maps_to (g := taskOfSample taskLen hn)
    (fun _ _ ↦ Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (g := taskOfSample taskLen hn) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let F := Finset.univ.filter (fun i : Fin n ↦ taskOfSample taskLen hn i = k)
  rcases F.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · change ∑ i ∈ F, _ = ∑ i ∈ F, _; rw [hemp]; simp
  · have hpos : 0 < taskLen k :=
      (Finset.mem_filter.mp hi₀).2 ▸ taskLen_taskOfSample_pos taskLen hn i₀
    have hsum : ∑ i ∈ F, blockAvgWeight taskLen hn ω i = ∑ i ∈ F, ω i := by
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [blockAvgWeight_def, blockExpand_apply, (Finset.mem_filter.mp hi).2],
        Finset.sum_const, card_filter_taskOfSample_eq, nsmul_eq_mul,
        blockAvgVec_of_pos taskLen hn ω hpos, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]
    have hfactor : ∀ v : Fin n → ℝ, ∑ i ∈ F, v i * f i = (∑ i ∈ F, v i) * f i₀ := fun v ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hf i i₀ ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi₀).2.symm)]
    change ∑ i ∈ F, blockAvgWeight taskLen hn ω i * f i = ∑ i ∈ F, ω i * f i
    rw [hfactor, hfactor, hsum]

/-- Exact risk reduction identity for block averaging under `IsBlockMultitask`. -/
theorem wpgdRisk_sub_blockAvgWeight {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    let ωAvg := blockAvgWeight taskLen hn ω
    wpgdRisk S P ω - wpgdRisk S P ωAvg =
      ((S.covX.trace + S.noiseStd ^ 2) * (S.covX * Pᵀ * S.covX * P).trace +
        (S.covX * S.covX * Pᵀ * S.covX * P).trace) * ((ω - ωAvg) ⬝ᵥ (ω - ωAvg)) := by
  intro ωAvg
  have hdot_r : ωAvg ⬝ᵥ S.taskCorrVec = ω ⬝ᵥ S.taskCorrVec :=
    dotProduct_blockAvgWeight_of_blockConst taskLen hn ω
      fun _ _ h ↦ hB.taskCorrVec_eq hS.correlatedTask h
  have hrow_sum : ∀ i : Fin n, (S.taskCorrMat *ᵥ ωAvg) i = (S.taskCorrMat *ᵥ ω) i := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct_comm] using
      dotProduct_blockAvgWeight_of_blockConst taskLen hn ω (f := fun j ↦ S.taskCorrMat i j)
        fun _ _ h ↦ hB.taskCorrMat_col_eq hS.correlatedTask h i
  have hdot_R : ωAvg ⬝ᵥ (S.taskCorrMat *ᵥ ωAvg) = ω ⬝ᵥ (S.taskCorrMat *ᵥ ω) := by
    have hsym := hS.correlatedTask.taskCorrMat_posSemidef.isHermitian.isSymm.eq
    calc ωAvg ⬝ᵥ (S.taskCorrMat *ᵥ ωAvg) = ωAvg ⬝ᵥ (S.taskCorrMat *ᵥ ω) := by
          congr 1; ext i; exact hrow_sum i
      _ = ω ⬝ᵥ (S.taskCorrMatᵀ *ᵥ ωAvg) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = ω ⬝ᵥ (S.taskCorrMat *ᵥ ω) := by rw [hsym]; congr 1; ext i; exact hrow_sum i
  have hcross : ωAvg ⬝ᵥ ωAvg = ω ⬝ᵥ ωAvg :=
    dotProduct_blockAvgWeight_of_blockConst taskLen hn ω fun _ _ h ↦ by
      rw [show ωAvg = blockAvgWeight taskLen hn ω from rfl, blockAvgWeight_def,
        blockExpand_apply, blockExpand_apply, h]
  have hpyth : ω ⬝ᵥ ω - ωAvg ⬝ᵥ ωAvg = (ω - ωAvg) ⬝ᵥ (ω - ωAvg) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm ωAvg ω, ← hcross]; ring
  rw [wpgdRisk_eq_wpgdRiskPoly hS, wpgdRisk_eq_wpgdRiskPoly hS, wpgdRiskPoly_def,
    wpgdRiskPoly_def, hdot_r, hdot_R, ← hpyth]; ring

/-- Block averaging never increases `wpgdRisk S P` under `IsMultitaskLaw` and `IsBlockMultitask`. -/
theorem wpgdRisk_blockAvgWeight_le {K n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} {taskLen : Fin K → ℕ} {hn : ∑ k, taskLen k = n}
    (hS : IsMultitaskLaw S) (hB : IsBlockMultitask S taskLen hn)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRisk S P (blockExpand taskLen hn (blockAvgVec taskLen hn ω)) ≤ wpgdRisk S P ω := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  rw [← blockAvgWeight_def]
  have hdiff := wpgdRisk_sub_blockAvgWeight hS hB P ω
  have hM : 0 ≤ S.covX.trace + S.noiseStd ^ 2 :=
    by linarith [hS.covX_posDef.trace_pos, sq_nonneg S.noiseStd]
  have ht1 := trace_covX_mul_transpose_mul_covX_mul_nonneg hS.covX_posDef.posSemidef P
  have ht2 := trace_covX_sq_mul_transpose_mul_covX_mul_nonneg hS.covX_posDef.posSemidef P
  have hnorm : 0 ≤ (ω - blockAvgWeight taskLen hn ω) ⬝ᵥ (ω - blockAvgWeight taskLen hn ω) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith [mul_nonneg (add_nonneg (mul_nonneg hM ht1) ht2) hnorm]

/-! ### 5. Weight Approximation and Exact Realization by `contextScalarWeights` -/

private lemma exists_dotProduct_eq_of_linearIndependent {m p : ℕ} {v : Fin m → Fin p → ℝ}
    (hv : LinearIndependent ℝ v) (z : Fin m → ℝ) :
    ∃ w_g : Fin p → ℝ, ∀ idx : Fin m, w_g ⬝ᵥ v idx = z idx := by
  let A : Matrix (Fin m) (Fin p) ℝ := Matrix.of v
  have hinj : Function.Injective (A * Aᵀ).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hc
    have hself : (Aᵀ *ᵥ c) ⬝ᵥ (Aᵀ *ᵥ c) = 0 := by
      have hid : c ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ c)) = (Aᵀ *ᵥ c) ⬝ᵥ (Aᵀ *ᵥ c) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [← hid, hc, dotProduct_zero]
    have hAc : Aᵀ *ᵥ c = 0 := dotProduct_self_eq_zero.mp hself
    exact funext (Fintype.linearIndependent_iff.mp hv c
      (by ext b; simpa [A, Matrix.mulVec, dotProduct, mul_comm] using congrFun hAc b))
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hinj z
  refine ⟨Aᵀ *ᵥ c, fun idx ↦ ?_⟩
  have hidx := congrFun hc idx
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hidx
  simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hidx

private def delimRatioVec {K : ℕ} (w : Fin K → ℝ) (k : Fin K) : ℝ :=
  if hk : k.val + 1 < K then
    if w ⟨k.val + 1, hk⟩ = 0 then 0 else w k / w ⟨k.val + 1, hk⟩
  else w k

private lemma prod_Ici_delimRatioVec {K : ℕ} {w : Fin K → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hmono : Monotone w) :
    ∀ (r : ℕ) (k : Fin K), K - 1 - k.val = r → ∏ m ∈ Finset.Ici k, delimRatioVec w m = w k
  | 0, k, hr => by
    by_cases hk : k.val + 1 < K
    · omega
    · have hIci : Finset.Ici k = {k} := by
        ext m; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
        have := m.isLt; omega
      rw [hIci, Finset.prod_singleton, delimRatioVec]; simp only [hk, ↓reduceDIte]
  | r + 1, k, hr => by
    have hk : k.val + 1 < K := by have := k.isLt; omega
    let k' : Fin K := ⟨k.val + 1, hk⟩
    have hIci : Finset.Ici k = insert k (Finset.Ici k') := by
      ext m; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.ext_iff, Fin.le_def, k']; omega
    have ih := prod_Ici_delimRatioVec hw0 hmono r k' (by dsimp [k']; omega)
    rw [hIci, Finset.prod_insert (by simp [Fin.le_def, k']), ih, delimRatioVec]
    simp only [hk, ↓reduceDIte]; split_ifs with hz
    · linarith [hw0 k, hmono (show k ≤ k' by simp [Fin.le_def, k'])]
    · exact div_mul_cancel₀ (w k) hz

private lemma delimRatioVec_mem_Icc {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ k, w k ∈ Set.Icc 0 1) (hmono : Monotone w) (k : Fin K) :
    delimRatioVec w k ∈ Set.Icc 0 1 := by
  dsimp only [delimRatioVec]; split_ifs with hk hz
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < w ⟨k.val + 1, hk⟩ := lt_of_le_of_ne (hw _).1 (Ne.symm hz)
    exact ⟨div_nonneg (hw k).1 hpos.le, (div_le_one hpos).mpr (hmono (by simp [Fin.le_def]))⟩
  · exact hw k

private lemma delimRatioVec_mem_Ioo {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ k, w k ∈ Set.Ioo 0 1) (hstrict : StrictMono w) (k : Fin K) :
    delimRatioVec w k ∈ Set.Ioo 0 1 := by
  dsimp only [delimRatioVec]; split_ifs with hk hz
  · exact absurd hz (hw _).1.ne'
  · exact ⟨div_pos (hw k).1 (hw _).1,
      (div_lt_one (hw _).1).mpr (hstrict (by simp [Fin.lt_def]))⟩
  · exact hw k

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - x ^ m ≤ (m : ℝ) * (1 - x)
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_pow_le_mul hx0 hx1 m
    have hnn : 0 ≤ 1 - x ^ m := sub_nonneg.mpr (pow_le_one₀ hx0 hx1)
    have h1 : 1 - x ^ (m + 1) = (1 - x) + x * (1 - x ^ m) := by ring
    have h2 : x * (1 - x ^ m) ≤ 1 * ((m : ℝ) * (1 - x)) := by nlinarith
    push_cast; linarith

/-- Uniform approximation of any `ω ∈ scalarGateWeightSet` by `contextScalarWeights` under
`IsDelimiterGateAssum`. -/
theorem exists_contextScalarWeights_approx {K n p : ℕ}
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}
    (hAssum : IsDelimiterGateAssum c₀ cDelim ϕ)
    {ω : Fin n → ℝ} (hω : ω ∈ scalarGateWeightSet taskLen hn) {ε : ℝ} (hε : 0 < ε) :
    ∃ w_g : Fin p → ℝ,
      ∀ i : Fin n, |contextScalarWeights taskLen hn c₀ cDelim ϕ w_g i - ω i| < ε := by
  obtain ⟨w, hw, hmono, rfl⟩ := (mem_scalarGateWeightSet_iff taskLen hn).mp hω
  let δ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_q : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
  let wδ : Fin K → ℝ := fun k ↦ (1 - 2 * δ) * w k + δ * ((k.val + 1 : ℝ) / (K + 1 : ℝ))
  have hwδ_Ioo : ∀ k : Fin K, wδ k ∈ Set.Ioo 0 1 := fun k ↦ by
    have hfrac_pos : 0 < (k.val + 1 : ℝ) / (K + 1 : ℝ) := by positivity
    have hfrac_lt : (k.val + 1 : ℝ) / (K + 1 : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ k.isLt)
    have hw0 := (hw k).1; have hw1 := (hw k).2; dsimp only [wδ]; exact ⟨by nlinarith, by nlinarith⟩
  have hwδ_strict : StrictMono wδ := fun k₁ k₂ hk ↦ by
    have hwle := hmono hk.le
    have hflt : (k₁.val + 1 : ℝ) / (K + 1 : ℝ) < (k₂.val + 1 : ℝ) / (K + 1 : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hk) (by positivity)
    dsimp only [wδ]; nlinarith
  have hwδ_dist : ∀ k : Fin K, |wδ k - w k| ≤ 2 * δ := fun k ↦ by
    have hfrac0 : 0 ≤ (k.val + 1 : ℝ) / (K + 1 : ℝ) := by positivity
    have hfrac1 : (k.val + 1 : ℝ) / (K + 1 : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt (Nat.succ_lt_succ k.isLt))
    have heq : wδ k - w k = δ * (((k.val + 1 : ℝ) / (K + 1 : ℝ)) - 2 * w k) := by dsimp [wδ]; ring
    have habs : |((k.val + 1 : ℝ) / (K + 1 : ℝ)) - 2 * w k| ≤ 2 := by
      rw [abs_le]; exact ⟨by linarith [(hw k).2], by linarith [(hw k).1]⟩
    rw [heq, abs_mul, abs_of_pos hδ_pos]; nlinarith
  have hg_mem : ∀ k : Fin K, delimRatioVec wδ k ∈ Set.range ϕ :=
    fun k ↦ hAssum.Ioo_subset_range (delimRatioVec_mem_Ioo hwδ_Ioo hwδ_strict k)
  let zDelim : Fin K → ℝ := fun k ↦ (hg_mem k).choose
  have h1lt : 1 - δ / (n + 1 : ℝ) < 1 := by
    have : 0 < δ / (n + 1 : ℝ) := by positivity
    linarith
  obtain ⟨z₀, hz₀⟩ := (hAssum.tendsto_atTop.eventually (Ioi_mem_nhds h1lt)).exists
  obtain ⟨w_g, hw_g⟩ := exists_dotProduct_eq_of_linearIndependent hAssum.linearIndependent
    (Fin.cons z₀ zDelim)
  refine ⟨w_g, fun i ↦ ?_⟩
  let k := taskOfSample taskLen hn i
  have hprod : ∏ m ∈ Finset.Ici k, ϕ (w_g ⬝ᵥ cDelim m) = wδ k := by
    have hwk : ∀ m : Fin K, ϕ (w_g ⬝ᵥ cDelim m) = delimRatioVec wδ m := fun m ↦ by
      rw [show w_g ⬝ᵥ cDelim m = zDelim m by simpa using hw_g m.succ, (hg_mem m).choose_spec]
    simp_rw [hwk]
    exact prod_Ici_delimRatioVec (fun m ↦ (hwδ_Ioo m).1.le) hwδ_strict.monotone _ k rfl
  rw [contextScalarWeights_apply, blockExpand_apply, show w_g ⬝ᵥ c₀ = z₀ by simpa using hw_g 0,
    hprod]
  have hϕ_bnd := hAssum.mem_Icc z₀
  have hpow_err : |ϕ z₀ ^ (n - i.val) - 1| < δ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hϕ_bnd.1 hϕ_bnd.2))]
    have hsub_lt : 1 - ϕ z₀ < δ / (n + 1 : ℝ) := by
      have : 1 - δ / (n + 1 : ℝ) < ϕ z₀ := hz₀; linarith
    have hm_le : (↑(n - i.val) : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast (by omega : n - i.val ≤ n + 1)
    calc 1 - ϕ z₀ ^ (n - i.val)
        ≤ (↑(n - i.val) : ℝ) * (1 - ϕ z₀) := one_sub_pow_le_mul hϕ_bnd.1 hϕ_bnd.2 (n - i.val)
      _ ≤ (n + 1 : ℝ) * (1 - ϕ z₀) := mul_le_mul_of_nonneg_right hm_le (sub_nonneg.mpr hϕ_bnd.2)
      _ < (n + 1 : ℝ) * (δ / (n + 1 : ℝ)) := mul_lt_mul_of_pos_left hsub_lt (by positivity)
      _ = δ := mul_div_cancel₀ _ (by positivity)
  have htri : |ϕ z₀ ^ (n - i.val) * wδ k - w k| ≤
      |ϕ z₀ ^ (n - i.val) - 1| * |wδ k| + |wδ k - w k| := by
    calc |ϕ z₀ ^ (n - i.val) * wδ k - w k|
        = |(ϕ z₀ ^ (n - i.val) - 1) * wδ k + (wδ k - w k)| := by ring_nf
      _ ≤ |ϕ z₀ ^ (n - i.val) - 1| * |wδ k| + |wδ k - w k| := by
          simpa only [abs_mul] using abs_add_le ((ϕ z₀ ^ (n - i.val) - 1) * wδ k) (wδ k - w k)
  have hwδ_abs : |wδ k| ≤ 1 := by rw [abs_of_pos (hwδ_Ioo k).1]; exact (hwδ_Ioo k).2.le
  have hmul_lt : |ϕ z₀ ^ (n - i.val) - 1| * |wδ k| < δ :=
    lt_of_le_of_lt
      ((mul_le_mul_of_nonneg_left hwδ_abs (abs_nonneg _)).trans_eq (mul_one _)) hpow_err
  linarith [hwδ_dist k]

/-- Exact realization of every `ω ∈ scalarGateWeightSet` by `contextScalarWeights` when `0` and `1`
belong to `Set.range ϕ`. -/
theorem exists_contextScalarWeights_eq {K n p : ℕ}
    (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    {c₀ : Fin p → ℝ} {cDelim : Fin K → Fin p → ℝ} {ϕ : ℝ → ℝ}
    (hAssum : IsDelimiterGateAssum c₀ cDelim ϕ)
    (h0 : (0 : ℝ) ∈ Set.range ϕ) (h1 : (1 : ℝ) ∈ Set.range ϕ)
    {ω : Fin n → ℝ} (hω : ω ∈ scalarGateWeightSet taskLen hn) :
    ∃ w_g : Fin p → ℝ, contextScalarWeights taskLen hn c₀ cDelim ϕ w_g = ω := by
  obtain ⟨w, hw, hmono, rfl⟩ := (mem_scalarGateWeightSet_iff taskLen hn).mp hω
  have hIcc_range : Set.Icc (0 : ℝ) 1 ⊆ Set.range ϕ := fun y ⟨hy0, hy1⟩ ↦ by
    rcases eq_or_lt_of_le hy0 with rfl | hy0'
    · exact h0
    · rcases eq_or_lt_of_le hy1 with rfl | hy1'
      · exact h1
      · exact hAssum.Ioo_subset_range ⟨hy0', hy1'⟩
  have hg_mem : ∀ k : Fin K, delimRatioVec w k ∈ Set.range ϕ :=
    fun k ↦ hIcc_range (delimRatioVec_mem_Icc hw hmono k)
  let zDelim : Fin K → ℝ := fun k ↦ (hg_mem k).choose
  obtain ⟨z₀, hz₀⟩ := h1
  obtain ⟨w_g, hw_g⟩ := exists_dotProduct_eq_of_linearIndependent hAssum.linearIndependent
    (Fin.cons z₀ zDelim)
  refine ⟨w_g, funext fun i ↦ ?_⟩
  have hwk : ∀ m : Fin K, ϕ (w_g ⬝ᵥ cDelim m) = delimRatioVec w m := fun m ↦ by
    rw [show w_g ⬝ᵥ cDelim m = zDelim m by simpa using hw_g m.succ, (hg_mem m).choose_spec]
  rw [contextScalarWeights_apply, blockExpand_apply, show w_g ⬝ᵥ c₀ = z₀ by simpa using hw_g 0,
    hz₀, one_pow, one_mul]
  simp_rw [hwk]
  exact prod_Ici_delimRatioVec (fun k ↦ (hw k).1) hmono _ (taskOfSample taskLen hn i) rfl

end

end

end Papers.arxiv_2504_04308
