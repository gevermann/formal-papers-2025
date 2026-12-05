module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brani Vidakovic, "Adjusted Kolmogorov
   Complexity of Binary Words with Empirical Entropy Normalization", arXiv:2512.21193 (v1),
   (https://arxiv.org/abs/2512.21193v1). Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21193.Defs
public import PaperLib.Computability.KolmogorovComplexity.Symmetry
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Conditional and Mutual Adjusted Complexity

Formalization of Section 7 (*Conditional and Mutual Adjusted Complexity*) of Vidakovic
(*Adjusted Kolmogorov Complexity of Binary Words with Empirical Entropy Normalization*,
`arXiv:2512.21193v1`), proved under standard Lean axioms:

- **Empirical joint, marginal, and conditional frequencies**: `empJointCount`, `empJointFreq`,
  `empMarginalX`, `empMarginalY`, `empCondFreq`, and their finite-index and marginal identities.
- **Empirical conditional, joint, and mutual entropies**: `empCondEntropy`, `empJointEntropy`, and
  `empMutualInfo`, defined via `InformationTheory.condEntropyRVReal`,
  `InformationTheory.shannonEntropyRVReal`, and `InformationTheory.mutualInfoRV` on
  `(PMF.uniformFintype (Fin x.length)).toMeasure`, with sum formula, chain rule, nonnegativity,
  conditioning-reduces-entropy, and symmetry.
- **Conditional and mutual adjusted complexities**: `adjustedComplexityCond`,
  `normalizedRatioCond`, `entropyDeficiencyCond`, `algMutualInfo` ($O(1)$-symmetric), and
  `adjustedMutualComplexity`.
- **Conditional shell cardinality and coding bound**: `condShellFinset`, `card_condShellFinset`,
  two-sided $2 \log_2(n + 1)$ bounds via `BinomialTypes`, and
  `prefixComplexityCond_le_logb_card_condShellFinset`.
- **Section 7 concrete example and errata verification**: `exampleWordX`, `exampleWordY`, exact
  counts (`exampleWord_table_discrepancy`), and verified entropy and shell rate bounds
  (`exampleWord_condEntropy_bounds`, `exampleWord_condShell_bounds`).
-/

public section

namespace Papers.arxiv_2512_21193

open Computability InformationTheory MeasureTheory
open PaperLib PaperLib.InformationTheory
open scoped BigOperators ENNReal

section JointCountsAndFrequencies

/-- Empirical joint count `#{i : x[i] = a ∧ y[i] = b}` of bit pair `(a, b)` in `(x, y)`. -/
def empJointCount (x y : List Bool) (a b : Bool) : ℕ :=
  (List.zip x y).count (a, b)

/-- Definitional characterization of `empJointCount`. -/
lemma empJointCount_def (x y : List Bool) (a b : Bool) :
    empJointCount x y a b = (List.zip x y).count (a, b) := by rfl

/-- Joint count vanishes when the first word is empty. -/
@[simp] lemma empJointCount_nil_left (y : List Bool) (a b : Bool) :
    empJointCount [] y a b = 0 := by simp [empJointCount_def]

/-- Joint count vanishes when the second word is empty. -/
@[simp] lemma empJointCount_nil_right (x : List Bool) (a b : Bool) :
    empJointCount x [] a b = 0 := by simp [empJointCount_def]

/-- Joint count on cons lists `(c :: x)` and `(d :: y)`. -/
@[simp] lemma empJointCount_cons (c d : Bool) (x y : List Bool) (a b : Bool) :
    empJointCount (c :: x) (d :: y) a b =
      empJointCount x y a b + if (c, d) = (a, b) then 1 else 0 := by
  rw [empJointCount_def, empJointCount_def, List.zip_cons_cons, List.count_cons]
  by_cases h : (c, d) = (a, b) <;> simp [h]

/-- Swapping `(x, y)` swaps `(a, b)` in `empJointCount`. -/
lemma empJointCount_comm (x y : List Bool) (a b : Bool) :
    empJointCount x y a b = empJointCount y x b a := by
  induction x generalizing y with
  | nil => simp
  | cons c xs ih =>
    cases y with
    | nil => simp
    | cons d ys =>
      simp only [empJointCount_cons, ih ys]
      by_cases hc : c = a <;> by_cases hd : d = b <;> simp [hc, hd]

/-- For equal-length binary words, `empJointCount x y a b` equals the cardinality of
`{i : Fin x.length | x[i] = a ∧ y[i] = b}`. -/
theorem empJointCount_eq_card_fin {x y : List Bool} (h : x.length = y.length) (a b : Bool) :
    empJointCount x y a b =
      (Finset.univ.filter fun i : Fin x.length ↦
        x[i] = a ∧ y[i.1]'(h ▸ i.isLt) = b).card := by
  induction x generalizing y with
  | nil => cases y with | nil => simp | cons _ _ => simp at h
  | cons c xs ih =>
    cases y with
    | nil => simp at h
    | cons d ys =>
      have h' : xs.length = ys.length := by simpa using h
      rw [empJointCount_cons, ih h', Finset.card_filter, Finset.card_filter]
      change (∑ i : Fin xs.length, if xs[i] = a ∧ ys[i.1]'(h' ▸ i.isLt) = b then 1 else 0) +
          (if (c, d) = (a, b) then 1 else 0) =
        ∑ i : Fin (xs.length + 1),
          if (c :: xs)[i] = a ∧ (d :: ys)[i.1]'(h ▸ i.isLt) = b then 1 else 0
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        Fin.getElem_fin]
      by_cases hc : c = a <;> by_cases hd : d = b <;> simp [hc, hd, Nat.add_comm]

private lemma card_filter_getElem_bool (x : List Bool) (a : Bool) :
    (Finset.univ.filter fun i : Fin x.length ↦ x[i] = a).card = x.count a := by
  induction x with
  | nil => simp
  | cons c xs ih =>
    rw [Finset.card_filter]
    change (∑ i : Fin (xs.length + 1), if (c :: xs)[i] = a then 1 else 0) = (c :: xs).count a
    rw [Fin.sum_univ_succ, List.count_cons]
    have htail :
        (∑ i : Fin xs.length, if (c :: xs)[i.succ] = a then 1 else 0) =
          (Finset.univ.filter fun i : Fin xs.length ↦ xs[i] = a).card := by
      rw [Finset.card_filter]; rfl
    rw [htail, ih]; by_cases hc : c = a <;> simp [hc, Nat.add_comm]

/-- Summing `empJointCount x y a b` over `b : Bool` recovers `x.count a`. -/
lemma sum_empJointCount_snd {x y : List Bool} (h : x.length = y.length) (a : Bool) :
    ∑ b : Bool, empJointCount x y a b = x.count a := by
  rw [Fintype.sum_bool, empJointCount_eq_card_fin h a true, empJointCount_eq_card_fin h a false]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin x.length ↦ x[i] = a ∧ y[i.1]'(h ▸ i.isLt) = true)
      (Finset.univ.filter fun i : Fin x.length ↦ x[i] = a ∧ y[i.1]'(h ▸ i.isLt) = false) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Bool.noConfusion (h1.2.symm.trans h2.2)
  have hunion :
      (Finset.univ.filter fun i : Fin x.length ↦ x[i] = a ∧ y[i.1]'(h ▸ i.isLt) = true) ∪
        (Finset.univ.filter fun i : Fin x.length ↦ x[i] = a ∧ y[i.1]'(h ▸ i.isLt) = false) =
      Finset.univ.filter fun i : Fin x.length ↦ x[i] = a := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y[i.1]'(h ▸ i.isLt) <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_filter_getElem_bool]

/-- Summing `empJointCount x y a b` over `a : Bool` recovers `y.count b`. -/
lemma sum_empJointCount_fst {x y : List Bool} (h : x.length = y.length) (b : Bool) :
    ∑ a : Bool, empJointCount x y a b = y.count b := by
  simp_rw [empJointCount_comm x y _ b]; exact sum_empJointCount_snd h.symm b

/-- Each joint count is bounded by `y.count b`. -/
lemma empJointCount_le_count_right {x y : List Bool} (h : x.length = y.length) (a b : Bool) :
    empJointCount x y a b ≤ y.count b := by
  rw [← sum_empJointCount_fst h b]
  exact Finset.single_le_sum (f := fun a' ↦ empJointCount x y a' b)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)

/-- Each joint count is at most `x.length`. -/
lemma empJointCount_le_length_left (x y : List Bool) (a b : Bool) :
    empJointCount x y a b ≤ x.length :=
  (List.count_le_length).trans (by simp [List.length_zip])

/-- Empirical joint frequency `p_{ab} = empJointCount x y a b / x.length`. -/
noncomputable def empJointFreq (x y : List Bool) (a b : Bool) : ℝ :=
  (empJointCount x y a b : ℝ) / x.length

/-- Definitional characterization of `empJointFreq`. -/
lemma empJointFreq_def (x y : List Bool) (a b : Bool) :
    empJointFreq x y a b = (empJointCount x y a b : ℝ) / x.length := by rfl

/-- Joint frequency vanishes when `x = []`. -/
@[simp] lemma empJointFreq_nil_left (y : List Bool) (a b : Bool) :
    empJointFreq [] y a b = 0 := by simp [empJointFreq_def]

/-- Joint frequency vanishes when `y = []`. -/
@[simp] lemma empJointFreq_nil_right (x : List Bool) (a b : Bool) :
    empJointFreq x [] a b = 0 := by simp [empJointFreq_def]

/-- Empirical joint frequencies are nonnegative. -/
lemma empJointFreq_nonneg (x y : List Bool) (a b : Bool) : 0 ≤ empJointFreq x y a b := by
  rw [empJointFreq_def]; positivity

/-- Swapping equal-length words swaps arguments of `empJointFreq`. -/
lemma empJointFreq_comm {x y : List Bool} (h : x.length = y.length) (a b : Bool) :
    empJointFreq x y a b = empJointFreq y x b a := by
  rw [empJointFreq_def, empJointFreq_def, empJointCount_comm, h]

/-- Empirical marginal frequency `p_{a·} = ∑ b, empJointFreq x y a b`. -/
noncomputable def empMarginalX (x y : List Bool) (a : Bool) : ℝ :=
  ∑ b : Bool, empJointFreq x y a b

/-- Definitional characterization of `empMarginalX`. -/
lemma empMarginalX_def (x y : List Bool) (a : Bool) :
    empMarginalX x y a = ∑ b : Bool, empJointFreq x y a b := by rfl

/-- First empirical marginal equals `x.count a / x.length` when `x.length = y.length`. -/
lemma empMarginalX_eq_count_div {x y : List Bool} (h : x.length = y.length) (a : Bool) :
    empMarginalX x y a = (x.count a : ℝ) / x.length := by
  rw [empMarginalX_def]; simp_rw [empJointFreq_def]; rw [← Finset.sum_div]
  norm_cast; rw [sum_empJointCount_snd h a]

/-- `empMarginalX x y true` equals `empProp x` when `x.length = y.length`. -/
theorem empMarginalX_true {x y : List Bool} (h : x.length = y.length) :
    empMarginalX x y true = empProp x := by
  rw [empMarginalX_eq_count_div h, empProp_def, wordWeight_def]

/-- `empMarginalX x y false` equals `empCompProp x` when `x.length = y.length` and `x ≠ []`. -/
theorem empMarginalX_false {x y : List Bool} (h : x.length = y.length) (hx : x ≠ []) :
    empMarginalX x y false = empCompProp x := by
  rw [empMarginalX_eq_count_div h, empCompProp_eq_count_false_div hx]

/-- Empirical marginal frequency `p_{·b} = ∑ a, empJointFreq x y a b`. -/
noncomputable def empMarginalY (x y : List Bool) (b : Bool) : ℝ :=
  ∑ a : Bool, empJointFreq x y a b

/-- Definitional characterization of `empMarginalY`. -/
lemma empMarginalY_def (x y : List Bool) (b : Bool) :
    empMarginalY x y b = ∑ a : Bool, empJointFreq x y a b := by rfl

/-- Second empirical marginal equals `y.count b / y.length` when `x.length = y.length`. -/
lemma empMarginalY_eq_count_div {x y : List Bool} (h : x.length = y.length) (b : Bool) :
    empMarginalY x y b = (y.count b : ℝ) / y.length := by
  rw [empMarginalY_def]; simp_rw [empJointFreq_def]; rw [← Finset.sum_div, h]
  norm_cast; rw [sum_empJointCount_fst h b]

/-- `empMarginalY x y true` equals `empProp y` when `x.length = y.length`. -/
theorem empMarginalY_true {x y : List Bool} (h : x.length = y.length) :
    empMarginalY x y true = empProp y := by
  rw [empMarginalY_eq_count_div h, empProp_def, wordWeight_def]

/-- `empMarginalY x y false` equals `empCompProp y` when `x.length = y.length` and `y ≠ []`. -/
theorem empMarginalY_false {x y : List Bool} (h : x.length = y.length) (hy : y ≠ []) :
    empMarginalY x y false = empCompProp y := by
  rw [empMarginalY_eq_count_div h, empCompProp_eq_count_false_div hy]

/-- Empirical marginal `empMarginalY` is nonnegative. -/
lemma empMarginalY_nonneg (x y : List Bool) (b : Bool) : 0 ≤ empMarginalY x y b :=
  Finset.sum_nonneg fun a _ ↦ empJointFreq_nonneg x y a b

/-- Each joint frequency is bounded by its `Y`-marginal. -/
lemma empJointFreq_le_empMarginalY (x y : List Bool) (a b : Bool) :
    empJointFreq x y a b ≤ empMarginalY x y b :=
  Finset.single_le_sum (fun a' _ ↦ empJointFreq_nonneg x y a' b) (Finset.mem_univ a)

/-- Empirical conditional frequency `p_{a|b} = p_{ab} / p_{·b}` (totalized to `0`). -/
noncomputable def empCondFreq (x y : List Bool) (a b : Bool) : ℝ :=
  if empMarginalY x y b = 0 then 0 else empJointFreq x y a b / empMarginalY x y b

/-- Definitional characterization of `empCondFreq`. -/
lemma empCondFreq_def (x y : List Bool) (a b : Bool) :
    empCondFreq x y a b =
      if empMarginalY x y b = 0 then 0 else empJointFreq x y a b / empMarginalY x y b := by
  rfl

/-- Empirical conditional frequencies are nonnegative. -/
lemma empCondFreq_nonneg (x y : List Bool) (a b : Bool) : 0 ≤ empCondFreq x y a b := by
  rw [empCondFreq_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (empJointFreq_nonneg x y a b) (empMarginalY_nonneg x y b)

/-- Empirical conditional frequencies are at most `1`. -/
lemma empCondFreq_le_one (x y : List Bool) (a b : Bool) : empCondFreq x y a b ≤ 1 := by
  rw [empCondFreq_def]; split_ifs with hb
  · exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne (empMarginalY_nonneg x y b) (Ne.symm hb))).mpr
      (empJointFreq_le_empMarginalY x y a b)

/-- Conditional frequencies sum to `1` over `a : Bool` whenever `empMarginalY x y b ≠ 0`. -/
lemma empCondFreq_true_add_false {x y : List Bool} {b : Bool} (hb : empMarginalY x y b ≠ 0) :
    empCondFreq x y true b + empCondFreq x y false b = 1 := by
  rw [empCondFreq_def, empCondFreq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hb), ← add_div,
    ← Fintype.sum_bool (fun a ↦ empJointFreq x y a b), ← empMarginalY_def, div_self hb]

/-- Conditional frequency `empCondFreq x y a b` equals `empJointCount x y a b / y.count b`. -/
lemma empCondFreq_eq_count_div {x y : List Bool} (h : x.length = y.length) (a : Bool) {b : Bool}
    (hb : 0 < y.count b) :
    empCondFreq x y a b = (empJointCount x y a b : ℝ) / y.count b := by
  have hylen : 0 < y.length := lt_of_lt_of_le hb List.count_le_length
  have hne_y : (y.length : ℝ) ≠ 0 := (Nat.cast_pos.mpr hylen).ne'
  have hne_c : (y.count b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  have hmy : empMarginalY x y b ≠ 0 := by
    rw [empMarginalY_eq_count_div h b]; exact div_ne_zero hne_c hne_y
  rw [empCondFreq_def, ite_eq_right_iff.mpr (fun hm ↦ absurd hm hmy), empJointFreq_def,
    empMarginalY_eq_count_div h b, h]
  field_simp [hne_y, hne_c]

end JointCountsAndFrequencies

section EmpiricalConditionalAndMutualEntropy

private lemma map_pairRV_uniformFintype_real {x y : List Bool} (hlen : x.length = y.length)
    [Nonempty (Fin x.length)] (a b : Bool) :
    ((PMF.uniformFintype (Fin x.length)).toMeasure.map
        (fun i : Fin x.length ↦ (empRV x i, y[i.1]'(hlen ▸ i.isLt)))).real {(a, b)} =
      empJointFreq x y a b := by
  let f : Fin x.length → Bool × Bool := fun i ↦ (empRV x i, y[i.1]'(hlen ▸ i.isLt))
  have hmeas : Measurable f := Measurable.of_discrete
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton (a, b)),
    (PMF.uniformFintype (Fin x.length)).toMeasure_apply
      ((measurableSet_singleton (a, b)).preimage hmeas),
    tsum_fintype]
  have hind : ∀ i : Fin x.length,
      (f ⁻¹' ({(a, b)} : Set (Bool × Bool))).indicator (PMF.uniformFintype (Fin x.length)) i =
        if x[i] = a ∧ y[i.1]'(hlen ▸ i.isLt) = b then
          (Fintype.card (Fin x.length) : ℝ≥0∞)⁻¹ else 0 := fun i ↦ by
    classical
    rw [Set.indicator_apply, PMF.uniformFintype_apply]
    simp [f, empRV_apply]
  have hsum : (∑ i : Fin x.length,
      (f ⁻¹' ({(a, b)} : Set (Bool × Bool))).indicator
        (PMF.uniformFintype (Fin x.length)) i) =
      ((empJointCount x y a b : ℝ≥0∞) * (Fintype.card (Fin x.length) : ℝ≥0∞)⁻¹) := by
    simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← empJointCount_eq_card_fin hlen a b]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fin, ← div_eq_mul_inv, empJointFreq_def]

private lemma map_sndRV_uniformFintype_real {x y : List Bool} (hlen : x.length = y.length)
    [Nonempty (Fin x.length)] (b : Bool) :
    ((PMF.uniformFintype (Fin x.length)).toMeasure.map
        (fun i : Fin x.length ↦ y[i.1]'(hlen ▸ i.isLt))).real {b} =
      empMarginalY x y b := by
  let P := (PMF.uniformFintype (Fin x.length)).toMeasure
  have hsnd : (P.map fun i : Fin x.length ↦ y[i.1]'(hlen ▸ i.isLt)) =
      (P.map fun i : Fin x.length ↦ (empRV x i, y[i.1]'(hlen ▸ i.isLt))).snd :=
    (Measure.snd_map_prodMk₀
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm
  rw [hsnd, Measure.real, Measure.snd_apply (measurableSet_singleton b)]
  have hpre : Prod.snd ⁻¹' ({b} : Set Bool) =
      ((Finset.univ ×ˢ ({b} : Finset Bool) : Finset (Bool × Bool)) : Set (Bool × Bool)) := by
    ext ⟨a', b'⟩; cases a' <;> simp [eq_comm]
  rw [hpre, ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, empMarginalY_def]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simpa [Measure.real] using map_pairRV_uniformFintype_real hlen a b

private lemma shannonEntropyRVReal_sndRV_div_log_two {x y : List Bool}
    (hlen : x.length = y.length) [h : Nonempty (Fin x.length)] :
    shannonEntropyRVReal (fun i : Fin x.length ↦ y[i.1]'(hlen ▸ i.isLt))
      (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2 = empEntropy y := by
  have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (hlen ▸ Fin.pos h.some)
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool,
    map_sndRV_uniformFintype_real hlen true, map_sndRV_uniformFintype_real hlen false,
    empMarginalY_true hlen, empMarginalY_false hlen hy_ne, empCompProp_def,
    ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← binEntropyBase2_def,
    ← empEntropy_eq_binEntropyBase2]

/-- Base-2 empirical conditional entropy `H_emp(X | Y)` of `x` given `y`, defined via
`InformationTheory.condEntropyRVReal` on `PMF.uniformFintype (Fin x.length)`. -/
noncomputable def empCondEntropy (x y : List Bool) : ℝ :=
  if h : x.length = y.length ∧ 0 < x.length then
    have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp h.2
    condEntropyRVReal (empRV x) (fun i ↦ y[i.1]'(h.1 ▸ i.isLt))
      (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2
  else 0

/-- Definitional characterization of `empCondEntropy`. -/
lemma empCondEntropy_def (x y : List Bool) :
    empCondEntropy x y =
      if h : x.length = y.length ∧ 0 < x.length then
        have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp h.2
        condEntropyRVReal (empRV x) (fun i ↦ y[i.1]'(h.1 ▸ i.isLt))
          (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2
      else 0 := by rfl

/-- Conditional empirical entropy vanishes when `x = []`. -/
@[simp] lemma empCondEntropy_nil_left (y : List Bool) : empCondEntropy [] y = 0 := by
  simp [empCondEntropy_def]

/-- Conditional empirical entropy vanishes when `y = []`. -/
@[simp] lemma empCondEntropy_nil_right (x : List Bool) : empCondEntropy x [] = 0 := by
  rw [empCondEntropy_def]; split_ifs with h
  · exact absurd h.2 (by simp [h.1])
  · rfl

/-- Evaluation of `empCondEntropy x y` for nonempty equal-length words. -/
lemma empCondEntropy_of_nonempty {x y : List Bool} (hlen : x.length = y.length)
    [h : Nonempty (Fin x.length)] :
    empCondEntropy x y =
      condEntropyRVReal (empRV x) (fun i ↦ y[i.1]'(hlen ▸ i.isLt))
        (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2 := by
  rw [empCondEntropy_def]; split_ifs with hc
  · rfl
  · exact absurd ⟨hlen, Fin.pos h.some⟩ hc

/-- Explicit empirical conditional entropy formula (`eq:emp_cond_entropy`):
`H_emp(X | Y) = ∑ b, p_{·b} * (- ∑ a, p_{a|b} * log₂ p_{a|b})`. -/
theorem empCondEntropy_eq_sum {x y : List Bool} (hlen : x.length = y.length)
    (hpos : 0 < x.length) :
    empCondEntropy x y =
      ∑ b : Bool, empMarginalY x y b *
        (- ∑ a : Bool, empCondFreq x y a b * Real.logb 2 (empCondFreq x y a b)) := by
  have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp hpos
  let P := (PMF.uniformFintype (Fin x.length)).toMeasure
  let V : Fin x.length → Bool := fun i ↦ y[i.1]'(hlen ▸ i.isLt)
  let ρ := P.map fun i ↦ (empRV x i, V i)
  have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [empCondEntropy_of_nonempty hlen, condEntropyRVReal_def, condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hρb : ρ.snd.real {b} = empMarginalY x y b := by
    rw [hsnd]; exact map_sndRV_uniformFintype_real hlen b
  by_cases hb : empMarginalY x y b = 0
  · have hterm0 : ∀ a : Bool, ρ.real {(a, b)} = 0 := fun a ↦ by
      rw [map_pairRV_uniformFintype_real hlen a b]
      exact le_antisymm ((empJointFreq_le_empMarginalY x y a b).trans_eq hb)
        (empJointFreq_nonneg x y a b)
    have h0 : ∑ a : Bool, ρ.real {(a, b)} * Real.log (ρ.snd.real {b} / ρ.real {(a, b)}) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [hterm0 a]
    change (∑ a : Bool, ρ.real {(a, b)} * Real.log (ρ.snd.real {b} / ρ.real {(a, b)})) /
      Real.log 2 = _
    rw [h0, zero_div, hb, zero_mul]
  · rw [Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum]
    change ∑ a : Bool, ρ.real {(a, b)} * Real.log (ρ.snd.real {b} / ρ.real {(a, b)}) /
        Real.log 2 =
      ∑ a : Bool, empMarginalY x y b * -(empCondFreq x y a b * Real.logb 2 (empCondFreq x y a b))
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_pairRV_uniformFintype_real hlen a b, hρb]
    by_cases hab : empJointFreq x y a b = 0
    · have hc0 : empCondFreq x y a b = 0 := by
        rw [empCondFreq_def, ite_eq_right_iff.mpr (fun hm ↦ absurd hm hb), hab, zero_div]
      rw [hab, hc0]; ring
    · have hc_eq : empCondFreq x y a b = empJointFreq x y a b / empMarginalY x y b := by
        rw [empCondFreq_def, ite_eq_right_iff.mpr (fun hm ↦ absurd hm hb)]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [hc_eq, Real.logb, Real.log_div hab hb, Real.log_div hb hab]
      field_simp [hb, hlog2]; ring

/-- Binary-entropy decomposition of `empCondEntropy x y`. -/
theorem empCondEntropy_eq_sum_binEntropyBase2 {x y : List Bool} (hlen : x.length = y.length)
    (hpos : 0 < x.length) :
    empCondEntropy x y =
      empMarginalY x y false * binEntropyBase2 (empCondFreq x y true false) +
        empMarginalY x y true * binEntropyBase2 (empCondFreq x y true true) := by
  have hterm : ∀ b : Bool,
      empMarginalY x y b *
          (- ∑ a : Bool, empCondFreq x y a b * Real.logb 2 (empCondFreq x y a b)) =
        empMarginalY x y b * binEntropyBase2 (empCondFreq x y true b) := fun b ↦ by
    by_cases hb : empMarginalY x y b = 0
    · simp [hb]
    · congr 1; rw [Fintype.sum_bool, binEntropyBase2_eq_logb]
      have hsub : empCondFreq x y false b = 1 - empCondFreq x y true b := by
        linarith [empCondFreq_true_add_false hb]
      rw [hsub]; ring
  rw [empCondEntropy_eq_sum hlen hpos, Fintype.sum_bool, add_comm, hterm false, hterm true]

/-- Empirical conditional entropy is nonnegative. -/
lemma empCondEntropy_nonneg (x y : List Bool) : 0 ≤ empCondEntropy x y := by
  rw [empCondEntropy_def]; split_ifs with h
  · have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp h.2
    exact div_nonneg (condEntropyRVReal_nonneg _ _ _) (Real.log_pos (by norm_num)).le
  · exact le_rfl

/-- Conditioning never increases empirical entropy (`H_emp(X | Y) ≤ H_emp(X)`). -/
theorem empCondEntropy_le_empEntropy {x y : List Bool} (hlen : x.length = y.length) :
    empCondEntropy x y ≤ empEntropy x := by
  by_cases hpos : 0 < x.length
  · have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp hpos
    rw [empCondEntropy_of_nonempty hlen, empEntropy_of_nonempty]
    exact div_le_div_of_nonneg_right
      (condEntropyRVReal_le_shannonEntropyRVReal
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
      (Real.log_pos (by norm_num)).le
  · have hx0 : x = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)
    subst hx0; simp

/-- Empirical conditional entropy is at most `1` bit per symbol. -/
lemma empCondEntropy_le_one {x y : List Bool} (hlen : x.length = y.length) :
    empCondEntropy x y ≤ 1 :=
  (empCondEntropy_le_empEntropy hlen).trans (empEntropy_le_one x)

/-- Base-2 empirical joint entropy `H_emp(X, Y)` of `x` and `y`. -/
noncomputable def empJointEntropy (x y : List Bool) : ℝ :=
  if h : x.length = y.length ∧ 0 < x.length then
    have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp h.2
    shannonEntropyRVReal (fun i ↦ (empRV x i, y[i.1]'(h.1 ▸ i.isLt)))
      (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2
  else 0

/-- Definitional characterization of `empJointEntropy`. -/
lemma empJointEntropy_def (x y : List Bool) :
    empJointEntropy x y =
      if h : x.length = y.length ∧ 0 < x.length then
        have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp h.2
        shannonEntropyRVReal (fun i ↦ (empRV x i, y[i.1]'(h.1 ▸ i.isLt)))
          (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2
      else 0 := by rfl

/-- Joint empirical entropy vanishes when `x = []`. -/
@[simp] lemma empJointEntropy_nil_left (y : List Bool) : empJointEntropy [] y = 0 := by
  simp [empJointEntropy_def]

/-- Joint empirical entropy vanishes when `y = []`. -/
@[simp] lemma empJointEntropy_nil_right (x : List Bool) : empJointEntropy x [] = 0 := by
  rw [empJointEntropy_def]; split_ifs with h
  · exact absurd h.2 (by simp [h.1])
  · rfl

/-- Evaluation of `empJointEntropy x y` for nonempty equal-length words. -/
lemma empJointEntropy_of_nonempty {x y : List Bool} (hlen : x.length = y.length)
    [h : Nonempty (Fin x.length)] :
    empJointEntropy x y =
      shannonEntropyRVReal (fun i ↦ (empRV x i, y[i.1]'(hlen ▸ i.isLt)))
        (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2 := by
  rw [empJointEntropy_def]; split_ifs with hc
  · rfl
  · exact absurd ⟨hlen, Fin.pos h.some⟩ hc

/-- Empirical joint entropy is symmetric (`H_emp(X, Y) = H_emp(Y, X)`). -/
theorem empJointEntropy_comm (x y : List Bool) : empJointEntropy x y = empJointEntropy y x := by
  by_cases h : x.length = y.length ∧ 0 < x.length
  · have h' : y.length = x.length ∧ 0 < y.length := ⟨h.1.symm, h.1 ▸ h.2⟩
    have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp h.2
    have _ : Nonempty (Fin y.length) := Fin.pos_iff_nonempty.mp h'.2
    rw [empJointEntropy_of_nonempty h.1, empJointEntropy_of_nonempty h'.1,
      shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_pairRV_uniformFintype_real h.1 a b, map_pairRV_uniformFintype_real h'.1 b a,
      empJointFreq_comm h.1 a b]
  · have h' : ¬(y.length = x.length ∧ 0 < y.length) := fun ⟨hyx, hy⟩ ↦
      h ⟨hyx.symm, hyx ▸ hy⟩
    rw [empJointEntropy_def, empJointEntropy_def, dite_eq_right_iff.mpr (fun c ↦ absurd c h),
      dite_eq_right_iff.mpr (fun c ↦ absurd c h')]

/-- Chain rule for empirical entropy: `H_emp(X, Y) = H_emp(Y) + H_emp(X | Y)`. -/
theorem empJointEntropy_eq_add_empCondEntropy {x y : List Bool} (hlen : x.length = y.length) :
    empJointEntropy x y = empEntropy y + empCondEntropy x y := by
  by_cases hpos : 0 < x.length
  · have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp hpos
    rw [empJointEntropy_of_nonempty hlen, empCondEntropy_of_nonempty hlen,
      ← shannonEntropyRVReal_sndRV_div_log_two hlen, ← add_div]
    congr 1
    exact shannonEntropyRVReal_prod_eq_right
      (U := empRV x) (V := fun i : Fin x.length ↦ y[i.1]'(hlen ▸ i.isLt))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  · have hx0 : x = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero (hlen ▸ Nat.eq_zero_of_not_pos hpos)
    subst hx0; subst hy0; simp

/-- Empirical mutual entropy `I_emp(X; Y)` of `x` and `y`, defined via
`InformationTheory.mutualInfoRV` on `PMF.uniformFintype (Fin x.length)`. -/
noncomputable def empMutualInfo (x y : List Bool) : ℝ :=
  if h : x.length = y.length ∧ 0 < x.length then
    have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp h.2
    (mutualInfoRV (empRV x) (fun i ↦ y[i.1]'(h.1 ▸ i.isLt))
      (PMF.uniformFintype (Fin x.length)).toMeasure).toReal / Real.log 2
  else 0

/-- Definitional characterization of `empMutualInfo`. -/
lemma empMutualInfo_def (x y : List Bool) :
    empMutualInfo x y =
      if h : x.length = y.length ∧ 0 < x.length then
        have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp h.2
        (mutualInfoRV (empRV x) (fun i ↦ y[i.1]'(h.1 ▸ i.isLt))
          (PMF.uniformFintype (Fin x.length)).toMeasure).toReal / Real.log 2
      else 0 := by rfl

/-- Empirical mutual entropy vanishes when `x = []`. -/
@[simp] lemma empMutualInfo_nil_left (y : List Bool) : empMutualInfo [] y = 0 := by
  simp [empMutualInfo_def]

/-- Empirical mutual entropy vanishes when `y = []`. -/
@[simp] lemma empMutualInfo_nil_right (x : List Bool) : empMutualInfo x [] = 0 := by
  rw [empMutualInfo_def]; split_ifs with h
  · exact absurd h.2 (by simp [h.1])
  · rfl

/-- Evaluation of `empMutualInfo x y` for nonempty equal-length words. -/
lemma empMutualInfo_of_nonempty {x y : List Bool} (hlen : x.length = y.length)
    [h : Nonempty (Fin x.length)] :
    empMutualInfo x y =
      (mutualInfoRV (empRV x) (fun i ↦ y[i.1]'(hlen ▸ i.isLt))
        (PMF.uniformFintype (Fin x.length)).toMeasure).toReal / Real.log 2 := by
  rw [empMutualInfo_def]; split_ifs with hc
  · rfl
  · exact absurd ⟨hlen, Fin.pos h.some⟩ hc

/-- Empirical mutual entropy is nonnegative. -/
lemma empMutualInfo_nonneg (x y : List Bool) : 0 ≤ empMutualInfo x y := by
  rw [empMutualInfo_def]; split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le
  · exact le_rfl

/-- Empirical mutual entropy equals `H_emp(X) + H_emp(Y) - H_emp(X, Y)`
(`eq:emp_mutual_entropy`). -/
theorem empMutualInfo_eq_add_sub_joint {x y : List Bool} (hlen : x.length = y.length) :
    empMutualInfo x y = empEntropy x + empEntropy y - empJointEntropy x y := by
  by_cases hpos : 0 < x.length
  · have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp hpos
    rw [empMutualInfo_of_nonempty hlen,
      toReal_mutualInfoRV_eq_add_sub_joint
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      sub_div, add_div, empEntropy_of_nonempty, shannonEntropyRVReal_sndRV_div_log_two hlen,
      empJointEntropy_of_nonempty hlen]
  · have hx0 : x = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero (hlen ▸ Nat.eq_zero_of_not_pos hpos)
    subst hx0; subst hy0; simp

/-- Empirical mutual entropy equals `H_emp(X) - H_emp(X | Y)`. -/
theorem empMutualInfo_eq_sub_condEntropy {x y : List Bool} (hlen : x.length = y.length) :
    empMutualInfo x y = empEntropy x - empCondEntropy x y := by
  rw [empMutualInfo_eq_add_sub_joint hlen, empJointEntropy_eq_add_empCondEntropy hlen]; ring

/-- Empirical mutual entropy is symmetric (`I_emp(X; Y) = I_emp(Y; X)`). -/
theorem empMutualInfo_comm (x y : List Bool) : empMutualInfo x y = empMutualInfo y x := by
  by_cases hlen : x.length = y.length
  · rw [empMutualInfo_eq_add_sub_joint hlen, empMutualInfo_eq_add_sub_joint hlen.symm,
      empJointEntropy_comm]; ring
  · have h1 : ¬(x.length = y.length ∧ 0 < x.length) := fun h ↦ hlen h.1
    have h2 : ¬(y.length = x.length ∧ 0 < y.length) := fun h ↦ hlen h.1.symm
    rw [empMutualInfo_def, empMutualInfo_def, dite_eq_right_iff.mpr (fun c ↦ absurd c h1),
      dite_eq_right_iff.mpr (fun c ↦ absurd c h2)]

/-- Empirical mutual entropy equals `H_emp(Y) - H_emp(Y | X)`. -/
theorem empMutualInfo_eq_sub_condEntropy_right {x y : List Bool} (hlen : x.length = y.length) :
    empMutualInfo x y = empEntropy y - empCondEntropy y x := by
  rw [empMutualInfo_comm, empMutualInfo_eq_sub_condEntropy hlen.symm]

end EmpiricalConditionalAndMutualEntropy

section ConditionalAndMutualComplexities

/-- Conditional adjusted complexity `KA(x | y) = K(x | y) / H_emp(X | Y)`. -/
noncomputable def adjustedComplexityCond (x y : List Bool) : ℝ :=
  (prefixComplexityCond x y : ℝ) / empCondEntropy x y

/-- Definitional characterization of `adjustedComplexityCond`. -/
lemma adjustedComplexityCond_def (x y : List Bool) :
    adjustedComplexityCond x y = (prefixComplexityCond x y : ℝ) / empCondEntropy x y := by rfl

/-- Conditional adjusted complexity is nonnegative. -/
lemma adjustedComplexityCond_nonneg (x y : List Bool) : 0 ≤ adjustedComplexityCond x y :=
  div_nonneg (Nat.cast_nonneg _) (empCondEntropy_nonneg x y)

/-- Conditional normalized complexity ratio `R(x | y) = K(x | y) / (ℓ(x) * H_emp(X | Y))`. -/
noncomputable def normalizedRatioCond (x y : List Bool) : ℝ :=
  (prefixComplexityCond x y : ℝ) / ((x.length : ℝ) * empCondEntropy x y)

/-- Definitional characterization of `normalizedRatioCond`. -/
lemma normalizedRatioCond_def (x y : List Bool) :
    normalizedRatioCond x y =
      (prefixComplexityCond x y : ℝ) / ((x.length : ℝ) * empCondEntropy x y) := by rfl

/-- Conditional normalized complexity ratio is nonnegative. -/
lemma normalizedRatioCond_nonneg (x y : List Bool) : 0 ≤ normalizedRatioCond x y :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (empCondEntropy_nonneg x y))

/-- Exact scaling relation `KA(x | y) = ℓ(x) * R(x | y)` holding unconditionally. -/
theorem adjustedComplexityCond_eq_length_mul_normalizedRatioCond (x y : List Bool) :
    adjustedComplexityCond x y = (x.length : ℝ) * normalizedRatioCond x y := by
  rw [adjustedComplexityCond_def, normalizedRatioCond_def]
  by_cases hlen : (x.length : ℝ) = 0
  · have hx0 : x = [] := List.eq_nil_of_length_eq_zero (Nat.cast_eq_zero.mp hlen)
    subst hx0; simp
  · by_cases hent : empCondEntropy x y = 0
    · simp [hent]
    · field_simp [hlen, hent]

/-- `R(x | y) = KA(x | y) / ℓ(x)` for all binary words `x` and `y`. -/
theorem normalizedRatioCond_eq_adjustedComplexityCond_div_length (x y : List Bool) :
    normalizedRatioCond x y = adjustedComplexityCond x y / x.length := by
  rw [normalizedRatioCond_def, adjustedComplexityCond_def, div_div, mul_comm (empCondEntropy x y)]

/-- Conditional entropy deficiency `d_A(x | y) = ℓ(x) * H_emp(X | Y) - K(x | y)`. -/
noncomputable def entropyDeficiencyCond (x y : List Bool) : ℝ :=
  (x.length : ℝ) * empCondEntropy x y - (prefixComplexityCond x y : ℝ)

/-- Definitional characterization of `entropyDeficiencyCond`. -/
lemma entropyDeficiencyCond_def (x y : List Bool) :
    entropyDeficiencyCond x y =
      (x.length : ℝ) * empCondEntropy x y - (prefixComplexityCond x y : ℝ) := by rfl

/-- Algorithmic mutual information `I(x : y) = K(x) + K(y) - K(⟨x, y⟩_sd)`. -/
noncomputable def algMutualInfo (x y : List Bool) : ℤ :=
  (prefixComplexity x : ℤ) + (prefixComplexity y : ℤ) -
    (prefixComplexity (pairStrings x y) : ℤ)

/-- Definitional characterization of `algMutualInfo`. -/
lemma algMutualInfo_def (x y : List Bool) :
    algMutualInfo x y =
      (prefixComplexity x : ℤ) + (prefixComplexity y : ℤ) -
        (prefixComplexity (pairStrings x y) : ℤ) := by rfl

/-- Algorithmic mutual information `I(x : y)` is symmetric up to an `O(1)` additive constant. -/
theorem abs_sub_algMutualInfo_le :
    ∃ c : ℕ, ∀ x y : List Bool, |algMutualInfo x y - algMutualInfo y x| ≤ (c : ℤ) := by
  have hunp : Primrec (fun u : List Bool ↦ (unpairStrings u).getD ([], [])) :=
    Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], []))
  have hf : Computable (fun u : List Bool ↦
      pairStrings ((unpairStrings u).getD ([], [])).2 ((unpairStrings u).getD ([], [])).1) :=
    (primrec_pairStrings.comp ((Primrec.snd.comp hunp).pair (Primrec.fst.comp hunp))).to_comp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  refine ⟨c, fun x y ↦ ?_⟩
  have h1 : prefixComplexity (pairStrings y x) ≤ prefixComplexity (pairStrings x y) + c := by
    simpa using hc (pairStrings x y)
  have h2 : prefixComplexity (pairStrings x y) ≤ prefixComplexity (pairStrings y x) + c := by
    simpa using hc (pairStrings y x)
  rw [algMutualInfo_def, algMutualInfo_def, abs_le]; omega

/-- Algorithmic mutual information is bounded below by `-O(1)`. -/
theorem neg_le_algMutualInfo :
    ∃ c : ℕ, ∀ x y : List Bool, -(c : ℤ) ≤ algMutualInfo x y := by
  let M := seqPrefixMachine univPrefixCode univPrefixCode
    (fun ab : List Bool × List Bool ↦ pairStrings ab.1 ab.2)
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_seqPrefixMachine _ _ primrec_pairStrings : IsPrefixFreeMachine M)
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨px, hpx_len, hpx⟩ := exists_prog_prefixComplexity x
  obtain ⟨py, hpy_len, hpy⟩ := exists_prog_prefixComplexity y
  rw [← evalPrefixCode_univPrefixCode] at hpx hpy
  have hle := hc (px ++ py) (pairStrings x y) (mem_seqPrefixMachine_of_mem hpx hpy)
  rw [List.length_append, hpx_len, hpy_len] at hle
  rw [algMutualInfo_def]; omega

/-- Mutual adjusted complexity `KA(x : y) = I(x : y) / I_emp(X; Y)`. -/
noncomputable def adjustedMutualComplexity (x y : List Bool) : ℝ :=
  (algMutualInfo x y : ℝ) / empMutualInfo x y

/-- Definitional characterization of `adjustedMutualComplexity`. -/
lemma adjustedMutualComplexity_def (x y : List Bool) :
    adjustedMutualComplexity x y = (algMutualInfo x y : ℝ) / empMutualInfo x y := by rfl

end ConditionalAndMutualComplexities

section ConditionalShellAndCodingBound

/-- Conditional empirical shell `S(x₀ | y)` of length-`y.length` binary words sharing all four
empirical joint counts with `(x₀, y)`. -/
def condShellFinset (x₀ y : List Bool) : Finset (List Bool) :=
  (stringsOfLength y.length).filter
    (fun x ↦ ∀ a b : Bool, empJointCount x y a b = empJointCount x₀ y a b)

/-- Definitional characterization of `condShellFinset`. -/
lemma condShellFinset_def (x₀ y : List Bool) :
    condShellFinset x₀ y =
      (stringsOfLength y.length).filter
        (fun x ↦ ∀ a b : Bool, empJointCount x y a b = empJointCount x₀ y a b) := by rfl

/-- Membership characterization for `condShellFinset x₀ y`. -/
@[simp] lemma mem_condShellFinset_iff {x₀ y x : List Bool} :
    x ∈ condShellFinset x₀ y ↔
      x.length = y.length ∧ ∀ a b : Bool, empJointCount x y a b = empJointCount x₀ y a b := by
  simp [condShellFinset_def, mem_stringsOfLength]

/-- A word `x₀` belongs to its own conditional shell whenever `x₀.length = y.length`. -/
lemma self_mem_condShellFinset {x₀ y : List Bool} (h : x₀.length = y.length) :
    x₀ ∈ condShellFinset x₀ y :=
  mem_condShellFinset_iff.mpr ⟨h, fun _ _ ↦ rfl⟩

private lemma eq_of_jointCount_true {x₀ x y : List Bool}
    (hx₀ : x₀.length = y.length) (hx : x.length = y.length)
    (hf : empJointCount x y true false = empJointCount x₀ y true false)
    (ht : empJointCount x y true true = empJointCount x₀ y true true) :
    ∀ a b : Bool, empJointCount x y a b = empJointCount x₀ y a b := by
  have hsum_f := (sum_empJointCount_fst hx false).trans (sum_empJointCount_fst hx₀ false).symm
  have hsum_t := (sum_empJointCount_fst hx true).trans (sum_empJointCount_fst hx₀ true).symm
  simp_rw [Fintype.sum_bool] at hsum_f hsum_t
  intro a b; cases a <;> cases b <;> omega

/-- Exact cardinality of the conditional shell `condShellFinset x₀ y`. -/
theorem card_condShellFinset {x₀ y : List Bool} (h : x₀.length = y.length) :
    (condShellFinset x₀ y).card =
      (y.count false).choose (empJointCount x₀ y true false) *
        (y.count true).choose (empJointCount x₀ y true true) := by
  let I (b : Bool) : Finset (Fin y.length) := Finset.univ.filter fun i ↦ y[i] = b
  let S (b : Bool) (x : List Bool) (hx : x.length = y.length) : Finset (Fin y.length) :=
    (I b).filter fun i ↦ x[i.1]'(lt_of_lt_of_eq i.isLt hx.symm) = true
  have hS_card : ∀ (b : Bool) (x : List Bool) (hx : x.length = y.length),
      (S b x hx).card = empJointCount x y true b := fun b x hx ↦ by
    rw [empJointCount_eq_card_fin hx true b]
    refine Finset.card_bij (fun i _ ↦ ⟨i.1, lt_of_lt_of_eq i.isLt hx.symm⟩) ?_ ?_ ?_
    · intro i hi; simp only [S, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.2, hi.1⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, lt_of_lt_of_eq j.isLt hx⟩, ?_, Fin.ext rfl⟩
      simp only [S, I, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj.2, hj.1⟩
  have hbij : (condShellFinset x₀ y).card =
      ((I false).powersetCard (empJointCount x₀ y true false) ×ˢ
        (I true).powersetCard (empJointCount x₀ y true true)).card := by
    refine Finset.card_bij
      (fun x hx ↦ (S false x (mem_condShellFinset_iff.mp hx).1,
        S true x (mem_condShellFinset_iff.mp hx).1)) ?_ ?_ ?_
    · intro x hx; obtain ⟨hxlen, hcnt⟩ := mem_condShellFinset_iff.mp hx
      simp only [Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨Finset.filter_subset _ _, (hS_card false x hxlen).trans (hcnt true false)⟩,
        ⟨Finset.filter_subset _ _, (hS_card true x hxlen).trans (hcnt true true)⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hx₁len, _⟩ := mem_condShellFinset_iff.mp hx₁
      obtain ⟨hx₂len, _⟩ := mem_condShellFinset_iff.mp hx₂
      refine List.ext_getElem (hx₁len.trans hx₂len.symm) fun i hi₁ hi₂ ↦ ?_
      let idx : Fin y.length := ⟨i, hx₁len ▸ hi₁⟩
      cases hyi : y[idx]
      · have hmem := Finset.ext_iff.mp (congrArg Prod.fst heq) idx
        simp only [S, I, Finset.mem_filter, Finset.mem_univ, true_and, idx, hyi] at hmem
        have hiff : x₁[i]'hi₁ = true ↔ x₂[i]'hi₂ = true := by simpa using hmem
        cases hx1 : x₁[i]'hi₁ <;> cases hx2 : x₂[i]'hi₂ <;> simp_all
      · have hmem := Finset.ext_iff.mp (congrArg Prod.snd heq) idx
        simp only [S, I, Finset.mem_filter, Finset.mem_univ, true_and, idx, hyi] at hmem
        have hiff : x₁[i]'hi₁ = true ↔ x₂[i]'hi₂ = true := by simpa using hmem
        cases hx1 : x₁[i]'hi₁ <;> cases hx2 : x₂[i]'hi₂ <;> simp_all
    · rintro ⟨A, B⟩ hAB
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hAB
      rcases hAB with ⟨⟨hAI, hAcard⟩, ⟨hBI, hBcard⟩⟩
      let x := List.ofFn fun i : Fin y.length ↦ decide (i ∈ A ∨ i ∈ B)
      have hxlen : x.length = y.length := by simp [x]
      have hS_eq : ∀ b : Bool, S b x hxlen = (if b then B else A) := fun b ↦ by
        ext i; simp only [S, I, Finset.mem_filter, Finset.mem_univ, true_and, x,
          List.getElem_ofFn, decide_eq_true_eq]
        cases b
        · refine ⟨fun ⟨hyi, hi⟩ ↦ hi.elim id (fun hB ↦ ?_), fun hA ↦ ?_⟩
          · have hiI := hBI hB; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI
            exact absurd (hyi.symm.trans hiI) (by decide)
          · have hiI := hAI hA; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI
            exact ⟨hiI, Or.inl hA⟩
        · refine ⟨fun ⟨hyi, hi⟩ ↦ hi.elim (fun hA ↦ ?_) id, fun hB ↦ ?_⟩
          · have hiI := hAI hA; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI
            exact absurd (hyi.symm.trans hiI) (by decide)
          · have hiI := hBI hB; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI
            exact ⟨hiI, Or.inr hB⟩
      have hxf : empJointCount x y true false = empJointCount x₀ y true false := by
        rw [← hS_card false x hxlen, hS_eq false]; simpa using hAcard
      have hxt : empJointCount x y true true = empJointCount x₀ y true true := by
        rw [← hS_card true x hxlen, hS_eq true]; simpa using hBcard
      exact ⟨x, mem_condShellFinset_iff.mpr ⟨hxlen, eq_of_jointCount_true h hxlen hxf hxt⟩,
        Prod.ext (hS_eq false) (hS_eq true)⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    card_filter_getElem_bool y false, card_filter_getElem_bool y true]

private lemma condShell_term_bounds {x₀ y : List Bool} (h : x₀.length = y.length) (b : Bool) :
    Real.logb 2 ((y.count b).choose (empJointCount x₀ y true b) : ℝ) ≤
        (y.count b : ℝ) * binEntropyBase2 (empCondFreq x₀ y true b) ∧
      (y.count b : ℝ) * binEntropyBase2 (empCondFreq x₀ y true b) -
          Real.logb 2 ((x₀.length : ℝ) + 1) ≤
        Real.logb 2 ((y.count b).choose (empJointCount x₀ y true b) : ℝ) := by
  let nb := y.count b; let kb := empJointCount x₀ y true b
  have hkb : kb ≤ nb := empJointCount_le_count_right h true b
  by_cases hnb : nb = 0
  · have hkb0 : kb = 0 := Nat.eq_zero_of_le_zero (hnb ▸ hkb)
    have hlog_nn : 0 ≤ Real.logb 2 ((x₀.length : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) x₀.length])
    simp only [nb, kb] at hnb hkb0 ⊢; rw [hnb, hkb0]
    exact ⟨by simp, by simpa using hlog_nn⟩
  · have hnb_pos : 0 < nb := Nat.pos_of_ne_zero hnb
    have hcf : empCondFreq x₀ y true b = (kb : ℝ) / nb := empCondFreq_eq_count_div h true hnb_pos
    have hnb_le : (nb : ℝ) ≤ (x₀.length : ℝ) := Nat.cast_le.mpr (h ▸ List.count_le_length)
    have hlog_le : Real.logb 2 ((nb : ℝ) + 1) ≤ Real.logb 2 ((x₀.length : ℝ) + 1) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    rw [hcf]
    exact ⟨logb_choose_le hkb hnb_pos, by linarith [sub_logb_le_logb_choose hkb hnb_pos]⟩

private lemma mul_empCondEntropy_eq_sum {x₀ y : List Bool} (h : x₀.length = y.length) :
    (x₀.length : ℝ) * empCondEntropy x₀ y =
      (y.count false : ℝ) * binEntropyBase2 (empCondFreq x₀ y true false) +
        (y.count true : ℝ) * binEntropyBase2 (empCondFreq x₀ y true true) := by
  by_cases hpos : 0 < x₀.length
  · have hne : (x₀.length : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
    rw [empCondEntropy_eq_sum_binEntropyBase2 h hpos, empMarginalY_eq_count_div h false,
      empMarginalY_eq_count_div h true, ← h]
    field_simp [hne]
  · have hx0 : x₀ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero (h.symm.trans (by simp [hx0]))
    subst hx0; subst hy0; simp

/-- Upper bound `log₂ |S(x₀ | y)| ≤ ℓ(x₀) * H_emp(X | Y)`. -/
theorem logb_card_condShellFinset_le {x₀ y : List Bool} (h : x₀.length = y.length) :
    Real.logb 2 ((condShellFinset x₀ y).card : ℝ) ≤ (x₀.length : ℝ) * empCondEntropy x₀ y := by
  have h0 : 0 < (y.count false).choose (empJointCount x₀ y true false) :=
    Nat.choose_pos (empJointCount_le_count_right h true false)
  have h1 : 0 < (y.count true).choose (empJointCount x₀ y true true) :=
    Nat.choose_pos (empJointCount_le_count_right h true true)
  rw [card_condShellFinset h, Nat.cast_mul,
    Real.logb_mul (Nat.cast_pos.mpr h0).ne' (Nat.cast_pos.mpr h1).ne',
    mul_empCondEntropy_eq_sum h]
  exact add_le_add (condShell_term_bounds h false).1 (condShell_term_bounds h true).1

/-- Lower bound `ℓ(x₀) * H_emp(X | Y) - 2 * log₂(ℓ(x₀) + 1) ≤ log₂ |S(x₀ | y)|`. -/
theorem sub_logb_le_logb_card_condShellFinset {x₀ y : List Bool} (h : x₀.length = y.length) :
    (x₀.length : ℝ) * empCondEntropy x₀ y - 2 * Real.logb 2 ((x₀.length : ℝ) + 1) ≤
      Real.logb 2 ((condShellFinset x₀ y).card : ℝ) := by
  have h0 : 0 < (y.count false).choose (empJointCount x₀ y true false) :=
    Nat.choose_pos (empJointCount_le_count_right h true false)
  have h1 : 0 < (y.count true).choose (empJointCount x₀ y true true) :=
    Nat.choose_pos (empJointCount_le_count_right h true true)
  rw [card_condShellFinset h, Nat.cast_mul,
    Real.logb_mul (Nat.cast_pos.mpr h0).ne' (Nat.cast_pos.mpr h1).ne',
    mul_empCondEntropy_eq_sum h]
  linarith [(condShell_term_bounds h false).2, (condShell_term_bounds h true).2]

/-- Two-sided logarithmic approximation for conditional shells:
`|log₂ |S(x₀ | y)| - ℓ(x₀) * H_emp(X | Y)| ≤ 2 * log₂(ℓ(x₀) + 1)`. -/
theorem abs_logb_card_condShellFinset_sub_le {x₀ y : List Bool} (h : x₀.length = y.length) :
    |Real.logb 2 ((condShellFinset x₀ y).card : ℝ) - (x₀.length : ℝ) * empCondEntropy x₀ y| ≤
      2 * Real.logb 2 ((x₀.length : ℝ) + 1) := by
  have hnn : 0 ≤ Real.logb 2 ((x₀.length : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) x₀.length])
  rw [abs_le]
  exact ⟨by linarith [sub_logb_le_logb_card_condShellFinset h],
    by linarith [logb_card_condShellFinset_le h]⟩

private def bitWidth (n : ℕ) : ℕ :=
  Nat.rec 0 (fun j acc ↦ if 2 ^ j ≤ n then acc + 1 else acc) (n + 1)

private lemma primrec_two_pow : Primrec (fun s : ℕ ↦ 2 ^ s) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun s ↦ ?_
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring

private lemma primrec_bitWidth : Primrec bitWidth :=
  Primrec.nat_rec' Primrec.succ (Primrec.const 0)
    (Primrec.ite
      (Primrec.nat_le.comp (primrec_two_pow.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂

private lemma bitWidth_eq_zero : bitWidth 0 = 0 := by
  have hrec : ∀ m, Nat.rec 0 (fun j acc ↦ if 2 ^ j ≤ 0 then acc + 1 else acc) m = 0 := by
    intro m; induction m with | zero => rfl | succ m ih =>
      have : ¬ (2 ^ m ≤ 0) := not_le.mpr (Nat.two_pow_pos m)
      simpa [this] using ih
  exact hrec 1

private lemma bitWidth_eq_log2_add_one {n : ℕ} (hn : 0 < n) : bitWidth n = Nat.log2 n + 1 := by
  have hrec : ∀ m,
      Nat.rec 0 (fun j acc ↦ if 2 ^ j ≤ n then acc + 1 else acc) m =
        min m (Nat.log2 n + 1) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (if 2 ^ m ≤ n then
          Nat.rec 0 (fun j acc ↦ if 2 ^ j ≤ n then acc + 1 else acc) m + 1
        else Nat.rec 0 (fun j acc ↦ if 2 ^ j ≤ n then acc + 1 else acc) m) =
        min (m + 1) (Nat.log2 n + 1)
      rw [ih]
      have hiff : 2 ^ m ≤ n ↔ m ≤ Nat.log2 n := (Nat.le_log2 hn.ne').symm
      by_cases hm : m ≤ Nat.log2 n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hm) h)]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hm)]; omega
  have hlt : Nat.log2 n < n := by
    have h1 := Nat.log2_self_le hn.ne'; have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    omega
  rw [bitWidth, hrec (n + 1)]; omega

private lemma lt_two_pow_bitWidth (n : ℕ) : n < 2 ^ bitWidth n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [bitWidth_eq_zero]
  · rw [bitWidth_eq_log2_add_one (Nat.pos_of_ne_zero hn)]; exact Nat.lt_log2_self

private lemma bitWidth_cast_le_logb_add_one (n : ℕ) :
    (bitWidth n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [bitWidth_eq_zero]
    have hnn : 0 ≤ Real.logb 2 ((0 : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by norm_num)
    simp only [CharP.cast_eq_zero]; linarith
  · rw [bitWidth_eq_log2_add_one (Nat.pos_of_ne_zero hn), Nat.cast_add, Nat.cast_one]
    have hle : ((2 ^ Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by
      exact_mod_cast (Nat.log2_self_le hn).trans (Nat.le_add_right n 2)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one] at hlog
    linarith

private lemma bitWidth_cast_le_logb_of_pos {N : ℕ} (hN : 0 < N) :
    (bitWidth N : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := by
  rw [bitWidth_eq_log2_add_one hN, Nat.cast_add, Nat.cast_one]
  have hle : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.log2_self_le hN.ne'
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at hlog
  linarith

private lemma empJointCount_eq_length_filter_zip (x y : List Bool) (a b : Bool) :
    empJointCount x y a b =
      (((List.range (min x.length y.length)).map
          (fun i ↦ (x[i]?.getD false, y[i]?.getD false))).filter
        (fun p ↦ decide (p = (a, b)))).length := by
  have hzip :
      List.zip x y =
        (List.range (min x.length y.length)).map
          (fun i ↦ (x[i]?.getD false, y[i]?.getD false)) := by
    refine List.ext_getElem (by simp [List.length_zip]) fun i hi₁ _ ↦ ?_
    simp only [List.length_zip, lt_min_iff] at hi₁
    rw [List.getElem_zip, List.getElem_map, List.getElem_range]
    simp [List.getElem?_eq_getElem hi₁.1, List.getElem?_eq_getElem hi₁.2]
  rw [empJointCount_def, ← hzip, List.count_eq_length_filter]
  exact congrArg List.length (List.filter_congr fun ⟨u, v⟩ _ ↦ by
    cases u <;> cases v <;> cases a <;> cases b <;> rfl)

private lemma primrec_empJointCount :
    Primrec (fun q : (List Bool × List Bool) × (Bool × Bool) ↦
      empJointCount q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hmin : Primrec (fun xy : List Bool × List Bool ↦ min xy.1.length xy.2.length) :=
    Primrec.ite
      (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have hmap : Primrec (fun xy : List Bool × List Bool ↦
      (List.range (min xy.1.length xy.2.length)).map
        (fun i ↦ (xy.1[i]?.getD false, xy.2[i]?.getD false))) :=
    Primrec.list_map (Primrec.list_range.comp hmin)
      ((Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (Primrec.const false)).pair
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const false))).to₂
  have hrel : PrimrecRel (fun (p : Bool × Bool) (ab : Bool × Bool) ↦ p = ab) :=
    Primrec.eq (α := Bool × Bool)
  exact (Primrec.list_length.comp
      (hrel.listFilter.comp (hmap.comp Primrec.fst) Primrec.snd)).of_eq
    fun ⟨⟨x, y⟩, ⟨a, b⟩⟩ ↦ (empJointCount_eq_length_filter_zip x y a b).symm

private def condShellList (y : List Bool) (k₀ k₁ : ℕ) : List (List Bool) :=
  (wordsOfLength y.length).filter
    (fun z ↦ decide (empJointCount z y true false = k₀ ∧ empJointCount z y true true = k₁))

private lemma primrec_condShellList :
    Primrec (fun ykk : List Bool × ℕ × ℕ ↦ condShellList ykk.1 ykk.2.1 ykk.2.2) := by
  have hwords : Primrec (fun ykk : List Bool × ℕ × ℕ ↦ wordsOfLength ykk.1.length) :=
    primrec_wordsOfLength.comp (Primrec.list_length.comp Primrec.fst)
  have hrel : PrimrecRel (fun (z : List Bool) (ykk : List Bool × ℕ × ℕ) ↦
      empJointCount z ykk.1 true false = ykk.2.1 ∧
        empJointCount z ykk.1 true true = ykk.2.2) := by
    have hc0 : Primrec (fun q : List Bool × (List Bool × ℕ × ℕ) ↦
        empJointCount q.1 q.2.1 true false) := primrec_empJointCount.comp
      ((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair (Primrec.const (true, false)))
    have hc1 : Primrec (fun q : List Bool × (List Bool × ℕ × ℕ) ↦
        empJointCount q.1 q.2.1 true true) := primrec_empJointCount.comp
      ((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair (Primrec.const (true, true)))
    exact (Primrec.eq.comp hc0 (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).and
      (Primrec.eq.comp hc1 (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (hrel.listFilter.comp hwords Primrec.id).of_eq fun _ ↦ rfl

private lemma toFinset_condShellList {x₀ y : List Bool} (h : x₀.length = y.length) :
    (condShellList y (empJointCount x₀ y true false) (empJointCount x₀ y true true)).toFinset =
      condShellFinset x₀ y := by
  ext z
  simp only [List.mem_toFinset, condShellList, List.mem_filter, mem_wordsOfLength,
    decide_eq_true_eq, mem_condShellFinset_iff]
  exact ⟨fun ⟨hz, hf, ht⟩ ↦ ⟨hz, eq_of_jointCount_true h hz hf ht⟩,
    fun ⟨hz, hall⟩ ↦ ⟨hz, hall true false, hall true true⟩⟩

private def condShellDecode (p y : List Bool) : Option (List Bool) :=
  let w := bitWidth y.length
  if 2 * w ≤ p.length then
    let L := condShellList y (ofBits (p.take w)) (ofBits ((p.drop w).take w))
    if L.length = 0 then none
    else if p.length = 2 * w + bitWidth L.length then L[ofBits (p.drop (2 * w))]? else none
  else none

private lemma primrec₂_condShellDecode : Primrec₂ condShellDecode := by
  have hw : Primrec (fun py : List Bool × List Bool ↦ bitWidth py.2.length) :=
    primrec_bitWidth.comp (Primrec.list_length.comp Primrec.snd)
  have h2w : Primrec (fun py : List Bool × List Bool ↦ 2 * bitWidth py.2.length) :=
    Primrec.nat_mul.comp (Primrec.const 2) hw
  have hL : Primrec (fun py : List Bool × List Bool ↦
      condShellList py.2 (ofBits (py.1.take (bitWidth py.2.length)))
        (ofBits ((py.1.drop (bitWidth py.2.length)).take (bitWidth py.2.length)))) :=
    primrec_condShellList.comp
      (Primrec.snd.pair
        ((primrec_ofBits.comp (Primrec.list_take.comp hw Primrec.fst)).pair
          (primrec_ofBits.comp (Primrec.list_take.comp hw
            (Primrec.list_drop.comp hw Primrec.fst)))))
  have hcond1 : PrimrecPred (fun py : List Bool × List Bool ↦
      2 * bitWidth py.2.length ≤ py.1.length) :=
    Primrec.nat_le.comp h2w (Primrec.list_length.comp Primrec.fst)
  have hcond2 : PrimrecPred (fun py : List Bool × List Bool ↦
      (condShellList py.2 (ofBits (py.1.take (bitWidth py.2.length)))
        (ofBits ((py.1.drop (bitWidth py.2.length)).take (bitWidth py.2.length)))).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp hL) (Primrec.const 0)
  have hcond3 : PrimrecPred (fun py : List Bool × List Bool ↦
      py.1.length = 2 * bitWidth py.2.length +
        bitWidth (condShellList py.2 (ofBits (py.1.take (bitWidth py.2.length)))
          (ofBits ((py.1.drop (bitWidth py.2.length)).take (bitWidth py.2.length)))).length) :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.nat_add.comp h2w (primrec_bitWidth.comp (Primrec.list_length.comp hL)))
  have hget := Primrec.list_getElem?.comp hL
    (primrec_ofBits.comp (Primrec.list_drop.comp h2w Primrec.fst))
  exact Primrec.ite hcond1
    (Primrec.ite hcond2 (Primrec.const (none : Option (List Bool)))
      (Primrec.ite hcond3 hget (Primrec.const none)))
    (Primrec.const none)

private def condShellMachine (p y : List Bool) : Part (List Bool) :=
  Part.ofOption (condShellDecode p y)

private lemma isPrefixFreeMachine_condShellMachine :
    IsPrefixFreeMachine condShellMachine := by
  refine isPrefixFreeMachine_iff.mpr
    ⟨isPlainMachine_iff.mpr primrec₂_condShellDecode.to_comp.ofOption,
      fun y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
  simp only [condShellMachine, Set.mem_ofPred_eq, Part.ofOption_dom, Option.isSome_iff_exists,
    condShellDecode] at hp₁ hp₂
  rcases hp₁ with ⟨z₁, hz₁⟩; rcases hp₂ with ⟨z₂, hz₂⟩
  split_ifs at hz₁ with hlen₁ hL₁ htot₁
  split_ifs at hz₂ with hlen₂ hL₂ htot₂
  rcases hpref with ⟨r, rfl⟩
  let w := bitWidth y.length
  have hw₁ : w ≤ p₁.length := by omega
  have htake1 : (p₁ ++ r).take w = p₁.take w := List.take_append_of_le_length hw₁
  have htake2 : ((p₁ ++ r).drop w).take w = (p₁.drop w).take w := by
    have hdw : w ≤ (p₁.drop w).length := by rw [List.length_drop]; omega
    rw [List.drop_append_of_le_length hw₁, List.take_append_of_le_length hdw]
  simp only [w] at htake1 htake2
  rw [htake1, htake2] at htot₂
  have hpeq : p₁.length = (p₁ ++ r).length := htot₁.trans htot₂.symm
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hpeq; omega)
  simp [hr]

/-- Conditional shell coding upper bound: there exists a uniform constant `c : ℕ` such that for
all equal-length `x` and `y`,
`K(x | y) ≤ log₂ |S(x | y)| + 2 * log₂(ℓ(x) + 2) + c`. -/
theorem prefixComplexityCond_le_logb_card_condShellFinset :
    ∃ c : ℕ, ∀ x y : List Bool, x.length = y.length →
      (prefixComplexityCond x y : ℝ) ≤
        Real.logb 2 ((condShellFinset x y).card : ℝ) +
          2 * Real.logb 2 ((x.length : ℝ) + 2) + (c : ℝ) := by
  obtain ⟨cM, hcM⟩ :=
    prefixComplexityCond_le_of_isPrefixFreeMachine isPrefixFreeMachine_condShellMachine
  refine ⟨cM + 3, fun x y hlen ↦ ?_⟩
  let w := bitWidth y.length
  let k₀ := empJointCount x y true false
  let k₁ := empJointCount x y true true
  let L := condShellList y k₀ k₁
  have hL_toFin : L.toFinset = condShellFinset x y := toFinset_condShellList hlen
  have hL_len : L.length = (condShellFinset x y).card := by
    rw [← hL_toFin]
    exact (List.toFinset_card_of_nodup ((nodup_wordsOfLength y.length).filter _)).symm
  have hx_mem : x ∈ L := by
    rw [← List.mem_toFinset, hL_toFin]; exact self_mem_condShellFinset hlen
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hx_mem
  have hL_pos : 0 < L.length := lt_of_le_of_lt (Nat.zero_le idx) hidx_lt
  let m := bitWidth L.length
  let p := padBits w k₀ ++ padBits w k₁ ++ padBits m idx
  have hk₀_lt : k₀ < 2 ^ w :=
    lt_of_le_of_lt (empJointCount_le_length_left x y true false)
      (hlen ▸ lt_two_pow_bitWidth y.length)
  have hk₁_lt : k₁ < 2 ^ w :=
    lt_of_le_of_lt (empJointCount_le_length_left x y true true)
      (hlen ▸ lt_two_pow_bitWidth y.length)
  have hidx_pow : idx < 2 ^ m := hidx_lt.trans (lt_two_pow_bitWidth L.length)
  have hp_len : p.length = 2 * w + m := by
    dsimp only [p]; simp only [List.length_append, length_padBits]; omega
  have htake1 : p.take w = padBits w k₀ := by
    dsimp only [p]; rw [List.append_assoc, List.take_left' (by simp)]
  have htake2 : (p.drop w).take w = padBits w k₁ := by
    dsimp only [p]; rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
  have hdrop2 : p.drop (2 * w) = padBits m idx := by
    have h2w : (padBits w k₀ ++ padBits w k₁).length = 2 * w := by simp; omega
    dsimp only [p]; rw [List.drop_left' h2w]
  have hmem : x ∈ condShellMachine p y := by
    rw [condShellMachine, Part.mem_ofOption, condShellDecode]
    change (if 2 * w ≤ p.length then
        let L' := condShellList y (ofBits (p.take w)) (ofBits ((p.drop w).take w))
        if L'.length = 0 then none
        else if p.length = 2 * w + bitWidth L'.length then L'[ofBits (p.drop (2 * w))]? else none
      else none) = some x
    rw [htake1, htake2, ofBits_padBits_of_lt hk₀_lt, ofBits_padBits_of_lt hk₁_lt]
    have h2w_le : 2 * w ≤ p.length := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2w_le h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hL_pos.ne'),
      ite_eq_left_iff.mpr (fun h ↦ absurd hp_len h), hdrop2, ofBits_padBits_of_lt hidx_pow]
    exact List.getElem?_eq_some_iff.mpr ⟨hidx_lt, hidx_eq⟩
  have hkc_real : (prefixComplexityCond x y : ℝ) ≤ 2 * (w : ℝ) + (m : ℝ) + (cM : ℝ) := by
    have hkc : prefixComplexityCond x y ≤ 2 * w + m + cM := hp_len ▸ hcM p x y hmem
    exact_mod_cast hkc
  have hw_bound : (w : ℝ) ≤ Real.logb 2 ((x.length : ℝ) + 2) + 1 := by
    simpa [w, hlen] using bitWidth_cast_le_logb_add_one y.length
  have hm_bound : (m : ℝ) ≤ Real.logb 2 ((condShellFinset x y).card : ℝ) + 1 := by
    simpa [m, hL_len] using bitWidth_cast_le_logb_of_pos hL_pos
  push_cast; linarith

end ConditionalShellAndCodingBound

section ConcreteExampleAndErrata

/-- Section 7 concrete word `x` of length `35` and weight `9` (`eq:x_example`). -/
def exampleWordX : List Bool :=
  [false, true, false, true, false, false, false, true, false, false,
   true, false, false, false, false, false, true, false, true, false,
   false, false, false, true, false, false, false, false, false, true,
   false, false, false, false, true]

/-- Section 7 periodic side-information word `y` of length `35` obtained from `y₀ = 00100011`
(`eq:y0_example`). -/
def exampleWordY : List Bool :=
  ((List.replicate 5 [false, false, true, false, false, false, true, true]).flatten).take 35

/-- Length of `exampleWordX` is `35`. -/
@[simp] lemma exampleWordX_length : exampleWordX.length = 35 := by decide

/-- Hamming weight of `exampleWordX` is `9`. -/
@[simp] lemma exampleWordX_weight : wordWeight exampleWordX = 9 := by
  rw [wordWeight_def]; decide

/-- Length of `exampleWordY` is `35`. -/
@[simp] lemma exampleWordY_length : exampleWordY.length = 35 := by decide

/-- Hamming weight of `exampleWordY` is `13`. -/
@[simp] lemma exampleWordY_weight : wordWeight exampleWordY = 13 := by
  rw [wordWeight_def]; decide

/-- Exact empirical joint count `(0, 0)` for `(exampleWordX, exampleWordY)` is `18`. -/
@[simp] lemma exampleWord_jointCount_ff :
    empJointCount exampleWordX exampleWordY false false = 18 := by
  rw [empJointCount_def]; decide

/-- Exact empirical joint count `(0, 1)` for `(exampleWordX, exampleWordY)` is `8`. -/
@[simp] lemma exampleWord_jointCount_ft :
    empJointCount exampleWordX exampleWordY false true = 8 := by
  rw [empJointCount_def]; decide

/-- Exact empirical joint count `(1, 0)` for `(exampleWordX, exampleWordY)` is `4`. -/
@[simp] lemma exampleWord_jointCount_tf :
    empJointCount exampleWordX exampleWordY true false = 4 := by
  rw [empJointCount_def]; decide

/-- Exact empirical joint count `(1, 1)` for `(exampleWordX, exampleWordY)` is `5`. -/
@[simp] lemma exampleWord_jointCount_tt :
    empJointCount exampleWordX exampleWordY true true = 5 := by
  rw [empJointCount_def]; decide

/-- Concrete errata verification for `tab:jointxy` (`AKC6.tex:1240-1252`): actual joint counts of
`(exampleWordX, exampleWordY)` are `(18, 8, 4, 5)` with `y`-marginals `(22, 13)`, differing from
the table's `(19, 7, 6, 3)` and `(25, 10)`. -/
theorem exampleWord_table_discrepancy :
    empJointCount exampleWordX exampleWordY false false = 18 ∧
      empJointCount exampleWordX exampleWordY false true = 8 ∧
      empJointCount exampleWordX exampleWordY true false = 4 ∧
      empJointCount exampleWordX exampleWordY true true = 5 ∧
      exampleWordY.count false = 22 ∧
      exampleWordY.count true = 13 ∧
      empJointCount exampleWordX exampleWordY false false ≠ 19 ∧
      empJointCount exampleWordX exampleWordY false true ≠ 7 ∧
      empJointCount exampleWordX exampleWordY true false ≠ 6 ∧
      empJointCount exampleWordX exampleWordY true true ≠ 3 ∧
      exampleWordY.count false ≠ 25 ∧
      exampleWordY.count true ≠ 10 := by
  refine ⟨exampleWord_jointCount_ff, exampleWord_jointCount_ft, exampleWord_jointCount_tf,
    exampleWord_jointCount_tt, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exampleWord_jointCount_ff]; decide
  · rw [exampleWord_jointCount_ft]; decide
  · rw [exampleWord_jointCount_tf]; decide
  · rw [exampleWord_jointCount_tt]; decide
  · decide
  · decide

private lemma div_bounds_of_mem_Icc {z c l u : ℝ} (hl : 0 < l) (hlc : l ≤ c) (hcu : c ≤ u) :
    min (z / l) (z / u) ≤ z / c ∧ z / c ≤ max (z / l) (z / u) := by
  rcases le_total 0 z with hz | hz
  · have h1 : z / u ≤ z / c := div_le_div_of_nonneg_left hz (hl.trans_le hlc) hcu
    have h2 : z / c ≤ z / l := div_le_div_of_nonneg_left hz hl hlc
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
  · have hneg : 0 ≤ -z := neg_nonneg.mpr hz
    have h1 : (-z) / u ≤ (-z) / c := div_le_div_of_nonneg_left hneg (hl.trans_le hlc) hcu
    have h2 : (-z) / c ≤ (-z) / l := div_le_div_of_nonneg_left hneg hl hlc
    simp_rw [neg_div] at h1 h2
    exact ⟨(min_le_left _ _).trans (by linarith), (by linarith : z / c ≤ z / u).trans
      (le_max_right _ _)⟩

private lemma logb2_bounds_of_pow {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (k : ℝ) / m +
        min ((1 - (u ^ m / (2 : ℝ) ^ k)⁻¹) / ((m : ℝ) * 0.6931471803))
          ((1 - (u ^ m / (2 : ℝ) ^ k)⁻¹) / ((m : ℝ) * 0.6931471808)) ≤ Real.logb 2 u ∧
      Real.logb 2 u ≤ (k : ℝ) / m +
        max ((u ^ m / (2 : ℝ) ^ k - 1) / ((m : ℝ) * 0.6931471803))
          ((u ^ m / (2 : ℝ) ^ k - 1) / ((m : ℝ) * 0.6931471808)) := by
  let x := u ^ m / (2 : ℝ) ^ k
  have hxpos : 0 < x := div_pos (pow_pos hu m) (pow_pos (by norm_num) k)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlogx : Real.log x = (m : ℝ) * Real.log u - (k : ℝ) * Real.log 2 := by
    rw [Real.log_div (pow_pos hu m).ne' (pow_pos (by norm_num) k).ne', Real.log_pow, Real.log_pow]
  have hlogb : Real.logb 2 u = (k : ℝ) / m + Real.log x / ((m : ℝ) * Real.log 2) := by
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hl2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.logb, hlogx]; field_simp [hm_ne, hl2_ne]; ring
  have hmc_pos : 0 < (m : ℝ) * Real.log 2 := mul_pos hm_pos (Real.log_pos (by norm_num))
  have hdiv_lo := div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hxpos) hmc_pos.le
  have hdiv_hi := div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hxpos) hmc_pos.le
  have hhl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hm_pos.le
  have hhu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hm_pos.le
  have hml_pos : 0 < (m : ℝ) * 0.6931471803 := by positivity
  have hb1 := (div_bounds_of_mem_Icc (z := 1 - x⁻¹) hml_pos hhl hhu).1.trans hdiv_lo
  have hb2 := hdiv_hi.trans (div_bounds_of_mem_Icc (z := x - 1) hml_pos hhl hhu).2
  rw [hlogb]; exact ⟨by linarith, by linarith⟩

private lemma binEntropyBase2_eq_inv_logb (p : ℝ) :
    binEntropyBase2 p = p * Real.logb 2 p⁻¹ + (1 - p) * Real.logb 2 (1 - p)⁻¹ := by
  rw [binEntropyBase2_eq_logb, Real.logb_inv, Real.logb_inv]; ring

/-- Concrete numerical verification (`AKC6.tex:1254-1278`):
- For the actual `(exampleWordX, exampleWordY)`, `H_emp(X | Y) ∈ (0.78, 0.79)` and
  `35 * H_emp(X | Y) ∈ (27.5, 27.6)`.
- Even under the paper's `tab:jointxy` counts (`6/25`, `3/10`, weights `25/35`, `10/35`),
  the conditional entropy lies in `(0.81, 0.825)` (and `35 * · ∈ (28.6, 28.8)`), refuting `0.47`
  and `16.5` bits. -/
theorem exampleWord_condEntropy_bounds :
    (0.78 < empCondEntropy exampleWordX exampleWordY ∧
        empCondEntropy exampleWordX exampleWordY < 0.79) ∧
      (27.5 < (exampleWordX.length : ℝ) * empCondEntropy exampleWordX exampleWordY ∧
        (exampleWordX.length : ℝ) * empCondEntropy exampleWordX exampleWordY < 27.6) ∧
      (0.81 < (25 / 35 : ℝ) * binEntropyBase2 (6 / 25) +
          (10 / 35 : ℝ) * binEntropyBase2 (3 / 10) ∧
        (25 / 35 : ℝ) * binEntropyBase2 (6 / 25) +
          (10 / 35 : ℝ) * binEntropyBase2 (3 / 10) < 0.825) ∧
      (28.6 < (35 : ℝ) * ((25 / 35 : ℝ) * binEntropyBase2 (6 / 25) +
          (10 / 35 : ℝ) * binEntropyBase2 (3 / 10)) ∧
        (35 : ℝ) * ((25 / 35 : ℝ) * binEntropyBase2 (6 / 25) +
          (10 / 35 : ℝ) * binEntropyBase2 (3 / 10)) < 28.8) := by
  have h4_22 := logb2_bounds_of_pow (u := (22 / 4 : ℝ)) (by norm_num) (m := 2) (by norm_num) 5
  have h18_22 := logb2_bounds_of_pow (u := (22 / 18 : ℝ)) (by norm_num) (m := 7) (by norm_num) 2
  have h5_13 := logb2_bounds_of_pow (u := (13 / 5 : ℝ)) (by norm_num) (m := 8) (by norm_num) 11
  have h8_13 := logb2_bounds_of_pow (u := (13 / 8 : ℝ)) (by norm_num) (m := 3) (by norm_num) 2
  have h6_25 := logb2_bounds_of_pow (u := (25 / 6 : ℝ)) (by norm_num) (m := 1) (by norm_num) 2
  have h19_25 := logb2_bounds_of_pow (u := (25 / 19 : ℝ)) (by norm_num) (m := 5) (by norm_num) 2
  have h3_10 := logb2_bounds_of_pow (u := (10 / 3 : ℝ)) (by norm_num) (m := 4) (by norm_num) 7
  have h7_10 := logb2_bounds_of_pow (u := (10 / 7 : ℝ)) (by norm_num) (m := 2) (by norm_num) 1
  have hlen : exampleWordX.length = exampleWordY.length := by
    rw [exampleWordX_length, exampleWordY_length]
  have hyf : exampleWordY.count false = 22 := by decide
  have hyt : exampleWordY.count true = 13 := by decide
  have hemp :
      empCondEntropy exampleWordX exampleWordY =
        (22 / 35 : ℝ) * binEntropyBase2 (4 / 22) + (13 / 35 : ℝ) * binEntropyBase2 (5 / 13) := by
    have hc_f : empMarginalY exampleWordX exampleWordY false = (22 / 35 : ℝ) := by
      rw [empMarginalY_eq_count_div hlen false, exampleWordY_length, hyf]; norm_num
    have hc_t : empMarginalY exampleWordX exampleWordY true = (13 / 35 : ℝ) := by
      rw [empMarginalY_eq_count_div hlen true, exampleWordY_length, hyt]; norm_num
    have hcf : empCondFreq exampleWordX exampleWordY true false = (4 / 22 : ℝ) := by
      rw [empCondFreq_eq_count_div hlen true (by omega), exampleWord_jointCount_tf, hyf]; norm_num
    have hct : empCondFreq exampleWordX exampleWordY true true = (5 / 13 : ℝ) := by
      rw [empCondFreq_eq_count_div hlen true (by omega), exampleWord_jointCount_tt, hyt]; norm_num
    rw [empCondEntropy_eq_sum_binEntropyBase2 hlen (by decide), hc_f, hc_t, hcf, hct]
  have hb_4_22 : binEntropyBase2 (4 / 22 : ℝ) =
      (4 / 22 : ℝ) * Real.logb 2 (22 / 4 : ℝ) + (18 / 22 : ℝ) * Real.logb 2 (22 / 18 : ℝ) := by
    rw [binEntropyBase2_eq_inv_logb]; norm_num
  have hb_5_13 : binEntropyBase2 (5 / 13 : ℝ) =
      (5 / 13 : ℝ) * Real.logb 2 (13 / 5 : ℝ) + (8 / 13 : ℝ) * Real.logb 2 (13 / 8 : ℝ) := by
    rw [binEntropyBase2_eq_inv_logb]; norm_num
  have hb_6_25 : binEntropyBase2 (6 / 25 : ℝ) =
      (6 / 25 : ℝ) * Real.logb 2 (25 / 6 : ℝ) + (19 / 25 : ℝ) * Real.logb 2 (25 / 19 : ℝ) := by
    rw [binEntropyBase2_eq_inv_logb]; norm_num
  have hb_3_10 : binEntropyBase2 (3 / 10 : ℝ) =
      (3 / 10 : ℝ) * Real.logb 2 (10 / 3 : ℝ) + (7 / 10 : ℝ) * Real.logb 2 (10 / 7 : ℝ) := by
    rw [binEntropyBase2_eq_inv_logb]; norm_num
  rw [hemp, exampleWordX_length, hb_4_22, hb_5_13, hb_6_25, hb_3_10]
  norm_num at h4_22 h18_22 h5_13 h8_13 h6_25 h19_25 h3_10 h7_10
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Section 7 conditional shell cardinality and normalized rates (`AKC6.tex:1287-1296`) for
`(exampleWordX, exampleWordY)` and Table 1:
- `(condShellFinset exampleWordX exampleWordY).card = 9414405` (`C(22, 4) * C(13, 5)`),
  with `log₂ |S(x | y)| ∈ (23.16, 23.17)`, shell rate `∈ (0.83, 0.85)`, and header-inclusive
  rate `(log₂ |S(x | y)| + log₂ 22 + log₂ 13) / (35 H_emp(X | Y)) ∈ (1.13, 1.15)`.
- Table 1's counts `(25, 6)` and `(10, 3)` yield shell size `21252000` with
  `log₂(21252000) ∈ (24.34, 24.35)`. -/
theorem exampleWord_condShell_bounds :
    (condShellFinset exampleWordX exampleWordY).card = 9414405 ∧
      ((25 : ℕ).choose 6 * (10 : ℕ).choose 3 = 21252000) ∧
      Real.logb 2 ((condShellFinset exampleWordX exampleWordY).card : ℝ) ∈ Set.Ioo 23.16 23.17 ∧
      Real.logb 2 ((condShellFinset exampleWordX exampleWordY).card : ℝ) /
        ((exampleWordX.length : ℝ) * empCondEntropy exampleWordX exampleWordY) ∈
          Set.Ioo 0.83 0.85 ∧
      (Real.logb 2 ((condShellFinset exampleWordX exampleWordY).card : ℝ) +
          Real.logb 2 22 + Real.logb 2 13) /
        ((exampleWordX.length : ℝ) * empCondEntropy exampleWordX exampleWordY) ∈
          Set.Ioo 1.13 1.15 ∧
      Real.logb 2 (((25 : ℕ).choose 6 * (10 : ℕ).choose 3 : ℕ) : ℝ) ∈ Set.Ioo 24.34 24.35 := by
  have hlen : exampleWordX.length = exampleWordY.length := by
    rw [exampleWordX_length, exampleWordY_length]
  have hyf : exampleWordY.count false = 22 := by decide
  have hyt : exampleWordY.count true = 13 := by decide
  have h22 : (22 : ℕ).choose 4 = 7315 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose 22 4
    rw [show (22 : ℕ).descFactorial 4 = 175560 by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero],
      show Nat.factorial 4 = 24 by decide] at h; omega
  have h13 : (13 : ℕ).choose 5 = 1287 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose 13 5
    rw [show (13 : ℕ).descFactorial 5 = 154440 by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero],
      show Nat.factorial 5 = 120 by decide] at h; omega
  have h25 : (25 : ℕ).choose 6 = 177100 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose 25 6
    rw [show (25 : ℕ).descFactorial 6 = 127512000 by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero],
      show Nat.factorial 6 = 720 by decide] at h; omega
  have h10 : (10 : ℕ).choose 3 = 120 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose 10 3
    rw [show (10 : ℕ).descFactorial 3 = 720 by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero],
      show Nat.factorial 3 = 6 by decide] at h; omega
  have hcard : (condShellFinset exampleWordX exampleWordY).card = 9414405 := by
    rw [card_condShellFinset hlen, hyf, hyt, exampleWord_jointCount_tf,
      exampleWord_jointCount_tt, h22, h13]
  have htab : (25 : ℕ).choose 6 * (10 : ℕ).choose 3 = 21252000 := by rw [h25, h10]
  have hlogS : Real.logb 2 (9414405 : ℝ) = 23 + Real.logb 2 (9414405 / 8388608 : ℝ) := by
    have hm : (9414405 : ℝ) = (2 : ℝ) ^ (23 : ℕ) * (9414405 / 8388608 : ℝ) := by
      rw [show (2 : ℝ) ^ (23 : ℕ) = (2 : ℝ) ^ 10 * (2 : ℝ) ^ 10 * (2 : ℝ) ^ 3 by ring]; norm_num
    rw [hm, Real.logb_mul (by positivity) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  have hlogT : Real.logb 2 (21252000 : ℝ) = 24 + Real.logb 2 (21252000 / 16777216 : ℝ) := by
    have hm : (21252000 : ℝ) = (2 : ℝ) ^ (24 : ℕ) * (21252000 / 16777216 : ℝ) := by
      rw [show (2 : ℝ) ^ (24 : ℕ) = (2 : ℝ) ^ 10 * (2 : ℝ) ^ 10 * (2 : ℝ) ^ 4 by ring]; norm_num
    rw [hm, Real.logb_mul (by positivity) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  have hs :=
    logb2_bounds_of_pow (u := (9414405 / 8388608 : ℝ)) (by norm_num) (m := 6) (by norm_num) 1
  have ht :=
    logb2_bounds_of_pow (u := (21252000 / 16777216 : ℝ)) (by norm_num) (m := 3) (by norm_num) 1
  have h22l := logb2_bounds_of_pow (u := (22 : ℝ)) (by norm_num) (m := 2) (by norm_num) 9
  have h13l := logb2_bounds_of_pow (u := (13 : ℝ)) (by norm_num) (m := 3) (by norm_num) 11
  norm_num at hs ht h22l h13l
  obtain ⟨_, ⟨hd_lo, hd_hi⟩, _, _⟩ := exampleWord_condEntropy_bounds
  have hd_pos : 0 < (exampleWordX.length : ℝ) * empCondEntropy exampleWordX exampleWordY := by
    linarith
  refine ⟨hcard, htab, ?_, ?_, ?_, ?_⟩
  · rw [hcard, Nat.cast_ofNat, hlogS]; exact ⟨by linarith, by linarith⟩
  · rw [hcard, Nat.cast_ofNat, hlogS, Set.mem_Ioo, lt_div_iff₀ hd_pos, div_lt_iff₀ hd_pos]
    exact ⟨by linarith, by linarith⟩
  · rw [hcard, Nat.cast_ofNat, hlogS, Set.mem_Ioo, lt_div_iff₀ hd_pos, div_lt_iff₀ hd_pos]
    exact ⟨by linarith, by linarith⟩
  · rw [htab, Nat.cast_ofNat, hlogT]; exact ⟨by linarith, by linarith⟩

end ConcreteExampleAndErrata

end Papers.arxiv_2512_21193

end
