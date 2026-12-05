module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Yizhi Huang, Shivam
   Nadimpalli, Rocco A. Servedio, Tianqi Yang, "Halfspaces are hard to test with relative
   error", arXiv:2511.06171, https://arxiv.org/abs/2511.06171. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06171.Defs
public import CslibFrontier.Probability.Conditioning
import Papers.arxiv_2511_06171.Params
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good Pairs and Typical Sample Tuples

Formalization of Definitions 9–10 (`def:good`, `def:typical`) and Lemma 11 (`lemma:easy1`) of
`arXiv:2511.06171` (`sections/Boolean-lower-bound.tex:882-1090`).

## Main definitions

* `Papers.arxiv_2511_06171.colSet`: column equivalence classes `col_c(U) ⊆ Fin n`.
* `Papers.arxiv_2511_06171.IsGoodTriple`, `IsGoodPair`: goodness conditions `good(z, U, c)`
  and `good(z, U)` (`sections/Boolean-lower-bound.tex:906-940`).
* `Papers.arxiv_2511_06171.jointSphereDist`, `compatibleCenters`, `posteriorCenterDist`:
  the joint distribution of `(z, U)` and posterior `Z_U` of `z` given `U`.
* `Papers.arxiv_2511_06171.typicalThreshold`, `IsTypical`: typical sample tuples
  (`sections/Boolean-lower-bound.tex:942-947`).

## Main results

* `Papers.arxiv_2511_06171.posteriorCenterDist_eq_uniformOfFinset`: `Z_U` is uniform on
  `compatibleCenters U = {z | ∀ j, ham(U j, z) = r}`.
* `Papers.arxiv_2511_06171.prob_not_isGoodPair_le`:
  `Pr_{z, U}[¬ good(z, U)] ≤ exp(-2 * n^{0.01})` eventually.
* `Papers.arxiv_2511_06171.prob_not_isTypical_le`: Lemma 11 (`lemma:easy1`), showing `U` is
  typical with probability at least `1 - n^{-ω(1)}` (`sections/Boolean-lower-bound.tex:1005-1009`).
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators ENNReal

/-! ### Column Partition and Hamming Weight -/

/-- The column equivalence class `col_c(U) = {i ∈ Fin n | (U 0 i, ..., U (s-1) i) = c}`
(`sections/Boolean-lower-bound.tex:884-887`). -/
def colSet {n s : ℕ} (U : Fin s → BitString n) (c : BitString s) : Finset (Fin n) :=
  univ.filter fun i => (fun j => U j i) = c

theorem mem_colSet {n s : ℕ} {U : Fin s → BitString n} {c : BitString s} {i : Fin n} :
    i ∈ colSet U c ↔ (fun j => U j i) = c := by
  simp [colSet]

theorem disjoint_colSet {n s : ℕ} (U : Fin s → BitString n) {c₁ c₂ : BitString s}
    (h : c₁ ≠ c₂) : Disjoint (colSet U c₁) (colSet U c₂) :=
  disjoint_filter.2 fun _ _ h1 h2 => h (h1.symm.trans h2)

theorem biUnion_colSet {n s : ℕ} (U : Fin s → BitString n) :
    (univ : Finset (BitString s)).biUnion (colSet U) = univ := by
  ext i; simp only [mem_biUnion, mem_univ, true_and, mem_colSet]
  exact ⟨fun _ => trivial, fun _ => ⟨fun j => U j i, rfl⟩⟩

theorem sum_card_colSet {n s : ℕ} (U : Fin s → BitString n) :
    ∑ c : BitString s, (colSet U c).card = n := by
  rw [← card_biUnion (fun c₁ _ c₂ _ h => disjoint_colSet U h), biUnion_colSet,
    card_univ, Fintype.card_fin]

/-- Hamming weight `|c|` of `c ∈ {0, 1}^s`. -/
def bitWeight {s : ℕ} (c : BitString s) : ℕ :=
  #{j : Fin s | c j = true}

theorem bitWeight_le {s : ℕ} (c : BitString s) : bitWeight c ≤ s := by
  simpa [bitWeight] using card_filter_le (univ : Finset (Fin s)) (fun j => c j = true)

theorem bitWeight_zero (s : ℕ) : bitWeight (zeroBitString s) = 0 := by
  simp [bitWeight]

theorem bitWeight_all_true (s : ℕ) : bitWeight (fun _ : Fin s => true) = s := by
  simp [bitWeight]

theorem bitWeight_lt_of_eq_false {s : ℕ} {c : BitString s} {i : Fin s} (hi : c i = false) :
    bitWeight c < s := by
  have hlt : #{j : Fin s | c j = true} < (univ : Finset (Fin s)).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun heq => by
      have : i ∈ univ.filter (fun j => c j = true) := by rw [heq]; exact mem_univ i
      simp [hi] at this⟩)
  simpa [bitWeight] using hlt

theorem bitWeight_update_true_of_false {s : ℕ} {c : BitString s} {i : Fin s}
    (hi : c i = false) :
    bitWeight (Function.update c i true) = bitWeight c + 1 := by
  have hsub : (univ.filter fun j : Fin s => Function.update c i true j = true) =
      insert i (univ.filter fun j : Fin s => c j = true) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  have hnm : i ∉ univ.filter fun j : Fin s => c j = true := by simp [hi]
  unfold bitWeight; rw [hsub, card_insert_of_notMem hnm]

theorem card_false_eq_sub_bitWeight {s : ℕ} (c : BitString s) :
    #{j : Fin s | c j = false} = s - bitWeight c := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin s))) (fun j => c j = true)
  rw [card_univ, Fintype.card_fin] at h
  have hfilt : (univ.filter fun j : Fin s => ¬ c j = true) =
      univ.filter fun j : Fin s => c j = false := by
    ext j; simp
  rw [hfilt] at h
  unfold bitWeight
  omega

/-! ### Definitions 9 and 10: Good Pairs and Typical Tuples -/

/-- Definition 9 (`def:good`, `sections/Boolean-lower-bound.tex:932-938`):
the triple `(z, U, c)` is good if the counts of `z_i = 0` and `z_i = 1` in `col_c(U)` match their
expectations within `± n^{0.51}`. -/
def IsGoodTriple {n s : ℕ} (δ : ℝ) (z : BitString n) (U : Fin s → BitString n)
    (c : BitString s) : Prop :=
  |((#{i ∈ colSet U c | z i = false} : ℕ) : ℝ) -
      (n : ℝ) / 2 * (δ ^ bitWeight c * (1 - δ) ^ (s - bitWeight c))| ≤ (n : ℝ) ^ (0.51 : ℝ) ∧
  |((#{i ∈ colSet U c | z i = true} : ℕ) : ℝ) -
      (n : ℝ) / 2 * (δ ^ (s - bitWeight c) * (1 - δ) ^ bitWeight c)| ≤ (n : ℝ) ^ (0.51 : ℝ)

/-- Definition 9 (`def:good`, `sections/Boolean-lower-bound.tex:939`):
the pair `(z, U)` is good if `(z, U, c)` is good for all `c ∈ {0, 1}^s`. -/
def IsGoodPair {n s : ℕ} (δ : ℝ) (z : BitString n) (U : Fin s → BitString n) : Prop :=
  ∀ c : BitString s, IsGoodTriple δ z U c

theorem IsGoodPair.false_bound {n s : ℕ} {δ : ℝ} {z : BitString n}
    {U : Fin s → BitString n} (h : IsGoodPair δ z U) (c : BitString s) :
    |((#{i ∈ colSet U c | z i = false} : ℕ) : ℝ) -
        (n : ℝ) / 2 * (δ ^ bitWeight c * (1 - δ) ^ (s - bitWeight c))| ≤
      (n : ℝ) ^ (0.51 : ℝ) := by
  exact (h c).1

theorem IsGoodPair.true_bound {n s : ℕ} {δ : ℝ} {z : BitString n}
    {U : Fin s → BitString n} (h : IsGoodPair δ z U) (c : BitString s) :
    |((#{i ∈ colSet U c | z i = true} : ℕ) : ℝ) -
        (n : ℝ) / 2 * (δ ^ (s - bitWeight c) * (1 - δ) ^ bitWeight c)| ≤
      (n : ℝ) ^ (0.51 : ℝ) := by
  exact (h c).2

/-- For any good pair `(z, U)`, `|col_c(U)|` matches its expectation within `± 2 n^{0.51}`
(`sections/Boolean-lower-bound.tex:951-955`). -/
theorem card_colSet_of_isGoodPair {n s : ℕ} {δ : ℝ} {z : BitString n}
    {U : Fin s → BitString n} (h : IsGoodPair δ z U) (c : BitString s) :
    |((colSet U c).card : ℝ) -
      (n : ℝ) / 2 * (δ ^ bitWeight c * (1 - δ) ^ (s - bitWeight c) +
        δ ^ (s - bitWeight c) * (1 - δ) ^ bitWeight c)| ≤ 2 * (n : ℝ) ^ (0.51 : ℝ) := by
  have hpart : (colSet U c).card =
      #{i ∈ colSet U c | z i = false} + #{i ∈ colSet U c | z i = true} := by
    have h := card_filter_add_card_filter_not (s := colSet U c) (fun i => z i = false)
    have hf : (colSet U c).filter (fun i => ¬ z i = false) =
        (colSet U c).filter (fun i => z i = true) := by ext i; simp
    rw [hf] at h; exact h.symm
  rcases h c with ⟨h0, h1⟩
  rw [hpart, Nat.cast_add]
  have hrew : ((#{i ∈ colSet U c | z i = false} : ℕ) : ℝ) +
      ((#{i ∈ colSet U c | z i = true} : ℕ) : ℝ) -
      (n : ℝ) / 2 * (δ ^ bitWeight c * (1 - δ) ^ (s - bitWeight c) +
        δ ^ (s - bitWeight c) * (1 - δ) ^ bitWeight c) =
      (((#{i ∈ colSet U c | z i = false} : ℕ) : ℝ) -
        (n : ℝ) / 2 * (δ ^ bitWeight c * (1 - δ) ^ (s - bitWeight c))) +
      (((#{i ∈ colSet U c | z i = true} : ℕ) : ℝ) -
        (n : ℝ) / 2 * (δ ^ (s - bitWeight c) * (1 - δ) ^ bitWeight c)) := by ring
  rw [hrew]
  exact (abs_add_le _ _).trans (by linarith)

/-- Joint distribution of `(z, U)` where `z ~ {0, 1}^n` is uniform and `U` consists of `s`
independent uniform draws from `Sphere_r(z)` (`sections/Boolean-lower-bound.tex:867-868`). -/
noncomputable def jointSphereDist (n r s : ℕ) (hr : r ≤ n) :
    PMF (BitString n × (Fin s → BitString n)) :=
  (Cslib.Probability.PMF.uniformOfFintype (BitString n)).bind fun z =>
    (Cslib.Probability.PMF.iid
      (Cslib.Probability.PMF.uniformOfFinset (hammingSphere z r) (hammingSphere_nonempty z hr))
      s).map fun U => (z, U)

theorem jointSphereDist_eq_bind (n r s : ℕ) (hr : r ≤ n) :
    jointSphereDist n r s hr =
      (Cslib.Probability.PMF.uniformOfFintype (BitString n)).bind fun z =>
        (Cslib.Probability.PMF.iid
          (Cslib.Probability.PMF.uniformOfFinset (hammingSphere z r) (hammingSphere_nonempty z hr))
          s).map fun U => (z, U) := by rfl

/-- The set of centers `z` compatible with a sample tuple `U`, i.e., `∀ j, ham(U j, z) = r`. -/
def compatibleCenters {n : ℕ} (r : ℕ) {s : ℕ} (U : Fin s → BitString n) : Finset (BitString n) :=
  univ.filter fun z => ∀ j : Fin s, hammingDist (U j) z = r

theorem mem_compatibleCenters {n r s : ℕ} {U : Fin s → BitString n} {z : BitString n} :
    z ∈ compatibleCenters r U ↔ ∀ j : Fin s, hammingDist (U j) z = r := by
  simp [compatibleCenters]

theorem jointSphereDist_apply {n r s : ℕ} (hr : r ≤ n)
    (z : BitString n) (U : Fin s → BitString n) :
    jointSphereDist n r s hr (z, U) =
      if z ∈ compatibleCenters r U then
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (((n.choose r : ℕ) : ℝ≥0∞)⁻¹) ^ s
      else 0 := by
  classical
  rw [jointSphereDist, PMF.bind_apply, tsum_eq_single z]
  · rw [PMF.map_apply, tsum_eq_single U]
    · simp only [↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Cslib.Probability.PMF.iid_apply, Cslib.Probability.PMF.uniformOfFinset_apply,
        card_hammingSphere, mem_hammingSphere, mem_compatibleCenters]
      by_cases hU : ∀ j : Fin s, hammingDist (U j) z = r
      · simp [hU]
      · simp only [hU, ↓reduceIte]
        have ⟨j, hj⟩ : ∃ j : Fin s, hammingDist (U j) z ≠ r := by
          by_contra hall; push Not at hall; exact hU hall
        have : (∏ i : Fin s, if hammingDist (U i) z = r then ((n.choose r : ℝ≥0∞)⁻¹) else 0) = 0 :=
          Finset.prod_eq_zero (mem_univ j) (by simp [hj])
        simp [this]
    · intro U' hU'; simp [Ne.symm hU']
  · intro z' hz'
    rw [PMF.map_apply, tsum_eq_zero_iff.2 (fun U' => by simp [Ne.symm hz']), mul_zero]

theorem mem_support_jointSphereDist_snd {n r s : ℕ} (hr : r ≤ n) (U : Fin s → BitString n) :
    U ∈ ((jointSphereDist n r s hr).map Prod.snd).support ↔ (compatibleCenters r U).Nonempty := by
  rw [PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨z, U'⟩, hmem, rfl⟩
    rw [PMF.mem_support_iff, jointSphereDist_apply] at hmem
    by_cases hz : z ∈ compatibleCenters r U'
    · exact ⟨z, hz⟩
    · simp [hz] at hmem
  · rintro ⟨z, hz⟩
    refine ⟨(z, U), ?_, rfl⟩
    simp only [PMF.mem_support_iff, jointSphereDist_apply, hz, ↓reduceIte]
    have h2 : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hc : ((n.choose r : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hr).ne'
    have h2' : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hc' : ((n.choose r : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 h2') (pow_ne_zero s (ENNReal.inv_ne_zero.2 hc'))

/-- The conditional distribution `Z_U` of `z` given `U` (`sections/Boolean-lower-bound.tex:870`). -/
noncomputable def posteriorCenterDist (n r s : ℕ) (hr : r ≤ n) (U : Fin s → BitString n) :
    PMF (BitString n) :=
  Cslib.Probability.PMF.conditionalSnd ((jointSphereDist n r s hr).map Prod.swap) U

theorem marginal_mul_posteriorCenterDist_toReal {n r s : ℕ} (hr : r ≤ n)
    (U : Fin s → BitString n) (z : BitString n) :
    (((jointSphereDist n r s hr).map Prod.snd) U).toReal *
      (posteriorCenterDist n r s hr U z).toReal =
      (jointSphereDist n r s hr (z, U)).toReal := by
  have hfst : ((jointSphereDist n r s hr).map Prod.swap).map Prod.fst =
      (jointSphereDist n r s hr).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have h := Cslib.Probability.PMF.marginal_mul_conditionalSnd
    ((jointSphereDist n r s hr).map Prod.swap) U z
  rw [hfst] at h
  have hswap : ((jointSphereDist n r s hr).map Prod.swap) (U, z) =
      jointSphereDist n r s hr (z, U) := by
    rw [PMF.map_apply, tsum_eq_single (z, U)]
    · simp
    · intro p hp; simp only [ite_eq_right_iff]
      intro heq
      exact absurd (Prod.ext (congrArg Prod.snd heq).symm (congrArg Prod.fst heq).symm) hp
  rw [hswap] at h
  rw [posteriorCenterDist, ← ENNReal.toReal_mul, h]

/-- `Z_U` is the uniform distribution on `compatibleCenters r U`. -/
theorem posteriorCenterDist_eq_uniformOfFinset {n r s : ℕ} (hr : r ≤ n)
    (U : Fin s → BitString n) (hU : (compatibleCenters r U).Nonempty) :
    posteriorCenterDist n r s hr U =
      Cslib.Probability.PMF.uniformOfFinset (compatibleCenters r U) hU := by
  classical
  have hsupp : U ∈ (((jointSphereDist n r s hr).map Prod.swap).map Prod.fst).support := by
    have heq : ((jointSphereDist n r s hr).map Prod.swap).map Prod.fst =
        (jointSphereDist n r s hr).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [heq]
    exact (mem_support_jointSphereDist_snd hr U).2 hU
  have hswap (z : BitString n) :
      ((jointSphereDist n r s hr).map Prod.swap) (U, z) = jointSphereDist n r s hr (z, U) := by
    rw [PMF.map_apply, tsum_eq_single (z, U)]
    · simp
    · intro p hp; simp only [ite_eq_right_iff]
      intro heq
      exact absurd (Prod.ext (congrArg Prod.snd heq).symm (congrArg Prod.fst heq).symm) hp
  set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (((n.choose r : ℕ) : ℝ≥0∞)⁻¹) ^ s
  have hc_pos : c ≠ 0 := by
    have h2' : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hc' : ((n.choose r : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 h2') (pow_ne_zero s (ENNReal.inv_ne_zero.2 hc'))
  have hc_ne_top : c ≠ ⊤ := by
    have h2 : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hc : ((n.choose r : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h2)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hc))
  have hmarg : (((jointSphereDist n r s hr).map Prod.swap).map Prod.fst) U =
      ((compatibleCenters r U).card : ℝ≥0∞) * c := by
    rw [Cslib.Probability.PMF.map_fst_apply, tsum_fintype]
    simp_rw [hswap, jointSphereDist_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  ext z
  rw [posteriorCenterDist, Cslib.Probability.PMF.conditionalSnd_apply _ U hsupp, hswap,
    jointSphereDist_apply, hmarg, Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases hz : z ∈ compatibleCenters r U
  · simp only [hz, ↓reduceIte]
    have hcard0 : ((compatibleCenters r U).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 hU).ne'
    change c / (((compatibleCenters r U).card : ℝ≥0∞) * c) = ((compatibleCenters r U).card : ℝ≥0∞)⁻¹
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hcard0) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_assoc, ENNReal.inv_mul_cancel hc_pos hc_ne_top, mul_one]
  · simp [hz]

/-- Concrete superpolynomial threshold `η(n) = exp(-n^{0.01}) = n^{-ω(1)}` for Definition 10. -/
noncomputable def typicalThreshold (n : ℕ) : ℝ :=
  Real.exp (-(n : ℝ) ^ (0.01 : ℝ))

theorem typicalThreshold_eq_exp (n : ℕ) :
    typicalThreshold n = Real.exp (-(n : ℝ) ^ (0.01 : ℝ)) := by rfl

theorem typicalThreshold_pos (n : ℕ) : 0 < typicalThreshold n := by
  exact Real.exp_pos _

theorem typicalThreshold_superpoly (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, typicalThreshold n ≤ (n : ℝ) ^ (-C) := by
  have hlim := tendsto_exp_neg_rpow_mul_rpow_zero (a := (0.01 : ℝ)) (by norm_num) C
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with n hlt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold typicalThreshold
  rw [Real.rpow_neg hn_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
  exact hlt.le

/-- Definition 10 (`def:typical`, `sections/Boolean-lower-bound.tex:942-947`):
a tuple `U` in the support of `U` is *typical* if
`Pr_{z ~ Z_U}[good(z, U)] ≥ 1 - typicalThreshold n`. -/
def IsTypical {n : ℕ} (r s : ℕ) (hr : r ≤ n) (δ : ℝ) (U : Fin s → BitString n) : Prop :=
  (compatibleCenters r U).Nonempty ∧
    ((posteriorCenterDist n r s hr U).toOuterMeasure {z | ¬ IsGoodPair δ z U}).toReal ≤
      typicalThreshold n

theorem IsTypical.compatibleCenters_nonempty {n r s : ℕ} {hr : r ≤ n} {δ : ℝ}
    {U : Fin s → BitString n} (h : IsTypical r s hr δ U) :
    (compatibleCenters r U).Nonempty := by
  exact h.1

theorem IsTypical.prob_not_good_le {n r s : ℕ} {hr : r ≤ n} {δ : ℝ}
    {U : Fin s → BitString n} (h : IsTypical r s hr δ U) :
    ((posteriorCenterDist n r s hr U).toOuterMeasure {z | ¬ IsGoodPair δ z U}).toReal ≤
      typicalThreshold n := by
  exact h.2

/-! ### Auxiliary Binomial-Flip Distribution and Lemma 11 (`lemma:easy1`) -/

/-- Single-coordinate distribution of `(z_i, (u_i^1, ..., u_i^s))` when `z_i` is uniform and each
`u_i^j` independently flips `z_i` with probability `p`. -/
private noncomputable def coordFlipDist (s : ℕ) (p : unitInterval) :
    PMF (Bool × BitString s) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun zi =>
    (Cslib.Probability.PMF.pi fun _ : Fin s => Cslib.Probability.PMF.coin p).map fun flips =>
      (zi, fun j => xor zi (flips j))

private theorem coordFlipDist_apply (s : ℕ) (p : unitInterval) (zi : Bool) (c : BitString s) :
    (coordFlipDist s p (zi, c)).toReal =
      (1 / 2 : ℝ) *
        ((p : ℝ) ^ (if zi then s - bitWeight c else bitWeight c) *
          (1 - (p : ℝ)) ^ (if zi then bitWeight c else s - bitWeight c)) := by
  classical
  have hmass : coordFlipDist s p (zi, c) =
      (2 : ℝ≥0∞)⁻¹ * ∏ j : Fin s, Cslib.Probability.PMF.coin p (xor zi (c j)) := by
    rw [coordFlipDist, PMF.bind_apply, tsum_eq_single zi]
    · rw [PMF.map_apply, tsum_eq_single (fun j => xor zi (c j))]
      · simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
          Nat.cast_ofNat, Cslib.Probability.PMF.pi_apply]
        simp
      · intro flips hflips
        simp only [Prod.mk.injEq, true_and, ite_eq_right_iff]
        intro heq
        exact absurd (by
          funext j
          have := congrFun heq j
          cases zi <;> cases c j <;> cases flips j <;> simp_all) hflips
    · intro z' hz'
      rw [PMF.map_apply, tsum_eq_zero_iff.2 (fun _ => by simp [Ne.symm hz']), mul_zero]
  rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_prod,
    one_div]
  congr 1
  have hprod : ∏ j : Fin s, (Cslib.Probability.PMF.coin p (xor zi (c j))).toReal =
      ∏ j : Fin s, if xor zi (c j) then (p : ℝ) else 1 - (p : ℝ) :=
    prod_congr rfl fun j _ => by
      cases xor zi (c j) <;> simp [Cslib.Probability.PMF.coin_apply_toReal]
  rw [hprod, prod_ite, prod_const, prod_const]
  cases zi <;> simp [bitWeight, card_false_eq_sub_bitWeight]

/-- Auxiliary `n`-coordinate binomial-flip distribution of `(z, U)`. -/
private noncomputable def flipJointDist (n s : ℕ) (p : unitInterval) :
    PMF (BitString n × (Fin s → BitString n)) :=
  (Cslib.Probability.PMF.pi fun _ : Fin n => coordFlipDist s p).map
    fun cols => (fun i => (cols i).1, fun j i => (cols i).2 j)

/-- Exact mass of `(z, U)` under `flipJointDist` depends only on `ham(U j, z)`. -/
private theorem flipJointDist_apply_toReal (n s : ℕ) (p : unitInterval)
    (z : BitString n) (U : Fin s → BitString n) :
    (flipJointDist n s p (z, U)).toReal =
      ((1 / 2 : ℝ) ^ n) *
        ∏ j : Fin s, ((p : ℝ) ^ hammingDist (U j) z * (1 - (p : ℝ)) ^ (n -
          hammingDist (U j) z)) := by
  classical
  let e : (Fin n → Bool × BitString s) ≃ (BitString n × (Fin s → BitString n)) :=
    { toFun := fun cols => (fun i => (cols i).1, fun j i => (cols i).2 j)
      invFun := fun p i => (p.1 i, fun j => p.2 j i)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hmap : flipJointDist n s p (z, U) =
      ∏ i : Fin n, coordFlipDist s p (z i, fun j => U j i) := by
    rw [flipJointDist, PMF.map_apply, tsum_eq_single (e.symm (z, U))]
    · simp [e, Cslib.Probability.PMF.pi_apply]
    · intro cols hcols
      simp only [ite_eq_right_iff]
      intro heq
      exact absurd (e.injective (heq.symm.trans (e.apply_symm_apply (z, U)).symm)) hcols
  rw [hmap, ENNReal.toReal_prod]
  simp_rw [coordFlipDist_apply]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  -- Swap product over `i : Fin n` and product over `j : Fin s` using `p^{xor}` representation.
  have hcoord (i : Fin n) :
      ((p : ℝ) ^ (if z i then s - bitWeight (fun j => U j i) else bitWeight (fun j => U j i)) *
        (1 - (p : ℝ)) ^ (if z i then bitWeight (fun j => U j i) else s -
          bitWeight (fun j => U j i))) =
      ∏ j : Fin s, if U j i ≠ z i then (p : ℝ) else 1 - (p : ℝ) := by
    rw [prod_ite, prod_const, prod_const]
    cases hz : z i <;> simp [bitWeight, card_false_eq_sub_bitWeight]
  simp_rw [hcoord]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_ite, prod_const, prod_const]
  have h1 : (univ.filter fun i : Fin n => U j i ≠ z i).card = hammingDist (U j) z := rfl
  have h2 : (univ.filter fun i : Fin n => ¬ U j i ≠ z i).card = n - hammingDist (U j) z := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => U j i ≠ z i)
    rw [card_univ, Fintype.card_fin] at h
    unfold hammingDist; omega
  rw [h1, h2]

/-- Probability that all `s` rows of `flipJointDist` lie in `Sphere_r(z)` equals
`(C(n, r) p^r (1 - p)^(n - r))^s`. -/
private theorem flipJointDist_sphere_prob (n r s : ℕ) (p : unitInterval) (_hr : r ≤ n) :
    ((flipJointDist n s p).toOuterMeasure {q | q.1 ∈ compatibleCenters r q.2}).toReal =
      ((n.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r)) ^ s := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  simp_rw [flipJointDist_apply_toReal]
  have hinner (z : BitString n) :
      (∑ U : Fin s → BitString n,
        if z ∈ compatibleCenters r U then
          (1 / 2 : ℝ) ^ n * ∏ j : Fin s,
            ((p : ℝ) ^ hammingDist (U j) z * (1 - (p : ℝ)) ^ (n - hammingDist (U j) z))
        else 0) =
      (1 / 2 : ℝ) ^ n * ((n.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r)) ^ s := by
    have hconst : ∀ U : Fin s → BitString n,
        (if z ∈ compatibleCenters r U then
          (1 / 2 : ℝ) ^ n * ∏ j : Fin s,
            ((p : ℝ) ^ hammingDist (U j) z * (1 - (p : ℝ)) ^ (n - hammingDist (U j) z))
        else 0) =
        if z ∈ compatibleCenters r U then
          (1 / 2 : ℝ) ^ n * ((p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r)) ^ s
        else 0 := by
      intro U
      split_ifs with hU
      · congr 1
        rw [mem_compatibleCenters] at hU
        rw [prod_congr rfl fun j _ => by rw [hU j], prod_const, card_univ, Fintype.card_fin]
      · rfl
    simp_rw [hconst, ← sum_filter]
    have hfilt : (univ.filter fun U : Fin s → BitString n => z ∈ compatibleCenters r U) =
        Fintype.piFinset fun _ : Fin s => hammingSphere z r := by
      ext U; simp [mem_compatibleCenters, mem_hammingSphere, Fintype.mem_piFinset]
    rw [hfilt, sum_const, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      card_hammingSphere, nsmul_eq_mul, Nat.cast_pow]
    ring
  simp only [Set.mem_ofPred_eq]
  simp_rw [hinner]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcancel : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rw [← mul_assoc, hcancel, one_mul]

/-- For `p = r / n`, the sphere event under `flipJointDist` has probability at least `(n + 1)^{-s}`
(`sections/Boolean-lower-bound.tex:1044-1053`). -/
private theorem flipJointDist_sphere_prob_ge {n r s : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (((n : ℝ) + 1)⁻¹) ^ s ≤
      ((flipJointDist n s ⟨(r : ℝ) / (n : ℝ), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity)⟩).toOuterMeasure
        {q | q.1 ∈ compatibleCenters r q.2}).toReal := by
  let p : unitInterval := ⟨(r : ℝ) / (n : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity)⟩
  rw [flipJointDist_sphere_prob n r s p hr]
  refine pow_le_pow_left₀ (by positivity) ?_ s
  have hmode : ∀ k ∈ range (n + 1),
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ≤
        (n.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r) := fun k hk =>
    Cslib.choose_mul_pow_le_mode hr
      (by dsimp only [p]; field_simp) p.2.1 p.2.2 (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have hsum := Cslib.sum_choose_mul_pow_eq_one n (p : ℝ)
  have hle : 1 ≤ ((n : ℝ) + 1) * ((n.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r)) := by
    calc (1 : ℝ) = ∑ k ∈ range (n + 1),
            (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := hsum.symm
      _ ≤ ∑ _k ∈ range (n + 1),
            (n.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r) := sum_le_sum hmode
      _ = ((n : ℝ) + 1) * ((n.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r)) := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [inv_le_iff_one_le_mul₀' hpos]
  exact hle

/-- Lipschitz bound on Bernoulli monomials: `|a^k (1-a)^{s-k} - b^k (1-b)^{s-k}| ≤ s * |a - b|`
for `a, b ∈ [0, 1]`. -/
private theorem abs_bernoulli_monomial_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (k m : ℕ) :
    |a ^ k * (1 - a) ^ m - b ^ k * (1 - b) ^ m| ≤ ((k + m : ℕ) : ℝ) * |a - b| := by
  have hpow : ∀ (x y : ℝ) (j : ℕ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |x ^ j - y ^ j| ≤ (j : ℝ) * |x - y| := by
    intro x y j hx0 hx1 hy0 hy1
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep : x ^ (j + 1) - y ^ (j + 1) = (x - y) * x ^ j + y * (x ^ j - y ^ j) := by ring
        rw [hstep]
        have hxpow : 0 ≤ x ^ j ∧ x ^ j ≤ 1 := ⟨pow_nonneg hx0 _, pow_le_one₀ hx0 hx1⟩
        calc |(x - y) * x ^ j + y * (x ^ j - y ^ j)|
            ≤ |(x - y) * x ^ j| + |y * (x ^ j - y ^ j)| := abs_add_le _ _
          _ = |x - y| * x ^ j + y * |x ^ j - y ^ j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hxpow.1, abs_of_nonneg hy0]
          _ ≤ |x - y| * 1 + 1 * ((j : ℝ) * |x - y|) := by
              gcongr; exact hxpow.2
          _ = ((j + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring
  have h1 := hpow a b k ha0 ha1 hb0 hb1
  have h2 := hpow (1 - a) (1 - b) m (by linarith) (by linarith) (by linarith) (by linarith)
  have hsub : |(1 - a) - (1 - b)| = |a - b| := by
    rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
  rw [hsub] at h2
  have hsplit : a ^ k * (1 - a) ^ m - b ^ k * (1 - b) ^ m =
      (a ^ k - b ^ k) * (1 - a) ^ m + b ^ k * ((1 - a) ^ m - (1 - b) ^ m) := by ring
  rw [hsplit]
  have h1a : 0 ≤ (1 - a) ^ m ∧ (1 - a) ^ m ≤ 1 :=
    ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  have hbk : 0 ≤ b ^ k ∧ b ^ k ≤ 1 := ⟨pow_nonneg hb0 _, pow_le_one₀ hb0 hb1⟩
  calc |(a ^ k - b ^ k) * (1 - a) ^ m + b ^ k * ((1 - a) ^ m - (1 - b) ^ m)|
      ≤ |(a ^ k - b ^ k) * (1 - a) ^ m| + |b ^ k * ((1 - a) ^ m - (1 - b) ^ m)| := abs_add_le _ _
    _ = |a ^ k - b ^ k| * (1 - a) ^ m + b ^ k * |(1 - a) ^ m - (1 - b) ^ m| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1a.1, abs_of_nonneg hbk.1]
    _ ≤ ((k : ℝ) * |a - b|) * 1 + 1 * ((m : ℝ) * |a - b|) := by
        gcongr
        · exact h1a.2
        · exact hbk.2
    _ = ((k + m : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- High-probability goodness of `(z, U)` under `jointSphereDist`
(`sections/Boolean-lower-bound.tex:1015-1017`):
`Pr_{z, U}[¬ good(z, U)] ≤ exp(-2 * n^{0.01})` eventually. -/
theorem prob_not_isGoodPair_le :
    ∀ᶠ n : ℕ in atTop,
      ∀ hr : radiusParam n ≤ n,
        ((jointSphereDist n (radiusParam n) (sampleParam n) hr).toOuterMeasure
          {q | ¬ IsGoodPair (deltaParam n) q.1 q.2}).toReal ≤
          Real.exp (-2 * (n : ℝ) ^ (0.01 : ℝ)) := by
  classical
  -- Ensure `(sampleParam n : ℝ) ≤ (1/2) * n^{0.51}` eventually.
  have hs_small : ∀ᶠ n : ℕ in atTop, (sampleParam n : ℝ) ≤ (n : ℝ) ^ (0.51 : ℝ) / 2 := by
    have hlog := (tendsto_logb_two_div_rpow_zero (a := (0.51 : ℝ)) (by norm_num)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 16] with n hlt hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_ge : 4 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      rw [this]; exact_mod_cast hn
    have hll : 2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [this]; exact hlog_ge
    have hs := sampleParam_le_exact (n := n) (by omega)
    have h1 : (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
        Real.logb 2 (n : ℝ) := by
      have : (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
          0.05 * Real.logb 2 (n : ℝ) / 2 := by gcongr
      linarith
    have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).1 hlt
    linarith
  filter_upwards [eventually_radiusParam_bounds, eventually_easy1_tail_le, hs_small,
    eventually_ge_atTop 4] with n hrb htail hs_sm hn hr
  set r := radiusParam n
  set s := sampleParam n
  set δ := deltaParam n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : unitInterval := ⟨(r : ℝ) / (n : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity)⟩
  -- Step 1: Conditioning inequality `Pr_joint[¬ good] ≤ Pr_flip[¬ good] / Pr_flip[sphere]`.
  have hcond_le :
      ((jointSphereDist n r s hr).toOuterMeasure {q | ¬ IsGoodPair δ q.1 q.2}).toReal ≤
        ((flipJointDist n s p).toOuterMeasure {q | ¬ IsGoodPair δ q.1 q.2}).toReal /
        ((flipJointDist n s p).toOuterMeasure {q | q.1 ∈ compatibleCenters r q.2}).toReal := by
    have hden_pos : 0 < ((flipJointDist n s p).toOuterMeasure
        {q | q.1 ∈ compatibleCenters r q.2}).toReal :=
      lt_of_lt_of_le (by positivity) (flipJointDist_sphere_prob_ge (by omega) hr)
    rw [le_div_iff₀ hden_pos, flipJointDist_sphere_prob n r s p hr]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hscale : ∀ q : BitString n × (Fin s → BitString n),
        q.1 ∈ compatibleCenters r q.2 →
        (flipJointDist n s p q).toReal =
          (jointSphereDist n r s hr q).toReal *
            (((n.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (n - r)) ^ s) := by
      rintro ⟨z, U⟩ hz
      simp only [flipJointDist_apply_toReal, jointSphereDist_apply, hz, ↓reduceIte]
      rw [mem_compatibleCenters] at hz
      rw [prod_congr rfl fun j _ => by rw [hz j], prod_const, card_univ, Fintype.card_fin]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
      have hcr : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      simp only [one_div, inv_pow, mul_pow]
      field_simp [hcr, h2n]
    rw [sum_mul]
    refine sum_le_sum fun q _ => ?_
    split_ifs with hq
    · by_cases hsphere : q.1 ∈ compatibleCenters r q.2
      · rw [hscale q hsphere]
      · have h0 : (jointSphereDist n r s hr q).toReal = 0 := by
          rcases q with ⟨z, U⟩; simp [jointSphereDist_apply, hsphere]
        rw [h0, zero_mul]; exact ENNReal.toReal_nonneg
    · simp
  -- Step 2: Bound `Pr_flip[¬ good]` by Hoeffding + union bound over `(c, b)`.
  have hhoeff_single : ∀ (c : BitString s) (b : Bool),
      ((flipJointDist n s p).toOuterMeasure
        {q | (n : ℝ) ^ (0.51 : ℝ) < |((#{i ∈ colSet q.2 c | q.1 i = b} : ℕ) : ℝ) -
          (n : ℝ) / 2 * (δ ^ (if b then s - bitWeight c else bitWeight c) *
            (1 - δ) ^ (if b then bitWeight c else s - bitWeight c))|}).toReal ≤
        2 * Real.exp (-((n : ℝ) ^ (0.02 : ℝ)) / 2) := by
    intro c b
    let score : Fin n → Bool × BitString s → ℝ :=
      fun _ col => if col.1 = b ∧ col.2 = c then 1 else 0
    have hscore_bound : ∀ i a, a ∈ (coordFlipDist s p).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ a _; simp only [score]; split_ifs <;> norm_num
    have hmean_one : ∑ a : Bool × BitString s,
        (coordFlipDist s p a).toReal * score ⟨0, by omega⟩ a =
        (1 / 2 : ℝ) * ((p : ℝ) ^ (if b then s - bitWeight c else bitWeight c) *
          (1 - (p : ℝ)) ^ (if b then bitWeight c else s - bitWeight c)) := by
      rw [Fintype.sum_prod_type, sum_eq_single b]
      · rw [sum_eq_single c]
        · simp [score, coordFlipDist_apply]
        · intro c' _ hc'; simp [score, hc']
        · intro h; exact absurd (mem_univ c) h
      · intro b' _ hb'; exact sum_eq_zero fun c' _ => by simp [score, hb']
      · intro h; exact absurd (mem_univ b) h
    have hmean : ∑ i : Fin n, ∑ a : Bool × BitString s, (coordFlipDist s p a).toReal * score i a =
        (n : ℝ) / 2 * ((p : ℝ) ^ (if b then s - bitWeight c else bitWeight c) *
          (1 - (p : ℝ)) ^ (if b then bitWeight c else s - bitWeight c)) := by
      have : ∀ i : Fin n, ∑ a, (coordFlipDist s p a).toReal * score i a =
          (1 / 2 : ℝ) * ((p : ℝ) ^ (if b then s - bitWeight c else bitWeight c) *
            (1 - (p : ℝ)) ^ (if b then bitWeight c else s - bitWeight c)) := fun _ => hmean_one
      simp_rw [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hshift : |(n : ℝ) / 2 * ((p : ℝ) ^ (if b then s - bitWeight c else bitWeight c) *
        (1 - (p : ℝ)) ^ (if b then bitWeight c else s - bitWeight c)) -
        (n : ℝ) / 2 * (δ ^ (if b then s - bitWeight c else bitWeight c) *
          (1 - δ) ^ (if b then bitWeight c else s - bitWeight c))| ≤ (s : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have hδ1 : δ ≤ 1 := by
        have hlog : 2 ≤ Real.logb 2 (n : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
          have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
          rw [this]; exact_mod_cast hn
        rw [show δ = 1 / (Real.logb 2 (n : ℝ)) ^ 2 from deltaParam_eq_inv_logb_sq n,
          div_le_one (by positivity)]
        nlinarith
      have hlip := abs_bernoulli_monomial_sub_le p.2.1 p.2.2 (deltaParam_pos (by omega)).le hδ1
        (if b then s - bitWeight c else bitWeight c) (if b then bitWeight c else s - bitWeight c)
      have hcard_s : ((if b then s - bitWeight c else bitWeight c) +
          (if b then bitWeight c else s - bitWeight c)) = s := by
        have := bitWeight_le c; cases b <;> simp <;> omega
      rw [hcard_s] at hlip
      have hdp : |(p : ℝ) - δ| ≤ 2 / (n : ℝ) := by
        have h1 : (p : ℝ) ≤ δ := by
          dsimp only [p]
          rw [div_le_iff₀ hn_pos]; exact radiusParam_le_deltaParam_mul n
        have h2 : δ - 2 / (n : ℝ) < (p : ℝ) := by
          dsimp only [p]
          rw [lt_div_iff₀ hn_pos]
          have hlt := deltaParam_mul_sub_two_lt_radiusParam (by omega : 2 ≤ n)
          have : (δ - 2 / (n : ℝ)) * (n : ℝ) = δ * (n : ℝ) - 2 := by field_simp
          linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      calc (n : ℝ) / 2 * |(p : ℝ) ^ _ * (1 - (p : ℝ)) ^ _ - δ ^ _ * (1 - δ) ^ _|
          ≤ (n : ℝ) / 2 * ((s : ℝ) * (2 / (n : ℝ))) := by
            gcongr; exact hlip.trans (by gcongr)
        _ = (s : ℝ) := by field_simp
    have hH := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
      (fun _ : Fin n => coordFlipDist s p) score (bound := 1) (ε := (n : ℝ) ^ (0.51 : ℝ) / 2)
      zero_le_one hscore_bound (by positivity)
    rw [hmean, Fintype.card_fin, one_pow, mul_one] at hH
    have hexp : -2 * ((n : ℝ) ^ (0.51 : ℝ) / 2) ^ 2 / (n : ℝ) = -((n : ℝ) ^ (0.02 : ℝ)) / 2 := by
      have hsq : ((n : ℝ) ^ (0.51 : ℝ)) ^ 2 = (n : ℝ) ^ (1.02 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hdiv : (n : ℝ) ^ (1.02 : ℝ) / (n : ℝ) = (n : ℝ) ^ (0.02 : ℝ) := by
        rw [show (n : ℝ) ^ (1.02 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1.02 : ℝ) / (n : ℝ) ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_sub hn_pos]
        norm_num
      calc -2 * ((n : ℝ) ^ (0.51 : ℝ) / 2) ^ 2 / (n : ℝ)
          = -(((n : ℝ) ^ (0.51 : ℝ)) ^ 2 / (n : ℝ)) / 2 := by ring
        _ = -((n : ℝ) ^ (0.02 : ℝ)) / 2 := by rw [hsq, hdiv]
    rw [hexp] at hH
    -- Pull back the event along `flipJointDist`.
    have hpull : ((flipJointDist n s p).toOuterMeasure
        {q | (n : ℝ) ^ (0.51 : ℝ) < |((#{i ∈ colSet q.2 c | q.1 i = b} : ℕ) : ℝ) -
          (n : ℝ) / 2 * (δ ^ (if b then s - bitWeight c else bitWeight c) *
            (1 - δ) ^ (if b then bitWeight c else s - bitWeight c))|}).toReal ≤
        ((Cslib.Probability.PMF.pi fun _ : Fin n => coordFlipDist s p).toOuterMeasure
          {cols | (n : ℝ) ^ (0.51 : ℝ) / 2 ≤ |∑ i : Fin n, score i (cols i) -
            (n : ℝ) / 2 * ((p : ℝ) ^ (if b then s - bitWeight c else bitWeight c) *
              (1 - (p : ℝ)) ^ (if b then bitWeight c else s - bitWeight c))|}).toReal := by
      rw [flipJointDist, PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun cols hcols => ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hcols ⊢
      have hsum_eq : ∑ i : Fin n, score i (cols i) =
          ((#{i ∈ colSet (fun j i => (cols i).2 j) c | (cols i).1 = b} : ℕ) : ℝ) := by
        simp only [score, colSet, filter_filter, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun i _ => by simp [and_comm]
      rw [hsum_eq]
      have htri := abs_sub_le
        (((#{i ∈ colSet (fun j i => (cols i).2 j) c | (cols i).1 = b} : ℕ) : ℝ))
        ((n : ℝ) / 2 * ((p : ℝ) ^ (if b then s - bitWeight c else bitWeight c) *
          (1 - (p : ℝ)) ^ (if b then bitWeight c else s - bitWeight c)))
        ((n : ℝ) / 2 * (δ ^ (if b then s - bitWeight c else bitWeight c) *
          (1 - δ) ^ (if b then bitWeight c else s - bitWeight c)))
      linarith
    exact hpull.trans hH
  have hflip_bad : ((flipJointDist n s p).toOuterMeasure {q | ¬ IsGoodPair δ q.1 q.2}).toReal ≤
      4 * (2 : ℝ) ^ s * Real.exp (-((n : ℝ) ^ (0.02 : ℝ)) / 2) := by
    let badC (c : BitString s) (b : Bool) : Set (BitString n × (Fin s → BitString n)) :=
      {q | (n : ℝ) ^ (0.51 : ℝ) < |((#{i ∈ colSet q.2 c | q.1 i = b} : ℕ) : ℝ) -
        (n : ℝ) / 2 * (δ ^ (if b then s - bitWeight c else bitWeight c) *
          (1 - δ) ^ (if b then bitWeight c else s - bitWeight c))|}
    have hsub : {q : BitString n × (Fin s → BitString n) | ¬ IsGoodPair δ q.1 q.2} ⊆
        ⋃ p' ∈ (univ : Finset (BitString s × Bool)), badC p'.1 p'.2 := by
      intro q hq
      simp only [Set.mem_ofPred_eq, IsGoodPair, IsGoodTriple, not_forall, not_and, not_le] at hq
      rcases hq with ⟨c, hc⟩
      simp only [Set.mem_iUnion, mem_univ, badC, Set.mem_ofPred_eq]
      by_cases h0 : (n : ℝ) ^ (0.51 : ℝ) < |((#{i ∈ colSet q.2 c | q.1 i = false} : ℕ) : ℝ) -
          (n : ℝ) / 2 * (δ ^ bitWeight c * (1 - δ) ^ (s - bitWeight c))|
      · exact ⟨(c, false), by simpa using h0⟩
      · exact ⟨(c, true), by simpa using hc (not_lt.1 h0)⟩
    have henn := (MeasureTheory.measure_mono hsub).trans
      (MeasureTheory.measure_biUnion_finset_le (μ := (flipJointDist n s p).toOuterMeasure) _ _)
    have hr_le := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ =>
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) henn
    rw [ENNReal.toReal_sum (fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hr_le
    refine hr_le.trans ?_
    calc ∑ p' : BitString s × Bool, ((flipJointDist n s p).toOuterMeasure (badC p'.1 p'.2)).toReal
        ≤ ∑ _p' : BitString s × Bool, 2 * Real.exp (-((n : ℝ) ^ (0.02 : ℝ)) / 2) :=
          sum_le_sum fun p' _ => hhoeff_single p'.1 p'.2
      _ = 4 * (2 : ℝ) ^ s * Real.exp (-((n : ℝ) ^ (0.02 : ℝ)) / 2) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  -- Step 3: Combine with `flipJointDist_sphere_prob_ge` and `eventually_easy1_tail_le`.
  have hden := flipJointDist_sphere_prob_ge (r := r) (s := s) (by omega) hr
  have hden_pos : 0 < (((n : ℝ) + 1)⁻¹) ^ s := by positivity
  calc ((jointSphereDist n r s hr).toOuterMeasure {q | ¬ IsGoodPair δ q.1 q.2}).toReal
      ≤ ((flipJointDist n s p).toOuterMeasure {q | ¬ IsGoodPair δ q.1 q.2}).toReal /
        ((flipJointDist n s p).toOuterMeasure {q | q.1 ∈ compatibleCenters r q.2}).toReal :=
          hcond_le
    _ ≤ (4 * (2 : ℝ) ^ s * Real.exp (-((n : ℝ) ^ (0.02 : ℝ)) / 2)) / ((((n : ℝ) + 1)⁻¹) ^ s) := by
        gcongr
    _ = 4 * (2 : ℝ) ^ s * ((n : ℝ) + 1) ^ s * Real.exp (-((n : ℝ) ^ (0.02 : ℝ)) / 2) := by
        rw [inv_pow, div_inv_eq_mul]; ring
    _ ≤ Real.exp (-2 * (n : ℝ) ^ (0.01 : ℝ)) := htail

/-- **Lemma 11 (`lemma:easy1`)**: with probability at least `1 - typicalThreshold n`
(`= 1 - n^{-ω(1)}`), a sample tuple `U` drawn from the marginal of `jointSphereDist` is typical
(`sections/Boolean-lower-bound.tex:1005-1009`). -/
theorem prob_not_isTypical_le :
    ∀ᶠ n : ℕ in atTop,
      ∀ hr : radiusParam n ≤ n,
        (((jointSphereDist n (radiusParam n) (sampleParam n) hr).map Prod.snd).toOuterMeasure
          {U | ¬ IsTypical (radiusParam n) (sampleParam n) hr (deltaParam n) U}).toReal ≤
          typicalThreshold n := by
  classical
  filter_upwards [prob_not_isGoodPair_le] with n hgood hr
  set r := radiusParam n
  set s := sampleParam n
  set δ := deltaParam n
  set J := jointSphereDist n r s hr
  set MU := J.map Prod.snd
  -- Markov's inequality on `f(U) = Pr_{Z_U}[¬ good(z, U)]`: `E_U[f(U)] = Pr_{z, U}[¬ good(z, U)]`.
  have havg : ∑ U : Fin s → BitString n, (MU U).toReal *
      ((posteriorCenterDist n r s hr U).toOuterMeasure {z | ¬ IsGoodPair δ z U}).toReal =
      (J.toOuterMeasure {q | ¬ IsGoodPair δ q.1 q.2}).toReal := by
    have hmass (U : Fin s → BitString n) (z : BitString n) :
        (MU U).toReal * (posteriorCenterDist n r s hr U z).toReal = (J (z, U)).toReal :=
      marginal_mul_posteriorCenterDist_toReal hr U z
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun U _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp [hmass]
  -- Every `U ∈ MU.support` has `(compatibleCenters r U).Nonempty`, so `¬ IsTypical` means `f(U) >
  -- η`.
  have hmarkov : (MU.toOuterMeasure {U | ¬ IsTypical r s hr δ U}).toReal * typicalThreshold n ≤
      (J.toOuterMeasure {q | ¬ IsGoodPair δ q.1 q.2}).toReal := by
    rw [← havg, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, sum_mul]
    refine sum_le_sum fun U _ => ?_
    by_cases hU : U ∈ MU.support
    · have hne : (compatibleCenters r U).Nonempty := (mem_support_jointSphereDist_snd hr U).1 hU
      by_cases htyp : IsTypical r s hr δ U
      · simp only [Set.mem_ofPred_eq, htyp, not_true_eq_false, ↓reduceIte, zero_mul]
        positivity
      · have hgt : typicalThreshold n <
            ((posteriorCenterDist n r s hr U).toOuterMeasure {z | ¬ IsGoodPair δ z U}).toReal := by
          simp only [IsTypical, hne, true_and, not_le] at htyp; exact htyp
        simp only [Set.mem_ofPred_eq, htyp, not_false_eq_true, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
    · have h0 : (MU U).toReal = 0 := by
        rw [(MU.apply_eq_zero_iff U).2 hU, ENNReal.toReal_zero]
      simp [h0]
  have hη_pos : 0 < typicalThreshold n := Real.exp_pos _
  have hbound : (MU.toOuterMeasure {U | ¬ IsTypical r s hr δ U}).toReal * typicalThreshold n ≤
      typicalThreshold n * typicalThreshold n := by
    refine hmarkov.trans ((hgood hr).trans_eq ?_)
    unfold typicalThreshold
    rw [← Real.exp_add]; congr 1; ring
  exact le_of_mul_le_mul_right hbound hη_pos

/-- Superpolynomial form of Lemma 11 (`lemma:easy1`): for every `C : ℝ`,
`Pr_U[¬ IsTypical U] ≤ n^{-C}` eventually. -/
theorem prob_not_isTypical_superpoly (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ hr : radiusParam n ≤ n,
        (((jointSphereDist n (radiusParam n) (sampleParam n) hr).map Prod.snd).toOuterMeasure
          {U | ¬ IsTypical (radiusParam n) (sampleParam n) hr (deltaParam n) U}).toReal ≤
          (n : ℝ) ^ (-C) := by
  filter_upwards [prob_not_isTypical_le, typicalThreshold_superpoly C] with n hn hsup hr
  exact (hn hr).trans hsup

end Papers.arxiv_2511_06171
