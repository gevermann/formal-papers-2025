module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Francesco Pio Monaco,
   Francesco Silvestri, "MOMENTI: Scalable Motif Mining in Multidimensional Time Series",
   arXiv:2502.14446, https://arxiv.org/abs/2502.14446, DOI:
   https://doi.org/10.14778/3748191.3748208. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14446.Defs
public import Papers.arxiv_2502_14446.Algorithm
public import Papers.arxiv_2502_14446.TensoringFormulas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensoring Probability Analysis and Lemma 6.1 (Section 6.1)

This module formalizes the tensored hash-table probability space, interleaved prefix collisions,
exact `D = d = 1` inclusion-exclusion miss probability, and the sharp repaired Lemma 6.1
(`lemma:stop-tensoring`, `main.tex:941-952`) for Ceccarello, Monaco, and Silvestri, *MOMENTI:
Scalable Motif Mining in Multidimensional Time Series* (`arXiv:2502.14446`).

## Main definitions

* `Papers.arxiv_2502_14446.HalfSeeds`, `Papers.arxiv_2502_14446.TensorSeeds`,
  `Papers.arxiv_2502_14446.halfMeasure`, `Papers.arxiv_2502_14446.tensorMeasure`: product
  probability space of independent left and right half-hash tables (`m = √L`, `KHalf = K / 2`).
* `Papers.arxiv_2502_14446.tensorDimPrefixCollides`,
  `Papers.arxiv_2502_14446.tensorCollisionWeight`,
  `Papers.arxiv_2502_14446.tensorMissedUpTo`: interleaved tensored hash collisions and miss
  events across `m^2` dependent repetitions `(l, r) = (rep / m, rep % m)`.

## Main results

* `Papers.arxiv_2502_14446.prob_tensorMissedUpTo_dim_one`: exact closed-form miss probability
  under tensoring for `D = d = 1` (all `1 ≤ i ≤ 2 * KHalf`, `j ≤ m * m`).
* `Papers.arxiv_2502_14446.lemma_stop_tensoring_repaired`: sharp repaired Lemma 6.1 holding
  for all `1 ≤ d ≤ D`, `1 ≤ m`, `1 ≤ i ≤ 2 * KHalf`, `j ≤ m * m`.
-/

public section

namespace Papers.arxiv_2502_14446

open MeasureTheory ProbabilityTheory Cslib.Probability
open scoped ENNReal

/-! ### Tensored Hash Space, Interleaving, and Miss Events -/

/-- One half-table of `m = √L` independent hash repetitions of length `KHalf = K / 2` across `D`
dimensions (`main.tex:924-925`). -/
abbrev HalfSeeds (w D KHalf m : ℕ) :=
  Fin m → SingleRepSeeds w D KHalf

/-- Joint seed space `H_l × H_r` for tensored LSH (`main.tex:925`). -/
abbrev TensorSeeds (w D KHalf m : ℕ) :=
  HalfSeeds w D KHalf m × HalfSeeds w D KHalf m

/-- Independent product probability measure on one half-table of `m` repetitions. -/
noncomputable def halfMeasure (w : ℕ) (r : ℝ) (D KHalf m : ℕ) :
    Measure (HalfSeeds w D KHalf m) :=
  Measure.pi fun _ : Fin m => singleRepMeasure w r D KHalf

/-- For `r > 0`, `halfMeasure` is a probability measure. -/
theorem isProbabilityMeasure_halfMeasure (w : ℕ) {r : ℝ} (hr : 0 < r) (D KHalf m : ℕ) :
    IsProbabilityMeasure (halfMeasure w r D KHalf m) := by
  have := isProbabilityMeasure_singleRepMeasure w hr D KHalf
  exact Measure.pi.instIsProbabilityMeasure _

/-- Product probability measure on `H_l × H_r`: left and right half-tables are independent. -/
noncomputable def tensorMeasure (w : ℕ) (r : ℝ) (D KHalf m : ℕ) :
    Measure (TensorSeeds w D KHalf m) :=
  (halfMeasure w r D KHalf m).prod (halfMeasure w r D KHalf m)

/-- For `r > 0`, `tensorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_tensorMeasure (w : ℕ) {r : ℝ} (hr : 0 < r) (D KHalf m : ℕ) :
    IsProbabilityMeasure (tensorMeasure w r D KHalf m) := by
  have := isProbabilityMeasure_halfMeasure w hr D KHalf m
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Interleaved length-`i` prefix collision in a single dimension (`main.tex:935`): the first
`⌈i / 2⌉` coordinates of the left hash and the first `⌊i / 2⌋` coordinates of the right hash all
agree. -/
def tensorDimPrefixCollides {w KHalf : ℕ} (r : ℝ)
    (leftSeeds rightSeeds : Fin KHalf → EuclideanSpace ℝ (Fin w) × ℝ)
    (i : ℕ) (hi : i ≤ 2 * KHalf) (x y : EuclideanSpace ℝ (Fin w)) : Prop :=
  dimPrefixCollides r leftSeeds (leftPrefixLen i) (leftPrefixLen_le hi) x y ∧
    dimPrefixCollides r rightSeeds (rightPrefixLen i) (rightPrefixLen_le hi) x y

/-- Prefix nesting for interleaved tensored collisions. -/
theorem tensorDimPrefixCollides_anti {w KHalf : ℕ} {r : ℝ}
    {leftSeeds rightSeeds : Fin KHalf → EuclideanSpace ℝ (Fin w) × ℝ}
    {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ 2 * KHalf) {x y : EuclideanSpace ℝ (Fin w)}
    (h : tensorDimPrefixCollides r leftSeeds rightSeeds i₂ hi₂ x y) :
    tensorDimPrefixCollides r leftSeeds rightSeeds i₁ (h12.trans hi₂) x y :=
  ⟨dimPrefixCollides_anti (Nat.div_le_div_right (by omega)) (leftPrefixLen_le hi₂) h.1,
   dimPrefixCollides_anti (Nat.div_le_div_right h12) (rightPrefixLen_le hi₂) h.2⟩

/-- Left half-table index `l = rep / m` of tensored repetition `rep : Fin (m * m)`. -/
def tensorLeftIdx {m : ℕ} (rep : Fin (m * m)) : Fin m :=
  ⟨rep.1 / m, Nat.div_lt_of_lt_mul rep.2⟩

/-- Right half-table index `r = rep % m` of tensored repetition `rep : Fin (m * m)`. -/
def tensorRightIdx {m : ℕ} (rep : Fin (m * m)) : Fin m :=
  ⟨rep.1 % m, Nat.mod_lt _ (by
    rcases m with _ | m
    · exact absurd rep.2 (by simp)
    · exact Nat.succ_pos m)⟩

/-- Collision weight `W(a, b)` in tensored repetition `rep = (l, r)` at prefix length `i`. -/
noncomputable def tensorCollisionWeight {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (s : TensorSeeds w D KHalf m) (i : ℕ) (hi : i ≤ 2 * KHalf) (rep : Fin (m * m))
    (a b : Fin (n - w + 1)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin D)).filter fun f =>
    tensorDimPrefixCollides r (s.1 (tensorLeftIdx rep) f) (s.2 (tensorRightIdx rep) f) i hi
      (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))).card

/-- Prefix nesting for `tensorCollisionWeight`. -/
theorem tensorCollisionWeight_anti_prefix {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (r : ℝ) (s : TensorSeeds w D KHalf m)
    {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ 2 * KHalf) (rep : Fin (m * m))
    (a b : Fin (n - w + 1)) :
    tensorCollisionWeight T hw r s i₂ hi₂ rep a b ≤
      tensorCollisionWeight T hw r s i₁ (h12.trans hi₂) rep a b := by
  classical
  refine Finset.card_le_card fun f hf => ?_
  rw [Finset.mem_filter] at hf ⊢
  exact ⟨hf.1, tensorDimPrefixCollides_anti h12 hi₂ hf.2⟩

/-- Measurability of `{s | d ≤ tensorCollisionWeight T hw r s i hi rep a b}`. -/
theorem measurableSet_tensorCollisionWeight_ge {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (r : ℝ) (i : ℕ) (hi : i ≤ 2 * KHalf) (rep : Fin (m * m)) (d : ℕ)
    (a b : Fin (n - w + 1)) :
    MeasurableSet {s : TensorSeeds w D KHalf m |
      d ≤ tensorCollisionWeight T hw r s i hi rep a b} := by
  classical
  have hset : {s : TensorSeeds w D KHalf m | d ≤ tensorCollisionWeight T hw r s i hi rep a b} =
      ⋃ F ∈ dimSubsets D d,
        (⋂ f ∈ F,
          (fun s : TensorSeeds w D KHalf m => s.1 (tensorLeftIdx rep) f) ⁻¹'
            {seeds | dimPrefixCollides r seeds (leftPrefixLen i) (leftPrefixLen_le hi)
              (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))}) ∩
        (⋂ f ∈ F,
          (fun s : TensorSeeds w D KHalf m => s.2 (tensorRightIdx rep) f) ⁻¹'
            {seeds | dimPrefixCollides r seeds (rightPrefixLen i) (rightPrefixLen_le hi)
              (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, mem_dimSubsets_iff, tensorCollisionWeight]
    constructor
    · intro hcard
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hcard
      refine ⟨F, hFcard, fun f hf => ?_, fun f hf => ?_⟩
      · exact (Finset.mem_filter.mp (hFsub hf)).2.1
      · exact (Finset.mem_filter.mp (hFsub hf)).2.2
    · rintro ⟨F, hFcard, hL, hR⟩
      rw [← hFcard]
      exact Finset.card_le_card fun f hf =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, ⟨hL f hf, hR f hf⟩⟩
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun F _ => MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter _ fun f _ => ?_
    have hm : Measurable (fun s : TensorSeeds w D KHalf m => s.1 (tensorLeftIdx rep) f) :=
      (measurable_pi_apply f).comp ((measurable_pi_apply (tensorLeftIdx rep)).comp measurable_fst)
    exact hm (measurableSet_dimPrefixCollides r (leftPrefixLen i) (leftPrefixLen_le hi) _ _)
  · refine Finset.measurableSet_biInter _ fun f _ => ?_
    have hm : Measurable (fun s : TensorSeeds w D KHalf m => s.2 (tensorRightIdx rep) f) :=
      (measurable_pi_apply f).comp
        ((measurable_pi_apply (tensorRightIdx rep)).comp measurable_snd)
    exact hm (measurableSet_dimPrefixCollides r (rightPrefixLen i) (rightPrefixLen_le hi) _ _)

/-- Miss event under tensoring up to iteration `(i, j)` (`K = 2 * KHalf`, `L = m * m`). -/
def tensorMissedUpTo {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ) (d : ℕ)
    (s : TensorSeeds w D KHalf m) (i j : ℕ) (a b : Fin (n - w + 1)) : Prop :=
  ∀ (i' : ℕ) (hi' : i' ≤ 2 * KHalf) (rep : Fin (m * m)), 1 ≤ i' → IterLE i' (rep.1 + 1) i j →
    tensorCollisionWeight T hw r s i' hi' rep a b < d

/-- Monotonicity of `tensorMissedUpTo` along `IterLE`. -/
theorem tensorMissedUpTo_mono_iter {n D w KHalf m : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n}
    {r : ℝ} {d : ℕ} {s : TensorSeeds w D KHalf m} {i₁ j₁ i₂ j₂ : ℕ}
    (hle : IterLE i₁ j₁ i₂ j₂) {a b : Fin (n - w + 1)}
    (h : tensorMissedUpTo T hw r d s i₂ j₂ a b) :
    tensorMissedUpTo T hw r d s i₁ j₁ a b :=
  fun i' hi' rep hi'1 hstep => h i' hi' rep hi'1 (iterLE_trans hstep hle)

/-- Prefix-nesting box characterization of `tensorMissedUpTo`. -/
theorem tensorMissedUpTo_iff_box {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (s : TensorSeeds w D KHalf m) {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ 2 * KHalf)
    (a b : Fin (n - w + 1)) :
    tensorMissedUpTo T hw r d s i j a b ↔
      (∀ rep : Fin (m * m), rep.1 < j → tensorCollisionWeight T hw r s i hiK rep a b < d) ∧
      (∀ (hi_lt : i < 2 * KHalf) (rep : Fin (m * m)), j ≤ rep.1 →
        tensorCollisionWeight T hw r s (i + 1) (by omega) rep a b < d) := by
  constructor
  · intro h
    refine ⟨fun rep hrep => h i hiK rep hi1 (iterLE_iff.mpr (Or.inr ⟨rfl, by omega⟩)),
      fun hi_lt rep _ => h (i + 1) (by omega) rep (by omega) (iterLE_iff.mpr (Or.inl (by omega)))⟩
  · rintro ⟨h1, h2⟩ i' hi' rep hi'1 hstep
    rcases iterLE_iff.mp hstep with hlt | ⟨rfl, hj⟩
    · have hi_lt : i < 2 * KHalf := by omega
      by_cases hrep : rep.1 < j
      · have hanti := tensorCollisionWeight_anti_prefix T hw r s (show i ≤ i' by omega) hi' rep a b
        exact lt_of_le_of_lt hanti (h1 rep hrep)
      · have hanti := tensorCollisionWeight_anti_prefix T hw r s (show i + 1 ≤ i' by omega)
          hi' rep a b
        exact lt_of_le_of_lt hanti (h2 hi_lt rep (by omega))
    · exact h1 rep (by omega)

/-- Measurability of `{s | tensorMissedUpTo T hw r d s i j a b}`. -/
theorem measurableSet_tensorMissedUpTo {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ 2 * KHalf) (a b : Fin (n - w + 1)) :
    MeasurableSet {s : TensorSeeds w D KHalf m | tensorMissedUpTo T hw r d s i j a b} := by
  have hset : {s : TensorSeeds w D KHalf m | tensorMissedUpTo T hw r d s i j a b} =
      (⋂ rep : Fin (m * m), ⋂ (_ : rep.1 < j),
        {s | d ≤ tensorCollisionWeight T hw r s i hiK rep a b}ᶜ) ∩
      (⋂ (hi_lt : i < 2 * KHalf), ⋂ rep : Fin (m * m), ⋂ (_ : j ≤ rep.1),
        {s | d ≤ tensorCollisionWeight T hw r s (i + 1) (by omega) rep a b}ᶜ) := by
    ext s
    simp only [Set.mem_ofPred_eq, tensorMissedUpTo_iff_box T hw r d s hi1 hiK a b,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, not_le]
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun rep => MeasurableSet.iInter fun _ =>
      (measurableSet_tensorCollisionWeight_ge T hw r i hiK rep d a b).compl
  · exact MeasurableSet.iInter fun hi_lt => MeasurableSet.iInter fun rep =>
      MeasurableSet.iInter fun _ =>
        (measurableSet_tensorCollisionWeight_ge T hw r (i + 1) (by omega) rep d a b).compl

/-! ### Exact Inclusion-Exclusion Probability Computation on `tensorMeasure` -/

private theorem halfMeasure_pi_box {w D KHalf m : ℕ} {r : ℝ} (hr : 0 < r)
    (E : Fin m → Set (SingleRepSeeds w D KHalf)) :
    (halfMeasure w r D KHalf m).real {H : HalfSeeds w D KHalf m | ∀ l : Fin m, H l ∈ E l} =
      ∏ l : Fin m, (singleRepMeasure w r D KHalf).real (E l) := by
  have := isProbabilityMeasure_singleRepMeasure w hr D KHalf
  have hset : {H : HalfSeeds w D KHalf m | ∀ l : Fin m, H l ∈ E l} = Set.pi Set.univ E := by
    ext H; simp [Set.mem_pi]
  rw [halfMeasure, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem halfMeasure_split {w D KHalf m : ℕ} {r : ℝ} (hr : 0 < r)
    {q : ℕ} (hq : q ≤ m) (A B : Set (SingleRepSeeds w D KHalf)) :
    (halfMeasure w r D KHalf m).real
        {H : HalfSeeds w D KHalf m | (∀ l : Fin m, l.1 < q → H l ∈ A) ∧
          (∀ l : Fin m, q ≤ l.1 → H l ∈ B)} =
      (singleRepMeasure w r D KHalf).real A ^ q *
        (singleRepMeasure w r D KHalf).real B ^ (m - q) := by
  set E : Fin m → Set (SingleRepSeeds w D KHalf) := fun l => if l.1 < q then A else B
  have hset : {H : HalfSeeds w D KHalf m | (∀ l : Fin m, l.1 < q → H l ∈ A) ∧
      (∀ l : Fin m, q ≤ l.1 → H l ∈ B)} = {H | ∀ l : Fin m, H l ∈ E l} := by
    ext H
    simp only [Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨h1, h2⟩ l
      split_ifs with hl
      · exact h1 l hl
      · exact h2 l (by omega)
    · intro h
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · simpa [hl] using h l
      · have hnot : ¬ l.1 < q := by omega
        simpa [hnot] using h l
  rw [hset, halfMeasure_pi_box hr E]
  have hprod : ∏ l : Fin m, (singleRepMeasure w r D KHalf).real (E l) =
      ∏ l : Fin m, if l.1 < q then (singleRepMeasure w r D KHalf).real A
        else (singleRepMeasure w r D KHalf).real B := by
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [E]; split_ifs <;> rfl
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard_lt : (Finset.univ.filter fun l : Fin m => l.1 < q).card = q := by
    have hbij : (Finset.univ.filter fun l : Fin m => l.1 < q).card =
        (Finset.univ : Finset (Fin q)).card := by
      refine Finset.card_bij (fun l hl => ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (congrArg (Fin.val : Fin q → ℕ) hab))
        (fun k _ => ⟨⟨k.1, lt_of_lt_of_le k.2 hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
          rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : (Finset.univ.filter fun l : Fin m => ¬ l.1 < q).card = m - q := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun l : Fin m => l.1 < q)
    rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [hcard_lt, hcard_ge]

private theorem halfMeasure_forall_lt {w D KHalf m : ℕ} {r : ℝ} (hr : 0 < r)
    {q : ℕ} (hq : q ≤ m) (A : Set (SingleRepSeeds w D KHalf)) :
    (halfMeasure w r D KHalf m).real
        {H : HalfSeeds w D KHalf m | ∀ l : Fin m, l.1 < q → H l ∈ A} =
      (singleRepMeasure w r D KHalf).real A ^ q := by
  have := isProbabilityMeasure_singleRepMeasure w hr D KHalf
  have hset : {H : HalfSeeds w D KHalf m | ∀ l : Fin m, l.1 < q → H l ∈ A} =
      {H | (∀ l : Fin m, l.1 < q → H l ∈ A) ∧ (∀ l : Fin m, q ≤ l.1 → H l ∈ Set.univ)} := by
    ext H; simp
  rw [hset, halfMeasure_split hr hq A Set.univ, probReal_univ, one_pow, mul_one]

private theorem tensorMeasure_prod_real {w D KHalf m : ℕ} {r : ℝ} (hr : 0 < r)
    (A B : Set (HalfSeeds w D KHalf m)) :
    (tensorMeasure w r D KHalf m).real (A ×ˢ B) =
      (halfMeasure w r D KHalf m).real A * (halfMeasure w r D KHalf m).real B := by
  have := isProbabilityMeasure_halfMeasure w hr D KHalf m
  rw [tensorMeasure, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    measureReal_def, measureReal_def]

private theorem measurableSet_half_split {w D KHalf m : ℕ} (t : ℕ)
    {A B : Set (SingleRepSeeds w D KHalf)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {H : HalfSeeds w D KHalf m |
      (∀ l : Fin m, l.1 < t → H l ∈ A) ∧ (∀ l : Fin m, t ≤ l.1 → H l ∈ B)} := by
  have hset : {H : HalfSeeds w D KHalf m |
      (∀ l : Fin m, l.1 < t → H l ∈ A) ∧ (∀ l : Fin m, t ≤ l.1 → H l ∈ B)} =
      (⋂ l : Fin m, ⋂ (_ : l.1 < t), (fun H : HalfSeeds w D KHalf m => H l) ⁻¹' A) ∩
      (⋂ l : Fin m, ⋂ (_ : t ≤ l.1), (fun H : HalfSeeds w D KHalf m => H l) ⁻¹' B) := by
    ext H; simp
  rw [hset]
  exact MeasurableSet.inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => measurable_pi_apply l hA)
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => measurable_pi_apply l hB)

private theorem measurableSet_half_lt {w D KHalf m : ℕ} (t : ℕ)
    {A : Set (SingleRepSeeds w D KHalf)} (hA : MeasurableSet A) :
    MeasurableSet {H : HalfSeeds w D KHalf m | ∀ l : Fin m, l.1 < t → H l ∈ A} := by
  have hset : {H : HalfSeeds w D KHalf m | ∀ l : Fin m, l.1 < t → H l ∈ A} =
      ⋂ l : Fin m, ⋂ (_ : l.1 < t), (fun H : HalfSeeds w D KHalf m => H l) ⁻¹' A := by
    ext H; simp
  rw [hset]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => measurable_pi_apply l hA

private theorem tensor_pair_lt {m j : ℕ} (hm : 1 ≤ m) (l rIdx : Fin m) :
    tensorLeftIdx ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ = l ∧
    tensorRightIdx ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ = rIdx ∧
    (l.1 * m + rIdx.1 < j ↔ l.1 < j / m ∨ (l.1 = j / m ∧ rIdx.1 < j % m)) := by
  have hs_lt : j % m < m := Nat.mod_lt j (by omega)
  have hdm : m * (j / m) + j % m = j := Nat.div_add_mod j m
  refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩
  · dsimp [tensorLeftIdx]
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt rIdx.2, add_zero]
  · dsimp [tensorRightIdx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt rIdx.2]
  · constructor
    · intro hlt
      by_cases h1 : l.1 < j / m
      · exact Or.inl h1
      · right
        have h4 : l.1 = j / m := by
          by_contra hne
          have h5 : j / m + 1 ≤ l.1 := by omega
          nlinarith [hs_lt, hdm]
        exact ⟨h4, by nlinarith [hdm]⟩
    · rintro (hlt | ⟨hlq, hsr⟩)
      · have hmul : (l.1 + 1) * m ≤ (j / m) * m := Nat.mul_le_mul_right m (by omega)
        have hltm : l.1 * m + rIdx.1 < (l.1 + 1) * m := by nlinarith [rIdx.2]
        rw [mul_comm m (j / m)] at hdm
        omega
      · nlinarith [hlq, hsr, hdm]

private theorem tensor_rep_decomp {m : ℕ} (rep : Fin (m * m)) :
    rep.1 = (tensorLeftIdx rep).1 * m + (tensorRightIdx rep).1 := by
  dsimp [tensorLeftIdx, tensorRightIdx]
  have := (Nat.div_add_mod rep.1 m).symm
  linarith

private theorem tensor_miss_setup (w : ℕ) {r : ℝ} (hr : 0 < r) (D KHalf : ℕ) {m j : ℕ}
    (hm : 1 ≤ m) (hj : j ≤ m * m) :
    IsProbabilityMeasure (halfMeasure w r D KHalf m) ∧
      IsProbabilityMeasure (tensorMeasure w r D KHalf m) ∧
      j / m ≤ m ∧ j % m < m ∧ (j / m = m → j % m = 0) := by
  refine ⟨isProbabilityMeasure_halfMeasure w hr D KHalf m,
    isProbabilityMeasure_tensorMeasure w hr D KHalf m,
    by rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega, Nat.mod_lt j (by omega),
    fun hq => ?_⟩
  have hdm := Nat.div_add_mod j m; rw [hq] at hdm; omega

private noncomputable def subsetProb {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (F : Finset (Fin D)) (a b : Fin (n - w + 1)) (k : ℕ) : ℝ :=
  ∏ f ∈ F, drpCollisionProb r (subseqDimDist T w hw a b f) ^ k

private def subsetCol {n D w KHalf : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (F : Finset (Fin D)) (a b : Fin (n - w + 1)) (k : ℕ) (hk : k ≤ KHalf) :
    Set (SingleRepSeeds w D KHalf) :=
  {rep | ∀ f ∈ F, dimPrefixCollides r (rep f) k hk
    (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))}

private theorem measurableSet_subsetCol {n D w KHalf : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (F : Finset (Fin D)) (a b : Fin (n - w + 1)) (k : ℕ) (hk : k ≤ KHalf) :
    MeasurableSet (subsetCol (KHalf := KHalf) T hw r F a b k hk) := by
  have hset : subsetCol (KHalf := KHalf) T hw r F a b k hk =
      ⋂ f ∈ F, (fun rep : SingleRepSeeds w D KHalf => rep f) ⁻¹'
        {seeds | dimPrefixCollides r seeds k hk
          (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))} := by
    ext rep; simp [subsetCol]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun f _ =>
    measurable_pi_apply f (measurableSet_dimPrefixCollides r k hk _ _)

private theorem prob_compl_subsetCol {n D w KHalf : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (F : Finset (Fin D)) (a b : Fin (n - w + 1)) (k : ℕ) (hk : k ≤ KHalf) :
    (singleRepMeasure w r D KHalf).real (subsetCol (KHalf := KHalf) T hw r F a b k hk)ᶜ =
      1 - subsetProb T hw r F a b k := by
  have := isProbabilityMeasure_singleRepMeasure w hr D KHalf
  rw [probReal_compl_eq_one_sub (measurableSet_subsetCol T hw r F a b k hk)]
  congr 1; exact prob_singleRep_forall_mem T hw hr k hk a b F

private theorem prob_tensorSubsetMiss_top {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) {r : ℝ} (hr : 0 < r) (F : Finset (Fin D)) {i j : ℕ} (hm : 1 ≤ m)
    (hi_eq : i = 2 * KHalf) (hj : j ≤ m * m) (a b : Fin (n - w + 1)) :
    (tensorMeasure w r D KHalf m).real
      {s | ∀ rep : Fin (m * m), rep.1 < j →
        ¬ (s.1 (tensorLeftIdx rep) ∈
              subsetCol (KHalf :=
                KHalf) T hw r F a b (leftPrefixLen i) (leftPrefixLen_le hi_eq.le) ∧
           s.2 (tensorRightIdx rep) ∈
              subsetCol (KHalf := KHalf) T hw r F a b (rightPrefixLen i)
                (rightPrefixLen_le hi_eq.le))} =
      tensorSingleLevelFormula (1 - subsetProb T hw r F a b (leftPrefixLen i))
        (1 - subsetProb T hw r F a b (rightPrefixLen i)) m (j / m) (j % m) := by
  obtain ⟨_, _, hqm, hs_lt, hs_or⟩ := tensor_miss_setup w hr D KHalf hm hj
  set q := j / m; set s := j % m; set col := subsetCol (KHalf := KHalf) T hw r F a b
  set NA : Set (SingleRepSeeds w D KHalf) := (col (leftPrefixLen i) (leftPrefixLen_le hi_eq.le))ᶜ
  set NB : Set (SingleRepSeeds w D KHalf) := (col (rightPrefixLen i) (rightPrefixLen_le hi_eq.le))ᶜ
  have hNA : MeasurableSet NA := (measurableSet_subsetCol T hw r F a b _ _).compl
  have hNB : MeasurableSet NB := (measurableSet_subsetCol T hw r F a b _ _).compl
  set R_all : Set (HalfSeeds w D KHalf m) := {R | ∀ rIdx : Fin m, rIdx.1 < m → R rIdx ∈ NB}
  set R_first : Set (HalfSeeds w D KHalf m) := {R | ∀ rIdx : Fin m, rIdx.1 < s → R rIdx ∈ NB}
  set L_lt : Set (HalfSeeds w D KHalf m) := {L | ∀ l : Fin m, l.1 < q → L l ∈ NA}
  set L_le : Set (HalfSeeds w D KHalf m) :=
    {L | ∀ l : Fin m, l.1 < min (q + 1) m → L l ∈ NA}
  have hRsub : R_all ⊆ R_first := fun R hR rIdx _ => hR rIdx rIdx.2
  have hR_all_m : MeasurableSet R_all := measurableSet_half_lt m hNB
  have hR_first_m : MeasurableSet R_first := measurableSet_half_lt s hNB
  have hL_lt_m : MeasurableSet L_lt := measurableSet_half_lt q hNA
  have hL_le_m : MeasurableSet L_le := measurableSet_half_lt (min (q + 1) m) hNA
  have hE_eq : {st : TensorSeeds w D KHalf m | ∀ rep : Fin (m * m), rep.1 < j →
        ¬ (st.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen i) (leftPrefixLen_le hi_eq.le) ∧
           st.2 (tensorRightIdx rep) ∈ col (rightPrefixLen i) (rightPrefixLen_le hi_eq.le))} =
      (Set.univ ×ˢ R_all) ∪ (L_lt ×ˢ (R_first \ R_all)) ∪ (L_le ×ˢ R_firstᶜ) := by
    ext ⟨L, R⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_sdiff, Set.mem_compl_iff]
    constructor
    · intro hmiss
      by_cases hRa : R ∈ R_all
      · exact Or.inl (Or.inl hRa)
      · by_cases hRf : R ∈ R_first
        · refine Or.inl (Or.inr ⟨fun l hl => ?_, hRf, hRa⟩)
          simp only [R_all, Set.mem_ofPred_eq, not_forall] at hRa
          obtain ⟨rIdx, _, hrNot⟩ := hRa
          have hp := tensor_pair_lt (j := j) hm l rIdx
          have h0 := hmiss ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ (hp.2.2.mpr (Or.inl hl))
          rw [hp.1, hp.2.1] at h0
          simp only [NA, NB, Set.mem_compl_iff, not_not] at hrNot ⊢
          exact fun hL => h0 ⟨hL, hrNot⟩
        · refine Or.inr ⟨fun l hl => ?_, hRf⟩
          simp only [R_first, Set.mem_ofPred_eq, not_forall] at hRf
          obtain ⟨rIdx, hrS, hrNot⟩ := hRf
          have hp := tensor_pair_lt (j := j) hm l rIdx
          have hlt : l.1 * m + rIdx.1 < j := hp.2.2.mpr (by
            rcases lt_or_eq_of_le (show l.1 ≤ q by omega) with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ⟨h1, hrS⟩)
          have h0 := hmiss ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ hlt
          rw [hp.1, hp.2.1] at h0
          simp only [NA, NB, Set.mem_compl_iff, not_not] at hrNot ⊢
          exact fun hL => h0 ⟨hL, hrNot⟩
    · rintro ((hRa | ⟨hL, hRf, _⟩) | ⟨hL, _⟩) rep hrep ⟨h1, h2⟩
      · exact hRa (tensorRightIdx rep) (tensorRightIdx rep).2 h2
      · have hlt := (tensor_pair_lt (j := j) hm (tensorLeftIdx rep) (tensorRightIdx rep)).2.2.mp
          (by rw [← tensor_rep_decomp rep]; exact hrep)
        rcases hlt with hlq | ⟨_, hrs⟩
        · exact hL (tensorLeftIdx rep) hlq h1
        · exact hRf (tensorRightIdx rep) hrs h2
      · have hlt := (tensor_pair_lt (j := j) hm (tensorLeftIdx rep) (tensorRightIdx rep)).2.2.mp
          (by rw [← tensor_rep_decomp rep]; exact hrep)
        rcases hlt with hlq | ⟨hlq, hrs⟩
        · exact hL (tensorLeftIdx rep) (by omega) h1
        · have hq_lt : q < m := lt_of_le_of_ne hqm (fun h => by have := hs_or h; omega)
          exact hL (tensorLeftIdx rep) (by omega) h1
  have hdisj1 : Disjoint (Set.univ ×ˢ R_all) (L_lt ×ˢ (R_first \ R_all)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2
  have hdisj2 : Disjoint ((Set.univ ×ˢ R_all) ∪ (L_lt ×ˢ (R_first \ R_all)))
      (L_le ×ˢ R_firstᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with h1 | h1
      · exact h2.2 (hRsub h1.2)
      · exact h2.2 h1.2.1
  rw [hE_eq, measureReal_union hdisj2 (hL_le_m.prod hR_first_m.compl),
    measureReal_union hdisj1 (hL_lt_m.prod (hR_first_m.diff hR_all_m)),
    tensorMeasure_prod_real hr, tensorMeasure_prod_real hr, tensorMeasure_prod_real hr,
    probReal_univ, one_mul,
    measureReal_sdiff hRsub hR_all_m, probReal_compl_eq_one_sub hR_first_m,
    halfMeasure_forall_lt hr le_rfl NB, halfMeasure_forall_lt hr hs_lt.le NB,
    halfMeasure_forall_lt hr hqm NA, halfMeasure_forall_lt hr (min_le_right _ _) NA,
    prob_compl_subsetCol T hw hr F a b, prob_compl_subsetCol T hw hr F a b]
  exact tensorSingleLevelFormula_eq_min _ _ hqm hs_or

private theorem prob_tensorSubsetMiss_even {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) {r : ℝ} (hr : 0 < r) (F : Finset (Fin D)) {i j : ℕ} (hm : 1 ≤ m)
    (hi_lt : i < 2 * KHalf) (hev : Even i) (hj : j ≤ m * m) (a b : Fin (n - w + 1)) :
    (tensorMeasure w r D KHalf m).real
      {s | (∀ rep : Fin (m * m), rep.1 < j →
              ¬ (s.1 (tensorLeftIdx rep) ∈
                    subsetCol (KHalf := KHalf) T hw r F a b (leftPrefixLen i)
                      (leftPrefixLen_le hi_lt.le) ∧
                 s.2 (tensorRightIdx rep) ∈
                    subsetCol (KHalf := KHalf) T hw r F a b (rightPrefixLen i)
                      (rightPrefixLen_le hi_lt.le))) ∧
           (∀ rep : Fin (m * m), j ≤ rep.1 →
              ¬ (s.1 (tensorLeftIdx rep) ∈
                    subsetCol (KHalf := KHalf) T hw r F a b (leftPrefixLen (i + 1))
                      (leftPrefixLen_le (by omega)) ∧
                 s.2 (tensorRightIdx rep) ∈
                    subsetCol (KHalf := KHalf) T hw r F a b (rightPrefixLen (i + 1))
                      (rightPrefixLen_le (by omega))))} =
      tensorCoupledEvenFormula (1 - subsetProb T hw r F a b (leftPrefixLen i))
        (1 - subsetProb T hw r F a b (leftPrefixLen i + 1))
        (1 - subsetProb T hw r F a b (rightPrefixLen i)) m (j / m) (j % m) := by
  obtain ⟨_, _, hqm, hs_lt, hs_or⟩ := tensor_miss_setup w hr D KHalf hm hj
  set q := j / m; set s := j % m; set col := subsetCol (KHalf := KHalf) T hw r F a b
  have hleft_succ : leftPrefixLen (i + 1) = leftPrefixLen i + 1 := leftPrefixLen_succ_even hev
  have hright_eq : rightPrefixLen (i + 1) = rightPrefixLen i := rightPrefixLen_succ_even hev
  have hla1_le : leftPrefixLen i + 1 ≤ KHalf := by
    rw [← hleft_succ]; exact leftPrefixLen_le (by omega)
  set NA : Set (SingleRepSeeds w D KHalf) := (col (leftPrefixLen i) (leftPrefixLen_le hi_lt.le))ᶜ
  set NA' : Set (SingleRepSeeds w D KHalf) := (col (leftPrefixLen i + 1) hla1_le)ᶜ
  set NB : Set (SingleRepSeeds w D KHalf) := (col (rightPrefixLen i) (rightPrefixLen_le hi_lt.le))ᶜ
  have hNA : MeasurableSet NA := (measurableSet_subsetCol T hw r F a b _ _).compl
  have hNA' : MeasurableSet NA' := (measurableSet_subsetCol T hw r F a b _ _).compl
  have hNB : MeasurableSet NB := (measurableSet_subsetCol T hw r F a b _ _).compl
  have hNA_sub : NA ⊆ NA' := fun rep hrep hcol =>
    hrep fun f hf => dimPrefixCollides_anti (Nat.le_succ _) hla1_le (hcol f hf)
  have hmem2 : ∀ (x y : SingleRepSeeds w D KHalf),
      (x ∈ col (leftPrefixLen (i + 1)) (leftPrefixLen_le (by omega)) ∧
        y ∈ col (rightPrefixLen (i + 1)) (rightPrefixLen_le (by omega))) ↔
      (x ∈ col (leftPrefixLen i + 1) hla1_le ∧
        y ∈ col (rightPrefixLen i) (rightPrefixLen_le hi_lt.le)) := fun x y => by
    simp only [col, hleft_succ, hright_eq]
  set R_all : Set (HalfSeeds w D KHalf m) := {R | ∀ rIdx : Fin m, rIdx.1 < m → R rIdx ∈ NB}
  set R_first : Set (HalfSeeds w D KHalf m) := {R | ∀ rIdx : Fin m, rIdx.1 < s → R rIdx ∈ NB}
  set L_mid : Set (HalfSeeds w D KHalf m) :=
    {L | (∀ l : Fin m, l.1 < q → L l ∈ NA) ∧ (∀ l : Fin m, q ≤ l.1 → L l ∈ NA')}
  set L_hi : Set (HalfSeeds w D KHalf m) :=
    {L | (∀ l : Fin m, l.1 < min (q + 1) m → L l ∈ NA) ∧
      (∀ l : Fin m, min (q + 1) m ≤ l.1 → L l ∈ NA')}
  have hRsub : R_all ⊆ R_first := fun R hR rIdx _ => hR rIdx rIdx.2
  have hR_all_m : MeasurableSet R_all := measurableSet_half_lt m hNB
  have hR_first_m : MeasurableSet R_first := measurableSet_half_lt s hNB
  have hL_mid_m : MeasurableSet L_mid := measurableSet_half_split q hNA hNA'
  have hL_hi_m : MeasurableSet L_hi := measurableSet_half_split (min (q + 1) m) hNA hNA'
  have hE_eq : {st : TensorSeeds w D KHalf m |
        (∀ rep : Fin (m * m), rep.1 < j →
          ¬ (st.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen i) (leftPrefixLen_le hi_lt.le) ∧
             st.2 (tensorRightIdx rep) ∈ col (rightPrefixLen i) (rightPrefixLen_le hi_lt.le))) ∧
        (∀ rep : Fin (m * m), j ≤ rep.1 →
          ¬ (st.1 (tensorLeftIdx rep) ∈
                col (leftPrefixLen (i + 1)) (leftPrefixLen_le (by omega)) ∧
             st.2 (tensorRightIdx rep) ∈
                col (rightPrefixLen (i + 1)) (rightPrefixLen_le (by omega))))} =
      (Set.univ ×ˢ R_all) ∪ (L_mid ×ˢ (R_first \ R_all)) ∪ (L_hi ×ˢ R_firstᶜ) := by
    ext ⟨L, R⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_sdiff, Set.mem_compl_iff, hmem2]
    constructor
    · rintro ⟨hmiss1, hmiss2⟩
      by_cases hRa : R ∈ R_all
      · exact Or.inl (Or.inl hRa)
      · have hR_ex : ∃ rIdx : Fin m, R rIdx ∉ NB := by
          simp only [R_all, Set.mem_ofPred_eq, not_forall] at hRa
          obtain ⟨rIdx, _, hr⟩ := hRa; exact ⟨rIdx, hr⟩
        by_cases hRf : R ∈ R_first
        · refine Or.inl (Or.inr ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, hRf, hRa⟩)
          · obtain ⟨rIdx, hrNot⟩ := hR_ex
            have hp := tensor_pair_lt (j := j) hm l rIdx
            have h0 := hmiss1 ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩
              (hp.2.2.mpr (Or.inl hl))
            rw [hp.1, hp.2.1] at h0
            simp only [NA, NB, Set.mem_compl_iff, not_not] at hrNot ⊢
            exact fun hL => h0 ⟨hL, hrNot⟩
          · obtain ⟨rIdx, hrNot⟩ := hR_ex
            have hrGeS : s ≤ rIdx.1 := by
              by_contra hlt; push Not at hlt; exact hrNot (hRf rIdx hlt)
            have hp := tensor_pair_lt (j := j) hm l rIdx
            have hge : j ≤ l.1 * m + rIdx.1 := by
              by_contra hlt; push Not at hlt
              rcases hp.2.2.mp hlt with h1 | ⟨_, h2⟩ <;> omega
            have h0 := hmiss2 ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ hge
            rw [hp.1, hp.2.1] at h0
            simp only [NA', NB, Set.mem_compl_iff, not_not] at hrNot ⊢
            exact fun hL => h0 ⟨hL, hrNot⟩
        · refine Or.inr ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, hRf⟩
          · simp only [R_first, Set.mem_ofPred_eq, not_forall] at hRf
            obtain ⟨rIdx, hrS, hrNot⟩ := hRf
            have hp := tensor_pair_lt (j := j) hm l rIdx
            have hlt : l.1 * m + rIdx.1 < j := hp.2.2.mpr (by
              rcases lt_or_eq_of_le (show l.1 ≤ q by omega) with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨h1, hrS⟩)
            have h0 := hmiss1 ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ hlt
            rw [hp.1, hp.2.1] at h0
            simp only [NA, NB, Set.mem_compl_iff, not_not] at hrNot ⊢
            exact fun hL => h0 ⟨hL, hrNot⟩
          · obtain ⟨rIdx, hrNot⟩ := hR_ex
            have hp := tensor_pair_lt (j := j) hm l rIdx
            have hge : j ≤ l.1 * m + rIdx.1 := by
              by_contra hlt; push Not at hlt
              rcases hp.2.2.mp hlt with h1 | ⟨h1, _⟩ <;> omega
            have h0 := hmiss2 ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ hge
            rw [hp.1, hp.2.1] at h0
            simp only [NA', NB, Set.mem_compl_iff, not_not] at hrNot ⊢
            exact fun hL => h0 ⟨hL, hrNot⟩
    · rintro ((hRa | ⟨⟨hL1, hL2⟩, hRf, _⟩) | ⟨⟨hL1, hL2⟩, _⟩)
      · exact ⟨fun rep _ ⟨_, h2⟩ => hRa (tensorRightIdx rep) (tensorRightIdx rep).2 h2,
          fun rep _ ⟨_, h2⟩ => hRa (tensorRightIdx rep) (tensorRightIdx rep).2 h2⟩
      · refine ⟨fun rep hrep ⟨h1, h2⟩ => ?_, fun rep hrep ⟨h1, _⟩ => ?_⟩
        · rcases (tensor_pair_lt (j := j) hm (tensorLeftIdx rep) (tensorRightIdx rep)).2.2.mp
              (by rw [← tensor_rep_decomp rep]; exact hrep) with hlq | ⟨_, hrs⟩
          · exact hL1 (tensorLeftIdx rep) hlq h1
          · exact hRf (tensorRightIdx rep) hrs h2
        · have hge : q ≤ (tensorLeftIdx rep).1 := by
            by_contra hlt; push Not at hlt
            have := (tensor_pair_lt (j := j) hm (tensorLeftIdx rep)
              (tensorRightIdx rep)).2.2.mpr (Or.inl hlt)
            rw [← tensor_rep_decomp rep] at this; omega
          exact hL2 (tensorLeftIdx rep) hge h1
      · refine ⟨fun rep hrep ⟨h1, _⟩ => ?_, fun rep hrep ⟨h1, _⟩ => ?_⟩
        · rcases (tensor_pair_lt (j := j) hm (tensorLeftIdx rep) (tensorRightIdx rep)).2.2.mp
              (by rw [← tensor_rep_decomp rep]; exact hrep) with hlq | ⟨hlq, hrs⟩
          · exact hL1 (tensorLeftIdx rep) (by omega) h1
          · have hq_lt : q < m := lt_of_le_of_ne hqm (fun h => by have := hs_or h; omega)
            exact hL1 (tensorLeftIdx rep) (by omega) h1
        · by_cases hlt : (tensorLeftIdx rep).1 < min (q + 1) m
          · exact hNA_sub (hL1 (tensorLeftIdx rep) hlt) h1
          · exact hL2 (tensorLeftIdx rep) (by omega) h1
  have hdisj1 : Disjoint (Set.univ ×ˢ R_all) (L_mid ×ˢ (R_first \ R_all)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2
  have hdisj2 : Disjoint ((Set.univ ×ˢ R_all) ∪ (L_mid ×ˢ (R_first \ R_all)))
      (L_hi ×ˢ R_firstᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with h1 | h1
      · exact h2.2 (hRsub h1.2)
      · exact h2.2 h1.2.1
  rw [hE_eq, measureReal_union hdisj2 (hL_hi_m.prod hR_first_m.compl),
    measureReal_union hdisj1 (hL_mid_m.prod (hR_first_m.diff hR_all_m)),
    tensorMeasure_prod_real hr, tensorMeasure_prod_real hr, tensorMeasure_prod_real hr,
    probReal_univ, one_mul,
    measureReal_sdiff hRsub hR_all_m, probReal_compl_eq_one_sub hR_first_m,
    halfMeasure_forall_lt hr le_rfl NB, halfMeasure_forall_lt hr hs_lt.le NB,
    halfMeasure_split hr hqm NA NA', halfMeasure_split hr (min_le_right _ _) NA NA',
    prob_compl_subsetCol T hw hr F a b, prob_compl_subsetCol T hw hr F a b,
    prob_compl_subsetCol T hw hr F a b]
  exact tensorCoupledEvenFormula_eq_min _ _ _ hqm hs_or

private theorem prob_tensorSubsetMiss_odd {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) {r : ℝ} (hr : 0 < r) (F : Finset (Fin D)) {i j : ℕ} (hm : 1 ≤ m)
    (hi_lt : i < 2 * KHalf) (hodd : ¬ Even i) (hj : j ≤ m * m) (a b : Fin (n - w + 1)) :
    (tensorMeasure w r D KHalf m).real
      {s | (∀ rep : Fin (m * m), rep.1 < j →
              ¬ (s.1 (tensorLeftIdx rep) ∈
                    subsetCol (KHalf := KHalf) T hw r F a b (leftPrefixLen i)
                      (leftPrefixLen_le hi_lt.le) ∧
                 s.2 (tensorRightIdx rep) ∈
                    subsetCol (KHalf := KHalf) T hw r F a b (rightPrefixLen i)
                      (rightPrefixLen_le hi_lt.le))) ∧
           (∀ rep : Fin (m * m), j ≤ rep.1 →
              ¬ (s.1 (tensorLeftIdx rep) ∈
                    subsetCol (KHalf := KHalf) T hw r F a b (leftPrefixLen (i + 1))
                      (leftPrefixLen_le (by omega)) ∧
                 s.2 (tensorRightIdx rep) ∈
                    subsetCol (KHalf := KHalf) T hw r F a b (rightPrefixLen (i + 1))
                      (rightPrefixLen_le (by omega))))} =
      tensorCoupledOddFormula (1 - subsetProb T hw r F a b (leftPrefixLen i))
        (1 - subsetProb T hw r F a b (rightPrefixLen i))
        (1 - subsetProb T hw r F a b (rightPrefixLen i + 1)) m (j / m) (j % m) := by
  obtain ⟨_, _, hqm, hs_lt, hs_or⟩ := tensor_miss_setup w hr D KHalf hm hj
  set q := j / m; set s := j % m; set col := subsetCol (KHalf := KHalf) T hw r F a b
  have hleft_eq : leftPrefixLen (i + 1) = leftPrefixLen i := leftPrefixLen_succ_odd hodd
  have hright_succ : rightPrefixLen (i + 1) = rightPrefixLen i + 1 := rightPrefixLen_succ_odd hodd
  have hrb1_le : rightPrefixLen i + 1 ≤ KHalf := by
    rw [← hright_succ]; exact rightPrefixLen_le (by omega)
  set NA : Set (SingleRepSeeds w D KHalf) := (col (leftPrefixLen i) (leftPrefixLen_le hi_lt.le))ᶜ
  set NB : Set (SingleRepSeeds w D KHalf) := (col (rightPrefixLen i) (rightPrefixLen_le hi_lt.le))ᶜ
  set NB' : Set (SingleRepSeeds w D KHalf) := (col (rightPrefixLen i + 1) hrb1_le)ᶜ
  have hNA : MeasurableSet NA := (measurableSet_subsetCol T hw r F a b _ _).compl
  have hNB : MeasurableSet NB := (measurableSet_subsetCol T hw r F a b _ _).compl
  have hNB' : MeasurableSet NB' := (measurableSet_subsetCol T hw r F a b _ _).compl
  have hNB_sub : NB ⊆ NB' := fun rep hrep hcol =>
    hrep fun f hf => dimPrefixCollides_anti (Nat.le_succ _) hrb1_le (hcol f hf)
  have hmem2 : ∀ (x y : SingleRepSeeds w D KHalf),
      (x ∈ col (leftPrefixLen (i + 1)) (leftPrefixLen_le (by omega)) ∧
        y ∈ col (rightPrefixLen (i + 1)) (rightPrefixLen_le (by omega))) ↔
      (x ∈ col (leftPrefixLen i) (leftPrefixLen_le hi_lt.le) ∧
        y ∈ col (rightPrefixLen i + 1) hrb1_le) := fun x y => by
    simp only [col, hleft_eq, hright_succ]
  set L_all : Set (HalfSeeds w D KHalf m) := {L | ∀ l : Fin m, l.1 < m → L l ∈ NA}
  set L_le : Set (HalfSeeds w D KHalf m) := {L | ∀ l : Fin m, l.1 < min (q + 1) m → L l ∈ NA}
  set L_lt : Set (HalfSeeds w D KHalf m) := {L | ∀ l : Fin m, l.1 < q → L l ∈ NA}
  set R_all : Set (HalfSeeds w D KHalf m) := {R | ∀ rIdx : Fin m, rIdx.1 < m → R rIdx ∈ NB}
  set R_all' : Set (HalfSeeds w D KHalf m) := {R | ∀ rIdx : Fin m, rIdx.1 < m → R rIdx ∈ NB'}
  set R_mix : Set (HalfSeeds w D KHalf m) :=
    {R | (∀ rIdx : Fin m, rIdx.1 < s → R rIdx ∈ NB) ∧
      (∀ rIdx : Fin m, s ≤ rIdx.1 → R rIdx ∈ NB')}
  have hLsub1 : L_all ⊆ L_le := fun L hL l _ => hL l l.2
  have hLsub2 : L_le ⊆ L_lt := fun L hL l hl => hL l (by omega)
  have hL_all_m : MeasurableSet L_all := measurableSet_half_lt m hNA
  have hL_le_m : MeasurableSet L_le := measurableSet_half_lt (min (q + 1) m) hNA
  have hL_lt_m : MeasurableSet L_lt := measurableSet_half_lt q hNA
  have hR_all_m : MeasurableSet R_all := measurableSet_half_lt m hNB
  have hR_all'_m : MeasurableSet R_all' := measurableSet_half_lt m hNB'
  have hR_mix_m : MeasurableSet R_mix := measurableSet_half_split s hNB hNB'
  have hE_eq : {st : TensorSeeds w D KHalf m |
        (∀ rep : Fin (m * m), rep.1 < j →
          ¬ (st.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen i) (leftPrefixLen_le hi_lt.le) ∧
             st.2 (tensorRightIdx rep) ∈ col (rightPrefixLen i) (rightPrefixLen_le hi_lt.le))) ∧
        (∀ rep : Fin (m * m), j ≤ rep.1 →
          ¬ (st.1 (tensorLeftIdx rep) ∈
                col (leftPrefixLen (i + 1)) (leftPrefixLen_le (by omega)) ∧
             st.2 (tensorRightIdx rep) ∈
                col (rightPrefixLen (i + 1)) (rightPrefixLen_le (by omega))))} =
      (L_all ×ˢ Set.univ) ∪ ((L_le \ L_all) ×ˢ R_all') ∪
        ((L_lt \ L_le) ×ˢ R_mix) ∪ (L_ltᶜ ×ˢ R_all) := by
    ext ⟨L, R⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_sdiff, Set.mem_compl_iff, hmem2]
    constructor
    · rintro ⟨hmiss1, hmiss2⟩
      by_cases hLa : L ∈ L_all
      · exact Or.inl (Or.inl (Or.inl hLa))
      · by_cases hLle : L ∈ L_le
        · refine Or.inl (Or.inl (Or.inr ⟨⟨hLle, hLa⟩, fun rIdx _ => ?_⟩))
          simp only [L_all, Set.mem_ofPred_eq, not_forall] at hLa
          obtain ⟨l, _, hlNot⟩ := hLa
          have hlGe : min (q + 1) m ≤ l.1 := by
            by_contra hlt; push Not at hlt; exact hlNot (hLle l hlt)
          have hp := tensor_pair_lt (j := j) hm l rIdx
          have hge : j ≤ l.1 * m + rIdx.1 := by
            by_contra hlt; push Not at hlt
            rcases hp.2.2.mp hlt with h1 | ⟨h1, _⟩ <;> omega
          have h0 := hmiss2 ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ hge
          rw [hp.1, hp.2.1] at h0
          simp only [NA, NB', Set.mem_compl_iff, not_not] at hlNot ⊢
          exact fun hR => h0 ⟨hlNot, hR⟩
        · by_cases hLlt : L ∈ L_lt
          · refine Or.inl (Or.inr ⟨⟨hLlt, hLle⟩, ⟨fun rIdx hrS => ?_, fun rIdx hrGe => ?_⟩⟩)
            · simp only [L_le, Set.mem_ofPred_eq, not_forall] at hLle
              obtain ⟨l, hlMin, hlNot⟩ := hLle
              have hleq : l.1 = q := by
                by_contra hne; exact hlNot (hLlt l (by omega))
              have hp := tensor_pair_lt (j := j) hm l rIdx
              have h0 := hmiss1 ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩
                (hp.2.2.mpr (Or.inr ⟨hleq, hrS⟩))
              rw [hp.1, hp.2.1] at h0
              simp only [NA, NB, Set.mem_compl_iff, not_not] at hlNot ⊢
              exact fun hR => h0 ⟨hlNot, hR⟩
            · simp only [L_le, Set.mem_ofPred_eq, not_forall] at hLle
              obtain ⟨l, hlMin, hlNot⟩ := hLle
              have hleq : l.1 = q := by
                by_contra hne; exact hlNot (hLlt l (by omega))
              have hp := tensor_pair_lt (j := j) hm l rIdx
              have hge : j ≤ l.1 * m + rIdx.1 := by
                by_contra hlt; push Not at hlt
                rcases hp.2.2.mp hlt with h1 | ⟨_, h2⟩ <;> omega
              have h0 := hmiss2 ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩ hge
              rw [hp.1, hp.2.1] at h0
              simp only [NA, NB', Set.mem_compl_iff, not_not] at hlNot ⊢
              exact fun hR => h0 ⟨hlNot, hR⟩
          · refine Or.inr ⟨hLlt, fun rIdx _ => ?_⟩
            simp only [L_lt, Set.mem_ofPred_eq, not_forall] at hLlt
            obtain ⟨l, hlQ, hlNot⟩ := hLlt
            have hp := tensor_pair_lt (j := j) hm l rIdx
            have h0 := hmiss1 ⟨l.1 * m + rIdx.1, by nlinarith [l.2, rIdx.2]⟩
              (hp.2.2.mpr (Or.inl hlQ))
            rw [hp.1, hp.2.1] at h0
            simp only [NA, NB, Set.mem_compl_iff, not_not] at hlNot ⊢
            exact fun hR => h0 ⟨hlNot, hR⟩
    · rintro (((hLa | ⟨⟨hLle, _⟩, hRa'⟩) | ⟨⟨hLlt, _⟩, hRm1, hRm2⟩) | ⟨_, hRa⟩)
      · exact ⟨fun rep _ ⟨h1, _⟩ => hLa (tensorLeftIdx rep) (tensorLeftIdx rep).2 h1,
          fun rep _ ⟨h1, _⟩ => hLa (tensorLeftIdx rep) (tensorLeftIdx rep).2 h1⟩
      · refine ⟨fun rep hrep ⟨h1, _⟩ => ?_, fun rep _ ⟨_, h2⟩ => ?_⟩
        · rcases (tensor_pair_lt (j := j) hm (tensorLeftIdx rep) (tensorRightIdx rep)).2.2.mp
              (by rw [← tensor_rep_decomp rep]; exact hrep) with hlq | ⟨hlq, hrs⟩
          · exact hLle (tensorLeftIdx rep) (by omega) h1
          · have hq_lt : q < m := lt_of_le_of_ne hqm (fun h => by have := hs_or h; omega)
            exact hLle (tensorLeftIdx rep) (by omega) h1
        · exact hRa' (tensorRightIdx rep) (tensorRightIdx rep).2 h2
      · refine ⟨fun rep hrep ⟨h1, h2⟩ => ?_, fun rep _ ⟨_, h2⟩ => ?_⟩
        · rcases (tensor_pair_lt (j := j) hm (tensorLeftIdx rep) (tensorRightIdx rep)).2.2.mp
              (by rw [← tensor_rep_decomp rep]; exact hrep) with hlq | ⟨_, hrs⟩
          · exact hLlt (tensorLeftIdx rep) hlq h1
          · exact hRm1 (tensorRightIdx rep) hrs h2
        · by_cases hrs : (tensorRightIdx rep).1 < s
          · exact hNB_sub (hRm1 (tensorRightIdx rep) hrs) h2
          · exact hRm2 (tensorRightIdx rep) (by omega) h2
      · exact ⟨fun rep _ ⟨_, h2⟩ => hRa (tensorRightIdx rep) (tensorRightIdx rep).2 h2,
          fun rep _ ⟨_, h2⟩ => hNB_sub (hRa (tensorRightIdx rep) (tensorRightIdx rep).2) h2⟩
  have hdisj1 : Disjoint (L_all ×ˢ Set.univ) ((L_le \ L_all) ×ˢ R_all') :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.1.2 h1.1
  have hdisj2 : Disjoint ((L_all ×ˢ Set.univ) ∪ ((L_le \ L_all) ×ˢ R_all'))
      ((L_lt \ L_le) ×ˢ R_mix) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with h1 | h1
      · exact h2.1.2 (hLsub1 h1.1)
      · exact h2.1.2 h1.1.1
  have hdisj3 : Disjoint (((L_all ×ˢ Set.univ) ∪ ((L_le \ L_all) ×ˢ R_all')) ∪
      ((L_lt \ L_le) ×ˢ R_mix)) (L_ltᶜ ×ˢ R_all) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with (h1 | h1) | h1
      · exact h2.1 (hLsub2 (hLsub1 h1.1))
      · exact h2.1 (hLsub2 h1.1.1)
      · exact h2.1 h1.1.1
  rw [hE_eq,
    measureReal_union hdisj3 (hL_lt_m.compl.prod hR_all_m),
    measureReal_union hdisj2 ((hL_lt_m.diff hL_le_m).prod hR_mix_m),
    measureReal_union hdisj1 ((hL_le_m.diff hL_all_m).prod hR_all'_m),
    tensorMeasure_prod_real hr, tensorMeasure_prod_real hr, tensorMeasure_prod_real hr,
    tensorMeasure_prod_real hr, probReal_univ, mul_one,
    measureReal_sdiff hLsub1 hL_all_m, measureReal_sdiff hLsub2 hL_le_m,
    probReal_compl_eq_one_sub hL_lt_m,
    halfMeasure_forall_lt hr le_rfl NA, halfMeasure_forall_lt hr (min_le_right _ _) NA,
    halfMeasure_forall_lt hr hqm NA,
    halfMeasure_forall_lt hr le_rfl NB, halfMeasure_forall_lt hr le_rfl NB',
    halfMeasure_split hr hs_lt.le NB NB',
    prob_compl_subsetCol T hw hr F a b, prob_compl_subsetCol T hw hr F a b,
    prob_compl_subsetCol T hw hr F a b]
  exact tensorCoupledOddFormula_eq_min _ _ _ hqm hs_or

/-- Unified exact probability of the fixed-dimension-subset miss event under tensoring
(`i = 2 * KHalf`, or coupled `i < 2 * KHalf`). -/
private theorem prob_tensorSubsetMiss {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (F : Finset (Fin D)) {i j : ℕ} (hm : 1 ≤ m) (hiK : i ≤ 2 * KHalf)
    (hj : j ≤ m * m) (a b : Fin (n - w + 1)) :
    let pF : ℕ → ℝ := fun k => ∏ f ∈ F, drpCollisionProb r (subseqDimDist T w hw a b f) ^ k
    let col : (k : ℕ) → k ≤ KHalf → Set (SingleRepSeeds w D KHalf) := fun k hk =>
      {rep | ∀ f ∈ F, dimPrefixCollides r (rep f) k hk
        (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))}
    let E : Set (TensorSeeds w D KHalf m) :=
      {s | (∀ rep : Fin (m * m), rep.1 < j →
              ¬ (s.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen i) (leftPrefixLen_le hiK) ∧
                 s.2 (tensorRightIdx rep) ∈ col (rightPrefixLen i) (rightPrefixLen_le hiK))) ∧
           (∀ (hi_lt : i < 2 * KHalf) (rep : Fin (m * m)), j ≤ rep.1 →
              ¬ (s.1 (tensorLeftIdx rep) ∈
                    col (leftPrefixLen (i + 1)) (leftPrefixLen_le (by omega)) ∧
                 s.2 (tensorRightIdx rep) ∈
                    col (rightPrefixLen (i + 1)) (rightPrefixLen_le (by omega))))}
    (tensorMeasure w r D KHalf m).real E =
      let q := j / m
      let s := j % m
      let la := leftPrefixLen i
      let rb := rightPrefixLen i
      if i = 2 * KHalf then
        tensorSingleLevelFormula (1 - pF la) (1 - pF rb) m q s
      else if Even i then
        tensorCoupledEvenFormula (1 - pF la) (1 - pF (la + 1)) (1 - pF rb) m q s
      else
        tensorCoupledOddFormula (1 - pF la) (1 - pF rb) (1 - pF (rb + 1)) m q s := by
  intro pF col E
  split_ifs with hi_eq hev
  · have hEq : E = {s | ∀ rep : Fin (m * m), rep.1 < j →
        ¬ (s.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen i) (leftPrefixLen_le hi_eq.le) ∧
           s.2 (tensorRightIdx rep) ∈ col (rightPrefixLen i) (rightPrefixLen_le hi_eq.le))} := by
      ext s; simp only [E, Set.mem_ofPred_eq, show ¬ i < 2 * KHalf by omega, IsEmpty.forall_iff,
        and_true]
    rw [hEq]
    exact prob_tensorSubsetMiss_top T hw hr F hm hi_eq hj a b
  · have hi_lt : i < 2 * KHalf := lt_of_le_of_ne hiK hi_eq
    have hEq : E = {s | (∀ rep : Fin (m * m), rep.1 < j →
          ¬ (s.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen i) (leftPrefixLen_le hi_lt.le) ∧
             s.2 (tensorRightIdx rep) ∈ col (rightPrefixLen i) (rightPrefixLen_le hi_lt.le))) ∧
         (∀ rep : Fin (m * m), j ≤ rep.1 →
          ¬ (s.1 (tensorLeftIdx rep) ∈
                col (leftPrefixLen (i + 1)) (leftPrefixLen_le (by omega)) ∧
             s.2 (tensorRightIdx rep) ∈
                col (rightPrefixLen (i + 1)) (rightPrefixLen_le (by omega))))} := by
      ext s; simp only [E, Set.mem_ofPred_eq, hi_lt, forall_true_left]
    rw [hEq]
    exact prob_tensorSubsetMiss_even T hw hr F hm hi_lt hev hj a b
  · have hi_lt : i < 2 * KHalf := lt_of_le_of_ne hiK hi_eq
    have hEq : E = {s | (∀ rep : Fin (m * m), rep.1 < j →
          ¬ (s.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen i) (leftPrefixLen_le hi_lt.le) ∧
             s.2 (tensorRightIdx rep) ∈ col (rightPrefixLen i) (rightPrefixLen_le hi_lt.le))) ∧
         (∀ rep : Fin (m * m), j ≤ rep.1 →
          ¬ (s.1 (tensorLeftIdx rep) ∈
                col (leftPrefixLen (i + 1)) (leftPrefixLen_le (by omega)) ∧
             s.2 (tensorRightIdx rep) ∈
                col (rightPrefixLen (i + 1)) (rightPrefixLen_le (by omega))))} := by
      ext s; simp only [E, Set.mem_ofPred_eq, hi_lt, forall_true_left]
    rw [hEq]
    exact prob_tensorSubsetMiss_odd T hw hr F hm hi_lt hev hj a b

/-! ### Exact `D = d = 1` Formula and Sharp Repaired Lemma 6.1 -/

/-- **Exact tensored miss probability for `D = d = 1`**: for any 1D time series `T`,
`1 ≤ m`, `1 ≤ i ≤ 2 * KHalf`, `j ≤ m * m`, the true failure probability equals
`tensorMissBound (P(dist_1^max(T_a, T_b))) (2 * KHalf) m i j` identically. -/
theorem prob_tensorMissedUpTo_dim_one {n w KHalf m : ℕ} (T : MultiTimeSeries n 1) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {i j : ℕ} (hm : 1 ≤ m) (hi1 : 1 ≤ i) (hiK : i ≤ 2 * KHalf)
    (hj : j ≤ m * m) (a b : Fin (n - w + 1)) :
    (tensorMeasure w r 1 KHalf m).real {s | tensorMissedUpTo T hw r 1 s i j a b} =
      tensorMissBound (drpCollisionProb r (distDMax T w hw 1 le_rfl le_rfl a b))
        (2 * KHalf) m i j := by
  have hF : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hdist : distDMax T w hw 1 le_rfl le_rfl a b = subseqDimDist T w hw a b 0 := by
    have hmin : IsMinDimSubset T w hw 1 le_rfl a b Finset.univ := by
      have hcard : dimsD T w hw 1 le_rfl a b = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [dimsD_card, Fintype.card_fin])
      refine isMinDimSubset_iff.mpr ⟨by simp, ?_⟩
      rw [← sum_dimsD_eq_distD T w hw 1 le_rfl a b, hcard]
    rw [← distDMax_eq_of_isMin T w hw 1 le_rfl le_rfl a b hmin]
    simp
  have hset : {s : TensorSeeds w 1 KHalf m | tensorMissedUpTo T hw r 1 s i j a b} =
      {s | (∀ rep : Fin (m * m), rep.1 < j →
              ¬ ((∀ f ∈ (Finset.univ : Finset (Fin 1)),
                  dimPrefixCollides r (s.1 (tensorLeftIdx rep) f) (leftPrefixLen i)
                    (leftPrefixLen_le hiK)
                    (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))) ∧
                 (∀ f ∈ (Finset.univ : Finset (Fin 1)),
                  dimPrefixCollides r (s.2 (tensorRightIdx rep) f) (rightPrefixLen i)
                    (rightPrefixLen_le hiK)
                    (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))))) ∧
           (∀ (hi_lt : i < 2 * KHalf) (rep : Fin (m * m)), j ≤ rep.1 →
              ¬ ((∀ f ∈ (Finset.univ : Finset (Fin 1)),
                  dimPrefixCollides r (s.1 (tensorLeftIdx rep) f) (leftPrefixLen (i + 1))
                    (leftPrefixLen_le (by omega))
                    (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))) ∧
                 (∀ f ∈ (Finset.univ : Finset (Fin 1)),
                  dimPrefixCollides r (s.2 (tensorRightIdx rep) f) (rightPrefixLen (i + 1))
                    (rightPrefixLen_le (by omega))
                    (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b)))))} := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, tensorMissedUpTo_iff_box T hw r 1 s hi1 hiK a b]
    have hwt : ∀ (k : ℕ) (hk : k ≤ 2 * KHalf) (rep : Fin (m * m)),
        tensorCollisionWeight T hw r s k hk rep a b < 1 ↔
        ¬ ((∀ f ∈ (Finset.univ : Finset (Fin 1)),
            dimPrefixCollides r (s.1 (tensorLeftIdx rep) f) (leftPrefixLen k) (leftPrefixLen_le hk)
              (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))) ∧
           (∀ f ∈ (Finset.univ : Finset (Fin 1)),
            dimPrefixCollides r (s.2 (tensorRightIdx rep) f) (rightPrefixLen k)
              (rightPrefixLen_le hk)
              (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b)))) := by
      intro k hk rep
      classical
      rw [tensorCollisionWeight, Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h ⟨h1, h2⟩
        exact h (Finset.mem_univ (0 : Fin 1))
          ⟨h1 0 (Finset.mem_univ 0), h2 0 (Finset.mem_univ 0)⟩
      · intro hnot f _ hf
        apply hnot
        refine ⟨fun g _ => ?_, fun g _ => ?_⟩
        · rw [Fin.fin_one_eq_zero g, ← Fin.fin_one_eq_zero f]; exact hf.1
        · rw [Fin.fin_one_eq_zero g, ← Fin.fin_one_eq_zero f]; exact hf.2
    simp only [hwt]
  rw [hset]
  have hmain := prob_tensorSubsetMiss T hw hr (Finset.univ : Finset (Fin 1)) hm hiK hj a b
  simpa [tensorMissBound_eq, hdist, hF] using hmain

/-- **Sharp repaired Lemma 6.1 (`lemma:stop-tensoring`, `main.tex:941-952`)**: for all `1 ≤ d ≤ D`,
`1 ≤ m`, `1 ≤ i ≤ 2 * KHalf`, and `j ≤ m * m`, with `p = P(dist_d^max(T_a, T_b)) ^ d`, the
tensored miss probability up to iteration `(i, j)` is upper bounded by
`tensorMissBound p (2 * KHalf) m i j`. -/
theorem lemma_stop_tensoring_repaired {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) {i j : ℕ}
    (hm : 1 ≤ m) (hi1 : 1 ≤ i) (hiK : i ≤ 2 * KHalf) (hj : j ≤ m * m)
    (a b : Fin (n - w + 1)) :
    (tensorMeasure w r D KHalf m).real {s | tensorMissedUpTo T hw r d s i j a b} ≤
      tensorMissBound (drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ d)
        (2 * KHalf) m i j := by
  have := isProbabilityMeasure_tensorMeasure w hr D KHalf m
  set F := dimsD T w hw d hd a b
  set p := drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ d
  set pF : ℕ → ℝ := fun k => ∏ f ∈ F, drpCollisionProb r (subseqDimDist T w hw a b f) ^ k
  set col : (k : ℕ) → k ≤ KHalf → Set (SingleRepSeeds w D KHalf) := fun k hk =>
    {rep | ∀ f ∈ F, dimPrefixCollides r (rep f) k hk
      (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))}
  set E : Set (TensorSeeds w D KHalf m) :=
    {s | (∀ rep : Fin (m * m), rep.1 < j →
            ¬ (s.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen i) (leftPrefixLen_le hiK) ∧
               s.2 (tensorRightIdx rep) ∈ col (rightPrefixLen i) (rightPrefixLen_le hiK))) ∧
         (∀ (hi_lt : i < 2 * KHalf) (rep : Fin (m * m)), j ≤ rep.1 →
            ¬ (s.1 (tensorLeftIdx rep) ∈
                  col (leftPrefixLen (i + 1)) (leftPrefixLen_le (by omega)) ∧
               s.2 (tensorRightIdx rep) ∈
                  col (rightPrefixLen (i + 1)) (rightPrefixLen_le (by omega))))}
  have hsub : {s : TensorSeeds w D KHalf m | tensorMissedUpTo T hw r d s i j a b} ⊆ E := by
    intro s hs
    rw [Set.mem_ofPred_eq, tensorMissedUpTo_iff_box T hw r d s hi1 hiK a b] at hs
    have hge : ∀ (k : ℕ) (hk : k ≤ 2 * KHalf) (rep : Fin (m * m)),
        s.1 (tensorLeftIdx rep) ∈ col (leftPrefixLen k) (leftPrefixLen_le hk) →
        s.2 (tensorRightIdx rep) ∈ col (rightPrefixLen k) (rightPrefixLen_le hk) →
        d ≤ tensorCollisionWeight T hw r s k hk rep a b := by
      intro k hk rep h1 h2
      classical
      rw [tensorCollisionWeight, ← dimsD_card T w hw d hd a b]
      exact Finset.card_le_card fun f hf =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, h1 f hf, h2 f hf⟩
    refine ⟨fun rep hrep ⟨h1, h2⟩ => ?_, fun hi_lt rep hrep ⟨h1, h2⟩ => ?_⟩
    · have := hs.1 rep hrep
      have := hge i hiK rep h1 h2
      omega
    · have := hs.2 hi_lt rep hrep
      have := hge (i + 1) (by omega) rep h1 h2
      omega
  have hmono := measureReal_mono (μ := tensorMeasure w r D KHalf m) hsub
    (measure_ne_top _ _)
  rw [prob_tensorSubsetMiss T hw hr F hm hiK hj a b] at hmono
  refine hmono.trans ?_
  have hp0 : 0 ≤ p := pow_nonneg (p2StableProb_nonneg _ _) d
  have hp1 : p ≤ 1 := pow_le_one₀ (p2StableProb_nonneg _ _)
    (p2StableProb_le_one hr (distDMax_nonneg T w hw d hd1 hd a b))
  have hpF_le1 : ∀ k : ℕ, pF k ≤ 1 := fun k => by
    dsimp only [pF]
    calc ∏ f ∈ F, drpCollisionProb r (subseqDimDist T w hw a b f) ^ k
        ≤ ∏ _f ∈ F, (1 : ℝ) := by
          gcongr with f _
          · exact fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) k
          · exact pow_le_one₀ (p2StableProb_nonneg _ _)
              (p2StableProb_le_one hr (subseqDimDist_nonneg T w hw a b f))
      _ = 1 := Finset.prod_const_one
  have hpF_ge : ∀ k : ℕ, p ^ k ≤ pF k := fun k => by
    dsimp only [pF]
    have hpow : p ^ k = ∏ _f ∈ F, drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ k := by
      rw [Finset.prod_const, dimsD_card T w hw d hd a b, ← pow_mul, mul_comm, pow_mul]
    rw [hpow]
    gcongr with f hf
    · exact fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) k
    · exact p2StableProb_nonneg _ _
    · exact p2StableProb_anti hr (subseqDimDist_nonneg T w hw a b f)
        (subseqDimDist_le_distDMax T w hw d hd1 hd a b hf)
  have h1mF : ∀ k : ℕ, 0 ≤ 1 - pF k ∧ 1 - pF k ≤ 1 - p ^ k ∧ 1 - p ^ k ≤ 1 := fun k =>
    ⟨sub_nonneg.mpr (hpF_le1 k), sub_le_sub_left (hpF_ge k) 1, sub_le_self 1 (pow_nonneg hp0 k)⟩
  have hstep_p : ∀ k : ℕ, 1 - p ^ k ≤ 1 - p ^ (k + 1) := fun k =>
    sub_le_sub_left (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hp0 k) hp1) 1
  have hstep_F : ∀ k : ℕ, 1 - pF k ≤ 1 - pF (k + 1) := fun k => by
    refine sub_le_sub_left ?_ 1
    dsimp only [pF]
    have hprod : ∀ S : Finset (Fin D),
        ∏ f ∈ S, drpCollisionProb r (subseqDimDist T w hw a b f) ^ (k + 1) ≤
        ∏ f ∈ S, drpCollisionProb r (subseqDimDist T w hw a b f) ^ k := fun S => by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons f S _ ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have hfac : drpCollisionProb r (subseqDimDist T w hw a b f) ^ (k + 1) ≤
            drpCollisionProb r (subseqDimDist T w hw a b f) ^ k := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (p2StableProb_nonneg _ _) k)
            (p2StableProb_le_one hr (subseqDimDist_nonneg T w hw a b f))
        exact mul_le_mul hfac ih
          (Finset.prod_nonneg fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) (k + 1))
          (pow_nonneg (p2StableProb_nonneg _ _) k)
    exact hprod F
  have hqm : j / m ≤ m := by rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hsm : j % m ≤ m := (Nat.mod_lt j (by omega)).le
  have hs_or : j / m = m → j % m = 0 := fun hq => by
    have hdiv := Nat.div_add_mod j m; rw [hq] at hdiv; omega
  rw [tensorMissBound_eq]
  dsimp only
  split_ifs
  · exact tensorSingleLevelFormula_mono (h1mF _).1 (h1mF _).2.2 (h1mF _).1 (h1mF _).2.2
      (h1mF _).2.1 (h1mF _).2.1 hsm
  · exact tensorCoupledEvenFormula_mono (h1mF _).1 (h1mF _).1 (h1mF _).2.2 (h1mF _).1
      (h1mF _).2.2 (h1mF _).2.1 (h1mF _).2.1 (hstep_p _) (h1mF _).2.1 hqm hsm hs_or
  · exact tensorCoupledOddFormula_mono (h1mF _).1 (h1mF _).2.2 (h1mF _).1 (h1mF _).1
      (h1mF _).2.2 (h1mF _).2.1 (h1mF _).2.1 (h1mF _).2.1 (hstep_F _) hqm hsm hs_or

end Papers.arxiv_2502_14446
