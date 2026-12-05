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
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MOMENTI Algorithm, Stopping Condition, and Collision Lemmas (`arXiv:2502.14446`)

This module formalizes Section 4 (`sec:algo`, Algorithm 1 `alg:emitaggr`, Algorithm 2
`alg:stopping-condition`, `main.tex:482-634`) and the probabilistic collision lemmas of Section 5
(`lem:collision-probability` and `lemma:stop`, `main.tex:635-701`) of Ceccarello, Monaco, and
Silvestri, *"MOMENTI: Scalable Motif Mining in Multidimensional Time Series"* (`arXiv:2502.14446`).

## Main definitions

- `HashSeeds`, `singleRepMeasure`, `momentiMeasure`: the product probability space of `L`
  independent repetitions, `D` independent dimensions, and `K` independent Gaussian DRP hash
  coordinates.
- `dimPrefixCollides`, `repCollisionWeight`, `collisionWeight`: length-`i` prefix collision
  events and multidimensional collision weight `W(a, b)` (`main.tex:498-508`).
- `IterLE`, `iterSchedule`, `missedUpTo`: exact nested-loop traversal order of Algorithm 1
  (`i` from `K` down to `1`, `j` from `1` to `L`) and failure event up to iteration `(i, j)`.
- `stopBound`, `stopCond`: Algorithm 2 (`STOP`, `alg:stopping-condition`, `main.tex:527-543`).
- `momentiRun`, `momentiRunLiteral`, `momentiRunRepaired`: executable model of Algorithm 1 with
  priority queue `TOP`, early stopping via `STOP`, and line-23 exact fallback.

## Main results

- `collisionWeight_anti_prefix`: prefix nesting (`main.tex:968`).
- `lemma_collision_probability` (Lemma `lem:collision-probability`, `main.tex:640-664`):
  `Pr[W_{i,j}(a, b) ≥ d] ≥ P(dist_d^max(T_a, T_b)) ^ (i * d)`.
- `prob_collisionWeight_ge_one_dim_one`: exact collision probability equality when `D = d = 1`.
- `stopBound_anti_prob`, `stopBound_anti_iter`: monotonicity of `STOP` in collision probability
  and along Algorithm 1's iteration schedule.
- `lemma_stop` (Lemma `lemma:stop`, `main.tex:674-700`): upper bound `(1 - p^i)^j` (for `i = K`)
  or `(1 - p^i)^j * (1 - p^(i+1))^(L - j)` (for `i < K`) on the probability that `W(a, b) < d`
  in all iterations up to and including `(i, j)`.
-/

public section

namespace Papers.arxiv_2502_14446

open Cslib.Probability MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

/-! ### Seed Space and Product Probability Measure -/

/-- Seed space for one repetition across `D` dimensions and `K` hash concatenations. -/
abbrev SingleRepSeeds (w D K : ℕ) :=
  Fin D → Fin K → (EuclideanSpace ℝ (Fin w) × ℝ)

/-- Seed space for all `L` independent repetitions of Algorithm 1 (`main.tex:564-572`). -/
abbrev HashSeeds (w D K L : ℕ) :=
  Fin L → SingleRepSeeds w D K

/-- Probability measure for one repetition: independent Gaussian DRP hashes across all `D`
dimensions and `K` concatenations. -/
noncomputable def singleRepMeasure (w : ℕ) (r : ℝ) (D K : ℕ) :
    Measure (SingleRepSeeds w D K) :=
  Measure.pi fun _ : Fin D => Measure.pi fun _ : Fin K => drpSeedLaw w r

/-- Product probability measure for Algorithm 1: `L` independent repetitions of
`singleRepMeasure w r D K`. -/
noncomputable def momentiMeasure (w : ℕ) (r : ℝ) (D K L : ℕ) :
    Measure (HashSeeds w D K L) :=
  Measure.pi fun _ : Fin L => singleRepMeasure w r D K

/-- For `r > 0`, `singleRepMeasure w r D K` is a probability measure. -/
theorem isProbabilityMeasure_singleRepMeasure (w : ℕ) {r : ℝ} (hr : 0 < r) (D K : ℕ) :
    IsProbabilityMeasure (singleRepMeasure w r D K) := by
  have := isProbabilityMeasure_drpSeedLaw w hr
  exact Measure.pi.instIsProbabilityMeasure _

/-- For `r > 0`, `momentiMeasure w r D K L` is a probability measure. -/
theorem isProbabilityMeasure_momentiMeasure (w : ℕ) {r : ℝ} (hr : 0 < r) (D K L : ℕ) :
    IsProbabilityMeasure (momentiMeasure w r D K L) := by
  have := isProbabilityMeasure_singleRepMeasure w hr D K
  exact Measure.pi.instIsProbabilityMeasure _

/-! ### Prefix Collisions and Multidimensional Weights `W(a, b)` -/

/-- Two vectors `u, v ∈ ℝ^w` collide on the length-`i` prefix of a length-`K` composite hash
(`main.tex:577-578`). -/
def dimPrefixCollides {w K : ℕ} (r : ℝ) (seeds : Fin K → EuclideanSpace ℝ (Fin w) × ℝ)
    (i : ℕ) (hi : i ≤ K) (u v : EuclideanSpace ℝ (Fin w)) : Prop :=
  ∀ t : Fin i, drpHash w r (seeds (Fin.castLE hi t)) u = drpHash w r (seeds (Fin.castLE hi t)) v

/-- Shorter prefixes have strictly weaker collision conditions (`main.tex:968`). -/
theorem dimPrefixCollides_anti {w K : ℕ} {r : ℝ}
    {seeds : Fin K → EuclideanSpace ℝ (Fin w) × ℝ} {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ K)
    {u v : EuclideanSpace ℝ (Fin w)} (h : dimPrefixCollides r seeds i₂ hi₂ u v) :
    dimPrefixCollides r seeds i₁ (h12.trans hi₂) u v :=
  fun t => h (Fin.castLE h12 t)

/-- Measurability of the length-`i` prefix collision event on `Fin K → seed`. -/
theorem measurableSet_dimPrefixCollides {w K : ℕ} (r : ℝ) (i : ℕ) (hi : i ≤ K)
    (u v : EuclideanSpace ℝ (Fin w)) :
    MeasurableSet {seeds : Fin K → EuclideanSpace ℝ (Fin w) × ℝ |
      dimPrefixCollides r seeds i hi u v} := by
  have heq : {seeds : Fin K → EuclideanSpace ℝ (Fin w) × ℝ | dimPrefixCollides r seeds i hi u v} =
      ⋂ t : Fin i,
        (fun seeds : Fin K → EuclideanSpace ℝ (Fin w) × ℝ => seeds (Fin.castLE hi t)) ⁻¹'
          {p | drpHash w r p u = drpHash w r p v} := by
    ext seeds
    simp [dimPrefixCollides]
  rw [heq]
  exact MeasurableSet.iInter fun t =>
    measurable_pi_apply (Fin.castLE hi t) (measurableSet_p2StableHash_eq r u v)

/-- Exact probability of a length-`i` prefix collision in a single dimension:
`(P(‖u - v‖)) ^ i`. -/
theorem prob_dimPrefixCollides {w K : ℕ} {r : ℝ} (hr : 0 < r) (i : ℕ) (hi : i ≤ K)
    (u v : EuclideanSpace ℝ (Fin w)) :
    (Measure.pi fun _ : Fin K => drpSeedLaw w r).real
        {seeds | dimPrefixCollides r seeds i hi u v} =
      drpCollisionProb r ‖u - v‖ ^ i := by
  have := isProbabilityMeasure_drpSeedLaw w hr
  set E : Set (EuclideanSpace ℝ (Fin w) × ℝ) := {p | drpHash w r p u = drpHash w r p v}
  have hset : {seeds : Fin K → EuclideanSpace ℝ (Fin w) × ℝ |
      dimPrefixCollides r seeds i hi u v} =
      Set.pi Set.univ fun k : Fin K => if k.1 < i then E else Set.univ := by
    ext seeds
    simp only [dimPrefixCollides, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, E]
    constructor
    · intro h k
      split_ifs with hk
      · exact h ⟨k.1, hk⟩
      · trivial
    · intro h t
      have hk := h (Fin.castLE hi t)
      simpa [t.2] using hk
  rw [hset, measureReal_def, Measure.pi_pi]
  have hprod : ∏ k : Fin K, drpSeedLaw w r (if k.1 < i then E else Set.univ) =
      drpSeedLaw w r E ^ i := by
    have h1 : ∀ k : Fin K, drpSeedLaw w r (if k.1 < i then E else Set.univ) =
        if k.1 < i then drpSeedLaw w r E else 1 := fun k => by
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have hcard : (Finset.univ.filter fun k : Fin K => k.1 < i).card = i := by
      have himg : Finset.univ.filter (fun k : Fin K => k.1 < i) =
          (Finset.univ : Finset (Fin i)).image (Fin.castLE hi) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk
          exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
        · rintro ⟨t, rfl⟩
          exact t.2
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hi),
        Finset.card_univ, Fintype.card_fin]
    exact hcard
  rw [hprod, ENNReal.toReal_pow, ← measureReal_def]
  congr 1
  exact measureCollisionProb_p2StableHash hr u v

/-- Multidimensional collision weight `W(a, b)` in a single repetition `rep` at prefix length `i`
(`main.tex:498-508`): the number of dimensions `f ∈ Fin D` in which `T_a^f` and `T_b^f` share
their length-`i` hash prefix. -/
noncomputable def repCollisionWeight {n D w K : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (rep : SingleRepSeeds w D K) (i : ℕ) (hi : i ≤ K)
    (a b : Fin (n - w + 1)) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin D =>
    dimPrefixCollides r (rep f) i hi
      (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))).card

/-- Multidimensional collision weight `W_{i,j}(a, b)` at prefix length `i` and repetition `j`
of Algorithm 1 (`main.tex:498-508`). -/
noncomputable def collisionWeight {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (s : HashSeeds w D K L) (i : ℕ) (hi : i ≤ K) (j : Fin L)
    (a b : Fin (n - w + 1)) : ℕ :=
  repCollisionWeight T hw r (s j) i hi a b

/-- Prefix nesting (`main.tex:968`): shorter prefixes yield at least as many colliding
dimensions. -/
theorem repCollisionWeight_anti_prefix {n D w K : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (rep : SingleRepSeeds w D K) {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ K)
    (a b : Fin (n - w + 1)) :
    repCollisionWeight T hw r rep i₂ hi₂ a b ≤
      repCollisionWeight T hw r rep i₁ (h12.trans hi₂) a b := by
  classical
  refine Finset.card_le_card fun f hf => ?_
  rw [Finset.mem_filter] at hf ⊢
  exact ⟨hf.1, dimPrefixCollides_anti h12 hi₂ hf.2⟩

/-- Prefix nesting for `collisionWeight` (`main.tex:968`). -/
theorem collisionWeight_anti_prefix {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (s : HashSeeds w D K L) {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ K) (j : Fin L)
    (a b : Fin (n - w + 1)) :
    collisionWeight T hw r s i₂ hi₂ j a b ≤
      collisionWeight T hw r s i₁ (h12.trans hi₂) j a b :=
  repCollisionWeight_anti_prefix T hw r (s j) h12 hi₂ a b

/-- Measurability of `{rep | d ≤ repCollisionWeight T hw r rep i hi a b}`. -/
theorem measurableSet_repCollisionWeight_ge {n D w K : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (i : ℕ) (hi : i ≤ K) (d : ℕ) (a b : Fin (n - w + 1)) :
    MeasurableSet {rep : SingleRepSeeds w D K | d ≤ repCollisionWeight T hw r rep i hi a b} := by
  classical
  have hset : {rep : SingleRepSeeds w D K | d ≤ repCollisionWeight T hw r rep i hi a b} =
      ⋃ F ∈ dimSubsets D d,
        ⋂ f ∈ F,
          (fun rep : SingleRepSeeds w D K => rep f) ⁻¹'
            {seeds | dimPrefixCollides r seeds i hi
              (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))} := by
    ext rep
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      mem_dimSubsets_iff, repCollisionWeight]
    constructor
    · intro hcard
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hcard
      refine ⟨F, hFcard, fun f hf => ?_⟩
      exact (Finset.mem_filter.mp (hFsub hf)).2
    · rintro ⟨F, hFcard, hF⟩
      rw [← hFcard]
      refine Finset.card_le_card fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ f, hF f hf⟩
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun F _ => Finset.measurableSet_biInter _ fun f _ => ?_
  exact measurable_pi_apply f (measurableSet_dimPrefixCollides r i hi _ _)

/-- Measurability of `{s | d ≤ collisionWeight T hw r s i hi j a b}`. -/
theorem measurableSet_collisionWeight_ge {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (i : ℕ) (hi : i ≤ K) (j : Fin L) (d : ℕ) (a b : Fin (n - w + 1)) :
    MeasurableSet {s : HashSeeds w D K L | d ≤ collisionWeight T hw r s i hi j a b} := by
  have hm := measurable_pi_apply (X := fun _ : Fin L => SingleRepSeeds w D K) j
    (measurableSet_repCollisionWeight_ge T hw r i hi d a b)
  exact hm

/-- Exact probability of simultaneous length-`i` prefix collision across all dimensions in a
fixed subset `F : Finset (Fin D)`. -/
theorem prob_singleRep_forall_mem {n D w K : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (i : ℕ) (hi : i ≤ K) (a b : Fin (n - w + 1)) (F : Finset (Fin D)) :
    (singleRepMeasure w r D K).real
        {rep | ∀ f ∈ F, dimPrefixCollides r (rep f) i hi
          (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))} =
      ∏ f ∈ F, drpCollisionProb r (subseqDimDist T w hw a b f) ^ i := by
  have := isProbabilityMeasure_drpSeedLaw w hr
  set μK : Measure (Fin K → EuclideanSpace ℝ (Fin w) × ℝ) :=
    Measure.pi fun _ : Fin K => drpSeedLaw w r
  have : IsProbabilityMeasure μK := Measure.pi.instIsProbabilityMeasure _
  set E : Fin D → Set (Fin K → EuclideanSpace ℝ (Fin w) × ℝ) := fun f =>
    {seeds | dimPrefixCollides r seeds i hi
      (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))}
  have hset : {rep : SingleRepSeeds w D K | ∀ f ∈ F, dimPrefixCollides r (rep f) i hi
      (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))} =
      Set.pi Set.univ fun f : Fin D => if f ∈ F then E f else Set.univ := by
    ext rep
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, E]
    constructor
    · intro h f
      split_ifs with hf
      · exact h f hf
      · trivial
    · intro h f hf
      simpa [hf] using h f
  rw [singleRepMeasure, hset, measureReal_def, Measure.pi_pi]
  have hprod : ∏ f : Fin D, μK (if f ∈ F then E f else Set.univ) =
      ∏ f ∈ F, μK (E f) := by
    have h1 : ∀ f : Fin D, μK (if f ∈ F then E f else Set.univ) =
        if f ∈ F then μK (E f) else 1 := fun f => by
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext f
    simp
  rw [hprod, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [← measureReal_def, subseqDimDist_eq_norm]
  exact prob_dimPrefixCollides hr i hi _ _

/-! ### Lemma 5.1 (`lem:collision-probability`, `main.tex:640-664`) -/

/-- Single-repetition form of **Lemma 5.1** (`lem:collision-probability`, `main.tex:640-664`):
`Pr[W(a, b) ≥ d] ≥ P(dist_d^max(T_a, T_b)) ^ (i * d)`. -/
theorem prob_singleRep_collisionWeight_ge_d {n D w K : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (i : ℕ) (hi : i ≤ K)
    (a b : Fin (n - w + 1)) :
    drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ (i * d) ≤
      (singleRepMeasure w r D K).real {rep | d ≤ repCollisionWeight T hw r rep i hi a b} := by
  classical
  have := isProbabilityMeasure_singleRepMeasure w hr D K
  set F := dimsD T w hw d hd a b
  have hsub : {rep : SingleRepSeeds w D K | ∀ f ∈ F, dimPrefixCollides r (rep f) i hi
      (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))} ⊆
      {rep : SingleRepSeeds w D K | d ≤ repCollisionWeight T hw r rep i hi a b} := by
    intro rep hrep
    simp only [Set.mem_ofPred_eq, repCollisionWeight] at hrep ⊢
    rw [← dimsD_card T w hw d hd a b]
    exact Finset.card_le_card fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ f, hrep f hf⟩
  have hmono := measureReal_mono (μ := singleRepMeasure w r D K) hsub
  rw [prob_singleRep_forall_mem T hw hr i hi a b F] at hmono
  refine le_trans ?_ hmono
  have hpow : drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ (i * d) =
      ∏ _f ∈ F, drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ i := by
    rw [Finset.prod_const, dimsD_card T w hw d hd a b, ← pow_mul]
  rw [hpow]
  gcongr with f hf
  · exact fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) i
  · exact p2StableProb_nonneg _ _
  · exact p2StableProb_anti hr (subseqDimDist_nonneg T w hw a b f)
      (subseqDimDist_le_distDMax T w hw d hd1 hd a b hf)

/-- **Lemma 5.1** (`lem:collision-probability`, `main.tex:640-664`): at outer-loop prefix length
`i ≤ K` and repetition `j` of Algorithm 1, any pair `(T_a, T_b)` has weight `W(a, b) ≥ d` with
probability at least `P(dist_d^max(T_a, T_b)) ^ (i * d)`. -/
theorem lemma_collision_probability {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (i : ℕ) (hi : i ≤ K) (j : Fin L)
    (a b : Fin (n - w + 1)) :
    drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ (i * d) ≤
      (momentiMeasure w r D K L).real {s | d ≤ collisionWeight T hw r s i hi j a b} := by
  have := isProbabilityMeasure_singleRepMeasure w hr D K
  set E : Set (SingleRepSeeds w D K) := {rep | d ≤ repCollisionWeight T hw r rep i hi a b}
  have hset : {s : HashSeeds w D K L | d ≤ collisionWeight T hw r s i hi j a b} =
      Set.pi Set.univ fun l : Fin L => if l = j then E else Set.univ := by
    ext s
    simp only [collisionWeight, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, E]
    constructor
    · intro h l
      split_ifs with hl
      · exact hl ▸ h
      · trivial
    · intro h
      simpa using h j
  have hprob : (momentiMeasure w r D K L).real {s | d ≤ collisionWeight T hw r s i hi j a b} =
      (singleRepMeasure w r D K).real E := by
    rw [momentiMeasure, hset, measureReal_def, Measure.pi_pi]
    simp only [apply_ite (singleRepMeasure w r D K), measure_univ, Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte, measureReal_def]
  rw [hprob]
  exact prob_singleRep_collisionWeight_ge_d T hw hr hd1 hd i hi a b

/-- Exact collision probability equality when `D = 1` and `d = 1`:
`Pr[W_{i,j}(a, b) ≥ 1] = P(dist_1^max(T_a, T_b)) ^ i`. -/
theorem prob_collisionWeight_ge_one_dim_one {n w K L : ℕ} (T : MultiTimeSeries n 1) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (i : ℕ) (hi : i ≤ K) (j : Fin L) (a b : Fin (n - w + 1)) :
    (momentiMeasure w r 1 K L).real {s | 1 ≤ collisionWeight T hw r s i hi j a b} =
      drpCollisionProb r (distDMax T w hw 1 le_rfl le_rfl a b) ^ i := by
  classical
  have := isProbabilityMeasure_singleRepMeasure w hr 1 K
  set E : Set (SingleRepSeeds w 1 K) := {rep | 1 ≤ repCollisionWeight T hw r rep i hi a b}
  have hE : E = {rep | ∀ f ∈ (Finset.univ : Finset (Fin 1)), dimPrefixCollides r (rep f) i hi
      (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))} := by
    ext rep
    simp only [E, Set.mem_ofPred_eq, repCollisionWeight, Finset.mem_univ, forall_const]
    constructor
    · intro hcard f
      rw [Fin.fin_one_eq_zero f]
      have hne : (Finset.univ.filter fun g : Fin 1 => dimPrefixCollides r (rep g) i hi
          (zNormalize (subseq (T g) w hw a)) (zNormalize (subseq (T g) w hw b))).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨g, hg⟩ := hne
      rw [Fin.fin_one_eq_zero g] at hg
      exact (Finset.mem_filter.mp hg).2
    · intro hall
      have heq : (Finset.univ.filter fun g : Fin 1 => dimPrefixCollides r (rep g) i hi
          (zNormalize (subseq (T g) w hw a)) (zNormalize (subseq (T g) w hw b))) = Finset.univ := by
        ext g; simp [hall g]
      rw [heq, Finset.card_univ, Fintype.card_fin]
  have hset : {s : HashSeeds w 1 K L | 1 ≤ collisionWeight T hw r s i hi j a b} =
      Set.pi Set.univ fun l : Fin L => if l = j then E else Set.univ := by
    ext s
    simp only [collisionWeight, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, E]
    constructor
    · intro h l; split_ifs with hl
      · exact hl ▸ h
      · trivial
    · intro h; simpa using h j
  rw [momentiMeasure, hset, measureReal_def, Measure.pi_pi]
  simp only [apply_ite (singleRepMeasure w r 1 K), measure_univ, Finset.prod_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← measureReal_def]
  rw [hE, prob_singleRep_forall_mem T hw hr i hi a b Finset.univ]
  have hF : dimsD T w hw 1 le_rfl a b = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [dimsD_card, Fintype.card_fin])
  have hdist : distDMax T w hw 1 le_rfl le_rfl a b = subseqDimDist T w hw a b 0 := by
    rw [distDMax_eq_distD_of_one, ← sum_dimsD_eq_distD T w hw 1 le_rfl a b, hF]
    simp
  rw [hdist]
  simp

/-! ### Algorithm 1 Iteration Order, Stopping Condition (`STOP`), and Lemma 5.2 (`lemma:stop`) -/

/-- Exact traversal order of Algorithm 1 (`main.tex:494-495`): outer loop `i` descends from `K`
to `1`, inner loop `j` ascends from `1` to `L`. -/
def IterLE (i₁ j₁ i₂ j₂ : ℕ) : Prop :=
  i₂ < i₁ ∨ (i₁ = i₂ ∧ j₁ ≤ j₂)

/-- Characterization of `IterLE`. -/
theorem iterLE_iff {i₁ j₁ i₂ j₂ : ℕ} :
    IterLE i₁ j₁ i₂ j₂ ↔ i₂ < i₁ ∨ (i₁ = i₂ ∧ j₁ ≤ j₂) := by
  rfl

/-- Reflexivity of `IterLE`. -/
theorem iterLE_refl (i j : ℕ) : IterLE i j i j :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Transitivity of `IterLE`. -/
theorem iterLE_trans {i₁ j₁ i₂ j₂ i₃ j₃ : ℕ}
    (h12 : IterLE i₁ j₁ i₂ j₂) (h23 : IterLE i₂ j₂ i₃ j₃) : IterLE i₁ j₁ i₃ j₃ := by
  rcases h12 with h1 | ⟨rfl, h1⟩ <;> rcases h23 with h2 | ⟨rfl, h2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr ⟨rfl, h1.trans h2⟩

/-- Totality of `IterLE`. -/
theorem iterLE_total (i₁ j₁ i₂ j₂ : ℕ) : IterLE i₁ j₁ i₂ j₂ ∨ IterLE i₂ j₂ i₁ j₁ := by
  rcases lt_trichotomy i₂ i₁ with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total j₁ j₂ with hj | hj
    · exact Or.inl (Or.inr ⟨h.symm, hj⟩)
    · exact Or.inr (Or.inr ⟨h, hj⟩)
  · exact Or.inr (Or.inl h)

/-- Explicit ordered list of all `(i, j)` iterations executed by Algorithm 1 (`i = K, …, 1`,
`j = 1, …, L`). -/
def iterSchedule (K L : ℕ) : List (ℕ × ℕ) :=
  ((List.range K).reverse.map (· + 1)).flatMap fun i =>
    (List.range L).map fun j => (i, j + 1)

/-- Membership characterization for `iterSchedule K L`. -/
theorem mem_iterSchedule_iff {K L i j : ℕ} :
    (i, j) ∈ iterSchedule K L ↔ (1 ≤ i ∧ i ≤ K) ∧ (1 ≤ j ∧ j ≤ L) := by
  simp only [iterSchedule, List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨i', ⟨a, ha, rfl⟩, b, hb, hpair⟩
    have hi : i = a + 1 := (Prod.mk.inj hpair).1.symm
    have hj : j = b + 1 := (Prod.mk.inj hpair).2.symm
    omega
  · rintro ⟨⟨hi1, hiK⟩, ⟨hj1, hjL⟩⟩
    exact ⟨i, ⟨i - 1, by omega, by omega⟩, j - 1, by omega, Prod.ext rfl (by omega)⟩

/-- The failure-probability upper bound evaluated by Algorithm 2 (`STOP`, `alg:stopping-condition`,
`main.tex:534-541`). -/
def stopBound (p : ℝ) (K L i j : ℕ) : ℝ :=
  if i = K then (1 - p ^ i) ^ j else (1 - p ^ i) ^ j * (1 - p ^ (i + 1)) ^ (L - j)

/-- Stopping predicate `STOP(p, K, L, i, j, δ)` (`main.tex:530-542`). -/
def stopCond (p : ℝ) (K L i j : ℕ) (δ : ℝ) : Prop :=
  stopBound p K L i j ≤ δ

/-- `stopBound` is antitone in the per-repetition collision probability `p ∈ [0, 1]`. -/
theorem stopBound_anti_prob {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1)
    (K L i j : ℕ) :
    stopBound p₂ K L i j ≤ stopBound p₁ K L i j := by
  have hpow : ∀ n : ℕ, 0 ≤ 1 - p₂ ^ n ∧ 1 - p₂ ^ n ≤ 1 - p₁ ^ n := fun n =>
    ⟨sub_nonneg.mpr (pow_le_one₀ (hp₁.trans h12) hp₂),
     sub_le_sub_left (pow_le_pow_left₀ hp₁ h12 n) 1⟩
  unfold stopBound
  split_ifs
  · exact pow_le_pow_left₀ (hpow i).1 (hpow i).2 j
  · exact mul_le_mul (pow_le_pow_left₀ (hpow i).1 (hpow i).2 j)
      (pow_le_pow_left₀ (hpow (i + 1)).1 (hpow (i + 1)).2 (L - j))
      (pow_nonneg (hpow (i + 1)).1 _) (pow_nonneg ((hpow i).1.trans (hpow i).2) _)

/-- `stopBound` is non-increasing along Algorithm 1's iteration order `IterLE`. -/
theorem stopBound_anti_iter {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {K L i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : i₁ ≤ K) (hj₁ : j₁ ≤ L) (hj₂ : j₂ ≤ L) (hle : IterLE i₁ j₁ i₂ j₂) :
    stopBound p K L i₂ j₂ ≤ stopBound p K L i₁ j₁ := by
  have h1m : ∀ n : ℕ, 0 ≤ 1 - p ^ n ∧ 1 - p ^ n ≤ 1 := fun n =>
    ⟨sub_nonneg.mpr (pow_le_one₀ hp0 hp1), sub_le_self 1 (pow_nonneg hp0 n)⟩
  have hstep : ∀ n : ℕ, 1 - p ^ n ≤ 1 - p ^ (n + 1) := fun n =>
    sub_le_sub_left (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hp0 n) hp1) 1
  have hmono_pow : ∀ {a b : ℕ}, a ≤ b → 1 - p ^ a ≤ 1 - p ^ b := fun hab =>
    sub_le_sub_left (pow_le_pow_of_le_one hp0 hp1 hab) 1
  rcases hle with hlt | ⟨rfl, hj⟩
  · -- Case `i₂ < i₁`: bounded via `(1 - p ^ i₁) ^ L`.
    have hi₂_ne : i₂ ≠ K := by omega
    have hhi : stopBound p K L i₂ j₂ ≤ (1 - p ^ (i₂ + 1)) ^ L := by
      rw [stopBound, ite_eq_right hi₂_ne]
      have h1 : (1 - p ^ i₂) ^ j₂ ≤ (1 - p ^ (i₂ + 1)) ^ j₂ :=
        pow_le_pow_left₀ (h1m i₂).1 (hstep i₂) j₂
      calc (1 - p ^ i₂) ^ j₂ * (1 - p ^ (i₂ + 1)) ^ (L - j₂)
          ≤ (1 - p ^ (i₂ + 1)) ^ j₂ * (1 - p ^ (i₂ + 1)) ^ (L - j₂) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (h1m (i₂ + 1)).1 _)
        _ = (1 - p ^ (i₂ + 1)) ^ (j₂ + (L - j₂)) := (pow_add _ _ _).symm
        _ = (1 - p ^ (i₂ + 1)) ^ L := by rw [Nat.add_sub_of_le hj₂]
    have hmid : (1 - p ^ (i₂ + 1)) ^ L ≤ (1 - p ^ i₁) ^ L :=
      pow_le_pow_left₀ (h1m (i₂ + 1)).1 (hmono_pow (by omega)) L
    have hlo : (1 - p ^ i₁) ^ L ≤ stopBound p K L i₁ j₁ := by
      unfold stopBound
      split_ifs
      · exact pow_le_pow_of_le_one (h1m i₁).1 (h1m i₁).2 hj₁
      · have hsplit : (1 - p ^ i₁) ^ L = (1 - p ^ i₁) ^ j₁ * (1 - p ^ i₁) ^ (L - j₁) := by
          rw [← pow_add, Nat.add_sub_of_le hj₁]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (h1m i₁).1 (hstep i₁) (L - j₁)) (pow_nonneg (h1m i₁).1 _)
    exact hhi.trans (hmid.trans hlo)
  · -- Case `i₁ = i₂` and `j₁ ≤ j₂`.
    unfold stopBound
    split_ifs
    · exact pow_le_pow_of_le_one (h1m i₁).1 (h1m i₁).2 hj
    · have h1 : (1 - p ^ i₁) ^ j₂ = (1 - p ^ i₁) ^ j₁ * (1 - p ^ i₁) ^ (j₂ - j₁) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      have h2 : (1 - p ^ (i₁ + 1)) ^ (L - j₁) =
          (1 - p ^ (i₁ + 1)) ^ (j₂ - j₁) * (1 - p ^ (i₁ + 1)) ^ (L - j₂) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h1, h2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (h1m i₁).1 _)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (h1m i₁).1 (hstep i₁) (j₂ - j₁)) (pow_nonneg (h1m (i₁ + 1)).1 _)

/-- Failure event up to and including iteration `(i, j)` of Algorithm 1: pair `(a, b)` has
`W(a, b) < d` in every iteration `(i', r)` executed up to `(i, j)`. -/
def missedUpTo {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ) (d : ℕ)
    (s : HashSeeds w D K L) (i : ℕ) (j : ℕ) (a b : Fin (n - w + 1)) : Prop :=
  ∀ (i' : ℕ) (hi' : i' ≤ K) (l : Fin L), 1 ≤ i' → IterLE i' (l.1 + 1) i j →
    collisionWeight T hw r s i' hi' l a b < d

/-- Monotonicity of `missedUpTo`: missing up to a later iteration implies missing up to every
earlier iteration. -/
theorem missedUpTo_mono_iter {n D w K L : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n} {r : ℝ}
    {d : ℕ} {s : HashSeeds w D K L} {i₁ j₁ i₂ j₂ : ℕ} (hle : IterLE i₁ j₁ i₂ j₂)
    {a b : Fin (n - w + 1)} (h : missedUpTo T hw r d s i₂ j₂ a b) :
    missedUpTo T hw r d s i₁ j₁ a b :=
  fun i' hi' l hi'1 hstep => h i' hi' l hi'1 (iterLE_trans hstep hle)

/-- Exact prefix-nesting characterization of `missedUpTo` as a product box across the `L`
independent repetitions (`main.tex:696-700`). -/
theorem missedUpTo_iff_box {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (s : HashSeeds w D K L) {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K)
    (a b : Fin (n - w + 1)) :
    missedUpTo T hw r d s i j a b ↔
      (∀ l : Fin L, l.1 < j → collisionWeight T hw r s i hiK l a b < d) ∧
      (∀ (hi_lt : i < K) (l : Fin L), j ≤ l.1 →
        collisionWeight T hw r s (i + 1) (by omega) l a b < d) := by
  constructor
  · intro h
    refine ⟨fun l hl => h i hiK l hi1 (Or.inr ⟨rfl, by omega⟩),
      fun hi_lt l _ => h (i + 1) (by omega) l (by omega) (Or.inl (by omega))⟩
  · rintro ⟨h1, h2⟩ i' hi' l hi'1 hstep
    rcases hstep with hlt | ⟨rfl, hj⟩
    · have hi_lt : i < K := by omega
      have hanti := collisionWeight_anti_prefix T hw r s (show i + 1 ≤ i' by omega) hi' l a b
      by_cases hl : l.1 < j
      · have hanti2 := collisionWeight_anti_prefix T hw r s (show i ≤ i' by omega) hi' l a b
        exact lt_of_le_of_lt hanti2 (h1 l hl)
      · exact lt_of_le_of_lt hanti (h2 hi_lt l (by omega))
    · exact h1 l (by omega)

/-- Measurability of `{s | missedUpTo T hw r d s i j a b}`. -/
theorem measurableSet_missedUpTo {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) (a b : Fin (n - w + 1)) :
    MeasurableSet {s : HashSeeds w D K L | missedUpTo T hw r d s i j a b} := by
  have hset : {s : HashSeeds w D K L | missedUpTo T hw r d s i j a b} =
      (⋂ l : Fin L, ⋂ (_ : l.1 < j),
        {s | d ≤ collisionWeight T hw r s i hiK l a b}ᶜ) ∩
      (⋂ (hi_lt : i < K), ⋂ l : Fin L, ⋂ (_ : j ≤ l.1),
        {s | d ≤ collisionWeight T hw r s (i + 1) (by omega) l a b}ᶜ) := by
    ext s
    simp only [Set.mem_ofPred_eq, missedUpTo_iff_box T hw r d s hi1 hiK a b,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, not_le]
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      (measurableSet_collisionWeight_ge T hw r i hiK l d a b).compl
  · exact MeasurableSet.iInter fun hi_lt => MeasurableSet.iInter fun l =>
      MeasurableSet.iInter fun _ =>
        (measurableSet_collisionWeight_ge T hw r (i + 1) (by omega) l d a b).compl

/-- **Lemma 5.2** (`lemma:stop`, `main.tex:674-700`): with `p = P(dist_d^max(T_a, T_b)) ^ d`,
at outer iteration `i ∈ [1, K]` and inner iteration `j ∈ [0, L]` of Algorithm 1, the probability
that `W(a, b) < d` in all iterations up to and including `(i, j)` is at most
`(1 - p ^ i) ^ j` if `i = K`, and `(1 - p ^ i) ^ j * (1 - p ^ (i + 1)) ^ (L - j)` otherwise. -/
theorem lemma_stop {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D)
    {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) (hjL : j ≤ L) (a b : Fin (n - w + 1)) :
    (momentiMeasure w r D K L).real {s | missedUpTo T hw r d s i j a b} ≤
      stopBound (drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ d) K L i j := by
  have := isProbabilityMeasure_singleRepMeasure w hr D K
  set μR := singleRepMeasure w r D K
  set p : ℝ := drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ d
  have hp_nonneg : 0 ≤ p := pow_nonneg (p2StableProb_nonneg _ _) d
  have hp_le_one : p ≤ 1 := pow_le_one₀ (p2StableProb_nonneg _ _)
    (p2StableProb_le_one hr (distDMax_nonneg T w hw d hd1 hd a b))
  have hrep_bound : ∀ (m : ℕ) (hm : m ≤ K),
      μR.real {rep | repCollisionWeight T hw r rep m hm a b < d} ≤ 1 - p ^ m := by
    intro m hm
    have hmeas := measurableSet_repCollisionWeight_ge T hw r m hm d a b
    have hcompl : {rep : SingleRepSeeds w D K | repCollisionWeight T hw r rep m hm a b < d} =
        {rep | d ≤ repCollisionWeight T hw r rep m hm a b}ᶜ := by
      ext rep; simp [not_le]
    rw [hcompl, probReal_compl_eq_one_sub hmeas]
    have hlem := prob_singleRep_collisionWeight_ge_d T hw hr hd1 hd m hm a b
    have hpow : p ^ m = drpCollisionProb r (distDMax T w hw d hd1 hd a b) ^ (m * d) := by
      simp only [p, ← pow_mul, mul_comm]
    linarith
  have hcard_lt : (Finset.univ.filter fun l : Fin L => l.1 < j).card = j := by
    have himg : Finset.univ.filter (fun l : Fin L => l.1 < j) =
        (Finset.univ : Finset (Fin j)).image (Fin.castLE hjL) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hl; exact ⟨⟨l.1, hl⟩, Fin.ext rfl⟩
      · rintro ⟨t, rfl⟩; exact t.2
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hjL),
      Finset.card_univ, Fintype.card_fin]
  have hcard_ge : (Finset.univ.filter fun l : Fin L => ¬ l.1 < j).card = L - j := by
    have hcomp : Finset.univ.filter (fun l : Fin L => ¬ l.1 < j) =
        (Finset.univ.filter fun l : Fin L => l.1 < j)ᶜ := by
      ext l; simp
    rw [hcomp, Finset.card_compl, Fintype.card_fin, hcard_lt]
  by_cases hi_eq : i = K
  · -- Case `i = K`.
    set E : Set (SingleRepSeeds w D K) := {rep | repCollisionWeight T hw r rep i hiK a b < d}
    have hset : {s : HashSeeds w D K L | missedUpTo T hw r d s i j a b} =
        Set.pi Set.univ fun l : Fin L => if l.1 < j then E else Set.univ := by
      ext s
      rw [Set.mem_ofPred_eq, missedUpTo_iff_box T hw r d s hi1 hiK a b]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, E, collisionWeight]
      constructor
      · rintro ⟨h1, _⟩ l; split_ifs with hl
        · exact h1 l hl
        · trivial
      · intro h
        refine ⟨fun l hl => by simpa [hl] using h l, fun hi_lt => absurd hi_eq hi_lt.ne⟩
    rw [momentiMeasure, hset, measureReal_def, Measure.pi_pi]
    have hprod : ∏ l : Fin L, μR (if l.1 < j then E else Set.univ) = μR E ^ j := by
      have h1 : ∀ l : Fin L, μR (if l.1 < j then E else Set.univ) =
          if l.1 < j then μR E else 1 := fun l => by split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard_lt]
    rw [hprod, ENNReal.toReal_pow, ← measureReal_def, stopBound, ite_eq_left hi_eq]
    exact pow_le_pow_left₀ measureReal_nonneg (hrep_bound i hiK) j
  · -- Case `i < K`.
    have hi_lt : i < K := lt_of_le_of_ne hiK hi_eq
    set E₁ : Set (SingleRepSeeds w D K) := {rep | repCollisionWeight T hw r rep i hiK a b < d}
    set E₂ : Set (SingleRepSeeds w D K) :=
      {rep | repCollisionWeight T hw r rep (i + 1) (by omega) a b < d}
    have hset : {s : HashSeeds w D K L | missedUpTo T hw r d s i j a b} =
        Set.pi Set.univ fun l : Fin L => if l.1 < j then E₁ else E₂ := by
      ext s
      rw [Set.mem_ofPred_eq, missedUpTo_iff_box T hw r d s hi1 hiK a b]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, E₁, E₂, collisionWeight]
      constructor
      · rintro ⟨h1, h2⟩ l
        split_ifs with hl
        · exact h1 l hl
        · exact h2 hi_lt l (by omega)
      · intro h
        refine ⟨fun l hl => by simpa [hl] using h l, fun _ l hl => ?_⟩
        have hnot : ¬ l.1 < j := by omega
        simpa [hnot] using h l
    rw [momentiMeasure, hset, measureReal_def, Measure.pi_pi]
    have hprod : ∏ l : Fin L, μR (if l.1 < j then E₁ else E₂) =
        μR E₁ ^ j * μR E₂ ^ (L - j) := by
      have h1 : ∀ l : Fin L, μR (if l.1 < j then E₁ else E₂) =
          if l.1 < j then μR E₁ else μR E₂ := fun l => by split_ifs <;> rfl
      simp_rw [h1]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_lt, hcard_ge]
    rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ← measureReal_def, ← measureReal_def, stopBound, ite_eq_right hi_eq]
    exact mul_le_mul
      (pow_le_pow_left₀ measureReal_nonneg (hrep_bound i hiK) j)
      (pow_le_pow_left₀ measureReal_nonneg (hrep_bound (i + 1) (by omega)) (L - j))
      (pow_nonneg measureReal_nonneg _)
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp_nonneg hp_le_one)) _)

/-! ### Executable Model of Algorithm 1 (`MOMENTI`, `alg:emitaggr`) -/

/-- The set of valid subsequence pairs that collided with weight `≥ d` at least once up to and
including iteration `(i, j)` (`main.tex:494-518`). -/
noncomputable def seenUpTo {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (ε : ℝ) (s : HashSeeds w D K L) (i j : ℕ) : Finset (SubseqPair n w) := by
  classical
  exact (validPairs n w ε).filter fun p => ¬ missedUpTo T hw r d s i j p.fst p.snd

/-- Membership characterization for `seenUpTo`. -/
theorem mem_seenUpTo_iff {n D w K L : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n} {r : ℝ}
    {d : ℕ} {ε : ℝ} {s : HashSeeds w D K L} {i j : ℕ} {p : SubseqPair n w} :
    p ∈ seenUpTo T hw r d ε s i j ↔
      p ∈ validPairs n w ε ∧ ¬ missedUpTo T hw r d s i j p.fst p.snd := by
  classical
  simp [seenUpTo]

/-- `seenUpTo` is a subset of `validPairs`. -/
theorem seenUpTo_subset_validPairs {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (s : HashSeeds w D K L) (i j : ℕ) :
    seenUpTo T hw r d ε s i j ⊆ validPairs n w ε := by
  classical
  exact Finset.filter_subset _ _

/-- `seenUpTo` is monotonically growing along Algorithm 1's traversal order `IterLE`. -/
theorem seenUpTo_mono_iter {n D w K L : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n} {r : ℝ}
    {d : ℕ} {ε : ℝ} {s : HashSeeds w D K L} {i₁ j₁ i₂ j₂ : ℕ} (hle : IterLE i₁ j₁ i₂ j₂) :
    seenUpTo T hw r d ε s i₁ j₁ ⊆ seenUpTo T hw r d ε s i₂ j₂ := by
  intro p hp
  rw [mem_seenUpTo_iff] at hp ⊢
  exact ⟨hp.1, fun hmiss => hp.2 (missedUpTo_mono_iter hle hmiss)⟩

/-- Stopping condition at iteration `(i, j)` of Algorithm 1 (`main.tex:519-520`): the priority
queue `TOP` contains `k` pairs and `STOP(TOP.max(), i, j, δ)` holds. -/
def stopsAt {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ) (d : ℕ) (ε : ℝ)
    (score : SubseqPair n w → ℝ) (stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) (i j : ℕ) : Prop :=
  ∃ hne : (topKSet score (seenUpTo T hw r d ε s i j) k).Nonempty,
    (topKSet score (seenUpTo T hw r d ε s i j) k).card = k ∧
    stopCond (stopProb (topKMax score (seenUpTo T hw r d ε s i j) k hne)) K L i j δ

/-- Auxiliary loop executor following `iterSchedule K L` in exact Algorithm 1 order, returning
`TOP` at the first iteration where `stopsAt` holds and falling back to the exact top-`k` set on
line 23 (`main.tex:523`) if the loop finishes without stopping. -/
noncomputable def momentiRunAux {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (ε : ℝ) (score : SubseqPair n w → ℝ) (stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) : List (ℕ × ℕ) → Finset (SubseqPair n w)
  | [] => topKSet score (validPairs n w ε) k
  | (i, j) :: rest => by
    classical
    exact if stopsAt T hw r d ε score stopProb k δ s i j then
      topKSet score (seenUpTo T hw r d ε s i j) k
    else
      momentiRunAux T hw r d ε score stopProb k δ s rest

/-- Full execution of **Algorithm 1 (`MOMENTI`, `alg:emitaggr`, `main.tex:482-526`)**
parameterized by the candidate ranking score `score` and stopping-rule collision probability
`stopProb`. -/
noncomputable def momentiRun {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (ε : ℝ) (score : SubseqPair n w → ℝ) (stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) : Finset (SubseqPair n w) :=
  momentiRunAux T hw r d ε score stopProb k δ s (iterSchedule K L)

/-- Literal Algorithm 1 + Algorithm 2 (`alg:emitaggr` + `alg:stopping-condition`): ranks `TOP` by
`dist_d` and evaluates `STOP` using `p = P(dist_d^max) ^ d`. -/
noncomputable def momentiRunLiteral {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) : Finset (SubseqPair n w) :=
  momentiRun T hw r d ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d)
    k δ s

/-- Repaired Algorithm 1 + Algorithm 2 for general `1 ≤ d ≤ D`: ranks `TOP` by `dist_d` and
evaluates `STOP` using `p = P(dist_d) ^ d` (valid since `dist_d^max ≤ dist_d`). -/
noncomputable def momentiRunRepaired {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (hd : d ≤ D) (ε : ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) : Finset (SubseqPair n w) :=
  momentiRun T hw r d ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distD T w hw d hd p.fst p.snd) ^ d)
    k δ s

/-- Structural characterization of `momentiRunAux`: either it stops at some `(i, j) ∈ sched`
where `stopsAt` holds and returns `topKSet score (seenUpTo ... i j) k`, or it falls back to
`topKSet score (validPairs n w ε) k`. -/
theorem momentiRunAux_cases {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (ε : ℝ) (score : SubseqPair n w → ℝ) (stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) (sched : List (ℕ × ℕ)) :
    (∃ i j, (i, j) ∈ sched ∧ stopsAt T hw r d ε score stopProb k δ s i j ∧
        momentiRunAux T hw r d ε score stopProb k δ s sched =
          topKSet score (seenUpTo T hw r d ε s i j) k) ∨
      momentiRunAux T hw r d ε score stopProb k δ s sched =
        topKSet score (validPairs n w ε) k := by
  induction sched with
  | nil => exact Or.inr rfl
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    classical
    by_cases hstop : stopsAt T hw r d ε score stopProb k δ s i j
    · refine Or.inl ⟨i, j, List.mem_cons_self .., hstop, ?_⟩
      simp [momentiRunAux, hstop]
    · rcases ih with ⟨i', j', hmem, hstop', heq⟩ | heq
      · refine Or.inl ⟨i', j', List.mem_cons_of_mem _ hmem, hstop', ?_⟩
        simpa [momentiRunAux, hstop] using heq
      · refine Or.inr ?_
        simpa [momentiRunAux, hstop] using heq

/-- If `momentiRunAux` stops at `(i, j)` in `iterSchedule K L`, it returns
`topKSet score (seenUpTo ... i' j') k` for some stopping iteration `(i', j') ∈ iterSchedule K L`. -/
theorem momentiRun_eq_of_stopsAt_last {n D w K L : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n}
    {r : ℝ} {d : ℕ} {ε : ℝ} {score stopProb : SubseqPair n w → ℝ} {k : ℕ} {δ : ℝ}
    {s : HashSeeds w D K L} {i j : ℕ}
    (hmem : (i, j) ∈ iterSchedule K L) (hstop : stopsAt T hw r d ε score stopProb k δ s i j) :
    ∃ i' j', (i', j') ∈ iterSchedule K L ∧ stopsAt T hw r d ε score stopProb k δ s i' j' ∧
      momentiRun T hw r d ε score stopProb k δ s =
        topKSet score (seenUpTo T hw r d ε s i' j') k := by
  have haux : ∀ sched : List (ℕ × ℕ),
      (∃ a b, (a, b) ∈ sched ∧ stopsAt T hw r d ε score stopProb k δ s a b) →
      ∃ i' j', (i', j') ∈ sched ∧ stopsAt T hw r d ε score stopProb k δ s i' j' ∧
        momentiRunAux T hw r d ε score stopProb k δ s sched =
          topKSet score (seenUpTo T hw r d ε s i' j') k := by
    intro sched
    induction sched with
    | nil => rintro ⟨a, b, h, _⟩; simp at h
    | cons ab rest ih =>
      rintro ⟨a, b, hab, hst⟩
      rcases ab with ⟨a₀, b₀⟩
      classical
      by_cases h0 : stopsAt T hw r d ε score stopProb k δ s a₀ b₀
      · exact ⟨a₀, b₀, List.mem_cons_self .., h0, by simp [momentiRunAux, h0]⟩
      · have hrest : (a, b) ∈ rest := by
          rcases List.mem_cons.mp hab with heq | hmem'
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact absurd hst h0
          · exact hmem'
        obtain ⟨i', j', hi'm, hi's, hi'eq⟩ := ih ⟨a, b, hrest, hst⟩
        exact ⟨i', j', List.mem_cons_of_mem _ hi'm, hi's, by simpa [momentiRunAux, h0] using hi'eq⟩
  exact haux (iterSchedule K L) ⟨i, j, hmem, hstop⟩

/-! ### Semantic API Lemmas for Downstream Correctness and Complexity Modules -/

/-- `iterSchedule K L` is pairwise ordered by `IterLE`. -/
theorem pairwise_iterSchedule (K L : ℕ) :
    (iterSchedule K L).Pairwise (fun p q => IterLE p.1 p.2 q.1 q.2) := by
  have hrow : ∀ i : ℕ, ((List.range L).map fun j => (i, j + 1)).Pairwise
      (fun p q => IterLE p.1 p.2 q.1 q.2) := by
    intro i
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {a b} hab => ?_
    exact Or.inr ⟨rfl, by omega⟩
  have hrev : ((List.range K).reverse.map (· + 1)).Pairwise (fun a b => b < a) := by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact List.pairwise_lt_range.imp fun h => by omega
  rw [iterSchedule, List.pairwise_flatMap]
  refine ⟨fun i _ => hrow i, ?_⟩
  refine hrev.imp fun {a b} hab => ?_
  intro p hp q hq
  simp only [List.mem_map, List.mem_range] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, rfl⟩ := hq
  exact Or.inl hab

/-- Characterization of `IterLE` when the outer prefix indices coincide. -/
theorem iterLE_of_eq {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) : IterLE i j₁ i j₂ :=
  Or.inr ⟨rfl, hj⟩

/-- `stopBound` at the top prefix length `i = K`. -/
theorem stopBound_top (p : ℝ) (K L j : ℕ) :
    stopBound p K L K j = (1 - p ^ K) ^ j := by
  rw [stopBound, ite_eq_left rfl]

/-- Characterization of `stopCond`. -/
theorem stopCond_iff {p : ℝ} {K L i j : ℕ} {δ : ℝ} :
    stopCond p K L i j δ ↔ stopBound p K L i j ≤ δ :=
  Iff.rfl

/-- Characterization of `stopsAt`. -/
theorem stopsAt_iff {n D w K L : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n} {r : ℝ}
    {d : ℕ} {ε : ℝ} {score stopProb : SubseqPair n w → ℝ} {k : ℕ} {δ : ℝ}
    {s : HashSeeds w D K L} {i j : ℕ} :
    stopsAt T hw r d ε score stopProb k δ s i j ↔
      ∃ hne : (topKSet score (seenUpTo T hw r d ε s i j) k).Nonempty,
        (topKSet score (seenUpTo T hw r d ε s i j) k).card = k ∧
        stopCond (stopProb (topKMax score (seenUpTo T hw r d ε s i j) k hne)) K L i j δ :=
  Iff.rfl

/-- Unfolding `momentiRun` to `momentiRunAux` on `iterSchedule K L`. -/
theorem momentiRun_eq_aux {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) :
    momentiRun T hw r d ε score stopProb k δ s =
      momentiRunAux T hw r d ε score stopProb k δ s (iterSchedule K L) := by
  rfl

/-- Base case of `momentiRunAux` on the empty schedule (line-23 fallback). -/
theorem momentiRunAux_nil {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) :
    momentiRunAux T hw r d ε score stopProb k δ s [] = topKSet score (validPairs n w ε) k := by
  rfl

/-- Step case of `momentiRunAux` when `stopsAt` holds at `(i, j)`. -/
theorem momentiRunAux_cons_of_stopsAt {n D w K L : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n}
    {r : ℝ} {d : ℕ} {ε : ℝ} {score stopProb : SubseqPair n w → ℝ} {k : ℕ} {δ : ℝ}
    {s : HashSeeds w D K L} {i j : ℕ} {rest : List (ℕ × ℕ)}
    (hst : stopsAt T hw r d ε score stopProb k δ s i j) :
    momentiRunAux T hw r d ε score stopProb k δ s ((i, j) :: rest) =
      topKSet score (seenUpTo T hw r d ε s i j) k := by
  classical
  simp [momentiRunAux, hst]

/-- Step case of `momentiRunAux` when `stopsAt` fails at `(i, j)`. -/
theorem momentiRunAux_cons_of_not_stopsAt {n D w K L : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n}
    {r : ℝ} {d : ℕ} {ε : ℝ} {score stopProb : SubseqPair n w → ℝ} {k : ℕ} {δ : ℝ}
    {s : HashSeeds w D K L} {i j : ℕ} {rest : List (ℕ × ℕ)}
    (hst : ¬ stopsAt T hw r d ε score stopProb k δ s i j) :
    momentiRunAux T hw r d ε score stopProb k δ s ((i, j) :: rest) =
      momentiRunAux T hw r d ε score stopProb k δ s rest := by
  classical
  simp [momentiRunAux, hst]

/-- Equation relating `momentiRunLiteral` to `momentiRun`. -/
theorem momentiRunLiteral_eq {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) :
    momentiRunLiteral T hw r d hd1 hd ε k δ s =
      momentiRun T hw r d ε
        (fun p => distD T w hw d hd p.fst p.snd)
        (fun p => drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d)
        k δ s := by
  rfl

/-- Equation relating `momentiRunRepaired` to `momentiRun`. -/
theorem momentiRunRepaired_eq {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (hd : d ≤ D) (ε : ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) :
    momentiRunRepaired T hw r d hd ε k δ s =
      momentiRun T hw r d ε
        (fun p => distD T w hw d hd p.fst p.snd)
        (fun p => drpCollisionProb r (distD T w hw d hd p.fst p.snd) ^ d)
        k δ s := by
  rfl

/-- Exact miss probability for a 2-dimensional pair (`D = 2, d = 2, K = 1`) whose 0-th dimension
subsequences have identical z-normalization: over `L` repetitions, the pair fails to reach
weight `2` with probability `(1 - P(dist(T_a^1, T_b^1))) ^ L`. -/
theorem prob_missedUpTo_dim2_of_dim0_eq {n w L : ℕ} (T : MultiTimeSeries n 2) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (a b : Fin (n - w + 1))
    (h0eq : zNormalize (subseq (T 0) w hw b) = zNormalize (subseq (T 0) w hw a)) :
    (momentiMeasure w r 2 1 L).real {s | missedUpTo T hw r 2 s 1 L a b} =
      (1 - drpCollisionProb r (subseqDimDist T w hw a b 1)) ^ L := by
  have := isProbabilityMeasure_singleRepMeasure w hr 2 1
  set E₁ : Set (SingleRepSeeds w 2 1) :=
    {rep | ¬ dimPrefixCollides r (rep 1) 1 le_rfl
      (zNormalize (subseq (T 1) w hw a)) (zNormalize (subseq (T 1) w hw b))}
  have hrep_iff : ∀ rep : SingleRepSeeds w 2 1,
      repCollisionWeight T hw r rep 1 le_rfl a b < 2 ↔ rep ∈ E₁ := by
    intro rep
    classical
    simp only [repCollisionWeight, E₁, Set.mem_ofPred_eq]
    have h0 : dimPrefixCollides r (rep 0) 1 le_rfl
        (zNormalize (subseq (T 0) w hw a)) (zNormalize (subseq (T 0) w hw b)) := by
      intro t; rw [h0eq]
    by_cases h1 : dimPrefixCollides r (rep 1) 1 le_rfl
        (zNormalize (subseq (T 1) w hw a)) (zNormalize (subseq (T 1) w hw b))
    · have hall : (Finset.univ.filter fun f : Fin 2 => dimPrefixCollides r (rep f) 1 le_rfl
          (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))) = Finset.univ := by
        ext f; fin_cases f <;> simp [h0, h1]
      rw [hall, Finset.card_univ, Fintype.card_fin]
      simp [h1]
    · have hfilt : (Finset.univ.filter fun f : Fin 2 => dimPrefixCollides r (rep f) 1 le_rfl
          (zNormalize (subseq (T f) w hw a)) (zNormalize (subseq (T f) w hw b))) = {0} := by
        ext f; fin_cases f <;> simp [h0, h1]
      rw [hfilt, Finset.card_singleton]
      simp [h1]
  have hA_eq : {s : HashSeeds w 2 1 L | missedUpTo T hw r 2 s 1 L a b} =
      Set.pi Set.univ fun _ : Fin L => E₁ := by
    ext s
    rw [Set.mem_ofPred_eq, missedUpTo_iff_box T hw r 2 s le_rfl le_rfl]
    simp only [lt_self_iff_false, IsEmpty.forall_iff, and_true, Set.mem_pi, Set.mem_univ,
      true_implies, collisionWeight]
    constructor
    · intro h l; exact (hrep_iff (s l)).mp (h l l.2)
    · intro h l _; exact (hrep_iff (s l)).mpr (h l)
  have hμE₁ : (singleRepMeasure w r 2 1).real E₁ =
      1 - drpCollisionProb r (subseqDimDist T w hw a b 1) := by
    have hmeas1 : MeasurableSet {rep : SingleRepSeeds w 2 1 |
        dimPrefixCollides r (rep 1) 1 le_rfl
          (zNormalize (subseq (T 1) w hw a)) (zNormalize (subseq (T 1) w hw b))} := by
      have hm := measurable_pi_apply (X := fun _ : Fin 2 => Fin 1 → EuclideanSpace ℝ (Fin w) × ℝ)
        (1 : Fin 2) (measurableSet_dimPrefixCollides r 1 le_rfl
          (zNormalize (subseq (T 1) w hw a)) (zNormalize (subseq (T 1) w hw b)))
      exact hm
    have hcompl1 : E₁ = {rep : SingleRepSeeds w 2 1 |
        dimPrefixCollides r (rep 1) 1 le_rfl
          (zNormalize (subseq (T 1) w hw a)) (zNormalize (subseq (T 1) w hw b))}ᶜ := rfl
    rw [hcompl1, probReal_compl_eq_one_sub hmeas1]
    have hprob1 := prob_singleRep_forall_mem T hw hr 1 le_rfl a b ({1} : Finset (Fin 2))
    simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton, pow_one] at hprob1
    rw [hprob1]
  rw [hA_eq, measureReal_def, momentiMeasure, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def, hμE₁]

end Papers.arxiv_2502_14446
