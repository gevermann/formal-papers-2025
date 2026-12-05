module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnús M. Halldórsson, Nicolaos Matsakis,
   Pavel Veselý, "Streaming Diameter of High-Dimensional Points", arXiv:2505.16720,
   https://arxiv.org/abs/2505.16720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16720.Applications
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coreset-Based Streaming Lower Bounds (Section 5, Theorem 10 of arXiv:2505.16720)

This module formalizes the coreset-based streaming model and **Theorem 10** from Section 5 of
Halldórsson, Matsakis, and Veselý (`arXiv:2505.16720`):

* `IsCoresetFNAlgorithm` and `IsCoresetFPAlgorithm`: formalize the coreset-based streaming model
  over `Cslib.Streaming.Algorithm`, where at most `s` input points are stored in memory, deleted
  points can never be retrieved (`stored (update st p) ⊆ insert p (stored st)`), and outputs on
  nonempty streams must belong to the currently stored points.
* `gbcFNStreamingAlg_isCoreset` and `gbcFPStreamingAlg_isCoreset`: show that the Guarded Ball
  Cover algorithms from Section 4 satisfy the coreset-based model (joint non-vacuity).
* **Theorem 10** (`coreset_fn_space_lower_bound`, `coreset_fp_space_lower_bound`,
  `coreset_streaming_lower_bound`): for any `ε > 0`, failure probability `δ ∈ [0, 1)`, and
  dimension `d ≥ ⌊1 / (2 * ε)⌋ + 1`, any randomized coreset-based streaming algorithm
  (`Cslib.Streaming.Randomized`) achieving multiplicative approximation `≤ √2 + ε` with error at
  most `δ` must store `s ≥ (1 - δ) / (2 * ε)` points for Farthest Neighbor and
  `s ≥ (1 - δ) / (8 * ε)` points for Farthest Pair — i.e., `Ω(1 / ε)` points in both cases.
-/

public section

namespace Papers.arxiv_2505_16720

open scoped BigOperators ENNReal

/-! ### 1. Coreset-Based Streaming Algorithm Model -/

/-- A deterministic one-pass streaming algorithm `A : Cslib.Streaming.Algorithm σ α (α → α)` for
Farthest Neighbor is **coreset-based with space bound `s`** (with memory extractor
`stored : σ → Finset α`) if:
1. initially no points are stored (`stored A.init = ∅`),
2. processing a point `p` can only keep previously stored points or add `p` (deleted points cannot
   be retrieved),
3. at most `s` points are stored after any stream, and
4. on any nonempty stream, every query answer is one of the currently stored points. -/
def IsCoresetFNAlgorithm {σ α : Type*}
    (stored : σ → Finset α) (s : ℕ) (A : Cslib.Streaming.Algorithm σ α (α → α)) : Prop :=
  stored A.init = ∅ ∧
  (∀ st p x, x ∈ stored (A.update st p) → x = p ∨ x ∈ stored st) ∧
  (∀ stream : List α, (stored (A.state stream)).card ≤ s) ∧
  (∀ stream : List α, stream ≠ [] → ∀ q : α, A.run stream q ∈ stored (A.state stream))

/-- Characterization of `IsCoresetFNAlgorithm`. -/
theorem isCoresetFNAlgorithm_iff {σ α : Type*}
    (stored : σ → Finset α) (s : ℕ) (A : Cslib.Streaming.Algorithm σ α (α → α)) :
    IsCoresetFNAlgorithm stored s A ↔
      stored A.init = ∅ ∧
      (∀ st p x, x ∈ stored (A.update st p) → x = p ∨ x ∈ stored st) ∧
      (∀ stream : List α, (stored (A.state stream)).card ≤ s) ∧
      (∀ stream : List α, stream ≠ [] → ∀ q : α, A.run stream q ∈ stored (A.state stream)) :=
  Iff.rfl

/-- A deterministic one-pass streaming algorithm `A : Cslib.Streaming.Algorithm σ α (α × α)` for
Farthest Pair is **coreset-based with space bound `s`** (with memory extractor
`stored : σ → Finset α`) if it satisfies the same memory discipline and on any nonempty stream
returns a pair of currently stored points. -/
def IsCoresetFPAlgorithm {σ α : Type*}
    (stored : σ → Finset α) (s : ℕ) (A : Cslib.Streaming.Algorithm σ α (α × α)) : Prop :=
  stored A.init = ∅ ∧
  (∀ st p x, x ∈ stored (A.update st p) → x = p ∨ x ∈ stored st) ∧
  (∀ stream : List α, (stored (A.state stream)).card ≤ s) ∧
  (∀ stream : List α, stream ≠ [] →
    (A.run stream).1 ∈ stored (A.state stream) ∧ (A.run stream).2 ∈ stored (A.state stream))

/-- Characterization of `IsCoresetFPAlgorithm`. -/
theorem isCoresetFPAlgorithm_iff {σ α : Type*}
    (stored : σ → Finset α) (s : ℕ) (A : Cslib.Streaming.Algorithm σ α (α × α)) :
    IsCoresetFPAlgorithm stored s A ↔
      stored A.init = ∅ ∧
      (∀ st p x, x ∈ stored (A.update st p) → x = p ∨ x ∈ stored st) ∧
      (∀ stream : List α, (stored (A.state stream)).card ≤ s) ∧
      (∀ stream : List α, stream ≠ [] →
        (A.run stream).1 ∈ stored (A.state stream) ∧
        (A.run stream).2 ∈ stored (A.state stream)) :=
  Iff.rfl

/-- Under the coreset-based update rule, every point stored after reading `stream` appeared in
`stream`. -/
theorem stored_subset_stream {σ α β : Type*}
    {stored : σ → Finset α} {A : Cslib.Streaming.Algorithm σ α β}
    (hinit : stored A.init = ∅)
    (hupd : ∀ st p x, x ∈ stored (A.update st p) → x = p ∨ x ∈ stored st)
    (stream : List α) :
    ∀ x ∈ stored (A.state stream), x ∈ stream := by
  have hgen : ∀ (st : σ) (xs : List α),
      ∀ x ∈ stored (A.stateFrom st xs), x ∈ stored st ∨ x ∈ xs := by
    intro st xs
    induction xs generalizing st with
    | nil =>
      intro x hx
      exact Or.inl hx
    | cons p ps ih =>
      intro x hx
      rcases ih (A.update st p) x hx with hx' | hps
      · rcases hupd st p x hx' with rfl | hst
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl hst
      · exact Or.inr (List.mem_cons_of_mem p hps)
  intro x hx
  rcases hgen A.init stream x hx with h0 | hmem
  · rw [hinit] at h0
    exact absurd h0 (Finset.notMem_empty x)
  · exact hmem

/-- Appending one point `q` to a stream can only add `q` to the stored coreset. -/
theorem stored_append_singleton_subset {σ α β : Type*}
    {stored : σ → Finset α} {A : Cslib.Streaming.Algorithm σ α β}
    (hupd : ∀ st p x, x ∈ stored (A.update st p) → x = p ∨ x ∈ stored st)
    (stream : List α) (q : α) :
    ∀ x ∈ stored (A.state (stream ++ [q])), x = q ∨ x ∈ stored (A.state stream) := by
  rw [Cslib.Streaming.Algorithm.state_append]
  exact hupd (A.state stream) q

/-! ### 2. The Guarded Ball Cover Algorithms Satisfy the Coreset-Based Model -/

/-- Memory extractor for `gbcFNStreamingAlg`: returns `∅` before the first point and `st.coreset`
thereafter. -/
noncomputable def gbcFNStored {E : Type*} (ost : Option (GBCState E)) : Finset E :=
  match ost with
  | none => ∅
  | some st => st.coreset

/-- Memory extractor for `gbcFPStreamingAlg`: returns `∅` before the first point and
`st.storedPoints` thereafter. -/
noncomputable def gbcFPStored {E : Type*} (ost : Option (GBCFPState E)) : Finset E :=
  match ost with
  | none => ∅
  | some st => st.storedPoints

/-- `gbcFNStreamingAlg ε` satisfies `IsCoresetFNAlgorithm` with space bound
`⌈680 * (1 / ε ^ 2) * Real.log (1 / ε)⌉₊` for any `0 < ε ≤ 1 / 2`. -/
theorem gbcFNStreamingAlg_isCoreset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    IsCoresetFNAlgorithm (gbcFNStored (E := E))
      ⌈680 * (1 / ε ^ 2) * Real.log (1 / ε)⌉₊ (gbcFNStreamingAlg ε) := by
  rw [isCoresetFNAlgorithm_iff]
  refine ⟨by rw [gbcFNStreamingAlg_init]; rfl, ?_, ?_, ?_⟩
  · intro ost p x hx
    cases ost with
    | none =>
      rw [gbcFNStreamingAlg_update_none] at hx
      exact Or.inl (mem_coreset_gbcInit p x hx)
    | some st =>
      rw [gbcFNStreamingAlg_update_some] at hx
      exact gbcStep_coreset_subset (ε / 2) st p x hx
  · intro stream
    cases stream with
    | nil =>
      rw [gbcFNStreamingAlg_state_nil]
      simp [gbcFNStored]
    | cons p₁ rest =>
      rw [gbcFNStreamingAlg_state_cons]
      simp only [gbcFNStored]
      have hle := (guardedBallCover_fn_fp_corollary hε0 hεhalf p₁ rest).1
      have h1 : ((gbcRun (ε / 2) p₁ rest).coreset.card : ℝ) ≤
          (⌈680 * (1 / ε ^ 2) * Real.log (1 / ε)⌉₊ : ℝ) :=
        hle.trans (Nat.le_ceil _)
      exact_mod_cast h1
  · intro stream hne q
    cases stream with
    | nil => exact absurd rfl hne
    | cons p₁ rest =>
      change (gbcFNStreamingAlg ε).output ((gbcFNStreamingAlg ε).state (p₁ :: rest)) q ∈
        gbcFNStored ((gbcFNStreamingAlg ε).state (p₁ :: rest))
      rw [gbcFNStreamingAlg_state_cons, gbcFNStreamingAlg_output_some]
      exact gbcFarthestNeighbor_mem_coreset _ q

/-- `gbcFPStreamingAlg ε` satisfies `IsCoresetFPAlgorithm` with space bound
`⌈684 * (1 / ε ^ 2) * Real.log (1 / ε)⌉₊` for any `0 < ε ≤ 1 / 2`. -/
theorem gbcFPStreamingAlg_isCoreset {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    IsCoresetFPAlgorithm (gbcFPStored (E := E))
      ⌈684 * (1 / ε ^ 2) * Real.log (1 / ε)⌉₊ (gbcFPStreamingAlg ε) := by
  rw [isCoresetFPAlgorithm_iff]
  refine ⟨by rw [gbcFPStreamingAlg_init]; rfl, ?_, ?_, ?_⟩
  · intro ost p x hx
    cases ost with
    | none =>
      rw [gbcFPStreamingAlg_update_none] at hx
      exact Or.inl (mem_storedPoints_gbcFPInit p x hx)
    | some st =>
      rw [gbcFPStreamingAlg_update_some] at hx
      exact gbcFPStep_storedPoints_subset (ε / 2) st p x hx
  · intro stream
    cases stream with
    | nil =>
      rw [gbcFPStreamingAlg_state_nil]
      simp [gbcFPStored]
    | cons p₁ rest =>
      rw [gbcFPStreamingAlg_state_cons]
      simp only [gbcFPStored]
      have hle := (guardedBallCover_fn_fp_corollary hε0 hεhalf p₁ rest).2.1
      have h1 : ((gbcFPRun (ε / 2) p₁ rest).storedPoints.card : ℝ) ≤
          (⌈684 * (1 / ε ^ 2) * Real.log (1 / ε)⌉₊ : ℝ) :=
        hle.trans (Nat.le_ceil _)
      exact_mod_cast h1
  · intro stream hne
    cases stream with
    | nil => exact absurd rfl hne
    | cons p₁ rest =>
      change ((gbcFPStreamingAlg ε).output ((gbcFPStreamingAlg ε).state (p₁ :: rest))).1 ∈
          gbcFPStored ((gbcFPStreamingAlg ε).state (p₁ :: rest)) ∧
        ((gbcFPStreamingAlg ε).output ((gbcFPStreamingAlg ε).state (p₁ :: rest))).2 ∈
          gbcFPStored ((gbcFPStreamingAlg ε).state (p₁ :: rest))
      rw [gbcFPStreamingAlg_state_cons, gbcFPStreamingAlg_output_some]
      simp [gbcFPStored, GBCFPState.mem_storedPoints_iff]

/-! ### 3. Probabilistic Counting Lemma (Yao-Style Averaging Without Fintype) -/

/-- Probabilistic counting lemma: if `pts : Fin k → α` is injective, every `A ∈ μ.support` stores
at most `s` points after `stream`, and each `pts j` is stored with probability at least `1 - δ`,
then `k * (1 - δ) ≤ s`. -/
private theorem card_lower_bound_of_inclusion_probs {σ α β : Type*}
    (μ : Cslib.Streaming.Randomized σ α β)
    (stored : σ → Finset α) (s : ℕ) (stream : List α)
    {k : ℕ} (pts : Fin k → α) (hinj : Function.Injective pts)
    (hcap : ∀ A ∈ μ.support, (stored (A.state stream)).card ≤ s)
    {δ : ℝ}
    (hprob : ∀ j : Fin k,
      1 - δ ≤ (μ.toOuterMeasure {A | pts j ∈ stored (A.state stream)}).toReal) :
    (k : ℝ) * (1 - δ) ≤ (s : ℝ) := by
  classical
  let E : Fin k → Set (Cslib.Streaming.Algorithm σ α β) :=
    fun j ↦ {A | pts j ∈ stored (A.state stream)}
  have hsum_enn : ∑ j : Fin k, μ.toOuterMeasure (E j) ≤ (s : ℝ≥0∞) := by
    have hrhs : (s : ℝ≥0∞) = ∑' A, (s : ℝ≥0∞) * μ A := by
      rw [ENNReal.tsum_mul_left, μ.tsum_coe, mul_one]
    rw [hrhs]
    have hrew : ∑ j : Fin k, μ.toOuterMeasure (E j) =
        ∑' A, ∑ j : Fin k, (E j).indicator μ A := by
      simp_rw [PMF.toOuterMeasure_apply]
      have hind : ∀ (T : Finset (Fin k)),
          ∑ j ∈ T, ∑' A, (E j).indicator μ A = ∑' A, ∑ j ∈ T, (E j).indicator μ A := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp
        | cons j T hj ih =>
          simp_rw [Finset.sum_cons]
          rw [ih, tsum_add]
      exact hind Finset.univ
    rw [hrew]
    refine tsum_le_tsum fun A ↦ ?_
    by_cases hA : A ∈ μ.support
    · have hcard : (Finset.univ.filter (fun j : Fin k ↦ pts j ∈ stored (A.state stream))).card ≤
          s := by
        have himg : (Finset.univ.filter (fun j : Fin k ↦ pts j ∈ stored (A.state stream))).image
            pts ⊆ stored (A.state stream) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
        calc (Finset.univ.filter (fun j : Fin k ↦ pts j ∈ stored (A.state stream))).card
            = ((Finset.univ.filter (fun j : Fin k ↦ pts j ∈ stored (A.state stream))).image
                pts).card :=
                (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (stored (A.state stream)).card := Finset.card_le_card himg
          _ ≤ s := hcap A hA
      have hsum_A : ∑ j : Fin k, (E j).indicator μ A =
          ((Finset.univ.filter (fun j : Fin k ↦ pts j ∈ stored (A.state stream))).card : ℝ≥0∞) *
            μ A := by
        have hstep : ∑ j : Fin k, (E j).indicator μ A =
            ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ pts j ∈ stored (A.state stream)), μ A := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : pts j ∈ stored (A.state stream)
          · simp [E, hj]
          · simp [E, hj]
        rw [hstep, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_A]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le
    · have hμ0 : μ A = 0 := by simpa [PMF.mem_support_iff] using hA
      have hzero : ∀ j : Fin k, (E j).indicator μ A = 0 := fun j ↦ by
        by_cases hj : A ∈ E j <;> simp [hj, hμ0]
      simp [hzero, hμ0]
  have hsum_real : ∑ j : Fin k, (μ.toOuterMeasure (E j)).toReal ≤ (s : ℝ) := by
    have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top s) hsum_enn
    rw [ENNReal.toReal_sum (fun j _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E j)),
      ENNReal.toReal_natCast] at hto
    exact hto
  have hlb : (k : ℝ) * (1 - δ) ≤ ∑ j : Fin k, (μ.toOuterMeasure (E j)).toReal := by
    have h1 : ∑ _j : Fin k, (1 - δ) ≤ ∑ j : Fin k, (μ.toOuterMeasure (E j)).toReal :=
      Finset.sum_le_sum fun j _ ↦ hprob j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  exact hlb.trans hsum_real

/-! ### 4. Hard-Instance Geometry in `EuclideanSpace ℝ (Fin d)` -/

/-- The `i`-th standard basis vector `eᵢ ∈ ℝᵈ`. -/
noncomputable def stdBasisVec (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun t : Fin d ↦ if t = i then (1 : ℝ) else 0)

/-- The hard-instance query/adversarial point `qⱼ(a) ∈ ℝᵈ` with `-1` at coordinate `j`, `a` at all
other coordinates `< k`, and `0` at coordinates `≥ k`. -/
noncomputable def queryVec (d k : ℕ) (a : ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun t : Fin d ↦ if t.val = j.val then (-1 : ℝ) else if t.val < k then a else 0)

/-- Squared Euclidean distance formula in `EuclideanSpace ℝ (Fin d)`. -/
private theorem euclidean_dist_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ^ 2 = ∑ t : Fin d, (x t - y t) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- `stdBasisVec d` is injective. -/
private theorem stdBasisVec_injective (d : ℕ) : Function.Injective (stdBasisVec d) := by
  intro i j hij
  by_contra hne
  have hcoord : (stdBasisVec d i) i = (stdBasisVec d j) i := congrFun (congrArg WithLp.ofLp hij) i
  simp only [stdBasisVec, WithLp.ofLp_toLp, ↓reduceIte, hne] at hcoord
  norm_num at hcoord

/-- Squared distance between two distinct standard basis vectors is `2`. -/
private theorem dist_stdBasisVec_sq {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    dist (stdBasisVec d i) (stdBasisVec d j) ^ 2 = 2 := by
  rw [euclidean_dist_sq]
  have hterm : ∀ t : Fin d, (stdBasisVec d i t - stdBasisVec d j t) ^ 2 =
      (if t = i then (1 : ℝ) else 0) + (if t = j then (1 : ℝ) else 0) := by
    intro t
    simp only [stdBasisVec, WithLp.ofLp_toLp]
    by_cases hti : t = i
    · subst hti
      simp [hij]
    · by_cases htj : t = j
      · subst htj
        simp [Ne.symm hij]
      · simp [hti, htj]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

/-- Squared distance from `queryVec d k a j` to its matching basis vector `eⱼ` is
`4 + (k - 1) * a ^ 2`. -/
private theorem dist_queryVec_self_sq {d k : ℕ} (hkd : k ≤ d) (a : ℝ) (j : Fin k) :
    dist (queryVec d k a j) (stdBasisVec d ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩) ^ 2 =
      4 + ((k - 1 : ℕ) : ℝ) * a ^ 2 := by
  rw [euclidean_dist_sq]
  let jD : Fin d := ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩
  have hterm : ∀ t : Fin d,
      (queryVec d k a j t - stdBasisVec d jD t) ^ 2 =
        (if t = jD then (4 : ℝ) else 0) +
        (if t.val < k ∧ t ≠ jD then a ^ 2 else 0) := by
    intro t
    simp only [queryVec, stdBasisVec, WithLp.ofLp_toLp]
    by_cases ht : t = jD
    · subst ht
      simp only [jD, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero]
      norm_num
    · have hval_ne : t.val ≠ j.val := fun h ↦ ht (Fin.ext h)
      by_cases htk : t.val < k
      · simp only [hval_ne, ↓reduceIte, htk, ht, sub_zero, ne_eq, not_false_eq_true, and_self,
          zero_add]
      · simp [hval_ne, htk, ht]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcard : (Finset.univ.filter (fun t : Fin d ↦ t.val < k ∧ t ≠ jD)).card = k - 1 := by
    have hlt_card : (Finset.univ.filter (fun t : Fin d ↦ t.val < k)).card = k := by
      have hbij : Finset.univ.filter (fun t : Fin d ↦ t.val < k) =
          (Finset.univ : Finset (Fin k)).image (fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hkd⟩) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ht
          exact ⟨⟨t.val, ht⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.isLt
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ h
        exact Fin.ext (congrArg (Fin.val (n := d)) h)
    have herase : Finset.univ.filter (fun t : Fin d ↦ t.val < k ∧ t ≠ jD) =
        (Finset.univ.filter (fun t : Fin d ↦ t.val < k)).erase jD := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
    rw [herase, Finset.card_erase_of_mem, hlt_card]
    simp [jD, j.isLt]
  have hsum2 : ∑ t : Fin d, (if t.val < k ∧ t ≠ jD then a ^ 2 else 0) =
      ((k - 1 : ℕ) : ℝ) * a ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum2]

/-- Squared distance from `queryVec d k a j` to any non-matching basis vector `eᵢ` (`i ≠ j`) is
`2 - 2 * a + (k - 1) * a ^ 2`. -/
private theorem dist_queryVec_other_sq {d k : ℕ} (hkd : k ≤ d) (a : ℝ) {i j : Fin k}
    (hij : i ≠ j) :
    dist (queryVec d k a j) (stdBasisVec d ⟨i.val, lt_of_lt_of_le i.isLt hkd⟩) ^ 2 =
      2 - 2 * a + ((k - 1 : ℕ) : ℝ) * a ^ 2 := by
  rw [euclidean_dist_sq]
  let iD : Fin d := ⟨i.val, lt_of_lt_of_le i.isLt hkd⟩
  let jD : Fin d := ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩
  have hijD : iD ≠ jD := fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := d)) h))
  have hterm : ∀ t : Fin d,
      (queryVec d k a j t - stdBasisVec d iD t) ^ 2 =
        (if t = jD then (1 : ℝ) else 0) +
        (if t = iD then (1 - 2 * a) else 0) +
        (if t.val < k ∧ t ≠ jD then a ^ 2 else 0) := by
    intro t
    simp only [queryVec, stdBasisVec, WithLp.ofLp_toLp]
    by_cases htj : t = jD
    · subst htj
      simp only [jD, ↓reduceIte, hijD.symm, sub_zero, ne_eq, not_true_eq_false, and_false, add_zero]
      norm_num
    · have hval_ne : t.val ≠ j.val := fun h ↦ htj (Fin.ext h)
      by_cases hti : t = iD
      · subst hti
        have hiD_lt : iD.val < k := i.isLt
        simp only [hval_ne, ↓reduceIte, hiD_lt, hijD, ne_eq, not_false_eq_true, and_self, zero_add]
        ring
      · by_cases htk : t.val < k
        · simp only [hval_ne, ↓reduceIte, htk, hti, htj, sub_zero, ne_eq, not_false_eq_true,
            and_self, zero_add]
        · simp [hval_ne, htk, hti, htj]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcard : (Finset.univ.filter (fun t : Fin d ↦ t.val < k ∧ t ≠ jD)).card = k - 1 := by
    have hlt_card : (Finset.univ.filter (fun t : Fin d ↦ t.val < k)).card = k := by
      have hbij : Finset.univ.filter (fun t : Fin d ↦ t.val < k) =
          (Finset.univ : Finset (Fin k)).image (fun l ↦ ⟨l.val, lt_of_lt_of_le l.isLt hkd⟩) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ht; exact ⟨⟨t.val, ht⟩, rfl⟩
        · rintro ⟨l, rfl⟩; exact l.isLt
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro l₁ l₂ h; exact Fin.ext (congrArg (Fin.val (n := d)) h)
    have herase : Finset.univ.filter (fun t : Fin d ↦ t.val < k ∧ t ≠ jD) =
        (Finset.univ.filter (fun t : Fin d ↦ t.val < k)).erase jD := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
    rw [herase, Finset.card_erase_of_mem, hlt_card]
    simp [jD, j.isLt]
  have hsum2 : ∑ t : Fin d, (if t.val < k ∧ t ≠ jD then a ^ 2 else 0) =
      ((k - 1 : ℕ) : ℝ) * a ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum2]
  ring

/-! ### 5. Theorem 10: Space Lower Bounds for Coreset-Based FN and FP -/

/-- **Theorem 10 (Farthest Neighbor part)** (Section 5 of `arXiv:2505.16720`):
For any `ε > 0`, failure probability `δ ∈ [0, 1)`, and dimension `d ≥ ⌊1 / (2 * ε)⌋ + 1`,
any coreset-based randomized streaming algorithm (`Cslib.Streaming.Randomized`) answering
`(√2 + ε)`-FN queries on nonempty streams in `ℝᵈ` with failure probability at most `δ` must store
at least `(1 - δ) / (2 * ε)` points. -/
theorem coreset_fn_space_lower_bound {σ : Type*}
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d : ℕ} (hd : Nat.floor (1 / (2 * ε)) + 1 ≤ d)
    (stored : σ → Finset (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (μ : Cslib.Streaming.Randomized σ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (hcore : ∀ A ∈ μ.support, IsCoresetFNAlgorithm stored s A)
    (hsolves : ∀ (stream : List (EuclideanSpace ℝ (Fin d))), stream ≠ [] →
      ∀ q : EuclideanSpace ℝ (Fin d),
        μ.errorProb (fun st f ↦ IsApproxFN (Real.sqrt 2 + ε) {x | x ∈ st} q (f q)) stream ≤ δ) :
    (1 - δ) / (2 * ε) ≤ (s : ℝ) := by
  let m : ℕ := Nat.floor (1 / (2 * ε))
  let k : ℕ := m + 1
  have hkd : k ≤ d := hd
  have hk_pos : 0 < k := Nat.succ_pos m
  have hm_le : (m : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
  have hk_gt : 1 / (2 * ε) < (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (1 / (2 * ε))
  by_cases hε_half : 1 / 2 < ε
  · -- For `ε > 1/2`, a single-point stream forces `s ≥ 1 > (1 - δ) / (2 * ε)`.
    obtain ⟨A, hA⟩ := μ.support_nonempty
    have hcoreA := (isCoresetFNAlgorithm_iff _ _ _).mp (hcore A hA)
    let e0 : EuclideanSpace ℝ (Fin d) := stdBasisVec d ⟨0, lt_of_lt_of_le hk_pos hkd⟩
    have hmem : A.run [e0] e0 ∈ stored (A.state [e0]) :=
      hcoreA.2.2.2 [e0] (List.cons_ne_nil _ _) e0
    have hcard_pos : 1 ≤ (stored (A.state [e0])).card :=
      Finset.one_le_card.mpr ⟨_, hmem⟩
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcard_pos.trans (hcoreA.2.2.1 [e0])
    have hlt1 : (1 - δ) / (2 * ε) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact hlt1.trans hs1
  · -- Main regime: `0 < ε ≤ 1 / 2`, so `m ≥ 1` and `k ≥ 2`.
    push Not at hε_half
    let pts : Fin k → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ stdBasisVec d ⟨i.val, lt_of_lt_of_le i.isLt hkd⟩
    have hinj : Function.Injective pts := fun i j hij ↦ by
      have hfin := stdBasisVec_injective d hij
      exact Fin.ext (congrArg (Fin.val (n := d)) hfin)
    let stream : List (EuclideanSpace ℝ (Fin d)) := List.ofFn pts
    have hstream_ne : stream ≠ [] := by
      simp [stream]
    have hpts_mem : ∀ i : Fin k, pts i ∈ stream := fun i ↦
      List.mem_ofFn.mpr ⟨i, rfl⟩
    -- Key geometric separation: for any `j : Fin k` and `i ≠ j`,
    -- `(√2 + ε) * dist (q j) (pts i) < dist (q j) (pts j)`.
    have hsep : ∀ j i : Fin k, i ≠ j →
        (Real.sqrt 2 + ε) * dist (queryVec d k (2 * ε) j) (pts i) <
          dist (queryVec d k (2 * ε) j) (pts j) := by
      intro j i hij
      have hd_opt : dist (queryVec d k (2 * ε) j) (pts j) ^ 2 = 4 + 4 * (m : ℝ) * ε ^ 2 := by
        have h := dist_queryVec_self_sq hkd (2 * ε) j
        simp only [pts, k, Nat.add_sub_cancel] at h ⊢
        linarith
      have hd_bad : dist (queryVec d k (2 * ε) j) (pts i) ^ 2 =
          2 - 4 * ε + 4 * (m : ℝ) * ε ^ 2 := by
        have h := dist_queryVec_other_sq hkd (2 * ε) hij
        simp only [pts, k, Nat.add_sub_cancel] at h ⊢
        linarith
      have hsq_lt : ((Real.sqrt 2 + ε) * dist (queryVec d k (2 * ε) j) (pts i)) ^ 2 <
          dist (queryVec d k (2 * ε) j) (pts j) ^ 2 := by
        rw [mul_pow, hd_bad, hd_opt]
        have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]
          norm_num
        have hsqrt_gt : 1 < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]
          norm_num
        have h4m : 4 * (m : ℝ) * ε ^ 2 ≤ 2 * ε := by
          have h1 : (m : ℝ) * (2 * ε) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm_le
          nlinarith
        have hdiff : (4 + 4 * (m : ℝ) * ε ^ 2) -
            (Real.sqrt 2 + ε) ^ 2 * (2 - 4 * ε + 4 * (m : ℝ) * ε ^ 2) =
            (8 - 4 * Real.sqrt 2) * ε + (8 * Real.sqrt 2 - 2) * ε ^ 2 + 4 * ε ^ 3 -
              4 * (m : ℝ) * ε ^ 2 * (1 + 2 * Real.sqrt 2 * ε + ε ^ 2) := by
          nlinarith [hsqrt_sq]
        have hfac_pos : 0 < 1 + 2 * Real.sqrt 2 * ε + ε ^ 2 := by positivity
        have hmul_le : 4 * (m : ℝ) * ε ^ 2 * (1 + 2 * Real.sqrt 2 * ε + ε ^ 2) ≤
            2 * ε * (1 + 2 * Real.sqrt 2 * ε + ε ^ 2) :=
          mul_le_mul_of_nonneg_right h4m hfac_pos.le
        have hexp : 2 * ε * (1 + 2 * Real.sqrt 2 * ε + ε ^ 2) =
            2 * ε + 4 * Real.sqrt 2 * ε ^ 2 + 2 * ε ^ 3 := by ring
        have hlb : (6 - 4 * Real.sqrt 2) * ε + (4 * Real.sqrt 2 - 2) * ε ^ 2 + 2 * ε ^ 3 ≤
            (4 + 4 * (m : ℝ) * ε ^ 2) -
              (Real.sqrt 2 + ε) ^ 2 * (2 - 4 * ε + 4 * (m : ℝ) * ε ^ 2) := by
          linarith
        have h6 : 0 < 6 - 4 * Real.sqrt 2 := by
          have : Real.sqrt 2 < 3 / 2 := hsqrt_lt
          linarith
        have h4 : 0 < 4 * Real.sqrt 2 - 2 := by linarith
        nlinarith [sq_nonneg ε, pow_nonneg hε.le 3]
      have h1 : 0 ≤ (Real.sqrt 2 + ε) * dist (queryVec d k (2 * ε) j) (pts i) := by positivity
      have h2 : 0 ≤ dist (queryVec d k (2 * ε) j) (pts j) := dist_nonneg
      nlinarith
    -- Every `A ∈ μ.support` that answers `q_j` accurately must store `pts j`.
    have hprob : ∀ j : Fin k,
        1 - δ ≤ (μ.toOuterMeasure {A | pts j ∈ stored (A.state stream)}).toReal := by
      intro j
      let qj := queryVec d k (2 * ε) j
      let R : List (EuclideanSpace ℝ (Fin d)) →
          (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → Prop :=
        fun st f ↦ IsApproxFN (Real.sqrt 2 + ε) {x | x ∈ st} qj (f qj)
      let bad : Set (Cslib.Streaming.Algorithm σ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
        {A | ¬R stream (A.run stream)}
      have herr : (μ.toOuterMeasure bad).toReal ≤ δ :=
        hsolves stream hstream_ne qj
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ bad
      have hgood_prob : 1 - δ ≤ (μ.toOuterMeasure {A | R stream (A.run stream)}).toReal := by
        have hceq : badᶜ = {A | R stream (A.run stream)} := by
          ext A; simp [bad]
        rw [hceq] at hcompl
        linarith
      have hsub : {A | R stream (A.run stream)} ∩ μ.support ⊆
          {A | pts j ∈ stored (A.state stream)} := by
        rintro A ⟨hRA, hAsupp⟩
        have hcoreA := (isCoresetFNAlgorithm_iff _ _ _).mp (hcore A hAsupp)
        have hmem_stored : A.run stream qj ∈ stored (A.state stream) :=
          hcoreA.2.2.2 stream hstream_ne qj
        have hmem_stream : A.run stream qj ∈ stream :=
          stored_subset_stream hcoreA.1 hcoreA.2.1 stream _ hmem_stored
        rcases List.mem_ofFn.mp hmem_stream with ⟨i, hi⟩
        by_cases hij : i = j
        · rw [← hij, hi]
          exact hmem_stored
        · exfalso
          have happrox := ((isApproxFN_iff _ _ _ _).mp hRA).2 (pts j) (hpts_mem j)
          rw [← hi] at happrox
          linarith [hsep j i hij]
      have hprob_eq : (μ.toOuterMeasure {A | R stream (A.run stream)}).toReal =
          (μ.toOuterMeasure ({A | R stream (A.run stream)} ∩ μ.support)).toReal := by
        congr 1
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun A ↦ ?_
        by_cases hAsupp : A ∈ μ.support
        · by_cases hR : R stream (A.run stream) <;> simp [hAsupp, hR]
        · have h0 : μ A = 0 := by simpa [PMF.mem_support_iff] using hAsupp
          by_cases hR : R stream (A.run stream) <;> simp [hAsupp, hR, h0]
      rw [hprob_eq] at hgood_prob
      exact hgood_prob.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub)
    have hcard := card_lower_bound_of_inclusion_probs μ stored s stream pts hinj
      (fun A hA ↦ ((isCoresetFNAlgorithm_iff _ _ _).mp (hcore A hA)).2.2.1 stream)
      hprob
    have hfinal : (1 - δ) / (2 * ε) ≤ (k : ℝ) * (1 - δ) := by
      have h1 : 0 ≤ 1 - δ := by linarith
      have h2 := mul_le_mul_of_nonneg_right hk_gt.le h1
      linarith [show 1 / (2 * ε) * (1 - δ) = (1 - δ) / (2 * ε) by ring]
    exact hfinal.trans hcard

/-- **Theorem 10 (Farthest Pair part)** (Section 5 of `arXiv:2505.16720`):
For any `ε > 0`, failure probability `δ ∈ [0, 1)`, and dimension `d ≥ ⌊1 / (2 * ε)⌋ + 1`,
any coreset-based randomized streaming algorithm (`Cslib.Streaming.Randomized`) maintaining a
`(√2 + ε)`-FP on nonempty streams in `ℝᵈ` with failure probability at most `δ` must store
at least `(1 - δ) / (8 * ε)` points. -/
theorem coreset_fp_space_lower_bound {σ : Type*}
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d : ℕ} (hd : Nat.floor (1 / (2 * ε)) + 1 ≤ d)
    (stored : σ → Finset (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (μ : Cslib.Streaming.Randomized σ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (hcore : ∀ A ∈ μ.support, IsCoresetFPAlgorithm stored s A)
    (hsolves : ∀ (stream : List (EuclideanSpace ℝ (Fin d))), stream ≠ [] →
      μ.errorProb (fun st pair ↦ IsApproxFP (Real.sqrt 2 + ε) {x | x ∈ st} pair) stream ≤ δ) :
    (1 - δ) / (8 * ε) ≤ (s : ℝ) := by
  let m : ℕ := Nat.floor (1 / (2 * ε))
  let k : ℕ := m + 1
  have hkd : k ≤ d := hd
  have hk_pos : 0 < k := Nat.succ_pos m
  have hm_le : (m : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
  have hk_gt : 1 / (2 * ε) < (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (1 / (2 * ε))
  by_cases hε_big : 1 / 8 < ε
  · -- For `ε > 1/8`, a single-point stream forces `s ≥ 1 > (1 - δ) / (8 * ε)`.
    obtain ⟨A, hA⟩ := μ.support_nonempty
    have hcoreA := (isCoresetFPAlgorithm_iff _ _ _).mp (hcore A hA)
    let e0 : EuclideanSpace ℝ (Fin d) := stdBasisVec d ⟨0, lt_of_lt_of_le hk_pos hkd⟩
    have hmem : (A.run [e0]).1 ∈ stored (A.state [e0]) :=
      (hcoreA.2.2.2 [e0] (List.cons_ne_nil _ _)).1
    have hcard_pos : 1 ≤ (stored (A.state [e0])).card := Finset.one_le_card.mpr ⟨_, hmem⟩
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcard_pos.trans (hcoreA.2.2.1 [e0])
    have hlt1 : (1 - δ) / (8 * ε) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact hlt1.trans hs1
  · -- Main regime: `0 < ε ≤ 1 / 8`, using query coordinate `a = 4 * ε`.
    push Not at hε_big
    let pts : Fin k → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ stdBasisVec d ⟨i.val, lt_of_lt_of_le i.isLt hkd⟩
    have hinj : Function.Injective pts := fun i j hij ↦ by
      have hfin := stdBasisVec_injective d hij
      exact Fin.ext (congrArg (Fin.val (n := d)) hfin)
    let baseStream : List (EuclideanSpace ℝ (Fin d)) := List.ofFn pts
    -- Every pair of points in `{pts i | i ≠ j} ∪ {q_j}` has squared distance `≤ 2`, whereas
    -- `(q_j, pts j)` has squared distance `> 2 * (√2 + ε)^2`.
    have hopt_gt : ∀ j : Fin k,
        2 * (Real.sqrt 2 + ε) ^ 2 < dist (queryVec d k (4 * ε) j) (pts j) ^ 2 := by
      intro j
      have hd_opt : dist (queryVec d k (4 * ε) j) (pts j) ^ 2 = 4 + 16 * (m : ℝ) * ε ^ 2 := by
        have h := dist_queryVec_self_sq hkd (4 * ε) j
        simp only [pts, k, Nat.add_sub_cancel] at h ⊢
        linarith
      rw [hd_opt]
      have hm_gt : 1 / (2 * ε) - 1 < (m : ℝ) := by
        have : 1 / (2 * ε) < (m : ℝ) + 1 := by
          simpa [k, Nat.cast_add, Nat.cast_one] using hk_gt
        linarith
      have h16m : 8 * ε - 16 * ε ^ 2 < 16 * (m : ℝ) * ε ^ 2 := by
        have h1 : (1 / (2 * ε) - 1) * (16 * ε ^ 2) < (m : ℝ) * (16 * ε ^ 2) :=
          mul_lt_mul_of_pos_right hm_gt (by positivity)
        have hrew : (1 / (2 * ε) - 1) * (16 * ε ^ 2) = 8 * ε - 16 * ε ^ 2 := by
          field_simp [hε.ne']; ring
        linarith
      have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt_lt : Real.sqrt 2 < 57 / 40 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hgap : 0 < (8 - 4 * Real.sqrt 2) - 18 * ε := by linarith
      have hmul : 0 < ε * ((8 - 4 * Real.sqrt 2) - 18 * ε) := mul_pos hε hgap
      nlinarith [hsqrt_sq]
    have hbad_le2 : ∀ (j : Fin k) (u v : EuclideanSpace ℝ (Fin d)),
        (u = queryVec d k (4 * ε) j ∨ ∃ i : Fin k, i ≠ j ∧ u = pts i) →
        (v = queryVec d k (4 * ε) j ∨ ∃ i : Fin k, i ≠ j ∧ v = pts i) →
        dist u v ^ 2 ≤ 2 := by
      intro j u v hu hv
      have h4m : 16 * (m : ℝ) * ε ^ 2 ≤ 8 * ε := by
        have h1 : (m : ℝ) * (2 * ε) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm_le
        nlinarith
      rcases hu with rfl | ⟨i₁, hi₁, rfl⟩
      · rcases hv with rfl | ⟨i₂, hi₂, rfl⟩
        · rw [dist_self]; norm_num
        · have h := dist_queryVec_other_sq hkd (4 * ε) hi₂
          simp only [pts, k, Nat.add_sub_cancel] at h ⊢
          linarith
      · rcases hv with rfl | ⟨i₂, hi₂, rfl⟩
        · rw [dist_comm]
          have h := dist_queryVec_other_sq hkd (4 * ε) hi₁
          simp only [pts, k, Nat.add_sub_cancel] at h ⊢
          linarith
        · by_cases h12 : i₁ = i₂
          · subst h12; rw [dist_self]; norm_num
          · have hfin : (⟨i₁.val, lt_of_lt_of_le i₁.isLt hkd⟩ : Fin d) ≠
                ⟨i₂.val, lt_of_lt_of_le i₂.isLt hkd⟩ :=
              fun h ↦ h12 (Fin.ext (congrArg (Fin.val (n := d)) h))
            rw [dist_stdBasisVec_sq hfin]
    -- Every `A ∈ μ.support` solving FP on `baseStream ++ [q_j]` must store `pts j`.
    have hprob : ∀ j : Fin k,
        1 - δ ≤ (μ.toOuterMeasure {A | pts j ∈ stored (A.state baseStream)}).toReal := by
      intro j
      let qj := queryVec d k (4 * ε) j
      let fullStream := baseStream ++ [qj]
      have hfull_ne : fullStream ≠ [] := by simp [fullStream]
      let R : List (EuclideanSpace ℝ (Fin d)) →
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → Prop :=
        fun st pair ↦ IsApproxFP (Real.sqrt 2 + ε) {x | x ∈ st} pair
      let bad : Set (Cslib.Streaming.Algorithm σ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
        {A | ¬R fullStream (A.run fullStream)}
      have herr : (μ.toOuterMeasure bad).toReal ≤ δ :=
        hsolves fullStream hfull_ne
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ bad
      have hgood_prob :
          1 - δ ≤ (μ.toOuterMeasure {A | R fullStream (A.run fullStream)}).toReal := by
        have hceq : badᶜ = {A | R fullStream (A.run fullStream)} := by
          ext A; simp [bad]
        rw [hceq] at hcompl
        linarith
      have hsub : {A | R fullStream (A.run fullStream)} ∩ μ.support ⊆
          {A | pts j ∈ stored (A.state baseStream)} := by
        rintro A ⟨hRA, hAsupp⟩
        by_contra hnot
        have hcoreA := (isCoresetFPAlgorithm_iff _ _ _).mp (hcore A hAsupp)
        have hpair_stored := hcoreA.2.2.2 fullStream hfull_ne
        have hsub_ins := stored_append_singleton_subset hcoreA.2.1 baseStream qj
        have hmem_class : ∀ x, x ∈ stored (A.state fullStream) →
            x = qj ∨ ∃ i : Fin k, i ≠ j ∧ x = pts i := by
          intro x hx
          rcases hsub_ins x hx with rfl | hx_base
          · exact Or.inl rfl
          · have hx_str : x ∈ baseStream :=
              stored_subset_stream hcoreA.1 hcoreA.2.1 baseStream x hx_base
            rcases List.mem_ofFn.mp hx_str with ⟨i, rfl⟩
            refine Or.inr ⟨i, ?_, rfl⟩
            intro heq
            rw [heq] at hx_base
            exact hnot hx_base
        have hdist_le : dist (A.run fullStream).1 (A.run fullStream).2 ^ 2 ≤ 2 :=
          hbad_le2 j _ _ (hmem_class _ hpair_stored.1) (hmem_class _ hpair_stored.2)
        have hpts_full : pts j ∈ fullStream :=
          List.mem_append_left [qj] (List.mem_ofFn.mpr ⟨j, rfl⟩)
        have happrox := ((isApproxFP_iff _ _ _).mp hRA).2.2 qj (by simp [fullStream]) (pts j)
          hpts_full
        have hsq_le : dist qj (pts j) ^ 2 ≤
            (Real.sqrt 2 + ε) ^ 2 * dist (A.run fullStream).1 (A.run fullStream).2 ^ 2 := by
          have h1 : 0 ≤ dist qj (pts j) := dist_nonneg
          have h2 : 0 ≤ (Real.sqrt 2 + ε) * dist (A.run fullStream).1 (A.run fullStream).2 := by
            positivity
          have hmul := mul_self_le_mul_self h1 happrox
          nlinarith
        have hopt := hopt_gt j
        have h2le : (Real.sqrt 2 + ε) ^ 2 * dist (A.run fullStream).1 (A.run fullStream).2 ^ 2 ≤
            (Real.sqrt 2 + ε) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left hdist_le (sq_nonneg _)
        linarith
      have hprob_eq : (μ.toOuterMeasure {A | R fullStream (A.run fullStream)}).toReal =
          (μ.toOuterMeasure ({A | R fullStream (A.run fullStream)} ∩ μ.support)).toReal := by
        congr 1
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun A ↦ ?_
        by_cases hAsupp : A ∈ μ.support
        · by_cases hR : R fullStream (A.run fullStream) <;> simp [hAsupp, hR]
        · have h0 : μ A = 0 := by simpa [PMF.mem_support_iff] using hAsupp
          by_cases hR : R fullStream (A.run fullStream) <;> simp [hAsupp, hR, h0]
      rw [hprob_eq] at hgood_prob
      exact hgood_prob.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub)
    have hcard := card_lower_bound_of_inclusion_probs μ stored s baseStream pts hinj
      (fun A hA ↦ ((isCoresetFPAlgorithm_iff _ _ _).mp (hcore A hA)).2.2.1 baseStream)
      hprob
    have hfinal : (1 - δ) / (8 * ε) ≤ (k : ℝ) * (1 - δ) := by
      have h1 : 0 ≤ 1 - δ := by linarith
      have h2 : 1 / (8 * ε) ≤ 1 / (2 * ε) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h3 := mul_le_mul_of_nonneg_right (h2.trans hk_gt.le) h1
      linarith [show 1 / (8 * ε) * (1 - δ) = (1 - δ) / (8 * ε) by ring]
    exact hfinal.trans hcard

/-- **Theorem 10** (Section 5 of `arXiv:2505.16720`, combined statement):
For any `ε > 0`, constant failure probability `δ ∈ [0, 1)`, and dimension
`d ≥ ⌊1 / (2 * ε)⌋ + 1`:
1. Every coreset-based randomized streaming `(√2 + ε)`-FN algorithm stores at least
   `(1 - δ) / (2 * ε)` points (`Ω(1 / ε)`).
2. Every coreset-based randomized streaming `(√2 + ε)`-FP algorithm stores at least
   `(1 - δ) / (8 * ε)` points (`Ω(1 / ε)`). -/
theorem coreset_streaming_lower_bound {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d : ℕ} (hd : Nat.floor (1 / (2 * ε)) + 1 ≤ d) :
    (∀ {σ : Type*} (stored : σ → Finset (EuclideanSpace ℝ (Fin d))) (s : ℕ)
        (μ : Cslib.Streaming.Randomized σ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))),
        (∀ A ∈ μ.support, IsCoresetFNAlgorithm stored s A) →
        (∀ (stream : List (EuclideanSpace ℝ (Fin d))), stream ≠ [] →
          ∀ q : EuclideanSpace ℝ (Fin d),
            μ.errorProb (fun st f ↦ IsApproxFN (Real.sqrt 2 + ε) {x | x ∈ st} q (f q)) stream ≤
              δ) →
        (1 - δ) / (2 * ε) ≤ (s : ℝ)) ∧
    (∀ {σ : Type*} (stored : σ → Finset (EuclideanSpace ℝ (Fin d))) (s : ℕ)
        (μ : Cslib.Streaming.Randomized σ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
        (∀ A ∈ μ.support, IsCoresetFPAlgorithm stored s A) →
        (∀ (stream : List (EuclideanSpace ℝ (Fin d))), stream ≠ [] →
          μ.errorProb (fun st pair ↦ IsApproxFP (Real.sqrt 2 + ε) {x | x ∈ st} pair) stream ≤
            δ) →
        (1 - δ) / (8 * ε) ≤ (s : ℝ)) :=
  ⟨fun stored s μ hcore hsolves ↦
      coreset_fn_space_lower_bound hε hδ0 hδ1 hd stored s μ hcore hsolves,
   fun stored s μ hcore hsolves ↦
      coreset_fp_space_lower_bound hε hδ0 hδ1 hd stored s μ hcore hsolves⟩

/-! ### 6. Non-Degenerate Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Non-degenerate joint non-vacuity witness on `ℝ³` with three distinct orthogonal basis points
`e₀, e₁, e₂` and `ε = 1 / 4`, verifying all hypotheses of Theorem 5, Corollaries 6, 8, and 9, and
Theorem 10 (via `PMF.pure (gbcFNStreamingAlg (1 / 4))` and `PMF.pure (gbcFPStreamingAlg (1 / 4))`).
-/
example :
    let e0 : EuclideanSpace ℝ (Fin 3) := stdBasisVec 3 0
    let e1 : EuclideanSpace ℝ (Fin 3) := stdBasisVec 3 1
    let e2 : EuclideanSpace ℝ (Fin 3) := stdBasisVec 3 2
    e0 ≠ e1 ∧ e1 ≠ e2 ∧ e0 ≠ e2 ∧
    ((gbcRun (1 / 4) e0 [e1, e2]).balls.length : ℝ) ≤
      83 * (1 / (1 / 4 : ℝ) ^ 2) * Real.log (1 / (1 / 4 : ℝ)) ∧
    IsApproxFP (Real.sqrt 2 + 1 / 4) {p | p ∈ [e0, e1, e2]}
      ((gbcFPStreamingAlg (1 / 4)).run [e0, e1, e2]) ∧
    IsApproxMEB (61 / 50 + 1 / 4) {p | p ∈ [e0, e1, e2]}
      ((gbcMEBStreamingAlg (1 / 4)).run [e0, e1, e2]).1
      ((gbcMEBStreamingAlg (1 / 4)).run [e0, e1, e2]).2 ∧
    IsApproxCoreset (Real.sqrt 2 + 1 / 4) {p | p ∈ [e0, e1, e2]}
      (((gbcCoresetStreamingAlg (1 / 4)).run [e0, e1, e2] : Finset _) : Set _) ∧
    (∀ A ∈ (PMF.pure (gbcFNStreamingAlg (E := EuclideanSpace ℝ (Fin 3)) (1 / 4))).support,
      IsCoresetFNAlgorithm (gbcFNStored (E := EuclideanSpace ℝ (Fin 3)))
        ⌈680 * (1 / (1 / 4 : ℝ) ^ 2) * Real.log (1 / (1 / 4 : ℝ))⌉₊ A) ∧
    (∀ A ∈ (PMF.pure (gbcFPStreamingAlg (E := EuclideanSpace ℝ (Fin 3)) (1 / 4))).support,
      IsCoresetFPAlgorithm (gbcFPStored (E := EuclideanSpace ℝ (Fin 3)))
        ⌈684 * (1 / (1 / 4 : ℝ) ^ 2) * Real.log (1 / (1 / 4 : ℝ))⌉₊ A) := by
  intro e0 e1 e2
  have h01 : e0 ≠ e1 := fun h ↦ by
    have := stdBasisVec_injective 3 h; exact absurd this (by decide)
  have h12 : e1 ≠ e2 := fun h ↦ by
    have := stdBasisVec_injective 3 h; exact absurd this (by decide)
  have h02 : e0 ≠ e2 := fun h ↦ by
    have := stdBasisVec_injective 3 h; exact absurd this (by decide)
  refine ⟨h01, h12, h02,
    (guardedBallCover_main (E := EuclideanSpace ℝ (Fin 3)) (ε := 1 / 4)
      (by norm_num) (by norm_num) e0 [e1, e2]).1,
    gbcFPStreamingAlg_approx (E := EuclideanSpace ℝ (Fin 3)) (ε := 1 / 4)
      (by norm_num) (by norm_num) e0 [e1, e2],
    gbcMEBStreamingAlg_approx (E := EuclideanSpace ℝ (Fin 3)) (ε := 1 / 4)
      (by norm_num) (by norm_num) e0 [e1, e2],
    gbcCoresetStreamingAlg_approx (E := EuclideanSpace ℝ (Fin 3)) (ε := 1 / 4)
      (by norm_num) (by norm_num) e0 [e1, e2],
    ?_, ?_⟩
  · intro A hA
    rw [PMF.mem_support_pure_iff] at hA
    subst hA
    exact gbcFNStreamingAlg_isCoreset (by norm_num) (by norm_num)
  · intro A hA
    rw [PMF.mem_support_pure_iff] at hA
    subst hA
    exact gbcFPStreamingAlg_isCoreset (by norm_num) (by norm_num)

end Papers.arxiv_2505_16720
