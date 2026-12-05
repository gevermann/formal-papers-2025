module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13885.BooleanLifting
public import Papers.arxiv_2507_13885.AmplitudeAmplification
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Element Listing and Wildcard Estimation

This module builds three high-probability quantum subroutines directly in `ValueAlg`
(`Cslib.Quantum.runValue`), unconditionally under standard Lean axioms:

- **Fixed-schedule BBHT element listing** (`listAllMarked2`, `listAllMarked2_spec`): lists all
  marked elements of a 2-lookup predicate on `Fin M` (promised to have at most `K` marked items)
  with zero false positives and error at most `δ` in `O(√(M · K) · log(K / δ))` coherent queries.
- **Prefix / suffix element listing** (`listFirstMarked2`, `listFirstMarked2_spec`): uses
  `Nat.clog 2 (M + 1)` binary-search steps of Observation 3.1 (`thresholdTestVal2`) followed by
  `listAllMarked2` to list a prefix containing all marked elements if `< L` exist, or the exact
  first `L` marked elements (inside a set of size `≤ 2 L`) if `≥ L` exist, in
  `O(√(M · L) · (log(M / δ) + 2)²)` coherent queries (used in Case 2 of `arXiv:2507.13885`).
- **Factor-2 wildcard count estimation** (`estimateWildcards`, `estimateWildcards_spec`, Section
  3.3 of `arXiv:2507.13885`, `main.tex:275`): scans a geometric grid `(4 / 3)^j` using the
  `3/2`-gap version of Observation 3.1 (`thresholdTestVal1`) to output `k'` with
  `weight ≤ k' ≤ 2 * weight` with probability `≥ 1 - δ` in `O(√N · (log(N / δ) + 2))` queries.
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib Cslib.BitString

private theorem prob_congr_pred {ι D : Type} [Fintype ι] [DecidableEq ι]
    {b : ℕ} {enc : D ↪ BitString b} {α : Type} (A : ValueAlg ι D b enc α) (H : ι → D)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    A.prob H P = A.prob H Q := by
  rw [ValueAlg.prob_eq_measureProb, ValueAlg.prob_eq_measureProb]
  congr 1
  ext p
  simp [h]

section SumHelpers

/-- Elementary telescoping bound: `∑ j ∈ range K, 1 / √(j + 1) ≤ 2 * √K`. -/
theorem sum_inv_sqrt_le (K : ℕ) :
    ∑ j ∈ range K, (1 : ℝ) / Real.sqrt (j + 1 : ℕ) ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hstep : (1 : ℝ) / Real.sqrt (K + 1 : ℕ) ≤ 2 * (Real.sqrt (K + 1 : ℕ) - Real.sqrt K) := by
      have hsK1 : (0 : ℝ) < Real.sqrt (K + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      have hsum_pos : (0 : ℝ) < Real.sqrt (K + 1 : ℕ) + Real.sqrt K := by positivity
      have hdiff : (Real.sqrt (K + 1 : ℕ) - Real.sqrt K) *
          (Real.sqrt (K + 1 : ℕ) + Real.sqrt K) = 1 := by
        have h1 : Real.sqrt (K + 1 : ℕ) ^ 2 = (K + 1 : ℕ) := Real.sq_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg _)
        have : (Real.sqrt (K + 1 : ℕ) - Real.sqrt K) * (Real.sqrt (K + 1 : ℕ) + Real.sqrt K) =
            Real.sqrt (K + 1 : ℕ) ^ 2 - Real.sqrt K ^ 2 := by ring
        rw [this, h1, h2]
        push_cast
        ring
      have hle2 : Real.sqrt (K + 1 : ℕ) + Real.sqrt K ≤ 2 * Real.sqrt (K + 1 : ℕ) := by
        have hmono : Real.sqrt K ≤ Real.sqrt (K + 1 : ℕ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K)
        linarith
      rw [div_le_iff₀ hsK1]
      have hmul : 1 ≤ 2 * (Real.sqrt (K + 1 : ℕ) - Real.sqrt K) * Real.sqrt (K + 1 : ℕ) := by
        have hsub_nn : 0 ≤ Real.sqrt (K + 1 : ℕ) - Real.sqrt K := by
          have := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K : (K : ℝ) ≤ (K + 1 : ℕ))
          linarith
        nlinarith [hdiff, hle2]
      linarith
    linarith

/-- Lower bound on `avgSinSq m (searchAngle M t)` when `m ≥ max 10 (4 * (Nat.sqrt (M / t) + 2))`
and `1 ≤ t ≤ M`: `32 / 100 ≤ avgSinSq m (searchAngle M t)`. -/
theorem avgSinSq_ge_of_weight_ge {M m t : ℕ} (hM : 0 < M) (ht1 : 1 ≤ t) (htM : t ≤ M)
    (hm10 : 10 ≤ m) (hmt : 4 * Real.sqrt ((M : ℝ) / t) ≤ m) :
    (32 / 100 : ℝ) ≤ avgSinSq m (searchAngle M t) := by
  have hm_pos : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set θ := searchAngle M t with hθ_def
  have hθ_le : θ ≤ π / 2 := Real.arcsin_le_pi_div_two _
  by_cases hhigh : π / 4 ≤ θ
  · exact avgSinSq_ge_of_ge_pi_div_four hm10 hhigh hθ_le
  · push Not at hhigh
    have hsinθ : Real.sin θ = Real.sqrt ((t : ℝ) / M) := sin_searchAngle htM
    have hcosθ : Real.cos θ = Real.sqrt (1 - (t : ℝ) / M) := cos_searchAngle t
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have ht_half : (t : ℝ) / M ≤ 1 / 2 := by
      have hsin_lt : Real.sin θ ≤ Real.sin (π / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [searchAngle_nonneg M t, Real.pi_pos]) (by linarith [Real.pi_pos]) hhigh.le
      rw [hsinθ, Real.sin_pi_div_four] at hsin_lt
      have hsq : Real.sqrt ((t : ℝ) / M) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsin_lt 2
      rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt zero_le_two] at hsq
      linarith
    have hsin2θ_ge : 1 / Real.sqrt ((M : ℝ) / t) ≤ Real.sin (2 * θ) := by
      rw [Real.sin_two_mul, hsinθ, hcosθ]
      have hsq : (1 / Real.sqrt ((M : ℝ) / t)) ^ 2 ≤
          (2 * Real.sqrt ((t : ℝ) / M) * Real.sqrt (1 - (t : ℝ) / M)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
        have hinv : (1 : ℝ) / ((M : ℝ) / t) = (t : ℝ) / M := by field_simp
        rw [hinv]
        nlinarith [show (0 : ℝ) < (t : ℝ) / M by positivity]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have hsin2θ_pos : 0 < Real.sin (2 * θ) := lt_of_lt_of_le (by positivity) hsin2θ_ge
    have hmsin : (4 : ℝ) ≤ (m : ℝ) * Real.sin (2 * θ) := by
      have hspos : (0 : ℝ) < Real.sqrt ((M : ℝ) / t) := Real.sqrt_pos.mpr (by positivity)
      calc (4 : ℝ) = (4 * Real.sqrt ((M : ℝ) / t)) * (1 / Real.sqrt ((M : ℝ) / t)) := by
            field_simp [hspos.ne']
        _ ≤ (m : ℝ) * Real.sin (2 * θ) := by gcongr
    have hle := le_sum_sin_sq θ m hsin2θ_pos
    rw [avgSinSq_eq_div_sum, le_div_iff₀ hm']
    have hinv : 1 / (4 * Real.sin (2 * θ)) ≤ (m : ℝ) / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-- Helper: `4 * √((M : ℝ) / j) ≤ max 10 (4 * (Nat.sqrt (M / j) + 2))` for `j ≥ 1`. -/
theorem four_sqrt_div_le_stageRange (M j : ℕ) (hj : 1 ≤ j) :
    4 * Real.sqrt ((M : ℝ) / j) ≤ (max 10 (4 * (Nat.sqrt (M / j) + 2)) : ℕ) := by
  have h1 : (4 * (Nat.sqrt (M / j) + 2) : ℕ) ≤ max 10 (4 * (Nat.sqrt (M / j) + 2)) :=
    le_max_right _ _
  have h1' : (4 * ((Nat.sqrt (M / j) : ℝ) + 2)) ≤ (max 10 (4 * (Nat.sqrt (M / j) + 2)) : ℕ) := by
    exact_mod_cast h1
  have hdiv : (M : ℝ) / j ≤ (M / j : ℕ) + 1 := by
    have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hj']
    have hnat : M < (M / j + 1) * j := by
      have := Nat.lt_div_mul_add (a := M) (b := j) (by omega)
      linarith
    have hnat' : (M : ℝ) ≤ ((M / j + 1) * j : ℕ) := by exact_mod_cast hnat.le
    push_cast at hnat'
    linarith
  have hsqrt : Real.sqrt ((M : ℝ) / j) ≤ (Nat.sqrt (M / j) : ℝ) + 2 := by
    have hlt : M / j < (Nat.sqrt (M / j) + 1) ^ 2 := Nat.lt_succ_sqrt' (M / j)
    have hlt' : ((M / j : ℕ) : ℝ) + 1 ≤ ((Nat.sqrt (M / j) : ℝ) + 2) ^ 2 := by
      have h2 : M / j + 1 ≤ (Nat.sqrt (M / j) + 2) ^ 2 := by nlinarith
      exact_mod_cast h2
    calc Real.sqrt ((M : ℝ) / j) ≤ Real.sqrt (((Nat.sqrt (M / j) : ℝ) + 2) ^ 2) :=
          Real.sqrt_le_sqrt (hdiv.trans hlt')
      _ = (Nat.sqrt (M / j) : ℝ) + 2 := Real.sqrt_sq (by positivity)
  linarith

end SumHelpers

/-! ### Fixed-Schedule Backward-Counting BBHT Element Listing (`listAllMarked2`) -/

section ElementListing2

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype D] {b : ℕ} {enc : D ↪ BitString b}

/-- Grover iteration range for stage `j ≥ 1` of backward-counting BBHT element listing. -/
@[expose] def listStageRange (M j : ℕ) : ℕ := max 10 (4 * (Nat.sqrt (M / j) + 2))

/-- Repetition count per stage of `listAllMarked2` ensuring stage failure `≤ δ / (K + 1)`. -/
noncomputable def listStageReps (K : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (4 * (Real.log ((K + 1 : ℝ) / δ) + 1))

theorem listStageReps_lt (K : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (listStageReps K δ : ℝ) < 4 * (Real.log ((K + 1 : ℝ) / δ) + 1) + 1 := by
  unfold listStageReps
  have hlog : 0 ≤ Real.log ((K + 1 : ℝ) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith [Nat.cast_nonneg (α := ℝ) K])
  exact Nat.ceil_lt_add_one (by positivity)

/-- Single stage `j ≥ 1` of `listAllMarked2`: searches for one marked item not yet in `S` using
iteration range `listStageRange M j`, repeated `listStageReps K δ` times, inserting any verified
new element into `S`. -/
noncomputable def listStage2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (K j : ℕ) (δ : ℝ) (S : Finset (Fin M)) : ValueAlg ι D b enc (Finset (Fin M)) :=
  let m := listStageRange M j
  have hm : 0 < m := by unfold m listStageRange; omega
  let hit := groverHitVal2 (enc := enc) hM hm idx₁ idx₂
    (fun q d₁ d₂ => pred q d₁ d₂ && decide (q ∉ S))
  (repeatFind hit (·.isSome) (listStageReps K δ)).map fun o =>
    match o.join with
    | some q => insert q S
    | none => S

/-- Backward-counting BBHT loop over `r` remaining stages (`r` down to `1`). -/
noncomputable def listLoop2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (K : ℕ) (δ : ℝ) : ℕ → Finset (Fin M) → ValueAlg ι D b enc (Finset (Fin M))
  | 0, S => ValueAlg.pure S
  | r + 1, S =>
    (listStage2 (enc := enc) hM idx₁ idx₂ pred K (r + 1) δ S).bind fun S' =>
      listLoop2 hM idx₁ idx₂ pred K δ r S'

/-- **Fixed-Schedule BBHT Element Listing (`listAllMarked2`)**: lists all marked elements of
`fun q => pred q (H (idx₁ q)) (H (idx₂ q))` on `Fin M` given an upper bound `K` on their count. -/
noncomputable def listAllMarked2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (K : ℕ) (δ : ℝ) : ValueAlg ι D b enc (Finset (Fin M)) :=
  listLoop2 (enc := enc) hM idx₁ idx₂ pred K δ K ∅

theorem queries_listStage2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (K j : ℕ) (δ : ℝ) (S : Finset (Fin M)) :
    (listStage2 (enc := enc) hM idx₁ idx₂ pred K j δ S).queries ≤
      listStageReps K δ * (4 * listStageRange M j) := by
  unfold listStage2
  rw [ValueAlg.queries_map]
  exact (queries_repeatFind
    (groverHitVal2 (enc := enc) hM (by unfold listStageRange; omega) idx₁ idx₂
      (fun q d₁ d₂ => pred q d₁ d₂ && decide (q ∉ S)))
    (·.isSome) (listStageReps K δ)).trans_eq (by simp [queries_groverHitVal2])

theorem queries_listLoop2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (K : ℕ) (δ : ℝ) (r : ℕ) (S : Finset (Fin M)) :
    (listLoop2 (enc := enc) hM idx₁ idx₂ pred K δ r S).queries ≤
      ∑ j ∈ range r, listStageReps K δ * (4 * listStageRange M (j + 1)) := by
  induction r generalizing S with
  | zero => simp [listLoop2]
  | succ r ih =>
    rw [listLoop2, ValueAlg.queries_bind, sum_range_succ]
    have h1 := queries_listStage2 (enc := enc) hM idx₁ idx₂ pred K (r + 1) δ S
    have h2 : (univ.sup fun S' : Finset (Fin M) =>
        (listLoop2 (enc := enc) hM idx₁ idx₂ pred K δ r S').queries) ≤
        ∑ j ∈ range r, listStageReps K δ * (4 * listStageRange M (j + 1)) :=
      Finset.sup_le fun S' _ => ih S'
    omega

/-- Query bound for `listAllMarked2`: at most `4 * listStageReps K δ * (10 * K + 8 * √(M * K))`
coherent queries. -/
theorem queries_listAllMarked2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (K : ℕ) (δ : ℝ) :
    ((listAllMarked2 (enc := enc) hM idx₁ idx₂ pred K δ).queries : ℝ) ≤
      4 * (listStageReps K δ : ℝ) * (10 * (K : ℝ) + 8 * Real.sqrt ((M : ℝ) * K)) := by
  have hq := queries_listLoop2 (enc := enc) hM idx₁ idx₂ pred K δ K ∅
  have hq' : ((listAllMarked2 (enc := enc) hM idx₁ idx₂ pred K δ).queries : ℝ) ≤
      ∑ j ∈ range K, (listStageReps K δ : ℝ) * (4 * (listStageRange M (j + 1) : ℝ)) := by
    exact_mod_cast hq
  have hrange_le (j : ℕ) :
      (listStageRange M (j + 1) : ℝ) ≤ 10 + 4 * Real.sqrt ((M : ℝ) / (j + 1 : ℕ)) := by
    unfold listStageRange
    have h1 : (Nat.sqrt (M / (j + 1)) : ℝ) ≤ Real.sqrt (M / (j + 1) : ℕ) :=
      Real.nat_sqrt_le_real_sqrt
    have h2 : Real.sqrt (M / (j + 1) : ℕ) ≤ Real.sqrt ((M : ℝ) / (j + 1 : ℕ)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self M (j + 1)
    have hmax : (max 10 (4 * (Nat.sqrt (M / (j + 1)) + 2)) : ℕ) ≤
        10 + 4 * Nat.sqrt (M / (j + 1)) := by omega
    have hmax' : (max 10 (4 * (Nat.sqrt (M / (j + 1)) + 2)) : ℝ) ≤
        10 + 4 * (Nat.sqrt (M / (j + 1)) : ℝ) := by exact_mod_cast hmax
    have hcast : ((max 10 (4 * (Nat.sqrt (M / (j + 1)) + 2)) : ℕ) : ℝ) =
        max 10 (4 * (Nat.sqrt (M / (j + 1)) + 2) : ℝ) := by push_cast; rfl
    linarith
  calc ((listAllMarked2 (enc := enc) hM idx₁ idx₂ pred K δ).queries : ℝ)
      ≤ ∑ j ∈ range K, (listStageReps K δ : ℝ) * (4 * (listStageRange M (j + 1) : ℝ)) := hq'
    _ = 4 * (listStageReps K δ : ℝ) * ∑ j ∈ range K, (listStageRange M (j + 1) : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
    _ ≤ 4 * (listStageReps K δ : ℝ) *
          ∑ j ∈ range K, (10 + 4 * Real.sqrt ((M : ℝ) / (j + 1 : ℕ))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hrange_le j) (by positivity)
    _ = 4 * (listStageReps K δ : ℝ) *
          (10 * (K : ℝ) + 4 * Real.sqrt M * ∑ j ∈ range K, (1 : ℝ) / Real.sqrt (j + 1 : ℕ)) := by
        congr 1
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (K : ℝ) 10, mul_sum]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [Real.sqrt_div (Nat.cast_nonneg M)]
        ring
    _ ≤ 4 * (listStageReps K δ : ℝ) * (10 * (K : ℝ) + 4 * Real.sqrt M * (2 * Real.sqrt K)) := by
        gcongr
        exact sum_inv_sqrt_le K
    _ = 4 * (listStageReps K δ : ℝ) * (10 * (K : ℝ) + 8 * Real.sqrt ((M : ℝ) * K)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg M)]
        ring

/-- Single-stage invariant for `listStage2`: if `S ⊆ Marked` and `(Marked \ S).card ≤ r + 1`,
then after stage `r + 1`, with probability `≥ 1 - δ / (K + 1)` the updated set `S'` satisfies
`S' ⊆ Marked` and `(Marked \ S').card ≤ r`. -/
private theorem listStage2_spec {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    {K r : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (H : ι → D) (S : Finset (Fin M))
    (hS_sub : S ⊆ univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) = true)
    (hrem : ((univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) = true) \ S).card ≤
      r + 1) :
    1 - δ / (K + 1 : ℝ) ≤
      (listStage2 (enc := enc) hM idx₁ idx₂ pred K (r + 1) δ S).prob H
        (fun S' =>
          S' ⊆ (univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) = true) ∧
          ((univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) =
            true) \ S').card ≤ r) := by
  set Marked := univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) = true
  set m := listStageRange M (r + 1)
  have hm : 0 < m := by unfold m listStageRange; omega
  let hit := groverHitVal2 (enc := enc) hM hm idx₁ idx₂
    (fun q d₁ d₂ => pred q d₁ d₂ && decide (q ∉ S))
  -- Every `some q` returned by `hit` lies in `Marked \ S` with probability 1 (zero false
  -- positives!).
  have hbad_zero :
      (repeatFind hit (·.isSome) (listStageReps K δ)).prob H
        (fun o => ∃ a, o = some a ∧
          ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧ q ∉ S)) = 0 := by
    have hle := prob_repeatFind_bad_le hit (·.isSome)
      (fun a => ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧ q ∉ S)) (listStageReps K δ) H
    have hhit_bad : hit.prob H (fun a => a.isSome ∧ ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧
      q ∉ S)) = 0 := by
      have h0 := groverHitVal2_sound (enc := enc) hM hm idx₁ idx₂
        (fun q d₁ d₂ => pred q d₁ d₂ && decide (q ∉ S)) H
      have hle0 : hit.prob H (fun a => a.isSome ∧ ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧ q ∉ S)) ≤
          hit.prob H (fun a => ∃ q, a = some q ∧
            (pred q (H (idx₁ q)) (H (idx₂ q)) && decide (q ∉ S)) = false) := by
        refine ValueAlg.prob_mono _ _ fun a ha => ?_
        rcases ha with ⟨_, q, rfl, hnot⟩
        refine ⟨q, rfl, ?_⟩
        by_contra htrue
        have hbool : (pred q (H (idx₁ q)) (H (idx₂ q)) && decide (q ∉ S)) = true :=
          Bool.eq_true_of_not_eq_false htrue
        rw [Bool.and_eq_true, decide_eq_true_eq] at hbool
        exact hnot ⟨mem_filter.mpr ⟨mem_univ q, hbool.1⟩, hbool.2⟩
      linarith [ValueAlg.prob_nonneg hit H
        (fun a => a.isSome ∧ ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧ q ∉ S))]
    rw [hhit_bad, mul_zero] at hle
    linarith [ValueAlg.prob_nonneg (repeatFind hit (·.isSome) (listStageReps K δ)) H
      (fun o => ∃ a, o = some a ∧ ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧ q ∉ S))]
  -- Split on whether `(Marked \ S).card ≤ r` already or `= r + 1`.
  rcases Nat.lt_or_eq_of_le hrem with hlt | heq
  · -- Already `≤ r`: any valid update (including `none`) keeps `S' ⊆ Marked` and `card ≤ r`!
    have hgood_prob :
        (listStage2 (enc := enc) hM idx₁ idx₂ pred K (r + 1) δ S).prob H
          (fun S' => S' ⊆ Marked ∧ (Marked \ S').card ≤ r) ≥ 1 := by
      rw [listStage2, ValueAlg.prob_map]
      have hcomp := ValueAlg.prob_compl (repeatFind hit (·.isSome) (listStageReps K δ)) H
        (fun o => ∃ a, o = some a ∧ ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧ q ∉ S))
      rw [hbad_zero, sub_zero] at hcomp
      rw [← hcomp]
      refine ValueAlg.prob_mono _ _ fun o ho => ?_
      cases o with
      | none => simp only [Option.join, Option.bind_none]; exact ⟨hS_sub, by omega⟩
      | some a =>
        cases a with
        | none => simp only [Option.join, Option.bind_some, id_eq]; exact ⟨hS_sub, by omega⟩
        | some q =>
          have hq : q ∈ Marked ∧ q ∉ S := by
            by_contra hnot
            exact ho ⟨some q, rfl, q, rfl, hnot⟩
          refine ⟨insert_subset hq.1 hS_sub, ?_⟩
          have hsub : Marked \ insert q S ⊆ Marked \ S :=
            sdiff_subset_sdiff Subset.rfl (subset_insert q S)
          exact (card_le_card hsub).trans (by omega)
    have hδ_nn : 0 ≤ δ / (K + 1 : ℝ) := by positivity
    linarith
  · -- Exactly `r + 1` unfound marked items remain: `repeatFind` succeeds with prob `≥ 1 - δ/(K+1)`.
    have hwt_eq : weight (fun q : Fin M =>
        pred q (H (idx₁ q)) (H (idx₂ q)) && decide (q ∉ S)) = r + 1 := by
      have hf : (univ.filter fun q : Fin M =>
          (pred q (H (idx₁ q)) (H (idx₂ q)) && decide (q ∉ S)) = true) = Marked \ S := by
        ext q
        simp [Marked]
      unfold weight
      rw [hf, heq]
    have hhit_ge : (32 / 100 : ℝ) ≤ hit.prob H (·.isSome) := by
      rw [groverHitVal2_prob_some, hwt_eq]
      exact avgSinSq_ge_of_weight_ge hM (Nat.succ_pos r)
        (heq ▸ (card_le_univ (Marked \ S)).trans_eq (Fintype.card_fin M))
        (le_max_left _ _) (four_sqrt_div_le_stageRange M (r + 1) (Nat.succ_pos r))
    have hnone_le : (repeatFind hit (·.isSome) (listStageReps K δ)).prob H (· = none) ≤
        δ / (K + 1 : ℝ) := by
      rw [prob_repeatFind_none]
      have hR_ge : 4 * (Real.log ((K + 1 : ℝ) / δ) + 1) ≤ (listStageReps K δ : ℝ) := Nat.le_ceil _
      have hlog_pos : 0 < Real.log ((K + 1 : ℝ) / δ) := by
        refine Real.log_pos ?_
        rw [one_lt_div hδ0]
        have : (1 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast Nat.succ_pos K
        linarith
      have hbase : 1 - hit.prob H (·.isSome) ≤ Real.exp (-(32 / 100 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(32 / 100 : ℝ))]
      calc (1 - hit.prob H (·.isSome)) ^ listStageReps K δ
          ≤ Real.exp (-(32 / 100 : ℝ)) ^ listStageReps K δ :=
            pow_le_pow_left₀ (by linarith [hit.prob_le_one H (·.isSome)]) hbase _
        _ = Real.exp (-((listStageReps K δ : ℝ) * (32 / 100))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log ((K + 1 : ℝ) / δ)) := by
            refine Real.exp_le_exp.mpr ?_
            linarith
        _ = δ / (K + 1 : ℝ) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    -- Also `repeatFind` never outputs `some none` because `good` is `·.isSome`!
    have hsome_none :
        (repeatFind hit (·.isSome) (listStageReps K δ)).prob H (· = some none) = 0 := by
      have hle := prob_repeatFind_bad_le hit (·.isSome) (· = none) (listStageReps K δ) H
      have h0 : hit.prob H (fun a => a.isSome ∧ a = none) = 0 := by
        rw [ValueAlg.prob_eq_measureProb]
        unfold measureProb
        have hempty : (univ.filter fun p =>
            (hit.readout p).isSome ∧ hit.readout p = none) = ∅ := by
          rw [filter_eq_empty_iff]
          intro p _; rintro ⟨h1, h2⟩; rw [h2] at h1; simp at h1
        rw [hempty, sum_empty]
      have hsame : (repeatFind hit (·.isSome) (listStageReps K δ)).prob H (· = some none) =
          (repeatFind hit (·.isSome) (listStageReps K δ)).prob H
            (fun o => ∃ a, o = some a ∧ a = none) := by
        congr 1; funext o; simp
      rw [hsame]
      rw [h0, mul_zero] at hle
      linarith [ValueAlg.prob_nonneg (repeatFind hit (·.isSome) (listStageReps K δ)) H
        (fun o => ∃ a, o = some a ∧ a = none)]
    -- Combine: failure implies `o = none ∨ o = some none ∨ bad insert`.
    rw [listStage2, ValueAlg.prob_map]
    set Pfail : Option (Option (Fin M)) → Prop := fun o =>
      ¬ (let S' := match o.join with | some q => insert q S | none => S
         S' ⊆ Marked ∧ (Marked \ S').card ≤ r)
    have hfail_le : (repeatFind hit (·.isSome) (listStageReps K δ)).prob H Pfail ≤
        δ / (K + 1 : ℝ) := by
      have hmono : (repeatFind hit (·.isSome) (listStageReps K δ)).prob H Pfail ≤
          (repeatFind hit (·.isSome) (listStageReps K δ)).prob H
            (fun o => (o = none ∨ o = some none) ∨
              (∃ a, o = some a ∧ ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧ q ∉ S))) := by
        refine ValueAlg.prob_mono _ _ fun o ho => ?_
        cases o with
        | none => exact Or.inl (Or.inl rfl)
        | some a =>
          cases a with
          | none => exact Or.inl (Or.inr rfl)
          | some q =>
            right
            refine ⟨some q, rfl, q, rfl, fun ⟨hqM, hqS⟩ => ho ?_⟩
            simp only [Option.join, Option.bind_some, id_eq]
            refine ⟨insert_subset hqM hS_sub, ?_⟩
            have hcard_drop : (Marked \ insert q S).card + 1 = (Marked \ S).card := by
              have hmem : q ∈ Marked \ S := mem_sdiff.mpr ⟨hqM, hqS⟩
              have heq_erase : Marked \ insert q S = (Marked \ S).erase q := by
                ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
              rw [heq_erase, card_erase_add_one hmem]
            omega
      have hu1 := ValueAlg.prob_or_le (repeatFind hit (·.isSome) (listStageReps K δ)) H
        (fun o => o = none ∨ o = some none)
        (fun o => ∃ a, o = some a ∧ ∃ q, a = some q ∧ ¬ (q ∈ Marked ∧ q ∉ S))
      have hu2 := ValueAlg.prob_or_le (repeatFind hit (·.isSome) (listStageReps K δ)) H
        (· = none) (· = some none)
      linarith
    have hcomp := ValueAlg.prob_compl (repeatFind hit (·.isSome) (listStageReps K δ)) H
      (fun o =>
        let S' := match o.join with | some q => insert q S | none => S
        S' ⊆ Marked ∧ (Marked \ S').card ≤ r)
    linarith

/-- **Specification of `listAllMarked2`**: whenever the 2-lookup predicate has at most `K` marked
items, `listAllMarked2` outputs the EXACT set of marked items with probability at least `1 - δ`. -/
theorem listAllMarked2_spec {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    {K : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (H : ι → D)
    (hcard : (univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) = true).card ≤ K) :
    1 - δ ≤ (listAllMarked2 (enc := enc) hM idx₁ idx₂ pred K δ).prob H
      (· = univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) = true) := by
  set Marked := univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) = true
  have hind : ∀ r : ℕ, ∀ S : Finset (Fin M), S ⊆ Marked → (Marked \ S).card ≤ r →
      1 - (r : ℝ) * (δ / (K + 1 : ℝ)) ≤
        (listLoop2 (enc := enc) hM idx₁ idx₂ pred K δ r S).prob H (· = Marked) := by
    intro r
    induction r with
    | zero =>
      intro S hsub hrem
      have heq : S = Marked := by
        have hzero : Marked \ S = ∅ := card_eq_zero.mp (Nat.le_zero.mp hrem)
        exact Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp hzero)
      simp [listLoop2, heq]
    | succ r ih =>
      intro S hsub hrem
      rw [listLoop2]
      have hstage := listStage2_spec (enc := enc) hM idx₁ idx₂ pred (K := K) (r := r)
        hδ0 hδ1 H S hsub hrem
      have hcomb := ValueAlg.prob_bind_ge
        (listStage2 (enc := enc) hM idx₁ idx₂ pred K (r + 1) δ S)
        (fun S' => listLoop2 hM idx₁ idx₂ pred K δ r S') H
        (fun S' => S' ⊆ Marked ∧ (Marked \ S').card ≤ r) (· = Marked)
        (ε₁ := δ / (K + 1 : ℝ)) (ε₂ := (r : ℝ) * (δ / (K + 1 : ℝ)))
        (by positivity) hstage (fun S' hS' => ih S' hS'.1 hS'.2)
      have hring : 1 - (δ / (K + 1 : ℝ) + (r : ℝ) * (δ / (K + 1 : ℝ))) =
          1 - ((r + 1 : ℕ) : ℝ) * (δ / (K + 1 : ℝ)) := by push_cast; ring
      linarith
  have hK := hind K ∅ (empty_subset _) (by simpa using hcard)
  have hle : (K : ℝ) * (δ / (K + 1 : ℝ)) ≤ δ := by
    have hpos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith
  unfold listAllMarked2
  linarith

end ElementListing2

/-! ### Prefix Element Listing via Binary Search (`listFirstMarked2`) -/

section PrefixListing

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype D] {b : ℕ} {enc : D ↪ BitString b}

/-- One binary-search halving step on `[lo, hi] ⊆ [0, M]` using `thresholdTestVal2` with threshold
`L` and per-step error `δ_step`. -/
noncomputable def binSearchStep2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (L : ℕ) (hL : 0 < L) (δ_step : ℝ) (st : Fin (M + 1) × Fin (M + 1)) :
    ValueAlg ι D b enc (Fin (M + 1) × Fin (M + 1)) :=
  if hgap : st.1.1 + 1 < st.2.1 then
    let mid : ℕ := (st.1.1 + st.2.1) / 2
    (thresholdTestVal2 (enc := enc) hM idx₁ idx₂
      (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < mid))
      (L : ℝ) (Nat.cast_pos.mpr hL) δ_step).map fun isHigh =>
        if isHigh then (st.1, ⟨mid, by omega⟩) else (⟨mid, by omega⟩, st.2)
  else ValueAlg.pure st

/-- `steps` iterations of binary search. -/
noncomputable def binSearchLoop2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (L : ℕ) (hL : 0 < L) (δ_step : ℝ) :
    ℕ → Fin (M + 1) × Fin (M + 1) → ValueAlg ι D b enc (Fin (M + 1) × Fin (M + 1))
  | 0, st => ValueAlg.pure st
  | s + 1, st =>
    (binSearchStep2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step st).bind fun st' =>
      binSearchLoop2 hM idx₁ idx₂ pred L hL δ_step s st'

/-- **Prefix Element Listing (`listFirstMarked2`)**: finds a prefix cutoff `hi ≤ M` and lists all
marked elements in `[0, hi)` so that with probability `≥ 1 - δ`:
1. `S = {q : Fin M | pred q = true ∧ q.1 < hi}`,
2. `S.card ≤ 2 * L`, and
3. either `hi = M` (so `S` contains ALL marked elements of `Fin M`) or `L ≤ S.card` (so `S`
   contains the first `L` marked elements of `Fin M`). -/
noncomputable def listFirstMarked2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (L : ℕ) (hL : 0 < L) (δ : ℝ) : ValueAlg ι D b enc (Finset (Fin M) × Fin (M + 1)) :=
  if M ≤ 2 * L then
    (listAllMarked2 (enc := enc) hM idx₁ idx₂ pred M δ).map fun S => (S, ⟨M, Nat.lt_succ_self M⟩)
  else
    let steps := Nat.clog 2 (M + 1)
    let δ_step := δ / (2 * ((steps + 2 : ℕ) : ℝ))
    let initCheck :=
      (thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred (L : ℝ) (Nat.cast_pos.mpr hL) δ_step).map
        fun isHigh =>
          if isHigh then (⟨0, Nat.succ_pos M⟩, ⟨M, Nat.lt_succ_self M⟩)
          else (⟨M, Nat.lt_succ_self M⟩, ⟨M, Nat.lt_succ_self M⟩)
    let findCutoff := initCheck.bind fun st =>
      binSearchLoop2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step steps st
    findCutoff.bind fun st =>
      (listAllMarked2 (enc := enc) hM idx₁ idx₂
        (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1)) (2 * L) (δ / 2)).map
        fun S => (S, st.2)

private theorem queries_binSearchLoop2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    (L : ℕ) (hL : 0 < L) (δ_step : ℝ) (steps : ℕ) (st : Fin (M + 1) × Fin (M + 1)) :
    (binSearchLoop2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step steps st).queries ≤
      steps * (4 * samplingQueries M (L : ℝ) δ_step) := by
  induction steps generalizing st with
  | zero => simp [binSearchLoop2]
  | succ s ih =>
    rw [binSearchLoop2, ValueAlg.queries_bind]
    have h1 : (binSearchStep2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step st).queries ≤
        4 * samplingQueries M (L : ℝ) δ_step := by
      unfold binSearchStep2
      split_ifs
      · simp [queries_thresholdTestVal2]
      · simp
    have h2 : (univ.sup fun st' : Fin (M + 1) × Fin (M + 1) =>
        (binSearchLoop2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step s st').queries) ≤
        s * (4 * samplingQueries M (L : ℝ) δ_step) := Finset.sup_le fun st' _ => ih st'
    have : (s + 1) * (4 * samplingQueries M (L : ℝ) δ_step) =
        4 * samplingQueries M (L : ℝ) δ_step + s * (4 * samplingQueries M (L : ℝ) δ_step) := by
      ring
    omega

/-- Query bound for `listFirstMarked2`: `O(√(M · L) · (log(M / δ) + 2)²)` coherent queries. -/
theorem queries_listFirstMarked2 {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((listFirstMarked2 (enc := enc) hM idx₁ idx₂ pred L hL δ).queries : ℝ) ≤
      (Nat.clog 2 (M + 1) + 1 : ℝ) * 92160004 * Real.sqrt ((M : ℝ) / L) *
          (Real.log (2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / δ) + 1) +
        4 * (listStageReps (2 * L) (δ / 2) : ℝ) *
          (20 * (L : ℝ) + 8 * Real.sqrt ((M : ℝ) * (2 * L))) +
        4 * (listStageReps M δ : ℝ) * (18 * Real.sqrt ((M : ℝ) * (2 * L))) := by
  unfold listFirstMarked2
  split_ifs with hsmall
  · simp only [ValueAlg.queries_map]
    have hq := queries_listAllMarked2 (enc := enc) hM idx₁ idx₂ pred M δ
    have hM_le : (M : ℝ) ≤ Real.sqrt ((M : ℝ) * (2 * L)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg M) (by positivity), sq]
      have hsmall' : (M : ℝ) ≤ 2 * L := by exact_mod_cast hsmall
      nlinarith
    have hsqrtM : Real.sqrt ((M : ℝ) * M) = M := Real.sqrt_mul_self (Nat.cast_nonneg M)
    rw [hsqrtM] at hq
    have h1 : 0 ≤ (Nat.clog 2 (M + 1) + 1 : ℝ) * 92160004 * Real.sqrt ((M : ℝ) / L) *
        (Real.log (2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / δ) + 1) := by
      have hlog : 0 ≤ Real.log (2 * ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) / δ) := by
        refine Real.log_nonneg ?_
        rw [one_le_div hδ0]
        have : (1 : ℝ) ≤ ((Nat.clog 2 (M + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        linarith
      positivity
    have h2 : 0 ≤ 4 * (listStageReps (2 * L) (δ / 2) : ℝ) *
        (20 * (L : ℝ) + 8 * Real.sqrt ((M : ℝ) * (2 * L))) := by positivity
    nlinarith [hq, hM_le, h1, h2]
  · push Not at hsmall
    set steps := Nat.clog 2 (M + 1)
    set δ_step := δ / (2 * ((steps + 2 : ℕ) : ℝ))
    have hδs0 : 0 < δ_step := by positivity
    have hδs1 : δ_step < 1 := by
      dsimp only [δ_step]
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ ((steps + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ steps + 2 by omega)
      linarith
    have hLM : (L : ℝ) ≤ M := by exact_mod_cast (show L ≤ M by omega)
    have hthresh := (thresholdTestVal2_spec (enc := enc) hM idx₁ idx₂ pred
      (Nat.cast_pos.mpr hL) hLM hδs0 hδs1).1
    have hq_nat :
        (((thresholdTestVal2 (enc :=
          enc) hM idx₁ idx₂ pred (L : ℝ) (Nat.cast_pos.mpr hL) δ_step).map
            (fun isHigh => if isHigh then (⟨0, Nat.succ_pos M⟩, ⟨M, Nat.lt_succ_self M⟩)
              else (⟨M, Nat.lt_succ_self M⟩, ⟨M, Nat.lt_succ_self M⟩))).bind
            (fun st => binSearchLoop2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step steps st) |>.bind
            (fun st => (listAllMarked2 (enc := enc) hM idx₁ idx₂
              (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1)) (2 * L) (δ / 2)).map
              (fun S => (S, st.2)))).queries ≤
        (steps + 1) * (4 * samplingQueries M (L : ℝ) δ_step) +
          (univ.sup fun st : Fin (M + 1) × Fin (M + 1) =>
            (listAllMarked2 (enc := enc) hM idx₁ idx₂
              (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1)) (2 * L) (δ / 2)).queries) := by
      rw [ValueAlg.queries_bind, ValueAlg.queries_bind, ValueAlg.queries_map]
      have h1 : (thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred (L : ℝ)
          (Nat.cast_pos.mpr hL) δ_step).queries = 4 * samplingQueries M (L : ℝ) δ_step :=
        queries_thresholdTestVal2 hM idx₁ idx₂ pred (L : ℝ) (Nat.cast_pos.mpr hL) δ_step
      have h2 : (univ.sup fun st : Fin (M + 1) × Fin (M + 1) =>
          (binSearchLoop2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step steps st).queries) ≤
          steps * (4 * samplingQueries M (L : ℝ) δ_step) :=
        Finset.sup_le fun st _ => queries_binSearchLoop2 hM idx₁ idx₂ pred L hL δ_step steps st
      have h3 : (univ.sup fun st : Fin (M + 1) × Fin (M + 1) =>
          ((listAllMarked2 (enc := enc) hM idx₁ idx₂
            (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1)) (2 * L) (δ / 2)).map
            fun S => (S, st.2)).queries) =
          univ.sup fun st : Fin (M + 1) × Fin (M + 1) =>
            (listAllMarked2 (enc := enc) hM idx₁ idx₂
              (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1)) (2 * L) (δ / 2)).queries := by
        simp only [ValueAlg.queries_map]
      rw [h1, h3]
      have : (steps + 1) * (4 * samplingQueries M (L : ℝ) δ_step) =
          4 * samplingQueries M (L : ℝ) δ_step +
            steps * (4 * samplingQueries M (L : ℝ) δ_step) := by
        ring
      omega
    have hlist_sup :
        ((univ.sup fun st : Fin (M + 1) × Fin (M + 1) =>
          (listAllMarked2 (enc := enc) hM idx₁ idx₂
            (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1)) (2 * L) (δ / 2)).queries : ℕ)
              : ℝ) ≤
        4 * (listStageReps (2 * L) (δ / 2) : ℝ) *
          (20 * (L : ℝ) + 8 * Real.sqrt ((M : ℝ) * (2 * L))) := by
      have : Nonempty (Fin (M + 1) × Fin (M + 1)) :=
        ⟨(⟨0, Nat.succ_pos M⟩, ⟨0, Nat.succ_pos M⟩)⟩
      obtain ⟨st₀, _, hst₀⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin (M + 1) × Fin (M + 1)))
        univ_nonempty (fun st =>
          (listAllMarked2 (enc := enc) hM idx₁ idx₂
            (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1)) (2 * L) (δ / 2)).queries)
      rw [hst₀]
      have hq := queries_listAllMarked2 (enc := enc) hM idx₁ idx₂
        (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st₀.2.1)) (2 * L) (δ / 2)
      push_cast at hq
      linarith
    have hinv_δ : 1 / δ_step = 2 * ((steps + 2 : ℕ) : ℝ) / δ := by
      dsimp only [δ_step]; field_simp
    have hthresh' : ((4 * samplingQueries M (L : ℝ) δ_step : ℕ) : ℝ) ≤
        92160004 * Real.sqrt ((M : ℝ) / L) *
          (Real.log (2 * ((steps + 2 : ℕ) : ℝ) / δ) + 1) := by
      rw [← hinv_δ, ← queries_thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred (L : ℝ)
        (Nat.cast_pos.mpr hL) δ_step]
      exact hthresh
    have hq_real := (Nat.cast_le (α := ℝ)).mpr hq_nat
    push_cast at hq_real
    have hnn3 : 0 ≤ 4 * (listStageReps M δ : ℝ) * (18 * Real.sqrt ((M : ℝ) * (2 * L))) := by
      positivity
    have hmul : ((steps : ℝ) + 1) * (4 * (samplingQueries M (L : ℝ) δ_step : ℝ)) ≤
        ((steps : ℝ) + 1) * 92160004 * Real.sqrt ((M : ℝ) / L) *
          (Real.log (2 * ((steps + 2 : ℕ) : ℝ) / δ) + 1) := by
      have hm := mul_le_mul_of_nonneg_left hthresh' (show (0 : ℝ) ≤ (steps : ℝ) + 1 by positivity)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hm
      linarith
    dsimp only
    linarith

/-- **Specification of `listFirstMarked2`**: with probability at least `1 - δ`, the returned pair
`(S, hi)` satisfies:
1. `S = {q : Fin M | pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < hi.1}`,
2. `S.card ≤ 2 * L`, and
3. either `hi.1 = M` (every marked element of `Fin M` is in `S`) or `L ≤ S.card`. -/
theorem listFirstMarked2_spec {M : ℕ} (hM : 0 < M)
    (idx₁ idx₂ : Fin M → ι) (pred : Fin M → D → D → Bool)
    {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (H : ι → D) :
    1 - δ ≤ (listFirstMarked2 (enc := enc) hM idx₁ idx₂ pred L hL δ).prob H
      (fun (S, hi) =>
        S = (univ.filter fun q : Fin M =>
          pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < hi.1) ∧
        S.card ≤ 2 * L ∧ (hi.1 = M ∨ L ≤ S.card)) := by
  unfold listFirstMarked2
  split_ifs with hsmall
  · rw [ValueAlg.prob_map]
    have h := listAllMarked2_spec (enc := enc) hM idx₁ idx₂ pred (K := M) hδ0 hδ1 H
      ((card_le_univ _).trans_eq (Fintype.card_fin M))
    have hmono :
        (listAllMarked2 (enc := enc) hM idx₁ idx₂ pred M δ).prob H
          (· = univ.filter fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q)) = true) ≤
        (listAllMarked2 (enc := enc) hM idx₁ idx₂ pred M δ).prob H
          (fun S => (fun p : Finset (Fin M) × Fin (M + 1) =>
            p.1 = (univ.filter fun q : Fin M =>
              pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < p.2.1) ∧
            p.1.card ≤ 2 * L ∧ (p.2.1 = M ∨ L ≤ p.1.card)) (S, ⟨M, Nat.lt_succ_self M⟩)) := by
      refine ValueAlg.prob_mono _ _ fun S hS => ?_
      subst hS
      refine ⟨by ext q; simp, ?_, Or.inl rfl⟩
      exact ((card_le_univ _).trans_eq (Fintype.card_fin M)).trans hsmall
    have hcongr :
        (listAllMarked2 (enc := enc) hM idx₁ idx₂ pred M δ).prob H
          (fun S => (fun p : Finset (Fin M) × Fin (M + 1) =>
            p.1 = (univ.filter fun q : Fin M =>
              pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < p.2.1) ∧
            p.1.card ≤ 2 * L ∧ (p.2.1 = M ∨ L ≤ p.1.card)) (S, ⟨M, Nat.lt_succ_self M⟩)) =
        (listAllMarked2 (enc := enc) hM idx₁ idx₂ pred M δ).prob H
          (fun S => (fun (S, hi) =>
            S = (univ.filter fun q : Fin M =>
              pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < hi.1) ∧
            S.card ≤ 2 * L ∧ (hi.1 = M ∨ L ≤ S.card)) (S, (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1))))
          := prob_congr_pred _ _ fun _ => Iff.rfl
    simpa [hcongr] using h.trans hmono
  · push Not at hsmall
    set steps := Nat.clog 2 (M + 1)
    set δ_step := δ / (2 * ((steps + 2 : ℕ) : ℝ))
    have hδs0 : 0 < δ_step := by positivity
    have hδs1 : δ_step < 1 := by
      dsimp only [δ_step]
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ ((steps + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ steps + 2 by omega)
      linarith
    have hLM : (L : ℝ) ≤ M := by exact_mod_cast (show L ≤ M by omega)
    let cnt (r : ℕ) : ℕ := #{q : Fin M | pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < r}
    have hcnt_step (r : ℕ) : cnt (r + 1) ≤ cnt r + 1 := by
      by_cases hr : r < M
      · have hsub : (univ.filter fun q : Fin M =>
            pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < r + 1) ⊆
            insert ⟨r, hr⟩ (univ.filter fun q : Fin M =>
              pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < r) := by
          intro q hq
          simp only [mem_filter, mem_univ, true_and, mem_insert] at hq ⊢
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq.2) with hlt | heq
          · exact Or.inr ⟨hq.1, hlt⟩
          · exact Or.inl (Fin.ext heq)
        exact (card_le_card hsub).trans (card_insert_le _ _)
      · have heq : cnt (r + 1) = cnt r := by
          dsimp only [cnt]
          congr 1; ext q; simp only [mem_filter, mem_univ, true_and]
          constructor <;> rintro ⟨h1, _⟩ <;> exact ⟨h1, by omega⟩
        omega
    -- Good invariant after `k` remaining steps: `hi - lo ≤ 2^k`, `cnt lo < 2 L`, and `(hi = M ∨ L <
    -- cnt hi)`.
    let GoodSt (k : ℕ) (st : Fin (M + 1) × Fin (M + 1)) : Prop :=
      st.1.1 ≤ st.2.1 ∧ st.2.1 - st.1.1 ≤ 2 ^ k ∧ cnt st.1.1 < 2 * L ∧
        (st.2.1 = M ∨ L < cnt st.2.1)
    -- Step 1: initial check establishes `GoodSt steps` with probability `≥ 1 - δ_step`.
    have hinit_good :
        1 - δ_step ≤
          ((thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred (L : ℝ)
              (Nat.cast_pos.mpr hL) δ_step).map
            fun isHigh =>
              if isHigh then (⟨0, Nat.succ_pos M⟩, ⟨M, Nat.lt_succ_self M⟩)
              else (⟨M, Nat.lt_succ_self M⟩, ⟨M, Nat.lt_succ_self M⟩)).prob H (GoodSt steps) := by
      rw [ValueAlg.prob_map]
      obtain ⟨_, hlo, hhi⟩ := thresholdTestVal2_spec (enc := enc) hM idx₁ idx₂ pred
        (Nat.cast_pos.mpr hL) hLM hδs0 hδs1
      have hpow : M ≤ 2 ^ steps := by
        dsimp only [steps]
        have := Nat.le_pow_clog (show 1 < 2 by decide) (M + 1)
        omega
      have hcnt0 : cnt 0 = 0 := by simp [cnt]
      have hwt_M : weight (fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q))) = cnt M := by
        unfold weight; dsimp only [cnt]
        congr 1; ext q; simp
      by_cases hgt : 2 * L ≤ cnt M
      · -- `cnt M ≥ 2 L ≥ (3/2) L`, so `isHigh = true` with prob `≥ 1 - δ_step`.
        have h32 : (3 / 2 : ℝ) * (L : ℝ) ≤
            (weight (fun q : Fin M => pred q (H (idx₁ q)) (H (idx₂ q))) : ℝ) := by
          rw [hwt_M]
          have : (2 * L : ℝ) ≤ cnt M := by exact_mod_cast hgt
          linarith
        refine (hhi H h32).trans (ValueAlg.prob_mono _ _ fun b hb => ?_)
        rw [hb]
        simp only [↓reduceIte, GoodSt, Nat.zero_le, Nat.sub_zero, hpow, hcnt0, true_and]
        exact ⟨by omega, Or.inl trivial⟩
      · push Not at hgt
        -- `cnt M < 2 L`: BOTH `true` and `false` satisfy `GoodSt steps`!
        have h1 : (1 : ℝ) ≤ (thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred (L : ℝ)
            (Nat.cast_pos.mpr hL) δ_step).prob H
            (fun b => GoodSt steps (if b then (⟨0, Nat.succ_pos M⟩, ⟨M, Nat.lt_succ_self M⟩)
              else (⟨M, Nat.lt_succ_self M⟩, ⟨M, Nat.lt_succ_self M⟩))) := by
          have hall : ∀ b : Bool, GoodSt steps (if b then (⟨0, Nat.succ_pos M⟩, ⟨M,
            Nat.lt_succ_self M⟩)
              else (⟨M, Nat.lt_succ_self M⟩, ⟨M, Nat.lt_succ_self M⟩)) := by
            intro b; cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, GoodSt, le_rfl, Nat.sub_self,
                Nat.zero_le, true_and]
              exact ⟨hgt, Or.inl trivial⟩
            · simp only [↓reduceIte, GoodSt, Nat.zero_le, Nat.sub_zero, hpow, hcnt0, true_and]
              exact ⟨by omega, Or.inl trivial⟩
          rw [ValueAlg.prob_eq_measureProb]
          simp only [hall, filter_true, measureProb_univ, ValueAlg.norm_finalState, one_pow, le_rfl]
        linarith
    -- Step 2: binary search loop preserves `GoodSt` down to `k = 0`.
    have hloop : ∀ k : ℕ, ∀ st : Fin (M + 1) × Fin (M + 1), GoodSt k st →
        1 - (k : ℝ) * δ_step ≤
          (binSearchLoop2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step k st).prob H (GoodSt 0) := by
      intro k
      induction k with
      | zero =>
        intro st hst
        simp [binSearchLoop2, hst]
      | succ k ih =>
        intro st hst
        rw [binSearchLoop2]
        have hstep : 1 - δ_step ≤
            (binSearchStep2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step st).prob H (GoodSt k) := by
          unfold binSearchStep2
          split_ifs with hgap
          · rw [ValueAlg.prob_map]
            set mid := (st.1.1 + st.2.1) / 2
            have hmid_lo : st.1.1 ≤ mid := by omega
            have hmid_hi : mid ≤ st.2.1 := by omega
            have hhalf1 : mid - st.1.1 ≤ 2 ^ k := by
              have : st.2.1 - st.1.1 ≤ 2 ^ (k + 1) := hst.2.1
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
            have hhalf2 : st.2.1 - mid ≤ 2 ^ k := by
              have : st.2.1 - st.1.1 ≤ 2 ^ (k + 1) := hst.2.1
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
            obtain ⟨_, hlo, hhi⟩ := thresholdTestVal2_spec (enc := enc) hM idx₁ idx₂
              (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < mid))
              (Nat.cast_pos.mpr hL) hLM hδs0 hδs1
            have hwt_mid : weight (fun q : Fin M =>
                pred q (H (idx₁ q)) (H (idx₂ q)) && decide (q.1 < mid)) = cnt mid := by
              simp only [weight, cnt, Bool.and_eq_true, decide_eq_true_eq]
            by_cases h1 : cnt mid ≤ L
            · have hle : (weight (fun q : Fin M =>
                  pred q (H (idx₁ q)) (H (idx₂ q)) && decide (q.1 < mid)) : ℝ) ≤ L := by
                rw [hwt_mid]
                exact_mod_cast h1
              have hprob_f : 1 - δ_step ≤
                  (thresholdTestVal2 (enc := enc) hM idx₁ idx₂
                    (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < mid))
                    (L : ℝ) (Nat.cast_pos.mpr hL) δ_step).prob H (· = false) := by
                have hc := ValueAlg.prob_compl (thresholdTestVal2 (enc := enc) hM idx₁ idx₂
                    (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < mid))
                    (L : ℝ) (Nat.cast_pos.mpr hL) δ_step) H (· = true)
                rw [prob_congr_pred (Q := (· = false)) _ _ (fun b => by cases b <;> simp)] at hc
                linarith [hlo H hle]
              refine hprob_f.trans (ValueAlg.prob_mono _ _ fun b hb => ?_)
              rw [hb]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hmid_hi, hhalf2, by change cnt mid < 2 * L; omega, hst.2.2.2⟩
            · by_cases h2 : 2 * L ≤ cnt mid
              · have hge : (3 / 2 : ℝ) * (L : ℝ) ≤
                    (weight (fun q : Fin M =>
                      pred q (H (idx₁ q)) (H (idx₂ q)) && decide (q.1 < mid)) : ℝ) := by
                  rw [hwt_mid]
                  have : (2 * L : ℝ) ≤ cnt mid := by exact_mod_cast h2
                  linarith
                refine (hhi H hge).trans (ValueAlg.prob_mono _ _ fun b hb => ?_)
                rw [hb]
                simp only [↓reduceIte]
                exact ⟨hmid_lo, hhalf1, hst.2.2.1, Or.inr (by change L < cnt mid; omega)⟩
              · -- `L < cnt mid < 2 L`: BOTH branches satisfy `GoodSt k`!
                push Not at h1 h2
                have hall : ∀ b : Bool, GoodSt k
                    (if b then (st.1, ⟨mid, by omega⟩) else (⟨mid, by omega⟩, st.2)) := by
                  intro b; cases b
                  · exact ⟨hmid_hi, hhalf2, h2, hst.2.2.2⟩
                  · exact ⟨hmid_lo, hhalf1, hst.2.2.1, Or.inr h1⟩
                have hprob1 : (thresholdTestVal2 (enc := enc) hM idx₁ idx₂
                    (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < mid))
                    (L : ℝ) (Nat.cast_pos.mpr hL) δ_step).prob H
                    (fun b => GoodSt k (if b then (st.1, ⟨mid, by omega⟩)
                      else (⟨mid, by omega⟩, st.2))) = 1 := by
                  rw [ValueAlg.prob_eq_measureProb]
                  simp only [hall, filter_true, measureProb_univ, ValueAlg.norm_finalState, one_pow]
                linarith
          · -- Already `st.2.1 - st.1.1 ≤ 1 ≤ 2 ^ k`.
            push Not at hgap
            have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            have hgood : GoodSt k st := ⟨hst.1, by omega, hst.2.2.1, hst.2.2.2⟩
            simp only [ValueAlg.prob_pure, hgood, ↓reduceIte]
            linarith
        have hcomb := ValueAlg.prob_bind_ge
          (binSearchStep2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step st)
          (fun st' => binSearchLoop2 hM idx₁ idx₂ pred L hL δ_step k st') H
          (GoodSt k) (GoodSt 0) (ε₁ := δ_step) (ε₂ := (k : ℝ) * δ_step)
          (by positivity) hstep ih
        have hring : 1 - (δ_step + (k : ℝ) * δ_step) = 1 - ((k + 1 : ℕ) : ℝ) * δ_step := by
          push_cast; ring
        linarith
    -- Step 3: combine `initCheck`, `binSearchLoop2`, and `listAllMarked2`.
    have hcutoff :
        1 - δ / 2 ≤
          (((thresholdTestVal2 (enc :=
            enc) hM idx₁ idx₂ pred (L : ℝ) (Nat.cast_pos.mpr hL) δ_step).map
              fun isHigh => if isHigh then (⟨0, Nat.succ_pos M⟩, ⟨M, Nat.lt_succ_self M⟩)
                else (⟨M, Nat.lt_succ_self M⟩, ⟨M, Nat.lt_succ_self M⟩)).bind
            fun st => binSearchLoop2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step steps st).prob H
            (GoodSt 0) := by
      have hcomb := ValueAlg.prob_bind_ge _ _ H (GoodSt steps) (GoodSt 0)
        (ε₁ := δ_step) (ε₂ := (steps : ℝ) * δ_step) (by positivity) hinit_good (hloop steps)
      have hsum : δ_step + (steps : ℝ) * δ_step ≤ δ / 2 := by
        dsimp only [δ_step]
        have h1 : ((steps : ℝ) + 1) ≤ ((steps + 2 : ℕ) : ℝ) := by push_cast; linarith
        have hpos : (0 : ℝ) < 2 * ((steps + 2 : ℕ) : ℝ) := by positivity
        have : δ / (2 * ((steps + 2 : ℕ) : ℝ)) +
            (steps : ℝ) * (δ / (2 * ((steps + 2 : ℕ) : ℝ))) =
            ((steps : ℝ) + 1) * δ / (2 * ((steps + 2 : ℕ) : ℝ)) := by ring
        rw [this, div_le_div_iff₀ hpos (by norm_num)]
        nlinarith
      linarith
    have hfinal := ValueAlg.prob_bind_ge
      (((thresholdTestVal2 (enc := enc) hM idx₁ idx₂ pred (L : ℝ) (Nat.cast_pos.mpr hL) δ_step).map
          fun isHigh => if isHigh then (⟨0, Nat.succ_pos M⟩, ⟨M, Nat.lt_succ_self M⟩)
            else (⟨M, Nat.lt_succ_self M⟩, ⟨M, Nat.lt_succ_self M⟩)).bind
        fun st => binSearchLoop2 (enc := enc) hM idx₁ idx₂ pred L hL δ_step steps st)
      (fun st => (listAllMarked2 (enc := enc) hM idx₁ idx₂
        (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1)) (2 * L) (δ / 2)).map
        fun S => (S, st.2)) H (GoodSt 0)
      (fun (p : Finset (Fin M) × Fin (M + 1)) =>
        p.1 = (univ.filter fun q : Fin M =>
          pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < p.2.1) ∧
        p.1.card ≤ 2 * L ∧ (p.2.1 = M ∨ L ≤ p.1.card))
      (ε₁ := δ / 2) (ε₂ := δ / 2) (by positivity) hcutoff (fun st hst => by
        rw [ValueAlg.prob_map]
        have hhi_cnt : cnt st.2.1 ≤ 2 * L := by
          have hdiff : st.2.1 - st.1.1 ≤ 1 := by simpa using hst.2.1
          rcases eq_or_lt_of_le hst.1 with heq | hlt
          · rw [← heq]; omega
          · have hsucc : st.2.1 = st.1.1 + 1 := by omega
            rw [hsucc]
            have := hcnt_step st.1.1
            have := hst.2.2.1
            omega
        have hfilt_eq :
            (univ.filter fun q : Fin M =>
              (pred q (H (idx₁ q)) (H (idx₂ q)) && decide (q.1 < st.2.1)) = true) =
            (univ.filter fun q : Fin M =>
              pred q (H (idx₁ q)) (H (idx₂ q)) = true ∧ q.1 < st.2.1) := by
          ext q; simp
        have hlist := listAllMarked2_spec (enc := enc) hM idx₁ idx₂
          (fun q d₁ d₂ => pred q d₁ d₂ && decide (q.1 < st.2.1))
          (K := 2 * L) (δ := δ / 2) (by positivity) (by linarith) H
          (by rw [hfilt_eq]; exact hhi_cnt)
        refine hlist.trans (ValueAlg.prob_mono _ _ fun S hS => ?_)
        rw [hS, hfilt_eq]
        refine ⟨rfl, hhi_cnt, ?_⟩
        rcases hst.2.2.2 with hM_eq | hL_lt
        · exact Or.inl hM_eq
        · exact Or.inr (Nat.le_of_lt hL_lt))
    linarith

end PrefixListing

/-! ### Factor-2 Wildcard Count Estimation (`estimateWildcards`, Section 3.3, `main.tex:275`) -/

section WildcardEstimation

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype D] {b : ℕ} {enc : D ↪ BitString b}

/-- Maximum grid index `G_max` for geometric grid `(4 / 3)^j` covering `N`. -/
@[expose] def estGridMax (N : ℕ) : ℕ := 3 * (Nat.clog 2 (N + 1) + 1)

/-- Explicit formula for `estGridMax`. -/
theorem estGridMax_eq (N : ℕ) : estGridMax N = 3 * (Nat.clog 2 (N + 1) + 1) := rfl

theorem grid_top_gt (N : ℕ) : (N : ℝ) < (4 / 3 : ℝ) ^ estGridMax N := by
  unfold estGridMax
  rw [pow_mul]
  have h64 : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 := by norm_num
  have h1 : (2 : ℝ) ^ (Nat.clog 2 (N + 1) + 1) ≤ ((4 / 3 : ℝ) ^ 3) ^ (Nat.clog 2 (N + 1) + 1) :=
    pow_le_pow_left₀ (by norm_num) h64 _
  have h2 : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog (show 1 < 2 by decide) (N + 1)
  have h2' : (N : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (N + 1) := by exact_mod_cast h2
  have h3 : (2 : ℝ) ^ Nat.clog 2 (N + 1) ≤ (2 : ℝ) ^ (Nat.clog 2 (N + 1) + 1) := by
    rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (N + 1) by positivity]
  linarith

/-- Recursive geometric grid scan from index `j` up to `G_max`: stops at the first `j` where
`thresholdTestVal1` at `β_j = (4 / 3)^j` returns `false` ("LOW"), outputting
`⌊(3 / 2) * (4 / 3)^j⌋₊`. -/
noncomputable def estGridScan {N : ℕ} (hN : 0 < N) (idx : Fin N → ι) (isWild : Fin N → D → Bool)
    (δ_step : ℝ) (j : ℕ) : ℕ → ValueAlg ι D b enc (Fin (2 * N + 2))
  | 0 => ValueAlg.pure ⟨min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊, by omega⟩
  | rem + 1 =>
    if hle : (4 / 3 : ℝ) ^ j ≤ N then
      (thresholdTestVal1 (enc := enc) hN idx isWild ((4 / 3 : ℝ) ^ j) (by positivity) δ_step).bind
        fun isHigh =>
          if isHigh then estGridScan hN idx isWild δ_step (j + 1) rem
          else ValueAlg.pure ⟨min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊, by omega⟩
    else ValueAlg.pure ⟨min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊, by omega⟩

/-- **Factor-2 Wildcard Estimation (`estimateWildcards`, Section 3.3, `main.tex:275`)**:
First checks if any wildcard exists (using `repeatFind (groverHitVal1 ...)`), returning `0` if none;
otherwise scans the geometric grid `(4 / 3)^j` via the `3/2`-gap version of Observation 3.1 to
output `k' : Fin (2 * N + 2)` with `weight ≤ k' ≤ 2 * weight` in `O(√N · log(N / δ))` queries. -/
noncomputable def estimateWildcards {N : ℕ} (hN : 0 < N) (idx : Fin N → ι)
    (isWild : Fin N → D → Bool) (δ : ℝ) : ValueAlg ι D b enc (Fin (2 * N + 2)) :=
  let m0 := max 10 (4 * (Nat.sqrt N + 2))
  have hm0 : 0 < m0 := by unfold m0; omega
  let zeroCheck := repeatFind (groverHitVal1 (enc := enc) hN hm0 idx isWild)
    (·.isSome) (searchReps (δ / 2))
  let G := estGridMax N
  let δ_step := δ / (2 * ((G + 2 : ℕ) : ℝ))
  zeroCheck.bind fun o =>
    match o with
    | none => ValueAlg.pure ⟨0, by omega⟩
    | some _ => estGridScan (enc := enc) hN idx isWild δ_step 0 (G + 1)

private theorem queries_estGridScan {N : ℕ} (hN : 0 < N) (idx : Fin N → ι)
    (isWild : Fin N → D → Bool) (δ_step : ℝ) (j rem : ℕ) :
    (estGridScan (enc := enc) hN idx isWild δ_step j rem).queries ≤
      ∑ t ∈ range rem,
        if (4 / 3 : ℝ) ^ (j + t) ≤ N then
          2 * samplingQueries N ((4 / 3 : ℝ) ^ (j + t)) δ_step
        else 0 := by
  induction rem generalizing j with
  | zero => simp [estGridScan]
  | succ rem ih =>
    rw [estGridScan]
    split_ifs with hle
    · rw [ValueAlg.queries_bind, sum_range_succ']
      have h0 : (thresholdTestVal1 (enc := enc) hN idx isWild ((4 / 3 : ℝ) ^ j) (by positivity)
          δ_step).queries = 2 * samplingQueries N ((4 / 3 : ℝ) ^ j) δ_step :=
        queries_thresholdTestVal1 hN idx isWild ((4 / 3 : ℝ) ^ j) (by positivity) δ_step
      have hsup : (univ.sup fun isHigh : Bool =>
          (if isHigh then estGridScan (enc := enc) hN idx isWild δ_step (j + 1) rem
            else ValueAlg.pure ⟨min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊, by omega⟩).queries) ≤
          ∑ t ∈ range rem,
            if (4 / 3 : ℝ) ^ (j + (t + 1)) ≤ N then
              2 * samplingQueries N ((4 / 3 : ℝ) ^ (j + (t + 1))) δ_step
            else 0 := by
        refine Finset.sup_le fun b _ => ?_
        cases b
        · simp
        · simp only [↓reduceIte]
          have h := ih (j + 1)
          have heq : (∑ t ∈ range rem,
              if (4 / 3 : ℝ) ^ (j + 1 + t) ≤ N then
                2 * samplingQueries N ((4 / 3 : ℝ) ^ (j + 1 + t)) δ_step else 0) =
              ∑ t ∈ range rem,
              if (4 / 3 : ℝ) ^ (j + (t + 1)) ≤ N then
                2 * samplingQueries N ((4 / 3 : ℝ) ^ (j + (t + 1))) δ_step else 0 :=
            sum_congr rfl fun t _ => by rw [show j + 1 + t = j + (t + 1) by omega]
          omega
      simp only [Nat.add_zero, hle, ↓reduceIte, h0]
      omega
    · simp

/-- Geometric sum bound `∑ t ∈ range K, (√(3/4))^t ≤ 8`. -/
private theorem geom_sum_sqrt_three_fourths_le (K : ℕ) :
    ∑ t ∈ range K, Real.sqrt (3 / 4 : ℝ) ^ t ≤ 8 := by
  set r := Real.sqrt (3 / 4 : ℝ)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt : r ≤ 7 / 8 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h1 : (1 - r) * ∑ t ∈ range K, r ^ t = 1 - r ^ K := by
    have := geom_sum_mul r K
    linarith
  have hrK : 0 ≤ r ^ K := pow_nonneg hr_nn K
  have hden : (1 / 8 : ℝ) ≤ 1 - r := by linarith
  have hsum_nn : 0 ≤ ∑ t ∈ range K, r ^ t := sum_nonneg fun _ _ => pow_nonneg hr_nn _
  nlinarith

/-- Query bound for `estimateWildcards`: `O(√N · (log(N / δ) + 1))` coherent queries. -/
theorem queries_estimateWildcards {N : ℕ} (hN : 0 < N) (idx : Fin N → ι)
    (isWild : Fin N → D → Bool) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((estimateWildcards (enc := enc) hN idx isWild δ).queries : ℝ) ≤
      (searchReps (δ / 2) : ℝ) * (2 * (10 + 4 * Real.sqrt N + 8)) +
        368640016 * Real.sqrt N *
          (Real.log (2 * ((estGridMax N + 2 : ℕ) : ℝ) / δ) + 1) := by
  set G := estGridMax N
  set δ_step := δ / (2 * ((G + 2 : ℕ) : ℝ))
  have hδs0 : 0 < δ_step := by positivity
  have hδs1 : δ_step < 1 := by
    dsimp only [δ_step]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ ((G + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ G + 2 by omega)
    linarith
  have hq_nat :
      (estimateWildcards (enc := enc) hN idx isWild δ).queries ≤
        searchReps (δ / 2) * (2 * max 10 (4 * (Nat.sqrt N + 2))) +
        ∑ t ∈ range (G + 1),
          if (4 / 3 : ℝ) ^ t ≤ N then 2 * samplingQueries N ((4 / 3 : ℝ) ^ t) δ_step else 0 := by
    unfold estimateWildcards
    rw [ValueAlg.queries_bind]
    have h1 := queries_repeatFind
      (groverHitVal1 (enc := enc) hN (m := max 10 (4 * (Nat.sqrt N + 2))) (by omega) idx isWild)
      (·.isSome) (searchReps (δ / 2))
    rw [queries_groverHitVal1] at h1
    have h2 : (univ.sup fun o : Option (Option (Fin N)) =>
        (match o with
        | none => ValueAlg.pure (⟨0, by omega⟩ : Fin (2 * N + 2))
        | some _ => estGridScan (enc := enc) hN idx isWild δ_step 0 (G + 1)).queries) ≤
        ∑ t ∈ range (G + 1),
          if (4 / 3 : ℝ) ^ t ≤ N then 2 * samplingQueries N ((4 / 3 : ℝ) ^ t) δ_step else 0 := by
      refine Finset.sup_le fun o _ => ?_
      cases o with
      | none => simp
      | some _ =>
        simpa using queries_estGridScan (enc := enc) hN idx isWild δ_step 0 (G + 1)
    exact Nat.add_le_add h1 h2
  have hq_real : ((estimateWildcards (enc := enc) hN idx isWild δ).queries : ℝ) ≤
      (searchReps (δ / 2) : ℝ) * (2 * (max 10 (4 * (Nat.sqrt N + 2)) : ℕ)) +
      ∑ t ∈ range (G + 1),
        if (4 / 3 : ℝ) ^ t ≤ N then ((2 * samplingQueries N ((4 / 3 : ℝ) ^ t) δ_step : ℕ) : ℝ)
        else 0 := by
    have hcast : (((∑ t ∈ range (G + 1),
        if (4 / 3 : ℝ) ^ t ≤
          N then 2 * samplingQueries N ((4 / 3 : ℝ) ^ t) δ_step else 0) : ℕ) : ℝ) =
        ∑ t ∈ range (G + 1),
          if (4 / 3 : ℝ) ^ t ≤ N then ((2 * samplingQueries N ((4 / 3 : ℝ) ^ t) δ_step : ℕ) : ℝ)
          else 0 := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun t _ => by split_ifs <;> simp
    have h := (Nat.cast_le (α := ℝ)).mpr hq_nat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hcast] at h
    exact h
  have hm0_le : ((max 10 (4 * (Nat.sqrt N + 2)) : ℕ) : ℝ) ≤ 10 + 4 * Real.sqrt N + 8 := by
    have h1 : (max 10 (4 * (Nat.sqrt N + 2)) : ℕ) ≤ 10 + 4 * (Nat.sqrt N + 2) := by omega
    have h1' : ((max 10 (4 * (Nat.sqrt N + 2)) : ℕ) : ℝ) ≤ 10 + 4 * ((Nat.sqrt N : ℝ) + 2) := by
      exact_mod_cast h1
    linarith [Real.nat_sqrt_le_real_sqrt (a := N)]
  have hinv_δ : 1 / δ_step = 2 * ((G + 2 : ℕ) : ℝ) / δ := by
    dsimp only [δ_step]; field_simp
  have hsum_le :
      (∑ t ∈ range (G + 1),
        if (4 / 3 : ℝ) ^ t ≤ N then ((2 * samplingQueries N ((4 / 3 : ℝ) ^ t) δ_step : ℕ) : ℝ)
        else 0) ≤
      368640016 * Real.sqrt N * (Real.log (2 * ((G + 2 : ℕ) : ℝ) / δ) + 1) := by
    have hterm (t : ℕ) :
        (if (4 / 3 : ℝ) ^ t ≤ N then ((2 * samplingQueries N ((4 / 3 : ℝ) ^ t) δ_step : ℕ) : ℝ)
          else 0) ≤
        46080002 * Real.sqrt N * (Real.log (2 * ((G + 2 : ℕ) : ℝ) / δ) + 1) *
          Real.sqrt (3 / 4 : ℝ) ^ t := by
      split_ifs with hle
      · have hspec := (thresholdTestVal1_spec (enc := enc) hN idx isWild
          (β := (4 / 3 : ℝ) ^ t) (by positivity) hle hδs0 hδs1).1
        rw [hinv_δ] at hspec
        have hsq_eq : Real.sqrt ((N : ℝ) / (4 / 3 : ℝ) ^ t) =
            Real.sqrt N * Real.sqrt (3 / 4 : ℝ) ^ t := by
          have hpow_sq : ∀ m : ℕ, Real.sqrt ((4 / 3 : ℝ) ^ m) = Real.sqrt (4 / 3 : ℝ) ^ m := by
            intro m
            induction m with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (by norm_num) k), ih]
          rw [Real.sqrt_div (Nat.cast_nonneg N), hpow_sq t]
          have hinv : (Real.sqrt (4 / 3 : ℝ))⁻¹ = Real.sqrt (3 / 4 : ℝ) := by
            rw [← Real.sqrt_inv]; norm_num
          rw [div_eq_mul_inv, ← inv_pow, hinv]
        rw [hsq_eq, queries_thresholdTestVal1] at hspec
        linarith
      · have hlog : 0 ≤ Real.log (2 * ((G + 2 : ℕ) : ℝ) / δ) := by
          refine Real.log_nonneg ?_
          rw [one_le_div hδ0]
          have : (1 : ℝ) ≤ ((G + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
          linarith
        positivity
    calc (∑ t ∈ range (G + 1), _)
        ≤ ∑ t ∈ range (G + 1),
            46080002 * Real.sqrt N * (Real.log (2 * ((G + 2 : ℕ) : ℝ) / δ) + 1) *
              Real.sqrt (3 / 4 : ℝ) ^ t := sum_le_sum fun t _ => hterm t
      _ = 46080002 * Real.sqrt N * (Real.log (2 * ((G + 2 : ℕ) : ℝ) / δ) + 1) *
            ∑ t ∈ range (G + 1), Real.sqrt (3 / 4 : ℝ) ^ t := by rw [← mul_sum]
      _ ≤ 46080002 * Real.sqrt N * (Real.log (2 * ((G + 2 : ℕ) : ℝ) / δ) + 1) * 8 := by
            have hlog : 0 ≤ Real.log (2 * ((G + 2 : ℕ) : ℝ) / δ) := by
              refine Real.log_nonneg ?_
              rw [one_le_div hδ0]
              have : (1 : ℝ) ≤ ((G + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
              linarith
            gcongr
            exact geom_sum_sqrt_three_fourths_le (G + 1)
      _ = 368640016 * Real.sqrt N * (Real.log (2 * ((G + 2 : ℕ) : ℝ) / δ) + 1) := by ring
  have hmul1 : (searchReps (δ / 2) : ℝ) * (2 * ((max 10 (4 * (Nat.sqrt N + 2)) : ℕ) : ℝ)) ≤
      (searchReps (δ / 2) : ℝ) * (2 * (10 + 4 * Real.sqrt N + 8)) := by
    gcongr
  linarith

/-- **Specification of `estimateWildcards`** (Section 3.3, `main.tex:275`):
With probability at least `1 - δ`, the output `k'` satisfies `w ≤ k' ≤ 2 * w`, where
`w = weight (fun q => isWild q (H (idx q)))`. -/
theorem estimateWildcards_spec {N : ℕ} (hN : 0 < N) (idx : Fin N → ι)
    (isWild : Fin N → D → Bool) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (H : ι → D) :
    let w := weight (fun q : Fin N => isWild q (H (idx q)))
    1 - δ ≤ (estimateWildcards (enc := enc) hN idx isWild δ).prob H
      (fun k' => w ≤ k'.1 ∧ k'.1 ≤ 2 * w) := by
  intro w
  set m0 := max 10 (4 * (Nat.sqrt N + 2))
  have hm0 : 0 < m0 := by unfold m0; omega
  set G := estGridMax N
  set δ_step := δ / (2 * ((G + 2 : ℕ) : ℝ))
  have hδs0 : 0 < δ_step := by positivity
  have hδs1 : δ_step < 1 := by
    dsimp only [δ_step]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ ((G + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ G + 2 by omega)
    linarith
  rcases Nat.eq_zero_or_pos w with hw0 | hw_pos
  · -- `w = 0`: `zeroCheck` returns `none` with probability `1` (zero false positives!).
    unfold estimateWildcards
    have hnone : (repeatFind (groverHitVal1 (enc := enc) hN hm0 idx isWild)
        (·.isSome) (searchReps (δ / 2))).prob H (· = none) = 1 := by
      rw [prob_repeatFind_none, groverHitVal1_prob_some]
      change (1 - avgSinSq m0 (searchAngle N w)) ^ _ = 1
      rw [hw0]
      simp [avgSinSq_zero, searchAngle_zero]
    have hbind := ValueAlg.prob_bind_ge
      (repeatFind (groverHitVal1 (enc := enc) hN hm0 idx isWild) (·.isSome) (searchReps (δ / 2)))
      (fun o => match o with
        | none => ValueAlg.pure ⟨0, by omega⟩
        | some _ => estGridScan (enc := enc) hN idx isWild δ_step 0 (G + 1)) H
      (· = none) (fun k' => w ≤ k'.1 ∧ k'.1 ≤ 2 * w) (ε₁ := 0) (ε₂ := 0) le_rfl
      (by linarith) (fun o ho => by rw [ho, hw0]; simp)
    linarith
  · -- `w ≥ 1`: `zeroCheck` returns `some _` with probability `≥ 1 - δ / 2`, and `estGridScan`
    -- outputs `k'` with `w ≤ k' ≤ 2 * w` with probability `≥ 1 - δ / 2`.
    have hhit_ge : (32 / 100 : ℝ) ≤
        (groverHitVal1 (enc := enc) hN hm0 idx isWild).prob H (·.isSome) := by
      rw [groverHitVal1_prob_some]
      change (32 / 100 : ℝ) ≤ avgSinSq m0 (searchAngle N w)
      have hmt : 4 * Real.sqrt ((N : ℝ) / w) ≤ m0 := by
        have h1 : Real.sqrt ((N : ℝ) / w) ≤ Real.sqrt N := by
          refine Real.sqrt_le_sqrt ?_
          exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast hw_pos)
        have h2 := four_sqrt_div_le_stageRange N 1 le_rfl
        simp only [Nat.div_one, Nat.cast_one, div_one] at h2
        exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
      exact avgSinSq_ge_of_weight_ge hN hw_pos (weight_le_length _) (le_max_left _ _) hmt
    have hsome_ge : 1 - δ / 2 ≤
        (repeatFind (groverHitVal1 (enc := enc) hN hm0 idx isWild)
          (·.isSome) (searchReps (δ / 2))).prob H (·.isSome) := by
      have hnone : (repeatFind (groverHitVal1 (enc := enc) hN hm0 idx isWild)
          (·.isSome) (searchReps (δ / 2))).prob H (· = none) ≤ δ / 2 := by
        rw [prob_repeatFind_none]
        have hR_ge : 4 * (Real.log (2 / (δ / 2)) + 1) ≤ (searchReps (δ / 2) : ℝ) :=
          le_searchReps (δ / 2)
        have hlog_pos : 0 < Real.log (2 / (δ / 2)) := by
          refine Real.log_pos ?_; rw [one_lt_div (by positivity)]; linarith
        have hbase : 1 - (groverHitVal1 (enc := enc) hN hm0 idx isWild).prob H (·.isSome) ≤
            Real.exp (-(32 / 100 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(32 / 100 : ℝ))]
        have hle1 := (groverHitVal1 (enc := enc) hN hm0 idx isWild).prob_le_one H (·.isSome)
        calc _ ≤ Real.exp (-(32 / 100 : ℝ)) ^ searchReps (δ / 2) :=
              pow_le_pow_left₀ (by linarith) hbase _
          _ = Real.exp (-((searchReps (δ / 2) : ℝ) * (32 / 100))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-Real.log (2 / (δ / 2))) := Real.exp_le_exp.mpr (by linarith)
          _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp; ring
          _ ≤ δ / 2 := by linarith
      have hcomp := ValueAlg.prob_compl
        (repeatFind (groverHitVal1 (enc := enc) hN hm0 idx isWild)
          (·.isSome) (searchReps (δ / 2))) H (· = none)
      rw [prob_congr_pred (Q := (·.isSome)) _ _ (fun o => by cases o <;> simp)] at hcomp
      linarith
    -- Induction on `rem` for `estGridScan`: assuming `(j = 0 ∨ (4/3)^(j-1) < w)` and `j + rem = G +
    -- 1`.
    have hscan : ∀ (rem j : ℕ), j + rem = G + 1 →
        (j = 0 ∨ (4 / 3 : ℝ) ^ (j - 1) < w) →
        1 - (rem : ℝ) * δ_step ≤
          (estGridScan (enc := enc) hN idx isWild δ_step j rem).prob H
            (fun k' => w ≤ k'.1 ∧ k'.1 ≤ 2 * w) := by
      intro rem
      induction rem with
      | zero =>
        intro j hsum hj
        -- Impossible to reach `rem = 0` with `(4/3)^(j-1) < w ≤ N`, since `j - 1 = G` and `(4/3)^G
        -- > N`!
        have hG : j - 1 = G := by omega
        have hgt := grid_top_gt N
        have hwN : (w : ℝ) ≤ N := by exact_mod_cast weight_le_length _
        rcases hj with rfl | hlt
        · omega
        · rw [hG] at hlt; linarith
      | succ rem ih =>
        intro j hsum hj
        have hgood_stop : (w : ℝ) < (3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j →
            w ≤ min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊ ∧
            min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊ ≤ 2 * w := by
          intro hlt
          have hfl : w ≤ ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊ := Nat.le_floor hlt.le
          have hwN : w ≤ N := weight_le_length _
          refine ⟨le_min (by omega) hfl, ?_⟩
          refine (min_le_right _ _).trans ?_
          rcases hj with rfl | hprev
          · simp only [pow_zero, mul_one]
            have h1 : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
              rw [Nat.floor_eq_iff (by norm_num)]; norm_num
            rw [h1]; omega
          · have hfl_le : (⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊ : ℝ) ≤
                (3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j := Nat.floor_le (by positivity)
            have hpow : (3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j = 2 * (4 / 3 : ℝ) ^ (j - 1) := by
              have hjs : j = (j - 1) + 1 := by
                rcases j with _ | j'
                · have h1 : (1 : ℝ) < w := by simpa using hprev
                  have h2 : (w : ℝ) < 3 / 2 := by simpa using hlt
                  have h1' : 1 < w := by exact_mod_cast h1
                  have h2' : w < 2 := by exact_mod_cast (show (w : ℝ) < 2 by linarith)
                  omega
                · omega
              conv_lhs => rw [hjs, pow_succ]
              ring
            have hlt2 : (⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊ : ℝ) < 2 * (w : ℝ) := by
              linarith
            have hlt2' : ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊ < 2 * w := by exact_mod_cast hlt2
            omega
        rw [estGridScan]
        split_ifs with hle
        · obtain ⟨_, hlo, hhi⟩ := thresholdTestVal1_spec (enc := enc) hN idx isWild
            (β := (4 / 3 : ℝ) ^ j) (by positivity) hle hδs0 hδs1
          let testA := thresholdTestVal1 (enc := enc) hN idx isWild ((4 / 3 : ℝ) ^ j)
            (by positivity) δ_step
          let contB : Bool → ValueAlg ι D b enc (Fin (2 * N + 2)) := fun isHigh =>
            if isHigh then estGridScan (enc := enc) hN idx isWild δ_step (j + 1) rem
            else ValueAlg.pure ⟨min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊, by omega⟩
          by_cases h1 : (w : ℝ) ≤ (4 / 3 : ℝ) ^ j
          · -- `w ≤ β_j`: test returns `false` with prob `≥ 1 - δ_step`, and stopping is good!
            have hstop : w ≤ min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊ ∧
                min (2 * N) ⌊(3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j⌋₊ ≤ 2 * w :=
              hgood_stop (by nlinarith [show (0 : ℝ) < (4 / 3 : ℝ) ^ j by positivity])
            have hprob_f : 1 - δ_step ≤ testA.prob H (· = false) := by
              have hc := ValueAlg.prob_compl testA H (· = true)
              rw [prob_congr_pred (Q := (· = false)) _ _ (fun b => by cases b <;> simp)] at hc
              linarith [hlo H h1]
            have hbind := ValueAlg.prob_bind_ge testA contB H (· = false)
              (fun k' : Fin (2 * N + 2) => w ≤ k'.1 ∧ k'.1 ≤ 2 * w)
              (ε₁ := δ_step) (ε₂ := 0) le_rfl hprob_f
              (fun b hb => by rw [hb]; dsimp only [contB]; simp [hstop])
            have hnn : 0 ≤ (rem : ℝ) * δ_step := by positivity
            push_cast
            linarith
          · push Not at h1
            by_cases h2 : (3 / 2 : ℝ) * (4 / 3 : ℝ) ^ j ≤ w
            · -- `w ≥ (3/2) β_j`: test returns `true` with prob `≥ 1 - δ_step`, continuing to `j+1`!
              have hcont := ih (j + 1) (by omega) (Or.inr (by simpa using h1))
              have hbind := ValueAlg.prob_bind_ge testA contB H (· = true)
                (fun k' : Fin (2 * N + 2) => w ≤ k'.1 ∧ k'.1 ≤ 2 * w)
                (ε₁ := δ_step) (ε₂ := (rem : ℝ) * δ_step)
                (by positivity) (hhi H h2)
                (fun b hb => by rw [hb]; dsimp only [contB]; exact hcont)
              push_cast; linarith
            · -- `β_j < w < (3/2) β_j`: BOTH stopping (`false`) AND continuing (`true`) succeed!
              push Not at h2
              have hstop := hgood_stop h2
              have hcont := ih (j + 1) (by omega) (Or.inr (by simpa using h1))
              have hbind := ValueAlg.prob_bind_ge testA contB H (fun _ => True)
                (fun k' : Fin (2 * N + 2) => w ≤ k'.1 ∧ k'.1 ≤ 2 * w)
                (ε₁ := 0) (ε₂ := (rem : ℝ) * δ_step)
                (by positivity) (by
                  rw [ValueAlg.prob_eq_measureProb]
                  simp [measureProb_univ, ValueAlg.norm_finalState])
                (fun b _ => by
                  cases b
                  · dsimp only [contB]
                    simp only [Bool.false_eq_true, ↓reduceIte, ValueAlg.prob_pure, hstop, and_self]
                    have : 0 ≤ (rem : ℝ) * δ_step := by positivity
                    linarith
                  · dsimp only [contB]; exact hcont)
              push_cast; linarith
        · -- `N < (4/3)^j`: `w ≤ N < (4/3)^j < (3/2) (4/3)^j`, so stopping is unconditionally good!
          push Not at hle
          have hwN : (w : ℝ) ≤ N := by exact_mod_cast weight_le_length _
          have hstop := hgood_stop (by linarith [show (0 : ℝ) < (4 / 3 : ℝ) ^ j by positivity])
          simp only [ValueAlg.prob_pure, hstop, and_self, ↓reduceIte]
          have : 0 ≤ ((rem + 1 : ℕ) : ℝ) * δ_step := by positivity
          linarith
    have hscan0 : 1 - δ / 2 ≤
        (estGridScan (enc := enc) hN idx isWild δ_step 0 (G + 1)).prob H
          (fun k' => w ≤ k'.1 ∧ k'.1 ≤ 2 * w) := by
      have h := hscan (G + 1) 0 (by omega) (Or.inl rfl)
      have hle : ((G + 1 : ℕ) : ℝ) * δ_step ≤ δ / 2 := by
        dsimp only [δ_step]
        have hpos : (0 : ℝ) < 2 * ((G + 2 : ℕ) : ℝ) := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num)]
        have : ((G + 1 : ℕ) : ℝ) ≤ ((G + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (G + 1)
        nlinarith
      linarith
    unfold estimateWildcards
    have hcomb := ValueAlg.prob_bind_ge
      (repeatFind (groverHitVal1 (enc := enc) hN hm0 idx isWild) (·.isSome) (searchReps (δ / 2)))
      (fun o => match o with
        | none => ValueAlg.pure (⟨0, by omega⟩ : Fin (2 * N + 2))
        | some _ => estGridScan (enc := enc) hN idx isWild δ_step 0 (G + 1)) H (·.isSome)
      (fun k' : Fin (2 * N + 2) => w ≤ k'.1 ∧ k'.1 ≤ 2 * w)
      (ε₁ := δ / 2) (ε₂ := δ / 2) (by positivity) hsome_ge
      (fun o ho => by
        cases o with
        | none => simp at ho
        | some _ => exact hscan0)
    linarith

end WildcardEstimation

end Papers.arxiv_2507_13885
