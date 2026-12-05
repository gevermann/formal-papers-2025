module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Fidalgo, Puyuan Ye, "Simulating
   Evolvability as a Learning Algorithm: Empirical Investigations on Distribution Sensitivity,
   Robustness, and Constraint Tradeoffs", arXiv:2507.18666, https://arxiv.org/abs/2507.18666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18666.Defs
import CslibFrontier.Probability.PMF
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evolvability of Monotone Conjunctions and Disjunctions (`arXiv:2507.18666`, Sections 3, 5.1, 5.3)

This module proves Valiant's positive evolvability baseline invoked throughout `arXiv:2507.18666`
(`main.tex:36, 44, 60, 109, 234, 351, 440`): under the uniform distribution `uniformDist n`, both
`monotoneConjunctionClass n` and `monotoneDisjunctionClass n` have plateau-free bounded-degree local
mutation landscapes and evolve in `O(1 / ε^2)` generations from every bounded-size initial
hypothesis, even in the strictly beneficial (`no-neutral`) regime.

## Main definitions

* `Papers.arxiv_2507_18666.BoundedConjunction`: conjunction/disjunction support sets `S ⊆ Fin n`
  with `S.card ≤ q`.
* `Papers.arxiv_2507_18666.monotoneNeighborhood`: local `(+1 / -1 / swap)` neighborhood of
  symmetric-difference radius at most `2`, of polynomial size `≤ (n + 1)^2`.
* `Papers.arxiv_2507_18666.monotoneConjunctionSystem`,
  `Papers.arxiv_2507_18666.monotoneDisjunctionSystem`: evolutionary systems for monotone
  conjunctions and monotone disjunctions.

## Main results

* `Papers.arxiv_2507_18666.perf_uniformDist_monotoneConjunction`: exact closed-form correlation
  `1 - 2 * (2⁻¹)^|T| - 2 * (2⁻¹)^|S| + 4 * (2⁻¹)^|T ∪ S|`.
* `Papers.arxiv_2507_18666.exists_beneficial_neighbor_monotoneConjunction`: every hypothesis of
  size `≤ q` (with `(2⁻¹)^q ≤ ε / 4`) having performance `≤ 1 - ε` admits a neighbor in
  `monotoneNeighborhood` improving performance by at least `4 * ((2⁻¹)^q)^2`.
* `Papers.arxiv_2507_18666.monotoneConjunction_strictlyBeneficialEvolvable`,
  `Papers.arxiv_2507_18666.monotoneConjunction_evolvable`: polynomial-generation convergence from
  every initial hypothesis for monotone conjunctions (both strictly beneficial and standard).
* `Papers.arxiv_2507_18666.monotoneDisjunction_strictlyBeneficialEvolvable`,
  `Papers.arxiv_2507_18666.monotoneDisjunction_evolvable`: De Morgan transfer of exact correlation
  and polynomial-generation evolvability to monotone disjunctions.
-/

public section

namespace Papers.arxiv_2507_18666

open Finset
open scoped BigOperators ENNReal NNReal

/-! ### Exact uniform correlation of monotone conjunctions -/

private def monotoneConjunctionTrueEquiv {n : ℕ} (S : Finset (Fin n)) :
    {x : Cslib.BitString n // monotoneConjunction S x = true} ≃ (↥(Sᶜ) → Bool) where
  toFun x j := x.1 j.1
  invFun g :=
    ⟨fun i ↦ if hi : i ∈ S then true else g ⟨i, mem_compl.mpr hi⟩, by
      rw [monotoneConjunction_eq_true_iff]
      intro i hi
      simp only [hi, ↓reduceDIte]⟩
  left_inv x := by
    ext i
    have hx := monotoneConjunction_eq_true_iff.mp x.2
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte, hx i hi]
    · simp only [hi, ↓reduceDIte]
  right_inv g := by
    funext ⟨i, hi⟩
    have hiS : i ∉ S := mem_compl.mp hi
    simp only [hiS, ↓reduceDIte]

/-- Number of `n`-bit inputs satisfying `monotoneConjunction S`. -/
theorem card_filter_monotoneConjunction_eq_true {n : ℕ} (S : Finset (Fin n)) :
    #{x : Cslib.BitString n | monotoneConjunction S x = true} = 2 ^ (n - S.card) := by
  calc #{x : Cslib.BitString n | monotoneConjunction S x = true}
      = Fintype.card {x : Cslib.BitString n // monotoneConjunction S x = true} := by
        rw [Fintype.card_subtype]
    _ = Fintype.card (↥(Sᶜ) → Bool) := Fintype.card_congr (monotoneConjunctionTrueEquiv S)
    _ = 2 ^ Sᶜ.card := by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ = 2 ^ (n - S.card) := by rw [card_compl, Fintype.card_fin]

/-- Under `uniformDist n`, `monotoneConjunction S` evaluates to `true` with probability
`(2⁻¹) ^ S.card`. -/
theorem sum_uniformDist_bitVal_monotoneConjunction {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Cslib.BitString n,
      (uniformDist n x).toReal * Cslib.BitString.bitVal ℝ (monotoneConjunction S x) =
      (2⁻¹ : ℝ) ^ S.card := by
  have hcard : Fintype.card (Cslib.BitString n) = 2 ^ n := by
    change Fintype.card (Fin n → Bool) = 2 ^ n
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hmass : ∀ x : Cslib.BitString n, (uniformDist n x).toReal = ((2 : ℝ) ^ n)⁻¹ := fun x ↦ by
    rw [uniformDist_eq, Cslib.Probability.PMF.uniformOfFintype_apply, hcard, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  simp only [hmass, ← mul_sum]
  have hsum : ∑ x : Cslib.BitString n, Cslib.BitString.bitVal ℝ (monotoneConjunction S x) =
      (2 : ℝ) ^ (n - S.card) := by
    have hboole : ∀ x : Cslib.BitString n,
        Cslib.BitString.bitVal ℝ (monotoneConjunction S x) =
          if monotoneConjunction S x = true then (1 : ℝ) else 0 := fun x ↦ by
      cases monotoneConjunction S x <;> rfl
    simp only [hboole, sum_boole, card_filter_monotoneConjunction_eq_true, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hsum]
  have hle : S.card ≤ n := by simpa only [Fintype.card_fin] using S.card_le_univ
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - S.card) * (2 : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_inv, mul_comm (((2 : ℝ) ^ (n - S.card))⁻¹), mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one, inv_pow]

/-- Pointwise conjunction of two monotone conjunctions is the monotone conjunction on `T ∪ S`. -/
theorem monotoneConjunction_and {n : ℕ} (T S : Finset (Fin n)) (x : Cslib.BitString n) :
    (monotoneConjunction T x && monotoneConjunction S x) = monotoneConjunction (T ∪ S) x := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, monotoneConjunction_eq_true_iff,
    monotoneConjunction_eq_true_iff, monotoneConjunction_eq_true_iff]
  exact ⟨fun ⟨hT, hS⟩ i hi ↦ (mem_union.mp hi).elim (hT i) (hS i),
    fun h ↦ ⟨fun i hi ↦ h i (mem_union_left S hi), fun i hi ↦ h i (mem_union_right T hi)⟩⟩

private theorem disagreement_indicator_eq_bitVal (a b : Bool) :
    (if a = b then (0 : ℝ) else 1) =
      Cslib.BitString.bitVal ℝ a + Cslib.BitString.bitVal ℝ b -
        2 * Cslib.BitString.bitVal ℝ (a && b) := by
  cases a <;> cases b <;> norm_num [Cslib.BitString.bitVal]

/-- Exact disagreement probability between two monotone conjunctions under `uniformDist n`. -/
theorem disagreement_uniformDist_monotoneConjunction {n : ℕ} (T S : Finset (Fin n)) :
    Cslib.MachineLearning.StatisticalQuery.disagreement (uniformDist n)
      (monotoneConjunction T) (monotoneConjunction S) =
      (2⁻¹ : ℝ) ^ T.card + (2⁻¹ : ℝ) ^ S.card - 2 * (2⁻¹ : ℝ) ^ (T ∪ S).card := by
  unfold Cslib.MachineLearning.StatisticalQuery.disagreement
  have hterm : ∀ x : Cslib.BitString n,
      (uniformDist n x).toReal *
          (if monotoneConjunction T x = monotoneConjunction S x then 0 else 1) =
        (uniformDist n x).toReal * Cslib.BitString.bitVal ℝ (monotoneConjunction T x) +
        (uniformDist n x).toReal * Cslib.BitString.bitVal ℝ (monotoneConjunction S x) -
        2 * ((uniformDist n x).toReal *
          Cslib.BitString.bitVal ℝ (monotoneConjunction (T ∪ S) x)) := fun x ↦ by
    rw [disagreement_indicator_eq_bitVal, monotoneConjunction_and]
    ring
  simp only [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_uniformDist_bitVal_monotoneConjunction]

/-- Exact closed-form performance of `monotoneConjunction S` with respect to target
`monotoneConjunction T` under `uniformDist n`. -/
theorem perf_uniformDist_monotoneConjunction {n : ℕ} (T S : Finset (Fin n)) :
    perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction S) =
      1 - 2 * (2⁻¹ : ℝ) ^ T.card - 2 * (2⁻¹ : ℝ) ^ S.card + 4 * (2⁻¹ : ℝ) ^ (T ∪ S).card := by
  rw [perf_eq_one_sub_two_mul_disagreement, disagreement_uniformDist_monotoneConjunction]
  ring

/-! ### Exact single-mutation performance increments -/

/-- Adding a missing target variable `j ∈ T \ S` strictly increases performance by `(2⁻¹)^|S|`. -/
theorem perf_monotoneConjunction_insert_of_mem {n : ℕ} {T S : Finset (Fin n)} {j : Fin n}
    (hjT : j ∈ T) (hjS : j ∉ S) :
    perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction (insert j S)) -
      perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction S) =
      (2⁻¹ : ℝ) ^ S.card := by
  have hunion : T ∪ insert j S = T ∪ S := by
    rw [union_insert, insert_eq_of_mem (mem_union_left S hjT)]
  rw [perf_uniformDist_monotoneConjunction, perf_uniformDist_monotoneConjunction,
    card_insert_of_notMem hjS, hunion, pow_succ]
  ring

/-- Removing an extraneous variable `i ∈ S \ T` when `T ⊆ S` strictly increases performance by
`2 * (2⁻¹)^|S|`. -/
theorem perf_monotoneConjunction_erase_of_subset {n : ℕ} {T S : Finset (Fin n)} {i : Fin n}
    (hTS : T ⊆ S) (hiS : i ∈ S) (hiT : i ∉ T) :
    perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction (S.erase i)) -
      perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction S) =
      2 * (2⁻¹ : ℝ) ^ S.card := by
  have hTS' : T ⊆ S.erase i := fun k hk ↦ mem_erase.mpr ⟨fun hki ↦ hiT (hki ▸ hk), hTS hk⟩
  have hu1 : T ∪ S = S := union_eq_right.mpr hTS
  have hu2 : T ∪ S.erase i = S.erase i := union_eq_right.mpr hTS'
  have hcard : S.card = (S.erase i).card + 1 := (card_erase_add_one hiS).symm
  rw [perf_uniformDist_monotoneConjunction, perf_uniformDist_monotoneConjunction, hu1, hu2, hcard,
    pow_succ]
  ring

/-- Swapping an extraneous variable `i ∈ S \ T` for a missing variable `j ∈ T \ S` preserves
support size and strictly increases performance by `4 * (2⁻¹)^|T ∪ S|`. -/
theorem perf_monotoneConjunction_swap {n : ℕ} {T S : Finset (Fin n)} {i j : Fin n}
    (hiS : i ∈ S) (hiT : i ∉ T) (hjT : j ∈ T) (hjS : j ∉ S) :
    perf (uniformDist n) (monotoneConjunction T)
        (monotoneConjunction (insert j (S.erase i))) -
      perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction S) =
      4 * (2⁻¹ : ℝ) ^ (T ∪ S).card := by
  have hji : j ≠ i := fun h ↦ hiT (h ▸ hjT)
  have hjErase : j ∉ S.erase i := fun h ↦ hjS (mem_of_mem_erase h)
  have hcardS : (insert j (S.erase i)).card = S.card := by
    rw [card_insert_of_notMem hjErase, card_erase_add_one hiS]
  have hunion : T ∪ insert j (S.erase i) = (T ∪ S).erase i := by
    ext k
    simp only [mem_union, mem_insert, mem_erase]
    constructor
    · rintro (hkT | rfl | ⟨hki, hkS⟩)
      · exact ⟨fun hki ↦ hiT (hki ▸ hkT), Or.inl hkT⟩
      · exact ⟨hji, Or.inl hjT⟩
      · exact ⟨hki, Or.inr hkS⟩
    · rintro ⟨hki, hkT | hkS⟩
      · exact Or.inl hkT
      · exact Or.inr (Or.inr ⟨hki, hkS⟩)
  have hiUnion : i ∈ T ∪ S := mem_union_right T hiS
  have hcardU : (T ∪ S).card = ((T ∪ S).erase i).card + 1 := (card_erase_add_one hiUnion).symm
  rw [perf_uniformDist_monotoneConjunction, perf_uniformDist_monotoneConjunction, hcardS, hunion,
    hcardU, pow_succ]
  ring

/-! ### Bounded-size conjunction representations and polynomial neighborhood -/

/-- Bounded-size support set `S ⊆ Fin n` with `S.card ≤ q` used in Valiant's conjunction and
disjunction representations. -/
@[ext]
structure BoundedConjunction (n q : ℕ) where
  /-- Included variable indices. -/
  support : Finset (Fin n)
  /-- Support cardinality bound. -/
  card_le : support.card ≤ q

instance instDecidableEqBoundedConjunction (n q : ℕ) : DecidableEq (BoundedConjunction n q) :=
  fun a b ↦ decidable_of_iff (a.support = b.support) BoundedConjunction.ext_iff.symm

instance instFintypeBoundedConjunction (n q : ℕ) : Fintype (BoundedConjunction n q) :=
  Fintype.ofEquiv {S : Finset (Fin n) // S.card ≤ q}
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun r ↦ ⟨r.support, r.card_le⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instInhabitedBoundedConjunction (n q : ℕ) : Inhabited (BoundedConjunction n q) :=
  ⟨⟨∅, Nat.zero_le q⟩⟩

/-- Local `(+1 / -1 / swap)` neighborhood on `BoundedConjunction n q`: all bounded conjunctions
within symmetric-difference distance `2`. -/
def monotoneNeighborhood {n q : ℕ} (r : BoundedConjunction n q) :
    Finset (BoundedConjunction n q) :=
  univ.filter fun r' ↦ (symmDiff r.support r'.support).card ≤ 2

/-- Membership in `monotoneNeighborhood`. -/
theorem mem_monotoneNeighborhood_iff {n q : ℕ} {r r' : BoundedConjunction n q} :
    r' ∈ monotoneNeighborhood r ↔ (symmDiff r.support r'.support).card ≤ 2 := by
  simp only [monotoneNeighborhood, mem_filter, mem_univ, true_and]

/-- `monotoneNeighborhood r` has polynomial size at most `(n + 1) ^ 2`. -/
theorem card_monotoneNeighborhood_le {n q : ℕ} (r : BoundedConjunction n q) :
    (monotoneNeighborhood r).card ≤ (n + 1) ^ 2 := by
  let smallSets : Finset (Finset (Fin n)) :=
    powersetCard 0 univ ∪ powersetCard 1 univ ∪ powersetCard 2 univ
  have hinj : Set.InjOn (fun r' : BoundedConjunction n q ↦ symmDiff r.support r'.support)
      (monotoneNeighborhood r) := by
    intro a _ b _ hab
    ext1
    have key := congrArg (symmDiff r.support) hab
    simpa only [symmDiff_symmDiff_cancel_left] using key
  have hmaps : (monotoneNeighborhood r).image
      (fun r' : BoundedConjunction n q ↦ symmDiff r.support r'.support) ⊆ smallSets := by
    intro Δ hΔ
    rcases mem_image.mp hΔ with ⟨r', hr', rfl⟩
    have hle := mem_monotoneNeighborhood_iff.mp hr'
    have hcases : (symmDiff r.support r'.support).card = 0 ∨
        (symmDiff r.support r'.support).card = 1 ∨
        (symmDiff r.support r'.support).card = 2 := by omega
    simp only [smallSets, mem_union, mem_powersetCard_univ]
    exact hcases.elim (fun h0 ↦ Or.inl (Or.inl h0))
      (fun h12 ↦ h12.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr)
  have hcard1 : (monotoneNeighborhood r).card ≤ smallSets.card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hmaps
  have hcard2 : smallSets.card ≤ n.choose 0 + n.choose 1 + n.choose 2 := by
    calc smallSets.card
        ≤ (powersetCard 0 (univ : Finset (Fin n)) ∪ powersetCard 1 univ).card +
            (powersetCard 2 (univ : Finset (Fin n))).card := card_union_le _ _
      _ ≤ (powersetCard 0 (univ : Finset (Fin n))).card +
            (powersetCard 1 (univ : Finset (Fin n))).card +
            (powersetCard 2 (univ : Finset (Fin n))).card := by
          linarith [card_union_le (powersetCard 0 (univ : Finset (Fin n))) (powersetCard 1 univ)]
      _ = n.choose 0 + n.choose 1 + n.choose 2 := by
          simp only [card_powersetCard, card_univ, Fintype.card_fin]
  have hchoose2 : n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    refine Nat.div_le_of_le_mul ?_
    calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ ≤ 2 * (n * n) := by omega
  have hchoose01 : n.choose 0 = 1 ∧ n.choose 1 = n :=
    ⟨Nat.choose_zero_right n, Nat.choose_one_right n⟩
  nlinarith [hcard1, hcard2, hchoose2, hchoose01.1, hchoose01.2]

private theorem symmDiff_insert_card {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hjS : j ∉ S) :
    (symmDiff S (insert j S)).card ≤ 2 := by
  have heq : symmDiff S (insert j S) = {j} := by
    ext k
    simp only [mem_symmDiff, mem_insert, mem_singleton]
    constructor
    · rintro (⟨hkS, hnot⟩ | ⟨ rfl | hkS, hnot⟩)
      · exact False.elim (hnot (Or.inr hkS))
      · rfl
      · exact False.elim (hnot hkS)
    · rintro rfl
      exact Or.inr ⟨Or.inl rfl, hjS⟩
  rw [heq, card_singleton]
  omega

private theorem symmDiff_erase_card {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hiS : i ∈ S) :
    (symmDiff S (S.erase i)).card ≤ 2 := by
  have heq : symmDiff S (S.erase i) = {i} := by
    ext k
    simp only [mem_symmDiff, mem_erase, mem_singleton]
    constructor
    · rintro (⟨hkS, hnot⟩ | ⟨⟨_, hkS⟩, hnot⟩)
      · by_contra hki
        exact hnot ⟨hki, hkS⟩
      · exact False.elim (hnot hkS)
    · rintro rfl
      exact Or.inl ⟨hiS, fun ⟨hne, _⟩ ↦ hne rfl⟩
  rw [heq, card_singleton]
  omega

private theorem symmDiff_swap_card {n : ℕ} {S : Finset (Fin n)} {i j : Fin n} (hjS : j ∉ S) :
    (symmDiff S (insert j (S.erase i))).card ≤ 2 := by
  have hsub : symmDiff S (insert j (S.erase i)) ⊆ {i, j} := by
    intro k hk
    simp only [mem_symmDiff, mem_insert, mem_erase, mem_singleton] at hk ⊢
    rcases hk with ⟨hkS, hnot⟩ | ⟨rfl | ⟨_, hkS⟩, hnot⟩
    · by_cases hki : k = i
      · exact Or.inl hki
      · exact False.elim (hnot (Or.inr ⟨hki, hkS⟩))
    · exact Or.inr rfl
    · exact False.elim (hnot hkS)
  exact (card_le_card hsub).trans (card_insert_le i {j})

/-- **Plateau-free landscape for monotone conjunctions.** Let `0 < ε ≤ 1` and `(2⁻¹)^q ≤ ε / 4`.
Every bounded conjunction `r` with `perf (uniformDist n) (monotoneConjunction T)
(monotoneConjunction r.support) ≤ 1 - ε` has a neighbor `r' ∈ monotoneNeighborhood r` increasing
true performance by at least `4 * ((2⁻¹ : ℝ) ^ q) ^ 2`. -/
theorem exists_beneficial_neighbor_monotoneConjunction {n q : ℕ} (T : Finset (Fin n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : (2⁻¹ : ℝ) ^ q ≤ ε / 4)
    (r : BoundedConjunction n q)
    (hbad : perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction r.support) ≤ 1 - ε) :
    ∃ r' ∈ monotoneNeighborhood r,
      perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction r.support) +
        4 * ((2⁻¹ : ℝ) ^ q) ^ 2 ≤
        perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction r'.support) := by
  set S := r.support
  have hpow_anti : ∀ {a b : ℕ}, a ≤ b → (2⁻¹ : ℝ) ^ b ≤ (2⁻¹ : ℝ) ^ a := fun hab ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have hstep_le : 4 * ((2⁻¹ : ℝ) ^ q) ^ 2 ≤ (2⁻¹ : ℝ) ^ q := by
    have hq4 : 4 * (2⁻¹ : ℝ) ^ q ≤ 1 := by linarith
    have hq0 : 0 ≤ (2⁻¹ : ℝ) ^ q := by positivity
    nlinarith
  by_cases hST : S ⊆ T
  · -- Case 1: S ⊆ T. Since perf ≤ 1 - ε < 1, S ≠ T, so ∃ j ∈ T \ S and S.card < q.
    have hne : S ≠ T := by
      intro heq
      rw [heq, perf_self] at hbad
      linarith
    obtain ⟨j, hjT, hjS⟩ : ∃ j ∈ T, j ∉ S := not_subset.mp fun hTS ↦ hne (Subset.antisymm hST hTS)
    have hScard_lt : S.card < q := by
      by_contra hnotlt
      have hSq : S.card = q := le_antisymm r.card_le (not_lt.mp hnotlt)
      have hunion : T ∪ S = T := union_eq_left.mpr hST
      have hperf := perf_uniformDist_monotoneConjunction T S
      rw [hunion, hSq] at hperf
      have hTpos : 0 ≤ (2⁻¹ : ℝ) ^ T.card := by positivity
      linarith
    let r' : BoundedConjunction n q :=
      ⟨insert j S, by rw [card_insert_of_notMem hjS]; omega⟩
    refine ⟨r', mem_monotoneNeighborhood_iff.mpr (symmDiff_insert_card hjS), ?_⟩
    have hgain := perf_monotoneConjunction_insert_of_mem hjT hjS
    have hSle : (2⁻¹ : ℝ) ^ q ≤ (2⁻¹ : ℝ) ^ S.card := hpow_anti r.card_le
    linarith
  · -- Case 2: ∃ i ∈ S \ T.
    obtain ⟨i, hiS, hiT⟩ := not_subset.mp hST
    by_cases hTS : T ⊆ S
    · -- Subcase 2a: T ⊆ S, erase i.
      let r' : BoundedConjunction n q :=
        ⟨S.erase i, (card_erase_le).trans r.card_le⟩
      refine ⟨r', mem_monotoneNeighborhood_iff.mpr (symmDiff_erase_card hiS), ?_⟩
      have hgain := perf_monotoneConjunction_erase_of_subset hTS hiS hiT
      have hSle : (2⁻¹ : ℝ) ^ q ≤ (2⁻¹ : ℝ) ^ S.card := hpow_anti r.card_le
      have hq0 : 0 ≤ (2⁻¹ : ℝ) ^ q := by positivity
      linarith
    · -- Subcase 2b: ∃ j ∈ T \ S as well.
      obtain ⟨j, hjT, hjS⟩ := not_subset.mp hTS
      by_cases hTq : T.card ≤ q
      · -- |T| ≤ q: swap i out and j in.
        have hji : j ≠ i := fun h ↦ hiT (h ▸ hjT)
        have hjErase : j ∉ S.erase i := fun h ↦ hjS (mem_of_mem_erase h)
        let r' : BoundedConjunction n q :=
          ⟨insert j (S.erase i), by
            rw [card_insert_of_notMem hjErase, card_erase_add_one hiS]
            exact r.card_le⟩
        refine ⟨r', mem_monotoneNeighborhood_iff.mpr (symmDiff_swap_card hjS), ?_⟩
        have hgain := perf_monotoneConjunction_swap hiS hiT hjT hjS
        have hUcard : (T ∪ S).card ≤ 2 * q := by
          calc (T ∪ S).card ≤ T.card + S.card := card_union_le T S
            _ ≤ q + q := add_le_add hTq r.card_le
            _ = 2 * q := by omega
        have hUpow : ((2⁻¹ : ℝ) ^ q) ^ 2 ≤ (2⁻¹ : ℝ) ^ (T ∪ S).card := by
          rw [← pow_mul, mul_comm q 2]
          exact hpow_anti hUcard
        linarith
      · -- |T| > q: |S| < q must hold, so insert j.
        have hTge : q + 1 ≤ T.card := by omega
        have hTpow : (2⁻¹ : ℝ) ^ T.card ≤ (1 / 2) * (2⁻¹ : ℝ) ^ q := by
          calc (2⁻¹ : ℝ) ^ T.card ≤ (2⁻¹ : ℝ) ^ (q + 1) := hpow_anti hTge
            _ = (1 / 2) * (2⁻¹ : ℝ) ^ q := by rw [pow_succ]; ring
        have hScard_lt : S.card < q := by
          by_contra hnotlt
          have hSq : S.card = q := le_antisymm r.card_le (not_lt.mp hnotlt)
          have hperf := perf_uniformDist_monotoneConjunction T S
          rw [hSq] at hperf
          have hUpos : 0 ≤ (2⁻¹ : ℝ) ^ (T ∪ S).card := by positivity
          linarith
        let r' : BoundedConjunction n q :=
          ⟨insert j S, by rw [card_insert_of_notMem hjS]; omega⟩
        refine ⟨r', mem_monotoneNeighborhood_iff.mpr (symmDiff_insert_card hjS), ?_⟩
        have hgain := perf_monotoneConjunction_insert_of_mem hjT hjS
        have hSle : (2⁻¹ : ℝ) ^ q ≤ (2⁻¹ : ℝ) ^ S.card := hpow_anti r.card_le
        linarith

/-! ### General Markov convergence on plateau-free landscapes -/

/-- Support invariant for Markov steps that strictly improve `v` by `t > 0` outside `{r | θ < v r}`
and preserve `{r | θ < v r}` once entered. -/
theorem evolveMarkov_support_progress {R : Type*}
    (step : R → PMF (Option R)) (v : R → ℝ) (θ t : ℝ) (ht : 0 < t)
    (hprog : ∀ r, v r ≤ θ →
      (∀ x ∈ (step r).support, ∃ r', x = some r' ∧ v r + t ≤ v r'))
    (hkeep : ∀ r, θ < v r →
      ∀ x ∈ (step r).support, ∀ r', x = some r' → θ < v r')
    (g : ℕ) (r₀ rFinal : R) (hmem : rFinal ∈ (evolveMarkov step g r₀).support) :
    θ < v rFinal ∨ v r₀ + g * t ≤ v rFinal := by
  induction g generalizing r₀ with
  | zero =>
    rw [evolveMarkov_zero, PMF.mem_support_pure_iff] at hmem
    subst hmem
    right
    simp
  | succ g ih =>
    rw [evolveMarkov_succ, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨opt, hopt, hnext⟩
    by_cases hgood : θ < v r₀
    · left
      cases opt with
      | none =>
        rw [PMF.mem_support_pure_iff] at hnext
        exact hnext ▸ hgood
      | some r₁ =>
        have hr₁ : θ < v r₁ := hkeep r₀ hgood (some r₁) hopt r₁ rfl
        rcases ih r₁ hnext with hfin | hstep
        · exact hfin
        · have hpos : 0 ≤ (g : ℝ) * t := by positivity
          linarith
    · push Not at hgood
      obtain ⟨r₁, rfl, hr₁⟩ := hprog r₀ hgood opt hopt
      rcases ih r₁ hnext with hfin | hstep
      · exact Or.inl hfin
      · right
        push_cast
        linarith

/-- Whenever `v` is bounded in `[-1, 1]` and `step` makes progress `t > 0` outside `{r | θ < v r}`
while keeping `{r | θ < v r}` invariant, `evolveMarkov step g r₀` lands in `{r | θ < v r}` with
probability `1` as soon as `2 < g * t`. -/
theorem evolveMarkov_toOuterMeasure_eq_one_of_progress {R : Type*}
    (step : R → PMF (Option R)) (v : R → ℝ) (hv : ∀ r, v r ∈ Set.Icc (-1) 1)
    (θ t : ℝ) (ht : 0 < t)
    (hprog : ∀ r, v r ≤ θ →
      (∀ x ∈ (step r).support, ∃ r', x = some r' ∧ v r + t ≤ v r'))
    (hkeep : ∀ r, θ < v r →
      ∀ x ∈ (step r).support, ∀ r', x = some r' → θ < v r')
    {g : ℕ} (hg : 2 < g * t) (r₀ : R) :
    (evolveMarkov step g r₀).toOuterMeasure {r | θ < v r} = 1 := by
  have hsub : (evolveMarkov step g r₀).support ⊆ {r | θ < v r} := by
    intro rFinal hmem
    rcases evolveMarkov_support_progress step v θ t ht hprog hkeep g r₀ rFinal hmem with
      hgood | hbig
    · exact hgood
    · exfalso
      have h0 := (hv r₀).1
      have h1 := (hv rFinal).2
      linarith
  rw [PMF.toOuterMeasure_apply]
  have hind : {r | θ < v r}.indicator (evolveMarkov step g r₀) = evolveMarkov step g r₀ := by
    funext x
    by_cases hx : x ∈ {r | θ < v r}
    · unfold Set.indicator
      simp only [hx, ↓reduceIte]
    · unfold Set.indicator
      simp only [hx, ↓reduceIte]
      exact (not_not.mp ((PMF.mem_support_iff _ x).not.mp fun hmem ↦ hx (hsub hmem))).symm
  rw [hind]
  exact (evolveMarkov step g r₀).tsum_coe

private theorem strictStep_progress_and_keep {R : Type*}
    (N : R → Finset R) (v : R → ℝ) (θ t : ℝ) (ht : 0 < t)
    (hhasBene : ∀ r, v r ≤ θ → (beneficialSet (N r) v t r).Nonempty) :
    (∀ r, v r ≤ θ →
      ∀ x ∈ (strictMutatorStepPMF (N r) v t r).support, ∃ r', x = some r' ∧ v r + t ≤ v r') ∧
    (∀ r, θ < v r →
      ∀ x ∈ (strictMutatorStepPMF (N r) v t r).support, ∀ r', x = some r' → θ < v r') := by
  constructor
  · intro r hle x hx
    have hB := hhasBene r hle
    rw [strictMutatorStepPMF_of_nonempty hB, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨r', hr', rfl⟩
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hr'
    exact ⟨r', rfl, (mem_beneficialSet_iff.mp hr').2⟩
  · intro r hgt x hx r' hxeq
    subst hxeq
    by_cases hB : (beneficialSet (N r) v t r).Nonempty
    · rw [strictMutatorStepPMF_of_nonempty hB, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨r'', hr'', heq⟩
      injection heq with hrr
      subst hrr
      rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hr''
      have hgain := (mem_beneficialSet_iff.mp hr'').2
      linarith
    · have hempty : beneficialSet (N r) v t r = ∅ := not_nonempty_iff_eq_empty.mp hB
      rw [strictMutatorStepPMF_of_empty hempty, PMF.mem_support_pure_iff] at hx
      cases hx

/-- Evolutionary system for monotone conjunctions of size at most `q`. -/
def monotoneConjunctionSystem (n q : ℕ) : EvolutionarySystem n (BoundedConjunction n q) where
  eval r := monotoneConjunction r.support
  neighborhood r _ := monotoneNeighborhood r

/-- **Strictly beneficial evolvability of monotone conjunctions under `uniformDist n`**
(`main.tex:36, 44, 60, 234, 351`). For any `0 < ε ≤ 1`, `q` with `(2⁻¹)^q ≤ ε / 4`, threshold
`t = 4 * ((2⁻¹)^q)^2`, and `δ ≥ 0`, `monotoneConjunctionClass n` evolves with probability `1`
(hence `≥ 1 - δ`) from every initial hypothesis in `Nat.floor (2 / t) + 1` generations even with
neutral mutations forbidden. -/
theorem monotoneConjunction_strictlyBeneficialEvolvable (n q : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : (2⁻¹ : ℝ) ^ q ≤ ε / 4) (hδ : 0 ≤ δ) :
    let t := 4 * ((2⁻¹ : ℝ) ^ q) ^ 2
    IsStrictlyBeneficialEvolvableAt (monotoneConjunctionSystem n q)
      (monotoneConjunctionClass n) (uniformDist n)
      (fun f r ↦ perf (uniformDist n) f (monotoneConjunction r.support))
      t ε δ (Nat.floor (2 / t) + 1) := by
  intro t
  rw [isStrictlyBeneficialEvolvableAt_iff]
  intro f hf r₀
  rcases mem_monotoneConjunctionClass_iff.mp hf with ⟨T, rfl⟩
  have ht : 0 < t := by positivity
  have hhasBene : ∀ r : BoundedConjunction n q,
      perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction r.support) ≤ 1 - ε →
      (beneficialSet (monotoneNeighborhood r)
        (fun r' ↦ perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction r'.support))
        t r).Nonempty := by
    intro r hbad
    obtain ⟨r', hr', hgain⟩ :=
      exists_beneficial_neighbor_monotoneConjunction T hε0 hε1 hq r hbad
    exact ⟨r', mem_beneficialSet_iff.mpr ⟨hr', hgain⟩⟩
  obtain ⟨hprog, hkeep⟩ := strictStep_progress_and_keep monotoneNeighborhood
    (fun r' ↦ perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction r'.support))
    (1 - ε) t ht hhasBene
  have hg : 2 < (Nat.floor (2 / t) + 1 : ℕ) * t := by
    have hlt : 2 / t < (Nat.floor (2 / t) + 1 : ℕ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 / t)
    exact (div_lt_iff₀ ht).mp hlt
  have hone := evolveMarkov_toOuterMeasure_eq_one_of_progress
    (fun r ↦ strictMutatorStepPMF (monotoneNeighborhood r)
      (fun r' ↦ perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction r'.support))
      t r)
    (fun r' ↦ perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction r'.support))
    (fun r' ↦ perf_mem_Icc _ _ _) (1 - ε) t ht hprog hkeep hg r₀
  simp only [monotoneConjunctionSystem]
  rw [hone]
  calc ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
    _ = 1 := ENNReal.ofReal_one

/-! ### De Morgan transfer to monotone disjunctions -/

/-- Bitwise negation involution on `BitString n`. -/
def bitNotEquiv (n : ℕ) : Cslib.BitString n ≃ Cslib.BitString n where
  toFun x i := !x i
  invFun x i := !x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem uniformDist_bitNotEquiv (n : ℕ) (x : Cslib.BitString n) :
    uniformDist n (bitNotEquiv n x) = uniformDist n x := by
  simp only [uniformDist_eq, Cslib.Probability.PMF.uniformOfFintype_apply]

/-- Exact De Morgan equality: under `uniformDist n`, the performance between two monotone
disjunctions equals the performance between the corresponding monotone conjunctions. -/
theorem perf_uniformDist_monotoneDisjunction {n : ℕ} (T S : Finset (Fin n)) :
    perf (uniformDist n) (monotoneDisjunction T) (monotoneDisjunction S) =
      perf (uniformDist n) (monotoneConjunction T) (monotoneConjunction S) := by
  have hT : monotoneDisjunction T = fun x ↦ !monotoneConjunction T (bitNotEquiv n x) := by
    funext x
    exact monotoneDisjunction_eq_not_monotoneConjunction_not T x
  have hS : monotoneDisjunction S = fun x ↦ !monotoneConjunction S (bitNotEquiv n x) := by
    funext x
    exact monotoneDisjunction_eq_not_monotoneConjunction_not S x
  rw [hT, hS, perf_not_both]
  exact perf_comp_equiv (uniformDist n) (bitNotEquiv n) (uniformDist_bitNotEquiv n)
    (monotoneConjunction T) (monotoneConjunction S)

/-- Evolutionary system for monotone disjunctions of size at most `q`. -/
def monotoneDisjunctionSystem (n q : ℕ) : EvolutionarySystem n (BoundedConjunction n q) where
  eval r := monotoneDisjunction r.support
  neighborhood r _ := monotoneNeighborhood r

/-- **Strictly beneficial evolvability of monotone disjunctions under `uniformDist n`**
(`main.tex:36, 44, 60, 234, 351`). -/
theorem monotoneDisjunction_strictlyBeneficialEvolvable (n q : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : (2⁻¹ : ℝ) ^ q ≤ ε / 4) (hδ : 0 ≤ δ) :
    let t := 4 * ((2⁻¹ : ℝ) ^ q) ^ 2
    IsStrictlyBeneficialEvolvableAt (monotoneDisjunctionSystem n q)
      (monotoneDisjunctionClass n) (uniformDist n)
      (fun f r ↦ perf (uniformDist n) f (monotoneDisjunction r.support))
      t ε δ (Nat.floor (2 / t) + 1) := by
  intro t
  rw [isStrictlyBeneficialEvolvableAt_iff]
  intro f hf r₀
  rcases mem_monotoneDisjunctionClass_iff.mp hf with ⟨T, rfl⟩
  have hconj := monotoneConjunction_strictlyBeneficialEvolvable n q hε0 hε1 hq hδ
  rw [isStrictlyBeneficialEvolvableAt_iff] at hconj
  have hspec := hconj (monotoneConjunction T) (mem_monotoneConjunctionClass_iff.mpr ⟨T, rfl⟩) r₀
  simp only [monotoneDisjunctionSystem, monotoneConjunctionSystem,
    perf_uniformDist_monotoneDisjunction] at hspec ⊢
  exact hspec

/-- Concrete intended-domain non-vacuity witness at experimental dimension `n = 10` (`main.tex:123`)
and error parameter `ε = 1 / 20 = 0.05` (`main.tex:125`), showing joint satisfiability of the
hypotheses of `monotoneConjunction_strictlyBeneficialEvolvable` at `q = 7`. -/
theorem nonvacuity_monotoneConjunction_n10_eps005 :
    IsStrictlyBeneficialEvolvableAt (monotoneConjunctionSystem 10 7)
      (monotoneConjunctionClass 10) (uniformDist 10)
      (fun f r ↦ perf (uniformDist 10) f (monotoneConjunction r.support))
      (4 * ((2⁻¹ : ℝ) ^ 7) ^ 2) (1 / 20) 0
      (Nat.floor (2 / (4 * ((2⁻¹ : ℝ) ^ 7) ^ 2)) + 1) :=
  monotoneConjunction_strictlyBeneficialEvolvable 10 7 (by norm_num) (by norm_num) (by norm_num)
    le_rfl

end Papers.arxiv_2507_18666
