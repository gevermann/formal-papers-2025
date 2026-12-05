module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Phan, Ilie Ugarcovici, "On the Expected
   Duration of a Generalized Bingo Game", arXiv:2511.20932 (v1),
   https://arxiv.org/abs/2511.20932v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite-Pool Pattern-Completion Framework for Generalized Bingo

This module formalizes under standard Lean axioms the general finite-pool pattern-completion
probability model underlying generalized single-card and multi-card Bingo games. Given a finite
pool `pool : Finset ℕ` of available call numbers and a finite family `𝓛 : Finset (Finset ℕ)` of
winning patterns contained in `pool`, a caller draws all numbers of `pool` without replacement
uniformly at random (`CallerOrder pool`, `callerMeasure pool`). The game terminates at the hitting
time `patternHittingTime 𝓛 σ` when at least one pattern `L ∈ 𝓛` is completely contained in the
first `k` called numbers `calledNumbers σ k`.

Using inclusion-exclusion, binomial ratio identities, and the hockey-stick identity, we establish
exact formulas for the cumulative distribution function, probability mass function, and expected
game duration `(M + 1) * (1 - patternAlternatingSum 𝓛)` where `M = #pool`. We also establish the
independent Bernoulli(`p`) marking-measure and `[0, 1]` integral interpretation of
`1 - patternAlternatingSum 𝓛`, together with sharp `[0, 1]` and `(0, 1)` bounds.

## Main declarations

* `Papers.arxiv_2511_20932.CallerOrder`: caller draw sequences modeled as bijections
  `Fin #pool ≃ pool`, with cardinality `(#pool)!` (`card_callerOrder`).
* `Papers.arxiv_2511_20932.callerMeasure`: uniform probability measure on `CallerOrder pool`.
* `Papers.arxiv_2511_20932.calledNumbers`: the `Finset ℕ` of the first `k` called numbers, with
  subset-inclusion probabilities `callerMeasure_subset_calledNumbers_eq_choose_sub` and
  `callerMeasure_subset_calledNumbers_eq`.
* `Papers.arxiv_2511_20932.patternUnionCard`, `lineCompletionTime`, `patternHittingTime`:
  pattern-union size, single-pattern completion time, and first-pattern hitting time.
* `Papers.arxiv_2511_20932.patternCdf_eq_inclusion_exclusion`, `patternCdf_eq_sum_choose`,
  `patternPmf_eq_cdf_sub`, `patternPmf_eq_sum_choose_sub`, `patternPmf_eq_sum_choose_pred`,
  `patternPmf_eq_sum_mul_choose`: exact inclusion-exclusion CDF and PMF formulas.
* `Papers.arxiv_2511_20932.patternAlternatingSum`, `patternExpectedCalls_eq`: the alternating
  pattern-union sum and master expectation formula `(#pool + 1) * (1 - patternAlternatingSum 𝓛)`.
* `Papers.arxiv_2511_20932.markedAtLeastOnePoly`, `markedNonePoly`, `bernoulliMarkingMeasure`,
  `bernoulliMarkingMeasure_atLeastOne_eq`, `bernoulliMarkingMeasure_none_eq`,
  `one_sub_patternAlternatingSum_eq_integral`,
  `one_sub_patternAlternatingSum_eq_uniformExpectation`,
  `one_sub_patternAlternatingSum_pos_and_lt_one`: Bernoulli(`p`) marking interpretation and strict
  `(0, 1)` bounds.

## Source correspondence

* Vu Phan and Ilie Ugarcovici, *On the Expected Duration of a Generalized Bingo Game*,
  `arXiv:2511.20932v1`, Sections 2–5: caller draw model, inclusion-exclusion CDF/PMF and binomial
  identities (Section 2), master expectation formula and Bernoulli(`p`) integral interpretation
  (Section 3), and arbitrary unique-pattern family conditional formulation (Sections 4–5).

## Formalization Notes

None.
-/

public section

open scoped Finset ProbabilityTheory

namespace Papers.arxiv_2511_20932

/-! ### Part 1: Caller sequences and uniform caller probability measure -/

/-- A caller draw sequence over a finite pool `pool : Finset ℕ` of available numbers, represented
as a bijection from draw positions `Fin #pool` onto `pool`. -/
@[ext]
structure CallerOrder (pool : Finset ℕ) where
  /-- The underlying bijection assigning each zero-indexed draw step to a number in `pool`. -/
  toEquiv : Fin #pool ≃ pool

/-- Canonical equivalence between `CallerOrder pool` and `Fin #pool ≃ pool`. -/
def CallerOrder.equivEquiv (pool : Finset ℕ) : CallerOrder pool ≃ (Fin #pool ≃ pool) where
  toFun := CallerOrder.toEquiv
  invFun := CallerOrder.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `CallerOrder.equivEquiv` extracts `CallerOrder.toEquiv`. -/
@[simp, grind =]
theorem CallerOrder.equivEquiv_apply (pool : Finset ℕ) (σ : CallerOrder pool) :
    CallerOrder.equivEquiv pool σ = σ.toEquiv := by rfl

/-- Applying the inverse of `CallerOrder.equivEquiv` wraps a bijection as a `CallerOrder`. -/
@[simp, grind =]
theorem CallerOrder.equivEquiv_symm_apply (pool : Finset ℕ) (e : Fin #pool ≃ pool) :
    (CallerOrder.equivEquiv pool).symm e = ⟨e⟩ := by rfl

/-- Decidable equality on `CallerOrder pool` induced by `CallerOrder.equivEquiv`. -/
instance instDecidableEqCallerOrder (pool : Finset ℕ) : DecidableEq (CallerOrder pool) :=
  (CallerOrder.equivEquiv pool).injective.decidableEq

/-- Finite enumeration of all caller draw sequences over `pool`. -/
noncomputable instance instFintypeCallerOrder (pool : Finset ℕ) : Fintype (CallerOrder pool) :=
  Fintype.ofEquiv (Fin #pool ≃ pool) (CallerOrder.equivEquiv pool).symm

/-- Every finite pool `pool : Finset ℕ` admits at least one caller draw sequence, obtained by
sorting `pool`. -/
instance instNonemptyCallerOrder (pool : Finset ℕ) : Nonempty (CallerOrder pool) :=
  ⟨⟨(Finset.equivFin pool).symm⟩⟩

/-- Discrete measurable space on `CallerOrder pool`. -/
instance instMeasurableSpaceCallerOrder (pool : Finset ℕ) : MeasurableSpace (CallerOrder pool) := ⊤

/-- Singleton measurability for the discrete measurable space on `CallerOrder pool`. -/
instance instMeasurableSingletonClassCallerOrder (pool : Finset ℕ) :
    MeasurableSingletonClass (CallerOrder pool) := ⟨fun _ ↦ trivial⟩

/-- The number of caller draw sequences over `pool` equals `(#pool)!`. -/
theorem card_callerOrder (pool : Finset ℕ) :
    Fintype.card (CallerOrder pool) = (#pool).factorial := by
  rw [Fintype.card_congr (CallerOrder.equivEquiv pool),
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin #pool)) (Finset.equivFin pool)),
    Fintype.card_perm, Fintype.card_fin]

/-- Uniform probability measure over all caller draw sequences on `pool`. -/
noncomputable def callerMeasure (pool : Finset ℕ) : MeasureTheory.Measure (CallerOrder pool) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `callerMeasure` as `ProbabilityTheory.uniformOn Set.univ`. -/
theorem callerMeasure_def (pool : Finset ℕ) :
    callerMeasure pool = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- `callerMeasure pool` is a probability measure for every finite pool `pool`. -/
instance instIsProbabilityMeasureCallerMeasure (pool : Finset ℕ) :
    MeasureTheory.IsProbabilityMeasure (callerMeasure pool) := by
  rw [callerMeasure_def]; infer_instance

/-- The finite set of numbers called during the first `k` draws under caller sequence `σ`. -/
def calledNumbers {pool : Finset ℕ} (σ : CallerOrder pool) (k : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin #pool ↦ i.val < k)).image (fun i ↦ (σ.toEquiv i).val)

/-- Definitional unfolding of `calledNumbers`. -/
theorem calledNumbers_def {pool : Finset ℕ} (σ : CallerOrder pool) (k : ℕ) :
    calledNumbers σ k =
      (Finset.univ.filter (fun i : Fin #pool ↦ i.val < k)).image (fun i ↦ (σ.toEquiv i).val) := by
  rfl

/-- Before any draws occur (`k = 0`), no numbers have been called. -/
@[simp, grind =]
theorem calledNumbers_zero {pool : Finset ℕ} (σ : CallerOrder pool) :
    calledNumbers σ 0 = ∅ := by simp [calledNumbers]

/-- Every called number belongs to `pool`. -/
theorem calledNumbers_subset_pool {pool : Finset ℕ} (σ : CallerOrder pool) (k : ℕ) :
    calledNumbers σ k ⊆ pool := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact (σ.toEquiv i).property

/-- The set of called numbers grows monotonically with the number of draws `k`. -/
theorem calledNumbers_mono {pool : Finset ℕ} (σ : CallerOrder pool) :
    Monotone (calledNumbers σ) := by
  intro j k hjk x hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  rw [Finset.mem_filter] at hi
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi.1, lt_of_lt_of_le hi.2 hjk⟩, rfl⟩

/-- After `k ≤ #pool` draws without replacement, exactly `k` distinct numbers have been called. -/
theorem card_calledNumbers_of_le {pool : Finset ℕ} (σ : CallerOrder pool) {k : ℕ}
    (hk : k ≤ #pool) : #(calledNumbers σ k) = k := by
  have hinj : Function.Injective (fun i : Fin #pool ↦ (σ.toEquiv i).val) :=
    fun _ _ h ↦ σ.toEquiv.injective (Subtype.ext h)
  rw [calledNumbers_def, Finset.card_image_of_injective _ hinj]
  have hbij :
      #(Finset.univ.filter (fun i : Fin #pool ↦ i.val < k)) = #(Finset.univ : Finset (Fin k)) := by
    refine Finset.card_bij (fun (i : Fin #pool) hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun j _ ↦
        ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  simpa using hbij

/-- Once at least `#pool` draws have occurred, the set of called numbers equals the entire pool. -/
theorem calledNumbers_of_ge {pool : Finset ℕ} (σ : CallerOrder pool) {k : ℕ}
    (hk : #pool ≤ k) : calledNumbers σ k = pool := by
  refine Finset.Subset.antisymm (calledNumbers_subset_pool σ k) (fun x hx ↦ ?_)
  refine Finset.mem_image.mpr ⟨σ.toEquiv.symm ⟨x, hx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (σ.toEquiv.symm ⟨x, hx⟩).isLt hk⟩, ?_⟩
  simp

/-! ### Part 2: Subset inclusion probability and binomial ratio identity -/

/-- Binomial ratio identity rewriting $\binom{M - r}{k - r} / \binom{M}{k}$ as
$\binom{k}{r} / \binom{M}{r}$ for $r \le k \le M$. -/
theorem choose_sub_div_choose_eq {M k r : ℕ} (hrM : r ≤ M) (hrk : r ≤ k) (hkM : k ≤ M) :
    (((M - r).choose (k - r) : ℝ) / M.choose k) = (k.choose r : ℝ) / M.choose r := by
  have hMk : (M.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkM).ne'
  have hMr : (M.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrM).ne'
  rw [div_eq_div_iff hMk hMr]
  have hnat : M.choose k * k.choose r = M.choose r * (M - r).choose (k - r) :=
    Nat.choose_mul hrk
  have hreal : ((M.choose k : ℝ) * k.choose r) = (M.choose r : ℝ) * (M - r).choose (k - r) := by
    exact_mod_cast hnat
  linarith

private theorem callerMeasure_real_eq_card_div {pool : Finset ℕ} (S : Set (CallerOrder pool)) :
    (callerMeasure pool).real S =
      (#(Set.Finite.toFinset (Set.toFinite S)) : ℝ) / ((#pool).factorial : ℝ) := by
  classical
  have hS : S = (Set.Finite.toFinset (Set.toFinite S) : Set (CallerOrder pool)) := by simp
  rw [MeasureTheory.measureReal_def, callerMeasure_def, hS,
    ← Finset.coe_univ, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ, card_callerOrder]
  rw [ENNReal.toReal_div]
  simp

private theorem mem_calledNumbers_of_castLE {pool K : Finset ℕ} {k : ℕ}
    (hk : k ≤ #pool) (σ : CallerOrder pool) (hσ : calledNumbers σ k = K) (j : Fin k) :
    (σ.toEquiv (Fin.castLE hk j)).val ∈ K := by
  rw [← hσ, calledNumbers_def]
  exact Finset.mem_image.mpr
    ⟨Fin.castLE hk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩

private theorem mem_sdiff_of_add_index {pool K : Finset ℕ} {k : ℕ}
    (hk : k ≤ #pool) (σ : CallerOrder pool) (hσ : calledNumbers σ k = K)
    (j : Fin (#pool - k)) :
    (σ.toEquiv ⟨k + j.val, by omega⟩).val ∈ pool \ K := by
  refine Finset.mem_sdiff.mpr ⟨(σ.toEquiv _).property, ?_⟩
  rw [← hσ, calledNumbers_def]
  rintro hmem
  rcases Finset.mem_image.mp hmem with ⟨i, hi, hval⟩
  have hi_lt : i.val < k := (Finset.mem_filter.mp hi).2
  have heq : i = ⟨k + j.val, by omega⟩ := σ.toEquiv.injective (Subtype.ext hval)
  have hval_eq : i.val = k + j.val := congrArg Fin.val heq
  omega

private noncomputable def calledNumbersFiberToProd {pool K : Finset ℕ} {k : ℕ}
    (hk : k ≤ #pool) (hK_card : #K = k)
    (σ : {σ : CallerOrder pool // calledNumbers σ k = K}) :
    (Fin k ≃ K) × (Fin (#pool - k) ≃ ↥(pool \ K)) :=
  (Equiv.ofBijective
      (fun j : Fin k ↦ ⟨(σ.1.toEquiv (Fin.castLE hk j)).val,
        mem_calledNumbers_of_castLE hk σ.1 σ.2 j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ (Fin.castLE_injective hk)
            (σ.1.toEquiv.injective (Subtype.ext (Subtype.mk.inj h))),
          by rw [Fintype.card_fin, Fintype.card_coe, hK_card]⟩),
    Equiv.ofBijective
      (fun j : Fin (#pool - k) ↦ ⟨(σ.1.toEquiv ⟨k + j.val, by omega⟩).val,
        mem_sdiff_of_add_index hk σ.1 σ.2 j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ h ↦ by
            have heq : (⟨k + j₁.val, by omega⟩ : Fin #pool) = ⟨k + j₂.val, by omega⟩ :=
              σ.1.toEquiv.injective (Subtype.ext (Subtype.mk.inj h))
            have hval_eq : k + j₁.val = k + j₂.val := congrArg Fin.val heq
            exact Fin.ext (by omega),
          by
            have hK_sub : K ⊆ pool := σ.2 ▸ calledNumbers_subset_pool σ.1 k
            rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hK_sub, hK_card]⟩))

private def combineSplitMap {pool K : Finset ℕ} {k : ℕ} (hK_sub : K ⊆ pool)
    (p : (Fin k ≃ K) × (Fin (#pool - k) ≃ ↥(pool \ K))) (i : Fin #pool) : pool :=
  if h : i.val < k then
    ⟨(p.1 ⟨i.val, h⟩).val, hK_sub (p.1 ⟨i.val, h⟩).property⟩
  else
    ⟨(p.2 ⟨i.val - k, by omega⟩).val,
      (Finset.mem_sdiff.mp (p.2 ⟨i.val - k, by omega⟩).property).1⟩

private theorem combineSplitMap_bijective {pool K : Finset ℕ} {k : ℕ} (hK_sub : K ⊆ pool)
    (p : (Fin k ≃ K) × (Fin (#pool - k) ≃ ↥(pool \ K))) :
    Function.Bijective (combineSplitMap hK_sub p) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro i₁ i₂ h
    have hval : (combineSplitMap hK_sub p i₁).val = (combineSplitMap hK_sub p i₂).val :=
      congrArg Subtype.val h
    unfold combineSplitMap at hval
    by_cases h₁ : i₁.val < k <;> by_cases h₂ : i₂.val < k
    · simp only [h₁, h₂, ↓reduceDIte] at hval
      exact Fin.ext (Fin.mk.inj (p.1.injective (Subtype.ext hval)))
    · simp only [h₁, h₂, ↓reduceDIte] at hval
      exfalso
      exact (Finset.mem_sdiff.mp (p.2 ⟨i₂.val - k, by omega⟩).property).2
        (hval ▸ (p.1 ⟨i₁.val, h₁⟩).property)
    · simp only [h₁, h₂, ↓reduceDIte] at hval
      exfalso
      exact (Finset.mem_sdiff.mp (p.2 ⟨i₁.val - k, by omega⟩).property).2
        (hval.symm ▸ (p.1 ⟨i₂.val, h₂⟩).property)
    · simp only [h₁, h₂, ↓reduceDIte] at hval
      have hsub_eq : i₁.val - k = i₂.val - k := Fin.mk.inj (p.2.injective (Subtype.ext hval))
      exact Fin.ext (by omega)
  · rw [Fintype.card_fin, Fintype.card_coe]

private noncomputable def calledNumbersProdToFiber {pool K : Finset ℕ} {k : ℕ}
    (hk : k ≤ #pool) (hK_sub : K ⊆ pool) (hK_card : #K = k)
    (p : (Fin k ≃ K) × (Fin (#pool - k) ≃ ↥(pool \ K))) :
    {σ : CallerOrder pool // calledNumbers σ k = K} :=
  ⟨⟨Equiv.ofBijective (combineSplitMap hK_sub p) (combineSplitMap_bijective hK_sub p)⟩, by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [card_calledNumbers_of_le _ hk, hK_card])
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi_lt : i.val < k := (Finset.mem_filter.mp hi).2
    simp only [Equiv.ofBijective_apply, combineSplitMap, hi_lt, ↓reduceDIte]
    exact (p.1 ⟨i.val, hi_lt⟩).property⟩

private theorem card_fiber_calledNumbers {pool K : Finset ℕ} {k : ℕ}
    (hk : k ≤ #pool) (hK_sub : K ⊆ pool) (hK_card : #K = k) :
    #(Finset.univ.filter (fun σ : CallerOrder pool ↦ calledNumbers σ k = K)) =
      k.factorial * (#pool - k).factorial := by
  rw [← Fintype.card_subtype]
  let e : {σ : CallerOrder pool // calledNumbers σ k = K} ≃
      (Fin k ≃ K) × (Fin (#pool - k) ≃ ↥(pool \ K)) :=
    { toFun := calledNumbersFiberToProd hk hK_card
      invFun := calledNumbersProdToFiber hk hK_sub hK_card
      left_inv := fun σ ↦ by
        ext i
        simp only [calledNumbersFiberToProd, calledNumbersProdToFiber,
          Equiv.ofBijective_apply, combineSplitMap]
        split_ifs with h
        · rfl
        · exact congrArg (fun x ↦ (σ.1.toEquiv x).val) (Fin.ext (by dsimp; omega))
      right_inv := fun p ↦ by
        ext j
        · simp only [calledNumbersFiberToProd, calledNumbersProdToFiber,
            Equiv.ofBijective_apply, combineSplitMap, Fin.val_castLE, j.isLt, ↓reduceDIte]
        · have hj : ¬ (k + j.val < k) := by omega
          simp only [calledNumbersFiberToProd, calledNumbersProdToFiber,
            Equiv.ofBijective_apply, combineSplitMap, hj, ↓reduceDIte, Nat.add_sub_cancel_left] }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have hc₁ : Fintype.card (Fin k ≃ K) = k.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k))
      ((Finset.equivFin K).trans (finCongr hK_card))), Fintype.card_perm, Fintype.card_fin]
  have hc₂ : Fintype.card (Fin (#pool - k) ≃ ↥(pool \ K)) = (#pool - k).factorial := by
    have hdiff : #(pool \ K) = #pool - k := by rw [Finset.card_sdiff_of_subset hK_sub, hK_card]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (#pool - k)))
      ((Finset.equivFin (pool \ K)).trans (finCongr hdiff))), Fintype.card_perm, Fintype.card_fin]
  rw [hc₁, hc₂]

private theorem card_powersetCard_filter_superset {pool U : Finset ℕ} {k : ℕ}
    (hU : U ⊆ pool) (hUk : #U ≤ k) :
    #((pool.powersetCard k).filter (fun K ↦ U ⊆ K)) = (#pool - #U).choose (k - #U) := by
  have hbij : #((pool.powersetCard k).filter (fun K ↦ U ⊆ K)) =
      #((pool \ U).powersetCard (k - #U)) := by
    refine Finset.card_bij (fun K _ ↦ K \ U) ?_ ?_ ?_
    · intro K hK
      rcases Finset.mem_filter.mp hK with ⟨hKp, hUK⟩
      rcases Finset.mem_powersetCard.mp hKp with ⟨hKsub, hKcard⟩
      refine Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff hKsub (Finset.Subset.refl U), ?_⟩
      rw [Finset.card_sdiff_of_subset hUK, hKcard]
    · intro K₁ hK₁ K₂ hK₂ hdiff
      have hUK₁ : U ⊆ K₁ := (Finset.mem_filter.mp hK₁).2
      have hUK₂ : U ⊆ K₂ := (Finset.mem_filter.mp hK₂).2
      rw [← Finset.union_sdiff_of_subset hUK₁, hdiff, Finset.union_sdiff_of_subset hUK₂]
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      have hdisj : Disjoint U S :=
        Finset.disjoint_left.mpr fun x hxU hxS ↦ (Finset.mem_sdiff.mp (hSsub hxS)).2 hxU
      refine ⟨U ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.subset_union_left⟩, ?_⟩
      · exact Finset.union_subset hU (hSsub.trans Finset.sdiff_subset)
      · rw [Finset.card_union_of_disjoint hdisj, hScard]
        omega
      · exact Finset.union_sdiff_cancel_left hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hU]

/-- Under `callerMeasure pool`, the probability that a subset `U ⊆ pool` with `#U ≤ k ≤ #pool` is
contained in the first `k` called numbers equals
$\binom{\#pool - \#U}{k - \#U} / \binom{\#pool}{k}$. -/
theorem callerMeasure_subset_calledNumbers_eq_choose_sub {pool U : Finset ℕ} {k : ℕ}
    (hU : U ⊆ pool) (hk : k ≤ #pool) (hUk : #U ≤ k) :
    (callerMeasure pool).real {σ | U ⊆ calledNumbers σ k} =
      (((#pool - #U).choose (k - #U) : ℝ) / (#pool).choose k) := by
  rw [callerMeasure_real_eq_card_div]
  have hfin : Set.Finite.toFinset (Set.toFinite {σ : CallerOrder pool | U ⊆ calledNumbers σ k}) =
      Finset.univ.filter (fun σ : CallerOrder pool ↦ U ⊆ calledNumbers σ k) := by
    ext σ
    simp
  rw [hfin]
  let target := (pool.powersetCard k).filter (fun K ↦ U ⊆ K)
  have hpart : Finset.univ.filter (fun σ : CallerOrder pool ↦ U ⊆ calledNumbers σ k) =
      target.biUnion
        (fun K ↦ Finset.univ.filter (fun σ : CallerOrder pool ↦ calledNumbers σ k = K)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, target,
      Finset.mem_powersetCard]
    constructor
    · intro hUσ
      exact ⟨calledNumbers σ k, ⟨⟨calledNumbers_subset_pool σ k, card_calledNumbers_of_le σ hk⟩,
        hUσ⟩, rfl⟩
    · rintro ⟨K, ⟨_, hUK⟩, rfl⟩
      exact hUK
  have hdisj : (target : Set (Finset ℕ)).PairwiseDisjoint
      (fun K ↦ Finset.univ.filter (fun σ : CallerOrder pool ↦ calledNumbers σ k = K)) := by
    intro K₁ _ K₂ _ hne
    refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ hne ?_
    rw [← (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
  have hcard : #(Finset.univ.filter (fun σ : CallerOrder pool ↦ U ⊆ calledNumbers σ k)) =
      ((#pool - #U).choose (k - #U)) * (k.factorial * (#pool - k).factorial) := by
    rw [hpart, Finset.card_biUnion hdisj]
    have hconst : ∀ K ∈ target,
        #(Finset.univ.filter (fun σ : CallerOrder pool ↦ calledNumbers σ k = K)) =
          k.factorial * (#pool - k).factorial := by
      intro K hK
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1 with ⟨hKsub, hKcard⟩
      exact card_fiber_calledNumbers hk hKsub hKcard
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      card_powersetCard_filter_superset hU hUk]
  rw [hcard]
  have hfact : (#pool).choose k * k.factorial * (#pool - k).factorial = (#pool).factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  rw [← hfact]
  push_cast
  have hck : ((#pool).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hfm : ((#pool - k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (#pool - k)).ne'
  field_simp

/-- Under `callerMeasure pool`, the probability that a subset `U ⊆ pool` is contained in the first
`k ≤ #pool` called numbers equals $\binom{k}{\#U} / \binom{\#pool}{\#U}$ for all `k ≤ #pool`
(including `#U > k`, where both sides vanish). -/
theorem callerMeasure_subset_calledNumbers_eq {pool U : Finset ℕ} {k : ℕ}
    (hU : U ⊆ pool) (hk : k ≤ #pool) :
    (callerMeasure pool).real {σ | U ⊆ calledNumbers σ k} =
      (k.choose #U : ℝ) / (#pool).choose #U := by
  by_cases hUk : #U ≤ k
  · rw [callerMeasure_subset_calledNumbers_eq_choose_sub hU hk hUk]
    exact choose_sub_div_choose_eq (Finset.card_le_card hU) hUk hk
  · have hlt : k < #U := Nat.lt_of_not_ge hUk
    have hempty : {σ : CallerOrder pool | U ⊆ calledNumbers σ k} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      have := Finset.card_le_card hsub
      rw [card_calledNumbers_of_le σ hk] at this
      omega
    rw [hempty, MeasureTheory.measureReal_empty, Nat.choose_eq_zero_of_lt hlt]
    simp

/-! ### Part 3: Pattern union cardinality, line completion time, and game hitting time -/

/-- Number of distinct elements covered by the union of a family `X` of patterns. -/
def patternUnionCard {α : Type*} [DecidableEq α] (X : Finset (Finset α)) : ℕ := #(X.biUnion id)

/-- Definitional unfolding of `patternUnionCard`. -/
theorem patternUnionCard_def {α : Type*} [DecidableEq α] (X : Finset (Finset α)) :
    patternUnionCard X = #(X.biUnion id) := by rfl

/-- The empty family of patterns covers `0` elements. -/
@[simp, grind =]
theorem patternUnionCard_empty {α : Type*} [DecidableEq α] :
    patternUnionCard (∅ : Finset (Finset α)) = 0 := by simp [patternUnionCard]

/-- Number of draws required for a single pattern `L` to be completely called under `σ`. -/
noncomputable def lineCompletionTime {pool : Finset ℕ} (L : Finset ℕ)
    (σ : CallerOrder pool) : ℕ := sInf {k : ℕ | L ⊆ calledNumbers σ k}

/-- Definitional unfolding of `lineCompletionTime`. -/
theorem lineCompletionTime_def {pool : Finset ℕ} (L : Finset ℕ) (σ : CallerOrder pool) :
    lineCompletionTime L σ = sInf {k : ℕ | L ⊆ calledNumbers σ k} := by rfl

/-- First draw step at which at least one winning pattern `L ∈ 𝓛` is completely called under `σ`. -/
noncomputable def patternHittingTime {pool : Finset ℕ} (𝓛 : Finset (Finset ℕ))
    (σ : CallerOrder pool) : ℕ := sInf {k : ℕ | ∃ L ∈ 𝓛, L ⊆ calledNumbers σ k}

/-- Definitional unfolding of `patternHittingTime`. -/
theorem patternHittingTime_def {pool : Finset ℕ} (𝓛 : Finset (Finset ℕ))
    (σ : CallerOrder pool) :
    patternHittingTime 𝓛 σ = sInf {k : ℕ | ∃ L ∈ 𝓛, L ⊆ calledNumbers σ k} := by rfl

/-- A pattern `L ⊆ pool` is completed by step `k` if and only if `L ⊆ calledNumbers σ k`. -/
theorem lineCompletionTime_le_iff {pool L : Finset ℕ} (hL : L ⊆ pool)
    (σ : CallerOrder pool) (k : ℕ) :
    lineCompletionTime L σ ≤ k ↔ L ⊆ calledNumbers σ k := by
  have hne : {m : ℕ | L ⊆ calledNumbers σ m}.Nonempty :=
    ⟨#pool, by simpa [calledNumbers_of_ge σ le_rfl] using hL⟩
  exact ⟨fun hle ↦ (Nat.sInf_mem hne).trans (calledNumbers_mono σ hle), fun h ↦ Nat.sInf_le h⟩

/-- At least one pattern in `𝓛` is completed by step `k` if and only if some `L ∈ 𝓛` satisfies
`L ⊆ calledNumbers σ k`. -/
theorem patternHittingTime_le_iff {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) (σ : CallerOrder pool) (k : ℕ) :
    patternHittingTime 𝓛 σ ≤ k ↔ ∃ L ∈ 𝓛, L ⊆ calledNumbers σ k := by
  rcases h𝓛 with ⟨L₀, hL₀⟩
  have hne : {m : ℕ | ∃ L ∈ 𝓛, L ⊆ calledNumbers σ m}.Nonempty :=
    ⟨#pool, L₀, hL₀, by simpa [calledNumbers_of_ge σ le_rfl] using hsub L₀ hL₀⟩
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  rcases Nat.sInf_mem hne with ⟨L, hL, hLm⟩
  exact ⟨L, hL, hLm.trans (calledNumbers_mono σ hle)⟩

/-- Every nonempty family of patterns inside `pool` is completed within at most `#pool` draws. -/
theorem patternHittingTime_le_card_pool {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) (σ : CallerOrder pool) :
    patternHittingTime 𝓛 σ ≤ #pool := by
  rw [patternHittingTime_le_iff h𝓛 hsub]
  rcases h𝓛 with ⟨L, hL⟩
  exact ⟨L, hL, by simpa [calledNumbers_of_ge σ le_rfl] using hsub L hL⟩

/-- When every pattern in `𝓛` is nonempty, at least one draw is required to complete a pattern. -/
theorem patternHittingTime_pos_of_nonempty {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) (hne : ∀ L ∈ 𝓛, L.Nonempty)
    (σ : CallerOrder pool) : 1 ≤ patternHittingTime 𝓛 σ := by
  by_contra hlt
  have hle : patternHittingTime 𝓛 σ ≤ 0 := by omega
  rcases (patternHittingTime_le_iff h𝓛 hsub σ 0).mp hle with ⟨L, hL, hL0⟩
  rw [calledNumbers_zero, Finset.subset_empty] at hL0
  exact (hne L hL).ne_empty hL0

/-- The game hitting time is the minimum of `lineCompletionTime L σ` over `L ∈ 𝓛`. -/
theorem patternHittingTime_eq_inf_lineCompletionTime {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) (σ : CallerOrder pool) :
    patternHittingTime 𝓛 σ = 𝓛.inf' h𝓛 (fun L ↦ lineCompletionTime L σ) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' h𝓛 _ fun L hL ↦ ?_
    rw [patternHittingTime_le_iff h𝓛 hsub]
    exact ⟨L, hL, (lineCompletionTime_le_iff (hsub L hL) σ _).mp le_rfl⟩
  · rcases (patternHittingTime_le_iff h𝓛 hsub σ (patternHittingTime 𝓛 σ)).mp le_rfl with
      ⟨L, hL, hLk⟩
    exact (Finset.inf'_le (fun L ↦ lineCompletionTime L σ) hL).trans
      ((lineCompletionTime_le_iff (hsub L hL) σ _).mpr hLk)

/-- The event `{σ | patternHittingTime 𝓛 σ ≤ k}` is the union over `L ∈ 𝓛` of
`{σ | lineCompletionTime L σ ≤ k}`. -/
theorem setOf_patternHittingTime_le_eq_iUnion {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) (k : ℕ) :
    {σ : CallerOrder pool | patternHittingTime 𝓛 σ ≤ k} =
      ⋃ L ∈ 𝓛, {σ | lineCompletionTime L σ ≤ k} := by
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, patternHittingTime_le_iff h𝓛 hsub]
  exact exists_congr fun L ↦
    and_congr_right fun hL ↦ (lineCompletionTime_le_iff (hsub L hL) σ k).symm

/-! ### Part 4: Inclusion-exclusion CDF, PMF, expectation, and master linearity theorem -/

/-- Inclusion-exclusion expansion of the cumulative distribution function of
`patternHittingTime`. -/
theorem patternCdf_eq_inclusion_exclusion {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) (k : ℕ) :
    (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ ≤ k} =
      ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (callerMeasure pool).real (⋂ L ∈ X, {σ | lineCompletionTime L σ ≤ k}) := by
  rw [setOf_patternHittingTime_le_eq_iUnion h𝓛 hsub k]
  exact MeasureTheory.measureReal_biUnion_eq_sum_powerset (fun _ _ ↦ trivial)

/-- Closed-form inclusion-exclusion CDF formula in terms of binomial coefficients
$\binom{k}{m(X)} / \binom{\#pool}{m(X)}$ for `k ≤ #pool`. -/
theorem patternCdf_eq_sum_choose {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) {k : ℕ} (hk : k ≤ #pool) :
    (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ ≤ k} =
      ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          ((k.choose (patternUnionCard X) : ℝ) / (#pool).choose (patternUnionCard X)) := by
  rw [patternCdf_eq_inclusion_exclusion h𝓛 hsub k]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hXsub : X ⊆ 𝓛 := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  have hinter : (⋂ L ∈ X, {σ : CallerOrder pool | lineCompletionTime L σ ≤ k}) =
      {σ : CallerOrder pool | X.biUnion id ⊆ calledNumbers σ k} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.biUnion_subset_iff_forall_subset, id_eq]
    exact forall₂_congr fun L hL ↦ lineCompletionTime_le_iff (hsub L (hXsub hL)) σ k
  have hU : X.biUnion id ⊆ pool :=
    Finset.biUnion_subset.mpr fun L hL ↦ hsub L (hXsub hL)
  rw [hinter, callerMeasure_subset_calledNumbers_eq hU hk, patternUnionCard_def]

/-- For `1 ≤ k`, the probability mass function at `k` equals the difference of the CDF at `k` and
`k - 1`. -/
theorem patternPmf_eq_cdf_sub {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)} {k : ℕ} (hk1 : 1 ≤ k) :
    (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ = k} =
      (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ ≤ k} -
        (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ ≤ k - 1} := by
  have hunion : {σ : CallerOrder pool | patternHittingTime 𝓛 σ ≤ k} =
      {σ | patternHittingTime 𝓛 σ ≤ k - 1} ∪ {σ | patternHittingTime 𝓛 σ = k} := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  have hdisj : Disjoint {σ : CallerOrder pool | patternHittingTime 𝓛 σ ≤ k - 1}
      {σ | patternHittingTime 𝓛 σ = k} := by
    refine Set.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
    simp only [Set.mem_ofPred_eq] at h₁ h₂; omega
  have hmeas := MeasureTheory.measureReal_union (μ := callerMeasure pool) hdisj trivial
  rw [← hunion] at hmeas; linarith

/-- Inclusion-exclusion PMF formula expressed via differences
$\binom{k}{m(X)} - \binom{k-1}{m(X)}$. -/
theorem patternPmf_eq_sum_choose_sub {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #pool) :
    (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ = k} =
      ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (((k.choose (patternUnionCard X) : ℝ) - (k - 1).choose (patternUnionCard X)) /
            (#pool).choose (patternUnionCard X)) := by
  rw [patternPmf_eq_cdf_sub hk1, patternCdf_eq_sum_choose h𝓛 hsub hk,
    patternCdf_eq_sum_choose h𝓛 hsub (by omega : k - 1 ≤ #pool), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Inclusion-exclusion PMF formula using Pascal's identity
$\binom{k-1}{m(X)-1} / \binom{\#pool}{m(X)}$ when all patterns in `𝓛` are nonempty. -/
theorem patternPmf_eq_sum_choose_pred {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) (hne : ∀ L ∈ 𝓛, L.Nonempty)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #pool) :
    (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ = k} =
      ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (((k - 1).choose (patternUnionCard X - 1) : ℝ) /
            (#pool).choose (patternUnionCard X)) := by
  rw [patternPmf_eq_sum_choose_sub h𝓛 hsub hk1 hk]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rcases Finset.mem_filter.mp hX with ⟨hXpow, L, hLX⟩
  rcases hne L (Finset.mem_powerset.mp hXpow hLX) with ⟨a, haL⟩
  have hr1 : 1 ≤ patternUnionCard X :=
    Finset.one_le_card.mpr ⟨a, Finset.mem_biUnion.mpr ⟨L, hLX, haL⟩⟩
  obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr1
  rw [hr']
  have hcR : (((k' + 1).choose (r' + 1) : ℝ)) = (k'.choose r' : ℝ) + k'.choose (r' + 1) := by
    exact_mod_cast Nat.choose_succ_succ k' r'
  simp only [Nat.add_sub_cancel_right]
  rw [show (((k' + 1).choose (r' + 1) : ℝ) - k'.choose (r' + 1)) = k'.choose r' by linarith]

/-- Inclusion-exclusion PMF formula rewritten with numerator $m(X)\binom{k}{m(X)}$ and denominator
$k \binom{\#pool}{m(X)}$, valid even without assuming patterns are nonempty. -/
theorem patternPmf_eq_sum_mul_choose {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #pool) :
    (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ = k} =
      ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (((patternUnionCard X : ℝ) * k.choose (patternUnionCard X)) /
            ((k : ℝ) * (#pool).choose (patternUnionCard X))) := by
  rw [patternPmf_eq_sum_choose_sub h𝓛 hsub hk1 hk]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rcases eq_or_ne (patternUnionCard X) 0 with hr0 | hr0
  · simp [hr0]
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hr0)
    rw [hr']
    simp only [Nat.add_sub_cancel_right]
    have hcR : (((k' + 1).choose (r' + 1) : ℝ)) = (k'.choose r' : ℝ) + k'.choose (r' + 1) := by
      exact_mod_cast Nat.choose_succ_succ k' r'
    have hmR : ((k' + 1 : ℕ) : ℝ) * k'.choose r' =
        ((k' + 1).choose (r' + 1) : ℝ) * ((r' + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k' r'
    have hk_ne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : (((k' + 1).choose (r' + 1) : ℝ) - k'.choose (r' + 1)) =
        (((r' + 1 : ℕ) : ℝ) * (k' + 1).choose (r' + 1)) / ((k' + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hk_ne]
      calc (((k' + 1).choose (r' + 1) : ℝ) - k'.choose (r' + 1)) * ((k' + 1 : ℕ) : ℝ)
          = ((k' + 1 : ℕ) : ℝ) * (k'.choose r' : ℝ) := by
            rw [show (((k' + 1).choose (r' + 1) : ℝ) - k'.choose (r' + 1)) = k'.choose r' by
              linarith, mul_comm]
        _ = ((r' + 1 : ℕ) : ℝ) * (k' + 1).choose (r' + 1) := by linarith
    rw [hdiff, div_div]

/-- Expected number of calls expressed as $\sum_{k=1}^{\#pool} k \, P(B = k)$. -/
theorem patternExpectedCalls_eq_sum_pmf {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) :
    ∫ σ, (patternHittingTime 𝓛 σ : ℝ) ∂(callerMeasure pool) =
      ∑ k ∈ Finset.Icc 1 #pool,
        (k : ℝ) * (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ = k} := by
  rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (CallerOrder pool)),
      patternHittingTime 𝓛 σ ∈ Finset.Icc 0 #pool := fun σ _ ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, patternHittingTime_le_card_pool h𝓛 hsub σ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ Finset.Icc 0 #pool,
      (∑ σ ∈ Finset.univ.filter (fun σ : CallerOrder pool ↦ patternHittingTime 𝓛 σ = k),
        (callerMeasure pool).real {σ} • (patternHittingTime 𝓛 σ : ℝ)) =
        (k : ℝ) * (callerMeasure pool).real {σ | patternHittingTime 𝓛 σ = k} := by
    intro k _
    have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : CallerOrder pool ↦ patternHittingTime 𝓛 σ = k),
        (callerMeasure pool).real {σ} • (patternHittingTime 𝓛 σ : ℝ) =
          (k : ℝ) * (callerMeasure pool).real {σ} := fun σ hσ ↦ by
      rw [(Finset.mem_filter.mp hσ).2, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, MeasureTheory.sum_measureReal_singleton]
    congr 2; ext σ; simp
  rw [Finset.sum_congr rfl hfib]
  have hIcc : Finset.Icc 0 #pool = insert 0 (Finset.Icc 1 #pool) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; simp

/-- Expected number of calls expanded as a double sum over `k ∈ [1, #pool]` and nonempty
subfamilies `X ⊆ 𝓛`. -/
theorem patternExpectedCalls_eq_double_sum {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) :
    ∫ σ, (patternHittingTime 𝓛 σ : ℝ) ∂(callerMeasure pool) =
      ∑ k ∈ Finset.Icc 1 #pool, ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) *
          (((patternUnionCard X : ℝ) * k.choose (patternUnionCard X)) /
            (#pool).choose (patternUnionCard X)) := by
  rw [patternExpectedCalls_eq_sum_pmf h𝓛 hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
  rw [patternPmf_eq_sum_mul_choose h𝓛 hsub hk1 hkM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  field_simp

/-- Alternating pattern-union sum
$S(\mathcal{L}) = \sum_{\emptyset \neq X \subseteq \mathcal{L}} (-1)^{|X|+1} \frac{1}{m(X)+1}$. -/
noncomputable def patternAlternatingSum {α : Type*} [DecidableEq α] (𝓛 : Finset (Finset α)) : ℝ :=
  ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty,
    (-1 : ℝ) ^ (#X + 1) * (1 / ((patternUnionCard X : ℝ) + 1))

/-- Definitional unfolding of `patternAlternatingSum`. -/
theorem patternAlternatingSum_def {α : Type*} [DecidableEq α] (𝓛 : Finset (Finset α)) :
    patternAlternatingSum 𝓛 =
      ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (#X + 1) * (1 / ((patternUnionCard X : ℝ) + 1)) := by rfl

attribute [irreducible] patternAlternatingSum

/-- Relabeling ground elements along an injection `f : α ↪ β` preserves `patternAlternatingSum`. -/
theorem patternAlternatingSum_image_emb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (𝓛 : Finset (Finset α)) :
    patternAlternatingSum (𝓛.image (fun L ↦ L.map f)) = patternAlternatingSum 𝓛 := by
  symm
  rw [patternAlternatingSum_def, patternAlternatingSum_def]
  have hginj : Function.Injective (fun L : Finset α ↦ L.map f) := Finset.map_injective f
  refine Finset.sum_bij (fun X _ ↦ X.image (fun L ↦ L.map f)) ?_ ?_ ?_ ?_
  · intro X hX
    rcases Finset.mem_filter.mp hX with ⟨hXpow, hXne⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hXne.image _⟩
    exact Finset.image_subset_image (Finset.mem_powerset.mp hXpow)
  · intro X₁ _ X₂ _ h
    exact Finset.image_injective hginj h
  · intro Y hY
    rcases Finset.mem_filter.mp hY with ⟨hYpow, hYne⟩
    have hYsub : Y ⊆ 𝓛.image (fun L ↦ L.map f) := Finset.mem_powerset.mp hYpow
    let X := 𝓛.filter (fun L ↦ L.map f ∈ Y)
    have hXY : X.image (fun L ↦ L.map f) = Y := by
      ext M
      simp only [Finset.mem_image, Finset.mem_filter, X]
      constructor
      · rintro ⟨L, ⟨_, hLM⟩, rfl⟩
        exact hLM
      · intro hMY
        rcases Finset.mem_image.mp (hYsub hMY) with ⟨L, hL𝓛, rfl⟩
        exact ⟨L, ⟨hL𝓛, hMY⟩, rfl⟩
    have hXne : X.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.image_empty] at hXY
      exact hYne.ne_empty hXY.symm
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ 𝓛), hXne⟩,
      hXY⟩
  · intro X _
    rw [Finset.card_image_of_injective X hginj]
    have hunion : patternUnionCard (X.image (fun L ↦ L.map f)) = patternUnionCard X := by
      rw [patternUnionCard_def, patternUnionCard_def]
      have hbi : (X.image (fun L ↦ L.map f)).biUnion id = (X.biUnion id).map f := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_map]
        constructor
        · rintro ⟨_, ⟨L, hL, rfl⟩, hy⟩
          rcases Finset.mem_map.mp hy with ⟨a, ha, rfl⟩
          exact ⟨a, ⟨L, hL, ha⟩, rfl⟩
        · rintro ⟨a, ⟨L, hL, ha⟩, rfl⟩
          exact ⟨L.map f, ⟨L, hL, rfl⟩, Finset.mem_map_of_mem f ha⟩
      rw [hbi, Finset.card_map]
    rw [hunion]

private theorem sum_powerset_filter_nonempty_neg_one_pow_succ {α : Type*}
    {𝓛 : Finset (Finset α)} (h𝓛 : 𝓛.Nonempty) :
    ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (#X + 1) = 1 := by
  classical
  have hzero : (∑ X ∈ 𝓛.powerset, (-1 : ℝ) ^ #X) = 0 := by
    exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty h𝓛
  have hsplit : (∑ X ∈ 𝓛.powerset, (-1 : ℝ) ^ #X) =
      (∑ X ∈ 𝓛.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ #X) +
        ∑ X ∈ 𝓛.powerset.filter (fun X ↦ ¬ X.Nonempty), (-1 : ℝ) ^ #X :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hempty : 𝓛.powerset.filter (fun X ↦ ¬ X.Nonempty) = {∅} := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset 𝓛, h⟩⟩
  rw [hempty, Finset.sum_singleton, Finset.card_empty, pow_zero] at hsplit
  have hneg : (∑ X ∈ 𝓛.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (#X + 1)) =
      -(∑ X ∈ 𝓛.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ #X) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ by ring
  linarith

/-- Master linearity formula: the expected number of draws to complete at least one pattern in a
nonempty family `𝓛` inside `pool` equals `(#pool + 1) * (1 - patternAlternatingSum 𝓛)`. -/
theorem patternExpectedCalls_eq {pool : Finset ℕ} {𝓛 : Finset (Finset ℕ)}
    (h𝓛 : 𝓛.Nonempty) (hsub : ∀ L ∈ 𝓛, L ⊆ pool) :
    ∫ σ, (patternHittingTime 𝓛 σ : ℝ) ∂(callerMeasure pool) =
      ((#pool : ℝ) + 1) * (1 - patternAlternatingSum 𝓛) := by
  rw [patternExpectedCalls_eq_double_sum h𝓛 hsub, Finset.sum_comm]
  have hinner : ∀ X ∈ 𝓛.powerset.filter Finset.Nonempty,
      (∑ k ∈ Finset.Icc 1 #pool,
        (-1 : ℝ) ^ (#X + 1) *
          (((patternUnionCard X : ℝ) * k.choose (patternUnionCard X)) /
            (#pool).choose (patternUnionCard X))) =
        ((#pool : ℝ) + 1) *
          ((-1 : ℝ) ^ (#X + 1) *
            ((patternUnionCard X : ℝ) / ((patternUnionCard X : ℝ) + 1))) := by
    intro X hX
    set M := #pool
    set r := patternUnionCard X
    have hXsub : X ⊆ 𝓛 := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
    have hrM : r ≤ M := Finset.card_le_card
      (Finset.biUnion_subset.mpr fun L hL ↦ hsub L (hXsub hL))
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hfactor : (∑ k ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (#X + 1) * (((r : ℝ) * k.choose r) / (M.choose r : ℝ))) =
          (-1 : ℝ) ^ (#X + 1) * ((r : ℝ) / (M.choose r : ℝ)) *
            ∑ k ∈ Finset.Icc 1 M, (k.choose r : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hfactor]
      have hsum_nat : ∑ k ∈ Finset.Icc 1 M, k.choose r = (M + 1).choose (r + 1) := by
        rw [← Nat.sum_Icc_choose M r]
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc hr1 le_rfl) fun k hk₁ hkr ↦ ?_
        rw [Finset.mem_Icc] at hk₁ hkr
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hsum_real :
          (∑ k ∈ Finset.Icc 1 M, (k.choose r : ℝ)) = ((M + 1).choose (r + 1) : ℝ) := by
        exact_mod_cast hsum_nat
      rw [hsum_real]
      have hmul : (M + 1) * M.choose r = (M + 1).choose (r + 1) * (r + 1) :=
        Nat.add_one_mul_choose_eq M r
      have hmul_real : ((M : ℝ) + 1) * (M.choose r : ℝ) =
          ((M + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) := by
        exact_mod_cast hmul
      have hMr_ne : (M.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrM).ne'
      have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
      have hratio : ((M + 1).choose (r + 1) : ℝ) / (M.choose r : ℝ) =
          ((M : ℝ) + 1) / ((r : ℝ) + 1) := by
        rw [div_eq_div_iff hMr_ne hr1_ne]
        linarith
      calc (-1 : ℝ) ^ (#X + 1) * ((r : ℝ) / (M.choose r : ℝ)) * ((M + 1).choose (r + 1) : ℝ)
          = (-1 : ℝ) ^ (#X + 1) * (r : ℝ) *
              (((M + 1).choose (r + 1) : ℝ) / (M.choose r : ℝ)) := by ring
        _ = (-1 : ℝ) ^ (#X + 1) * (r : ℝ) * (((M : ℝ) + 1) / ((r : ℝ) + 1)) := by rw [hratio]
        _ = ((M : ℝ) + 1) * ((-1 : ℝ) ^ (#X + 1) * ((r : ℝ) / ((r : ℝ) + 1))) := by ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  have hsplit : ∀ X ∈ 𝓛.powerset.filter Finset.Nonempty,
      (-1 : ℝ) ^ (#X + 1) * ((patternUnionCard X : ℝ) / ((patternUnionCard X : ℝ) + 1)) =
        (-1 : ℝ) ^ (#X + 1) -
          (-1 : ℝ) ^ (#X + 1) * (1 / ((patternUnionCard X : ℝ) + 1)) := by
    intro X _
    have hpos : (patternUnionCard X : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
    sum_powerset_filter_nonempty_neg_one_pow_succ h𝓛, patternAlternatingSum_def]

/-! ### Part 5: Bernoulli(`p`) marking measure and `[0, 1]` integral interpretation -/

/-- Inclusion-exclusion polynomial $P(p) = \sum_{\emptyset \neq X \subseteq \mathcal{L}}
(-1)^{|X|+1} p^{m(X)}$ representing the probability that at least one pattern is fully marked. -/
def markedAtLeastOnePoly {α : Type*} [DecidableEq α] (𝓛 : Finset (Finset α)) (p : ℝ) : ℝ :=
  ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (#X + 1) * p ^ patternUnionCard X

/-- Definitional unfolding of `markedAtLeastOnePoly`. -/
theorem markedAtLeastOnePoly_def {α : Type*} [DecidableEq α] (𝓛 : Finset (Finset α)) (p : ℝ) :
    markedAtLeastOnePoly 𝓛 p =
      ∑ X ∈ 𝓛.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (#X + 1) * p ^ patternUnionCard X := by
  rfl

/-- Complementary polynomial $Q(p) = 1 - P(p)$ representing the probability that no pattern in `𝓛`
is fully marked under independent Bernoulli(`p`) marking. -/
def markedNonePoly {α : Type*} [DecidableEq α] (𝓛 : Finset (Finset α)) (p : ℝ) : ℝ :=
  1 - markedAtLeastOnePoly 𝓛 p

/-- Definitional unfolding of `markedNonePoly`. -/
theorem markedNonePoly_def {α : Type*} [DecidableEq α] (𝓛 : Finset (Finset α)) (p : ℝ) :
    markedNonePoly 𝓛 p = 1 - markedAtLeastOnePoly 𝓛 p := by rfl

/-- Product probability measure on `ground → Bool` under which each element of `ground` is marked
`true` independently with probability `p : unitInterval`. -/
noncomputable def bernoulliMarkingMeasure {α : Type*} (ground : Finset α)
    (p : unitInterval) : MeasureTheory.Measure (ground → Bool) :=
  MeasureTheory.Measure.pi (fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p)

/-- Definitional unfolding of `bernoulliMarkingMeasure`. -/
theorem bernoulliMarkingMeasure_def {α : Type*} (ground : Finset α) (p : unitInterval) :
    bernoulliMarkingMeasure ground p =
      MeasureTheory.Measure.pi (fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p) := by rfl

/-- `bernoulliMarkingMeasure ground p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliMarkingMeasure {α : Type*} (ground : Finset α)
    (p : unitInterval) : MeasureTheory.IsProbabilityMeasure (bernoulliMarkingMeasure ground p) := by
  rw [bernoulliMarkingMeasure_def]; infer_instance

/-- Under independent Bernoulli(`p`) marking of `ground`, the probability that at least one pattern
`L ∈ 𝓛` (with `L ⊆ ground`) is completely marked `true` equals `markedAtLeastOnePoly 𝓛 p`. -/
theorem bernoulliMarkingMeasure_atLeastOne_eq {α : Type*} [DecidableEq α]
    {ground : Finset α} {𝓛 : Finset (Finset α)} (hsub : ∀ L ∈ 𝓛, L ⊆ ground)
    (p : unitInterval) :
    (bernoulliMarkingMeasure ground p).real
      {ω : ground → Bool | ∃ L ∈ 𝓛, ∀ x : ground, x.1 ∈ L → ω x = true} =
      markedAtLeastOnePoly 𝓛 (p : ℝ) := by
  have hunion : {ω : ground → Bool | ∃ L ∈ 𝓛, ∀ x : ground, x.1 ∈ L → ω x = true} =
      ⋃ L ∈ 𝓛, {ω : ground → Bool | ∀ x : ground, x.1 ∈ L → ω x = true} := by ext ω; simp
  rw [hunion, MeasureTheory.measureReal_biUnion_eq_sum_powerset
    (fun L _ ↦ (Set.toFinite _).measurableSet), markedAtLeastOnePoly_def]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hXsub : X ⊆ 𝓛 := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  let U := X.biUnion id
  have hUground : U ⊆ ground := Finset.biUnion_subset.mpr fun L hL ↦ hsub L (hXsub hL)
  let S : Finset ↥ground := ground.attach.filter (fun x ↦ x.1 ∈ U)
  have hinter : (⋂ L ∈ X, {ω : ground → Bool | ∀ x : ground, x.1 ∈ L → ω x = true}) =
      (S : Set ↥ground).pi (fun _ ↦ ({true} : Set Bool)) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_attach, true_and, Set.mem_singleton_iff, S, U, Finset.mem_biUnion, id_eq]
    exact ⟨fun h x ⟨L, hLX, hxL⟩ ↦ h L hLX x hxL, fun h L hLX x hxL ↦ h x ⟨L, hLX, hxL⟩⟩
  have hcardS : #S = patternUnionCard X := by
    have hmap : S.map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, S]
      exact ⟨fun ⟨a, _, haU, hay⟩ ↦ hay ▸ haU, fun hyU ↦ ⟨y, hUground hyU, hyU, rfl⟩⟩
    change #S = #U
    rw [← hmap, Finset.card_map]
  rw [hinter, MeasureTheory.measureReal_def, bernoulliMarkingMeasure_def,
    MeasureTheory.Measure.pi_pi_finset]
  have hbern : ProbabilityTheory.bernoulliMeasure true false p ({true} : Set Bool) =
      ENNReal.ofNNReal (unitInterval.toNNReal p) :=
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton true) rfl (by decide)
  simp only [hbern, Finset.prod_const, hcardS, ENNReal.toReal_pow, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal]

/-- Under independent Bernoulli(`p`) marking of `ground`, the probability that no pattern in `𝓛`
is completely marked `true` equals `markedNonePoly 𝓛 p`. -/
theorem bernoulliMarkingMeasure_none_eq {α : Type*} [DecidableEq α]
    {ground : Finset α} {𝓛 : Finset (Finset α)} (hsub : ∀ L ∈ 𝓛, L ⊆ ground)
    (p : unitInterval) :
    (bernoulliMarkingMeasure ground p).real
      {ω : ground → Bool | ∀ L ∈ 𝓛, ¬ ∀ x : ground, x.1 ∈ L → ω x = true} =
      markedNonePoly 𝓛 (p : ℝ) := by
  have hcompl : {ω : ground → Bool | ∀ L ∈ 𝓛, ¬ ∀ x : ground, x.1 ∈ L → ω x = true} =
      {ω : ground → Bool | ∃ L ∈ 𝓛, ∀ x : ground, x.1 ∈ L → ω x = true}ᶜ := by ext ω; simp
  rw [hcompl, MeasureTheory.probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    bernoulliMarkingMeasure_atLeastOne_eq hsub p, markedNonePoly_def]

/-- For every `p ∈ [0, 1]`, `markedNonePoly 𝓛 p` lies in `[0, 1]`. -/
theorem markedNonePoly_nonneg_and_le_one {α : Type*} [DecidableEq α] (𝓛 : Finset (Finset α))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ markedNonePoly 𝓛 p ∧ markedNonePoly 𝓛 p ≤ 1 := by
  let q : unitInterval := ⟨p, hp0, hp1⟩
  have hsub : ∀ L ∈ 𝓛, L ⊆ 𝓛.biUnion id := fun L hL ↦ Finset.subset_biUnion_of_mem id hL
  rw [← bernoulliMarkingMeasure_none_eq hsub q]
  exact ⟨MeasureTheory.measureReal_nonneg, MeasureTheory.measureReal_le_one⟩

private theorem markedNonePoly_bounds {α : Type*} [DecidableEq α] {𝓛 : Finset (Finset α)}
    (h𝓛 : 𝓛.Nonempty) (hne : ∀ L ∈ 𝓛, L.Nonempty) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ #(𝓛.biUnion id) ≤ markedNonePoly 𝓛 p ∧
      markedNonePoly 𝓛 p ≤ 1 - p ^ #(𝓛.biUnion id) := by
  let q : unitInterval := ⟨p, hp0, hp1⟩
  let ground := 𝓛.biUnion id
  have hsub : ∀ L ∈ 𝓛, L ⊆ ground := fun L hL ↦ Finset.subset_biUnion_of_mem id hL
  let E : Set (ground → Bool) :=
    {ω : ground → Bool | ∀ L ∈ 𝓛, ¬ ∀ x : ground, x.1 ∈ L → ω x = true}
  have hE : (bernoulliMarkingMeasure ground q).real E = markedNonePoly 𝓛 p :=
    bernoulliMarkingMeasure_none_eq hsub q
  constructor
  · let ω₀ : ground → Bool := fun _ ↦ false
    have hω₀ : ({ω₀} : Set (ground → Bool)) ⊆ E := by
      intro ω hω L hL hall
      rw [Set.mem_singleton_iff.mp hω] at hall
      rcases hne L hL with ⟨a, haL⟩
      exact Bool.false_ne_true (hall ⟨a, hsub L hL haL⟩ haL)
    have hle := MeasureTheory.measureReal_mono (μ := bernoulliMarkingMeasure ground q) hω₀
    have hsing : (bernoulliMarkingMeasure ground q).real {ω₀} = (1 - p) ^ #ground := by
      rw [MeasureTheory.measureReal_def, bernoulliMarkingMeasure_def,
        MeasureTheory.Measure.pi_singleton]
      have hbf : ProbabilityTheory.bernoulliMeasure true false q ({false} : Set Bool) =
          ENNReal.ofNNReal (unitInterval.toNNReal (unitInterval.symm q)) :=
        ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem q
          (measurableSet_singleton false) (by decide) rfl
      simp only [ω₀, hbf, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ENNReal.toReal_pow, ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      rfl
    rwa [hE, hsing] at hle
  · let ω₁ : ground → Bool := fun _ ↦ true
    have hω₁ : ({ω₁} : Set (ground → Bool)) ⊆ Eᶜ := by
      intro ω hω hEω
      rw [Set.mem_singleton_iff.mp hω] at hEω
      rcases h𝓛 with ⟨L₀, hL₀⟩
      exact hEω L₀ hL₀ (fun _ _ ↦ rfl)
    have hle := MeasureTheory.measureReal_mono (μ := bernoulliMarkingMeasure ground q) hω₁
    rw [MeasureTheory.probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, hE] at hle
    have hsing : (bernoulliMarkingMeasure ground q).real {ω₁} = p ^ #ground := by
      rw [MeasureTheory.measureReal_def, bernoulliMarkingMeasure_def,
        MeasureTheory.Measure.pi_singleton]
      have hbt : ProbabilityTheory.bernoulliMeasure true false q ({true} : Set Bool) =
          ENNReal.ofNNReal (unitInterval.toNNReal q) :=
        ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem q
          (measurableSet_singleton true) rfl (by decide)
      simp only [ω₁, hbt, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ENNReal.toReal_pow, ENNReal.coe_toReal, unitInterval.coe_toNNReal]
      rfl
    linarith [hsing]

/-- For a nonempty family `𝓛` of nonempty patterns and `p ∈ (0, 1)`, `markedNonePoly 𝓛 p` lies
strictly between `0` and `1`. -/
theorem markedNonePoly_pos_and_lt_one {α : Type*} [DecidableEq α] {𝓛 : Finset (Finset α)}
    (h𝓛 : 𝓛.Nonempty) (hne : ∀ L ∈ 𝓛, L.Nonempty) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < markedNonePoly 𝓛 p ∧ markedNonePoly 𝓛 p < 1 := by
  obtain ⟨hlow, hhigh⟩ := markedNonePoly_bounds h𝓛 hne hp0.le hp1.le
  exact ⟨lt_of_lt_of_le (pow_pos (by linarith) _) hlow, by linarith [pow_pos hp0 #(𝓛.biUnion id)]⟩

private theorem continuous_markedAtLeastOnePoly {α : Type*} [DecidableEq α]
    (𝓛 : Finset (Finset α)) : Continuous (markedAtLeastOnePoly 𝓛) := by
  unfold markedAtLeastOnePoly; fun_prop

private theorem continuous_markedNonePoly {α : Type*} [DecidableEq α]
    (𝓛 : Finset (Finset α)) : Continuous (markedNonePoly 𝓛) :=
  continuous_const.sub (continuous_markedAtLeastOnePoly 𝓛)

/-- Integral representation $S(\mathcal{L}) = \int_0^1 P(p)\,dp$. -/
theorem patternAlternatingSum_eq_integral {α : Type*} [DecidableEq α] (𝓛 : Finset (Finset α)) :
    patternAlternatingSum 𝓛 = ∫ p in (0 : ℝ)..1, markedAtLeastOnePoly 𝓛 p := by
  simp only [markedAtLeastOnePoly_def, patternAlternatingSum_def]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  · intro X _
    exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

/-- Integral representation $1 - S(\mathcal{L}) = \int_0^1 Q(p)\,dp$. -/
theorem one_sub_patternAlternatingSum_eq_integral {α : Type*} [DecidableEq α]
    (𝓛 : Finset (Finset α)) :
    1 - patternAlternatingSum 𝓛 = ∫ p in (0 : ℝ)..1, markedNonePoly 𝓛 p := by
  simp only [markedNonePoly_def]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
    ((continuous_markedAtLeastOnePoly 𝓛).intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_const, sub_zero, one_smul, ← patternAlternatingSum_eq_integral]

/-- Expectation representation of `1 - patternAlternatingSum 𝓛` with respect to the uniform
probability measure `volume[|Set.Icc (0 : ℝ) 1]` on `[0, 1]`. -/
theorem one_sub_patternAlternatingSum_eq_uniformExpectation {α : Type*} [DecidableEq α]
    (𝓛 : Finset (Finset α)) :
    1 - patternAlternatingSum 𝓛 =
      ∫ p, markedNonePoly 𝓛 p ∂(MeasureTheory.volume[|Set.Icc (0 : ℝ) 1]) := by
  have hcond : (MeasureTheory.volume[|Set.Icc (0 : ℝ) 1]) =
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  rw [hcond, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, one_sub_patternAlternatingSum_eq_integral]

/-- For every family `𝓛`, `1 - patternAlternatingSum 𝓛` lies in `[0, 1]`. -/
theorem one_sub_patternAlternatingSum_nonneg_and_le_one {α : Type*} [DecidableEq α]
    (𝓛 : Finset (Finset α)) :
    0 ≤ 1 - patternAlternatingSum 𝓛 ∧ 1 - patternAlternatingSum 𝓛 ≤ 1 := by
  rw [one_sub_patternAlternatingSum_eq_integral]
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
      (markedNonePoly_nonneg_and_le_one 𝓛 hp.1 hp.2).1
  · have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((continuous_markedNonePoly 𝓛).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)
      (fun p hp ↦ (markedNonePoly_nonneg_and_le_one 𝓛 hp.1 hp.2).2)
    simpa using hle

/-- For every nonempty family `𝓛` of nonempty patterns, `1 - patternAlternatingSum 𝓛` lies strictly
in `(0, 1)`. -/
theorem one_sub_patternAlternatingSum_pos_and_lt_one {α : Type*} [DecidableEq α]
    {𝓛 : Finset (Finset α)} (h𝓛 : 𝓛.Nonempty) (hne : ∀ L ∈ 𝓛, L.Nonempty) :
    0 < 1 - patternAlternatingSum 𝓛 ∧ 1 - patternAlternatingSum 𝓛 < 1 := by
  rw [one_sub_patternAlternatingSum_eq_integral]
  set m := #(𝓛.biUnion id)
  have hint_low : ∫ p in (0 : ℝ)..1, (1 - p) ^ m = 1 / ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ m) 1, sub_self, sub_zero, integral_pow]
    simp
  have hint_high : ∫ p in (0 : ℝ)..1, (1 - p ^ m) = 1 - 1 / ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      ((continuous_pow m).intervalIntegrable 0 1), intervalIntegral.integral_const, integral_pow]
    simp
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  constructor
  · have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      ((continuous_markedNonePoly 𝓛).intervalIntegrable 0 1)
      (fun p hp ↦ (markedNonePoly_bounds h𝓛 hne hp.1 hp.2).1)
    linarith
  · have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((continuous_markedNonePoly 𝓛).intervalIntegrable 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (fun p hp ↦ (markedNonePoly_bounds h𝓛 hne hp.1 hp.2).2)
    linarith

end Papers.arxiv_2511_20932
