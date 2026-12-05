module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Adaptive
   quantum phase estimation can be better than non-adaptive", arXiv:2511.05372,
   https://arxiv.org/abs/2511.05372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05372.Defs
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Adaptive Reduction, Projective POVMs, and Phase-Sum Bounds

This module establishes the shared non-adaptive infrastructure for Sections 2.2, 3.2, and 4 of
Noah Linden and Ronald de Wolf, *Adaptive quantum phase estimation can be better than
non-adaptive* (`arXiv:2511.05372`):

- **Two-way reduction to `(N + 1)`-dimensional phase states** (Section 2.2, eqs. (5)–(7)):
  `NonAdaptiveAlgorithm.hammingWeights`, `nonAdaptive_reduced_inner_eq`,
  `NonAdaptiveAlgorithm.ofReduced`, and `NonAdaptiveAlgorithm.ofProductReduced`.
- **Projective POVM construction** (`povmOfOrthonormal`, `povmOfOrthonormal_prob_some`,
  `kronecker_prob_prodState`).
- **Exponential phase-sum bounds** (`one_sub_sq_div_two_le_cos`, `avg_phaseExp_norm_sq_ge`,
  `norm_phaseExp_sub_one_le`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped Matrix ComplexOrder Kronecker BigOperators
open Cslib.Quantum

section ReducedEquivalence

/-- Hamming-weight probabilities `b_j = ∑_{|x| = j, w} |ψ(x, w)|²` induced by a non-adaptive
algorithm (Section 2.2, eqs. (5)–(7)). -/
noncomputable def NonAdaptiveAlgorithm.hammingWeights {F : Finset ℝ} {N : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (j : Fin (N + 1)) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : (Fin N → Bool) × W ↦ hammingWeight p.1 = j.1),
    ‖alg.initState.ofLp p‖ ^ 2

/-- Every Hamming-weight probability is nonnegative. -/
theorem NonAdaptiveAlgorithm.hammingWeights_nonneg {F : Finset ℝ} {N : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (j : Fin (N + 1)) :
    0 ≤ alg.hammingWeights j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Hamming-weight probabilities of a non-adaptive algorithm sum to `1`. -/
theorem NonAdaptiveAlgorithm.sum_hammingWeights {F : Finset ℝ} {N : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) :
    ∑ j : Fin (N + 1), alg.hammingWeights j = 1 := by
  unfold NonAdaptiveAlgorithm.hammingWeights
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset ((Fin N → Bool) × W)))
    (t := (Finset.univ : Finset (Fin (N + 1))))
    (g := fun p : (Fin N → Bool) × W ↦
      (⟨hammingWeight p.1, Nat.lt_succ_of_le (hammingWeight_le p.1)⟩ : Fin (N + 1)))
    (f := fun p : (Fin N → Bool) × W ↦ ‖alg.initState.ofLp p‖ ^ 2)
    (fun _ _ ↦ Finset.mem_univ _)
  have hEq : ∑ j : Fin (N + 1),
      ∑ p ∈ Finset.univ.filter (fun p : (Fin N → Bool) × W ↦ hammingWeight p.1 = j.1),
        ‖alg.initState.ofLp p‖ ^ 2 =
      ∑ j : Fin (N + 1),
      ∑ p ∈ Finset.univ.filter (fun p : (Fin N → Bool) × W ↦
        (⟨hammingWeight p.1, Nat.lt_succ_of_le (hammingWeight_le p.1)⟩ : Fin (N + 1)) = j),
        ‖alg.initState.ofLp p‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp [Fin.ext_iff]
  rw [hEq, hfiber, ← EuclideanSpace.norm_sq_eq, alg.norm_initState, one_pow]

/-- Section 2.2 (eqs. (5)–(7), (12)): the inner product between final states of any non-adaptive
algorithm depends only on its Hamming-weight distribution `alg.hammingWeights`. -/
theorem nonAdaptive_reduced_inner_eq {F : Finset ℝ} {N : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (φ₁ φ₂ : ℝ) :
    inner ℂ (alg.finalState φ₁) (alg.finalState φ₂) =
      ∑ j : Fin (N + 1), ((alg.hammingWeights j : ℝ) : ℂ) *
        phaseExp ((j.1 : ℝ) * (φ₂ - φ₁)) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ p : (Fin N → Bool) × W,
      inner ℂ ((alg.finalState φ₁).ofLp p) ((alg.finalState φ₂).ofLp p) =
        ((‖alg.initState.ofLp p‖ ^ 2 : ℝ) : ℂ) *
          phaseExp ((hammingWeight p.1 : ℝ) * (φ₂ - φ₁)) := by
    intro p
    rw [alg.finalState_apply φ₁ p, alg.finalState_apply φ₂ p, RCLike.inner_apply]
    have hconj : (starRingEnd ℂ) (phaseExp ((hammingWeight p.1 : ℝ) * φ₁) * alg.initState.ofLp p) =
        phaseExp (-((hammingWeight p.1 : ℝ) * φ₁)) * (starRingEnd ℂ) (alg.initState.ofLp p) := by
      rw [map_mul, ← Complex.star_def, star_phaseExp]
    rw [hconj]
    calc
      phaseExp ((hammingWeight p.1 : ℝ) * φ₂) * alg.initState.ofLp p *
          (phaseExp (-((hammingWeight p.1 : ℝ) * φ₁)) * (starRingEnd ℂ) (alg.initState.ofLp p))
        = ((starRingEnd ℂ) (alg.initState.ofLp p) * alg.initState.ofLp p) *
            (phaseExp (-((hammingWeight p.1 : ℝ) * φ₁)) *
              phaseExp ((hammingWeight p.1 : ℝ) * φ₂)) := by ring
      _ = ((‖alg.initState.ofLp p‖ ^ 2 : ℝ) : ℂ) *
            phaseExp ((hammingWeight p.1 : ℝ) * (φ₂ - φ₁)) := by
          rw [Complex.conj_mul', ← phaseExp_add]
          push_cast
          congr 2
          ring
  simp_rw [hterm]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset ((Fin N → Bool) × W)))
    (t := (Finset.univ : Finset (Fin (N + 1))))
    (g := fun p : (Fin N → Bool) × W ↦
      (⟨hammingWeight p.1, Nat.lt_succ_of_le (hammingWeight_le p.1)⟩ : Fin (N + 1)))
    (f := fun p : (Fin N → Bool) × W ↦
      ((‖alg.initState.ofLp p‖ ^ 2 : ℝ) : ℂ) * phaseExp ((hammingWeight p.1 : ℝ) * (φ₂ - φ₁)))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold NonAdaptiveAlgorithm.hammingWeights
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun p hp ↦ ?_
  · ext p; simp [Fin.ext_iff]
  · have hEq : hammingWeight p.1 = j.1 := (Finset.mem_filter.mp hp).2
    rw [hEq]

/-- Canonical embedding `Fin (N + 1) ↪ (Fin N → Bool)` sending `j` to `1^j 0^{N - j}`. -/
def hammingEmbed (N : ℕ) : Fin (N + 1) ↪ (Fin N → Bool) where
  toFun j i := decide (i.1 < j.1)
  inj' j₁ j₂ h := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : j₁.1 < N := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp j₂.2)
      have hval := congr_fun h ⟨j₁.1, hi⟩
      simp [hlt] at hval
    · have hi : j₂.1 < N := lt_of_lt_of_le hgt (Nat.lt_succ_iff.mp j₁.2)
      have hval := congr_fun h ⟨j₂.1, hi⟩
      simp [hgt] at hval

/-- Evaluation formula for `hammingEmbed`. -/
theorem hammingEmbed_apply (N : ℕ) (j : Fin (N + 1)) (i : Fin N) :
    hammingEmbed N j i = decide (i.1 < j.1) := by
  unfold hammingEmbed; rfl

/-- The Hamming weight of `hammingEmbed N j` equals `j`. -/
theorem hammingWeight_hammingEmbed (N : ℕ) (j : Fin (N + 1)) :
    hammingWeight (hammingEmbed N j) = j.1 := by
  rw [hammingWeight_eq]
  have hfilt : (Finset.univ.filter fun i : Fin N ↦ hammingEmbed N j i = true) =
      Finset.univ.filter fun i : Fin N ↦ i.1 < j.1 := by
    ext i
    simp [hammingEmbed_apply]
  rw [hfilt]
  have hcard : (Finset.univ.filter fun i : Fin N ↦ i.1 < j.1).card =
      ((Finset.range j.1).attach).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro a _ b _ h; exact Fin.ext (congr_arg Subtype.val h)
    · intro ⟨m, hm⟩ _
      have hmj : m < j.1 := Finset.mem_range.mp hm
      have hmN : m < N := lt_of_lt_of_le hmj (Nat.lt_succ_iff.mp j.2)
      exact ⟨⟨m, hmN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩, rfl⟩
  rw [hcard, Finset.card_attach, Finset.card_range]

/-- Product Hamming embedding `Fin (N₁ + 1) × Fin (N₂ + 1) ↪ (Fin (N₁ + N₂) → Bool)` sending
`(j₁, j₂)` to the concatenation of `hammingEmbed N₁ j₁` and `hammingEmbed N₂ j₂`. -/
def prodHammingEmbed (N₁ N₂ : ℕ) : Fin (N₁ + 1) × Fin (N₂ + 1) ↪ (Fin (N₁ + N₂) → Bool) where
  toFun p i :=
    if h : i.1 < N₁ then hammingEmbed N₁ p.1 ⟨i.1, h⟩
    else hammingEmbed N₂ p.2 ⟨i.1 - N₁, by omega⟩
  inj' p₁ p₂ h := by
    apply Prod.ext
    · apply (hammingEmbed N₁).injective
      funext i
      have hval := congr_fun h ⟨i.1, by omega⟩
      simpa [i.2] using hval
    · apply (hammingEmbed N₂).injective
      funext i
      have hval := congr_fun h ⟨N₁ + i.1, by omega⟩
      have hnot : ¬ (N₁ + i.1 < N₁) := by omega
      simp only [hnot, ↓reduceDIte] at hval
      have hfin : (⟨N₁ + i.1 - N₁, by omega⟩ : Fin N₂) = i :=
        Fin.ext (Nat.add_sub_cancel_left N₁ i.1)
      simpa [hfin] using hval

/-- Evaluation formula for `prodHammingEmbed`. -/
theorem prodHammingEmbed_apply (N₁ N₂ : ℕ) (p : Fin (N₁ + 1) × Fin (N₂ + 1))
    (i : Fin (N₁ + N₂)) :
    prodHammingEmbed N₁ N₂ p i =
      if h : i.1 < N₁ then hammingEmbed N₁ p.1 ⟨i.1, h⟩
      else hammingEmbed N₂ p.2 ⟨i.1 - N₁, by omega⟩ := by
  unfold prodHammingEmbed; rfl

/-- The Hamming weight of `prodHammingEmbed N₁ N₂ (j₁, j₂)` equals `j₁ + j₂`. -/
theorem hammingWeight_prodHammingEmbed (N₁ N₂ : ℕ) (j₁ : Fin (N₁ + 1)) (j₂ : Fin (N₂ + 1)) :
    hammingWeight (prodHammingEmbed N₁ N₂ (j₁, j₂)) = j₁.1 + j₂.1 := by
  rw [hammingWeight_eq]
  let S := Finset.univ.filter fun i : Fin (N₁ + N₂) ↦ prodHammingEmbed N₁ N₂ (j₁, j₂) i = true
  let S₁ := S.filter fun i : Fin (N₁ + N₂) ↦ i.1 < N₁
  let S₂ := S.filter fun i : Fin (N₁ + N₂) ↦ ¬ (i.1 < N₁)
  have hsplit : S.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun i : Fin (N₁ + N₂) ↦ i.1 < N₁)).symm
  have hcard1 : S₁.card = hammingWeight (hammingEmbed N₁ j₁) := by
    rw [hammingWeight_eq]
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hS, hlt⟩
      have htrue := (Finset.mem_filter.mp hS).2
      rw [prodHammingEmbed_apply] at htrue
      simp only [hlt, ↓reduceDIte] at htrue
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
    · intro a _ b _ h
      have hval := congr_arg Fin.val h
      exact Fin.ext hval
    · intro i hi
      have htrue := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.1, by omega⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, i.2⟩
      rw [prodHammingEmbed_apply]
      simp only [i.2, ↓reduceDIte]
      exact htrue
  have hcard2 : S₂.card = hammingWeight (hammingEmbed N₂ j₂) := by
    rw [hammingWeight_eq]
    refine Finset.card_bij (fun i hi ↦ ⟨i.1 - N₁, by
      have hnot := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hS, hnot⟩
      have htrue := (Finset.mem_filter.mp hS).2
      rw [prodHammingEmbed_apply] at htrue
      simp only [hnot, ↓reduceDIte] at htrue
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
    · intro a ha b hb h
      have hna := (Finset.mem_filter.mp ha).2
      have hnb := (Finset.mem_filter.mp hb).2
      have hval := congr_arg Fin.val h
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro i hi
      have htrue := (Finset.mem_filter.mp hi).2
      have hnot : ¬ (N₁ + i.1 < N₁) := by omega
      refine ⟨⟨N₁ + i.1, by omega⟩, ?_, Fin.ext (Nat.add_sub_cancel_left N₁ i.1)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnot⟩
      rw [prodHammingEmbed_apply]
      simp only [hnot, ↓reduceDIte]
      have hfin : (⟨N₁ + i.1 - N₁, by omega⟩ : Fin N₂) = i :=
        Fin.ext (Nat.add_sub_cancel_left N₁ i.1)
      simpa [hfin] using htrue
  change S.card = j₁.1 + j₂.1
  rw [hsplit, hcard1, hcard2, hammingWeight_hammingEmbed, hammingWeight_hammingEmbed]

/-- Push forward a POVM along an embedding `e : ι ↪ κ`, assigning the orthogonal complement
of the embedded subspace to a default outcome `a₀ : A`. -/
noncomputable def pushforwardPOVM {A ι κ : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) (M : POVM A ι) (a₀ : A) : POVM A κ :=
  let lift : Matrix ι ι ℂ → Matrix κ κ ℂ := fun B ↦
    Matrix.of fun k₁ k₂ ↦
      if h : (∃ i₁, e i₁ = k₁) ∧ (∃ i₂, e i₂ = k₂) then
        B h.1.choose h.2.choose
      else 0
  let Pcompl : Matrix κ κ ℂ :=
    Matrix.diagonal fun k ↦ if ∃ i, e i = k then (0 : ℂ) else 1
  { effect := fun a ↦ lift (M.effect a) + if a = a₀ then Pcompl else 0
    posSemidef := fun a ↦ by
      have hlift : (lift (M.effect a)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        constructor
        · ext k₁ k₂
          simp only [lift, Matrix.conjTranspose_apply, Matrix.of_apply]
          by_cases h1 : ∃ i₁, e i₁ = k₁ <;> by_cases h2 : ∃ i₂, e i₂ = k₂
          · simp only [h1, h2, and_self, ↓reduceDIte]
            have hH := (M.posSemidef a).isHermitian
            have hentry := congr_fun (congr_fun hH.eq h1.choose) h2.choose
            simpa [Matrix.conjTranspose_apply] using hentry
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        · intro x
          have hsum : star x ⬝ᵥ (lift (M.effect a) *ᵥ x) =
              star (x ∘ e) ⬝ᵥ (M.effect a *ᵥ (x ∘ e)) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, lift, Matrix.of_apply,
              Function.comp_apply]
            have hleft : ∑ k₁ : κ, star (x k₁) * ∑ k₂ : κ,
                (if h : (∃ i₁, e i₁ = k₁) ∧ (∃ i₂, e i₂ = k₂) then
                  M.effect a h.1.choose h.2.choose else 0) * x k₂ =
                ∑ k₁ ∈ Finset.univ.image e, star (x k₁) * ∑ k₂ ∈ Finset.univ.image e,
                (if h : (∃ i₁, e i₁ = k₁) ∧ (∃ i₂, e i₂ = k₂) then
                  M.effect a h.1.choose h.2.choose else 0) * x k₂ := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
                congr 1
                rw [← Finset.sum_subset (Finset.subset_univ _)]
                intro k₂ _ hk₂
                have hnot : ¬ (∃ i₂, e i₂ = k₂) := by
                  rintro ⟨i₂, rfl⟩; exact hk₂ (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩)
                simp [hnot]
              · intro k₁ _ hk₁
                have hnot : ¬ (∃ i₁, e i₁ = k₁) := by
                  rintro ⟨i₁, rfl⟩; exact hk₁ (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩)
                simp [hnot]
            rw [hleft, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            congr 1
            rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            have h1 : ∃ i, e i = e i₁ := ⟨i₁, rfl⟩
            have h2 : ∃ i, e i = e i₂ := ⟨i₂, rfl⟩
            have hc1 : h1.choose = i₁ := e.injective h1.choose_spec
            have hc2 : h2.choose = i₂ := e.injective h2.choose_spec
            simp only [h1, h2, and_self, ↓reduceDIte, hc1, hc2]
          rw [hsum]
          exact (M.posSemidef a).dotProduct_mulVec_nonneg (x ∘ e)
      have hP : Pcompl.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro k
        split_ifs <;> simp
      by_cases ha : a = a₀
      · subst ha; simp only [↓reduceIte]; exact hlift.add hP
      · simp only [ha, ↓reduceIte, add_zero]; exact hlift
    sum_effect := by
      ext k₁ k₂
      simp only [Matrix.sum_apply, Matrix.add_apply, Finset.sum_add_distrib, Matrix.one_apply]
      have hPsum : (∑ x : A, (if x = a₀ then Pcompl else 0) k₁ k₂) = Pcompl k₁ k₂ := by
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      rw [hPsum]
      simp only [lift, Matrix.of_apply, Pcompl, Matrix.diagonal_apply]
      by_cases h1 : ∃ i₁, e i₁ = k₁ <;> by_cases h2 : ∃ i₂, e i₂ = k₂
      · simp only [h1, h2, and_self, ↓reduceDIte, ↓reduceIte]
        have hsum := congr_fun (congr_fun M.sum_effect h1.choose) h2.choose
        simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
        rw [hsum]
        by_cases hk : k₁ = k₂
        · have hc : h1.choose = h2.choose :=
            e.injective (h1.choose_spec.trans (hk.trans h2.choose_spec.symm))
          simp [hk]
        · have hc : h1.choose ≠ h2.choose := fun h ↦
            hk (h1.choose_spec.symm.trans ((congr_arg e h).trans h2.choose_spec))
          simp [hk, hc]
      · have hk : k₁ ≠ k₂ := fun h ↦ h2 (h ▸ h1)
        simp [h1, h2, hk]
      · have hk : k₁ ≠ k₂ := fun h ↦ h1 (h ▸ h2)
        simp [h1, h2, hk]
      · simp [h1, h2] }

/-- Evaluating `pushforwardPOVM` on an embedded state reproduces the original POVM probability. -/
theorem pushforwardPOVM_prob_embed {A ι κ : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ↪ κ) (M : POVM A ι) (a₀ : A) (ψ : EuclideanSpace ℂ ι) (a : A) :
    let ψ' : EuclideanSpace ℂ κ :=
      WithLp.toLp 2 fun k ↦ if h : ∃ i, e i = k then ψ.ofLp h.choose else 0
    (pushforwardPOVM e M a₀).prob ψ' a = M.prob ψ a := by
  intro ψ'
  simp only [POVM.prob, pushforwardPOVM]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.add_apply, Matrix.of_apply]
  have hleft : ∑ k₁ : κ, star (ψ'.ofLp k₁) * ∑ k₂ : κ,
      ((if h : (∃ i₁, e i₁ = k₁) ∧ (∃ i₂, e i₂ = k₂) then
          M.effect a h.1.choose h.2.choose else 0) +
        (if a = a₀ then Matrix.diagonal (fun k ↦ if ∃ i, e i = k then (0 : ℂ) else 1) else 0)
          k₁ k₂) * ψ'.ofLp k₂ =
      ∑ k₁ ∈ Finset.univ.image e, star (ψ'.ofLp k₁) * ∑ k₂ ∈ Finset.univ.image e,
      ((if h : (∃ i₁, e i₁ = k₁) ∧ (∃ i₂, e i₂ = k₂) then
          M.effect a h.1.choose h.2.choose else 0) +
        (if a = a₀ then Matrix.diagonal (fun k ↦ if ∃ i, e i = k then (0 : ℂ) else 1) else 0)
          k₁ k₂) * ψ'.ofLp k₂ := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro k₂ _ hk₂
      have hnot : ¬ (∃ i₂, e i₂ = k₂) := by
        rintro ⟨i₂, rfl⟩; exact hk₂ (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩)
      simp [ψ', hnot]
    · intro k₁ _ hk₁
      have hnot : ¬ (∃ i₁, e i₁ = k₁) := by
        rintro ⟨i₁, rfl⟩; exact hk₁ (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩)
      simp [ψ', hnot]
  rw [hleft, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  have h1 : ∃ i, e i = e i₁ := ⟨i₁, rfl⟩
  have hc1 : h1.choose = i₁ := e.injective h1.choose_spec
  have hψ1 : ψ'.ofLp (e i₁) = ψ.ofLp i₁ := by
    simp only [ψ', h1, ↓reduceDIte, hc1]
  rw [hψ1]
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  have h2 : ∃ i, e i = e i₂ := ⟨i₂, rfl⟩
  have hc2 : h2.choose = i₂ := e.injective h2.choose_spec
  have hψ2 : ψ'.ofLp (e i₂) = ψ.ofLp i₂ := by
    simp only [ψ', h2, ↓reduceDIte, hc2]
  have hdiag0 : (if a = a₀ then Matrix.diagonal (fun k ↦ if ∃ i, e i = k then (0 : ℂ) else 1)
      else 0) (e i₁) (e i₂) = 0 := by
    by_cases ha : a = a₀
    · simp only [ha, ↓reduceIte, Matrix.diagonal_apply, h1, ite_self]
    · simp [ha]
  simp only [h1, h2, and_self, ↓reduceDIte, hc1, hc2, hdiag0, add_zero, hψ2]

private def hammingEmbedUnit (N : ℕ) : Fin (N + 1) ↪ (Fin N → Bool) × Unit :=
  ⟨fun j ↦ (hammingEmbed N j, ()), fun _ _ h ↦ (hammingEmbed N).injective (Prod.mk.inj h).1⟩

private def prodHammingEmbedUnit (N₁ N₂ : ℕ) :
    Fin (N₁ + 1) × Fin (N₂ + 1) ↪ (Fin (N₁ + N₂) → Bool) × Unit :=
  ⟨fun p ↦ (prodHammingEmbed N₁ N₂ p, ()),
   fun _ _ h ↦ (prodHammingEmbed N₁ N₂).injective (Prod.mk.inj h).1⟩

/-- Section 2.2 (backward reduction): any normalized `(N + 1)`-dimensional vector `β` and POVM
`M` on `Fin (N + 1)` lift to a genuine `NonAdaptiveAlgorithm F N Unit` using `U_φ^{⊗ N}` with
identical outcome probabilities. -/
noncomputable def NonAdaptiveAlgorithm.ofReduced {F : Finset ℝ} {N : ℕ}
    (β : EuclideanSpace ℂ (Fin (N + 1))) (hβ : ‖β‖ = 1)
    (M : POVM F (Fin (N + 1))) (f₀ : F) : NonAdaptiveAlgorithm F N Unit :=
  let e := hammingEmbedUnit N
  { initState := WithLp.toLp 2 fun k ↦ if h : ∃ j, e j = k then β.ofLp h.choose else 0
    norm_initState := by
      have hsq : ‖(WithLp.toLp 2 fun k : (Fin N → Bool) × Unit ↦
          if h : ∃ j, e j = k then β.ofLp h.choose else 0 :
          EuclideanSpace ℂ ((Fin N → Bool) × Unit))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
          have hterm : ∀ j : Fin (N + 1),
              ‖(if h : ∃ i, e i = e j then β.ofLp h.choose else 0)‖ ^ 2 = ‖β.ofLp j‖ ^ 2 := by
            intro j
            have h1 : ∃ i, e i = e j := ⟨j, rfl⟩
            have hc : h1.choose = j := e.injective h1.choose_spec
            simp only [h1, ↓reduceDIte, hc]
          simp_rw [hterm]
          rw [← EuclideanSpace.norm_sq_eq, hβ, one_pow]
        · intro k _ hk
          have hnot : ¬ (∃ j, e j = k) := by
            rintro ⟨j, rfl⟩; exact hk (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          simp [hnot]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun k : (Fin N → Bool) × Unit ↦
        if h : ∃ j, e j = k then β.ofLp h.choose else 0 :
        EuclideanSpace ℂ ((Fin N → Bool) × Unit))]
    measurement := pushforwardPOVM e M f₀ }

/-- Outcome probabilities of `NonAdaptiveAlgorithm.ofReduced` match the reduced model exactly. -/
theorem NonAdaptiveAlgorithm.ofReduced_outcomeProb {F : Finset ℝ} {N : ℕ}
    (β : EuclideanSpace ℂ (Fin (N + 1))) (hβ : ‖β‖ = 1)
    (M : POVM F (Fin (N + 1))) (f₀ : F) (φ : ℝ) (f : F) :
    (NonAdaptiveAlgorithm.ofReduced β hβ M f₀).outcomeProb φ f =
      M.prob (reducedPhaseState N β φ) f := by
  let e := hammingEmbedUnit N
  have hfinal : (NonAdaptiveAlgorithm.ofReduced β hβ M f₀).finalState φ =
      WithLp.toLp 2 fun k ↦
        if h : ∃ j, e j = k then (reducedPhaseState N β φ).ofLp h.choose else 0 := by
    ext ⟨x, u⟩
    rw [(NonAdaptiveAlgorithm.ofReduced β hβ M f₀).finalState_apply φ (x, u)]
    simp only [NonAdaptiveAlgorithm.ofReduced, WithLp.ofLp_toLp, reducedPhaseState_apply]
    change phaseExp ((hammingWeight x : ℝ) * φ) *
        (if h : ∃ j, e j = (x, u) then β.ofLp h.choose else 0) =
      if h : ∃ j, e j = (x, u) then β.ofLp h.choose * phaseExp ((h.choose.1 : ℝ) * φ) else 0
    by_cases h : ∃ j : Fin (N + 1), e j = (x, u)
    · simp only [h, ↓reduceDIte]
      have hx : hammingEmbed N h.choose = x := (Prod.mk.inj h.choose_spec).1
      have hwt : hammingWeight x = h.choose.1 :=
        (congr_arg hammingWeight hx).symm.trans (hammingWeight_hammingEmbed N h.choose)
      rw [hwt, mul_comm]
    · simp only [h, ↓reduceDIte, mul_zero]
  rw [NonAdaptiveAlgorithm.outcomeProb_eq, hfinal]
  simpa [NonAdaptiveAlgorithm.ofReduced, e] using
    pushforwardPOVM_prob_embed e M f₀ (reducedPhaseState N β φ) f

/-- Lift a two-register reduced non-adaptive protocol (`N₁` parallel queries on register 1, `N₂`
on register 2) to a genuine `NonAdaptiveAlgorithm F (N₁ + N₂) Unit`. -/
noncomputable def NonAdaptiveAlgorithm.ofProductReduced {F : Finset ℝ} {N₁ N₂ : ℕ}
    (β₁ : EuclideanSpace ℂ (Fin (N₁ + 1))) (hβ₁ : ‖β₁‖ = 1)
    (β₂ : EuclideanSpace ℂ (Fin (N₂ + 1))) (hβ₂ : ‖β₂‖ = 1)
    (M : POVM F (Fin (N₁ + 1) × Fin (N₂ + 1))) (f₀ : F) :
    NonAdaptiveAlgorithm F (N₁ + N₂) Unit :=
  let e := prodHammingEmbedUnit N₁ N₂
  let β := prodState β₁ β₂
  { initState := WithLp.toLp 2 fun k ↦ if h : ∃ p, e p = k then β.ofLp h.choose else 0
    norm_initState := by
      have hβ : ‖β‖ = 1 := by simp [β, norm_prodState, hβ₁, hβ₂]
      have hsq : ‖(WithLp.toLp 2 fun k : (Fin (N₁ + N₂) → Bool) × Unit ↦
          if h : ∃ p, e p = k then β.ofLp h.choose else 0 :
          EuclideanSpace ℂ ((Fin (N₁ + N₂) → Bool) × Unit))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
          have hterm : ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1),
              ‖(if h : ∃ q, e q = e p then β.ofLp h.choose else 0)‖ ^ 2 = ‖β.ofLp p‖ ^ 2 := by
            intro p
            have h1 : ∃ q, e q = e p := ⟨p, rfl⟩
            have hc : h1.choose = p := e.injective h1.choose_spec
            simp only [h1, ↓reduceDIte, hc]
          simp_rw [hterm]
          rw [← EuclideanSpace.norm_sq_eq, hβ, one_pow]
        · intro k _ hk
          have hnot : ¬ (∃ p, e p = k) := by
            rintro ⟨p, rfl⟩; exact hk (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
          simp [hnot]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun k : (Fin (N₁ + N₂) → Bool) × Unit ↦
        if h : ∃ p, e p = k then β.ofLp h.choose else 0 :
        EuclideanSpace ℂ ((Fin (N₁ + N₂) → Bool) × Unit))]
    measurement := pushforwardPOVM e M f₀ }

/-- Outcome probabilities of `NonAdaptiveAlgorithm.ofProductReduced` equal `M.prob` on the
product of the two reduced phase states. -/
theorem NonAdaptiveAlgorithm.ofProductReduced_outcomeProb {F : Finset ℝ} {N₁ N₂ : ℕ}
    (β₁ : EuclideanSpace ℂ (Fin (N₁ + 1))) (hβ₁ : ‖β₁‖ = 1)
    (β₂ : EuclideanSpace ℂ (Fin (N₂ + 1))) (hβ₂ : ‖β₂‖ = 1)
    (M : POVM F (Fin (N₁ + 1) × Fin (N₂ + 1))) (f₀ : F) (φ : ℝ) (f : F) :
    (NonAdaptiveAlgorithm.ofProductReduced β₁ hβ₁ β₂ hβ₂ M f₀).outcomeProb φ f =
      M.prob (prodState (reducedPhaseState N₁ β₁ φ) (reducedPhaseState N₂ β₂ φ)) f := by
  let e := prodHammingEmbedUnit N₁ N₂
  have hfinal : (NonAdaptiveAlgorithm.ofProductReduced β₁ hβ₁ β₂ hβ₂ M f₀).finalState φ =
      WithLp.toLp 2 fun k ↦
        if h : ∃ p, e p = k then
          (prodState (reducedPhaseState N₁ β₁ φ) (reducedPhaseState N₂ β₂ φ)).ofLp h.choose
        else 0 := by
    ext ⟨x, u⟩
    rw [(NonAdaptiveAlgorithm.ofProductReduced β₁ hβ₁ β₂ hβ₂ M f₀).finalState_apply φ (x, u)]
    simp only [NonAdaptiveAlgorithm.ofProductReduced, WithLp.ofLp_toLp, prodState_apply,
      reducedPhaseState_apply]
    change phaseExp ((hammingWeight x : ℝ) * φ) *
        (if h : ∃ p, e p = (x, u) then β₁.ofLp h.choose.1 * β₂.ofLp h.choose.2 else 0) =
      if h : ∃ p, e p = (x, u) then
        β₁.ofLp h.choose.1 * phaseExp ((h.choose.1.1 : ℝ) * φ) *
          (β₂.ofLp h.choose.2 * phaseExp ((h.choose.2.1 : ℝ) * φ))
      else 0
    by_cases h : ∃ p : Fin (N₁ + 1) × Fin (N₂ + 1), e p = (x, u)
    · simp only [h, ↓reduceDIte]
      have hx : prodHammingEmbed N₁ N₂ h.choose = x := (Prod.mk.inj h.choose_spec).1
      have hwt : hammingWeight x = h.choose.1.1 + h.choose.2.1 :=
        (congr_arg hammingWeight hx).symm.trans
          (hammingWeight_prodHammingEmbed N₁ N₂ h.choose.1 h.choose.2)
      rw [hwt]
      have hphase : phaseExp (((h.choose.1.1 + h.choose.2.1 : ℕ) : ℝ) * φ) =
          phaseExp ((h.choose.1.1 : ℝ) * φ) * phaseExp ((h.choose.2.1 : ℝ) * φ) := by
        rw [← phaseExp_add]
        congr 1
        push_cast
        ring
      rw [hphase]
      ring
    · simp only [h, ↓reduceDIte, mul_zero]
  rw [NonAdaptiveAlgorithm.outcomeProb_eq, hfinal]
  simpa [NonAdaptiveAlgorithm.ofProductReduced, e] using
    pushforwardPOVM_prob_embed e M f₀
      (prodState (reducedPhaseState N₁ β₁ φ) (reducedPhaseState N₂ β₂ φ)) f

end ReducedEquivalence

section OrthonormalPOVM

/-- Projective POVM associated with an orthonormal family `u : A → EuclideanSpace ℂ ι`, with
outcome `some a` projecting onto `|u a⟩⟨u a|` and `none` projecting onto the orthogonal
complement `I - ∑_a |u a⟩⟨u a|`. -/
noncomputable def povmOfOrthonormal {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (u : A → EuclideanSpace ℂ ι) (hu : Orthonormal ℂ u) :
    POVM (Option A) ι :=
  let P : Matrix ι ι ℂ := ∑ a : A, pureState (u a)
  have hP_herm : P.IsHermitian := by
    change (∑ a : A, pureState (u a)).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ ↦ (posSemidef_pureState (u a)).isHermitian.eq
  have hmul_pure : ∀ a b : A,
      pureState (u a) * pureState (u b) = if a = b then pureState (u a) else 0 := by
    intro a b
    ext i j
    simp only [Matrix.mul_apply, pureState_apply]
    have hsum : ∑ k : ι, (u a).ofLp i * star ((u a).ofLp k) *
        ((u b).ofLp k * star ((u b).ofLp j)) =
        (u a).ofLp i * star ((u b).ofLp j) * inner ℂ (u a) (u b) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [RCLike.inner_apply, Complex.star_def]
      ring
    rw [hsum, orthonormal_iff_ite.mp hu a b]
    by_cases hab : a = b
    · subst hab; simp [pureState_apply]
    · simp [hab]
  have hP_idem : P * P = P := by
    change (∑ a : A, pureState (u a)) * (∑ b : A, pureState (u b)) = ∑ a : A, pureState (u a)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [hmul_pure]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  { effect := fun o ↦ match o with
      | some a => pureState (u a)
      | none => 1 - P
    posSemidef := fun o ↦ by
      cases o with
      | some a => exact posSemidef_pureState (u a)
      | none =>
        have hH : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP_herm
        have hidem : (1 - P) * (1 - P) = 1 - P := by
          rw [mul_sub, sub_mul, sub_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP_idem]
          abel
        have hfact : 1 - P = (1 - P)ᴴ * (1 - P) := by rw [hH.eq, hidem]
        rw [hfact]
        exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    sum_effect := by
      rw [Fintype.sum_option]
      simp [P] }

/-- Probability of outcome `some a` under `povmOfOrthonormal u hu` equals `|⟨u a | ψ⟩|²`. -/
theorem povmOfOrthonormal_prob_some {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (u : A → EuclideanSpace ℂ ι) (hu : Orthonormal ℂ u)
    (ψ : EuclideanSpace ℂ ι) (a : A) :
    (povmOfOrthonormal u hu).prob ψ (some a) = ‖inner ℂ (u a) ψ‖ ^ 2 := by
  simp only [POVM.prob, povmOfOrthonormal]
  have hquad : star ψ.ofLp ⬝ᵥ (pureState (u a) *ᵥ ψ.ofLp) =
      ((‖inner ℂ (u a) ψ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, pureState_apply]
    have hfactor :
        ∑ i : ι, star (ψ.ofLp i) *
            ∑ j : ι, (u a).ofLp i * star ((u a).ofLp j) * ψ.ofLp j =
        (∑ i : ι, star (ψ.ofLp i) * (u a).ofLp i) *
          (∑ j : ι, star ((u a).ofLp j) * ψ.ofLp j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor]
    have h1 : ∑ j : ι, star ((u a).ofLp j) * ψ.ofLp j = inner ℂ (u a) ψ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    have h2 : ∑ i : ι, star (ψ.ofLp i) * (u a).ofLp i = (starRingEnd ℂ) (inner ℂ (u a) ψ) := by
      rw [← h1, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [h1, h2, Complex.conj_mul']
    push_cast
    rfl
  rw [hquad, Complex.ofReal_re]

end OrthonormalPOVM

section ExponentialPhaseSumBound

/-- Elementary quadratic cosine bound `1 - x² / 2 ≤ cos x` for all `x : ℝ`. -/
theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    calc
      Real.sin (x / 2) ^ 2 = |Real.sin (x / 2)| ^ 2 := (sq_abs _).symm
      _ ≤ |x / 2| ^ 2 := by nlinarith [abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
      _ = (x / 2) ^ 2 := sq_abs _
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul' (x / 2)
    have hsc := Real.cos_sq_add_sin_sq (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    linarith
  linarith

/-- Lower bound on the squared modulus of an average of `M` geometric phases:
`1 - (2π M α)² ≤ ‖(1 / M) ∑_{m=0}^{M-1} e^{2π i m α}‖²` for all `M > 0` and `α : ℝ`. -/
theorem avg_phaseExp_norm_sq_ge {M : ℕ} (hM : 0 < M) (α : ℝ) :
    1 - (2 * Real.pi * (M : ℝ) * α) ^ 2 ≤
      ‖((M : ℂ)⁻¹) * ∑ m : Fin M, phaseExp ((m.1 : ℝ) * α)‖ ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let z : ℂ := ((M : ℂ)⁻¹) * ∑ m : Fin M, phaseExp ((m.1 : ℝ) * α)
  have hre : z.re = (M : ℝ)⁻¹ * ∑ m : Fin M, Real.cos (2 * Real.pi * ((m.1 : ℝ) * α)) := by
    simp only [z, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, phaseExp_re]
  have hcos_lb : ∀ m : Fin M,
      1 - (2 * Real.pi * (M : ℝ) * α) ^ 2 / 2 ≤ Real.cos (2 * Real.pi * ((m.1 : ℝ) * α)) := by
    intro m
    have h1 := one_sub_sq_div_two_le_cos (2 * Real.pi * ((m.1 : ℝ) * α))
    have hm_le : (m.1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt m.2)
    have hsq_le : (2 * Real.pi * ((m.1 : ℝ) * α)) ^ 2 ≤ (2 * Real.pi * (M : ℝ) * α) ^ 2 := by
      have h2 : (2 * Real.pi * ((m.1 : ℝ) * α)) ^ 2 = (2 * Real.pi * α) ^ 2 * (m.1 : ℝ) ^ 2 := by
        ring
      have h3 : (2 * Real.pi * (M : ℝ) * α) ^ 2 = (2 * Real.pi * α) ^ 2 * (M : ℝ) ^ 2 := by ring
      rw [h2, h3]
      gcongr
    linarith
  have hre_lb : 1 - (2 * Real.pi * (M : ℝ) * α) ^ 2 / 2 ≤ z.re := by
    rw [hre]
    have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hcos_lb m
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hMpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul] at hmul
  have hnorm_ge : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  set δ := (2 * Real.pi * (M : ℝ) * α) ^ 2 / 2
  have hδ : 0 ≤ δ := by positivity
  by_cases h1 : 1 - δ ≤ 0
  · have : 1 - 2 * δ ≤ 0 := by linarith
    have h2 : (2 * Real.pi * (M : ℝ) * α) ^ 2 = 2 * δ := by dsimp [δ]; ring
    rw [h2]
    linarith [sq_nonneg ‖z‖]
  · push Not at h1
    have hsq : (1 - δ) ^ 2 ≤ z.re ^ 2 := by nlinarith
    have h2 : (2 * Real.pi * (M : ℝ) * α) ^ 2 = 2 * δ := by dsimp [δ]; ring
    rw [h2]
    nlinarith [sq_nonneg δ]

/-- Upper bound `‖phaseExp θ - 1‖ ≤ 2π |θ|` for all `θ : ℝ`. -/
theorem norm_phaseExp_sub_one_le (θ : ℝ) : ‖phaseExp θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have hsq : ‖phaseExp θ - 1‖ ^ 2 ≤ (2 * Real.pi * |θ|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (phaseExp θ - 1).re = Real.cos (2 * Real.pi * θ) - 1 := by simp
    have him : (phaseExp θ - 1).im = Real.sin (2 * Real.pi * θ) := by simp
    rw [hre, him]
    have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
    have hcos := one_sub_sq_div_two_le_cos (2 * Real.pi * θ)
    have habs : (2 * Real.pi * |θ|) ^ 2 = (2 * Real.pi * θ) ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    rw [habs]
    nlinarith
  have hrhs : 0 ≤ 2 * Real.pi * |θ| := by positivity
  nlinarith [norm_nonneg (phaseExp θ - 1)]

end ExponentialPhaseSumBound


/-- Product measurement probability on a product state factorizes as the product of marginal
probabilities. -/
theorem kronecker_prob_prodState {A B ι κ : Type*} [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M₁ : POVM A ι) (M₂ : POVM B κ) (ψ₁ : EuclideanSpace ℂ ι) (ψ₂ : EuclideanSpace ℂ κ)
    (a : A) (b : B) :
    (M₁.kronecker M₂).prob (prodState ψ₁ ψ₂) (a, b) = M₁.prob ψ₁ a * M₂.prob ψ₂ b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, POVM.ofReal_prob, POVM.ofReal_prob, POVM.ofReal_prob]
  simp only [POVM.kronecker, kronecker_mulVec_prodState, dotProduct, Pi.star_apply,
    prodState_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul']
  ring

end Papers.arxiv_2511_05372
