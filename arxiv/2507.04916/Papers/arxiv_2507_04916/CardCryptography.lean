module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Koji Nuida, "Cyclic
   Equalizability of Words and Its Application to Card-Based Cryptography", arXiv:2507.04916
   (v1), https://arxiv.org/abs/2507.04916v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2507_04916.BinaryEqualization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Card-Based Cryptography Applications: Information Erasure and Single-Cut Full-Open Protocols

This module formalizes Section 1.2 and Section 5 of Kazumasa Shinagawa and Koji Nuida,
*Cyclic Equalizability of Words and Its Application to Card-Based Cryptography*
(`arXiv:2507.04916v1`), modeling random cuts via `PMF` and discrete probability measures on
words, proving the equivalence between information erasure and cyclic equalizability, and
establishing the card-number lower bound for single-cut full-open protocols.

## Main declarations

- `Papers.arxiv_2507_04916.randomCutDist`,
  `Papers.arxiv_2507_04916.randomCutMeasure`,
  `Papers.arxiv_2507_04916.randomCutDist_eq_iff`,
  `Papers.arxiv_2507_04916.randomCutMeasure_eq_iff`:
  uniform random cut distribution and probability measure on nonempty finite words, and equality
  iff cyclic equality.
- `Papers.arxiv_2507_04916.arrangeInsertion`,
  `Papers.arxiv_2507_04916.IsInformationErasure`,
  `Papers.arxiv_2507_04916.exists_isInformationErasure_iff_isCyclicallyEqualizable`,
  `Papers.arxiv_2507_04916.exists_isInformationErasure_range_iff_cyclicallyEqualizable`,
  `Papers.arxiv_2507_04916.exists_isInformationErasure_pair_iff`:
  Section 5.1 information erasure schemes, general equivalence with cyclic equalizability, the
  `k`-tuple bridge, and the Hamming-weight criterion for binary pairs.
- `Papers.arxiv_2507_04916.commitVec`,
  `Papers.arxiv_2507_04916.SingleCutFullOpenProtocol`,
  `Papers.arxiv_2507_04916.numInputsWithOutput`,
  `Papers.arxiv_2507_04916.numInputsWithOutput_add`,
  `Papers.arxiv_2507_04916.cyclic_num_le_length`,
  `Papers.arxiv_2507_04916.SingleCutFullOpenProtocol.max_numInputsWithOutput_le_numCards`:
  Section 5.2 commitment encoding, single-cut full-open protocols, fiber sizes `N_b(f)`, the
  cyclic-orbit cardinality lemma, and the `max(N_0(f), N_1(f))` card-number lower bound.

## Source correspondence

Formalizes Sections 1.2 and 5 of `arXiv:2507.04916v1`:
- Section 1.2 (random cuts): `randomCutDist`, `randomCutMeasure`, `randomCutDist_eq_iff`,
  `randomCutMeasure_eq_iff`.
- Section 5.1 (information erasure): `arrangeInsertion`, `IsInformationErasure`,
  `exists_isInformationErasure_iff_isCyclicallyEqualizable`,
  `exists_isInformationErasure_range_iff_cyclicallyEqualizable`,
  `exists_isInformationErasure_pair_iff`.
- Section 5.2 (, Theorem 5.2): `commitVec`,
  `SingleCutFullOpenProtocol`, `numInputsWithOutput`, `numInputsWithOutput_add`,
  `cyclic_num_le_length`, `SingleCutFullOpenProtocol.max_numInputsWithOutput_le_numCards`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_04916

open List ENNReal

/-! ### Random cuts as discrete probability measures on words -/

section RandomCut

/-- Probability mass function of applying a uniformly random cyclic cut to a nonempty word
`w : List α`. -/
noncomputable def randomCutDist {α : Type*} (w : List α) (hw : 0 < w.length) :
    PMF (List α) :=
  (PMF.ofFintype (fun _ : Fin w.length ↦ (w.length : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hw.ne')
      (ENNReal.natCast_ne_top w.length))).map (fun r ↦ w.rotate r.1)

/-- Defining equation for `randomCutDist`. -/
lemma randomCutDist_def {α : Type*} (w : List α) (hw : 0 < w.length) :
    randomCutDist w hw =
      (PMF.ofFintype (fun _ : Fin w.length ↦ (w.length : ℝ≥0∞)⁻¹) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hw.ne')
          (ENNReal.natCast_ne_top w.length))).map (fun r ↦ w.rotate r.1) := rfl

/-- Evaluation formula for `randomCutDist`. -/
@[simp, grind =]
lemma randomCutDist_apply {α : Type*} [DecidableEq α] (w : List α) (hw : 0 < w.length)
    (y : List α) :
    randomCutDist w hw y =
      ∑ r : Fin w.length, if y = w.rotate r.1 then (w.length : ℝ≥0∞)⁻¹ else 0 := by
  classical
  simp only [randomCutDist, PMF.map_apply, PMF.ofFintype_apply, tsum_fintype]
  congr 1; ext r; split_ifs <;> rfl

/-- Discrete probability measure induced by a uniformly random cyclic cut on a nonempty word
`w : List α`. -/
noncomputable def randomCutMeasure {α : Type*} (w : List α) (hw : 0 < w.length) :
    @MeasureTheory.Measure (List α) ⊤ :=
  @PMF.toMeasure (List α) ⊤ (randomCutDist w hw)

/-- Defining equation for `randomCutMeasure`. -/
lemma randomCutMeasure_def {α : Type*} (w : List α) (hw : 0 < w.length) :
    randomCutMeasure w hw = @PMF.toMeasure (List α) ⊤ (randomCutDist w hw) := rfl

/-- Singleton probability evaluation of `randomCutMeasure`. -/
@[simp, grind =]
lemma randomCutMeasure_singleton {α : Type*} (w : List α) (hw : 0 < w.length) (y : List α) :
    randomCutMeasure w hw {y} = randomCutDist w hw y :=
  @PMF.toMeasure_apply_singleton (List α) ⊤ (randomCutDist w hw) y trivial

/-- Two nonempty words produce identical random-cut distributions iff they are cyclically equal. -/
theorem randomCutDist_eq_iff {α : Type*} {w₁ w₂ : List α} (hw₁ : 0 < w₁.length)
    (hw₂ : 0 < w₂.length) :
    randomCutDist w₁ hw₁ = randomCutDist w₂ hw₂ ↔ w₁ ~r w₂ := by
  classical
  let dec := Classical.decEq α
  constructor
  · intro h
    have hpos2 : (0 : ℝ≥0∞) < randomCutDist w₂ hw₂ w₂ := by
      rw [randomCutDist_apply]
      have hterm : (w₂.length : ℝ≥0∞)⁻¹ ≤
          ∑ r : Fin w₂.length, if w₂ = w₂.rotate r.1 then (w₂.length : ℝ≥0∞)⁻¹ else 0 := by
        have hmem : (⟨0, hw₂⟩ : Fin w₂.length) ∈ (Finset.univ : Finset (Fin w₂.length)) :=
          Finset.mem_univ _
        have hle := Finset.single_le_sum (f := fun r : Fin w₂.length ↦
          if w₂ = w₂.rotate r.1 then (w₂.length : ℝ≥0∞)⁻¹ else 0)
          (fun _ _ ↦ bot_le) hmem
        simpa using hle
      have hinv : (0 : ℝ≥0∞) < (w₂.length : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top w₂.length)
      exact lt_of_lt_of_le hinv hterm
    rw [← h, randomCutDist_apply] at hpos2
    by_contra hnot
    have hzero : (∑ r : Fin w₁.length,
        if w₂ = w₁.rotate r.1 then (w₁.length : ℝ≥0∞)⁻¹ else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : w₂ ≠ w₁.rotate r.1 := fun heq ↦ hnot ⟨r.1, heq.symm⟩
      simp [hne]
    rw [hzero] at hpos2
    exact lt_irrefl 0 hpos2
  · rintro ⟨k, rfl⟩
    refine PMF.ext fun y ↦ ?_
    rw [randomCutDist_apply, randomCutDist_apply]
    have hlen : (w₁.rotate k).length = w₁.length := List.length_rotate w₁ k
    let e : Fin (w₁.rotate k).length ≃ Fin w₁.length :=
      { toFun := fun r ↦ ⟨(k + r.1) % w₁.length, Nat.mod_lt _ hw₁⟩
        invFun := fun s ↦
          ⟨(s.1 + (w₁.length - k % w₁.length)) % w₁.length, by
            rw [hlen]; exact Nat.mod_lt _ hw₁⟩
        left_inv := fun r ↦ by
          have hr : r.1 < w₁.length := hlen ▸ r.2
          have hk : k % w₁.length < w₁.length := Nat.mod_lt k hw₁
          ext
          dsimp
          have h1 : (k + r.1) % w₁.length + (w₁.length - k % w₁.length) ≡
              (k + r.1) + (w₁.length - k % w₁.length) [MOD w₁.length] :=
            (Nat.mod_modEq (k + r.1) w₁.length).add_right _
          have h2 : (k + r.1) + (w₁.length - k % w₁.length) ≡
              (k % w₁.length + r.1) + (w₁.length - k % w₁.length) [MOD w₁.length] :=
            ((Nat.mod_modEq k w₁.length).symm.add_right r.1).add_right _
          have h3 : (k % w₁.length + r.1) + (w₁.length - k % w₁.length) = r.1 + w₁.length := by
            omega
          have heq := h1.trans h2
          rw [h3, Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hr] at heq
          exact heq
        right_inv := fun s ↦ by
          have hs : s.1 < w₁.length := s.2
          have hk : k % w₁.length < w₁.length := Nat.mod_lt k hw₁
          ext
          dsimp
          have h1 : k + (s.1 + (w₁.length - k % w₁.length)) % w₁.length ≡
              k + (s.1 + (w₁.length - k % w₁.length)) [MOD w₁.length] :=
            (Nat.mod_modEq (s.1 + (w₁.length - k % w₁.length)) w₁.length).add_left k
          have h2 : k + (s.1 + (w₁.length - k % w₁.length)) ≡
              k % w₁.length + (s.1 + (w₁.length - k % w₁.length)) [MOD w₁.length] :=
            (Nat.mod_modEq k w₁.length).symm.add_right _
          have h3 : k % w₁.length + (s.1 + (w₁.length - k % w₁.length)) = s.1 + w₁.length := by
            omega
          have heq := h1.trans h2
          rw [h3, Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hs] at heq
          exact heq }
    symm
    refine Fintype.sum_equiv e _ _ fun r ↦ ?_
    have hrot_eq : (w₁.rotate k).rotate r.1 = w₁.rotate (e r).1 := by
      rw [List.rotate_rotate]
      exact (List.rotate_mod w₁ (k + r.1)).symm
    rw [hrot_eq]
    simp [hlen]

/-- Two nonempty words produce identical random-cut measures iff they are cyclically equal. -/
theorem randomCutMeasure_eq_iff {α : Type*} {w₁ w₂ : List α} (hw₁ : 0 < w₁.length)
    (hw₂ : 0 < w₂.length) :
    randomCutMeasure w₁ hw₁ = randomCutMeasure w₂ hw₂ ↔ w₁ ~r w₂ := by
  constructor
  · intro h
    have hdist : randomCutDist w₁ hw₁ = randomCutDist w₂ hw₂ := by
      refine PMF.ext fun y ↦ ?_
      rw [← randomCutMeasure_singleton w₁ hw₁ y, ← randomCutMeasure_singleton w₂ hw₂ y, h]
    exact (randomCutDist_eq_iff hw₁ hw₂).mp hdist
  · intro hrot
    have hdist := (randomCutDist_eq_iff hw₁ hw₂).mpr hrot
    simp only [randomCutMeasure, hdist]

end RandomCut

/-! ### Section 5.1: Information erasure -/

section InformationErasure

/-- Arrange additional card lists `u : Fin n → List α` after the input cards `x : Fin n → α`:
`[x 0] ++ u 0 ++ [x 1] ++ u 1 ++ ... ++ [x (n - 1)] ++ u (n - 1)`. -/
def arrangeInsertion {α : Type*} {n : ℕ} (u : Fin n → List α) (x : Fin n → α) : List α :=
  List.insertAtGaps (Fin.cons [] u) x

/-- Defining equation for `arrangeInsertion`. -/
lemma arrangeInsertion_def {α : Type*} {n : ℕ} (u : Fin n → List α) (x : Fin n → α) :
    arrangeInsertion u x = List.insertAtGaps (Fin.cons [] u) x := rfl

/-- Length of `arrangeInsertion u x`. -/
@[simp, grind =]
lemma length_arrangeInsertion {α : Type*} {n : ℕ} (u : Fin n → List α) (x : Fin n → α) :
    (arrangeInsertion u x).length = n + ∑ j : Fin n, (u j).length := by
  rw [arrangeInsertion_def, List.length_insertAtGaps, Fin.sum_univ_succ]
  simp

/-- Positivity of `(arrangeInsertion u x).length` whenever `0 < n`. -/
lemma length_arrangeInsertion_pos {α : Type*} {n : ℕ} (hn : 0 < n)
    (u : Fin n → List α) (x : Fin n → α) : 0 < (arrangeInsertion u x).length := by
  rw [length_arrangeInsertion]; omega

/-- An insertion scheme `u : Fin n → List α` performs information erasure for `S : Set (Fin n → α)`
if the random-cut probability measure of the arranged sequence is independent of `x ∈ S`. -/
def IsInformationErasure {α : Type*} {n : ℕ} (hn : 0 < n) (S : Set (Fin n → α))
    (u : Fin n → List α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    randomCutMeasure (arrangeInsertion u x) (length_arrangeInsertion_pos hn u x) =
      randomCutMeasure (arrangeInsertion u y) (length_arrangeInsertion_pos hn u y)

/-- Defining equation for `IsInformationErasure`. -/
lemma isInformationErasure_def {α : Type*} {n : ℕ} (hn : 0 < n) (S : Set (Fin n → α))
    (u : Fin n → List α) :
    IsInformationErasure hn S u =
      ∀ x ∈ S, ∀ y ∈ S,
        randomCutMeasure (arrangeInsertion u x) (length_arrangeInsertion_pos hn u x) =
          randomCutMeasure (arrangeInsertion u y) (length_arrangeInsertion_pos hn u y) := rfl

/-- Characterization of `IsInformationErasure` via cyclic equality of `arrangeInsertion u`. -/
@[simp, grind =]
theorem isInformationErasure_iff {α : Type*} {n : ℕ} (hn : 0 < n) (S : Set (Fin n → α))
    (u : Fin n → List α) :
    IsInformationErasure hn S u ↔
      ∀ x ∈ S, ∀ y ∈ S, arrangeInsertion u x ~r arrangeInsertion u y := by
  refine forall₄_congr fun x _ y _ ↦ ?_
  exact randomCutMeasure_eq_iff (length_arrangeInsertion_pos hn u x)
    (length_arrangeInsertion_pos hn u y)

/-- Information erasure for a nonempty-word subset `S : Set (Fin n → α)` (`0 < n`) is possible iff
the words in `S` are cyclically equalizable. -/
theorem exists_isInformationErasure_iff_isCyclicallyEqualizable {α : Type*} {n : ℕ}
    (hn : 0 < n) (S : Set (Fin n → α)) :
    (∃ u : Fin n → List α, IsInformationErasure hn S u) ↔
      List.IsCyclicallyEqualizable (Set.univ : Set α) (fun x : S ↦ List.ofFn x.1) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [List.isCyclicallyEqualizable_iff]
    refine ⟨fun x : S ↦ arrangeInsertion u x.1,
      List.isSimInsert_iff.mpr
        ⟨n, fun x ↦ x.1, Fin.cons [] u, fun _ _ _ ↦ Set.mem_univ _, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      List.isCyclicallyEqual_iff.mpr
        fun x y ↦ (isInformationErasure_iff hn S u).mp hu x.1 x.2 y.1 y.2⟩
  · intro hcyc
    by_cases hS : S.Nonempty
    · obtain ⟨n', v', u', hn', hu0, _, hw, hcyc'⟩ :=
        (List.isCyclicallyEqualizable_iff_head_nil
          ⟨n, hn, fun x : S ↦ by simp⟩).mp hcyc
      rcases hS with ⟨x₀, hx₀⟩
      have hnn : n' = n := by
        have hlen := congrArg List.length (hw ⟨x₀, hx₀⟩)
        simpa using hlen.symm
      subst hnn
      have hv' : ∀ x : S, v' x = x.1 := fun x ↦ List.ofFn_injective (hw x).symm
      refine ⟨u' ∘ Fin.succ, (isInformationErasure_iff hn S _).mpr fun x hx y hy ↦ ?_⟩
      have hcons : Fin.cons ([] : List α) (u' ∘ Fin.succ) = u' := by
        funext j; cases j using Fin.cases with
        | zero => exact hu0.symm
        | succ _ => rfl
      rw [arrangeInsertion_def, arrangeInsertion_def, hcons]
      have hx' : x = v' ⟨x, hx⟩ := (hv' ⟨x, hx⟩).symm
      have hy' : y = v' ⟨y, hy⟩ := (hv' ⟨y, hy⟩).symm
      conv_lhs => rw [hx']
      conv_rhs => rw [hy']
      exact (List.isCyclicallyEqual_iff.mp hcyc') ⟨x, hx⟩ ⟨y, hy⟩
    · refine ⟨fun _ ↦ [], (isInformationErasure_iff hn S _).mpr fun x hx ↦ ?_⟩
      exact absurd ⟨x, hx⟩ hS

/-- For a finite `k`-tuple of words `w : Fin k → Fin n → α` (`0 < n`), information erasure on
`Set.range w` is possible iff the `k` words `List.ofFn (w i)` are cyclically equalizable. -/
theorem exists_isInformationErasure_range_iff_cyclicallyEqualizable {α : Type*} {k n : ℕ}
    (hn : 0 < n) (w : Fin k → Fin n → α) :
    (∃ u : Fin n → List α, IsInformationErasure hn (Set.range w) u) ↔
      CyclicallyEqualizable (Set.univ : Set α) (fun i : Fin k ↦ List.ofFn (w i)) := by
  rw [exists_isInformationErasure_iff_isCyclicallyEqualizable hn (Set.range w),
    cyclicallyEqualizable_def]
  constructor
  · intro h
    rcases List.isCyclicallyEqualizable_iff.mp h with ⟨w', hsim, hcyc⟩
    let σ : Fin k → Set.range w := fun i ↦ ⟨w i, ⟨i, rfl⟩⟩
    exact List.isCyclicallyEqualizable_iff.mpr
      ⟨w' ∘ σ, hsim.comp σ,
        List.isCyclicallyEqual_iff.mpr fun i j ↦ (List.isCyclicallyEqual_iff.mp hcyc) (σ i) (σ j)⟩
  · intro h
    rcases List.isCyclicallyEqualizable_iff.mp h with ⟨w', hsim, hcyc⟩
    let τ : Set.range w → Fin k := fun x ↦ Classical.choose x.2
    have hcomp : (fun i : Fin k ↦ List.ofFn (w i)) ∘ τ = fun x : Set.range w ↦ List.ofFn x.1 := by
      funext x
      exact congrArg List.ofFn (Classical.choose_spec x.2)
    have hsim' := hsim.comp τ
    rw [hcomp] at hsim'
    exact List.isCyclicallyEqualizable_iff.mpr
      ⟨w' ∘ τ, hsim',
        List.isCyclicallyEqual_iff.mpr fun x y ↦ (List.isCyclicallyEqual_iff.mp hcyc) (τ x) (τ y)⟩

/-- For two binary words `w₁, w₂` of positive equal length, information erasure on `{w₁, w₂}` is
possible iff `w₁` and `w₂` have equal Hamming weight. -/
theorem exists_isInformationErasure_pair_iff {n : ℕ} (hn : 0 < n) (w₁ w₂ : Fin n → Bool) :
    (∃ u : Fin n → List Bool, IsInformationErasure hn ({w₁, w₂} : Set (Fin n → Bool)) u) ↔
      hammingWeight (List.ofFn w₁) = hammingWeight (List.ofFn w₂) := by
  rw [exists_isInformationErasure_iff_isCyclicallyEqualizable hn ({w₁, w₂} : Set (Fin n → Bool)),
    ← two_binary_words_cyclicallyEqualizable_iff w₁ w₂, cyclicallyEqualizable_iff,
    List.isCyclicallyEqualizable_iff]
  constructor
  · rintro ⟨w', hsim', hcyc'⟩
    rw [List.isSimInsert_iff] at hsim'
    rcases hsim' with ⟨n', v', u', hu', hw', hw''⟩
    rw [List.isCyclicallyEqual_iff] at hcyc'
    refine ⟨![w' ⟨w₁, by simp⟩, w' ⟨w₂, by simp⟩],
      simDeltaInsert_iff.mpr
        ⟨n', ![v' ⟨w₁, by simp⟩, v' ⟨w₂, by simp⟩], u', hu', ?_, ?_⟩,
      List.isCyclicallyEqual_iff.mpr ?_⟩
    · intro i; fin_cases i <;> [exact hw' ⟨w₁, by simp⟩; exact hw' ⟨w₂, by simp⟩]
    · intro i; fin_cases i <;> [exact hw'' ⟨w₁, by simp⟩; exact hw'' ⟨w₂, by simp⟩]
    · intro i j; fin_cases i <;> fin_cases j <;> exact hcyc' _ _
  · rintro ⟨w', hsim', hcyc'⟩
    rw [simDeltaInsert_iff] at hsim'
    rcases hsim' with ⟨n', v', u', hu', hw', hw''⟩
    rw [List.isCyclicallyEqual_iff] at hcyc'
    refine ⟨fun x ↦ if x.1 = w₁ then w' 0 else w' 1,
      List.isSimInsert_iff.mpr
        ⟨n', fun x ↦ if x.1 = w₁ then v' 0 else v' 1, u', hu', ?_, ?_⟩,
      List.isCyclicallyEqual_iff.mpr ?_⟩
    · intro ⟨x, hx⟩
      dsimp only
      split_ifs with h12
      · rw [h12]; exact hw' 0
      · have hx2 : x = w₂ := by
          simpa using (Set.mem_insert_iff.mp hx).resolve_left h12
        rw [hx2]; exact hw' 1
    · intro ⟨x, hx⟩
      dsimp only
      split_ifs with h12
      · exact hw'' 0
      · exact hw'' 1
    · intro x y
      rcases x with ⟨x, hx⟩
      rcases y with ⟨y, hy⟩
      dsimp only
      split_ifs <;> exact hcyc' _ _

end InformationErasure

/-! ### Section 5.2: Single-cut full-open protocols and card-number lower bound -/

section SingleCutFullOpen

/-- If `k` distinct nonempty words are pairwise cyclically equal, then their common length is at
least `k`. -/
theorem cyclic_num_le_length {ι α : Type*} [Fintype ι] {w : ι → List α}
    (hinj : Function.Injective w) (hcyc : List.IsCyclicallyEqual w)
    (i₀ : ι) (hne : 0 < (w i₀).length) :
    Fintype.card ι ≤ (w i₀).length :=
  List.card_le_length_of_injective_isRotated hinj
    (fun i ↦ List.ne_nil_of_length_pos (by
      have hlen := (List.isCyclicallyEqual_iff.mp hcyc i i₀).perm.length_eq
      omega)) (List.isCyclicallyEqual_iff.mp hcyc) i₀

/-- Unconditional cyclic-orbit bound whenever at least two distinct cyclically equal words are
present. -/
theorem cyclic_num_le_length_of_two_le {ι α : Type*} [Fintype ι] {w : ι → List α}
    (hinj : Function.Injective w) (hcyc : List.IsCyclicallyEqual w)
    (i₀ : ι) (hcard : 2 ≤ Fintype.card ι) :
    Fintype.card ι ≤ (w i₀).length :=
  List.card_le_length_of_injective_isRotated_of_two_le hcard hinj
    (List.isCyclicallyEqual_iff.mp hcyc) i₀

/-- Standard `2n`-card commitment encoding `(x₀, ¬x₀, x₁, ¬x₁, ..., x_{n-1}, ¬x_{n-1})` of
`x : Fin n → Bool`. -/
def commitVec {n : ℕ} (x : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun j ↦ if j.1 % 2 = 0 then x ⟨j.1 / 2, by omega⟩ else !(x ⟨j.1 / 2, by omega⟩)

/-- Defining equation for `commitVec`. -/
lemma commitVec_def {n : ℕ} (x : Fin n → Bool) :
    commitVec x = fun j ↦
      if j.1 % 2 = 0 then x ⟨j.1 / 2, by omega⟩ else !(x ⟨j.1 / 2, by omega⟩) := rfl

/-- Evaluating `commitVec x` at an even index recovers `x i`. -/
@[simp, grind =]
lemma commitVec_even {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    commitVec x ⟨2 * i.1, by omega⟩ = x i := by
  simp [commitVec_def]

/-- Evaluating `commitVec x` at an odd index gives `!(x i)`. -/
@[simp, grind =]
lemma commitVec_odd {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    commitVec x ⟨2 * i.1 + 1, by omega⟩ = !(x i) := by
  have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
  simp [commitVec_def, show (2 * i.1 + 1) % 2 = 1 by omega, hdiv]

/-- The commitment encoding `x ↦ commitVec x` is injective. -/
theorem commitVec_injective {n : ℕ} : Function.Injective (commitVec (n := n)) := by
  intro x y h
  ext i
  have hi := congrFun h ⟨2 * i.1, by omega⟩
  simpa using hi

private lemma insertAtGaps_eq_head_append_nil {α : Type*} {m : ℕ} (u : Fin (m + 1) → List α)
    (w : Fin m → α) :
    List.insertAtGaps u w = u 0 ++ List.insertAtGaps (Fin.cons [] (u ∘ Fin.succ)) w := by
  rw [List.insertAtGaps_def, List.insertAtGaps_def, Fin.cons_zero, List.nil_append]
  rfl

private lemma insertAtGaps_cons_injective_right {α : Type*} :
    ∀ {m : ℕ} (u : Fin m → List α) {v₁ v₂ : Fin m → α},
      List.insertAtGaps (Fin.cons [] u) v₁ = List.insertAtGaps (Fin.cons [] u) v₂ → v₁ = v₂
  | 0, _, v₁, v₂, _ => Subsingleton.elim v₁ v₂
  | m + 1, u, v₁, v₂, h => by
    rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂,
      List.insertAtGaps_cons, List.insertAtGaps_cons, Fin.cons_zero,
      List.nil_append, List.nil_append, Fin.cons_comp_succ,
      insertAtGaps_eq_head_append_nil u (Fin.tail v₁),
      insertAtGaps_eq_head_append_nil u (Fin.tail v₂)] at h
    have hhd : v₁ 0 = v₂ 0 := (List.cons.inj h).1
    have htl : List.insertAtGaps (Fin.cons [] (u ∘ Fin.succ)) (Fin.tail v₁) =
        List.insertAtGaps (Fin.cons [] (u ∘ Fin.succ)) (Fin.tail v₂) :=
      List.append_cancel_left (List.cons.inj h).2
    have htail := insertAtGaps_cons_injective_right (u ∘ Fin.succ) htl
    rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hhd, htail]

/-- A single-cut full-open protocol for a Boolean function `f : (Fin n → Bool) → Bool`:
specified by a known permutation `perm` of the `2n` commitment cards, additional inserted
subwords `insertions`, and two non-cyclically-equal target words `targetZero` and `targetOne`
matching the resulting card sequence for outputs `0` and `1`. -/
@[ext]
structure SingleCutFullOpenProtocol {n : ℕ} (f : (Fin n → Bool) → Bool) where
  /-- Known card permutation applied to the `2n` commitment cards. -/
  perm : Equiv.Perm (Fin (2 * n))
  /-- Known binary card sequences inserted after each permuted card. -/
  insertions : Fin (2 * n) → List Bool
  /-- Representative cyclic pattern opened when `f x = false`. -/
  targetZero : List Bool
  /-- Representative cyclic pattern opened when `f x = true`. -/
  targetOne : List Bool
  /-- Output distinguishability: `targetZero` and `targetOne` are not cyclically equal. -/
  not_isRotated_targets : ¬ (targetZero ~r targetOne)
  /-- Protocol specification: on input `x`, the arranged card sequence is cyclically equal to
  `targetOne` when `f x = true` and `targetZero` when `f x = false`. -/
  output_spec : ∀ x : Fin n → Bool,
    List.insertAtGaps (Fin.cons [] insertions) (fun j ↦ commitVec x (perm j)) ~r
      (if f x then targetOne else targetZero)

namespace SingleCutFullOpenProtocol

/-- Arranged sequence of cards `s(x)` before the random cut of protocol `P` on input `x`. -/
def protocolWord {n : ℕ} {f : (Fin n → Bool) → Bool} (P : SingleCutFullOpenProtocol f)
    (x : Fin n → Bool) : List Bool :=
  List.insertAtGaps (Fin.cons [] P.insertions) (fun j ↦ commitVec x (P.perm j))

/-- Defining equation for `protocolWord`. -/
lemma protocolWord_def {n : ℕ} {f : (Fin n → Bool) → Bool} (P : SingleCutFullOpenProtocol f)
    (x : Fin n → Bool) :
    P.protocolWord x =
      List.insertAtGaps (Fin.cons [] P.insertions) (fun j ↦ commitVec x (P.perm j)) := rfl

/-- Total number of cards used by protocol `P`. -/
def numCards {n : ℕ} {f : (Fin n → Bool) → Bool} (P : SingleCutFullOpenProtocol f) : ℕ :=
  2 * n + ∑ j : Fin (2 * n), (P.insertions j).length

/-- Defining equation for `numCards`. -/
lemma numCards_def {n : ℕ} {f : (Fin n → Bool) → Bool} (P : SingleCutFullOpenProtocol f) :
    P.numCards = 2 * n + ∑ j : Fin (2 * n), (P.insertions j).length := rfl

/-- The length of `P.protocolWord x` equals `P.numCards` for every input `x`. -/
@[simp, grind =]
lemma length_protocolWord {n : ℕ} {f : (Fin n → Bool) → Bool} (P : SingleCutFullOpenProtocol f)
    (x : Fin n → Bool) : (P.protocolWord x).length = P.numCards := by
  rw [protocolWord_def, List.length_insertAtGaps, Fin.sum_univ_succ, numCards_def]
  simp

/-- Positivity of `(P.protocolWord x).length` whenever `0 < n`. -/
lemma length_protocolWord_pos {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    (P : SingleCutFullOpenProtocol f) (x : Fin n → Bool) : 0 < (P.protocolWord x).length := by
  rw [length_protocolWord, numCards_def]; omega

/-- Inputs with the same output bit produce identical random-cut distributions, whereas inputs with
distinct output bits produce distinct random-cut distributions. -/
theorem randomCutMeasure_eq_iff {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    (P : SingleCutFullOpenProtocol f) (x y : Fin n → Bool) :
    randomCutMeasure (P.protocolWord x) (P.length_protocolWord_pos hn x) =
      randomCutMeasure (P.protocolWord y) (P.length_protocolWord_pos hn y) ↔
        f x = f y := by
  rw [Papers.arxiv_2507_04916.randomCutMeasure_eq_iff]
  have hx := P.output_spec x
  have hy := P.output_spec y
  change P.protocolWord x ~r (if f x then P.targetOne else P.targetZero) at hx
  change P.protocolWord y ~r (if f y then P.targetOne else P.targetZero) at hy
  constructor
  · intro hxy
    have htar : (if f x then P.targetOne else P.targetZero) ~r
        (if f y then P.targetOne else P.targetZero) :=
      hx.symm.trans (hxy.trans hy)
    cases hfx : f x <;> cases hfy : f y <;> simp only [hfx, hfy, Bool.false_eq_true,
      ↓reduceIte] at htar
    · rfl
    · exact absurd htar P.not_isRotated_targets
    · exact absurd htar.symm P.not_isRotated_targets
    · rfl
  · intro hxy
    rw [hxy] at hx
    exact hx.trans hy.symm

end SingleCutFullOpenProtocol

/-- Number of Boolean inputs `x : Fin n → Bool` with `f x = b`, written `N_b(f)`. -/
def numInputsWithOutput {n : ℕ} (f : (Fin n → Bool) → Bool) (b : Bool) : ℕ :=
  Fintype.card { x : Fin n → Bool // f x = b }

/-- Defining equation for `numInputsWithOutput`. -/
lemma numInputsWithOutput_def {n : ℕ} (f : (Fin n → Bool) → Bool) (b : Bool) :
    numInputsWithOutput f b = Fintype.card { x : Fin n → Bool // f x = b } := rfl

/-- Partition identity `N₀(f) + N₁(f) = 2 ^ n` for every Boolean function
`f : (Fin n → Bool) → Bool`. -/
theorem numInputsWithOutput_add {n : ℕ} (f : (Fin n → Bool) → Bool) :
    numInputsWithOutput f false + numInputsWithOutput f true = 2 ^ n := by
  classical
  have hcard := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.sum_bool, add_comm] at hcard
  simpa [numInputsWithOutput_def] using hcard

namespace SingleCutFullOpenProtocol

/-- The map `x ↦ P.protocolWord x` is injective on `Fin n → Bool`. -/
theorem protocolWord_injective {n : ℕ} {f : (Fin n → Bool) → Bool}
    (P : SingleCutFullOpenProtocol f) : Function.Injective P.protocolWord := by
  intro x y hxy
  have hv := insertAtGaps_cons_injective_right P.insertions hxy
  have hcomm : commitVec x = commitVec y := by
    ext j
    have hvj := congrFun hv (P.perm.symm j)
    simpa using hvj
  exact commitVec_injective hcomm

/-- Lower bound on the number of cards in any single-cut full-open protocol for a Boolean function
`f : (Fin n → Bool) → Bool` (`0 < n`): at least `max (N₀(f)) (N₁(f))`. -/
theorem max_numInputsWithOutput_le_numCards {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    (P : SingleCutFullOpenProtocol f) :
    max (numInputsWithOutput f false) (numInputsWithOutput f true) ≤ P.numCards := by
  have hbound : ∀ b : Bool, numInputsWithOutput f b ≤ P.numCards := fun b ↦ by
    by_cases hne : Nonempty { x : Fin n → Bool // f x = b }
    · rcases hne with ⟨⟨x₀, hx₀⟩⟩
      have hlen : P.numCards = (P.protocolWord x₀).length := (P.length_protocolWord x₀).symm
      rw [hlen, numInputsWithOutput_def]
      refine cyclic_num_le_length (w := fun x : { x : Fin n → Bool // f x = b } ↦
          P.protocolWord x.1) ?_ ?_ ⟨x₀, hx₀⟩ (P.length_protocolWord_pos hn x₀)
      · intro a b hab; exact Subtype.ext (P.protocolWord_injective hab)
      · rw [List.isCyclicallyEqual_iff]
        intro a c
        have ha := P.output_spec a.1
        have hc := P.output_spec c.1
        rw [a.2] at ha
        rw [c.2] at hc
        exact ha.trans hc.symm
    · have h0 : numInputsWithOutput f b = 0 := by
        rw [numInputsWithOutput_def, Fintype.card_eq_zero_iff]
        exact ⟨fun x ↦ hne ⟨x⟩⟩
      omega
  exact max_le (hbound false) (hbound true)

end SingleCutFullOpenProtocol

end SingleCutFullOpen

end Papers.arxiv_2507_04916
