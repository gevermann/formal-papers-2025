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
import Papers.arxiv_2511_06171.Params
import CslibFrontier.Foundations.Combinatorics.LittlewoodOfford
import CslibFrontier.Probability.PMF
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
# Relative-Error Distance of the No-Distribution from Halfspaces

Formalization of Section 3.1 (`sections/Boolean-lower-bound.tex:161-396`) of `arXiv:2511.06171`.

## Main definitions

* `Papers.arxiv_2511_06171.IsGoodFourTuple`: good 4-tuples of points in `Sphere_r(0^n)`
  (`sections/Boolean-lower-bound.tex:171-197`).
* `Papers.arxiv_2511_06171.IsViolatingFourTuple`: violating 4-tuples for a Boolean function
  (`sections/Boolean-lower-bound.tex:201`).
* `Papers.arxiv_2511_06171.farEpsilon`: explicit relative-distance constant `1 / 6400`.

## Main results

* `Papers.arxiv_2511_06171.not_isViolatingFourTuple_of_isHalfspace`: no halfspace has a
  violating 4-tuple (`sections/Boolean-lower-bound.tex:201-211`).
* `Papers.arxiv_2511_06171.exists_disjoint_good_four_tuples`: Claim 4
  (`claim:Omega-1-disjoint-good-4-tuples`), constructing at least `C(n, r) / 16` pairwise
  disjoint good 4-tuples in `Sphere_r(0^n)` (`sections/Boolean-lower-bound.tex:228-231,381-396`).
* `Papers.arxiv_2511_06171.prob_good_four_tuple_violating`: Claim 3
  (`claim:prob-no-function-makes-4-tuple-violating`), showing each good 4-tuple is violating
  with probability at least `0.124` (`sections/Boolean-lower-bound.tex:222-227,265-303`).
* `Papers.arxiv_2511_06171.prob_noDist_far_from_halfspace`: Lemma 2 (`claim:no-LTF`),
  showing `Pr_{g ~ D_no}[reldist(g, LTF) ≥ 1 / 6400] ≥ 0.12` for sufficiently large `n`
  (`sections/Boolean-lower-bound.tex:161-165,233-260`).
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators ENNReal Topology

/-- Explicit relative-distance constant `ε₀ = 1 / 6400` achieved by Lemma 2 (`claim:no-LTF`). -/
noncomputable def farEpsilon : ℝ := 1 / 6400

theorem farEpsilon_pos : 0 < farEpsilon := by
  unfold farEpsilon; norm_num

/-! ### Good and Violating 4-Tuples (`sections/Boolean-lower-bound.tex:171-211`) -/

/-- A 4-tuple `w : Fin 4 → BitString n` is a *good 4-tuple* in `Sphere_r(0^n)` if there exist
four pairwise disjoint subsets `J₁, J₂, J₃, J₄ ⊆ Fin n` of size `r / 2` such that `w 0` is
supported on `J₁ ∪ J₃`, `w 1` on `J₁ ∪ J₄`, `w 2` on `J₂ ∪ J₃`, and `w 3` on `J₂ ∪ J₄`
(`sections/Boolean-lower-bound.tex:171-197`). -/
def IsGoodFourTuple {n : ℕ} (r : ℕ) (w : Fin 4 → BitString n) : Prop :=
  ∃ J₁ J₂ J₃ J₄ : Finset (Fin n),
    J₁.card = r / 2 ∧ J₂.card = r / 2 ∧ J₃.card = r / 2 ∧ J₄.card = r / 2 ∧
    Disjoint J₁ J₂ ∧ Disjoint J₁ J₃ ∧ Disjoint J₁ J₄ ∧
    Disjoint J₂ J₃ ∧ Disjoint J₂ J₄ ∧ Disjoint J₃ J₄ ∧
    (∀ j, w 0 j = decide (j ∈ J₁ ∪ J₃)) ∧
    (∀ j, w 1 j = decide (j ∈ J₁ ∪ J₄)) ∧
    (∀ j, w 2 j = decide (j ∈ J₂ ∪ J₃)) ∧
    (∀ j, w 3 j = decide (j ∈ J₂ ∪ J₄))

/-- Two 4-tuples are disjoint if they share no strings (`sections/Boolean-lower-bound.tex:198`). -/
def AreDisjointFourTuples {n : ℕ} (w w' : Fin 4 → BitString n) : Prop :=
  Disjoint (univ.image w) (univ.image w')

/-- A 4-tuple `w` is *violating* for `h` if it is good and `h(w 0) = h(w 3) ≠ h(w 1) = h(w 2)`
(`sections/Boolean-lower-bound.tex:201`). -/
def IsViolatingFourTuple {n : ℕ} (r : ℕ) (h : BitString n → Bool)
    (w : Fin 4 → BitString n) : Prop :=
  IsGoodFourTuple r w ∧ h (w 0) = h (w 3) ∧ h (w 1) = h (w 2) ∧ h (w 0) ≠ h (w 1)

theorem isGoodFourTuple_iff {n r : ℕ} {w : Fin 4 → BitString n} :
    IsGoodFourTuple r w ↔
      ∃ J₁ J₂ J₃ J₄ : Finset (Fin n),
        J₁.card = r / 2 ∧ J₂.card = r / 2 ∧ J₃.card = r / 2 ∧ J₄.card = r / 2 ∧
        Disjoint J₁ J₂ ∧ Disjoint J₁ J₃ ∧ Disjoint J₁ J₄ ∧
        Disjoint J₂ J₃ ∧ Disjoint J₂ J₄ ∧ Disjoint J₃ J₄ ∧
        (∀ j, w 0 j = decide (j ∈ J₁ ∪ J₃)) ∧
        (∀ j, w 1 j = decide (j ∈ J₁ ∪ J₄)) ∧
        (∀ j, w 2 j = decide (j ∈ J₂ ∪ J₃)) ∧
        (∀ j, w 3 j = decide (j ∈ J₂ ∪ J₄)) := by
  rfl

theorem isViolatingFourTuple_iff {n r : ℕ} {h : BitString n → Bool}
    {w : Fin 4 → BitString n} :
    IsViolatingFourTuple r h w ↔
      IsGoodFourTuple r w ∧ h (w 0) = h (w 3) ∧ h (w 1) = h (w 2) ∧ h (w 0) ≠ h (w 1) := by
  rfl

/-- Every coordinate sum satisfies `w 0 + w 3 = w 1 + w 2` for a good 4-tuple. -/
theorem goodFourTuple_coord_sum {n r : ℕ} {w : Fin 4 → BitString n}
    (hw : IsGoodFourTuple r w) (j : Fin n) :
    ((w 0 j).toNat : ℝ) + ((w 3 j).toNat : ℝ) =
      ((w 1 j).toNat : ℝ) + ((w 2 j).toNat : ℝ) := by
  rcases hw with ⟨J₁, J₂, J₃, J₄, -, -, -, -, h12, h13, h14, h23, h24, h34, h0, h1, h2, h3⟩
  rw [h0 j, h1 j, h2 j, h3 j]
  by_cases hj1 : j ∈ J₁
  · have hj2 : j ∉ J₂ := Finset.disjoint_left.1 h12 hj1
    have hj3 : j ∉ J₃ := Finset.disjoint_left.1 h13 hj1
    have hj4 : j ∉ J₄ := Finset.disjoint_left.1 h14 hj1
    simp [hj1, hj2, hj3, hj4]
  · by_cases hj2 : j ∈ J₂
    · have hj3 : j ∉ J₃ := Finset.disjoint_left.1 h23 hj2
      have hj4 : j ∉ J₄ := Finset.disjoint_left.1 h24 hj2
      simp [hj1, hj2, hj3, hj4]
    · by_cases hj3 : j ∈ J₃
      · have hj4 : j ∉ J₄ := Finset.disjoint_left.1 h34 hj3
        simp [hj1, hj2, hj3, hj4]
      · by_cases hj4 : j ∈ J₄ <;> simp [hj1, hj2, hj3, hj4]

/-- Every entry of a good 4-tuple lies in `Sphere_r(0^n)` when `r` is even. -/
theorem goodFourTuple_mem_sphere {n r : ℕ} (hr : Even r) {w : Fin 4 → BitString n}
    (hw : IsGoodFourTuple r w) (i : Fin 4) :
    w i ∈ hammingSphere (zeroBitString n) r := by
  rcases hw with ⟨J₁, J₂, J₃, J₄, hc1, hc2, hc3, hc4, h12, h13, h14, h23, h24, h34,
    h0, h1, h2, h3⟩
  rw [mem_hammingSphere, ← card_bitSupport]
  have hhalf : r / 2 + r / 2 = r := by rcases hr with ⟨m, rfl⟩; omega
  have hsup : ∀ (A B : Finset (Fin n)) (x : BitString n),
      (∀ j, x j = decide (j ∈ A ∪ B)) → bitSupport x = A ∪ B := by
    intro A B x hx; ext j; simp [mem_bitSupport, hx j]
  fin_cases i
  · change #(bitSupport (w 0)) = r
    rw [hsup J₁ J₃ (w 0) h0, card_union_of_disjoint h13, hc1, hc3, hhalf]
  · change #(bitSupport (w 1)) = r
    rw [hsup J₁ J₄ (w 1) h1, card_union_of_disjoint h14, hc1, hc4, hhalf]
  · change #(bitSupport (w 2)) = r
    rw [hsup J₂ J₃ (w 2) h2, card_union_of_disjoint h23, hc2, hc3, hhalf]
  · change #(bitSupport (w 3)) = r
    rw [hsup J₂ J₄ (w 3) h3, card_union_of_disjoint h24, hc2, hc4, hhalf]

/-- The 4 strings of a good 4-tuple are pairwise distinct when `2 ≤ r`. -/
theorem goodFourTuple_injective {n r : ℕ} (hr2 : 2 ≤ r) {w : Fin 4 → BitString n}
    (hw : IsGoodFourTuple r w) : Function.Injective w := by
  rcases hw with ⟨J₁, J₂, J₃, J₄, hc1, hc2, hc3, hc4, h12, h13, h14, h23, h24, h34,
    h0, h1, h2, h3⟩
  have hne1 : J₁.Nonempty := Finset.card_pos.1 (by omega)
  have hne2 : J₂.Nonempty := Finset.card_pos.1 (by omega)
  have hne3 : J₃.Nonempty := Finset.card_pos.1 (by omega)
  have hne4 : J₄.Nonempty := Finset.card_pos.1 (by omega)
  intro i₁ i₂ heq
  by_contra hne
  have hdiff : ∀ (A B C D : Finset (Fin n)), A.Nonempty → Disjoint A C → Disjoint A D →
      (∃ j, decide (j ∈ A ∪ B) ≠ decide (j ∈ C ∪ D)) := by
    intro A B C D ⟨j, hjA⟩ hAC hAD
    exact ⟨j, by simp [hjA, Finset.disjoint_left.1 hAC hjA, Finset.disjoint_left.1 hAD hjA]⟩
  have hfun : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → w i₁ ≠ w i₂ := by
    intro a b hab hEq
    have hpt : ∀ j, w a j = w b j := fun j => congrFun hEq j
    fin_cases a <;> fin_cases b <;> simp at hab
    · obtain ⟨j, hj⟩ := hdiff J₃ J₁ J₁ J₄ hne3 h13.symm h34
      exact hj (by simpa [h0 j, h1 j, union_comm] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₁ J₃ J₂ J₃ hne1 h12 h13
      exact hj (by simpa [h0 j, h2 j] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₁ J₃ J₂ J₄ hne1 h12 h14
      exact hj (by simpa [h0 j, h3 j] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₄ J₁ J₁ J₃ hne4 h14.symm h34.symm
      exact hj (by simpa [h1 j, h0 j, union_comm] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₁ J₄ J₂ J₃ hne1 h12 h13
      exact hj (by simpa [h1 j, h2 j] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₁ J₄ J₂ J₄ hne1 h12 h14
      exact hj (by simpa [h1 j, h3 j] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₂ J₃ J₁ J₃ hne2 h12.symm h23
      exact hj (by simpa [h2 j, h0 j] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₂ J₃ J₁ J₄ hne2 h12.symm h24
      exact hj (by simpa [h2 j, h1 j] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₃ J₂ J₂ J₄ hne3 h23.symm h34
      exact hj (by simpa [h2 j, h3 j, union_comm] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₂ J₄ J₁ J₃ hne2 h12.symm h23
      exact hj (by simpa [h3 j, h0 j] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₂ J₄ J₁ J₄ hne2 h12.symm h24
      exact hj (by simpa [h3 j, h1 j] using hpt j)
    · obtain ⟨j, hj⟩ := hdiff J₄ J₂ J₂ J₃ hne4 h24.symm h34.symm
      exact hj (by simpa [h3 j, h2 j, union_comm] using hpt j)
  exact hfun i₁ i₂ hne heq

/-- No halfspace admits a violating 4-tuple (`sections/Boolean-lower-bound.tex:201-211`). -/
theorem not_isViolatingFourTuple_of_isHalfspace {n r : ℕ} {h : BitString n → Bool}
    (hh : IsHalfspace h) {w : Fin 4 → BitString n} :
    ¬ IsViolatingFourTuple r h w := by
  rintro ⟨hw, h03, h12, h01⟩
  rcases hh with ⟨a, θ, ha⟩
  have hsum : (∑ j : Fin n, a j * ((w 0 j).toNat : ℝ)) +
      (∑ j : Fin n, a j * ((w 3 j).toNat : ℝ)) =
      (∑ j : Fin n, a j * ((w 1 j).toNat : ℝ)) +
      (∑ j : Fin n, a j * ((w 2 j).toNat : ℝ)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add, ← mul_add, goodFourTuple_coord_sum hw j]
  have hval (i : Fin 4) : h (w i) = decide (θ ≤ ∑ j : Fin n, a j * ((w i j).toNat : ℝ)) :=
    ha (w i)
  cases h0 : h (w 0)
  · have h3 : h (w 3) = false := h03.symm.trans h0
    have h1 : h (w 1) = true := by
      cases h1' : h (w 1) with
      | false => exact absurd (h0.trans h1'.symm) h01
      | true => rfl
    have h2 : h (w 2) = true := h12.symm.trans h1
    rw [hval] at h0 h1 h2 h3
    have h0' : ∑ j : Fin n, a j * ((w 0 j).toNat : ℝ) < θ := by simpa using h0
    have h3' : ∑ j : Fin n, a j * ((w 3 j).toNat : ℝ) < θ := by simpa using h3
    have h1' : θ ≤ ∑ j : Fin n, a j * ((w 1 j).toNat : ℝ) := by simpa using h1
    have h2' : θ ≤ ∑ j : Fin n, a j * ((w 2 j).toNat : ℝ) := by simpa using h2
    linarith
  · have h3 : h (w 3) = true := h03.symm.trans h0
    have h1 : h (w 1) = false := by
      cases h1' : h (w 1) with
      | false => rfl
      | true => exact absurd (h0.trans h1'.symm) h01
    have h2 : h (w 2) = false := h12.symm.trans h1
    rw [hval] at h0 h1 h2 h3
    have h0' : θ ≤ ∑ j : Fin n, a j * ((w 0 j).toNat : ℝ) := by simpa using h0
    have h3' : θ ≤ ∑ j : Fin n, a j * ((w 3 j).toNat : ℝ) := by simpa using h3
    have h1' : ∑ j : Fin n, a j * ((w 1 j).toNat : ℝ) < θ := by simpa using h1
    have h2' : ∑ j : Fin n, a j * ((w 2 j).toNat : ℝ) < θ := by simpa using h2
    linarith

/-- Any collection of pairwise disjoint violating 4-tuples for `g` lower-bounds `hammingDist g h`
for every halfspace `h` (`sections/Boolean-lower-bound.tex:246-250`). -/
theorem card_disjoint_violating_le_hammingDist {n r : ℕ} {g h : BitString n → Bool}
    (hh : IsHalfspace h) (H : Finset (Fin 4 → BitString n))
    (hdisj : ∀ w ∈ H, ∀ w' ∈ H, w ≠ w' → AreDisjointFourTuples w w')
    (hviol : ∀ w ∈ H, IsViolatingFourTuple r g w) :
    H.card ≤ hammingDist g h := by
  classical
  have hex : ∀ w ∈ H, ∃ i : Fin 4, g (w i) ≠ h (w i) := by
    intro w hw
    by_contra hall
    push Not at hall
    have hv := hviol w hw
    have hv' : IsViolatingFourTuple r h w := by
      refine ⟨hv.1, ?_, ?_, ?_⟩
      · rw [← hall 0, ← hall 3]; exact hv.2.1
      · rw [← hall 1, ← hall 2]; exact hv.2.2.1
      · rw [← hall 0, ← hall 1]; exact hv.2.2.2
    exact not_isViolatingFourTuple_of_isHalfspace hh hv'
  let f : (Fin 4 → BitString n) → BitString n := fun w =>
    if hw : w ∈ H then w (hex w hw).choose else zeroBitString n
  refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ hfeq => ?_)
  · simp only [Finset.mem_coe] at hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, f, hw, ↓reduceDIte]
    exact (hex w hw).choose_spec
  · by_contra hne
    simp only [Finset.mem_coe] at hw₁ hw₂
    have hd := hdisj w₁ hw₁ w₂ hw₂ hne
    have hm1 : f w₁ ∈ univ.image w₁ := by
      simp only [f, hw₁, ↓reduceDIte]; exact mem_image_of_mem w₁ (mem_univ _)
    have hm2 : f w₂ ∈ univ.image w₂ := by
      simp only [f, hw₂, ↓reduceDIte]; exact mem_image_of_mem w₂ (mem_univ _)
    rw [hfeq] at hm1
    exact Finset.disjoint_left.1 hd hm1 hm2

/-! ### Claim 4: Disjoint Good 4-Tuples (`sections/Boolean-lower-bound.tex:228-231, 381-396`) -/

/-- Permuting coordinates by `σ : Equiv.Perm (Fin n)` preserves good 4-tuples. -/
private theorem isGoodFourTuple_comp_perm {n r : ℕ} (σ : Equiv.Perm (Fin n))
    {w : Fin 4 → BitString n} (hw : IsGoodFourTuple r w) :
    IsGoodFourTuple r (fun i j => w i (σ j)) := by
  rcases hw with ⟨J₁, J₂, J₃, J₄, hc1, hc2, hc3, hc4, h12, h13, h14, h23, h24, h34,
    h0, h1, h2, h3⟩
  let pre (J : Finset (Fin n)) : Finset (Fin n) := J.map σ.symm.toEmbedding
  have hmem (J : Finset (Fin n)) (j : Fin n) : j ∈ pre J ↔ σ j ∈ J := by
    simp only [pre, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨k, hk, heq⟩ => by rw [← heq]; simpa using hk,
      fun h => ⟨σ j, h, by simp⟩⟩
  have hdisj (A B : Finset (Fin n)) (h : Disjoint A B) : Disjoint (pre A) (pre B) :=
    Finset.disjoint_left.2 fun j hA hB =>
      Finset.disjoint_left.1 h ((hmem A j).1 hA) ((hmem B j).1 hB)
  refine ⟨pre J₁, pre J₂, pre J₃, pre J₄, by simp [pre, hc1], by simp [pre, hc2],
    by simp [pre, hc3], by simp [pre, hc4], hdisj _ _ h12, hdisj _ _ h13, hdisj _ _ h14,
    hdisj _ _ h23, hdisj _ _ h24, hdisj _ _ h34, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only; rw [h0 (σ j)]; simp [hmem]
  · intro j; dsimp only; rw [h1 (σ j)]; simp [hmem]
  · intro j; dsimp only; rw [h2 (σ j)]; simp [hmem]
  · intro j; dsimp only; rw [h3 (σ j)]; simp [hmem]

/-- Given two subsets of `Fin n` of equal size, there is a permutation mapping one to the other. -/
private theorem exists_perm_map_finset {n : ℕ} (S₁ S₂ : Finset (Fin n)) (hc : S₁.card = S₂.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, σ j ∈ S₁ ↔ j ∈ S₂ := by
  classical
  have hc' : Fintype.card {j // j ∉ S₂} = Fintype.card {j // j ∉ S₁} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hc]
  let e1 : {j // j ∈ S₂} ≃ {j // j ∈ S₁} := (Fintype.equivOfCardEq (by simp [hc])).symm
  let e2 : {j // j ∉ S₂} ≃ {j // j ∉ S₁} := Fintype.equivOfCardEq hc'
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₂)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S₁)))
  refine ⟨σ, fun j => ?_⟩
  by_cases hj : j ∈ S₂
  · simp only [hj, iff_true, σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hj,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e1 ⟨j, hj⟩).2
  · simp only [hj, iff_false, σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hj,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact (e2 ⟨j, hj⟩).2

/-- Greedy packing: any finite family of good 4-tuples in a bi-regular incidence system yields a
pairwise disjoint subfamily of size at least `W.card / (4 * d)`. -/
private theorem exists_greedy_disjoint {n : ℕ} (W : Finset (Fin 4 → BitString n)) (d : ℕ)
    (hdeg : ∀ w ∈ W, ∀ S : Finset (Fin 4 → BitString n),
      (∀ w' ∈ S, w' ∈ W ∧ ¬ AreDisjointFourTuples w w') → S.card ≤ 4 * d) :
    ∃ H : Finset (Fin 4 → BitString n), H ⊆ W ∧
      (∀ w ∈ H, ∀ w' ∈ H, w ≠ w' → AreDisjointFourTuples w w') ∧
      W.card ≤ 4 * d * H.card := by
  classical
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | ind k ih =>
      rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
      · exact ⟨∅, subset_refl _, by simp, by simp [← hcard]⟩
      · let rem := W.filter fun w' => AreDisjointFourTuples w₀ w'
        let hit := W.filter fun w' => ¬ AreDisjointFourTuples w₀ w'
        have hpart : rem.card + hit.card = W.card := card_filter_add_card_filter_not _
        have hhit_pos : 1 ≤ hit.card := card_pos.2 ⟨w₀, mem_filter.2 ⟨hw₀, by
          unfold AreDisjointFourTuples
          rw [Finset.disjoint_self_iff_empty]
          exact (image_nonempty.2 ⟨0, mem_univ _⟩).ne_empty⟩⟩
        have hrem_lt : rem.card < k := by omega
        have hrem_deg : ∀ w ∈ rem, ∀ S : Finset (Fin 4 → BitString n),
            (∀ w' ∈ S, w' ∈ rem ∧ ¬ AreDisjointFourTuples w w') → S.card ≤ 4 * d :=
          fun w hw S hS => hdeg w (mem_filter.1 hw).1 S
            (fun w' hw' => ⟨(mem_filter.1 (hS w' hw').1).1, (hS w' hw').2⟩)
        obtain ⟨H', hH'sub, hH'disj, hH'card⟩ := ih rem.card hrem_lt rem hrem_deg rfl
        have hw₀_notMem : w₀ ∉ H' := fun h => by
          have := (mem_filter.1 (hH'sub h)).2
          unfold AreDisjointFourTuples at this
          rw [Finset.disjoint_self_iff_empty] at this
          exact (image_nonempty.2 ⟨0, mem_univ _⟩).ne_empty this
        refine ⟨insert w₀ H', insert_subset hw₀ (hH'sub.trans (filter_subset _ _)), ?_, ?_⟩
        · intro w hw w' hw' hne
          rcases mem_insert.1 hw with rfl | hw2
          · rcases mem_insert.1 hw' with rfl | hw2'
            · exact (hne rfl).elim
            · exact (mem_filter.1 (hH'sub hw2')).2
          · rcases mem_insert.1 hw' with rfl | hw2'
            · exact (mem_filter.1 (hH'sub hw2)).2.symm
            · exact hH'disj w hw2 w' hw2' hne
        · rw [card_insert_of_notMem hw₀_notMem, mul_add, mul_one]
          have hhit_le : hit.card ≤ 4 * d :=
            hdeg w₀ hw₀ hit (fun w' hw' => mem_filter.1 hw')
          omega

/-- **Claim 4 (`claim:Omega-1-disjoint-good-4-tuples`)**: for even `r` with `2 ≤ r` and
`2 * r ≤ n`, there exists a collection of at least `C(n, r) / 16` pairwise disjoint good
4-tuples in `Sphere_r(0^n)` (`sections/Boolean-lower-bound.tex:228-231, 381-396`). -/
theorem exists_disjoint_good_four_tuples {n r : ℕ} (hr_even : Even r) (hr2 : 2 ≤ r)
    (h2r : 2 * r ≤ n) :
    ∃ H : Finset (Fin 4 → BitString n),
      (∀ w ∈ H, IsGoodFourTuple r w) ∧
      (∀ w ∈ H, ∀ w' ∈ H, w ≠ w' → AreDisjointFourTuples w w') ∧
      n.choose r ≤ 16 * H.card := by
  classical
  let U := hammingSphere (zeroBitString n) r
  let W : Finset (Fin 4 → BitString n) := univ.filter (IsGoodFourTuple r)
  have hmemU : ∀ w ∈ W, ∀ i : Fin 4, w i ∈ U := fun w hw i =>
    goodFourTuple_mem_sphere hr_even (mem_filter.1 hw).2 i
  -- Step 1: By symmetry, every `u ∈ U` lies in the same number `d` of good 4-tuples.
  let deg (u : BitString n) : ℕ := #{w ∈ W | u ∈ univ.image w}
  have hdeg_eq : ∀ u₁ ∈ U, ∀ u₂ ∈ U, deg u₁ = deg u₂ := by
    intro u₁ hu₁ u₂ hu₂
    have hc : (bitSupport u₁).card = (bitSupport u₂).card := by
      rw [card_bitSupport, card_bitSupport]
      exact (mem_hammingSphere.1 hu₁).trans (mem_hammingSphere.1 hu₂).symm
    obtain ⟨σ, hσ⟩ := exists_perm_map_finset (bitSupport u₁) (bitSupport u₂) hc
    have hu_eq : (fun j => u₁ (σ j)) = u₂ := by
      funext j
      have := hσ j
      simp only [mem_bitSupport] at this
      exact Bool.eq_iff_iff.2 this
    have hperm_bij : deg u₁ ≤ deg u₂ := by
      refine Finset.card_le_card_of_injOn (fun w i j => w i (σ j)) (fun w hw => ?_)
        (fun w₁ _ w₂ _ heq => ?_)
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, W, mem_filter,
          mem_image] at hw ⊢
        refine ⟨isGoodFourTuple_comp_perm σ hw.1, ?_⟩
        rcases hw.2 with ⟨i, hi⟩
        exact ⟨i, by funext j; rw [← hu_eq, hi]⟩
      · funext i j
        have := congrFun (congrFun heq i) (σ.symm j)
        simpa using this
    have hperm_bij' : deg u₂ ≤ deg u₁ := by
      obtain ⟨τ, hτ⟩ := exists_perm_map_finset (bitSupport u₂) (bitSupport u₁) hc.symm
      have hu_eq' : (fun j => u₂ (τ j)) = u₁ := by
        funext j; have := hτ j; simp only [mem_bitSupport] at this; exact Bool.eq_iff_iff.2 this
      refine Finset.card_le_card_of_injOn (fun w i j => w i (τ j)) (fun w hw => ?_)
        (fun w₁ _ w₂ _ heq => ?_)
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, W, mem_filter,
          mem_image] at hw ⊢
        refine ⟨isGoodFourTuple_comp_perm τ hw.1, ?_⟩
        rcases hw.2 with ⟨i, hi⟩
        exact ⟨i, by funext j; rw [← hu_eq', hi]⟩
      · funext i j
        have := congrFun (congrFun heq i) (τ.symm j)
        simpa using this
    exact le_antisymm hperm_bij hperm_bij'
  -- Step 2: Pick a reference vertex `u₀ ∈ U` and show `1 ≤ deg u₀`.
  obtain ⟨u₀, hu₀⟩ := hammingSphere_nonempty (zeroBitString n) (r := r) (by omega)
  let d := deg u₀
  have hd_pos : 1 ≤ d := by
    have hcard_u₀ : (bitSupport u₀).card = r := by
      rw [card_bitSupport]; exact mem_hammingSphere.1 hu₀
    have hr_half : r / 2 + r / 2 = r := by rcases hr_even with ⟨m, rfl⟩; omega
    obtain ⟨J₁, hJ₁sub, hJ₁c⟩ := exists_subset_card_eq (show r / 2 ≤ (bitSupport u₀).card by omega)
    let J₃ := bitSupport u₀ \ J₁
    have hJ₃c : J₃.card = r / 2 := by
      rw [card_sdiff, inter_eq_left.2 hJ₁sub, hcard_u₀, hJ₁c]; omega
    have hcompl_c : (bitSupport u₀)ᶜ.card = n - r := by
      rw [card_compl, Fintype.card_fin, hcard_u₀]
    obtain ⟨J₂, hJ₂sub, hJ₂c⟩ := exists_subset_card_eq (show r / 2 ≤ (bitSupport u₀)ᶜ.card by omega)
    have hrem_c : ((bitSupport u₀)ᶜ \ J₂).card ≥ r / 2 := by
      rw [card_sdiff, inter_eq_left.2 hJ₂sub, hcompl_c, hJ₂c]; omega
    obtain ⟨J₄, hJ₄sub, hJ₄c⟩ := exists_subset_card_eq hrem_c
    have h13 : Disjoint J₁ J₃ := disjoint_sdiff
    have h12 : Disjoint J₁ J₂ :=
      (Finset.disjoint_of_subset_right hJ₂sub disjoint_compl_right).mono_left hJ₁sub
    have h14 : Disjoint J₁ J₄ :=
      (Finset.disjoint_of_subset_right (hJ₄sub.trans sdiff_subset) disjoint_compl_right).mono_left
        hJ₁sub
    have h23 : Disjoint J₂ J₃ :=
      (Finset.disjoint_of_subset_left hJ₂sub disjoint_compl_left).mono_right sdiff_subset
    have h34 : Disjoint J₃ J₄ :=
      (Finset.disjoint_of_subset_right (hJ₄sub.trans sdiff_subset) disjoint_compl_right).mono_left
        sdiff_subset
    have h24 : Disjoint J₂ J₄ := (Finset.disjoint_of_subset_right hJ₄sub disjoint_sdiff)
    let w₀ : Fin 4 → BitString n := ![fun j => decide (j ∈ J₁ ∪ J₃),
      fun j => decide (j ∈ J₁ ∪ J₄), fun j => decide (j ∈ J₂ ∪ J₃),
      fun j => decide (j ∈ J₂ ∪ J₄)]
    have hw₀_good : IsGoodFourTuple r w₀ :=
      ⟨J₁, J₂, J₃, J₄, hJ₁c, hJ₂c, hJ₃c, hJ₄c, h12, h13, h14, h23, h24, h34,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hw₀_u₀ : w₀ 0 = u₀ := by
      funext j
      have hU : J₁ ∪ J₃ = bitSupport u₀ := union_sdiff_of_subset hJ₁sub
      simp [w₀, hU, mem_bitSupport]
    refine card_pos.2 ⟨w₀, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hw₀_good⟩,
      mem_image.2 ⟨0, mem_univ _, hw₀_u₀⟩⟩⟩
  -- Step 3: Double count edges to get `d * U.card = 4 * W.card`.
  have hdouble : d * U.card = 4 * W.card := by
    have hlhs : ∑ u ∈ U, deg u = d * U.card := by
      rw [sum_congr rfl fun u hu => hdeg_eq u hu u₀ hu₀, sum_const, smul_eq_mul, mul_comm]
    have hrhs : ∑ u ∈ U, deg u = 4 * W.card := by
      simp only [deg, card_filter]
      rw [sum_comm]
      have hinner : ∀ w ∈ W, (∑ u ∈ U, if u ∈ univ.image w then (1 : ℕ) else 0) = 4 := by
        intro w hw
        rw [← card_filter]
        have hsub : U.filter (· ∈ univ.image w) = univ.image w := by
          ext u; simp only [mem_filter, and_iff_right_iff_imp, mem_image]
          rintro ⟨i, -, rfl⟩; exact hmemU w hw i
        rw [hsub, card_image_of_injective _ (goodFourTuple_injective hr2 (mem_filter.1 hw).2),
          card_univ, Fintype.card_fin]
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul, mul_comm]
    exact hlhs.symm.trans hrhs
  -- Step 4: Bound neighborhood size of each `w ∈ W` by `4 * d` and run the greedy algorithm.
  have hnbhd : ∀ w ∈ W, #{w' ∈ W | ¬ AreDisjointFourTuples w w'} ≤ 4 * d := by
    intro w hw
    have hsub : (W.filter fun w' => ¬ AreDisjointFourTuples w w') ⊆
        (univ.image w).biUnion fun u => W.filter fun w' => u ∈ univ.image w' := by
      intro w' hw'
      simp only [mem_filter, AreDisjointFourTuples, Finset.not_disjoint_iff] at hw'
      rcases hw'.2 with ⟨u, hu1, hu2⟩
      exact mem_biUnion.2 ⟨u, hu1, mem_filter.2 ⟨hw'.1, hu2⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have hterm : ∀ u ∈ univ.image w, #{w' ∈ W | u ∈ univ.image w'} = d := by
      intro u hu
      rcases mem_image.1 hu with ⟨i, -, rfl⟩
      exact hdeg_eq (w i) (hmemU w hw i) u₀ hu₀
    rw [sum_congr rfl hterm, sum_const,
      card_image_of_injective _ (goodFourTuple_injective hr2 (mem_filter.1 hw).2),
      card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨H, hHsub, hHdisj, hHcard⟩ := exists_greedy_disjoint W d
    (fun w hw S hS => (card_le_card fun w' hw' => mem_filter.2 (hS w' hw')).trans (hnbhd w hw))
  refine ⟨H, fun w hw => (mem_filter.1 (hHsub hw)).2, hHdisj, ?_⟩
  have hUcard : U.card = n.choose r := card_hammingSphere (zeroBitString n) r
  rw [← hUcard]
  have h1 : d * U.card ≤ 16 * d * H.card := by
    calc d * U.card = 4 * W.card := hdouble
      _ ≤ 4 * (4 * d * H.card) := Nat.mul_le_mul_left 4 hHcard
      _ = 16 * d * H.card := by ring
  have h2 : d * U.card ≤ d * (16 * H.card) := by linarith
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-! ### Claim 3: Probability a Good 4-Tuple Is Violating
(`sections/Boolean-lower-bound.tex:222-227, 265-303`) -/

/-- Exact probability that a Rademacher sum of `m` signs vanishes is `C(m, m/2) / 2^m ≤ 1 / √(m+1)`
when `m` is even (and `0` when `m` is odd). -/
theorem rademacher_sum_zero_prob_le {n : ℕ} (S : Finset (Fin n)) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) = 0}).toReal ≤
      1 / Real.sqrt ((S.card : ℝ) + 1) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_le : (#{ζ : BitString n | ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) = 0} : ℝ) ≤
      (2 : ℝ) ^ n / Real.sqrt ((S.card : ℝ) + 1) := by
    let a : Fin n → ℝ := fun i => if i ∈ S then 2 else 0
    have hsum (ζ : BitString n) :
        (∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) = 0) ↔
          (∑ i : Fin n, a i * ((ζ i).toNat : ℝ) = (S.card : ℝ)) := by
      have hR : (∑ i : Fin n, a i * ((ζ i).toNat : ℝ)) - (S.card : ℝ) =
          ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) := by
        simp only [a, ite_mul, zero_mul, sum_ite_mem, univ_inter, Int.cast_sum]
        have hcardS : (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        rw [hcardS, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        cases ζ i <;> norm_num
      constructor <;> intro h
      · have : ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) = 0 := by exact_mod_cast h
        linarith
      · have : ((∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) : ℤ) : ℝ) = 0 := by linarith
        exact_mod_cast this
    have hfilt : (univ.filter fun ζ : BitString n =>
        ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) = 0) =
        univ.filter fun ζ : BitString n =>
          ∑ i : Fin n, a i * ((ζ i).toNat : ℝ) = (S.card : ℝ) := by
      ext ζ; simp [hsum]
    rw [hfilt]
    have hLO := Cslib.Combinatorics.LittlewoodOfford.card_filter_sum_bool_le_two_pow_div_sqrt
      a S (δ := 2) (P := fun x => x = (S.card : ℝ))
      (fun i hi => by simp [a, hi])
      (fun x y hx hy => by subst hx; subst hy; norm_num)
    simpa [Fintype.card_fin] using hLO
  have h2n : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [h2n, div_le_iff₀ (by positivity)]
  calc (#{ζ : BitString n | ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) = 0} : ℝ)
      ≤ (2 : ℝ) ^ n / Real.sqrt ((S.card : ℝ) + 1) := hcard_le
    _ = 1 / Real.sqrt ((S.card : ℝ) + 1) * (2 : ℝ) ^ n := by ring

/-- By negation symmetry `ζ ↦ !ζ`, the probability of a nonnegative Rademacher sum on `S` is
at least `1 / 2`. -/
theorem half_le_rademacher_sum_nonneg_prob {n : ℕ} (S : Finset (Fin n)) :
    (1 / 2 : ℝ) ≤ ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | 0 ≤ ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  let A := univ.filter fun ζ : BitString n => 0 ≤ ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)
  let B := univ.filter fun ζ : BitString n => ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) ≤ 0
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun (ζ : BitString n) _ => fun i => !(ζ i)) (fun ζ hζ => ?_)
      (fun ζ₁ _ ζ₂ _ heq => by funext i; simpa using congrFun heq i)
      (fun ζ hζ => ⟨fun i => !(ζ i), ?_, by funext i; simp⟩)
    · simp only [A, B, mem_filter, mem_univ, true_and] at hζ ⊢
      have hneg : ∑ i ∈ S, (if !(ζ i) then (1 : ℤ) else -1) =
          -(∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
      rw [hneg]; omega
    · simp only [A, B, mem_filter, mem_univ, true_and] at hζ ⊢
      have hneg : ∑ i ∈ S, (if !(ζ i) then (1 : ℤ) else -1) =
          -(∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
      rw [hneg]; omega
  have hcov : univ ⊆ A ∪ B := fun ζ _ => by
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
    exact le_total 0 _
  have hle : Fintype.card (BitString n) ≤ 2 * A.card := by
    calc Fintype.card (BitString n) = (univ : Finset (BitString n)).card := rfl
      _ ≤ (A ∪ B).card := card_le_card hcov
      _ ≤ A.card + B.card := card_union_le A B
      _ = 2 * A.card := by rw [hAB]; omega
  have hpos : (0 : ℝ) < Fintype.card (BitString n) := by positivity
  rw [le_div_iff₀ hpos]
  have hleR : (Fintype.card (BitString n) : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hle
  linarith

/-- Independence on `{0, 1}^n`: if `fA` depends only on coordinates in `S` and `fB` depends only
on coordinates outside `S`, then `Pr[fA ∧ fB] = Pr[fA] * Pr[fB]`. -/
theorem uniform_indep_prob_split {n : ℕ} (S : Finset (Fin n)) (fA fB : BitString n → Prop)
    (hfA : ∀ ζ₁ ζ₂, (∀ i ∈ S, ζ₁ i = ζ₂ i) → (fA ζ₁ ↔ fA ζ₂))
    (hfB : ∀ ζ₁ ζ₂, (∀ i ∉ S, ζ₁ i = ζ₂ i) → (fB ζ₁ ↔ fB ζ₂)) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | fA ζ ∧ fB ζ}).toReal =
    ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure {ζ | fA ζ}).toReal *
    ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure {ζ | fB ζ}).toReal := by
  classical
  simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
  have h2n : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [h2n, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  let e : BitString n ≃ (S → Bool) × ({i // i ∉ S} → Bool) :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  let SA : Finset (S → Bool) := univ.filter fun g =>
    fA (fun i => if h : i ∈ S then g ⟨i, h⟩ else false)
  let SB : Finset ({i // i ∉ S} → Bool) := univ.filter fun g =>
    fB (fun i => if h : i ∈ S then false else g ⟨i, h⟩)
  have hboth : #{ζ : BitString n | fA ζ ∧ fB ζ} = SA.card * SB.card := by
    rw [← card_product]
    refine Finset.card_bij (fun ζ _ => e ζ) (fun ζ hζ => ?_)
      (fun _ _ _ _ h => e.injective h) (fun p hp => ?_)
    · simp only [mem_filter, mem_univ, true_and, mem_product, SA, SB] at hζ ⊢
      exact ⟨(hfA _ ζ (fun i hi => by simp [e, hi])).2 hζ.1,
        (hfB _ ζ (fun i hi => by simp [e, hi])).2 hζ.2⟩
    · simp only [mem_product, mem_filter, mem_univ, true_and, SA, SB] at hp
      refine ⟨e.symm p, mem_filter.2 ⟨mem_univ _,
        (hfA _ _ (fun i hi => by simp [e, hi])).1 hp.1,
        (hfB _ _ (fun i hi => by simp [e, hi])).1 hp.2⟩, e.apply_symm_apply p⟩
  have hA : #{ζ : BitString n | fA ζ} = SA.card * 2 ^ (n - S.card) := by
    have h := Finset.card_bij (fun ζ _ => e ζ) (s := univ.filter fA) (t := SA ×ˢ univ)
      (fun ζ hζ => by
        simp only [mem_filter, mem_univ, true_and, mem_product, SA, and_true] at hζ ⊢
        exact (hfA _ ζ (fun i hi => by simp [e, hi])).2 hζ)
      (fun _ _ _ _ h => e.injective h)
      (fun p hp => by
        simp only [mem_product, mem_filter, mem_univ, true_and, SA, and_true] at hp
        refine ⟨e.symm p, mem_filter.2 ⟨mem_univ _,
          (hfA _ _ (fun i hi => by simp [e, hi])).1 hp⟩, e.apply_symm_apply p⟩)
    rw [h, card_product, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hB : #{ζ : BitString n | fB ζ} = 2 ^ S.card * SB.card := by
    have h := Finset.card_bij (fun ζ _ => e ζ) (s := univ.filter fB) (t := univ ×ˢ SB)
      (fun ζ hζ => by
        simp only [mem_filter, mem_univ, true_and, mem_product, SB] at hζ ⊢
        exact (hfB _ ζ (fun i hi => by simp [e, hi])).2 hζ)
      (fun _ _ _ _ h => e.injective h)
      (fun p hp => by
        simp only [mem_product, mem_filter, mem_univ, true_and, SB] at hp
        refine ⟨e.symm p, mem_filter.2 ⟨mem_univ _,
          (hfB _ _ (fun i hi => by simp [e, hi])).1 hp⟩, e.apply_symm_apply p⟩)
    rw [h, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hS_le : S.card ≤ n := by simpa using card_le_univ S
  have hnat : SA.card * SB.card * 2 ^ n = SA.card * 2 ^ (n - S.card) * (2 ^ S.card * SB.card) := by
    have hexp : 2 ^ (n - S.card) * 2 ^ S.card = 2 ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hS_le]
    calc SA.card * SB.card * 2 ^ n = SA.card * SB.card * (2 ^ (n - S.card) * 2 ^ S.card) := by
          rw [hexp]
      _ = SA.card * 2 ^ (n - S.card) * (2 ^ S.card * SB.card) := by ring
  have hnat' : SA.card * SB.card * (2 ^ n * 2 ^ n) =
      SA.card * 2 ^ (n - S.card) * (2 ^ S.card * SB.card) * 2 ^ n := by
    calc SA.card * SB.card * (2 ^ n * 2 ^ n)
        = SA.card * SB.card * 2 ^ n * 2 ^ n := by ring
      _ = SA.card * 2 ^ (n - S.card) * (2 ^ S.card * SB.card) * 2 ^ n := by rw [hnat]
  rw [hboth, hA, hB]
  exact_mod_cast hnat'

/-- For disjoint sets `S₁, S₂` of size `r ≥ 2`, two independent Rademacher sums lie on opposite
sides of `0` with probability at least `1 / 3`. -/
private theorem rademacher_disjoint_sep_prob {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (hS₁ : 2 ≤ S₁.card) (hS₂ : 2 ≤ S₂.card) :
    (1 / 3 : ℝ) ≤ ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | decide (0 ≤ ∑ i ∈ S₁, (if ζ i then (1 : ℤ) else -1)) ≠
           decide (0 ≤ ∑ i ∈ S₂, (if ζ i then (1 : ℤ) else -1))}).toReal := by
  classical
  let P (S : Finset (Fin n)) (ζ : BitString n) : Prop :=
    0 ≤ ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)
  let N (S : Finset (Fin n)) (ζ : BitString n) : Prop :=
    ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) < 0
  have hP1 := half_le_rademacher_sum_nonneg_prob S₁
  have hP2 := half_le_rademacher_sum_nonneg_prob S₂
  have hZ1 := rademacher_sum_zero_prob_le S₁
  have hZ2 := rademacher_sum_zero_prob_le S₂
  -- `Pr[P S₁] = (1 + Pr[sum=0]) / 2` and `Pr[N S₁] = (1 - Pr[sum=0]) / 2`.
  have hsym (S : Finset (Fin n)) :
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure {ζ | P S ζ}).toReal +
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure {ζ | N S ζ}).toReal =
        1 := by
    have hcompl : {ζ : BitString n | N S ζ} = {ζ : BitString n | P S ζ}ᶜ := by
      ext ζ; simp [P, N]
    rw [hcompl]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl _ _
  have hpos_neg (S : Finset (Fin n)) :
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure {ζ | P S ζ}).toReal -
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure {ζ | N S ζ}).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) = 0}).toReal := by
    simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
    let A := univ.filter fun ζ : BitString n => 0 < ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)
    let B := univ.filter fun ζ : BitString n => ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) < 0
    let Z := univ.filter fun ζ : BitString n => ∑ i ∈ S, (if ζ i then (1 : ℤ) else -1) = 0
    have hAB : A.card = B.card := by
      refine Finset.card_bij (fun (ζ : BitString n) _ => fun i => !(ζ i)) (fun ζ hζ => ?_)
        (fun ζ₁ _ ζ₂ _ heq => by funext i; simpa using congrFun heq i)
        (fun ζ hζ => ⟨fun i => !(ζ i), ?_, by funext i; simp⟩)
      · simp only [A, B, mem_filter, mem_univ, true_and] at hζ ⊢
        have hneg : ∑ i ∈ S, (if !(ζ i) then (1 : ℤ) else -1) =
            -(∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)) := by
          rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
        rw [hneg]; omega
      · simp only [A, B, mem_filter, mem_univ, true_and] at hζ ⊢
        have hneg : ∑ i ∈ S, (if !(ζ i) then (1 : ℤ) else -1) =
            -(∑ i ∈ S, (if ζ i then (1 : ℤ) else -1)) := by
          rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
        rw [hneg]; omega
    have hPU : (univ.filter fun ζ : BitString n => P S ζ) = A ∪ Z := by
      ext ζ; simp only [P, A, Z, mem_union, mem_filter, mem_univ, true_and]; omega
    have hdisjAZ : Disjoint A Z := disjoint_filter.2 fun _ _ h1 h2 => by omega
    have hNU : (univ.filter fun ζ : BitString n => N S ζ) = B := rfl
    rw [hPU, hNU, card_union_of_disjoint hdisjAZ, hAB]
    push_cast; ring
  have hsplit : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | decide (0 ≤ ∑ i ∈ S₁, (if ζ i then (1 : ℤ) else -1)) ≠
           decide (0 ≤ ∑ i ∈ S₂, (if ζ i then (1 : ℤ) else -1))}).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | P S₁ ζ ∧ N S₂ ζ}).toReal +
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | N S₁ ζ ∧ P S₂ ζ}).toReal := by
    simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
    rw [← add_div]
    congr 1
    have hdisjE : Disjoint (univ.filter fun ζ : BitString n => P S₁ ζ ∧ N S₂ ζ)
        (univ.filter fun ζ : BitString n => N S₁ ζ ∧ P S₂ ζ) :=
      disjoint_filter.2 fun _ _ h1 h2 => by simp [P, N] at h1 h2; omega
    rw [← Nat.cast_add, ← card_union_of_disjoint hdisjE]
    congr 2; ext ζ
    simp only [mem_union, mem_filter, mem_univ, true_and, P, N, ne_eq]
    by_cases h1 : 0 ≤ ∑ i ∈ S₁, (if ζ i then (1 : ℤ) else -1) <;>
      by_cases h2 : 0 ≤ ∑ i ∈ S₂, (if ζ i then (1 : ℤ) else -1) <;> simp [h1, h2] <;> omega
  have hdep (S : Finset (Fin n)) (ζ₁ ζ₂ : BitString n) (h : ∀ i ∈ S, ζ₁ i = ζ₂ i) :
      ∑ i ∈ S, (if ζ₁ i then (1 : ℤ) else -1) = ∑ i ∈ S, (if ζ₂ i then (1 : ℤ) else -1) :=
    sum_congr rfl fun i hi => by rw [h i hi]
  rw [hsplit,
    uniform_indep_prob_split S₁ (P S₁) (N S₂) (fun _ _ h => by simp [P, hdep S₁ _ _ h])
      (fun _ _ h => by simp [N, hdep S₂ _ _ (fun i hi => h i (Finset.disjoint_right.1 hdisj hi))]),
    uniform_indep_prob_split S₁ (N S₁) (P S₂) (fun _ _ h => by simp [N, hdep S₁ _ _ h])
      (fun _ _ h => by simp [P, hdep S₂ _ _ (fun i hi => h i (Finset.disjoint_right.1 hdisj hi))])]
  set z₁ := ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
    {ζ | ∑ i ∈ S₁, (if ζ i then (1 : ℤ) else -1) = 0}).toReal
  set z₂ := ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
    {ζ | ∑ i ∈ S₂, (if ζ i then (1 : ℤ) else -1) = 0}).toReal
  have hz1_nn : 0 ≤ z₁ := ENNReal.toReal_nonneg
  have hz2_nn : 0 ≤ z₂ := ENNReal.toReal_nonneg
  have hsq1 : z₁ ^ 2 ≤ 1 / 3 := by
    have h3 : Real.sqrt 3 ≤ Real.sqrt ((S₁.card : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show 3 ≤ S₁.card + 1 by omega))
    have hle : z₁ ≤ 1 / Real.sqrt 3 :=
      hZ1.trans (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num)) h3)
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg 3]) hle
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hsq2 : z₂ ^ 2 ≤ 1 / 3 := by
    have h3 : Real.sqrt 3 ≤ Real.sqrt ((S₂.card : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show 3 ≤ S₂.card + 1 by omega))
    have hle : z₂ ≤ 1 / Real.sqrt 3 :=
      hZ2.trans (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num)) h3)
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg 3]) hle
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hmul_le : z₁ * z₂ ≤ 1 / 3 := by nlinarith [sq_nonneg (z₁ - z₂)]
  have hp1_eq : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | P S₁ ζ}).toReal = (1 + z₁) / 2 := by linarith [hsym S₁, hpos_neg S₁]
  have hn1_eq : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | N S₁ ζ}).toReal = (1 - z₁) / 2 := by linarith [hsym S₁, hpos_neg S₁]
  have hp2_eq : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | P S₂ ζ}).toReal = (1 + z₂) / 2 := by linarith [hsym S₂, hpos_neg S₂]
  have hn2_eq : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | N S₂ ζ}).toReal = (1 - z₂) / 2 := by linarith [hsym S₂, hpos_neg S₂]
  rw [hp1_eq, hn1_eq, hp2_eq, hn2_eq]
  nlinarith

/-- For three pairwise disjoint sets `J₁, J₃, J₄` of equal size `m ≥ 128`, the probability that
`∑_{J₁ ∪ J₃} ζ ≥ 0` and `∑_{J₁ ∪ J₄} ζ < 0` is at least `1 / 32`. -/
private theorem rademacher_overlap_sep_prob {n : ℕ} {J₁ J₃ J₄ : Finset (Fin n)}
    (h13 : Disjoint J₁ J₃) (h14 : Disjoint J₁ J₄) (h34 : Disjoint J₃ J₄)
    (hc1 : J₁.card = J₃.card) (hc4 : J₄.card = J₃.card) (hm : 128 ≤ J₃.card) :
    (1 / 32 : ℝ) ≤ ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | decide (0 ≤ ∑ i ∈ J₁ ∪ J₃, (if ζ i then (1 : ℤ) else -1)) ≠
           decide (0 ≤ ∑ i ∈ J₁ ∪ J₄, (if ζ i then (1 : ℤ) else -1))}).toReal := by
  classical
  let s (J : Finset (Fin n)) (ζ : BitString n) : ℤ := ∑ i ∈ J, (if ζ i then (1 : ℤ) else -1)
  -- `0 ≤ s J₃ ζ ∧ 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ` implies `0 ≤ s (J₁ ∪ J₃) ζ ∧ s (J₁ ∪ J₄) ζ < 0`.
  have hsub : {ζ : BitString n | 0 ≤ s J₃ ζ ∧ 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ} ⊆
      {ζ : BitString n | decide (0 ≤ s (J₁ ∪ J₃) ζ) ≠ decide (0 ≤ s (J₁ ∪ J₄) ζ)} := by
    intro ζ ⟨h3, h1, h14lt⟩
    simp only [Set.mem_ofPred_eq, s, sum_union h13, sum_union h14] at h3 h1 h14lt ⊢
    have hp : 0 ≤ ∑ i ∈ J₁, (if ζ i then (1 : ℤ) else -1) +
        ∑ i ∈ J₃, (if ζ i then (1 : ℤ) else -1) := by omega
    have hn : ¬ (0 ≤ ∑ i ∈ J₁, (if ζ i then (1 : ℤ) else -1) +
        ∑ i ∈ J₄, (if ζ i then (1 : ℤ) else -1)) := by omega
    simp [hp, hn]
  -- Reuse the independence product formula for `J₃` vs `J₁ ∪ J₄`.
  have hprod_indep :
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | 0 ≤ s J₃ ζ ∧ 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ}).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | 0 ≤ s J₃ ζ}).toReal *
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ}).toReal := by
    refine uniform_indep_prob_split J₃ (fun ζ => 0 ≤ s J₃ ζ)
      (fun ζ => 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ) (fun ζ₁ ζ₂ h => ?_) (fun ζ₁ ζ₂ h => ?_)
    · have h3 : s J₃ ζ₁ = s J₃ ζ₂ := sum_congr rfl fun i hi => by rw [h i hi]
      rw [h3]
    · have h1 : s J₁ ζ₁ = s J₁ ζ₂ :=
        sum_congr rfl fun i hi => by rw [h i (Finset.disjoint_left.1 h13 hi)]
      have h4 : s J₄ ζ₁ = s J₄ ζ₂ :=
        sum_congr rfl fun i hi => by rw [h i (Finset.disjoint_right.1 h34 hi)]
      rw [h1, h4]
  -- Step 2: By symmetry between `J₁` and `J₄` (same cardinality), `2 * Pr[0 ≤ X < Z] ≥ 1/4 - Pr[X =
  -- Z]`.
  have hsym_XZ :
      (1 / 4 : ℝ) - 1 / Real.sqrt (((J₁ ∪ J₄).card : ℝ) + 1) ≤
      2 * ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ}).toReal := by
    let e : {i // i ∈ J₁} ≃ {i // i ∈ J₄} :=
      Fintype.equivOfCardEq (by simp [hc1, hc4])
    let swap (ζ : BitString n) : BitString n := fun i =>
      if h1 : i ∈ J₁ then !(ζ (e ⟨i, h1⟩).1)
      else if h4 : i ∈ J₄ then !(ζ (e.symm ⟨i, h4⟩).1)
      else ζ i
    have hswap_inv : Function.Involutive swap := fun ζ => by
      funext i
      by_cases h1 : i ∈ J₁
      · have h4 : (e ⟨i, h1⟩).1 ∉ J₁ := Finset.disjoint_right.1 h14 (e ⟨i, h1⟩).2
        simp [swap, h1, h4, (e ⟨i, h1⟩).2]
      · by_cases h4 : i ∈ J₄
        · have h1' : (e.symm ⟨i, h4⟩).1 ∈ J₁ := (e.symm ⟨i, h4⟩).2
          simp [swap, h1, h4, h1']
        · simp [swap, h1, h4]
    have hs1_swap (ζ : BitString n) : s J₁ (swap ζ) = -s J₄ ζ := by
      simp only [s]
      rw [← sum_neg_distrib]
      have h1 := sum_nbij (fun i => if h : i ∈ J₁ then (e ⟨i, h⟩).1 else i)
        (s := J₁) (t := J₄)
        (f := fun i => if swap ζ i then (1 : ℤ) else -1)
        (g := fun i => -(if ζ i then (1 : ℤ) else -1))
        (fun i hi => by simp [hi, (e ⟨i, hi⟩).2])
        (fun i₁ hi₁ i₂ hi₂ heq => by
          simp only [Finset.mem_coe] at hi₁ hi₂
          simp only [hi₁, hi₂, ↓reduceDIte] at heq
          have : (⟨i₁, hi₁⟩ : {i // i ∈ J₁}) = ⟨i₂, hi₂⟩ := e.injective (Subtype.ext heq)
          exact congrArg Subtype.val this)
        (fun j hj => ⟨(e.symm ⟨j, hj⟩).1, (e.symm ⟨j, hj⟩).2, by simp [(e.symm ⟨j, hj⟩).2]⟩)
        (fun i hi => by
          simp only [hi, dite_true, swap]
          cases ζ (e ⟨i, hi⟩).1 <;> simp)
      exact h1
    have hs4_swap (ζ : BitString n) : -s J₄ (swap ζ) = s J₁ ζ := by
      have := hs1_swap (swap ζ)
      rw [hswap_inv ζ] at this
      omega
    -- Hence `#{0 ≤ X < Z} = #{0 ≤ Z < X}`.
    have hcard_eq : #{ζ : BitString n | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ} =
        #{ζ : BitString n | 0 ≤ -s J₄ ζ ∧ -s J₄ ζ < s J₁ ζ} := by
      refine Finset.card_bij (fun ζ _ => swap ζ) (fun ζ hζ => ?_)
        (fun _ _ _ _ h => hswap_inv.injective h)
        (fun ζ hζ => ⟨swap ζ, ?_, hswap_inv ζ⟩)
      · simp only [mem_filter, mem_univ, true_and] at hζ ⊢
        rw [hs1_swap, hs4_swap]; omega
      · simp only [mem_filter, mem_univ, true_and] at hζ ⊢
        rw [hs1_swap, hs4_swap]; omega
    -- Also `Pr[0 ≤ X ∧ 0 ≤ Z] ≥ 1/4` by independence of `J₁` and `J₄`.
    have hboth : (1 / 4 : ℝ) ≤
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ}).toReal := by
      have hprod14 :
          ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
            {ζ | 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ}).toReal =
          ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
            {ζ | 0 ≤ s J₁ ζ}).toReal *
          ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
            {ζ | 0 ≤ -s J₄ ζ}).toReal := by
        refine uniform_indep_prob_split J₁ (fun ζ => 0 ≤ s J₁ ζ) (fun ζ => 0 ≤ -s J₄ ζ)
          (fun ζ₁ ζ₂ h => ?_) (fun ζ₁ ζ₂ h => ?_)
        · have h1 : s J₁ ζ₁ = s J₁ ζ₂ := sum_congr rfl fun i hi => by rw [h i hi]
          rw [h1]
        · have h4 : s J₄ ζ₁ = s J₄ ζ₂ :=
            sum_congr rfl fun i hi => by rw [h i (Finset.disjoint_right.1 h14 hi)]
          rw [h4]
      have hneg4 : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | 0 ≤ -s J₄ ζ}).toReal =
          ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
            {ζ | 0 ≤ s J₄ ζ}).toReal := by
        simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
        congr 1; exact_mod_cast Finset.card_bij (fun (ζ : BitString n) _ => fun i => !(ζ i))
          (fun ζ hζ => by
            simp only [mem_filter, mem_univ, true_and, s] at hζ ⊢
            have hneg : ∑ i ∈ J₄, (if !(ζ i) then (1 : ℤ) else -1) =
                -(∑ i ∈ J₄, (if ζ i then (1 : ℤ) else -1)) := by
              rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
            rw [hneg]; omega)
          (fun ζ₁ _ ζ₂ _ heq => by funext i; simpa using congrFun heq i)
          (fun ζ hζ => ⟨fun i => !(ζ i), by
            simp only [mem_filter, mem_univ, true_and, s] at hζ ⊢
            have hneg : ∑ i ∈ J₄, (if !(ζ i) then (1 : ℤ) else -1) =
                -(∑ i ∈ J₄, (if ζ i then (1 : ℤ) else -1)) := by
              rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => by cases ζ i <;> simp
            rw [hneg]; omega, by funext i; simp⟩)
      rw [hprod14, hneg4]
      have h1 := half_le_rademacher_sum_nonneg_prob J₁
      have h4 := half_le_rademacher_sum_nonneg_prob J₄
      nlinarith
    -- Also `Pr[X = Z] = Pr[s (J₁ ∪ J₄) = 0]` by negating on `J₄`.
    have hdiag : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | s J₁ ζ = -s J₄ ζ}).toReal ≤ 1 / Real.sqrt (((J₁ ∪ J₄).card : ℝ) + 1) := by
      have heq_prob : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | s J₁ ζ = -s J₄ ζ}).toReal =
          ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
            {ζ | s (J₁ ∪ J₄) ζ = 0}).toReal := by
        congr 2
        ext ζ
        simp only [Set.mem_ofPred_eq, s, sum_union h14]
        omega
      rw [heq_prob]
      exact rademacher_sum_zero_prob_le (J₁ ∪ J₄)
    have hcov : {ζ : BitString n | 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ} ⊆
        {ζ | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ} ∪
        {ζ | 0 ≤ -s J₄ ζ ∧ -s J₄ ζ < s J₁ ζ} ∪
        {ζ | s J₁ ζ = -s J₄ ζ} := by
      intro ζ ⟨h1, h4⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rcases lt_trichotomy (s J₁ ζ) (-s J₄ ζ) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inr ⟨h4, hgt⟩)
    have hunion : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ}).toReal ≤
        2 * ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ}).toReal +
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | s J₁ ζ = -s J₄ ζ}).toReal := by
      simp only [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq]
      have hcard_le : (#{ζ : BitString n | 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ} : ℝ) ≤
          2 * (#{ζ : BitString n | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ} : ℝ) +
          (#{ζ : BitString n | s J₁ ζ = -s J₄ ζ} : ℝ) := by
        have hnat : #{ζ : BitString n | 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ} ≤
            #{ζ : BitString n | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ} +
            #{ζ : BitString n | 0 ≤ -s J₄ ζ ∧ -s J₄ ζ < s J₁ ζ} +
            #{ζ : BitString n | s J₁ ζ = -s J₄ ζ} := by
          have hsubF : (univ.filter fun ζ : BitString n => 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ) ⊆
              ((univ.filter fun ζ => 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ) ∪
               (univ.filter fun ζ => 0 ≤ -s J₄ ζ ∧ -s J₄ ζ < s J₁ ζ)) ∪
               (univ.filter fun ζ => s J₁ ζ = -s J₄ ζ) := fun ζ hζ => by
            have := hcov (by simpa using hζ)
            simpa [or_assoc] using this
          exact (card_le_card hsubF).trans ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _))
        rw [hcard_eq] at hnat
        have : #{ζ : BitString n | 0 ≤ -s J₄ ζ ∧ -s J₄ ζ < s J₁ ζ} +
            #{ζ : BitString n | 0 ≤ -s J₄ ζ ∧ -s J₄ ζ < s J₁ ζ} =
            2 * #{ζ : BitString n | 0 ≤ -s J₄ ζ ∧ -s J₄ ζ < s J₁ ζ} := by ring
        rw [← hcard_eq] at this
        have hnat' : #{ζ : BitString n | 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ} ≤
            2 * #{ζ : BitString n | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ} +
            #{ζ : BitString n | s J₁ ζ = -s J₄ ζ} := by omega
        exact_mod_cast hnat'
      have hpos : (0 : ℝ) < Fintype.card (BitString n) := by positivity
      calc (#{ζ : BitString n | 0 ≤ s J₁ ζ ∧ 0 ≤ -s J₄ ζ} : ℝ) / Fintype.card (BitString n)
          ≤ (2 * (#{ζ : BitString n | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ} : ℝ) +
              (#{ζ : BitString n | s J₁ ζ = -s J₄ ζ} : ℝ)) / Fintype.card (BitString n) := by gcongr
        _ = 2 * ((#{ζ : BitString n | 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ} : ℝ) /
              Fintype.card (BitString n)) +
            (#{ζ : BitString n | s J₁ ζ = -s J₄ ζ} : ℝ) / Fintype.card (BitString n) := by ring
    linarith
  have hsqrt_ge : (16 : ℝ) ≤ Real.sqrt (((J₁ ∪ J₄).card : ℝ) + 1) := by
    have h256 : (256 : ℝ) ≤ ((J₁ ∪ J₄).card : ℝ) + 1 := by
      rw [card_union_of_disjoint h14, hc1, hc4]
      have : 256 ≤ J₃.card + J₃.card + 1 := by omega
      exact_mod_cast this
    calc (16 : ℝ) = Real.sqrt 256 := by
            rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (((J₁ ∪ J₄).card : ℝ) + 1) := Real.sqrt_le_sqrt h256
  have hinv_le : 1 / Real.sqrt (((J₁ ∪ J₄).card : ℝ) + 1) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) hsqrt_ge
  have hmono : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
      {ζ | 0 ≤ s J₃ ζ ∧ 0 ≤ s J₁ ζ ∧ s J₁ ζ < -s J₄ ζ}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {ζ | decide (0 ≤ s (J₁ ∪ J₃) ζ) ≠ decide (0 ≤ s (J₁ ∪ J₄) ζ)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  have h3 := half_le_rademacher_sum_nonneg_prob J₃
  nlinarith

/-- **Claim 3 (`claim:prob-no-function-makes-4-tuple-violating`)**: for sufficiently large `n`,
every good 4-tuple `w` is violating for `g_{0^n, ζs, a}` with probability at least `0.1245`
(and hence at least `0.124`; `sections/Boolean-lower-bound.tex:222-227, 265-303`). -/
theorem prob_good_four_tuple_violating_strong :
    ∀ᶠ n : ℕ in atTop,
      ∀ w : Fin 4 → BitString n, IsGoodFourTuple (radiusParam n) w →
        (0.1245 : ℝ) ≤
          (((Cslib.Probability.PMF.uniformOfFintype (Fin (hyperplaneParam n) → BitString n)).bind
            fun ζs => (Cslib.Probability.PMF.uniformOfFintype
              (BitString (hyperplaneParam n) → Bool)).map fun a => (ζs, a)).toOuterMeasure
            {p | IsViolatingFourTuple (radiusParam n)
              (noFunction (zeroBitString n) p.1 p.2 (radiusParam n)) w}).toReal := by
  classical
  have ht_lim : Tendsto (fun n : ℕ => (6 : ℝ) * (31 / 32 : ℝ) ^ (hyperplaneParam n)) atTop (𝓝 0)
    := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 31 / 32)
      (by norm_num : (31 / 32 : ℝ) < 1)).comp tendsto_hyperplaneParam_atTop
    simpa [mul_zero] using hpow.const_mul (6 : ℝ)
  have h256 : ∀ᶠ n : ℕ in atTop, 256 ≤ radiusParam n := by
    have hdiv : Tendsto (fun x : ℝ => (Real.logb 2 x) ^ 2 / x) atTop (𝓝 0) := by
      have hhalf := tendsto_logb_two_div_rpow_zero (a := (0.5 : ℝ)) (by norm_num)
      have hsq : Tendsto (fun x : ℝ =>
          (Real.logb 2 x / x ^ (0.5 : ℝ)) * (Real.logb 2 x / x ^ (0.5 : ℝ))) atTop (𝓝 0) := by
        simpa [zero_mul] using hhalf.mul hhalf
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_mul_div_comm, ← sq, ← Real.rpow_add hx]; norm_num
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.logb 2 x) ^ 2 / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hx; positivity
    have hinv := (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv hpos)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [hinv.eventually_ge_atTop 512, eventually_radiusParam_ge_half_delta_mul,
      eventually_ge_atTop 2] with n h512 hhalf _
    have : (256 : ℝ) ≤ (radiusParam n : ℝ) := by
      dsimp only [Function.comp_apply, Pi.inv_apply] at h512
      have hEq : deltaParam n * (n : ℝ) = ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ))⁻¹ := by
        rw [deltaParam_eq_inv_logb_sq]; field_simp
      linarith
    exact_mod_cast this
  filter_upwards [eventually_radiusParam_bounds, h256,
    ht_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.004))] with n hrb hr256 htail
  intro w hw
  set r := radiusParam n
  set t := hyperplaneParam n
  have hr_even : Even r := radiusParam_even n
  -- First, bound the collision probability for any two distinct indices `p, q : Fin 4`.
  have hpair_sep : ∀ (p q : Fin 4), p ≠ q →
      ((Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).toOuterMeasure
        {ζs | partitionIndex (zeroBitString n) ζs (w p) =
              partitionIndex (zeroBitString n) ζs (w q)}).toReal ≤ (31 / 32 : ℝ) ^ t := by
    intro p q hpq
    -- Single-hyperplane separation probability is at least `1 / 32`.
    have hsingle : (1 / 32 : ℝ) ≤
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | decide (0 ≤ rademacherDot ζ (w p)) ≠ decide (0 ≤
            rademacherDot ζ (w q))}).toReal := by
      rcases hw with ⟨J₁, J₂, J₃, J₄, hc1, hc2, hc3, hc4, h12, h13, h14, h23, h24, h34,
        h0, h1, h2, h3⟩
      have hdot (A B : Finset (Fin n)) (x : BitString n) (hx : ∀ j, x j = decide (j ∈ A ∪ B))
          (ζ : BitString n) :
          rademacherDot ζ x = ∑ j ∈ A ∪ B, (if ζ j then (1 : ℤ) else -1) := by
        rw [rademacherDot_eq_sum]
        simp only [hx]
        rw [← sum_filter]
        refine sum_congr (by ext j; simp) fun j _ => rfl
      have hdot_idx : ∀ (i : Fin 4) (ζ : BitString n),
          rademacherDot ζ (w i) =
            match i with
            | 0 => ∑ j ∈ J₁ ∪ J₃, (if ζ j then (1 : ℤ) else -1)
            | 1 => ∑ j ∈ J₁ ∪ J₄, (if ζ j then (1 : ℤ) else -1)
            | 2 => ∑ j ∈ J₂ ∪ J₃, (if ζ j then (1 : ℤ) else -1)
            | 3 => ∑ j ∈ J₂ ∪ J₄, (if ζ j then (1 : ℤ) else -1) := by
        intro i ζ
        fin_cases i
        · exact hdot J₁ J₃ (w 0) h0 ζ
        · exact hdot J₁ J₄ (w 1) h1 ζ
        · exact hdot J₂ J₃ (w 2) h2 ζ
        · exact hdot J₂ J₄ (w 3) h3 ζ
      have hm128 : 128 ≤ J₃.card := by omega
      have hcard_u : ∀ (A B : Finset (Fin n)), Disjoint A B → A.card = r / 2 → B.card = r / 2 →
          2 ≤ (A ∪ B).card := fun A B hAB hA hB => by
        rw [card_union_of_disjoint hAB, hA, hB]; omega
      have hsym_sep : ∀ (A B : Finset (Fin n)),
          ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
            {ζ | decide (0 ≤ ∑ j ∈ A, (if ζ j then (1 : ℤ) else -1)) ≠
                 decide (0 ≤ ∑ j ∈ B, (if ζ j then (1 : ℤ) else -1))}).toReal =
          ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
            {ζ | decide (0 ≤ ∑ j ∈ B, (if ζ j then (1 : ℤ) else -1)) ≠
                 decide (0 ≤ ∑ j ∈ A, (if ζ j then (1 : ℤ) else -1))}).toReal := by
        intro A B; congr 2; ext ζ; simp [iff_comm]
      fin_cases p <;> fin_cases q <;> simp at hpq
      · simp_rw [hdot_idx]
        exact rademacher_overlap_sep_prob h13 h14 h34 (hc1.trans hc3.symm)
          (hc4.trans hc3.symm) hm128
      · simp_rw [hdot_idx, union_comm J₁ J₃, union_comm J₂ J₃]
        exact rademacher_overlap_sep_prob h13.symm h23.symm h12 (hc3.trans hc1.symm)
          (hc2.trans hc1.symm) (by omega)
      · simp_rw [hdot_idx]
        have hdisj03 : Disjoint (J₁ ∪ J₃) (J₂ ∪ J₄) :=
          disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h12, h14⟩,
            disjoint_union_right.2 ⟨h23.symm, h34⟩⟩
        exact (by norm_num : (1 / 32 : ℝ) ≤ 1 / 3).trans
          (rademacher_disjoint_sep_prob hdisj03 (hcard_u _ _ h13 hc1 hc3) (hcard_u _ _ h24 hc2 hc4))
      · simp_rw [hdot_idx]
        rw [hsym_sep]
        exact rademacher_overlap_sep_prob h13 h14 h34 (hc1.trans hc3.symm)
          (hc4.trans hc3.symm) hm128
      · simp_rw [hdot_idx]
        have hdisj12 : Disjoint (J₁ ∪ J₄) (J₂ ∪ J₃) :=
          disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h12, h13⟩,
            disjoint_union_right.2 ⟨h24.symm, h34.symm⟩⟩
        exact (by norm_num : (1 / 32 : ℝ) ≤ 1 / 3).trans
          (rademacher_disjoint_sep_prob hdisj12 (hcard_u _ _ h14 hc1 hc4) (hcard_u _ _ h23 hc2 hc3))
      · simp_rw [hdot_idx, union_comm J₁ J₄, union_comm J₂ J₄]
        exact rademacher_overlap_sep_prob h14.symm h24.symm h12 (hc4.trans hc1.symm)
          (hc2.trans hc1.symm) (by omega)
      · simp_rw [hdot_idx, union_comm J₂ J₃, union_comm J₁ J₃]
        rw [hsym_sep]
        exact rademacher_overlap_sep_prob h13.symm h23.symm h12 (hc3.trans hc1.symm)
          (hc2.trans hc1.symm) (by omega)
      · simp_rw [hdot_idx]
        rw [hsym_sep]
        have hdisj12 : Disjoint (J₁ ∪ J₄) (J₂ ∪ J₃) :=
          disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h12, h13⟩,
            disjoint_union_right.2 ⟨h24.symm, h34.symm⟩⟩
        exact (by norm_num : (1 / 32 : ℝ) ≤ 1 / 3).trans
          (rademacher_disjoint_sep_prob hdisj12 (hcard_u _ _ h14 hc1 hc4) (hcard_u _ _ h23 hc2 hc3))
      · simp_rw [hdot_idx]
        exact rademacher_overlap_sep_prob h23 h24 h34 (hc2.trans hc3.symm)
          (hc4.trans hc3.symm) hm128
      · simp_rw [hdot_idx]
        rw [hsym_sep]
        have hdisj03 : Disjoint (J₁ ∪ J₃) (J₂ ∪ J₄) :=
          disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h12, h14⟩,
            disjoint_union_right.2 ⟨h23.symm, h34⟩⟩
        exact (by norm_num : (1 / 32 : ℝ) ≤ 1 / 3).trans
          (rademacher_disjoint_sep_prob hdisj03 (hcard_u _ _ h13 hc1 hc3) (hcard_u _ _ h24 hc2 hc4))
      · simp_rw [hdot_idx, union_comm J₂ J₄, union_comm J₁ J₄]
        rw [hsym_sep]
        exact rademacher_overlap_sep_prob h14.symm h24.symm h12 (hc4.trans hc1.symm)
          (hc2.trans hc1.symm) (by omega)
      · simp_rw [hdot_idx]
        rw [hsym_sep]
        exact rademacher_overlap_sep_prob h23 h24 h34 (hc2.trans hc3.symm)
          (hc4.trans hc3.symm) hm128
    -- Now use independence across the `t` hyperplanes.
    let E : Finset (BitString n) := univ.filter fun ζ =>
      decide (0 ≤ rademacherDot ζ (w p)) = decide (0 ≤ rademacherDot ζ (w q))
    have hE_le : (E.card : ℝ) / (Fintype.card (BitString n) : ℝ) ≤ 31 / 32 := by
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (Cslib.Probability.PMF.uniformOfFintype (BitString n))
        {ζ | decide (0 ≤ rademacherDot ζ (w p)) ≠ decide (0 ≤ rademacherDot ζ (w q))}
      have hcompl_eq : {ζ : BitString n | decide (0 ≤ rademacherDot ζ (w p)) ≠
          decide (0 ≤ rademacherDot ζ (w q))}ᶜ = {ζ | ζ ∈ E} := by
        ext ζ; simp [E]
      have hE_prob : ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {ζ | ζ ∈ E}).toReal = (E.card : ℝ) / (Fintype.card (BitString n) : ℝ) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
        simp only [Set.mem_ofPred_eq, filter_mem_eq_inter, univ_inter]
      rw [hcompl_eq, hE_prob] at hadd
      linarith
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.mem_ofPred_eq]
    have hfilt_eq : (univ.filter fun ζs : Fin t → BitString n =>
        partitionIndex (zeroBitString n) ζs (w p) =
          partitionIndex (zeroBitString n) ζs (w q)) =
        Fintype.piFinset fun _ : Fin t => E := by
      ext ζs
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, E, funext_iff,
        partitionIndex_apply, xorBitString_zero_right]
    rw [hfilt_eq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hE_le t
  -- Union bound over the 6 pairs `(p, q)` with `p < q`.
  let distinctEvent : Set (Fin t → BitString n) :=
    {ζs | Function.Injective fun i : Fin 4 => partitionIndex (zeroBitString n) ζs (w i)}
  have hdistinct_prob : 1 - (6 : ℝ) * (31 / 32 : ℝ) ^ t ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).toOuterMeasure
        distinctEvent).toReal := by
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)) distinctEvent
    have hbad : ((Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).toOuterMeasure
        distinctEventᶜ).toReal ≤ (6 : ℝ) * (31 / 32 : ℝ) ^ t := by
      let pairs : Finset (Fin 4 × Fin 4) := univ.filter fun pq => pq.1 < pq.2
      have hpairs_card : pairs.card = 6 := by decide
      have hsub : distinctEventᶜ ⊆
          ⋃ pq ∈ pairs, {ζs | partitionIndex (zeroBitString n) ζs (w pq.1) =
            partitionIndex (zeroBitString n) ζs (w pq.2)} := by
        intro ζs hζs
        simp only [Set.mem_compl_iff, distinctEvent, Set.mem_ofPred_eq, Function.Injective,
          not_forall] at hζs
        rcases hζs with ⟨p, q, heq, hpq⟩
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, pairs, mem_filter, mem_univ, true_and]
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact ⟨(p, q), hlt, heq⟩
        · exact ⟨(q, p), hgt, heq.symm⟩
      have hle_enn : (Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).toOuterMeasure
          distinctEventᶜ ≤
          ∑ pq ∈ pairs, (Cslib.Probability.PMF.uniformOfFintype (Fin t →
            BitString n)).toOuterMeasure
            {ζs | partitionIndex (zeroBitString n) ζs (w pq.1) =
              partitionIndex (zeroBitString n) ζs (w pq.2)} :=
        (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
      have hle_real := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ =>
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle_enn
      rw [ENNReal.toReal_sum (fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        at hle_real
      refine hle_real.trans ?_
      calc ∑ pq ∈ pairs, ((Cslib.Probability.PMF.uniformOfFintype (Fin t →
        BitString n)).toOuterMeasure
              {ζs | partitionIndex (zeroBitString n) ζs (w pq.1) =
                partitionIndex (zeroBitString n) ζs (w pq.2)}).toReal
          ≤ ∑ _pq ∈ pairs, (31 / 32 : ℝ) ^ t :=
            sum_le_sum fun pq hpq => hpair_sep pq.1 pq.2 (ne_of_lt (mem_filter.1 hpq).2)
        _ = (6 : ℝ) * (31 / 32 : ℝ) ^ t := by rw [sum_const, hpairs_card, nsmul_eq_mul]; norm_num
    linarith
  -- Conditioned on `distinctEvent`, the 4 bits `a (b_i)` are independent uniform, so violating prob
  -- = 1/8.
  have hcond : ∀ ζs ∈ distinctEvent,
      ((Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)).toOuterMeasure
        {a | IsViolatingFourTuple r (noFunction (zeroBitString n) ζs a r) w}).toReal = 1 / 8 := by
    intro ζs hζs
    have hmem (i : Fin 4) : hammingDist (w i) (zeroBitString n) = r :=
      mem_hammingSphere.1 (goodFourTuple_mem_sphere hr_even hw i)
    have hval (a : BitString t → Bool) (i : Fin 4) :
        noFunction (zeroBitString n) ζs a r (w i) = a (partitionIndex (zeroBitString n) ζs (w i)) :=
      noFunction_of_eq (hmem i)
    let b : Fin 4 → BitString t := fun i => partitionIndex (zeroBitString n) ζs (w i)
    have hb_inj : Function.Injective b := hζs
    let emb : Fin 4 ↪ BitString t := ⟨b, hb_inj⟩
    have hpull := Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Bool) emb
    have hset : {a : BitString t →
      Bool | IsViolatingFourTuple r (noFunction (zeroBitString n) ζs a r) w} =
        (fun a i => a (emb i)) ⁻¹' {c : Fin 4 → Bool | c 0 = c 3 ∧ c 1 = c 2 ∧ c 0 ≠ c 1} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, IsViolatingFourTuple, hw, true_and, hval,
        emb, Function.Embedding.coeFn_mk, b]
    rw [hset, ← PMF.toOuterMeasure_map_apply, hpull,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.mem_ofPred_eq]
    have hcard_c : (#{c : Fin 4 → Bool | c 0 = c 3 ∧ c 1 = c 2 ∧ c 0 ≠ c 1} : ℕ) = 2 := by decide
    have hcard_all : Fintype.card (Fin 4 → Bool) = 16 := by decide
    rw [hcard_c, hcard_all]; norm_num
  -- Combine via the product distribution formula.
  let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
  let Pa := Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)
  have hjoint : ((Pζ.bind fun ζs => Pa.map fun a => (ζs, a)).toOuterMeasure
      {p | IsViolatingFourTuple r (noFunction (zeroBitString n) p.1 p.2 r) w}).toReal =
      ∑ ζs, (Pζ ζs).toReal * (Pa.toOuterMeasure
        {a | IsViolatingFourTuple r (noFunction (zeroBitString n) ζs a r) w}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine sum_congr rfl fun ζs _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hmass : ((Pζ.bind fun ζs' => Pa.map fun a' => (ζs', a')) (ζs, a)).toReal =
        (Pζ ζs).toReal * (Pa a).toReal := by
      rw [PMF.bind_apply, tsum_eq_single ζs]
      · rw [PMF.map_apply, tsum_eq_single a]
        · simp [ENNReal.toReal_mul]
        · intro a' ha'; simp [Ne.symm ha']
      · intro ζs' hζs'
        rw [PMF.map_apply, tsum_eq_zero_iff.2 (fun a' => by simp [Ne.symm hζs']), mul_zero]
    simp only [Set.mem_ofPred_eq]
    split_ifs
    · exact hmass
    · simp
  rw [hjoint]
  calc ∑ ζs, (Pζ ζs).toReal * (Pa.toOuterMeasure
          {a | IsViolatingFourTuple r (noFunction (zeroBitString n) ζs a r) w}).toReal
      ≥ ∑ ζs, (Pζ ζs).toReal * (if ζs ∈ distinctEvent then (1 / 8 : ℝ) else 0) := by
        refine sum_le_sum fun ζs _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with h
        · rw [hcond ζs h]
        · exact ENNReal.toReal_nonneg
    _ = (Pζ.toOuterMeasure distinctEvent).toReal * (1 / 8) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, sum_mul]
        refine sum_congr rfl fun ζs _ => ?_
        split_ifs <;> ring
    _ ≥ (1 - (6 : ℝ) * (31 / 32 : ℝ) ^ t) * (1 / 8) := by gcongr
    _ ≥ 0.1245 := by linarith

/-- **Claim 3 (`claim:prob-no-function-makes-4-tuple-violating`)**: literal `0.124` form. -/
theorem prob_good_four_tuple_violating :
    ∀ᶠ n : ℕ in atTop,
      ∀ w : Fin 4 → BitString n, IsGoodFourTuple (radiusParam n) w →
        (0.124 : ℝ) ≤
          (((Cslib.Probability.PMF.uniformOfFintype (Fin (hyperplaneParam n) → BitString n)).bind
            fun ζs => (Cslib.Probability.PMF.uniformOfFintype
              (BitString (hyperplaneParam n) → Bool)).map fun a => (ζs, a)).toOuterMeasure
            {p | IsViolatingFourTuple (radiusParam n)
              (noFunction (zeroBitString n) p.1 p.2 (radiusParam n)) w}).toReal := by
  filter_upwards [prob_good_four_tuple_violating_strong] with n hn w hw
  linarith [hn w hw]

/-! ### Lemma 2: No-Distribution Is Relative-Error Far from Halfspaces
(`sections/Boolean-lower-bound.tex:161-165, 233-260`) -/

/-- Upper bound on the size of a Hamming ball of radius `r ≤ n / 4`:
`∑_{k ≤ r} C(n, k) ≤ 2 * C(n, r)` (`sections/Boolean-lower-bound.tex:253`). -/
theorem card_hammingBall_le_two_mul_choose {n r : ℕ} (hr : 4 * r ≤ n) :
    (hammingBall (zeroBitString n) r).card ≤ 2 * n.choose r := by
  rw [card_hammingBall]
  -- By induction on `r`, `∑_{k=0}^r C(n, k) ≤ 2 * C(n, r)` for `4 * r ≤ n` via `C(n, k) ≤ C(n, k+1)
  -- / 2`.
  have hstep : ∀ k, k < r → 2 * n.choose k ≤ n.choose (k + 1) := by
    intro k hk
    have hmul := Nat.choose_succ_right_eq n k
    -- `n.choose (k + 1) * (k + 1) = n.choose k * (n - k)`
    have hge : 2 * (k + 1) ≤ n - k := by omega
    have h1 : n.choose k * (2 * (k + 1)) ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ hge
    rw [← hmul] at h1
    have h2 : (2 * n.choose k) * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by linarith
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos k)
  have hgeom : ∀ m ≤ r, ∑ k ∈ range (m + 1), n.choose k ≤ 2 * n.choose m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [sum_range_succ]
        have h1 := ih (by omega)
        have h2 := hstep m (by omega)
        omega
  exact hgeom r le_rfl

/-- **Lemma 2 (`claim:no-LTF`)**: with probability at least `0.12`, a draw `g ~ D_no` satisfies
`reldist(g, LTF) ≥ farEpsilon` (`1 / 6400`), for all sufficiently large `n`
(`sections/Boolean-lower-bound.tex:161-165, 233-260`). -/
theorem prob_noDist_far_from_halfspace :
    ∀ᶠ n : ℕ in atTop,
      (0.12 : ℝ) ≤ ((noDist n (radiusParam n) (hyperplaneParam n)).toOuterMeasure
        {g | farEpsilon ≤ relDistToClass g IsHalfspace}).toReal := by
  classical
  filter_upwards [eventually_radiusParam_bounds, prob_good_four_tuple_violating_strong]
    with n hrb hviol
  set r := radiusParam n
  set t := hyperplaneParam n
  have hr_even : Even r := radiusParam_even n
  -- Step 1: By XOR invariance, the probability is independent of the center `z` (reduce to `z =
  -- 0^n`).
  let Pζ := Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)
  let Pa := Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)
  let Pζa := Pζ.bind fun ζs => Pa.map fun a => (ζs, a)
  have hzero_eq : ((noDist n r t).toOuterMeasure
      {g | farEpsilon ≤ relDistToClass g IsHalfspace}).toReal =
      (Pζa.toOuterMeasure
        {p | farEpsilon ≤
          relDistToClass (noFunction (zeroBitString n) p.1 p.2 r) IsHalfspace}).toReal := by
    let Pz := Cslib.Probability.PMF.uniformOfFintype (BitString n)
    have hno : noDist n r t = Pz.bind fun z => Pζa.map fun p => noFunction z p.1 p.2 r := by
      simp only [noDist_eq_bind, Pz, Pζa, Pζ, Pa, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    rw [hno]
    have hconst (z : BitString n) :
        ((Pζa.map fun p => noFunction z p.1 p.2 r).toOuterMeasure
          {g | farEpsilon ≤ relDistToClass g IsHalfspace}).toReal =
        (Pζa.toOuterMeasure
          {p | farEpsilon ≤
            relDistToClass (noFunction (zeroBitString n) p.1 p.2 r) IsHalfspace}).toReal := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 2; ext ⟨ζs, a⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have heq : relDistToClass (noFunction z ζs a r) IsHalfspace =
          relDistToClass (noFunction (zeroBitString n) ζs a r) IsHalfspace := by
        rw [← relDistToClass_isHalfspace_comp_xor (noFunction z ζs a r) z,
          noFunction_comp_xor, xorBitString_self]
      rw [heq]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hexpand : ∑ g : BitString n → Bool,
        (if g ∈ {g | farEpsilon ≤ relDistToClass g IsHalfspace} then
          ((Pz.bind fun z => Pζa.map fun p => noFunction z p.1 p.2 r) g).toReal else 0) =
        ∑ z : BitString n, (Pz z).toReal *
          ((Pζa.map fun p => noFunction z p.1 p.2 r).toOuterMeasure
            {g | farEpsilon ≤ relDistToClass g IsHalfspace}).toReal := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      split_ifs with hg
      · rw [Cslib.Probability.PMF.bind_apply_toReal]
      · simp
    rw [hexpand]
    simp_rw [hconst, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [hzero_eq]
  -- Step 2: Obtain the collection `H` of `≥ C(n, r) / 16` pairwise disjoint good 4-tuples.
  obtain ⟨H, hHgood, hHdisj, hHcard⟩ :=
    exists_disjoint_good_four_tuples (n := n) hr_even hrb.1 (by omega)
  have hH_pos : 0 < H.card := by
    have hc : 0 < n.choose r := Nat.choose_pos (by omega)
    omega
  -- Step 3: Expected number of violating 4-tuples in `H` is at least `0.1245 * H.card`.
  let Y (p : (Fin t → BitString n) × (BitString t → Bool)) : ℕ :=
    #{w ∈ H | IsViolatingFourTuple r (noFunction (zeroBitString n) p.1 p.2 r) w}
  have hEY : (0.1245 : ℝ) * (H.card : ℝ) ≤ ∑ p, (Pζa p).toReal * (Y p : ℝ) := by
    have hsum : ∑ p, (Pζa p).toReal * (Y p : ℝ) =
        ∑ w ∈ H, (Pζa.toOuterMeasure
          {p | IsViolatingFourTuple r (noFunction (zeroBitString n) p.1 p.2 r) w}).toReal := by
      simp only [Y, card_filter, Nat.cast_sum, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine sum_congr rfl fun p _ => ?_
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [hsum]
    calc (0.1245 : ℝ) * (H.card : ℝ) = ∑ _w ∈ H, (0.1245 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ H, (Pζa.toOuterMeasure
            {p | IsViolatingFourTuple r (noFunction (zeroBitString n) p.1 p.2 r) w}).toReal :=
            sum_le_sum fun w hw => hviol w (hHgood w hw)
  -- Step 4: Reverse Markov: `Pr[Y ≥ 0.005 * H.card] ≥ 0.12`.
  have hmarkov : (0.12 : ℝ) ≤
      (Pζa.toOuterMeasure {p | (0.005 : ℝ) * (H.card : ℝ) ≤ (Y p : ℝ)}).toReal := by
    set E := {p : (Fin t → BitString n) × (BitString t → Bool) |
      (0.005 : ℝ) * (H.card : ℝ) ≤ (Y p : ℝ)}
    have hupper : ∑ p, (Pζa p).toReal * (Y p : ℝ) ≤
        (Pζa.toOuterMeasure E).toReal * (H.card : ℝ) +
        (1 - (Pζa.toOuterMeasure E).toReal) * ((0.005 : ℝ) * (H.card : ℝ)) := by
      have hcompl : (Pζa.toOuterMeasure Eᶜ).toReal = 1 - (Pζa.toOuterMeasure E).toReal := by
        linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl Pζa E]
      rw [← hcompl, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      by_cases hp : p ∈ E
      · have hYc : (Y p : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast card_filter_le _ _
        have hnot : p ∉ Eᶜ := fun hc => hc hp
        simp only [hp, hnot, ↓reduceIte, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left hYc ENNReal.toReal_nonneg
      · have hYc : (Y p : ℝ) ≤ (0.005 : ℝ) * (H.card : ℝ) := by
          simp only [E, Set.mem_ofPred_eq, not_le] at hp; exact hp.le
        have hnot : p ∈ Eᶜ := hp
        simp only [hp, hnot, ↓reduceIte, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left hYc ENNReal.toReal_nonneg
    have hHposR : (0 : ℝ) < (H.card : ℝ) := by positivity
    nlinarith
  -- Step 5: Whenever `Y p ≥ 0.005 * H.card`, `relDistToClass ≥ 1 / 6400 = farEpsilon`.
  refine hmarkov.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun p hp => ?_))
  simp only [Set.mem_ofPred_eq] at hp ⊢
  have hneLTF : ∃ h : BitString n → Bool, IsHalfspace h :=
    ⟨fun _ => false, Cslib.Circuits.Boolean.WeightedThreshold.isLTF_const false⟩
  rw [le_relDistToClass_iff hneLTF]
  intro h hh
  rw [relDist_eq_div]
  have hham : (0.005 : ℝ) * (H.card : ℝ) ≤
    (hammingDist (noFunction (zeroBitString n) p.1 p.2 r) h : ℝ) := by
    refine hp.trans ?_
    exact_mod_cast card_disjoint_violating_le_hammingDist hh
      (H.filter fun w => IsViolatingFourTuple r (noFunction (zeroBitString n) p.1 p.2 r) w)
      (fun w hw w' hw' hne => hHdisj w (mem_filter.1 hw).1 w' (mem_filter.1 hw').1 hne)
      (fun w hw => (mem_filter.1 hw).2)
  have hsat_pos : (0 : ℝ) < ((satisfyingSet (noFunction (zeroBitString n) p.1 p.2 r)).card : ℝ)
    := by
    exact_mod_cast (Finset.card_pos.2 (noFunction_satisfyingSet_nonempty _ _ _ (by omega)))
  have hsat_le : ((satisfyingSet (noFunction (zeroBitString n) p.1 p.2 r)).card : ℝ) ≤
      2 * (n.choose r : ℝ) := by
    have h1 := card_le_card
      (noFunction_satisfyingSet_subset_hammingBall (zeroBitString n) p.1 p.2 r)
    have h2 := card_hammingBall_le_two_mul_choose (n := n) (r := r) (by omega)
    exact_mod_cast (h1.trans h2)
  have hchoose_le : (n.choose r : ℝ) ≤ 16 * (H.card : ℝ) := by exact_mod_cast hHcard
  rw [le_div_iff₀ hsat_pos]
  unfold farEpsilon
  nlinarith

end Papers.arxiv_2511_06171
