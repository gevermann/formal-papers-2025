module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzie Fontenot, Iris Nguyen, and Cody
   Olsen, "A Classification of Winning Sets of Cops in \mathbb{Z}^n", arXiv:2509.03464
   (2025-09-03), https://arxiv.org/abs/2509.03464. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03464.Defs

/-!
# Coordinate Matching and $\ell_1$-Cone Capture on $\mathbb{Z}^n$

This module establishes symmetry, translation-invariance, and reindexing lemmas for the
coordinate-matching predicates (`CoordinateMatchedAlong`, `CoordinateMatched`, `IsMatchedAlong`)
and proves the $\ell_1$-cone coordinate-matching capture theorems on $\mathbb{Z}^n$ from
Fontenot, Nguyen, and Olsen (`arXiv:2509.03464`).
-/

public section

namespace Papers.arxiv_2509_03464

open Combinatorics.Grid

/-! ### Coordinate Matching Predicates -/

section CoordinateMatching

/-- Equal lattice points are coordinate matched along every axis `i`. -/
lemma coordinateMatchedAlong_of_eq {n : ℕ} (i : Fin n) {c r : Fin n → ℤ} (h : c = r) :
    CoordinateMatchedAlong i c r :=
  fun _ _ ↦ by rw [h]

/-- Symmetry of `CoordinateMatchedAlong` between cop and robber positions. -/
lemma coordinateMatchedAlong_comm {n : ℕ} {i : Fin n} {c r : Fin n → ℤ} :
    CoordinateMatchedAlong i c r ↔ CoordinateMatchedAlong i r c := by
  simp only [coordinateMatchedAlong_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm

/-- Left translation invariance of `CoordinateMatchedAlong`. -/
lemma coordinateMatchedAlong_add_left {n : ℕ} {i : Fin n} (t c r : Fin n → ℤ) :
    CoordinateMatchedAlong i (t + c) (t + r) ↔ CoordinateMatchedAlong i c r := by
  simp only [coordinateMatchedAlong_iff, Pi.add_apply, add_right_inj]

/-- Right translation invariance of `CoordinateMatchedAlong`. -/
lemma coordinateMatchedAlong_add_right {n : ℕ} {i : Fin n} (c r t : Fin n → ℤ) :
    CoordinateMatchedAlong i (c + t) (r + t) ↔ CoordinateMatchedAlong i c r := by
  simp only [coordinateMatchedAlong_iff, Pi.add_apply, add_left_inj]

/-- Right shift invariance of `CoordinateMatchedAlong`. -/
lemma coordinateMatchedAlong_sub_right {n : ℕ} {i : Fin n} (c r t : Fin n → ℤ) :
    CoordinateMatchedAlong i (c - t) (r - t) ↔ CoordinateMatchedAlong i c r := by
  simp only [coordinateMatchedAlong_iff, Pi.sub_apply, sub_left_inj]

/-- Negation invariance of `CoordinateMatchedAlong`. -/
lemma coordinateMatchedAlong_neg {n : ℕ} {i : Fin n} (c r : Fin n → ℤ) :
    CoordinateMatchedAlong i (-c) (-r) ↔ CoordinateMatchedAlong i c r := by
  simp only [coordinateMatchedAlong_iff, Pi.neg_apply, neg_inj]

/-- Symmetry of `CoordinateMatched` between cop and robber positions. -/
lemma coordinateMatched_comm {n : ℕ} {c r : Fin n → ℤ} :
    CoordinateMatched c r ↔ CoordinateMatched r c := by
  simp only [coordinateMatched_iff, coordinateMatchedAlong_comm]

/-- Left translation invariance of `CoordinateMatched`. -/
lemma coordinateMatched_add_left {n : ℕ} (t c r : Fin n → ℤ) :
    CoordinateMatched (t + c) (t + r) ↔ CoordinateMatched c r := by
  simp only [coordinateMatched_iff, coordinateMatchedAlong_add_left]

/-- Right translation invariance of `CoordinateMatched`. -/
lemma coordinateMatched_add_right {n : ℕ} (c r t : Fin n → ℤ) :
    CoordinateMatched (c + t) (r + t) ↔ CoordinateMatched c r := by
  simp only [coordinateMatched_iff, coordinateMatchedAlong_add_right]

/-- Right shift invariance of `CoordinateMatched`. -/
lemma coordinateMatched_sub_right {n : ℕ} (c r t : Fin n → ℤ) :
    CoordinateMatched (c - t) (r - t) ↔ CoordinateMatched c r := by
  simp only [coordinateMatched_iff, coordinateMatchedAlong_sub_right]

/-- Negation invariance of `CoordinateMatched`. -/
lemma coordinateMatched_neg {n : ℕ} (c r : Fin n → ℤ) :
    CoordinateMatched (-c) (-r) ↔ CoordinateMatched c r := by
  simp only [coordinateMatched_iff, coordinateMatchedAlong_neg]

/-- Left translation invariance of `IsMatchedAlong`. -/
lemma isMatchedAlong_add_left {n : ℕ} {ι : Type*} (t : Fin n → ℤ) (c : ι → Fin n → ℤ)
    (r : Fin n → ℤ) (i : Fin n) :
    IsMatchedAlong (fun a ↦ t + c a) (t + r) i ↔ IsMatchedAlong c r i := by
  simp only [isMatchedAlong_iff, coordinateMatchedAlong_add_left, Pi.add_apply, add_le_add_iff_left]

/-- Right translation invariance of `IsMatchedAlong`. -/
lemma isMatchedAlong_add_right {n : ℕ} {ι : Type*} (c : ι → Fin n → ℤ) (r t : Fin n → ℤ)
    (i : Fin n) :
    IsMatchedAlong (fun a ↦ c a + t) (r + t) i ↔ IsMatchedAlong c r i := by
  simp only [isMatchedAlong_iff, coordinateMatchedAlong_add_right, Pi.add_apply,
    add_le_add_iff_right]

/-- Right shift invariance of `IsMatchedAlong`. -/
lemma isMatchedAlong_sub_right {n : ℕ} {ι : Type*} (c : ι → Fin n → ℤ) (r t : Fin n → ℤ)
    (i : Fin n) :
    IsMatchedAlong (fun a ↦ c a - t) (r - t) i ↔ IsMatchedAlong c r i := by
  simp only [isMatchedAlong_iff, coordinateMatchedAlong_sub_right, Pi.sub_apply,
    sub_le_sub_iff_right]

/-- Negation invariance of `IsMatchedAlong`, swapping the upper and lower bracketing cops. -/
lemma isMatchedAlong_neg {n : ℕ} {ι : Type*} (c : ι → Fin n → ℤ) (r : Fin n → ℤ) (i : Fin n) :
    IsMatchedAlong (-c) (-r) i ↔ IsMatchedAlong c r i := by
  simp only [isMatchedAlong_iff, Pi.neg_apply, coordinateMatchedAlong_neg, neg_le_neg_iff]
  exact ⟨fun ⟨a, b, ha, hb, h1, h2⟩ ↦ ⟨b, a, hb, ha, h2, h1⟩,
    fun ⟨a, b, ha, hb, h1, h2⟩ ↦ ⟨b, a, hb, ha, h2, h1⟩⟩

/-- Reindexing a cop configuration along `f : ι' → ι` preserves `IsMatchedAlong`. -/
lemma isMatchedAlong_comp {n : ℕ} {ι ι' : Type*} {c : ι → Fin n → ℤ} {r : Fin n → ℤ}
    {i : Fin n} (f : ι' → ι) (h : IsMatchedAlong (c ∘ f) r i) : IsMatchedAlong c r i := by
  obtain ⟨a, b, ha, hb, h1, h2⟩ := h
  exact ⟨f a, f b, ha, hb, h1, h2⟩

end CoordinateMatching

/-! ### $\ell_1$-Cone Coordinate-Matching Capture Engine -/

section L1ConeCapture

/-- `InL1Cone` depends only on the difference `c - r`. -/
lemma inL1Cone_sub {n : ℕ} {i : Fin n} {pos : Bool} (c r : Fin n → ℤ) :
    InL1Cone i pos (c - r) 0 ↔ InL1Cone i pos c r := by
  cases pos <;> simp

/-- Right translation invariance of `InL1Cone`. -/
@[simp, grind =]
lemma inL1Cone_add_right {n : ℕ} {i : Fin n} {pos : Bool} (c r t : Fin n → ℤ) :
    InL1Cone i pos (c + t) (r + t) ↔ InL1Cone i pos c r := by
  cases pos <;> simp

/-- Right shift invariance of `InL1Cone`. -/
@[simp, grind =]
lemma inL1Cone_sub_right {n : ℕ} {i : Fin n} {pos : Bool} (c r t : Fin n → ℤ) :
    InL1Cone i pos (c - t) (r - t) ↔ InL1Cone i pos c r := by
  cases pos <;> simp

/-- Negation reverses the sign orientation of `InL1Cone`. -/
@[simp, grind =]
lemma inL1Cone_neg_iff {n : ℕ} {i : Fin n} {pos : Bool} (c r : Fin n → ℤ) :
    InL1Cone i pos (-c) (-r) ↔ InL1Cone i (!pos) c r := by
  cases pos <;>
    · simp only [Bool.not_false, Bool.not_true, inL1Cone_false_iff, inL1Cone_true_iff, Pi.neg_apply]
      refine iff_of_eq (congrArg₂ (· ≤ ·) ?_ (by ring))
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show -c j - -r j = -(c j - r j) by ring, Int.natAbs_neg]

/-- Strict $\ell_1$-cone containment implies `InL1Cone`. -/
lemma inL1Cone_of_strict {n : ℕ} {i : Fin n} {pos : Bool} {c r : Fin n → ℤ}
    (h : if pos then
      (∑ j ∈ Finset.univ.erase i, ((c j - r j).natAbs : ℤ)) < c i - r i
    else
      (∑ j ∈ Finset.univ.erase i, ((c j - r j).natAbs : ℤ)) < r i - c i) :
    InL1Cone i pos c r := by
  cases pos
  · exact inL1Cone_false_iff.mpr (le_of_lt (by simpa using h))
  · exact inL1Cone_true_iff.mpr (le_of_lt (by simpa using h))

/-- A cop in the positive or negative $\ell_1$-cone along `i` that is coordinate matched along
`i` sits on the corresponding side of `r i`. -/
lemma inL1Cone_to_coordinateMatchedAlong_order {n : ℕ} {i : Fin n} {pos : Bool}
    {c r : Fin n → ℤ} (hcone : InL1Cone i pos c r) (hmatch : CoordinateMatchedAlong i c r) :
    if pos then r i ≤ c i else c i ≤ r i := by
  have hsum0 : (∑ j ∈ Finset.univ.erase i, ((c j - r j).natAbs : ℤ)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hmatch j (Finset.ne_of_mem_erase hj), sub_self, Int.natAbs_zero, Nat.cast_zero]
  cases pos
  · rw [inL1Cone_false_iff, hsum0] at hcone
    simpa using sub_nonneg.mp hcone
  · rw [inL1Cone_true_iff, hsum0] at hcone
    simpa using sub_nonneg.mp hcone

private lemma inL1Cone_self {n : ℕ} (i : Fin n) (pos : Bool) (r : Fin n → ℤ) :
    InL1Cone i pos r r := by
  cases pos <;> simp

private lemma adj_add_intAxisPoint {n : ℕ} (x : Fin n → ℤ) (i : Fin n) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    (SimpleGraph.intLatticeGraph n).Adj x (x + intAxisPoint n i s) := by
  rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def]
  have hnorm : intL1Norm (-intAxisPoint n i s) = 1 := by
    rw [intL1Norm_neg, intL1Norm_intAxisPoint]
    rcases hs with rfl | rfl <;> rfl
  simpa [sub_add_cancel_left] using hnorm

private lemma intL1Dist_split_erase {n : ℕ} (i : Fin n) (x y : Fin n → ℤ) :
    (intL1Dist x y : ℤ) =
      ((x i - y i).natAbs : ℤ) + ∑ j ∈ Finset.univ.erase i, ((x j - y j).natAbs : ℤ) := by
  rw [natCast_intL1Dist,
    ← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ |x j - y j|) (Finset.mem_univ i)]
  simp only [Int.natCast_natAbs]

private lemma erase_sum_step_other {n : ℕ} {i j : Fin n} (hji : j ≠ i) {x r r' : Fin n → ℤ}
    (hjne : x j ≠ r j) (hr'_other : ∀ k : Fin n, k ≠ i → r' k = r k) :
    let t : ℤ := if x j < r j then 1 else -1
    let x' : Fin n → ℤ := x + intAxisPoint n j t
    ∑ k ∈ Finset.univ.erase i, ((x' k - r' k).natAbs : ℤ) =
      (∑ k ∈ Finset.univ.erase i, ((x k - r k).natAbs : ℤ)) - 1 := by
  intro t x'
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hjmem,
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ ((x k - r k).natAbs : ℤ)) hjmem]
  have htail : ∑ k ∈ (Finset.univ.erase i).erase j, ((x' k - r' k).natAbs : ℤ) =
      ∑ k ∈ (Finset.univ.erase i).erase j, ((x k - r k).natAbs : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      simp [x', hkj, hr'_other k hki]
  have hhead : ((x' j - r' j).natAbs : ℤ) = ((x j - r j).natAbs : ℤ) - 1 := by
    simp only [x', Pi.add_apply, intAxisPoint_apply_self, hr'_other j hji, t]
    split_ifs <;> omega
  rw [htail, hhead]
  ring

private lemma inL1Cone_step_same_robber {n : ℕ} {i : Fin n} {pos : Bool} {x r : Fin n → ℤ}
    (hcone : InL1Cone i pos x r) (hne : x ≠ r) :
    ∃ x' : Fin n → ℤ, (SimpleGraph.intLatticeGraph n).Adj x x' ∧
      InL1Cone i pos x' r ∧ intL1Dist x' r + 1 = intL1Dist x r := by
  classical
  by_cases hother : ∃ j : Fin n, j ≠ i ∧ x j ≠ r j
  · obtain ⟨j, hji, hjne⟩ := hother
    let s : ℤ := if x j < r j then 1 else -1
    let x' : Fin n → ℤ := x + intAxisPoint n j s
    have hrest := erase_sum_step_other hji hjne (fun _ _ ↦ rfl)
    refine ⟨x', adj_add_intAxisPoint x j s (by dsimp [s]; split_ifs <;> simp), ?_, ?_⟩
    · have hxi : x' i = x i := by simp [x', hji.symm]
      cases pos
      · rw [inL1Cone_false_iff, hrest, hxi]; rw [inL1Cone_false_iff] at hcone; omega
      · rw [inL1Cone_true_iff, hrest, hxi]; rw [inL1Cone_true_iff] at hcone; omega
    · have hcast : (intL1Dist x' r : ℤ) + 1 = (intL1Dist x r : ℤ) := by
        rw [intL1Dist_split_erase j x' r, intL1Dist_split_erase j x r]
        have htail : ∑ k ∈ Finset.univ.erase j, ((x' k - r k).natAbs : ℤ) =
            ∑ k ∈ Finset.univ.erase j, ((x k - r k).natAbs : ℤ) :=
          Finset.sum_congr rfl fun k hk ↦ by simp [x', Finset.ne_of_mem_erase hk]
        have hhead : ((x' j - r j).natAbs : ℤ) + 1 = ((x j - r j).natAbs : ℤ) := by
          simp only [x', Pi.add_apply, intAxisPoint_apply_self, s]; split_ifs <;> omega
        omega
      omega
  · push Not at hother
    have hxi_ne : x i ≠ r i := fun heqi ↦
      hne (funext fun k ↦ if hki : k = i then hki ▸ heqi else hother k hki)
    have hsum0 : (∑ k ∈ Finset.univ.erase i, ((x k - r k).natAbs : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hother k (Finset.ne_of_mem_erase hk), sub_self, Int.natAbs_zero, Nat.cast_zero]
    let s : ℤ := if pos then -1 else 1
    let x' : Fin n → ℤ := x + intAxisPoint n i s
    have hsum0' : (∑ k ∈ Finset.univ.erase i, ((x' k - r k).natAbs : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        simp [x', hki, hother k hki]
    refine ⟨x', adj_add_intAxisPoint x i s (by dsimp [s]; split_ifs <;> simp), ?_, ?_⟩
    · cases pos
      · rw [inL1Cone_false_iff, hsum0']; rw [inL1Cone_false_iff, hsum0] at hcone
        simp only [x', Pi.add_apply, intAxisPoint_apply_self, s, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [inL1Cone_true_iff, hsum0']; rw [inL1Cone_true_iff, hsum0] at hcone
        simp only [x', Pi.add_apply, intAxisPoint_apply_self, s, ↓reduceIte]; omega
    · have hcast : (intL1Dist x' r : ℤ) + 1 = (intL1Dist x r : ℤ) := by
        rw [intL1Dist_split_erase i x' r, intL1Dist_split_erase i x r, hsum0', hsum0]
        cases pos
        · rw [inL1Cone_false_iff, hsum0] at hcone
          simp only [x', Pi.add_apply, intAxisPoint_apply_self, s, Bool.false_eq_true, ↓reduceIte]
          omega
        · rw [inL1Cone_true_iff, hsum0] at hcone
          simp only [x', Pi.add_apply, intAxisPoint_apply_self, s, ↓reduceIte]; omega
      omega

private lemma inL1Cone_step_head_robber {n : ℕ} {i₀ : Fin n} {b₀ : Bool} {s : ℤ}
    (hs : s = if b₀ then 1 else -1) {x r : Fin n → ℤ}
    (hcone : InL1Cone i₀ b₀ x r) (hne : x ≠ r) :
    let r' : Fin n → ℤ := r + intAxisPoint n i₀ s
    ∃ x' : Fin n → ℤ, (SimpleGraph.intLatticeGraph n).IsStepOrStay x x' ∧
      InL1Cone i₀ b₀ x' r' ∧ intL1Dist x' r' + 1 ≤ intL1Dist x r := by
  classical
  intro r'
  have hr'_other : ∀ k : Fin n, k ≠ i₀ → r' k = r k := fun k hki ↦ by simp [r', hki]
  by_cases hother : ∃ j : Fin n, j ≠ i₀ ∧ x j ≠ r j
  · obtain ⟨j, hji, hjne⟩ := hother
    let t : ℤ := if x j < r j then 1 else -1
    let x' : Fin n → ℤ := x + intAxisPoint n j t
    have hrest := erase_sum_step_other hji hjne hr'_other
    have hxi : x' i₀ = x i₀ := by simp [x', hji.symm]
    have hri : r' i₀ = r i₀ + s := by simp [r']
    refine ⟨x', .inr (adj_add_intAxisPoint x j t (by dsimp [t]; split_ifs <;> simp)), ?_, ?_⟩
    · cases b₀
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [inL1Cone_false_iff, hrest, hxi, hri, hs]; rw [inL1Cone_false_iff] at hcone; omega
      · simp only [↓reduceIte] at hs
        rw [inL1Cone_true_iff, hrest, hxi, hri, hs]; rw [inL1Cone_true_iff] at hcone; omega
    · have hcast : (intL1Dist x' r' : ℤ) + 2 = (intL1Dist x r : ℤ) := by
        rw [intL1Dist_split_erase i₀ x' r', intL1Dist_split_erase i₀ x r]
        have hjmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hpos_sum : 1 ≤ ∑ k ∈ Finset.univ.erase i₀, ((x k - r k).natAbs : ℤ) :=
          (show (1 : ℤ) ≤ ((x j - r j).natAbs : ℤ) by omega).trans (Finset.single_le_sum
            (f := fun k ↦ ((x k - r k).natAbs : ℤ)) (fun _ _ ↦ Nat.cast_nonneg _) hjmem)
        cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs
          rw [inL1Cone_false_iff] at hcone; rw [hrest, hxi, hri, hs]; omega
        · simp only [↓reduceIte] at hs
          rw [inL1Cone_true_iff] at hcone; rw [hrest, hxi, hri, hs]; omega
      omega
  · push Not at hother
    have hxi_ne : x i₀ ≠ r i₀ := fun heqi ↦
      hne (funext fun k ↦ if hki : k = i₀ then hki ▸ heqi else hother k hki)
    have hsum0 : (∑ k ∈ Finset.univ.erase i₀, ((x k - r k).natAbs : ℤ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hother k (Finset.ne_of_mem_erase hk), sub_self, Int.natAbs_zero, Nat.cast_zero]
    by_cases hcatch : x = r'
    · refine ⟨x, (SimpleGraph.intLatticeGraph n).isStepOrStay_refl x,
        hcatch ▸ inL1Cone_self i₀ b₀ r', ?_⟩
      rw [show intL1Dist x r' = 0 by rw [hcatch, intL1Dist_self], zero_add]
      exact Nat.pos_of_ne_zero fun h ↦ hne (intL1Dist_eq_zero_iff.mp h)
    · have hxi'_ne : x i₀ ≠ r' i₀ := fun heq ↦
        hcatch (funext fun k ↦ if hki : k = i₀ then hki ▸ heq else by simp [r', hki, hother k hki])
      let x' : Fin n → ℤ := x - intAxisPoint n i₀ s
      have hsum0' : (∑ k ∈ Finset.univ.erase i₀, ((x' k - r' k).natAbs : ℤ)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hki : k ≠ i₀ := Finset.ne_of_mem_erase hk
          simp [x', r', hki, hother k hki]
      have hadj : (SimpleGraph.intLatticeGraph n).Adj x x' := by
        rw [show x' = x + intAxisPoint n i₀ (-s) by rw [← intAxisPoint_neg]; rfl]
        exact adj_add_intAxisPoint x i₀ (-s) (by rcases b₀ <;> simp [hs])
      refine ⟨x', .inr hadj, ?_, ?_⟩
      · cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs
          rw [inL1Cone_false_iff, hsum0']; rw [inL1Cone_false_iff, hsum0] at hcone
          simp only [x', r', Pi.sub_apply, Pi.add_apply, intAxisPoint_apply_self, hs] at hxi'_ne ⊢
          omega
        · simp only [↓reduceIte] at hs
          rw [inL1Cone_true_iff, hsum0']; rw [inL1Cone_true_iff, hsum0] at hcone
          simp only [x', r', Pi.sub_apply, Pi.add_apply, intAxisPoint_apply_self, hs] at hxi'_ne ⊢
          omega
      · have hcast : (intL1Dist x' r' : ℤ) + 2 = (intL1Dist x r : ℤ) := by
          rw [intL1Dist_split_erase i₀ x' r', intL1Dist_split_erase i₀ x r, hsum0', hsum0]
          cases b₀
          · simp only [Bool.false_eq_true, ↓reduceIte] at hs
            rw [inL1Cone_false_iff, hsum0] at hcone
            simp only [x', r', Pi.sub_apply, Pi.add_apply, intAxisPoint_apply_self, hs] at hcone ⊢
            simp only [r', Pi.add_apply, intAxisPoint_apply_self, hs] at hxi'_ne
            omega
          · simp only [↓reduceIte] at hs
            rw [inL1Cone_true_iff, hsum0] at hcone
            simp only [x', r', Pi.sub_apply, Pi.add_apply, intAxisPoint_apply_self, hs] at hcone ⊢
            simp only [r', Pi.add_apply, intAxisPoint_apply_self, hs] at hxi'_ne
            omega
        omega

private lemma robberFirstCapturesIn_of_forall_inL1Cone_aux {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (c : Fin n × Bool → Fin n → ℤ) (r : Fin n → ℤ),
      (∀ p : Fin n × Bool, InL1Cone p.1 p.2 (c p) r) →
      (∑ p : Fin n × Bool, intL1Dist (c p) r) ≤ k →
      (SimpleGraph.intLatticeGraph n).RobberFirstCapturesIn k c r := by
  intro k
  induction k with
  | zero =>
    intro c r _ hk
    rw [SimpleGraph.robberFirstCapturesIn_zero_iff]
    let p₀ : Fin n × Bool := (⟨0, hn⟩, true)
    have hle : intL1Dist (c p₀) r ≤ ∑ p : Fin n × Bool, intL1Dist (c p) r :=
      Finset.single_le_sum (f := fun p ↦ intL1Dist (c p) r)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀)
    exact ⟨p₀, intL1Dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hle.trans hk))⟩
  | succ k ih =>
    intro c r hcone hk
    rw [SimpleGraph.robberFirstCapturesIn_succ_iff]
    by_cases hmem : r ∈ Set.range c
    · exact .inl hmem
    · refine .inr fun r' hr' ↦ ?_
      rw [SimpleGraph.isStepOrStay_iff] at hr'
      rcases hr' with rfl | hadj
      · let p₀ : Fin n × Bool := (⟨0, hn⟩, true)
        obtain ⟨x', hadj_x, hcone_x, hdist_x⟩ :=
          inL1Cone_step_same_robber (hcone p₀) fun h ↦ hmem ⟨p₀, h⟩
        let c' : Fin n × Bool → Fin n → ℤ := Function.update c p₀ x'
        refine ⟨c', fun p ↦ ?_, ih c' r (fun p ↦ ?_) ?_⟩
        · by_cases hp : p = p₀
          · subst hp; exact .inr (by simpa [c'] using hadj_x)
          · simp [c', hp]
        · by_cases hp : p = p₀
          · subst hp; simpa [c'] using hcone_x
          · simpa [c', hp] using hcone p
        · have hsum_eq : (∑ p : Fin n × Bool, intL1Dist (c' p) r) + 1 =
              ∑ p : Fin n × Bool, intL1Dist (c p) r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
              ← Finset.add_sum_erase Finset.univ (fun p ↦ intL1Dist (c p) r) (Finset.mem_univ p₀)]
            have htail : ∑ p ∈ Finset.univ.erase p₀, intL1Dist (c' p) r =
                ∑ p ∈ Finset.univ.erase p₀, intL1Dist (c p) r :=
              Finset.sum_congr rfl fun p hp ↦ by simp [c', Finset.ne_of_mem_erase hp]
            simp only [c', Function.update_self, htail]; omega
          omega
      · obtain ⟨i₀, heq_other, habs⟩ :=
          SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
        let s : ℤ := r' i₀ - r i₀
        have hs_cases : s = 1 ∨ s = -1 := by
          simp only [← Int.natCast_natAbs] at habs; dsimp [s]; omega
        have hr'_eq : r' = r + intAxisPoint n i₀ s := by
          ext j; by_cases hj : j = i₀
          · subst hj; simp [s]
          · simp [hj, heq_other j hj]
        let b₀ : Bool := decide (s = 1)
        have hs_b₀ : s = if b₀ then 1 else -1 := by rcases hs_cases with h1 | h1 <;> simp [b₀, h1]
        let p₁ : Fin n × Bool := (i₀, b₀)
        obtain ⟨x', hstep_x, hcone_x, hdist_x⟩ :=
          inL1Cone_step_head_robber hs_b₀ (hcone p₁) fun h ↦ hmem ⟨p₁, h⟩
        let c' : Fin n × Bool → Fin n → ℤ := fun p ↦
          if p = p₁ then x' else c p + intAxisPoint n i₀ s
        refine ⟨c', fun p ↦ ?_, ih c' r' (fun p ↦ ?_) ?_⟩
        · by_cases hp : p = p₁
          · subst hp; simpa [c'] using hstep_x
          · simpa [c', hp] using
              SimpleGraph.IsStepOrStay.of_adj (adj_add_intAxisPoint (c p) i₀ s hs_cases)
        · by_cases hp : p = p₁
          · subst hp; simpa [c', hr'_eq] using hcone_x
          · simpa [c', hp, hr'_eq, inL1Cone_add_right] using hcone p
        · have hsum_le : (∑ p : Fin n × Bool, intL1Dist (c' p) r') + 1 ≤
              ∑ p : Fin n × Bool, intL1Dist (c p) r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₁),
              ← Finset.add_sum_erase Finset.univ (fun p ↦ intL1Dist (c p) r) (Finset.mem_univ p₁)]
            have htail : ∑ p ∈ Finset.univ.erase p₁, intL1Dist (c' p) r' =
                ∑ p ∈ Finset.univ.erase p₁, intL1Dist (c p) r :=
              Finset.sum_congr rfl fun p hp ↦ by
                simp [c', Finset.ne_of_mem_erase hp, hr'_eq]
            have hhead : intL1Dist (c' p₁) r' + 1 ≤ intL1Dist (c p₁) r := by
              simpa [c', hr'_eq] using hdist_x
            omega
          omega

/-- **$\ell_1$-cone finite-horizon capture theorem**: for `1 ≤ n`, if `2n` cops indexed by
`Fin n × Bool` occupy the corresponding positive and negative $\ell_1$-cones around `r₀`, then they
force capture of the robber from `(c₀, r₀)` in at most `∑ p, intL1Dist (c₀ p) r₀` rounds. -/
theorem robberFirstCapturesIn_of_forall_inL1Cone {n : ℕ} (hn : 1 ≤ n)
    (c₀ : Fin n × Bool → Fin n → ℤ) (r₀ : Fin n → ℤ)
    (hcone : ∀ p : Fin n × Bool, InL1Cone p.1 p.2 (c₀ p) r₀) :
    (SimpleGraph.intLatticeGraph n).RobberFirstCapturesIn
      (∑ p : Fin n × Bool, intL1Dist (c₀ p) r₀) c₀ r₀ :=
  robberFirstCapturesIn_of_forall_inL1Cone_aux hn _ c₀ r₀ hcone le_rfl

/-- **$\ell_1$-cone inductive capture theorem**: for `1 ≤ n`, if `2n` cops indexed by
`Fin n × Bool` lie in the $\ell_1$-cones around `r₀`, then `(intLatticeGraph n).RobberFirstCaptures`
holds from `(c₀, r₀)`. -/
theorem robberFirstCaptures_of_forall_inL1Cone {n : ℕ} (hn : 1 ≤ n)
    (c₀ : Fin n × Bool → Fin n → ℤ) (r₀ : Fin n → ℤ)
    (hcone : ∀ p : Fin n × Bool, InL1Cone p.1 p.2 (c₀ p) r₀) :
    (SimpleGraph.intLatticeGraph n).RobberFirstCaptures c₀ r₀ :=
  (robberFirstCapturesIn_of_forall_inL1Cone hn c₀ r₀ hcone).to_robberFirstCaptures

/-- **$\ell_1$-cone causal strategy theorem**: for `1 ≤ n`, if for every robber starting position
`r₀ : Fin n → ℤ` there exists an injective selection `f : Fin n × Bool → ι` of `2n` cops from
`c₀ : ι → Fin n → ℤ` occupying the $\ell_1$-cones around `r₀`, then there exists a winning causal
cop strategy starting from `c₀`. -/
theorem exists_copStrategy_of_forall_inL1Cone {n : ℕ} {ι : Type*} (hn : 1 ≤ n)
    (c₀ : ι → Fin n → ℤ)
    (hcone : ∀ r₀ : Fin n → ℤ, ∃ f : Fin n × Bool → ι, Function.Injective f ∧
      ∀ p : Fin n × Bool, InL1Cone p.1 p.2 (c₀ (f p)) r₀) :
    ∃ σ : (SimpleGraph.intLatticeGraph n).CopStrategy c₀, σ.Wins := by
  refine SimpleGraph.exists_copStrategy_wins_of_forall_exists_in fun r₀ ↦ ?_
  obtain ⟨f, hf, hfc⟩ := hcone r₀
  exact ⟨_, (robberFirstCapturesIn_of_forall_inL1Cone hn (c₀ ∘ f) r₀ hfc).comp hf⟩

/-- Under the hypotheses of `exists_copStrategy_of_forall_inL1Cone`, `c₀` is a winning cop
configuration on `SimpleGraph.intLatticeGraph n`. -/
theorem isWinningCopConfig_of_forall_inL1Cone {n : ℕ} {ι : Type*} (hn : 1 ≤ n)
    (c₀ : ι → Fin n → ℤ)
    (hcone : ∀ r₀ : Fin n → ℤ, ∃ f : Fin n × Bool → ι, Function.Injective f ∧
      ∀ p : Fin n × Bool, InL1Cone p.1 p.2 (c₀ (f p)) r₀) :
    (SimpleGraph.intLatticeGraph n).IsWinningCopConfig c₀ := by
  obtain ⟨_, hwin⟩ := exists_copStrategy_of_forall_inL1Cone hn c₀ hcone
  exact hwin.isWinningCopConfig

end L1ConeCapture

end Papers.arxiv_2509_03464
