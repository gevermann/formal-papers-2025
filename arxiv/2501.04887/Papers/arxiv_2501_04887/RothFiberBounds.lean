module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.RothSubvarieties

/-!
# Roth Subvariety Singular and Triangular Fiber Counting Bounds

This module proves the triangular and singular fiber-counting bounds needed in Steps 4--8 of
Theorem 4.2 (`\label{thm: dim}`) in Section 4 of Zi Li Lim (`arXiv:2501.04887v1`):

- `roth_first_eight_eqs`: points `y ∈ rothVarietyFinset P Q p` satisfy the 8-variable linear
  combinations of equations `(9)--(10)` in `y₀, …, y₇`.
- `card_xFiber_sp_le` (Step 4 singular) and `card_wFiber_sp_le` (Step 8 singular).
- `card_zPrime_derivZero_le` (Step 5: `Z'_0, Z'_3, Z'_5, Z'_6`).
- `card_roth_of_first_eight_mem` (Step 6 triangular completion of `y₈, …, y₁₅` from `y₀, …, y₇`)
  and `card_roth_of_last_eight_mem` (Step 8 symmetric completion of `y₀, …, y₇` from `y₈, …, y₁₅`).
- `card_roth_yi_zero_le` (Step 7: bounding `Y_i(𝔽_p)` where `Q'(y_i) = 0` for `i : Fin 8`).

## Main declarations

- `roth_first_eight_eqs`
- `card_xFiber_sp_le`, `card_wFiber_sp_le`
- `card_zPrime_derivZero_le`
- `card_roth_of_first_eight_mem`, `card_roth_of_last_eight_mem`
- `card_roth_yi_zero_le`

## Source correspondence

Corresponds to Steps 4 (singular part), 5, 6, 7, and 8 (singular part and triangular completion)
of Theorem 4.2 (`\label{thm: dim}`) in Section 4 of Zi Li Lim (`arXiv:2501.04887v1`).
-/

@[expose] public section

namespace Papers.arxiv_2501_04887

open Finset
open scoped BigOperators

/-! ### 1. Generic finite-set triangular counting helpers -/

section CountingHelpers

private lemma card_fiber_of_proj {α β : Type*} [DecidableEq β]
    (S : Finset α) (π : α → β) (T : Finset β) (hπ : ∀ x ∈ S, π x ∈ T)
    (M : ℕ) (hM : ∀ b ∈ T, (S.filter fun x ↦ π x = b).card ≤ M) :
    S.card ≤ T.card * M := by
  classical
  have hpart : S = T.biUnion fun b ↦ S.filter fun x ↦ π x = b := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨π x, hπ x hx, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  calc S.card
      = (T.biUnion fun b ↦ S.filter fun x ↦ π x = b).card := congrArg Finset.card hpart
    _ ≤ ∑ b ∈ T, (S.filter fun x ↦ π x = b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ T, M := Finset.sum_le_sum hM
    _ = T.card * M := by simp

private lemma card_filter_eq_ratTarget_le {α : Type*} {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlin : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (S : Finset α) (coord : α → ZMod p) (target : ZMod p)
    (inj : ∀ x ∈ S, ∀ y ∈ S, coord x = coord y → x = y)
    (hS : ∀ x ∈ S, ratNonPole P p (coord x) ∧ ratEval P p (coord x) = target) :
    S.card ≤ max (ratNum P).natDegree (ratDen P).natDegree := by
  classical
  let T : Finset (ZMod p) :=
    Finset.univ.filter fun u ↦ ratNonPole P p u ∧ ratEval P p u = target
  have hsub : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn coord ?_ ?_
    · intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS x hx⟩)
    · intro x hx y hy hxy
      exact inj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  exact hsub.trans (card_filter_ratEval_eq_le hlin target)

/-- Inductive extension of a finite set `S : Finset α` by one free coordinate `c : α → ZMod p`
when `(proj x, c x)` determines `next x`. -/
private lemma card_step_free {α β : Type*} {p : ℕ} [Fact p.Prime]
    [instβ : DecidableEq β] [instProd : DecidableEq (β × ZMod p)]
    (S : Finset α) (proj : α → β) (next : α → β × ZMod p)
    (hnext : ∀ x, next x = (proj x, (next x).2)) :
    (@Finset.image _ _ instProd next S).card ≤ (@Finset.image _ _ instβ proj S).card * p := by
  refine card_fiber_of_proj (@Finset.image _ _ instProd next S) Prod.fst
    (@Finset.image _ _ instβ proj S) ?_ p ?_
  · intro z hz
    rw [Finset.mem_image] at hz ⊢
    rcases hz with ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [hnext x]⟩
  · intro b _
    have hsub : ((@Finset.image _ _ instProd next S).filter fun z ↦ z.1 = b).card ≤
        (Finset.univ : Finset (ZMod p)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_coe.mpr
        (Finset.mem_univ _)) fun z₁ hz₁ z₂ hz₂ h2 ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
      exact Prod.ext (hz₁.2.trans hz₂.2.symm) h2
    simpa using hsub

/-- Inductive extension of a finite set `S : Finset α` by one constrained coordinate
`c : α → ZMod p` pinned up to `max (natDegree num) (natDegree den)` choices by
`ratEval P p (c x) = rhs (proj x)`. -/
private lemma card_step_rat {α β : Type*} {P : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    [instβ : DecidableEq β] [instProd : DecidableEq (β × ZMod p)]
    (hlin : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (S : Finset α) (proj : α → β) (c : α → ZMod p) (rhs : β → ZMod p)
    (hS : ∀ x ∈ S, ratNonPole P p (c x) ∧ ratEval P p (c x) = rhs (proj x)) :
    (@Finset.image _ _ instProd (fun x ↦ (proj x, c x)) S).card ≤
      (@Finset.image _ _ instβ proj S).card * max (ratNum P).natDegree (ratDen P).natDegree := by
  refine card_fiber_of_proj (@Finset.image _ _ instProd (fun x ↦ (proj x, c x)) S) Prod.fst
    (@Finset.image _ _ instβ proj S) ?_ _ ?_
  · intro z hz
    rw [Finset.mem_image] at hz ⊢
    rcases hz with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro b _
    refine card_filter_eq_ratTarget_le hlin
      ((@Finset.image _ _ instProd (fun x ↦ (proj x, c x)) S).filter fun z ↦ z.1 = b)
      Prod.snd (rhs b) ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ h2
      rw [Finset.mem_filter] at hz₁ hz₂
      exact Prod.ext (hz₁.2.trans hz₂.2.symm) h2
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_image] at hz
      rcases hz with ⟨⟨x, hx, rfl⟩, hb⟩
      exact ⟨(hS x hx).1, by rw [← hb]; exact (hS x hx).2⟩

private lemma card_le_image_of_injOn {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    S.card ≤ (S.image f).card :=
  Finset.card_le_card_of_injOn f (fun _ hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx))
    fun x hx y hy hxy ↦ hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy

end CountingHelpers

/-! ### 2. Linear combination identity and triangular completions (`Step 6`, `Step 8`) -/

section FirstEightAndCompletions

/-- Every point `y ∈ rothVarietyFinset P Q p` satisfies the 8-variable `P`- and `Q`-equations
of `Z'` in `y₀, …, y₇` (by linear combinations of the defining equations of `Y`). -/
theorem roth_first_eight_eqs {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {y : Fin 16 → ZMod p} (hy : y ∈ rothVarietyFinset P Q p) :
    (ratEval P p (y 0) - ratEval P p (y 1) - ratEval P p (y 2) + ratEval P p (y 3) -
      ratEval P p (y 4) + ratEval P p (y 5) + ratEval P p (y 6) - ratEval P p (y 7) = 0) ∧
    (ratEval Q p (y 0) - ratEval Q p (y 1) - ratEval Q p (y 2) + ratEval Q p (y 3) -
      ratEval Q p (y 4) + ratEval Q p (y 5) + ratEval Q p (y 6) - ratEval Q p (y 7) = 0) := by
  rw [mem_rothVarietyFinset_iff] at hy
  rcases hy with ⟨_, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨by linear_combination h0 - h1 - h2 + h3 + h8,
    by linear_combination h4 - h5 + h6 - h7 + h9⟩

/-- Forward triangular completion: bounds a subset `S ⊆ rothVarietyFinset P Q p` in terms of its
projection onto `(y₀, …, y₇) ∈ T`. -/
theorem card_roth_of_first_eight_mem {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlinP : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (hlinQ : LinearIndependent (ZMod p) ![ratModNum Q p, ratModDen Q p])
    (S : Finset (Fin 16 → ZMod p))
    (hS : S ⊆ rothVarietyFinset P Q p)
    (T : Finset (Fin 8 → ZMod p))
    (hT : ∀ y ∈ S, (fun k : Fin 8 ↦ y (Fin.castAdd 8 k)) ∈ T) :
    S.card ≤ T.card * p * (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
      (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 := by
  classical
  let KP := max (ratNum P).natDegree (ratDen P).natDegree
  let KQ := max (ratNum Q).natDegree (ratDen Q).natDegree
  let f0 : (Fin 16 → ZMod p) → (Fin 8 → ZMod p) := fun y k ↦ y (Fin.castAdd 8 k)
  let f1 : (Fin 16 → ZMod p) → _ := fun y ↦ (f0 y, y 8)
  let f2 : (Fin 16 → ZMod p) → _ := fun y ↦ (f1 y, y 10)
  let f3 : (Fin 16 → ZMod p) → _ := fun y ↦ (f2 y, y 9)
  let f4 : (Fin 16 → ZMod p) → _ := fun y ↦ (f3 y, y 11)
  let f5 : (Fin 16 → ZMod p) → _ := fun y ↦ (f4 y, y 14)
  let f6 : (Fin 16 → ZMod p) → _ := fun y ↦ (f5 y, y 12)
  let f7 : (Fin 16 → ZMod p) → _ := fun y ↦ (f6 y, y 15)
  let f8 : (Fin 16 → ZMod p) → _ := fun y ↦ (f7 y, y 13)
  have hS0 : (S.image f0).card ≤ T.card := by
    refine Finset.card_le_card fun v hv ↦ ?_
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact hT y hy
  have hS1 : (S.image f1).card ≤ (S.image f0).card * p :=
    card_step_free S f0 f1 (fun _ ↦ rfl)
  have hS2 : (S.image f2).card ≤ (S.image f1).card * KP :=
    card_step_rat hlinP S f1 (fun y ↦ y 10)
      (fun v ↦ ratEval P p (v.1 2) + ratEval P p v.2 - ratEval P p (v.1 0))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf1 : (f1 y).1 0 = y 0 ∧ (f1 y).1 2 = y 2 ∧ (f1 y).2 = y 8 := ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 10).1, by rw [hf1.1, hf1.2.1, hf1.2.2]; linear_combination hY.2.1⟩
  have hS3 : (S.image f3).card ≤ (S.image f2).card * KQ :=
    card_step_rat hlinQ S f2 (fun y ↦ y 9)
      (fun v ↦ ratEval Q p (v.1.1 1) + ratEval Q p v.1.2 - ratEval Q p (v.1.1 0))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf2 : (f2 y).1.1 0 = y 0 ∧ (f2 y).1.1 1 = y 1 ∧ (f2 y).1.2 = y 8 := ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 9).2, by rw [hf2.1, hf2.2.1, hf2.2.2]; linear_combination hY.2.2.2.2.2.1⟩
  have hS4 : (S.image f4).card ≤ (S.image f3).card * KP :=
    card_step_rat hlinP S f3 (fun y ↦ y 11)
      (fun v ↦ ratEval P p (v.1.1.1 3) + ratEval P p v.2 - ratEval P p (v.1.1.1 1))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf3 : (f3 y).1.1.1 1 = y 1 ∧ (f3 y).1.1.1 3 = y 3 ∧ (f3 y).2 = y 9 :=
          ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 11).1, by rw [hf3.1, hf3.2.1, hf3.2.2]; linear_combination hY.2.2.1⟩
  have hS5 : (S.image f5).card ≤ (S.image f4).card * KQ :=
    card_step_rat hlinQ S f4 (fun y ↦ y 14)
      (fun v ↦ ratEval Q p (v.1.1.1.1 6) + ratEval Q p v.1.1.2 - ratEval Q p (v.1.1.1.1 2))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf4 : (f4 y).1.1.1.1 2 = y 2 ∧ (f4 y).1.1.1.1 6 = y 6 ∧ (f4 y).1.1.2 = y 10 :=
          ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 14).2, by rw [hf4.1, hf4.2.1, hf4.2.2]; linear_combination hY.2.2.2.2.2.2.1⟩
  have hS6 : (S.image f6).card ≤ (S.image f5).card * KP :=
    card_step_rat hlinP S f5 (fun y ↦ y 12)
      (fun v ↦ ratEval P p (v.1.1.1.1.1 4) - ratEval P p (v.1.1.1.1.1 6) + ratEval P p v.2)
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf5 : (f5 y).1.1.1.1.1 4 = y 4 ∧ (f5 y).1.1.1.1.1 6 = y 6 ∧ (f5 y).2 = y 14 :=
          ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 12).1, by rw [hf5.1, hf5.2.1, hf5.2.2]; linear_combination -hY.2.2.2.1⟩
  have hS7 : (S.image f7).card ≤ (S.image f6).card * KQ :=
    card_step_rat hlinQ S f6 (fun y ↦ y 15)
      (fun v ↦ ratEval Q p (v.1.1.1.1.1.1 7) + ratEval Q p v.1.1.2 -
        ratEval Q p (v.1.1.1.1.1.1 3))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf6 : (f6 y).1.1.1.1.1.1 3 = y 3 ∧ (f6 y).1.1.1.1.1.1 7 = y 7 ∧
            (f6 y).1.1.2 = y 11 := ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 15).2,
          by rw [hf6.1, hf6.2.1, hf6.2.2]; linear_combination hY.2.2.2.2.2.2.2.1⟩
  have hS8 : (S.image f8).card ≤ (S.image f7).card * KP :=
    card_step_rat hlinP S f7 (fun y ↦ y 13)
      (fun v ↦ ratEval P p (v.1.1.1.1.1.1.1 5) - ratEval P p (v.1.1.1.1.1.1.1 7) +
        ratEval P p v.2)
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf7 : (f7 y).1.1.1.1.1.1.1 5 = y 5 ∧ (f7 y).1.1.1.1.1.1.1 7 = y 7 ∧
            (f7 y).2 = y 15 := ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 13).1, by rw [hf7.1, hf7.2.1, hf7.2.2]; linear_combination -hY.2.2.2.2.1⟩
  have hinj : ∀ y₁ ∈ S, ∀ y₂ ∈ S, f8 y₁ = f8 y₂ → y₁ = y₂ := by
    intro y₁ _ y₂ _ h
    have h7 : f7 y₁ = f7 y₂ := congrArg Prod.fst h
    have h6 : f6 y₁ = f6 y₂ := congrArg Prod.fst h7
    have h5 : f5 y₁ = f5 y₂ := congrArg Prod.fst h6
    have h4 : f4 y₁ = f4 y₂ := congrArg Prod.fst h5
    have h3 : f3 y₁ = f3 y₂ := congrArg Prod.fst h4
    have h2 : f2 y₁ = f2 y₂ := congrArg Prod.fst h3
    have h1 : f1 y₁ = f1 y₂ := congrArg Prod.fst h2
    have h0 : f0 y₁ = f0 y₂ := congrArg Prod.fst h1
    ext i
    fin_cases i
    · exact congrFun h0 0
    · exact congrFun h0 1
    · exact congrFun h0 2
    · exact congrFun h0 3
    · exact congrFun h0 4
    · exact congrFun h0 5
    · exact congrFun h0 6
    · exact congrFun h0 7
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.snd h3
    · exact congrArg Prod.snd h2
    · exact congrArg Prod.snd h4
    · exact congrArg Prod.snd h6
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd h5
    · exact congrArg Prod.snd h7
  calc S.card
      ≤ (S.image f8).card := card_le_image_of_injOn S f8 hinj
    _ ≤ (S.image f7).card * KP := hS8
    _ ≤ ((S.image f6).card * KQ) * KP := Nat.mul_le_mul_right KP hS7
    _ ≤ (((S.image f5).card * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ hS6)
    _ ≤ ((((S.image f4).card * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP hS5))
    _ ≤ (((((S.image f3).card * KP) * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ
          (Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ hS4)))
    _ ≤ ((((((S.image f2).card * KQ) * KP) * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP
          (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP hS3))))
    _ ≤ (((((((S.image f1).card * KP) * KQ) * KP) * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP
          (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ hS2)))))
    _ ≤ ((((((((S.image f0).card * p) * KP) * KQ) * KP) * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP
          (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ
            (Nat.mul_le_mul_right KP hS1))))))
    _ ≤ ((((((((T.card * p) * KP) * KQ) * KP) * KQ) * KP) * KQ) * KP) := by gcongr
    _ = T.card * p * KP ^ 4 * KQ ^ 3 := by ring

/-- Symmetric triangular completion bound for subsets `S ⊆ rothVarietyFinset P Q p` in terms of
their projection onto the last eight coordinates `(y₈, …, y₁₅) ∈ T`. -/
theorem card_roth_of_last_eight_mem {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlinP : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (hlinQ : LinearIndependent (ZMod p) ![ratModNum Q p, ratModDen Q p])
    (S : Finset (Fin 16 → ZMod p))
    (hS : S ⊆ rothVarietyFinset P Q p)
    (T : Finset (Fin 8 → ZMod p))
    (hT : ∀ y ∈ S, (fun k : Fin 8 ↦ y (Fin.natAdd 8 k)) ∈ T) :
    S.card ≤ T.card * p * (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
      (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 := by
  classical
  let KP := max (ratNum P).natDegree (ratDen P).natDegree
  let KQ := max (ratNum Q).natDegree (ratDen Q).natDegree
  let f0 : (Fin 16 → ZMod p) → (Fin 8 → ZMod p) := fun y k ↦ y (Fin.natAdd 8 k)
  let f1 : (Fin 16 → ZMod p) → _ := fun y ↦ (f0 y, y 0)
  let f2 : (Fin 16 → ZMod p) → _ := fun y ↦ (f1 y, y 2)
  let f3 : (Fin 16 → ZMod p) → _ := fun y ↦ (f2 y, y 1)
  let f4 : (Fin 16 → ZMod p) → _ := fun y ↦ (f3 y, y 3)
  let f5 : (Fin 16 → ZMod p) → _ := fun y ↦ (f4 y, y 6)
  let f6 : (Fin 16 → ZMod p) → _ := fun y ↦ (f5 y, y 4)
  let f7 : (Fin 16 → ZMod p) → _ := fun y ↦ (f6 y, y 7)
  let f8 : (Fin 16 → ZMod p) → _ := fun y ↦ (f7 y, y 5)
  have hS0 : (S.image f0).card ≤ T.card := by
    refine Finset.card_le_card fun v hv ↦ ?_
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact hT y hy
  have hS1 : (S.image f1).card ≤ (S.image f0).card * p :=
    card_step_free S f0 f1 (fun _ ↦ rfl)
  have hS2 : (S.image f2).card ≤ (S.image f1).card * KP :=
    card_step_rat hlinP S f1 (fun y ↦ y 2)
      (fun v ↦ ratEval P p v.2 - ratEval P p (v.1 0) + ratEval P p (v.1 2))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf1 : (f1 y).1 0 = y 8 ∧ (f1 y).1 2 = y 10 ∧ (f1 y).2 = y 0 := ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 2).1, by rw [hf1.1, hf1.2.1, hf1.2.2]; linear_combination -hY.2.1⟩
  have hS3 : (S.image f3).card ≤ (S.image f2).card * KQ :=
    card_step_rat hlinQ S f2 (fun y ↦ y 1)
      (fun v ↦ ratEval Q p v.1.2 - ratEval Q p (v.1.1 0) + ratEval Q p (v.1.1 1))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf2 : (f2 y).1.1 0 = y 8 ∧ (f2 y).1.1 1 = y 9 ∧ (f2 y).1.2 = y 0 := ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 1).2, by rw [hf2.1, hf2.2.1, hf2.2.2]; linear_combination -hY.2.2.2.2.2.1⟩
  have hS4 : (S.image f4).card ≤ (S.image f3).card * KP :=
    card_step_rat hlinP S f3 (fun y ↦ y 3)
      (fun v ↦ ratEval P p v.2 - ratEval P p (v.1.1.1 1) + ratEval P p (v.1.1.1 3))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf3 : (f3 y).1.1.1 1 = y 9 ∧ (f3 y).1.1.1 3 = y 11 ∧ (f3 y).2 = y 1 :=
          ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 3).1, by rw [hf3.1, hf3.2.1, hf3.2.2]; linear_combination -hY.2.2.1⟩
  have hS5 : (S.image f5).card ≤ (S.image f4).card * KQ :=
    card_step_rat hlinQ S f4 (fun y ↦ y 6)
      (fun v ↦ ratEval Q p v.1.1.2 - ratEval Q p (v.1.1.1.1 2) + ratEval Q p (v.1.1.1.1 6))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf4 : (f4 y).1.1.1.1 2 = y 10 ∧ (f4 y).1.1.1.1 6 = y 14 ∧ (f4 y).1.1.2 = y 2 :=
          ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 6).2, by rw [hf4.1, hf4.2.1, hf4.2.2]; linear_combination -hY.2.2.2.2.2.2.1⟩
  have hS6 : (S.image f6).card ≤ (S.image f5).card * KP :=
    card_step_rat hlinP S f5 (fun y ↦ y 4)
      (fun v ↦ ratEval P p v.2 + ratEval P p (v.1.1.1.1.1 4) - ratEval P p (v.1.1.1.1.1 6))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf5 : (f5 y).1.1.1.1.1 4 = y 12 ∧ (f5 y).1.1.1.1.1 6 = y 14 ∧ (f5 y).2 = y 6 :=
          ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 4).1, by rw [hf5.1, hf5.2.1, hf5.2.2]; linear_combination hY.2.2.2.1⟩
  have hS7 : (S.image f7).card ≤ (S.image f6).card * KQ :=
    card_step_rat hlinQ S f6 (fun y ↦ y 7)
      (fun v ↦ ratEval Q p v.1.1.2 - ratEval Q p (v.1.1.1.1.1.1 3) +
        ratEval Q p (v.1.1.1.1.1.1 7))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf6 : (f6 y).1.1.1.1.1.1 3 = y 11 ∧ (f6 y).1.1.1.1.1.1 7 = y 15 ∧
            (f6 y).1.1.2 = y 3 := ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 7).2,
          by rw [hf6.1, hf6.2.1, hf6.2.2]; linear_combination -hY.2.2.2.2.2.2.2.1⟩
  have hS8 : (S.image f8).card ≤ (S.image f7).card * KP :=
    card_step_rat hlinP S f7 (fun y ↦ y 5)
      (fun v ↦ ratEval P p v.2 + ratEval P p (v.1.1.1.1.1.1.1 5) -
        ratEval P p (v.1.1.1.1.1.1.1 7))
      fun y hy ↦ by
        have hY := (mem_rothVarietyFinset_iff P Q p y).mp (hS hy)
        have hf7 : (f7 y).1.1.1.1.1.1.1 5 = y 13 ∧ (f7 y).1.1.1.1.1.1.1 7 = y 15 ∧
            (f7 y).2 = y 7 := ⟨rfl, rfl, rfl⟩
        exact ⟨(hY.1 5).1, by rw [hf7.1, hf7.2.1, hf7.2.2]; linear_combination hY.2.2.2.2.1⟩
  have hinj : ∀ y₁ ∈ S, ∀ y₂ ∈ S, f8 y₁ = f8 y₂ → y₁ = y₂ := by
    intro y₁ _ y₂ _ h
    have h7 : f7 y₁ = f7 y₂ := congrArg Prod.fst h
    have h6 : f6 y₁ = f6 y₂ := congrArg Prod.fst h7
    have h5 : f5 y₁ = f5 y₂ := congrArg Prod.fst h6
    have h4 : f4 y₁ = f4 y₂ := congrArg Prod.fst h5
    have h3 : f3 y₁ = f3 y₂ := congrArg Prod.fst h4
    have h2 : f2 y₁ = f2 y₂ := congrArg Prod.fst h3
    have h1 : f1 y₁ = f1 y₂ := congrArg Prod.fst h2
    have h0 : f0 y₁ = f0 y₂ := congrArg Prod.fst h1
    ext i
    fin_cases i
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.snd h3
    · exact congrArg Prod.snd h2
    · exact congrArg Prod.snd h4
    · exact congrArg Prod.snd h6
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd h5
    · exact congrArg Prod.snd h7
    · exact congrFun h0 0
    · exact congrFun h0 1
    · exact congrFun h0 2
    · exact congrFun h0 3
    · exact congrFun h0 4
    · exact congrFun h0 5
    · exact congrFun h0 6
    · exact congrFun h0 7
  calc S.card
      ≤ (S.image f8).card := card_le_image_of_injOn S f8 hinj
    _ ≤ (S.image f7).card * KP := hS8
    _ ≤ ((S.image f6).card * KQ) * KP := Nat.mul_le_mul_right KP hS7
    _ ≤ (((S.image f5).card * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ hS6)
    _ ≤ ((((S.image f4).card * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP hS5))
    _ ≤ (((((S.image f3).card * KP) * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ
          (Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ hS4)))
    _ ≤ ((((((S.image f2).card * KQ) * KP) * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP
          (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP hS3))))
    _ ≤ (((((((S.image f1).card * KP) * KQ) * KP) * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP
          (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ hS2)))))
    _ ≤ ((((((((S.image f0).card * p) * KP) * KQ) * KP) * KQ) * KP) * KQ) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP
          (Nat.mul_le_mul_right KQ (Nat.mul_le_mul_right KP (Nat.mul_le_mul_right KQ
            (Nat.mul_le_mul_right KP hS1))))))
    _ ≤ ((((((((T.card * p) * KP) * KQ) * KP) * KQ) * KP) * KQ) * KP) := by gcongr
    _ = T.card * p * KP ^ 4 * KQ ^ 3 := by ring

end FirstEightAndCompletions

/-! ### 3. Singular fiber bounds (`Step 4`, `Step 5`, `Step 7`, `Step 8`) -/

section SingularFiberBounds

/-- Singular fiber bound on `X_{a, b}`: uniformly in `(a, b)`, the singular locus
`J_X(z₃, z₄) = 0` on `xFiberFinset P Q p a b` has at most
`(jxClearedPoly P Q).totalDegree * p ^ 3 * max (ratNum P).natDegree (ratDen P).natDegree`
points. -/
theorem card_xFiber_sp_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlinP : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (hjx : (jxClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0)
    (a b : ZMod p) :
    ((xFiberFinset P Q p a b).filter fun z ↦
        -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
          ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) = 0).card ≤
      (jxClearedPoly P Q).totalDegree * p ^ 3 *
        max (ratNum P).natDegree (ratDen P).natDegree := by
  classical
  let S := (xFiberFinset P Q p a b).filter fun z ↦
    -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
      ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) = 0
  let f0 : (Fin 5 → ZMod p) → ZMod p × ZMod p := fun z ↦ (z 3, z 4)
  let f1 : (Fin 5 → ZMod p) → _ := fun z ↦ (f0 z, z 0)
  let f2 : (Fin 5 → ZMod p) → _ := fun z ↦ (f1 z, z 1)
  let f3 : (Fin 5 → ZMod p) → _ := fun z ↦ (f2 z, z 2)
  let T0 : Finset (ZMod p × ZMod p) := Finset.univ.filter fun u ↦
    ratNonPole P p u.1 ∧ ratNonPole Q p u.1 ∧ ratNonPole P p u.2 ∧ ratNonPole Q p u.2 ∧
      -ratDerivEval P p u.1 * ratDerivEval Q p u.2 +
        ratDerivEval Q p u.1 * ratDerivEval P p u.2 = 0
  have hS0 : (S.image f0).card ≤ T0.card := by
    refine Finset.card_le_card fun u hu ↦ ?_
    rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
    rw [Finset.mem_filter, mem_xFiberFinset_iff, isOnXFiber_iff] at hz
    rcases hz with ⟨⟨hnp, _, _⟩, hdet⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnp 3).1, (hnp 3).2,
      (hnp 4).1, (hnp 4).2, hdet⟩
  have hT0 : T0.card ≤ (jxClearedPoly P Q).totalDegree * p := card_filter_jx_eq_zero_le hjx
  have hS1 : (S.image f1).card ≤ (S.image f0).card * p :=
    card_step_free S f0 f1 (fun _ ↦ rfl)
  have hS2 : (S.image f2).card ≤ (S.image f1).card * p :=
    card_step_free S f1 f2 (fun _ ↦ rfl)
  have hS3 : (S.image f3).card ≤ (S.image f2).card *
      max (ratNum P).natDegree (ratDen P).natDegree :=
    card_step_rat hlinP S f2 (fun z ↦ z 2)
      (fun v ↦ ratEval P p v.1.1.1 - ratEval P p v.1.1.2 - ratEval P p v.1.2 -
        ratEval P p v.2 - a)
      fun z hz ↦ by
        rw [Finset.mem_filter, mem_xFiberFinset_iff, isOnXFiber_iff] at hz
        rcases hz with ⟨⟨hnp, heqP, _⟩, _⟩
        have hf2 : (f2 z).1.1.1 = z 3 ∧ (f2 z).1.1.2 = z 4 ∧ (f2 z).1.2 = z 0 ∧
            (f2 z).2 = z 1 := ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨(hnp 2).1, by rw [hf2.1, hf2.2.1, hf2.2.2.1, hf2.2.2.2]; linear_combination -heqP⟩
  have hinj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, f3 z₁ = f3 z₂ → z₁ = z₂ := by
    intro z₁ _ z₂ _ h
    have h2 : f2 z₁ = f2 z₂ := congrArg Prod.fst h
    have h1 : f1 z₁ = f1 z₂ := congrArg Prod.fst h2
    have h0 : f0 z₁ = f0 z₂ := congrArg Prod.fst h1
    ext i
    fin_cases i
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.snd h2
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  calc S.card
      ≤ (S.image f3).card := card_le_image_of_injOn S f3 hinj
    _ ≤ (S.image f2).card * max (ratNum P).natDegree (ratDen P).natDegree := hS3
    _ ≤ ((S.image f1).card * p) * max (ratNum P).natDegree (ratDen P).natDegree :=
        Nat.mul_le_mul_right _ hS2
    _ ≤ (((S.image f0).card * p) * p) * max (ratNum P).natDegree (ratDen P).natDegree :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p hS1)
    _ ≤ (((T0.card * p) * p) * max (ratNum P).natDegree (ratDen P).natDegree) := by
        gcongr
    _ ≤ ((((jxClearedPoly P Q).totalDegree * p) * p) * p) *
        max (ratNum P).natDegree (ratDen P).natDegree := by
        gcongr
    _ = (jxClearedPoly P Q).totalDegree * p ^ 3 *
        max (ratNum P).natDegree (ratDen P).natDegree := by ring

/-- Singular fiber bound on `W_{a, b}`: uniformly in `(a, b)`, the singular locus
`J_W(w₄, w₅) = 0` on `wFiberFinset P Q p a b` has at most
`(jxClearedPoly P Q).totalDegree * p ^ 4 * max (ratNum P).natDegree (ratDen P).natDegree`
points. -/
theorem card_wFiber_sp_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlinP : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (hjx : (jxClearedPoly P Q).map (Int.castRingHom (ZMod p)) ≠ 0)
    (a b : ZMod p) :
    ((wFiberFinset P Q p a b).filter fun w ↦
        -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
          ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) = 0).card ≤
      (jxClearedPoly P Q).totalDegree * p ^ 4 *
        max (ratNum P).natDegree (ratDen P).natDegree := by
  classical
  let S := (wFiberFinset P Q p a b).filter fun w ↦
    -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
      ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) = 0
  let f0 : (Fin 6 → ZMod p) → ZMod p × ZMod p := fun w ↦ (w 4, w 5)
  let f1 : (Fin 6 → ZMod p) → _ := fun w ↦ (f0 w, w 0)
  let f2 : (Fin 6 → ZMod p) → _ := fun w ↦ (f1 w, w 1)
  let f3 : (Fin 6 → ZMod p) → _ := fun w ↦ (f2 w, w 2)
  let f4 : (Fin 6 → ZMod p) → _ := fun w ↦ (f3 w, w 3)
  let T0 : Finset (ZMod p × ZMod p) := Finset.univ.filter fun u ↦
    ratNonPole P p u.1 ∧ ratNonPole Q p u.1 ∧ ratNonPole P p u.2 ∧ ratNonPole Q p u.2 ∧
      -ratDerivEval P p u.1 * ratDerivEval Q p u.2 +
        ratDerivEval Q p u.1 * ratDerivEval P p u.2 = 0
  have hS0 : (S.image f0).card ≤ T0.card := by
    refine Finset.card_le_card fun u hu ↦ ?_
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter, mem_wFiberFinset_iff, isOnWFiber_iff] at hw
    rcases hw with ⟨⟨hnp, _, _⟩, hdet⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnp 4).1, (hnp 4).2,
      (hnp 5).1, (hnp 5).2, hdet⟩
  have hT0 : T0.card ≤ (jxClearedPoly P Q).totalDegree * p := card_filter_jx_eq_zero_le hjx
  have hS1 : (S.image f1).card ≤ (S.image f0).card * p :=
    card_step_free S f0 f1 (fun _ ↦ rfl)
  have hS2 : (S.image f2).card ≤ (S.image f1).card * p :=
    card_step_free S f1 f2 (fun _ ↦ rfl)
  have hS3 : (S.image f3).card ≤ (S.image f2).card * p :=
    card_step_free S f2 f3 (fun _ ↦ rfl)
  have hS4 : (S.image f4).card ≤ (S.image f3).card *
      max (ratNum P).natDegree (ratDen P).natDegree :=
    card_step_rat hlinP S f3 (fun w ↦ w 3)
      (fun v ↦ ratEval P p v.1.1.2 - ratEval P p v.1.2 + ratEval P p v.2 -
        ratEval P p v.1.1.1.1 + ratEval P p v.1.1.1.2 + a)
      fun w hw ↦ by
        rw [Finset.mem_filter, mem_wFiberFinset_iff, isOnWFiber_iff] at hw
        rcases hw with ⟨⟨hnp, heqP, _⟩, _⟩
        have hf3 : (f3 w).1.1.1.1 = w 4 ∧ (f3 w).1.1.1.2 = w 5 ∧ (f3 w).1.1.2 = w 0 ∧
            (f3 w).1.2 = w 1 ∧ (f3 w).2 = w 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨(hnp 3).1,
          by rw [hf3.1, hf3.2.1, hf3.2.2.1, hf3.2.2.2.1, hf3.2.2.2.2]; linear_combination heqP⟩
  have hinj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, f4 w₁ = f4 w₂ → w₁ = w₂ := by
    intro w₁ _ w₂ _ h
    have h3 : f3 w₁ = f3 w₂ := congrArg Prod.fst h
    have h2 : f2 w₁ = f2 w₂ := congrArg Prod.fst h3
    have h1 : f1 w₁ = f1 w₂ := congrArg Prod.fst h2
    have h0 : f0 w₁ = f0 w₂ := congrArg Prod.fst h1
    ext i
    fin_cases i
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.snd h2
    · exact congrArg Prod.snd h3
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  calc S.card
      ≤ (S.image f4).card := card_le_image_of_injOn S f4 hinj
    _ ≤ (S.image f3).card * max (ratNum P).natDegree (ratDen P).natDegree := hS4
    _ ≤ ((S.image f2).card * p) * max (ratNum P).natDegree (ratDen P).natDegree :=
        Nat.mul_le_mul_right _ hS3
    _ ≤ (((S.image f1).card * p) * p) * max (ratNum P).natDegree (ratDen P).natDegree :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p hS2)
    _ ≤ ((((S.image f0).card * p) * p) * p) * max (ratNum P).natDegree (ratDen P).natDegree :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p hS1))
    _ ≤ ((((T0.card * p) * p) * p) * max (ratNum P).natDegree (ratDen P).natDegree) := by
        gcongr
    _ ≤ (((((jxClearedPoly P Q).totalDegree * p) * p) * p) * p) *
        max (ratNum P).natDegree (ratDen P).natDegree := by
        gcongr
    _ = (jxClearedPoly P Q).totalDegree * p ^ 4 *
        max (ratNum P).natDegree (ratDen P).natDegree := by ring

private lemma zPrime_neg_prod_eq_zero_of_pos_zero {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {z : Fin 8 → ZMod p} (hz : z ∈ zPrimeFinset P Q p)
    {k₀ : Fin 8} (hk₀ : k₀ ∈ ({0, 3, 5, 6} : Finset (Fin 8)))
    (hP0 : ratDerivEval P p (z k₀) = 0) :
    ratDerivEval P p (z 1) = 0 ∨ ratDerivEval P p (z 2) = 0 ∨
      ratDerivEval P p (z 4) = 0 ∨ ratDerivEval P p (z 7) = 0 := by
  rw [mem_zPrimeFinset_iff, isOnZPrime_iff] at hz
  rcases hz with ⟨hnp, _, _, hR⟩
  have hpos0 : (ratDerivEval P p (z 0) / ratDerivEval Q p (z 0)) *
      (ratDerivEval P p (z 3) / ratDerivEval Q p (z 3)) *
      (ratDerivEval P p (z 5) / ratDerivEval Q p (z 5)) *
      (ratDerivEval P p (z 6) / ratDerivEval Q p (z 6)) = 0 := by
    fin_cases hk₀ <;> simp_all [zero_div]
  rw [hpos0, zero_sub, neg_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero] at hR
  rcases hR with ((h1 | h2) | h4) | h7
  · exact Or.inl ((div_eq_zero_iff.mp h1).resolve_right (hnp 1).2.2)
  · exact Or.inr (Or.inl ((div_eq_zero_iff.mp h2).resolve_right (hnp 2).2.2))
  · exact Or.inr (Or.inr (Or.inl ((div_eq_zero_iff.mp h4).resolve_right (hnp 4).2.2)))
  · exact Or.inr (Or.inr (Or.inr ((div_eq_zero_iff.mp h7).resolve_right (hnp 7).2.2)))

private lemma card_zPrime_pair_fixed_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlinP : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (hdP : (ratDerivNum P).map (Int.castRingHom (ZMod p)) ≠ 0)
    (S : Finset (Fin 8 → ZMod p)) (hS : S ⊆ zPrimeFinset P Q p)
    (i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : Fin 8)
    (hroot₀ : ∀ z ∈ S, ratDerivEval P p (z i₀) = 0)
    (hroot₁ : ∀ z ∈ S, ratDerivEval P p (z i₁) = 0)
    (hcov : ∀ z₁ z₂ : Fin 8 → ZMod p,
      z₁ i₀ = z₂ i₀ → z₁ i₁ = z₂ i₁ → z₁ i₂ = z₂ i₂ → z₁ i₃ = z₂ i₃ →
      z₁ i₄ = z₂ i₄ → z₁ i₅ = z₂ i₅ → z₁ i₆ = z₂ i₆ → z₁ i₇ = z₂ i₇ → z₁ = z₂)
    (rhs : (Fin 7 → ZMod p) → ZMod p)
    (hEq : ∀ z ∈ S,
      ratEval P p (z i₇) =
        rhs ![z i₀, z i₁, z i₂, z i₃, z i₄, z i₅, z i₆]) :
    S.card ≤ (ratDerivNum P).natDegree ^ 2 * p ^ 5 *
      max (ratNum P).natDegree (ratDen P).natDegree := by
  classical
  let D := (ratDerivNum P).natDegree
  let KP := max (ratNum P).natDegree (ratDen P).natDegree
  let T0 : Finset (ZMod p) :=
    Finset.univ.filter fun u ↦ ratNonPole P p u ∧ ratDerivEval P p u = 0
  have hT0 : T0.card ≤ D := card_filter_ratDerivEval_eq_zero_le hdP
  let f0 : (Fin 8 → ZMod p) → ZMod p := fun z ↦ z i₀
  let f1 : (Fin 8 → ZMod p) → ZMod p × ZMod p := fun z ↦ (f0 z, z i₁)
  let f2 : (Fin 8 → ZMod p) → _ := fun z ↦ (f1 z, z i₂)
  let f3 : (Fin 8 → ZMod p) → _ := fun z ↦ (f2 z, z i₃)
  let f4 : (Fin 8 → ZMod p) → _ := fun z ↦ (f3 z, z i₄)
  let f5 : (Fin 8 → ZMod p) → _ := fun z ↦ (f4 z, z i₅)
  let f6 : (Fin 8 → ZMod p) → _ := fun z ↦ (f5 z, z i₆)
  let f7 : (Fin 8 → ZMod p) → _ := fun z ↦ (f6 z, z i₇)
  have hS0 : (S.image f0).card ≤ D := by
    refine (Finset.card_le_card fun u hu ↦ ?_).trans hT0
    rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
    have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp (hS hz))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hzZ.1 i₀).1, hroot₀ z hz⟩
  have hS1 : (S.image f1).card ≤ (S.image f0).card * D := by
    refine card_fiber_of_proj (S.image f1) Prod.fst (S.image f0)
      (fun u hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
        exact Finset.mem_image_of_mem f0 hz) D fun b _ ↦ ?_
    refine (Finset.card_le_card_of_injOn Prod.snd (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)).trans hT0
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hu
      rcases hu with ⟨⟨z, hz, rfl⟩, _⟩
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp (hS hz))
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hzZ.1 i₁).1, hroot₁ z hz⟩)
    · rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
      exact Prod.ext (hu₁.2.trans hu₂.2.symm) h
  have hS2 : (S.image f2).card ≤ (S.image f1).card * p := card_step_free S f1 f2 (fun _ ↦ rfl)
  have hS3 : (S.image f3).card ≤ (S.image f2).card * p := card_step_free S f2 f3 (fun _ ↦ rfl)
  have hS4 : (S.image f4).card ≤ (S.image f3).card * p := card_step_free S f3 f4 (fun _ ↦ rfl)
  have hS5 : (S.image f5).card ≤ (S.image f4).card * p := card_step_free S f4 f5 (fun _ ↦ rfl)
  have hS6 : (S.image f6).card ≤ (S.image f5).card * p := card_step_free S f5 f6 (fun _ ↦ rfl)
  have hS7 : (S.image f7).card ≤ (S.image f6).card * KP :=
    card_step_rat hlinP S f6 (fun z ↦ z i₇)
      (fun v ↦ rhs ![v.1.1.1.1.1.1, v.1.1.1.1.1.2, v.1.1.1.1.2, v.1.1.1.2,
        v.1.1.2, v.1.2, v.2])
      fun z hz ↦ by
        have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp (hS hz))
        exact ⟨(hzZ.1 i₇).1, hEq z hz⟩
  have hinj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, f7 z₁ = f7 z₂ → z₁ = z₂ := by
    intro z₁ _ z₂ _ h
    have h6 : f6 z₁ = f6 z₂ := congrArg Prod.fst h
    have h5 : f5 z₁ = f5 z₂ := congrArg Prod.fst h6
    have h4 : f4 z₁ = f4 z₂ := congrArg Prod.fst h5
    have h3 : f3 z₁ = f3 z₂ := congrArg Prod.fst h4
    have h2 : f2 z₁ = f2 z₂ := congrArg Prod.fst h3
    have h1 : f1 z₁ = f1 z₂ := congrArg Prod.fst h2
    have h0 : f0 z₁ = f0 z₂ := congrArg Prod.fst h1
    exact hcov z₁ z₂ h0 (congrArg Prod.snd h1) (congrArg Prod.snd h2)
      (congrArg Prod.snd h3) (congrArg Prod.snd h4) (congrArg Prod.snd h5)
      (congrArg Prod.snd h6) (congrArg Prod.snd h)
  calc S.card
      ≤ (S.image f7).card := card_le_image_of_injOn S f7 hinj
    _ ≤ (S.image f6).card * KP := hS7
    _ ≤ ((S.image f5).card * p) * KP := Nat.mul_le_mul_right KP hS6
    _ ≤ (((S.image f4).card * p) * p) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right p hS5)
    _ ≤ ((((S.image f3).card * p) * p) * p) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p hS4))
    _ ≤ (((((S.image f2).card * p) * p) * p) * p) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p
          (Nat.mul_le_mul_right p hS3)))
    _ ≤ ((((((S.image f1).card * p) * p) * p) * p) * p) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p
          (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p hS2))))
    _ ≤ (((((((S.image f0).card * D) * p) * p) * p) * p) * p) * KP :=
        Nat.mul_le_mul_right KP (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p
          (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p (Nat.mul_le_mul_right p hS1)))))
    _ ≤ (((((((D * D) * p) * p) * p) * p) * p) * KP) := by gcongr
    _ = D ^ 2 * p ^ 5 * KP := by ring

/-- Point-count bound on the locus of `zPrimeFinset P Q p` where `P'(z_{k₀}) = 0` for some
`k₀ ∈ {0, 3, 5, 6}`: at most
`16 * (ratDerivNum P).natDegree ^ 2 * max (ratNum P).natDegree (ratDen P).natDegree * p ^ 5`. -/
theorem card_zPrime_derivZero_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlinP : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (hdP : (ratDerivNum P).map (Int.castRingHom (ZMod p)) ≠ 0) :
    ((zPrimeFinset P Q p).filter fun z ↦
        ∃ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) = 0).card ≤
      16 * (ratDerivNum P).natDegree ^ 2 * max (ratNum P).natDegree (ratDen P).natDegree *
        p ^ 5 := by
  classical
  let Z := zPrimeFinset P Q p
  let M : ℕ := (ratDerivNum P).natDegree ^ 2 * p ^ 5 *
    max (ratNum P).natDegree (ratDen P).natDegree
  let S (i₀ i₁ : Fin 8) : Finset (Fin 8 → ZMod p) :=
    Z.filter fun z ↦ ratDerivEval P p (z i₀) = 0 ∧ ratDerivEval P p (z i₁) = 0
  have hS_sub : ∀ i₀ i₁, S i₀ i₁ ⊆ Z := fun _ _ ↦ Finset.filter_subset _ _
  have h01 : (S 0 1).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 0 1) (hS_sub 0 1)
    0 1 2 3 4 5 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h0 h1 h2 h3 h4 h5 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 0) - ratEval P p (v 1) - ratEval P p (v 2) + ratEval P p (v 3) -
      ratEval P p (v 4) + ratEval P p (v 5) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 0 1) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h02 : (S 0 2).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 0 2) (hS_sub 0 2)
    0 2 1 3 4 5 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h0 h2 h1 h3 h4 h5 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 0) - ratEval P p (v 2) - ratEval P p (v 1) + ratEval P p (v 3) -
      ratEval P p (v 4) + ratEval P p (v 5) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 0 2) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h04 : (S 0 4).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 0 4) (hS_sub 0 4)
    0 4 1 2 3 5 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h0 h4 h1 h2 h3 h5 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 0) - ratEval P p (v 2) - ratEval P p (v 3) + ratEval P p (v 4) -
      ratEval P p (v 1) + ratEval P p (v 5) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 0 4) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h07 : (S 0 7).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 0 7) (hS_sub 0 7)
    0 7 1 2 3 4 5 6
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h0 h7 h1 h2 h3 h4 h5 h6 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ -ratEval P p (v 0) + ratEval P p (v 2) + ratEval P p (v 3) - ratEval P p (v 4) +
      ratEval P p (v 5) - ratEval P p (v 6) + ratEval P p (v 1))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 0 7) hz))
      simpa using (show ratEval P p (z 6) = _ by linear_combination hzZ.2.1))
  have h31 : (S 3 1).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 3 1) (hS_sub 3 1)
    3 1 0 2 4 5 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h3 h1 h0 h2 h4 h5 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 1) - ratEval P p (v 3) + ratEval P p (v 0) -
      ratEval P p (v 4) + ratEval P p (v 5) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 3 1) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h32 : (S 3 2).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 3 2) (hS_sub 3 2)
    3 2 0 1 4 5 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h3 h2 h0 h1 h4 h5 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 3) - ratEval P p (v 1) + ratEval P p (v 0) -
      ratEval P p (v 4) + ratEval P p (v 5) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 3 2) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h34 : (S 3 4).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 3 4) (hS_sub 3 4)
    3 4 0 1 2 5 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h3 h4 h0 h1 h2 h5 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 3) - ratEval P p (v 4) + ratEval P p (v 0) -
      ratEval P p (v 1) + ratEval P p (v 5) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 3 4) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h37 : (S 3 7).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 3 7) (hS_sub 3 7)
    3 7 0 1 2 4 5 6
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h3 h7 h0 h1 h2 h4 h5 h6 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ -ratEval P p (v 2) + ratEval P p (v 3) + ratEval P p (v 4) - ratEval P p (v 0) +
      ratEval P p (v 5) - ratEval P p (v 6) + ratEval P p (v 1))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 3 7) hz))
      simpa using (show ratEval P p (z 6) = _ by linear_combination hzZ.2.1))
  have h51 : (S 5 1).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 5 1) (hS_sub 5 1)
    5 1 0 2 3 4 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h5 h1 h0 h2 h3 h4 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 1) - ratEval P p (v 3) + ratEval P p (v 4) -
      ratEval P p (v 5) + ratEval P p (v 0) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 5 1) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h52 : (S 5 2).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 5 2) (hS_sub 5 2)
    5 2 0 1 3 4 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h5 h2 h0 h1 h3 h4 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 3) - ratEval P p (v 1) + ratEval P p (v 4) -
      ratEval P p (v 5) + ratEval P p (v 0) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 5 2) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h54 : (S 5 4).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 5 4) (hS_sub 5 4)
    5 4 0 1 2 3 6 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h5 h4 h0 h1 h2 h3 h6 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 3) - ratEval P p (v 4) + ratEval P p (v 5) -
      ratEval P p (v 1) + ratEval P p (v 0) + ratEval P p (v 6))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 5 4) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h57 : (S 5 7).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 5 7) (hS_sub 5 7)
    5 7 0 1 2 3 4 6
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h5 h7 h0 h1 h2 h3 h4 h6 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ -ratEval P p (v 2) + ratEval P p (v 3) + ratEval P p (v 4) - ratEval P p (v 5) +
      ratEval P p (v 6) - ratEval P p (v 0) + ratEval P p (v 1))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 5 7) hz))
      simpa using (show ratEval P p (z 6) = _ by linear_combination hzZ.2.1))
  have h61 : (S 6 1).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 6 1) (hS_sub 6 1)
    6 1 0 2 3 4 5 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h6 h1 h0 h2 h3 h4 h5 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 1) - ratEval P p (v 3) + ratEval P p (v 4) -
      ratEval P p (v 5) + ratEval P p (v 6) + ratEval P p (v 0))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 6 1) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h62 : (S 6 2).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 6 2) (hS_sub 6 2)
    6 2 0 1 3 4 5 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h6 h2 h0 h1 h3 h4 h5 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 3) - ratEval P p (v 1) + ratEval P p (v 4) -
      ratEval P p (v 5) + ratEval P p (v 6) + ratEval P p (v 0))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 6 2) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h64 : (S 6 4).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 6 4) (hS_sub 6 4)
    6 4 0 1 2 3 5 7
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h6 h4 h0 h1 h2 h3 h5 h7 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ ratEval P p (v 2) - ratEval P p (v 3) - ratEval P p (v 4) + ratEval P p (v 5) -
      ratEval P p (v 1) + ratEval P p (v 6) + ratEval P p (v 0))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 6 4) hz))
      simpa using (show ratEval P p (z 7) = _ by linear_combination -hzZ.2.1))
  have h67 : (S 6 7).card ≤ M := card_zPrime_pair_fixed_le hlinP hdP (S 6 7) (hS_sub 6 7)
    6 7 0 1 2 3 4 5
    (fun z hz ↦ (Finset.mem_filter.mp hz).2.1) (fun z hz ↦ (Finset.mem_filter.mp hz).2.2)
    (fun z₁ z₂ h6 h7 h0 h1 h2 h3 h4 h5 ↦ by ext i; fin_cases i <;> assumption)
    (fun v ↦ -ratEval P p (v 2) + ratEval P p (v 3) + ratEval P p (v 4) - ratEval P p (v 5) +
      ratEval P p (v 6) - ratEval P p (v 0) + ratEval P p (v 1))
    (fun z hz ↦ by
      have hzZ := (isOnZPrime_iff P Q p z).mp ((mem_zPrimeFinset_iff P Q p z).mp ((hS_sub 6 7) hz))
      simpa using (show ratEval P p (z 5) = _ by linear_combination hzZ.2.1))
  have hsub : (Z.filter fun z ↦
      ∃ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) = 0) ⊆
      S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪
        S 5 1 ∪ S 5 2 ∪ S 5 4 ∪ S 5 7 ∪ S 6 1 ∪ S 6 2 ∪ S 6 4 ∪ S 6 7 := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rcases hz with ⟨hzZ, k₀, hk₀, hk₀_0⟩
    have hneg := zPrime_neg_prod_eq_zero_of_pos_zero hzZ hk₀ hk₀_0
    simp only [Finset.mem_union, Finset.mem_filter, S]
    fin_cases hk₀
    · rcases hneg with h1 | h2 | h4 | h7 <;> simp_all
    · rcases hneg with h1 | h2 | h4 | h7 <;> simp_all
    · rcases hneg with h1 | h2 | h4 | h7 <;> simp_all
    · rcases hneg with h1 | h2 | h4 | h7 <;> simp_all
  have hunion :
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪
        S 5 1 ∪ S 5 2 ∪ S 5 4 ∪ S 5 7 ∪ S 6 1 ∪ S 6 2 ∪ S 6 4 ∪ S 6 7).card ≤ 16 * M := by
    have c1 := Finset.card_union_le (S 0 1) (S 0 2)
    have c2 := Finset.card_union_le (S 0 1 ∪ S 0 2) (S 0 4)
    have c3 := Finset.card_union_le (S 0 1 ∪ S 0 2 ∪ S 0 4) (S 0 7)
    have c4 := Finset.card_union_le (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7) (S 3 1)
    have c5 := Finset.card_union_le (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1) (S 3 2)
    have c6 := Finset.card_union_le (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2) (S 3 4)
    have c7 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4) (S 3 7)
    have c8 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7) (S 5 1)
    have c9 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪ S 5 1) (S 5 2)
    have c10 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪ S 5 1 ∪ S 5 2) (S 5 4)
    have c11 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪ S 5 1 ∪ S 5 2 ∪ S 5 4)
      (S 5 7)
    have c12 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪ S 5 1 ∪ S 5 2 ∪
        S 5 4 ∪ S 5 7) (S 6 1)
    have c13 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪ S 5 1 ∪ S 5 2 ∪
        S 5 4 ∪ S 5 7 ∪ S 6 1) (S 6 2)
    have c14 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪ S 5 1 ∪ S 5 2 ∪
        S 5 4 ∪ S 5 7 ∪ S 6 1 ∪ S 6 2) (S 6 4)
    have c15 := Finset.card_union_le
      (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪ S 5 1 ∪ S 5 2 ∪
        S 5 4 ∪ S 5 7 ∪ S 6 1 ∪ S 6 2 ∪ S 6 4) (S 6 7)
    omega
  calc (Z.filter fun z ↦
        ∃ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) = 0).card
      ≤ (S 0 1 ∪ S 0 2 ∪ S 0 4 ∪ S 0 7 ∪ S 3 1 ∪ S 3 2 ∪ S 3 4 ∪ S 3 7 ∪
          S 5 1 ∪ S 5 2 ∪ S 5 4 ∪ S 5 7 ∪ S 6 1 ∪ S 6 2 ∪ S 6 4 ∪ S 6 7).card :=
        Finset.card_le_card hsub
    _ ≤ 16 * M := hunion
    _ = 16 * (ratDerivNum P).natDegree ^ 2 * max (ratNum P).natDegree (ratDen P).natDegree *
        p ^ 5 := by dsimp only [M]; ring

/-- Point-count bound on the slice of `rothVarietyFinset P Q p` where `Q'(y_i) = 0` (`i : Fin 8`):
given a uniform bound `CX * p^3` on all fibers `xFiberFinset P Q p a b`, each slice has at most
`(ratDerivNum Q).natDegree * CX * p ^ 6 * KP ^ 4 * KQ ^ 3` points. -/
theorem card_roth_yi_zero_le {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    (hlinP : LinearIndependent (ZMod p) ![ratModNum P p, ratModDen P p])
    (hlinQ : LinearIndependent (ZMod p) ![ratModNum Q p, ratModDen Q p])
    (hdQ : (ratDerivNum Q).map (Int.castRingHom (ZMod p)) ≠ 0)
    (CX : ℕ) (hX : ∀ a b : ZMod p, (xFiberFinset P Q p a b).card ≤ CX * p ^ 3)
    (i : Fin 8) :
    ((rothVarietyFinset P Q p).filter fun y ↦ ratDerivEval Q p (y (Fin.castAdd 8 i)) = 0).card ≤
      (ratDerivNum Q).natDegree * CX * p ^ 6 *
        (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
        (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 := by
  classical
  let Si := (rothVarietyFinset P Q p).filter fun y ↦ ratDerivEval Q p (y (Fin.castAdd 8 i)) = 0
  let Ti : Finset (Fin 8 → ZMod p) := Si.image fun y k ↦ y (Fin.castAdd 8 k)
  have hTi_eqs : ∀ z ∈ Ti,
      (∀ k : Fin 8, ratNonPole P p (z k) ∧ ratNonPole Q p (z k)) ∧
      ratDerivEval Q p (z i) = 0 ∧
      (ratEval P p (z 0) - ratEval P p (z 1) - ratEval P p (z 2) + ratEval P p (z 3) -
        ratEval P p (z 4) + ratEval P p (z 5) + ratEval P p (z 6) - ratEval P p (z 7) = 0) ∧
      (ratEval Q p (z 0) - ratEval Q p (z 1) - ratEval Q p (z 2) + ratEval Q p (z 3) -
        ratEval Q p (z 4) + ratEval Q p (z 5) + ratEval Q p (z 6) - ratEval Q p (z 7) = 0) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hy
    have hyV := (mem_rothVarietyFinset_iff P Q p y).mp hy.1
    have heqs := roth_first_eight_eqs hy.1
    exact ⟨fun k ↦ hyV.1 (Fin.castAdd 8 k), hy.2, heqs.1, heqs.2⟩
  have hTi_bound : Ti.card ≤ (ratDerivNum Q).natDegree * CX * p ^ 5 := by
    let DQ := (ratDerivNum Q).natDegree
    let triple : (Fin 8 → ZMod p) → Fin 3 → ZMod p := fun z ↦
      match i.1 with
      | 0 => ![z 0, z 3, z 5]
      | 1 => ![z 1, z 2, z 4]
      | 2 => ![z 2, z 1, z 4]
      | 3 => ![z 3, z 0, z 5]
      | 4 => ![z 4, z 1, z 2]
      | 5 => ![z 5, z 0, z 3]
      | 6 => ![z 6, z 0, z 3]
      | _ => ![z 7, z 1, z 2]
    let Ttri := Finset.univ.filter fun u : Fin 3 → ZMod p ↦
      ratNonPole Q p (u 0) ∧ ratDerivEval Q p (u 0) = 0
    have hTtri_card : Ttri.card ≤ DQ * p ^ 2 := by
      let r0 : Finset (ZMod p) :=
        Finset.univ.filter fun x ↦ ratNonPole Q p x ∧ ratDerivEval Q p x = 0
      have hr0 : r0.card ≤ DQ := card_filter_ratDerivEval_eq_zero_le hdQ
      have hinj_tri : ∀ u₁ ∈ Ttri, ∀ u₂ ∈ Ttri,
          (u₁ 0, u₁ 1, u₁ 2) = (u₂ 0, u₂ 1, u₂ 2) → u₁ = u₂ := by
        intro u₁ _ u₂ _ h
        ext c; fin_cases c <;> simp_all
      have hcard_img : (Ttri.image fun u ↦ (u 0, u 1, u 2)).card ≤ DQ * p ^ 2 := by
        have hsub : Ttri.image (fun u ↦ (u 0, u 1, u 2)) ⊆
            r0.product ((Finset.univ : Finset (ZMod p)).product
              (Finset.univ : Finset (ZMod p))) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          rw [Finset.mem_filter] at hu
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
        calc (Ttri.image fun u ↦ (u 0, u 1, u 2)).card
            ≤ (r0.product ((Finset.univ : Finset (ZMod p)).product
                (Finset.univ : Finset (ZMod p)))).card := Finset.card_le_card hsub
          _ = r0.card * (p * p) := by simp
          _ ≤ DQ * (p * p) := Nat.mul_le_mul_right _ hr0
          _ = DQ * p ^ 2 := by ring
      exact (card_le_image_of_injOn Ttri (fun u ↦ (u 0, u 1, u 2)) hinj_tri).trans hcard_img
    have hproj : ∀ z ∈ Ti, triple z ∈ Ttri := fun z hz ↦ by
      have hz' := hTi_eqs z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · fin_cases i <;> exact (hz'.1 _).2
      · fin_cases i <;> exact hz'.2.1
    refine (card_fiber_of_proj Ti triple Ttri hproj (CX * p ^ 3) fun u _ ↦ ?_).trans ?_
    · fin_cases i
      · let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
        let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
        refine (Finset.card_le_card_of_injOn
          (fun z ↦ ![z 1, z 2, z 4, z 6, z 7]) ?_ ?_).trans (hX a b)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          have hz' := hTi_eqs z hz.1
          have h0 : z 0 = u 0 := congrFun hz.2 0
          have h3 : z 3 = u 1 := congrFun hz.2 1
          have h5 : z 5 = u 2 := congrFun hz.2 2
          rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · fin_cases k <;> exact hz'.1 _
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a]
            linear_combination hz'.2.2.1 - congrArg (ratEval P p) h0 - congrArg (ratEval P p) h3 -
              congrArg (ratEval P p) h5
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b]
            linear_combination hz'.2.2.2 - congrArg (ratEval Q p) h0 - congrArg (ratEval Q p) h3 -
              congrArg (ratEval Q p) h5
        · intro z₁ hz₁ z₂ hz₂ hmap
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          have htri : triple z₁ = triple z₂ := hz₁.2.trans hz₂.2.symm
          ext k
          fin_cases k
          · exact congrFun htri 0
          · exact congrFun hmap 0
          · exact congrFun hmap 1
          · exact congrFun htri 1
          · exact congrFun hmap 2
          · exact congrFun htri 2
          · exact congrFun hmap 3
          · exact congrFun hmap 4
      · let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
        let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
        refine (Finset.card_le_card_of_injOn
          (fun z ↦ ![z 0, z 3, z 5, z 7, z 6]) ?_ ?_).trans (hX a b)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          have hz' := hTi_eqs z hz.1
          have h1 : z 1 = u 0 := congrFun hz.2 0
          have h2 : z 2 = u 1 := congrFun hz.2 1
          have h4 : z 4 = u 2 := congrFun hz.2 2
          rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · fin_cases k <;> exact hz'.1 _
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a]
            linear_combination -hz'.2.2.1 - congrArg (ratEval P p) h1 - congrArg (ratEval P p) h2 -
              congrArg (ratEval P p) h4
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b]
            linear_combination -hz'.2.2.2 - congrArg (ratEval Q p) h1 - congrArg (ratEval Q p) h2 -
              congrArg (ratEval Q p) h4
        · intro z₁ hz₁ z₂ hz₂ hmap
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          have htri : triple z₁ = triple z₂ := hz₁.2.trans hz₂.2.symm
          ext k
          fin_cases k
          · exact congrFun hmap 0
          · exact congrFun htri 0
          · exact congrFun htri 1
          · exact congrFun hmap 1
          · exact congrFun htri 2
          · exact congrFun hmap 2
          · exact congrFun hmap 4
          · exact congrFun hmap 3
      · let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
        let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
        refine (Finset.card_le_card_of_injOn
          (fun z ↦ ![z 0, z 3, z 5, z 7, z 6]) ?_ ?_).trans (hX a b)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          have hz' := hTi_eqs z hz.1
          have h2 : z 2 = u 0 := congrFun hz.2 0
          have h1 : z 1 = u 1 := congrFun hz.2 1
          have h4 : z 4 = u 2 := congrFun hz.2 2
          rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · fin_cases k <;> exact hz'.1 _
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a]
            linear_combination -hz'.2.2.1 - congrArg (ratEval P p) h2 - congrArg (ratEval P p) h1 -
              congrArg (ratEval P p) h4
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b]
            linear_combination -hz'.2.2.2 - congrArg (ratEval Q p) h2 - congrArg (ratEval Q p) h1 -
              congrArg (ratEval Q p) h4
        · intro z₁ hz₁ z₂ hz₂ hmap
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          have htri : triple z₁ = triple z₂ := hz₁.2.trans hz₂.2.symm
          ext k
          fin_cases k
          · exact congrFun hmap 0
          · exact congrFun htri 1
          · exact congrFun htri 0
          · exact congrFun hmap 1
          · exact congrFun htri 2
          · exact congrFun hmap 2
          · exact congrFun hmap 4
          · exact congrFun hmap 3
      · let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
        let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
        refine (Finset.card_le_card_of_injOn
          (fun z ↦ ![z 1, z 2, z 4, z 6, z 7]) ?_ ?_).trans (hX a b)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          have hz' := hTi_eqs z hz.1
          have h3 : z 3 = u 0 := congrFun hz.2 0
          have h0 : z 0 = u 1 := congrFun hz.2 1
          have h5 : z 5 = u 2 := congrFun hz.2 2
          rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · fin_cases k <;> exact hz'.1 _
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a]
            linear_combination hz'.2.2.1 - congrArg (ratEval P p) h3 - congrArg (ratEval P p) h0 -
              congrArg (ratEval P p) h5
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b]
            linear_combination hz'.2.2.2 - congrArg (ratEval Q p) h3 - congrArg (ratEval Q p) h0 -
              congrArg (ratEval Q p) h5
        · intro z₁ hz₁ z₂ hz₂ hmap
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          have htri : triple z₁ = triple z₂ := hz₁.2.trans hz₂.2.symm
          ext k
          fin_cases k
          · exact congrFun htri 1
          · exact congrFun hmap 0
          · exact congrFun hmap 1
          · exact congrFun htri 0
          · exact congrFun hmap 2
          · exact congrFun htri 2
          · exact congrFun hmap 3
          · exact congrFun hmap 4
      · let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
        let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
        refine (Finset.card_le_card_of_injOn
          (fun z ↦ ![z 0, z 3, z 5, z 7, z 6]) ?_ ?_).trans (hX a b)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          have hz' := hTi_eqs z hz.1
          have h4 : z 4 = u 0 := congrFun hz.2 0
          have h1 : z 1 = u 1 := congrFun hz.2 1
          have h2 : z 2 = u 2 := congrFun hz.2 2
          rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · fin_cases k <;> exact hz'.1 _
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a]
            linear_combination -hz'.2.2.1 - congrArg (ratEval P p) h4 - congrArg (ratEval P p) h1 -
              congrArg (ratEval P p) h2
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b]
            linear_combination -hz'.2.2.2 - congrArg (ratEval Q p) h4 - congrArg (ratEval Q p) h1 -
              congrArg (ratEval Q p) h2
        · intro z₁ hz₁ z₂ hz₂ hmap
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          have htri : triple z₁ = triple z₂ := hz₁.2.trans hz₂.2.symm
          ext k
          fin_cases k
          · exact congrFun hmap 0
          · exact congrFun htri 1
          · exact congrFun htri 2
          · exact congrFun hmap 1
          · exact congrFun htri 0
          · exact congrFun hmap 2
          · exact congrFun hmap 4
          · exact congrFun hmap 3
      · let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
        let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
        refine (Finset.card_le_card_of_injOn
          (fun z ↦ ![z 1, z 2, z 4, z 6, z 7]) ?_ ?_).trans (hX a b)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          have hz' := hTi_eqs z hz.1
          have h5 : z 5 = u 0 := congrFun hz.2 0
          have h0 : z 0 = u 1 := congrFun hz.2 1
          have h3 : z 3 = u 2 := congrFun hz.2 2
          rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · fin_cases k <;> exact hz'.1 _
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a]
            linear_combination hz'.2.2.1 - congrArg (ratEval P p) h5 - congrArg (ratEval P p) h0 -
              congrArg (ratEval P p) h3
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b]
            linear_combination hz'.2.2.2 - congrArg (ratEval Q p) h5 - congrArg (ratEval Q p) h0 -
              congrArg (ratEval Q p) h3
        · intro z₁ hz₁ z₂ hz₂ hmap
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          have htri : triple z₁ = triple z₂ := hz₁.2.trans hz₂.2.symm
          ext k
          fin_cases k
          · exact congrFun htri 1
          · exact congrFun hmap 0
          · exact congrFun hmap 1
          · exact congrFun htri 2
          · exact congrFun hmap 2
          · exact congrFun htri 0
          · exact congrFun hmap 3
          · exact congrFun hmap 4
      · let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
        let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
        refine (Finset.card_le_card_of_injOn
          (fun z ↦ ![z 1, z 2, z 4, z 5, z 7]) ?_ ?_).trans (hX a b)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          have hz' := hTi_eqs z hz.1
          have h6 : z 6 = u 0 := congrFun hz.2 0
          have h0 : z 0 = u 1 := congrFun hz.2 1
          have h3 : z 3 = u 2 := congrFun hz.2 2
          rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · fin_cases k <;> exact hz'.1 _
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a]
            linear_combination hz'.2.2.1 - congrArg (ratEval P p) h6 - congrArg (ratEval P p) h0 -
              congrArg (ratEval P p) h3
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b]
            linear_combination hz'.2.2.2 - congrArg (ratEval Q p) h6 - congrArg (ratEval Q p) h0 -
              congrArg (ratEval Q p) h3
        · intro z₁ hz₁ z₂ hz₂ hmap
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          have htri : triple z₁ = triple z₂ := hz₁.2.trans hz₂.2.symm
          ext k
          fin_cases k
          · exact congrFun htri 1
          · exact congrFun hmap 0
          · exact congrFun hmap 1
          · exact congrFun htri 2
          · exact congrFun hmap 2
          · exact congrFun hmap 3
          · exact congrFun htri 0
          · exact congrFun hmap 4
      · let a : ZMod p := -(ratEval P p (u 0) + ratEval P p (u 1) + ratEval P p (u 2))
        let b : ZMod p := -(ratEval Q p (u 0) + ratEval Q p (u 1) + ratEval Q p (u 2))
        refine (Finset.card_le_card_of_injOn
          (fun z ↦ ![z 0, z 3, z 5, z 4, z 6]) ?_ ?_).trans (hX a b)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz
          have hz' := hTi_eqs z hz.1
          have h7 : z 7 = u 0 := congrFun hz.2 0
          have h1 : z 1 = u 1 := congrFun hz.2 1
          have h2 : z 2 = u 2 := congrFun hz.2 2
          rw [Finset.mem_coe, mem_xFiberFinset_iff, isOnXFiber_iff]
          refine ⟨fun k ↦ ?_, ?_, ?_⟩
          · fin_cases k <;> exact hz'.1 _
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a]
            linear_combination -hz'.2.2.1 - congrArg (ratEval P p) h7 - congrArg (ratEval P p) h1 -
              congrArg (ratEval P p) h2
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b]
            linear_combination -hz'.2.2.2 - congrArg (ratEval Q p) h7 - congrArg (ratEval Q p) h1 -
              congrArg (ratEval Q p) h2
        · intro z₁ hz₁ z₂ hz₂ hmap
          rw [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
          have htri : triple z₁ = triple z₂ := hz₁.2.trans hz₂.2.symm
          ext k
          fin_cases k
          · exact congrFun hmap 0
          · exact congrFun htri 1
          · exact congrFun htri 2
          · exact congrFun hmap 1
          · exact congrFun hmap 3
          · exact congrFun hmap 2
          · exact congrFun hmap 4
          · exact congrFun htri 0
    · calc Ttri.card * (CX * p ^ 3)
          ≤ (DQ * p ^ 2) * (CX * p ^ 3) := Nat.mul_le_mul_right _ hTtri_card
        _ = DQ * CX * p ^ 5 := by ring
  calc Si.card
      ≤ Ti.card * p * (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
          (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 :=
        card_roth_of_first_eight_mem hlinP hlinQ Si (Finset.filter_subset _ _) Ti
          fun y hy ↦ Finset.mem_image_of_mem _ hy
    _ ≤ (ratDerivNum Q).natDegree * CX * p ^ 5 * p *
          (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
          (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 := by gcongr
    _ = (ratDerivNum Q).natDegree * CX * p ^ 6 *
          (max (ratNum P).natDegree (ratDen P).natDegree) ^ 4 *
          (max (ratNum Q).natDegree (ratDen Q).natDegree) ^ 3 := by ring

end SingularFiberBounds

end Papers.arxiv_2501_04887
