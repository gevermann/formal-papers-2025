module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.MotzkinWords

/-!
# Walk Generating Functions `E(f, t)` and `N(f, t)` for Two-Coloured Motzkin Words

This file formalizes the unrestricted walk generating function `E(f, t)` (`motzkinWalkGF`) and the
no-umber-at-zero walk generating function `N(f, t)` (`motzkinNoUmberZeroWalkGF`) supporting the
Section 3 proofs of Propositions 9 and 10 in Krattenthaler's *Refined enumeration of two-rowed
set-valued standard tableaux via two-coloured Motzkin paths* (`arXiv:2501.09208v2`).

## Main declarations

* `Papers.arxiv_2501_09208.motzkinWalkGF`: unrestricted Motzkin walk generating function
  `E(f, t)`.
* `Papers.arxiv_2501_09208.motzkinNoUmberZeroWalkGF`: no-umber-at-zero walk generating function
  `N(f, t)`.
* `Papers.arxiv_2501_09208.motzkinWalkGF_mul_one_sub_of_le`,
  `Papers.arxiv_2501_09208.motzkinWalkGF_mul_one_sub_of_ge`: auxiliary recurrence/product
  identities for `E(f, t)`.
* `Papers.arxiv_2501_09208.motzkinNoUmberZeroWalkGF_eq`: first/last-hit-zero decomposition for
  `N(f, t)`.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`), Section 3 (auxiliary walk
generating functions `E(f, t)` and `N(f, t)` used in the proofs of Propositions 9 and 10).
-/

public section

namespace Papers.arxiv_2501_09208

open PowerSeries
open scoped PowerSeries

/-- Generating function `E(f, t)` of all Motzkin walks from `(0, f)` to `(n, t)`. -/
noncomputable def motzkinWalkGF {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) : R⟦X⟧ :=
  wordGF (IsMotzkinWord f t) x y α

theorem motzkinWalkGF_def {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) :
    motzkinWalkGF f t x y α = wordGF (IsMotzkinWord f t) x y α := by rfl

/-- Generating function `N(f, t)` of Motzkin walks from `(0, f)` to `(n, t)` with no umber step
at height `0`. -/
noncomputable def motzkinNoUmberZeroWalkGF {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) :
    R⟦X⟧ :=
  wordGF (IsNoUmberZeroMotzkinWord f t) x y α

theorem motzkinNoUmberZeroWalkGF_def {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) :
    motzkinNoUmberZeroWalkGF f t x y α = wordGF (IsNoUmberZeroMotzkinWord f t) x y α := by rfl

private def IsHitZeroMotzkinWord (f t : ℕ) (w : List MotzkinLetter) : Prop :=
  IsMotzkinWord f t w ∧ ∃ p, p <+: w ∧ wordHeight f p = 0

private def IsNeverZeroMotzkinWord (f t : ℕ) (w : List MotzkinLetter) : Prop :=
  IsMotzkinWord f t w ∧ ∀ p, p <+: w → 0 < wordHeight f p

private def IsFirstHitZeroWord (f : ℕ) (w : List MotzkinLetter) : Prop :=
  (∀ p, p <+: w → p ≠ w → 0 < wordHeight f p) ∧ wordHeight f w = 0

private def IsTailFromZeroWord (t : ℕ) (w : List MotzkinLetter) : Prop :=
  IsMotzkinWord 0 t w ∧ ∀ p, p <+: w → p ≠ [] → 0 < wordHeight 0 p

private theorem take_append_left {α : Type*} {a b c : List α} (h : a = b ++ c) :
    a.take b.length = b := by
  subst h; simp

private theorem motzkinWalkGF_zero_zero {R : Type*} [CommRing R] (x y α : R) :
    motzkinWalkGF 0 0 x y α = motzkinGF x y α := by
  rw [motzkinWalkGF, motzkinGF_eq_wordGF]; rfl

private theorem wordHeight_step_le_prev {f : ℤ} {w : List MotzkinLetter} {i : ℕ}
    (hi : i < w.length) :
    wordHeight f (w.take i) - 1 ≤ wordHeight f (w.take (i + 1)) := by
  have htake : w.take (i + 1) = w.take i ++ [w[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  rw [htake, wordHeight_append, wordHeight_cons, wordHeight_nil]
  cases w[i] <;> simp; omega

private theorem motzkin_reach_between {f : ℕ} {w : List MotzkinLetter} {k : ℕ} (hk : k ≤ w.length)
    (a : ℤ) (ha1 : a ≤ wordHeight f (w.take 0)) (ha2 : wordHeight f (w.take k) ≤ a) :
    ∃ i ≤ k, wordHeight f (w.take i) = a := by
  induction k with
  | zero => exact ⟨0, le_rfl, le_antisymm ha2 ha1⟩
  | succ k ih =>
    by_cases hle : wordHeight f (w.take k) ≤ a
    · obtain ⟨i, hi, hEq⟩ := ih (Nat.le_of_succ_le hk) hle
      exact ⟨i, Nat.le_succ_of_le hi, hEq⟩
    · have hprev := wordHeight_step_le_prev (f := (f : ℤ)) (w := w) (Nat.lt_of_succ_le hk)
      exact ⟨k + 1, le_rfl, by omega⟩

private theorem motzkinWalkGF_zero_left {R : Type*} [CommRing R] (t : ℕ) (x y α : R) :
    motzkinWalkGF 0 t x y α = motzkinGF x y α * (PowerSeries.X * motzkinGF x y α) ^ t := by
  induction t with
  | zero => simp [motzkinWalkGF_zero_zero]
  | succ t ih =>
    have hiff : ∀ w, IsMotzkinWord 0 (t + 1) w ↔
        ∃ w₁ w₂, w = w₁ ++ (.up :: w₂) ∧ IsExcursionWord w₁ ∧ IsMotzkinWord 0 t w₂ := by
      intro w
      constructor
      · intro hw
        classical
        have hex : ∃ k ≤ w.length, wordHeight (0 : ℤ) (w.take k) = 0 :=
          ⟨0, Nat.zero_le _, by simp⟩
        let S := (Finset.range (w.length + 1)).filter fun k ↦ wordHeight (0 : ℤ) (w.take k) = 0
        have hSne : S.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
        let k := S.max' hSne
        have hkmem : k ∈ S := Finset.max'_mem S hSne
        have hk_le : k ≤ w.length :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkmem).1)
        have hk0 : wordHeight (0 : ℤ) (w.take k) = 0 := (Finset.mem_filter.mp hkmem).2
        have hk_max : ∀ j ≤ w.length, wordHeight (0 : ℤ) (w.take j) = 0 → j ≤ k := fun j hj hj0 ↦
          Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj0⟩)
        have hk_lt : k < w.length := by
          rcases eq_or_lt_of_le hk_le with hEq | hLt
          · have h2 := hw.2; simp only [Nat.cast_zero] at h2
            rw [← List.take_of_length_le (le_refl w.length), ← hEq, hk0] at h2
            omega
          · exact hLt
        have hk1_pos : 1 ≤ wordHeight (0 : ℤ) (w.take (k + 1)) := by
          have hge := hw.1 (w.take (k + 1)) (List.take_prefix (k + 1) w)
          simp only [Nat.cast_zero] at hge
          have hne : wordHeight (0 : ℤ) (w.take (k + 1)) ≠ 0 := fun hz ↦ by
            have := hk_max (k + 1) hk_lt hz; omega
          omega
        have hwk : w[k] = .up := by
          have htake : w.take (k + 1) = w.take k ++ [w[k]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; rfl
          rw [htake, wordHeight_append, hk0, wordHeight_cons, wordHeight_nil] at hk1_pos
          cases h : w[k] <;> simp [h] at hk1_pos; rfl
        have hw_split : w = w.take k ++ (.up :: w.drop (k + 1)) := by
          have hs := List.take_append_drop k w
          rw [List.drop_eq_getElem_cons hk_lt, hwk] at hs; exact hs.symm
        have hw1 : IsExcursionWord (w.take k) :=
          ⟨fun p hp ↦ hw.1 p (hp.trans (List.take_prefix k w)), hk0⟩
        have hmid : wordHeight (0 : ℤ) (w.take k ++ [MotzkinLetter.up]) = 1 := by
          rw [wordHeight_append, hk0, wordHeight_cons, wordHeight_nil]; simp
        have hw2 : IsMotzkinWord 0 t (w.drop (k + 1)) := by
          refine ⟨fun p ⟨r, hr⟩ ↦ ?_, ?_⟩
          · have hpre : (w.take k ++ [MotzkinLetter.up]) ++ p <+: w := ⟨r, by
              conv_rhs => rw [hw_split, ← hr]
              simp [List.append_assoc]⟩
            by_cases hp0 : p = []
            · subst hp0; simp
            · have hgt : (w.take k ++ [MotzkinLetter.up] ++ p).length > k := by simp; omega
              have hle_w : (w.take k ++ [MotzkinLetter.up] ++ p).length ≤ w.length :=
                hpre.length_le
              obtain ⟨s, hs⟩ := hpre
              have htake_eq : w.take (w.take k ++ [MotzkinLetter.up] ++ p).length =
                  w.take k ++ [MotzkinLetter.up] ++ p := take_append_left hs.symm
              have hnz : wordHeight (0 : ℤ) (w.take k ++ [MotzkinLetter.up] ++ p) ≠ 0 := by
                rw [← htake_eq]
                exact fun hz ↦ by have := hk_max _ hle_w hz; omega
              have hge0 := hw.1 _ ⟨s, hs⟩
              simp only [Nat.cast_zero] at hge0
              have hpos : 1 ≤ wordHeight (0 : ℤ) (w.take k ++ [MotzkinLetter.up] ++ p) := by omega
              rw [show w.take k ++ [MotzkinLetter.up] ++ p =
                  (w.take k ++ [MotzkinLetter.up]) ++ p by rfl, wordHeight_append, hmid] at hpos
              simp only [wordHeight_def, Nat.cast_zero] at hpos ⊢; omega
          · have h2 := hw.2
            rw [hw_split, show w.take k ++ (.up :: w.drop (k + 1)) =
                (w.take k ++ [MotzkinLetter.up]) ++ w.drop (k + 1) by simp] at h2
            simp only [Nat.cast_zero] at h2 ⊢
            rw [wordHeight_append, hmid] at h2
            simp only [wordHeight_def] at h2 ⊢; omega
        exact ⟨w.take k, w.drop (k + 1), hw_split, hw1, hw2⟩
      · rintro ⟨w₁, w₂, rfl, h1, h2⟩
        have hmid : wordHeight (0 : ℤ) (w₁ ++ [MotzkinLetter.up]) = 1 := by
          rw [wordHeight_append, show wordHeight (0 : ℤ) w₁ = 0 from by simpa using h1.2,
            wordHeight_cons, wordHeight_nil]
          simp
        refine ⟨fun p hp ↦ ?_, ?_⟩
        · rcases prefix_append_cases hp with hp1 | ⟨q, hq, rfl⟩
          · exact h1.1 p hp1
          · cases q with
            | nil => simp [show wordHeight (0 : ℤ) w₁ = 0 from by simpa using h1.2]
            | cons a q' =>
              obtain ⟨rfl, hq'⟩ := List.cons_prefix_cons.mp hq
              simp only [Nat.cast_zero]
              rw [show w₁ ++ (MotzkinLetter.up :: q') = (w₁ ++ [MotzkinLetter.up]) ++ q' by simp,
                wordHeight_append, hmid]
              have := h2.1 q' hq'
              simp only [wordHeight_def, Nat.cast_zero] at this ⊢; omega
        · simp only [Nat.cast_zero]
          rw [show w₁ ++ (MotzkinLetter.up :: w₂) = (w₁ ++ [MotzkinLetter.up]) ++ w₂ by simp,
            wordHeight_append, hmid]
          have := h2.2; simp only [wordHeight_def, Nat.cast_zero] at this ⊢; omega
    have huniq : ∀ w₁ w₂ u₁ u₂, IsExcursionWord w₁ →
        (∃ r₂, w₂ = .up :: r₂ ∧ IsMotzkinWord 0 t r₂) → IsExcursionWord u₁ →
        (∃ s₂, u₂ = .up :: s₂ ∧ IsMotzkinWord 0 t s₂) →
        w₁ ++ w₂ = u₁ ++ u₂ → w₁ = u₁ ∧ w₂ = u₂ := by
      intro w₁ w₂ u₁ u₂ h1 hr2 h2 hs2 heq
      rcases hr2 with ⟨r₂, rfl, hr2⟩
      rcases hs2 with ⟨s₂, rfl, hs2⟩
      have hlen_le : ∀ {w₁ u₁ : List MotzkinLetter} {r₂ s₂}, IsExcursionWord w₁ →
          IsMotzkinWord 0 t r₂ → IsExcursionWord u₁ →
          w₁ ++ .up :: r₂ = u₁ ++ .up :: s₂ → u₁.length ≤ w₁.length := by
        intro w₁ u₁ r₂ s₂ h1 hr2 h2 heq
        by_contra hlt
        have hlt' : w₁.length < u₁.length := by omega
        have hsplit : u₁ = w₁ ++ (.up :: r₂).take (u₁.length - w₁.length) := by
          have htk := congrArg (List.take u₁.length) heq
          rw [List.take_append, List.take_of_length_le hlt'.le,
            List.take_append_of_le_length le_rfl, List.take_length] at htk
          exact htk.symm
        have hlen_pos : 0 < u₁.length - w₁.length := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos.ne'
        have htake_cons : (.up :: r₂).take (m + 1) = .up :: r₂.take m := rfl
        have h0 := h2.2
        simp only [Nat.cast_zero] at h0
        rw [hsplit, hm, htake_cons, show w₁ ++ (.up :: r₂.take m) = (w₁ ++ [.up]) ++ r₂.take m by
          simp, wordHeight_append, wordHeight_append, show wordHeight (0 : ℤ) w₁ = 0 from by
            simpa using h1.2, wordHeight_cons, wordHeight_nil] at h0
        have hr2p := hr2.1 (r₂.take m) (List.take_prefix m r₂)
        simp only [wordHeight_def, Nat.cast_zero, zero_add, MotzkinLetter.delta_up] at h0 hr2p
        omega
      have hlen : w₁.length = u₁.length :=
        le_antisymm (hlen_le h2 hs2 h1 heq.symm) (hlen_le h1 hr2 h2 heq)
      have hw1 : w₁ = u₁ := by
        have := congrArg (List.take w₁.length) heq
        rwa [List.take_append_of_le_length le_rfl, List.take_length, hlen,
          List.take_append_of_le_length le_rfl, List.take_length] at this
      subst hw1
      exact ⟨rfl, List.append_cancel_left heq⟩
    let P_up := fun w : List MotzkinLetter ↦ ∃ w₂, w = .up :: w₂ ∧ IsMotzkinWord 0 t w₂
    have hmul : motzkinWalkGF 0 (t + 1) x y α =
        wordGF IsExcursionWord x y α * wordGF P_up x y α := by
      rw [motzkinWalkGF]
      refine wordGF_eq_mul_of_unique (fun w ↦ ?_) (fun w₁ r₁ u₁ r₂ h1 hr1 h2 hr2 heq ↦ ?_) x y α
      · rw [hiff]
        constructor
        · rintro ⟨w₁, w₂, rfl, h1, h2⟩; exact ⟨w₁, .up :: w₂, rfl, h1, w₂, rfl, h2⟩
        · rintro ⟨w₁, _, rfl, h1, w₂, rfl, h2⟩; exact ⟨w₁, w₂, rfl, h1, h2⟩
      · exact huniq w₁ r₁ u₁ r₂ h1 hr1 h2 hr2 heq
    have hup : wordGF P_up x y α = PowerSeries.X * motzkinWalkGF 0 t x y α := by
      have := wordGF_eq_C_mul_X_mul .up (fun _ ↦ Iff.rfl) x y α (P := P_up) (Q := IsMotzkinWord 0 t)
      simpa [motzkinWalkGF] using this
    rw [hmul, hup, ← motzkinGF_eq_wordGF, ih]
    ring

private theorem isHitZero_succ_iff {f t : ℕ} (w : List MotzkinLetter) :
    IsHitZeroMotzkinWord (f + 1) t w ↔
      ∃ w₁ w₂, w = w₁ ++ .down :: w₂ ∧ IsExcursionWord w₁ ∧ IsHitZeroMotzkinWord f t w₂ := by
  constructor
  · rintro ⟨hw, p, hp, hp0⟩
    have hreach : ∃ i ≤ w.length, wordHeight ((f : ℤ) + 1) (w.take i) = (f : ℤ) := by
      have hk : p.length ≤ w.length := hp.length_le
      have htk : w.take p.length = p := by
        obtain ⟨r, hr⟩ := hp; exact take_append_left hr.symm
      have hreach0 : wordHeight ((f + 1 : ℕ) : ℤ) (w.take p.length) ≤ (f : ℤ) := by
        rw [htk, hp0]; omega
      obtain ⟨i, hi, heq⟩ := motzkin_reach_between (f := f + 1) hk (f : ℤ) (by simp) hreach0
      exact ⟨i, le_trans hi hk, by simpa [Nat.cast_succ] using heq⟩
    have hge : ∀ i ≤ w.length, (∀ j ≤ i, wordHeight ((f : ℤ) + 1) (w.take j) ≠ f) →
        (f : ℤ) + 1 ≤ wordHeight ((f : ℤ) + 1) (w.take i) := by
      intro i hi hne
      by_contra hlt
      have hle : wordHeight ((f + 1 : ℕ) : ℤ) (w.take i) ≤ (f : ℤ) := by
        simp only [Nat.cast_succ]; omega
      obtain ⟨j, hj, hjEq⟩ := motzkin_reach_between (f := f + 1) hi (f : ℤ) (by simp) hle
      exact hne j hj (by simpa [Nat.cast_succ] using hjEq)
    obtain ⟨⟨w₁, w₂⟩, ⟨hw_eq, hw1⟩, _⟩ := firstDrop_decomp hreach hge
    dsimp only at hw_eq hw1
    have hmid : wordHeight ((f + 1 : ℕ) : ℤ) (w₁ ++ [.down]) = f := by
      have h1d : wordDelta w₁ = 0 := by simpa [wordHeight_def] using hw1.2
      rw [wordHeight_append, wordHeight_cons, wordHeight_nil, wordHeight_def, h1d]
      simp [Nat.cast_succ]
    have hw2 : IsMotzkinWord f t w₂ := by
      refine ⟨fun q ⟨r, hr⟩ ↦ ?_, ?_⟩
      · have hq := hw.1 (w₁ ++ .down :: q) ⟨r, by rw [hw_eq, ← hr]; simp [List.append_assoc]⟩
        rw [show w₁ ++ .down :: q = (w₁ ++ [.down]) ++ q by simp, wordHeight_append, hmid] at hq
        exact hq
      · have h2 := hw.2
        rw [hw_eq, show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp, wordHeight_append,
          hmid] at h2
        exact h2
    have hhit : ∃ q, q <+: w₂ ∧ wordHeight f q = 0 := by
      rcases prefix_append_cases (hw_eq ▸ hp) with hp1 | ⟨r, hr, hp_eq⟩
      · have := hw1.1 p hp1
        simp only [wordHeight_def] at this hp0 ⊢; omega
      · cases r with
        | nil =>
          rw [show p = w₁ by simpa using hp_eq] at hp0
          have := hw1.2
          simp only [wordHeight_def] at this hp0 ⊢; omega
        | cons b q =>
          obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hr
          rw [hp_eq, show w₁ ++ .down :: q = (w₁ ++ [.down]) ++ q by simp, wordHeight_append,
            hmid] at hp0
          exact ⟨q, hq, hp0⟩
    exact ⟨w₁, w₂, hw_eq, hw1, hw2, hhit⟩
  · rintro ⟨w₁, w₂, rfl, h1, h2, q, hq, hq0⟩
    have hmid : wordHeight ((f + 1 : ℕ) : ℤ) (w₁ ++ [.down]) = f := by
      have h1d : wordDelta w₁ = 0 := by simpa [wordHeight_def] using h1.2
      rw [wordHeight_append, wordHeight_cons, wordHeight_nil, wordHeight_def, h1d]
      simp [Nat.cast_succ]
    refine ⟨⟨fun p hp ↦ ?_, ?_⟩, w₁ ++ .down :: q, ?_, ?_⟩
    · rcases prefix_append_cases hp with hp1 | ⟨r, hr, rfl⟩
      · have := h1.1 p hp1; simp only [wordHeight_def] at this ⊢; omega
      · cases r with
        | nil =>
          have h1d : wordDelta w₁ = 0 := by simpa [wordHeight_def] using h1.2
          rw [List.append_nil, wordHeight_def, h1d]; omega
        | cons a q' =>
          obtain ⟨rfl, hq'⟩ := List.cons_prefix_cons.mp hr
          rw [show w₁ ++ .down :: q' = (w₁ ++ [.down]) ++ q' by simp, wordHeight_append, hmid]
          exact h2.1 q' hq'
    · rw [show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp, wordHeight_append, hmid]
      exact h2.2
    · obtain ⟨r, hr⟩ := hq; exact ⟨r, by rw [← hr]; simp [List.append_assoc]⟩
    · rw [show w₁ ++ .down :: q = (w₁ ++ [.down]) ++ q by simp, wordHeight_append, hmid]
      exact hq0

private theorem motzkinHitZeroWalkGF_eq {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) :
    wordGF (IsHitZeroMotzkinWord f t) x y α =
      (PowerSeries.C α * PowerSeries.X * motzkinGF x y α) ^ f *
        motzkinGF x y α * (PowerSeries.X * motzkinGF x y α) ^ t := by
  induction f with
  | zero =>
    have heq : ∀ w, IsHitZeroMotzkinWord 0 t w ↔ IsMotzkinWord 0 t w := fun w ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, [], List.nil_prefix, by simp⟩⟩
    rw [wordGF_congr heq, pow_zero, one_mul, ← motzkinWalkGF, motzkinWalkGF_zero_left]
  | succ f ih =>
    let P_down := fun w : List MotzkinLetter ↦ ∃ w₂, w = .down :: w₂ ∧ IsHitZeroMotzkinWord f t w₂
    have hmul : wordGF (IsHitZeroMotzkinWord (f + 1) t) x y α =
        wordGF IsExcursionWord x y α * wordGF P_down x y α := by
      refine wordGF_eq_mul_of_unique (fun w ↦ ?_) (fun w₁ r₁ u₁ r₂ h1 hr1 h2 hr2 heq ↦ ?_) x y α
      · rw [isHitZero_succ_iff]
        constructor
        · rintro ⟨w₁, w₂, rfl, h1, h2⟩; exact ⟨w₁, .down :: w₂, rfl, h1, w₂, rfl, h2⟩
        · rintro ⟨w₁, _, rfl, h1, w₂, rfl, h2⟩; exact ⟨w₁, w₂, rfl, h1, h2⟩
      · rcases hr1 with ⟨w₂, rfl, _⟩; rcases hr2 with ⟨u₂, rfl, _⟩
        obtain ⟨rfl, rfl⟩ := isExcursionWord_firstDrop_unique h1 h2 heq; exact ⟨rfl, rfl⟩
    have hdown : wordGF P_down x y α =
        PowerSeries.C α * PowerSeries.X * wordGF (IsHitZeroMotzkinWord f t) x y α := by
      have := wordGF_eq_C_mul_X_mul .down (fun _ ↦ Iff.rfl) x y α
        (P := P_down) (Q := IsHitZeroMotzkinWord f t)
      simpa using this
    rw [hmul, hdown, ← motzkinGF_eq_wordGF, ih, pow_succ]
    ring

private theorem motzkinWalkGF_succ_eq {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) :
    motzkinWalkGF (f + 1) t x y α =
      (match t with | 0 => 0 | t' + 1 => motzkinWalkGF f t' x y α) +
        (PowerSeries.C α * PowerSeries.X * motzkinGF x y α) ^ (f + 1) *
          motzkinGF x y α * (PowerSeries.X * motzkinGF x y α) ^ t := by
  have hpart : ∀ w, IsMotzkinWord (f + 1) t w ↔
      IsNeverZeroMotzkinWord (f + 1) t w ∨ IsHitZeroMotzkinWord (f + 1) t w := by
    intro w
    constructor
    · intro hw
      by_cases hex : ∃ p, p <+: w ∧ wordHeight ((f + 1 : ℕ) : ℤ) p = 0
      · exact Or.inr ⟨hw, hex⟩
      · refine Or.inl ⟨hw, fun p hp ↦ ?_⟩
        have hge := hw.1 p hp
        have hne : wordHeight ((f + 1 : ℕ) : ℤ) p ≠ 0 := fun h0 ↦ hex ⟨p, hp, h0⟩
        omega
    · rintro (h | h) <;> exact h.1
  have hdisj : ∀ w, IsNeverZeroMotzkinWord (f + 1) t w → ¬IsHitZeroMotzkinWord (f + 1) t w :=
    fun w h1 h2 ↦ by
      rcases h2.2 with ⟨p, hp, hp0⟩
      have := h1.2 p hp; omega
  have hsum : motzkinWalkGF (f + 1) t x y α =
      wordGF (IsNeverZeroMotzkinWord (f + 1) t) x y α +
        wordGF (IsHitZeroMotzkinWord (f + 1) t) x y α := by
    rw [motzkinWalkGF]
    have hs := wordGF_eq_sum_finset ({true, false} : Finset Bool)
      (P := IsMotzkinWord (f + 1) t)
      (Q := fun b w ↦ if b then IsNeverZeroMotzkinWord (f + 1) t w else
        IsHitZeroMotzkinWord (f + 1) t w)
      (fun w ↦ by rw [hpart w]; simp [or_comm])
      (fun i _ j _ hij w hi hj ↦ by cases i <;> cases j <;> simp_all [hdisj w]) x y α
    rw [Finset.sum_pair (by decide)] at hs
    simpa using hs
  rw [hsum, motzkinHitZeroWalkGF_eq]
  congr 1
  cases t with
  | zero =>
    refine wordGF_eq_zero_of_false (fun w hw ↦ ?_) x y α
    have hlt := hw.2 w (List.prefix_refl w)
    have h2 := hw.1.2
    simp only [Nat.cast_zero] at h2; omega
  | succ t' =>
    have heq : ∀ w, IsNeverZeroMotzkinWord (f + 1) (t' + 1) w ↔ IsMotzkinWord f t' w := fun w ↦ by
      simp only [IsNeverZeroMotzkinWord, isMotzkinWord_iff, wordHeight_def, Nat.cast_succ]
      constructor
      · intro ⟨⟨_, h2⟩, hgt⟩
        exact ⟨fun p hp ↦ by have := hgt p hp; omega, by omega⟩
      · intro ⟨h1, h2⟩
        exact ⟨⟨fun p hp ↦ by have := h1 p hp; omega, by omega⟩,
          fun p hp ↦ by have := h1 p hp; omega⟩
    rw [wordGF_congr heq]; rfl

/-- Polynomial identity for `E(f, t)` when `t ≤ f`:
`E(f, t) * (1 - α z^2 M(z)^2) = M(z) * (α z M(z))^(f - t) * (1 - (α z^2 M(z)^2)^(t + 1))`. -/
theorem motzkinWalkGF_mul_one_sub_of_le {R : Type*} [CommRing R] {f t : ℕ} (htf : t ≤ f)
    (x y α : R) :
    motzkinWalkGF f t x y α * (1 - PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) =
      motzkinGF x y α * (PowerSeries.C α * PowerSeries.X * motzkinGF x y α) ^ (f - t) *
        (1 - (PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) ^ (t + 1)) := by
  let M := motzkinGF x y α
  let U := PowerSeries.X * M
  let V := PowerSeries.C α * PowerSeries.X * M
  let Q := PowerSeries.C α * PowerSeries.X ^ 2 * M ^ 2
  have hVU : V * U = Q := by simp only [V, U, Q]; ring
  change motzkinWalkGF f t x y α * (1 - Q) = M * V ^ (f - t) * (1 - Q ^ (t + 1))
  induction t generalizing f with
  | zero =>
    cases f with
    | zero => rw [motzkinWalkGF_zero_zero, Nat.sub_zero, pow_zero, mul_one, pow_one]
    | succ f' =>
      rw [motzkinWalkGF_succ_eq, zero_add, pow_zero, mul_one, Nat.sub_zero, pow_one]; ring
  | succ t' ih =>
    cases f with
    | zero => omega
    | succ f' =>
      have hle : t' ≤ f' := by omega
      have hVpow : V ^ (f' + 1) = V ^ (f' - t') * V ^ (t' + 1) := by
        rw [← pow_add, show f' - t' + (t' + 1) = f' + 1 by omega]
      rw [motzkinWalkGF_succ_eq, add_mul, ih hle, Nat.succ_sub_succ]
      change M * V ^ (f' - t') * (1 - Q ^ (t' + 1)) +
          V ^ (f' + 1) * M * U ^ (t' + 1) * (1 - Q) =
        M * V ^ (f' - t') * (1 - Q ^ (t' + 1 + 1))
      rw [hVpow]
      have hmid : V ^ (f' - t') * V ^ (t' + 1) * M * U ^ (t' + 1) =
          M * V ^ (f' - t') * Q ^ (t' + 1) := by
        rw [← hVU, mul_pow]; ring
      rw [hmid, pow_succ Q (t' + 1)]; ring

/-- Polynomial identity for `E(f, t)` when `f ≤ t`:
`E(f, t) * (1 - α z^2 M(z)^2) = M(z) * (z M(z))^(t - f) * (1 - (α z^2 M(z)^2)^(f + 1))`. -/
theorem motzkinWalkGF_mul_one_sub_of_ge {R : Type*} [CommRing R] {f t : ℕ} (hft : f ≤ t)
    (x y α : R) :
    motzkinWalkGF f t x y α * (1 - PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) =
      motzkinGF x y α * (PowerSeries.X * motzkinGF x y α) ^ (t - f) *
        (1 - (PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) ^ (f + 1)) := by
  let M := motzkinGF x y α
  let U := PowerSeries.X * M
  let V := PowerSeries.C α * PowerSeries.X * M
  let Q := PowerSeries.C α * PowerSeries.X ^ 2 * M ^ 2
  have hVU : V * U = Q := by simp only [V, U, Q]; ring
  change motzkinWalkGF f t x y α * (1 - Q) = M * U ^ (t - f) * (1 - Q ^ (f + 1))
  induction f generalizing t with
  | zero => rw [motzkinWalkGF_zero_left, Nat.sub_zero, pow_one]
  | succ f' ih =>
    cases t with
    | zero => omega
    | succ t' =>
      have hle : f' ≤ t' := by omega
      have hUpow : U ^ (t' + 1) = U ^ (t' - f') * U ^ (f' + 1) := by
        rw [← pow_add, show t' - f' + (f' + 1) = t' + 1 by omega]
      rw [motzkinWalkGF_succ_eq, add_mul, ih hle, Nat.succ_sub_succ]
      change M * U ^ (t' - f') * (1 - Q ^ (f' + 1)) +
          V ^ (f' + 1) * M * U ^ (t' + 1) * (1 - Q) =
        M * U ^ (t' - f') * (1 - Q ^ (f' + 1 + 1))
      rw [hUpow]
      have hmid : V ^ (f' + 1) * M * (U ^ (t' - f') * U ^ (f' + 1)) =
          M * U ^ (t' - f') * Q ^ (f' + 1) := by
        rw [← hVU, mul_pow]; ring
      rw [hmid, pow_succ Q (f' + 1)]; ring

private theorem firstHitZeroGF_eq {R : Type*} [CommRing R] (f : ℕ) (x y α : R) :
    wordGF (IsFirstHitZeroWord f) x y α =
      (PowerSeries.C α * PowerSeries.X * motzkinGF x y α) ^ f := by
  induction f with
  | zero =>
    rw [pow_zero]
    refine wordGF_eq_one_of_iff_nil (fun w ↦ ?_) x y α
    constructor
    · rintro ⟨hpos, _⟩
      by_contra hne
      have h0 := hpos [] (List.nil_prefix) (fun h ↦ hne h.symm)
      simp at h0
    · rintro rfl
      exact ⟨fun p hp hne ↦ absurd (List.prefix_nil.mp hp) hne, by simp⟩
  | succ f' ih =>
    have hiff : ∀ w, IsFirstHitZeroWord (f' + 1) w ↔
        ∃ w₁ w₂, w = w₁ ++ .down :: w₂ ∧ IsExcursionWord w₁ ∧ IsFirstHitZeroWord f' w₂ := by
      intro w
      constructor
      · rintro ⟨hpos, hw0⟩
        have hreach : ∃ i ≤ w.length, wordHeight ((f' : ℤ) + 1) (w.take i) = f' := by
          have hw_take : wordHeight ((f' + 1 : ℕ) : ℤ) (w.take w.length) ≤ (f' : ℤ) := by
            rw [List.take_of_length_le le_rfl, hw0]; omega
          obtain ⟨i, hi, hiEq⟩ := motzkin_reach_between (f := f' + 1) le_rfl (f' : ℤ)
            (by simp) hw_take
          exact ⟨i, hi, by simpa [Nat.cast_succ] using hiEq⟩
        have hge : ∀ i ≤ w.length, (∀ j ≤ i, wordHeight ((f' : ℤ) + 1) (w.take j) ≠ f') →
            (f' : ℤ) + 1 ≤ wordHeight ((f' : ℤ) + 1) (w.take i) := by
          intro i hi hne
          by_contra hlt
          have hle : wordHeight ((f' + 1 : ℕ) : ℤ) (w.take i) ≤ (f' : ℤ) := by
            simp only [Nat.cast_succ]; omega
          obtain ⟨j, hj, hjEq⟩ := motzkin_reach_between (f := f' + 1) hi (f' : ℤ) (by simp) hle
          exact hne j hj (by simpa [Nat.cast_succ] using hjEq)
        obtain ⟨⟨w₁, w₂⟩, ⟨hw_eq, hw1⟩, _⟩ := firstDrop_decomp hreach hge
        dsimp only at hw_eq hw1
        have hmid : wordHeight ((f' + 1 : ℕ) : ℤ) (w₁ ++ [.down]) = f' := by
          have h1d : wordDelta w₁ = 0 := by simpa [wordHeight_def] using hw1.2
          rw [wordHeight_append, wordHeight_cons, wordHeight_nil, wordHeight_def, h1d]
          simp [Nat.cast_succ]
        refine ⟨w₁, w₂, hw_eq, hw1, fun q ⟨r, hr⟩ hqne ↦ ?_, ?_⟩
        · have hne_w : w₁ ++ .down :: q ≠ w := by
            intro hEq
            rw [hw_eq] at hEq
            have h2 := List.append_cancel_left hEq
            exact hqne (List.cons.inj h2).2
          have hpos_q := hpos (w₁ ++ .down :: q) ⟨r, by
            rw [hw_eq, ← hr]; simp [List.append_assoc]⟩ hne_w
          rw [show w₁ ++ .down :: q = (w₁ ++ [.down]) ++ q by simp, wordHeight_append, hmid]
            at hpos_q
          exact hpos_q
        · rw [hw_eq, show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp,
            wordHeight_append, hmid] at hw0
          exact hw0
      · rintro ⟨w₁, w₂, rfl, h1, h2⟩
        have hmid : wordHeight ((f' + 1 : ℕ) : ℤ) (w₁ ++ [.down]) = f' := by
          have h1d : wordDelta w₁ = 0 := by simpa [wordHeight_def] using h1.2
          rw [wordHeight_append, wordHeight_cons, wordHeight_nil, wordHeight_def, h1d]
          simp [Nat.cast_succ]
        refine ⟨fun p hp hne ↦ ?_, ?_⟩
        · rcases prefix_append_cases hp with hp1 | ⟨r, hr, rfl⟩
          · have := h1.1 p hp1; simp only [wordHeight_def] at this ⊢; omega
          · cases r with
            | nil =>
              have h1d : wordDelta w₁ = 0 := by simpa [wordHeight_def] using h1.2
              rw [List.append_nil, wordHeight_def, h1d]; omega
            | cons a q =>
              obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hr
              have hqne : q ≠ w₂ := fun hEq ↦ hne (by rw [hEq])
              rw [show w₁ ++ .down :: q = (w₁ ++ [.down]) ++ q by simp, wordHeight_append, hmid]
              exact h2.1 q hq hqne
        · rw [show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp, wordHeight_append, hmid]
          exact h2.2
    let P_down := fun w : List MotzkinLetter ↦ ∃ w₂, w = .down :: w₂ ∧ IsFirstHitZeroWord f' w₂
    have hmul : wordGF (IsFirstHitZeroWord (f' + 1)) x y α =
        wordGF IsExcursionWord x y α * wordGF P_down x y α := by
      refine wordGF_eq_mul_of_unique (fun w ↦ ?_) (fun w₁ r₁ u₁ r₂ h1 hr1 h2 hr2 heq ↦ ?_) x y α
      · rw [hiff]
        constructor
        · rintro ⟨w₁, w₂, rfl, h1, h2⟩; exact ⟨w₁, .down :: w₂, rfl, h1, w₂, rfl, h2⟩
        · rintro ⟨w₁, _, rfl, h1, w₂, rfl, h2⟩; exact ⟨w₁, w₂, rfl, h1, h2⟩
      · rcases hr1 with ⟨w₂, rfl, _⟩; rcases hr2 with ⟨u₂, rfl, _⟩
        obtain ⟨rfl, rfl⟩ := isExcursionWord_firstDrop_unique h1 h2 heq; exact ⟨rfl, rfl⟩
    have hdown : wordGF P_down x y α =
        PowerSeries.C α * PowerSeries.X * wordGF (IsFirstHitZeroWord f') x y α := by
      have := wordGF_eq_C_mul_X_mul .down (fun _ ↦ Iff.rfl) x y α
        (P := P_down) (Q := IsFirstHitZeroWord f')
      simpa using this
    rw [hmul, hdown, ← motzkinGF_eq_wordGF, ih, pow_succ]; ring

private theorem tailFromZeroGF_eq {R : Type*} [CommRing R] (t : ℕ) (x y α : R) :
    wordGF (IsTailFromZeroWord t) x y α = (PowerSeries.X * motzkinGF x y α) ^ t := by
  cases t with
  | zero =>
    rw [pow_zero]
    refine wordGF_eq_one_of_iff_nil (fun w ↦ ?_) x y α
    constructor
    · rintro ⟨hw, hpos⟩
      by_contra hne
      have := hpos w (List.prefix_refl w) hne
      have h2 := hw.2
      simp only [Nat.cast_zero] at h2; omega
    · rintro rfl
      exact ⟨isMotzkinWord_nil_iff.mpr rfl, fun p hp hne ↦ absurd (List.prefix_nil.mp hp) hne⟩
  | succ t' =>
    have hiff : ∀ w, IsTailFromZeroWord (t' + 1) w ↔
        ∃ u, w = .up :: u ∧ IsMotzkinWord 0 t' u := by
      intro w
      constructor
      · rintro ⟨hw, hpos⟩
        cases w with
        | nil =>
          have h2 := hw.2
          simp only [wordHeight_nil, Nat.cast_zero] at h2
          omega
        | cons a u =>
          have h1 : 0 < wordHeight (0 : ℤ) [a] :=
            hpos [a] ⟨u, by simp⟩ (by simp)
          obtain rfl : a = .up := by
            cases a <;> simp [wordHeight_cons, wordHeight_nil] at h1; rfl
          refine ⟨u, rfl, fun p ⟨r, hr⟩ ↦ ?_, ?_⟩
          · have hpu := hpos (.up :: p) ⟨r, by simp [← hr]⟩ (by simp)
            simp only [wordHeight_def, wordDelta_cons, MotzkinLetter.delta_up] at hpu ⊢; omega
          · have h2 := hw.2
            simp only [wordHeight_def, wordDelta_cons, MotzkinLetter.delta_up, Nat.cast_zero,
              Nat.cast_add, Nat.cast_one] at h2 ⊢; omega
      · rintro ⟨u, rfl, hu⟩
        refine ⟨⟨fun p hp ↦ ?_, ?_⟩, fun p hp hne ↦ ?_⟩
        · cases p with
          | nil => simp
          | cons b q =>
            obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hp
            have := hu.1 q hq
            simp only [wordHeight_def, wordDelta_cons, MotzkinLetter.delta_up,
              Nat.cast_zero] at this ⊢; omega
        · have := hu.2
          simp only [wordHeight_def, wordDelta_cons, MotzkinLetter.delta_up, Nat.cast_zero,
            Nat.cast_add, Nat.cast_one] at this ⊢; omega
        · cases p with
          | nil => exact absurd rfl hne
          | cons b q =>
            obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hp
            have := hu.1 q hq
            simp only [wordHeight_def, wordDelta_cons, MotzkinLetter.delta_up,
              Nat.cast_zero] at this ⊢; omega
    have hmul := wordGF_eq_C_mul_X_mul .up hiff x y α
    simp only [MotzkinLetter.weight_up, map_one, one_mul] at hmul
    rw [hmul, ← motzkinWalkGF, motzkinWalkGF_zero_left, pow_succ]; ring

/-- Exact identity for `N(f, t)`:
`N(f, t) = (if f = 0 ∨ t = 0 then 0 else E(f - 1, t - 1)) + (α z M)^f * M₀ * (z M)^t`. -/
theorem motzkinNoUmberZeroWalkGF_eq {R : Type*} [CommRing R] (f t : ℕ) (x y α : R) :
    motzkinNoUmberZeroWalkGF f t x y α =
      (if f = 0 ∨ t = 0 then 0 else motzkinWalkGF (f - 1) (t - 1) x y α) +
        (PowerSeries.C α * PowerSeries.X * motzkinGF x y α) ^ f *
          motzkinNoUmberZeroGF x y α * (PowerSeries.X * motzkinGF x y α) ^ t := by
  let P_never := fun w : List MotzkinLetter ↦
    IsNoUmberZeroMotzkinWord f t w ∧ ∀ p, p <+: w → 0 < wordHeight f p
  let P_hit := fun w : List MotzkinLetter ↦
    IsNoUmberZeroMotzkinWord f t w ∧ ∃ p, p <+: w ∧ wordHeight f p = 0
  have hpart : ∀ w, IsNoUmberZeroMotzkinWord f t w ↔ P_never w ∨ P_hit w := by
    intro w
    constructor
    · intro hw
      by_cases hex : ∃ p, p <+: w ∧ wordHeight f p = 0
      · exact Or.inr ⟨hw, hex⟩
      · exact Or.inl ⟨hw, fun p hp ↦ by
          have hge := hw.1.1 p hp
          exact lt_of_le_of_ne hge (fun h0 ↦ hex ⟨p, hp, h0.symm⟩)⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : ∀ w, P_never w → ¬P_hit w := fun w h1 h2 ↦ by
    rcases h2.2 with ⟨p, hp, hp0⟩; have := h1.2 p hp; omega
  have hsum : motzkinNoUmberZeroWalkGF f t x y α =
      wordGF P_never x y α + wordGF P_hit x y α := by
    rw [motzkinNoUmberZeroWalkGF]
    have hs := wordGF_eq_sum_finset ({true, false} : Finset Bool)
      (P := IsNoUmberZeroMotzkinWord f t)
      (Q := fun b w ↦ if b then P_never w else P_hit w)
      (fun w ↦ by rw [hpart w]; simp [or_comm])
      (fun i _ j _ hij w hi hj ↦ by cases i <;> cases j <;> simp_all [hdisj w]) x y α
    rw [Finset.sum_pair (by decide)] at hs
    simpa using hs
  have hnever : wordGF P_never x y α =
      if f = 0 ∨ t = 0 then 0 else motzkinWalkGF (f - 1) (t - 1) x y α := by
    split_ifs with hft
    · refine wordGF_eq_zero_of_false (fun w hw ↦ ?_) x y α
      rcases hft with rfl | rfl
      · have := hw.2 [] List.nil_prefix; simp at this
      · have hpos := hw.2 w (List.prefix_refl w); have h2 := hw.1.1.2
        simp only [Nat.cast_zero] at h2; omega
    · push Not at hft
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have heq : ∀ w, P_never w ↔ IsMotzkinWord f' t' w := fun w ↦ by
        simp only [P_never, isNoUmberZeroMotzkinWord_iff, isMotzkinWord_iff, wordHeight_def,
          Nat.cast_succ]
        constructor
        · intro ⟨⟨⟨_, h2⟩, _⟩, hgt⟩
          exact ⟨fun p hp ↦ by have := hgt p hp; omega, by omega⟩
        · intro ⟨h1, h2⟩
          refine ⟨⟨⟨fun p hp ↦ by have := h1 p hp; omega, by omega⟩, fun p q hpq ↦ ?_⟩,
            fun p hp ↦ by have := h1 p hp; omega⟩
          have := h1 p ⟨.umber :: q, by rw [hpq]⟩; omega
      simp only [Nat.add_sub_cancel]
      exact (wordGF_congr heq x y α).trans rfl
  let P_rest := fun w : List MotzkinLetter ↦
    ∃ w₂ w₃, w = w₂ ++ w₃ ∧ IsNoUmberZeroExcursion w₂ ∧ IsTailFromZeroWord t w₃
  have hhit_iff : ∀ w, P_hit w ↔
      ∃ w₁ u, w = w₁ ++ u ∧ IsFirstHitZeroWord f w₁ ∧ P_rest u := by
    intro w
    constructor
    · rintro ⟨hw, p0, hp0, hp0_eq⟩
      classical
      have hex : ∃ k ≤ w.length, wordHeight (f : ℤ) (w.take k) = 0 := by
        refine ⟨p0.length, hp0.length_le, ?_⟩
        obtain ⟨r, hr⟩ := hp0
        rw [← hr, List.take_append_of_le_length le_rfl, List.take_length]; exact hp0_eq
      let i := Nat.find hex
      have hi_spec : i ≤ w.length ∧ wordHeight (f : ℤ) (w.take i) = 0 := Nat.find_spec hex
      have hi_min : ∀ k < i, ¬(k ≤ w.length ∧ wordHeight (f : ℤ) (w.take k) = 0) :=
        fun k hk ↦ Nat.find_min hex hk
      let w₁ := w.take i
      let u := w.drop i
      have hwu : w = w₁ ++ u := (List.take_append_drop i w).symm
      have hw1 : IsFirstHitZeroWord f w₁ := by
        refine ⟨fun p hp hne ↦ ?_, hi_spec.2⟩
        have hlen : p.length < i := by
          have hle := hp.length_le
          rcases eq_or_lt_of_le hle with hEq | hLt
          · exfalso; apply hne
            obtain ⟨r, hr⟩ := hp
            have h0 : r.length = 0 := by
              have hlen_hr := congrArg List.length hr
              rw [List.length_append] at hlen_hr; omega
            rw [List.length_eq_zero_iff.mp h0, List.append_nil] at hr; exact hr
          · simpa [w₁, List.length_take_of_le hi_spec.1] using hLt
        have hp_w : p <+: w := hp.trans (List.take_prefix i w)
        have hge := hw.1.1 p hp_w
        have hptk : p = w.take p.length := by
          obtain ⟨r, hr⟩ := hp_w; rw [← hr, List.take_append_of_le_length le_rfl, List.take_length]
        have hne0 : wordHeight (f : ℤ) p ≠ 0 := fun hz ↦
          hi_min p.length hlen ⟨le_trans hlen.le hi_spec.1, by rwa [← hptk]⟩
        omega
      have hu_motz : IsNoUmberZeroMotzkinWord 0 t u := by
        refine ⟨⟨fun p ⟨r, hr⟩ ↦ ?_, ?_⟩, fun p q hpq ↦ ?_⟩
        · have hpre : w₁ ++ p <+: w := ⟨r, by rw [hwu, ← hr, List.append_assoc]⟩
          have hge := hw.1.1 _ hpre
          rwa [wordHeight_append, hi_spec.2] at hge
        · have h2 := hw.1.2
          rw [hwu, wordHeight_append, hi_spec.2] at h2
          exact h2
        · have hw_eq : w = (w₁ ++ p) ++ .umber :: q := by
            rw [hwu, List.append_assoc]; exact congrArg (w₁ ++ ·) hpq
          have heq := hw.2 (w₁ ++ p) q hw_eq
          rwa [wordHeight_append, hi_spec.2] at heq
      let S := (Finset.range (u.length + 1)).filter fun k ↦ wordHeight (0 : ℤ) (u.take k) = 0
      have hSne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
      let j := S.max' hSne
      have hj_mem : j ∈ S := Finset.max'_mem S hSne
      have hj_le : j ≤ u.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
      have hj0 : wordHeight (0 : ℤ) (u.take j) = 0 := (Finset.mem_filter.mp hj_mem).2
      have hj_max : ∀ k ≤ u.length, wordHeight (0 : ℤ) (u.take k) = 0 → k ≤ j := fun k hk hk0 ↦
        Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk0⟩)
      let w₂ := u.take j
      let w₃ := u.drop j
      have huw : u = w₂ ++ w₃ := (List.take_append_drop j u).symm
      have hw20 : wordHeight (0 : ℤ) w₂ = 0 := hj0
      have hw2 : IsNoUmberZeroExcursion w₂ := by
        refine ⟨⟨fun p hp ↦ hu_motz.1.1 p (hp.trans (List.take_prefix j u)), hj0⟩, fun p q hpq ↦ ?_⟩
        exact hu_motz.2 p (q ++ w₃) (by rw [huw, hpq, List.append_assoc]; rfl)
      have hw3 : IsTailFromZeroWord t w₃ := by
        refine ⟨⟨fun p ⟨r, hr⟩ ↦ ?_, ?_⟩, fun p ⟨r, hr⟩ hne ↦ ?_⟩
        · have hpre := hu_motz.1.1 (w₂ ++ p) ⟨r, by rw [huw, ← hr, List.append_assoc]⟩
          simp only [Nat.cast_zero] at hpre ⊢; rwa [wordHeight_append, hw20] at hpre
        · have h2 := hu_motz.1.2
          simp only [Nat.cast_zero] at h2 ⊢
          rwa [huw, wordHeight_append, hw20] at h2
        · have hpre : w₂ ++ p <+: u := ⟨r, by rw [huw, ← hr, List.append_assoc]⟩
          have hge := hu_motz.1.1 _ hpre
          simp only [Nat.cast_zero] at hge
          rw [wordHeight_append, hw20] at hge
          have hlen_p : 0 < p.length := List.length_pos_of_ne_nil hne
          have htake_u : u.take (j + p.length) = w₂ ++ p := by
            obtain ⟨s, hs⟩ := hpre
            have hjlen : w₂.length = j := List.length_take_of_le hj_le
            have hlen' : j + p.length = (w₂ ++ p).length := by simp [hjlen]
            rw [hlen']; exact take_append_left hs.symm
          have hne0 : wordHeight (0 : ℤ) p ≠ 0 := fun hz ↦ by
            have hle_u : j + p.length ≤ u.length := by
              have := hpre.length_le; simp [w₂, hj_le] at this; omega
            have := hj_max (j + p.length) hle_u
              (by rw [htake_u, wordHeight_append, hw20]; exact hz)
            omega
          omega
      exact ⟨w₁, u, hwu, hw1, w₂, w₃, huw, hw2, hw3⟩
    · rintro ⟨w₁, u, rfl, h1, w₂, w₃, rfl, h2, h3⟩
      have h20 : wordHeight (0 : ℤ) w₂ = 0 := h2.1.2
      refine ⟨⟨⟨fun p hp ↦ ?_, ?_⟩, fun p q hpq ↦ ?_⟩, w₁, ⟨w₂ ++ w₃, rfl⟩, h1.2⟩
      · rcases prefix_append_cases hp with hp1 | ⟨q, hq, rfl⟩
        · by_cases hEq : p = w₁
          · rw [hEq, h1.2]
          · exact le_of_lt (h1.1 p hp1 hEq)
        · rw [wordHeight_append, h1.2]
          rcases prefix_append_cases hq with hq2 | ⟨r, hr, rfl⟩
          · exact h2.1.1 q hq2
          · rw [wordHeight_append, h20]; exact h3.1.1 r hr
      · rw [wordHeight_append, h1.2, wordHeight_append, h20]; exact h3.1.2
      · have hpre_p : p <+: w₁ ++ (w₂ ++ w₃) := ⟨.umber :: q, by rw [← hpq]⟩
        rcases prefix_append_cases hpre_p with hp1 | ⟨r, hr, hp_eq⟩
        · by_cases hEq : p = w₁
          · subst hEq
            have hcons : w₂ ++ w₃ = .umber :: q := List.append_cancel_left hpq
            cases w₂ with
            | nil =>
              have h0 := h3.2 [.umber] ⟨q, by
                simp only [List.nil_append] at hcons; rw [hcons]; rfl⟩ (by simp)
              simp [wordHeight_cons, wordHeight_nil] at h0
            | cons a w₂' =>
              obtain ⟨rfl, _⟩ := List.cons_eq_cons.mp hcons
              exact absurd (h2.2 [] w₂' rfl) (by simp)
          · have hlt := h1.1 p hp1 hEq; omega
        · rw [hp_eq, wordHeight_append, h1.2]
          rw [hp_eq, List.append_assoc] at hpq
          have hcons : w₂ ++ w₃ = r ++ .umber :: q := List.append_cancel_left hpq
          have hpre_r : r <+: w₂ ++ w₃ := ⟨.umber :: q, hcons.symm⟩
          rcases prefix_append_cases hpre_r with hr2 | ⟨r₃, hr₃, hr_eq⟩
          · by_cases hEq : r = w₂
            · subst hEq
              have h3eq : w₃ = .umber :: q := List.append_cancel_left hcons
              have h0 := h3.2 [.umber] ⟨q, by rw [h3eq]; rfl⟩ (by simp)
              simp [wordHeight_cons, wordHeight_nil] at h0
            · obtain ⟨t, ht⟩ := hr2
              have htw : t ++ w₃ = .umber :: q := by
                have := hcons; rw [← ht, List.append_assoc] at this
                exact List.append_cancel_left this
              cases t with
              | nil => exact absurd (by simpa using ht) hEq
              | cons b t' =>
                obtain ⟨rfl, _⟩ := List.cons_eq_cons.mp htw
                exact h2.2 r t' ht.symm
          · rw [hr_eq, wordHeight_append, h20]
            by_cases hr30 : r₃ = []
            · subst hr30
              have h3eq : w₃ = .umber :: q := by
                rw [hr_eq, List.append_nil] at hcons
                exact List.append_cancel_left hcons
              have h0 := h3.2 [.umber] ⟨q, by rw [h3eq]; rfl⟩ (by simp)
              simp [wordHeight_cons, wordHeight_nil] at h0
            · have hpos := h3.2 r₃ hr₃ hr30; omega
  have hlen1 : ∀ {w₁ u v₁ v₂}, IsFirstHitZeroWord f w₁ → IsFirstHitZeroWord f v₁ →
      w₁ ++ u = v₁ ++ v₂ → v₁.length ≤ w₁.length := by
    intro w₁ u v₁ v₂ hw1 hv1 heq
    by_contra hlt
    have hlt' : w₁.length < v₁.length := by omega
    have hpre : w₁ <+: v₁ := ⟨u.take (v₁.length - w₁.length), by
      have htk := congrArg (List.take v₁.length) heq
      rw [List.take_append, List.take_of_length_le hlt'.le,
        List.take_append_of_le_length le_rfl, List.take_length] at htk
      exact htk⟩
    have hne_w : w₁ ≠ v₁ := fun h ↦ by subst h; omega
    have hpos := hv1.1 w₁ hpre hne_w
    have h0 := hw1.2; omega
  have huniq1 : ∀ w₁ u v₁ v₂, IsFirstHitZeroWord f w₁ → P_rest u →
      IsFirstHitZeroWord f v₁ → P_rest v₂ → w₁ ++ u = v₁ ++ v₂ → w₁ = v₁ ∧ u = v₂ := by
    intro w₁ u v₁ v₂ hw1 _ hv1 _ heq
    have hlen : w₁.length = v₁.length :=
      le_antisymm (hlen1 hv1 hw1 heq.symm) (hlen1 hw1 hv1 heq)
    have hw1_eq : w₁ = v₁ := by
      have := congrArg (List.take w₁.length) heq
      rwa [List.take_append_of_le_length le_rfl, List.take_length, hlen,
        List.take_append_of_le_length le_rfl, List.take_length] at this
    subst hw1_eq; exact ⟨rfl, List.append_cancel_left heq⟩
  have hlen2 : ∀ {w₂ w₃ u₂ u₃}, IsNoUmberZeroExcursion w₂ → IsTailFromZeroWord t w₃ →
      IsNoUmberZeroExcursion u₂ → w₂ ++ w₃ = u₂ ++ u₃ → u₂.length ≤ w₂.length := by
    intro w₂ w₃ u₂ u₃ hw2 hw3 hu2 heq
    by_contra hlt
    have hlt' : w₂.length < u₂.length := by omega
    let r := w₃.take (u₂.length - w₂.length)
    have hu2_eq : u₂ = w₂ ++ r := by
      have htk := congrArg (List.take u₂.length) heq
      rw [List.take_append, List.take_of_length_le hlt'.le,
        List.take_append_of_le_length le_rfl, List.take_length] at htk
      exact htk.symm
    have hr_ne : r ≠ [] := by
      intro hr0; have := congrArg List.length hu2_eq; simp [hr0] at this; omega
    have hpos := hw3.2 r (List.take_prefix _ w₃) hr_ne
    have h0 := hu2.1.2
    rw [hu2_eq, wordHeight_append, hw2.1.2] at h0
    simp only [Nat.cast_zero] at h0 hpos; omega
  have huniq2 : ∀ w₂ w₃ u₂ u₃, IsNoUmberZeroExcursion w₂ → IsTailFromZeroWord t w₃ →
      IsNoUmberZeroExcursion u₂ → IsTailFromZeroWord t u₃ →
      w₂ ++ w₃ = u₂ ++ u₃ → w₂ = u₂ ∧ w₃ = u₃ := by
    intro w₂ w₃ u₂ u₃ hw2 hw3 hu2 hu3 heq
    have hlen : w₂.length = u₂.length :=
      le_antisymm (hlen2 hu2 hu3 hw2 heq.symm) (hlen2 hw2 hw3 hu2 heq)
    have hw2_eq : w₂ = u₂ := by
      have := congrArg (List.take w₂.length) heq
      rwa [List.take_append_of_le_length le_rfl, List.take_length, hlen,
        List.take_append_of_le_length le_rfl, List.take_length] at this
    subst hw2_eq; exact ⟨rfl, List.append_cancel_left heq⟩
  have hhit_mul : wordGF P_hit x y α =
      wordGF (IsFirstHitZeroWord f) x y α * wordGF P_rest x y α :=
    wordGF_eq_mul_of_unique hhit_iff huniq1 x y α
  have hrest_mul : wordGF P_rest x y α =
      wordGF IsNoUmberZeroExcursion x y α * wordGF (IsTailFromZeroWord t) x y α :=
    wordGF_eq_mul_of_unique (fun _ ↦ Iff.rfl) huniq2 x y α
  rw [hsum, hnever, hhit_mul, hrest_mul, firstHitZeroGF_eq, ← motzkinNoUmberZeroGF_eq_wordGF,
    tailFromZeroGF_eq, ← mul_assoc]

end Papers.arxiv_2501_09208
