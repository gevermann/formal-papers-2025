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

public import Papers.arxiv_2501_09208.AdmissibleGeneratingFunctions

/-!
# Combinatorial Decomposition of Skew Admissible Motzkin Words (`1 ≤ f`)

This file formalizes the block-and-return combinatorial decomposition of admissible two-coloured
Motzkin words starting at positive height `1 ≤ f` from Krattenthaler's *Refined enumeration of
two-rowed set-valued standard tableaux via two-coloured Motzkin paths* (`arXiv:2501.09208v2`).

## Main declarations

* `Papers.arxiv_2501_09208.admissibleMotzkinGF_pos_coeff_eq_sum`: combinatorial decomposition
  of `admissibleMotzkinGF f t` for `1 ≤ f` at coefficient `[z^n]`.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Section 3, proof of Proposition 10 (`\TJ`): `admissibleMotzkinGF_pos_coeff_eq_sum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Combinatorial decomposition of admissible Motzkin words for `1 ≤ f` -/

private theorem first_mem_split {α : Type*} {a : α} {w : List α} (h : a ∈ w) :
    ∃ w₁ w₂, w = w₁ ++ a :: w₂ ∧ a ∉ w₁ := by
  classical
  induction w with
  | nil => simp at h
  | cons b u ih =>
    by_cases hb : b = a
    · subst hb; exact ⟨[], u, rfl, by simp⟩
    · obtain ⟨w₁, w₂, hu, h1⟩ := ih (by
        simp only [List.mem_cons] at h
        exact h.resolve_left (Ne.symm hb))
      exact ⟨b :: w₁, w₂, by simp [hu], by simp [Ne.symm hb, h1]⟩

private theorem prefix_not_mem_head {a : MotzkinLetter} {p q w₁ w₂ : List MotzkinLetter}
    (ha : a ∉ w₁) (hp : p <+: w₁) (hpq : w₁ ++ w₂ = p ++ a :: q) (hw2_ne : w₂.head? ≠ some a) :
    False := by
  obtain ⟨u, hu⟩ := hp
  cases u with
  | nil =>
    rw [List.append_nil] at hu; subst hu
    have hcons := List.append_cancel_left hpq
    rw [hcons] at hw2_ne; exact hw2_ne rfl
  | cons b u' =>
    have hlt : p.length < w₁.length := by
      have := congrArg List.length hu; simp at this; omega
    have hget := congrArg (fun l : List MotzkinLetter ↦ l[p.length]?) hpq
    rw [List.getElem?_append_left hlt, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero] at hget
    exact ha (List.mem_of_getElem? hget)

private theorem isUpUmberSeq_zero_eq_nil {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock 0 w) : w = [] := by
  by_contra hne
  have hpos := isUpUmberSeq_prefix_pos h (List.prefix_refl w) hne (le_refl 0)
  have h0 := isUpUmberSeq_height h 0
  omega

private theorem isDownDenimSeq_zero_eq_nil {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock 0 w) : w = [] := by
  cases w with
  | nil => rfl
  | cons a u =>
    have hiff := isDownDenimSeq_iff_only_down_denim.mp ⟨0, h⟩
    have ha : a = .down := by simpa using hiff.1
    subst ha
    have hnu : (MotzkinLetter.down :: u).count .up = 0 := List.count_eq_zero.mpr hiff.2.1
    have hht := isDownDenimSeq_height h 0
    rw [wordHeight_def, wordDelta_eq_count, hnu] at hht
    simp only [List.count_cons_self] at hht
    omega

private theorem isUpUmberSeq_succ_head {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock (m + 1) w) : w.head? = some .up := by
  have hiff := (isUpUmberSeq_iff_only_up_umber.mp ⟨m + 1, h⟩).1
  have hlen := isUpUmberSeq_len h
  rcases hiff with rfl | hhd
  · simp at hlen
  · exact hhd

private theorem isDownDenimSeq_succ_head {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock (m + 1) w) : w.head? = some .down := by
  have hiff := (isDownDenimSeq_iff_only_down_denim.mp ⟨m + 1, h⟩).1
  have hlen := isDownDenimSeq_len h
  rcases hiff with rfl | hhd
  · simp at hlen
  · exact hhd

private theorem head_mem_prefix {a : MotzkinLetter} {w p : List MotzkinLetter}
    (hhd : w.head? = some a) (hp : p <+: w) (hpne : p ≠ []) : a ∈ p := by
  cases p with
  | nil => exact absurd rfl hpne
  | cons b p' =>
    obtain ⟨r, hr⟩ := hp
    rw [← hr] at hhd
    have hb : b = a := by simpa using hhd
    subst hb; simp

private theorem isUpUmberSeq_head_mem_prefix {m : ℕ} {w p : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock m w) (hp : p <+: w) (hpne : p ≠ []) : .up ∈ p := by
  cases m with
  | zero => exact absurd (List.prefix_nil.mp (isUpUmberSeq_zero_eq_nil h ▸ hp)) hpne
  | succ m' => exact head_mem_prefix (isUpUmberSeq_succ_head h) hp hpne

private theorem isDownDenimSeq_head_mem_prefix {m : ℕ} {w p : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock m w) (hp : p <+: w) (hpne : p ≠ []) : .down ∈ p := by
  cases m with
  | zero => exact absurd (List.prefix_nil.mp (isDownDenimSeq_zero_eq_nil h ▸ hp)) hpne
  | succ m' => exact head_mem_prefix (isDownDenimSeq_succ_head h) hp hpne

private def IsPureBlockWord (f t : ℕ) (w : List MotzkinLetter) : Prop :=
  if f ≤ t then IsSeqOfBlocks IsUpUmberBlock (t - f) w
  else IsSeqOfBlocks IsDownDenimBlock (f - t) w

private def IsDownFirstWord (f t s : ℕ) (w : List MotzkinLetter) : Prop :=
  ∃ w₁ w₂, w = w₁ ++ .up :: w₂ ∧
    IsSeqOfBlocks IsDownDenimBlock s w₁ ∧ IsNoUmberZeroMotzkinWord (f - s + 1) t w₂

private def IsUpFirstWord (f t s : ℕ) (w : List MotzkinLetter) : Prop :=
  ∃ w₁ w₂, w = w₁ ++ .down :: w₂ ∧
    IsSeqOfBlocks IsUpUmberBlock (s + 1) w₁ ∧ IsNoUmberZeroMotzkinWord (s + f) t w₂

private theorem isAdmissible_pos_iff {f : ℕ} (hf : 1 ≤ f) (t : ℕ) (w : List MotzkinLetter) :
    IsAdmissibleMotzkinWord f t w ↔
      IsPureBlockWord f t w ∨
      (∃ s ∈ Finset.Icc 1 f, IsDownFirstWord f t s w) ∨
      (∃ s, IsUpFirstWord f t s w) := by
  constructor
  · intro hw
    by_cases hdown : .down ∈ w
    · by_cases hup : .up ∈ w
      · cases w with
        | nil => simp at hup
        | cons a u =>
          cases a with
          | umber =>
            have hum := hw.2.1 [] u rfl
            simp at hum
          | denim =>
            have hdn := hw.2.2 [] u rfl
            simp at hdn
          | down =>
            obtain ⟨w₁, w₂, heq, h1_nu⟩ := first_mem_split hup
            have h1_hd : w₁ = [] ∨ w₁.head? = some .down := by
              cases w₁ with
              | nil => simp at heq
              | cons b v =>
                have hb : b = .down := (List.cons.inj (by simpa using heq)).1.symm
                exact Or.inr (by simp [hb])
            have h1_nm : .umber ∉ w₁ := fun hmem ↦ by
              obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hmem
              have hum := (hw.2.1 p (q ++ .up :: w₂) (by rw [heq]; simp [List.append_assoc])).2
              exact h1_nu (by simp [hum])
            obtain ⟨s, hs⟩ := isDownDenimSeq_iff_only_down_denim.mpr ⟨h1_hd, h1_nu, h1_nm⟩
            have hs_ge1 : 1 ≤ s := by
              cases s with
              | zero =>
                obtain rfl : w₁ = [] := isDownDenimSeq_zero_eq_nil hs
                simp at heq
              | succ _ => omega
            have hs_lef : s ≤ f := by
              have hpre := hw.1.1 w₁ ⟨.up :: w₂, heq.symm⟩
              rw [isDownDenimSeq_height hs] at hpre; omega
            have hmid : wordHeight (f : ℤ) (w₁ ++ [.up]) = ((f - s + 1 : ℕ) : ℤ) := by
              rw [wordHeight_append, isDownDenimSeq_height hs, wordHeight_cons, wordHeight_nil]
              simp only [MotzkinLetter.delta_up]; omega
            refine Or.inr (Or.inl ⟨s, Finset.mem_Icc.mpr ⟨hs_ge1, hs_lef⟩, w₁, w₂, heq, hs,
              ⟨fun p ⟨r, hr⟩ ↦ ?_, ?_⟩, fun p q hpq ↦ ?_⟩)
            · have hpre := hw.1.1 (w₁ ++ .up :: p)
                ⟨r, by rw [heq, ← hr]; simp [List.append_assoc]⟩
              rwa [show w₁ ++ .up :: p = (w₁ ++ [.up]) ++ p by simp, wordHeight_append, hmid]
                at hpre
            · have h2 := hw.1.2
              rw [heq, show w₁ ++ .up :: w₂ = (w₁ ++ [.up]) ++ w₂ by simp, wordHeight_append, hmid]
                at h2
              exact h2
            · have hpre := (hw.2.1 (w₁ ++ .up :: p) q
                (by rw [heq, hpq]; simp [List.append_assoc])).1
              rwa [show w₁ ++ .up :: p = (w₁ ++ [.up]) ++ p by simp, wordHeight_append, hmid]
                at hpre
          | up =>
            obtain ⟨w₁, w₂, heq, h1_nd⟩ := first_mem_split hdown
            have h1_hd : w₁ = [] ∨ w₁.head? = some .up := by
              cases w₁ with
              | nil => simp at heq
              | cons b v =>
                have hb : b = .up := (List.cons.inj (by simpa using heq)).1.symm
                exact Or.inr (by simp [hb])
            have h1_ne : .denim ∉ w₁ := fun hmem ↦ by
              obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hmem
              have hdn := hw.2.2 p (q ++ .down :: w₂) (by rw [heq]; simp [List.append_assoc])
              exact h1_nd (by simp [hdn])
            obtain ⟨m, hm⟩ := isUpUmberSeq_iff_only_up_umber.mpr ⟨h1_hd, h1_nd, h1_ne⟩
            cases m with
            | zero =>
              obtain rfl : w₁ = [] := isUpUmberSeq_zero_eq_nil hm
              simp at heq
            | succ s =>
              have hmid : wordHeight (f : ℤ) (w₁ ++ [.down]) = ((s + f : ℕ) : ℤ) := by
                rw [wordHeight_append, isUpUmberSeq_height hm, wordHeight_cons, wordHeight_nil]
                simp only [MotzkinLetter.delta_down]; omega
              refine Or.inr (Or.inr ⟨s, w₁, w₂, heq, hm,
                ⟨fun p ⟨r, hr⟩ ↦ ?_, ?_⟩, fun p q hpq ↦ ?_⟩)
              · have hpre := hw.1.1 (w₁ ++ .down :: p)
                  ⟨r, by rw [heq, ← hr]; simp [List.append_assoc]⟩
                rwa [show w₁ ++ .down :: p = (w₁ ++ [.down]) ++ p by simp, wordHeight_append, hmid]
                  at hpre
              · have h2 := hw.1.2
                rw [heq, show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp,
                  wordHeight_append, hmid] at h2
                exact h2
              · have hpre := (hw.2.1 (w₁ ++ .down :: p) q
                  (by rw [heq, hpq]; simp [List.append_assoc])).1
                rwa [show w₁ ++ .down :: p = (w₁ ++ [.down]) ++ p by simp, wordHeight_append, hmid]
                  at hpre
      · have hnm : .umber ∉ w := fun hmem ↦ by
          obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hmem
          exact hup (by simp [(hw.2.1 p q rfl).2])
        have hhd : w = [] ∨ w.head? = some .down := by
          cases w with
          | nil => exact Or.inl rfl
          | cons a u =>
            cases a with
            | down => exact Or.inr rfl
            | up => exact absurd (by simp) hup
            | umber => exact absurd (by simp) hnm
            | denim => exact absurd (hw.2.2 [] u rfl) (by simp)
        obtain ⟨m, hm⟩ := isDownDenimSeq_iff_only_down_denim.mpr ⟨hhd, hup, hnm⟩
        have hm_pos : 1 ≤ m := by
          cases m with
          | zero => obtain rfl : w = [] := isDownDenimSeq_zero_eq_nil hm; simp at hdown
          | succ _ => omega
        have hht := hw.1.2
        rw [isDownDenimSeq_height hm] at hht
        have hlt : ¬(f ≤ t) := by omega
        have hmeq : m = f - t := by omega
        exact Or.inl (by rw [IsPureBlockWord, ite_eq_right hlt, ← hmeq]; exact hm)
    · have hne : .denim ∉ w := fun hmem ↦ by
        obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hmem
        exact hdown (by simp [hw.2.2 p q rfl])
      have hhd : w = [] ∨ w.head? = some .up := by
        cases w with
        | nil => exact Or.inl rfl
        | cons a u =>
          cases a with
          | up => exact Or.inr rfl
          | down => exact absurd (by simp) hdown
          | denim => exact absurd (by simp) hne
          | umber => exact absurd (hw.2.1 [] u rfl).2 (by simp)
      obtain ⟨m, hm⟩ := isUpUmberSeq_iff_only_up_umber.mpr ⟨hhd, hdown, hne⟩
      have hht := hw.1.2
      rw [isUpUmberSeq_height hm] at hht
      have hle : f ≤ t := by omega
      have hmeq : m = t - f := by omega
      exact Or.inl (by rw [IsPureBlockWord, ite_eq_left hle, ← hmeq]; exact hm)
  · rintro (hpure | ⟨s, hs, w₁, w₂, rfl, h1, h2⟩ | ⟨s, w₁, w₂, rfl, h1, h2⟩)
    · rw [IsPureBlockWord] at hpure
      split_ifs at hpure with hft
      · refine ⟨⟨fun p hp ↦ ?_, ?_⟩, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
        · by_cases hp0 : p = []
          · subst hp0; simp
          · exact le_of_lt (isUpUmberSeq_prefix_pos hpure hp hp0 (by omega))
        · rw [isUpUmberSeq_height hpure]; omega
        · have hpne : p ≠ [] := by
            intro h0; subst h0
            rcases (isUpUmberSeq_iff_only_up_umber.mp ⟨t - f, hpure⟩).1 with rfl | hhd
            · simp at hpq
            · rw [List.nil_append] at hpq; rw [hpq] at hhd; simp at hhd
          exact ⟨ne_of_gt (isUpUmberSeq_prefix_pos hpure ⟨.umber :: q, hpq.symm⟩ hpne (by omega)),
            isUpUmberSeq_head_mem_prefix hpure ⟨.umber :: q, hpq.symm⟩ hpne⟩
        · exact absurd (by rw [hpq]; simp) (isUpUmberSeq_noDenim hpure)
      · refine ⟨⟨fun p hp ↦ ?_, ?_⟩, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
        · have hge := isDownDenimSeq_prefix_ge hpure hp (f := (f : ℤ)); omega
        · rw [isDownDenimSeq_height hpure]; omega
        · exact absurd (by rw [hpq]; simp) (isDownDenimSeq_noUmber hpure)
        · have hpne : p ≠ [] := by
            intro h0; subst h0
            rcases (isDownDenimSeq_iff_only_down_denim.mp ⟨f - t, hpure⟩).1 with rfl | hhd
            · simp at hpq
            · rw [List.nil_append] at hpq; rw [hpq] at hhd; simp at hhd
          exact isDownDenimSeq_head_mem_prefix hpure ⟨.denim :: q, hpq.symm⟩ hpne
    · simp only [Finset.mem_Icc] at hs
      have hmid : wordHeight (f : ℤ) (w₁ ++ [.up]) = ((f - s + 1 : ℕ) : ℤ) := by
        rw [wordHeight_append, isDownDenimSeq_height h1, wordHeight_cons, wordHeight_nil]
        simp only [MotzkinLetter.delta_up]; omega
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      refine ⟨⟨fun p hp ↦ ?_, ?_⟩, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
      · rcases prefix_append_cases hp with hp1 | ⟨r, hr, rfl⟩
        · have := isDownDenimSeq_prefix_ge h1 hp1 (f := (f : ℤ)); omega
        · cases r with
          | nil => rw [List.append_nil, isDownDenimSeq_height h1]; omega
          | cons a q =>
            obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hr
            rw [show w₁ ++ .up :: q = (w₁ ++ [.up]) ++ q by simp, wordHeight_append, hmid]
            exact h2.1.1 q hq
      · rw [show w₁ ++ .up :: w₂ = (w₁ ++ [.up]) ++ w₂ by simp, wordHeight_append, hmid]
        exact h2.1.2
      · have hpre_p : p <+: w₁ ++ .up :: w₂ := ⟨.umber :: q, hpq.symm⟩
        rcases prefix_append_cases hpre_p with hp1 | ⟨r, hr, rfl⟩
        · exact absurd (prefix_not_mem_head (isDownDenimSeq_noUmber h1) hp1 hpq (by simp)) id
        · cases r with
          | nil =>
            simp only [List.append_nil] at hpq
            cases List.append_cancel_left hpq
          | cons a r' =>
            obtain ⟨rfl, hr'⟩ := List.cons_prefix_cons.mp hr
            have hpq' : w₂ = r' ++ .umber :: q := by
              have h1' : w₁ ++ (.up :: w₂) = w₁ ++ (.up :: (r' ++ .umber :: q)) := by
                simpa [List.append_assoc] using hpq
              exact (List.cons.inj (List.append_cancel_left h1')).2
            rw [show w₁ ++ .up :: r' = (w₁ ++ [.up]) ++ r' by simp, wordHeight_append, hmid]
            exact ⟨h2.2 r' q hpq', by simp⟩
      · have hpre_p : p <+: w₁ ++ .up :: w₂ := ⟨.denim :: q, hpq.symm⟩
        rcases prefix_append_cases hpre_p with hp1 | ⟨r, _, rfl⟩
        · have hpne : p ≠ [] := by
            intro h0; subst h0
            have hhd := isDownDenimSeq_succ_head h1
            have hhd_app : (w₁ ++ .up :: w₂).head? = some .down := by
              cases w₁ with | nil => simp at hhd | cons b v => simpa using hhd
            rw [hpq] at hhd_app; simp at hhd_app
          exact isDownDenimSeq_head_mem_prefix h1 hp1 hpne
        · simp [isDownDenimSeq_mem_down h1]
    · have hmid : wordHeight (f : ℤ) (w₁ ++ [.down]) = ((s + f : ℕ) : ℤ) := by
        rw [wordHeight_append, isUpUmberSeq_height h1, wordHeight_cons, wordHeight_nil]
        simp only [MotzkinLetter.delta_down]; omega
      refine ⟨⟨fun p hp ↦ ?_, ?_⟩, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
      · rcases prefix_append_cases hp with hp1 | ⟨r, hr, rfl⟩
        · by_cases hp0 : p = []
          · subst hp0; simp
          · exact le_of_lt (isUpUmberSeq_prefix_pos h1 hp1 hp0 (by omega))
        · cases r with
          | nil => rw [List.append_nil, isUpUmberSeq_height h1]; omega
          | cons a q =>
            obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hr
            rw [show w₁ ++ .down :: q = (w₁ ++ [.down]) ++ q by simp, wordHeight_append, hmid]
            exact h2.1.1 q hq
      · rw [show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp, wordHeight_append, hmid]
        exact h2.1.2
      · have hpre_p : p <+: w₁ ++ .down :: w₂ := ⟨.umber :: q, hpq.symm⟩
        rcases prefix_append_cases hpre_p with hp1 | ⟨r, hr, rfl⟩
        · have hpne : p ≠ [] := by
            intro h0; subst h0
            have hhd := isUpUmberSeq_succ_head h1
            have hhd_app : (w₁ ++ .down :: w₂).head? = some .up := by
              cases w₁ with | nil => simp at hhd | cons b v => simpa using hhd
            rw [hpq] at hhd_app; simp at hhd_app
          exact ⟨ne_of_gt (isUpUmberSeq_prefix_pos h1 hp1 hpne (by omega)),
            isUpUmberSeq_head_mem_prefix h1 hp1 hpne⟩
        · cases r with
          | nil =>
            simp only [List.append_nil] at hpq
            cases List.append_cancel_left hpq
          | cons a r' =>
            obtain ⟨rfl, hr'⟩ := List.cons_prefix_cons.mp hr
            have hpq' : w₂ = r' ++ .umber :: q := by
              have h1' : w₁ ++ (.down :: w₂) = w₁ ++ (.down :: (r' ++ .umber :: q)) := by
                simpa [List.append_assoc] using hpq
              exact (List.cons.inj (List.append_cancel_left h1')).2
            rw [show w₁ ++ .down :: r' = (w₁ ++ [.down]) ++ r' by simp, wordHeight_append, hmid]
            exact ⟨h2.2 r' q hpq', by simp [isUpUmberSeq_mem_up h1]⟩
      · have hpre_p : p <+: w₁ ++ .down :: w₂ := ⟨.denim :: q, hpq.symm⟩
        rcases prefix_append_cases hpre_p with hp1 | ⟨r, hr, rfl⟩
        · exact absurd (prefix_not_mem_head (isUpUmberSeq_noDenim h1) hp1 hpq (by simp)) id
        · cases r with
          | nil =>
            simp only [List.append_nil] at hpq
            cases List.append_cancel_left hpq
          | cons a r' =>
            obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hr
            simp

private theorem first_occ_prefix_eq {a : MotzkinLetter} {w₁ w₂ u₁ u₂ : List MotzkinLetter}
    (ha₁ : a ∉ w₁) (ha₂ : a ∉ u₁) (heq : w₁ ++ a :: w₂ = u₁ ++ a :: u₂) : w₁ = u₁ := by
  have hlen : w₁.length = u₁.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hget := congrArg (fun l : List MotzkinLetter ↦ l[w₁.length]?) heq
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt] at hget
      exact ha₂ (List.mem_of_getElem? hget.symm)
    · have hget := congrArg (fun l : List MotzkinLetter ↦ l[u₁.length]?) heq
      rw [List.getElem?_append_left hlt, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero] at hget
      exact ha₁ (List.mem_of_getElem? hget)
  have htk := congrArg (List.take w₁.length) heq
  rwa [List.take_append_of_le_length le_rfl, List.take_length, hlen,
    List.take_append_of_le_length le_rfl, List.take_length] at htk

/-- Combinatorial decomposition of `admissibleMotzkinGF f t` for `1 ≤ f` at coefficient `[z^n]`. -/
theorem admissibleMotzkinGF_pos_coeff_eq_sum {R : Type*} [CommRing R] {f : ℕ} (hf : 1 ≤ f)
    (t : ℕ) (x y α : R) (n : ℕ) :
    PowerSeries.coeff n (admissibleMotzkinGF f t x y α) =
      PowerSeries.coeff n
        ((if f ≤ t then (PowerSeries.X * invOneSubCX x) ^ (t - f)
          else (PowerSeries.C α * PowerSeries.X * invOneSubCX y) ^ (f - t)) +
          ∑ s ∈ Finset.Icc 1 f,
            (PowerSeries.C α * PowerSeries.X * invOneSubCX y) ^ s * PowerSeries.X *
              motzkinNoUmberZeroWalkGF (f - s + 1) t x y α +
          ∑ s ∈ Finset.range (n + 1),
            (PowerSeries.X * invOneSubCX x) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
              motzkinNoUmberZeroWalkGF (s + f) t x y α) := by
  rw [admissibleMotzkinGF_eq_wordGF]
  let P_down := fun w ↦ ∃ s ∈ Finset.Icc 1 f, IsDownFirstWord f t s w
  let P_up := fun w ↦ ∃ s, IsUpFirstWord f t s w
  let Q3 : ℕ → List MotzkinLetter → Prop
    | 0, w => IsPureBlockWord f t w
    | 1, w => P_down w
    | _, w => P_up w
  have hpart : ∀ w, IsAdmissibleMotzkinWord f t w ↔
      ∃ i ∈ ({0, 1, 2} : Finset ℕ), Q3 i w := fun w ↦ by
    rw [isAdmissible_pos_iff hf]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Q3,
      P_down, P_up]
  have hdisj_part : ∀ i ∈ ({0, 1, 2} : Finset ℕ), ∀ j ∈ ({0, 1, 2} : Finset ℕ), i ≠ j →
      ∀ w, Q3 i w → ¬Q3 j w := by
    have h01 : ∀ w, IsPureBlockWord f t w → ¬P_down w := by
      rintro w h0 ⟨s, hs, w₁, w₂, rfl, h1, _⟩
      simp only [Finset.mem_Icc] at hs
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [IsPureBlockWord] at h0
      split_ifs at h0 with hft
      · exact isUpUmberSeq_noDown h0 (by simp [isDownDenimSeq_mem_down h1])
      · exact isDownDenimSeq_noUp h0 (by simp)
    have h02 : ∀ w, IsPureBlockWord f t w → ¬P_up w := by
      rintro w h0 ⟨s, w₁, w₂, rfl, h1, _⟩
      rw [IsPureBlockWord] at h0
      split_ifs at h0 with hft
      · exact isUpUmberSeq_noDown h0 (by simp)
      · exact isDownDenimSeq_noUp h0 (by simp [isUpUmberSeq_mem_up h1])
    have h12 : ∀ w, P_down w → ¬P_up w := by
      rintro w ⟨s, hs, w₁, w₂, heq1, h1, _⟩ ⟨s', u₁, u₂, heq2, h2, _⟩
      simp only [Finset.mem_Icc] at hs
      obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
      have hhd1 := isDownDenimSeq_succ_head h1
      have hhd2 := isUpUmberSeq_succ_head h2
      have h1_app : (w₁ ++ .up :: w₂).head? = some .down := by
        cases w₁ with | nil => simp at hhd1 | cons b v => simpa using hhd1
      have h2_app : (u₁ ++ .down :: u₂).head? = some .up := by
        cases u₁ with | nil => simp at hhd2 | cons b v => simpa using hhd2
      rw [heq1.symm.trans heq2] at h1_app
      rw [h2_app] at h1_app; simp at h1_app
    intro i hi j hj hij w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact h01 w
    · exact h02 w
    · exact fun h1 h0 ↦ h01 w h0 h1
    · exact absurd rfl hij
    · exact h12 w
    · exact fun h2 h0 ↦ h02 w h0 h2
    · exact fun h2 h1 ↦ h12 w h1 h2
    · exact absurd rfl hij
  have hsum3 := wordGF_eq_sum_finset ({0, 1, 2} : Finset ℕ) hpart hdisj_part x y α
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum3
  change wordGF (IsAdmissibleMotzkinWord f t) x y α =
      wordGF (IsPureBlockWord f t) x y α + (wordGF P_down x y α + wordGF P_up x y α) at hsum3
  have hpure_gf : wordGF (IsPureBlockWord f t) x y α =
      if f ≤ t then (PowerSeries.X * invOneSubCX x) ^ (t - f)
      else (PowerSeries.C α * PowerSeries.X * invOneSubCX y) ^ (f - t) := by
    split_ifs with hft
    · rw [← wordGF_upUmberSeq (t - f)]
      exact wordGF_congr (fun w ↦ by simp [IsPureBlockWord, hft]) x y α
    · rw [← wordGF_downDenimSeq (f - t)]
      exact wordGF_congr (fun w ↦ by simp [IsPureBlockWord, hft]) x y α
  have hdown_gf : wordGF P_down x y α =
      ∑ s ∈ Finset.Icc 1 f,
        (PowerSeries.C α * PowerSeries.X * invOneSubCX y) ^ s * PowerSeries.X *
          motzkinNoUmberZeroWalkGF (f - s + 1) t x y α := by
    rw [wordGF_eq_sum_finset (Finset.Icc 1 f) (fun _ ↦ Iff.rfl) ?_ x y α]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      let P_u := fun w : List MotzkinLetter ↦
        ∃ w₂, w = .up :: w₂ ∧ IsNoUmberZeroMotzkinWord (f - s + 1) t w₂
      have hmul : wordGF (IsDownFirstWord f t s) x y α =
          wordGF (IsSeqOfBlocks IsDownDenimBlock s) x y α * wordGF P_u x y α := by
        refine wordGF_eq_mul_of_unique (fun w ↦ ?_) (fun w₁ r₁ u₁ r₂ h1 hr1 h2 hr2 heq ↦ ?_) x y α
        · constructor
          · rintro ⟨w₁, w₂, rfl, h1, h2⟩; exact ⟨w₁, .up :: w₂, rfl, h1, w₂, rfl, h2⟩
          · rintro ⟨w₁, _, rfl, h1, w₂, rfl, h2⟩; exact ⟨w₁, w₂, rfl, h1, h2⟩
        · rcases hr1 with ⟨w₂, rfl, _⟩; rcases hr2 with ⟨u₂, rfl, _⟩
          exact isDownDenimSeq_split_unique rfl h1 h2
            (Or.inr ⟨.up, w₂, rfl, by decide, by decide⟩)
            (Or.inr ⟨.up, u₂, rfl, by decide, by decide⟩) heq
      have hup : wordGF P_u x y α =
          PowerSeries.X * motzkinNoUmberZeroWalkGF (f - s + 1) t x y α := by
        have h1 := wordGF_eq_C_mul_X_mul .up (fun _ ↦ Iff.rfl) x y α
          (P := P_u) (Q := IsNoUmberZeroMotzkinWord (f - s + 1) t)
        simp only [MotzkinLetter.weight_up, map_one, one_mul,
          ← motzkinNoUmberZeroWalkGF_def] at h1
        exact h1
      rw [hmul, hup, wordGF_downDenimSeq]; ring
    · intro i _ j _ hij w hi hj
      rcases hi with ⟨w₁, w₂, heq1, h1, _⟩
      rcases hj with ⟨u₁, u₂, heq2, h2, _⟩
      have hw1 := first_occ_prefix_eq (isDownDenimSeq_noUp h1) (isDownDenimSeq_noUp h2)
        (heq1.symm.trans heq2)
      subst hw1
      have hh1 := isDownDenimSeq_height h1 (f : ℤ)
      have hh2 := isDownDenimSeq_height h2 (f : ℤ)
      exact hij (by omega)
  have hup_coeff : PowerSeries.coeff n (wordGF P_up x y α) =
      ∑ s ∈ Finset.range (n + 1),
        PowerSeries.coeff n
          ((PowerSeries.X * invOneSubCX x) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
            motzkinNoUmberZeroWalkGF (s + f) t x y α) := by
    have hdisj_up : ∀ i j : ℕ, i ≠ j → ∀ w, IsUpFirstWord f t i w → ¬IsUpFirstWord f t j w := by
      intro i j hij w hi hj
      rcases hi with ⟨w₁, w₂, heq1, h1, _⟩
      rcases hj with ⟨u₁, u₂, heq2, h2, _⟩
      have hw1 := first_occ_prefix_eq (isUpUmberSeq_noDown h1) (isUpUmberSeq_noDown h2)
        (heq1.symm.trans heq2)
      subst hw1
      have hh1 := isUpUmberSeq_height h1 (f : ℤ)
      have hh2 := isUpUmberSeq_height h2 (f : ℤ)
      exact hij (by omega)
    have hlen_up : ∀ s w, IsUpFirstWord f t s w → s ≤ w.length := by
      rintro s w ⟨w₁, w₂, rfl, h1, _⟩
      have := isUpUmberSeq_len h1; simp; omega
    rw [wordGF_coeff_eq_sum_range (fun _ ↦ Iff.rfl) hdisj_up hlen_up x y α n]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    let P_d := fun w : List MotzkinLetter ↦
      ∃ w₂, w = .down :: w₂ ∧ IsNoUmberZeroMotzkinWord (s + f) t w₂
    have hmul : wordGF (IsUpFirstWord f t s) x y α =
        wordGF (IsSeqOfBlocks IsUpUmberBlock (s + 1)) x y α * wordGF P_d x y α := by
      refine wordGF_eq_mul_of_unique (fun w ↦ ?_) (fun w₁ r₁ u₁ r₂ h1 hr1 h2 hr2 heq ↦ ?_) x y α
      · constructor
        · rintro ⟨w₁, w₂, rfl, h1, h2⟩; exact ⟨w₁, .down :: w₂, rfl, h1, w₂, rfl, h2⟩
        · rintro ⟨w₁, _, rfl, h1, w₂, rfl, h2⟩; exact ⟨w₁, w₂, rfl, h1, h2⟩
      · rcases hr1 with ⟨w₂, rfl, _⟩; rcases hr2 with ⟨u₂, rfl, _⟩
        exact isUpUmberSeq_split_unique rfl h1 h2
          (Or.inr ⟨.down, w₂, rfl, by decide, by decide⟩)
          (Or.inr ⟨.down, u₂, rfl, by decide, by decide⟩) heq
    have hd : wordGF P_d x y α =
        PowerSeries.C α * PowerSeries.X * motzkinNoUmberZeroWalkGF (s + f) t x y α := by
      have h1 := wordGF_eq_C_mul_X_mul .down (fun _ ↦ Iff.rfl) x y α
        (P := P_d) (Q := IsNoUmberZeroMotzkinWord (s + f) t)
      rw [MotzkinLetter.weight_down, ← motzkinNoUmberZeroWalkGF_def] at h1
      exact h1
    rw [hmul, hd, wordGF_upUmberSeq]; ring
  rw [hsum3, hpure_gf, hdown_gf]
  simp only [map_add, map_sum, hup_coeff, add_assoc]

end Papers.arxiv_2501_09208
