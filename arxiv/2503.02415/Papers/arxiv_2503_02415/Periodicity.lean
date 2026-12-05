module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Shunsuke Inenaga, "On the
   sensitivity of CDAWG-grammars", arXiv:2503.02415, https://arxiv.org/abs/2503.02415. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02415.CDAWG
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic

/-!
# Periodicity, Single-Edit Geometry, and Representative Injectivity

This module provides the combinatorics-on-words and single-edit infrastructure underlying
Sections 2 and 3 of Fujimaru and Inenaga (*On the sensitivity of CDAWG-grammars*,
`arXiv:2503.02415`).

## Main definitions
* `HasPeriod`: string periodicity predicate `w[i] = w[i + p]`.
* `SingleEdit.IsLeftNew`: occurrences of `x` in `T'` whose immediately preceding character (or
  prefix status) is new relative to `T`.
* `SingleEdit.IsCanonical`: edit-position canonicalization (`T[p] ≠ T'[p]`).
* `SingleEdit.rightNodes`: proper prefixes `R.take m` (`m < |R|`) that are right-maximal in `T`.

## Main results
* `fine_wilf`: strong Fine–Wilf periodicity lemma (`p + q - gcd p q ≤ |w| → HasPeriod w (gcd p q)`).
* `SingleEdit.three_crossing_rightChar_eq`: any three crossing occurrences `j₁ < j₂ < j₃` share
  the same right-extension character at `j₁` and `j₂`.
* `SingleEdit.card_crossingRightExts_le_two`, `SingleEdit.outDeg_le_outDeg_lexp_add_two`,
  `SingleEdit.outDeg_eq_two_of_mem_N3B`: degree bounds for crossing occurrences.
* `lexp_ne_of_strict_prefix`, `rexp_ne_of_strict_suffix`, `no_proper_shift_in_rexp`:
  universal representative injectivity and shift-exclusion lemmas.
* `SingleEdit.card_rightNodes_le_card_maximalRepeat`: `|R_nodes| ≤ |MR(T)|`.
* `SingleEdit.exists_canonical`: every `SingleEdit` admits a canonical representation with the same
  original and edited strings.
-/

namespace Papers.arxiv_2503_02415

public section

universe u
variable {α : Type u}

/-! ## Fine–Wilf Periodicity Lemma -/

/-- `HasPeriod w p` holds when `w[i] = w[i + p]` for all valid indices `i + p < w.length`. -/
@[expose] def HasPeriod (w : List α) (p : ℕ) : Prop :=
  ∀ i, (hi : i + p < w.length) → w[i]'(by omega) = w[i + p]'hi

theorem hasPeriod_mul {w : List α} {p : ℕ} (hp : HasPeriod w p) :
    ∀ k i, (hi : i + k * p < w.length) → w[i]'(by omega) = w[i + k * p]'hi := by
  intro k
  induction k with
  | zero => intro i hi; simp
  | succ k ih =>
    intro i hi
    have hmul : (k + 1) * p = k * p + p := Nat.succ_mul k p
    have h1 : i + k * p < w.length := by omega
    have h2 : (i + k * p) + p < w.length := by omega
    have hstep := hp (i + k * p) h2
    calc
      w[i]'(by omega) = w[i + k * p]'h1 := ih i h1
      _ = w[i + k * p + p]'h2 := hstep
      _ = w[i + (k + 1) * p]'hi := by congr 1; omega

theorem hasPeriod_drop {w : List α} {p : ℕ} (hp : HasPeriod w p) (d : ℕ) :
    HasPeriod (w.drop d) p := by
  intro i hi
  have h1 : d + i + p < w.length := by simp only [List.length_drop] at hi; omega
  rw [List.getElem_drop, List.getElem_drop]
  calc
    w[d + i]'(by omega) = w[d + i + p]'h1 := hp (d + i) h1
    _ = w[d + (i + p)]'(by omega) := by congr 1; omega

theorem hasPeriod_of_two_occursAt {S w : List α} {j₁ j₂ : ℕ}
    (h1 : OccursAt S w j₁) (h2 : OccursAt S w j₂) (hlt : j₁ < j₂) :
    HasPeriod w (j₂ - j₁) := by
  intro i hi
  have hi1 : i < w.length := by omega
  have hi2 : i + (j₂ - j₁) < w.length := hi
  have hj1 : j₁ + (i + (j₂ - j₁)) < S.length := by have := h1.1; omega
  have hj2 : j₂ + i < S.length := by have := h2.1; omega
  have hget1 : w[i + (j₂ - j₁)]'hi2 = S[j₁ + (i + (j₂ - j₁))]'hj1 := by
    have h := congrArg (fun l => l[i + (j₂ - j₁)]?) h1.2
    have hlen1 : i + (j₂ - j₁) < ((S.drop j₁).take w.length).length := by
      simp only [List.length_take, List.length_drop]; have := h1.1; omega
    rw [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hlen1,
      List.getElem_take, List.getElem_drop] at h
    exact (Option.some.inj h).symm
  have hget2 : w[i]'hi1 = S[j₂ + i]'hj2 := by
    have h := congrArg (fun l => l[i]?) h2.2
    have hlen2 : i < ((S.drop j₂).take w.length).length := by
      simp only [List.length_take, List.length_drop]; have := h2.1; omega
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hlen2,
      List.getElem_take, List.getElem_drop] at h
    exact (Option.some.inj h).symm
  rw [hget2, hget1]
  congr 1
  omega

/-- **Strong Fine–Wilf Lemma**: if `w` has positive periods `p` and `q` and
`p + q - gcd p q ≤ w.length`, then `w` has period `gcd p q`. -/
theorem fine_wilf : ∀ (s : ℕ) {w : List α} {p q : ℕ},
    p + q ≤ s → 0 < p → 0 < q → HasPeriod w p → HasPeriod w q →
    p + q - Nat.gcd p q ≤ w.length → HasPeriod w (Nat.gcd p q) := by
  intro s
  induction s with
  | zero => intro w p q hs hp; omega
  | succ s ih =>
    intro w p q hs hp hq hpp hpq hlen
    by_cases heq : p = q
    · subst heq; simpa [Nat.gcd_self] using hpp
    · suffices hlt_case : ∀ {a b : ℕ}, a + b ≤ s + 1 → 0 < b → b < a →
          HasPeriod w a → HasPeriod w b → a + b - Nat.gcd a b ≤ w.length →
          HasPeriod w (Nat.gcd a b) by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [Nat.gcd_comm]
          exact hlt_case (by omega) hp hlt hpq hpp (by rw [Nat.gcd_comm]; omega)
        · exact hlt_case hs hq hgt hpp hpq hlen
      intro a b hab hb hba hpa hpb hlen'
      let g := Nat.gcd a b
      have hg_eq : Nat.gcd (a - b) b = g := by
        have := Nat.gcd_sub_self_left (le_of_lt hba)
        exact this
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
      have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a b
      have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right a b
      have hg_dvd_sub : g ∣ a - b := Nat.dvd_sub hg_dvd_a hg_dvd_b
      have hge_g : g ≤ a - b := Nat.le_of_dvd (by omega) hg_dvd_sub
      have hlen_ge_2b : 2 * b ≤ w.length := by omega
      let v := w.drop b
      have hv_len : v.length = w.length - b := List.length_drop
      have hv_b : HasPeriod v b := hasPeriod_drop hpb b
      have hv_sub : HasPeriod v (a - b) := by
        intro i hi
        have hia : i + a < w.length := by omega
        rw [List.getElem_drop, List.getElem_drop]
        have h1 : w[b + i]'(by omega) = w[i]'(by omega) := by
          have := hpb i (by omega)
          have heq' : i + b = b + i := Nat.add_comm i b
          simpa [heq'] using this.symm
        have h2 : w[i]'(by omega) = w[i + a]'hia := hpa i hia
        have h3 : i + a = b + (i + (a - b)) := by omega
        exact h1.trans (h2.trans (by congr 1))
      have hv_g : HasPeriod v g := by
        rw [← hg_eq]
        exact ih (w := v) (p := a - b) (q := b) (by omega) (by omega) hb hv_sub hv_b
          (by rw [hg_eq, hv_len]; omega)
      -- Lift period `g` from `v = w.drop b` to all of `w`.
      intro i hi
      by_cases hbi : b ≤ i
      · have hv_step := hv_g (i - b) (by omega)
        rw [List.getElem_drop, List.getElem_drop] at hv_step
        have h1 : b + (i - b) = i := by omega
        have h2 : b + (i - b + g) = i + g := by omega
        simpa [h1, h2] using hv_step
      · by_cases hig : i + g < b
        · have h1 : w[i]'(by omega) = w[i + b]'(by omega) := hpb i (by omega)
          have h2 : w[i + g]'(by omega) = w[i + g + b]'(by omega) := hpb (i + g) (by omega)
          have h3 := hv_g i (by omega)
          rw [List.getElem_drop, List.getElem_drop] at h3
          calc
            w[i]'(by omega) = w[i + b]'(by omega) := h1
            _ = w[b + i]'(by omega) := by congr 1; omega
            _ = w[b + (i + g)]'(by omega) := h3
            _ = w[i + g + b]'(by omega) := by congr 1; omega
            _ = w[i + g]'(by omega) := h2.symm
        · -- Here `i < b ≤ i + g`. Write `b = k * g` (`k ≥ 1`); shift in `v` by `(k - 1) * g`.
          rcases hg_dvd_b with ⟨k, hk⟩
          have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            rw [hk0, Nat.mul_zero] at hk
            omega
          have h1 : w[i]'(by omega) = w[i + b]'(by omega) := hpb i (by omega)
          have hkm : (i + g - b) + (k - 1) * g = i := by
            have hmul : (k - 1) * g + g = b := by
              calc
                (k - 1) * g + g = (k - 1 + 1) * g := by rw [Nat.add_mul, Nat.one_mul]
                _ = k * g := by rw [Nat.sub_add_cancel hk1]
                _ = g * k := Nat.mul_comm _ _
                _ = b := hk.symm
            omega
          have hv_mul := hasPeriod_mul hv_g (k - 1) (i + g - b) (by rw [hv_len, hkm]; omega)
          rw [List.getElem_drop, List.getElem_drop] at hv_mul
          calc
            w[i]'(by omega) = w[i + b]'(by omega) := h1
            _ = w[b + ((i + g - b) + (k - 1) * g)]'(by omega) := by congr 1; omega
            _ = w[b + (i + g - b)]'(by omega) := hv_mul.symm
            _ = w[i + g]'(by omega) := by congr 1; omega

/-! ## Universal Representative Injectivity and Infinite Shift Lemma -/

/-- Any strict prefix `s₁ <+: s₂` of a substring `s₂` of `T` has a strictly earlier ending position
than `min EndPos(s₂, T)`, hence `endPos T s₁ ≠ endPos T s₂` and `lexp T s₁ ≠ lexp T s₂`. -/
theorem endPos_ne_of_strict_prefix [DecidableEq α] {T s₁ s₂ : List α}
    (hpre : s₁ <+: s₂) (hne : s₁ ≠ s₂) (hs₂ : s₂ <:+: T) :
    endPos T s₁ ≠ endPos T s₂ := by
  have hlt : s₁.length < s₂.length := by
    have hle := hpre.length_le
    by_contra hge
    exact hne (hpre.eq_of_length (by omega))
  have hne2 : (endPos T s₂).Nonempty := endPos_nonempty_iff.mpr hs₂
  let k := (endPos T s₂).min' hne2
  have hk := mem_endPos.mp (Finset.min'_mem (endPos T s₂) hne2)
  have hj1 : OccursAt T s₁ (k - s₂.length) := occursAt_prefix hpre hk.2
  have hk1_mem : k - s₂.length + s₁.length ∈ endPos T s₁ := by
    refine mem_endPos.mpr ⟨Nat.le_add_left _ _, ?_⟩
    simpa [Nat.add_sub_cancel] using hj1
  intro heq
  rw [heq] at hk1_mem
  have hle_min := Finset.min'_le (endPos T s₂) _ hk1_mem
  omega

theorem lexp_ne_of_strict_prefix [DecidableEq α] {T s₁ s₂ : List α}
    (hpre : s₁ <+: s₂) (hne : s₁ ≠ s₂) (hs₂ : s₂ <:+: T) :
    lexp T s₁ ≠ lexp T s₂ := by
  intro heq
  have hs₁ : s₁ <:+: T := hpre.isInfix.trans hs₂
  have h1 : endPos T s₁ = endPos T s₂ := by
    rw [← endPos_lexp hs₁, ← endPos_lexp hs₂, heq]
  exact endPos_ne_of_strict_prefix hpre hne hs₂ h1

/-- Dual of `endPos_ne_of_strict_prefix`: any strict suffix `w₁ <:+ w₂` of a substring `w₂` of `T`
has a strictly later beginning position than `max BegPos(w₂, T)`. -/
theorem begPos_ne_of_strict_suffix [DecidableEq α] {T w₁ w₂ : List α}
    (hsuf : w₁ <:+ w₂) (hne : w₁ ≠ w₂) (hw₂ : w₂ <:+: T) :
    begPos T w₁ ≠ begPos T w₂ := by
  have hlt : w₁.length < w₂.length := by
    have hle := hsuf.length_le
    by_contra hge
    exact hne (hsuf.eq_of_length (by omega))
  have hne2 : (begPos T w₂).Nonempty := begPos_nonempty_iff.mpr hw₂
  set j := (begPos T w₂).max' hne2
  have hj := mem_begPos.mp (Finset.max'_mem (begPos T w₂) hne2)
  have hj1 : OccursAt T w₁ (j + (w₂.length - w₁.length)) := by
    rcases hsuf with ⟨p, hp⟩
    have hplen : p.length = w₂.length - w₁.length := by
      have := congrArg List.length hp; simp only [List.length_append] at this; omega
    rcases occursAt_iff_exists.mp hj with ⟨u, v, hT, hu⟩
    refine occursAt_iff_exists.mpr ⟨u ++ p, v, ?_, by simp [hu, hplen, j]⟩
    rw [hT, ← hp]
    simp only [List.append_assoc]
  have hj1_mem : j + (w₂.length - w₁.length) ∈ begPos T w₁ := mem_begPos.mpr hj1
  intro heq
  rw [heq] at hj1_mem
  have hle_max := Finset.le_max' (begPos T w₂) _ hj1_mem
  omega

theorem rexp_ne_of_strict_suffix [DecidableEq α] {T w₁ w₂ : List α}
    (hsuf : w₁ <:+ w₂) (hne : w₁ ≠ w₂) (hw₂ : w₂ <:+: T) :
    rexp T w₁ ≠ rexp T w₂ := by
  intro heq
  have hw₁ : w₁ <:+: T := hsuf.isInfix.trans hw₂
  have h1 : begPos T w₁ = begPos T w₂ := by
    rw [← begPos_rexp hw₁, ← begPos_rexp hw₂, heq]
  exact begPos_ne_of_strict_suffix hsuf hne hw₂ h1

/-- **Infinite Shift Lemma**: a substring `w` of `T` cannot occur inside `rexp T w` at any positive
offset `t > 0`. -/
theorem no_proper_shift_in_rexp [DecidableEq α] {T w : List α}
    (hw : w <:+: T) {t : ℕ} (ht : 0 < t) :
    ¬ OccursAt (rexp T w) w t := by
  intro hocc
  have hr : rexp T w <:+: T := (rexp_rightMax hw).1
  have hne : (begPos T (rexp T w)).Nonempty := begPos_nonempty_iff.mpr hr
  set j := (begPos T (rexp T w)).max' hne
  have hj := mem_begPos.mp (Finset.max'_mem (begPos T (rexp T w)) hne)
  rcases occursAt_iff_exists.mp hj with ⟨u, v, hT, hu⟩
  rcases occursAt_iff_exists.mp hocc with ⟨a, b, hr_eq, ha⟩
  have hjt : OccursAt T w (j + t) := by
    refine occursAt_iff_exists.mpr ⟨u ++ a, b ++ v, ?_, by simp [hu, ha, j]⟩
    rw [hT, hr_eq]
    simp only [List.append_assoc]
  have hmem : j + t ∈ begPos T (rexp T w) := by
    rw [begPos_rexp hw]
    exact mem_begPos.mpr hjt
  have hle := Finset.le_max' (begPos T (rexp T w)) _ hmem
  omega

/-! ## Single-Edit Geometry and Canonicalization -/

namespace SingleEdit

theorem qp_le_p_add_one (e : SingleEdit α) : e.qp ≤ e.p + 1 := by
  cases hk : e.kind with
  | ins _ => rw [e.p_eq_length, e.qp_ins hk]
  | del _ => rw [e.p_eq_length, e.qp_del hk]; omega
  | sub _ _ => rw [e.p_eq_length, e.qp_sub hk]

theorem p_le_qp (e : SingleEdit α) : e.p ≤ e.qp := by
  cases hk : e.kind with
  | ins _ => rw [e.p_eq_length, e.qp_ins hk]; omega
  | del _ => rw [e.p_eq_length, e.qp_del hk]
  | sub _ _ => rw [e.p_eq_length, e.qp_sub hk]; omega

theorem p_le_q (e : SingleEdit α) : e.p ≤ e.q := by
  cases hk : e.kind with
  | ins _ => rw [e.p_eq_length, e.q_ins hk]
  | del _ => rw [e.p_eq_length, e.q_del hk]; omega
  | sub _ _ => rw [e.p_eq_length, e.q_sub hk]; omega

theorem orig_take_p (e : SingleEdit α) : e.orig.take e.p = e.left := by
  cases hk : e.kind with
  | ins _ => rw [e.orig_ins hk, e.p_eq_length]; simp
  | del _ => rw [e.orig_del hk, e.p_eq_length]; simp
  | sub _ _ => rw [e.orig_sub hk, e.p_eq_length]; simp

theorem edited_take_p (e : SingleEdit α) : e.edited.take e.p = e.left := by
  cases hk : e.kind with
  | ins _ => rw [e.edited_ins hk, e.p_eq_length]; simp
  | del _ => rw [e.edited_del hk, e.p_eq_length]; simp
  | sub _ _ => rw [e.edited_sub hk, e.p_eq_length]; simp

theorem orig_drop_q (e : SingleEdit α) : e.orig.drop e.q = e.right := by
  cases hk : e.kind with
  | ins _ => rw [e.orig_ins hk, e.q_ins hk]; simp
  | del _ => rw [e.orig_del hk, e.q_del hk]; simp
  | sub _ _ => rw [e.orig_sub hk, e.q_sub hk]; simp

theorem edited_drop_qp (e : SingleEdit α) : e.edited.drop e.qp = e.right := by
  cases hk : e.kind with
  | ins _ => rw [e.edited_ins hk, e.qp_ins hk]; simp
  | del _ => rw [e.edited_del hk, e.qp_del hk]; simp
  | sub _ _ => rw [e.edited_sub hk, e.qp_sub hk]; simp

theorem p_add_right_le_orig (e : SingleEdit α) : e.q + e.right.length = e.orig.length := by
  cases hk : e.kind with
  | ins _ => rw [e.orig_ins hk, e.q_ins hk, List.length_append]
  | del _ => rw [e.orig_del hk, e.q_del hk, List.length_append, List.length_cons]; omega
  | sub _ _ => rw [e.orig_sub hk, e.q_sub hk, List.length_append, List.length_cons]; omega

theorem qp_add_right_eq_edited (e : SingleEdit α) : e.qp + e.right.length = e.edited.length := by
  cases hk : e.kind with
  | ins _ => rw [e.edited_ins hk, e.qp_ins hk, List.length_append, List.length_cons]; omega
  | del _ => rw [e.edited_del hk, e.qp_del hk, List.length_append]
  | sub _ _ => rw [e.edited_sub hk, e.qp_sub hk, List.length_append, List.length_cons]; omega

theorem right_infix_orig (e : SingleEdit α) : e.right <:+: e.orig := by
  rw [← e.orig_drop_q]
  exact (List.drop_suffix _ _).isInfix

theorem left_infix_orig (e : SingleEdit α) : e.left <:+: e.orig := by
  rw [← e.orig_take_p]
  exact (List.take_prefix _ _).isInfix

theorem rightPart_eq_take_right (e : SingleEdit α) (k : ℕ) :
    e.rightPart k = e.right.take (k - e.qp) := by
  rw [e.rightPart_eq, e.edited_drop_qp]

theorem rightPart_infix_orig (e : SingleEdit α) (k : ℕ) :
    e.rightPart k <:+: e.orig := by
  rw [e.rightPart_eq_take_right]
  exact (List.take_prefix _ _).isInfix.trans e.right_infix_orig

theorem leftPart_eq_drop_left (e : SingleEdit α) (j : ℕ) :
    e.leftPart j = e.left.drop j := by
  rw [e.leftPart_eq]
  have htake : (e.edited.drop j).take (e.p - j) = (e.edited.take e.p).drop j := by
    rw [List.drop_take]
  rw [htake, e.edited_take_p]

theorem leftPart_infix_orig (e : SingleEdit α) (j : ℕ) :
    e.leftPart j <:+: e.orig := by
  rw [e.leftPart_eq_drop_left j]
  exact (List.drop_suffix _ _).isInfix.trans e.left_infix_orig

theorem occursAt_edited_left_iff (e : SingleEdit α) {x : List α} {j : ℕ}
    (hle : j + x.length ≤ e.p) :
    OccursAt e.edited x j ↔ OccursAt e.orig x j := by
  have hp_orig : e.p ≤ e.orig.length := by
    have := e.p_le_q; have := e.p_add_right_le_orig; omega
  have hp_ed : e.p ≤ e.edited.length := by
    have := e.p_le_qp; have := e.qp_add_right_eq_edited; omega
  have htake_eq : ∀ (S : List α), S.take e.p = e.left →
      (S.drop j).take x.length = (e.left.drop j).take x.length := by
    intro S hS
    calc
      (S.drop j).take x.length = ((S.drop j).take (e.p - j)).take x.length := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      _ = ((S.take e.p).drop j).take x.length := by rw [List.drop_take]
      _ = (e.left.drop j).take x.length := by rw [hS]
  simp only [occursAt_iff, htake_eq e.edited e.edited_take_p, htake_eq e.orig e.orig_take_p]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)

theorem occursAt_edited_right_iff (e : SingleEdit α) {x : List α} {j : ℕ}
    (hge : e.qp ≤ j) :
    OccursAt e.edited x j ↔ OccursAt e.orig x (j - e.qp + e.q) := by
  have hlen1 := e.p_add_right_le_orig
  have hlen2 := e.qp_add_right_eq_edited
  have hdrop1 : e.edited.drop j = e.right.drop (j - e.qp) := by
    rw [← e.edited_drop_qp, List.drop_drop, Nat.add_sub_cancel' hge]
  have hdrop2 : e.orig.drop (j - e.qp + e.q) = e.right.drop (j - e.qp) := by
    rw [Nat.add_comm (j - e.qp) e.q, ← List.drop_drop, e.orig_drop_q]
  simp only [occursAt_iff, hdrop1, hdrop2]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)

theorem infix_orig_of_not_isCrossing (e : SingleEdit α) {x : List α} {j : ℕ}
    (hocc : OccursAt e.edited x j) (hnc : ¬ e.IsCrossing j (j + x.length)) :
    x <:+: e.orig := by
  simp only [e.isCrossing_iff, not_and_or, not_le] at hnc
  rcases hnc with hgt | hlt
  · exact infix_iff_exists_occursAt.mpr
      ⟨j - e.qp + e.q, (e.occursAt_edited_right_iff (le_of_lt hgt)).mp hocc⟩
  · exact infix_iff_exists_occursAt.mpr
      ⟨j, (e.occursAt_edited_left_iff (le_of_lt hlt)).mp hocc⟩

theorem isCrossing_of_not_infix_orig (e : SingleEdit α) {x : List α} {j : ℕ}
    (hocc : OccursAt e.edited x j) (hnot : ¬ x <:+: e.orig) :
    e.IsCrossing j (j + x.length) := by
  by_contra hnc
  exact hnot (e.infix_orig_of_not_isCrossing hocc hnc)

/-- Left-new occurrence predicate for `x` at starting position `j` in `T'`: either `j = 0` and
`x` is not a prefix of `T`, or `j > 0` and `T'[j - 1] :: x ∉ Substr(T)`. -/
@[expose] def IsLeftNew (e : SingleEdit α) (x : List α) (j : ℕ) : Prop :=
  OccursAt e.edited x j ∧
    ((j = 0 ∧ ¬ x <+: e.orig) ∨
      (0 < j ∧ ∃ h : j - 1 < e.edited.length, ¬ (e.edited[j - 1]'h :: x) <:+: e.orig))

instance instDecidableIsLeftNew [DecidableEq α] (e : SingleEdit α) (x : List α) (j : ℕ) :
    Decidable (e.IsLeftNew x j) := by
  unfold IsLeftNew
  let inst : Decidable
      (∃ h : j - 1 < e.edited.length, ¬ (e.edited[j - 1]'h :: x) <:+: e.orig) :=
    if h : j - 1 < e.edited.length then
      if h2 : ¬ (e.edited[j - 1]'h :: x) <:+: e.orig then
        isTrue ⟨h, h2⟩
      else
        isFalse (fun ⟨_, h'⟩ => h2 h')
    else
      isFalse (fun ⟨h', _⟩ => h h')
  exact @instDecidableAnd _ _ _ (@instDecidableOr _ _ _ (@instDecidableAnd _ _ _ inst))

theorem isLeftNew_bounds (e : SingleEdit α) {x : List α} {j : ℕ}
    (hln : e.IsLeftNew x j) :
    j ≤ e.qp ∧ e.p < j + x.length ∧ e.qp ≤ j + x.length := by
  have hqp1 := e.qp_le_p_add_one
  rcases hln with ⟨hocc, ⟨rfl, hnotpre⟩ | ⟨hjpos, hlt, hnotinf⟩⟩
  · have hgt : e.p < x.length := by
      by_contra hle
      have hpre_ed : x <+: e.edited := by
        refine ⟨e.edited.drop x.length, ?_⟩
        have h1 := hocc.2
        simp only [List.drop_zero] at h1
        calc
          x ++ e.edited.drop x.length = e.edited.take x.length ++ e.edited.drop x.length := by
            rw [h1]
          _ = e.edited := List.take_append_drop _ _
      have hpre_L : x <+: e.left := by
        rw [← e.edited_take_p]
        rcases hpre_ed with ⟨s, hs⟩
        have hxlen : x.length ≤ e.p := by omega
        have h1 : e.edited.take x.length = x := by rw [← hs, List.take_left]
        rw [← h1]
        exact List.take_prefix_take_left hxlen
      exact hnotpre (hpre_L.trans (e.orig_take_p ▸ List.take_prefix _ _))
    omega
  · have hcons : OccursAt e.edited (e.edited[j - 1]'hlt :: x) (j - 1) := by
      refine occursAt_cons_iff.mpr ⟨?_, ⟨hlt, rfl⟩⟩
      rwa [Nat.sub_add_cancel hjpos]
    have hnot_left : ¬ (j - 1 + (e.edited[j - 1]'hlt :: x).length ≤ e.p) := by
      intro hle
      exact hnotinf (infix_iff_exists_occursAt.mpr
        ⟨j - 1, (e.occursAt_edited_left_iff hle).mp hcons⟩)
    have hnot_right : ¬ (e.qp ≤ j - 1) := by
      intro hge
      exact hnotinf (infix_iff_exists_occursAt.mpr
        ⟨j - 1 - e.qp + e.q, (e.occursAt_edited_right_iff hge).mp hcons⟩)
    simp only [List.length_cons] at hnot_left
    omega

theorem exists_leftNew_of_leftMax_not_leftMax [DecidableEq α] (e : SingleEdit α) {x : List α}
    (hlm' : LeftMax e.edited x) (hnot : ¬ LeftMax e.orig x) :
    ∃ j, e.IsLeftNew x j := by
  rcases hlm'.2 with h2 | hpre
  · have hpick : ∃ a ∈ leftExts e.edited x, ¬ (a :: x) <:+: e.orig := by
      by_contra hall
      push Not at hall
      by_cases hx_sub : x <:+: e.orig
      · have hsub : leftExts e.edited x ⊆ leftExts e.orig x := fun a ha =>
          mem_leftExts.mpr (hall a ha)
        have hcard : 2 ≤ (leftExts e.orig x).card := h2.trans (Finset.card_le_card hsub)
        exact hnot ⟨hx_sub, Or.inl hcard⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (leftExts e.edited x).card)
        exact hx_sub ((List.suffix_cons a x).isInfix.trans (hall a ha))
    rcases hpick with ⟨a, ha_mem, hnot_ax⟩
    rcases infix_iff_exists_occursAt.mp (mem_leftExts.mp ha_mem) with ⟨j₀, hj₀⟩
    have hc := occursAt_cons_iff.mp hj₀
    refine ⟨j₀ + 1, hc.1, Or.inr ⟨Nat.succ_pos j₀, hc.2.1, ?_⟩⟩
    simpa [Nat.add_sub_cancel, hc.2.2] using hnot_ax
  · have hnotpre : ¬ x <+: e.orig := fun hp =>
      hnot ⟨hp.isInfix, Or.inr hp⟩
    have h0 : OccursAt e.edited x 0 := by
      rcases hpre with ⟨v, hv⟩
      exact occursAt_iff_exists.mpr ⟨[], v, by simpa using hv.symm, rfl⟩
    exact ⟨0, h0, Or.inl ⟨rfl, hnotpre⟩⟩

theorem new_rightExt_bounds (e : SingleEdit α) {x : List α} {a : α} {j : ℕ}
    (hocc : OccursAt e.edited (x ++ [a]) j) (hnot : ¬ (x ++ [a]) <:+: e.orig) :
    j ≤ e.p ∧ e.p ≤ j + x.length ∧ e.IsCrossing j (j + x.length) := by
  have hqp1 := e.qp_le_p_add_one
  have hpqp := e.p_le_qp
  have hnot_left : ¬ (j + (x ++ [a]).length ≤ e.p) := by
    intro hle
    exact hnot (infix_iff_exists_occursAt.mpr ⟨j, (e.occursAt_edited_left_iff hle).mp hocc⟩)
  have hnot_right : ¬ (e.qp ≤ j) := by
    intro hge
    exact hnot (infix_iff_exists_occursAt.mpr
      ⟨j - e.qp + e.q, (e.occursAt_edited_right_iff hge).mp hocc⟩)
  simp only [List.length_append, List.length_singleton] at hnot_left
  exact ⟨by omega, by omega, ⟨by omega, by omega⟩⟩

/-! ## Crossing 3-Occurrence Periodicity and Out-Degree Bounds -/

/-- If `x` has three crossing occurrences `j₁ < j₂ < j₃` in `T'`, then the characters immediately
following `x` at `j₁` and `j₂` coincide. -/
theorem three_crossing_rightChar_eq (e : SingleEdit α) {x : List α} {j₁ j₂ j₃ : ℕ}
    (h1 : OccursAt e.edited x j₁) (h2 : OccursAt e.edited x j₂) (h3 : OccursAt e.edited x j₃)
    (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hc1 : e.p ≤ j₁ + x.length) (hc3 : j₃ ≤ e.qp)
    (hl1 : j₁ + x.length < e.edited.length) (hl2 : j₂ + x.length < e.edited.length) :
    e.edited[j₁ + x.length]'hl1 = e.edited[j₂ + x.length]'hl2 := by
  have hqp1 := e.qp_le_p_add_one
  let d₁ := j₂ - j₁
  let d₂ := j₃ - j₂
  have hd1_pos : 0 < d₁ := by omega
  have hd2_pos : 0 < d₂ := by omega
  have hd1_le : d₁ ≤ x.length := by omega
  have hd2_le : d₂ ≤ x.length := by omega
  have hp1 : HasPeriod x d₁ := hasPeriod_of_two_occursAt h1 h2 h12
  have hp2 : HasPeriod x d₂ := hasPeriod_of_two_occursAt h2 h3 h23
  have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
  have hfw : HasPeriod x (Nat.gcd d₁ d₂) :=
    fine_wilf (d₁ + d₂) le_rfl hd1_pos hd2_pos hp1 hp2 (by omega)
  -- Express both right characters in terms of `x`:
  have hchar1 : e.edited[j₁ + x.length]'hl1 = x[x.length - d₁]'(by omega) := by
    have hidx : x.length - d₁ < x.length := by omega
    have hlen2 : x.length - d₁ < ((e.edited.drop j₂).take x.length).length := by
      simp only [List.length_take, List.length_drop]; have := h2.1; omega
    have h := congrArg (fun l => l[x.length - d₁]?) h2.2
    rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hlen2,
      List.getElem_take, List.getElem_drop] at h
    rw [← Option.some.inj h]
    congr 1
    omega
  have hchar2 : e.edited[j₂ + x.length]'hl2 = x[x.length - d₂]'(by omega) := by
    have hidx : x.length - d₂ < x.length := by omega
    have hlen3 : x.length - d₂ < ((e.edited.drop j₃).take x.length).length := by
      simp only [List.length_take, List.length_drop]; have := h3.1; omega
    have h := congrArg (fun l => l[x.length - d₂]?) h3.2
    rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hlen3,
      List.getElem_take, List.getElem_drop] at h
    rw [← Option.some.inj h]
    congr 1
    omega
  rw [hchar1, hchar2]
  set g := Nat.gcd d₁ d₂
  have hdvd1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hdvd2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  by_cases hle : d₁ ≤ d₂
  · rcases Nat.dvd_sub hdvd2 hdvd1 with ⟨k, hk⟩
    have hkg : k * g = d₂ - d₁ := by rw [Nat.mul_comm, ← hk]
    have hmul := hasPeriod_mul hfw k (x.length - d₂) (by omega)
    exact (hmul.trans (by congr 1; omega)).symm
  · rcases Nat.dvd_sub hdvd1 hdvd2 with ⟨k, hk⟩
    have hkg : k * g = d₁ - d₂ := by rw [Nat.mul_comm, ← hk]
    have hmul := hasPeriod_mul hfw k (x.length - d₁) (by omega)
    exact hmul.trans (by congr 1; omega)

theorem card_crossingRightExts_le_two [DecidableEq α] (e : SingleEdit α) (x : List α) :
    (e.crossingRightExts x).card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < (e.crossingRightExts x).card := by omega
  obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (e.crossingRightExts x).card)
  have hsub_pos : 0 < ((e.crossingRightExts x).erase a₁ |>.erase a₂).card := by
    have h1 : ((e.crossingRightExts x).erase a₁).card = (e.crossingRightExts x).card - 1 :=
      Finset.card_erase_of_mem ha₁
    have ha₂' : a₂ ∈ (e.crossingRightExts x).erase a₁ := Finset.mem_erase.mpr ⟨h12.symm, ha₂⟩
    have h2 : (((e.crossingRightExts x).erase a₁).erase a₂).card =
        ((e.crossingRightExts x).erase a₁).card - 1 := Finset.card_erase_of_mem ha₂'
    omega
  obtain ⟨a₃, ha₃_er⟩ := Finset.card_pos.mp hsub_pos
  have ha₃_er1 := Finset.mem_erase.mp ha₃_er
  have ha₃_er2 := Finset.mem_erase.mp ha₃_er1.2
  have ha₃ : a₃ ∈ e.crossingRightExts x := ha₃_er2.2
  have h13 : a₁ ≠ a₃ := ha₃_er2.1.symm
  have h23 : a₂ ≠ a₃ := ha₃_er1.1.symm
  -- Each `a_i` has a crossing occurrence `j_i` of `x ++ [a_i]`.
  have hget : ∀ a ∈ e.crossingRightExts x,
      ∃ j, OccursAt e.edited x j ∧ e.IsCrossing j (j + x.length) ∧
        ∃ h : j + x.length < e.edited.length, e.edited[j + x.length]'h = a := by
    intro a ha
    rw [mem_crossingRightExts] at ha
    rcases ha.2 with ⟨j, hj, hocc⟩
    rw [mem_crossingBegPos, mem_begPos] at hj
    exact ⟨j, hj.1, hj.2, (occursAt_append_singleton_iff.mp hocc).2⟩
  obtain ⟨j₁, ho₁, hc₁, hl₁, hch₁⟩ := hget a₁ ha₁
  obtain ⟨j₂, ho₂, hc₂, hl₂, hch₂⟩ := hget a₂ ha₂
  obtain ⟨j₃, ho₃, hc₃, hl₃, hch₃⟩ := hget a₃ ha₃
  have hj12 : j₁ ≠ j₂ := fun h => h12 (hch₁.symm.trans (by subst h; exact hch₂))
  have hj13 : j₁ ≠ j₃ := fun h => h13 (hch₁.symm.trans (by subst h; exact hch₃))
  have hj23 : j₂ ≠ j₃ := fun h => h23 (hch₂.symm.trans (by subst h; exact hch₃))
  -- Sort `(j₁, j₂, j₃)` and apply `three_crossing_rightChar_eq` to get a contradiction!
  have hcontra : ∀ {p₁ p₂ p₃ : ℕ} {c₁ c₂ : α},
      OccursAt e.edited x p₁ → OccursAt e.edited x p₂ → OccursAt e.edited x p₃ →
      e.IsCrossing p₁ (p₁ + x.length) → e.IsCrossing p₃ (p₃ + x.length) →
      p₁ < p₂ → p₂ < p₃ →
      (hp₁ : p₁ + x.length < e.edited.length) → (hp₂ : p₂ + x.length < e.edited.length) →
      e.edited[p₁ + x.length]'hp₁ = c₁ → e.edited[p₂ + x.length]'hp₂ = c₂ →
      c₁ ≠ c₂ → False := by
    intro p₁ p₂ p₃ c₁ c₂ ho1 ho2 ho3 hcr1 hcr3 hlt1 hlt2 hlen1 hlen2 h1 h2 hne
    exact hne (h1.symm.trans ((e.three_crossing_rightChar_eq ho1 ho2 ho3 hlt1 hlt2
      hcr1.2 hcr3.1 hlen1 hlen2).trans h2))
  rcases lt_or_gt_of_ne hj12 with h12' | h21'
  · rcases lt_or_gt_of_ne hj23 with h23' | h32'
    · exact hcontra ho₁ ho₂ ho₃ hc₁ hc₃ h12' h23' hl₁ hl₂ hch₁ hch₂ h12
    · rcases lt_or_gt_of_ne hj13 with h13' | h31'
      · exact hcontra ho₁ ho₃ ho₂ hc₁ hc₂ h13' h32' hl₁ hl₃ hch₁ hch₃ h13
      · exact hcontra ho₃ ho₁ ho₂ hc₃ hc₂ h31' h12' hl₃ hl₁ hch₃ hch₁ h13.symm
  · rcases lt_or_gt_of_ne hj13 with h13' | h31'
    · exact hcontra ho₂ ho₁ ho₃ hc₂ hc₃ h21' h13' hl₂ hl₁ hch₂ hch₁ h12.symm
    · rcases lt_or_gt_of_ne hj23 with h23' | h32'
      · exact hcontra ho₂ ho₃ ho₁ hc₂ hc₁ h23' h31' hl₂ hl₃ hch₂ hch₃ h23
      · exact hcontra ho₃ ho₂ ho₁ hc₃ hc₁ h32' h21' hl₃ hl₂ hch₃ hch₂ h23.symm

theorem card_newRightExts_le_two [DecidableEq α] (e : SingleEdit α) (x : List α) :
    ((rightExts e.edited x).filter fun a => ¬ (x ++ [a]) <:+: e.orig).card ≤ 2 := by
  have hsub : ((rightExts e.edited x).filter fun a => ¬ (x ++ [a]) <:+: e.orig) ⊆
      e.crossingRightExts x := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [mem_crossingRightExts]
    refine ⟨ha.1, ?_⟩
    rcases infix_iff_exists_occursAt.mp (mem_rightExts.mp ha.1) with ⟨j, hj⟩
    have hb := e.new_rightExt_bounds hj ha.2
    exact ⟨j, Finset.mem_filter.mpr
      ⟨mem_begPos.mpr (occursAt_append_singleton_iff.mp hj).1, hb.2.2⟩, hj⟩
  exact (Finset.card_le_card hsub).trans (e.card_crossingRightExts_le_two x)

/-- Out-degree transfer: for any substring `x` of `T'` and any suffix `s` of `x` occurring in `T`,
`outDeg T' x ≤ outDeg T (lexp T s) + 2`. -/
theorem outDeg_le_outDeg_lexp_add_two [DecidableEq α] (e : SingleEdit α) {x s : List α}
    (hsuf : s <:+ x) (hs : s <:+: e.orig) :
    outDeg e.edited x ≤ outDeg e.orig (lexp e.orig s) + 2 := by
  have hsplit : outDeg e.edited x =
      ((rightExts e.edited x).filter fun a => (x ++ [a]) <:+: e.orig).card +
        ((rightExts e.edited x).filter fun a => ¬ (x ++ [a]) <:+: e.orig).card := by
    rw [outDeg_eq_card, Finset.card_filter_add_card_filter_not]
  have hold : ((rightExts e.edited x).filter fun a => (x ++ [a]) <:+: e.orig) ⊆
      rightExts e.orig (lexp e.orig s) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [mem_rightExts]
    have hsa : (s ++ [a]) <:+: e.orig := by
      rcases hsuf with ⟨p, rfl⟩
      have h1 : (s ++ [a]) <:+ (p ++ s) ++ [a] := ⟨p, by rw [List.append_assoc]⟩
      exact h1.isInfix.trans ha.2
    exact (rexp_of_same_endPos (lexp_suffix hs) (endPos_lexp hs) hsa).1
  have h1 : ((rightExts e.edited x).filter fun a => (x ++ [a]) <:+: e.orig).card ≤
      outDeg e.orig (lexp e.orig s) := Finset.card_le_card hold
  have h2 := e.card_newRightExts_le_two x
  omega

/-- Every `x ∈ N₃B` has exact out-degree `2` in `CDAWG(T')`. -/
theorem outDeg_eq_two_of_mem_N3B [DecidableEq α] (e : SingleEdit α) {x : List α}
    (hx : x ∈ e.N3B) :
    outDeg e.edited x = 2 := by
  rw [mem_N3B] at hx
  have hx_N : x ∈ e.N := (Finset.mem_sdiff.mp hx.1).1
  have hx_mr : x ∈ maximalRepeatSet e.edited := (Finset.mem_sdiff.mp hx_N).1
  have hge : 2 ≤ outDeg e.edited x := fact_outdegree e.edited_hasUniqueEndMarker hx_mr
  have hle : outDeg e.edited x ≤ 2 :=
    (Finset.card_le_card hx.2).trans (e.card_crossingRightExts_le_two x)
  omega

/-! ## `R_nodes` and Cardinality Bound `|R_nodes| ≤ |MR(T)|` -/

/-- `R_nodes`: lengths `m < |e.right|` such that `e.right.take m` is right-maximal in `e.orig`. -/
@[expose] def rightNodes [DecidableEq α] (e : SingleEdit α) : Finset ℕ :=
  (Finset.range e.right.length).filter fun m => RightMax e.orig (e.right.take m)

theorem mem_rightNodes [DecidableEq α] {e : SingleEdit α} {m : ℕ} :
    m ∈ e.rightNodes ↔ m < e.right.length ∧ RightMax e.orig (e.right.take m) := by
  simp only [rightNodes, Finset.mem_filter, Finset.mem_range]

theorem card_rightNodes_le_card_maximalRepeat [DecidableEq α] (e : SingleEdit α) :
    e.rightNodes.card ≤ (maximalRepeatSet e.orig).card := by
  have hmaps : ∀ m ∈ e.rightNodes, lexp e.orig (e.right.take m) ∈ maximalRepeatSet e.orig := by
    intro m hm
    rw [mem_rightNodes] at hm
    have hmax : Maximal e.orig (lexp e.orig (e.right.take m)) := lexp_maximal hm.2
    rw [mem_maximalRepeatSet]
    refine ⟨hmax, ?_⟩
    intro heq
    -- `e.endMarker ∉ e.right.take m`, whereas `lexp = e.orig` forces `e.right.take m` to end only
    -- at `e.orig.length`, impossible!
    have hnd : e.endMarker ∉ e.right.take m := by
      have hlast : e.right = e.right.dropLast ++ [e.endMarker] := by
        rw [← e.endMarker_at_end]
        exact (List.dropLast_append_getLast e.right_nonempty).symm
      have htake_le : e.right.take m = e.right.dropLast.take m := by
        have hlen : e.right.dropLast.length = e.right.length - 1 := List.length_dropLast
        conv_lhs => rw [hlast]
        rw [List.take_append_of_le_length (by omega)]
      rw [htake_le]
      exact fun hmem => e.endMarker_not_mem_right_init (List.mem_of_mem_take hmem)
    have hT := e.orig_hasUniqueEndMarker
    have hocc : OccursAt e.orig (e.right.take m) e.q := by
      have hq_len := e.p_add_right_le_orig
      refine ⟨by simp; omega, ?_⟩
      rw [e.orig_drop_q, List.length_take_of_le (le_of_lt hm.1)]
    have hke : e.q + m ∈ endPos e.orig (e.right.take m) := by
      have hlen : (e.right.take m).length = m := List.length_take_of_le (le_of_lt hm.1)
      refine mem_endPos.mpr ⟨by omega, ?_⟩
      simpa [hlen, Nat.add_sub_cancel] using hocc
    rw [← endPos_lexp hm.2.1, heq] at hke
    have hke' := mem_endPos.mp hke
    have hq_len := e.p_add_right_le_orig
    omega
  have hinj : Set.InjOn (fun m => lexp e.orig (e.right.take m)) e.rightNodes := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, mem_rightNodes] at hm₁ hm₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpre : e.right.take m₁ <+: e.right.take m₂ := List.take_prefix_take_left (le_of_lt hlt)
      have hne_l : e.right.take m₁ ≠ e.right.take m₂ := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take_of_le (le_of_lt hm₁.1),
          List.length_take_of_le (le_of_lt hm₂.1)] at this
        omega
      exact lexp_ne_of_strict_prefix hpre hne_l hm₂.2.1 heq
    · have hpre : e.right.take m₂ <+: e.right.take m₁ := List.take_prefix_take_left (le_of_lt hgt)
      have hne_l : e.right.take m₂ ≠ e.right.take m₁ := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take_of_le (le_of_lt hm₁.1),
          List.length_take_of_le (le_of_lt hm₂.1)] at this
        omega
      exact lexp_ne_of_strict_prefix hpre hne_l hm₁.2.1 heq.symm
  exact Finset.card_le_card_of_injOn (fun m => lexp e.orig (e.right.take m)) hmaps hinj

/-! ## Canonical Single-Edit Normalization (`T[p] ≠ T'[p]`) -/

/-- A `SingleEdit` is **canonical** when the edit position `p` is shifted to the rightmost possible
position in any constant run, so `orig[p] ≠ edited[p]`. -/
@[expose] def IsCanonical (e : SingleEdit α) : Prop :=
  match e.kind with
  | .ins c => e.right.head e.right_nonempty ≠ c
  | .del a => e.right.head e.right_nonempty ≠ a
  | .sub _ _ => True

theorem isCanonical_ins_iff {e : SingleEdit α} {c : α} (h : e.kind = .ins c) :
    e.IsCanonical ↔ e.right.head e.right_nonempty ≠ c := by simp [IsCanonical, h]

theorem orig_getElem_p_ne_edited_getElem_p {e : SingleEdit α} (hcan : e.IsCanonical) :
    ∃ (h1 : e.p < e.orig.length) (h2 : e.p < e.edited.length),
      e.orig[e.p]'h1 ≠ e.edited[e.p]'h2 := by
  have h1 : e.p < e.orig.length := by
    have := e.p_le_q; have := e.p_add_right_le_orig
    have := List.length_pos_of_ne_nil e.right_nonempty; omega
  have h2 : e.p < e.edited.length := by
    have := e.p_le_qp; have := e.qp_add_right_eq_edited
    have := List.length_pos_of_ne_nil e.right_nonempty; omega
  refine ⟨h1, h2, ?_⟩
  cases hk : e.kind with
  | ins c =>
    have hc : e.right.head e.right_nonempty ≠ c := by simpa [IsCanonical, hk] using hcan
    rcases List.exists_cons_of_ne_nil e.right_nonempty with ⟨r0, rs, hr⟩
    have hr0 : r0 ≠ c := by simpa [hr] using hc
    simp only [e.orig_ins hk, e.edited_ins hk, e.p_eq_length, hr,
      List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact hr0
  | del a =>
    have ha : e.right.head e.right_nonempty ≠ a := by simpa [IsCanonical, hk] using hcan
    rcases List.exists_cons_of_ne_nil e.right_nonempty with ⟨r0, rs, hr⟩
    have hr0 : r0 ≠ a := by simpa [hr] using ha
    simp only [e.orig_del hk, e.edited_del hk, e.p_eq_length, hr,
      List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact hr0.symm
  | sub a c =>
    have hvalid := e.kind_valid
    rw [hk] at hvalid
    simp only [e.orig_sub hk, e.edited_sub hk, e.p_eq_length,
      List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact hvalid.1

/-- Every `SingleEdit` can be normalized to a canonical `SingleEdit` with the exact same `orig`,
`edited`, and `endMarker`. -/
theorem exists_canonical (e : SingleEdit α) :
    ∃ e' : SingleEdit α,
      e'.orig = e.orig ∧ e'.edited = e.edited ∧ e'.endMarker = e.endMarker ∧ e'.IsCanonical := by
  suffices ∀ n (e : SingleEdit α), e.right.length ≤ n →
      ∃ e' : SingleEdit α,
        e'.orig = e.orig ∧ e'.edited = e.edited ∧ e'.endMarker = e.endMarker ∧ e'.IsCanonical from
    this e.right.length e le_rfl
  intro n
  induction n with
  | zero =>
    intro e hle
    have := List.length_pos_of_ne_nil e.right_nonempty
    omega
  | succ n ih =>
    intro e hle
    cases hk : e.kind with
    | sub a c =>
      exact ⟨e, rfl, rfl, rfl, by simp [IsCanonical, hk]⟩
    | ins c =>
      by_cases hhead : e.right.head e.right_nonempty = c
      · rcases List.exists_cons_of_ne_nil e.right_nonempty with ⟨r0, rs, hr⟩
        have hr0 : r0 = c := by simpa [hr] using hhead
        subst hr0
        have hvalid := e.kind_valid
        rw [hk] at hvalid
        have hrs_ne : rs ≠ [] := by
          intro h0
          have hlast := e.endMarker_at_end
          simp only [hr, h0, List.getLast_singleton] at hlast
          exact hvalid.1 hlast
        have hrs_last : rs.getLast hrs_ne = e.endMarker := by
          have := e.endMarker_at_end
          simpa [hr, List.getLast_cons hrs_ne] using this
        have hdl' : e.endMarker ∉ e.left ++ [r0] := by
          simp [e.endMarker_not_mem_left, hvalid.1.symm]
        have hdr' : e.endMarker ∉ rs.dropLast := by
          have h1 := e.endMarker_not_mem_right_init
          have hdrop : (r0 :: rs).dropLast = r0 :: rs.dropLast :=
            List.dropLast_cons_of_ne_nil hrs_ne
          rw [hr, hdrop] at h1
          exact fun h => h1 (List.mem_cons_of_mem _ h)
        have hne_d' : (e.left ++ [r0]) ++ rs ≠ [e.endMarker] := by
          have h1 : (e.left ++ [r0]) ++ rs = e.left ++ e.right := by simp [hr]
          rw [h1]
          exact hvalid.2
        let e1 : SingleEdit α :=
          ⟨e.left ++ [r0], rs, .ins r0, e.endMarker, hrs_ne, hrs_last, hdl', hdr',
            ⟨hvalid.1, hne_d'⟩⟩
        have hlen1 : e1.right.length ≤ n := by
          have : e.right.length = rs.length + 1 := by simp [hr]
          simp only [e1]; omega
        rcases ih e1 hlen1 with ⟨e', ho, hed, hm, hcan⟩
        refine ⟨e', ?_, ?_, hm, hcan⟩
        · rw [ho, e1.orig_ins rfl, e.orig_ins hk]; simp [e1, hr]
        · rw [hed, e1.edited_ins rfl, e.edited_ins hk]; simp [e1, hr]
      · exact ⟨e, rfl, rfl, rfl, by simpa [IsCanonical, hk] using hhead⟩
    | del a =>
      by_cases hhead : e.right.head e.right_nonempty = a
      · rcases List.exists_cons_of_ne_nil e.right_nonempty with ⟨r0, rs, hr⟩
        have hr0 : r0 = a := by simpa [hr] using hhead
        subst hr0
        have hvalid := e.kind_valid
        rw [hk] at hvalid
        have hrs_ne : rs ≠ [] := by
          intro h0
          have hlast := e.endMarker_at_end
          simp only [hr, h0, List.getLast_singleton] at hlast
          exact hvalid.1 hlast
        have hrs_last : rs.getLast hrs_ne = e.endMarker := by
          have := e.endMarker_at_end
          simpa [hr, List.getLast_cons hrs_ne] using this
        have hdl' : e.endMarker ∉ e.left ++ [r0] := by
          simp [e.endMarker_not_mem_left, hvalid.1.symm]
        have hdr' : e.endMarker ∉ rs.dropLast := by
          have h1 := e.endMarker_not_mem_right_init
          have hdrop : (r0 :: rs).dropLast = r0 :: rs.dropLast :=
            List.dropLast_cons_of_ne_nil hrs_ne
          rw [hr, hdrop] at h1
          exact fun h => h1 (List.mem_cons_of_mem _ h)
        have hne_d' : (e.left ++ [r0]) ++ rs ≠ [e.endMarker] := by
          have h1 : (e.left ++ [r0]) ++ rs = e.left ++ e.right := by simp [hr]
          rw [h1]
          exact hvalid.2
        let e1 : SingleEdit α :=
          ⟨e.left ++ [r0], rs, .del r0, e.endMarker, hrs_ne, hrs_last, hdl', hdr',
            ⟨hvalid.1, hne_d'⟩⟩
        have hlen1 : e1.right.length ≤ n := by
          have : e.right.length = rs.length + 1 := by simp [hr]
          simp only [e1]; omega
        rcases ih e1 hlen1 with ⟨e', ho, hed, hm, hcan⟩
        refine ⟨e', ?_, ?_, hm, hcan⟩
        · rw [ho, e1.orig_del rfl, e.orig_del hk]; simp [e1, hr]
        · rw [hed, e1.edited_del rfl, e.edited_del hk]; simp [e1, hr]
      · exact ⟨e, rfl, rfl, rfl, by simpa [IsCanonical, hk] using hhead⟩

end SingleEdit

end

end Papers.arxiv_2503_02415
