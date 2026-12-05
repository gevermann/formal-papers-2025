module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Combinatorics of
   Palindromes", arXiv:2507.13671, https://arxiv.org/abs/2507.13671. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Lex
public import Papers.arxiv_2507_13671.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lexicographically Minimal Reconstruction and Structural Bounds

This module formalizes the first half of Section 5 (`sec:alph`, `main.tex:882-1008`) of
Michael Itzhaki, *Combinatorics of Palindromes* (`arXiv:2507.13671`):

* The computable lexicographically minimal reconstruction algorithm `lexMinReconstruction`
  (I et al., SPIRE 2010) and its uniqueness characterization `IsLexMinReconstruction`.
* Observation `o:pal-set` (`main.tex:948-950`): every smaller symbol precedes a palindromic
  suffix before a palindromically independent occurrence of `σ_i`.
* Lemma `l:expo` (`main.tex:964-991`): shortest such palindromic suffixes satisfy
  `2|p_j| < |p_{j'}|` and the longest matches `Z^P_{i-2}`.
* Theorem `thm:minimal-reconstruction` (`main.tex:892-904`): all three structural and global
  alphabet-minimality properties of the lexicographically minimal reconstruction.

## Main definitions

* `Papers.arxiv_2507_13671.IsLexMinReconstruction`: predicate characterizing the lexicographically
  minimal reconstruction over `ℕ` (where `0 < 1 < 2 < …` corresponds to `σ_1 < σ_2 < σ_3 < …`).
* `Papers.arxiv_2507_13671.lexMinReconstruction`: computable left-to-right greedy reconstruction
  of `manacherArray w` over `ℕ`.
* `Papers.arxiv_2507_13671.shortestPalSuffixLen`: length of the shortest palindromic suffix
  preceded by symbol `j` before position `m` (`l:expo`).

## Main results

* `Papers.arxiv_2507_13671.lexMinReconstruction_isLexMin`: `lexMinReconstruction w` is the
  unique lexicographically minimal reconstruction of `manacherArray w`.
* `Papers.arxiv_2507_13671.exists_palindromic_suffix_for_lt`: Observation `o:pal-set`.
* `Papers.arxiv_2507_13671.shortest_palindromic_suffix_doubling` and
  `Papers.arxiv_2507_13671.longest_palindromic_suffix_isZimin`: Lemma `l:expo`.
* `Papers.arxiv_2507_13671.minimal_reconstruction_theorem`: Theorem `thm:minimal-reconstruction`
  (all three parts).
-/

public section

namespace Papers.arxiv_2507_13671

/-! ### Auxiliary: Minimal Excluded Natural Number, `List.Lex`, and Nagashita Transfer -/

/-- Minimum excluded natural number not occurring in `l : List ℕ`. -/
private def listMex (l : List ℕ) : ℕ :=
  ((List.range (l.length + 1)).find? fun c => !decide (c ∈ l)).getD l.length

private theorem listMex_spec (l : List ℕ) :
    listMex l ∉ l ∧ ∀ c < listMex l, c ∈ l := by
  have hex : ∃ c ∈ List.range (l.length + 1), (!decide (c ∈ l)) = true := by
    by_contra hall
    push Not at hall
    have hsub : Finset.range (l.length + 1) ⊆ l.toFinset := by
      intro c hc
      rw [Finset.mem_range] at hc
      rw [List.mem_toFinset]
      by_contra hnot
      exact hall c (List.mem_range.mpr hc) (by simp only [decide_eq_false hnot, Bool.not_false])
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hle := List.toFinset_card_le l
    omega
  obtain ⟨c, hc_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hval : listMex l = c := by simp only [listMex, hc_find, Option.getD_some]
  rw [hval]
  have hc_not : c ∉ l := by
    have hsome := List.find?_some (p := fun x => !decide (x ∈ l)) hc_find
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hsome
    exact hsome
  refine ⟨hc_not, fun d hd => ?_⟩
  obtain ⟨_, k, hk_lt, hk_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hc_find
  simp only [List.getElem_range] at hk_eq
  have hd_lt : d < (List.range (l.length + 1)).length := by
    rw [List.length_range]
    have := List.mem_range.mp (List.mem_of_find?_eq_some hc_find)
    omega
  have hfalse := hprev d (by omega)
  simp only [List.getElem_range, Bool.not_not, decide_eq_true_eq] at hfalse
  exact hfalse

private theorem list_lex_of_first_lt : ∀ {s t : List ℕ} {m : ℕ}
    (hs : m < s.length) (ht : m < t.length),
    (∀ k (hk : k < m), s[k]'(by omega) = t[k]'(by omega)) →
    s[m]'hs < t[m]'ht →
    List.Lex (· < ·) s t
  | [], _, _, hs, _, _, _ => by simp only [List.length_nil] at hs; omega
  | _, [], _, _, ht, _, _ => by simp only [List.length_nil] at ht; omega
  | a :: as, b :: bs, 0, _, _, _, hlt => by
    simp only [List.getElem_cons_zero] at hlt
    exact List.Lex.rel hlt
  | a :: as, b :: bs, m + 1, hs, ht, hpref, hlt => by
    have h0 := hpref 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    subst h0
    apply List.Lex.cons
    refine list_lex_of_first_lt (m := m) (by simp only [List.length_cons] at hs; omega)
      (by simp only [List.length_cons] at ht; omega) (fun k hk => ?_) ?_
    · have := hpref (k + 1) (by omega)
      simpa only [List.getElem_cons_succ] using this
    · simpa only [List.getElem_cons_succ] using hlt

private theorem list_lex_asymm : ∀ {s t : List ℕ},
    List.Lex (· < ·) s t → ¬ List.Lex (· < ·) t s := by
  intro s t h1 h2
  induction h1 with
  | nil => cases h2
  | rel hab =>
    cases h2 with
    | rel hba => exact Nat.lt_asymm hab hba
    | cons _ => exact Nat.lt_irrefl _ hab
  | cons _ ih =>
    cases h2 with
    | rel hba => exact Nat.lt_irrefl _ hba
    | cons h2' => exact ih h2'

/-- One-directional equality transfer at the end of equal-length strings `x, y`. -/
private theorem nagashita_end_dir {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    {x : List γ} {y : List δ} (hxy : SameManacher x y)
    {a b : ℕ} (hab : a < b) (hb : b < x.length)
    (hpa : (x.extract (a + 1) x.length).Palindrome)
    (hpb : (x.extract (b + 1) x.length).Palindrome)
    (heq : x[a]'(by omega) = x[b]'hb) :
    y[a]'(by rw [← hxy.length_eq]; omega) = y[b]'(by rw [← hxy.length_eq]; exact hb) := by
  have hpal := (sameManacher_iff_palindrome_extract.mp hxy).2
  have hya : (y.extract (a + 1) x.length).Palindrome :=
    (hpal (a + 1) x.length (by omega) le_rfl).mp hpa
  set b' := a + x.length - b
  have hb'_bounds : a + 1 ≤ b' ∧ b' < x.length := by omega
  have hrefl_x : (x.extract (a + 1) b').Palindrome := by
    have hrf := hpa.extract_reflect hpb le_rfl (by omega) (by omega) le_rfl
    simpa only [show a + 1 + x.length - x.length = a + 1 by omega,
      show a + 1 + x.length - (b + 1) = b' by omega] using hrf
  have hx_bb' : x[b]'hb = x[b']'(by omega) := by
    have hidx := (List.palindrome_extract_iff le_rfl).mp hpa b (by omega) hb
    rw [show a + 1 + x.length - 1 - b = b' by omega,
      List.getElem?_eq_getElem hb, List.getElem?_eq_getElem (by omega)] at hidx
    exact Option.some.inj hidx
  have hx_ab' : (x.extract a (b' + 1)).Palindrome := by
    have := (List.palindrome_extract_sub_one_add_one_iff (l := x) (a := a + 1) (b := b')
      (by omega) (by omega) hb'_bounds.2).mpr ⟨hrefl_x, by
        rw [show a + 1 - 1 = a by omega, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem hb'_bounds.2, heq, hx_bb']⟩
    simpa only [show a + 1 - 1 = a by omega] using this
  have hy_ab' : (y.extract a (b' + 1)).Palindrome :=
    (hpal a (b' + 1) (by omega) (by omega)).mp hx_ab'
  have hy_eq1 : y[a]'(by rw [← hxy.length_eq]; omega) =
      y[b']'(by rw [← hxy.length_eq]; omega) := by
    have hidx := (List.palindrome_extract_iff (by rw [← hxy.length_eq]; omega)).mp hy_ab' a
      le_rfl (by omega)
    rw [show a + (b' + 1) - 1 - a = b' by omega,
      List.getElem?_eq_getElem (by rw [← hxy.length_eq]; omega),
      List.getElem?_eq_getElem (by rw [← hxy.length_eq]; omega)] at hidx
    exact Option.some.inj hidx
  have hy_eq2 : y[b']'(by rw [← hxy.length_eq]; omega) =
      y[b]'(by rw [← hxy.length_eq]; exact hb) := by
    have hidx := (List.palindrome_extract_iff (by rw [← hxy.length_eq])).mp hya b'
      hb'_bounds.1 hb'_bounds.2
    rw [show a + 1 + x.length - 1 - b' = b by omega,
      List.getElem?_eq_getElem (by rw [← hxy.length_eq]; omega),
      List.getElem?_eq_getElem (by rw [← hxy.length_eq]; exact hb)] at hidx
    exact Option.some.inj hidx
  exact hy_eq1.trans hy_eq2

/-- Symmetric equality transfer (Lemma `l:tomo-pal` at the end of equal-length strings `w, u`). -/
private theorem nagashita_end_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {u : List β} (h : SameManacher w u)
    {i j : ℕ} (hij : i < j) (hj : j < w.length)
    (hp1 : (w.extract (i + 1) w.length).Palindrome)
    (hp2 : (w.extract (j + 1) w.length).Palindrome) :
    w[i]'(by omega) = w[j]'hj ↔
      u[i]'(by rw [← h.length_eq]; omega) = u[j]'(by rw [← h.length_eq]; exact hj) := by
  have hpal := (sameManacher_iff_palindrome_extract.mp h).2
  have hu1 : (u.extract (i + 1) u.length).Palindrome := by
    rw [← h.length_eq]; exact (hpal (i + 1) w.length (by omega) le_rfl).mp hp1
  have hu2 : (u.extract (j + 1) u.length).Palindrome := by
    rw [← h.length_eq]; exact (hpal (j + 1) w.length (by omega) le_rfl).mp hp2
  exact ⟨nagashita_end_dir h hij hj hp1 hp2,
    nagashita_end_dir h.symm hij (h.length_eq ▸ hj) hu1 hu2⟩

/-! ### Lexicographically Minimal Reconstruction (`main.tex:892-894`) -/

/-- A string `S : List ℕ` is a *lexicographically minimal reconstruction* of the Manacher array of
`w` (`thm:minimal-reconstruction`, `main.tex:893`) if `SameManacher w S` and `S ≤_lex T` for every
`T : List ℕ` with `SameManacher w T`. Here `0 < 1 < 2 < …` represents `σ_1 < σ_2 < σ_3 < …`. -/
def IsLexMinReconstruction {α : Type*} [DecidableEq α] (w : List α) (S : List ℕ) : Prop :=
  SameManacher w S ∧ ∀ T : List ℕ, SameManacher w T → S = T ∨ List.Lex (· < ·) S T

theorem isLexMinReconstruction_iff {α : Type*} [DecidableEq α] {w : List α} {S : List ℕ} :
    IsLexMinReconstruction w S ↔
      SameManacher w S ∧ ∀ T : List ℕ, SameManacher w T → S = T ∨ List.Lex (· < ·) S T := Iff.rfl

/-- One left-to-right greedy step of the I et al. (SPIRE 2010) reconstruction algorithm. -/
private def lexMinStep {α : Type*} [DecidableEq α] (w : List α) (acc : List ℕ) : ℕ :=
  let m := acc.length
  match (List.range m).find? fun i => decide (w.extract i (m + 1)).Palindrome with
  | some i => acc.getD i 0
  | none =>
    let forb := ((List.range m).filter fun i =>
      decide (w.extract (i + 1) m).Palindrome).map fun i => acc.getD i 0
    listMex forb

/-- Prefix of length `m` produced by `m` greedy steps of `lexMinStep`. -/
private def lexMinPrefix {α : Type*} [DecidableEq α] (w : List α) : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    let pref := lexMinPrefix w m
    pref ++ [lexMinStep w pref]

/-- Computable lexicographically minimal reconstruction of `manacherArray w` over `ℕ`
(I et al., SPIRE 2010; `main.tex:893, 1004`). -/
def lexMinReconstruction {α : Type*} [DecidableEq α] (w : List α) : List ℕ :=
  lexMinPrefix w w.length

private theorem length_lexMinPrefix {α : Type*} [DecidableEq α] (w : List α) (m : ℕ) :
    (lexMinPrefix w m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lexMinPrefix, List.length_append, List.length_singleton, ih]

@[simp]
theorem length_lexMinReconstruction {α : Type*} [DecidableEq α] (w : List α) :
    (lexMinReconstruction w).length = w.length :=
  length_lexMinPrefix w w.length

private theorem lexMinPrefix_take {α : Type*} [DecidableEq α] (w : List α) {m n : ℕ}
    (hmn : m ≤ n) : (lexMinPrefix w n).take m = lexMinPrefix w m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
    · simp only [lexMinPrefix]
      rw [List.take_append_of_le_length (by rw [length_lexMinPrefix]; omega)]
      exact ih (by omega)
    · exact List.take_of_length_le (by rw [length_lexMinPrefix])

private theorem lexMinPrefix_getElem {α : Type*} [DecidableEq α] (w : List α) {m n k : ℕ}
    (hkm : k < m) (hmn : m ≤ n) :
    (lexMinPrefix w n)[k]'(by rw [length_lexMinPrefix]; omega) =
      (lexMinPrefix w m)[k]'(by rw [length_lexMinPrefix]; exact hkm) := by
  have htk := lexMinPrefix_take w hmn
  have h1 : ((lexMinPrefix w n).take m)[k]'(by
      rw [List.length_take_of_le (by rw [length_lexMinPrefix]; exact hmn)]; exact hkm) =
      (lexMinPrefix w n)[k]'(by rw [length_lexMinPrefix]; omega) := List.getElem_take
  rw [← h1]
  simp only [htk]

private theorem lexMinReconstruction_getElem_eq_step {α : Type*} [DecidableEq α]
    (w : List α) {m : ℕ} (hm : m < w.length) :
    (lexMinReconstruction w)[m]'(by rw [length_lexMinReconstruction]; exact hm) =
      lexMinStep w (lexMinPrefix w m) := by
  have h1 := lexMinPrefix_getElem w (m := m + 1) (n := w.length) (k := m) (by omega) hm
  change (lexMinReconstruction w)[m]'(by rw [length_lexMinReconstruction]; exact hm) =
      (lexMinPrefix w (m + 1))[m]'(by rw [length_lexMinPrefix]; omega) at h1
  rw [h1]
  simp only [lexMinPrefix]
  rw [List.getElem_append_right (by rw [length_lexMinPrefix])]
  simp only [length_lexMinPrefix, Nat.sub_self, List.getElem_cons_zero]

/-- The first character of any nonempty `lexMinReconstruction w` is `0`. -/
theorem lexMinReconstruction_getElem_zero {α : Type*} [DecidableEq α] {w : List α}
    (hw : 0 < w.length) :
    (lexMinReconstruction w)[0]'(by rw [length_lexMinReconstruction]; exact hw) = 0 := by
  have hstep := lexMinReconstruction_getElem_eq_step w hw
  simp only [lexMinStep, length_lexMinPrefix, List.range_zero, List.find?_nil,
    List.filter_nil, List.map_nil] at hstep
  have hm0 : listMex [] = 0 := rfl
  rw [hm0] at hstep
  exact hstep

private theorem palindrome_of_length_le_one {γ : Type*} (l : List γ) (hl : l.length ≤ 1) :
    l.Palindrome := by
  cases l with
  | nil => exact List.Palindrome.nil
  | cons y ys =>
    cases ys with
    | nil => exact List.Palindrome.singleton y
    | cons z zs => simp only [List.length_cons] at hl; omega

private theorem lexMinPrefix_sameManacher {α : Type*} [DecidableEq α] (w : List α) :
    ∀ m ≤ w.length, SameManacher (w.take m) (lexMinPrefix w m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [List.take_zero (l := w), lexMinPrefix]
    refine sameManacher_iff_palindrome_extract.mpr ⟨rfl, fun a b hab hb => ?_⟩
    simp only [List.length_nil] at hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp only [List.extract_eq_take_drop, List.drop_nil, List.take_nil]
    exact ⟨fun _ => List.Palindrome.nil, fun _ => List.Palindrome.nil⟩
  | succ m ih =>
    intro hm
    have hih := ih (by omega)
    set pref := lexMinPrefix w m
    have hpref_len : pref.length = m := length_lexMinPrefix w m
    set x := lexMinStep w pref
    have hlen_w : (w.take (m + 1)).length = m + 1 := List.length_take_of_le hm
    have hlen_s : (pref ++ [x]).length = m + 1 := by
      simp only [List.length_append, List.length_singleton, hpref_len]
    rw [sameManacher_iff_palindrome_extract]
    refine ⟨?_, fun a b hab hb => ?_⟩
    · change (w.take (m + 1)).length = (pref ++ [x]).length
      rw [hlen_w, hlen_s]
    rw [hlen_w] at hb
    have hext_w : ∀ p q, q ≤ m + 1 → (w.take (m + 1)).extract p q = w.extract p q := by
      intro p q hq
      simp only [List.extract_eq_take_drop, List.drop_take, List.take_take]
      congr 1; omega
    have hext_w0 : ∀ p q, q ≤ m → (w.take m).extract p q = w.extract p q := by
      intro p q hq
      simp only [List.extract_eq_take_drop, List.drop_take, List.take_take]
      congr 1; omega
    have hpal_ih := (sameManacher_iff_palindrome_extract.mp hih).2
    rcases Nat.lt_or_eq_of_le hb with hlt | rfl
    · have hbm : b ≤ m := by omega
      have hext_s : (pref ++ [x]).extract a b = pref.extract a b := by
        simp only [List.extract_eq_take_drop,
          List.drop_append_of_le_length (by omega : a ≤ pref.length)]
        rw [List.take_append_of_le_length (by rw [List.length_drop, hpref_len]; omega)]
      change ((w.take (m + 1)).extract a b).Palindrome ↔ ((pref ++ [x]).extract a b).Palindrome
      rw [hext_w a b (by omega), ← hext_w0 a b hbm, hext_s]
      exact hpal_ih a b hab (by rw [List.length_take_of_le (by omega)]; exact hbm)
    · by_cases ham : a < m
      · change ((w.take (m + 1)).extract a (m + 1)).Palindrome ↔
            ((pref ++ [x]).extract a (m + 1)).Palindrome
        rw [hext_w a (m + 1) le_rfl]
        have hstep_w : (w.extract a (m + 1)).Palindrome ↔
            (w.extract (a + 1) m).Palindrome ∧ w[a]'(by omega) = w[m]'(by omega) := by
          have := List.palindrome_extract_sub_one_add_one_iff (l := w) (a := a + 1) (b := m)
            (by omega) (by omega) (by omega)
          rw [show a + 1 - 1 = a by omega, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
          exact this
        have hget_m : (pref ++ [x])[m]'(by rw [hlen_s]; omega) = x := by
          rw [List.getElem_append_right (by omega)]
          simp only [hpref_len, Nat.sub_self, List.getElem_cons_zero]
        have hstep_s : ((pref ++ [x]).extract a (m + 1)).Palindrome ↔
            (pref.extract (a + 1) m).Palindrome ∧ pref[a]'(by omega) = x := by
          have := List.palindrome_extract_sub_one_add_one_iff (l := pref ++ [x]) (a := a + 1)
            (b := m) (by omega) (by omega) (by rw [hlen_s]; omega)
          have hext_mid : (pref ++ [x]).extract (a + 1) m = pref.extract (a + 1) m := by
            simp only [List.extract_eq_take_drop,
              List.drop_append_of_le_length (by omega : a + 1 ≤ pref.length)]
            rw [List.take_append_of_le_length (by rw [List.length_drop, hpref_len])]
          rw [show a + 1 - 1 = a by omega, hext_mid,
            List.getElem?_eq_getElem (by rw [hlen_s]; omega),
            List.getElem?_eq_getElem (by rw [hlen_s]; omega),
            List.getElem_append_left (by omega), hget_m, Option.some.injEq] at this
          exact this
        have hmid_iff : (w.extract (a + 1) m).Palindrome ↔ (pref.extract (a + 1) m).Palindrome := by
          rw [← hext_w0 (a + 1) m le_rfl]
          exact hpal_ih (a + 1) m (by omega) (by rw [List.length_take_of_le (by omega)])
        have heq_under : (w.extract (a + 1) m).Palindrome →
            (w[a]'(by omega) = w[m]'(by omega) ↔ pref[a]'(by omega) = x) := by
          intro hmid_w
          cases hfind : (List.range m).find? (fun i => decide (w.extract i (m + 1)).Palindrome) with
          | some i =>
            have hi_lt : i < m := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hi_pal : (w.extract i (m + 1)).Palindrome :=
              of_decide_eq_true (List.find?_some
                (p := fun j => decide (w.extract j (m + 1)).Palindrome) hfind)
            have hi_step := (List.palindrome_extract_sub_one_add_one_iff (l := w) (a := i + 1)
              (b := m) (by omega) (by omega) (by omega)).mp
              (by simpa only [Nat.add_sub_cancel] using hi_pal)
            have hw_im : w[i]'(by omega) = w[m]'(by omega) := by
              rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega),
                List.getElem?_eq_getElem (by omega), Option.some.injEq] at hi_step
              exact hi_step.2
            have hx_eq : x = pref[i]'(by omega) := by
              simp only [x, lexMinStep, hpref_len, hfind]
              exact List.getD_eq_getElem pref 0 (by omega)
            rw [← hw_im, hx_eq]
            rcases lt_trichotomy a i with hai | rfl | hia
            · have hnag := nagashita_end_iff hih (i := a) (j := i) hai
                (by rw [List.length_take_of_le (by omega)]; exact hi_lt)
                (by rw [List.length_take_of_le (by omega), hext_w0 _ _ le_rfl]; exact hmid_w)
                (by rw [List.length_take_of_le (by omega), hext_w0 _ _ le_rfl]; exact hi_step.1)
              simpa only [List.getElem_take] using hnag
            · exact ⟨fun _ => rfl, fun _ => rfl⟩
            · have hnag := nagashita_end_iff hih (i := i) (j := a) hia
                (by rw [List.length_take_of_le (by omega)]; exact ham)
                (by rw [List.length_take_of_le (by omega), hext_w0 _ _ le_rfl]; exact hi_step.1)
                (by rw [List.length_take_of_le (by omega), hext_w0 _ _ le_rfl]; exact hmid_w)
              simp only [List.getElem_take] at hnag
              exact ⟨fun h => (hnag.mp h.symm).symm, fun h => (hnag.mpr h.symm).symm⟩
          | none =>
            have hno_pal : ¬ (w.extract a (m + 1)).Palindrome := by
              intro hp
              have hnone := List.find?_eq_none.mp hfind a (List.mem_range.mpr ham)
              simp only [decide_eq_true hp] at hnone
              exact hnone trivial
            have hw_ne : w[a]'(by omega) ≠ w[m]'(by omega) := fun heq =>
              hno_pal (hstep_w.mpr ⟨hmid_w, heq⟩)
            have hx_def : x = listMex (((List.range m).filter fun i =>
                decide (w.extract (i + 1) m).Palindrome).map fun i => pref.getD i 0) := by
              simp only [x, lexMinStep, hpref_len, hfind]
            have hmem_forb : pref[a]'(by omega) ∈ (((List.range m).filter fun i =>
                decide (w.extract (i + 1) m).Palindrome).map fun i => pref.getD i 0) := by
              rw [List.mem_map]
              refine ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr ham, decide_eq_true hmid_w⟩, ?_⟩
              exact List.getD_eq_getElem pref 0 (by omega)
            have hs_ne : pref[a]'(by omega) ≠ x := by
              rw [hx_def]
              intro heq
              exact (listMex_spec _).1 (heq ▸ hmem_forb)
            exact ⟨fun h => (hw_ne h).elim, fun h => (hs_ne h).elim⟩
        rw [hstep_w, hstep_s]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hmid_iff.mp h1, (heq_under h1).mp h2⟩,
          fun ⟨h1, h2⟩ => ⟨hmid_iff.mpr h1, (heq_under (hmid_iff.mpr h1)).mpr h2⟩⟩
      · refine ⟨fun _ => palindrome_of_length_le_one _ ?_,
            fun _ => palindrome_of_length_le_one _ ?_⟩
        · change ((pref ++ [x]).extract a (m + 1)).length ≤ 1
          simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, hlen_s]; omega
        · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, hlen_w]; omega

/-- `lexMinReconstruction w` has the exact same Manacher array as `w`. -/
theorem lexMinReconstruction_sameManacher {α : Type*} [DecidableEq α] (w : List α) :
    SameManacher w (lexMinReconstruction w) := by
  have h := lexMinPrefix_sameManacher w w.length le_rfl
  rwa [List.take_length] at h

/-- `lexMinReconstruction w` is the lexicographically minimal reconstruction of `manacherArray w`
over `ℕ`. -/
theorem lexMinReconstruction_isLexMin {α : Type*} [DecidableEq α] (w : List α) :
    IsLexMinReconstruction w (lexMinReconstruction w) := by
  set S := lexMinReconstruction w
  have hS : SameManacher w S := lexMinReconstruction_sameManacher w
  refine ⟨hS, fun T hT => ?_⟩
  by_cases hST : S = T
  · exact Or.inl hST
  · right
    have hlen : S.length = T.length := hS.length_eq.symm.trans hT.length_eq
    have hdiff : ∃ k ∈ List.range S.length,
        decide (S.getD k 0 ≠ T.getD k 0) = true := by
      by_contra hall
      push Not at hall
      apply hST
      apply List.ext_getElem hlen
      intro k hk1 hk2
      by_contra hne
      exact hall k (List.mem_range.mpr hk1) (decide_eq_true (by
        rw [List.getD_eq_getElem S 0 hk1, List.getD_eq_getElem T 0 hk2]; exact hne))
    obtain ⟨m, hm_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hdiff)
    have hm_lt : m < S.length := List.mem_range.mp (List.mem_of_find?_eq_some hm_find)
    have hm_w : m < w.length := by rwa [length_lexMinReconstruction] at hm_lt
    have hm_ne : S[m]'hm_lt ≠ T[m]'(hlen ▸ hm_lt) := by
      have hsome := List.find?_some (p := fun k => decide (S.getD k 0 ≠ T.getD k 0)) hm_find
      simp only [decide_eq_true_eq, List.getD_eq_getElem S 0 hm_lt,
        List.getD_eq_getElem T 0 (hlen ▸ hm_lt)] at hsome
      exact hsome
    have hpref : ∀ k (hk : k < m), S[k]'(by omega) = T[k]'(by omega) := by
      intro k hk
      obtain ⟨_, r, hr_lt, hr_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hm_find
      simp only [List.getElem_range] at hr_eq
      have hfalse := hprev k (by omega)
      simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
        List.getD_eq_getElem S 0 (by omega : k < S.length),
        List.getD_eq_getElem T 0 (by omega : k < T.length)] at hfalse
      exact hfalse
    have hm_lt_T : S[m]'hm_lt < T[m]'(hlen ▸ hm_lt) := by
      have hstep := lexMinReconstruction_getElem_eq_step w hm_w
      have hpalS := (sameManacher_iff_palindrome_extract.mp hS).2
      have hpalT := (sameManacher_iff_palindrome_extract.mp hT).2
      cases hfind : (List.range m).find? (fun i => decide (w.extract i (m + 1)).Palindrome) with
      | some i =>
        have hi_lt : i < m := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hi_pal : (w.extract i (m + 1)).Palindrome :=
          of_decide_eq_true (List.find?_some
            (p := fun j => decide (w.extract j (m + 1)).Palindrome) hfind)
        have hSp : (S.extract i (m + 1)).Palindrome := (hpalS i (m + 1) (by omega) hm_w).mp hi_pal
        have hTp : (T.extract i (m + 1)).Palindrome := (hpalT i (m + 1) (by omega) hm_w).mp hi_pal
        have hS_eq : S[i]'(by omega) = S[m]'hm_lt := by
          have hidx := (List.palindrome_extract_iff (by omega)).mp hSp i le_rfl (by omega)
          rw [show i + (m + 1) - 1 - i = m by omega, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem hm_lt] at hidx
          exact Option.some.inj hidx
        have hT_eq : T[i]'(by omega) = T[m]'(hlen ▸ hm_lt) := by
          have hidx := (List.palindrome_extract_iff (by omega)).mp hTp i le_rfl (by omega)
          rw [show i + (m + 1) - 1 - i = m by omega, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (hlen ▸ hm_lt)] at hidx
          exact Option.some.inj hidx
        exfalso
        apply hm_ne
        rw [← hS_eq, ← hT_eq]
        exact hpref i hi_lt
      | none =>
        have hSm_mex : S[m]'hm_lt = listMex (((List.range m).filter fun i =>
            decide (w.extract (i + 1) m).Palindrome).map fun i => (lexMinPrefix w m).getD i 0) := by
          simpa only [lexMinStep, length_lexMinPrefix, hfind] using hstep
        by_contra hge
        have hlt_mex : T[m]'(hlen ▸ hm_lt) < S[m]'hm_lt := by omega
        rw [hSm_mex] at hlt_mex
        have hmem := (listMex_spec _).2 _ hlt_mex
        rw [List.mem_map] at hmem
        obtain ⟨i, hi_flt, hi_eq⟩ := hmem
        obtain ⟨hi_rng, hi_pal_b⟩ := List.mem_filter.mp hi_flt
        have hi_lt : i < m := List.mem_range.mp hi_rng
        have hi_pal : (w.extract (i + 1) m).Palindrome := of_decide_eq_true hi_pal_b
        have hSi_eq : S[i]'(by omega) = T[m]'(hlen ▸ hm_lt) := by
          have h1 := lexMinPrefix_getElem w (m := m) (n := w.length) (k := i) hi_lt (by omega)
          have h2 : (lexMinPrefix w m).getD i 0 =
              (lexMinPrefix w m)[i]'(by rw [length_lexMinPrefix]; exact hi_lt) :=
            List.getD_eq_getElem (lexMinPrefix w m) 0 (by rw [length_lexMinPrefix]; exact hi_lt)
          rw [← hi_eq, h2]
          exact h1
        have hTi_eq : T[i]'(by omega) = T[m]'(hlen ▸ hm_lt) := (hpref i hi_lt).symm.trans hSi_eq
        have hTmid : (T.extract (i + 1) m).Palindrome :=
          (hpalT (i + 1) m (by omega) (by omega)).mp hi_pal
        have hTfull : (T.extract i (m + 1)).Palindrome := by
          have := (List.palindrome_extract_sub_one_add_one_iff (l := T) (a := i + 1) (b := m)
            (by omega) (by omega) (hlen ▸ hm_lt)).mpr ⟨hTmid, by
              rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega),
                List.getElem?_eq_getElem (hlen ▸ hm_lt), hTi_eq]⟩
          simpa only [Nat.add_sub_cancel] using this
        have hwfull : (w.extract i (m + 1)).Palindrome :=
          (hpalT i (m + 1) (by omega) hm_w).mpr hTfull
        have hnone := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi_lt)
        simp only [decide_eq_true hwfull] at hnone
        exact hnone trivial
    exact list_lex_of_first_lt hm_lt (hlen ▸ hm_lt) hpref hm_lt_T

/-- Uniqueness of the lexicographically minimal reconstruction over `ℕ`. -/
theorem isLexMinReconstruction_unique {α : Type*} [DecidableEq α] {w : List α} {S : List ℕ}
    (hS : IsLexMinReconstruction w S) : S = lexMinReconstruction w := by
  have h1 := hS.2 (lexMinReconstruction w) (lexMinReconstruction_sameManacher w)
  have h2 := (lexMinReconstruction_isLexMin w).2 S hS.1
  rcases h1 with heq | hlt1
  · exact heq
  · rcases h2 with heq | hlt2
    · exact heq.symm
    · exact (list_lex_asymm hlt1 hlt2).elim

/-- The alphabet of `lexMinReconstruction w` is an initial segment `{0, 1, …, k - 1}` of `ℕ`. -/
theorem lexMinReconstruction_toFinset_eq_range {α : Type*} [DecidableEq α] (w : List α) :
    (lexMinReconstruction w).toFinset = Finset.range (lexMinReconstruction w).toFinset.card := by
  have hdown : ∀ c ∈ (lexMinReconstruction w).toFinset, ∀ d < c,
      d ∈ (lexMinReconstruction w).toFinset := by
    suffices hpref : ∀ m ≤ w.length, ∀ c ∈ lexMinPrefix w m, ∀ d < c, d ∈ lexMinPrefix w m by
      intro c hc d hd
      exact List.mem_toFinset.mpr (hpref w.length le_rfl c (List.mem_toFinset.mp hc) d hd)
    intro m
    induction m with
    | zero => intro _ c hc; simp only [lexMinPrefix, List.not_mem_nil] at hc
    | succ m ih =>
      intro hm c hc d hd
      simp only [lexMinPrefix, List.mem_append, List.mem_singleton] at hc ⊢
      rcases hc with hmem | rfl
      · exact Or.inl (ih (by omega) c hmem d hd)
      · left
        cases hfind : (List.range m).find? (fun i => decide (w.extract i (m + 1)).Palindrome) with
        | some i =>
          have hi_lt : i < m := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hstep : lexMinStep w (lexMinPrefix w m) =
              (lexMinPrefix w m)[i]'(by rw [length_lexMinPrefix]; exact hi_lt) := by
            simp only [lexMinStep, length_lexMinPrefix, hfind]
            exact List.getD_eq_getElem (lexMinPrefix w m) 0
              (by rw [length_lexMinPrefix]; exact hi_lt)
          rw [hstep] at hd
          exact ih (by omega) _ (List.getElem_mem _) d hd
        | none =>
          have hstep : lexMinStep w (lexMinPrefix w m) =
              listMex (((List.range m).filter fun i =>
                decide (w.extract (i + 1) m).Palindrome).map fun i =>
                  (lexMinPrefix w m).getD i 0) := by
            simp only [lexMinStep, length_lexMinPrefix, hfind]
          rw [hstep] at hd
          have hd_mem := (listMex_spec _).2 d hd
          rw [List.mem_map] at hd_mem
          obtain ⟨i, hi_flt, hi_eq⟩ := hd_mem
          have hi_lt : i < m := List.mem_range.mp (List.mem_filter.mp hi_flt).1
          rw [← hi_eq,
            List.getD_eq_getElem (lexMinPrefix w m) 0 (by rw [length_lexMinPrefix]; exact hi_lt)]
          exact List.getElem_mem _
  set A := (lexMinReconstruction w).toFinset
  have hsub : A ⊆ Finset.range A.card := by
    intro c hc
    rw [Finset.mem_range]
    have hrg : Finset.range (c + 1) ⊆ A := by
      intro d hd
      rw [Finset.mem_range] at hd
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | rfl
      · exact hdown c hc d hlt
      · exact hc
    have hcard := Finset.card_le_card hrg
    rw [Finset.card_range] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

/-! ### Observation `o:pal-set` (`main.tex:948-950`) -/

/-- **Observation `o:pal-set`** (`main.tex:948-950`):
Let `S` be the lexicographically minimal reconstruction of `manacherArray w`, and let `m < S.length`
be a palindromically independent index with character `c = S[m]` (representing `σ_{c+1}`). Then for
every smaller symbol `j < c`, there exists an index `a < m` such that `S[a] = j` and the substring
`p_j = S.extract (a + 1) m` is a palindrome (so `[j] ++ p_j ++ [c]` is a suffix of
`S.take (m + 1)`). -/
theorem exists_palindromic_suffix_for_lt {α : Type*} [DecidableEq α] {w : List α} {S : List ℕ}
    (hS : IsLexMinReconstruction w S) {m : ℕ} (hm : m < S.length)
    (hindep : ¬ IsPalindromicallyDependent S m) {j : ℕ} (hj : j < S[m]'hm) :
    ∃ a, ∃ _ : a < m, S[a]'(by omega) = j ∧ (S.extract (a + 1) m).Palindrome ∧
      ([j] ++ S.extract (a + 1) m ++ [S[m]'hm]) <:+ S.take (m + 1) := by
  have hSeq : S = lexMinReconstruction w := isLexMinReconstruction_unique hS
  subst hSeq
  have hmw : m < w.length := by rwa [length_lexMinReconstruction] at hm
  have hsame := lexMinReconstruction_sameManacher w
  have hindep_w : ¬ IsPalindromicallyDependent w m := fun hd =>
    hindep ((hsame.isPalindromicallyDependent_iff hmw).mp hd)
  have hfind_none :
      (List.range m).find? (fun i => decide (w.extract i (m + 1)).Palindrome) = none := by
    rw [List.find?_eq_none]
    intro i hi
    simp only [decide_eq_true_eq]
    intro hp
    exact hindep_w
      ((isPalindromicallyDependent_iff_exists_ending hmw).mpr ⟨i, List.mem_range.mp hi, hp⟩)
  have hstep := lexMinReconstruction_getElem_eq_step w hmw
  simp only [lexMinStep, length_lexMinPrefix, hfind_none] at hstep
  rw [hstep] at hj
  have hmem := (listMex_spec _).2 j hj
  rw [List.mem_map] at hmem
  obtain ⟨a, ha_flt, ha_eq⟩ := hmem
  obtain ⟨ha_rng, ha_pal_b⟩ := List.mem_filter.mp ha_flt
  have ha_lt : a < m := List.mem_range.mp ha_rng
  have ha_pal_w : (w.extract (a + 1) m).Palindrome := of_decide_eq_true ha_pal_b
  have ha_pal_S : ((lexMinReconstruction w).extract (a + 1) m).Palindrome :=
    ((sameManacher_iff_palindrome_extract.mp hsame).2 (a + 1) m (by omega) (by omega)).mp ha_pal_w
  have hSa : (lexMinReconstruction w)[a]'(by omega) = j := by
    have h1 := lexMinPrefix_getElem w (m := m) (n := w.length) (k := a) ha_lt (by omega)
    have h2 : (lexMinPrefix w m).getD a 0 =
        (lexMinPrefix w m)[a]'(by rw [length_lexMinPrefix]; exact ha_lt) :=
      List.getD_eq_getElem (lexMinPrefix w m) 0 (by rw [length_lexMinPrefix]; exact ha_lt)
    rw [← ha_eq, h2]
    exact h1
  refine ⟨a, ha_lt, hSa, ha_pal_S, ?_⟩
  rw [List.suffix_iff_eq_drop]
  have hlen_ext : ((lexMinReconstruction w).extract (a + 1) m).length = m - (a + 1) := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hsub : ((lexMinReconstruction w).take (m + 1)).length = m + 1 :=
    List.length_take_of_le (by omega)
  apply List.ext_getElem
  · simp only [List.length_append, List.length_singleton, hlen_ext, List.length_drop, hsub]; omega
  · intro k hk1 hk2
    simp only [List.length_append, List.length_singleton, hlen_ext] at hk1
    rw [List.getElem_drop, List.getElem_take]
    have hdrop_idx : ((lexMinReconstruction w).take (m + 1)).length -
        ([j] ++ (lexMinReconstruction w).extract (a + 1) m ++
          [(lexMinReconstruction w)[m]'hm]).length = a := by
      rw [hsub]
      simp only [List.length_append, List.length_singleton, hlen_ext]
      omega
    have hget_rhs : (lexMinReconstruction w)[((lexMinReconstruction w).take (m + 1)).length -
        ([j] ++ (lexMinReconstruction w).extract (a + 1) m ++
          [(lexMinReconstruction w)[m]'hm]).length + k]'(by omega) =
        (lexMinReconstruction w)[a + k]'(by omega) := by congr 1; omega
    rw [hget_rhs]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [List.cons_append, List.getElem_cons_zero, Nat.add_zero]
      exact hSa.symm
    · by_cases hkm : k < m - a
      · have hlen_l : ([j] ++ (lexMinReconstruction w).extract (a + 1) m).length = m - a := by
          simp only [List.length_append, List.length_singleton, hlen_ext]; omega
        rw [List.getElem_append_left (by rw [hlen_l]; exact hkm)]
        rw [List.getElem_append_right (by simp only [List.length_singleton]; omega)]
        simp only [List.length_singleton, List.extract_eq_take_drop, List.getElem_take,
          List.getElem_drop]
        congr 1; omega
      · have hk_eq : k = m - a := by omega
        subst hk_eq
        have hlen_l : ([j] ++ (lexMinReconstruction w).extract (a + 1) m).length = m - a := by
          simp only [List.length_append, List.length_singleton, hlen_ext]; omega
        rw [List.getElem_append_right (by rw [hlen_l])]
        simp only [hlen_l, Nat.sub_self, List.getElem_cons_zero]
        congr 1; omega

/-! ### Lemma `l:expo`: Exponential Growth and Palindromic Zimin Prefix -/

/-- Length of the shortest palindromic suffix `p_j` preceding position `m` in `S` whose preceding
character is `j` (`l:expo`, `main.tex:964-966`). Returns `m` if none exists. -/
def shortestPalSuffixLen (S : List ℕ) (m j : ℕ) : ℕ :=
  ((List.range m).find? fun l =>
    decide (S.getD (m - 1 - l) (j + 1) = j ∧ (S.extract (m - l) m).Palindrome)).getD m

private theorem shortestPalSuffixLen_spec {α : Type*} [DecidableEq α] {w : List α} {S : List ℕ}
    (hS : IsLexMinReconstruction w S) {m : ℕ} (hm : m < S.length)
    (hindep : ¬ IsPalindromicallyDependent S m) {j : ℕ} (hj : j < S[m]'hm) :
    shortestPalSuffixLen S m j < m ∧
    S[m - 1 - shortestPalSuffixLen S m j]'(by omega) = j ∧
    (S.extract (m - shortestPalSuffixLen S m j) m).Palindrome ∧
    ∀ l' < shortestPalSuffixLen S m j,
      ¬ (S[m - 1 - l']'(by omega) = j ∧ (S.extract (m - l') m).Palindrome) := by
  obtain ⟨a, ha_lt, hSa, hpal_a, _⟩ := exists_palindromic_suffix_for_lt hS hm hindep hj
  have hex : ∃ l ∈ List.range m,
      decide (S.getD (m - 1 - l) (j + 1) = j ∧ (S.extract (m - l) m).Palindrome) = true := by
    refine ⟨m - 1 - a, List.mem_range.mpr (by omega), decide_eq_true ⟨?_, ?_⟩⟩
    · rw [List.getD_eq_getElem S (j + 1) (by omega)]
      have heq : S[m - 1 - (m - 1 - a)]'(by omega) = S[a]'(by omega) := by congr 1; omega
      exact heq.trans hSa
    · rwa [show m - (m - 1 - a) = a + 1 by omega]
  obtain ⟨l, hl_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hval : shortestPalSuffixLen S m j = l := by
    simp only [shortestPalSuffixLen, hl_find, Option.getD_some]
  simp only [hval]
  have hl_lt : l < m := List.mem_range.mp (List.mem_of_find?_eq_some hl_find)
  have hl_prop : S.getD (m - 1 - l) (j + 1) = j ∧ (S.extract (m - l) m).Palindrome :=
    of_decide_eq_true (List.find?_some
      (p := fun x => decide (S.getD (m - 1 - x) (j + 1) = j ∧ (S.extract (m - x) m).Palindrome))
      hl_find)
  rw [List.getD_eq_getElem S (j + 1) (by omega)] at hl_prop
  refine ⟨hl_lt, hl_prop.1, hl_prop.2, fun l' hl' hcontra => ?_⟩
  obtain ⟨_, k, hk_lt, hk_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hl_find
  simp only [List.getElem_range] at hk_eq
  have hfalse := hprev l' (by omega)
  simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not,
    List.getD_eq_getElem S (j + 1) (by omega : m - 1 - l' < S.length)] at hfalse
  exact hfalse hcontra

/-- **Lemma `l:expo`, Part 1 (Strict Doubling)** (`main.tex:964-988`):
For any two distinct symbols `j₁, j₂ < S[m]` at a palindromically independent position `m` of the
lexicographically minimal reconstruction `S`, if
`shortestPalSuffixLen S m j₁ < shortestPalSuffixLen S m j₂`, then
`2 * shortestPalSuffixLen S m j₁ < shortestPalSuffixLen S m j₂`. -/
theorem shortest_palindromic_suffix_doubling {α : Type*} [DecidableEq α] {w : List α} {S : List ℕ}
    (hS : IsLexMinReconstruction w S) {m : ℕ} (hm : m < S.length)
    (hindep : ¬ IsPalindromicallyDependent S m)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < S[m]'hm) (hj₂ : j₂ < S[m]'hm)
    (hlt : shortestPalSuffixLen S m j₁ < shortestPalSuffixLen S m j₂) :
    2 * shortestPalSuffixLen S m j₁ < shortestPalSuffixLen S m j₂ := by
  have hsp1 := shortestPalSuffixLen_spec hS hm hindep hj₁
  have hsp2 := shortestPalSuffixLen_spec hS hm hindep hj₂
  set L₁ := shortestPalSuffixLen S m j₁
  set L₂ := shortestPalSuffixLen S m j₂
  by_contra hge
  have hL1_pos : 0 < L₁ := by omega
  set d := L₂ - L₁
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ L₁ := by omega
  set P₁ := S.extract (m - L₁) m
  set P₂ := S.extract (m - L₂) m
  have hP1_len : P₁.length = L₁ := by
    simp only [P₁, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hP2_len : P₂.length = L₂ := by
    simp only [P₂, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hP1_suf : P₁ <:+ P₂ := by
    rw [List.suffix_iff_eq_drop]
    apply List.ext_getElem
    · simp only [hP1_len, List.length_drop, hP2_len]; omega
    · intro k hk1 hk2
      rw [hP1_len] at hk1
      simp only [P₁, P₂, List.extract_eq_take_drop, List.getElem_drop, List.getElem_take,
        hP2_len, hP1_len]
      congr 1; omega
  have hper2 : Cslib.Algorithms.Lean.KMP.IsPeriod P₂ d := by
    have h := (palindromicSuffix_iff_isPeriod hsp2.2.2.1 hP1_suf).mp hsp1.2.2.1
    rwa [hP2_len, hP1_len] at h
  rcases Nat.lt_or_eq_of_le hd_le with hd_lt | hd_eq
  · have hchar : S[m - 1 - (L₁ - d)]'(by omega) = j₁ := by
      have hp := hper2 (d - 1) (by rw [hP2_len]; omega)
      simp only [P₂, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop] at hp
      have h1 : S[m - L₂ + (d - 1)]'(by omega) = S[m - 1 - L₁]'(by omega) := by congr 1; omega
      have h2 : S[m - L₂ + (d - 1 + d)]'(by omega) = S[m - 1 - (L₁ - d)]'(by omega) := by
        congr 1; omega
      exact (h2.symm.trans hp.symm).trans (h1.trans hsp1.2.1)
    have hper1 : Cslib.Algorithms.Lean.KMP.IsPeriod P₁ d := by
      intro k hk
      rw [hP1_len] at hk
      have hp := hper2 (d + k) (by rw [hP2_len]; omega)
      simp only [P₁, P₂, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop] at hp ⊢
      have h1 : S[m - L₁ + k]'(by omega) = S[m - L₂ + (d + k)]'(by omega) := by congr 1; omega
      have h2 : S[m - L₂ + (d + k + d)]'(by omega) = S[m - L₁ + (k + d)]'(by omega) := by
        congr 1; omega
      exact (h1.trans hp).trans h2
    have hsub_suf : S.extract (m - (L₁ - d)) m <:+ P₁ := by
      rw [List.suffix_iff_eq_drop]
      apply List.ext_getElem
      · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, hP1_len]; omega
      · intro k hk1 hk2
        simp only [P₁, List.extract_eq_take_drop, List.getElem_drop, List.getElem_take,
          List.length_take, List.length_drop, hP1_len] at hk1 ⊢
        congr 1; omega
    have hsub_pal : (S.extract (m - (L₁ - d)) m).Palindrome := by
      rw [palindromicSuffix_iff_isPeriod hsp1.2.2.1 hsub_suf]
      have hlen_sub : (S.extract (m - (L₁ - d)) m).length = L₁ - d := by
        simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
      rw [hP1_len, hlen_sub, show L₁ - (L₁ - d) = d by omega]
      exact hper1
    exact hsp1.2.2.2 (L₁ - d) (by omega) ⟨hchar, hsub_pal⟩
  · have hL2_eq : L₂ = 2 * L₁ := by omega
    have hsym2 : S[m - 1 - L₁]'(by omega) = S[m - L₁]'(by omega) := by
      have hidx := (List.palindrome_extract_iff (by omega)).mp hsp2.2.2.1 (m - 1 - L₁)
        (by omega) (by omega)
      rw [show m - L₂ + m - 1 - (m - 1 - L₁) = m - L₁ by omega,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hidx
      exact Option.some.inj hidx
    have hsym1 : S[m - L₁]'(by omega) = S[m - 1]'(by omega) := by
      have hidx := (List.palindrome_extract_iff (by omega)).mp hsp1.2.2.1 (m - L₁)
        le_rfl (by omega)
      rw [show m - L₁ + m - 1 - (m - L₁) = m - 1 by omega,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hidx
      exact Option.some.inj hidx
    have hlast : S[m - 1 - 0]'(by omega) = j₁ := by
      have h0 : S[m - 1 - 0]'(by omega) = S[m - 1]'(by omega) := by congr 1
      exact ((h0.trans hsym1.symm).trans hsym2.symm).trans hsp1.2.1
    have hnil_pal : (S.extract (m - 0) m).Palindrome := by
      simp only [Nat.sub_zero, List.extract_eq_take_drop, Nat.sub_self, List.take_zero]
      exact List.Palindrome.nil
    exact hsp1.2.2.2 0 hL1_pos ⟨hlast, hnil_pal⟩

/-- Helper constructing the center-palindrome list `[M_k, …, M_2, p_1]` for Lemma `l:expo`. -/
private def buildZiminCenters (S : List ℕ) (m : ℕ) (ℓ : ℕ → ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | 1 => [S.extract (m - ℓ 1) m]
  | k + 2 =>
    S.extract (m - ℓ (k + 2) + ℓ (k + 1)) (m - ℓ (k + 1)) :: buildZiminCenters S m ℓ (k + 1)

/-- **Lemma `l:expo`, Part 2 (Palindromic Zimin Suffix)** (`main.tex:965-966, 989`):
At a palindromically independent index `m` with `S[m] = c ≥ 2` (paper's `σ_i`, `i = c + 1 ≥ 3`),
the longest among the `c` shortest palindromic suffixes `p_j` (`j < c`) matches `Z^P_{c - 1}`
(paper's `Z^P_{i - 2}`). -/
theorem longest_palindromic_suffix_isZimin {α : Type*} [DecidableEq α] {w : List α} {S : List ℕ}
    (hS : IsLexMinReconstruction w S) {m : ℕ} (hm : m < S.length)
    (hindep : ¬ IsPalindromicallyDependent S m) (hc2 : 2 ≤ S[m]'hm) :
    ∃ L < m, (∀ j < S[m]'hm, shortestPalSuffixLen S m j ≤ L) ∧
      (∃ j < S[m]'hm, shortestPalSuffixLen S m j = L) ∧
      IsPalindromicZimin (S[m]'hm - 1) (S.extract (m - L) m) := by
  set c := S[m]'hm
  let Lset : Finset ℕ := (Finset.range c).image (shortestPalSuffixLen S m)
  have hinj : Set.InjOn (shortestPalSuffixLen S m) (Finset.range c : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have h1 := (shortestPalSuffixLen_spec hS hm hindep hj₁).2.1
    have h2 := (shortestPalSuffixLen_spec hS hm hindep hj₂).2.1
    have hidx : S[m - 1 - shortestPalSuffixLen S m j₁]'(by omega) =
        S[m - 1 - shortestPalSuffixLen S m j₂]'(by omega) := by congr 1; omega
    exact (h1.symm.trans hidx).trans h2
  have hcard : Lset.card = c := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let ord := Lset.orderIsoOfFin hcard
  let ℓ : ℕ → ℕ := fun r => if hr : r < c then (ord ⟨r, hr⟩).1 else 0
  have hℓ_mem : ∀ r (hr : r < c), ∃ j < c, shortestPalSuffixLen S m j = ℓ r := by
    intro r hr
    have hmem : ℓ r ∈ Lset := by simp only [ℓ, hr, ↓reduceDIte]; exact (ord ⟨r, hr⟩).2
    rw [Finset.mem_image] at hmem
    obtain ⟨j, hj, hjeq⟩ := hmem
    exact ⟨j, Finset.mem_range.mp hj, hjeq⟩
  have hℓ_lt : ∀ r (hr : r < c), ℓ r < m := by
    intro r hr
    obtain ⟨j, hj, hjeq⟩ := hℓ_mem r hr
    rw [← hjeq]
    exact (shortestPalSuffixLen_spec hS hm hindep hj).1
  have hℓ_pal : ∀ r (hr : r < c), (S.extract (m - ℓ r) m).Palindrome := by
    intro r hr
    obtain ⟨j, hj, hjeq⟩ := hℓ_mem r hr
    rw [← hjeq]
    exact (shortestPalSuffixLen_spec hS hm hindep hj).2.2.1
  have hℓ_strict : ∀ r₁ r₂, r₁ < r₂ → r₂ < c → ℓ r₁ < ℓ r₂ := by
    intro r₁ r₂ h12 h2
    simp only [ℓ, show r₁ < c by omega, h2, ↓reduceDIte]
    exact ord.strictMono (Fin.mk_lt_mk.mpr h12)
  have hℓ_double : ∀ r, r + 1 < c → 2 * ℓ r < ℓ (r + 1) := by
    intro r hr
    obtain ⟨j₁, hj₁, hjeq₁⟩ := hℓ_mem r (by omega)
    obtain ⟨j₂, hj₂, hjeq₂⟩ := hℓ_mem (r + 1) hr
    have hlt := hℓ_strict r (r + 1) (by omega) hr
    rw [← hjeq₁, ← hjeq₂] at hlt ⊢
    exact shortest_palindromic_suffix_doubling hS hm hindep hj₁ hj₂ hlt
  have hℓ_pos : ∀ r, 1 ≤ r → r < c → 0 < ℓ r := by
    intro r hr1 hrc
    have h1 : 2 * ℓ 0 < ℓ 1 := hℓ_double 0 (by omega)
    rcases Nat.lt_or_eq_of_le hr1 with hgt | rfl
    · have := hℓ_strict 1 r hgt hrc; omega
    · omega
  have hbuild : ∀ k (hk1 : 1 ≤ k) (hkc : k < c),
      (buildZiminCenters S m ℓ k).length = k ∧
      (buildZiminCenters S m ℓ k).Nodup ∧
      (∀ p ∈ buildZiminCenters S m ℓ k, p.Palindrome ∧ p ≠ []) ∧
      ziminEval (buildZiminCenters S m ℓ k) = S.extract (m - ℓ k) m ∧
      (∀ p ∈ buildZiminCenters S m ℓ k,
        p.getLast? = some (S[m - 1]'(by omega)) ∨
        ∃ r, ∃ hr1 : 1 ≤ r, ∃ hrk : r < k, p.getLast? = some (S[m - 1 - ℓ r]'(by
          have := hℓ_lt r (by omega); omega))) := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro _ hkc
      cases k with
      | zero =>
        have hpos1 := hℓ_pos 1 le_rfl hkc
        have hlt1 := hℓ_lt 1 hkc
        have hlen1 : (S.extract (m - ℓ 1) m).length = ℓ 1 := by
          simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
        have hne1 : S.extract (m - ℓ 1) m ≠ [] := by
          intro h; rw [h, List.length_nil] at hlen1; omega
        refine ⟨rfl, List.nodup_singleton _, fun p hp => ?_, ziminEval_singleton _, fun p hp => ?_⟩
        · simp only [buildZiminCenters, List.mem_singleton] at hp
          rw [hp]; exact ⟨hℓ_pal 1 hkc, hne1⟩
        · simp only [buildZiminCenters, List.mem_singleton] at hp
          rw [hp]; left
          rw [List.getLast?_eq_some_getLast hne1, List.getLast_eq_getElem]
          simp only [hlen1, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
          congr 2; omega
      | succ k' =>
        obtain ⟨hlen_ih, hnd_ih, hpal_ih, heval_ih, hlast_ih⟩ := ih (by omega) (by omega)
        set k₁ := k' + 1
        set k₂ := k' + 2
        have hlt1 := hℓ_lt k₁ (by omega)
        have hlt2 := hℓ_lt k₂ hkc
        have hdb : 2 * ℓ k₁ < ℓ k₂ := hℓ_double k₁ hkc
        have hpos1 := hℓ_pos k₁ (by omega) (by omega)
        set M := S.extract (m - ℓ k₂ + ℓ k₁) (m - ℓ k₁)
        have hM_len : M.length = ℓ k₂ - 2 * ℓ k₁ := by
          simp only [M, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
        have hM_ne : M ≠ [] := by
          intro h; rw [h, List.length_nil] at hM_len; omega
        have hM_pal : M.Palindrome :=
          (hℓ_pal k₂ hkc).extract_of_le (by omega) (by omega) (by omega) (by omega)
        have hM_last : M.getLast? = some (S[m - 1 - ℓ k₁]'(by omega)) := by
          rw [List.getLast?_eq_some_getLast hM_ne, List.getLast_eq_getElem]
          simp only [M, hM_len, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
          congr 2; omega
        have hM_not_mem : M ∉ buildZiminCenters S m ℓ k₁ := by
          intro hmem
          obtain ⟨j_k1, hj_k1, hjeq_k1⟩ := hℓ_mem k₁ (by omega)
          have hsp_k1 := shortestPalSuffixLen_spec hS hm hindep hj_k1
          have hSk1 : S[m - 1 - ℓ k₁]'(by omega) = j_k1 := by
            have hidx : S[m - 1 - ℓ k₁]'(by omega) =
                S[m - 1 - shortestPalSuffixLen S m j_k1]'(by omega) := by congr 1; omega
            exact hidx.trans hsp_k1.2.1
          rcases hlast_ih M hmem with hlast0 | ⟨r, hr1, hrk1, hlastr⟩
          · rw [hM_last, Option.some.injEq] at hlast0
            have hchar0 : S[m - 1 - 0]'(by omega) = j_k1 := by
              have h0 : S[m - 1 - 0]'(by omega) = S[m - 1]'(by omega) := by congr 1
              exact (h0.trans hlast0.symm).trans hSk1
            have hnil_pal : (S.extract (m - 0) m).Palindrome := by
              simp only [Nat.sub_zero, List.extract_eq_take_drop, Nat.sub_self, List.take_zero]
              exact List.Palindrome.nil
            exact hsp_k1.2.2.2 0 (by omega) ⟨hchar0, hnil_pal⟩
          · rw [hM_last, Option.some.injEq] at hlastr
            obtain ⟨j_r, hj_r, hjeq_r⟩ := hℓ_mem r (by omega)
            have hSr : S[m - 1 - ℓ r]'(by have := hℓ_lt r (by omega); omega) = j_r := by
              have hidx : S[m - 1 - ℓ r]'(by have := hℓ_lt r (by omega); omega) =
                  S[m - 1 - shortestPalSuffixLen S m j_r]'(by omega) := by congr 1; omega
              exact hidx.trans (shortestPalSuffixLen_spec hS hm hindep hj_r).2.1
            have hjeq : j_k1 = j_r := (hSk1.symm.trans hlastr).trans hSr
            have hℓ_eq : ℓ k₁ = ℓ r := by rw [← hjeq_k1, ← hjeq_r, hjeq]
            have hlt_r := hℓ_strict r k₁ hrk1 (by omega)
            omega
        have hbuild_ne : buildZiminCenters S m ℓ k₁ ≠ [] := by
          intro h; rw [h, List.length_nil] at hlen_ih; omega
        have heval_step : ziminEval (M :: buildZiminCenters S m ℓ k₁) = S.extract (m - ℓ k₂) m := by
          cases hb : buildZiminCenters S m ℓ k₁ with
          | nil => exact (hbuild_ne hb).elim
          | cons q qs =>
            rw [ziminEval_cons_cons, ← hb, heval_ih]
            have hpref_eq : S.extract (m - ℓ k₁) m =
                S.extract (m - ℓ k₂) (m - ℓ k₂ + ℓ k₁) := by
              apply List.ext_getElem
              · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
              · intro t ht1 ht2
                simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at ht1
                simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
                have hsym1 := (List.palindrome_extract_iff (by omega)).mp (hℓ_pal k₁ (by omega))
                  (m - ℓ k₁ + t) (by omega) (by omega)
                have hsym2 := (List.palindrome_extract_iff (by omega)).mp (hℓ_pal k₂ hkc)
                  (m - ℓ k₂ + t) (by omega) (by omega)
                rw [show m - ℓ k₁ + m - 1 - (m - ℓ k₁ + t) = m - 1 - t by omega,
                  List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem (by omega)] at hsym1
                rw [show m - ℓ k₂ + m - 1 - (m - ℓ k₂ + t) = m - 1 - t by omega,
                  List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem (by omega)] at hsym2
                exact (Option.some.inj hsym1).trans (Option.some.inj hsym2).symm
            conv_lhs => arg 1; arg 1; rw [hpref_eq]
            have hlen_p : (S.extract (m - ℓ k₂) (m - ℓ k₂ + ℓ k₁)).length = ℓ k₁ := by
              simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
            have hlen_s : (S.extract (m - ℓ k₁) m).length = ℓ k₁ := by
              simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
            apply List.ext_getElem
            · simp only [List.length_append, hlen_p, hM_len, hlen_s, List.extract_eq_take_drop,
                List.length_take, List.length_drop]; omega
            · intro t ht1 ht2
              simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at ht2
              rw [List.getElem_append]
              split_ifs with h1
              · rw [List.getElem_append]
                split_ifs with h2
                · simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
                · rw [hlen_p] at h2
                  simp only [M, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop,
                    hlen_p]
                  congr 1; omega
              · rw [List.length_append, hlen_p, hM_len] at h1
                simp only [List.length_append, hlen_p, hM_len, List.extract_eq_take_drop,
                  List.getElem_take, List.getElem_drop]
                congr 1; omega
        have hstep_def : buildZiminCenters S m ℓ k₂ = M :: buildZiminCenters S m ℓ k₁ := rfl
        rw [hstep_def]
        refine ⟨by simp only [List.length_cons, hlen_ih]; rfl,
          List.nodup_cons.mpr ⟨hM_not_mem, hnd_ih⟩,
          fun p hp => ?_, heval_step, fun p hp => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hmem
          · exact ⟨hM_pal, hM_ne⟩
          · exact hpal_ih p hmem
        · rcases List.mem_cons.mp hp with rfl | hmem
          · exact Or.inr ⟨k₁, by omega, by omega, hM_last⟩
          · rcases hlast_ih p hmem with h0 | ⟨r, hr1, hrk1, hr_eq⟩
            · exact Or.inl h0
            · exact Or.inr ⟨r, hr1, by omega, hr_eq⟩
  obtain ⟨hlen_b, hnd_b, hpal_b, heval_b, _⟩ := hbuild (c - 1) (by omega) (by omega)
  refine ⟨ℓ (c - 1), hℓ_lt (c - 1) (by omega), fun j hj => ?_, hℓ_mem (c - 1) (by omega),
    isPalindromicZimin_iff.mpr ⟨buildZiminCenters S m ℓ (c - 1), hlen_b, hnd_b, hpal_b,
      heval_b.symm⟩⟩
  have hmem : shortestPalSuffixLen S m j ∈ Lset :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  let r := ord.symm ⟨shortestPalSuffixLen S m j, hmem⟩
  have hr_eq : ℓ r.1 = shortestPalSuffixLen S m j := by
    simp only [ℓ, r.2, ↓reduceDIte]
    exact congrArg Subtype.val (ord.apply_symm_apply ⟨shortestPalSuffixLen S m j, hmem⟩)
  rw [← hr_eq]
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt r.2) with hlt | heq
  · exact le_of_lt (hℓ_strict r.1 (c - 1) hlt (by omega))
  · rw [heq]

/-! ### Theorem `thm:minimal-reconstruction` (`main.tex:892-904`) -/

/-- **Theorem `thm:minimal-reconstruction`** (`main.tex:892-904`):
Let `S : List ℕ` be the lexicographically minimal reconstruction of `manacherArray w` (where
`0 < 1 < 2 < …` represents `σ_1 < σ_2 < σ_3 < …`, so `σ_i` with `i ≥ 3` corresponds to `c ≥ 2`
and `Z^P_{i-2}` corresponds to `Z^P_{c-1}`). Then:
1. Every first occurrence `m` of a symbol `c = S[m] ≥ 2` is preceded by a substring `S.extract a m`
   (`1 ≤ a < m`) matching `Z^P_{c - 1}` (and hence `2 ^ (c - 1) ≤ m`).
2. Every occurrence `m` of a symbol `c = S[m] ≥ 2` is either palindromically dependent in `S` or
   preceded by a substring `S.extract a m` (`1 ≤ a < m`) matching `Z^P_{c - 1}`.
3. `S` has globally minimal alphabet size: for any alphabet type `β` and any reconstruction
   `T : List β` with `SameManacher w T`, `S.toFinset.card ≤ T.toFinset.card`. -/
theorem minimal_reconstruction_theorem {α : Type*} [DecidableEq α] {w : List α} {S : List ℕ}
    (hS : IsLexMinReconstruction w S) :
    (∀ m (hm : m < S.length), 2 ≤ S[m]'hm →
      (∀ k (hk : k < m), S[k]'(by omega) ≠ S[m]'hm) →
      ∃ a, 1 ≤ a ∧ a < m ∧ IsPalindromicZimin (S[m]'hm - 1) (S.extract a m)) ∧
    (∀ m (hm : m < S.length), 2 ≤ S[m]'hm →
      IsPalindromicallyDependent S m ∨
        ∃ a, 1 ≤ a ∧ a < m ∧ IsPalindromicZimin (S[m]'hm - 1) (S.extract a m)) ∧
    (∀ {β : Type*} [DecidableEq β] (T : List β), SameManacher w T →
      S.toFinset.card ≤ T.toFinset.card) := by
  have hpart2 : ∀ m (hm : m < S.length), 2 ≤ S[m]'hm →
      IsPalindromicallyDependent S m ∨
        ∃ a, 1 ≤ a ∧ a < m ∧ IsPalindromicZimin (S[m]'hm - 1) (S.extract a m) := by
    intro m hm hc2
    by_cases hdep : IsPalindromicallyDependent S m
    · exact Or.inl hdep
    · right
      obtain ⟨L, hLm, _, _, hzim⟩ := longest_palindromic_suffix_isZimin hS hm hdep hc2
      have hLpos : 1 ≤ L := by
        have hlen := hzim.length_ge
        have hext_len : (S.extract (m - L) m).length = L := by
          simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
        rw [hext_len] at hlen
        have h2 : 2 ≤ 2 ^ (S[m]'hm - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (S[m]'hm - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact ⟨m - L, by omega, by omega, hzim⟩
  refine ⟨fun m hm hc2 hfirst => ?_, hpart2, fun {β} _ T hT => ?_⟩
  · rcases hpart2 m hm hc2 with hdep | hzim
    · exfalso
      obtain ⟨i, him, hpal⟩ := (isPalindromicallyDependent_iff_exists_ending hm).mp hdep
      have heq : S[i]'(by omega) = S[m]'hm := by
        have hidx := (List.palindrome_extract_iff hm).mp hpal i le_rfl (by omega)
        rw [show i + (m + 1) - 1 - i = m by omega, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem hm] at hidx
        exact Option.some.inj hidx
      exact hfirst i him heq
    · exact hzim
  · have hSeq : S = lexMinReconstruction w := isLexMinReconstruction_unique hS
    subst hSeq
    set S := lexMinReconstruction w
    set k := S.toFinset.card
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · omega
    · have hrg : S.toFinset = Finset.range k := lexMinReconstruction_toFinset_eq_range w
      have hc_mem : k - 1 ∈ S.toFinset := by rw [hrg, Finset.mem_range]; omega
      have hc_in : k - 1 ∈ S := List.mem_toFinset.mp hc_mem
      have hex_m : ∃ m ∈ List.range S.length, decide (S.getD m 0 = k - 1) = true := by
        rw [List.mem_iff_getElem] at hc_in
        obtain ⟨m, hm, hSm⟩ := hc_in
        exact ⟨m, List.mem_range.mpr hm, decide_eq_true (by
          rw [List.getD_eq_getElem S 0 hm]; exact hSm)⟩
      obtain ⟨m, hm_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_m)
      have hm_lt : m < S.length := List.mem_range.mp (List.mem_of_find?_eq_some hm_find)
      have hSm : S[m]'hm_lt = k - 1 := by
        have hsome := List.find?_some (p := fun i => decide (S.getD i 0 = k - 1)) hm_find
        simp only [decide_eq_true_eq, List.getD_eq_getElem S 0 hm_lt] at hsome
        exact hsome
      have hfirst_m : ∀ i (hi : i < m), S[i]'(by omega) ≠ k - 1 := by
        intro i hi
        obtain ⟨_, r, hr_lt, hr_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hm_find
        simp only [List.getElem_range] at hr_eq
        have hfalse := hprev i (by omega)
        simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not,
          List.getD_eq_getElem S 0 (by omega : i < S.length)] at hfalse
        exact hfalse
      have hindep_m : ¬ IsPalindromicallyDependent S m := by
        intro hdep
        obtain ⟨i, him, hpal⟩ := (isPalindromicallyDependent_iff_exists_ending hm_lt).mp hdep
        have heq : S[i]'(by omega) = S[m]'hm_lt := by
          have hidx := (List.palindrome_extract_iff hm_lt).mp hpal i le_rfl (by omega)
          rw [show i + (m + 1) - 1 - i = m by omega, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem hm_lt] at hidx
          exact Option.some.inj hidx
        exact hfirst_m i him (heq.trans hSm)
      have hST : SameManacher S T := (lexMinReconstruction_sameManacher w).symm.trans hT
      have hlen_ST : S.length = T.length := hST.length_eq
      let idx : Fin k → ℕ := fun r =>
        if _ : r.1 < k - 1 then m - 1 - shortestPalSuffixLen S m r.1 else m
      have hidx_le : ∀ r : Fin k, idx r ≤ m := fun r => by
        simp only [idx]; split_ifs <;> omega
      have hidx_lt : ∀ r : Fin k, idx r < S.length := fun r => by have := hidx_le r; omega
      have hidx_S : ∀ r : Fin k, S[idx r]'(hidx_lt r) = r.1 := by
        intro r
        by_cases hr : r.1 < k - 1
        · simp only [idx, hr, ↓reduceDIte]
          have hr_lt : r.1 < S[m]'hm_lt := by rw [hSm]; exact hr
          exact (shortestPalSuffixLen_spec hS hm_lt hindep_m hr_lt).2.1
        · have hreq : r.1 = k - 1 := by omega
          simp only [idx, hr, ↓reduceDIte]
          rw [hSm, hreq]
      have hidx_pal : ∀ r : Fin k, (S.extract (idx r + 1) m).Palindrome := by
        intro r
        by_cases hr : r.1 < k - 1
        · simp only [idx, hr, ↓reduceDIte]
          have hr_lt : r.1 < S[m]'hm_lt := by rw [hSm]; exact hr
          have hsp := shortestPalSuffixLen_spec hS hm_lt hindep_m hr_lt
          have heq : m - 1 - shortestPalSuffixLen S m r.1 + 1 =
              m - shortestPalSuffixLen S m r.1 := by omega
          rw [heq]
          exact hsp.2.2.1
        · simp only [idx, hr, ↓reduceDIte]
          have hnil : S.extract (m + 1) m = [] := by
            simp only [List.extract_eq_take_drop, show m - (m + 1) = 0 by omega, List.take_zero]
          rw [hnil]
          exact List.Palindrome.nil
      let f : Fin k → T.toFinset := fun r =>
        ⟨T[idx r]'(by rw [← hlen_ST]; exact hidx_lt r),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hinj : Function.Injective f := by
        intro r₁ r₂ heq
        have hTeq : T[idx r₁]'(by rw [← hlen_ST]; exact hidx_lt r₁) =
            T[idx r₂]'(by rw [← hlen_ST]; exact hidx_lt r₂) := congrArg Subtype.val heq
        by_contra hne
        have hidx_ne : idx r₁ ≠ idx r₂ := by
          intro hi_eq
          apply hne
          apply Fin.ext
          have hSe : S[idx r₁]'(hidx_lt r₁) = S[idx r₂]'(hidx_lt r₂) := by congr 1
          rw [hidx_S r₁, hidx_S r₂] at hSe
          exact hSe
        have hpalST := (sameManacher_iff_palindrome_extract.mp hST).2
        have hTpal : ∀ r : Fin k, (T.extract (idx r + 1) m).Palindrome := by
          intro r
          by_cases hlt_m : idx r < m
          · exact (hpalST (idx r + 1) m (by omega) (by omega)).mp (hidx_pal r)
          · have hnil : T.extract (idx r + 1) m = [] := by
              simp only [List.extract_eq_take_drop, show m - (idx r + 1) = 0 by omega,
                List.take_zero]
            rw [hnil]; exact List.Palindrome.nil
        rcases Nat.lt_or_gt_of_ne hidx_ne with h12 | h21
        · have hnag := nagashita_palindrome_eq hST.symm (n := m) h12 (hidx_le r₂)
            (by rw [← hlen_ST]; exact hm_lt) (hTpal r₁) (hTpal r₂) hTeq
          have hSeq' := hnag.2.2
          rw [hidx_S r₁, hidx_S r₂] at hSeq'
          exact hne (Fin.ext hSeq')
        · have hnag := nagashita_palindrome_eq hST.symm (n := m) h21 (hidx_le r₁)
            (by rw [← hlen_ST]; exact hm_lt) (hTpal r₂) (hTpal r₁) hTeq.symm
          have hSeq' := hnag.2.2
          rw [hidx_S r₂, hidx_S r₁] at hSeq'
          exact hne (Fin.ext hSeq'.symm)
      have hcard := Fintype.card_le_of_injective f hinj
      simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

end Papers.arxiv_2507_13671
