module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.LowerPellBijection

/-!
# Upper-Bounded Carlitz--Arndt Bijection and Auxiliary Composition Bijections

Formalizes the combinatorial bijection connecting upper-bounded generalized Carlitz--Arndt
compositions `CA_{\le k}(n)` to restricted compositions `Q_{\le k}(n)` over `{1, 1', 2, 4, 6, ...}`,
together with the explicit table/figure checks and the Section 4 printed `2^a` vs. `2a` erratum
counterexample from Section 4 of Brian Hopkins and Aram Tangboonduangjit, *"Arndt and Carlitz
Compositions"* (`ArndtCarlitz.tex`, `arXiv:2512.12354`), while publicly re-exporting the
lower-bounded bijection `\label{aclowerP}` from
`Papers.arxiv_2512_12354.LowerPellBijection`:

- **Forward map and properties**:
  - `Papers.arxiv_2512_12354.upperCAToQList`
  - `Papers.arxiv_2512_12354.upperCAToQList_def`
  - `Papers.arxiv_2512_12354.upperCAToQList_nil`
  - `Papers.arxiv_2512_12354.upperCAToQList_singleton`
  - `Papers.arxiv_2512_12354.upperCAToQList_cons_cons`
  - `Papers.arxiv_2512_12354.sum_map_val_upperCAToQList`
  - `Papers.arxiv_2512_12354.upperCAToQList_cond`
- **Accumulator inverse map and properties**:
  - `Papers.arxiv_2512_12354.qToUpperCAAcc`
  - `Papers.arxiv_2512_12354.qToUpperCAAcc_def`
  - `Papers.arxiv_2512_12354.qToUpperCAList`
  - `Papers.arxiv_2512_12354.qToUpperCAList_def`
  - `Papers.arxiv_2512_12354.qToUpperCAList_nil`
  - `Papers.arxiv_2512_12354.qToUpperCAList_cons_evenSucc`
  - `Papers.arxiv_2512_12354.qToUpperCAList_replicate_one_succ`
  - `Papers.arxiv_2512_12354.qToUpperCAList_replicate_one_evenSucc_append`
  - `Papers.arxiv_2512_12354.qToUpperCAList_replicate_onePrime_evenSucc_append`
  - `Papers.arxiv_2512_12354.qToUpperCAList_upperCAToQList`
  - `Papers.arxiv_2512_12354.qToUpperCAList_pos`
  - `Papers.arxiv_2512_12354.sum_qToUpperCAList`
  - `Papers.arxiv_2512_12354.pairwiseEvenRel_qToUpperCAList`
  - `Papers.arxiv_2512_12354.upperCAToQList_qToUpperCAList`
- **Bijection, cardinality identity, constructors, and concrete checks**:
  - `Papers.arxiv_2512_12354.upperCarlitzArndtEquivUpperQ`
  - `Papers.arxiv_2512_12354.upperCarlitzArndtEquivUpperQ_apply_blocks`
  - `Papers.arxiv_2512_12354.upperCarlitzArndtEquivUpperQ_symm_apply_blocks`
  - `Papers.arxiv_2512_12354.caUpperCount_eq_upperQCount`
  - `Papers.arxiv_2512_12354.mkUpperCA`
  - `Papers.arxiv_2512_12354.mkUpperCA_def`
  - `Papers.arxiv_2512_12354.mkUpperQ`
  - `Papers.arxiv_2512_12354.mkUpperQ_def`
  - `Papers.arxiv_2512_12354.upperQ_tabcaupperQbij_checks` (Table `\label{tabcaupperQbij}`)
  - `Papers.arxiv_2512_12354.upperQ_figcaupper_check` (Figure `\label{figcaupper}`)
- **Section 4 literal `2^a` branch and counterexample**:
  - `Papers.arxiv_2512_12354.upperCAToQListPaper`
  - `Papers.arxiv_2512_12354.upperCAToQListPaper_def`
  - `Papers.arxiv_2512_12354.acupperQ_literal_pow_counterexample`

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`), Section 4
(`\label{acupperQ}`, Table `\label{tabcaupperQbij}`, Figure `\label{figcaupper}`).

## Formalization Notes

1. In the proof of `\label{acupperQ}` (Section 4), the `a < b` branch of the pair replacement
   prints `((1')^{b-a}, 2^a)` instead of `((1')^{b-a}, 2a)`. The inverse rule `((1')^g, 2h) ↦
   (h, g + h)`, Table `\label{tabcaupperQbij}` (sending `(2, 3)` to `1'4`), and Figure
   `\label{figcaupper}` all use `2a`, which is formalized in
   `Papers.arxiv_2512_12354.upperCAToQList`; the literal `2^a` rule
   (`Papers.arxiv_2512_12354.upperCAToQListPaper`) collides `[2, 3]` and `[1, 2, 1, 1]` in
   `UpperCarlitzArndt 1 5` (`Papers.arxiv_2512_12354.acupperQ_literal_pow_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

/-! ### Upper-bounded bijection `CA_{\le k}(n) ≃ Q_{\le k}(n)` (Section 4) -/

section UpperBijection

/-- Forward list map sending pairs `(a, b)` to `1^{a-b} ++ [2b]` when `b < a`,
`(1')^{b-a} ++ [2a]` when `a < b`, `[2a]` when `a = b`, and a trailing singleton `c` to `1^c`.
(Uses the repaired `a < b` formula `[2a]` rather than `2^a`.) -/
def upperCAToQList : List ℕ → List EvenOnePart
  | [] => []
  | [c] => List.replicate c .one
  | a :: b :: t =>
      (if b < a then List.replicate (a - b) .one ++ [.evenSucc (b - 1)]
       else if a < b then List.replicate (b - a) .onePrime ++ [.evenSucc (a - 1)]
       else [.evenSucc (a - 1)]) ++ upperCAToQList t

theorem upperCAToQList_def (l : List ℕ) :
    upperCAToQList l =
      match l with
      | [] => []
      | [c] => List.replicate c .one
      | a :: b :: t =>
          (if b < a then List.replicate (a - b) .one ++ [.evenSucc (b - 1)]
           else if a < b then List.replicate (b - a) .onePrime ++ [.evenSucc (a - 1)]
           else [.evenSucc (a - 1)]) ++ upperCAToQList t := by
  cases l with
  | nil => rfl
  | cons _ t => cases t <;> rfl

@[simp, grind =] theorem upperCAToQList_nil : upperCAToQList [] = [] := rfl

@[simp, grind =] theorem upperCAToQList_singleton (c : ℕ) :
    upperCAToQList [c] = List.replicate c .one := rfl

@[simp, grind =] theorem upperCAToQList_cons_cons (a b : ℕ) (t : List ℕ) :
    upperCAToQList (a :: b :: t) =
      (if b < a then List.replicate (a - b) .one ++ [.evenSucc (b - 1)]
       else if a < b then List.replicate (b - a) .onePrime ++ [.evenSucc (a - 1)]
       else [.evenSucc (a - 1)]) ++ upperCAToQList t := rfl

/-- `Papers.arxiv_2512_12354.upperCAToQList` preserves sums on lists of positive integers. -/
theorem sum_map_val_upperCAToQList :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → ((upperCAToQList l).map EvenOnePart.val).sum = l.sum
  | [], _ => by simp
  | [c], _ => by simp [List.map_replicate, List.sum_replicate]
  | a :: b :: t, hpos => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have ih := sum_map_val_upperCAToQList (l := t)
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    rw [upperCAToQList_cons_cons, List.map_append, List.sum_append, ih]
    split_ifs with h1 h2 <;>
      simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
        List.sum_replicate, List.sum_cons, List.sum_nil, add_zero, EvenOnePart.val_one,
        EvenOnePart.val_onePrime, EvenOnePart.val_evenSucc, smul_eq_mul, mul_one] <;> omega

/-- For any `k : ℕ`, `Papers.arxiv_2512_12354.upperCAToQList` maps positive lists satisfying
`PairwiseEvenRel (diffLe k)` into lists satisfying `(Qa)`–`(Qc)`. -/
theorem upperCAToQList_cond (k : ℕ) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffLe k) l →
      upperQCondA (upperCAToQList l) ∧ upperQCondB k (upperCAToQList l) ∧
        upperQCondC (upperCAToQList l)
  | [], _, _ => by simp
  | [c], _, _ => upperQCond_replicate_one k c
  | a :: b :: t, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons, diffLe_def] at hrel
    have ⟨hA, hB, hC⟩ := upperCAToQList_cond k (fun x hx ↦ hpos x (by simp [hx])) hrel.2
    rw [upperCAToQList_cons_cons]
    split_ifs with h1 h2
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        upperQCond_replicate_one_evenSucc_append (by omega) (by omega) hA hB hC
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        upperQCond_replicate_onePrime_evenSucc_append (by omega) (by omega) hA hB hC
    · simpa only [List.cons_append, List.nil_append] using
        upperQCond_cons_evenSucc k (a - 1) hA hB hC

/-- Structural accumulator decoding `{1, 1', 2, 4, ...}` lists into positive integer lists:
`isPrime = false` tracks leading `1`s and `isPrime = true` tracks leading `1'`s. -/
def qToUpperCAAcc : Bool → ℕ → List EvenOnePart → List ℕ
  | _, 0, [] => []
  | false, g + 1, [] => [g + 1]
  | true, _ + 1, [] => []
  | _, 0, .one :: t => qToUpperCAAcc false 1 t
  | _, 0, .onePrime :: t => qToUpperCAAcc true 1 t
  | _, 0, .evenSucc m :: t => (m + 1) :: (m + 1) :: qToUpperCAAcc false 0 t
  | false, g + 1, .one :: t => qToUpperCAAcc false (g + 2) t
  | false, g + 1, .evenSucc m :: t =>
      (g + 1 + (m + 1)) :: (m + 1) :: qToUpperCAAcc false 0 t
  | false, _ + 1, .onePrime :: t => qToUpperCAAcc true 1 t
  | true, g + 1, .onePrime :: t => qToUpperCAAcc true (g + 2) t
  | true, g + 1, .evenSucc m :: t =>
      (m + 1) :: (g + 1 + (m + 1)) :: qToUpperCAAcc false 0 t
  | true, _ + 1, .one :: t => qToUpperCAAcc false 1 t

theorem qToUpperCAAcc_def (isPrime : Bool) (g : ℕ) (l : List EvenOnePart) :
    qToUpperCAAcc isPrime g l =
      match isPrime, g, l with
      | _, 0, [] => []
      | false, g + 1, [] => [g + 1]
      | true, _ + 1, [] => []
      | _, 0, .one :: t => qToUpperCAAcc false 1 t
      | _, 0, .onePrime :: t => qToUpperCAAcc true 1 t
      | _, 0, .evenSucc m :: t => (m + 1) :: (m + 1) :: qToUpperCAAcc false 0 t
      | false, g + 1, .one :: t => qToUpperCAAcc false (g + 2) t
      | false, g + 1, .evenSucc m :: t =>
          (g + 1 + (m + 1)) :: (m + 1) :: qToUpperCAAcc false 0 t
      | false, _ + 1, .onePrime :: t => qToUpperCAAcc true 1 t
      | true, g + 1, .onePrime :: t => qToUpperCAAcc true (g + 2) t
      | true, g + 1, .evenSucc m :: t =>
          (m + 1) :: (g + 1 + (m + 1)) :: qToUpperCAAcc false 0 t
      | true, _ + 1, .one :: t => qToUpperCAAcc false 1 t := by
  cases isPrime <;> cases g <;> cases l with
  | nil => rfl
  | cons x _ => cases x <;> rfl

/-- Inverse list map `Q_{\le k}(n) → CA_{\le k}(n)` using
`Papers.arxiv_2512_12354.qToUpperCAAcc`. -/
def qToUpperCAList (l : List EvenOnePart) : List ℕ :=
  qToUpperCAAcc false 0 l

theorem qToUpperCAList_def (l : List EvenOnePart) :
    qToUpperCAList l = qToUpperCAAcc false 0 l := rfl

@[simp, grind =] theorem qToUpperCAList_nil : qToUpperCAList [] = [] := rfl

@[simp, grind =] theorem qToUpperCAList_cons_evenSucc (m : ℕ) (rest : List EvenOnePart) :
    qToUpperCAList (.evenSucc m :: rest) = (m + 1) :: (m + 1) :: qToUpperCAList rest := rfl

private lemma qToUpperCAAcc_false_replicate_one (rest : List EvenOnePart) :
    ∀ (b a : ℕ), qToUpperCAAcc false a (List.replicate b .one ++ rest) =
      qToUpperCAAcc false (a + b) rest
  | 0, a => by simp
  | b + 1, a => by
    rw [List.replicate_succ, List.cons_append]
    cases a with
    | zero =>
      dsimp only [qToUpperCAAcc]
      rw [qToUpperCAAcc_false_replicate_one rest b 1, Nat.zero_add, Nat.add_comm 1 b]
    | succ a =>
      dsimp only [qToUpperCAAcc]
      rw [qToUpperCAAcc_false_replicate_one rest b (a + 2),
        show a + 2 + b = a + 1 + (b + 1) by omega]

private lemma qToUpperCAAcc_true_replicate_onePrime (rest : List EvenOnePart) :
    ∀ (b a : ℕ), qToUpperCAAcc true (a + 1) (List.replicate b .onePrime ++ rest) =
      qToUpperCAAcc true (a + 1 + b) rest
  | 0, a => by simp
  | b + 1, a => by
    rw [List.replicate_succ, List.cons_append]
    dsimp only [qToUpperCAAcc]
    rw [qToUpperCAAcc_true_replicate_onePrime rest b (a + 1),
      show a + 1 + 1 + b = a + 1 + (b + 1) by omega]

@[simp] theorem qToUpperCAList_replicate_one_succ (f : ℕ) :
    qToUpperCAList (List.replicate (f + 1) .one) = [f + 1] := by
  have h := qToUpperCAAcc_false_replicate_one [] (f + 1) 0
  simpa [qToUpperCAList_def, qToUpperCAAcc] using h

theorem qToUpperCAList_replicate_one_evenSucc_append {g : ℕ} (hg : 1 ≤ g) (m : ℕ)
    (rest : List EvenOnePart) :
    qToUpperCAList (List.replicate g .one ++ .evenSucc m :: rest) =
      (g + (m + 1)) :: (m + 1) :: qToUpperCAList rest := by
  obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [qToUpperCAList_def, qToUpperCAAcc_false_replicate_one (.evenSucc m :: rest) (g' + 1) 0,
    zero_add, qToUpperCAAcc, qToUpperCAList_def]

theorem qToUpperCAList_replicate_onePrime_evenSucc_append {g : ℕ} (hg : 1 ≤ g) (m : ℕ)
    (rest : List EvenOnePart) :
    qToUpperCAList (List.replicate g .onePrime ++ .evenSucc m :: rest) =
      (m + 1) :: (g + (m + 1)) :: qToUpperCAList rest := by
  obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [qToUpperCAList_def, List.replicate_succ, List.cons_append, qToUpperCAAcc,
    qToUpperCAAcc_true_replicate_onePrime (.evenSucc m :: rest) g' 0]
  simp only [Nat.add_comm 1 g', Nat.zero_add, qToUpperCAAcc, qToUpperCAList_def]

/-- Left-inverse identity `qToUpperCAList (upperCAToQList l) = l` for positive lists `l`. -/
theorem qToUpperCAList_upperCAToQList :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → qToUpperCAList (upperCAToQList l) = l
  | [], _ => rfl
  | [c], hpos => by
    obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' (hpos c (by simp))
    simp
  | a :: b :: t, hpos => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have ih := qToUpperCAList_upperCAToQList (l := t)
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    rw [upperCAToQList_cons_cons]
    split_ifs with h1 h2
    · rw [List.append_assoc, List.cons_append, List.nil_append,
        qToUpperCAList_replicate_one_evenSucc_append (by omega), ih]
      exact congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)
    · rw [List.append_assoc, List.cons_append, List.nil_append,
        qToUpperCAList_replicate_onePrime_evenSucc_append (by omega), ih]
      exact congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)
    · rw [List.cons_append, List.nil_append, qToUpperCAList_cons_evenSucc, ih]
      exact congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)

private theorem qToUpperCAList_spec (k : ℕ) :
    ∀ m (l : List EvenOnePart), l.length = m →
      upperQCondA l → upperQCondB k l → upperQCondC l →
      (∀ x ∈ qToUpperCAList l, 1 ≤ x) ∧
        (qToUpperCAList l).sum = (l.map EvenOnePart.val).sum ∧
        PairwiseEvenRel (diffLe k) (qToUpperCAList l) ∧
        upperCAToQList (qToUpperCAList l) = l := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro l hl hA hB hC
    rcases upperQ_prefix_cases hA hB hC with
      rfl | ⟨f, hf, rfl⟩ | ⟨m', rest, hA', hB', hC', rfl⟩ |
        ⟨s, g, m', rest, hs, hg, hgk, hA', hB', hC', rfl⟩
    · simp
    · obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
      rw [qToUpperCAList_replicate_one_succ]
      refine ⟨fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; omega,
        by simp [List.map_replicate, List.sum_replicate], by simp, by simp⟩
    · have hlt : rest.length < m := by rw [← hl]; simp
      obtain ⟨hpos_r, hsum_r, hrel_r, hinv_r⟩ := ih rest.length hlt rest rfl hA' hB' hC'
      rw [qToUpperCAList_cons_evenSucc]
      refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx <;> [omega; omega; exact hpos_r x hx]
      · simp only [List.sum_cons, hsum_r, List.map_cons, EvenOnePart.val_evenSucc]; omega
      · rw [pairwiseEvenRel_cons_cons]; exact ⟨diffLe_self k (m' + 1), hrel_r⟩
      · rw [upperCAToQList_cons_cons, ite_eq_right (by omega), ite_eq_right (by omega), hinv_r]
        simp
    · have hlt : rest.length < m := by
        rw [← hl]; simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      obtain ⟨hpos_r, hsum_r, hrel_r, hinv_r⟩ := ih rest.length hlt rest rfl hA' hB' hC'
      rcases hs with rfl | rfl
      · rw [qToUpperCAList_replicate_one_evenSucc_append hg]
        refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx <;> [omega; omega; exact hpos_r x hx]
        · simp only [List.sum_cons, hsum_r, List.map_append, List.map_replicate, List.map_cons,
            List.sum_append, List.sum_replicate, EvenOnePart.val_one, EvenOnePart.val_evenSucc,
            smul_eq_mul, mul_one]
          omega
        · rw [pairwiseEvenRel_cons_cons, diffLe_def]; exact ⟨⟨by omega, by omega⟩, hrel_r⟩
        · rw [upperCAToQList_cons_cons, ite_eq_left (by omega), hinv_r]
          simp [show g + (m' + 1) - (m' + 1) = g by omega]
      · rw [qToUpperCAList_replicate_onePrime_evenSucc_append hg]
        refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx <;> [omega; omega; exact hpos_r x hx]
        · simp only [List.sum_cons, hsum_r, List.map_append, List.map_replicate, List.map_cons,
            List.sum_append, List.sum_replicate, EvenOnePart.val_onePrime,
            EvenOnePart.val_evenSucc, smul_eq_mul, mul_one]
          omega
        · rw [pairwiseEvenRel_cons_cons, diffLe_def]; exact ⟨⟨by omega, by omega⟩, hrel_r⟩
        · rw [upperCAToQList_cons_cons, ite_eq_right (by omega), ite_eq_left (by omega), hinv_r]
          simp [show g + (m' + 1) - (m' + 1) = g by omega]

/-- Positivity of decoded parts from a restricted `{1, 1', 2, 4, ...}` composition. -/
theorem qToUpperCAList_pos {k : ℕ} {l : List EvenOnePart} (hA : upperQCondA l)
    (hB : upperQCondB k l) (hC : upperQCondC l) : ∀ x ∈ qToUpperCAList l, 1 ≤ x :=
  (qToUpperCAList_spec k l.length l rfl hA hB hC).1

/-- Sum preservation of `Papers.arxiv_2512_12354.qToUpperCAList`. -/
theorem sum_qToUpperCAList {k : ℕ} {l : List EvenOnePart} (hA : upperQCondA l)
    (hB : upperQCondB k l) (hC : upperQCondC l) :
    (qToUpperCAList l).sum = (l.map EvenOnePart.val).sum :=
  (qToUpperCAList_spec k l.length l rfl hA hB hC).2.1

/-- `Papers.arxiv_2512_12354.qToUpperCAList` produces `PairwiseEvenRel (diffLe k)`. -/
theorem pairwiseEvenRel_qToUpperCAList {k : ℕ} {l : List EvenOnePart} (hA : upperQCondA l)
    (hB : upperQCondB k l) (hC : upperQCondC l) :
    PairwiseEvenRel (diffLe k) (qToUpperCAList l) :=
  (qToUpperCAList_spec k l.length l rfl hA hB hC).2.2.1

/-- Right-inverse identity `upperCAToQList (qToUpperCAList l) = l`. -/
theorem upperCAToQList_qToUpperCAList {k : ℕ} {l : List EvenOnePart} (hA : upperQCondA l)
    (hB : upperQCondB k l) (hC : upperQCondC l) :
    upperCAToQList (qToUpperCAList l) = l :=
  (qToUpperCAList_spec k l.length l rfl hA hB hC).2.2.2

/-- Bijection `CA_{\le k}(n) ≃ Q_{\le k}(n)` for all `k, n : ℕ`. -/
def upperCarlitzArndtEquivUpperQ (k n : ℕ) :
    UpperCarlitzArndt k n ≃ UpperQComposition k n where
  toFun c :=
    ⟨⟨upperCAToQList c.1.blocks,
      (sum_map_val_upperCAToQList (fun _ hx ↦ c.1.one_le_blocks hx)).trans c.1.blocks_sum⟩,
      (isUpperQ_iff k _).mpr (upperCAToQList_cond k
        (fun _ hx ↦ c.1.one_le_blocks hx) ((isUpperCarlitzArndt_iff k).mp c.2))⟩
  invFun q :=
    have hq := (isUpperQ_iff k q.1).mp q.2
    ⟨⟨qToUpperCAList q.1.blocks,
      fun hx ↦ qToUpperCAList_pos hq.1 hq.2.1 hq.2.2 _ hx,
      (sum_qToUpperCAList hq.1 hq.2.1 hq.2.2).trans q.1.blocks_sum⟩,
      (isUpperCarlitzArndt_iff k).mpr (pairwiseEvenRel_qToUpperCAList hq.1 hq.2.1 hq.2.2)⟩
  left_inv c := Subtype.ext (Composition.ext (qToUpperCAList_upperCAToQList
    (fun _ hx ↦ c.1.one_le_blocks hx)))
  right_inv q := by
    have hq := (isUpperQ_iff k q.1).mp q.2
    exact Subtype.ext (EvenOneComposition.ext (upperCAToQList_qToUpperCAList hq.1 hq.2.1 hq.2.2))

@[simp] theorem upperCarlitzArndtEquivUpperQ_apply_blocks (k n : ℕ)
    (c : UpperCarlitzArndt k n) :
    (upperCarlitzArndtEquivUpperQ k n c).1.blocks = upperCAToQList c.1.blocks := rfl

@[simp] theorem upperCarlitzArndtEquivUpperQ_symm_apply_blocks (k n : ℕ)
    (q : UpperQComposition k n) :
    ((upperCarlitzArndtEquivUpperQ k n).symm q).1.blocks = qToUpperCAList q.1.blocks := rfl

/-- Cardinality equality `ca_{\le k}(n) = q_{\le k}(n)` for all `k, n : ℕ`. -/
theorem caUpperCount_eq_upperQCount (k n : ℕ) :
    caUpperCount k n = upperQCount k n := by
  rw [caUpperCount_def, upperQCount_def,
    Fintype.card_congr (upperCarlitzArndtEquivUpperQ k n)]

/-! #### Table `tabcaupperQbij` and Figure `figcaupper` checks -/

/-- Construct an `UpperCarlitzArndt k n` element from a positive list summing to `n`. -/
def mkUpperCA (k n : ℕ) (l : List ℕ)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (hrel : PairwiseEvenRel (diffLe k) l) :
    UpperCarlitzArndt k n :=
  ⟨⟨l, fun hx ↦ hpos _ hx, hsum⟩, (isUpperCarlitzArndt_iff k).mpr hrel⟩

theorem mkUpperCA_def (k n : ℕ) (l : List ℕ)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (hrel : PairwiseEvenRel (diffLe k) l) :
    mkUpperCA k n l hpos hsum hrel =
      ⟨⟨l, fun hx ↦ hpos _ hx, hsum⟩, (isUpperCarlitzArndt_iff k).mpr hrel⟩ := rfl

/-- Construct an `UpperQComposition k n` element from a restricted list summing to `n`. -/
def mkUpperQ (k n : ℕ) (l : List EvenOnePart)
    (hsum : (l.map EvenOnePart.val).sum = n)
    (hcond : upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l) :
    UpperQComposition k n :=
  ⟨⟨l, hsum⟩, (isUpperQ_iff k _).mpr hcond⟩

theorem mkUpperQ_def (k n : ℕ) (l : List EvenOnePart)
    (hsum : (l.map EvenOnePart.val).sum = n)
    (hcond : upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l) :
    mkUpperQ k n l hsum hcond = ⟨⟨l, hsum⟩, (isUpperQ_iff k _).mpr hcond⟩ := rfl

private lemma upperCAPair_check {k n : ℕ} (c : UpperCarlitzArndt k n) (q : UpperQComposition k n)
    (hfwd : upperCAToQList c.1.blocks = q.1.blocks)
    (hbwd : qToUpperCAList q.1.blocks = c.1.blocks) :
    upperCarlitzArndtEquivUpperQ k n c = q ∧
      (upperCarlitzArndtEquivUpperQ k n).symm q = c :=
  ⟨Subtype.ext (EvenOneComposition.ext hfwd), Subtype.ext (Composition.ext hbwd)⟩

/-- Verification of all twelve bijection pairs of Table `\label{tabcaupperQbij}` (`k = 1`,
`n = 5`). -/
theorem upperQ_tabcaupperQbij_checks :
    (upperCarlitzArndtEquivUpperQ 1 5 (mkUpperCA 1 5 [5] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.one, .one, .one, .one, .one] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5 (mkUpperCA 1 5 [3, 2] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.one, .evenSucc 1] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5 (mkUpperCA 1 5 [2, 3] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.onePrime, .evenSucc 1] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [2, 2, 1] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 1, .one] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [2, 1, 2] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.one, .evenSucc 0, .one, .one] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [2, 1, 1, 1] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.one, .evenSucc 0, .evenSucc 0] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [1, 2, 2] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.onePrime, .evenSucc 0, .one, .one] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [1, 2, 1, 1] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.onePrime, .evenSucc 0, .evenSucc 0] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [1, 1, 3] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 0, .one, .one, .one] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [1, 1, 2, 1] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 0, .one, .evenSucc 0] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [1, 1, 1, 2] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 0, .onePrime, .evenSucc 0] (by decide) (by decide)) ∧
    (upperCarlitzArndtEquivUpperQ 1 5
        (mkUpperCA 1 5 [1, 1, 1, 1, 1] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 0, .evenSucc 0, .one] (by decide) (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact Subtype.ext (EvenOneComposition.ext rfl)

/-- Verification of the concrete bargraph correspondence `[1, 2, 4, 3, 1, 1, 4] ↔
[.onePrime, .evenSucc 0, .one, .evenSucc 2, .evenSucc 0, .one, .one, .one, .one]` at `k = 1,
n = 16` in Figure `\label{figcaupper}`. -/
theorem upperQ_figcaupper_check :
    let c : UpperCarlitzArndt 1 16 :=
      mkUpperCA 1 16 [1, 2, 4, 3, 1, 1, 4] (by decide) (by decide) (by decide)
    let q : UpperQComposition 1 16 :=
      mkUpperQ 1 16
        [.onePrime, .evenSucc 0, .one, .evenSucc 2, .evenSucc 0, .one, .one, .one, .one]
        (by decide) (by decide)
    upperCarlitzArndtEquivUpperQ 1 16 c = q ∧
      (upperCarlitzArndtEquivUpperQ 1 16).symm q = c :=
  upperCAPair_check _ _ rfl rfl

/-- Literal printed pair-replacement list map from the proof of `\label{acupperQ}` in Section 4,
using `((1')^{b-a}, 2^a)` (`List.replicate a (.evenSucc 0)`) in the `a < b` branch rather than
`((1')^{b-a}, 2a)` (`[.evenSucc (a - 1)]`). -/
def upperCAToQListPaper : List ℕ → List EvenOnePart
  | [] => []
  | [c] => List.replicate c .one
  | a :: b :: t =>
      (if b < a then List.replicate (a - b) .one ++ [.evenSucc (b - 1)]
       else if a < b then List.replicate (b - a) .onePrime ++ List.replicate a (.evenSucc 0)
       else [.evenSucc (a - 1)]) ++ upperCAToQListPaper t

theorem upperCAToQListPaper_def (l : List ℕ) :
    upperCAToQListPaper l =
      match l with
      | [] => []
      | [c] => List.replicate c .one
      | a :: b :: t =>
          (if b < a then List.replicate (a - b) .one ++ [.evenSucc (b - 1)]
           else if a < b then List.replicate (b - a) .onePrime ++ List.replicate a (.evenSucc 0)
           else [.evenSucc (a - 1)]) ++ upperCAToQListPaper t := by
  cases l with
  | nil => rfl
  | cons _ t => cases t <;> rfl

/-- Counterexample showing that the literal printed `a < b` branch `((1')^{b-a}, 2^a)` in the
proof of `\label{acupperQ}` is not injective on `UpperCarlitzArndt 1 5` and fails to invert
`qToUpperCAList`: both `[2, 3]` and `[1, 2, 1, 1]` map to `[.onePrime, .evenSucc 0, .evenSucc 0]`
in `UpperQComposition 1 5`, whose image under `qToUpperCAList` is `[1, 2, 1, 1] ≠ [2, 3]`,
whereas the repaired `upperCarlitzArndtEquivUpperQ 1 5` maps `[2, 3]` to `[.onePrime, .evenSucc 1]`.
-/
theorem acupperQ_literal_pow_counterexample :
    ∃ (c₁ c₂ : UpperCarlitzArndt 1 5) (q : UpperQComposition 1 5),
      c₁.1.blocks = [2, 3] ∧ c₂.1.blocks = [1, 2, 1, 1] ∧ c₁ ≠ c₂ ∧
      q.1.blocks = [.onePrime, .evenSucc 0, .evenSucc 0] ∧
      upperCAToQListPaper c₁.1.blocks = q.1.blocks ∧
      upperCAToQListPaper c₂.1.blocks = q.1.blocks ∧
      qToUpperCAList (upperCAToQListPaper c₁.1.blocks) ≠ c₁.1.blocks ∧
      (upperCarlitzArndtEquivUpperQ 1 5 c₁).1.blocks = [.onePrime, .evenSucc 1] := by
  refine ⟨mkUpperCA 1 5 [2, 3] (by decide) (by decide) (by decide),
    mkUpperCA 1 5 [1, 2, 1, 1] (by decide) (by decide) (by decide),
    mkUpperQ 1 5 [.onePrime, .evenSucc 0, .evenSucc 0] (by decide) (by decide),
    rfl, rfl, ?_, rfl, by decide, by decide, by decide, by decide⟩
  intro h
  have hb := congrArg (fun x : UpperCarlitzArndt 1 5 ↦ x.1.blocks) h
  cases hb

end UpperBijection

end Papers.arxiv_2512_12354
