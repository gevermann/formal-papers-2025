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

public import Papers.arxiv_2512_12354.CompositionTables
public import Papers.arxiv_2512_12354.AuxiliaryAlphabetProperties

/-!
# Lower-Bounded Carlitz--Arndt to Restricted Pell Bijection

Formalizes the combinatorial bijection connecting lower-bounded generalized Carlitz--Arndt
compositions `CA_{\ge k}(n)` to restricted Pell compositions `P_{\ge k}(n)` over `{1, 1', 2}`,
together with the explicit table and figure checks from Section 3 of Brian Hopkins and Aram
Tangboonduangjit, *"Arndt and Carlitz Compositions"*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`):

- **Forward map and properties**:
  - `Papers.arxiv_2512_12354.lowerCAToPellList`
  - `Papers.arxiv_2512_12354.lowerCAToPellList_def`
  - `Papers.arxiv_2512_12354.lowerCAToPellList_nil`
  - `Papers.arxiv_2512_12354.lowerCAToPellList_singleton`
  - `Papers.arxiv_2512_12354.lowerCAToPellList_cons_cons`
  - `Papers.arxiv_2512_12354.sum_map_val_lowerCAToPellList`
  - `Papers.arxiv_2512_12354.lowerCAToPellList_cond`
- **Run-length inverse map and properties**:
  - `Papers.arxiv_2512_12354.pellRLEToCAList`
  - `Papers.arxiv_2512_12354.pellRLEToCAList_def`
  - `Papers.arxiv_2512_12354.pellRLEToCAList_nil`
  - `Papers.arxiv_2512_12354.pellRLEToCAList_singleton_one`
  - `Papers.arxiv_2512_12354.pellRLEToCAList_cons_one_two`
  - `Papers.arxiv_2512_12354.pellRLEToCAList_cons_onePrime_two`
  - `Papers.arxiv_2512_12354.pellToLowerCAList`
  - `Papers.arxiv_2512_12354.pellToLowerCAList_def`
  - `Papers.arxiv_2512_12354.pellToLowerCAList_nil`
  - `Papers.arxiv_2512_12354.pellToLowerCAList_replicate_one`
  - `Papers.arxiv_2512_12354.pellToLowerCAList_replicate_one_two_append`
  - `Papers.arxiv_2512_12354.pellToLowerCAList_replicate_onePrime_two_append`
  - `Papers.arxiv_2512_12354.pellToLowerCAList_lowerCAToPellList`
  - `Papers.arxiv_2512_12354.pellToLowerCAList_pos`
  - `Papers.arxiv_2512_12354.sum_pellToLowerCAList`
  - `Papers.arxiv_2512_12354.pairwiseEvenRel_pellToLowerCAList`
  - `Papers.arxiv_2512_12354.lowerCAToPellList_pellToLowerCAList`
- **Bijection, cardinality identity, constructors, and concrete checks**:
  - `Papers.arxiv_2512_12354.lowerCarlitzArndtEquivLowerPell`
  - `Papers.arxiv_2512_12354.lowerCarlitzArndtEquivLowerPell_apply_blocks`
  - `Papers.arxiv_2512_12354.lowerCarlitzArndtEquivLowerPell_symm_apply_blocks`
  - `Papers.arxiv_2512_12354.caLowerCount_eq_lowerPellCount`
  - `Papers.arxiv_2512_12354.mkLowerCA`
  - `Papers.arxiv_2512_12354.mkLowerCA_def`
  - `Papers.arxiv_2512_12354.mkLowerPell`
  - `Papers.arxiv_2512_12354.mkLowerPell_def`
  - `Papers.arxiv_2512_12354.lowerPell_tabcagreaterPbij_checks` (Table `\label{tabcagreaterPbij}`)
  - `Papers.arxiv_2512_12354.lowerPell_figcagreater_check` (Figure `\label{figcagreater}`)

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`), Section 3
(`\label{aclowerP}`, Table `\label{tabcagreaterPbij}`, Figure `\label{figcagreater}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

/-! ### Lower-bounded bijection `CA_{\ge k}(n) ≃ P_{\ge k}(n)` (Section 3) -/

section LowerBijection

/-- Forward list map sending pairs `(a, b)` to `1^{a - b} ++ 2^b` when `b ≤ a` and
`(1')^{b - a} ++ 2^a` when `a < b`, and a trailing singleton `c` to `1^c`. -/
def lowerCAToPellList : List ℕ → List PellPart
  | [] => []
  | [c] => List.replicate c .one
  | a :: b :: t =>
      (if b ≤ a then List.replicate (a - b) .one ++ List.replicate b .two
       else List.replicate (b - a) .onePrime ++ List.replicate a .two) ++
        lowerCAToPellList t

theorem lowerCAToPellList_def (l : List ℕ) :
    lowerCAToPellList l =
      match l with
      | [] => []
      | [c] => List.replicate c .one
      | a :: b :: t =>
          (if b ≤ a then List.replicate (a - b) .one ++ List.replicate b .two
           else List.replicate (b - a) .onePrime ++ List.replicate a .two) ++
            lowerCAToPellList t := by
  cases l with
  | nil => rfl
  | cons _ t => cases t <;> rfl

@[simp, grind =] theorem lowerCAToPellList_nil : lowerCAToPellList [] = [] := rfl

@[simp, grind =] theorem lowerCAToPellList_singleton (c : ℕ) :
    lowerCAToPellList [c] = List.replicate c .one := rfl

@[simp, grind =] theorem lowerCAToPellList_cons_cons (a b : ℕ) (t : List ℕ) :
    lowerCAToPellList (a :: b :: t) =
      (if b ≤ a then List.replicate (a - b) .one ++ List.replicate b .two
       else List.replicate (b - a) .onePrime ++ List.replicate a .two) ++
        lowerCAToPellList t := rfl

/-- `Papers.arxiv_2512_12354.lowerCAToPellList` preserves the sum of parts. -/
theorem sum_map_val_lowerCAToPellList :
    ∀ l : List ℕ, ((lowerCAToPellList l).map PellPart.val).sum = l.sum
  | [] => by simp
  | [c] => by simp [List.map_replicate, List.sum_replicate]
  | a :: b :: t => by
    have ih := sum_map_val_lowerCAToPellList t
    rw [lowerCAToPellList_cons_cons, List.map_append, List.sum_append, ih]
    split_ifs with hba <;>
      simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        PellPart.val_one, PellPart.val_onePrime, PellPart.val_two, smul_eq_mul, mul_one,
        List.sum_cons] <;> omega

/-- For `1 ≤ k`, `Papers.arxiv_2512_12354.lowerCAToPellList` maps positive lists satisfying
`PairwiseEvenRel (diffGe k)` into lists satisfying `(Pa)`–`(Pd)`. -/
theorem lowerCAToPellList_cond {k : ℕ} (hk : 1 ≤ k) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      pellCondA (lowerCAToPellList l) ∧ pellCondB (lowerCAToPellList l) ∧
        pellCondC k (lowerCAToPellList l) ∧ pellCondD (lowerCAToPellList l)
  | [], _, _ => by simp
  | [c], _, _ => pellCond_replicate_one k c
  | a :: b :: t, hpos, hrel => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    rw [pairwiseEvenRel_cons_cons, diffGe_def] at hrel
    have ⟨hA, hB, hC, hD⟩ :=
      lowerCAToPellList_cond hk (fun x hx ↦ hpos x (by simp [hx])) hrel.2
    rw [lowerCAToPellList_cons_cons]
    split_ifs with hba
    · have hkg : k ≤ a - b := by rcases hrel.1 with h | h <;> omega
      simpa only [List.append_assoc] using
        pellCond_replicate_one_two_append (by omega) hkg hb hA hB hC hD
    · have hkg : k ≤ b - a := by rcases hrel.1 with h | h <;> omega
      simpa only [List.append_assoc] using
        pellCond_replicate_onePrime_two_append (by omega) hkg ha hA hB hC hD

/-- Run-length decoder mapping `(1, g), (2, h)` to `g + h, h`, `(1', g), (2, h)` to `h, g + h`,
and a trailing `(1, f)` to `[f]`. -/
def pellRLEToCAList : List (PellPart × ℕ) → List ℕ
  | [] => []
  | [(.one, f)] => [f]
  | (.one, g) :: (.two, h) :: rest => (g + h) :: h :: pellRLEToCAList rest
  | (.onePrime, g) :: (.two, h) :: rest => h :: (g + h) :: pellRLEToCAList rest
  | _ :: rest => pellRLEToCAList rest

theorem pellRLEToCAList_def (l : List (PellPart × ℕ)) :
    pellRLEToCAList l =
      match l with
      | [] => []
      | [(.one, f)] => [f]
      | (.one, g) :: (.two, h) :: rest => (g + h) :: h :: pellRLEToCAList rest
      | (.onePrime, g) :: (.two, h) :: rest => h :: (g + h) :: pellRLEToCAList rest
      | _ :: rest => pellRLEToCAList rest := by
  rcases l with _ | ⟨⟨a, g⟩, r⟩
  · rfl
  · rcases r with _ | ⟨⟨b, h⟩, rest⟩ <;> cases a <;> first | rfl | (cases b <;> rfl)

@[simp, grind =] theorem pellRLEToCAList_nil : pellRLEToCAList [] = [] := rfl

@[simp, grind =] theorem pellRLEToCAList_singleton_one (f : ℕ) :
    pellRLEToCAList [(.one, f)] = [f] := rfl

@[simp, grind =] theorem pellRLEToCAList_cons_one_two (g h : ℕ) (rest : List (PellPart × ℕ)) :
    pellRLEToCAList ((.one, g) :: (.two, h) :: rest) = (g + h) :: h :: pellRLEToCAList rest := rfl

@[simp, grind =] theorem pellRLEToCAList_cons_onePrime_two (g h : ℕ) (rest : List (PellPart × ℕ)) :
    pellRLEToCAList ((.onePrime, g) :: (.two, h) :: rest) =
      h :: (g + h) :: pellRLEToCAList rest := rfl

/-- Inverse list map `P_{\ge k}(n) → CA_{\ge k}(n)` decoding run-length runs of `{1, 1', 2}`. -/
def pellToLowerCAList (l : List PellPart) : List ℕ :=
  pellRLEToCAList (runLengthEncode l)

theorem pellToLowerCAList_def (l : List PellPart) :
    pellToLowerCAList l = pellRLEToCAList (runLengthEncode l) := rfl

@[simp, grind =] theorem pellToLowerCAList_nil : pellToLowerCAList [] = [] := rfl

@[simp] theorem pellToLowerCAList_replicate_one {f : ℕ} (hf : 1 ≤ f) :
    pellToLowerCAList (List.replicate f .one) = [f] := by
  rw [pellToLowerCAList_def, runLengthEncode_replicate_pos hf, pellRLEToCAList_singleton_one]

private lemma runLengthEncode_replicate_one_or_prime_two_append {s : PellPart}
    (hs : s = .one ∨ s = .onePrime) {g h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h)
    {rest : List PellPart} (hA : pellCondA rest) :
    runLengthEncode (List.replicate g s ++ List.replicate h .two ++ rest) =
      (s, g) :: (.two, h) :: runLengthEncode rest := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hs2 : s ≠ .two := by rcases hs with rfl | rfl <;> decide
  have hr_head : (List.replicate (h' + 1) PellPart.two ++ rest).head? ≠ some s := by
    simpa [List.replicate_succ] using Ne.symm hs2
  rw [List.append_assoc, runLengthEncode_replicate_append hg s hr_head,
    runLengthEncode_replicate_append (by omega) PellPart.two ((pellCondA_def rest).mp hA)]

theorem pellToLowerCAList_replicate_one_two_append {g h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h)
    {rest : List PellPart} (hA : pellCondA rest) :
    pellToLowerCAList (List.replicate g .one ++ List.replicate h .two ++ rest) =
      (g + h) :: h :: pellToLowerCAList rest := by
  rw [pellToLowerCAList_def,
    runLengthEncode_replicate_one_or_prime_two_append (Or.inl rfl) hg hh hA,
    pellRLEToCAList_cons_one_two, pellToLowerCAList_def]

theorem pellToLowerCAList_replicate_onePrime_two_append {g h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h)
    {rest : List PellPart} (hA : pellCondA rest) :
    pellToLowerCAList (List.replicate g .onePrime ++ List.replicate h .two ++ rest) =
      h :: (g + h) :: pellToLowerCAList rest := by
  rw [pellToLowerCAList_def,
    runLengthEncode_replicate_one_or_prime_two_append (Or.inr rfl) hg hh hA,
    pellRLEToCAList_cons_onePrime_two, pellToLowerCAList_def]

/-- Left-inverse identity `pellToLowerCAList (lowerCAToPellList l) = l` for positive lists
satisfying `PairwiseEvenRel (diffGe k)` (`1 ≤ k`). -/
theorem pellToLowerCAList_lowerCAToPellList {k : ℕ} (hk : 1 ≤ k) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      pellToLowerCAList (lowerCAToPellList l) = l
  | [], _, _ => rfl
  | [c], hpos, _ => pellToLowerCAList_replicate_one (hpos c (by simp))
  | a :: b :: t, hpos, hrel => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have ht_pos : ∀ x ∈ t, 1 ≤ x := fun x hx ↦ hpos x (by simp [hx])
    rw [pairwiseEvenRel_cons_cons, diffGe_def] at hrel
    have hA : pellCondA (lowerCAToPellList t) := (lowerCAToPellList_cond hk ht_pos hrel.2).1
    have ih := pellToLowerCAList_lowerCAToPellList hk ht_pos hrel.2
    rw [lowerCAToPellList_cons_cons]
    split_ifs with hba
    · have hgab : 1 ≤ a - b := by rcases hrel.1 with h | h <;> omega
      rw [pellToLowerCAList_replicate_one_two_append hgab hb hA, ih]
      simp [show a - b + b = a by omega]
    · have hgba : 1 ≤ b - a := by rcases hrel.1 with h | h <;> omega
      rw [pellToLowerCAList_replicate_onePrime_two_append hgba ha hA, ih]
      simp [show b - a + a = b by omega]

private theorem pellToLowerCAList_spec (k : ℕ) :
    ∀ m (l : List PellPart), l.length = m →
      pellCondA l → pellCondB l → pellCondC k l → pellCondD l →
      (∀ x ∈ pellToLowerCAList l, 1 ≤ x) ∧
        (pellToLowerCAList l).sum = (l.map PellPart.val).sum ∧
        PairwiseEvenRel (diffGe k) (pellToLowerCAList l) ∧
        lowerCAToPellList (pellToLowerCAList l) = l := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro l hl hA hB hC hD
    rcases lowerPell_prefix_cases hA hB hC hD with
      rfl | ⟨f, hf, rfl⟩ | ⟨s, g, h, rest, hs, hg, hkg, hh, hA', hB', hC', hD', rfl⟩
    · simp
    · rw [pellToLowerCAList_replicate_one hf]
      refine ⟨fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact hf,
        by simp [List.map_replicate, List.sum_replicate], by simp, by simp⟩
    · have hlt : rest.length < m := by
        rw [← hl]
        simp only [List.length_append, List.length_replicate]
        omega
      obtain ⟨hpos_r, hsum_r, hrel_r, hinv_r⟩ := ih rest.length hlt rest rfl hA' hB' hC' hD'
      rcases hs with rfl | rfl
      · rw [pellToLowerCAList_replicate_one_two_append hg hh hA']
        refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx <;> [omega; omega; exact hpos_r x hx]
        · simp only [List.sum_cons, hsum_r, List.map_append, List.map_replicate, List.sum_append,
            List.sum_replicate, PellPart.val_one, PellPart.val_two, smul_eq_mul, mul_one]
          omega
        · rw [pairwiseEvenRel_cons_cons, diffGe_def]
          exact ⟨Or.inr (by omega), hrel_r⟩
        · rw [lowerCAToPellList_cons_cons, ite_eq_left (by omega), hinv_r]
          simp [show g + h - h = g by omega, List.append_assoc]
      · rw [pellToLowerCAList_replicate_onePrime_two_append hg hh hA']
        refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx <;> [omega; omega; exact hpos_r x hx]
        · simp only [List.sum_cons, hsum_r, List.map_append, List.map_replicate, List.sum_append,
            List.sum_replicate, PellPart.val_onePrime, PellPart.val_two, smul_eq_mul, mul_one]
          omega
        · rw [pairwiseEvenRel_cons_cons, diffGe_def]
          exact ⟨Or.inl (by omega), hrel_r⟩
        · rw [lowerCAToPellList_cons_cons, ite_eq_right (by omega), hinv_r]
          simp [show g + h - h = g by omega, List.append_assoc]

/-- Positivity of decoded parts from a restricted Pell composition. -/
theorem pellToLowerCAList_pos {k : ℕ} {l : List PellPart} (hA : pellCondA l) (hB : pellCondB l)
    (hC : pellCondC k l) (hD : pellCondD l) : ∀ x ∈ pellToLowerCAList l, 1 ≤ x :=
  (pellToLowerCAList_spec k l.length l rfl hA hB hC hD).1

/-- Sum preservation of `Papers.arxiv_2512_12354.pellToLowerCAList` on restricted Pell
compositions. -/
theorem sum_pellToLowerCAList {k : ℕ} {l : List PellPart} (hA : pellCondA l) (hB : pellCondB l)
    (hC : pellCondC k l) (hD : pellCondD l) :
    (pellToLowerCAList l).sum = (l.map PellPart.val).sum :=
  (pellToLowerCAList_spec k l.length l rfl hA hB hC hD).2.1

/-- `Papers.arxiv_2512_12354.pellToLowerCAList` produces `PairwiseEvenRel (diffGe k)`. -/
theorem pairwiseEvenRel_pellToLowerCAList {k : ℕ} {l : List PellPart} (hA : pellCondA l)
    (hB : pellCondB l) (hC : pellCondC k l) (hD : pellCondD l) :
    PairwiseEvenRel (diffGe k) (pellToLowerCAList l) :=
  (pellToLowerCAList_spec k l.length l rfl hA hB hC hD).2.2.1

/-- Right-inverse identity `lowerCAToPellList (pellToLowerCAList l) = l` on restricted Pell
compositions. -/
theorem lowerCAToPellList_pellToLowerCAList {k : ℕ} {l : List PellPart} (hA : pellCondA l)
    (hB : pellCondB l) (hC : pellCondC k l) (hD : pellCondD l) :
    lowerCAToPellList (pellToLowerCAList l) = l :=
  (pellToLowerCAList_spec k l.length l rfl hA hB hC hD).2.2.2

/-- Bijection `CA_{\ge k}(n) ≃ P_{\ge k}(n)` for `1 ≤ k`. -/
def lowerCarlitzArndtEquivLowerPell {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    LowerCarlitzArndt k n ≃ LowerPellComposition k n where
  toFun c :=
    ⟨⟨lowerCAToPellList c.1.blocks,
      (sum_map_val_lowerCAToPellList c.1.blocks).trans c.1.blocks_sum⟩,
      (isLowerPell_iff k _).mpr (lowerCAToPellList_cond hk
        (fun _ hx ↦ c.1.one_le_blocks hx) ((isLowerCarlitzArndt_iff k).mp c.2))⟩
  invFun p :=
    have hp := (isLowerPell_iff k p.1).mp p.2
    ⟨⟨pellToLowerCAList p.1.blocks,
      fun hx ↦ pellToLowerCAList_pos hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 _ hx,
      (sum_pellToLowerCAList hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).trans p.1.blocks_sum⟩,
      (isLowerCarlitzArndt_iff k).mpr
        (pairwiseEvenRel_pellToLowerCAList hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)⟩
  left_inv c := Subtype.ext (Composition.ext (pellToLowerCAList_lowerCAToPellList hk
    (fun _ hx ↦ c.1.one_le_blocks hx) ((isLowerCarlitzArndt_iff k).mp c.2)))
  right_inv p := by
    have hp := (isLowerPell_iff k p.1).mp p.2
    exact Subtype.ext (PellComposition.ext
      (lowerCAToPellList_pellToLowerCAList hp.1 hp.2.1 hp.2.2.1 hp.2.2.2))

@[simp] theorem lowerCarlitzArndtEquivLowerPell_apply_blocks {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (c : LowerCarlitzArndt k n) :
    (lowerCarlitzArndtEquivLowerPell hk n c).1.blocks = lowerCAToPellList c.1.blocks := rfl

@[simp] theorem lowerCarlitzArndtEquivLowerPell_symm_apply_blocks {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (p : LowerPellComposition k n) :
    ((lowerCarlitzArndtEquivLowerPell hk n).symm p).1.blocks = pellToLowerCAList p.1.blocks := rfl

/-- Cardinality equality `ca_{\ge k}(n) = p_{\ge k}(n)` for `1 ≤ k`. -/
theorem caLowerCount_eq_lowerPellCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    caLowerCount k n = lowerPellCount k n := by
  rw [caLowerCount_def, lowerPellCount_def,
    Fintype.card_congr (lowerCarlitzArndtEquivLowerPell hk n)]

/-! #### Table `tabcagreaterPbij` and Figure `figcagreater` checks -/

/-- Construct a `LowerCarlitzArndt k n` element from a positive list summing to `n`. -/
def mkLowerCA (k n : ℕ) (l : List ℕ)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (hrel : PairwiseEvenRel (diffGe k) l) :
    LowerCarlitzArndt k n :=
  ⟨⟨l, fun hx ↦ hpos _ hx, hsum⟩, (isLowerCarlitzArndt_iff k).mpr hrel⟩

theorem mkLowerCA_def (k n : ℕ) (l : List ℕ)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (hrel : PairwiseEvenRel (diffGe k) l) :
    mkLowerCA k n l hpos hsum hrel =
      ⟨⟨l, fun hx ↦ hpos _ hx, hsum⟩, (isLowerCarlitzArndt_iff k).mpr hrel⟩ := rfl

/-- Construct a `LowerPellComposition k n` element from a restricted Pell list summing to `n`. -/
def mkLowerPell (k n : ℕ) (l : List PellPart)
    (hsum : (l.map PellPart.val).sum = n)
    (hcond : pellCondA l ∧ pellCondB l ∧ pellCondC k l ∧ pellCondD l) :
    LowerPellComposition k n :=
  ⟨⟨l, hsum⟩, (isLowerPell_iff k _).mpr hcond⟩

theorem mkLowerPell_def (k n : ℕ) (l : List PellPart)
    (hsum : (l.map PellPart.val).sum = n)
    (hcond : pellCondA l ∧ pellCondB l ∧ pellCondC k l ∧ pellCondD l) :
    mkLowerPell k n l hsum hcond = ⟨⟨l, hsum⟩, (isLowerPell_iff k _).mpr hcond⟩ := rfl

private lemma lowerCAPair_check {k n : ℕ} (hk : 1 ≤ k) (c : LowerCarlitzArndt k n)
    (p : LowerPellComposition k n)
    (hfwd : lowerCAToPellList c.1.blocks = p.1.blocks)
    (hbwd : pellToLowerCAList p.1.blocks = c.1.blocks) :
    lowerCarlitzArndtEquivLowerPell hk n c = p ∧
      (lowerCarlitzArndtEquivLowerPell hk n).symm p = c :=
  ⟨Subtype.ext (PellComposition.ext hfwd), Subtype.ext (Composition.ext hbwd)⟩

/-- Verification of `lowerPellCount 2 6 = 9` and all nine bijection pairs of Table
`\label{tabcagreaterPbij}` (`k = 2`, `n = 6`). -/
theorem lowerPell_tabcagreaterPbij_checks :
    lowerPellCount 2 6 = 9 ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [6] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.one, .one, .one, .one, .one, .one] (by decide) (by decide)) ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [5, 1] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.one, .one, .one, .one, .two] (by decide) (by decide)) ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [4, 2] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.one, .one, .two, .two] (by decide) (by decide)) ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [4, 1, 1] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.one, .one, .one, .two, .one] (by decide) (by decide)) ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [3, 1, 2] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.one, .one, .two, .one, .one] (by decide) (by decide)) ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [2, 4] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.onePrime, .onePrime, .two, .two] (by decide) (by decide)) ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [1, 5] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.onePrime, .onePrime, .onePrime, .onePrime, .two]
        (by decide) (by decide)) ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [1, 4, 1] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.onePrime, .onePrime, .onePrime, .two, .one] (by decide) (by decide)) ∧
    (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 6
        (mkLowerCA 2 6 [1, 3, 2] (by decide) (by decide) (by decide)) =
      mkLowerPell 2 6 [.onePrime, .onePrime, .two, .one, .one] (by decide) (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← caLowerCount_eq_lowerPellCount (by decide : 1 ≤ 2) 6]
    exact caLowerCount_table.1.2.2.2.2.2
  all_goals exact Subtype.ext (PellComposition.ext rfl)

/-- Verification of the concrete bargraph correspondence `[5, 2, 1, 3, 1] ↔
[.one, .one, .one, .two, .two, .onePrime, .onePrime, .two, .one]` at `k = 2, n = 12` in Figure
`\label{figcagreater}`. -/
theorem lowerPell_figcagreater_check :
    let c : LowerCarlitzArndt 2 12 :=
      mkLowerCA 2 12 [5, 2, 1, 3, 1] (by decide) (by decide) (by decide)
    let p : LowerPellComposition 2 12 :=
      mkLowerPell 2 12 [.one, .one, .one, .two, .two, .onePrime, .onePrime, .two, .one]
        (by decide) (by decide)
    lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 12 c = p ∧
      (lowerCarlitzArndtEquivLowerPell (by decide : 1 ≤ 2) 12).symm p = c :=
  lowerCAPair_check (by decide : 1 ≤ 2) _ _ rfl rfl

end LowerBijection

end Papers.arxiv_2512_12354
