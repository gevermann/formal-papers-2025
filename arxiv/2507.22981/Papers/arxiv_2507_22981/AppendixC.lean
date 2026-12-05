module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Keppeler, Malin Sjodahl, Bernanda
   Telalovic, "An $N$-independent tensor decomposition for SU($N$)", arXiv:2507.22981 (v1),
   https://arxiv.org/abs/2507.22981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22981.Defs
public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Equivalence of Barred and Negative-Label Column Sequences

This module formalizes Appendix C of
*An $N$-independent tensor decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan
Keppeler, Malin Sjodahl, and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.Dominates`: prefix count dominance of letter `x` over `y` in a word.
* `Papers.arxiv_2507_22981.twoStepColWord` and `twoStepReducedColWord`: full and two-box
  row-stripped column reading words of a two-step vertical strip `α ≤ β ≤ γ`.
* `Papers.arxiv_2507_22981.dominates_twoStepColWord_iff_reduced`: Observation (a) showing
  dominance is invariant under stripping two-box rows `(x, y)`.
* `Papers.arxiv_2507_22981.twoStepReducedColWord_rowComplement` and
  `dominates_twoStepColWord_iff_rowComplement`: Observation (b) establishing element-by-element
  equality of reduced words and equivalence of dominance under row complementation.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`), Appendix C: Observations (a) and (b).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Prefix dominance and two-step column reading words -/

/-- `Dominates x y w` holds when every prefix of `w` contains at least as many occurrences of `x`
as of `y`. -/
def Dominates {L : Type*} [DecidableEq L] (x y : L) (w : List L) : Prop :=
  ∀ p : List L, p <+: w → p.count y ≤ p.count x

theorem dominates_def {L : Type*} [DecidableEq L] (x y : L) (w : List L) :
    Dominates x y w ↔ ∀ p : List L, p <+: w → p.count y ≤ p.count x := by rfl

theorem dominates_iff {L : Type*} [DecidableEq L] {x y : L} {w : List L} :
    Dominates x y w ↔ ∀ p : List L, p <+: w → p.count y ≤ p.count x := by rfl

instance instDecidableDominates {L : Type*} [DecidableEq L] (x y : L) (w : List L) :
    Decidable (Dominates x y w) :=
  decidable_of_iff
    (((List.range (w.length + 1)).all fun n ↦ decide ((w.take n).count y ≤ (w.take n).count x)) =
      true) <| by
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range, dominates_iff]
    exact ⟨fun h p hp ↦
        List.prefix_iff_eq_take.mp hp ▸ h p.length (Nat.lt_succ_of_le hp.length_le),
      fun h n _ ↦ h (w.take n) (List.take_prefix n w)⟩

theorem isAdmissibleSeq_iff_forall_dominates {L : Type*} [LT L] [DecidableEq L] {w : List L} :
    IsAdmissibleSeq w ↔ ∀ j k : L, j < k → j ∈ w → k ∈ w → Dominates j k w := by
  rw [isAdmissibleSeq_iff]; exact Iff.rfl

theorem dominates_trans {L : Type*} [DecidableEq L] {x y z : L} {w : List L}
    (h1 : Dominates x y w) (h2 : Dominates y z w) : Dominates x z w :=
  fun p hp ↦ (h2 p hp).trans (h1 p hp)

theorem dominates_filter_two_iff {L : Type*} [DecidableEq L] {x y : L} {w : List L} :
    Dominates x y (w.filter fun z ↦ decide (z = x ∨ z = y)) ↔ Dominates x y w := by
  have hcount : ∀ (a : L) (q : List L), a = x ∨ a = y →
      (q.filter fun z ↦ decide (z = x ∨ z = y)).count a = q.count a := by
    intro a q ha
    induction q with
    | nil => simp
    | cons b bs ih =>
      by_cases hb : b = x ∨ b = y
      · rw [List.filter_cons, ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hb))]
        by_cases hba : b = a
        · subst hba; rw [List.count_cons_self, List.count_cons_self, ih]
        · rw [List.count_cons_of_ne hba, List.count_cons_of_ne hba, ih]
      · have hne : b ≠ a := by rintro rfl; exact hb ha
        rw [List.filter_cons, ite_eq_right_of_eq_false _ _ (eq_false (mt of_decide_eq_true hb)),
          List.count_cons_of_ne hne, ih]
  constructor
  · intro h p hp
    have hp' : p.filter (fun z ↦ decide (z = x ∨ z = y)) <+:
        w.filter (fun z ↦ decide (z = x ∨ z = y)) := hp.filter _
    have hc := h _ hp'
    rwa [hcount x p (Or.inl rfl), hcount y p (Or.inr rfl)] at hc
  · intro h p hp
    have hex : ∀ {u q : List L} (P : L → Bool), q <+: u.filter P →
        ∃ r : List L, r <+: u ∧ q = r.filter P := by
      intro u q P hq
      induction u generalizing q with
      | nil => simp only [List.filter_nil, List.prefix_nil] at hq; exact ⟨[], List.nil_prefix, hq⟩
      | cons b bs ih =>
        by_cases hPb : P b = true
        · rw [List.filter_cons_of_pos hPb] at hq
          rcases q with _ | ⟨c, cs⟩
          · exact ⟨[], List.nil_prefix, rfl⟩
          · rw [List.cons_prefix_cons] at hq
            obtain ⟨rfl, hcs⟩ := hq
            obtain ⟨r, hr, rfl⟩ := ih hcs
            exact ⟨c :: r, List.cons_prefix_cons.mpr ⟨rfl, hr⟩,
              (List.filter_cons_of_pos hPb).symm⟩
        · rw [List.filter_cons_of_neg hPb] at hq
          obtain ⟨r, hr, hqr⟩ := ih hq
          exact ⟨b :: r, List.cons_prefix_cons.mpr ⟨rfl, hr⟩,
            hqr.trans (List.filter_cons_of_neg hPb).symm⟩
    obtain ⟨r, hr, rfl⟩ := hex (fun z ↦ decide (z = x ∨ z = y)) hp
    rw [hcount x r (Or.inl rfl), hcount y r (Or.inr rfl)]
    exact h r hr

private def twoStepCell {L : Type*} (full : Bool) (x y : L) (α β γ : YoungDiagram)
    (c i : ℕ) : List L :=
  if !full && decide (α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i) then []
  else if α.rowLen i ≤ c ∧ c < β.rowLen i then [x]
  else if β.rowLen i ≤ c ∧ c < γ.rowLen i then [y]
  else []

/-- Linearized bottom-to-top, left-to-right grid index `idx ↦ (idx / H, H - 1 - idx % H)` on
`W × H`. -/
private def gridCell (H idx : ℕ) : ℕ × ℕ :=
  (idx / H, H - 1 - idx % H)

private theorem prefix_flatMap_of_length_le_one {π L : Type*} {cells : List π} {f : π → List L}
    (hlen : ∀ p ∈ cells, (f p).length ≤ 1) {pre : List L} (hpre : pre <+: cells.flatMap f) :
    ∃ t ≤ cells.length, pre = (cells.take t).flatMap f := by
  induction cells generalizing pre with
  | nil => simp only [List.flatMap_nil, List.prefix_nil] at hpre; exact ⟨0, le_rfl, hpre⟩
  | cons p rest ih =>
    rw [List.flatMap_cons] at hpre
    have hp_len := hlen p List.mem_cons_self
    have hrest_len : ∀ q ∈ rest, (f q).length ≤ 1 :=
      fun q hq ↦ hlen q (List.mem_cons_of_mem p hq)
    rcases hp : f p with _ | ⟨z, tail⟩
    · rw [hp, List.nil_append] at hpre
      obtain ⟨t, ht, rfl⟩ := ih hrest_len hpre
      exact ⟨t + 1, Nat.succ_le_succ ht, by simp [List.take_succ_cons, hp]⟩
    · have htail : tail = [] := by
        rw [hp, List.length_cons] at hp_len
        exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_succ_le_succ hp_len))
      subst htail
      rcases pre with _ | ⟨w, ws⟩
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · rw [hp, List.singleton_append, List.cons_prefix_cons] at hpre
        obtain ⟨rfl, hws⟩ := hpre
        obtain ⟨t, ht, rfl⟩ := ih hrest_len hws
        exact ⟨t + 1, Nat.succ_le_succ ht, by simp [List.take_succ_cons, hp]⟩

/-- Column reading word of a two-step vertical strip `α ≤ β ≤ γ`, labeling `β \ α` by `x` and
`γ \ β` by `y`, read bottom-to-top in each column and left-to-right across columns. -/
def twoStepColWord {L : Type*} (x y : L) (α β γ : YoungDiagram) : List L :=
  (List.range (γ.rowLen 0)).flatMap fun c ↦
    (List.range (γ.colLen 0)).reverse.flatMap fun i ↦ twoStepCell true x y α β γ c i

/-- Reduced column reading word of a two-step vertical strip `α ≤ β ≤ γ`, obtained by ignoring
rows containing the two-box pattern `(x, y)` (rows `i` with `α.rowLen i < β.rowLen i <
γ.rowLen i`). -/
def twoStepReducedColWord {L : Type*} (x y : L) (α β γ : YoungDiagram) : List L :=
  (List.range (γ.rowLen 0)).flatMap fun c ↦
    (List.range (γ.colLen 0)).reverse.flatMap fun i ↦ twoStepCell false x y α β γ c i

private theorem range_gridCell_eq (W H : ℕ) :
    (List.range (W * H)).map (gridCell H) =
      (List.range W).flatMap fun c ↦ (List.range H).reverse.map fun i ↦ (c, i) := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  · induction W with
    | zero => simp
    | succ W ih =>
      rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
      congr 1
      apply List.ext_getElem
      · simp
      · intro r hr₁ hr₂
        simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range,
          gridCell]
        have hrH : r < H := by simpa using hr₁
        have hdiv : (W * H + r) / H = W := by
          rw [Nat.mul_comm W H, Nat.mul_add_div hH, Nat.div_eq_of_lt hrH, add_zero]
        have hmod : (W * H + r) % H = r := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt hrH, Nat.mod_eq_of_lt hrH]
        rw [hdiv, hmod]

private theorem twoStepWord_eq_range_gridCell {L : Type*} (full : Bool) (x y : L)
    (α β γ : YoungDiagram) :
    ((List.range (γ.rowLen 0)).flatMap fun c ↦
      (List.range (γ.colLen 0)).reverse.flatMap fun i ↦ twoStepCell full x y α β γ c i) =
    (List.range (γ.rowLen 0 * γ.colLen 0)).flatMap fun idx ↦
      twoStepCell full x y α β γ (gridCell (γ.colLen 0) idx).1 (gridCell (γ.colLen 0) idx).2 := by
  symm
  rw [← List.flatMap_map (f := gridCell (γ.colLen 0))
    (g := fun p : ℕ × ℕ ↦ twoStepCell full x y α β γ p.1 p.2),
    range_gridCell_eq, List.flatMap_assoc]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [List.flatMap_map]

private theorem twoStepWord_pad {L : Type*} (full : Bool) (x y : L) (α β γ : YoungDiagram)
    {W H : ℕ} (hW : γ.rowLen 0 ≤ W) (hH : γ.colLen 0 ≤ H) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    ((List.range W).flatMap fun c ↦
      (List.range H).reverse.flatMap fun i ↦ twoStepCell full x y α β γ c i) =
    ((List.range (γ.rowLen 0)).flatMap fun c ↦
      (List.range (γ.colLen 0)).reverse.flatMap fun i ↦ twoStepCell full x y α β γ c i) := by
  have hle_αβ := YoungDiagram.rowLen_le_of_le hαβ
  have hle_βγ := YoungDiagram.rowLen_le_of_le hβγ
  have hrow0 : ∀ c i, γ.colLen 0 ≤ i → twoStepCell full x y α β γ c i = [] := by
    intro c i hi
    have hγ0 := γ.rowLen_eq_zero_of_colLen_le hi
    have hβ0 : β.rowLen i = 0 := by have := hle_βγ i; omega
    have hα0 : α.rowLen i = 0 := by have := hle_αβ i; omega
    simp [twoStepCell, hα0, hβ0, hγ0]
  have hcol_eq : ∀ c, (List.range H).reverse.flatMap (twoStepCell full x y α β γ c) =
      (List.range (γ.colLen 0)).reverse.flatMap (twoStepCell full x y α β γ c) := by
    intro c
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hH
    clear hH
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.flatMap_append, ih, List.flatMap_singleton,
        hrow0 c (γ.colLen 0 + d) (Nat.le_add_right _ _), List.nil_append]
  have h1 : ((List.range W).flatMap fun c ↦
      (List.range H).reverse.flatMap (twoStepCell full x y α β γ c)) =
      ((List.range W).flatMap fun c ↦
        (List.range (γ.colLen 0)).reverse.flatMap (twoStepCell full x y α β γ c)) :=
    List.flatMap_congr fun c _ ↦ hcol_eq c
  rw [h1]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hW
  clear hW h1
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.add_succ, List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
    have hcol0 : (List.range (γ.colLen 0)).reverse.flatMap
        (twoStepCell full x y α β γ (γ.rowLen 0 + e)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro i _
      have hγi : γ.rowLen i ≤ γ.rowLen 0 + e :=
        (γ.rowLen_anti 0 i (Nat.zero_le i)).trans (Nat.le_add_right _ _)
      have hβi : β.rowLen i ≤ γ.rowLen 0 + e := (hle_βγ i).trans hγi
      have hαi : α.rowLen i ≤ β.rowLen i := hle_αβ i
      simp only [twoStepCell]
      split_ifs <;> first | rfl | omega
    rw [hcol0, List.append_nil]

theorem twoStepColWord_eq_pad {L : Type*} (x y : L) (α β γ : YoungDiagram) {W H : ℕ}
    (hW : γ.rowLen 0 ≤ W) (hH : γ.colLen 0 ≤ H) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    twoStepColWord x y α β γ =
      (List.range W).flatMap fun c ↦ (List.range H).reverse.flatMap fun i ↦
        if α.rowLen i ≤ c ∧ c < β.rowLen i then [x]
        else if β.rowLen i ≤ c ∧ c < γ.rowLen i then [y] else [] := by
  rw [twoStepColWord]
  simpa only [twoStepCell, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
    (twoStepWord_pad true x y α β γ hW hH hαβ hβγ).symm

/-- Padding `twoStepReducedColWord` to any outer bounding box `W × H` leaves the word unchanged. -/
theorem twoStepReducedColWord_eq_pad {L : Type*} (x y : L) (α β γ : YoungDiagram) {W H : ℕ}
    (hW : γ.rowLen 0 ≤ W) (hH : γ.colLen 0 ≤ H) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    twoStepReducedColWord x y α β γ =
      (List.range W).flatMap fun c ↦ (List.range H).reverse.flatMap fun i ↦
        if α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i then []
        else if α.rowLen i ≤ c ∧ c < β.rowLen i then [x]
        else if β.rowLen i ≤ c ∧ c < γ.rowLen i then [y] else [] := by
  rw [twoStepReducedColWord]
  simpa only [twoStepCell, Bool.not_false, Bool.true_and, decide_eq_true_eq] using
    (twoStepWord_pad false x y α β γ hW hH hαβ hβγ).symm

/-- **Two-Box Row Stripping (Observation (a))**: for any two-step vertical strip `α ≤ β ≤ γ` and
distinct labels `x ≠ y`, `x` dominates `y` in the full column reading word if and only if `x`
dominates `y` in the reduced column reading word obtained by ignoring two-box `(x, y)` rows. -/
theorem dominates_twoStepColWord_iff_reduced {L : Type*} [DecidableEq L] {x y : L} (hne : x ≠ y)
    {α β γ : YoungDiagram} (hαβ : β.IsVerticalStrip α) (hβγ : γ.IsVerticalStrip β) :
    Dominates x y (twoStepColWord x y α β γ) ↔
      Dominates x y (twoStepReducedColWord x y α β γ) := by
  set W := γ.rowLen 0
  set H := γ.colLen 0
  set cellF : Bool → ℕ → List L := fun full idx ↦
    twoStepCell full x y α β γ (gridCell H idx).1 (gridCell H idx).2
  have hword_true : twoStepColWord x y α β γ = (List.range (W * H)).flatMap (cellF true) :=
    twoStepWord_eq_range_gridCell true x y α β γ
  have hword_false :
      twoStepReducedColWord x y α β γ = (List.range (W * H)).flatMap (cellF false) :=
    twoStepWord_eq_range_gridCell false x y α β γ
  have hlen : ∀ full idx, (cellF full idx).length ≤ 1 := by
    intro full idx; simp only [cellF, twoStepCell]; split_ifs <;> simp
  have hle_αβ := hαβ.rowLen_le
  have hle_βγ := hβγ.rowLen_le
  have htake_range : ∀ t ≤ W * H, (List.range (W * H)).take t = List.range t := by
    intro t ht; rw [List.take_range, Nat.min_eq_left ht]
  have hcount_eq : ∀ (full : Bool) {t : ℕ} (_ : t ≤ W * H) (z : L),
      ((List.range t).flatMap (cellF full)).count z =
        ∑ i ∈ Finset.range H, ∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell full x y α β γ c i).count z else 0 := by
    intro full t ht z
    rcases Nat.eq_zero_or_pos H with hH0 | hHpos
    · have ht0 : t = 0 := by simp [hH0] at ht; omega
      simp [hH0, ht0]
    · rw [List.count_flatMap, ← List.sum_toFinset _ List.nodup_range]
      have hto : (List.range t).toFinset = Finset.range t := List.toFinset_range t
      rw [hto]
      have hbij : (∑ idx ∈ Finset.range (W * H),
          if idx < t then (cellF full idx).count z else 0) =
          ∑ i ∈ Finset.range H, ∑ c ∈ Finset.range W,
            if c * H + (H - 1 - i) < t then (twoStepCell full x y α β γ c i).count z else 0 := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun idx _ ↦ ((gridCell H idx).2, (gridCell H idx).1))
          (fun idx hidx ↦ ?_) (fun idx₁ h₁ idx₂ h₂ heq ↦ ?_) (fun ⟨i, c⟩ hic ↦ ?_)
          (fun idx _ ↦ ?_)
        · rw [Finset.mem_range] at hidx
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          have hmod : idx % H < H := Nat.mod_lt idx hHpos
          exact ⟨by simp [gridCell]; omega, (Nat.div_lt_iff_lt_mul hHpos).mpr hidx⟩
        · simp only [gridCell, Prod.mk.injEq] at heq
          have hm1 : idx₁ % H < H := Nat.mod_lt idx₁ hHpos
          have hm2 : idx₂ % H < H := Nat.mod_lt idx₂ hHpos
          have hmod_eq : idx₁ % H = idx₂ % H := by omega
          rw [← Nat.div_add_mod idx₁ H, ← Nat.div_add_mod idx₂ H, heq.2, hmod_eq]
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hic
          set idx := c * H + (H - 1 - i)
          have hr : H - 1 - i < H := by omega
          have hdiv : idx / H = c := by
            dsimp [idx]
            rw [Nat.mul_comm c H, Nat.mul_add_div hHpos, Nat.div_eq_of_lt hr, add_zero]
          have hmod : idx % H = H - 1 - i := by
            dsimp [idx]
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr]
          refine ⟨idx, Finset.mem_range.mpr ?_, ?_⟩
          · calc c * H + (H - 1 - i) < c * H + H := Nat.add_lt_add_left hr _
              _ = (c + 1) * H := by ring
              _ ≤ W * H := Nat.mul_le_mul_right H hic.2
          · simp [gridCell, hdiv, hmod]; omega
        · have hm : idx % H < H := Nat.mod_lt idx hHpos
          have heq : (gridCell H idx).1 * H + (H - 1 - (gridCell H idx).2) = idx := by
            calc (idx / H) * H + (H - 1 - (H - 1 - idx % H))
                = (idx / H) * H + idx % H := by omega
              _ = idx := by rw [Nat.mul_comm, Nat.div_add_mod]
          dsimp only [cellF]
          rw [heq]
      rw [← hbij, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext idx; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have htwo_sum : ∀ t i, i < H → α.rowLen i < β.rowLen i → β.rowLen i < γ.rowLen i →
      ((∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell true x y α β γ c i).count x else 0) =
        if α.rowLen i * H + (H - 1 - i) < t then 1 else 0) ∧
      ((∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell true x y α β γ c i).count y else 0) =
        if (α.rowLen i + 1) * H + (H - 1 - i) < t then 1 else 0) := by
    intro t i _ h1 h2
    set j := α.rowLen i
    have hβj : β.rowLen i = j + 1 := by have := hαβ.rowLen_le_succ i; omega
    have hγj : γ.rowLen i = j + 2 := by have := hβγ.rowLen_le_succ i; omega
    have hjW : j + 2 ≤ W := hγj ▸ γ.rowLen_anti 0 i (Nat.zero_le i)
    constructor
    · rw [Finset.sum_eq_single j]
      · simp [twoStepCell, hβj, hγj, j]
      · intro c _ hcne; split_ifs
        · have hnx : ¬ (α.rowLen i ≤ c ∧ c < β.rowLen i) := by omega
          by_cases hny : β.rowLen i ≤ c ∧ c < γ.rowLen i
          · have hcell : twoStepCell true x y α β γ c i = [y] := by simp [twoStepCell, hnx, hny]
            rw [hcell]; exact List.count_eq_zero_of_not_mem (by simp [hne])
          · simp [twoStepCell, hnx, hny]
        · rfl
      · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
    · rw [Finset.sum_eq_single (j + 1)]
      · simp [twoStepCell, hβj, hγj, j]
      · intro c _ hcne; split_ifs
        · have hny : ¬ (β.rowLen i ≤ c ∧ c < γ.rowLen i) := by omega
          by_cases hnx : α.rowLen i ≤ c ∧ c < β.rowLen i
          · have hcell : twoStepCell true x y α β γ c i = [x] := by simp [twoStepCell, hnx]
            rw [hcell]; exact List.count_eq_zero_of_not_mem (by simp [hne.symm])
          · simp [twoStepCell, hnx, hny]
        · rfl
      · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
  constructor
  · intro hfull
    by_contra hnot_red
    rw [dominates_iff, hword_false] at hnot_red
    push Not at hnot_red
    obtain ⟨pre, hpre, hgt_pre⟩ := hnot_red
    obtain ⟨t₀, ht₀_len, rfl⟩ := prefix_flatMap_of_length_le_one (fun p _ ↦ hlen false p) hpre
    rw [List.length_range] at ht₀_len
    rw [htake_range t₀ ht₀_len] at hgt_pre
    let bad (t : ℕ) : Prop := t ≤ W * H ∧
      ((List.range t).flatMap (cellF false)).count x <
      ((List.range t).flatMap (cellF false)).count y
    classical
    have hbad_ex : ∃ t, bad t := ⟨t₀, ht₀_len, hgt_pre⟩
    set t := Nat.find hbad_ex
    have ht : bad t := Nat.find_spec hbad_ex
    have ht_pos : 0 < t := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at ht; simp [bad] at ht
    set t' := t - 1
    have ht_eq : t = t' + 1 := (Nat.succ_pred_eq_of_pos ht_pos).symm
    have hprev_le : ((List.range t').flatMap (cellF false)).count y ≤
        ((List.range t').flatMap (cellF false)).count x := by
      by_contra hlt; exact Nat.find_min hbad_ex (by omega : t' < t) ⟨by omega, not_le.mp hlt⟩
    have hHpos : 0 < H := by
      by_contra hH0
      have ht1 := ht.1
      rw [Nat.eq_zero_of_not_pos hH0, Nat.mul_zero] at ht1; omega
    set c₀ := (gridCell H t').1
    set r₀ := (gridCell H t').2
    have hr₀H : r₀ < H := by
      have := Nat.mod_lt t' hHpos; simp [r₀, gridCell]; omega
    have ht'_decomp : c₀ * H + (H - 1 - r₀) = t' := by
      have hm := Nat.mod_lt t' hHpos
      have hsub : H - 1 - (H - 1 - t' % H) = t' % H := by omega
      calc c₀ * H + (H - 1 - r₀) = (t' / H) * H + t' % H := by simp [c₀, r₀, gridCell, hsub]
        _ = t' := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hr₀_props : α.rowLen r₀ = c₀ ∧ β.rowLen r₀ = c₀ ∧ γ.rowLen r₀ = c₀ + 1 := by
      have h1 := ht.2
      rw [ht_eq, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append,
        List.count_append] at h1
      change _ + (twoStepCell false x y α β γ c₀ r₀).count x <
        _ + (twoStepCell false x y α β γ c₀ r₀).count y at h1
      by_cases htwo : α.rowLen r₀ < β.rowLen r₀ ∧ β.rowLen r₀ < γ.rowLen r₀
      · simp [twoStepCell, htwo] at h1; omega
      · by_cases hx : α.rowLen r₀ ≤ c₀ ∧ c₀ < β.rowLen r₀
        · have hcell : twoStepCell false x y α β γ c₀ r₀ = [x] := by simp [twoStepCell, htwo, hx]
          have hcy : ([x] : List L).count y = 0 :=
            List.count_eq_zero_of_not_mem (by simp [hne.symm])
          rw [hcell, hcy] at h1; omega
        · by_cases hy : β.rowLen r₀ ≤ c₀ ∧ c₀ < γ.rowLen r₀
          · have hnot_ab : ¬ α.rowLen r₀ < β.rowLen r₀ := fun hab ↦ htwo ⟨hab, by omega⟩
            have := hle_αβ r₀; have := hβγ.rowLen_le_succ r₀; omega
          · simp [twoStepCell, htwo, hx, hy] at h1; omega
    have htwo_eq : ∀ i < H, α.rowLen i < β.rowLen i → β.rowLen i < γ.rowLen i →
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell true x y α β γ c i).count x else 0) =
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell true x y α β γ c i).count y else 0) := by
      intro i hiH h1 h2
      obtain ⟨hsx, hsy⟩ := htwo_sum t i hiH h1 h2
      rw [hsx, hsy]
      set j := α.rowLen i
      have hγj : γ.rowLen i = j + 2 := by
        have := hαβ.rowLen_le_succ i; have := hβγ.rowLen_le_succ i; omega
      refine if_congr ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩ rfl rfl
      · rcases lt_trichotomy (j + 1) c₀ with hc | hc | hc
        · have : (j + 1) * H + (H - 1 - i) < (j + 1) * H + H := by omega
          have hle_c₀ : (j + 1 + 1) * H ≤ c₀ * H := Nat.mul_le_mul_right H hc
          nlinarith
        · have hr₀_le_i : r₀ ≤ i := by
            by_contra hlt_i
            have := α.rowLen_anti i r₀ (by omega); omega
          rw [hc]; omega
        · have hj_eq : j = c₀ := by
            by_contra hj_ne
            have hc₀_lt : c₀ + 1 ≤ j := by omega
            have hmul : (c₀ + 1) * H ≤ j * H := Nat.mul_le_mul_right H hc₀_lt
            have hrem : H - 1 - r₀ < H := by omega
            linarith
          have hr₀_le_i : r₀ ≤ i := by
            by_contra hi_lt; rw [hj_eq] at hlt; omega
          have hanti := γ.rowLen_anti r₀ i hr₀_le_i
          omega
      · nlinarith
    have hpre_full : (List.range t).flatMap (cellF true) <+: twoStepColWord x y α β γ := by
      rw [hword_true, ← htake_range t ht.1]
      exact (List.take_prefix t _).flatMap _
    have hfull_le := dominates_iff.mp hfull _ hpre_full
    have hred_gt := ht.2
    rw [hcount_eq true ht.1 x, hcount_eq true ht.1 y] at hfull_le
    rw [hcount_eq false ht.1 x, hcount_eq false ht.1 y] at hred_gt
    have hdiff_row : ∀ i ∈ Finset.range H,
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell true x y α β γ c i).count x else 0) +
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell false x y α β γ c i).count y else 0) =
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell true x y α β γ c i).count y else 0) +
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell false x y α β γ c i).count x else 0) := by
      intro i hi
      by_cases htwo : α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i
      · have hfx : ∀ c, twoStepCell false x y α β γ c i = [] :=
          fun c ↦ by simp [twoStepCell, htwo]
        simp only [hfx, List.count_nil, ite_self, Finset.sum_const_zero, add_zero]
        exact htwo_eq i (Finset.mem_range.mp hi) htwo.1 htwo.2
      · have heq_c : ∀ c, twoStepCell true x y α β γ c i = twoStepCell false x y α β γ c i :=
          fun c ↦ by simp [twoStepCell, htwo]
        simp only [heq_c]; ring
    have hsum_cross := Finset.sum_congr rfl hdiff_row
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_cross
    omega
  · intro hred
    rw [dominates_iff]
    intro pre hpre
    rw [hword_true] at hpre
    obtain ⟨t, ht_len, rfl⟩ := prefix_flatMap_of_length_le_one (fun p _ ↦ hlen true p) hpre
    rw [List.length_range] at ht_len
    rw [htake_range t ht_len]
    have hpre_red : (List.range t).flatMap (cellF false) <+: twoStepReducedColWord x y α β γ := by
      rw [hword_false, ← htake_range t ht_len]
      exact (List.take_prefix t _).flatMap _
    have hred_le := dominates_iff.mp hred _ hpre_red
    rw [hcount_eq false ht_len x, hcount_eq false ht_len y] at hred_le
    rw [hcount_eq true ht_len x, hcount_eq true ht_len y]
    have hrow_le : ∀ i ∈ Finset.range H,
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell true x y α β γ c i).count y else 0) +
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell false x y α β γ c i).count x else 0) ≤
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell true x y α β γ c i).count x else 0) +
        (∑ c ∈ Finset.range W,
          if c * H + (H - 1 - i) < t then (twoStepCell false x y α β γ c i).count y else 0) := by
      intro i hi
      by_cases htwo : α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i
      · have hfx : ∀ c, twoStepCell false x y α β γ c i = [] :=
          fun c ↦ by simp [twoStepCell, htwo]
        simp only [hfx, List.count_nil, ite_self, Finset.sum_const_zero, add_zero]
        obtain ⟨hsx, hsy⟩ := htwo_sum t i (Finset.mem_range.mp hi) htwo.1 htwo.2
        rw [hsx, hsy]
        split_ifs with hy hx
        · exact le_rfl
        · exfalso; nlinarith
        · exact Nat.zero_le 1
        · exact le_rfl
      · have heq_c : ∀ c, twoStepCell true x y α β γ c i = twoStepCell false x y α β γ c i :=
          fun c ↦ by simp [twoStepCell, htwo]
        simp only [heq_c]; omega
    have hsum_le := Finset.sum_le_sum hrow_le
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
    omega

private theorem shift_col_flatMap {L : Type*} (x₀ y₀ : L) (α₀ β₀ γ₀ : YoungDiagram)
    (N W D E : ℕ) (hαβ : α₀ ≤ β₀) (hβγ : β₀ ≤ γ₀) (hW : γ₀.rowLen 0 ≤ W) :
    ((List.range W).flatMap fun c ↦
      (List.range N).reverse.flatMap (twoStepCell false x₀ y₀ α₀ β₀ γ₀ c)) =
      ((List.range (D + W + E)).flatMap fun s ↦
        if D ≤ s then (List.range N).reverse.flatMap
          (twoStepCell false x₀ y₀ α₀ β₀ γ₀ (s - D)) else []) := by
  rw [Nat.add_assoc, List.range_add, List.flatMap_append]
  have h1 : ((List.range D).flatMap fun s ↦
      if D ≤ s then (List.range N).reverse.flatMap
        (twoStepCell false x₀ y₀ α₀ β₀ γ₀ (s - D)) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro s hs
    have hns : ¬ D ≤ s := not_le.mpr (List.mem_range.mp hs)
    simp [hns]
  rw [h1, List.nil_append, List.flatMap_map]
  have hmid : (List.range (W + E)).flatMap (fun k ↦
      if D ≤ D + k then (List.range N).reverse.flatMap
        (twoStepCell false x₀ y₀ α₀ β₀ γ₀ (D + k - D)) else []) =
      (List.range (W + E)).flatMap (fun k ↦
        (List.range N).reverse.flatMap (twoStepCell false x₀ y₀ α₀ β₀ γ₀ k)) :=
    List.flatMap_congr fun k _ ↦ by simp
  rw [hmid, List.range_add, List.flatMap_append]
  have h2 : ((List.range E).map (W + ·)).flatMap (fun c ↦
      (List.range N).reverse.flatMap (twoStepCell false x₀ y₀ α₀ β₀ γ₀ c)) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro c hc; rw [List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc; rw [List.flatMap_eq_nil_iff]; intro i _
    have hγi : γ₀.rowLen i ≤ W + r :=
      (γ₀.rowLen_anti 0 i (Nat.zero_le i)).trans (hW.trans (Nat.le_add_right _ _))
    have hβi : β₀.rowLen i ≤ W + r := (YoungDiagram.rowLen_le_of_le hβγ i).trans hγi
    have hαi : α₀.rowLen i ≤ β₀.rowLen i := YoungDiagram.rowLen_le_of_le hαβ i
    simp only [twoStepCell]; split_ifs <;> first | rfl | omega
  rw [h2, List.append_nil]

/-- **Row-Complement Equivalence of Reduced Sequences (Observation (b))**: when two $N$-row
two-step vertical strips `(α', β', γ')` and `(α, β, γ)` have complementary row increments and
constant-shifted row lengths (`α'.rowLen i + D₁ + 1 = γ.rowLen i + D₂` for all `i < N`), their
reduced column reading words match element-by-element via `x ↦ x'` and `y ↦ y'`. -/
theorem twoStepReducedColWord_rowComplement {L₁ L₂ : Type*} [DecidableEq L₁]
    (x' y' : L₂) {x y : L₁} (hne : x ≠ y)
    {α' β' γ' α β γ : YoungDiagram} {N D₁ D₂ : ℕ}
    (hαβ' : β'.IsVerticalStrip α') (hβγ' : γ'.IsVerticalStrip β')
    (hαβ : β.IsVerticalStrip α) (hβγ : γ.IsVerticalStrip β)
    (hH' : γ'.colLen 0 ≤ N) (hH : γ.colLen 0 ≤ N)
    (hcomp₁ : ∀ i < N, (β'.rowLen i - α'.rowLen i) + (γ.rowLen i - β.rowLen i) = 1)
    (hcomp₂ : ∀ i < N, (γ'.rowLen i - β'.rowLen i) + (β.rowLen i - α.rowLen i) = 1)
    (hshift : ∀ i < N, α'.rowLen i + D₁ + 1 = γ.rowLen i + D₂) :
    twoStepReducedColWord x' y' α' β' γ' =
      (twoStepReducedColWord x y α β γ).map (fun z ↦ if z = x then x' else y') := by
  set W := γ'.rowLen 0 + D₁ + γ.rowLen 0 + D₂ + 2
  rw [twoStepReducedColWord, twoStepReducedColWord,
    ← twoStepWord_pad false x' y' α' β' γ' (by omega : γ'.rowLen 0 ≤ W) hH' hαβ'.le hβγ'.le,
    ← twoStepWord_pad false x y α β γ (by omega : γ.rowLen 0 ≤ W) hH hαβ.le hβγ.le]
  set f : L₁ → L₂ := fun z ↦ if z = x then x' else y'
  have hcell_match : ∀ (c' c i : ℕ), i < N → c' + D₁ = c + D₂ →
      twoStepCell false x' y' α' β' γ' c' i = (twoStepCell false x y α β γ c i).map f := by
    intro c' c i hiN hc_eq
    have ha' := hαβ'.rowLen_le i; have hb' := hβγ'.rowLen_le i
    have ha := hαβ.rowLen_le i; have hb := hβγ.rowLen_le i
    have hc1 := hcomp₁ i hiN; have hc2 := hcomp₂ i hiN; have hs := hshift i hiN
    rcases Nat.eq_zero_or_pos (β'.rowLen i - α'.rowLen i) with hd1' | hd1' <;>
    rcases Nat.eq_zero_or_pos (γ'.rowLen i - β'.rowLen i) with hd2' | hd2'
    · have hnx' : ¬ (α'.rowLen i ≤ c' ∧ c' < β'.rowLen i) := by omega
      have hny' : ¬ (β'.rowLen i ≤ c' ∧ c' < γ'.rowLen i) := by omega
      have h3 : α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i := ⟨by omega, by omega⟩
      simp [twoStepCell, hnx', hny', h3]
    · by_cases hc' : c' = α'.rowLen i
      · have hntwo' : ¬ (α'.rowLen i < β'.rowLen i ∧ β'.rowLen i < γ'.rowLen i) := by omega
        have hnx' : ¬ (α'.rowLen i ≤ c' ∧ c' < β'.rowLen i) := by omega
        have hy' : β'.rowLen i ≤ c' ∧ c' < γ'.rowLen i := ⟨by omega, by omega⟩
        have hntwo : ¬ (α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i) := by omega
        have hnx : ¬ (α.rowLen i ≤ c ∧ c < β.rowLen i) := by omega
        have hy : β.rowLen i ≤ c ∧ c < γ.rowLen i := ⟨by omega, by omega⟩
        simp [twoStepCell, hntwo', hnx', hy', hntwo, hnx, hy, f, hne.symm]
      · have hnx' : ¬ (α'.rowLen i ≤ c' ∧ c' < β'.rowLen i) := by omega
        have hny' : ¬ (β'.rowLen i ≤ c' ∧ c' < γ'.rowLen i) := by omega
        have hnx : ¬ (α.rowLen i ≤ c ∧ c < β.rowLen i) := by omega
        have hny : ¬ (β.rowLen i ≤ c ∧ c < γ.rowLen i) := by omega
        simp [twoStepCell, hnx', hny', hnx, hny]
    · by_cases hc' : c' = α'.rowLen i
      · have hntwo' : ¬ (α'.rowLen i < β'.rowLen i ∧ β'.rowLen i < γ'.rowLen i) := by omega
        have hx' : α'.rowLen i ≤ c' ∧ c' < β'.rowLen i := ⟨by omega, by omega⟩
        have hntwo : ¬ (α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i) := by omega
        have hx : α.rowLen i ≤ c ∧ c < β.rowLen i := ⟨by omega, by omega⟩
        simp [twoStepCell, hntwo', hx', hntwo, hx, f]
      · have hnx' : ¬ (α'.rowLen i ≤ c' ∧ c' < β'.rowLen i) := by omega
        have hny' : ¬ (β'.rowLen i ≤ c' ∧ c' < γ'.rowLen i) := by omega
        have hnx : ¬ (α.rowLen i ≤ c ∧ c < β.rowLen i) := by omega
        have hny : ¬ (β.rowLen i ≤ c ∧ c < γ.rowLen i) := by omega
        simp [twoStepCell, hnx', hny', hnx, hny]
    · have h1 : α'.rowLen i < β'.rowLen i ∧ β'.rowLen i < γ'.rowLen i := ⟨by omega, by omega⟩
      have hnx : ¬ (α.rowLen i ≤ c ∧ c < β.rowLen i) := by omega
      have hny : ¬ (β.rowLen i ≤ c ∧ c < γ.rowLen i) := by omega
      simp [twoStepCell, h1, hnx, hny]
  have hzero' : ∀ c' i, i < N → c' + D₁ < D₂ → twoStepCell false x' y' α' β' γ' c' i = [] := by
    intro c' i hiN hlt
    have ha := hαβ.rowLen_le i; have hb := hβγ.rowLen_le i
    have hc1 := hcomp₁ i hiN; have hc2 := hcomp₂ i hiN; have hs := hshift i hiN
    by_cases hγ0 : γ.rowLen i = 0
    · have h1 : α'.rowLen i < β'.rowLen i ∧ β'.rowLen i < γ'.rowLen i := ⟨by omega, by omega⟩
      simp [twoStepCell, h1]
    · have hc'_lt : c' < α'.rowLen i := by omega
      have ha' := hαβ'.rowLen_le i
      have hnx' : ¬ (α'.rowLen i ≤ c' ∧ c' < β'.rowLen i) := by omega
      have hny' : ¬ (β'.rowLen i ≤ c' ∧ c' < γ'.rowLen i) := by omega
      simp [twoStepCell, hnx', hny']
  have hzero : ∀ c i, i < N → c + D₂ < D₁ → twoStepCell false x y α β γ c i = [] := by
    intro c i hiN hlt
    have ha := hαβ.rowLen_le_succ i; have hb := hβγ.rowLen_le_succ i
    have ha_le := hαβ.rowLen_le i; have hb_le := hβγ.rowLen_le i
    have hs := hshift i hiN
    by_cases hc_lt : c < α.rowLen i
    · have hnx : ¬ (α.rowLen i ≤ c ∧ c < β.rowLen i) := by omega
      have hny : ¬ (β.rowLen i ≤ c ∧ c < γ.rowLen i) := by omega
      simp [twoStepCell, hnx, hny]
    · have htwo : α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i := ⟨by omega, by omega⟩
      simp [twoStepCell, htwo]
  have hlen_eq : D₂ + W + D₁ = D₁ + W + D₂ := by omega
  rw [shift_col_flatMap x' y' α' β' γ' N W D₁ D₂ hαβ'.le hβγ'.le (by simp [W]; omega),
    shift_col_flatMap x y α β γ N W D₂ D₁ hαβ.le hβγ.le (by simp [W]; omega),
    hlen_eq, List.map_flatMap]
  refine List.flatMap_congr fun s _ ↦ ?_
  by_cases hd1 : D₁ ≤ s <;> by_cases hd2 : D₂ ≤ s
  · simp only [hd1, hd2, ↓reduceIte, List.map_flatMap]
    exact List.flatMap_congr fun i hi ↦
      hcell_match (s - D₁) (s - D₂) i (List.mem_range.mp (List.mem_reverse.mp hi)) (by omega)
  · simp only [hd1, hd2, ↓reduceIte, List.map_nil, List.flatMap_eq_nil_iff]
    intro i hi
    exact hzero' (s - D₁) i (List.mem_range.mp (List.mem_reverse.mp hi)) (by omega)
  · simp only [hd1, hd2, ↓reduceIte]
    suffices hnil :
        (List.range N).reverse.flatMap (twoStepCell false x y α β γ (s - D₂)) = [] by
      rw [hnil, List.map_nil]
    rw [List.flatMap_eq_nil_iff]; intro i hi
    exact hzero (s - D₂) i (List.mem_range.mp (List.mem_reverse.mp hi)) (by omega)
  · simp [hd1, hd2]

/-- Combining Observations (a) and (b): under row complementation and constant shift, dominance of
`x'` over `y'` in `(α', β', γ')` is equivalent to dominance of `x` over `y` in `(α, β, γ)`. -/
theorem dominates_twoStepColWord_iff_rowComplement {L₁ L₂ : Type*}
    [DecidableEq L₁] [DecidableEq L₂]
    {x' y' : L₂} {x y : L₁} (hne' : x' ≠ y') (hne : x ≠ y)
    {α' β' γ' α β γ : YoungDiagram} {N D₁ D₂ : ℕ}
    (hαβ' : β'.IsVerticalStrip α') (hβγ' : γ'.IsVerticalStrip β')
    (hαβ : β.IsVerticalStrip α) (hβγ : γ.IsVerticalStrip β)
    (hH' : γ'.colLen 0 ≤ N) (hH : γ.colLen 0 ≤ N)
    (hcomp₁ : ∀ i < N, (β'.rowLen i - α'.rowLen i) + (γ.rowLen i - β.rowLen i) = 1)
    (hcomp₂ : ∀ i < N, (γ'.rowLen i - β'.rowLen i) + (β.rowLen i - α.rowLen i) = 1)
    (hshift : ∀ i < N, α'.rowLen i + D₁ + 1 = γ.rowLen i + D₂) :
    Dominates x' y' (twoStepColWord x' y' α' β' γ') ↔
      Dominates x y (twoStepColWord x y α β γ) := by
  rw [dominates_twoStepColWord_iff_reduced hne' hαβ' hβγ',
    dominates_twoStepColWord_iff_reduced hne hαβ hβγ,
    twoStepReducedColWord_rowComplement x' y' hne hαβ' hβγ' hαβ hβγ hH' hH hcomp₁ hcomp₂ hshift]
  set f : L₁ → L₂ := fun z ↦ if z = x then x' else y'
  have hmem : ∀ z ∈ twoStepReducedColWord x y α β γ, z = x ∨ z = y := by
    intro z hz
    simp only [twoStepReducedColWord, List.mem_flatMap] at hz
    obtain ⟨c, _, i, _, hp⟩ := hz
    simp only [twoStepCell] at hp
    split_ifs at hp <;> simp at hp <;> simp [hp]
  have hcount_xy : ∀ p : List L₁, (∀ z ∈ p, z = x ∨ z = y) →
      (p.map f).count x' = p.count x ∧ (p.map f).count y' = p.count y := by
    intro p hp
    induction p with
    | nil => simp
    | cons a as ih =>
      have ha := hp a List.mem_cons_self
      obtain ⟨ihx, ihy⟩ := ih (fun z hz ↦ hp z (List.mem_cons_of_mem a hz))
      rcases ha with rfl | rfl
      · simp [f, hne, hne', ihx, ihy]
      · simp [f, hne.symm, hne'.symm, ihx, ihy]
  rw [dominates_iff, dominates_iff]
  constructor
  · intro h p hp
    have hpm : ∀ z ∈ p, z = x ∨ z = y := by
      obtain ⟨s, hs⟩ := hp; exact fun z hz ↦ hmem z (hs ▸ List.mem_append_left s hz)
    have hc := h (p.map f) (hp.map f)
    obtain ⟨hx, hy⟩ := hcount_xy p hpm
    rwa [hx, hy] at hc
  · intro h p' hp'
    have hpre : p' = ((twoStepReducedColWord x y α β γ).take p'.length).map f :=
      (List.prefix_iff_eq_take.mp hp').trans List.map_take.symm
    set q := (twoStepReducedColWord x y α β γ).take p'.length
    have hq_pre : q <+: twoStepReducedColWord x y α β γ := List.take_prefix _ _
    have hqm : ∀ z ∈ q, z = x ∨ z = y := by
      obtain ⟨s, hs⟩ := hq_pre; exact fun z hz ↦ hmem z (hs ▸ List.mem_append_left s hz)
    obtain ⟨hx, hy⟩ := hcount_xy q hqm
    rw [hpre, hx, hy]
    exact h q hq_pre

end Papers.arxiv_2507_22981
