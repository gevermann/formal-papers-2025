module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Wheeler Automata Properties, Convex Congruence Construction, and Figure 1

This module proves the foundational properties of Wheeler DFAs from Section 2
(`main.tex:176-225`) of `arXiv:2504.19537`:

* Input-consistency (`IsWheelerOrder.isInputConsistent`, `incomingLabels_exists_unique`).
* Co-lexicographical monotonicity (`IsWheelerOrder.colexLt_of_lt`), convexity of reaching sets
  (`IsWheelerOrder.convex`), and uniqueness of the Wheeler state order (`IsWheelerOrder.unique`,
  `isWheelerDFA_iff_wheelerPartialLe_total`).
* The canonical convex Myhill–Nerode congruence `convEquiv` on `Pref(L)` and the construction of
  a finite WDFA whenever its quotient is finite (`isWheelerLanguage_of_finite_convQuotient`).
* Word powers `wordPow` and co-lexicographical suffix-comparison lemmas used in cycle arguments.
* **Figure 1 (`fig:example WDFA`, `main.tex:192-218`)**: the 6-state WDFA recognizing
  `a c* ∪ d c+ f` and uniqueness of its Wheeler order `s < q₁ < q₂ < q₃ < q₄ < q₅`.

## Main results

* `Papers.arxiv_2504_19537.PDFA.IsWheelerOrder.isInputConsistent`
* `Papers.arxiv_2504_19537.PDFA.IsWheelerOrder.colexLt_of_lt`
* `Papers.arxiv_2504_19537.PDFA.IsWheelerOrder.unique`
* `Papers.arxiv_2504_19537.PDFA.isWheelerDFA_iff_wheelerPartialLe_total`
* `Papers.arxiv_2504_19537.isWheelerLanguage_of_finite_convQuotient`
* `Papers.arxiv_2504_19537.fig1WDFA_isWheelerOrder`
-/

public section

namespace Papers.arxiv_2504_19537

open scoped Computability

universe u v

/-! ### Basic properties of Wheeler DFAs (`main.tex:187-224`) -/

namespace PDFA

variable {α : Type u} {Q : Type v} {M : PDFA α Q} {le : LinearOrder α} {ord : LinearOrder Q}

/-- Axiom (W1) implies that every WDFA is input-consistent (`main.tex:187-188`). -/
theorem IsWheelerOrder.isInputConsistent (h : M.IsWheelerOrder le ord) : M.IsInputConsistent := by
  let _ : LinearOrder α := le
  let _ : LinearOrder Q := ord
  rw [isInputConsistent_iff]
  intro q _ a ha b hb
  rw [mem_incomingLabels] at ha hb
  rcases ha with ⟨p₁, hp₁⟩
  rcases hb with ⟨p₂, hp₂⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd (h.w1 p₁ p₂ q q a b hp₁ hp₂ hlt) (lt_irrefl q)
  · rfl
  · exact absurd (h.w1 p₂ p₁ q q b a hp₂ hp₁ hgt) (lt_irrefl q)

/-- In a trimmed WDFA, every non-initial state has a unique incoming label (`main.tex:188`). -/
theorem IsWheelerOrder.incomingLabels_exists_unique (h : M.IsWheelerOrder le ord)
    {q : Q} (hq : M.start ≠ some q) : ∃! a : α, a ∈ M.incomingLabels q := by
  obtain ⟨w, hw⟩ := h.isTrimmed.reachable q
  rw [mem_reaching] at hw
  cases hw_rev : w.reverse with
  | nil =>
    have hw0 : w = [] := List.reverse_eq_nil_iff.mp hw_rev
    subst hw0
    rw [eval_nil] at hw
    exact absurd hw hq
  | cons a rest =>
    have hw' : w = rest.reverse ++ [a] := by
      have := congrArg List.reverse hw_rev
      simpa using this
    rw [hw', eval_concat_eq_some] at hw
    rcases hw with ⟨p, _, hpa⟩
    refine ⟨a, (M.mem_incomingLabels).mpr ⟨p, hpa⟩, fun b hb =>
      (isInputConsistent_iff M).mp h.isInputConsistent q hq hb
        ((M.mem_incomingLabels).mpr ⟨p, hpa⟩)⟩

/-- In a WDFA, the only word reaching the initial state `s` is `[]`. -/
theorem IsWheelerOrder.eq_nil_of_eval_eq_start (h : M.IsWheelerOrder le ord)
    {s : Q} (hs : M.start = some s) {w : List α} (hw : M.eval w = some s) : w = [] := by
  cases hw_rev : w.reverse with
  | nil => exact List.reverse_eq_nil_iff.mp hw_rev
  | cons a rest =>
    have hw' : w = rest.reverse ++ [a] := by
      have := congrArg List.reverse hw_rev
      simpa using this
    rw [hw', eval_concat_eq_some] at hw
    rcases hw with ⟨p, _, hpa⟩
    exact absurd hpa (h.start_no_incoming s hs p a)

/-- Order monotonicity of a WDFA: `p < q` implies `x ≺ y` for all `x ∈ I_p, y ∈ I_q`
(`main.tex:220-224`). -/
theorem IsWheelerOrder.colexLt_of_lt (h : M.IsWheelerOrder le ord)
    {p q : Q} {x y : List α} (hpq : ord.lt p q) (hx : x ∈ M.reaching p) (hy : y ∈ M.reaching q) :
    colexLt le x y := by
  let _ : LinearOrder α := le
  let _ : LinearOrder Q := ord
  rw [mem_reaching] at hx hy
  suffices ∀ n, ∀ p q x y, x.length + y.length ≤ n →
      ord.lt p q → M.eval x = some p → M.eval y = some q → colexLt le x y from
    this (x.length + y.length) p q x y le_rfl hpq hx hy
  intro n
  induction n with
  | zero =>
    intro p q x y hlen hpq hx hy
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx0; subst hy0
    have hEq : p = q := Option.some.inj (hx.symm.trans hy)
    exact absurd (hEq ▸ hpq) (lt_irrefl q)
  | succ n ih =>
    intro p q x y hlen hpq hx hy
    cases hx_rev : x.reverse with
    | nil =>
      have hx0 : x = [] := List.reverse_eq_nil_iff.mp hx_rev
      subst hx0
      have hy_ne : y ≠ [] := by
        rintro rfl
        have hEq : p = q := Option.some.inj (hx.symm.trans hy)
        exact lt_irrefl q (hEq ▸ hpq)
      exact colexLt_nil_of_ne_nil le hy_ne
    | cons a x' =>
      have hx' : x = x'.reverse ++ [a] := by
        have := congrArg List.reverse hx_rev; simpa using this
      cases hy_rev : y.reverse with
      | nil =>
        have hy0 : y = [] := List.reverse_eq_nil_iff.mp hy_rev
        subst hy0
        rw [eval_nil] at hy
        have hle : ord.le q p := h.start_min q hy p
        exact absurd hpq (not_lt_of_ge hle)
      | cons b y' =>
        have hy' : y = y'.reverse ++ [b] := by
          have := congrArg List.reverse hy_rev; simpa using this
        rw [hx', eval_concat_eq_some] at hx
        rw [hy', eval_concat_eq_some] at hy
        rcases hx with ⟨p₀, hp₀, hpa⟩
        rcases hy with ⟨q₀, hq₀, hqb⟩
        rcases lt_trichotomy a b with hab | rfl | hba
        · rw [hx', hy']
          exact colexLt_concat_of_lt le x'.reverse y'.reverse hab
        · have hpq₀ : ord.lt p₀ q₀ := by
            rcases lt_trichotomy p₀ q₀ with hlt | rfl | hgt
            · exact hlt
            · have hEq : p = q := Option.some.inj (hpa.symm.trans hqb)
              exact absurd (hEq ▸ hpq) (lt_irrefl q)
            · have hqp : ord.lt q p := h.w2 q₀ p₀ q p a hqb hpa hgt (ne_of_gt hpq)
              exact absurd (lt_trans hpq hqp) (lt_irrefl p)
          have hlen' : x'.reverse.length + y'.reverse.length ≤ n := by
            have hlx : x.length = x'.reverse.length + 1 := by simp [hx']
            have hly : y.length = y'.reverse.length + 1 := by simp [hy']
            omega
          have hprev := ih p₀ q₀ x'.reverse y'.reverse hlen' hpq₀ hp₀ hq₀
          rw [hx', hy']
          exact (colexLt_append_right_iff le x'.reverse y'.reverse [a]).mpr hprev
        · have hqp : ord.lt q p := h.w1 q₀ p₀ q p b a hqb hpa hba
          exact absurd (lt_trans hpq hqp) (lt_irrefl p)

/-- In a WDFA, every reaching set `I_p` is co-lexicographically convex. -/
theorem IsWheelerOrder.convex (h : M.IsWheelerOrder le ord)
    {p q : Q} {x y z : List α} (hx : x ∈ M.reaching p) (hz : z ∈ M.reaching p)
    (hy : y ∈ M.reaching q) (hxy : colexLt le x y) (hyz : colexLt le y z) : p = q := by
  let _ : LinearOrder Q := ord
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact absurd (h.colexLt_of_lt hlt hz hy) (colexLt_asymm le hyz)
  · rfl
  · exact absurd (h.colexLt_of_lt hgt hy hx) (colexLt_asymm le hxy)

/-- The Wheeler state order agrees with `wheelerPartialLe` (`main.tex:220-224`). -/
theorem IsWheelerOrder.le_iff_wheelerPartialLe (h : M.IsWheelerOrder le ord) (p q : Q) :
    ord.le p q ↔ M.wheelerPartialLe le p q := by
  let _ : LinearOrder Q := ord
  rw [wheelerPartialLe_iff]
  constructor
  · intro hpq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr fun x hx y hy => h.colexLt_of_lt hlt hx hy
  · rintro (rfl | hall)
    · exact le_rfl
    · by_contra hnot
      have hgt : ord.lt q p := lt_of_not_ge hnot
      obtain ⟨x, hx⟩ := h.isTrimmed.reachable p
      obtain ⟨y, hy⟩ := h.isTrimmed.reachable q
      exact colexLt_asymm le (hall x hx y hy) (h.colexLt_of_lt hgt hy hx)

/-- Uniqueness of the Wheeler state order (`main.tex:220`). -/
theorem IsWheelerOrder.unique {ord₁ ord₂ : LinearOrder Q}
    (h1 : M.IsWheelerOrder le ord₁) (h2 : M.IsWheelerOrder le ord₂) (p q : Q) :
    ord₁.le p q ↔ ord₂.le p q :=
  (h1.le_iff_wheelerPartialLe p q).trans (h2.le_iff_wheelerPartialLe p q).symm

/-- A trimmed, input-consistent DFA with no edges entering `s` is Wheeler iff `≤_D` is total
(`main.tex:220-224`). -/
theorem isWheelerDFA_iff_wheelerPartialLe_total (M : PDFA α Q) (le : LinearOrder α)
    (hT : M.IsTrimmed) (hIC : M.IsInputConsistent)
    (hNoIn : ∀ s, M.start = some s → ∀ p a, M.step p a ≠ some s) :
    M.IsWheelerDFA le ↔ ∀ p q : Q, M.wheelerPartialLe le p q ∨ M.wheelerPartialLe le q p := by
  classical
  rw [isWheelerDFA_iff]
  constructor
  · rintro ⟨ord, hord⟩ p q
    let _ : LinearOrder Q := ord
    rw [← hord.le_iff_wheelerPartialLe, ← hord.le_iff_wheelerPartialLe]
    exact le_total p q
  · intro htot
    have hrefl : ∀ p, M.wheelerPartialLe le p p := fun p =>
      (wheelerPartialLe_iff M le p p).mpr (Or.inl rfl)
    have hantisymm : ∀ p q, M.wheelerPartialLe le p q → M.wheelerPartialLe le q p → p = q := by
      intro p q hpq hqp
      rw [wheelerPartialLe_iff] at hpq hqp
      rcases hpq with rfl | hpq
      · rfl
      · rcases hqp with rfl | hqp
        · rfl
        · obtain ⟨x, hx⟩ := hT.reachable p
          obtain ⟨y, hy⟩ := hT.reachable q
          exact absurd (hqp y hy x hx) (colexLt_asymm le (hpq x hx y hy))
    have htrans : ∀ p q r, M.wheelerPartialLe le p q → M.wheelerPartialLe le q r →
        M.wheelerPartialLe le p r := by
      intro p q r hpq hqr
      rw [wheelerPartialLe_iff] at hpq hqr ⊢
      rcases hpq with rfl | hpq
      · exact hqr
      · rcases hqr with rfl | hqr
        · exact Or.inr hpq
        · refine Or.inr fun x hx z hz => ?_
          obtain ⟨y, hy⟩ := hT.reachable q
          exact colexLt_trans le (hpq x hx y hy) (hqr y hy z hz)
    let ord : LinearOrder Q :=
      { le := M.wheelerPartialLe le
        le_refl := hrefl
        le_trans := htrans
        le_antisymm := hantisymm
        le_total := htot
        toDecidableLE := Classical.decRel _ }
    have hlt_iff : ∀ p q, ord.lt p q ↔
        p ≠ q ∧ ∀ x ∈ M.reaching p, ∀ y ∈ M.reaching q, colexLt le x y := by
      intro p q
      let _ : LinearOrder Q := ord
      rw [lt_iff_le_and_ne]
      change M.wheelerPartialLe le p q ∧ p ≠ q ↔ _
      rw [wheelerPartialLe_iff]
      constructor
      · rintro ⟨rfl | hall, hne⟩
        · exact absurd rfl hne
        · exact ⟨hne, hall⟩
      · rintro ⟨hne, hall⟩
        exact ⟨Or.inr hall, hne⟩
    refine ⟨ord, ⟨hT, hNoIn, ?_, ?_, ?_⟩⟩
    · intro s hs q
      change M.wheelerPartialLe le s q
      rw [wheelerPartialLe_iff]
      by_cases hsq : s = q
      · exact Or.inl hsq
      · refine Or.inr fun x hx y hy => ?_
        have hx0 : x = [] := by
          cases hx_rev : x.reverse with
          | nil => exact List.reverse_eq_nil_iff.mp hx_rev
          | cons a rest =>
            have hx' : x = rest.reverse ++ [a] := by
              have := congrArg List.reverse hx_rev; simpa using this
            rw [mem_reaching, hx', eval_concat_eq_some] at hx
            rcases hx with ⟨p, _, hpa⟩
            exact absurd hpa (hNoIn s hs p a)
        subst hx0
        have hy_ne : y ≠ [] := by
          rintro rfl
          rw [mem_reaching, eval_nil] at hy
          exact hsq (Option.some.inj (hs.symm.trans hy))
        exact colexLt_nil_of_ne_nil le hy_ne
    · intro p q p' q' a b hpa hqb hab
      let _ : LinearOrder α := le
      have hp'ne : p' ≠ q' := by
        rintro rfl
        have hs : M.start ≠ some p' := fun h => hNoIn p' h p a hpa
        have hEq : a = b := (isInputConsistent_iff M).mp hIC p' hs
          ((M.mem_incomingLabels).mpr ⟨p, hpa⟩) ((M.mem_incomingLabels).mpr ⟨q, hqb⟩)
        exact lt_irrefl a (hEq ▸ hab)
      have hlt_one : ∀ x ∈ M.reaching p', ∀ y ∈ M.reaching q', colexLt le x y := by
        intro x hx y hy
        obtain ⟨u, hu⟩ := hT.reachable p
        obtain ⟨v, hv⟩ := hT.reachable q
        have hua : u ++ [a] ∈ M.reaching p' :=
          M.mem_reaching.mpr (M.eval_concat_eq_some.mpr ⟨p, M.mem_reaching.mp hu, hpa⟩)
        have hvb : v ++ [b] ∈ M.reaching q' :=
          M.mem_reaching.mpr (M.eval_concat_eq_some.mpr ⟨q, M.mem_reaching.mp hv, hqb⟩)
        have h1 : colexLt le (u ++ [a]) (v ++ [b]) := colexLt_concat_of_lt le u v hab
        have htot' := htot p' q'
        rw [wheelerPartialLe_iff, wheelerPartialLe_iff] at htot'
        rcases htot' with (rfl | hall) | (rfl | hall)
        · exact absurd rfl hp'ne
        · exact hall x hx y hy
        · exact absurd rfl hp'ne
        · exact absurd (hall (v ++ [b]) hvb (u ++ [a]) hua) (colexLt_asymm le h1)
      exact (hlt_iff p' q').mpr ⟨hp'ne, hlt_one⟩
    · intro p q p' q' a hpa hqb hpq hp'q'
      have hpq_all := ((hlt_iff p q).mp hpq).2
      refine (hlt_iff p' q').mpr ⟨hp'q', fun x hx y hy => ?_⟩
      obtain ⟨u, hu⟩ := hT.reachable p
      obtain ⟨v, hv⟩ := hT.reachable q
      have hua : u ++ [a] ∈ M.reaching p' :=
        M.mem_reaching.mpr (M.eval_concat_eq_some.mpr ⟨p, M.mem_reaching.mp hu, hpa⟩)
      have hva : v ++ [a] ∈ M.reaching q' :=
        M.mem_reaching.mpr (M.eval_concat_eq_some.mpr ⟨q, M.mem_reaching.mp hv, hqb⟩)
      have h1 : colexLt le (u ++ [a]) (v ++ [a]) :=
        (colexLt_append_right_iff le u v [a]).mpr (hpq_all u hu v hv)
      have htot' := htot p' q'
      rw [wheelerPartialLe_iff, wheelerPartialLe_iff] at htot'
      rcases htot' with (rfl | hall) | (rfl | hall)
      · exact absurd rfl hp'q'
      · exact hall x hx y hy
      · exact absurd rfl hp'q'
      · exact absurd (hall (v ++ [a]) hva (u ++ [a]) hua) (colexLt_asymm le h1)

end PDFA

/-! ### Canonical convex Myhill–Nerode congruence and WDFA construction -/

/-- The canonical convex refinement of Myhill–Nerode equivalence on `Pref(L)` w.r.t. `le`:
two prefixes `x, y ∈ Pref(L)` are equivalent iff every prefix lying co-lexicographically
between them has the same left quotient in `L`. -/
def convEquiv {α : Type u} (le : LinearOrder α) (L : Language α)
    (x y : {w : List α // w ∈ prefixes L}) : Prop :=
  ∀ z : List α, z ∈ prefixes L →
    (colexLe le x.val z ∧ colexLe le z y.val ∨ colexLe le y.val z ∧ colexLe le z x.val) →
    L.leftQuotient z = L.leftQuotient x.val

theorem convEquiv_iff {α : Type u} (le : LinearOrder α) (L : Language α)
    (x y : {w : List α // w ∈ prefixes L}) :
    convEquiv le L x y ↔
      ∀ z : List α, z ∈ prefixes L →
        (colexLe le x.val z ∧ colexLe le z y.val ∨ colexLe le y.val z ∧ colexLe le z x.val) →
        L.leftQuotient z = L.leftQuotient x.val := Iff.rfl

theorem convEquiv_refl {α : Type u} (le : LinearOrder α) (L : Language α)
    (x : {w : List α // w ∈ prefixes L}) : convEquiv le L x x := by
  intro z _ h
  have hzx : z = x.val := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact colexLe_antisymm le h2 h1
  rw [hzx]

theorem convEquiv_leftQuotient_eq {α : Type u} {le : LinearOrder α} {L : Language α}
    {x y : {w : List α // w ∈ prefixes L}} (h : convEquiv le L x y) :
    L.leftQuotient y.val = L.leftQuotient x.val := by
  apply h y.val y.property
  rcases colexLe_total le x.val y.val with hxy | hyx
  · exact Or.inl ⟨hxy, colexLe_refl le y.val⟩
  · exact Or.inr ⟨colexLe_refl le y.val, hyx⟩

theorem convEquiv_symm {α : Type u} {le : LinearOrder α} {L : Language α}
    {x y : {w : List α // w ∈ prefixes L}} (h : convEquiv le L x y) :
    convEquiv le L y x := by
  intro z hz hbet
  rw [convEquiv_leftQuotient_eq h]
  exact h z hz hbet.symm

theorem convEquiv_trans {α : Type u} {le : LinearOrder α} {L : Language α}
    {x y z : {w : List α // w ∈ prefixes L}}
    (hxy : convEquiv le L x y) (hyz : convEquiv le L y z) :
    convEquiv le L x z := by
  intro w hw hbet
  rcases hbet with ⟨hxw, hwz⟩ | ⟨hzw, hwx⟩
  · rcases colexLe_total le w y.val with hwy | hyw
    · exact hxy w hw (Or.inl ⟨hxw, hwy⟩)
    · rw [← convEquiv_leftQuotient_eq hxy]
      exact hyz w hw (Or.inl ⟨hyw, hwz⟩)
  · rcases colexLe_total le y.val w with hyw | hwy
    · exact hxy w hw (Or.inr ⟨hyw, hwx⟩)
    · rw [← convEquiv_leftQuotient_eq hxy]
      exact hyz w hw (Or.inr ⟨hzw, hwy⟩)

/-- The setoid on `Pref(L)` defined by `convEquiv`. -/
@[expose]
def convSetoid {α : Type u} (le : LinearOrder α) (L : Language α) :
    Setoid {w : List α // w ∈ prefixes L} where
  r := convEquiv le L
  iseqv := ⟨convEquiv_refl le L, convEquiv_symm, convEquiv_trans⟩

/-- Words squeezed co-lexicographically between two words ending in `a` also end in `a`. -/
private theorem getLast?_eq_of_colex_between {α : Type u} (le : LinearOrder α)
    {u v w : List α} (hlast : u.getLast? = v.getLast?)
    (huw : colexLt le u w) (hwv : colexLt le w v) : u.getLast? = w.getLast? := by
  let _ : LinearOrder α := le
  cases hu_rev : u.reverse with
  | nil =>
    have hu0 : u = [] := List.reverse_eq_nil_iff.mp hu_rev
    subst hu0
    have hv0 : v = [] := List.getLast?_eq_none_iff.mp hlast.symm
    subst hv0
    exact absurd (colexLt_trans le huw hwv) (colexLt_irrefl le [])
  | cons a ur =>
    have hu' : u = ur.reverse ++ [a] := by
      have := congrArg List.reverse hu_rev; simpa using this
    have hv_last : v.getLast? = some a := by
      rw [← hlast, hu', List.getLast?_concat]
    cases hv_rev : v.reverse with
    | nil =>
      have hv0 : v = [] := List.reverse_eq_nil_iff.mp hv_rev
      subst hv0; simp at hv_last
    | cons b vr =>
      have hv' : v = vr.reverse ++ [b] := by
        have := congrArg List.reverse hv_rev; simpa using this
      have hba : b = a := by
        rw [hv', List.getLast?_concat] at hv_last; exact Option.some.inj hv_last
      subst b
      cases hw_rev : w.reverse with
      | nil =>
        have hw0 : w = [] := List.reverse_eq_nil_iff.mp hw_rev
        subst hw0; exact absurd huw (not_colexLt_nil le u)
      | cons c wr =>
        have hw' : w = wr.reverse ++ [c] := by
          have := congrArg List.reverse hw_rev; simpa using this
        have hca : c = a := by
          rcases lt_trichotomy c a with hlt | rfl | hgt
          · exact absurd (colexLt_concat_of_lt le wr.reverse ur.reverse hlt)
              (colexLt_asymm le (by rwa [← hu', ← hw']))
          · rfl
          · exact absurd (colexLt_concat_of_lt le vr.reverse wr.reverse hgt)
              (colexLt_asymm le (by rwa [← hv', ← hw']))
        rw [hu', hw', hca, List.getLast?_concat, List.getLast?_concat]

private theorem convEquiv_append_singleton {α : Type u} {le : LinearOrder α} {L : Language α}
    {x y : {w : List α // w ∈ prefixes L}} (a : α)
    (hxa : x.val ++ [a] ∈ prefixes L) (hya : y.val ++ [a] ∈ prefixes L)
    (h : convEquiv le L x y) :
    convEquiv le L ⟨x.val ++ [a], hxa⟩ ⟨y.val ++ [a], hya⟩ := by
  let _ : LinearOrder α := le
  have hlast : ∀ z u v : List α,
      colexLe le (u ++ [a]) z → colexLe le z (v ++ [a]) →
      ∃ z', z = z' ++ [a] ∧ colexLe le u z' ∧ colexLe le z' v := by
    intro z u v huz hzv
    cases hz_rev : z.reverse with
    | nil =>
      have hz0 : z = [] := List.reverse_eq_nil_iff.mp hz_rev
      subst hz0
      rcases huz with hEq | hlt
      · simp at hEq
      · exact absurd hlt (not_colexLt_nil le _)
    | cons c rest =>
      have hz' : z = rest.reverse ++ [c] := by
        have := congrArg List.reverse hz_rev; simpa using this
      have hca : c = a := by
        rcases lt_trichotomy c a with hlt | rfl | hgt
        · have hlt' : colexLt le z (u ++ [a]) := by
            rw [hz']; exact colexLt_concat_of_lt le rest.reverse u hlt
          rcases huz with heq | hlt2
          · rw [heq] at hlt'; exact absurd hlt' (colexLt_irrefl le z)
          · exact absurd hlt2 (colexLt_asymm le hlt')
        · rfl
        · have hgt' : colexLt le (v ++ [a]) z := by
            rw [hz']; exact colexLt_concat_of_lt le v rest.reverse hgt
          rcases hzv with heq | hlt2
          · rw [← heq] at hgt'; exact absurd hgt' (colexLt_irrefl le z)
          · exact absurd hlt2 (colexLt_asymm le hgt')
      subst hca
      rw [hz'] at huz hzv
      exact ⟨rest.reverse, hz',
        (colexLe_append_right_iff le u rest.reverse [c]).mp huz,
        (colexLe_append_right_iff le rest.reverse v [c]).mp hzv⟩
  intro z hz hbet
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hlast z x.val y.val h1 h2 with ⟨z', rfl, hxz', hz'y⟩
    have hz'p : z' ∈ prefixes L := prefixes_closed hz
    have hq : L.leftQuotient z' = L.leftQuotient x.val := h z' hz'p (Or.inl ⟨hxz', hz'y⟩)
    rw [Language.leftQuotient_append, Language.leftQuotient_append, hq]
  · rcases hlast z y.val x.val h1 h2 with ⟨z', rfl, hyz', hz'x⟩
    have hz'p : z' ∈ prefixes L := prefixes_closed hz
    have hq : L.leftQuotient z' = L.leftQuotient x.val := h z' hz'p (Or.inr ⟨hyz', hz'x⟩)
    rw [Language.leftQuotient_append, Language.leftQuotient_append, hq]

/-- Input-consistent refinement of `convEquiv`: also requires equal last letter (`getLast?`). -/
private def icConvSetoid {α : Type u} (le : LinearOrder α) (L : Language α) :
    Setoid {w : List α // w ∈ prefixes L} where
  r x y := convEquiv le L x y ∧ x.val.getLast? = y.val.getLast?
  iseqv :=
    ⟨fun x => ⟨convEquiv_refl le L x, rfl⟩,
     fun h => ⟨convEquiv_symm h.1, h.2.symm⟩,
     fun h1 h2 => ⟨convEquiv_trans h1.1 h2.1, h1.2.trans h2.2⟩⟩

/-- If `convEquiv` has finitely many classes on `Pref(L)` (with `α` finite), then `L ∈ W(≤)`. -/
theorem isWheelerLanguage_of_finite_convQuotient {α : Type u} [Finite α]
    (le : LinearOrder α) (L : Language α)
    (hfin : Finite (Quotient (convSetoid le L))) :
    IsWheelerLanguage le L := by
  classical
  let S₀ := convSetoid le L
  let S := icConvSetoid le L
  let Q₀ := Quotient S
  have hfinQ₀ : Finite Q₀ := by
    let f : Q₀ → Quotient S₀ × Option α :=
      Quotient.lift (fun x => (Quotient.mk S₀ x, x.val.getLast?)) (fun x y h =>
        Prod.ext (Quotient.sound h.1) h.2)
    have : Finite (Quotient S₀ × Option α) := inferInstance
    refine Finite.of_injective f ?_
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) hq
    apply Quotient.sound
    exact ⟨Quotient.exact (congrArg Prod.fst h), congrArg Prod.snd h⟩
  by_cases hL : ∃ w, w ∈ L
  · have hnil : [] ∈ prefixes L := nil_mem_prefixes_iff.mpr hL
    have : Fintype Q₀ := Fintype.ofFinite Q₀
    let stepFn : Q₀ → α → Option Q₀ := fun q a =>
      Quotient.liftOn q
        (fun x => if h : x.val ++ [a] ∈ prefixes L then
          some (Quotient.mk S ⟨x.val ++ [a], h⟩) else none)
        (fun x y hxy => by
          have hqeq : L.leftQuotient x.val = L.leftQuotient y.val :=
            (convEquiv_leftQuotient_eq hxy.1).symm
          have hmem_iff : x.val ++ [a] ∈ prefixes L ↔ y.val ++ [a] ∈ prefixes L := by
            rw [mem_prefixes_iff_exists_mem_leftQuotient,
              mem_prefixes_iff_exists_mem_leftQuotient,
              Language.leftQuotient_append, Language.leftQuotient_append, hqeq]
          by_cases hx : x.val ++ [a] ∈ prefixes L
          · have hy : y.val ++ [a] ∈ prefixes L := hmem_iff.mp hx
            simp only [hx, hy, ↓reduceDIte, Option.some.injEq]
            apply Quotient.sound
            exact ⟨convEquiv_append_singleton a hx hy hxy.1, by simp⟩
          · have hy : y.val ++ [a] ∉ prefixes L := fun h => hx (hmem_iff.mpr h)
            simp [hx, hy])
    let accSet : Set Q₀ :=
      {q | Quotient.liftOn q (fun x => x.val ∈ L) (fun x y hxy => propext <| by
        have hqeq := convEquiv_leftQuotient_eq hxy.1
        have h1 : x.val ∈ L ↔ [] ∈ L.leftQuotient x.val := by
          simp [Language.mem_leftQuotient]
        have h2 : y.val ∈ L ↔ [] ∈ L.leftQuotient y.val := by
          simp [Language.mem_leftQuotient]
        rw [h1, h2, hqeq])}
    let M : PDFA α Q₀ :=
      { start := some (Quotient.mk S ⟨[], hnil⟩)
        step := stepFn
        accept := accSet }
    have heval : ∀ w : List α,
        M.eval w = if h : w ∈ prefixes L then some (Quotient.mk S ⟨w, h⟩) else none := by
      intro w
      induction w using List.reverseRecOn with
      | nil => simp [M, PDFA.eval_nil, hnil]
      | append_singleton w a ih =>
        rw [PDFA.eval_append, ih]
        by_cases hwa : w ++ [a] ∈ prefixes L
        · have hw : w ∈ prefixes L := prefixes_closed hwa
          simp only [hw, ↓reduceDIte, Option.bind_some, PDFA.evalFrom_singleton, hwa]
          change stepFn (Quotient.mk S ⟨w, hw⟩) a = some (Quotient.mk S ⟨w ++ [a], hwa⟩)
          simp [stepFn, hwa]
        · by_cases hw : w ∈ prefixes L
          · simp only [hw, ↓reduceDIte, Option.bind_some, PDFA.evalFrom_singleton, hwa]
            change stepFn (Quotient.mk S ⟨w, hw⟩) a = none
            simp [stepFn, hwa]
          · simp [hw, hwa]
    have hacc : M.accepts = L := by
      ext w
      rw [PDFA.mem_accepts, heval w]
      by_cases hw : w ∈ prefixes L
      · simp only [hw, ↓reduceDIte, Option.some.injEq, exists_eq_left']
        rfl
      · simp only [hw, ↓reduceDIte, reduceCtorEq, false_and, exists_false, false_iff]
        exact fun h => hw (mem_prefixes_of_mem h)
    have hT : M.IsTrimmed := by
      refine ⟨fun q => Quotient.inductionOn q fun x => ?_,
        fun q => Quotient.inductionOn q fun x => ?_⟩
      · refine ⟨x.val, ?_⟩
        rw [PDFA.mem_reaching, heval x.val, dite_eq_left x.property]
      · rcases mem_prefixes.mp x.property with ⟨y, hy⟩
        refine ⟨y, ?_⟩
        have hx_eval : M.eval x.val = some (Quotient.mk S x) := by
          rw [heval x.val, dite_eq_left x.property]
        rw [← M.mem_accepts_of_eval_eq_some hx_eval, hacc]
        exact hy
    have hIC : M.IsInputConsistent := by
      rw [PDFA.isInputConsistent_iff]
      intro q _ a ha b hb
      rw [PDFA.mem_incomingLabels] at ha hb
      rcases ha with ⟨p₁, hp₁⟩
      rcases hb with ⟨p₂, hp₂⟩
      refine Quotient.inductionOn₂ p₁ p₂ (fun x y hx hy => ?_) hp₁ hp₂
      have hx' : ∃ h : x.val ++ [a] ∈ prefixes L, Quotient.mk S ⟨x.val ++ [a], h⟩ = q := by
        by_cases h : x.val ++ [a] ∈ prefixes L
        · simp only [M, stepFn, Quotient.liftOn_mk, h, ↓reduceDIte, Option.some.injEq] at hx
          exact ⟨h, hx⟩
        · simp [M, stepFn, h] at hx
      have hy' : ∃ h : y.val ++ [b] ∈ prefixes L, Quotient.mk S ⟨y.val ++ [b], h⟩ = q := by
        by_cases h : y.val ++ [b] ∈ prefixes L
        · simp only [M, stepFn, Quotient.liftOn_mk, h, ↓reduceDIte, Option.some.injEq] at hy
          exact ⟨h, hy⟩
        · simp [M, stepFn, h] at hy
      rcases hx' with ⟨hx1, hx2⟩
      rcases hy' with ⟨hy1, hy2⟩
      have hlast : (x.val ++ [a]).getLast? = (y.val ++ [b]).getLast? :=
        (Quotient.exact (hx2.trans hy2.symm)).2
      simp only [List.getLast?_concat] at hlast
      exact Option.some.inj hlast
    have hNoIn : ∀ s, M.start = some s → ∀ p a, M.step p a ≠ some s := by
      intro s hs p a hpa
      have hsEq : s = Quotient.mk S ⟨[], hnil⟩ := Option.some.inj hs.symm
      subst hsEq
      refine Quotient.inductionOn p (fun x hx => ?_) hpa
      by_cases h : x.val ++ [a] ∈ prefixes L
      · simp only [M, stepFn, Quotient.liftOn_mk, h, ↓reduceDIte, Option.some.injEq] at hx
        have hlast := (Quotient.exact hx).2
        simp at hlast
      · simp [M, stepFn, h] at hx
    have hconv_any : ∀ p q : Q₀, p ≠ q →
        ∀ u ∈ M.reaching p, ∀ v ∈ M.reaching p, ∀ w ∈ M.reaching q,
        ¬ (colexLt le u w ∧ colexLt le w v) := by
      intro p q hpq u hu v hv w hw ⟨huw, hwv⟩
      rw [PDFA.mem_reaching, heval] at hu hv hw
      have hup : u ∈ prefixes L := by by_contra h; simp [h] at hu
      have hvp : v ∈ prefixes L := by by_contra h; simp [h] at hv
      have hwp : w ∈ prefixes L := by by_contra h; simp [h] at hw
      simp only [hup, ↓reduceDIte, Option.some.injEq] at hu
      simp only [hvp, ↓reduceDIte, Option.some.injEq] at hv
      simp only [hwp, ↓reduceDIte, Option.some.injEq] at hw
      have huv_rel := Quotient.exact (hu.trans hv.symm)
      have hcw : convEquiv le L ⟨u, hup⟩ ⟨w, hwp⟩ := by
        intro z hz hbet
        apply huv_rel.1 z hz
        rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, colexLe_trans le h2 (Or.inr hwv)⟩
        · exact Or.inl ⟨colexLe_trans le (Or.inr huw) h1,
            colexLe_trans le h2 (Or.inr (colexLt_trans le huw hwv))⟩
      have hlast_uw : u.getLast? = w.getLast? :=
        getLast?_eq_of_colex_between le huv_rel.2 huw hwv
      have hrel_uw : S.r ⟨u, hup⟩ ⟨w, hwp⟩ := ⟨hcw, hlast_uw⟩
      exact hpq (hu.symm.trans ((Quotient.sound hrel_uw).trans hw))
    have htot : ∀ p q : Q₀, M.wheelerPartialLe le p q ∨ M.wheelerPartialLe le q p := by
      intro p q
      rw [PDFA.wheelerPartialLe_iff, PDFA.wheelerPartialLe_iff]
      by_cases hpq : p = q
      · exact Or.inl (Or.inl hpq)
      · obtain ⟨x₀, hx₀⟩ := hT.reachable p
        obtain ⟨y₀, hy₀⟩ := hT.reachable q
        rcases colexLt_trichotomous le x₀ y₀ with hlt | hEq | hgt
        · left; right
          intro x hx y hy
          rcases colexLt_trichotomous le x y with hxy | rfl | hyx
          · exact hxy
          · exact absurd
              (Option.some.inj ((M.mem_reaching.mp hx).symm.trans (M.mem_reaching.mp hy))) hpq
          · rcases colexLt_trichotomous le x₀ y with h1 | rfl | h1
            · exact absurd ⟨h1, hyx⟩ (hconv_any p q hpq x₀ hx₀ x hx y hy)
            · exact absurd
                (Option.some.inj ((M.mem_reaching.mp hx₀).symm.trans (M.mem_reaching.mp hy))) hpq
            · exact absurd ⟨h1, hlt⟩ (hconv_any q p (Ne.symm hpq) y hy y₀ hy₀ x₀ hx₀)
        · exact absurd
            (Option.some.inj ((M.mem_reaching.mp hx₀).symm.trans (hEq ▸ M.mem_reaching.mp hy₀))) hpq
        · right; right
          intro y hy x hx
          rcases colexLt_trichotomous le y x with hyx | rfl | hxy
          · exact hyx
          · exact absurd
              (Option.some.inj ((M.mem_reaching.mp hx).symm.trans (M.mem_reaching.mp hy))) hpq
          · rcases colexLt_trichotomous le y₀ x with h1 | rfl | h1
            · exact absurd ⟨h1, hxy⟩ (hconv_any q p (Ne.symm hpq) y₀ hy₀ y hy x hx)
            · exact absurd
                (Option.some.inj ((M.mem_reaching.mp hx).symm.trans (M.mem_reaching.mp hy₀))) hpq
            · exact absurd ⟨h1, hgt⟩ (hconv_any p q hpq x hx x₀ hx₀ y₀ hy₀)
    have hW : M.IsWheelerDFA le :=
      (PDFA.isWheelerDFA_iff_wheelerPartialLe_total M le hT hIC hNoIn).mpr htot
    let e := Fintype.equivFin Q₀
    let M' := M.reindex e
    have hW' : M'.IsWheelerDFA le := by
      rw [PDFA.isWheelerDFA_iff] at hW ⊢
      rcases hW with ⟨ord, hord⟩
      let ord' : LinearOrder (Fin (Fintype.card Q₀)) :=
        LinearOrder.lift' e.symm e.symm.injective
      refine ⟨ord', ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
      · intro q'
        obtain ⟨w, hw⟩ := hord.isTrimmed.reachable (e.symm q')
        rw [PDFA.mem_reaching] at hw
        refine ⟨w, ?_⟩
        rw [PDFA.mem_reaching, PDFA.eval_reindex, hw]
        simp
      · intro q'
        obtain ⟨w, hw⟩ := hord.isTrimmed.coreachable (e.symm q')
        refine ⟨w, ?_⟩
        rw [PDFA.mem_acceptsFrom] at hw ⊢
        rcases hw with ⟨r, hr, haccr⟩
        refine ⟨e r, ?_, ⟨r, haccr, rfl⟩⟩
        have := M.evalFrom_reindex e (e.symm q') w
        simpa [M', hr] using this
      · intro s' hs' p' a hpa
        simp only [M', PDFA.reindex_start, PDFA.reindex_step, Option.map_eq_some_iff] at hs' hpa
        rcases hs' with ⟨s, hs, rfl⟩
        rcases hpa with ⟨r, hr, hrEq⟩
        exact hord.start_no_incoming s hs (e.symm p') a ((e.injective hrEq) ▸ hr)
      · intro s' hs' q'
        simp only [M', PDFA.reindex_start, Option.map_eq_some_iff] at hs'
        rcases hs' with ⟨s, hs, rfl⟩
        change ord.le (e.symm (e s)) (e.symm q')
        rw [Equiv.symm_apply_apply]
        exact hord.start_min s hs (e.symm q')
      · intro p q p' q' a b hpa hqb hab
        simp only [M', PDFA.reindex_step, Option.map_eq_some_iff] at hpa hqb
        rcases hpa with ⟨r₁, hr₁, rfl⟩
        rcases hqb with ⟨r₂, hr₂, rfl⟩
        change ord.lt (e.symm (e r₁)) (e.symm (e r₂))
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hord.w1 (e.symm p) (e.symm q) r₁ r₂ a b hr₁ hr₂ hab
      · intro p q p' q' a hpa hqb hpq hp'q'
        simp only [M', PDFA.reindex_step, Option.map_eq_some_iff] at hpa hqb
        rcases hpa with ⟨r₁, hr₁, rfl⟩
        rcases hqb with ⟨r₂, hr₂, rfl⟩
        change ord.lt (e.symm (e r₁)) (e.symm (e r₂))
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hord.w2 (e.symm p) (e.symm q) r₁ r₂ a hr₁ hr₂ hpq
          (fun h => hp'q' (congrArg e h))
    rw [isWheelerLanguage_iff]
    exact ⟨Fin (Fintype.card Q₀), inferInstance, M', hW', (M.accepts_reindex e).trans hacc⟩
  · have hL0 : L = 0 := by
      ext w
      exact ⟨fun hw => absurd ⟨w, hw⟩ hL, False.elim⟩
    rw [hL0]
    exact isWheelerLanguage_empty le

/-! ### Word powers and co-lexicographical suffix inequalities -/

/-- Repeat a word `γ` `k` times (`γ^k`). -/
@[expose]
def wordPow {α : Type u} (γ : List α) : ℕ → List α
  | 0 => []
  | k + 1 => γ ++ wordPow γ k

@[simp]
theorem wordPow_zero {α : Type u} (γ : List α) : wordPow γ 0 = [] := rfl

@[simp]
theorem wordPow_succ {α : Type u} (γ : List α) (k : ℕ) :
    wordPow γ (k + 1) = γ ++ wordPow γ k := rfl

theorem wordPow_length {α : Type u} (γ : List α) (k : ℕ) :
    (wordPow γ k).length = k * γ.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem wordPow_ne_nil {α : Type u} {γ : List α} (hγ : γ ≠ []) {k : ℕ} (hk : 0 < k) :
    wordPow γ k ≠ [] := by
  cases k with
  | zero => omega
  | succ k => simp [hγ]

theorem wordPow_succ_right {α : Type u} (γ : List α) (k : ℕ) :
    wordPow γ (k + 1) = wordPow γ k ++ γ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc wordPow γ (k + 1 + 1)
        = γ ++ wordPow γ (k + 1) := rfl
      _ = γ ++ (wordPow γ k ++ γ) := by rw [ih]
      _ = (γ ++ wordPow γ k) ++ γ := (List.append_assoc _ _ _).symm
      _ = wordPow γ (k + 1) ++ γ := rfl

theorem wordPow_add {α : Type u} (γ : List α) (m n : ℕ) :
    wordPow γ (m + n) = wordPow γ m ++ wordPow γ n := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih, List.append_assoc]

theorem wordPow_mul {α : Type u} (γ : List α) (m n : ℕ) :
    wordPow (wordPow γ m) n = wordPow γ (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [wordPow_succ, ih, ← wordPow_add, Nat.mul_succ, Nat.add_comm]

theorem wordPow_suffix_of_le {α : Type u} (γ : List α) {m n : ℕ} (h : m ≤ n) :
    wordPow γ m <:+ wordPow γ n := by
  refine ⟨wordPow γ (n - m), ?_⟩
  rw [← wordPow_add, Nat.sub_add_cancel h]

theorem PDFA.evalFrom_wordPow {α : Type u} {Q : Type v} (M : PDFA α Q) {p : Q} {γ : List α}
    (h : M.evalFrom p γ = some p) (k : ℕ) : M.evalFrom p (wordPow γ k) = some p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wordPow_succ, M.evalFrom_append_eq_some]
    exact ⟨p, h, ih⟩

/-- Key colex inequality: if `u ≺ γ`, then `u ≺ v ++ γ`. -/
theorem colexLt_append_of_lt {α : Type u} (le : LinearOrder α) {u v γ : List α}
    (hlt : colexLt le u γ) : colexLt le u (v ++ γ) := by
  rcases (colexLt_iff_suffix_or_diff le u γ).mp hlt with ⟨hs, hne⟩ | ⟨x', y', z, a, b, hu, hγ, hab⟩
  · apply colexLt_of_suffix_of_ne le (hs.trans (List.suffix_append v γ))
    intro hEq
    have hle : u.length ≤ γ.length := hs.length_le
    have hlt_len : u.length < γ.length := by
      rcases eq_or_lt_of_le hle with hlen | hlt
      · exact absurd (hs.eq_of_length hlen) hne
      · exact hlt
    have hge : γ.length ≤ (v ++ γ).length := by simp
    rw [← hEq] at hge
    omega
  · rw [colexLt_iff_suffix_or_diff]
    right
    refine ⟨x', v ++ y', z, a, b, hu, ?_, hab⟩
    rw [hγ, List.append_assoc]

/-- Dual colex inequality: if `γ ≺ u` and `γ` is not a suffix of `u`, then `v ++ γ ≺ u`. -/
theorem colexLt_of_append_of_gt_not_suffix {α : Type u} (le : LinearOrder α) {u v γ : List α}
    (hgt : colexLt le γ u) (hns : ¬ γ <:+ u) : colexLt le (v ++ γ) u := by
  rcases (colexLt_iff_suffix_or_diff le γ u).mp hgt with ⟨hs, _⟩ | ⟨x', y', z, a, b, hγ, hu, hab⟩
  · exact absurd hs hns
  · rw [colexLt_iff_suffix_or_diff]
    right
    refine ⟨v ++ x', y', z, a, b, ?_, hu, hab⟩
    rw [hγ, List.append_assoc]

/-! ### Figure 1 (`fig:example WDFA`, `main.tex:192-218`): WDFA for `L_d = a c* ∪ d c+ f` -/

/-- Alphabet `{a, c, d, f}` for Figure 1 (`main.tex:192-218`). -/
inductive Fig1Alpha : Type
  | a | c | d | f
  deriving DecidableEq

/-- Encoding of `Fig1Alpha` into `Fin 4` matching `a < c < d < f`. -/
@[expose]
def fig1AlphaToFin : Fig1Alpha ≃ Fin 4 where
  toFun
    | .a => 0
    | .c => 1
    | .d => 2
    | .f => 3
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .c
    | ⟨2, _⟩ => .d
    | ⟨3, _⟩ => .f
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Fig1Alpha := Fintype.ofEquiv (Fin 4) fig1AlphaToFin.symm

/-- The 6-state WDFA of Figure 1 (`main.tex:192-218`) with states
`0 = s, 1 = q₁, 2 = q₂, 3 = q₃, 4 = q₄, 5 = q₅`. -/
@[expose]
def fig1WDFA : PDFA Fig1Alpha (Fin 6) where
  start := some 0
  step q x :=
    match q.val, x with
    | 0, .a => some 1
    | 1, .c => some 2
    | 2, .c => some 2
    | 0, .d => some 4
    | 4, .c => some 3
    | 3, .c => some 3
    | 3, .f => some 5
    | _, _ => none
  accept := {1, 2, 5}

/-- Standard alphabet order `a < c < d < f` for Figure 1. -/
@[instance_reducible]
def fig1AlphaOrder : LinearOrder Fig1Alpha :=
  LinearOrder.lift' fig1AlphaToFin fig1AlphaToFin.injective

private theorem fig1WDFA_step_eq_some {p p' : Fin 6} {x : Fig1Alpha}
    (h : fig1WDFA.step p x = some p') :
    (p = 0 ∧ x = .a ∧ p' = 1) ∨
    (p = 1 ∧ x = .c ∧ p' = 2) ∨
    (p = 2 ∧ x = .c ∧ p' = 2) ∨
    (p = 0 ∧ x = .d ∧ p' = 4) ∨
    (p = 4 ∧ x = .c ∧ p' = 3) ∨
    (p = 3 ∧ x = .c ∧ p' = 3) ∨
    (p = 3 ∧ x = .f ∧ p' = 5) := by
  revert p p' x
  decide

/-- Figure 1 (`fig:example WDFA`, `main.tex:192-218`): `fig1WDFA` is a Wheeler DFA with respect
to `a < c < d < f`, with Wheeler state order `s < q₁ < q₂ < q₃ < q₄ < q₅`. -/
theorem fig1WDFA_isWheelerOrder : fig1WDFA.IsWheelerOrder fig1AlphaOrder inferInstance := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro q
    fin_cases q
    · exact ⟨[], (fig1WDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.a], (fig1WDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.a, .c], (fig1WDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.d, .c], (fig1WDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.d], (fig1WDFA.mem_reaching).mpr rfl⟩
    · exact ⟨[.d, .c, .f], (fig1WDFA.mem_reaching).mpr rfl⟩
  · intro q
    fin_cases q
    · exact ⟨[.a], (fig1WDFA.mem_acceptsFrom).mpr ⟨1, rfl, by simp [fig1WDFA]⟩⟩
    · exact ⟨[], (fig1WDFA.mem_acceptsFrom).mpr ⟨1, rfl, by simp [fig1WDFA]⟩⟩
    · exact ⟨[], (fig1WDFA.mem_acceptsFrom).mpr ⟨2, rfl, by simp [fig1WDFA]⟩⟩
    · exact ⟨[.f], (fig1WDFA.mem_acceptsFrom).mpr ⟨5, rfl, by simp [fig1WDFA]⟩⟩
    · exact ⟨[.c, .f], (fig1WDFA.mem_acceptsFrom).mpr ⟨5, rfl, by simp [fig1WDFA]⟩⟩
    · exact ⟨[], (fig1WDFA.mem_acceptsFrom).mpr ⟨5, rfl, by simp [fig1WDFA]⟩⟩
  · intro s hs p x
    have hs0 : s = 0 := Option.some.inj hs.symm
    subst hs0
    fin_cases p <;> cases x <;> decide
  · intro s hs q
    have hs0 : s = 0 := Option.some.inj hs.symm
    subst hs0
    exact Fin.zero_le q
  · intro p q p' q' x y hp hq hxy
    have hp' := fig1WDFA_step_eq_some hp
    have hq' := fig1WDFA_step_eq_some hq
    rcases hp' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hq' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first | exact absurd hxy (by decide) | decide
  · intro p q p' q' x hp hq hpq hp'q'
    have hp' := fig1WDFA_step_eq_some hp
    have hq' := fig1WDFA_step_eq_some hq
    rcases hp' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hq' with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ |
      ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ <;>
    first | cases hx; exact absurd rfl hp'q' | cases hx; exact absurd hpq (by decide) |
      cases hx; decide | exact absurd hx (by decide)

/-- Uniqueness of the Wheeler order on Figure 1 (`main.tex:216`): any Wheeler state order on
`fig1WDFA` coincides with `s < q₁ < q₂ < q₃ < q₄ < q₅`. -/
theorem fig1WDFA_wheelerOrder_unique (ord : LinearOrder (Fin 6))
    (h : fig1WDFA.IsWheelerOrder fig1AlphaOrder ord) (p q : Fin 6) :
    ord.le p q ↔ p ≤ q :=
  h.unique fig1WDFA_isWheelerOrder p q

end Papers.arxiv_2504_19537
