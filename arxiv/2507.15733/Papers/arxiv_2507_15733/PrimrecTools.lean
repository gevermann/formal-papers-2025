module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List

/-!
# Primitive Recursion Combinators for Effective Automata Constructions

This helper module provides elementary `Primrec` closure lemmas for `Nat.pow` and `List`
operations (`filter`, `contains`, `isEmpty`, `getD`, `set`, `eraseIdx`, `find?`, and `zipIdx`),
enabling concise primitive-recursiveness proofs for all computable `FinNFA` constructions in
`Papers.arxiv_2507_15733`.
-/

public section

namespace Papers.arxiv_2507_15733

section PrimrecCombinators

variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

/-- Exponentiation `(a, b) ↦ a ^ b` is primitive recursive. -/
theorem primrec₂_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

/-- Parameterized `if c a = true then f a else g a` is primitive recursive. -/
theorem primrec_ite_bool {c : α → Bool} {f g : α → σ}
    (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if c a = true then f a else g a :=
  (Primrec.cond hc hf hg).of_eq fun a => by cases c a <;> rfl

/-- `List.isEmpty` is primitive recursive. -/
theorem primrec_list_isEmpty : Primrec (List.isEmpty : List β → Bool) :=
  (Primrec.list_casesOn Primrec.id (Primrec.const true) (Primrec₂.const false)).of_eq fun l => by
    cases l <;> rfl

/-- Parameterized `List.filter` with a 2-argument predicate is primitive recursive. -/
theorem primrec_list_filter {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have hfm : Primrec fun a => (f a).filterMap (fun b => if p a b = true then some b else none) :=
    Primrec.listFilterMap hf
      (primrec_ite_bool hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  refine hfm.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases p a x <;> simp [ih]

/-- `List.contains` is primitive recursive when `β` has `[DecidableEq β]`. -/
theorem primrec₂_list_contains [DecidableEq β] :
    Primrec₂ (fun (l : List β) (x : β) => l.contains x) := by
  have hany : Primrec fun p : List β × β => p.1.any (fun y => p.2 == y) :=
    Primrec.list_any Primrec.fst
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  refine hany.of_eq fun ⟨l, x⟩ => ?_
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.any_cons, List.contains_cons]
    rw [ih]

/-- Parameterized `List.getD` (with dynamic fallback `d a`) is primitive recursive. -/
theorem primrec_list_getD {f : α → List β} {i : α → ℕ} {d : α → β}
    (hf : Primrec f) (hi : Primrec i) (hd : Primrec d) :
    Primrec fun a => (f a).getD (i a) (d a) :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp hf hi) hd).of_eq fun a => by
    simp [List.getD_eq_getElem?_getD]

/-- Parameterized `List.find?` is primitive recursive. -/
theorem primrec_list_find? {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).find? (p a) := by
  have hfr : Primrec fun a => (f a).foldr
      (fun b acc => if p a b = true then some b else acc) (none : Option β) :=
    Primrec.list_foldr hf (Primrec.const none)
      (primrec_ite_bool
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine hfr.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.find?_cons]
    cases p a x <;> simp [ih]

/-- `List.set` is primitive recursive. -/
theorem primrec_list_set {f : α → List β} {i : α → ℕ} {x : α → β}
    (hf : Primrec f) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => (f a).set (i a) (x a) := by
  have hlt : PrimrecPred fun a => i a < (f a).length :=
    Primrec.nat_lt.comp hi (Primrec.list_length.comp hf)
  have hbody : Primrec fun a =>
      (f a).take (i a) ++ (x a :: (f a).drop (i a + 1)) :=
    Primrec.list_append.comp
      (Primrec.list_take.comp hi hf)
      (Primrec.list_cons.comp hx
        (Primrec.list_drop.comp (Primrec.succ.comp hi) hf))
  refine (Primrec.ite hlt hbody hf).of_eq fun a => ?_
  exact (List.set_eq_take_append_cons_drop (l := f a) (i := i a) (a := x a)).symm

/-- `List.eraseIdx` is primitive recursive. -/
theorem primrec_list_eraseIdx {f : α → List β} {i : α → ℕ}
    (hf : Primrec f) (hi : Primrec i) :
    Primrec fun a => (f a).eraseIdx (i a) := by
  have hbody : Primrec fun a => (f a).take (i a) ++ (f a).drop (i a + 1) :=
    Primrec.list_append.comp
      (Primrec.list_take.comp hi hf)
      (Primrec.list_drop.comp (Primrec.succ.comp hi) hf)
  refine hbody.of_eq fun a => ?_
  exact (List.eraseIdx_eq_take_drop_succ (l := f a) (i := i a)).symm

/-- Parameterized `List.zipIdx` (with default starting index `0`) is primitive recursive. -/
theorem primrec_list_zipIdx {f : α → List β} (hf : Primrec f) :
    Primrec fun a => (f a).zipIdx := by
  have h : Primrec fun a =>
      (List.range (f a).length).filterMap fun i => ((f a)[i]?).map fun x => (x, i) :=
    Primrec.listFilterMap (Primrec.list_range.comp (Primrec.list_length.comp hf))
      (Primrec.option_map
        (Primrec.list_getElem?.comp (hf.comp Primrec.fst) Primrec.snd)
        (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
  refine h.of_eq fun a => ?_
  have hmap : ((List.range (f a).length).filterMap
      fun i => ((f a)[i]?).map fun x => (x, i)) =
      (List.range (f a).length).attach.map fun ⟨i, hi⟩ =>
        ((f a)[i]'(List.mem_range.mp hi), i) := by
    have hgen : ∀ l : List ℕ, (hl : ∀ i ∈ l, i < (f a).length) →
        l.filterMap (fun i => ((f a)[i]?).map fun x => (x, i)) =
          l.attach.map fun ⟨i, hi⟩ => ((f a)[i]'(hl i hi), i) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx : x < (f a).length := hl x List.mem_cons_self
        simp only [List.filterMap_cons, List.getElem?_eq_getElem hx, Option.map_some,
          List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        congr 1
        exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
    exact hgen (List.range (f a).length) (fun i hi => List.mem_range.mp hi)
  rw [hmap]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < (f a).length
  · rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by simp [hk])]
    simp [List.getElem_zipIdx]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end PrimrecCombinators

end Papers.arxiv_2507_15733
