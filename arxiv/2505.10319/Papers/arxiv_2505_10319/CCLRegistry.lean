module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, Markus Frohme, "Deconstructing
   Subset Construction -- Reducing While Determinizing", arXiv:2505.10319,
   https://arxiv.org/abs/2505.10319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10319.ConvexityLattice
public import Papers.arxiv_2505_10319.OTF

import Mathlib.Tactic.Push

/-!
# CCL Equivalence Registry and Simulation Normalization

This module formalizes Section 4.1 and the simulation-normalization foundations of Section 4.2 of
Nicol and Frohme, *"Deconstructing Subset Construction -- Reducing While Determinizing"*
(`arXiv:2505.10319`, `main.tex:395-467, 492-493`):

- **Section 4.1 (`CCL`)**: the Convexity Closure Lattice registry (`cclRegistry`), maintaining a
  singleton map checked first in amortized `O(1)` time together with a list of multi-element
  `ConvexLattice` entries merged via `ConvexLattice.merge` on `UNIFY`, its full
  `RegistryBindingPreserving` soundness proof (`cclRegistrySpec`), OTF-CCL correctness and
  canonization corollaries, and the worst-case lookup comparison bound (`cclLookupComparisons_le`,
  `main.tex:451`).
- **Section 4.2 (`Simulation Pruning & Saturation`)**: simulation partial orders
  (`IsSimPartialOrder`, connected to `quotientNA A (simEquivSetoid A)` via
  `isSimPartialOrder_simQuotient`, `main.tex:492-493`), metastate pruning `simPrune` and
  saturation `simSaturate`, language invariance (`metastateLang_simPrune`,
  `metastateLang_simSaturate`, `metastateLang_eq_of_between_prune_saturate`), and idempotence laws.

## Main definitions

- `Papers.arxiv_2505_10319.CCLState`, `Papers.arxiv_2505_10319.cclRegistry`
- `Papers.arxiv_2505_10319.cclLookupComparisons`
- `Papers.arxiv_2505_10319.IsSimPartialOrder`, `Papers.arxiv_2505_10319.simPrune`,
  `Papers.arxiv_2505_10319.simSaturate`

## Main results

- `Papers.arxiv_2505_10319.cclRegistrySpec`,
  `Papers.arxiv_2505_10319.otf_ccl_terminates_and_correct`,
  `Papers.arxiv_2505_10319.otf_ccl_canonize_isMinimal`
- `Papers.arxiv_2505_10319.cclLookupComparisons_le`
- `Papers.arxiv_2505_10319.isSimPartialOrder_simQuotient`,
  `Papers.arxiv_2505_10319.metastateLang_simPrune`,
  `Papers.arxiv_2505_10319.metastateLang_simSaturate`,
  `Papers.arxiv_2505_10319.metastateLang_eq_of_between_prune_saturate`
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib Cslib.Automata Cslib.Automata.Acceptor

section ListHelpers

private lemma find?_pred_of_eq_some {γ : Type*} {P : γ → Bool} {l : List γ} {x : γ}
    (h : l.find? P = some x) : P x = true :=
  List.find?_some h

private lemma mem_of_lookup_eq_some' {β γ : Type*} [DecidableEq β]
    {l : List (β × γ)} {k : β} {v : γ} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.lookup_cons] at h
    cases hk : (k == a) with
    | true =>
      rw [hk] at h
      simp only [Option.some.injEq] at h
      have hkeq : k = a := beq_iff_eq.mp hk
      subst hkeq h
      exact List.mem_cons_self ..
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem (a, b) (ih h)

private lemma lookup_eq_some_of_nodup_fst {β γ : Type*} [DecidableEq β]
    {l : List (β × γ)} (hnd : (l.map Prod.fst).Nodup) {k : β} {v : γ} (hmem : (k, v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup_cons]
    rcases List.mem_cons.mp hmem with hEq | hrest
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true]
    · have hne : k ≠ a := by
        intro hEq
        subst hEq
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), hrest, rfl⟩)
      have hbeq : (k == a) = false := beq_false_of_ne hne
      rw [hbeq]
      exact ih hnd.2 hrest

private lemma find_snd_eq_some_of_nodup_snd {β : Type*}
    {l : List (β × ℕ)} (hnd : (l.map Prod.snd).Nodup) {a : β} {q : ℕ} (hmem : (a, q) ∈ l) :
    l.find? (fun p ↦ p.2 == q) = some (a, q) := by
  induction l with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hmem with hEq | hrest
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true]
    · have hne : y ≠ q := by
        intro hEq
        subst hEq
        exact hnd.1 (List.mem_map.mpr ⟨(a, y), hrest, rfl⟩)
      have hbeq : (y == q) = false := beq_false_of_ne hne
      rw [hbeq]
      exact ih hnd.2 hrest

private lemma lookup_filter_snd_preserve {β : Type*} [DecidableEq β]
    {l : List (β × ℕ)} {P : ℕ → Bool} {k : β} {q : ℕ}
    (h : l.lookup k = some q) (hP : P q = true) :
    (l.filter (fun p ↦ P p.2)).lookup k = some q := by
  induction l with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.lookup_cons] at h
    cases hk : (k == a) with
    | true =>
      rw [hk] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.filter_cons, hP, ↓reduceIte, List.lookup_cons, hk]
    | false =>
      rw [hk] at h
      simp only [List.filter_cons]
      split_ifs
      · simp only [List.lookup_cons, hk]
        exact ih h
      · exact ih h

private lemma lookup_filter_none {β γ : Type*} [DecidableEq β]
    {l : List (β × γ)} {P : β × γ → Bool} {k : β} (h : l.lookup k = none) :
    (l.filter P).lookup k = none := by
  rw [List.lookup_eq_none_iff] at h ⊢
  intro p hp
  exact h p (List.mem_filter.mp hp).1

private lemma find_filter_preserve {γ : Type*} {l : List γ} {P Q : γ → Bool} {x : γ}
    (hfind : l.find? Q = some x) (hP : P x = true) :
    (l.filter P).find? Q = some x := by
  induction l with
  | nil => cases hfind
  | cons a rest ih =>
    simp only [List.find?_cons] at hfind
    cases hQa : Q a with
    | true =>
      rw [hQa] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      simp only [List.filter_cons, hP, ↓reduceIte, List.find?_cons, hQa]
    | false =>
      rw [hQa] at hfind
      simp only [List.filter_cons]
      split_ifs
      · simp only [List.find?_cons, hQa]
        exact ih hfind
      · exact ih hfind

private lemma find_append_of_some {γ : Type*} {l₁ l₂ : List γ} {Q : γ → Bool} {x : γ}
    (h : l₁.find? Q = some x) : (l₁ ++ l₂).find? Q = some x := by
  rw [List.find?_append, h]
  rfl

private lemma find_append_isSome_of_mem {γ : Type*} {l₁ l₂ : List γ} {Q : γ → Bool} {x : γ}
    (hx : x ∈ l₂) (hQ : Q x = true) : ((l₁ ++ l₂).find? Q).isSome = true := by
  rw [List.find?_isSome]
  exact ⟨x, List.mem_append_right l₁ hx, hQ⟩

private lemma nodup_map_filter {γ δ : Type*} {l : List γ} {f : γ → δ} {P : γ → Bool}
    (hnd : (l.map f).Nodup) : ((l.filter P).map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split_ifs
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      exact hnd.1 (List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, hfb⟩)
    · exact ih hnd.2

private lemma lookup_cons_self' {β γ : Type*} [DecidableEq β] (l : List (β × γ))
    (k : β) (v : γ) : ((k, v) :: l).lookup k = some v := by
  simp only [List.lookup_cons, beq_self_eq_true]

private lemma lookup_cons_ne' {β γ : Type*} [DecidableEq β] (l : List (β × γ))
    {k k' : β} (v : γ) (hne : k' ≠ k) : ((k, v) :: l).lookup k' = l.lookup k' := by
  have hbeq : (k' == k) = false := beq_false_of_ne hne
  simp only [List.lookup_cons, hbeq]

end ListHelpers

section CCLRegistry

/-- Internal state of the Convexity Closure Lattice (CCL) equivalence registry (`main.tex:419-445`):
a singleton table checked first, together with a list of merged multi-element convexity lattices. -/
@[ext]
structure CCLState (S : Type*) [DecidableEq S] where
  /-- Singleton metastate map `Q ↦ q` (`main.tex:423, 437`). -/
  singletons : List (Finset S × ℕ)
  /-- List of multi-element convexity lattices `(q, L)` (`main.tex:426-443`). -/
  lattices : List (ℕ × ConvexLattice S)

/-- Scan a list of convexity lattices for the first entry covering `Q` (`main.tex:439-445`). -/
@[expose]
def cclLookupLattice {S : Type*} [DecidableEq S]
    (lats : List (ℕ × ConvexLattice S)) (Q : Finset S) : Option ℕ :=
  (lats.find? (fun p ↦ decide (p.2.covers Q))).map Prod.fst

/-- `GET(Q)` for CCL (`main.tex:436-445`): checks `singletons` first, then scans `lattices`. -/
@[expose]
def cclGet {S : Type*} [DecidableEq S] (st : CCLState S) (Q : Finset S) : Option ℕ :=
  match st.singletons.lookup Q with
  | some q => some q
  | none => cclLookupLattice st.lattices Q

/-- `PUT(Q, q)` for CCL (`main.tex:422-424`): records a singleton entry `(Q, q)`. -/
@[expose]
def cclPut {S : Type*} [DecidableEq S] (st : CCLState S) (Q : Finset S) (q : ℕ) : CCLState S :=
  { st with singletons := (Q, q) :: st.singletons }

/-- Retrieve the current `ConvexLattice` associated with state `q` in a `CCLState`. -/
@[expose]
def cclLatticeOf {S : Type*} [DecidableEq S] (st : CCLState S) (q : ℕ) : Option (ConvexLattice S) :=
  match st.lattices.lookup q with
  | some L => some L
  | none => (st.singletons.find? (fun p ↦ p.2 == q)).map (fun p ↦ ConvexLattice.singleton p.1)

/-- `UNIFY(s', t')` for CCL (`main.tex:426-435`): extracts the lattices (or singleton lattices) of
`s'` and `t'`, removes both from `singletons` and `lattices`, and appends the merged lattice for
`s'` at the end of `lattices`. -/
@[expose]
def cclUnify {S : Type*} [DecidableEq S] (st : CCLState S) (s' t' : ℕ) : CCLState S :=
  let sing' := st.singletons.filter (fun p ↦ decide (p.2 ≠ s' ∧ p.2 ≠ t'))
  let lats' := st.lattices.filter (fun p ↦ decide (p.1 ≠ s' ∧ p.1 ≠ t'))
  match cclLatticeOf st s', cclLatticeOf st t' with
  | some L₁, some L₂ => { singletons := sing', lattices := lats' ++ [(s', L₁.merge L₂)] }
  | some L₁, none => { singletons := sing', lattices := lats' ++ [(s', L₁)] }
  | none, some L₂ => { singletons := sing', lattices := lats' ++ [(s', L₂)] }
  | none, none => { singletons := sing', lattices := lats' }

/-- The CCL equivalence registry (`main.tex:399-445`). -/
@[expose]
def cclRegistry (S : Type*) [DecidableEq S] : EquivalenceRegistry S where
  State := CCLState S
  init := { singletons := [], lattices := [] }
  get := cclGet
  put := cclPut
  unify := cclUnify

variable {S α : Type*} [DecidableEq S]

/-- Scanning an empty lattice list returns `none`. -/
theorem cclLookupLattice_nil (Q : Finset S) :
    cclLookupLattice ([] : List (ℕ × ConvexLattice S)) Q = none := rfl

/-- If the head lattice covers `Q`, `cclLookupLattice` immediately returns its identifier. -/
theorem cclLookupLattice_cons_of_covers {q : ℕ} {L : ConvexLattice S}
    {lats : List (ℕ × ConvexLattice S)} {Q : Finset S} (h : L.covers Q) :
    cclLookupLattice ((q, L) :: lats) Q = some q := by
  simp only [cclLookupLattice, List.find?_cons, decide_eq_true h, Option.map_some]

/-- Characterization of a successful `cclLookupLattice` query. -/
theorem cclLookupLattice_eq_some_iff {lats : List (ℕ × ConvexLattice S)} {Q : Finset S} {q : ℕ} :
    cclLookupLattice lats Q = some q ↔
      ∃ L, lats.find? (fun p ↦ decide (p.2.covers Q)) = some (q, L) := by
  unfold cclLookupLattice
  cases hfind : lats.find? (fun p ↦ decide (p.2.covers Q)) with
  | none => simp
  | some p =>
    rcases p with ⟨q', L⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨L, h, rfl⟩, fun ⟨_, hq, _⟩ ↦ hq⟩

/-- If `cclLookupLattice l₁ Q = some q`, appending `l₂` preserves `some q`. -/
theorem cclLookupLattice_append_of_some {l₁ l₂ : List (ℕ × ConvexLattice S)}
    {Q : Finset S} {q : ℕ} (h : cclLookupLattice l₁ Q = some q) :
    cclLookupLattice (l₁ ++ l₂) Q = some q := by
  obtain ⟨L, hfind⟩ := cclLookupLattice_eq_some_iff.mp h
  exact cclLookupLattice_eq_some_iff.mpr ⟨L, find_append_of_some hfind⟩

/-- If `cclLookupLattice l₁ Q = none`, appending `l₂` delegates to `l₂`. -/
theorem cclLookupLattice_append_of_none {l₁ l₂ : List (ℕ × ConvexLattice S)} {Q : Finset S}
    (h : cclLookupLattice l₁ Q = none) :
    cclLookupLattice (l₁ ++ l₂) Q = cclLookupLattice l₂ Q := by
  unfold cclLookupLattice at h ⊢
  cases hfind : l₁.find? (fun p ↦ decide (p.2.covers Q)) with
  | some _ => rw [hfind] at h; cases h
  | none => rw [List.find?_append, hfind]; rfl

/-- If `l₂` contains a lattice covering `Q`, then `cclLookupLattice (l₁ ++ l₂) Q` succeeds. -/
theorem cclLookupLattice_append_isSome_of_mem {l₁ l₂ : List (ℕ × ConvexLattice S)}
    {Q : Finset S} {q : ℕ} {L : ConvexLattice S}
    (hmem : (q, L) ∈ l₂) (hcov : L.covers Q) :
    (cclLookupLattice (l₁ ++ l₂) Q).isSome = true := by
  unfold cclLookupLattice
  rw [Option.isSome_map]
  exact find_append_isSome_of_mem hmem (decide_eq_true hcov)

/-- Filtering `lats` by a predicate satisfied by `q` preserves `cclLookupLattice lats Q = some q`.
-/
theorem cclLookupLattice_filter_preserve {lats : List (ℕ × ConvexLattice S)}
    {P : ℕ → Bool} {Q : Finset S} {q : ℕ}
    (h : cclLookupLattice lats Q = some q) (hP : P q = true) :
    cclLookupLattice (lats.filter (fun p ↦ P p.1)) Q = some q := by
  obtain ⟨L, hfind⟩ := cclLookupLattice_eq_some_iff.mp h
  exact cclLookupLattice_eq_some_iff.mpr
    ⟨L, find_filter_preserve (P := fun x : ℕ × ConvexLattice S ↦ P x.1) hfind hP⟩

/-- `cclGet` returns `some q` immediately on a singleton hit. -/
theorem cclGet_eq_of_lookup_some {st : CCLState S} {Q : Finset S} {q : ℕ}
    (h : st.singletons.lookup Q = some q) : cclGet st Q = some q := by
  simp only [cclGet, h]

/-- `cclGet` delegates to `cclLookupLattice` on a singleton miss. -/
theorem cclGet_eq_of_lookup_none {st : CCLState S} {Q : Finset S}
    (h : st.singletons.lookup Q = none) : cclGet st Q = cclLookupLattice st.lattices Q := by
  simp only [cclGet, h]

/-- `cclGet` on a freshly inserted singleton `(Q, q)` returns `some q`. -/
theorem cclGet_put_self (st : CCLState S) (Q : Finset S) (q : ℕ) :
    cclGet (cclPut st Q q) Q = some q := by
  simp only [cclGet, cclPut, lookup_cons_self']

/-- `cclGet` on `X ≠ Q` is unchanged by inserting singleton `(Q, q)`. -/
theorem cclGet_put_ne (st : CCLState S) {Q X : Finset S} (q : ℕ) (hne : X ≠ Q) :
    cclGet (cclPut st Q q) X = cclGet st X := by
  unfold cclGet cclPut
  dsimp only
  rw [lookup_cons_ne' st.singletons q hne]

/-- Querying an empty `CCLState` always returns `none`. -/
theorem cclGet_empty (Q : Finset S) :
    cclGet ({ singletons := [], lattices := [] } : CCLState S) Q = none := rfl

/-- Soundness invariant of `CCLState` with respect to an NFA `A`, active state set `active`, and
language assignment `lang`. -/
structure CCLInv (A : NA.FinAcc S α) (st : CCLState S) (active : Finset ℕ)
    (lang : ℕ → Language α) : Prop where
  /-- Every state identifier appears at most once across `singletons` and `lattices`. -/
  ids_nodup : (st.singletons.map Prod.snd ++ st.lattices.map Prod.fst).Nodup
  /-- Every singleton entry points to an active state with matching language. -/
  singletons_sound : ∀ p ∈ st.singletons, p.2 ∈ active ∧ metastateLang A (p.1 : Set S) = lang p.2
  /-- Every lattice entry points to an active state and is language-sound for `lang p.1`. -/
  lattices_sound : ∀ p ∈ st.lattices, p.1 ∈ active ∧ p.2.IsLangSound A (lang p.1)

/-- Any lattice returned by `cclLatticeOf` on a sound `CCLState` is language-sound. -/
theorem cclLatticeOf_sound {A : NA.FinAcc S α} {st : CCLState S} {active : Finset ℕ}
    {lang : ℕ → Language α} (hinv : CCLInv A st active lang) {q : ℕ} {L : ConvexLattice S}
    (h : cclLatticeOf st q = some L) : L.IsLangSound A (lang q) := by
  unfold cclLatticeOf at h
  cases hlat : st.lattices.lookup q with
  | some L₀ =>
    rw [hlat] at h
    simp only [Option.some.injEq] at h
    subst h
    exact (hinv.lattices_sound (q, L₀) (mem_of_lookup_eq_some' hlat)).2
  | none =>
    rw [hlat] at h
    cases hfind : st.singletons.find? (fun p ↦ p.2 == q) with
    | none => rw [hfind] at h; cases h
    | some p =>
      rw [hfind] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hmem : p ∈ st.singletons := List.mem_of_find?_eq_some hfind
      have hpred := find?_pred_of_eq_some hfind
      have hpq : p.2 = q := beq_iff_eq.mp hpred
      have hlang := (hinv.singletons_sound p hmem).2
      rw [hpq] at hlang
      refine ⟨fun m hm ↦ ?_, hlang⟩
      have hm' : m = p.1 := Finset.mem_singleton.mp hm
      exact hm' ▸ hlang

/-- If `cclGet st X = some q` under `CCLInv`, then `cclLatticeOf st q` returns a lattice covering
`X`. -/
theorem cclLatticeOf_covers_of_get {A : NA.FinAcc S α} {st : CCLState S} {active : Finset ℕ}
    {lang : ℕ → Language α} (hinv : CCLInv A st active lang) {X : Finset S} {q : ℕ}
    (hget : cclGet st X = some q) :
    ∃ L, cclLatticeOf st q = some L ∧ L.covers X := by
  have hnd_split := List.nodup_append.mp hinv.ids_nodup
  unfold cclGet at hget
  cases hsing : st.singletons.lookup X with
  | some q' =>
    rw [hsing] at hget
    simp only [Option.some.injEq] at hget
    rcases hget with rfl
    have hmem : (X, q') ∈ st.singletons := mem_of_lookup_eq_some' hsing
    have hnot_lat : q' ∉ st.lattices.map Prod.fst := fun hq ↦
      hnd_split.2.2 q' (List.mem_map.mpr ⟨(X, q'), hmem, rfl⟩) q' hq rfl
    have hlat_none : st.lattices.lookup q' = none := by
      cases hl : st.lattices.lookup q' with
      | none => rfl
      | some L =>
        exact (hnot_lat (List.mem_map.mpr ⟨(q', L), mem_of_lookup_eq_some' hl, rfl⟩)).elim
    have hfind : st.singletons.find? (fun p ↦ p.2 == q') = some (X, q') :=
      find_snd_eq_some_of_nodup_snd hnd_split.1 hmem
    refine ⟨ConvexLattice.singleton X, ?_, (ConvexLattice.covers_singleton_iff X X).mpr rfl⟩
    simp only [cclLatticeOf, hlat_none, hfind, Option.map_some]
  | none =>
    rw [hsing] at hget
    unfold cclLookupLattice at hget
    cases hfind : st.lattices.find? (fun p ↦ decide (p.2.covers X)) with
    | none => rw [hfind] at hget; cases hget
    | some p =>
      rw [hfind] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      rcases hget with rfl
      have hmem : p ∈ st.lattices := List.mem_of_find?_eq_some hfind
      have hpred := find?_pred_of_eq_some hfind
      have hcov : p.2.covers X := of_decide_eq_true hpred
      have hlat : st.lattices.lookup p.1 = some p.2 :=
        lookup_eq_some_of_nodup_fst hnd_split.2.1 hmem
      exact ⟨p.2, by simp only [cclLatticeOf, hlat], hcov⟩

private lemma cclGet_unify_of_ne {st : CCLState S} {s' t' q : ℕ} {X : Finset S}
    (hqs : q ≠ s') (hqt : q ≠ t') (hget : cclGet st X = some q) :
    cclGet (cclUnify st s' t') X = some q := by
  let P₁ : ℕ → Bool := fun v ↦ decide (v ≠ s' ∧ v ≠ t')
  have hPq : P₁ q = true := decide_eq_true ⟨hqs, hqt⟩
  have hunify_sing : (cclUnify st s' t').singletons =
      st.singletons.filter (fun p ↦ P₁ p.2) := by
    unfold cclUnify
    cases cclLatticeOf st s' <;> cases cclLatticeOf st t' <;> rfl
  have hunify_lat : ∃ extra, (cclUnify st s' t').lattices =
      st.lattices.filter (fun p ↦ P₁ p.1) ++ extra := by
    unfold cclUnify
    cases cclLatticeOf st s' <;> cases cclLatticeOf st t'
    · exact ⟨[], (List.append_nil _).symm⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  unfold cclGet at hget ⊢
  rw [hunify_sing]
  cases hsing : st.singletons.lookup X with
  | some q' =>
    rw [hsing] at hget
    simp only [Option.some.injEq] at hget
    rcases hget with rfl
    rw [lookup_filter_snd_preserve hsing hPq]
  | none =>
    rw [hsing] at hget
    rw [lookup_filter_none hsing]
    obtain ⟨extra, hlats⟩ := hunify_lat
    rw [hlats]
    unfold cclLookupLattice at hget ⊢
    cases hfind : st.lattices.find? (fun p ↦ decide (p.2.covers X)) with
    | none => rw [hfind] at hget; cases hget
    | some p =>
      rw [hfind] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      rcases hget with rfl
      have hpres := find_filter_preserve (P := fun x : ℕ × ConvexLattice S ↦ P₁ x.1) hfind hPq
      rw [find_append_of_some hpres]
      rfl

/-- `cclRegistry` satisfies full `RegistryBindingPreserving` for every NFA `A`
(`main.tex:419-445`). -/
def cclRegistrySpec (A : NA.FinAcc S α) :
    RegistryBindingPreserving A (cclRegistry S) where
  Inv (st : CCLState S) active lang := CCLInv A st active lang
  init_inv _ := ⟨List.nodup_nil, fun _ h ↦ (List.not_mem_nil h).elim,
    fun _ h ↦ (List.not_mem_nil h).elim⟩
  get_sound {st active lang M q} hinv hget := by
    change cclGet st M = some q at hget
    unfold cclGet at hget
    cases hsing : st.singletons.lookup M with
    | some q' =>
      rw [hsing] at hget
      simp only [Option.some.injEq] at hget
      rcases hget with rfl
      exact hinv.singletons_sound (M, q') (mem_of_lookup_eq_some' hsing)
    | none =>
      rw [hsing] at hget
      unfold cclLookupLattice at hget
      cases hfind : st.lattices.find? (fun p ↦ decide (p.2.covers M)) with
      | none => rw [hfind] at hget; cases hget
      | some p =>
        rw [hfind] at hget
        simp only [Option.map_some, Option.some.injEq] at hget
        rcases hget with rfl
        obtain ⟨hact, hsound⟩ := hinv.lattices_sound p (List.mem_of_find?_eq_some hfind)
        have hpred := find?_pred_of_eq_some hfind
        have hcov : p.2.covers M := of_decide_eq_true hpred
        exact ⟨hact, hsound.metastateLang_eq hcov⟩
  put_inv {st active lang M n'} hinv _ hfresh := by
    refine ⟨?_, ?_, ?_⟩
    · change (n' :: (st.singletons.map Prod.snd ++ st.lattices.map Prod.fst)).Nodup
      refine List.nodup_cons.mpr ⟨?_, hinv.ids_nodup⟩
      intro hmem
      rcases List.mem_append.mp hmem with hs | hl
      · rcases List.mem_map.mp hs with ⟨p, hp, hp2⟩
        exact hfresh (hp2 ▸ (hinv.singletons_sound p hp).1)
      · rcases List.mem_map.mp hl with ⟨p, hp, hp1⟩
        exact hfresh (hp1 ▸ (hinv.lattices_sound p hp).1)
    · intro p hp
      change p ∈ (M, n') :: st.singletons at hp
      rcases List.mem_cons.mp hp with rfl | hps
      · dsimp only
        exact ⟨Finset.mem_insert_self ..,
          (Function.update_self n' (metastateLang A (M : Set S)) lang).symm⟩
      · obtain ⟨hact, hlang⟩ := hinv.singletons_sound p hps
        have hne : p.2 ≠ n' := fun hEq ↦ hfresh (hEq ▸ hact)
        exact ⟨Finset.mem_insert_of_mem hact, hlang.trans (Function.update_of_ne hne _ _).symm⟩
    · intro p hp
      obtain ⟨hact, hsound⟩ := hinv.lattices_sound p hp
      have hne : p.1 ≠ n' := fun hEq ↦ hfresh (hEq ▸ hact)
      exact ⟨Finset.mem_insert_of_mem hact, by rwa [Function.update_of_ne hne]⟩
  put_get_self {st _ _ M n'} _ _ _ := by
    change cclGet (cclPut st M n') M = some n'
    simp only [cclGet, cclPut, lookup_cons_self']
  put_covers_mono {st _ _ M n' X} _ hnone _ hsome := by
    change cclGet st M = none at hnone
    change (cclGet st X).isSome = true at hsome
    have hne : X ≠ M := by
      intro hEq
      subst hEq
      rw [hnone] at hsome
      cases hsome
    change (cclGet (cclPut st M n') X).isSome = true
    unfold cclGet cclPut
    dsimp only
    rw [lookup_cons_ne' st.singletons n' hne]
    exact hsome
  unify_inv {st active lang s' t'} hinv hs _ hne hlang := by
    let P₁ : ℕ → Bool := fun v ↦ decide (v ≠ s' ∧ v ≠ t')
    let sing' := st.singletons.filter (fun p ↦ P₁ p.2)
    let lats' := st.lattices.filter (fun p ↦ P₁ p.1)
    have hnd_base : (sing'.map Prod.snd ++ lats'.map Prod.fst).Nodup := by
      have hsplit := List.nodup_append.mp hinv.ids_nodup
      refine List.nodup_append.mpr ⟨nodup_map_filter hsplit.1, nodup_map_filter hsplit.2.1, ?_⟩
      intro a ha b hb
      rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      exact hsplit.2.2 p.2 (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)
        q.1 (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩)
    have hs'_not : s' ∉ sing'.map Prod.snd ++ lats'.map Prod.fst := by
      intro hmem
      rcases List.mem_append.mp hmem with ha | hb
      · rcases List.mem_map.mp ha with ⟨p, hp, hp2⟩
        exact (of_decide_eq_true (List.mem_filter.mp hp).2).1 hp2
      · rcases List.mem_map.mp hb with ⟨p, hp, hp1⟩
        exact (of_decide_eq_true (List.mem_filter.mp hp).2).1 hp1
    have hsing'_sound : ∀ p ∈ sing', p.2 ∈ active.erase t' ∧
        metastateLang A (p.1 : Set S) = lang p.2 := by
      intro p hp
      obtain ⟨hmem, hP⟩ := List.mem_filter.mp hp
      obtain ⟨hact, hlp⟩ := hinv.singletons_sound p hmem
      exact ⟨Finset.mem_erase.mpr ⟨(of_decide_eq_true hP).2, hact⟩, hlp⟩
    have hlats'_sound : ∀ p ∈ lats', p.1 ∈ active.erase t' ∧ p.2.IsLangSound A (lang p.1) := by
      intro p hp
      obtain ⟨hmem, hP⟩ := List.mem_filter.mp hp
      obtain ⟨hact, hlp⟩ := hinv.lattices_sound p hmem
      exact ⟨Finset.mem_erase.mpr ⟨(of_decide_eq_true hP).2, hact⟩, hlp⟩
    have hadd_inv : ∀ L : ConvexLattice S, L.IsLangSound A (lang s') →
        CCLInv A { singletons := sing', lattices := lats' ++ [(s', L)] }
          (active.erase t') lang := by
      intro L hL
      refine ⟨?_, hsing'_sound, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
        exact List.nodup_append.mpr ⟨hnd_base, List.nodup_singleton s',
          fun a ha b hb hEq ↦ hs'_not (List.mem_singleton.mp hb ▸ hEq ▸ ha)⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hlats'_sound p h1
        · rcases List.mem_singleton.mp h2 with rfl
          exact ⟨Finset.mem_erase.mpr ⟨hne, hs⟩, hL⟩
    change CCLInv A (cclUnify st s' t') (active.erase t') lang
    unfold cclUnify
    cases ho₁ : cclLatticeOf st s' with
    | none =>
      cases ho₂ : cclLatticeOf st t' with
      | none => exact ⟨hnd_base, hsing'_sound, hlats'_sound⟩
      | some L₂ => exact hadd_inv L₂ (hlang ▸ cclLatticeOf_sound hinv ho₂)
    | some L₁ =>
      have hL₁ : L₁.IsLangSound A (lang s') := cclLatticeOf_sound hinv ho₁
      cases ho₂ : cclLatticeOf st t' with
      | none => exact hadd_inv L₁ hL₁
      | some L₂ => exact hadd_inv (L₁.merge L₂) (hL₁.merge (hlang ▸ cclLatticeOf_sound hinv ho₂))
  unify_covers_mono {st active lang s' t' X} hinv _ _ _ _ hsome := by
    change (cclGet st X).isSome = true at hsome
    cases hget : cclGet st X with
    | none => rw [hget] at hsome; cases hsome
    | some q =>
      change (cclGet (cclUnify st s' t') X).isSome = true
      by_cases hqs : q = s'
      · subst hqs
        obtain ⟨L₁, ho₁, hcov₁⟩ := cclLatticeOf_covers_of_get hinv hget
        unfold cclGet cclUnify
        rw [ho₁]
        cases ho₂ : cclLatticeOf st t' with
        | none =>
          dsimp only
          cases (st.singletons.filter _).lookup X with
          | some _ => rfl
          | none =>
            unfold cclLookupLattice
            rw [Option.isSome_map]
            exact find_append_isSome_of_mem (List.mem_singleton_self (q, L₁))
              (decide_eq_true hcov₁)
        | some L₂ =>
          dsimp only
          cases (st.singletons.filter _).lookup X with
          | some _ => rfl
          | none =>
            unfold cclLookupLattice
            rw [Option.isSome_map]
            exact find_append_isSome_of_mem (List.mem_singleton_self (q, L₁.merge L₂))
              (decide_eq_true (ConvexLattice.covers_merge_of_left L₁ L₂ hcov₁))
      · by_cases hqt : q = t'
        · subst hqt
          obtain ⟨L₂, ho₂, hcov₂⟩ := cclLatticeOf_covers_of_get hinv hget
          unfold cclGet cclUnify
          rw [ho₂]
          cases ho₁ : cclLatticeOf st s' with
          | none =>
            dsimp only
            cases (st.singletons.filter _).lookup X with
            | some _ => rfl
            | none =>
              unfold cclLookupLattice
              rw [Option.isSome_map]
              exact find_append_isSome_of_mem (List.mem_singleton_self (s', L₂))
                (decide_eq_true hcov₂)
          | some L₁ =>
            dsimp only
            cases (st.singletons.filter _).lookup X with
            | some _ => rfl
            | none =>
              unfold cclLookupLattice
              rw [Option.isSome_map]
              exact find_append_isSome_of_mem (List.mem_singleton_self (s', L₁.merge L₂))
                (decide_eq_true (ConvexLattice.covers_merge_of_right L₁ L₂ hcov₂))
        · rw [cclGet_unify_of_ne hqs hqt hget]
          rfl
  put_preserves_get {st _ _ M n' X q} _ hnone _ hget := by
    change cclGet st M = none at hnone
    change cclGet st X = some q at hget
    have hne : X ≠ M := by
      intro hEq
      subst hEq
      rw [hnone] at hget
      cases hget
    change cclGet (cclPut st M n') X = some q
    unfold cclGet cclPut
    dsimp only
    rw [lookup_cons_ne' st.singletons n' hne]
    exact hget
  unify_preserves_other {st _ _ s' t' X q} _ _ _ _ _ hqs hqt hget :=
    cclGet_unify_of_ne hqs hqt hget

/-- **OTF-CCL Termination and Correctness Corollary** (`main.tex:399-445`):
Algorithm 1 with `cclRegistry` and any threshold predicate terminates in at most `2 ^ |S|`
iterations with a reachable, total, language-equivalent DFA. -/
theorem otf_ccl_terminates_and_correct [Fintype S] [Fintype α]
    (A : NA.FinAcc S α) (thresh : ThresholdPred α) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let fin := otfRun A (cclRegistry S) thresh alphabet
    fin.queue = [] ∧
    fin.steps ≤ 2 ^ Fintype.card S ∧
    ∃ (hwf : fin.dfa.WellFormed) (htot : fin.dfa.states ⊆ fin.dfa.explored),
      (∀ q ∈ fin.dfa.states, fin.dfa.Reachable q) ∧
      language (fin.dfa.toDAFinAcc hwf htot) = language A :=
  otfRun_terminates_and_correct A (cclRegistry S) thresh (cclRegistrySpec A) alphabet hα

/-- Worst-case subset-comparison count of a list-based CCL lookup (`main.tex:451`):
for each lattice entry, checks `Q ⊆ greatest` (`1` comparison) and up to `|mins|` minimal-element
subset checks. -/
@[expose]
def cclLookupComparisons (lats : List (ℕ × ConvexLattice S)) : ℕ :=
  (lats.map (fun p ↦ 1 + p.2.mins.card)).sum

/-- Quadratic worst-case lookup comparison bound (`main.tex:451`):
scanning `k` lattices each having at most `M` minimal elements performs at most `k * (1 + M)`
subset comparisons (hence at most `(max k (1 + M)) ^ 2`). -/
theorem cclLookupComparisons_le (lats : List (ℕ × ConvexLattice S)) (M : ℕ)
    (hM : ∀ p ∈ lats, p.2.mins.card ≤ M) :
    cclLookupComparisons lats ≤ lats.length * (1 + M) ∧
    cclLookupComparisons lats ≤ (max lats.length (1 + M)) ^ 2 := by
  have h1 : cclLookupComparisons lats ≤ lats.length * (1 + M) := by
    induction lats with
    | nil => simp [cclLookupComparisons]
    | cons p rest ih =>
      simp only [cclLookupComparisons, List.map_cons, List.sum_cons, List.length_cons]
      have hp : p.2.mins.card ≤ M := hM p (List.mem_cons_self ..)
      have hrest := ih (fun q hq ↦ hM q (List.mem_cons_of_mem p hq))
      unfold cclLookupComparisons at hrest
      rw [Nat.add_mul, Nat.one_mul]
      omega
  refine ⟨h1, h1.trans ?_⟩
  rw [sq]
  exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

end CCLRegistry

/-- **OTF-CCL Canonization Corollary** (`main.tex:362-363, 399-445`):
Algorithm 1 with `cclRegistry` followed by final minimization yields a canonical minimal DFA. -/
theorem otf_ccl_canonize_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    (A : NA.FinAcc S α) (thresh : ThresholdPred α) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let D := (otfRun A (cclRegistry S) thresh alphabet).dfa
    ∃ (hwf' : (D.minimize).1.WellFormed)
      (htot' : (D.minimize).1.states ⊆ (D.minimize).1.explored),
      ((D.minimize).1.toDAFinAcc hwf' htot').IsMinimalAutomaton (language A) :=
  otfCanonize_isMinimal A (cclRegistry S) thresh (cclRegistrySpec A) alphabet hα

section SimulationNormalization

variable {S α : Type*}

/-- A simulation partial order on an NFA `A` (`main.tex:462-466, 492-493`): a reflexive,
transitive, antisymmetric FA-simulation relation on `S`. -/
structure IsSimPartialOrder (A : NA.FinAcc S α) (pre : S → S → Prop) : Prop where
  /-- `pre` is a valid FA-simulation relation on `A`. -/
  isSim : IsFASimulation A pre
  /-- Reflexivity of `pre`. -/
  refl : ∀ s, pre s s
  /-- Transitivity of `pre`. -/
  trans : ∀ ⦃a b c⦄, pre a b → pre b c → pre a c
  /-- Antisymmetry of `pre` (eliminating cyclic subset inclusions and tie-breaking). -/
  antisymm : ∀ ⦃a b⦄, pre a b → pre b a → a = b

/-- After quotienting an NFA `A` by simulation equivalence (`main.tex:492-493`), similarity on the
quotient NFA is a genuine `IsSimPartialOrder`. -/
theorem isSimPartialOrder_simQuotient (A : NA.FinAcc S α) :
    IsSimPartialOrder (quotientNA A (simEquivSetoid A))
      (FASimilarity (quotientNA A (simEquivSetoid A))) where
  isSim := isFASimulation_faSimilarity _
  refl := FASimilarity.refl _
  trans _ _ _ h₁ h₂ := h₁.trans h₂
  antisymm _ _ h₁ h₂ := faSimilarity_simQuotient_antisymm A h₁ h₂

/-- Simulation pruning `Q_p` (`main.tex:464-465`): keeps precisely the `pre`-maximal states of `Q`
by dropping states strictly simulated by another element of `Q`. -/
@[expose]
def simPrune [DecidableEq S] (pre : S → S → Prop) [DecidableRel pre] (Q : Finset S) : Finset S :=
  Q.filter (fun x ↦ ∀ y ∈ Q, pre x y → y = x)

/-- Membership characterization of `simPrune pre Q`. -/
theorem mem_simPrune_iff [DecidableEq S] {pre : S → S → Prop} [DecidableRel pre]
    {Q : Finset S} {x : S} :
    x ∈ simPrune pre Q ↔ x ∈ Q ∧ ∀ y ∈ Q, pre x y → y = x := by
  simp [simPrune]

/-- Simulation saturation `Q_s` (`main.tex:464-465`): downward closure of `Q` under `pre`, adding
all NFA states simulated by some element of `Q`. -/
@[expose]
def simSaturate [Fintype S] (pre : S → S → Prop) [DecidableRel pre] (Q : Finset S) : Finset S :=
  Finset.univ.filter (fun x ↦ ∃ y ∈ Q, pre x y)

/-- Membership characterization of `simSaturate pre Q`. -/
theorem mem_simSaturate_iff [Fintype S] {pre : S → S → Prop} [DecidableRel pre]
    {Q : Finset S} {x : S} :
    x ∈ simSaturate pre Q ↔ ∃ y ∈ Q, pre x y := by
  simp [simSaturate]

/-- `simPrune pre Q` is always a subset of `Q`. -/
theorem simPrune_subset [DecidableEq S] (pre : S → S → Prop) [DecidableRel pre] (Q : Finset S) :
    simPrune pre Q ⊆ Q :=
  Finset.filter_subset _ Q

/-- `Q` is a subset of `simSaturate pre Q` whenever `pre` is reflexive. -/
theorem subset_simSaturate [Fintype S] {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A pre) (Q : Finset S) :
    Q ⊆ simSaturate pre Q := fun x hx ↦
  mem_simSaturate_iff.mpr ⟨x, hx, hpo.refl x⟩

/-- `simPrune pre Q ⊆ simSaturate pre Q` under any `IsSimPartialOrder`. -/
theorem simPrune_subset_simSaturate [Fintype S] [DecidableEq S] {A : NA.FinAcc S α}
    {pre : S → S → Prop} [DecidableRel pre] (hpo : IsSimPartialOrder A pre) (Q : Finset S) :
    simPrune pre Q ⊆ simSaturate pre Q :=
  (simPrune_subset pre Q).trans (subset_simSaturate hpo Q)

/-- Under a simulation partial order, every state `x ∈ Q` is simulated by some maximal state
`y ∈ simPrune pre Q` (`main.tex:464-465, 493`). -/
theorem exists_mem_simPrune_rel [DecidableEq S] {A : NA.FinAcc S α} {pre : S → S → Prop}
    [DecidableRel pre] (hpo : IsSimPartialOrder A pre) {Q : Finset S} {x : S} (hx : x ∈ Q) :
    ∃ y ∈ simPrune pre Q, pre x y := by
  suffices h : ∀ (n : ℕ) (z : S), z ∈ Q → (Q.filter (fun w ↦ pre z w)).card ≤ n →
      ∃ y ∈ simPrune pre Q, pre z y from
    h (Q.filter (fun w ↦ pre x w)).card x hx le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz hcard
    have hmem : z ∈ Q.filter (fun w ↦ pre z w) := Finset.mem_filter.mpr ⟨hz, hpo.refl z⟩
    have hpos : 0 < (Q.filter (fun w ↦ pre z w)).card := Finset.card_pos.mpr ⟨z, hmem⟩
    omega
  | succ n ih =>
    intro z hz hcard
    by_cases hmax : ∀ w ∈ Q, pre z w → w = z
    · exact ⟨z, mem_simPrune_iff.mpr ⟨hz, hmax⟩, hpo.refl z⟩
    · push Not at hmax
      rcases hmax with ⟨w, hwQ, hzw, hwne⟩
      have hssub : Q.filter (fun u ↦ pre w u) ⊂ Q.filter (fun u ↦ pre z u) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro u hu
          obtain ⟨huQ, hwu⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨huQ, hpo.trans hzw hwu⟩
        · intro hEq
          have hz_in : z ∈ Q.filter (fun u ↦ pre w u) :=
            hEq ▸ Finset.mem_filter.mpr ⟨hz, hpo.refl z⟩
          exact hwne (hpo.antisymm (Finset.mem_filter.mp hz_in).2 hzw)
      have hlt : (Q.filter (fun u ↦ pre w u)).card < (Q.filter (fun u ↦ pre z u)).card :=
        Finset.card_lt_card hssub
      obtain ⟨y, hy, hwy⟩ := ih w hwQ (by omega)
      exact ⟨y, hy, hpo.trans hzw hwy⟩

/-- Pruning preserves metastate language (`main.tex:464-465, 480`): `L(Q_p) = L(Q)`. -/
theorem metastateLang_simPrune [DecidableEq S] {A : NA.FinAcc S α} {pre : S → S → Prop}
    [DecidableRel pre] (hpo : IsSimPartialOrder A pre) (Q : Finset S) :
    metastateLang A (simPrune pre Q : Set S) = metastateLang A (Q : Set S) := by
  refine le_antisymm (metastateLang_mono (Finset.coe_subset.mpr (simPrune_subset pre Q))) ?_
  intro w hw
  rcases mem_metastateLang_iff_exists.mp hw with ⟨x, hx, hxw⟩
  obtain ⟨y, hy, hxy⟩ := exists_mem_simPrune_rel hpo (Finset.mem_coe.mp hx)
  exact mem_metastateLang_iff_exists.mpr
    ⟨y, Finset.mem_coe.mpr hy, hpo.isSim.stateLang_le hxy hxw⟩

/-- Saturation preserves metastate language (`main.tex:464-465, 472`): `L(Q_s) = L(Q)`. -/
theorem metastateLang_simSaturate [Fintype S] {A : NA.FinAcc S α} {pre : S → S → Prop}
    [DecidableRel pre] (hpo : IsSimPartialOrder A pre) (Q : Finset S) :
    metastateLang A (simSaturate pre Q : Set S) = metastateLang A (Q : Set S) := by
  refine le_antisymm ?_ (metastateLang_mono (Finset.coe_subset.mpr (subset_simSaturate hpo Q)))
  intro w hw
  rcases mem_metastateLang_iff_exists.mp hw with ⟨x, hx, hxw⟩
  obtain ⟨y, hyQ, hxy⟩ := mem_simSaturate_iff.mp (Finset.mem_coe.mp hx)
  exact mem_metastateLang_iff_exists.mpr
    ⟨y, Finset.mem_coe.mpr hyQ, hpo.isSim.stateLang_le hxy hxw⟩

/-- Two-sided interval soundness for CCLS `PUT` (`main.tex:470-472`):
every metastate `X` with `Q_p ⊆ X ⊆ Q_s` has the exact same language as `Q`. -/
theorem metastateLang_eq_of_between_prune_saturate [Fintype S] [DecidableEq S]
    {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A pre) {Q X : Finset S}
    (h₁ : simPrune pre Q ⊆ X) (h₂ : X ⊆ simSaturate pre Q) :
    metastateLang A (X : Set S) = metastateLang A (Q : Set S) := by
  have hEq : metastateLang A (simPrune pre Q : Set S) =
      metastateLang A (simSaturate pre Q : Set S) :=
    (metastateLang_simPrune hpo Q).trans (metastateLang_simSaturate hpo Q).symm
  exact (metastateLang_eq_of_between A hEq (Finset.coe_subset.mpr h₁)
    (Finset.coe_subset.mpr h₂)).trans (metastateLang_simPrune hpo Q)

/-- Pruning is idempotent: `(Q_p)_p = Q_p`. -/
theorem simPrune_idempotent [DecidableEq S] (pre : S → S → Prop) [DecidableRel pre]
    (Q : Finset S) : simPrune pre (simPrune pre Q) = simPrune pre Q := by
  ext x
  rw [mem_simPrune_iff, mem_simPrune_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun y hy hxy ↦ h.2 y (mem_simPrune_iff.mp hy).1 hxy⟩⟩

/-- Saturation is idempotent: `(Q_s)_s = Q_s`. -/
theorem simSaturate_idempotent [Fintype S] {A : NA.FinAcc S α} {pre : S → S → Prop}
    [DecidableRel pre] (hpo : IsSimPartialOrder A pre) (Q : Finset S) :
    simSaturate pre (simSaturate pre Q) = simSaturate pre Q := by
  ext x
  rw [mem_simSaturate_iff, mem_simSaturate_iff]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases mem_simSaturate_iff.mp hy with ⟨z, hz, hyz⟩
    exact ⟨z, hz, hpo.trans hxy hyz⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, mem_simSaturate_iff.mpr ⟨y, hy, hpo.refl y⟩, hxy⟩

/-- Saturating the pruned metastate recovers the full saturation: `(Q_p)_s = Q_s`. -/
theorem simSaturate_simPrune [Fintype S] [DecidableEq S] {A : NA.FinAcc S α}
    {pre : S → S → Prop} [DecidableRel pre] (hpo : IsSimPartialOrder A pre) (Q : Finset S) :
    simSaturate pre (simPrune pre Q) = simSaturate pre Q := by
  ext x
  rw [mem_simSaturate_iff, mem_simSaturate_iff]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, simPrune_subset pre Q hy, hxy⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hyz⟩ := exists_mem_simPrune_rel hpo hy
    exact ⟨z, hz, hpo.trans hxy hyz⟩

/-- Pruning the saturated metastate recovers the pruned metastate: `(Q_s)_p = Q_p`. -/
theorem simPrune_simSaturate [Fintype S] [DecidableEq S] {A : NA.FinAcc S α}
    {pre : S → S → Prop} [DecidableRel pre] (hpo : IsSimPartialOrder A pre) (Q : Finset S) :
    simPrune pre (simSaturate pre Q) = simPrune pre Q := by
  ext x
  rw [mem_simPrune_iff, mem_simPrune_iff, mem_simSaturate_iff]
  constructor
  · rintro ⟨⟨y, hyQ, hxy⟩, hmax⟩
    have hyx : y = x := hmax y (mem_simSaturate_iff.mpr ⟨y, hyQ, hpo.refl y⟩) hxy
    subst hyx
    exact ⟨hyQ, fun z hz hxz ↦ hmax z (mem_simSaturate_iff.mpr ⟨z, hz, hpo.refl z⟩) hxz⟩
  · rintro ⟨hxQ, hmax⟩
    refine ⟨⟨x, hxQ, hpo.refl x⟩, ?_⟩
    intro y hy hxy
    rcases mem_simSaturate_iff.mp hy with ⟨z, hzQ, hyz⟩
    have hzx : z = x := hmax z hzQ (hpo.trans hxy hyz)
    subst hzx
    exact hpo.antisymm hyz hxy

end SimulationNormalization

end Papers.arxiv_2505_10319
