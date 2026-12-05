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

public import Papers.arxiv_2505_10319.CCLRegistry
public import Papers.arxiv_2505_10319.OTFVariants

/-!
# CCLS Equivalence Registry (Binding-Preserving and Unordered-Scan Variants)

This module formalizes the CCLS (CCL with Similarity) equivalence registry from Section 4.2 of
Nicol and Frohme, *"Deconstructing Subset Construction -- Reducing While Determinizing"*
(`arXiv:2505.10319`, `main.tex:454-482`):

- **`cclsRegistry` (binding-preserving)**: normalizes `GET` via `simPrune`, creates two-sided
  interval lattices `[Q_p, Q_s]` on `PUT` whenever `Q_p ≠ Q_s` (`main.tex:470`), and retains a
  direct unmerged-`PUT` index checked before scanning merged lattices so
  `RegistryBindingPreserving` holds unconditionally (`cclsRegistrySpec`), giving termination,
  correctness, and canonization corollaries for `OTF-S` as well as a strict `PUT`-coverage gain
  over CCL (`ccls_strictly_stronger_put_coverage`, `main.tex:470-472`).
- **`cclsRegistryUnordered` (literal unordered-scan variant)**: models `main.tex:470, 478`
  literally by omitting the direct index whenever `Q_p ≠ Q_s` and prepending newly merged lattices.
  Proven to satisfy `RegistrySpec` (`cclsRegistryUnorderedSpec`), so `otfRunPaired` determinizes
  faithfully with it (`otfPaired_cclsUnordered_terminates_and_correct`).

## Main definitions

- `Papers.arxiv_2505_10319.CCLSState`, `Papers.arxiv_2505_10319.cclsRegistry`,
  `Papers.arxiv_2505_10319.CCLSInv`
- `Papers.arxiv_2505_10319.cclsRegistryUnordered`

## Main results

- `Papers.arxiv_2505_10319.cclsRegistrySpec`,
  `Papers.arxiv_2505_10319.otf_ccls_terminates_and_correct`,
  `Papers.arxiv_2505_10319.otf_ccls_canonize_isMinimal`,
  `Papers.arxiv_2505_10319.ccls_strictly_stronger_put_coverage`
- `Papers.arxiv_2505_10319.cclsRegistryUnorderedSpec`,
  `Papers.arxiv_2505_10319.otfPaired_cclsUnordered_terminates_and_correct`
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib Cslib.Automata Cslib.Automata.Acceptor

section PrivateListHelpers

private lemma find?_pred_of_eq_some' {γ : Type*} {P : γ → Bool} {l : List γ} {x : γ}
    (h : l.find? P = some x) : P x = true :=
  List.find?_some h

private lemma mem_of_lookup_eq_some'' {β γ : Type*} [DecidableEq β]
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

private lemma lookup_eq_some_of_nodup_fst' {β γ : Type*} [DecidableEq β]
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

private lemma find_snd_eq_some_of_nodup_snd' {β : Type*}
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

private lemma lookup_filter_snd_preserve' {β : Type*} [DecidableEq β]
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

private lemma lookup_filter_none' {β γ : Type*} [DecidableEq β]
    {l : List (β × γ)} {P : β × γ → Bool} {k : β} (h : l.lookup k = none) :
    (l.filter P).lookup k = none := by
  rw [List.lookup_eq_none_iff] at h ⊢
  intro p hp
  exact h p (List.mem_filter.mp hp).1

private lemma nodup_map_filter' {γ δ : Type*} {l : List γ} {f : γ → δ} {P : γ → Bool}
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

private lemma lookup_cons_self'' {β γ : Type*} [DecidableEq β] (l : List (β × γ))
    (k : β) (v : γ) : ((k, v) :: l).lookup k = some v := by
  simp only [List.lookup_cons, beq_self_eq_true]

private lemma lookup_cons_ne'' {β γ : Type*} [DecidableEq β] (l : List (β × γ))
    {k k' : β} (v : γ) (hne : k' ≠ k) : ((k, v) :: l).lookup k' = l.lookup k' := by
  have hbeq : (k' == k) = false := beq_false_of_ne hne
  simp only [List.lookup_cons, hbeq]

end PrivateListHelpers

section CCLSRegistry

/-- Internal state of the CCLS (CCL with Similarity) registry (`main.tex:468-482`):
a direct map indexed by pruned metastates `Q_p` checked first, together with the list of convexity
lattices (including `[Q_p, Q_s]` interval lattices inserted at `PUT`). -/
@[ext]
structure CCLSState (S : Type*) [DecidableEq S] where
  /-- Direct map `Q_p ↦ q` checked before scanning merged lattices. -/
  direct : List (Finset S × ℕ)
  /-- Convexity lattices `(q, L)` covering equivalence regions. -/
  lattices : List (ℕ × ConvexLattice S)

variable {S α : Type*} [DecidableEq S]

/-- `GET(Q)` for CCLS (`main.tex:477-481`): prunes `Q` to `Q_p`, checks `direct`, then scans
`lattices`. -/
@[expose]
def cclsGet (pre : S → S → Prop) [DecidableRel pre] (st : CCLSState S) (Q : Finset S) : Option ℕ :=
  let Qp := simPrune pre Q
  match st.direct.lookup Qp with
  | some q => some q
  | none => cclLookupLattice st.lattices Qp

/-- Binding-preserving `PUT(Q, q)` for CCLS (`main.tex:468-473`): computes `Q_p` and `Q_s`, records
`(Q_p, q)` in `direct`, and whenever `Q_p ≠ Q_s` also appends the interval lattice `[Q_p, Q_s]`
to `lattices` so all metastates between `Q_p` and `Q_s` are covered immediately. -/
@[expose]
def cclsPut [Fintype S] (pre : S → S → Prop) [DecidableRel pre] (st : CCLSState S)
    (Q : Finset S) (q : ℕ) : CCLSState S :=
  let Qp := simPrune pre Q
  let Qs := Qp ∪ simSaturate pre Q
  if Qp = Qs then
    { direct := (Qp, q) :: st.direct, lattices := st.lattices }
  else
    { direct := (Qp, q) :: st.direct
      lattices := st.lattices ++ [(q, ConvexLattice.interval Qp Qs Finset.subset_union_left)] }

/-- Retrieve the `ConvexLattice` associated with state `q` in a `CCLSState`. -/
@[expose]
def cclsLatticeOf (st : CCLSState S) (q : ℕ) : Option (ConvexLattice S) :=
  match st.lattices.lookup q with
  | some L => some L
  | none => (st.direct.find? (fun p ↦ p.2 == q)).map (fun p ↦ ConvexLattice.singleton p.1)

/-- `UNIFY(s', t')` for CCLS (`main.tex:474-475`): identical lattice merging to CCL, appending the
merged lattice at the end of `lattices`. -/
@[expose]
def cclsUnify (st : CCLSState S) (s' t' : ℕ) : CCLSState S :=
  let dir' := st.direct.filter (fun p ↦ decide (p.2 ≠ s' ∧ p.2 ≠ t'))
  let lats' := st.lattices.filter (fun p ↦ decide (p.1 ≠ s' ∧ p.1 ≠ t'))
  match cclsLatticeOf st s', cclsLatticeOf st t' with
  | some L₁, some L₂ => { direct := dir', lattices := lats' ++ [(s', L₁.merge L₂)] }
  | some L₁, none => { direct := dir', lattices := lats' ++ [(s', L₁)] }
  | none, some L₂ => { direct := dir', lattices := lats' ++ [(s', L₂)] }
  | none, none => { direct := dir', lattices := lats' }

/-- Binding-preserving CCLS equivalence registry (`main.tex:454-482`). -/
@[expose]
def cclsRegistry [Fintype S] (pre : S → S → Prop) [DecidableRel pre] : EquivalenceRegistry S where
  State := CCLSState S
  init := { direct := [], lattices := [] }
  get := cclsGet pre
  put := cclsPut pre
  unify := cclsUnify

/-- Soundness invariant for `CCLSState` with respect to an NFA `A`, active states `active`, and
language map `lang`. -/
structure CCLSInv (A : NA.FinAcc S α) (st : CCLSState S) (active : Finset ℕ)
    (lang : ℕ → Language α) : Prop where
  /-- State identifiers are unique in `direct`. -/
  direct_nodup : (st.direct.map Prod.snd).Nodup
  /-- State identifiers are unique in `lattices`. -/
  lattices_nodup : (st.lattices.map Prod.fst).Nodup
  /-- Every `direct` entry is active and language-sound. -/
  direct_sound : ∀ p ∈ st.direct, p.2 ∈ active ∧ metastateLang A (p.1 : Set S) = lang p.2
  /-- Every `lattices` entry is active and language-sound. -/
  lattices_sound : ∀ p ∈ st.lattices, p.1 ∈ active ∧ p.2.IsLangSound A (lang p.1)
  /-- Whenever a state `q` appears in both `direct` and `lattices`, its lattice covers its direct
  pruned metastate. -/
  direct_sub_lattice : ∀ p ∈ st.direct, ∀ l ∈ st.lattices, p.2 = l.1 → l.2.covers p.1

private lemma cclsLatticeOf_sound {A : NA.FinAcc S α} {st : CCLSState S} {active : Finset ℕ}
    {lang : ℕ → Language α} (hinv : CCLSInv A st active lang) {q : ℕ} {L : ConvexLattice S}
    (h : cclsLatticeOf st q = some L) : L.IsLangSound A (lang q) := by
  unfold cclsLatticeOf at h
  cases hlat : st.lattices.lookup q with
  | some L₀ =>
    rw [hlat] at h
    simp only [Option.some.injEq] at h
    subst h
    exact (hinv.lattices_sound (q, L₀) (mem_of_lookup_eq_some'' hlat)).2
  | none =>
    rw [hlat] at h
    cases hfind : st.direct.find? (fun p ↦ p.2 == q) with
    | none => rw [hfind] at h; cases h
    | some p =>
      rw [hfind] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hmem : p ∈ st.direct := List.mem_of_find?_eq_some hfind
      have hpred := find?_pred_of_eq_some' hfind
      have hpq : p.2 = q := beq_iff_eq.mp hpred
      have hlang := (hinv.direct_sound p hmem).2
      rw [hpq] at hlang
      refine ⟨fun m hm ↦ ?_, hlang⟩
      have hm' : m = p.1 := Finset.mem_singleton.mp hm
      exact hm' ▸ hlang

private lemma cclsLatticeOf_covers_of_get {A : NA.FinAcc S α} {pre : S → S → Prop}
    [DecidableRel pre] {st : CCLSState S} {active : Finset ℕ} {lang : ℕ → Language α}
    (hinv : CCLSInv A st active lang) {X : Finset S} {q : ℕ}
    (hget : cclsGet pre st X = some q) :
    ∃ L, cclsLatticeOf st q = some L ∧ L.covers (simPrune pre X) := by
  unfold cclsGet at hget
  let Xp := simPrune pre X
  change (match st.direct.lookup Xp with
    | some q => some q | none => cclLookupLattice st.lattices Xp) = some q at hget
  cases hdir : st.direct.lookup Xp with
  | some q' =>
    rw [hdir] at hget
    simp only [Option.some.injEq] at hget
    rcases hget with rfl
    have hmem : (Xp, q') ∈ st.direct := mem_of_lookup_eq_some'' hdir
    cases hlat : st.lattices.lookup q' with
    | some L =>
      have hlmem : (q', L) ∈ st.lattices := mem_of_lookup_eq_some'' hlat
      exact ⟨L, by simp only [cclsLatticeOf, hlat], hinv.direct_sub_lattice _ hmem _ hlmem rfl⟩
    | none =>
      have hfind : st.direct.find? (fun p ↦ p.2 == q') = some (Xp, q') :=
        find_snd_eq_some_of_nodup_snd' hinv.direct_nodup hmem
      exact ⟨ConvexLattice.singleton Xp,
        by simp only [cclsLatticeOf, hlat, hfind, Option.map_some],
        (ConvexLattice.covers_singleton_iff Xp Xp).mpr rfl⟩
  | none =>
    rw [hdir] at hget
    obtain ⟨L, hfind⟩ := cclLookupLattice_eq_some_iff.mp hget
    have hmem : (q, L) ∈ st.lattices := List.mem_of_find?_eq_some hfind
    have hpred := find?_pred_of_eq_some' hfind
    have hcov : L.covers Xp := of_decide_eq_true hpred
    have hlat : st.lattices.lookup q = some L :=
      lookup_eq_some_of_nodup_fst' hinv.lattices_nodup hmem
    exact ⟨L, by simp only [cclsLatticeOf, hlat], hcov⟩

private lemma cclsGet_unify_of_ne {pre : S → S → Prop} [DecidableRel pre]
    {st : CCLSState S} {s' t' q : ℕ} {X : Finset S}
    (hqs : q ≠ s') (hqt : q ≠ t') (hget : cclsGet pre st X = some q) :
    cclsGet pre (cclsUnify st s' t') X = some q := by
  let P₁ : ℕ → Bool := fun v ↦ decide (v ≠ s' ∧ v ≠ t')
  have hPq : P₁ q = true := decide_eq_true ⟨hqs, hqt⟩
  have hunify_dir : (cclsUnify st s' t').direct = st.direct.filter (fun p ↦ P₁ p.2) := by
    unfold cclsUnify
    cases cclsLatticeOf st s' <;> cases cclsLatticeOf st t' <;> rfl
  have hunify_lat : ∃ extra, (cclsUnify st s' t').lattices =
      st.lattices.filter (fun p ↦ P₁ p.1) ++ extra := by
    unfold cclsUnify
    cases cclsLatticeOf st s' <;> cases cclsLatticeOf st t'
    · exact ⟨[], (List.append_nil _).symm⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  unfold cclsGet at hget ⊢
  rw [hunify_dir]
  let Xp := simPrune pre X
  change (match st.direct.lookup Xp with
    | some q => some q | none => cclLookupLattice st.lattices Xp) = some q at hget
  change (match (st.direct.filter (fun p ↦ P₁ p.2)).lookup Xp with
    | some q => some q | none => cclLookupLattice (cclsUnify st s' t').lattices Xp) = some q
  cases hdir : st.direct.lookup Xp with
  | some q' =>
    rw [hdir] at hget
    simp only [Option.some.injEq] at hget
    rcases hget with rfl
    rw [lookup_filter_snd_preserve' hdir hPq]
  | none =>
    rw [hdir] at hget
    rw [lookup_filter_none' hdir]
    obtain ⟨extra, hlats⟩ := hunify_lat
    rw [hlats]
    exact cclLookupLattice_append_of_some (cclLookupLattice_filter_preserve hget hPq)

/-- `cclsRegistry pre` satisfies full `RegistryBindingPreserving` for any NFA `A` and any
simulation partial order `pre` (`main.tex:454-482`). -/
def cclsRegistrySpec [Fintype S] {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A pre) :
    RegistryBindingPreserving A (cclsRegistry pre) where
  Inv (st : CCLSState S) active lang := CCLSInv A st active lang
  init_inv _ := ⟨List.nodup_nil, List.nodup_nil,
    fun _ h ↦ (List.not_mem_nil h).elim,
    fun _ h ↦ (List.not_mem_nil h).elim,
    fun _ h ↦ (List.not_mem_nil h).elim⟩
  get_sound {st active lang M q} hinv hget := by
    change cclsGet pre st M = some q at hget
    unfold cclsGet at hget
    let Mp := simPrune pre M
    change (match st.direct.lookup Mp with
      | some q => some q | none => cclLookupLattice st.lattices Mp) = some q at hget
    cases hdir : st.direct.lookup Mp with
    | some q' =>
      rw [hdir] at hget
      simp only [Option.some.injEq] at hget
      rcases hget with rfl
      obtain ⟨hact, hlang⟩ := hinv.direct_sound (Mp, q') (mem_of_lookup_eq_some'' hdir)
      exact ⟨hact, (metastateLang_simPrune hpo M).symm.trans hlang⟩
    | none =>
      rw [hdir] at hget
      obtain ⟨L, hfind⟩ := cclLookupLattice_eq_some_iff.mp hget
      obtain ⟨hact, hsound⟩ := hinv.lattices_sound (q, L) (List.mem_of_find?_eq_some hfind)
      have hpred := find?_pred_of_eq_some' hfind
      have hcov : L.covers Mp := of_decide_eq_true hpred
      exact ⟨hact, (metastateLang_simPrune hpo M).symm.trans (hsound.metastateLang_eq hcov)⟩
  put_inv {st active lang M n'} hinv _ hfresh := by
    let Mp := simPrune pre M
    let Ms := Mp ∪ simSaturate pre M
    have hMs_eq : Ms = simSaturate pre M :=
      Finset.union_eq_right.mpr (simPrune_subset_simSaturate hpo M)
    have hdir_nd : (((Mp, n') :: st.direct).map Prod.snd).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hinv.direct_nodup⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hp2⟩
      dsimp only at hp2
      exact hfresh (by rw [← hp2]; exact (hinv.direct_sound p hp).1)
    have hdir_snd : ∀ p ∈ (Mp, n') :: st.direct, p.2 ∈ insert n' active ∧
        metastateLang A (p.1 : Set S) =
          Function.update lang n' (metastateLang A (M : Set S)) p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpd
      · dsimp only
        rw [Function.update_self]
        exact ⟨Finset.mem_insert_self .., metastateLang_simPrune hpo M⟩
      · obtain ⟨hact, hlp⟩ := hinv.direct_sound p hpd
        have hne : p.2 ≠ n' := fun hEq ↦ hfresh (hEq ▸ hact)
        exact ⟨Finset.mem_insert_of_mem hact, hlp.trans (Function.update_of_ne hne _ _).symm⟩
    have hlat_old : ∀ p ∈ st.lattices, p.1 ∈ insert n' active ∧
        p.2.IsLangSound A (Function.update lang n' (metastateLang A (M : Set S)) p.1) := by
      intro p hp
      obtain ⟨hact, hsound⟩ := hinv.lattices_sound p hp
      have hne : p.1 ≠ n' := fun hEq ↦ hfresh (hEq ▸ hact)
      exact ⟨Finset.mem_insert_of_mem hact, by rwa [Function.update_of_ne hne]⟩
    change CCLSInv A (cclsPut pre st M n') (insert n' active) _
    unfold cclsPut
    dsimp only
    split_ifs with heq
    · refine ⟨hdir_nd, hinv.lattices_nodup, hdir_snd, hlat_old, ?_⟩
      intro p hp l hl hEq
      rcases List.mem_cons.mp hp with rfl | hpd
      · dsimp only at hEq
        exact (hfresh (by rw [hEq]; exact (hinv.lattices_sound l hl).1)).elim
      · exact hinv.direct_sub_lattice p hpd l hl hEq
    · refine ⟨hdir_nd, ?_, hdir_snd, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨hinv.lattices_nodup, List.nodup_singleton n', ?_⟩
        intro a ha b hb hEq
        rcases List.mem_map.mp ha with ⟨l, hl, rfl⟩
        exact hfresh (List.mem_singleton.mp hb ▸ hEq ▸ (hinv.lattices_sound l hl).1)
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hlat_old p h1
        · rcases List.mem_singleton.mp h2 with rfl
          refine ⟨Finset.mem_insert_self .., ?_, ?_⟩
          · intro m hm
            rw [Function.update_self]
            have hm' : m = Mp := Finset.mem_singleton.mp hm
            exact hm' ▸ metastateLang_simPrune hpo M
          · rw [Function.update_self]
            change metastateLang A (Ms : Set S) = metastateLang A (M : Set S)
            rw [hMs_eq]
            exact metastateLang_simSaturate hpo M
      · intro p hp l hl hEq
        rcases List.mem_cons.mp hp with rfl | hpd <;> rcases List.mem_append.mp hl with h1 | h2
        · dsimp only at hEq
          exact (hfresh (by rw [hEq]; exact (hinv.lattices_sound l h1).1)).elim
        · rcases List.mem_singleton.mp h2 with rfl
          exact (ConvexLattice.covers_interval_iff Mp Ms Finset.subset_union_left Mp).mpr
            ⟨Finset.Subset.rfl, Finset.subset_union_left⟩
        · exact hinv.direct_sub_lattice p hpd l h1 hEq
        · rcases List.mem_singleton.mp h2 with rfl
          dsimp only at hEq
          exact (hfresh (by rw [← hEq]; exact (hinv.direct_sound p hpd).1)).elim
  put_get_self {st _ _ M n'} _ _ _ := by
    change cclsGet pre (cclsPut pre st M n') M = some n'
    unfold cclsGet cclsPut
    dsimp only
    split_ifs <;> simp only [lookup_cons_self'']
  put_covers_mono {st _ _ M n' X} _ hnone _ hsome := by
    change cclsGet pre st M = none at hnone
    change (cclsGet pre st X).isSome = true at hsome
    have hne : simPrune pre X ≠ simPrune pre M := by
      intro hEq
      have hsame : cclsGet pre st X = cclsGet pre st M := by
        unfold cclsGet
        rw [hEq]
      rw [hsame, hnone] at hsome
      cases hsome
    change (cclsGet pre (cclsPut pre st M n') X).isSome = true
    unfold cclsGet at hsome ⊢
    unfold cclsPut
    dsimp only at hsome ⊢
    split_ifs
    · dsimp only
      rw [lookup_cons_ne'' st.direct n' hne]
      exact hsome
    · dsimp only
      rw [lookup_cons_ne'' st.direct n' hne]
      cases hdir : st.direct.lookup (simPrune pre X) with
      | some _ => rfl
      | none =>
        rw [hdir] at hsome
        cases hl : cclLookupLattice st.lattices (simPrune pre X) with
        | none => rw [hl] at hsome; cases hsome
        | some q => rw [cclLookupLattice_append_of_some hl]; rfl
  unify_inv {st active lang s' t'} hinv hs _ hne hlang := by
    let P₁ : ℕ → Bool := fun v ↦ decide (v ≠ s' ∧ v ≠ t')
    let dir' := st.direct.filter (fun p ↦ P₁ p.2)
    let lats' := st.lattices.filter (fun p ↦ P₁ p.1)
    have hdir'_nd : (dir'.map Prod.snd).Nodup := nodup_map_filter' hinv.direct_nodup
    have hlats'_nd : (lats'.map Prod.fst).Nodup := nodup_map_filter' hinv.lattices_nodup
    have hs'_not : s' ∉ lats'.map Prod.fst := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hp1⟩
      exact (of_decide_eq_true (List.mem_filter.mp hp).2).1 hp1
    have hdir'_snd : ∀ p ∈ dir', p.2 ∈ active.erase t' ∧
        metastateLang A (p.1 : Set S) = lang p.2 := by
      intro p hp
      obtain ⟨hmem, hP⟩ := List.mem_filter.mp hp
      obtain ⟨hact, hlp⟩ := hinv.direct_sound p hmem
      exact ⟨Finset.mem_erase.mpr ⟨(of_decide_eq_true hP).2, hact⟩, hlp⟩
    have hlats'_snd : ∀ p ∈ lats', p.1 ∈ active.erase t' ∧ p.2.IsLangSound A (lang p.1) := by
      intro p hp
      obtain ⟨hmem, hP⟩ := List.mem_filter.mp hp
      obtain ⟨hact, hlp⟩ := hinv.lattices_sound p hmem
      exact ⟨Finset.mem_erase.mpr ⟨(of_decide_eq_true hP).2, hact⟩, hlp⟩
    have hadd_inv : ∀ L : ConvexLattice S, L.IsLangSound A (lang s') →
        CCLSInv A { direct := dir', lattices := lats' ++ [(s', L)] } (active.erase t') lang := by
      intro L hL
      refine ⟨hdir'_nd, ?_, hdir'_snd, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨hlats'_nd, List.nodup_singleton s',
          fun a ha b hb hEq ↦ hs'_not (List.mem_singleton.mp hb ▸ hEq ▸ ha)⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hlats'_snd p h1
        · rcases List.mem_singleton.mp h2 with rfl
          exact ⟨Finset.mem_erase.mpr ⟨hne, hs⟩, hL⟩
      · intro p hp l hl hEq
        obtain ⟨hpd, hPp⟩ := List.mem_filter.mp hp
        rcases List.mem_append.mp hl with h1 | h2
        · exact hinv.direct_sub_lattice p hpd l (List.mem_filter.mp h1).1 hEq
        · rcases List.mem_singleton.mp h2 with rfl
          exact ((of_decide_eq_true hPp).1 hEq).elim
    change CCLSInv A (cclsUnify st s' t') (active.erase t') lang
    unfold cclsUnify
    cases ho₁ : cclsLatticeOf st s' with
    | none =>
      cases ho₂ : cclsLatticeOf st t' with
      | none =>
        exact ⟨hdir'_nd, hlats'_nd, hdir'_snd, hlats'_snd, fun p hp l hl hEq ↦
          hinv.direct_sub_lattice p (List.mem_filter.mp hp).1 l (List.mem_filter.mp hl).1 hEq⟩
      | some L₂ => exact hadd_inv L₂ (hlang ▸ cclsLatticeOf_sound hinv ho₂)
    | some L₁ =>
      have hL₁ : L₁.IsLangSound A (lang s') := cclsLatticeOf_sound hinv ho₁
      cases ho₂ : cclsLatticeOf st t' with
      | none => exact hadd_inv L₁ hL₁
      | some L₂ => exact hadd_inv (L₁.merge L₂) (hL₁.merge (hlang ▸ cclsLatticeOf_sound hinv ho₂))
  unify_covers_mono {st active lang s' t' X} hinv _ _ _ _ hsome := by
    change (cclsGet pre st X).isSome = true at hsome
    cases hget : cclsGet pre st X with
    | none => rw [hget] at hsome; cases hsome
    | some q =>
      change (cclsGet pre (cclsUnify st s' t') X).isSome = true
      by_cases hqs : q = s'
      · subst hqs
        obtain ⟨L₁, ho₁, hcov₁⟩ := cclsLatticeOf_covers_of_get hinv hget
        unfold cclsGet cclsUnify
        rw [ho₁]
        cases ho₂ : cclsLatticeOf st t' with
        | none =>
          dsimp only
          cases (st.direct.filter _).lookup (simPrune pre X) with
          | some _ => rfl
          | none => exact cclLookupLattice_append_isSome_of_mem (List.mem_singleton_self _) hcov₁
        | some L₂ =>
          dsimp only
          cases (st.direct.filter _).lookup (simPrune pre X) with
          | some _ => rfl
          | none =>
            exact cclLookupLattice_append_isSome_of_mem (List.mem_singleton_self _)
              (ConvexLattice.covers_merge_of_left L₁ L₂ hcov₁)
      · by_cases hqt : q = t'
        · subst hqt
          obtain ⟨L₂, ho₂, hcov₂⟩ := cclsLatticeOf_covers_of_get hinv hget
          unfold cclsGet cclsUnify
          rw [ho₂]
          cases ho₁ : cclsLatticeOf st s' with
          | none =>
            dsimp only
            cases (st.direct.filter _).lookup (simPrune pre X) with
            | some _ => rfl
            | none => exact cclLookupLattice_append_isSome_of_mem (List.mem_singleton_self _) hcov₂
          | some L₁ =>
            dsimp only
            cases (st.direct.filter _).lookup (simPrune pre X) with
            | some _ => rfl
            | none =>
              exact cclLookupLattice_append_isSome_of_mem (List.mem_singleton_self _)
                (ConvexLattice.covers_merge_of_right L₁ L₂ hcov₂)
        · rw [cclsGet_unify_of_ne hqs hqt hget]
          rfl
  put_preserves_get {st _ _ M n' X q} _ hnone _ hget := by
    change cclsGet pre st M = none at hnone
    change cclsGet pre st X = some q at hget
    have hne : simPrune pre X ≠ simPrune pre M := by
      intro hEq
      have hsame : cclsGet pre st X = cclsGet pre st M := by
        unfold cclsGet
        rw [hEq]
      rw [hsame, hnone] at hget
      cases hget
    change cclsGet pre (cclsPut pre st M n') X = some q
    unfold cclsGet at hget ⊢
    unfold cclsPut
    dsimp only at hget ⊢
    split_ifs
    · dsimp only
      rw [lookup_cons_ne'' st.direct n' hne]
      exact hget
    · dsimp only
      rw [lookup_cons_ne'' st.direct n' hne]
      cases hdir : st.direct.lookup (simPrune pre X) with
      | some q' =>
        rw [hdir] at hget
        exact hget
      | none =>
        rw [hdir] at hget
        exact cclLookupLattice_append_of_some hget
  unify_preserves_other {st _ _ s' t' X q} _ _ _ _ _ hqs hqt hget :=
    cclsGet_unify_of_ne hqs hqt hget

/-- **OTF-CCLS (`OTF-S`) Termination and Correctness Corollary** (`main.tex:454-482`):
Algorithm 1 with `cclsRegistry pre` and any threshold predicate terminates in at most `2 ^ |S|`
iterations with a reachable, total, language-equivalent DFA. -/
theorem otf_ccls_terminates_and_correct [Fintype S] [Fintype α]
    {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A pre) (thresh : ThresholdPred α) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let fin := otfRun A (cclsRegistry pre) thresh alphabet
    fin.queue = [] ∧
    fin.steps ≤ 2 ^ Fintype.card S ∧
    ∃ (hwf : fin.dfa.WellFormed) (htot : fin.dfa.states ⊆ fin.dfa.explored),
      (∀ q ∈ fin.dfa.states, fin.dfa.Reachable q) ∧
      language (fin.dfa.toDAFinAcc hwf htot) = language A :=
  otfRun_terminates_and_correct A (cclsRegistry pre) thresh (cclsRegistrySpec hpo) alphabet hα

/-- **Strict `PUT`-Coverage Gain of CCLS over CCL** (`main.tex:470-472`):
after a single `PUT(Q, q)` on an empty registry with no `UNIFY` calls, whenever `X` satisfies
`Q_p ⊆ X ⊆ Q_s` and `X ≠ Q`, CCLS already resolves `GET(X) = some q` while CCL returns `none`. -/
theorem ccls_strictly_stronger_put_coverage [Fintype S] {A : NA.FinAcc S α} {pre : S → S → Prop}
    [DecidableRel pre] (hpo : IsSimPartialOrder A pre) {Q X : Finset S} {q : ℕ}
    (h₁ : simPrune pre Q ⊆ X) (h₂ : X ⊆ simSaturate pre Q) (hne : X ≠ Q) :
    (cclsRegistry pre).get ((cclsRegistry pre).put (cclsRegistry pre).init Q q) X = some q ∧
    (cclRegistry S).get ((cclRegistry S).put (cclRegistry S).init Q q) X = none := by
  have hQne : simPrune pre Q ≠ simSaturate pre Q := by
    intro hEq
    have hXsub : X ⊆ simPrune pre Q := hEq ▸ h₂
    have hXeq : X = simPrune pre Q := Finset.Subset.antisymm hXsub h₁
    have hQsub : Q ⊆ simPrune pre Q := hEq ▸ subset_simSaturate hpo Q
    have hQeq : Q = simPrune pre Q := Finset.Subset.antisymm hQsub (simPrune_subset pre Q)
    exact hne (hXeq.trans hQeq.symm)
  have hMs_eq : simPrune pre Q ∪ simSaturate pre Q = simSaturate pre Q :=
    Finset.union_eq_right.mpr (simPrune_subset_simSaturate hpo Q)
  have hQne' : simPrune pre Q ≠ simPrune pre Q ∪ simSaturate pre Q := by
    rwa [hMs_eq]
  have hXp_sub : simPrune pre Q ⊆ simPrune pre X := by
    intro a ha
    have ha' := mem_simPrune_iff.mp ha
    refine mem_simPrune_iff.mpr ⟨h₁ ha, ?_⟩
    intro y hy hya
    obtain ⟨z, hzQ, hyz⟩ := mem_simSaturate_iff.mp (h₂ hy)
    have hza : z = a := ha'.2 z hzQ (hpo.trans hya hyz)
    subst hza
    exact hpo.antisymm hyz hya
  have hXp_top : simPrune pre X ⊆ simSaturate pre Q :=
    (simPrune_subset pre X).trans h₂
  constructor
  · change cclsGet pre (cclsPut pre { direct := [], lattices := [] } Q q) X = some q
    unfold cclsGet cclsPut
    dsimp only
    simp only [hQne', ↓reduceIte]
    cases hdir : ([(simPrune pre Q, q)] : List (Finset S × ℕ)).lookup (simPrune pre X) with
    | some q' =>
      have hmem := mem_of_lookup_eq_some'' hdir
      rcases List.mem_singleton.mp hmem with hEq
      exact congrArg some (Prod.mk.inj hEq).2
    | none =>
      have hcov : (ConvexLattice.interval (simPrune pre Q)
          (simPrune pre Q ∪ simSaturate pre Q) Finset.subset_union_left).covers
          (simPrune pre X) := by
        rw [ConvexLattice.covers_interval_iff, hMs_eq]
        exact ⟨hXp_sub, hXp_top⟩
      rw [List.nil_append]
      exact cclLookupLattice_cons_of_covers hcov
  · change cclGet (cclPut { singletons := [], lattices := [] } Q q) X = none
    rw [cclGet_put_ne _ q hne, cclGet_empty]

end CCLSRegistry

/-- **OTF-CCLS (`OTF-S`) Canonization Corollary** (`main.tex:362-363, 454-482`):
Algorithm 1 with `cclsRegistry pre` followed by final minimization yields a canonical minimal
DFA. -/
theorem otf_ccls_canonize_isMinimal {S α : Type} [Fintype S] [DecidableEq S] [Fintype α]
    {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A pre) (thresh : ThresholdPred α) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let D := (otfRun A (cclsRegistry pre) thresh alphabet).dfa
    ∃ (hwf' : (D.minimize).1.WellFormed)
      (htot' : (D.minimize).1.states ⊆ (D.minimize).1.explored),
      ((D.minimize).1.toDAFinAcc hwf' htot').IsMinimalAutomaton (language A) :=
  otfCanonize_isMinimal A (cclsRegistry pre) thresh (cclsRegistrySpec hpo) alphabet hα

section LiteralUnorderedCCLS

variable {S α : Type*} [Fintype S] [DecidableEq S]

/-- Literal `PUT(Q, q)` following `main.tex:470`: stores a singleton entry ONLY when `Q_p = Q_s`,
and otherwise stores the interval lattice `[Q_p, Q_s]` directly in `lattices` without entering
`singletons`. -/
@[expose]
def cclsPutUnordered (pre : S → S → Prop) [DecidableRel pre] (st : CCLState S)
    (Q : Finset S) (q : ℕ) : CCLState S :=
  let Qp := simPrune pre Q
  let Qs := Qp ∪ simSaturate pre Q
  if Qp = Qs then
    { singletons := (Qp, q) :: st.singletons, lattices := st.lattices }
  else
    { singletons := st.singletons
      lattices := st.lattices ++ [(q, ConvexLattice.interval Qp Qs Finset.subset_union_left)] }

/-- Literal unordered-set `UNIFY(s', t')` (`main.tex:439, 475, 478`): prepends the newly merged
lattice to the front of `lattices`, modeling arbitrary traversal order over the set of lattices. -/
@[expose]
def cclsUnifyPrepend (st : CCLState S) (s' t' : ℕ) : CCLState S :=
  let sing' := st.singletons.filter (fun p ↦ decide (p.2 ≠ s' ∧ p.2 ≠ t'))
  let lats' := st.lattices.filter (fun p ↦ decide (p.1 ≠ s' ∧ p.1 ≠ t'))
  match cclLatticeOf st s', cclLatticeOf st t' with
  | some L₁, some L₂ => { singletons := sing', lattices := (s', L₁.merge L₂) :: lats' }
  | some L₁, none => { singletons := sing', lattices := (s', L₁) :: lats' }
  | none, some L₂ => { singletons := sing', lattices := (s', L₂) :: lats' }
  | none, none => { singletons := sing', lattices := lats' }

/-- Literal `GET(Q)` for `cclsRegistryUnordered`: prunes `Q` to `Q_p` and queries `cclGet`. -/
@[expose]
def cclsGetUnordered (pre : S → S → Prop) [DecidableRel pre] (st : CCLState S)
    (Q : Finset S) : Option ℕ :=
  cclGet st (simPrune pre Q)

/-- Literal unordered-scan CCLS registry (`main.tex:470, 475, 478`).
Satisfies `RegistrySpec` (and hence is 100% sound under `otfRunPaired`), while failing
`RegistryBindingPreserving` when a merged lattice is scanned ahead of an unexplored multi-element
lattice (witnessed concretely in `Counterexample.lean`). -/
@[expose]
def cclsRegistryUnordered (pre : S → S → Prop) [DecidableRel pre] : EquivalenceRegistry S where
  State := CCLState S
  init := { singletons := [], lattices := [] }
  get := cclsGetUnordered pre
  put := cclsPutUnordered pre
  unify := cclsUnifyPrepend

/-- Initial state of `cclsRegistryUnordered`. -/
theorem cclsRegistryUnordered_init (pre : S → S → Prop) [DecidableRel pre] :
    (cclsRegistryUnordered pre).init = { singletons := [], lattices := [] } := rfl

/-- `get` projection of `cclsRegistryUnordered`. -/
theorem cclsRegistryUnordered_get (pre : S → S → Prop) [DecidableRel pre]
    (st : CCLState S) (Q : Finset S) :
    (cclsRegistryUnordered pre).get st Q = cclsGetUnordered pre st Q := rfl

/-- `put` projection of `cclsRegistryUnordered`. -/
theorem cclsRegistryUnordered_put (pre : S → S → Prop) [DecidableRel pre]
    (st : CCLState S) (Q : Finset S) (q : ℕ) :
    (cclsRegistryUnordered pre).put st Q q = cclsPutUnordered pre st Q q := rfl

/-- `unify` projection of `cclsRegistryUnordered`. -/
theorem cclsRegistryUnordered_unify (pre : S → S → Prop) [DecidableRel pre]
    (st : CCLState S) (s' t' : ℕ) :
    (cclsRegistryUnordered pre).unify st s' t' = cclsUnifyPrepend st s' t' := rfl

/-- `cclsRegistryUnordered pre` satisfies the full `RegistrySpec` interface for every NFA `A` and
simulation partial order `pre`. -/
def cclsRegistryUnorderedSpec {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A pre) :
    RegistrySpec A (cclsRegistryUnordered pre) where
  Inv (st : CCLState S) active lang := CCLInv A st active lang
  init_inv _ := ⟨List.nodup_nil, fun _ h ↦ (List.not_mem_nil h).elim,
    fun _ h ↦ (List.not_mem_nil h).elim⟩
  get_sound {st active lang M q} hinv hget := by
    change cclGet st (simPrune pre M) = some q at hget
    cases hsing : st.singletons.lookup (simPrune pre M) with
    | some q' =>
      rw [cclGet_eq_of_lookup_some hsing] at hget
      simp only [Option.some.injEq] at hget
      rcases hget with rfl
      obtain ⟨hact, hlang⟩ := hinv.singletons_sound (simPrune pre M, q')
        (mem_of_lookup_eq_some'' hsing)
      exact ⟨hact, (metastateLang_simPrune hpo M).symm.trans hlang⟩
    | none =>
      rw [cclGet_eq_of_lookup_none hsing] at hget
      obtain ⟨L, hfind⟩ := cclLookupLattice_eq_some_iff.mp hget
      obtain ⟨hact, hsound⟩ := hinv.lattices_sound (q, L) (List.mem_of_find?_eq_some hfind)
      have hpred := find?_pred_of_eq_some' hfind
      have hcov : L.covers (simPrune pre M) := of_decide_eq_true hpred
      exact ⟨hact, (metastateLang_simPrune hpo M).symm.trans (hsound.metastateLang_eq hcov)⟩
  put_inv {st active lang M n'} hinv _ hfresh := by
    let Mp := simPrune pre M
    let Ms := Mp ∪ simSaturate pre M
    have hMs_eq : Ms = simSaturate pre M :=
      Finset.union_eq_right.mpr (simPrune_subset_simSaturate hpo M)
    have hn'_not : n' ∉ st.singletons.map Prod.snd ++ st.lattices.map Prod.fst := by
      intro hmem
      rcases List.mem_append.mp hmem with hs | hl
      · rcases List.mem_map.mp hs with ⟨p, hp, hp2⟩
        exact hfresh (hp2 ▸ (hinv.singletons_sound p hp).1)
      · rcases List.mem_map.mp hl with ⟨p, hp, hp1⟩
        exact hfresh (hp1 ▸ (hinv.lattices_sound p hp).1)
    have hsing_old : ∀ p ∈ st.singletons, p.2 ∈ insert n' active ∧
        metastateLang A (p.1 : Set S) =
          Function.update lang n' (metastateLang A (M : Set S)) p.2 := by
      intro p hp
      obtain ⟨hact, hlp⟩ := hinv.singletons_sound p hp
      have hne : p.2 ≠ n' := fun hEq ↦ hfresh (hEq ▸ hact)
      exact ⟨Finset.mem_insert_of_mem hact, hlp.trans (Function.update_of_ne hne _ _).symm⟩
    have hlat_old : ∀ p ∈ st.lattices, p.1 ∈ insert n' active ∧
        p.2.IsLangSound A (Function.update lang n' (metastateLang A (M : Set S)) p.1) := by
      intro p hp
      obtain ⟨hact, hsound⟩ := hinv.lattices_sound p hp
      have hne : p.1 ≠ n' := fun hEq ↦ hfresh (hEq ▸ hact)
      exact ⟨Finset.mem_insert_of_mem hact, by rwa [Function.update_of_ne hne]⟩
    change CCLInv A (cclsPutUnordered pre st M n') (insert n' active) _
    unfold cclsPutUnordered
    dsimp only
    split_ifs
    · refine ⟨List.nodup_cons.mpr ⟨hn'_not, hinv.ids_nodup⟩, ?_, hlat_old⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hps
      · dsimp only
        rw [Function.update_self]
        exact ⟨Finset.mem_insert_self .., metastateLang_simPrune hpo M⟩
      · exact hsing_old p hps
    · refine ⟨?_, hsing_old, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
        exact List.nodup_append.mpr ⟨hinv.ids_nodup, List.nodup_singleton n',
          fun a ha b hb hEq ↦ hn'_not (List.mem_singleton.mp hb ▸ hEq ▸ ha)⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hlat_old p h1
        · rcases List.mem_singleton.mp h2 with rfl
          refine ⟨Finset.mem_insert_self .., ?_, ?_⟩
          · intro m hm
            rw [Function.update_self]
            have hm' : m = Mp := Finset.mem_singleton.mp hm
            exact hm' ▸ metastateLang_simPrune hpo M
          · rw [Function.update_self]
            change metastateLang A (Ms : Set S) = metastateLang A (M : Set S)
            rw [hMs_eq]
            exact metastateLang_simSaturate hpo M
  put_get_self {st _ _ M n'} _ hnone _ := by
    let st0 : CCLState S := st
    change cclGet st0 (simPrune pre M) = none at hnone
    change cclGet (cclsPutUnordered pre st0 M n') (simPrune pre M) = some n'
    unfold cclsPutUnordered
    dsimp only
    split_ifs
    · exact cclGet_eq_of_lookup_some (lookup_cons_self'' st0.singletons (simPrune pre M) n')
    · cases hsing : st0.singletons.lookup (simPrune pre M) with
      | some _ => rw [cclGet_eq_of_lookup_some hsing] at hnone; cases hnone
      | none =>
        rw [cclGet_eq_of_lookup_none hsing] at hnone
        rw [cclGet_eq_of_lookup_none (by exact hsing), cclLookupLattice_append_of_none hnone]
        have hcov : (ConvexLattice.interval (simPrune pre M)
            (simPrune pre M ∪ simSaturate pre M) Finset.subset_union_left).covers
            (simPrune pre M) :=
          (ConvexLattice.covers_interval_iff ..).mpr ⟨Finset.Subset.rfl, Finset.subset_union_left⟩
        exact cclLookupLattice_cons_of_covers hcov
  put_covers_mono {st _ _ M n' X} _ hnone _ hsome := by
    let st0 : CCLState S := st
    change cclGet st0 (simPrune pre M) = none at hnone
    change (cclGet st0 (simPrune pre X)).isSome = true at hsome
    have hne : simPrune pre X ≠ simPrune pre M := by
      intro hEq
      rw [hEq, hnone] at hsome
      cases hsome
    change (cclGet (cclsPutUnordered pre st0 M n') (simPrune pre X)).isSome = true
    unfold cclsPutUnordered
    dsimp only
    split_ifs
    · cases hsing : st0.singletons.lookup (simPrune pre X) with
      | some q =>
        rw [cclGet_eq_of_lookup_some
          (by dsimp only; rw [lookup_cons_ne'' st0.singletons n' hne, hsing])]
        rfl
      | none =>
        rw [cclGet_eq_of_lookup_none hsing] at hsome
        rw [cclGet_eq_of_lookup_none
          (by dsimp only; rw [lookup_cons_ne'' st0.singletons n' hne, hsing])]
        exact hsome
    · cases hsing : st0.singletons.lookup (simPrune pre X) with
      | some _ => rw [cclGet_eq_of_lookup_some (by exact hsing)]; rfl
      | none =>
        rw [cclGet_eq_of_lookup_none hsing] at hsome
        rw [cclGet_eq_of_lookup_none (by exact hsing)]
        cases hl : cclLookupLattice st0.lattices (simPrune pre X) with
        | none => rw [hl] at hsome; cases hsome
        | some _ => rw [cclLookupLattice_append_of_some hl]; rfl
  unify_inv {st active lang s' t'} hinv hs _ hne hlang := by
    let P₁ : ℕ → Bool := fun v ↦ decide (v ≠ s' ∧ v ≠ t')
    let sing' := st.singletons.filter (fun p ↦ P₁ p.2)
    let lats' := st.lattices.filter (fun p ↦ P₁ p.1)
    have hnd_base : (sing'.map Prod.snd ++ lats'.map Prod.fst).Nodup := by
      have hsplit := List.nodup_append.mp hinv.ids_nodup
      refine List.nodup_append.mpr ⟨nodup_map_filter' hsplit.1, nodup_map_filter' hsplit.2.1, ?_⟩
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
        CCLInv A { singletons := sing', lattices := (s', L) :: lats' } (active.erase t') lang := by
      intro L hL
      refine ⟨?_, hsing'_sound, ?_⟩
      · have hsplit := List.nodup_append.mp hnd_base
        refine List.nodup_append.mpr ⟨hsplit.1, List.nodup_cons.mpr ⟨?_, hsplit.2.1⟩, ?_⟩
        · exact fun hs' ↦ hs'_not (List.mem_append_right _ hs')
        · intro a ha b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact fun hEq ↦ hs'_not (List.mem_append_left _ (hEq ▸ ha))
          · exact hsplit.2.2 a ha b hb'
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | h2
        · exact ⟨Finset.mem_erase.mpr ⟨hne, hs⟩, hL⟩
        · exact hlats'_sound p h2
    change CCLInv A (cclsUnifyPrepend st s' t') (active.erase t') lang
    unfold cclsUnifyPrepend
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
    change (cclGet st (simPrune pre X)).isSome = true at hsome
    let Xp := simPrune pre X
    cases hget : cclGet st Xp with
    | none => rw [hget] at hsome; cases hsome
    | some q =>
      change (cclGet (cclsUnifyPrepend st s' t') Xp).isSome = true
      by_cases hqs : q = s'
      · subst hqs
        obtain ⟨L₁, ho₁, hcov₁⟩ := cclLatticeOf_covers_of_get hinv hget
        unfold cclsUnifyPrepend
        rw [ho₁]
        cases ho₂ : cclLatticeOf st t' with
        | none =>
          dsimp only
          cases hd : (st.singletons.filter _).lookup Xp with
          | some _ => rw [cclGet_eq_of_lookup_some hd]; rfl
          | none => rw [cclGet_eq_of_lookup_none hd, cclLookupLattice_cons_of_covers hcov₁]; rfl
        | some L₂ =>
          dsimp only
          cases hd : (st.singletons.filter _).lookup Xp with
          | some _ => rw [cclGet_eq_of_lookup_some hd]; rfl
          | none =>
            rw [cclGet_eq_of_lookup_none hd,
              cclLookupLattice_cons_of_covers (ConvexLattice.covers_merge_of_left L₁ L₂ hcov₁)]
            rfl
      · by_cases hqt : q = t'
        · subst hqt
          obtain ⟨L₂, ho₂, hcov₂⟩ := cclLatticeOf_covers_of_get hinv hget
          unfold cclsUnifyPrepend
          rw [ho₂]
          cases ho₁ : cclLatticeOf st s' with
          | none =>
            dsimp only
            cases hd : (st.singletons.filter _).lookup Xp with
            | some _ => rw [cclGet_eq_of_lookup_some hd]; rfl
            | none => rw [cclGet_eq_of_lookup_none hd, cclLookupLattice_cons_of_covers hcov₂]; rfl
          | some L₁ =>
            dsimp only
            cases hd : (st.singletons.filter _).lookup Xp with
            | some _ => rw [cclGet_eq_of_lookup_some hd]; rfl
            | none =>
              rw [cclGet_eq_of_lookup_none hd,
                cclLookupLattice_cons_of_covers (ConvexLattice.covers_merge_of_right L₁ L₂ hcov₂)]
              rfl
        · let P₁ : ℕ → Bool := fun v ↦ decide (v ≠ s' ∧ v ≠ t')
          have hPq : P₁ q = true := decide_eq_true ⟨hqs, hqt⟩
          have hunify_sing : (cclsUnifyPrepend st s' t').singletons =
              st.singletons.filter (fun p ↦ P₁ p.2) := by
            unfold cclsUnifyPrepend
            cases cclLatticeOf st s' <;> cases cclLatticeOf st t' <;> rfl
          have hunify_lat : ∃ preL, (cclsUnifyPrepend st s' t').lattices =
              preL ++ st.lattices.filter (fun p ↦ P₁ p.1) := by
            unfold cclsUnifyPrepend
            cases cclLatticeOf st s' <;> cases cclLatticeOf st t'
            · exact ⟨[], rfl⟩
            · exact ⟨[_], rfl⟩
            · exact ⟨[_], rfl⟩
            · exact ⟨[_], rfl⟩
          cases hsing : st.singletons.lookup Xp with
          | some q' =>
            rw [cclGet_eq_of_lookup_some hsing] at hget
            simp only [Option.some.injEq] at hget
            rcases hget with rfl
            rw [cclGet_eq_of_lookup_some
              (by rw [hunify_sing]; exact lookup_filter_snd_preserve' hsing hPq)]
            rfl
          | none =>
            rw [cclGet_eq_of_lookup_none hsing] at hget
            have hsing' : (cclsUnifyPrepend st s' t').singletons.lookup Xp = none := by
              rw [hunify_sing]
              exact lookup_filter_none' hsing
            rw [cclGet_eq_of_lookup_none hsing']
            obtain ⟨preL, hlats⟩ := hunify_lat
            rw [hlats]
            obtain ⟨L, hfind⟩ := cclLookupLattice_eq_some_iff.mp hget
            have hmem : (q, L) ∈ st.lattices.filter (fun x ↦ P₁ x.1) :=
              List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hfind, hPq⟩
            have hpred := find?_pred_of_eq_some' hfind
            exact cclLookupLattice_append_isSome_of_mem hmem (of_decide_eq_true hpred)

/-- **Worklist-Paired Soundness for Unordered-Scan CCLS**:
running `otfRunPaired` with the literal unordered-scan `cclsRegistryUnordered` terminates in at
most `2 ^ |S|` iterations and preserves language equivalence unconditionally. -/
theorem otfPaired_cclsUnordered_terminates_and_correct [Fintype α]
    {A : NA.FinAcc S α} {pre : S → S → Prop} [DecidableRel pre]
    (hpo : IsSimPartialOrder A pre) (thresh : ThresholdPred α) (alphabet : List α)
    (hα : ∀ i : α, i ∈ alphabet) :
    let fin := otfRunPaired A (cclsRegistryUnordered pre) thresh alphabet
    fin.queue = [] ∧
    fin.steps ≤ 2 ^ Fintype.card S ∧
    ∃ (hwf : fin.dfa.WellFormed) (htot : fin.dfa.states ⊆ fin.dfa.explored),
      language (fin.dfa.toDAFinAcc hwf htot) = language A :=
  otfRunPaired_terminates_and_correct A (cclsRegistryUnordered pre) thresh
    (cclsRegistryUnorderedSpec hpo) alphabet hα

end LiteralUnorderedCCLS

end Papers.arxiv_2505_10319
