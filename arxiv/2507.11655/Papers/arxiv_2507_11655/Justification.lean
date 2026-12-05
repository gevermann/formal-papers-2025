module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Supratik Chakraborty,
   Kuldeep S Meel, "Counting Answer Sets of Disjunctive Answer Set Programs", arXiv:2507.11655,
   https://arxiv.org/abs/2507.11655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11655.Defs
import Mathlib.Data.Finset.Card

/-!
# Loop Atoms, Clark Completion Soundness, and Justification (Section 3.1)

This module proves:
* Graph-theoretic and algorithmic characterizations of loop atoms `LA(P)`
  (`isLoopAtom_iff_transGen_self`, `isLoopAtomBool_eq_true_iff`, `mem_loopAtoms_iff`).
* Soundness of Clark completion for disjunctive answer sets
  (`eval_clarkCompletion_of_isAnswerSet`, Lee–Lifschitz 2003, cited in Section 2).
* Proposition 1 (`proposition_justification_all_atoms`, `main.tex` `prop:justification_all_atoms`).
* Proposition 2 (`proposition_justification_loop_atoms`, `main.tex`
  `prop:justification_loop_atoms`).
* Lemma 1 (`lemma_cyclic_atom_suffices`, `main.tex` `lemma:cyclic_atom_suffices`): under
  `τ_M ⊨ Comp(P)`, checking justification of loop atoms suffices to detect any unjustified atom.
* Fages' theorem for tight disjunctive programs
  (`isAnswerSet_iff_eval_clarkCompletion_of_isTight`).
-/

public section

namespace Papers.arxiv_2507_11655

open Cslib.Logic.PL

namespace Program

variable {V : Type*}

/-! ### Dependency Graph and Loop Atom Characterizations -/

/-- Both endpoints of a positive dependency edge belong to `P.atoms`. -/
theorem mem_atoms_of_depGraph_adj [DecidableEq V] {P : Program V} {y x : V}
    (h : P.depGraph.Adj y x) : y ∈ P.atoms ∧ x ∈ P.atoms := by
  obtain ⟨r, hr, hy, hx⟩ := h
  exact ⟨mem_atoms.mpr ⟨r, hr, Or.inl hy⟩, mem_atoms.mpr ⟨r, hr, Or.inr (Or.inl hx)⟩⟩

private theorem transGen_in_scc [DecidableEq V] {P : Program V} {x : V} {L : Finset V}
    (hL : ∀ z, z ∈ L ↔ z ∈ P.atoms ∧
      Relation.ReflTransGen P.depGraph.Adj x z ∧ Relation.ReflTransGen P.depGraph.Adj z x)
    {a b : V} (hab : Relation.TransGen P.depGraph.Adj a b)
    (hxa : Relation.ReflTransGen P.depGraph.Adj x a)
    (hbx : Relation.ReflTransGen P.depGraph.Adj b x) :
    Relation.TransGen (fun u v => u ∈ L ∧ v ∈ L ∧ P.depGraph.Adj u v) a b := by
  induction hab with
  | @single b' hstep =>
    have ⟨haAt, hbAt⟩ := mem_atoms_of_depGraph_adj hstep
    have haL : a ∈ L := (hL a).mpr ⟨haAt, hxa, Relation.ReflTransGen.head hstep hbx⟩
    have hbL : b' ∈ L := (hL b').mpr ⟨hbAt, Relation.ReflTransGen.tail hxa hstep, hbx⟩
    exact Relation.TransGen.single ⟨haL, hbL, hstep⟩
  | @tail c d hac hcd ih =>
    have ⟨hcAt, hdAt⟩ := mem_atoms_of_depGraph_adj hcd
    have hcx : Relation.ReflTransGen P.depGraph.Adj c x :=
      Relation.ReflTransGen.head hcd hbx
    have hxc : Relation.ReflTransGen P.depGraph.Adj x c :=
      hxa.trans hac.to_reflTransGen
    have hcL : c ∈ L := (hL c).mpr ⟨hcAt, hxc, hcx⟩
    have hdL : d ∈ L := (hL d).mpr ⟨hdAt, hxc.tail hcd, hbx⟩
    exact Relation.TransGen.tail (ih hcx) ⟨hcL, hdL, hcd⟩

/-- An atom `x` is a loop atom of `P` iff `x` lies on a nonempty directed cycle in `DG(P)`. -/
theorem isLoopAtom_iff_transGen_self [DecidableEq V] {P : Program V} {x : V} :
    P.IsLoopAtom x ↔ Relation.TransGen P.depGraph.Adj x x := by
  classical
  constructor
  · rintro ⟨L, hL, hx⟩
    have hmono : ∀ a b,
        Relation.TransGen (fun u v => u ∈ L ∧ v ∈ L ∧ P.depGraph.Adj u v) a b →
        Relation.TransGen P.depGraph.Adj a b := by
      intro a b hab
      induction hab with
      | single h => exact Relation.TransGen.single h.2.2
      | tail _ h ih => exact Relation.TransGen.tail ih h.2.2
    exact hmono x x (hL.2.2 x hx x hx)
  · intro hcyc
    let L : Finset V := P.atoms.filter fun z =>
      Relation.ReflTransGen P.depGraph.Adj x z ∧ Relation.ReflTransGen P.depGraph.Adj z x
    have hLmem : ∀ z, z ∈ L ↔ z ∈ P.atoms ∧
        Relation.ReflTransGen P.depGraph.Adj x z ∧ Relation.ReflTransGen P.depGraph.Adj z x := by
      intro z
      simp only [L, Finset.mem_filter]
    have hxAt : x ∈ P.atoms := by
      cases hcyc with
      | single h => exact (mem_atoms_of_depGraph_adj h).1
      | tail _ h => exact (mem_atoms_of_depGraph_adj h).2
    have hxL : x ∈ L := (hLmem x).mpr
      ⟨hxAt, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    refine ⟨L, ⟨⟨x, hxL⟩, Finset.filter_subset _ _, fun u hu v hv => ?_⟩, hxL⟩
    have huP := ((hLmem u).mp hu).2
    have hvP := ((hLmem v).mp hv).2
    have huv : Relation.TransGen P.depGraph.Adj u v :=
      (Relation.TransGen.trans_right huP.2 hcyc).trans_left hvP.1
    exact transGen_in_scc hLmem huv huP.1 hvP.2

/-- Bounded-length positive path predicate in `DG(P)` (`k + 1` or fewer edges). -/
private def HasBoundedPath (P : Program V) : ℕ → V → V → Prop
  | 0, u, v => P.depGraph.Adj u v
  | k + 1, u, v => HasBoundedPath P k u v ∨ ∃ w, HasBoundedPath P k u w ∧ P.depGraph.Adj w v

private theorem hasBoundedPath_mono {P : Program V} {k₁ k₂ : ℕ} {u v : V}
    (h : HasBoundedPath P k₁ u v) (hle : k₁ ≤ k₂) : HasBoundedPath P k₂ u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem hasBoundedPath_cons {P : Program V} {k : ℕ} {u w v : V}
    (huw : P.depGraph.Adj u w) (hwv : HasBoundedPath P k w v) :
    HasBoundedPath P (k + 1) u v := by
  induction k generalizing v with
  | zero => exact Or.inr ⟨w, huw, hwv⟩
  | succ k ih =>
    rcases hwv with hlt | ⟨z, hkz, hzv⟩
    · exact Or.inl (ih hlt)
    · exact Or.inr ⟨z, ih hkz, hzv⟩

private theorem transGen_of_hasBoundedPath {P : Program V} {k : ℕ} {u v : V}
    (h : HasBoundedPath P k u v) : Relation.TransGen P.depGraph.Adj u v := by
  induction k generalizing v with
  | zero => exact Relation.TransGen.single h
  | succ k ih =>
    rcases h with h | ⟨w, hw, hwv⟩
    · exact ih h
    · exact Relation.TransGen.tail (ih hw) hwv

/-- Intermediate-vertex path predicate `IsPosPath P u v p`: there is a nonempty path from `u` to
`v` whose internal vertices are `p`. -/
private def IsPosPath (P : Program V) : V → V → List V → Prop
  | u, v, [] => P.depGraph.Adj u v
  | u, v, w :: ws => P.depGraph.Adj u w ∧ IsPosPath P w v ws

private theorem isPosPath_append {P : Program V} {u v w : V} {p q : List V}
    (hp : IsPosPath P u w p) (hq : IsPosPath P w v q) :
    IsPosPath P u v (p ++ w :: q) := by
  induction p generalizing u with
  | nil => exact ⟨hp, hq⟩
  | cons a rest ih => exact ⟨hp.1, ih hp.2⟩

private theorem isPosPath_append_inv {P : Program V} {u v z : V} {p q : List V}
    (h : IsPosPath P u v (p ++ z :: q)) :
    IsPosPath P u z p ∧ IsPosPath P z v q := by
  induction p generalizing u with
  | nil => exact h
  | cons a rest ih =>
    have ⟨h1, h2⟩ := ih h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

private theorem exists_isPosPath_of_transGen {P : Program V} {u v : V}
    (h : Relation.TransGen P.depGraph.Adj u v) : ∃ p : List V, IsPosPath P u v p := by
  induction h with
  | single hstep => exact ⟨[], hstep⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p ++ [b], isPosPath_append hp hbc⟩

private theorem hasBoundedPath_of_isPosPath {P : Program V} {u v : V} {p : List V}
    (h : IsPosPath P u v p) : HasBoundedPath P p.length u v := by
  induction p generalizing u with
  | nil => exact h
  | cons w ws ih => exact hasBoundedPath_cons h.1 (ih h.2)

private theorem mem_atoms_of_mem_isPosPath [DecidableEq V] {P : Program V} {u v : V} {p : List V}
    (h : IsPosPath P u v p) : ∀ z ∈ p, z ∈ P.atoms := by
  induction p generalizing u with
  | nil => intro z hz; simp at hz
  | cons w ws ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hws
    · exact (mem_atoms_of_depGraph_adj h.1).2
    · exact ih h.2 z hws

private theorem exists_nodup_isPosPath {P : Program V} {u v : V} {p : List V}
    (hp : IsPosPath P u v p) : ∃ q : List V, q.Nodup ∧ IsPosPath P u v q := by
  classical
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hnd : p.Nodup
    · exact ⟨p, hnd, hp⟩
    · have hex : ∃ p₁ z p₂ p₃, p = p₁ ++ z :: (p₂ ++ z :: p₃) := by
        clear hp hn ih
        induction p with
        | nil => exact absurd List.nodup_nil hnd
        | cons a rest ihr =>
          rw [List.nodup_cons] at hnd
          push Not at hnd
          by_cases ha : a ∈ rest
          · obtain ⟨p₂, p₃, hrest⟩ := List.append_of_mem ha
            exact ⟨[], a, p₂, p₃, by simp [hrest]⟩
          · obtain ⟨p₁, z, p₂, p₃, hrest⟩ := ihr (hnd ha)
            exact ⟨a :: p₁, z, p₂, p₃, by simp [hrest]⟩
      obtain ⟨p₁, z, p₂, p₃, rfl⟩ := hex
      have ⟨h1, h23⟩ := isPosPath_append_inv hp
      have ⟨_, h3⟩ := isPosPath_append_inv h23
      have hshort : IsPosPath P u v (p₁ ++ z :: p₃) := isPosPath_append h1 h3
      have hlen : (p₁ ++ z :: p₃).length < n := by
        subst hn
        simp
        omega
      exact ih _ hlen hshort rfl

private theorem hasBoundedPath_atomList_length_of_transGen [DecidableEq V] {P : Program V}
    {u v : V} (h : Relation.TransGen P.depGraph.Adj u v) :
    HasBoundedPath P P.atomList.length u v := by
  obtain ⟨p, hp⟩ := exists_isPosPath_of_transGen h
  obtain ⟨q, hqnd, hqp⟩ := exists_nodup_isPosPath hp
  have hsub : q.toFinset ⊆ P.atoms := fun z hz =>
    mem_atoms_of_mem_isPosPath hqp z (List.mem_toFinset.mp hz)
  have hle : q.length ≤ P.atomList.length := by
    calc q.length = q.toFinset.card := (List.toFinset_card_of_nodup hqnd).symm
      _ ≤ P.atoms.card := Finset.card_le_card hsub
      _ = P.atomList.length := List.toFinset_card_of_nodup P.nodup_atomList
  exact hasBoundedPath_mono (hasBoundedPath_of_isPosPath hqp) hle

private theorem length_foldl_stepReached [DecidableEq V] (P : Program V) (vs : List V)
    (start : V) (l : List V) :
    (l.foldl (fun acc _ => P.stepReached vs acc) (P.initReached vs start)).length = vs.length := by
  induction l using List.reverseRecOn with
  | nil => exact P.length_initReached vs start
  | append_singleton l a ih =>
    rw [List.foldl_append]
    exact P.length_stepReached vs _ ih

private theorem getElem_foldl_stepReached_iff [DecidableEq V] (P : Program V) (start : V)
    (l : List V) (j : ℕ) (hj : j < P.atomList.length) :
    (l.foldl (fun acc _ => P.stepReached P.atomList acc)
      (P.initReached P.atomList start))[j]'(by
        rw [length_foldl_stepReached]; exact hj) = true ↔
      HasBoundedPath P l.length start P.atomList[j] := by
  induction l using List.reverseRecOn generalizing j with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, HasBoundedPath]
    rw [getElem_initReached P P.atomList start j hj, adjBool_eq_true_iff]
  | append_singleton l a ih =>
    set vs := P.atomList
    set r := l.foldl (fun acc _ => P.stepReached vs acc) (P.initReached vs start)
    have hrlen : r.length = vs.length := length_foldl_stepReached P vs start l
    have hstep_eq :
        ((l ++ [a]).foldl (fun acc _ => P.stepReached vs acc)
          (P.initReached vs start))[j]'(by rw [length_foldl_stepReached]; exact hj) =
        (P.stepReached vs r)[j]'(by rw [P.length_stepReached vs r hrlen]; exact hj) := by
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, r]
    rw [hstep_eq, getElem_stepReached_eq_true_iff P vs r hrlen j hj, ih j hj]
    simp only [List.length_append, List.length_singleton, HasBoundedPath]
    constructor
    · rintro (hprev | ⟨i, hi, hri, hadj⟩)
      · exact Or.inl hprev
      · exact Or.inr ⟨vs[i], (ih i hi).mp hri, hadj⟩
    · rintro (hprev | ⟨w, hwpath, hwadj⟩)
      · exact Or.inl hprev
      · have hwMem : w ∈ vs := List.mem_toFinset.mp (mem_atoms_of_depGraph_adj hwadj).1
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwMem
        exact Or.inr ⟨i, hi, (ih i hi).mpr hwpath, hwadj⟩

/-- The computable Boolean predicate `P.isLoopAtomBool x` decides loop-atom membership. -/
theorem isLoopAtomBool_eq_true_iff [DecidableEq V] (P : Program V) (x : V) :
    P.isLoopAtomBool x = true ↔ P.IsLoopAtom x := by
  rw [isLoopAtom_iff_transGen_self, isLoopAtomBool_eq_true_iff_zip]
  have hlen : (P.reachAfter P.atomList x).length = P.atomList.length :=
    length_foldl_stepReached P P.atomList x P.atomList
  constructor
  · rintro ⟨⟨y, b⟩, hmem, hyx, hb⟩
    dsimp only at hyx hb
    subst hyx
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨j, hj, heq⟩ := hmem
    have hj' : j < P.atomList.length := by
      rw [List.length_zip, hlen, min_self] at hj
      exact hj
    simp only [List.getElem_zip, Prod.mk.injEq] at heq
    obtain ⟨hjy, hjb⟩ := heq
    have htrue : (P.reachAfter P.atomList y)[j]'(by omega) = true := hjb.trans hb
    have hpath := (getElem_foldl_stepReached_iff P y P.atomList j hj').mp htrue
    rw [hjy] at hpath
    exact transGen_of_hasBoundedPath hpath
  · intro hcyc
    have hxAt : x ∈ P.atoms := by
      cases hcyc with
      | single h => exact (mem_atoms_of_depGraph_adj h).1
      | tail _ h => exact (mem_atoms_of_depGraph_adj h).2
    have hxMem : x ∈ P.atomList := List.mem_toFinset.mp hxAt
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hxMem
    have hjz : j < (P.atomList.zip (P.reachAfter P.atomList x)).length := by
      simp [hlen, hj]
    refine ⟨(P.atomList.zip (P.reachAfter P.atomList x))[j], List.getElem_mem hjz, ?_, ?_⟩
    · simp [hjx]
    · simp only [List.getElem_zip]
      exact (getElem_foldl_stepReached_iff P x P.atomList j hj).mpr
        (hjx.symm ▸ hasBoundedPath_atomList_length_of_transGen hcyc)

/-- Membership in `P.loopAtomList` coincides with `P.IsLoopAtom`. -/
theorem mem_loopAtomList_iff [DecidableEq V] {P : Program V} {x : V} :
    x ∈ P.loopAtomList ↔ P.IsLoopAtom x := by
  rw [mem_loopAtomList_iff_filter, isLoopAtomBool_eq_true_iff]
  exact ⟨fun h => h.2, fun h => by
    obtain ⟨L, hL, hxL⟩ := h
    exact ⟨List.mem_toFinset.mp (hL.2.1 hxL), ⟨L, hL, hxL⟩⟩⟩

/-- Membership in `P.loopAtoms` coincides with `P.IsLoopAtom`. -/
theorem mem_loopAtoms_iff [DecidableEq V] {P : Program V} {x : V} :
    x ∈ P.loopAtoms ↔ P.IsLoopAtom x := by
  rw [mem_loopAtoms_iff_mem_loopAtomList, mem_loopAtomList_iff]

/-- A program is tight iff its set of loop atoms is empty. -/
theorem isTight_iff_loopAtoms_eq_empty [DecidableEq V] (P : Program V) :
    P.IsTight ↔ P.loopAtoms = ∅ := by
  constructor
  · intro htight
    ext x
    simp only [mem_loopAtoms_iff, Finset.notMem_empty, iff_false]
    rintro ⟨L, hL, -⟩
    exact htight L hL
  · intro hempty L hL
    obtain ⟨x, hxL⟩ := hL.1
    have hxLA : x ∈ P.loopAtoms := mem_loopAtoms_iff.mpr ⟨L, hL, hxL⟩
    simp [hempty] at hxLA

/-- For a tight program `P`, `Copy(P)` is the empty formula (Section 3.2). -/
theorem copyCNF_eq_nil_of_isTight [DecidableEq V] {P : Program V} (htight : P.IsTight) :
    P.copyCNF = [] := by
  have hnil : P.loopAtomList = [] := by
    cases h : P.loopAtomList with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hx : x ∈ P.loopAtoms := mem_loopAtoms_iff_mem_loopAtomList.mpr (by simp [h])
      rw [(isTight_iff_loopAtoms_eq_empty P).mp htight] at hx
      exact Finset.notMem_empty x hx
  exact copyCNF_eq_nil_of_loopAtomList_nil hnil

/-! ### Soundness of Clark Completion (Lee–Lifschitz 2003, Section 2) -/

/-- Every answer set of a disjunctive logic program `P` satisfies Clark completion `Comp(P)`. -/
theorem eval_clarkCompletion_of_isAnswerSet [DecidableEq V] {P : Program V} {M : Finset V}
    (hAS : P.IsAnswerSet M) : P.clarkCompletion.eval (tauOf M) = true := by
  obtain ⟨hsub, hmod, hmin⟩ := hAS
  rw [eval_clarkCompletion_tauOf_iff P hsub]
  refine ⟨hmod, fun a haM => ?_⟩
  by_contra hno
  push Not at hno
  have hss : M.erase a ⊂ M := Finset.erase_ssubset haM
  apply hmin (M.erase a) hss
  rw [isModel_reduct_iff]
  intro r hr hneg hpos
  have hposM : ∀ b ∈ r.posBody, b ∈ M := fun b hb => Finset.mem_of_mem_erase (hpos b hb)
  obtain ⟨h, hhr, hhM⟩ := (Rule.satisfies_iff_imp M r).mp (hmod r hr) hposM hneg
  by_cases hha : h = a
  · subst hha
    obtain ⟨x, hxr, hxa, hxM⟩ := hno r hr hhr hposM hneg
    exact ⟨x, hxr, Finset.mem_erase.mpr ⟨hxa, hxM⟩⟩
  · exact ⟨h, hhr, Finset.mem_erase.mpr ⟨hha, hhM⟩⟩

/-! ### Semantic Characterizations of `allAtomCheckCNF` and `loopAtomCheckCNF` -/

/-- `P.allAtomCheckCNF M` is satisfiable iff some proper subset `M' ⊂ M` satisfies `P^M`. -/
theorem satisfiable_allAtomCheckCNF_iff [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) :
    (P.allAtomCheckCNF M).Satisfiable ↔
      ∃ M' : Finset V, M' ⊂ M ∧ (P.reduct M).IsModel M' := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hmod, hneg, x, _, hxM, hxσ⟩ := (eval_allAtomCheckCNF_eq_true_iff P M σ).mp hσ
    let M' : Finset V := P.atoms.filter fun v => σ v = true
    have hM'sub : M' ⊆ M := by
      intro v hv
      obtain ⟨hvAt, hvσ⟩ := Finset.mem_filter.mp hv
      by_contra hvM
      have hvf := hneg v (List.mem_toFinset.mp hvAt) hvM
      simp [hvσ] at hvf
    have hxNotM' : x ∉ M' := by
      intro hxM'
      have hxt := (Finset.mem_filter.mp hxM').2
      simp [hxt] at hxσ
    exact ⟨M', Finset.ssubset_iff_subset_ne.mpr ⟨hM'sub, fun heq => hxNotM' (heq ▸ hxM)⟩, hmod⟩
  · rintro ⟨M', hss, hmod⟩
    refine ⟨tauOf M', (eval_allAtomCheckCNF_eq_true_iff P M (tauOf M')).mpr ?_⟩
    have hfilter : (P.atoms.filter fun v => tauOf M' v = true) = M' := by
      ext v
      simp only [Finset.mem_filter, tauOf_eq_true_iff, and_iff_right_iff_imp]
      exact fun hv => hsub (hss.subset hv)
    obtain ⟨x, hxM, hxM'⟩ := Finset.exists_of_ssubset hss
    refine ⟨hfilter.symm ▸ hmod, fun v _ hvM =>
      (tauOf_eq_false_iff M' v).mpr fun hv' => hvM (hss.subset hv'),
      x, List.mem_toFinset.mp (hsub hxM), hxM, (tauOf_eq_false_iff M' x).mpr hxM'⟩

/-- `P.loopAtomCheckCNF M` is satisfiable iff some `M' ⊆ M` satisfies `P^M`, keeps all non-loop
atoms of `M`, and drops at least one loop atom of `M`. -/
theorem satisfiable_loopAtomCheckCNF_iff [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) :
    (P.loopAtomCheckCNF M).Satisfiable ↔
      ∃ M' : Finset V, M' ⊆ M ∧ (∀ x ∈ M, ¬ P.IsLoopAtom x → x ∈ M') ∧
        (∃ x ∈ M, P.IsLoopAtom x ∧ x ∉ M') ∧ (P.reduct M).IsModel M' := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hmod, hneg, hnonloop, x, _, hxM, hxLA, hxσ⟩ :=
      (eval_loopAtomCheckCNF_eq_true_iff P M σ).mp hσ
    let M' : Finset V := P.atoms.filter fun v => σ v = true
    have hM'sub : M' ⊆ M := by
      intro v hv
      obtain ⟨hvAt, hvσ⟩ := Finset.mem_filter.mp hv
      by_contra hvM
      have hvf := hneg v (List.mem_toFinset.mp hvAt) hvM
      simp [hvσ] at hvf
    refine ⟨M', hM'sub, fun y hyM hyNotLA => ?_, ⟨x, hxM, (isLoopAtomBool_eq_true_iff P x).mp hxLA,
      fun hxM' => by have hxt := (Finset.mem_filter.mp hxM').2; simp [hxt] at hxσ⟩, hmod⟩
    have hyBool : P.isLoopAtomBool y = false :=
      Bool.eq_false_iff.mpr fun h => hyNotLA ((isLoopAtomBool_eq_true_iff P y).mp h)
    exact Finset.mem_filter.mpr
      ⟨hsub hyM, hnonloop y (List.mem_toFinset.mp (hsub hyM)) hyM hyBool⟩
  · rintro ⟨M', hM'sub, hkeep, ⟨x, hxM, hxLA, hxM'⟩, hmod⟩
    refine ⟨tauOf M', (eval_loopAtomCheckCNF_eq_true_iff P M (tauOf M')).mpr ?_⟩
    have hfilter : (P.atoms.filter fun v => tauOf M' v = true) = M' := by
      ext v
      simp only [Finset.mem_filter, tauOf_eq_true_iff, and_iff_right_iff_imp]
      exact fun hv => hsub (hM'sub hv)
    refine ⟨hfilter.symm ▸ hmod,
      fun v _ hvM => (tauOf_eq_false_iff M' v).mpr fun hv' => hvM (hM'sub hv'),
      fun v _ hvM hvBool => ?_,
      x, List.mem_toFinset.mp (hsub hxM), hxM, (isLoopAtomBool_eq_true_iff P x).mpr hxLA,
      (tauOf_eq_false_iff M' x).mpr hxM'⟩
    have hvNotLA : ¬ P.IsLoopAtom v := fun h => by
      have ht := (isLoopAtomBool_eq_true_iff P v).mpr h
      simp [ht] at hvBool
    exact (tauOf_eq_true_iff M' v).mpr (hkeep v hvM hvNotLA)

/-! ### Proposition 1, Proposition 2, and Lemma 1 -/

/-- **Proposition 1** (`prop:justification_all_atoms`, `main.tex` L462–465):
for any program `P` and interpretation `M ⊆ at(P)` (in particular whenever `M ⊨ P`), if
`P^M ∧ ⋀_{x ∈ τ_M⁻} ¬x ∧ ⋁_{x ∈ τ_M⁺} ¬x` is satisfiable, then some atom in `M` is not
justified. -/
theorem proposition_justification_all_atoms [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) (hsat : (P.allAtomCheckCNF M).Satisfiable) :
    ∃ x ∈ M, P.IsNotJustified M x := by
  obtain ⟨M', hss, hM'mod⟩ := (satisfiable_allAtomCheckCNF_iff P hsub).mp hsat
  obtain ⟨x, hxM, hxM'⟩ := Finset.exists_of_ssubset hss
  exact ⟨x, hxM, hxM, M', hss, hM'mod, hxM'⟩

/-- **Proposition 2** (`prop:justification_loop_atoms`, `main.tex` L492–498):
for any `M ⊆ at(P)` (in particular whenever `M ⊨ P`), if
`P^M ∧ ⋀_{x ∈ τ_M⁻} ¬x ∧ ⋀_{x ∈ τ_M⁺ \ LA(P)} x ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x` is satisfiable,
then some loop atom in `M` is not justified. -/
theorem proposition_justification_loop_atoms [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) (hsat : (P.loopAtomCheckCNF M).Satisfiable) :
    ∃ x ∈ M, P.IsLoopAtom x ∧ P.IsNotJustified M x := by
  obtain ⟨M', hM'sub, _, ⟨x, hxM, hxLA, hxM'⟩, hM'mod⟩ :=
    (satisfiable_loopAtomCheckCNF_iff P hsub).mp hsat
  have hss : M' ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hM'sub, fun heq => hxM' (heq ▸ hxM)⟩
  exact ⟨x, hxM, hxLA, hxM, M', hss, hM'mod, hxM'⟩

/-- Every nonempty finite set admits a maximal element under any transitive, irreflexive relation.
-/
private theorem exists_maximal_of_finset (R : V → V → Prop)
    (hirr : ∀ a, ¬ R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    {s : Finset V} (hs : s.Nonempty) : ∃ m ∈ s, ∀ y ∈ s, ¬ R m y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hse
      by_cases hma : R m a
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hirr y
        · exact fun hay => hmax y hys (htrans m a y hma hay)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact hma
        · exact hmax y hys
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      refine ⟨a, Finset.mem_singleton_self a, fun y hy => ?_⟩
      rw [Finset.mem_singleton.mp hy]
      exact hirr a

/-- **Lemma 1** (`lemma:cyclic_atom_suffices`, `main.tex` L517–522):
for any program `P` and interpretation `M ⊆ at(P)` such that `τ_M ⊨ Comp(P)`, if
`P^M ∧ ⋀_{x ∈ τ_M⁻} ¬x ∧ ⋁_{x ∈ τ_M⁺} ¬x` is satisfiable, then
`P^M ∧ ⋀_{x ∈ τ_M⁻} ¬x ∧ ⋀_{x ∈ τ_M⁺ \ LA(P)} x ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x` is also
satisfiable. -/
theorem lemma_cyclic_atom_suffices [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) (hcomp : P.clarkCompletion.eval (tauOf M) = true)
    (hsat : (P.allAtomCheckCNF M).Satisfiable) :
    (P.loopAtomCheckCNF M).Satisfiable := by
  classical
  obtain ⟨hmod, hsup⟩ := (eval_clarkCompletion_tauOf_iff P hsub).mp hcomp
  obtain ⟨M', hss, hM'mod⟩ := (satisfiable_allAtomCheckCNF_iff P hsub).mp hsat
  let U : Finset V := M \ M'
  have hUne : U.Nonempty := by
    obtain ⟨x, hxM, hxM'⟩ := Finset.exists_of_ssubset hss
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxM, hxM'⟩⟩
  let lt : V → V → Prop := fun a b =>
    Relation.ReflTransGen P.depGraph.Adj a b ∧ ¬ Relation.ReflTransGen P.depGraph.Adj b a
  have hlt_irr : ∀ a, ¬ lt a a := fun a h => h.2 h.1
  have hlt_trans : ∀ a b c, lt a b → lt b c → lt a c := fun a b c hab hbc =>
    ⟨hab.1.trans hbc.1, fun hca => hbc.2 (hca.trans hab.1)⟩
  obtain ⟨x₀, hx₀U, hx₀max⟩ := exists_maximal_of_finset lt hlt_irr hlt_trans hUne
  let S : Finset V := U.filter fun y => Relation.ReflTransGen P.depGraph.Adj x₀ y
  have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨hx₀U, Relation.ReflTransGen.refl⟩
  have hSsubU : S ⊆ U := Finset.filter_subset _ _
  have hSsubM : S ⊆ M := hSsubU.trans Finset.sdiff_subset
  have hSclosed : ∀ a ∈ S, ∀ b ∈ U, P.depGraph.Adj a b → b ∈ S := fun a ha b hbU hab =>
    Finset.mem_filter.mpr ⟨hbU, (Finset.mem_filter.mp ha).2.tail hab⟩
  have hSmut : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen P.depGraph.Adj a b := by
    intro a ha b hb
    have hax₀ : Relation.ReflTransGen P.depGraph.Adj a x₀ := by
      by_contra hno
      exact hx₀max a (hSsubU ha) ⟨(Finset.mem_filter.mp ha).2, hno⟩
    exact hax₀.trans (Finset.mem_filter.mp hb).2
  have hSloop : ∀ x ∈ S, P.IsLoopAtom x := by
    intro x hxS
    have hxU := hSsubU hxS
    have ⟨hxM, hxM'⟩ := Finset.mem_sdiff.mp hxU
    obtain ⟨r, hr, hxr, hpos, hneg, hoth⟩ := hsup x hxM
    have hnotpos : ¬ ∀ b ∈ r.posBody, b ∈ M' := by
      intro hposM'
      obtain ⟨h, hhr, hhM'⟩ := (isModel_reduct_iff P M M').mp hM'mod r hr hneg hposM'
      by_cases hhx : h = x
      · exact hxM' (hhx ▸ hhM')
      · exact hoth h hhr hhx (hss.subset hhM')
    push Not at hnotpos
    obtain ⟨y, hyr, hyM'⟩ := hnotpos
    have hyU : y ∈ U := Finset.mem_sdiff.mpr ⟨hpos y hyr, hyM'⟩
    have hadj : P.depGraph.Adj x y := ⟨r, hr, hxr, hyr⟩
    have hyS : y ∈ S := hSclosed x hxS y hyU hadj
    have hyx : Relation.ReflTransGen P.depGraph.Adj y x := hSmut y hyS x hxS
    exact isLoopAtom_iff_transGen_self.mpr (Relation.TransGen.head' hadj hyx)
  rw [satisfiable_loopAtomCheckCNF_iff P hsub]
  refine ⟨M \ S, Finset.sdiff_subset, fun y hyM hyNotLA => ?_,
    ⟨x₀, hSsubM hx₀S, hSloop x₀ hx₀S, fun h => (Finset.mem_sdiff.mp h).2 hx₀S⟩, ?_⟩
  · exact Finset.mem_sdiff.mpr ⟨hyM, fun hyS => hyNotLA (hSloop y hyS)⟩
  · rw [isModel_reduct_iff]
    intro r hr hneg hpos
    have hposM : ∀ b ∈ r.posBody, b ∈ M := fun b hb => (Finset.mem_sdiff.mp (hpos b hb)).1
    obtain ⟨a, har, haM⟩ := (Rule.satisfies_iff_imp M r).mp (hmod r hr) hposM hneg
    by_cases haS : a ∈ S
    · have hposM' : ∀ b ∈ r.posBody, b ∈ M' := by
        intro b hb
        have ⟨hbM, hbNotS⟩ := Finset.mem_sdiff.mp (hpos b hb)
        by_contra hbM'
        have hbU : b ∈ U := Finset.mem_sdiff.mpr ⟨hbM, hbM'⟩
        exact hbNotS (hSclosed a haS b hbU ⟨r, hr, har, hb⟩)
      obtain ⟨h, hhr, hhM'⟩ := (isModel_reduct_iff P M M').mp hM'mod r hr hneg hposM'
      exact ⟨h, hhr, Finset.mem_sdiff.mpr ⟨hss.subset hhM', fun hhS =>
        (Finset.mem_sdiff.mp (hSsubU hhS)).2 hhM'⟩⟩
    · exact ⟨a, har, Finset.mem_sdiff.mpr ⟨haM, haS⟩⟩

/-- For a tight program `P`, the answer sets coincide with the models of Clark completion `Comp(P)`
(Fages' theorem for disjunctive programs, noted in Section 4). -/
theorem isAnswerSet_iff_eval_clarkCompletion_of_isTight [DecidableEq V] {P : Program V}
    (htight : P.IsTight) {M : Finset V} (hsub : M ⊆ P.atoms) :
    P.IsAnswerSet M ↔ P.clarkCompletion.eval (tauOf M) = true := by
  constructor
  · exact eval_clarkCompletion_of_isAnswerSet
  · intro hcomp
    refine ⟨hsub, isModel_of_eval_clarkCompletion hcomp, fun M' hss hM'mod => ?_⟩
    have hsatA : (P.allAtomCheckCNF M).Satisfiable :=
      (satisfiable_allAtomCheckCNF_iff P hsub).mpr ⟨M', hss, hM'mod⟩
    have hsatB : (P.loopAtomCheckCNF M).Satisfiable :=
      lemma_cyclic_atom_suffices P hsub hcomp hsatA
    obtain ⟨_, _, _, ⟨x, _, hxLA, _⟩, _⟩ := (satisfiable_loopAtomCheckCNF_iff P hsub).mp hsatB
    obtain ⟨L, hL, -⟩ := hxLA
    exact htight L hL

end Program

end Papers.arxiv_2507_11655
