module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14749.LiftSubst
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Truncation to a `(Subst)`-Free Cyclic Proof (Lemmas 6 & 7 and General Admissibility)

This module formalizes Section 3.3 of Kenji Saotome and Koji Nakazawa, *Admissibility of
Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`), specifically:

* **Lemma 6** (`lemm: prd to prminus`, `main.tex:784-856`): truncating the depth-`d` lifted
  infinitary proof `Pr_d^ω` (for `d = |nodes(P)| · |PSClosure Θ(P) FV(P) ∪ {id}|`) to a finite
  `(Subst)`-free cyclic pre-proof `Pr_-` with the same conclusion and `usedRules ⊆ P.usedRules`.
* **Corresponding Path** (`main.tex:860-873`): mapping every infinite path `π⁻` in `Pr_-` to a
  corresponding infinite path `π⁺` in `P`.
* **Lemma 7** (`lemm: trace from plus to minus`, `main.tex:875-899`): lifting an infinitely
  progressing trace along `π⁺` back to an infinitely progressing trace along `π⁻`.
* **General Atomic Substitution Admissibility** (`atomic_subst_admissible_rules`): for any
  `CyclicSystem` satisfying `SatisfiesSubstApp`, every atomic cyclic proof `P` can be converted to
  a `(Subst)`-free cyclic proof with the same conclusion and using a subset of `P`'s rule kinds.

## Main definitions

* `truncPreProof`: the `(Subst)`-free cyclic pre-proof obtained by truncating `liftedState` at
  repeated `(f_d(p), σ_d(p))` tags.
* `correspondingPath`: infinite path in `P` corresponding to an infinite path in `truncPreProof`.
* `truncProof`: the resulting `(Subst)`-free `CyclicProof S`.

## Main results

* `truncate_to_subst_free_preproof`: Lemma 6 (`lemm: prd to prminus`).
* `trace_from_plus_to_minus`: Lemma 7 (`lemm: trace from plus to minus`).
* `atomic_subst_admissible_rules`: general rule-preserving atomic `(Subst)` admissibility.
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder FirstOrder.Language

universe u v w

section Truncation

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- Finite set containing `Subst.id` and `PSClosure P.pre.prsubst P.pre.fv` for an atomic cyclic
proof `P`. -/
private noncomputable def sigmaFinset (P : CyclicProof S) (hAt : P.pre.AllSubstAtomic) :
    Finset (Subst L Var) := by
  classical
  exact insert Subst.id
    (psClosure_finite (X := P.pre.fv) P.pre.prsubst_finite
      ((CyclicPreProof.allSubstAtomic_iff _).mp hAt)).toFinset

private theorem mem_sigmaFinset_of_σ_mem {P : CyclicProof S} {hAt : P.pre.AllSubstAtomic}
    {θ : Subst L Var}
    (h : (θ = Subst.id ∧ P.pre.prsubst = ∅) ∨ PSClosure P.pre.prsubst P.pre.fv θ) :
    θ ∈ sigmaFinset P hAt := by
  classical
  unfold sigmaFinset
  rcases h with ⟨rfl, _⟩ | hpsc
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr hpsc)

/-- Depth threshold `d = |P.pre.nodes| · |sigmaFinset P hAt|` guaranteeing every length-`d` path
repeats a `(f_d, σ_d)` pair. -/
private noncomputable def truncDepth (P : CyclicProof S) (hAt : P.pre.AllSubstAtomic) : ℕ :=
  P.pre.nodes.card * (sigmaFinset P hAt).card

private theorem valid_take {P : InfPreProof S} {p : List ℕ} (hp : P.valid p) (k : ℕ) :
    P.valid (p.take k) := by
  have h : ∀ (l₁ l₂ : List ℕ), P.valid (l₁ ++ l₂) → P.valid l₁ := by
    intro l₁ l₂ hval
    induction l₂ using List.reverseRecOn with
    | nil => simpa using hval
    | append_singleton l₂ i ih =>
      rw [← List.append_assoc] at hval
      exact ih (P.valid_parent (l₁ ++ l₂) i hval)
  exact h (p.take k) (p.drop k) (by simpa [List.take_append_drop] using hp)

private theorem valid_of_prefix {P : InfPreProof S} {q p : List ℕ}
    (hp : P.valid p) (hpre : q <+: p) : P.valid q := by
  rcases hpre with ⟨r, rfl⟩
  have := valid_take hp q.length
  rwa [List.take_left] at this

private theorem f_isSome_of_len_le {P : CyclicProof S} {d : ℕ} (st : LiftedState P d)
    {q : List ℕ} (hq : st.inf.pre.valid q) (hlen : q.length ≤ d) :
    (st.f q hq).isSome := by
  rw [Option.isSome_iff_ne_none]
  intro hnone
  have hsp := (st.f_none_iff q hq).mp hnone
  rw [InfPreProof.isSubstPremise_iff] at hsp
  rcases hsp with ⟨par, hpar, i, heq, hsome⟩
  have hplen : par.length < d := by
    have : q.length = par.length + 1 := by simp [heq]
    omega
  have hns := (InfPreProof.noSubstBelow_iff _ _).mp st.no_subst par hpar hplen
  rw [hns] at hsome; simp at hsome

/-- The corresponding node `u ∈ P.pre.nodes` for any valid address `q` at depth `≤ d`. -/
private noncomputable def fNode {P : CyclicProof S} {d : ℕ} (st : LiftedState P d)
    (q : List ℕ) (hq : st.inf.pre.valid q) (hlen : q.length ≤ d) : List ℕ :=
  (st.f q hq).get (f_isSome_of_len_le st hq hlen)

private theorem f_eq_some_fNode {P : CyclicProof S} {d : ℕ} (st : LiftedState P d)
    (q : List ℕ) (hq : st.inf.pre.valid q) (hlen : q.length ≤ d) :
    st.f q hq = some (fNode st q hq hlen) := by
  unfold fNode; exact (Option.some_get _).symm

private theorem fNode_eq_of_f_eq {P : CyclicProof S} {d : ℕ} (st : LiftedState P d)
    {q u : List ℕ} {hq : st.inf.pre.valid q} {hlen : q.length ≤ d}
    (hf : st.f q hq = some u) : fNode st q hq hlen = u :=
  Option.some.inj ((f_eq_some_fNode st q hq hlen).symm.trans hf)

private theorem fNode_mem {P : CyclicProof S} {d : ℕ} (st : LiftedState P d)
    (q : List ℕ) (hq : st.inf.pre.valid q) (hlen : q.length ≤ d) :
    fNode st q hq hlen ∈ P.pre.nodes ∧ P.pre.companion (fNode st q hq hlen) = none :=
  st.f_mem q hq _ (f_eq_some_fNode st q hq hlen)

/-- The pair `(f_d(q), σ_d(q))` used to detect bud-companion repetitions at depth `≤ d`. -/
private noncomputable def nodeTag {P : CyclicProof S} {d : ℕ} (st : LiftedState P d)
    (q : List ℕ) (hq : st.inf.pre.valid q) (hlen : q.length ≤ d) : List ℕ × Subst L Var :=
  (fNode st q hq hlen, st.σ q hq)

private theorem tag_eq_iff {P : CyclicProof S} {d : ℕ} (st : LiftedState P d)
    {p q : List ℕ} (hp : st.inf.pre.valid p) (hplen : p.length ≤ d)
    (hq : st.inf.pre.valid q) (hqlen : q.length ≤ d) :
    nodeTag st p hp hplen = nodeTag st q hq hqlen ↔
      fNode st p hp hplen = fNode st q hq hqlen ∧ st.σ p hp = st.σ q hq :=
  Prod.ext_iff

/-- Address `q` (at depth `≤ d`) repeats the `(f_d, σ_d)` tag of a strict prefix `q.take k`. -/
private def IsRepeat {P : CyclicProof S} {d : ℕ} (st : LiftedState P d) (q : List ℕ) : Prop :=
  ∃ (hq : st.inf.pre.valid q) (hlen : q.length ≤ d) (k : ℕ) (_ : k < q.length),
    nodeTag st (q.take k) (valid_take hq k) (by rw [List.length_take]; omega) =
      nodeTag st q hq hlen

/-- Address `q` is kept in the truncated finite pre-proof iff it is valid at depth `≤ d` and has
no strict repeating prefix. -/
private def Kept {P : CyclicProof S} {d : ℕ} (st : LiftedState P d) (q : List ℕ) : Prop :=
  st.inf.pre.valid q ∧ q.length ≤ d ∧ ∀ m < q.length, ¬ IsRepeat st (q.take m)

private theorem kept_root {P : CyclicProof S} {d : ℕ} (st : LiftedState P d) : Kept st [] :=
  ⟨st.inf.pre.valid_root, Nat.zero_le _, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩

private theorem kept_take {P : CyclicProof S} {d : ℕ} (st : LiftedState P d) {q : List ℕ}
    (hk : Kept st q) (m : ℕ) : Kept st (q.take m) := by
  refine ⟨valid_take hk.1 m, by rw [List.length_take]; have := hk.2.1; omega, ?_⟩
  intro r hr
  rw [List.length_take] at hr
  have hrm : r < m := lt_of_lt_of_le hr (Nat.min_le_left _ _)
  have hrq : r < q.length := lt_of_lt_of_le hr (Nat.min_le_right _ _)
  have htk : (q.take m).take r = q.take r := by
    rw [List.take_take, Nat.min_eq_left (le_of_lt hrm)]
  rw [htk]
  exact hk.2.2 r hrq

private theorem kept_of_prefix {P : CyclicProof S} {d : ℕ} (st : LiftedState P d) {q p : List ℕ}
    (hp : Kept st p) (hpre : q <+: p) : Kept st q := by
  rcases hpre with ⟨r, rfl⟩
  have h := kept_take st hp q.length
  rwa [List.take_left] at h

/-- Pigeonhole principle: at `d = truncDepth P hAt`, every kept node of length `d` is a repeat. -/
private theorem isRepeat_of_kept_len_eq (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) {q : List ℕ}
    (hk : Kept (liftedState hSA P hAt (truncDepth P hAt)) q)
    (hlen : q.length = truncDepth P hAt) :
    IsRepeat (liftedState hSA P hAt (truncDepth P hAt)) q := by
  classical
  set d := truncDepth P hAt
  set st := liftedState hSA P hAt d
  let T := {u : List ℕ // u ∈ P.pre.nodes} × {θ : Subst L Var // θ ∈ sigmaFinset P hAt}
  have hcard : Fintype.card T < Fintype.card (Fin (d + 1)) := by
    simp only [T, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    dsimp [d, truncDepth]; omega
  let g : Fin (d + 1) → T := fun k =>
    have hvk : st.inf.pre.valid (q.take k.val) := valid_take hk.1 k.val
    have hlk : (q.take k.val).length ≤ d := by rw [List.length_take]; omega
    (⟨fNode st (q.take k.val) hvk hlk, (fNode_mem st _ hvk hlk).1⟩,
     ⟨st.σ (q.take k.val) hvk,
      mem_sigmaFinset_of_σ_mem (st.σ_mem _ hvk _ (f_eq_some_fNode st _ hvk hlk))⟩)
  rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨i, j, hne, heq⟩
  wlog hij : i.val < j.val generalizing i j
  · have hji : j.val < i.val :=
      lt_of_le_of_ne (Nat.le_of_not_lt hij) (fun h => hne (Fin.ext h.symm))
    exact this j i hne.symm heq.symm hji
  have htag_eq :
      nodeTag st (q.take i.val) (valid_take hk.1 i.val) (by rw [List.length_take]; omega) =
      nodeTag st (q.take j.val) (valid_take hk.1 j.val) (by rw [List.length_take]; omega) := by
    have h1 := congrArg (fun x : T => x.1.val) heq
    have h2 := congrArg (fun x : T => x.2.val) heq
    exact Prod.ext h1 h2
  have hj_eq : j.val = d := by
    by_contra hjne
    have hjlt : j.val < q.length := by omega
    apply hk.2.2 j.val hjlt
    refine ⟨valid_take hk.1 j.val, by rw [List.length_take]; omega, i.val, ?_, ?_⟩
    · rw [List.length_take]; omega
    · have htk : (q.take j.val).take i.val = q.take i.val := by
        rw [List.take_take, Nat.min_eq_left (le_of_lt hij)]
      have hcast : ∀ (l₁ l₂ : List ℕ) (h₁ : st.inf.pre.valid l₁) (h₂ : st.inf.pre.valid l₂)
          (hl₁ : l₁.length ≤ d) (hl₂ : l₂.length ≤ d), l₁ = l₂ →
          nodeTag st l₁ h₁ hl₁ = nodeTag st l₂ h₂ hl₂ := by
        rintro _ _ _ _ _ _ rfl; rfl
      exact (hcast _ _ _ _ _ _ htk).trans htag_eq
  have hqj : q.take j.val = q := List.take_of_length_le (by omega)
  refine ⟨hk.1, hk.2.1, i.val, by omega, ?_⟩
  have hcast : ∀ (l₁ l₂ : List ℕ) (h₁ : st.inf.pre.valid l₁) (h₂ : st.inf.pre.valid l₂)
      (hl₁ : l₁.length ≤ d) (hl₂ : l₂.length ≤ d), l₁ = l₂ →
      nodeTag st l₁ h₁ hl₁ = nodeTag st l₂ h₂ hl₂ := by
    rintro _ _ _ _ _ _ rfl; rfl
  exact htag_eq.trans (hcast _ _ _ _ _ _ hqj)

/-- Recursively collect all kept nodes in the subtree rooted at `q` within `fuel` steps. -/
private noncomputable def collectSubtree {P : CyclicProof S} {d : ℕ} (st : LiftedState P d) :
    ℕ → List ℕ → Finset (List ℕ)
  | 0, q => by classical exact if Kept st q then {q} else ∅
  | fuel + 1, q => by
    classical
    exact if hk : Kept st q then
      if IsRepeat st q then {q}
      else
        insert q ((Finset.range (st.inf.pre.arity q hk.1)).biUnion fun i =>
          collectSubtree st fuel (q ++ [i]))
    else ∅

private theorem mem_collectSubtree_iff (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) (fuel : ℕ) (q p : List ℕ)
    (hfuel : truncDepth P hAt ≤ q.length + fuel) :
    p ∈ collectSubtree (liftedState hSA P hAt (truncDepth P hAt)) fuel q ↔
      Kept (liftedState hSA P hAt (truncDepth P hAt)) p ∧ q <+: p := by
  classical
  set d := truncDepth P hAt
  set st := liftedState hSA P hAt d
  induction fuel generalizing q with
  | zero =>
    unfold collectSubtree
    by_cases hk : Kept st q
    · simp only [hk, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hk, List.prefix_rfl⟩
      · rintro ⟨hp, hpre⟩
        have hle : q.length ≤ p.length := hpre.length_le
        have hlen_eq : p.length = q.length := by
          have h1 : p.length ≤ d := hp.2.1
          have h2 : d ≤ q.length := by simpa [d] using hfuel
          omega
        rcases hpre with ⟨r, rfl⟩
        have hr : r = [] := List.eq_nil_of_length_eq_zero (by
          rw [List.length_append] at hlen_eq; omega)
        simp [hr]
    · simp only [hk, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hp, hpre⟩; exact hk (kept_of_prefix st hp hpre)
  | succ fuel ih =>
    unfold collectSubtree
    by_cases hk : Kept st q
    · simp only [hk, ↓reduceDIte]
      by_cases hrep : IsRepeat st q
      · simp only [hrep, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨hk, List.prefix_rfl⟩
        · rintro ⟨hp, hpre⟩
          by_contra hne
          have hlt : q.length < p.length := by
            rcases hpre with ⟨r, rfl⟩
            cases r with
            | nil => exact absurd (by simp) hne
            | cons a rest => simp
          have htk : p.take q.length = q := by rcases hpre with ⟨r, rfl⟩; exact List.take_left
          exact hp.2.2 q.length hlt (htk.symm ▸ hrep)
      · simp only [hrep, ↓reduceIte, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro (rfl | ⟨i, _, hmem⟩)
          · exact ⟨hk, List.prefix_rfl⟩
          · have hsub := (ih (q ++ [i]) (by simp; omega)).mp hmem
            exact ⟨hsub.1, (List.prefix_append q [i]).trans hsub.2⟩
        · rintro ⟨hp, hpre⟩
          rcases hpre with ⟨r, rfl⟩
          cases r with
          | nil => exact Or.inl (by simp)
          | cons i rest =>
            right
            have hqi_val : st.inf.pre.valid (q ++ [i]) := by
              have hpre_i : q ++ [i] <+: q ++ (i :: rest) := ⟨rest, by simp⟩
              exact valid_of_prefix hp.1 hpre_i
            have hi_lt : i < st.inf.pre.arity q hk.1 :=
              (st.inf.pre.valid_child q hk.1 i).1 hqi_val
            refine ⟨i, hi_lt, (ih (q ++ [i]) (by simp; omega)).mpr ⟨hp, ?_⟩⟩
            exact ⟨rest, by simp⟩
    · simp only [hk, ↓reduceDIte, Finset.notMem_empty, false_iff]
      rintro ⟨hp, hpre⟩; exact hk (kept_of_prefix st hp hpre)

/-- Companion function on kept nodes: maps each repeating node `q` to its earliest strict prefix
with the same `(f_d, σ_d)` tag, and non-repeats to `none`. -/
private noncomputable def truncCompanion (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) (q : List ℕ) : Option (List ℕ) := by
  classical
  exact if h : ∃ (hq : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid q)
      (hlen : q.length ≤ truncDepth P hAt),
      ∃ k < q.length,
        nodeTag (liftedState hSA P hAt (truncDepth P hAt)) (q.take k) (valid_take hq k)
          (by rw [List.length_take]; omega) =
          nodeTag (liftedState hSA P hAt (truncDepth P hAt)) q hq hlen then
    some (q.take (Nat.find h.2.2))
  else none

private theorem truncCompanion_eq_none_iff (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) (q : List ℕ) :
    truncCompanion hSA P hAt q = none ↔
      ¬ IsRepeat (liftedState hSA P hAt (truncDepth P hAt)) q := by
  classical
  unfold truncCompanion IsRepeat
  by_cases h : ∃ (hq : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid q)
      (hlen : q.length ≤ truncDepth P hAt),
      ∃ k < q.length,
        nodeTag (liftedState hSA P hAt (truncDepth P hAt)) (q.take k) (valid_take hq k)
          (by rw [List.length_take]; omega) =
          nodeTag (liftedState hSA P hAt (truncDepth P hAt)) q hq hlen
  · simp only [h, ↓reduceDIte]
    exact ⟨(fun h' => by cases h'), fun hnot => False.elim (hnot (by
      rcases h with ⟨a, b, c, d, e⟩; exact ⟨a, b, c, d, e⟩))⟩
  · simp only [h, ↓reduceDIte, true_iff]
    rintro ⟨a, b, c, d, e⟩; exact h ⟨a, b, c, d, e⟩

private theorem truncCompanion_eq_some_spec (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) {q c : List ℕ}
    (hcomp : truncCompanion hSA P hAt q = some c) :
    ∃ (hq : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid q)
      (hlen : q.length ≤ truncDepth P hAt) (k : ℕ) (hk : k < q.length) (hc : c = q.take k),
      nodeTag (liftedState hSA P hAt (truncDepth P hAt)) c (hc ▸ valid_take hq k)
        (by rw [hc, List.length_take]; omega) =
        nodeTag (liftedState hSA P hAt (truncDepth P hAt)) q hq hlen := by
  classical
  unfold truncCompanion at hcomp
  by_cases h : ∃ (hq : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid q)
      (hlen : q.length ≤ truncDepth P hAt),
      ∃ k < q.length,
        nodeTag (liftedState hSA P hAt (truncDepth P hAt)) (q.take k) (valid_take hq k)
          (by rw [List.length_take]; omega) =
          nodeTag (liftedState hSA P hAt (truncDepth P hAt)) q hq hlen
  · simp only [h, ↓reduceDIte, Option.some.injEq] at hcomp
    have hsp := Nat.find_spec h.2.2
    refine ⟨h.1, h.2.1, Nat.find h.2.2, hsp.1, hcomp.symm, ?_⟩
    have hcast : ∀ (l₁ l₂ : List ℕ)
        (h₁ : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid l₁)
        (h₂ : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid l₂)
        (hl₁ : l₁.length ≤ truncDepth P hAt) (hl₂ : l₂.length ≤ truncDepth P hAt), l₁ = l₂ →
        nodeTag (liftedState hSA P hAt (truncDepth P hAt)) l₁ h₁ hl₁ =
          nodeTag (liftedState hSA P hAt (truncDepth P hAt)) l₂ h₂ hl₂ := by
      rintro _ _ _ _ _ _ rfl; rfl
    exact (hcast _ _ _ _ _ _ hcomp.symm).trans hsp.2
  · simp only [h, ↓reduceDIte] at hcomp; cases hcomp

/-- The truncated `(Subst)`-free cyclic pre-proof `Pr_-` (Lemma 6, `main.tex:784-856`). -/
noncomputable def truncPreProof (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) : CyclicPreProof S where
  nodes := collectSubtree (liftedState hSA P hAt (truncDepth P hAt)) (truncDepth P hAt) []
  root_mem := (mem_collectSubtree_iff hSA P hAt _ [] [] (by simp)).mpr
    ⟨kept_root _, List.nil_prefix⟩
  parent_mem q i hmem := by
    have hk := ((mem_collectSubtree_iff hSA P hAt _ [] (q ++ [i]) (by simp)).mp hmem).1
    exact (mem_collectSubtree_iff hSA P hAt _ [] q (by simp)).mpr
      ⟨kept_of_prefix _ hk (List.prefix_append q [i]), List.nil_prefix⟩
  seq q := by
    classical
    exact if hq : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid q then
      (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.seq q hq
    else P.pre.conclusion
  companion := truncCompanion hSA P hAt
  rule q := by
    classical
    exact if hq : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid q then
      (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.rule q hq
    else P.pre.rule []
  arity q := by
    classical
    exact if hq : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid q then
      (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.arity q hq
    else 0
  child_mem q hq i := by
    classical
    have hkq : Kept (liftedState hSA P hAt (truncDepth P hAt)) q :=
      ((mem_collectSubtree_iff hSA P hAt _ [] q (by simp)).mp hq).1
    rw [mem_collectSubtree_iff hSA P hAt _ [] (q ++ [i]) (by simp),
      truncCompanion_eq_none_iff hSA P hAt q]
    simp only [List.nil_prefix, and_true, hkq.1, ↓reduceDIte]
    constructor
    · intro hk_qi
      have hnot_rep : ¬ IsRepeat (liftedState hSA P hAt (truncDepth P hAt)) q := by
        have hlt : q.length < (q ++ [i]).length := by simp
        have htk : (q ++ [i]).take q.length = q := List.take_left
        exact htk ▸ hk_qi.2.2 q.length hlt
      exact ⟨hnot_rep, ((liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid_child q hkq.1 i).1
        hk_qi.1⟩
    · rintro ⟨hnot_rep, hi_lt⟩
      have hq_lt_d : q.length < truncDepth P hAt := by
        by_contra hge
        have hqeq : q.length = truncDepth P hAt := by have := hkq.2.1; omega
        exact hnot_rep (isRepeat_of_kept_len_eq hSA P hAt hkq hqeq)
      refine ⟨((liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid_child q hkq.1 i).2 hi_lt,
        by simp; omega, ?_⟩
      intro m hm
      simp only [List.length_append, List.length_singleton] at hm
      by_cases hmq : m < q.length
      · rw [List.take_append_of_le_length (le_of_lt hmq)]
        exact hkq.2.2 m hmq
      · have hmeq : m = q.length := by omega
        subst hmeq
        rw [List.take_left]
        exact hnot_rep
  companion_spec q hq c hcomp := by
    classical
    have hkq : Kept (liftedState hSA P hAt (truncDepth P hAt)) q :=
      ((mem_collectSubtree_iff hSA P hAt _ [] q (by simp)).mp hq).1
    rcases truncCompanion_eq_some_spec hSA P hAt hcomp with ⟨hqv, hqlen, k, hk, hc_eq, htag⟩
    have hc_kept : Kept (liftedState hSA P hAt (truncDepth P hAt)) c := by
      rw [hc_eq]; exact kept_take _ hkq k
    have hc_mem : c ∈ collectSubtree (liftedState hSA P hAt (truncDepth P hAt))
        (truncDepth P hAt) [] :=
      (mem_collectSubtree_iff hSA P hAt _ [] c (by simp)).mpr ⟨hc_kept, List.nil_prefix⟩
    have hc_none : truncCompanion hSA P hAt c = none := by
      rw [truncCompanion_eq_none_iff hSA P hAt c, hc_eq]
      exact hkq.2.2 k hk
    have hc_arity : 0 < (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.arity c hc_kept.1 := by
      have htake_k1 : q.take (k + 1) = c ++ [q[k]'hk] := by
        rw [hc_eq, List.take_succ_eq_append_getElem hk]
      have hval_k1 : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid (c ++ [q[k]'hk]) :=
        htake_k1 ▸ valid_take hqv (k + 1)
      have hlt := ((liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid_child c hc_kept.1
        (q[k]'hk)).1 hval_k1
      omega
    have hseq_eq : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.seq q hqv =
        (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.seq c hc_kept.1 := by
      rcases (tag_eq_iff _ _ _ _ _).mp htag with ⟨hf_eq, hσ_eq⟩
      rw [(liftedState hSA P hAt (truncDepth P hAt)).seq_eq q hqv _ (f_eq_some_fNode _ q hqv hqlen),
        (liftedState hSA P hAt (truncDepth P hAt)).seq_eq c hc_kept.1 _
          (f_eq_some_fNode _ c hc_kept.1 hc_kept.2.1),
        hf_eq, hσ_eq]
    refine ⟨hc_mem, hc_none, ?_, ?_⟩
    · simp only [hc_kept.1, ↓reduceDIte]; exact hc_arity
    · simp only [hqv, hc_kept.1, ↓reduceDIte]; exact hseq_eq
  rule_valid q hq hnone := by
    classical
    have hkq : Kept (liftedState hSA P hAt (truncDepth P hAt)) q :=
      ((mem_collectSubtree_iff hSA P hAt _ [] q (by simp)).mp hq).1
    simp only [hkq.1, ↓reduceDIte]
    have hrv := (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.rule_valid q hkq.1
    have har : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.arity q hkq.1 =
        (if hq' : (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid q then
          (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.arity q hq'
        else 0) := by simp only [hkq.1, ↓reduceDIte]
    have hcast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f₁ : Fin n₁ → S.Seq) (f₂ : Fin n₂ → S.Seq),
        (∀ i, f₁ i = f₂ (Fin.cast hn i)) →
        S.ValidRule ((liftedState hSA P hAt (truncDepth P hAt)).inf.pre.rule q hkq.1)
          ((liftedState hSA P hAt (truncDepth P hAt)).inf.pre.seq q hkq.1) f₁ →
        S.ValidRule ((liftedState hSA P hAt (truncDepth P hAt)).inf.pre.rule q hkq.1)
          ((liftedState hSA P hAt (truncDepth P hAt)).inf.pre.seq q hkq.1) f₂ := by
      rintro n _ rfl f₁ f₂ hf h; have : f₁ = f₂ := funext hf; subst this; exact h
    refine hcast har _ _ (fun i => ?_) hrv
    have hv :=
      ((liftedState hSA P hAt (truncDepth P hAt)).inf.pre.valid_child q hkq.1 i.val).2 i.isLt
    simp only [Fin.val_cast, hv, ↓reduceDIte]

private theorem truncPreProof_mem_iff (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) (q : List ℕ) :
    q ∈ (truncPreProof hSA P hAt).nodes ↔
      Kept (liftedState hSA P hAt (truncDepth P hAt)) q := by
  change q ∈ collectSubtree _ _ [] ↔ _
  rw [mem_collectSubtree_iff hSA P hAt _ [] q (by simp)]
  simp only [List.nil_prefix, and_true]

private theorem truncPreProof_len_lt_of_nonbud (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) {q : List ℕ} (hq : q ∈ (truncPreProof hSA P hAt).nodes)
    (hnone : (truncPreProof hSA P hAt).companion q = none) :
    q.length < truncDepth P hAt := by
  have hk := (truncPreProof_mem_iff hSA P hAt q).mp hq
  have hnot_rep := (truncCompanion_eq_none_iff hSA P hAt q).mp hnone
  by_contra hge
  have hqeq : q.length = truncDepth P hAt := by have := hk.2.1; omega
  exact hnot_rep (isRepeat_of_kept_len_eq hSA P hAt hk hqeq)

private theorem truncPreProof_seq_eq (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) {q : List ℕ} (hq : q ∈ (truncPreProof hSA P hAt).nodes) :
    (truncPreProof hSA P hAt).seq q =
      (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.seq q
        ((truncPreProof_mem_iff hSA P hAt q).mp hq).1 := by
  classical
  have hv := ((truncPreProof_mem_iff hSA P hAt q).mp hq).1
  unfold truncPreProof
  simp only [hv, ↓reduceDIte]

private theorem truncPreProof_rule_eq (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) {q : List ℕ} (hq : q ∈ (truncPreProof hSA P hAt).nodes) :
    (truncPreProof hSA P hAt).rule q =
      (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.rule q
        ((truncPreProof_mem_iff hSA P hAt q).mp hq).1 := by
  classical
  have hv := ((truncPreProof_mem_iff hSA P hAt q).mp hq).1
  unfold truncPreProof
  simp only [hv, ↓reduceDIte]

private theorem truncPreProof_arity_eq (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) {q : List ℕ} (hq : q ∈ (truncPreProof hSA P hAt).nodes) :
    (truncPreProof hSA P hAt).arity q =
      (liftedState hSA P hAt (truncDepth P hAt)).inf.pre.arity q
        ((truncPreProof_mem_iff hSA P hAt q).mp hq).1 := by
  classical
  have hv := ((truncPreProof_mem_iff hSA P hAt q).mp hq).1
  unfold truncPreProof
  simp only [hv, ↓reduceDIte]

/-- At every non-bud node of `truncPreProof`, the `(Subst)` chain in `liftedState` has length 0. -/
private theorem trunc_infChain_len_zero (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) {q : List ℕ} (hq : q ∈ (truncPreProof hSA P hAt).nodes)
    (hnone : (truncPreProof hSA P hAt).companion q = none) :
    ((liftedState hSA P hAt (truncDepth P hAt)).inf.getInfSubstChain q
      ((truncPreProof_mem_iff hSA P hAt q).mp hq).1).len = 0 := by
  have hv := ((truncPreProof_mem_iff hSA P hAt q).mp hq).1
  have hlt := truncPreProof_len_lt_of_nonbud hSA P hAt hq hnone
  have hns := (InfPreProof.noSubstBelow_iff _ _).mp
    (liftedState hSA P hAt (truncDepth P hAt)).no_subst q hv hlt
  let ch0 : InfSubstChain (liftedState hSA P hAt (truncDepth P hAt)).inf.pre q hv :=
    { len := 0
      valid_at := fun j hj => by
        have : j = 0 := Nat.eq_zero_of_le_zero hj; subst this; simpa using hv
      is_subst := fun j hj => absurd hj (Nat.not_lt_zero j)
      end_non_subst := by simpa using hns }
  exact (InfSubstChain.unique _ ch0).1

/-- Lemma 6 (`lemm: prd to prminus`, `main.tex:784-856`):
`truncPreProof` is a `(Subst)`-free cyclic pre-proof with the same conclusion as `P`, using only
rule kinds that already appear in `P`. -/
theorem truncate_to_subst_free_preproof (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) :
    let Pr := truncPreProof hSA P hAt
    Pr.conclusion = P.pre.conclusion ∧ Pr.IsSubstFree ∧ Pr.usedRules ⊆ P.pre.usedRules := by
  dsimp only
  set d := truncDepth P hAt
  set st := liftedState hSA P hAt d
  set Pr := truncPreProof hSA P hAt
  refine ⟨?_, ?_, ?_⟩
  · rw [CyclicPreProof.conclusion_eq, truncPreProof_seq_eq hSA P hAt Pr.root_mem,
      ← InfPreProof.conclusion_eq, st.concl_eq]
  · rw [CyclicPreProof.isSubstFree_iff]
    intro q hq hnone
    rw [truncPreProof_rule_eq hSA P hAt hq]
    have hlt := truncPreProof_len_lt_of_nonbud hSA P hAt hq hnone
    exact (InfPreProof.noSubstBelow_iff _ _).mp st.no_subst q _ hlt
  · intro rk hrk
    rw [CyclicPreProof.mem_usedRules_iff] at hrk ⊢
    rcases hrk with ⟨q, hq, hnone, rfl⟩
    have hkq := (truncPreProof_mem_iff hSA P hAt q).mp hq
    set u := fNode st q hkq.1 hkq.2.1
    have hrc := st.rule_corr q hkq.1 u (f_eq_some_fNode st q hkq.1 hkq.2.1)
    have hch0 := trunc_infChain_len_zero hSA P hAt hq hnone
    have htop_eq : q ++ List.replicate (st.inf.getInfSubstChain q hkq.1).len 0 = q := by
      simp [st, d, hch0]
    set chP := P.getSubstBudChain u (fNode_mem st q hkq.1 hkq.2.1).1
    set v := chP.nodes (Fin.last chP.len)
    refine ⟨v, chP.end_spec.1, chP.end_spec.2.1, ?_⟩
    rw [truncPreProof_rule_eq hSA P hAt hq]
    have hrule_top : st.inf.pre.rule (q ++ List.replicate (st.inf.getInfSubstChain q hkq.1).len 0)
        ((st.inf.getInfSubstChain q hkq.1).valid_at _ (le_refl _)) = st.inf.pre.rule q hkq.1 := by
      have : ∀ q' (hq' : st.inf.pre.valid q'), q' = q →
          st.inf.pre.rule q' hq' = st.inf.pre.rule q hkq.1 := by intro q' _ heq; subst q'; rfl
      exact this _ _ htop_eq
    exact hrc.1.symm.trans (congrArg S.ruleKind hrule_top)

end Truncation

section CorrespondingPathAndLemma7

variable {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] {S : CyclicSystem L Var}

/-- Extract the child index `j` at a non-bud step `k` of a cyclic path `π` in `truncPreProof`. -/
private noncomputable def stepChildIdx {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ)
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) :
    Fin ((truncPreProof hSA P hAt).arity (π.node k)) :=
  have hex : ∃ i : Fin ((truncPreProof hSA P hAt).arity (π.node k)),
      π.node (k + 1) = π.node k ++ [i.val] := by
    rcases (CyclicPreProof.cyclicStep_iff _ _ _).mp (π.step k) with hbud | ⟨_, hi⟩
    · rw [hnone] at hbud; cases hbud
    · exact hi
  Classical.choose hex

private theorem stepChildIdx_spec {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ)
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) :
    π.node (k + 1) = π.node k ++ [(stepChildIdx π k hnone).val] :=
  Classical.choose_spec (by
    rcases (CyclicPreProof.cyclicStep_iff _ _ _).mp (π.step k) with hbud | ⟨_, hi⟩
    · rw [hnone] at hbud; cases hbud
    · exact hi : ∃ i : Fin ((truncPreProof hSA P hAt).arity (π.node k)),
        π.node (k + 1) = π.node k ++ [i.val])

/-- For step `k` of `π` in `truncPreProof`, the corresponding node `u_k ∈ P.pre.nodes`. -/
private noncomputable def pathU {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ) : List ℕ :=
  let h := (truncPreProof_mem_iff hSA P hAt (π.node k)).mp (π.mem k)
  fNode (liftedState hSA P hAt (truncDepth P hAt)) (π.node k) h.1 h.2.1

private theorem pathU_mem {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ) :
    pathU π k ∈ P.pre.nodes :=
  let h := (truncPreProof_mem_iff hSA P hAt (π.node k)).mp (π.mem k)
  (fNode_mem (liftedState hSA P hAt (truncDepth P hAt)) (π.node k) h.1 h.2.1).1

/-- For step `k` of `π` in `truncPreProof`, the substitution `σ_k = st.σ (π.node k)`. -/
private noncomputable def pathSigma {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ) :
    Subst L Var :=
  let h := (truncPreProof_mem_iff hSA P hAt (π.node k)).mp (π.mem k)
  (liftedState hSA P hAt (truncDepth P hAt)).σ (π.node k) h.1

private theorem pathU_sigma_bud {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) {k : ℕ}
    {c : List ℕ} (hbud : (truncPreProof hSA P hAt).companion (π.node k) = some c) :
    π.node (k + 1) = c ∧ pathU π (k + 1) = pathU π k ∧ pathSigma π (k + 1) = pathSigma π k := by
  have hnext : π.node (k + 1) = c := by
    rcases (CyclicPreProof.cyclicStep_iff _ _ _).mp (π.step k) with h1 | ⟨hnone, _⟩
    · rw [hbud] at h1; exact Option.some.inj h1.symm
    · rw [hbud] at hnone; cases hnone
  rcases truncCompanion_eq_some_spec hSA P hAt hbud with ⟨hqv, hqlen, m, hm, hc_eq, htag⟩
  rcases (tag_eq_iff _ _ _ _ _).mp htag with ⟨hf_eq, hσ_eq⟩
  refine ⟨hnext, ?_, ?_⟩
  · unfold pathU
    have hcast : ∀ (l₁ l₂ : List ℕ) (h₁ : _) (h₂ : _) (hl₁ : _) (hl₂ : _), l₁ = l₂ →
        fNode (liftedState hSA P hAt (truncDepth P hAt)) l₁ h₁ hl₁ =
          fNode (liftedState hSA P hAt (truncDepth P hAt)) l₂ h₂ hl₂ := by
      rintro _ _ _ _ _ _ rfl; rfl
    exact (hcast _ _ _ _ _ _ hnext).trans hf_eq
  · unfold pathSigma
    have hcast : ∀ (l₁ l₂ : List ℕ) (h₁ : _) (h₂ : _), l₁ = l₂ →
        (liftedState hSA P hAt (truncDepth P hAt)).σ l₁ h₁ =
          (liftedState hSA P hAt (truncDepth P hAt)).σ l₂ h₂ := by
      rintro _ _ _ _ rfl; rfl
    exact (hcast _ _ _ _ hnext).trans hσ_eq

/-- Correspondence data at a non-bud step `k` of `π`: the chain `chP` in `P` ends at `v` with
`pathU π (k + 1) = P.pre.resolveBud (v ++ [j])` and `j < P.pre.arity v`. -/
private theorem pathU_nonbud_spec {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) {k : ℕ}
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) :
    (truncPreProof hSA P hAt).arity (π.node k) =
      P.pre.arity ((P.getSubstBudChain (pathU π k) (pathU_mem π k)).nodes (Fin.last _)) ∧
    pathU π (k + 1) =
      P.pre.resolveBud ((P.getSubstBudChain (pathU π k) (pathU_mem π k)).nodes (Fin.last _) ++
        [(stepChildIdx π k hnone).val]) := by
  set d := truncDepth P hAt
  set st := liftedState hSA P hAt d
  have hkq := (truncPreProof_mem_iff hSA P hAt (π.node k)).mp (π.mem k)
  have hrc := st.rule_corr (π.node k) hkq.1 (pathU π k) (f_eq_some_fNode st _ hkq.1 hkq.2.1)
  have hch0 : (st.inf.getInfSubstChain (π.node k) hkq.1).len = 0 :=
    trunc_infChain_len_zero hSA P hAt (π.mem k) hnone
  have htop_eq : π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0 =
      π.node k := by rw [hch0]; simp
  have har_top : st.inf.pre.arity
      (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0)
      ((st.inf.getInfSubstChain (π.node k) hkq.1).valid_at _ (le_refl _)) =
      st.inf.pre.arity (π.node k) hkq.1 := by
    have : ∀ q' (hq' : st.inf.pre.valid q'), q' = π.node k →
        st.inf.pre.arity q' hq' = st.inf.pre.arity (π.node k) hkq.1 := by
      intro q' _ heq; subst q'; rfl
    exact this _ _ htop_eq
  rcases hrc with ⟨_, har, hf_ch, _⟩
  have har_pr : (truncPreProof hSA P hAt).arity (π.node k) =
      P.pre.arity ((P.getSubstBudChain (pathU π k) (pathU_mem π k)).nodes (Fin.last _)) := by
    rw [truncPreProof_arity_eq hSA P hAt (π.mem k), ← har_top]; exact har
  refine ⟨har_pr, ?_⟩
  set j := stepChildIdx π k hnone
  have hj_inf : j.val < st.inf.pre.arity (π.node k) hkq.1 :=
    Nat.lt_of_lt_of_eq j.isLt (truncPreProof_arity_eq hSA P hAt (π.mem k))
  have hj_top : j.val < st.inf.pre.arity
      (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0)
      ((st.inf.getInfSubstChain (π.node k) hkq.1).valid_at _ (le_refl _)) :=
    Nat.lt_of_lt_of_eq hj_inf har_top.symm
  have hf1 := hf_ch ⟨j.val, hj_top⟩
  have hnode1 : π.node (k + 1) = π.node k ++ [j.val] := stepChildIdx_spec π k hnone
  have harg : (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0) ++
      [j.val] = π.node (k + 1) := by rw [htop_eq, hnode1]
  have hf2 : st.f (π.node (k + 1)) ((truncPreProof_mem_iff hSA P hAt _).mp (π.mem (k + 1))).1 =
      some (P.pre.resolveBud ((P.getSubstBudChain (pathU π k) (pathU_mem π k)).nodes
        (Fin.last _) ++ [j.val])) := by
    have hcast : ∀ (l₁ l₂ : List ℕ) (h₁ : st.inf.pre.valid l₁) (h₂ : st.inf.pre.valid l₂),
        l₁ = l₂ → st.f l₁ h₁ = st.f l₂ h₂ := by rintro _ _ _ _ rfl; rfl
    exact (hcast _ _ _ _ harg.symm).trans hf1
  exact fNode_eq_of_f_eq st
    (hlen := ((truncPreProof_mem_iff hSA P hAt _).mp (π.mem (k + 1))).2.1) hf2

/-- Number of edges in `P` traversed while simulating step `k` of `π` in `truncPreProof`:
`0` for a bud-companion step, and `chP.len + 1 + (1 if v++[j] is a bud else 0)` for a rule step. -/
private noncomputable def segLen {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ) : ℕ :=
  match h : (truncPreProof hSA P hAt).companion (π.node k) with
  | some _ => 0
  | none =>
    let chP := P.getSubstBudChain (pathU π k) (pathU_mem π k)
    let v := chP.nodes (Fin.last chP.len)
    let j := stepChildIdx π k h
    chP.len + 1 + if (P.pre.companion (v ++ [j.val])).isSome then 1 else 0

private theorem segLen_of_bud {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) {k : ℕ} {c : List ℕ}
    (hbud : (truncPreProof hSA P hAt).companion (π.node k) = some c) : segLen π k = 0 := by
  unfold segLen; split <;> simp_all

private theorem segLen_of_nonbud {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) {k : ℕ}
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) :
    segLen π k =
      (P.getSubstBudChain (pathU π k) (pathU_mem π k)).len + 1 +
      if (P.pre.companion ((P.getSubstBudChain (pathU π k) (pathU_mem π k)).nodes (Fin.last _) ++
        [(stepChildIdx π k hnone).val])).isSome then 1 else 0 := by
  unfold segLen; split <;> simp_all

private theorem segLen_pos_of_nonbud {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) {k : ℕ}
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) : 0 < segLen π k := by
  rw [segLen_of_nonbud π hnone]; omega

/-- Cumulative step index `segPos π k` in `π⁺` corresponding to step `k` of `π`. -/
private noncomputable def segPos {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) : ℕ → ℕ
  | 0 => 0
  | k + 1 => segPos π k + segLen π k

private theorem segPos_mono {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) {a b : ℕ} (h : a ≤ b) :
    segPos π a ≤ segPos π b := by
  induction b with
  | zero => have : a = 0 := Nat.eq_zero_of_le_zero h; subst this; exact le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact (ih hab).trans (Nat.le_add_right _ _)
    · have : a = b + 1 := by omega
      subst this; exact le_refl _

/-- Every two consecutive steps of `π` advance `segPos` by at least 1 (no two consecutive buds). -/
private theorem segPos_add_two_gt {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ) :
    segPos π k < segPos π (k + 2) := by
  cases hc : (truncPreProof hSA P hAt).companion (π.node k) with
  | none =>
    have h1 := segLen_pos_of_nonbud π hc
    simp only [segPos]; omega
  | some c =>
    have hnext := (pathU_sigma_bud π hc).1
    have hnone : (truncPreProof hSA P hAt).companion (π.node (k + 1)) = none := by
      rw [hnext]; exact ((truncPreProof hSA P hAt).companion_spec _ (π.mem k) c hc).2.1
    have h2 := segLen_pos_of_nonbud π hnone
    simp only [segPos]; omega

private theorem segPos_unbounded {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (m : ℕ) :
    ∃ k, m < segPos π k := by
  induction m with
  | zero => exact ⟨2, segPos_add_two_gt π 0⟩
  | succ m ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 2, lt_of_le_of_lt hk (segPos_add_two_gt π k)⟩

/-- Given `m : ℕ`, find the unique index `k` such that `segPos π k ≤ m < segPos π (k + 1)`. -/
private theorem exists_segIdx {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (m : ℕ) :
    ∃ k, segPos π k ≤ m ∧ m < segPos π (k + 1) := by
  classical
  have hex := segPos_unbounded π m
  set n := Nat.find hex
  have hn : m < segPos π n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    cases hn0 : n with
    | zero => rw [hn0] at hn; simp [segPos] at hn
    | succ _ => exact Nat.succ_pos _
  refine ⟨n - 1, ?_, ?_⟩
  · have hlt_n : n - 1 < Nat.find hex := by change n - 1 < n; omega
    have hnot : ¬ (m < segPos π (n - 1)) := Nat.find_min hex hlt_n
    omega
  · rwa [Nat.sub_add_cancel hn_pos]

private theorem segIdx_unique {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) {m k₁ k₂ : ℕ}
    (h₁ : segPos π k₁ ≤ m ∧ m < segPos π (k₁ + 1))
    (h₂ : segPos π k₂ ≤ m ∧ m < segPos π (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := segPos_mono π (show k₁ + 1 ≤ k₂ by omega); omega
  · have := segPos_mono π (show k₂ + 1 ≤ k₁ by omega); omega

/-- Node at offset `r < segLen π k` within segment `k` (when `k` is non-bud). -/
private noncomputable def segNode {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ)
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) (r : ℕ) : List ℕ :=
  let chP := P.getSubstBudChain (pathU π k) (pathU_mem π k)
  let v := chP.nodes (Fin.last chP.len)
  let j := stepChildIdx π k hnone
  if hr : r ≤ chP.len then chP.nodes ⟨r, Nat.lt_succ_of_le hr⟩ else v ++ [j.val]

private theorem segNode_le {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ)
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) {r : ℕ}
    (hr : r ≤ (P.getSubstBudChain (pathU π k) (pathU_mem π k)).len) :
    segNode π k hnone r =
      (P.getSubstBudChain (pathU π k) (pathU_mem π k)).nodes ⟨r, Nat.lt_succ_of_le hr⟩ := by
  unfold segNode; simp only [hr, ↓reduceDIte]

private theorem segNode_gt {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ)
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) {r : ℕ}
    (hr : ¬ r ≤ (P.getSubstBudChain (pathU π k) (pathU_mem π k)).len) :
    segNode π k hnone r =
      (P.getSubstBudChain (pathU π k) (pathU_mem π k)).nodes (Fin.last _) ++
        [(stepChildIdx π k hnone).val] := by
  unfold segNode; simp only [hr, ↓reduceDIte]

private theorem segNode_mem {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ)
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none) (r : ℕ) :
    segNode π k hnone r ∈ P.pre.nodes := by
  by_cases hr : r ≤ (P.getSubstBudChain (pathU π k) (pathU_mem π k)).len
  · rw [segNode_le π k hnone hr]
    exact (P.getSubstBudChain (pathU π k) (pathU_mem π k)).mem _
  · rw [segNode_gt π k hnone hr]
    set chP := P.getSubstBudChain (pathU π k) (pathU_mem π k)
    set v := chP.nodes (Fin.last chP.len)
    have hsp := pathU_nonbud_spec π hnone
    have hj : (stepChildIdx π k hnone).val < P.pre.arity v :=
      Nat.lt_of_lt_of_eq (stepChildIdx π k hnone).isLt hsp.1
    exact (P.pre.child_mem v chP.end_spec.1 _).2 ⟨chP.end_spec.2.1, hj⟩

/-- Node `m` of the corresponding infinite path `π⁺` in `P`. -/
private noncomputable def corrNode {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (m : ℕ) : List ℕ :=
  let k := Classical.choose (exists_segIdx π m)
  have hk := Classical.choose_spec (exists_segIdx π m)
  have hnone : (truncPreProof hSA P hAt).companion (π.node k) = none := by
    cases hc : (truncPreProof hSA P hAt).companion (π.node k) with
    | none => rfl
    | some c =>
      have h0 := segLen_of_bud π hc
      have hpos_eq : segPos π (k + 1) = segPos π k := by simp [segPos, h0]
      have hle : segPos π k ≤ m := hk.1
      have hlt : m < segPos π (k + 1) := hk.2
      omega
  segNode π k hnone (m - segPos π k)

private theorem corrNode_eq_segNode {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) {m k : ℕ}
    (hnone : (truncPreProof hSA P hAt).companion (π.node k) = none)
    (hm : segPos π k ≤ m ∧ m < segPos π (k + 1)) :
    corrNode π m = segNode π k hnone (m - segPos π k) := by
  unfold corrNode
  have hk_eq : Classical.choose (exists_segIdx π m) = k :=
    segIdx_unique π (Classical.choose_spec (exists_segIdx π m)) hm
  have hcast : ∀ k₁ k₂ (hn₁ : (truncPreProof hSA P hAt).companion (π.node k₁) = none)
      (hn₂ : (truncPreProof hSA P hAt).companion (π.node k₂) = none), k₁ = k₂ →
      segNode π k₁ hn₁ (m - segPos π k₁) = segNode π k₂ hn₂ (m - segPos π k₂) := by
    rintro _ _ _ _ rfl; rfl
  exact hcast _ _ _ _ hk_eq

private theorem corrNode_at_segPos {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) (k : ℕ) :
    corrNode π (segPos π k) = pathU π k := by
  cases hc : (truncPreProof hSA P hAt).companion (π.node k) with
  | none =>
    have hpos := segLen_pos_of_nonbud π hc
    have hm : segPos π k ≤ segPos π k ∧ segPos π k < segPos π (k + 1) :=
      ⟨le_refl _, by simp [segPos]; omega⟩
    rw [corrNode_eq_segNode π hc hm, Nat.sub_self, segNode_le π k hc (Nat.zero_le _)]
    exact (P.getSubstBudChain (pathU π k) (pathU_mem π k)).start_eq
  | some c =>
    have hbud := pathU_sigma_bud π hc
    have hnone : (truncPreProof hSA P hAt).companion (π.node (k + 1)) = none := by
      rw [hbud.1]; exact ((truncPreProof hSA P hAt).companion_spec _ (π.mem k) c hc).2.1
    have hseg0 : segPos π (k + 1) = segPos π k := by simp [segPos, segLen_of_bud π hc]
    have hpos := segLen_pos_of_nonbud π hnone
    have hm : segPos π (k + 1) ≤ segPos π k ∧ segPos π k < segPos π (k + 1 + 1) := by
      refine ⟨le_of_eq hseg0, ?_⟩
      change segPos π k < segPos π (k + 1) + segLen π (k + 1)
      rw [hseg0]; omega
    rw [corrNode_eq_segNode π hnone hm, hseg0, Nat.sub_self,
      segNode_le π (k + 1) hnone (Nat.zero_le _)]
    exact ((P.getSubstBudChain (pathU π (k + 1)) (pathU_mem π (k + 1))).start_eq).trans hbud.2.1

/-- Definition of Corresponding Path (`main.tex:860-873`): every infinite path `π` in
`truncPreProof` lifts to an infinite path `π⁺` in `P`. -/
noncomputable def correspondingPath {hSA : S.SatisfiesSubstApp} {P : CyclicProof S}
    {hAt : P.pre.AllSubstAtomic} (π : (truncPreProof hSA P hAt).CyclicPath) :
    P.pre.CyclicPath where
  node := corrNode π
  mem m := by
    rcases exists_segIdx π m with ⟨k, hk⟩
    have hnone : (truncPreProof hSA P hAt).companion (π.node k) = none := by
      cases hc : (truncPreProof hSA P hAt).companion (π.node k) with
      | none => rfl
      | some c =>
        have : segPos π (k + 1) = segPos π k := by simp [segPos, segLen_of_bud π hc]
        omega
    rw [corrNode_eq_segNode π hnone hk]
    exact segNode_mem π k hnone _
  step m := by
    rcases exists_segIdx π m with ⟨k, hmk⟩
    have hnone : (truncPreProof hSA P hAt).companion (π.node k) = none := by
      cases hc : (truncPreProof hSA P hAt).companion (π.node k) with
      | none => rfl
      | some c =>
        have : segPos π (k + 1) = segPos π k := by simp [segPos, segLen_of_bud π hc]
        omega
    set chP := P.getSubstBudChain (pathU π k) (pathU_mem π k)
    set v := chP.nodes (Fin.last chP.len)
    set j := stepChildIdx π k hnone
    have hlen_k := segLen_of_nonbud π hnone
    have hr_lt : m - segPos π k < segLen π k := by simp only [segPos] at hmk; omega
    rw [corrNode_eq_segNode π hnone hmk]
    by_cases hr1 : m - segPos π k < chP.len
    · have hm1 : segPos π k ≤ m + 1 ∧ m + 1 < segPos π (k + 1) := by
        simp only [segPos] at hmk ⊢; rw [hlen_k] at hr_lt ⊢
        dsimp only [chP] at hr1; omega
      rw [corrNode_eq_segNode π hnone hm1]
      have hsub : m + 1 - segPos π k = (m - segPos π k) + 1 := by omega
      rw [segNode_le π k hnone (le_of_lt hr1), hsub, segNode_le π k hnone (Nat.succ_le_of_lt hr1)]
      exact (CyclicProof.nextSubstBud_spec P.pre (chP.mem ⟨m - segPos π k, by omega⟩)
        (chP.step ⟨m - segPos π k, hr1⟩)).2.1
    · by_cases hr2 : m - segPos π k = chP.len
      · have hsp := pathU_nonbud_spec π hnone
        have hj_lt : j.val < P.pre.arity v := Nat.lt_of_lt_of_eq j.isLt hsp.1
        cases hcb : P.pre.companion (v ++ [j.val]) with
        | none =>
          have hlen_val : segLen π k = chP.len + 1 := by
            rw [hlen_k]; dsimp only [chP, v, j] at hcb ⊢; simp [hcb]
          have hpos_eq : m + 1 = segPos π (k + 1) := by
            simp only [segPos, hlen_val]; omega
          rw [hpos_eq, corrNode_at_segPos π (k + 1), hsp.2, P.pre.resolveBud_of_none hcb,
            hr2, segNode_le π k hnone (le_refl _)]
          rw [CyclicPreProof.cyclicStep_iff]
          exact Or.inr ⟨chP.end_spec.2.1, ⟨j.val, hj_lt⟩, rfl⟩
        | some c =>
          have hlen_val : segLen π k = chP.len + 2 := by
            rw [hlen_k]; dsimp only [chP, v, j] at hcb ⊢; simp [hcb]
          have hm1 : segPos π k ≤ m + 1 ∧ m + 1 < segPos π (k + 1) := by
            simp only [segPos, hlen_val]; omega
          rw [corrNode_eq_segNode π hnone hm1]
          have hsub : m + 1 - segPos π k = chP.len + 1 := by omega
          rw [hr2, segNode_le π k hnone (le_refl _), hsub,
            segNode_gt π k hnone (Nat.not_succ_le_self _)]
          rw [CyclicPreProof.cyclicStep_iff]
          exact Or.inr ⟨chP.end_spec.2.1, ⟨j.val, hj_lt⟩, rfl⟩
      · have hcb_some : (P.pre.companion (v ++ [j.val])).isSome = true := by
          by_contra hnot
          rw [Bool.not_eq_true] at hnot
          have hlen_val : segLen π k = chP.len + 1 := by
            rw [hlen_k]; dsimp only [chP, v, j] at hnot ⊢; simp [hnot]
          omega
        rcases Option.isSome_iff_exists.mp hcb_some with ⟨c, hcb⟩
        have hlen_val : segLen π k = chP.len + 2 := by
          rw [hlen_k]; dsimp only [chP, v, j] at hcb ⊢; simp [hcb]
        have hr_eq : m - segPos π k = chP.len + 1 := by omega
        have hpos_eq : m + 1 = segPos π (k + 1) := by simp only [segPos, hlen_val]; omega
        have hsp := pathU_nonbud_spec π hnone
        rw [hpos_eq, corrNode_at_segPos π (k + 1), hsp.2, P.pre.resolveBud_of_some hcb,
          hr_eq, segNode_gt π k hnone (Nat.not_succ_le_self _)]
        rw [CyclicPreProof.cyclicStep_iff]
        exact Or.inl hcb

/-- Lemma 7 (`lemm: trace from plus to minus`, `main.tex:875-899`):
For every infinite path `π` in `truncPreProof`, if `correspondingPath π` has an infinitely
progressing trace in `P`, then `π` has an infinitely progressing trace in `truncPreProof`. -/
theorem trace_from_plus_to_minus (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) (π : (truncPreProof hSA P hAt).CyclicPath)
    (hplus : P.pre.HasInfProgressingTrace (correspondingPath π)) :
    (truncPreProof hSA P hAt).HasInfProgressingTrace π := by
  classical
  set d := truncDepth P hAt
  set st := liftedState hSA P hAt d
  let Pr := truncPreProof hSA P hAt
  rcases (CyclicPreProof.hasInfProgressingTrace_iff _ _).mp hplus with
    ⟨jP, CP, progP, hstepP, hinfP⟩
  rcases segPos_unbounded π jP with ⟨k₀, hk₀_gt⟩
  have hk₀_le : ∀ t, jP ≤ segPos π (k₀ + t) := fun t =>
    (le_of_lt hk₀_gt).trans (segPos_mono π (Nat.le_add_right k₀ t))
  let CM : ℕ → S.IndAtom := fun t =>
    S.substAtom (CP (segPos π (k₀ + t) - jP)) (pathSigma π (k₀ + t))
  let progM : ℕ → Bool := fun t =>
    match Pr.companion (π.node (k₀ + t)) with
    | some _ => false
    | none =>
      let chP := P.getSubstBudChain (pathU π (k₀ + t)) (pathU_mem π (k₀ + t))
      progP (segPos π (k₀ + t) + chP.len - jP)
  have hstep_all : ∀ t,
      Pr.CyclicStepTrace (π.node (k₀ + t)) (π.node (k₀ + t + 1)) (CM t) (CM (t + 1)) (progM t) ∧
      (∀ r < segLen π (k₀ + t),
        progP (segPos π (k₀ + t) + r - jP) = true → progM t = true) := by
    intro t
    set k := k₀ + t
    have hk_le : jP ≤ segPos π k := hk₀_le t
    cases hc : Pr.companion (π.node k) with
    | some c =>
      have hbud := pathU_sigma_bud π hc
      have hseg0 : segLen π k = 0 := segLen_of_bud π hc
      have hpos1 : segPos π (k + 1) = segPos π k := by simp [segPos, hseg0]
      have hprog_f : progM t = false := by dsimp only [progM]; rw [hc]
      have hC_eq : CM (t + 1) = CM t := by
        dsimp only [CM]
        have hk1 : k₀ + (t + 1) = k + 1 := by omega
        rw [hk1, hpos1, hbud.2.2]
      have hstep_k : P.pre.CyclicStepTrace ((correspondingPath π).node (segPos π k))
          ((correspondingPath π).node (segPos π k + 1))
          (CP (segPos π k - jP)) (CP (segPos π k - jP + 1)) (progP (segPos π k - jP)) := by
        have h := hstepP (segPos π k - jP)
        have hadd : jP + (segPos π k - jP) = segPos π k := Nat.add_sub_of_le hk_le
        simpa [hadd] using h
      have hC_mem_u : CP (segPos π k - jP) ∈ S.antAtoms (P.pre.seq (pathU π k)) := by
        have hnode_eq : (correspondingPath π).node (segPos π k) = pathU π k :=
          corrNode_at_segPos π k
        rw [hnode_eq] at hstep_k
        rcases (CyclicPreProof.cyclicStepTrace_iff _ _ _ _ _ _).mp hstep_k with
          ⟨_, _, ha, _⟩ | ⟨_, _, _, hts⟩
        · exact ha
        · exact (S.traceStep_mem hts).1
      have hC_mem_q : CM t ∈ S.antAtoms (Pr.seq (π.node k)) := by
        have hkq := (truncPreProof_mem_iff hSA P hAt (π.node k)).mp (π.mem k)
        rw [truncPreProof_seq_eq hSA P hAt (π.mem k),
          st.seq_eq (π.node k) hkq.1 (pathU π k) (f_eq_some_fNode st _ hkq.1 hkq.2.1)]
        exact S.substAtom_mem _ hC_mem_u
      refine ⟨?_, fun r hr => absurd hr (by omega)⟩
      rw [CyclicPreProof.cyclicStepTrace_iff]
      exact Or.inl ⟨by rw [hbud.1]; exact hc, hprog_f, hC_mem_q, hC_eq⟩
    | none =>
      have hprog_eq : progM t =
          progP (segPos π k + (P.getSubstBudChain (pathU π k) (pathU_mem π k)).len - jP) := by
        dsimp only [progM]; rw [hc]
      set chP := P.getSubstBudChain (pathU π k) (pathU_mem π k)
      set v := chP.nodes (Fin.last chP.len)
      set j := stepChildIdx π k hc
      have hlen_k := segLen_of_nonbud π hc
      have hsp := pathU_nonbud_spec π hc
      have hj_lt : j.val < P.pre.arity v := Nat.lt_of_lt_of_eq j.isLt hsp.1
      have hlen_ge : chP.len + 1 ≤ segLen π k := by
        rw [hlen_k]; dsimp only [chP]; omega
      -- Step 1: Analyze the `chP` prefix `[segPos π k, segPos π k + chP.len)` of `π⁺`.
      have hch_step : ∀ r : Fin chP.len,
          P.pre.CyclicStepTrace (chP.nodes r.castSucc) (chP.nodes r.succ)
            (CP (segPos π k + r.val - jP)) (CP (segPos π k + (r.val + 1) - jP))
            (progP (segPos π k + r.val - jP)) := by
        intro r
        have hr_in : segPos π k ≤ segPos π k + r.val ∧ segPos π k + r.val < segPos π (k + 1) := by
          simp only [segPos]; omega
        have hr1_in : segPos π k ≤ segPos π k + r.val + 1 ∧
            segPos π k + r.val + 1 < segPos π (k + 1) := by
          simp only [segPos]; omega
        have hnode_r : (correspondingPath π).node (segPos π k + r.val) = chP.nodes r.castSucc := by
          change corrNode π _ = _
          rw [corrNode_eq_segNode π hc hr_in, Nat.add_sub_cancel_left,
            segNode_le π k hc (le_of_lt r.isLt)]; rfl
        have hnode_r1 : (correspondingPath π).node (segPos π k + r.val + 1) = chP.nodes r.succ := by
          change corrNode π _ = _
          rw [corrNode_eq_segNode π hc hr1_in]
          have hsub : segPos π k + r.val + 1 - segPos π k = r.val + 1 := by omega
          rw [hsub, segNode_le π k hc (Nat.succ_le_of_lt r.isLt)]; rfl
        have hst := hstepP (segPos π k + r.val - jP)
        have hadd : jP + (segPos π k + r.val - jP) = segPos π k + r.val := by omega
        have hidx1 : segPos π k + r.val - jP + 1 = segPos π k + (r.val + 1) - jP := by omega
        rw [hadd, hnode_r, hnode_r1, hidx1] at hst
        exact hst
      have hch_tr := chP.trace_eq_substFrom
        (fun r : Fin (chP.len + 1) => CP (segPos π k + r.val - jP))
        (fun r : Fin chP.len => progP (segPos π k + r.val - jP))
        hch_step
      have ha_u_eq : CP (segPos π k - jP) =
          S.substAtom (CP (segPos π k + chP.len - jP)) (chP.substFrom 0 (Nat.zero_le _)) := by
        simpa using hch_tr.2 0 (Nat.zero_le _)
      -- Step 2: Analyze the rule step at `segPos π k + chP.len` from `v` to `v ++ [j.val]`.
      have hv_in : segPos π k ≤ segPos π k + chP.len ∧
          segPos π k + chP.len < segPos π (k + 1) := by
        simp only [segPos]; omega
      have hnode_v : (correspondingPath π).node (segPos π k + chP.len) = v := by
        change corrNode π _ = _
        rw [corrNode_eq_segNode π hc hv_in, Nat.add_sub_cancel_left,
          segNode_le π k hc (le_refl _)]; rfl
      have hnode_vj : (correspondingPath π).node (segPos π k + chP.len + 1) = v ++ [j.val] := by
        cases hcb : P.pre.companion (v ++ [j.val]) with
        | none =>
          have hlen_val : segLen π k = chP.len + 1 := by
            rw [hlen_k]; dsimp only [chP, v, j] at hcb ⊢; simp [hcb]
          have hpos_eq : segPos π k + chP.len + 1 = segPos π (k + 1) := by
            simp only [segPos, hlen_val]; omega
          change corrNode π _ = _
          rw [hpos_eq, corrNode_at_segPos π (k + 1), hsp.2, P.pre.resolveBud_of_none hcb]
        | some c =>
          have hlen_val : segLen π k = chP.len + 2 := by
            rw [hlen_k]; dsimp only [chP, v, j] at hcb ⊢; simp [hcb]
          have hv1_in : segPos π k ≤ segPos π k + chP.len + 1 ∧
              segPos π k + chP.len + 1 < segPos π (k + 1) := by
            simp only [segPos, hlen_val]; omega
          change corrNode π _ = _
          rw [corrNode_eq_segNode π hc hv1_in]
          have hsub : segPos π k + chP.len + 1 - segPos π k = chP.len + 1 := by omega
          rw [hsub, segNode_gt π k hc (Nat.not_succ_le_self _)]
      have hrule_tr_raw := hstepP (segPos π k + chP.len - jP)
      have hadd_v : jP + (segPos π k + chP.len - jP) = segPos π k + chP.len := by omega
      rw [hadd_v, hnode_v, hnode_vj] at hrule_tr_raw
      have hrule_ts : S.TraceStep (P.pre.rule v) (P.pre.seq v) (P.pre.prems v)
          ⟨j.val, hj_lt⟩ (CP (segPos π k + chP.len - jP))
          (CP (segPos π k + chP.len - jP + 1)) (progP (segPos π k + chP.len - jP)) := by
        rcases (CyclicPreProof.cyclicStepTrace_iff _ _ _ _ _ _).mp hrule_tr_raw with
          ⟨hbud_v, _⟩ | ⟨_, i', hi'_eq, hts⟩
        · rw [chP.end_spec.2.1] at hbud_v; cases hbud_v
        · have hij' : i'.val = j.val :=
            List.singleton_inj.mp (List.append_inj_right' hi'_eq.symm rfl)
          have hfin : i' = ⟨j.val, hj_lt⟩ := Fin.ext hij'
          rwa [hfin] at hts
      -- Step 3: Optional final bud step if `v ++ [j.val]` is a bud in `P`.
      have hnext_atom_and_prog :
          CP (segPos π (k + 1) - jP) = CP (segPos π k + chP.len - jP + 1) ∧
          (∀ r < segLen π k, progP (segPos π k + r - jP) = true → progM t = true) := by
        cases hcb : P.pre.companion (v ++ [j.val]) with
        | none =>
          have hlen_val : segLen π k = chP.len + 1 := by
            rw [hlen_k]; dsimp only [chP, v, j] at hcb ⊢; simp [hcb]
          have hpos_eq : segPos π (k + 1) = segPos π k + chP.len + 1 := by
            simp only [segPos, hlen_val]; omega
          refine ⟨by congr 1; omega, ?_⟩
          intro r hr htrue
          rw [hlen_val] at hr
          by_cases hrl : r < chP.len
          · have hfalse := hch_tr.1 ⟨r, hrl⟩
            rw [htrue] at hfalse; cases hfalse
          · have hreq : r = chP.len := by omega
            subst hreq; rwa [hprog_eq]
        | some c =>
          have hlen_val : segLen π k = chP.len + 2 := by
            rw [hlen_k]; dsimp only [chP, v, j] at hcb ⊢; simp [hcb]
          have hpos_eq : segPos π (k + 1) = segPos π k + chP.len + 2 := by
            simp only [segPos, hlen_val]; omega
          have hbud_tr := hstepP (segPos π k + chP.len + 1 - jP)
          have hadd_b : jP + (segPos π k + chP.len + 1 - jP) = segPos π k + chP.len + 1 := by omega
          rw [hadd_b, hnode_vj] at hbud_tr
          have hbud_res : progP (segPos π k + chP.len + 1 - jP) = false ∧
              CP (segPos π k + chP.len + 1 - jP + 1) = CP (segPos π k + chP.len + 1 - jP) := by
            rcases (CyclicPreProof.cyclicStepTrace_iff _ _ _ _ _ _).mp hbud_tr with
              ⟨_, hpf, _, hceq⟩ | ⟨hnone_b, _⟩
            · exact ⟨hpf, hceq⟩
            · rw [hcb] at hnone_b; cases hnone_b
          refine ⟨?_, ?_⟩
          · have h1 : segPos π (k + 1) - jP = segPos π k + chP.len + 1 - jP + 1 := by omega
            have h2 : segPos π k + chP.len + 1 - jP = segPos π k + chP.len - jP + 1 := by omega
            rw [h1, hbud_res.2, h2]
          · intro r hr htrue
            rw [hlen_val] at hr
            by_cases hrl : r < chP.len
            · have hfalse := hch_tr.1 ⟨r, hrl⟩
              rw [htrue] at hfalse; cases hfalse
            · by_cases hreq : r = chP.len
              · subst hreq; rwa [hprog_eq]
              · have hr1 : r = chP.len + 1 := by omega
                subst hr1
                have hfalse := hbud_res.1
                have heq_idx : segPos π k + (chP.len + 1) - jP = segPos π k + chP.len + 1 - jP := by
                  omega
                rw [heq_idx, hfalse] at htrue; cases htrue
      -- Step 4: Invoke `st.rule_corr` at `π.node k` (with `chI.len = 0`, `chainSubst = Subst.id`).
      have hkq := (truncPreProof_mem_iff hSA P hAt (π.node k)).mp (π.mem k)
      have hrc := st.rule_corr (π.node k) hkq.1 (pathU π k) (f_eq_some_fNode st _ hkq.1 hkq.2.1)
      have hch0 : (st.inf.getInfSubstChain (π.node k) hkq.1).len = 0 :=
        trunc_infChain_len_zero hSA P hAt (π.mem k) hc
      have hch_id : (st.inf.getInfSubstChain (π.node k) hkq.1).chainSubst = Subst.id :=
        (st.inf.getInfSubstChain (π.node k) hkq.1).chainSubst_eq_id_of_len_zero hch0
      have htop_eq : π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0 =
          π.node k := by rw [hch0]; simp
      rcases hrc with ⟨_, har_top, _, htr_corr⟩
      have har_q_top : st.inf.pre.arity
          (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0)
          ((st.inf.getInfSubstChain (π.node k) hkq.1).valid_at _ (le_refl _)) =
          st.inf.pre.arity (π.node k) hkq.1 := by
        have : ∀ q' (hq' : st.inf.pre.valid q'), q' = π.node k →
            st.inf.pre.arity q' hq' = st.inf.pre.arity (π.node k) hkq.1 := by
          intro q' _ heq; subst q'; rfl
        exact this _ _ htop_eq
      have hj_inf : j.val < st.inf.pre.arity (π.node k) hkq.1 :=
        Nat.lt_of_lt_of_eq j.isLt (truncPreProof_arity_eq hSA P hAt (π.mem k))
      have hj_top : j.val < st.inf.pre.arity
          (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0)
          ((st.inf.getInfSubstChain (π.node k) hkq.1).valid_at _ (le_refl _)) :=
        Nat.lt_of_lt_of_eq hj_inf har_q_top.symm
      have ha_u_mem : CP (segPos π k - jP) ∈ S.antAtoms (P.pre.seq (pathU π k)) := by
        have hseq_u := chP.seq_eq_substFrom 0 (Nat.zero_le _)
        have h0 : chP.nodes ⟨0, Nat.zero_lt_succ _⟩ = pathU π k := chP.start_eq
        rw [h0] at hseq_u
        rw [ha_u_eq, hseq_u]
        exact S.substAtom_mem _ (S.traceStep_mem hrule_ts).1
      have hts_cast : S.TraceStep (P.pre.rule v) (P.pre.seq v) (P.pre.prems v)
          (Fin.cast har_top ⟨j.val, hj_top⟩) (CP (segPos π k + chP.len - jP))
          (CP (segPos π k + chP.len - jP + 1)) (progP (segPos π k + chP.len - jP)) :=
        traceStep_cast rfl rfl rfl (fun _ => rfl) rfl rfl rfl hrule_ts
      rcases htr_corr ⟨j.val, hj_top⟩ (CP (segPos π k - jP)) (CP (segPos π k + chP.len - jP))
          (CP (segPos π k + chP.len - jP + 1)) (progP (segPos π k + chP.len - jP))
          ha_u_mem ha_u_eq hts_cast with ⟨a_top, ha_top_eq, hts_top⟩
      rw [hch_id, S.substAtom_id] at ha_top_eq
      have hrule_top : st.inf.pre.rule
          (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0)
          ((st.inf.getInfSubstChain (π.node k) hkq.1).valid_at _ (le_refl _)) =
          Pr.rule (π.node k) := by
        rw [truncPreProof_rule_eq hSA P hAt (π.mem k)]
        have : ∀ q' (hq' : st.inf.pre.valid q'), q' = π.node k →
            st.inf.pre.rule q' hq' = st.inf.pre.rule (π.node k) hkq.1 := by
          intro q' _ heq; subst q'; rfl
        exact this _ _ htop_eq
      have hseq_top : st.inf.pre.seq
          (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0)
          ((st.inf.getInfSubstChain (π.node k) hkq.1).valid_at _ (le_refl _)) =
          Pr.seq (π.node k) := by
        rw [truncPreProof_seq_eq hSA P hAt (π.mem k)]
        have : ∀ q' (hq' : st.inf.pre.valid q'), q' = π.node k →
            st.inf.pre.seq q' hq' = st.inf.pre.seq (π.node k) hkq.1 := by
          intro q' _ heq; subst q'; rfl
        exact this _ _ htop_eq
      have har_pr_top : st.inf.pre.arity
          (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0)
          ((st.inf.getInfSubstChain (π.node k) hkq.1).valid_at _ (le_refl _)) =
          Pr.arity (π.node k) := by
        rw [truncPreProof_arity_eq hSA P hAt (π.mem k)]; exact har_q_top
      have hσ_next : st.σ
          ((π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0) ++ [j.val])
          ((st.inf.pre.valid_child _ _ j.val).2 hj_top) = pathSigma π (k + 1) := by
        unfold pathSigma
        have harg : (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0) ++
            [j.val] = π.node (k + 1) := by rw [htop_eq, stepChildIdx_spec π k hc]
        have : ∀ l₁ l₂ (h₁ : st.inf.pre.valid l₁) (h₂ : st.inf.pre.valid l₂), l₁ = l₂ →
            st.σ l₁ h₁ = st.σ l₂ h₂ := by rintro _ _ _ _ rfl; rfl
        exact this _ _ _ _ harg
      have hts_pr : S.TraceStep (Pr.rule (π.node k)) (Pr.seq (π.node k)) (Pr.prems (π.node k)) j
          (CM t) (CM (t + 1)) (progM t) := by
        rw [hprog_eq]
        refine traceStep_cast har_pr_top.symm hrule_top.symm hseq_top.symm ?_ rfl ?_ ?_ hts_top
        · intro i
          rw [CyclicPreProof.prems_apply, InfPreProof.prems_apply]
          have hch_mem : π.node k ++ [i.val] ∈ Pr.nodes :=
            (Pr.child_mem (π.node k) (π.mem k) i.val).2 ⟨hc, i.isLt⟩
          rw [truncPreProof_seq_eq hSA P hAt hch_mem]
          have harg : π.node k ++ [i.val] =
              (π.node k ++ List.replicate (st.inf.getInfSubstChain (π.node k) hkq.1).len 0) ++
                [(Fin.cast har_pr_top.symm i).val] := by simp [htop_eq]
          have : ∀ l₁ l₂ (h₁ : st.inf.pre.valid l₁) (h₂ : st.inf.pre.valid l₂), l₁ = l₂ →
              st.inf.pre.seq l₁ h₁ = st.inf.pre.seq l₂ h₂ := by rintro _ _ _ _ rfl; rfl
          exact this _ _ _ _ harg
        · exact ha_top_eq.symm
        · dsimp only [CM]
          have hk1 : k₀ + (t + 1) = k + 1 := by omega
          rw [hk1, hnext_atom_and_prog.1, hσ_next]
      refine ⟨?_, hnext_atom_and_prog.2⟩
      rw [CyclicPreProof.cyclicStepTrace_iff]
      exact Or.inr ⟨hc, j, stepChildIdx_spec π k hc, hts_pr⟩
  rw [CyclicPreProof.hasInfProgressingTrace_iff]
  refine ⟨k₀, CM, progM, fun t => (hstep_all t).1, ?_⟩
  intro N
  rcases hinfP (segPos π (k₀ + N) - jP) with ⟨m, hm_ge, hm_true⟩
  have hm_pos : segPos π (k₀ + N) ≤ jP + m := by have := hk₀_le N; omega
  rcases exists_segIdx π (jP + m) with ⟨k, hk_le, hk_lt⟩
  have hk_ge : k₀ + N ≤ k := by
    by_contra hlt
    have hle : k + 1 ≤ k₀ + N := by omega
    have := segPos_mono π hle
    omega
  let t := k - k₀
  have hkt : k₀ + t = k := by omega
  have htN : t ≥ N := by omega
  refine ⟨t, htN, ?_⟩
  have hr_lt : jP + m - segPos π (k₀ + t) < segLen π (k₀ + t) := by
    rw [hkt]; simp only [segPos] at hk_lt; omega
  have hidx : segPos π (k₀ + t) + (jP + m - segPos π (k₀ + t)) - jP = m := by
    rw [hkt]; omega
  exact (hstep_all t).2 (jP + m - segPos π (k₀ + t)) hr_lt (by rwa [hidx])

/-- The `(Subst)`-free cyclic proof obtained by truncating `liftedState`. -/
noncomputable def truncProof (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) : CyclicProof S where
  pre := truncPreProof hSA P hAt
  gtc := (CyclicPreProof.globalTraceCondition_iff _).mpr fun π =>
    trace_from_plus_to_minus hSA P hAt π
      ((CyclicPreProof.globalTraceCondition_iff _).mp P.gtc (correspondingPath π))

/-- General Atomic Substitution Admissibility Theorem (the abstract backbone of Theorems 2, 3, 4,
and 5): for any `CyclicSystem` satisfying `SatisfiesSubstApp`, every atomic cyclic proof `P` yields
a `(Subst)`-free cyclic proof with the same conclusion and using only rule kinds already present in
`P`. -/
theorem atomic_subst_admissible_rules (hSA : S.SatisfiesSubstApp) (P : CyclicProof S)
    (hAt : P.pre.AllSubstAtomic) :
    ∃ Q : CyclicProof S,
      Q.pre.conclusion = P.pre.conclusion ∧
      Q.pre.IsSubstFree ∧
      Q.pre.usedRules ⊆ P.pre.usedRules :=
  ⟨truncProof hSA P hAt, truncate_to_subst_free_preproof hSA P hAt⟩

end CorrespondingPathAndLemma7

end Papers.arxiv_2510_14749
