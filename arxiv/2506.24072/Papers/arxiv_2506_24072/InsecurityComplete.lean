module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.InsecuritySound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Completeness Helpers for the `K`-Bounded Protocol Insecurity NP Verifier

This module establishes the modular completeness lemmas for the components of `insecurityCheck`
(`dpToSessCheck_complete`, `sessionCheck_complete`, `sigmaMapCheck_complete`), together with
subterm-commutation under atomic substitutions, interleaving schedule extraction (`mkTaggedXi`),
and bit-length bounds on well-formed DAG nodes (`encDagNode_length_le_of_wellFormed`).

## Main results

* `Papers.arxiv_2506_24072.subterms_apply_of_atomic`: atomic variable renamings commute with
  `Term.subterms` on normalized terms whose images remain normalized.
* `Papers.arxiv_2506_24072.encDagNode_length_le_of_wellFormed`: polynomial bit-length bound for
  each node in a well-formed DAG with bounded atoms.
* `Papers.arxiv_2506_24072.dpToSessCheck_complete`, `sessionCheck_complete`,
  `sigmaMapCheck_complete`: componentwise completeness of the polynomial-time verifier.
-/

public section

namespace Papers.arxiv_2506_24072

open Turing.MultiTapeTM

private theorem list_getD_eq''' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Subterms under atomic substitutions -/

/-- A substitution mapping variables to variables or names commutes with `Term.subterms` on
normalized terms whose image is normalized. -/
theorem subterms_apply_of_atomic {τ : Subst ℕ ℕ ℕ} {t : Term ℕ ℕ ℕ}
    (hatom : ∀ x ∈ t.vars, (∃ a, τ.toFun x = .name a) ∨ (∃ y, τ.toFun x = .var y))
    (hnorm : Term.IsNormalized 0 t) (hnorm' : Term.IsNormalized 0 (τ.apply t)) :
    Term.subterms idKey (τ.apply t) = (Term.subterms idKey t).image τ.apply := by
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n →
      (∀ x ∈ t.vars, (∃ a, τ.toFun x = .name a) ∨ (∃ y, τ.toFun x = .var y)) →
      Term.IsNormalized 0 t → Term.IsNormalized 0 (τ.apply t) →
      Term.subterms idKey (τ.apply t) = (Term.subterms idKey t).image τ.apply from
    h t.treeSize t le_rfl hatom hnorm hnorm'
  intro n
  induction n with
  | zero => intro t ht; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht ha hn hn'
    cases t with
    | var x =>
      rcases ha x (by simp) with ⟨a, hx⟩ | ⟨y, hx⟩
      · simp [hx]
      · simp [hx]
    | name a => simp
    | pk k => simp
    | pair u v =>
      simp only [Term.treeSize_pair] at ht
      have hnu : Term.IsNormalized 0 u :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hnv : Term.IsNormalized 0 v :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have hnu' : Term.IsNormalized 0 (τ.apply u) :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn' (by
          rw [Subst.apply_pair, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hnv' : Term.IsNormalized 0 (τ.apply v) :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn' (by
          rw [Subst.apply_pair, Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      rw [Subst.apply_pair, Term.subterms_pair, Term.subterms_pair, Finset.image_insert,
        Finset.image_union, Subst.apply_pair,
        ih u (by omega) (fun x hx => ha x (by simp [hx])) hnu hnu',
        ih v (by omega) (fun x hx => ha x (by simp [hx])) hnv hnv']
    | senc u v =>
      simp only [Term.treeSize_senc] at ht
      have hnu : Term.IsNormalized 0 u :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hnv : Term.IsNormalized 0 v :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      have hnu' : Term.IsNormalized 0 (τ.apply u) :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn' (by
          rw [Subst.apply_senc, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hnv' : Term.IsNormalized 0 (τ.apply v) :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn' (by
          rw [Subst.apply_senc, Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      rw [Subst.apply_senc, Term.subterms_senc, Term.subterms_senc, Finset.image_insert,
        Finset.image_union, Subst.apply_senc,
        ih u (by omega) (fun x hx => ha x (by simp [hx])) hnu hnu',
        ih v (by omega) (fun x hx => ha x (by simp [hx])) hnv hnv']
    | aenc u k =>
      simp only [Term.treeSize_aenc] at ht
      have hnu : Term.IsNormalized 0 u :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn (by
          rw [Term.subterms_aenc]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Term.self_mem_subterms _ _))))
      have hnu' : Term.IsNormalized 0 (τ.apply u) :=
        Term.isNormalized_of_mem_subterms (keyToName := idKey) hn' (by
          rw [Subst.apply_aenc, Term.subterms_aenc]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Term.self_mem_subterms _ _))))
      rw [Subst.apply_aenc, Term.subterms_aenc, Term.subterms_aenc, Finset.image_insert,
        Finset.image_insert, Finset.image_insert, Subst.apply_aenc, Subst.apply_pk,
        Subst.apply_name, ih u (by omega) (fun x hx => ha x (by simpa using hx)) hnu hnu']
    | xor ls =>
      have hsp := Term.isNormalized_xor_spec hn
      rw [Subst.apply_xor] at hn' ⊢
      have hsp' := Term.isNormalized_xor_spec hn'
      have hfac1 : (Term.xor ls).factors.toFinset = ls.toFinset := by
        ext u
        rw [Multiset.mem_toFinset, Term.mem_factors_iff_mem_stdFactors hn (by simp), hsp.2.2.2]
      have hfac2 : (Term.xor (ls.map τ.apply)).factors.toFinset = (ls.map τ.apply).toFinset := by
        ext u
        rw [Multiset.mem_toFinset, Term.mem_factors_iff_mem_stdFactors hn' (by simp), hsp'.2.2.2]
      have hmap_finset : (ls.map τ.apply).toFinset = ls.toFinset.image τ.apply := by
        ext x; simp
      rw [Term.subterms_xor_eq, Term.subterms_xor_eq, hfac1, hfac2, Finset.image_insert,
        Subst.apply_xor, hmap_finset, Finset.image_biUnion, Finset.biUnion_image]
      congr 1
      refine Finset.biUnion_congr rfl (fun u hu => ?_)
      have hul : u ∈ ls := List.mem_toFinset.mp hu
      have hlt : u.treeSize < (Term.xor ls).treeSize := Term.treeSize_lt_xor hul
      have hu_sub : u ∈ Term.subterms idKey (.xor ls) := by
        rw [Term.subterms_xor_eq, hfac1]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨u, hu, Term.self_mem_subterms _ _⟩)
      have ha_u : ∀ x ∈ u.vars, (∃ a, τ.toFun x = .name a) ∨ (∃ y, τ.toFun x = .var y) :=
        fun x hx => ha x (Term.vars_subset_of_mem_subterms hu_sub hx)
      exact ih u (by omega) ha_u (hsp.2.2.1 u hul).2.2
        (hsp'.2.2.1 (τ.apply u) (List.mem_map_of_mem hul)).2.2

/-! ### Interleaving schedule extraction -/

/-- Extracting `(sessionIdx, stepIdx)` pairs from an `IsInterleavingPrefix` witness list `tag`. -/
def mkTaggedXi {K : ℕ} {α : Type*} (tag : List (Fin K × α)) : List (ℕ × ℕ) :=
  tag.attach.mapIdx (fun p ⟨e, _⟩ =>
    (e.1.val, ((tag.take p).filter (fun q => q.1 == e.1)).length))

theorem mkTaggedXi_length {K : ℕ} {α : Type*} (tag : List (Fin K × α)) :
    (mkTaggedXi tag).length = tag.length := by
  simp [mkTaggedXi]

theorem mkTaggedXi_getElem {K : ℕ} {α : Type*} (tag : List (Fin K × α))
    {p : ℕ} (hp : p < tag.length) :
    (mkTaggedXi tag)[p]'(by rw [mkTaggedXi_length]; exact hp) =
      ((tag[p]'hp).1.val, ((tag.take p).filter (fun q => q.1 == (tag[p]'hp).1)).length) := by
  simp [mkTaggedXi]

/-- The element at position `p` in `l` with `P l[p] = true` sits at index
`((l.take p).filter P).length` in `l.filter P`. -/
theorem filter_getElem_of_take_length {α : Type*} (l : List α) (P : α → Bool) :
    ∀ {p : ℕ} (hp : p < l.length), P (l[p]'hp) = true →
      ∃ hm : ((l.take p).filter P).length < (l.filter P).length,
        (l.filter P)[((l.take p).filter P).length]'hm = l[p]'hp := by
  induction l with
  | nil => intro p hp; cases hp
  | cons a as ih =>
    intro p hp hP
    cases p with
    | zero =>
      simp only [List.getElem_cons_zero] at hP ⊢
      refine ⟨by simp [hP], by simp [hP]⟩
    | succ p' =>
      have hp' : p' < as.length := by simpa using hp
      have hP' : P (as[p']'hp') = true := by simpa using hP
      rcases ih hp' hP' with ⟨hm, hget⟩
      by_cases hPa : P a = true
      · refine ⟨by simp [hPa, hm], ?_⟩
        simpa [hPa] using hget
      · have hPaf : P a = false := Bool.eq_false_iff.mpr hPa
        refine ⟨by simp [hPaf, hm], ?_⟩
        simpa [hPaf] using hget

/-- If `q < p` and `P l[q] = true`, then `(l.take q).filter P` is strictly shorter than
`(l.take p).filter P`. -/
theorem filter_take_length_lt {α : Type*} (l : List α) (P : α → Bool)
    {q p : ℕ} (hqp : q < p) (hp : p ≤ l.length)
    (hPq : P (l[q]'(lt_of_lt_of_le hqp hp)) = true) :
    ((l.take q).filter P).length < ((l.take p).filter P).length := by
  have hq : q < (l.take p).length := by rw [List.length_take]; omega
  have htake : (l.take p).take q = l.take q := by
    rw [List.take_take, Nat.min_eq_left (le_of_lt hqp)]
  have hP' : P ((l.take p)[q]'hq) = true := by simpa [List.getElem_take] using hPq
  have hres := filter_getElem_of_take_length (l.take p) P hq hP'
  rw [htake] at hres
  exact hres.1

/-- If `(l.take p).filter P` is nonempty, its last matching position `q < p` satisfies
`((l.take q).filter P).length + 1 = ((l.take p).filter P).length`. -/
theorem exists_pred_filter_take {α : Type*} (l : List α) (P : α → Bool)
    {p : ℕ} (hp : p ≤ l.length) (hpos : 0 < ((l.take p).filter P).length) :
    ∃ q, ∃ hqp : q < p, P (l[q]'(lt_of_lt_of_le hqp hp)) = true ∧
      ((l.take q).filter P).length + 1 = ((l.take p).filter P).length := by
  induction p with
  | zero => simp at hpos
  | succ p ih =>
    have hpl : p < l.length := by omega
    have hts : l.take (p + 1) = l.take p ++ [l[p]'hpl] := List.take_succ_eq_append_getElem hpl
    rw [hts, List.filter_append] at hpos ⊢
    by_cases hPp : P (l[p]'hpl) = true
    · refine ⟨p, Nat.lt_succ_self p, hPp, ?_⟩
      simp [hPp]
    · have hPf : P (l[p]'hpl) = false := Bool.eq_false_iff.mpr hPp
      simp only [List.filter_cons, hPf, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil] at hpos ⊢
      rcases ih (by omega) hpos with ⟨q, hqp, hPq, hlen⟩
      exact ⟨q, lt_trans hqp (Nat.lt_succ_self p), hPq, hlen⟩

/-- The length of a list tagged by `Fin K` equals the sum of its per-tag filter lengths. -/
theorem length_eq_sum_filter_fin {K : ℕ} {α : Type*} (l : List (Fin K × α)) :
    l.length = ∑ s : Fin K, (l.filter (fun q => q.1 == s)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons, ih]
    have hadd : ∑ s : Fin K, (if (x.1 == s) = true then 1 else 0) = 1 := by
      have heq : (fun s : Fin K => if (x.1 == s) = true then 1 else 0) =
          (fun s : Fin K => if s = x.1 then 1 else 0) := by
        funext s
        by_cases h : s = x.1
        · subst h; simp
        · have hne : x.1 ≠ s := Ne.symm h
          simp [h, hne]
      rw [heq]; simp
    have hsplit : ∑ s : Fin K,
        (if (x.1 == s) = true then x :: xs.filter (fun q => q.1 == s)
          else xs.filter (fun q => q.1 == s)).length =
        (∑ s : Fin K, (xs.filter (fun q => q.1 == s)).length) +
        (∑ s : Fin K, if (x.1 == s) = true then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases h : (x.1 == s) = true <;> simp [h]
    rw [hsplit, hadd]

/-! ### Bit-length bound on well-formed DAG nodes -/

/-- Bit-length bound for every `DagNode` in a well-formed DAG whose atoms are `< B` and whose
length is `≤ N`. -/
theorem encDagNode_length_le_of_wellFormed {nodes : List DagNode}
    (hwf : DagWellFormed nodes) {B N bNat : ℕ}
    (hlen : nodes.length ≤ N)
    (hatoms : ∀ i (hi : i < nodes.length),
      Term.AtomsIn (Finset.range B) (Finset.range B)
        ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)))
    (hbNat : ∀ x, x < max (max B N) 7 → (encNat x).length ≤ bNat) :
    ∀ nd ∈ nodes, (encDagNode nd).length ≤ 6 * bNat + 3 + N * (2 * bNat + 1) := by
  intro nd hnd
  rcases List.mem_iff_getElem.mp hnd with ⟨i, hi, rfl⟩
  have hwf_i : nodeWellFormedBool nodes i = true :=
    ((dagWellFormed_iff nodes).mp hwf i hi).1
  rw [nodeWellFormedBool_eq, list_getD_eq''' nodes defaultDagNode hi] at hwf_i
  have htag_le : nodes[i].tag ≤ 6 := dagWellFormed_tag_le hwf hi
  have htag_b : (encNat nodes[i].tag).length ≤ bNat := hbNat _ (by omega)
  have hcases : nodes[i].tag = 0 ∨ nodes[i].tag = 1 ∨ nodes[i].tag = 2 ∨ nodes[i].tag = 3 ∨
      nodes[i].tag = 4 ∨ nodes[i].tag = 5 ∨ nodes[i].tag = 6 := by omega
  have hfields : nodes[i].arg1 < max (max B N) 7 ∧
      nodes[i].arg2 < max (max B N) 7 ∧
      nodes[i].factors.length ≤ N ∧
      ∀ f ∈ nodes[i].factors, f < max (max B N) 7 := by
    rcases hcases with ht | ht | ht | ht | ht | ht | ht
    · have ha1 : nodes[i].arg1 < B := by
        have hat := hatoms i hi
        rw [evalDag_getElem_eq_var hi ht, Term.atomsIn_iff_subterms] at hat
        exact Finset.mem_range.mp (hat.1 _ (by simp))
      have h2 : nodes[i].arg2 = 0 ∧ nodes[i].factors = [] := by
        simpa [ht] using hwf_i
      exact ⟨by omega, by omega, by simp [h2.2], fun _ hf => by simp [h2.2] at hf⟩
    · have ha1 : nodes[i].arg1 < B := by
        have hat := hatoms i hi
        rw [evalDag_getElem_eq_name hi ht, Term.atomsIn_iff_subterms] at hat
        exact Finset.mem_range.mp (hat.2 _ (by simp))
      have h2 : nodes[i].arg2 = 0 ∧ nodes[i].factors = [] := by
        simpa [ht] using hwf_i
      exact ⟨by omega, by omega, by simp [h2.2], fun _ hf => by simp [h2.2] at hf⟩
    · have h2 : ((nodes[i].arg1 < i ∧
          (nodes.getD nodes[i].arg1 defaultDagNode).tag = 1) ∧
          nodes[i].arg2 = 0) ∧ nodes[i].factors = [] := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hwf_i
      exact ⟨by omega, by omega, by simp [h2.2], fun _ hf => by simp [h2.2] at hf⟩
    · have h2 : (nodes[i].arg1 < i ∧ nodes[i].arg2 < i) ∧ nodes[i].factors = [] := by
        simpa [ht] using hwf_i
      exact ⟨by omega, by omega, by simp [h2.2], fun _ hf => by simp [h2.2] at hf⟩
    · have h2 : (nodes[i].arg1 < i ∧ nodes[i].arg2 < i) ∧ nodes[i].factors = [] := by
        simpa [ht] using hwf_i
      exact ⟨by omega, by omega, by simp [h2.2], fun _ hf => by simp [h2.2] at hf⟩
    · have h2 : ((nodes[i].arg1 < i ∧ nodes[i].arg2 < i) ∧
          (nodes.getD nodes[i].arg2 defaultDagNode).tag = 2) ∧ nodes[i].factors = [] := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hwf_i
      exact ⟨by omega, by omega, by simp [h2.2], fun _ hf => by simp [h2.2] at hf⟩
    · rcases evalDag_getElem_eq_xor hwf hi ht with ⟨_, hpw, hall, _⟩
      have h2 : (((nodes[i].arg1 = 0 ∧ nodes[i].arg2 = 0) ∧ 2 ≤ nodes[i].factors.length) ∧
          strictlyIncreasingBool nodes[i].factors = true) ∧
          ∀ f ∈ nodes[i].factors, f < i ∧
            isStdNonZeroNode (nodes.getD f defaultDagNode) = true := by
        simpa [-List.getD_eq_getElem?_getD, ht] using hwf_i
      have hnd : nodes[i].factors.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hpw
      have hsub : nodes[i].factors.toFinset ⊆ Finset.range N := by
        intro f hf
        have hfl := (hall f (List.mem_toFinset.mp hf)).1
        exact Finset.mem_range.mpr (by omega)
      have hflen : nodes[i].factors.length ≤ N := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact le_trans (Finset.card_le_card hsub) (by simp)
      exact ⟨by omega, by omega, hflen, fun f hf => by have := (hall f hf).1; omega⟩
  have hfac_enc : (encList encNat nodes[i].factors).length ≤ N * (2 * bNat + 1) :=
    le_trans (length_encList_le encNat nodes[i].factors (fun f hf => hbNat f (hfields.2.2.2 f hf)))
      (Nat.mul_le_mul_right _ hfields.2.2.1)
  have ha1_b := hbNat _ hfields.1
  have ha2_b := hbNat _ hfields.2.1
  have hlen_node : (encDagNode nodes[i]).length =
      2 * (encNat nodes[i].tag).length + 1 +
      (2 * (encNat nodes[i].arg1).length + 1 +
        (2 * (encNat nodes[i].arg2).length + 1 + (encList encNat nodes[i].factors).length)) := by
    rw [encDagNode_apply, encDagNodeFields, length_encPair, length_encPair, length_encPair]
  omega

/-! ### Componentwise completeness of `dpToSessCheck`, `sessionCheck`, and `sigmaMapCheck` -/

/-- Completeness of `dpToSessCheck` for an identity embedding `dpToSess` between well-formed DAGs.
-/
theorem dpToSessCheck_complete {dpNodes sessNodes : List DagNode} {dpToSess : List ℕ}
    (hwf_dp : DagWellFormed dpNodes) (hwf_sess : DagWellFormed sessNodes)
    (hlen : dpToSess.length = dpNodes.length)
    (hspec : ∀ i (hi : i < dpNodes.length),
      dpToSess.getD i 0 < sessNodes.length ∧
      (evalDag sessNodes).getD (dpToSess.getD i 0) (.name 0) =
        (evalDag dpNodes)[i]'(by rw [evalDag_length]; exact hi)) :
    dpToSessCheck dpNodes sessNodes dpToSess = true := by
  rw [dpToSessCheck_eq_true_iff]
  refine ⟨hlen, ?_, ?_⟩
  · intro j hj
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨i, hi, rfl⟩
    have hil : i < dpNodes.length := by simpa [hlen] using hi
    have hlt := (hspec i hil).1
    rwa [list_getD_eq''' dpToSess 0 hi] at hlt
  · intro i hi
    have hki := (hspec i hi).1
    have heq := (hspec i hi).2
    rw [evalDag_getD_eq_getElem sessNodes hki] at heq
    rw [list_getD_eq''' dpNodes defaultDagNode hi,
      list_getD_eq''' sessNodes defaultDagNode hki]
    have htag_eq : sessNodes[dpToSess.getD i 0].tag = dpNodes[i].tag := by
      rw [← evalDag_ctorTag hwf_sess hki, ← evalDag_ctorTag hwf_dp hi, heq]
    refine ⟨htag_eq, ?_⟩
    have hle := dagWellFormed_tag_le hwf_dp hi
    have hc : dpNodes[i].tag = 0 ∨ dpNodes[i].tag = 1 ∨ dpNodes[i].tag = 2 ∨ dpNodes[i].tag = 3 ∨
        dpNodes[i].tag = 4 ∨ dpNodes[i].tag = 5 ∨ dpNodes[i].tag = 6 := by omega
    rcases hc with ht | ht | ht | ht | ht | ht | ht
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 0 := htag_eq.trans ht
      rw [evalDag_getElem_eq_var hki ht', evalDag_getElem_eq_var hi ht] at heq
      simpa [-List.getD_eq_getElem?_getD, ht] using Term.var.inj heq
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 1 := htag_eq.trans ht
      rw [evalDag_getElem_eq_name hki ht', evalDag_getElem_eq_name hi ht] at heq
      simpa [-List.getD_eq_getElem?_getD, ht] using Term.name.inj heq
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 2 := htag_eq.trans ht
      rcases evalDag_getElem_eq_pk hwf_dp hi ht with ⟨h1, ht1, he1⟩
      rcases evalDag_getElem_eq_pk hwf_sess hki ht' with ⟨h1', ht1', he1'⟩
      rw [he1', he1] at heq
      have hkeq := Term.pk.inj heq
      have h1l := lt_trans h1 hi
      have h1'l := lt_trans h1' hki
      have h1eq : (evalDag sessNodes)[sessNodes[dpToSess.getD i 0].arg1]'(by
          rw [evalDag_length]; exact h1'l) =
          (evalDag sessNodes)[dpToSess.getD dpNodes[i].arg1 0]'(by
          rw [evalDag_length]; exact (hspec _ h1l).1) := by
        rw [← evalDag_getD_eq_getElem sessNodes (hspec _ h1l).1, (hspec _ h1l).2,
          evalDag_getElem_eq_name h1l ht1, ← hkeq, evalDag_getElem_eq_name h1'l ht1']
      have harg := (evalDag_nodup hwf_sess).getElem_inj_iff.mp h1eq
      simpa [-List.getD_eq_getElem?_getD, ht] using harg
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 3 := htag_eq.trans ht
      rcases evalDag_getElem_eq_pair hwf_dp hi ht with ⟨h1, h2, he1⟩
      rcases evalDag_getElem_eq_pair hwf_sess hki ht' with ⟨h1', h2', he1'⟩
      rw [he1', he1, Term.pair.injEq] at heq
      have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
      have h1s := (hspec _ h1l).2; have h2s := (hspec _ h2l).2
      rw [evalDag_getD_eq_getElem sessNodes (hspec _ h1l).1] at h1s
      rw [evalDag_getD_eq_getElem sessNodes (hspec _ h2l).1] at h2s
      have ha1 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.1.trans h1s.symm)
      have ha2 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.2.trans h2s.symm)
      simpa [-List.getD_eq_getElem?_getD, ht] using And.intro ha1 ha2
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 4 := htag_eq.trans ht
      rcases evalDag_getElem_eq_senc hwf_dp hi ht with ⟨h1, h2, he1⟩
      rcases evalDag_getElem_eq_senc hwf_sess hki ht' with ⟨h1', h2', he1'⟩
      rw [he1', he1, Term.senc.injEq] at heq
      have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
      have h1s := (hspec _ h1l).2; have h2s := (hspec _ h2l).2
      rw [evalDag_getD_eq_getElem sessNodes (hspec _ h1l).1] at h1s
      rw [evalDag_getD_eq_getElem sessNodes (hspec _ h2l).1] at h2s
      have ha1 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.1.trans h1s.symm)
      have ha2 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.2.trans h2s.symm)
      simpa [-List.getD_eq_getElem?_getD, ht] using And.intro ha1 ha2
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 5 := htag_eq.trans ht
      rcases evalDag_getElem_eq_aenc hwf_dp hi ht with ⟨h1, h2, ht2, _, _, he1⟩
      rcases evalDag_getElem_eq_aenc hwf_sess hki ht' with ⟨h1', h2', ht2', _, _, he1'⟩
      rw [he1', he1, Term.aenc.injEq] at heq
      have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
      have h1s := (hspec _ h1l).2; have h2s := (hspec _ h2l).2
      rw [evalDag_getD_eq_getElem sessNodes (hspec _ h1l).1] at h1s
      rw [evalDag_getD_eq_getElem sessNodes (hspec _ h2l).1] at h2s
      rcases evalDag_getElem_eq_pk hwf_dp h2l ht2 with ⟨_, _, hpk⟩
      rcases evalDag_getElem_eq_pk hwf_sess (lt_trans h2' hki) ht2' with ⟨_, _, hpk'⟩
      have h2eq : (evalDag sessNodes)[sessNodes[dpToSess.getD i 0].arg2]'(by
          rw [evalDag_length]; exact lt_trans h2' hki) =
          (evalDag sessNodes)[dpToSess.getD dpNodes[i].arg2 0]'(by
          rw [evalDag_length]; exact (hspec _ h2l).1) := by
        rw [hpk', h2s, hpk, heq.2]
      have ha1 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.1.trans h1s.symm)
      have ha2 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp h2eq
      simpa [-List.getD_eq_getElem?_getD, ht] using And.intro ha1 ha2
    · have ht' : sessNodes[dpToSess.getD i 0].tag = 6 := htag_eq.trans ht
      rcases evalDag_getElem_eq_xor hwf_dp hi ht with ⟨_, hpw, hall, _⟩
      rcases evalDag_getElem_eq_xor hwf_sess hki ht' with ⟨_, hpw', hall', _⟩
      have hsf := ((evalDag_injective_and_xor hwf_dp).2 i hi ht).2
      have hsf' := ((evalDag_injective_and_xor hwf_sess).2 (dpToSess.getD i 0) hki ht').2
      rw [heq] at hsf'
      have hset : (sessNodes[dpToSess.getD i 0].factors.map
          (fun f => (evalDag sessNodes).getD f (.name 0))).toFinset =
          (dpNodes[i].factors.map
            (fun f => (evalDag dpNodes).getD f (.name 0))).toFinset := hsf'.symm.trans hsf
      have hmem_f : ∀ f ∈ dpNodes[i].factors,
          dpToSess.getD f 0 ∈ sessNodes[dpToSess.getD i 0].factors := by
        intro f hf
        have hfl := lt_trans (hall f hf).1 hi
        have hfm : (evalDag dpNodes).getD f (.name 0) ∈
            (sessNodes[dpToSess.getD i 0].factors.map
              (fun g => (evalDag sessNodes).getD g (.name 0))).toFinset := by
          rw [hset, List.mem_toFinset]; exact List.mem_map_of_mem hf
        rw [List.mem_toFinset, List.mem_map] at hfm
        rcases hfm with ⟨g, hg, hgeq⟩
        have hgl := lt_trans (hall' g hg).1 hki
        rw [evalDag_getD_eq_getElem sessNodes hgl, evalDag_getD_eq_getElem dpNodes hfl,
          ← (hspec f hfl).2,
          evalDag_getD_eq_getElem sessNodes (hspec f hfl).1] at hgeq
        have hgf := (evalDag_nodup hwf_sess).getElem_inj_iff.mp hgeq
        exact hgf ▸ hg
      have hnd : dpNodes[i].factors.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hpw
      have hnd' : sessNodes[dpToSess.getD i 0].factors.Nodup :=
        List.Pairwise.imp (fun h => ne_of_lt h) hpw'
      have hnd_img : (dpNodes[i].factors.map (fun f => dpToSess.getD f 0)).Nodup := by
        refine List.Nodup.map_on (fun f₁ hf₁ f₂ hf₂ heq_f => ?_) hnd
        have h1l := lt_trans (hall f₁ hf₁).1 hi
        have h2l := lt_trans (hall f₂ hf₂).1 hi
        have he1 := (hspec f₁ h1l).2
        have he2 := (hspec f₂ h2l).2
        rw [heq_f] at he1
        exact (evalDag_nodup hwf_dp).getElem_inj_iff.mp (he1.symm.trans he2)
      have hsub1 : (dpNodes[i].factors.map (fun f => dpToSess.getD f 0)).toFinset ⊆
          sessNodes[dpToSess.getD i 0].factors.toFinset := by
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        rcases hx with ⟨f, hf, rfl⟩
        exact List.mem_toFinset.mpr (hmem_f f hf)
      have hsub2 : sessNodes[dpToSess.getD i 0].factors.toFinset ⊆
          (dpNodes[i].factors.map (fun f => dpToSess.getD f 0)).toFinset := by
        intro g hg
        have hgl := lt_trans (hall' g (List.mem_toFinset.mp hg)).1 hki
        have hgm : (evalDag sessNodes).getD g (.name 0) ∈
            (dpNodes[i].factors.map
              (fun f => (evalDag dpNodes).getD f (.name 0))).toFinset := by
          rw [← hset, List.mem_toFinset]
          exact List.mem_map_of_mem (List.mem_toFinset.mp hg)
        rw [List.mem_toFinset, List.mem_map] at hgm
        rcases hgm with ⟨f, hf, hfeq⟩
        have hfl := lt_trans (hall f hf).1 hi
        rw [evalDag_getD_eq_getElem dpNodes hfl, ← (hspec f hfl).2,
          evalDag_getD_eq_getElem sessNodes (hspec f hfl).1,
          evalDag_getD_eq_getElem sessNodes hgl] at hfeq
        have hfg := (evalDag_nodup hwf_sess).getElem_inj_iff.mp hfeq
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨f, hf, hfg⟩
      have hlen_eq : sessNodes[dpToSess.getD i 0].factors.length = dpNodes[i].factors.length := by
        have hcard := congrArg Finset.card (Finset.Subset.antisymm hsub2 hsub1)
        rwa [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup hnd_img,
          List.length_map] at hcard
      simpa [-List.getD_eq_getElem?_getD, ht] using And.intro hlen_eq hmem_f

/-- Completeness of `sessionCheck` for a valid session witness `sw` agreeing with `ses.honSubst`
on all nodes reachable from `dp.roles[sw.roleIdx].steps`. -/
theorem sessionCheck_complete {dp : DagProtocol} {sessNodes : List DagNode}
    {dpRank sessRank : List ℕ} {ses : Session ℕ ℕ ℕ} {sw : DagSessionWitness}
    (hwf : dp.WellFormed) (hwf_sess : DagWellFormed sessNodes)
    (hdpR : dagRankCheck dp.nodes dpRank = true)
    (hsessR : dagRankCheck sessNodes sessRank = true)
    (hval : ses.Valid 0 dp.toProtocol)
    (hidx : sw.roleIdx < dp.roles.length)
    (hreq : (dp.roles[sw.roleIdx]'hidx).toRole dp.nodes = ses.role)
    (hlen : sw.tauMap.length = dp.nodes.length)
    (htau : ∀ i (hi : i < dp.nodes.length),
      let r := dp.roles[sw.roleIdx]'hidx
      let reach :=
        downClosure dp.nodes (initMaskOfIndices dp.nodes.length (roleStepIndices r.steps))
      sw.tauMap.getD i 0 < sessNodes.length ∧
      (reach.getD i false = true →
        (evalDag sessNodes).getD (sw.tauMap.getD i 0) (.name 0) =
          ses.honSubst.apply ((evalDag dp.nodes)[i]'(by rw [evalDag_length]; exact hi)))) :
    sessionCheck dp.nodes sessNodes dpRank sessRank dp.roles sw = true := by
  have hdpR_snd := (dagRankCheck_sound hwf.1 hdpR).2
  have hsessR_snd := (dagRankCheck_sound hwf_sess hsessR).2
  let r := dp.roles[sw.roleIdx]'hidx
  have hr_val := hwf.2.2.1 r (List.getElem_mem hidx)
  let reach := downClosure dp.nodes (initMaskOfIndices dp.nodes.length (roleStepIndices r.steps))
  rw [sessionCheck_eq_true_iff]
  refine ⟨hidx, hlen, ?_, ?_⟩
  · intro j hj
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨i, hi, rfl⟩
    have hil : i < dp.nodes.length := by simpa [hlen] using hi
    have hlt := (htau i hil).1
    rwa [list_getD_eq''' sw.tauMap 0 hi] at hlt
  · intro i hi
    rw [list_getD_eq''' dp.roles defaultDagRole hidx]
    by_cases hri : reach.getD i false = true
    · right
      have hki := (htau i hi).1
      have heq := (htau i hi).2 hri
      rw [evalDag_getD_eq_getElem sessNodes hki] at heq
      dsimp only
      rw [list_getD_eq''' dp.nodes defaultDagNode hi,
        list_getD_eq''' sessNodes defaultDagNode hki]
      have hle := dagWellFormed_tag_le hwf.1 hi
      have hc : dp.nodes[i].tag = 0 ∨ dp.nodes[i].tag = 1 ∨ dp.nodes[i].tag = 2 ∨
          dp.nodes[i].tag = 3 ∨ dp.nodes[i].tag = 4 ∨ dp.nodes[i].tag = 5 ∨
          dp.nodes[i].tag = 6 := by omega
      rcases hc with ht | ht | ht | ht | ht | ht | ht
      · rw [evalDag_getElem_eq_var hi ht, Subst.apply_var] at heq
        have hu_in : Term.var dp.nodes[i].arg1 ∈
            Term.subtermsSet idKey (stepTerms ses.role.steps) := by
          rw [← evalDag_getElem_eq_var hi ht, ← hreq, DagRole.toRole_steps,
            ← roleStepIndices_eval dp.nodes r.steps]
          exact (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) hi).mp hri
        have hxv : dp.nodes[i].arg1 ∈ Term.varsSet (stepTerms ses.role.steps) := by
          rcases Term.mem_subtermsSet.mp hu_in with ⟨u, hu, hvu⟩
          exact Term.mem_varsSet.mpr ⟨u, hu, Term.vars_subset_of_mem_subterms hvu (by simp)⟩
        by_cases hag : isAgVarNode dp.nodes r.steps i = true
        · have hxag : dp.nodes[i].arg1 ∈ ses.role.agVars := by
            rw [← hreq]
            exact (isAgVarNode_eq_true_iff hwf.1 r.initTerms hr_val.2 hi ht).mp hag
          rcases hval.2.1 _ hxag with ⟨a, ha⟩
          have ht1 : sessNodes[sw.tauMap.getD i 0].tag = 1 := by
            have hct := evalDag_ctorTag hwf_sess hki; rw [heq, ha] at hct; exact hct.symm
          simpa [-List.getD_eq_getElem?_getD, ht, hag, r] using ht1
        · have hagf : isAgVarNode dp.nodes r.steps i = false := Bool.eq_false_iff.mpr hag
          have hxnot : dp.nodes[i].arg1 ∉ ses.role.agVars := by
            intro hmem
            rw [← hreq] at hmem
            exact hag ((isAgVarNode_eq_true_iff hwf.1 r.initTerms hr_val.2 hi ht).mpr hmem)
          have hxint : dp.nodes[i].arg1 ∈ ses.role.intVars :=
            (Role.mem_intVars_iff _ _).mpr ⟨hxv, hxnot⟩
          rcases hval.2.2.1 _ hxint with ⟨y, hy⟩
          have ht0 : sessNodes[sw.tauMap.getD i 0].tag = 0 := by
            have hct := evalDag_ctorTag hwf_sess hki; rw [heq, hy] at hct; exact hct.symm
          simpa [-List.getD_eq_getElem?_getD, ht, hagf, r] using ht0
      · rw [evalDag_getElem_eq_name hi ht, Subst.apply_name] at heq
        have ht' : sessNodes[sw.tauMap.getD i 0].tag = 1 := by
          have hct := evalDag_ctorTag hwf_sess hki; rw [heq] at hct; exact hct.symm
        rw [evalDag_getElem_eq_name hki ht'] at heq
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro ht' (Term.name.inj heq)
      · rcases evalDag_getElem_eq_pk hwf.1 hi ht with ⟨h1, ht1, he1⟩
        rw [he1, Subst.apply_pk] at heq
        have ht' : sessNodes[sw.tauMap.getD i 0].tag = 2 := by
          have hct := evalDag_ctorTag hwf_sess hki; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_pk hwf_sess hki ht' with ⟨h1', ht1', he1'⟩
        rw [he1'] at heq
        have hkeq := Term.pk.inj heq
        have h1l := lt_trans h1 hi
        have h1'l := lt_trans h1' hki
        have h1r : reach.getD dp.nodes[i].arg1 false = true := by
          rw [downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) h1l]
          have hrp := (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2)
            hi).mp hri
          rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, hui⟩
          exact Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui
            (by rw [he1, evalDag_getElem_eq_name h1l ht1]; simp)⟩
        have h1eq : (evalDag sessNodes)[sessNodes[sw.tauMap.getD i 0].arg1]'(by
            rw [evalDag_length]; exact h1'l) =
            (evalDag sessNodes)[sw.tauMap.getD dp.nodes[i].arg1 0]'(by
            rw [evalDag_length]; exact (htau _ h1l).1) := by
          rw [← evalDag_getD_eq_getElem sessNodes (htau _ h1l).1, (htau _ h1l).2 h1r,
            evalDag_getElem_eq_name h1l ht1, Subst.apply_name, ← hkeq,
            evalDag_getElem_eq_name h1'l ht1']
        have ha1 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp h1eq
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro ht' ha1
      · rcases evalDag_getElem_eq_pair hwf.1 hi ht with ⟨h1, h2, he1⟩
        rw [he1, Subst.apply_pair] at heq
        have ht' : sessNodes[sw.tauMap.getD i 0].tag = 3 := by
          have hct := evalDag_ctorTag hwf_sess hki; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_pair hwf_sess hki ht' with ⟨h1', h2', he1'⟩
        rw [he1', Term.pair.injEq] at heq
        have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
        have hrp := (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2)
          hi).mp hri
        rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, hui⟩
        have h1r : reach.getD dp.nodes[i].arg1 false = true :=
          (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) h1l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui (by
              rw [he1, Term.subterms_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Term.self_mem_subterms _ _)))⟩)
        have h2r : reach.getD dp.nodes[i].arg2 false = true :=
          (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) h2l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui (by
              rw [he1, Term.subterms_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Term.self_mem_subterms _ _)))⟩)
        have h1s := (htau _ h1l).2 h1r; have h2s := (htau _ h2l).2 h2r
        rw [evalDag_getD_eq_getElem sessNodes (htau _ h1l).1] at h1s
        rw [evalDag_getD_eq_getElem sessNodes (htau _ h2l).1] at h2s
        have ha1 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.1.trans h1s.symm)
        have ha2 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.2.trans h2s.symm)
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro (And.intro ht' ha1) ha2
      · rcases evalDag_getElem_eq_senc hwf.1 hi ht with ⟨h1, h2, he1⟩
        rw [he1, Subst.apply_senc] at heq
        have ht' : sessNodes[sw.tauMap.getD i 0].tag = 4 := by
          have hct := evalDag_ctorTag hwf_sess hki; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_senc hwf_sess hki ht' with ⟨h1', h2', he1'⟩
        rw [he1', Term.senc.injEq] at heq
        have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
        have hrp := (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2)
          hi).mp hri
        rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, hui⟩
        have h1r : reach.getD dp.nodes[i].arg1 false = true :=
          (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) h1l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui (by
              rw [he1, Term.subterms_senc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Term.self_mem_subterms _ _)))⟩)
        have h2r : reach.getD dp.nodes[i].arg2 false = true :=
          (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) h2l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui (by
              rw [he1, Term.subterms_senc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Term.self_mem_subterms _ _)))⟩)
        have h1s := (htau _ h1l).2 h1r; have h2s := (htau _ h2l).2 h2r
        rw [evalDag_getD_eq_getElem sessNodes (htau _ h1l).1] at h1s
        rw [evalDag_getD_eq_getElem sessNodes (htau _ h2l).1] at h2s
        have ha1 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.1.trans h1s.symm)
        have ha2 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.2.trans h2s.symm)
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro (And.intro ht' ha1) ha2
      · rcases evalDag_getElem_eq_aenc hwf.1 hi ht with ⟨h1, h2, ht2, _, _, he1⟩
        rw [he1, Subst.apply_aenc] at heq
        have ht' : sessNodes[sw.tauMap.getD i 0].tag = 5 := by
          have hct := evalDag_ctorTag hwf_sess hki; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_aenc hwf_sess hki ht' with ⟨h1', h2', ht2', _, _, he1'⟩
        rw [he1', Term.aenc.injEq] at heq
        have h1l := lt_trans h1 hi; have h2l := lt_trans h2 hi
        rcases evalDag_getElem_eq_pk hwf.1 h2l ht2 with ⟨_, _, hpk⟩
        rcases evalDag_getElem_eq_pk hwf_sess (lt_trans h2' hki) ht2' with ⟨_, _, hpk'⟩
        have hrp := (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2)
          hi).mp hri
        rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, hui⟩
        have h1r : reach.getD dp.nodes[i].arg1 false = true :=
          (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) h1l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui (by
              rw [he1, Term.subterms_aenc]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Term.self_mem_subterms _ _))))⟩)
        have h2r : reach.getD dp.nodes[i].arg2 false = true :=
          (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) h2l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui (by
              rw [he1, hpk]; simp)⟩)
        have h1s := (htau _ h1l).2 h1r; have h2s := (htau _ h2l).2 h2r
        rw [evalDag_getD_eq_getElem sessNodes (htau _ h1l).1] at h1s
        rw [evalDag_getD_eq_getElem sessNodes (htau _ h2l).1] at h2s
        have h2eq : (evalDag sessNodes)[sessNodes[sw.tauMap.getD i 0].arg2]'(by
            rw [evalDag_length]; exact lt_trans h2' hki) =
            (evalDag sessNodes)[sw.tauMap.getD dp.nodes[i].arg2 0]'(by
            rw [evalDag_length]; exact (htau _ h2l).1) := by
          rw [hpk', h2s, hpk, Subst.apply_pk, heq.2]
        have ha1 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp (heq.1.trans h1s.symm)
        have ha2 := (evalDag_nodup hwf_sess).getElem_inj_iff.mp h2eq
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro (And.intro ht' ha1) ha2
      · rcases evalDag_getElem_eq_xor_list hwf.1 hi ht with ⟨ts, hts_eq, hts_pw, _, hts_set, _⟩
        rcases evalDag_getElem_eq_xor hwf.1 hi ht with ⟨_, hpw, hall, _⟩
        rw [hts_eq, Subst.apply_xor] at heq
        have ht' : sessNodes[sw.tauMap.getD i 0].tag = 6 := by
          have hct := evalDag_ctorTag hwf_sess hki; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_xor hwf_sess hki ht' with ⟨_, hpw', hall', _⟩
        have hnorm_img : Term.IsNormalized 0 (.xor (ts.map ses.honSubst.apply)) :=
          heq ▸ isNormalized_evalDag hwf_sess hki
        have himg_pw : (ts.map ses.honSubst.apply).Pairwise (· < ·) :=
          Term.isNormalized_xor_pairwise hnorm_img
        have himg_sp := Term.isNormalized_xor_spec hnorm_img
        have hsf' := ((evalDag_injective_and_xor hwf_sess).2 (sw.tauMap.getD i 0) hki ht').2
        rw [heq, himg_sp.2.2.2] at hsf'
        have hfac_reach : ∀ f ∈ dp.nodes[i].factors, reach.getD f false = true := by
          intro f hf
          have hfl := lt_trans (hall f hf).1 hi
          have hrp := (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2)
            hi).mp hri
          rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, hui⟩
          have hfm : (evalDag dp.nodes)[f]'(by rw [evalDag_length]; exact hfl) ∈ ts := by
            rw [← List.mem_toFinset, hts_set, List.mem_toFinset, List.mem_map]
            exact ⟨f, hf, evalDag_getD_eq_getElem dp.nodes hfl⟩
          have hnorm_x := hts_eq ▸ isNormalized_evalDag hwf.1 hi
          have hsp_x := Term.isNormalized_xor_spec hnorm_x
          exact (downClosure_initMask_getD_iff hwf.1 (roleStepIndices_subset hr_val.2) hfl).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans hui (by
              rw [hts_eq]
              exact Term.factor_mem_subterms
                ((Term.mem_factors_iff_mem_stdFactors hnorm_x (by simp)).mpr
                  (by rw [hsp_x.2.2.2]; exact List.mem_toFinset.mpr hfm)))⟩)
        have hfac_eval : ∀ f ∈ dp.nodes[i].factors,
            (evalDag sessNodes).getD (sw.tauMap.getD f 0) (.name 0) =
              ses.honSubst.apply ((evalDag dp.nodes).getD f (.name 0)) := by
          intro f hf
          have hfl := lt_trans (hall f hf).1 hi
          rw [evalDag_getD_eq_getElem dp.nodes hfl]
          exact (htau f hfl).2 (hfac_reach f hf)
        have hmem_f : ∀ f ∈ dp.nodes[i].factors,
            sw.tauMap.getD f 0 ∈ sessNodes[sw.tauMap.getD i 0].factors := by
          intro f hf
          have hfl := lt_trans (hall f hf).1 hi
          have hfm : (evalDag dp.nodes).getD f (.name 0) ∈ ts := by
            rw [← List.mem_toFinset, hts_set, List.mem_toFinset]; exact List.mem_map_of_mem hf
          have himg : ses.honSubst.apply ((evalDag dp.nodes).getD f (.name 0)) ∈
              (sessNodes[sw.tauMap.getD i 0].factors.map
                (fun g => (evalDag sessNodes).getD g (.name 0))).toFinset := by
            rw [← hsf', List.mem_toFinset]; exact List.mem_map_of_mem hfm
          rw [List.mem_toFinset, List.mem_map] at himg
          rcases himg with ⟨g, hg, hgeq⟩
          have hgl := lt_trans (hall' g hg).1 hki
          rw [evalDag_getD_eq_getElem sessNodes hgl, ← hfac_eval f hf,
            evalDag_getD_eq_getElem sessNodes (htau f hfl).1] at hgeq
          have hgf := (evalDag_nodup hwf_sess).getElem_inj_iff.mp hgeq
          exact hgf ▸ hg
        have hord_f : ∀ f₁ ∈ dp.nodes[i].factors, ∀ f₂ ∈ dp.nodes[i].factors,
            dpRank.getD f₁ 0 < dpRank.getD f₂ 0 →
            sessRank.getD (sw.tauMap.getD f₁ 0) 0 < sessRank.getD (sw.tauMap.getD f₂ 0) 0 := by
          intro f₁ hf₁ f₂ hf₂ hdr
          have h1l := lt_trans (hall f₁ hf₁).1 hi
          have h2l := lt_trans (hall f₂ hf₂).1 hi
          have hlt_t := (hdpR_snd f₁ f₂ h1l h2l).mp hdr
          have hm1 : (evalDag dp.nodes)[f₁]'(by rw [evalDag_length]; exact h1l) ∈ ts := by
            rw [← List.mem_toFinset, hts_set, List.mem_toFinset, List.mem_map]
            exact ⟨f₁, hf₁, evalDag_getD_eq_getElem dp.nodes h1l⟩
          have hm2 : (evalDag dp.nodes)[f₂]'(by rw [evalDag_length]; exact h2l) ∈ ts := by
            rw [← List.mem_toFinset, hts_set, List.mem_toFinset, List.mem_map]
            exact ⟨f₂, hf₂, evalDag_getD_eq_getElem dp.nodes h2l⟩
          rcases List.mem_iff_getElem.mp hm1 with ⟨p₁, hp₁, he1⟩
          rcases List.mem_iff_getElem.mp hm2 with ⟨p₂, hp₂, he2⟩
          have hp12 : p₁ < p₂ := by
            by_contra hge
            rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hgt
            · rw [he1] at he2; rw [he2] at hlt_t; exact lt_irrefl _ hlt_t
            · have := List.pairwise_iff_getElem.mp hts_pw p₂ p₁ hp₂ hp₁ hgt
              rw [he1, he2] at this; exact lt_asymm hlt_t this
          have himg_lt := List.pairwise_iff_getElem.mp himg_pw p₁ p₂
            (by simpa using hp₁) (by simpa using hp₂) hp12
          simp only [List.getElem_map, he1, he2] at himg_lt
          have hk1 := (htau f₁ h1l).1; have hk2 := (htau f₂ h2l).1
          refine (hsessR_snd _ _ hk1 hk2).mpr ?_
          rw [← evalDag_getD_eq_getElem sessNodes hk1, ← evalDag_getD_eq_getElem sessNodes hk2,
            hfac_eval f₁ hf₁, hfac_eval f₂ hf₂,
            evalDag_getD_eq_getElem dp.nodes h1l, evalDag_getD_eq_getElem dp.nodes h2l]
          exact himg_lt
        have hnd : dp.nodes[i].factors.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hpw
        have hnd' : sessNodes[sw.tauMap.getD i 0].factors.Nodup :=
          List.Pairwise.imp (fun h => ne_of_lt h) hpw'
        have hnd_img : (dp.nodes[i].factors.map (fun f => sw.tauMap.getD f 0)).Nodup := by
          refine List.Nodup.map_on (fun f₁ hf₁ f₂ hf₂ heq_f => ?_) hnd
          by_contra hne
          have h1l := lt_trans (hall f₁ hf₁).1 hi
          have h2l := lt_trans (hall f₂ hf₂).1 hi
          have hne_t : (evalDag dp.nodes)[f₁]'(by rw [evalDag_length]; exact h1l) ≠
              (evalDag dp.nodes)[f₂]'(by rw [evalDag_length]; exact h2l) :=
            fun h => hne ((evalDag_nodup hwf.1).getElem_inj_iff.mp h)
          rcases lt_or_gt_of_ne hne_t with h1 | h2
          · have := hord_f f₁ hf₁ f₂ hf₂ ((hdpR_snd f₁ f₂ h1l h2l).mpr h1)
            rw [heq_f] at this; exact lt_irrefl _ this
          · have := hord_f f₂ hf₂ f₁ hf₁ ((hdpR_snd f₂ f₁ h2l h1l).mpr h2)
            rw [heq_f] at this; exact lt_irrefl _ this
        have hsub1 : (dp.nodes[i].factors.map (fun f => sw.tauMap.getD f 0)).toFinset ⊆
            sessNodes[sw.tauMap.getD i 0].factors.toFinset := by
          intro x hx
          rw [List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨f, hf, rfl⟩
          exact List.mem_toFinset.mpr (hmem_f f hf)
        have hsub2 : sessNodes[sw.tauMap.getD i 0].factors.toFinset ⊆
            (dp.nodes[i].factors.map (fun f => sw.tauMap.getD f 0)).toFinset := by
          intro g hg
          have hgl := lt_trans (hall' g (List.mem_toFinset.mp hg)).1 hki
          have hgm : (evalDag sessNodes).getD g (.name 0) ∈
              (ts.map ses.honSubst.apply).toFinset := by
            rw [hsf', List.mem_toFinset]; exact List.mem_map_of_mem (List.mem_toFinset.mp hg)
          rw [List.mem_toFinset, List.mem_map] at hgm
          rcases hgm with ⟨a, ha, haeq⟩
          have ham : a ∈ (dp.nodes[i].factors.map
              (fun f => (evalDag dp.nodes).getD f (.name 0))).toFinset := by
            rw [← hts_set]; exact List.mem_toFinset.mpr ha
          rw [List.mem_toFinset, List.mem_map] at ham
          rcases ham with ⟨f, hf, rfl⟩
          have hfl := lt_trans (hall f hf).1 hi
          rw [← hfac_eval f hf, evalDag_getD_eq_getElem sessNodes (htau f hfl).1,
            evalDag_getD_eq_getElem sessNodes hgl] at haeq
          have hfg := (evalDag_nodup hwf_sess).getElem_inj_iff.mp haeq
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨f, hf, hfg⟩
        have hlen_eq : sessNodes[sw.tauMap.getD i 0].factors.length =
            dp.nodes[i].factors.length := by
          have hcard := congrArg Finset.card (Finset.Subset.antisymm hsub2 hsub1)
          rwa [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup hnd_img,
            List.length_map] at hcard
        have hord_disj : ∀ f₁ ∈ dp.nodes[i].factors, ∀ f₂ ∈ dp.nodes[i].factors,
            dpRank.getD f₂ 0 ≤ dpRank.getD f₁ 0 ∨
            sessRank.getD (sw.tauMap.getD f₁ 0) 0 < sessRank.getD (sw.tauMap.getD f₂ 0) 0 := by
          intro f₁ hf₁ f₂ hf₂
          by_cases hdr : dpRank.getD f₁ 0 < dpRank.getD f₂ 0
          · exact Or.inr (hord_f f₁ hf₁ f₂ hf₂ hdr)
          · exact Or.inl (Nat.le_of_not_lt hdr)
        simpa [-List.getD_eq_getElem?_getD, ht] using
          And.intro (And.intro (And.intro ht' hlen_eq) hmem_f) hord_disj
    · left; exact Bool.eq_false_iff.mpr hri

/-- Completeness of `sigmaMapCheck` for a ground DAG `sigmaNodes` and homomorphism `sigmaMap`
implementing `t ↦ nf(σ(t))` on all `xiRoots`-reachable nodes of `sessNodes`. -/
theorem sigmaMapCheck_complete {sessNodes sigmaNodes : List DagNode}
    {xiRoots sigmaMap : List ℕ} {σ : Subst ℕ ℕ ℕ}
    (hwf_sess : DagWellFormed sessNodes) (hwf_sig : DagWellFormed sigmaNodes)
    (hroots_lt : ∀ j ∈ xiRoots, j < sessNodes.length)
    (hno_var : ∀ k (hk : k < sigmaNodes.length), sigmaNodes[k].tag ≠ 0)
    (hlen : sigmaMap.length = sessNodes.length)
    (hspec : ∀ j (hj : j < sessNodes.length),
      let xiReach := downClosure sessNodes (initMaskOfIndices sessNodes.length xiRoots)
      sigmaMap.getD j 0 < sigmaNodes.length ∧
      (xiReach.getD j false = true →
        (evalDag sigmaNodes).getD (sigmaMap.getD j 0) (.name 0) =
          Term.nf 0 (σ.apply ((evalDag sessNodes)[j]'(by rw [evalDag_length]; exact hj))))) :
    sigmaMapCheck sessNodes sigmaNodes
      (downClosure sessNodes (initMaskOfIndices sessNodes.length xiRoots)) sigmaMap = true := by
  let xiReach := downClosure sessNodes (initMaskOfIndices sessNodes.length xiRoots)
  rw [sigmaMapCheck_eq_true_iff]
  refine ⟨hwf_sig, ?_, hlen, ?_, ?_⟩
  · intro k hk
    rw [list_getD_eq''' sigmaNodes defaultDagNode hk]
    exact hno_var k hk
  · intro k hk
    rw [List.mem_iff_getElem] at hk
    rcases hk with ⟨j, hj, rfl⟩
    have hjl : j < sessNodes.length := by simpa [hlen] using hj
    have hlt := (hspec j hjl).1
    rwa [list_getD_eq''' sigmaMap 0 hj] at hlt
  · intro j hj
    by_cases hrj : xiReach.getD j false = true
    · right
      have hkj := (hspec j hj).1
      have heq := (hspec j hj).2 hrj
      rw [evalDag_getD_eq_getElem sigmaNodes hkj] at heq
      dsimp only
      rw [list_getD_eq''' sessNodes defaultDagNode hj,
        list_getD_eq''' sigmaNodes defaultDagNode hkj]
      have hle := dagWellFormed_tag_le hwf_sess hj
      have hc : sessNodes[j].tag = 0 ∨ sessNodes[j].tag = 1 ∨ sessNodes[j].tag = 2 ∨
          sessNodes[j].tag = 3 ∨ sessNodes[j].tag = 4 ∨ sessNodes[j].tag = 5 ∨
          sessNodes[j].tag = 6 := by omega
      rcases hc with ht | ht | ht | ht | ht | ht | ht
      · simp [-List.getD_eq_getElem?_getD, ht]
      · rw [evalDag_getElem_eq_name hj ht, Subst.apply_name, Term.nf_name] at heq
        have ht' : sigmaNodes[sigmaMap.getD j 0].tag = 1 := by
          have hct := evalDag_ctorTag hwf_sig hkj; rw [heq] at hct; exact hct.symm
        rw [evalDag_getElem_eq_name hkj ht'] at heq
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro ht' (Term.name.inj heq)
      · rcases evalDag_getElem_eq_pk hwf_sess hj ht with ⟨h1, ht1, he1⟩
        rw [he1, Subst.apply_pk, Term.nf_pk] at heq
        have ht' : sigmaNodes[sigmaMap.getD j 0].tag = 2 := by
          have hct := evalDag_ctorTag hwf_sig hkj; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_pk hwf_sig hkj ht' with ⟨h1', ht1', he1'⟩
        rw [he1'] at heq
        have hkeq := Term.pk.inj heq
        have h1l := lt_trans h1 hj
        have h1'l := lt_trans h1' hkj
        have hrp := (downClosure_initMask_getD_iff hwf_sess hroots_lt hj).mp hrj
        rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, huj⟩
        have h1r : xiReach.getD sessNodes[j].arg1 false = true :=
          (downClosure_initMask_getD_iff hwf_sess hroots_lt h1l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans huj
              (by rw [he1, evalDag_getElem_eq_name h1l ht1]; simp)⟩)
        have h1eq : (evalDag sigmaNodes)[sigmaNodes[sigmaMap.getD j 0].arg1]'(by
            rw [evalDag_length]; exact h1'l) =
            (evalDag sigmaNodes)[sigmaMap.getD sessNodes[j].arg1 0]'(by
            rw [evalDag_length]; exact (hspec _ h1l).1) := by
          rw [← evalDag_getD_eq_getElem sigmaNodes (hspec _ h1l).1, (hspec _ h1l).2 h1r,
            evalDag_getElem_eq_name h1l ht1, Subst.apply_name, Term.nf_name, ← hkeq,
            evalDag_getElem_eq_name h1'l ht1']
        have ha1 := (evalDag_nodup hwf_sig).getElem_inj_iff.mp h1eq
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro ht' ha1
      · rcases evalDag_getElem_eq_pair hwf_sess hj ht with ⟨h1, h2, he1⟩
        rw [he1, Subst.apply_pair, Term.nf_pair] at heq
        have ht' : sigmaNodes[sigmaMap.getD j 0].tag = 3 := by
          have hct := evalDag_ctorTag hwf_sig hkj; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_pair hwf_sig hkj ht' with ⟨h1', h2', he1'⟩
        rw [he1', Term.pair.injEq] at heq
        have h1l := lt_trans h1 hj; have h2l := lt_trans h2 hj
        have hrp := (downClosure_initMask_getD_iff hwf_sess hroots_lt hj).mp hrj
        rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, huj⟩
        have h1r : xiReach.getD sessNodes[j].arg1 false = true :=
          (downClosure_initMask_getD_iff hwf_sess hroots_lt h1l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans huj (by
              rw [he1, Term.subterms_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Term.self_mem_subterms _ _)))⟩)
        have h2r : xiReach.getD sessNodes[j].arg2 false = true :=
          (downClosure_initMask_getD_iff hwf_sess hroots_lt h2l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans huj (by
              rw [he1, Term.subterms_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Term.self_mem_subterms _ _)))⟩)
        have h1s := (hspec _ h1l).2 h1r; have h2s := (hspec _ h2l).2 h2r
        rw [evalDag_getD_eq_getElem sigmaNodes (hspec _ h1l).1] at h1s
        rw [evalDag_getD_eq_getElem sigmaNodes (hspec _ h2l).1] at h2s
        have ha1 := (evalDag_nodup hwf_sig).getElem_inj_iff.mp (heq.1.trans h1s.symm)
        have ha2 := (evalDag_nodup hwf_sig).getElem_inj_iff.mp (heq.2.trans h2s.symm)
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro (And.intro ht' ha1) ha2
      · rcases evalDag_getElem_eq_senc hwf_sess hj ht with ⟨h1, h2, he1⟩
        rw [he1, Subst.apply_senc, Term.nf_senc] at heq
        have ht' : sigmaNodes[sigmaMap.getD j 0].tag = 4 := by
          have hct := evalDag_ctorTag hwf_sig hkj; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_senc hwf_sig hkj ht' with ⟨h1', h2', he1'⟩
        rw [he1', Term.senc.injEq] at heq
        have h1l := lt_trans h1 hj; have h2l := lt_trans h2 hj
        have hrp := (downClosure_initMask_getD_iff hwf_sess hroots_lt hj).mp hrj
        rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, huj⟩
        have h1r : xiReach.getD sessNodes[j].arg1 false = true :=
          (downClosure_initMask_getD_iff hwf_sess hroots_lt h1l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans huj (by
              rw [he1, Term.subterms_senc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Term.self_mem_subterms _ _)))⟩)
        have h2r : xiReach.getD sessNodes[j].arg2 false = true :=
          (downClosure_initMask_getD_iff hwf_sess hroots_lt h2l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans huj (by
              rw [he1, Term.subterms_senc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Term.self_mem_subterms _ _)))⟩)
        have h1s := (hspec _ h1l).2 h1r; have h2s := (hspec _ h2l).2 h2r
        rw [evalDag_getD_eq_getElem sigmaNodes (hspec _ h1l).1] at h1s
        rw [evalDag_getD_eq_getElem sigmaNodes (hspec _ h2l).1] at h2s
        have ha1 := (evalDag_nodup hwf_sig).getElem_inj_iff.mp (heq.1.trans h1s.symm)
        have ha2 := (evalDag_nodup hwf_sig).getElem_inj_iff.mp (heq.2.trans h2s.symm)
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro (And.intro ht' ha1) ha2
      · rcases evalDag_getElem_eq_aenc hwf_sess hj ht with ⟨h1, h2, ht2, _, _, he1⟩
        rw [he1, Subst.apply_aenc, Term.nf_aenc] at heq
        have ht' : sigmaNodes[sigmaMap.getD j 0].tag = 5 := by
          have hct := evalDag_ctorTag hwf_sig hkj; rw [heq] at hct; exact hct.symm
        rcases evalDag_getElem_eq_aenc hwf_sig hkj ht' with ⟨h1', h2', ht2', _, _, he1'⟩
        rw [he1', Term.aenc.injEq] at heq
        have h1l := lt_trans h1 hj; have h2l := lt_trans h2 hj
        rcases evalDag_getElem_eq_pk hwf_sess h2l ht2 with ⟨_, _, hpk⟩
        rcases evalDag_getElem_eq_pk hwf_sig (lt_trans h2' hkj) ht2' with ⟨_, _, hpk'⟩
        have hrp := (downClosure_initMask_getD_iff hwf_sess hroots_lt hj).mp hrj
        rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, huj⟩
        have h1r : xiReach.getD sessNodes[j].arg1 false = true :=
          (downClosure_initMask_getD_iff hwf_sess hroots_lt h1l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans huj (by
              rw [he1, Term.subterms_aenc]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Term.self_mem_subterms _ _))))⟩)
        have h2r : xiReach.getD sessNodes[j].arg2 false = true :=
          (downClosure_initMask_getD_iff hwf_sess hroots_lt h2l).mpr
            (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans huj (by
              rw [he1, hpk]; simp)⟩)
        have h1s := (hspec _ h1l).2 h1r; have h2s := (hspec _ h2l).2 h2r
        rw [evalDag_getD_eq_getElem sigmaNodes (hspec _ h1l).1] at h1s
        rw [evalDag_getD_eq_getElem sigmaNodes (hspec _ h2l).1] at h2s
        have h2eq : (evalDag sigmaNodes)[sigmaNodes[sigmaMap.getD j 0].arg2]'(by
            rw [evalDag_length]; exact lt_trans h2' hkj) =
            (evalDag sigmaNodes)[sigmaMap.getD sessNodes[j].arg2 0]'(by
            rw [evalDag_length]; exact (hspec _ h2l).1) := by
          rw [hpk', h2s, hpk, Subst.apply_pk, Term.nf_pk, heq.2]
        have ha1 := (evalDag_nodup hwf_sig).getElem_inj_iff.mp (heq.1.trans h1s.symm)
        have ha2 := (evalDag_nodup hwf_sig).getElem_inj_iff.mp h2eq
        simpa [-List.getD_eq_getElem?_getD, ht] using And.intro (And.intro ht' ha1) ha2
      · rcases evalDag_getElem_eq_xor_list hwf_sess hj ht with
          ⟨ts, hts_eq, hts_pw, _, hts_set, _⟩
        rcases evalDag_getElem_eq_xor hwf_sess hj ht with ⟨_, hpw, hall, _⟩
        have hnd_fac : sessNodes[j].factors.Nodup :=
          List.Pairwise.imp (fun h => ne_of_lt h) hpw
        have hts_nd : ts.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hts_pw
        have hmap_nd : (sessNodes[j].factors.map
            (fun f => (evalDag sessNodes).getD f (.name 0))).Nodup := by
          refine List.Nodup.map_on (fun f₁ hf₁ f₂ hf₂ heqf => ?_) hnd_fac
          have h1l := lt_trans (hall f₁ hf₁).1 hj
          have h2l := lt_trans (hall f₂ hf₂).1 hj
          rw [evalDag_getD_eq_getElem sessNodes h1l, evalDag_getD_eq_getElem sessNodes h2l] at heqf
          exact (evalDag_nodup hwf_sess).getElem_inj_iff.mp heqf
        have hfac_eval : ∀ f ∈ sessNodes[j].factors,
            (evalDag sigmaNodes).getD (sigmaMap.getD f 0) (.name 0) =
              Term.nf 0 (σ.apply ((evalDag sessNodes).getD f (.name 0))) := by
          intro f hf
          have hfl := lt_trans (hall f hf).1 hj
          have hrp := (downClosure_initMask_getD_iff hwf_sess hroots_lt hj).mp hrj
          rcases Term.mem_subtermsSet.mp hrp with ⟨u, hu, huj⟩
          have hfm : (evalDag sessNodes)[f]'(by rw [evalDag_length]; exact hfl) ∈ ts := by
            rw [← List.mem_toFinset, hts_set, List.mem_toFinset, List.mem_map]
            exact ⟨f, hf, evalDag_getD_eq_getElem sessNodes hfl⟩
          have hnorm_x := hts_eq ▸ isNormalized_evalDag hwf_sess hj
          have hsp_x := Term.isNormalized_xor_spec hnorm_x
          have hfr : xiReach.getD f false = true :=
            (downClosure_initMask_getD_iff hwf_sess hroots_lt hfl).mpr
              (Term.mem_subtermsSet.mpr ⟨u, hu, Term.mem_subterms_trans huj (by
                rw [hts_eq]
                exact Term.factor_mem_subterms
                  ((Term.mem_factors_iff_mem_stdFactors hnorm_x (by simp)).mpr
                    (by rw [hsp_x.2.2.2]; exact List.mem_toFinset.mpr hfm)))⟩)
          rw [evalDag_getD_eq_getElem sessNodes hfl]
          exact (hspec f hfl).2 hfr
        have hparity : ∀ r < sigmaNodes.length,
            hasStdFactorBin sigmaNodes (sigmaMap.getD j 0) r =
              xorParity (sessNodes[j].factors.map
                (fun f => hasStdFactorBin sigmaNodes (sigmaMap.getD f 0) r)) := by
          intro r hr
          apply Bool.eq_iff_iff.mpr
          rw [hasStdFactorBin_eq_hasStdFactor sigmaNodes hkj,
            hasStdFactor_eq_true_iff hwf_sig hkj hr, heq, hts_eq, Subst.apply_xor,
            Term.stdFactors_nf_xor, Term.nfXorSet_map_eq_symmDiffBiFold_of_nodup σ.apply hts_nd,
            hts_set, mem_symmDiffBiFold_iff_count_odd hmap_nd, List.map_map,
            xorParity_eq_true_iff]
          have hcongr :
              sessNodes[j].factors.map ((fun u => decide (
                (evalDag sigmaNodes)[r]'(by rw [evalDag_length]; exact hr) ∈
                  Term.stdFactors 0 (Term.nf 0 (σ.apply u)))) ∘
                fun f => (evalDag sessNodes).getD f (.name 0)) =
              sessNodes[j].factors.map
                (fun f => hasStdFactorBin sigmaNodes (sigmaMap.getD f 0) r) := by
            refine List.map_congr_left (fun f hf => ?_)
            have hkf := (hspec f (lt_trans (hall f hf).1 hj)).1
            rw [Function.comp_apply, hasStdFactorBin_eq_hasStdFactor sigmaNodes hkf,
              ← hfac_eval f hf, evalDag_getD_eq_getElem sigmaNodes hkf]
            exact Bool.eq_iff_iff.mpr (by
              rw [decide_eq_true_eq, hasStdFactor_eq_true_iff hwf_sig hkf hr])
          rw [hcongr]
        simpa [-List.getD_eq_getElem?_getD, ht] using hparity
    · left; exact Bool.eq_false_iff.mpr hrj

end Papers.arxiv_2506_24072
