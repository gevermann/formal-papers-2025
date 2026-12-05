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

public import Papers.arxiv_2506_24072.AlphaRename
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounded Small Attack Existence for NP Membership

This module combines the repaired small-substitution theorem (`SmallSubst.lean`) with
order-preserving atom compression (`AlphaRename.lean`) to establish that every `K`-bounded attack
on a well-formed protocol over `V = N = K = ℕ` can be compressed to a `K`-bounded attack whose DAG
sizes and atom indices are polynomially bounded in the protocol size. This is the combinatorial
core of the NP membership proof in Section 3.4 (`main.tex:755–759`).

## Main definitions

* `Papers.arxiv_2506_24072.protSubterms`: all subterms occurring anywhere in a protocol.

## Main results

* `Papers.arxiv_2506_24072.exists_bounded_small_attack`: existence of a `K`-bounded attack
  `(sessions, ξ, σ*)` with `|st(nf(T_p σ*))| ≤ |T_p| ≤ (K + 1) · |protSubterms prot| + 1` and all
  atoms in `T_p ∪ st(nf(T_p σ*))` strictly below `M + K · |protSubterms prot|`.
-/

public section

namespace Papers.arxiv_2506_24072

/-- All subterms occurring anywhere in `prot` (initial knowledge and all roles). -/
def protSubterms (prot : Protocol ℕ ℕ ℕ) : Finset (Term ℕ ℕ ℕ) :=
  Term.subtermsSet (Function.Embedding.refl ℕ)
    (prot.initKnowledge ∪
      (prot.roles.map (fun r => r.initTerms ∪ stepTerms r.steps)).foldr (· ∪ ·) ∅)

private theorem mem_foldr_union {α : Type*} [DecidableEq α] (l : List (Finset α)) (x : α) :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Exact membership characterization of `protSubterms prot`. -/
theorem mem_protSubterms {prot : Protocol ℕ ℕ ℕ} {w : Term ℕ ℕ ℕ} :
    w ∈ protSubterms prot ↔
      ∃ t, (t ∈ prot.initKnowledge ∨
        ∃ r ∈ prot.roles, t ∈ r.initTerms ∪ stepTerms r.steps) ∧
        w ∈ Term.subterms (Function.Embedding.refl ℕ) t := by
  rw [protSubterms, Term.mem_subtermsSet]
  constructor
  · rintro ⟨t, ht, hwt⟩
    rcases Finset.mem_union.mp ht with h1 | h2
    · exact ⟨t, Or.inl h1, hwt⟩
    · rcases (mem_foldr_union _ _).mp h2 with ⟨_, hs, htr⟩
      rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
      exact ⟨t, Or.inr ⟨r, hr, htr⟩, hwt⟩
  · rintro ⟨t, h1 | ⟨r, hr, htr⟩, hwt⟩
    · exact ⟨t, Finset.mem_union_left _ h1, hwt⟩
    · exact ⟨t, Finset.mem_union_right _
        ((mem_foldr_union _ _).mpr ⟨_, List.mem_map_of_mem hr, htr⟩), hwt⟩

/-- `protSubterms prot` is closed under taking subterms. -/
theorem mem_protSubterms_trans {prot : Protocol ℕ ℕ ℕ} {u w : Term ℕ ℕ ℕ}
    (hu : u ∈ protSubterms prot) (hwu : w ∈ Term.subterms (Function.Embedding.refl ℕ) u) :
    w ∈ protSubterms prot := by
  rcases mem_protSubterms.mp hu with ⟨t, ht, hut⟩
  exact mem_protSubterms.mpr ⟨t, ht, Term.mem_subterms_trans hut hwu⟩

/-- Initial knowledge terms are contained in `protSubterms prot`. -/
theorem initKnowledge_subset_protSubterms (prot : Protocol ℕ ℕ ℕ) :
    prot.initKnowledge ⊆ protSubterms prot := fun u hu =>
  Term.mem_subtermsSet.mpr ⟨u, Finset.mem_union_left _ hu, Term.self_mem_subterms _ _⟩

/-- Every term appearing in a role of `prot` lies in `protSubterms prot`. -/
theorem role_terms_subset_protSubterms {prot : Protocol ℕ ℕ ℕ} {r : Role ℕ ℕ ℕ}
    (hr : r ∈ prot.roles) :
    r.initTerms ∪ stepTerms r.steps ⊆ protSubterms prot := fun u hu =>
  Term.mem_subtermsSet.mpr ⟨u, Finset.mem_union_right _
    ((mem_foldr_union _ _).mpr ⟨_, List.mem_map_of_mem hr, hu⟩), Term.self_mem_subterms _ _⟩

private theorem factor_treeSize_le :
    ∀ {t f : Term ℕ ℕ ℕ}, f ∈ t.factors → f.treeSize ≤ t.treeSize := by
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n →
      ∀ f ∈ t.factors, f.treeSize ≤ t.treeSize from
    fun {t f} hf => h t.treeSize t le_rfl f hf
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz f hf
    cases t with
    | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
      simp only [Term.factors_var, Term.factors_name, Term.factors_pk, Term.factors_pair,
        Term.factors_senc, Term.factors_aenc, Multiset.mem_singleton] at hf
      subst hf; exact le_rfl
    | xor ts =>
      rw [Term.factors_xor] at hf
      have hlist : ∀ l : List (Term ℕ ℕ ℕ), (∀ u ∈ l, u.treeSize < (Term.xor ts).treeSize) →
          f ∈ Term.factorsList l → f.treeSize < (Term.xor ts).treeSize := by
        intro l hl hfl
        induction l with
        | nil => simp at hfl
        | cons u us ihu =>
          rw [Term.factorsList_cons, Multiset.mem_add] at hfl
          rcases hfl with hfu | hfus
          · have hu_lt := hl u List.mem_cons_self
            exact lt_of_le_of_lt (ih u (by omega) f hfu) hu_lt
          · exact ihu (fun v hv => hl v (List.mem_cons_of_mem u hv)) hfus
      exact le_of_lt (hlist ts (fun u hu => Term.treeSize_lt_xor hu) hf)

private theorem factors_apply_of_atomic {τ : Subst ℕ ℕ ℕ} :
    ∀ {t : Term ℕ ℕ ℕ},
      (∀ x ∈ t.vars, (∃ a, τ.toFun x = .name a) ∨ (∃ y, τ.toFun x = .var y)) →
      (τ.apply t).factors = t.factors.map τ.apply := by
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n →
      (∀ x ∈ t.vars, (∃ a, τ.toFun x = .name a) ∨ (∃ y, τ.toFun x = .var y)) →
      (τ.apply t).factors = t.factors.map τ.apply from
    fun {t} hat => h t.treeSize t le_rfl hat
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz hat
    cases t with
    | var x =>
      rw [Subst.apply_var]
      rcases hat x (by simp) with ⟨a, ha⟩ | ⟨y, hy⟩
      · rw [ha]; simp [Subst.apply_var, ha]
      · rw [hy]; simp [Subst.apply_var, hy]
    | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
      simp
    | xor ts =>
      rw [Subst.apply_xor, Term.factors_xor, Term.factors_xor]
      have hlist : ∀ l : List (Term ℕ ℕ ℕ),
          (∀ u ∈ l, u.treeSize ≤ n ∧
            ∀ x ∈ u.vars, (∃ a, τ.toFun x = .name a) ∨ (∃ y, τ.toFun x = .var y)) →
          Term.factorsList (l.map τ.apply) = (Term.factorsList l).map τ.apply := by
        intro l hl
        induction l with
        | nil => simp
        | cons u us ihu =>
          rw [List.map_cons, Term.factorsList_cons, Term.factorsList_cons, Multiset.map_add,
            ih u (hl u List.mem_cons_self).1 (hl u List.mem_cons_self).2,
            ihu (fun v hv => hl v (List.mem_cons_of_mem u hv))]
      refine hlist ts (fun u hu => ⟨by have := Term.treeSize_lt_xor hu; omega, fun x hx => ?_⟩)
      exact hat x (by
        clear hsz hat hlist
        induction ts with
        | nil => cases hu
        | cons c cs ihc =>
          rw [Term.vars_xor_cons, Finset.mem_union]
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Or.inl hx
          · exact Or.inr (ihc hu'))

private theorem subterms_apply_of_atomic {τ : Subst ℕ ℕ ℕ} :
    ∀ {t : Term ℕ ℕ ℕ},
      (∀ x ∈ t.vars, (∃ a, τ.toFun x = .name a) ∨ (∃ y, τ.toFun x = .var y)) →
      Term.subterms (Function.Embedding.refl ℕ) (τ.apply t) =
        (Term.subterms (Function.Embedding.refl ℕ) t).image τ.apply := by
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n →
      (∀ x ∈ t.vars, (∃ a, τ.toFun x = .name a) ∨ (∃ y, τ.toFun x = .var y)) →
      Term.subterms (Function.Embedding.refl ℕ) (τ.apply t) =
        (Term.subterms (Function.Embedding.refl ℕ) t).image τ.apply from
    fun {t} hat => h t.treeSize t le_rfl hat
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz hat
    cases t with
    | var x =>
      rw [Subst.apply_var, Term.subterms_var, Finset.image_singleton, Subst.apply_var]
      rcases hat x (by simp) with ⟨a, ha⟩ | ⟨y, hy⟩
      · rw [ha]; simp
      · rw [hy]; simp
    | name _ => simp
    | pk _ => simp [Term.subterms_pk]
    | pair u v =>
      simp only [Term.treeSize_pair] at hsz
      simp [Term.subterms_pair, Finset.image_union,
        ih u (by omega) (fun x hx => hat x (by simp [hx])),
        ih v (by omega) (fun x hx => hat x (by simp [hx]))]
    | senc u v =>
      simp only [Term.treeSize_senc] at hsz
      simp [Term.subterms_senc, Finset.image_union,
        ih u (by omega) (fun x hx => hat x (by simp [hx])),
        ih v (by omega) (fun x hx => hat x (by simp [hx]))]
    | aenc u k =>
      simp only [Term.treeSize_aenc] at hsz
      simp [Term.subterms_aenc, ih u (by omega) (fun x hx => hat x (by simp [hx]))]
    | xor ts =>
      rw [Subst.apply_xor, Term.subterms_xor_eq, Term.subterms_xor_eq, Finset.image_insert,
        Subst.apply_xor]
      congr 1
      have hfac := factors_apply_of_atomic hat
      rw [Subst.apply_xor] at hfac
      rw [hfac, Multiset.toFinset_map, Finset.image_biUnion, Finset.biUnion_image]
      refine Finset.biUnion_congr rfl (fun f hf => ?_)
      have hfm : f ∈ (Term.xor ts).factors := Multiset.mem_toFinset.mp hf
      have hflt : f.treeSize < (Term.xor ts).treeSize := by
        rw [Term.factors_xor] at hfm
        have hlist : ∀ l : List (Term ℕ ℕ ℕ),
            (∀ u ∈ l, u.treeSize < (Term.xor ts).treeSize) →
            f ∈ Term.factorsList l → f.treeSize < (Term.xor ts).treeSize := by
          intro l hl hfl
          induction l with
          | nil => simp at hfl
          | cons u us ihu =>
            rw [Term.factorsList_cons, Multiset.mem_add] at hfl
            rcases hfl with hfu | hfus
            · exact lt_of_le_of_lt (factor_treeSize_le hfu) (hl u List.mem_cons_self)
            · exact ihu (fun v hv => hl v (List.mem_cons_of_mem u hv)) hfus
        exact hlist ts (fun u hu => Term.treeSize_lt_xor hu) hfm
      refine ih f (by omega) (fun x hx => hat x ?_)
      exact Term.vars_subset_of_mem_subterms
        (Term.factor_mem_subterms (keyToName := Function.Embedding.refl ℕ) hfm) hx

private theorem names_subterms_nf_apply (σ : Subst ℕ ℕ ℕ) :
    ∀ {t : Term ℕ ℕ ℕ} {a : ℕ},
      Term.name a ∈ Term.subterms (Function.Embedding.refl ℕ) (Term.nf 0 (σ.apply t)) →
      a = 0 ∨ Term.name a ∈ Term.subterms (Function.Embedding.refl ℕ) t ∨
        ∃ x ∈ t.vars, Term.name a ∈ Term.subterms (Function.Embedding.refl ℕ) (σ.toFun x) := by
  intro t a ha
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · right
    let idE := Function.Embedding.refl ℕ
    let Nset : Finset ℕ :=
      (Term.subterms idE t).biUnion (fun w => match w with | .name b => {b} | _ => ∅) ∪
      t.vars.biUnion (fun x =>
        (Term.subterms idE (σ.toFun x)).biUnion (fun w =>
          match w with | .name b => {b} | _ => ∅)) ∪ {0}
    let Vset : Finset ℕ := t.vars.biUnion (fun x => (σ.toFun x).vars)
    have hsub_at : Term.AtomsIn Vset Nset (σ.apply t) := by
      have ht_at : Term.AtomsIn t.vars Nset t := by
        rw [Term.atomsIn_iff_subterms]
        refine ⟨fun x hx => Term.vars_subset_of_mem_subterms hx (by simp), fun b hb => ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨.name b, hb, by simp⟩))
      suffices h : ∀ n (q : Term ℕ ℕ ℕ), q.treeSize ≤ n →
          Term.AtomsIn t.vars Nset q → Term.AtomsIn Vset Nset (σ.apply q) from
        h t.treeSize t le_rfl ht_at
      intro n
      induction n with
      | zero => intro q hq; exact absurd (Term.treeSize_pos q) (by omega)
      | succ n ih =>
        intro q hq hqa
        cases q with
        | var x =>
          rw [Term.atomsIn_var] at hqa
          rw [Subst.apply_var, Term.atomsIn_iff_subterms]
          exact ⟨fun y hy => Finset.mem_biUnion.mpr ⟨x, hqa,
              Term.vars_subset_of_mem_subterms hy (by simp)⟩,
            fun b hb => Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hqa, Finset.mem_biUnion.mpr ⟨.name b, hb, by simp⟩⟩))⟩
        | name b =>
          rw [Term.atomsIn_name] at hqa
          rw [Subst.apply_name, Term.atomsIn_name]; exact hqa
        | pk k =>
          rw [Term.atomsIn_pk] at hqa
          rw [Subst.apply_pk, Term.atomsIn_pk]; exact hqa
        | pair q₁ q₂ =>
          simp only [Term.treeSize_pair] at hq
          rw [Term.atomsIn_pair] at hqa
          rw [Subst.apply_pair, Term.atomsIn_pair]
          exact ⟨ih q₁ (by omega) hqa.1, ih q₂ (by omega) hqa.2⟩
        | senc q₁ q₂ =>
          simp only [Term.treeSize_senc] at hq
          rw [Term.atomsIn_senc] at hqa
          rw [Subst.apply_senc, Term.atomsIn_senc]
          exact ⟨ih q₁ (by omega) hqa.1, ih q₂ (by omega) hqa.2⟩
        | aenc q₁ k =>
          simp only [Term.treeSize_aenc] at hq
          rw [Term.atomsIn_aenc] at hqa
          rw [Subst.apply_aenc, Term.atomsIn_aenc]
          exact ⟨ih q₁ (by omega) hqa.1, hqa.2⟩
        | xor qs =>
          rw [Subst.apply_xor, Term.atomsIn_xor]
          intro r hr
          rcases List.mem_map.mp hr with ⟨q₁, hq₁, rfl⟩
          have hltq := Term.treeSize_lt_xor hq₁
          exact ih q₁ (by omega) ((Term.atomsIn_xor _ _ _).mp hqa q₁ hq₁)
    have hnf_at := Term.atomsIn_nf (Finset.mem_union_right _ (Finset.mem_singleton_self 0)) hsub_at
    have haN : a ∈ Nset := ((Term.atomsIn_iff_subterms Vset Nset _).mp hnf_at).2 a ha
    simp only [Nset, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion] at haN
    rcases haN with (⟨w, hwt, hab⟩ | ⟨x, hxv, w, hwx, hab⟩) | h0
    · cases w with
      | name b => simp only [Finset.mem_singleton] at hab; subst hab; exact Or.inl hwt
      | var _ | pk _ | pair _ _ | senc _ _ | aenc _ _ | xor _ =>
        exact absurd hab (Finset.notMem_empty _)
    · cases w with
      | name b => simp only [Finset.mem_singleton] at hab; subst hab; exact Or.inr ⟨x, hxv, hwx⟩
      | var _ | pk _ | pair _ _ | senc _ _ | aenc _ _ | xor _ =>
        exact absurd hab (Finset.notMem_empty _)
    · exact absurd h0 ha0

private theorem idxOf_lt_of_lt_sort {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    (S.sort (· ≤ ·)).idxOf a < (S.sort (· ≤ ·)).idxOf b := by
  let L := S.sort (· ≤ ·)
  have hpw : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mpr ha
  have hbL : b ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hb
  have hai := List.idxOf_lt_length_iff.mpr haL
  have hbi := List.idxOf_lt_length_iff.mpr hbL
  by_contra hge
  have hle : L.idxOf b ≤ L.idxOf a := Nat.le_of_not_lt hge
  rcases eq_or_lt_of_le hle with heq | hlt
  · have := congrArg (fun k => L[k]?) heq
    simp only [List.getElem?_eq_getElem hai, List.getElem?_eq_getElem hbi,
      List.getElem_idxOf] at this
    have := Option.some.inj this
    omega
  · have hrel := List.pairwise_iff_getElem.mp hpw (L.idxOf b) (L.idxOf a) hbi hai hlt
    simp only [List.getElem_idxOf] at hrel
    omega

private theorem mapAtom_apply_of_role {fV fN : ℕ → ℕ} {M : ℕ}
    (hfN_fix : ∀ a < M, fN a = a) {τ τ' : Subst ℕ ℕ ℕ}
    {t : Term ℕ ℕ ℕ}
    (ht_at : Term.AtomsIn (Finset.range M) (Finset.range M) t)
    (htau : ∀ x ∈ t.vars, τ'.toFun x = Term.mapAtom fV fN (τ.toFun x)) :
    τ'.apply t = Term.mapAtom fV fN (τ.apply t) := by
  suffices h : ∀ n (u : Term ℕ ℕ ℕ), u.treeSize ≤ n →
      Term.AtomsIn (Finset.range M) (Finset.range M) u →
      (∀ x ∈ u.vars, τ'.toFun x = Term.mapAtom fV fN (τ.toFun x)) →
      τ'.apply u = Term.mapAtom fV fN (τ.apply u) from
    h t.treeSize t le_rfl ht_at htau
  intro n
  induction n with
  | zero => intro u hu; exact absurd (Term.treeSize_pos u) (by omega)
  | succ n ih =>
    intro u hu hua htu
    cases u with
    | var x => rw [Subst.apply_var, Subst.apply_var]; exact htu x (by simp)
    | name a =>
      rw [Term.atomsIn_name] at hua
      have ha : a < M := Finset.mem_range.mp hua
      simp [hfN_fix a ha]
    | pk k =>
      rw [Term.atomsIn_pk] at hua
      have hk : k < M := Finset.mem_range.mp hua
      simp [hfN_fix k hk]
    | pair u₁ u₂ =>
      simp only [Term.treeSize_pair] at hu
      rw [Term.atomsIn_pair] at hua
      simp [ih u₁ (by omega) hua.1 (fun x hx => htu x (by simp [hx])),
        ih u₂ (by omega) hua.2 (fun x hx => htu x (by simp [hx]))]
    | senc u₁ u₂ =>
      simp only [Term.treeSize_senc] at hu
      rw [Term.atomsIn_senc] at hua
      simp [ih u₁ (by omega) hua.1 (fun x hx => htu x (by simp [hx])),
        ih u₂ (by omega) hua.2 (fun x hx => htu x (by simp [hx]))]
    | aenc u₁ k =>
      simp only [Term.treeSize_aenc] at hu
      rw [Term.atomsIn_aenc] at hua
      have hk : k < M := Finset.mem_range.mp hua.2
      simp [ih u₁ (by omega) hua.1 (fun x hx => htu x (by simp [hx])), hfN_fix k hk]
    | xor us =>
      rw [Subst.apply_xor, Subst.apply_xor, Term.mapAtom_xor, List.map_map]
      congr 1
      refine List.map_congr_left (fun w hw => ?_)
      have hlt := Term.treeSize_lt_xor hw
      refine ih w (by omega) ((Term.atomsIn_xor _ _ _).mp hua w hw) (fun x hx => htu x ?_)
      clear hu hua htu hlt
      induction us with
      | nil => cases hw
      | cons c cs ihc =>
        rw [Term.vars_xor_cons, Finset.mem_union]
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl hx
        · exact Or.inr (ihc hw')

private theorem subst_apply_mapAtom {fV fN : ℕ → ℕ} {σ σ' : Subst ℕ ℕ ℕ}
    {t : Term ℕ ℕ ℕ}
    (hsig : ∀ x ∈ t.vars, σ'.toFun (fV x) = Term.mapAtom fV fN (σ.toFun x)) :
    σ'.apply (Term.mapAtom fV fN t) = Term.mapAtom fV fN (σ.apply t) := by
  suffices h : ∀ n (u : Term ℕ ℕ ℕ), u.treeSize ≤ n →
      (∀ x ∈ u.vars, σ'.toFun (fV x) = Term.mapAtom fV fN (σ.toFun x)) →
      σ'.apply (Term.mapAtom fV fN u) = Term.mapAtom fV fN (σ.apply u) from
    h t.treeSize t le_rfl hsig
  intro n
  induction n with
  | zero => intro u hu; exact absurd (Term.treeSize_pos u) (by omega)
  | succ n ih =>
    intro u hu hsu
    cases u with
    | var x => rw [Term.mapAtom_var, Subst.apply_var, Subst.apply_var]; exact hsu x (by simp)
    | name _ => simp
    | pk _ => simp
    | pair u₁ u₂ =>
      simp only [Term.treeSize_pair] at hu
      simp [ih u₁ (by omega) (fun x hx => hsu x (by simp [hx])),
        ih u₂ (by omega) (fun x hx => hsu x (by simp [hx]))]
    | senc u₁ u₂ =>
      simp only [Term.treeSize_senc] at hu
      simp [ih u₁ (by omega) (fun x hx => hsu x (by simp [hx])),
        ih u₂ (by omega) (fun x hx => hsu x (by simp [hx]))]
    | aenc u₁ _ =>
      simp only [Term.treeSize_aenc] at hu
      simp [ih u₁ (by omega) (fun x hx => hsu x (by simp [hx]))]
    | xor us =>
      rw [Term.mapAtom_xor, Subst.apply_xor, Subst.apply_xor, Term.mapAtom_xor,
        List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left (fun w hw => ?_)
      have hlt := Term.treeSize_lt_xor hw
      refine ih w (by omega) (fun x hx => hsu x ?_)
      clear hu hsu hlt
      induction us with
      | nil => cases hw
      | cons c cs ihc =>
        rw [Term.vars_xor_cons, Finset.mem_union]
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl hx
        · exact Or.inr (ihc hw')

/-- **Bounded small attack existence** (for Section 3.4 NP membership):
for any well-formed protocol `prot` whose subterms all have atoms `< M` (with `2 ≤ M`) and any
`K`-bounded attack on `prot`, there exists a `K`-bounded attack `(sessions, ξ, σ*)` such that:
1. `|T_p| ≤ (K + 1) · |protSubterms prot| + 1`;
2. `|st(nf(T_p σ*))| ≤ |T_p|`;
3. every variable, name, and key in `T_p ∪ st(nf(T_p σ*))` is `< M + K · |protSubterms prot|`;
4. every term in `st(nf(T_p σ*))` is ground. -/
theorem exists_bounded_small_attack {K M : ℕ} {prot : Protocol ℕ ℕ ℕ}
    (hprot : prot.WellFormed 0 (Function.Embedding.refl ℕ))
    (hM2 : 2 ≤ M)
    (hM_prot : ∀ t ∈ protSubterms prot, Term.AtomsIn (Finset.range M) (Finset.range M) t)
    (hatk : KBoundedInsecurity K 0 (Function.Embedding.refl ℕ) 1 prot) :
    ∃ (sessions : Fin K → Session ℕ ℕ ℕ)
      (ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ))
      (σ : Subst ℕ ℕ ℕ),
      IsAttackOfSessions 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ ∧
      let B := M + K * (protSubterms prot).card
      let T_p := constSet (Function.Embedding.refl ℕ) 1 prot sessions ξ
      T_p.card ≤ (K + 1) * (protSubterms prot).card + 1 ∧
      (Term.subtermsSet (Function.Embedding.refl ℕ) (σ.nfApplySet 0 T_p)).card ≤ T_p.card ∧
      (∀ t ∈ T_p, Term.AtomsIn (Finset.range B) (Finset.range B) t) ∧
      (∀ t ∈ Term.subtermsSet (Function.Embedding.refl ℕ) (σ.nfApplySet 0 T_p),
        Term.AtomsIn ∅ (Finset.range B) t) ∧
      (∀ i : Fin K, ∀ t ∈ Term.subtermsSet (Function.Embedding.refl ℕ)
        (stepTerms (sessions i).instSteps),
        Term.AtomsIn (Finset.range B) (Finset.range B) t) := by
  let idE := Function.Embedding.refl ℕ
  rcases hatk with ⟨ξ₀, σ₀, sessions₀, hatk₀⟩
  let Tset₀ := typedSet 0 idE 1 prot sessions₀ ξ₀ σ₀
  let σ₁ := smallSubst 0 Tset₀ σ₀
  have hatk₁ : IsAttackOfSessions 0 idE 1 prot sessions₀ ξ₀ σ₁ :=
    smallSubst_isAttackOfSessions hprot hatk₀
  have hrun₁ := hatk₁.1
  let T₀ := constSet idE 1 prot sessions₀ ξ₀
  let T_all : Finset (Term ℕ ℕ ℕ) :=
    T₀ ∪ Finset.univ.biUnion (fun i : Fin K =>
      Term.subtermsSet idE (stepTerms (sessions₀ i).instSteps))
  let S₁ := Term.subtermsSet idE (σ₁.nfApplySet 0 T₀)
  have hS₁_card : S₁.card ≤ T₀.card :=
    subterms_nf_constSet_smallSubst_card_le hprot hatk₀.1
  let imgUnion : Finset (Term ℕ ℕ ℕ) :=
    Finset.univ.biUnion (fun i : Fin K => (protSubterms prot).image (sessions₀ i).honSubst.apply)
  have hsub_sess : ∀ (i : Fin K) {v : Term ℕ ℕ ℕ},
      v ∈ (sessions₀ i).role.initTerms ∪ stepTerms (sessions₀ i).role.steps →
      Term.subterms idE ((sessions₀ i).honSubst.apply v) ⊆ imgUnion := by
    intro i v hv
    have hval := hrun₁.1 i
    have hwf_r := hprot.2 (sessions₀ i).role hval.1
    have hvat : ∀ x ∈ v.vars,
        (∃ a, (sessions₀ i).honSubst.toFun x = .name a) ∨
        (∃ y, (sessions₀ i).honSubst.toFun x = .var y) := by
      intro x hx
      rcases Finset.mem_union.mp hv with hvi | hvs
      · exact Or.inl (hval.2.1 x (hwf_r.2.2.1 (Term.mem_varsSet.mpr ⟨v, hvi, hx⟩)))
      · rcases (Role.mem_stepVars_iff_mem_agVars_or_intVars _ x).mp
            (Term.mem_varsSet.mpr ⟨v, hvs, hx⟩) with hag | hint
        · exact Or.inl (hval.2.1 x hag)
        · exact Or.inr (hval.2.2.1 x hint)
    rw [subterms_apply_of_atomic hvat]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨q, hqv, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨q, ?_, rfl⟩⟩
    exact Term.mem_subtermsSet_trans (role_terms_subset_protSubterms hval.1 hv) hqv
  have hT_all_sub : T_all ⊆
      insert (.name 1) (Term.subtermsSet idE prot.initKnowledge ∪ imgUnion) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw0 | hws
    · rcases mem_constSet.mp hw0 with ⟨u, hu, hwu⟩
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hu
      rcases hu with (((hu_init | ⟨i, hu_si⟩) | hu_step) | rfl)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Term.mem_subtermsSet.mpr ⟨u, hu_init, hwu⟩))
      · rcases Session.mem_instInit.mp hu_si with ⟨v, hv, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (hsub_sess i (Finset.mem_union_left _ hv) hwu))
      · rcases mem_stepTerms.mp hu_step with ⟨p, hpξ, hpu⟩
        rcases hrun₁.2.2.1 with ⟨tag, rfl, hpre⟩
        rcases List.mem_map.mp hpξ with ⟨⟨i, q⟩, hq_tag, rfl⟩
        have hq_inst : q ∈ (sessions₀ i).instSteps := by
          have hmem_filt : q ∈ (tag.filter (fun z => z.1 == i)).map Prod.snd :=
            List.mem_map.mpr ⟨(i, q), List.mem_filter.mpr ⟨hq_tag, by simp⟩, rfl⟩
          exact (hpre i).subset hmem_filt
        rw [Session.instSteps_eq] at hq_inst
        rcases List.mem_map.mp hq_inst with ⟨r, hr_steps, rfl⟩
        rcases hpu with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (hsub_sess i (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨r, hr_steps, Or.inl rfl⟩))
              hwu))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (hsub_sess i (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨r, hr_steps, Or.inr rfl⟩))
              hwu))
      · simp only [Term.subterms_name, Finset.mem_singleton] at hwu; subst hwu
        exact Finset.mem_insert_self _ _
    · rcases Finset.mem_biUnion.mp hws with ⟨i, _, hwi⟩
      rcases Term.mem_subtermsSet.mp hwi with ⟨u, hu, hwu⟩
      rcases mem_stepTerms.mp hu with ⟨p, hp_inst, hpu⟩
      rw [Session.instSteps_eq] at hp_inst
      rcases List.mem_map.mp hp_inst with ⟨r, hr_steps, rfl⟩
      rcases hpu with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (hsub_sess i (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨r, hr_steps, Or.inl rfl⟩))
            hwu))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (hsub_sess i (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨r, hr_steps, Or.inr rfl⟩))
            hwu))
  have hT_all_closed : ∀ u ∈ T_all, ∀ w ∈ Term.subterms idE u, w ∈ T_all := by
    intro u hu w hwu
    rcases Finset.mem_union.mp hu with hu0 | hus
    · exact Finset.mem_union_left _ (mem_constSet_trans hu0 hwu)
    · rcases Finset.mem_biUnion.mp hus with ⟨i, hi, hui⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, hi, Term.mem_subtermsSet_trans hui hwu⟩)
  have himg_card : imgUnion.card ≤ K * (protSubterms prot).card := by
    calc imgUnion.card
        ≤ Finset.univ.sum (fun i : Fin K =>
            ((protSubterms prot).image (sessions₀ i).honSubst.apply).card) :=
          Finset.card_biUnion_le
      _ ≤ Finset.univ.sum (fun _i : Fin K => (protSubterms prot).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = K * (protSubterms prot).card := by simp
  have hT₀_card : T₀.card ≤ (K + 1) * (protSubterms prot).card + 1 := by
    have hinit_sub : Term.subtermsSet idE prot.initKnowledge ⊆ protSubterms prot := fun u hu => by
      rcases Term.mem_subtermsSet.mp hu with ⟨v, hv, huv⟩
      exact Term.mem_subtermsSet_trans (initKnowledge_subset_protSubterms prot hv) huv
    have hsub : T₀ ⊆ insert (.name 1) (protSubterms prot ∪ imgUnion) := fun u hu => by
      have h1 := hT_all_sub (Finset.mem_union_left _ hu)
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_union.mp h2 with hi | hg
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hinit_sub hi))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hg)
    calc T₀.card
        ≤ (insert (.name 1) (protSubterms prot ∪ imgUnion)).card := Finset.card_le_card hsub
      _ ≤ (protSubterms prot ∪ imgUnion).card + 1 := Finset.card_insert_le _ _
      _ ≤ (protSubterms prot).card + imgUnion.card + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (protSubterms prot).card + K * (protSubterms prot).card + 1 := by omega
      _ = (K + 1) * (protSubterms prot).card + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
  let V_act : Finset ℕ :=
    T_all.biUnion (fun w => match w with | .var x => {x} | _ => ∅)
  let E_act : Finset ℕ :=
    T_all.biUnion (fun w => match w with | .name a => if M ≤ a then {a} else ∅ | _ => ∅)
  let N_act : Finset ℕ := Finset.range M ∪ E_act
  have hmem_V : ∀ x, x ∈ V_act ↔ Term.var x ∈ T_all := by
    intro x
    simp only [V_act, Finset.mem_biUnion]
    constructor
    · rintro ⟨w, hw, hxy⟩
      cases w with
      | var y => rw [Finset.mem_singleton] at hxy; subst hxy; exact hw
      | _ => exact absurd hxy (Finset.notMem_empty x)
    · intro hx
      exact ⟨.var x, hx, Finset.mem_singleton_self x⟩
  have hmem_E : ∀ a, a ∈ E_act ↔ M ≤ a ∧ Term.name a ∈ T_all := by
    intro a
    simp only [E_act, Finset.mem_biUnion]
    constructor
    · rintro ⟨w, hw, hab⟩
      cases w with
      | name b =>
        by_cases hbM : M ≤ b
        · simp only [hbM, ↓reduceIte, Finset.mem_singleton] at hab; subst hab; exact ⟨hbM, hw⟩
        · simp only [hbM, ↓reduceIte, Finset.notMem_empty] at hab
      | var _ | pk _ | pair _ _ | senc _ _ | aenc _ _ | xor _ => simp at hab
    · rintro ⟨haM, ha⟩
      exact ⟨.name a, ha, by simp [haM]⟩
  have hV_card : V_act.card ≤ K * (protSubterms prot).card := by
    have hsub : V_act.image (Term.var (N := ℕ) (K := ℕ)) ⊆ imgUnion := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      have hxT := (hmem_V x).mp hx
      rcases Finset.mem_insert.mp (hT_all_sub hxT) with h1 | h2
      · cases h1
      · rcases Finset.mem_union.mp h2 with hinit | himg
        · rcases Term.mem_subtermsSet.mp hinit with ⟨u, hu, hxu⟩
          have hxv : x ∈ u.vars := Term.vars_subset_of_mem_subterms hxu (by simp)
          have hgr := (hprot.1 u hu).1
          rw [Term.isGround_iff_vars_eq_empty] at hgr; rw [hgr] at hxv
          exact absurd hxv (Finset.notMem_empty x)
        · exact himg
    have hinj : Function.Injective (Term.var (V := ℕ) (N := ℕ) (K := ℕ)) :=
      fun _ _ h => Term.var.inj h
    calc V_act.card
        = (V_act.image (Term.var (N := ℕ) (K := ℕ))).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ imgUnion.card := Finset.card_le_card hsub
      _ ≤ K * (protSubterms prot).card := himg_card
  have hE_card : E_act.card ≤ K * (protSubterms prot).card := by
    have hsub : E_act.image (Term.name (V := ℕ) (K := ℕ)) ⊆ imgUnion := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      rcases (hmem_E a).mp ha with ⟨haM, haT⟩
      rcases Finset.mem_insert.mp (hT_all_sub haT) with h1 | h2
      · simp only [Term.name.injEq] at h1; omega
      · rcases Finset.mem_union.mp h2 with hinit | himg
        · rcases Term.mem_subtermsSet.mp hinit with ⟨u, hu, hau⟩
          have hu_p : u ∈ protSubterms prot := initKnowledge_subset_protSubterms prot hu
          have haM' : a ∈ Finset.range M :=
            ((Term.atomsIn_iff_subterms _ _ u).mp (hM_prot u hu_p)).2 a hau
          exact absurd (Finset.mem_range.mp haM') (by omega)
        · exact himg
    have hinj : Function.Injective (Term.name (V := ℕ) (N := ℕ) (K := ℕ)) :=
      fun _ _ h => Term.name.inj h
    calc E_act.card
        = (E_act.image (Term.name (V := ℕ) (K := ℕ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ imgUnion.card := Finset.card_le_card hsub
      _ ≤ K * (protSubterms prot).card := himg_card
  have hT_all_atoms : ∀ t ∈ T_all, Term.AtomsIn V_act N_act t := by
    intro t ht
    rw [Term.atomsIn_iff_subterms]
    refine ⟨fun x hx => (hmem_V x).mpr (hT_all_closed t ht _ hx), fun a ha => ?_⟩
    by_cases haM : a < M
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr haM)
    · exact Finset.mem_union_right _ ((hmem_E a).mpr ⟨by omega, hT_all_closed t ht _ ha⟩)
  let fV : ℕ → ℕ := fun x => (V_act.sort (· ≤ ·)).idxOf x
  let gV : ℕ → ℕ := fun z => (V_act.sort (· ≤ ·)).getD z 0
  let fN : ℕ → ℕ := fun a => if a < M then a else M + (E_act.sort (· ≤ ·)).idxOf a
  have hfV_mono : ∀ x ∈ V_act, ∀ y ∈ V_act, x < y → fV x < fV y :=
    fun _ hx _ hy hxy => idxOf_lt_of_lt_sort hx hy hxy
  have hfV_lt : ∀ x ∈ V_act, fV x < M + K * (protSubterms prot).card := by
    intro x hx
    have h1 : fV x < (V_act.sort (· ≤ ·)).length :=
      List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hx)
    rw [Finset.length_sort] at h1
    omega
  have hgV_fV : ∀ x ∈ V_act, gV (fV x) = x := by
    intro x hx
    have h1 : fV x < (V_act.sort (· ≤ ·)).length :=
      List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hx)
    simp only [gV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, fV,
      List.getElem_idxOf]
  have hfN_fix : ∀ a < M, fN a = a := fun a ha => ite_eq_left_iff.mpr (fun h => absurd ha h)
  have hfN0 : fN 0 = 0 := hfN_fix 0 (by omega)
  have hfN1 : fN 1 = 1 := hfN_fix 1 (by omega)
  have h0N : 0 ∈ N_act := Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have hfN_mono : ∀ a ∈ N_act, ∀ b ∈ N_act, a < b → fN a < fN b := by
    intro a ha b hb hab
    by_cases haM : a < M <;> by_cases hbM : b < M
    · simp only [fN, haM, hbM, ↓reduceIte]; exact hab
    · simp only [fN, haM, hbM, ↓reduceIte]; omega
    · omega
    · simp only [fN, haM, hbM, ↓reduceIte]
      have haE : a ∈ E_act := by
        rcases Finset.mem_union.mp ha with h1 | h2
        · exact absurd (Finset.mem_range.mp h1) haM
        · exact h2
      have hbE : b ∈ E_act := by
        rcases Finset.mem_union.mp hb with h1 | h2
        · exact absurd (Finset.mem_range.mp h1) hbM
        · exact h2
      exact Nat.add_lt_add_left (idxOf_lt_of_lt_sort haE hbE hab) M
  have hfN_lt : ∀ a ∈ N_act, fN a < M + K * (protSubterms prot).card := by
    intro a ha
    by_cases haM : a < M
    · simp only [fN, haM, ↓reduceIte]; omega
    · simp only [fN, haM, ↓reduceIte]
      have haE : a ∈ E_act := by
        rcases Finset.mem_union.mp ha with h1 | h2
        · exact absurd (Finset.mem_range.mp h1) haM
        · exact h2
      have h1 : (E_act.sort (· ≤ ·)).idxOf a < (E_act.sort (· ≤ ·)).length :=
        List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr haE)
      rw [Finset.length_sort] at h1
      omega
  let honSubst' : Fin K → Subst ℕ ℕ ℕ := fun i =>
    Subst.ofFun ((sessions₀ i).role.agVars ∪ (sessions₀ i).role.intVars)
      (fun x => Term.mapAtom fV fN ((sessions₀ i).honSubst.toFun x))
  let sessions : Fin K → Session ℕ ℕ ℕ := fun i =>
    { role := (sessions₀ i).role, honSubst := honSubst' i }
  let ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ) :=
    ξ₀.map (fun p => (Term.mapAtom fV fN p.1, Term.mapAtom fV fN p.2))
  have htau_eq : ∀ (i : Fin K) {v : Term ℕ ℕ ℕ},
      v ∈ (sessions₀ i).role.initTerms ∪ stepTerms (sessions₀ i).role.steps →
      (sessions i).honSubst.apply v = Term.mapAtom fV fN ((sessions₀ i).honSubst.apply v) := by
    intro i v hv
    have hval := hrun₁.1 i
    have hwf_r := hprot.2 (sessions₀ i).role hval.1
    refine mapAtom_apply_of_role hfN_fix (hM_prot v (role_terms_subset_protSubterms hval.1 hv))
      (fun x hx => ?_)
    have hxd : x ∈ (sessions₀ i).role.agVars ∪ (sessions₀ i).role.intVars := by
      rcases Finset.mem_union.mp hv with hvi | hvs
      · exact Finset.mem_union_left _ (hwf_r.2.2.1 (Term.mem_varsSet.mpr ⟨v, hvi, hx⟩))
      · rcases (Role.mem_stepVars_iff_mem_agVars_or_intVars _ x).mp
            (Term.mem_varsSet.mpr ⟨v, hvs, hx⟩) with hag | hint
        · exact Finset.mem_union_left _ hag
        · exact Finset.mem_union_right _ hint
    simp [sessions, honSubst', Subst.ofFun_apply_of_mem hxd]
  have hinstSteps_eq : ∀ i : Fin K,
      (sessions i).instSteps =
        (sessions₀ i).instSteps.map
          (fun p => (Term.mapAtom fV fN p.1, Term.mapAtom fV fN p.2)) := by
    intro i
    rw [Session.instSteps_eq, Session.instSteps_eq, List.map_map]
    refine List.map_congr_left (fun p hp => ?_)
    have h1 := htau_eq i (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨p, hp, Or.inl rfl⟩))
    have h2 := htau_eq i (Finset.mem_union_right _ (mem_stepTerms.mpr ⟨p, hp, Or.inr rfl⟩))
    exact Prod.ext h1 h2
  have hinstInit_eq : ∀ i : Fin K,
      (sessions i).instInit = (sessions₀ i).instInit.image (Term.mapAtom fV fN) := by
    intro i
    ext w
    simp only [Session.mem_instInit, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(sessions₀ i).honSubst.apply u, ⟨u, hu, rfl⟩,
        (htau_eq i (Finset.mem_union_left _ hu)).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, htau_eq i (Finset.mem_union_left _ hu)⟩
  have hT₀_vars : ∀ t ∈ T₀, t.vars ⊆ σ₁.dom := by
    intro t ht0
    rw [hrun₁.2.2.2.2.2.1]
    rcases mem_constSet.mp ht0 with ⟨u, hu, htu⟩
    have hvu : t.vars ⊆ u.vars := Term.vars_subset_of_mem_subterms htu
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hu
    rcases hu with (((hu_i | ⟨i, hu_si⟩) | hu_st) | rfl)
    · have := (hprot.1 u hu_i).1; rw [Term.isGround_iff_vars_eq_empty] at this; rw [this] at hvu
      exact Finset.Subset.trans hvu (Finset.empty_subset _)
    · have := Session.instInit_isGround hprot (hrun₁.1 i) hu_si
      rw [Term.isGround_iff_vars_eq_empty] at this; rw [this] at hvu
      exact Finset.Subset.trans hvu (Finset.empty_subset _)
    · exact fun y hy => Term.mem_varsSet.mpr ⟨u, hu_st, hvu hy⟩
    · simp only [Term.vars_name] at hvu
      exact Finset.Subset.trans hvu (Finset.empty_subset _)
  have hS₁_atoms : ∀ w ∈ S₁, Term.AtomsIn ∅ N_act w := by
    intro w hw
    rcases Term.mem_subtermsSet.mp hw with ⟨u, hu, hwu⟩
    rcases Subst.mem_nfApplySet.mp hu with ⟨t, ht0, rfl⟩
    rw [Term.atomsIn_iff_subterms]
    refine ⟨fun x hx => ?_, fun a ha => ?_⟩
    · have hxv : x ∈ (Term.nf 0 (σ₁.apply t)).vars :=
        Term.vars_subset_of_mem_subterms (Term.subterms_subset_of_mem_subterms hwu hx) (by simp)
      have hxv2 : x ∈ (σ₁.apply t).vars := Term.vars_nf_subset 0 _ hxv
      rw [Subst.vars_apply] at hxv2
      rcases Finset.mem_biUnion.mp hxv2 with ⟨y, hyt, hxy⟩
      have hgr := hrun₁.2.2.2.2.1 y (hT₀_vars t ht0 hyt)
      rw [Term.isGround_iff_vars_eq_empty] at hgr; rw [hgr] at hxy
      exact absurd hxy (Finset.notMem_empty x)
    · have ha' : Term.name a ∈ Term.subterms idE (Term.nf 0 (σ₁.apply t)) :=
        Term.subterms_subset_of_mem_subterms hwu ha
      rcases names_subterms_nf_apply σ₁ ha' with rfl | hat | ⟨x, hxt, hax⟩
      · exact h0N
      · exact ((Term.atomsIn_iff_subterms _ _ _).mp
          (hT_all_atoms t (Finset.mem_union_left _ ht0))).2 a hat
      · have hxdom : x ∈ σ₀.dom := by
          have h1 := hT₀_vars t ht0 hxt
          rwa [smallSubst_dom] at h1
        rcases names_smallSubst_subset hprot hatk₀.1 hxdom hax with rfl | haT₀
        · exact h0N
        · exact ((Term.atomsIn_iff_subterms _ _ _).mp
            (hT_all_atoms (.name a) (Finset.mem_union_left _ haT₀))).2 a (by simp)
  have hvars_step_ξ : Term.varsSet (stepTerms ξ) = σ₁.dom.image fV := by
    rw [hrun₁.2.2.2.2.2.1]
    ext z
    simp only [Term.mem_varsSet, mem_stepTerms, Finset.mem_image, ξ, List.mem_map]
    constructor
    · rintro ⟨w, ⟨_, ⟨p, hp, rfl⟩, rfl | rfl⟩, hzw⟩
      · rw [Term.vars_mapAtom] at hzw
        rcases Finset.mem_image.mp hzw with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨p.1, ⟨p, hp, Or.inl rfl⟩, hx⟩, rfl⟩
      · rw [Term.vars_mapAtom] at hzw
        rcases Finset.mem_image.mp hzw with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨p.2, ⟨p, hp, Or.inr rfl⟩, hx⟩, rfl⟩
    · rintro ⟨x, ⟨u, ⟨p, hp, rfl | rfl⟩, hxu⟩, rfl⟩
      · exact ⟨Term.mapAtom fV fN p.1, ⟨_, ⟨p, hp, rfl⟩, Or.inl rfl⟩,
          by rw [Term.vars_mapAtom]; exact Finset.mem_image_of_mem fV hxu⟩
      · exact ⟨Term.mapAtom fV fN p.2, ⟨_, ⟨p, hp, rfl⟩, Or.inr rfl⟩,
          by rw [Term.vars_mapAtom]; exact Finset.mem_image_of_mem fV hxu⟩
  let σ : Subst ℕ ℕ ℕ :=
    Subst.ofFun (Term.varsSet (stepTerms ξ)) (fun z => Term.mapAtom fV fN (σ₁.toFun (gV z)))
  have hσ_dom : σ.dom = Term.varsSet (stepTerms ξ) := by simp [σ]
  have hσ_toFun : ∀ x ∈ σ₁.dom, σ.toFun (fV x) = Term.mapAtom fV fN (σ₁.toFun x) := by
    intro x hx
    have hxV : x ∈ V_act := by
      rw [hmem_V]
      rw [hrun₁.2.2.2.2.2.1] at hx
      rcases Term.mem_varsSet.mp hx with ⟨u, hu, hxu⟩
      exact Finset.mem_union_left _
        (mem_constSet_trans (stepTerms_subset_constSet _ _ _ _ _ hu)
          (Term.var_mem_subterms_of_mem_vars hxu))
    have hfz : fV x ∈ σ.dom := by
      rw [hσ_dom, hvars_step_ξ]; exact Finset.mem_image_of_mem fV hx
    simp only [σ, Subst.ofFun_apply_of_mem (hσ_dom ▸ hfz), hgV_fV x hxV]
  have hσ_nf_apply : ∀ {t : Term ℕ ℕ ℕ}, t ∈ T₀ →
      Term.nf 0 (σ.apply (Term.mapAtom fV fN t)) = Term.mapAtom fV fN (Term.nf 0 (σ₁.apply t)) := by
    intro t ht0
    have ht_vars : t.vars ⊆ σ₁.dom := hT₀_vars t ht0
    rw [subst_apply_mapAtom (fun x hx => hσ_toFun x (ht_vars hx))]
    have hat_app : Term.AtomsIn V_act N_act (σ₁.apply t) := by
      have ht_at := hT_all_atoms t (Finset.mem_union_left _ ht0)
      suffices h : ∀ n (q : Term ℕ ℕ ℕ), q.treeSize ≤ n →
          Term.AtomsIn V_act N_act q → q.vars ⊆ σ₁.dom →
          Term.AtomsIn V_act N_act (σ₁.apply q) from
        h t.treeSize t le_rfl ht_at ht_vars
      intro n
      induction n with
      | zero => intro q hq; exact absurd (Term.treeSize_pos q) (by omega)
      | succ n ih =>
        intro q hq hqa hqv
        cases q with
        | var x =>
          have hxdom : x ∈ σ₁.dom := hqv (by simp)
          have hxm : σ₁.toFun x ∈ S₁ := by
            refine Term.mem_subtermsSet.mpr ⟨Term.nf 0 (σ₁.apply (.var x)), ?_, ?_⟩
            · refine Subst.mem_nfApplySet.mpr ⟨.var x, ?_, rfl⟩
              rw [hrun₁.2.2.2.2.2.1] at hxdom
              rcases Term.mem_varsSet.mp hxdom with ⟨u, hu, hxu⟩
              exact mem_constSet_trans (stepTerms_subset_constSet _ _ _ _ _ hu)
                (Term.var_mem_subterms_of_mem_vars hxu)
            · rw [Subst.apply_var, (hrun₁.2.2.2.1 x hxdom).nf_eq]
              exact Term.self_mem_subterms _ _
          have hatx := hS₁_atoms _ hxm
          rw [Subst.apply_var]
          rw [Term.atomsIn_iff_subterms] at hatx ⊢
          exact ⟨fun y hy => absurd (hatx.1 y hy) (Finset.notMem_empty y), hatx.2⟩
        | name _ => rw [Subst.apply_name]; exact hqa
        | pk _ => rw [Subst.apply_pk]; exact hqa
        | pair q₁ q₂ =>
          simp only [Term.treeSize_pair] at hq
          rw [Term.atomsIn_pair] at hqa
          rw [Subst.apply_pair, Term.atomsIn_pair]
          exact ⟨ih q₁ (by omega) hqa.1 (fun x hx => hqv (by simp [hx])),
            ih q₂ (by omega) hqa.2 (fun x hx => hqv (by simp [hx]))⟩
        | senc q₁ q₂ =>
          simp only [Term.treeSize_senc] at hq
          rw [Term.atomsIn_senc] at hqa
          rw [Subst.apply_senc, Term.atomsIn_senc]
          exact ⟨ih q₁ (by omega) hqa.1 (fun x hx => hqv (by simp [hx])),
            ih q₂ (by omega) hqa.2 (fun x hx => hqv (by simp [hx]))⟩
        | aenc q₁ _ =>
          simp only [Term.treeSize_aenc] at hq
          rw [Term.atomsIn_aenc] at hqa
          rw [Subst.apply_aenc, Term.atomsIn_aenc]
          exact ⟨ih q₁ (by omega) hqa.1 (fun x hx => hqv (by simp [hx])), hqa.2⟩
        | xor qs =>
          rw [Subst.apply_xor, Term.atomsIn_xor]
          intro r hr
          rcases List.mem_map.mp hr with ⟨q₁, hq₁, rfl⟩
          have hltq := Term.treeSize_lt_xor hq₁
          refine ih q₁ (by omega) ((Term.atomsIn_xor _ _ _).mp hqa q₁ hq₁) (fun x hx => hqv ?_)
          clear hq hqa hqv hltq hr
          induction qs with
          | nil => cases hq₁
          | cons c cs ihc =>
            rw [Term.vars_xor_cons, Finset.mem_union]
            rcases List.mem_cons.mp hq₁ with rfl | hq₁'
            · exact Or.inl hx
            · exact Or.inr (ihc hq₁')
    exact (Term.mapAtom_nf hfV_mono hfN_mono h0N hfN0 hat_app).symm
  have hvalid : ∀ i : Fin K, (sessions i).Valid 0 prot := by
    intro i
    have hval := hrun₁.1 i
    refine ⟨hval.1, fun x hx => ?_, fun x hx => ?_, fun p hp => ?_⟩
    · rcases hval.2.1 x hx with ⟨a, ha⟩
      refine ⟨fN a, ?_⟩
      simp [sessions, honSubst', Subst.ofFun_apply_of_mem (Finset.mem_union_left _ hx), ha]
    · rcases hval.2.2.1 x hx with ⟨y, hy⟩
      refine ⟨fV y, ?_⟩
      simp [sessions, honSubst', Subst.ofFun_apply_of_mem (Finset.mem_union_right _ hx), hy]
    · rw [hinstSteps_eq i] at hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqn := hval.2.2.2 q hq
      have hq1_in : q.1 ∈ T_all := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Term.subset_subtermsSet _ _ (mem_stepTerms.mpr ⟨q, hq, Or.inl rfl⟩)⟩)
      have hq2_in : q.2 ∈ T_all := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Term.subset_subtermsSet _ _ (mem_stepTerms.mpr ⟨q, hq, Or.inr rfl⟩)⟩)
      exact ⟨Term.isNormalized_mapAtom hfV_mono hfN_mono h0N hfN0 (hT_all_atoms _ hq1_in) hqn.1,
        Term.isNormalized_mapAtom hfV_mono hfN_mono h0N hfN0 (hT_all_atoms _ hq2_in) hqn.2⟩
  have hcoh : ∀ i j : Fin K, i ≠ j → Session.Coherent (sessions i) (sessions j) := by
    intro i j hij
    have hcij := hrun₁.2.1 i j hij
    rw [Session.coherent_iff_disjoint, Finset.disjoint_left] at hcij ⊢
    intro z hzi hzj
    rcases Term.mem_varsSet.mp hzi with ⟨w₁, hw₁, hzw₁⟩
    rcases mem_stepTerms.mp hw₁ with ⟨p₁, hp₁, hwp₁⟩
    rw [hinstSteps_eq i] at hp₁
    rcases List.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Term.mem_varsSet.mp hzj with ⟨w₂, hw₂, hzw₂⟩
    rcases mem_stepTerms.mp hw₂ with ⟨p₂, hp₂, hwp₂⟩
    rw [hinstSteps_eq j] at hp₂
    rcases List.mem_map.mp hp₂ with ⟨q₂, hq₂, rfl⟩
    have hget1 : ∃ x₁ ∈ Term.varsSet (stepTerms (sessions₀ i).instSteps),
        x₁ ∈ V_act ∧ fV x₁ = z := by
      rcases hwp₁ with rfl | rfl
      · rw [Term.vars_mapAtom] at hzw₁
        rcases Finset.mem_image.mp hzw₁ with ⟨x₁, hx₁, rfl⟩
        have hq1_in : q₁.1 ∈ T_all := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Term.subset_subtermsSet _ _ (mem_stepTerms.mpr ⟨q₁, hq₁, Or.inl rfl⟩)⟩)
        exact ⟨x₁, Term.mem_varsSet.mpr ⟨q₁.1, mem_stepTerms.mpr ⟨q₁, hq₁, Or.inl rfl⟩, hx₁⟩,
          (hmem_V x₁).mpr (hT_all_closed _ hq1_in _ (Term.var_mem_subterms_of_mem_vars hx₁)), rfl⟩
      · rw [Term.vars_mapAtom] at hzw₁
        rcases Finset.mem_image.mp hzw₁ with ⟨x₁, hx₁, rfl⟩
        have hq1_in : q₁.2 ∈ T_all := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Term.subset_subtermsSet _ _ (mem_stepTerms.mpr ⟨q₁, hq₁, Or.inr rfl⟩)⟩)
        exact ⟨x₁, Term.mem_varsSet.mpr ⟨q₁.2, mem_stepTerms.mpr ⟨q₁, hq₁, Or.inr rfl⟩, hx₁⟩,
          (hmem_V x₁).mpr (hT_all_closed _ hq1_in _ (Term.var_mem_subterms_of_mem_vars hx₁)), rfl⟩
    have hget2 : ∃ x₂ ∈ Term.varsSet (stepTerms (sessions₀ j).instSteps),
        x₂ ∈ V_act ∧ fV x₂ = z := by
      rcases hwp₂ with rfl | rfl
      · rw [Term.vars_mapAtom] at hzw₂
        rcases Finset.mem_image.mp hzw₂ with ⟨x₂, hx₂, rfl⟩
        have hq2_in : q₂.1 ∈ T_all := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Term.subset_subtermsSet _ _ (mem_stepTerms.mpr ⟨q₂, hq₂, Or.inl rfl⟩)⟩)
        exact ⟨x₂, Term.mem_varsSet.mpr ⟨q₂.1, mem_stepTerms.mpr ⟨q₂, hq₂, Or.inl rfl⟩, hx₂⟩,
          (hmem_V x₂).mpr (hT_all_closed _ hq2_in _ (Term.var_mem_subterms_of_mem_vars hx₂)), rfl⟩
      · rw [Term.vars_mapAtom] at hzw₂
        rcases Finset.mem_image.mp hzw₂ with ⟨x₂, hx₂, rfl⟩
        have hq2_in : q₂.2 ∈ T_all := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Term.subset_subtermsSet _ _ (mem_stepTerms.mpr ⟨q₂, hq₂, Or.inr rfl⟩)⟩)
        exact ⟨x₂, Term.mem_varsSet.mpr ⟨q₂.2, mem_stepTerms.mpr ⟨q₂, hq₂, Or.inr rfl⟩, hx₂⟩,
          (hmem_V x₂).mpr (hT_all_closed _ hq2_in _ (Term.var_mem_subterms_of_mem_vars hx₂)), rfl⟩
    rcases hget1 with ⟨x₁, hx₁s, hx₁V, rfl⟩
    rcases hget2 with ⟨x₂, hx₂s, hx₂V, hfeq⟩
    have hxeq : x₁ = x₂ := by
      have := congrArg gV hfeq
      rw [hgV_fV x₁ hx₁V, hgV_fV x₂ hx₂V] at this
      exact this.symm
    subst hxeq
    exact hcij hx₁s hx₂s
  have hinter : IsInterleavingPrefix (fun i => (sessions i).instSteps) ξ := by
    rcases hrun₁.2.2.1 with ⟨tag, htag_map, htag_pre⟩
    let mp := fun p : Term ℕ ℕ ℕ × Term ℕ ℕ ℕ => (Term.mapAtom fV fN p.1, Term.mapAtom fV fN p.2)
    refine ⟨tag.map (fun z => (z.1, mp z.2)), ?_, fun i => ?_⟩
    · simp only [List.map_map, ξ, ← htag_map]; rfl
    · dsimp only
      rw [hinstSteps_eq i]
      have hfilt : ∀ l : List (Fin K × Term ℕ ℕ ℕ × Term ℕ ℕ ℕ),
          ((l.map (fun z => (z.1, mp z.2))).filter (fun p => p.1 == i)).map Prod.snd =
          ((l.filter (fun p => p.1 == i)).map Prod.snd).map mp := by
        intro l
        induction l with
        | nil => simp
        | cons z zs ih =>
          by_cases hzi : (z.1 == i) = true
          · simp [hzi, ih]
          · simp [hzi, ih]
      rw [hfilt tag]
      exact (htag_pre i).map mp
  have hσ_norm : σ.IsNormalized 0 := by
    intro z hz
    rw [hσ_dom, hvars_step_ξ] at hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [hσ_toFun x hx]
    have hxm : σ₁.toFun x ∈ S₁ := by
      refine Term.mem_subtermsSet.mpr ⟨Term.nf 0 (σ₁.apply (.var x)), ?_, ?_⟩
      · refine Subst.mem_nfApplySet.mpr ⟨.var x, ?_, rfl⟩
        rw [hrun₁.2.2.2.2.2.1] at hx
        rcases Term.mem_varsSet.mp hx with ⟨u, hu, hxu⟩
        exact mem_constSet_trans (stepTerms_subset_constSet _ _ _ _ _ hu)
          (Term.var_mem_subterms_of_mem_vars hxu)
      · rw [Subst.apply_var, (hrun₁.2.2.2.1 x hx).nf_eq]
        exact Term.self_mem_subterms _ _
    have hatx := hS₁_atoms _ hxm
    have hatx' : Term.AtomsIn V_act N_act (σ₁.toFun x) := by
      rw [Term.atomsIn_iff_subterms] at hatx ⊢
      exact ⟨fun y hy => absurd (hatx.1 y hy) (Finset.notMem_empty y), hatx.2⟩
    exact Term.isNormalized_mapAtom hfV_mono hfN_mono h0N hfN0 hatx' (hrun₁.2.2.2.1 x hx)
  have hσ_ground : σ.IsGround := by
    intro z hz
    rw [hσ_dom, hvars_step_ξ] at hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [hσ_toFun x hx, Term.isGround_iff_vars_eq_empty, Term.vars_mapAtom]
    have hgr := hrun₁.2.2.2.2.1 x hx
    rw [Term.isGround_iff_vars_eq_empty] at hgr; simp [hgr]
  have hinit_fix : ∀ u ∈ prot.initKnowledge, Term.mapAtom fV fN u = u := by
    intro u hi
    have hgr := (hprot.1 u hi).1
    have hat := hM_prot u (initKnowledge_subset_protSubterms prot hi)
    refine Term.mapAtom_eq_self_of_atomsIn (Vset := ∅) (Nset := Finset.range M)
      (fun _ h => absurd h (Finset.notMem_empty _))
      (fun a ha => hfN_fix a (Finset.mem_range.mp ha)) ?_
    rw [Term.atomsIn_iff_subterms] at hat ⊢
    refine ⟨fun x hx => ?_, hat.2⟩
    have hxv := Term.vars_subset_of_mem_subterms hx
      (by rw [Term.vars_var]; exact Finset.mem_singleton_self x)
    rw [Term.isGround_iff_vars_eq_empty] at hgr; rw [hgr] at hxv
    exact absurd hxv (Finset.notMem_empty x)
  have hknow_eq : ∀ m,
      knowledgeAt prot.initKnowledge ξ m =
        (knowledgeAt prot.initKnowledge ξ₀ m).image (Term.mapAtom fV fN) := by
    intro m
    ext w
    simp only [mem_knowledgeAt, Finset.mem_image]
    constructor
    · rintro (hi | ⟨p, hp, rfl⟩)
      · exact ⟨w, Or.inl hi, hinit_fix w hi⟩
      · rw [← List.map_take] at hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact ⟨q.2, Or.inr ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨u, hi | ⟨q, hq, rfl⟩, rfl⟩
      · left; rw [hinit_fix u hi]; exact hi
      · right
        refine ⟨(Term.mapAtom fV fN q.1, Term.mapAtom fV fN q.2), ?_, rfl⟩
        rw [← List.map_take]; exact List.mem_map_of_mem hq
  have hnfKnow_eq : ∀ m,
      σ.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ m) =
        (σ₁.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ₀ m)).image (Term.mapAtom fV fN) := by
    intro m
    ext w
    simp only [Subst.mem_nfApplySet, Finset.mem_image, hknow_eq m]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu0 : u ∈ T₀ := knowledgeAt_subset_constSet idE 1 prot sessions₀ ξ₀ m hu
      exact ⟨Term.nf 0 (σ₁.apply u), ⟨u, hu, rfl⟩, (hσ_nf_apply hu0).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu0 : u ∈ T₀ := knowledgeAt_subset_constSet idE 1 prot sessions₀ ξ₀ m hu
      exact ⟨Term.mapAtom fV fN u, ⟨u, hu, rfl⟩, hσ_nf_apply hu0⟩
  have hsteps_der : ∀ i (hi : i < ξ.length),
      Derivation.Derives 0 idE
        (σ.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ i))
        (Term.nf 0 (σ.apply (ξ[i]).1)) := by
    intro i hi
    have hi0 : i < ξ₀.length := by simpa [ξ] using hi
    have hxi : (ξ[i]).1 = Term.mapAtom fV fN (ξ₀[i]).1 := by simp [ξ]
    have hq0 : (ξ₀[i]).1 ∈ T₀ :=
      stepTerms_subset_constSet idE 1 prot sessions₀ ξ₀
        (mem_stepTerms.mpr ⟨ξ₀[i], List.getElem_mem hi0, Or.inl rfl⟩)
    rw [hxi, hσ_nf_apply hq0, hnfKnow_eq i]
    refine derives_mapAtom hfV_mono hfN_mono h0N hfN0 ?_ ?_ (hrun₁.2.2.2.2.2.2 i hi0)
    · intro u hu
      rcases Subst.mem_nfApplySet.mp hu with ⟨v, hv, rfl⟩
      have hvm : Term.nf 0 (σ₁.apply v) ∈ S₁ :=
        Term.subset_subtermsSet _ _ (Subst.mem_nfApplySet.mpr
          ⟨v, knowledgeAt_subset_constSet idE 1 prot sessions₀ ξ₀ i hv, rfl⟩)
      have hat := hS₁_atoms _ hvm
      rw [Term.atomsIn_iff_subterms] at hat ⊢
      exact ⟨fun y hy => absurd (hat.1 y hy) (Finset.notMem_empty y), hat.2⟩
    · have htm : Term.nf 0 (σ₁.apply (ξ₀[i]).1) ∈ S₁ :=
        Term.subset_subtermsSet _ _ (Subst.mem_nfApplySet.mpr ⟨_, hq0, rfl⟩)
      have hat := hS₁_atoms _ htm
      rw [Term.atomsIn_iff_subterms] at hat ⊢
      exact ⟨fun y hy => absurd (hat.1 y hy) (Finset.notMem_empty y), hat.2⟩
  have hsec_der : Derivation.Derives 0 idE
      (σ.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ ξ.length)) (.name 1) := by
    have hlen : ξ.length = ξ₀.length := List.length_map _
    rw [hlen, hnfKnow_eq ξ₀.length]
    have h1eq : Term.name (V := ℕ) (K := ℕ) 1 = Term.mapAtom fV fN (.name 1) := by simp [hfN1]
    rw [h1eq]
    refine derives_mapAtom hfV_mono hfN_mono h0N hfN0 ?_ ?_ hatk₁.2
    · intro u hu
      rcases Subst.mem_nfApplySet.mp hu with ⟨v, hv, rfl⟩
      have hvm : Term.nf 0 (σ₁.apply v) ∈ S₁ :=
        Term.subset_subtermsSet _ _ (Subst.mem_nfApplySet.mpr
          ⟨v, knowledgeAt_subset_constSet idE 1 prot sessions₀ ξ₀ ξ₀.length hv, rfl⟩)
      have hat := hS₁_atoms _ hvm
      rw [Term.atomsIn_iff_subterms] at hat ⊢
      exact ⟨fun y hy => absurd (hat.1 y hy) (Finset.notMem_empty y), hat.2⟩
    · simp only [Term.atomsIn_name]; exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have hT_p_eq : constSet idE 1 prot sessions ξ = T₀.image (Term.mapAtom fV fN) := by
    let base₀ := prot.initKnowledge ∪
      (Finset.univ.biUnion (fun i : Fin K => (sessions₀ i).instInit)) ∪
      stepTerms ξ₀ ∪ {.name 1}
    let base := prot.initKnowledge ∪
      (Finset.univ.biUnion (fun i : Fin K => (sessions i).instInit)) ∪
      stepTerms ξ ∪ {.name 1}
    have hbase : base = base₀.image (Term.mapAtom fV fN) := by
      ext w
      simp only [base, base₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_image, hinstInit_eq, mem_stepTerms, ξ, List.mem_map]
      constructor
      · rintro (((hi | ⟨i, u, hu, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl | rfl⟩) | rfl)
        · exact ⟨w, Or.inl (Or.inl (Or.inl hi)), hinit_fix w hi⟩
        · exact ⟨u, Or.inl (Or.inl (Or.inr ⟨i, hu⟩)), rfl⟩
        · exact ⟨p.1, Or.inl (Or.inr ⟨p, hp, Or.inl rfl⟩), rfl⟩
        · exact ⟨p.2, Or.inl (Or.inr ⟨p, hp, Or.inr rfl⟩), rfl⟩
        · exact ⟨.name 1, Or.inr rfl, by simp [hfN1]⟩
      · rintro ⟨u, (((hi | ⟨i, hu⟩) | ⟨p, hp, rfl | rfl⟩) | rfl), rfl⟩
        · left; left; left; rw [hinit_fix u hi]; exact hi
        · exact Or.inl (Or.inl (Or.inr ⟨i, u, hu, rfl⟩))
        · exact Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, Or.inl rfl⟩)
        · exact Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, Or.inr rfl⟩)
        · exact Or.inr (by simp [hfN1])
    have hmap_sub_raw : ∀ {u : Term ℕ ℕ ℕ},
        Term.subterms idE (Term.mapAtom fV fN u) =
          (Term.subterms idE u).image (Term.mapAtom fV fN) := by
      intro u
      let τ : Subst ℕ ℕ ℕ := Subst.ofFun u.vars (fun x => .var (fV x))
      -- Direct induction on `u.treeSize` using `factors_mapAtom`:
      have hfac_map : ∀ n (q : Term ℕ ℕ ℕ), q.treeSize ≤ n →
          (Term.mapAtom fV fN q).factors = q.factors.map (Term.mapAtom fV fN) := by
        intro n
        induction n with
        | zero => intro q hq; exact absurd (Term.treeSize_pos q) (by omega)
        | succ n ih =>
          intro q hq
          cases q with
          | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
            rw [Term.factors_of_isStandard (by simp),
              Term.factors_of_isStandard (by simp)]
            simp
          | xor qs =>
            rw [Term.mapAtom_xor, Term.factors_xor, Term.factors_xor]
            have hlist : ∀ l : List (Term ℕ ℕ ℕ), (∀ v ∈ l, v.treeSize ≤ n) →
                Term.factorsList (l.map (Term.mapAtom fV fN)) =
                  (Term.factorsList l).map (Term.mapAtom fV fN) := by
              intro l hl
              induction l with
              | nil => simp
              | cons v vs ihv =>
                rw [List.map_cons, Term.factorsList_cons, Term.factorsList_cons, Multiset.map_add,
                  ih v (hl v List.mem_cons_self),
                  ihv (fun w hw => hl w (List.mem_cons_of_mem v hw))]
            exact hlist qs (fun v hv => by have := Term.treeSize_lt_xor hv; omega)
      suffices h : ∀ n (q : Term ℕ ℕ ℕ), q.treeSize ≤ n →
          Term.subterms idE (Term.mapAtom fV fN q) =
            (Term.subterms idE q).image (Term.mapAtom fV fN) from
        h u.treeSize u le_rfl
      intro n
      induction n with
      | zero => intro q hq; exact absurd (Term.treeSize_pos q) (by omega)
      | succ n ih =>
        intro q hq
        cases q with
        | var _ => simp
        | name _ => simp
        | pk _ => simp [Term.subterms_pk, idE]
        | pair q₁ q₂ =>
          simp only [Term.treeSize_pair] at hq
          simp [Term.subterms_pair, Finset.image_union, ih q₁ (by omega), ih q₂ (by omega)]
        | senc q₁ q₂ =>
          simp only [Term.treeSize_senc] at hq
          simp [Term.subterms_senc, Finset.image_union, ih q₁ (by omega), ih q₂ (by omega)]
        | aenc q₁ _ =>
          simp only [Term.treeSize_aenc] at hq
          simp [Term.subterms_aenc, idE, ih q₁ (by omega)]
        | xor qs =>
          rw [Term.mapAtom_xor, Term.subterms_xor_eq, Term.subterms_xor_eq, Finset.image_insert,
            Term.mapAtom_xor]
          congr 1
          have hfm := hfac_map (Term.xor qs).treeSize (.xor qs) le_rfl
          rw [Term.mapAtom_xor] at hfm
          rw [hfm, Multiset.toFinset_map, Finset.image_biUnion, Finset.biUnion_image]
          refine Finset.biUnion_congr rfl (fun f hf => ?_)
          have hf' := Multiset.mem_toFinset.mp hf
          have hflt : f.treeSize < (Term.xor qs).treeSize := by
            rw [Term.factors_xor] at hf'
            have hlist : ∀ l : List (Term ℕ ℕ ℕ),
                (∀ v ∈ l, v.treeSize < (Term.xor qs).treeSize) →
                f ∈ Term.factorsList l → f.treeSize < (Term.xor qs).treeSize := by
              intro l hl hfl
              induction l with
              | nil => simp at hfl
              | cons v vs ihv =>
                rw [Term.factorsList_cons, Multiset.mem_add] at hfl
                rcases hfl with hfv | hfvs
                · exact lt_of_le_of_lt (factor_treeSize_le hfv) (hl v List.mem_cons_self)
                · exact ihv (fun w hw => hl w (List.mem_cons_of_mem v hw)) hfvs
            exact hlist qs (fun v hv => Term.treeSize_lt_xor hv) hf'
          exact ih f (by omega)
    ext w
    rw [mem_constSet, Finset.mem_image]
    simp only [T₀, mem_constSet]
    change (∃ u ∈ base, w ∈ Term.subterms idE u) ↔
      ∃ x, (∃ u ∈ base₀, x ∈ Term.subterms idE u) ∧ Term.mapAtom fV fN x = w
    rw [hbase]
    constructor
    · rintro ⟨u', hu', hwu⟩
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rw [hmap_sub_raw] at hwu
      rcases Finset.mem_image.mp hwu with ⟨x, hxu, rfl⟩
      exact ⟨x, ⟨u, hu, hxu⟩, rfl⟩
    · rintro ⟨x, ⟨u, hu, hxu⟩, rfl⟩
      exact ⟨Term.mapAtom fV fN u, Finset.mem_image_of_mem _ hu,
        by rw [hmap_sub_raw]; exact Finset.mem_image_of_mem _ hxu⟩
  have hT_p_card_eq : (constSet idE 1 prot sessions ξ).card = T₀.card := by
    rw [hT_p_eq]
    refine Finset.card_image_of_injOn (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    exact Term.mapAtom_injective_on hfV_mono hfN_mono
      (hT_all_atoms t₁ (Finset.mem_union_left _ ht₁))
      (hT_all_atoms t₂ (Finset.mem_union_left _ ht₂)) heq
  have hS_eq :
      Term.subtermsSet idE (σ.nfApplySet 0 (constSet idE 1 prot sessions ξ)) =
        S₁.image (Term.mapAtom fV fN) := by
    have hnf_eq : σ.nfApplySet 0 (constSet idE 1 prot sessions ξ) =
        (σ₁.nfApplySet 0 T₀).image (Term.mapAtom fV fN) := by
      ext w
      simp only [Subst.mem_nfApplySet, Finset.mem_image, hT_p_eq]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨Term.nf 0 (σ₁.apply u), ⟨u, hu, rfl⟩, (hσ_nf_apply hu).symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨Term.mapAtom fV fN u, ⟨u, hu, rfl⟩, hσ_nf_apply hu⟩
    rw [hnf_eq]
    ext w
    simp only [S₁, Term.mem_subtermsSet, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hwu⟩
      have hu_norm : Term.IsNormalized 0 u := by
        rcases Subst.mem_nfApplySet.mp hu with ⟨v, _, rfl⟩; exact Term.isNormalized_nf 0 _
      have hu_at : Term.AtomsIn V_act N_act u := by
        have hat := hS₁_atoms u (Term.subset_subtermsSet _ _ hu)
        rw [Term.atomsIn_iff_subterms] at hat ⊢
        exact ⟨fun y hy => absurd (hat.1 y hy) (Finset.notMem_empty y), hat.2⟩
      rw [Term.subterms_mapAtom_of_normalized hfV_mono hfN_mono h0N hfN0 hu_at hu_norm] at hwu
      rcases Finset.mem_image.mp hwu with ⟨x, hxu, rfl⟩
      exact ⟨x, ⟨u, hu, hxu⟩, rfl⟩
    · rintro ⟨x, ⟨u, hu, hxu⟩, rfl⟩
      have hu_norm : Term.IsNormalized 0 u := by
        rcases Subst.mem_nfApplySet.mp hu with ⟨v, _, rfl⟩; exact Term.isNormalized_nf 0 _
      have hu_at : Term.AtomsIn V_act N_act u := by
        have hat := hS₁_atoms u (Term.subset_subtermsSet _ _ hu)
        rw [Term.atomsIn_iff_subterms] at hat ⊢
        exact ⟨fun y hy => absurd (hat.1 y hy) (Finset.notMem_empty y), hat.2⟩
      refine ⟨Term.mapAtom fV fN u, ⟨u, hu, rfl⟩, ?_⟩
      rw [Term.subterms_mapAtom_of_normalized hfV_mono hfN_mono h0N hfN0 hu_at hu_norm]
      exact Finset.mem_image_of_mem _ hxu
  refine ⟨sessions, ξ, σ,
    ⟨⟨hvalid, hcoh, hinter, hσ_norm, hσ_ground, hσ_dom, hsteps_der⟩, hsec_der⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT_p_card_eq]; exact hT₀_card
  · rw [hS_eq, hT_p_card_eq]
    exact le_trans Finset.card_image_le hS₁_card
  · intro t ht
    rw [hT_p_eq] at ht
    rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
    exact Term.atomsIn_mapAtom (fun x hx => Finset.mem_range.mpr (hfV_lt x hx))
      (fun a ha => Finset.mem_range.mpr (hfN_lt a ha))
      (hT_all_atoms u (Finset.mem_union_left _ hu))
  · intro t ht
    rw [hS_eq] at ht
    rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
    exact Term.atomsIn_mapAtom (fun _ h => absurd h (Finset.notMem_empty _))
      (fun a ha => Finset.mem_range.mpr (hfN_lt a ha)) (hS₁_atoms u hu)
  · intro i t ht
    rcases Term.mem_subtermsSet.mp ht with ⟨u, hu, htu⟩
    rcases mem_stepTerms.mp hu with ⟨p, hp, hup⟩
    rw [hinstSteps_eq i] at hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hq_norm : Term.IsNormalized 0 q.1 ∧ Term.IsNormalized 0 q.2 :=
      (hrun₁.1 i).2.2.2 q hq
    rcases hup with rfl | rfl
    · have hq1_in : q.1 ∈ T_all := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Term.subset_subtermsSet _ _ (mem_stepTerms.mpr ⟨q, hq, Or.inl rfl⟩)⟩)
      rw [Term.subterms_mapAtom_of_normalized hfV_mono hfN_mono h0N hfN0
        (hT_all_atoms _ hq1_in) hq_norm.1] at htu
      rcases Finset.mem_image.mp htu with ⟨w, hwq, rfl⟩
      exact Term.atomsIn_mapAtom (fun x hx => Finset.mem_range.mpr (hfV_lt x hx))
        (fun a ha => Finset.mem_range.mpr (hfN_lt a ha))
        (hT_all_atoms w (hT_all_closed _ hq1_in _ hwq))
    · have hq2_in : q.2 ∈ T_all := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Term.subset_subtermsSet _ _ (mem_stepTerms.mpr ⟨q, hq, Or.inr rfl⟩)⟩)
      rw [Term.subterms_mapAtom_of_normalized hfV_mono hfN_mono h0N hfN0
        (hT_all_atoms _ hq2_in) hq_norm.2] at htu
      rcases Finset.mem_image.mp htu with ⟨w, hwq, rfl⟩
      exact Term.atomsIn_mapAtom (fun x hx => Finset.mem_range.mpr (hfV_lt x hx))
        (fun a ha => Finset.mem_range.mpr (hfN_lt a ha))
        (hT_all_atoms w (hT_all_closed _ hq2_in _ hwq))

end Papers.arxiv_2506_24072
