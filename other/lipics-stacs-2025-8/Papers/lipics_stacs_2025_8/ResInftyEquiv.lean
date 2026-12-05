module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.ResInfty
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 24 (Backward Direction & Equivalence): `MP-PCR` Over `{0, ∞}` ↔ `Res(∞)`

Completes **Theorem 24** from Section 6.2 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):
translates any `MP-PCR` (`useRes = false`) refutation of `bool0InftyAxioms V ∪ cnfToD φ` into a
`Res(∞)` refutation of `φ` of polynomial size and polynomial clause/term width, and combines this
with `theorem24_resInfty_to_mpPCR` into the bidirectional equivalence
`theorem24_mpPCR_0Infty_equiv_resInfty`.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section BackwardMPPCRToResInfty

/-- Maximum clause length in a CNF formula `φ`. -/
@[expose] def cnfMaxClauseLen {V : Type*} (φ : CNF V) : ℕ :=
  (φ.map List.length).foldl max 0

private theorem le_foldl_max : ∀ (xs : List ℕ) (a : ℕ), a ≤ xs.foldl max a
  | [], _ => le_rfl
  | x :: rest, a => (le_max_left a x).trans (le_foldl_max rest (max a x))

private theorem mem_le_foldl_max : ∀ (xs : List ℕ) (a y : ℕ), y ∈ xs → y ≤ xs.foldl max a
  | [], _, _, h => by simp at h
  | x :: rest, a, y, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · exact (le_max_right a y).trans (le_foldl_max rest (max a y))
    · exact mem_le_foldl_max rest (max a x) y h'

theorem le_cnfMaxClauseLen {V : Type*} {φ : CNF V} {c : Clause V} (hc : c ∈ φ) :
    c.length ≤ cnfMaxClauseLen φ :=
  mem_le_foldl_max (φ.map List.length) 0 c.length (List.mem_map.2 ⟨c, hc, rfl⟩)

/-- `Res(∞)` clause encoding tropical inequality `p ≤ q` at term `w ∈ q.support` under the
`{0, ∞}` semantics: either some variable in `w` evaluates to `∞` (`[l]` for `l ∈ w.support`), or
some monomial `u ∈ p.support` with `p.coeff u ≤ q.coeff w` evaluates to `p.coeff u < ∞`
(`⋀_{k ∈ u.support} k.negate`). -/
@[expose] noncomputable def tropInftyClause {V : Type*} (p q : TropPoly (Literal V))
    (w : Literal V →₀ ℕ) : InftyClause V := by
  classical
  exact (w.support.toList.map fun l => [l]) ++
    ((p.support.toList.filter fun u => decide (p.coeff u ≤ q.coeff w)).map
      fun u => u.support.toList.map Std.Sat.Literal.negate)

private theorem resInftyTraceBounded_append_step {V : Type*} {bCl bTm : ℕ}
    {cur : List (ResInftyStep V)} (hbd : ResInftyTraceBounded bCl bTm cur)
    {s : ResInftyStep V} (hcl : s.concl.length ≤ bCl) (htm : ∀ t ∈ s.concl, t.length ≤ bTm) :
    ResInftyTraceBounded bCl bTm (cur ++ [s]) := by
  intro st hst
  rcases List.mem_append.1 hst with h1 | h2
  · exact hbd st h1
  · rw [List.mem_singleton] at h2; subst h2; exact ⟨hcl, htm⟩

private theorem tropInftyClause_bounds {V : Type*} {p q : TropPoly (Literal V)}
    {w : Literal V →₀ ℕ} {bT bS : ℕ} (hpT : p.support.card ≤ bT)
    (hpS : ∀ u ∈ p.support, u.support.card ≤ bS) (hwS : w.support.card ≤ bS) :
    (tropInftyClause p q w).length ≤ bS + bT ∧
    ∀ t ∈ tropInftyClause p q w, t.length ≤ max bS 1 := by
  classical
  refine ⟨?_, ?_⟩
  · simp only [tropInftyClause, List.length_append, List.length_map, Finset.length_toList]
    have hf : (p.support.toList.filter fun u => decide (p.coeff u ≤ q.coeff w)).length ≤
        p.support.toList.length := List.length_filter_le _ _
    rw [Finset.length_toList] at hf; omega
  · intro t ht
    simp only [tropInftyClause, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨l, _, rfl⟩ | ⟨u, hu, rfl⟩
    · simp
    · rw [List.mem_filter] at hu
      simp only [List.length_map, Finset.length_toList]
      exact (hpS u (Finset.mem_toList.1 hu.1)).trans (le_max_left _ _)

private theorem mem_tropInftyClause_pos {V : Type*} {p q : TropPoly (Literal V)}
    {w : Literal V →₀ ℕ} {l : Literal V} (hl : l ∈ w.support) : [l] ∈ tropInftyClause p q w := by
  classical
  simp only [tropInftyClause, List.mem_append, List.mem_map]
  exact Or.inl ⟨l, Finset.mem_toList.2 hl, rfl⟩

private theorem mem_tropInftyClause_neg {V : Type*} {p q : TropPoly (Literal V)}
    {w u : Literal V →₀ ℕ} (hu : u ∈ p.support) (hle : p.coeff u ≤ q.coeff w) :
    u.support.toList.map Std.Sat.Literal.negate ∈ tropInftyClause p q w := by
  classical
  simp only [tropInftyClause, List.mem_append, List.mem_map]
  exact Or.inr ⟨u, List.mem_filter.2 ⟨Finset.mem_toList.2 hu, decide_eq_true hle⟩, rfl⟩

private theorem mem_tropInftyClause_iff {V : Type*} {p q : TropPoly (Literal V)}
    {w : Literal V →₀ ℕ} {t : DNFTerm V} :
    t ∈ tropInftyClause p q w ↔
      (∃ l ∈ w.support, t = [l]) ∨
      (∃ u ∈ p.support, p.coeff u ≤ q.coeff w ∧
        t = u.support.toList.map Std.Sat.Literal.negate) := by
  classical
  simp only [tropInftyClause, List.mem_append, List.mem_map, List.mem_filter,
    Finset.mem_toList, decide_eq_true_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨u, ⟨hu, hle⟩, rfl⟩)
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr ⟨u, hu, hle, rfl⟩
  · rintro (⟨l, hl, rfl⟩ | ⟨u, hu, hle, rfl⟩)
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr ⟨u, ⟨hu, hle⟩, rfl⟩

/-- Given `d :: Γ` and `[l] ∈ Γ` for every `l ∈ ls_m`, derive
`((ls_m.map Std.Sat.Literal.negate) ++ d) :: Γ` in `3 * ls_m.length` steps of `Res(∞)`. -/
private theorem resInfty_conj_lits_to_term {V : Type*} {φ : CNF V} {bCl bTm : ℕ}
    (hbCl : 2 ≤ bCl) (hbTm : 1 ≤ bTm)
    (ls_m : List (Literal V)) (d : DNFTerm V) (Γ : InftyClause V)
    (hΓ_len : Γ.length + 1 ≤ bCl)
    (hΓ_tm : ∀ t ∈ Γ, t.length ≤ bTm)
    (hd_tm : ls_m.length + d.length ≤ bTm)
    (hpos : ∀ l ∈ ls_m, [l] ∈ Γ)
    {cur : List (ResInftyStep V)} (hseq : IsResInftySeq φ cur)
    (hhas : HasInftyClause cur (d :: Γ))
    (hbd : ResInftyTraceBounded bCl bTm cur) :
    ∃ ext : List (ResInftyStep V),
      IsResInftySeq φ (cur ++ ext) ∧
      HasInftyClause (cur ++ ext) ((ls_m.map Std.Sat.Literal.negate ++ d) :: Γ) ∧
      ext.length ≤ 3 * ls_m.length ∧
      ResInftyTraceBounded bCl bTm (cur ++ ext) := by
  induction ls_m generalizing cur with
  | nil =>
    exact ⟨[], by simpa using hseq, by simpa using hhas, by simp, by simpa using hbd⟩
  | cons l rest ih =>
    have hrest_tm : rest.length + d.length ≤ bTm := by simp at hd_tm; omega
    obtain ⟨ext1, hs1, hhas1, hl1, hb1⟩ :=
      ih hrest_tm (fun k hk => hpos k (List.mem_cons_of_mem _ hk)) hseq hhas hbd
    let s1 : ResInftyStep V := .taut l
    have hs2 := isResInftySeq_append_step hs1 s1 trivial
      (fun _ h => by simp [s1, ResInftyStep.prems_def] at h)
    have hb2 := resInftyTraceBounded_append_step hb1 (s := s1)
      (by simp [s1, ResInftyStep.concl_def]; omega)
      (fun t ht => by
        simp only [s1, ResInftyStep.concl_def, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [hbTm])
    have hw_sub : ∀ t ∈ s1.concl, ∃ t' ∈ [l.negate] :: Γ, ∀ k ∈ t', k ∈ t := by
      intro t ht
      simp only [s1, ResInftyStep.concl_def, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨[l], List.mem_cons_of_mem _ (hpos l List.mem_cons_self), fun _ h => h⟩
      · exact ⟨[l.negate], List.mem_cons_self, fun _ h => h⟩
    let s2 : ResInftyStep V := .weaken s1.concl ([l.negate] :: Γ) hw_sub
    have hs3 := isResInftySeq_append_step hs2 s2 trivial (fun p hp => by
      simp only [s2, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
      exact hasInftyClause_append_last _ s1)
    have hb3 := resInftyTraceBounded_append_step hb2 (s := s2)
      (by simp only [s2, ResInftyStep.concl_def, List.length_cons]; omega)
      (fun t ht => by
        simp only [s2, ResInftyStep.concl_def, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · simpa using hbTm
        · exact hΓ_tm t ht')
    let s3 : ResInftyStep V := .conj [l.negate] (rest.map Std.Sat.Literal.negate ++ d) Γ
    have hs4 := isResInftySeq_append_step hs3 s3 trivial (fun p hp => by
      simp only [s3, ResInftyStep.prems_def, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hasInftyClause_append_last _ s2
      · exact hasInftyClause_mono (hasInftyClause_mono hhas1))
    have hb4 := resInftyTraceBounded_append_step hb3 (s := s3)
      (by simp only [s3, ResInftyStep.concl_def, List.length_cons]; omega)
      (fun t ht => by
        simp only [s3, ResInftyStep.concl_def, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · simp only [List.length_append, List.length_singleton, List.length_map]
          simp only [List.length_cons] at hd_tm; omega
        · exact hΓ_tm t ht')
    refine ⟨ext1 ++ [s1, s2, s3], by simpa [List.append_assoc] using hs4, ?_, ?_,
      by simpa [List.append_assoc] using hb4⟩
    · have hlast := hasInftyClause_append_last (((cur ++ ext1) ++ [s1]) ++ [s2]) s3
      simp only [s3, ResInftyStep.concl_def, List.singleton_append] at hlast
      simpa [List.append_assoc] using hlast
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- Conjunct `ls_m.map Std.Sat.Literal.negate` onto every term of `todo`
in `Γ_pos ++ done ++ todo`. -/
private theorem resInfty_conj_list_terms {V : Type*} {φ : CNF V} {bCl bTm : ℕ}
    (hbCl : 2 ≤ bCl) (hbTm : 1 ≤ bTm)
    (ls_m : List (Literal V)) (Γ_pos done todo : InftyClause V)
    (hlen : Γ_pos.length + done.length + todo.length ≤ bCl)
    (hpos_tm : ∀ t ∈ Γ_pos, t.length ≤ bTm)
    (hdone_tm : ∀ t ∈ done, t.length ≤ bTm)
    (htodo_tm : ∀ t ∈ todo, ls_m.length + t.length ≤ bTm)
    (hpos : ∀ l ∈ ls_m, [l] ∈ Γ_pos)
    {cur : List (ResInftyStep V)} (hseq : IsResInftySeq φ cur)
    (hhas : HasInftyClause cur (Γ_pos ++ done ++ todo))
    (hbd : ResInftyTraceBounded bCl bTm cur) :
    ∃ ext : List (ResInftyStep V),
      IsResInftySeq φ (cur ++ ext) ∧
      HasInftyClause (cur ++ ext)
        (Γ_pos ++ done ++ todo.map fun d => ls_m.map Std.Sat.Literal.negate ++ d) ∧
      ext.length ≤ todo.length * (3 * ls_m.length + 2) ∧
      ResInftyTraceBounded bCl bTm (cur ++ ext) := by
  induction todo generalizing cur done with
  | nil =>
    exact ⟨[], by simpa using hseq, by simpa using hhas, by simp, by simpa using hbd⟩
  | cons d rest ih =>
    have hsub1 : ∀ t ∈ Γ_pos ++ done ++ d :: rest,
        ∃ t' ∈ d :: (Γ_pos ++ done ++ rest), ∀ k ∈ t', k ∈ t := by
      intro t ht
      refine ⟨t, ?_, fun _ h => h⟩
      simp only [List.mem_append, List.mem_cons] at ht ⊢
      rcases ht with (h1 | h2) | (rfl | h3)
      · exact Or.inr (Or.inl (Or.inl h1))
      · exact Or.inr (Or.inl (Or.inr h2))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h3)
    let w1 : ResInftyStep V := .weaken (Γ_pos ++ done ++ d :: rest)
      (d :: (Γ_pos ++ done ++ rest)) hsub1
    have hs1 := isResInftySeq_append_step hseq w1 trivial (fun p hp => by
      simp only [w1, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp; exact hhas)
    have hrest_tm : ∀ t ∈ Γ_pos ++ done ++ rest, t.length ≤ bTm := by
      intro t ht
      simp only [List.mem_append] at ht
      rcases ht with (h1 | h2) | h3
      · exact hpos_tm t h1
      · exact hdone_tm t h2
      · have := htodo_tm t (List.mem_cons_of_mem _ h3); omega
    have hb1 := resInftyTraceBounded_append_step hbd (s := w1)
      (by simp only [w1, ResInftyStep.concl_def, List.length_cons,
        List.length_append] at hlen ⊢; omega)
      (fun t ht => by
        simp only [w1, ResInftyStep.concl_def, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · have := htodo_tm t List.mem_cons_self; omega
        · exact hrest_tm t ht')
    obtain ⟨ext2, hs2, hhas2, hl2, hb2⟩ := resInfty_conj_lits_to_term hbCl hbTm ls_m d
      (Γ_pos ++ done ++ rest)
      (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
      hrest_tm (htodo_tm d List.mem_cons_self)
      (fun l hl => List.mem_append_left _ (List.mem_append_left _ (hpos l hl)))
      hs1 (hasInftyClause_append_last cur w1) hb1
    let d' : DNFTerm V := ls_m.map Std.Sat.Literal.negate ++ d
    have hsub2 : ∀ t ∈ d' :: (Γ_pos ++ done ++ rest),
        ∃ t' ∈ Γ_pos ++ (done ++ [d']) ++ rest, ∀ k ∈ t', k ∈ t := by
      intro t ht
      refine ⟨t, ?_, fun _ h => h⟩
      simp only [List.mem_cons, List.mem_append] at ht ⊢
      rcases ht with rfl | ((h1 | h2) | h3)
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inr h3
    let w2 : ResInftyStep V := .weaken (d' :: (Γ_pos ++ done ++ rest))
      (Γ_pos ++ (done ++ [d']) ++ rest) hsub2
    have hs3 := isResInftySeq_append_step hs2 w2 trivial (fun p hp => by
      simp only [w2, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp; exact hhas2)
    have hd'_len : d'.length ≤ bTm := by
      simp only [d', List.length_append, List.length_map]
      exact htodo_tm d List.mem_cons_self
    have hdone'_tm : ∀ t ∈ done ++ [d'], t.length ≤ bTm := by
      intro t ht
      rcases List.mem_append.1 ht with h1 | h2
      · exact hdone_tm t h1
      · rw [List.mem_singleton] at h2; subst h2; exact hd'_len
    have hb3 := resInftyTraceBounded_append_step hb2 (s := w2)
      (by simp only [w2, ResInftyStep.concl_def, List.length_append, List.length_cons,
            List.length_nil] at hlen ⊢; omega)
      (fun t ht => by
        simp only [w2, ResInftyStep.concl_def, List.mem_append] at ht
        rcases ht with (h1 | h2) | h3
        · exact hpos_tm t h1
        · exact hdone'_tm t (List.mem_append.2 h2)
        · have := htodo_tm t (List.mem_cons_of_mem _ h3); omega)
    obtain ⟨ext4, hs4, hhas4, hl4, hb4⟩ := ih (done ++ [d'])
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      hdone'_tm (fun t ht => htodo_tm t (List.mem_cons_of_mem _ ht))
      hs3 (hasInftyClause_append_last _ w2) hb3
    refine ⟨([w1] ++ ext2 ++ [w2]) ++ ext4, by simpa [List.append_assoc] using hs4, ?_, ?_,
      by simpa [List.append_assoc] using hb4⟩
    · have hEq :
          Γ_pos ++ (done ++ [d']) ++ rest.map (fun x => ls_m.map Std.Sat.Literal.negate ++ x) =
          Γ_pos ++ done ++ (d :: rest).map (fun x => ls_m.map Std.Sat.Literal.negate ++ x) := by
        simp [d', List.append_assoc]
      rw [hEq] at hhas4
      simpa [List.append_assoc] using hhas4
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.succ_mul] at hl4 ⊢
      omega

/-- Eliminate a list of monomials `vs` from `(vs.map neg) ++ target` by repeated `weaken` + `cut`,
assuming each `v ∈ vs` has a clause `prem v` whose positive part is `v.support.toList.map [·]`
and whose remaining terms are contained in `target`. -/
private theorem resInfty_cut_monoms {V : Type*} {φ : CNF V} {bCl bTm : ℕ}
    (vs : List (Literal V →₀ ℕ)) (target : InftyClause V)
    (prem : (Literal V →₀ ℕ) → InftyClause V)
    (htarget_tm : ∀ t ∈ target, t.length ≤ bTm)
    (hvs_len : ∀ v ∈ vs, v.support.card ≤ bTm ∧
      v.support.card + vs.length + target.length ≤ bCl)
    (hprem_sub : ∀ v ∈ vs, ∀ t ∈ prem v,
      (∃ l ∈ v.support, t = [l]) ∨ t ∈ target)
    {cur : List (ResInftyStep V)} (hseq : IsResInftySeq φ cur)
    (hhas_main : HasInftyClause cur
      ((vs.map fun v => v.support.toList.map Std.Sat.Literal.negate) ++ target))
    (hhas_prem : ∀ v ∈ vs, HasInftyClause cur (prem v))
    (hbd : ResInftyTraceBounded bCl bTm cur) :
    ∃ ext : List (ResInftyStep V),
      IsResInftySeq φ (cur ++ ext) ∧
      HasInftyClause (cur ++ ext) target ∧
      ext.length ≤ 2 * vs.length ∧
      ResInftyTraceBounded bCl bTm (cur ++ ext) := by
  induction vs generalizing cur with
  | nil =>
    exact ⟨[], by simpa using hseq, by simpa using hhas_main, by simp, by simpa using hbd⟩
  | cons v rest ih =>
    let tv : DNFTerm V := v.support.toList.map Std.Sat.Literal.negate
    let Γ : InftyClause V :=
      (rest.map fun u => u.support.toList.map Std.Sat.Literal.negate) ++ target
    have hmain_eq :
        ((v :: rest).map fun u => u.support.toList.map Std.Sat.Literal.negate) ++ target =
        tv :: Γ := rfl
    rw [hmain_eq] at hhas_main
    have hv_bd := hvs_len v List.mem_cons_self
    have hneg_eq : (tv.map fun l => [l.negate]) = v.support.toList.map fun l => [l] := by
      simp [tv, List.map_map, Function.comp_def]
    have hw_sub : ∀ t ∈ prem v, ∃ t' ∈ (tv.map fun l => [l.negate]) ++ Γ, ∀ k ∈ t', k ∈ t := by
      intro t ht
      refine ⟨t, ?_, fun _ h => h⟩
      rcases hprem_sub v List.mem_cons_self t ht with ⟨l, hl, rfl⟩ | ht_t
      · rw [hneg_eq]
        exact List.mem_append_left _ (List.mem_map.2 ⟨l, Finset.mem_toList.2 hl, rfl⟩)
      · exact List.mem_append_right _ (List.mem_append_right _ ht_t)
    let w1 : ResInftyStep V := .weaken (prem v) ((tv.map fun l => [l.negate]) ++ Γ) hw_sub
    have hs1 := isResInftySeq_append_step hseq w1 trivial (fun p hp => by
      simp only [w1, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
      exact hhas_prem v List.mem_cons_self)
    have hΓ_tm : ∀ t ∈ Γ, t.length ≤ bTm := by
      intro t ht
      rcases List.mem_append.1 ht with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨u, hu, rfl⟩ := h1
        simp only [List.length_map, Finset.length_toList]
        exact (hvs_len u (List.mem_cons_of_mem _ hu)).1
      · exact htarget_tm t h2
    have hb1 := resInftyTraceBounded_append_step hbd (s := w1)
      (by
        simp only [w1, ResInftyStep.concl_def, hneg_eq, Γ, List.length_append, List.length_map,
          Finset.length_toList]
        simp only [List.length_cons] at hv_bd; omega)
      (fun t ht => by
        simp only [w1, ResInftyStep.concl_def, hneg_eq, List.mem_append] at ht
        rcases ht with h1 | h2
        · rw [List.mem_map] at h1
          obtain ⟨l, hl, rfl⟩ := h1
          have hpos : 1 ≤ v.support.card := Finset.card_pos.2 ⟨l, Finset.mem_toList.1 hl⟩
          simp only [List.length_singleton]; omega
        · exact hΓ_tm t h2)
    let c1 : ResInftyStep V := .cut tv Γ
    have hs2 := isResInftySeq_append_step hs1 c1 trivial (fun p hp => by
      simp only [c1, ResInftyStep.prems_def, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hasInftyClause_mono hhas_main
      · exact hasInftyClause_append_last cur w1)
    have hb2 := resInftyTraceBounded_append_step hb1 (s := c1)
      (by
        simp only [c1, ResInftyStep.concl_def, Γ, List.length_append, List.length_map]
        simp only [List.length_cons] at hv_bd; omega)
      hΓ_tm
    obtain ⟨ext_r, hs_r, hhas_r, hl_r, hb_r⟩ := ih
      (fun u hu => by
        have hu_bd := hvs_len u (List.mem_cons_of_mem _ hu)
        simp only [List.length_cons] at hu_bd
        exact ⟨hu_bd.1, by omega⟩)
      (fun u hu => hprem_sub u (List.mem_cons_of_mem _ hu))
      hs2 (hasInftyClause_append_last (cur ++ [w1]) c1)
      (fun u hu => hasInftyClause_mono
        (hasInftyClause_mono (hhas_prem u (List.mem_cons_of_mem _ hu))))
      hb2
    refine ⟨[w1, c1] ++ ext_r, by simpa [List.append_assoc] using hs_r,
      by simpa [List.append_assoc] using hhas_r, ?_, by simpa [List.append_assoc] using hb_r⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl_r ⊢; omega

/-- Helper: build a target clause `P w` for every `w ∈ ws` given a per-`w` step builder. -/
private theorem resInfty_forall_monoms {V : Type*} {φ : CNF V} {bCl bTm stepBd : ℕ}
    (ws : List (Literal V →₀ ℕ)) (P : (Literal V →₀ ℕ) → InftyClause V)
    (hstep : ∀ w ∈ ws, ∀ {cur : List (ResInftyStep V)},
      IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
      ∃ ext : List (ResInftyStep V),
        IsResInftySeq φ (cur ++ ext) ∧
        HasInftyClause (cur ++ ext) (P w) ∧
        ext.length ≤ stepBd ∧
        ResInftyTraceBounded bCl bTm (cur ++ ext))
    {cur : List (ResInftyStep V)} (hseq : IsResInftySeq φ cur)
    (hbd : ResInftyTraceBounded bCl bTm cur) :
    ∃ ext : List (ResInftyStep V),
      IsResInftySeq φ (cur ++ ext) ∧
      (∀ w ∈ ws, HasInftyClause (cur ++ ext) (P w)) ∧
      ext.length ≤ ws.length * stepBd ∧
      ResInftyTraceBounded bCl bTm (cur ++ ext) := by
  induction ws generalizing cur with
  | nil =>
    exact ⟨[], by simpa using hseq, fun _ h => by simp at h, by simp, by simpa using hbd⟩
  | cons w rest ih =>
    obtain ⟨ext1, hs1, hhas1, hl1, hb1⟩ := hstep w List.mem_cons_self hseq hbd
    obtain ⟨ext2, hs2, hhas2, hl2, hb2⟩ :=
      ih (fun u hu => hstep u (List.mem_cons_of_mem _ hu)) hs1 hb1
    refine ⟨ext1 ++ ext2, by simpa [List.append_assoc] using hs2, fun u hu => ?_, ?_,
      by simpa [List.append_assoc] using hb2⟩
    · rcases List.mem_cons.1 hu with rfl | hu'
      · simpa [List.append_assoc] using hasInftyClause_mono_append hhas1 ext2
      · simpa [List.append_assoc] using hhas2 u hu'
    · simp only [List.length_append, List.length_cons, Nat.succ_mul] at hl2 ⊢; omega

/-- Helper for `clauseToD c` support: every literal `l ∈ c` gives a monomial `single l.negate 1`
in `(clauseToD c).1.support` with coefficient `1`. -/
private theorem clauseToD_coeff_le_one {V : Type*} (c : Clause V) {l : Literal V} (hl : l ∈ c) :
    Finsupp.single l.negate 1 ∈ (clauseToD c).1.support ∧
    (clauseToD c).1.coeff (Finsupp.single l.negate 1) ≤ (1 : TropPoly (Literal V)).coeff 0 := by
  classical
  have hmem : ∀ (cs : Clause V), l ∈ cs →
      ((cs.map fun k => (X k.negate : TropPoly (Literal V))).sum).coeff
        (Finsupp.single l.negate 1) = 1 := by
    intro cs
    induction cs with
    | nil => intro h; simp at h
    | cons k rs ih =>
      intro hmem
      simp only [List.map_cons, List.sum_cons, trop_coeff_add]
      change min ((X k.negate : TropPoly (Literal V)).coeff (Finsupp.single l.negate 1)) _ = 1
      have hX_le : ∀ m : Literal V →₀ ℕ,
          (1 : TropVal) ≤ (X k.negate : TropPoly (Literal V)).coeff m := by
        intro m
        rw [MvPolynomial.coeff_X]
        split_ifs
        · exact le_rfl
        · exact MinTropical.le_zero 1
      have hsum_le : ∀ (ds : Clause V) (m : Literal V →₀ ℕ),
          (1 : TropVal) ≤ ((ds.map fun j => (X j.negate : TropPoly (Literal V))).sum).coeff m := by
        intro ds m
        induction ds with
        | nil => simp [MinTropical.le_zero]
        | cons j js ihj =>
          simp only [List.map_cons, List.sum_cons, trop_coeff_add]
          change 1 ≤ min _ _
          refine le_min ?_ ihj
          rw [MvPolynomial.coeff_X]
          split_ifs
          · exact le_rfl
          · exact MinTropical.le_zero 1
      rcases List.mem_cons.1 hmem with rfl | hmem'
      · have h1 : (X l.negate : TropPoly (Literal V)).coeff (Finsupp.single l.negate 1) = 1 := by
          rw [MvPolynomial.coeff_X]; simp
        rw [h1]
        exact min_eq_left (hsum_le rs _)
      · rw [ih hmem']
        exact min_eq_right (hX_le _)
  have hc1 := hmem c hl
  have h10 : (1 : TropPoly (Literal V)).coeff 0 = 1 := by simp
  refine ⟨MvPolynomial.mem_support_iff.2 (by rw [clauseToD_def, hc1]; exact one_ne_zero), ?_⟩
  rw [clauseToD_def, hc1, h10]

private theorem tropVal_mul_le_mul_left (r : ℚ) {a b : TropVal} (hab : a ≤ b) :
    ofRat r * a ≤ ofRat r * b := by
  have h : MinTropical.untrop a ≤ MinTropical.untrop b := hab
  change (r : WithTop ℚ) + MinTropical.untrop a ≤ (r : WithTop ℚ) + MinTropical.untrop b
  exact add_le_add le_rfl h

private theorem tropVal_mul_ne_zero (r : ℚ) {a : TropVal} (ha : a ≠ 0) :
    ofRat r * a ≠ 0 := by
  cases ha' : MinTropical.untrop a with
  | top =>
    exact absurd (by rw [← MinTropical.trop_untrop a, ha']; rfl) ha
  | coe q =>
    intro h
    have h' : ((r + q : ℚ) : WithTop ℚ) = ⊤ := by
      have hu := congrArg MinTropical.untrop h
      simp only [ofRat_def, MinTropical.untrop_mul, MinTropical.untrop_trop, ha'] at hu
      exact hu
    exact WithTop.coe_ne_top h'

private theorem le_perStep_of_le_two_mul {bT bS n : ℕ} (h : n ≤ bT * 2) :
    n ≤ bT * (bT * (3 * bS + 2) + 2 * bT + 4) + 4 :=
  h.trans ((Nat.mul_le_mul_left bT (by omega)).trans (Nat.le_add_right _ _))

/-- Main induction simulating an `MP-PCR` (`useRes = false`) derivation from
`bool0InftyAxioms V ∪ cnfToD φ` in `Res(∞)`. -/
private theorem isMPPCProof_0Infty_to_resInfty {V : Type*} {φ : CNF V}
    {ls : List (TropIneq (Literal V))}
    (hprf : IsMPPCProof false (bool0InftyAxioms V ∪ cnfToD φ) ls)
    {bT bS bCl bTm : ℕ}
    (hbCl : 2 * (bS + bT) + 4 ≤ bCl) (hbPhi : cnfMaxClauseLen φ ≤ bCl)
    (hbTm : 2 * bS + 2 ≤ bTm)
    (hT : ∀ I ∈ ls, I.1.support.card ≤ bT ∧ I.2.support.card ≤ bT)
    (hS : ∀ I ∈ ls,
      (∀ m ∈ I.1.support, m.support.card ≤ bS) ∧
      (∀ m ∈ I.2.support, m.support.card ≤ bS)) :
    ∃ steps : List (ResInftyStep V),
      IsResInftySeq φ steps ∧
      (∀ I ∈ ls, ∀ w ∈ I.2.support, HasInftyClause steps (tropInftyClause I.1 I.2 w)) ∧
      steps.length ≤ ls.length * (bT * (bT * (3 * bS + 2) + 2 * bT + 4) + 4) ∧
      ResInftyTraceBounded bCl bTm steps := by
  classical
  let perStep : ℕ := bT * (bT * (3 * bS + 2) + 2 * bT + 4) + 4
  induction hprf with
  | nil =>
    exact ⟨[], fun _ hi => by simp at hi, fun _ h => by simp at h, by simp,
      fun _ h => by simp at h⟩
  | @ax ls' I hprf' hax ih =>
    obtain ⟨steps, hseq, hhas, hlen, hbd⟩ := ih
      (fun J hJ => hT J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hS J (List.mem_cons_of_mem _ hJ))
    have hIT := hT I List.mem_cons_self
    have hIS := hS I List.mem_cons_self
    have hgen : ∃ ext : List (ResInftyStep V),
        IsResInftySeq φ (steps ++ ext) ∧
        (∀ w ∈ I.2.support, HasInftyClause (steps ++ ext) (tropInftyClause I.1 I.2 w)) ∧
        ext.length ≤ perStep ∧
        ResInftyTraceBounded bCl bTm (steps ++ ext) := by
      rcases hax with hbool | hcnf
      · rcases hbool with ⟨v, rfl | rfl | rfl | rfl⟩
        · exact ⟨[], by simpa using hseq, fun w hw => by simp at hw, by simp,
            by simpa using hbd⟩
        · have hstep : ∀ w ∈ ((X (v, true) : TropPoly (Literal V)) * X (v, false)).support.toList,
              ∀ {cur : List (ResInftyStep V)},
                IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
                ∃ ext : List (ResInftyStep V),
                  IsResInftySeq φ (cur ++ ext) ∧
                  HasInftyClause (cur ++ ext)
                    (tropInftyClause 0 (X (v, true) * X (v, false)) w) ∧
                  ext.length ≤ 2 ∧ ResInftyTraceBounded bCl bTm (cur ++ ext) := by
            intro w hw cur hsc hbc
            have hw_mem : w ∈ ((X (v, true) : TropPoly (Literal V)) * X (v, false)).support :=
              Finset.mem_toList.1 hw
            have hmul : (X (v, true) : TropPoly (Literal V)) * X (v, false) =
                monomial (Finsupp.single (v, true) 1 + Finsupp.single (v, false) 1) 1 := by
              simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
            rw [hmul] at hw_mem
            have hw_eq : w = Finsupp.single (v, true) 1 + Finsupp.single (v, false) 1 :=
              Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hw_mem)
            have ht_mem : (v, true) ∈ w.support := by rw [hw_eq, Finsupp.mem_support_iff]; simp
            have hf_mem : (v, false) ∈ w.support := by rw [hw_eq, Finsupp.mem_support_iff]; simp
            let s1 : ResInftyStep V := .taut (v, true)
            have hs1 := isResInftySeq_append_step hsc s1 trivial
              (fun _ h => by simp [s1, ResInftyStep.prems_def] at h)
            have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
              (by simp [s1, ResInftyStep.concl_def]; omega)
              (fun t ht => by
                simp only [s1, ResInftyStep.concl_def, List.mem_cons, List.not_mem_nil,
                  or_false] at ht
                rcases ht with rfl | rfl <;> simp <;> omega)
            let cl := tropInftyClause 0 ((X (v, true) : TropPoly (Literal V)) * X (v, false)) w
            have hsub : ∀ t ∈ s1.concl, ∃ t' ∈ cl, ∀ k ∈ t', k ∈ t := by
              intro t ht
              simp only [s1, ResInftyStep.concl_def, List.mem_cons, List.not_mem_nil,
                or_false] at ht
              rcases ht with rfl | rfl
              · exact ⟨[(v, true)], mem_tropInftyClause_pos ht_mem, fun _ h => h⟩
              · exact ⟨[(v, false)], by
                  simpa [Std.Sat.Literal.negate] using mem_tropInftyClause_pos (p := 0)
                    (q := (X (v, true) : TropPoly (Literal V)) * X (v, false)) hf_mem,
                  fun _ h => h⟩
            let s2 : ResInftyStep V := .weaken s1.concl cl hsub
            have hs2 := isResInftySeq_append_step hs1 s2 trivial (fun p hp => by
              simp only [s2, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
              exact hasInftyClause_append_last cur s1)
            have hcl_bd := tropInftyClause_bounds
              (q := (X (v, true) : TropPoly (Literal V)) * X (v, false)) (bT := bT) (bS := bS)
              hIT.1 hIS.1 (hIS.2 w (Finset.mem_toList.1 hw))
            dsimp only at hcl_bd
            have hb2 := resInftyTraceBounded_append_step hb1 (s := s2)
              (by simp only [s2, ResInftyStep.concl_def, cl]; omega)
              (fun t ht => (hcl_bd.2 t ht).trans (by omega))
            exact ⟨[s1, s2], by simpa [List.append_assoc] using hs2,
              by simpa [List.append_assoc, s2, ResInftyStep.concl_def] using
                hasInftyClause_append_last (cur ++ [s1]) s2,
              by simp, by simpa [List.append_assoc] using hb2⟩
          obtain ⟨ext, hs, hh, hl, hb⟩ := resInfty_forall_monoms
            ((X (v, true) : TropPoly (Literal V)) * X (v, false)).support.toList
            (tropInftyClause 0 (X (v, true) * X (v, false))) hstep hseq hbd
          have hlen_le : ext.length ≤ perStep := by
            rw [Finset.length_toList] at hl
            exact le_perStep_of_le_two_mul (hl.trans (Nat.mul_le_mul_right 2 hIT.2))
          exact ⟨ext, hs, fun w hw => hh w (Finset.mem_toList.2 hw), hlen_le, hb⟩
        · have hstep : ∀ w ∈ (1 : TropPoly (Literal V)).support.toList,
              ∀ {cur : List (ResInftyStep V)},
                IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
                ∃ ext : List (ResInftyStep V),
                  IsResInftySeq φ (cur ++ ext) ∧
                  HasInftyClause (cur ++ ext)
                    (tropInftyClause (X (v, true) + X (v, false)) 1 w) ∧
                  ext.length ≤ 2 ∧ ResInftyTraceBounded bCl bTm (cur ++ ext) := by
            intro w hw cur hsc hbc
            have hw0 : w = 0 := by
              have h := Finset.mem_toList.1 hw
              rw [MvPolynomial.support_one] at h; exact Finset.mem_singleton.1 h
            subst hw0
            have ht_in : Finsupp.single (v, true) 1 ∈
                ((X (v, true) : TropPoly (Literal V)) + X (v, false)).support ∧
                ((X (v, true) : TropPoly (Literal V)) + X (v, false)).coeff
                  (Finsupp.single (v, true) 1) ≤ (1 : TropPoly (Literal V)).coeff 0 := by
              have hne : (Finsupp.single (v, true) 1 : Literal V →₀ ℕ) ≠
                  Finsupp.single (v, false) 1 := by
                intro h; have := congrArg (fun f => f (v, true)) h; simp at this
              have hc : ((X (v, true) : TropPoly (Literal V)) + X (v, false)).coeff
                  (Finsupp.single (v, true) 1) = 1 := by
                rw [trop_coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
                simp [hne.symm]
              refine ⟨MvPolynomial.mem_support_iff.2 (by rw [hc]; exact one_ne_zero), ?_⟩
              rw [hc, MvPolynomial.coeff_one]; simp
            have hf_in : Finsupp.single (v, false) 1 ∈
                ((X (v, true) : TropPoly (Literal V)) + X (v, false)).support ∧
                ((X (v, true) : TropPoly (Literal V)) + X (v, false)).coeff
                  (Finsupp.single (v, false) 1) ≤ (1 : TropPoly (Literal V)).coeff 0 := by
              have hne : (Finsupp.single (v, false) 1 : Literal V →₀ ℕ) ≠
                  Finsupp.single (v, true) 1 := by
                intro h; have := congrArg (fun f => f (v, false)) h; simp at this
              have hc : ((X (v, true) : TropPoly (Literal V)) + X (v, false)).coeff
                  (Finsupp.single (v, false) 1) = 1 := by
                rw [trop_coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
                simp [hne.symm]
              refine ⟨MvPolynomial.mem_support_iff.2 (by rw [hc]; exact one_ne_zero), ?_⟩
              rw [hc, MvPolynomial.coeff_one]; simp
            let s1 : ResInftyStep V := .taut (v, true)
            have hs1 := isResInftySeq_append_step hsc s1 trivial
              (fun _ h => by simp [s1, ResInftyStep.prems_def] at h)
            have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
              (by simp [s1, ResInftyStep.concl_def]; omega)
              (fun t ht => by
                simp only [s1, ResInftyStep.concl_def, List.mem_cons, List.not_mem_nil,
                  or_false] at ht
                rcases ht with rfl | rfl <;> simp <;> omega)
            let cl := tropInftyClause ((X (v, true) : TropPoly (Literal V)) + X (v, false)) 1 0
            have hsub : ∀ t ∈ s1.concl, ∃ t' ∈ cl, ∀ k ∈ t', k ∈ t := by
              intro t ht
              simp only [s1, ResInftyStep.concl_def, List.mem_cons, List.not_mem_nil,
                or_false] at ht
              rcases ht with rfl | rfl
              · have hm := mem_tropInftyClause_neg hf_in.1 hf_in.2
                have hsup : (Finsupp.single (v, false) 1 : Literal V →₀ ℕ).support.toList =
                    [(v, false)] := by simp
                rw [hsup] at hm
                exact ⟨[(v, true)], by simpa [Std.Sat.Literal.negate] using hm, fun _ h => h⟩
              · have hm := mem_tropInftyClause_neg ht_in.1 ht_in.2
                have hsup : (Finsupp.single (v, true) 1 : Literal V →₀ ℕ).support.toList =
                    [(v, true)] := by simp
                rw [hsup] at hm
                exact ⟨[(v, false)], by simpa [Std.Sat.Literal.negate] using hm, fun _ h => h⟩
            let s2 : ResInftyStep V := .weaken s1.concl cl hsub
            have hs2 := isResInftySeq_append_step hs1 s2 trivial (fun p hp => by
              simp only [s2, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
              exact hasInftyClause_append_last cur s1)
            have hcl_bd := tropInftyClause_bounds (q := 1) (bT := bT) (bS := bS) hIT.1 hIS.1
              (hIS.2 0 (Finset.mem_toList.1 hw))
            dsimp only at hcl_bd
            have hb2 := resInftyTraceBounded_append_step hb1 (s := s2)
              (by simp only [s2, ResInftyStep.concl_def, cl]; omega)
              (fun t ht => (hcl_bd.2 t ht).trans (by omega))
            exact ⟨[s1, s2], by simpa [List.append_assoc] using hs2,
              by simpa [List.append_assoc, s2, ResInftyStep.concl_def] using
                hasInftyClause_append_last (cur ++ [s1]) s2,
              by simp, by simpa [List.append_assoc] using hb2⟩
          obtain ⟨ext, hs, hh, hl, hb⟩ := resInfty_forall_monoms
            (1 : TropPoly (Literal V)).support.toList
            (tropInftyClause (X (v, true) + X (v, false)) 1) hstep hseq hbd
          have hlen_le : ext.length ≤ perStep := by
            rw [Finset.length_toList] at hl
            exact le_perStep_of_le_two_mul (hl.trans (Nat.mul_le_mul_right 2 hIT.2))
          exact ⟨ext, hs, fun w hw => hh w (Finset.mem_toList.2 hw), hlen_le, hb⟩
        · have hstep : ∀ w ∈ ((X (v, true) : TropPoly (Literal V)) + X (v, false)).support.toList,
              ∀ {cur : List (ResInftyStep V)},
                IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
                ∃ ext : List (ResInftyStep V),
                  IsResInftySeq φ (cur ++ ext) ∧
                  HasInftyClause (cur ++ ext)
                    (tropInftyClause 1 (X (v, true) + X (v, false)) w) ∧
                  ext.length ≤ 2 ∧ ResInftyTraceBounded bCl bTm (cur ++ ext) := by
            intro w hw cur hsc hbc
            have h0_sup : (0 : Literal V →₀ ℕ) ∈ (1 : TropPoly (Literal V)).support := by
              rw [MvPolynomial.support_one]; exact Finset.mem_singleton_self 0
            have h0_le : (1 : TropPoly (Literal V)).coeff 0 ≤
                ((X (v, true) : TropPoly (Literal V)) + X (v, false)).coeff w := by
              rw [MvPolynomial.coeff_one]; simp only [↓reduceIte]
              rw [trop_coeff_add]
              change 1 ≤ min _ _
              refine le_min ?_ ?_
              · rw [MvPolynomial.coeff_X]; split_ifs <;> [exact le_rfl; exact MinTropical.le_zero 1]
              · rw [MvPolynomial.coeff_X]; split_ifs <;> [exact le_rfl; exact MinTropical.le_zero 1]
            let s1 : ResInftyStep V := .emptyTerm
            have hs1 := isResInftySeq_append_step hsc s1 trivial
              (fun _ h => by simp [s1, ResInftyStep.prems_def] at h)
            have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
              (by simp [s1, ResInftyStep.concl_def]; omega)
              (fun t ht => by
                simp only [s1, ResInftyStep.concl_def, List.mem_singleton] at ht; subst ht; simp)
            let cl := tropInftyClause 1 ((X (v, true) : TropPoly (Literal V)) + X (v, false)) w
            have hmem_empty : ([] : DNFTerm V) ∈ cl := by
              have hm := mem_tropInftyClause_neg h0_sup h0_le
              simpa using hm
            have hsub : ∀ t ∈ s1.concl, ∃ t' ∈ cl, ∀ k ∈ t', k ∈ t := by
              intro t ht
              simp only [s1, ResInftyStep.concl_def, List.mem_singleton] at ht; subst ht
              exact ⟨[], hmem_empty, fun _ h => h⟩
            let s2 : ResInftyStep V := .weaken s1.concl cl hsub
            have hs2 := isResInftySeq_append_step hs1 s2 trivial (fun p hp => by
              simp only [s2, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
              exact hasInftyClause_append_last cur s1)
            have hcl_bd := tropInftyClause_bounds
              (q := (X (v, true) : TropPoly (Literal V)) + X (v, false)) (bT := bT) (bS := bS)
              hIT.1 hIS.1 (hIS.2 w (Finset.mem_toList.1 hw))
            dsimp only at hcl_bd
            have hb2 := resInftyTraceBounded_append_step hb1 (s := s2)
              (by simp only [s2, ResInftyStep.concl_def, cl]; omega)
              (fun t ht => (hcl_bd.2 t ht).trans (by omega))
            exact ⟨[s1, s2], by simpa [List.append_assoc] using hs2,
              by simpa [List.append_assoc, s2, ResInftyStep.concl_def] using
                hasInftyClause_append_last (cur ++ [s1]) s2,
              by simp, by simpa [List.append_assoc] using hb2⟩
          obtain ⟨ext, hs, hh, hl, hb⟩ := resInfty_forall_monoms
            ((X (v, true) : TropPoly (Literal V)) + X (v, false)).support.toList
            (tropInftyClause 1 (X (v, true) + X (v, false))) hstep hseq hbd
          have hlen_le : ext.length ≤ perStep := by
            rw [Finset.length_toList] at hl
            exact le_perStep_of_le_two_mul (hl.trans (Nat.mul_le_mul_right 2 hIT.2))
          exact ⟨ext, hs, fun w hw => hh w (Finset.mem_toList.2 hw), hlen_le, hb⟩
      · -- CNF clause `c ∈ φ`: `I = clauseToD c`
        obtain ⟨c, hc_mem, rfl⟩ := hcnf
        have hstep : ∀ w ∈ (clauseToD c).2.support.toList,
            ∀ {cur : List (ResInftyStep V)},
              IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
              ∃ ext : List (ResInftyStep V),
                IsResInftySeq φ (cur ++ ext) ∧
                HasInftyClause (cur ++ ext)
                  (tropInftyClause (clauseToD c).1 (clauseToD c).2 w) ∧
                ext.length ≤ 2 ∧ ResInftyTraceBounded bCl bTm (cur ++ ext) := by
          intro w hw cur hsc hbc
          have hw0 : w = 0 := by
            have h := Finset.mem_toList.1 hw
            simp only [clauseToD_def, MvPolynomial.support_one, Finset.mem_singleton] at h
            exact h
          subst hw0
          let s1 : ResInftyStep V := .init c
          have hs1 := isResInftySeq_append_step hsc s1 hc_mem
            (fun _ h => by simp [s1, ResInftyStep.prems_def] at h)
          have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
            (by
              simp only [s1, ResInftyStep.concl_def, List.length_map]
              exact (le_cnfMaxClauseLen hc_mem).trans hbPhi)
            (fun t ht => by
              simp only [s1, ResInftyStep.concl_def, List.mem_map] at ht
              obtain ⟨l, _, rfl⟩ := ht; simp; omega)
          let cl := tropInftyClause (clauseToD c).1 (clauseToD c).2 0
          have hsub : ∀ t ∈ s1.concl, ∃ t' ∈ cl, ∀ k ∈ t', k ∈ t := by
            intro t ht
            simp only [s1, ResInftyStep.concl_def, List.mem_map] at ht
            obtain ⟨l, hl, rfl⟩ := ht
            obtain ⟨hsup, hle⟩ := clauseToD_coeff_le_one c hl
            have hm := mem_tropInftyClause_neg (q := (clauseToD c).2) hsup hle
            have htoList : (Finsupp.single l.negate 1 : Literal V →₀ ℕ).support.toList =
                [l.negate] := by simp
            rw [htoList] at hm
            exact ⟨[l], by simpa using hm, fun _ h => h⟩
          let s2 : ResInftyStep V := .weaken s1.concl cl hsub
          have hs2 := isResInftySeq_append_step hs1 s2 trivial (fun p hp => by
            simp only [s2, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
            exact hasInftyClause_append_last cur s1)
          have hcl_bd := tropInftyClause_bounds (q := (clauseToD c).2) (bT := bT) (bS := bS)
            hIT.1 hIS.1 (hIS.2 0 (Finset.mem_toList.1 hw))
          have hb2 := resInftyTraceBounded_append_step hb1 (s := s2)
            (by simp only [s2, ResInftyStep.concl_def, cl]; omega)
            (fun t ht => (hcl_bd.2 t ht).trans (by omega))
          exact ⟨[s1, s2], by simpa [List.append_assoc] using hs2,
            by simpa [List.append_assoc, s2, ResInftyStep.concl_def] using
              hasInftyClause_append_last (cur ++ [s1]) s2,
            by simp, by simpa [List.append_assoc] using hb2⟩
        obtain ⟨ext, hs, hh, hl, hb⟩ := resInfty_forall_monoms
          (clauseToD c).2.support.toList (tropInftyClause (clauseToD c).1 (clauseToD c).2)
          hstep hseq hbd
        have hlen_le : ext.length ≤ perStep := by
          rw [Finset.length_toList] at hl
          exact le_perStep_of_le_two_mul (hl.trans (Nat.mul_le_mul_right 2 hIT.2))
        exact ⟨ext, hs, fun w hw => hh w (Finset.mem_toList.2 hw), hlen_le, hb⟩
    obtain ⟨ext, hs, hh, hl, hb⟩ := hgen
    refine ⟨steps ++ ext, hs, fun J hJ w hw => ?_, ?_, hb⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hh w hw
      · exact hasInftyClause_mono_append (hhas J hJ' w hw) ext
    · simp only [List.length_append, List.length_cons]; rw [Nat.succ_mul]; omega
  | @zero_le_zero ls' hprf' ih =>
    obtain ⟨steps, hseq, hhas, hlen, hbd⟩ := ih
      (fun J hJ => hT J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hS J (List.mem_cons_of_mem _ hJ))
    have hIT := hT (1, 1) List.mem_cons_self
    have hIS := hS (1, 1) List.mem_cons_self
    have hstep : ∀ w ∈ (1 : TropPoly (Literal V)).support.toList,
        ∀ {cur : List (ResInftyStep V)},
          IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
          ∃ ext : List (ResInftyStep V),
            IsResInftySeq φ (cur ++ ext) ∧
            HasInftyClause (cur ++ ext) (tropInftyClause 1 1 w) ∧
            ext.length ≤ 2 ∧ ResInftyTraceBounded bCl bTm (cur ++ ext) := by
      intro w hw cur hsc hbc
      have hw0 : w = 0 := by
        have h := Finset.mem_toList.1 hw
        rw [MvPolynomial.support_one] at h; exact Finset.mem_singleton.1 h
      subst hw0
      let s1 : ResInftyStep V := .emptyTerm
      have hs1 := isResInftySeq_append_step hsc s1 trivial
        (fun _ h => by simp [s1, ResInftyStep.prems_def] at h)
      have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
        (by simp [s1, ResInftyStep.concl_def]; omega)
        (fun t ht => by
          simp only [s1, ResInftyStep.concl_def, List.mem_singleton] at ht; subst ht; simp)
      let cl := tropInftyClause (1 : TropPoly (Literal V)) 1 0
      have h0_sup : (0 : Literal V →₀ ℕ) ∈ (1 : TropPoly (Literal V)).support := by
        rw [MvPolynomial.support_one]; exact Finset.mem_singleton_self 0
      have hmem_empty : ([] : DNFTerm V) ∈ cl := by
        simpa using mem_tropInftyClause_neg (p := (1 : TropPoly (Literal V))) (q := 1) h0_sup le_rfl
      let s2 : ResInftyStep V := .weaken s1.concl cl (fun t ht => by
        simp only [s1, ResInftyStep.concl_def, List.mem_singleton] at ht; subst ht
        exact ⟨[], hmem_empty, fun _ h => h⟩)
      have hs2 := isResInftySeq_append_step hs1 s2 trivial (fun p hp => by
        simp only [s2, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
        exact hasInftyClause_append_last cur s1)
      have hcl_bd := tropInftyClause_bounds (q := 1) (bT := bT) (bS := bS) hIT.1 hIS.1
        (hIS.2 0 (Finset.mem_toList.1 hw))
      dsimp only at hcl_bd
      have hb2 := resInftyTraceBounded_append_step hb1 (s := s2)
        (by simp only [s2, ResInftyStep.concl_def, cl]; omega)
        (fun t ht => (hcl_bd.2 t ht).trans (by omega))
      exact ⟨[s1, s2], by simpa [List.append_assoc] using hs2,
        by simpa [List.append_assoc, s2, ResInftyStep.concl_def] using
          hasInftyClause_append_last (cur ++ [s1]) s2,
        by simp, by simpa [List.append_assoc] using hb2⟩
    obtain ⟨ext, hs, hh, hl, hb⟩ := resInfty_forall_monoms
      (1 : TropPoly (Literal V)).support.toList (tropInftyClause 1 1) hstep hseq hbd
    refine ⟨steps ++ ext, hs, fun J hJ w hw => ?_, ?_, hb⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hh w (Finset.mem_toList.2 hw)
      · exact hasInftyClause_mono_append (hhas J hJ' w hw) ext
    · rw [Finset.length_toList] at hl
      simp only [List.length_append, List.length_cons]
      rw [Nat.succ_mul]
      have : ext.length ≤ perStep :=
        le_perStep_of_le_two_mul (hl.trans (Nat.mul_le_mul_right 2 hIT.2))
      omega
  | @weak ls' hprf' p ih =>
    obtain ⟨steps, hseq, hhas, hlen, hbd⟩ := ih
      (fun J hJ => hT J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hS J (List.mem_cons_of_mem _ hJ))
    refine ⟨steps, hseq, fun J hJ w hw => ?_, ?_, hbd⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · simp at hw
      · exact hhas J hJ' w hw
    · simp only [List.length_cons]; rw [Nat.succ_mul]; omega
  | @add ls' I₁ I₂ hprf' h1 h2 ih =>
    obtain ⟨steps, hseq, hhas, hlen, hbd⟩ := ih
      (fun J hJ => hT J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hS J (List.mem_cons_of_mem _ hJ))
    have hIT := hT (I₁.1 + I₂.1, I₁.2 + I₂.2) List.mem_cons_self
    have hIS := hS (I₁.1 + I₂.1, I₁.2 + I₂.2) List.mem_cons_self
    have hstep : ∀ w ∈ (I₁.2 + I₂.2).support.toList,
        ∀ {cur : List (ResInftyStep V)},
          IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
          (∀ J ∈ ls', ∀ u ∈ J.2.support, HasInftyClause cur (tropInftyClause J.1 J.2 u)) →
          ∃ ext : List (ResInftyStep V),
            IsResInftySeq φ (cur ++ ext) ∧
            HasInftyClause (cur ++ ext) (tropInftyClause (I₁.1 + I₂.1) (I₁.2 + I₂.2) w) ∧
            ext.length ≤ 1 ∧ ResInftyTraceBounded bCl bTm (cur ++ ext) := by
      intro w hw cur hsc hbc hcur
      have hw_mem : w ∈ (I₁.2 + I₂.2).support := Finset.mem_toList.1 hw
      have hne : (I₁.2 + I₂.2).coeff w ≠ 0 := MvPolynomial.mem_support_iff.1 hw_mem
      have hcl_bd := tropInftyClause_bounds (q := I₁.2 + I₂.2) (bT := bT) (bS := bS)
        hIT.1 hIS.1 (hIS.2 w hw_mem)
      dsimp only at hcl_bd
      rcases le_total (I₁.2.coeff w) (I₂.2.coeff w) with hle | hle
      · have hcw : (I₁.2 + I₂.2).coeff w = I₁.2.coeff w := by
          rw [trop_coeff_add]; exact min_eq_left hle
        have hw1 : w ∈ I₁.2.support := MvPolynomial.mem_support_iff.2 (by rwa [← hcw])
        have hsub : ∀ t ∈ tropInftyClause I₁.1 I₁.2 w,
            ∃ t' ∈ tropInftyClause (I₁.1 + I₂.1) (I₁.2 + I₂.2) w, ∀ k ∈ t', k ∈ t := by
          intro t ht
          refine ⟨t, ?_, fun _ h => h⟩
          rcases mem_tropInftyClause_iff.1 ht with ⟨l, hl, rfl⟩ | ⟨u, hu, hule, rfl⟩
          · exact mem_tropInftyClause_pos hl
          · have hu_le' : (I₁.1 + I₂.1).coeff u ≤ (I₁.2 + I₂.2).coeff w := by
              rw [hcw, trop_coeff_add]
              exact (min_le_left _ _).trans hule
            have hu_sup : u ∈ (I₁.1 + I₂.1).support := by
              rw [MvPolynomial.mem_support_iff]; intro h0
              rw [h0] at hu_le'
              exact hne (by rw [hcw]; exact le_antisymm (MinTropical.le_zero _) (by rwa [← hcw]))
            exact mem_tropInftyClause_neg hu_sup hu_le'
        let s1 : ResInftyStep V := .weaken (tropInftyClause I₁.1 I₁.2 w)
          (tropInftyClause (I₁.1 + I₂.1) (I₁.2 + I₂.2) w) hsub
        have hs1 := isResInftySeq_append_step hsc s1 trivial (fun p hp => by
          simp only [s1, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
          exact hcur I₁ h1 w hw1)
        have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
          (by simp only [s1, ResInftyStep.concl_def]; omega)
          (fun t ht => (hcl_bd.2 t ht).trans (by omega))
        exact ⟨[s1], hs1, by simpa [s1,
          ResInftyStep.concl_def] using hasInftyClause_append_last cur s1,
          by simp, hb1⟩
      · have hcw : (I₁.2 + I₂.2).coeff w = I₂.2.coeff w := by
          rw [trop_coeff_add]; exact min_eq_right hle
        have hw2 : w ∈ I₂.2.support := MvPolynomial.mem_support_iff.2 (by rwa [← hcw])
        have hsub : ∀ t ∈ tropInftyClause I₂.1 I₂.2 w,
            ∃ t' ∈ tropInftyClause (I₁.1 + I₂.1) (I₁.2 + I₂.2) w, ∀ k ∈ t', k ∈ t := by
          intro t ht
          refine ⟨t, ?_, fun _ h => h⟩
          rcases mem_tropInftyClause_iff.1 ht with ⟨l, hl, rfl⟩ | ⟨u, hu, hule, rfl⟩
          · exact mem_tropInftyClause_pos hl
          · have hu_le' : (I₁.1 + I₂.1).coeff u ≤ (I₁.2 + I₂.2).coeff w := by
              rw [hcw, trop_coeff_add]
              exact (min_le_right _ _).trans hule
            have hu_sup : u ∈ (I₁.1 + I₂.1).support := by
              rw [MvPolynomial.mem_support_iff]; intro h0
              rw [h0] at hu_le'
              exact hne (by rw [hcw]; exact le_antisymm (MinTropical.le_zero _) (by rwa [← hcw]))
            exact mem_tropInftyClause_neg hu_sup hu_le'
        let s1 : ResInftyStep V := .weaken (tropInftyClause I₂.1 I₂.2 w)
          (tropInftyClause (I₁.1 + I₂.1) (I₁.2 + I₂.2) w) hsub
        have hs1 := isResInftySeq_append_step hsc s1 trivial (fun p hp => by
          simp only [s1, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
          exact hcur I₂ h2 w hw2)
        have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
          (by simp only [s1, ResInftyStep.concl_def]; omega)
          (fun t ht => (hcl_bd.2 t ht).trans (by omega))
        exact ⟨[s1], hs1, by simpa [s1,
          ResInftyStep.concl_def] using hasInftyClause_append_last cur s1,
          by simp, hb1⟩
    -- Use `resInfty_forall_monoms` by carrying monotonicity from `steps`
    have hloop : ∀ (ws : List (Literal V →₀ ℕ)),
        (∀ w ∈ ws, w ∈ (I₁.2 + I₂.2).support) →
        ∃ ext : List (ResInftyStep V),
          IsResInftySeq φ (steps ++ ext) ∧
          (∀ w ∈ ws, HasInftyClause (steps ++ ext)
            (tropInftyClause (I₁.1 + I₂.1) (I₁.2 + I₂.2) w)) ∧
          ext.length ≤ ws.length ∧
          ResInftyTraceBounded bCl bTm (steps ++ ext) := by
      intro ws
      induction ws with
      | nil => exact fun _ => ⟨[], by simpa using hseq, fun _ h => by simp at h, by simp,
          by simpa using hbd⟩
      | cons w rest ihr =>
        intro hws
        obtain ⟨ext1, hs1, hh1, hl1, hb1⟩ := ihr (fun u hu => hws u (List.mem_cons_of_mem _ hu))
        obtain ⟨ext2, hs2, hh2, hl2, hb2⟩ :=
          hstep w (Finset.mem_toList.2 (hws w List.mem_cons_self)) hs1 hb1
            (fun J hJ u hu => hasInftyClause_mono_append (hhas J hJ u hu) ext1)
        refine ⟨ext1 ++ ext2, by simpa [List.append_assoc] using hs2, fun u hu => ?_, ?_,
          by simpa [List.append_assoc] using hb2⟩
        · rcases List.mem_cons.1 hu with rfl | hu'
          · simpa [List.append_assoc] using hh2
          · simpa [List.append_assoc] using hasInftyClause_mono_append (hh1 u hu') ext2
        · simp only [List.length_append, List.length_cons]; omega
    obtain ⟨ext, hs, hh, hl, hb⟩ :=
      hloop (I₁.2 + I₂.2).support.toList (fun _ h => Finset.mem_toList.1 h)
    refine ⟨steps ++ ext, hs, fun J hJ w hw => ?_, ?_, hb⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hh w (Finset.mem_toList.2 hw)
      · exact hasInftyClause_mono_append (hhas J hJ' w hw) ext
    · rw [Finset.length_toList] at hl
      simp only [List.length_append, List.length_cons]
      rw [Nat.succ_mul]
      have : ext.length ≤ perStep :=
        le_perStep_of_le_two_mul (hl.trans ((hIT.2).trans (by omega)))
      omega
  | @mulTerm ls' I₀ hprf' t hI₀ ih =>
    obtain ⟨steps, hseq, hhas, hlen, hbd⟩ := ih
      (fun J hJ => hT J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hS J (List.mem_cons_of_mem _ hJ))
    have hIT := hT (t.toPoly * I₀.1, t.toPoly * I₀.2) List.mem_cons_self
    have hIS := hS (t.toPoly * I₀.1, t.toPoly * I₀.2) List.mem_cons_self
    have hI0T := hT I₀ (List.mem_cons_of_mem _ hI₀)
    have hI0S := hS I₀ (List.mem_cons_of_mem _ hI₀)
    cases htc : t.coeff with
    | top =>
      have ht0 : t.toPoly = 0 := by simp [TropTerm.toPoly_def, htc]
      refine ⟨steps, hseq, fun J hJ w hw => ?_, ?_, hbd⟩
      · rcases List.mem_cons.1 hJ with rfl | hJ'
        · rw [ht0, zero_mul] at hw; simp at hw
        · exact hhas J hJ' w hw
      · simp only [List.length_cons]; rw [Nat.succ_mul]; omega
    | coe r =>
      have ht_eq : t.toPoly = monomial t.monom (ofRat r) := by
        simp [TropTerm.toPoly_def, htc, ofRat_def]
      let m₀ := t.monom
      have hstep : ∀ w' ∈ (t.toPoly * I₀.2).support,
          ∀ {cur : List (ResInftyStep V)},
            IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
            (∀ u ∈ I₀.2.support, HasInftyClause cur (tropInftyClause I₀.1 I₀.2 u)) →
            ∃ ext : List (ResInftyStep V),
              IsResInftySeq φ (cur ++ ext) ∧
              HasInftyClause (cur ++ ext)
                (tropInftyClause (t.toPoly * I₀.1) (t.toPoly * I₀.2) w') ∧
              ext.length ≤ bT * (3 * bS + 2) + 2 ∧
              ResInftyTraceBounded bCl bTm (cur ++ ext) := by
        intro w' hw' cur hsc hbc hcur
        have hw'_ne : (t.toPoly * I₀.2).coeff w' ≠ 0 := MvPolynomial.mem_support_iff.1 hw'
        rw [ht_eq, MvPolynomial.coeff_monomial_mul'] at hw'_ne
        split_ifs at hw'_ne with hm0_le
        · let w := w' - m₀
          have hw'_eq : m₀ + w = w' := add_tsub_cancel_of_le hm0_le
          have hw_mem : w ∈ I₀.2.support := by
            rw [MvPolynomial.mem_support_iff]; intro h0
            rw [h0, mul_zero] at hw'_ne; exact hw'_ne rfl
          have hm0_sub : ∀ l ∈ m₀.support, l ∈ w'.support := by
            intro l hl
            rw [Finsupp.mem_support_iff] at hl ⊢
            have : m₀ l ≤ w' l := hm0_le l
            omega
          have hw_sub : ∀ l ∈ w.support, l ∈ w'.support := by
            intro l hl
            rw [Finsupp.mem_support_iff] at hl ⊢
            have : w l ≤ w' l := by
              have h := congrArg (fun f => f l) hw'_eq
              simp only [Finsupp.coe_add, Pi.add_apply] at h; omega
            omega
          have hm0_card : m₀.support.card ≤ bS :=
            (Finset.card_le_card (fun l hl => hm0_sub l hl)).trans (hIS.2 w' hw')
          let Γ_pos : InftyClause V := w'.support.toList.map fun l => [l]
          let negs : InftyClause V :=
            (I₀.1.support.toList.filter fun u => decide (I₀.1.coeff u ≤ I₀.2.coeff w)).map
              fun u => u.support.toList.map Std.Sat.Literal.negate
          -- Step 1: weaken `tropInftyClause I₀.1 I₀.2 w` to `Γ_pos ++ negs`
          have hsub1 : ∀ d ∈ tropInftyClause I₀.1 I₀.2 w,
              ∃ d' ∈ Γ_pos ++ negs, ∀ k ∈ d', k ∈ d := by
            intro d hd
            refine ⟨d, ?_, fun _ h => h⟩
            simp only [tropInftyClause, List.mem_append, List.mem_map] at hd
            rcases hd with ⟨l, hl, rfl⟩ | ⟨u, hu, rfl⟩
            · exact List.mem_append_left _ (List.mem_map.2
                ⟨l, Finset.mem_toList.2 (hw_sub l (Finset.mem_toList.1 hl)), rfl⟩)
            · exact List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)
          let s1 : ResInftyStep V := .weaken (tropInftyClause I₀.1 I₀.2 w) (Γ_pos ++ negs) hsub1
          have hs1 := isResInftySeq_append_step hsc s1 trivial (fun p hp => by
            simp only [s1, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp
            exact hcur w hw_mem)
          have hΓ_pos_len : Γ_pos.length ≤ bS := by
            simp only [Γ_pos, List.length_map, Finset.length_toList]; exact hIS.2 w' hw'
          have hnegs_len : negs.length ≤ bT := by
            simp only [negs, List.length_map]
            exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList]; exact hI0T.1)
          have hΓ_pos_tm : ∀ d ∈ Γ_pos, d.length ≤ bTm := by
            intro d hd; rw [List.mem_map] at hd; obtain ⟨l, _, rfl⟩ := hd; simp; omega
          have hnegs_tm : ∀ d ∈ negs, m₀.support.toList.length + d.length ≤ bTm := by
            intro d hd
            rw [List.mem_map] at hd
            obtain ⟨u, hu, rfl⟩ := hd
            have hu_mem := Finset.mem_toList.1 (List.mem_filter.1 hu).1
            simp only [List.length_map, Finset.length_toList]
            have := hI0S.1 u hu_mem; omega
          have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
            (by simp only [s1, ResInftyStep.concl_def, List.length_append]; omega)
            (fun d hd => by
              rcases List.mem_append.1 hd with h1 | h2
              · exact hΓ_pos_tm d h1
              · have := hnegs_tm d h2; omega)
          -- Step 2: conjunct `m₀.support.toList.map negate` onto every term of `negs`
          have hhas1 : HasInftyClause (cur ++ [s1]) (Γ_pos ++ [] ++ negs) := by
            simpa [s1, ResInftyStep.concl_def] using hasInftyClause_append_last cur s1
          obtain ⟨ext2, hs2, hhas2, hl2, hb2⟩ := resInfty_conj_list_terms
            (by omega) (by omega) m₀.support.toList Γ_pos [] negs
            (by simp only [List.length_nil]; omega) hΓ_pos_tm
            (fun _ h => by simp at h) hnegs_tm
            (fun l hl => List.mem_map.2
              ⟨l, Finset.mem_toList.2 (hm0_sub l (Finset.mem_toList.1 hl)), rfl⟩)
            hs1 hhas1 hb1
          -- Step 3: weaken to `tropInftyClause (t.toPoly * I₀.1) (t.toPoly * I₀.2) w'`
          let mid := Γ_pos ++ [] ++
            negs.map (fun d => m₀.support.toList.map Std.Sat.Literal.negate ++ d)
          let tgt := tropInftyClause (t.toPoly * I₀.1) (t.toPoly * I₀.2) w'
          have hsub3 : ∀ d ∈ mid, ∃ d' ∈ tgt, ∀ k ∈ d', k ∈ d := by
            intro d hd
            simp only [mid, List.append_nil, List.mem_append] at hd
            rcases hd with h1 | h2
            · rw [List.mem_map] at h1
              obtain ⟨l, hl, rfl⟩ := h1
              exact ⟨[l], mem_tropInftyClause_pos (Finset.mem_toList.1 hl), fun _ h => h⟩
            · rw [List.mem_map] at h2
              obtain ⟨d0, hd0, rfl⟩ := h2
              rw [List.mem_map] at hd0
              obtain ⟨u, hu, rfl⟩ := hd0
              rw [List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hu
              obtain ⟨hu_sup, hu_le⟩ := hu
              have hcu : (t.toPoly * I₀.1).coeff (m₀ + u) = ofRat r * I₀.1.coeff u := by
                rw [ht_eq, MvPolynomial.coeff_monomial_mul']
                simp [m₀]
              have hcw' : (t.toPoly * I₀.2).coeff w' = ofRat r * I₀.2.coeff w := by
                rw [ht_eq, MvPolynomial.coeff_monomial_mul']
                simp [m₀, hm0_le, w]
              have hmu_sup : m₀ + u ∈ (t.toPoly * I₀.1).support := by
                rw [MvPolynomial.mem_support_iff, hcu]
                exact tropVal_mul_ne_zero r (MvPolynomial.mem_support_iff.1 hu_sup)
              have hmu_le : (t.toPoly * I₀.1).coeff (m₀ + u) ≤ (t.toPoly * I₀.2).coeff w' := by
                rw [hcu, hcw']; exact tropVal_mul_le_mul_left r hu_le
              refine ⟨(m₀ + u).support.toList.map Std.Sat.Literal.negate,
                mem_tropInftyClause_neg hmu_sup hmu_le, fun k hk => ?_⟩
              rw [List.mem_map] at hk
              obtain ⟨l, hl, rfl⟩ := hk
              have hl_sup := Finset.mem_toList.1 hl
              rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hl_sup
              by_cases hlm0 : m₀ l ≠ 0
              · exact List.mem_append_left _ (List.mem_map.2
                  ⟨l, Finset.mem_toList.2 (Finsupp.mem_support_iff.2 hlm0), rfl⟩)
              · push Not at hlm0
                have hlu : u l ≠ 0 := by omega
                exact List.mem_append_right _ (List.mem_map.2
                  ⟨l, Finset.mem_toList.2 (Finsupp.mem_support_iff.2 hlu), rfl⟩)
          let s3 : ResInftyStep V := .weaken mid tgt hsub3
          have hs3 := isResInftySeq_append_step hs2 s3 trivial (fun p hp => by
            simp only [s3, ResInftyStep.prems_def, List.mem_singleton] at hp; subst hp; exact hhas2)
          have htgt_bd := tropInftyClause_bounds (q := t.toPoly * I₀.2) (bT := bT) (bS := bS)
            hIT.1 hIS.1 (hIS.2 w' hw')
          dsimp only at htgt_bd
          have hb3 := resInftyTraceBounded_append_step hb2 (s := s3)
            (by simp only [s3, ResInftyStep.concl_def, tgt]; omega)
            (fun d hd => (htgt_bd.2 d hd).trans (by omega))
          refine ⟨[s1] ++ ext2 ++ [s3], by simpa [List.append_assoc] using hs3,
            by simpa [List.append_assoc, s3, ResInftyStep.concl_def] using
              hasInftyClause_append_last ((cur ++ [s1]) ++ ext2) s3,
            ?_, by simpa [List.append_assoc] using hb3⟩
          simp only [List.length_append, List.length_cons, List.length_nil]
          have hmul : negs.length * (3 * m₀.support.toList.length + 2) ≤ bT * (3 * bS + 2) := by
            rw [Finset.length_toList]
            exact Nat.mul_le_mul hnegs_len (by omega)
          omega
        · exact absurd rfl hw'_ne
      have hloop : ∀ (ws : List (Literal V →₀ ℕ)),
          (∀ w' ∈ ws, w' ∈ (t.toPoly * I₀.2).support) →
          ∃ ext : List (ResInftyStep V),
            IsResInftySeq φ (steps ++ ext) ∧
            (∀ w' ∈ ws, HasInftyClause (steps ++ ext)
              (tropInftyClause (t.toPoly * I₀.1) (t.toPoly * I₀.2) w')) ∧
            ext.length ≤ ws.length * (bT * (3 * bS + 2) + 2) ∧
            ResInftyTraceBounded bCl bTm (steps ++ ext) := by
        intro ws
        induction ws with
        | nil =>
          intro _
          exact ⟨[], by simpa using hseq, fun _ h => by simp at h, by simp, by simpa using hbd⟩
        | cons w' rest ihr =>
          intro hws
          obtain ⟨ext1, hs1, hh1, hl1, hb1⟩ := ihr (fun u hu => hws u (List.mem_cons_of_mem _ hu))
          obtain ⟨ext2, hs2, hh2, hl2, hb2⟩ := hstep w' (hws w' List.mem_cons_self) hs1 hb1
            (fun u hu => hasInftyClause_mono_append (hhas I₀ hI₀ u hu) ext1)
          refine ⟨ext1 ++ ext2, by simpa [List.append_assoc] using hs2, fun u hu => ?_, ?_,
            by simpa [List.append_assoc] using hb2⟩
          · rcases List.mem_cons.1 hu with rfl | hu'
            · simpa [List.append_assoc] using hh2
            · simpa [List.append_assoc] using hasInftyClause_mono_append (hh1 u hu') ext2
          · simp only [List.length_append, List.length_cons] at hl1 ⊢
            rw [Nat.succ_mul]; omega
      obtain ⟨ext, hs, hh, hl, hb⟩ :=
        hloop (t.toPoly * I₀.2).support.toList (fun _ h => Finset.mem_toList.1 h)
      refine ⟨steps ++ ext, hs, fun J hJ w hw => ?_, ?_, hb⟩
      · rcases List.mem_cons.1 hJ with rfl | hJ'
        · exact hh w (Finset.mem_toList.2 hw)
        · exact hasInftyClause_mono_append (hhas J hJ' w hw) ext
      · rw [Finset.length_toList] at hl
        have := hIT.2
        simp only [List.length_append, List.length_cons]
        rw [Nat.succ_mul]
        have : ext.length ≤ perStep := by
          have h1 : (t.toPoly * I₀.2).support.card * (bT * (3 * bS + 2) + 2) ≤
              bT * (bT * (3 * bS + 2) + 2) := Nat.mul_le_mul_right _ this
          have h2 : bT * (bT * (3 * bS + 2) + 2) ≤
              bT * (bT * (3 * bS + 2) + 2 * bT + 4) := Nat.mul_le_mul_left _ (by omega)
          dsimp only [perStep]; omega
        omega
  | @trans ls' p q r hprf' h1 h2 ih =>
    obtain ⟨steps, hseq, hhas, hlen, hbd⟩ := ih
      (fun J hJ => hT J (List.mem_cons_of_mem _ hJ))
      (fun J hJ => hS J (List.mem_cons_of_mem _ hJ))
    have hIT := hT (p, r) List.mem_cons_self
    have hIS := hS (p, r) List.mem_cons_self
    have hqT := (hT (q, r) (List.mem_cons_of_mem _ h2)).1
    have hqS := (hS (q, r) (List.mem_cons_of_mem _ h2)).1
    have hstep : ∀ w ∈ r.support,
        ∀ {cur : List (ResInftyStep V)},
          IsResInftySeq φ cur → ResInftyTraceBounded bCl bTm cur →
          (∀ v ∈ q.support, HasInftyClause cur (tropInftyClause p q v)) →
          HasInftyClause cur (tropInftyClause q r w) →
          ∃ ext : List (ResInftyStep V),
            IsResInftySeq φ (cur ++ ext) ∧
            HasInftyClause (cur ++ ext) (tropInftyClause p r w) ∧
            ext.length ≤ 2 * bT + 1 ∧
            ResInftyTraceBounded bCl bTm (cur ++ ext) := by
      intro w hw cur hsc hbc hpq hqr
      let vs := q.support.toList.filter fun v => decide (q.coeff v ≤ r.coeff w)
      let target := tropInftyClause p r w
      have hvs_len : vs.length ≤ bT :=
        (List.length_filter_le _ _).trans (by rw [Finset.length_toList]; exact hqT)
      have htgt_bd := tropInftyClause_bounds (q := r) (bT := bT) (bS := bS) hIT.1 hIS.1 (hIS.2 w hw)
      dsimp only at htgt_bd
      have htl : target.length ≤ bS + bT := htgt_bd.1
      let main0 := (vs.map fun v => v.support.toList.map Std.Sat.Literal.negate) ++ target
      have hsub1 : ∀ t ∈ tropInftyClause q r w, ∃ t' ∈ main0, ∀ k ∈ t', k ∈ t := by
        intro t ht
        refine ⟨t, ?_, fun _ h => h⟩
        rcases mem_tropInftyClause_iff.1 ht with ⟨l, hl, rfl⟩ | ⟨v, hv, hvle, rfl⟩
        · exact List.mem_append_right _ (mem_tropInftyClause_pos hl)
        · exact List.mem_append_left _ (List.mem_map.2
            ⟨v, List.mem_filter.2 ⟨Finset.mem_toList.2 hv, decide_eq_true hvle⟩, rfl⟩)
      let s1 : ResInftyStep V := .weaken (tropInftyClause q r w) main0 hsub1
      have hs1 := isResInftySeq_append_step hsc s1 trivial (fun pr hpr => by
        simp only [s1, ResInftyStep.prems_def, List.mem_singleton] at hpr; subst hpr; exact hqr)
      have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
        (by
          simp only [s1, ResInftyStep.concl_def, main0, List.length_append, List.length_map]
          omega)
        (fun t ht => by
          simp only [s1, ResInftyStep.concl_def, main0, List.mem_append] at ht
          rcases ht with h1 | h2
          · rw [List.mem_map] at h1
            obtain ⟨v, hv, rfl⟩ := h1
            simp only [List.length_map, Finset.length_toList]
            exact (hqS v (Finset.mem_toList.1 (List.mem_filter.1 hv).1)).trans (by omega)
          · exact (htgt_bd.2 t h2).trans (by omega))
      obtain ⟨ext2, hs2, hhas2, hl2, hb2⟩ := resInfty_cut_monoms vs target
        (fun v => tropInftyClause p q v)
        (fun t ht => (htgt_bd.2 t ht).trans (by omega))
        (fun v hv => by
          have hv_mem := Finset.mem_toList.1 (List.mem_filter.1 hv).1
          have := hqS v hv_mem
          exact ⟨by omega, by omega⟩)
        (fun v hv t ht => by
          have hv_f := List.mem_filter.1 hv
          have hv_le : q.coeff v ≤ r.coeff w := decide_eq_true_iff.1 hv_f.2
          rcases mem_tropInftyClause_iff.1 ht with ⟨l, hl, rfl⟩ | ⟨u, hu, hule, rfl⟩
          · exact Or.inl ⟨l, hl, rfl⟩
          · exact Or.inr (mem_tropInftyClause_neg hu (hule.trans hv_le)))
        hs1 (by simpa [s1, ResInftyStep.concl_def] using hasInftyClause_append_last cur s1)
        (fun v hv => hasInftyClause_mono (hpq v (Finset.mem_toList.1 (List.mem_filter.1 hv).1)))
        hb1
      refine ⟨[s1] ++ ext2, by simpa [List.append_assoc] using hs2,
        by simpa [List.append_assoc] using hhas2, ?_, by simpa [List.append_assoc] using hb2⟩
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hloop : ∀ (ws : List (Literal V →₀ ℕ)),
        (∀ w ∈ ws, w ∈ r.support) →
        ∃ ext : List (ResInftyStep V),
          IsResInftySeq φ (steps ++ ext) ∧
          (∀ w ∈ ws, HasInftyClause (steps ++ ext) (tropInftyClause p r w)) ∧
          ext.length ≤ ws.length * (2 * bT + 1) ∧
          ResInftyTraceBounded bCl bTm (steps ++ ext) := by
      intro ws
      induction ws with
      | nil =>
        intro _
        exact ⟨[], by simpa using hseq, fun _ h => by simp at h, by simp, by simpa using hbd⟩
      | cons w rest ihr =>
        intro hws
        obtain ⟨ext1, hs1, hh1, hl1, hb1⟩ := ihr (fun u hu => hws u (List.mem_cons_of_mem _ hu))
        obtain ⟨ext2, hs2, hh2, hl2, hb2⟩ := hstep w (hws w List.mem_cons_self) hs1 hb1
          (fun v hv => hasInftyClause_mono_append (hhas (p, q) h1 v hv) ext1)
          (hasInftyClause_mono_append (hhas (q, r) h2 w (hws w List.mem_cons_self)) ext1)
        refine ⟨ext1 ++ ext2, by simpa [List.append_assoc] using hs2, fun u hu => ?_, ?_,
          by simpa [List.append_assoc] using hb2⟩
        · rcases List.mem_cons.1 hu with rfl | hu'
          · simpa [List.append_assoc] using hh2
          · simpa [List.append_assoc] using hasInftyClause_mono_append (hh1 u hu') ext2
        · simp only [List.length_append, List.length_cons, Nat.succ_mul] at hl1 ⊢; omega
    obtain ⟨ext, hs, hh, hl, hb⟩ := hloop r.support.toList (fun _ h => Finset.mem_toList.1 h)
    refine ⟨steps ++ ext, hs, fun J hJ w hw => ?_, ?_, hb⟩
    · rcases List.mem_cons.1 hJ with rfl | hJ'
      · exact hh w (Finset.mem_toList.2 hw)
      · exact hasInftyClause_mono_append (hhas J hJ' w hw) ext
    · rw [Finset.length_toList] at hl
      have := hIT.2
      simp only [List.length_append, List.length_cons]
      rw [Nat.succ_mul]
      have : ext.length ≤ perStep := by
        have h1 : r.support.card * (2 * bT + 1) ≤ bT * (2 * bT + 1) :=
          Nat.mul_le_mul_right _ this
        have h2 : bT * (2 * bT + 1) ≤ bT * (bT * (3 * bS + 2) + 2 * bT + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        dsimp only [perStep]; omega
      omega
  | res huse _ _ _ _ _ _ _ => exact absurd huse (by decide)

/-- Final elimination: given `strictSucc p q`, `0 ∈ q.support`, and `tropInftyClause p q w` for
every `w ∈ q.support`, derive the empty clause `[]` in `Res(∞)` by sorting `q.support` in
non-decreasing order of `q.coeff` and eliminating negative terms via `cut`. -/
private theorem resInfty_elim_strictSucc {V : Type*} {φ : CNF V}
    {p q : TropPoly (Literal V)} (hstrict : strictSucc p q)
    (h0q : (0 : Literal V →₀ ℕ) ∈ q.support)
    {bT bS bCl bTm : ℕ}
    (hbCl : 2 * (bS + bT) + 4 ≤ bCl) (hbTm : 2 * bS + 2 ≤ bTm)
    (hpT : p.support.card ≤ bT) (hqT : q.support.card ≤ bT)
    (hpS : ∀ u ∈ p.support, u.support.card ≤ bS)
    (hqS : ∀ w ∈ q.support, w.support.card ≤ bS)
    {cur : List (ResInftyStep V)} (hseq : IsResInftySeq φ cur)
    (hhas : ∀ w ∈ q.support, HasInftyClause cur (tropInftyClause p q w))
    (hbd : ResInftyTraceBounded bCl bTm cur) :
    ∃ ext : List (ResInftyStep V),
      IsResInftySeq φ (cur ++ ext) ∧
      HasInftyClause (cur ++ ext) [] ∧
      ext.length ≤ bT * (2 * bT + 1) ∧
      ResInftyTraceBounded bCl bTm (cur ++ ext) := by
  classical
  let leQ : (Literal V →₀ ℕ) → (Literal V →₀ ℕ) → Bool := fun a b => decide (q.coeff a ≤ q.coeff b)
  let ws := q.support.toList.mergeSort leQ
  have hperm : ws.Perm q.support.toList := List.mergeSort_perm _ _
  have hpw_bool : ws.Pairwise (fun a b => leQ a b = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc =>
        decide_eq_true ((decide_eq_true_iff.1 hab).trans (decide_eq_true_iff.1 hbc)))
      (fun a b => by
        rw [Bool.or_eq_true]
        rcases le_total (q.coeff a) (q.coeff b) with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      q.support.toList
  have hpw : ws.Pairwise (fun a b => q.coeff a ≤ q.coeff b) :=
    hpw_bool.imp (fun h => decide_eq_true_iff.1 h)
  have hloop : ∀ (rem done : List (Literal V →₀ ℕ)),
      rem.Pairwise (fun a b => q.coeff a ≤ q.coeff b) →
      (∀ w ∈ rem, w ∈ q.support) →
      (∀ u ∈ q.support, u ∈ done ∨ u ∈ rem) →
      ∀ {c : List (ResInftyStep V)},
        IsResInftySeq φ c →
        (∀ w ∈ q.support, HasInftyClause c (tropInftyClause p q w)) →
        (∀ v ∈ done, HasInftyClause c (v.support.toList.map fun l => [l])) →
        ResInftyTraceBounded bCl bTm c →
        ∃ ext : List (ResInftyStep V),
          IsResInftySeq φ (c ++ ext) ∧
          (∀ v ∈ q.support, HasInftyClause (c ++ ext) (v.support.toList.map fun l => [l])) ∧
          ext.length ≤ rem.length * (2 * bT + 1) ∧
          ResInftyTraceBounded bCl bTm (c ++ ext) := by
    intro rem
    induction rem with
    | nil =>
      intro done _ _ hcov c hsc _ hdone hbc
      refine ⟨[], by simpa using hsc, fun v hv => ?_, by simp, by simpa using hbc⟩
      rcases hcov v hv with h1 | h2
      · simpa using hdone v h1
      · simp at h2
    | cons w rest ih =>
      intro done hpw_r hrem_q hcov c hsc hhas_c hdone hbc
      rw [List.pairwise_cons] at hpw_r
      obtain ⟨hw_le_rest, hpw_rest⟩ := hpw_r
      have hw_q : w ∈ q.support := hrem_q w List.mem_cons_self
      let vs := p.support.toList.filter fun u => decide (p.coeff u ≤ q.coeff w)
      let target : InftyClause V := w.support.toList.map fun l => [l]
      have hvs_len : vs.length ≤ bT :=
        (List.length_filter_le _ _).trans (by rw [Finset.length_toList]; exact hpT)
      have hvs_done : ∀ u ∈ vs, u ∈ done := by
        intro u hu
        rw [List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hu
        obtain ⟨hu_p, hu_le⟩ := hu
        have hlt_pq : q.coeff u < p.coeff u := hstrict u hu_p
        have hlt_qw : q.coeff u < q.coeff w := lt_of_lt_of_le hlt_pq hu_le
        have hu_q : u ∈ q.support := by
          rw [MvPolynomial.mem_support_iff]; intro h0
          rw [h0] at hlt_qw
          exact not_lt_of_ge (show q.coeff w ≤ 0 from MinTropical.le_zero _) hlt_qw
        rcases hcov u hu_q with h_d | h_r
        · exact h_d
        · rcases List.mem_cons.1 h_r with rfl | h_rest
          · exact absurd hlt_qw (lt_irrefl _)
          · exact absurd hlt_qw (not_lt_of_ge (hw_le_rest u h_rest))
      -- Weaken `tropInftyClause p q w` to `(vs.map neg) ++ target` (literally swapped!)
      let main0 := (vs.map fun u => u.support.toList.map Std.Sat.Literal.negate) ++ target
      have hsub1 : ∀ t ∈ tropInftyClause p q w, ∃ t' ∈ main0, ∀ k ∈ t', k ∈ t := by
        intro t ht
        refine ⟨t, ?_, fun _ h => h⟩
        simp only [tropInftyClause, List.mem_append] at ht
        rcases ht with h1 | h2
        · exact List.mem_append_right _ h1
        · exact List.mem_append_left _ h2
      let s1 : ResInftyStep V := .weaken (tropInftyClause p q w) main0 hsub1
      have hs1 := isResInftySeq_append_step hsc s1 trivial (fun pr hpr => by
        simp only [s1, ResInftyStep.prems_def, List.mem_singleton] at hpr; subst hpr
        exact hhas_c w hw_q)
      have htgt_tm : ∀ t ∈ target, t.length ≤ bTm := by
        intro t ht; rw [List.mem_map] at ht; obtain ⟨l, _, rfl⟩ := ht; simp; omega
      have hb1 := resInftyTraceBounded_append_step hbc (s := s1)
        (by
          simp only [s1, ResInftyStep.concl_def, main0, target, List.length_append, List.length_map,
            Finset.length_toList]; have := hqS w hw_q; omega)
        (fun t ht => by
          simp only [s1, ResInftyStep.concl_def, main0, List.mem_append] at ht
          rcases ht with h1 | h2
          · rw [List.mem_map] at h1; obtain ⟨u, hu, rfl⟩ := h1
            simp only [List.length_map, Finset.length_toList]
            exact (hpS u (Finset.mem_toList.1 (List.mem_filter.1 hu).1)).trans (by omega)
          · exact htgt_tm t h2)
      obtain ⟨ext2, hs2, hhas2, hl2, hb2⟩ := resInfty_cut_monoms vs target
        (fun u => u.support.toList.map fun l => [l]) htgt_tm
        (fun u hu => by
          have := hpS u (Finset.mem_toList.1 (List.mem_filter.1 hu).1)
          have hwl : target.length ≤ bS := by
            simp only [target, List.length_map, Finset.length_toList]; exact hqS w hw_q
          exact ⟨by omega, by omega⟩)
        (fun u _ t ht => by
          rw [List.mem_map] at ht; obtain ⟨l, hl, rfl⟩ := ht
          exact Or.inl ⟨l, Finset.mem_toList.1 hl, rfl⟩)
        hs1 (by simpa [s1, ResInftyStep.concl_def] using hasInftyClause_append_last c s1)
        (fun u hu => hasInftyClause_mono (hdone u (hvs_done u hu))) hb1
      obtain ⟨ext3, hs3, hhas3, hl3, hb3⟩ := ih (w :: done) hpw_rest
        (fun u hu => hrem_q u (List.mem_cons_of_mem _ hu))
        (fun u hu => by
          rcases hcov u hu with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · rcases List.mem_cons.1 h2 with rfl | h3
            · exact Or.inl List.mem_cons_self
            · exact Or.inr h3)
        hs2 (fun u hu => hasInftyClause_mono_append (hasInftyClause_mono (hhas_c u hu)) ext2)
        (fun v hv => by
          rcases List.mem_cons.1 hv with rfl | hv'
          · exact hhas2
          · exact hasInftyClause_mono_append (hasInftyClause_mono (hdone v hv')) ext2) hb2
      refine ⟨([s1] ++ ext2) ++ ext3, by simpa [List.append_assoc] using hs3,
        by simpa [List.append_assoc] using hhas3, ?_, by simpa [List.append_assoc] using hb3⟩
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.succ_mul] at hl3 ⊢
      omega
  obtain ⟨ext, hs, hh, hl, hb⟩ := hloop ws [] hpw
    (fun w hw => Finset.mem_toList.1 (hperm.subset hw))
    (fun u hu => Or.inr (hperm.symm.subset (Finset.mem_toList.2 hu)))
    hseq hhas (fun _ h => by simp at h) hbd
  refine ⟨ext, hs, by simpa using hh 0 h0q, ?_, hb⟩
  have hws_len : ws.length = q.support.card := by rw [hperm.length_eq, Finset.length_toList]
  rw [hws_len] at hl; exact hl.trans (Nat.mul_le_mul_right _ hqT)

/-- **Theorem 24 (Backward Simulation)**:
Any `MP-PCR` (`useRes = false`) refutation of `bool0InftyAxioms V ∪ cnfToD φ` with complexity
parameters `hC : MPPC0InftyComplexity ls` translates into a `Res(∞)` refutation of `φ` of
polynomial size and polynomial clause/term width. -/
theorem theorem24_mpPCR_to_resInfty {V : Type*} (φ : CNF V)
    (ls : List (TropIneq (Literal V))) (hC : MPPC0InftyComplexity ls)
    (href : IsMPPCRefutation false (bool0InftyAxioms V ∪ cnfToD φ) ls) :
    ∃ steps : List (ResInftyStep V),
      IsResInftyRefutation φ steps ∧
      steps.length ≤
        ls.length * (hC.maxTerms * (hC.maxTerms * (3 * hC.maxTermSupport + 2) +
          2 * hC.maxTerms + 4) + 4) + hC.maxTerms * (2 * hC.maxTerms + 1) ∧
      ResInftyTraceBounded
        (max (2 * (hC.maxTermSupport + hC.maxTerms) + 4) (cnfMaxClauseLen φ))
        (2 * hC.maxTermSupport + 2) steps := by
  let bCl := max (2 * (hC.maxTermSupport + hC.maxTerms) + 4) (cnfMaxClauseLen φ)
  let bTm := 2 * hC.maxTermSupport + 2
  obtain ⟨steps1, hs1, hh1, hl1, hb1⟩ := isMPPCProof_0Infty_to_resInfty (bCl := bCl) (bTm := bTm)
    href.1 (le_max_left _ _) (le_max_right _ _) le_rfl hC.terms_bound hC.support_bound
  obtain ⟨I, hI_mem, hI_strict, hI_0⟩ := href.2
  have hIT := hC.terms_bound I hI_mem; have hIS := hC.support_bound I hI_mem
  obtain ⟨ext, hs2, hbot, hl2, hb2⟩ := resInfty_elim_strictSucc hI_strict hI_0
    (bT := hC.maxTerms) (bS := hC.maxTermSupport) (bCl := bCl) (bTm := bTm)
    (le_max_left _ _) le_rfl hIT.1 hIT.2 hIS.1 hIS.2 hs1 (hh1 I hI_mem) hb1
  refine ⟨steps1 ++ ext, ⟨hs2, hbot⟩, ?_, hb2⟩
  simp only [List.length_append]; omega

/-- **Theorem 24 (Full Polynomial Equivalence)**:
`MP-PCR` (`useRes = false`) over the `{0, ∞}` encoding (`bool0InftyAxioms V ∪ cnfToD φ`) and
`Res(∞)` p-simulate each other with explicit polynomial step, degree, and width bounds. -/
theorem theorem24_mpPCR_0Infty_equiv_resInfty {V : Type*} (φ : CNF V) :
    (∀ (steps : List (ResInftyStep V)) (hC : ResInftyComplexity steps),
      IsResInftyRefutation φ steps →
      ∃ ls : List (TropIneq (Literal V)),
        IsMPPCRefutation false (bool0InftyAxioms V ∪ cnfToD φ) ls ∧
        ls.length ≤ steps.length *
          (hC.maxClauseLen * ((hC.maxTermLen + 1) * (19 * hC.maxTermLen + 12)) +
            12 * hC.maxTermLen ^ 2 + 25 * hC.maxTermLen + 8 * hC.maxClauseLen + 20) + 1 ∧
        MPPC0InftyBounded (2 * max hC.maxTermLen 1 + 2) ls) ∧
    (∀ (ls : List (TropIneq (Literal V))) (hC : MPPC0InftyComplexity ls),
      IsMPPCRefutation false (bool0InftyAxioms V ∪ cnfToD φ) ls →
      ∃ steps : List (ResInftyStep V),
        IsResInftyRefutation φ steps ∧
        steps.length ≤
          ls.length * (hC.maxTerms * (hC.maxTerms * (3 * hC.maxTermSupport + 2) +
            2 * hC.maxTerms + 4) + 4) + hC.maxTerms * (2 * hC.maxTerms + 1) ∧
        ResInftyTraceBounded
          (max (2 * (hC.maxTermSupport + hC.maxTerms) + 4) (cnfMaxClauseLen φ))
          (2 * hC.maxTermSupport + 2) steps) :=
  ⟨fun _ hC href => theorem24_resInfty_to_mpPCR hC href,
   fun ls hC href => theorem24_mpPCR_to_resInfty φ ls hC href⟩

end BackwardMPPCRToResInfty

end Papers.lipics_stacs_2025_8
