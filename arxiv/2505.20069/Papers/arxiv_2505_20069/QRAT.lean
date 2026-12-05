module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.DQBFGrow
import Mathlib.Tactic.Linarith

/-!
# Section 4.2 (`mainlncs.tex:1042–1467`): QRAT Definitions, Lemma 4, Example, and Lemma 7

This module defines the QBF and DQBF outer-clause operations (Definition 1, `mainlncs.tex:1050`),
resolution-path fixpoints `rpathL` and `rpathC` (Definition 6, `mainlncs.tex:1141`), and the
refutational QRAT proof system (`ATA`, `QRATA`, `QRATU`, `EUR`, `DEL`, prefix extension;
Definitions 2–7, `mainlncs.tex:1067–1169`). It proves:

- **Lemma 4 (`lem_ATA`, `mainlncs.tex:1176`)**: `IndExtFrege + ∀red` p-simulates `ATA` via
  `frege_of_ata`.
- **Worked example (`qrat_mixedred_example`, `mainlncs.tex:1380–1437`)**: verifies `S`, `χ₀`, `L`,
  `O_{C₁} = {x}`, `C₆ ∉ χ₀`, and the unit-propagation check `C₁ ∧ ... ∧ C₆ ∧ ¬C ∧ ¬O_{C₁} ⊢₁ ⊥`.
- **Lemma 7 (`lem_spcases`, `mainlncs.tex:1446`)**: both `QRATU` and `EUR` are special cases of
  the mixed DQBF reduction rule of Lemma 6.

## Main definitions

- `Papers.arxiv_2505_20069.outerClauseQBF`, `Papers.arxiv_2505_20069.outerClauseDQBFExist`,
  `Papers.arxiv_2505_20069.outerClauseDQBFUniv`, `Papers.arxiv_2505_20069.depExistVars`,
  `Papers.arxiv_2505_20069.outerUnivSet`.
- `Papers.arxiv_2505_20069.rpathL`, `Papers.arxiv_2505_20069.rpathC`.
- `Papers.arxiv_2505_20069.QRATFalseProof`, `Papers.arxiv_2505_20069.QRATFalseRefutes`.

## Main results

- `Papers.arxiv_2505_20069.lem_ATA`: **Lemma 4 (`mainlncs.tex:1176`)**.
- `Papers.arxiv_2505_20069.qrat_mixedred_example`: **Example (`mainlncs.tex:1380–1437`)**.
- `Papers.arxiv_2505_20069.lem_spcases_qratu`, `Papers.arxiv_2505_20069.lem_spcases_eur`:
  **Lemma 7 (`mainlncs.tex:1446`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Definition 1 (`mainlncs.tex:1050`): Outer Clauses in QBF and DQBF -/

/-- Quantifier block level of a variable `v` in a prenex binder list `bs` (variables in the same
maximal consecutive block of `∀` or `∃` share the same level; variables not in `bs` receive level
`bs.length + 1`). -/
@[expose] def qbfBlockIdxAux [DecidableEq V] : Option Bool → ℕ → List (Bool × V) → V → ℕ
  | _, lvl, [], _ => lvl + 1
  | prev, lvl, (q, w) :: rest, v =>
    let lvl' := match prev with
      | none => lvl
      | some pq => if pq == q then lvl else lvl + 1
    if w = v then lvl' else qbfBlockIdxAux (some q) lvl' rest v

/-- Quantifier level `lv(v)` of `v` in a prenex prefix `P` (`mainlncs.tex:1051`). -/
@[expose] def qbfLevel [DecidableEq V] (P : PrenexPrefix V) (v : V) : ℕ :=
  qbfBlockIdxAux none 0 P.binders v

/-- Outer clause `O_D` in a prenex QBF with respect to literal `l` (`mainlncs.tex:1051`):
`{k ∈ D | lv(k) ≤ lv(l), var(k) ≠ var(l)}`. -/
@[expose] def outerClauseQBF [DecidableEq V] (P : PrenexPrefix V) (l : Literal V) (D : Clause V) :
    Clause V :=
  D.filter fun k => decide (qbfLevel P k.1 ≤ qbfLevel P l.1 ∧ k.1 ≠ l.1)

/-- Existential variables depending on universal variable `u`: `S = {x ∈ E | u ∈ D_x}`
(`mainlncs.tex:1059`). -/
@[expose] def depExistVars [DecidableEq V] (pfx : DQBFPrefix V) (u : V) : Finset V :=
  pfx.existVars.filter (fun x => u ∈ pfx.deps x)

theorem depExistVars_eq_filter [DecidableEq V] (pfx : DQBFPrefix V) (u : V) :
    depExistVars pfx u = pfx.existVars.filter (fun x => u ∈ pfx.deps x) := rfl

/-- Universal outer variables with respect to `u`: `T = (⋂_{x ∈ S} D_x) \ {u}` inside `U`
(`mainlncs.tex:1059`). -/
@[expose] def outerUnivSet [DecidableEq V] (pfx : DQBFPrefix V) (u : V) : Finset V :=
  pfx.univVars.filter (fun w => w ≠ u ∧ ∀ x ∈ depExistVars pfx u, w ∈ pfx.deps x)

/-- DQBF outer clause `O_D` with respect to an **existential** literal `l` (`mainlncs.tex:1056`):
`{k ∈ D | (k ∈ ∃ ∧ D_{var k} ⊆ D_{var l} ∧ var k ≠ var l) ∨ (k ∈ ∀ ∧ var k ∈ D_{var l})}`. -/
@[expose] def outerClauseDQBFExist [DecidableEq V] (pfx : DQBFPrefix V) (l : Literal V)
    (D : Clause V) : Clause V :=
  D.filter fun k =>
    decide ((k.1 ∈ pfx.existVars ∧ pfx.deps k.1 ⊆ pfx.deps l.1 ∧ k.1 ≠ l.1) ∨
      (k.1 ∈ pfx.univVars ∧ k.1 ∈ pfx.deps l.1))

theorem outerClauseDQBFExist_eq_filter [DecidableEq V] (pfx : DQBFPrefix V) (l : Literal V)
    (D : Clause V) :
    outerClauseDQBFExist pfx l D =
      D.filter fun k =>
        decide ((k.1 ∈ pfx.existVars ∧ pfx.deps k.1 ⊆ pfx.deps l.1 ∧ k.1 ≠ l.1) ∨
          (k.1 ∈ pfx.univVars ∧ k.1 ∈ pfx.deps l.1)) := rfl

/-- DQBF outer clause `O_D` with respect to a **universal** literal `l` (`mainlncs.tex:1060`):
`{k ∈ D | (k ∈ ∃ ∧ D_{var k} ⊆ T) ∨ (k ∈ ∀ ∧ var k ∈ T)}`. -/
@[expose] def outerClauseDQBFUniv [DecidableEq V] (pfx : DQBFPrefix V) (l : Literal V)
    (D : Clause V) : Clause V :=
  let T := outerUnivSet pfx l.1
  D.filter fun k =>
    decide ((k.1 ∈ pfx.existVars ∧ pfx.deps k.1 ⊆ T) ∨ (k.1 ∈ pfx.univVars ∧ k.1 ∈ T))

theorem outerClauseDQBFExist_subset [DecidableEq V] (pfx : DQBFPrefix V) (l : Literal V)
    (D : Clause V) : outerClauseDQBFExist pfx l D ⊆ D :=
  fun _ h => (List.mem_filter.1 h).1

theorem outerClauseDQBFUniv_subset [DecidableEq V] (pfx : DQBFPrefix V) (l : Literal V)
    (D : Clause V) : outerClauseDQBFUniv pfx l D ⊆ D :=
  fun _ h => (List.mem_filter.1 h).1

theorem outerClauseDQBFExist_dep_subset [DecidableEq V] (pfx : DQBFPrefix V) (l : Literal V)
    (D : Clause V) {k : Literal V} (hk : k ∈ outerClauseDQBFExist pfx l D) :
    pfx.depSet k.1 ⊆ pfx.deps l.1 ∧ k.1 ∈ pfx.allVars ∧ k.1 ≠ l.1 := by
  have hf := (List.mem_filter.1 hk).2
  simp only [decide_eq_true_eq] at hf
  rcases hf with ⟨hkE, hsub, hne⟩ | ⟨hkU, hmem⟩
  · exact ⟨by rwa [pfx.depSet_exist hkE], Finset.mem_union_right _ hkE, hne⟩
  · refine ⟨by rw [pfx.depSet_univ hkU]; exact Finset.singleton_subset_iff.2 hmem,
      Finset.mem_union_left _ hkU, ?_⟩
    intro heq
    by_cases hlE : l.1 ∈ pfx.existVars
    · exact Finset.disjoint_left.1 pfx.disjoint hkU (heq ▸ hlE)
    · rw [pfx.deps_of_not_mem l.1 hlE] at hmem
      exact Finset.notMem_empty _ hmem

theorem outerClauseDQBFUniv_dep_subset [DecidableEq V] (pfx : DQBFPrefix V) (l : Literal V)
    (D : Clause V) {k : Literal V} (hk : k ∈ outerClauseDQBFUniv pfx l D) :
    pfx.depSet k.1 ⊆ outerUnivSet pfx l.1 ∧ k.1 ∈ pfx.allVars := by
  have hf := (List.mem_filter.1 hk).2
  simp only [decide_eq_true_eq] at hf
  rcases hf with ⟨hkE, hsub⟩ | ⟨hkU, hmem⟩
  · exact ⟨by rwa [pfx.depSet_exist hkE], Finset.mem_union_right _ hkE⟩
  · exact ⟨by rw [pfx.depSet_univ hkU]; exact Finset.singleton_subset_iff.2 hmem,
      Finset.mem_union_left _ hkU⟩

/-! ### 2. QBF–DQBF Outer Clause Compatibility -/

private theorem qbfBlockIdxAux_ge [DecidableEq V] (prev : Option Bool) (lvl : ℕ)
    (bs : List (Bool × V)) (v : V) : lvl ≤ qbfBlockIdxAux prev lvl bs v := by
  induction bs generalizing prev lvl with
  | nil => simp [qbfBlockIdxAux]
  | cons p rest ih =>
    rcases p with ⟨q, w⟩
    simp only [qbfBlockIdxAux]
    set lvl' := match prev with | none => lvl | some pq => if pq == q then lvl else lvl + 1
    have hge : lvl ≤ lvl' := by
      cases prev with
      | none => exact le_rfl
      | some pq => dsimp only [lvl']; split_ifs <;> omega
    split_ifs
    · exact hge
    · exact hge.trans (ih (some q) lvl')

private theorem qbfBlockIdxAux_gt_of_ne [DecidableEq V] (q : Bool) (lvl : ℕ)
    (bs : List (Bool × V)) (v : V) (hmem : (!q, v) ∈ bs) (hnd : (bs.map Prod.snd).Nodup) :
    lvl < qbfBlockIdxAux (some q) lvl bs v := by
  induction bs generalizing lvl with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨q', w⟩
    have hnd' := List.nodup_cons.1 hnd
    simp only [qbfBlockIdxAux]
    rcases List.mem_cons.1 hmem with heq | hmem'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hne : (q == !q) = false := by cases q <;> rfl
      simp [hne]
    · have hne_w : w ≠ v := fun h => hnd'.1 (List.mem_map.2 ⟨(!q, v), hmem', h.symm⟩)
      simp only [hne_w, ↓reduceIte]
      by_cases hqq : q == q'
      · have hqeq : q = q' := beq_iff_eq.1 hqq
        subst hqeq
        simpa [hqq] using ih lvl hmem' hnd'.2
      · have hlt : lvl < lvl + 1 := Nat.lt_succ_self lvl
        simp only [hqq, Bool.false_eq_true, ↓reduceIte]
        exact hlt.trans_le (qbfBlockIdxAux_ge (some q') (lvl + 1) rest v)

private theorem toDQBFPrefixAux_deps_iff [DecidableEq V] (seenUniv : Finset V)
    (bs : List (Bool × V)) (hnd : (bs.map Prod.snd).Nodup) (hdisj : ∀ p ∈ bs, p.2 ∉ seenUniv)
    (x u : V) (hx : (true, x) ∈ bs) :
    u ∈ (PrenexPrefix.toDQBFPrefixAux seenUniv bs hnd hdisj).1.deps x ↔
      u ∈ seenUniv ∨ ∃ bs₁ bs₂, bs = bs₁ ++ (true, x) :: bs₂ ∧ (false, u) ∈ bs₁ := by
  induction bs generalizing seenUniv with
  | nil => simp at hx
  | cons b rest ih =>
    rcases b with ⟨q, w⟩
    have hnd' := List.nodup_cons.1 hnd
    cases q
    · rw [PrenexPrefix.toDQBFPrefixAux_cons_false_val]
      have hx' : (true, x) ∈ rest := by
        rcases List.mem_cons.1 hx with h | h
        · cases h
        · exact h
      rw [ih (insert w seenUniv) hnd'.2 _ hx']
      simp only [Finset.mem_insert]
      constructor
      · rintro ((rfl | hu) | ⟨bs₁, bs₂, hsplit, hu⟩)
        · obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hx'
          exact Or.inr ⟨(false, u) :: as₁, as₂, by simp [hsp], List.mem_cons_self⟩
        · exact Or.inl hu
        · exact Or.inr ⟨(false, w) :: bs₁, bs₂, by simp [hsplit], List.mem_cons_of_mem _ hu⟩
      · rintro (hu | ⟨bs₁, bs₂, hsplit, hu⟩)
        · exact Or.inl (Or.inr hu)
        · cases bs₁ with
          | nil => simp at hsplit
          | cons b' bs₁' =>
            simp only [List.cons_append, List.cons.injEq] at hsplit
            rcases hsplit with ⟨rfl, rfl⟩
            rcases List.mem_cons.1 hu with h | hu'
            · cases h; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨bs₁', bs₂, rfl, hu'⟩
    · rw [PrenexPrefix.toDQBFPrefixAux_cons_true_deps]
      rcases List.mem_cons.1 hx with heq | hx'
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩
        simp only [Function.update_self]
        constructor
        · intro hu; exact Or.inl hu
        · rintro (hu | ⟨bs₁, bs₂, hsplit, hu⟩)
          · exact hu
          · cases bs₁ with
            | nil => simp at hu
            | cons b' bs₁' =>
              simp only [List.cons_append, List.cons.injEq] at hsplit
              rcases hsplit with ⟨rfl, hrest⟩
              exfalso
              exact hnd'.1 (hrest ▸ List.mem_map.2 ⟨(true, x), by simp, rfl⟩)
      · have hne : x ≠ w := fun h => hnd'.1 (List.mem_map.2 ⟨(true, x), hx', h⟩)
        simp only [Function.update_of_ne hne]
        rw [ih seenUniv hnd'.2 _ hx']
        constructor
        · rintro (hu | ⟨bs₁, bs₂, hsplit, hu⟩)
          · exact Or.inl hu
          · exact Or.inr ⟨(true, w) :: bs₁, bs₂, by simp [hsplit], List.mem_cons_of_mem _ hu⟩
        · rintro (hu | ⟨bs₁, bs₂, hsplit, hu⟩)
          · exact Or.inl hu
          · cases bs₁ with
            | nil => simp at hu
            | cons b' bs₁' =>
              simp only [List.cons_append, List.cons.injEq] at hsplit
              rcases hsplit with ⟨rfl, rfl⟩
              rcases List.mem_cons.1 hu with h | hu'
              · cases h
              · exact Or.inr ⟨bs₁', bs₂, rfl, hu'⟩

/-- In a prenex QBF `P`, `u ∈ D_x` iff `∀ u` occurs to the left of `∃ x` in `P.binders`. -/
theorem prenex_mem_deps_iff [DecidableEq V] (P : PrenexPrefix V) {x u : V}
    (hx : (true, x) ∈ P.binders) :
    u ∈ P.toDQBFPrefix.deps x ↔
      ∃ bs₁ bs₂, P.binders = bs₁ ++ (true, x) :: bs₂ ∧ (false, u) ∈ bs₁ := by
  simpa [PrenexPrefix.toDQBFPrefix_eq_aux] using
    toDQBFPrefixAux_deps_iff ∅ P.binders P.nodup (by simp) x u hx

private theorem qbfBlockIdxAux_lt_of_left [DecidableEq V] (prev : Option Bool) (lvl : ℕ)
    (bs₁ bs₂ : List (Bool × V)) (q₁ q₂ : Bool) (v₁ v₂ : V)
    (hnd : ((bs₁ ++ (q₂, v₂) :: bs₂).map Prod.snd).Nodup)
    (h1 : (q₁, v₁) ∈ bs₁) :
    qbfBlockIdxAux prev lvl (bs₁ ++ (q₂, v₂) :: bs₂) v₁ ≤
      qbfBlockIdxAux prev lvl (bs₁ ++ (q₂, v₂) :: bs₂) v₂ := by
  induction bs₁ generalizing prev lvl with
  | nil => simp at h1
  | cons p rest ih =>
    rcases p with ⟨q, w⟩
    have hnd' : w ∉ ((rest ++ (q₂, v₂) :: bs₂).map Prod.snd) ∧
        ((rest ++ (q₂, v₂) :: bs₂).map Prod.snd).Nodup := by
      simpa only [List.cons_append, List.map_cons, List.nodup_cons] using hnd
    simp only [List.cons_append, qbfBlockIdxAux]
    set lvl' := match prev with | none => lvl | some pq => if pq == q then lvl else lvl + 1
    have hw2 : w ≠ v₂ := fun h => hnd'.1 (List.mem_map.2 ⟨(q₂, v₂), by simp, h.symm⟩)
    simp only [hw2, ↓reduceIte]
    rcases List.mem_cons.1 h1 with heq | h1'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      exact qbfBlockIdxAux_ge (some q₁) lvl' (rest ++ (q₂, v₂) :: bs₂) v₂
    · have hw1 : w ≠ v₁ := fun h => hnd'.1 (List.mem_map.2 ⟨(q₁, v₁), by simp [h1'], h.symm⟩)
      simp only [hw1, ↓reduceIte]
      exact ih (some q) lvl' hnd'.2 h1'

private theorem qbfBlockIdxAux_strict_of_opp [DecidableEq V] (prev : Option Bool) (lvl : ℕ)
    (bs₁ bs₂ : List (Bool × V)) (q : Bool) (v₁ v₂ : V)
    (hnd : ((bs₁ ++ (!q, v₂) :: bs₂).map Prod.snd).Nodup)
    (h1 : (q, v₁) ∈ bs₁) :
    qbfBlockIdxAux prev lvl (bs₁ ++ (!q, v₂) :: bs₂) v₁ <
      qbfBlockIdxAux prev lvl (bs₁ ++ (!q, v₂) :: bs₂) v₂ := by
  induction bs₁ generalizing prev lvl with
  | nil => simp at h1
  | cons p rest ih =>
    rcases p with ⟨qp, w⟩
    have hnd' : w ∉ ((rest ++ (!q, v₂) :: bs₂).map Prod.snd) ∧
        ((rest ++ (!q, v₂) :: bs₂).map Prod.snd).Nodup := by
      simpa only [List.cons_append, List.map_cons, List.nodup_cons] using hnd
    simp only [List.cons_append, qbfBlockIdxAux]
    set lvl' := match prev with | none => lvl | some pq => if pq == qp then lvl else lvl + 1
    have hw2 : w ≠ v₂ := fun h => hnd'.1 (List.mem_map.2 ⟨(!q, v₂), by simp, h.symm⟩)
    simp only [hw2, ↓reduceIte]
    rcases List.mem_cons.1 h1 with heq | h1'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      exact qbfBlockIdxAux_gt_of_ne q lvl' (rest ++ (!q, v₂) :: bs₂) v₂ (by simp) hnd'.2
    · have hw1 : w ≠ v₁ := fun h => hnd'.1 (List.mem_map.2 ⟨(q, v₁), by simp [h1'], h.symm⟩)
      simp only [hw1, ↓reduceIte]
      exact ih (some qp) lvl' hnd'.2 h1'

/-- For a prenex QBF `P` and existential literal `l` in `P`, `outerClauseQBF P l D` is a subset of
`outerClauseDQBFExist P.toDQBFPrefix l D` (in fact equal for clauses whose variables are in `P`). -/
theorem outerClauseQBF_subset_dqbfExist [DecidableEq V] (P : PrenexPrefix V) (l : Literal V)
    (D : Clause V) (hl : (true, l.1) ∈ P.binders)
    (hD : ∀ k ∈ D, k.1 ∈ P.toDQBFPrefix.allVars) :
    outerClauseQBF P l D ⊆ outerClauseDQBFExist P.toDQBFPrefix l D := by
  intro k hk
  obtain ⟨hkD, hcond⟩ := List.mem_filter.1 hk
  simp only [decide_eq_true_eq] at hcond
  obtain ⟨hlev, hne⟩ := hcond
  refine List.mem_filter.2 ⟨hkD, decide_eq_true ?_⟩
  rcases Finset.mem_union.1 (hD k hkD) with hkU | hkE
  · right
    refine ⟨hkU, ?_⟩
    have hkU' : (false, k.1) ∈ P.binders := (P.mem_univVars_iff k.1).1 hkU
    obtain ⟨bs₁, bs₂, hsplit⟩ := List.append_of_mem hl
    rw [prenex_mem_deps_iff P hl]
    refine ⟨bs₁, bs₂, hsplit, ?_⟩
    have hmem : (false, k.1) ∈ bs₁ ++ (true, l.1) :: bs₂ := hsplit ▸ hkU'
    rcases List.mem_append.1 hmem with h | h
    · exact h
    · rcases List.mem_cons.1 h with heq | h2
      · cases heq
      · exfalso
        obtain ⟨cs₁, cs₂, hsplit2⟩ := List.append_of_mem h2
        have hfull : P.binders = (bs₁ ++ [(true, l.1)] ++ cs₁) ++ (false, k.1) :: cs₂ := by
          rw [hsplit, hsplit2]; simp [List.append_assoc]
        have hlt' : qbfLevel P l.1 < qbfLevel P k.1 := by
          simpa [qbfLevel, hfull] using
            qbfBlockIdxAux_strict_of_opp none 0 (bs₁ ++ [(true, l.1)] ++ cs₁) cs₂
              true l.1 k.1 (by simpa [hfull] using P.nodup) (by simp)
        omega
  · left
    refine ⟨hkE, ?_, hne⟩
    have hkE' : (true, k.1) ∈ P.binders := (P.mem_existVars_iff k.1).1 hkE
    intro u hu
    rw [prenex_mem_deps_iff P hkE'] at hu
    obtain ⟨bs₁, bs₂, hsplit, hu1⟩ := hu
    rw [prenex_mem_deps_iff P hl]
    have hl_mem : (true, l.1) ∈ bs₁ ++ (true, k.1) :: bs₂ := hsplit ▸ hl
    rcases List.mem_append.1 hl_mem with hl1 | hl2
    · obtain ⟨as₁, as₂, hsp1⟩ := List.append_of_mem hl1
      have hfull : P.binders = as₁ ++ (true, l.1) :: (as₂ ++ (true, k.1) :: bs₂) := by
        rw [hsplit, hsp1]; simp [List.append_assoc]
      have hu_mem : (false, u) ∈ as₁ ++ (true, l.1) :: as₂ := hsp1 ▸ hu1
      rcases List.mem_append.1 hu_mem with hu_left | hu_right
      · exact ⟨as₁, as₂ ++ (true, k.1) :: bs₂, hfull, hu_left⟩
      · rcases List.mem_cons.1 hu_right with heq | hu_mid
        · cases heq
        · exfalso
          obtain ⟨ds₁, ds₂, hsp2⟩ := List.append_of_mem hu_mid
          have hfull1 : P.binders = (as₁ ++ [(true, l.1)] ++ ds₁) ++
              (false, u) :: (ds₂ ++ (true, k.1) :: bs₂) := by
            rw [hfull, hsp2]; simp [List.append_assoc]
          have h1 : qbfLevel P l.1 < qbfLevel P u := by
            simpa [qbfLevel, hfull1] using
              qbfBlockIdxAux_strict_of_opp none 0 (as₁ ++ [(true, l.1)] ++ ds₁)
                (ds₂ ++ (true, k.1) :: bs₂) true l.1 u (by simpa [hfull1] using P.nodup) (by simp)
          have hfull2 : P.binders = (as₁ ++ (true, l.1) :: ds₁ ++ [(false, u)] ++ ds₂) ++
              (true, k.1) :: bs₂ := by
            rw [hfull1]; simp [List.append_assoc]
          have h2 : qbfLevel P u < qbfLevel P k.1 := by
            simpa [qbfLevel, hfull2] using
              qbfBlockIdxAux_strict_of_opp none 0
                (as₁ ++ (true, l.1) :: ds₁ ++ [(false, u)] ++ ds₂) bs₂
                false u k.1 (by simpa [hfull2] using P.nodup) (by simp)
          omega
    · rcases List.mem_cons.1 hl2 with heq | hl2'
      · exact absurd (congrArg Prod.snd heq).symm hne
      · obtain ⟨cs₁, cs₂, hsp2⟩ := List.append_of_mem hl2'
        exact ⟨bs₁ ++ (true, k.1) :: cs₁, cs₂, by rw [hsplit, hsp2]; simp [List.append_assoc],
          List.mem_append_left _ hu1⟩

/-- For a prenex QBF `P` and universal literal `l`, `outerClauseQBF P l D` is a subset of
`outerClauseDQBFUniv P.toDQBFPrefix l D`. -/
theorem outerClauseQBF_subset_dqbfUniv [DecidableEq V] (P : PrenexPrefix V) (l : Literal V)
    (D : Clause V) (hD : ∀ k ∈ D, k.1 ∈ P.toDQBFPrefix.allVars) :
    outerClauseQBF P l D ⊆ outerClauseDQBFUniv P.toDQBFPrefix l D := by
  intro k hk
  obtain ⟨hkD, hcond⟩ := List.mem_filter.1 hk
  simp only [decide_eq_true_eq] at hcond
  obtain ⟨hlev, hne⟩ := hcond
  refine List.mem_filter.2 ⟨hkD, decide_eq_true ?_⟩
  have hT_mem : ∀ w : V, (false, w) ∈ P.binders → w ≠ l.1 → qbfLevel P w ≤ qbfLevel P l.1 →
      w ∈ outerUnivSet P.toDQBFPrefix l.1 := fun w hw hwn hwl => by
    refine Finset.mem_filter.2 ⟨(P.mem_univVars_iff w).2 hw, hwn, fun x hx => ?_⟩
    obtain ⟨hxE, hlx⟩ := Finset.mem_filter.1 hx
    have hxE' : (true, x) ∈ P.binders := (P.mem_existVars_iff x).1 hxE
    rw [prenex_mem_deps_iff P hxE'] at hlx ⊢
    obtain ⟨bs₁, bs₂, hsplit, hl1⟩ := hlx
    refine ⟨bs₁, bs₂, hsplit, ?_⟩
    have hw_mem : (false, w) ∈ bs₁ ++ (true, x) :: bs₂ := hsplit ▸ hw
    rcases List.mem_append.1 hw_mem with h | h
    · exact h
    · rcases List.mem_cons.1 h with heq | h2
      · cases heq
      · exfalso
        have h1 : qbfLevel P l.1 < qbfLevel P x := by
          simpa [qbfLevel, hsplit] using
            qbfBlockIdxAux_strict_of_opp none 0 bs₁ bs₂ false l.1 x
              (by simpa [hsplit] using P.nodup) hl1
        obtain ⟨cs₁, cs₂, hsp2⟩ := List.append_of_mem h2
        have hfull : P.binders = (bs₁ ++ [(true, x)] ++ cs₁) ++ (false, w) :: cs₂ := by
          rw [hsplit, hsp2]; simp [List.append_assoc]
        have h2' : qbfLevel P x < qbfLevel P w := by
          simpa [qbfLevel, hfull] using
            qbfBlockIdxAux_strict_of_opp none 0 (bs₁ ++ [(true, x)] ++ cs₁) cs₂
              true x w (by simpa [hfull] using P.nodup) (by simp)
        omega
  rcases Finset.mem_union.1 (hD k hkD) with hkU | hkE
  · exact Or.inr ⟨hkU, hT_mem k.1 ((P.mem_univVars_iff k.1).1 hkU) hne hlev⟩
  · left
    refine ⟨hkE, fun u hu => ?_⟩
    have hkE' : (true, k.1) ∈ P.binders := (P.mem_existVars_iff k.1).1 hkE
    rw [prenex_mem_deps_iff P hkE'] at hu
    obtain ⟨bs₁, bs₂, hsplit, hu1⟩ := hu
    have huU : (false, u) ∈ P.binders := hsplit ▸ List.mem_append_left _ hu1
    have hlt : qbfLevel P u < qbfLevel P k.1 := by
      simpa [qbfLevel, hsplit] using
        qbfBlockIdxAux_strict_of_opp none 0 bs₁ bs₂ false u k.1
          (by simpa [hsplit] using P.nodup) hu1
    have hune : u ≠ l.1 := fun h => by subst h; omega
    exact hT_mem u huU hune (by omega)

/-! ### 3. Definition 6 (`mainlncs.tex:1141`): Resolution-Path Fixpoints `rpathL` and `rpathC` -/

/-- One iteration step of Definition 6 (`mainlncs.tex:1150`): for every `D ∈ φ` containing `¬p`
with `p ∈ L`, add `D` to `Cset` and add `{q ∈ D | q ≠ ¬p, var(q) ∈ S}` to `L`. -/
def rpathStep [DecidableEq V] (φ : CNF V) (S : Finset V)
    (st : Finset (Literal V) × List (Clause V)) :
    Finset (Literal V) × List (Clause V) :=
  let L := st.1
  let Cset := st.2
  let added := φ.filter fun D => decide (∃ p ∈ L, p.negate ∈ D)
  let L' := added.foldr (fun D acc =>
    (D.filter fun q => decide (q.1 ∈ S ∧ ∃ p ∈ L, p.negate ∈ D ∧ q ≠ p.negate)).toFinset ∪ acc) L
  (L', (Cset ++ added).dedup)

/-- Initial state of Definition 6 (`mainlncs.tex:1147`). -/
def rpathInit [DecidableEq V] (χ : List (Clause V)) (S : Finset V) :
    Finset (Literal V) × List (Clause V) :=
  let L₀ := χ.foldr (fun C acc => (C.filter fun l => decide (l.1 ∈ S)).toFinset ∪ acc) ∅
  (L₀, χ.dedup)

/-- Iterate `rpathStep` `n` times starting from `rpathInit χ S`. -/
def rpathIter [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V) :
    ℕ → Finset (Literal V) × List (Clause V)
  | 0 => rpathInit χ S
  | n + 1 => rpathStep φ S (rpathIter φ χ S n)

/-- Fixpoint state `(rpathL, rpathC)` reached within `(χ ++ φ).flatMap id |>.length + 2` steps. -/
def rpathState [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V) :
    Finset (Literal V) × List (Clause V) :=
  rpathIter φ χ S (((χ ++ φ).flatMap id).length + 2)

/-- `path_l(φ, χ, S)` (`mainlncs.tex:1143`). -/
def rpathL [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V) : Finset (Literal V) :=
  (rpathState φ χ S).1

/-- `path_c(φ, χ, S)` (`mainlncs.tex:1143`). -/
def rpathC [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V) : List (Clause V) :=
  (rpathState φ χ S).2

private theorem rpathStep_mono_L [DecidableEq V] (φ : CNF V) (S : Finset V)
    (st : Finset (Literal V) × List (Clause V)) : st.1 ⊆ (rpathStep φ S st).1 := by
  dsimp only [rpathStep]
  generalize φ.filter _ = xs
  induction xs with
  | nil => exact Finset.Subset.refl _
  | cons D rest ih => exact ih.trans Finset.subset_union_right

private theorem rpathStep_mono_C [DecidableEq V] (φ : CNF V) (S : Finset V)
    (st : Finset (Literal V) × List (Clause V)) : st.2 ⊆ (rpathStep φ S st).2 := by
  intro C hC
  exact List.mem_dedup.2 (List.mem_append_left _ hC)

private theorem rpathStep_L_iff [DecidableEq V] (φ : CNF V) (S : Finset V)
    (st : Finset (Literal V) × List (Clause V)) (q : Literal V) :
    q ∈ (rpathStep φ S st).1 ↔
      q ∈ st.1 ∨ ∃ D ∈ φ, q ∈ D ∧ q.1 ∈ S ∧ ∃ p ∈ st.1, p.negate ∈ D ∧ q ≠ p.negate := by
  have hfold : ∀ (xs : List (Clause V)) (base : Finset (Literal V)),
      q ∈ xs.foldr (fun D acc =>
        (D.filter fun r =>
          decide (r.1 ∈ S ∧ ∃ p ∈ st.1, p.negate ∈ D ∧ r ≠ p.negate)).toFinset ∪ acc) base ↔
      q ∈ base ∨ ∃ D ∈ xs, q ∈ D ∧ q.1 ∈ S ∧ ∃ p ∈ st.1, p.negate ∈ D ∧ q ≠ p.negate := by
    intro xs base
    induction xs with
    | nil => simp
    | cons D rest ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, ih, List.mem_cons]
      constructor
      · rintro (⟨hqD, hqS, p, hp, hpn, hne⟩ | hbase | ⟨D', hD', hrest⟩)
        · exact Or.inr ⟨D, Or.inl rfl, hqD, hqS, p, hp, hpn, hne⟩
        · exact Or.inl hbase
        · exact Or.inr ⟨D', Or.inr hD', hrest⟩
      · rintro (hbase | ⟨D', rfl | hD', hqD, hqS, p, hp, hpn, hne⟩)
        · exact Or.inr (Or.inl hbase)
        · exact Or.inl ⟨hqD, hqS, p, hp, hpn, hne⟩
        · exact Or.inr (Or.inr ⟨D', hD', hqD, hqS, p, hp, hpn, hne⟩)
  dsimp only [rpathStep]
  rw [hfold]
  constructor
  · rintro (h | ⟨D, hD, hqD, hqS, p, hp, hpn, hne⟩)
    · exact Or.inl h
    · exact Or.inr ⟨D, (List.mem_filter.1 hD).1, hqD, hqS, p, hp, hpn, hne⟩
  · rintro (h | ⟨D, hD, hqD, hqS, p, hp, hpn, hne⟩)
    · exact Or.inl h
    · exact Or.inr ⟨D, List.mem_filter.2 ⟨hD, decide_eq_true ⟨p, hp, hpn⟩⟩,
        hqD, hqS, p, hp, hpn, hne⟩

private theorem rpathStep_C_iff [DecidableEq V] (φ : CNF V) (S : Finset V)
    (st : Finset (Literal V) × List (Clause V)) (D : Clause V) :
    D ∈ (rpathStep φ S st).2 ↔ D ∈ st.2 ∨ (D ∈ φ ∧ ∃ p ∈ st.1, p.negate ∈ D) := by
  simp [rpathStep, List.mem_dedup]

private theorem rpathInit_L_iff [DecidableEq V] (χ : List (Clause V)) (S : Finset V)
    (q : Literal V) :
    q ∈ (rpathInit χ S).1 ↔ ∃ C ∈ χ, q ∈ C ∧ q.1 ∈ S := by
  dsimp only [rpathInit]
  induction χ with
  | nil => simp
  | cons C rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨hqC, hqS⟩ | ⟨D, hD, hqD, hqS⟩)
      · exact ⟨C, Or.inl rfl, hqC, hqS⟩
      · exact ⟨D, Or.inr hD, hqD, hqS⟩
    · rintro ⟨D, rfl | hD, hqD, hqS⟩
      · exact Or.inl ⟨hqD, hqS⟩
      · exact Or.inr ⟨D, hD, hqD, hqS⟩

private theorem rpathIter_L_subset_allLits [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V)
    (n : ℕ) : (rpathIter φ χ S n).1 ⊆ ((χ ++ φ).flatMap id).toFinset := by
  induction n with
  | zero =>
    intro q hq
    obtain ⟨C, hC, hqC, _⟩ := (rpathInit_L_iff χ S q).1 hq
    exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨C, List.mem_append_left _ hC, hqC⟩)
  | succ n ih =>
    intro q hq
    rcases (rpathStep_L_iff φ S _ q).1 hq with h | ⟨D, hD, hqD, _⟩
    · exact ih h
    · exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨D, List.mem_append_right _ hD, hqD⟩)

private theorem rpathIter_L_mono [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V)
    {m n : ℕ} (h : m ≤ n) : (rpathIter φ χ S m).1 ⊆ (rpathIter φ χ S n).1 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (rpathStep_mono_L φ S _)

private theorem rpathIter_C_mono [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V)
    {m n : ℕ} (h : m ≤ n) : (rpathIter φ χ S m).2 ⊆ (rpathIter φ χ S n).2 := by
  induction h with
  | refl => exact fun _ x => x
  | step _ ih => exact List.Subset.trans ih (rpathStep_mono_C φ S _)

private theorem rpathIter_L_stable [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V)
    {k : ℕ} (hk : (rpathIter φ χ S (k + 1)).1 = (rpathIter φ χ S k).1) :
    ∀ m, (rpathIter φ χ S (k + m)).1 = (rpathIter φ χ S k).1 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    ext q
    rw [show k + (m + 1) = (k + m) + 1 by omega, rpathIter, rpathStep_L_iff, ih]
    have := Finset.ext_iff.1 hk q
    rw [rpathIter, rpathStep_L_iff] at this
    exact this

private theorem rpathIter_stabilizes [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V) :
    ∃ k ≤ ((χ ++ φ).flatMap id).length,
      (rpathIter φ χ S (k + 1)).1 = (rpathIter φ χ S k).1 := by
  by_contra hno
  push Not at hno
  have hcard : ∀ n ≤ ((χ ++ φ).flatMap id).length + 1, n ≤ (rpathIter φ χ S n).1.card := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hne : (rpathIter φ χ S (n + 1)).1 ≠ (rpathIter φ χ S n).1 := hno n (by omega)
      have hsub : (rpathIter φ χ S n).1 ⊆ (rpathIter φ χ S (n + 1)).1 :=
        rpathStep_mono_L φ S _
      have hssub : (rpathIter φ χ S n).1 ⊂ (rpathIter φ χ S (n + 1)).1 :=
        Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne.symm⟩
      have hlt : (rpathIter φ χ S n).1.card < (rpathIter φ χ S (n + 1)).1.card :=
        Finset.card_lt_card hssub
      have := ih (by omega)
      omega
  have h1 := hcard (((χ ++ φ).flatMap id).length + 1) le_rfl
  have h2 : (rpathIter φ χ S (((χ ++ φ).flatMap id).length + 1)).1.card ≤
      ((χ ++ φ).flatMap id).toFinset.card :=
    Finset.card_le_card (rpathIter_L_subset_allLits φ χ S _)
  have h3 : ((χ ++ φ).flatMap id).toFinset.card ≤ ((χ ++ φ).flatMap id).length :=
    List.toFinset_card_le _
  omega

/-- Fixpoint property of `rpathL` and `rpathC` (Definition 6, `mainlncs.tex:1151`):
(1) `χ ⊆ rpathC`, (2) `S`-literals of `χ` lie in `rpathL`, (3) `rpathL` and `rpathC` are closed
under resolution steps through `φ`, and (4) every literal in `rpathL` has variable in `S`. -/
theorem rpath_fixpoint [DecidableEq V] (φ χ : List (Clause V)) (S : Finset V) :
    (∀ C ∈ χ, C ∈ rpathC φ χ S) ∧
    (∀ C ∈ χ, ∀ l ∈ C, l.1 ∈ S → l ∈ rpathL φ χ S) ∧
    (∀ p ∈ rpathL φ χ S, ∀ D ∈ φ, p.negate ∈ D →
      D ∈ rpathC φ χ S ∧ ∀ q ∈ D, q ≠ p.negate → q.1 ∈ S → q ∈ rpathL φ χ S) ∧
    (∀ l ∈ rpathL φ χ S, l.1 ∈ S) ∧
    (∀ D ∈ rpathC φ χ S, D ∈ χ ∨ D ∈ φ) := by
  obtain ⟨k, hk_le, hk_eq⟩ := rpathIter_stabilizes φ χ S
  set N := ((χ ++ φ).flatMap id).length + 2
  have hL_eq : rpathL φ χ S = (rpathIter φ χ S k).1 := by
    have hdiff : N = k + (N - k) := by omega
    rw [rpathL, rpathState]
    change (rpathIter φ χ S N).1 = (rpathIter φ χ S k).1
    rw [hdiff]
    exact rpathIter_L_stable φ χ S hk_eq (N - k)
  have hL_prev : (rpathIter φ χ S (N - 1)).1 = rpathL φ χ S := by
    have hdiff : N - 1 = k + (N - 1 - k) := by omega
    rw [hL_eq, hdiff]
    exact rpathIter_L_stable φ χ S hk_eq (N - 1 - k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    exact rpathIter_C_mono φ χ S (Nat.zero_le N) (List.mem_dedup.2 hC)
  · intro C hC l hl hlS
    exact rpathIter_L_mono φ χ S (Nat.zero_le N) ((rpathInit_L_iff χ S l).2 ⟨C, hC, hl, hlS⟩)
  · intro p hp D hD hpn
    have hN1 : N = (N - 1) + 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [rpathC, rpathState]
      change D ∈ (rpathIter φ χ S N).2
      rw [hN1, rpathIter, rpathStep_C_iff]
      exact Or.inr ⟨hD, p, hL_prev.symm ▸ hp, hpn⟩
    · intro q hqD hqne hqS
      have h1 : q ∈ (rpathIter φ χ S (k + 1)).1 := by
        rw [rpathIter, rpathStep_L_iff]
        exact Or.inr ⟨D, hD, hqD, hqS, p, hL_eq ▸ hp, hpn, hqne⟩
      rwa [hL_eq, ← hk_eq]
  · intro l hl
    have hinv : ∀ n, ∀ r ∈ (rpathIter φ χ S n).1, r.1 ∈ S := by
      intro n
      induction n with
      | zero =>
        intro r hr
        exact ((rpathInit_L_iff χ S r).1 hr).choose_spec.2.2
      | succ n ih =>
        intro r hr
        rcases (rpathStep_L_iff φ S _ r).1 hr with h | ⟨_, _, _, hrS, _⟩
        · exact ih r h
        · exact hrS
    exact hinv N l hl
  · intro D hD
    have hinv : ∀ n, ∀ E ∈ (rpathIter φ χ S n).2, E ∈ χ ∨ E ∈ φ := by
      intro n
      induction n with
      | zero => intro E hE; exact Or.inl (List.mem_dedup.1 hE)
      | succ n ih =>
        intro E hE
        rcases (rpathStep_C_iff φ S _ E).1 hE with h | ⟨hEφ, _⟩
        · exact ih E h
        · exact Or.inr hEφ
    exact hinv N D hD

/-- Induction principle for `rpathL` and `rpathC`: any predicate on literals and clauses that holds
on `rpathInit χ S` and is preserved by `rpathStep φ S` holds on `rpathL`/`rpathC`. -/
theorem rpath_induction [DecidableEq V] {φ χ : List (Clause V)} {S : Finset V}
    (PL : Literal V → Prop) (PC : Clause V → Prop)
    (hinitL : ∀ C ∈ χ, ∀ l ∈ C, l.1 ∈ S → PL l)
    (hinitC : ∀ C ∈ χ, PC C)
    (hstepL : ∀ D ∈ φ, ∀ p, PL p → p.negate ∈ D → ∀ q ∈ D, q ≠ p.negate → q.1 ∈ S → PL q)
    (hstepC : ∀ D ∈ φ, ∀ p, PL p → p.negate ∈ D → PC D) :
    (∀ l ∈ rpathL φ χ S, PL l) ∧ (∀ D ∈ rpathC φ χ S, PC D) := by
  have hinv : ∀ n, (∀ l ∈ (rpathIter φ χ S n).1, PL l) ∧ (∀ D ∈ (rpathIter φ χ S n).2, PC D) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun l hl => ?_, fun D hD => hinitC D (List.mem_dedup.1 hD)⟩
      obtain ⟨C, hC, hlC, hlS⟩ := (rpathInit_L_iff χ S l).1 hl
      exact hinitL C hC l hlC hlS
    | succ n ih =>
      refine ⟨fun l hl => ?_, fun D hD => ?_⟩
      · rcases (rpathStep_L_iff φ S _ l).1 hl with h | ⟨D, hD, hlD, hlS, p, hp, hpn, hne⟩
        · exact ih.1 l h
        · exact hstepL D hD p (ih.1 p hp) hpn l hlD hne hlS
      · rcases (rpathStep_C_iff φ S _ D).1 hD with h | ⟨hDφ, p, hp, hpn⟩
        · exact ih.2 D h
        · exact hstepC D hDφ p (ih.1 p hp) hpn
  exact hinv _

/-- Monotonicity of `rpathL` and `rpathC` in `φ` and `χ`. -/
theorem rpath_mono [DecidableEq V] {φ₁ φ₂ χ₁ χ₂ : List (Clause V)} {S : Finset V}
    (hφ : ∀ D ∈ φ₁, D ∈ φ₂) (hχ : ∀ C ∈ χ₁, C ∈ χ₂) :
    (∀ l ∈ rpathL φ₁ χ₁ S, l ∈ rpathL φ₂ χ₂ S) ∧
    (∀ D ∈ rpathC φ₁ χ₁ S, D ∈ rpathC φ₂ χ₂ S) := by
  have hfp := rpath_fixpoint φ₂ χ₂ S
  exact rpath_induction (fun l => l ∈ rpathL φ₂ χ₂ S) (fun D => D ∈ rpathC φ₂ χ₂ S)
    (fun C hC l hl hlS => hfp.2.1 C (hχ C hC) l hl hlS)
    (fun C hC => hfp.1 C (hχ C hC))
    (fun D hD p hp hpn q hq hne hqS => (hfp.2.2.1 p hp D (hφ D hD) hpn).2 q hq hne hqS)
    (fun D hD p hp hpn => (hfp.2.2.1 p hp D (hφ D hD) hpn).1)

/-! ### 4. Refutational QRAT Proof System (Definitions 3–7, `mainlncs.tex:1080–1169`) -/

/-- A valid refutational **QRAT** derivation for false QBFs (`mainlncs.tex:1080–1169`), starting
from initial closed PCNF `(P₀, φ₀)` and transforming `(P, φ)` by `ATA`, `QRATA`, `QRATU`, `EUR`,
`DEL`, and prefix extension (`weakenPrefix`) until `[] ∈ φ`. -/
inductive QRATFalseProof [DecidableEq V] (P₀ : PrenexPrefix V) (φ₀ : CNF V) :
    PrenexPrefix V → CNF V → ℕ → Prop
  /-- Initial PCNF `(P₀, φ₀)`. -/
  | init : QRATFalseProof P₀ φ₀ P₀ φ₀ 0
  /-- `(ATA)` (`mainlncs.tex:1080`): add `C` when `φ ∧ ¬C ⊢₁ ⊥`. -/
  | ata {P φ s C} :
      QRATFalseProof P₀ φ₀ P φ s →
      (∀ l ∈ C, l.1 ∈ P.toDQBFPrefix.allVars) →
      UPRefutes (C.map (fun l => [l.negate]) ++ φ) →
      QRATFalseProof P₀ φ₀ P (C :: φ) (s + 1)
  /-- `(QRATA)` (`mainlncs.tex:1102`): add `C` containing existential literal `l` when
  `φ ∧ ¬C ∧ ¬O_D ⊢₁ ⊥` for every `D ∈ φ` with `¬l ∈ D`. -/
  | qrata {P φ s C l} :
      QRATFalseProof P₀ φ₀ P φ s →
      l ∈ C → (true, l.1) ∈ P.binders →
      (∀ k ∈ C, k.1 ∈ P.toDQBFPrefix.allVars) →
      (∀ D ∈ φ, l.negate ∈ D →
        UPRefutes (C.map (fun k => [k.negate]) ++
          (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ)) →
      QRATFalseProof P₀ φ₀ P (C :: φ) (s + 1)
  /-- `(QRATU)` (`mainlncs.tex:1129`): replace non-tautological `l :: C ∈ φ` (`¬l ∉ C`) by `C`
  when `l` is universal and `φ ∧ ¬C ∧ ¬O_D ⊢₁ ⊥` for every `D ∈ φ` with `¬l ∈ D`. -/
  | qratu {P φ s C l} :
      QRATFalseProof P₀ φ₀ P φ s →
      (l :: C) ∈ φ → (false, l.1) ∈ P.binders → l.negate ∉ C →
      (∀ D ∈ φ, l.negate ∈ D →
        UPRefutes (C.map (fun k => [k.negate]) ++
          (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ)) →
      QRATFalseProof P₀ φ₀ P (C :: φ.erase (l :: C)) (s + 1)
  /-- `(EUR)` (`mainlncs.tex:1155`): replace `l :: C ∈ φ` by `C` when `l` is universal and no
  clause in `rpathC (C :: φ.erase (l :: C)) [C] S` contains `¬l`. -/
  | eur {P φ s C l} :
      QRATFalseProof P₀ φ₀ P φ s →
      (l :: C) ∈ φ → (false, l.1) ∈ P.binders →
      (∀ D ∈ rpathC (C :: φ.erase (l :: C)) [C] (depExistVars P.toDQBFPrefix l.1),
        l.negate ∉ D) →
      QRATFalseProof P₀ φ₀ P (C :: φ.erase (l :: C)) (s + 1)
  /-- `(DEL)` (`mainlncs.tex:1169`): delete an arbitrary clause `C` from `φ`. -/
  | del {P φ s C} :
      QRATFalseProof P₀ φ₀ P φ s → C ∈ φ →
      QRATFalseProof P₀ φ₀ P (φ.erase C) (s + 1)
  /-- Prefix extension (`mainlncs.tex:1103, 1169`): insert a fresh variable `v` into `P`
  (preserving relative order of existing variables, i.e., `P.binders` is a sublist of `P'.binders`
  and any new variable does not appear in `φ`). -/
  | extendPrefix {P P' φ s} :
      QRATFalseProof P₀ φ₀ P φ s →
      P.binders.Sublist P'.binders →
      (∀ p ∈ P'.binders, p ∉ P.binders → ∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ p.2) →
      QRATFalseProof P₀ φ₀ P' φ (s + 1)

/-- `(P₀, φ₀)` is refutable in QRAT when the empty clause `[]` is derived. -/
def QRATFalseRefutes [DecidableEq V] (P₀ : PrenexPrefix V) (φ₀ : CNF V) : Prop :=
  ∃ P φ s, QRATFalseProof P₀ φ₀ P φ s ∧ [] ∈ φ

/-! ### 5. Lemma 4 (`lem:ATA`, `mainlncs.tex:1176`) -/

/-- **Lemma 4 (`lem:ATA`, `mainlncs.tex:1176`)**: if `φ ∧ ¬C ⊢₁ ⊥`, then `clauseToProp C` can be
derived from `φ` in `IndExtFrege + ∀red` in `O((cnfSize φ + |C| + 1)^3)` steps and
`O(cnfSize φ + |C| + 1)` max formula size. -/
theorem lem_ATA :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ₀ : List (Proposition ℕ)}
      {L₁ : List (Proposition ℕ)} {φ : CNF ℕ} {C : Clause ℕ},
      (∀ D ∈ φ, clauseToProp D ∈ L₁) →
      (∀ D ∈ φ, ∀ l ∈ D, l.1 ∈ pfx1.allVars) →
      (∀ l ∈ C, l.1 ∈ pfx1.allVars) →
      UPRefutes (C.map (fun l => [l.negate]) ++ φ) →
      ∃ L₂, IndExtGrows pfx0 φ₀ pfx1 L₁ pfx1 L₂
          (k * (cnfSize φ + C.length + 1) ^ 3) (B * (cnfSize φ + C.length + 1)) ∧
        clauseToProp C ∈ L₂ := by
  obtain ⟨kA, BA, hA⟩ := frege_of_ata (V := ℕ)
  refine ⟨kA, BA, fun {pfx0 pfx1 φ₀ L₁ φ C} hφL hφV hCV hup => ?_⟩
  have hup' : UPRefutes (φ ++ clauseNegUnits C) := hup.mono fun E hE => by
    rcases List.mem_append.1 hE with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
  have hFB := hA φ C hup'
  have hΔv : ∀ δ ∈ φ.map clauseToProp, propVars δ ⊆ pfx1.allVars := fun δ hδ v hv => by
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hδ
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset D hv))
    exact hφV D hD l hl
  have hCv : propVars (clauseToProp C) ⊆ pfx1.allVars := fun v hv => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
    exact hCV l hl
  exact IndExtGrows.of_fregeBounded
    (fun δ hδ => by obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hδ; exact hφL D hD)
    hΔv hCv hFB

/-! ### 7. Worked Example (`mainlncs.tex:1380–1437`) -/

/-- **Worked Example (`mainlncs.tex:1380–1437`)**: for the QBF `∃ x ∀ u ∃ y, z, a. ψ` with
`C ∨ u = u ∨ z` and `C₁..C₆`, verifies `S = {y, z, a}`, `χ₀ = {C ∨ u, C₁, …, C₅}` (`C₆ ∉ χ₀`),
`L = {y, ¬y, z, ¬z, a}` (`¬a ∉ L`), `O_{C₁} = {x}`, and `C₁ ∧ … ∧ C₆ ∧ ¬C ∧ ¬O_{C₁} ⊢₁ ⊥`. -/
theorem qrat_mixedred_example :
    -- Variable encoding: `x = 0, u = 1, y = 2, z = 3, a = 4`.
    let P : PrenexPrefix ℕ := {
      binders := [(true, 0), (false, 1), (true, 2), (true, 3), (true, 4)]
      nodup := by decide
    }
    let Cu : Clause ℕ := [(1, true), (3, true)]
    let C : Clause ℕ := [(3, true)]
    let C₁ : Clause ℕ := [(0, true), (1, false), (2, true), (3, false)]
    let C₂ : Clause ℕ := [(2, false), (3, true), (4, true)]
    let C₃ : Clause ℕ := [(0, true), (4, false)]
    let C₄ : Clause ℕ := [(0, true), (2, true), (3, true)]
    let C₅ : Clause ℕ := [(2, false), (3, false)]
    let C₆ : Clause ℕ := [(0, false), (1, false), (4, true)]
    let φ : CNF ℕ := [C₁, C₂, C₃, C₄, C₅, C₆]
    let ψ : CNF ℕ := Cu :: φ
    let S : Finset ℕ := depExistVars P.toDQBFPrefix 1
    S = {2, 3, 4} ∧
    Cu ∈ rpathC ψ [Cu] S ∧ C₁ ∈ rpathC ψ [Cu] S ∧ C₂ ∈ rpathC ψ [Cu] S ∧
    C₃ ∈ rpathC ψ [Cu] S ∧ C₄ ∈ rpathC ψ [Cu] S ∧ C₅ ∈ rpathC ψ [Cu] S ∧
    C₆ ∉ rpathC ψ [Cu] S ∧
    rpathL ψ [Cu] S = {(2, true), (2, false), (3, true), (3, false), (4, true)} ∧
    outerClauseQBF P (1, true) C₁ = [(0, true)] ∧
    UPRefutes (C.map (fun l => [l.negate]) ++
      (outerClauseQBF P (1, true) C₁).map (fun l => [l.negate]) ++ φ) := by
  intro P Cu C C₁ C₂ C₃ C₄ C₅ C₆ φ ψ S
  have hS : S = {2, 3, 4} := by
    ext v
    simp only [S, depExistVars, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvE, h1⟩
      have hvB : (true, v) ∈ P.binders := (P.mem_existVars_iff v).1 hvE
      rw [prenex_mem_deps_iff P hvB] at h1
      simp only [P, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and,
        Bool.true_eq_false, false_and, false_or] at hvB
      rcases hvB with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨bs₁, bs₂, hsp, h1b⟩ := h1
        cases bs₁ with
        | nil => simp at h1b
        | cons b bs₁' =>
          have htail := congrArg List.tail hsp
          simp only [List.cons_append, List.tail_cons, P] at htail
          have hmem : (true, 0) ∈
              ([(false, 1), (true, 2), (true, 3), (true, 4)] : List (Bool × ℕ)) := by
            rw [htail]; simp
          simp at hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨(P.mem_existVars_iff 2).2 (by simp [P]), (prenex_mem_deps_iff P (by simp [P])).2
          ⟨[(true, 0), (false, 1)], [(true, 3), (true, 4)], rfl, by simp⟩⟩
      · refine ⟨(P.mem_existVars_iff 3).2 (by simp [P]), (prenex_mem_deps_iff P (by simp [P])).2
          ⟨[(true, 0), (false, 1), (true, 2)], [(true, 4)], rfl, by simp⟩⟩
      · refine ⟨(P.mem_existVars_iff 4).2 (by simp [P]), (prenex_mem_deps_iff P (by simp [P])).2
          ⟨[(true, 0), (false, 1), (true, 2), (true, 3)], [], rfl, by simp⟩⟩
  have hO : outerClauseQBF P (1, true) C₁ = [(0, true)] := by decide
  refine ⟨hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hO, ?_⟩
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hO]; decide

/-! ### 8. Lemma 7 (`lem:spcases`, `mainlncs.tex:1446`): `QRATU` and `EUR` as Special Cases -/

/-- **Lemma 7 (QRATU case, `mainlncs.tex:1446`)**: any prenex `QRATU` step satisfies the DQBF
mixed-reduction preconditions of Lemma 6 on `P.toDQBFPrefix`. -/
theorem lem_spcases_qratu [DecidableEq V] {P : PrenexPrefix V} {φ : CNF V} {C : Clause V}
    {l : Literal V}
    (hφV : ∀ D ∈ φ, ∀ r ∈ D, r.1 ∈ P.toDQBFPrefix.allVars)
    (hQ : ∀ D ∈ φ, l.negate ∈ D →
      UPRefutes (C.map (fun r => [r.negate]) ++
        (outerClauseQBF P l D).map (fun r => [r.negate]) ++ φ)) :
    ∀ D ∈ rpathC ((l :: C) :: φ) [l :: C] (depExistVars P.toDQBFPrefix l.1),
      D ∈ φ → l.negate ∈ D →
      UPRefutes (C.map (fun r => [r.negate]) ++
        (outerClauseDQBFUniv P.toDQBFPrefix l D).map (fun r => [r.negate]) ++ φ) := by
  intro D _ hDφ hln
  have hsub := outerClauseQBF_subset_dqbfUniv P l D (hφV D hDφ)
  refine (hQ D hDφ hln).mono fun E hE => ?_
  simp only [List.mem_append, List.mem_map] at hE ⊢
  rcases hE with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | hEφ
  · exact Or.inl (Or.inl ⟨r, hr, rfl⟩)
  · exact Or.inl (Or.inr ⟨r, hsub hr, rfl⟩)
  · exact Or.inr hEφ

private theorem rpathC_cons_nonmem_subset [DecidableEq V] {φ : CNF V} {C : Clause V}
    {l : Literal V} {S : Finset V} (hl_not_S : l.1 ∉ S) :
    ∀ E ∈ rpathC ((l :: C) :: φ) [l :: C] S, E = l :: C ∨ E ∈ rpathC (C :: φ) [C] S := by
  obtain ⟨_, hfpL, hfpStep, hfpS, _⟩ := rpath_fixpoint (C :: φ) [C] S
  generalize rpathL (C :: φ) [C] S = L0 at hfpL hfpStep hfpS
  generalize rpathC (C :: φ) [C] S = C0 at hfpStep ⊢
  have hind := @rpath_induction V _ ((l :: C) :: φ) [l :: C] S
    (fun p => p ∈ L0) (fun E => E = l :: C ∨ E ∈ C0)
    (fun E hE r hr hrS => by
      have hEq : E = l :: C := List.mem_singleton.1 hE
      rw [hEq] at hr
      rcases List.mem_cons.1 hr with hrl | hrC
      · rw [hrl] at hrS; exact False.elim (hl_not_S hrS)
      · exact hfpL C List.mem_cons_self r hrC hrS)
    (fun E hE => Or.inl (List.mem_singleton.1 hE))
    (fun E hE p hp hpn q hq hne hqS => by
      rcases List.mem_cons.1 hE with hEl | hEφ
      · rw [hEl] at hpn hq
        have hpnC : p.negate ∈ C := by
          rcases List.mem_cons.1 hpn with heq | hC
          · exfalso
            have hpS := hfpS p hp
            have : p.1 = l.1 := by
              simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq
            exact hl_not_S (this ▸ hpS)
          · exact hC
        rcases List.mem_cons.1 hq with hql | hqC
        · rw [hql] at hqS; exact False.elim (hl_not_S hqS)
        · exact (hfpStep p hp C List.mem_cons_self hpnC).2 q hqC hne hqS
      · exact (hfpStep p hp E (List.mem_cons_of_mem _ hEφ) hpn).2 q hq hne hqS)
    (fun E hE p hp hpn => by
      rcases List.mem_cons.1 hE with hEl | hEφ
      · exact Or.inl hEl
      · exact Or.inr (hfpStep p hp E (List.mem_cons_of_mem _ hEφ) hpn).1)
  exact hind.2

/-- **Lemma 7 (EUR case, `mainlncs.tex:1446`)**: any prenex `EUR` step satisfies the DQBF
mixed-reduction preconditions of Lemma 6 vacuously, because no clause in `χ₀` contains `¬l`. -/
theorem lem_spcases_eur [DecidableEq V] {P : PrenexPrefix V} {φ : CNF V} {C : Clause V}
    {l : Literal V} (hl : (false, l.1) ∈ P.binders)
    (hEUR : ∀ D ∈ rpathC (C :: φ) [C] (depExistVars P.toDQBFPrefix l.1), l.negate ∉ D) :
    ∀ D ∈ rpathC ((l :: C) :: φ) [l :: C] (depExistVars P.toDQBFPrefix l.1),
      D ∈ φ → l.negate ∈ D →
      UPRefutes (C.map (fun r => [r.negate]) ++
        (outerClauseDQBFUniv P.toDQBFPrefix l D).map (fun r => [r.negate]) ++ φ) := by
  intro D hD _ hln
  exfalso
  have hl_not_S : l.1 ∉ depExistVars P.toDQBFPrefix l.1 := fun h =>
    Finset.disjoint_left.1 P.toDQBFPrefix.disjoint ((P.mem_univVars_iff l.1).2 hl)
      (Finset.mem_filter.1 h).1
  rcases rpathC_cons_nonmem_subset hl_not_S D hD with rfl | hDin
  · have hlnC : l.negate ∈ C := by
      rcases List.mem_cons.1 hln with heq | hC
      · rcases l with ⟨u, b⟩; cases b <;> simp [Std.Sat.Literal.negate] at heq
      · exact hC
    exact hEUR C ((rpath_fixpoint (C :: φ) [C] _).1 C List.mem_cons_self) hlnC
  · exact hEUR D hDin hln

end Papers.arxiv_2505_20069
