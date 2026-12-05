module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Baumgartner, Temur Kutsia,
   "Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison",
   arXiv:2509.25023, https://arxiv.org/abs/2509.25023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25023.Soundness

import Mathlib.Data.List.TakeDrop

/-!
# Equivariant Decomposition Plans for Completeness

This module provides the shared equivariant decomposition-plan infrastructure used by the
completeness proofs for `VNAU` (`Completeness.lean`, Theorem 3) and `VNAU_R` (`Rigid.lean`,
Section 5).

## Main definitions

- `IsAtomicPair`, `splitPairs`, `chopList`: atomic pair decomposition and length-guided list
  chopping along `≈_Δ`.
- `Plan`, `Plan.permAct`, `Plan.leafCount`, `Plan.Valid`: equivariant `VNAU` decomposition plans
  with tracked `Sol-T`/`Sol-H` leaf pairs.
- `Plan.buildHedge`, `Plan.buildHedgeList`, `Plan.WellTyped`, `Plan.WellTypedList`: instantiation
  of a plan (or list of plans) at a list of leaf suspensions.

## Main results

- `Plan.exists_valid_atomic`: every atomic hedge pair admits a valid decomposition plan.
- `Plan.valid_permAct`: equivariance of valid plans modulo `≈_Δ`.
- `Plan.buildHedge_permAct`, `Plan.buildHedge_apply_susp`: commutation of plan instantiation with
  atom permutations and variable-to-suspension substitutions.
- `Plan.valid_wellTyped_and_term`, `Plan.valid_fresh`: term-sortedness and freshness preservation
  for instantiated valid plans.
-/

public section

namespace Papers.arxiv_2509_25023

section CompletenessPlan

variable {Atom Func IVar HVar : Type*}

/-! ### Auxiliary permutation, freshness, and list-splitting lemmas -/

public theorem atomPerm_swap_conj [DecidableEq Atom] (ρ : AtomPerm Atom) (c a : Atom) :
    AtomPerm.swap (AtomPerm.apply ρ c) (AtomPerm.apply ρ a) * ρ = ρ * AtomPerm.swap c a := by
  apply Subtype.ext
  ext x
  simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
  change AtomPerm.apply (AtomPerm.swap (AtomPerm.apply ρ c) (AtomPerm.apply ρ a))
      (AtomPerm.apply ρ x) = AtomPerm.apply ρ (AtomPerm.apply (AtomPerm.swap c a) x)
  by_cases hxc : x = c
  · subst hxc; simp [AtomPerm.apply_swap_left]
  · by_cases hxa : x = a
    · subst hxa; simp [AtomPerm.apply_swap_right]
    · have h1 : AtomPerm.apply ρ x ≠ AtomPerm.apply ρ c := fun h ↦
        hxc (by simpa using congrArg (AtomPerm.apply ρ⁻¹) h)
      have h2 : AtomPerm.apply ρ x ≠ AtomPerm.apply ρ a := fun h ↦
        hxa (by simpa using congrArg (AtomPerm.apply ρ⁻¹) h)
      rw [AtomPerm.apply_swap_of_ne h1 h2, AtomPerm.apply_swap_of_ne hxc hxa]

public theorem atomPerm_apply_mem_of_isBasedOn {A : Finset Atom}
    {ρ : AtomPerm Atom} (hρ : AtomPerm.IsBasedOn A ρ) {a : Atom} (ha : a ∈ A) :
    AtomPerm.apply ρ a ∈ A := by
  classical
  by_cases hfix : AtomPerm.apply ρ a = a
  · rwa [hfix]
  · have hsupp : AtomPerm.apply ρ a ∈ AtomPerm.supp ρ :=
      AtomPerm.apply_mem_supp_iff.mpr (AtomPerm.mem_supp.mpr hfix)
    exact (AtomPerm.isBasedOn_iff.mp hρ) hsupp

public theorem freshTerm_swap_abs_body [DecidableEq Atom]
    {Δ : FreshCtx Atom IVar HVar} {a c d : Atom} {t : Term Atom Func IVar HVar}
    (hdc : d ≠ c) (hfc : FreshTerm Δ c (.abs a t)) (hfd : FreshTerm Δ d (.abs a t)) :
    FreshTerm Δ d (permActTerm (AtomPerm.swap c a) t) := by
  rw [freshTerm_permAct_iff, AtomPerm.swap_inv]
  by_cases hda : d = a
  · subst hda
    rw [AtomPerm.apply_swap_right]
    rcases (freshTerm_abs Δ c d t).mp hfc with hEq | hct
    · exact (hdc hEq.symm).elim
    · exact hct
  · rw [AtomPerm.apply_swap_of_ne hdc hda]
    rcases (freshTerm_abs Δ d a t).mp hfd with hEq | hdt
    · exact (hda hEq).elim
    · exact hdt

public theorem alphaEqTerm_abs_body_perm [DecidableEq Atom]
    {Δ : FreshCtx Atom IVar HVar} {ρ : AtomPerm Atom} {a a' c : Atom}
    {t t' : Term Atom Func IVar HVar}
    (hfc : FreshTerm Δ c (.abs a t))
    (heq : AlphaEqTerm Δ (permActTerm ρ (.abs a t)) (.abs a' t')) :
    AlphaEqTerm Δ (permActTerm ρ (permActTerm (AtomPerm.swap c a) t))
      (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) a') t') := by
  have hfc1 : FreshTerm Δ (AtomPerm.apply ρ c) (.abs (AtomPerm.apply ρ a) (permActTerm ρ t)) := by
    simpa [permActTerm_abs] using (freshTerm_permAct Δ ρ c (.abs a t)).mpr hfc
  have hfc2 : FreshTerm Δ (AtomPerm.apply ρ c) (.abs a' t') :=
    (freshTerm_iff_of_alphaEq heq _).mp (by simpa [permActTerm_abs] using hfc1)
  have h1 := alphaEqTerm_abs_rename hfc1
  have h2 := alphaEqTerm_symm (alphaEqTerm_abs_rename hfc2)
  have h3 : AlphaEqTerm Δ
      (.abs (AtomPerm.apply ρ c)
        (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) (AtomPerm.apply ρ a)) (permActTerm ρ t)))
      (.abs (AtomPerm.apply ρ c)
        (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) a') t')) :=
    alphaEqTerm_trans h1 (alphaEqTerm_trans (by simpa [permActTerm_abs] using heq) h2)
  have hbody : AlphaEqTerm Δ
      (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) (AtomPerm.apply ρ a)) (permActTerm ρ t))
      (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) a') t') :=
    (alphaEqTerm_abs_same Δ _ _ _).mp h3
  rw [← permActTerm_mul, atomPerm_swap_conj, permActTerm_mul] at hbody
  exact hbody

public theorem solTCond_permAct [DecidableEq Atom] {A : Finset Atom}
    {Δ : FreshCtx Atom IVar HVar} {ρ : AtomPerm Atom} (hρ : AtomPerm.IsBasedOn A ρ)
    {r₁ r₂ r₁' r₂' : HedgeElem Atom HVar (Term Atom Func IVar HVar)}
    (h1 : AlphaEqElem Δ (permActElem ρ r₁) r₁') (h2 : AlphaEqElem Δ (permActElem ρ r₂) r₂')
    (hcond : SolTCond A Δ r₁ r₂) : SolTCond A Δ r₁' r₂' := by
  have hpermSusp : ∀ u : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      (permActElem ρ u).isSuspension ↔ u.isSuspension := by
    intro u
    cases u with
    | hvar _ _ => simp
    | term t => cases t <;> simp
  have hhead_perm : ∀ {u v : HedgeElem Atom HVar (Term Atom Func IVar HVar)},
      headElem (permActElem ρ u) = headElem (permActElem ρ v) → headElem u = headElem v := by
    intro u v heq
    cases u with
    | hvar _ _ =>
      cases v with
      | hvar _ _ => simpa using heq
      | term t => cases t <;> simp at heq
    | term t =>
      cases v with
      | hvar _ _ => cases t <;> simp at heq
      | term s =>
        rw [permActElem_term, permActElem_term] at heq
        cases t <;> cases s <;>
          simp only [permActTerm_atom, permActTerm_ivar, permActTerm_abs, permActTerm_app,
            headElem_term, headTerm_atom, headTerm_ivar, headTerm_abs, headTerm_app,
            HeadSym.atom.injEq, HeadSym.ivar.injEq, HeadSym.func.injEq,
            reduceCtorEq] at heq ⊢
        · exact AtomPerm.apply_injective ρ heq
        · exact heq
        · exact heq
  rw [solTCond_iff] at hcond ⊢
  rcases hcond with ⟨hs₁, hs₂⟩ | hne | ⟨a, t₁, b, t₂, rfl, rfl, hno⟩
  · exact Or.inl ⟨(alphaEqElem_isSuspension h1).mp ((hpermSusp r₁).mpr hs₁),
      (alphaEqElem_isSuspension h2).mp ((hpermSusp r₂).mpr hs₂)⟩
  · refine Or.inr (Or.inl fun heq ↦ hne (hhead_perm ?_))
    rw [alphaEqElem_headElem h1, alphaEqElem_headElem h2, heq]
  · cases r₁' with
    | hvar _ _ => simp [permActElem_term] at h1
    | term u₁ =>
      cases r₂' with
      | hvar _ _ => simp [permActElem_term] at h2
      | term u₂ =>
        rw [permActElem_term, permActTerm_abs, alphaEqElem_term_term] at h1 h2
        rcases alphaEqTerm_eq_abs h1 with ⟨a', t₁', rfl, _, _⟩
        rcases alphaEqTerm_eq_abs h2 with ⟨b', t₂', rfl, _, _⟩
        refine Or.inr (Or.inr ⟨a', t₁', b', t₂', rfl, rfl, ?_⟩)
        intro c' hc'A ⟨hf1', hf2'⟩
        have hcA : AtomPerm.apply ρ⁻¹ c' ∈ A :=
          atomPerm_apply_mem_of_isBasedOn (AtomPerm.isBasedOn_inv hρ) hc'A
        have hf1p : FreshTerm Δ c' (permActTerm ρ (.abs a t₁)) :=
          (freshTerm_iff_of_alphaEq (by simpa [permActTerm_abs] using h1) c').mpr hf1'
        have hf2p : FreshTerm Δ c' (permActTerm ρ (.abs b t₂)) :=
          (freshTerm_iff_of_alphaEq (by simpa [permActTerm_abs] using h2) c').mpr hf2'
        rw [freshTerm_permAct_iff] at hf1p hf2p
        exact hno _ hcA ⟨hf1p, hf2p⟩

public theorem minFreshHedge_ofVar_exists [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (a : Atom) (π : AtomPerm Atom) (v : Var IVar HVar) :
    ∃ Γ₀, minFreshHedge (Func := Func) a (Hedge.ofVar π v) = some Γ₀ := by
  have hfr : FreshHedge ({(AtomPerm.apply π⁻¹ a, v)} : FreshCtx Atom IVar HVar) a
      (Hedge.ofVar (Func := Func) π v) := by
    cases v <;> simp
  rcases (freshHedge_iff_minFresh _ _ _).mp hfr with ⟨Γ₀, hmin, _⟩
  exact ⟨Γ₀, hmin⟩

public theorem mem_instCtx_of_ofVar [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {Γ : FreshCtx Atom IVar HVar} {θ : Subst Atom Func IVar HVar} {d : Atom}
    {v w : Var IVar HVar} {π : AtomPerm Atom}
    (hp : (d, v) ∈ Γ) (hθ : θ.applyVar v = Hedge.ofVar π w) :
    (AtomPerm.apply π⁻¹ d, w) ∈ instCtx Γ θ := by
  rcases minFreshHedge_ofVar_exists (Func := Func) d π w with ⟨Γ₀, hmin⟩
  have hfr0 : FreshHedge Γ₀ d (Hedge.ofVar (Func := Func) π w) :=
    (freshHedge_iff_minFresh Γ₀ d _).mpr ⟨Γ₀, hmin, Finset.Subset.refl _⟩
  have hmem0 : (AtomPerm.apply π⁻¹ d, w) ∈ Γ₀ := by
    cases w <;> simpa using hfr0
  exact mem_instCtx_iff.mpr ⟨(d, v), hp, Γ₀, by simpa [hθ] using hmin, hmem0⟩

/-! ### Atomic pair splitting and chopping along `≈_Δ` -/

/-- A pair of hedges `(s, q)` is atomic iff it has total length `1` or length `(1, 1)`. -/
public def IsAtomicPair (s q : Hedge Atom Func IVar HVar) : Prop :=
  s.length + q.length = 1 ∨ (s.length = 1 ∧ q.length = 1)

public theorem isAtomicPair_iff {s q : Hedge Atom Func IVar HVar} :
    IsAtomicPair s q ↔ s.length + q.length = 1 ∨ (s.length = 1 ∧ q.length = 1) := Iff.rfl

public theorem isAtomicPair_total_pos {s q : Hedge Atom Func IVar HVar}
    (h : IsAtomicPair s q) : 1 ≤ s.length + q.length := by
  rcases h with h1 | ⟨h1, h2⟩ <;> omega

/-- Splits a hedge pair `(s, q)` into atomic pairs whose concatenations recover `s` and `q`. -/
public def splitPairs :
    Hedge Atom Func IVar HVar → Hedge Atom Func IVar HVar →
      List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)
  | [], [] => []
  | r :: s, q :: t => ([r], [q]) :: splitPairs s t
  | r :: s, [] => ([r], []) :: splitPairs s []
  | [], q :: t => ([], [q]) :: splitPairs [] t

public theorem splitPairs_atomic (s q : Hedge Atom Func IVar HVar) :
    ∀ p ∈ splitPairs s q, IsAtomicPair p.1 p.2 := by
  match s, q with
  | [], [] => intro p hp; simp [splitPairs] at hp
  | r :: s, q :: t =>
    intro p hp; simp only [splitPairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inr ⟨rfl, rfl⟩
    · exact splitPairs_atomic s t p hp
  | r :: s, [] =>
    intro p hp; simp only [splitPairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl rfl
    · exact splitPairs_atomic s [] p hp
  | [], q :: t =>
    intro p hp; simp only [splitPairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl rfl
    · exact splitPairs_atomic [] t p hp

public theorem splitPairs_flatMap_fst (s q : Hedge Atom Func IVar HVar) :
    (splitPairs s q).flatMap Prod.fst = s := by
  match s, q with
  | [], [] => simp [splitPairs]
  | r :: s, q :: t => simp [splitPairs, splitPairs_flatMap_fst s t]
  | r :: s, [] => simp [splitPairs, splitPairs_flatMap_fst s []]
  | [], q :: t => simp [splitPairs, splitPairs_flatMap_fst [] t]

public theorem splitPairs_flatMap_snd (s q : Hedge Atom Func IVar HVar) :
    (splitPairs s q).flatMap Prod.snd = q := by
  match s, q with
  | [], [] => simp [splitPairs]
  | r :: s, q :: t => simp [splitPairs, splitPairs_flatMap_snd s t]
  | r :: s, [] => simp [splitPairs, splitPairs_flatMap_snd s []]
  | [], q :: t => simp [splitPairs, splitPairs_flatMap_snd [] t]

/-- Chops a list `h` into consecutive slices of lengths given by `ns`. -/
public def chopList {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | n :: ns, h => h.take n :: chopList ns (h.drop n)

@[simp] public theorem chopList_nil {α : Type*} (h : List α) : chopList [] h = [] := by
  rw [chopList]

@[simp] public theorem chopList_cons {α : Type*} (n : ℕ) (ns : List ℕ) (h : List α) :
    chopList (n :: ns) h = h.take n :: chopList ns (h.drop n) := by
  rw [chopList]

public theorem chopList_length {α : Type*} (ns : List ℕ) (h : List α) :
    (chopList ns h).length = ns.length := by
  induction ns generalizing h with
  | nil => simp
  | cons n ns ih => simp [ih]

public theorem alphaEqHedge_chop [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    (ls : List (Hedge Atom Func IVar HVar)) (h : Hedge Atom Func IVar HVar)
    (heq : AlphaEqHedge Δ (ls.flatMap id) h) :
    let hs := chopList (ls.map List.length) h
    hs.length = ls.length ∧
    hs.flatMap id = h ∧
    ∀ (i : ℕ) (hi : i < ls.length),
      (hs[i]'(by rw [chopList_length, List.length_map]; exact hi)).length = ls[i].length ∧
      AlphaEqHedge Δ ls[i] (hs[i]'(by rw [chopList_length, List.length_map]; exact hi)) := by
  induction ls generalizing h with
  | nil =>
    simp only [List.flatMap_nil] at heq
    have hnil : h = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heq).symm
    subst hnil; simp
  | cons l ls ih =>
    simp only [List.flatMap_cons, id_eq] at heq
    have hlen : h.length = l.length + (ls.flatMap id).length := by
      rw [← alphaEqHedge_length heq, List.length_append]
    have hsplit : h = h.take l.length ++ h.drop l.length := (List.take_append_drop _ _).symm
    have htakeLen : (h.take l.length).length = l.length := by rw [List.length_take]; omega
    rw [hsplit] at heq
    rcases (alphaEqHedge_append_iff (Δ := Δ) (s₁ := l) (s₂ := ls.flatMap id)
        (q₁ := h.take l.length) (q₂ := h.drop l.length) htakeLen.symm).mp heq with ⟨heqL, heqR⟩
    rcases ih (h.drop l.length) heqR with ⟨hlen', hflat', hidx'⟩
    refine ⟨by simp [hlen'], ?_, ?_⟩
    · simp only [chopList_cons, List.map_cons, List.flatMap_cons, id_eq]
      rw [hflat', List.take_append_drop]
    · intro i hi
      cases i with
      | zero => exact ⟨htakeLen, heqL⟩
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        exact hidx' j hi

public theorem flatMap_id_eq_flatMap_fst {α β : Type*} (ps : List (List α × β)) :
    (ps.map Prod.fst).flatMap id = ps.flatMap Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

public theorem flatMap_id_eq_flatMap_snd {α β : Type*} (ps : List (α × List β)) :
    (ps.map Prod.snd).flatMap id = ps.flatMap Prod.snd := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

/-! ### Equivariant atomic decomposition plans with tracked leaf pairs -/

/-- An equivariant decomposition plan recording the Phase-1 `VNAU` (or `VNAU_R`) rule choices for
an atomic hedge pair. -/
public inductive Plan (Atom Func : Type*)
  | triT (a : Atom)
  | decT (f : Func) (subs : List (Plan Atom Func))
  | absT (c : Atom) (sub : Plan Atom Func)
  | solT
  | solH

/-- Equivariant permutation action on decomposition plans. -/
public def Plan.permAct (ρ : AtomPerm Atom) : Plan Atom Func → Plan Atom Func
  | .triT a => .triT (AtomPerm.apply ρ a)
  | .decT f subs => .decT f (subs.map (Plan.permAct ρ))
  | .absT c sub => .absT (AtomPerm.apply ρ c) (sub.permAct ρ)
  | .solT => .solT
  | .solH => .solH

@[simp] public theorem Plan.permAct_triT (ρ : AtomPerm Atom) (a : Atom) :
    (Plan.triT (Func := Func) a).permAct ρ = .triT (AtomPerm.apply ρ a) := by
  rw [Plan.permAct]

@[simp] public theorem Plan.permAct_decT (ρ : AtomPerm Atom) (f : Func)
    (subs : List (Plan Atom Func)) :
    (Plan.decT f subs).permAct ρ = .decT f (subs.map (Plan.permAct ρ)) := by
  rw [Plan.permAct]

@[simp] public theorem Plan.permAct_absT (ρ : AtomPerm Atom) (c : Atom)
    (sub : Plan Atom Func) :
    (Plan.absT c sub).permAct ρ = .absT (AtomPerm.apply ρ c) (sub.permAct ρ) := by
  rw [Plan.permAct]

@[simp] public theorem Plan.permAct_solT (ρ : AtomPerm Atom) :
    (Plan.solT (Atom := Atom) (Func := Func)).permAct ρ = .solT := by
  rw [Plan.permAct]

@[simp] public theorem Plan.permAct_solH (ρ : AtomPerm Atom) :
    (Plan.solH (Atom := Atom) (Func := Func)).permAct ρ = .solH := by
  rw [Plan.permAct]

/-- Number of `Sol-T`/`Sol-H` leaves in a plan. -/
public def Plan.leafCount : Plan Atom Func → ℕ
  | .triT _ => 0
  | .decT _ subs => (subs.map Plan.leafCount).sum
  | .absT _ sub => sub.leafCount
  | .solT => 1
  | .solH => 1

@[simp] public theorem Plan.leafCount_triT (a : Atom) :
    (Plan.triT (Func := Func) a).leafCount = 0 := by
  rw [Plan.leafCount]

@[simp] public theorem Plan.leafCount_decT (f : Func) (subs : List (Plan Atom Func)) :
    (Plan.decT f subs).leafCount = (subs.map Plan.leafCount).sum := by
  rw [Plan.leafCount]

@[simp] public theorem Plan.leafCount_absT (c : Atom) (sub : Plan Atom Func) :
    (Plan.absT c sub).leafCount = sub.leafCount := by
  rw [Plan.leafCount]

@[simp] public theorem Plan.leafCount_solT :
    (Plan.solT (Atom := Atom) (Func := Func)).leafCount = 1 := by
  rw [Plan.leafCount]

@[simp] public theorem Plan.leafCount_solH :
    (Plan.solH (Atom := Atom) (Func := Func)).leafCount = 1 := by
  rw [Plan.leafCount]

public theorem Plan.leafCount_permAct (ρ : AtomPerm Atom) (p : Plan Atom Func) :
    (p.permAct ρ).leafCount = p.leafCount := by
  suffices h : ∀ n (p : Plan Atom Func), sizeOf p ≤ n → (p.permAct ρ).leafCount = p.leafCount from
    h _ p le_rfl
  intro n
  induction n with
  | zero => intro p hp; cases p <;> simp at hp
  | succ m ih =>
    intro p hp
    cases p with
    | triT _ => simp
    | absT _ sub => simpa using ih sub (by simp at hp; omega)
    | solT => simp
    | solH => simp
    | decT f subs =>
      simp only [Plan.permAct_decT, Plan.leafCount_decT, List.map_map]
      congr 1
      have hsub : ∀ s ∈ subs, sizeOf s ≤ m := by
        intro s hs
        have hlt := List.sizeOf_lt_of_mem hs
        simp at hp; omega
      clear hp
      induction subs with
      | nil => rfl
      | cons s ss ihs =>
        simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
        exact ⟨ih s (hsub s (by simp)), ihs (fun x hx ↦ hsub x (by simp [hx]))⟩

/-- Validity of a `Plan` for an atomic pair `(s, q)` together with the ordered list `ls` of
leaf `(lhs, rhs)` pairs created at its `Sol-T`/`Sol-H` leaves. -/
public inductive Plan.Valid [DecidableEq Atom] (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar) :
    Plan Atom Func → Hedge Atom Func IVar HVar → Hedge Atom Func IVar HVar →
      List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar) → Prop
  | triT (a : Atom) :
      Plan.Valid A Δ (.triT a) [.term (.atom a)] [.term (.atom a)] []
  | decT (f : Func) (subs : List (Plan Atom Func))
      (ps : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
      (lss : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
      (hlen : ps.length = subs.length)
      (hlss : lss.length = subs.length)
      (hatom : ∀ i (hi : i < subs.length),
        IsAtomicPair (ps[i]'(hlen ▸ hi)).1 (ps[i]'(hlen ▸ hi)).2)
      (hsub : ∀ i (hi : i < subs.length),
        Plan.Valid A Δ subs[i] (ps[i]'(hlen ▸ hi)).1 (ps[i]'(hlen ▸ hi)).2
          (lss[i]'(hlss ▸ hi))) :
      Plan.Valid A Δ (.decT f subs)
        [.term (.app f (ps.flatMap Prod.fst))]
        [.term (.app f (ps.flatMap Prod.snd))]
        (lss.flatMap id)
  | absT (a b c : Atom) (t₁ t₂ : Term Atom Func IVar HVar) (sub : Plan Atom Func)
      (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
      (hcA : c ∈ A)
      (hfc₁ : FreshTerm Δ c (.abs a t₁)) (hfc₂ : FreshTerm Δ c (.abs b t₂))
      (hsub : Plan.Valid A Δ sub
        [.term (permActTerm (AtomPerm.swap c a) t₁)]
        [.term (permActTerm (AtomPerm.swap c b) t₂)] ls) :
      Plan.Valid A Δ (.absT c sub) [.term (.abs a t₁)] [.term (.abs b t₂)] ls
  | solT (r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar))
      (hcond : SolTCond A Δ r₁ r₂) :
      Plan.Valid A Δ .solT [r₁] [r₂] [([r₁], [r₂])]
  | solH (s q : Hedge Atom Func IVar HVar) (hlen : s.length + q.length = 1) :
      Plan.Valid A Δ .solH s q [(s, q)]

public theorem Plan.Valid.length_eq [DecidableEq Atom] {A : Finset Atom}
    {Δ : FreshCtx Atom IVar HVar} {p : Plan Atom Func} {s q : Hedge Atom Func IVar HVar}
    {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    (hv : Plan.Valid A Δ p s q ls) : ls.length = p.leafCount := by
  induction hv with
  | triT _ => simp
  | absT _ _ _ _ _ _ _ _ _ _ _ ih => simpa using ih
  | solT _ _ _ => simp
  | solH _ _ _ => simp
  | decT f subs ps lss hlen hlss _ _ ih =>
    simp only [Plan.leafCount_decT, List.length_flatMap, id_eq]
    congr 1
    apply List.ext_getElem (by simp [hlss])
    intro i h1 h2
    simp only [List.getElem_map]
    exact ih i (by simpa using h2)

/-- Existence of a valid `Plan` (with leaf list) for every atomic pair `(s, q)`. -/
public theorem Plan.exists_valid_atomic [DecidableEq Atom] (A : Finset Atom)
    (Δ : FreshCtx Atom IVar HVar) :
    ∀ (s q : Hedge Atom Func IVar HVar), IsAtomicPair s q →
      ∃ (p : Plan Atom Func) (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)),
        Plan.Valid A Δ p s q ls := by
  intro s q
  suffices h : ∀ n (s q : Hedge Atom Func IVar HVar),
      funcAbsCountHedge s + funcAbsCountHedge q ≤ n → IsAtomicPair s q →
      ∃ p ls, Plan.Valid A Δ p s q ls from h _ s q le_rfl
  intro n
  induction n with
  | zero =>
    intro s q hn hatom
    rcases hatom with h1 | ⟨hs1, hq1⟩
    · exact ⟨.solH, [(s, q)], Plan.Valid.solH s q h1⟩
    · rcases s with _ | ⟨r₁, s'⟩; · simp at hs1
      rcases q with _ | ⟨r₂, q'⟩; · simp at hq1
      have hs0 : s' = [] := by simpa using hs1
      have hq0 : q' = [] := by simpa using hq1
      subst hs0; subst hq0
      by_cases hcond : SolTCond A Δ r₁ r₂
      · exact ⟨.solT, [([r₁], [r₂])], Plan.Valid.solT r₁ r₂ hcond⟩
      · simp only [solTCond_iff, not_or, not_and] at hcond
        rcases hcond with ⟨hnsusp, hheq, _⟩
        have hheq' : headElem r₁ = headElem r₂ := by by_contra h; exact hheq h
        cases r₁ with
        | hvar _ _ =>
          cases r₂ with
          | hvar _ _ => exact (hnsusp trivial trivial).elim
          | term t₂ => cases t₂ <;> simp at hheq'
        | term t₁ =>
          cases r₂ with
          | hvar _ _ => cases t₁ <;> simp at hheq'
          | term t₂ =>
            cases t₁ with
            | atom a₁ =>
              cases t₂ with
              | atom a₂ =>
                simp only [headElem_term, headTerm_atom, HeadSym.atom.injEq] at hheq'
                subst hheq'; exact ⟨.triT a₁, [], Plan.Valid.triT a₁⟩
              | _ => simp at hheq'
            | ivar _ _ =>
              cases t₂ with
              | ivar _ _ => exact (hnsusp trivial trivial).elim
              | _ => simp at hheq'
            | abs _ _ => simp at hn
            | app _ _ => simp at hn
  | succ m ih =>
    intro s q hn hatom
    rcases hatom with h1 | ⟨hs1, hq1⟩
    · exact ⟨.solH, [(s, q)], Plan.Valid.solH s q h1⟩
    · rcases s with _ | ⟨r₁, s'⟩; · simp at hs1
      rcases q with _ | ⟨r₂, q'⟩; · simp at hq1
      have hs0 : s' = [] := by simpa using hs1
      have hq0 : q' = [] := by simpa using hq1
      subst hs0; subst hq0
      by_cases hcond : SolTCond A Δ r₁ r₂
      · exact ⟨.solT, [([r₁], [r₂])], Plan.Valid.solT r₁ r₂ hcond⟩
      · simp only [solTCond_iff, not_or, not_and] at hcond
        rcases hcond with ⟨hnsusp, hheq, hnabs⟩
        have hheq' : headElem r₁ = headElem r₂ := by by_contra h; exact hheq h
        cases r₁ with
        | hvar _ _ =>
          cases r₂ with
          | hvar _ _ => exact (hnsusp trivial trivial).elim
          | term t₂ => cases t₂ <;> simp at hheq'
        | term t₁ =>
          cases r₂ with
          | hvar _ _ => cases t₁ <;> simp at hheq'
          | term t₂ =>
            cases t₁ with
            | atom a₁ =>
              cases t₂ with
              | atom a₂ =>
                simp only [headElem_term, headTerm_atom, HeadSym.atom.injEq] at hheq'
                subst hheq'; exact ⟨.triT a₁, [], Plan.Valid.triT a₁⟩
              | _ => simp at hheq'
            | ivar _ _ =>
              cases t₂ with
              | ivar _ _ => exact (hnsusp trivial trivial).elim
              | _ => simp at hheq'
            | abs a₁ u₁ =>
              cases t₂ with
              | abs a₂ u₂ =>
                push Not at hnabs
                rcases hnabs a₁ u₁ a₂ u₂ rfl rfl with ⟨c, hcA, hfc₁, hfc₂⟩
                have hlt : funcAbsCountHedge [.term (permActTerm (AtomPerm.swap c a₁) u₁)] +
                    funcAbsCountHedge [.term (permActTerm (AtomPerm.swap c a₂) u₂)] ≤ m := by
                  simp only [funcAbsCountHedge_cons, funcAbsCountElem_term, funcAbsCountTerm_abs,
                    funcAbsCountTerm_permAct, funcAbsCountHedge_nil] at hn ⊢
                  omega
                rcases ih _ _ hlt (Or.inr ⟨rfl, rfl⟩) with ⟨sub, ls, hsub⟩
                exact ⟨.absT c sub, ls, Plan.Valid.absT a₁ a₂ c u₁ u₂ sub ls hcA hfc₁ hfc₂ hsub⟩
              | _ => simp at hheq'
            | app f₁ s₁ =>
              cases t₂ with
              | app f₂ s₂ =>
                simp only [headElem_term, headTerm_app, HeadSym.func.injEq] at hheq'
                subst hheq'
                let ps := splitPairs s₁ s₂
                have hps_le : ∀ p ∈ ps,
                    funcAbsCountHedge p.1 + funcAbsCountHedge p.2 ≤ m := by
                  have hsum : ∀ (l : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
                      p, p ∈ l →
                      funcAbsCountHedge p.1 + funcAbsCountHedge p.2 ≤
                        funcAbsCountHedge (l.flatMap Prod.fst) +
                        funcAbsCountHedge (l.flatMap Prod.snd) := by
                    intro l p hp
                    induction l with
                    | nil => cases hp
                    | cons hd tl iht =>
                      simp only [List.flatMap_cons, funcAbsCountHedge_append]
                      rcases List.mem_cons.mp hp with rfl | htl
                      · omega
                      · have := iht htl; omega
                  intro p hp
                  have h1 := hsum ps p hp
                  rw [splitPairs_flatMap_fst, splitPairs_flatMap_snd] at h1
                  simp only [funcAbsCountHedge_cons, funcAbsCountElem_term, funcAbsCountTerm_app,
                    funcAbsCountHedge_nil] at hn
                  omega
                have hex : ∀ i : Fin ps.length,
                    ∃ p ls, Plan.Valid A Δ p ps[i.1].1 ps[i.1].2 ls := fun i ↦
                  ih _ _ (hps_le _ (List.getElem_mem i.2))
                    (splitPairs_atomic s₁ s₂ _ (List.getElem_mem i.2))
                classical
                let subs : List (Plan Atom Func) :=
                  (List.finRange ps.length).map fun i ↦ Classical.choose (hex i)
                let lss : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)) :=
                  (List.finRange ps.length).map fun i ↦
                    Classical.choose (Classical.choose_spec (hex i))
                have hlen : ps.length = subs.length := by simp [subs]
                have hlss : lss.length = subs.length := by simp [subs, lss]
                have hval : Plan.Valid A Δ (.decT f₁ subs)
                    [.term (.app f₁ (ps.flatMap Prod.fst))]
                    [.term (.app f₁ (ps.flatMap Prod.snd))] (lss.flatMap id) :=
                  Plan.Valid.decT f₁ subs ps lss hlen hlss
                    (fun i hi ↦ splitPairs_atomic s₁ s₂ _ (List.getElem_mem (hlen ▸ hi)))
                    (fun i hi ↦ by
                      have hsubi : subs[i] = Classical.choose (hex ⟨i, hlen ▸ hi⟩) := by
                        simp [subs]
                      have hlssi : lss[i]'(hlss ▸ hi) =
                          Classical.choose (Classical.choose_spec (hex ⟨i, hlen ▸ hi⟩)) := by
                        simp [lss]
                      rw [hsubi, hlssi]
                      exact Classical.choose_spec (Classical.choose_spec (hex ⟨i, hlen ▸ hi⟩)))
                rw [splitPairs_flatMap_fst, splitPairs_flatMap_snd] at hval
                exact ⟨.decT f₁ subs, lss.flatMap id, hval⟩
              | _ => simp at hheq'

private theorem permActHedge_flatMap_fst {α : Type*} (ρ : AtomPerm Atom)
    (ps : List (Hedge Atom Func IVar HVar × α)) :
    permActHedge ρ (ps.flatMap Prod.fst) =
      (ps.map fun p ↦ permActHedge ρ p.1).flatMap id := by
  induction ps with
  | nil => simp
  | cons hd tl ih => simp [ih]

private theorem permActHedge_flatMap_snd {α : Type*} (ρ : AtomPerm Atom)
    (ps : List (α × Hedge Atom Func IVar HVar)) :
    permActHedge ρ (ps.flatMap Prod.snd) =
      (ps.map fun p ↦ permActHedge ρ p.2).flatMap id := by
  induction ps with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-- Equivariance of `Plan.Valid` with leaf-by-leaf `ρ`-equivariance modulo `≈_Δ`. -/
public theorem Plan.valid_permAct [DecidableEq Atom] {A : Finset Atom}
    {Δ : FreshCtx Atom IVar HVar} {ρ : AtomPerm Atom} (hρ : AtomPerm.IsBasedOn A ρ)
    {p : Plan Atom Func} {s₁ q₁ s₂ q₂ : Hedge Atom Func IVar HVar}
    {ls₁ : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    (hv : Plan.Valid A Δ p s₁ q₁ ls₁)
    (heqL : AlphaEqHedge Δ (permActHedge ρ s₁) s₂)
    (heqR : AlphaEqHedge Δ (permActHedge ρ q₁) q₂) :
    ∃ (ls₂ : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
      (hlen : ls₂.length = ls₁.length),
      Plan.Valid A Δ (p.permAct ρ) s₂ q₂ ls₂ ∧
      ∀ k (hk : k < ls₁.length),
        AlphaEqHedge Δ (permActHedge ρ ls₁[k].1) (ls₂[k]'(by rw [hlen]; exact hk)).1 ∧
        AlphaEqHedge Δ (permActHedge ρ ls₁[k].2) (ls₂[k]'(by rw [hlen]; exact hk)).2 := by
  induction hv generalizing s₂ q₂ with
  | triT a =>
    rcases s₂ with _ | ⟨r₁, s₂'⟩; · simp at heqL
    rcases q₂ with _ | ⟨r₂, q₂'⟩; · simp at heqR
    simp only [permActHedge_cons, permActHedge_nil, alphaEqHedge_cons_cons] at heqL heqR
    have hs0 : s₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heqL.2).symm
    have hq0 : q₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heqR.2).symm
    subst hs0; subst hq0
    cases r₁ with
    | hvar _ _ => simp [permActElem_term] at heqL
    | term t₁ =>
      cases r₂ with
      | hvar _ _ => simp [permActElem_term] at heqR
      | term t₂ =>
        rw [permActElem_term, permActTerm_atom, alphaEqElem_term_term] at heqL heqR
        have ht₁ := alphaEqTerm_eq_atom heqL.1
        have ht₂ := alphaEqTerm_eq_atom heqR.1
        subst ht₁; subst ht₂
        exact ⟨[], rfl, by simpa using Plan.Valid.triT (AtomPerm.apply ρ a),
          fun k hk ↦ by cases hk⟩
  | decT f subs ps lss hlen hlss hatom _ ih =>
    rcases s₂ with _ | ⟨r₁, s₂'⟩; · simp at heqL
    rcases q₂ with _ | ⟨r₂, q₂'⟩; · simp at heqR
    simp only [permActHedge_cons, permActHedge_nil, alphaEqHedge_cons_cons] at heqL heqR
    have hs0 : s₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heqL.2).symm
    have hq0 : q₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heqR.2).symm
    subst hs0; subst hq0
    cases r₁ with
    | hvar _ _ => simp [permActElem_term] at heqL
    | term t₁ =>
      cases r₂ with
      | hvar _ _ => simp [permActElem_term] at heqR
      | term t₂ =>
        rw [permActElem_term, permActTerm_app, alphaEqElem_term_term] at heqL heqR
        rcases alphaEqTerm_eq_app heqL.1 with ⟨sL, rfl, heqL'⟩
        rcases alphaEqTerm_eq_app heqR.1 with ⟨sR, rfl, heqR'⟩
        rw [permActHedge_flatMap_fst] at heqL'
        rw [permActHedge_flatMap_snd] at heqR'
        rcases alphaEqHedge_chop _ _ heqL' with ⟨_, hflatL, hidxL⟩
        rcases alphaEqHedge_chop _ _ heqR' with ⟨_, hflatR, hidxR⟩
        let hsL := chopList ((ps.map fun p ↦ permActHedge ρ p.1).map List.length) sL
        let hsR := chopList ((ps.map fun p ↦ permActHedge ρ p.2).map List.length) sR
        let ps' := List.zip hsL hsR
        have hlen_ps' : ps'.length = (subs.map (Plan.permAct ρ)).length := by
          simp only [ps', List.length_zip, hsL, hsR, chopList_length, List.length_map, hlen,
            min_self]
        have hfst_ps' : ps'.flatMap Prod.fst = sL := by
          rw [← flatMap_id_eq_flatMap_fst,
            List.map_fst_zip (by simp [hsL, hsR, chopList_length])]; exact hflatL
        have hsnd_ps' : ps'.flatMap Prod.snd = sR := by
          rw [← flatMap_id_eq_flatMap_snd,
            List.map_snd_zip (by simp [hsL, hsR, chopList_length])]; exact hflatR
        have hex : ∀ i : Fin subs.length,
            ∃ (ls₂ : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
              (hlen₂ : ls₂.length = (lss[i.1]'(by rw [hlss]; exact i.2)).length),
              Plan.Valid A Δ (subs[i.1].permAct ρ)
                (ps'[i.1]'(by rw [hlen_ps', List.length_map]; exact i.2)).1
                (ps'[i.1]'(by rw [hlen_ps', List.length_map]; exact i.2)).2 ls₂ ∧
              ∀ k (hk : k < (lss[i.1]'(by rw [hlss]; exact i.2)).length),
                AlphaEqHedge Δ (permActHedge ρ (lss[i.1]'(by rw [hlss]; exact i.2))[k].1)
                  (ls₂[k]'(by rw [hlen₂]; exact hk)).1 ∧
                AlphaEqHedge Δ (permActHedge ρ (lss[i.1]'(by rw [hlss]; exact i.2))[k].2)
                  (ls₂[k]'(by rw [hlen₂]; exact hk)).2 := by
          intro i
          have hi_ps : i.1 < ps.length := by rw [hlen]; exact i.2
          have hzip : ps'[i.1]'(by rw [hlen_ps', List.length_map]; exact i.2) =
              (hsL[i.1]'(by simp [hsL, chopList_length, hi_ps]),
               hsR[i.1]'(by simp [hsR, chopList_length, hi_ps])) := List.getElem_zip
          rw [hzip]
          have hL_i : AlphaEqHedge Δ (permActHedge ρ (ps[i.1]'hi_ps).1)
              (hsL[i.1]'(by simp [hsL, chopList_length, hi_ps])) := by
            have := (hidxL i.1 (by simpa using hi_ps)).2
            simpa only [List.getElem_map] using this
          have hR_i : AlphaEqHedge Δ (permActHedge ρ (ps[i.1]'hi_ps).2)
              (hsR[i.1]'(by simp [hsR, chopList_length, hi_ps])) := by
            have := (hidxR i.1 (by simpa using hi_ps)).2
            simpa only [List.getElem_map] using this
          exact ih i.1 i.2 hL_i hR_i
        classical
        let lss' := (List.finRange subs.length).map fun i ↦ Classical.choose (hex i)
        have hlss' : lss'.length = (subs.map (Plan.permAct ρ)).length := by simp [lss']
        have hval : Plan.Valid A Δ (.decT f (subs.map (Plan.permAct ρ)))
            [.term (.app f (ps'.flatMap Prod.fst))]
            [.term (.app f (ps'.flatMap Prod.snd))] (lss'.flatMap id) :=
          Plan.Valid.decT f (subs.map (Plan.permAct ρ)) ps' lss' hlen_ps' hlss'
            (fun i hi ↦ by
              have hi' : i < subs.length := by simpa using hi
              have hi_ps : i < ps.length := by rw [hlen]; exact hi'
              have h1 := (hidxL i (by simpa using hi_ps)).1
              have h2 := (hidxR i (by simpa using hi_ps)).1
              simp only [List.getElem_map, length_permActHedge] at h1 h2
              have hzip : ps'[i]'(hlen_ps' ▸ hi) =
                  (hsL[i]'(by simp [hsL, chopList_length, hi_ps]),
                   hsR[i]'(by simp [hsR, chopList_length, hi_ps])) := List.getElem_zip
              rw [hzip]
              rw [isAtomicPair_iff, h1, h2]
              exact hatom i hi')
            (fun i hi ↦ by
              have hi' : i < subs.length := by simpa using hi
              have hlssi' : lss'[i]'(hlss' ▸ hi) = Classical.choose (hex ⟨i, hi'⟩) := by
                simp [lss']
              rw [hlssi']
              simpa [List.getElem_map] using
                (Classical.choose_spec (Classical.choose_spec (hex ⟨i, hi'⟩))).1)
        rw [hfst_ps', hsnd_ps'] at hval
        have hflat_eq :
            ∀ (a b : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))),
            (hab : a.length = b.length) →
            (∀ i (hi : i < a.length),
              ∃ (hli : (b[i]'(by rw [← hab]; exact hi)).length = a[i].length),
                ∀ k (hk : k < a[i].length),
                  AlphaEqHedge Δ (permActHedge ρ a[i][k].1)
                    ((b[i]'(by rw [← hab]; exact hi))[k]'(by rw [hli]; exact hk)).1 ∧
                  AlphaEqHedge Δ (permActHedge ρ a[i][k].2)
                    ((b[i]'(by rw [← hab]; exact hi))[k]'(by rw [hli]; exact hk)).2) →
            ∃ (hfl : (b.flatMap id).length = (a.flatMap id).length),
              ∀ k (hk : k < (a.flatMap id).length),
                AlphaEqHedge Δ (permActHedge ρ (a.flatMap id)[k].1)
                  ((b.flatMap id)[k]'(by rw [hfl]; exact hk)).1 ∧
                AlphaEqHedge Δ (permActHedge ρ (a.flatMap id)[k].2)
                  ((b.flatMap id)[k]'(by rw [hfl]; exact hk)).2 := by
          intro a
          induction a with
          | nil =>
            intro b hab _
            have hb : b = [] := List.eq_nil_of_length_eq_zero hab.symm
            subst hb; exact ⟨rfl, fun k hk ↦ by cases hk⟩
          | cons ah at_ iha =>
            intro b hab hpt
            rcases b with _ | ⟨bh, bt⟩; · simp at hab
            have hab' : at_.length = bt.length := by simpa using hab
            rcases hpt 0 (by simp) with ⟨h0len, h0pt⟩
            simp only [List.getElem_cons_zero] at h0len h0pt
            rcases iha bt hab' (fun i hi ↦ hpt (i + 1) (Nat.add_lt_add_right hi 1)) with
              ⟨htlen, htpt⟩
            have hfl_eq : ((bh :: bt).flatMap id).length = ((ah :: at_).flatMap id).length := by
              simp only [List.flatMap_cons, id_eq, List.length_append, h0len, htlen]
            refine ⟨hfl_eq, fun k hk ↦ ?_⟩
            by_cases hk0 : k < ah.length
            · have heq1 : ((ah :: at_).flatMap id)[k] = ah[k] := by
                simpa only [List.flatMap_cons, id_eq] using List.getElem_append_left hk0
              have heq2 : ((bh :: bt).flatMap id)[k]'(by rw [hfl_eq]; exact hk) =
                  bh[k]'(by rw [h0len]; exact hk0) := by
                simpa only [List.flatMap_cons, id_eq] using
                  List.getElem_append_left (by rw [h0len]; exact hk0)
              rw [heq1, heq2]
              exact h0pt k hk0
            · have hk_app : k < ah.length + (at_.flatMap id).length := by
                simpa only [List.flatMap_cons, id_eq, List.length_append] using hk
              have hk1 : k - ah.length < (at_.flatMap id).length := by omega
              have hge1 : ah.length ≤ k := Nat.le_of_not_lt hk0
              have hge2 : bh.length ≤ k := by rw [h0len]; exact hge1
              have heq1 : ((ah :: at_).flatMap id)[k] = (at_.flatMap id)[k - ah.length] := by
                simpa only [List.flatMap_cons, id_eq] using
                  List.getElem_append_right (as := ah) (bs := at_.flatMap id) hge1
              have heq2 : ((bh :: bt).flatMap id)[k]'(by rw [hfl_eq]; exact hk) =
                  (bt.flatMap id)[k - ah.length]'(by rw [htlen]; exact hk1) := by
                have h := List.getElem_append_right (as := bh) (bs := bt.flatMap id)
                  (i := k) (h₂ := by rw [List.length_append, h0len, htlen]; exact hk_app) hge2
                simpa only [List.flatMap_cons, id_eq, h0len] using h
              rw [heq1, heq2]
              exact htpt (k - ah.length) hk1
        rcases hflat_eq lss lss' (by simp [hlss, lss']) (fun i hi ↦ by
          have hi' : i < subs.length := by rw [← hlss]; exact hi
          have hlssi' : lss'[i]'(by simp [lss', hi']) = Classical.choose (hex ⟨i, hi'⟩) := by
            simp [lss']
          rcases Classical.choose_spec (hex ⟨i, hi'⟩) with ⟨hli, _, hpt'⟩
          refine ⟨by rw [hlssi']; exact hli, fun k hk ↦ ?_⟩
          simpa [hlssi'] using hpt' k hk) with ⟨hfl, hpt⟩
        exact ⟨lss'.flatMap id, hfl, by simpa using hval, hpt⟩
  | absT a b c t₁ t₂ sub ls hcA hfc₁ hfc₂ _ ih =>
    rcases s₂ with _ | ⟨r₁, s₂'⟩; · simp at heqL
    rcases q₂ with _ | ⟨r₂, q₂'⟩; · simp at heqR
    simp only [permActHedge_cons, permActHedge_nil, alphaEqHedge_cons_cons] at heqL heqR
    have hs0 : s₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heqL.2).symm
    have hq0 : q₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heqR.2).symm
    subst hs0; subst hq0
    cases r₁ with
    | hvar _ _ => simp [permActElem_term] at heqL
    | term u₁ =>
      cases r₂ with
      | hvar _ _ => simp [permActElem_term] at heqR
      | term u₂ =>
        rw [permActElem_term, permActTerm_abs, alphaEqElem_term_term] at heqL heqR
        rcases alphaEqTerm_eq_abs heqL.1 with ⟨a', t₁', rfl, _, _⟩
        rcases alphaEqTerm_eq_abs heqR.1 with ⟨b', t₂', rfl, _, _⟩
        have hc'A : AtomPerm.apply ρ c ∈ A := atomPerm_apply_mem_of_isBasedOn hρ hcA
        have heqL_abs : AlphaEqTerm Δ (permActTerm ρ (.abs a t₁)) (.abs a' t₁') := by
          simpa [permActTerm_abs] using heqL.1
        have heqR_abs : AlphaEqTerm Δ (permActTerm ρ (.abs b t₂)) (.abs b' t₂') := by
          simpa [permActTerm_abs] using heqR.1
        have hfc₁' : FreshTerm Δ (AtomPerm.apply ρ c) (.abs a' t₁') :=
          (freshTerm_iff_of_alphaEq heqL_abs _).mp ((freshTerm_permAct Δ ρ c _).mpr hfc₁)
        have hfc₂' : FreshTerm Δ (AtomPerm.apply ρ c) (.abs b' t₂') :=
          (freshTerm_iff_of_alphaEq heqR_abs _).mp ((freshTerm_permAct Δ ρ c _).mpr hfc₂)
        have hbodyL : AlphaEqHedge Δ
            (permActHedge ρ [.term (permActTerm (AtomPerm.swap c a) t₁)])
            [.term (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) a') t₁')] := by
          simpa [permActHedge_cons, permActElem_term] using
            alphaEqTerm_abs_body_perm hfc₁ heqL_abs
        have hbodyR : AlphaEqHedge Δ
            (permActHedge ρ [.term (permActTerm (AtomPerm.swap c b) t₂)])
            [.term (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) b') t₂')] := by
          simpa [permActHedge_cons, permActElem_term] using
            alphaEqTerm_abs_body_perm hfc₂ heqR_abs
        rcases ih hbodyL hbodyR with ⟨ls₂, hlen₂, hv₂, hpt₂⟩
        exact ⟨ls₂, hlen₂,
          (by
            simpa using Plan.Valid.absT a' b' (AtomPerm.apply ρ c) t₁' t₂'
              (sub.permAct ρ) ls₂ hc'A hfc₁' hfc₂' hv₂),
          hpt₂⟩
  | solT r₁ r₂ hcond =>
    rcases s₂ with _ | ⟨r₁', s₂'⟩; · simp at heqL
    rcases q₂ with _ | ⟨r₂', q₂'⟩; · simp at heqR
    simp only [permActHedge_cons, permActHedge_nil, alphaEqHedge_cons_cons] at heqL heqR
    have hs0 : s₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heqL.2).symm
    have hq0 : q₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length heqR.2).symm
    subst hs0; subst hq0
    refine ⟨[([r₁'], [r₂'])], rfl,
      by simpa using Plan.Valid.solT r₁' r₂' (solTCond_permAct hρ heqL.1 heqR.1 hcond),
      fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨by simpa using heqL.1, by simpa using heqR.1⟩
  | solH s q hlen =>
    have h1 : s₂.length = s.length := by rw [← alphaEqHedge_length heqL, length_permActHedge]
    have h2 : q₂.length = q.length := by rw [← alphaEqHedge_length heqR, length_permActHedge]
    refine ⟨[(s₂, q₂)], rfl, by simpa using Plan.Valid.solH s₂ q₂ (by omega), fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨heqL, heqR⟩

/-! ### Plan instantiation (`buildHedge`), well-typedness, substitution, and freshness -/

mutual
/-- Instantiates a decomposition plan at an ordered list of leaf suspensions. -/
public def Plan.buildHedge :
    Plan Atom Func → List (AtomPerm Atom × Var IVar HVar) → Hedge Atom Func IVar HVar
  | .triT a, _ => [.term (.atom a)]
  | .decT f subs, vs => [.term (.app f (Plan.buildHedgeList subs vs))]
  | .absT c sub, vs =>
    match Plan.buildHedge sub vs with
    | [.term t] => [.term (.abs c t)]
    | _ => []
  | .solT, (π, v) :: _ => Hedge.ofVar π v
  | .solT, [] => []
  | .solH, (π, v) :: _ => Hedge.ofVar π v
  | .solH, [] => []

/-- Instantiates a list of decomposition plans at an ordered list of leaf suspensions. -/
public def Plan.buildHedgeList :
    List (Plan Atom Func) → List (AtomPerm Atom × Var IVar HVar) → Hedge Atom Func IVar HVar
  | [], _ => []
  | p :: ps, vs =>
    Plan.buildHedge p (vs.take p.leafCount) ++
      Plan.buildHedgeList ps (vs.drop p.leafCount)
end

@[simp] public theorem Plan.buildHedge_triT (a : Atom)
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.buildHedge (Func := Func) (.triT a) vs = [.term (.atom a)] := by
  rw [Plan.buildHedge]

@[simp] public theorem Plan.buildHedge_decT (f : Func) (subs : List (Plan Atom Func))
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.buildHedge (.decT f subs) vs = [.term (.app f (Plan.buildHedgeList subs vs))] := by
  rw [Plan.buildHedge]

public theorem Plan.buildHedge_absT (c : Atom) (sub : Plan Atom Func)
    (vs : List (AtomPerm Atom × Var IVar HVar)) {t : Term Atom Func IVar HVar}
    (ht : Plan.buildHedge sub vs = [.term t]) :
    Plan.buildHedge (.absT c sub) vs = [.term (.abs c t)] := by
  simp [Plan.buildHedge, ht]

@[simp] public theorem Plan.buildHedge_solT_cons (π : AtomPerm Atom) (v : Var IVar HVar)
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.buildHedge (Func := Func) .solT ((π, v) :: vs) = Hedge.ofVar π v := by
  rw [Plan.buildHedge]

@[simp] public theorem Plan.buildHedge_solH_cons (π : AtomPerm Atom) (v : Var IVar HVar)
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.buildHedge (Func := Func) .solH ((π, v) :: vs) = Hedge.ofVar π v := by
  rw [Plan.buildHedge]

@[simp] public theorem Plan.buildHedgeList_nil (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.buildHedgeList (Atom := Atom) (Func := Func) [] vs = [] := by
  rw [Plan.buildHedgeList]

@[simp] public theorem Plan.buildHedgeList_cons (p : Plan Atom Func) (ps : List (Plan Atom Func))
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.buildHedgeList (p :: ps) vs =
      Plan.buildHedge p (vs.take p.leafCount) ++ Plan.buildHedgeList ps (vs.drop p.leafCount) := by
  rw [Plan.buildHedgeList]

mutual
/-- Every `absT` sub-plan produces a single term `[.term t]` at the given leaf suspensions. -/
public def Plan.WellTyped :
    Plan Atom Func → List (AtomPerm Atom × Var IVar HVar) → Prop
  | .triT _, _ => True
  | .decT _ subs, vs => Plan.WellTypedList subs vs
  | .absT _ sub, vs =>
    Plan.WellTyped sub vs ∧
      ∃ t : Term Atom Func IVar HVar, Plan.buildHedge sub vs = [.term t]
  | .solT, _ => True
  | .solH, _ => True

/-- Componentwise `Plan.WellTyped` for a list of plans. -/
public def Plan.WellTypedList :
    List (Plan Atom Func) → List (AtomPerm Atom × Var IVar HVar) → Prop
  | [], _ => True
  | p :: ps, vs =>
    Plan.WellTyped p (vs.take p.leafCount) ∧
      Plan.WellTypedList ps (vs.drop p.leafCount)
end

public theorem Plan.wellTyped_triT (a : Atom) (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.WellTyped (Func := Func) (.triT a) vs := trivial

public theorem Plan.wellTyped_solT (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.WellTyped (Atom := Atom) (Func := Func) .solT vs := trivial

public theorem Plan.wellTyped_solH (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.WellTyped (Atom := Atom) (Func := Func) .solH vs := trivial

public theorem Plan.wellTyped_decT_iff (f : Func) (subs : List (Plan Atom Func))
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.WellTyped (.decT f subs) vs ↔ Plan.WellTypedList subs vs := Iff.rfl

public theorem Plan.wellTyped_absT_iff (c : Atom) (sub : Plan Atom Func)
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.WellTyped (.absT c sub) vs ↔
      Plan.WellTyped sub vs ∧
        ∃ t : Term Atom Func IVar HVar, Plan.buildHedge sub vs = [.term t] := Iff.rfl

public theorem Plan.wellTypedList_nil (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.WellTypedList (Atom := Atom) (Func := Func) [] vs := trivial

public theorem Plan.wellTypedList_cons_iff (p : Plan Atom Func) (ps : List (Plan Atom Func))
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    Plan.WellTypedList (p :: ps) vs ↔
      Plan.WellTyped p (vs.take p.leafCount) ∧
        Plan.WellTypedList ps (vs.drop p.leafCount) := Iff.rfl

public theorem Plan.buildHedgeList_append (ps₁ ps₂ : List (Plan Atom Func))
    (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar))
    (h1 : vs₁.length = (ps₁.map Plan.leafCount).sum) :
    Plan.buildHedgeList (ps₁ ++ ps₂) (vs₁ ++ vs₂) =
      Plan.buildHedgeList ps₁ vs₁ ++ Plan.buildHedgeList ps₂ vs₂ := by
  induction ps₁ generalizing vs₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at h1
    have hv1 : vs₁ = [] := List.eq_nil_of_length_eq_zero h1
    subst hv1; rfl
  | cons p ps ih =>
    simp only [List.cons_append, Plan.buildHedgeList, List.map_cons, List.sum_cons] at h1 ⊢
    have hle : p.leafCount ≤ vs₁.length := by omega
    rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle,
      ih (vs₁.drop p.leafCount) (by rw [List.length_drop]; omega), List.append_assoc]

public theorem Plan.wellTypedList_append (ps₁ ps₂ : List (Plan Atom Func))
    (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar))
    (h1 : vs₁.length = (ps₁.map Plan.leafCount).sum) :
    Plan.WellTypedList (ps₁ ++ ps₂) (vs₁ ++ vs₂) ↔
      Plan.WellTypedList ps₁ vs₁ ∧ Plan.WellTypedList ps₂ vs₂ := by
  induction ps₁ generalizing vs₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at h1
    have hv1 : vs₁ = [] := List.eq_nil_of_length_eq_zero h1
    subst hv1
    simp [Plan.WellTypedList]
  | cons p ps ih =>
    simp only [List.cons_append, Plan.WellTypedList, List.map_cons, List.sum_cons] at h1 ⊢
    have hle : p.leafCount ≤ vs₁.length := by omega
    rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle,
      ih (vs₁.drop p.leafCount) (by rw [List.length_drop]; omega), and_assoc]

public theorem Plan.buildHedge_permAct (ρ : AtomPerm Atom) :
    (∀ (p : Plan Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)),
      permActHedge ρ (Plan.buildHedge p vs) =
        Plan.buildHedge (p.permAct ρ) (vs.map fun x ↦ (ρ * x.1, x.2))) ∧
    (∀ (ps : List (Plan Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)),
      permActHedge ρ (Plan.buildHedgeList ps vs) =
        Plan.buildHedgeList (ps.map (Plan.permAct ρ)) (vs.map fun x ↦ (ρ * x.1, x.2))) := by
  have hall : ∀ n,
      (∀ (p : Plan Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)),
        sizeOf p ≤ n →
        permActHedge ρ (Plan.buildHedge p vs) =
          Plan.buildHedge (p.permAct ρ) (vs.map fun x ↦ (ρ * x.1, x.2))) ∧
      (∀ (ps : List (Plan Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)),
        sizeOf ps ≤ n →
        permActHedge ρ (Plan.buildHedgeList ps vs) =
          Plan.buildHedgeList (ps.map (Plan.permAct ρ)) (vs.map fun x ↦ (ρ * x.1, x.2))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p _ h ↦ ?_, fun ps _ h ↦ ?_⟩
      · cases p <;> simp at h
      · cases ps <;> simp at h
    | succ m ih =>
      refine ⟨fun p vs hp ↦ ?_, fun ps vs hps ↦ ?_⟩
      · cases p with
        | triT a => simp [Plan.buildHedge]
        | decT f subs =>
          simp only [Plan.buildHedge, Plan.permAct, permActHedge_cons, permActElem_term,
            permActTerm_app, permActHedge_nil]
          rw [ih.2 subs vs (by simp at hp; omega)]
        | absT c sub =>
          simp only [Plan.buildHedge, Plan.permAct]
          have hsub := ih.1 sub vs (by simp at hp; omega)
          rw [← hsub]
          cases Plan.buildHedge sub vs with
          | nil => simp
          | cons r rs =>
            cases rs with
            | nil =>
              cases r with
              | hvar _ _ => simp
              | term t => simp
            | cons _ _ => simp
        | solT =>
          cases vs with
          | nil => simp [Plan.buildHedge]
          | cons hd tl =>
            rcases hd with ⟨π, v⟩
            cases v <;> simp [Plan.buildHedge]
        | solH =>
          cases vs with
          | nil => simp [Plan.buildHedge]
          | cons hd tl =>
            rcases hd with ⟨π, v⟩
            cases v <;> simp [Plan.buildHedge]
      · cases ps with
        | nil => simp [Plan.buildHedgeList]
        | cons p ps' =>
          simp only [Plan.buildHedgeList, List.map_cons, permActHedge_append,
            Plan.leafCount_permAct]
          rw [ih.1 p _ (by simp at hps; omega), ih.2 ps' _ (by simp at hps; omega),
            List.map_take, List.map_drop]
  exact ⟨fun p vs ↦ (hall _).1 p vs le_rfl, fun ps vs ↦ (hall _).2 ps vs le_rfl⟩

public theorem Plan.buildHedge_apply_susp (τ : Subst Atom Func IVar HVar)
    (ρ : Var IVar HVar → AtomPerm Atom) (w : Var IVar HVar → Var IVar HVar) :
    (∀ (p : Plan Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)),
      Plan.WellTyped p vs →
      (∀ x ∈ vs, τ.applyVar x.2 = Hedge.ofVar (ρ x.2) (w x.2)) →
      Plan.WellTyped p (vs.map fun x ↦ (x.1 * ρ x.2, w x.2)) ∧
      τ.applyHedge (Plan.buildHedge p vs) =
        Plan.buildHedge p (vs.map fun x ↦ (x.1 * ρ x.2, w x.2))) ∧
    (∀ (ps : List (Plan Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)),
      Plan.WellTypedList ps vs →
      (∀ x ∈ vs, τ.applyVar x.2 = Hedge.ofVar (ρ x.2) (w x.2)) →
      Plan.WellTypedList ps (vs.map fun x ↦ (x.1 * ρ x.2, w x.2)) ∧
      τ.applyHedge (Plan.buildHedgeList ps vs) =
        Plan.buildHedgeList ps (vs.map fun x ↦ (x.1 * ρ x.2, w x.2))) := by
  have hall : ∀ n,
      (∀ (p : Plan Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)), sizeOf p ≤ n →
        Plan.WellTyped p vs →
        (∀ x ∈ vs, τ.applyVar x.2 = Hedge.ofVar (ρ x.2) (w x.2)) →
        Plan.WellTyped p (vs.map fun x ↦ (x.1 * ρ x.2, w x.2)) ∧
        τ.applyHedge (Plan.buildHedge p vs) =
          Plan.buildHedge p (vs.map fun x ↦ (x.1 * ρ x.2, w x.2))) ∧
      (∀ (ps : List (Plan Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)), sizeOf ps ≤ n →
        Plan.WellTypedList ps vs →
        (∀ x ∈ vs, τ.applyVar x.2 = Hedge.ofVar (ρ x.2) (w x.2)) →
        Plan.WellTypedList ps (vs.map fun x ↦ (x.1 * ρ x.2, w x.2)) ∧
        τ.applyHedge (Plan.buildHedgeList ps vs) =
          Plan.buildHedgeList ps (vs.map fun x ↦ (x.1 * ρ x.2, w x.2))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p _ h _ _ ↦ ?_, fun ps _ h _ _ ↦ ?_⟩
      · cases p <;> simp at h
      · cases ps <;> simp at h
    | succ m ih =>
      refine ⟨fun p vs hp hwt hτ ↦ ?_, fun ps vs hps hwt hτ ↦ ?_⟩
      · cases p with
        | triT a => exact ⟨trivial, by simp [Plan.buildHedge]⟩
        | decT f subs =>
          rcases ih.2 subs vs (by simp at hp; omega) hwt hτ with ⟨hwt', heq'⟩
          exact ⟨hwt', by
            simp only [Plan.buildHedge, Subst.applyHedge_cons, Subst.applyElem_term,
              Subst.applyTerm_app, Subst.applyHedge_nil, List.append_nil, heq']⟩
        | absT c sub =>
          rcases hwt with ⟨hwt_sub, t, ht⟩
          rcases ih.1 sub vs (by simp at hp; omega) hwt_sub hτ with ⟨hwt_sub', hsub⟩
          have ht' : Plan.buildHedge sub (vs.map fun x ↦ (x.1 * ρ x.2, w x.2)) =
              [.term (τ.applyTerm t)] := by
            rw [← hsub, ht]; simp
          refine ⟨⟨hwt_sub', τ.applyTerm t, ht'⟩, ?_⟩
          simp [Plan.buildHedge, ht, ht']
        | solT =>
          refine ⟨trivial, ?_⟩
          cases vs with
          | nil => simp [Plan.buildHedge]
          | cons hd tl =>
            have hhd := hτ hd (by simp)
            simp only [Plan.buildHedge, List.map_cons]
            cases hv : hd.2 with
            | ivar x =>
              rw [hv, Subst.applyVar_ivar] at hhd
              cases hw : w (.ivar x) with
              | ivar y =>
                rw [hw] at hhd
                simp only [Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq, and_true] at hhd
                simp [hhd]
              | hvar Y => rw [hw] at hhd; simp at hhd
            | hvar X =>
              rw [hv, Subst.applyVar_hvar] at hhd
              cases hw : w (.hvar X) with
              | ivar y => rw [hw] at hhd; simp [hhd]
              | hvar Y => rw [hw] at hhd; simp [hhd]
        | solH =>
          refine ⟨trivial, ?_⟩
          cases vs with
          | nil => simp [Plan.buildHedge]
          | cons hd tl =>
            have hhd := hτ hd (by simp)
            simp only [Plan.buildHedge, List.map_cons]
            cases hv : hd.2 with
            | ivar x =>
              rw [hv, Subst.applyVar_ivar] at hhd
              cases hw : w (.ivar x) with
              | ivar y =>
                rw [hw] at hhd
                simp only [Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq, and_true] at hhd
                simp [hhd]
              | hvar Y => rw [hw] at hhd; simp at hhd
            | hvar X =>
              rw [hv, Subst.applyVar_hvar] at hhd
              cases hw : w (.hvar X) with
              | ivar y => rw [hw] at hhd; simp [hhd]
              | hvar Y => rw [hw] at hhd; simp [hhd]
      · cases ps with
        | nil => exact ⟨trivial, by simp [Plan.buildHedgeList]⟩
        | cons p ps' =>
          rcases hwt with ⟨hwt1, hwt2⟩
          rcases ih.1 p _ (by simp at hps; omega) hwt1
              (fun x hx ↦ hτ x (List.mem_of_mem_take hx)) with ⟨hwt1', heq1⟩
          rcases ih.2 ps' _ (by simp at hps; omega) hwt2
              (fun x hx ↦ hτ x (List.mem_of_mem_drop hx)) with ⟨hwt2', heq2⟩
          refine ⟨?_, ?_⟩
          · rw [Plan.wellTypedList_cons_iff, ← List.map_take, ← List.map_drop]
            exact ⟨hwt1', hwt2'⟩
          · simp only [Plan.buildHedgeList, Subst.applyHedge_append, List.map_take, List.map_drop,
              heq1, heq2]
  exact ⟨fun p vs hwt hτ ↦ (hall _).1 p vs le_rfl hwt hτ,
    fun ps vs hwt hτ ↦ (hall _).2 ps vs le_rfl hwt hτ⟩

/-- A valid plan instantiated with individual variables at every term-pair leaf is well-typed and
produces a single term when its input pair consists of single terms. -/
public theorem Plan.valid_wellTyped_and_term [DecidableEq Atom] {A : Finset Atom}
    {Δ : FreshCtx Atom IVar HVar} {p : Plan Atom Func}
    {s q : Hedge Atom Func IVar HVar}
    {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    {vs : List (AtomPerm Atom × Var IVar HVar)}
    (hv : Plan.Valid A Δ p s q ls)
    (hlen : vs.length = ls.length)
    (hivar : ∀ k (hk : k < ls.length),
      (∃ u₁, ls[k].1 = [.term u₁]) → (∃ u₂, ls[k].2 = [.term u₂]) →
      ∃ x, (vs[k]'(hlen ▸ hk)).2 = .ivar x) :
    Plan.WellTyped p vs ∧
      ((∃ t₁, s = [.term t₁]) → (∃ t₂, q = [.term t₂]) →
        ∃ t, Plan.buildHedge p vs = [.term t]) := by
  induction hv generalizing vs with
  | triT a => exact ⟨trivial, fun _ _ ↦ ⟨.atom a, rfl⟩⟩
  | decT f subs ps lss hlen_ps hlss hatom hsub ih =>
    have hwtL : ∀ (subs' : List (Plan Atom Func))
        (lss' : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
        (vs' : List (AtomPerm Atom × Var IVar HVar)),
        (hll : lss'.length = subs'.length) →
        (hvl : vs'.length = (lss'.flatMap id).length) →
        (∀ i (hi : i < subs'.length),
          (lss'[i]'(hll ▸ hi)).length = subs'[i].leafCount ∧
          ∀ ws : List (AtomPerm Atom × Var IVar HVar),
            (hws : ws.length = (lss'[i]'(hll ▸ hi)).length) →
            (∀ k (hk : k < (lss'[i]'(hll ▸ hi)).length),
              (∃ u₁, (lss'[i]'(hll ▸ hi))[k].1 = [.term u₁]) →
              (∃ u₂, (lss'[i]'(hll ▸ hi))[k].2 = [.term u₂]) →
              ∃ x, (ws[k]'(hws ▸ hk)).2 = .ivar x) →
            Plan.WellTyped subs'[i] ws) →
        (∀ k (hk : k < (lss'.flatMap id).length),
          (∃ u₁, (lss'.flatMap id)[k].1 = [.term u₁]) →
          (∃ u₂, (lss'.flatMap id)[k].2 = [.term u₂]) →
          ∃ x, (vs'[k]'(hvl ▸ hk)).2 = .ivar x) →
        Plan.WellTypedList subs' vs' := by
      intro subs'
      induction subs' with
      | nil => intro _ _ _ _ _ _; exact trivial
      | cons hd tl iht =>
        intro lss' vs' hll hvl hstep hiv
        rcases lss' with _ | ⟨ls0, lst⟩; · simp at hll
        have h0 := hstep 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hvl' : vs'.length = ls0.length + (lst.flatMap id).length := by
          simpa [List.flatMap_cons, List.length_append] using hvl
        have htake_len : (vs'.take hd.leafCount).length = ls0.length := by
          rw [List.length_take]; omega
        have hdrop_len : (vs'.drop hd.leafCount).length = (lst.flatMap id).length := by
          rw [List.length_drop]; omega
        refine ⟨h0.2 (vs'.take hd.leafCount) htake_len (fun k hk hu₁ hu₂ ↦ ?_),
          iht lst (vs'.drop hd.leafCount) (by simpa using hll) hdrop_len
            (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1))
            (fun k hk hu₁ hu₂ ↦ ?_)⟩
        · have hk' : k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[k] = ls0[k] := by
            simpa only [List.flatMap_cons, id_eq] using List.getElem_append_left hk
          have heq_vs : (vs'.take hd.leafCount)[k]'(htake_len ▸ hk) = vs'[k]'(hvl ▸ hk') :=
            List.getElem_take
          rw [heq_vs]
          exact hiv k hk' (by rw [heq_ls]; exact hu₁) (by rw [heq_ls]; exact hu₂)
        · have hk' : ls0.length + k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[ls0.length + k] = (lst.flatMap id)[k] := by
            simpa only [List.flatMap_cons, id_eq, Nat.add_sub_cancel_left] using
              List.getElem_append_right (as := ls0) (bs := lst.flatMap id)
                (i := ls0.length + k) (Nat.le_add_right _ _)
          have heq_vs : (vs'.drop hd.leafCount)[k]'(hdrop_len ▸ hk) =
              vs'[ls0.length + k]'(hvl ▸ hk') := by
            rw [List.getElem_drop]
            congr 1
            exact congrArg (· + k) h0.1.symm
          rw [heq_vs]
          exact hiv (ls0.length + k) hk' (by rw [heq_ls]; exact hu₁) (by rw [heq_ls]; exact hu₂)
    exact ⟨hwtL subs lss vs hlss hlen
      (fun i hi ↦ ⟨(hsub i hi).length_eq, fun ws hws hiv' ↦ (ih i hi hws hiv').1⟩) hivar,
      fun _ _ ↦ ⟨.app f (Plan.buildHedgeList subs vs), rfl⟩⟩
  | absT a b c t₁ t₂ sub ls hcA hfc₁ hfc₂ _ ih =>
    rcases ih hlen hivar with ⟨hwt_sub, hterm_sub⟩
    rcases hterm_sub ⟨_, rfl⟩ ⟨_, rfl⟩ with ⟨t, ht⟩
    exact ⟨⟨hwt_sub, t, ht⟩, fun _ _ ↦ ⟨.abs c t, by simp [Plan.buildHedge, ht]⟩⟩
  | solT r₁ r₂ hcond =>
    refine ⟨trivial, fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ?_⟩
    rcases vs with _ | ⟨⟨π, v⟩, vs'⟩; · simp at hlen
    rcases hivar 0 (by simp) ⟨t₁, by simpa using ht₁⟩ ⟨t₂, by simpa using ht₂⟩ with ⟨x, hx⟩
    simp only [List.getElem_cons_zero] at hx
    exact ⟨.ivar π x, by simp [Plan.buildHedge, hx]⟩
  | solH s q hlen1 =>
    refine ⟨trivial, fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ?_⟩
    subst ht₁; subst ht₂; simp at hlen1

/-- Freshness preservation for a valid plan instantiated at leaves satisfying the corresponding
freshness context constraints. -/
public theorem Plan.valid_fresh [DecidableEq Atom] {A : Finset Atom}
    {Δ Γ : FreshCtx Atom IVar HVar} {p : Plan Atom Func}
    {s q : Hedge Atom Func IVar HVar}
    {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    {vs : List (AtomPerm Atom × Var IVar HVar)}
    (hv : Plan.Valid A Δ p s q ls)
    (hlen : vs.length = ls.length)
    (hwt : Plan.WellTyped p vs)
    (hleaves : ∀ k (hk : k < ls.length), ∀ b ∈ A,
      FreshHedge Δ b ls[k].1 → FreshHedge Δ b ls[k].2 →
      (AtomPerm.apply (vs[k]'(hlen ▸ hk)).1⁻¹ b, (vs[k]'(hlen ▸ hk)).2) ∈ Γ)
    {a : Atom} (haA : a ∈ A) (hfs : FreshHedge Δ a s) (hfq : FreshHedge Δ a q) :
    FreshHedge Γ a (Plan.buildHedge p vs) := by
  induction hv generalizing vs a with
  | triT a₀ =>
    have hne : a ≠ a₀ := by simpa using hfs
    simpa [Plan.buildHedge] using hne
  | decT f subs ps lss hlen_ps hlss hatom hsub ih =>
    simp only [freshHedge_cons, freshElem_term, freshTerm_app, freshHedge_nil, and_true]
      at hfs hfq ⊢
    simp only [Plan.buildHedge, freshHedge_cons, freshElem_term, freshTerm_app, freshHedge_nil,
      and_true]
    have hlist : ∀ (subs' : List (Plan Atom Func))
        (ps' : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
        (lss' : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
        (vs' : List (AtomPerm Atom × Var IVar HVar)),
        (hp_len : ps'.length = subs'.length) →
        (hl_len : lss'.length = subs'.length) →
        (hv_len : vs'.length = (lss'.flatMap id).length) →
        Plan.WellTypedList subs' vs' →
        (∀ i (hi : i < subs'.length),
          (lss'[i]'(hl_len ▸ hi)).length = subs'[i].leafCount ∧
          ∀ ws : List (AtomPerm Atom × Var IVar HVar),
            (hws : ws.length = (lss'[i]'(hl_len ▸ hi)).length) →
            Plan.WellTyped subs'[i] ws →
            (∀ k (hk : k < (lss'[i]'(hl_len ▸ hi)).length), ∀ b ∈ A,
              FreshHedge Δ b (lss'[i]'(hl_len ▸ hi))[k].1 →
              FreshHedge Δ b (lss'[i]'(hl_len ▸ hi))[k].2 →
              (AtomPerm.apply (ws[k]'(hws ▸ hk)).1⁻¹ b, (ws[k]'(hws ▸ hk)).2) ∈ Γ) →
            FreshHedge Δ a (ps'[i]'(hp_len ▸ hi)).1 →
            FreshHedge Δ a (ps'[i]'(hp_len ▸ hi)).2 →
            FreshHedge Γ a (Plan.buildHedge subs'[i] ws)) →
        (∀ k (hk : k < (lss'.flatMap id).length), ∀ b ∈ A,
          FreshHedge Δ b (lss'.flatMap id)[k].1 →
          FreshHedge Δ b (lss'.flatMap id)[k].2 →
          (AtomPerm.apply (vs'[k]'(hv_len ▸ hk)).1⁻¹ b, (vs'[k]'(hv_len ▸ hk)).2) ∈ Γ) →
        FreshHedge Δ a (ps'.flatMap Prod.fst) →
        FreshHedge Δ a (ps'.flatMap Prod.snd) →
        FreshHedge Γ a (Plan.buildHedgeList subs' vs') := by
      intro subs'
      induction subs' with
      | nil => intro _ _ _ _ _ _ _ _ _ _ _; simp [Plan.buildHedgeList]
      | cons hd tl iht =>
        intro ps' lss' vs' hp_len hl_len hv_len hwt' hstep hlv hfL hfR
        rcases ps' with _ | ⟨p0, pst⟩; · simp at hp_len
        rcases lss' with _ | ⟨ls0, lst⟩; · simp at hl_len
        have h0 := hstep 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hv_len' : vs'.length = ls0.length + (lst.flatMap id).length := by
          simpa [List.flatMap_cons, List.length_append] using hv_len
        simp only [List.flatMap_cons, freshHedge_append] at hfL hfR
        rcases hwt' with ⟨hwt0, hwtt⟩
        have htake_len : (vs'.take hd.leafCount).length = ls0.length := by
          rw [List.length_take]; omega
        have hdrop_len : (vs'.drop hd.leafCount).length = (lst.flatMap id).length := by
          rw [List.length_drop]; omega
        simp only [Plan.buildHedgeList, freshHedge_append]
        refine ⟨h0.2 (vs'.take hd.leafCount) htake_len hwt0 (fun k hk b hb h1 h2 ↦ ?_)
            hfL.1 hfR.1,
          iht pst lst (vs'.drop hd.leafCount) (by simpa using hp_len) (by simpa using hl_len)
            hdrop_len hwtt (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1))
            (fun k hk b hb h1 h2 ↦ ?_) hfL.2 hfR.2⟩
        · have hk' : k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[k] = ls0[k] := by
            simpa only [List.flatMap_cons, id_eq] using List.getElem_append_left hk
          have heq_vs : (vs'.take hd.leafCount)[k]'(htake_len ▸ hk) = vs'[k]'(hv_len ▸ hk') :=
            List.getElem_take
          rw [heq_vs]
          exact hlv k hk' b hb (by rw [heq_ls]; exact h1) (by rw [heq_ls]; exact h2)
        · have hk' : ls0.length + k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[ls0.length + k] = (lst.flatMap id)[k] := by
            simpa only [List.flatMap_cons, id_eq, Nat.add_sub_cancel_left] using
              List.getElem_append_right (as := ls0) (bs := lst.flatMap id)
                (i := ls0.length + k) (Nat.le_add_right _ _)
          have heq_vs : (vs'.drop hd.leafCount)[k]'(hdrop_len ▸ hk) =
              vs'[ls0.length + k]'(hv_len ▸ hk') := by
            rw [List.getElem_drop]
            congr 1
            exact congrArg (· + k) h0.1.symm
          rw [heq_vs]
          exact hlv (ls0.length + k) hk' b hb (by rw [heq_ls]; exact h1) (by rw [heq_ls]; exact h2)
    exact hlist subs ps lss vs hlen_ps hlss hlen hwt
      (fun i hi ↦ ⟨(hsub i hi).length_eq, fun ws hws hwtw hlv' h1 h2 ↦
        ih i hi hws hwtw hlv' haA h1 h2⟩)
      hleaves hfs hfq
  | absT a₀ b₀ c t₁ t₂ sub ls hcA hfc₁ hfc₂ _ ih =>
    rcases hwt with ⟨hwt_sub, t, ht⟩
    rw [Plan.buildHedge_absT c sub vs ht]
    simp only [freshHedge_cons, freshElem_term, freshHedge_nil, and_true] at hfs hfq ⊢
    by_cases hac : a = c
    · subst hac; exact freshTerm_abs_self Γ a t
    · apply (freshTerm_abs Γ a c t).mpr
      refine Or.inr ?_
      have hsub_fr := ih hlen hwt_sub hleaves haA
        (by simpa using freshTerm_swap_abs_body hac hfc₁ hfs)
        (by simpa using freshTerm_swap_abs_body hac hfc₂ hfq)
      simpa [ht] using hsub_fr
  | solT r₁ r₂ _ =>
    rcases vs with _ | ⟨⟨π, v⟩, vs'⟩; · simp at hlen
    have hmem := hleaves 0 (by simp) a haA (by simpa using hfs) (by simpa using hfq)
    simp only [List.getElem_cons_zero] at hmem
    cases v <;> simpa [Plan.buildHedge] using hmem
  | solH s q _ =>
    rcases vs with _ | ⟨⟨π, v⟩, vs'⟩; · simp at hlen
    have hmem := hleaves 0 (by simp) a haA (by simpa using hfs) (by simpa using hfq)
    simp only [List.getElem_cons_zero] at hmem
    cases v <;> simpa [Plan.buildHedge] using hmem

end CompletenessPlan

end Papers.arxiv_2509_25023
