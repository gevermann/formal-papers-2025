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


public import Papers.arxiv_2509_25023.Rigid

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Rigid Variadic Nominal Anti-Unification (`VNAU_R`): Rules and Termination

This module formalizes the `VNAU_R` rule system (`Dec-R`, `Sol-R`, and inherited `VNAU` rules),
canonical fresh-variable allocation (`VNAURDetStep`), and Termination using the exact complexity
measure `stateMeasure` from Theorem 1 (Section 5 of `arXiv:2509.25023`).

## Main definitions

- `freshHVarList`, `decRAUPs`, `SolRCond`.
- `VNAURStep`, `VNAURDetStep`, `VNAURDerivStar`, `VNAURDerivPlus`, `IsFinalStateR`.

## Main results

- `finalStateR_P_eq_empty`.
- `vnaur_step_measure_lt`, `vnaur_wellFounded`, `vnaur_det_finite_branching`, `vnaur_termination`.
-/

public section

namespace Papers.arxiv_2509_25023

section VNAURRules

variable {Atom Func IVar HVar : Type*}

/-- Canonical list of `n` pairwise distinct fresh hedge variables outside `used`. -/
public noncomputable def freshHVarList [DecidableEq IVar] [DecidableEq HVar] [Infinite HVar]
    (used : Finset (Var IVar HVar)) : ℕ → List HVar
  | 0 => []
  | n + 1 =>
    let Y := freshHVar used
    Y :: freshHVarList (insert (Var.hvar Y) used) n

public theorem freshHVarList_length [DecidableEq IVar] [DecidableEq HVar] [Infinite HVar]
    (used : Finset (Var IVar HVar)) (n : ℕ) :
    (freshHVarList used n).length = n := by
  induction n generalizing used with
  | zero => rfl
  | succ n ih => simp [freshHVarList, ih]

public theorem freshHVarList_notMem [DecidableEq IVar] [DecidableEq HVar] [Infinite HVar]
    (used : Finset (Var IVar HVar)) (n : ℕ) :
    ∀ Y ∈ freshHVarList used n, Var.hvar Y ∉ used := by
  induction n generalizing used with
  | zero => intro _ h; simp [freshHVarList] at h
  | succ n ih =>
    intro Y hY
    simp only [freshHVarList, List.mem_cons] at hY
    rcases hY with rfl | htl
    · exact freshHVar_notMem used
    · exact fun hm ↦ ih (insert (Var.hvar (freshHVar used)) used) Y htl
        (Finset.mem_insert_of_mem hm)

public theorem freshHVarList_nodup [DecidableEq IVar] [DecidableEq HVar] [Infinite HVar]
    (used : Finset (Var IVar HVar)) (n : ℕ) :
    (freshHVarList used n).Nodup := by
  induction n generalizing used with
  | zero => simp [freshHVarList]
  | succ n ih =>
    simp only [freshHVarList, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, ih _⟩
    exact freshHVarList_notMem (insert (Var.hvar (freshHVar used)) used) n
      (freshHVar used) hm (Finset.mem_insert_self _ _)

/-- Build the list of fresh AUPs `[Z₀ : gap₀, Y₁ : match₁, ..., Zₙ : gapₙ]` for `Dec-R`. -/
public def decRAUPs (Ys : List HVar) (al : List (ℕ × ℕ))
    (s q : Hedge Atom Func IVar HVar) : List (AUP Atom Func IVar HVar) :=
  List.zipWith (fun Y p ↦ ⟨.hvar Y, p.1, p.2⟩) Ys (alignPieces al s q)

public theorem decRAUPs_length {Ys : List HVar} {al : List (ℕ × ℕ)}
    {s q : Hedge Atom Func IVar HVar} (hlen : Ys.length = 2 * al.length + 1) :
    (decRAUPs Ys al s q).length = 2 * al.length + 1 := by
  simp [decRAUPs, hlen]

public theorem decRAUPs_getElem {Ys : List HVar} {al : List (ℕ × ℕ)}
    {s q : Hedge Atom Func IVar HVar} (hlen : Ys.length = 2 * al.length + 1)
    (k : ℕ) (hk : k < 2 * al.length + 1) :
    (decRAUPs Ys al s q)[k]'(by rw [decRAUPs_length hlen]; exact hk) =
      ⟨.hvar (Ys[k]'(by omega)),
        ((alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)).1,
        ((alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)).2⟩ := by
  simp [decRAUPs]

public theorem decRAUPs_nodup {Ys : List HVar} {al : List (ℕ × ℕ)}
    {s q : Hedge Atom Func IVar HVar} (hnodup : Ys.Nodup) :
    (decRAUPs Ys al s q).Nodup := by
  have hmap : (decRAUPs Ys al s q).map AUP.var = (Ys.take (2 * al.length + 1)).map Var.hvar := by
    apply List.ext_getElem (by simp [decRAUPs, Nat.min_comm])
    intro i h1 h2
    simp [decRAUPs]
  have htake : (Ys.take (2 * al.length + 1)).Nodup := hnodup.sublist (List.take_sublist _ _)
  have hvar : ((decRAUPs Ys al s q).map AUP.var).Nodup := by
    rw [hmap]
    exact htake.map (fun _ _ h ↦ Var.hvar.inj h)
  exact List.Nodup.of_map AUP.var hvar

/-- Side condition of `Sol-R`: none of `Tri-H`, singleton rules (`Tri-T`/`Dec-T`/`Abs-T`/`Sol-T`),
or `Dec-R` is applicable to `X : s ≜ q` (Section 5, `main.tex` L1001). -/
public def SolRCond (R : RigidityFn Atom Func IVar HVar)
    (s q : Hedge Atom Func IVar HVar) : Prop :=
  ¬ (s = [] ∧ q = []) ∧
  ¬ (s.length = 1 ∧ q.length = 1) ∧
  ∀ al ∈ R.aligns (hseq s) (hseq q), al = []

public theorem solRCond_iff {R : RigidityFn Atom Func IVar HVar}
    {s q : Hedge Atom Func IVar HVar} :
    SolRCond R s q ↔
      ¬ (s = [] ∧ q = []) ∧
      ¬ (s.length = 1 ∧ q.length = 1) ∧
      ∀ al ∈ R.aligns (hseq s) (hseq q), al = [] := Iff.rfl

/-- Single-step transition relation of the rigid calculus `VNAU_R` (Section 5), replacing
`Dec-H` and `Sol-H` by `Dec-R` and `Sol-R`. -/
public inductive VNAURStep [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :
    State Atom Func IVar HVar → State Atom Func IVar HVar → Prop
  | triT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {a : Atom}
      (hmem : ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ ∉ P₀) :
      VNAURStep A R Δ
        ⟨P₀.cons ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp (Subst.singleVarTerm χ (.atom a))⟩
  | triH {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      (hmem : ⟨.hvar X, [], []⟩ ∉ P₀) :
      VNAURStep A R Δ
        ⟨P₀.cons ⟨.hvar X, [], []⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp (Subst.singleHVar X [])⟩
  | decT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {f : Func}
      {s q : Hedge Atom Func IVar HVar} {Y : HVar}
      (hmem : ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ ∉ P₀)
      (hfresh : Var.hvar Y ∉
        State.usedVars Δ ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩)
      (hY : ⟨.hvar Y, s, q⟩ ∉ P₀) :
      VNAURStep A R Δ
        ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀.cons ⟨.hvar Y, s, q⟩ hY, S, Γ,
          σ.comp (Subst.singleVarTerm χ (.app f [.hvar 1 Y]))⟩
  | decR {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      {s q : Hedge Atom Func IVar HVar} {al : List (ℕ × ℕ)} {Ys : List HVar}
      {P' : Finset (AUP Atom Func IVar HVar)}
      (hmem : ⟨.hvar X, s, q⟩ ∉ P₀)
      (hnsing : ¬ (s.length = 1 ∧ q.length = 1))
      (hal : al ∈ R.aligns (hseq s) (hseq q))
      (hne : al ≠ [])
      (hlen : Ys.length = 2 * al.length + 1)
      (hnodup : Ys.Nodup)
      (hfresh : ∀ Y ∈ Ys,
        Var.hvar Y ∉ State.usedVars Δ ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩)
      (hP' : ∀ e, e ∈ P' ↔ e ∈ P₀ ∨ e ∈ decRAUPs Ys al s q) :
      VNAURStep A R Δ
        ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩
        ⟨P', S, Γ, σ.comp (Subst.singleHVar X (Ys.map (HedgeElem.hvar 1)))⟩
  | absT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {a b c : Atom}
      {t₁ t₂ : Term Atom Func IVar HVar} {y : IVar}
      (hmem : ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ ∉ P₀)
      (hcA : c ∈ A)
      (hfc₁ : FreshTerm Δ c (.abs a t₁)) (hfc₂ : FreshTerm Δ c (.abs b t₂))
      (hfresh : Var.ivar y ∉
        State.usedVars Δ ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩)
      (hy : ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
        [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ ∉ P₀) :
      VNAURStep A R Δ
        ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀.cons ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
            [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ hy, S, Γ,
          σ.comp (Subst.singleVarTerm χ (.abs c (.ivar 1 y)))⟩
  | solT {P₀ S S' : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar}
      {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)}
      (hmem : ⟨χ, [r₁], [r₂]⟩ ∉ P₀)
      (hcond : SolTCond A Δ r₁ r₂)
      (hS' : ∀ e, e ∈ S' ↔ e = ⟨χ, [r₁], [r₂]⟩ ∨ e ∈ S) :
      VNAURStep A R Δ
        ⟨P₀.cons ⟨χ, [r₁], [r₂]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S', solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ, σ⟩
  | solR {P₀ S S' : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      {s q : Hedge Atom Func IVar HVar}
      (hmem : ⟨.hvar X, s, q⟩ ∉ P₀)
      (hcond : SolRCond R s q)
      (hS' : ∀ e, e ∈ S' ↔ e = ⟨.hvar X, s, q⟩ ∨ e ∈ S) :
      VNAURStep A R Δ
        ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S', solFreshCtx A Δ (.hvar X) s q ∪ Γ, σ⟩
  | mer {P S₀ : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {e₁ e₂ : AUP Atom Func IVar HVar} {π : AtomPerm Atom}
      (h₁ : e₁ ∉ S₀) (h₂ : e₂ ∉ S₀.cons e₁ h₁)
      (hsort : SortCompat e₁.var e₂.var)
      (hπA : AtomPerm.IsBasedOn A π)
      (hl : AlphaEqHedge Δ (permActHedge π e₁.lhs) e₂.lhs)
      (hr : AlphaEqHedge Δ (permActHedge π e₁.rhs) e₂.rhs) :
      VNAURStep A R Δ
        ⟨P, (S₀.cons e₁ h₁).cons e₂ h₂, Γ, σ⟩
        ⟨P, S₀.cons e₁ h₁,
          instCtx Γ (Subst.merSubst (Func := Func) e₁.var e₂.var π),
          σ.comp (Subst.merSubst e₁.var e₂.var π)⟩
  | narT {P S₀ : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar} {t₁ t₂ : Term Atom Func IVar HVar} {x : IVar}
      (hmem : ⟨.hvar X, [.term t₁], [.term t₂]⟩ ∉ S₀)
      (hfresh : Var.ivar x ∉
        State.usedVars Δ ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)
      (hx : ⟨.ivar x, [.term t₁], [.term t₂]⟩ ∉ S₀) :
      VNAURStep A R Δ
        ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩
        ⟨P, S₀.cons ⟨.ivar x, [.term t₁], [.term t₂]⟩ hx,
          instCtx Γ (Subst.singleHVar (Func := Func) X [.term (.ivar 1 x)]),
          σ.comp (Subst.singleHVar X [.term (.ivar 1 x)])⟩

/-- Reflexive-transitive closure `⟹*` of `VNAURStep`. -/
public abbrev VNAURDerivStar [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :=
  Relation.ReflTransGen (VNAURStep A R Δ)

/-- Transitive closure `⟹⁺` of `VNAURStep`. -/
public abbrev VNAURDerivPlus [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :=
  Relation.TransGen (VNAURStep A R Δ)

/-- A state is final for `VNAU_R` iff no `VNAU_R` rule applies to it. -/
public def IsFinalStateR [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) (st : State Atom Func IVar HVar) : Prop :=
  ∀ st', ¬ VNAURStep A R Δ st st'

public theorem isFinalStateR_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {st : State Atom Func IVar HVar} :
    IsFinalStateR A R Δ st ↔ ∀ st', ¬ VNAURStep A R Δ st st' := Iff.rfl

/-- Every `VNAU` step with `P = ∅` (`Mer` or `Nar-T`) is also a `VNAU_R` step. -/
public theorem vnaur_of_vnau_emptyP [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {st st' : State Atom Func IVar HVar}
    (hP : st.P = ∅) (hstep : VNAUStep A Δ st st') :
    VNAURStep A R Δ st st' := by
  cases hstep with
  | triT h => simp at hP
  | triH h => simp at hP
  | decT h _ _ => simp at hP
  | decH h _ _ _ _ _ _ _ => simp at hP
  | absT h _ _ _ _ _ => simp at hP
  | solT h _ _ => simp at hP
  | solH h _ _ => simp at hP
  | mer h₁ h₂ hsort hπA hl hr => exact VNAURStep.mer h₁ h₂ hsort hπA hl hr
  | narT hmem hfresh hx => exact VNAURStep.narT hmem hfresh hx

/-- Every `VNAU` derivation starting from `P = ∅` lifts directly to `VNAU_R`. -/
public theorem vnaurStar_of_vnauStar_emptyP [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ : FreshCtx Atom IVar HVar} {st st' : State Atom Func IVar HVar}
    (hP : st.P = ∅) (hstar : VNAUDerivStar A Δ st st') :
    VNAURDerivStar A R Δ st st' := by
  induction hstar with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hsb hbc ih =>
    have hbP : b.P = ∅ := by
      have hpres : ∀ u v : State Atom Func IVar HVar,
          VNAUDerivStar A Δ u v → u.P = ∅ → v.P = ∅ := by
        intro u v huv
        induction huv with
        | refl => exact id
        | tail _ hstep ihu =>
          intro huP
          have h1 := ihu huP
          cases hstep with
          | triT _ => simp at h1
          | triH _ => simp at h1
          | decT _ _ _ => simp at h1
          | decH _ _ _ _ _ _ _ _ => simp at h1
          | absT _ _ _ _ _ _ => simp at h1
          | solT _ _ _ => simp at h1
          | solH _ _ _ => simp at h1
          | mer _ _ _ _ _ _ => exact h1
          | narT _ _ _ => exact h1
      exact hpres st b hsb hP
    exact ih.tail (vnaur_of_vnau_emptyP hbP hbc)

/-- A `P = ∅` state is final for `VNAU_R` iff it is final for `VNAU`. -/
public theorem isFinalStateR_iff_isFinalState_of_emptyP [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ : FreshCtx Atom IVar HVar} {st : State Atom Func IVar HVar} (hP : st.P = ∅) :
    IsFinalStateR A R Δ st ↔ IsFinalState A Δ st := by
  rw [isFinalStateR_iff, isFinalState_iff]
  constructor
  · intro h st' hstep
    exact h st' (vnaur_of_vnau_emptyP hP hstep)
  · intro h st' hstep
    cases hstep with
    | triT _ => simp at hP
    | triH _ => simp at hP
    | decT _ _ _ => simp at hP
    | decR _ _ _ _ _ _ _ _ => simp at hP
    | absT _ _ _ _ _ _ => simp at hP
    | solT _ _ _ => simp at hP
    | solR _ _ _ => simp at hP
    | mer h₁ h₂ hsort hπA hl hr => exact h _ (VNAUStep.mer h₁ h₂ hsort hπA hl hr)
    | narT hmem hfresh hx => exact h _ (VNAUStep.narT hmem hfresh hx)

/-- Deterministic-fresh-variable variant `VNAURDetStep` of `VNAU_R` for finite branching. -/
public inductive VNAURDetStep [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :
    State Atom Func IVar HVar → State Atom Func IVar HVar → Prop
  | triT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {a : Atom}
      (hmem : ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ ∉ P₀) :
      VNAURDetStep A R Δ
        ⟨P₀.cons ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp (Subst.singleVarTerm χ (.atom a))⟩
  | triH {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      (hmem : ⟨.hvar X, [], []⟩ ∉ P₀) :
      VNAURDetStep A R Δ
        ⟨P₀.cons ⟨.hvar X, [], []⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp (Subst.singleHVar X [])⟩
  | decT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {f : Func}
      {s q : Hedge Atom Func IVar HVar}
      (hmem : ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ ∉ P₀)
      (hY : ⟨.hvar (freshHVar (State.usedVars Δ
        ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩)), s, q⟩ ∉ P₀) :
      VNAURDetStep A R Δ
        ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀.cons ⟨.hvar (freshHVar (State.usedVars Δ
          ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩)), s, q⟩ hY, S, Γ,
          σ.comp (Subst.singleVarTerm χ (.app f [.hvar 1 (freshHVar (State.usedVars Δ
            ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩))]))⟩
  | decR {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      {s q : Hedge Atom Func IVar HVar} {al : List (ℕ × ℕ)}
      {P' : Finset (AUP Atom Func IVar HVar)}
      (hmem : ⟨.hvar X, s, q⟩ ∉ P₀)
      (hnsing : ¬ (s.length = 1 ∧ q.length = 1))
      (hal : al ∈ R.aligns (hseq s) (hseq q))
      (hne : al ≠ [])
      (hP' : ∀ e, e ∈ P' ↔ e ∈ P₀ ∨ e ∈ decRAUPs
        (freshHVarList (State.usedVars Δ ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩)
          (2 * al.length + 1)) al s q) :
      VNAURDetStep A R Δ
        ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩
        ⟨P', S, Γ, σ.comp (Subst.singleHVar X
          ((freshHVarList (State.usedVars Δ ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩)
            (2 * al.length + 1)).map (HedgeElem.hvar 1)))⟩
  | absT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {a b c : Atom}
      {t₁ t₂ : Term Atom Func IVar HVar}
      (hmem : ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ ∉ P₀)
      (hcA : c ∈ A)
      (hfc₁ : FreshTerm Δ c (.abs a t₁)) (hfc₂ : FreshTerm Δ c (.abs b t₂))
      (hy : ⟨.ivar (freshIVar (State.usedVars Δ
          ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩)),
        [.term (permActTerm (AtomPerm.swap c a) t₁)],
        [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ ∉ P₀) :
      VNAURDetStep A R Δ
        ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀.cons ⟨.ivar (freshIVar (State.usedVars Δ
            ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩)),
            [.term (permActTerm (AtomPerm.swap c a) t₁)],
            [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ hy, S, Γ,
          σ.comp (Subst.singleVarTerm χ (.abs c (.ivar 1 (freshIVar (State.usedVars Δ
            ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩)))))⟩
  | solT {P₀ S S' : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar}
      {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)}
      (hmem : ⟨χ, [r₁], [r₂]⟩ ∉ P₀)
      (hcond : SolTCond A Δ r₁ r₂)
      (hS' : ∀ e, e ∈ S' ↔ e = ⟨χ, [r₁], [r₂]⟩ ∨ e ∈ S) :
      VNAURDetStep A R Δ
        ⟨P₀.cons ⟨χ, [r₁], [r₂]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S', solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ, σ⟩
  | solR {P₀ S S' : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      {s q : Hedge Atom Func IVar HVar}
      (hmem : ⟨.hvar X, s, q⟩ ∉ P₀)
      (hcond : SolRCond R s q)
      (hS' : ∀ e, e ∈ S' ↔ e = ⟨.hvar X, s, q⟩ ∨ e ∈ S) :
      VNAURDetStep A R Δ
        ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S', solFreshCtx A Δ (.hvar X) s q ∪ Γ, σ⟩
  | mer {P S₀ : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {e₁ e₂ : AUP Atom Func IVar HVar} {π : AtomPerm Atom}
      (h₁ : e₁ ∉ S₀) (h₂ : e₂ ∉ S₀.cons e₁ h₁)
      (hsort : SortCompat e₁.var e₂.var)
      (hπA : AtomPerm.IsBasedOn A π)
      (hl : AlphaEqHedge Δ (permActHedge π e₁.lhs) e₂.lhs)
      (hr : AlphaEqHedge Δ (permActHedge π e₁.rhs) e₂.rhs) :
      VNAURDetStep A R Δ
        ⟨P, (S₀.cons e₁ h₁).cons e₂ h₂, Γ, σ⟩
        ⟨P, S₀.cons e₁ h₁,
          instCtx Γ (Subst.merSubst (Func := Func) e₁.var e₂.var π),
          σ.comp (Subst.merSubst e₁.var e₂.var π)⟩
  | narT {P S₀ : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar} {t₁ t₂ : Term Atom Func IVar HVar}
      (hmem : ⟨.hvar X, [.term t₁], [.term t₂]⟩ ∉ S₀)
      (hx : ⟨.ivar (freshIVar (State.usedVars Δ
          ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)),
        [.term t₁], [.term t₂]⟩ ∉ S₀) :
      VNAURDetStep A R Δ
        ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩
        ⟨P, S₀.cons ⟨.ivar (freshIVar (State.usedVars Δ
            ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)),
            [.term t₁], [.term t₂]⟩ hx,
          instCtx Γ (Subst.singleHVar (Func := Func) X [.term (.ivar 1 (freshIVar (State.usedVars Δ
            ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)))]),
          σ.comp (Subst.singleHVar X [.term (.ivar 1 (freshIVar (State.usedVars Δ
            ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)))])⟩

/-- Every well-sorted final state of `VNAU_R` has `P = ∅`. -/
public theorem finalStateR_P_eq_empty [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {st : State Atom Func IVar HVar}
    (hws : ∀ e ∈ st.P, e.IsWellSorted) (hfin : IsFinalStateR A R Δ st) :
    st.P = ∅ := by
  classical
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, heP⟩
  let P₀ := st.P.erase e
  have he_not : e ∉ P₀ := Finset.notMem_erase e st.P
  have hst : st = ⟨P₀.cons e he_not, st.S, st.ctx, st.subst⟩ := by
    ext1
    · ext x
      simp only [P₀, Finset.mem_cons, Finset.mem_erase]
      by_cases hxe : x = e
      · subst hxe; simp [heP]
      · simp [hxe]
    · rfl
    · rfl
    · rfl
  rcases e with ⟨χ, l, r⟩
  by_cases hnil : l = [] ∧ r = []
  · rcases hnil with ⟨rfl, rfl⟩
    cases χ with
    | ivar x =>
      rcases (AUP.isWellSorted_iff.mp (hws _ heP) x rfl).1 with ⟨t₁, ht₁⟩; cases ht₁
    | hvar X =>
      rw [hst] at hfin
      exact hfin _ (VNAURStep.triH he_not)
  · by_cases hsing : l.length = 1 ∧ r.length = 1
    · rcases List.length_eq_one_iff.mp hsing.1 with ⟨r₁, rfl⟩
      rcases List.length_eq_one_iff.mp hsing.2 with ⟨r₂, rfl⟩
      by_cases hcond : SolTCond A Δ r₁ r₂
      · rw [hst] at hfin
        exact hfin _ (VNAURStep.solT he_not hcond (fun _ ↦ Finset.mem_insert))
      · rw [solTCond_iff] at hcond
        simp only [not_or, not_and] at hcond
        rcases hcond with ⟨hnsusp, hheq, hnabs⟩
        have hheq' : headElem r₁ = headElem r₂ := by by_contra h; exact hheq h
        cases r₁ with
        | hvar _ _ =>
          cases r₂ with
          | hvar _ _ => exact hnsusp trivial trivial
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
                subst hheq'; rw [hst] at hfin
                exact hfin _ (VNAURStep.triT he_not)
              | _ => simp at hheq'
            | ivar _ _ =>
              cases t₂ with
              | ivar _ _ => exact hnsusp trivial trivial
              | _ => simp at hheq'
            | abs a₁ u₁ =>
              cases t₂ with
              | abs a₂ u₂ =>
                push Not at hnabs
                rcases hnabs a₁ u₁ a₂ u₂ rfl rfl with ⟨c, hcA, hfc₁, hfc₂⟩
                let st₁ : State Atom Func IVar HVar :=
                  ⟨P₀.cons ⟨χ, [.term (.abs a₁ u₁)], [.term (.abs a₂ u₂)]⟩ he_not,
                    st.S, st.ctx, st.subst⟩
                let y := freshIVar (State.usedVars Δ st₁)
                have hy_not : Var.ivar y ∉ State.usedVars Δ st₁ := freshIVar_notMem _
                have hyP : ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a₁) u₁)],
                    [.term (permActTerm (AtomPerm.swap c a₂) u₂)]⟩ ∉ P₀ := fun hm ↦ hy_not
                  (State.mem_usedVars_iff.mpr
                    (Or.inl ⟨_, Finset.mem_cons_of_mem (hb := he_not) hm, AUP.var_mem_vars _⟩))
                rw [hst] at hfin
                exact hfin _ (VNAURStep.absT he_not hcA hfc₁ hfc₂ hy_not hyP)
              | _ => simp at hheq'
            | app f₁ s₁ =>
              cases t₂ with
              | app f₂ s₂ =>
                simp only [headElem_term, headTerm_app, HeadSym.func.injEq] at hheq'
                subst hheq'
                let st₁ : State Atom Func IVar HVar :=
                  ⟨P₀.cons ⟨χ, [.term (.app f₁ s₁)], [.term (.app f₁ s₂)]⟩ he_not,
                    st.S, st.ctx, st.subst⟩
                let Y := freshHVar (State.usedVars Δ st₁)
                have hY_not : Var.hvar Y ∉ State.usedVars Δ st₁ := freshHVar_notMem _
                have hYP : ⟨.hvar Y, s₁, s₂⟩ ∉ P₀ := fun hm ↦ hY_not
                  (State.mem_usedVars_iff.mpr
                    (Or.inl ⟨_, Finset.mem_cons_of_mem (hb := he_not) hm, AUP.var_mem_vars _⟩))
                rw [hst] at hfin
                exact hfin _ (VNAURStep.decT he_not hY_not hYP)
              | _ => simp at hheq'
    · cases χ with
      | ivar x =>
        rcases AUP.isWellSorted_iff.mp (hws _ heP) x rfl with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
        exact hsing ⟨by simpa using congrArg List.length ht₁,
          by simpa using congrArg List.length ht₂⟩
      | hvar X =>
        by_cases hex : ∃ al ∈ R.aligns (hseq l) (hseq r), al ≠ []
        · rcases hex with ⟨al, hal, hne_al⟩
          let st₁ : State Atom Func IVar HVar :=
            ⟨P₀.cons ⟨.hvar X, l, r⟩ he_not, st.S, st.ctx, st.subst⟩
          let Ys := freshHVarList (State.usedVars Δ st₁) (2 * al.length + 1)
          rw [hst] at hfin
          exact hfin _ (VNAURStep.decR he_not hsing hal hne_al (freshHVarList_length _ _)
            (freshHVarList_nodup _ _) (freshHVarList_notMem _ _)
            (P' := P₀ ∪ (decRAUPs Ys al l r).toFinset)
            (fun a ↦ by simp only [Finset.mem_union, List.mem_toFinset]; rfl))
        · push Not at hex
          rw [hst] at hfin
          exact hfin _ (VNAURStep.solR he_not ⟨hnil, hsing, hex⟩ (fun _ ↦ Finset.mem_insert))

end VNAURRules

/-! ### Termination of `VNAU_R` (using exact measure `μ` of Theorem 1) -/

section VNAURTermination

variable {Atom Func IVar HVar : Type*}

private theorem sum_sq_lt_sq_sum_of_two_pos (ns : List ℕ) {a b : ℕ}
    (ha : a < ns.length) (hb : b < ns.length) (hne : a ≠ b)
    (hpa : 1 ≤ ns[a]) (hpb : 1 ≤ ns[b]) :
    (ns.map (· ^ 2)).sum < ns.sum ^ 2 := by
  have hle : ∀ l : List ℕ, (l.map (· ^ 2)).sum ≤ l.sum ^ 2 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, pow_two, Nat.add_mul, Nat.mul_add] at ih ⊢
      omega
  have hstep : ∀ (l : List ℕ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i < j → 1 ≤ l[i] → 1 ≤ l[j] → (l.map (· ^ 2)).sum < l.sum ^ 2 := by
    intro l
    induction l with
    | nil => intro _ _ hi; simp at hi
    | cons x xs ih =>
      intro i j hi hj hij hpi hpj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < xs.length := by simpa using hj
          have hmem_le : ∀ (ys : List ℕ) {z}, z ∈ ys → z ≤ ys.sum := by
            intro ys
            induction ys with
            | nil => intro _ h; cases h
            | cons a ys' ihy =>
              intro z hz
              rcases List.mem_cons.mp hz with rfl | htl
              · simp
              · have := ihy htl; simp; omega
          have hxs_pos : 1 ≤ xs.sum := le_trans hpj (hmem_le xs (List.getElem_mem hj'))
          have hx_pos : 1 ≤ x := hpi
          have hmul : 1 ≤ x * xs.sum := Nat.mul_pos hx_pos hxs_pos
          have hxs_sq := hle xs
          simp only [List.map_cons, List.sum_cons, pow_two, Nat.add_mul, Nat.mul_add] at hxs_sq ⊢
          omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hi' : i' < xs.length := by simpa using hi
          have hj' : j' < xs.length := by simpa using hj
          have hlt := ih i' j' hi' hj' (by omega) hpi hpj
          simp only [List.map_cons, List.sum_cons, pow_two, Nat.add_mul, Nat.mul_add] at hlt ⊢
          omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep ns a b ha hb hlt hpa hpb
  · exact hstep ns b a hb ha hgt hpb hpa

private theorem sum_funcAbsCountHedge_flatMap {α : Type*} (ps : List α)
    (f : α → Hedge Atom Func IVar HVar) :
    (ps.map fun p ↦ funcAbsCountHedge (f p)).sum = funcAbsCountHedge (ps.flatMap f) := by
  induction ps with
  | nil => simp
  | cons p rest ih => simp [ih]

/-- Every `VNAU_R` step strictly decreases the exact 5-tuple measure `stateMeasure` of Theorem 1
(Section 5, `main.tex` L1004). -/
public theorem vnaur_step_measure_lt [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {st st' : State Atom Func IVar HVar} (h : VNAURStep A R Δ st st') :
    stateMeasure st' < stateMeasure st := by
  classical
  cases h with
  | triT hmem =>
    exact vnau_step_measure_lt (A := A) (Δ := Δ) (VNAUStep.triT hmem)
  | triH hmem =>
    exact vnau_step_measure_lt (A := A) (Δ := Δ) (VNAUStep.triH hmem)
  | decT hmem hfresh hY =>
    exact vnau_step_measure_lt (A := A) (Δ := Δ) (VNAUStep.decT hmem hfresh hY)
  | @decR P₀ S Γ σ X s q al Ys P' hmem hnsing hal hne hlen hnodup hfresh hP' =>
    have hval := isAlignment_iff.mp (R.valid (hseq s) (hseq q) al hal)
    have hbnd : ∀ p ∈ al, p.1 < s.length ∧ p.2 < q.length := fun p hp ↦ by
      rcases hval.2.2 p hp with ⟨h₁, h₂, _, _⟩
      exact ⟨by simpa using h₁, by simpa using h₂⟩
    let news := decRAUPs Ys al s q
    have hdisj : Disjoint P₀ news.toFinset := by
      rw [Finset.disjoint_left]
      intro e heP heN
      have hm := List.mem_toFinset.mp heN
      rcases List.getElem_of_mem hm with ⟨k, hk, rfl⟩
      have hkY : k < Ys.length := by simp [news, decRAUPs, hlen] at hk ⊢; omega
      have hYmem : Ys[k] ∈ Ys := List.getElem_mem hkY
      apply hfresh Ys[k] hYmem
      have hvar : news[k].var = .hvar Ys[k] := by simp [news, decRAUPs]
      rw [← hvar]
      exact State.mem_usedVars_iff.mpr
        (Or.inl ⟨news[k], Finset.mem_cons_of_mem (hb := hmem) heP, AUP.var_mem_vars _⟩)
    have hP'_eq : P' = P₀ ∪ news.toFinset := by
      ext e; simp [hP', news]
    have hnews_nodup : news.Nodup := decRAUPs_nodup hnodup
    have hsum_func : ∑ e ∈ P', AUP.funcAbsCount e =
        ∑ e ∈ P₀.cons ⟨.hvar X, s, q⟩ hmem, AUP.funcAbsCount e := by
      rw [hP'_eq, Finset.sum_union hdisj, List.sum_toFinset _ hnews_nodup, Finset.sum_cons]
      have heq_f : (news.map AUP.funcAbsCount).sum = AUP.funcAbsCount ⟨.hvar X, s, q⟩ := by
        have hmap : news.map AUP.funcAbsCount =
            (alignPieces al s q).map fun p ↦ funcAbsCountHedge p.1 + funcAbsCountHedge p.2 := by
          apply List.ext_getElem (by simp [news, decRAUPs, hlen])
          intro i h1 h2; simp [news, decRAUPs, AUP.funcAbsCount_eq]
        rw [hmap, List.sum_map_add, sum_funcAbsCountHedge_flatMap, sum_funcAbsCountHedge_flatMap,
          alignPieces_flatMap_fst al s q hval.1 (fun p hp ↦ (hbnd p hp).1),
          alignPieces_flatMap_snd al s q hval.2.1 (fun p hp ↦ (hbnd p hp).2), AUP.funcAbsCount_eq]
      rw [heq_f, Nat.add_comm]
    have hsum_sq : ∑ e ∈ P', AUP.sqLen e <
        ∑ e ∈ P₀.cons ⟨.hvar X, s, q⟩ hmem, AUP.sqLen e := by
      rw [hP'_eq, Finset.sum_union hdisj, List.sum_toFinset _ hnews_nodup, Finset.sum_cons]
      let ns : List ℕ := (alignPieces al s q).map fun p ↦ p.1.length + p.2.length
      have hmap_sq : news.map AUP.sqLen = ns.map (· ^ 2) := by
        apply List.ext_getElem (by simp [news, decRAUPs, ns, hlen])
        intro i h1 h2; simp [news, decRAUPs, ns, AUP.sqLen_eq]
      have hns_sum : ns.sum = s.length + q.length := by
        have hf1 : ((alignPieces al s q).map (fun p ↦ p.1.length)).sum = s.length := by
          have := congrArg List.length
            (alignPieces_flatMap_fst al s q hval.1 (fun p hp ↦ (hbnd p hp).1))
          simpa [List.length_flatMap] using this
        have hf2 : ((alignPieces al s q).map (fun p ↦ p.2.length)).sum = q.length := by
          have := congrArg List.length
            (alignPieces_flatMap_snd al s q hval.2.1 (fun p hp ↦ (hbnd p hp).2))
          simpa [List.length_flatMap] using this
        simp only [ns, List.sum_map_add, hf1, hf2]
      have hns_len : ns.length = 2 * al.length + 1 := by simp [ns]
      have hal_pos : 1 ≤ al.length := List.length_pos_of_ne_nil hne
      have hpos1 : 1 ≤ ns[1]'(by omega) := by
        have h1 := alignPieces_getElem_odd al s q hbnd 0 (by omega)
        simp [ns, h1]
      have hlt_sq : (ns.map (· ^ 2)).sum < ns.sum ^ 2 := by
        by_cases hal2 : 2 ≤ al.length
        · have hpos3 : 1 ≤ ns[3]'(by omega) := by
            have h3 := alignPieces_getElem_odd al s q hbnd 1 (by omega)
            simp [ns, h3]
          exact sum_sq_lt_sq_sum_of_two_pos ns (a := 1) (b := 3) (by omega) (by omega)
            (by decide) hpos1 hpos3
        · have hal1 : al.length = 1 := by omega
          have h1 := alignPieces_getElem_odd al s q hbnd 0 (by omega)
          have hns1 : ns[1]'(by omega) = 2 := by simp [ns, h1]
          have hge3 : 3 ≤ s.length + q.length := by
            have hs1 : 1 ≤ s.length := by
              have := (hbnd al[0] (List.getElem_mem (by omega))).1; omega
            have hq1 : 1 ≤ q.length := by
              have := (hbnd al[0] (List.getElem_mem (by omega))).2; omega
            by_contra hlt
            exact hnsing ⟨by omega, by omega⟩
          have hsum3 : ∀ l : List ℕ, (hl : l.length = 3) →
              l[0]'(by omega) + l[1]'(by omega) + l[2]'(by omega) = l.sum := by
            intro l hl
            rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩⟩
            · simp at hl
            · simp at hl
            · simp at hl
            · have hr : rest = [] :=
                List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl; omega)
              subst hr; simp; omega
          have hns3 := hsum3 ns (by omega)
          by_cases h0 : 1 ≤ ns[0]'(by omega)
          · exact sum_sq_lt_sq_sum_of_two_pos ns (a := 0) (b := 1) (by omega) (by omega)
              (by decide) h0 hpos1
          · have h2 : 1 ≤ ns[2]'(by omega) := by omega
            exact sum_sq_lt_sq_sum_of_two_pos ns (a := 1) (b := 2) (by omega) (by omega)
              (by decide) hpos1 h2
      rw [hmap_sq, AUP.sqLen_eq]
      dsimp only
      rw [← hns_sum]
      omega
    simp only [stateMeasure_eq, Prod.Lex.toLex_lt_toLex]
    right; refine ⟨hsum_func, ?_⟩
    left; exact hsum_sq
  | absT hmem hcA hfc₁ hfc₂ hfresh hy =>
    exact vnau_step_measure_lt (A := A) (Δ := Δ) (VNAUStep.absT hmem hcA hfc₁ hfc₂ hfresh hy)
  | solT hmem hcond hS' =>
    exact vnau_step_measure_lt (A := A) (Δ := Δ) (VNAUStep.solT hmem hcond hS')
  | @solR P₀ S S' Γ σ X s q hmem hcond _ =>
    simp only [stateMeasure_eq, Prod.Lex.toLex_lt_toLex, Finset.sum_cons,
      AUP.funcAbsCount_eq, AUP.sqLen_eq]
    have hpos : 1 ≤ s.length + q.length := by
      by_contra h0
      have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact hcond.1 ⟨hs, hq⟩
    by_cases hf0 : funcAbsCountHedge s + funcAbsCountHedge q = 0
    · right; refine ⟨by omega, ?_⟩
      left
      have hsq : 1 ≤ (s.length + q.length) ^ 2 := by
        rw [pow_two]; exact Nat.mul_pos hpos hpos
      omega
    · left; omega
  | mer h₁ h₂ hsort hπA hl hr =>
    exact vnau_step_measure_lt (A := A) (Δ := Δ) (VNAUStep.mer h₁ h₂ hsort hπA hl hr)
  | narT hmem hfresh hx =>
    exact vnau_step_measure_lt (A := A) (Δ := Δ) (VNAUStep.narT hmem hfresh hx)

/-- Well-foundedness of `VNAU_R`: no infinite derivation exists from any state. -/
public theorem vnaur_wellFounded [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar) (Δ : FreshCtx Atom IVar HVar) :
    WellFounded (fun st' st : State Atom Func IVar HVar ↦ VNAURStep A R Δ st st') :=
  Subrelation.wf (fun h ↦ vnaur_step_measure_lt h) (InvImage.wf stateMeasure wellFounded_lt)

/-- Finite branching of `VNAURDetStep`: from any state there are only finitely many possible
`VNAU_R` rule applications (Section 5). -/
public theorem vnaur_det_finite_branching [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar) (Δ : FreshCtx Atom IVar HVar)
    (st : State Atom Func IVar HVar) :
    {st' : State Atom Func IVar HVar | VNAURDetStep A R Δ st st'}.Finite := by
  classical
  let S_triT : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.P} ↦
      match e.1 with
      | ⟨χ, [.term (.atom a)], [.term (.atom _)]⟩ =>
        ⟨st.P.erase e.1, st.S, st.ctx, st.subst.comp (Subst.singleVarTerm χ (.atom a))⟩
      | _ => st) '' Set.univ
  let S_triH : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.P} ↦
      match e.1 with
      | ⟨.hvar X, [], []⟩ =>
        ⟨st.P.erase e.1, st.S, st.ctx, st.subst.comp (Subst.singleHVar X [])⟩
      | _ => st) '' Set.univ
  let S_decT : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.P} ↦
      match e.1 with
      | ⟨χ, [.term (.app f s)], [.term (.app _ q)]⟩ =>
        let Y := freshHVar (State.usedVars Δ st)
        ⟨insert ⟨.hvar Y, s, q⟩ (st.P.erase e.1), st.S, st.ctx,
          st.subst.comp (Subst.singleVarTerm χ (.app f [.hvar 1 Y]))⟩
      | _ => st) '' Set.univ
  let S_decR : Set (State Atom Func IVar HVar) :=
    ⋃ e : {e // e ∈ st.P},
      (fun al : {al // IsAlignment (hseq e.1.lhs) (hseq e.1.rhs) al} ↦
        match e.1 with
        | ⟨.hvar X, s, q⟩ =>
          let Ys := freshHVarList (State.usedVars Δ st) (2 * al.1.length + 1)
          ⟨st.P.erase e.1 ∪ (decRAUPs Ys al.1 s q).toFinset, st.S, st.ctx,
            st.subst.comp (Subst.singleHVar X (Ys.map (HedgeElem.hvar 1)))⟩
        | _ => st) '' Set.univ
  let S_absT : Set (State Atom Func IVar HVar) :=
    (fun p : {e // e ∈ st.P} × {c // c ∈ A} ↦
      match p.1.1 with
      | ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ =>
        let y := freshIVar (State.usedVars Δ st)
        ⟨insert ⟨.ivar y, [.term (permActTerm (AtomPerm.swap p.2.1 a) t₁)],
            [.term (permActTerm (AtomPerm.swap p.2.1 b) t₂)]⟩ (st.P.erase p.1.1),
          st.S, st.ctx, st.subst.comp (Subst.singleVarTerm χ (.abs p.2.1 (.ivar 1 y)))⟩
      | _ => st) '' Set.univ
  let S_sol : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.P} ↦
      ⟨st.P.erase e.1, insert e.1 st.S,
        solFreshCtx A Δ e.1.var e.1.lhs e.1.rhs ∪ st.ctx, st.subst⟩) '' Set.univ
  let S_mer : Set (State Atom Func IVar HVar) :=
    (fun p : ({e // e ∈ st.S} × {e // e ∈ st.S}) × {π : AtomPerm Atom // AtomPerm.IsBasedOn A π} ↦
      ⟨st.P, st.S.erase p.1.2.1,
        instCtx st.ctx (Subst.merSubst (Func := Func) p.1.1.1.var p.1.2.1.var p.2.1),
        st.subst.comp (Subst.merSubst (Func := Func) p.1.1.1.var p.1.2.1.var p.2.1)⟩) '' Set.univ
  let S_narT : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.S} ↦
      match e.1 with
      | ⟨.hvar X, [.term t₁], [.term t₂]⟩ =>
        let x := freshIVar (State.usedVars Δ st)
        ⟨st.P, insert ⟨.ivar x, [.term t₁], [.term t₂]⟩ (st.S.erase e.1),
          instCtx st.ctx (Subst.singleHVar (Func := Func) X [.term (.ivar 1 x)]),
          st.subst.comp (Subst.singleHVar X [.term (.ivar 1 x)])⟩
      | _ => st) '' Set.univ
  have hfinPerm : Finite {π : AtomPerm Atom // AtomPerm.IsBasedOn A π} :=
    Set.finite_coe_iff.mpr (AtomPerm.finite_isBasedOn A)
  have hfinDecR : S_decR.Finite := by
    refine Set.finite_iUnion fun e ↦ ?_
    have : Finite {al // IsAlignment (hseq e.1.lhs) (hseq e.1.rhs) al} :=
      Set.finite_coe_iff.mpr (finite_isAlignment (hseq e.1.lhs) (hseq e.1.rhs))
    exact Set.toFinite _
  have hfinAll :
      (S_triT ∪ S_triH ∪ S_decT ∪ S_decR ∪ S_absT ∪ S_sol ∪ S_mer ∪ S_narT).Finite := by
    refine (((((((Set.toFinite _).union (Set.toFinite _)).union (Set.toFinite _)).union
      hfinDecR).union (Set.toFinite _)).union (Set.toFinite _)).union
      (Set.toFinite _)).union (Set.toFinite _)
  refine hfinAll.subset ?_
  intro st' hstep
  cases hstep with
  | @triT P₀ S Γ σ χ a hmem =>
    left; left; left; left; left; left; left
    refine ⟨⟨⟨χ, [.term (.atom a)], [.term (.atom a)]⟩, by simp⟩, trivial, ?_⟩
    simp [hmem]
  | @triH P₀ S Γ σ X hmem =>
    left; left; left; left; left; left; right
    refine ⟨⟨⟨.hvar X, [], []⟩, by simp⟩, trivial, ?_⟩
    simp [hmem]
  | @decT P₀ S Γ σ χ f s q hmem hY =>
    left; left; left; left; left; right
    refine ⟨⟨⟨χ, [.term (.app f s)], [.term (.app f q)]⟩, by simp⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1 <;> simp [Finset.cons_eq_insert]
  | @decR P₀ S Γ σ X s q al P' hmem _ hal _ hP' =>
    left; left; left; left; right
    refine Set.mem_iUnion.mpr ⟨⟨⟨.hvar X, s, q⟩, by simp⟩,
      ⟨al, R.valid (hseq s) (hseq q) al hal⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1
    · ext e; simp [hP']
    · rfl
    · rfl
    · rfl
  | @absT P₀ S Γ σ χ a b c t₁ t₂ hmem hcA _ _ hy =>
    left; left; left; right
    refine ⟨⟨⟨⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩, by simp⟩, ⟨c, hcA⟩⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1 <;> simp [Finset.cons_eq_insert]
  | @solT P₀ S S' Γ σ χ r₁ r₂ hmem _ hS' =>
    left; left; right
    refine ⟨⟨⟨χ, [r₁], [r₂]⟩, by simp⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1
    · rfl
    · ext e; rw [hS', Finset.mem_insert]
    · rfl
    · rfl
  | @solR P₀ S S' Γ σ X s q hmem _ hS' =>
    left; left; right
    refine ⟨⟨⟨.hvar X, s, q⟩, by simp⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1
    · rfl
    · ext e; rw [hS', Finset.mem_insert]
    · rfl
    · rfl
  | @mer P S₀ Γ σ e₁ e₂ π h₁ h₂ _ hπA _ _ =>
    left; right
    refine ⟨⟨⟨⟨e₁, by simp⟩, ⟨e₂, by simp⟩⟩, ⟨π, hπA⟩⟩, trivial, ?_⟩
    have h₂' : e₂ ≠ e₁ ∧ e₂ ∉ S₀ := by simpa [Finset.mem_cons] using h₂
    simp [h₂'.1, h₂'.2]
  | @narT P S₀ Γ σ X t₁ t₂ hmem hx =>
    right
    refine ⟨⟨⟨.hvar X, [.term t₁], [.term t₂]⟩, by simp⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1 <;> simp [Finset.cons_eq_insert]

/-- **Termination of `VNAU_R`** (Section 5): finite branching under canonical fresh-variable
allocation, and strict decrease of `stateMeasure` on every `VNAU_R` step. -/
public theorem vnaur_termination [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar) (Δ : FreshCtx Atom IVar HVar)
    (st : State Atom Func IVar HVar) :
    {st' : State Atom Func IVar HVar | VNAURDetStep A R Δ st st'}.Finite ∧
      ∀ st', VNAURStep A R Δ st st' → stateMeasure st' < stateMeasure st :=
  ⟨vnaur_det_finite_branching A R Δ st, fun _ h ↦ vnaur_step_measure_lt h⟩

end VNAURTermination

end Papers.arxiv_2509_25023
