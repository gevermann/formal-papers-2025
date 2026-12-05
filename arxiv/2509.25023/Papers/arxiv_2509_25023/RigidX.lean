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

public import Papers.arxiv_2509_25023.RigidSoundness

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Rigid Generalization Allowing Consecutive Individual Variables (`VNAU_R^x̃`, Section 6)

This module formalizes Section 6 of Baumgartner and Kutsia (`arXiv:2509.25023`):

- **Definition 4** (`def:rxx-generalization`): rigid generalizations allowing consecutive
  individual variable suspensions while still forbidding any adjacent pair involving a hedge
  variable (`NoConsecHVarSusp`, `IsRXXAlignedWith`, `IsRXXGeneralization`, `IsRXXLGG`);
- the extended calculus `VNAURXStep` (and canonical-allocation variant `VNAURXDetStep`) adding
  rule `Nar-H` (Hedge Narrowing) to `VNAU_R`;
- Termination (`stateMeasureX`, `vnaurx_step_measure_lt`, `vnaurx_wellFounded`,
  `vnaurx_det_finite_branching`, `vnaurx_termination`);
- Soundness (`vnaurx_step_invariant_and_theta`, `vnaurx_soundness`).

## Main definitions

- `NoConsecHVarSusp`, `IsRXXAlignedWith`, `IsRXXGeneralization`, `IsRXXLGG`.
- `freshIVarList`, `narHAUPs`, `VNAURXStep`, `VNAURXDetStep`, `VNAURXDerivStar`,
  `VNAURXDerivPlus`, `IsFinalStateRX`, `stateMeasureX`.

## Main results

- `isRGeneralization_to_isRXXGeneralization`, `isRXXGeneralization_to_isABasedGeneralization`.
- `vnaurx_step_measure_lt`, `vnaurx_wellFounded`, `vnaurx_det_finite_branching`,
  `vnaurx_termination`.
- `vnaurx_soundness`.
-/

public section

namespace Papers.arxiv_2509_25023

/-! ### Definition 4: Allowing consecutive individual variables -/

section Def4

variable {Atom Func IVar HVar : Type*}

/-- Predicate asserting that a hedge contains no two consecutive suspensions involving a hedge
variable (Definition 4, item 1): consecutive individual-variable suspensions are allowed, whereas
adjacent pairs where at least one element is a hedge suspension remain forbidden. -/
public def NoConsecHVarSusp : Hedge Atom Func IVar HVar → Prop
  | [] => True
  | [_] => True
  | r₁ :: r₂ :: rest =>
    ¬ (r₁.isSuspension ∧ r₂.isSuspension ∧ (r₁.isHVarSuspension ∨ r₂.isHVarSuspension)) ∧
    NoConsecHVarSusp (r₂ :: rest)

@[simp] public theorem noConsecHVarSusp_nil :
    NoConsecHVarSusp ([] : Hedge Atom Func IVar HVar) := by
  rw [NoConsecHVarSusp]; trivial

@[simp] public theorem noConsecHVarSusp_singleton
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
    NoConsecHVarSusp [r] := by
  rw [NoConsecHVarSusp]; trivial

public theorem noConsecHVarSusp_cons_cons
    (r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (rest : Hedge Atom Func IVar HVar) :
    NoConsecHVarSusp (r₁ :: r₂ :: rest) ↔
      ¬ (r₁.isSuspension ∧ r₂.isSuspension ∧ (r₁.isHVarSuspension ∨ r₂.isHVarSuspension)) ∧
      NoConsecHVarSusp (r₂ :: rest) := by
  rw [NoConsecHVarSusp]

public theorem noConsecHVarSusp_of_noConsecSusp :
    ∀ w : Hedge Atom Func IVar HVar, NoConsecSusp w → NoConsecHVarSusp w := by
  intro w
  induction w with
  | nil => intro _; simp
  | cons r₁ rest ih =>
    rcases rest with _ | ⟨r₂, rest'⟩
    · intro _; simp
    · intro h
      rw [noConsecSusp_cons_cons] at h
      rw [noConsecHVarSusp_cons_cons]
      exact ⟨fun ⟨a, b, _⟩ ↦ h.1 ⟨a, b⟩, ih h.2⟩

/-- Inductive structural witness for **Definition 4** (`def:rxx-generalization`), matching
Definition 3 except that consecutive individual variable suspensions are permitted. -/
public inductive IsRXXAlignedWith [DecidableEq Atom]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ Δ' : FreshCtx Atom IVar HVar)
    (σ₁ σ₂ : Subst Atom Func IVar HVar) :
    Hedge Atom Func IVar HVar → Hedge Atom Func IVar HVar →
    Hedge Atom Func IVar HVar → Prop
  | empty (s q w : Hedge Atom Func IVar HVar) :
      (∀ al ∈ R.aligns (hseq s) (hseq q), al = []) →
      NoConsecHVarSusp w → stripSusp w = [] →
      AlphaEqHedge Δ (σ₁.applyHedge w) s →
      AlphaEqHedge Δ' (σ₂.applyHedge w) q →
      IsRXXAlignedWith A R Δ Δ' σ₁ σ₂ s q w
  | aligned (s q w : Hedge Atom Func IVar HVar) (al : List (ℕ × ℕ)) :
      al ∈ R.aligns (hseq s) (hseq q) →
      NoConsecHVarSusp w →
      (hlen : (stripSusp w).length = al.length) →
      (∀ (k : ℕ) (hk : k ≤ al.length),
        AlphaEqHedge Δ
          (σ₁.applyHedge ((splitByRigid w)[2 * k]'(by rw [splitByRigid_length, hlen]; omega)))
          ((alignPieces al s q)[2 * k]'(by rw [alignPieces_length]; omega)).1 ∧
        AlphaEqHedge Δ'
          (σ₂.applyHedge ((splitByRigid w)[2 * k]'(by rw [splitByRigid_length, hlen]; omega)))
          ((alignPieces al s q)[2 * k]'(by rw [alignPieces_length]; omega)).2) →
      (∀ (k : ℕ) (hk : k < al.length),
        let t := (stripSusp w)[k]'(by rw [hlen]; exact hk)
        ∃ (hi : al[k].1 < s.length) (hj : al[k].2 < q.length),
          headTerm t = headElem (s[al[k].1]'hi) ∧
          AlphaEqHedge Δ (σ₁.applyHedge [.term t]) [s[al[k].1]'hi] ∧
          AlphaEqHedge Δ' (σ₂.applyHedge [.term t]) [q[al[k].2]'hj] ∧
          (∀ f w_k, t = .app f w_k →
            ∃ s_k q_k, s[al[k].1]'hi = .term (.app f s_k) ∧
              q[al[k].2]'hj = .term (.app f q_k)) ∧
          (∀ a w_k, t = .abs a w_k →
            ∃ b b' s_k q_k, s[al[k].1]'hi = .term (.abs b s_k) ∧
              q[al[k].2]'hj = .term (.abs b' q_k))) →
      (∀ (k : ℕ) (hk : k < al.length) (hi : al[k].1 < s.length) (hj : al[k].2 < q.length)
          (f : Func) (w_k s_k q_k : Hedge Atom Func IVar HVar),
        (stripSusp w)[k]'(by rw [hlen]; exact hk) = .app f w_k →
        s[al[k].1]'hi = .term (.app f s_k) →
        q[al[k].2]'hj = .term (.app f q_k) →
        IsRXXAlignedWith A R Δ Δ' σ₁ σ₂ s_k q_k w_k) →
      (∀ (k : ℕ) (hk : k < al.length) (hi : al[k].1 < s.length) (hj : al[k].2 < q.length)
          (a b b' : Atom) (w_k s_k q_k : Term Atom Func IVar HVar),
        (stripSusp w)[k]'(by rw [hlen]; exact hk) = .abs a w_k →
        s[al[k].1]'hi = .term (.abs b s_k) →
        q[al[k].2]'hj = .term (.abs b' q_k) →
        IsRXXAlignedWith A R Δ Δ' σ₁ σ₂
          [.term (permActTerm (AtomPerm.swap a b) s_k)]
          [.term (permActTerm (AtomPerm.swap a b') q_k)]
          [.term w_k]) →
      IsRXXAlignedWith A R Δ Δ' σ₁ σ₂ s q w

/-- **Definition 4 (`def:rxx-generalization`)**: `A`-based rigid generalization allowing
consecutive individual variable suspensions. -/
public def IsRXXGeneralization [DecidableEq Atom]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (T U G : TermInCtx Atom Func IVar HVar) : Prop :=
  G.IsBasedOn A ∧
  ∃ σ₁ σ₂ : Subst Atom Func IVar HVar,
    (∀ p ∈ G.ctx, FreshHedge T.ctx p.1 (σ₁.applyVar p.2)) ∧
    (∀ p ∈ G.ctx, FreshHedge U.ctx p.1 (σ₂.applyVar p.2)) ∧
    IsRXXAlignedWith A R T.ctx U.ctx σ₁ σ₂ T.term U.term G.term

public theorem isRXXGeneralization_iff [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {T U G : TermInCtx Atom Func IVar HVar} :
    IsRXXGeneralization A R T U G ↔
      G.IsBasedOn A ∧
      ∃ σ₁ σ₂ : Subst Atom Func IVar HVar,
        (∀ p ∈ G.ctx, FreshHedge T.ctx p.1 (σ₁.applyVar p.2)) ∧
        (∀ p ∈ G.ctx, FreshHedge U.ctx p.1 (σ₂.applyVar p.2)) ∧
        IsRXXAlignedWith A R T.ctx U.ctx σ₁ σ₂ T.term U.term G.term := Iff.rfl

public theorem isRAlignedWith_to_isRXXAlignedWith [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ Δ' : FreshCtx Atom IVar HVar} {σ₁ σ₂ : Subst Atom Func IVar HVar}
    {s q w : Hedge Atom Func IVar HVar}
    (h : IsRAlignedWith A R Δ Δ' σ₁ σ₂ s q w) :
    IsRXXAlignedWith A R Δ Δ' σ₁ σ₂ s q w := by
  induction h with
  | empty s q w hR hno hstr h1 h2 =>
    exact IsRXXAlignedWith.empty s q w hR (noConsecHVarSusp_of_noConsecSusp w hno) hstr h1 h2
  | aligned s q w al hal hno hlen hgaps hmatch _ _ ih_app ih_abs =>
    exact IsRXXAlignedWith.aligned s q w al hal (noConsecHVarSusp_of_noConsecSusp w hno)
      hlen hgaps hmatch ih_app ih_abs

public theorem isRGeneralization_to_isRXXGeneralization [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {T U G : TermInCtx Atom Func IVar HVar}
    (h : IsRGeneralization A R T U G) :
    IsRXXGeneralization A R T U G := by
  rcases isRGeneralization_iff.mp h with ⟨hA, σ₁, σ₂, hf₁, hf₂, hal⟩
  exact ⟨hA, σ₁, σ₂, hf₁, hf₂, isRAlignedWith_to_isRXXAlignedWith hal⟩

public theorem isRXXAlignedWith_alphaEq [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ Δ' : FreshCtx Atom IVar HVar} {σ₁ σ₂ : Subst Atom Func IVar HVar}
    {s q w : Hedge Atom Func IVar HVar}
    (h : IsRXXAlignedWith A R Δ Δ' σ₁ σ₂ s q w) :
    AlphaEqHedge Δ (σ₁.applyHedge w) s ∧ AlphaEqHedge Δ' (σ₂.applyHedge w) q := by
  cases h with
  | empty _ _ _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
  | aligned _ _ _ al hal _ hlen hgaps hmatch _ _ =>
    have hval := isAlignment_iff.mp (R.valid (hseq s) (hseq q) al hal)
    have hbnd : ∀ p ∈ al, p.1 < s.length ∧ p.2 < q.length := fun p hp ↦ by
      rcases hval.2.2 p hp with ⟨h₁, h₂, _, _⟩
      exact ⟨by simpa using h₁, by simpa using h₂⟩
    have hflat_s : (alignPieces al s q).flatMap Prod.fst = s :=
      alignPieces_flatMap_fst al s q hval.1 (fun p hp ↦ (hbnd p hp).1)
    have hflat_q : (alignPieces al s q).flatMap Prod.snd = q :=
      alignPieces_flatMap_snd al s q hval.2.1 (fun p hp ↦ (hbnd p hp).2)
    have hflat_w : (splitByRigid w).flatMap id = w := splitByRigid_flatMap w
    have hlen_eq : (splitByRigid w).length = (alignPieces al s q).length := by
      rw [splitByRigid_length, alignPieces_length, hlen]
    have hpiece : ∀ (m : ℕ) (hm : m < (splitByRigid w).length),
        AlphaEqHedge Δ (σ₁.applyHedge (splitByRigid w)[m])
          ((alignPieces al s q)[m]'(by rw [← hlen_eq]; exact hm)).1 ∧
        AlphaEqHedge Δ' (σ₂.applyHedge (splitByRigid w)[m])
          ((alignPieces al s q)[m]'(by rw [← hlen_eq]; exact hm)).2 := by
      intro m hm
      obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
      · have hk : k ≤ al.length := by rw [splitByRigid_length, hlen] at hm; omega
        exact hgaps k hk
      · have hk : k < al.length := by rw [splitByRigid_length, hlen] at hm; omega
        have hw : (splitByRigid w)[2 * k + 1]'hm =
            [.term ((stripSusp w)[k]'(by rw [hlen]; exact hk))] := by
          simpa [splitByRigid_eq_aux] using
            splitByRigidAux_odd_eq [] w k (by rw [hlen]; exact hk)
        have hp : (alignPieces al s q)[2 * k + 1]'(by rw [← hlen_eq]; exact hm) =
            ([s[al[k].1]'(hbnd al[k] (List.getElem_mem hk)).1],
             [q[al[k].2]'(hbnd al[k] (List.getElem_mem hk)).2]) :=
          alignPieces_getElem_odd al s q hbnd k hk
        rw [hw, hp]
        rcases hmatch k hk with ⟨_, _, _, h1, h2, _, _⟩
        exact ⟨h1, h2⟩
    have hflatMap_apply : ∀ (σ : Subst Atom Func IVar HVar) (ls : List (Hedge Atom Func IVar HVar)),
        σ.applyHedge (ls.flatMap id) = (ls.map σ.applyHedge).flatMap id := by
      intro σ ls
      induction ls with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, id_eq, Subst.applyHedge_append, List.map_cons, ih]
    have hfold : ∀ (Δ₀ : FreshCtx Atom IVar HVar) (ls₁ ls₂ : List (Hedge Atom Func IVar HVar)),
        (hl : ls₁.length = ls₂.length) →
        (∀ m (hm : m < ls₁.length), AlphaEqHedge Δ₀ ls₁[m] (ls₂[m]'(by rw [← hl]; exact hm))) →
        AlphaEqHedge Δ₀ (ls₁.flatMap id) (ls₂.flatMap id) := by
      intro Δ₀ ls₁
      induction ls₁ with
      | nil =>
        intro ls₂ hl _
        have hnil := List.eq_nil_of_length_eq_zero hl.symm; subst hnil; simp
      | cons a₁ t₁ ih =>
        intro ls₂ hl hpt
        rcases ls₂ with _ | ⟨a₂, t₂⟩; · simp at hl
        simp only [List.flatMap_cons, id_eq]
        exact alphaEqHedge_append (hpt 0 (by simp))
          (ih t₂ (by simpa using hl) (fun m hm ↦ hpt (m + 1) (Nat.add_lt_add_right hm 1)))
    have hfst_map : ((alignPieces al s q).map Prod.fst).flatMap id =
        (alignPieces al s q).flatMap Prod.fst := by rw [List.flatMap_map]; rfl
    have hsnd_map : ((alignPieces al s q).map Prod.snd).flatMap id =
        (alignPieces al s q).flatMap Prod.snd := by rw [List.flatMap_map]; rfl
    constructor
    · rw [← hflat_w, hflatMap_apply, ← hflat_s, ← hfst_map]
      refine hfold Δ _ _ (by simp [hlen_eq]) (fun m hm ↦ ?_)
      have hm' : m < (splitByRigid w).length := by simpa using hm
      simpa [List.getElem_map] using (hpiece m hm').1
    · rw [← hflat_w, hflatMap_apply, ← hflat_q, ← hsnd_map]
      refine hfold Δ' _ _ (by simp [hlen_eq]) (fun m hm ↦ ?_)
      have hm' : m < (splitByRigid w).length := by simpa using hm
      simpa [List.getElem_map] using (hpiece m hm').2

public theorem isRXXGeneralization_to_isABasedGeneralization [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {T U G : TermInCtx Atom Func IVar HVar}
    (h : IsRXXGeneralization A R T U G) :
    IsABasedGeneralization A T U G := by
  rcases h with ⟨hA, σ₁, σ₂, hf₁, hf₂, hal⟩
  rcases isRXXAlignedWith_alphaEq hal with ⟨heq₁, heq₂⟩
  rw [isABasedGeneralization_iff, isGeneralization_iff, moreGeneral_iff, moreGeneral_iff]
  exact ⟨hA, ⟨σ₁, hf₁, heq₁⟩, ⟨σ₂, hf₂, heq₂⟩⟩

/-- Least general `A`-based rigid generalization allowing consecutive individual variables. -/
public def IsRXXLGG [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (T U G : TermInCtx Atom Func IVar HVar) : Prop :=
  IsRXXGeneralization A R T U G ∧
  ∀ G', IsRXXGeneralization A R T U G' → ¬ StrictlyMoreGeneral G G'

end Def4

/-! ### Extended calculus `VNAU_R^x̃` (`Nar-H`), Termination, and Soundness -/

section VNAURX

variable {Atom Func IVar HVar : Type*}

/-- Canonical list of `n` pairwise distinct fresh individual variables outside `used`. -/
public noncomputable def freshIVarList [DecidableEq IVar] [DecidableEq HVar] [Infinite IVar]
    (used : Finset (Var IVar HVar)) : ℕ → List IVar
  | 0 => []
  | n + 1 =>
    let x := freshIVar used
    x :: freshIVarList (insert (Var.ivar x) used) n

public theorem freshIVarList_length [DecidableEq IVar] [DecidableEq HVar] [Infinite IVar]
    (used : Finset (Var IVar HVar)) (n : ℕ) :
    (freshIVarList used n).length = n := by
  induction n generalizing used with
  | zero => rfl
  | succ n ih => simp [freshIVarList, ih]

public theorem freshIVarList_notMem [DecidableEq IVar] [DecidableEq HVar] [Infinite IVar]
    (used : Finset (Var IVar HVar)) (n : ℕ) :
    ∀ x ∈ freshIVarList used n, Var.ivar x ∉ used := by
  induction n generalizing used with
  | zero => intro _ h; simp [freshIVarList] at h
  | succ n ih =>
    intro x hx
    simp only [freshIVarList, List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact freshIVar_notMem used
    · exact fun hm ↦ ih (insert (Var.ivar (freshIVar used)) used) x htl
        (Finset.mem_insert_of_mem hm)

public theorem freshIVarList_nodup [DecidableEq IVar] [DecidableEq HVar] [Infinite IVar]
    (used : Finset (Var IVar HVar)) (n : ℕ) :
    (freshIVarList used n).Nodup := by
  induction n generalizing used with
  | zero => simp [freshIVarList]
  | succ n ih =>
    simp only [freshIVarList, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, ih _⟩
    exact freshIVarList_notMem (insert (Var.ivar (freshIVar used)) used) n
      (freshIVar used) hm (Finset.mem_insert_self _ _)

/-- Build the list of individual AUPs `[x₁ : t₁ ≜ s₁, ..., xₙ : tₙ ≜ sₙ]` introduced by `Nar-H`. -/
public def narHAUPs (xs : List IVar) (ts ss : List (Term Atom Func IVar HVar)) :
    List (AUP Atom Func IVar HVar) :=
  List.zipWith (fun x p ↦ ⟨.ivar x, [.term p.1], [.term p.2]⟩) xs (List.zip ts ss)

@[simp] public theorem narHAUPs_nil :
    narHAUPs ([] : List IVar) ([] : List (Term Atom Func IVar HVar))
      ([] : List (Term Atom Func IVar HVar)) = [] := by
  simp [narHAUPs]

@[simp] public theorem narHAUPs_cons (x : IVar) (xs : List IVar)
    (t s : Term Atom Func IVar HVar) (ts ss : List (Term Atom Func IVar HVar)) :
    narHAUPs (x :: xs) (t :: ts) (s :: ss) =
      ⟨.ivar x, [.term t], [.term s]⟩ :: narHAUPs xs ts ss := by
  simp [narHAUPs]

public theorem narHAUPs_length {xs : List IVar} {ts ss : List (Term Atom Func IVar HVar)}
    (hl1 : xs.length = ts.length) (hl2 : ts.length = ss.length) :
    (narHAUPs xs ts ss).length = ts.length := by
  simp [narHAUPs, hl1, hl2]

public theorem narHAUPs_nodup {xs : List IVar} {ts ss : List (Term Atom Func IVar HVar)}
    (hnodup : xs.Nodup) (hl1 : xs.length = ts.length) (hl2 : ts.length = ss.length) :
    (narHAUPs xs ts ss).Nodup := by
  have hmap : (narHAUPs xs ts ss).map AUP.var = xs.map Var.ivar := by
    apply List.ext_getElem (by simp [narHAUPs, hl1, hl2])
    intro i h1 h2; simp [narHAUPs]
  have hvar : ((narHAUPs xs ts ss).map AUP.var).Nodup := by
    rw [hmap]
    exact hnodup.map (fun _ _ h ↦ Var.ivar.inj h)
  exact List.Nodup.of_map AUP.var hvar

/-- Single-step transition relation of `VNAU_R^x̃` (Section 6), extending `VNAU_R` with rule
`Nar-H` (Hedge Narrowing, `main.tex` L1078–1090). -/
public inductive VNAURXStep [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :
    State Atom Func IVar HVar → State Atom Func IVar HVar → Prop
  | ofR {st st' : State Atom Func IVar HVar} (h : VNAURStep A R Δ st st') :
      VNAURXStep A R Δ st st'
  | narH {P S₀ S' : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      {ts ss : List (Term Atom Func IVar HVar)} {xs : List IVar}
      (hmem : ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩ ∉ S₀)
      (hlen : ts.length = ss.length)
      (hpos : 1 ≤ ts.length)
      (hxs_len : xs.length = ts.length)
      (hxs_nodup : xs.Nodup)
      (hfresh : ∀ x ∈ xs, Var.ivar x ∉ State.usedVars Δ
        ⟨P, S₀.cons ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩ hmem, Γ, σ⟩)
      (hS' : ∀ e, e ∈ S' ↔ e ∈ S₀ ∨ e ∈ narHAUPs xs ts ss) :
      VNAURXStep A R Δ
        ⟨P, S₀.cons ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩ hmem, Γ, σ⟩
        ⟨P, S',
          instCtx Γ (Subst.singleHVar (Func := Func) X (xs.map fun x ↦ .term (.ivar 1 x))),
          σ.comp (Subst.singleHVar X (xs.map fun x ↦ .term (.ivar 1 x)))⟩

/-- Reflexive-transitive closure `⟹*` of `VNAURXStep`. -/
public abbrev VNAURXDerivStar [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :=
  Relation.ReflTransGen (VNAURXStep A R Δ)

/-- Transitive closure `⟹⁺` of `VNAURXStep`. -/
public abbrev VNAURXDerivPlus [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :=
  Relation.TransGen (VNAURXStep A R Δ)

/-- A state is final for `VNAU_R^x̃` iff no `VNAURXStep` rule applies to it. -/
public def IsFinalStateRX [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) (st : State Atom Func IVar HVar) : Prop :=
  ∀ st', ¬ VNAURXStep A R Δ st st'

/-- Canonical fresh-variable allocation variant `VNAURXDetStep` for finite branching. -/
public inductive VNAURXDetStep [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :
    State Atom Func IVar HVar → State Atom Func IVar HVar → Prop
  | ofR {st st' : State Atom Func IVar HVar} (h : VNAURDetStep A R Δ st st') :
      VNAURXDetStep A R Δ st st'
  | narH {P S₀ S' : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      {ts ss : List (Term Atom Func IVar HVar)}
      (hmem : ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩ ∉ S₀)
      (hlen : ts.length = ss.length)
      (hpos : 1 ≤ ts.length)
      (hS' : ∀ e, e ∈ S' ↔ e ∈ S₀ ∨ e ∈ narHAUPs
        (freshIVarList (State.usedVars Δ
          ⟨P, S₀.cons ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩ hmem, Γ, σ⟩)
          ts.length) ts ss) :
      VNAURXDetStep A R Δ
        ⟨P, S₀.cons ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩ hmem, Γ, σ⟩
        ⟨P, S',
          instCtx Γ (Subst.singleHVar (Func := Func) X
            ((freshIVarList (State.usedVars Δ
              ⟨P, S₀.cons ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩ hmem, Γ, σ⟩)
              ts.length).map fun x ↦ .term (.ivar 1 x))),
          σ.comp (Subst.singleHVar X
            ((freshIVarList (State.usedVars Δ
              ⟨P, S₀.cons ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩ hmem, Γ, σ⟩)
              ts.length).map fun x ↦ .term (.ivar 1 x)))⟩

/-- Termination measure for `VNAU_R^x̃`: swaps the final two components of `stateMeasure` to
`(μ₁, μ₂, μ₃, hvarCount(S), |S|)` so that `Nar-H` (which replaces one hedge variable by `n`
individual variables) strictly decreases component 4 while `Mer` decreases component 4 or 5. -/
public def stateMeasureX (st : State Atom Func IVar HVar) : Measure :=
  toLex (∑ e ∈ st.P, AUP.funcAbsCount e,
    toLex (∑ e ∈ st.P, AUP.sqLen e,
      toLex (st.P.card,
        toLex (∑ e ∈ st.S, AUP.hvarCount e, st.S.card))))

private theorem sum_hvarCountTerm_eq (ts : List (Term Atom Func IVar HVar)) :
    (ts.map hvarCountTerm).sum = hvarCountHedge (ts.map HedgeElem.term) := by
  induction ts with
  | nil => simp
  | cons t rest ih => simp [ih]

/-- Every `VNAU_R^x̃` step strictly decreases `stateMeasureX`. -/
public theorem vnaurx_step_measure_lt [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {st st' : State Atom Func IVar HVar} (h : VNAURXStep A R Δ st st') :
    stateMeasureX st' < stateMeasureX st := by
  classical
  cases h with
  | ofR hR =>
    have hlt := vnaur_step_measure_lt hR
    rw [stateMeasure_eq, stateMeasure_eq] at hlt
    cases hR with
    | triT _ | triH _ | decT _ _ _ | decR _ _ _ _ _ _ _ _ | absT _ _ _ _ _ _ =>
      simp only [Prod.Lex.toLex_lt_toLex] at hlt
      simp only [stateMeasureX, Prod.Lex.toLex_lt_toLex]
      rcases hlt with h1 | ⟨he1, h2 | ⟨he2, h3 | ⟨_, h45⟩⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨he1, Or.inl h2⟩
      · exact Or.inr ⟨he1, Or.inr ⟨he2, Or.inl h3⟩⟩
      · omega
    | solT _ _ _ | solR _ _ _ =>
      simp only [Prod.Lex.toLex_lt_toLex] at hlt
      simp only [stateMeasureX, Prod.Lex.toLex_lt_toLex]
      rcases hlt with h1 | ⟨he1, h2 | ⟨he2, h3 | ⟨he3, _⟩⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨he1, Or.inl h2⟩
      · exact Or.inr ⟨he1, Or.inr ⟨he2, Or.inl h3⟩⟩
      · simp only [Finset.card_cons] at he3; omega
    | @mer P S₀ Γ σ e₁ e₂ π h₁ h₂ _ _ _ _ =>
      simp only [stateMeasureX, Prod.Lex.toLex_lt_toLex, Finset.sum_cons, Finset.card_cons]
      right; refine ⟨trivial, ?_⟩
      right; refine ⟨trivial, ?_⟩
      right; refine ⟨trivial, ?_⟩
      by_cases hc : e₂.hvarCount = 0
      · right; exact ⟨by omega, by omega⟩
      · left; omega
    | @narT P S₀ Γ σ X t₁ t₂ x hmem _ hx =>
      simp only [stateMeasureX, Prod.Lex.toLex_lt_toLex, Finset.sum_cons, AUP.hvarCount_eq]
      right; refine ⟨trivial, ?_⟩
      right; refine ⟨trivial, ?_⟩
      right; refine ⟨trivial, ?_⟩
      left; omega
  | @narH P S₀ S' Γ σ X ts ss xs hmem hlen _ hxs_len hxs_nodup hfresh hS' =>
    let news := narHAUPs xs ts ss
    have hdisj : Disjoint S₀ news.toFinset := by
      rw [Finset.disjoint_left]
      intro e heS heN
      have hm := List.mem_toFinset.mp heN
      rcases List.getElem_of_mem hm with ⟨k, hk, rfl⟩
      have hkx : k < xs.length := by simp [news, narHAUPs, hxs_len, hlen] at hk ⊢; omega
      apply hfresh xs[k] (List.getElem_mem hkx)
      have hvar : news[k].var = .ivar xs[k] := by simp [news, narHAUPs]
      rw [← hvar]
      exact State.mem_usedVars_iff.mpr
        (Or.inr (Or.inl ⟨news[k], Finset.mem_cons_of_mem (hb := hmem) heS, AUP.var_mem_vars _⟩))
    have hS'_eq : S' = S₀ ∪ news.toFinset := by ext e; simp [hS', news]
    have hnodup : news.Nodup := narHAUPs_nodup hxs_nodup hxs_len hlen
    have hsum_hv : (news.map AUP.hvarCount).sum =
        hvarCountHedge (ts.map HedgeElem.term) + hvarCountHedge (ss.map HedgeElem.term) := by
      have hmap : news.map AUP.hvarCount =
          (List.zip ts ss).map fun p ↦ hvarCountTerm p.1 + hvarCountTerm p.2 := by
        apply List.ext_getElem (by simp [news, narHAUPs, hxs_len, hlen])
        intro i h1 h2
        simp [news, narHAUPs, AUP.hvarCount_eq]
      have h1 : ((List.zip ts ss).map fun p ↦ hvarCountTerm p.1) = ts.map hvarCountTerm := by
        have hm : ((List.zip ts ss).map fun p ↦ hvarCountTerm p.1) =
            ((List.zip ts ss).map Prod.fst).map hvarCountTerm := by
          rw [List.map_map]; rfl
        rw [hm, List.map_fst_zip (by omega)]
      have h2 : ((List.zip ts ss).map fun p ↦ hvarCountTerm p.2) = ss.map hvarCountTerm := by
        have hm : ((List.zip ts ss).map fun p ↦ hvarCountTerm p.2) =
            ((List.zip ts ss).map Prod.snd).map hvarCountTerm := by
          rw [List.map_map]; rfl
        rw [hm, List.map_snd_zip (by omega)]
      rw [hmap, List.sum_map_add, h1, h2, sum_hvarCountTerm_eq, sum_hvarCountTerm_eq]
    simp only [stateMeasureX, Prod.Lex.toLex_lt_toLex]
    right; refine ⟨trivial, ?_⟩
    right; refine ⟨trivial, ?_⟩
    right; refine ⟨trivial, ?_⟩
    left
    rw [hS'_eq, Finset.sum_union hdisj, List.sum_toFinset _ hnodup, Finset.sum_cons, hsum_hv,
      AUP.hvarCount_eq]
    dsimp only
    omega

/-- Well-foundedness of `VNAU_R^x̃`. -/
public theorem vnaurx_wellFounded [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar) (Δ : FreshCtx Atom IVar HVar) :
    WellFounded (fun st' st : State Atom Func IVar HVar ↦ VNAURXStep A R Δ st st') :=
  Subrelation.wf (fun h ↦ vnaurx_step_measure_lt h) (InvImage.wf stateMeasureX wellFounded_lt)

/-- Helper: extract a list of individual terms from a hedge if every element is `.term`. -/
private def hedgeToTerms? :
    Hedge Atom Func IVar HVar → Option (List (Term Atom Func IVar HVar))
  | [] => some []
  | .hvar _ _ :: _ => none
  | .term t :: rest => (hedgeToTerms? rest).map (t :: ·)

private theorem hedgeToTerms?_map_term (ts : List (Term Atom Func IVar HVar)) :
    hedgeToTerms? (ts.map HedgeElem.term) = some ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [hedgeToTerms?, ih]

/-- Finite branching of `VNAURXDetStep`. -/
public theorem vnaurx_det_finite_branching [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar) (Δ : FreshCtx Atom IVar HVar)
    (st : State Atom Func IVar HVar) :
    {st' : State Atom Func IVar HVar | VNAURXDetStep A R Δ st st'}.Finite := by
  classical
  let S_narH : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.S} ↦
      match e.1.var, hedgeToTerms? e.1.lhs, hedgeToTerms? e.1.rhs with
      | .hvar X, some ts, some ss =>
        let xs := freshIVarList (State.usedVars Δ st) ts.length
        ⟨st.P, st.S.erase e.1 ∪ (narHAUPs xs ts ss).toFinset,
          instCtx st.ctx (Subst.singleHVar (Func := Func) X (xs.map fun x ↦ .term (.ivar 1 x))),
          st.subst.comp (Subst.singleHVar X (xs.map fun x ↦ .term (.ivar 1 x)))⟩
      | _, _, _ => st) '' Set.univ
  have hfin := (vnaur_det_finite_branching A R Δ st).union (Set.toFinite S_narH)
  refine hfin.subset ?_
  intro st' hstep
  cases hstep with
  | ofR hR => exact Or.inl hR
  | @narH P S₀ S' Γ σ X ts ss hmem hlen _ hS' =>
    right
    refine ⟨⟨⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩, by simp⟩, trivial, ?_⟩
    simp only [hedgeToTerms?_map_term, Finset.erase_cons]
    ext1
    · rfl
    · ext e; simp [hS']
    · rfl
    · rfl

/-- **Termination of `VNAU_R^x̃`** (Section 6). -/
public theorem vnaurx_termination [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar) (Δ : FreshCtx Atom IVar HVar)
    (st : State Atom Func IVar HVar) :
    {st' : State Atom Func IVar HVar | VNAURXDetStep A R Δ st st'}.Finite ∧
      ∀ st', VNAURXStep A R Δ st st' → stateMeasureX st' < stateMeasureX st :=
  ⟨vnaurx_det_finite_branching A R Δ st, fun _ h ↦ vnaurx_step_measure_lt h⟩

private theorem varsHedge_apply_subsetX [DecidableEq IVar] [DecidableEq HVar]
    {θ : Subst Atom Func IVar HVar} {V V' : Finset (Var IVar HVar)}
    (hmap : ∀ v, v ∈ V → varsHedge (θ.applyVar v) ⊆ V') :
    ∀ u : Hedge Atom Func IVar HVar, varsHedge u ⊆ V → varsHedge (θ.applyHedge u) ⊆ V' := by
  have hall :
      (∀ t : Term Atom Func IVar HVar, varsTerm t ⊆ V → varsTerm (θ.applyTerm t) ⊆ V') ∧
      (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
        varsElem r ⊆ V → varsHedge (θ.applyElem r) ⊆ V') ∧
      (∀ s : Hedge Atom Func IVar HVar, varsHedge s ⊆ V → varsHedge (θ.applyHedge s) ⊆ V') := by
    refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro π x hx; simpa using hmap (.ivar x) (hx (by simp))
    · intro a t ih h; rw [varsTerm_abs] at h; rw [Subst.applyTerm_abs, varsTerm_abs]; exact ih h
    · intro f s ih h; rw [varsTerm_app] at h; rw [Subst.applyTerm_app, varsTerm_app]; exact ih h
    · intro π X hX; simpa using hmap (.hvar X) (hX (by simp))
    · intro t ih ht; rw [varsElem_term] at ht; simpa using ih ht
    · intro _; simp
    · intro r s ihr ihs hrs
      simp only [varsHedge_cons, Finset.union_subset_iff] at hrs
      simp only [Subst.applyHedge_cons, varsHedge_append, Finset.union_subset_iff]
      exact ⟨ihr hrs.1, ihs hrs.2⟩
  exact hall.2.2

private theorem notMem_comp_domX {σ θ : Subst Atom Func IVar HVar} {v : Var IVar HVar}
    (hσ : v ∉ σ.dom) (hθ : v ∉ θ.dom) : v ∉ (σ.comp θ).dom := by
  have h1 := Subst.applyVar_eq_of_notMem_dom hσ
  have h2 := Subst.applyVar_eq_of_notMem_dom hθ
  cases v with
  | ivar x =>
    rw [Subst.mem_dom_ivar]; push Not
    simp only [Subst.applyVar_ivar, Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq,
      and_true] at h1 h2
    simp [h1, h2]
  | hvar X =>
    rw [Subst.mem_dom_hvar]; push Not
    simp only [Subst.applyVar_hvar, Hedge.ofVar_hvar] at h1 h2
    simp [h1, h2]

private theorem minFreshHedge_ivars [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (a : Atom) (xs : List IVar) :
    ∀ {Γ₀ : FreshCtx Atom IVar HVar},
      minFreshHedge (Func := Func) (HVar := HVar) a (xs.map fun x ↦ .term (.ivar 1 x)) = some Γ₀ →
      ∀ q ∈ Γ₀, ∃ x ∈ xs, q = (a, .ivar x) := by
  intro Γ₀ hmin q hq
  have hfr : FreshHedge (xs.toFinset.image fun x ↦ (a, Var.ivar x)) a
      (xs.map fun x ↦ HedgeElem.term (Term.ivar (Func := Func) (HVar := HVar) 1 x)) := by
    have haux : ∀ ys : List IVar, (∀ x ∈ ys, x ∈ xs) →
        FreshHedge (xs.toFinset.image fun x ↦ (a, Var.ivar x)) a
          (ys.map fun x ↦ HedgeElem.term (Term.ivar (Func := Func) (HVar := HVar) 1 x)) := by
      intro ys hsub
      induction ys with
      | nil => simp
      | cons y rest ih =>
        simp only [List.map_cons, freshHedge_cons, freshElem_term, freshTerm_ivar, inv_one,
          AtomPerm.apply_one]
        exact ⟨Finset.mem_image.mpr
            ⟨y, List.mem_toFinset.mpr (hsub y (List.mem_cons_self ..)), rfl⟩,
          ih (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz))⟩
    exact haux xs (fun _ h ↦ h)
  rcases (freshHedge_iff_minFresh _ _ _).mp hfr with ⟨Γ₁, hmin₁, hsub⟩
  rw [hmin, Option.some.injEq] at hmin₁
  have hm := hsub (hmin₁ ▸ hq)
  rcases Finset.mem_image.mp hm with ⟨x, hx, hxq⟩
  exact ⟨x, List.mem_toFinset.mp hx, hxq.symm⟩

private theorem mem_varsHedge_map_term [DecidableEq IVar] [DecidableEq HVar]
    {ts : List (Term Atom Func IVar HVar)} {t : Term Atom Func IVar HVar} (ht : t ∈ ts) :
    varsTerm t ⊆ varsHedge (ts.map HedgeElem.term) := by
  induction ts with
  | nil => cases ht
  | cons u rest ih =>
    rcases List.mem_cons.mp ht with rfl | htl
    · intro v hv; simp [hv]
    · intro v hv; simp [ih htl hv]

private theorem mem_atomsHedge_map_term [DecidableEq Atom]
    {ts : List (Term Atom Func IVar HVar)} {t : Term Atom Func IVar HVar} (ht : t ∈ ts) :
    atomsTerm t ⊆ atomsHedge (ts.map HedgeElem.term) := by
  induction ts with
  | nil => cases ht
  | cons u rest ih =>
    rcases List.mem_cons.mp ht with rfl | htl
    · intro a ha; simp [ha]
    · intro a ha; simp [ih htl ha]

private theorem freshTerm_of_freshHedge_map_term
    {Δ : FreshCtx Atom IVar HVar} {a : Atom} {ts : List (Term Atom Func IVar HVar)}
    (hf : FreshHedge Δ a (ts.map HedgeElem.term)) {t : Term Atom Func IVar HVar} (ht : t ∈ ts) :
    FreshTerm Δ a t := by
  induction ts with
  | nil => cases ht
  | cons u rest ih =>
    simp only [List.map_cons, freshHedge_cons, freshElem_term] at hf
    rcases List.mem_cons.mp ht with rfl | htl
    · exact hf.1
    · exact ih hf.2 htl

/-- Single-step invariant preservation and incremental reconstruction for `VNAU_R^x̃`. -/
public theorem vnaurx_step_invariant_and_theta [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ : FreshCtx Atom IVar HVar} {st st' : State Atom Func IVar HVar}
    (hinv : StateInv A Δ st) (hstep : VNAURXStep A R Δ st st') :
    StateInv A Δ st' ∧
      ∃ θ : Subst Atom Func IVar HVar,
        st'.subst = st.subst.comp θ ∧
        (∀ v ∈ st.allAUPs.image AUP.var, varsHedge (θ.applyVar v) ⊆ st'.allAUPs.image AUP.var) ∧
        (∀ v ∈ st.allAUPs.image AUP.var,
          AlphaEqHedge Δ ((sigmaL st'.allAUPs).applyHedge (θ.applyVar v))
            ((sigmaL st.allAUPs).applyVar v) ∧
          AlphaEqHedge Δ ((sigmaR st'.allAUPs).applyHedge (θ.applyVar v))
            ((sigmaR st.allAUPs).applyVar v)) := by
  classical
  cases hstep with
  | ofR hR => exact vnaur_step_invariant_and_theta hinv hR
  | @narH P S₀ S' Γ σ X ts ss xs hmem hlen _ hxs_len hxs_nodup hfresh hS' =>
    let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X, ts.map HedgeElem.term, ss.map HedgeElem.term⟩
    let st0 : State Atom Func IVar HVar := ⟨P, S₀.cons e₀ hmem, Γ, σ⟩
    let news := narHAUPs xs ts ss
    let θ : Subst Atom Func IVar HVar := Subst.singleHVar X (xs.map fun x ↦ .term (.ivar 1 x))
    let st1 : State Atom Func IVar HVar := ⟨P, S', instCtx Γ θ, σ.comp θ⟩
    have he₀S : e₀ ∈ st0.S := Finset.mem_cons_self (h := hmem) _ _
    have he₀U : e₀ ∈ st0.allAUPs := State.mem_allAUPs_iff.mpr (Or.inr he₀S)
    have hx_not_old : ∀ x ∈ xs, ∀ e ∈ st0.allAUPs, Var.ivar x ∉ e.vars := fun x hx e he hm ↦
      hfresh x hx (mem_usedVars_of_mem_union he hm)
    have hx_ne_old : ∀ x ∈ xs, ∀ e ∈ st0.allAUPs, e.var ≠ .ivar x := fun x hx e he heq ↦
      hx_not_old x hx e he (heq ▸ AUP.var_mem_vars e)
    have hnews_info : ∀ a ∈ news, ∃ x ∈ xs, ∃ t ∈ ts, ∃ s ∈ ss,
        a = ⟨.ivar x, [.term t], [.term s]⟩ := fun a ha ↦ by
      rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
      have hk' : k < ts.length := by simp [news, narHAUPs, hxs_len, hlen] at hk ⊢; omega
      refine ⟨xs[k]'(by omega), List.getElem_mem _, ts[k]'hk', List.getElem_mem _,
        ss[k]'(by omega), List.getElem_mem _, by simp [news, narHAUPs]⟩
    have hcase : ∀ a ∈ st1.allAUPs, a ∈ news ∨ (a ∈ st0.allAUPs ∧ a ≠ e₀) := by
      intro a ha
      rcases State.mem_allAUPs_iff.mp ha with hP | hS
      · refine Or.inr ⟨State.mem_allAUPs_iff.mpr (Or.inl hP), fun heq ↦
          hinv.disjointPS a hP e₀ he₀S (congrArg AUP.var heq)⟩
      · rcases (hS' a).mp hS with hS₀ | hN
        · refine Or.inr ⟨State.mem_allAUPs_iff.mpr
              (Or.inr (Finset.mem_cons_of_mem (hb := hmem) hS₀)),
            fun heq ↦ hmem (show e₀ ∈ S₀ from heq ▸ hS₀)⟩
        · exact Or.inl hN
    have huniq_news : ∀ a₁ ∈ news, ∀ a₂ ∈ news, a₁.var = a₂.var → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv
      rcases List.getElem_of_mem ha₁ with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem ha₂ with ⟨j, hj, rfl⟩
      have hi' : i < xs.length := by simp [news, narHAUPs, hxs_len, hlen] at hi ⊢; omega
      have hj' : j < xs.length := by simp [news, narHAUPs, hxs_len, hlen] at hj ⊢; omega
      have hxeq : xs[i] = xs[j] := by simpa [news, narHAUPs] using hv
      have hij : i = j := (List.Nodup.getElem_inj_iff hxs_nodup).mp hxeq
      subst hij; rfl
    have huniq1 : ∀ a₁ ∈ st1.allAUPs, ∀ a₂ ∈ st1.allAUPs, a₁.var = a₂.var → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv
      rcases hcase a₁ ha₁ with h1 | ⟨h1, _⟩ <;> rcases hcase a₂ ha₂ with h2 | ⟨h2, _⟩
      · exact huniq_news a₁ h1 a₂ h2 hv
      · rcases hnews_info a₁ h1 with ⟨x, hx, _, _, _, _, rfl⟩
        exact (hx_ne_old x hx a₂ h2 hv.symm).elim
      · rcases hnews_info a₂ h2 with ⟨x, hx, _, _, _, _, rfl⟩
        exact (hx_ne_old x hx a₁ h1 hv).elim
      · exact hinv.uniqueVars a₁ h1 a₂ h2 hv
    have hws1 : ∀ a ∈ st1.allAUPs, a.IsWellSorted := by
      intro a ha
      rcases hcase a ha with hN | ⟨hOld, _⟩
      · rcases hnews_info a hN with ⟨x, _, t, _, s, _, rfl⟩
        rw [AUP.isWellSorted_iff]; intro _ _; exact ⟨⟨t, rfl⟩, ⟨s, rfl⟩⟩
      · exact (State.mem_allAUPs_iff.mp hOld).elim (hinv.wellSortedP a) (hinv.wellSortedS a)
    have hws0 : ∀ a ∈ st0.allAUPs, a.IsWellSorted := fun a ha ↦
      (State.mem_allAUPs_iff.mp ha).elim (hinv.wellSortedP a) (hinv.wellSortedS a)
    have hkeep : ∀ e ∈ st0.allAUPs, e ≠ e₀ → e ∈ st1.allAUPs := by
      intro e he hne
      rcases State.mem_allAUPs_iff.mp he with hP | hS
      · exact State.mem_allAUPs_iff.mpr (Or.inl hP)
      · rcases Finset.mem_cons.mp (show e ∈ S₀.cons e₀ hmem from hS) with rfl | hS₀
        · exact (hne rfl).elim
        · exact State.mem_allAUPs_iff.mpr (Or.inr ((hS' e).mpr (Or.inl hS₀)))
    have hθ_based : θ.IsBasedOn A := Subst.isBasedOn_singleHVar (by
      have hat : ∀ ys : List IVar, atomsHedge (ys.map fun x ↦ HedgeElem.term
          (Term.ivar (Atom := Atom) (Func := Func) (HVar := HVar) 1 x)) = ∅ := by
        intro ys
        induction ys with | nil => simp | cons _ _ ih => simp [ih]
      simp [hat xs])
    have hθ_ne : ∀ v, v ≠ .hvar X → θ.applyVar v = Hedge.ofVar 1 v := fun v hv ↦ by
      cases v with
      | ivar z => simp [θ]
      | hvar Z =>
        have hZX : Z ≠ X := fun h ↦ hv (congrArg Var.hvar h)
        simp [θ, hZX]
    have hfresh_inst : ∀ (σ_new σ_old : Subst Atom Func IVar HVar),
        (∀ x ∈ xs, ∃ t ∈ ts, σ_new.applyVar (.ivar x) = [.term t]) →
        (∀ e ∈ S₀, σ_new.applyVar e.var = σ_old.applyVar e.var) →
        (σ_old.applyVar (.hvar X) = ts.map HedgeElem.term) →
        (∀ p ∈ Γ, FreshHedge Δ p.1 (σ_old.applyVar p.2)) →
        ∀ q ∈ instCtx Γ θ, FreshHedge Δ q.1 (σ_new.applyVar q.2) := by
      intro σ_new σ_old hnew_x hnew_old hX_old hfr_old q hq
      rcases mem_instCtx_iff.mp hq with ⟨p, hp, Γ₀, hmin, hqΓ₀⟩
      by_cases hpX : p.2 = .hvar X
      · rw [hpX] at hmin
        simp only [θ, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte] at hmin
        rcases minFreshHedge_ivars p.1 xs hmin q hqΓ₀ with ⟨x, hx, rfl⟩
        rcases hnew_x x hx with ⟨t, ht, hxt⟩
        rw [hxt]
        have hfX := hfr_old p hp
        rw [hpX, hX_old] at hfX
        simpa using freshTerm_of_freshHedge_map_term hfX ht
      · rw [hθ_ne p.2 hpX] at hmin
        have hfr1 : FreshHedge ({(p.1, p.2)} : FreshCtx Atom IVar HVar) p.1
            (Hedge.ofVar (Func := Func) 1 p.2) := by
          cases p.2 <;> simp
        rcases (freshHedge_iff_minFresh _ _ _).mp hfr1 with ⟨Γ₁, hmin₁, hsub⟩
        rw [hmin, Option.some.injEq] at hmin₁
        have hqp : q = p := by
          have := Finset.mem_singleton.mp (hsub (hmin₁ ▸ hqΓ₀))
          exact this.trans (Prod.eta p)
        subst q
        rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
        rcases Finset.mem_cons.mp (show e ∈ S₀.cons e₀ hmem from heS) with rfl | heS₀
        · exact (hpX hv.symm).elim
        · have heq := hnew_old e heS₀
          rw [← hv, heq, hv]; exact hfr_old p hp
    have hfresh_instR : ∀ (σ_new σ_old : Subst Atom Func IVar HVar),
        (∀ x ∈ xs, ∃ s ∈ ss, σ_new.applyVar (.ivar x) = [.term s]) →
        (∀ e ∈ S₀, σ_new.applyVar e.var = σ_old.applyVar e.var) →
        (σ_old.applyVar (.hvar X) = ss.map HedgeElem.term) →
        (∀ p ∈ Γ, FreshHedge Δ p.1 (σ_old.applyVar p.2)) →
        ∀ q ∈ instCtx Γ θ, FreshHedge Δ q.1 (σ_new.applyVar q.2) := by
      intro σ_new σ_old hnew_x hnew_old hX_old hfr_old q hq
      rcases mem_instCtx_iff.mp hq with ⟨p, hp, Γ₀, hmin, hqΓ₀⟩
      by_cases hpX : p.2 = .hvar X
      · rw [hpX] at hmin
        simp only [θ, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte] at hmin
        rcases minFreshHedge_ivars p.1 xs hmin q hqΓ₀ with ⟨x, hx, rfl⟩
        rcases hnew_x x hx with ⟨s, hs, hxs⟩
        rw [hxs]
        have hfX := hfr_old p hp
        rw [hpX, hX_old] at hfX
        simpa using freshTerm_of_freshHedge_map_term hfX hs
      · rw [hθ_ne p.2 hpX] at hmin
        have hfr1 : FreshHedge ({(p.1, p.2)} : FreshCtx Atom IVar HVar) p.1
            (Hedge.ofVar (Func := Func) 1 p.2) := by
          cases p.2 <;> simp
        rcases (freshHedge_iff_minFresh _ _ _).mp hfr1 with ⟨Γ₁, hmin₁, hsub⟩
        rw [hmin, Option.some.injEq] at hmin₁
        have hqp : q = p := by
          have := Finset.mem_singleton.mp (hsub (hmin₁ ▸ hqΓ₀))
          exact this.trans (Prod.eta p)
        subst q
        rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
        rcases Finset.mem_cons.mp (show e ∈ S₀.cons e₀ hmem from heS) with rfl | heS₀
        · exact (hpX hv.symm).elim
        · have heq := hnew_old e heS₀
          rw [← hv, heq, hv]; exact hfr_old p hp
    have hinv1 : StateInv A Δ st1 :=
      { basedOnP := hinv.basedOnP
        basedOnS := fun e he ↦ by
          rcases (hS' e).mp he with hS₀ | hN
          · exact hinv.basedOnS e (Finset.mem_cons_of_mem (hb := hmem) hS₀)
          · rcases hnews_info e hN with ⟨x, _, t, ht, s, hs, rfl⟩
            have hb0 := AUP.isBasedOn_iff.mp (hinv.basedOnS e₀ he₀S)
            exact AUP.isBasedOn_iff.mpr
              ⟨by simpa using (mem_atomsHedge_map_term ht).trans hb0.1,
               by simpa using (mem_atomsHedge_map_term hs).trans hb0.2⟩
        basedOnCtx := instCtx_isBasedOn hinv.basedOnCtx hθ_based
        basedOnSubst := Subst.isBasedOn_comp hinv.basedOnSubst hθ_based
        wellSortedP := hinv.wellSortedP
        wellSortedS := fun e he ↦ hws1 e (State.mem_allAUPs_iff.mpr (Or.inr he))
        uniqueVars := huniq1
        disjointPS := fun a₁ h₁ a₂ h₂ ↦ by
          rcases (hS' a₂).mp h₂ with hS₀ | hN
          · exact hinv.disjointPS a₁ h₁ a₂ (Finset.mem_cons_of_mem (hb := hmem) hS₀)
          · rcases hnews_info a₂ hN with ⟨x, hx, _, _, _, _, rfl⟩
            exact hx_ne_old x hx a₁ (State.mem_allAUPs_iff.mpr (Or.inl h₁))
        disjointDom := fun e he ↦ notMem_comp_domX
          (by rcases hcase e he with hN | ⟨hOld, _⟩
              · rcases hnews_info e hN with ⟨x, hx, _, _, _, _, rfl⟩
                exact fun hd ↦ hfresh x hx (State.mem_usedVars_of_mem_dom (st := st0) hd)
              · exact hinv.disjointDom e hOld)
          (fun hd ↦ by
            have hEq : e.var = .hvar X := by
              cases hv : e.var with
              | ivar z => rw [hv, Subst.mem_dom_ivar] at hd; simp [θ] at hd
              | hvar Z =>
                rw [hv, Subst.mem_dom_hvar] at hd
                by_contra hneX
                have hZX : Z ≠ X := fun h ↦ hneX (congrArg Var.hvar h)
                simp [θ, hZX] at hd
            rcases hcase e he with hN | ⟨hOld, hne0⟩
            · rcases hnews_info e hN with ⟨x, _, _, _, _, _, rfl⟩; cases hEq
            · exact hne0 (hinv.uniqueVars e hOld e₀ he₀U hEq))
        disjointTermVars := fun a₁ ha₁ a₂ ha₂ ↦ by
          rcases hcase a₁ ha₁ with h1 | ⟨h1, _⟩ <;> rcases hcase a₂ ha₂ with h2 | ⟨h2, _⟩
          · rcases hnews_info a₁ h1 with ⟨x, hx, _, _, _, _, rfl⟩
            rcases hnews_info a₂ h2 with ⟨_, _, t, ht, s, hs, rfl⟩
            exact ⟨fun h ↦ hx_not_old x hx e₀ he₀U
                (AUP.mem_vars_of_lhs (mem_varsHedge_map_term ht (by simpa using h))),
              fun h ↦ hx_not_old x hx e₀ he₀U
                (AUP.mem_vars_of_rhs (mem_varsHedge_map_term hs (by simpa using h)))⟩
          · rcases hnews_info a₁ h1 with ⟨x, hx, _, _, _, _, rfl⟩
            exact ⟨fun h ↦ hx_not_old x hx a₂ h2 (AUP.mem_vars_of_lhs h),
              fun h ↦ hx_not_old x hx a₂ h2 (AUP.mem_vars_of_rhs h)⟩
          · rcases hnews_info a₂ h2 with ⟨_, _, t, ht, s, hs, rfl⟩
            have htv := hinv.disjointTermVars a₁ h1 e₀ he₀U
            exact ⟨fun h ↦ htv.1 (mem_varsHedge_map_term ht (by simpa using h)),
              fun h ↦ htv.2 (mem_varsHedge_map_term hs (by simpa using h))⟩
          · exact hinv.disjointTermVars a₁ h1 a₂ h2
        ctxVarsInS := fun q hq ↦ by
          rcases mem_instCtx_iff.mp hq with ⟨p, hp, Γ₀, hmin, hqΓ₀⟩
          by_cases hpX : p.2 = .hvar X
          · rw [hpX] at hmin
            simp only [θ, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte] at hmin
            rcases minFreshHedge_ivars p.1 xs hmin q hqΓ₀ with ⟨x, hx, rfl⟩
            rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
            have hkn : k < news.length := by rw [narHAUPs_length hxs_len hlen]; omega
            exact ⟨news[k], (hS' _).mpr (Or.inr (List.getElem_mem hkn)), by simp [news, narHAUPs]⟩
          · rw [hθ_ne p.2 hpX] at hmin
            have hfr1 : FreshHedge ({(p.1, p.2)} : FreshCtx Atom IVar HVar) p.1
                (Hedge.ofVar (Func := Func) 1 p.2) := by
              cases p.2 <;> simp
            rcases (freshHedge_iff_minFresh _ _ _).mp hfr1 with ⟨Γ₁, hmin₁, hsub⟩
            rw [hmin, Option.some.injEq] at hmin₁
            have hqp : q = p := by
              have := Finset.mem_singleton.mp (hsub (hmin₁ ▸ hqΓ₀))
              exact this.trans (Prod.eta p)
            subst q
            rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
            rcases Finset.mem_cons.mp (show e ∈ S₀.cons e₀ hmem from heS) with rfl | heS₀
            · exact (hpX hv.symm).elim
            · exact ⟨e, (hS' e).mpr (Or.inl heS₀), hv⟩
        freshL := hfresh_inst (sigmaL st1.allAUPs) (sigmaL st0.allAUPs)
          (fun x hx ↦ by
            rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
            have hkn : k < news.length := by rw [narHAUPs_length hxs_len hlen]; omega
            have hm : news[k] ∈ st1.allAUPs :=
              State.mem_allAUPs_iff.mpr (Or.inr ((hS' _).mpr (Or.inr (List.getElem_mem hkn))))
            have hL := sigmaL_applyVar_of_mem huniq1 hws1 hm
            refine ⟨ts[k]'(by omega), List.getElem_mem _, ?_⟩
            simpa [news, narHAUPs] using hL)
          (fun e heS₀ ↦ by
            have hm0 : e ∈ st0.allAUPs :=
              State.mem_allAUPs_iff.mpr (Or.inr (Finset.mem_cons_of_mem (hb := hmem) heS₀))
            have hm1 : e ∈ st1.allAUPs :=
              State.mem_allAUPs_iff.mpr (Or.inr ((hS' e).mpr (Or.inl heS₀)))
            rw [sigmaL_applyVar_of_mem huniq1 hws1 hm1,
              sigmaL_applyVar_of_mem hinv.uniqueVars hws0 hm0])
          (sigmaL_applyVar_of_mem hinv.uniqueVars hws0 he₀U)
          hinv.freshL
        freshR := hfresh_instR (sigmaR st1.allAUPs) (sigmaR st0.allAUPs)
          (fun x hx ↦ by
            rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
            have hkn : k < news.length := by rw [narHAUPs_length hxs_len hlen]; omega
            have hm : news[k] ∈ st1.allAUPs :=
              State.mem_allAUPs_iff.mpr (Or.inr ((hS' _).mpr (Or.inr (List.getElem_mem hkn))))
            have hR := sigmaR_applyVar_of_mem huniq1 hws1 hm
            refine ⟨ss[k]'(by omega), List.getElem_mem _, ?_⟩
            simpa [news, narHAUPs] using hR)
          (fun e heS₀ ↦ by
            have hm0 : e ∈ st0.allAUPs :=
              State.mem_allAUPs_iff.mpr (Or.inr (Finset.mem_cons_of_mem (hb := hmem) heS₀))
            have hm1 : e ∈ st1.allAUPs :=
              State.mem_allAUPs_iff.mpr (Or.inr ((hS' e).mpr (Or.inl heS₀)))
            rw [sigmaR_applyVar_of_mem huniq1 hws1 hm1,
              sigmaR_applyVar_of_mem hinv.uniqueVars hws0 hm0])
          (sigmaR_applyVar_of_mem hinv.uniqueVars hws0 he₀U)
          hinv.freshR }
    have hvars_θ : ∀ v ∈ st0.allAUPs.image AUP.var,
        varsHedge (θ.applyVar v) ⊆ st1.allAUPs.image AUP.var := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he0, rfl⟩
      by_cases heq : e = e₀
      · subst heq
        intro w hw
        simp only [e₀, θ, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte] at hw
        have hmemx : ∃ x ∈ xs, w = .ivar x := by
          have haux : ∀ ys : List IVar,
              w ∈ varsHedge (ys.map fun x ↦ HedgeElem.term
                (Term.ivar (Atom := Atom) (Func := Func) (HVar := HVar) 1 x)) →
              ∃ x ∈ ys, w = .ivar x := by
            intro ys
            induction ys with
            | nil => intro h; simp at h
            | cons x rest ih =>
              intro h
              simp only [List.map_cons, varsHedge_cons, varsElem_term, varsTerm_ivar,
                Finset.mem_union, Finset.mem_singleton] at h
              rcases h with rfl | htl
              · exact ⟨x, List.mem_cons_self .., rfl⟩
              · rcases ih htl with ⟨x', hx', rfl⟩
                exact ⟨x', List.mem_cons_of_mem _ hx', rfl⟩
          exact haux xs hw
        rcases hmemx with ⟨x, hx, rfl⟩
        rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
        have hkn : k < news.length := by rw [narHAUPs_length hxs_len hlen]; omega
        have hm : news[k] ∈ st1.allAUPs :=
          State.mem_allAUPs_iff.mpr (Or.inr ((hS' _).mpr (Or.inr (List.getElem_mem hkn))))
        exact Finset.mem_image.mpr ⟨news[k], hm, by simp [news, narHAUPs]⟩
      · have hvne : e.var ≠ .hvar X := fun h ↦ heq (hinv.uniqueVars e he0 e₀ he₀U h)
        rw [hθ_ne e.var hvne]
        intro w hw
        have hwe : w = e.var := by cases hv : e.var <;> simpa [hv] using hw
        subst hwe
        exact Finset.mem_image.mpr ⟨e, hkeep e he0 heq, rfl⟩
    have hpt : ∀ v ∈ st0.allAUPs.image AUP.var,
        AlphaEqHedge Δ ((sigmaL st1.allAUPs).applyHedge (θ.applyVar v))
          ((sigmaL st0.allAUPs).applyVar v) ∧
        AlphaEqHedge Δ ((sigmaR st1.allAUPs).applyHedge (θ.applyVar v))
          ((sigmaR st0.allAUPs).applyVar v) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he0, rfl⟩
      by_cases heq : e = e₀
      · subst heq
        rw [sigmaL_applyVar_of_mem hinv.uniqueVars hws0 he₀U,
          sigmaR_applyVar_of_mem hinv.uniqueVars hws0 he₀U]
        simp only [e₀, θ, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte]
        have happL : (sigmaL st1.allAUPs).applyHedge (xs.map fun x ↦ .term (.ivar 1 x)) =
            ts.map HedgeElem.term := by
          have haux : ∀ (ys : List IVar) (us vs : List (Term Atom Func IVar HVar))
              (h1 : ys.length = us.length) (h2 : us.length = vs.length),
              (∀ k (hk : k < ys.length),
                ⟨.ivar ys[k], [.term (us[k]'(by omega))],
                  [.term (vs[k]'(by omega))]⟩ ∈ st1.allAUPs) →
              (sigmaL st1.allAUPs).applyHedge (ys.map fun x ↦ .term (.ivar 1 x)) =
                us.map HedgeElem.term := by
            intro ys
            induction ys with
            | nil =>
              intro us _ h1 _ _
              have := List.eq_nil_of_length_eq_zero h1.symm; subst this; simp
            | cons y rest ih =>
              intro us vs h1 h2 hm
              rcases us with _ | ⟨u, urest⟩; · simp at h1
              rcases vs with _ | ⟨v, vrest⟩; · simp at h2
              have h0 := sigmaL_applyVar_of_mem huniq1 hws1 (hm 0 (by simp))
              simp only [List.getElem_cons_zero, Subst.applyVar_ivar, List.cons.injEq,
                HedgeElem.term.injEq, and_true] at h0
              simp only [List.map_cons, Subst.applyHedge_cons, Subst.applyElem_term,
                Subst.applyTerm_ivar, permActTerm_one, h0, List.singleton_append]
              congr 1
              exact ih urest vrest (by simpa using h1) (by simpa using h2)
                (fun k hk ↦ hm (k + 1) (Nat.add_lt_add_right hk 1))
          refine haux xs ts ss hxs_len hlen (fun k hk ↦ ?_)
          have hkn : k < news.length := by rw [narHAUPs_length hxs_len hlen]; omega
          have heq_n : news[k] = ⟨.ivar xs[k], [.term (ts[k]'(by omega))],
              [.term (ss[k]'(by omega))]⟩ := by simp [news, narHAUPs]
          rw [← heq_n]
          exact State.mem_allAUPs_iff.mpr (Or.inr ((hS' _).mpr (Or.inr (List.getElem_mem hkn))))
        have happR : (sigmaR st1.allAUPs).applyHedge (xs.map fun x ↦ .term (.ivar 1 x)) =
            ss.map HedgeElem.term := by
          have haux : ∀ (ys : List IVar) (us vs : List (Term Atom Func IVar HVar))
              (h1 : ys.length = us.length) (h2 : us.length = vs.length),
              (∀ k (hk : k < ys.length),
                ⟨.ivar ys[k], [.term (us[k]'(by omega))],
                  [.term (vs[k]'(by omega))]⟩ ∈ st1.allAUPs) →
              (sigmaR st1.allAUPs).applyHedge (ys.map fun x ↦ .term (.ivar 1 x)) =
                vs.map HedgeElem.term := by
            intro ys
            induction ys with
            | nil =>
              intro us vs h1 h2 _
              have hnil1 := List.eq_nil_of_length_eq_zero h1.symm; subst hnil1
              have hnil2 := List.eq_nil_of_length_eq_zero h2.symm; subst hnil2; simp
            | cons y rest ih =>
              intro us vs h1 h2 hm
              rcases us with _ | ⟨u, urest⟩; · simp at h1
              rcases vs with _ | ⟨v, vrest⟩; · simp at h2
              have h0 := sigmaR_applyVar_of_mem huniq1 hws1 (hm 0 (by simp))
              simp only [List.getElem_cons_zero, Subst.applyVar_ivar, List.cons.injEq,
                HedgeElem.term.injEq, and_true] at h0
              simp only [List.map_cons, Subst.applyHedge_cons, Subst.applyElem_term,
                Subst.applyTerm_ivar, permActTerm_one, h0, List.singleton_append]
              congr 1
              exact ih urest vrest (by simpa using h1) (by simpa using h2)
                (fun k hk ↦ hm (k + 1) (Nat.add_lt_add_right hk 1))
          refine haux xs ts ss hxs_len hlen (fun k hk ↦ ?_)
          have hkn : k < news.length := by rw [narHAUPs_length hxs_len hlen]; omega
          have heq_n : news[k] = ⟨.ivar xs[k], [.term (ts[k]'(by omega))],
              [.term (ss[k]'(by omega))]⟩ := by simp [news, narHAUPs]
          rw [← heq_n]
          exact State.mem_allAUPs_iff.mpr (Or.inr ((hS' _).mpr (Or.inr (List.getElem_mem hkn))))
        rw [happL, happR]
        exact ⟨alphaEqHedge_refl Δ _, alphaEqHedge_refl Δ _⟩
      · have hvne : e.var ≠ .hvar X := fun h ↦ heq (hinv.uniqueVars e he0 e₀ he₀U h)
        have happ1 : ∀ σ' : Subst Atom Func IVar HVar,
            σ'.applyHedge (Hedge.ofVar 1 e.var) = σ'.applyVar e.var := fun σ' ↦ by
          cases e.var <;> simp
        rw [hθ_ne e.var hvne, happ1, happ1,
          sigmaL_applyVar_of_mem huniq1 hws1 (hkeep e he0 heq),
          sigmaL_applyVar_of_mem hinv.uniqueVars hws0 he0,
          sigmaR_applyVar_of_mem huniq1 hws1 (hkeep e he0 heq),
          sigmaR_applyVar_of_mem hinv.uniqueVars hws0 he0]
        exact ⟨alphaEqHedge_refl Δ _, alphaEqHedge_refl Δ _⟩
    exact ⟨hinv1, θ, rfl, hvars_θ, hpt⟩

/-- **Soundness of `VNAU_R^x̃`** (Section 6): every `VNAU_R^x̃` derivation
`{X : l ≜ r}; ∅; ∅; id ⟹⁺ ∅; S; Γ; σ` computes an `A`-based generalization `⟨Γ, Xσ⟩` of
`⟨Δ, l⟩` and `⟨Δ, r⟩`. -/
public theorem vnaurx_soundness [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {X : HVar} {l r : Hedge Atom Func IVar HVar}
    {S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hl : Hedge.IsBasedOn A l) (hr : Hedge.IsBasedOn A r)
    (hXl : Var.hvar X ∉ varsHedge l) (hXr : Var.hvar X ∉ varsHedge r)
    (hderiv : VNAURXDerivPlus A R Δ (State.init X l r) ⟨∅, S, Γ, σ⟩) :
    IsABasedGeneralization A ⟨Δ, l⟩ ⟨Δ, r⟩ ⟨Γ, σ.hvarMap X⟩ := by
  classical
  have hmain : ∀ st, VNAURXDerivStar A R Δ (State.init X l r) st →
      StateInv A Δ st ∧
        varsHedge (st.subst.hvarMap X) ⊆ st.allAUPs.image AUP.var ∧
        AlphaEqHedge Δ ((sigmaL st.allAUPs).applyHedge (st.subst.hvarMap X)) l ∧
        AlphaEqHedge Δ ((sigmaR st.allAUPs).applyHedge (st.subst.hvarMap X)) r := by
    intro st hst
    induction hst with
    | refl =>
      have hinv0 := stateInv_init (Δ := Δ) hl hr hXl hXr
      have hws0 : ∀ e ∈ (State.init X l r).allAUPs, e.IsWellSorted :=
        fun e he ↦ (State.mem_allAUPs_iff.mp he).elim (hinv0.wellSortedP e) (hinv0.wellSortedS e)
      have hmem0 : ⟨.hvar X, l, r⟩ ∈ (State.init X l r).allAUPs :=
        State.mem_allAUPs_iff.mpr (Or.inl (by simp))
      refine ⟨hinv0, ?_, ?_, ?_⟩
      · simp only [State.init_subst, Subst.id_hvarMap, varsHedge_cons, varsElem_hvar,
          varsHedge_nil, Finset.union_empty, Finset.singleton_subset_iff]
        exact Finset.mem_image.mpr ⟨⟨.hvar X, l, r⟩, hmem0, rfl⟩
      · have hL := sigmaL_applyVar_of_mem hinv0.uniqueVars hws0 hmem0
        simp only [Subst.applyVar_hvar] at hL
        rw [State.init_subst, Subst.id_hvarMap]
        simpa [hL] using alphaEqHedge_refl Δ l
      · have hR := sigmaR_applyVar_of_mem hinv0.uniqueVars hws0 hmem0
        simp only [Subst.applyVar_hvar] at hR
        rw [State.init_subst, Subst.id_hvarMap]
        simpa [hR] using alphaEqHedge_refl Δ r
    | @tail st₁ st₂ _ hstep ih =>
      rcases ih with ⟨hinv₁, hvars₁, heqL₁, heqR₁⟩
      rcases vnaurx_step_invariant_and_theta hinv₁ hstep with ⟨hinv₂, θ, hθ, hvarsθ, hpt⟩
      refine ⟨hinv₂, ?_, ?_, ?_⟩
      · rw [hθ, Subst.comp_hvarMap]
        exact varsHedge_apply_subsetX hvarsθ (st₁.subst.hvarMap X) hvars₁
      · rw [hθ, Subst.comp_hvarMap]
        exact alphaEqHedge_trans
          (alphaEqHedge_recon_of_active hvars₁ (fun v hv ↦ (hpt v hv).1)) heqL₁
      · rw [hθ, Subst.comp_hvarMap]
        exact alphaEqHedge_trans
          (alphaEqHedge_recon_of_active hvars₁ (fun v hv ↦ (hpt v hv).2)) heqR₁
  rcases hmain ⟨∅, S, Γ, σ⟩ hderiv.to_reflTransGen with ⟨hinvF, _, heqLF, heqRF⟩
  rw [isABasedGeneralization_iff, TermInCtx.isBasedOn_iff, isGeneralization_iff]
  refine ⟨⟨hinvF.basedOnCtx,
    Hedge.isBasedOn_iff.mpr (by simpa using Subst.isBasedOn_applyVar hinvF.basedOnSubst (.hvar X))⟩,
    moreGeneral_iff.mpr ⟨sigmaL (State.allAUPs ⟨∅, S, Γ, σ⟩), hinvF.freshL, heqLF⟩,
    moreGeneral_iff.mpr ⟨sigmaR (State.allAUPs ⟨∅, S, Γ, σ⟩), hinvF.freshR, heqRF⟩⟩

end VNAURX

end Papers.arxiv_2509_25023
