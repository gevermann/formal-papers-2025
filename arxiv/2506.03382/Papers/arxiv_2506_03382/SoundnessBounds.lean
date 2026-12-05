module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi, "Towards a
   Characterization of Two-way Bijections in a Reversible Computational Model",
   arXiv:2506.03382, https://arxiv.org/abs/2506.03382. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2506_03382.TuringDefs

import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-!
# Finite-Register Reduction and Polynomial Dimension Bounds for `ForNo`

This module establishes the structural and quantitative invariants underlying Section 4
(`fornoCorrect_possibileNuovaVersione.tex`) of Matteo Palazzo and Luca Roversi (`arXiv:2506.03382`):

1. **Finite-register reduction** (`exists_fin_forNo_computes`): any `ForNo` term computing a word
   function over an arbitrary register type `Reg` reduces via injective register restriction and
   `Fintype.equivFin` to an equivalent `ForNo` term over `Fin K` (`0 < K`).
2. **Alphabet and loop-depth bounds** (`maxConst`, `StateBoundedVal`, `eval_preserves_boundedVal`,
   `loopDepth`): stack entries remain bounded by `max (|Sym|) (maxConst t)` throughout evaluation.
3. **Polynomial state-dimension bounds** (`stateDim`, `safeDimPoly`, `topDimPoly`,
   `stateDim_eval_safe_le`, `stateDim_eval_forNo_le`): because `NORMAL vars {s}` restricts loop
   leaders in `s` to read-only registers `vars`, stack lengths and the error counter remain
   polynomially bounded in the initial configuration dimension.

## Main definitions

- `Papers.arxiv_2506_03382.maxConst`, `StateBoundedVal`, `loopDepth`: syntactic constant and
  loop-nesting bounds for `RawTerm (Fin K)`.
- `Papers.arxiv_2506_03382.stateDim`, `safeDimPoly`, `bodyDimPoly`, `topDimPoly`: configuration
  dimension `ω.2 + ∑ r, (ω.1 r).length` and polynomial dimension upper-bound maps.

## Main results

- `Papers.arxiv_2506_03382.exists_fin_forNo_computes`: reduction of `ForNo` computability from
  arbitrary `Reg` to `Fin K` (`0 < K`).
- `Papers.arxiv_2506_03382.eval_preserves_boundedVal`: invariance of `StateBoundedVal B` across
  `eval`.
- `Papers.arxiv_2506_03382.stateDim_eval_safe_le`,
  `Papers.arxiv_2506_03382.stateDim_eval_forNo_le`: polynomial upper bounds on configuration
  dimension across safe terms and `ForNo` terms.
-/

public section

open Function Polynomial

namespace Papers.arxiv_2506_03382

/-! ## 1. Finite-Register Reduction to `Fin K` -/

section FinReduction

section CollectFinset

variable {Reg : Type*} [DecidableEq Reg]

mutual
  /-- Finset of all registers occurring syntactically in `t`. -/
  def collectFinset : RawTerm Reg → Finset Reg
    | .skip => ∅
    | .push _ x => {x}
    | .pop _ x => {x}
    | .seq t₁ t₂ => collectFinset t₁ ∪ collectFinset t₂
    | .ifEq x _ b => insert x (collectFinset b)
    | .normal vars b => vars.foldr insert (collectFinset b)
    | .forLoop x bs => insert x (collectFinsetBody bs)
    | .rofLoop x bs => insert x (collectFinsetBody bs)

  /-- Finset of all registers occurring syntactically in `bs`. -/
  def collectFinsetBody : BodyList Reg → Finset Reg
    | .single b => collectFinset b
    | .cons b rest => collectFinset b ∪ collectFinsetBody rest
end

private theorem mem_foldr_insert_of_mem (x : Reg) (s₀ : Finset Reg) :
    (vars : List Reg) → x ∈ vars → x ∈ vars.foldr insert s₀
  | [], h => by cases h
  | y :: tl, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_foldr_insert_of_mem x s₀ tl htl)

private theorem subset_foldr_insert (s₀ : Finset Reg) :
    (vars : List Reg) → ∀ {x : Reg}, x ∈ s₀ → x ∈ vars.foldr insert s₀
  | [], _, hx => hx
  | _ :: tl, _, hx => Finset.mem_insert_of_mem (subset_foldr_insert s₀ tl hx)

mutual
  /-- Every occurring register belongs to `collectFinset t`. -/
  theorem mem_collectFinset_of_occurs :
      (t : RawTerm Reg) → {x : Reg} → t.occurs x → x ∈ collectFinset t
    | .skip, _, h => False.elim h
    | .push _ _, _, rfl => Finset.mem_singleton_self _
    | .pop _ _, _, rfl => Finset.mem_singleton_self _
    | .seq t₁ _, _, .inl h =>
        Finset.mem_union_left _ (mem_collectFinset_of_occurs t₁ h)
    | .seq _ t₂, _, .inr h =>
        Finset.mem_union_right _ (mem_collectFinset_of_occurs t₂ h)
    | .ifEq _ _ _, _, .inl rfl => Finset.mem_insert_self _ _
    | .ifEq _ _ b, _, .inr h =>
        Finset.mem_insert_of_mem (mem_collectFinset_of_occurs b h)
    | .normal vars b, x, .inl h =>
        mem_foldr_insert_of_mem x (collectFinset b) vars h
    | .normal vars b, _, .inr h =>
        subset_foldr_insert (collectFinset b) vars (mem_collectFinset_of_occurs b h)
    | .forLoop _ _, _, .inl rfl => Finset.mem_insert_self _ _
    | .forLoop _ bs, _, .inr h =>
        Finset.mem_insert_of_mem (mem_collectFinsetBody_of_occurs bs h)
    | .rofLoop _ _, _, .inl rfl => Finset.mem_insert_self _ _
    | .rofLoop _ bs, _, .inr h =>
        Finset.mem_insert_of_mem (mem_collectFinsetBody_of_occurs bs h)

  /-- `BodyList` companion to `mem_collectFinset_of_occurs`. -/
  theorem mem_collectFinsetBody_of_occurs :
      (bs : BodyList Reg) → {x : Reg} → bs.occurs x → x ∈ collectFinsetBody bs
    | .single b, _, h => mem_collectFinset_of_occurs b h
    | .cons b _, _, .inl h =>
        Finset.mem_union_left _ (mem_collectFinset_of_occurs b h)
    | .cons _ rest, _, .inr h =>
        Finset.mem_union_right _ (mem_collectFinsetBody_of_occurs rest h)
end

end CollectFinset

variable {Reg : Type*}

private def restrictList (s : Finset Reg) :
    (l : List Reg) → (∀ x ∈ l, x ∈ s) → List { r : Reg // r ∈ s }
  | [], _ => []
  | x :: tl, h =>
      ⟨x, h x (.head _)⟩ :: restrictList s tl (fun y hy ↦ h y (.tail _ hy))

private theorem map_val_restrictList (s : Finset Reg) :
    (l : List Reg) → (h : ∀ x ∈ l, x ∈ s) →
      (restrictList s l h).map Subtype.val = l
  | [], _ => rfl
  | x :: tl, _ => congrArg (x :: ·) (map_val_restrictList s tl _)

mutual
  private def restrictTerm (s : Finset Reg) :
      (t : RawTerm Reg) → (∀ x, t.occurs x → x ∈ s) → RawTerm { r : Reg // r ∈ s }
    | .skip, _ => .skip
    | .push n x, h => .push n ⟨x, h x rfl⟩
    | .pop n x, h => .pop n ⟨x, h x rfl⟩
    | .seq t₁ t₂, h =>
        .seq (restrictTerm s t₁ (fun x hx ↦ h x (.inl hx)))
             (restrictTerm s t₂ (fun x hx ↦ h x (.inr hx)))
    | .ifEq x n b, h =>
        .ifEq ⟨x, h x (.inl rfl)⟩ n (restrictTerm s b (fun y hy ↦ h y (.inr hy)))
    | .normal vars b, h =>
        .normal (restrictList s vars (fun y hy ↦ h y (.inl hy)))
                (restrictTerm s b (fun y hy ↦ h y (.inr hy)))
    | .forLoop x bs, h =>
        .forLoop ⟨x, h x (.inl rfl)⟩ (restrictBody s bs (fun y hy ↦ h y (.inr hy)))
    | .rofLoop x bs, h =>
        .rofLoop ⟨x, h x (.inl rfl)⟩ (restrictBody s bs (fun y hy ↦ h y (.inr hy)))

  private def restrictBody (s : Finset Reg) :
      (bs : BodyList Reg) → (∀ x, bs.occurs x → x ∈ s) → BodyList { r : Reg // r ∈ s }
    | .single b, h => .single (restrictTerm s b h)
    | .cons b rest, h =>
        .cons (restrictTerm s b (fun x hx ↦ h x (.inl hx)))
              (restrictBody s rest (fun x hx ↦ h x (.inr hx)))
end

mutual
  private theorem mapRegs_val_restrictTerm (s : Finset Reg) :
      (t : RawTerm Reg) → (h : ∀ x, t.occurs x → x ∈ s) →
        (restrictTerm s t h).mapRegs Subtype.val = t
    | .skip, _ | .push _ _, _ | .pop _ _, _ => rfl
    | .seq t₁ t₂, _ =>
        congrArg₂ RawTerm.seq
          (mapRegs_val_restrictTerm s t₁ _) (mapRegs_val_restrictTerm s t₂ _)
    | .ifEq _ _ b, _ =>
        congrArg _ (mapRegs_val_restrictTerm s b _)
    | .normal vars b, _ =>
        congrArg₂ RawTerm.normal
          (map_val_restrictList s vars _) (mapRegs_val_restrictTerm s b _)
    | .forLoop _ bs, _ =>
        congrArg _ (mapRegs_val_restrictBody s bs _)
    | .rofLoop _ bs, _ =>
        congrArg _ (mapRegs_val_restrictBody s bs _)

  private theorem mapRegs_val_restrictBody (s : Finset Reg) :
      (bs : BodyList Reg) → (h : ∀ x, bs.occurs x → x ∈ s) →
        (restrictBody s bs h).mapRegs Subtype.val = bs
    | .single b, h => congrArg BodyList.single (mapRegs_val_restrictTerm s b h)
    | .cons b rest, _ =>
        congrArg₂ BodyList.cons
          (mapRegs_val_restrictTerm s b _) (mapRegs_val_restrictBody s rest _)
end

mutual
  private theorem isSafe_of_mapRegs {R₀ : Type*} (f : R₀ → Reg) :
      (u : RawTerm R₀) → (u.mapRegs f).IsSafe → u.IsSafe
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq u₁ u₂, h => ⟨isSafe_of_mapRegs f u₁ h.1, isSafe_of_mapRegs f u₂ h.2⟩
    | .ifEq _ _ b, h => isSafe_of_mapRegs f b h
    | .normal _ _, h => False.elim h
    | .forLoop _ bs, h => isSafeBody_of_mapRegs f bs h
    | .rofLoop _ bs, h => isSafeBody_of_mapRegs f bs h

  private theorem isSafeBody_of_mapRegs {R₀ : Type*} (f : R₀ → Reg) :
      (bs : BodyList R₀) → (bs.mapRegs f).IsSafe → bs.IsSafe
    | .single b, h => isSafe_of_mapRegs f b h
    | .cons b rest, h => ⟨isSafe_of_mapRegs f b h.1, isSafeBody_of_mapRegs f rest h.2⟩
end

private theorem isTermGrammar_of_mapRegs {R₀ : Type*} (f : R₀ → Reg) :
    (u : RawTerm R₀) → (u.mapRegs f).IsTermGrammar → u.IsTermGrammar
  | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
  | .seq u₁ u₂, h => ⟨isTermGrammar_of_mapRegs f u₁ h.1, isTermGrammar_of_mapRegs f u₂ h.2⟩
  | .ifEq _ _ b, h => isTermGrammar_of_mapRegs f b h
  | .normal vars b, h => ⟨fun hnil ↦ h.1 (by simp [hnil]), isSafe_of_mapRegs f b h.2⟩
  | .forLoop _ _, h | .rofLoop _ _, h => False.elim h

mutual
  private theorem proviso_of_mapRegs {R₀ : Type*} {f : R₀ → Reg} (hf : Injective f) :
      (u : RawTerm R₀) → (u.mapRegs f).ProvisoReadOnlyLead → u.ProvisoReadOnlyLead
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq u₁ u₂, h => ⟨proviso_of_mapRegs hf u₁ h.1, proviso_of_mapRegs hf u₂ h.2⟩
    | .ifEq x _ b, h =>
        ⟨mt (RawTerm.writes_mapRegs_iff hf b x).mpr h.1, proviso_of_mapRegs hf b h.2⟩
    | .normal _ b, h => proviso_of_mapRegs hf b h
    | .forLoop x bs, h =>
        ⟨mt (BodyList.writes_mapRegs_iff hf bs x).mpr h.1, provisoBody_of_mapRegs hf bs h.2⟩
    | .rofLoop x bs, h =>
        ⟨mt (BodyList.writes_mapRegs_iff hf bs x).mpr h.1, provisoBody_of_mapRegs hf bs h.2⟩

  private theorem provisoBody_of_mapRegs {R₀ : Type*} {f : R₀ → Reg} (hf : Injective f) :
      (bs : BodyList R₀) → (bs.mapRegs f).ProvisoReadOnlyLead → bs.ProvisoReadOnlyLead
    | .single b, h => proviso_of_mapRegs hf b h
    | .cons b rest, h => ⟨proviso_of_mapRegs hf b h.1, provisoBody_of_mapRegs hf rest h.2⟩
end

mutual
  private theorem leadsOnlyIn_of_mapRegs {R₀ : Type*} {f : R₀ → Reg} (hf : Injective f)
      (vars : List R₀) :
      (u : RawTerm R₀) → (u.mapRegs f).LeadsOnlyIn (vars.map f) → u.LeadsOnlyIn vars
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq u₁ u₂, h =>
        ⟨leadsOnlyIn_of_mapRegs hf vars u₁ h.1, leadsOnlyIn_of_mapRegs hf vars u₂ h.2⟩
    | .ifEq _ _ b, h => leadsOnlyIn_of_mapRegs hf vars b h
    | .normal _ b, h => leadsOnlyIn_of_mapRegs hf vars b h
    | .forLoop x bs, h => by
        rcases List.mem_map.mp h.1 with ⟨y, hy, hyx⟩
        exact ⟨hf hyx ▸ hy, leadsOnlyInBody_of_mapRegs hf vars bs h.2⟩
    | .rofLoop x bs, h => by
        rcases List.mem_map.mp h.1 with ⟨y, hy, hyx⟩
        exact ⟨hf hyx ▸ hy, leadsOnlyInBody_of_mapRegs hf vars bs h.2⟩

  private theorem leadsOnlyInBody_of_mapRegs {R₀ : Type*} {f : R₀ → Reg} (hf : Injective f)
      (vars : List R₀) :
      (bs : BodyList R₀) → (bs.mapRegs f).LeadsOnlyIn (vars.map f) → bs.LeadsOnlyIn vars
    | .single b, h => leadsOnlyIn_of_mapRegs hf vars b h
    | .cons b rest, h =>
        ⟨leadsOnlyIn_of_mapRegs hf vars b h.1, leadsOnlyInBody_of_mapRegs hf vars rest h.2⟩
end

mutual
  private theorem allNormals_of_mapRegs {R₀ : Type*} {f : R₀ → Reg} (hf : Injective f) :
      (u : RawTerm R₀) → (u.mapRegs f).AllNormalsRespect → u.AllNormalsRespect
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq u₁ u₂, h =>
        ⟨allNormals_of_mapRegs hf u₁ h.1, allNormals_of_mapRegs hf u₂ h.2⟩
    | .ifEq _ _ b, h => allNormals_of_mapRegs hf b h
    | .normal vars b, h =>
        ⟨⟨fun y hy ↦ mt (RawTerm.writes_mapRegs_iff hf b y).mpr
            (h.1.1 (f y) (List.mem_map_of_mem hy)),
          leadsOnlyIn_of_mapRegs hf vars b h.1.2⟩,
         allNormals_of_mapRegs hf b h.2⟩
    | .forLoop _ bs, h => allNormalsBody_of_mapRegs hf bs h
    | .rofLoop _ bs, h => allNormalsBody_of_mapRegs hf bs h

  private theorem allNormalsBody_of_mapRegs {R₀ : Type*} {f : R₀ → Reg} (hf : Injective f) :
      (bs : BodyList R₀) → (bs.mapRegs f).AllNormalsRespect → bs.AllNormalsRespect
    | .single b, h => allNormals_of_mapRegs hf b h
    | .cons b rest, h =>
        ⟨allNormals_of_mapRegs hf b h.1, allNormalsBody_of_mapRegs hf rest h.2⟩
end

private theorem isForNo_of_mapRegs {R₀ : Type*} {f : R₀ → Reg} (hf : Injective f)
    {u : RawTerm R₀} (h : (u.mapRegs f).IsForNo) : u.IsForNo :=
  ⟨isTermGrammar_of_mapRegs f u h.1,
   proviso_of_mapRegs hf u h.2.1,
   allNormals_of_mapRegs hf u h.2.2⟩

section EvalFin

variable [DecidableEq Reg]

private def extendSubStore (s : Finset Reg) (φ : Store { r : Reg // r ∈ s }) : Store Reg :=
  fun r ↦ if hr : r ∈ s then φ ⟨r, hr⟩ else []

private theorem extendSubStore_val (s : Finset Reg) (φ : Store { r : Reg // r ∈ s })
    (a : { r : Reg // r ∈ s }) :
    extendSubStore s φ a.val = φ a := by
  simp [extendSubStore, a.2]

private theorem update_extendSubStore (s : Finset Reg) (φ : Store { r : Reg // r ∈ s })
    (a : { r : Reg // r ∈ s }) (v : Stack) :
    Function.update (extendSubStore s φ) a.val v = extendSubStore s (Function.update φ a v) := by
  funext z
  by_cases hz : z ∈ s
  · by_cases hza : (⟨z, hz⟩ : { r : Reg // r ∈ s }) = a
    · have hzv : z = a.val := congrArg Subtype.val hza
      subst hzv
      simp [extendSubStore, a.2]
    · have hzv : z ≠ a.val := fun h ↦ hza (Subtype.ext h)
      simp [extendSubStore, hz, hza, Function.update_of_ne hzv]
  · have hzv : z ≠ a.val := fun h ↦ hz (h ▸ a.2)
    simp [extendSubStore, hz, Function.update_of_ne hzv]

private theorem evalLoop_mapRegs_val_of_select (s : Finset Reg)
    (bs : BodyList { r : Reg // r ∈ s })
    (hsel : ∀ (i : ℕ) (φ : Store { r : Reg // r ∈ s }) (c : ℕ),
      eval ((bs.select i).mapRegs Subtype.val) (extendSubStore s φ, c) =
        (extendSubStore s (eval (bs.select i) (φ, c)).1, (eval (bs.select i) (φ, c)).2))
    (drv : Stack) (φ : Store { r : Reg // r ∈ s }) (c : ℕ) :
    evalLoop (bs.mapRegs Subtype.val) drv (extendSubStore s φ, c) =
      (extendSubStore s (evalLoop bs drv (φ, c)).1, (evalLoop bs drv (φ, c)).2) := by
  induction drv generalizing φ c with
  | nil => rw [evalLoop_nil, evalLoop_nil]
  | cons i tl ih =>
    rcases e1 : eval (bs.select i) (φ, c) with ⟨φ', c'⟩
    rw [evalLoop_cons, evalLoop_cons, bs.select_mapRegs, hsel i φ c, e1, ih φ' c']

mutual
  private theorem eval_mapRegs_val (s : Finset Reg) :
      (u : RawTerm { r : Reg // r ∈ s }) →
        (φ : Store { r : Reg // r ∈ s }) → (c : ℕ) →
          eval (u.mapRegs Subtype.val) (extendSubStore s φ, c) =
            (extendSubStore s (eval u (φ, c)).1, (eval u (φ, c)).2)
    | .skip, φ, c => by
        rw [eval_skip]
        exact eval_skip (extendSubStore s φ, c)
    | .push n a, φ, c => by
        change eval (.push n a.val) (extendSubStore s φ, c) = _
        rw [eval_push, eval_push, extendSubStore_val, update_extendSubStore]
    | .pop n a, φ, c => by
        change eval (.pop n a.val) (extendSubStore s φ, c) = _
        rw [eval_pop, eval_pop, extendSubStore_val, update_extendSubStore]
    | .seq u₁ u₂, φ, c => by
        change eval (.seq (u₁.mapRegs Subtype.val) (u₂.mapRegs Subtype.val))
          (extendSubStore s φ, c) = _
        rcases e1 : eval u₁ (φ, c) with ⟨φ', c'⟩
        rw [eval_seq, eval_seq, eval_mapRegs_val s u₁ φ c, e1, eval_mapRegs_val s u₂ φ' c']
    | .ifEq a n b, φ, c => by
        change eval (.ifEq a.val n (b.mapRegs Subtype.val)) (extendSubStore s φ, c) = _
        rw [eval_ifEq, eval_ifEq, extendSubStore_val]
        split_ifs
        · exact eval_mapRegs_val s b φ c
        · rfl
    | .normal vars b, φ, c => by
        change eval (.normal (vars.map Subtype.val) (b.mapRegs Subtype.val))
          (extendSubStore s φ, c) = _
        rw [eval_normal, eval_normal]
        exact eval_mapRegs_val s b φ c
    | .forLoop a bs, φ, c => by
        change eval (.forLoop a.val (bs.mapRegs Subtype.val)) (extendSubStore s φ, c) = _
        rw [eval_forLoop, eval_forLoop]
        dsimp only
        rw [extendSubStore_val]
        exact evalLoop_mapRegs_val_of_select s bs (eval_select_mapRegs_val s bs) (φ a) φ c
    | .rofLoop a bs, φ, c => by
        change eval (.rofLoop a.val (bs.mapRegs Subtype.val)) (extendSubStore s φ, c) = _
        rw [eval_rofLoop, eval_rofLoop]
        dsimp only
        rw [extendSubStore_val]
        exact evalLoop_mapRegs_val_of_select s bs (eval_select_mapRegs_val s bs)
          (φ a).reverse φ c

  private theorem eval_select_mapRegs_val (s : Finset Reg) :
      (bs : BodyList { r : Reg // r ∈ s }) → (i : ℕ) →
        (φ : Store { r : Reg // r ∈ s }) → (c : ℕ) →
          eval ((bs.select i).mapRegs Subtype.val) (extendSubStore s φ, c) =
            (extendSubStore s (eval (bs.select i) (φ, c)).1, (eval (bs.select i) (φ, c)).2)
    | .single b, _, φ, c => eval_mapRegs_val s b φ c
    | .cons b _, 0, φ, c => eval_mapRegs_val s b φ c
    | .cons _ rest, j + 1, φ, c => eval_select_mapRegs_val s rest j φ c
end

/-- Any `ForNo` term `t` over `Reg` computing `f : List Sym → List Sym` reduces to an equivalent
`ForNo` term over `Fin K` (`0 < K`). -/
theorem exists_fin_forNo_computes {Sym : Type*} [Fintype Sym]
    {t : RawTerm Reg} {inReg outReg : Reg} {enc : Encoding Sym} {f : List Sym → List Sym}
    (ht : t.IsForNo) (hcomp : Computes t inReg outReg enc f) :
    ∃ (K : ℕ) (_ : 0 < K) (tFin : RawTerm (Fin K)) (inIdx outIdx : Fin K),
      tFin.IsForNo ∧ Computes tFin inIdx outIdx enc f := by
  let s : Finset Reg := insert inReg (insert outReg (collectFinset t))
  have hin : inReg ∈ s := Finset.mem_insert_self _ _
  have hout : outReg ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hocc : ∀ x, t.occurs x → x ∈ s := fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_collectFinset_of_occurs t hx))
  let tSub : RawTerm { r : Reg // r ∈ s } := restrictTerm s t hocc
  have hmap : tSub.mapRegs Subtype.val = t := mapRegs_val_restrictTerm s t hocc
  have htSub : tSub.IsForNo :=
    isForNo_of_mapRegs Subtype.val_injective (hmap.symm ▸ ht)
  let K := Fintype.card { r : Reg // r ∈ s }
  have hK : 0 < K := Fintype.card_pos_iff.mpr ⟨⟨inReg, hin⟩⟩
  let π : { r : Reg // r ∈ s } ≃ Fin K := Fintype.equivFin { r : Reg // r ∈ s }
  let tFin : RawTerm (Fin K) := tSub.mapRegs π
  let inSub : { r : Reg // r ∈ s } := ⟨inReg, hin⟩
  let outSub : { r : Reg // r ∈ s } := ⟨outReg, hout⟩
  refine ⟨K, hK, tFin, π inSub, π outSub, htSub.mapRegs π.injective, ?_⟩
  intro x
  rcases hcomp x with ⟨φ, hevalEq, hφout⟩
  have hextInit :
      extendSubStore s (initInputState enc inSub x).1 = (initInputState enc inReg x).1 := by
    rw [initInputState_fst, initInputState_fst]
    have h0 : extendSubStore s emptyStore = emptyStore := by
      funext z
      by_cases hz : z ∈ s <;> simp [extendSubStore, hz]
    rw [← update_extendSubStore s emptyStore inSub (encodeWord enc x), h0]
  have hsubEval :
      (extendSubStore s (eval tSub (initInputState enc inSub x)).1,
        (eval tSub (initInputState enc inSub x)).2) = (φ, 0) := by
    have h1 := eval_mapRegs_val s tSub (initInputState enc inSub x).1 0
    have hinitSub : ((initInputState enc inSub x).1, 0) = initInputState enc inSub x :=
      Prod.ext rfl (initInputState_snd enc inSub x).symm
    have hinitReg : (extendSubStore s (initInputState enc inSub x).1, 0) =
        initInputState enc inReg x :=
      Prod.ext hextInit (initInputState_snd enc inReg x).symm
    rw [hmap, hinitSub, hinitReg, hevalEq] at h1
    exact h1.symm
  rcases eSub : eval tSub (initInputState enc inSub x) with ⟨ψ, cSub⟩
  rw [eSub] at hsubEval
  have hcSub : cSub = 0 := Prod.mk.inj hsubEval |>.2
  subst hcSub
  have hψout : ψ outSub = encodeWord enc (f x) := by
    have h1 : extendSubStore s ψ outReg = φ outReg :=
      congrFun (Prod.mk.inj hsubEval |>.1) outReg
    rw [← extendSubStore_val s ψ outSub, h1, hφout]
  have hinitFin :
      ((initInputState enc inSub x).1 ∘ π.symm, 0) = initInputState enc (π inSub) x := by
    refine Prod.ext ?_ (initInputState_snd enc (π inSub) x).symm
    rw [initInputState_fst, initInputState_fst]
    funext idx
    by_cases hidx : idx = π inSub
    · subst hidx; simp
    · have hne : π.symm idx ≠ inSub := fun h ↦ hidx (by rw [← h, π.apply_symm_apply])
      simp [Function.update_of_ne hidx, Function.update_of_ne hne]
  refine ⟨ψ ∘ π.symm, ?_, by simp [hψout]⟩
  rw [← hinitFin, eval_mapRegs_equiv π tSub (initInputState enc inSub x).1 0]
  have hinitSub : ((initInputState enc inSub x).1, 0) = initInputState enc inSub x :=
    Prod.ext rfl (initInputState_snd enc inSub x).symm
  rw [hinitSub, eSub]

end EvalFin

end FinReduction

/-! ## 2. Syntactic Alphabet Bound `maxConst` and Loop-Nesting Depth `loopDepth` -/

mutual
  /-- Strict upper bound `maxConst t` on all natural-number constants `n` appearing in `PUSH[n]`,
  `POP[n]`, or `IF x = n` inside `t`. -/
  @[expose]
  def maxConst {K : ℕ} : RawTerm (Fin K) → ℕ
    | .skip => 0
    | .push n _ => n + 1
    | .pop n _ => n + 1
    | .seq t₁ t₂ => max (maxConst t₁) (maxConst t₂)
    | .ifEq _ n b => max (n + 1) (maxConst b)
    | .normal _ b => maxConst b
    | .forLoop _ bs => maxConstBody bs
    | .rofLoop _ bs => maxConstBody bs

  /-- Strict upper bound on constants occurring in any body of `bs`. -/
  @[expose]
  def maxConstBody {K : ℕ} : BodyList (Fin K) → ℕ
    | .single b => maxConst b
    | .cons b rest => max (maxConst b) (maxConstBody rest)
end

/-- `maxConst` of any selected body is bounded by `maxConstBody bs`. -/
theorem maxConst_select_le {K : ℕ} :
    (bs : BodyList (Fin K)) → (i : ℕ) → maxConst (bs.select i) ≤ maxConstBody bs
  | .single _, _ => le_rfl
  | .cons _ _, 0 => le_max_left _ _
  | .cons _ rest, j + 1 => (maxConst_select_le rest j).trans (le_max_right _ _)

/-- Predicate asserting that every stack element in every register of `ω` is `< B`. -/
@[expose]
def StateBoundedVal {K : ℕ} (B : ℕ) (ω : State (Fin K)) : Prop :=
  ∀ (r : Fin K) (v : ℕ), v ∈ ω.1 r → v < B

private theorem evalLoop_preserves_boundedVal_of_select {K B : ℕ} (bs : BodyList (Fin K))
    (hsel : ∀ (i : ℕ) (ω : State (Fin K)),
      StateBoundedVal B ω → StateBoundedVal B (eval (bs.select i) ω))
    (drv : Stack) (ω : State (Fin K)) (hω : StateBoundedVal B ω) :
    StateBoundedVal B (evalLoop bs drv ω) := by
  induction drv generalizing ω with
  | nil =>
    rw [evalLoop_nil]
    exact hω
  | cons i tl ih =>
    rw [evalLoop_cons]
    exact ih _ (hsel i ω hω)

mutual
  /-- Evaluating `t` preserves `StateBoundedVal B` whenever `maxConst t ≤ B`. -/
  theorem eval_preserves_boundedVal {K B : ℕ} :
      (t : RawTerm (Fin K)) → maxConst t ≤ B →
        ∀ (ω : State (Fin K)), StateBoundedVal B ω → StateBoundedVal B (eval t ω)
    | .skip, _, ω, hω => by
        rw [eval_skip]
        exact hω
    | .push n x, hB, (φ, c), hω => by
        rw [eval_push]
        intro r v hv
        dsimp only at hv
        by_cases hrx : r = x
        · subst hrx
          rw [Function.update_self] at hv
          rcases c with _ | c'
          · rw [pushOp_zero] at hv
            rcases List.mem_cons.mp hv with rfl | htl
            · exact Nat.lt_of_succ_le hB
            · exact hω r v htl
          · rw [pushOp_succ] at hv
            split_ifs at hv <;> exact hω r v hv
        · rw [Function.update_of_ne hrx] at hv
          exact hω r v hv
    | .pop n x, _, (φ, c), hω => by
        rw [eval_pop]
        intro r v hv
        dsimp only at hv
        by_cases hrx : r = x
        · subst hrx
          rw [Function.update_self] at hv
          rcases c with _ | c'
          · rcases hs : φ r with _ | ⟨m, tl⟩
            · rw [hs, popOp_nil_zero] at hv
              cases hv
            · rw [hs] at hv
              by_cases hmn : m = n
              · subst hmn
                rw [popOp_cons_self_zero] at hv
                have hmem : v ∈ (φ, 0).1 r := by
                  dsimp only
                  rw [hs]
                  exact .tail _ hv
                exact hω r v hmem
              · rw [popOp_cons_ne_zero hmn] at hv
                have hmem : v ∈ (φ, 0).1 r := by
                  dsimp only
                  rw [hs]
                  exact hv
                exact hω r v hmem
          · rw [popOp_succ] at hv
            split_ifs at hv <;> exact hω r v hv
        · rw [Function.update_of_ne hrx] at hv
          exact hω r v hv
    | .seq t₁ t₂, hB, ω, hω => by
        rw [eval_seq]
        exact eval_preserves_boundedVal t₂ ((le_max_right _ _).trans hB) _
          (eval_preserves_boundedVal t₁ ((le_max_left _ _).trans hB) ω hω)
    | .ifEq x n b, hB, (φ, c), hω => by
        rw [eval_ifEq]
        split_ifs
        · exact eval_preserves_boundedVal b ((le_max_right _ _).trans hB) (φ, c) hω
        · exact hω
    | .normal vars b, hB, ω, hω => by
        rw [eval_normal]
        exact eval_preserves_boundedVal b hB ω hω
    | .forLoop x bs, hB, ω, hω => by
        rw [eval_forLoop]
        exact evalLoop_preserves_boundedVal_of_select bs
          (eval_select_preserves_boundedVal bs hB) (ω.1 x) ω hω
    | .rofLoop x bs, hB, ω, hω => by
        rw [eval_rofLoop]
        exact evalLoop_preserves_boundedVal_of_select bs
          (eval_select_preserves_boundedVal bs hB) (ω.1 x).reverse ω hω

  /-- Structural helper for `eval_preserves_boundedVal` on `BodyList`. -/
  theorem eval_select_preserves_boundedVal {K B : ℕ} :
      (bs : BodyList (Fin K)) → maxConstBody bs ≤ B → (i : ℕ) →
        ∀ (ω : State (Fin K)), StateBoundedVal B ω → StateBoundedVal B (eval (bs.select i) ω)
    | .single b, hB, _, ω, hω => eval_preserves_boundedVal b hB ω hω
    | .cons b _, hB, 0, ω, hω =>
        eval_preserves_boundedVal b ((le_max_left _ _).trans hB) ω hω
    | .cons _ rest, hB, j + 1, ω, hω =>
        eval_select_preserves_boundedVal rest ((le_max_right _ _).trans hB) j ω hω
end

/-- `initInputState enc inIdx w` satisfies `StateBoundedVal B` whenever `|Sym| ≤ B`. -/
theorem stateBoundedVal_initInputState {K : ℕ} {Sym : Type*} [Fintype Sym] {B : ℕ}
    (hSym : Fintype.card Sym ≤ B) (enc : Encoding Sym) (inIdx : Fin K) (w : List Sym) :
    StateBoundedVal B (initInputState enc inIdx w) := by
  intro r v hv
  rw [initInputState_fst] at hv
  by_cases hr : r = inIdx
  · subst hr
    rw [Function.update_self] at hv
    exact (mem_encodeWord_lt enc hv).trans_le hSym
  · rw [Function.update_of_ne hr, emptyStore_apply] at hv
    cases hv

mutual
  /-- Maximum `FOR`/`ROF` loop-nesting depth of `t`. -/
  @[expose]
  def loopDepth {K : ℕ} : RawTerm (Fin K) → ℕ
    | .skip | .push _ _ | .pop _ _ => 0
    | .seq t₁ t₂ => max (loopDepth t₁) (loopDepth t₂)
    | .ifEq _ _ b => loopDepth b
    | .normal _ b => loopDepth b
    | .forLoop _ bs => loopDepthBody bs + 1
    | .rofLoop _ bs => loopDepthBody bs + 1

  /-- Maximum loop-nesting depth across all bodies in `bs`. -/
  @[expose]
  def loopDepthBody {K : ℕ} : BodyList (Fin K) → ℕ
    | .single b => loopDepth b
    | .cons b rest => max (loopDepth b) (loopDepthBody rest)
end

/-- Every selected body of `bs` has loop depth at most `loopDepthBody bs`. -/
theorem loopDepth_select_le {K : ℕ} :
    (bs : BodyList (Fin K)) → (i : ℕ) → loopDepth (bs.select i) ≤ loopDepthBody bs
  | .single _, _ => le_rfl
  | .cons _ _, 0 => le_max_left _ _
  | .cons _ rest, j + 1 => (loopDepth_select_le rest j).trans (le_max_right _ _)

theorem loopDepth_seq_left {K : ℕ} (t₁ t₂ : RawTerm (Fin K)) :
    loopDepth t₁ ≤ loopDepth (.seq t₁ t₂) :=
  le_max_left _ _

theorem loopDepth_seq_right {K : ℕ} (t₁ t₂ : RawTerm (Fin K)) :
    loopDepth t₂ ≤ loopDepth (.seq t₁ t₂) :=
  le_max_right _ _

theorem loopDepthBody_cons_left {K : ℕ} (b : RawTerm (Fin K)) (rest : BodyList (Fin K)) :
    loopDepth b ≤ loopDepthBody (.cons b rest) :=
  le_max_left _ _

theorem loopDepthBody_cons_right {K : ℕ} (b : RawTerm (Fin K)) (rest : BodyList (Fin K)) :
    loopDepthBody rest ≤ loopDepthBody (.cons b rest) :=
  le_max_right _ _

/-! ## 3. Configuration Dimension `stateDim` and Polynomial Dimension Bounds -/

/-- Total dimension `ω.2 + ∑ r, (ω.1 r).length` of a `ForNo` state over `Fin K`. -/
@[expose]
def stateDim {K : ℕ} (ω : State (Fin K)) : ℕ :=
  ω.2 + ∑ r : Fin K, (ω.1 r).length

/-- The error counter is bounded by `stateDim ω`. -/
theorem err_le_stateDim {K : ℕ} (ω : State (Fin K)) : ω.2 ≤ stateDim ω :=
  Nat.le_add_right _ _

/-- Every register's stack length is bounded by `stateDim ω`. -/
theorem length_le_stateDim {K : ℕ} (ω : State (Fin K)) (r : Fin K) :
    (ω.1 r).length ≤ stateDim ω := by
  have hsum : (ω.1 r).length ≤ ∑ i : Fin K, (ω.1 i).length :=
    Finset.single_le_sum (f := fun i : Fin K ↦ (ω.1 i).length) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ r)
  exact hsum.trans (Nat.le_add_left _ _)

/-- On `initInputState enc inIdx w`, `stateDim` equals `w.length`. -/
@[simp]
theorem stateDim_initInputState {K : ℕ} {Sym : Type*} [Fintype Sym]
    (enc : Encoding Sym) (inIdx : Fin K) (w : List Sym) :
    stateDim (initInputState enc inIdx w) = w.length := by
  simp only [stateDim, initInputState_snd, zero_add, initInputState_fst]
  rw [Finset.sum_eq_single inIdx]
  · simp
  · intro r _ hr
    simp [Function.update_of_ne hr]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ inIdx))

private theorem sum_length_update_le {K : ℕ} (φ : Store (Fin K)) (x : Fin K) (s : Stack)
    (hs : s.length ≤ (φ x).length + 1) :
    (∑ r : Fin K, (Function.update φ x s r).length) ≤ (∑ r : Fin K, (φ r).length) + 1 := by
  have hsplit1 :
      (∑ r : Fin K, (Function.update φ x s r).length) =
        s.length + Finset.sum (Finset.univ.erase x) (fun r ↦ (φ r).length) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : r ≠ x := Finset.ne_of_mem_erase hr
      simp [Function.update_of_ne hne]
  have hsplit2 :
      (∑ r : Fin K, (φ r).length) =
        (φ x).length + Finset.sum (Finset.univ.erase x) (fun r ↦ (φ r).length) :=
    (Finset.add_sum_erase Finset.univ (fun r ↦ (φ r).length) (Finset.mem_univ x)).symm
  rw [hsplit1, hsplit2]
  omega

private theorem sum_length_update_eq {K : ℕ} (φ : Store (Fin K)) (x : Fin K) (s : Stack)
    (hs : s.length = (φ x).length) :
    (∑ r : Fin K, (Function.update φ x s r).length) = ∑ r : Fin K, (φ r).length := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrx : r = x
  · subst hrx; simp [hs]
  · simp [Function.update_of_ne hrx]

/-- `PUSH[n] x` increases `stateDim` by at most `1`. -/
theorem stateDim_eval_push_le {K : ℕ} (n : ℕ) (x : Fin K) (ω : State (Fin K)) :
    stateDim (eval (.push n x) ω) ≤ stateDim ω + 1 := by
  rcases ω with ⟨φ, _ | c⟩
  · rw [eval_push, pushOp_zero]
    simp only [stateDim, zero_add]
    exact sum_length_update_le φ x (n :: φ x) (by simp)
  · rw [eval_push, pushOp_succ]
    split_ifs <;>
    · simp only [stateDim]
      rw [sum_length_update_eq φ x (φ x) rfl]
      omega

/-- `POP[n] x` increases `stateDim` by at most `1`. -/
theorem stateDim_eval_pop_le {K : ℕ} (n : ℕ) (x : Fin K) (ω : State (Fin K)) :
    stateDim (eval (.pop n x) ω) ≤ stateDim ω + 1 := by
  rcases ω with ⟨φ, _ | c⟩
  · rw [eval_pop]
    rcases hs : φ x with _ | ⟨m, tl⟩
    · rw [popOp_nil_zero]
      simp only [stateDim]
      rw [sum_length_update_eq φ x [] (by simp [hs])]
      omega
    · by_cases hmn : m = n
      · subst hmn
        rw [popOp_cons_self_zero]
        simp only [stateDim, zero_add]
        have hle : (∑ r : Fin K, (Function.update φ x tl r).length) ≤
          ∑ r : Fin K, (φ r).length := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          by_cases hrx : r = x
          · subst hrx; simp [hs]
          · simp [Function.update_of_ne hrx]
        omega
      · rw [popOp_cons_ne_zero hmn]
        simp only [stateDim]
        rw [sum_length_update_eq φ x (m :: tl) (by simp [hs])]
        omega
  · rw [eval_pop, popOp_succ]
    split_ifs <;>
    · simp only [stateDim]
      rw [sum_length_update_eq φ x (φ x) rfl]
      omega

mutual
  /-- Polynomial bound on the additive dimension growth of a safe term `s` in terms of an upper
  bound `L` on the stack lengths of its enclosing normal registers. -/
  @[expose]
  noncomputable def safeDimPoly {K : ℕ} : RawTerm (Fin K) → Polynomial ℕ
    | .skip => 0
    | .push _ _ => 1
    | .pop _ _ => 1
    | .seq s₁ s₂ => safeDimPoly s₁ + safeDimPoly s₂
    | .ifEq _ _ b => safeDimPoly b
    | .normal _ b => safeDimPoly b
    | .forLoop _ bs => X * bodyDimPoly bs
    | .rofLoop _ bs => X * bodyDimPoly bs

  /-- Pointwise polynomial upper bound across all bodies in `bs`. -/
  @[expose]
  noncomputable def bodyDimPoly {K : ℕ} : BodyList (Fin K) → Polynomial ℕ
    | .single b => safeDimPoly b
    | .cons b rest => safeDimPoly b + bodyDimPoly rest
end

/-- `safeDimPoly` of any selected body is bounded pointwise by `bodyDimPoly bs`. -/
theorem safeDimPoly_select_le {K : ℕ} :
    (bs : BodyList (Fin K)) → (i L : ℕ) →
      (safeDimPoly (bs.select i)).eval L ≤ (bodyDimPoly bs).eval L
  | .single _, _, _ => le_rfl
  | .cons _ _, 0, _ => by simp only [BodyList.select_cons_zero, bodyDimPoly, eval_add]; omega
  | .cons _ rest, j + 1, L => by
      simp only [BodyList.select_cons_succ, bodyDimPoly, eval_add]
      have ih := safeDimPoly_select_le rest j L
      omega

private theorem stateDim_evalLoop_le_of_select {K : ℕ} (bs : BodyList (Fin K))
    (vars : List (Fin K)) (hro : ∀ y ∈ vars, ¬ bs.writes y) (L : ℕ)
    (hsel : ∀ (i : ℕ) (ω : State (Fin K)), (∀ y ∈ vars, (ω.1 y).length ≤ L) →
      stateDim (eval (bs.select i) ω) ≤ stateDim ω + (bodyDimPoly bs).eval L)
    (drv : Stack) (ω : State (Fin K)) (hL : ∀ y ∈ vars, (ω.1 y).length ≤ L) :
    stateDim (evalLoop bs drv ω) ≤ stateDim ω + drv.length * (bodyDimPoly bs).eval L := by
  induction drv generalizing ω with
  | nil => simp
  | cons i tl ih =>
    rw [evalLoop_cons, List.length_cons, Nat.succ_mul]
    have hL' : ∀ y ∈ vars, ((eval (bs.select i) ω).1 y).length ≤ L := by
      intro y hy
      rw [eval_readOnly (bs.select i) (bs.not_writes_select (hro y hy) i)]
      exact hL y hy
    have h1 := hsel i ω hL
    have h2 := ih (eval (bs.select i) ω) hL'
    omega

mutual
  /-- For any term `s` whose iterations are led only by read-only registers `vars` of stack length
  `≤ L`, `stateDim (eval s ω) ≤ stateDim ω + (safeDimPoly s).eval L`. -/
  theorem stateDim_eval_safe_le {K : ℕ} (vars : List (Fin K)) (L : ℕ) :
      (s : RawTerm (Fin K)) → s.LeadsOnlyIn vars → (∀ y ∈ vars, ¬ s.writes y) →
        ∀ (ω : State (Fin K)), (∀ y ∈ vars, (ω.1 y).length ≤ L) →
          stateDim (eval s ω) ≤ stateDim ω + (safeDimPoly s).eval L
    | .skip, _, _, ω, _ => by simp
    | .push n x, _, _, ω, _ => by
        simpa [safeDimPoly] using stateDim_eval_push_le n x ω
    | .pop n x, _, _, ω, _ => by
        simpa [safeDimPoly] using stateDim_eval_pop_le n x ω
    | .seq s₁ s₂, hlead, hro, ω, hL => by
        rw [eval_seq]
        have hro1 : ∀ y ∈ vars, ¬ s₁.writes y := fun y hy hw ↦ hro y hy (.inl hw)
        have hro2 : ∀ y ∈ vars, ¬ s₂.writes y := fun y hy hw ↦ hro y hy (.inr hw)
        have hL1 : ∀ y ∈ vars, ((eval s₁ ω).1 y).length ≤ L := by
          intro y hy
          rw [eval_readOnly s₁ (hro1 y hy)]
          exact hL y hy
        have h1 := stateDim_eval_safe_le vars L s₁ hlead.1 hro1 ω hL
        have h2 := stateDim_eval_safe_le vars L s₂ hlead.2 hro2 (eval s₁ ω) hL1
        simp only [safeDimPoly, eval_add]
        omega
    | .ifEq x n b, hlead, hro, (φ, c), hL => by
        rw [eval_ifEq]
        split_ifs
        · exact stateDim_eval_safe_le vars L b hlead hro (φ, c) hL
        · simp
    | .normal _ b, hlead, hro, ω, hL => by
        rw [eval_normal]
        exact stateDim_eval_safe_le vars L b hlead hro ω hL
    | .forLoop x bs, hlead, hro, ω, hL => by
        rw [eval_forLoop]
        have hstep := stateDim_evalLoop_le_of_select bs vars hro L
          (stateDim_eval_select_safe_le vars L bs hlead.2 hro) (ω.1 x) ω hL
        have hxL : (ω.1 x).length ≤ L := hL x hlead.1
        have hmul : (ω.1 x).length * (bodyDimPoly bs).eval L ≤ L * (bodyDimPoly bs).eval L :=
          Nat.mul_le_mul_right _ hxL
        simp only [safeDimPoly, eval_mul, eval_X]
        omega
    | .rofLoop x bs, hlead, hro, ω, hL => by
        rw [eval_rofLoop]
        have hstep := stateDim_evalLoop_le_of_select bs vars hro L
          (stateDim_eval_select_safe_le vars L bs hlead.2 hro) (ω.1 x).reverse ω hL
        have hxL : (ω.1 x).reverse.length ≤ L := by
          rw [List.length_reverse]
          exact hL x hlead.1
        have hmul :
            (ω.1 x).reverse.length * (bodyDimPoly bs).eval L ≤ L * (bodyDimPoly bs).eval L :=
          Nat.mul_le_mul_right _ hxL
        simp only [safeDimPoly, eval_mul, eval_X]
        omega

  /-- Structural helper for `stateDim_eval_safe_le` on `BodyList`. -/
  theorem stateDim_eval_select_safe_le {K : ℕ} (vars : List (Fin K)) (L : ℕ) :
      (bs : BodyList (Fin K)) → bs.LeadsOnlyIn vars → (∀ y ∈ vars, ¬ bs.writes y) →
        (i : ℕ) → ∀ (ω : State (Fin K)), (∀ y ∈ vars, (ω.1 y).length ≤ L) →
          stateDim (eval (bs.select i) ω) ≤ stateDim ω + (bodyDimPoly bs).eval L
    | .single b, hlead, hro, _, ω, hL =>
        stateDim_eval_safe_le vars L b hlead hro ω hL
    | .cons b _, hlead, hro, 0, ω, hL => by
        have h1 := stateDim_eval_safe_le vars L b hlead.1
          (fun y hy hw ↦ hro y hy (.inl hw)) ω hL
        simp only [BodyList.select_cons_zero, bodyDimPoly, eval_add]
        omega
    | .cons _ rest, hlead, hro, j + 1, ω, hL => by
        have h1 := stateDim_eval_select_safe_le vars L rest hlead.2
          (fun y hy hw ↦ hro y hy (.inr hw)) j ω hL
        simp only [BodyList.select_cons_succ, bodyDimPoly, eval_add]
        omega
end

/-- Polynomial bound on the terminal `stateDim` of a top-level `ForNo` term `t` as a function of
the initial `stateDim`. -/
@[expose]
noncomputable def topDimPoly {K : ℕ} : RawTerm (Fin K) → Polynomial ℕ
  | .skip => X
  | .push _ _ => X + 1
  | .pop _ _ => X + 1
  | .seq t₁ t₂ => (topDimPoly t₂).comp (topDimPoly t₁)
  | .ifEq _ _ b => X + topDimPoly b
  | .normal _ b => X + safeDimPoly b
  | .forLoop _ _ => X
  | .rofLoop _ _ => X

/-- `topDimPoly t` is extensive: `n ≤ (topDimPoly t).eval n`. -/
theorem self_le_topDimPoly {K : ℕ} :
    (t : RawTerm (Fin K)) → (n : ℕ) → n ≤ (topDimPoly t).eval n
  | .skip, _ => by simp [topDimPoly]
  | .push _ _, _ | .pop _ _, _ => by simp [topDimPoly]
  | .seq t₁ t₂, n => by
      simp only [topDimPoly, eval_comp]
      exact (self_le_topDimPoly t₁ n).trans (self_le_topDimPoly t₂ _)
  | .ifEq _ _ _, _ | .normal _ _, _ => by simp [topDimPoly]
  | .forLoop _ _, _ | .rofLoop _ _, _ => by simp [topDimPoly]

/-- For every `ForNo` term `t : RawTerm (Fin K)` and state `ω`,
`stateDim (eval t ω) ≤ (topDimPoly t).eval (stateDim ω)`. -/
theorem stateDim_eval_forNo_le {K : ℕ} :
    (t : RawTerm (Fin K)) → t.IsForNo → (ω : State (Fin K)) →
      stateDim (eval t ω) ≤ (topDimPoly t).eval (stateDim ω)
  | .skip, _, ω => by simp [topDimPoly]
  | .push n x, _, ω => by
      simpa [topDimPoly] using stateDim_eval_push_le n x ω
  | .pop n x, _, ω => by
      simpa [topDimPoly] using stateDim_eval_pop_le n x ω
  | .seq t₁ t₂, ht, ω => by
      rw [eval_seq]
      simp only [topDimPoly, eval_comp]
      have h1 := stateDim_eval_forNo_le t₁ ⟨ht.1.1, ht.2.1.1, ht.2.2.1⟩ ω
      have h2 := stateDim_eval_forNo_le t₂ ⟨ht.1.2, ht.2.1.2, ht.2.2.2⟩ (eval t₁ ω)
      exact h2.trans ((topDimPoly t₂).monotone_eval h1)
  | .ifEq x n b, ht, (φ, c) => by
      rw [eval_ifEq]
      simp only [topDimPoly, eval_add, eval_X]
      split_ifs
      · have hb := stateDim_eval_forNo_le b ⟨ht.1, ht.2.1.2, ht.2.2⟩ (φ, c)
        omega
      · omega
  | .normal vars b, ht, ω => by
      rw [eval_normal]
      simp only [topDimPoly, eval_add, eval_X]
      exact stateDim_eval_safe_le vars (stateDim ω) b ht.2.2.1.2 ht.2.2.1.1 ω
        (fun y _ ↦ length_le_stateDim ω y)
  | .forLoop _ _, ht, _ | .rofLoop _ _, ht, _ => False.elim ht.1

end Papers.arxiv_2506_03382
