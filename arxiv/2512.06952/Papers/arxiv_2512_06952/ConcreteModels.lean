module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, Corey Thuro,
   "Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities",
   arXiv:2512.06952 (v1), https://arxiv.org/abs/2512.06952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06952.CategoricalModels

/-!
# Concrete Resource-Bounded Models in `Type u` and `L ⥤ Type u`

Formalization under standard Lean axioms of the concrete set-theoretic and presheaf examples of
resource-bounded models (`RBCatModel`) in `Type u` and `L ⥤ Type u`, together with consistency
witnesses, benchmark evaluations, and the bridge to `gCostNat` for Mannucci and Thuro,
*Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities*
(`arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.SetVal`, `Papers.arxiv_2512_06952.setRBModel`,
  `Papers.arxiv_2512_06952.setRBModel_consistent`,
  `Papers.arxiv_2512_06952.setRBModel_benchTerm`,
  `Papers.arxiv_2512_06952.setRBModel_multiDim_witness`: set-theoretic lawful resource-bounded
  model in `Type u`, consistency check (`tt ≠ ff`), benchmark evaluation on `benchTerm`, and
  multi-dimensional witness in `MultiDimResource`.
- `Papers.arxiv_2512_06952.KripkeFun`, `Papers.arxiv_2512_06952.kripkeArrPresheaf`,
  `Papers.arxiv_2512_06952.PresheafVal`, `Papers.arxiv_2512_06952.presheafRBModel`,
  `Papers.arxiv_2512_06952.gSemPresheaf_to_presheafCost`,
  `Papers.arxiv_2512_06952.presheafRBModel_consistent`,
  `Papers.arxiv_2512_06952.presheafRBModel_benchTerm`: Kripke presheaf lawful resource-bounded
  model in `L ⥤ Type u`, natural cost-extraction embedding from `gSemPresheaf`, consistency check,
  and stagewise benchmark evaluation.

## Source correspondence

Formalizes the two concrete model examples in Section 4.7 of
`main.tex` (`arXiv:2512.06952v1`):
- Example 4.15 (presheaf model in $\mathbf{Set}^L$): `presheafRBModel`,
  `gSemPresheaf_to_presheafCost`, and `presheafRBModel_benchTerm`.
- Example 4.16 (set-theoretic model in $\mathbf{Set}$): `setRBModel`, `setRBModel_benchTerm`, and
  `setRBModel_multiDim_witness`.

## Formalization Notes

See `Papers/arxiv_2512_06952/README.md` (`## Formalization Notes`) for why `downsetPresheaf`
cannot support addition (`no_downsetAddNat`); `presheafRBModel` uses `constResourcePresheaf` as
its internal resource object while `gSemPresheaf_to_presheafCost` embeds `gCostNat`
monomorphically via `downsetToConst`.
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

section SetModel

/-- Set-theoretic value carrier for graded types `GTy L` in `Type u`. -/
def SetVal (L : Type u) [Preorder L] : GTy L → Type u
  | .bool => ULift.{u} Bool
  | .nat => ULift.{u} ℕ
  | .prod A B => SetVal L A × SetVal L B
  | .arr c A B => { f : SetVal L A → SetVal L B × L // ∀ a, (f a).2 ≤ c }
  | .box s A => SetVal L A × { b : L // b ≤ s }

/-- Set-theoretic value carrier for graded arrow types `A →[c] B` in `Type u`. -/
abbrev SetArrObj (L : Type u) [Preorder L] (c : L) (A B : GTy L) : Type u :=
  { f : SetVal L A → SetVal L B × L // ∀ a, (f a).2 ≤ c }

/-- Set-theoretic value carrier for graded box types `□_s A` in `Type u`. -/
abbrev SetBoxObj (L : Type u) [Preorder L] (s : L) (A : GTy L) : Type u :=
  SetVal L A × { b : L // b ≤ s }

/-- Canonical adapter from `rbValObj` to `SetVal` in `Type u`. -/
def valToSet {L : Type u} [Preorder L] :
    ∀ A : GTy L,
      rbValObj (ULift.{u} Bool) (ULift.{u} ℕ) (SetArrObj L) (SetBoxObj L) A → SetVal L A
  | .bool, x => x
  | .nat, x => x
  | .prod A B, p => (valToSet A p.1, valToSet B p.2)
  | .arr _ _ _, f => f
  | .box _ _, x => x

/-- Canonical inverse adapter from `SetVal` to `rbValObj` in `Type u`. -/
def setToVal {L : Type u} [Preorder L] :
    ∀ A : GTy L,
      SetVal L A → rbValObj (ULift.{u} Bool) (ULift.{u} ℕ) (SetArrObj L) (SetBoxObj L) A
  | .bool, x => x
  | .nat, x => x
  | .prod A B, p => (setToVal A p.1, setToVal B p.2)
  | .arr _ _ _, f => f
  | .box _ _, x => x

private theorem valToSet_setToVal {L : Type u} [Preorder L] (A : GTy L) (x : SetVal L A) :
    valToSet A (setToVal A x) = x := by
  induction A with
  | bool | nat | arr _ _ _ | box _ _ => rfl
  | prod A B ihA ihB =>
      rcases x with ⟨a, b⟩
      exact Prod.ext (ihA a) (ihB b)

private theorem setToVal_valToSet {L : Type u} [Preorder L] (A : GTy L)
    (x : rbValObj (ULift.{u} Bool) (ULift.{u} ℕ) (SetArrObj L) (SetBoxObj L) A) :
    setToVal A (valToSet A x) = x := by
  induction A with
  | bool | nat | arr _ _ _ | box _ _ => rfl
  | prod A B ihA ihB =>
      rcases x with ⟨a, b⟩
      exact Prod.ext (ihA a) (ihB b)

/-- Categorical resource-bounded signature `setRBStruct L` in `Type u`, interpreting booleans
and naturals by lifted standard types, arrows by cost-bounded functions, and boxes by pairs
`(value, certified_bound ≤ s)`. -/
abbrev setRBStruct (L : Type u) [ResourceLattice L] :
    RBCatStruct L (Type u) where
  resObj := L
  leObj := { p : L × L // p.1 ≤ p.2 }
  leMap := ↾Subtype.val
  addMor := ↾fun p => p.1 + p.2
  supMor := ↾fun p => p.1 ⊔ p.2
  botMor := ↾fun _ => ⊥
  constRes a := ↾fun _ => a
  baseBool := ULift.{u} Bool
  baseNat := ULift.{u} ℕ
  arrObj := SetArrObj L
  boxObj := SetBoxObj L
  ttMor := ↾fun _ => ⟨true⟩
  ffMor := ↾fun _ => ⟨false⟩
  natLitMor n := ↾fun _ => ⟨n⟩
  iteMor A := ↾fun p => if p.1.down then p.2.1 else p.2.2
  evalMor c A B := ↾fun p =>
    let res := p.1.1 (valToSet A p.2)
    (setToVal B res.1, res.2)
  curry c A B X h hh := ↾fun x =>
    ⟨fun a =>
      let pairArg : X ⊗ rbValObj (ULift.{u} Bool) (ULift.{u} ℕ) (SetArrObj L) (SetBoxObj L) A :=
        (x, setToVal A a)
      let res := h pairArg
      (valToSet B res.1, res.2),
    fun a => by
      let pairArg : X ⊗ rbValObj (ULift.{u} Bool) (ULift.{u} ℕ) (SetArrObj L) (SetBoxObj L) A :=
        (x, setToVal A a)
      rcases hh with ⟨w, hw⟩
      have hcomp := ConcreteCategory.congr_hom hw pairArg
      change (w pairArg).1 = ((h pairArg).2, c) at hcomp
      have hle := (w pairArg).2
      rw [hcomp] at hle
      exact hle⟩
  boxIntro s A _ t ht := ↾fun x =>
    (valToSet A (t x).1, ⟨(t x).2, by
      rcases ht with ⟨w, hw⟩
      have hcomp := ConcreteCategory.congr_hom hw x
      change (w x).1 = ((t x).2, s) at hcomp
      have hle := (w x).2
      rw [hcomp] at hle
      exact hle⟩)
  boxCounit _ A := ↾fun p => setToVal A p.1
  boxMono _ hs := ↾fun p => (p.1, ⟨p.2.1, p.2.2.trans hs⟩)
  arrMono _ _ hc := ↾fun f => ⟨f.1, fun a => (f.2 a).trans hc⟩
  boxMap _ {A B} g := ↾fun p => (valToSet B (g (setToVal A p.1)), p.2)

private theorem set_internalLe_iff {L : Type u} [ResourceLattice L]
    {X : Type u} (f g : X ⟶ (setRBStruct L).resObj) :
    InternalLe (setRBStruct L) f g ↔ ∀ x, (f x : L) ≤ (g x : L) := by
  constructor
  · rintro ⟨w, hw⟩ x
    have hcomp := ConcreteCategory.congr_hom hw x
    change (w x).1 = (f x, g x) at hcomp
    have hle := (w x).2
    rw [hcomp] at hle
    exact hle
  · intro hfg
    refine ⟨↾fun x => ⟨(f x, g x), hfg x⟩, ?_⟩
    exact ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem isLawfulRBOrder_set (L : Type u) [ResourceLattice L] :
    IsLawfulRBOrder (setRBStruct L) := by
  refine ⟨⟨fun {Z} g h eq => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact ConcreteCategory.congr_hom eq x
  · intro X f
    exact (set_internalLe_iff f f).mpr fun _ => le_rfl
  · intro X f g h hfg hgh
    exact (set_internalLe_iff f h).mpr fun x =>
      ((set_internalLe_iff f g).mp hfg x).trans ((set_internalLe_iff g h).mp hgh x)
  · intro X f
    exact (set_internalLe_iff _ f).mpr fun _ => bot_le
  · intro X f₁ f₂ g₁ g₂ hf hg
    exact (set_internalLe_iff _ _).mpr fun x =>
      add_le_add ((set_internalLe_iff f₁ f₂).mp hf x) ((set_internalLe_iff g₁ g₂).mp hg x)
  · intro X f g
    exact (set_internalLe_iff _ _).mpr fun _ => le_sup_left
  · intro X f g
    exact (set_internalLe_iff _ _).mpr fun _ => le_sup_right
  · intro X f g h hf hg
    exact (set_internalLe_iff _ _).mpr fun x =>
      sup_le ((set_internalLe_iff f h).mp hf x) ((set_internalLe_iff g h).mp hg x)

private theorem isLawfulRBConst_set (L : Type u) [ResourceLattice L] :
    IsLawfulRBConst (setRBStruct L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro a b; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro a b; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro a b hab
    exact (set_internalLe_iff _ _).mpr fun _ => hab

private theorem isLawfulRBCurrying_set (L : Type u) [ResourceLattice L] :
    IsLawfulRBCurrying (setRBStruct L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c A B
    exact (set_internalLe_iff _ _).mpr fun p => p.1.2 (valToSet A p.2)
  · intro c A B X h hh
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rcases p with ⟨x, a⟩
    let pairArg : X ⊗ (setRBStruct L).valObj A := (x, setToVal A (valToSet A a))
    let pOrig : X ⊗ (setRBStruct L).valObj A := (x, a)
    change (setToVal B (valToSet B (h pairArg).1), (h pairArg).2) = h pOrig
    have hp : pairArg = pOrig := congrArg (fun u => (x, u)) (setToVal_valToSet A a)
    rw [hp, setToVal_valToSet B]
    exact Prod.mk.eta
  · intro c A B X h hh k hk
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    funext a
    let pairArg : X ⊗ (setRBStruct L).valObj A := (x, setToVal A a)
    have hev := ConcreteCategory.congr_hom hk pairArg
    change (setToVal B ((k x).1 (valToSet A (setToVal A a))).1,
      ((k x).1 (valToSet A (setToVal A a))).2) = h pairArg at hev
    rw [valToSet_setToVal A a] at hev
    apply Prod.ext
    · have h1 := congrArg Prod.fst hev
      have h2 := congrArg (valToSet B) h1
      rwa [valToSet_setToVal B _] at h2
    · change ((k x).1 a).2 = (h pairArg).2
      exact congrArg Prod.snd hev
  · intro c A B; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro c₁ c₂ c₃ A B h₁ h₂; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro c₁ c₂ A B X h hc hh₁ hh₂; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro c₁ c₂ A B hc; exact ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem isLawfulRBBox_set (L : Type u) [ResourceLattice L] :
    IsLawfulRBBox (setRBStruct L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s A; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro s₁ s₂ s₃ A h₁ h₂; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro s₁ s₂ A hs; exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · intro s₁ s₂ A X t hs ht₁ ht₂
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext rfl (Subtype.ext rfl)
  · intro s A
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => Prod.ext ?_ rfl
    exact valToSet_setToVal A a
  · intro s A B D f g
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => Prod.ext ?_ rfl
    change valToSet D (g (f (setToVal A a))) =
      valToSet D (g (setToVal B (valToSet B (f (setToVal A a)))))
    rw [setToVal_valToSet B]
  · intro s A B g
    refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_
    change setToVal B (valToSet B (g (setToVal A a))) = g (setToVal A a)
    exact setToVal_valToSet B _
  · intro s A B X t g ht ht'
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · change valToSet B (g (setToVal A (valToSet A (t x).1))) = valToSet B (g (t x).1)
      rw [setToVal_valToSet A]
    · exact Subtype.ext rfl
  · intro s₁ s₂ A B g hs
    exact ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem isLawfulRBIte_set (L : Type u) [ResourceLattice L] :
    IsLawfulRBIte (setRBStruct L) := by
  refine ⟨?_, ?_⟩
  · intro A
    exact (set_internalLe_iff _ _).mpr fun ⟨⟨c⟩, ⟨⟨_, bt⟩, ⟨_, bf⟩⟩⟩ => by
      cases c <;> dsimp [setRBStruct]
      · exact le_sup_right
      · exact le_sup_left
  · intro A B g
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨c⟩, ⟨⟨vt, bt⟩, ⟨vf, bf⟩⟩⟩ => ?_
    cases c <;> rfl

/-- `setRBStruct L` satisfies all categorical resource-bounded model laws. -/
theorem setRBStruct_lawful (L : Type u) [ResourceLattice L] :
    IsLawfulRBModel (setRBStruct L) :=
  ⟨isLawfulRBOrder_set L, isLawfulRBConst_set L, isLawfulRBCurrying_set L,
    isLawfulRBBox_set L, isLawfulRBIte_set L⟩

/-- Lawful set-theoretic resource-bounded model `setRBModel L` in `Type u`. -/
abbrev setRBModel (L : Type u) [ResourceLattice L] :
    RBCatModel L (Type u) :=
  ⟨setRBStruct L, setRBStruct_lawful L⟩

/-- Non-degeneracy check for `setRBModel`: `ttMor` and `ffMor` are distinct morphisms, and over
`ℕ` constant bounds `0` and `1` are distinct. -/
theorem setRBModel_consistent (L : Type u) [ResourceLattice L] :
    (setRBModel L).1.ttMor ≠ (setRBModel L).1.ffMor ∧
      ((setRBModel ℕ).1.constRes 0 ≠ (setRBModel ℕ).1.constRes 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have htrue := ConcreteCategory.congr_hom h PUnit.unit
    cases htrue
  · have hzero := ConcreteCategory.congr_hom h PUnit.unit
    cases hzero

private theorem cm_timeCostParams_appCost : timeCostParams.appCost = 1 := rfl
private theorem cm_timeCostParams_ifCost : timeCostParams.ifCost = 1 := rfl
private theorem cm_multiDimCostParams_ifCost : multiDimCostParams.ifCost = (1, 0, 1) := rfl
private theorem cm_multiDimCostParams_unboxCost : multiDimCostParams.unboxCost = (1, 0, 0) := rfl

private theorem cm_rbAppMor_set_apply {c : ℕ} {A B : GTy ℕ}
    (mf : PUnit.{1} ⟶ (setRBModel ℕ).1.arrObj c A B ⊗ ℕ)
    (ma : PUnit.{1} ⟶ (setRBModel ℕ).1.valObj A ⊗ ℕ) (u : PUnit.{1}) :
    rbAppMor (setRBModel ℕ) timeCostParams c A B mf ma u =
      ((setToVal B (((mf u).1.1 (valToSet A (ma u).1)).1),
        (mf u).2 + (ma u).2 + ((mf u).1.1 (valToSet A (ma u).1)).2 + timeCostParams.appCost)) :=
  rfl

private theorem cm_ite_body_raw :
    GHasType timeCostParams [.bool] 10 (⊥ + (⊥ ⊔ ⊥) + timeCostParams.ifCost)
      (.ite (.var 0) .tt .ff) .bool :=
  GHasType.ite (δ := timeCostParams) (Γ := [.bool]) (r := 10)
    (GHasType.var (δ := timeCostParams) (Γ := [.bool]) (r := 10) (x := 0) (A := .bool) rfl)
    .tt .ff

private theorem cm_ite_body_derivation :
    GHasType timeCostParams [.bool] 10 1 (.ite (.var 0) .tt .ff) .bool := by
  have hb : (⊥ + (⊥ ⊔ ⊥) + timeCostParams.ifCost : ℕ) = 1 := by
    rw [nat_bot_eq_zero, cm_timeCostParams_ifCost]; decide
  exact hb ▸ cm_ite_body_raw

private theorem benchArg_derivation :
    GHasType timeCostParams [] 10 ⊥ (.lam .bool (.ite (.var 0) .tt .ff)) (.arr 1 .bool .bool) :=
  .lam cm_ite_body_derivation le_rfl

private theorem cm_call_raw :
    GHasType timeCostParams [.arr 1 .bool .bool] 10 (⊥ + ⊥ + 1 + timeCostParams.appCost)
      (.app (.var 0) .tt) .bool :=
  .app (.var rfl) .tt

private theorem cm_call_derivation :
    GHasType timeCostParams [.arr 1 .bool .bool] 10 2 (.app (.var 0) .tt) .bool := by
  have hb : (⊥ + ⊥ + 1 + timeCostParams.appCost : ℕ) = 2 := by
    rw [nat_bot_eq_zero, cm_timeCostParams_appCost]
  exact hb ▸ cm_call_raw

private theorem benchFn_derivation :
    GHasType timeCostParams [] 10 ⊥
      (.lam (.arr 1 .bool .bool) (.pair (.app (.var 0) .tt) (.app (.var 0) .tt)))
      (.arr 4 (.arr 1 .bool .bool) (.prod .bool .bool)) :=
  .lam (.pair cm_call_derivation cm_call_derivation) (by decide)

private theorem benchTerm_raw :
    GHasType timeCostParams [] 10 (⊥ + ⊥ + 4 + timeCostParams.appCost)
      (.app (.lam (.arr 1 .bool .bool) (.pair (.app (.var 0) .tt) (.app (.var 0) .tt)))
        (.lam .bool (.ite (.var 0) .tt .ff))) (.prod .bool .bool) :=
  GHasType.app benchFn_derivation benchArg_derivation

/-- Concrete benchmark evaluation in `setRBModel ℕ`: interpreting `benchTerm` under
`timeCostParams` yields the value pair `(⟨true⟩, ⟨true⟩)` together with exact resource cost `5`. -/
theorem setRBModel_benchTerm :
    rbInterp (setRBModel ℕ) benchTerm_hasTypeWithin.1 PUnit.unit =
      ((⟨true⟩, ⟨true⟩), 5) := by
  let M := setRBModel ℕ
  have harg_body : rbInterp M cm_ite_body_derivation =
      rbIteMor M timeCostParams .bool
        (lift (M.ctxProj [.bool] 0 .bool rfl) (toUnit (M.ctxObj [.bool]) ≫ M.1.botMor))
        (lift (toUnit (M.ctxObj [.bool]) ≫ M.1.ttMor) (toUnit (M.ctxObj [.bool]) ≫ M.1.botMor))
        (lift (toUnit (M.ctxObj [.bool]) ≫ M.1.ffMor)
          (toUnit (M.ctxObj [.bool]) ≫ M.1.botMor)) := by
    rw [rbInterp_unique M cm_ite_body_derivation cm_ite_body_raw,
      rbInterp_ite M
        (GHasType.var (δ := timeCostParams) (Γ := [.bool]) (r := 10) (x := 0) (A := .bool) rfl)
        (GHasType.tt (δ := timeCostParams)) (GHasType.ff (δ := timeCostParams)) cm_ite_body_raw,
      rbInterp_var M (Γ := [.bool]) (r := 10) (x := 0) (A := .bool) rfl (GHasType.var rfl),
      rbInterp_tt M (Γ := [.bool]) (r := 10) GHasType.tt,
      rbInterp_ff M (Γ := [.bool]) (r := 10) GHasType.ff]
  obtain ⟨w_arg, harg⟩ := rbInterp_lam M cm_ite_body_derivation le_rfl benchArg_derivation
  have hcall_mor : rbInterp M cm_call_derivation =
      rbAppMor M timeCostParams 1 .bool .bool
        (lift (M.ctxProj [.arr 1 .bool .bool] 0 (.arr 1 .bool .bool) rfl)
          (toUnit (M.ctxObj [.arr 1 .bool .bool]) ≫ M.1.botMor))
        (lift (toUnit (M.ctxObj [.arr 1 .bool .bool]) ≫ M.1.ttMor)
          (toUnit (M.ctxObj [.arr 1 .bool .bool]) ≫ M.1.botMor)) := by
    rw [rbInterp_unique M cm_call_derivation cm_call_raw,
      rbInterp_app M (GHasType.var (Γ := [.arr 1 .bool .bool]) rfl)
        (GHasType.tt (Γ := [.arr 1 .bool .bool])) cm_call_raw,
      rbInterp_var M (Γ := [.arr 1 .bool .bool]) (r := 10) (x := 0)
        (A := .arr 1 .bool .bool) rfl (.var rfl),
      rbInterp_tt M (Γ := [.arr 1 .bool .bool]) (r := 10) .tt]
  have hfn_body : rbInterp M (.pair cm_call_derivation cm_call_derivation) =
      lift (lift (rbInterp M cm_call_derivation ≫ fst _ _)
          (rbInterp M cm_call_derivation ≫ fst _ _))
        (M.1.addM (rbInterp M cm_call_derivation ≫ snd _ _)
          (rbInterp M cm_call_derivation ≫ snd _ _)) :=
    rbInterp_pair M cm_call_derivation cm_call_derivation
      (.pair cm_call_derivation cm_call_derivation)
  rw [hcall_mor] at hfn_body
  obtain ⟨_, hfn⟩ := rbInterp_lam M (.pair cm_call_derivation cm_call_derivation)
    (by decide) benchFn_derivation
  have hm := (rbInterp_unique M benchTerm_hasTypeWithin.1 benchTerm_raw).trans
    (rbInterp_app M benchFn_derivation benchArg_derivation benchTerm_raw)
  rw [hfn, harg] at hm
  have happ := ConcreteCategory.congr_hom hm PUnit.unit
  refine happ.trans ?_
  refine (cm_rbAppMor_set_apply _ _ PUnit.unit).trans ?_
  let fArg : SetVal ℕ (.arr 1 .bool .bool) :=
    ((lift (M.1.curry 1 .bool .bool (M.ctxObj []) (rbInterp M cm_ite_body_derivation) w_arg)
      (toUnit (M.ctxObj []) ≫ M.1.botMor)) PUnit.unit).1
  let fnCtx : M.ctxObj [.arr 1 .bool .bool] := (PUnit.unit, fArg)
  let argCtx : M.ctxObj [.bool] := (PUnit.unit, ⟨true⟩)
  have hf1 := ConcreteCategory.congr_hom hfn_body fnCtx
  have ha1 := ConcreteCategory.congr_hom harg_body argCtx
  change (setToVal (.prod .bool .bool)
      (valToSet (.prod .bool .bool)
        (rbInterp M (.pair cm_call_derivation cm_call_derivation) fnCtx).1),
    0 + 0 + (rbInterp M (.pair cm_call_derivation cm_call_derivation) fnCtx).2 +
      timeCostParams.appCost) = ((⟨true⟩, ⟨true⟩), 5)
  rw [hf1]
  change (setToVal (.prod .bool .bool) (valToSet (.prod .bool .bool)
      ((setToVal .bool ((rbInterp M cm_ite_body_derivation argCtx).1)),
       (setToVal .bool ((rbInterp M cm_ite_body_derivation argCtx).1)))),
    0 + 0 +
      ((0 + 0 + (rbInterp M cm_ite_body_derivation argCtx).2 +
          timeCostParams.appCost) +
        (0 + 0 + (rbInterp M cm_ite_body_derivation argCtx).2 +
          timeCostParams.appCost)) +
      timeCostParams.appCost) = ((⟨true⟩, ⟨true⟩), 5)
  rw [ha1]
  rfl

/-- Concrete multi-dimensional witness in `setRBModel MultiDimResource`, evaluating
`unbox (box (1, 0, 1) (if tt then tt else ff))` under `multiDimCostParams` to value `⟨true⟩` with
exact three-dimensional cost `(2, 0, 1)`. -/
theorem setRBModel_multiDim_witness :
    let inner : GTerm MultiDimResource := .box (1, 0, 1) (.ite .tt .tt .ff)
    let t : GTerm MultiDimResource := .unbox inner
    ∃ ht : GHasType multiDimCostParams [] (3, 1, 1) (2, 0, 1) t .bool,
      rbInterp (setRBModel MultiDimResource) ht PUnit.unit =
        (⟨true⟩, (2, 0, 1)) := by
  intro inner t
  let M := setRBModel MultiDimResource
  let hite_raw := GHasType.ite (δ := multiDimCostParams) (Γ := []) (r := (3, 1, 1)) .tt .tt .ff
  have hite :
      GHasType multiDimCostParams [] (3, 1, 1) (1, 0, 1) (.ite .tt .tt .ff) .bool := by
    have heq : (⊥ + (⊥ ⊔ ⊥) + multiDimCostParams.ifCost : MultiDimResource) = (1, 0, 1) := by
      rw [multiDimResource_bot_eq_zero, cm_multiDimCostParams_ifCost]
      rfl
    exact heq ▸ hite_raw
  have hbox : GHasType multiDimCostParams [] (3, 1, 1) (1, 0, 1) inner (.box (1, 0, 1) .bool) :=
    .box hite le_rfl
  have hunbox : GHasType multiDimCostParams [] (3, 1, 1) (2, 0, 1) t .bool := by
    have h := GHasType.unbox hbox
    rwa [cm_multiDimCostParams_unboxCost, multiDimResource_add] at h
  refine ⟨hunbox, ?_⟩
  have h1 := rbInterp_unbox M hbox hunbox
  obtain ⟨_, h2⟩ := rbInterp_box M hite le_rfl hbox
  have h3 : rbInterp M hite =
      rbIteMor M multiDimCostParams .bool
        (lift (toUnit (M.ctxObj []) ≫ M.1.ttMor) (toUnit (M.ctxObj []) ≫ M.1.botMor))
        (lift (toUnit (M.ctxObj []) ≫ M.1.ttMor) (toUnit (M.ctxObj []) ≫ M.1.botMor))
        (lift (toUnit (M.ctxObj []) ≫ M.1.ffMor) (toUnit (M.ctxObj []) ≫ M.1.botMor)) := by
    rw [rbInterp_unique M hite hite_raw,
      rbInterp_ite M
        (GHasType.tt (δ := multiDimCostParams) (Γ := []) (r := (3, 1, 1)))
        (GHasType.tt (δ := multiDimCostParams)) (GHasType.ff (δ := multiDimCostParams)) hite_raw,
      rbInterp_tt M (Γ := []) (r := (3, 1, 1)) .tt,
      rbInterp_ff M (Γ := []) (r := (3, 1, 1)) .ff]
  rw [h2] at h1
  have hm := ConcreteCategory.congr_hom h1 PUnit.unit
  refine hm.trans ?_
  change (setToVal .bool (valToSet .bool (rbInterp M hite PUnit.unit).1),
    (rbInterp M hite PUnit.unit).2 + multiDimCostParams.unboxCost) = (⟨true⟩, (2, 0, 1))
  have hi := ConcreteCategory.congr_hom h3 PUnit.unit
  rw [hi]
  rfl

end SetModel

section PresheafModel

private theorem natTrans_app_map {L : Type u} [Category L] {F G : L ⥤ Type u}
    (α : F ⟶ G) {r₁ r₂ : L} (hr : r₁ ⟶ r₂) (x : F.obj r₁) :
    α.app r₂ (F.map hr x) = G.map hr (α.app r₁ x) := by
  have h := ConcreteCategory.congr_hom (α.naturality hr) x
  exact h

private theorem functor_map_id_apply {L : Type u} [Category L] (F : L ⥤ Type u) (r : L)
    (x : F.obj r) : F.map (𝟙 r) x = x :=
  ConcreteCategory.congr_hom (F.map_id r) x

private theorem functor_map_comp_apply {L : Type u} [Category L] (F : L ⥤ Type u)
    {r₁ r₂ r₃ : L} (f : r₁ ⟶ r₂) (g : r₂ ⟶ r₃) (x : F.obj r₁) :
    F.map (f ≫ g) x = F.map g (F.map f x) := by
  simp

/-- Kripke cost-bounded natural function family at stage `r : L` between presheaves
`F G : L ⥤ Type u` with output cost bounded by grade `c : L`. -/
@[ext]
structure KripkeFun {L : Type u} [Preorder L] (F G : L ⥤ Type u) (c r : L) : Type u where
  /-- Stagewise evaluation at every future budget `r' ≥ r`. -/
  apply : ∀ r', r ≤ r' → F.obj r' → G.obj r' × { b : L // b ≤ c }
  /-- Naturality across future budget weakenings `r ≤ r₁ ≤ r₂`. -/
  naturality : ∀ {r₁ r₂ : L} (hr₁ : r ≤ r₁) (hr₂ : r₁ ≤ r₂) (x : F.obj r₁),
    apply r₂ (hr₁.trans hr₂) (F.map (homOfLE hr₂) x) =
      ((G.map (homOfLE hr₂) (apply r₁ hr₁ x).1), (apply r₁ hr₁ x).2)

/-- Presheaf of Kripke cost-bounded functions `F ⇒_c G` in `L ⥤ Type u`. -/
def kripkeArrPresheaf {L : Type u} [Preorder L] (F G : L ⥤ Type u) (c : L) : L ⥤ Type u where
  obj r := KripkeFun F G c r
  map {_ _} hr := ↾fun f =>
    { apply := fun r' hr' x => f.apply r' (hr.le.trans hr') x
      naturality := fun hr₁ hr₂ x => f.naturality (hr.le.trans hr₁) hr₂ x }
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    ext r' hr' x <;> rfl
  map_comp _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    ext r' hr' x <;> rfl

/-- Presheaf value carrier in `L ⥤ Type u` assigned to each graded type `GTy L`. -/
def PresheafVal (L : Type u) [Preorder L] : GTy L → (L ⥤ Type u)
  | .bool => (Functor.const L).obj (ULift.{u} Bool)
  | .nat => (Functor.const L).obj (ULift.{u} ℕ)
  | .prod A B => PresheafVal L A ⊗ PresheafVal L B
  | .arr c A B => kripkeArrPresheaf (PresheafVal L A) (PresheafVal L B) c
  | .box s A => PresheafVal L A ⊗ (Functor.const L).obj { b : L // b ≤ s }

/-- Presheaf value carrier for graded arrow types `A →[c] B` in `L ⥤ Type u`. -/
abbrev PArrObj (L : Type u) [Preorder L] (c : L) (A B : GTy L) : L ⥤ Type u :=
  kripkeArrPresheaf (PresheafVal L A) (PresheafVal L B) c

/-- Presheaf value carrier for graded box types `□_s A` in `L ⥤ Type u`. -/
abbrev PBoxObj (L : Type u) [Preorder L] (s : L) (A : GTy L) : L ⥤ Type u :=
  PresheafVal L A ⊗ (Functor.const L).obj { b : L // b ≤ s }

/-- Canonical natural transformation from `rbValObj` to `PresheafVal` in `L ⥤ Type u`. -/
def valToP {L : Type u} [Preorder L] :
    ∀ A : GTy L,
      rbValObj ((Functor.const L).obj (ULift.{u} Bool))
        ((Functor.const L).obj (ULift.{u} ℕ)) (PArrObj L) (PBoxObj L) A ⟶
        PresheafVal L A
  | .bool => 𝟙 _
  | .nat => 𝟙 _
  | .prod A B => valToP A ⊗ₘ valToP B
  | .arr _ _ _ => 𝟙 _
  | .box _ _ => 𝟙 _

/-- Canonical inverse natural transformation from `PresheafVal` to `rbValObj` in `L ⥤ Type u`. -/
def pToVal {L : Type u} [Preorder L] :
    ∀ A : GTy L,
      PresheafVal L A ⟶
        rbValObj ((Functor.const L).obj (ULift.{u} Bool))
          ((Functor.const L).obj (ULift.{u} ℕ)) (PArrObj L) (PBoxObj L) A
  | .bool => 𝟙 _
  | .nat => 𝟙 _
  | .prod A B => pToVal A ⊗ₘ pToVal B
  | .arr _ _ _ => 𝟙 _
  | .box _ _ => 𝟙 _

private theorem valToP_comp_pToVal {L : Type u} [Preorder L] (A : GTy L) :
    valToP A ≫ pToVal A = 𝟙 _ := by
  induction A with
  | bool | nat | arr _ _ _ | box _ _ => exact Category.id_comp _
  | prod A B ihA ihB =>
      dsimp only [valToP, pToVal, PresheafVal]
      rw [tensorHom_comp_tensorHom, ihA, ihB, id_tensorHom_id]

private theorem pToVal_comp_valToP {L : Type u} [Preorder L] (A : GTy L) :
    pToVal A ≫ valToP A = 𝟙 _ := by
  induction A with
  | bool | nat | arr _ _ _ | box _ _ => exact Category.id_comp _
  | prod A B ihA ihB =>
      dsimp only [valToP, pToVal, PresheafVal]
      rw [tensorHom_comp_tensorHom, ihA, ihB, id_tensorHom_id]

private theorem valToP_pToVal_app {L : Type u} [Preorder L] (A : GTy L) (r : L)
    (x : (PresheafVal L A).obj r) :
    (valToP A).app r ((pToVal A).app r x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pToVal_comp_valToP A) r) x

private theorem pToVal_valToP_app {L : Type u} [Preorder L] (A : GTy L) (r : L)
    (x : (rbValObj ((Functor.const L).obj (ULift.{u} Bool))
      ((Functor.const L).obj (ULift.{u} ℕ)) (PArrObj L) (PBoxObj L) A).obj r) :
    (pToVal A).app r ((valToP A).app r x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (valToP_comp_pToVal A) r) x

private abbrev PValObj (L : Type u) [Preorder L] : GTy L → (L ⥤ Type u) :=
  rbValObj ((Functor.const L).obj (ULift.{u} Bool))
    ((Functor.const L).obj (ULift.{u} ℕ)) (PArrObj L) (PBoxObj L)

/-- Categorical resource-bounded signature `presheafRBStruct L` in `L ⥤ Type u` using
`constResourcePresheaf L` for internal cost accounting and Kripke bounded exponentials for
arrows. -/
abbrev presheafRBStruct (L : Type u) [ResourceLattice L] :
    RBCatStruct L (L ⥤ Type u) where
  resObj := constResourcePresheaf L
  leObj := (Functor.const L).obj { p : L × L // p.1 ≤ p.2 }
  leMap := { app := fun _ => ↾Subtype.val, naturality := fun _ _ _ => rfl }
  addMor := constAddNat L
  supMor := constSupNat L
  botMor := constBotNat L
  constRes a := { app := fun _ => ↾fun _ => a, naturality := fun _ _ _ => rfl }
  baseBool := (Functor.const L).obj (ULift.{u} Bool)
  baseNat := (Functor.const L).obj (ULift.{u} ℕ)
  arrObj := PArrObj L
  boxObj := PBoxObj L
  ttMor := { app := fun _ => ↾fun _ => ⟨true⟩, naturality := fun _ _ _ => rfl }
  ffMor := { app := fun _ => ↾fun _ => ⟨false⟩, naturality := fun _ _ _ => rfl }
  natLitMor n := { app := fun _ => ↾fun _ => ⟨n⟩, naturality := fun _ _ _ => rfl }
  iteMor A :=
    { app := fun _ => ↾fun p => if p.1.down then p.2.1 else p.2.2
      naturality := fun _ _ _ => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨c⟩, ⟨_, _⟩⟩ => ?_
        cases c <;> rfl }
  evalMor c A B :=
    { app := fun r => ↾fun p =>
        let res := p.1.apply r le_rfl ((valToP A).app r p.2)
        ((pToVal B).app r res.1, res.2.1)
      naturality := fun {r₁ r₂} hr => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨f, a⟩ => ?_
        let f' : KripkeFun (PresheafVal L A) (PresheafVal L B) c r₁ := f
        have hhr : homOfLE hr.le = hr := Subsingleton.elim _ _
        have ha := natTrans_app_map (valToP A) hr a
        have hnat := f'.naturality le_rfl hr.le ((valToP A).app r₁ a)
        rw [hhr] at hnat
        have hfb := natTrans_app_map (pToVal B) hr (f'.apply r₁ le_rfl ((valToP A).app r₁ a)).1
        have hnat1 := congrArg Prod.fst hnat
        have hnat2 := congrArg (fun q => q.2.1) hnat
        apply Prod.ext
        · change (pToVal B).app r₂
              (f'.apply r₂ (hr.le.trans le_rfl)
                ((valToP A).app r₂ ((PValObj L A).map hr a))).1 =
            (PValObj L B).map hr
              ((pToVal B).app r₁ (f'.apply r₁ le_rfl ((valToP A).app r₁ a)).1)
          rw [ha, hnat1]
          exact hfb
        · change (f'.apply r₂ (hr.le.trans le_rfl)
              ((valToP A).app r₂ ((PValObj L A).map hr a))).2.1 =
            (f'.apply r₁ le_rfl ((valToP A).app r₁ a)).2.1
          rw [ha, hnat2] }
  curry c A B X h hh :=
    { app := fun r => ↾fun x =>
        { apply := fun r' hr a =>
            let pairArg : (X ⊗ rbValObj ((Functor.const L).obj (ULift.{u} Bool))
                ((Functor.const L).obj (ULift.{u} ℕ)) (PArrObj L) (PBoxObj L) A).obj r' :=
              (X.map (homOfLE hr) x, (pToVal A).app r' a)
            let res := h.app r' pairArg
            ((valToP B).app r' res.1, ⟨res.2, by
              rcases hh with ⟨w, hw⟩
              have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hw r') pairArg
              have hle := (w.app r' pairArg).2
              change (w.app r' pairArg).1 = (res.2, c) at hcomp
              rw [hcomp] at hle
              exact hle⟩)
          naturality := fun {r₁ r₂} hr₁ hr₂ a => by
            have hnatX : X.map (homOfLE hr₂) (X.map (homOfLE hr₁) x) =
                X.map (homOfLE (hr₁.trans hr₂)) x := by
              have hhom : homOfLE hr₁ ≫ homOfLE hr₂ = homOfLE (hr₁.trans hr₂) := rfl
              rw [← hhom, functor_map_comp_apply]
            have ha := natTrans_app_map (pToVal A) (homOfLE hr₂) a
            let arg₁ : (X ⊗ rbValObj ((Functor.const L).obj (ULift.{u} Bool))
                ((Functor.const L).obj (ULift.{u} ℕ)) (PArrObj L) (PBoxObj L) A).obj r₁ :=
              (X.map (homOfLE hr₁) x, (pToVal A).app r₁ a)
            have hnath := natTrans_app_map h (homOfLE hr₂) arg₁
            have hnatB := natTrans_app_map (valToP B) (homOfLE hr₂) (h.app r₁ arg₁).1
            apply Prod.ext
            · dsimp only
              rw [← hnatX, ha]
              change (valToP B).app r₂ (h.app r₂ ((X ⊗ _).map (homOfLE hr₂) arg₁)).1 = _
              rw [congrArg Prod.fst hnath]
              exact hnatB
            · apply Subtype.ext
              dsimp only
              rw [← hnatX, ha]
              change (h.app r₂ ((X ⊗ _).map (homOfLE hr₂) arg₁)).2 = (h.app r₁ arg₁).2
              exact congrArg Prod.snd hnath }
      naturality := fun {r₁ r₂} hr => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        apply KripkeFun.ext
        funext r' hr' a
        have hnatX : X.map (homOfLE hr') (X.map hr x) =
            X.map (homOfLE (hr.le.trans hr')) x := by
          have hhom : hr ≫ homOfLE hr' = homOfLE (hr.le.trans hr') := rfl
          rw [← hhom, functor_map_comp_apply]
        apply Prod.ext
        · change (valToP B).app r'
              (h.app r' (X.map (homOfLE hr') (X.map hr x), (pToVal A).app r' a)).1 =
            (valToP B).app r'
              (h.app r' (X.map (homOfLE (hr.le.trans hr')) x, (pToVal A).app r' a)).1
          rw [hnatX]
        · apply Subtype.ext
          change (h.app r' (X.map (homOfLE hr') (X.map hr x), (pToVal A).app r' a)).2 =
            (h.app r' (X.map (homOfLE (hr.le.trans hr')) x, (pToVal A).app r' a)).2
          rw [hnatX] }
  boxIntro s A X t ht :=
    { app := fun r => ↾fun x =>
        ((valToP A).app r (t.app r x).1, ⟨(t.app r x).2, by
          rcases ht with ⟨w, hw⟩
          have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hw r) x
          have hle := (w.app r x).2
          change (w.app r x).1 = ((t.app r x).2, s) at hcomp
          rw [hcomp] at hle
          exact hle⟩)
      naturality := fun {r₁ r₂} hr => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have hnatt := natTrans_app_map t hr x
        have hnatA := natTrans_app_map (valToP A) hr (t.app r₁ x).1
        apply Prod.ext
        · dsimp [PBoxObj]
          change (valToP A).app r₂ (t.app r₂ (X.map hr x)).1 =
            (PresheafVal L A).map hr ((valToP A).app r₁ (t.app r₁ x).1)
          rw [congrArg Prod.fst hnatt]
          exact hnatA
        · apply Subtype.ext
          dsimp [PBoxObj]
          exact congrArg Prod.snd hnatt }
  boxCounit _ A :=
    { app := fun r => ↾fun p => (pToVal A).app r p.1
      naturality := fun {r₁ r₂} hr => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        exact natTrans_app_map (pToVal A) hr p.1 }
  boxMono _ hs :=
    { app := fun _ => ↾fun p => (p.1, ⟨p.2.1, p.2.2.trans hs⟩)
      naturality := fun _ _ _ => rfl }
  arrMono _ _ hc :=
    { app := fun _ => ↾fun f =>
        { apply := fun r' hr' a =>
            let p := f.apply r' hr' a
            (p.1, ⟨p.2.1, p.2.2.trans hc⟩)
          naturality := fun hr₁ hr₂ x => by
            have hnat := f.naturality hr₁ hr₂ x
            apply Prod.ext
            · dsimp only
              exact congrArg Prod.fst hnat
            · apply Subtype.ext
              dsimp only
              exact congrArg (fun p => p.2.1) hnat }
      naturality := fun _ _ _ => rfl }
  boxMap _ {A B} g :=
    { app := fun r => ↾fun p => ((valToP B).app r (g.app r ((pToVal A).app r p.1)), p.2)
      naturality := fun {r₁ r₂} hr => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_
        have ha := natTrans_app_map (pToVal A) hr a
        have hnatg := natTrans_app_map g hr ((pToVal A).app r₁ a)
        have hnatB := natTrans_app_map (valToP B) hr (g.app r₁ ((pToVal A).app r₁ a))
        apply Prod.ext
        · dsimp [PBoxObj]
          change (valToP B).app r₂ (g.app r₂ ((pToVal A).app r₂ ((PresheafVal L A).map hr a))) =
            (PresheafVal L B).map hr ((valToP B).app r₁ (g.app r₁ ((pToVal A).app r₁ a)))
          rw [ha, hnatg, hnatB]
        · rfl }

private abbrev toRes {L : Type u} [ResourceLattice L] {r : L}
    (x : (constResourcePresheaf L).obj r) : L := x

private theorem presheaf_internalLe_iff {L : Type u} [ResourceLattice L]
    {X : L ⥤ Type u} (f g : X ⟶ (presheafRBStruct L).resObj) :
    InternalLe (presheafRBStruct L) f g ↔ ∀ r x, toRes (f.app r x) ≤ toRes (g.app r x) := by
  constructor
  · rintro ⟨w, hw⟩ r x
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hw r) x
    have hle := (w.app r x).2
    change (w.app r x).1 = (toRes (f.app r x), toRes (g.app r x)) at hcomp
    rw [hcomp] at hle
    exact hle
  · intro hfg
    refine ⟨{ app := fun r => ↾fun x => ⟨(toRes (f.app r x), toRes (g.app r x)), hfg r x⟩
              naturality := fun {r₁ r₂} hr => by
                refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
                exact Prod.ext (natTrans_app_map f hr x) (natTrans_app_map g hr x) }, ?_⟩
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

private theorem isLawfulRBOrder_presheaf (L : Type u) [ResourceLattice L] :
    IsLawfulRBOrder (presheafRBStruct L) := by
  refine ⟨⟨fun {Z} g h eq => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eq r) x
  · intro X f
    exact (presheaf_internalLe_iff f f).mpr fun _ _ => le_rfl
  · intro X f g h hfg hgh
    exact (presheaf_internalLe_iff f h).mpr fun r x =>
      ((presheaf_internalLe_iff f g).mp hfg r x).trans
        ((presheaf_internalLe_iff g h).mp hgh r x)
  · intro X f
    exact (presheaf_internalLe_iff _ f).mpr fun _ _ => bot_le
  · intro X f₁ f₂ g₁ g₂ hf hg
    exact (presheaf_internalLe_iff _ _).mpr fun r x =>
      add_le_add ((presheaf_internalLe_iff f₁ f₂).mp hf r x)
        ((presheaf_internalLe_iff g₁ g₂).mp hg r x)
  · intro X f g
    exact (presheaf_internalLe_iff _ _).mpr fun _ _ => le_sup_left
  · intro X f g
    exact (presheaf_internalLe_iff _ _).mpr fun _ _ => le_sup_right
  · intro X f g h hf hg
    exact (presheaf_internalLe_iff _ _).mpr fun r x =>
      sup_le ((presheaf_internalLe_iff f h).mp hf r x)
        ((presheaf_internalLe_iff g h).mp hg r x)

private theorem isLawfulRBConst_presheaf (L : Type u) [ResourceLattice L] :
    IsLawfulRBConst (presheafRBStruct L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro a b; exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro a b; exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro a b hab
    exact (presheaf_internalLe_iff _ _).mpr fun _ _ => hab

private theorem isLawfulRBCurrying_presheaf (L : Type u) [ResourceLattice L] :
    IsLawfulRBCurrying (presheafRBStruct L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c A B
    exact (presheaf_internalLe_iff _ _).mpr fun r ⟨f, a⟩ =>
      (f.apply r le_rfl ((valToP A).app r a)).2.2
  · intro c A B X h hh
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun p => ?_)
    rcases p with ⟨x, a⟩
    let pairArg : (X ⊗ (presheafRBStruct L).valObj A).obj r :=
      (X.map (homOfLE (le_refl r)) x, (pToVal A).app r ((valToP A).app r a))
    let pOrig : (X ⊗ (presheafRBStruct L).valObj A).obj r := (x, a)
    change ((pToVal B).app r ((valToP B).app r (h.app r pairArg).1), (h.app r pairArg).2) =
      h.app r pOrig
    have hxid : X.map (homOfLE (le_refl r)) x = x := functor_map_id_apply X r x
    have hp : pairArg = pOrig :=
      Prod.ext hxid (pToVal_valToP_app (L := L) A r a)
    rw [hp, pToVal_valToP_app (L := L) B r]
    rfl
  · intro c A B X h hh k hk
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply KripkeFun.ext
    funext r' hr' a
    have hnatk := natTrans_app_map k (homOfLE hr') x
    let pairArg : (X ⊗ (presheafRBStruct L).valObj A).obj r' :=
      (X.map (homOfLE hr') x, (pToVal A).app r' a)
    have hkapp := ConcreteCategory.congr_hom (NatTrans.congr_app hk r') pairArg
    have hfun : (k.app r x).apply r' hr' a =
        ((k.app r' (X.map (homOfLE hr') x)).apply r' le_rfl a) := by
      have h' := congrArg (fun f => KripkeFun.apply f r' le_rfl a) hnatk.symm
      exact h'
    change ((pToVal B).app r'
        (((k.app r' (X.map (homOfLE hr') x)).apply r' le_rfl
          ((valToP A).app r' ((pToVal A).app r' a))).1),
      (((k.app r' (X.map (homOfLE hr') x)).apply r' le_rfl
        ((valToP A).app r' ((pToVal A).app r' a))).2.1)) = h.app r' pairArg at hkapp
    rw [valToP_pToVal_app (L := L) A r' a] at hkapp
    apply Prod.ext
    · change ((k.app r x).apply r' hr' a).1 = (valToP B).app r' (h.app r' pairArg).1
      rw [congrArg Prod.fst hfun]
      have h1 := congrArg ((valToP B).app r') (congrArg Prod.fst hkapp)
      rwa [valToP_pToVal_app (L := L)] at h1
    · apply Subtype.ext
      change ((k.app r x).apply r' hr' a).2.1 = (h.app r' pairArg).2
      rw [congrArg (fun p => p.2.1) hfun]
      exact congrArg Prod.snd hkapp
  · intro c A B
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro c₁ c₂ c₃ A B h₁ h₂
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro c₁ c₂ A B X h hc hh₁ hh₂
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro c₁ c₂ A B hc
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

private theorem isLawfulRBBox_presheaf (L : Type u) [ResourceLattice L] :
    IsLawfulRBBox (presheafRBStruct L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s A; exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro s₁ s₂ s₃ A h₁ h₂
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro s₁ s₂ A hs
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · intro s₁ s₂ A X t hs ht₁ ht₂
    refine NatTrans.ext (funext fun r => ?_)
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  · intro s A
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun p => ?_)
    rcases p with ⟨a, b⟩
    exact Prod.ext (valToP_pToVal_app (L := L) A r a) rfl
  · intro s A B D f g
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun p => ?_)
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · change (valToP D).app r (g.app r (f.app r ((pToVal A).app r a))) =
        (valToP D).app r
          (g.app r ((pToVal B).app r ((valToP B).app r (f.app r ((pToVal A).app r a)))))
      rw [pToVal_valToP_app (L := L) B r]
    · rfl
  · intro s A B g
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun p => ?_)
    rcases p with ⟨a, b⟩
    change (pToVal B).app r ((valToP B).app r (g.app r ((pToVal A).app r a))) =
      g.app r ((pToVal A).app r a)
    exact pToVal_valToP_app (L := L) B r _
  · intro s A B X t g ht ht'
    refine NatTrans.ext (funext fun r => ?_)
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · change (valToP B).app r (g.app r ((pToVal A).app r ((valToP A).app r (t.app r x).1))) =
        (valToP B).app r (g.app r (t.app r x).1)
      rw [pToVal_valToP_app (L := L) A r]
    · apply Subtype.ext
      rfl
  · intro s₁ s₂ A B g hs
    exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

private theorem isLawfulRBIte_presheaf (L : Type u) [ResourceLattice L] :
    IsLawfulRBIte (presheafRBStruct L) := by
  refine ⟨?_, ?_⟩
  · intro A
    exact (presheaf_internalLe_iff _ _).mpr fun _ ⟨⟨c⟩, ⟨⟨_, bt⟩, ⟨_, bf⟩⟩⟩ => by
      cases c <;> dsimp [presheafRBStruct]
      · exact le_sup_right (α := L)
      · exact le_sup_left (α := L)
  · intro A B g
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _
      fun ⟨⟨c⟩, ⟨⟨vt, bt⟩, ⟨vf, bf⟩⟩⟩ => ?_)
    cases c <;> rfl

/-- `presheafRBStruct L` satisfies all categorical resource-bounded model laws. -/
theorem presheafRBStruct_lawful (L : Type u) [ResourceLattice L] :
    IsLawfulRBModel (presheafRBStruct L) :=
  ⟨isLawfulRBOrder_presheaf L, isLawfulRBConst_presheaf L,
    isLawfulRBCurrying_presheaf L, isLawfulRBBox_presheaf L, isLawfulRBIte_presheaf L⟩

/-- Lawful categorical presheaf resource-bounded model `presheafRBModel L` in `L ⥤ Type u`. -/
abbrev presheafRBModel (L : Type u) [ResourceLattice L] :
    RBCatModel L (L ⥤ Type u) :=
  ⟨presheafRBStruct L, presheafRBStruct_lawful L⟩

/-- Natural embedding of the syntactic cost transformation `gCostNat δ A : gSemPresheaf δ A ⟶
downsetPresheaf L` into `(presheafRBModel L).1.resObj` via `downsetToConst L`. -/
def gSemPresheaf_to_presheafCost {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (A : GTy L) :
    gSemPresheaf δ A ⟶ (presheafRBModel L).1.resObj :=
  gCostNat δ A ≫ downsetToConst L

/-- Componentwise value of `gSemPresheaf_to_presheafCost`. -/
@[simp]
theorem gSemPresheaf_to_presheafCost_app {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (A : GTy L) (r : L) (x : (gSemPresheaf δ A).obj r) :
    (gSemPresheaf_to_presheafCost δ A).app r x = x.1.2 :=
  rfl

/-- Non-degeneracy check for `presheafRBModel`: `ttMor` and `ffMor` are distinct natural
transformations, and over `ℕ` constant bounds `0` and `1` are distinct. -/
theorem presheafRBModel_consistent (L : Type u) [ResourceLattice L]
    [Inhabited L] :
    (presheafRBModel L).1.ttMor ≠ (presheafRBModel L).1.ffMor ∧
      ((presheafRBModel ℕ).1.constRes 0 ≠ (presheafRBModel ℕ).1.constRes 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have htrue := ConcreteCategory.congr_hom (NatTrans.congr_app h (default : L)) PUnit.unit
    cases htrue
  · have hzero := ConcreteCategory.congr_hom (NatTrans.congr_app h (0 : ℕ)) PUnit.unit
    cases hzero

private theorem cm_rbAppMor_presheaf_app {c : ℕ} {A B : GTy ℕ}
    (mf : ((presheafRBModel ℕ).ctxObj []) ⟶
      (presheafRBModel ℕ).1.arrObj c A B ⊗ (presheafRBModel ℕ).1.resObj)
    (ma : ((presheafRBModel ℕ).ctxObj []) ⟶
      (presheafRBModel ℕ).1.valObj A ⊗ (presheafRBModel ℕ).1.resObj)
    (r : ℕ) (u : ((presheafRBModel ℕ).ctxObj []).obj r) :
    (rbAppMor (presheafRBModel ℕ) timeCostParams c A B mf ma).app r u =
      ((pToVal B).app r
        (((mf.app r u).1.apply r le_rfl ((valToP A).app r (ma.app r u).1)).1),
        toRes (mf.app r u).2 + toRes (ma.app r u).2 +
          ((mf.app r u).1.apply r le_rfl ((valToP A).app r (ma.app r u).1)).2.1 +
          timeCostParams.appCost) :=
  rfl

/-- Benchmark evaluation in `presheafRBModel ℕ`: at every budget stage `r : ℕ`, interpreting
`benchTerm` under `timeCostParams` yields `(⟨true⟩, ⟨true⟩)` with cost `5`, matching the syntactic
presheaf cost extracted via `gSemPresheaf_to_presheafCost` on `benchTerm_semantic_soundness`. -/
theorem presheafRBModel_benchTerm (r : ℕ) :
    let u0 : ((presheafRBModel ℕ).ctxObj []).obj r := PUnit.unit
    (rbInterp (presheafRBModel ℕ) benchTerm_hasTypeWithin.1).app r u0 =
      ((⟨true⟩, ⟨true⟩), (5 : ℕ)) ∧
    ∃ x : (gSemPresheaf timeCostParams (.prod .bool .bool)).obj 10,
      (gSemPresheaf_to_presheafCost timeCostParams (.prod .bool .bool)).app 10 x =
        ((rbInterp (presheafRBModel ℕ) benchTerm_hasTypeWithin.1).app r u0).2 := by
  intro u0
  let M := presheafRBModel ℕ
  let rhs : (M.valObj (.prod .bool .bool) ⊗ M.1.resObj).obj r := ((⟨true⟩, ⟨true⟩), (5 : ℕ))
  have hval : (rbInterp M benchTerm_hasTypeWithin.1).app r u0 = rhs := by
    have harg_body : rbInterp M cm_ite_body_derivation =
        rbIteMor M timeCostParams .bool
          (lift (M.ctxProj [.bool] 0 .bool rfl) (toUnit (M.ctxObj [.bool]) ≫ M.1.botMor))
          (lift (toUnit (M.ctxObj [.bool]) ≫ M.1.ttMor) (toUnit (M.ctxObj [.bool]) ≫ M.1.botMor))
          (lift (toUnit (M.ctxObj [.bool]) ≫ M.1.ffMor)
            (toUnit (M.ctxObj [.bool]) ≫ M.1.botMor)) := by
      rw [rbInterp_unique M cm_ite_body_derivation cm_ite_body_raw,
        rbInterp_ite M
          (GHasType.var (δ := timeCostParams) (Γ := [.bool]) (r := 10) (x := 0) (A := .bool) rfl)
          (GHasType.tt (δ := timeCostParams)) (GHasType.ff (δ := timeCostParams)) cm_ite_body_raw,
        rbInterp_var M (Γ := [.bool]) (r := 10) (x := 0) (A := .bool) rfl (GHasType.var rfl),
        rbInterp_tt M (Γ := [.bool]) (r := 10) GHasType.tt,
        rbInterp_ff M (Γ := [.bool]) (r := 10) GHasType.ff]
    obtain ⟨w_arg, harg⟩ := rbInterp_lam M cm_ite_body_derivation le_rfl benchArg_derivation
    have hcall_mor : rbInterp M cm_call_derivation =
        rbAppMor M timeCostParams 1 .bool .bool
          (lift (M.ctxProj [.arr 1 .bool .bool] 0 (.arr 1 .bool .bool) rfl)
            (toUnit (M.ctxObj [.arr 1 .bool .bool]) ≫ M.1.botMor))
          (lift (toUnit (M.ctxObj [.arr 1 .bool .bool]) ≫ M.1.ttMor)
            (toUnit (M.ctxObj [.arr 1 .bool .bool]) ≫ M.1.botMor)) := by
      rw [rbInterp_unique M cm_call_derivation cm_call_raw,
        rbInterp_app M (GHasType.var (Γ := [.arr 1 .bool .bool]) rfl)
          (GHasType.tt (Γ := [.arr 1 .bool .bool])) cm_call_raw,
        rbInterp_var M (Γ := [.arr 1 .bool .bool]) (r := 10) (x := 0)
          (A := .arr 1 .bool .bool) rfl (.var rfl),
        rbInterp_tt M (Γ := [.arr 1 .bool .bool]) (r := 10) .tt]
    have hfn_body : rbInterp M (.pair cm_call_derivation cm_call_derivation) =
        lift (lift (rbInterp M cm_call_derivation ≫ fst _ _)
            (rbInterp M cm_call_derivation ≫ fst _ _))
          (M.1.addM (rbInterp M cm_call_derivation ≫ snd _ _)
            (rbInterp M cm_call_derivation ≫ snd _ _)) :=
      rbInterp_pair M cm_call_derivation cm_call_derivation
        (.pair cm_call_derivation cm_call_derivation)
    rw [hcall_mor] at hfn_body
    obtain ⟨_, hfn⟩ := rbInterp_lam M (.pair cm_call_derivation cm_call_derivation)
      (by decide) benchFn_derivation
    have hm := (rbInterp_unique M benchTerm_hasTypeWithin.1 benchTerm_raw).trans
      (rbInterp_app M benchFn_derivation benchArg_derivation benchTerm_raw)
    rw [hfn, harg] at hm
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hm r) u0
    refine happ.trans ?_
    rw [cm_rbAppMor_presheaf_app]
    let fArg := ((lift (M.1.curry 1 .bool .bool (M.ctxObj [])
      (rbInterp M cm_ite_body_derivation) w_arg)
      (toUnit (M.ctxObj []) ≫ M.1.botMor)).app r u0).1
    let fnCtx : (M.ctxObj [.arr 1 .bool .bool]).obj r :=
      ((M.ctxObj []).map (homOfLE le_rfl) u0,
        (pToVal (.arr 1 .bool .bool)).app r ((valToP (.arr 1 .bool .bool)).app r fArg))
    let argCtx : (M.ctxObj [.bool]).obj r := (PUnit.unit, ⟨true⟩)
    have hf1 := ConcreteCategory.congr_hom (NatTrans.congr_app hfn_body r) fnCtx
    have ha1 := ConcreteCategory.congr_hom (NatTrans.congr_app harg_body r) argCtx
    change ((pToVal (.prod .bool .bool)).app r
        ((valToP (.prod .bool .bool)).app r
          ((rbInterp M (.pair cm_call_derivation cm_call_derivation)).app r fnCtx).1),
      0 + 0 +
        toRes ((rbInterp M (.pair cm_call_derivation cm_call_derivation)).app r fnCtx).2 +
        timeCostParams.appCost) = rhs
    rw [hf1]
    change ((pToVal (.prod .bool .bool)).app r
        ((valToP (.prod .bool .bool)).app r
          ((pToVal .bool).app r ((valToP .bool).app r
              ((rbInterp M cm_ite_body_derivation).app r argCtx).1),
           (pToVal .bool).app r ((valToP .bool).app r
              ((rbInterp M cm_ite_body_derivation).app r argCtx).1))),
      0 + 0 +
        ((0 + 0 + toRes ((rbInterp M cm_ite_body_derivation).app r argCtx).2 +
            timeCostParams.appCost) +
         (0 + 0 + toRes ((rbInterp M cm_ite_body_derivation).app r argCtx).2 +
            timeCostParams.appCost)) +
        timeCostParams.appCost) = rhs
    rw [ha1]
    rfl
  obtain ⟨_, _, x, _, hcost⟩ := benchTerm_semantic_soundness
  refine ⟨hval, x, ?_⟩
  rw [hval, gSemPresheaf_to_presheafCost_app]
  exact hcost

end PresheafModel

end Papers.arxiv_2512_06952
