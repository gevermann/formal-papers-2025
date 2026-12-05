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

public import Papers.arxiv_2512_06952.PresheafSemantics
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Graded Box Modality Subpresheaves

Formalization of Section 4.4 (`Box modality`, Lemma 4.9) via `CategoryTheory.Subfunctor` on
`synTypePresheaf` and `gSemPresheaf`, fixed-tag presheaves, natural isomorphisms, monic
inclusions, and `.box s A` counterexamples for Mannucci and Thuro (*Resource-Bounded Type
Theory: Compositional Cost Analysis via Graded Modalities*, `arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.synBoxSubfunctor`, `Papers.arxiv_2512_06952.synFixedBoxPresheaf`,
  `Papers.arxiv_2512_06952.synFixedBoxIsoSubfunctor`,
  `Papers.arxiv_2512_06952.synFixedBoxCounitNat`,
  `Papers.arxiv_2512_06952.synFixedBoxToSynTypeNat`, `Papers.arxiv_2512_06952.synBoxCounitNat`,
  `Papers.arxiv_2512_06952.counterexample_synBoxCounitNat_not_mono`: syntactic box
  `Subfunctor`, fixed-tag presheaf, monic inclusions, counit, and counterexample.
- `Papers.arxiv_2512_06952.gBoxSubfunctor`, `Papers.arxiv_2512_06952.gFixedBoxPresheaf`,
  `Papers.arxiv_2512_06952.gFixedBoxIsoSubfunctor`,
  `Papers.arxiv_2512_06952.gFixedBoxCounitNat`, `Papers.arxiv_2512_06952.gFixedBoxToGSemNat`,
  `Papers.arxiv_2512_06952.counterexample_gBoxCounitNat_not_mono`: graded counterparts on
  `gSemPresheaf`.

## Source correspondence

Formalizes Section 4.4 (`Box modality`, Lemma 4.9) of `main.tex`
(`arXiv:2512.06952v1`): `⟦□_s A⟧` is a sub-presheaf of `⟦A⟧` up to `synFixedBoxIsoSubfunctor`
(resp. `gFixedBoxIsoSubfunctor`), while `(Monotone)` admits distinct tags `box_0(tt)` vs
`box_1(tt)` on `□_1 Bool`, refuting monicity of `synBoxCounitNat` and `gBoxCounitNat`.

## Formalization Notes

None. (While the fixed-tag interpretation embeds monomorphically into `⟦A⟧`, including grade
monotonicity `(Monotone)` into `⟦□_s A⟧` allows distinct tags at a given type, so the counit
`synBoxCounitNat` / `gBoxCounitNat` is not monic.)
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

open CategoryTheory

universe u

section SyntacticBoxSubpresheaf

/-- Canonical `Subfunctor` of `synTypePresheaf δ A` selecting `(v, b)` with `b ≤ s`. -/
def synBoxSubfunctor {L : Type u} [ResourceLattice L] (δ : CostParams L) (s : L) (A : Ty L) :
    Subfunctor (synTypePresheaf δ A) where
  obj r := { x : (synTypePresheaf δ A).obj r | x.1.2 ≤ s }
  map {_ _} _ _ hx := hx

/-- Membership characterization for `synBoxSubfunctor`. -/
@[simp] theorem mem_synBoxSubfunctor_iff {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) (r : L) (x : (synTypePresheaf δ A).obj r) :
    x ∈ (synBoxSubfunctor δ s A).obj r ↔ x.1.2 ≤ s := Iff.rfl

/-- The subfunctor inclusion `(synBoxSubfunctor δ s A).ι` is a monomorphism. -/
theorem synBoxSubfunctor_ι_mono {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) : Mono (synBoxSubfunctor δ s A).ι := inferInstance

/-- Grade monotonicity of `synBoxSubfunctor` for `s₁ ≤ s₂`, inducing `Subfunctor.homOfLe`. -/
theorem synBoxSubfunctor_le_of_le {L : Type u} [ResourceLattice L] (δ : CostParams L)
    {s₁ s₂ : L} (A : Ty L) (hs : s₁ ≤ s₂) :
    synBoxSubfunctor δ s₁ A ≤ synBoxSubfunctor δ s₂ A := fun _ _ hx => hx.trans hs

/-- Fixed-tag syntactic box presheaf matching `{(box_s(v), b) | (v, b) ∈ ⟦A⟧(r), b ≤ s}`. -/
def synFixedBoxPresheaf {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) : L ⥤ Type u where
  obj r := { p : Term L × L //
    ∃ x : (synTypePresheaf δ A).obj r, p = (.box s x.1.1, x.1.2) ∧ x.1.2 ≤ s }
  map {_ _} f := ↾fun y =>
    ⟨y.1, by rcases y.2 with ⟨x, hxEq, hxs⟩; exact ⟨(synTypePresheaf δ A).map f x, hxEq, hxs⟩⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro y; apply Subtype.ext; rfl

/-- Transition maps of `synFixedBoxPresheaf` preserve the underlying `(value, bound)` pair. -/
@[simp] theorem synFixedBoxPresheaf_map_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) {r₁ r₂ : L} (f : r₁ ⟶ r₂) (y : (synFixedBoxPresheaf δ s A).obj r₁) :
    ((synFixedBoxPresheaf δ s A).map f y).1 = y.1 := rfl

/-- Natural isomorphism `synFixedBoxPresheaf δ s A ≅ (synBoxSubfunctor δ s A).toFunctor`. -/
def synFixedBoxIsoSubfunctor {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) : synFixedBoxPresheaf δ s A ≅ (synBoxSubfunctor δ s A).toFunctor :=
  NatIso.ofComponents (fun (r : L) =>
    { hom := ↾fun (y : (synFixedBoxPresheaf δ s A).obj r) =>
        ⟨⟨(match y.1.1 with | .box _ v => v | v => v, y.1.2), by
        rcases y with ⟨⟨vy, by₀⟩, ⟨⟨⟨v₀, b₀⟩, hxprop⟩, hxEq, _⟩⟩
        injection hxEq with hvy hby; dsimp only; rw [hvy, hby]; exact hxprop⟩,
        by rcases y with ⟨⟨vy, by₀⟩, ⟨⟨_, _⟩, hxEq, hxs⟩⟩
           injection hxEq with _ hby; change by₀ ≤ s; rw [hby]; exact hxs⟩
      inv := ↾fun (z : (synBoxSubfunctor δ s A).toFunctor.obj r) =>
        ⟨(.box s z.1.1.1, z.1.1.2), ⟨z.1, rfl, z.2⟩⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun (y : (synFixedBoxPresheaf δ s A).obj r) =>
        Subtype.ext <| by
        rcases y with ⟨⟨vy, by₀⟩, ⟨⟨⟨v₀, b₀⟩, _⟩, hxEq, _⟩⟩
        injection hxEq with hvy _; exact Prod.ext (by simp [hvy]; rfl) rfl
      inv_hom_id :=
        ConcreteCategory.hom_ext _ _ fun (_ : (synBoxSubfunctor δ s A).toFunctor.obj r) =>
        Subtype.ext (Subtype.ext rfl) })
    (fun {_ _} _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Subtype.ext rfl))

/-- Forward component of `synFixedBoxIsoSubfunctor` on `(.box s v, b)`. -/
theorem synFixedBoxIsoSubfunctor_hom_app_val {L : Type u} [ResourceLattice L]
    (δ : CostParams L) (s : L) (A : Ty L) (r : L) (v : Term L) (b : L)
    (hp : ∃ x : (synTypePresheaf δ A).obj r, (Term.box s v, b) = (.box s x.1.1, x.1.2) ∧
      x.1.2 ≤ s) :
    ((synFixedBoxIsoSubfunctor δ s A).hom.app r ⟨(Term.box s v, b), hp⟩).1.1 = (v, b) := rfl

/-- Inverse component of `synFixedBoxIsoSubfunctor` wraps `z` with `box_s`. -/
theorem synFixedBoxIsoSubfunctor_inv_app_val {L : Type u} [ResourceLattice L]
    (δ : CostParams L) (s : L) (A : Ty L) (r : L) (z : (synBoxSubfunctor δ s A).toFunctor.obj r) :
    ((synFixedBoxIsoSubfunctor δ s A).inv.app r z).1 = (.box s z.1.1.1, z.1.1.2) := rfl

/-- Monomorphic forgetful counit `synFixedBoxPresheaf δ s A ⟶ synTypePresheaf δ A`. -/
def synFixedBoxCounitNat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) : synFixedBoxPresheaf δ s A ⟶ synTypePresheaf δ A :=
  (synFixedBoxIsoSubfunctor δ s A).hom ≫ (synBoxSubfunctor δ s A).ι

/-- Componentwise action of `synFixedBoxCounitNat` on `(.box s v, b)` yields `(v, b)`. -/
@[simp] theorem synFixedBoxCounitNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) (r : L) (v : Term L) (b : L)
    (hp : ∃ x : (synTypePresheaf δ A).obj r, (Term.box s v, b) = (.box s x.1.1, x.1.2) ∧
      x.1.2 ≤ s) :
    ((synFixedBoxCounitNat δ s A).app r ⟨(Term.box s v, b), hp⟩).1 = (v, b) := rfl

/-- The forgetful counit `synFixedBoxCounitNat δ s A` is a monomorphism. -/
theorem synFixedBoxCounitNat_mono {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) : Mono (synFixedBoxCounitNat δ s A) :=
  mono_comp (synFixedBoxIsoSubfunctor δ s A).hom (synBoxSubfunctor δ s A).ι

/-- Monomorphic inclusion `synFixedBoxPresheaf δ s A ⟶ synTypePresheaf δ (.box s A)`. -/
def synFixedBoxToSynTypeNat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) : synFixedBoxPresheaf δ s A ⟶ synTypePresheaf δ (.box s A) where
  app (r : L) := ↾fun (y : (synFixedBoxPresheaf δ s A).obj r) => ⟨y.1,
    by rcases y.2 with ⟨x, hxEq, _⟩; rw [hxEq]; exact .box s x.2.1,
    by rcases y.2 with ⟨x, hxEq, _⟩; rw [hxEq]; exact x.2.2.1,
    by rcases y.2 with ⟨x, hxEq, hxs⟩; rw [hxEq]; exact .box x.2.2.2 hxs⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- Componentwise action of `synFixedBoxToSynTypeNat` preserves the underlying pair. -/
@[simp] theorem synFixedBoxToSynTypeNat_app_apply {L : Type u} [ResourceLattice L]
    (δ : CostParams L) (s : L) (A : Ty L) (r : L) (y : (synFixedBoxPresheaf δ s A).obj r) :
    ((synFixedBoxToSynTypeNat δ s A).app r y).1 = y.1 := rfl

/-- The inclusion `synFixedBoxToSynTypeNat δ s A` is a monomorphism. -/
theorem synFixedBoxToSynTypeNat_mono {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) : Mono (synFixedBoxToSynTypeNat δ s A) where
  right_cancellation {G} g h eq := NatTrans.ext <| funext fun r =>
    ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| by
      have hc := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app eq r) z)
      exact hc

/-- Natural counit `synBoxCounitNat δ s A : synTypePresheaf δ (.box s A) ⟶ synTypePresheaf δ A`
extracting `(v', b)` from `(box_{s'}(v'), b)`. -/
def synBoxCounitNat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) : synTypePresheaf δ (.box s A) ⟶ synTypePresheaf δ A where
  app (r : L) := ↾fun (x : (synTypePresheaf δ (.box s A)).obj r) =>
    ⟨(match x.1.1 with | .box _ v' => v' | v => v, x.1.2),
    (by rcases x with ⟨⟨v, b⟩, hv, _, ht⟩; cases hv with
      | tt => cases (hasType_tt_inv ht).1 | ff => cases (hasType_ff_inv ht).1
      | natLit => cases (hasType_natLit_inv ht).1 | box _ hv' => exact hv'
      | lam => obtain ⟨_, hEq, _⟩ := hasType_lam_inv ht; cases hEq
      | pair => obtain ⟨_, _, _, _, hEq, _⟩ := hasType_pair_inv ht; cases hEq),
    x.2.2.1,
    (by rcases x with ⟨⟨v, b⟩, hv, _, ht⟩; cases hv with
      | tt => cases (hasType_tt_inv ht).1 | ff => cases (hasType_ff_inv ht).1
      | natLit => cases (hasType_natLit_inv ht).1
      | lam => obtain ⟨_, hEq, _⟩ := hasType_lam_inv ht; cases hEq
      | pair => obtain ⟨_, _, _, _, hEq, _⟩ := hasType_pair_inv ht; cases hEq
      | box _ _ => obtain ⟨_, _, hEq, _, _, ht'⟩ := hasType_box_inv ht; cases hEq; exact ht')⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- Componentwise action of `synBoxCounitNat` on `(.box s' v', b)` yields `(v', b)`. -/
@[simp] theorem synBoxCounitNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) (r s' : L) (v' : Term L) (b : L)
    (hp : IsValue (Term.box s' v') ∧ b ≤ r ∧ HasType δ [] r b (.box s' v') (.box s A)) :
    ((synBoxCounitNat δ s A).app r ⟨(Term.box s' v', b), hp⟩).1 = (v', b) := rfl

/-- Componentwise action of `synBoxCounitNat` for any `x` with `x.1 = (.box s' v', b)`. -/
theorem synBoxCounitNat_app_eq {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) (r : L) (x : (synTypePresheaf δ (.box s A)).obj r)
    {s' : L} {v' : Term L} {b : L} (hx : x.1 = (.box s' v', b)) :
    ((synBoxCounitNat δ s A).app r x).1 = (v', b) := by
  rcases x with ⟨⟨v, b₀⟩, _, _, _⟩; cases hx; rfl

/-- `synFixedBoxToSynTypeNat` commutes with `synBoxCounitNat` to give `synFixedBoxCounitNat`. -/
theorem synFixedBoxToSynTypeNat_comp_counit {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : Ty L) :
    synFixedBoxToSynTypeNat δ s A ≫ synBoxCounitNat δ s A = synFixedBoxCounitNat δ s A :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl)

/-- Counterexample showing `synBoxCounitNat timeCostParams 1 .bool` is not a monomorphism:
`(.box 0 .tt, 0)` and `(.box 1 .tt, 0)` are distinct at stage `1` and both map to `(.tt, 0)`. -/
theorem counterexample_synBoxCounitNat_not_mono :
    ¬ Mono (synBoxCounitNat timeCostParams 1 .bool) := by
  intro hMono
  have mkMem : ∀ r s : ℕ, s ≤ 1 → IsValue (.box s .tt : Term ℕ) ∧ (0 : ℕ) ≤ r ∧
      HasType timeCostParams [] r 0 (.box s .tt) (.box 1 .bool) := fun r s hs =>
    ⟨.box s .tt, Nat.zero_le r, .monotone (.box (by simpa [nat_bot_eq_zero] using
      (HasType.tt (δ := timeCostParams) (Γ := []) (r := r))) (Nat.zero_le s)) hs⟩
  let g₀ : (Functor.const ℕ).obj Unit ⟶ synTypePresheaf timeCostParams (.box 1 .bool) :=
    { app := fun r => ↾fun _ => ⟨(.box 0 .tt, 0), mkMem r 0 (Nat.zero_le 1)⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl }
  let g₁ : (Functor.const ℕ).obj Unit ⟶ synTypePresheaf timeCostParams (.box 1 .bool) :=
    { app := fun r => ↾fun _ => ⟨(.box 1 .tt, 0), mkMem r 1 le_rfl⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl }
  have hcomp : g₀ ≫ synBoxCounitNat timeCostParams 1 .bool =
      g₁ ≫ synBoxCounitNat timeCostParams 1 .bool :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl)
  cases congrArg (fun x : (synTypePresheaf timeCostParams (.box 1 .bool)).obj 1 => x.1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hMono.right_cancellation g₀ g₁ hcomp) 1) ())

end SyntacticBoxSubpresheaf

section GradedBoxSubpresheaf

/-- Canonical `Subfunctor` of `gSemPresheaf δ A` selecting `(v, b)` with `b ≤ s`. -/
def gBoxSubfunctor {L : Type u} [ResourceLattice L] (δ : CostParams L) (s : L) (A : GTy L) :
    Subfunctor (gSemPresheaf δ A) where
  obj r := { x : (gSemPresheaf δ A).obj r | x.1.2 ≤ s }
  map {_ _} _ _ hx := hx

/-- Membership characterization for `gBoxSubfunctor`. -/
@[simp] theorem mem_gBoxSubfunctor_iff {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) (r : L) (x : (gSemPresheaf δ A).obj r) :
    x ∈ (gBoxSubfunctor δ s A).obj r ↔ x.1.2 ≤ s := Iff.rfl

/-- The subfunctor inclusion `(gBoxSubfunctor δ s A).ι` is a monomorphism. -/
theorem gBoxSubfunctor_ι_mono {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) : Mono (gBoxSubfunctor δ s A).ι := inferInstance

/-- Grade monotonicity of `gBoxSubfunctor` for `s₁ ≤ s₂`, inducing `Subfunctor.homOfLe`. -/
theorem gBoxSubfunctor_le_of_le {L : Type u} [ResourceLattice L] (δ : CostParams L)
    {s₁ s₂ : L} (A : GTy L) (hs : s₁ ≤ s₂) :
    gBoxSubfunctor δ s₁ A ≤ gBoxSubfunctor δ s₂ A := fun _ _ hx => hx.trans hs

/-- Every element of `gBoxSubfunctor δ s A` has extracted natural cost `gCostNat` at most `s`. -/
theorem gBoxSubfunctor_cost_le {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) (r : L) (y : (gBoxSubfunctor δ s A).toFunctor.obj r) :
    ((gCostNat δ A).app r ((gBoxSubfunctor δ s A).ι.app r y)).1 ≤ s := y.2

/-- Fixed-tag graded box presheaf matching `{(box_s(v), b) | (v, b) ∈ ⟦A⟧(r), b ≤ s}`. -/
def gFixedBoxPresheaf {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) : L ⥤ Type u where
  obj r := { p : GTerm L × L //
    ∃ x : (gSemPresheaf δ A).obj r, p = (.box s x.1.1, x.1.2) ∧ x.1.2 ≤ s }
  map {_ _} f := ↾fun y =>
    ⟨y.1, by rcases y.2 with ⟨x, hxEq, hxs⟩; exact ⟨(gSemPresheaf δ A).map f x, hxEq, hxs⟩⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- Transition maps of `gFixedBoxPresheaf` preserve the underlying `(value, bound)` pair. -/
@[simp] theorem gFixedBoxPresheaf_map_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) {r₁ r₂ : L} (f : r₁ ⟶ r₂) (y : (gFixedBoxPresheaf δ s A).obj r₁) :
    ((gFixedBoxPresheaf δ s A).map f y).1 = y.1 := rfl

/-- Natural isomorphism `gFixedBoxPresheaf δ s A ≅ (gBoxSubfunctor δ s A).toFunctor`. -/
def gFixedBoxIsoSubfunctor {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) : gFixedBoxPresheaf δ s A ≅ (gBoxSubfunctor δ s A).toFunctor :=
  NatIso.ofComponents (fun (r : L) =>
    { hom := ↾fun (y : (gFixedBoxPresheaf δ s A).obj r) =>
        ⟨⟨(match y.1.1 with | .box _ v => v | v => v, y.1.2), by
        rcases y with ⟨⟨vy, by₀⟩, ⟨⟨⟨v₀, b₀⟩, hxprop⟩, hxEq, _⟩⟩
        injection hxEq with hvy hby; dsimp only; rw [hvy, hby]; exact hxprop⟩,
        by rcases y with ⟨⟨vy, by₀⟩, ⟨⟨_, _⟩, hxEq, hxs⟩⟩
           injection hxEq with _ hby; change by₀ ≤ s; rw [hby]; exact hxs⟩
      inv := ↾fun (z : (gBoxSubfunctor δ s A).toFunctor.obj r) =>
        ⟨(.box s z.1.1.1, z.1.1.2), ⟨z.1, rfl, z.2⟩⟩
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun (y : (gFixedBoxPresheaf δ s A).obj r) =>
        Subtype.ext <| by
        rcases y with ⟨⟨vy, by₀⟩, ⟨⟨⟨v₀, b₀⟩, _⟩, hxEq, _⟩⟩
        injection hxEq with hvy _; exact Prod.ext (by simp [hvy]; rfl) rfl
      inv_hom_id :=
        ConcreteCategory.hom_ext _ _ fun (_ : (gBoxSubfunctor δ s A).toFunctor.obj r) =>
        Subtype.ext (Subtype.ext rfl) })
    (fun {_ _} _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Subtype.ext rfl))

/-- Forward component of `gFixedBoxIsoSubfunctor` on `(.box s v, b)`. -/
theorem gFixedBoxIsoSubfunctor_hom_app_val {L : Type u} [ResourceLattice L]
    (δ : CostParams L) (s : L) (A : GTy L) (r : L) (v : GTerm L) (b : L)
    (hp : ∃ x : (gSemPresheaf δ A).obj r, (GTerm.box s v, b) = (.box s x.1.1, x.1.2) ∧
      x.1.2 ≤ s) :
    ((gFixedBoxIsoSubfunctor δ s A).hom.app r ⟨(GTerm.box s v, b), hp⟩).1.1 = (v, b) := rfl

/-- Inverse component of `gFixedBoxIsoSubfunctor` wraps `z` with `box_s`. -/
theorem gFixedBoxIsoSubfunctor_inv_app_val {L : Type u} [ResourceLattice L]
    (δ : CostParams L) (s : L) (A : GTy L) (r : L) (z : (gBoxSubfunctor δ s A).toFunctor.obj r) :
    ((gFixedBoxIsoSubfunctor δ s A).inv.app r z).1 = (.box s z.1.1.1, z.1.1.2) := rfl

/-- Monomorphic forgetful counit `gFixedBoxPresheaf δ s A ⟶ gSemPresheaf δ A`. -/
def gFixedBoxCounitNat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) : gFixedBoxPresheaf δ s A ⟶ gSemPresheaf δ A :=
  (gFixedBoxIsoSubfunctor δ s A).hom ≫ (gBoxSubfunctor δ s A).ι

/-- Componentwise action of `gFixedBoxCounitNat` on `(.box s v, b)` yields `(v, b)`. -/
@[simp] theorem gFixedBoxCounitNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) (r : L) (v : GTerm L) (b : L)
    (hp : ∃ x : (gSemPresheaf δ A).obj r, (GTerm.box s v, b) = (.box s x.1.1, x.1.2) ∧
      x.1.2 ≤ s) :
    ((gFixedBoxCounitNat δ s A).app r ⟨(GTerm.box s v, b), hp⟩).1 = (v, b) := rfl

/-- The forgetful counit `gFixedBoxCounitNat δ s A` is a monomorphism. -/
theorem gFixedBoxCounitNat_mono {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) : Mono (gFixedBoxCounitNat δ s A) :=
  mono_comp (gFixedBoxIsoSubfunctor δ s A).hom (gBoxSubfunctor δ s A).ι

/-- Monomorphic inclusion `gFixedBoxPresheaf δ s A ⟶ gSemPresheaf δ (.box s A)`. -/
def gFixedBoxToGSemNat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) : gFixedBoxPresheaf δ s A ⟶ gSemPresheaf δ (.box s A) where
  app _ := ↾fun y => ⟨y.1,
    by rcases y.2 with ⟨x, hxEq, _⟩; rw [hxEq]; exact .box s x.2.1,
    by rcases y.2 with ⟨x, hxEq, _⟩; rw [hxEq]; exact x.2.2.1,
    by rcases y.2 with ⟨x, hxEq, _⟩; rw [hxEq]
       exact (gSemVal_box δ s A _ _).mpr ⟨s, x.1.1, le_rfl, rfl, x.2.2.2⟩⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

/-- Componentwise action of `gFixedBoxToGSemNat` preserves the underlying pair. -/
@[simp] theorem gFixedBoxToGSemNat_app_apply {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) (r : L) (y : (gFixedBoxPresheaf δ s A).obj r) :
    ((gFixedBoxToGSemNat δ s A).app r y).1 = y.1 := rfl

/-- The inclusion `gFixedBoxToGSemNat δ s A` is a monomorphism. -/
theorem gFixedBoxToGSemNat_mono {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) : Mono (gFixedBoxToGSemNat δ s A) where
  right_cancellation _ _ eq := NatTrans.ext <| funext fun r =>
    ConcreteCategory.hom_ext _ _ fun z => Subtype.ext <| by
      have hc := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app eq r) z)
      exact hc

/-- `gFixedBoxToGSemNat` commutes with `gBoxCounitNat` to recover `gFixedBoxCounitNat`. -/
theorem gFixedBoxToGSemNat_comp_counit {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) :
    gFixedBoxToGSemNat δ s A ≫ gBoxCounitNat δ s A = gFixedBoxCounitNat δ s A :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl)

/-- Counterexample showing `gBoxCounitNat timeCostParams 1 .bool` is not a monomorphism:
`(.box 0 .tt, 0)` and `(.box 1 .tt, 0)` are distinct at stage `1` and both map to `(.tt, 0)`. -/
theorem counterexample_gBoxCounitNat_not_mono :
    ¬ Mono (gBoxCounitNat timeCostParams 1 .bool) := by
  intro hMono
  have mkMem : ∀ r s : ℕ, s ≤ 1 → GIsValue (.box s .tt : GTerm ℕ) ∧ (0 : ℕ) ≤ r ∧
      GSemVal timeCostParams (.box 1 .bool) r (.box s .tt) := fun r s hs =>
    ⟨.box s .tt, Nat.zero_le r, (gSemVal_box timeCostParams 1 .bool r (.box s .tt)).mpr
      ⟨s, .tt, hs, rfl, (gSemVal_bool timeCostParams r .tt).mpr ⟨.tt, Or.inl rfl⟩⟩⟩
  let g₀ : (Functor.const ℕ).obj Unit ⟶ gSemPresheaf timeCostParams (.box 1 .bool) :=
    { app := fun r => ↾fun _ => ⟨(.box 0 .tt, 0), mkMem r 0 (Nat.zero_le 1)⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl }
  let g₁ : (Functor.const ℕ).obj Unit ⟶ gSemPresheaf timeCostParams (.box 1 .bool) :=
    { app := fun r => ↾fun _ => ⟨(.box 1 .tt, 0), mkMem r 1 le_rfl⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl }
  have hcomp : g₀ ≫ gBoxCounitNat timeCostParams 1 .bool =
      g₁ ≫ gBoxCounitNat timeCostParams 1 .bool :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl)
  cases congrArg (fun x : (gSemPresheaf timeCostParams (.box 1 .bool)).obj 1 => x.1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hMono.right_cancellation g₀ g₁ hcomp) 1) ())

end GradedBoxSubpresheaf

end Papers.arxiv_2512_06952
