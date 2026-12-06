module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "Existence Theorem for Cumulative Universe Towers and Its Applications",
   arXiv:2506.21653 (GF1__1_.tex), https://arxiv.org/abs/2506.21653v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2506_21653.Defs
public import Papers.arxiv_2506_21653.ZFCFiniteFormers

/-!
# Inductive-Recursive Code Syntax, Decoding, Rank, and Stage Adequacy

This module develops the syntactic code API, well-founded decoding equations, bundled `IRCode`
constructors and induction principle, syntactic ordinal rank `irRawRank` and `IRCode.rank`
(including the Pre-fact bound `IRCode.rank_le_zfset_rank` against von Neumann set rank), and
transfinite stage generation `irStage` / `irUniverse` with rank adequacy (`lem:rank-adequacy`) for
`arXiv:2506.21653`.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet

/-! ### 1. Raw syntactic code unfolding, injectivity, disjointness, and `irEl` decoding -/

section RawSyntax

/-- Unfolding equation for `irStarCode`. -/
theorem irStarCode_def : irStarCode.{u} = ZFSet.pair ((0 : Ordinal.{u}).toZFSet) ∅ := by rfl
/-- Unfolding equation for `irNatCode`. -/
theorem irNatCode_def : irNatCode.{u} = ZFSet.pair ((1 : Ordinal.{u}).toZFSet) ∅ := by rfl
/-- Unfolding equation for `irZeroCode`. -/
theorem irZeroCode_def : irZeroCode.{u} = ZFSet.pair ((2 : Ordinal.{u}).toZFSet) ∅ := by rfl
/-- Unfolding equation for `irPiCode`. -/
theorem irPiCode_def (u g : ZFSet.{u}) :
    irPiCode u g = ZFSet.pair ((3 : Ordinal.{u}).toZFSet) (ZFSet.pair u g) := by rfl
/-- Unfolding equation for `irSigmaCode`. -/
theorem irSigmaCode_def (u g : ZFSet.{u}) :
    irSigmaCode u g = ZFSet.pair ((4 : Ordinal.{u}).toZFSet) (ZFSet.pair u g) := by rfl
/-- Unfolding equation for `irIdCode`. -/
theorem irIdCode_def (u s t : ZFSet.{u}) :
    irIdCode u s t = ZFSet.pair ((5 : Ordinal.{u}).toZFSet) (ZFSet.pair u (ZFSet.pair s t)) := by
  rfl
/-- Unfolding equation for `irQuotCode`. -/
theorem irQuotCode_def (u rc : ZFSet.{u}) :
    irQuotCode u rc = ZFSet.pair ((6 : Ordinal.{u}).toZFSet) (ZFSet.pair u rc) := by rfl

private lemma pair_tag_ne {a b : Ordinal.{u}} {x y : ZFSet.{u}} (h : a ≠ b) :
    ZFSet.pair a.toZFSet x ≠ ZFSet.pair b.toZFSet y := fun hp ↦
  Ordinal.toZFSet_injective.ne h (pair_inj.1 hp).1

/-- Injectivity of `irPiCode` in both arguments. -/
@[simp] theorem irPiCode_inj {u₁ g₁ u₂ g₂ : ZFSet.{u}} :
    irPiCode u₁ g₁ = irPiCode u₂ g₂ ↔ u₁ = u₂ ∧ g₁ = g₂ := by
  simp only [irPiCode_def, pair_inj, true_and]
/-- Injectivity of `irSigmaCode` in both arguments. -/
@[simp] theorem irSigmaCode_inj {u₁ g₁ u₂ g₂ : ZFSet.{u}} :
    irSigmaCode u₁ g₁ = irSigmaCode u₂ g₂ ↔ u₁ = u₂ ∧ g₁ = g₂ := by
  simp only [irSigmaCode_def, pair_inj, true_and]
/-- Injectivity of `irIdCode` in all three arguments. -/
@[simp] theorem irIdCode_inj {u₁ s₁ t₁ u₂ s₂ t₂ : ZFSet.{u}} :
    irIdCode u₁ s₁ t₁ = irIdCode u₂ s₂ t₂ ↔ u₁ = u₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  simp only [irIdCode_def, pair_inj, true_and]
/-- Injectivity of `irQuotCode` in both arguments. -/
@[simp] theorem irQuotCode_inj {u₁ rc₁ u₂ rc₂ : ZFSet.{u}} :
    irQuotCode u₁ rc₁ = irQuotCode u₂ rc₂ ↔ u₁ = u₂ ∧ rc₁ = rc₂ := by
  simp only [irQuotCode_def, pair_inj, true_and]

/-- Pairwise disjointness of `irStarCode` and `irNatCode`. -/
theorem irStarCode_ne_irNatCode : irStarCode.{u} ≠ irNatCode.{u} :=
  pair_tag_ne (by exact_mod_cast (by decide : 0 ≠ 1))
/-- Pairwise disjointness of `irStarCode` and `irZeroCode`. -/
theorem irStarCode_ne_irZeroCode : irStarCode.{u} ≠ irZeroCode.{u} :=
  pair_tag_ne (by exact_mod_cast (by decide : 0 ≠ 2))
/-- Pairwise disjointness of `irStarCode` and `irPiCode`. -/
theorem irStarCode_ne_irPiCode (u g : ZFSet.{u}) : irStarCode.{u} ≠ irPiCode u g :=
  pair_tag_ne (by exact_mod_cast (by decide : 0 ≠ 3))
/-- Pairwise disjointness of `irStarCode` and `irSigmaCode`. -/
theorem irStarCode_ne_irSigmaCode (u g : ZFSet.{u}) : irStarCode.{u} ≠ irSigmaCode u g :=
  pair_tag_ne (by exact_mod_cast (by decide : 0 ≠ 4))
/-- Pairwise disjointness of `irStarCode` and `irIdCode`. -/
theorem irStarCode_ne_irIdCode (u s t : ZFSet.{u}) : irStarCode.{u} ≠ irIdCode u s t :=
  pair_tag_ne (by exact_mod_cast (by decide : 0 ≠ 5))
/-- Pairwise disjointness of `irStarCode` and `irQuotCode`. -/
theorem irStarCode_ne_irQuotCode (u rc : ZFSet.{u}) : irStarCode.{u} ≠ irQuotCode u rc :=
  pair_tag_ne (by exact_mod_cast (by decide : 0 ≠ 6))
/-- Pairwise disjointness of `irNatCode` and `irZeroCode`. -/
theorem irNatCode_ne_irZeroCode : irNatCode.{u} ≠ irZeroCode.{u} :=
  pair_tag_ne (by exact_mod_cast (by decide : 1 ≠ 2))
/-- Pairwise disjointness of `irNatCode` and `irPiCode`. -/
theorem irNatCode_ne_irPiCode (u g : ZFSet.{u}) : irNatCode.{u} ≠ irPiCode u g :=
  pair_tag_ne (by exact_mod_cast (by decide : 1 ≠ 3))
/-- Pairwise disjointness of `irNatCode` and `irSigmaCode`. -/
theorem irNatCode_ne_irSigmaCode (u g : ZFSet.{u}) : irNatCode.{u} ≠ irSigmaCode u g :=
  pair_tag_ne (by exact_mod_cast (by decide : 1 ≠ 4))
/-- Pairwise disjointness of `irNatCode` and `irIdCode`. -/
theorem irNatCode_ne_irIdCode (u s t : ZFSet.{u}) : irNatCode.{u} ≠ irIdCode u s t :=
  pair_tag_ne (by exact_mod_cast (by decide : 1 ≠ 5))
/-- Pairwise disjointness of `irNatCode` and `irQuotCode`. -/
theorem irNatCode_ne_irQuotCode (u rc : ZFSet.{u}) : irNatCode.{u} ≠ irQuotCode u rc :=
  pair_tag_ne (by exact_mod_cast (by decide : 1 ≠ 6))
/-- Pairwise disjointness of `irZeroCode` and `irPiCode`. -/
theorem irZeroCode_ne_irPiCode (u g : ZFSet.{u}) : irZeroCode.{u} ≠ irPiCode u g :=
  pair_tag_ne (by exact_mod_cast (by decide : 2 ≠ 3))
/-- Pairwise disjointness of `irZeroCode` and `irSigmaCode`. -/
theorem irZeroCode_ne_irSigmaCode (u g : ZFSet.{u}) : irZeroCode.{u} ≠ irSigmaCode u g :=
  pair_tag_ne (by exact_mod_cast (by decide : 2 ≠ 4))
/-- Pairwise disjointness of `irZeroCode` and `irIdCode`. -/
theorem irZeroCode_ne_irIdCode (u s t : ZFSet.{u}) : irZeroCode.{u} ≠ irIdCode u s t :=
  pair_tag_ne (by exact_mod_cast (by decide : 2 ≠ 5))
/-- Pairwise disjointness of `irZeroCode` and `irQuotCode`. -/
theorem irZeroCode_ne_irQuotCode (u rc : ZFSet.{u}) : irZeroCode.{u} ≠ irQuotCode u rc :=
  pair_tag_ne (by exact_mod_cast (by decide : 2 ≠ 6))
/-- Pairwise disjointness of `irPiCode` and `irSigmaCode`. -/
theorem irPiCode_ne_irSigmaCode (u₁ g₁ u₂ g₂ : ZFSet.{u}) : irPiCode u₁ g₁ ≠ irSigmaCode u₂ g₂ :=
  pair_tag_ne (by exact_mod_cast (by decide : 3 ≠ 4))
/-- Pairwise disjointness of `irPiCode` and `irIdCode`. -/
theorem irPiCode_ne_irIdCode (u₁ g₁ u₂ s₂ t₂ : ZFSet.{u}) : irPiCode u₁ g₁ ≠ irIdCode u₂ s₂ t₂ :=
  pair_tag_ne (by exact_mod_cast (by decide : 3 ≠ 5))
/-- Pairwise disjointness of `irPiCode` and `irQuotCode`. -/
theorem irPiCode_ne_irQuotCode (u₁ g₁ u₂ rc₂ : ZFSet.{u}) : irPiCode u₁ g₁ ≠ irQuotCode u₂ rc₂ :=
  pair_tag_ne (by exact_mod_cast (by decide : 3 ≠ 6))
/-- Pairwise disjointness of `irSigmaCode` and `irIdCode`. -/
theorem irSigmaCode_ne_irIdCode (u₁ g₁ u₂ s₂ t₂ : ZFSet.{u}) :
    irSigmaCode u₁ g₁ ≠ irIdCode u₂ s₂ t₂ :=
  pair_tag_ne (by exact_mod_cast (by decide : 4 ≠ 5))
/-- Pairwise disjointness of `irSigmaCode` and `irQuotCode`. -/
theorem irSigmaCode_ne_irQuotCode (u₁ g₁ u₂ rc₂ : ZFSet.{u}) :
    irSigmaCode u₁ g₁ ≠ irQuotCode u₂ rc₂ :=
  pair_tag_ne (by exact_mod_cast (by decide : 4 ≠ 6))
/-- Pairwise disjointness of `irIdCode` and `irQuotCode`. -/
theorem irIdCode_ne_irQuotCode (u₁ s₁ t₁ u₂ rc₂ : ZFSet.{u}) :
    irIdCode u₁ s₁ t₁ ≠ irQuotCode u₂ rc₂ :=
  pair_tag_ne (by exact_mod_cast (by decide : 5 ≠ 6))

private lemma ite_pos' {α : Sort*} {P : Prop} {inst : Decidable P} (h : P) (a b : α) :
    @ite α P inst a b = a := by cases inst with | isTrue _ => rfl | isFalse h' => exact (h' h).elim
private lemma ite_neg' {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬P) (a b : α) :
    @ite α P inst a b = b := by cases inst with | isTrue h' => exact (h h').elim | isFalse _ => rfl
private lemma dite_pos' {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    (a : P → α) (b : ¬P → α) : @dite α P inst a b = a h := by
  cases inst with | isTrue _ => rfl | isFalse h' => exact (h' h).elim
private lemma dite_neg' {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬P)
    (a : P → α) (b : ¬P → α) : @dite α P inst a b = b h := by
  cases inst with | isTrue h' => exact (h h').elim | isFalse _ => rfl

/-- Well-founded fixed-point unfolding equation for `irEl`. -/
theorem irEl_eq_step (c : ZFSet.{u}) : irEl c = irElStep c fun y _ ↦ irEl y :=
  WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt) irElStep c
/-- Decoding of `irStarCode` is `zfStar`. -/
@[simp] theorem irEl_irStarCode : irEl.{u} irStarCode.{u} = zfStar.{u} := by
  rw [irEl_eq_step, irElStep_def]; exact ite_pos' rfl _ _
/-- Decoding of `irNatCode` is `zfNat`. -/
@[simp] theorem irEl_irNatCode : irEl.{u} irNatCode.{u} = zfNat.{u} := by
  rw [irEl_eq_step, irElStep_def, ite_neg' irStarCode_ne_irNatCode.symm]; exact ite_pos' rfl _ _
/-- Decoding of `irZeroCode` is `zfEmpty`. -/
@[simp] theorem irEl_irZeroCode : irEl.{u} irZeroCode.{u} = zfEmpty.{u} := by
  rw [irEl_eq_step, irElStep_def, ite_neg' irStarCode_ne_irZeroCode.symm,
    ite_neg' irNatCode_ne_irZeroCode.symm]; exact ite_pos' rfl _ _
/-- Decoding of `irPiCode u g` is `zfPi (irEl u) (fun x ↦ irEl (zfApply g x.1))`. -/
@[simp] theorem irEl_irPiCode (u g : ZFSet.{u}) :
    irEl (irPiCode u g) = zfPi (irEl u) fun x ↦ irEl (zfApply g x.1) := by
  have hpi : ∃ u' g', irPiCode u g = irPiCode u' g' := ⟨u, g, rfl⟩
  rw [irEl_eq_step, irElStep_def, ite_neg' (irStarCode_ne_irPiCode u g).symm,
    ite_neg' (irNatCode_ne_irPiCode u g).symm, ite_neg' (irZeroCode_ne_irPiCode u g).symm,
    dite_pos' hpi]
  obtain ⟨hu, hg⟩ := irPiCode_inj.1 hpi.choose_spec.choose_spec; rw [← hg, ← hu]
/-- Decoding of `irSigmaCode u g` is `zfSigma (irEl u) (fun x ↦ irEl (zfApply g x.1))`. -/
@[simp] theorem irEl_irSigmaCode (u g : ZFSet.{u}) :
    irEl (irSigmaCode u g) = zfSigma (irEl u) fun x ↦ irEl (zfApply g x.1) := by
  have hsig : ∃ u' g', irSigmaCode u g = irSigmaCode u' g' := ⟨u, g, rfl⟩
  rw [irEl_eq_step, irElStep_def, ite_neg' (irStarCode_ne_irSigmaCode u g).symm,
    ite_neg' (irNatCode_ne_irSigmaCode u g).symm, ite_neg' (irZeroCode_ne_irSigmaCode u g).symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irPiCode_ne_irSigmaCode _ _ u g h.symm, dite_pos' hsig]
  obtain ⟨hu, hg⟩ := irSigmaCode_inj.1 hsig.choose_spec.choose_spec; rw [← hg, ← hu]
/-- Decoding of `irIdCode u s t` is `zfId (irEl u) s t`. -/
@[simp] theorem irEl_irIdCode (u s t : ZFSet.{u}) :
    irEl (irIdCode u s t) = zfId (irEl u) s t := by
  have hid : ∃ u' s' t', irIdCode u s t = irIdCode u' s' t' := ⟨u, s, t, rfl⟩
  rw [irEl_eq_step, irElStep_def, ite_neg' (irStarCode_ne_irIdCode u s t).symm,
    ite_neg' (irNatCode_ne_irIdCode u s t).symm, ite_neg' (irZeroCode_ne_irIdCode u s t).symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irPiCode_ne_irIdCode _ _ u s t h.symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irSigmaCode_ne_irIdCode _ _ u s t h.symm, dite_pos' hid]
  obtain ⟨hu, hs, ht⟩ := irIdCode_inj.1 hid.choose_spec.choose_spec.choose_spec
  rw [← ht, ← hs, ← hu]
/-- Decoding of `irQuotCode u rc` is
`zfQuot (irEl u) (fun x y ↦ (irEl (zfApply rc (ZFSet.pair x.1 y.1))).Nonempty)`. -/
@[simp] theorem irEl_irQuotCode (u rc : ZFSet.{u}) :
    irEl (irQuotCode u rc) =
      zfQuot (irEl u) fun x y ↦ (irEl (zfApply rc (ZFSet.pair x.1 y.1))).Nonempty := by
  have hquot : ∃ u' rc', irQuotCode u rc = irQuotCode u' rc' := ⟨u, rc, rfl⟩
  rw [irEl_eq_step, irElStep_def, ite_neg' (irStarCode_ne_irQuotCode u rc).symm,
    ite_neg' (irNatCode_ne_irQuotCode u rc).symm, ite_neg' (irZeroCode_ne_irQuotCode u rc).symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irPiCode_ne_irQuotCode _ _ u rc h.symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irSigmaCode_ne_irQuotCode _ _ u rc h.symm,
    dite_neg' fun ⟨_, _, _, h⟩ ↦ irIdCode_ne_irQuotCode _ _ _ u rc h.symm, dite_pos' hquot]
  obtain ⟨hu, hrc⟩ := irQuotCode_inj.1 hquot.choose_spec.choose_spec; rw [← hrc, ← hu]
/-- Decoding equation for `irPiCode u (zfGraph B)`. -/
theorem irEl_irPiCode_zfGraph (u : ZFSet.{u}) (B : irEl u → ZFSet.{u}) :
    irEl (irPiCode u (zfGraph B)) = zfPi (irEl u) fun x ↦ irEl (B x) := by
  rw [irEl_irPiCode]; simp_rw [zfApply_zfGraph]
/-- Decoding equation for `irSigmaCode u (zfGraph B)`. -/
theorem irEl_irSigmaCode_zfGraph (u : ZFSet.{u}) (B : irEl u → ZFSet.{u}) :
    irEl (irSigmaCode u (zfGraph B)) = zfSigma (irEl u) fun x ↦ irEl (B x) := by
  rw [irEl_irSigmaCode]; simp_rw [zfApply_zfGraph]
/-- Decoding equation for `irQuotCode u (zfGraphPair R)`. -/
theorem irEl_irQuotCode_zfGraphPair (u : ZFSet.{u}) (R : irEl u × irEl u → ZFSet.{u}) :
    irEl (irQuotCode u (zfGraphPair R)) =
      zfQuot (irEl u) fun x y ↦ (irEl (R (x, y))).Nonempty := by
  rw [irEl_irQuotCode]; simp_rw [zfApply_zfGraphPair]

end RawSyntax

/-! ### 2. Bundled `IRCode` constructors, induction principle, and decoding equations -/

section IRCodeAPI

namespace IRCode

/-- Extensionality for `IRCode`: two codes with equal underlying `ZFSet` values are equal. -/
@[ext] theorem ext {hasId hasZeroQuot : Bool} {c₁ c₂ : IRCode.{u} hasId hasZeroQuot}
    (h : c₁.1 = c₂.1) : c₁ = c₂ := Subtype.ext h
/-- Unfolding equation for `IRCode.el`. -/
theorem el_def {hasId hasZeroQuot : Bool} (c : IRCode.{u} hasId hasZeroQuot) :
    c.el = irEl c.1 := by rfl
/-- Smart constructor for the unit/star code. -/
@[expose] noncomputable def star {hasId hasZeroQuot : Bool} : IRCode.{u} hasId hasZeroQuot :=
  ⟨irStarCode, IsIRCode.star⟩
/-- Smart constructor for the natural-number code. -/
@[expose] noncomputable def nat {hasId hasZeroQuot : Bool} : IRCode.{u} hasId hasZeroQuot :=
  ⟨irNatCode, IsIRCode.nat⟩
/-- Smart constructor for the empty/initial code (when `hasZeroQuot = true`). -/
@[expose] noncomputable def zero {hasId hasZeroQuot : Bool} (h : hasZeroQuot = true := by rfl) :
    IRCode.{u} hasId hasZeroQuot := ⟨irZeroCode, IsIRCode.zero h⟩
/-- Smart constructor for a dependent product code `Π`. -/
@[expose] noncomputable def pi {hasId hasZeroQuot : Bool} (u : IRCode.{u} hasId hasZeroQuot)
    (B : u.el → IRCode.{u} hasId hasZeroQuot) : IRCode.{u} hasId hasZeroQuot :=
  ⟨irPiCode u.1 (zfGraph fun a ↦ (B a).1), IsIRCode.pi u.2 (fun a ↦ (B a).1) fun a ↦ (B a).2⟩
/-- Smart constructor for a dependent sum code `Σ`. -/
@[expose] noncomputable def sigma {hasId hasZeroQuot : Bool} (u : IRCode.{u} hasId hasZeroQuot)
    (B : u.el → IRCode.{u} hasId hasZeroQuot) : IRCode.{u} hasId hasZeroQuot :=
  ⟨irSigmaCode u.1 (zfGraph fun a ↦ (B a).1),
    IsIRCode.sigma u.2 (fun a ↦ (B a).1) fun a ↦ (B a).2⟩
/-- Smart constructor for an identity code `Id` (when `hasId = true`). -/
@[expose] noncomputable def id {hasId hasZeroQuot : Bool} (h : hasId = true := by rfl)
    (u : IRCode.{u} hasId hasZeroQuot) {s t : ZFSet.{u}} (hs : s ∈ u.el) (ht : t ∈ u.el) :
    IRCode.{u} hasId hasZeroQuot := ⟨irIdCode u.1 s t, IsIRCode.id h u.2 hs ht⟩
/-- Smart constructor for a quotient code `Quot` (when `hasZeroQuot = true`). -/
@[expose] noncomputable def quot {hasId hasZeroQuot : Bool} (h : hasZeroQuot = true := by rfl)
    (u : IRCode.{u} hasId hasZeroQuot) (R : u.el × u.el → IRCode.{u} hasId hasZeroQuot) :
    IRCode.{u} hasId hasZeroQuot :=
  ⟨irQuotCode u.1 (zfGraphPair fun p ↦ (R p).1),
    IsIRCode.quot h u.2 (fun p ↦ (R p).1) fun p ↦ (R p).2⟩

/-- Induction principle for `IRCode hasId hasZeroQuot` along its smart constructors. -/
@[elab_as_elim]
theorem ind {hasId hasZeroQuot : Bool} {P : IRCode.{u} hasId hasZeroQuot → Prop}
    (hstar : P star) (hnat : P nat) (hzero : ∀ h : hasZeroQuot = true, P (zero h))
    (hpi : ∀ u (B : u.el → IRCode.{u} hasId hasZeroQuot), P u → (∀ a, P (B a)) → P (pi u B))
    (hsigma : ∀ u (B : u.el → IRCode.{u} hasId hasZeroQuot), P u → (∀ a, P (B a)) → P (sigma u B))
    (hid : ∀ (h : hasId = true) u {s t : ZFSet.{u}} (hs : s ∈ u.el) (ht : t ∈ u.el),
      P u → P (id h u hs ht))
    (hquot : ∀ (h : hasZeroQuot = true) u (R : u.el × u.el → IRCode.{u} hasId hasZeroQuot),
      P u → (∀ p, P (R p)) → P (quot h u R))
    (c : IRCode.{u} hasId hasZeroQuot) : P c := by
  rcases c with ⟨c, hc⟩
  induction hc with
  | star => exact hstar
  | nat => exact hnat
  | zero h => exact hzero h
  | pi hu B hB ihu ihB => exact hpi ⟨_, hu⟩ (fun a ↦ ⟨B a, hB a⟩) ihu ihB
  | sigma hu B hB ihu ihB => exact hsigma ⟨_, hu⟩ (fun a ↦ ⟨B a, hB a⟩) ihu ihB
  | id h hu hs ht ihu => exact hid h ⟨_, hu⟩ hs ht ihu
  | quot h hu R hR ihu ihR => exact hquot h ⟨_, hu⟩ (fun p ↦ ⟨R p, hR p⟩) ihu ihR

/-- Decoding equation for `IRCode.star`. -/
@[simp] theorem el_star {hasId hasZeroQuot : Bool} :
    (star : IRCode.{u} hasId hasZeroQuot).el = zfStar := irEl_irStarCode
/-- Decoding equation for `IRCode.nat`. -/
@[simp] theorem el_nat {hasId hasZeroQuot : Bool} :
    (nat : IRCode.{u} hasId hasZeroQuot).el = zfNat := irEl_irNatCode
/-- Decoding equation for `IRCode.zero`. -/
@[simp] theorem el_zero {hasId hasZeroQuot : Bool} (h : hasZeroQuot = true) :
    (zero h : IRCode.{u} hasId hasZeroQuot).el = zfEmpty := irEl_irZeroCode
/-- Decoding equation for `IRCode.pi`. -/
@[simp] theorem el_pi {hasId hasZeroQuot : Bool} (u : IRCode.{u} hasId hasZeroQuot)
    (B : u.el → IRCode.{u} hasId hasZeroQuot) :
    (pi u B).el = zfPi u.el fun a ↦ (B a).el := irEl_irPiCode_zfGraph u.1 fun a ↦ (B a).1
/-- Decoding equation for `IRCode.sigma`. -/
@[simp] theorem el_sigma {hasId hasZeroQuot : Bool} (u : IRCode.{u} hasId hasZeroQuot)
    (B : u.el → IRCode.{u} hasId hasZeroQuot) :
    (sigma u B).el = zfSigma u.el fun a ↦ (B a).el := irEl_irSigmaCode_zfGraph u.1 fun a ↦ (B a).1
/-- Decoding equation for `IRCode.id`. -/
@[simp] theorem el_id {hasId hasZeroQuot : Bool} (h : hasId = true)
    (u : IRCode.{u} hasId hasZeroQuot) {s t : ZFSet.{u}} (hs : s ∈ u.el) (ht : t ∈ u.el) :
    (id h u hs ht).el = zfId u.el s t := irEl_irIdCode u.1 s t
/-- Decoding equation for `IRCode.quot`. -/
@[simp] theorem el_quot {hasId hasZeroQuot : Bool} (h : hasZeroQuot = true)
    (u : IRCode.{u} hasId hasZeroQuot) (R : u.el × u.el → IRCode.{u} hasId hasZeroQuot) :
    (quot h u R).el = zfQuot u.el fun x y ↦ ((R (x, y)).el).Nonempty :=
  irEl_irQuotCode_zfGraphPair u.1 fun p ↦ (R p).1

end IRCode

end IRCodeAPI

/-! ### 3. Syntactic rank `irRawRank`, `IRCode.rank`, and von Neumann rank bound -/

section SyntacticRank

/-- Parameterized one-step recursion functional for syntactic rank functions on raw codes. -/
noncomputable def irRankAuxStep (sc so si : Ordinal.{u} → Ordinal.{u})
    (c : ZFSet.{u}) (f : ∀ y : ZFSet.{u}, y.rank < c.rank → Ordinal.{u}) : Ordinal.{u} :=
  @ite _ (c = irStarCode) (Classical.dec _) 0 <|
  @ite _ (c = irNatCode) (Classical.dec _) 0 <|
  @ite _ (c = irZeroCode) (Classical.dec _) 0 <|
  @dite _ (∃ u g, c = irPiCode u g) (Classical.dec _) (fun hpi ↦
    so (max (sc (f hpi.choose (rank_fst_lt_taggedPair hpi.choose_spec.choose_spec)))
      (⨆ a : irEl hpi.choose, sc (f (zfApply hpi.choose_spec.choose a.1)
        (rank_zfApply_lt_taggedPair a.1 hpi.choose_spec.choose_spec))))) fun _ ↦
  @dite _ (∃ u g, c = irSigmaCode u g) (Classical.dec _) (fun hsig ↦
    so (max (sc (f hsig.choose (rank_fst_lt_taggedPair hsig.choose_spec.choose_spec)))
      (⨆ a : irEl hsig.choose, sc (f (zfApply hsig.choose_spec.choose a.1)
        (rank_zfApply_lt_taggedPair a.1 hsig.choose_spec.choose_spec))))) fun _ ↦
  @dite _ (∃ u s t, c = irIdCode u s t) (Classical.dec _) (fun hid ↦
    si (f hid.choose (rank_fst_lt_taggedPair hid.choose_spec.choose_spec.choose_spec))) fun _ ↦
  @dite _ (∃ u rc, c = irQuotCode u rc) (Classical.dec _) (fun hquot ↦
    so (max (sc (f hquot.choose (rank_fst_lt_taggedPair hquot.choose_spec.choose_spec)))
      (⨆ p : irEl hquot.choose × irEl hquot.choose,
        sc (f (zfApply hquot.choose_spec.choose (ZFSet.pair p.1.1 p.2.1))
          (rank_zfApply_lt_taggedPair _ hquot.choose_spec.choose_spec))))) fun _ ↦
  0

/-- Parameterized well-founded syntactic rank function defined by recursion on `ZFSet.rank`. -/
noncomputable def irRankAux (sc so si : Ordinal.{u} → Ordinal.{u}) :
    ZFSet.{u} → Ordinal.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank wellFounded_lt) (irRankAuxStep sc so si)

private lemma irRankAux_eq_step (sc so si : Ordinal.{u} → Ordinal.{u}) (c : ZFSet.{u}) :
    irRankAux sc so si c = irRankAuxStep sc so si c fun y _ ↦ irRankAux sc so si y :=
  WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt) (irRankAuxStep sc so si) c

private lemma irRankAux_pi_sigma_aux {sc so si : Ordinal.{u} → Ordinal.{u}} {c u g : ZFSet.{u}}
    (hc : c = irPiCode u g ∨ c = irSigmaCode u g)
    (h0 : c ≠ irStarCode) (h1 : c ≠ irNatCode) (h2 : c ≠ irZeroCode) :
    irRankAux sc so si c =
      so (max (sc (irRankAux sc so si u))
        (⨆ a : irEl u, sc (irRankAux sc so si (zfApply g a.1)))) := by
  rw [irRankAux_eq_step, irRankAuxStep, ite_neg' h0, ite_neg' h1, ite_neg' h2]
  rcases hc with rfl | rfl
  · have hpi : ∃ u' g', irPiCode u g = irPiCode u' g' := ⟨u, g, rfl⟩
    rw [dite_pos' hpi]
    obtain ⟨hu, hg⟩ := irPiCode_inj.1 hpi.choose_spec.choose_spec; rw [← hg, ← hu]
  · have hsig : ∃ u' g', irSigmaCode u g = irSigmaCode u' g' := ⟨u, g, rfl⟩
    rw [dite_neg' fun ⟨_, _, h⟩ ↦ irPiCode_ne_irSigmaCode _ _ u g h.symm, dite_pos' hsig]
    obtain ⟨hu, hg⟩ := irSigmaCode_inj.1 hsig.choose_spec.choose_spec; rw [← hg, ← hu]

/-- Evaluation of `irRankAux` on `irStarCode`. -/
theorem irRankAux_irStarCode (sc so si : Ordinal.{u} → Ordinal.{u}) :
    irRankAux sc so si irStarCode = 0 := by
  rw [irRankAux_eq_step, irRankAuxStep]; exact ite_pos' rfl _ _
/-- Evaluation of `irRankAux` on `irNatCode`. -/
theorem irRankAux_irNatCode (sc so si : Ordinal.{u} → Ordinal.{u}) :
    irRankAux sc so si irNatCode = 0 := by
  rw [irRankAux_eq_step, irRankAuxStep, ite_neg' irStarCode_ne_irNatCode.symm]
  exact ite_pos' rfl _ _
/-- Evaluation of `irRankAux` on `irZeroCode`. -/
theorem irRankAux_irZeroCode (sc so si : Ordinal.{u} → Ordinal.{u}) :
    irRankAux sc so si irZeroCode = 0 := by
  rw [irRankAux_eq_step, irRankAuxStep, ite_neg' irStarCode_ne_irZeroCode.symm,
    ite_neg' irNatCode_ne_irZeroCode.symm]; exact ite_pos' rfl _ _
/-- Evaluation of `irRankAux` on `irPiCode u g`. -/
theorem irRankAux_irPiCode (sc so si : Ordinal.{u} → Ordinal.{u}) (u g : ZFSet.{u}) :
    irRankAux sc so si (irPiCode u g) =
      so (max (sc (irRankAux sc so si u))
        (⨆ a : irEl u, sc (irRankAux sc so si (zfApply g a.1)))) :=
  irRankAux_pi_sigma_aux (Or.inl rfl) (irStarCode_ne_irPiCode u g).symm
    (irNatCode_ne_irPiCode u g).symm (irZeroCode_ne_irPiCode u g).symm
/-- Evaluation of `irRankAux` on `irSigmaCode u g`. -/
theorem irRankAux_irSigmaCode (sc so si : Ordinal.{u} → Ordinal.{u}) (u g : ZFSet.{u}) :
    irRankAux sc so si (irSigmaCode u g) =
      so (max (sc (irRankAux sc so si u))
        (⨆ a : irEl u, sc (irRankAux sc so si (zfApply g a.1)))) :=
  irRankAux_pi_sigma_aux (Or.inr rfl) (irStarCode_ne_irSigmaCode u g).symm
    (irNatCode_ne_irSigmaCode u g).symm (irZeroCode_ne_irSigmaCode u g).symm
/-- Evaluation of `irRankAux` on `irIdCode u s t`. -/
theorem irRankAux_irIdCode (sc so si : Ordinal.{u} → Ordinal.{u}) (u s t : ZFSet.{u}) :
    irRankAux sc so si (irIdCode u s t) = si (irRankAux sc so si u) := by
  have hid : ∃ u' s' t', irIdCode u s t = irIdCode u' s' t' := ⟨u, s, t, rfl⟩
  rw [irRankAux_eq_step, irRankAuxStep, ite_neg' (irStarCode_ne_irIdCode u s t).symm,
    ite_neg' (irNatCode_ne_irIdCode u s t).symm, ite_neg' (irZeroCode_ne_irIdCode u s t).symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irPiCode_ne_irIdCode _ _ u s t h.symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irSigmaCode_ne_irIdCode _ _ u s t h.symm, dite_pos' hid]
  obtain ⟨hu, _, _⟩ := irIdCode_inj.1 hid.choose_spec.choose_spec.choose_spec; rw [← hu]
/-- Evaluation of `irRankAux` on `irQuotCode u rc`. -/
theorem irRankAux_irQuotCode (sc so si : Ordinal.{u} → Ordinal.{u}) (u rc : ZFSet.{u}) :
    irRankAux sc so si (irQuotCode u rc) =
      so (max (sc (irRankAux sc so si u))
        (⨆ p : irEl u × irEl u,
          sc (irRankAux sc so si (zfApply rc (ZFSet.pair p.1.1 p.2.1))))) := by
  have hquot : ∃ u' rc', irQuotCode u rc = irQuotCode u' rc' := ⟨u, rc, rfl⟩
  rw [irRankAux_eq_step, irRankAuxStep, ite_neg' (irStarCode_ne_irQuotCode u rc).symm,
    ite_neg' (irNatCode_ne_irQuotCode u rc).symm, ite_neg' (irZeroCode_ne_irQuotCode u rc).symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irPiCode_ne_irQuotCode _ _ u rc h.symm,
    dite_neg' fun ⟨_, _, h⟩ ↦ irSigmaCode_ne_irQuotCode _ _ u rc h.symm,
    dite_neg' fun ⟨_, _, _, h⟩ ↦ irIdCode_ne_irQuotCode _ _ _ u rc h.symm, dite_pos' hquot]
  obtain ⟨hu, hrc⟩ := irQuotCode_inj.1 hquot.choose_spec.choose_spec; rw [← hrc, ← hu]

/-- Syntactic rank function on raw ZFC code sets, shifting every immediate subcode by `+ 1`. -/
@[expose] noncomputable def irRawRank : ZFSet.{u} → Ordinal.{u} :=
  irRankAux (· + 1) _root_.id (· + 1)
/-- Syntactic rank of `irStarCode` is `0`. -/
@[simp] theorem irRawRank_irStarCode : irRawRank.{u} irStarCode.{u} = 0 :=
  irRankAux_irStarCode _ _ _
/-- Syntactic rank of `irNatCode` is `0`. -/
@[simp] theorem irRawRank_irNatCode : irRawRank.{u} irNatCode.{u} = 0 :=
  irRankAux_irNatCode _ _ _
/-- Syntactic rank of `irZeroCode` is `0`. -/
@[simp] theorem irRawRank_irZeroCode : irRawRank.{u} irZeroCode.{u} = 0 :=
  irRankAux_irZeroCode _ _ _
/-- Syntactic rank equation for `irPiCode u g`. -/
@[simp] theorem irRawRank_irPiCode (u g : ZFSet.{u}) :
    irRawRank (irPiCode u g) =
      max (irRawRank u + 1) (⨆ a : irEl u, irRawRank (zfApply g a.1) + 1) :=
  irRankAux_irPiCode _ _ _ u g
/-- Syntactic rank equation for `irSigmaCode u g`. -/
@[simp] theorem irRawRank_irSigmaCode (u g : ZFSet.{u}) :
    irRawRank (irSigmaCode u g) =
      max (irRawRank u + 1) (⨆ a : irEl u, irRawRank (zfApply g a.1) + 1) :=
  irRankAux_irSigmaCode _ _ _ u g
/-- Syntactic rank equation for `irIdCode u s t`. -/
@[simp] theorem irRawRank_irIdCode (u s t : ZFSet.{u}) :
    irRawRank (irIdCode u s t) = irRawRank u + 1 := irRankAux_irIdCode _ _ _ u s t
/-- Syntactic rank equation for `irQuotCode u rc`. -/
@[simp] theorem irRawRank_irQuotCode (u rc : ZFSet.{u}) :
    irRawRank (irQuotCode u rc) =
      max (irRawRank u + 1)
        (⨆ p : irEl u × irEl u, irRawRank (zfApply rc (ZFSet.pair p.1.1 p.2.1)) + 1) :=
  irRankAux_irQuotCode _ _ _ u rc

namespace IRCode

/-- Syntactic ordinal rank `IRCode.rank c` of a well-formed IR code `c`. -/
@[expose] noncomputable def rank {hasId hasZeroQuot : Bool}
    (c : IRCode.{u} hasId hasZeroQuot) : Ordinal.{u} := irRawRank c.1
/-- Unfolding equation for `IRCode.rank`. -/
theorem rank_def {hasId hasZeroQuot : Bool} (c : IRCode.{u} hasId hasZeroQuot) :
    c.rank = irRawRank c.1 := by rfl
/-- Syntactic rank of `IRCode.star` is `0`. -/
@[simp] theorem rank_star {hasId hasZeroQuot : Bool} :
    (star : IRCode.{u} hasId hasZeroQuot).rank = 0 := irRawRank_irStarCode
/-- Syntactic rank of `IRCode.nat` is `0`. -/
@[simp] theorem rank_nat {hasId hasZeroQuot : Bool} :
    (nat : IRCode.{u} hasId hasZeroQuot).rank = 0 := irRawRank_irNatCode
/-- Syntactic rank of `IRCode.zero` is `0`. -/
@[simp] theorem rank_zero {hasId hasZeroQuot : Bool} (h : hasZeroQuot = true) :
    (zero h : IRCode.{u} hasId hasZeroQuot).rank = 0 := irRawRank_irZeroCode

private lemma rank_iSup_zfGraph {hasId hasZeroQuot : Bool} (u : IRCode.{u} hasId hasZeroQuot)
    (B : u.el → IRCode.{u} hasId hasZeroQuot) :
    (⨆ a : irEl u.1, irRawRank (zfApply (zfGraph fun x : u.el ↦ (B x).1) a.1) + 1) =
      ⨆ a : u.el, (B a).rank + 1 :=
  congrArg iSup <| funext fun a ↦
    congrArg (fun z ↦ irRawRank z + 1) (zfApply_zfGraph (fun x ↦ (B x).1) a)

/-- Syntactic rank equation for `IRCode.pi`. -/
@[simp] theorem rank_pi {hasId hasZeroQuot : Bool} (u : IRCode.{u} hasId hasZeroQuot)
    (B : u.el → IRCode.{u} hasId hasZeroQuot) :
    (pi u B).rank = max (u.rank + 1) (⨆ a : u.el, (B a).rank + 1) := by
  change irRawRank (irPiCode u.1 (zfGraph fun a ↦ (B a).1)) = _
  rw [irRawRank_irPiCode, rank_iSup_zfGraph u B]; rfl
/-- Syntactic rank equation for `IRCode.sigma`. -/
@[simp] theorem rank_sigma {hasId hasZeroQuot : Bool} (u : IRCode.{u} hasId hasZeroQuot)
    (B : u.el → IRCode.{u} hasId hasZeroQuot) :
    (sigma u B).rank = max (u.rank + 1) (⨆ a : u.el, (B a).rank + 1) := by
  change irRawRank (irSigmaCode u.1 (zfGraph fun a ↦ (B a).1)) = _
  rw [irRawRank_irSigmaCode, rank_iSup_zfGraph u B]; rfl
/-- Syntactic rank equation for `IRCode.id`. -/
@[simp] theorem rank_id {hasId hasZeroQuot : Bool} (h : hasId = true)
    (u : IRCode.{u} hasId hasZeroQuot) {s t : ZFSet.{u}} (hs : s ∈ u.el) (ht : t ∈ u.el) :
    (id h u hs ht).rank = u.rank + 1 := irRawRank_irIdCode u.1 s t
/-- Syntactic rank equation for `IRCode.quot`. -/
@[simp] theorem rank_quot {hasId hasZeroQuot : Bool} (h : hasZeroQuot = true)
    (u : IRCode.{u} hasId hasZeroQuot) (R : u.el × u.el → IRCode.{u} hasId hasZeroQuot) :
    (quot h u R).rank = max (u.rank + 1) (⨆ p : u.el × u.el, (R p).rank + 1) := by
  change irRawRank (irQuotCode u.1 (zfGraphPair fun p ↦ (R p).1)) = _
  rw [irRawRank_irQuotCode]
  have hfun : (fun p : irEl u.1 × irEl u.1 ↦
      irRawRank (zfApply (zfGraphPair fun q : u.el × u.el ↦ (R q).1)
        (ZFSet.pair p.1.1 p.2.1)) + 1) =
      fun p : u.el × u.el ↦ (R p).rank + 1 :=
    funext fun p ↦ congrArg (fun z ↦ irRawRank z + 1)
      (zfApply_zfGraphPair (fun q : u.el × u.el ↦ (R q).1) p.1 p.2)
  rw [hfun]; rfl

private lemma rank_snd_lt_pair (a b : ZFSet.{u}) : b.rank < (ZFSet.pair a b).rank :=
  (rank_lt_of_mem (mem_pair.2 (Or.inr rfl))).trans (rank_lt_of_mem (mem_pair.2 (Or.inr rfl)))

private lemma rank_snd_mem_lt_tagged {t u g x w : ZFSet.{u}} (hw : ZFSet.pair x w ∈ g) :
    w.rank < (ZFSet.pair t (ZFSet.pair u g)).rank :=
  (((rank_snd_lt_pair x w).trans (rank_lt_of_mem hw)).trans (rank_snd_lt_pair u g)).trans
    (rank_snd_lt_pair t (ZFSet.pair u g))

/-- Pre-fact (`GF1__1_.tex`): syntactic rank of every IR code is bounded above by the von Neumann
set rank of its underlying syntactic ZFC set. -/
theorem rank_le_zfset_rank {hasId hasZeroQuot : Bool} (c : IRCode.{u} hasId hasZeroQuot) :
    c.rank ≤ c.1.rank := by
  induction c using IRCode.ind with
  | hstar => rw [rank_star]; exact zero_le
  | hnat => rw [rank_nat]; exact zero_le
  | hzero h => rw [rank_zero h]; exact zero_le
  | hpi u B ihu ihB =>
    rw [rank_pi]
    exact max_le (Order.add_one_le_iff.2 (ihu.trans_lt (rank_fst_lt_taggedPair rfl)))
      (Ordinal.iSup_le fun a ↦ Order.add_one_le_iff.2
        ((ihB a).trans_lt (rank_snd_mem_lt_tagged (mem_range.2 ⟨a, rfl⟩))))
  | hsigma u B ihu ihB =>
    rw [rank_sigma]
    exact max_le (Order.add_one_le_iff.2 (ihu.trans_lt (rank_fst_lt_taggedPair rfl)))
      (Ordinal.iSup_le fun a ↦ Order.add_one_le_iff.2
        ((ihB a).trans_lt (rank_snd_mem_lt_tagged (mem_range.2 ⟨a, rfl⟩))))
  | hid h u hs ht ihu =>
    rw [rank_id]
    exact Order.add_one_le_iff.2 (ihu.trans_lt (rank_fst_lt_taggedPair rfl))
  | hquot h u R ihu ihR =>
    rw [rank_quot]
    exact max_le (Order.add_one_le_iff.2 (ihu.trans_lt (rank_fst_lt_taggedPair rfl)))
      (Ordinal.iSup_le fun p ↦ Order.add_one_le_iff.2
        ((ihR p).trans_lt (rank_snd_mem_lt_tagged (mem_range.2 ⟨p, rfl⟩))))

end IRCode

end SyntacticRank

/-! ### 4. Transfinite stage generation and Rank Adequacy (`lem:rank-adequacy`) -/

section StageAndRankAdequacy

/-- One-step monotone code generation operator on `Set (IRCode hasId hasZeroQuot)`. -/
def irStepOp (hasId hasZeroQuot : Bool) (X : Set (IRCode.{u} hasId hasZeroQuot)) :
    Set (IRCode.{u} hasId hasZeroQuot) :=
  { c | c = IRCode.star ∨ c = IRCode.nat ∨ (∃ h : hasZeroQuot = true, c = IRCode.zero h) ∨
        (∃ u ∈ X, ∃ B : u.el → IRCode.{u} hasId hasZeroQuot, (∀ a, B a ∈ X) ∧
          (c = IRCode.pi u B ∨ c = IRCode.sigma u B)) ∨
        (∃ h : hasId = true, ∃ u ∈ X, ∃ (s t : ZFSet.{u}) (hs : s ∈ u.el) (ht : t ∈ u.el),
          c = IRCode.id h u hs ht) ∨
        (∃ h : hasZeroQuot = true, ∃ u ∈ X, ∃ R : u.el × u.el → IRCode.{u} hasId hasZeroQuot,
          (∀ p, R p ∈ X) ∧ c = IRCode.quot h u R) }

/-- Monotonicity of `irStepOp` under set inclusion. -/
@[gcongr]
theorem irStepOp_mono {hasId hasZeroQuot : Bool} {X Y : Set (IRCode.{u} hasId hasZeroQuot)}
    (hXY : X ⊆ Y) : irStepOp hasId hasZeroQuot X ⊆ irStepOp hasId hasZeroQuot Y := by
  rintro c (rfl | rfl | ⟨h, rfl⟩ | ⟨u, hu, B, hB, hpi⟩ |
    ⟨h, u, hu, s, t, hs, ht, rfl⟩ | ⟨h, u, hu, R, hR, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hXY hu, B, fun a ↦ hXY (hB a), hpi⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, u, hXY hu, s, t, hs, ht, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, u, hXY hu, R, fun p ↦ hXY (hR p), rfl⟩))))

/-- Transfinite stage `irStage hasId hasZeroQuot α` generated by iterating `irStepOp` from `∅`. -/
noncomputable def irStage (hasId hasZeroQuot : Bool) (α : Ordinal.{u}) :
    Set (IRCode.{u} hasId hasZeroQuot) :=
  ⋃ β : Set.Iio α, irStepOp hasId hasZeroQuot (irStage hasId hasZeroQuot β.1)
termination_by α
decreasing_by exact β.2
/-- Unfolding equation for `irStage`. -/
theorem irStage_def (hasId hasZeroQuot : Bool) (α : Ordinal.{u}) :
    irStage hasId hasZeroQuot α =
      ⋃ β : Set.Iio α, irStepOp hasId hasZeroQuot (irStage hasId hasZeroQuot β.1) := by
  rw [irStage]
/-- Membership characterization for `irStage`. -/
@[simp, grind =]
theorem mem_irStage_iff {hasId hasZeroQuot : Bool} {α : Ordinal.{u}}
    {c : IRCode.{u} hasId hasZeroQuot} :
    c ∈ irStage hasId hasZeroQuot α ↔
      ∃ β < α, c ∈ irStepOp hasId hasZeroQuot (irStage hasId hasZeroQuot β) := by
  rw [irStage_def, Set.mem_iUnion]
  exact ⟨fun ⟨⟨β, hβ⟩, hc⟩ ↦ ⟨β, hβ, hc⟩, fun ⟨β, hβ, hc⟩ ↦ ⟨⟨β, hβ⟩, hc⟩⟩
/-- At ordinal `0`, `irStage` is empty. -/
@[simp] theorem irStage_zero (hasId hasZeroQuot : Bool) : irStage.{u} hasId hasZeroQuot 0 = ∅ := by
  ext c; simp only [mem_irStage_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun _ hβ ↦ (not_lt.2 zero_le hβ).elim
/-- Monotonicity of `irStage` in its ordinal index. -/
@[gcongr] theorem irStage_mono {hasId hasZeroQuot : Bool} {α₁ α₂ : Ordinal.{u}} (h : α₁ ≤ α₂) :
    irStage hasId hasZeroQuot α₁ ⊆ irStage hasId hasZeroQuot α₂ := fun _ hc ↦ by
  obtain ⟨β, hβ, hcβ⟩ := mem_irStage_iff.1 hc
  exact mem_irStage_iff.2 ⟨β, hβ.trans_le h, hcβ⟩
/-- Successor stage identity `irStage (α + 1) = irStepOp (irStage α)`. -/
theorem irStage_add_one (hasId hasZeroQuot : Bool) (α : Ordinal.{u}) :
    irStage hasId hasZeroQuot (α + 1) =
      irStepOp hasId hasZeroQuot (irStage hasId hasZeroQuot α) := by
  ext c; rw [mem_irStage_iff]
  exact ⟨fun ⟨_, hβ, hc⟩ ↦ irStepOp_mono (irStage_mono (Order.lt_add_one_iff.1 hβ)) hc,
    fun hc ↦ ⟨α, Order.lt_add_one_iff.2 le_rfl, hc⟩⟩
/-- Limit stage identity: at any limit ordinal `α`, `irStage α` is the union of earlier stages. -/
theorem irStage_limit (hasId hasZeroQuot : Bool) {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    irStage hasId hasZeroQuot α = ⋃ β : Set.Iio α, irStage hasId hasZeroQuot β.1 := by
  ext c; rw [mem_irStage_iff, Set.mem_iUnion]
  refine ⟨fun ⟨β, hβ, hc⟩ ↦ ⟨⟨β + 1, hα.add_one_lt hβ⟩,
      (irStage_add_one hasId hasZeroQuot β).symm ▸ hc⟩,
    fun ⟨⟨β, hβ⟩, hc⟩ ↦ let ⟨γ, hγ, hcγ⟩ := mem_irStage_iff.1 hc; ⟨γ, hγ.trans hβ, hcγ⟩⟩

private lemma max_add_one_iSup_lt {ι : Type*} {β : Ordinal.{u}} {r : Ordinal.{u}}
    {f : ι → Ordinal.{u}} (hr : r < β) (hf : ∀ i, f i < β) :
    max (r + 1) (⨆ i, f i + 1) ≤ β :=
  max_le (Order.add_one_le_iff.2 hr) (Ordinal.iSup_le fun i ↦ Order.add_one_le_iff.2 (hf i))

private lemma rank_lt_max_add_one_left (a b : Ordinal.{u}) : a < max (a + 1) b :=
  (Order.lt_add_one_iff.2 le_rfl).trans_le (le_max_left _ _)

private lemma rank_lt_max_add_one_iSup {ι : Type*} [Small.{u} ι] (a : Ordinal.{u})
    (f : ι → Ordinal.{u}) (i : ι) : f i < max a (⨆ j, f j + 1) :=
  ((Order.lt_add_one_iff.2 le_rfl).trans_le (Ordinal.le_iSup (fun j ↦ f j + 1) i)).trans_le
    (le_max_right _ _)

/-- A code belongs to stage `α` if and only if its syntactic rank is strictly below `α`
(`lem:rank-adequacy`). -/
theorem mem_irStage_iff_rank_lt {hasId hasZeroQuot : Bool} {α : Ordinal.{u}}
    {c : IRCode.{u} hasId hasZeroQuot} :
    c ∈ irStage hasId hasZeroQuot α ↔ c.rank < α := by
  constructor
  · revert c
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro c hc
      obtain ⟨β, hβα, hcβ⟩ := mem_irStage_iff.1 hc
      have hsub : ∀ d ∈ irStage hasId hasZeroQuot β, d.rank < β := fun d hd ↦ ih β hβα hd
      rcases hcβ with rfl | rfl | ⟨h, rfl⟩ | ⟨u, hu, B, hB, rfl | rfl⟩ |
        ⟨h, u, hu, s, t, hs, ht, rfl⟩ | ⟨h, u, hu, R, hR, rfl⟩
      · exact IRCode.rank_star ▸ (zero_le.trans_lt hβα)
      · exact IRCode.rank_nat ▸ (zero_le.trans_lt hβα)
      · exact IRCode.rank_zero h ▸ (zero_le.trans_lt hβα)
      · rw [IRCode.rank_pi]
        exact (max_add_one_iSup_lt (hsub u hu) fun a ↦ hsub (B a) (hB a)).trans_lt hβα
      · rw [IRCode.rank_sigma]
        exact (max_add_one_iSup_lt (hsub u hu) fun a ↦ hsub (B a) (hB a)).trans_lt hβα
      · rw [IRCode.rank_id]; exact (Order.add_one_le_iff.2 (hsub u hu)).trans_lt hβα
      · rw [IRCode.rank_quot]
        exact (max_add_one_iSup_lt (hsub u hu) fun p ↦ hsub (R p) (hR p)).trans_lt hβα
  · revert α
    induction c using IRCode.ind with
    | hstar => intro α hα; rw [IRCode.rank_star] at hα; exact mem_irStage_iff.2 ⟨0, hα, Or.inl rfl⟩
    | hnat =>
      intro α hα; rw [IRCode.rank_nat] at hα
      exact mem_irStage_iff.2 ⟨0, hα, Or.inr (Or.inl rfl)⟩
    | hzero h =>
      intro α hα; rw [IRCode.rank_zero h] at hα
      exact mem_irStage_iff.2 ⟨0, hα, Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))⟩
    | hpi u B ihu ihB =>
      intro α hα
      refine mem_irStage_iff.2 ⟨(IRCode.pi u B).rank, hα,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨u, ihu ?_, B, fun a ↦ ihB a ?_, Or.inl rfl⟩)))⟩
      · rw [IRCode.rank_pi]; exact rank_lt_max_add_one_left _ _
      · rw [IRCode.rank_pi]; exact rank_lt_max_add_one_iSup _ _ a
    | hsigma u B ihu ihB =>
      intro α hα
      refine mem_irStage_iff.2 ⟨(IRCode.sigma u B).rank, hα,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨u, ihu ?_, B, fun a ↦ ihB a ?_, Or.inr rfl⟩)))⟩
      · rw [IRCode.rank_sigma]; exact rank_lt_max_add_one_left _ _
      · rw [IRCode.rank_sigma]; exact rank_lt_max_add_one_iSup _ _ a
    | hid h u hs ht ihu =>
      intro α hα
      refine mem_irStage_iff.2 ⟨(IRCode.id h u hs ht).rank, hα,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, u, ihu ?_, _, _, hs, ht, rfl⟩))))⟩
      rw [IRCode.rank_id]; exact Order.lt_add_one_iff.2 le_rfl
    | hquot h u R ihu ihR =>
      intro α hα
      refine mem_irStage_iff.2 ⟨(IRCode.quot h u R).rank, hα,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, u, ihu ?_, R, fun p ↦ ihR p ?_, rfl⟩))))⟩
      · rw [IRCode.rank_quot]; exact rank_lt_max_add_one_left _ _
      · rw [IRCode.rank_quot]; exact rank_lt_max_add_one_iSup _ _ p

/-- The inductive-recursive universe `irUniverse hasId hasZeroQuot κ` of all codes generated
before stage `κ.ord`. -/
noncomputable def irUniverse (hasId hasZeroQuot : Bool) (κ : Cardinal.{u}) :
    Set (IRCode.{u} hasId hasZeroQuot) :=
  ⋃ α : Set.Iio κ.ord, irStage hasId hasZeroQuot α.1
/-- Unfolding equation for `irUniverse`. -/
theorem irUniverse_def (hasId hasZeroQuot : Bool) (κ : Cardinal.{u}) :
    irUniverse hasId hasZeroQuot κ = ⋃ α : Set.Iio κ.ord, irStage hasId hasZeroQuot α.1 := by
  rfl
/-- Generation rank `IRCode.genRank c` defined as the least ordinal `α` with
`c ∈ irStage (α + 1)`. -/
noncomputable def IRCode.genRank {hasId hasZeroQuot : Bool} (c : IRCode.{u} hasId hasZeroQuot) :
    Ordinal.{u} := sInf { α | c ∈ irStage hasId hasZeroQuot (α + 1) }
/-- Unfolding equation for `IRCode.genRank`. -/
theorem IRCode.genRank_def {hasId hasZeroQuot : Bool} (c : IRCode.{u} hasId hasZeroQuot) :
    c.genRank = sInf { α | c ∈ irStage hasId hasZeroQuot (α + 1) } := by rfl
/-- Generation rank coincides identically with syntactic rank (`lem:rank-adequacy`). -/
theorem IRCode.genRank_eq_rank {hasId hasZeroQuot : Bool} (c : IRCode.{u} hasId hasZeroQuot) :
    c.genRank = c.rank := by
  have hset : { α : Ordinal.{u} | c ∈ irStage hasId hasZeroQuot (α + 1) } = Set.Ici c.rank := by
    ext α
    rw [Set.mem_ofPred_eq, mem_irStage_iff_rank_lt, Order.lt_add_one_iff, Set.mem_Ici]
  rw [IRCode.genRank_def, hset, csInf_Ici]
/-- Membership in `irUniverse` is equivalent to having syntactic rank strictly below `κ.ord`
(`lem:rank-adequacy`). -/
theorem mem_irUniverse_iff_rank_lt {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {c : IRCode.{u} hasId hasZeroQuot} :
    c ∈ irUniverse hasId hasZeroQuot κ ↔ c.rank < κ.ord := by
  rw [irUniverse_def, Set.mem_iUnion]
  refine ⟨fun ⟨⟨α, hα⟩, hc⟩ ↦ (mem_irStage_iff_rank_lt.1 hc).trans hα, fun hc ↦ ?_⟩
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  exact ⟨⟨c.rank + 1, hlim.add_one_lt hc⟩,
    mem_irStage_iff_rank_lt.2 (Order.lt_add_one_iff.2 le_rfl)⟩
/-- Membership in `irUniverse` is equivalent to having generation rank strictly below `κ.ord`
(`lem:rank-adequacy`). -/
theorem mem_irUniverse_iff_genRank_lt {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {c : IRCode.{u} hasId hasZeroQuot} :
    c ∈ irUniverse hasId hasZeroQuot κ ↔ c.genRank < κ.ord := by
  rw [IRCode.genRank_eq_rank]; exact mem_irUniverse_iff_rank_lt hκ
/-- Rank adequacy (`lem:rank-adequacy`): membership in `irUniverse hasId hasZeroQuot κ`,
`c.genRank < κ.ord`, and `c.rank < κ.ord` are pairwise equivalent. -/
theorem rank_adequacy_tfae {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (c : IRCode.{u} hasId hasZeroQuot) :
    List.TFAE [c ∈ irUniverse hasId hasZeroQuot κ, c.genRank < κ.ord, c.rank < κ.ord] := by
  tfae_have 1 ↔ 2 := mem_irUniverse_iff_genRank_lt hκ
  tfae_have 2 ↔ 3 := by rw [IRCode.genRank_eq_rank]
  tfae_finish

end StageAndRankAdequacy

end Papers.arxiv_2506_21653

end
