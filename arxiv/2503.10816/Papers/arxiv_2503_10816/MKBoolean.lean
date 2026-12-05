module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10816.Axiomatization

/-!
# Boolean Specialization, Fixed Points, and Uniqueness of `M3` in MK-Algebras

This module formalizes §5.1 (results 5.4–5.10) of `arXiv:2503.10816` (*On the structure and
theory of McCarthy algebras*): subsumption of `MC` and `BA` in `MK`, the characterization of
Boolean algebras inside `MKAlgebra`, absorption-order and involution fixed-point properties,
triviality of models with `1 = 0`, subclassicality of `MK`, and uniqueness of `M3` among
three-element MK-algebras.

## Main declarations

- `instMKAlgebraM3`, `instMKAlgebraTwo`, `instMKAlgebraBooleanIUband`,
  `mcCloseds_le_mkCloseds`, `baCloseds_le_mkCloseds`.
- `bundled_booleanIUband_mem_baCloseds`, `MKAlgebra.toBooleanAlgebra`,
  `MKAlgebra.equivBooleanIUband`, `MKAlgebra.booleanAlgebra_tfae`,
  `mem_baCloseds_iff_booleanAlgebra`.
- `mul_eq_left_of_addLE`, `m3_eps_mul_and_not_addLE`, `eq_zeroAt_of_addLE_zeroAt`,
  `eq_zeroAt_of_addLE_compl`.
- `eq_oneAt_of_eq_compl`, `eq_zeroAt_of_eq_compl`, `mul_eq_left_of_eq_compl`,
  `add_eq_left_of_eq_compl`, `zeroAt_addLE_of_eq_compl`, `eq_of_eq_compl`,
  `compl_fixedPoint_properties`.
- `MKAlgebra.subsingleton_iff_one_eq_zero`, `isSubclassicalVariety_mkCloseds`,
  `not_mkAlgebra_wk`, `not_mkAlgebra_sk`, `not_mkAlgebra_m3Op`,
  `MKAlgebra.card_eq_three_iff_equiv_m3`, `MKAlgebra.fintype_card_eq_three_iff_equiv_m3`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{t:MinMK}` (ll. 1438–1449): `instMKAlgebraM3`, `instMKAlgebraTwo`,
  `instMKAlgebraBooleanIUband`, `mcCloseds_le_mkCloseds`, `baCloseds_le_mkCloseds`.
- `\label{t:BAeq}` (ll. 1451–1481): `MKAlgebra.toBooleanAlgebra`,
  `MKAlgebra.equivBooleanIUband`, `MKAlgebra.booleanAlgebra_tfae`.
- `\label{rem: order with left-absorption}` (ll. 1486–1489): `mul_eq_left_of_addLE`,
  `m3_eps_mul_and_not_addLE`.
- `\label{t:BelowZeros}` & Remark 5.8 (ll. 1491–1521): `eq_zeroAt_of_addLE_zeroAt`,
  `eq_zeroAt_of_addLE_compl`, `eq_of_eq_compl`, `eq_zeroAt_of_eq_compl`, `eq_oneAt_of_eq_compl`,
  `zeroAt_addLE_of_eq_compl`, `mul_eq_left_of_eq_compl`, `add_eq_left_of_eq_compl`.
- `\label{t:trivialalg}` (ll. 1524–1529): `MKAlgebra.subsingleton_iff_one_eq_zero`,
  `isSubclassicalVariety_mkCloseds`.
- `\label{t:M3uniq}` (ll. 1531–1538): `MKAlgebra.card_eq_three_iff_equiv_m3`,
  `MKAlgebra.fintype_card_eq_three_iff_equiv_m3`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2503_10816

universe u w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Subsumption of McCarthy Algebras and Boolean Algebras -/

/-- The three-element McCarthy algebra `M3` is an `MKAlgebra`. -/
instance instMKAlgebraM3 : MKAlgebra M3 := MKAlgebra.ofBasis
/-- Every `BooleanIUband B` is locally complemented (`oneAt x = 1 = topAt x`). -/
instance instIsLocallyComplementedBooleanIUband {B : Type*} [BooleanAlgebra B] :
    IsLocallyComplemented (BooleanIUband B) :=
  ⟨fun x ↦ BooleanIUband.ext <| by simp [oneAt_def, topAt_def]⟩
/-- Every `BooleanIUband B` satisfies left-decomposition. -/
instance instHasLeftDecompositionBooleanIUband {B : Type*} [BooleanAlgebra B] :
    HasLeftDecomposition (BooleanIUband B) :=
  isRightOrthodistributive_and_isLocallyComplemented_iff_hasLeftDecomposition.mp
    ⟨inferInstance, inferInstance⟩
/-- Every `BooleanIUband B` is left-bounded. -/
instance instIsLeftBoundedIUbandBooleanIUband {B : Type*} [BooleanAlgebra B] :
    IsLeftBoundedIUband (BooleanIUband B) := ⟨fun _ ↦ BooleanIUband.ext (bot_inf_eq _)⟩
/-- Every `BooleanIUband B` is right-bounded. -/
instance instIsRightBoundedIUbandBooleanIUband {B : Type*} [BooleanAlgebra B] :
    IsRightBoundedIUband (BooleanIUband B) := ⟨fun _ ↦ BooleanIUband.ext (inf_bot_eq _)⟩
/-- Every `BooleanIUband B` satisfies local-unit commutativity. -/
instance instHasLocalUnitCommBooleanIUband {B : Type*} [BooleanAlgebra B] :
    HasLocalUnitComm (BooleanIUband B) :=
  ⟨fun _ _ ↦ BooleanIUband.ext <| by simp [oneAt_def]⟩
/-- Every `BooleanIUband B` is an `MKAlgebra`. -/
instance instMKAlgebraBooleanIUband {B : Type*} [BooleanAlgebra B] :
    MKAlgebra (BooleanIUband B) := MKAlgebra.ofBasis
/-- The two-element Boolean i-uband `Two` is an `MKAlgebra`. -/
instance instMKAlgebraTwo : MKAlgebra Two := MKAlgebra.of_embedding M3.embedTwo

/-- The variety `MC = V(M3)` (`mcCloseds`) of McCarthy algebras is contained in `mkCloseds`. -/
theorem mcCloseds_le_mkCloseds : mcCloseds.{w} ≤ mkCloseds.{w} := by
  change (mcCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ⊆
    (mkCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure))
  rw [mcCloseds_def, iUbandVarGen_def, coe_mkCloseds]
  exact modelsFinEquations_anti fun e he ↦
    mem_finEqTheory_iff.mpr <|
      (mem_modelsFinEquations_iff.mp (coe_mkCloseds.{0} ▸ (bundled_mem_mkCloseds_iff M3).mpr
        inferInstance)) e he

/-- The variety `BA = V(Two)` (`baCloseds`) of Boolean algebras is contained in `mkCloseds`. -/
theorem baCloseds_le_mkCloseds : baCloseds.{w} ≤ mkCloseds.{w} :=
  baCloseds_lt_mcCloseds.le.trans mcCloseds_le_mkCloseds

/-! ### Characterizations of Boolean MK-Algebras -/

section BooleanCharacterization

private def partialMinterm {B : Type*} [BooleanAlgebra B] {n : ℕ} (v : Fin n → B)
    (S : Finset (Fin n)) (u : Fin n → Bool) : B :=
  S.inf fun i ↦ if u i then v i else (v i)ᶜ

private lemma inf_finset_sup {B α : Type*} [BooleanAlgebra B] (a : B) (S : Finset α)
    (f : α → B) : a ⊓ S.sup f = S.sup fun x ↦ a ⊓ f x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x T _ ih => simp only [Finset.sup_cons, inf_sup_left, ih]

private lemma sup_partialMinterm_eq_top {B : Type*} [BooleanAlgebra B] {n : ℕ} (v : Fin n → B)
    (S : Finset (Fin n)) :
    (Finset.univ : Finset (Fin n → Bool)).sup (partialMinterm v S) = ⊤ := by
  induction S using Finset.cons_induction with
  | empty => exact Finset.sup_const ⟨fun _ ↦ false, Finset.mem_univ _⟩ ⊤
  | cons j T hj ih =>
    apply top_unique; rw [← ih]
    refine Finset.sup_le fun u _ ↦ ?_
    let u₁ : Fin n → Bool := Function.update u j true
    let u₀ : Fin n → Bool := Function.update u j false
    have h₁ : partialMinterm v T u₁ = partialMinterm v T u :=
      Finset.inf_congr rfl fun i hi ↦ by
        simp only [u₁, Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    have h₀ : partialMinterm v T u₀ = partialMinterm v T u :=
      Finset.inf_congr rfl fun i hi ↦ by
        simp only [u₀, Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    calc partialMinterm v T u
        = (v j ⊔ (v j)ᶜ) ⊓ partialMinterm v T u := by rw [sup_compl_eq_top, top_inf_eq]
      _ = (v j ⊓ partialMinterm v T u₁) ⊔ ((v j)ᶜ ⊓ partialMinterm v T u₀) := by
          rw [h₁, h₀, inf_sup_right]
      _ = partialMinterm v (Finset.cons j T hj) u₁ ⊔
            partialMinterm v (Finset.cons j T hj) u₀ := by simp [partialMinterm, u₁, u₀]
      _ ≤ Finset.univ.sup (partialMinterm v (Finset.cons j T hj)) :=
          sup_le (Finset.le_sup (Finset.mem_univ u₁)) (Finset.le_sup (Finset.mem_univ u₀))

private lemma realize_booleanIUband_inf_minterm {B : Type*} [BooleanAlgebra B] {n : ℕ}
    (t : iUbandLang.Term (Fin n)) (v : Fin n → B) (u : Fin n → Bool) :
    (t.realize (fun i ↦ (⟨v i⟩ : BooleanIUband B))).ofBool ⊓
        partialMinterm v Finset.univ u =
      (if (t.realize (fun i ↦ (⟨u i⟩ : BooleanIUband Bool))).ofBool then ⊤ else ⊥) ⊓
        partialMinterm v Finset.univ u := by
  let vB : Fin n → BooleanIUband B := fun i ↦ ⟨v i⟩
  let uB : Fin n → BooleanIUband Bool := fun i ↦ ⟨u i⟩
  let m := partialMinterm v Finset.univ u
  change (t.realize vB).ofBool ⊓ m = (if (t.realize uB).ofBool then ⊤ else ⊥) ⊓ m
  induction t with
  | var i =>
    simp only [Term.realize_var]
    have hle : m ≤ if u i then v i else (v i)ᶜ := Finset.inf_le (Finset.mem_univ i)
    cases hui : u i
    · have hvb : (vB i).ofBool ⊓ m = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_left (v i) (by simpa [hui] using hle)).trans inf_compl_eq_bot.le)
      simpa [uB, hui] using hvb
    · have hvb : (vB i).ofBool ⊓ m = m := inf_eq_right.mpr (by simpa [hui] using hle)
      simpa [uB, hui] using hvb
  | func f ts ih =>
    cases f
    · rfl
    · rfl
    · have ih0 := ih 0
      change ((ts 0).realize vB).ofBoolᶜ ⊓ m = (if !((ts 0).realize uB).ofBool then ⊤ else ⊥) ⊓ m
      cases hb : ((ts 0).realize uB).ofBool
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, bot_inf_eq] at ih0
        have hm : ((ts 0).realize vB).ofBoolᶜ ⊓ m = m := by
          calc _ = (⊥ : B) ⊔ (((ts 0).realize vB).ofBoolᶜ ⊓ m) := (bot_sup_eq _).symm
            _ = _ := by rw [← ih0, ← inf_sup_right, sup_compl_eq_top, top_inf_eq]
        simp [hm]
      · simp only [hb, ↓reduceIte, top_inf_eq] at ih0
        have hm : ((ts 0).realize vB).ofBoolᶜ ⊓ m = ⊥ :=
          le_bot_iff.mp ((inf_le_inf_left _ (inf_eq_right.mp ih0)).trans compl_inf_eq_bot.le)
        simp [hm]
    · have ih0 := ih 0; have ih1 := ih 1
      change (((ts 0).realize vB).ofBool ⊔ ((ts 1).realize vB).ofBool) ⊓ m =
        (if (((ts 0).realize uB).ofBool || ((ts 1).realize uB).ofBool) then ⊤ else ⊥) ⊓ m
      rw [inf_sup_right, ih0, ih1, ← inf_sup_right]
      cases ((ts 0).realize uB).ofBool <;> cases ((ts 1).realize uB).ofBool <;> simp
    · have ih0 := ih 0; have ih1 := ih 1
      change (((ts 0).realize vB).ofBool ⊓ ((ts 1).realize vB).ofBool) ⊓ m =
        (if (((ts 0).realize uB).ofBool && ((ts 1).realize uB).ofBool) then ⊤ else ⊥) ⊓ m
      calc (((ts 0).realize vB).ofBool ⊓ ((ts 1).realize vB).ofBool) ⊓ m
          = (((ts 0).realize vB).ofBool ⊓ m) ⊓ (((ts 1).realize vB).ofBool ⊓ m) := by
              rw [inf_assoc, ← inf_idem m, ← inf_assoc ((ts 1).realize vB).ofBool]; ac_rfl
        _ = _ := by
            rw [ih0, ih1]
            cases ((ts 0).realize uB).ofBool <;> cases ((ts 1).realize uB).ofBool <;> simp

/-- Every `BooleanIUband B` belongs to the variety `baCloseds` (`BA = V(Two)`). -/
theorem bundled_booleanIUband_mem_baCloseds (B : Type w) [BooleanAlgebra B] :
    Bundled.of (c := iUbandLang.Structure) (BooleanIUband B) ∈
      (baCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) := by
  rw [baCloseds_def, bundled_mem_iUbandVarGen_iff]
  rintro ⟨n, s, t⟩ hst
  have hbool : iUbandLang.SatisfiesEquation (BooleanIUband Bool) s t :=
    (Two.equivBooleanIUbandBool).satisfiesEquation_iff.mp (mem_finEqTheory_iff.mp hst)
  dsimp only
  refine satisfiesEquation_iff.mpr fun w ↦ BooleanIUband.ext ?_
  let v : Fin n → B := fun i ↦ (w i).ofBool
  have hw : w = fun i ↦ (⟨v i⟩ : BooleanIUband B) := funext fun _ ↦ rfl
  rw [hw]
  calc (s.realize (fun i ↦ (⟨v i⟩ : BooleanIUband B))).ofBool
      = (s.realize (fun i ↦ (⟨v i⟩ : BooleanIUband B))).ofBool ⊓
          (Finset.univ : Finset (Fin n → Bool)).sup (partialMinterm v Finset.univ) := by
          rw [sup_partialMinterm_eq_top, inf_top_eq]
    _ = Finset.univ.sup fun u ↦ (s.realize (fun i ↦ (⟨v i⟩ : BooleanIUband B))).ofBool ⊓
          partialMinterm v Finset.univ u := inf_finset_sup _ _ _
    _ = Finset.univ.sup fun u ↦ (t.realize (fun i ↦ (⟨v i⟩ : BooleanIUband B))).ofBool ⊓
          partialMinterm v Finset.univ u := by
        refine Finset.sup_congr rfl fun u _ ↦ ?_
        rw [realize_booleanIUband_inf_minterm, realize_booleanIUband_inf_minterm,
          satisfiesEquation_iff.mp hbool (fun i ↦ ⟨u i⟩)]
    _ = (t.realize (fun i ↦ (⟨v i⟩ : BooleanIUband B))).ofBool := by
        rw [← inf_finset_sup, sup_partialMinterm_eq_top, inf_top_eq]

/-- Construct a `BooleanAlgebra` structure on any right-bounded `MKAlgebra A`, with `⊔ := +`,
`⊓ := *`, `≤ := AddLE`, `⊤ := 1`, `⊥ := 0`, and `ᶜ := Compl.compl`. -/
@[instance_reducible] def MKAlgebra.toBooleanAlgebra (A : Type*) [IUband A] [MKAlgebra A]
    [IsRightBoundedIUband A] : BooleanAlgebra A :=
  let hone : ∀ z : A, oneAt z = 1 := fun z ↦ by
    rw [oneAt_def, add_one_of_isRightBoundedIUband]
  let hmul_comm : ∀ x y : A, x * y = y * x := fun x y ↦ by
    calc x * y = oneAt y * (x * y) := by rw [hone, one_mul]
      _ = oneAt x * (y * x) := HasLocalComm.oneAt_mul_mul_comm x y
      _ = y * x := by rw [hone, one_mul]
  let hadd_comm : ∀ x y : A, x + y = y + x := fun x y ↦ IMonoid.compl_injective <| by
    rw [IMonoid.compl_add, IMonoid.compl_add, hmul_comm]
  let hle_iff_mul : ∀ a b : A, AddLE a b ↔ a * b = a := fun a b ↦
    ⟨fun h ↦ by rw [← addLE_iff.mp h, HasLeftAbsorption.mul_add_self],
     fun h ↦ by rw [addLE_iff, hadd_comm, ← h, hmul_comm a b, add_mul_self_of_hasLeftAbsorption]⟩
  { sup := (· + ·), inf := (· * ·), le := AddLE, lt := fun a b ↦ AddLE a b ∧ ¬ AddLE b a,
    top := 1, bot := 0, compl := Compl.compl, sdiff := fun x y ↦ x * yᶜ, himp := fun x y ↦ y + xᶜ,
    le_refl := IUband.add_self,
    le_trans := fun _ _ _ hab hbc ↦ IsTrans.trans _ _ _ hab hbc,
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl,
    le_antisymm := fun a b hab hba ↦ @Std.Antisymm.antisymm A AddLE inferInstance a b hab hba,
    le_sup_left := fun a b ↦ by rw [addLE_iff, ← IMonoid.add_assoc, IUband.add_self],
    le_sup_right := fun a b ↦ by
      rw [addLE_iff, hadd_comm a b, ← IMonoid.add_assoc, IUband.add_self],
    sup_le := fun a b c hac hbc ↦ by rw [addLE_iff] at hac hbc ⊢; rw [IMonoid.add_assoc, hbc, hac],
    inf_le_left := fun a b ↦ by rw [addLE_iff, hadd_comm, add_mul_self_of_hasLeftAbsorption],
    inf_le_right := fun a b ↦ by
      rw [addLE_iff, hadd_comm, hmul_comm a b, add_mul_self_of_hasLeftAbsorption],
    le_inf := fun a b c hab hac ↦ by rw [hle_iff_mul] at hab hac ⊢; rw [← mul_assoc, hab, hac],
    le_sup_inf := fun x y z ↦ by
      change AddLE ((x + y) * (x + z)) (x + y * z)
      rw [← add_mul_of_leftDistributive]; exact IUband.add_self _,
    inf_compl_le_bot := fun x ↦ by
      change AddLE (x * xᶜ) 0
      have hx : x * xᶜ = 0 := by
        rw [← botAt_def, ← zeroAt_eq_botAt_of_isLocallyComplemented, zeroAt_def,
          IsRightBoundedIUband.mul_zero]
      rw [addLE_iff, hx, IMonoid.zero_add],
    top_le_sup_compl := fun x ↦ by
      change AddLE 1 (x + xᶜ)
      have hx : x + xᶜ = 1 := by
        rw [← topAt_def, ← IsLocallyComplemented.oneAt_eq_topAt, hone]
      rw [addLE_iff, hx, IUband.add_self],
    le_top := fun a ↦ by rw [addLE_iff, add_one_of_isRightBoundedIUband],
    bot_le := fun a ↦ IMonoid.zero_addLE a,
    sdiff_eq := fun _ _ ↦ rfl, himp_eq := fun _ _ ↦ rfl }

/-- Canonical `iUbandLang`-isomorphism from a right-bounded `MKAlgebra A` to `BooleanIUband A`
equipped with `MKAlgebra.toBooleanAlgebra A`. -/
def MKAlgebra.equivBooleanIUband (A : Type*) [IUband A] [MKAlgebra A] [IsRightBoundedIUband A] :
    @Language.Equiv iUbandLang A (BooleanIUband A) inferInstance
      (@instStructureIMonoid (BooleanIUband A)
        (@BooleanIUband.instIUband A (MKAlgebra.toBooleanAlgebra A)).toIMonoid) := by
  let _ : BooleanAlgebra A := MKAlgebra.toBooleanAlgebra A
  exact IMonoid.mkEquiv (BooleanIUband.equivBool A).symm (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl)

section ToBooleanAlgebraSimp
variable {A : Type*} [IUband A] [MKAlgebra A] [IsRightBoundedIUband A]
/-- Supremum in `MKAlgebra.toBooleanAlgebra A` is `+`. -/
@[simp] theorem MKAlgebra.toBooleanAlgebra_sup (x y : A) :
    @Max.max A (MKAlgebra.toBooleanAlgebra A).toMax x y = x + y := by rfl
/-- Infimum in `MKAlgebra.toBooleanAlgebra A` is `*`. -/
@[simp] theorem MKAlgebra.toBooleanAlgebra_inf (x y : A) :
    @Min.min A (MKAlgebra.toBooleanAlgebra A).toMin x y = x * y := by rfl
/-- Order in `MKAlgebra.toBooleanAlgebra A` is `AddLE`. -/
@[simp] theorem MKAlgebra.toBooleanAlgebra_le (x y : A) :
    @LE.le A (MKAlgebra.toBooleanAlgebra A).toLE x y ↔ AddLE x y := by rfl
/-- Top element in `MKAlgebra.toBooleanAlgebra A` is `1`. -/
@[simp] theorem MKAlgebra.toBooleanAlgebra_top :
    @Top.top A (MKAlgebra.toBooleanAlgebra A).toTop = (1 : A) := by rfl
/-- Bottom element in `MKAlgebra.toBooleanAlgebra A` is `0`. -/
@[simp] theorem MKAlgebra.toBooleanAlgebra_bot :
    @Bot.bot A (MKAlgebra.toBooleanAlgebra A).toBot = (0 : A) := by rfl
/-- Complement in `MKAlgebra.toBooleanAlgebra A` is `ᶜ`. -/
@[simp] theorem MKAlgebra.toBooleanAlgebra_compl (x : A) :
    @Compl.compl A (MKAlgebra.toBooleanAlgebra A).toCompl x = xᶜ := by rfl
@[simp] theorem MKAlgebra.equivBooleanIUband_apply (x : A) :
    MKAlgebra.equivBooleanIUband A x = ⟨x⟩ := by rfl
@[simp] theorem MKAlgebra.equivBooleanIUband_symm_apply (x : BooleanIUband A) :
    @Language.Equiv.symm iUbandLang A (BooleanIUband A) inferInstance
      (@instStructureIMonoid (BooleanIUband A)
        (@BooleanIUband.instIUband A (MKAlgebra.toBooleanAlgebra A)).toIMonoid)
      (MKAlgebra.equivBooleanIUband A) x = x.ofBool := by rfl
end ToBooleanAlgebraSimp

/-- Six-way equivalence (together with membership in `baCloseds` and all dual equational forms)
characterizing when an `MKAlgebra A` is a Boolean algebra. -/
theorem MKAlgebra.booleanAlgebra_tfae (A : Type u) [IUband A] [MKAlgebra A] :
    List.TFAE
      [∃ ba : BooleanAlgebra A, Nonempty
          (@Language.Equiv iUbandLang A (BooleanIUband A) inferInstance
            (@instStructureIMonoid (BooleanIUband A) (@BooleanIUband.instIUband A ba).toIMonoid)),
       Bundled.of (c := iUbandLang.Structure) A ∈
         (baCloseds.{u} : Set (Bundled.{u} iUbandLang.Structure)),
       ∀ x y : A, x * y = y * x,
       IsRightDistributiveIUband A,
       ∀ x y z : A, x * y + z = (x + z) * (y + z),
       IsRightBoundedIUband A,
       ∀ x : A, x + 1 = 1,
       ∀ x : A, x * xᶜ = 0,
       ∀ x : A, x + xᶜ = 1,
       HasRightAbsorption A,
       ∀ x y : A, x * y + x = x] := by
  tfae_have 1 → 2 := fun ⟨ba, ⟨e⟩⟩ ↦ by
    let _ : BooleanAlgebra A := ba
    exact baCloseds.2 ▸ mem_classHSP_of_equiv
      (baCloseds.2.symm ▸ bundled_booleanIUband_mem_baCloseds A)
      (e.symm : (Bundled.of (c := iUbandLang.Structure) (BooleanIUband A)) ≃[iUbandLang]
        Bundled.of (c := iUbandLang.Structure) A)
  tfae_have 2 → 3 := fun hba x y ↦ by
    have heq : (⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩ :
        iUbandLang.FinEquation) ∈ iUbandLang.finEqTheory Two :=
      satisfiesEquation_iff.mpr fun v ↦ mul_comm (v 0) (v 1)
    have hsat := (bundled_mem_iUbandVarGen_iff Two A).mp hba _ heq
    simpa only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using satisfiesEquation_iff.mp hsat ![x, y]
  tfae_have 3 → 4 := fun hcomm ↦ ⟨fun x y z ↦ by
    rw [hcomm (x + y) z, IsLeftDistributiveIUband.mul_add, hcomm z x, hcomm z y]⟩
  tfae_have 4 ↔ 5 := isRightDistributiveIUband_iff_dual
  tfae_have 4 → 6 := fun hrd ↦ ⟨fun a ↦ (Eq.symm <| by
    calc (0 : A) = 1 * 0 := (one_mul 0).symm
      _ = (1 + a) * 0 := by rw [one_add_of_isLeftBoundedIUband a]
      _ = 1 * 0 + a * 0 := @IsRightDistributiveIUband.add_mul A _ hrd 1 a 0
      _ = a * 0 := by rw [one_mul, IMonoid.zero_add])⟩
  tfae_have 6 ↔ 7 := isRightBoundedIUband_iff_dual
  tfae_have 6 ↔ 8 := by
    refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
    · rw [← botAt_def, ← zeroAt_eq_botAt_of_isLocallyComplemented, zeroAt_def,
        @IsRightBoundedIUband.mul_zero A _ h]
    · rw [← zeroAt_def, zeroAt_eq_botAt_of_isLocallyComplemented, botAt_def, h]
  tfae_have 8 ↔ 9 :=
    ⟨fun h x ↦ IMonoid.compl_injective <| by
        rw [IMonoid.compl_add, IMonoid.compl_one, ← h xᶜ, IMonoid.compl_compl],
     fun h x ↦ IMonoid.compl_injective <| by
        rw [IMonoid.compl_mul, IMonoid.compl_zero, ← h xᶜ, IMonoid.compl_compl]⟩
  tfae_have 6 → 10 := fun hrb ↦ ⟨fun a b ↦ by
    calc (a + b) * a
        = a * a + aᶜ * b * a := IsRightParadistributive.add_mul_eq_mul_add_compl_mul a b a
      _ = a + aᶜ * b * (aᶜ)ᶜ := by rw [IsBand.mul_self, IMonoid.compl_compl]
      _ = a + zeroAt (aᶜ * b) := by rw [HasDramaticConjugation.mul_mul_compl]
      _ = a := by rw [zeroAt_def, @IsRightBoundedIUband.mul_zero A _ hrb, IMonoid.add_zero]⟩
  tfae_have 10 ↔ 11 := hasRightAbsorption_iff_dual
  tfae_have 10 → 6 := fun hra ↦ ⟨fun a ↦ by
    calc a * 0 = (0 + a) * 0 := by rw [IMonoid.zero_add]
      _ = 0 := @HasRightAbsorption.add_mul_self A _ hra 0 a⟩
  tfae_have 6 → 1 := fun hrb ↦ by
    let _ : IsRightBoundedIUband A := hrb
    exact ⟨MKAlgebra.toBooleanAlgebra A, ⟨MKAlgebra.equivBooleanIUband A⟩⟩
  tfae_finish

/-- A bundled `iUbandLang`-structure `B` belongs to `baCloseds` iff `B` is isomorphic to
`BooleanIUband B` for some `BooleanAlgebra` structure on `B`. -/
theorem mem_baCloseds_iff_booleanAlgebra {B : Bundled.{w} iUbandLang.Structure} :
    B ∈ (baCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ↔
      ∃ ba : BooleanAlgebra B, Nonempty
        (@Language.Equiv iUbandLang B (BooleanIUband B) B.str
          (@instStructureIMonoid (BooleanIUband B)
            (@BooleanIUband.instIUband B ba).toIMonoid)) := by
  rcases B with ⟨A, str⟩
  change Bundled.mk A str ∈ (baCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) ↔
    ∃ ba : BooleanAlgebra A, Nonempty
      (@Language.Equiv iUbandLang A (BooleanIUband A) str
        (@instStructureIMonoid (BooleanIUband A) (@BooleanIUband.instIUband A ba).toIMonoid))
  refine ⟨fun hba ↦ ?_, fun ⟨ba, ⟨e⟩⟩ ↦ ?_⟩
  · have hmk : Bundled.mk A str ∈ (mkCloseds.{w} : Set _) := baCloseds_le_mkCloseds hba
    have hmem := (mem_mkCloseds_iff (B := Bundled.mk A str)).mp hmk
    dsimp only at hmem
    obtain ⟨inst, instMK, hstr⟩ := hmem
    let _ : IUband A := inst
    let _ : MKAlgebra A := instMK
    have hba' : @Bundled.of iUbandLang.Structure A
        (@instStructureIMonoid A inst.toIMonoid) ∈
        (baCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) := by
      simpa only [Bundled.of, hstr] using hba
    obtain ⟨ba, ⟨e⟩⟩ := ((@MKAlgebra.booleanAlgebra_tfae A inst instMK).out 1 2).mpr hba'
    exact ⟨ba, ⟨hstr ▸ e⟩⟩
  · let _ : BooleanAlgebra A := ba
    exact baCloseds.2 ▸ mem_classHSP_of_equiv
      (baCloseds.2.symm ▸ bundled_booleanIUband_mem_baCloseds A)
      (e.symm : (Bundled.of (c := iUbandLang.Structure) (BooleanIUband A)) ≃[iUbandLang]
        Bundled.mk A str)

end BooleanCharacterization

/-! ### Absorption Order, Quasi-Identities Below Local Zeros, and Involution Fixed Points -/

/-- In any `IMonoid` satisfying left-absorption, `AddLE a b` (`a + b = b`) implies `a * b = a`. -/
theorem mul_eq_left_of_addLE {A : Type*} [IMonoid A] [HasLeftAbsorption A] {a b : A}
    (h : AddLE a b) : a * b = a := by
  rw [← addLE_iff.mp h, HasLeftAbsorption.mul_add_self]

/-- Counterexample in `M3` showing that `a * b = a` does not imply `AddLE a b`:
`eps * 0 = eps` and `eps * 1 = eps`, while `¬ AddLE eps 0` and `¬ AddLE eps 1`. -/
theorem m3_eps_mul_and_not_addLE :
    M3.eps * 0 = M3.eps ∧ ¬ AddLE M3.eps 0 ∧ M3.eps * 1 = M3.eps ∧ ¬ AddLE M3.eps 1 := by
  simp only [addLE_iff]; decide

/-- In any `MKAlgebra`, if `AddLE x (zeroAt y)`, then `x = zeroAt x`. -/
theorem eq_zeroAt_of_addLE_zeroAt {A : Type*} [IUband A] [MKAlgebra A] {x y : A}
    (h : AddLE x (zeroAt y)) : x = zeroAt x := by
  have hx : x * zeroAt y = x := mul_eq_left_of_addLE h
  calc x = x * zeroAt y := hx.symm
    _ = x * zeroAt (zeroAt y) := by rw [zeroAt_zeroAt]
    _ = (x * zeroAt y) * 0 := by rw [zeroAt_def (zeroAt y), ← mul_assoc]
    _ = zeroAt x := by rw [hx, zeroAt_def]

/-- In any `MKAlgebra`, if `AddLE x xᶜ`, then `x = zeroAt x`. -/
theorem eq_zeroAt_of_addLE_compl {A : Type*} [IUband A] [MKAlgebra A] {x : A}
    (h : AddLE x xᶜ) : x = zeroAt x := by
  calc x = x * xᶜ := (mul_eq_left_of_addLE h).symm
    _ = zeroAt x := by rw [← botAt_def, ← zeroAt_eq_botAt_of_isLocallyComplemented]

section ComplFixedPoints

/-- In any locally complemented `IUband`, any involution fixed point `e = eᶜ` satisfies
`e = oneAt e`. -/
theorem eq_oneAt_of_eq_compl {A : Type*} [IUband A] [IsLocallyComplemented A] {e : A}
    (he : e = eᶜ) : e = oneAt e := by
  calc e = e + e := (IUband.add_self e).symm
    _ = topAt e := by rw [topAt_def, ← he]
    _ = oneAt e := (IsLocallyComplemented.oneAt_eq_topAt e).symm

/-- In any locally complemented `IUband`, any involution fixed point `e = eᶜ` satisfies
`e = zeroAt e`. -/
theorem eq_zeroAt_of_eq_compl {A : Type*} [IUband A] [IsLocallyComplemented A] {e : A}
    (he : e = eᶜ) : e = zeroAt e := by
  calc e = eᶜ := he
    _ = (oneAt e)ᶜ := by rw [← eq_oneAt_of_eq_compl he]
    _ = zeroAt e := by rw [compl_oneAt, ← he]

/-- In any left-bounded, locally complemented `IUband`, any involution fixed point `e = eᶜ` is a
left multiplicative zero (`e * x = e`). -/
theorem mul_eq_left_of_eq_compl {A : Type*} [IUband A] [IsLeftBoundedIUband A]
    [IsLocallyComplemented A] {e : A} (he : e = eᶜ) (x : A) : e * x = e := by
  calc e * x = (e * 0) * x := by rw [← zeroAt_def, ← eq_zeroAt_of_eq_compl he]
    _ = e * (0 * x) := mul_assoc e 0 x
    _ = e := by rw [IsLeftBoundedIUband.zero_mul, ← zeroAt_def, ← eq_zeroAt_of_eq_compl he]

/-- In any left-bounded, locally complemented `IUband`, any involution fixed point `e = eᶜ` is a
left additive absorbing element (`e + x = e`). -/
theorem add_eq_left_of_eq_compl {A : Type*} [IUband A] [IsLeftBoundedIUband A]
    [IsLocallyComplemented A] {e : A} (he : e = eᶜ) (x : A) : e + x = e := by
  calc e + x = (e + 1) + x := by rw [← oneAt_def, ← eq_oneAt_of_eq_compl he]
    _ = e + (1 + x) := IMonoid.add_assoc e 1 x
    _ = e := by rw [one_add_of_isLeftBoundedIUband, ← oneAt_def, ← eq_oneAt_of_eq_compl he]

/-- In any left-bounded, locally complemented `IUband` with local-unit commutativity, every local
zero lies below any involution fixed point `e = eᶜ` (`AddLE (zeroAt x) e`). -/
theorem zeroAt_addLE_of_eq_compl {A : Type*} [IUband A] [IsLeftBoundedIUband A]
    [IsLocallyComplemented A] [HasLocalUnitComm A] {e : A} (he : e = eᶜ) (x : A) :
    AddLE (zeroAt x) e := by
  rw [addLE_iff]
  calc zeroAt x + e = zeroAt x + zeroAt e := by rw [← eq_zeroAt_of_eq_compl he]
    _ = zeroAt e + zeroAt x := zeroAt_add_comm_of_hasLocalUnitComm x e
    _ = e + zeroAt x := by rw [← eq_zeroAt_of_eq_compl he]
    _ = e := add_eq_left_of_eq_compl he (zeroAt x)

/-- Uniqueness of involution fixed points in any left-bounded, locally complemented `IUband` with
local-unit commutativity: if `e = eᶜ` and `f = fᶜ`, then `e = f`. -/
theorem eq_of_eq_compl {A : Type*} [IUband A] [IsLeftBoundedIUband A] [IsLocallyComplemented A]
    [HasLocalUnitComm A] {e f : A} (he : e = eᶜ) (hf : f = fᶜ) : e = f := by
  calc e = e * f := (mul_eq_left_of_eq_compl he f).symm
    _ = oneAt e * oneAt f := by rw [← eq_oneAt_of_eq_compl he, ← eq_oneAt_of_eq_compl hf]
    _ = oneAt f * oneAt e := HasLocalUnitComm.oneAt_mul_comm e f
    _ = f * e := by rw [← eq_oneAt_of_eq_compl hf, ← eq_oneAt_of_eq_compl he]
    _ = f := mul_eq_left_of_eq_compl hf e

/-- Combined summary of involution fixed-point properties on any left-bounded, locally complemented
`IUband` with local-unit commutativity. -/
theorem compl_fixedPoint_properties {A : Type*} [IUband A] [IsLeftBoundedIUband A]
    [IsLocallyComplemented A] [HasLocalUnitComm A] {e : A} (he : e = eᶜ) :
    e = zeroAt e ∧ e = oneAt e ∧ (∀ x : A, AddLE (zeroAt x) e) ∧
      (∀ x : A, e * x = e) ∧ (∀ x : A, e + x = e) :=
  ⟨eq_zeroAt_of_eq_compl he, eq_oneAt_of_eq_compl he, zeroAt_addLE_of_eq_compl he,
   mul_eq_left_of_eq_compl he, add_eq_left_of_eq_compl he⟩

end ComplFixedPoints

/-! ### Triviality at `1 = 0`, Subclassicality of `MK`, and Uniqueness of `M3` -/

/-- An `MKAlgebra A` is trivial (`Subsingleton A`) if and only if `(1 : A) = 0`. -/
theorem MKAlgebra.subsingleton_iff_one_eq_zero {A : Type*} [IUband A] [MKAlgebra A] :
    Subsingleton A ↔ (1 : A) = 0 := by
  refine ⟨fun h ↦ h.elim 1 0, fun h10 ↦ ?_⟩
  have h1c : (1 : A) = (1 : A)ᶜ := by rw [IMonoid.compl_one, h10]
  have hrb : IsRightBoundedIUband A := isRightBoundedIUband_iff_dual.mpr fun a ↦ by
    have ha0 : a = zeroAt a := by rw [zeroAt_def, ← h10, mul_one]
    have hle := addLE_iff.mp (zeroAt_addLE_of_eq_compl h1c a)
    rwa [← ha0] at hle
  exact ⟨fun x y ↦ by
    have hx : x = 0 := by rw [← mul_one x, h10, @IsRightBoundedIUband.mul_zero A _ hrb]
    have hy : y = 0 := by rw [← mul_one y, h10, @IsRightBoundedIUband.mul_zero A _ hrb]
    exact hx.trans hy.symm⟩

/-- The variety `mkCloseds` of McCarthy–Konikowska algebras is a subclassical variety. -/
theorem isSubclassicalVariety_mkCloseds : IsSubclassicalVariety mkCloseds.{w} :=
  ⟨mkCloseds_le_iUbandCloseds, fun B hB hnt ↦ by
    let inst : IUband B := @IUband.ofStructure B B.str (mkCloseds_le_iUbandCloseds hB)
    let instMK : @MKAlgebra B inst := mkAlgebra_ofStructure B hB
    rw [@isSubclassicalIUband_iff_one_ne_zero B inst]
    intro h10
    obtain ⟨x, y, hxy⟩ := hnt
    exact hxy (((@MKAlgebra.subsingleton_iff_one_eq_zero B inst instMK).mpr h10).elim x y)⟩

/-- `WK` is not an `MKAlgebra` (it is right-distributive, yet `eps + epsᶜ = eps ≠ 1`). -/
theorem not_mkAlgebra_wk : ¬ MKAlgebra WK := fun hmk ↦ by
  let _ : MKAlgebra WK := hmk
  have h1 : ∀ x : WK, x + xᶜ = 1 :=
    ((MKAlgebra.booleanAlgebra_tfae WK).out 4 9).mp (inferInstance : IsRightDistributiveIUband WK)
  exact absurd (h1 .eps) (by decide)

/-- `SK` is not an `MKAlgebra` (it is right-distributive, yet `eps + epsᶜ = eps ≠ 1`). -/
theorem not_mkAlgebra_sk : ¬ MKAlgebra SK := fun hmk ↦ by
  let _ : MKAlgebra SK := hmk
  have h1 : ∀ x : SK, x + xᶜ = 1 :=
    ((MKAlgebra.booleanAlgebra_tfae SK).out 4 9).mp (inferInstance : IsRightDistributiveIUband SK)
  exact absurd (h1 .eps) (by decide)

/-- `M3Op` is not an `MKAlgebra` (it is right-distributive, yet `eps + epsᶜ = eps ≠ 1`). -/
theorem not_mkAlgebra_m3Op : ¬ MKAlgebra M3Op := fun hmk ↦ by
  let _ : MKAlgebra M3Op := hmk
  have h1 : ∀ x : M3Op, x + xᶜ = 1 := ((MKAlgebra.booleanAlgebra_tfae M3Op).out 4 9).mp
    (inferInstance : IsRightDistributiveIUband M3Op)
  exact absurd (h1 .eps) (by decide)

/-- `M3` is the unique three-element `MKAlgebra` up to `iUbandLang`-isomorphism. -/
theorem MKAlgebra.card_eq_three_iff_equiv_m3 {A : Type*} [IUband A] [MKAlgebra A] :
    Nat.card A = 3 ↔ Nonempty (A ≃[iUbandLang] M3) := by
  refine ⟨fun hcard ↦ ?_, fun ⟨e⟩ ↦ (Nat.card_congr e.toEquiv).trans M3.natCard_eq⟩
  have hfin : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have h10 : (1 : A) ≠ 0 := fun h ↦ by
    obtain ⟨x, y, hxy⟩ := hnt
    exact hxy ((MKAlgebra.subsingleton_iff_one_eq_zero.mpr h).elim x y)
  have hsc : IsSubclassicalIUband A := isSubclassicalIUband_iff_one_ne_zero.mpr h10
  rcases (isSubclassicalIUband_iff_equiv_wk_or_sk_or_m3_or_m3Op_of_card_eq_three hcard).mp hsc with
    h | h | h | h
  · obtain ⟨e⟩ := h; exact absurd (MKAlgebra.of_equiv e) not_mkAlgebra_wk
  · obtain ⟨e⟩ := h; exact absurd (MKAlgebra.of_equiv e) not_mkAlgebra_sk
  · exact h
  · obtain ⟨e⟩ := h; exact absurd (MKAlgebra.of_equiv e) not_mkAlgebra_m3Op

/-- Finite-type specialization of `MKAlgebra.card_eq_three_iff_equiv_m3`. -/
theorem MKAlgebra.fintype_card_eq_three_iff_equiv_m3 {A : Type*} [IUband A] [MKAlgebra A]
    [Fintype A] : Fintype.card A = 3 ↔ Nonempty (A ≃[iUbandLang] M3) := by
  rw [← Nat.card_eq_fintype_card, MKAlgebra.card_eq_three_iff_equiv_m3]

end Papers.arxiv_2503_10816
