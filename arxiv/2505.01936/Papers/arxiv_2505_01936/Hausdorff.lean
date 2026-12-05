module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown, Ricardo Suárez, "Algebraic
   structures arising from the finite condensation on linear orders", arXiv:2505.01936,
   https://arxiv.org/abs/2505.01936, DOI: https://doi.org/10.1007/s11083-026-09738-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01936.Condensation
public import Papers.arxiv_2505_01936.VeryDiscrete

import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Transfinite Iterated Finite Condensations and Hausdorff's Theorem

This module constructs transfinite iterated finite condensations `iterCondensationSetoid L α`
for ordinals `α : Ordinal.{0}`, proves that every `~_α`-equivalence class (`α < ω₁`) of a
countable linear order belongs to `VD_α`, establishes stabilization below `ω₁`, and completes the
proof of Hausdorff's characterization of countable scattered linear orders (`IsScattered L ↔
IsVeryDiscrete L`).

## Main declarations

- `condenseStep`, `condenseStep_def`, `condenseStep_iff`, `instIsCondensationCondenseStep`,
  `condenseStep_le`, `condenseQuot_condenseStep_orderIso`: one-step pullback of
  `finiteCondensationSetoid` along `CondensationQuot.mk r`.
- `iterCondensationStep`, `iterCondensation`, `iterCondensationSetoid`,
  `iterCondensationSetoid_def`, `instIsCondensationIterCondensationSetoid`,
  `IterCondensationQuot`, `iterCondensationMap`, `iterCondensationMap_def`,
  `iterCondensationMap_apply`, `iterCondensationMap_surjective`, `iterCondensationMap_eq_iff`,
  `iterCondensationSetoid_zero_iff`, `iterCondensationSetoid_add_one_iff`,
  `iterCondensationSetoid_mono`, `iterCondensationSetoid_limit_iff`,
  `iterCondensationQuot_add_one_orderIso`: transfinite iterated finite condensations via
  `wellFounded_lt.fix`.
- `isVeryDiscreteAt_iterCondensationClass`: for countable `L` and `α < ω₁`, each
  `iterCondensationSetoid L α`-class belongs to `VD_α`.
- `exists_lt_omega_one_iterCondensation_stabilizes`,
  `denselyOrdered_iterCondensationQuot_of_stabilizes`,
  `subsingleton_iterCondensationQuot_of_isScattered`: stabilization below `ω₁` and collapse of
  iterated quotients for countable scattered linear orders.
- `IsScattered.isVeryDiscrete`, `hausdorff_scattered_iff_veryDiscrete`,
  `hausdorff_veryDiscrete_iff_scattered_and_countable`,
  `orderTypeIsScattered_iff_orderTypeIsVeryDiscrete`,
  `orderTypeIsVeryDiscrete_iff_orderTypeIsScattered_and_countable`: Hausdorff's theorem.

## Source correspondence

- `linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`, §3):
  - `\label{Hausdorff's theorem}` (L208–223): `IsScattered.isVeryDiscrete`,
    `hausdorff_scattered_iff_veryDiscrete`,
    `hausdorff_veryDiscrete_iff_scattered_and_countable`,
    `orderTypeIsScattered_iff_orderTypeIsVeryDiscrete`,
    `orderTypeIsVeryDiscrete_iff_orderTypeIsScattered_and_countable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01936

universe u

section IteratedCondensation

/-- One-step condensation obtained by pulling back `finiteCondensationSetoid` on
`CondensationQuot L r` along `CondensationQuot.mk r`. -/
noncomputable def condenseStep {L : Type*} [LinearOrder L] (r : Setoid L)
    [IsCondensation r] : Setoid L where
  r x y := (finiteCondensationSetoid (CondensationQuot L r)).r
    (CondensationQuot.mk r x) (CondensationQuot.mk r y)
  iseqv := (finiteCondensationSetoid (CondensationQuot L r)).iseqv.comap (CondensationQuot.mk r)

/-- Definitional characterization of `condenseStep`. -/
theorem condenseStep_def {L : Type*} [LinearOrder L] (r : Setoid L) [IsCondensation r]
    (x y : L) :
    (condenseStep r).r x y ↔
      (finiteCondensationSetoid (CondensationQuot L r)).r
        (CondensationQuot.mk r x) (CondensationQuot.mk r y) := Iff.rfl

/-- Two elements `x, y : L` are related by `condenseStep r` iff their `r`-classes are related by
`finiteCondensationSetoid` in `CondensationQuot L r`. -/
@[simp, grind =]
theorem condenseStep_iff {L : Type*} [LinearOrder L] (r : Setoid L) [IsCondensation r]
    {x y : L} :
    (condenseStep r).r x y ↔
      (finiteCondensationSetoid (CondensationQuot L r)).r
        (CondensationQuot.mk r x) (CondensationQuot.mk r y) := Iff.rfl

/-- The one-step pullback `condenseStep r` is again a condensation on `L`. -/
instance instIsCondensationCondenseStep {L : Type*} [LinearOrder L] (r : Setoid L)
    [IsCondensation r] : IsCondensation (condenseStep r) where
  ordConnected x := by
    refine ⟨fun a ha b hb z hz ↦ ?_⟩
    rw [Set.mem_ofPred_eq, condenseStep_iff] at ha hb ⊢
    have hlo : CondensationQuot.mk r a ≤ CondensationQuot.mk r z := by
      rw [← condensationMap_apply a, ← condensationMap_apply z]
      exact (condensationMap L r).monotone hz.1
    have hhi : CondensationQuot.mk r z ≤ CondensationQuot.mk r b := by
      rw [← condensationMap_apply z, ← condensationMap_apply b]
      exact (condensationMap L r).monotone hz.2
    exact (IsCondensation.ordConnected (r := finiteCondensationSetoid (CondensationQuot L r))
      (CondensationQuot.mk r x)).out ha hb ⟨hlo, hhi⟩

/-- `condenseStep r` coarsens `r`. -/
theorem condenseStep_le {L : Type*} [LinearOrder L] (r : Setoid L) [IsCondensation r]
    {x y : L} (h : r.r x y) : (condenseStep r).r x y := by
  rw [condenseStep_iff, CondensationQuot.sound h]

/-- The quotient by `condenseStep r` is order-isomorphic to the finite condensation of
`CondensationQuot L r`. -/
theorem condenseQuot_condenseStep_orderIso {L : Type*} [LinearOrder L] (r : Setoid L)
    [IsCondensation r] :
    Nonempty (CondensationQuot L (condenseStep r) ≃o
      FiniteCondensationQuot (CondensationQuot L r)) := by
  let f : CondensationQuot L (condenseStep r) → FiniteCondensationQuot (CondensationQuot L r) :=
    CondensationQuot.lift
      (fun x ↦ finiteCondensationMap (CondensationQuot L r) (CondensationQuot.mk r x))
      (fun _ _ hxy ↦ by
        rw [finiteCondensationMap_apply, finiteCondensationMap_apply]
        exact CondensationQuot.sound ((condenseStep_iff r).mp hxy))
  let g : FiniteCondensationQuot (CondensationQuot L r) → CondensationQuot L (condenseStep r) :=
    CondensationQuot.lift (fun u ↦ CondensationQuot.mk (condenseStep r) u.out)
      (fun u v huv ↦ CondensationQuot.sound (by
        rw [condenseStep_iff, CondensationQuot.mk_out, CondensationQuot.mk_out]; exact huv))
  have hfg : ∀ q, f (g q) = q := fun q ↦ by
    induction q using CondensationQuot.ind with | h u =>
    dsimp only [f, g]
    rw [CondensationQuot.lift_mk, CondensationQuot.lift_mk, CondensationQuot.mk_out,
      finiteCondensationMap_apply]
  have hgf : ∀ p, g (f p) = p := fun p ↦ by
    induction p using CondensationQuot.ind with | h x =>
    dsimp only [f, g]
    rw [CondensationQuot.lift_mk, finiteCondensationMap_apply, CondensationQuot.lift_mk]
    exact CondensationQuot.sound (by rw [condenseStep_iff, CondensationQuot.mk_out])
  have hf_mono : Monotone f := fun p₁ p₂ hp ↦ by
    induction p₁ using CondensationQuot.ind with | h x =>
    induction p₂ using CondensationQuot.ind with | h y =>
    dsimp only [f]
    rw [CondensationQuot.lift_mk, CondensationQuot.lift_mk]
    rw [← condensationMap_apply x, ← condensationMap_apply y, condensationMap_le_iff] at hp
    rcases hp with hxy | hlt
    · rw [finiteCondensationMap_apply, finiteCondensationMap_apply]
      exact le_of_eq (CondensationQuot.sound ((condenseStep_iff r).mp hxy))
    · have hle : CondensationQuot.mk r x ≤ CondensationQuot.mk r y := by
        rw [← condensationMap_apply x, ← condensationMap_apply y]
        exact (condensationMap L r).monotone
          (hlt x ((condenseStep r).refl x) y ((condenseStep r).refl y)).le
      exact (finiteCondensationMap _).monotone hle
  have hg_mono : Monotone g := fun q₁ q₂ hq ↦ by
    induction q₁ using CondensationQuot.ind with | h u =>
    induction q₂ using CondensationQuot.ind with | h v =>
    dsimp only [g]
    rw [CondensationQuot.lift_mk, CondensationQuot.lift_mk]
    rw [← finiteCondensationMap_apply u, ← finiteCondensationMap_apply v,
      finiteCondensationMap_def, condensationMap_le_iff] at hq
    rcases hq with huv | hlt
    · exact le_of_eq (CondensationQuot.sound (by
        rw [condenseStep_iff, CondensationQuot.mk_out, CondensationQuot.mk_out]; exact huv))
    · have huv : u < v :=
        hlt u ((finiteCondensationSetoid _).refl u) v ((finiteCondensationSetoid _).refl v)
      have hout : u.out < v.out := by
        rw [← CondensationQuot.mk_out u, ← CondensationQuot.mk_out v,
          ← condensationMap_apply u.out, ← condensationMap_apply v.out,
          condensationMap_lt_iff] at huv
        exact huv u.out (r.refl _) v.out (r.refl _)
      rw [← condensationMap_apply u.out, ← condensationMap_apply v.out]
      exact (condensationMap L (condenseStep r)).monotone hout.le
  exact ⟨⟨⟨f, g, hgf, hfg⟩, fun {a b} ↦
    ⟨fun h ↦ by simpa [hgf] using hg_mono h, fun h ↦ hf_mono h⟩⟩⟩

private lemma condenseStep_congr {L : Type*} [LinearOrder L] {r₁ r₂ : Setoid L}
    {inst₁ : IsCondensation r₁} {inst₂ : IsCondensation r₂} (h : r₁ = r₂) :
    @condenseStep L _ r₁ inst₁ = @condenseStep L _ r₂ inst₂ := by
  subst h; cases Subsingleton.elim inst₁ inst₂; rfl

/-- Transfinite recursion step operator defining the iterated finite condensations on `L`. -/
noncomputable def iterCondensationStep (L : Type*) [LinearOrder L] (α : Ordinal.{0})
    (rec : ∀ β < α, { r : Setoid L // IsCondensation r }) :
    { r : Setoid L // IsCondensation r } :=
  let botCond : { r : Setoid L // IsCondensation r } :=
    ⟨⊥, ⟨fun x ↦ ⟨fun a ha b hb _ hz ↦ by
      have hxa : x = a := ha; have hxb : x = b := hb; subst hxa hxb
      exact (le_antisymm hz.2 hz.1).symm⟩⟩⟩
  @dite _ (α = 0) (Classical.propDecidable _) (fun _ ↦ botCond) fun h0 ↦
    @dite _ (Order.IsSuccLimit α) (Classical.propDecidable _)
      (fun hlim ↦
        @dite _ (∀ ⦃β₁ : Ordinal.{0}⦄ (hβ₁ : β₁ < α) ⦃β₂ : Ordinal.{0}⦄ (hβ₂ : β₂ < α),
            β₁ ≤ β₂ → ∀ x y : L, (rec β₁ hβ₁).1.r x y → (rec β₂ hβ₂).1.r x y)
          (Classical.propDecidable _)
          (fun hmono ↦
            let r : Setoid L :=
              { r := fun x y ↦ ∃ β, ∃ hβ : β < α, (rec β hβ).1.r x y
                iseqv :=
                  ⟨fun x ↦ ⟨0, hlim.bot_lt, (rec 0 hlim.bot_lt).1.refl x⟩,
                   fun ⟨β, hβ, hxy⟩ ↦ ⟨β, hβ, (rec β hβ).1.symm hxy⟩,
                   fun ⟨β₁, hβ₁, hxy⟩ ⟨β₂, hβ₂, hyz⟩ ↦
                     ⟨max β₁ β₂, max_lt hβ₁ hβ₂, (rec _ (max_lt hβ₁ hβ₂)).1.trans
                       (hmono hβ₁ (max_lt hβ₁ hβ₂) (le_max_left _ _) _ _ hxy)
                       (hmono hβ₂ (max_lt hβ₁ hβ₂) (le_max_right _ _) _ _ hyz)⟩⟩ }
            ⟨r, ⟨fun x ↦ ⟨fun a ⟨β₁, hβ₁, hxa⟩ b ⟨β₂, hβ₂, hxb⟩ _ hz ↦
              ⟨max β₁ β₂, max_lt hβ₁ hβ₂,
                (@IsCondensation.ordConnected _ _ _
                  (rec (max β₁ β₂) (max_lt hβ₁ hβ₂)).2 x).out
                  (hmono hβ₁ (max_lt hβ₁ hβ₂) (le_max_left _ _) _ _ hxa)
                  (hmono hβ₂ (max_lt hβ₁ hβ₂) (le_max_right _ _) _ _ hxb) hz⟩⟩⟩⟩)
          (fun _ ↦ botCond))
      (fun hlim ↦
        have hpred : Ordinal.pred α < α := by
          rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hlim'
          · exact False.elim (h0 rfl)
          · rw [← (Order.succ_eq_add_one β).symm.trans hβ, Ordinal.pred_add_one]
            exact lt_add_of_pos_right β zero_lt_one
          · exact False.elim (hlim hlim')
        ⟨@condenseStep L _ (rec (Ordinal.pred α) hpred).1 (rec (Ordinal.pred α) hpred).2,
         @instIsCondensationCondenseStep L _
           (rec (Ordinal.pred α) hpred).1 (rec (Ordinal.pred α) hpred).2⟩)

/-- Transfinite sequence of iterated finite condensations `(r_α, IsCondensation r_α)` on `L`
indexed by `α : Ordinal.{0}`. -/
noncomputable def iterCondensation (L : Type*) [LinearOrder L] (α : Ordinal.{0}) :
    { r : Setoid L // IsCondensation r } :=
  wellFounded_lt.fix (iterCondensationStep L) α

/-- The `α`-th iterated finite condensation equivalence relation `~_α` on `L`. -/
noncomputable def iterCondensationSetoid (L : Type*) [LinearOrder L] (α : Ordinal.{0}) :
    Setoid L :=
  (iterCondensation L α).1

/-- Definitional characterization of `iterCondensationSetoid`. -/
theorem iterCondensationSetoid_def (L : Type*) [LinearOrder L] (α : Ordinal.{0}) :
    iterCondensationSetoid L α = (iterCondensation L α).1 := by rfl

/-- Each iterated finite condensation `iterCondensationSetoid L α` is a condensation on `L`. -/
instance instIsCondensationIterCondensationSetoid (L : Type*) [LinearOrder L]
    (α : Ordinal.{0}) : IsCondensation (iterCondensationSetoid L α) :=
  (iterCondensation L α).2

/-- The `α`-th iterated finite condensation quotient `L / ~_α`. -/
abbrev IterCondensationQuot (L : Type*) [LinearOrder L] (α : Ordinal.{0}) : Type _ :=
  CondensationQuot L (iterCondensationSetoid L α)

/-- The canonical quotient map `L →o IterCondensationQuot L α`. -/
noncomputable def iterCondensationMap (L : Type*) [LinearOrder L] (α : Ordinal.{0}) :
    L →o IterCondensationQuot L α :=
  condensationMap L (iterCondensationSetoid L α)

/-- Definitional formula for `iterCondensationMap`. -/
theorem iterCondensationMap_def (L : Type*) [LinearOrder L] (α : Ordinal.{0}) :
    iterCondensationMap L α = condensationMap L (iterCondensationSetoid L α) := by rfl

/-- Evaluation of `iterCondensationMap` at a point of `L`. -/
@[simp, grind =]
theorem iterCondensationMap_apply {L : Type*} [LinearOrder L] {α : Ordinal.{0}} (x : L) :
    iterCondensationMap L α x = CondensationQuot.mk (iterCondensationSetoid L α) x := by
  rw [iterCondensationMap_def, condensationMap_apply]

/-- `iterCondensationMap L α` is surjective. -/
theorem iterCondensationMap_surjective (L : Type*) [LinearOrder L] (α : Ordinal.{0}) :
    Function.Surjective (iterCondensationMap L α) :=
  condensationMap_surjective L (iterCondensationSetoid L α)

/-- Equality under `iterCondensationMap L α` holds iff the inputs are `~_α`-equivalent. -/
theorem iterCondensationMap_eq_iff {L : Type*} [LinearOrder L] {α : Ordinal.{0}} {x y : L} :
    iterCondensationMap L α x = iterCondensationMap L α y ↔
      (iterCondensationSetoid L α).r x y := by
  rw [iterCondensationMap_apply, iterCondensationMap_apply, CondensationQuot.eq]

private lemma iterCondensationSetoid_zero_eq (L : Type*) [LinearOrder L] :
    iterCondensationSetoid L 0 = ⊥ := by
  rw [iterCondensationSetoid_def, iterCondensation, wellFounded_lt.fix_eq, iterCondensationStep]
  simp only [↓reduceDIte]

/-- At rank `0`, the iterated finite condensation is equality. -/
@[simp, grind =]
theorem iterCondensationSetoid_zero_iff {L : Type*} [LinearOrder L] {x y : L} :
    (iterCondensationSetoid L 0).r x y ↔ x = y := by
  rw [iterCondensationSetoid_zero_eq]; rfl

private lemma iterCondensationSetoid_add_one_eq (L : Type*) [LinearOrder L] (β : Ordinal.{0}) :
    iterCondensationSetoid L (β + 1) = condenseStep (iterCondensationSetoid L β) := by
  have h0 : β + 1 ≠ 0 :=
    ne_of_gt (lt_of_le_of_lt (zero_le (a := β)) (lt_add_of_pos_right β zero_lt_one))
  have hlim : ¬ Order.IsSuccLimit (β + 1) := by
    rw [← Order.succ_eq_add_one]
    exact Order.not_isSuccLimit_succ β
  rw [iterCondensationSetoid_def, iterCondensation, wellFounded_lt.fix_eq, iterCondensationStep,
    dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hlim)]
  exact condenseStep_congr (congrArg (fun γ ↦ (iterCondensation L γ).1) (Ordinal.pred_add_one β))

/-- At a successor ordinal `β + 1`, `~_{β + 1}` pulls back `~_F` on `IterCondensationQuot L β`. -/
@[simp]
theorem iterCondensationSetoid_add_one_iff {L : Type*} [LinearOrder L] {β : Ordinal.{0}}
    {x y : L} :
    (iterCondensationSetoid L (β + 1)).r x y ↔
      (finiteCondensationSetoid (IterCondensationQuot L β)).r
        (iterCondensationMap L β x) (iterCondensationMap L β y) := by
  rw [iterCondensationSetoid_add_one_eq, condenseStep_iff, iterCondensationMap_apply,
    iterCondensationMap_apply]

private lemma iterCondensationSetoid_limit_iff_of_mono {L : Type*} [LinearOrder L]
    {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hmono : ∀ ⦃γ₁ : Ordinal.{0}⦄ (_ : γ₁ < α) ⦃γ₂ : Ordinal.{0}⦄ (_ : γ₂ < α),
      γ₁ ≤ γ₂ → ∀ a b : L, (iterCondensation L γ₁).1.r a b → (iterCondensation L γ₂).1.r a b)
    {x y : L} :
    (iterCondensationSetoid L α).r x y ↔ ∃ β < α, (iterCondensationSetoid L β).r x y := by
  have h0 : α ≠ 0 := hlim.bot_lt.ne'
  have hmono' : ∀ ⦃β₁ : Ordinal.{0}⦄ (_ : β₁ < α) ⦃β₂ : Ordinal.{0}⦄ (_ : β₂ < α),
      β₁ ≤ β₂ → ∀ a b : L,
      (wellFounded_lt.fix (iterCondensationStep L) β₁).1.r a b →
        (wellFounded_lt.fix (iterCondensationStep L) β₂).1.r a b := hmono
  rw [iterCondensationSetoid_def, iterCondensation, wellFounded_lt.fix_eq, iterCondensationStep,
    dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hlim),
    dite_eq_left_of_eq_true (eq_true hmono')]
  exact ⟨fun ⟨β, hβ, hxy⟩ ↦ ⟨β, hβ, hxy⟩, fun ⟨β, hβ, hxy⟩ ↦ ⟨β, hβ, hxy⟩⟩

private lemma iterCondensationSetoid_mono_le (L : Type*) [LinearOrder L] (α : Ordinal.{0}) :
    ∀ ⦃β₁ β₂ : Ordinal.{0}⦄, β₁ ≤ β₂ → β₂ ≤ α →
      ∀ x y : L, (iterCondensationSetoid L β₁).r x y → (iterCondensationSetoid L β₂).r x y := by
  induction α using WellFoundedLT.induction with | ind α ih =>
  intro β₁ β₂ hβ₁₂ hβ₂ x y hrel
  rcases lt_or_eq_of_le hβ₂ with hlt | rfl
  · exact ih β₂ hlt hβ₁₂ le_rfl x y hrel
  · rcases eq_or_lt_of_le hβ₁₂ with rfl | hlt
    · exact hrel
    · rcases Ordinal.zero_or_succ_or_isSuccLimit β₂ with rfl | ⟨γ, hγ⟩ | hlim
      · exact False.elim (not_lt_zero hlt)
      · have hγ' : γ + 1 = β₂ := (Order.succ_eq_add_one γ).symm.trans hγ
        subst hγ'
        rw [iterCondensationSetoid_add_one_eq]
        exact condenseStep_le _ (ih γ (lt_add_of_pos_right γ zero_lt_one)
          (Order.lt_add_one_iff.mp hlt) le_rfl x y hrel)
      · have hmono : ∀ ⦃γ₁ : Ordinal.{0}⦄ (hγ₁ : γ₁ < β₂) ⦃γ₂ : Ordinal.{0}⦄ (hγ₂ : γ₂ < β₂),
            γ₁ ≤ γ₂ → ∀ a b : L,
            (iterCondensation L γ₁).1.r a b → (iterCondensation L γ₂).1.r a b :=
          fun γ₁ _ γ₂ hγ₂ hle a b ↦ ih γ₂ hγ₂ hle le_rfl a b
        exact (iterCondensationSetoid_limit_iff_of_mono hlim hmono).mpr ⟨β₁, hlt, hrel⟩

/-- The iterated finite condensations are monotone with respect to the ordinal rank `β ≤ α`. -/
theorem iterCondensationSetoid_mono {L : Type*} [LinearOrder L] {β α : Ordinal.{0}}
    (hβα : β ≤ α) {x y : L} :
    (iterCondensationSetoid L β).r x y → (iterCondensationSetoid L α).r x y :=
  iterCondensationSetoid_mono_le L α hβα le_rfl x y

/-- At a limit ordinal `α`, two elements are `~_α`-related iff they are `~_β`-related for some
`β < α`. -/
theorem iterCondensationSetoid_limit_iff {L : Type*} [LinearOrder L] {α : Ordinal.{0}}
    (hα : Order.IsSuccLimit α) {x y : L} :
    (iterCondensationSetoid L α).r x y ↔ ∃ β < α, (iterCondensationSetoid L β).r x y :=
  iterCondensationSetoid_limit_iff_of_mono hα
    (fun _ _ _ _ hle _ _ ↦ iterCondensationSetoid_mono hle)

/-- At a successor ordinal `β + 1`, the quotient `IterCondensationQuot L (β + 1)` is
order-isomorphic to `FiniteCondensationQuot (IterCondensationQuot L β)`. -/
theorem iterCondensationQuot_add_one_orderIso (L : Type*) [LinearOrder L] (β : Ordinal.{0}) :
    Nonempty (IterCondensationQuot L (β + 1) ≃o
      FiniteCondensationQuot (IterCondensationQuot L β)) := by
  obtain ⟨e⟩ := condenseQuot_condenseStep_orderIso (iterCondensationSetoid L β)
  exact ⟨(condensationQuotOrderIso (OrderIso.refl L) (fun x y ↦ by
    rw [iterCondensationSetoid_add_one_eq]; rfl)).trans e⟩

end IteratedCondensation

section IteratedClassesVeryDiscrete

private lemma isBasisIndex_finiteCondensationClass {L : Type*} [LinearOrder L] (x : L) :
    IsBasisIndex ↥{y : L | (finiteCondensationSetoid L).r x y} := by
  rw [isBasisIndex_def]
  rcases finiteCondensationClass_classification L x with hfin | hNat | hDual | hInt
  · obtain ⟨e⟩ := PaperLib.Order.nonempty_orderIso_fin_ncard_of_finite hfin
    exact Or.inr (Or.inr (Or.inr ⟨_, ⟨e⟩⟩))
  · exact Or.inl hNat
  · exact Or.inr (Or.inl hDual)
  · exact Or.inr (Or.inr (Or.inl hInt))

private lemma sigma_subtype_ext {I L : Type*} {P : I → Set L}
    {i₁ i₂ : I} (hi : i₁ = i₂) {y : L} (hy₁ : y ∈ P i₁) (hy₂ : y ∈ P i₂) :
    (⟨i₁, ⟨y, hy₁⟩⟩ : Σ i, ↥(P i)) = ⟨i₂, ⟨y, hy₂⟩⟩ := by
  subst hi; rfl

private lemma sigmaLex_subtype_le_iff_of_eq {I L : Type*} [Preorder I] [Preorder L]
    {P : I → Set L} {i₁ i₂ : I} (hi : i₁ = i₂) {y₁ y₂ : L} (h₁ : y₁ ∈ P i₁) (h₂ : y₂ ∈ P i₂) :
    (toLex ⟨i₁, ⟨y₁, h₁⟩⟩ : Σₗ i : I, ↥(P i)) ≤ toLex ⟨i₂, ⟨y₂, h₂⟩⟩ ↔ y₁ ≤ y₂ := by
  subst hi
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl i₁ hlt).elim) (fun ⟨_, hle⟩ ↦ hle),
    fun h ↦ Or.inr ⟨rfl, h⟩⟩

private noncomputable def partitionOrderIso {L : Type u} [LinearOrder L] {C : Set L}
    {I : Type*} [LinearOrder I] (P : I → Set L)
    (hsub : ∀ i, P i ⊆ C) (hcov : ∀ y ∈ C, ∃ i, y ∈ P i)
    (hmono : ∀ ⦃i₁ i₂ : I⦄, i₁ < i₂ → ∀ ⦃y₁ y₂ : L⦄, y₁ ∈ P i₁ → y₂ ∈ P i₂ → y₁ < y₂) :
    ↥C ≃o Σₗ i : I, ↥(P i) where
  toFun y := toLex ⟨Classical.choose (hcov y.1 y.2),
    ⟨y.1, Classical.choose_spec (hcov y.1 y.2)⟩⟩
  invFun p := ⟨(ofLex p).2.1, hsub (ofLex p).1 (ofLex p).2.2⟩
  left_inv _ := rfl
  right_inv p := by
    induction p using Lex.rec with | h p =>
    rcases p with ⟨i, ⟨y, hy⟩⟩
    have hi : Classical.choose (hcov y (hsub i hy)) = i := by
      by_contra hne
      rcases lt_trichotomy (Classical.choose (hcov y (hsub i hy))) i with hlt | heq | hgt
      · exact lt_irrefl y (hmono hlt (Classical.choose_spec (hcov y (hsub i hy))) hy)
      · exact hne heq
      · exact lt_irrefl y (hmono hgt hy (Classical.choose_spec (hcov y (hsub i hy))))
    exact congrArg toLex (sigma_subtype_ext hi (Classical.choose_spec (hcov y (hsub i hy))) hy)
  map_rel_iff' {a b} := by
    rcases a with ⟨y₁, hy₁⟩; rcases b with ⟨y₂, hy₂⟩
    let i₁ := Classical.choose (hcov y₁ hy₁); let i₂ := Classical.choose (hcov y₂ hy₂)
    have h₁ : y₁ ∈ P i₁ := Classical.choose_spec (hcov y₁ hy₁)
    have h₂ : y₂ ∈ P i₂ := Classical.choose_spec (hcov y₂ hy₂)
    change (toLex ⟨i₁, ⟨y₁, h₁⟩⟩ : Σₗ i : I, ↥(P i)) ≤ toLex ⟨i₂, ⟨y₂, h₂⟩⟩ ↔ y₁ ≤ y₂
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exact iff_of_true (Sigma.Lex.le_def.mpr (Or.inl hlt)) (hmono hlt h₁ h₂).le
    · exact sigmaLex_subtype_le_iff_of_eq heq h₁ h₂
    · exact iff_of_false (fun hle ↦ (Sigma.Lex.le_def.mp hle).elim
        (fun hlt ↦ hgt.asymm hlt) (fun ⟨h12, _⟩ ↦ hgt.ne' h12)) (not_le_of_gt (hmono hgt h₂ h₁))

private lemma exists_cofinal_strictMono_nat {A : Type*} [LinearOrder A] [Countable A]
    [NoMaxOrder A] (a₀ : A) :
    ∃ u : ℕ → A, u 0 = a₀ ∧ StrictMono u ∧ ∀ a : A, ∃ n : ℕ, a < u (n + 1) := by
  classical
  have hne : Nonempty A := ⟨a₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat A
  have hex : ∀ (n : ℕ) (a : A), ∃ k : ℕ, max a (e n) < e k := fun n a ↦ by
    obtain ⟨b, hb⟩ := exists_gt (max a (e n))
    obtain ⟨k, rfl⟩ := he b
    exact ⟨k, hb⟩
  let u : ℕ → A := Nat.rec a₀ (fun n prev ↦ e (Nat.find (hex n prev)))
  refine ⟨u, rfl, strictMono_nat_of_lt_succ (fun n ↦
      (le_max_left (u n) (e n)).trans_lt (Nat.find_spec (hex n (u n)))), fun a ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he a
  exact ⟨n, (le_max_right (u n) (e n)).trans_lt (Nat.find_spec (hex n (u n)))⟩

private lemma exists_coinitial_strictAnti_nat {A : Type*} [LinearOrder A] [Countable A]
    [NoMinOrder A] (a₀ : A) :
    ∃ v : ℕ → A, v 0 = a₀ ∧ StrictAnti v ∧ ∀ a : A, ∃ n : ℕ, v (n + 1) < a := by
  let _ : Countable Aᵒᵈ := Countable.of_equiv A OrderDual.toDual
  obtain ⟨u, hu0, hu_mono, hu_cof⟩ := exists_cofinal_strictMono_nat (OrderDual.toDual a₀)
  refine ⟨fun n ↦ OrderDual.ofDual (u n), by simp [hu0], fun _ _ hmn ↦ hu_mono hmn, fun a ↦ ?_⟩
  obtain ⟨n, hn⟩ := hu_cof (OrderDual.toDual a)
  exact ⟨n, hn⟩

private lemma isVeryDiscreteAt_subset_of_endpoints {L : Type u} [LinearOrder L]
    {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (ih : ∀ β < α, ∀ z : L,
      IsVeryDiscreteAt β ↥{y : L | (iterCondensationSetoid L β).r z y})
    {x a b : L} (ha : (iterCondensationSetoid L α).r x a)
    (hb : (iterCondensationSetoid L α).r x b) {S : Set L}
    (hS : ∀ y ∈ S, a ≤ y ∧ y ≤ b) :
    ∃ β < α, IsVeryDiscreteAt β ↥S := by
  obtain ⟨β₁, hβ₁, hxa⟩ := (iterCondensationSetoid_limit_iff hlim).mp ha
  obtain ⟨β₂, hβ₂, hxb⟩ := (iterCondensationSetoid_limit_iff hlim).mp hb
  have hmax : max β₁ β₂ < α := max_lt hβ₁ hβ₂
  have hsub : ∀ y ∈ S, (iterCondensationSetoid L (max β₁ β₂)).r x y := fun y hy ↦
    (IsCondensation.ordConnected (r := iterCondensationSetoid L (max β₁ β₂)) x).out
      (iterCondensationSetoid_mono (le_max_left β₁ β₂) hxa)
      (iterCondensationSetoid_mono (le_max_right β₁ β₂) hxb) (hS y hy)
  exact ⟨max β₁ β₂, hmax, (ih (max β₁ β₂) hmax x).of_orderEmbedding
    ⟨⟨fun y ↦ ⟨y.1, hsub y.1 y.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩⟩

private lemma noMaxOrder_subtype_of_not_isGreatest {L : Type*} [LinearOrder L] {C : Set L}
    (hnomax : ¬ ∃ M, IsGreatest C M) : NoMaxOrder ↥C :=
  ⟨fun a ↦ by by_contra h; push Not at h; exact hnomax ⟨a.1, a.2, fun y hy ↦ h ⟨y, hy⟩⟩⟩

private lemma noMinOrder_subtype_of_not_isLeast {L : Type*} [LinearOrder L] {C : Set L}
    (hnomin : ¬ ∃ m, IsLeast C m) : NoMinOrder ↥C :=
  ⟨fun a ↦ by by_contra h; push Not at h; exact hnomin ⟨a.1, a.2, fun y hy ↦ h ⟨y, hy⟩⟩⟩

private lemma nat_find_succ_cases (P : ℕ → Prop) (hex : ∃ k : ℕ, P (k + 1)) :
    P 1 ∨ ∃ n : ℕ, ¬ P (n + 1) ∧ P (n + 2) := by
  classical
  have hk := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero => exact Or.inl (by simpa [h] using hk)
  | succ n =>
    exact Or.inr ⟨n, fun hn ↦ Nat.find_min hex (h ▸ Nat.lt_succ_self n) hn, by simpa [h] using hk⟩

private lemma isVeryDiscreteAt_limit_of_isLeast_not_isGreatest {L : Type u} [LinearOrder L]
    [Countable L] {α : Ordinal.{0}} (hα : α < Ordinal.omega 1) (hlim : Order.IsSuccLimit α)
    (ih : ∀ β < α, ∀ z : L,
      IsVeryDiscreteAt β ↥{y : L | (iterCondensationSetoid L β).r z y})
    (x : L) {m : L} (hm : IsLeast {y : L | (iterCondensationSetoid L α).r x y} m)
    (hnomax : ¬ ∃ M, IsGreatest {y : L | (iterCondensationSetoid L α).r x y} M) :
    IsVeryDiscreteAt α ↥{y : L | (iterCondensationSetoid L α).r x y} := by
  classical
  let C : Set L := {y : L | (iterCondensationSetoid L α).r x y}
  let _ : NoMaxOrder ↥C := noMaxOrder_subtype_of_not_isGreatest hnomax
  obtain ⟨u, _, hu_mono, hu_cof⟩ :=
    exists_cofinal_strictMono_nat (⟨x, (iterCondensationSetoid L α).refl x⟩ : ↥C)
  let P : ℕ → Set L
    | 0 => {y : L | y ∈ C ∧ y < (u 1).1}
    | n + 1 => {y : L | y ∈ C ∧ (u (n + 1)).1 ≤ y ∧ y < (u (n + 2)).1}
  have hsub : ∀ n, P n ⊆ C := fun n _ hy ↦ by cases n <;> exact hy.1
  have hcov : ∀ y ∈ C, ∃ n, y ∈ P n := fun y hy ↦ by
    rcases nat_find_succ_cases (fun k ↦ y < (u k).1) (hu_cof ⟨y, hy⟩) with h1 | ⟨n, hn1, hn2⟩
    · exact ⟨0, hy, h1⟩
    · exact ⟨n + 1, hy, not_lt.mp hn1, hn2⟩
  have hmono : ∀ ⦃i₁ i₂ : ℕ⦄, i₁ < i₂ → ∀ ⦃y₁ y₂ : L⦄, y₁ ∈ P i₁ → y₂ ∈ P i₂ → y₁ < y₂ := by
    intro i₁ i₂ hlt _ _ hy₁ hy₂
    cases i₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ n₂ =>
      cases i₁ with
      | zero =>
        exact hy₁.2.trans_le
          ((Subtype.coe_le_coe.mpr (hu_mono.monotone (Nat.succ_le_succ (Nat.zero_le _)))).trans
            hy₂.2.1)
      | succ n₁ =>
        exact hy₁.2.2.trans_le
          ((Subtype.coe_le_coe.mpr (hu_mono.monotone (Nat.succ_le_of_lt hlt))).trans hy₂.2.1)
  let e : ↥C ≃o Σₗ n : ℕ, ↥(P n) := partitionOrderIso P hsub hcov hmono
  have hfib : ∀ n : ℕ, ∃ β < α, IsVeryDiscreteAt β ↥(P n) := fun n ↦ by
    cases n with
    | zero =>
      exact isVeryDiscreteAt_subset_of_endpoints hlim ih hm.1 (u 1).2
        (fun _ hy ↦ ⟨hm.2 hy.1, hy.2.le⟩)
    | succ n =>
      exact isVeryDiscreteAt_subset_of_endpoints hlim ih (u (n + 1)).2 (u (n + 2)).2
        (fun _ hy ↦ ⟨hy.2.1, hy.2.2.le⟩)
  exact (IsVeryDiscreteAt.sigmaLex hlim.bot_lt hα isBasisIndex_nat hfib).of_orderIso e.symm

private lemma isVeryDiscreteAt_limit_of_not_isLeast_isGreatest {L : Type u} [LinearOrder L]
    [Countable L] {α : Ordinal.{0}} (hα : α < Ordinal.omega 1) (hlim : Order.IsSuccLimit α)
    (ih : ∀ β < α, ∀ z : L,
      IsVeryDiscreteAt β ↥{y : L | (iterCondensationSetoid L β).r z y})
    (x : L) (hnomin : ¬ ∃ m, IsLeast {y : L | (iterCondensationSetoid L α).r x y} m)
    {M : L} (hM : IsGreatest {y : L | (iterCondensationSetoid L α).r x y} M) :
    IsVeryDiscreteAt α ↥{y : L | (iterCondensationSetoid L α).r x y} := by
  classical
  let C : Set L := {y : L | (iterCondensationSetoid L α).r x y}
  let _ : NoMinOrder ↥C := noMinOrder_subtype_of_not_isLeast hnomin
  obtain ⟨v, _, hv_anti, hv_coi⟩ :=
    exists_coinitial_strictAnti_nat (⟨x, (iterCondensationSetoid L α).refl x⟩ : ↥C)
  let P : ℕᵒᵈ → Set L := fun d ↦ match OrderDual.ofDual d with
    | 0 => {y : L | y ∈ C ∧ (v 1).1 < y}
    | k + 1 => {y : L | y ∈ C ∧ (v (k + 2)).1 < y ∧ y ≤ (v (k + 1)).1}
  have hsub : ∀ d, P d ⊆ C := fun d _ hy ↦ by
    cases hd : OrderDual.ofDual d <;> simp only [P, hd] at hy <;> exact hy.1
  have hcov : ∀ y ∈ C, ∃ d : ℕᵒᵈ, y ∈ P d := fun y hy ↦ by
    rcases nat_find_succ_cases (fun k ↦ (v k).1 < y) (hv_coi ⟨y, hy⟩) with h1 | ⟨m, hm1, hm2⟩
    · exact ⟨OrderDual.toDual 0, by simp only [P, OrderDual.ofDual_toDual]; exact ⟨hy, h1⟩⟩
    · exact ⟨OrderDual.toDual (m + 1),
        by simp only [P, OrderDual.ofDual_toDual]; exact ⟨hy, hm2, not_lt.mp hm1⟩⟩
  have hmono : ∀ ⦃d₁ d₂ : ℕᵒᵈ⦄, d₁ < d₂ → ∀ ⦃y₁ y₂ : L⦄, y₁ ∈ P d₁ → y₂ ∈ P d₂ → y₁ < y₂ := by
    intro d₁ d₂ hlt _ _ hy₁ hy₂
    have hlt' : OrderDual.ofDual d₂ < OrderDual.ofDual d₁ := hlt
    cases hd₁ : OrderDual.ofDual d₁ with
    | zero => rw [hd₁] at hlt'; exact False.elim (Nat.not_lt_zero _ hlt')
    | succ k₁ =>
      simp only [P, hd₁] at hy₁
      cases hd₂ : OrderDual.ofDual d₂ with
      | zero =>
        simp only [P, hd₂] at hy₂
        exact hy₁.2.2.trans_lt
          ((Subtype.coe_le_coe.mpr (hv_anti.antitone (Nat.succ_le_succ (Nat.zero_le _)))).trans_lt
            hy₂.2)
      | succ k₂ =>
        simp only [P, hd₂] at hy₂; rw [hd₁, hd₂] at hlt'
        exact hy₁.2.2.trans_lt
          ((Subtype.coe_le_coe.mpr (hv_anti.antitone (Nat.succ_le_of_lt hlt'))).trans_lt hy₂.2.1)
  let e : ↥C ≃o Σₗ d : ℕᵒᵈ, ↥(P d) := partitionOrderIso P hsub hcov hmono
  have hfib : ∀ d : ℕᵒᵈ, ∃ β < α, IsVeryDiscreteAt β ↥(P d) := fun d ↦ by
    cases hd : OrderDual.ofDual d with
    | zero =>
      exact isVeryDiscreteAt_subset_of_endpoints hlim ih (v 1).2 hM.1
        (fun _ hy ↦ by simp only [P, hd] at hy; exact ⟨hy.2.le, hM.2 hy.1⟩)
    | succ k =>
      exact isVeryDiscreteAt_subset_of_endpoints hlim ih (v (k + 2)).2 (v (k + 1)).2
        (fun _ hy ↦ by simp only [P, hd] at hy; exact ⟨hy.2.1.le, hy.2.2⟩)
  exact (IsVeryDiscreteAt.sigmaLex hlim.bot_lt hα isBasisIndex_natDual hfib).of_orderIso e.symm

private lemma isVeryDiscreteAt_limit_of_not_isLeast_not_isGreatest {L : Type u} [LinearOrder L]
    [Countable L] {α : Ordinal.{0}} (hα : α < Ordinal.omega 1) (hlim : Order.IsSuccLimit α)
    (ih : ∀ β < α, ∀ z : L,
      IsVeryDiscreteAt β ↥{y : L | (iterCondensationSetoid L β).r z y})
    (x : L) (hnomin : ¬ ∃ m, IsLeast {y : L | (iterCondensationSetoid L α).r x y} m)
    (hnomax : ¬ ∃ M, IsGreatest {y : L | (iterCondensationSetoid L α).r x y} M) :
    IsVeryDiscreteAt α ↥{y : L | (iterCondensationSetoid L α).r x y} := by
  classical
  let C : Set L := {y : L | (iterCondensationSetoid L α).r x y}
  let _ : NoMaxOrder ↥C := noMaxOrder_subtype_of_not_isGreatest hnomax
  let _ : NoMinOrder ↥C := noMinOrder_subtype_of_not_isLeast hnomin
  have hx : x ∈ C := (iterCondensationSetoid L α).refl x
  obtain ⟨u, hu0, hu_mono, hu_cof⟩ := exists_cofinal_strictMono_nat (⟨x, hx⟩ : ↥C)
  obtain ⟨v, hv0, hv_anti, hv_coi⟩ := exists_coinitial_strictAnti_nat (⟨x, hx⟩ : ↥C)
  let s : ℤ → ↥C := fun k ↦ if 0 ≤ k then u k.toNat else v (-k).toNat
  have hs_mono : StrictMono s := strictMono_int_of_lt_succ fun k ↦ by
    dsimp only [s]; split_ifs with hk hk1 hk1
    · exact hu_mono (by omega)
    · omega
    · have hkeq : k = -1 := by omega
      subst hkeq; simpa [hu0, hv0] using hv_anti Nat.zero_lt_one
    · exact hv_anti (by omega)
  have hs_cof : ∀ y : ↥C, ∃ k : ℤ, y < s k := fun y ↦ by
    obtain ⟨n, hn⟩ := hu_cof y
    exact ⟨((n + 1 : ℕ) : ℤ),
      by simpa only [s, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using hn⟩
  have hs_coi : ∀ y : ↥C, ∃ k : ℤ, s k < y := fun y ↦ by
    obtain ⟨n, hn⟩ := hv_coi y
    have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
    have hto : (-(-((n + 1 : ℕ) : ℤ))).toNat = n + 1 := by omega
    exact ⟨-((n + 1 : ℕ) : ℤ), by simpa only [s, hneg, ↓reduceIte, hto] using hn⟩
  let P : ℤ → Set L := fun k ↦ {y : L | y ∈ C ∧ (s k).1 ≤ y ∧ y < (s (k + 1)).1}
  have hsub : ∀ k, P k ⊆ C := fun _ _ hy ↦ hy.1
  have hcov : ∀ y ∈ C, ∃ k : ℤ, y ∈ P k := fun y hy ↦ by
    obtain ⟨a, ha⟩ := hs_coi ⟨y, hy⟩
    obtain ⟨b, hb⟩ := hs_cof ⟨y, hy⟩
    have hab : a < b := hs_mono.lt_iff_lt.mp (ha.trans hb)
    have hex : ∃ n : ℕ, (⟨y, hy⟩ : ↥C) < s (a + (n : ℤ)) :=
      ⟨(b - a).toNat, by rwa [show a + (((b - a).toNat : ℕ) : ℤ) = b by omega]⟩
    have hn_pos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦
      ha.asymm (by simpa [h0] using Nat.find_spec hex)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    refine ⟨a + m, hy, not_lt.mp fun hlt ↦ Nat.find_min hex (hm ▸ Nat.lt_succ_self m) hlt, ?_⟩
    rw [show a + (m : ℤ) + 1 = a + (Nat.find hex : ℤ) by omega]
    exact Subtype.coe_lt_coe.mpr (Nat.find_spec hex)
  have hmono : ∀ ⦃k₁ k₂ : ℤ⦄, k₁ < k₂ → ∀ ⦃y₁ y₂ : L⦄, y₁ ∈ P k₁ → y₂ ∈ P k₂ → y₁ < y₂ :=
    fun _ _ hlt _ _ hy₁ hy₂ ↦ hy₁.2.2.trans_le
      ((Subtype.coe_le_coe.mpr (hs_mono.monotone (Int.add_one_le_iff.mpr hlt))).trans hy₂.2.1)
  let e : ↥C ≃o Σₗ k : ℤ, ↥(P k) := partitionOrderIso P hsub hcov hmono
  have hfib : ∀ k : ℤ, ∃ β < α, IsVeryDiscreteAt β ↥(P k) := fun k ↦
    isVeryDiscreteAt_subset_of_endpoints hlim ih (s k).2 (s (k + 1)).2
      (fun _ hy ↦ ⟨hy.2.1, hy.2.2.le⟩)
  exact (IsVeryDiscreteAt.sigmaLex hlim.bot_lt hα isBasisIndex_int hfib).of_orderIso e.symm

/-- Every `iterCondensationSetoid L α`-equivalence class (`α < ω₁`) of a countable linear order
belongs to `VD_α`. -/
theorem isVeryDiscreteAt_iterCondensationClass {L : Type u} [LinearOrder L] [Countable L]
    {α : Ordinal.{0}} (hα : α < Ordinal.omega 1) (x : L) :
    IsVeryDiscreteAt α ↥{y : L | (iterCondensationSetoid L α).r x y} := by
  induction α using WellFoundedLT.induction generalizing x with | ind α ih =>
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hlim
  · let _ : Unique ↥{y : L | (iterCondensationSetoid L 0).r x y} :=
      ⟨⟨⟨x, (iterCondensationSetoid L 0).refl x⟩⟩,
        fun ⟨_, hy⟩ ↦ Subtype.ext (iterCondensationSetoid_zero_iff.mp hy).symm⟩
    exact isVeryDiscreteAt_zero_of_unique _
  · have hβ' : β + 1 = α := (Order.succ_eq_add_one β).symm.trans hβ
    subst hβ'
    have hβ_lt : β < β + 1 := lt_add_of_pos_right β zero_lt_one
    have hpos : 0 < β + 1 := (zero_le (a := β)).trans_lt hβ_lt
    let C : Set L := {y : L | (iterCondensationSetoid L (β + 1)).r x y}
    let I : Set (IterCondensationQuot L β) :=
      {q | (finiteCondensationSetoid (IterCondensationQuot L β)).r
        (iterCondensationMap L β x) q}
    let P : ↥I → Set L := fun q ↦ {y : L | (iterCondensationSetoid L β).r q.1.out y}
    have hsub : ∀ q : ↥I, P q ⊆ C := fun q y hy ↦ by
      rw [Set.mem_ofPred_eq, iterCondensationSetoid_add_one_iff]
      have hmk : iterCondensationMap L β y = q.1 := by
        rw [iterCondensationMap_apply]
        exact (CondensationQuot.eq.mpr hy).symm.trans (CondensationQuot.mk_out q.1)
      rw [hmk]; exact q.2
    have hcov : ∀ y ∈ C, ∃ q : ↥I, y ∈ P q := fun y hy ↦ by
      refine ⟨⟨iterCondensationMap L β y, iterCondensationSetoid_add_one_iff.mp hy⟩, ?_⟩
      change (iterCondensationSetoid L β).r (iterCondensationMap L β y).out y
      rw [← CondensationQuot.eq, CondensationQuot.mk_out, iterCondensationMap_apply]
    have hmono : ∀ ⦃q₁ q₂ : ↥I⦄, q₁ < q₂ → ∀ ⦃y₁ y₂ : L⦄, y₁ ∈ P q₁ → y₂ ∈ P q₂ → y₁ < y₂ := by
      intro q₁ q₂ hlt y₁ y₂ hy₁ hy₂
      have hlt' : CondensationQuot.mk (iterCondensationSetoid L β) q₁.1.out <
          CondensationQuot.mk (iterCondensationSetoid L β) q₂.1.out := by
        simpa [CondensationQuot.mk_out] using hlt
      rw [← condensationMap_apply q₁.1.out, ← condensationMap_apply q₂.1.out,
        condensationMap_lt_iff] at hlt'
      exact hlt' y₁ ((iterCondensationSetoid L β).symm hy₁)
        y₂ ((iterCondensationSetoid L β).symm hy₂)
    let e : ↥C ≃o Σₗ q : ↥I, ↥(P q) := partitionOrderIso P hsub hcov hmono
    have hI : IsBasisIndex ↥I := isBasisIndex_finiteCondensationClass (iterCondensationMap L β x)
    have hfib : ∀ q : ↥I, ∃ γ < β + 1, IsVeryDiscreteAt γ ↥(P q) :=
      fun q ↦ ⟨β, hβ_lt, ih β hβ_lt (hβ_lt.trans hα) q.1.out⟩
    exact (IsVeryDiscreteAt.sigmaLex hpos hα hI hfib).of_orderIso e.symm
  · by_cases hmin : ∃ m, IsLeast {y : L | (iterCondensationSetoid L α).r x y} m <;>
      by_cases hmax : ∃ M, IsGreatest {y : L | (iterCondensationSetoid L α).r x y} M
    · obtain ⟨m, hm⟩ := hmin; obtain ⟨M, hM⟩ := hmax
      obtain ⟨β, hβ, hVD⟩ := isVeryDiscreteAt_subset_of_endpoints hlim
        (fun γ hγ z ↦ ih γ hγ (hγ.trans hα) z) hm.1 hM.1 fun _ hy ↦ ⟨hm.2 hy, hM.2 hy⟩
      exact hVD.mono hβ.le hα
    · exact isVeryDiscreteAt_limit_of_isLeast_not_isGreatest hα hlim
        (fun γ hγ z ↦ ih γ hγ (hγ.trans hα) z) x hmin.choose_spec hmax
    · exact isVeryDiscreteAt_limit_of_not_isLeast_isGreatest hα hlim
        (fun γ hγ z ↦ ih γ hγ (hγ.trans hα) z) x hmin hmax.choose_spec
    · exact isVeryDiscreteAt_limit_of_not_isLeast_not_isGreatest hα hlim
        (fun γ hγ z ↦ ih γ hγ (hγ.trans hα) z) x hmin hmax

end IteratedClassesVeryDiscrete

section StabilizationAndHausdorff

/-- For any countable linear order `L`, the transfinite iterated finite condensation stabilizes
at some countable ordinal `α < ω₁`. -/
theorem exists_lt_omega_one_iterCondensation_stabilizes (L : Type*) [LinearOrder L]
    [Countable L] :
    ∃ α < Ordinal.omega 1,
      ∀ x y : L, (iterCondensationSetoid L (α + 1)).r x y ↔
        (iterCondensationSetoid L α).r x y := by
  by_contra hnot
  push Not at hnot
  have hsep : ∀ α < Ordinal.omega 1,
      ∃ p : L × L, (iterCondensationSetoid L (α + 1)).r p.1 p.2 ∧
        ¬ (iterCondensationSetoid L α).r p.1 p.2 := fun α hα ↦ by
    obtain ⟨x, y, hxy⟩ := hnot α hα
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(x, y), h1, h2⟩
    · exact False.elim (h1 (iterCondensationSetoid_mono
        (le_add_of_nonneg_right (zero_le (a := (1 : Ordinal.{0})))) h2))
  let f : (Ordinal.omega 1).ToType → L × L :=
    fun i ↦ Classical.choose (hsep _ (Ordinal.typein_lt_self i))
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hi := Classical.choose_spec (hsep _ (Ordinal.typein_lt_self i))
    have hj := Classical.choose_spec (hsep _ (Ordinal.typein_lt_self j))
    have hord : Ordinal.typein (α := (Ordinal.omega 1).ToType) (· < ·) i + 1 ≤
        Ordinal.typein (α := (Ordinal.omega 1).ToType) (· < ·) j :=
      Order.add_one_le_iff.mpr ((Ordinal.typein_lt_typein (· < ·)).2 hlt)
    have hmono := iterCondensationSetoid_mono hord hi.1
    dsimp only [f] at hij
    rw [hij] at hmono
    exact hj.2 hmono
  have hcount : Countable (Ordinal.omega 1).ToType := hinj.countable
  have hle : Cardinal.mk (Ordinal.omega 1).ToType ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hle

/-- At a stabilizing rank `α`, the quotient `IterCondensationQuot L α` is densely ordered. -/
theorem denselyOrdered_iterCondensationQuot_of_stabilizes {L : Type*} [LinearOrder L]
    {α : Ordinal.{0}}
    (hstab : ∀ x y : L, (iterCondensationSetoid L (α + 1)).r x y ↔
      (iterCondensationSetoid L α).r x y) :
    DenselyOrdered (IterCondensationQuot L α) := by
  refine ⟨fun p q hpq ↦ ?_⟩
  induction p using CondensationQuot.ind with | h x =>
  induction q using CondensationQuot.ind with | h y =>
  by_contra hnone
  push Not at hnone
  have hsub : Set.uIcc (CondensationQuot.mk (iterCondensationSetoid L α) x)
      (CondensationQuot.mk (iterCondensationSetoid L α) y) ⊆
      {CondensationQuot.mk (iterCondensationSetoid L α) x,
       CondensationQuot.mk (iterCondensationSetoid L α) y} := fun z hz ↦ by
    rw [Set.uIcc_of_le hpq.le, Set.mem_Icc] at hz
    rcases eq_or_lt_of_le hz.1 with rfl | hxz
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hz.2 with rfl | hzy
      · exact Or.inr rfl
      · exact False.elim ((hnone z hxz).not_gt hzy)
  have hrel : (iterCondensationSetoid L (α + 1)).r x y := by
    rw [iterCondensationSetoid_add_one_iff, finiteCondensationSetoid_iff]
    simpa [iterCondensationMap_apply] using ((Set.finite_singleton _).insert _).subset hsub
  exact hpq.ne (CondensationQuot.sound ((hstab x y).mp hrel))

/-- If `L` is scattered and `iterCondensationSetoid L` stabilizes at `α`, then
`IterCondensationQuot L α` is a subsingleton. -/
theorem subsingleton_iterCondensationQuot_of_isScattered {L : Type*} [LinearOrder L]
    (hL : IsScattered L) {α : Ordinal.{0}}
    (hstab : ∀ x y : L, (iterCondensationSetoid L (α + 1)).r x y ↔
      (iterCondensationSetoid L α).r x y) :
    Subsingleton (IterCondensationQuot L α) := by
  by_contra hns
  let _ : Nontrivial (IterCondensationQuot L α) := not_subsingleton_iff_nontrivial.mp hns
  let _ : DenselyOrdered (IterCondensationQuot L α) :=
    denselyOrdered_iterCondensationQuot_of_stabilizes hstab
  obtain ⟨fRat⟩ := Order.embedding_from_countable_to_dense
    (α := ℚ) (β := IterCondensationQuot L α)
  obtain ⟨emb⟩ := nonempty_orderEmbedding_condensationQuot_self L (iterCondensationSetoid L α)
  exact (isScattered_iff.mp hL).false (fRat.trans emb)

/-- Forward direction of Hausdorff's theorem: every countable scattered linear order is very
discrete. -/
theorem IsScattered.isVeryDiscrete {L : Type*} [LinearOrder L] [Countable L]
    (h : IsScattered L) : IsVeryDiscrete L := by
  rcases isEmpty_or_nonempty L with hempty | ⟨⟨x⟩⟩
  · exact isVeryDiscrete_of_isEmpty L
  · obtain ⟨α, hα, hstab⟩ := exists_lt_omega_one_iterCondensation_stabilizes L
    let _ : Subsingleton (IterCondensationQuot L α) :=
      subsingleton_iterCondensationQuot_of_isScattered h hstab
    have huniv : ∀ y : L, (iterCondensationSetoid L α).r x y := fun y ↦
      CondensationQuot.eq.mp (Subsingleton.elim _ _)
    let e : ↥{y : L | (iterCondensationSetoid L α).r x y} ≃o L :=
      ⟨⟨Subtype.val, fun y ↦ ⟨y, huniv y⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact (isVeryDiscrete_def L).mpr
      ⟨α, hα, (isVeryDiscreteAt_iterCondensationClass hα x).of_orderIso e⟩

/-- Hausdorff's theorem: a countable linear order is scattered if and only if it is very
discrete. -/
theorem hausdorff_scattered_iff_veryDiscrete (L : Type u) [LinearOrder L] [Countable L] :
    IsScattered L ↔ IsVeryDiscrete L :=
  ⟨fun h ↦ h.isVeryDiscrete, fun h ↦ h.isScattered⟩

/-- Equivalence between `IsVeryDiscrete L` and `IsScattered L ∧ Countable L` for any linear
order `L`. -/
theorem hausdorff_veryDiscrete_iff_scattered_and_countable (L : Type u) [LinearOrder L] :
    IsVeryDiscrete L ↔ IsScattered L ∧ Countable L :=
  ⟨fun h ↦ ⟨h.isScattered, h.countable⟩, fun ⟨hs, _⟩ ↦ hs.isVeryDiscrete⟩

/-- Hausdorff's theorem on `OrderType`: a countable order type is scattered if and only if it is
very discrete. -/
theorem orderTypeIsScattered_iff_orderTypeIsVeryDiscrete (x : OrderType.{u})
    (hx : Countable x.ToType) : orderTypeIsScattered x ↔ orderTypeIsVeryDiscrete x := by
  let _ : Countable x.ToType := hx
  rw [← OrderType.type_toType x, orderTypeIsScattered_type_iff, orderTypeIsVeryDiscrete_type_iff]
  exact hausdorff_scattered_iff_veryDiscrete x.ToType

/-- An order type `x` is very discrete if and only if it is scattered and its canonical
representative `x.ToType` is countable. -/
theorem orderTypeIsVeryDiscrete_iff_orderTypeIsScattered_and_countable (x : OrderType.{u}) :
    orderTypeIsVeryDiscrete x ↔ orderTypeIsScattered x ∧ Countable x.ToType := by
  conv_lhs => rw [← OrderType.type_toType x, orderTypeIsVeryDiscrete_type_iff]
  conv_rhs => lhs; rw [← OrderType.type_toType x, orderTypeIsScattered_type_iff]
  exact hausdorff_veryDiscrete_iff_scattered_and_countable x.ToType

end StabilizationAndHausdorff

end Papers.arxiv_2505_01936
