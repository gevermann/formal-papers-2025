module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06036.DomainTheory
public import Mathlib.Topology.UnitInterval
public import Mathlib.Basic.ENNReal.Real

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 Foundations (Part 1): Valuations and Jones's Splitting Lemma (`arXiv:2503.06036`)

This module formalizes the valuation-theoretic foundations of Section 5 (`main.tex:675-699,
750-758`) of Chengyu Zhou and Qingguo Li, *Some Consistent Power Constructions*: Scott-open sets,
continuous valuations `𝒱(L)`, the probabilistic power domain `𝒱_{≤ 1}(L)`, simple valuations, and
Jones's Splitting Lemma (`SpltingLema1`).

## Main definitions
- `Papers.arxiv_2503_06036.ScottOpen`: lattice of Scott-open subsets of a dcpo `L`.
- `Papers.arxiv_2503_06036.ContValuation`: continuous valuations `𝒱(L)` (`main.tex:675-694`).
- `Papers.arxiv_2503_06036.SubprobValuation`: probabilistic power domain `𝒱_{≤ 1}(L)`
  (`main.tex:694-699`).
- `Papers.arxiv_2503_06036.subprobDirac`, `Papers.arxiv_2503_06036.subprobSimpleVal`,
  `Papers.arxiv_2503_06036.IsSimpleValuation`: Dirac and simple subprobability valuations
  (`main.tex:692-699`).

## Main results
- `Papers.arxiv_2503_06036.splitting_lemma`: Jones's Splitting Lemma (`main.tex:751-757`),
  proved via Farkas's lemma (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`) and finite
  layer-cake induction.
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

/-! ### 1. Scott-open subsets of a dcpo -/

/-- A Scott-open subset of a dcpo `L`: an upper set inaccessible by directed suprema. -/
@[ext]
structure ScottOpen (L : Type u) [PartialOrder L] [IsDcpo L] where
  /-- Underlying subset of `L`. -/
  carrier : Set L
  /-- Scott-open sets are upper sets. -/
  isUpper : IsUpperSet carrier
  /-- Scott-open sets are inaccessible by directed suprema. -/
  dirSupInacc : ∀ {D : Set L} {u : L},
    D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → u ∈ carrier → ∃ d ∈ D, d ∈ carrier

section ScottOpen

variable {L : Type u} [PartialOrder L] [IsDcpo L]

instance instSetLikeScottOpen : SetLike (ScottOpen L) L where
  coe U := U.carrier
  coe_injective _ _ h := ScottOpen.ext h

instance instPartialOrderScottOpen : PartialOrder (ScottOpen L) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Membership equivalence with carrier. -/
@[simp] theorem mem_scottOpen_carrier {U : ScottOpen L} {x : L} : x ∈ U.carrier ↔ x ∈ U := Iff.rfl

/-- Order on `ScottOpen L` is inclusion. -/
theorem scottOpen_le_iff {U V : ScottOpen L} : U ≤ V ↔ ∀ x, x ∈ U → x ∈ V := Iff.rfl

/-- Empty Scott-open set `⊥`. -/
instance instBotScottOpen : Bot (ScottOpen L) where
  bot := ⟨∅, fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩

/-- Whole-space Scott-open set `⊤`. -/
instance instTopScottOpen : Top (ScottOpen L) where
  top := ⟨Set.univ, fun _ _ _ _ ↦ trivial, fun hne _ _ _ ↦ let ⟨d, hd⟩ := hne; ⟨d, hd, trivial⟩⟩

/-- Binary union `U ⊔ V` of Scott-open sets. -/
instance instMaxScottOpen : Max (ScottOpen L) where
  max U V :=
    ⟨U.carrier ∪ V.carrier,
     fun _ _ hxy hx ↦ hx.elim (fun h ↦ Or.inl (U.isUpper hxy h)) (fun h ↦ Or.inr (V.isUpper hxy h)),
     fun hne hdir hlub hu ↦ hu.elim
       (fun h ↦ let ⟨d, hd, hdU⟩ := U.dirSupInacc hne hdir hlub h; ⟨d, hd, Or.inl hdU⟩)
       (fun h ↦ let ⟨d, hd, hdV⟩ := V.dirSupInacc hne hdir hlub h; ⟨d, hd, Or.inr hdV⟩)⟩

/-- Binary intersection `U ⊓ V` of Scott-open sets. -/
instance instMinScottOpen : Min (ScottOpen L) where
  min U V :=
    ⟨U.carrier ∩ V.carrier,
     fun _ _ hxy ⟨hu, hv⟩ ↦ ⟨U.isUpper hxy hu, V.isUpper hxy hv⟩,
     fun hne hdir hlub ⟨hu, hv⟩ ↦ by
       obtain ⟨d₁, hd₁, hd₁U⟩ := U.dirSupInacc hne hdir hlub hu
       obtain ⟨d₂, hd₂, hd₂V⟩ := V.dirSupInacc hne hdir hlub hv
       obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hdir d₁ hd₁ d₂ hd₂
       exact ⟨d₃, hd₃, U.isUpper h₁₃ hd₁U, V.isUpper h₂₃ hd₂V⟩⟩

@[simp] theorem mem_bot_scottOpen {x : L} : x ∈ (⊥ : ScottOpen L) ↔ False := Iff.rfl
@[simp] theorem mem_top_scottOpen {x : L} : x ∈ (⊤ : ScottOpen L) ↔ True := Iff.rfl
@[simp] theorem mem_sup_scottOpen {U V : ScottOpen L} {x : L} : x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl
@[simp] theorem mem_inf_scottOpen {U V : ScottOpen L} {x : L} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

/-- `⊥` is least in `ScottOpen L`. -/
theorem bot_le_scottOpen (U : ScottOpen L) : ⊥ ≤ U := fun _ h ↦ h.elim

/-- `⊤` is greatest in `ScottOpen L`. -/
theorem le_top_scottOpen (U : ScottOpen L) : U ≤ ⊤ := fun _ _ ↦ trivial

/-- `U ⊔ V` is the least upper bound of `U` and `V`. -/
theorem sup_le_scottOpen {U V W : ScottOpen L} (hU : U ≤ W) (hV : V ≤ W) : U ⊔ V ≤ W :=
  fun _ hx ↦ hx.elim (hU ·) (hV ·)

/-- `U ≤ U ⊔ V`. -/
theorem le_sup_left_scottOpen (U V : ScottOpen L) : U ≤ U ⊔ V := fun _ h ↦ Or.inl h

/-- `V ≤ U ⊔ V`. -/
theorem le_sup_right_scottOpen (U V : ScottOpen L) : V ≤ U ⊔ V := fun _ h ↦ Or.inr h

/-- `U ⊓ V ≤ U`. -/
theorem inf_le_left_scottOpen (U V : ScottOpen L) : U ⊓ V ≤ U := fun _ h ↦ h.1

/-- `U ⊓ V ≤ V`. -/
theorem inf_le_right_scottOpen (U V : ScottOpen L) : U ⊓ V ≤ V := fun _ h ↦ h.2

/-- `W ≤ U ⊓ V` iff `W ≤ U` and `W ≤ V`. -/
theorem le_inf_scottOpen {U V W : ScottOpen L} (hU : W ≤ U) (hV : W ≤ V) : W ≤ U ⊓ V :=
  fun _ hx ↦ ⟨hU hx, hV hx⟩

/-- Arbitrary union of Scott-open sets. -/
def sSupScottOpen (𝒮 : Set (ScottOpen L)) : ScottOpen L where
  carrier := ⋃ U ∈ 𝒮, (U : Set L)
  isUpper _ _ hxy hx := by
    rcases mem_iUnion₂.mp hx with ⟨U, hU, hxU⟩
    exact mem_iUnion₂.mpr ⟨U, hU, U.isUpper hxy hxU⟩
  dirSupInacc hne hdir hlub hu := by
    rcases mem_iUnion₂.mp hu with ⟨U, hU, huU⟩
    obtain ⟨d, hd, hdU⟩ := U.dirSupInacc hne hdir hlub huU
    exact ⟨d, hd, mem_iUnion₂.mpr ⟨U, hU, hdU⟩⟩

/-- `sSupScottOpen 𝒮` is the LUB of `𝒮`. -/
theorem isLUB_sSupScottOpen (𝒮 : Set (ScottOpen L)) : IsLUB 𝒮 (sSupScottOpen 𝒮) := by
  refine ⟨fun U hU x hx ↦ mem_iUnion₂.mpr ⟨U, hU, hx⟩, fun V hV x hx ↦ ?_⟩
  rcases mem_iUnion₂.mp hx with ⟨U, hU, hxU⟩
  exact hV hU hxU

/-- `ScottOpen L` is a dcpo. -/
instance instIsDcpoScottOpen : IsDcpo (ScottOpen L) where
  directed_has_lub D _ _ := ⟨sSupScottOpen D, isLUB_sSupScottOpen D⟩

/-- Finite union of Scott-open sets indexed by a `Finset`. -/
def finsetBiUnionScottOpen {ι : Type*} (S : Finset ι) (U : ι → ScottOpen L) : ScottOpen L where
  carrier := ⋃ i ∈ S, (U i : Set L)
  isUpper _ _ hxy hx := by
    rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact mem_iUnion₂.mpr ⟨i, hi, (U i).isUpper hxy hxi⟩
  dirSupInacc hne hdir hlub hu := by
    rcases mem_iUnion₂.mp hu with ⟨i, hi, hui⟩
    obtain ⟨d, hd, hdi⟩ := (U i).dirSupInacc hne hdir hlub hui
    exact ⟨d, hd, mem_iUnion₂.mpr ⟨i, hi, hdi⟩⟩

/-- Membership in a finite union of Scott-open sets. -/
@[simp] theorem mem_finsetBiUnionScottOpen {ι : Type*} {S : Finset ι} {U : ι → ScottOpen L}
    {x : L} : x ∈ finsetBiUnionScottOpen S U ↔ ∃ i ∈ S, x ∈ U i := by
  change x ∈ ⋃ i ∈ S, (U i : Set L) ↔ _
  simp

/-- Finite intersection of Scott-open sets indexed by a `Finset`. -/
def finsetBiInterScottOpen {ι : Type*} (S : Finset ι) (U : ι → ScottOpen L) : ScottOpen L where
  carrier := ⋂ i ∈ S, (U i : Set L)
  isUpper _ _ hxy hx := mem_iInter₂.mpr fun i hi ↦ (U i).isUpper hxy (mem_iInter₂.mp hx i hi)
  dirSupInacc {D u} hne hdir hlub hu := by
    classical
    have hstep : ∀ T : Finset ι, (∀ i ∈ T, u ∈ U i) → ∃ d ∈ D, ∀ i ∈ T, d ∈ U i := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; obtain ⟨d, hd⟩ := hne; exact ⟨d, hd, by simp⟩
      | @insert a T ha ih =>
        intro hT
        obtain ⟨d₁, hd₁, h1⟩ := ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
        obtain ⟨d₂, hd₂, h2⟩ := (U a).dirSupInacc hne hdir hlub (hT a (Finset.mem_insert_self a T))
        obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hdir d₁ hd₁ d₂ hd₂
        refine ⟨d₃, hd₃, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · exact (U i).isUpper h₂₃ h2
        · exact (U i).isUpper h₁₃ (h1 i hiT)
    obtain ⟨d, hd, hdS⟩ := hstep S fun i hi ↦ mem_iInter₂.mp hu i hi
    exact ⟨d, hd, mem_iInter₂.mpr hdS⟩

/-- Membership in a finite intersection of Scott-open sets. -/
@[simp] theorem mem_finsetBiInterScottOpen {ι : Type*} {S : Finset ι} {U : ι → ScottOpen L}
    {x : L} : x ∈ finsetBiInterScottOpen S U ↔ ∀ i ∈ S, x ∈ U i := by
  change x ∈ ⋂ i ∈ S, (U i : Set L) ↔ _
  simp

/-- Complement of a Scott-closed set is Scott open. -/
def scottOpenOfClosedCompl {C : Set L} (hC : IsScottClosed C) : ScottOpen L where
  carrier := Cᶜ
  isUpper x y hxy hx hy := hx (hC.1 hxy hy)
  dirSupInacc hne hdir hlub hu := by
    by_contra h
    push Not at h
    have hsub : _ ⊆ C := fun d hd ↦ by
      by_contra hdC
      exact h d hd hdC
    exact hu (hC.2 hsub hne hdir hlub)

omit [IsDcpo L] in
/-- A finite union of principal ideals `⋃ j ∈ S, ↓ y_j` is Scott closed. -/
theorem isScottClosed_finset_biUnion_Iic {ι : Type*} (S : Finset ι) (y : ι → L) :
    IsScottClosed (⋃ j ∈ S, Set.Iic (y j)) := by
  refine ⟨fun a b hab hb ↦ ?_, fun {D} hsub hne hdir {u} hlub ↦ ?_⟩
  · rcases mem_iUnion₂.mp hb with ⟨j, hj, hbj⟩
    exact mem_iUnion₂.mpr ⟨j, hj, hab.trans hbj⟩
  · by_contra hu
    have hnot : ∀ j ∈ S, ∃ d ∈ D, ¬ d ≤ y j := by
      intro j hj
      by_contra hall
      push Not at hall
      exact hu (mem_iUnion₂.mpr ⟨j, hj, hlub.2 hall⟩)
    classical
    have hex : ∀ T : Finset ι, (∀ j ∈ T, ∃ d ∈ D, ¬ d ≤ y j) →
        ∃ d ∈ D, ∀ j ∈ T, ¬ d ≤ y j := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; obtain ⟨d, hd⟩ := hne; exact ⟨d, hd, by simp⟩
      | @insert a T ha ih =>
        intro hT
        obtain ⟨d₁, hd₁, h1⟩ := ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj)
        obtain ⟨d₂, hd₂, h2⟩ := hT a (Finset.mem_insert_self a T)
        obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hdir d₁ hd₁ d₂ hd₂
        refine ⟨d₃, hd₃, fun j hj hle ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · exact h2 (h₂₃.trans hle)
        · exact h1 j hjT (h₁₃.trans hle)
    obtain ⟨d, hd, hbad⟩ := hex S hnot
    rcases mem_iUnion₂.mp (hsub hd) with ⟨j, hj, hdj⟩
    exact hbad j hj hdj

end ScottOpen

section ScottOpenDomain

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- Way-above open set `↟ x = { y | x ≪ y }` in a domain `L`. -/
def wayAboveOpen (x : L) : ScottOpen L where
  carrier := { y | WayBelow x y }
  isUpper _ _ hle hxy := WayBelow.trans_le hxy hle
  dirSupInacc hne hdir hlub hxu := by
    obtain ⟨z, hxz, hzu⟩ := IsContinuousPoset.interpolation hxu
    obtain ⟨d, hd, hzd⟩ := hzu hne hdir hlub le_rfl
    exact ⟨d, hd, WayBelow.trans_le hxz hzd⟩

/-- Membership in `↟ x`. -/
@[simp] theorem mem_wayAboveOpen {x y : L} : y ∈ wayAboveOpen x ↔ WayBelow x y := by
  rfl

/-- `x ≤ y → ↟ y ≤ ↟ x`. -/
theorem wayAboveOpen_antitone {x y : L} (h : x ≤ y) :
    wayAboveOpen y ≤ wayAboveOpen x :=
  fun _ hz ↦ WayBelow.le_trans h hz

end ScottOpenDomain

/-! ### 2. Continuous valuations `𝒱(L)` and probabilistic power domain `𝒱_{≤ 1}(L)` -/

/-- A continuous valuation on a dcpo `L`: a Scott-continuous modular map from `ScottOpen L` to
`ℝ≥0∞` sending `⊥` to `0` (`main.tex:675-684`). -/
@[ext]
structure ContValuation (L : Type u) [PartialOrder L] [IsDcpo L] where
  /-- Valuation value on each Scott-open set. -/
  toFun : ScottOpen L → ENNReal
  /-- Strictness `μ(∅) = 0`. -/
  map_bot : toFun ⊥ = 0
  /-- Modularity `μ(U) + μ(V) = μ(U ∪ V) + μ(U ∩ V)`. -/
  modular : ∀ U V : ScottOpen L, toFun U + toFun V = toFun (U ⊔ V) + toFun (U ⊓ V)
  /-- Scott continuity (which implies monotonicity). -/
  scottContinuous : ScottContinuous toFun

section ContinuousValuations

variable {L : Type u} [PartialOrder L] [IsDcpo L]

instance instFunLikeContValuation : FunLike (ContValuation L) (ScottOpen L) ENNReal where
  coe μ := μ.toFun
  coe_injective _ _ h := ContValuation.ext h

/-- Continuous valuations are monotone. -/
theorem ContValuation.monotone (μ : ContValuation L) : Monotone μ :=
  μ.scottContinuous.monotone

/-- `μ ⊥ = 0` for any continuous valuation `μ`. -/
@[simp] theorem ContValuation.apply_bot (μ : ContValuation L) : μ ⊥ = 0 := μ.map_bot

/-- Modularity in function-coercion form. -/
theorem ContValuation.apply_modular (μ : ContValuation L) (U V : ScottOpen L) :
    μ U + μ V = μ (U ⊔ V) + μ (U ⊓ V) := μ.modular U V

/-- Pointwise order on continuous valuations (`main.tex:694`). -/
instance instPartialOrderContValuation : PartialOrder (ContValuation L) :=
  PartialOrder.lift (fun μ : ContValuation L ↦ (μ : ScottOpen L → ENNReal)) DFunLike.coe_injective

/-- Pointwise order characterization on `ContValuation L`. -/
theorem contValuation_le_iff {μ ν : ContValuation L} : μ ≤ ν ↔ ∀ U : ScottOpen L, μ U ≤ ν U :=
  Iff.rfl

/-- Pointwise supremum of a nonempty directed set of continuous valuations. -/
noncomputable def contValuationSup (D : Set (ContValuation L)) (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) : ContValuation L where
  toFun U := ⨆ μ ∈ D, μ U
  map_bot := by
    refine le_antisymm ?_ zero_le
    exact iSup₂_le fun μ _ ↦ le_of_eq μ.apply_bot
  modular U V := by
    have : Nonempty (ContValuation L) := ⟨hne.some⟩
    have hsum : ∀ A B : ScottOpen L,
        (⨆ μ ∈ D, μ A) + (⨆ μ ∈ D, μ B) = ⨆ μ ∈ D, (μ A + μ B) := fun A B ↦ by
      refine le_antisymm ?_ ?_
      · rw [ENNReal.iSup_add]
        refine iSup_le fun μ₁ ↦ ?_
        by_cases h₁ : μ₁ ∈ D
        · simp only [h₁, iSup_pos]
          rw [ENNReal.add_iSup]
          refine iSup_le fun μ₂ ↦ ?_
          by_cases h₂ : μ₂ ∈ D
          · simp only [h₂, iSup_pos]
            obtain ⟨μ₃, h₃, h₁₃, h₂₃⟩ := hdir μ₁ h₁ μ₂ h₂
            exact (add_le_add (h₁₃ A) (h₂₃ B)).trans (le_iSup₂ (f := fun μ _ ↦ μ A + μ B) μ₃ h₃)
          · simp only [h₂, iSup_false, bot_eq_zero, add_zero]
            exact le_self_add.trans (le_iSup₂ (f := fun μ _ ↦ μ A + μ B) μ₁ h₁)
        · simp only [h₁, iSup_false, bot_eq_zero, zero_add]
          exact iSup₂_le fun μ₂ h₂ ↦
            le_add_self.trans (le_iSup₂ (f := fun μ _ ↦ μ A + μ B) μ₂ h₂)
      · refine iSup₂_le fun μ hμ ↦ add_le_add (le_iSup₂ (f := fun ν _ ↦ ν A) μ hμ)
          (le_iSup₂ (f := fun ν _ ↦ ν B) μ hμ)
    rw [hsum U V, hsum (U ⊔ V) (U ⊓ V)]
    refine iSup_congr fun μ ↦ iSup_congr fun _ ↦ μ.apply_modular U V
  scottContinuous := fun {𝒟} h𝒟ne h𝒟dir {W} h𝒟lub ↦ by
    have hW : ∀ μ : ContValuation L, μ W = ⨆ U ∈ 𝒟, μ U := fun μ ↦ by
      have hlub := μ.scottContinuous h𝒟ne h𝒟dir h𝒟lub
      refine le_antisymm ?_ (iSup₂_le fun U hU ↦ hlub.1 ⟨U, hU, rfl⟩)
      exact hlub.2 (by rintro _ ⟨U, hU, rfl⟩; exact le_iSup₂ (f := fun V _ ↦ μ V) U hU)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact iSup₂_mono fun μ _ ↦ μ.monotone (h𝒟lub.1 hU)
    · intro b hb
      refine iSup₂_le fun μ hμ ↦ ?_
      rw [hW μ]
      refine iSup₂_le fun U hU ↦ ?_
      exact (le_iSup₂ (f := fun ν _ ↦ ν U) μ hμ).trans (hb ⟨U, hU, rfl⟩)

/-- `𝒱(L)` is a dcpo under the pointwise order. -/
instance instIsDcpoContValuation : IsDcpo (ContValuation L) where
  directed_has_lub D hne hdir := by
    refine ⟨contValuationSup D hne hdir, fun μ hμ U ↦ le_iSup₂ (f := fun ν _ ↦ ν U) μ hμ,
      fun ν hν U ↦ iSup₂_le fun μ hμ ↦ hν hμ U⟩

/-- Pointwise evaluation of `dSup` on `ContValuation L`. -/
theorem dSup_contValuation_apply {D : Set (ContValuation L)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) (U : ScottOpen L) :
    dSup D hne hdir U = ⨆ μ ∈ D, μ U := by
  have heq : dSup D hne hdir = contValuationSup D hne hdir :=
    dSup_eq_of_isLUB hne hdir
      ⟨fun μ hμ V ↦ le_iSup₂ (f := fun ν _ ↦ ν V) μ hμ,
       fun ν hν V ↦ iSup₂_le fun μ hμ ↦ hν hμ V⟩
  rw [heq]; rfl

/-- Zero valuation `0` (`main.tex:689`). -/
def valZero : ContValuation L where
  toFun _ := 0
  map_bot := rfl
  modular _ _ := by simp
  scottContinuous := fun {𝒟} hne _ {_} _ ↦ by
    have h : (fun _ : ScottOpen L ↦ (0 : ENNReal)) '' 𝒟 = {0} := by
      ext x
      simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ let ⟨U, hU⟩ := hne; ⟨U, hU, hx.symm⟩⟩
    rw [h]; exact isLUB_singleton

/-- Evaluation of `valZero`. -/
@[simp] theorem valZero_apply (U : ScottOpen L) : (valZero : ContValuation L) U = 0 := by rfl

/-- Addition `μ₁ + μ₂` of continuous valuations (`main.tex:687`). -/
def valAdd (μ₁ μ₂ : ContValuation L) : ContValuation L where
  toFun U := μ₁ U + μ₂ U
  map_bot := by simp [μ₁.apply_bot, μ₂.apply_bot]
  modular U V := by
    have h₁ := μ₁.apply_modular U V
    have h₂ := μ₂.apply_modular U V
    calc μ₁ U + μ₂ U + (μ₁ V + μ₂ V)
        = (μ₁ U + μ₁ V) + (μ₂ U + μ₂ V) := by ac_rfl
      _ = (μ₁ (U ⊔ V) + μ₁ (U ⊓ V)) + (μ₂ (U ⊔ V) + μ₂ (U ⊓ V)) := by rw [h₁, h₂]
      _ = μ₁ (U ⊔ V) + μ₂ (U ⊔ V) + (μ₁ (U ⊓ V) + μ₂ (U ⊓ V)) := by ac_rfl
  scottContinuous := fun {𝒟} hne hdir {W} hlub ↦ by
    have : Nonempty (ScottOpen L) := ⟨hne.some⟩
    have h₁ := μ₁.scottContinuous hne hdir hlub
    have h₂ := μ₂.scottContinuous hne hdir hlub
    have h1eq : μ₁ W = ⨆ U ∈ 𝒟, μ₁ U := le_antisymm
      (h₁.2 (by rintro _ ⟨U, hU, rfl⟩; exact le_iSup₂ (f := fun V _ ↦ μ₁ V) U hU))
      (iSup₂_le fun U hU ↦ h₁.1 ⟨U, hU, rfl⟩)
    have h2eq : μ₂ W = ⨆ U ∈ 𝒟, μ₂ U := le_antisymm
      (h₂.2 (by rintro _ ⟨U, hU, rfl⟩; exact le_iSup₂ (f := fun V _ ↦ μ₂ V) U hU))
      (iSup₂_le fun U hU ↦ h₂.1 ⟨U, hU, rfl⟩)
    refine ⟨by
      rintro _ ⟨U, hU, rfl⟩
      exact add_le_add (μ₁.monotone (hlub.1 hU)) (μ₂.monotone (hlub.1 hU)),
      fun b hb ↦ ?_⟩
    dsimp only
    rw [h1eq, h2eq, ENNReal.iSup_add]
    refine iSup_le fun U₁ ↦ ?_
    by_cases hU₁ : U₁ ∈ 𝒟
    · simp only [hU₁, iSup_pos]
      rw [ENNReal.add_iSup]
      refine iSup_le fun U₂ ↦ ?_
      by_cases hU₂ : U₂ ∈ 𝒟
      · simp only [hU₂, iSup_pos]
        obtain ⟨U₃, hU₃, h13, h23⟩ := hdir U₁ hU₁ U₂ hU₂
        exact (add_le_add (μ₁.monotone h13) (μ₂.monotone h23)).trans (hb ⟨U₃, hU₃, rfl⟩)
      · simp only [hU₂, iSup_false, bot_eq_zero, add_zero]
        exact le_self_add.trans (hb ⟨U₁, hU₁, rfl⟩)
    · simp only [hU₁, iSup_false, bot_eq_zero, zero_add]
      exact iSup₂_le fun U₂ hU₂ ↦ le_add_self.trans (hb ⟨U₂, hU₂, rfl⟩)

/-- Evaluation of `valAdd`. -/
@[simp] theorem valAdd_apply (μ₁ μ₂ : ContValuation L) (U : ScottOpen L) :
    valAdd μ₁ μ₂ U = μ₁ U + μ₂ U := by rfl

/-- Scalar multiplication `r • μ` of continuous valuations (`main.tex:688`). -/
noncomputable def valSMul (r : ENNReal) (μ : ContValuation L) : ContValuation L where
  toFun U := r * μ U
  map_bot := by simp [μ.apply_bot]
  modular U V := by rw [← mul_add, μ.apply_modular U V, mul_add]
  scottContinuous := fun {𝒟} hne hdir {W} hlub ↦ by
    have hμ := μ.scottContinuous hne hdir hlub
    have heq : μ W = ⨆ U ∈ 𝒟, μ U := le_antisymm
      (hμ.2 (by rintro _ ⟨U, hU, rfl⟩; exact le_iSup₂ (f := fun V _ ↦ μ V) U hU))
      (iSup₂_le fun U hU ↦ hμ.1 ⟨U, hU, rfl⟩)
    refine ⟨by rintro _ ⟨U, hU, rfl⟩; exact mul_le_mul_right (μ.monotone (hlub.1 hU)) r,
      fun b hb ↦ ?_⟩
    dsimp only
    rw [heq, ENNReal.mul_iSup]
    refine iSup_le fun U ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hU ↦ hb ⟨U, hU, rfl⟩

/-- Evaluation of `valSMul`. -/
@[simp] theorem valSMul_apply (r : ENNReal) (μ : ContValuation L) (U : ScottOpen L) :
    valSMul r μ U = r * μ U := by rfl

/-- Dirac valuation `δ_x` (`main.tex:692`). -/
noncomputable def diracValuation (x : L) : ContValuation L := by
  classical
  exact {
    toFun := fun U ↦ if x ∈ U then 1 else 0
    map_bot := by simp
    modular := fun U V ↦ by
      by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;> simp [hxU, hxV]
    scottContinuous := fun {𝒟} _ _ {W} hlub ↦ by
      refine ⟨by
        rintro _ ⟨U, hU, rfl⟩
        by_cases hxU : x ∈ U
        · have hxW : x ∈ W := hlub.1 hU hxU
          simp [hxU, hxW]
        · simp [hxU],
        fun b hb ↦ ?_⟩
      by_cases hxW : x ∈ W
      · simp only [hxW, ↓reduceIte]
        have hW_eq : W = sSupScottOpen 𝒟 := hlub.unique (isLUB_sSupScottOpen 𝒟)
        rw [hW_eq] at hxW
        rcases mem_iUnion₂.mp hxW with ⟨U, hU, hxU⟩
        have hxU' : x ∈ U := hxU
        have hle := hb ⟨U, hU, rfl⟩
        simpa [hxU'] using hle
      · simp [hxW]
  }

/-- Evaluation of `diracValuation`. -/
theorem diracValuation_apply (x : L) (U : ScottOpen L) [Decidable (x ∈ U)] :
    diracValuation x U = if x ∈ U then 1 else 0 := by
  change (@ite ENNReal (x ∈ U) (Classical.propDecidable _) 1 0) = _
  split_ifs <;> rfl

/-- `diracValuation x ⊤ = 1`. -/
@[simp] theorem diracValuation_top (x : L) : diracValuation x ⊤ = 1 := by
  classical
  simp [diracValuation_apply]

end ContinuousValuations

/-- The probabilistic power domain `𝒱_{≤ 1}(L) = { μ ∈ 𝒱(L) | μ(L) ≤ 1 }` (`main.tex:694`). -/
abbrev SubprobValuation (L : Type u) [PartialOrder L] [IsDcpo L] : Type u :=
  { μ : ContValuation L // μ ⊤ ≤ 1 }

section SubprobValuations

variable {L : Type u} [PartialOrder L] [IsDcpo L]

/-- `{ μ : ContValuation L | μ ⊤ ≤ 1 }` is closed under directed suprema. -/
theorem dirSupClosed_subprobValuation :
    DirSupClosed { μ : ContValuation L | μ ⊤ ≤ 1 } := by
  intro D hsub hne hdir u hu
  have hEq : u = dSup D hne hdir := (dSup_eq_of_isLUB hne hdir hu).symm
  change u ⊤ ≤ 1
  rw [hEq, dSup_contValuation_apply hne hdir ⊤]
  exact iSup₂_le fun μ hμ ↦ hsub hμ

/-- `𝒱_{≤ 1}(L)` is a dcpo. -/
instance instIsDcpoSubprobValuation : IsDcpo (SubprobValuation L) :=
  isDcpo_subtype_of_dirSupClosed dirSupClosed_subprobValuation

/-- Pointwise evaluation of `dSup` on `SubprobValuation L`. -/
theorem dSup_subprobValuation_apply {D : Set (SubprobValuation L)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) (U : ScottOpen L) :
    (dSup D hne hdir).1 U = ⨆ μ ∈ D, μ.1 U := by
  have hval : IsLUB (Subtype.val '' D) (dSup D hne hdir).1 :=
    scottContinuous_subtype_val_of_dirSupClosed dirSupClosed_subprobValuation hne hdir
      (isLUB_dSup hne hdir)
  have hEq : (dSup D hne hdir).1 = dSup (Subtype.val '' D) (hne.image _)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) :=
    (dSup_eq_of_isLUB _ _ hval).symm
  rw [hEq, dSup_contValuation_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ν hν ↦ ?_
    rcases hν with ⟨μ, hμ, rfl⟩
    exact le_iSup₂ (f := fun μ _ ↦ μ.1 U) μ hμ
  · refine iSup₂_le fun μ hμ ↦ ?_
    have hmem : μ.1 ∈ Subtype.val '' D := ⟨μ, hμ, rfl⟩
    exact le_iSup₂ (f := fun ν _ ↦ ν U) μ.1 hmem

/-- Zero subprobability valuation `0` (`main.tex:699`). -/
def subprobZero : SubprobValuation L := ⟨valZero, by simp⟩

/-- Evaluation of `subprobZero`. -/
@[simp] theorem subprobZero_apply (U : ScottOpen L) : (subprobZero (L := L)).1 U = 0 := by rfl

/-- `0 ≤ μ` for every `μ ∈ 𝒱_{≤ 1}(L)`. -/
theorem subprobZero_le (μ : SubprobValuation L) : subprobZero ≤ μ := fun _ ↦ zero_le

/-- `0 ≪ μ` for every `μ ∈ 𝒱_{≤ 1}(L)`. -/
theorem subprobZero_wayBelow (μ : SubprobValuation L) : WayBelow subprobZero μ :=
  wayBelow_of_isBot subprobZero_le

/-- Scalar multiplication `r • μ` on `𝒱_{≤ 1}(L)` for `r ∈ [0, 1]` (`main.tex:699`). -/
noncomputable def subprobSMul (r : unitInterval) (μ : SubprobValuation L) : SubprobValuation L :=
  ⟨valSMul (ENNReal.ofReal r.1) μ.1, by
    change ENNReal.ofReal r.1 * μ.1 ⊤ ≤ 1
    calc ENNReal.ofReal r.1 * μ.1 ⊤ ≤ ENNReal.ofReal 1 * 1 :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal r.2.2) μ.2
      _ = 1 := by simp⟩

/-- Evaluation of `subprobSMul`. -/
@[simp] theorem subprobSMul_apply (r : unitInterval) (μ : SubprobValuation L) (U : ScottOpen L) :
    (subprobSMul r μ).1 U = ENNReal.ofReal r.1 * μ.1 U := by rfl

/-- Convex combination `μ₁ +_r μ₂ = r μ₁ + (1 - r) μ₂` on `𝒱_{≤ 1}(L)` (`main.tex:698`). -/
noncomputable def subprobBary (r : unitInterval) (μ₁ μ₂ : SubprobValuation L) :
    SubprobValuation L :=
  ⟨valAdd (valSMul (ENNReal.ofReal r.1) μ₁.1) (valSMul (ENNReal.ofReal (1 - r.1)) μ₂.1), by
    change ENNReal.ofReal r.1 * μ₁.1 ⊤ + ENNReal.ofReal (1 - r.1) * μ₂.1 ⊤ ≤ 1
    calc ENNReal.ofReal r.1 * μ₁.1 ⊤ + ENNReal.ofReal (1 - r.1) * μ₂.1 ⊤
        ≤ ENNReal.ofReal r.1 * 1 + ENNReal.ofReal (1 - r.1) * 1 :=
          add_le_add (mul_le_mul_right μ₁.2 _) (mul_le_mul_right μ₂.2 _)
      _ = ENNReal.ofReal (r.1 + (1 - r.1)) := by
          simp only [mul_one, ← ENNReal.ofReal_add r.2.1 (sub_nonneg.mpr r.2.2)]
      _ = 1 := by norm_num⟩

/-- Evaluation of `subprobBary`. -/
@[simp] theorem subprobBary_apply (r : unitInterval) (μ₁ μ₂ : SubprobValuation L)
    (U : ScottOpen L) :
    (subprobBary r μ₁ μ₂).1 U =
      ENNReal.ofReal r.1 * μ₁.1 U + ENNReal.ofReal (1 - r.1) * μ₂.1 U := by rfl

/-- Dirac unit `η_L : L → 𝒱_{≤ 1}(L)` (`main.tex:697`). -/
noncomputable def subprobDirac (x : L) : SubprobValuation L :=
  ⟨diracValuation x, by simp⟩

/-- Evaluation of `subprobDirac`. -/
theorem subprobDirac_apply (x : L) (U : ScottOpen L) [Decidable (x ∈ U)] :
    (subprobDirac x).1 U = if x ∈ U then 1 else 0 :=
  diracValuation_apply x U

/-- `η_L : L → 𝒱_{≤ 1}(L)` is Scott continuous. -/
theorem subprobDirac_scottContinuous : ScottContinuous (subprobDirac (L := L)) := by
  classical
  intro D hne hdir u hlub
  refine ⟨?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩ U
    by_cases h : d ∈ U
    · have hu : u ∈ U := U.isUpper (hlub.1 hd) h
      simp [subprobDirac_apply, h, hu]
    · simp [subprobDirac_apply, h]
  · intro ν hν U
    by_cases hu : u ∈ U
    · simp only [subprobDirac_apply, hu, ↓reduceIte]
      obtain ⟨d, hd, hdU⟩ := U.dirSupInacc hne hdir hlub hu
      have hdU' : d ∈ U := hdU
      have hle := hν ⟨d, hd, rfl⟩ U
      simpa [subprobDirac_apply, hdU'] using hle
    · simp [subprobDirac_apply, hu]

/-- Helper: `ENNReal.ofReal ∘ Subtype.val : unitInterval → ENNReal` is Scott continuous. -/
theorem scottContinuous_ofReal_unitInterval :
    ScottContinuous (fun r : unitInterval ↦ ENNReal.ofReal r.1) := by
  intro D _ _ u hlub
  refine ⟨by rintro _ ⟨r, hr, rfl⟩; exact ENNReal.ofReal_le_ofReal (hlub.1 hr), fun b hb ↦ ?_⟩
  by_cases hbtop : b = ⊤
  · simp [hbtop]
  · have hbr : ∀ r ∈ D, r.1 ≤ b.toReal := fun r hr ↦ by
      have hle := hb ⟨r, hr, rfl⟩
      rw [← ENNReal.ofReal_toReal hbtop] at hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    have hu_le : u.1 ≤ b.toReal := by
      by_cases h1 : b.toReal ≤ 1
      · let ub : unitInterval := ⟨b.toReal, ENNReal.toReal_nonneg, h1⟩
        exact hlub.2 (show ub ∈ upperBounds D from hbr)
      · linarith [u.2.2]
    rw [← ENNReal.ofReal_toReal hbtop]
    exact ENNReal.ofReal_le_ofReal hu_le

/-- `subprobSMul` is jointly Scott continuous on `unitInterval × SubprobValuation L`. -/
theorem subprobSMul_scottContinuous :
    ScottContinuous (fun p : unitInterval × SubprobValuation L ↦ subprobSMul p.1 p.2) := by
  intro D hne hdir u hlub
  refine ⟨by
    rintro _ ⟨p, hp, rfl⟩ U
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hlub.1 hp).1) ((hlub.1 hp).2 U),
    fun ν hν U ↦ ?_⟩
  have hfst : IsLUB (Prod.fst '' D) u.1 :=
    ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hlub.1 hp).1,
     fun a ha ↦ (hlub.2 (show (a, u.2) ∈ upperBounds D from
       fun p hp ↦ ⟨ha ⟨p, hp, rfl⟩, (hlub.1 hp).2⟩)).1⟩
  have h2_lub : IsLUB (Prod.snd '' D) u.2 :=
    ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hlub.1 hp).2,
     fun b hb ↦ (hlub.2 (show (u.1, b) ∈ upperBounds D from
       fun p hp ↦ ⟨(hlub.1 hp).1, hb ⟨p, hp, rfl⟩⟩)).2⟩
  have h1 := scottContinuous_ofReal_unitInterval (hne.image Prod.fst)
    (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.1)) hfst
  have h2_val : u.2.1 U = ⨆ p ∈ D, p.2.1 U := by
    have hEq := dSup_eq_of_isLUB (hne.image Prod.snd)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.2)) h2_lub
    rw [← hEq, dSup_subprobValuation_apply]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ ↦ ?_
      rcases hμ with ⟨p, hp, rfl⟩
      exact le_iSup₂ (f := fun p _ ↦ p.2.1 U) p hp
    · refine iSup₂_le fun p hp ↦ ?_
      have hmem : p.2 ∈ Prod.snd '' D := ⟨p, hp, rfl⟩
      exact le_iSup₂ (f := fun μ _ ↦ μ.1 U) p.2 hmem
  have h1_val : ENNReal.ofReal u.1.1 = ⨆ p ∈ D, ENNReal.ofReal p.1.1 := by
    refine le_antisymm ?_ (iSup₂_le fun p hp ↦ ENNReal.ofReal_le_ofReal (hlub.1 hp).1)
    refine h1.2 ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact le_iSup₂ (f := fun q _ ↦ ENNReal.ofReal q.1.1) p hp
  change ENNReal.ofReal u.1.1 * u.2.1 U ≤ ν.1 U
  rw [h1_val, h2_val, ENNReal.iSup_mul]
  refine iSup_le fun p₁ ↦ ?_
  rw [ENNReal.iSup_mul]
  refine iSup_le fun hp₁ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun p₂ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hp₂ ↦ ?_
  obtain ⟨p₃, hp₃, h13, h23⟩ := hdir p₁ hp₁ p₂ hp₂
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal h13.1) (h23.2 U)).trans (hν ⟨p₃, hp₃, rfl⟩ U)

/-- `subprobBary r` is jointly Scott continuous on `SubprobValuation L × SubprobValuation L`. -/
theorem subprobBary_scottContinuous (r : unitInterval) :
    ScottContinuous (fun p : SubprobValuation L × SubprobValuation L ↦ subprobBary r p.1 p.2) := by
  intro D hne hdir u hlub
  have : Nonempty (SubprobValuation L × SubprobValuation L) := ⟨hne.some⟩
  refine ⟨by
    rintro _ ⟨p, hp, rfl⟩ U
    exact add_le_add (mul_le_mul_right ((hlub.1 hp).1 U) _)
      (mul_le_mul_right ((hlub.1 hp).2 U) _),
    fun ν hν U ↦ ?_⟩
  have hfst : IsLUB (Prod.fst '' D) u.1 :=
    ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hlub.1 hp).1,
     fun a ha ↦ (hlub.2 (show (a, u.2) ∈ upperBounds D from
       fun p hp ↦ ⟨ha ⟨p, hp, rfl⟩, (hlub.1 hp).2⟩)).1⟩
  have hsnd : IsLUB (Prod.snd '' D) u.2 :=
    ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hlub.1 hp).2,
     fun b hb ↦ (hlub.2 (show (u.1, b) ∈ upperBounds D from
       fun p hp ↦ ⟨(hlub.1 hp).1, hb ⟨p, hp, rfl⟩⟩)).2⟩
  have h1_val : u.1.1 U = ⨆ p ∈ D, p.1.1 U := by
    have hEq := dSup_eq_of_isLUB (hne.image Prod.fst)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.1)) hfst
    rw [← hEq, dSup_subprobValuation_apply]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ ↦ ?_
      rcases hμ with ⟨p, hp, rfl⟩
      exact le_iSup₂ (f := fun q _ ↦ q.1.1 U) p hp
    · refine iSup₂_le fun p hp ↦ ?_
      have hmem : p.1 ∈ Prod.fst '' D := ⟨p, hp, rfl⟩
      exact le_iSup₂ (f := fun μ _ ↦ μ.1 U) p.1 hmem
  have h2_val : u.2.1 U = ⨆ p ∈ D, p.2.1 U := by
    have hEq := dSup_eq_of_isLUB (hne.image Prod.snd)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.2)) hsnd
    rw [← hEq, dSup_subprobValuation_apply]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ ↦ ?_
      rcases hμ with ⟨p, hp, rfl⟩
      exact le_iSup₂ (f := fun q _ ↦ q.2.1 U) p hp
    · refine iSup₂_le fun p hp ↦ ?_
      have hmem : p.2 ∈ Prod.snd '' D := ⟨p, hp, rfl⟩
      exact le_iSup₂ (f := fun μ _ ↦ μ.1 U) p.2 hmem
  change ENNReal.ofReal r.1 * u.1.1 U + ENNReal.ofReal (1 - r.1) * u.2.1 U ≤ ν.1 U
  rw [h1_val, h2_val, ENNReal.mul_iSup, ENNReal.mul_iSup, ENNReal.iSup_add]
  refine iSup_le fun p₁ ↦ ?_
  by_cases hp₁ : p₁ ∈ D
  · rw [ENNReal.mul_iSup]
    simp only [hp₁, iSup_pos]
    rw [ENNReal.add_iSup]
    refine iSup_le fun p₂ ↦ ?_
    rw [ENNReal.mul_iSup]
    by_cases hp₂ : p₂ ∈ D
    · simp only [hp₂, iSup_pos]
      obtain ⟨p₃, hp₃, h13, h23⟩ := hdir p₁ hp₁ p₂ hp₂
      exact (add_le_add (mul_le_mul_right (h13.1 U) _) (mul_le_mul_right (h23.2 U) _)).trans
        (hν ⟨p₃, hp₃, rfl⟩ U)
    · simp only [hp₂, iSup_false, bot_eq_zero, add_zero]
      exact le_self_add.trans (hν ⟨p₁, hp₁, rfl⟩ U)
  · rw [ENNReal.mul_iSup]
    simp only [hp₁, iSup_false, bot_eq_zero, zero_add]
    refine iSup_le fun p₂ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hp₂ ↦ le_add_self.trans (hν ⟨p₂, hp₂, rfl⟩ U)

/-! ### 3. Simple valuations -/

/-- Simple continuous valuation `∑ i ∈ s, r_i δ_{x_i}` (`main.tex:693`). -/
noncomputable def simpleVal {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (x : ι → L) : ContValuation L := by
  classical
  exact {
    toFun := fun U ↦ ∑ i ∈ s, if x i ∈ U then ENNReal.ofReal (r i) else 0
    map_bot := by simp
    modular := fun U V ↦ by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hU : x i ∈ U <;> by_cases hV : x i ∈ V <;> simp [hU, hV]
    scottContinuous := fun {𝒟} _ hdir {W} hlub ↦ by
      have hterm : ∀ i ∈ s,
          IsLUB ((fun U ↦ if x i ∈ U then ENNReal.ofReal (r i) else 0) '' 𝒟)
            (if x i ∈ W then ENNReal.ofReal (r i) else 0) := fun i _ ↦ by
        refine ⟨by
          rintro _ ⟨U, hU, rfl⟩
          by_cases hxU : x i ∈ U
          · have hxW : x i ∈ W := hlub.1 hU hxU
            simp [hxU, hxW]
          · simp [hxU],
          fun b hb ↦ ?_⟩
        by_cases hxW : x i ∈ W
        · simp only [hxW, ↓reduceIte]
          have hW_eq : W = sSupScottOpen 𝒟 := hlub.unique (isLUB_sSupScottOpen 𝒟)
          rw [hW_eq] at hxW
          rcases mem_iUnion₂.mp hxW with ⟨U, hU, hxU⟩
          have hxU' : x i ∈ U := hxU
          simpa [hxU'] using hb ⟨U, hU, rfl⟩
        · simp [hxW]
      refine ⟨by
        rintro _ ⟨U, hU, rfl⟩
        exact Finset.sum_le_sum fun i hi ↦ (hterm i hi).1 ⟨U, hU, rfl⟩,
        fun b hb ↦ ?_⟩
      have hind : ∀ T : Finset ι, (∀ i ∈ T, 0 ≤ r i) →
          ∀ B : ENNReal, (∀ U ∈ 𝒟, ∑ i ∈ T, (if x i ∈ U then ENNReal.ofReal (r i) else 0) ≤ B) →
          ∑ i ∈ T, (if x i ∈ W then ENNReal.ofReal (r i) else 0) ≤ B := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ _ _; simp
        | @insert a T ha ih =>
          intro hT B hB
          rw [Finset.sum_insert ha]
          by_cases hxa : x a ∈ W
          · simp only [hxa, ↓reduceIte]
            have hW_eq : W = sSupScottOpen 𝒟 := hlub.unique (isLUB_sSupScottOpen 𝒟)
            have hxa' : x a ∈ sSupScottOpen 𝒟 := hW_eq ▸ hxa
            rcases mem_iUnion₂.mp hxa' with ⟨Ua, hUa, hxaUa⟩
            have hxaUa' : x a ∈ Ua := hxaUa
            have hsub : ∀ U ∈ 𝒟, ∃ V ∈ 𝒟, U ≤ V ∧ Ua ≤ V := fun U hU ↦ hdir U hU Ua hUa
            have hTfin : (∑ i ∈ T, if x i ∈ W then ENNReal.ofReal (r i) else 0) =
                ⨆ U ∈ 𝒟, ∑ i ∈ T, if x i ∈ U then ENNReal.ofReal (r i) else 0 := by
              refine le_antisymm ?_ ?_
              · exact ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)) _ fun U hU ↦
                  le_iSup₂ (f := fun V _ ↦ ∑ i ∈ T, if x i ∈ V then ENNReal.ofReal (r i) else 0)
                    U hU
              · refine iSup₂_le fun U hU ↦ Finset.sum_le_sum fun i hi ↦ ?_
                by_cases hxi : x i ∈ U
                · have hxiW : x i ∈ W := hlub.1 hU hxi
                  simp [hxi, hxiW]
                · simp [hxi]
            have : Nonempty (ScottOpen L) := ⟨Ua⟩
            rw [hTfin, ENNReal.add_iSup]
            refine iSup_le fun U ↦ ?_
            by_cases hU : U ∈ 𝒟
            · simp only [hU, iSup_pos]
              obtain ⟨V, hV, hUV, hUaV⟩ := hsub U hU
              have hxaV : x a ∈ V := hUaV hxaUa'
              have hle1 : ∑ i ∈ T, (if x i ∈ U then ENNReal.ofReal (r i) else 0) ≤
                  ∑ i ∈ T, (if x i ∈ V then ENNReal.ofReal (r i) else 0) :=
                Finset.sum_le_sum fun i _ ↦ by
                  by_cases hxi : x i ∈ U
                  · have hxiV : x i ∈ V := hUV hxi
                    simp [hxi, hxiV]
                  · simp [hxi]
              have hle2 := hB V hV
              rw [Finset.sum_insert ha] at hle2
              simp only [hxaV, ↓reduceIte] at hle2
              exact (add_le_add_right hle1 _).trans hle2
            · simp only [hU, iSup_false, bot_eq_zero, add_zero]
              have hle2 := hB Ua hUa
              rw [Finset.sum_insert ha] at hle2
              simp only [hxaUa', ↓reduceIte] at hle2
              exact le_self_add.trans hle2
          · simp only [hxa, ↓reduceIte, zero_add]
            refine ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)) B fun U hU ↦ ?_
            have hle := hB U hU
            rw [Finset.sum_insert ha] at hle
            exact le_trans le_add_self hle
      exact hind s hr b fun U hU ↦ hb ⟨U, hU, rfl⟩
  }

/-- Evaluation of `simpleVal`. -/
theorem simpleVal_apply {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (x : ι → L) (U : ScottOpen L) [DecidablePred fun i ↦ x i ∈ U] :
    simpleVal s r hr x U = ∑ i ∈ s, if x i ∈ U then ENNReal.ofReal (r i) else 0 := by
  change (∑ i ∈ s, @ite ENNReal (x i ∈ U) (Classical.propDecidable _) (ENNReal.ofReal (r i)) 0) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

private theorem ofReal_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ENNReal.ofReal_add (hf a (Finset.mem_insert_self a t))
        (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Evaluation of `simpleVal` as `ENNReal.ofReal` of a filtered real sum. -/
theorem simpleVal_apply_ofReal {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (x : ι → L) (U : ScottOpen L) [DecidablePred fun i ↦ x i ∈ U] :
    simpleVal s r hr x U = ENNReal.ofReal (∑ i ∈ s.filter (fun i ↦ x i ∈ U), r i) := by
  rw [simpleVal_apply, Finset.sum_filter, ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i ∈ U <;> simp [h]
  · intro i hi
    by_cases h : x i ∈ U
    · simp [h, hr i hi]
    · simp [h]

/-- Simple subprobability valuation `∑ i ∈ s, r_i δ_{x_i} ∈ 𝒱_{≤ 1}(L)` (`main.tex:693`). -/
noncomputable def subprobSimpleVal {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (x : ι → L) : SubprobValuation L :=
  ⟨simpleVal s r hr x, by
    classical
    rw [simpleVal_apply_ofReal]
    have hfilt : s.filter (fun i ↦ x i ∈ (⊤ : ScottOpen L)) = s := by
      ext i; simp
    rw [hfilt]
    exact (ENNReal.ofReal_le_ofReal hsum).trans (by simp)⟩

/-- Evaluation of `subprobSimpleVal`. -/
theorem subprobSimpleVal_apply {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (x : ι → L) (U : ScottOpen L)
    [DecidablePred fun i ↦ x i ∈ U] :
    (subprobSimpleVal s r hr hsum x).1 U =
      ∑ i ∈ s, if x i ∈ U then ENNReal.ofReal (r i) else 0 :=
  simpleVal_apply s r hr x U

/-- Evaluation of `subprobSimpleVal` as `ENNReal.ofReal` of a filtered real sum. -/
theorem subprobSimpleVal_apply_ofReal {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (x : ι → L) (U : ScottOpen L)
    [DecidablePred fun i ↦ x i ∈ U] :
    (subprobSimpleVal s r hr hsum x).1 U =
      ENNReal.ofReal (∑ i ∈ s.filter (fun i ↦ x i ∈ U), r i) :=
  simpleVal_apply_ofReal s r hr x U

/-- Real value of `subprobSimpleVal` on a Scott-open set. -/
theorem subprobSimpleVal_toReal {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (x : ι → L) (U : ScottOpen L)
    [DecidablePred fun i ↦ x i ∈ U] :
    ((subprobSimpleVal s r hr hsum x).1 U).toReal = ∑ i ∈ s.filter (fun i ↦ x i ∈ U), r i := by
  change (simpleVal s r hr x U).toReal = _
  rw [simpleVal_apply_ofReal, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i hi ↦ hr i (Finset.mem_filter.mp hi).1

/-- Predicate `V_s(L)` of simple subprobability valuations with positive weights (`main.tex:693,
762`). Every finite nonnegative linear combination `∑_{i ∈ s} r_i δ_{x_i}` with `∑ r_i ≤ 1`
satisfies `IsSimpleValuation` (via `isSimpleValuation_subprobSimpleVal`). -/
@[expose] def IsSimpleValuation (μ : SubprobValuation L) : Prop :=
  ∃ (n : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ 1) (x : Fin n → L),
    μ = subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x

/-- `0` is a simple valuation. -/
theorem isSimpleValuation_zero : IsSimpleValuation (subprobZero (L := L)) := by
  refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp, Fin.elim0, ?_⟩
  apply Subtype.ext; apply DFunLike.ext; intro U
  classical
  simp [subprobZero, subprobSimpleVal_apply]

/-- Every Dirac valuation `δ_x` is simple. -/
theorem isSimpleValuation_dirac (x : L) : IsSimpleValuation (subprobDirac x) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ one_pos, by simp, fun _ ↦ x, ?_⟩
  apply Subtype.ext; apply DFunLike.ext; intro U
  classical
  simp [subprobDirac_apply, subprobSimpleVal_apply]

/-- Any `subprobSimpleVal` with nonnegative weights satisfies `IsSimpleValuation`. -/
theorem isSimpleValuation_subprobSimpleVal {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (x : ι → L) :
    IsSimpleValuation (subprobSimpleVal s r hr hsum x) := by
  classical
  let sPos := s.filter (fun i ↦ 0 < r i)
  let e : Fin sPos.card ≃ sPos := (Fintype.equivFinOfCardEq (Fintype.card_coe sPos)).symm
  refine ⟨sPos.card, fun k ↦ r (e k).1, fun k ↦ (Finset.mem_filter.mp (e k).2).2, ?_,
    fun k ↦ x (e k).1, ?_⟩
  · have h1 : ∑ k : Fin sPos.card, r (e k).1 = ∑ i ∈ sPos, r i := by
      rw [← Finset.sum_attach sPos r, ← Finset.univ_eq_attach]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
      (fun i hi _ ↦ hr i hi)).trans hsum
  · apply Subtype.ext; apply DFunLike.ext; intro U
    rw [subprobSimpleVal_apply, subprobSimpleVal_apply]
    have h1 : ∑ k : Fin sPos.card, (if x (e k).1 ∈ U then ENNReal.ofReal (r (e k).1) else 0) =
        ∑ i ∈ sPos, (if x i ∈ U then ENNReal.ofReal (r i) else 0) := by
      rw [← Finset.sum_attach sPos (fun i ↦ if x i ∈ U then ENNReal.ofReal (r i) else 0),
        ← Finset.univ_eq_attach]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ s) fun i hi hnot ↦ ?_
    have hle0 : r i ≤ 0 := by
      have : ¬ 0 < r i := fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      linarith
    have h0 : r i = 0 := le_antisymm hle0 (hr i hi)
    simp [h0]

/-- `IsSimpleValuation` is closed under `subprobSMul`. -/
theorem isSimpleValuation_smul {μ : SubprobValuation L} (hμ : IsSimpleValuation μ)
    (t : unitInterval) : IsSimpleValuation (subprobSMul t μ) := by
  rcases hμ with ⟨n, r, hr, hsum, x, rfl⟩
  have heq : subprobSMul t (subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x) =
      subprobSimpleVal Finset.univ (fun i ↦ t.1 * r i)
        (fun i _ ↦ mul_nonneg t.2.1 (le_of_lt (hr i)))
        (by
          rw [← Finset.mul_sum]
          calc t.1 * ∑ i, r i ≤ 1 * 1 := mul_le_mul t.2.2 hsum
                (Finset.sum_nonneg fun i _ ↦ le_of_lt (hr i)) zero_le_one
            _ = 1 := one_mul 1)
        x := by
    apply Subtype.ext; apply DFunLike.ext; intro U
    classical
    rw [subprobSMul_apply, subprobSimpleVal_apply, subprobSimpleVal_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i ∈ U
    · simp [h, ENNReal.ofReal_mul t.2.1]
    · simp [h]
  rw [heq]
  exact isSimpleValuation_subprobSimpleVal _ _ _ _ _

/-- `IsSimpleValuation` is closed under `subprobBary`. -/
theorem isSimpleValuation_bary {μ₁ μ₂ : SubprobValuation L} (h₁ : IsSimpleValuation μ₁)
    (h₂ : IsSimpleValuation μ₂) (t : unitInterval) :
    IsSimpleValuation (subprobBary t μ₁ μ₂) := by
  rcases h₁ with ⟨n₁, r₁, hr₁, hsum₁, x₁, rfl⟩
  rcases h₂ with ⟨n₂, r₂, hr₂, hsum₂, x₂, rfl⟩
  let r : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j)
  let x : Fin n₁ ⊕ Fin n₂ → L := Sum.elim x₁ x₂
  have hr : ∀ k ∈ (Finset.univ : Finset (Fin n₁ ⊕ Fin n₂)), 0 ≤ r k := by
    intro k _
    cases k with
    | inl i => exact mul_nonneg t.2.1 (le_of_lt (hr₁ i))
    | inr j => exact mul_nonneg (sub_nonneg.mpr t.2.2) (le_of_lt (hr₂ j))
  have hsum : ∑ k : Fin n₁ ⊕ Fin n₂, r k ≤ 1 := by
    rw [Fintype.sum_sum_type]
    simp only [r, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    have h1 : t.1 * ∑ i, r₁ i ≤ t.1 * 1 := mul_le_mul_of_nonneg_left hsum₁ t.2.1
    have h2 : (1 - t.1) * ∑ j, r₂ j ≤ (1 - t.1) * 1 :=
      mul_le_mul_of_nonneg_left hsum₂ (sub_nonneg.mpr t.2.2)
    linarith
  have heq : subprobBary t
      (subprobSimpleVal Finset.univ r₁ (fun i _ ↦ le_of_lt (hr₁ i)) hsum₁ x₁)
      (subprobSimpleVal Finset.univ r₂ (fun j _ ↦ le_of_lt (hr₂ j)) hsum₂ x₂) =
      subprobSimpleVal Finset.univ r hr hsum x := by
    apply Subtype.ext; apply DFunLike.ext; intro U
    classical
    rw [subprobBary_apply, subprobSimpleVal_apply, subprobSimpleVal_apply, subprobSimpleVal_apply,
      Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : x₁ i ∈ U
      · simp [x, r, h, ENNReal.ofReal_mul t.2.1]
      · simp [x, h]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : x₂ j ∈ U
      · simp [x, r, h, ENNReal.ofReal_mul (sub_nonneg.mpr t.2.2)]
      · simp [x, h]
  rw [heq]
  exact isSimpleValuation_subprobSimpleVal _ _ _ _ _

end SubprobValuations

/-! ### 4. Jones's Splitting Lemma (`SpltingLema1`, `main.tex:751-757`) -/

section SplittingLemma

open Matrix

variable {L : Type u} [PartialOrder L] [IsDcpo L]

/-- Weighted Hall inequality via finite layer-cake induction. -/
private theorem weighted_hall_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rel : ι → κ → Prop) [DecidableRel rel]
    {r : ι → ℝ} {s : κ → ℝ} (hs : ∀ j, 0 ≤ s j)
    (hHall : ∀ S : Finset ι,
      ∑ i ∈ S, r i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ ∃ i ∈ S, rel i j), s j)
    {u : ι → ℝ} {β : κ → ℝ} (hu : ∀ i, 0 ≤ u i) (hβ : ∀ j, 0 ≤ β j)
    (hub : ∀ i j, rel i j → u i ≤ β j) :
    ∑ i, u i * r i ≤ ∑ j, β j * s j := by
  classical
  have hmain : ∀ n : ℕ, ∀ (u : ι → ℝ) (β : κ → ℝ),
      (Finset.univ.filter (fun i ↦ 0 < u i)).card ≤ n →
      (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ β j) → (∀ i j, rel i j → u i ≤ β j) →
      ∑ i, u i * r i ≤ ∑ j, β j * s j := by
    intro n
    induction n with
    | zero =>
      intro u β hcard hu hβ _
      have hSempty : Finset.univ.filter (fun i ↦ 0 < u i) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hu0 : ∀ i, u i = 0 := fun i ↦ by
        have hnot : ¬ 0 < u i := fun hpos ↦ by
          have : i ∈ Finset.univ.filter (fun i ↦ 0 < u i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
          rw [hSempty] at this
          exact Finset.notMem_empty i this
        linarith [hu i]
      simp only [hu0, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβ j) (hs j)
    | succ n ih =>
      intro u β hcard hu hβ hub
      let S := Finset.univ.filter (fun i ↦ 0 < u i)
      by_cases hSne : S.Nonempty
      · obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S u hSne
        let m : ℝ := u i₀
        have hmpos : 0 < m := (Finset.mem_filter.mp hi₀S).2
        let N := Finset.univ.filter (fun j ↦ ∃ i ∈ S, rel i j)
        let u' : ι → ℝ := fun i ↦ if i ∈ S then u i - m else 0
        let β' : κ → ℝ := fun j ↦ if j ∈ N then β j - m else β j
        have hu' : ∀ i, 0 ≤ u' i := fun i ↦ by
          dsimp only [u']
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]; linarith [hmin i hi]
          · simp [hi]
        have hβ' : ∀ j, 0 ≤ β' j := fun j ↦ by
          dsimp only [β']
          by_cases hj : j ∈ N
          · simp only [hj, ↓reduceIte]
            obtain ⟨i, hiS, hij⟩ := (Finset.mem_filter.mp hj).2
            linarith [hmin i hiS, hub i j hij]
          · simp [hj, hβ j]
        have hub' : ∀ i j, rel i j → u' i ≤ β' j := fun i j hij ↦ by
          dsimp only [u', β']
          by_cases hi : i ∈ S
          · have hj : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, hij⟩
            simp only [hi, hj, ↓reduceIte]
            linarith [hub i j hij]
          · simp only [hi, ↓reduceIte]
            by_cases hj : j ∈ N
            · simp only [hj, ↓reduceIte]
              obtain ⟨i', hi'S, hi'j⟩ := (Finset.mem_filter.mp hj).2
              linarith [hmin i' hi'S, hub i' j hi'j]
            · simp [hj, hβ j]
        have hsub : Finset.univ.filter (fun i ↦ 0 < u' i) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
          · have hpos : 0 < u' i := (Finset.mem_filter.mp hi).2
            by_contra hnot
            simp [u', hnot] at hpos
          · have : i₀ ∈ Finset.univ.filter (fun i ↦ 0 < u' i) := heq ▸ hi₀S
            have hpos := (Finset.mem_filter.mp this).2
            simp [u', hi₀S, m] at hpos
        have hcard' : (Finset.univ.filter (fun i ↦ 0 < u' i)).card ≤ n :=
          Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub).trans_le hcard)
        have hih := ih u' β' hcard' hu' hβ' hub'
        have hHallm : m * ∑ i ∈ S, r i ≤ m * ∑ j ∈ N, s j :=
          mul_le_mul_of_nonneg_left (hHall S) (le_of_lt hmpos)
        have hL : ∑ i, u i * r i = ∑ i, u' i * r i + m * ∑ i ∈ S, r i := by
          have hSsum : m * ∑ i ∈ S, r i = ∑ i : ι, if i ∈ S then m * r i else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_filter (s := Finset.univ) (p := fun i ↦ i ∈ S)]
            simp
          rw [hSsum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ S
          · simp only [u', hi, ↓reduceIte]; ring
          · have hui0 : u i = 0 := by
              have hnot : ¬ 0 < u i := fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
              linarith [hu i]
            simp [u', hi, hui0]
        have hR : ∑ j, β j * s j = ∑ j, β' j * s j + m * ∑ j ∈ N, s j := by
          have hNsum : m * ∑ j ∈ N, s j = ∑ j : κ, if j ∈ N then m * s j else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_filter (s := Finset.univ) (p := fun j ↦ j ∈ N)]
            simp
          rw [hNsum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ N
          · simp only [β', hj, ↓reduceIte]; ring
          · simp [β', hj]
        linarith
      · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        exact ih u β (by change S.card ≤ n; rw [hSempty]; simp) hu hβ hub
  exact hmain (Fintype.card ι) u β (Finset.card_filter_le _ _) hu hβ hub

/-- Lemma `SpltingLema1` (`main.tex:751-757`, Jones's Splitting Lemma): for two simple
subprobability valuations `∑_{i ∈ I} r_i δ_{x_i}` and `∑_{j ∈ J} s_j δ_{y_j}` on a dcpo `L`,
`∑_{i ∈ I} r_i δ_{x_i} ≤ ∑_{j ∈ J} s_j δ_{y_j}` iff there exist nonnegative reals `t_{ij}`
with `∑_j t_{ij} = r_i`, `∑_i t_{ij} ≤ s_j`, and `t_{ij} ≠ 0 → x_i ≤ y_j`. -/
theorem splitting_lemma {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {s : κ → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j)
    (hr1 : ∑ i, r i ≤ 1) (hs1 : ∑ j, s j ≤ 1)
    {x : ι → L} {y : κ → L} :
    subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hr1 x ≤
      subprobSimpleVal Finset.univ s (fun j _ ↦ hs j) hs1 y ↔
    ∃ t : ι → κ → ℝ, (∀ i j, 0 ≤ t i j) ∧ (∀ i, ∑ j, t i j = r i) ∧
      (∀ j, ∑ i, t i j ≤ s j) ∧ (∀ i j, t i j ≠ 0 → x i ≤ y j) := by
  classical
  constructor
  · intro hle
    have hHall : ∀ S : Finset ι,
        ∑ i ∈ S, r i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ ∃ i ∈ S, x i ≤ y j), s j := by
      intro S
      let N := Finset.univ.filter (fun j ↦ ∃ i ∈ S, x i ≤ y j)
      let Cset := Finset.univ.filter (fun j ↦ j ∉ N)
      let U : ScottOpen L := scottOpenOfClosedCompl (isScottClosed_finset_biUnion_Iic Cset y)
      have hSsub : ∀ i ∈ S, x i ∈ U := fun i hi hxC ↦ by
        rcases mem_iUnion₂.mp hxC with ⟨j, hjC, hxij⟩
        exact (Finset.mem_filter.mp hjC).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, hxij⟩)
      have hUsubN : ∀ j : κ, y j ∈ U → j ∈ N := fun j hjU ↦ by
        by_contra hjN
        exact hjU (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjN⟩, le_rfl⟩)
      have hval : ((subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hr1 x).1 U).toReal ≤
          ((subprobSimpleVal Finset.univ s (fun j _ ↦ hs j) hs1 y).1 U).toReal := by
        exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
          ((subprobSimpleVal Finset.univ s (fun j _ ↦ hs j) hs1 y).1.monotone (le_top_scottOpen U)
            |>.trans (subprobSimpleVal Finset.univ s (fun j _ ↦ hs j) hs1 y).2)) (hle U)
      rw [subprobSimpleVal_toReal, subprobSimpleVal_toReal] at hval
      have hL : ∑ i ∈ S, r i ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ x i ∈ U), r i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSsub i hi⟩)
          (fun i _ _ ↦ hr i)
      have hR : ∑ j ∈ Finset.univ.filter (fun j ↦ y j ∈ U), s j ≤ ∑ j ∈ N, s j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ hUsubN j (Finset.mem_filter.mp hj).2) (fun j _ _ ↦ hs j)
      exact hL.trans (hval.trans hR)
    let E := { p : ι × κ // x p.1 ≤ y p.2 }
    let A : Matrix (ι ⊕ κ) (E ⊕ κ) ℝ := fun row col ↦
      match row, col with
      | Sum.inl i, Sum.inl e => if e.1.1 = i then 1 else 0
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr j, Sum.inl e => if e.1.2 = j then 1 else 0
      | Sum.inr j, Sum.inr j' => if j' = j then 1 else 0
    let b : ι ⊕ κ → ℝ := Sum.elim r s
    have hfarkas : ∀ v : ι ⊕ κ → ℝ, 0 ≤ v ᵥ* A → 0 ≤ v ⬝ᵥ b := by
      intro v hv
      have hβ : ∀ j : κ, 0 ≤ v (Sum.inr j) := fun j ↦ by
        have h := hv (Sum.inr j)
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, mul_zero,
          Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte] at h
        exact h
      have hαβ : ∀ i j, x i ≤ y j → 0 ≤ v (Sum.inl i) + v (Sum.inr j) := fun i j hij ↦ by
        have h := hv (Sum.inl ⟨(i, j), hij⟩)
        simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
        exact h
      let u : ι → ℝ := fun i ↦ max (-v (Sum.inl i)) 0
      have hweighted := weighted_hall_le (fun i j ↦ x i ≤ y j) hs hHall
        (u := u) (β := fun j ↦ v (Sum.inr j))
        (fun i ↦ le_max_right _ _) hβ
        (fun i j hij ↦ max_le (by linarith [hαβ i j hij]) (hβ j))
      have hdot : v ⬝ᵥ b = ∑ i, v (Sum.inl i) * r i + ∑ j, v (Sum.inr j) * s j := by
        simp [dotProduct, Fintype.sum_sum_type, b]
      rw [hdot]
      have hneg : ∑ i, (-u i) * r i ≤ ∑ i, v (Sum.inl i) * r i :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (by linarith [le_max_left (-v (Sum.inl i)) 0]) (hr i)
      simp only [neg_mul, Finset.sum_neg_distrib] at hneg
      linarith
    obtain ⟨z, hz0, hAz⟩ := (Matrix.exists_nonneg_mulVec_eq_iff A b).mpr hfarkas
    let t : ι → κ → ℝ := fun i j ↦ if h : x i ≤ y j then z (Sum.inl ⟨(i, j), h⟩) else 0
    have hEsum : ∀ f : ι × κ → ℝ, (∀ p, ¬ x p.1 ≤ y p.2 → f p = 0) →
        ∑ p : ι × κ, f p = ∑ e : E, f e.1 := fun f hf ↦ by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun p : ι × κ ↦ x p.1 ≤ y p.2))
        (fun p ↦ by simp) f, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by
        by_cases h : x p.1 ≤ y p.2
        · simp [h]
        · simp [h, hf p h]
    refine ⟨t, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun i j hne ↦ ?_⟩
    · dsimp only [t]
      split_ifs with h
      · exact hz0 _
      · exact le_rfl
    · have hrow := congrFun hAz (Sum.inl i)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, zero_mul,
        Finset.sum_const_zero, add_zero, b, Sum.elim_inl] at hrow
      rw [← hrow]
      have hsum_eq : ∑ j : κ, t i j =
          ∑ p : ι × κ, if p.1 = i then t p.1 p.2 else 0 := by
        rw [Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; simp [hne]
        · simp
      rw [hsum_eq, hEsum _ (fun p hp ↦ by simp [t, hp])]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases e with ⟨⟨i', j'⟩, hij⟩
      by_cases h1 : i' = i
      · subst h1; simp [t, hij]
      · simp [t, h1]
    · have hrow := congrFun hAz (Sum.inr j)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b, Sum.elim_inr] at hrow
      have hsum_eq : ∑ i : ι, t i j =
          ∑ e : E, if e.1.2 = j then z (Sum.inl e) else 0 := by
        have h1 : ∑ i : ι, t i j = ∑ p : ι × κ, if p.2 = j then t p.1 p.2 else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
        rw [h1, hEsum _ (fun p hp ↦ by simp [t, hp])]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rcases e with ⟨⟨i', j'⟩, hij⟩
        by_cases h2 : j' = j
        · subst h2; simp [t, hij]
        · simp [t, h2]
      rw [hsum_eq]
      have hz_nn : 0 ≤ z (Sum.inr j) := hz0 (Sum.inr j)
      linarith
    · by_contra hnot
      exact hne (by simp [t, hnot])
  · rintro ⟨t, ht0, hrow, hcol, hsupp⟩ U
    have hL : ((subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hr1 x).1 U).toReal ≤
        ((subprobSimpleVal Finset.univ s (fun j _ ↦ hs j) hs1 y).1 U).toReal := by
      rw [subprobSimpleVal_toReal, subprobSimpleVal_toReal]
      calc ∑ i ∈ Finset.univ.filter (fun i ↦ x i ∈ U), r i
          = ∑ i ∈ Finset.univ.filter (fun i ↦ x i ∈ U), ∑ j : κ, t i j :=
            Finset.sum_congr rfl fun i _ ↦ (hrow i).symm
        _ = ∑ j : κ, ∑ i ∈ Finset.univ.filter (fun i ↦ x i ∈ U), t i j := Finset.sum_comm
        _ = ∑ j ∈ Finset.univ.filter (fun j ↦ y j ∈ U),
              ∑ i ∈ Finset.univ.filter (fun i ↦ x i ∈ U), t i j := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot ↦ ?_
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            by_contra hne
            have hle := hsupp i j hne
            have hyU : y j ∈ U := U.isUpper hle (Finset.mem_filter.mp hi).2
            exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyU⟩)
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ y j ∈ U), s j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ ↦ ht0 i j)).trans (hcol j)
    have hfin1 : (subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hr1 x).1 U ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (((subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hr1 x).1.monotone
          (le_top_scottOpen U)).trans (subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hr1 x).2)
    have hfin2 : (subprobSimpleVal Finset.univ s (fun j _ ↦ hs j) hs1 y).1 U ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (((subprobSimpleVal Finset.univ s (fun j _ ↦ hs j) hs1 y).1.monotone
          (le_top_scottOpen U)).trans (subprobSimpleVal Finset.univ s (fun j _ ↦ hs j) hs1 y).2)
    exact (ENNReal.toReal_le_toReal hfin1 hfin2).mp hL

end SplittingLemma

end Papers.arxiv_2503_06036
