module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Szeptycki, Hongwei Wen, "Normality in
   the square of the Sorgenfrey line", arXiv:2511.12327, https://arxiv.org/abs/2511.12327v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.Basic
public import Papers.arxiv_2511_12327.EntangledCriterion
public import Papers.arxiv_2511_12327.SetProperties

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Rat
import Papers.arxiv_2511_12327.MonotoneExtension

/-!
# Continuum Hypothesis Constructions of Concentrated Sets with Normal Sorgenfrey Squares

This module formalizes the two Continuum Hypothesis transfinite constructions in Section 2 of
`arXiv:2511.12327v2`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `exists_concentrated_entangled_set_of_continuumHypothesis`: under
  `Cardinal.ContinuumHypothesis`, transfinite recursion over $\omega_1$ enumerating $\mathbb{Q}$
  on the first $\omega$ steps and choosing reals in countable intersections of open supersets of
  $\mathbb{Q}$ avoiding images of continuous maps on $G_\delta$ subsets of $\mathbb{R}^n$
  produces an uncountable set $E \subseteq \mathbb{R}$ and a continuum-indexed enumeration
  $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \simeq E$ satisfying
  `HasTodorcevicClosureProp Cardinal.continuum E`, hence `IsEntangled E` (via
  `isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch`), containing $\mathbb{Q}$, and
  concentrated on $\mathbb{Q}$ (so $\mathbb{Q}$ is not relatively $G_\delta$ in $E$ and $E$ is
  neither a $\lambda$-set nor a $Q$-set).
- `exists_not_twoEntangled_concentrated_no_strictAnti_of_continuumHypothesis`: under
  `Cardinal.ContinuumHypothesis`, transfinite recursion preserving $\aleph_1$ translated pairs
  $(u_\alpha, u_\alpha + 1)$ while diagonalizing against all continuous strictly decreasing maps on
  $G_\delta$ domains produces an uncountable set $E \subseteq \mathbb{R}$ containing $\mathbb{Q}$,
  concentrated on $\mathbb{Q}$ (hence neither a $Q$-set nor a $\lambda$-set), not $2$-entangled,
  and admitting no uncountable strictly decreasing partial self-map.

## Main declarations

- `Papers.arxiv_2511_12327.exists_concentrated_entangled_set_of_continuumHypothesis`
- `exists_not_twoEntangled_concentrated_no_strictAnti_of_continuumHypothesis`
  (in `Papers.arxiv_2511_12327`)

## Source correspondence

- `\label{setE}` (`main.tex`, lines 413–450):
  `exists_concentrated_entangled_set_of_continuumHypothesis`.
- Non-$2$-entangled Continuum Hypothesis construction (`main.tex`,
  lines 567–598):
  `exists_not_twoEntangled_concentrated_no_strictAnti_of_continuumHypothesis`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_12327

open Filter _root_.Set Topology
open scoped Cardinal

/-! ### Ordinal $\omega_1$ Index Type and Continuum Hypothesis Enumerations -/

private lemma nonempty_of_not_countable {α : Type*} {s : Set α} (hs : ¬ s.Countable) :
    s.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ hs (h ▸ Set.countable_empty)

/-- Small canonical well-ordered index type of order type $\omega_1$ in `Type 0`. -/
private abbrev OmegaOneIdx : Type := (Cardinal.aleph.{0} 1).ord.ToType

private lemma mk_omegaOneIdx : Cardinal.mk OmegaOneIdx = Cardinal.aleph 1 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

private lemma not_countable_omegaOneIdx : ¬ Countable OmegaOneIdx := by
  rw [← Cardinal.mk_le_aleph0_iff, mk_omegaOneIdx, not_le]
  exact Cardinal.aleph0_lt_aleph_one

private instance instNonemptyOmegaOneIdx : Nonempty OmegaOneIdx := by
  rw [← Cardinal.mk_ne_zero_iff, mk_omegaOneIdx]
  exact (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'

/-- Every proper initial segment `{β : OmegaOneIdx | β < α}` is countable. -/
private lemma countable_Iio_omegaOneIdx (α : OmegaOneIdx) : (Set.Iio α).Countable := by
  let o : Ordinal.{0} := (Ordinal.ToType.toOrd α).1
  have ho_card_lt : o.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp (Ordinal.ToType.toOrd α).2
  have ho_le : Cardinal.mk o.ToType ≤ Cardinal.aleph0 := by
    rw [Cardinal.mk_toType]
    exact not_lt.mp fun hlt ↦ not_le.mpr ho_card_lt (Cardinal.aleph_one_le_iff.mpr hlt)
  have : Countable o.ToType := Cardinal.mk_le_aleph0_iff.mp ho_le
  let ψ : Set.Iio α → o.ToType := fun β ↦
    Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd β.1).1,
      (Ordinal.ToType.mk.symm.lt_iff_lt).mpr β.2⟩
  have hψ_inj : Function.Injective ψ := fun β₁ β₂ h ↦ by
    have h1 := Subtype.ext_iff.mp (Ordinal.ToType.mk.injective h)
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h1))
  have : Countable (Set.Iio α) := hψ_inj.countable
  exact Set.to_countable _

/-- Every closed initial segment `{β : OmegaOneIdx | β ≤ α}` is countable. -/
private lemma countable_Iic_omegaOneIdx (α : OmegaOneIdx) : (Set.Iic α).Countable := by
  have heq : Set.Iic α = insert α (Set.Iio α) := by ext β; simp [le_iff_eq_or_lt, eq_comm]
  exact heq ▸ (countable_Iio_omegaOneIdx α).insert α

/-- Under `Cardinal.ContinuumHypothesis`, every nonempty `Type 0` of cardinality at most the
continuum admits a surjection from `OmegaOneIdx`. -/
private lemma exists_omegaOneIdx_surjective_of_le_continuum {T : Type} [Nonempty T]
    (hCH : Cardinal.ContinuumHypothesis) (hle : Cardinal.mk T ≤ Cardinal.continuum) :
    ∃ enum : OmegaOneIdx → T, Function.Surjective enum := by
  have hle' : Cardinal.mk T ≤ Cardinal.mk OmegaOneIdx := by
    rwa [mk_omegaOneIdx, ← Cardinal.continuumHypothesis_iff.mp hCH]
  obtain ⟨f⟩ := hle'
  exact ⟨Function.invFun f, fun t ↦ ⟨f t, Function.leftInverse_invFun f.injective t⟩⟩

/-- The countable limit ordinal $\omega_0$ embedded in `OmegaOneIdx`. -/
private noncomputable def ωIdx : OmegaOneIdx :=
  Ordinal.ToType.mk ⟨Ordinal.omega0,
    Cardinal.lt_ord.mpr (by rw [Ordinal.card_omega0]; exact Cardinal.aleph0_lt_aleph_one)⟩

private lemma exists_equiv_Iio_ωIdx_rat :
    Nonempty ({β : OmegaOneIdx // β < ωIdx} ≃ ℚ) := by
  have hω_lt : Ordinal.omega0 < (Cardinal.aleph.{0} 1).ord :=
    Cardinal.lt_ord.mpr (by rw [Ordinal.card_omega0]; exact Cardinal.aleph0_lt_aleph_one)
  let toω₀ : {β : OmegaOneIdx // β < ωIdx} ≃ Ordinal.omega0.ToType :=
    { toFun := fun β ↦ Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd β.1).1, by
        have hlt : Ordinal.ToType.toOrd β.1 < Ordinal.ToType.toOrd ωIdx :=
          Ordinal.ToType.mk.symm.lt_iff_lt.mpr β.2
        simpa [ωIdx] using Subtype.mk_lt_mk.mp hlt⟩
      invFun := fun k ↦ ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd k).1,
        lt_trans (Ordinal.ToType.toOrd k).2 hω_lt⟩, by
        dsimp only [ωIdx]
        exact Ordinal.ToType.mk.lt_iff_lt.mpr (Ordinal.ToType.toOrd k).2⟩
      left_inv := fun β ↦ by apply Subtype.ext; simp
      right_inv := fun k ↦ by simp }
  refine Cardinal.eq.mp ?_
  rw [Cardinal.mk_congr toω₀, Cardinal.mk_toType, Ordinal.card_omega0, Cardinal.mk_eq_aleph0 ℚ]

private abbrev OpenSupRat : Type :=
  {O : Set ℝ // IsOpen O ∧ Set.range ((↑) : ℚ → ℝ) ⊆ O}

private abbrev GδMapCode : Type :=
  Σ (n : ℕ) (U : {U : Set (Fin n → ℝ) // IsGδ U}), C(U.1, ℝ)

/-! ### Concentrated Entangled Set Construction under CH -/

private def concentratedEntangledValidSet (openEnum : OmegaOneIdx → OpenSupRat)
    (funcEnum : OmegaOneIdx → GδMapCode) (β : OmegaOneIdx)
    (prev : Set.Iio β → ℝ) : Set ℝ :=
  let X : Set ℝ := Set.range prev
  let I : Set ℝ := ⋃ δ : Set.Iic β,
    (funcEnum δ.1).2.2 '' {w : (funcEnum δ.1).2.1.1 | ∀ i, w.1 i ∈ X}
  (⋂ δ : Set.Iic β, (openEnum δ.1).1) \ (Set.range ((↑) : ℚ → ℝ) ∪ X ∪ I)

private lemma nonempty_concentratedEntangledValidSet (openEnum : OmegaOneIdx → OpenSupRat)
    (funcEnum : OmegaOneIdx → GδMapCode) (β : OmegaOneIdx)
    (prev : Set.Iio β → ℝ) :
    (concentratedEntangledValidSet openEnum funcEnum β prev).Nonempty := by
  have : Countable (Set.Iio β) := (countable_Iio_omegaOneIdx β).to_subtype
  have : Countable (Set.Iic β) := (countable_Iic_omegaOneIdx β).to_subtype
  let X : Set ℝ := Set.range prev
  have hX_cnt : X.Countable := Set.countable_range prev
  have : Countable X := hX_cnt.to_subtype
  let I : Set ℝ := ⋃ δ : Set.Iic β,
    (funcEnum δ.1).2.2 '' {w : (funcEnum δ.1).2.1.1 | ∀ i, w.1 i ∈ X}
  have hI_cnt : I.Countable := by
    refine Set.countable_iUnion fun δ ↦ ?_
    let Sδ : Set (funcEnum δ.1).2.1.1 := {w | ∀ i, w.1 i ∈ X}
    let emb : Sδ → (Fin (funcEnum δ.1).1 → X) := fun w i ↦ ⟨w.1.1 i, w.2 i⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (Subtype.ext (funext fun i ↦ Subtype.ext_iff.mp (congrFun h i)))
    have : Countable Sδ := hemb_inj.countable
    exact (Set.to_countable Sδ).image (funcEnum δ.1).2.2
  have hC_cnt : (Set.range ((↑) : ℚ → ℝ) ∪ X ∪ I).Countable :=
    ((Set.countable_range ((↑) : ℚ → ℝ)).union hX_cnt).union hI_cnt
  exact nonempty_of_not_countable
    (not_countable_iInter_open_rat_diff_countable
      (fun δ : Set.Iic β ↦ (openEnum δ.1).2.1)
      (fun δ : Set.Iic β ↦ (openEnum δ.1).2.2) hC_cnt)

private noncomputable def concentratedEntangledSeq
    (qEnum : {β : OmegaOneIdx // β < ωIdx} ≃ ℚ)
    (openEnum : OmegaOneIdx → OpenSupRat)
    (funcEnum : OmegaOneIdx → GδMapCode) : OmegaOneIdx → ℝ :=
  WellFounded.fix (r := (· < ·)) wellFounded_lt fun β prev ↦
    if h : β < ωIdx then (qEnum ⟨β, h⟩ : ℝ)
    else (nonempty_concentratedEntangledValidSet openEnum funcEnum β
      (fun γ ↦ prev γ.1 γ.2)).some

private lemma concentratedEntangledSeq_lt
    (qEnum : {β : OmegaOneIdx // β < ωIdx} ≃ ℚ)
    (openEnum : OmegaOneIdx → OpenSupRat)
    (funcEnum : OmegaOneIdx → GδMapCode)
    {β : OmegaOneIdx} (h : β < ωIdx) :
    concentratedEntangledSeq qEnum openEnum funcEnum β = (qEnum ⟨β, h⟩ : ℝ) := by
  let step : ∀ (γ : OmegaOneIdx), (∀ δ : OmegaOneIdx, δ < γ → ℝ) → ℝ := fun γ prev ↦
    if hγ : γ < ωIdx then (qEnum ⟨γ, hγ⟩ : ℝ)
    else (nonempty_concentratedEntangledValidSet openEnum funcEnum γ
      (fun δ ↦ prev δ.1 δ.2)).some
  rw [show concentratedEntangledSeq qEnum openEnum funcEnum β =
    step β (fun δ _ ↦ concentratedEntangledSeq qEnum openEnum funcEnum δ) from
    WellFounded.fix_eq wellFounded_lt step β]
  simp [step, h]

private lemma concentratedEntangledSeq_ge
    (qEnum : {β : OmegaOneIdx // β < ωIdx} ≃ ℚ)
    (openEnum : OmegaOneIdx → OpenSupRat)
    (funcEnum : OmegaOneIdx → GδMapCode)
    {β : OmegaOneIdx} (h : ωIdx ≤ β) :
    concentratedEntangledSeq qEnum openEnum funcEnum β ∈
      concentratedEntangledValidSet openEnum funcEnum β
        (fun γ : Set.Iio β ↦ concentratedEntangledSeq qEnum openEnum funcEnum γ.1) := by
  let step : ∀ (γ : OmegaOneIdx), (∀ δ : OmegaOneIdx, δ < γ → ℝ) → ℝ := fun γ prev ↦
    if hγ : γ < ωIdx then (qEnum ⟨γ, hγ⟩ : ℝ)
    else (nonempty_concentratedEntangledValidSet openEnum funcEnum γ
      (fun δ ↦ prev δ.1 δ.2)).some
  have hnotlt : ¬ β < ωIdx := not_lt.mpr h
  rw [show concentratedEntangledSeq qEnum openEnum funcEnum β =
    step β (fun δ _ ↦ concentratedEntangledSeq qEnum openEnum funcEnum δ) from
    WellFounded.fix_eq wellFounded_lt step β]
  simp only [step, hnotlt, ↓reduceDIte]
  exact (nonempty_concentratedEntangledValidSet openEnum funcEnum β
    (fun γ ↦ concentratedEntangledSeq qEnum openEnum funcEnum γ.1)).some_mem

private lemma concentratedEntangledSeq_injective
    (qEnum : {β : OmegaOneIdx // β < ωIdx} ≃ ℚ)
    (openEnum : OmegaOneIdx → OpenSupRat)
    (funcEnum : OmegaOneIdx → GδMapCode) :
    Function.Injective (concentratedEntangledSeq qEnum openEnum funcEnum) := by
  intro β₁ β₂ heq
  rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
  · exfalso
    by_cases h₂ : β₂ < ωIdx
    · have h₁ : β₁ < ωIdx := lt_trans hlt h₂
      rw [concentratedEntangledSeq_lt qEnum openEnum funcEnum h₁,
        concentratedEntangledSeq_lt qEnum openEnum funcEnum h₂] at heq
      have hsub : (⟨β₁, h₁⟩ : {γ : OmegaOneIdx // γ < ωIdx}) = ⟨β₂, h₂⟩ :=
        qEnum.injective (Rat.cast_injective heq)
      exact hlt.ne (congrArg Subtype.val hsub)
    · have hmem := concentratedEntangledSeq_ge qEnum openEnum funcEnum (not_lt.mp h₂)
      exact hmem.2 (Or.inl (Or.inr ⟨⟨β₁, hlt⟩, heq⟩))
  · rfl
  · exfalso
    by_cases h₁ : β₁ < ωIdx
    · have h₂ : β₂ < ωIdx := lt_trans hgt h₁
      rw [concentratedEntangledSeq_lt qEnum openEnum funcEnum h₁,
        concentratedEntangledSeq_lt qEnum openEnum funcEnum h₂] at heq
      have hsub : (⟨β₁, h₁⟩ : {γ : OmegaOneIdx // γ < ωIdx}) = ⟨β₂, h₂⟩ :=
        qEnum.injective (Rat.cast_injective heq)
      exact hgt.ne' (congrArg Subtype.val hsub)
    · have hmem := concentratedEntangledSeq_ge qEnum openEnum funcEnum (not_lt.mp h₁)
      exact hmem.2 (Or.inl (Or.inr ⟨⟨β₂, hgt⟩, heq.symm⟩))

/-- Under `Cardinal.ContinuumHypothesis`, there exist an uncountable subset $E \subseteq \mathbb{R}$
and a continuum-indexed enumeration $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \simeq E$
satisfying `HasTodorcevicClosureProp Cardinal.continuum E`, so that $E$ is entangled
(`IsEntangled E`), contains $\mathbb{Q}$, and is concentrated on $\mathbb{Q}$ (hence $\mathbb{Q}$
is not relatively $G_\delta$ in $E$ and $E$ is neither a $\lambda$-set nor a $Q$-set). -/
theorem exists_concentrated_entangled_set_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (E : Set ℝ) (r : (Cardinal.continuum.{0}).ord.ToType ≃ E),
      HasTodorcevicClosureProp Cardinal.continuum E (fun γ ↦ (r γ : ℝ)) ∧
      IsEntangled E ∧
      Set.range ((↑) : ℚ → ℝ) ⊆ E ∧
      IsConcentratedOnRationals E ∧
      ¬ IsRelativelyGδ E (Set.range ((↑) : ℚ → ℝ)) ∧
      ¬ IsLambdaSet E ∧
      ¬ IsQSet E ∧
      ¬ E.Countable := by
  obtain ⟨qEnum⟩ := exists_equiv_Iio_ωIdx_rat
  have : Nonempty OpenSupRat := ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _⟩⟩
  have : Nonempty GδMapCode := ⟨⟨0, ⟨Set.univ, isOpen_univ.isGδ⟩, ContinuousMap.const _ 0⟩⟩
  obtain ⟨openEnum, hopen_surj⟩ :=
    exists_omegaOneIdx_surjective_of_le_continuum hCH card_open_supersets_rat_le_continuum
  obtain ⟨funcEnum, hfunc_surj⟩ :=
    exists_omegaOneIdx_surjective_of_le_continuum hCH
      card_sigma_nat_gdelta_continuousMap_pi_le_continuum
  let rFun : OmegaOneIdx → ℝ := concentratedEntangledSeq qEnum openEnum funcEnum
  have hrFun_inj : Function.Injective rFun :=
    concentratedEntangledSeq_injective qEnum openEnum funcEnum
  let E : Set ℝ := Set.range rFun
  let r₀ : OmegaOneIdx ≃ E :=
    Equiv.ofBijective (fun γ ↦ ⟨rFun γ, γ, rfl⟩)
      ⟨fun _ _ h ↦ hrFun_inj (congrArg Subtype.val h), fun ⟨_, γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩⟩
  have hQE : Set.range ((↑) : ℚ → ℝ) ⊆ E := by
    rintro _ ⟨q, rfl⟩
    let β := qEnum.symm q
    refine ⟨β.1, ?_⟩
    dsimp only [rFun]
    rw [concentratedEntangledSeq_lt qEnum openEnum funcEnum β.2]
    simp [β]
  have hclosure₀ :
      HasTodorcevicClosureProp (Cardinal.aleph.{0} 1) E (fun γ ↦ (r₀ γ : ℝ)) := by
    rw [hasTodorcevicClosureProp_iff]
    intro n U hU f
    obtain ⟨δ, hδ⟩ := hfunc_surj ⟨n, ⟨U, hU⟩, f⟩
    refine ⟨max ωIdx δ, fun β hβ w hw hfwE ↦ ?_⟩
    rcases hfwE with ⟨η, hη⟩
    rw [← hη]
    change rFun η ∈ rFun '' Set.Iio β
    by_contra hnot
    have hβη : β ≤ η := by
      by_contra hlt
      push Not at hlt
      exact hnot ⟨η, hlt, rfl⟩
    have hωη : ωIdx ≤ η := le_trans (le_trans (le_max_left ωIdx δ) hβ) hβη
    have hδη : δ ≤ η := le_trans (le_trans (le_max_right ωIdx δ) hβ) hβη
    have hmem := concentratedEntangledSeq_ge qEnum openEnum funcEnum hωη
    apply hmem.2
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨δ, hδη⟩, ?_⟩)
    have hmemX : ∀ i : Fin n, w.1 i ∈ Set.range (fun γ : Set.Iio η ↦ rFun γ.1) := by
      intro i
      rcases hw i with ⟨γ, hγlt, hγeq⟩
      exact ⟨⟨γ, lt_of_lt_of_le hγlt hβη⟩, hγeq⟩
    generalize hcode : funcEnum δ = c at hδ ⊢
    rw [hδ]
    exact ⟨w, hmemX, hη.symm⟩
  have heq : Cardinal.aleph.{0} 1 = Cardinal.continuum.{0} :=
    (Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.{0}.mp hCH).symm
  have htrans : ∀ {κ₁ κ₂ : Cardinal.{0}}, κ₁ = κ₂ →
      ∀ (e : κ₁.ord.ToType ≃ E),
        HasTodorcevicClosureProp κ₁ E (fun γ ↦ (e γ : ℝ)) →
        ∃ r : κ₂.ord.ToType ≃ E,
          HasTodorcevicClosureProp κ₂ E (fun γ ↦ (r γ : ℝ)) := by
    rintro κ _ rfl e heprop
    exact ⟨e, heprop⟩
  obtain ⟨r, hclosure⟩ := htrans heq r₀ hclosure₀
  have hEnt : IsEntangled E :=
    isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch hCH r hclosure
  have hE_unc : ¬ E.Countable := fun hcnt ↦ by
    have : Countable E := hcnt.to_subtype
    exact not_countable_omegaOneIdx r₀.injective.countable
  have hConc : IsConcentratedOnRationals E := by
    rw [isConcentratedOnRationals_iff, isConcentratedOn_iff]
    intro O hO hQO
    obtain ⟨α₀, hα₀⟩ := hopen_surj ⟨O, hO, hQO⟩
    have hO_eq : (openEnum α₀).1 = O := Subtype.ext_iff.mp hα₀
    have hsub : E \ O ⊆ rFun '' Set.Iio α₀ := by
      rintro y ⟨⟨β, rfl⟩, hyO⟩
      refine ⟨β, ?_, rfl⟩
      change β < α₀
      by_contra! hle
      by_cases hβ : β < ωIdx
      · dsimp only [rFun] at hyO
        rw [concentratedEntangledSeq_lt qEnum openEnum funcEnum hβ] at hyO
        exact hyO (hQO ⟨qEnum ⟨β, hβ⟩, rfl⟩)
      · have hmem := concentratedEntangledSeq_ge qEnum openEnum funcEnum (not_lt.mp hβ)
        have hmemO := Set.mem_iInter.mp hmem.1 ⟨α₀, hle⟩
        rw [hO_eq] at hmemO
        exact hyO hmemO
    exact ((countable_Iio_omegaOneIdx α₀).image rFun).mono hsub
  have hConc' := isConcentratedOnRationals_iff.mp hConc
  have hQ_cnt : (Set.range ((↑) : ℚ → ℝ)).Countable := Set.countable_range _
  exact ⟨E, r, hclosure, hEnt, hQE, hConc,
    not_isRelativelyGδ_of_isConcentratedOn hQE hQ_cnt hConc' hE_unc,
    not_isLambdaSet_of_isConcentratedOn hQE hQ_cnt hConc' hE_unc,
    not_isQSet_of_isConcentratedOn hQE hQ_cnt hConc' hE_unc,
    hE_unc⟩

/-! ### Non-$2$-Entangled Concentrated Set without Uncountable Strictly Decreasing Maps under CH -/

private abbrev GδStrictAntiCode : Type :=
  Σ (U : {U : Set ℝ // IsGδ U}), {f : C(U.1, ℝ) // StrictAnti f}

private def shiftPre (b : Bool) (S : Set ℝ) : Set ℝ :=
  if b then (· + 1) ⁻¹' S else S

private lemma countable_shiftPre {b : Bool} {S : Set ℝ} (hS : S.Countable) :
    (shiftPre b S).Countable := by
  cases b
  · exact hS
  · exact hS.preimage (add_left_injective 1)

private def diagAntiSet (U : Set ℝ) (f : U → ℝ) (a b : ℝ) : Set ℝ :=
  {t : ℝ | ∃ ht : t + a ∈ U, f ⟨t + a, ht⟩ = t + b}

private lemma subsingleton_diagAntiSet {U : Set ℝ} {f : U → ℝ} (hf : StrictAnti f)
    (a b : ℝ) : (diagAntiSet U f a b).Subsingleton := by
  rintro t₁ ⟨ht₁, hf₁⟩ t₂ ⟨ht₂, hf₂⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hflt := hf (show (⟨t₁ + a, ht₁⟩ : U) < ⟨t₂ + a, ht₂⟩ by change t₁ + a < t₂ + a; linarith)
    linarith
  · rfl
  · exfalso
    have hflt := hf (show (⟨t₂ + a, ht₂⟩ : U) < ⟨t₁ + a, ht₁⟩ by change t₂ + a < t₁ + a; linarith)
    linarith

/-- Countable avoidance set at stage $\alpha < \omega_1$ in the non-$2$-entangled construction. -/
private def nonEntangledStageAvoid (antiEnum : OmegaOneIdx → GδStrictAntiCode)
    (α : OmegaOneIdx) (prev : Set.Iio α → ℝ) : Set ℝ :=
  let Eα : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪
    ⋃ β : Set.Iio α, ({prev β, prev β + 1} : Set ℝ)
  (⋃ b : Bool, shiftPre b Eα) ∪
    (⋃ (β : Set.Iic α) (b : Bool),
      shiftPre b ((antiEnum β.1).2.1 '' {w : (antiEnum β.1).1.1 | w.1 ∈ Eα})) ∪
    (⋃ (β : Set.Iic α) (b : Bool),
      shiftPre b (Subtype.val '' ((antiEnum β.1).2.1 ⁻¹' Eα))) ∪
    (⋃ (β : Set.Iic α) (b₁ : Bool) (b₂ : Bool),
      diagAntiSet (antiEnum β.1).1.1 (antiEnum β.1).2.1
        (if b₁ then 1 else 0) (if b₂ then 1 else 0))

private lemma countable_nonEntangledStageAvoid (antiEnum : OmegaOneIdx → GδStrictAntiCode)
    (α : OmegaOneIdx) (prev : Set.Iio α → ℝ) :
    (nonEntangledStageAvoid antiEnum α prev).Countable := by
  have : Countable (Set.Iio α) := (countable_Iio_omegaOneIdx α).to_subtype
  have : Countable (Set.Iic α) := (countable_Iic_omegaOneIdx α).to_subtype
  let Eα : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪
    ⋃ β : Set.Iio α, ({prev β, prev β + 1} : Set ℝ)
  have hEα_cnt : Eα.Countable :=
    (Set.countable_range ((↑) : ℚ → ℝ)).union
      (Set.countable_iUnion fun _ ↦ (Set.countable_singleton _).insert _)
  have h1 : (⋃ b : Bool, shiftPre b Eα).Countable :=
    Set.countable_iUnion fun _ ↦ countable_shiftPre hEα_cnt
  have h2 : (⋃ (β : Set.Iic α) (b : Bool),
      shiftPre b ((antiEnum β.1).2.1 '' {w : (antiEnum β.1).1.1 | w.1 ∈ Eα})).Countable :=
    Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
      countable_shiftPre ((hEα_cnt.preimage Subtype.coe_injective).image _)
  have h3 : (⋃ (β : Set.Iic α) (b : Bool),
      shiftPre b (Subtype.val '' ((antiEnum β.1).2.1 ⁻¹' Eα))).Countable :=
    Set.countable_iUnion fun β ↦ Set.countable_iUnion fun _ ↦
      countable_shiftPre ((hEα_cnt.preimage (antiEnum β.1).2.2.injective).image Subtype.val)
  have h4 : (⋃ (β : Set.Iic α) (b₁ : Bool) (b₂ : Bool),
      diagAntiSet (antiEnum β.1).1.1 (antiEnum β.1).2.1
        (if b₁ then 1 else 0) (if b₂ then 1 else 0)).Countable :=
    Set.countable_iUnion fun β ↦ Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
      (subsingleton_diagAntiSet (antiEnum β.1).2.2 _ _).countable
  exact ((h1.union h2).union h3).union h4

private def nonEntangledValidSet (openEnum : OmegaOneIdx → OpenSupRat)
    (antiEnum : OmegaOneIdx → GδStrictAntiCode) (α : OmegaOneIdx)
    (prev : Set.Iio α → ℝ) : Set ℝ :=
  (⋂ p : Set.Iic α × Bool,
      if p.2 then (· + 1) ⁻¹' (openEnum p.1.1).1 else (openEnum p.1.1).1) \
    (Set.range ((↑) : ℚ → ℝ) ∪ nonEntangledStageAvoid antiEnum α prev)

private lemma nonempty_nonEntangledValidSet (openEnum : OmegaOneIdx → OpenSupRat)
    (antiEnum : OmegaOneIdx → GδStrictAntiCode) (α : OmegaOneIdx)
    (prev : Set.Iio α → ℝ) :
    (nonEntangledValidSet openEnum antiEnum α prev).Nonempty := by
  have : Countable (Set.Iic α) := (countable_Iic_omegaOneIdx α).to_subtype
  have hUo : ∀ p : Set.Iic α × Bool,
      IsOpen (if p.2 then (· + 1) ⁻¹' (openEnum p.1.1).1 else (openEnum p.1.1).1) := by
    rintro ⟨β, (_ | _)⟩
    · exact (openEnum β.1).2.1
    · exact (openEnum β.1).2.1.preimage (continuous_id.add continuous_const)
  have hUQ : ∀ p : Set.Iic α × Bool,
      Set.range ((↑) : ℚ → ℝ) ⊆
        (if p.2 then (· + 1) ⁻¹' (openEnum p.1.1).1 else (openEnum p.1.1).1) := by
    rintro ⟨β, (_ | _)⟩ _ ⟨q, rfl⟩
    · exact (openEnum β.1).2.2 ⟨q, rfl⟩
    · simp only [↓reduceIte, Set.mem_preimage]
      have hcast : (q : ℝ) + 1 = ((q + 1 : ℚ) : ℝ) := by push_cast; rfl
      exact hcast ▸ (openEnum β.1).2.2 ⟨q + 1, rfl⟩
  have hC_cnt : (Set.range ((↑) : ℚ → ℝ) ∪ nonEntangledStageAvoid antiEnum α prev).Countable :=
    (Set.countable_range _).union (countable_nonEntangledStageAvoid antiEnum α prev)
  exact nonempty_of_not_countable (not_countable_iInter_open_rat_diff_countable hUo hUQ hC_cnt)

private noncomputable def nonEntangledSeq (openEnum : OmegaOneIdx → OpenSupRat)
    (antiEnum : OmegaOneIdx → GδStrictAntiCode) : OmegaOneIdx → ℝ :=
  WellFounded.fix (r := (· < ·)) wellFounded_lt fun α rec ↦
    (nonempty_nonEntangledValidSet openEnum antiEnum α (fun β ↦ rec β.1 β.2)).some

private lemma nonEntangledSeq_mem_valid (openEnum : OmegaOneIdx → OpenSupRat)
    (antiEnum : OmegaOneIdx → GδStrictAntiCode) (α : OmegaOneIdx) :
    nonEntangledSeq openEnum antiEnum α ∈
      nonEntangledValidSet openEnum antiEnum α
        (fun β : Set.Iio α ↦ nonEntangledSeq openEnum antiEnum β.1) := by
  let step : ∀ (γ : OmegaOneIdx), (∀ δ : OmegaOneIdx, δ < γ → ℝ) → ℝ := fun γ rec ↦
    (nonempty_nonEntangledValidSet openEnum antiEnum γ (fun β ↦ rec β.1 β.2)).some
  rw [show nonEntangledSeq openEnum antiEnum α =
    step α (fun δ _ ↦ nonEntangledSeq openEnum antiEnum δ) from
    WellFounded.fix_eq wellFounded_lt step α]
  exact (nonempty_nonEntangledValidSet openEnum antiEnum α
    (fun β ↦ nonEntangledSeq openEnum antiEnum β.1)).some_mem

/-- Under `Cardinal.ContinuumHypothesis`, there exists an uncountable subset
$E \subseteq \mathbb{R}$ containing $\mathbb{Q}$ that is not $2$-entangled, is concentrated on
$\mathbb{Q}$ (hence neither a $Q$-set nor a $\lambda$-set), and admits no uncountable subset
$D \subseteq E$ carrying a strictly decreasing function $g : D \to \mathbb{R}$ with
$g(D) \subseteq E$. -/
theorem exists_not_twoEntangled_concentrated_no_strictAnti_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ E : Set ℝ,
      ¬ IsNEntangled 2 E ∧
      Set.range ((↑) : ℚ → ℝ) ⊆ E ∧
      IsConcentratedOnRationals E ∧
      ¬ IsQSet E ∧
      ¬ IsLambdaSet E ∧
      ¬ E.Countable ∧
      (∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g → D.Countable) := by
  have : Nonempty OpenSupRat := ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _⟩⟩
  have : Nonempty GδStrictAntiCode :=
    ⟨⟨⟨Set.univ, isOpen_univ.isGδ⟩,
      ⟨⟨fun x : Set.univ ↦ -x.1, continuous_subtype_val.neg⟩,
        fun _ _ hxy ↦ neg_lt_neg hxy⟩⟩⟩
  obtain ⟨openEnum, hopen_surj⟩ :=
    exists_omegaOneIdx_surjective_of_le_continuum hCH card_open_supersets_rat_le_continuum
  obtain ⟨antiEnum, hanti_surj⟩ :=
    exists_omegaOneIdx_surjective_of_le_continuum hCH
      card_sigma_gdelta_continuous_strictAnti_le_continuum
  let u : OmegaOneIdx → ℝ := nonEntangledSeq openEnum antiEnum
  let E : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪ ⋃ α : OmegaOneIdx, ({u α, u α + 1} : Set ℝ)
  have hQE : Set.range ((↑) : ℚ → ℝ) ⊆ E := Set.subset_union_left
  have hu_valid : ∀ α : OmegaOneIdx,
      u α ∈ nonEntangledValidSet openEnum antiEnum α (fun β : Set.Iio α ↦ u β.1) :=
    nonEntangledSeq_mem_valid openEnum antiEnum
  have hu_not_avoid : ∀ α : OmegaOneIdx,
      u α ∉ nonEntangledStageAvoid antiEnum α (fun β : Set.Iio α ↦ u β.1) :=
    fun α hmem ↦ (hu_valid α).2 (Or.inr hmem)
  have hpair_disj : ∀ {α β : OmegaOneIdx}, α ≠ β →
      Disjoint ({u α, u α + 1} : Set ℝ) ({u β, u β + 1} : Set ℝ) := by
    suffices ∀ {β α : OmegaOneIdx}, β < α →
        Disjoint ({u α, u α + 1} : Set ℝ) ({u β, u β + 1} : Set ℝ) by
      intro α β hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (this hlt).symm
      · exact this hgt
    intro β α hlt
    rw [Set.disjoint_left]
    intro y hyα hyβ
    let Eα : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪
      ⋃ γ : Set.Iio α, ({u γ.1, u γ.1 + 1} : Set ℝ)
    have hy_Eα : y ∈ Eα := Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hlt⟩, hyβ⟩)
    rcases hyα with rfl | rfl
    · exact hu_not_avoid α (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨false, hy_Eα⟩))))
    · exact hu_not_avoid α (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨true, hy_Eα⟩))))
  have hu_inj : Function.Injective u := fun α₁ α₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hpair_disj hne) (Or.inl rfl) (Or.inl heq)
  have hNot2Ent : ¬ IsNEntangled 2 E := by
    rw [isNEntangled_iff]
    intro hent
    let φ : OmegaOneIdx → (Fin 2 → ℝ) := fun α ↦ ![u α, u α + 1]
    have hφ_inj : Function.Injective φ := fun _ _ h ↦ hu_inj (congrFun h 0)
    let A : Set (Fin 2 → ℝ) := Set.range φ
    have hAmk : Cardinal.mk A = Cardinal.aleph 1 :=
      (Cardinal.mk_range_eq φ hφ_inj).trans mk_omegaOneIdx
    have hfam : IsDisjointIncTupleFamily 2 E A := by
      rw [isDisjointIncTupleFamily_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, rfl⟩
        refine ⟨Fin.forall_fin_two.mpr
          ⟨Or.inr (Set.mem_iUnion.mpr ⟨α, Or.inl rfl⟩),
           Or.inr (Set.mem_iUnion.mpr ⟨α, Or.inr rfl⟩)⟩, fun i j hij ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> dsimp [φ] at hij ⊢ <;>
          first | exact absurd rfl hij.ne | exact absurd hij (by omega) | linarith
      · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
        refine (hpair_disj fun h ↦ hne (congrArg φ h)).mono ?_ ?_
        · rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [φ]
        · rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [φ]
    obtain ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, -, htype⟩ := hent A hfam hAmk ![false, true]
    have h0 : u α < u β := by simpa [φ] using (hasTupleOrderType_iff.mp htype 0).mpr rfl
    have h1 : ¬ (u α + 1 < u β + 1) := by simpa [φ] using (hasTupleOrderType_iff.mp htype 1).mp
    linarith
  have hE_unc : ¬ E.Countable := by
    intro hcnt
    have hu_sub : Set.range u ⊆ E := by
      rintro _ ⟨α, rfl⟩; exact Or.inr (Set.mem_iUnion.mpr ⟨α, Or.inl rfl⟩)
    have : Countable (Set.range u) := (hcnt.mono hu_sub).to_subtype
    let emb : OmegaOneIdx → Set.range u := fun α ↦ ⟨u α, α, rfl⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ hu_inj (Subtype.ext_iff.mp h)
    exact not_countable_omegaOneIdx hemb_inj.countable
  have hConc : IsConcentratedOnRationals E := by
    rw [isConcentratedOnRationals_iff, isConcentratedOn_iff]
    intro O hO hQO
    obtain ⟨α₀, hα₀⟩ := hopen_surj ⟨O, hO, hQO⟩
    have hO_eq : (openEnum α₀).1 = O := Subtype.ext_iff.mp hα₀
    have hsub : E \ O ⊆ ⋃ β : Set.Iio α₀, ({u β.1, u β.1 + 1} : Set ℝ) := by
      rintro y ⟨hyQ | hyU, hyO⟩
      · exact False.elim (hyO (hQO hyQ))
      · rcases Set.mem_iUnion.mp hyU with ⟨α, hyα⟩
        refine Set.mem_iUnion.mpr ⟨⟨α, ?_⟩, hyα⟩
        change α < α₀
        by_contra! hle
        have hinter := Set.mem_iInter.mp (hu_valid α).1
        rcases hyα with rfl | rfl
        · have hm := hinter (⟨α₀, hle⟩, false)
          simp only [Bool.false_eq_true, ↓reduceIte, hO_eq] at hm
          exact hyO hm
        · have hm := hinter (⟨α₀, hle⟩, true)
          simp only [↓reduceIte, Set.mem_preimage, hO_eq] at hm
          exact hyO hm
    have : Countable (Set.Iio α₀) := (countable_Iio_omegaOneIdx α₀).to_subtype
    exact (Set.countable_iUnion fun _ ↦ (Set.countable_singleton _).insert _).mono hsub
  have hConc' := isConcentratedOnRationals_iff.mp hConc
  have hQ_cnt : (Set.range ((↑) : ℚ → ℝ)).Countable := Set.countable_range _
  have hNoAnti : ∀ D : Set ℝ, D ⊆ E → ∀ g : D → ℝ, (∀ x : D, g x ∈ E) → StrictAnti g →
      D.Countable := by
    intro D hDE g hgE hg
    by_contra hD_unc
    obtain ⟨U, f, D', hU_gδ, hf_anti, hD'D, hD'U, hD'_unc, hagree⟩ :=
      exists_isGδ_continuous_strictAnti_agree_uncountable hD_unc hg
    obtain ⟨α₀, hα₀⟩ := hanti_surj ⟨⟨U, hU_gδ⟩, ⟨f, hf_anti⟩⟩
    let E_low : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪
      ⋃ β : Set.Iic α₀, ({u β.1, u β.1 + 1} : Set ℝ)
    have : Countable (Set.Iic α₀) := (countable_Iic_omegaOneIdx α₀).to_subtype
    have hE_low_cnt : E_low.Countable :=
      (Set.countable_range _).union
        (Set.countable_iUnion fun _ ↦ (Set.countable_singleton _).insert _)
    let fPre_low : Set ℝ := Subtype.val '' (f ⁻¹' E_low)
    have hfPre_cnt : fPre_low.Countable :=
      (hE_low_cnt.preimage hf_anti.injective).image Subtype.val
    obtain ⟨x₀, hx₀D', hx₀_not⟩ := nonempty_of_not_countable fun hcnt :
        (D' \ (E_low ∪ fPre_low)).Countable ↦
      hD'_unc ((hcnt.union (hE_low_cnt.union hfPre_cnt)).mono (Set.subset_sdiff_union D' _))
    rw [Set.mem_union, not_or] at hx₀_not
    have hx₀D : x₀ ∈ D := hD'D hx₀D'
    have hx₀U : x₀ ∈ U := hD'U hx₀D'
    let y₀ : ℝ := f ⟨x₀, hx₀U⟩
    have hy₀E : y₀ ∈ E := by
      dsimp only [y₀]
      rw [hagree x₀ hx₀D hx₀U hx₀D']
      exact hgE ⟨x₀, hx₀D⟩
    have hy₀_not_low : y₀ ∉ E_low := fun hmem ↦ hx₀_not.2 ⟨⟨x₀, hx₀U⟩, hmem, rfl⟩
    have hex_pair : ∀ {z : ℝ}, z ∈ E → z ∉ E_low →
        ∃ (α : OmegaOneIdx) (b : Bool), α₀ < α ∧ z = u α + (if b then 1 else 0) := by
      rintro z (hzQ | hzU) hz_low
      · exact False.elim (hz_low (Or.inl hzQ))
      · rcases Set.mem_iUnion.mp hzU with ⟨α, hzα⟩
        have hlt : α₀ < α := by
          by_contra! hle
          exact hz_low (Or.inr (Set.mem_iUnion.mpr ⟨⟨α, hle⟩, hzα⟩))
        rcases hzα with rfl | rfl
        · exact ⟨α, false, hlt, by simp⟩
        · exact ⟨α, true, hlt, by simp⟩
    obtain ⟨α, bx, hα₀_α, hx₀_rep⟩ := hex_pair (hDE hx₀D) hx₀_not.1
    obtain ⟨γ, by_, hα₀_γ, hy₀_rep⟩ := hex_pair hy₀E hy₀_not_low
    have hmem_pair : ∀ (δ : OmegaOneIdx) (b : Bool),
        u δ + (if b then (1 : ℝ) else 0) ∈ ({u δ, u δ + 1} : Set ℝ) := by
      intro δ b; cases b <;> simp
    rcases lt_trichotomy α γ with hlt_αγ | rfl | hgt_αγ
    · let Eγ : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪
        ⋃ β : Set.Iio γ, ({u β.1, u β.1 + 1} : Set ℝ)
      have hx₀_Eγ : x₀ ∈ Eγ :=
        hx₀_rep ▸ Or.inr (Set.mem_iUnion.mpr ⟨⟨α, hlt_αγ⟩, hmem_pair α bx⟩)
      have hy₀_img : y₀ ∈ (antiEnum α₀).2.1 '' {w : (antiEnum α₀).1.1 | w.1 ∈ Eγ} := by
        rw [hα₀]; exact ⟨⟨x₀, hx₀U⟩, hx₀_Eγ, rfl⟩
      have huγ_shift : u γ ∈ shiftPre by_
          ((antiEnum α₀).2.1 '' {w : (antiEnum α₀).1.1 | w.1 ∈ Eγ}) := by
        cases by_
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hy₀_rep
          simpa only [shiftPre, Bool.false_eq_true, ↓reduceIte, ← hy₀_rep] using hy₀_img
        · simp only [↓reduceIte] at hy₀_rep
          simpa only [shiftPre, ↓reduceIte, Set.mem_preimage, ← hy₀_rep] using hy₀_img
      exact hu_not_avoid γ
        (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨α₀, hα₀_γ.le⟩, by_, huγ_shift⟩))))
    · have huα_diag : u α ∈ diagAntiSet (antiEnum α₀).1.1 (antiEnum α₀).2.1
          (if bx then 1 else 0) (if by_ then 1 else 0) := by
        rw [hα₀]
        exact ⟨hx₀_rep ▸ hx₀U, by simpa [← hx₀_rep, y₀] using hy₀_rep⟩
      exact hu_not_avoid α
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨α₀, hα₀_α.le⟩,
          Set.mem_iUnion.mpr ⟨bx, Set.mem_iUnion.mpr ⟨by_, huα_diag⟩⟩⟩))
    · let Eα : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪
        ⋃ β : Set.Iio α, ({u β.1, u β.1 + 1} : Set ℝ)
      have hy₀_Eα : y₀ ∈ Eα :=
        hy₀_rep ▸ Or.inr (Set.mem_iUnion.mpr ⟨⟨γ, hgt_αγ⟩, hmem_pair γ by_⟩)
      have hx₀_pre : x₀ ∈ Subtype.val '' ((antiEnum α₀).2.1 ⁻¹' Eα) := by
        rw [hα₀]; exact ⟨⟨x₀, hx₀U⟩, hy₀_Eα, rfl⟩
      have huα_shift : u α ∈ shiftPre bx (Subtype.val '' ((antiEnum α₀).2.1 ⁻¹' Eα)) := by
        cases bx
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hx₀_rep
          simpa only [shiftPre, Bool.false_eq_true, ↓reduceIte, ← hx₀_rep] using hx₀_pre
        · simp only [↓reduceIte] at hx₀_rep
          simpa only [shiftPre, ↓reduceIte, Set.mem_preimage, ← hx₀_rep] using hx₀_pre
      exact hu_not_avoid α
        (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨α₀, hα₀_α.le⟩, bx, huα_shift⟩)))
  exact ⟨E, hNot2Ent, hQE, hConc,
    not_isQSet_of_isConcentratedOn hQE hQ_cnt hConc' hE_unc,
    not_isLambdaSet_of_isConcentratedOn hQE hQ_cnt hConc' hE_unc,
    hE_unc, hNoAnti⟩

end Papers.arxiv_2511_12327

end
