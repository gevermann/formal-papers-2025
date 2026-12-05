module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Anastasiia Lianha,
   "On stable pairs of Hahn and extremal sections of separately continuous functions on the
   products with a scattered multiplier", arXiv:2501.01261, https://arxiv.org/abs/2501.01261v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.ScatteredCompact
public import Papers.arxiv_2501_01261.Defs

import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.UniformSpace.Pi
import Papers.arxiv_2501_01261.StablePairs

/-!
# Extremal Sections on Products with Scattered Compacta

This module formalizes Sections 3 and 4 of Maslyuchenko and Lianha (`arXiv:2501.01261`),
establishing properties of Baire-one functions and extremal sections on Alexandroff one-point
compactifications $\alpha T = T \cup \{\infty\}$ of discrete spaces $T$, together with stability
theorems for the pair of extremal sections $(\wedge_f, \vee_f)$ of separately continuous functions
on products $X \times Y$ with a scattered compact Hausdorff multiplier $Y$.

## Main declarations

- `Papers.arxiv_2501_01261.exists_countable_const_compl_onePoint_of_continuous`,
  `Papers.arxiv_2501_01261.exists_countable_const_compl_onePoint`: Lemma 3.1, showing that any
  continuous or Baire-one real-valued function on `OnePoint T` (for discrete `T`) is constant
  outside the image of a countable subset of `T`.
- `Papers.arxiv_2501_01261.exists_isSeparatelyContinuous_onePoint_not_baireOne`: Example 3.2,
  constructing on `OnePoint T × OnePoint T` (for uncountable discrete `T`) a separately continuous
  function whose minimal and maximal sections are not Baire-one.
- `Papers.arxiv_2501_01261.isStablePairOfHahn_of_separableSpace_onePoint`: Proposition 3.3,
  showing that `(minSection f, maxSection f)` is a stable pair of Hahn for every separately
  continuous `f : X → OnePoint T → ℝ` with `X` separable and `T` discrete.
- `Papers.arxiv_2501_01261.countable_of_isScatteredSpace_firstCountable_compact`: Proposition 4.1,
  showing that every first-countable scattered compact Hausdorff space is countable.
- `Papers.arxiv_2501_01261.isStablePairOfHahn_of_separableSpace_isScatteredSpace`: Theorem 4.2,
  showing that `(minSection f, maxSection f)` is a stable pair of Hahn for every separately
  continuous `f : X → Y → EReal` with `X` separable and `Y` nonempty scattered compact Hausdorff.
- `Papers.arxiv_2501_01261.isStablePairOfHahn_of_isScatteredSpace_suslin`: Theorem 4.3, showing
  that `(minSection f, maxSection f)` is a stable pair of Hahn for every separately continuous
  `f : X → Y → EReal` with `X` compact Hausdorff, `Y` nonempty scattered compact Hausdorff, and
  at least one of `X` or `Y` satisfying the Suslin property (countable chain condition).

## Source correspondence

- `main.tex` (`arXiv:2501.01261`):
  - Section 3 (`The space \alpha T`, lines 313–370):
    - Lemma 3.1 (`\label{l7}`, lines 315–330):
      `exists_countable_const_compl_onePoint_of_continuous`,
      `exists_countable_const_compl_onePoint`.
    - Example 3.2 (`\label{tv1}`, lines 332–350):
      `exists_isSeparatelyContinuous_onePoint_not_baireOne`.
    - Proposition 3.3 (`\label{tv2}`, lines 353–369):
      `isStablePairOfHahn_of_separableSpace_onePoint`.
  - Section 4 (`Scattered compacts`, lines 372–437):
    - Proposition 4.1 (`\label{tv3}`, lines 388–403):
      `countable_of_isScatteredSpace_firstCountable_compact`.
    - Theorem 4.2 (`\label{t4}`, lines 408–421):
      `isStablePairOfHahn_of_separableSpace_isScatteredSpace`.
    - Theorem 4.3 (`\label{t5}`, lines 424–437):
      `isStablePairOfHahn_of_isScatteredSpace_suslin`.

## Formalization Notes

None.
-/

public section

open Filter Function PaperLib.Topology Set Topology
open scoped Cardinal OnePoint

namespace Papers.arxiv_2501_01261

section PrivateHelpers

/-- The continuous slice map `a ↦ (b ↦ (f₀ a b : ℝ))` into `PointwiseContinuousMap B ℝ`. -/
private def slicePointwiseMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f₀ : A → B → Icc (0 : ℝ) 1} (hf₀ : IsSeparatelyContinuous f₀) (a : A) :
    PointwiseContinuousMap B ℝ :=
  PointwiseContinuousMap.ofContinuousMap
    ⟨fun b ↦ (f₀ a b : ℝ), continuous_subtype_val.comp (hf₀.continuous_right a)⟩

private lemma continuous_slicePointwiseMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f₀ : A → B → Icc (0 : ℝ) 1} (hf₀ : IsSeparatelyContinuous f₀) :
    Continuous (slicePointwiseMap hf₀) := by
  rw [PointwiseContinuousMap.continuous_iff_forall_eval]
  intro b
  exact continuous_subtype_val.comp (hf₀.continuous_left b)

private lemma isSeparatelyContinuous_swap {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B → C} (hf : IsSeparatelyContinuous f) :
    IsSeparatelyContinuous (fun b a ↦ f a b) :=
  ⟨hf.2, hf.1⟩

universe u v

/-- Cross-universe preservation of the Suslin property under continuous surjections. -/
private lemma hasSuslinProperty_of_continuous_surjective
    {K : Type u} {X : Type v} [TopologicalSpace K] [TopologicalSpace X]
    (hK : TopologicalSpace.HasSuslinProperty K) {f : K → X}
    (hf_cont : Continuous f) (hf_surj : Surjective f) :
    TopologicalSpace.HasSuslinProperty X := by
  rw [TopologicalSpace.hasSuslinProperty_iff, TopologicalSpace.cellularity_def X]
  refine csSup_le (TopologicalSpace.nonempty_cellularity_set X) ?_
  rintro κ ⟨C, hC, rfl⟩
  have himg :=
    TopologicalSpace.isCellularFamily_preimage_of_continuous_surjective hf_cont hf_surj hC
  have hlift : Cardinal.lift.{u} #C ≤ Cardinal.lift.{u} Cardinal.aleph0 := by
    calc Cardinal.lift.{u} #C
        = Cardinal.lift.{v} #((Set.preimage f) '' C) :=
            Cardinal.lift_mk_eq'.mpr ⟨Equiv.Set.image _ C hf_surj.preimage_injective⟩
      _ ≤ Cardinal.lift.{v} (TopologicalSpace.cellularity K) :=
            Cardinal.lift_le.mpr (TopologicalSpace.card_le_cellularity_of_isCellularFamily himg)
      _ ≤ Cardinal.lift.{v} Cardinal.aleph0 :=
            Cardinal.lift_le.mpr (TopologicalSpace.hasSuslinProperty_iff.mp hK)
      _ = Cardinal.lift.{u} Cardinal.aleph0 := by simp
  exact Cardinal.lift_le.mp hlift

/-- Reduction of `(minSection f, maxSection f)` to the countable compact image of `Y` in
`PointwiseContinuousMap X ℝ`. -/
private lemma isStablePairOfHahn_of_countable_range_psi
    {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X → Y → EReal} (hf : IsSeparatelyContinuous f)
    (hcnt : Countable (Set.range (slicePointwiseMap
      (isSeparatelyContinuous_swap
        (erealHomeomorphUnit.continuous.comp_isSeparatelyContinuous hf))))) :
    IsStablePairOfHahn (minSection f) (maxSection f) := by
  let f₀ : X → Y → Icc (0 : ℝ) 1 := fun x y ↦ erealHomeomorphUnit (f x y)
  have hf₀ : IsSeparatelyContinuous f₀ :=
    Continuous.comp_isSeparatelyContinuous erealHomeomorphUnit.continuous hf
  let ψ : Y → PointwiseContinuousMap X ℝ := slicePointwiseMap (isSeparatelyContinuous_swap hf₀)
  have hψ : Continuous ψ := continuous_slicePointwiseMap (isSeparatelyContinuous_swap hf₀)
  let Y' := Set.range ψ
  have : CompactSpace Y' := isCompact_iff_compactSpace.mp (isCompact_range hψ)
  have : Nonempty Y' := ⟨⟨ψ (Classical.arbitrary Y), mem_range_self _⟩⟩
  have : Countable Y' := hcnt
  have hy'_mem : ∀ (x : X) (y' : Y'), y'.1 x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨_, y, rfl⟩
    exact (f₀ x y).2
  let f' : X → Y' → EReal := fun x y' ↦ erealHomeomorphUnit.symm ⟨y'.1 x, hy'_mem x y'⟩
  have hf' : IsSeparatelyContinuous f' := by
    refine ⟨fun x ↦ ?_, fun y' ↦ ?_⟩
    · refine erealHomeomorphUnit.symm.continuous.comp ?_
      exact ((PointwiseContinuousMap.continuous_eval_const x).comp
        continuous_subtype_val).subtype_mk _
    · exact erealHomeomorphUnit.symm.continuous.comp (y'.1.continuous.subtype_mk _)
  have hpair' : IsStablePairOfHahn (minSection f') (maxSection f') :=
    isStablePairOfHahn_of_compactSpace_countable hf'
  have hmin : minSection f = minSection f' := by
    ext x
    refine le_antisymm ?_ ?_
    · refine le_iInf fun y' ↦ ?_
      rcases y' with ⟨_, y, rfl⟩
      have hval : f' x ⟨ψ y, mem_range_self y⟩ = f x y := by
        have hsub : (⟨(ψ y) x, hy'_mem x ⟨ψ y, mem_range_self y⟩⟩ : Icc (0 : ℝ) 1) =
            erealHomeomorphUnit (f x y) := by
          ext; rfl
        simp [f', hsub]
      rw [hval]
      exact iInf_le (f x) y
    · refine le_iInf fun y ↦ ?_
      have hval : f' x ⟨ψ y, mem_range_self y⟩ = f x y := by
        have hsub : (⟨(ψ y) x, hy'_mem x ⟨ψ y, mem_range_self y⟩⟩ : Icc (0 : ℝ) 1) =
            erealHomeomorphUnit (f x y) := by
          ext; rfl
        simp [f', hsub]
      rw [← hval]
      exact iInf_le (f' x) ⟨ψ y, mem_range_self y⟩
  have hmax : maxSection f = maxSection f' := by
    ext x
    refine le_antisymm ?_ ?_
    · refine iSup_le fun y ↦ ?_
      have hval : f' x ⟨ψ y, mem_range_self y⟩ = f x y := by
        have hsub : (⟨(ψ y) x, hy'_mem x ⟨ψ y, mem_range_self y⟩⟩ : Icc (0 : ℝ) 1) =
            erealHomeomorphUnit (f x y) := by
          ext; rfl
        simp [f', hsub]
      rw [← hval]
      exact le_iSup (f' x) ⟨ψ y, mem_range_self y⟩
    · refine iSup_le fun y' ↦ ?_
      rcases y' with ⟨_, y, rfl⟩
      have hval : f' x ⟨ψ y, mem_range_self y⟩ = f x y := by
        have hsub : (⟨(ψ y) x, hy'_mem x ⟨ψ y, mem_range_self y⟩⟩ : Icc (0 : ℝ) 1) =
            erealHomeomorphUnit (f x y) := by
          ext; rfl
        simp [f', hsub]
      rw [hval]
      exact le_iSup (f x) y
  rw [hmin, hmax]
  exact hpair'

end PrivateHelpers

section AlphaTSpace

/-- Continuous case of **Lemma 3.1**: every continuous real-valued function on the
Alexandroff one-point compactification `OnePoint T` of a discrete space `T` is constant outside the
image of a countable subset of `T`. -/
theorem exists_countable_const_compl_onePoint_of_continuous
    {T : Type*} [TopologicalSpace T] [DiscreteTopology T]
    {f : OnePoint T → ℝ} (hf : Continuous f) :
    ∃ S : Set T, S.Countable ∧ ∀ x : OnePoint T, x ∉ ((↑) '' S : Set (OnePoint T)) → f x = f ∞ := by
  have hex : ∀ n : ℕ, ∃ E : Set T, E.Finite ∧
      ∀ t : T, t ∉ E → dist (f (t : OnePoint T)) (f ∞) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hnhds : f ⁻¹' Metric.ball (f ∞) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (∞ : OnePoint T) :=
      hf.continuousAt (Metric.ball_mem_nhds (f ∞) (by positivity))
    rw [mem_nhds_iff] at hnhds
    obtain ⟨U, hUsub, hUo, hinftyU⟩ := hnhds
    have hUc_comp : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
    let E : Set T := ((↑) : T → OnePoint T) ⁻¹' Uᶜ
    have hE_comp : IsCompact E :=
      (OnePoint.isOpenEmbedding_coe.isInducing).isCompact_preimage' hUc_comp fun x hxU ↦ by
        induction x using OnePoint.rec with
        | infty => exact absurd hinftyU hxU
        | coe t => exact ⟨t, rfl⟩
    refine ⟨E, hE_comp.finite_of_discrete, fun t htE ↦ ?_⟩
    have htU : (t : OnePoint T) ∈ U := by
      by_contra hnot
      exact htE hnot
    exact hUsub htU
  choose E hEfin hEdist using hex
  refine ⟨⋃ n : ℕ, E n, countable_iUnion fun n ↦ (hEfin n).countable, fun x hx ↦ ?_⟩
  rcases x with _ | t
  · rfl
  · have ht_not : ∀ n : ℕ, t ∉ E n := fun n htn ↦
      hx ⟨t, mem_iUnion.mpr ⟨n, htn⟩, rfl⟩
    have hle0 : dist (f (t : OnePoint T)) (f ∞) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        fun n ↦ (hEdist n t (ht_not n)).le
    exact dist_le_zero.mp hle0

/-- **Lemma 3.1**: every Baire-one real-valued function on the Alexandroff one-point
compactification `OnePoint T` of a discrete space `T` is constant outside the image of a countable
subset of `T`. -/
theorem exists_countable_const_compl_onePoint
    {T : Type*} [TopologicalSpace T] [DiscreteTopology T]
    {f : OnePoint T → ℝ}
    (hf : ∃ fn : ℕ → C(OnePoint T, ℝ), ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x))) :
    ∃ S : Set T, S.Countable ∧ ∀ x : OnePoint T, x ∉ ((↑) '' S : Set (OnePoint T)) → f x = f ∞ := by
  obtain ⟨fn, hfn⟩ := hf
  have hex : ∀ n : ℕ, ∃ S : Set T, S.Countable ∧
      ∀ x : OnePoint T, x ∉ ((↑) '' S : Set (OnePoint T)) → fn n x = fn n ∞ :=
    fun n ↦ exists_countable_const_compl_onePoint_of_continuous (fn n).continuous
  choose S hScnt hSeq using hex
  refine ⟨⋃ n : ℕ, S n, countable_iUnion hScnt, fun x hx ↦ ?_⟩
  have hfun_eq : (fun n ↦ fn n x) = (fun n ↦ fn n ∞) := by
    ext n
    refine hSeq n x fun hmem ↦ hx ?_
    obtain ⟨t, htn, rfl⟩ := hmem
    exact ⟨t, mem_iUnion.mpr ⟨n, htn⟩, rfl⟩
  have hx_tendsto : Tendsto (fun n ↦ fn n ∞) atTop (𝓝 (f x)) := hfun_eq ▸ hfn x
  exact tendsto_nhds_unique hx_tendsto (hfn ∞)

/-- **Example 3.2**: if `T` is an uncountable discrete space and
`X = Y = OnePoint T`, there exists a separately continuous function `f : X → Y → ℝ` whose
minimal and maximal sections `minSectionReal f` and `maxSectionReal f` are not Baire-one. -/
theorem exists_isSeparatelyContinuous_onePoint_not_baireOne
    {T : Type*} [TopologicalSpace T] [DiscreteTopology T] (hT : ¬ Countable T) :
    ∃ f : OnePoint T → OnePoint T → ℝ,
      IsSeparatelyContinuous f ∧
      (¬ ∃ fn : ℕ → C(OnePoint T, ℝ),
        ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (minSectionReal f x))) ∧
      (¬ ∃ fn : ℕ → C(OnePoint T, ℝ),
        ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (maxSectionReal f x))) := by
  have hInf : Infinite T := by
    rw [← not_finite_iff_infinite]
    intro hfin
    exact hT inferInstance
  have hcard : Cardinal.mk (Fin 3 × T) = Cardinal.mk T := by
    rw [Cardinal.mk_prod, Cardinal.mk_fintype, Fintype.card_fin]
    simp only [Cardinal.lift_natCast, Cardinal.lift_uzero]
    exact Cardinal.mul_eq_right (Cardinal.aleph0_le_mk T)
      ((by norm_num : (3 : Cardinal) ≤ Cardinal.aleph0).trans (Cardinal.aleph0_le_mk T))
      (by norm_num)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let Ti : Fin 3 → Set T := fun i ↦ Set.range (fun t : T ↦ e (i, t))
  have hTi_uncount : ∀ i : Fin 3, ¬ (Ti i).Countable := by
    intro i hcnt
    have hinj : Injective (fun t : T ↦ e (i, t)) := fun t₁ t₂ h ↦
      (Prod.mk.inj (e.injective h)).2
    have : Countable (Ti i) := hcnt
    have : Countable T := Function.Injective.countable
      (f := fun t : T ↦ (⟨e (i, t), ⟨t, rfl⟩⟩ : Ti i))
      fun t₁ t₂ h ↦ hinj (congrArg Subtype.val h)
    exact hT this
  have hT12_disj : Disjoint (Ti 1) (Ti 2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, h⟩
    have h0 := (Prod.mk.inj (e.injective h)).1
    exact absurd h0 (by decide)
  classical
  let f : OnePoint T → OnePoint T → ℝ := fun x y ↦
    if ∃ t ∈ Ti 1, x = (t : OnePoint T) ∧ y = (t : OnePoint T) then 1
    else if ∃ t ∈ Ti 2, x = (t : OnePoint T) ∧ y = (t : OnePoint T) then -1
    else 0
  have hf_symm : ∀ x y, f x y = f y x := by
    intro x y
    dsimp [f]
    simp only [and_comm]
  have hf_infty_right : ∀ x, f x ∞ = 0 := by
    intro x
    dsimp [f]
    simp
  have hf_coe_ne : ∀ {t s : T}, t ≠ s → f (t : OnePoint T) (s : OnePoint T) = 0 := by
    intro t s hts
    dsimp [f]
    simp [hts]
  have hf_diag_1 : ∀ {t : T}, t ∈ Ti 1 → f (t : OnePoint T) (t : OnePoint T) = 1 := by
    intro t ht
    dsimp [f]
    exact ite_eq_left ⟨t, ht, rfl, rfl⟩
  have hf_diag_2 : ∀ {t : T}, t ∈ Ti 2 → f (t : OnePoint T) (t : OnePoint T) = -1 := by
    intro t ht
    have hnot1 : ¬ ∃ s ∈ Ti 1, (t : OnePoint T) = (s : OnePoint T) ∧
        (t : OnePoint T) = (s : OnePoint T) := by
      rintro ⟨s, hs1, hts, -⟩
      rw [OnePoint.coe_eq_coe] at hts
      subst hts
      exact Set.disjoint_left.mp hT12_disj hs1 ht
    dsimp [f]
    rw [ite_eq_right hnot1, ite_eq_left ⟨t, ht, rfl, rfl⟩]
  have hf_bdd : ∀ x y, -1 ≤ f x y ∧ f x y ≤ 1 := by
    intro x y
    dsimp [f]
    split_ifs <;> norm_num
  have hf_cont_right : ∀ x : OnePoint T, Continuous (f x) := by
    intro x
    induction x using OnePoint.rec with
    | infty =>
      have hzero : f ∞ = fun _ ↦ (0 : ℝ) := funext fun y ↦ by rw [hf_symm, hf_infty_right]
      rw [hzero]
      exact continuous_const
    | coe t =>
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y = (t : OnePoint T)
      · subst hy
        have ho_sing : IsOpen ({(t : OnePoint T)} : Set (OnePoint T)) := by
          simpa using OnePoint.isOpenEmbedding_coe.isOpenMap {t} (isOpen_discrete {t})
        exact ((continuousOn_singleton (f (t : OnePoint T)) (t : OnePoint T)).continuousAt
          (ho_sing.mem_nhds (mem_singleton _)))
      · have ho_compl : IsOpen ({(t : OnePoint T)}ᶜ : Set (OnePoint T)) :=
          isClosed_singleton.isOpen_compl
        have hconst : ContinuousOn (fun _ : OnePoint T ↦ (0 : ℝ)) {(t : OnePoint T)}ᶜ :=
          continuousOn_const
        have hcongr : ContinuousOn (f (t : OnePoint T)) {(t : OnePoint T)}ᶜ := by
          refine hconst.congr fun z hz ↦ ?_
          induction z using OnePoint.rec with
          | infty => exact hf_infty_right _
          | coe s =>
            have hne : t ≠ s := fun h ↦ hz (by simp [h])
            exact hf_coe_ne hne
        exact hcongr.continuousAt (ho_compl.mem_nhds hy)
  have hf_sep : IsSeparatelyContinuous f :=
    ⟨hf_cont_right, fun y ↦ by simpa only [hf_symm] using hf_cont_right y⟩
  have hmax_T1 : ∀ {t : T}, t ∈ Ti 1 → maxSectionReal f (t : OnePoint T) = 1 := by
    intro t ht
    rw [maxSectionReal_apply]
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun y ↦ (hf_bdd _ y).2
    · rw [← hf_diag_1 ht]
      exact le_ciSup ⟨1, forall_mem_range.mpr fun y ↦ (hf_bdd _ y).2⟩ (t : OnePoint T)
  have hmax_not_T1 : ∀ {t : T}, t ∉ Ti 1 → maxSectionReal f (t : OnePoint T) = 0 := by
    intro t ht
    rw [maxSectionReal_apply]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun y ↦ ?_
      induction y using OnePoint.rec with
      | infty => rw [hf_infty_right]
      | coe s =>
        by_cases hts : t = s
        · subst hts
          dsimp [f]
          have hnot1 : ¬ ∃ u ∈ Ti 1, (t : OnePoint T) = (u : OnePoint T) ∧
              (t : OnePoint T) = (u : OnePoint T) := by
            rintro ⟨u, hu, htu, -⟩
            rw [OnePoint.coe_eq_coe] at htu
            exact ht (htu ▸ hu)
          rw [ite_eq_right hnot1]
          split_ifs <;> norm_num
        · rw [hf_coe_ne hts]
    · rw [← hf_infty_right (t : OnePoint T)]
      exact le_ciSup ⟨1, forall_mem_range.mpr fun y ↦ (hf_bdd _ y).2⟩ ∞
  have hmax_infty : maxSectionReal f ∞ = 0 := by
    rw [maxSectionReal_apply]
    have hzero : (fun y ↦ f ∞ y) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      rw [hf_symm, hf_infty_right]
    rw [hzero]
    exact ciSup_const
  have hmin_T2 : ∀ {t : T}, t ∈ Ti 2 → minSectionReal f (t : OnePoint T) = -1 := by
    intro t ht
    rw [minSectionReal_apply]
    refine le_antisymm ?_ ?_
    · rw [← hf_diag_2 ht]
      exact ciInf_le ⟨-1, forall_mem_range.mpr fun y ↦ (hf_bdd _ y).1⟩ (t : OnePoint T)
    · exact le_ciInf fun y ↦ (hf_bdd _ y).1
  have hmin_not_T2 : ∀ {t : T}, t ∉ Ti 2 → minSectionReal f (t : OnePoint T) = 0 := by
    intro t ht
    rw [minSectionReal_apply]
    refine le_antisymm ?_ ?_
    · rw [← hf_infty_right (t : OnePoint T)]
      exact ciInf_le ⟨-1, forall_mem_range.mpr fun y ↦ (hf_bdd _ y).1⟩ ∞
    · refine le_ciInf fun y ↦ ?_
      induction y using OnePoint.rec with
      | infty => rw [hf_infty_right]
      | coe s =>
        by_cases hts : t = s
        · subst hts
          dsimp [f]
          have hnot2 : ¬ ∃ u ∈ Ti 2, (t : OnePoint T) = (u : OnePoint T) ∧
              (t : OnePoint T) = (u : OnePoint T) := by
            rintro ⟨u, hu, htu, -⟩
            rw [OnePoint.coe_eq_coe] at htu
            exact ht (htu ▸ hu)
          by_cases h1 : ∃ u ∈ Ti 1, (t : OnePoint T) = (u : OnePoint T) ∧
              (t : OnePoint T) = (u : OnePoint T)
          · rw [ite_eq_left h1]
            norm_num
          · rw [ite_eq_right h1, ite_eq_right hnot2]
        · rw [hf_coe_ne hts]
  have hmin_infty : minSectionReal f ∞ = 0 := by
    rw [minSectionReal_apply]
    have hzero : (fun y ↦ f ∞ y) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      rw [hf_symm, hf_infty_right]
    rw [hzero]
    exact ciInf_const
  refine ⟨f, hf_sep, ?_, ?_⟩
  · intro hbaire
    obtain ⟨S, hScnt, hSconst⟩ := exists_countable_const_compl_onePoint hbaire
    have hne : (Ti 2 \ S).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hTi_uncount 2 (hScnt.mono hempty)
    obtain ⟨t, ht2, htS⟩ := hne
    have hnotS : (t : OnePoint T) ∉ ((↑) '' S : Set (OnePoint T)) := by
      rintro ⟨s, hsS, hst⟩
      rw [OnePoint.coe_eq_coe] at hst
      exact htS (hst ▸ hsS)
    have h1 := hSconst (t : OnePoint T) hnotS
    rw [hmin_T2 ht2, hmin_infty] at h1
    norm_num at h1
  · intro hbaire
    obtain ⟨S, hScnt, hSconst⟩ := exists_countable_const_compl_onePoint hbaire
    have hne : (Ti 1 \ S).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hTi_uncount 1 (hScnt.mono hempty)
    obtain ⟨t, ht1, htS⟩ := hne
    have hnotS : (t : OnePoint T) ∉ ((↑) '' S : Set (OnePoint T)) := by
      rintro ⟨s, hsS, hst⟩
      rw [OnePoint.coe_eq_coe] at hst
      exact htS (hst ▸ hsS)
    have h1 := hSconst (t : OnePoint T) hnotS
    rw [hmax_T1 ht1, hmax_infty] at h1
    norm_num at h1

/-- **Proposition 3.3**: if `X` is a separable topological space, `T` is a discrete
space, and `f : X → OnePoint T → ℝ` is separately continuous, then `(minSection f, maxSection f)`
is a stable pair of Hahn on `X` (where `f` is coerced into `EReal`). -/
theorem isStablePairOfHahn_of_separableSpace_onePoint
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace T] [DiscreteTopology T]
    {f : X → OnePoint T → ℝ} (hf : IsSeparatelyContinuous f) :
    IsStablePairOfHahn
      (minSection (fun x y ↦ (f x y : EReal)))
      (maxSection (fun x y ↦ (f x y : EReal))) := by
  obtain ⟨A, hAcnt, hAdense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable A := hAcnt.to_subtype
  have hex : ∀ a : A, ∃ S : Set T, S.Countable ∧
      ∀ y : OnePoint T, y ∉ ((↑) '' S : Set (OnePoint T)) → f a.1 y = f a.1 ∞ :=
    fun a ↦ exists_countable_const_compl_onePoint_of_continuous (hf.continuous_right a.1)
  choose S_fam hScnt hSeq using hex
  let S : Set T := ⋃ a : A, S_fam a
  have hS_count : S.Countable := countable_iUnion hScnt
  have hagree : ∀ (x : X) (y : OnePoint T),
      y ∉ ((↑) '' S : Set (OnePoint T)) → f x y = f x ∞ := by
    intro x y hy
    have h_on_A : EqOn (fun z ↦ f z y) (fun z ↦ f z ∞) A := by
      intro a ha
      refine hSeq ⟨a, ha⟩ y fun hmem ↦ hy ?_
      obtain ⟨t, hta, rfl⟩ := hmem
      exact ⟨t, mem_iUnion.mpr ⟨⟨a, ha⟩, hta⟩, rfl⟩
    exact congrFun
      (Continuous.ext_on hAdense (hf.continuous_left y) (hf.continuous_left ∞) h_on_A) x
  let Y₁ : Set (OnePoint T) := insert ∞ ((↑) '' S)
  have hY₁_closed : IsClosed Y₁ := by
    rw [← isOpen_compl_iff, OnePoint.isOpen_iff_of_notMem (by simp [Y₁])]
    exact isOpen_discrete _
  have : CompactSpace Y₁ := isCompact_iff_compactSpace.mp hY₁_closed.isCompact
  have : Nonempty Y₁ := ⟨⟨∞, mem_insert ∞ _⟩⟩
  have : Countable Y₁ := ((hS_count.image _).insert ∞).to_subtype
  let fE : X → OnePoint T → EReal := fun x y ↦ (f x y : EReal)
  have hfE : IsSeparatelyContinuous fE :=
    Continuous.comp_isSeparatelyContinuous continuous_coe_real_ereal hf
  let f₁ : X → Y₁ → EReal := fun x y₁ ↦ fE x y₁.1
  have hf₁ : IsSeparatelyContinuous f₁ :=
    hfE.comp_continuous continuous_id continuous_subtype_val
  have hpair₁ : IsStablePairOfHahn (minSection f₁) (maxSection f₁) :=
    isStablePairOfHahn_of_compactSpace_countable hf₁
  have hmin : minSection fE = minSection f₁ := by
    ext x
    refine le_antisymm ?_ ?_
    · exact le_iInf fun y₁ ↦ iInf_le (fE x) y₁.1
    · refine le_iInf fun y ↦ ?_
      by_cases hy : y ∈ Y₁
      · exact iInf_le (f₁ x) ⟨y, hy⟩
      · have hnotS : y ∉ ((↑) '' S : Set (OnePoint T)) := fun h ↦ hy (mem_insert_of_mem ∞ h)
        have hval : fE x y = f₁ x ⟨∞, mem_insert ∞ _⟩ := by
          simp [fE, f₁, hagree x y hnotS]
        rw [hval]
        exact iInf_le (f₁ x) ⟨∞, mem_insert ∞ _⟩
  have hmax : maxSection fE = maxSection f₁ := by
    ext x
    refine le_antisymm ?_ ?_
    · refine iSup_le fun y ↦ ?_
      by_cases hy : y ∈ Y₁
      · exact le_iSup (f₁ x) ⟨y, hy⟩
      · have hnotS : y ∉ ((↑) '' S : Set (OnePoint T)) := fun h ↦ hy (mem_insert_of_mem ∞ h)
        have hval : fE x y = f₁ x ⟨∞, mem_insert ∞ _⟩ := by
          simp [fE, f₁, hagree x y hnotS]
        rw [hval]
        exact le_iSup (f₁ x) ⟨∞, mem_insert ∞ _⟩
    · exact iSup_le fun y₁ ↦ le_iSup (fE x) y₁.1
  change IsStablePairOfHahn (minSection fE) (maxSection fE)
  rw [hmin, hmax]
  exact hpair₁

end AlphaTSpace

section ScatteredCompacta

/-- **Proposition 4.1**: every first-countable scattered compact Hausdorff space is
countable. -/
theorem countable_of_isScatteredSpace_firstCountable_compact
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X]
    (hX : TopologicalSpace.IsScatteredSpace X) :
    Countable X :=
  hX.countable_of_firstCountableTopology_of_compactSpace

/-- **Theorem 4.2**: if `X` is a separable topological space, `Y` is a nonempty
scattered compact space, and `f : X → Y → EReal` is separately continuous, then
`(minSection f, maxSection f)` is a stable pair of Hahn on `X`. -/
theorem isStablePairOfHahn_of_separableSpace_isScatteredSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (hY : TopologicalSpace.IsScatteredSpace Y)
    {f : X → Y → EReal} (hf : IsSeparatelyContinuous f) :
    IsStablePairOfHahn (minSection f) (maxSection f) := by
  let f₀ : X → Y → Icc (0 : ℝ) 1 := fun x y ↦ erealHomeomorphUnit (f x y)
  have hf₀ : IsSeparatelyContinuous f₀ :=
    Continuous.comp_isSeparatelyContinuous erealHomeomorphUnit.continuous hf
  let ψ : Y → PointwiseContinuousMap X ℝ := slicePointwiseMap (isSeparatelyContinuous_swap hf₀)
  have hψ : Continuous ψ := continuous_slicePointwiseMap (isSeparatelyContinuous_swap hf₀)
  let Y' := Set.range ψ
  have : CompactSpace Y' := isCompact_iff_compactSpace.mp (isCompact_range hψ)
  have hY'sc : TopologicalSpace.IsScatteredSpace Y' := hY.range_of_compactSpace hψ
  obtain ⟨T, hTcnt, hTdense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable T := hTcnt.to_subtype
  let res : Y' → (T → ℝ) := fun y' t ↦ y'.1 t.1
  have hres_cont : Continuous res :=
    continuous_pi fun t ↦ (PointwiseContinuousMap.continuous_eval_const t.1).comp
      continuous_subtype_val
  have hres_inj : Injective res := by
    intro y₁' y₂' heq
    apply Subtype.ext
    apply PointwiseContinuousMap.ext
    intro x
    exact congrFun
      (Continuous.ext_on hTdense y₁'.1.continuous y₂'.1.continuous fun z hzT ↦
        congrFun heq ⟨z, hzT⟩) x
  have hres_ind : Topology.IsInducing res := (hres_cont.isClosedEmbedding hres_inj).isInducing
  have : FirstCountableTopology Y' := hres_ind.firstCountableTopology
  have hY'cnt : Countable Y' := countable_of_isScatteredSpace_firstCountable_compact hY'sc
  exact isStablePairOfHahn_of_countable_range_psi hf hY'cnt

/-- **Theorem 4.3**: if `X` is a compact space, `Y` is a nonempty scattered compact
space, at least one of `X` or `Y` satisfies the Suslin property (countable chain condition), and
`f : X → Y → EReal` is separately continuous, then `(minSection f, maxSection f)` is a stable
pair of Hahn on `X`. -/
theorem isStablePairOfHahn_of_isScatteredSpace_suslin
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (hY : TopologicalSpace.IsScatteredSpace Y)
    (hccc : TopologicalSpace.HasSuslinProperty X ∨ TopologicalSpace.HasSuslinProperty Y)
    {f : X → Y → EReal} (hf : IsSeparatelyContinuous f) :
    IsStablePairOfHahn (minSection f) (maxSection f) := by
  by_cases hX : IsEmpty X
  · exact ⟨fun _ ↦ ContinuousMap.const X ⊥, fun x ↦ hX.elim x⟩
  · rw [not_isEmpty_iff] at hX
    let f₀ : X → Y → Icc (0 : ℝ) 1 := fun x y ↦ erealHomeomorphUnit (f x y)
    have hf₀ : IsSeparatelyContinuous f₀ :=
      Continuous.comp_isSeparatelyContinuous erealHomeomorphUnit.continuous hf
    rcases hccc with hcccX | hcccY
    · let φ : X → PointwiseContinuousMap Y ℝ := slicePointwiseMap hf₀
      have hφ : Continuous φ := continuous_slicePointwiseMap hf₀
      let X' := Set.range φ
      let φ_surj : X → X' := Set.codRestrict φ X' mem_range_self
      have hφ_surj_cont : Continuous φ_surj := hφ.codRestrict mem_range_self
      have hφ_surj_surj : Surjective φ_surj := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
      have hX'ccc : TopologicalSpace.HasSuslinProperty X' :=
        hasSuslinProperty_of_continuous_surjective hcccX hφ_surj_cont hφ_surj_surj
      have : TopologicalSpace.SeparableSpace X' :=
        TopologicalSpace.HasSuslinProperty.separableSpace_of_isCompact_pointwiseContinuousMap
          (isCompact_range hφ) hX'ccc
      have hx'_mem : ∀ (x' : X') (y : Y), x'.1 y ∈ Set.Icc (0 : ℝ) 1 := by
        rintro ⟨_, x, rfl⟩ y
        exact (f₀ x y).2
      let f' : X' → Y → EReal := fun x' y ↦ erealHomeomorphUnit.symm ⟨x'.1 y, hx'_mem x' y⟩
      have hf' : IsSeparatelyContinuous f' := by
        refine ⟨fun x' ↦ ?_, fun y ↦ ?_⟩
        · exact erealHomeomorphUnit.symm.continuous.comp (x'.1.continuous.subtype_mk _)
        · refine erealHomeomorphUnit.symm.continuous.comp ?_
          exact ((PointwiseContinuousMap.continuous_eval_const y).comp
            continuous_subtype_val).subtype_mk _
      have hpair' : IsStablePairOfHahn (minSection f') (maxSection f') :=
        isStablePairOfHahn_of_separableSpace_isScatteredSpace hY hf'
      have hcomp := hpair'.comp_continuous hφ_surj_cont
      have hmin : minSection f' ∘ φ_surj = minSection f := by
        ext x
        simp only [comp_apply, minSection_apply]
        congr 1
        ext y
        have hsub : (⟨(φ_surj x).1 y, hx'_mem (φ_surj x) y⟩ : Icc (0 : ℝ) 1) =
            erealHomeomorphUnit (f x y) := by
          ext; rfl
        simp [f', hsub]
      have hmax : maxSection f' ∘ φ_surj = maxSection f := by
        ext x
        simp only [comp_apply, maxSection_apply]
        congr 1
        ext y
        have hsub : (⟨(φ_surj x).1 y, hx'_mem (φ_surj x) y⟩ : Icc (0 : ℝ) 1) =
            erealHomeomorphUnit (f x y) := by
          ext; rfl
        simp [f', hsub]
      rw [hmin, hmax] at hcomp
      exact hcomp
    · let ψ : Y → PointwiseContinuousMap X ℝ := slicePointwiseMap (isSeparatelyContinuous_swap hf₀)
      have hψ : Continuous ψ := continuous_slicePointwiseMap (isSeparatelyContinuous_swap hf₀)
      let Y' := Set.range ψ
      let ψ_surj : Y → Y' := Set.codRestrict ψ Y' mem_range_self
      have hψ_surj_cont : Continuous ψ_surj := hψ.codRestrict mem_range_self
      have hψ_surj_surj : Surjective ψ_surj := fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩
      have : CompactSpace Y' := isCompact_iff_compactSpace.mp (isCompact_range hψ)
      have hY'sc : TopologicalSpace.IsScatteredSpace Y' := hY.range_of_compactSpace hψ
      have hY'ccc : TopologicalSpace.HasSuslinProperty Y' :=
        hasSuslinProperty_of_continuous_surjective hcccY hψ_surj_cont hψ_surj_surj
      have : TopologicalSpace.SeparableSpace Y' :=
        TopologicalSpace.HasSuslinProperty.separableSpace_of_isCompact_pointwiseContinuousMap
          (isCompact_range hψ) hY'ccc
      obtain ⟨A, hAcnt, hAdense⟩ := TopologicalSpace.exists_countable_dense Y'
      have : Countable A := hAcnt.to_subtype
      let Φ : X → (A → ℝ) := fun x a ↦ a.1.1 x
      have hΦ : Continuous Φ := continuous_pi fun a ↦ a.1.1.continuous
      let Z := Set.range Φ
      let Φ_surj : X → Z := Set.codRestrict Φ Z mem_range_self
      have hΦ_surj_cont : Continuous Φ_surj := hΦ.codRestrict mem_range_self
      have hΦ_surj_surj : Surjective Φ_surj := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
      have hΦ_surj_quot : Topology.IsQuotientMap Φ_surj :=
        IsClosedMap.isQuotientMap hΦ_surj_cont.isClosedMap hΦ_surj_cont hΦ_surj_surj
      have : SecondCountableTopology Z := inferInstance
      have : TopologicalSpace.SeparableSpace Z :=
        TopologicalSpace.SecondCountableTopology.to_separableSpace
      obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense Z
      have : Countable D := hDcnt.to_subtype
      let res : Y' → (D → ℝ) := fun y' d ↦ y'.1 d.1.2.choose
      have hres_cont : Continuous res :=
        continuous_pi fun d ↦
          (PointwiseContinuousMap.continuous_eval_const d.1.2.choose).comp continuous_subtype_val
      have hres_inj : Injective res := by
        intro y₁' y₂' heq
        let evZ : Y' → Z → ℝ := fun y' z ↦ y'.1 z.2.choose
        have hevZ_comp : ∀ (y' : Y') (x : X), evZ y' (Φ_surj x) = y'.1 x := by
          intro y' x
          have h_on_A : EqOn (fun u : Y' ↦ u.1 (Φ_surj x).2.choose) (fun u : Y' ↦ u.1 x) A := by
            intro a ha
            have hΦeq : Φ (Φ_surj x).2.choose = Φ x := (Φ_surj x).2.choose_spec
            exact congrFun hΦeq ⟨a, ha⟩
          exact congrFun (Continuous.ext_on hAdense
            ((PointwiseContinuousMap.continuous_eval_const (Φ_surj x).2.choose).comp
              continuous_subtype_val)
            ((PointwiseContinuousMap.continuous_eval_const x).comp continuous_subtype_val)
            h_on_A) y'
        have hevZ_cont : ∀ y' : Y', Continuous (evZ y') := by
          intro y'
          rw [hΦ_surj_quot.continuous_iff]
          have heq_fn : evZ y' ∘ Φ_surj = fun x ↦ y'.1 x := funext (hevZ_comp y')
          rw [heq_fn]
          exact y'.1.continuous
        have hevZ_eq_on_D : EqOn (evZ y₁') (evZ y₂') D := by
          intro d hd
          exact congrFun heq ⟨d, hd⟩
        have hevZ_eq : evZ y₁' = evZ y₂' :=
          Continuous.ext_on hDdense (hevZ_cont y₁') (hevZ_cont y₂') hevZ_eq_on_D
        apply Subtype.ext
        apply PointwiseContinuousMap.ext
        intro x
        rw [← hevZ_comp y₁' x, ← hevZ_comp y₂' x, hevZ_eq]
      have hres_ind : Topology.IsInducing res := (hres_cont.isClosedEmbedding hres_inj).isInducing
      have : FirstCountableTopology Y' := hres_ind.firstCountableTopology
      have hY'cnt : Countable Y' := countable_of_isScatteredSpace_firstCountable_compact hY'sc
      exact isStablePairOfHahn_of_countable_range_psi hf hY'cnt

end ScatteredCompacta

end Papers.arxiv_2501_01261
