module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmiloud Chil, "About the relatively
   uniform completion of a principal ideal", arXiv:2507.01507, https://arxiv.org/abs/2507.01507.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_01507/README.md.
-/

public import PaperLib.Algebra.VectorLattice.RelativelyUniform
public import Papers.arxiv_2507_01507.PiecewiseLinearApprox
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Relatively Uniform Completion of `PL[0, 1]` and Principal-Ideal Criterion

This module formalizes Example 1 and the positive principal-ideal inclusion criterion from
Elmiloud Chil, *About the relatively uniform completion of a principal ideal* (`arXiv:2507.01507`),
under standard Lean axioms:

1. **Archimedean and relatively uniform completeness of `C(UnitInterval, ℝ)`**:
   `instIsArchimedeanLatticeGroupContinuousMapUnit` and `isRelUniformlyComplete_continuousMapUnit`.
2. **Canonical embedding into `DedekindCompletion PiecewiseLinearUnit`**:
   `continuousMapUnitToDedekindCompletion`, preserving and reflecting order (`_le_iff`) and
   extending `subtypeRieszHom` (`_subtypeRieszHom`, `_idContUnit`).
3. **Identification `E^{ru} ≃ C([0, 1], ℝ)`**:
   `uniformCompletionPiecewiseLinearEquiv` via
   `VectorLattice.uniformCompletion_le_of_isRelUniformlyComplete` and
   `VectorLattice.uniformCompletion_eq_of_isRelUniformlyComplete_of_dense`.
4. **Principal ideal `(E^{ru})_u ≃ (C([0, 1], ℝ))_u`, positive criterion, and strict inclusion**:
   - `principalOrderIdealUniformCompletionEquiv`: Riesz isomorphism between `(E^{ru})_u` and
     `(C([0, 1], ℝ))_u`.
   - `idContUnit_isOrderUnit_principalOrderIdeal`: `u(t) = t` is a strong order unit of
     `(C([0, 1], ℝ))_u`.
   - `mem_range_principalOrderIdealHom_uniformCompletion_of_tendsto_div`: if `f(0) = 0` and
     `f(t)/t` has a right-hand limit at `0`, then `f ∈ (C([0, 1], ℝ))_u` and its image in
     `DedekindCompletion PiecewiseLinearUnit` lies in `(E_u)^{ru}`.
   - `exists_not_mem_range_principalOrderIdealHom_uniformCompletion`: `t ↦ t sin(1/t)` lies in
     `(C([0, 1], ℝ))_u` but not in `(E_u)^{ru}`, establishing `(E_u)^{ru} ⊊ (E^{ru})_u`.

## Main declarations

- `instIsArchimedeanLatticeGroupContinuousMapUnit`, `isRelUniformlyComplete_continuousMapUnit`
- `continuousMapUnitToDedekindCompletion`,
  `continuousMapUnitToDedekindCompletion_subtypeRieszHom`,
  `continuousMapUnitToDedekindCompletion_idContUnit`,
  `continuousMapUnitToDedekindCompletion_le_iff`,
  `continuousMapUnitToDedekindCompletion_injective`
- `uniformCompletionPiecewiseLinearEquiv`,
  `uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom`,
  `uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom_apply`,
  `uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom_idUnit`
- `principalOrderIdealUniformCompletionEquiv`, `idContUnit_isOrderUnit_principalOrderIdeal`,
  `mem_range_principalOrderIdealHom_uniformCompletion_of_tendsto_div`,
  `exists_not_mem_range_principalOrderIdealHom_uniformCompletion`

## Source correspondence

Corresponds to Example 1 and the positive principal-ideal membership criterion in Section 1 of
Elmiloud Chil, *About the relatively uniform completion of a principal ideal* (`arXiv:2507.01507`).
-/

namespace Papers.arxiv_2507_01507

open PaperLib
open scoped Topology Papers.arxiv_2507_01507

public section

/-! ### Section 1: Archimedean and Relatively Uniform Completeness of `C([0, 1], ℝ)` -/

/-- `C(UnitInterval, ℝ)` is an Archimedean lattice-ordered group under pointwise order. -/
scoped instance instIsArchimedeanLatticeGroupContinuousMapUnit :
    IsArchimedeanLatticeGroup C(UnitInterval, ℝ) where
  eq_zero_of_forall_nsmul_le a b ha hb h := by
    ext t
    exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (ha t) (hb t) (fun n ↦ h n t)

/-- `C(UnitInterval, ℝ)` is relatively uniformly complete: every `w`-uniformly Cauchy sequence
(`0 ≤ w`) converges `w`-uniformly to a continuous function on `[0, 1]`. -/
theorem isRelUniformlyComplete_continuousMapUnit :
    VectorLattice.IsRelUniformlyComplete C(UnitInterval, ℝ) := by
  intro f w ⟨hw0, hC⟩
  obtain ⟨tmax, _, htmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨unitZero, Set.mem_univ _⟩ w.continuous.continuousOn
  set B : ℝ := max (w tmax) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw_le_B : ∀ t : UnitInterval, w t ≤ B := fun t ↦
    (htmax (Set.mem_univ t)).trans (le_max_left _ _)
  have hCauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (2 * B) := by positivity
    obtain ⟨N, hN⟩ := hC (ε / (2 * B)) hδ
    refine ⟨N, fun m hm n hn ↦ (ContinuousMap.dist_lt_iff hε).mpr fun t ↦ ?_⟩
    have hpt : |f m t - f n t| ≤ (ε / (2 * B)) * w t := by
      simpa [ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply] using
        hN m hm n hn t
    rw [Real.dist_eq]
    calc |f m t - f n t| ≤ (ε / (2 * B)) * w t := hpt
      _ ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_left (hw_le_B t) hδ.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨g, hw0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hC ε hε
  refine ⟨N, fun n hn t ↦ ?_⟩
  have hg_t : Filter.Tendsto (fun m ↦ f m t) Filter.atTop (𝓝 (g t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hg
  have hev : ∀ᶠ m in Filter.atTop, f m t ∈ Set.Icc (f n t - ε * w t) (f n t + ε * w t) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    have hpt : |f n t - f m t| ≤ ε * w t := by
      simpa [ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply] using
        hN n hn m hm t
    rw [abs_sub_comm, abs_le] at hpt
    exact ⟨by linarith [hpt.1], by linarith [hpt.2]⟩
  have hmem := isClosed_Icc.mem_of_tendsto hg_t hev
  change |f n t - g t| ≤ ε * w t
  rw [abs_le]
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-! ### Section 2: Embedding `C([0, 1], ℝ)` into `DedekindCompletion PiecewiseLinearUnit` -/

section DedekindEmbedding

private lemma zero_le_one_piecewiseLinearUnit : (0 : PiecewiseLinearUnit) ≤ 1 :=
  fun _ ↦ zero_le_one

private lemma zero_le_one_contUnit : (0 : C(UnitInterval, ℝ)) ≤ 1 :=
  fun _ ↦ zero_le_one

private lemma eq_zero_of_forall_pos_smul_le_cont {a u : C(UnitInterval, ℝ)}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (h : ∀ ε : ℝ, 0 < ε → a ≤ ε • u) : a = 0 := by
  refine IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul hu fun ε hε ↦ ?_
  rw [sub_zero, abs_of_nonneg ha]
  exact h ε hε

private def lowerCutCont (f : C(UnitInterval, ℝ)) : Set PiecewiseLinearUnit :=
  {p : PiecewiseLinearUnit | p.1 ≤ f}

private def upperCutCont (f : C(UnitInterval, ℝ)) : Set PiecewiseLinearUnit :=
  {q : PiecewiseLinearUnit | f ≤ q.1}

private lemma lowerCutCont_nonempty (f : C(UnitInterval, ℝ)) : (lowerCutCont f).Nonempty := by
  obtain ⟨p, hp, hle⟩ := majorizes_piecewiseLinearSubmodule (-f)
  refine ⟨⟨-p, piecewiseLinearSubmodule.neg_mem hp⟩, fun t ↦ ?_⟩
  have ht : -f t ≤ p t := hle t
  change -p t ≤ f t
  linarith

private lemma upperCutCont_nonempty (f : C(UnitInterval, ℝ)) : (upperCutCont f).Nonempty := by
  obtain ⟨q, hq, hle⟩ := majorizes_piecewiseLinearSubmodule f
  exact ⟨⟨q, hq⟩, hle⟩

private lemma upperBounds_lowerCutCont (f : C(UnitInterval, ℝ)) :
    upperBounds (lowerCutCont f) = upperCutCont f := by
  ext q
  refine ⟨fun hq ↦ ?_, fun hq p hp t ↦ (hp t).trans (hq t)⟩
  have hpos_zero : (f - q.1)⁺ = 0 := by
    refine eq_zero_of_forall_pos_smul_le_cont
      (posPart_nonneg (f - q.1)) zero_le_one_contUnit fun ε hε ↦ ?_
    obtain ⟨p, hp⟩ := exists_piecewiseLinear_uniform_approx f (half_pos hε)
    have hp_lo : p - (ε / 2) • (1 : PiecewiseLinearUnit) ∈ lowerCutCont f := by
      intro t
      have hpt := abs_le.mp (hp t)
      change p.1 t - (ε / 2) * 1 ≤ f t
      linarith [hpt.2]
    have hpq : p - (ε / 2) • (1 : PiecewiseLinearUnit) ≤ q := hq hp_lo
    intro t
    have hpt := abs_le.mp (hp t)
    have hqpt : p.1 t - (ε / 2) * 1 ≤ q.1 t := hpq t
    change max (f t - q.1 t) 0 ≤ ε * 1
    exact max_le (by linarith [hpt.1]) (by linarith)
  intro t
  have ht : max (f t - q.1 t) 0 = 0 := congrArg (fun h : C(UnitInterval, ℝ) ↦ h t) hpos_zero
  have hle0 : f t - q.1 t ≤ 0 := (le_max_left (f t - q.1 t) 0).trans_eq ht
  exact sub_nonpos.mp hle0

private lemma lowerBounds_upperCutCont (f : C(UnitInterval, ℝ)) :
    lowerBounds (upperCutCont f) = lowerCutCont f := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp q hq t ↦ (hp t).trans (hq t)⟩
  have hpos_zero : (p.1 - f)⁺ = 0 := by
    refine eq_zero_of_forall_pos_smul_le_cont
      (posPart_nonneg (p.1 - f)) zero_le_one_contUnit fun ε hε ↦ ?_
    obtain ⟨q, hq⟩ := exists_piecewiseLinear_uniform_approx f (half_pos hε)
    have hq_hi : q + (ε / 2) • (1 : PiecewiseLinearUnit) ∈ upperCutCont f := by
      intro t
      have hqt := abs_le.mp (hq t)
      change f t ≤ q.1 t + (ε / 2) * 1
      linarith [hqt.1]
    have hpq : p ≤ q + (ε / 2) • (1 : PiecewiseLinearUnit) := hp hq_hi
    intro t
    have hqt := abs_le.mp (hq t)
    have hpqt : p.1 t ≤ q.1 t + (ε / 2) * 1 := hpq t
    change max (p.1 t - f t) 0 ≤ ε * 1
    exact max_le (by linarith [hqt.2]) (by linarith)
  intro t
  have ht : max (p.1 t - f t) 0 = 0 := congrArg (fun h : C(UnitInterval, ℝ) ↦ h t) hpos_zero
  have hle0 : p.1 t - f t ≤ 0 := (le_max_left (p.1 t - f t) 0).trans_eq ht
  exact sub_nonpos.mp hle0

private noncomputable def cutOfContinuousMapUnit (f : C(UnitInterval, ℝ)) :
    VectorLattice.DedekindCompletion PiecewiseLinearUnit where
  cut :=
    { extent := lowerCutCont f
      intent := upperCutCont f
      upperPolar_extent := upperBounds_lowerCutCont f
      lowerPolar_intent := lowerBounds_upperCutCont f }
  left_nonempty := lowerCutCont_nonempty f
  right_nonempty := upperCutCont_nonempty f

private lemma of_le_cutOfContinuousMapUnit_iff {p : PiecewiseLinearUnit}
    {f : C(UnitInterval, ℝ)} :
    VectorLattice.DedekindCompletion.of p ≤ cutOfContinuousMapUnit f ↔ p.1 ≤ f :=
  DedekindCut.principal_le_iff

private lemma cutOfContinuousMapUnit_le_of_iff {f : C(UnitInterval, ℝ)}
    {q : PiecewiseLinearUnit} :
    cutOfContinuousMapUnit f ≤ VectorLattice.DedekindCompletion.of q ↔ f ≤ q.1 :=
  DedekindCut.le_principal_iff

private lemma exists_sandwich_cutOfContinuousMapUnit (f : C(UnitInterval, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : PiecewiseLinearUnit,
      VectorLattice.DedekindCompletion.of (p - ε • (1 : PiecewiseLinearUnit)) ≤
        cutOfContinuousMapUnit f ∧
      cutOfContinuousMapUnit f ≤
        VectorLattice.DedekindCompletion.of (p + ε • (1 : PiecewiseLinearUnit)) := by
  obtain ⟨p, hp⟩ := exists_piecewiseLinear_uniform_approx f hε
  refine ⟨p, of_le_cutOfContinuousMapUnit_iff.mpr fun t ↦ ?_,
    cutOfContinuousMapUnit_le_of_iff.mpr fun t ↦ ?_⟩
  · have hpt := abs_le.mp (hp t)
    change p.1 t - ε * 1 ≤ f t
    linarith [hpt.2]
  · have hpt := abs_le.mp (hp t)
    change f t ≤ p.1 t + ε * 1
    linarith [hpt.1]

private lemma abs_sub_le_of_sandwich {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] [Module ℝ L] {X A B u : L} {c : ℝ}
    (hXA : X ≤ A) (hAU : A ≤ X + c • u) (hXB : X ≤ B) (hBU : B ≤ X + c • u) :
    |A - B| ≤ c • u := by
  have h1 : A - B ≤ c • u := by
    calc A - B ≤ (X + c • u) - X := sub_le_sub hAU hXB
      _ = c • u := add_sub_cancel_left X _
  have h2 : -(A - B) ≤ c • u := by
    rw [neg_sub]
    calc B - A ≤ (X + c • u) - X := sub_le_sub hBU hXA
      _ = c • u := add_sub_cancel_left X _
  exact sup_le h1 h2

end DedekindEmbedding

/-- Canonical Riesz homomorphism embedding `C(UnitInterval, ℝ)` into
`VectorLattice.DedekindCompletion PiecewiseLinearUnit` via Dedekind cuts. -/
noncomputable def continuousMapUnitToDedekindCompletion :
    RieszHom ℝ C(UnitInterval, ℝ) (VectorLattice.DedekindCompletion PiecewiseLinearUnit) where
  toFun := cutOfContinuousMapUnit
  map_add' f g := by
    refine IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul
      (VectorLattice.DedekindCompletion.of_le_iff.mpr zero_le_one_piecewiseLinearUnit)
      fun ε hε ↦ ?_
    have hδ : 0 < ε / 4 := by positivity
    obtain ⟨p, hp_lo, hp_hi⟩ := exists_sandwich_cutOfContinuousMapUnit f hδ
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_sandwich_cutOfContinuousMapUnit g hδ
    let X : VectorLattice.DedekindCompletion PiecewiseLinearUnit :=
      VectorLattice.DedekindCompletion.of ((p + q) - (ε / 2) • (1 : PiecewiseLinearUnit))
    have hadd_lo : X ≤ cutOfContinuousMapUnit f + cutOfContinuousMapUnit g := by
      have h : (p + q) - (ε / 2) • (1 : PiecewiseLinearUnit) =
          (p - (ε / 4) • 1) + (q - (ε / 4) • 1) := by
        ext t
        simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_add,
          PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one, ContinuousMap.sub_apply,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
        ring
      change VectorLattice.DedekindCompletion.of ((p + q) - (ε / 2) • (1 : PiecewiseLinearUnit)) ≤ _
      rw [h, map_add]
      exact add_le_add hp_lo hq_lo
    have hadd_hi : cutOfContinuousMapUnit f + cutOfContinuousMapUnit g ≤
        X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) := by
      have h : (p + (ε / 4) • (1 : PiecewiseLinearUnit)) + (q + (ε / 4) • 1) =
          ((p + q) - (ε / 2) • 1) + ε • 1 := by
        ext t
        simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_add,
          PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one, ContinuousMap.sub_apply,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
        ring
      calc cutOfContinuousMapUnit f + cutOfContinuousMapUnit g
          ≤ VectorLattice.DedekindCompletion.of (p + (ε / 4) • 1) +
              VectorLattice.DedekindCompletion.of (q + (ε / 4) • 1) := add_le_add hp_hi hq_hi
        _ = VectorLattice.DedekindCompletion.of
              ((p + (ε / 4) • 1) + (q + (ε / 4) • 1)) := (map_add _ _ _).symm
        _ = X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) := by
            rw [h, map_add, map_smul]
    have hfg_lo : X ≤ cutOfContinuousMapUnit (f + g) := by
      refine of_le_cutOfContinuousMapUnit_iff.mpr fun t ↦ ?_
      have hp' := of_le_cutOfContinuousMapUnit_iff.mp hp_lo t
      have hq' := of_le_cutOfContinuousMapUnit_iff.mp hq_lo t
      change (p.1 t + q.1 t) - (ε / 2) * 1 ≤ f t + g t
      change p.1 t - (ε / 4) * 1 ≤ f t at hp'
      change q.1 t - (ε / 4) * 1 ≤ g t at hq'
      linarith
    have hfg_hi : cutOfContinuousMapUnit (f + g) ≤
        X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) := by
      have h : ((p + q) - (ε / 2) • (1 : PiecewiseLinearUnit)) + ε • 1 =
          (p + q) + (ε / 2) • 1 := by
        ext t
        simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_add,
          PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one, ContinuousMap.sub_apply,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
        ring
      rw [show X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) =
        VectorLattice.DedekindCompletion.of ((p + q) + (ε / 2) • 1) by
          rw [← h, map_add, map_smul]]
      refine cutOfContinuousMapUnit_le_of_iff.mpr fun t ↦ ?_
      have hp' := cutOfContinuousMapUnit_le_of_iff.mp hp_hi t
      have hq' := cutOfContinuousMapUnit_le_of_iff.mp hq_hi t
      change f t + g t ≤ (p.1 t + q.1 t) + (ε / 2) * 1
      change f t ≤ p.1 t + (ε / 4) * 1 at hp'
      change g t ≤ q.1 t + (ε / 4) * 1 at hq'
      linarith
    exact abs_sub_le_of_sandwich hfg_lo hfg_hi hadd_lo hadd_hi
  map_smul' r f := by
    dsimp only [RingHom.id_apply]
    rcases eq_or_ne r 0 with rfl | hr
    · rw [zero_smul, zero_smul]
      apply VectorLattice.DedekindCompletion.ext
      apply DedekindCut.ext
      ext p
      change p.1 ≤ (0 : C(UnitInterval, ℝ)) ↔ p ≤ 0
      rfl
    · refine IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul
        (VectorLattice.DedekindCompletion.of_le_iff.mpr zero_le_one_piecewiseLinearUnit)
        fun ε hε ↦ ?_
      have hr_pos : 0 < |r| := abs_pos.mpr hr
      let δ : ℝ := ε / (2 * |r|)
      have hδ : 0 < δ := by positivity
      obtain ⟨p, hp_lo, hp_hi⟩ := exists_sandwich_cutOfContinuousMapUnit f hδ
      let X : VectorLattice.DedekindCompletion PiecewiseLinearUnit :=
        VectorLattice.DedekindCompletion.of (r • p - (ε / 2) • (1 : PiecewiseLinearUnit))
      have hX_hi : X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) =
          VectorLattice.DedekindCompletion.of (r • p + (ε / 2) • (1 : PiecewiseLinearUnit)) := by
        have h : (r • p - (ε / 2) • (1 : PiecewiseLinearUnit)) + ε • 1 =
            r • p + (ε / 2) • 1 := by
          ext t
          simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_add,
            PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one, ContinuousMap.sub_apply,
            ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
          ring
        rw [← h, map_add, map_smul]
      have hsmul_bounds :
          X ≤ r • cutOfContinuousMapUnit f ∧
            r • cutOfContinuousMapUnit f ≤
              X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) := by
        rcases lt_trichotomy r 0 with hr_neg | rfl | hr_gt
        · have hnr_pos : 0 < -r := neg_pos.mpr hr_neg
          have h1 : r • (p + δ • (1 : PiecewiseLinearUnit)) = r • p - (ε / 2) • 1 := by
            ext t
            simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_add,
              PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one, ContinuousMap.sub_apply,
              ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
              smul_eq_mul, δ, abs_of_neg hr_neg]
            field_simp
            ring
          have h2 : r • (p - δ • (1 : PiecewiseLinearUnit)) = r • p + (ε / 2) • 1 := by
            ext t
            simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_add,
              PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one, ContinuousMap.sub_apply,
              ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
              smul_eq_mul, δ, abs_of_neg hr_neg]
            field_simp
            ring
          refine ⟨?_, ?_⟩
          · have hneg_le : (-r) • cutOfContinuousMapUnit f ≤
                (-r) • VectorLattice.DedekindCompletion.of (p + δ • 1) :=
              smul_le_smul_of_nonneg_left hp_hi hnr_pos.le
            rw [neg_smul, neg_smul, neg_le_neg_iff, ← map_smul, h1] at hneg_le
            exact hneg_le
          · rw [hX_hi]
            have hneg_le : (-r) • VectorLattice.DedekindCompletion.of (p - δ • 1) ≤
                (-r) • cutOfContinuousMapUnit f :=
              smul_le_smul_of_nonneg_left hp_lo hnr_pos.le
            rw [neg_smul, neg_smul, neg_le_neg_iff, ← map_smul, h2] at hneg_le
            exact hneg_le
        · exact absurd rfl hr
        · have h1 : r • (p - δ • (1 : PiecewiseLinearUnit)) = r • p - (ε / 2) • 1 := by
            ext t
            simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_smul,
              PiecewiseLinearUnit.val_one, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
              ContinuousMap.one_apply, smul_eq_mul, δ, abs_of_pos hr_gt]
            field_simp
          have h2 : r • (p + δ • (1 : PiecewiseLinearUnit)) = r • p + (ε / 2) • 1 := by
            ext t
            simp only [PiecewiseLinearUnit.val_add, PiecewiseLinearUnit.val_smul,
              PiecewiseLinearUnit.val_one, ContinuousMap.add_apply, ContinuousMap.smul_apply,
              ContinuousMap.one_apply, smul_eq_mul, δ, abs_of_pos hr_gt]
            field_simp
          refine ⟨?_, ?_⟩
          · calc X = r • VectorLattice.DedekindCompletion.of (p - δ • 1) := by
                  rw [← map_smul, h1]
              _ ≤ r • cutOfContinuousMapUnit f :=
                  smul_le_smul_of_nonneg_left hp_lo hr_gt.le
          · rw [hX_hi]
            calc r • cutOfContinuousMapUnit f
                ≤ r • VectorLattice.DedekindCompletion.of (p + δ • 1) :=
                    smul_le_smul_of_nonneg_left hp_hi hr_gt.le
              _ = VectorLattice.DedekindCompletion.of (r • p + (ε / 2) • 1) := by
                    rw [← map_smul, h2]
      have hrf_lo : X ≤ cutOfContinuousMapUnit (r • f) := by
        refine of_le_cutOfContinuousMapUnit_iff.mpr fun t ↦ ?_
        have hp_lo' := of_le_cutOfContinuousMapUnit_iff.mp hp_lo t
        have hp_hi' := cutOfContinuousMapUnit_le_of_iff.mp hp_hi t
        change r * p.1 t - (ε / 2) * 1 ≤ r * f t
        change p.1 t - δ * 1 ≤ f t at hp_lo'
        change f t ≤ p.1 t + δ * 1 at hp_hi'
        have habs : |p.1 t - f t| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmul : |r * p.1 t - r * f t| ≤ ε / 2 := by
          rw [← mul_sub, abs_mul]
          calc |r| * |p.1 t - f t| ≤ |r| * δ := mul_le_mul_of_nonneg_left habs hr_pos.le
            _ = ε / 2 := by dsimp [δ]; field_simp
        linarith [(abs_le.mp hmul).2]
      have hrf_hi : cutOfContinuousMapUnit (r • f) ≤
          X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) := by
        rw [hX_hi]
        refine cutOfContinuousMapUnit_le_of_iff.mpr fun t ↦ ?_
        have hp_lo' := of_le_cutOfContinuousMapUnit_iff.mp hp_lo t
        have hp_hi' := cutOfContinuousMapUnit_le_of_iff.mp hp_hi t
        change r * f t ≤ r * p.1 t + (ε / 2) * 1
        change p.1 t - δ * 1 ≤ f t at hp_lo'
        change f t ≤ p.1 t + δ * 1 at hp_hi'
        have habs : |p.1 t - f t| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmul : |r * p.1 t - r * f t| ≤ ε / 2 := by
          rw [← mul_sub, abs_mul]
          calc |r| * |p.1 t - f t| ≤ |r| * δ := mul_le_mul_of_nonneg_left habs hr_pos.le
            _ = ε / 2 := by dsimp [δ]; field_simp
        linarith [(abs_le.mp hmul).1]
      exact abs_sub_le_of_sandwich hrf_lo hrf_hi hsmul_bounds.1 hsmul_bounds.2
  map_sup' f g := by
    refine IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul
      (VectorLattice.DedekindCompletion.of_le_iff.mpr zero_le_one_piecewiseLinearUnit)
      fun ε hε ↦ ?_
    have hδ : 0 < ε / 4 := by positivity
    obtain ⟨p, hp_lo, hp_hi⟩ := exists_sandwich_cutOfContinuousMapUnit f hδ
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_sandwich_cutOfContinuousMapUnit g hδ
    let X : VectorLattice.DedekindCompletion PiecewiseLinearUnit :=
      VectorLattice.DedekindCompletion.of ((p ⊔ q) - (ε / 2) • (1 : PiecewiseLinearUnit))
    have hsup_lo : X ≤ cutOfContinuousMapUnit f ⊔ cutOfContinuousMapUnit g := by
      have h : (p ⊔ q) - (ε / 2) • (1 : PiecewiseLinearUnit) =
          (p - (ε / 2) • 1) ⊔ (q - (ε / 2) • 1) := by
        ext t
        simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_sup,
          PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one, ContinuousMap.sub_apply,
          ContinuousMap.sup_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
        exact (max_sub_sub_right _ _ _).symm
      have hp_lo2 : VectorLattice.DedekindCompletion.of (p - (ε / 2) • 1) ≤
          cutOfContinuousMapUnit f := by
        refine (VectorLattice.DedekindCompletion.of_le_iff.mpr ?_).trans hp_lo
        intro t; change p.1 t - (ε / 2) * 1 ≤ p.1 t - (ε / 4) * 1; linarith
      have hq_lo2 : VectorLattice.DedekindCompletion.of (q - (ε / 2) • 1) ≤
          cutOfContinuousMapUnit g := by
        refine (VectorLattice.DedekindCompletion.of_le_iff.mpr ?_).trans hq_lo
        intro t; change q.1 t - (ε / 2) * 1 ≤ q.1 t - (ε / 4) * 1; linarith
      change VectorLattice.DedekindCompletion.of
        ((p ⊔ q) - (ε / 2) • (1 : PiecewiseLinearUnit)) ≤ _
      rw [h, VectorLattice.DedekindCompletion.of_sup]
      exact sup_le_sup hp_lo2 hq_lo2
    have hsup_hi : cutOfContinuousMapUnit f ⊔ cutOfContinuousMapUnit g ≤
        X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) := by
      have h1 : ((p ⊔ q) - (ε / 2) • (1 : PiecewiseLinearUnit)) + ε • 1 =
          (p ⊔ q) + (ε / 2) • 1 := by
        ext t
        simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_add,
          PiecewiseLinearUnit.val_sup, PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one,
          ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.sup_apply,
          ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
        ring
      have h2 : (p ⊔ q) + (ε / 2) • (1 : PiecewiseLinearUnit) =
          (p + (ε / 2) • 1) ⊔ (q + (ε / 2) • 1) := by
        ext t
        simp only [PiecewiseLinearUnit.val_add, PiecewiseLinearUnit.val_sup,
          PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one, ContinuousMap.add_apply,
          ContinuousMap.sup_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
        exact (max_add_add_right _ _ _).symm
      have hp_hi2 : cutOfContinuousMapUnit f ≤
          VectorLattice.DedekindCompletion.of (p + (ε / 2) • 1) := by
        refine hp_hi.trans (VectorLattice.DedekindCompletion.of_le_iff.mpr fun t ↦ ?_)
        change p.1 t + (ε / 4) * 1 ≤ p.1 t + (ε / 2) * 1; linarith
      have hq_hi2 : cutOfContinuousMapUnit g ≤
          VectorLattice.DedekindCompletion.of (q + (ε / 2) • 1) := by
        refine hq_hi.trans (VectorLattice.DedekindCompletion.of_le_iff.mpr fun t ↦ ?_)
        change q.1 t + (ε / 4) * 1 ≤ q.1 t + (ε / 2) * 1; linarith
      rw [show X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) =
        VectorLattice.DedekindCompletion.of ((p + (ε / 2) • 1) ⊔ (q + (ε / 2) • 1)) by
          rw [← h2, ← h1, map_add, map_smul],
        VectorLattice.DedekindCompletion.of_sup]
      exact sup_le_sup hp_hi2 hq_hi2
    have hfg_lo : X ≤ cutOfContinuousMapUnit (f ⊔ g) := by
      refine of_le_cutOfContinuousMapUnit_iff.mpr fun t ↦ ?_
      have hp' := of_le_cutOfContinuousMapUnit_iff.mp hp_lo t
      have hq' := of_le_cutOfContinuousMapUnit_iff.mp hq_lo t
      change max (p.1 t) (q.1 t) - (ε / 2) * 1 ≤ max (f t) (g t)
      change p.1 t - (ε / 4) * 1 ≤ f t at hp'
      change q.1 t - (ε / 4) * 1 ≤ g t at hq'
      exact sub_le_iff_le_add.mpr (max_le
        (by linarith [le_max_left (f t) (g t)])
        (by linarith [le_max_right (f t) (g t)]))
    have hfg_hi : cutOfContinuousMapUnit (f ⊔ g) ≤
        X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) := by
      have h : ((p ⊔ q) - (ε / 2) • (1 : PiecewiseLinearUnit)) + ε • 1 =
          (p ⊔ q) + (ε / 2) • 1 := by
        ext t
        simp only [PiecewiseLinearUnit.val_sub, PiecewiseLinearUnit.val_add,
          PiecewiseLinearUnit.val_sup, PiecewiseLinearUnit.val_smul, PiecewiseLinearUnit.val_one,
          ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.sup_apply,
          ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
        ring
      rw [show X + ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) =
        VectorLattice.DedekindCompletion.of ((p ⊔ q) + (ε / 2) • 1) by
          rw [← h, map_add, map_smul]]
      refine cutOfContinuousMapUnit_le_of_iff.mpr fun t ↦ ?_
      have hp' := cutOfContinuousMapUnit_le_of_iff.mp hp_hi t
      have hq' := cutOfContinuousMapUnit_le_of_iff.mp hq_hi t
      change max (f t) (g t) ≤ max (p.1 t) (q.1 t) + (ε / 2) * 1
      change f t ≤ p.1 t + (ε / 4) * 1 at hp'
      change g t ≤ q.1 t + (ε / 4) * 1 at hq'
      exact max_le
        (by linarith [le_max_left (p.1 t) (q.1 t)])
        (by linarith [le_max_right (p.1 t) (q.1 t)])
    exact abs_sub_le_of_sandwich hfg_lo hfg_hi hsup_lo hsup_hi

/-- `continuousMapUnitToDedekindCompletion` extends `DedekindCompletion.of` on
`PiecewiseLinearUnit`. -/
theorem continuousMapUnitToDedekindCompletion_subtypeRieszHom (p : PiecewiseLinearUnit) :
    continuousMapUnitToDedekindCompletion (subtypeRieszHom p) =
      VectorLattice.DedekindCompletion.of p := by
  apply VectorLattice.DedekindCompletion.ext
  apply DedekindCut.ext
  rfl

/-- `continuousMapUnitToDedekindCompletion` sends `idContUnit` to `DedekindCompletion.of idUnit`. -/
theorem continuousMapUnitToDedekindCompletion_idContUnit :
    continuousMapUnitToDedekindCompletion idContUnit =
      VectorLattice.DedekindCompletion.of idUnit :=
  continuousMapUnitToDedekindCompletion_subtypeRieszHom idUnit

/-- `continuousMapUnitToDedekindCompletion` preserves and reflects the pointwise order. -/
theorem continuousMapUnitToDedekindCompletion_le_iff {f g : C(UnitInterval, ℝ)} :
    continuousMapUnitToDedekindCompletion f ≤ continuousMapUnitToDedekindCompletion g ↔ f ≤ g := by
  refine ⟨fun hle ↦ ?_,
    fun hle ↦ continuousMapUnitToDedekindCompletion.toPositiveLinearMap.monotone hle⟩
  have hpos_zero : (f - g)⁺ = 0 := by
    refine eq_zero_of_forall_pos_smul_le_cont
      (posPart_nonneg (f - g)) zero_le_one_contUnit fun ε hε ↦ ?_
    obtain ⟨p, hp_lo, hp_hi⟩ := exists_sandwich_cutOfContinuousMapUnit f (half_pos hε)
    have hpg : (p - (ε / 2) • (1 : PiecewiseLinearUnit)).1 ≤ g :=
      of_le_cutOfContinuousMapUnit_iff.mp (hp_lo.trans hle)
    have hfp : f ≤ (p + (ε / 2) • (1 : PiecewiseLinearUnit)).1 :=
      cutOfContinuousMapUnit_le_of_iff.mp hp_hi
    intro t
    have hpg_t : p.1 t - (ε / 2) * 1 ≤ g t := hpg t
    have hfp_t : f t ≤ p.1 t + (ε / 2) * 1 := hfp t
    change max (f t - g t) 0 ≤ ε * 1
    exact max_le (by linarith) (by linarith)
  intro t
  have ht : max (f t - g t) 0 = 0 := congrArg (fun h : C(UnitInterval, ℝ) ↦ h t) hpos_zero
  have hle0 : f t - g t ≤ 0 := (le_max_left (f t - g t) 0).trans_eq ht
  exact sub_nonpos.mp hle0

/-- `continuousMapUnitToDedekindCompletion` is injective. -/
theorem continuousMapUnitToDedekindCompletion_injective :
    Function.Injective continuousMapUnitToDedekindCompletion := fun _ _ h ↦
  le_antisymm (continuousMapUnitToDedekindCompletion_le_iff.mp h.le)
    (continuousMapUnitToDedekindCompletion_le_iff.mp h.ge)

/-! ### Section 3: Identification `E^{ru} ≃ C([0, 1], ℝ)` -/

section UniformCompletionEquiv

private theorem isRelUniformlyComplete_of_rieszEquiv {E F : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    (e : RieszEquiv ℝ E F) (hE : VectorLattice.IsRelUniformlyComplete E) :
    VectorLattice.IsRelUniformlyComplete F := by
  intro y w ⟨hw0, hC⟩
  have hCw : VectorLattice.IsUniformlyCauchyWithin
      (fun n ↦ e.symm (y n)) (e.symm w) := by
    refine ⟨by simpa using OrderHomClass.mono e.symm hw0, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle := OrderHomClass.mono e.symm (hN m hm n hn)
    simpa only [map_sub, RieszEquiv.map_abs, map_smul] using hle
  obtain ⟨a, _, ha⟩ := hE _ _ hCw
  refine ⟨e a, hw0, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := OrderHomClass.mono e (hN n hn)
  simpa only [map_sub, RieszEquiv.map_abs, map_smul, RieszEquiv.apply_symm_apply] using hle

private lemma range_ofRieszHom_le_range_continuousMapUnitToDedekindCompletion :
    VectorLattice.RieszSubspace.range
        (VectorLattice.DedekindCompletion.ofRieszHom (E := PiecewiseLinearUnit)) ≤
      VectorLattice.RieszSubspace.range continuousMapUnitToDedekindCompletion := by
  rintro _ ⟨p, rfl⟩
  rw [VectorLattice.DedekindCompletion.ofRieszHom_apply]
  exact ⟨subtypeRieszHom p, continuousMapUnitToDedekindCompletion_subtypeRieszHom p⟩

private lemma dense_in_range_continuousMapUnitToDedekindCompletion
    (A : VectorLattice.DedekindCompletion PiecewiseLinearUnit)
    (hA : A ∈ VectorLattice.RieszSubspace.range continuousMapUnitToDedekindCompletion) :
    ∃ x : ℕ → VectorLattice.DedekindCompletion PiecewiseLinearUnit,
      (∀ n, x n ∈ VectorLattice.RieszSubspace.range
        (VectorLattice.DedekindCompletion.ofRieszHom (E := PiecewiseLinearUnit))) ∧
      VectorLattice.IsRelUniformlyConvergent x A := by
  obtain ⟨f, rfl⟩ := hA
  have happrox : ∀ n : ℕ, ∃ p : PiecewiseLinearUnit,
      VectorLattice.DedekindCompletion.of
          (p - ((n + 1 : ℝ)⁻¹) • (1 : PiecewiseLinearUnit)) ≤
        continuousMapUnitToDedekindCompletion f ∧
      continuousMapUnitToDedekindCompletion f ≤
        VectorLattice.DedekindCompletion.of
          (p + ((n + 1 : ℝ)⁻¹) • (1 : PiecewiseLinearUnit)) := fun n ↦
    exists_sandwich_cutOfContinuousMapUnit f (inv_pos.mpr (by positivity))
  choose p hp_lo hp_hi using happrox
  let a : ℕ → PiecewiseLinearUnit := fun n ↦ p n - ((n + 1 : ℝ)⁻¹) • (1 : PiecewiseLinearUnit)
  refine ⟨fun n ↦ VectorLattice.DedekindCompletion.of (a n),
    fun n ↦ ⟨a n, VectorLattice.DedekindCompletion.ofRieszHom_apply (a n)⟩,
    VectorLattice.isRelUniformlyConvergent_iff.mpr
      ⟨VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit),
        VectorLattice.DedekindCompletion.of_le_iff.mpr zero_le_one_piecewiseLinearUnit,
        fun ε hε ↦ ?_⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have ha_le : VectorLattice.DedekindCompletion.of (a n) ≤
      continuousMapUnitToDedekindCompletion f := hp_lo n
  have hhi_le : continuousMapUnitToDedekindCompletion f ≤
      VectorLattice.DedekindCompletion.of (a n) +
        ε • VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) := by
    have hdiff : p n + ((n + 1 : ℝ)⁻¹) • (1 : PiecewiseLinearUnit) ≤ a n + ε • 1 := by
      intro t
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle_n : 2 / ε ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
      have hinv : 2 * ((n + 1 : ℝ)⁻¹) ≤ ε := by
        rw [div_le_iff₀ hε, mul_comm] at hle_n
        have hmul : 2 * ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) ≤ ε * ((n : ℝ) + 1) := by
          have hcancel : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ hpos_n.ne'
          calc 2 * ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)
              = 2 * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)) := by ring
            _ = 2 := by rw [hcancel, mul_one]
            _ ≤ ε * ((n : ℝ) + 1) := hle_n
        exact le_of_mul_le_mul_right hmul hpos_n
      change (p n).1 t + (n + 1 : ℝ)⁻¹ * 1 ≤ ((p n).1 t - (n + 1 : ℝ)⁻¹ * 1) + ε * 1
      linarith
    calc continuousMapUnitToDedekindCompletion f
        ≤ VectorLattice.DedekindCompletion.of (p n + ((n + 1 : ℝ)⁻¹) • 1) := hp_hi n
      _ ≤ VectorLattice.DedekindCompletion.of (a n + ε • 1) :=
          VectorLattice.DedekindCompletion.of_le_iff.mpr hdiff
      _ = VectorLattice.DedekindCompletion.of (a n) +
            ε • VectorLattice.DedekindCompletion.of 1 := by
          rw [map_add, map_smul]
  rw [abs_of_nonpos (sub_nonpos.mpr ha_le), neg_sub]
  exact sub_le_iff_le_add'.mpr hhi_le

private noncomputable def uniformCompletionToRangeEquiv :
    RieszEquiv ℝ (VectorLattice.uniformCompletion PiecewiseLinearUnit)
      (VectorLattice.RieszSubspace.range continuousMapUnitToDedekindCompletion) :=
  have hF : VectorLattice.IsRelUniformlyComplete
      (VectorLattice.RieszSubspace.range continuousMapUnitToDedekindCompletion) :=
    isRelUniformlyComplete_of_rieszEquiv
      (VectorLattice.RieszSubspace.rangeEquiv
        continuousMapUnitToDedekindCompletion continuousMapUnitToDedekindCompletion_injective)
      isRelUniformlyComplete_continuousMapUnit
  have hle : VectorLattice.uniformCompletion PiecewiseLinearUnit ≤
      VectorLattice.RieszSubspace.range continuousMapUnitToDedekindCompletion :=
    VectorLattice.uniformCompletion_le_of_isRelUniformlyComplete
      range_ofRieszHom_le_range_continuousMapUnitToDedekindCompletion hF
  have heq : VectorLattice.uniformCompletion PiecewiseLinearUnit =
      VectorLattice.RieszSubspace.range continuousMapUnitToDedekindCompletion :=
    VectorLattice.uniformCompletion_eq_of_isRelUniformlyComplete_of_dense
      range_ofRieszHom_le_range_continuousMapUnitToDedekindCompletion hF
      dense_in_range_continuousMapUnitToDedekindCompletion
  RieszEquiv.ofBijective (VectorLattice.RieszSubspace.inclusion hle)
    ⟨VectorLattice.RieszSubspace.inclusion_injective hle,
     fun y ↦ ⟨⟨y.1, Set.mem_of_mem_of_subset y.2 heq.ge⟩, Subtype.ext rfl⟩⟩

private lemma coe_uniformCompletionToRangeEquiv_apply
    (x : VectorLattice.uniformCompletion PiecewiseLinearUnit) :
    ((uniformCompletionToRangeEquiv x :
        VectorLattice.RieszSubspace.range continuousMapUnitToDedekindCompletion) :
      VectorLattice.DedekindCompletion PiecewiseLinearUnit) =
      (x : VectorLattice.DedekindCompletion PiecewiseLinearUnit) := rfl

end UniformCompletionEquiv

/-- Canonical Riesz isomorphism `uniformCompletion PiecewiseLinearUnit ≃ C(UnitInterval, ℝ)`
identifying the relatively uniform completion of `PL[0, 1]` with `C([0, 1], ℝ)`. -/
noncomputable def uniformCompletionPiecewiseLinearEquiv :
    RieszEquiv ℝ (VectorLattice.uniformCompletion PiecewiseLinearUnit) C(UnitInterval, ℝ) :=
  uniformCompletionToRangeEquiv.trans
    (VectorLattice.RieszSubspace.rangeEquiv
      continuousMapUnitToDedekindCompletion continuousMapUnitToDedekindCompletion_injective).symm

/-- `uniformCompletionPiecewiseLinearEquiv` sends `uniformCompletionHom p` to
`subtypeRieszHom p`. -/
theorem uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom (p : PiecewiseLinearUnit) :
    uniformCompletionPiecewiseLinearEquiv (VectorLattice.uniformCompletionHom p) =
      subtypeRieszHom p := by
  apply continuousMapUnitToDedekindCompletion_injective
  have h1 := VectorLattice.RieszSubspace.apply_rangeEquiv_symm
    continuousMapUnitToDedekindCompletion continuousMapUnitToDedekindCompletion_injective
    (uniformCompletionToRangeEquiv (VectorLattice.uniformCompletionHom p))
  have h2 :
      ((uniformCompletionToRangeEquiv (VectorLattice.uniformCompletionHom p) :
          VectorLattice.RieszSubspace.range continuousMapUnitToDedekindCompletion) :
        VectorLattice.DedekindCompletion PiecewiseLinearUnit) =
      VectorLattice.DedekindCompletion.of p :=
    (coe_uniformCompletionToRangeEquiv_apply (VectorLattice.uniformCompletionHom p)).trans
      (VectorLattice.coe_uniformCompletionHom_apply p)
  simp only [uniformCompletionPiecewiseLinearEquiv, RieszEquiv.trans_apply, h1, h2,
    continuousMapUnitToDedekindCompletion_subtypeRieszHom]

/-- `simp`-normal form evaluating
`uniformCompletionPiecewiseLinearEquiv (uniformCompletionHom p)`. -/
@[simp, grind =]
lemma uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom_apply (p : PiecewiseLinearUnit) :
    uniformCompletionPiecewiseLinearEquiv (VectorLattice.uniformCompletionHom p) = p.1 :=
  uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom p

/-- `uniformCompletionPiecewiseLinearEquiv` sends `uniformCompletionHom idUnit` to
`idContUnit`. -/
theorem uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom_idUnit :
    uniformCompletionPiecewiseLinearEquiv (VectorLattice.uniformCompletionHom idUnit) =
      idContUnit :=
  uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom idUnit

/-! ### Section 4: Principal Ideal `(E^{ru})_u ≃ (C([0, 1], ℝ))_u` and Inclusion Criterion -/

section PrincipalIdealEquiv

private noncomputable def principalOrderIdealEquivOfRieszEquiv {E F : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    (e : RieszEquiv ℝ E F) (x : E) :
    RieszEquiv ℝ (VectorLattice.principalOrderIdeal x) (VectorLattice.principalOrderIdeal (e x)) :=
  let fwd : RieszHom ℝ (VectorLattice.principalOrderIdeal x)
      (VectorLattice.principalOrderIdeal (e x)) :=
    { toFun := fun y ↦ ⟨e y.1, by
        obtain ⟨c, hc, hyc⟩ := VectorLattice.mem_principalOrderIdeal_iff.mp y.2
        refine VectorLattice.mem_principalOrderIdeal_iff.mpr ⟨c, hc, ?_⟩
        rw [← RieszEquiv.map_abs, ← RieszEquiv.map_abs, ← map_smul]
        exact OrderHomClass.mono e hyc⟩
      map_add' := fun y z ↦ Subtype.ext (map_add e y.1 z.1)
      map_smul' := fun r y ↦ Subtype.ext (map_smul e r y.1)
      map_sup' := fun y z ↦ Subtype.ext (map_sup e y.1 z.1) }
  RieszEquiv.ofBijective fwd
    ⟨fun _ _ h ↦ Subtype.ext (EquivLike.injective e (congrArg Subtype.val h)),
     fun z ↦ by
       have hz_mem : e.symm z.1 ∈ VectorLattice.principalOrderIdeal x := by
         obtain ⟨c, hc, hzc⟩ := VectorLattice.mem_principalOrderIdeal_iff.mp z.2
         refine VectorLattice.mem_principalOrderIdeal_iff.mpr ⟨c, hc, ?_⟩
         have hle := OrderHomClass.mono e.symm hzc
         simpa only [RieszEquiv.map_abs, map_smul, RieszEquiv.symm_apply_apply] using hle
       exact ⟨⟨e.symm z.1, hz_mem⟩, Subtype.ext (e.apply_symm_apply z.1)⟩⟩

end PrincipalIdealEquiv

/-- Canonical Riesz isomorphism between the principal ideal `(E^{ru})_u` generated by
`uniformCompletionHom idUnit` in `uniformCompletion PiecewiseLinearUnit` and the principal ideal
`(C([0, 1], ℝ))_u` generated by `idContUnit` in `C(UnitInterval, ℝ)`. -/
noncomputable def principalOrderIdealUniformCompletionEquiv :
    RieszEquiv ℝ
      (VectorLattice.principalOrderIdeal
        (VectorLattice.uniformCompletionHom idUnit))
      (VectorLattice.principalOrderIdeal idContUnit) :=
  (principalOrderIdealEquivOfRieszEquiv uniformCompletionPiecewiseLinearEquiv
    (VectorLattice.uniformCompletionHom idUnit)).trans
    (RieszEquiv.ofBijective
      { toFun := fun y ↦ ⟨y.1,
          uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom_idUnit ▸ y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_sup' := fun _ _ ↦ rfl }
      ⟨fun _ _ h ↦ Subtype.ext
        (congrArg (fun z : VectorLattice.principalOrderIdeal idContUnit ↦ z.1) h),
       fun z ↦ ⟨⟨z.1, uniformCompletionPiecewiseLinearEquiv_uniformCompletionHom_idUnit.symm ▸ z.2⟩,
         Subtype.ext rfl⟩⟩)

/-- `idContUnit` (`u(t) = t`) is a strong order unit of
`VectorLattice.principalOrderIdeal idContUnit`: every element `f` in the ideal satisfies
`|f| ≤ M • idContUnit` for some `M ≥ 0`. -/
theorem idContUnit_isOrderUnit_principalOrderIdeal {f : C(UnitInterval, ℝ)}
    (hf : f ∈ VectorLattice.principalOrderIdeal idContUnit) :
    ∃ M : ℝ, 0 ≤ M ∧ |f| ≤ M • idContUnit :=
  (VectorLattice.mem_principalOrderIdeal_iff_of_nonneg (fun t ↦ t.2.1)).mp hf

/-- **Positive principal-ideal membership criterion**: if `f : C(UnitInterval, ℝ)` satisfies
`f(0) = 0` and `f(t)/t` admits a right-hand limit at `0`, then `f ∈ (C([0, 1], ℝ))_u` and
`continuousMapUnitToDedekindCompletion f` lies in the image of
`uniformCompletion (principalOrderIdeal idUnit)` under
`DedekindCompletion.principalOrderIdealHom idUnit`. -/
theorem mem_range_principalOrderIdealHom_uniformCompletion_of_tendsto_div
    {f : C(UnitInterval, ℝ)} (hf0 : f unitZero = 0) {L : ℝ}
    (hlim : Filter.Tendsto (fun t : UnitInterval ↦ f t / t.1) (𝓝[≠] unitZero) (𝓝 L)) :
    f ∈ VectorLattice.principalOrderIdeal idContUnit ∧
      continuousMapUnitToDedekindCompletion f ∈
        (VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal idUnit)).map
          (VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq_mem, hq_approx⟩ := exists_piecewiseLinear_idUnit_approx hf0 hlim zero_lt_one
    obtain ⟨M, hM, hq_bound⟩ := abs_apply_le_mul_of_mem_principalOrderIdeal_idUnit hq_mem
    refine (VectorLattice.mem_principalOrderIdeal_iff_of_nonneg (fun t ↦ t.2.1)).mpr
      ⟨1 + M, by linarith, fun t ↦ ?_⟩
    change |f t| ≤ (1 + M) * t.1
    calc |f t| = |(f t - q.1 t) + q.1 t| := by ring_nf
      _ ≤ |f t - q.1 t| + |q.1 t| := abs_add_le _ _
      _ = |q.1 t - f t| + |q.1 t| := by rw [abs_sub_comm]
      _ ≤ 1 * t.1 + M * t.1 := add_le_add (hq_approx t) (hq_bound t)
      _ = (1 + M) * t.1 := by ring
  · let I := VectorLattice.principalOrderIdeal idUnit
    let u₀ : I := ⟨idUnit, VectorLattice.mem_principalOrderIdeal_self idUnit⟩
    have hu₀_nonneg : (0 : I) ≤ u₀ := Subtype.coe_le_coe.mp zero_le_idUnit
    have hq_ex : ∀ n : ℕ, ∃ q : PiecewiseLinearUnit,
        q ∈ I ∧ ∀ t : UnitInterval, |q.1 t - f t| ≤ ((n + 1 : ℝ)⁻¹) * t.1 := fun n ↦
      exists_piecewiseLinear_idUnit_approx hf0 hlim (inv_pos.mpr (by positivity))
    choose q hq_mem hq_approx using hq_ex
    let x : ℕ → I := fun n ↦ ⟨q n, hq_mem n⟩
    have hx_cauchy : VectorLattice.IsUniformlyCauchyWithin x u₀ := by
      refine ⟨hu₀_nonneg, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (2 / ε)
      refine ⟨N, fun m hm n hn ↦ Subtype.coe_le_coe.mp fun t ↦ ?_⟩
      have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hm_inv : ((m + 1 : ℝ)⁻¹) ≤ ε / 2 := by
        have hle_m : 2 / ε ≤ (m : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hm)
        rw [div_le_iff₀ hε] at hle_m
        have hmul : ((m + 1 : ℝ)⁻¹) * ((m : ℝ) + 1) ≤ (ε / 2) * ((m : ℝ) + 1) := by
          rw [inv_mul_cancel₀ hpos_m.ne']; linarith
        exact le_of_mul_le_mul_right hmul hpos_m
      have hn_inv : ((n + 1 : ℝ)⁻¹) ≤ ε / 2 := by
        have hle_n : 2 / ε ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
        rw [div_le_iff₀ hε] at hle_n
        have hmul : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) ≤ (ε / 2) * ((n : ℝ) + 1) := by
          rw [inv_mul_cancel₀ hpos_n.ne']; linarith
        exact le_of_mul_le_mul_right hmul hpos_n
      change |(q m).1 t - (q n).1 t| ≤ ε * t.1
      calc |(q m).1 t - (q n).1 t|
          = |((q m).1 t - f t) + (f t - (q n).1 t)| := by ring_nf
        _ ≤ |(q m).1 t - f t| + |f t - (q n).1 t| := abs_add_le _ _
        _ = |(q m).1 t - f t| + |(q n).1 t - f t| := by rw [abs_sub_comm (f t) ((q n).1 t)]
        _ ≤ ((m + 1 : ℝ)⁻¹) * t.1 + ((n + 1 : ℝ)⁻¹) * t.1 :=
            add_le_add (hq_approx m t) (hq_approx n t)
        _ ≤ (ε / 2) * t.1 + (ε / 2) * t.1 :=
            add_le_add (mul_le_mul_of_nonneg_right hm_inv t.2.1)
              (mul_le_mul_of_nonneg_right hn_inv t.2.1)
        _ = ε * t.1 := by ring
    have hx_comp_cauchy : VectorLattice.IsUniformlyCauchyWithin
        (fun n ↦ VectorLattice.uniformCompletionHom (x n))
        (VectorLattice.uniformCompletionHom u₀) := by
      refine ⟨by simpa only [map_zero] using
        OrderHomClass.mono VectorLattice.uniformCompletionHom hu₀_nonneg, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hx_cauchy.2 ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hle := OrderHomClass.mono VectorLattice.uniformCompletionHom (hN m hm n hn)
      simpa only [map_sub, RieszHom.map_abs, map_smul] using hle
    obtain ⟨A₀, _, hA₀_conv⟩ := VectorLattice.isRelUniformlyComplete_uniformCompletion (E := I)
      (fun n ↦ VectorLattice.uniformCompletionHom (x n))
      (VectorLattice.uniformCompletionHom u₀)
      hx_comp_cauchy
    have hA_conv : VectorLattice.IsUniformlyConvergentWithin
        (fun n ↦
          (VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
            (x n))
        (A₀ : VectorLattice.DedekindCompletion I)
        ((VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
          u₀) := by
      refine ⟨VectorLattice.DedekindCompletion.of_le_iff.mpr hu₀_nonneg, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hA₀_conv ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      simpa only [VectorLattice.RieszSubspace.coe_sub, VectorLattice.RieszSubspace.coe_abs,
        VectorLattice.RieszSubspace.coe_smul, VectorLattice.coe_uniformCompletionHom_apply] using
        Subtype.coe_le_coe.mpr (hN n hn)
    let φ := VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit
    have hφ_conv : VectorLattice.IsRelUniformlyConvergent
        (fun n ↦ VectorLattice.DedekindCompletion.of (q n))
        (φ (A₀ : VectorLattice.DedekindCompletion I)) := by
      have hmap := VectorLattice.IsUniformlyConvergentWithin.map φ hA_conv
      have hseq : (fun n ↦ φ ((VectorLattice.DedekindCompletion.of :
          I →ₗ[ℝ] VectorLattice.DedekindCompletion I) (x n))) =
          fun n ↦ VectorLattice.DedekindCompletion.of (q n) := by
        funext n
        exact VectorLattice.DedekindCompletion.principalOrderIdealHom_of idUnit (x n)
      rw [hseq] at hmap
      exact VectorLattice.IsUniformlyConvergentWithin.isRelUniformlyConvergent hmap
    have hf_conv : VectorLattice.IsRelUniformlyConvergent
        (fun n ↦ VectorLattice.DedekindCompletion.of (q n))
        (continuousMapUnitToDedekindCompletion f) := by
      refine VectorLattice.isRelUniformlyConvergent_iff.mpr
        ⟨VectorLattice.DedekindCompletion.of idUnit,
          VectorLattice.DedekindCompletion.of_le_iff.mpr zero_le_idUnit, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_inv : ((n + 1 : ℝ)⁻¹) ≤ ε := by
        have hle_n : 1 / ε ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
        rw [div_le_iff₀ hε, mul_comm] at hle_n
        have hmul : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) ≤ ε * ((n : ℝ) + 1) := by
          rw [inv_mul_cancel₀ hpos_n.ne']; exact hle_n
        exact le_of_mul_le_mul_right hmul hpos_n
      have hle_cont : |subtypeRieszHom (q n) - f| ≤ ε • idContUnit := fun t ↦ by
        change |(q n).1 t - f t| ≤ ε * t.1
        exact (hq_approx n t).trans (mul_le_mul_of_nonneg_right hn_inv t.2.1)
      have hle_ded := OrderHomClass.mono continuousMapUnitToDedekindCompletion hle_cont
      simpa only [RieszHom.map_abs, map_sub, map_smul,
        continuousMapUnitToDedekindCompletion_subtypeRieszHom,
        continuousMapUnitToDedekindCompletion_idContUnit] using hle_ded
    exact ⟨(A₀ : VectorLattice.DedekindCompletion I), A₀.2,
      hφ_conv.eq_of_isArchimedean hf_conv⟩

/-- **Strict inclusion witness (`(E_u)^{ru} ⊊ (E^{ru})_u`)**: there exists
`f ∈ VectorLattice.principalOrderIdeal idContUnit` (namely `t ↦ t sin(1/t)`) whose image
`continuousMapUnitToDedekindCompletion f` does not belong to
`(VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal idUnit)).map
  (VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit)`. -/
theorem exists_not_mem_range_principalOrderIdealHom_uniformCompletion :
    ∃ f : C(UnitInterval, ℝ),
      f ∈ VectorLattice.principalOrderIdeal idContUnit ∧
      continuousMapUnitToDedekindCompletion f ∉
        (VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal idUnit)).map
          (VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit) := by
  obtain ⟨f, hf_mem, hf_not⟩ := exists_principalOrderIdeal_idContUnit_not_idUnit_approx
  refine ⟨f, hf_mem, ?_⟩
  let I := VectorLattice.principalOrderIdeal idUnit
  let u₀ : I := ⟨idUnit, VectorLattice.mem_principalOrderIdeal_self idUnit⟩
  have hu₀_nonneg : (0 : I) ≤ u₀ := Subtype.coe_le_coe.mp zero_le_idUnit
  let S : Set (VectorLattice.DedekindCompletion I) :=
    {B : VectorLattice.DedekindCompletion I |
      ∃ y : ℕ → I, VectorLattice.IsUniformlyConvergentWithin
        (fun n ↦ (VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
          (y n))
        B ((VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I) u₀)}
  have hS_range : Set.range
      (VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I) ⊆ S := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun _ ↦ x, VectorLattice.DedekindCompletion.of_le_iff.mpr hu₀_nonneg,
      fun ε hε ↦ ⟨0, fun _ _ ↦ ?_⟩⟩
    rw [sub_self, abs_zero]
    exact smul_nonneg hε.le (VectorLattice.DedekindCompletion.of_le_iff.mpr hu₀_nonneg)
  have hS_closed : VectorLattice.IsRelUniformlyClosed S := by
    rw [VectorLattice.isRelUniformlyClosed_iff]
    intro B A W hB ⟨hW0, hBW⟩
    obtain ⟨w, hw⟩ := VectorLattice.DedekindCompletion.exists_of_ge W
    obtain ⟨C, hCw⟩ := (VectorLattice.isStrongOrderUnit_principalOrderIdeal zero_le_idUnit).2 w
    have hW_le : W ≤ ((C + 1 : ℝ)) •
        ((VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
          u₀) := by
      have hw_le_abs : w ≤ |w| := le_abs_self w
      have hCw' : |w| ≤ ((C + 1 : ℝ)) • u₀ := by
        rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul ℝ]
        exact hCw.trans (le_add_of_nonneg_right hu₀_nonneg)
      calc W ≤ VectorLattice.DedekindCompletion.of w := hw
        _ ≤ VectorLattice.DedekindCompletion.of |w| :=
            VectorLattice.DedekindCompletion.of_le_iff.mpr hw_le_abs
        _ ≤ VectorLattice.DedekindCompletion.of (((C + 1 : ℝ)) • u₀) :=
            VectorLattice.DedekindCompletion.of_le_iff.mpr hCw'
        _ = ((C + 1 : ℝ)) • VectorLattice.DedekindCompletion.of u₀ := map_smul _ _ _
    have hC_pos : 0 < (C : ℝ) + 1 := by positivity
    have hstep : ∀ k : ℕ, ∃ yk : I,
        |(VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
            yk - A| ≤
          ((k + 1 : ℝ)⁻¹) •
            ((VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
              u₀) := by
      intro k
      have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hε1 : 0 < ((k + 1 : ℝ)⁻¹) / (2 * ((C : ℝ) + 1)) := by positivity
      obtain ⟨N, hN⟩ := hBW (((k + 1 : ℝ)⁻¹) / (2 * ((C : ℝ) + 1))) hε1
      obtain ⟨yN, hyN0, hyN⟩ := hB N
      obtain ⟨M, hM⟩ := hyN (((k + 1 : ℝ)⁻¹) / 2) (by positivity)
      refine ⟨yN M, ?_⟩
      have h1 : |B N - A| ≤ (((k + 1 : ℝ)⁻¹) / 2) •
          ((VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
            u₀) := by
        calc |B N - A| ≤ (((k + 1 : ℝ)⁻¹) / (2 * ((C : ℝ) + 1))) • W := hN N le_rfl
          _ ≤ (((k + 1 : ℝ)⁻¹) / (2 * ((C : ℝ) + 1))) •
                (((C : ℝ) + 1) • VectorLattice.DedekindCompletion.of u₀) :=
              smul_le_smul_of_nonneg_left hW_le hε1.le
          _ = (((k + 1 : ℝ)⁻¹) / 2) • VectorLattice.DedekindCompletion.of u₀ := by
              rw [smul_smul]; congr 1; field_simp
      calc |(VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
              (yN M) - A|
          = |(VectorLattice.DedekindCompletion.of (yN M) - B N) + (B N - A)| := by abel_nf
        _ ≤ |VectorLattice.DedekindCompletion.of (yN M) - B N| + |B N - A| := abs_add_le _ _
        _ ≤ (((k + 1 : ℝ)⁻¹) / 2) • VectorLattice.DedekindCompletion.of u₀ +
              (((k + 1 : ℝ)⁻¹) / 2) • VectorLattice.DedekindCompletion.of u₀ :=
            add_le_add (hM M le_rfl) h1
        _ = ((k + 1 : ℝ)⁻¹) • VectorLattice.DedekindCompletion.of u₀ := by
            rw [← add_smul, add_halves]
    choose y hy using hstep
    refine ⟨y, VectorLattice.DedekindCompletion.of_le_iff.mpr hu₀_nonneg, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_inv : ((k + 1 : ℝ)⁻¹) ≤ ε := by
      have hle_k : 1 / ε ≤ (k : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hk)
      rw [div_le_iff₀ hε, mul_comm] at hle_k
      have hmul : ((k + 1 : ℝ)⁻¹) * ((k : ℝ) + 1) ≤ ε * ((k : ℝ) + 1) := by
        rw [inv_mul_cancel₀ hpos_k.ne']; exact hle_k
      exact le_of_mul_le_mul_right hmul hpos_k
    exact (hy k).trans (smul_le_smul_of_nonneg_right hk_inv
      (VectorLattice.DedekindCompletion.of_le_iff.mpr hu₀_nonneg))
  rintro ⟨A, hA_mem, hA_eq⟩
  obtain ⟨y, _, hy⟩ := VectorLattice.relUniformClosure_minimal hS_range hS_closed
    (VectorLattice.mem_uniformCompletion_iff.mp hA_mem)
  obtain ⟨N, hN⟩ := hy (1 / 2) (by norm_num)
  let φ := VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit
  have hle_ded : |VectorLattice.DedekindCompletion.of (y N).1 -
      continuousMapUnitToDedekindCompletion f| ≤
      (1 / 2 : ℝ) • VectorLattice.DedekindCompletion.of idUnit := by
    have hA_eq' :
        VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit A =
          continuousMapUnitToDedekindCompletion f := hA_eq
    have hmap := OrderHomClass.mono φ (hN N le_rfl)
    dsimp only [φ] at hmap
    rw [RieszHom.map_abs, map_sub, map_smul,
      VectorLattice.DedekindCompletion.principalOrderIdealHom_of idUnit (y N),
      VectorLattice.DedekindCompletion.principalOrderIdealHom_of idUnit u₀, hA_eq'] at hmap
    exact hmap
  have hle_cont : |subtypeRieszHom (y N) - f| ≤ (1 / 2 : ℝ) • idContUnit := by
    rw [← continuousMapUnitToDedekindCompletion_le_iff, RieszHom.map_abs, map_sub, map_smul,
      continuousMapUnitToDedekindCompletion_subtypeRieszHom,
      continuousMapUnitToDedekindCompletion_idContUnit]
    exact hle_ded
  exact hf_not (y N) fun t ↦ hle_cont t

end

end Papers.arxiv_2507_01507
