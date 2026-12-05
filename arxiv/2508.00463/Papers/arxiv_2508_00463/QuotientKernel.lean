module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence
   almost everywhere of ergodic averages", arXiv:2508.00463, https://arxiv.org/abs/2508.00463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00463.AsymptoticInvariance
public import PaperLib.Algebra.MonoidAlgebra.FinitelyGeneratedAbelian

import Mathlib.Analysis.Real.Cardinality

/-!
# Stabilizer Kernel and Quotient Rokhlin Towers (`arXiv:2508.00463`)

This module constructs the stabilizer-kernel reduction and saturated Rokhlin cube tower sequence
for ergodic measure-preserving $\mathbb{Z}^n$-actions on countably separated atomless probability
spaces without assuming essential freeness.

## Main declarations

- `Papers.«arxiv-2508.00463».exists_quotient_saturated_rokhlin_tower`: given an ergodic
  measure-preserving `Fin n → ℤ`-action on a countably separated atomless probability space `(X, μ)`
  and `a ∈ (0, 1)`, constructs a full-measure invariant measurable subset `X₀ ⊆ X`, rank `r ≥ 1`,
  finite abelian group `T'`, quotient isomorphism `eG`, compatible `(Fin r → ℤ) × T'`-action on
  `{x : X // x ∈ X₀}`, and a sequence of measurable `T'`-invariant sets `S k` whose
  `cubeBox r (k + 1)`-translates are pairwise disjoint and cover exact measure `ENNReal.ofReal a`.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2508_00463

public section

private lemma measurableSet_fixSet_of_countablySeparated {G X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [VAdd G X] [MeasurableConstVAdd G X] (g : G) :
    MeasurableSet {x : X | g +ᵥ x = x} := by
  obtain ⟨C, hCc, hCm, hCsep⟩ := MeasurableSpace.CountablySeparated.countably_separated (α := X)
  have hcompl : ({x : X | g +ᵥ x = x} : Set X)ᶜ =
      ⋃ s ∈ C, (s ∩ (fun x : X ↦ g +ᵥ x) ⁻¹' sᶜ) ∪ ((fun x : X ↦ g +ᵥ x) ⁻¹' s ∩ sᶜ) := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop, mem_union, mem_inter_iff,
      mem_preimage]
    constructor
    · intro hne
      by_contra hall; push Not at hall
      exact hne (hCsep (g +ᵥ x) (mem_univ _) x (mem_univ _) fun s hs ↦
        ⟨(hall s hs).2, (hall s hs).1⟩)
    · rintro ⟨s, _, ⟨hx, hgx⟩ | ⟨hgx, hx⟩⟩ heq
      · exact (heq ▸ hgx) hx
      · exact hx (heq ▸ hgx)
  exact (show MeasurableSet ({x : X | g +ᵥ x = x} : Set X)ᶜ from hcompl ▸
    MeasurableSet.biUnion hCc fun s hs ↦ ((hCm s hs).inter ((measurable_const_vadd g)
      (hCm s hs).compl)).union (((measurable_const_vadd g) (hCm s hs)).inter
        (hCm s hs).compl)).of_compl

private lemma measure_fixSet_zero_or_one {n : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableConstVAdd (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ]
    [ErgodicVAdd (Fin n → ℤ) X μ] (z : Fin n → ℤ) :
    μ {x : X | z +ᵥ x = x} = 0 ∨ μ {x : X | z +ᵥ x = x} = 1 := by
  let S : Set X := {x : X | z +ᵥ x = x}
  have hSm : MeasurableSet S := measurableSet_fixSet_of_countablySeparated z
  have hSinv : ∀ w : Fin n → ℤ, (fun x : X ↦ w +ᵥ x) ⁻¹' S = S := fun w ↦ by
    ext x; simp only [S, mem_preimage, mem_ofPred_eq]
    have hcomm : z +ᵥ (w +ᵥ x) = w +ᵥ (z +ᵥ x) := by
      rw [← add_vadd (G := Fin n → ℤ), add_comm z w, add_vadd]
    rw [hcomm]
    exact ⟨fun h ↦ vadd_left_cancel w h, fun h ↦ congrArg (w +ᵥ ·) h⟩
  have herg : EventuallyEmptyOrUniv S (ae μ) :=
    ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Fin n → ℤ) hSm fun w ↦
      Filter.Eventually.of_forall fun x ↦ by
        change (w +ᵥ x) ∈ S ↔ x ∈ S; rw [← mem_preimage, hSinv w]
  rcases Filter.eventuallyEmptyOrUniv_iff'.mp herg with h0 | h1
  · exact Or.inl (MeasureTheory.ae_eq_empty.mp h0)
  · exact Or.inr ((prob_compl_eq_zero_iff hSm).mp (MeasureTheory.ae_eq_univ.mp h1))

private noncomputable def stabilizerKernel (n : ℕ) {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableConstVAdd (Fin n → ℤ) X] (μ : Measure X) [IsProbabilityMeasure μ] :
    AddSubgroup (Fin n → ℤ) where
  carrier := {z : Fin n → ℤ | μ {x : X | z +ᵥ x = x} = 1}
  zero_mem' := by simp [zero_vadd]
  add_mem' {a b} ha hb := by
    have hac := (prob_compl_eq_zero_iff
      (measurableSet_fixSet_of_countablySeparated (X := X) a)).mpr ha
    have hbc := (prob_compl_eq_zero_iff
      (measurableSet_fixSet_of_countablySeparated (X := X) b)).mpr hb
    have hsub : {x : X | (a + b) +ᵥ x = x}ᶜ ⊆
        {x : X | a +ᵥ x = x}ᶜ ∪ {x : X | b +ᵥ x = x}ᶜ := by
      intro x hx; by_contra hnot
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hnot
      exact hx (show (a + b) +ᵥ x = x by rw [add_vadd, hnot.2, hnot.1])
    exact (prob_compl_eq_zero_iff
      (measurableSet_fixSet_of_countablySeparated (X := X) (a + b))).mp
      (measure_mono_null hsub (measure_union_null hac hbc))
  neg_mem' {a} ha := by
    have heq : {x : X | (-a) +ᵥ x = x} = {x : X | a +ᵥ x = x} := by
      ext x; simp only [mem_ofPred_eq]
      exact ⟨fun h ↦ by calc a +ᵥ x = a +ᵥ ((-a) +ᵥ x) := by rw [h]
        _ = x := vadd_neg_vadd a x,
        fun h ↦ by calc (-a) +ᵥ x = (-a) +ᵥ (a +ᵥ x) := by rw [h]
        _ = x := neg_vadd_vadd a x⟩
    rwa [mem_ofPred_eq, heq]

private lemma isAtomless_comap_subtype {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsAtomless ν] {S : Set Z} (hSm : MeasurableSet S) :
    IsAtomless (ν.comap (Subtype.val : S → Z)) where
  exists_lt_lt A hAm hApos := by
    let hemb := MeasurableEmbedding.subtype_coe hSm
    have hcomap : ∀ {T : Set S}, MeasurableSet T →
        (ν.comap (Subtype.val : S → Z)) T = ν (Subtype.val '' T) := fun hT ↦
      Measure.comap_apply _ Subtype.val_injective (fun _ h ↦ hemb.measurableSet_image.mpr h) ν hT
    rw [hcomap hAm] at hApos
    obtain ⟨B₀, hB₀m, hB₀sub, hB₀pos, hB₀lt⟩ :=
      IsAtomless.exists_lt_lt (hemb.measurableSet_image.mpr hAm) hApos
    let B : Set S := Subtype.val ⁻¹' B₀
    have hBm : MeasurableSet B := hB₀m.preimage measurable_subtype_coe
    have hB_img : Subtype.val '' B = B₀ :=
      Set.image_preimage_eq_iff.mpr (hB₀sub.trans (Set.image_subset_range _ _))
    have hBA : B ⊆ A := fun s hs ↦ by
      rcases hB₀sub hs with ⟨a, haA, ha_eq⟩; exact Subtype.val_injective ha_eq ▸ haA
    refine ⟨B, hBm, hBA, ?_, ?_⟩
    · rw [hcomap hBm, hB_img]; exact hB₀pos
    · rw [hcomap hBm, hcomap hAm, hB_img]; exact hB₀lt

private lemma one_le_rank_of_finite_quotient_false {n : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    {X₀ : Set X} (hX₀m : MeasurableSet X₀) (hX₀c : μ X₀ᶜ = 0)
    (hX₀_fix : ∀ z ∈ stabilizerKernel n μ, ∀ x ∈ X₀, z +ᵥ x = x)
    (hfin : Finite ((Fin n → ℤ) ⧸ stabilizerKernel n μ)) : False := by
  let K := stabilizerKernel n μ
  let G := (Fin n → ℤ) ⧸ K
  let _ : Fintype G := Fintype.ofFinite G
  let rep : G → Fin n → ℤ := Quotient.out
  let t : ℝ≥0∞ := (2 * (Fintype.card G + 1 : ℕ) : ℝ≥0∞)⁻¹
  have ht_pos : 0 < t := ENNReal.inv_pos.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
  have ht_le : t ≤ μ Set.univ := by
    rw [measure_univ]
    exact ENNReal.inv_le_one.mpr (by exact_mod_cast (by omega : 1 ≤ 2 * (Fintype.card G + 1)))
  obtain ⟨A₀, hA₀m, _, hA₀t⟩ := IsAtomless.exists_subset_measure_eq MeasurableSet.univ ht_le
  let A : Set X := A₀ ∩ X₀
  have hAm : MeasurableSet A := hA₀m.inter hX₀m
  have hAt : μ A = t := (measure_inter_conull hX₀c).trans hA₀t
  let B : Set X := ⋃ g : G, rep g +ᵥ A
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun g ↦
    (measurableEmbedding_const_vadd (rep g)).measurableSet_image.mpr hAm
  have hrep_eq : ∀ (z : Fin n → ℤ) {x : X}, x ∈ X₀ →
      z +ᵥ x = rep (QuotientAddGroup.mk z) +ᵥ x := fun z x hx ↦ by
    have hmem : -rep (QuotientAddGroup.mk z) + z ∈ K :=
      QuotientAddGroup.eq.mp (Quotient.out_eq' (QuotientAddGroup.mk z))
    have hfix := hX₀_fix _ hmem x hx
    calc z +ᵥ x = rep (QuotientAddGroup.mk z) +ᵥ ((-rep (QuotientAddGroup.mk z) + z) +ᵥ x) := by
          rw [← add_vadd, add_neg_cancel_left]
      _ = rep (QuotientAddGroup.mk z) +ᵥ x := by rw [hfix]
  have hBinv : ∀ z : Fin n → ℤ, (fun x : X ↦ z +ᵥ x) ⁻¹' B = B := fun z ↦ by
    ext x; simp only [B, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨g, a, haA, hza⟩
      refine ⟨QuotientAddGroup.mk (-z + rep g), a, haA, ?_⟩
      dsimp only at hza ⊢
      rw [← hrep_eq (-z + rep g) haA.2, add_vadd, hza, neg_vadd_vadd]
    · rintro ⟨g, a, haA, rfl⟩
      refine ⟨QuotientAddGroup.mk (z + rep g), a, haA, ?_⟩
      dsimp only
      rw [← hrep_eq (z + rep g) haA.2, add_vadd]
  have herg : EventuallyEmptyOrUniv B (ae μ) :=
    ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Fin n → ℤ) hBm fun z ↦
      Filter.Eventually.of_forall fun x ↦ by
        change (z +ᵥ x) ∈ B ↔ x ∈ B; rw [← mem_preimage, hBinv z]
  have hB_pos : 0 < μ B := ht_pos.trans_le (hAt ▸ measure_mono fun x hx ↦ by
    refine mem_iUnion.mpr ⟨QuotientAddGroup.mk 0, x, hx, ?_⟩
    have hmem : rep (QuotientAddGroup.mk (0 : Fin n → ℤ)) ∈ K :=
      (QuotientAddGroup.eq_zero_iff _).mp (Quotient.out_eq' (QuotientAddGroup.mk (0 : Fin n → ℤ)))
    exact hX₀_fix _ hmem x hx.2)
  have hB_le : μ B ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc μ B ≤ ∑' g : G, μ (rep g +ᵥ A) := measure_iUnion_le _
      _ = ∑ g : G, μ (rep g +ᵥ A) := tsum_fintype _
      _ = ∑ _ : G, t := Finset.sum_congr rfl fun g _ ↦ (measure_vadd (μ := μ) (rep g) A).trans hAt
      _ = (Fintype.card G : ℝ≥0∞) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card G + 1 : ℕ) * t :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) bot_le
      _ = (2 : ℝ≥0∞)⁻¹ := by
          dsimp [t]
          rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
            mul_comm _ (2 : ℝ≥0∞)⁻¹, mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
              (ENNReal.natCast_ne_top _), mul_one]
  rcases Filter.eventuallyEmptyOrUniv_iff'.mp herg with h0 | h1
  · exact hB_pos.ne' (MeasureTheory.ae_eq_empty.mp h0)
  · have hB_eq1 := (prob_compl_eq_zero_iff hBm).mp (MeasureTheory.ae_eq_univ.mp h1)
    exact (hB_le.trans_lt (ENNReal.inv_lt_one.mpr (by norm_num))).ne hB_eq1

private lemma exists_measurable_injective_real_of_countablySeparated (Y : Type*)
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] :
    ∃ ψ : Y → ℝ, Measurable ψ ∧ Function.Injective ψ := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  let ψ : Y → ℝ := fun y ↦ Cardinal.cantorFunction (1 / 3) (f y)
  have hψ_inj : Function.Injective ψ :=
    (Cardinal.cantorFunction_injective (c := 1 / 3) (by norm_num) (by norm_num)).comp hf_inj
  have hpart_meas : ∀ N : ℕ, Measurable (fun y : Y ↦
      ∑ k ∈ Finset.range N, Cardinal.cantorFunctionAux (1 / 3) (f y) k) := fun N ↦
    Finset.measurable_fun_sum _ fun k _ ↦ by
      have heq : (fun y : Y ↦ Cardinal.cantorFunctionAux (1 / 3) (f y) k) =
          fun y : Y ↦ if f y k = true then ((1 / 3 : ℝ) ^ k) else 0 := by
        ext y; cases h : f y k <;> simp [Cardinal.cantorFunctionAux, h]
      rw [heq]
      exact Measurable.ite (((measurable_pi_apply k).comp hf_meas) (measurableSet_singleton true))
        measurable_const measurable_const
  have htend : Tendsto (fun N : ℕ ↦ fun y : Y ↦
      ∑ k ∈ Finset.range N, Cardinal.cantorFunctionAux (1 / 3) (f y) k) atTop (𝓝 ψ) :=
    tendsto_pi_nhds.mpr fun y ↦
      (Cardinal.summable_cantor_function (f y) (by norm_num) (by norm_num)).hasSum.tendsto_sum_nat
  exact ⟨ψ, measurable_of_tendsto_metrizable hpart_meas htend, hψ_inj⟩

private lemma exists_fundamentalDomain_of_free_prod_finite {r : ℕ} {T' Y : Type*}
    [AddCommGroup T'] [Finite T'] [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    [AddAction ((Fin r → ℤ) × T') Y] [MeasurableConstVAdd ((Fin r → ℤ) × T') Y]
    {μY : Measure Y}
    (hfree : ∀ p : (Fin r → ℤ) × T', p ≠ 0 → μY {y : Y | p +ᵥ y = y} = 0) :
    ∃ (Y_good D : Set Y), MeasurableSet Y_good ∧ μY Y_goodᶜ = 0 ∧
      (∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good) ∧
      (∀ (p : (Fin r → ℤ) × T'), p ≠ 0 → ∀ y ∈ Y_good, p +ᵥ y ≠ y) ∧
      MeasurableSet D ∧ D ⊆ Y_good ∧
      (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good ∧
      Pairwise (Disjoint on fun t : T' ↦ ((0 : Fin r → ℤ), t) +ᵥ D) := by
  let _ : Fintype T' := Fintype.ofFinite T'
  let _ : Countable ((Fin r → ℤ) × T') := inferInstance
  obtain ⟨ψ, hψ_meas, hψ_inj⟩ := exists_measurable_injective_real_of_countablySeparated Y
  let BadFix : Set Y := ⋃ p : {p : (Fin r → ℤ) × T' // p ≠ 0}, {y : Y | p.1 +ᵥ y = y}
  have hBad_m : MeasurableSet BadFix := MeasurableSet.iUnion fun p ↦
    measurableSet_fixSet_of_countablySeparated p.1
  have hBad_null : μY BadFix = 0 := measure_iUnion_null fun p ↦ hfree p.1 p.2
  let Y_good : Set Y := BadFixᶜ
  have hYg_m : MeasurableSet Y_good := hBad_m.compl
  have hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good := by
    intro p y hy hbad
    rcases mem_iUnion.mp hbad with ⟨q, hfix⟩
    have hcomm : p +ᵥ (q.1 +ᵥ y) = q.1 +ᵥ (p +ᵥ y) := by rw [← add_vadd, add_comm p q.1, add_vadd]
    exact hy (mem_iUnion.mpr ⟨q, vadd_left_cancel p (hcomm.trans hfix)⟩)
  have hYg_free : ∀ (p : (Fin r → ℤ) × T'), p ≠ 0 → ∀ y ∈ Y_good, p +ᵥ y ≠ y := fun p hp y hy hfix ↦
    hy (mem_iUnion.mpr ⟨⟨p, hp⟩, hfix⟩)
  let D : Set Y :=
    Y_good ∩ ⋂ t : {t : T' // t ≠ 0}, {y : Y | ψ y < ψ (((0 : Fin r → ℤ), t.1) +ᵥ y)}
  have hDm : MeasurableSet D := hYg_m.inter <| MeasurableSet.iInter fun t ↦
    measurableSet_lt hψ_meas (hψ_meas.comp (measurable_const_vadd ((0 : Fin r → ℤ), t.1)))
  have hD_disj : Pairwise (Disjoint on fun t : T' ↦ ((0 : Fin r → ℤ), t) +ᵥ D) := by
    intro t₁ t₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, heq⟩
    have hd₂_eq : d₂ = ((0 : Fin r → ℤ), t₁ - t₂) +ᵥ d₁ := by
      have h1 := congrArg (((0 : Fin r → ℤ), -t₂) +ᵥ ·) heq.symm
      rw [← add_vadd, ← add_vadd] at h1
      simpa [sub_eq_add_neg, add_comm, Prod.mk_zero_zero] using h1.symm
    have hd₁_eq : d₁ = ((0 : Fin r → ℤ), t₂ - t₁) +ᵥ d₂ := by
      have h1 := congrArg (((0 : Fin r → ℤ), -t₁) +ᵥ ·) heq
      rw [← add_vadd, ← add_vadd] at h1
      simpa [sub_eq_add_neg, add_comm, Prod.mk_zero_zero] using h1.symm
    have hlt1 : ψ d₁ < ψ d₂ := hd₂_eq ▸ mem_iInter.mp hd₁.2 ⟨t₁ - t₂, sub_ne_zero.mpr hne⟩
    have hlt2 : ψ d₂ < ψ d₁ := hd₁_eq ▸ mem_iInter.mp hd₂.2 ⟨t₂ - t₁, sub_ne_zero.mpr hne.symm⟩
    exact lt_irrefl _ (hlt1.trans hlt2)
  have hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good := by
    refine Set.Subset.antisymm (iUnion_subset fun t _ ⟨d, hd, hx⟩ ↦
      hx ▸ hYg_inv ((0 : Fin r → ℤ), t) hd.1) fun y hy ↦ ?_
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image (Finset.univ : Finset T')
      (fun s : T' ↦ ψ (((0 : Fin r → ℤ), s) +ᵥ y)) Finset.univ_nonempty
    let d : Y := ((0 : Fin r → ℤ), s₀) +ᵥ y
    have hd_good : d ∈ Y_good := hYg_inv ((0 : Fin r → ℤ), s₀) hy
    have hd_mem : d ∈ D := ⟨hd_good, mem_iInter.mpr fun t ↦ by
      have hsum_eq : ((0 : Fin r → ℤ), t.1) +ᵥ d = ((0 : Fin r → ℤ), t.1 + s₀) +ᵥ y := by
        dsimp [d]; rw [← add_vadd, Prod.mk_add_mk, zero_add]
      have hle : ψ d ≤ ψ (((0 : Fin r → ℤ), t.1) +ᵥ d) :=
        hsum_eq ▸ hs₀ (t.1 + s₀) (Finset.mem_univ _)
      have hne_pt : ((0 : Fin r → ℤ), t.1) +ᵥ d ≠ d :=
        hYg_free ((0 : Fin r → ℤ), t.1) (fun h ↦ t.2 (congrArg Prod.snd h)) d hd_good
      exact lt_of_le_of_ne hle (fun heq ↦ hne_pt (hψ_inj heq.symm))⟩
    refine mem_iUnion.mpr ⟨-s₀, d, hd_mem, ?_⟩
    dsimp [d]; rw [← add_vadd]; simp [Prod.mk_zero_zero]
  exact ⟨Y_good, D, hYg_m, by simpa [Y_good] using hBad_null, hYg_inv, hYg_free, hDm,
    inter_subset_left, hD_cov, hD_disj⟩

private lemma exists_fundShift {r : ℕ} {T' Y : Type*} [AddCommGroup T']
    [AddAction ((Fin r → ℤ) × T') Y] {Y_good D : Set Y}
    (hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good)
    (hD_sub : D ⊆ Y_good) (hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good)
    (w : Fin r → ℤ) (d : {y : Y // y ∈ D}) : ∃ t : T', (w, -t) +ᵥ d.1 ∈ D := by
  have hmem : (w, (0 : T')) +ᵥ d.1 ∈ Y_good := hYg_inv (w, 0) (hD_sub d.2)
  rw [← hD_cov] at hmem
  rcases mem_iUnion.mp hmem with ⟨t, d', hd', heq⟩
  refine ⟨t, ?_⟩
  have h1 := congrArg (((0 : Fin r → ℤ), -t) +ᵥ ·) heq.symm
  rw [← add_vadd, ← add_vadd] at h1
  have h2 : (w, -t) +ᵥ d.1 = d' := by simpa [add_comm, Prod.mk_zero_zero] using h1
  rwa [h2]

private noncomputable def fundShift {r : ℕ} {T' Y : Type*} [AddCommGroup T']
    [AddAction ((Fin r → ℤ) × T') Y] {Y_good D : Set Y}
    (hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good)
    (hD_sub : D ⊆ Y_good) (hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good)
    (w : Fin r → ℤ) (d : {y : Y // y ∈ D}) : T' :=
  Classical.choose (exists_fundShift hYg_inv hD_sub hD_cov w d)

private lemma fundShift_mem {r : ℕ} {T' Y : Type*} [AddCommGroup T']
    [AddAction ((Fin r → ℤ) × T') Y] {Y_good D : Set Y}
    (hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good)
    (hD_sub : D ⊆ Y_good) (hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good)
    (w : Fin r → ℤ) (d : {y : Y // y ∈ D}) :
    (w, -(fundShift hYg_inv hD_sub hD_cov w d)) +ᵥ d.1 ∈ D :=
  Classical.choose_spec (exists_fundShift hYg_inv hD_sub hD_cov w d)

private noncomputable def fundVAdd {r : ℕ} {T' Y : Type*} [AddCommGroup T']
    [AddAction ((Fin r → ℤ) × T') Y] {Y_good D : Set Y}
    (hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good)
    (hD_sub : D ⊆ Y_good) (hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good)
    (w : Fin r → ℤ) (d : {y : Y // y ∈ D}) : {y : Y // y ∈ D} :=
  ⟨(w, -(fundShift hYg_inv hD_sub hD_cov w d)) +ᵥ d.1,
    fundShift_mem hYg_inv hD_sub hD_cov w d⟩

private lemma fundVAdd_zero {r : ℕ} {T' Y : Type*} [AddCommGroup T']
    [AddAction ((Fin r → ℤ) × T') Y] {Y_good D : Set Y}
    (hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good)
    (hD_sub : D ⊆ Y_good) (hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good)
    (hD_disj : Pairwise (Disjoint on fun t : T' ↦ ((0 : Fin r → ℤ), t) +ᵥ D))
    (d : {y : Y // y ∈ D}) : fundVAdd hYg_inv hD_sub hD_cov 0 d = d := by
  let t₀ := fundShift hYg_inv hD_sub hD_cov 0 d
  have h1 : ((0 : Fin r → ℤ), -t₀) +ᵥ d.1 ∈ ((0 : Fin r → ℤ), (0 : T')) +ᵥ D :=
    ⟨_, fundShift_mem hYg_inv hD_sub hD_cov 0 d, by simp [t₀, Prod.mk_zero_zero]⟩
  have h2 : ((0 : Fin r → ℤ), -t₀) +ᵥ d.1 ∈ ((0 : Fin r → ℤ), -t₀) +ᵥ D := ⟨d.1, d.2, rfl⟩
  have ht0 : -t₀ = 0 := by
    by_contra hne; exact Set.disjoint_left.mp (hD_disj hne) h2 h1
  ext1; change ((0 : Fin r → ℤ), -t₀) +ᵥ d.1 = d.1; rw [ht0]; exact zero_vadd _ _

private lemma fundVAdd_add {r : ℕ} {T' Y : Type*} [AddCommGroup T']
    [AddAction ((Fin r → ℤ) × T') Y] {Y_good D : Set Y}
    (hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good)
    (hD_sub : D ⊆ Y_good) (hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good)
    (hD_disj : Pairwise (Disjoint on fun t : T' ↦ ((0 : Fin r → ℤ), t) +ᵥ D))
    (w₁ w₂ : Fin r → ℤ) (d : {y : Y // y ∈ D}) :
    fundVAdd hYg_inv hD_sub hD_cov (w₁ + w₂) d =
      fundVAdd hYg_inv hD_sub hD_cov w₁ (fundVAdd hYg_inv hD_sub hD_cov w₂ d) := by
  let d₂ := fundVAdd hYg_inv hD_sub hD_cov w₂ d
  let t₂ := fundShift hYg_inv hD_sub hD_cov w₂ d
  let d₁ := fundVAdd hYg_inv hD_sub hD_cov w₁ d₂
  let t₁ := fundShift hYg_inv hD_sub hD_cov w₁ d₂
  let d₁₂ := fundVAdd hYg_inv hD_sub hD_cov (w₁ + w₂) d
  let t₁₂ := fundShift hYg_inv hD_sub hD_cov (w₁ + w₂) d
  have hy : (w₁ + w₂, (0 : T')) +ᵥ d.1 = ((0 : Fin r → ℤ), t₁₂) +ᵥ d₁₂.1 := by
    dsimp [d₁₂, t₁₂, fundVAdd]; rw [← add_vadd]; congr 1; ext <;> simp
  have hy' : (w₁ + w₂, (0 : T')) +ᵥ d.1 = ((0 : Fin r → ℤ), t₁ + t₂) +ᵥ d₁.1 := by
    dsimp [d₁, d₂, t₁, t₂, fundVAdd]; rw [← add_vadd, ← add_vadd]
    congr 1; ext <;> simp [add_comm, add_assoc]
  have ht_eq : t₁₂ = t₁ + t₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (hD_disj hne) ⟨d₁₂.1, d₁₂.2, hy.symm⟩ ⟨d₁.1, d₁.2, hy'.symm⟩
  ext1
  have hback := congrArg (((0 : Fin r → ℤ), -(t₁ + t₂)) +ᵥ ·) hy'
  rw [← add_vadd, ← add_vadd] at hback
  have hneg : -(t₁ + t₂) = -t₂ + -t₁ := neg_add_rev t₁ t₂
  have hsum0 : -t₂ + -t₁ + (t₁ + t₂) = 0 := by abel
  rw [Prod.mk_add_mk, Prod.mk_add_mk, hneg, zero_add, add_zero, add_zero, hsum0,
    Prod.mk_zero_zero, zero_vadd] at hback
  change (w₁ + w₂, -t₁₂) +ᵥ d.1 = d₁.1
  rwa [ht_eq, hneg]

private lemma fundVAdd_eq_iff {r : ℕ} {T' Y : Type*} [AddCommGroup T']
    [AddAction ((Fin r → ℤ) × T') Y] {Y_good D : Set Y}
    (hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good)
    (hD_sub : D ⊆ Y_good) (hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good)
    (hD_disj : Pairwise (Disjoint on fun t : T' ↦ ((0 : Fin r → ℤ), t) +ᵥ D))
    (w : Fin r → ℤ) (d d' : {y : Y // y ∈ D}) :
    fundVAdd hYg_inv hD_sub hD_cov w d = d' ↔ ∃ t : T', (w, -t) +ᵥ d.1 = d'.1 := by
  constructor
  · rintro rfl; exact ⟨fundShift hYg_inv hD_sub hD_cov w d, rfl⟩
  · rintro ⟨t, htd⟩
    let t₀ := fundShift hYg_inv hD_sub hD_cov w d
    have h1 : (w, (0 : T')) +ᵥ d.1 = ((0 : Fin r → ℤ), t) +ᵥ d'.1 := by
      rw [← htd, ← add_vadd]; congr 1; simp
    have h2 : (w, (0 : T')) +ᵥ d.1 = ((0 : Fin r → ℤ), t₀) +ᵥ ((w, -t₀) +ᵥ d.1) := by
      rw [← add_vadd]; congr 1; simp
    have hteq : t₀ = t := by
      by_contra hne
      exact Set.disjoint_left.mp (hD_disj hne)
        ⟨_, fundShift_mem hYg_inv hD_sub hD_cov w d, h2.symm⟩ ⟨d'.1, d'.2, h1.symm⟩
    ext1; change (w, -t₀) +ᵥ d.1 = d'.1; rwa [hteq]

private lemma exists_rokhlin_saturated_tower_seq {r : ℕ} (hr : 1 ≤ r) {T' Y : Type*}
    [AddCommGroup T'] [Finite T'] [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    [AddAction ((Fin r → ℤ) × T') Y] [MeasurableConstVAdd ((Fin r → ℤ) × T') Y]
    {μY : Measure Y} [IsProbabilityMeasure μY] [IsAtomless μY]
    [VAddInvariantMeasure ((Fin r → ℤ) × T') Y μY]
    {Y_good D : Set Y} (hYg_m : MeasurableSet Y_good) (hYg_c : μY Y_goodᶜ = 0)
    (hYg_inv : ∀ (p : (Fin r → ℤ) × T') {y : Y}, y ∈ Y_good → p +ᵥ y ∈ Y_good)
    (hYg_free : ∀ (p : (Fin r → ℤ) × T'), p ≠ 0 → ∀ y ∈ Y_good, p +ᵥ y ≠ y)
    (hDm : MeasurableSet D) (hD_sub : D ⊆ Y_good)
    (hD_cov : (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ D) = Y_good)
    (hD_disj : Pairwise (Disjoint on fun t : T' ↦ ((0 : Fin r → ℤ), t) +ᵥ D))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ S : ℕ → Set Y,
      (∀ k, MeasurableSet (S k)) ∧
      (∀ k (t : T'), ((0 : Fin r → ℤ), t) +ᵥ S k = S k) ∧
      (∀ k, Pairwise (Disjoint on fun w : cubeBox r (k + 1) ↦ (w.1, (0 : T')) +ᵥ S k)) ∧
      (∀ k, μY (⋃ w ∈ cubeBox r (k + 1), (w, (0 : T')) +ᵥ S k) = ENNReal.ofReal a) := by
  let _ : Fintype T' := Fintype.ofFinite T'
  let D₀ := {y : Y // y ∈ D}
  let hembD := MeasurableEmbedding.subtype_coe hDm
  let μD₀ : Measure D₀ := μY.comap Subtype.val
  have hμD₀_apply : ∀ {s : Set D₀}, MeasurableSet s → μD₀ s = μY (Subtype.val '' s) := fun hs ↦
    Measure.comap_apply _ Subtype.val_injective (fun _ h ↦ hembD.measurableSet_image.mpr h) μY hs
  let μD : Measure D₀ := (Fintype.card T' : ℝ≥0∞) • μD₀
  have hμY_sat : ∀ {A : Set Y}, MeasurableSet A → A ⊆ D →
      μY (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ A) = (Fintype.card T' : ℝ≥0∞) * μY A := by
    intro A hAm hAD
    have hdisj : Pairwise (Disjoint on fun t : T' ↦ ((0 : Fin r → ℤ), t) +ᵥ A) :=
      fun _ _ hne ↦ (hD_disj hne).mono (image_mono hAD) (image_mono hAD)
    rw [measure_iUnion hdisj fun t ↦
      (measurableEmbedding_const_vadd ((0 : Fin r → ℤ), t)).measurableSet_image.mpr hAm,
      tsum_fintype]
    simp_rw [measure_vadd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hμD_prob : IsProbabilityMeasure μD := ⟨by
    change (Fintype.card T' : ℝ≥0∞) * μD₀ Set.univ = 1
    rw [hμD₀_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe,
      ← hμY_sat hDm Subset.rfl, hD_cov]
    exact (prob_compl_eq_zero_iff hYg_m).mp hYg_c⟩
  have hμD₀_atom : IsAtomless μD₀ := isAtomless_comap_subtype hDm
  have hμD_atom : IsAtomless μD := IsAtomless.smul (c := (Fintype.card T' : ℝ≥0∞))
    (ENNReal.natCast_ne_top _)
  let actD : AddAction (Fin r → ℤ) D₀ :=
    { vadd := fundVAdd hYg_inv hD_sub hD_cov
      zero_vadd := fundVAdd_zero hYg_inv hD_sub hD_cov hD_disj
      add_vadd := fundVAdd_add hYg_inv hD_sub hD_cov hD_disj }
  let tOf := fundShift hYg_inv hD_sub hD_cov
  have hactD_meas : @MeasurableConstVAdd (Fin r → ℤ) D₀ actD.toVAdd _ :=
    { measurable_const_vadd := fun w s hs ↦ by
        have hpre : ((fun d : D₀ ↦ @VAdd.vadd _ _ actD.toVAdd w d) ⁻¹' s) =
            ⋃ t : T', {d : D₀ | (w, -t) +ᵥ d.1 ∈ Subtype.val '' s} := by
          ext d
          simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, mem_image, Subtype.exists]
          constructor
          · intro hmem
            obtain ⟨t, ht⟩ := (fundVAdd_eq_iff hYg_inv hD_sub hD_cov hD_disj w d _).mp rfl
            exact ⟨t, _, (@VAdd.vadd _ _ actD.toVAdd w d).2, hmem, ht.symm⟩
          · rintro ⟨t, y, hy, hys, htd⟩
            have heq := (fundVAdd_eq_iff hYg_inv hD_sub hD_cov hD_disj w d ⟨y, hy⟩).mpr
              ⟨t, htd.symm⟩
            change fundVAdd hYg_inv hD_sub hD_cov w d ∈ s
            rw [heq]; exact hys
        change MeasurableSet ((fun d : D₀ ↦ @VAdd.vadd _ _ actD.toVAdd w d) ⁻¹' s)
        rw [hpre]
        exact MeasurableSet.iUnion fun t ↦
          ((measurable_const_vadd (w, -t)).comp measurable_subtype_coe)
            (hembD.measurableSet_image.mpr hs) }
  have hactD_inv : @VAddInvariantMeasure (Fin r → ℤ) D₀ actD.toVAdd _ μD :=
    { measure_preimage_vadd := fun w s hs ↦ by
        let S₀ : Set Y := Subtype.val '' s
        let S_tilde : Set Y := ⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ S₀
        let preS : Set D₀ := (fun d : D₀ ↦ @VAdd.vadd _ _ actD.toVAdd w d) ⁻¹' s
        have hpreSm : MeasurableSet preS := (hactD_meas.measurable_const_vadd w) hs
        have hS₀m : MeasurableSet S₀ := hembD.measurableSet_image.mpr hs
        have hpreS₀m : MeasurableSet (Subtype.val '' preS) := hembD.measurableSet_image.mpr hpreSm
        have hStilde_m : MeasurableSet S_tilde := MeasurableSet.iUnion fun t ↦
          (measurableEmbedding_const_vadd ((0 : Fin r → ℤ), t)).measurableSet_image.mpr hS₀m
        have hbridge : ((fun y : Y ↦ (w, (0 : T')) +ᵥ y) ⁻¹' S_tilde) ∩ Y_good =
            ⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ (Subtype.val '' preS) := by
          ext y; constructor
          · rintro ⟨hyS, hy_good⟩
            rw [← hD_cov] at hy_good
            rcases mem_iUnion.mp hy_good with ⟨u, d₀, hd₀, rfl⟩
            have hwy : (w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), u) +ᵥ d₀) =
                ((0 : Fin r → ℤ), u + tOf w ⟨d₀, hd₀⟩) +ᵥ
                  (@VAdd.vadd _ _ actD.toVAdd w ⟨d₀, hd₀⟩).1 := by
              change (w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), u) +ᵥ d₀) =
                ((0 : Fin r → ℤ), u + tOf w ⟨d₀, hd₀⟩) +ᵥ ((w, -(tOf w ⟨d₀, hd₀⟩)) +ᵥ d₀)
              rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp [add_comm]
            change (w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), u) +ᵥ d₀) ∈ S_tilde at hyS
            rw [hwy] at hyS
            rcases mem_iUnion.mp hyS with ⟨t', d', ⟨d_sub, hd_mem, rfl⟩, heq'⟩
            have hteq : u + tOf w ⟨d₀, hd₀⟩ = t' := by
              by_contra hne
              exact Set.disjoint_left.mp (hD_disj hne)
                ⟨_, (@VAdd.vadd _ _ actD.toVAdd w ⟨d₀, hd₀⟩).2, rfl⟩
                ⟨d_sub.1, d_sub.2, heq'⟩
            have heq_d : (@VAdd.vadd _ _ actD.toVAdd w ⟨d₀, hd₀⟩).1 = d_sub.1 :=
              vadd_left_cancel ((0 : Fin r → ℤ), u + tOf w ⟨d₀, hd₀⟩) (hteq ▸ heq'.symm)
            exact mem_iUnion.mpr ⟨u, d₀, ⟨⟨d₀, hd₀⟩,
              show @VAdd.vadd _ _ actD.toVAdd w ⟨d₀, hd₀⟩ ∈ s from
                (Subtype.ext heq_d).symm ▸ hd_mem, rfl⟩, rfl⟩
          · intro hy
            rcases mem_iUnion.mp hy with ⟨u, _, ⟨d, hd_pre, rfl⟩, rfl⟩
            refine ⟨?_, hYg_inv ((0 : Fin r → ℤ), u) (hD_sub d.2)⟩
            have hwy : (w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), u) +ᵥ d.1) =
                ((0 : Fin r → ℤ), u + tOf w d) +ᵥ (@VAdd.vadd _ _ actD.toVAdd w d).1 := by
              change (w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), u) +ᵥ d.1) =
                ((0 : Fin r → ℤ), u + tOf w d) +ᵥ ((w, -(tOf w d)) +ᵥ d.1)
              rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp [add_comm]
            rw [mem_preimage, hwy]
            exact mem_iUnion.mpr ⟨u +
              tOf w d, _, ⟨@VAdd.vadd _ _ actD.toVAdd w d, hd_pre, rfl⟩, rfl⟩
        calc μD preS
          _ = (Fintype.card T' : ℝ≥0∞) * μY (Subtype.val '' preS) := by
              change (Fintype.card T' : ℝ≥0∞) * μD₀ preS = _; rw [hμD₀_apply hpreSm]
          _ = μY (⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ (Subtype.val '' preS)) :=
              (hμY_sat hpreS₀m (by rintro _ ⟨d, _, rfl⟩; exact d.2)).symm
          _ = μY (((fun y : Y ↦ (w, (0 : T')) +ᵥ y) ⁻¹' S_tilde) ∩ Y_good) := by rw [hbridge]
          _ = μY ((fun y : Y ↦ (w, (0 : T')) +ᵥ y) ⁻¹' S_tilde) := measure_inter_conull hYg_c
          _ = μY S_tilde := (measurePreserving_vadd (w, (0 : T')) μY).measure_preimage
              hStilde_m.nullMeasurableSet
          _ = (Fintype.card T' : ℝ≥0∞) * μY S₀ :=
              hμY_sat hS₀m (by rintro _ ⟨d, _, rfl⟩; exact d.2)
          _ = μD s := by change _ = (Fintype.card T' : ℝ≥0∞) * μD₀ s; rw [hμD₀_apply hs] }
  have hactD_free : ∀ w : Fin r → ℤ, w ≠ 0 →
      μD {d : D₀ | @VAdd.vadd _ _ actD.toVAdd w d = d} = 0 := by
    intro w hw
    have hemp : {d : D₀ | @VAdd.vadd _ _ actD.toVAdd w d = d} = ∅ := by
      ext d; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hfix
      obtain ⟨t, ht⟩ := (fundVAdd_eq_iff hYg_inv hD_sub hD_cov hD_disj w d d).mp hfix
      exact hYg_free (w, -t) (fun h ↦ hw (congrArg Prod.fst h)) d.1 (hD_sub d.2) ht
    rw [hemp, measure_empty]
  let _ : MeasurableSpace.CountablySeparated D₀ := MeasurableSpace.Subtype.countablySeparated
  have hex_B : ∀ k : ℕ, ∃ B : Set D₀, MeasurableSet B ∧
      Pairwise (Disjoint on fun w : cubeBox r (k + 1) ↦
        @VAdd.vadd _ _ actD.toVAdd w.1 '' B) ∧
      μD (⋃ w ∈ cubeBox r (k + 1), @VAdd.vadd _ _ actD.toVAdd w '' B) = ENNReal.ofReal a :=
    fun k ↦ @MeasureTheory.exists_rokhlin_cube_tower_measure_eq r hr D₀ _ _ actD hactD_meas
      μD hμD_prob hμD_atom hactD_inv hactD_free (k + 1) (Nat.succ_pos k) a ha0 ha1
  choose B hBm hBdisj hBmeas using hex_B
  let S : ℕ → Set Y := fun k ↦ ⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ (Subtype.val '' B k)
  refine ⟨S, fun k ↦ ?_, fun k t ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact MeasurableSet.iUnion fun t ↦
      (measurableEmbedding_const_vadd ((0 : Fin r → ℤ), t)).measurableSet_image.mpr
        (hembD.measurableSet_image.mpr (hBm k))
  · ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp only [S, mem_iUnion]
    constructor
    · rintro ⟨s, y', hy', hEq⟩
      refine ⟨t + s, y', hy', ?_⟩
      change ((0 : Fin r → ℤ), t + s) +ᵥ y' = y
      have hEq' : ((0 : Fin r → ℤ), s) +ᵥ y' = ((0 : Fin r → ℤ), -t) +ᵥ y := hEq
      have h1 := congrArg (((0 : Fin r → ℤ), t) +ᵥ ·) hEq'
      rw [← add_vadd, ← add_vadd] at h1
      simpa [Prod.mk_zero_zero] using h1
    · rintro ⟨s, y', hy', hEq⟩
      refine ⟨s - t, y', hy', ?_⟩
      change ((0 : Fin r → ℤ), s - t) +ᵥ y' = ((0 : Fin r → ℤ), -t) +ᵥ y
      have hEq' : ((0 : Fin r → ℤ), s) +ᵥ y' = y := hEq
      have h1 := congrArg (((0 : Fin r → ℤ), -t) +ᵥ ·) hEq'
      rw [← add_vadd] at h1
      simpa [sub_eq_add_neg, add_comm] using h1
  · intro w₁ w₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨s₁, hs₁, heq₁⟩ ⟨s₂, hs₂, heq₂⟩
    rcases mem_iUnion.mp hs₁ with ⟨t₁, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
    rcases mem_iUnion.mp hs₂ with ⟨t₂, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
    dsimp only at heq₁ heq₂
    let d₁ := @VAdd.vadd _ _ actD.toVAdd w₁.1 b₁
    let d₂ := @VAdd.vadd _ _ actD.toVAdd w₂.1 b₂
    have hy1 : y = ((0 : Fin r → ℤ), t₁ + tOf w₁.1 b₁) +ᵥ d₁.1 := by
      rw [← heq₁]
      change (w₁.1, (0 : T')) +ᵥ (((0 : Fin r → ℤ), t₁) +ᵥ b₁.1) =
        ((0 : Fin r → ℤ), t₁ + tOf w₁.1 b₁) +ᵥ ((w₁.1, -(tOf w₁.1 b₁)) +ᵥ b₁.1)
      rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp
    have hy2 : y = ((0 : Fin r → ℤ), t₂ + tOf w₂.1 b₂) +ᵥ d₂.1 := by
      rw [← heq₂]
      change (w₂.1, (0 : T')) +ᵥ (((0 : Fin r → ℤ), t₂) +ᵥ b₂.1) =
        ((0 : Fin r → ℤ), t₂ + tOf w₂.1 b₂) +ᵥ ((w₂.1, -(tOf w₂.1 b₂)) +ᵥ b₂.1)
      rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp
    have ht_eq : t₁ + tOf w₁.1 b₁ = t₂ + tOf w₂.1 b₂ := by
      by_contra hne_t
      exact Set.disjoint_left.mp (hD_disj hne_t) ⟨d₁.1, d₁.2, hy1.symm⟩ ⟨d₂.1, d₂.2, hy2.symm⟩
    have hd_eq : d₁ = d₂ := Subtype.ext (vadd_left_cancel ((0 : Fin r → ℤ), t₁ + tOf w₁.1 b₁)
      (hy1.symm.trans (ht_eq ▸ hy2)))
    exact Set.disjoint_left.mp (hBdisj k hne) ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, hd_eq.symm⟩
  · let T_kD : Set D₀ := ⋃ w ∈ cubeBox r (k + 1), @VAdd.vadd _ _ actD.toVAdd w '' B k
    have hTkDm : MeasurableSet T_kD :=
      let _ : AddAction (Fin r → ℤ) D₀ := actD
      MeasurableSet.biUnion (cubeBox r (k + 1)).countable_toSet fun w _ ↦
        (measurableEmbedding_const_vadd w).measurableSet_image.mpr (hBm k)
    have hunion_eq : (⋃ w ∈ cubeBox r (k + 1), (w, (0 : T')) +ᵥ S k) =
        ⋃ t : T', ((0 : Fin r → ℤ), t) +ᵥ (Subtype.val '' T_kD) := by
      ext y; simp only [S, T_kD, mem_iUnion, mem_vadd_set, mem_image, exists_prop]
      constructor
      · rintro ⟨w, hw, _, ⟨t, _, ⟨b, hb, rfl⟩, rfl⟩, hy⟩
        refine ⟨t + tOf w b, (@VAdd.vadd _ _ actD.toVAdd w b).1,
          ⟨@VAdd.vadd _ _ actD.toVAdd w b, ⟨w, hw, b, hb, rfl⟩, rfl⟩, ?_⟩
        rw [← hy]
        change ((0 : Fin r → ℤ), t + tOf w b) +ᵥ ((w, -(tOf w b)) +ᵥ b.1) =
          (w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), t) +ᵥ b.1)
        rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp [add_comm]
      · rintro ⟨t, _, ⟨d, ⟨w, hw, b, hb, rfl⟩, rfl⟩, hy⟩
        refine ⟨w, hw, ((0 : Fin r → ℤ), t - tOf w b) +ᵥ b.1,
          ⟨t - tOf w b, b.1, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
        rw [← hy]
        change (w, (0 : T')) +ᵥ (((0 : Fin r → ℤ), t - tOf w b) +ᵥ b.1) =
          ((0 : Fin r → ℤ), t) +ᵥ ((w, -(tOf w b)) +ᵥ b.1)
        rw [← add_vadd, ← add_vadd]; congr 1; ext <;> simp [sub_eq_add_neg, add_comm]
    have hTkD_sub : Subtype.val '' T_kD ⊆ D := by rintro _ ⟨d, _, rfl⟩; exact d.2
    rw [hunion_eq, hμY_sat (hembD.measurableSet_image.mpr hTkDm) hTkD_sub, ← hμD₀_apply hTkDm]
    simpa [μD, T_kD] using hBmeas k

/-- Saturated quotient Rokhlin tower construction without essential freeness: for an ergodic
measure-preserving `Fin n → ℤ`-action on a countably separated atomless probability space `(X, μ)`
and `a ∈ (0, 1)`, constructs a full-measure invariant measurable set `X₀ ⊆ X`, rank `r ≥ 1`, finite
abelian group `T'`, quotient equivalence `eG : ((Fin n → ℤ) ⧸ K) ≃+ (Fin r → ℤ) × T'`, a
measure-preserving `(Fin r → ℤ) × T'`-action on `{x : X // x ∈ X₀}` compatible with `eG`, and a
sequence of measurable `T'`-invariant sets `S k` whose `cubeBox r (k + 1)`-translates are pairwise
disjoint and cover exact measure `ENNReal.ofReal a`. -/
theorem exists_quotient_saturated_rokhlin_tower {n : ℕ} {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ] {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ (X₀ : Set X) (_ : MeasurableSet X₀) (_ : μ X₀ᶜ = 0)
      (hX₀_inv : ∀ (z : Fin n → ℤ) {x : X}, x ∈ X₀ → z +ᵥ x ∈ X₀)
      (r : ℕ) (_ : 1 ≤ r) (T' : Type) (_ : AddCommGroup T') (_ : Finite T')
      (K : AddSubgroup (Fin n → ℤ)) (eG : ((Fin n → ℤ) ⧸ K) ≃+ (Fin r → ℤ) × T')
      (act : AddAction ((Fin r → ℤ) × T') {x : X // x ∈ X₀}),
      @MeasurableConstVAdd ((Fin r → ℤ) × T') {x : X // x ∈ X₀} act.toVAdd _ ∧
      @VAddInvariantMeasure ((Fin r → ℤ) × T') {x : X // x ∈ X₀} act.toVAdd _
        (μ.comap Subtype.val) ∧
      (∀ (z : Fin n → ℤ) (y : {x : X // x ∈ X₀}),
        @VAdd.vadd _ _ act.toVAdd (eG (QuotientAddGroup.mk z)) y = ⟨z +ᵥ y.1, hX₀_inv z y.2⟩) ∧
      ∃ S : ℕ → Set {x : X // x ∈ X₀},
        (∀ k, MeasurableSet (S k)) ∧
        (∀ k (t : T'), @VAdd.vadd _ _ act.toVAdd ((0 : Fin r → ℤ), t) '' S k = S k) ∧
        (∀ k, Pairwise (Disjoint on fun w : cubeBox r (k + 1) ↦
          @VAdd.vadd _ _ act.toVAdd (w.1, (0 : T')) '' S k)) ∧
        (∀ k, (μ.comap Subtype.val)
          (⋃ w ∈ cubeBox r (k + 1), @VAdd.vadd _ _ act.toVAdd (w, (0 : T')) '' S k) =
          ENNReal.ofReal a) := by
  classical
  let K := stabilizerKernel n μ
  let X₀ : Set X := ⋂ z : K, {x : X | z.1 +ᵥ x = x}
  have hX₀m : MeasurableSet X₀ := MeasurableSet.iInter fun z ↦
    measurableSet_fixSet_of_countablySeparated z.1
  have hX₀c : μ X₀ᶜ = 0 := by
    have hcompl : X₀ᶜ = ⋃ z : K, {x : X | z.1 +ᵥ x = x}ᶜ := by ext x; simp [X₀]
    rw [hcompl]
    exact measure_iUnion_null fun z ↦ (prob_compl_eq_zero_iff
      (measurableSet_fixSet_of_countablySeparated (X := X) z.1)).mpr z.2
  have hX₀_fix : ∀ z ∈ K, ∀ x ∈ X₀, z +ᵥ x = x := fun z hz x hx ↦
    mem_iInter.mp hx ⟨z, hz⟩
  have hX₀_inv : ∀ (z : Fin n → ℤ) {x : X}, x ∈ X₀ → z +ᵥ x ∈ X₀ := fun z x hx ↦
    mem_iInter.mpr fun w ↦ by
      change w.1 +ᵥ (z +ᵥ x) = z +ᵥ x
      rw [← add_vadd, add_comm w.1 z, add_vadd, hX₀_fix w.1 w.2 x hx]
  let Y := {x : X // x ∈ X₀}
  let hemb := MeasurableEmbedding.subtype_coe hX₀m
  let μY : Measure Y := μ.comap Subtype.val
  have hμY_apply : ∀ {s : Set Y}, MeasurableSet s → μY s = μ (Subtype.val '' s) := fun hs ↦
    Measure.comap_apply _ Subtype.val_injective (fun _ h ↦ hemb.measurableSet_image.mpr h) μ hs
  have hμY_prob : IsProbabilityMeasure μY := ⟨by
    rw [hμY_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact (prob_compl_eq_zero_iff hX₀m).mp hX₀c⟩
  have hμY_atom : IsAtomless μY := isAtomless_comap_subtype hX₀m
  let G := (Fin n → ℤ) ⧸ K
  have hG_fg : Group.FG (Multiplicative G) := by
    have hfgZ : AddGroup.FG (Fin n → ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
    have hfgMZ : Group.FG (Multiplicative (Fin n → ℤ)) := AddGroup.fg_iff_mul_fg.mp hfgZ
    exact Group.fg_of_surjective
      (f := AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' K))
      (QuotientAddGroup.mk'_surjective K)
  obtain ⟨r, T, _, hFT, ⟨ψ⟩⟩ := CommGroup.exists_mulEquiv_free_prod_finite_of_fg (Multiplicative G)
  let T' := Additive T
  let _ : Finite T' := Finite.of_equiv T Additive.ofMul
  let eG : G ≃+ (Fin r → ℤ) × T' :=
    { toFun := fun g ↦ (fun i ↦ Multiplicative.toAdd ((ψ (Multiplicative.ofAdd g)).1 i),
        Additive.ofMul (ψ (Multiplicative.ofAdd g)).2)
      invFun := fun p ↦ Multiplicative.toAdd (ψ.symm (fun i ↦ Multiplicative.ofAdd (p.1 i),
        Additive.toMul p.2))
      left_inv := fun g ↦ by simp
      right_inv := fun ⟨w, t⟩ ↦ by ext <;> simp
      map_add' := fun g₁ g₂ ↦ by
        ext i
        · simp [map_mul]
        · change Additive.ofMul (ψ (Multiplicative.ofAdd g₁ * Multiplicative.ofAdd g₂)).2 =
            Additive.ofMul (ψ (Multiplicative.ofAdd g₁)).2 +
              Additive.ofMul (ψ (Multiplicative.ofAdd g₂)).2
          rw [map_mul]; rfl }
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    exact one_le_rank_of_finite_quotient_false hX₀m hX₀c hX₀_fix
      (Finite.of_injective eG eG.injective)
  let actQ : AddAction G Y :=
    { vadd := fun g y ↦ Quotient.liftOn' g (fun z ↦ ⟨z +ᵥ y.1, hX₀_inv z y.2⟩)
        fun z₁ z₂ hrel ↦ by
          have hmem : -z₁ + z₂ ∈ K := (QuotientAddGroup.leftRel_apply).mp hrel
          ext1; calc z₁ +ᵥ y.1 = z₁ +ᵥ ((-z₁ + z₂) +ᵥ y.1) := by rw [hX₀_fix _ hmem y.1 y.2]
            _ = z₂ +ᵥ y.1 := by rw [← add_vadd, add_neg_cancel_left]
      zero_vadd := fun y ↦ by ext1; exact zero_vadd _ _
      add_vadd := fun g₁ g₂ y ↦ Quotient.inductionOn₂' g₁ g₂ fun z₁ z₂ ↦ by
        ext1; exact add_vadd z₁ z₂ y.1 }
  let act : AddAction ((Fin r → ℤ) × T') Y :=
    { vadd := fun p y ↦ @VAdd.vadd _ _ actQ.toVAdd (eG.symm p) y
      zero_vadd := fun y ↦ by
        change @VAdd.vadd _ _ actQ.toVAdd (eG.symm 0) y = y
        rw [map_zero]; exact actQ.zero_vadd y
      add_vadd := fun p₁ p₂ y ↦ by
        change @VAdd.vadd _ _ actQ.toVAdd (eG.symm (p₁ + p₂)) y =
          @VAdd.vadd _ _ actQ.toVAdd (eG.symm p₁) (@VAdd.vadd _ _ actQ.toVAdd (eG.symm p₂) y)
        rw [map_add]; exact actQ.add_vadd _ _ y }
  have hact_rep : ∀ (p : (Fin r → ℤ) × T') (z : Fin n → ℤ),
      QuotientAddGroup.mk z = eG.symm p →
      ∀ y : Y, @VAdd.vadd _ _ act.toVAdd p y = ⟨z +ᵥ y.1, hX₀_inv z y.2⟩ := fun p z hz y ↦ by
    change @VAdd.vadd _ _ actQ.toVAdd (eG.symm p) y = _
    rw [← hz]; rfl
  have hact_meas : @MeasurableConstVAdd ((Fin r → ℤ) × T') Y act.toVAdd _ :=
    { measurable_const_vadd := fun p ↦ by
        obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective K (eG.symm p)
        have hfun : (fun y : Y ↦ @VAdd.vadd _ _ act.toVAdd p y) =
            fun y : Y ↦ ⟨z +ᵥ y.1, hX₀_inv z y.2⟩ := funext (hact_rep p z hz)
        change Measurable (fun y : Y ↦ @VAdd.vadd _ _ act.toVAdd p y)
        rw [hfun]
        exact ((measurable_const_vadd z).comp measurable_subtype_coe).subtype_mk }
  have hact_inv : @VAddInvariantMeasure ((Fin r → ℤ) × T') Y act.toVAdd _ μY :=
    { measure_preimage_vadd := fun p s hs ↦ by
        obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective K (eG.symm p)
        have hmpre : MeasurableSet ((fun y : Y ↦ @VAdd.vadd _ _ act.toVAdd p y) ⁻¹' s) :=
          (hact_meas.measurable_const_vadd p) hs
        change μY ((fun y : Y ↦ @VAdd.vadd _ _ act.toVAdd p y) ⁻¹' s) = μY s
        rw [hμY_apply hmpre, hμY_apply hs]
        have himg : Subtype.val '' ((fun y : Y ↦ @VAdd.vadd _ _ act.toVAdd p y) ⁻¹' s) =
            X₀ ∩ ((fun x : X ↦ z +ᵥ x) ⁻¹' (Subtype.val '' s)) := by
          ext x; simp only [mem_image, mem_preimage, Subtype.exists, mem_inter_iff]
          constructor
          · rintro ⟨a, ha, hmem, rfl⟩
            refine ⟨ha, ⟨z +ᵥ a, hX₀_inv z ha, ?_, rfl⟩⟩
            rwa [← hact_rep p z hz ⟨a, ha⟩]
          · rintro ⟨hx, y, hy, hmem, hy_eq⟩
            refine ⟨x, hx, ?_, rfl⟩
            rwa [hact_rep p z hz ⟨x, hx⟩, show (⟨z +ᵥ x, hX₀_inv z hx⟩ : Y) = ⟨y, hy⟩ from
              Subtype.ext hy_eq.symm]
        rw [himg, Set.inter_comm X₀ _, measure_inter_conull hX₀c]
        exact (measurePreserving_vadd z μ).measure_preimage
          (hemb.measurableSet_image.mpr hs).nullMeasurableSet }
  have hact_free : ∀ p : (Fin r → ℤ) × T', p ≠ 0 →
      μY {y : Y | @VAdd.vadd _ _ act.toVAdd p y = y} = 0 := fun p hp ↦ by
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective K (eG.symm p)
    have hzk : z ∉ K := fun hmem ↦ hp <| by
      have hz0 : eG.symm p = 0 := hz ▸ (QuotientAddGroup.eq_zero_iff z).mpr hmem
      simpa using congrArg eG hz0
    have hsub : Subtype.val '' {y : Y | @VAdd.vadd _ _ act.toVAdd p y = y} ⊆
        {x : X | z +ᵥ x = x} := by
      rintro x ⟨y, hy, rfl⟩
      have h1 : @VAdd.vadd _ _ act.toVAdd p y = y := hy
      rw [hact_rep p z hz y] at h1
      exact congrArg Subtype.val h1
    have hfixm : MeasurableSet {y : Y | @VAdd.vadd _ _ act.toVAdd p y = y} := by
      have heq : {y : Y | @VAdd.vadd _ _ act.toVAdd p y = y} =
          Subtype.val ⁻¹' {x : X | z +ᵥ x = x} := by
        ext y; simp only [mem_ofPred_eq, mem_preimage]
        rw [hact_rep p z hz y]
        exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
      rw [heq]
      exact (measurableSet_fixSet_of_countablySeparated z).preimage measurable_subtype_coe
    rw [hμY_apply hfixm]
    exact measure_mono_null hsub ((measure_fixSet_zero_or_one (μ := μ) z).resolve_right hzk)
  let _ : MeasurableSpace.CountablySeparated Y := MeasurableSpace.Subtype.countablySeparated
  obtain ⟨Y_good, D, hYg_m, hYg_c, hYg_inv, hYg_free, hDm, hD_sub, hD_cov, hD_disj⟩ :=
    @exists_fundamentalDomain_of_free_prod_finite r T' Y _ _ _ _ act hact_meas μY hact_free
  obtain ⟨S, hSm, hS_T, hS_disj, hS_meas⟩ :=
    @exists_rokhlin_saturated_tower_seq r hr_pos T' Y _ _ _ _ act hact_meas μY hμY_prob hμY_atom
      hact_inv Y_good D hYg_m hYg_c hYg_inv hYg_free hDm hD_sub hD_cov hD_disj a ha0 ha1
  refine ⟨X₀, hX₀m, hX₀c, hX₀_inv, r, hr_pos, T', inferInstance, inferInstance, K, eG, act,
    hact_meas, hact_inv, fun z y ↦ hact_rep _ z (eG.symm_apply_apply _).symm y, S, hSm, hS_T,
    hS_disj, hS_meas⟩

end

end Papers.arxiv_2508_00463
