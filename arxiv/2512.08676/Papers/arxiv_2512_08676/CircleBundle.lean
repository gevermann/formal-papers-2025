module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.CircleRaimi
public import Papers.arxiv_2512_08676.CircleDisintegration

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Circle Raimi Theorem and General Circle-Bundle Lifting

This module presents the paper-level statements for the circle Raimi theorem on
$C = \mathbb{R}/\mathbb{Z}$ (`AddCircle (1 : ℝ)`), the lifted circle-bundle partition, and the
general circle-bundle lifting theorem, together with a self-contained counterexample showing why
bimeasurability of the trivialization $\Phi$ cannot be weakened to mere measurability and
bijectivity.

All declarations are proved in Lean under standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `PaperLib.MeasureTheory.Group.CircleRaimi` and
`Papers.arxiv_2512_08676.CircleDisintegration`.

## Main declarations

- `Papers.arxiv_2512_08676.kkt_circle_raimi`: circle Raimi theorem on `AddCircle (1 : ℝ)` for
  `r, t ≥ 2` with respect to normalized Haar measure and translation.
- `Papers.arxiv_2512_08676.circleBundleLiftPartition`,
  `Papers.arxiv_2512_08676.circleBundleLiftPartition_def`,
  `Papers.arxiv_2512_08676.mem_circleBundleLiftPartition_iff`: lifted `r`-partition on `X`
  absorbing the exceptional set `N` into piece `0`.
- `Papers.arxiv_2512_08676.isMeasurableFinPartition_circleBundleLiftPartition`: measurable
  finite partition lifting along `Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N}`.
- `Papers.arxiv_2512_08676.general_circle_bundle_raimi`: circle-bundle lifting theorem for
  Raimi partitions along an equivariant measurable equivalence
  `Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}`.
- `Papers.arxiv_2512_08676.general_circle_bundle_raimi_of_equivariant`: existence of Raimi
  `r`-partitions (`1 ≤ r`) on any probability space with a measure-preserving
  `AddCircle (1 : ℝ)`-action and almost-everywhere equivariant measurable trivialization.
- `Papers.arxiv_2512_08676.not_measurable_raimi_lift_of_measurable_bijection`: counterexample
  showing that replacing `AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}` by a merely measurable
  bijection fails measurability of the lifted partition on `AddCircle (1 : ℝ)` with the doubling
  coarse `σ`-algebra
  `MeasurableSpace.comap (fun θ : AddCircle (1 : ℝ) ↦ (2 : ℕ) • θ) inferInstance`, even when
  the action satisfies the group laws, is jointly measurable, and is measure-preserving.

## Source correspondence

- `\label{thm:KKT-circle}` (`Raimi_s_theorem__1_.tex`,
  Section 1): `Papers.arxiv_2512_08676.kkt_circle_raimi`.
- `\label{thm:general-circle-bundle}` (`Raimi_s_theorem__1_.tex`,
  Section 2): `Papers.arxiv_2512_08676.circleBundleLiftPartition`,
  `Papers.arxiv_2512_08676.isMeasurableFinPartition_circleBundleLiftPartition`,
  `Papers.arxiv_2512_08676.general_circle_bundle_raimi`,
  `Papers.arxiv_2512_08676.general_circle_bundle_raimi_of_equivariant`, and
  `Papers.arxiv_2512_08676.not_measurable_raimi_lift_of_measurable_bijection`.

## Formalization Notes

- **Statement discrepancy 1 (bimeasurability of $\Phi$ in `\label{thm:general-circle-bundle}`)**:
  the paper states $\Phi : C \times Y \to X \setminus N$ as a measurable bijection rather than a
  bimeasurable bijection (`AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}`). Without measurability of
  $\Phi^{-1}$, forward images $\Phi(E_i^C \times Y)$ of Borel sets on $C$ need not be measurable
  in $X$, even when the action satisfies the group laws, is jointly measurable and
  measure-preserving, $\Phi$ is equivariant, and product disintegration holds. Theorem
  `Papers.arxiv_2512_08676.not_measurable_raimi_lift_of_measurable_bijection` exhibits a
  witness where the lifted partition fails to be measurable, while
  `Papers.arxiv_2512_08676.general_circle_bundle_raimi` repairs the statement via
  `Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}`.
- **Formalization note (automatic probability normalization)**: in
  `\label{thm:general-circle-bundle}`, $(X, \mu)$ is assumed to be a probability space,
  $\mu(N) = 0$, and $R_\alpha$ is assumed measure-preserving. Because product disintegration
  against `[IsProbabilityMeasure ν]` and `AddCircle.haarAddCircle` already yields
  `μ Set.univ = 1` (`Papers.arxiv_2512_08676.isProbabilityMeasure_of_circleBundle_disint`),
  `[IsProbabilityMeasure μ]`, `μ N = 0`, and measure preservation are omitted in
  `Papers.arxiv_2512_08676.general_circle_bundle_raimi`, whereas
  `Papers.arxiv_2512_08676.general_circle_bundle_raimi_of_equivariant` derives product
  disintegration from them.
-/

public section

namespace Papers.arxiv_2512_08676

open Function MeasureTheory Set PaperLib.MeasureTheory
open scoped ENNReal MeasureTheory Pointwise

/-- **Circle Raimi Theorem** (Kang--Koh--Tran): for any integers `r ≥ 2` and `t ≥ 2`, there exists
a measurable finite `r`-partition `E` of `AddCircle (1 : ℝ)` such that for every `t`-element
measurable cover `F` of `AddCircle (1 : ℝ)`, there exist `m₀ : Fin t` and `θ₀ : AddCircle (1 : ℝ)`
whose translate `(fun θ ↦ θ + θ₀) '' F m₀` meets every piece `E i` in strictly positive
normalized Haar measure. -/
theorem kkt_circle_raimi {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ E : Fin r → Set (AddCircle (1 : ℝ)),
      IsMeasurableFinPartition E ∧
      ∀ F : Fin t → Set (AddCircle (1 : ℝ)),
        (∀ m, MeasurableSet (F m)) →
        (Set.univ ⊆ ⋃ m, F m) →
        ∃ (m₀ : Fin t) (θ₀ : AddCircle (1 : ℝ)),
          ∀ i, 0 < (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
            ((fun θ ↦ θ + θ₀) '' F m₀ ∩ E i) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h_raimi := isRaimiPartition_circleRaimiSet (T := 1) (le_trans (by decide : 1 ≤ 2) hr)
  refine ⟨circleRaimiSet 1 r, h_raimi.isMeasurableFinPartition, fun F hF_meas hF_cov ↦ ?_⟩
  obtain ⟨m₀, θ₀, hpos⟩ :=
    h_raimi.exists_image_inter_pos (le_trans (by decide : 1 ≤ 2) ht) F hF_meas hF_cov
  refine ⟨m₀, θ₀, fun i ↦ ?_⟩
  have himg : (fun θ : AddCircle (1 : ℝ) ↦ θ + θ₀) '' F m₀ =
      (fun x : AddCircle (1 : ℝ) ↦ θ₀ +ᵥ x) '' F m₀ := by
    ext θ
    simp [vadd_eq_add, add_comm]
  rw [himg]
  exact hpos i

/-- Lift an `r`-tuple `EC : Fin r → Set (AddCircle T)` along a measurable trivialization
`Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N}` by absorbing the exceptional set `N` into piece `0`. -/
def circleBundleLiftPartition {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : ℝ} (N : Set X) (Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N})
    {r : ℕ} (EC : Fin r → Set (AddCircle T)) (i : Fin r) : Set X :=
  if i.val = 0 then
    Subtype.val '' (Φ '' (EC i ×ˢ Set.univ)) ∪ N
  else
    Subtype.val '' (Φ '' (EC i ×ˢ Set.univ))

/-- Equational unfolding of `circleBundleLiftPartition`. -/
theorem circleBundleLiftPartition_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : ℝ} (N : Set X) (Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N})
    {r : ℕ} (EC : Fin r → Set (AddCircle T)) (i : Fin r) :
    circleBundleLiftPartition N Φ EC i =
      if i.val = 0 then
        Subtype.val '' (Φ '' (EC i ×ˢ Set.univ)) ∪ N
      else
        Subtype.val '' (Φ '' (EC i ×ˢ Set.univ)) := by
  with_unfolding_all rfl

/-- Membership characterization for `circleBundleLiftPartition`. -/
@[simp, grind =]
theorem mem_circleBundleLiftPartition_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : ℝ} {N : Set X} {Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N}}
    {r : ℕ} {EC : Fin r → Set (AddCircle T)} {i : Fin r} {x : X} :
    x ∈ circleBundleLiftPartition N Φ EC i ↔
      (∃ θ ∈ EC i, ∃ y : Y, (Φ (θ, y) : X) = x) ∨ (i.val = 0 ∧ x ∈ N) := by
  rw [circleBundleLiftPartition_def]
  split_ifs with hi
  · simp only [Set.mem_union, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Prod.exists,
      hi, true_and]
    refine or_congr_left ?_
    exact ⟨fun ⟨_, ⟨θ, y, hθ, rfl⟩, h⟩ ↦ ⟨θ, hθ, y, h⟩,
      fun ⟨θ, hθ, y, h⟩ ↦ ⟨Φ (θ, y), ⟨θ, y, hθ, rfl⟩, h⟩⟩
  · simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Prod.exists, hi, false_and,
      or_false]
    exact ⟨fun ⟨_, ⟨θ, y, hθ, rfl⟩, h⟩ ↦ ⟨θ, hθ, y, h⟩,
      fun ⟨θ, hθ, y, h⟩ ↦ ⟨Φ (θ, y), ⟨θ, y, hθ, rfl⟩, h⟩⟩

/-- Lifting any measurable finite partition `EC` of `AddCircle T` along a measurable equivalence
`Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N}` (for measurable `N`) yields a measurable finite
partition of `X`. -/
theorem isMeasurableFinPartition_circleBundleLiftPartition {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {T : ℝ} {N : Set X} (hN_meas : MeasurableSet N)
    (Φ : AddCircle T × Y ≃ᵐ {x : X // x ∉ N}) {r : ℕ} {EC : Fin r → Set (AddCircle T)}
    (hEC : IsMeasurableFinPartition EC) :
    IsMeasurableFinPartition (circleBundleLiftPartition N Φ EC) := by
  have hemb_sub := MeasurableEmbedding.subtype_coe hN_meas.compl
  have hemb_Φ := Φ.measurableEmbedding
  rw [isMeasurableFinPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hbase : MeasurableSet (Subtype.val '' (Φ '' (EC i ×ˢ Set.univ))) :=
      hemb_sub.measurableSet_image.mpr
        (hemb_Φ.measurableSet_image.mpr ((hEC.measurableSet i).prod MeasurableSet.univ))
    rw [circleBundleLiftPartition_def]
    split_ifs
    · exact hbase.union hN_meas
    · exact hbase
  · intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_circleBundleLiftPartition_iff] at hx₁ hx₂
    rcases hx₁ with ⟨θ₁, hθ₁, y₁, rfl⟩ | ⟨hi₁, hxN⟩
    · rcases hx₂ with ⟨θ₂, hθ₂, y₂, heq⟩ | ⟨_, hxN⟩
      · have hpair : (θ₁, y₁) = (θ₂, y₂) := Φ.injective (Subtype.ext heq.symm)
        have hθ_eq : θ₁ = θ₂ := congrArg Prod.fst hpair
        exact Set.disjoint_left.mp (hEC.disjoint hne) hθ₁ (hθ_eq ▸ hθ₂)
      · exact (Φ (θ₁, y₁)).2 hxN
    · rcases hx₂ with ⟨θ₂, _, y₂, rfl⟩ | ⟨hi₂, _⟩
      · exact (Φ (θ₂, y₂)).2 hxN
      · exact hne (Fin.ext (hi₁.trans hi₂.symm))
  · have hr_pos : 0 < r := hEC.pos_of_nonempty
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxN : x ∈ N
    · exact ⟨⟨0, hr_pos⟩, mem_circleBundleLiftPartition_iff.mpr (Or.inr ⟨rfl, hxN⟩)⟩
    · obtain ⟨⟨θ, y⟩, hΦ⟩ := Φ.surjective ⟨x, hxN⟩
      have hθ_univ : θ ∈ ⋃ i, EC i := by
        rw [hEC.iUnion_eq]
        exact Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hθ_univ
      refine ⟨i, mem_circleBundleLiftPartition_iff.mpr (Or.inl ⟨θ, hi, y, ?_⟩)⟩
      exact congrArg Subtype.val hΦ

private lemma image_action_eq_preimage_neg {X G : Type*} [AddGroup G] {R : G → X → X}
    (hR_zero : ∀ x, R 0 x = x) (hR_add : ∀ α β x, R (α + β) x = R α (R β x))
    (α : G) (S : Set X) :
    R α '' S = R (-α) ⁻¹' S := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨R (-α) x, hx, ?_⟩⟩
  · rw [← hyx, ← hR_add, neg_add_cancel, hR_zero]
    exact hy
  · rw [← hR_add, add_neg_cancel, hR_zero]

/-- **General Circle-Bundle Lifting Theorem**: given a measure space `(X, μ)`, a probability space
`(Y, ν)`, a measurable `AddCircle (1 : ℝ)`-action `R` on `X`, a measurable set `N ⊆ X`, an
equivariant measurable equivalence `Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}` satisfying
product disintegration against `AddCircle.haarAddCircle` and `ν` (which automatically forces `μ`
to be a probability measure by `isProbabilityMeasure_of_circleBundle_disint`), and a Raimi
`r`-partition `EC` of `AddCircle (1 : ℝ)` under translation, the lifted partition
`circleBundleLiftPartition N Φ EC` is a Raimi `r`-partition of `(X, μ)` with respect to `R`. -/
theorem general_circle_bundle_raimi {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
    (R : AddCircle (1 : ℝ) → X → X)
    (hR_zero : ∀ x, R 0 x = x) (hR_add : ∀ α β x, R (α + β) x = R α (R β x))
    (hR_meas : ∀ α, Measurable (R α))
    {N : Set X} (hN_meas : MeasurableSet N)
    (Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N})
    (h_equiv : ∀ θ α y, (Φ (θ + α, y) : X) = R α (Φ (θ, y)))
    (h_disint : ∀ f : X → ℝ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
      ∫ x, f x ∂μ =
        ∫ θ, ∫ y, f (Φ (θ, y)) ∂ν ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))
    {r : ℕ} {EC : Fin r → Set (AddCircle (1 : ℝ))}
    (hEC : IsRaimiPartition (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
      (fun (θ : AddCircle (1 : ℝ)) x ↦ θ +ᵥ x) EC) :
    IsRaimiPartition μ R (circleBundleLiftPartition N Φ EC) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hpart := isMeasurableFinPartition_circleBundleLiftPartition hN_meas Φ
    hEC.isMeasurableFinPartition
  rw [isRaimiPartition_iff]
  refine ⟨hpart, fun t ht F hF_meas hF_cov ↦ ?_⟩
  have hmeas_Φval : Measurable (fun p : AddCircle (1 : ℝ) × Y ↦ (Φ p : X)) :=
    measurable_subtype_coe.comp Φ.measurable
  let Ftilde : Fin t → Set (AddCircle (1 : ℝ) × Y) := fun m ↦ (fun p ↦ (Φ p : X)) ⁻¹' F m
  have hFt_meas : ∀ m, MeasurableSet (Ftilde m) := fun m ↦ hmeas_Φval (hF_meas m)
  let G : Fin t → Set (AddCircle (1 : ℝ)) :=
    fun m ↦ {θ : AddCircle (1 : ℝ) | 0 < ν (Prod.mk θ ⁻¹' Ftilde m)}
  have hG_meas : ∀ m, MeasurableSet (G m) := fun m ↦
    measurableSet_Ioi.preimage (measurable_measure_prodMk_left (hFt_meas m))
  have hG_cov : (Set.univ : Set (AddCircle (1 : ℝ))) ⊆ ⋃ m, G m := by
    intro θ _
    rw [Set.mem_iUnion]
    by_contra! hzero
    have hslice_cov : (Set.univ : Set Y) ⊆ ⋃ m, Prod.mk θ ⁻¹' Ftilde m := by
      intro y _
      have hmem : (Φ (θ, y) : X) ∈ ⋃ m, F m := hF_cov (Set.mem_univ _)
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨m, hm⟩
    have huniv_le : ν Set.univ ≤ 0 := calc
      ν Set.univ ≤ ν (⋃ m, Prod.mk θ ⁻¹' Ftilde m) := measure_mono hslice_cov
      _ ≤ ∑ m : Fin t, ν (Prod.mk θ ⁻¹' Ftilde m) := measure_iUnion_fintype_le ν _
      _ = 0 := Finset.sum_eq_zero fun m _ ↦ nonpos_iff_eq_zero.mp (not_lt.mp (hzero m))
    rw [measure_univ] at huniv_le
    exact zero_lt_one.not_ge huniv_le
  obtain ⟨m₀, α₀, hα₀⟩ := hEC.exists_image_inter_pos ht G hG_meas hG_cov
  refine ⟨m₀, α₀, fun i ↦ ?_⟩
  let S : Set X := R α₀ '' F m₀ ∩ circleBundleLiftPartition N Φ EC i
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.inter ?_ (hpart.measurableSet i)
    rw [image_action_eq_preimage_neg hR_zero hR_add]
    exact hR_meas (-α₀) (hF_meas m₀)
  let f : X → ℝ := S.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hS_meas
  have hf_bdd : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [f, hx]
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [f, hx]
  have hint_prod :
      Integrable (fun p : AddCircle (1 : ℝ) × Y ↦ f (Φ p))
        ((@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩).prod ν) :=
    Integrable.of_bound (hf_meas.comp hmeas_Φval).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ hf_bdd (Φ p))
  let g : AddCircle (1 : ℝ) → ℝ := fun θ ↦ ∫ y, f (Φ (θ, y)) ∂ν
  have hg_int : Integrable g (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
    hint_prod.integral_prod_left
  have hg_nonneg : 0 ≤ g := fun θ ↦ integral_nonneg fun y ↦ hf_nonneg (Φ (θ, y))
  have hK_sub :
      (fun x : AddCircle (1 : ℝ) ↦ α₀ +ᵥ x) '' G m₀ ∩ EC i ⊆ Function.support g := by
    rintro θ ⟨⟨θ₀, hθ₀, rfl⟩, hθ_EC⟩
    rw [Function.mem_support]
    have hB_meas : MeasurableSet (Prod.mk θ₀ ⁻¹' Ftilde m₀) :=
      measurable_prodMk_left (hFt_meas m₀)
    have hB_pos : 0 < ν (Prod.mk θ₀ ⁻¹' Ftilde m₀) := hθ₀
    have hle_ind :
        (Prod.mk θ₀ ⁻¹' Ftilde m₀).indicator (1 : Y → ℝ) ≤
          fun y : Y ↦ f (Φ (α₀ +ᵥ θ₀, y)) := by
      intro y
      by_cases hy : y ∈ Prod.mk θ₀ ⁻¹' Ftilde m₀
      · rw [Set.indicator_of_mem hy]
        have hxS : (Φ (α₀ +ᵥ θ₀, y) : X) ∈ S := by
          refine ⟨?_,
            mem_circleBundleLiftPartition_iff.mpr (Or.inl ⟨α₀ +ᵥ θ₀, hθ_EC, y, rfl⟩)⟩
          rw [vadd_eq_add, add_comm, h_equiv θ₀ α₀ y]
          exact ⟨(Φ (θ₀, y) : X), hy, rfl⟩
        dsimp only [f]
        rw [Set.indicator_of_mem hxS]
        exact le_rfl
      · rw [Set.indicator_of_notMem hy]
        exact hf_nonneg _
    have hint_slice : Integrable (fun y : Y ↦ f (Φ (α₀ +ᵥ θ₀, y))) ν :=
      Integrable.of_bound
        (hf_meas.comp (hmeas_Φval.comp measurable_prodMk_left)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ hf_bdd _)
    have hint_ind :
        Integrable ((Prod.mk θ₀ ⁻¹' Ftilde m₀).indicator (1 : Y → ℝ)) ν :=
      (integrable_indicator_iff hB_meas).mpr (integrableOn_const (measure_ne_top ν _))
    have hmono := integral_mono hint_ind hint_slice hle_ind
    rw [integral_indicator_one hB_meas, Measure.real] at hmono
    have htoReal_pos : 0 < (ν (Prod.mk θ₀ ⁻¹' Ftilde m₀)).toReal :=
      ENNReal.toReal_pos hB_pos.ne' (measure_ne_top ν _)
    exact (htoReal_pos.trans_le hmono).ne'
  have hsupp_pos :
      0 < (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (Function.support g) :=
    (hα₀ i).trans_le (measure_mono hK_sub)
  have hg_pos : 0 < ∫ θ, g θ ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
    (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr hsupp_pos
  have hf_int_eq : ∫ x, f x ∂μ = (μ S).toReal := by
    dsimp only [f]
    rw [integral_indicator_one hS_meas, Measure.real]
  have hS_toReal_pos : 0 < (μ S).toReal := by
    rw [← hf_int_eq, h_disint f hf_meas ⟨1, hf_bdd⟩]
    exact hg_pos
  by_contra! hS_zero
  have heq0 : μ S = 0 := nonpos_iff_eq_zero.mp hS_zero
  rw [heq0, ENNReal.toReal_zero] at hS_toReal_pos
  exact lt_irrefl 0 hS_toReal_pos

/-- **Existence of Raimi Partitions via Equivariant Circle-Bundle Trivialization**: if `(X, μ)` is
a probability space equipped with a measure-preserving `AddCircle (1 : ℝ)`-action `R` and an
equivariant measurable equivalence `Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}` outside a
measurable `μ`-null set `N`, then `(X, μ)` admits a Raimi `r`-partition with respect to `R` for
every integer `r ≥ 1`. -/
theorem general_circle_bundle_raimi_of_equivariant {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (R : AddCircle (1 : ℝ) → X → X)
    (hR_zero : ∀ x, R 0 x = x) (hR_add : ∀ α β x, R (α + β) x = R α (R β x))
    (hR_mp : ∀ α, MeasurePreserving (R α) μ μ)
    {N : Set X} (hN_meas : MeasurableSet N) (hN_zero : μ N = 0)
    (Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N})
    (h_equiv : ∀ θ α y, (Φ (θ + α, y) : X) = R α (Φ (θ, y)))
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ E : Fin r → Set X, IsRaimiPartition μ R E := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨hprob_ν, h_disint⟩ :=
    integral_eq_haarAddCircle_prod_of_equivariant μ R hR_mp hN_meas hN_zero Φ h_equiv
  have : IsProbabilityMeasure ((μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm)) := hprob_ν
  exact ⟨circleBundleLiftPartition N Φ (circleRaimiSet 1 r),
    general_circle_bundle_raimi μ ((μ.comap Subtype.val).map (Prod.snd ∘ Φ.symm)) R hR_zero
      hR_add (fun α ↦ (hR_mp α).measurable) hN_meas Φ h_equiv h_disint
      (isRaimiPartition_circleRaimiSet (T := 1) hr)⟩

private lemma injOn_coe_Ico : Set.InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Set.Ico 0 (0 + (1 : ℝ)) := by simpa using hx
  have hy' : y ∈ Set.Ico 0 (0 + (1 : ℝ)) := by simpa using hy
  have heq :
      (AddCircle.equivIco (1 : ℝ) 0).symm ⟨x, hx'⟩ =
        (AddCircle.equivIco (1 : ℝ) 0).symm ⟨y, hy'⟩ := hxy
  exact congrArg Subtype.val ((AddCircle.equivIco (1 : ℝ) 0).symm.injective heq)

private abbrev coarseCircleMS : MeasurableSpace (AddCircle (1 : ℝ)) :=
  MeasurableSpace.comap (fun θ : AddCircle (1 : ℝ) ↦ (2 : ℕ) • θ) inferInstance

/-- Sharpness counterexample showing that replacing the measurable equivalence
`Φ : AddCircle (1 : ℝ) × Y ≃ᵐ {x : X // x ∉ N}` by a merely measurable bijection
(`Measurable Φ ∧ Function.Bijective Φ`) can fail measurability of the lifted partition: on
`AddCircle (1 : ℝ)` equipped with the coarse `σ`-algebra
`MeasurableSpace.comap (fun θ : AddCircle (1 : ℝ) ↦ (2 : ℕ) • θ) inferInstance`, there exists a
probability measure `μ` making circle translation satisfy the group action laws, be jointly
measurable, and be measure-preserving such that `Φ (θ, ()) = ⟨θ, _⟩` into `{x // x ∉ ∅}` is a
measurable, equivariant bijection satisfying product disintegration against `Measure.dirac ()`,
yet the lifted tuple from `circleRaimiSet 1 2` is not measurable at index `1` and therefore is
neither a measurable finite partition nor a Raimi partition. -/
theorem not_measurable_raimi_lift_of_measurable_bijection :
    let mBorel : MeasurableSpace (AddCircle (1 : ℝ)) := inferInstance
    let mProd : MeasurableSpace (AddCircle (1 : ℝ) × Unit) := inferInstance
    let mCoarse : MeasurableSpace (AddCircle (1 : ℝ)) :=
      MeasurableSpace.comap (fun θ : AddCircle (1 : ℝ) ↦ (2 : ℕ) • θ) mBorel
    let N : Set (AddCircle (1 : ℝ)) := ∅
    let R : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun α x ↦ α +ᵥ x
    let Φ : AddCircle (1 : ℝ) × Unit → {x : AddCircle (1 : ℝ) // x ∉ N} :=
      fun p ↦ ⟨p.1, Set.notMem_empty p.1⟩
    let E : Fin 2 → Set (AddCircle (1 : ℝ)) := fun i ↦
      if i.val = 0 then
        Subtype.val '' (Φ '' (circleRaimiSet 1 2 i ×ˢ Set.univ)) ∪ N
      else
        Subtype.val '' (Φ '' (circleRaimiSet 1 2 i ×ˢ Set.univ))
    ∃ (μ : @Measure (AddCircle (1 : ℝ)) mCoarse),
      @IsProbabilityMeasure (AddCircle (1 : ℝ)) mCoarse μ ∧
      (∀ x : AddCircle (1 : ℝ), R 0 x = x) ∧
      (∀ α β x : AddCircle (1 : ℝ), R (α + β) x = R α (R β x)) ∧
      @Measurable _ _ (mBorel.prod mCoarse) mCoarse
        (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ R p.1 p.2) ∧
      (∀ α : AddCircle (1 : ℝ),
        @Measurable _ _ mCoarse mCoarse (R α) ∧
        @MeasurePreserving _ _ mCoarse mCoarse (R α) μ μ) ∧
      @Measurable (AddCircle (1 : ℝ) × Unit) {x : AddCircle (1 : ℝ) // x ∉ N}
        mProd (@Subtype.instMeasurableSpace _ _ mCoarse) Φ ∧
      Function.Bijective Φ ∧
      (∀ θ α : AddCircle (1 : ℝ), ∀ y : Unit,
        (Φ (θ + α, y) : AddCircle (1 : ℝ)) = R α (Φ (θ, y))) ∧
      (∀ f : AddCircle (1 : ℝ) → ℝ,
        @Measurable _ _ mCoarse inferInstance f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
          ∫ x, f x ∂μ =
            ∫ θ, ∫ y, f (Φ (θ, y)) ∂(Measure.dirac ())
              ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) ∧
      ¬ @MeasurableSet (AddCircle (1 : ℝ)) mCoarse (E 1) ∧
      ¬ @IsMeasurableFinPartition (AddCircle (1 : ℝ)) mCoarse 2 E ∧
      ¬ @IsRaimiPartition (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) mCoarse μ R 2 E := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  dsimp only
  have hm_dbl : Measurable (fun θ : AddCircle (1 : ℝ) ↦ (2 : ℕ) • θ) :=
    (continuous_nsmul 2).measurable
  have hm_le : coarseCircleMS ≤ (inferInstance : MeasurableSpace (AddCircle (1 : ℝ))) :=
    hm_dbl.comap_le
  let μ : @Measure (AddCircle (1 : ℝ)) coarseCircleMS :=
    (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩).trim hm_le
  have hμ_prob : @IsProbabilityMeasure (AddCircle (1 : ℝ)) coarseCircleMS μ := by
    refine { measure_univ := ?_ }
    rw [trim_measurableSet_eq hm_le (@MeasurableSet.univ _ coarseCircleMS)]
    exact measure_univ
  have hR_joint :
      @Measurable _ _ (MeasurableSpace.prod inferInstance coarseCircleMS) coarseCircleMS
        (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 +ᵥ p.2) := by
    intro S hS
    rcases hS with ⟨B, hB, rfl⟩
    have hfst :
        @Measurable (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))
          (MeasurableSpace.prod inferInstance coarseCircleMS) inferInstance
          (fun p ↦ (2 : ℕ) • p.1) :=
      hm_dbl.comp (@measurable_fst _ _ inferInstance coarseCircleMS)
    have hm_cm :
        @Measurable (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))
          coarseCircleMS inferInstance (fun θ ↦ (2 : ℕ) • θ) :=
      fun T hT ↦ ⟨T, hT, rfl⟩
    have hsnd :
        @Measurable (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))
          (MeasurableSpace.prod inferInstance coarseCircleMS) inferInstance
          (fun p ↦ (2 : ℕ) • p.2) :=
      hm_cm.comp (@measurable_snd _ _ inferInstance coarseCircleMS)
    have hpre :
        (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦ p.1 +ᵥ p.2) ⁻¹'
            ((fun θ : AddCircle (1 : ℝ) ↦ (2 : ℕ) • θ) ⁻¹' B) =
          (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
            (2 : ℕ) • p.1 + (2 : ℕ) • p.2) ⁻¹' B := by
      ext p
      simp [vadd_eq_add, smul_add]
    rw [hpre]
    exact (hfst.add hsnd) hB
  have hvadd_meas :
      ∀ α : AddCircle (1 : ℝ),
        @Measurable _ _ coarseCircleMS coarseCircleMS (fun x : AddCircle (1 : ℝ) ↦ α +ᵥ x) := by
    intro α S hS
    rcases hS with ⟨B, hB, rfl⟩
    refine ⟨((2 : ℕ) • α + ·) ⁻¹' B, (measurable_const_add ((2 : ℕ) • α)) hB, ?_⟩
    ext x
    simp [vadd_eq_add, smul_add]
  have hvadd_mp :
      ∀ α : AddCircle (1 : ℝ),
        @MeasurePreserving _ _ coarseCircleMS coarseCircleMS
          (fun x : AddCircle (1 : ℝ) ↦ α +ᵥ x) μ μ := by
    intro α
    refine @MeasurePreserving.mk _ _ coarseCircleMS coarseCircleMS _ _ _ (hvadd_meas α) ?_
    refine @Measure.ext _ coarseCircleMS _ _ fun S hS ↦ ?_
    have hvadd_S :
        @MeasurableSet (AddCircle (1 : ℝ)) coarseCircleMS
          ((fun x : AddCircle (1 : ℝ) ↦ α +ᵥ x) ⁻¹' S) :=
      hvadd_meas α hS
    rw [@Measure.map_apply _ _ coarseCircleMS coarseCircleMS _ _ (hvadd_meas α) S hS,
      trim_measurableSet_eq hm_le hvadd_S, trim_measurableSet_eq hm_le hS]
    exact measure_preimage_add (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) α S
  let φ : AddCircle (1 : ℝ) × Unit →
      {x : AddCircle (1 : ℝ) // x ∉ (∅ : Set (AddCircle (1 : ℝ)))} :=
    fun p ↦ ⟨p.1, Set.notMem_empty p.1⟩
  have hΦ_meas :
      @Measurable (AddCircle (1 : ℝ) × Unit)
        {x : AddCircle (1 : ℝ) // x ∉ (∅ : Set (AddCircle (1 : ℝ)))}
        inferInstance (@Subtype.instMeasurableSpace _ _ coarseCircleMS) φ := by
    rintro U ⟨S, hS, rfl⟩
    exact measurable_fst (hm_le S hS)
  have hΦ_bij : Function.Bijective φ :=
    ⟨fun ⟨_, ()⟩ ⟨_, ()⟩ h ↦ Prod.ext (congrArg Subtype.val h) rfl,
      fun ⟨θ, _⟩ ↦ ⟨(θ, ()), rfl⟩⟩
  have h_disint :
      ∀ f : AddCircle (1 : ℝ) → ℝ,
        @Measurable _ _ coarseCircleMS inferInstance f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
          ∫ x, f x ∂μ =
            ∫ θ, ∫ y : Unit, f θ ∂(Measure.dirac ())
              ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
    intro f hf_meas _
    rw [← integral_trim hm_le hf_meas.stronglyMeasurable]
    congr 1 with θ
    rw [integral_dirac]
  let E₀ : Fin 2 → Set (AddCircle (1 : ℝ)) := fun i ↦
    if i.val = 0 then
      Subtype.val '' (φ '' (circleRaimiSet 1 2 i ×ˢ Set.univ)) ∪ (∅ : Set (AddCircle (1 : ℝ)))
    else
      Subtype.val '' (φ '' (circleRaimiSet 1 2 i ×ˢ Set.univ))
  have hE1_eq : E₀ 1 = circleRaimiSet 1 2 1 := by
    ext x
    simp [E₀, φ]
  have hE1_nmeas : ¬ @MeasurableSet (AddCircle (1 : ℝ)) coarseCircleMS (E₀ 1) := by
    rw [hE1_eq]
    rintro ⟨B, _, hB_pre⟩
    let θ₀ : AddCircle (1 : ℝ) := ((3 / 8 : ℝ) : AddCircle (1 : ℝ))
    let θ₁ : AddCircle (1 : ℝ) := ((7 / 8 : ℝ) : AddCircle (1 : ℝ))
    have hdbl_eq : (2 : ℕ) • θ₀ = (2 : ℕ) • θ₁ := by
      dsimp only [θ₀, θ₁]
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul]
      have hper : (2 : ℕ) • (7 / 8 : ℝ) = (2 : ℕ) • (3 / 8 : ℝ) + (1 : ℝ) := by norm_num
      rw [hper, AddCircle.coe_add_period]
    have hθ₀_mem : θ₀ ∈ circleRaimiSet 1 2 1 := by
      rw [circleRaimiSet_of_val_pos 1 (by decide : 0 < (1 : Fin 2).val),
        mem_circleRaimiSubSet_iff]
      refine ⟨3 / 8, ⟨0, ?_⟩, rfl⟩
      rw [mem_circleRaimiInterval_iff]
      norm_num
    have hθ₁_mem : θ₁ ∈ circleRaimiSet 1 2 1 := by
      have hmemB : θ₀ ∈ (fun θ : AddCircle (1 : ℝ) ↦ (2 : ℕ) • θ) ⁻¹' B :=
        hB_pre.symm ▸ hθ₀_mem
      have hmemB₁ : θ₁ ∈ (fun θ : AddCircle (1 : ℝ) ↦ (2 : ℕ) • θ) ⁻¹' B := by
        simpa [Set.mem_preimage, hdbl_eq] using hmemB
      exact hB_pre ▸ hmemB₁
    rw [circleRaimiSet_of_val_pos 1 (by decide : 0 < (1 : Fin 2).val),
      mem_circleRaimiSubSet_iff] at hθ₁_mem
    obtain ⟨t, ⟨k, htk⟩, ht_eq⟩ := hθ₁_mem
    have ht_Ioo := circleRaimiInterval_subset_Ioo (T := 1) (1 : Fin 2) k htk
    have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht_Ioo.1.le, by linarith [ht_Ioo.2]⟩
    have h78_Ico : (7 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
    have ht_val : t = 7 / 8 := injOn_coe_Ico ht_Ico h78_Ico ht_eq
    linarith [ht_Ioo.2, ht_val]
  refine ⟨μ, hμ_prob, fun x ↦ by simp [vadd_eq_add], fun α β x ↦ by simp [vadd_eq_add, add_assoc],
    hR_joint, fun α ↦ ⟨hvadd_meas α, hvadd_mp α⟩, hΦ_meas, hΦ_bij,
    fun θ α y ↦ by simp [vadd_eq_add, add_comm], h_disint, hE1_nmeas, ?_, ?_⟩
  · intro hpart
    exact hE1_nmeas (@IsMeasurableFinPartition.measurableSet _ coarseCircleMS 2 _ hpart 1)
  · intro hraimi
    exact hE1_nmeas (@IsMeasurableFinPartition.measurableSet _ coarseCircleMS 2 _
      (@IsRaimiPartition.isMeasurableFinPartition _ _ coarseCircleMS μ
        (fun α x ↦ α +ᵥ x) 2 _ hraimi) 1)

end Papers.arxiv_2512_08676
