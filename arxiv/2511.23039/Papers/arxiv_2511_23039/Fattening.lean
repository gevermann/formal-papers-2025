module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Tenenbaum, "On measure estimates
   arising from Hausdorff distance convergence", arXiv:2511.23039 (v1),
   https://arxiv.org/abs/2511.23039. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.FermatSteiner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Nat
public import TauCeti.Topology.MetricSpace.Thickening

import PaperLib.Probability.BorelCantelli.FatouSet
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Set Fattenings, Limit Inclusion, and Measure Convergence under Hausdorff Distance

Formalization of Sections 1 and 2 of Lior Tenenbaum, *"On measure estimates arising from
Hausdorff distance convergence"* (`HausMeasSub1.tex`, `arXiv:2511.23039v1`), over canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- Fattenings & Hausdorff distance: `fattening`, `fattening_eq_cthickening_of_isCompact`,
  `fattening_eq_cthickening_of_isClosed`, `isCompact_fattening`, `isClosed_fattening_of_isCompact`,
  `hausdorffDist_eq_sInf_fattening`, `subset_fattening_of_hausdorffDist_le`,
  `fattening_fattening_subset`, `fattening_mono_set`, `tendsto_hausdorffDist_fattening`,
  `strict_fattening_fattening_nat_witness`, `eq_fattening_of_ssubset_witness`.
- Set limits & inclusions: `setLimsup`, `setLiminf`, `setLimsup_eq_iInter_iUnion`,
  `setLiminf_eq_iUnion_iInter`, `setLimsup_eq_setOf_limsup_indicator`,
  `setLimsup_subset_of_tendsto_hausdorffDist`, `tendsto_indicator_fattening_of_proper`,
  `tendsto_indicator_fattening_of_isCompact`, `tendsto_indicator_fattening_of_lt`,
  `tendsto_indicator_cthickening`.
- Measure convergence & Example 1.1: `measure_ge_limsup_measure_of_tendsto_hausdorffDist`,
  `le_measure_of_frequently_le`, `tendsto_measure_fattening_of_ge`, `tendsto_measure_fattening`,
  `tendsto_measure_fattening_set`, `exampleSimpleSet`, `exampleSimpleAlphaSet`,
  `hausdorffDist_exampleSimpleSet`, `fattening_exampleSimpleSet`,
  `tendsto_volume_fattening_exampleSimpleSet`, `volume_exampleSimpleAlphaSet`,
  `tendsto_hausdorffDist_exampleSimpleAlphaSet`.

## Source correspondence

`HausMeasSub1.tex` (`arXiv:2511.23039v1`): Equation (1.2) (`fattening`); Equation (1.3)
(`hausdorffDist_eq_sInf_fattening`); Example 1.1; Theorem 1.1; Lemma 2.1 (+ remark witnesses);
Equation (2.1) (`setLimsup`, `setLiminf`); Lemma 2.2; Proposition 2.3. See `README.md`
(`## Formalization Notes`) for boundary counterexamples, amended Lemma 2.2(b) hypotheses, and
minor typographical notes.
-/

@[expose] public section

namespace Papers.arxiv_2511_23039

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Set Fattenings and Bridges to `Metric.cthickening` -/

section Fattening

variable {X : Type*} [MetricSpace X]

/-- The closed `δ`-fattening of a subset `A` in a metric space. -/
def fattening (δ : ℝ) (A : Set X) : Set X := ⋃ a ∈ A, Metric.closedBall a δ

/-- Definitional unfolding of `fattening`. -/
theorem fattening_def (δ : ℝ) (A : Set X) :
    fattening δ A = ⋃ a ∈ A, Metric.closedBall a δ := rfl

/-- Membership characterization for `fattening`. -/
@[simp, grind =]
theorem mem_fattening_iff {δ : ℝ} {A : Set X} {x : X} :
    x ∈ fattening δ A ↔ ∃ a ∈ A, dist x a ≤ δ := by simp [fattening_def, Metric.mem_closedBall]

/-- Monotonicity of `fattening` in the radius parameter. -/
theorem fattening_mono_radius {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (A : Set X) :
    fattening δ₁ A ⊆ fattening δ₂ A := fun _ hx ↦
  let ⟨a, ha, hxa⟩ := mem_fattening_iff.mp hx; mem_fattening_iff.mpr ⟨a, ha, hxa.trans hδ⟩

/-- Any set is contained in its own `δ`-fattening for `0 ≤ δ`. -/
theorem subset_fattening {δ : ℝ} (hδ : 0 ≤ δ) (A : Set X) : A ⊆ fattening δ A :=
  fun a ha ↦ mem_fattening_iff.mpr ⟨a, ha, by simpa using hδ⟩

/-- The `δ`-fattening of the empty set is empty. -/
@[simp]
theorem fattening_empty (δ : ℝ) : fattening δ (∅ : Set X) = ∅ := by simp [fattening_def]

/-- The `δ`-fattening of any set with a negative radius is empty. -/
theorem fattening_of_neg {δ : ℝ} (hδ : δ < 0) (A : Set X) : fattening δ A = ∅ := by
  ext x; simp only [mem_fattening_iff, mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
  exact fun _ _ ↦ hδ.trans_le dist_nonneg

/-- Fattenings distribute over binary unions. -/
@[simp]
theorem fattening_union (δ : ℝ) (A B : Set X) :
    fattening δ (A ∪ B) = fattening δ A ∪ fattening δ B := by
  ext x; simp only [mem_fattening_iff, mem_union]
  exact ⟨fun ⟨a, ha, hxa⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hxa⟩) (fun h ↦ Or.inr ⟨a, h, hxa⟩),
    fun h ↦ h.elim (fun ⟨a, ha, hxa⟩ ↦ ⟨a, Or.inl ha, hxa⟩)
      (fun ⟨a, ha, hxa⟩ ↦ ⟨a, Or.inr ha, hxa⟩)⟩

/-- The `δ`-fattening of a singleton `{x}` is `Metric.closedBall x δ`. -/
@[simp]
theorem fattening_singleton (δ : ℝ) (x : X) :
    fattening δ ({x} : Set X) = Metric.closedBall x δ := by simp [fattening_def]

/-- Every `δ`-fattening is contained in `Metric.cthickening δ A`. -/
theorem fattening_subset_cthickening (δ : ℝ) (A : Set X) :
    fattening δ A ⊆ Metric.cthickening δ A := by
  rw [fattening_def]; exact iUnion₂_subset fun _ ha ↦ Metric.closedBall_subset_cthickening ha δ

/-- For a compact set `A` and `0 ≤ δ`, `fattening δ A = Metric.cthickening δ A`. -/
theorem fattening_eq_cthickening_of_isCompact {δ : ℝ} {A : Set X} (hA : IsCompact A)
    (hδ : 0 ≤ δ) : fattening δ A = Metric.cthickening δ A := by
  rw [fattening_def, hA.cthickening_eq_biUnion_closedBall hδ]

/-- In a proper metric space, for a closed set `A` and `0 ≤ δ`,
`fattening δ A = Metric.cthickening δ A`. -/
theorem fattening_eq_cthickening_of_isClosed [ProperSpace X] {δ : ℝ} {A : Set X}
    (hA : IsClosed A) (hδ : 0 ≤ δ) : fattening δ A = Metric.cthickening δ A := by
  rw [fattening_def, hA.cthickening_eq_biUnion_closedBall hδ]

/-- In a proper metric space, the `δ`-fattening of a compact set is compact (`0 ≤ δ`). -/
theorem isCompact_fattening [ProperSpace X] {δ : ℝ} {A : Set X} (hA : IsCompact A)
    (hδ : 0 ≤ δ) : IsCompact (fattening δ A) := by
  rw [fattening_eq_cthickening_of_isCompact hA hδ]; exact hA.cthickening

/-- In any metric space, the `δ`-fattening of a compact set is closed (`0 ≤ δ`). -/
theorem isClosed_fattening_of_isCompact {δ : ℝ} {A : Set X} (hA : IsCompact A)
    (hδ : 0 ≤ δ) : IsClosed (fattening δ A) := by
  rw [fattening_eq_cthickening_of_isCompact hA hδ]; exact Metric.isClosed_cthickening

/-- In any metric space with `[OpensMeasurableSpace X]`, the `δ`-fattening of a compact set is
measurable (`0 ≤ δ`). -/
theorem measurableSet_fattening_of_isCompact [MeasurableSpace X] [OpensMeasurableSpace X]
    {δ : ℝ} {A : Set X} (hA : IsCompact A) (hδ : 0 ≤ δ) : MeasurableSet (fattening δ A) :=
  (isClosed_fattening_of_isCompact hA hδ).measurableSet

end Fattening

/-! ### Hausdorff Distance Characterization via Fattenings -/

section HausdorffCharacterization

variable {X : Type*} [MetricSpace X]

/-- For nonempty sets at finite Hausdorff extended distance and `0 ≤ r`, `hausdorffDist A B ≤ r`
iff each set lies in the closed `r`-thickening of the other. -/
theorem hausdorffDist_le_iff_subset_cthickening_of_ne_top {A B : Set X} (hA : A.Nonempty)
    (hB : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    Metric.hausdorffDist A B ≤ r ↔ A ⊆ Metric.cthickening r B ∧ B ⊆ Metric.cthickening r A := by
  refine ⟨fun h ↦ ?_, fun ⟨hAB, hBA⟩ ↦ Metric.hausdorffDist_le_of_infDist hr
    (fun _ hx ↦ (TauCeti.mem_cthickening_iff_infDist_le hB hr).mp (hAB hx))
    (fun _ hy ↦ (TauCeti.mem_cthickening_iff_infDist_le hA hr).mp (hBA hy))⟩
  have hed : Metric.hausdorffEDist A B ≤ ENNReal.ofReal r :=
    (ENNReal.le_ofReal_iff_toReal_le hfin hr).mpr h
  refine ⟨fun _ hx ↦ (Metric.infEDist_le_hausdorffEDist_of_mem hx).trans hed, fun _ hy ↦ ?_⟩
  rw [Metric.hausdorffEDist_comm] at hed
  exact (Metric.infEDist_le_hausdorffEDist_of_mem hy).trans hed

/-- Characterization of Hausdorff distance between nonempty sets at finite Hausdorff extended
distance as the infimum of positive radii `η` for which each set lies in the `η`-fattening of the
other. -/
theorem hausdorffDist_eq_sInf_fattening {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffDist A B =
      sInf {η : ℝ | 0 < η ∧ B ⊆ fattening η A ∧ A ⊆ fattening η B} := by
  set S : Set ℝ := {η : ℝ | 0 < η ∧ B ⊆ fattening η A ∧ A ⊆ fattening η B}
  have hcthick := (hausdorffDist_le_iff_subset_cthickening_of_ne_top hA hB hfin
    Metric.hausdorffDist_nonneg).mp le_rfl
  have hmem : ∀ {η : ℝ}, Metric.hausdorffDist A B < η → η ∈ S := fun {η} hη ↦
    have hηp : 0 < η := Metric.hausdorffDist_nonneg.trans_lt hη
    ⟨hηp, hcthick.2.trans (Metric.cthickening_subset_iUnion_closedBall_of_lt A hηp hη),
      hcthick.1.trans (Metric.cthickening_subset_iUnion_closedBall_of_lt B hηp hη)⟩
  have hglb : IsGLB S (Metric.hausdorffDist A B) :=
    ⟨fun η ⟨hηp, hBA, hAB⟩ ↦ (hausdorffDist_le_iff_subset_cthickening_of_ne_top hA hB hfin
      hηp.le).mpr ⟨hAB.trans (fattening_subset_cthickening η B),
        hBA.trans (fattening_subset_cthickening η A)⟩,
      fun _ hc ↦ le_of_forall_pos_le_add fun _ hε ↦ hc (hmem (lt_add_of_pos_right _ hε))⟩
  exact (hglb.csInf_eq ⟨Metric.hausdorffDist A B + 1, hmem (lt_add_one _)⟩).symm

/-- Unconditionally, `Metric.hausdorffDist A B < η` and `Metric.hausdorffEDist A B ≠ ⊤` imply
`B ⊆ fattening η A` for nonempty `A, B`. -/
theorem subset_fattening_of_hausdorffDist_lt {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) {η : ℝ} (hη : Metric.hausdorffDist A B < η) :
    B ⊆ fattening η A :=
  ((hausdorffDist_le_iff_subset_cthickening_of_ne_top hA hB hfin
    Metric.hausdorffDist_nonneg).mp le_rfl).2.trans
    (Metric.cthickening_subset_iUnion_closedBall_of_lt A
      (Metric.hausdorffDist_nonneg.trans_lt hη) hη)

/-- For nonempty compact `A` and nonempty bounded `B`, `Metric.hausdorffDist A B ≤ δ` implies
`B ⊆ fattening δ A`. -/
theorem subset_fattening_of_hausdorffDist_le {A B : Set X} (hA : IsCompact A)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hbB : Bornology.IsBounded B) {δ : ℝ}
    (hδ : Metric.hausdorffDist A B ≤ δ) : B ⊆ fattening δ A := by
  have hδ_nn : 0 ≤ δ := Metric.hausdorffDist_nonneg.trans hδ
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA.isBounded hbB
  rw [fattening_eq_cthickening_of_isCompact hA hδ_nn]
  exact ((hausdorffDist_le_iff_subset_cthickening_of_ne_top hA_ne hB_ne hfin hδ_nn).mp hδ).2

/-- In a proper metric space, for closed `A` and nonempty `A, B` at finite Hausdorff extended
distance, `Metric.hausdorffDist A B ≤ δ` implies `B ⊆ fattening δ A`. -/
theorem subset_fattening_of_hausdorffDist_le_of_isClosed [ProperSpace X] {A B : Set X}
    (hA : IsClosed A) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) {δ : ℝ} (hδ : Metric.hausdorffDist A B ≤ δ) :
    B ⊆ fattening δ A := by
  have hδ_nn : 0 ≤ δ := Metric.hausdorffDist_nonneg.trans hδ
  rw [fattening_eq_cthickening_of_isClosed hA hδ_nn]
  exact ((hausdorffDist_le_iff_subset_cthickening_of_ne_top hA_ne hB_ne hfin hδ_nn).mp hδ).2

end HausdorffCharacterization

/-! ### Fattening Algebra and Hausdorff Stability -/

section FatteningObservations

variable {X : Type*} [MetricSpace X]

/-- Iterated fattenings satisfy `(A^{(δ)})^{(η)} ⊆ A^{(δ + η)}`. -/
theorem fattening_fattening_subset (δ η : ℝ) (A : Set X) :
    fattening η (fattening δ A) ⊆ fattening (δ + η) A := fun x hx ↦
  let ⟨y, hy, hxy⟩ := mem_fattening_iff.mp hx
  let ⟨a, ha, hya⟩ := mem_fattening_iff.mp hy
  mem_fattening_iff.mpr ⟨a, ha, (dist_triangle x y a).trans (by linarith)⟩

/-- Monotonicity of `fattening` in the set argument. -/
theorem fattening_mono_set {A B : Set X} (hAB : A ⊆ B) (δ : ℝ) :
    fattening δ A ⊆ fattening δ B := fun _ hx ↦
  let ⟨a, ha, hxa⟩ := mem_fattening_iff.mp hx; mem_fattening_iff.mpr ⟨a, hAB ha, hxa⟩

private lemma hausdorffEDist_fattening_le (A B : Set X) {η : ℝ} (hη : 0 ≤ η) :
    Metric.hausdorffEDist (fattening η A) B ≤ ENNReal.ofReal η + Metric.hausdorffEDist A B := by
  refine Metric.hausdorffEDist_le_of_infEDist (fun _ hx ↦
    Metric.infEDist_le_infEDist_add_hausdorffEDist.trans (add_le_add
      (Metric.mem_cthickening_iff.mp (fattening_subset_cthickening η A hx)) le_rfl)) fun b hb ↦ ?_
  have hBA : Metric.infEDist b A ≤ Metric.hausdorffEDist A B := by
    rw [Metric.hausdorffEDist_comm]; exact Metric.infEDist_le_hausdorffEDist_of_mem hb
  exact (Metric.infEDist_anti (subset_fattening hη A)).trans (hBA.trans le_add_self)

private lemma hausdorffEDist_cthickening_le (A B : Set X) (η : ℝ) :
    Metric.hausdorffEDist (Metric.cthickening η A) B ≤
      ENNReal.ofReal η + Metric.hausdorffEDist A B := by
  refine Metric.hausdorffEDist_le_of_infEDist (fun _ hx ↦
    Metric.infEDist_le_infEDist_add_hausdorffEDist.trans
      (add_le_add (Metric.mem_cthickening_iff.mp hx) le_rfl)) fun b hb ↦ ?_
  have hBA : Metric.infEDist b A ≤ Metric.hausdorffEDist A B := by
    rw [Metric.hausdorffEDist_comm]; exact Metric.infEDist_le_hausdorffEDist_of_mem hb
  exact (Metric.infEDist_anti (Metric.self_subset_cthickening A)).trans (hBA.trans le_add_self)

/-- If nonempty sets `A n` converge to `A` in Hausdorff distance (`hausdorffEDist ≠ ⊤`) and
`η n ≥ 0` tends to `0`, then `fattening (η n) (A n)` also converges to `A` in Hausdorff distance. -/
theorem tendsto_hausdorffDist_fattening {A_seq : ℕ → Set X} {A : Set X}
    (hAne : ∀ n, (A_seq n).Nonempty) (hfin : ∀ n, Metric.hausdorffEDist (A_seq n) A ≠ ⊤)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A_seq n) A) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_nonneg : ∀ n, 0 ≤ η n) (hη_tendsto : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.hausdorffDist (fattening (η n) (A_seq n)) A) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hη_tendsto.add h_tendsto) (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦ ?_)
  refine Metric.hausdorffDist_le_of_infDist (add_nonneg (hη_nonneg n) Metric.hausdorffDist_nonneg)
    (fun _ hx ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨a, ha, hxa⟩ := mem_fattening_iff.mp hx
    have haA := Metric.infDist_le_hausdorffDist_of_mem ha (hfin n)
    exact Metric.infDist_le_infDist_add_dist.trans (by rw [dist_comm] at hxa; linarith)
  · have hsub := Metric.infDist_le_infDist_of_subset
      (subset_fattening (hη_nonneg n) (A_seq n)) (hAne n) (x := b)
    have hfin' : Metric.hausdorffEDist A (A_seq n) ≠ ⊤ := by
      rw [Metric.hausdorffEDist_comm]; exact hfin n
    have hb_le : Metric.infDist b (A_seq n) ≤ Metric.hausdorffDist (A_seq n) A := by
      rw [Metric.hausdorffDist_comm]; exact Metric.infDist_le_hausdorffDist_of_mem hb hfin'
    linarith [hη_nonneg n]

/-- Witness showing strict inclusion in iterated fattenings on `ℕ` for `A = {0}` and
`δ = η = 1 / 2`. -/
theorem strict_fattening_fattening_nat_witness :
    fattening (1 / 2) (fattening (1 / 2) ({0} : Set ℕ)) = {0} ∧
      fattening ((1 / 2 : ℝ) + 1 / 2) ({0} : Set ℕ) = {0, 1} ∧
      fattening (1 / 2) (fattening (1 / 2) ({0} : Set ℕ)) ⊂
        fattening ((1 / 2 : ℝ) + 1 / 2) ({0} : Set ℕ) := by
  have h1 : fattening (1 / 2) ({0} : Set ℕ) = {0} := by
    ext k; simp only [fattening_singleton, Nat.closedBall_eq_Icc, mem_Icc, mem_singleton_iff,
      Nat.cast_zero, zero_sub, zero_add]
    rw [Nat.ceil_eq_zero.mpr (by norm_num : (-(1 / 2 : ℝ)) ≤ 0),
      Nat.floor_eq_zero.mpr (by norm_num : (1 / 2 : ℝ) < 1)]; omega
  have h2 : fattening ((1 / 2 : ℝ) + 1 / 2) ({0} : Set ℕ) = {0, 1} := by
    ext k; simp only [fattening_singleton, Nat.closedBall_eq_Icc, mem_Icc, mem_insert_iff,
      mem_singleton_iff, Nat.cast_zero, zero_sub, zero_add]
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Nat.ceil_eq_zero.mpr (by norm_num : (-1 : ℝ) ≤ 0), show ⌊(1 : ℝ)⌋₊ = 1 by norm_num]; omega
  refine ⟨by rw [h1, h1], h2, ?_⟩
  rw [h1, h1, h2]
  exact ⟨fun _ hx ↦ Or.inl hx, fun hsub ↦ by have h01 := hsub (Or.inr rfl); simp at h01⟩

/-- Witness showing non-strictness of fattening monotonicity in the set argument on `ℝ`. -/
theorem eq_fattening_of_ssubset_witness :
    ({0, 2} : Set ℝ) ⊂ Set.Icc (0 : ℝ) 2 ∧
      fattening (1 : ℝ) ({0, 2} : Set ℝ) = fattening (1 : ℝ) (Set.Icc (0 : ℝ) 2) := by
  refine ⟨⟨fun _ hx ↦ by rcases hx with rfl | rfl <;> norm_num,
    fun hsub ↦ by have h1 : (1 : ℝ) ∈ ({0, 2} : Set ℝ) := hsub (by norm_num); norm_num at h1⟩, ?_⟩
  ext x; simp only [mem_fattening_iff, mem_insert_iff, mem_singleton_iff, mem_Icc, Real.dist_eq]
  constructor
  · rintro ⟨_, rfl | rfl, hxa⟩
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, hxa⟩
    · exact ⟨2, ⟨by norm_num, le_rfl⟩, hxa⟩
  · rintro ⟨a, ⟨ha0, ha2⟩, hxa⟩; rw [abs_le] at hxa
    rcases le_total x 1 with hx | hx
    · exact ⟨0, Or.inl rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨2, Or.inr rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end FatteningObservations

/-! ### Set-Theoretic Limits and Indicator Characterizations -/

section SetLimits

variable {X : Type*}

/-- The set-theoretic limit supremum of a sequence of subsets `A : ℕ → Set X`. -/
def setLimsup (A : ℕ → Set X) : Set X := Filter.limsup A Filter.atTop

/-- Definitional unfolding of `setLimsup`. -/
theorem setLimsup_def (A : ℕ → Set X) : setLimsup A = Filter.limsup A Filter.atTop := rfl

/-- The set-theoretic limit infimum of a sequence of subsets `A : ℕ → Set X`. -/
def setLiminf (A : ℕ → Set X) : Set X := Filter.liminf A Filter.atTop

/-- Definitional unfolding of `setLiminf`. -/
theorem setLiminf_def (A : ℕ → Set X) : setLiminf A = Filter.liminf A Filter.atTop := rfl

/-- Membership characterization of `setLimsup`. -/
@[simp, grind =]
theorem mem_setLimsup_iff {A : ℕ → Set X} {x : X} :
    x ∈ setLimsup A ↔ ∃ᶠ n in Filter.atTop, x ∈ A n := by
  rw [setLimsup_def]; exact Filter.mem_limsup_iff_frequently_mem

/-- Membership characterization of `setLiminf`. -/
@[simp, grind =]
theorem mem_setLiminf_iff {A : ℕ → Set X} {x : X} :
    x ∈ setLiminf A ↔ ∀ᶠ n in Filter.atTop, x ∈ A n := by
  rw [setLiminf_def]; exact Filter.mem_liminf_iff_eventually_mem

/-- Representation of `setLimsup A` as `⋂ n, ⋃ k ≥ n, A k`. -/
theorem setLimsup_eq_iInter_iUnion (A : ℕ → Set X) : setLimsup A = ⋂ n, ⋃ k ≥ n, A k := by
  rw [setLimsup_def, Filter.limsup_eq_iInf_iSup_of_nat]; rfl

/-- Representation of `setLiminf A` as `⋃ n, ⋂ k ≥ n, A k`. -/
theorem setLiminf_eq_iUnion_iInter (A : ℕ → Set X) : setLiminf A = ⋃ n, ⋂ k ≥ n, A k := by
  rw [setLiminf_def, Filter.liminf_eq_iSup_iInf_of_nat]; rfl

/-- Inclusion `setLiminf A ⊆ setLimsup A`. -/
theorem setLiminf_subset_setLimsup (A : ℕ → Set X) : setLiminf A ⊆ setLimsup A := fun _ hx ↦
  mem_setLimsup_iff.mpr (mem_setLiminf_iff.mp hx).frequently

private lemma indicator_le_one_atTop (A : ℕ → Set X) (x : X) :
    ∀ᶠ n in atTop, (A n).indicator (1 : X → ℝ) x ≤ (1 : ℝ) :=
  Eventually.of_forall fun n ↦ by by_cases h : x ∈ A n <;> simp [h]

private lemma zero_le_indicator_atTop (A : ℕ → Set X) (x : X) :
    ∀ᶠ n in atTop, (0 : ℝ) ≤ (A n).indicator (1 : X → ℝ) x :=
  Eventually.of_forall fun n ↦ by by_cases h : x ∈ A n <;> simp [h]

private lemma indicator_bddAbove (A : ℕ → Set X) (x : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (A n).indicator (1 : X → ℝ) x) :=
  isBoundedUnder_of ⟨1, fun n ↦ by by_cases hx : x ∈ A n <;> simp [hx]⟩

private lemma indicator_bddBelow (A : ℕ → Set X) (x : X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (A n).indicator (1 : X → ℝ) x) :=
  isBoundedUnder_of ⟨0, fun n ↦ by by_cases hx : x ∈ A n <;> simp [hx]⟩

/-- `limsup 1_{A n}(x) = 1` iff `x ∈ setLimsup A`. -/
theorem limsup_indicator_eq_one_iff {A : ℕ → Set X} {x : X} :
    Filter.limsup (fun n ↦ (A n).indicator (1 : X → ℝ) x) Filter.atTop = 1 ↔
      x ∈ setLimsup A := by
  constructor
  · intro h; by_contra hx
    have hev : ∀ᶠ n in atTop, (A n).indicator (1 : X → ℝ) x = 0 :=
      (Filter.not_frequently.mp (mem_setLimsup_iff.not.mp hx)).mono fun _ hn ↦
        Set.indicator_of_notMem hn 1
    rw [Filter.limsup_congr hev, Filter.limsup_const] at h; linarith
  · intro hx
    have hfreq : ∃ᶠ n in atTop, (1 : ℝ) ≤ (A n).indicator (1 : X → ℝ) x :=
      (mem_setLimsup_iff.mp hx).mono fun n hn ↦ by simp [hn]
    exact le_antisymm
      (Filter.limsup_le_of_le (indicator_bddBelow A x).isCobounded_le (indicator_le_one_atTop A x))
      (Filter.le_limsup_of_frequently_le hfreq (indicator_bddAbove A x))

/-- `limsup 1_{A n}(x) = 0` iff `x ∉ setLimsup A`. -/
theorem limsup_indicator_eq_zero_iff {A : ℕ → Set X} {x : X} :
    Filter.limsup (fun n ↦ (A n).indicator (1 : X → ℝ) x) Filter.atTop = 0 ↔
      x ∉ setLimsup A :=
  ⟨fun h hx ↦ by linarith [limsup_indicator_eq_one_iff.mpr hx], fun hx ↦ by
    have hev : ∀ᶠ n in atTop, (A n).indicator (1 : X → ℝ) x = 0 :=
      (Filter.not_frequently.mp (mem_setLimsup_iff.not.mp hx)).mono fun _ hn ↦
        Set.indicator_of_notMem hn 1
    rw [Filter.limsup_congr hev, Filter.limsup_const]⟩

/-- `liminf 1_{A n}(x) = 1` iff `x ∈ setLiminf A`. -/
theorem liminf_indicator_eq_one_iff {A : ℕ → Set X} {x : X} :
    Filter.liminf (fun n ↦ (A n).indicator (1 : X → ℝ) x) Filter.atTop = 1 ↔
      x ∈ setLiminf A := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx
    have hfreq : ∃ᶠ n in atTop, (A n).indicator (1 : X → ℝ) x ≤ 0 :=
      (Filter.not_eventually.mp (mem_setLiminf_iff.not.mp hx)).mono fun _ hn ↦ by simp [hn]
    linarith [Filter.liminf_le_of_frequently_le hfreq (indicator_bddBelow A x)]
  · have hev : ∀ᶠ n in atTop, (A n).indicator (1 : X → ℝ) x = 1 :=
      (mem_setLiminf_iff.mp hx).mono fun _ hn ↦ by simp [hn]
    rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- `liminf 1_{A n}(x) = 0` iff `x ∉ setLiminf A`. -/
theorem liminf_indicator_eq_zero_iff {A : ℕ → Set X} {x : X} :
    Filter.liminf (fun n ↦ (A n).indicator (1 : X → ℝ) x) Filter.atTop = 0 ↔
      x ∉ setLiminf A := by
  refine ⟨fun h hx ↦ by linarith [liminf_indicator_eq_one_iff.mpr hx], fun hx ↦ ?_⟩
  have hfreq : ∃ᶠ n in atTop, (A n).indicator (1 : X → ℝ) x ≤ 0 :=
    (Filter.not_eventually.mp (mem_setLiminf_iff.not.mp hx)).mono fun _ hn ↦ by simp [hn]
  exact le_antisymm
    (Filter.liminf_le_of_frequently_le hfreq (indicator_bddBelow A x))
    (Filter.le_liminf_of_le (indicator_bddAbove A x).isCobounded_ge (zero_le_indicator_atTop A x))

/-- Indicator characterization of `setLimsup`. -/
theorem setLimsup_eq_setOf_limsup_indicator (A : ℕ → Set X) :
    setLimsup A =
      {x : X | Filter.limsup (fun n ↦ (A n).indicator (1 : X → ℝ) x) Filter.atTop = 1} := by
  ext x; exact limsup_indicator_eq_one_iff.symm

/-- Indicator characterization of `setLiminf`. -/
theorem setLiminf_eq_setOf_liminf_indicator (A : ℕ → Set X) :
    setLiminf A =
      {x : X | Filter.liminf (fun n ↦ (A n).indicator (1 : X → ℝ) x) Filter.atTop = 1} := by
  ext x; exact liminf_indicator_eq_one_iff.symm

/-- If `setLimsup A ⊆ S` and `S ⊆ setLiminf A`, then `1_{A n} → 1_S` pointwise. -/
theorem tendsto_indicator_of_setLimsup_eq_setLiminf {A : ℕ → Set X} {S : Set X}
    (h_sup : setLimsup A ⊆ S) (h_inf : S ⊆ setLiminf A) (x : X) :
    Tendsto (fun n ↦ (A n).indicator (1 : X → ℝ) x) Filter.atTop
      (𝓝 (S.indicator (1 : X → ℝ) x)) := by
  by_cases hx : x ∈ S
  · exact tendsto_const_nhds.congr' ((mem_setLiminf_iff.mp (h_inf hx)).mono fun _ hn ↦ by
      simp [hx, hn])
  · exact tendsto_const_nhds.congr' ((Filter.not_frequently.mp fun h ↦
      hx (h_sup (mem_setLimsup_iff.mpr h))).mono fun _ hn ↦ by simp [hx, hn])

end SetLimits

/-! ### Hausdorff Limit Inclusions and Semicontinuity -/

section SetFatteningInclusions

variable {X : Type*} [MetricSpace X]

/-- If nonempty sets `A n` converge in Hausdorff distance to a nonempty closed set `A_inf`, then
`setLimsup A ⊆ A_inf`. -/
theorem setLimsup_subset_of_tendsto_hausdorffDist {A : ℕ → Set X} {A_inf : Set X}
    (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hA : ∀ n, (A n).Nonempty ∧ Metric.hausdorffEDist (A n) A_inf ≠ ⊤)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0)) :
    setLimsup A ⊆ A_inf := by
  intro x hx; by_contra hx_not
  have hpos := (hA_inf_cl.notMem_iff_infDist_pos hA_inf_ne).mp hx_not
  obtain ⟨n, hxn, hdist⟩ :=
    ((mem_setLimsup_iff.mp hx).and_eventually (h_tendsto.eventually (gt_mem_nhds hpos))).exists
  linarith [Metric.infDist_le_hausdorffDist_of_mem hxn (hA n).2]

/-- Pointwise `limsup` bound for indicator functions under Hausdorff convergence to a nonempty
closed set. -/
theorem limsup_indicator_le_of_tendsto_hausdorffDist {A : ℕ → Set X} {A_inf : Set X}
    (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hA : ∀ n, (A n).Nonempty ∧ Metric.hausdorffEDist (A n) A_inf ≠ ⊤)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0)) (x : X) :
    Filter.limsup (fun n ↦ (A n).indicator (1 : X → ℝ) x) Filter.atTop ≤
      A_inf.indicator (1 : X → ℝ) x := by
  by_cases hx : x ∈ A_inf
  · simp only [Set.indicator_of_mem hx, Pi.one_apply]
    exact Filter.limsup_le_of_le
      (indicator_bddBelow A x).isCobounded_le (indicator_le_one_atTop A x)
  · have hnot : x ∉ setLimsup A := fun h ↦
      hx (setLimsup_subset_of_tendsto_hausdorffDist hA_inf_cl hA_inf_ne hA h_tendsto h)
    rw [limsup_indicator_eq_zero_iff.mpr hnot, Set.indicator_of_notMem hx]

private lemma tendsto_indicator_of_hausdorffDist_tendsto_of_subset {B : ℕ → Set X} {A_inf : Set X}
    (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hB_ne : ∀ n, (B n).Nonempty) (hB_fin : ∀ n, Metric.hausdorffEDist (B n) A_inf ≠ ⊤)
    (hB_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (B n) A_inf) atTop (𝓝 0))
    (hsub : ∀ n, A_inf ⊆ B n) (x : X) :
    Tendsto (fun n ↦ (B n).indicator (1 : X → ℝ) x) atTop (𝓝 (A_inf.indicator (1 : X → ℝ) x)) :=
  tendsto_indicator_of_setLimsup_eq_setLiminf
    (setLimsup_subset_of_tendsto_hausdorffDist hA_inf_cl hA_inf_ne
      (fun n ↦ ⟨hB_ne n, hB_fin n⟩) hB_tendsto)
    (fun _ hy ↦ mem_setLiminf_iff.mpr (Eventually.of_forall fun n ↦ hsub n hy)) x

private lemma tendsto_indicator_fattening_of_subset {A_seq : ℕ → Set X} {A_inf : Set X}
    (hAne : ∀ n, (A_seq n).Nonempty) (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Metric.hausdorffEDist (A_seq n) A_inf ≠ ⊤)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A_seq n) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_nn : ∀ n, 0 ≤ η n) (hη_tendsto : Tendsto η atTop (𝓝 0))
    (hsub : ∀ n, A_inf ⊆ fattening (η n) (A_seq n)) (x : X) :
    Tendsto (fun n ↦ (fattening (η n) (A_seq n)).indicator (1 : X → ℝ) x) atTop
      (𝓝 (A_inf.indicator (1 : X → ℝ) x)) :=
  tendsto_indicator_of_hausdorffDist_tendsto_of_subset hA_inf_cl hA_inf_ne
    (fun n ↦ (hAne n).mono (subset_fattening (hη_nn n) _))
    (fun n ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin n⟩)
      (hausdorffEDist_fattening_le (A_seq n) A_inf (hη_nn n)))
    (tendsto_hausdorffDist_fattening hAne hfin h_tendsto hη_nn hη_tendsto) hsub x

/-- In a proper metric space, for nonempty closed sets `A n` converging in Hausdorff distance to a
nonempty closed set `A_inf` and `η n ≥ d_H(A n, A_inf)` with `η n → 0`, the indicator functions
of `fattening (η n) (A n)` converge pointwise to the indicator of `A_inf`. -/
theorem tendsto_indicator_fattening_of_proper [ProperSpace X] {A_seq : ℕ → Set X} {A_inf : Set X}
    (hA_cl : ∀ n, IsClosed (A_seq n)) (hAne : ∀ n, (A_seq n).Nonempty)
    (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Metric.hausdorffEDist (A_seq n) A_inf ≠ ⊤)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A_seq n) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_ge : ∀ n, Metric.hausdorffDist (A_seq n) A_inf ≤ η n)
    (hη_tendsto : Tendsto η atTop (𝓝 0)) (x : X) :
    Tendsto (fun n ↦ (fattening (η n) (A_seq n)).indicator (1 : X → ℝ) x) atTop
      (𝓝 (A_inf.indicator (1 : X → ℝ) x)) :=
  tendsto_indicator_fattening_of_subset hAne hA_inf_cl hA_inf_ne hfin h_tendsto
    (fun n ↦ Metric.hausdorffDist_nonneg.trans (hη_ge n)) hη_tendsto
    (fun n ↦ subset_fattening_of_hausdorffDist_le_of_isClosed (hA_cl n) (hAne n) hA_inf_ne
      (hfin n) (hη_ge n)) x

/-- In an arbitrary metric space, for nonempty compact sets `A n` converging in Hausdorff distance
to a nonempty closed set `A_inf` and `η n ≥ d_H(A n, A_inf)` with `η n → 0`, the indicator
functions of `fattening (η n) (A n)` converge pointwise to the indicator of `A_inf`. -/
theorem tendsto_indicator_fattening_of_isCompact {A_seq : ℕ → Set X} {A_inf : Set X}
    (hA_cpct : ∀ n, IsCompact (A_seq n)) (hAne : ∀ n, (A_seq n).Nonempty)
    (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Metric.hausdorffEDist (A_seq n) A_inf ≠ ⊤)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A_seq n) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_ge : ∀ n, Metric.hausdorffDist (A_seq n) A_inf ≤ η n)
    (hη_tendsto : Tendsto η atTop (𝓝 0)) (x : X) :
    Tendsto (fun n ↦ (fattening (η n) (A_seq n)).indicator (1 : X → ℝ) x) atTop
      (𝓝 (A_inf.indicator (1 : X → ℝ) x)) := by
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦ Metric.hausdorffDist_nonneg.trans (hη_ge n)
  refine tendsto_indicator_fattening_of_subset hAne hA_inf_cl hA_inf_ne hfin h_tendsto
    hη_nn hη_tendsto (fun n ↦ ?_) x
  have hBA := ((hausdorffDist_le_iff_subset_cthickening_of_ne_top (hAne n) hA_inf_ne (hfin n)
    (hη_nn n)).mp (hη_ge n)).2
  rwa [← fattening_eq_cthickening_of_isCompact (hA_cpct n) (hη_nn n)] at hBA

/-- In an arbitrary metric space, for nonempty sets `A n` converging in Hausdorff distance to a
nonempty closed set `A_inf` and strict radii `η n > d_H(A n, A_inf)` with `η n → 0`, the
indicator functions of `fattening (η n) (A n)` converge pointwise to the indicator of `A_inf`. -/
theorem tendsto_indicator_fattening_of_lt {A_seq : ℕ → Set X} {A_inf : Set X}
    (hAne : ∀ n, (A_seq n).Nonempty) (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Metric.hausdorffEDist (A_seq n) A_inf ≠ ⊤)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A_seq n) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_gt : ∀ n, Metric.hausdorffDist (A_seq n) A_inf < η n)
    (hη_tendsto : Tendsto η atTop (𝓝 0)) (x : X) :
    Tendsto (fun n ↦ (fattening (η n) (A_seq n)).indicator (1 : X → ℝ) x) atTop
      (𝓝 (A_inf.indicator (1 : X → ℝ) x)) :=
  tendsto_indicator_fattening_of_subset hAne hA_inf_cl hA_inf_ne hfin h_tendsto
    (fun n ↦ (Metric.hausdorffDist_nonneg.trans_lt (hη_gt n)).le) hη_tendsto
    (fun n ↦ subset_fattening_of_hausdorffDist_lt (hAne n) hA_inf_ne (hfin n) (hη_gt n)) x

/-- In an arbitrary metric space, for nonempty sets `A n` converging in Hausdorff distance to a
nonempty closed set `A_inf` and `η n ≥ d_H(A n, A_inf)` with `η n → 0`, the indicator functions
of `Metric.cthickening (η n) (A n)` converge pointwise to the indicator of `A_inf`. -/
theorem tendsto_indicator_cthickening {A_seq : ℕ → Set X} {A_inf : Set X}
    (hAne : ∀ n, (A_seq n).Nonempty) (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (hfin : ∀ n, Metric.hausdorffEDist (A_seq n) A_inf ≠ ⊤)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A_seq n) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_ge : ∀ n, Metric.hausdorffDist (A_seq n) A_inf ≤ η n)
    (hη_tendsto : Tendsto η atTop (𝓝 0)) (x : X) :
    Tendsto (fun n ↦ (Metric.cthickening (η n) (A_seq n)).indicator (1 : X → ℝ) x) atTop
      (𝓝 (A_inf.indicator (1 : X → ℝ) x)) := by
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦ Metric.hausdorffDist_nonneg.trans (hη_ge n)
  have h_cth : Tendsto (fun n ↦ Metric.hausdorffDist (Metric.cthickening (η n) (A_seq n)) A_inf)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hη_tendsto.add h_tendsto) (fun _ ↦ Metric.hausdorffDist_nonneg) fun n ↦ ?_
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin n⟩)
      (hausdorffEDist_cthickening_le (A_seq n) A_inf (η n))
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (hfin n), ENNReal.toReal_ofReal (hη_nn n)] at hle
  exact tendsto_indicator_of_hausdorffDist_tendsto_of_subset hA_inf_cl hA_inf_ne
    (fun n ↦ (hAne n).mono (Metric.self_subset_cthickening _))
    (fun n ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin n⟩)
      (hausdorffEDist_cthickening_le (A_seq n) A_inf (η n))) h_cth
    (fun n ↦ ((hausdorffDist_le_iff_subset_cthickening_of_ne_top (hAne n) hA_inf_ne (hfin n)
      (hη_nn n)).mp (hη_ge n)).2) x

/-- Upper semicontinuity of Borel measure along Hausdorff-convergent closed sets under finite
measure of the union. -/
theorem measure_ge_limsup_measure_of_tendsto_hausdorffDist [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {A : ℕ → Set X} {A_inf : Set X}
    (hA : ∀ n, IsClosed (A n) ∧ (A n).Nonempty ∧ Metric.hausdorffEDist (A n) A_inf ≠ ⊤)
    (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0))
    (hμ_fin : μ (⋃ n, A n) ≠ ⊤) : Filter.limsup (fun n ↦ μ (A n)) Filter.atTop ≤ μ A_inf := by
  have hsub := setLimsup_subset_of_tendsto_hausdorffDist hA_inf_cl hA_inf_ne
    (fun n ↦ ⟨(hA n).2.1, (hA n).2.2⟩) h_tendsto
  exact (MeasureTheory.limsup_measure_le_of_exists_ne_top
    (fun n ↦ (hA n).1.measurableSet.nullMeasurableSet) ⟨0, by simpa using hμ_fin⟩).trans
    (measure_mono (by simpa [setLimsup_def] using hsub))

/-- Frequent lower-bound corollary of upper semicontinuity: if `m ≤ μ (A n)` infinitely often,
then `m ≤ μ A_inf`. -/
theorem le_measure_of_frequently_le [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {A : ℕ → Set X} {A_inf : Set X}
    (hA : ∀ n, IsClosed (A n) ∧ (A n).Nonempty ∧ Metric.hausdorffEDist (A n) A_inf ≠ ⊤)
    (hA_inf_cl : IsClosed A_inf) (hA_inf_ne : A_inf.Nonempty)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0))
    (hμ_fin : μ (⋃ n, A n) ≠ ⊤) {m : ℝ≥0∞} (hm : ∃ᶠ n in Filter.atTop, m ≤ μ (A n)) :
    m ≤ μ A_inf :=
  (Filter.le_limsup_of_frequently_le hm).trans
    (measure_ge_limsup_measure_of_tendsto_hausdorffDist hA hA_inf_cl hA_inf_ne h_tendsto hμ_fin)

end SetFatteningInclusions

/-! ### Main Convergence Theorem for Locally Finite Borel Measures -/

section MainTheorem

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Main measure-convergence theorem on compact sets in `ℝ` (via `.toReal`) for general dominating
radii `η n ≥ d_H(A n, A_inf)` tending to `0`. -/
theorem tendsto_measure_toReal_fattening_set_of_ge {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {A : ℕ → Set X} {A_inf : Set X} (hA : ∀ n, IsCompact (A n)) (hAne : ∀ n, (A n).Nonempty)
    (hA_inf : IsCompact A_inf) (hA_inf_ne : A_inf.Nonempty)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_ge : ∀ n, Metric.hausdorffDist (A n) A_inf ≤ η n)
    (hη_tendsto : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ (fattening (η n) (A n))).toReal) atTop (𝓝 (μ A_inf).toReal) := by
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦ Metric.hausdorffDist_nonneg.trans (hη_ge n)
  have hfin : ∀ n, Metric.hausdorffEDist (A n) A_inf ≠ ⊤ := fun n ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hAne n) hA_inf_ne
      (hA n).isBounded hA_inf.isBounded
  obtain ⟨M, hM⟩ := hη_tendsto.bddAbove_range
  have hM_nn : 0 ≤ M := (hη_nn 0).trans (hM ⟨0, rfl⟩)
  let env : Set X := fattening (2 * M) A_inf
  have henv : IsCompact env := isCompact_fattening hA_inf (by positivity)
  have hsub_env : ∀ n, fattening (η n) (A n) ⊆ env := fun n ↦ by
    have hm := (((hausdorffDist_le_iff_subset_cthickening_of_ne_top (hAne n) hA_inf_ne
      (hfin n) (hη_nn n)).mp (hη_ge n)).1).trans
      (Metric.cthickening_mono (hM ⟨n, rfl⟩) A_inf)
    rw [← fattening_eq_cthickening_of_isCompact hA_inf hM_nn] at hm
    exact (fattening_mono_set hm (η n)).trans ((fattening_mono_radius (hM ⟨n, rfl⟩) _).trans
      (by simpa [env, two_mul] using fattening_fattening_subset M M A_inf))
  let F : ℕ → X → ℝ := fun n ↦ (fattening (η n) (A n)).indicator (1 : X → ℝ)
  let bound : X → ℝ := env.indicator (1 : X → ℝ)
  have hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x := fun n ↦ Eventually.of_forall fun x ↦ by
    dsimp only [F, bound]; by_cases hx : x ∈ fattening (η n) (A n)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub_env n hx), Pi.one_apply, norm_one]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (measurable_const.indicator
      (measurableSet_fattening_of_isCompact (hA n) (hη_nn n))).aestronglyMeasurable)
    ((integrableOn_const henv.measure_lt_top.ne).integrable_indicator henv.isClosed.measurableSet)
    hbound (Eventually.of_forall fun x ↦ tendsto_indicator_fattening_of_isCompact hA hAne
      hA_inf.isClosed hA_inf_ne hfin h_tendsto hη_ge hη_tendsto x)
  rw [← show ∫ x, A_inf.indicator (1 : X → ℝ) x ∂μ = (μ A_inf).toReal by
    simpa [Measure.real] using MeasureTheory.integral_indicator_one hA_inf.isClosed.measurableSet]
  exact hdct.congr fun n ↦ show ∫ x, F n x ∂μ = (μ (fattening (η n) (A n))).toReal by
    simpa [F, Measure.real] using
      MeasureTheory.integral_indicator_one (measurableSet_fattening_of_isCompact (hA n) (hη_nn n))

/-- Main measure-convergence theorem on compact sets in `ℝ≥0∞` for general dominating radii
`η n ≥ d_H(A n, A_inf)` tending to `0`. -/
theorem tendsto_measure_fattening_set_of_ge {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {A : ℕ → Set X} {A_inf : Set X} (hA : ∀ n, IsCompact (A n)) (hAne : ∀ n, (A n).Nonempty)
    (hA_inf : IsCompact A_inf) (hA_inf_ne : A_inf.Nonempty)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_ge : ∀ n, Metric.hausdorffDist (A n) A_inf ≤ η n)
    (hη_tendsto : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ (fattening (η n) (A n))) atTop (𝓝 (μ A_inf)) := by
  have h_enn := ENNReal.tendsto_ofReal (tendsto_measure_toReal_fattening_set_of_ge (μ := μ)
    hA hAne hA_inf hA_inf_ne h_tendsto hη_ge hη_tendsto)
  have h_eq : ∀ n, ENNReal.ofReal (μ (fattening (η n) (A n))).toReal =
      μ (fattening (η n) (A n)) := fun n ↦ ENNReal.ofReal_toReal (isCompact_fattening (hA n)
    (Metric.hausdorffDist_nonneg.trans (hη_ge n))).measure_lt_top.ne
  simpa only [h_eq, ENNReal.ofReal_toReal hA_inf.measure_lt_top.ne] using h_enn

/-- Main measure-convergence theorem on `NonemptyCompacts X` in `ℝ≥0∞` for dominating radii
`η n ≥ d_H(A n, A_inf)` tending to `0`. -/
theorem tendsto_measure_fattening_of_ge {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {A : ℕ → TopologicalSpace.NonemptyCompacts X} {A_inf : TopologicalSpace.NonemptyCompacts X}
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_ge : ∀ n, Metric.hausdorffDist (A n : Set X) A_inf ≤ η n)
    (hη_tendsto : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ (fattening (η n) (A n : Set X))) atTop (𝓝 (μ (A_inf : Set X))) :=
  tendsto_measure_fattening_set_of_ge (fun n ↦ (A n).isCompact) (fun n ↦ (A n).nonempty)
    A_inf.isCompact A_inf.nonempty h_tendsto hη_ge hη_tendsto

/-- Main measure-convergence theorem on `NonemptyCompacts X` in `ℝ` (`.toReal`) for dominating
radii `η n ≥ d_H(A n, A_inf)` tending to `0`. -/
theorem tendsto_measure_toReal_fattening_of_ge {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {A : ℕ → TopologicalSpace.NonemptyCompacts X} {A_inf : TopologicalSpace.NonemptyCompacts X}
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) A_inf) atTop (𝓝 0))
    {η : ℕ → ℝ} (hη_ge : ∀ n, Metric.hausdorffDist (A n : Set X) A_inf ≤ η n)
    (hη_tendsto : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ (fattening (η n) (A n : Set X))).toReal) atTop
      (𝓝 (μ (A_inf : Set X)).toReal) :=
  tendsto_measure_toReal_fattening_set_of_ge (fun n ↦ (A n).isCompact) (fun n ↦ (A n).nonempty)
    A_inf.isCompact A_inf.nonempty h_tendsto hη_ge hη_tendsto

/-- Measure convergence of `d_H(A n, A_inf)`-fattenings on `NonemptyCompacts X` in `ℝ≥0∞`. -/
theorem tendsto_measure_fattening {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {A : ℕ → TopologicalSpace.NonemptyCompacts X} {A_inf : TopologicalSpace.NonemptyCompacts X}
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) A_inf) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ (fattening (Metric.hausdorffDist (A n : Set X) A_inf) (A n : Set X)))
      atTop (𝓝 (μ (A_inf : Set X))) :=
  tendsto_measure_fattening_of_ge h_tendsto (fun _ ↦ le_rfl) h_tendsto

/-- Measure convergence of `d_H(A n, A_inf)`-fattenings on `NonemptyCompacts X` in `ℝ`. -/
theorem tendsto_measure_toReal_fattening {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {A : ℕ → TopologicalSpace.NonemptyCompacts X} {A_inf : TopologicalSpace.NonemptyCompacts X}
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) A_inf) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ (fattening (Metric.hausdorffDist (A n : Set X) A_inf)
      (A n : Set X))).toReal) atTop (𝓝 (μ (A_inf : Set X)).toReal) :=
  tendsto_measure_toReal_fattening_of_ge h_tendsto (fun _ ↦ le_rfl) h_tendsto

/-- Measure convergence of `d_H(A n, A_inf)`-fattenings on compact sets `Set X` in `ℝ≥0∞`. -/
theorem tendsto_measure_fattening_set {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {A : ℕ → Set X} {A_inf : Set X} (hA : ∀ n, IsCompact (A n)) (hAne : ∀ n, (A n).Nonempty)
    (hA_inf : IsCompact A_inf) (hA_inf_ne : A_inf.Nonempty)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ (fattening (Metric.hausdorffDist (A n) A_inf) (A n))) atTop (𝓝 (μ A_inf)) :=
  tendsto_measure_fattening_set_of_ge hA hAne hA_inf hA_inf_ne h_tendsto (fun _ ↦ le_rfl) h_tendsto

/-- Measure convergence of `d_H(A n, A_inf)`-fattenings on compact sets `Set X` in `ℝ`. -/
theorem tendsto_measure_toReal_fattening_set {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {A : ℕ → Set X} {A_inf : Set X} (hA : ∀ n, IsCompact (A n)) (hAne : ∀ n, (A n).Nonempty)
    (hA_inf : IsCompact A_inf) (hA_inf_ne : A_inf.Nonempty)
    (h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist (A n) A_inf) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ (fattening (Metric.hausdorffDist (A n) A_inf) (A n))).toReal) atTop
      (𝓝 (μ A_inf).toReal) :=
  tendsto_measure_toReal_fattening_set_of_ge hA hAne hA_inf hA_inf_ne h_tendsto (fun _ ↦ le_rfl)
    h_tendsto

end MainTheorem

/-! ### Explicit Grid Counterexample on `ℝ` -/

section ExampleSimple

/-- Uniform `n`-grid subset of `[0, 1]`. -/
def exampleSimpleSet (n : ℕ) : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | ∃ j : ℤ, x = (j : ℝ) / n}

/-- Definitional unfolding of `exampleSimpleSet`. -/
theorem exampleSimpleSet_def (n : ℕ) :
    exampleSimpleSet n = {x ∈ Set.Icc (0 : ℝ) 1 | ∃ j : ℤ, x = (j : ℝ) / n} := rfl

/-- Modified uniform `n`-grid subset `exampleSimpleSet n ∪ [0, α]` of `[0, 1]`. -/
def exampleSimpleAlphaSet (α : ℝ) (n : ℕ) : Set ℝ := exampleSimpleSet n ∪ Set.Icc 0 α

/-- Definitional unfolding of `exampleSimpleAlphaSet`. -/
theorem exampleSimpleAlphaSet_def (α : ℝ) (n : ℕ) :
    exampleSimpleAlphaSet α n = exampleSimpleSet n ∪ Set.Icc 0 α := rfl

/-- `exampleSimpleSet n` is nonempty for every `n : ℕ`. -/
theorem exampleSimpleSet_nonempty (n : ℕ) : (exampleSimpleSet n).Nonempty :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨0, by simp⟩⟩

/-- `exampleSimpleSet n` is finite for every `n : ℕ`. -/
theorem exampleSimpleSet_finite (n : ℕ) : (exampleSimpleSet n).Finite := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact (Set.finite_singleton (0 : ℝ)).subset fun _ ⟨_, j, hj⟩ ↦ by simpa using hj
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    refine ((Finset.range (n + 1)).finite_toSet.image (fun k : ℕ ↦ (k : ℝ) / n)).subset ?_
    rintro x ⟨⟨hx0, hx1⟩, ⟨j, rfl⟩⟩
    have hj0 : 0 ≤ j := by
      by_contra! hj
      have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj
      linarith [div_neg_of_neg_of_pos (by linarith : (j : ℝ) < 0) hn_pos]
    have hj_le : j ≤ n := by exact_mod_cast (div_le_one hn_pos).mp hx1
    refine ⟨j.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    rw [← show ((j.toNat : ℕ) : ℤ) = j from Int.toNat_of_nonneg hj0]; push_cast; rfl

/-- `exampleSimpleSet n` is compact for every `n : ℕ`. -/
theorem isCompact_exampleSimpleSet (n : ℕ) : IsCompact (exampleSimpleSet n) :=
  (exampleSimpleSet_finite n).isCompact

/-- The Lebesgue measure of `exampleSimpleSet n` is `0` for every `n : ℕ`. -/
theorem volume_exampleSimpleSet (n : ℕ) : volume (exampleSimpleSet n) = 0 :=
  (exampleSimpleSet_finite n).countable.measure_zero volume

private lemma exists_mem_exampleSimpleSet_dist_le {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : ∃ x ∈ exampleSimpleSet n, dist y x ≤ 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let j : ℤ := ⌊(n : ℝ) * y + 1 / 2⌋
  have hfl : (j : ℝ) ≤ (n : ℝ) * y + 1 / 2 := Int.floor_le _
  have hlt : (n : ℝ) * y + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hj_nn : 0 ≤ j := by
    have : (-1 : ℤ) < j := by
      exact_mod_cast (by linarith [mul_nonneg hn_pos.le hy.1] : (-1 : ℝ) < j)
    omega
  have hj_le : j ≤ n := by
    have hmul : (n : ℝ) * y ≤ n := mul_le_of_le_one_right hn_pos.le hy.2
    have : j < (n : ℤ) + 1 := by exact_mod_cast (by push_cast; linarith : (j : ℝ) < (n : ℤ) + 1)
    omega
  refine ⟨(j : ℝ) / n, ⟨⟨div_nonneg (by exact_mod_cast hj_nn) hn_pos.le,
    (div_le_one hn_pos).mpr (by exact_mod_cast hj_le)⟩, ⟨j, rfl⟩⟩, ?_⟩
  rw [Real.dist_eq, show y - (j : ℝ) / n = ((n : ℝ) * y - j) / n by field_simp, abs_div,
    abs_of_pos hn_pos, div_le_div_iff₀ hn_pos (by positivity)]
  have habs : |(n : ℝ) * y - j| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [mul_le_mul_of_nonneg_right habs (by positivity : 0 ≤ 2 * (n : ℝ))]

/-- Exact Hausdorff distance between `exampleSimpleSet n` and `[0, 1]` for `n ≥ 1`. -/
theorem hausdorffDist_exampleSimpleSet {n : ℕ} (hn : 1 ≤ n) :
    Metric.hausdorffDist (exampleSimpleSet n) (Set.Icc (0 : ℝ) 1) = 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine le_antisymm (Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (fun x hx ↦ ⟨x, hx.1, by simp⟩) (fun _ hy ↦ exists_mem_exampleSimpleSet_dist_le hn hy)) ?_
  have hfin : Metric.hausdorffEDist (Set.Icc (0 : ℝ) 1) (exampleSimpleSet n) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨0, le_rfl, zero_le_one⟩
      (exampleSimpleSet_nonempty n) isCompact_Icc.isBounded (isCompact_exampleSimpleSet n).isBounded
  let y₀ : ℝ := 1 / (2 * (n : ℝ))
  have hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).mpr
    (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])⟩
  have hinf : 1 / (2 * (n : ℝ)) ≤ Metric.infDist y₀ (exampleSimpleSet n) := by
    refine (Metric.le_infDist (exampleSimpleSet_nonempty n)).mpr ?_
    rintro x ⟨_, ⟨j, rfl⟩⟩; rw [Real.dist_eq]
    rcases le_or_gt j 0 with hj | hj
    · have hj0 : (j : ℝ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) hn_pos.le
      exact (by linarith : 1 / (2 * (n : ℝ)) ≤ y₀ - (j : ℝ) / n).trans (le_abs_self _)
    · have h1n : 1 / (n : ℝ) ≤ (j : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr hj) hn_pos.le
      have hdiff : 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) - 1 / (2 * (n : ℝ)) := by ring
      rw [abs_sub_comm]
      exact (by linarith : 1 / (2 * (n : ℝ)) ≤ (j : ℝ) / n - y₀).trans (le_abs_self _)
  rw [Metric.hausdorffDist_comm]
  exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hy₀ hfin)

/-- Explicit interval formula for the `δ`-fattening of `[0, 1]` (`0 ≤ δ`). -/
theorem fattening_Icc_zero_one {δ : ℝ} (hδ : 0 ≤ δ) :
    fattening δ (Set.Icc (0 : ℝ) 1) = Set.Icc (-δ) (1 + δ) := by
  ext x; simp only [mem_fattening_iff, mem_Icc, Real.dist_eq]; constructor
  · rintro ⟨a, ⟨ha0, ha1⟩, hxa⟩; rw [abs_le] at hxa; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hx1⟩; rcases le_total x 0 with hx | hx
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rcases le_total x 1 with hx' | hx'
      · exact ⟨x, ⟨hx, hx'⟩, by simpa using hδ⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Explicit interval formula for the `1 / (2n)`-fattening of `exampleSimpleSet n` (`n ≥ 1`). -/
theorem fattening_exampleSimpleSet {n : ℕ} (hn : 1 ≤ n) :
    fattening (1 / (2 * (n : ℝ))) (exampleSimpleSet n) =
      Set.Icc (-(1 / (2 * (n : ℝ)))) (1 + 1 / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext x; simp only [mem_fattening_iff, mem_Icc, Real.dist_eq]; constructor
  · rintro ⟨a, ha, hxa⟩; rw [abs_le] at hxa; exact ⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩
  · rintro ⟨hx0, hx1⟩; rcases lt_trichotomy x 0 with hx_lt | rfl | hx_gt
    · exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ⟨0, by simp⟩⟩, by rw [sub_zero, abs_of_neg hx_lt]; linarith⟩
    · exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ⟨0, by simp⟩⟩, by simp⟩
    · rcases le_or_gt x 1 with hx_le1 | hx_gt1
      · obtain ⟨a, ha, hdist⟩ := exists_mem_exampleSimpleSet_dist_le hn ⟨hx_gt.le, hx_le1⟩
        exact ⟨a, ha, by simpa [Real.dist_eq] using hdist⟩
      · exact ⟨1, ⟨⟨zero_le_one, le_rfl⟩, ⟨n, (div_self hn_pos.ne').symm⟩⟩,
          by rw [abs_of_pos (by linarith)]; linarith⟩

/-- Convergence of the Lebesgue measure of `d_H(A_n, [0, 1])`-fattenings of `exampleSimpleSet n`
to `volume [0, 1] = 1`. -/
theorem tendsto_volume_fattening_exampleSimpleSet :
    Tendsto (fun n ↦ volume (fattening
      (Metric.hausdorffDist (exampleSimpleSet n) (Set.Icc (0 : ℝ) 1)) (exampleSimpleSet n)))
      atTop (𝓝 1) := by
  have hev : ∀ᶠ n in atTop, volume (fattening
      (Metric.hausdorffDist (exampleSimpleSet n) (Set.Icc (0 : ℝ) 1)) (exampleSimpleSet n)) =
      ENNReal.ofReal (1 + 1 / (n : ℝ)) := eventually_atTop.mpr ⟨1, fun n hn ↦ by
    rw [hausdorffDist_exampleSimpleSet hn, fattening_exampleSimpleSet hn, Real.volume_Icc]
    congr 1; ring⟩
  have h_real : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  simpa using (ENNReal.tendsto_ofReal h_real).congr' (hev.mono fun _ h ↦ h.symm)

/-- `exampleSimpleAlphaSet α n` is compact for every `α : ℝ` and `n : ℕ`. -/
theorem isCompact_exampleSimpleAlphaSet (α : ℝ) (n : ℕ) : IsCompact (exampleSimpleAlphaSet α n) :=
  (isCompact_exampleSimpleSet n).union isCompact_Icc

/-- `exampleSimpleAlphaSet α n` is nonempty for every `α : ℝ` and `n : ℕ`. -/
theorem exampleSimpleAlphaSet_nonempty (α : ℝ) (n : ℕ) : (exampleSimpleAlphaSet α n).Nonempty :=
  (exampleSimpleSet_nonempty n).mono subset_union_left

/-- `exampleSimpleAlphaSet α n` has Lebesgue measure `ENNReal.ofReal α`. -/
theorem volume_exampleSimpleAlphaSet (α : ℝ) (n : ℕ) :
    volume (exampleSimpleAlphaSet α n) = ENNReal.ofReal α := by
  rw [exampleSimpleAlphaSet_def]
  refine le_antisymm ?_
    (by simpa using measure_mono (μ := volume) (subset_union_right :
      Set.Icc 0 α ⊆ exampleSimpleSet n ∪ Set.Icc 0 α))
  calc volume (exampleSimpleSet n ∪ Set.Icc 0 α)
      ≤ volume (exampleSimpleSet n) + volume (Set.Icc 0 α) := measure_union_le _ _
    _ = ENNReal.ofReal α := by simp [volume_exampleSimpleSet n]

/-- For `0 ≤ α`, `exampleSimpleAlphaSet α n` has real Lebesgue measure `α`. -/
theorem volume_real_exampleSimpleAlphaSet {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    volume.real (exampleSimpleAlphaSet α n) = α := by
  rw [measureReal_def, volume_exampleSimpleAlphaSet α n, ENNReal.toReal_ofReal hα]

/-- For `α ≤ 1`, `exampleSimpleAlphaSet α n` converges to `[0, 1]` in Hausdorff distance. -/
theorem tendsto_hausdorffDist_exampleSimpleAlphaSet {α : ℝ} (hα : α ≤ 1) :
    Tendsto (fun n ↦ Metric.hausdorffDist (exampleSimpleAlphaSet α n) (Set.Icc (0 : ℝ) 1))
      atTop (𝓝 0) := by
  have h_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h_lim.congr fun n ↦ by ring) (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ Metric.hausdorffDist_le_of_mem_dist (by positivity)
      (fun x hx ↦ hx.elim (fun h ↦ ⟨x, h.1, by simp⟩) (fun h ↦ ⟨x, ⟨h.1, h.2.trans hα⟩, by simp⟩))
      (fun _ hy ↦
        let ⟨x, hx, hd⟩ := exists_mem_exampleSimpleSet_dist_le hn hy; ⟨x, Or.inl hx, hd⟩)⟩)

end ExampleSimple

end Papers.arxiv_2511_23039
