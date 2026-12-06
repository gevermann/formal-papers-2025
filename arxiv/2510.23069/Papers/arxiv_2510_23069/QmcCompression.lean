module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Rinaldi, Alvise Sommariva, Marco
   Vianello, "Effective numerical integration on complex shaped elements by discrete signed
   measures", arXiv:2510.23069v1, https://arxiv.org/abs/2510.23069. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import Papers.arxiv_2510_23069.ChebyshevGreen
public import Papers.arxiv_2510_23069.ChebyshevProduct
public import Papers.arxiv_2510_23069.Compression
public import Papers.arxiv_2510_23069.CompressionError
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Quasi-Monte Carlo Measure Compression on Complex 3D Shapes

Formalization of compressed Quasi-Monte Carlo (QMC) quadrature on complex 3D elements under standard
Lean axioms:

1. **Scaled low-discrepancy QMC measures**: `boxVolume`, `boxIco`, `scaleUnitCube`,
   `qmcSamplePoint`, `haltonBoxPoint`, `qmcInDomainFinset`, and the discrete QMC measure
   `qmcMeasure` supported inside a domain `Ω`.
2. **3D cheap QMC compression and error bounds**: specialization of polynomial moment-based
   compression, Christoffel weight bounds, and the repaired cumulative error estimate to
   `d = 3`, `(n + 1)^3` tensorial Gauss–Chebyshev nodes, `N = (n + 1) * (n + 2) * (n + 3) / 6`
   QMC Chebyshev moments, and Halton points.
3. **Jordan-measurable QMC convergence and asymptotic `n`-independent stability**: convergence of
   `∫ f dμ_qmc → ∫_Ω f dx` for every uniformly distributed sequence in `[0, 1)^d`, measurable
   `Ω ⊆ B` with `volume (frontier Ω) = 0`, and `ContinuousOn f B`; deduced convergence of QMC
   volume estimates, Chebyshev moments, compressed weights, stability ratios, and an explicit
   `n`-independent stability bound for the asymptotic Lebesgue compressed weights.
4. **Concrete non-degenerate 3D elements**: explicit compact nonconvex positive-volume domains
   `omega3Set` (polyhedral assembly intersected with the unit ball) and `omega4Set` (union of five
   balls of radius `1 / 2` centered in `[0, 1]^3`) with `volume (frontier ·) = 0`, together with
   instantiations of both finite-`K` compression and asymptotic QMC stability.

## Main declarations

* `boxVolume`, `boxIco`, `scaleUnitCube`, `qmcSamplePoint`, `haltonBoxPoint`, `qmcInDomainFinset`,
  `qmcMeasure`.
* `qmcMomentVec`, `qmcCheapWeights`, `qmc3_cheap_exact_and_l1_bound`, `qmc3_christoffel_bound`,
  `qmc3_error_estimate`.
* `tendsto_integral_qmcMeasure`, `tendsto_qmcVolume`, `tendsto_qmcMomentVec`,
  `tendsto_qmcCheapWeights`, `l1Norm_lebesgue_cheapWeights_le`,
  `tendsto_stability_ratio_qmcCheapWeights`.
* `omega3Set`, `omega4Set`, and their geometric, compression, and convergence witnesses.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2510.23069v1`, Section 3.2, lines 503–699):
  - Eq. (14) (L514–516): `boxVolume`, `scaleUnitCube`, `qmcInDomainFinset`, `qmcMeasure`,
    `integral_qmcMeasure`.
  - Elements `Ω₃` and `Ω₄` (L520–543): `omega3Set`, `omega4Set`, `omega3Box_eq_inter`.
  - Eq. (15) (L544–555): `qmcMomentVec`, `qmcMomentVec_eq_sum`,
    `qmc3_cheap_exact_and_l1_bound`, `qmc3_christoffel_bound`, `qmc3_error_estimate`.
  - Stability and convergence (L506–518, L683–695): `tendsto_integral_qmcMeasure`,
    `tendsto_qmcVolume`, `tendsto_qmcMomentVec`, `tendsto_qmcCheapWeights`,
    `l1Norm_lebesgue_cheapWeights_le`, `tendsto_stability_ratio_qmcCheapWeights`.

## Formalization Notes

* Exact vertex coordinates for the 20-vertex/30-facet polyhedron in `Ω₃` and the five ball centers
  in `[0, 1]^3` for `Ω₄` live only in external `.eps` figures and MATLAB/Python scripts absent from
  `main_arxiv.tex:520–543`. The general theorems `isCompact_polyhedronUnion_inter_closedBall`,
  `volume_frontier_polyhedronUnion_inter_closedBall_eq_zero`, and Section 3.2 QMC results hold for
  arbitrary finite unions of convex polyhedra intersected with any closed ball, while `omega3Set`
  (an L-shaped 2-box polyhedral assembly `∩` unit ball) and `omega4Set` (five radius-`1/2` balls
  centered in `[0, 1]^3`) supply concrete non-degenerate nonconvex witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open NumberTheory.Discrepancy PaperLib.MeasureTheory
open scoped BigOperators ENNReal Finset Matrix Real

namespace Papers.arxiv_2510_23069

private lemma restrict_support_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    μ.restrict μ.support = μ := Measure.restrict_eq_self_of_ae_mem μ.support_mem_ae

private lemma boxChebyshevMeasure_real_support {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) :
    (boxChebyshevMeasure a b).real (boxChebyshevMeasure a b).support = Real.pi ^ d := by
  rw [support_boxChebyshevMeasure hab, Measure.real,
    show (boxChebyshevMeasure a b) (boxSet a b) = (boxChebyshevMeasure a b) Set.univ by
      rw [← Set.univ_inter (boxSet a b), ← Measure.restrict_apply MeasurableSet.univ,
        Measure.restrict_eq_self_of_ae_mem (ae_mem_boxSet_boxChebyshevMeasure fun k ↦ (hab k).le)],
    ← Measure.real, boxChebyshevMeasure_real_univ]

/-! ### 1. Box Volumes, Half-Open Boxes, Unit-Cube Scaling, and QMC Measures -/

section QmcMeasure

/-- Euclidean volume `∏ k, (b k - a k)` of the Cartesian box `boxSet a b`. -/
@[expose] def boxVolume {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∏ k : Fin d, (b k - a k)

theorem boxVolume_def {d : ℕ} (a b : Fin d → ℝ) : boxVolume a b = ∏ k : Fin d, (b k - a k) := rfl

theorem boxVolume_nonneg {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) : 0 ≤ boxVolume a b :=
  Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hab k)

theorem boxVolume_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) : 0 < boxVolume a b :=
  Finset.prod_pos fun k _ ↦ sub_pos.mpr (hab k)

theorem boxVolume_ne_zero {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) : boxVolume a b ≠ 0 :=
  (boxVolume_pos hab).ne'

/-- Lebesgue `volume.real` of `boxSet a b` equals `boxVolume a b` whenever `∀ k, a k ≤ b k`. -/
theorem boxVolume_eq_volume_real {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) :
    boxVolume a b = volume.real (boxSet a b) := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : (e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 := rfl
  have hvol : volume (boxSet a b) = ∏ k : Fin d, ENNReal.ofReal (b k - a k) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq, ← he,
      Measure.map_apply e.measurable (measurableSet_boxSet a b),
      show e ⁻¹' boxSet a b = Set.univ.pi fun k ↦ Set.Icc (a k) (b k) by
        ext y; simp only [Set.mem_preimage, he, mem_boxSet_iff, Set.mem_univ_pi, Set.mem_Icc],
      MeasureTheory.volume_pi_pi]
    exact Finset.prod_congr rfl fun k _ ↦ Real.volume_Icc
  rw [Measure.real, hvol, ENNReal.toReal_prod, boxVolume_def]
  exact Finset.prod_congr rfl fun k _ ↦ (ENNReal.toReal_ofReal (sub_nonneg.mpr (hab k))).symm

/-- Half-open Cartesian box `∏ k, [c k, d' k)` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def boxIco {d : ℕ} (c d' : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, x k ∈ Set.Ico (c k) (d' k)}

theorem boxIco_def {d : ℕ} (c d' : Fin d → ℝ) :
    boxIco c d' = {x | ∀ k, x k ∈ Set.Ico (c k) (d' k)} := rfl

@[simp, grind =]
theorem mem_boxIco_iff {d : ℕ} {c d' : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxIco c d' ↔ ∀ k, x k ∈ Set.Ico (c k) (d' k) := Iff.rfl

theorem boxIco_subset_boxSet {d : ℕ} (c d' : Fin d → ℝ) : boxIco c d' ⊆ boxSet c d' :=
  fun _ hx k ↦ Set.Ico_subset_Icc_self (hx k)

@[measurability]
theorem measurableSet_boxIco {d : ℕ} (c d' : Fin d → ℝ) : MeasurableSet (boxIco c d') := by
  rw [show boxIco c d' = ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹'
    Set.Ico (c k) (d' k) by ext x; simp]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable

theorem nonempty_boxIco {d : ℕ} {c d' : Fin d → ℝ} (hcd : ∀ k, c k < d' k) :
    (boxIco c d').Nonempty := ⟨WithLp.toLp 2 c, fun k ↦ ⟨le_rfl, hcd k⟩⟩

theorem convex_boxIco {d : ℕ} (c d' : Fin d → ℝ) : Convex ℝ (boxIco c d') := by
  intro x hx y hy u v hu hv huv k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Ico]
  refine ⟨by calc c k = u * c k + v * c k := by linear_combination -c k * huv
      _ ≤ u * x k + v * y k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx k).1 hu) (mul_le_mul_of_nonneg_left (hy k).1 hv),
    ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simpa using (hy k).2
  · have h1 := mul_lt_mul_of_pos_left (hx k).2 hu_pos
    have h2 := mul_le_mul_of_nonneg_left (hy k).2.le hv
    calc u * x k + v * y k < u * d' k + v * d' k := add_lt_add_of_lt_of_le h1 h2
      _ = d' k := by linear_combination d' k * huv

/-- Real Lebesgue volume of `boxIco c d'` equals `∏ k, (d' k - c k)` when `∀ k, c k ≤ d' k`. -/
theorem volume_real_boxIco {d : ℕ} {c d' : Fin d → ℝ} (hcd : ∀ k, c k ≤ d' k) :
    volume.real (boxIco c d') = ∏ k : Fin d, (d' k - c k) := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : (e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 := rfl
  have hvol : volume (boxIco c d') = volume (NumberTheory.Discrepancy.axisBox c d') := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq, ← he,
      Measure.map_apply e.measurable (measurableSet_boxIco c d'),
      show e ⁻¹' boxIco c d' = NumberTheory.Discrepancy.axisBox c d' by ext y; simp [he]]
  rw [Measure.real, hvol, ← Measure.real, NumberTheory.Discrepancy.volume_real_axisBox hcd]

/-- The upper boundary faces `boxSet a b \ boxIco a b` have Lebesgue measure zero. -/
theorem volume_boxSet_sdiff_boxIco {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) :
    volume (boxSet a b \ boxIco a b) = 0 := by
  have hfinB : volume (boxSet a b) ≠ ⊤ := (isCompact_boxSet a b).measure_lt_top.ne
  have hfinI : volume (boxIco a b) ≠ ⊤ :=
    ((measure_mono (boxIco_subset_boxSet a b)).trans_lt (isCompact_boxSet a b).measure_lt_top).ne
  rw [measure_sdiff (boxIco_subset_boxSet a b) (measurableSet_boxIco a b).nullMeasurableSet hfinI,
    show volume (boxSet a b) = volume (boxIco a b) by
      simpa [Measure.real, ENNReal.toReal_eq_toReal_iff, hfinB, hfinI] using
        (by rw [← boxVolume_eq_volume_real hab, volume_real_boxIco hab, boxVolume_def] :
          volume.real (boxSet a b) = volume.real (boxIco a b)), tsub_self]

/-- Affine scaling map sending the unit cube `[0, 1]^d` onto `boxSet a b`. -/
@[expose] def scaleUnitCube {d : ℕ} (a b : Fin d → ℝ) (u : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ a k + (b k - a k) * u k

theorem scaleUnitCube_def {d : ℕ} (a b : Fin d → ℝ) (u : Fin d → ℝ) :
    scaleUnitCube a b u = WithLp.toLp 2 fun k ↦ a k + (b k - a k) * u k := rfl

@[simp, grind =]
theorem scaleUnitCube_apply {d : ℕ} (a b : Fin d → ℝ) (u : Fin d → ℝ) (k : Fin d) :
    scaleUnitCube a b u k = a k + (b k - a k) * u k := rfl

@[fun_prop]
theorem continuous_scaleUnitCube {d : ℕ} (a b : Fin d → ℝ) : Continuous (scaleUnitCube a b) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun k ↦ continuous_const.add (continuous_const.mul (continuous_apply k)))

@[fun_prop]
theorem measurable_scaleUnitCube {d : ℕ} (a b : Fin d → ℝ) : Measurable (scaleUnitCube a b) :=
  (continuous_scaleUnitCube a b).measurable

theorem scaleUnitCube_mem_boxSet_of_mem_Icc {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k)
    {u : Fin d → ℝ} (hu : u ∈ Set.Icc (0 : Fin d → ℝ) 1) : scaleUnitCube a b u ∈ boxSet a b := by
  intro k; simp only [scaleUnitCube_apply, Set.mem_Icc]
  exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr (hab k)) (hu.1 k)],
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr (hab k)) (hu.2 k)]⟩

theorem scaleUnitCube_mem_boxSet_of_mem_unitCube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k)
    {u : Fin d → ℝ} (hu : u ∈ unitCube d) : scaleUnitCube a b u ∈ boxSet a b :=
  scaleUnitCube_mem_boxSet_of_mem_Icc hab
    ⟨fun k ↦ (mem_unitCube.mp hu k).1, fun k ↦ (mem_unitCube.mp hu k).2.le⟩

theorem scaleUnitCube_mem_boxIco_of_mem_unitCube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {u : Fin d → ℝ} (hu : u ∈ unitCube d) : scaleUnitCube a b u ∈ boxIco a b := by
  intro k; simp only [scaleUnitCube_apply, Set.mem_Ico]
  exact ⟨by nlinarith [sub_pos.mpr (hab k), (mem_unitCube.mp hu k).1],
    by nlinarith [sub_pos.mpr (hab k), (mem_unitCube.mp hu k).2]⟩

theorem scaleUnitCube_mem_boxIco_iff {d : ℕ} {a b c d' : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (u : Fin d → ℝ) :
    scaleUnitCube a b u ∈ boxIco c d' ↔
      u ∈ NumberTheory.Discrepancy.axisBox
        (fun k ↦ (c k - a k) / (b k - a k)) (fun k ↦ (d' k - a k) / (b k - a k)) := by
  simp only [mem_boxIco_iff, NumberTheory.Discrepancy.mem_axisBox, Set.mem_Ico, scaleUnitCube_apply]
  refine forall_congr' fun k ↦ ?_
  have hba : 0 < b k - a k := sub_pos.mpr (hab k)
  rw [div_le_iff₀ hba, lt_div_iff₀ hba]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Scaled QMC sample point `scaleUnitCube a b (ω (j + 1))` (using 1-based sequence indexing to
align with `NumberTheory.Discrepancy.seqPrefix`). -/
@[expose] def qmcSamplePoint (d : ℕ) (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (j : ℕ) :
    EuclideanSpace ℝ (Fin d) := scaleUnitCube a b (ω (j + 1))

theorem qmcSamplePoint_def (d : ℕ) (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (j : ℕ) :
    qmcSamplePoint d a b ω j = scaleUnitCube a b (ω (j + 1)) := rfl

@[simp, grind =]
theorem qmcSamplePoint_apply (d : ℕ) (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (j : ℕ) (k : Fin d) :
    qmcSamplePoint d a b ω j k = a k + (b k - a k) * ω (j + 1) k := rfl

/-- Halton low-discrepancy sample point scaled to `boxSet a b`. -/
@[expose] def haltonBoxPoint (d : ℕ) (a b : Fin d → ℝ) (j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  qmcSamplePoint d a b (NumberTheory.Discrepancy.haltonSeq d) j

theorem haltonBoxPoint_def (d : ℕ) (a b : Fin d → ℝ) (j : ℕ) :
    haltonBoxPoint d a b j = qmcSamplePoint d a b (NumberTheory.Discrepancy.haltonSeq d) j := rfl

theorem haltonBoxPoint_mem_boxSet {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) (j : ℕ) :
    haltonBoxPoint d a b j ∈ boxSet a b :=
  scaleUnitCube_mem_boxSet_of_mem_unitCube hab (NumberTheory.Discrepancy.haltonSeq_mem_unitCube d _)

theorem haltonBoxPoint_mem_boxIco {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (j : ℕ) :
    haltonBoxPoint d a b j ∈ boxIco a b :=
  scaleUnitCube_mem_boxIco_of_mem_unitCube hab (NumberTheory.Discrepancy.haltonSeq_mem_unitCube d _)

/-- Finset of indices `j : Fin K` whose scaled QMC sample points belong to `Ω`. -/
@[expose] def qmcInDomainFinset {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) : Finset (Fin K) := by
  classical exact Finset.univ.filter fun j ↦ qmcSamplePoint d a b ω j.1 ∈ Ω

theorem qmcInDomainFinset_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    qmcInDomainFinset Ω a b ω K = @Finset.filter (Fin K) (fun j ↦ qmcSamplePoint d a b ω j.1 ∈ Ω)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp, grind =]
theorem mem_qmcInDomainFinset_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} {ω : ℕ → Fin d → ℝ} {K : ℕ} {j : Fin K} :
    j ∈ qmcInDomainFinset Ω a b ω K ↔ qmcSamplePoint d a b ω j.1 ∈ Ω := by
  classical simp [qmcInDomainFinset_def]

theorem card_qmcInDomainFinset_le {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    (qmcInDomainFinset Ω a b ω K).card ≤ K := by
  classical rw [qmcInDomainFinset_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem card_qmcInDomainFinset_boxIco {d : ℕ} {a b c d' : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    (qmcInDomainFinset (boxIco c d') a b ω K).card = (@Finset.filter ℕ (fun m ↦ ω m ∈
      NumberTheory.Discrepancy.axisBox (fun k ↦ (c k - a k) / (b k - a k))
        (fun k ↦ (d' k - a k) / (b k - a k)))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 K)).card := by
  classical
  refine Finset.card_bij (fun (j : Fin K) _ ↦ j.1 + 1) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
  · intro j hj
    rw [mem_qmcInDomainFinset_iff, qmcSamplePoint_def, scaleUnitCube_mem_boxIco_iff hab] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩, hj⟩
  · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmI, hbox⟩; rw [Finset.mem_Icc] at hmI
    refine ⟨⟨m - 1, by omega⟩, ?_, by dsimp; omega⟩
    rwa [mem_qmcInDomainFinset_iff, qmcSamplePoint_def, show m - 1 + 1 = m by omega,
      scaleUnitCube_mem_boxIco_iff hab]

/-- Discrete QMC measure supported on the extracted in-domain QMC points inside `Ω` with equal
weights `boxVolume a b / K`. -/
@[expose] def qmcMeasure (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ j ∈ qmcInDomainFinset Ω a b ω K,
    ENNReal.ofReal (boxVolume a b / (K : ℝ)) • Measure.dirac (qmcSamplePoint d a b ω j.1)

theorem qmcMeasure_def (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    qmcMeasure d Ω a b ω K = ∑ j ∈ qmcInDomainFinset Ω a b ω K,
      ENNReal.ofReal (boxVolume a b / (K : ℝ)) • Measure.dirac (qmcSamplePoint d a b ω j.1) := rfl

instance isFiniteMeasure_qmcMeasure (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    IsFiniteMeasure (qmcMeasure d Ω a b ω K) := by
  refine ⟨?_⟩; rw [qmcMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp

private lemma support_qmcMeasure_subset_image (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    (qmcMeasure d Ω a b ω K).support ⊆
      (((qmcInDomainFinset Ω a b ω K).image fun j ↦ qmcSamplePoint d a b ω j.1) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  let S := (qmcInDomainFinset Ω a b ω K).image fun j ↦ qmcSamplePoint d a b ω j.1
  refine Measure.support_subset_of_isClosed S.finite_toSet.isClosed ?_
  rw [mem_ae_iff, qmcMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp only [smul_apply, smul_eq_mul, mul_eq_zero]; right
  rw [Measure.dirac_apply' _ S.finite_toSet.isClosed.isOpen_compl.measurableSet]
  exact Set.indicator_of_notMem (notMem_compl_iff.mpr (Finset.mem_coe.mpr
    (Finset.mem_image_of_mem _ hj))) 1

/-- The topological support of `qmcMeasure d Ω a b ω K` is always contained in `Ω`. -/
theorem support_qmcMeasure_subset (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    (qmcMeasure d Ω a b ω K).support ⊆ Ω :=
  (support_qmcMeasure_subset_image d Ω a b ω K).trans fun _ hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, hj, rfl⟩
    exact mem_qmcInDomainFinset_iff.mp hj

theorem support_qmcMeasure_subset_boxSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) (ω : ℕ → Fin d → ℝ)
    (hω : ∀ j, ω j ∈ Set.Icc (0 : Fin d → ℝ) 1) (K : ℕ) :
    (qmcMeasure d Ω a b ω K).support ⊆ boxSet a b :=
  (support_qmcMeasure_subset_image d Ω a b ω K).trans fun _ hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, _, rfl⟩
    exact scaleUnitCube_mem_boxSet_of_mem_Icc hab (hω (j.1 + 1))

theorem isBounded_support_qmcMeasure (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    Bornology.IsBounded (qmcMeasure d Ω a b ω K).support :=
  Finset.finite_toSet _ |>.isBounded.subset (support_qmcMeasure_subset_image d Ω a b ω K)

theorem qmcMeasure_restrict_eq_self (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    (qmcMeasure d Ω a b ω K).restrict Ω = qmcMeasure d Ω a b ω K :=
  Measure.restrict_eq_self_of_ae_mem (Filter.Eventually.mono
    (qmcMeasure d Ω a b ω K).support_mem_ae fun _ hx ↦ support_qmcMeasure_subset d Ω a b ω K hx)

theorem qmcMeasure_real_univ {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    (qmcMeasure d Ω a b ω K).real Set.univ =
      boxVolume a b * ((qmcInDomainFinset Ω a b ω K).card : ℝ) / (K : ℝ) := by
  rw [Measure.real, qmcMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (div_nonneg (boxVolume_nonneg hab) (Nat.cast_nonneg K))]
  ring

theorem qmcMeasure_real_support {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    (qmcMeasure d Ω a b ω K).real (qmcMeasure d Ω a b ω K).support =
      boxVolume a b * ((qmcInDomainFinset Ω a b ω K).card : ℝ) / (K : ℝ) := by
  rw [Measure.real, ← Set.univ_inter (qmcMeasure d Ω a b ω K).support,
    ← Measure.restrict_apply MeasurableSet.univ, restrict_support_eq, ← Measure.real]
  exact qmcMeasure_real_univ Ω hab ω K

/-- Every real-valued function is integrable against `qmcMeasure d Ω a b ω K`. -/
theorem integrable_qmcMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable f (qmcMeasure d Ω a b ω K) := by
  rw [qmcMeasure_def, integrable_finsetSum_measure]
  exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Exact sum formula for integration against `qmcMeasure d Ω a b ω K`. -/
theorem integral_qmcMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) (ω : ℕ → Fin d → ℝ) (K : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ∫ x, f x ∂(qmcMeasure d Ω a b ω K) =
      (boxVolume a b / (K : ℝ)) *
        ∑ j ∈ qmcInDomainFinset Ω a b ω K, f (qmcSamplePoint d a b ω j.1) := by
  rw [qmcMeasure_def, integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  simp_rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (boxVolume_nonneg hab) (Nat.cast_nonneg K)), smul_eq_mul,
    ← Finset.mul_sum]

end QmcMeasure

/-! ### 2. 3D Cheap QMC Compression and Cumulative Error Bounds -/

section QmcCompression3D

/-- QMC Chebyshev moment vector `m_j = (vol(B) / K) ∑_{Q_i ∈ Ω} p_j(Q_i)`. -/
@[expose] def qmcMomentVec (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) : Fin ((n + d).choose d) → ℝ :=
  momentVec (qmcMeasure d Ω a b ω K) (boxChebBasisFun d n a b)

theorem qmcMomentVec_def (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    qmcMomentVec d n Ω a b ω K = momentVec (qmcMeasure d Ω a b ω K) (boxChebBasisFun d n a b) := rfl

@[simp, grind =]
theorem qmcMomentVec_apply (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) (j : Fin ((n + d).choose d)) :
    qmcMomentVec d n Ω a b ω K j =
      momentVec (qmcMeasure d Ω a b ω K) (boxChebBasisFun d n a b) j := rfl

theorem qmcMomentVec_eq_sum (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) (ω : ℕ → Fin d → ℝ) (K : ℕ)
    (j : Fin ((n + d).choose d)) :
    qmcMomentVec d n Ω a b ω K j = (boxVolume a b / (K : ℝ)) * ∑ i ∈ qmcInDomainFinset Ω a b ω K,
      boxChebBasisFun d n a b j (qmcSamplePoint d a b ω i.1) := by
  rw [qmcMomentVec_apply, momentVec_apply_eq_integral, integral_qmcMeasure Ω hab]

/-- Compression weights `w_qmc = D(u) V m_qmc` at the `(n + 1)^d` tensorial Gauss–Chebyshev nodes
for the discrete QMC measure `qmcMeasure`. -/
@[expose] def qmcCheapWeights (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) : (Fin d → Fin (n + 1)) → ℝ :=
  cheapWeights (gaussChebBoxWeight d n) (boxChebBasisFun d n a b)
    (gaussChebBoxNode a b n) (qmcMomentVec d n Ω a b ω K)

theorem qmcCheapWeights_def (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) :
    qmcCheapWeights d n Ω a b ω K = cheapWeights (gaussChebBoxWeight d n)
      (boxChebBasisFun d n a b) (gaussChebBoxNode a b n) (qmcMomentVec d n Ω a b ω K) := rfl

@[simp, grind =]
theorem qmcCheapWeights_apply (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a b : Fin d → ℝ) (ω : ℕ → Fin d → ℝ) (K : ℕ) (i : Fin d → Fin (n + 1)) :
    qmcCheapWeights d n Ω a b ω K i = gaussChebBoxWeight d n i * ∑ j,
      boxChebBasisFun d n a b j (gaussChebBoxNode a b n i) * qmcMomentVec d n Ω a b ω K j := rfl

/-- **3D cheap QMC compression**: for any `Ω` and `boxSet a b` (`∀ k, a k < b k`), `n : ℕ`, and
Halton sequence parameter `K : ℕ`, the `(n + 1)^3`-point rule `(gaussChebBoxNode a b n, w_qmc)`
from `N = (n + 1) * (n + 2) * (n + 3) / 6` QMC Chebyshev moments integrates every polynomial in
`TauCeti.polynomialsDegLE (Fin 3) n` against `qmcMeasure 3 Ω a b (haltonSeq 3) K` exactly and
satisfies `‖w_qmc‖₁ ≤ √(π^3) ‖m_qmc‖₂`. -/
theorem qmc3_cheap_exact_and_l1_bound (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k) (K : ℕ) :
    let μ := qmcMeasure 3 Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K
    let w := qmcCheapWeights 3 n Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K
    let m := qmcMomentVec 3 n Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K
    Fintype.card (Fin 3 → Fin (n + 1)) = (n + 1) ^ 3 ∧
      Fintype.card (Fin ((n + 3).choose 3)) = (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ q ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x, q x ∂μ = ∑ i, w i * q (gaussChebBoxNode a b n i)) ∧
      ∑ i, |w i| ≤ Real.sqrt (Real.pi ^ 3) * Real.sqrt (∑ j, m j ^ 2) := by
  have hthm := thm2_1 (d := 3) (n := n)
    (μ := qmcMeasure 3 Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K)
    (lam := boxChebyshevMeasure a b) (p := boxChebBasisFun 3 n a b)
    (boxChebBasisFun_mem_polynomialsDegLE 3 n a b) (integral_boxChebBasisFun_mul hab)
    (gaussChebBoxWeight_pos 3 n) (fun q hq ↦ integral_poly_eq_sum_gaussChebBox a b hq)
    (fun q _ ↦ integrable_qmcMeasure Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K q)
  refine ⟨card_gaussChebBox_fin_three n, by rw [Fintype.card_fin, card_boundedDegree_fin_three],
    fun q hq ↦ by rw [← setIntegral_support_eq_integral]; exact hthm.1 q hq,
    by simpa [qmcCheapWeights_def, qmcMomentVec_def, boxChebyshevMeasure_real_support hab] using
      hthm.2⟩

/-- **3D QMC Christoffel `ℓ^1` bound**: when `Ω ⊆ boxSet a b` (`∀ k, a k < b k`),
`‖w_qmc‖₁ ≤ √(π^3) * (vol(B) * L / K) * √(sup_{x ∈ B} K_n(x, x))`. -/
theorem qmc3_christoffel_bound (n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k) (hΩ : Ω ⊆ boxSet a b) (K : ℕ) :
    let w := qmcCheapWeights 3 n Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K
    let L := (qmcInDomainFinset Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K).card
    ∑ i, |w i| ≤ Real.sqrt (Real.pi ^ 3) * (boxVolume a b * (L : ℝ) / (K : ℝ)) *
      Real.sqrt (sSup (boxChristoffelDiag a b n '' boxSet a b)) := by
  have hcor := cor_christoffel_bound (d := 3) (n := n)
    (μ := qmcMeasure 3 Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K)
    (lam := boxChebyshevMeasure a b) (p := boxChebBasisFun 3 n a b)
    (boxChebBasisFun_mem_polynomialsDegLE 3 n a b) (integral_boxChebBasisFun_mul hab)
    (gaussChebBoxWeight_pos 3 n) (fun q hq ↦ integral_poly_eq_sum_gaussChebBox a b hq)
    (by rw [support_boxChebyshevMeasure hab]
        exact (support_qmcMeasure_subset 3 Ω a b _ K).trans hΩ)
    (by rw [support_boxChebyshevMeasure hab]; exact (isCompact_boxSet a b).isBounded)
  rwa [boxChebyshevMeasure_real_support hab, qmcMeasure_real_support Ω (fun k ↦ (hab k).le) _ K,
    support_boxChebyshevMeasure hab, show christoffelDiag (boxChebBasisFun 3 n a b) =
      boxChristoffelDiag a b n from funext fun x ↦ (boxChristoffelDiag_eq_sum_fin a b n x).symm]
    at hcor

/-- **3D QMC cumulative continuous-function error estimate**: specialization of the repaired
cumulative error bound to `qmcMeasure 3 Ω a b (haltonSeq 3) K` and `boxChebyshevMeasure a b`. -/
theorem qmc3_error_estimate (n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k) (hΩ : Ω ⊆ boxSet a b) (K : ℕ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContinuousOn f (boxSet a b))
    (ftilde : (Fin 3 → Fin (n + 1)) → ℝ) (mtilde : Fin ((n + 3).choose 3) → ℝ) :
    let μ := qmcMeasure 3 Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K
    let w := qmcCheapWeights 3 n Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K
    let m := qmcMomentVec 3 n Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K
    let wtilde := cheapWeights (gaussChebBoxWeight 3 n) (boxChebBasisFun 3 n a b)
      (gaussChebBoxNode a b n) mtilde
    let hbdd : Bornology.IsBounded (boxSet a b) := (isCompact_boxSet a b).isBounded
    let E_n := bestUniformPolyError (boxSet a b) (isClosed_boxSet a b) hbdd n f hf
    let ε_f := ‖fun i ↦ f (gaussChebBoxNode a b n i) - ftilde i‖
    let ε_m := Real.sqrt (∑ j, (m j - mtilde j) ^ 2)
    |∫ x, f x ∂μ - ∑ i, wtilde i * ftilde i| ≤
      (μ.real Set.univ + ∑ i, |w i|) * E_n + (∑ i, |w i|) * ε_f +
        (Real.sqrt (∫ z in boxSet a b, f z ^ 2 ∂boxChebyshevMeasure a b) +
          Real.sqrt (Real.pi ^ 3) * (2 * E_n + ε_f)) * ε_m := by
  have hsupp_lam : (boxChebyshevMeasure a b).support = boxSet a b :=
    support_boxChebyshevMeasure hab
  have hbdd_lam : Bornology.IsBounded (boxChebyshevMeasure a b).support := by
    rw [hsupp_lam]; exact (isCompact_boxSet a b).isBounded
  have hf' : ContinuousOn f (boxChebyshevMeasure a b).support := by rwa [hsupp_lam]
  have hrep := prop_errest_repaired (d := 3) (n := n)
    (μ := qmcMeasure 3 Ω a b (NumberTheory.Discrepancy.haltonSeq 3) K)
    (lam := boxChebyshevMeasure a b) (p := boxChebBasisFun 3 n a b)
    (boxChebBasisFun_mem_polynomialsDegLE 3 n a b) (integral_boxChebBasisFun_mul hab)
    (gaussChebBoxWeight_pos 3 n) (fun i ↦ by
      rw [hsupp_lam]; exact gaussChebBoxNode_mem_boxSet (fun k ↦ (hab k).le) n i)
    (fun q hq ↦ integral_poly_eq_sum_gaussChebBox a b hq)
    (by rw [hsupp_lam]; exact (support_qmcMeasure_subset 3 Ω a b _ K).trans hΩ)
    hbdd_lam hf' ftilde mtilde
  rw [setIntegral_support_eq_integral, qmcMeasure_real_support Ω (fun k ↦ (hab k).le) _ K,
    ← qmcMeasure_real_univ Ω (fun k ↦ (hab k).le) _ K, boxChebyshevMeasure_real_support hab,
    show bestUniformPolyError (boxChebyshevMeasure a b).support
        (boxChebyshevMeasure a b).isClosed_support hbdd_lam n f hf' = bestUniformPolyError
        (boxSet a b) (isClosed_boxSet a b) (isCompact_boxSet a b).isBounded n f hf by
      simp only [bestUniformPolyError_def, hsupp_lam]] at hrep
  simpa only [hsupp_lam, qmcCheapWeights_def, qmcMomentVec_def] using hrep

end QmcCompression3D

/-! ### 3. Jordan-Measurable QMC Convergence and Asymptotic Stability -/

section QmcConvergence

private lemma exists_mem_frontier_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {K Ω : Set X} (hK : IsPreconnected K) (hx : (K ∩ Ω).Nonempty) (hy : (K ∩ Ωᶜ).Nonempty) :
    (K ∩ frontier Ω).Nonempty := by
  by_contra hdisj
  have hsub : K ⊆ interior Ω ∪ interior Ωᶜ := fun z hz ↦ by
    have hnot : z ∉ frontier Ω := fun hzf ↦ hdisj ⟨z, hz, hzf⟩
    by_cases hzΩ : z ∈ Ω
    · left; by_contra hzint; exact hnot ⟨subset_closure hzΩ, hzint⟩
    · right; by_contra hzint
      exact hnot ⟨by simpa only [interior_compl, Set.mem_compl_iff, not_not] using hzint,
        fun hi ↦ hzΩ (interior_subset hi)⟩
  obtain ⟨x, hxK, hxΩ⟩ := hx; obtain ⟨y, hyK, hyΩ⟩ := hy
  rcases hK.subset_or_subset isOpen_interior isOpen_interior (by
      rw [Set.disjoint_iff]; exact fun z ⟨h1, h2⟩ ↦ (interior_subset h2) (interior_subset h1))
      hsub with hK1 | hK2
  · exact hyΩ (interior_subset (hK1 hyK))
  · exact (interior_subset (hK2 hxK)) hxΩ

private def gridLo {d : ℕ} (a b : Fin d → ℝ) (m : ℕ) (g : Fin d → Fin m) (k : Fin d) : ℝ :=
  a k + ((g k).1 : ℝ) * ((b k - a k) / (m : ℝ))

private def gridHi {d : ℕ} (a b : Fin d → ℝ) (m : ℕ) (g : Fin d → Fin m) (k : Fin d) : ℝ :=
  a k + (((g k).1 + 1 : ℕ) : ℝ) * ((b k - a k) / (m : ℝ))

private def gridBox {d : ℕ} (a b : Fin d → ℝ) (m : ℕ) (g : Fin d → Fin m) :
    Set (EuclideanSpace ℝ (Fin d)) := boxIco (gridLo a b m g) (gridHi a b m g)

private lemma gridLo_lt_gridHi {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {m : ℕ} (hm : 1 ≤ m) (g : Fin d → Fin m) (k : Fin d) :
    gridLo a b m g k < gridHi a b m g k := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hstep : ((g k).1 : ℝ) < (((g k).1 + 1 : ℕ) : ℝ) := by push_cast; linarith
  linarith [mul_lt_mul_of_pos_right hstep (div_pos (sub_pos.mpr (hab k)) hmpos),
    show gridLo a b m g k = a k + ((g k).1 : ℝ) * ((b k - a k) / (m : ℝ)) from rfl,
    show gridHi a b m g k = a k + (((g k).1 + 1 : ℕ) : ℝ) * ((b k - a k) / (m : ℝ)) from rfl]

private lemma a_le_gridLo {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k)
    {m : ℕ} (hm : 1 ≤ m) (g : Fin d → Fin m) (k : Fin d) : a k ≤ gridLo a b m g k := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [gridLo]
  linarith [mul_nonneg (Nat.cast_nonneg (g k).1) (div_nonneg (sub_nonneg.mpr (hab k)) hmpos.le)]

private lemma gridHi_le_b {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k)
    {m : ℕ} (hm : 1 ≤ m) (g : Fin d → Fin m) (k : Fin d) : gridHi a b m g k ≤ b k := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hprod : (b k - a k) * ((((g k).1 + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ b k - a k :=
    mul_le_of_le_one_right (sub_nonneg.mpr (hab k))
      ((div_le_one hmpos).mpr (by exact_mod_cast (g k).isLt))
  rw [gridHi]; linarith [show (((g k).1 + 1 : ℕ) : ℝ) * ((b k - a k) / (m : ℝ)) =
    (b k - a k) * ((((g k).1 + 1 : ℕ) : ℝ) / (m : ℝ)) by ring]

private lemma pairwise_disjoint_gridBox {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ k, a k ≤ b k)
    {m : ℕ} (hm : 1 ≤ m) :
    Pairwise fun g₁ g₂ ↦ Disjoint (gridBox a b m g₁) (gridBox a b m g₂) := by
  intro g₁ g₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨k, hk⟩ : ∃ k, g₁ k ≠ g₂ k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 := mem_boxIco_iff.mp hx₁ k; have h2 := mem_boxIco_iff.mp hx₂ k
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hlt
  · have hbd : gridHi a b m g₁ k ≤ gridLo a b m g₂ k := by
      rw [gridHi, gridLo]; linarith [mul_le_mul_of_nonneg_right
        (by exact_mod_cast hlt : (((g₁ k).1 + 1 : ℕ) : ℝ) ≤ ((g₂ k).1 : ℝ))
        (div_nonneg (sub_nonneg.mpr (hab k)) hmpos.le)]
    linarith [h1.2, h2.1]
  · have hbd : gridHi a b m g₂ k ≤ gridLo a b m g₁ k := by
      rw [gridHi, gridLo]; linarith [mul_le_mul_of_nonneg_right
        (by exact_mod_cast hlt : (((g₂ k).1 + 1 : ℕ) : ℝ) ≤ ((g₁ k).1 : ℝ))
        (div_nonneg (sub_nonneg.mpr (hab k)) hmpos.le)]
    linarith [h2.2, h1.1]

private lemma iUnion_gridBox_eq_boxIco {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {m : ℕ} (hm : 1 ≤ m) : ⋃ g : Fin d → Fin m, gridBox a b m g = boxIco a b := by
  ext x; simp only [Set.mem_iUnion, gridBox, mem_boxIco_iff]
  refine ⟨fun ⟨g, hg⟩ k ↦ ⟨(a_le_gridLo (fun j ↦ (hab j).le) hm g k).trans (hg k).1,
      (hg k).2.trans_le (gridHi_le_b (fun j ↦ (hab j).le) hm g k)⟩, fun hx ↦ ?_⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hidx : ∀ k, ⌊(m : ℝ) * ((x k - a k) / (b k - a k))⌋₊ < m := fun k ↦ by
    have hba := sub_pos.mpr (hab k)
    have hlt1 : (x k - a k) / (b k - a k) < 1 := (div_lt_one hba).mpr (by linarith [(hx k).2])
    exact (Nat.floor_lt (mul_nonneg hmpos.le
      (div_nonneg (sub_nonneg.mpr (hx k).1) hba.le))).mpr (by nlinarith)
  refine ⟨fun k ↦ ⟨⌊(m : ℝ) * ((x k - a k) / (b k - a k))⌋₊, hidx k⟩, fun k ↦ ?_⟩
  have hba := sub_pos.mpr (hab k)
  have hfl := Nat.floor_le (mul_nonneg hmpos.le (div_nonneg (sub_nonneg.mpr (hx k).1) hba.le))
  have hfl1 := Nat.lt_floor_add_one ((m : ℝ) * ((x k - a k) / (b k - a k)))
  have hmul : ((m : ℝ) * ((x k - a k) / (b k - a k))) * ((b k - a k) / (m : ℝ)) = x k - a k := by
    field_simp [hmpos.ne', hba.ne']
  rw [gridLo, gridHi]
  refine ⟨by linarith [(mul_le_mul_of_nonneg_right hfl (div_nonneg hba.le hmpos.le)).trans_eq hmul],
    ?_⟩
  have hlt2 : (m : ℝ) * ((x k - a k) / (b k - a k)) <
      (((⌊(m : ℝ) * ((x k - a k) / (b k - a k))⌋₊ + 1 : ℕ) : ℝ)) := by push_cast; exact hfl1
  linarith [mul_lt_mul_of_pos_right hlt2 (div_pos hba hmpos)]

private lemma dist_le_on_gridBox {d : ℕ} (hd : 1 ≤ d) {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {m : ℕ} (hm : 1 ≤ m) {Lmax : ℝ} (hLmax : ∀ k, b k - a k ≤ Lmax)
    (g : Fin d → Fin m) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridBox a b m g) (hy : y ∈ gridBox a b m g) :
    dist x y ≤ Real.sqrt (d : ℝ) * Lmax / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hLnn : 0 ≤ Lmax := (sub_pos.mpr (hab ⟨0, hd⟩)).le.trans (hLmax ⟨0, hd⟩)
  have hcoord : ∀ k, |x k - y k| ≤ Lmax / (m : ℝ) := fun k ↦ by
    have h1 := mem_boxIco_iff.mp hx k; have h2 := mem_boxIco_iff.mp hy k
    have hdiff : gridHi a b m g k - gridLo a b m g k = (b k - a k) / (m : ℝ) := by
      rw [gridHi, gridLo]; push_cast; ring
    have hbound := div_le_div_of_nonneg_right (hLmax k) hmpos.le
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsq : dist x y ^ 2 ≤ (Real.sqrt (d : ℝ) * Lmax / (m : ℝ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ k : Fin d, dist (x k) (y k) ^ 2 = ∑ k : Fin d, (x k - y k) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Real.dist_eq, sq_abs]
      _ ≤ ∑ _k : Fin d, (Lmax / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun k _ ↦
          (sq_abs (x k - y k)) ▸ pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
      _ = (Real.sqrt (d : ℝ) * Lmax / (m : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))

/-- Bound on the QMC frequency error of any subbox `boxIco c d' ⊆ boxSet a b` in terms of
`seqExtremeDiscrepancy ω K`. -/
theorem qmcMeasure_boxIco_real_sub_volume_le {d : ℕ} {a b c d' : Fin d → ℝ}
    (hab : ∀ k, a k < b k) (hac : ∀ k, a k ≤ c k) (hcd : ∀ k, c k ≤ d' k)
    (hdb : ∀ k, d' k ≤ b k) (ω : ℕ → Fin d → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    |(qmcMeasure d (boxIco c d') a b ω K).real Set.univ - volume.real (boxIco c d')| ≤
      boxVolume a b * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω K := by
  classical
  let u₀ : Fin d → ℝ := fun k ↦ (c k - a k) / (b k - a k)
  let u₁ : Fin d → ℝ := fun k ↦ (d' k - a k) / (b k - a k)
  have hu₀₁ : ∀ k, u₀ k ≤ u₁ k := fun k ↦
    div_le_div_of_nonneg_right (sub_le_sub_right (hcd k) (a k)) (sub_pos.mpr (hab k)).le
  have hdisc :=
    NumberTheory.Discrepancy.abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy ω hK
      ⟨fun k ↦ div_nonneg (sub_nonneg.mpr (hac k)) (sub_pos.mpr (hab k)).le,
       fun k ↦ (div_le_one (sub_pos.mpr (hab k))).mpr (by linarith [hdb k, hcd k])⟩
      ⟨fun k ↦ div_nonneg (sub_nonneg.mpr ((hac k).trans (hcd k))) (sub_pos.mpr (hab k)).le,
       fun k ↦ (div_le_one (sub_pos.mpr (hab k))).mpr (by linarith [hdb k])⟩ hu₀₁
  have hvol : boxVolume a b * volume.real (NumberTheory.Discrepancy.axisBox u₀ u₁) =
      volume.real (boxIco c d') := by
    rw [boxVolume_def, NumberTheory.Discrepancy.volume_real_axisBox hu₀₁, volume_real_boxIco hcd,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      have hba : b k - a k ≠ 0 := (sub_pos.mpr (hab k)).ne'
      dsimp [u₀, u₁]; field_simp [hba]; ring
  rw [qmcMeasure_real_univ (boxIco c d') (fun k ↦ (hab k).le) ω K,
    show (qmcInDomainFinset (boxIco c d') a b ω K).card = ((Finset.Icc 1 K).filter fun m ↦
        ω m ∈ NumberTheory.Discrepancy.axisBox u₀ u₁).card by
      convert card_qmcInDomainFinset_boxIco hab ω K, ← hvol,
    show boxVolume a b * (((Finset.Icc 1 K).filter fun m ↦
          ω m ∈ NumberTheory.Discrepancy.axisBox u₀ u₁).card : ℝ) / (K : ℝ) -
        boxVolume a b * volume.real (NumberTheory.Discrepancy.axisBox u₀ u₁) =
      boxVolume a b * ((((Finset.Icc 1 K).filter fun m ↦
        ω m ∈ NumberTheory.Discrepancy.axisBox u₀ u₁).card : ℝ) / (K : ℝ) -
        volume.real (NumberTheory.Discrepancy.axisBox u₀ u₁)) by ring,
    abs_mul, abs_of_nonneg (boxVolume_nonneg fun k ↦ (hab k).le)]
  exact mul_le_mul_of_nonneg_left hdisc (boxVolume_nonneg fun k ↦ (hab k).le)

private lemma tendsto_integral_qmcMeasure_dim0 {Ω : Set (EuclideanSpace ℝ (Fin 0))}
    {a b : Fin 0 → ℝ} (hab : ∀ k, a k < b k) (ω : ℕ → Fin 0 → ℝ)
    (f : EuclideanSpace ℝ (Fin 0) → ℝ) :
    Filter.Tendsto (fun K ↦ ∫ x, f x ∂(qmcMeasure 0 Ω a b ω K))
      Filter.atTop (nhds (∫ x in Ω, f x)) := by
  classical
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
  dsimp only; symm; rw [integral_qmcMeasure Ω (fun k ↦ (hab k).le) ω K f]
  have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 :=
    volume_euclideanSpace_eq_dirac (Fin 0)
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Ω
  · have hall : qmcInDomainFinset Ω a b ω K = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_qmcInDomainFinset_iff.mpr (Subsingleton.elim (qmcSamplePoint 0 a b ω j.1) 0 ▸ h0)
    have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show boxVolume a b = 1 by simp [boxVolume_def], Finset.sum_congr rfl fun j _ ↦
        by rw [Subsingleton.elim (qmcSamplePoint 0 a b ω j.1) 0],
      Finset.sum_const, hall, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (1 / (K : ℝ)) * ((K : ℝ) * f 0) = f 0 by field_simp [hKpos],
      hvol_eq, Measure.restrict_eq_self_of_ae_mem (by simpa [mem_ae_iff] using h0), integral_dirac]
  · have hcard0 : qmcInDomainFinset Ω a b ω K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun j h ↦ h0
        (Subsingleton.elim (qmcSamplePoint 0 a b ω j.1) 0 ▸ mem_qmcInDomainFinset_iff.mp h)
    rw [hcard0, Finset.sum_empty, mul_zero, hvol_eq, setIntegral_dirac f 0 Ω]; simp [h0]

private lemma abs_sum5_le (a b c d e : ℝ) :
    |a + b + c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_sub (a + b + c + d) e, abs_add_le (a + b + c) d, abs_add_le (a + b) c,
    abs_add_le a b]

/-- **Jordan-measurable QMC convergence**: for any uniformly distributed sequence `ω` in `[0, 1)^d`,
any measurable `Ω ⊆ boxSet a b` (`∀ k, a k < b k`) with `volume (frontier Ω) = 0`, and any `f`
continuous on `boxSet a b`, the QMC integrals `∫ x, f x ∂(qmcMeasure d Ω a b ω K)` converge to
`∫ x in Ω, f x` as `K → ∞`. -/
theorem tendsto_integral_qmcMeasure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fr : volume (frontier Ω) = 0)
    {ω : ℕ → Fin d → ℝ} (hω_ud : NumberTheory.Discrepancy.IsUniformlyDistributedCube ω)
    (hω_cube : ∀ j, ω j ∈ unitCube d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (boxSet a b)) :
    Filter.Tendsto (fun K ↦ ∫ x, f x ∂(qmcMeasure d Ω a b ω K))
      Filter.atTop (nhds (∫ x in Ω, f x)) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact tendsto_integral_qmcMeasure_dim0 hab ω f
  have hcompB : IsCompact (boxSet a b) := isCompact_boxSet a b
  obtain ⟨x_M, _, hx_M_max⟩ := hcompB.exists_isMaxOn (nonempty_boxSet fun k ↦ (hab k).le) hf.abs
  let M_f : ℝ := |f x_M|
  have hM_f_nn : 0 ≤ M_f := abs_nonneg _
  have hM_f_le : ∀ x ∈ boxSet a b, |f x| ≤ M_f := fun _ hx ↦ hx_M_max hx
  have hvolB_pos : 0 < boxVolume a b := boxVolume_pos hab
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε' : ℝ := ε / (2 * boxVolume a b + 4 * M_f + 2)
  have hden_pos : 0 < 2 * boxVolume a b + 4 * M_f + 2 := by positivity
  have hε'_pos : 0 < ε' := div_pos hε hden_pos
  obtain ⟨η, hη_pos, hη_bound⟩ :=
    Metric.uniformContinuousOn_iff.mp (hcompB.uniformContinuousOn_of_continuous hf) ε' hε'_pos
  have hfr_comp : IsCompact (frontier Ω) := hcompB.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (closure_minimal hΩ_sub (isClosed_boxSet a b)))
  have htend_ct :
      Filter.Tendsto (fun r ↦ volume (Metric.cthickening r (frontier Ω))) (𝓝 0) (𝓝 0) := by
    simpa [hΩ_fr] using tendsto_measure_cthickening_of_isCompact (μ := volume) hfr_comp
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ :
      ∃ r₀ > 0, volume (Metric.cthickening r₀ (frontier Ω)) < ENNReal.ofReal ε' := by
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
      (htend_ct.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε'_pos)))
    refine ⟨δ₁ / 2, half_pos hδ₁_pos, hδ₁ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁_pos)]; linarith
  let Lmax : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun k ↦ b k - a k)
  have hLmax : ∀ k, b k - a k ≤ Lmax := fun k ↦
    Finset.le_sup' (fun j ↦ b j - a j) (Finset.mem_univ k)
  let δ_target : ℝ := min (η / 2) r₀
  have hδ_target_pos : 0 < δ_target := lt_min (half_pos hη_pos) hr₀_pos
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (Real.sqrt (d : ℝ) * Lmax / δ_target)
  have hm1 : 1 ≤ m := by
    by_contra hm0; obtain rfl : m = 0 := by omega
    linarith [div_nonneg (mul_nonneg (Real.sqrt_nonneg (d : ℝ))
      ((sub_pos.mpr (hab ⟨0, hd⟩)).le.trans (hLmax ⟨0, hd⟩))) hδ_target_pos.le]
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hδm_le : Real.sqrt (d : ℝ) * Lmax / (m : ℝ) ≤ δ_target := by
    rw [div_le_iff₀ hmpos]; have h1 := mul_lt_mul_of_pos_right hm_gt hδ_target_pos
    rw [div_mul_cancel₀ _ hδ_target_pos.ne'] at h1; linarith
  have hδm_η : Real.sqrt (d : ℝ) * Lmax / (m : ℝ) < η :=
    hδm_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_pos))
  have hδm_r₀ : Real.sqrt (d : ℝ) * Lmax / (m : ℝ) ≤ r₀ := hδm_le.trans (min_le_right _ _)
  let I_set := Finset.univ.filter fun g : Fin d → Fin m ↦ gridBox a b m g ⊆ Ω
  let B_set := Finset.univ.filter fun g : Fin d → Fin m ↦
    (gridBox a b m g ∩ Ω).Nonempty ∧ (gridBox a b m g ∩ Ωᶜ).Nonempty
  have hG_sub_box : ∀ g, gridBox a b m g ⊆ boxSet a b := fun g _ hx k ↦
    ⟨(a_le_gridLo (fun j ↦ (hab j).le) hm1 g k).trans (mem_boxIco_iff.mp hx k).1,
     (mem_boxIco_iff.mp hx k).2.le.trans (gridHi_le_b (fun j ↦ (hab j).le) hm1 g k)⟩
  have hdisj_grid := pairwise_disjoint_gridBox a b (fun k ↦ (hab k).le) hm1
  let I_union : Set (EuclideanSpace ℝ (Fin d)) := ⋃ g ∈ I_set, gridBox a b m g
  let B_union : Set (EuclideanSpace ℝ (Fin d)) := ⋃ g ∈ B_set, gridBox a b m g
  have hI_sub_Ω : I_union ⊆ Ω := fun _ hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hg, hxg⟩; exact (Finset.mem_filter.mp hg).2 hxg
  have hΩ_cover : Ω ∩ boxIco a b ⊆ I_union ∪ B_union := fun x ⟨hxΩ, hxIco⟩ ↦ by
    have hx_iU : x ∈ ⋃ g : Fin d → Fin m, gridBox a b m g := by
      rwa [iUnion_gridBox_eq_boxIco hab hm1]
    rcases Set.mem_iUnion.mp hx_iU with ⟨g, hxg⟩
    by_cases hsub : gridBox a b m g ⊆ Ω
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hsub⟩) hxg)
    · rcases Set.not_subset.mp hsub with ⟨y, hyG, hyΩ⟩
      exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨Finset.mem_univ g, ⟨x, hxg, hxΩ⟩, ⟨y, hyG, hyΩ⟩⟩) hxg)
  have hB_union_sub : B_union ⊆ Metric.cthickening r₀ (frontier Ω) := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hg, hxg⟩; rw [Finset.mem_filter] at hg
    obtain ⟨z, hzG, hzfr⟩ :=
      exists_mem_frontier_of_isPreconnected (convex_boxIco _ _).isPreconnected hg.2.1 hg.2.2
    exact Metric.mem_cthickening_of_dist_le x z r₀ (frontier Ω) hzfr
      ((dist_le_on_gridBox hd hab hm1 hLmax g hxg hzG).trans hδm_r₀)
  have hvol_B_union : volume.real B_union ≤ ε' :=
    ENNReal.toReal_le_of_le_ofReal hε'_pos.le ((measure_mono hB_union_sub).trans hr₀_lt.le)
  have hvol_union : ∀ S : Finset (Fin d → Fin m),
      ∑ g ∈ S, volume.real (gridBox a b m g) = volume.real (⋃ g ∈ S, gridBox a b m g) := fun S ↦ by
    rw [Measure.real, measure_biUnion_finset (fun _ _ _ _ h ↦ hdisj_grid h)
      (fun _ _ ↦ measurableSet_boxIco _ _), ENNReal.toReal_sum fun g _ ↦
        ((measure_mono (hG_sub_box g)).trans_lt hcompB.measure_lt_top).ne]; rfl
  have hvol_I_le : ∑ g ∈ I_set, volume.real (gridBox a b m g) ≤ boxVolume a b := by
    rw [hvol_union I_set, boxVolume_eq_volume_real fun k ↦ (hab k).le]
    exact measureReal_mono (hI_sub_Ω.trans hΩ_sub) hcompB.measure_lt_top.ne
  choose x_g hx_g using fun g ↦ nonempty_boxIco (gridLo_lt_gridHi hab hm1 g)
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hmpos d
  let δ_disc : ℝ := ε' / ((m : ℝ) ^ d * boxVolume a b)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
    ((NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy ω).mp
      hω_ud) δ_disc (div_pos hε'_pos (mul_pos hmd_pos hvolB_pos))
  refine ⟨max K₀ 1, fun K hK ↦ ?_⟩
  have hK1 : 1 ≤ K := (le_max_right K₀ 1).trans hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hdisc_bound : (m : ℝ) ^ d * boxVolume a b *
      NumberTheory.Discrepancy.seqExtremeDiscrepancy ω K ≤ ε' := by
    have hlt := hK₀ K ((le_max_left K₀ 1).trans hK)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg ω K)] at hlt
    exact (mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hmd_pos.le hvolB_pos.le)).trans_eq
      (by dsimp [δ_disc]; field_simp [hmd_pos.ne', hvolB_pos.ne'])
  let μG := fun g ↦ qmcMeasure d (gridBox a b m g) a b ω K
  let volG := fun g ↦ volume.real (gridBox a b m g)
  let qmcG := fun g ↦ ∫ x, f x ∂(μG g)
  let lebG := fun g ↦ ∫ x in gridBox a b m g, f x
  have hQMC_box_err : ∀ g, |(μG g).real Set.univ - volG g| ≤
      boxVolume a b * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω K := fun g ↦
    qmcMeasure_boxIco_real_sub_volume_le hab (fun k ↦ a_le_gridLo (fun j ↦ (hab j).le) hm1 g k)
      (fun k ↦ (gridLo_lt_gridHi hab hm1 g k).le)
      (fun k ↦ gridHi_le_b (fun j ↦ (hab j).le) hm1 g k) ω hK1
  have hI_meas : MeasurableSet I_union :=
    Finset.measurableSet_biUnion I_set fun _ _ ↦ measurableSet_boxIco _ _
  have hB_meas : MeasurableSet B_union :=
    Finset.measurableSet_biUnion B_set fun _ _ ↦ measurableSet_boxIco _ _
  have hf_int_Ω : IntegrableOn f Ω volume := (hf.integrableOn_compact hcompB).mono_set hΩ_sub
  have hLeb_split : ∫ x in Ω, f x = (∑ g ∈ I_set, lebG g) + ∫ x in Ω \ I_union, f x := by
    dsimp only [lebG]
    rw [← integral_biUnion_finset (s := fun g ↦ gridBox a b m g) I_set
      (fun _ _ ↦ measurableSet_boxIco _ _) (fun _ _ _ _ h ↦ hdisj_grid h)
      fun g _ ↦ (hf.integrableOn_compact hcompB).mono_set (hG_sub_box g)]
    simpa only [Set.inter_eq_right.mpr hI_sub_Ω] using
      (integral_inter_add_sdiff hI_meas hf_int_Ω).symm
  have hLeb_rem : |∫ x in Ω \ I_union, f x| ≤ M_f * ε' := by
    have hsplit_rem := integral_inter_add_sdiff hB_meas
      (hf_int_Ω.mono_set (sdiff_subset : Ω \ I_union ⊆ Ω))
    rw [setIntegral_measure_zero f (measure_mono_null ((fun _ ⟨⟨h1, h2⟩, h3⟩ ↦
        ⟨hΩ_sub h1, fun hi ↦ (hΩ_cover ⟨h1, hi⟩).elim h2 h3⟩) :
          (Ω \ I_union) \ B_union ⊆ boxSet a b \ boxIco a b)
      (volume_boxSet_sdiff_boxIco fun k ↦ (hab k).le)), add_zero] at hsplit_rem
    have hfin_int : volume ((Ω \ I_union) ∩ B_union) ≠ ⊤ := ((measure_mono
      ((Set.inter_subset_left.trans sdiff_subset).trans hΩ_sub)).trans_lt hcompB.measure_lt_top).ne
    rw [← hsplit_rem]
    calc |∫ x in (Ω \ I_union) ∩ B_union, f x|
        ≤ ∫ x in (Ω \ I_union) ∩ B_union, |f x| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in (Ω \ I_union) ∩ B_union, M_f := setIntegral_mono_on
          ((hf_int_Ω.mono_set (Set.inter_subset_left.trans sdiff_subset)).abs)
          (integrableOn_const (hs := hfin_int)) ((hΩ_meas.diff hI_meas).inter hB_meas)
          fun x hx ↦ hM_f_le x (hΩ_sub hx.1.1)
      _ ≤ M_f * ε' := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left ((measureReal_mono Set.inter_subset_right
            ((measure_mono hB_union_sub).trans hr₀_lt.le |>.trans_lt
              ENNReal.ofReal_lt_top).ne).trans hvol_B_union) hM_f_nn
  let F_I := I_set.biUnion fun g ↦ qmcInDomainFinset (gridBox a b m g) a b ω K
  let F_rem := qmcInDomainFinset Ω a b ω K \ F_I
  have hF_I_sub : F_I ⊆ qmcInDomainFinset Ω a b ω K := fun _ hj ↦ by
    rcases Finset.mem_biUnion.mp hj with ⟨g, hg, hjg⟩
    exact mem_qmcInDomainFinset_iff.mpr
      (hI_sub_Ω (Set.mem_biUnion hg (mem_qmcInDomainFinset_iff.mp hjg)))
  have hF_disj : (I_set : Set (Fin d → Fin m)).PairwiseDisjoint
      (fun g ↦ qmcInDomainFinset (gridBox a b m g) a b ω K) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp (hdisj_grid hne)
      (mem_qmcInDomainFinset_iff.mp h1) (mem_qmcInDomainFinset_iff.mp h2)
  have hF_rem_sub : F_rem ⊆ B_set.biUnion fun g ↦ qmcInDomainFinset (gridBox a b m g) a b ω K := by
    intro j hj; rw [Finset.mem_sdiff] at hj
    rcases hΩ_cover ⟨mem_qmcInDomainFinset_iff.mp hj.1,
        scaleUnitCube_mem_boxIco_of_mem_unitCube hab (hω_cube (j.1 + 1))⟩ with hI | hB
    · exfalso; rcases Set.mem_iUnion₂.mp hI with ⟨g, hg, hjg⟩
      exact hj.2 (Finset.mem_biUnion.mpr ⟨g, hg, mem_qmcInDomainFinset_iff.mpr hjg⟩)
    · rcases Set.mem_iUnion₂.mp hB with ⟨g, hg, hjg⟩
      exact Finset.mem_biUnion.mpr ⟨g, hg, mem_qmcInDomainFinset_iff.mpr hjg⟩
  have hQMC_split : ∫ x, f x ∂(qmcMeasure d Ω a b ω K) = (∑ g ∈ I_set, qmcG g) +
      (boxVolume a b / (K : ℝ)) * ∑ j ∈ F_rem, f (qmcSamplePoint d a b ω j.1) := by
    rw [integral_qmcMeasure Ω (fun k ↦ (hab k).le) ω K f, ← Finset.sum_sdiff hF_I_sub,
      mul_add, add_comm, Finset.sum_biUnion hF_disj, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun g _ ↦
      (integral_qmcMeasure (gridBox a b m g) (fun k ↦ (hab k).le) ω K f).symm)
  have hQMC_I_mass : ∑ g ∈ I_set, (μG g).real Set.univ ≤ boxVolume a b := by
    rw [show ∑ g ∈ I_set, (μG g).real Set.univ = (boxVolume a b / (K : ℝ)) * (F_I.card : ℝ) by
      rw [Finset.card_biUnion hF_disj, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by
        rw [qmcMeasure_real_univ _ (fun k ↦ (hab k).le) ω K]; ring]
    have hcard : (F_I.card : ℝ) ≤ (K : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ F_I)
    exact (mul_le_mul_of_nonneg_left hcard (div_nonneg hvolB_pos.le hKpos.le)).trans_eq
      (by field_simp [hKpos.ne'])
  have hQMC_rem_bound :
      |(boxVolume a b / (K : ℝ)) * ∑ j ∈ F_rem, f (qmcSamplePoint d a b ω j.1)| ≤ 2 * M_f * ε' := by
    have hcoeff_nn : 0 ≤ boxVolume a b / (K : ℝ) := div_nonneg hvolB_pos.le hKpos.le
    have hsum_abs : |∑ j ∈ F_rem, f (qmcSamplePoint d a b ω j.1)| ≤ (F_rem.card : ℝ) * M_f :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j hj ↦ hM_f_le _ (hΩ_sub
        (mem_qmcInDomainFinset_iff.mp (Finset.mem_sdiff.mp hj).1))).trans_eq (by simp [F_rem])
    have hB_qmc_sum : (boxVolume a b / (K : ℝ)) *
        ∑ g ∈ B_set, ((qmcInDomainFinset (gridBox a b m g) a b ω K).card : ℝ) ≤ 2 * ε' := by
      rw [show (boxVolume a b / (K : ℝ)) *
            ∑ g ∈ B_set, ((qmcInDomainFinset (gridBox a b m g) a b ω K).card : ℝ) =
            ∑ g ∈ B_set, (μG g).real Set.univ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by
            rw [qmcMeasure_real_univ _ (fun k ↦ (hab k).le) ω K]; ring]
      calc ∑ g ∈ B_set, (μG g).real Set.univ
          ≤ ∑ g ∈ B_set,
              (volG g + boxVolume a b * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω K) :=
            Finset.sum_le_sum fun g _ ↦ by linarith [(abs_le.mp (hQMC_box_err g)).2]
        _ ≤ ε' + (m : ℝ) ^ d *
              (boxVolume a b * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω K) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            exact add_le_add ((hvol_union B_set).symm ▸ hvol_B_union) (mul_le_mul_of_nonneg_right
              (by simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ B_set))
              (mul_nonneg hvolB_pos.le (NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg ω K)))
        _ ≤ 2 * ε' := by linarith [hdisc_bound]
    rw [abs_mul, abs_of_nonneg hcoeff_nn]
    calc (boxVolume a b / (K : ℝ)) * |∑ j ∈ F_rem, f (qmcSamplePoint d a b ω j.1)|
        ≤ ((boxVolume a b / (K : ℝ)) * ∑ g ∈ B_set,
            ((qmcInDomainFinset (gridBox a b m g) a b ω K).card : ℝ)) * M_f := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hsum_abs.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_card hF_rem_sub).trans Finset.card_biUnion_le)
            hM_f_nn)) hcoeff_nn
      _ ≤ 2 * M_f * ε' := (mul_le_mul_of_nonneg_right hB_qmc_sum hM_f_nn).trans_eq (by ring)
  have hI_qmc_diff :
      |∑ g ∈ I_set, (qmcG g - f (x_g g) * (μG g).real Set.univ)| ≤ ε' * boxVolume a b := by
    calc |∑ g ∈ I_set, (qmcG g - f (x_g g) * (μG g).real Set.univ)|
        ≤ ∑ g ∈ I_set, |qmcG g - f (x_g g) * (μG g).real Set.univ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ I_set, ε' * (μG g).real Set.univ := Finset.sum_le_sum fun g _ ↦ by
          have hcoeff_nn : 0 ≤ boxVolume a b / (K : ℝ) := div_nonneg hvolB_pos.le hKpos.le
          dsimp only [qmcG, μG]
          rw [integral_qmcMeasure (gridBox a b m g) (fun k ↦ (hab k).le) ω K f,
            qmcMeasure_real_univ (gridBox a b m g) (fun k ↦ (hab k).le) ω K,
            show (boxVolume a b / (K : ℝ)) * (∑ j ∈ qmcInDomainFinset (gridBox a b m g) a b ω K,
                f (qmcSamplePoint d a b ω j.1)) - f (x_g g) * (boxVolume a b *
                ((qmcInDomainFinset (gridBox a b m g) a b ω K).card : ℝ) / (K : ℝ)) =
              (boxVolume a b / (K : ℝ)) * ∑ j ∈ qmcInDomainFinset (gridBox a b m g) a b ω K,
                (f (qmcSamplePoint d a b ω j.1) - f (x_g g)) by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring,
            abs_mul, abs_of_nonneg hcoeff_nn]
          have hsum_err : |∑ j ∈ qmcInDomainFinset (gridBox a b m g) a b ω K,
              (f (qmcSamplePoint d a b ω j.1) - f (x_g g))| ≤
              ((qmcInDomainFinset (gridBox a b m g) a b ω K).card : ℝ) * ε' :=
            (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun j hj ↦ (hη_bound _ (hG_sub_box g
                (mem_qmcInDomainFinset_iff.mp hj)) _ (hG_sub_box g (hx_g g))
                ((dist_le_on_gridBox hd hab hm1 hLmax g (mem_qmcInDomainFinset_iff.mp hj)
                  (hx_g g)).trans_lt hδm_η)).le).trans_eq (by simp)
          exact (mul_le_mul_of_nonneg_left hsum_err hcoeff_nn).trans_eq (by ring)
      _ ≤ ε' * boxVolume a b := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hQMC_I_mass hε'_pos.le
  have hI_mid_diff : |∑ g ∈ I_set, f (x_g g) * ((μG g).real Set.univ - volG g)| ≤ M_f * ε' := by
    calc |∑ g ∈ I_set, f (x_g g) * ((μG g).real Set.univ - volG g)|
        ≤ ∑ g ∈ I_set, |f (x_g g) * ((μG g).real Set.univ - volG g)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ g ∈ I_set, |f (x_g g)| * |(μG g).real Set.univ - volG g| := by simp_rw [abs_mul]
      _ ≤ ∑ _g ∈ I_set,
            M_f * (boxVolume a b * NumberTheory.Discrepancy.seqExtremeDiscrepancy ω K) :=
          Finset.sum_le_sum fun g _ ↦ mul_le_mul (hM_f_le _ (hG_sub_box g (hx_g g)))
            (hQMC_box_err g) (abs_nonneg _) hM_f_nn
      _ ≤ M_f * ε' := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
          have hcard : (I_set.card : ℝ) ≤ (m : ℝ) ^ d := by
            simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ I_set)
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcard
            (mul_nonneg hvolB_pos.le
              (NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg ω K))).trans
            (by rw [mul_assoc] at hdisc_bound; exact hdisc_bound)) hM_f_nn
  have hI_leb_g : ∀ g, |f (x_g g) * volG g - lebG g| ≤ ε' * volG g := fun g ↦ by
    have hfinG : volume (gridBox a b m g) ≠ ⊤ :=
      ((measure_mono (hG_sub_box g)).trans_lt hcompB.measure_lt_top).ne
    have hfG : IntegrableOn f (gridBox a b m g) volume :=
      (hf.integrableOn_compact hcompB).mono_set (hG_sub_box g)
    have hconst : IntegrableOn (fun _ ↦ f (x_g g)) (gridBox a b m g) volume :=
      integrableOn_const (hs := hfinG)
    dsimp only [lebG, volG]
    rw [show f (x_g g) * volume.real (gridBox a b m g) = ∫ _ in gridBox a b m g, f (x_g g) by
        rw [setIntegral_const, smul_eq_mul, mul_comm], ← integral_sub hconst hfG]
    calc |∫ x in gridBox a b m g, (f (x_g g) - f x)|
        ≤ ∫ x in gridBox a b m g, |f (x_g g) - f x| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in gridBox a b m g, ε' := setIntegral_mono_on (hconst.sub hfG).abs
          (integrableOn_const (hs := hfinG)) (measurableSet_boxIco _ _) fun x hx ↦
          (hη_bound _ (hG_sub_box g (hx_g g)) _ (hG_sub_box g hx) ((dist_le_on_gridBox
            hd hab hm1 hLmax g (hx_g g) hx).trans_lt hδm_η)).le
      _ = ε' * volume.real (gridBox a b m g) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hI_leb_diff : |∑ g ∈ I_set, (f (x_g g) * volG g - lebG g)| ≤ ε' * boxVolume a b :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun g _ ↦ hI_leb_g g).trans <| by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hvol_I_le hε'_pos.le
  rw [Real.dist_eq, hQMC_split, hLeb_split,
    show (∑ g ∈ I_set, qmcG g) + (boxVolume a b / (K : ℝ)) * ∑ j ∈ F_rem,
          f (qmcSamplePoint d a b ω j.1) - ((∑ g ∈ I_set, lebG g) + ∫ x in Ω \ I_union, f x) =
      (∑ g ∈ I_set, (qmcG g - f (x_g g) * (μG g).real Set.univ)) +
        (∑ g ∈ I_set, f (x_g g) * ((μG g).real Set.univ - volG g)) +
        (∑ g ∈ I_set, (f (x_g g) * volG g - lebG g)) + (boxVolume a b / (K : ℝ)) *
        ∑ j ∈ F_rem, f (qmcSamplePoint d a b ω j.1) - ∫ x in Ω \ I_union, f x by
      simp only [Finset.sum_sub_distrib, mul_sub]; ring]
  have hfinal : (2 * boxVolume a b + 4 * M_f) * ε' < ε := by
    have hprod := mul_lt_mul_of_pos_right
      (by linarith : 2 * boxVolume a b + 4 * M_f < 2 * boxVolume a b + 4 * M_f + 2) hε'_pos
    dsimp [ε'] at hprod ⊢; rw [mul_div_cancel₀ _ hden_pos.ne'] at hprod; linarith
  exact (abs_sum5_le _ _ _ _ _).trans_lt (by linarith)

/-- Specialization of Jordan-measurable QMC convergence to the `d`-dimensional Halton sequence. -/
theorem tendsto_integral_qmcMeasure_haltonSeq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fr : volume (frontier Ω) = 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (boxSet a b)) :
    Filter.Tendsto (fun K ↦ ∫ x, f x ∂(qmcMeasure d Ω a b
        (NumberTheory.Discrepancy.haltonSeq d) K)) Filter.atTop (nhds (∫ x in Ω, f x)) :=
  tendsto_integral_qmcMeasure hab hΩ_sub hΩ_meas hΩ_fr
    (NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq d)
    (NumberTheory.Discrepancy.haltonSeq_mem_unitCube d) hf

/-- **QMC volume estimator convergence**: `vol(B) * L / K → vol(Ω)` as `K → ∞`. -/
theorem tendsto_qmcVolume {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fr : volume (frontier Ω) = 0)
    {ω : ℕ → Fin d → ℝ} (hω_ud : NumberTheory.Discrepancy.IsUniformlyDistributedCube ω)
    (hω_cube : ∀ j, ω j ∈ unitCube d) :
    Filter.Tendsto (fun K ↦ boxVolume a b * ((qmcInDomainFinset Ω a b ω K).card : ℝ) / (K : ℝ))
      Filter.atTop (nhds (volume.real Ω)) := by
  have ht := tendsto_integral_qmcMeasure hab hΩ_sub hΩ_meas hΩ_fr hω_ud hω_cube
    (continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (boxSet a b))
  rwa [show (fun K ↦ ∫ x, (1 : ℝ) ∂(qmcMeasure d Ω a b ω K)) =
      fun K ↦ boxVolume a b * ((qmcInDomainFinset Ω a b ω K).card : ℝ) / (K : ℝ) from funext fun K ↦
        by rw [integral_const, smul_eq_mul, mul_one,
          qmcMeasure_real_univ Ω (fun k ↦ (hab k).le) ω K],
    show ∫ _x in Ω, (1 : ℝ) = volume.real Ω by rw [setIntegral_const, smul_eq_mul, mul_one]] at ht

/-- **QMC Chebyshev moment convergence**: each QMC moment converges to the corresponding Lebesgue
Chebyshev moment `momentVec (volume.restrict Ω) (boxChebBasisFun d n a b) j`. -/
theorem tendsto_qmcMomentVec (d n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fr : volume (frontier Ω) = 0)
    {ω : ℕ → Fin d → ℝ} (hω_ud : NumberTheory.Discrepancy.IsUniformlyDistributedCube ω)
    (hω_cube : ∀ j, ω j ∈ unitCube d) (j : Fin ((n + d).choose d)) :
    Filter.Tendsto (fun K ↦ qmcMomentVec d n Ω a b ω K j) Filter.atTop
      (nhds (momentVec (volume.restrict Ω) (boxChebBasisFun d n a b) j)) := by
  simpa only [qmcMomentVec_apply, momentVec_apply_eq_integral] using
    tendsto_integral_qmcMeasure hab hΩ_sub hΩ_meas hΩ_fr hω_ud hω_cube
      (continuous_of_mem_polynomialsDegLE
        (boxChebBasisFun_mem_polynomialsDegLE d n a b j)).continuousOn

/-- **Asymptotic compressed-weight convergence**: each compressed QMC weight `w_qmc(K)_i` converges
as `K → ∞` to the corresponding compressed Lebesgue weight `w_Leb_i`. -/
theorem tendsto_qmcCheapWeights (d n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fr : volume (frontier Ω) = 0)
    {ω : ℕ → Fin d → ℝ} (hω_ud : NumberTheory.Discrepancy.IsUniformlyDistributedCube ω)
    (hω_cube : ∀ j, ω j ∈ unitCube d) (i : Fin d → Fin (n + 1)) :
    Filter.Tendsto (fun K ↦ qmcCheapWeights d n Ω a b ω K i) Filter.atTop
      (nhds (cheapWeights (gaussChebBoxWeight d n) (boxChebBasisFun d n a b)
        (gaussChebBoxNode a b n)
        (momentVec (volume.restrict Ω) (boxChebBasisFun d n a b)) i)) := by
  simp only [qmcCheapWeights_apply, cheapWeights_apply]
  exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_const_nhds.mul (tendsto_qmcMomentVec d n hab hΩ_sub hΩ_meas hΩ_fr hω_ud hω_cube j))

/-- **Asymptotic `ℓ^1`-norm convergence**: `‖w_qmc(K)‖₁ → ‖w_Leb‖₁` as `K → ∞`. -/
theorem tendsto_l1Norm_qmcCheapWeights (d n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fr : volume (frontier Ω) = 0)
    {ω : ℕ → Fin d → ℝ} (hω_ud : NumberTheory.Discrepancy.IsUniformlyDistributedCube ω)
    (hω_cube : ∀ j, ω j ∈ unitCube d) :
    Filter.Tendsto (fun K ↦ ∑ i, |qmcCheapWeights d n Ω a b ω K i|) Filter.atTop
      (nhds (∑ i, |cheapWeights (gaussChebBoxWeight d n) (boxChebBasisFun d n a b)
        (gaussChebBoxNode a b n)
        (momentVec (volume.restrict Ω) (boxChebBasisFun d n a b)) i|)) :=
  tendsto_finsetSum Finset.univ fun i _ ↦
    (tendsto_qmcCheapWeights d n hab hΩ_sub hΩ_meas hΩ_fr hω_ud hω_cube i).abs

/-- **`n`-independent asymptotic Lebesgue stability bound**: for any measurable `Ω ⊆ boxSet a b`
(`∀ k, a k < b k`) and any degree `n`, the compressed Lebesgue weights satisfy
`‖w_Leb‖₁ ≤ √(π^d) * √(vol(Ω) * ∏ k, (b k - a k) / 2)`. -/
theorem l1Norm_lebesgue_cheapWeights_le (d n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) :
    ∑ i, |cheapWeights (gaussChebBoxWeight d n) (boxChebBasisFun d n a b)
        (gaussChebBoxNode a b n)
        (momentVec (volume.restrict Ω) (boxChebBasisFun d n a b)) i| ≤
      Real.sqrt (Real.pi ^ d) * Real.sqrt (volume.real Ω * ∏ k : Fin d, (b k - a k) / 2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let lam : Measure (EuclideanSpace ℝ (Fin d)) := boxChebyshevMeasure a b
  let ω₀ : EuclideanSpace ℝ (Fin d) → ℝ := Ω.indicator (fun _ ↦ (1 : ℝ))
  let σ : EuclideanSpace ℝ (Fin d) → ℝ := boxChebyshevDensity a b
  have hcompB : IsCompact (boxSet a b) := isCompact_boxSet a b
  have hlam_supp : lam.support = boxSet a b := support_boxChebyshevMeasure hab
  have hμ_supp_sub : μ.support ⊆ boxSet a b := by
    refine Measure.support_subset_of_isClosed (isClosed_boxSet a b) ?_
    rw [mem_ae_iff, Measure.restrict_apply (isClosed_boxSet a b).isOpen_compl.measurableSet,
      show (boxSet a b)ᶜ ∩ Ω = ∅ from Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ h1 (hΩ_sub h2),
        False.elim⟩, measure_empty]
  have hsub : μ.support ⊆ lam.support := by rwa [hlam_supp]
  have hω_nn : ∀ z ∈ μ.support, 0 ≤ ω₀ z := fun _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  have hσ_nn : ∀ z ∈ lam.support, 0 ≤ σ z := fun z _ ↦ boxChebyshevDensity_nonneg a b z
  have hμ_dens : μ = (volume.restrict μ.support).withDensity fun z ↦ ENNReal.ofReal (ω₀ z) := by
    rw [show (fun z ↦ ENNReal.ofReal (ω₀ z)) = Ω.indicator 1 by
      ext z; by_cases hz : z ∈ Ω <;> simp [ω₀, hz], withDensity_indicator hΩ_meas, withDensity_one,
      Measure.restrict_comm hΩ_meas, restrict_support_eq]
  have hlam_dens :
      lam = (volume.restrict lam.support).withDensity fun z ↦ ENNReal.ofReal (σ z) := by
    rw [hlam_supp]; exact boxChebyshevMeasure_eq_withDensity hab
  have hω_int : IntegrableOn ω₀ μ.support volume :=
    (integrableOn_const (hs := ((measure_mono hμ_supp_sub).trans_lt
      hcompB.measure_lt_top).ne)).indicator hΩ_meas
  have hσ_int : IntegrableOn σ lam.support volume := by
    rw [hlam_supp, IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
      (measurable_boxChebyshevDensity a b).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ boxChebyshevDensity_nonneg a b z),
      show ∫⁻ z in boxSet a b, ENNReal.ofReal (boxChebyshevDensity a b z) =
        (boxChebyshevMeasure a b) Set.univ by
        rw [boxChebyshevMeasure_eq_withDensity hab, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ], boxChebyshevMeasure_univ]
    exact ENNReal.ofReal_ne_top
  have hle_supp := Measure.restrict_mono hμ_supp_sub (le_rfl : volume ≤ volume)
  have h_pos : ∀ᵐ z ∂(volume.restrict μ.support), ω₀ z ≠ 0 → 0 < σ z := by
    filter_upwards [ae_mono hle_supp (ae_pos_boxChebyshevDensity a b)] with z hz _; exact hz
  have hae_ratio : (fun z ↦ ω₀ z ^ 2 / σ z) =ᵐ[volume.restrict μ.support]
      Ω.indicator (boxChebyshevWeightRecip a b) := by
    filter_upwards [ae_mono hle_supp (ae_pos_boxChebyshevDensity a b),
      ae_mono hle_supp (ae_boxChebyshevDensity_mul_recip a b)] with z hzpos hzmul
    by_cases hz : z ∈ Ω
    · have hrecip : (σ z)⁻¹ = boxChebyshevWeightRecip a b z := by
        dsimp only [σ] at hzpos ⊢
        calc (boxChebyshevDensity a b z)⁻¹ = (boxChebyshevDensity a b z)⁻¹ *
              (boxChebyshevDensity a b z * boxChebyshevWeightRecip a b z) := by rw [hzmul, mul_one]
          _ = boxChebyshevWeightRecip a b z := by field_simp [hzpos.ne']
      rw [show ω₀ z = 1 from Set.indicator_of_mem hz _, one_pow, one_div, hrecip,
        Set.indicator_of_mem hz]
    · simp [ω₀, hz]
  have h_ratio : IntegrableOn (fun z ↦ ω₀ z ^ 2 / σ z) μ.support volume :=
    ((integrableOn_boxChebyshevWeightRecip a b Subset.rfl).mono_set
      hμ_supp_sub).indicator hΩ_meas |>.congr hae_ratio.symm
  have hcor := cor_absCont_stability (d := d) (n := n) (μ := μ) (lam := lam)
    (p := boxChebBasisFun d n a b) (boxChebBasisFun_mem_polynomialsDegLE d n a b)
    (integral_boxChebBasisFun_mul hab) (gaussChebBoxWeight_pos d n)
    (fun q hq ↦ integral_poly_eq_sum_gaussChebBox a b hq)
    hsub hω_nn hσ_nn hμ_dens hlam_dens hω_int hσ_int h_pos h_ratio
  have hratio_le : ∫ z in μ.support, ω₀ z ^ 2 / σ z ≤
      volume.real Ω * ∏ k : Fin d, (b k - a k) / 2 := by
    have hfinΩ : volume Ω ≠ ⊤ := ((measure_mono hΩ_sub).trans_lt hcompB.measure_lt_top).ne
    calc ∫ z in μ.support, ω₀ z ^ 2 / σ z
        = ∫ z in μ.support, Ω.indicator (boxChebyshevWeightRecip a b) z :=
          integral_congr_ae hae_ratio
      _ = ∫ z in Ω, boxChebyshevWeightRecip a b z := by
          rw [integral_indicator hΩ_meas, Measure.restrict_restrict hΩ_meas, Set.inter_comm,
            ← Measure.restrict_restrict Measure.isClosed_support.measurableSet,
            show (volume.restrict Ω).restrict μ.support = μ.restrict μ.support from rfl,
            restrict_support_eq]
      _ ≤ ∫ _ in Ω, (∏ k : Fin d, (b k - a k) / 2) := setIntegral_mono_on
          (integrableOn_boxChebyshevWeightRecip a b hΩ_sub) (integrableOn_const (hs := hfinΩ))
          hΩ_meas fun _ hz ↦ boxChebyshevWeightRecip_le (hΩ_sub hz)
      _ = volume.real Ω * ∏ k : Fin d, (b k - a k) / 2 := by rw [setIntegral_const, smul_eq_mul]
  rw [show lam.real lam.support = Real.pi ^ d from boxChebyshevMeasure_real_support hab] at hcor
  exact hcor.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio_le) (Real.sqrt_nonneg _))

/-- Eventual `n`-independent stability bound on the QMC compressed weights for large `K`. -/
theorem eventually_l1Norm_qmcCheapWeights_le (d n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fr : volume (frontier Ω) = 0)
    {ω : ℕ → Fin d → ℝ} (hω_ud : NumberTheory.Discrepancy.IsUniformlyDistributedCube ω)
    (hω_cube : ∀ j, ω j ∈ unitCube d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in Filter.atTop, ∑ i, |qmcCheapWeights d n Ω a b ω K i| ≤
      Real.sqrt (Real.pi ^ d) * Real.sqrt (volume.real Ω * ∏ k : Fin d, (b k - a k) / 2) + ε :=
  ((tendsto_l1Norm_qmcCheapWeights d n hab hΩ_sub hΩ_meas hΩ_fr hω_ud hω_cube).eventually
    (eventually_lt_nhds (lt_add_of_le_of_pos
      (l1Norm_lebesgue_cheapWeights_le d n hab hΩ_sub hΩ_meas) hε))).mono fun _ h ↦ h.le

/-- **Asymptotic stability-parameter convergence**: when `0 < volume.real Ω`, the stability
parameter `‖w_qmc(K)‖₁ / |∑ i, w_qmc(K)_i|` converges to `‖w_Leb‖₁ / volume.real Ω` as
`K → ∞`. -/
theorem tendsto_stability_ratio_qmcCheapWeights (d n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (hΩ_sub : Ω ⊆ boxSet a b)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fr : volume (frontier Ω) = 0) (hΩ_pos : 0 < volume.real Ω)
    {ω : ℕ → Fin d → ℝ} (hω_ud : NumberTheory.Discrepancy.IsUniformlyDistributedCube ω)
    (hω_cube : ∀ j, ω j ∈ unitCube d) :
    Filter.Tendsto
      (fun K ↦ (∑ i, |qmcCheapWeights d n Ω a b ω K i|) /
        |∑ i, qmcCheapWeights d n Ω a b ω K i|)
      Filter.atTop
      (nhds ((∑ i, |cheapWeights (gaussChebBoxWeight d n) (boxChebBasisFun d n a b)
          (gaussChebBoxNode a b n)
          (momentVec (volume.restrict Ω) (boxChebBasisFun d n a b)) i|) / volume.real Ω)) := by
  have hnum := tendsto_l1Norm_qmcCheapWeights d n hab hΩ_sub hΩ_meas hΩ_fr hω_ud hω_cube
  have hden_eq : ∀ K, ∑ i, qmcCheapWeights d n Ω a b ω K i =
      boxVolume a b * ((qmcInDomainFinset Ω a b ω K).card : ℝ) / (K : ℝ) := fun K ↦ by
    have h1 := (thm2_1 (d := d) (n := n) (μ := qmcMeasure d Ω a b ω K)
      (lam := boxChebyshevMeasure a b) (p := boxChebBasisFun d n a b)
      (boxChebBasisFun_mem_polynomialsDegLE d n a b) (integral_boxChebBasisFun_mul hab)
      (gaussChebBoxWeight_pos d n) (fun q hq ↦ integral_poly_eq_sum_gaussChebBox a b hq)
      (fun q _ ↦ integrable_qmcMeasure Ω a b ω K q)).1
      (fun _ ↦ 1) (TauCeti.const_mem_polynomialsDegLE (Fin d) n 1)
    rw [restrict_support_eq, integral_const, smul_eq_mul, mul_one,
      qmcMeasure_real_univ Ω (fun k ↦ (hab k).le) ω K] at h1
    simpa only [mul_one, qmcCheapWeights_def, qmcMomentVec_def] using h1.symm
  have hden : Filter.Tendsto (fun K ↦ |∑ i, qmcCheapWeights d n Ω a b ω K i|)
      Filter.atTop (nhds (volume.real Ω)) := by
    simp_rw [hden_eq]
    simpa only [abs_of_pos hΩ_pos] using
      (tendsto_qmcVolume hab hΩ_sub hΩ_meas hΩ_fr hω_ud hω_cube).abs
  exact hnum.div hden hΩ_pos.ne'

end QmcConvergence

/-! ### 4. Concrete Non-Degenerate 3D Elements `Ω₃` and `Ω₄` -/

section ConcreteElements3D

private def boxPolyhedronMap {d : ℕ} (a b : Fin d → ℝ) :
    Fin d × Bool → (EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ)
  | (k, false) => ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (a k) -
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) k).toContinuousAffineMap
  | (k, true) => (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) k).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (b k)

/-- Every Cartesian box `boxSet a b` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_boxSet {d : ℕ} (a b : Fin d → ℝ) :
    TauCeti.IsConvexPolyhedron (boxSet a b) := by
  have heq : boxSet a b = {x : EuclideanSpace ℝ (Fin d) | ∀ i, boxPolyhedronMap a b i x ≤ 0} := by
    ext x; simp only [mem_boxSet_iff, Set.mem_Icc, Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool]
    exact ⟨fun h k ↦ ⟨sub_nonpos.mpr (h k).1, sub_nonpos.mpr (h k).2⟩,
      fun h k ↦ ⟨sub_nonpos.mp (h k).1, sub_nonpos.mp (h k).2⟩⟩
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall (boxPolyhedronMap a b)

/-- Any finite union of `TauCeti.IsConvexPolyhedron` pieces intersected with a closed ball is
compact. -/
theorem isCompact_polyhedronUnion_inter_closedBall {d r : ℕ}
    {P : Fin r → Set (EuclideanSpace ℝ (Fin d))} (hP : ∀ k, TauCeti.IsConvexPolyhedron (P k))
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) : IsCompact ((⋃ k, P k) ∩ Metric.closedBall c R) :=
  (isCompact_closedBall c R).of_isClosed_subset
    ((isClosed_iUnion_of_finite fun k ↦ (hP k).isClosed).inter isClosed_closedBall)
    Set.inter_subset_right

/-- Any finite union of `TauCeti.IsConvexPolyhedron` pieces intersected with a closed ball has
Lebesgue-null frontier. -/
theorem volume_frontier_polyhedronUnion_inter_closedBall_eq_zero {d r : ℕ}
    {P : Fin r → Set (EuclideanSpace ℝ (Fin d))} (hP : ∀ k, TauCeti.IsConvexPolyhedron (P k))
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    volume (frontier ((⋃ k, P k) ∩ Metric.closedBall c R)) = 0 := by
  have hsub2 : frontier (⋃ k, P k) ⊆ ⋃ k, frontier (P k) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      Finset.frontier_biUnion_subset (Finset.univ : Finset (Fin r)) P
  have hfr_ball : volume (frontier (Metric.closedBall c R)) = 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [IsClosed.frontier_eq isClosed_closedBall, (isOpen_discrete _).interior_eq,
        sdiff_self, measure_empty]
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume c R)
  exact measure_mono_null ((frontier_inter_subset _ _).trans <|
    (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right).trans
      (Set.union_subset_union_left _ hsub2)) (measure_union_null
    (measure_iUnion_null fun k ↦ (hP k).convex.addHaar_frontier volume) hfr_ball)

/-- Two convex polyhedral pieces forming a nonconvex L-shaped 3D assembly inside
`[-1/2, 3/2] × [-1/2, 3/2] × [-1/2, 1/2]`. -/
def omega3PolyPieces : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))
  | 0 => boxSet ![-1 / 2, -1 / 2, -1 / 2] ![3 / 2, 0, 1 / 2]
  | 1 => boxSet ![-1 / 2, 0, -1 / 2] ![0, 3 / 2, 1 / 2]

/-- Nonconvex polyhedral assembly `⋃ k, omega3PolyPieces k`. -/
def omega3Polyhedron : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ k : Fin 2, omega3PolyPieces k

/-- Lower coordinates of the bounding box of `Ω₃`. -/
@[expose]
def omega3BoxLo : Fin 3 → ℝ := fun k ↦ max (-1 : ℝ) ((![-1 / 2, -1 / 2, -1 / 2] : Fin 3 → ℝ) k)

/-- Upper coordinates of the bounding box of `Ω₃`. -/
@[expose]
def omega3BoxHi : Fin 3 → ℝ := fun k ↦ min (1 : ℝ) ((![3 / 2, 3 / 2, 1 / 2] : Fin 3 → ℝ) k)

/-- Concrete 3D element `Ω₃`: intersection of `omega3Polyhedron` with the closed unit ball. -/
def omega3Set : Set (EuclideanSpace ℝ (Fin 3)) :=
  omega3Polyhedron ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem isConvexPolyhedron_omega3PolyPieces (k : Fin 2) :
    TauCeti.IsConvexPolyhedron (omega3PolyPieces k) := by
  fin_cases k <;> exact isConvexPolyhedron_boxSet _ _

theorem omega3Box_eq_inter :
    boxSet omega3BoxLo omega3BoxHi = boxSet (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) ∩
        boxSet ![-1 / 2, -1 / 2, -1 / 2] ![3 / 2, 3 / 2, 1 / 2] := (boxSet_inter _ _ _ _).symm

theorem omega3Box_lt (k : Fin 3) : omega3BoxLo k < omega3BoxHi k := by
  fin_cases k <;> simp [omega3BoxLo, omega3BoxHi] <;> norm_num

theorem omega3Set_subset_boxSet : omega3Set ⊆ boxSet omega3BoxLo omega3BoxHi := by
  rw [omega3Box_eq_inter]; intro x ⟨hx_poly, hx_ball⟩; refine ⟨fun k ↦ ?_, ?_⟩
  · rw [EuclideanSpace.closedBall_zero_eq (n := Fin 3) 1 zero_le_one] at hx_ball
    exact abs_le_of_sq_le_sq' ((Finset.single_le_sum (f := fun j ↦ x j ^ 2)
      (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ k)).trans (by simpa using hx_ball)) zero_le_one
  · rcases Set.mem_iUnion.mp hx_poly with ⟨j, hj⟩
    fin_cases j <;> exact boxSet_mono (fun k ↦ by fin_cases k <;> norm_num)
      (fun k ↦ by fin_cases k <;> norm_num) hj

theorem isCompact_omega3Set : IsCompact omega3Set :=
  isCompact_polyhedronUnion_inter_closedBall isConvexPolyhedron_omega3PolyPieces 0 1

theorem measurableSet_omega3Set : MeasurableSet omega3Set := isCompact_omega3Set.measurableSet

theorem volume_frontier_omega3Set : volume (frontier omega3Set) = 0 :=
  volume_frontier_polyhedronUnion_inter_closedBall_eq_zero isConvexPolyhedron_omega3PolyPieces 0 1

theorem not_convex_omega3Set : ¬ Convex ℝ omega3Set := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / 2, 0]
  have hp : p ∈ omega3Set := ⟨Set.mem_iUnion.mpr ⟨0, fun k ↦ by fin_cases k <;> simp [p] <;>
      norm_num⟩, by
    rw [EuclideanSpace.closedBall_zero_eq (n := Fin 3) 1 zero_le_one]
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_three]; norm_num [p]⟩
  have hq : q ∈ omega3Set := ⟨Set.mem_iUnion.mpr ⟨1, fun k ↦ by fin_cases k <;> simp [q] <;>
      norm_num⟩, by
    rw [EuclideanSpace.closedBall_zero_eq (n := Fin 3) 1 zero_le_one]
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_three]; norm_num [q]⟩
  rcases Set.mem_iUnion.mp (hconv hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)).1 with ⟨j, hj⟩
  fin_cases j
  · have h1 := (hj 1).2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p, q,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1; norm_num at h1
  · have h0 := (hj 0).2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p, q,
      Matrix.cons_val_zero] at h0; norm_num at h0

theorem volume_real_omega3Set_pos : 0 < volume.real omega3Set := by
  let core : Set (EuclideanSpace ℝ (Fin 3)) := boxSet ![-1 / 2, -1 / 2, -1 / 2] ![0, 0, 1 / 2]
  have hsub : core ⊆ omega3Set := fun x hx ↦ by
    refine ⟨Set.mem_iUnion.mpr ⟨0, boxSet_mono (fun k ↦ by fin_cases k <;> norm_num)
      (fun k ↦ by fin_cases k <;> norm_num) hx⟩, ?_⟩
    rw [EuclideanSpace.closedBall_zero_eq (n := Fin 3) 1 zero_le_one]
    change ∑ k : Fin 3, x k ^ 2 ≤ 1 ^ 2; rw [Fin.sum_univ_three]
    have h0 : x 0 ^ 2 ≤ 1 / 4 := by have h := hx 0; dsimp [core] at h; norm_num at h; nlinarith
    have h1 : x 1 ^ 2 ≤ 1 / 4 := by have h := hx 1; dsimp [core] at h; norm_num at h; nlinarith
    have h2 : x 2 ^ 2 ≤ 1 / 4 := by have h := hx 2; dsimp [core] at h; norm_num at h; nlinarith
    linarith
  have hcore : 0 < volume.real core := by
    rw [← boxVolume_eq_volume_real (fun k ↦ by fin_cases k <;> norm_num)]
    exact boxVolume_pos (fun k ↦ by fin_cases k <;> norm_num)
  exact hcore.trans_le (measureReal_mono hsub isCompact_omega3Set.measure_lt_top.ne)

/-- Five centers in `[0, 1]^3` for the nonconvex ball-union domain `Ω₄`. -/
def omega4Centers : Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 1, 0]
  | 3 => WithLp.toLp 2 ![0, 0, 1]
  | 4 => WithLp.toLp 2 ![1, 1, 1]

theorem omega4Centers_mem_unitBox (k : Fin 5) :
    omega4Centers k ∈ boxSet (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  fin_cases k <;> intro j <;> fin_cases j <;> simp [omega4Centers]

/-- Lower coordinates of the bounding box `[-1/2, 3/2]^3` of `Ω₄`. -/
def omega4BoxLo : Fin 3 → ℝ := fun _ ↦ -1 / 2

/-- Upper coordinates of the bounding box `[-1/2, 3/2]^3` of `Ω₄`. -/
def omega4BoxHi : Fin 3 → ℝ := fun _ ↦ 3 / 2

/-- Concrete 3D element `Ω₄`: five closed balls of radius `1 / 2` centered in `[0, 1]^3`. -/
def omega4Set : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ k : Fin 5, Metric.closedBall (omega4Centers k) (1 / 2)

theorem omega4Box_lt (k : Fin 3) : omega4BoxLo k < omega4BoxHi k := by
  dsimp [omega4BoxLo, omega4BoxHi]; norm_num

theorem omega4Set_subset_boxSet : omega4Set ⊆ boxSet omega4BoxLo omega4BoxHi := by
  intro x hx; rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩; intro j
  have hc := omega4Centers_mem_unitBox k j
  have hdist : (x j - omega4Centers k j) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hball := pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp hk) 2
    rw [EuclideanSpace.dist_sq_eq] at hball
    have hsingle := Finset.single_le_sum (f := fun i ↦ dist (x i) (omega4Centers k i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
    rw [Real.dist_eq, sq_abs] at hsingle; linarith
  have habs := abs_le_of_sq_le_sq' hdist (by norm_num)
  exact ⟨by dsimp [omega4BoxLo]; linarith [hc.1, habs.1],
    by dsimp [omega4BoxHi]; linarith [hc.2, habs.2]⟩

theorem isClosed_omega4Set : IsClosed omega4Set :=
  isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall

theorem isCompact_omega4Set : IsCompact omega4Set := (isCompact_boxSet omega4BoxLo omega4BoxHi)
  |>.of_isClosed_subset isClosed_omega4Set omega4Set_subset_boxSet

theorem measurableSet_omega4Set : MeasurableSet omega4Set := isClosed_omega4Set.measurableSet

theorem volume_frontier_omega4Set : volume (frontier omega4Set) = 0 := by
  have hsub : frontier omega4Set ⊆
      ⋃ k : Fin 5, frontier (Metric.closedBall (omega4Centers k) (1 / 2)) := by
    simpa only [omega4Set, Finset.mem_univ, Set.iUnion_true] using
      Finset.frontier_biUnion_subset (Finset.univ : Finset (Fin 5))
        (fun k ↦ Metric.closedBall (omega4Centers k) (1 / 2))
  exact measure_mono_null hsub (measure_iUnion_null fun k ↦
    (convex_closedBall (omega4Centers k) (1 / 2)).addHaar_frontier volume)

theorem not_convex_omega4Set : ¬ Convex ℝ omega4Set := by
  intro hconv
  rcases Set.mem_iUnion.mp (hconv (Set.mem_iUnion.mpr ⟨0, Metric.mem_closedBall_self (by norm_num)⟩)
    (Set.mem_iUnion.mpr ⟨4, Metric.mem_closedBall_self (by norm_num)⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)) with ⟨k, hk⟩
  have hsq := pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp hk) 2
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at hsq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.dist_eq, sq_abs] at hsq
  fin_cases k <;> simp only [omega4Centers, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hsq <;> norm_num at hsq

theorem volume_real_omega4Set_pos : 0 < volume.real omega4Set :=
  (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (omega4Centers 0)
    (by norm_num)).ne' isBounded_closedBall.measure_lt_top.ne).trans_le (measureReal_mono
    (Set.subset_iUnion (fun k ↦ Metric.closedBall (omega4Centers k) (1 / 2)) 0)
    isCompact_omega4Set.measure_lt_top.ne)

/-- Concrete `Ω₃` witness: cheap QMC compression, QMC volume and integral convergence, and
`n`-independent asymptotic stability. -/
theorem omega3_qmc_compression_and_convergence (n K : ℕ) :
    (∀ q ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x, q x ∂(qmcMeasure 3 omega3Set omega3BoxLo omega3BoxHi
          (NumberTheory.Discrepancy.haltonSeq 3) K) = ∑ i, qmcCheapWeights 3 n omega3Set
          omega3BoxLo omega3BoxHi (NumberTheory.Discrepancy.haltonSeq 3) K i *
        q (gaussChebBoxNode omega3BoxLo omega3BoxHi n i)) ∧
      Filter.Tendsto (fun k ↦ boxVolume omega3BoxLo omega3BoxHi * ((qmcInDomainFinset omega3Set
          omega3BoxLo omega3BoxHi (NumberTheory.Discrepancy.haltonSeq 3) k).card : ℝ) / (k : ℝ))
        Filter.atTop (nhds (volume.real omega3Set)) ∧
      (∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn f (boxSet omega3BoxLo omega3BoxHi) →
        Filter.Tendsto (fun k ↦ ∫ x, f x ∂(qmcMeasure 3 omega3Set omega3BoxLo omega3BoxHi
            (NumberTheory.Discrepancy.haltonSeq 3) k))
          Filter.atTop (nhds (∫ x in omega3Set, f x))) ∧
      ∑ i, |cheapWeights (gaussChebBoxWeight 3 n) (boxChebBasisFun 3 n omega3BoxLo omega3BoxHi)
          (gaussChebBoxNode omega3BoxLo omega3BoxHi n) (momentVec (volume.restrict omega3Set)
            (boxChebBasisFun 3 n omega3BoxLo omega3BoxHi)) i| ≤ Real.sqrt (Real.pi ^ 3) *
        Real.sqrt (volume.real omega3Set * ∏ j : Fin 3, (omega3BoxHi j - omega3BoxLo j) / 2) :=
  ⟨(qmc3_cheap_exact_and_l1_bound n omega3Set omega3Box_lt K).2.2.1,
   tendsto_qmcVolume omega3Box_lt omega3Set_subset_boxSet measurableSet_omega3Set
     volume_frontier_omega3Set (NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq 3)
     (NumberTheory.Discrepancy.haltonSeq_mem_unitCube 3),
   fun _ hf ↦ tendsto_integral_qmcMeasure_haltonSeq omega3Box_lt omega3Set_subset_boxSet
     measurableSet_omega3Set volume_frontier_omega3Set hf,
   l1Norm_lebesgue_cheapWeights_le 3 n omega3Box_lt omega3Set_subset_boxSet measurableSet_omega3Set⟩

/-- Concrete `Ω₄` witness: cheap QMC compression, QMC volume and integral convergence, and
`n`-independent asymptotic stability. -/
theorem omega4_qmc_compression_and_convergence (n K : ℕ) :
    (∀ q ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x, q x ∂(qmcMeasure 3 omega4Set omega4BoxLo omega4BoxHi
          (NumberTheory.Discrepancy.haltonSeq 3) K) = ∑ i, qmcCheapWeights 3 n omega4Set
          omega4BoxLo omega4BoxHi (NumberTheory.Discrepancy.haltonSeq 3) K i *
        q (gaussChebBoxNode omega4BoxLo omega4BoxHi n i)) ∧
      Filter.Tendsto (fun k ↦ boxVolume omega4BoxLo omega4BoxHi * ((qmcInDomainFinset omega4Set
          omega4BoxLo omega4BoxHi (NumberTheory.Discrepancy.haltonSeq 3) k).card : ℝ) / (k : ℝ))
        Filter.atTop (nhds (volume.real omega4Set)) ∧
      (∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn f (boxSet omega4BoxLo omega4BoxHi) →
        Filter.Tendsto (fun k ↦ ∫ x, f x ∂(qmcMeasure 3 omega4Set omega4BoxLo omega4BoxHi
            (NumberTheory.Discrepancy.haltonSeq 3) k))
          Filter.atTop (nhds (∫ x in omega4Set, f x))) ∧
      ∑ i, |cheapWeights (gaussChebBoxWeight 3 n) (boxChebBasisFun 3 n omega4BoxLo omega4BoxHi)
          (gaussChebBoxNode omega4BoxLo omega4BoxHi n) (momentVec (volume.restrict omega4Set)
            (boxChebBasisFun 3 n omega4BoxLo omega4BoxHi)) i| ≤ Real.sqrt (Real.pi ^ 3) *
        Real.sqrt (volume.real omega4Set * ∏ j : Fin 3, (omega4BoxHi j - omega4BoxLo j) / 2) :=
  ⟨(qmc3_cheap_exact_and_l1_bound n omega4Set omega4Box_lt K).2.2.1,
   tendsto_qmcVolume omega4Box_lt omega4Set_subset_boxSet measurableSet_omega4Set
     volume_frontier_omega4Set (NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq 3)
     (NumberTheory.Discrepancy.haltonSeq_mem_unitCube 3),
   fun _ hf ↦ tendsto_integral_qmcMeasure_haltonSeq omega4Box_lt omega4Set_subset_boxSet
     measurableSet_omega4Set volume_frontier_omega4Set hf,
   l1Norm_lebesgue_cheapWeights_le 3 n omega4Box_lt omega4Set_subset_boxSet measurableSet_omega4Set⟩

end ConcreteElements3D

end Papers.arxiv_2510_23069

end

end
