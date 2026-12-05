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

public import Papers.arxiv_2512_08676.EuclideanSplit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2512_08676.CirclePolar
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Cylindrical Surfaces and Hausdorff Surface Measure

This module defines the cylindrical surfaces $\mathcal{C}_{R,\Omega} \subset \mathbb{R}^n$
($n \ge 3$, $R > 0$, $\Omega \subset \mathbb{R}^{n-2}$), equips them with the normalized
$(n - 1)$-dimensional Euclidean Hausdorff surface measure $\mu_{R,\Omega}$, verifies that
$\mu_{R,\Omega}$ is a probability measure whenever $\Omega$ is a bounded Borel set of positive
Lebesgue measure, and constructs the measure-preserving circle rotation action on
$\mathcal{C}_{R,\Omega}$ by restricting `planeRotation`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_08676.cylindricalSurface`,
  `Papers.arxiv_2512_08676.cylindricalSurface_def`,
  `Papers.arxiv_2512_08676.mem_cylindricalSurface_iff`,
  `Papers.arxiv_2512_08676.measurableSet_cylindricalSurface`: the cylindrical surface
  $\mathcal{C}_{R,\Omega}$ in `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`) and its Borel measurability.
- `Papers.arxiv_2512_08676.cylinderSurfaceMeasure`,
  `Papers.arxiv_2512_08676.cylinderSurfaceMeasure_def`,
  `Papers.arxiv_2512_08676.euclideanHausdorffMeasure_cylindricalSurface_pos`,
  `Papers.arxiv_2512_08676.euclideanHausdorffMeasure_cylindricalSurface_lt_top`,
  `Papers.arxiv_2512_08676.isProbabilityMeasure_cylinderSurfaceMeasure`: the normalized
  $(n - 1)$-dimensional Euclidean Hausdorff surface measure $\mu_{R,\Omega}$ and its positivity,
  finiteness, and probability normalization for bounded Borel $\Omega$ with `0 < volume Ω`.
- `Papers.arxiv_2512_08676.cylinderRotation`,
  `Papers.arxiv_2512_08676.coe_cylinderRotation`,
  `Papers.arxiv_2512_08676.cylinderRotation_zero`,
  `Papers.arxiv_2512_08676.cylinderRotation_add`,
  `Papers.arxiv_2512_08676.measurable_cylinderRotation`,
  `Papers.arxiv_2512_08676.measurePreserving_cylinderRotation`: restriction of `planeRotation`
  to $\mathcal{C}_{R,\Omega}$ as an isometric, measurable, `cylinderSurfaceMeasure`-preserving
  action of `AddCircle (1 : ℝ)`.

## Source correspondence

- `\label{thm:cylinder-Raimi}`, `\label{section-cylinder}`
  (`Raimi_s_theorem__1_.tex`, Sections 1 and 5): cylindrical
  surfaces $\mathcal{C}_{R,\Omega}$, their normalized $(n - 1)$-dimensional surface measure
  $\mu_{R,\Omega}$, and the restricted planar circle rotation action $R_\theta$.

## Formalization Notes

- In `\label{thm:cylinder-Raimi}` (`Raimi_s_theorem__1_.tex`,
  Sections 1 and 5), $\Omega \subset \mathbb{R}^{n-2}$ is assumed only to be bounded Borel
  without requiring positive $(n - 2)$-dimensional Lebesgue measure. Here
  `Papers.arxiv_2512_08676.euclideanHausdorffMeasure_cylindricalSurface_pos` and
  `Papers.arxiv_2512_08676.isProbabilityMeasure_cylinderSurfaceMeasure` include `0 < volume Ω`,
  which is necessary for $\mu_{\mathrm{HE}}^{n-1}(\mathcal{C}_{R,\Omega}) > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08676

open MeasureTheory Metric Set
open scoped ENNReal NNReal Real

/-! ### 1. Cylindrical Surface $\mathcal{C}_{R,\Omega}$ and Surface Measure Normalization -/

section CylinderDef

/-- The cylindrical surface
$\mathcal{C}_{R,\Omega} = \{(x_1, x_2, x'', x_n) \in \mathbb{R}^2 \times \mathbb{R}^{n-2} :
x_1^2 + x_2^2 = R^2,\ (x'', x_n) \in \Omega\}$ inside `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`). -/
def cylindricalSurface {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖planeFirstTwo (Nat.le_of_succ_le hn) x‖ = R ∧
    planeTail (Nat.le_of_succ_le hn) x ∈ Ω}

/-- Definitional characterization of `cylindricalSurface`. -/
theorem cylindricalSurface_def {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) :
    cylindricalSurface hn R Ω =
      {x | ‖planeFirstTwo (Nat.le_of_succ_le hn) x‖ = R ∧
        planeTail (Nat.le_of_succ_le hn) x ∈ Ω} := by
  rfl

/-- Membership characterization for `cylindricalSurface`. -/
@[simp, grind =]
theorem mem_cylindricalSurface_iff {n : ℕ} (hn : 3 ≤ n) {R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cylindricalSurface hn R Ω ↔
      ‖planeFirstTwo (Nat.le_of_succ_le hn) x‖ = R ∧
        planeTail (Nat.le_of_succ_le hn) x ∈ Ω :=
  Iff.rfl

/-- Whenever `Ω` is Borel measurable, `cylindricalSurface hn R Ω` is Borel measurable in
`EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_cylindricalSurface {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))} (hΩ : MeasurableSet Ω) :
    MeasurableSet (cylindricalSurface hn R Ω) :=
  (isClosed_eq (continuous_norm.comp (continuous_planeFirstTwo _))
    continuous_const).measurableSet.inter
    (hΩ.preimage (measurable_planeTail _))

/-- Normalized `(n - 1)`-dimensional Euclidean Hausdorff surface measure $\mu_{R,\Omega}$ on
`cylindricalSurface hn R Ω`. -/
def cylinderSurfaceMeasure {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) : Measure (cylindricalSurface hn R Ω) :=
  (μHE[n - 1] (cylindricalSurface hn R Ω))⁻¹ •
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val

/-- Definitional characterization of `cylinderSurfaceMeasure`. -/
theorem cylinderSurfaceMeasure_def {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) :
    cylinderSurfaceMeasure hn R Ω =
      (μHE[n - 1] (cylindricalSurface hn R Ω))⁻¹ •
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val := by
  rfl

private lemma euclideanHausdorffMeasure_toLp_prod_eq_volume_mul {n : ℕ} (hn : 3 ≤ n)
    {A : Set ℝ} (hA : MeasurableSet A) {B : Set (EuclideanSpace ℝ (Fin (n - 2)))}
    (hB : MeasurableSet B) :
    μHE[n - 1] (WithLp.toLp 2 '' (A ×ˢ B)) = volume A * volume B := by
  have hfinrank :
      Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 2)))) = n - 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (n - 2)))).finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  rw [← hfinrank, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have himg :
      (WithLp.toLp 2 '' (A ×ˢ B) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 2))))) =
        WithLp.ofLp ⁻¹' (A ×ˢ B) := by
    ext p
    simp only [Set.mem_image, Set.mem_prod, Set.mem_preimage, Prod.exists]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact hab
    · rintro ⟨hp1, hp2⟩
      exact ⟨p.fst, p.snd, ⟨hp1, hp2⟩, WithLp.toLp_ofLp 2 p⟩
  rw [himg, (WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin (n - 2)))).measure_preimage
    (hA.prod hB).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]

/-- For `R > 0` and a measurable base set `Ω` with `0 < volume Ω`, the `(n - 1)`-dimensional
Euclidean Hausdorff measure of `cylindricalSurface hn R Ω` is strictly positive. -/
theorem euclideanHausdorffMeasure_cylindricalSurface_pos {n : ℕ} (hn : 3 ≤ n) {R : ℝ}
    (hR : 0 < R) {Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω) :
    0 < μHE[n - 1] (cylindricalSurface hn R Ω) := by
  let π₁ : EuclideanSpace ℝ (Fin n) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 2))) :=
    fun x ↦ WithLp.toLp 2 (x ⟨1, by omega⟩, planeTail (Nat.le_of_succ_le hn) x)
  have hπ₁_lip : LipschitzWith 1 π₁ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsub : π₁ x - π₁ y = π₁ (x - y) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [π₁]
    rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [π₁, WithLp.toLp_fst, WithLp.toLp_snd]
    have hsq := norm_sq_splitTwoEquiv (Nat.le_of_succ_le hn) (x - y)
    have hft := norm_sq_planeFirstTwo (Nat.le_of_succ_le hn) (x - y)
    have h1_le : ‖(x - y) ⟨1, by omega⟩‖ ^ 2 ≤
        ‖planeFirstTwo (Nat.le_of_succ_le hn) (x - y)‖ ^ 2 := by
      rw [hft, Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith
  have hsub :
      WithLp.toLp 2 '' (Ioo (-R) R ×ˢ Ω) ⊆ π₁ '' cylindricalSurface hn R Ω := by
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    let t := Real.sqrt (R ^ 2 - s ^ 2)
    have hts : R ^ 2 - s ^ 2 = t ^ 2 := by
      refine (Real.sq_sqrt ?_).symm
      nlinarith [hs.1, hs.2]
    let u : EuclideanSpace ℝ (Fin 2) := !₂[t, s]
    let x :=
      (splitTwoEquiv (Nat.le_of_succ_le hn)).symm (WithLp.toLp 2 (u, y))
    have hu_sq : ‖u‖ ^ 2 = R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      linarith [hts]
    have hx_mem : x ∈ cylindricalSurface hn R Ω := by
      rw [mem_cylindricalSurface_iff, planeFirstTwo_splitTwoEquiv_symm,
        planeTail_splitTwoEquiv_symm]
      exact ⟨(sq_eq_sq₀ (norm_nonneg _) hR.le).mp hu_sq, hy⟩
    refine ⟨x, hx_mem, ?_⟩
    apply WithLp.ofLp_injective 2
    have hx1 : x ⟨1, by omega⟩ = s := by
      dsimp only [x]
      rw [splitTwoEquiv_symm_apply]
      have h1_lt : (⟨1, by omega⟩ : Fin n).val < 2 := Nat.one_lt_two
      simp [h1_lt, u]
    have hxtail : planeTail (Nat.le_of_succ_le hn) x = y := by
      simp [x]
    ext <;> simp [π₁, hx1, hxtail]
  have hvol_pos : 0 < μHE[n - 1] (WithLp.toLp 2 '' (Ioo (-R) R ×ˢ Ω)) := by
    rw [euclideanHausdorffMeasure_toLp_prod_eq_volume_mul hn measurableSet_Ioo hΩ_meas,
      Real.volume_Ioo]
    have hIoo_pos : 0 < ENNReal.ofReal (R - -R) :=
      ENNReal.ofReal_pos.mpr (by linarith)
    exact ENNReal.mul_pos hIoo_pos.ne' hΩ_pos.ne'
  have hle_img :
      μHE[n - 1] (WithLp.toLp 2 '' (Ioo (-R) R ×ˢ Ω)) ≤
        μHE[n - 1] (cylindricalSurface hn R Ω) := by
    refine (measure_mono hsub).trans ?_
    have hlip :=
      hπ₁_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (n - 1)
        (s := cylindricalSurface hn R Ω)
    simpa only [ENNReal.coe_one, one_pow, one_mul] using hlip
  exact hvol_pos.trans_le hle_img

/-- For `R > 0` and a bounded base set `Ω`, the `(n - 1)`-dimensional Euclidean Hausdorff measure
of `cylindricalSurface hn R Ω` is finite. -/
theorem euclideanHausdorffMeasure_cylindricalSurface_lt_top {n : ℕ} (hn : 3 ≤ n) {R : ℝ}
    (hR : 0 < R) {Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    μHE[n - 1] (cylindricalSurface hn R Ω) < ⊤ := by
  obtain ⟨M, _, hM_sub⟩ := hΩ_bdd.subset_ball_lt 0 0
  let B : Set (EuclideanSpace ℝ (Fin (n - 2))) :=
    ball (0 : EuclideanSpace ℝ (Fin (n - 2))) M
  let f : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 2))) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (splitTwoEquiv (Nat.le_of_succ_le hn)).symm
      (WithLp.toLp 2
        (R • (addCircleHomeomorphSphereTwo (p.fst : AddCircle (1 : ℝ)) :
            EuclideanSpace ℝ (Fin 2)),
          p.snd))
  let K : ℝ≥0 := ⟨Real.sqrt (8 * Real.pi ^ 2 * R ^ 2 + 1), Real.sqrt_nonneg _⟩
  have hf_lip : LipschitzWith K f := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm_eq :
        ‖f p₁ - f p₂‖ =
          ‖WithLp.toLp 2
              (R • (addCircleHomeomorphSphereTwo (p₁.fst : AddCircle (1 : ℝ)) :
                  EuclideanSpace ℝ (Fin 2)), p₁.snd) -
            WithLp.toLp 2
              (R • (addCircleHomeomorphSphereTwo (p₂.fst : AddCircle (1 : ℝ)) :
                  EuclideanSpace ℝ (Fin 2)), p₂.snd)‖ := by
      dsimp only [f]
      rw [← map_sub, (splitTwoEquiv (Nat.le_of_succ_le hn)).symm.norm_map]
    rw [hnorm_eq]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).mp ?_
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have hK_coe : (K : ℝ) = Real.sqrt (8 * Real.pi ^ 2 * R ^ 2 + 1) := rfl
    rw [hK_coe, Real.sq_sqrt (by positivity)]
    have hc1 :
        (addCircleHomeomorphSphereTwo (p₁.fst : AddCircle (1 : ℝ)) :
            EuclideanSpace ℝ (Fin 2)) =
          !₂[Real.cos (2 * Real.pi * p₁.fst), Real.sin (2 * Real.pi * p₁.fst)] :=
      coe_addCircleHomeomorphSphereTwo_coe p₁.fst
    have hc2 :
        (addCircleHomeomorphSphereTwo (p₂.fst : AddCircle (1 : ℝ)) :
            EuclideanSpace ℝ (Fin 2)) =
          !₂[Real.cos (2 * Real.pi * p₂.fst), Real.sin (2 * Real.pi * p₂.fst)] :=
      coe_addCircleHomeomorphSphereTwo_coe p₂.fst
    have hcos :
        |Real.cos (2 * Real.pi * p₁.fst) - Real.cos (2 * Real.pi * p₂.fst)| ≤
          2 * Real.pi * |p₁.fst - p₂.fst| := by
      have h := Real.lipschitzWith_cos.dist_le_mul (2 * Real.pi * p₁.fst) (2 * Real.pi * p₂.fst)
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
        abs_of_pos Real.two_pi_pos] using h
    have hsin :
        |Real.sin (2 * Real.pi * p₁.fst) - Real.sin (2 * Real.pi * p₂.fst)| ≤
          2 * Real.pi * |p₁.fst - p₂.fst| := by
      have h := Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * p₁.fst) (2 * Real.pi * p₂.fst)
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
        abs_of_pos Real.two_pi_pos] using h
    have hfirst_sq :
        ‖WithLp.toLp 2
            (R • (addCircleHomeomorphSphereTwo (p₁.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)), p₁.snd) -
          WithLp.toLp 2
            (R • (addCircleHomeomorphSphereTwo (p₂.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)), p₂.snd)‖ ^ 2 ≤
          8 * Real.pi ^ 2 * R ^ 2 * ‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hdiff_sq :
          ‖R • (addCircleHomeomorphSphereTwo (p₁.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)) -
            R • (addCircleHomeomorphSphereTwo (p₂.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
            8 * Real.pi ^ 2 * R ^ 2 * ‖p₁.fst - p₂.fst‖ ^ 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, mul_pow, hc1, hc2,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        have hcos2 :
            (Real.cos (2 * Real.pi * p₁.fst) - Real.cos (2 * Real.pi * p₂.fst)) ^ 2 ≤
              (2 * Real.pi * |p₁.fst - p₂.fst|) ^ 2 := by
          nlinarith [abs_nonneg (Real.cos (2 * Real.pi * p₁.fst) -
            Real.cos (2 * Real.pi * p₂.fst)), sq_abs (Real.cos (2 * Real.pi * p₁.fst) -
            Real.cos (2 * Real.pi * p₂.fst))]
        have hsin2 :
            (Real.sin (2 * Real.pi * p₁.fst) - Real.sin (2 * Real.pi * p₂.fst)) ^ 2 ≤
              (2 * Real.pi * |p₁.fst - p₂.fst|) ^ 2 := by
          nlinarith [abs_nonneg (Real.sin (2 * Real.pi * p₁.fst) -
            Real.sin (2 * Real.pi * p₂.fst)), sq_abs (Real.sin (2 * Real.pi * p₁.fst) -
            Real.sin (2 * Real.pi * p₂.fst))]
        have htrig :
            R ^ 2 *
                ((Real.cos (2 * Real.pi * p₁.fst) - Real.cos (2 * Real.pi * p₂.fst)) ^ 2 +
                  (Real.sin (2 * Real.pi * p₁.fst) - Real.sin (2 * Real.pi * p₂.fst)) ^ 2) ≤
              8 * Real.pi ^ 2 * R ^ 2 * ‖p₁.fst - p₂.fst‖ ^ 2 := by
          calc
            R ^ 2 *
                ((Real.cos (2 * Real.pi * p₁.fst) - Real.cos (2 * Real.pi * p₂.fst)) ^ 2 +
                  (Real.sin (2 * Real.pi * p₁.fst) - Real.sin (2 * Real.pi * p₂.fst)) ^ 2)
                ≤ R ^ 2 * ((2 * Real.pi * |p₁.fst - p₂.fst|) ^ 2 +
                    (2 * Real.pi * |p₁.fst - p₂.fst|) ^ 2) := by
                  gcongr
            _ = 8 * Real.pi ^ 2 * R ^ 2 * ‖p₁.fst - p₂.fst‖ ^ 2 := by
                  rw [Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
                  ring
        simpa only [Real.norm_eq_abs, sq_abs] using htrig
      exact add_le_add_left hdiff_sq _
    have hprod_le :
        8 * Real.pi ^ 2 * R ^ 2 * ‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2 ≤
          (8 * Real.pi ^ 2 * R ^ 2 + 1) * (‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2) := by
      have h8 : 0 ≤ 8 * Real.pi ^ 2 * R ^ 2 := by positivity
      nlinarith [sq_nonneg ‖p₁.fst - p₂.fst‖, sq_nonneg ‖p₁.snd - p₂.snd‖]
    have h1 :
        ‖(WithLp.toLp 2
            (R • (addCircleHomeomorphSphereTwo (p₁.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)), p₁.snd) -
          WithLp.toLp 2
            (R • (addCircleHomeomorphSphereTwo (p₂.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)), p₂.snd)).fst‖ ^ 2 +
        ‖(WithLp.toLp 2
            (R • (addCircleHomeomorphSphereTwo (p₁.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)), p₁.snd) -
          WithLp.toLp 2
            (R • (addCircleHomeomorphSphereTwo (p₂.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)), p₂.snd)).snd‖ ^ 2 =
        ‖WithLp.toLp 2
            (R • (addCircleHomeomorphSphereTwo (p₁.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)), p₁.snd) -
          WithLp.toLp 2
            (R • (addCircleHomeomorphSphereTwo (p₂.fst : AddCircle (1 : ℝ)) :
                EuclideanSpace ℝ (Fin 2)), p₂.snd)‖ ^ 2 :=
      (WithLp.prod_norm_sq_eq_of_L2 _).symm
    rw [h1, WithLp.prod_norm_sq_eq_of_L2 (p₁ - p₂)]
    exact hfirst_sq.trans hprod_le
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hsub :
      cylindricalSurface hn R Ω ⊆ f '' (WithLp.toLp 2 '' (Ico (0 : ℝ) 1 ×ˢ B)) := by
    intro x hx
    rw [mem_cylindricalSurface_iff] at hx
    have hft_ne : planeFirstTwo (Nat.le_of_succ_le hn) x ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hx
      exact hR.ne' hx.1.symm
    let q :=
      (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm ⟨x, hft_ne⟩
    have hqx :
        (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) q :
          EuclideanSpace ℝ (Fin n)) = x :=
      congrArg Subtype.val
        ((cylindricalPolarHomeomorph
          (Nat.le_of_succ_le hn)).apply_symm_apply ⟨x, hft_ne⟩)
    have hρ : (q.2.1 : ℝ) = R := by
      simpa [q] using hx.1
    have htail : q.2.2 = planeTail (Nat.le_of_succ_le hn) x :=
      cylindricalPolarHomeomorph_symm_snd_snd (Nat.le_of_succ_le hn) ⟨x, hft_ne⟩
    let t_sub := AddCircle.equivIco (1 : ℝ) 0 q.1
    have ht_mem : (t_sub : ℝ) ∈ Ico (0 : ℝ) 1 := by
      simpa [zero_add] using t_sub.2
    have ht_coe : ((t_sub : ℝ) : AddCircle (1 : ℝ)) = q.1 := by
      have heq := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply q.1
      simp [t_sub]
    refine ⟨WithLp.toLp 2 ((t_sub : ℝ), q.2.2),
      ⟨((t_sub : ℝ), q.2.2), ⟨ht_mem, hM_sub (htail ▸ hx.2)⟩, rfl⟩, ?_⟩
    dsimp only [f, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [ht_coe, ← hρ, ← coe_cylindricalPolarHomeomorph]
    exact hqx
  have hfin_src :
      μHE[n - 1] (WithLp.toLp 2 '' (Ico (0 : ℝ) 1 ×ˢ B)) < ⊤ := by
    rw [euclideanHausdorffMeasure_toLp_prod_eq_volume_mul hn measurableSet_Ico measurableSet_ball,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul]
    exact measure_ball_lt_top
  have himg_le :=
    hf_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (n - 1)
      (s := WithLp.toLp 2 '' (Ico (0 : ℝ) 1 ×ˢ B))
  exact (measure_mono hsub).trans_lt (himg_le.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hfin_src))

/-- Whenever `3 ≤ n`, `0 < R`, and `Ω ⊂ ℝ^{n-2}` is a bounded Borel set of positive volume,
`cylinderSurfaceMeasure hn R Ω` is a probability measure on `cylindricalSurface hn R Ω`. -/
theorem isProbabilityMeasure_cylinderSurfaceMeasure {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_pos : 0 < volume Ω) :
    IsProbabilityMeasure (cylinderSurfaceMeasure hn R Ω) where
  measure_univ := by
    rw [cylinderSurfaceMeasure_def, _root_.smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe
        (measurableSet_cylindricalSurface hn R hΩ_meas)).comap_apply,
      Set.image_univ, Subtype.range_coe]
    exact ENNReal.inv_mul_cancel
      (euclideanHausdorffMeasure_cylindricalSurface_pos hn hR hΩ_meas hΩ_pos).ne'
      (euclideanHausdorffMeasure_cylindricalSurface_lt_top hn hR hΩ_bdd).ne

end CylinderDef

/-! ### 2. Circle Rotation Action on $\mathcal{C}_{R,\Omega}$ -/

section CylinderRotation

/-- Restriction of `planeRotation` to `cylindricalSurface hn R Ω`, as an isometry equivalence. -/
def cylinderRotation {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) (θ : AddCircle (1 : ℝ)) :
    cylindricalSurface hn R Ω ≃ᵢ cylindricalSurface hn R Ω where
  toFun x := ⟨planeRotation (Nat.le_of_succ_le hn) θ x, by
    rw [mem_cylindricalSurface_iff,
      norm_planeFirstTwo_planeRotation,
      planeTail_planeRotation]
    exact x.2⟩
  invFun x := ⟨planeRotation (Nat.le_of_succ_le hn) (-θ) x, by
    rw [mem_cylindricalSurface_iff,
      norm_planeFirstTwo_planeRotation,
      planeTail_planeRotation]
    exact x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  isometry_toFun x y :=
    (isometry_planeRotation (Nat.le_of_succ_le hn) θ).edist_eq
      (x : EuclideanSpace ℝ (Fin n)) y

/-- Coercion of `cylinderRotation hn R Ω θ x` to `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem coe_cylinderRotation {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) (θ : AddCircle (1 : ℝ))
    (x : cylindricalSurface hn R Ω) :
    (cylinderRotation hn R Ω θ x : EuclideanSpace ℝ (Fin n)) =
      planeRotation (Nat.le_of_succ_le hn) θ x := by
  rfl

/-- `cylinderRotation hn R Ω 0` is the identity on `cylindricalSurface hn R Ω`. -/
@[simp, grind =]
theorem cylinderRotation_zero {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) (x : cylindricalSurface hn R Ω) :
    cylinderRotation hn R Ω 0 x = x := by
  apply Subtype.ext
  rw [coe_cylinderRotation, planeRotation_zero]
  rfl

/-- Group law for `cylinderRotation`: adding angles composes the cylinder rotations. -/
@[simp, grind =]
theorem cylinderRotation_add {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) (α β : AddCircle (1 : ℝ))
    (x : cylindricalSurface hn R Ω) :
    cylinderRotation hn R Ω (α + β) x =
      cylinderRotation hn R Ω α (cylinderRotation hn R Ω β x) := by
  apply Subtype.ext
  rw [coe_cylinderRotation, coe_cylinderRotation, coe_cylinderRotation,
    planeRotation_planeRotation]

/-- Borel measurability of `cylinderRotation hn R Ω θ`. -/
@[fun_prop]
theorem measurable_cylinderRotation {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))) (θ : AddCircle (1 : ℝ)) :
    Measurable (cylinderRotation hn R Ω θ) :=
  (cylinderRotation hn R Ω θ).continuous.measurable

/-- `cylinderRotation hn R Ω θ` preserves `cylinderSurfaceMeasure hn R Ω`. -/
theorem measurePreserving_cylinderRotation {n : ℕ} (hn : 3 ≤ n) (R : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 2)))} (hΩ_meas : MeasurableSet Ω)
    (θ : AddCircle (1 : ℝ)) :
    MeasurePreserving (cylinderRotation hn R Ω θ)
      (cylinderSurfaceMeasure hn R Ω) (cylinderSurfaceMeasure hn R Ω) where
  measurable := measurable_cylinderRotation hn R Ω θ
  map_eq := by
    have hemb := MeasurableEmbedding.subtype_coe (measurableSet_cylindricalSurface hn R hΩ_meas)
    ext s hs
    rw [Measure.map_apply (measurable_cylinderRotation hn R Ω θ) hs]
    simp only [cylinderSurfaceMeasure_def, _root_.smul_apply, smul_eq_mul, hemb.comap_apply]
    congr 1
    have himg :
        Subtype.val '' (cylinderRotation hn R Ω θ ⁻¹' s) =
          planeRotation (Nat.le_of_succ_le hn) θ ⁻¹' (Subtype.val '' s) ∩
            cylindricalSurface hn R Ω := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨cylinderRotation hn R Ω θ y, hy, rfl⟩, y.2⟩
      · rintro ⟨⟨y, hy, hyx⟩, hxC⟩
        have hy' : cylinderRotation hn R Ω (-θ) y = ⟨x, hxC⟩ := by
          apply Subtype.ext
          change planeRotation (Nat.le_of_succ_le hn) (-θ) y = x
          rw [hyx, planeRotation_planeRotation, neg_add_cancel, planeRotation_zero]
          rfl
        refine ⟨⟨x, hxC⟩, ?_, rfl⟩
        have hrot : cylinderRotation hn R Ω θ ⟨x, hxC⟩ = y := by
          rw [← hy', ← cylinderRotation_add, add_neg_cancel, cylinderRotation_zero]
        rwa [hrot]
    have hpre_eq :
        planeRotation (Nat.le_of_succ_le hn) θ ⁻¹' (Subtype.val '' s) ∩
            cylindricalSurface hn R Ω =
          planeRotation (Nat.le_of_succ_le hn) θ ⁻¹' (Subtype.val '' s) := by
      refine Set.inter_eq_left.mpr ?_
      rintro x ⟨y, _, hyx⟩
      have hx_eq : x = (cylinderRotation hn R Ω (-θ) y : EuclideanSpace ℝ (Fin n)) := by
        change x = planeRotation (Nat.le_of_succ_le hn) (-θ) y
        rw [hyx, planeRotation_planeRotation, neg_add_cancel, planeRotation_zero]
        rfl
      rw [hx_eq]
      exact (cylinderRotation hn R Ω (-θ) y).2
    rw [himg, hpre_eq, euclideanHausdorffMeasure_preimage_planeRotation]

end CylinderRotation

end Papers.arxiv_2512_08676

end
