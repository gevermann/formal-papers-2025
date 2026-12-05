module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SymplecticFloer.NonSqueezing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2503_07965.AppendixDegenerate
public import Papers.arxiv_2503_07965.AppendixHamiltonianFlows
public import Papers.arxiv_2503_07965.Example3

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Example 4: Affine Gromov's Non-Squeezing Theorem

This module formalizes Section 2.6 (Example 4: Gromov's Non-Squeezing Theorem, `2nd_draft.tex`,
lines 234–247) of Updike, Bohlsen, Qin, and Fisch (`arXiv:2503.07965v1`, *On Minimizing Phase
Space Energies*) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.phaseSpaceOpenBall`,
  `Papers.arxiv_2503_07965.phaseSpaceClosedBall`,
  `Papers.arxiv_2503_07965.phaseSpaceOpenCylinder`, and
  `Papers.arxiv_2503_07965.phaseSpaceClosedCylinder`: canonical phase-space symplectic balls
  and cylinders bridged to `TauCeti.symplecticBall` and `TauCeti.symplecticCylinder`.
* `Papers.arxiv_2503_07965.sphereSurfaceArea`,
  `Papers.arxiv_2503_07965.example4Potential`,
  `Papers.arxiv_2503_07965.covarianceMatrix_openBallIndicator`, and
  `Papers.arxiv_2503_07965.linearGromovEnergy_example4Potential_eq`: sphere surface area,
  degenerate quadratic potential `x₁² + p₁²`, ball covariance matrix, and `ε → 0⁺` linear Gromov
  energy evaluation.
* `Papers.arxiv_2503_07965.ellipsoid_subset_closedCylinder_of_vadd`,
  `Papers.arxiv_2503_07965.integral_example4_ellipsoid_inv`,
  `Papers.arxiv_2503_07965.diag_le_sq_of_ellipsoid_inv_subset_closedCylinder`,
  `Papers.arxiv_2503_07965.affine_gromov_nonSqueezing_closed`,
  `Papers.arxiv_2503_07965.affine_gromov_nonSqueezing`, and
  `Papers.arxiv_2503_07965.affine_gromov_nonSqueezing_isAffineSymplectomorphism`: energy-based
  proof of affine Gromov non-squeezing.
* `Papers.arxiv_2503_07965.example4_erratum_unparenthesized_coeff_ne` and
  `Papers.arxiv_2503_07965.example4_erratum_volume_ellipsoid_ne`: formal disproofs of the
  missing-parentheses and `El(M)` vs `El(M⁻¹)` typos in Section 2.6.

## Source correspondence

* Section 2.6 (`2nd_draft.tex`, lines 234–247, Example 4): `phaseSpaceOpenBall`,
  `phaseSpaceClosedBall`, `phaseSpaceOpenCylinder`, `phaseSpaceClosedCylinder`,
  `sphereSurfaceArea`, `example4Potential`, `covarianceMatrix_openBallIndicator`,
  `linearGromovEnergy_example4Potential_eq`, `ellipsoid_subset_closedCylinder_of_vadd`,
  `integral_example4_ellipsoid_inv`, `diag_le_sq_of_ellipsoid_inv_subset_closedCylinder`,
  `affine_gromov_nonSqueezing_closed`, `affine_gromov_nonSqueezing`, and
  `affine_gromov_nonSqueezing_isAffineSymplectomorphism`.

## Formalization Notes

* Section 2.6 (`2nd_draft.tex`, line 237): the denominators `2n+2(2n)` and `n+1(2n)` omit
  parentheses around `(2n+2)` and `(n+1)`; see `example4_erratum_unparenthesized_coeff_ne`.
* Section 2.6 (`2nd_draft.tex`, line 247): the text writes `El(M)` where the image ellipsoid is
  `El(M⁻¹)`; for `R ≠ 1` and `det M = R^{4n}`, `volume (ellipsoid M) ≠ volume (B(R))` whereas
  `volume (ellipsoid M⁻¹) = volume (B(R))`; see `example4_erratum_volume_ellipsoid_ne`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder Nat Pointwise Topology
open scoped Matrix.SpecialLinearGroup

namespace Papers.arxiv_2503_07965

private lemma card_phaseSpace_eq (n : ℕ) : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
  rw [Fintype.card_sum, Fintype.card_fin, two_mul]

private lemma continuous_dotProduct_mulVec_one (n : ℕ) :
    Continuous (fun z : PhaseSpace n ↦ dotProduct z z) := by
  simp only [dotProduct]
  fun_prop

/-! ### 1. Symplectic Balls, Cylinders, Surface Area, and Potential -/

/-- Open Euclidean ball `{ z | √(z · z) < R }` of radius `R` in `PhaseSpace n`. -/
def phaseSpaceOpenBall (n : ℕ) (R : ℝ) : Set (PhaseSpace n) :=
  { z | Real.sqrt (dotProduct z z) < R }

lemma phaseSpaceOpenBall_def (n : ℕ) (R : ℝ) :
    phaseSpaceOpenBall n R = { z | Real.sqrt (dotProduct z z) < R } := by rfl

@[simp]
lemma mem_phaseSpaceOpenBall_iff {n : ℕ} {R : ℝ} {z : PhaseSpace n} :
    z ∈ phaseSpaceOpenBall n R ↔ Real.sqrt (dotProduct z z) < R := by rfl

lemma mem_phaseSpaceOpenBall_iff_sq {n : ℕ} {R : ℝ} (hR : 0 < R) {z : PhaseSpace n} :
    z ∈ phaseSpaceOpenBall n R ↔ dotProduct z z < R ^ 2 := by
  rw [mem_phaseSpaceOpenBall_iff, Real.sqrt_lt' hR]

theorem isOpen_phaseSpaceOpenBall (n : ℕ) (R : ℝ) : IsOpen (phaseSpaceOpenBall n R) :=
  isOpen_lt (continuous_dotProduct_mulVec_one n).sqrt continuous_const

/-- Closed Euclidean ball `{ z | √(z · z) ≤ R }` of radius `R` in `PhaseSpace n`. -/
def phaseSpaceClosedBall (n : ℕ) (R : ℝ) : Set (PhaseSpace n) :=
  { z | Real.sqrt (dotProduct z z) ≤ R }

lemma phaseSpaceClosedBall_def (n : ℕ) (R : ℝ) :
    phaseSpaceClosedBall n R = { z | Real.sqrt (dotProduct z z) ≤ R } := by rfl

@[simp]
lemma mem_phaseSpaceClosedBall_iff {n : ℕ} {R : ℝ} {z : PhaseSpace n} :
    z ∈ phaseSpaceClosedBall n R ↔ Real.sqrt (dotProduct z z) ≤ R := by rfl

lemma mem_phaseSpaceClosedBall_iff_sq {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {z : PhaseSpace n} :
    z ∈ phaseSpaceClosedBall n R ↔ dotProduct z z ≤ R ^ 2 := by
  rw [mem_phaseSpaceClosedBall_iff, Real.sqrt_le_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR, h⟩⟩

theorem isClosed_phaseSpaceClosedBall (n : ℕ) (R : ℝ) : IsClosed (phaseSpaceClosedBall n R) :=
  isClosed_le (continuous_dotProduct_mulVec_one n).sqrt continuous_const

theorem phaseSpaceOpenBall_subset_phaseSpaceClosedBall (n : ℕ) (R : ℝ) :
    phaseSpaceOpenBall n R ⊆ phaseSpaceClosedBall n R := fun _ h ↦
  mem_phaseSpaceClosedBall_iff.mpr (le_of_lt (mem_phaseSpaceOpenBall_iff.mp h))

theorem closure_phaseSpaceOpenBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    closure (phaseSpaceOpenBall n R) = phaseSpaceClosedBall n R := by
  apply Subset.antisymm
  · exact (isClosed_phaseSpaceClosedBall n R).closure_subset_iff.mpr
      (phaseSpaceOpenBall_subset_phaseSpaceClosedBall n R)
  · intro z hz
    let f : ℕ → PhaseSpace n := fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) • z
    have hf_mem : ∀ k : ℕ, f k ∈ phaseSpaceOpenBall n R := fun k ↦ by
      rw [mem_phaseSpaceOpenBall_iff_sq hR]
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      have hk_lt1 : ((k : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      let c : ℝ := 1 - ((k : ℝ) + 2)⁻¹
      have hquad : dotProduct (f k) (f k) = c ^ 2 * dotProduct z z := by
        dsimp [f, c]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
      have hc2 : c ^ 2 < 1 := by
        simpa using (sq_lt_sq₀ (sub_nonneg.mpr hk_lt1.le) zero_le_one).mpr (sub_lt_self 1 hk_pos)
      rw [hquad]
      exact (mul_le_mul_of_nonneg_left ((mem_phaseSpaceClosedBall_iff_sq hR.le).mp hz)
        (sq_nonneg c)).trans_lt (by nlinarith [sq_pos_of_pos hR])
    have htend : Tendsto f atTop (𝓝 z) := by
      have hinv := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa only [f, Function.comp_apply, sub_zero, one_smul] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul_const z)
    exact mem_closure_of_tendsto htend (Eventually.of_forall hf_mem)

/-- Open symplectic cylinder `{ z | √(q₀² + p₀²) < r }` in `PhaseSpace n`. -/
def phaseSpaceOpenCylinder (n : ℕ) [NeZero n] (r : ℝ) : Set (PhaseSpace n) :=
  { z | Real.sqrt (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2) < r }

lemma phaseSpaceOpenCylinder_def (n : ℕ) [NeZero n] (r : ℝ) :
    phaseSpaceOpenCylinder n r =
      { z | Real.sqrt (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2) < r } := by rfl

@[simp]
lemma mem_phaseSpaceOpenCylinder_iff {n : ℕ} [NeZero n] {r : ℝ} {z : PhaseSpace n} :
    z ∈ phaseSpaceOpenCylinder n r ↔
      Real.sqrt (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2) < r := by rfl

lemma mem_phaseSpaceOpenCylinder_iff_sq {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {z : PhaseSpace n} :
    z ∈ phaseSpaceOpenCylinder n r ↔ z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 < r ^ 2 := by
  rw [mem_phaseSpaceOpenCylinder_iff, Real.sqrt_lt' hr]

theorem isOpen_phaseSpaceOpenCylinder (n : ℕ) [NeZero n] (r : ℝ) :
    IsOpen (phaseSpaceOpenCylinder n r) :=
  isOpen_lt ((((continuous_apply (Sum.inl 0)).pow 2).add
    ((continuous_apply (Sum.inr 0)).pow 2)).sqrt) continuous_const

/-- Closed symplectic cylinder `{ z | √(q₀² + p₀²) ≤ r }` in `PhaseSpace n`. -/
def phaseSpaceClosedCylinder (n : ℕ) [NeZero n] (r : ℝ) : Set (PhaseSpace n) :=
  { z | Real.sqrt (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2) ≤ r }

lemma phaseSpaceClosedCylinder_def (n : ℕ) [NeZero n] (r : ℝ) :
    phaseSpaceClosedCylinder n r =
      { z | Real.sqrt (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2) ≤ r } := by rfl

@[simp]
lemma mem_phaseSpaceClosedCylinder_iff {n : ℕ} [NeZero n] {r : ℝ} {z : PhaseSpace n} :
    z ∈ phaseSpaceClosedCylinder n r ↔
      Real.sqrt (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2) ≤ r := by rfl

lemma mem_phaseSpaceClosedCylinder_iff_sq {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 ≤ r)
    {z : PhaseSpace n} :
    z ∈ phaseSpaceClosedCylinder n r ↔ z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 ≤ r ^ 2 := by
  rw [mem_phaseSpaceClosedCylinder_iff, Real.sqrt_le_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr, h⟩⟩

theorem isClosed_phaseSpaceClosedCylinder (n : ℕ) [NeZero n] (r : ℝ) :
    IsClosed (phaseSpaceClosedCylinder n r) :=
  isClosed_le ((((continuous_apply (Sum.inl 0)).pow 2).add
    ((continuous_apply (Sum.inr 0)).pow 2)).sqrt) continuous_const

theorem phaseSpaceOpenCylinder_subset_phaseSpaceClosedCylinder (n : ℕ) [NeZero n] (r : ℝ) :
    phaseSpaceOpenCylinder n r ⊆ phaseSpaceClosedCylinder n r := fun _ h ↦
  mem_phaseSpaceClosedCylinder_iff.mpr (le_of_lt (mem_phaseSpaceOpenCylinder_iff.mp h))

theorem phaseSpaceProdEquiv_image_openBall (n : ℕ) (R : ℝ) :
    phaseSpaceProdEquiv n '' phaseSpaceOpenBall n R = TauCeti.symplecticBall n R := by
  ext qp
  refine ⟨?_, fun hqp ↦ ⟨(phaseSpaceProdEquiv n).symm qp, ?_,
    (phaseSpaceProdEquiv n).apply_symm_apply qp⟩⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_phaseSpaceOpenBall_iff] at hz
    rw [TauCeti.mem_symplecticBall_iff]
    have hnorm : ‖(phaseSpaceProdEquiv n z).1‖ ^ 2 + ‖(phaseSpaceProdEquiv n z).2‖ ^ 2 =
        dotProduct z z := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Fintype.sum_sum_type, sq, phaseSpaceProdEquiv_fst_apply,
        phaseSpaceProdEquiv_snd_apply]
    rwa [hnorm]
  · rw [TauCeti.mem_symplecticBall_iff] at hqp
    rw [mem_phaseSpaceOpenBall_iff]
    have hnorm : dotProduct ((phaseSpaceProdEquiv n).symm qp) ((phaseSpaceProdEquiv n).symm qp) =
        ‖qp.1‖ ^ 2 + ‖qp.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Fintype.sum_sum_type, sq, phaseSpaceProdEquiv_symm_inl,
        phaseSpaceProdEquiv_symm_inr]
    rwa [hnorm]

theorem phaseSpaceProdEquiv_image_openCylinder (n : ℕ) [NeZero n] (r : ℝ) :
    phaseSpaceProdEquiv n '' phaseSpaceOpenCylinder n r = TauCeti.symplecticCylinder n r := by
  ext qp
  refine ⟨?_, fun hqp ↦ ⟨(phaseSpaceProdEquiv n).symm qp, ?_,
    (phaseSpaceProdEquiv n).apply_symm_apply qp⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [TauCeti.mem_symplecticCylinder_iff, phaseSpaceProdEquiv_fst_apply,
      phaseSpaceProdEquiv_snd_apply] using hz
  · simpa [TauCeti.mem_symplecticCylinder_iff, phaseSpaceProdEquiv_symm_inl,
      phaseSpaceProdEquiv_symm_inr] using hqp

theorem phaseSpaceClosedBall_eq_ellipsoid {n : ℕ} {R : ℝ} (hR : 0 < R) :
    phaseSpaceClosedBall n R =
      ellipsoid ((R ^ 2)⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
  ext z
  rw [mem_phaseSpaceClosedBall_iff_sq hR.le, mem_ellipsoid_iff, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ (sq_pos_of_pos hR), mul_one]

theorem volume_phaseSpaceOpenBall (n : ℕ) [NeZero n] (R : ℝ) :
    volume (phaseSpaceOpenBall n R) =
      ENNReal.ofReal R ^ (2 * n) * ENNReal.ofReal (Real.pi ^ n / (n : ℕ)!) := by
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin n)
  have hpre : (WithLp.toLp 2 : PhaseSpace n → E) ⁻¹' Metric.ball (0 : E) R =
      phaseSpaceOpenBall n R := by
    ext z; simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_phaseSpaceOpenBall_iff]
    have hsq : ‖WithLp.toLp 2 z‖ = Real.sqrt (dotProduct z z) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [hsq]
  rw [← hpre, (PiLp.volume_preserving_toLp (Fin n ⊕ Fin n)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  have hfin : Module.finrank ℝ E = 2 * n := by
    dsimp [E]; rw [finrank_euclideanSpace, card_phaseSpace_eq]
  have _ := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [hfin]; exact Nat.mul_pos two_pos (NeZero.pos n))
  simpa only [hfin] using InnerProductSpace.volume_ball_of_dim_even hfin (0 : E) R

theorem volume_phaseSpaceClosedBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 ≤ R) :
    volume (phaseSpaceClosedBall n R) =
      ENNReal.ofReal (R ^ (2 * n) * (Real.pi ^ n / (n : ℕ)!)) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hzero : phaseSpaceClosedBall n 0 = {(0 : PhaseSpace n)} := by
      ext z; simp only [mem_phaseSpaceClosedBall_iff_sq le_rfl, sq, mul_zero, Set.mem_singleton_iff]
      refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ by subst h; simp⟩
      have hsq : z k ^ 2 ≤ dotProduct z z := by
        simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j ↦ z j * z j)
          (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans h) (sq_nonneg _))
    rw [hzero, measure_singleton, zero_pow (Nat.mul_pos two_pos (NeZero.pos n)).ne', zero_mul,
      ENNReal.ofReal_zero]
  · let M₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (R ^ 2)⁻¹ • 1
    have hM₀ : M₀.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_pos hR_pos))
    have hdet : M₀.det = (R ^ (4 * n))⁻¹ := by
      dsimp [M₀]
      rw [det_smul, card_phaseSpace_eq, det_one, mul_one, inv_pow, ← pow_mul,
        show 2 * (2 * n) = 4 * n by ring]
    have hsqrt : Real.sqrt M₀.det = (R ^ (2 * n))⁻¹ := by
      rw [hdet, Real.sqrt_inv, show R ^ (4 * n) = (R ^ (2 * n)) ^ 2 by rw [← pow_mul]; ring_nf,
        Real.sqrt_sq (by positivity)]
    rw [phaseSpaceClosedBall_eq_ellipsoid hR_pos, volume_ellipsoid hM₀, hsqrt, inv_inv]

/-- Surface area `|S^{2n-1}| = 2n · π^n / n!` of the unit sphere in `PhaseSpace n`. -/
noncomputable def sphereSurfaceArea (n : ℕ) : ℝ :=
  (2 * n : ℝ) * (Real.pi ^ n / (n : ℕ)!)

lemma sphereSurfaceArea_def (n : ℕ) :
    sphereSurfaceArea n = (2 * n : ℝ) * (Real.pi ^ n / (n : ℕ)!) := by rfl

private lemma sphereSurfaceArea_pos (n : ℕ) [NeZero n] : 0 < sphereSurfaceArea n := by
  have _ : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [sphereSurfaceArea_def]
  positivity

theorem sphereSurfaceArea_eq_toSphere_real (n : ℕ) [NeZero n] :
    sphereSurfaceArea n =
      (volume : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))).toSphere.real Set.univ := by
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin n)
  have hfin : Module.finrank ℝ E = 2 * n := by
    dsimp [E]; rw [finrank_euclideanSpace, card_phaseSpace_eq]
  have _ := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [hfin]; exact Nat.mul_pos two_pos (NeZero.pos n))
  rw [MeasureTheory.Measure.toSphere_real_apply_univ, hfin, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even hfin (0 : E) 1,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
    sphereSurfaceArea_def]
  push_cast; rfl

/-- Degenerate quadratic potential `ℰ(z) = x₁² + p₁²` for affine Gromov non-squeezing. -/
def example4Potential (n : ℕ) [NeZero n] : CenteredQuadraticPotential n where
  V₀ := 0
  d := 0
  V := Matrix.diagonal (Sum.elim (Pi.single 0 1) (Pi.single 0 1))
  V_symm := Matrix.isSymm_diagonal _

@[simp] lemma example4Potential_V₀ (n : ℕ) [NeZero n] : (example4Potential n).V₀ = 0 := by rfl
@[simp] lemma example4Potential_d (n : ℕ) [NeZero n] : (example4Potential n).d = 0 := by rfl

@[simp] lemma example4Potential_V (n : ℕ) [NeZero n] :
    (example4Potential n).V = Matrix.diagonal (Sum.elim (Pi.single 0 1) (Pi.single 0 1)) := by
  rfl

lemma example4Potential_eval_def (n : ℕ) [NeZero n] :
    (example4Potential n).eval = fun z ↦ z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 := by
  ext z
  simp only [CenteredQuadraticPotential.eval_apply, example4Potential_V₀, example4Potential_d,
    example4Potential_V, zero_add, sub_zero, mulVec_diagonal, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]

lemma example4Potential_eval_apply (n : ℕ) [NeZero n] (z : PhaseSpace n) :
    (example4Potential n).eval z = z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 := by
  rw [example4Potential_eval_def]

theorem posSemidef_example4Potential_V (n : ℕ) [NeZero n] :
    (example4Potential n).V.PosSemidef := by
  rw [example4Potential_V, posSemidef_diagonal_iff]
  rintro (i | i) <;> simp [Pi.single_apply] <;> split_ifs <;> norm_num

/-! ### 2. Ball Moments, Degenerate `ε → 0⁺` Energy, and Cylinder Bounds -/

private lemma openBallIndicator_ae_eq_ellipsoidIndicator (n : ℕ) [NeZero n] {R : ℝ}
    (hR : 0 < R) :
    Set.indicator (phaseSpaceOpenBall n R) (1 : PhaseSpace n → ℝ) =ᵐ[volume]
      ellipsoidIndicator ((R ^ 2)⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
  let M₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (R ^ 2)⁻¹ • 1
  have hsub : phaseSpaceOpenBall n R ⊆ ellipsoid M₀ := by
    rw [← phaseSpaceClosedBall_eq_ellipsoid hR]
    exact phaseSpaceOpenBall_subset_phaseSpaceClosedBall n R
  have hvol_eq : volume (phaseSpaceOpenBall n R) = volume (ellipsoid M₀) := by
    rw [volume_phaseSpaceOpenBall, ← phaseSpaceClosedBall_eq_ellipsoid hR,
      volume_phaseSpaceClosedBall hR.le, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have hfin : volume (ellipsoid M₀) < ⊤ := by
    rw [← hvol_eq, volume_phaseSpaceOpenBall]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hnull : volume (ellipsoid M₀ \ phaseSpaceOpenBall n R) = 0 := by
    have hint_eq : ellipsoid M₀ ∩ phaseSpaceOpenBall n R = phaseSpaceOpenBall n R :=
      Set.inter_eq_right.mpr hsub
    have hadd := measure_inter_add_sdiff (μ := (volume : Measure (PhaseSpace n))) (ellipsoid M₀)
      (isOpen_phaseSpaceOpenBall n R).measurableSet
    rw [hint_eq, hvol_eq] at hadd
    exact WithTop.add_left_cancel hfin.ne (hadd.trans (add_zero _).symm)
  refine ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) hnull)
  classical
  by_contra hnot
  by_cases hzM : z ∈ ellipsoid M₀
  · have hzB : z ∈ phaseSpaceOpenBall n R := by_contra fun hno ↦ hnot ⟨hzM, hno⟩
    exact hz (by simp [ellipsoidIndicator_def, Set.indicator_of_mem hzB,
      Set.indicator_of_mem (show z ∈ ellipsoid ((R ^ 2)⁻¹ • (1 : Matrix _ _ ℝ)) from hzM)])
  · have hzB : z ∉ phaseSpaceOpenBall n R := fun h ↦ hzM (hsub h)
    exact hz (by simp [ellipsoidIndicator_def, Set.indicator_of_notMem hzB,
      Set.indicator_of_notMem (show z ∉ ellipsoid ((R ^ 2)⁻¹ • (1 : Matrix _ _ ℝ)) from hzM)])

/-- Covariance matrix of the open ball indicator `χ_{B(R)}`. -/
theorem covarianceMatrix_openBallIndicator {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    covarianceMatrix (Set.indicator (phaseSpaceOpenBall n R) (1 : PhaseSpace n → ℝ)) =
      (R ^ (2 * n + 2) / (2 * n * (2 * n + 2)) * sphereSurfaceArea n) •
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  let f₀ := Set.indicator (phaseSpaceOpenBall n R) (1 : PhaseSpace n → ℝ)
  let M₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (R ^ 2)⁻¹ • 1
  have hM₀ : M₀.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_pos hR))
  have hae : f₀ =ᵐ[volume] ellipsoidIndicator M₀ := openBallIndicator_ae_eq_ellipsoidIndicator n hR
  have hN : particleNumber f₀ = particleNumber (ellipsoidIndicator M₀) := by
    rw [particleNumber_def, particleNumber_def]; exact integral_congr_ae hae
  have hc : centerOfMass f₀ = centerOfMass (ellipsoidIndicator M₀) := by
    ext i
    have hint_eq : (∫ z, z i * f₀ z) = ∫ z, z i * ellipsoidIndicator M₀ z :=
      integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    simp only [centerOfMass_apply, hN, hint_eq]
  have hcov : covarianceMatrix f₀ = covarianceMatrix (ellipsoidIndicator M₀) := by
    ext i j
    simp only [covarianceMatrix_apply, hc, centerOfMass_ellipsoidIndicator, add_zero]
    exact integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
  have hM₀_inv : M₀⁻¹ = R ^ 2 • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
    inv_eq_right_inv (by simp [M₀, (sq_pos_of_pos hR).ne'])
  have hvol_M₀ : volume.real (ellipsoid M₀) = R ^ (2 * n) * (Real.pi ^ n / (n : ℕ)!) := by
    rw [measureReal_def, ← phaseSpaceClosedBall_eq_ellipsoid hR,
      volume_phaseSpaceClosedBall hR.le, ENNReal.toReal_ofReal (by positivity)]
  rw [hcov, covarianceMatrix_ellipsoidIndicator hM₀, hM₀_inv, hvol_M₀, smul_smul,
    sphereSurfaceArea_def]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  congr 1; field_simp; ring

private lemma two_le_col_sq_sum_of_mem_symplecticGroup {n : ℕ}
    (X : Matrix.symplecticGroup (Fin n) ℝ) (j : Fin n) :
    2 ≤ (∑ k : Fin n ⊕ Fin n, X.1 k (Sum.inl j) ^ 2) +
      ∑ k : Fin n ⊕ Fin n, X.1 k (Sum.inr j) ^ 2 := by
  let u : PhaseSpace n := fun k ↦ X.1 k (Sum.inl j)
  let w : PhaseSpace n := fun k ↦ X.1 k (Sum.inr j)
  let J := Matrix.symplecticJ n
  have hsym : X.1ᵀ * (J * X.1) = J := by
    rw [← Matrix.mul_assoc]
    exact mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp X.2
  have huv : dotProduct u (J *ᵥ w) = 1 := by
    have h0 := congrFun (congrFun hsym (Sum.inl j)) (Sum.inr j)
    have hJ0 : J (Sum.inl j) (Sum.inr j) = 1 := by simp [J, Matrix.symplecticJ_def]
    simpa only [Matrix.mul_apply, transpose_apply, u, w, hJ0, dotProduct, mulVec] using h0
  have hJw : dotProduct (J *ᵥ w) (J *ᵥ w) = dotProduct w w := by
    have hJJ : Jᵀ * J = 1 := by
      rw [Matrix.symplecticJ_transpose, neg_mul, Matrix.symplecticJ_mul_symplecticJ, neg_neg]
    rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, hJJ, one_mulVec]
  have hnn : 0 ≤ dotProduct (u - J *ᵥ w) (u - J *ᵥ w) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hJw, huv, dotProduct_comm (J *ᵥ w) u,
    huv] at hnn
  have hle : 2 ≤ dotProduct u u + dotProduct w w := by linarith
  simpa only [dotProduct, sq, u, w] using hle

/-- Regularized linear Gromov energy of `example4Potential n` on `χ_{B(R)}` (`ε > 0`). -/
theorem linearGromovEnergy_example4Potential_regularize {n : ℕ} [NeZero n] {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    linearGromovEnergy ((example4Potential n).regularize ε).eval
        (Set.indicator (phaseSpaceOpenBall n R) (1 : PhaseSpace n → ℝ)) =
      R ^ (2 * n + 2) / (2 * n * (2 * n + 2)) * sphereSurfaceArea n * 2 * (1 + n * ε) := by
  let f₀ := Set.indicator (phaseSpaceOpenBall n R) (1 : PhaseSpace n → ℝ)
  let M₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (R ^ 2)⁻¹ • 1
  have hM₀ : M₀.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_pos hR))
  have hae : f₀ =ᵐ[volume] ellipsoidIndicator M₀ := openBallIndicator_ae_eq_ellipsoidIndicator n hR
  have hf_int : Integrable f₀ := (integrable_ellipsoidIndicator hM₀).congr hae.symm
  have hN : 0 < particleNumber f₀ := by
    rw [particleNumber_def, integral_congr_ae hae, ← particleNumber_def]
    exact particleNumber_ellipsoidIndicator_pos hM₀
  have hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z) := fun i ↦
    (integrable_coord_mul_ellipsoidIndicator hM₀ i).congr
      (hae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  have hc0 : centerOfMass f₀ = 0 := by
    ext i
    have hint_eq : (∫ z, z i * f₀ z) = ∫ z, z i * ellipsoidIndicator M₀ z :=
      integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    have hN_eq : particleNumber f₀ = particleNumber (ellipsoidIndicator M₀) := by
      rw [particleNumber_def, particleNumber_def]; exact integral_congr_ae hae
    have hcm := congrFun (centerOfMass_ellipsoidIndicator M₀) i
    simpa only [centerOfMass_apply, hN_eq, hint_eq, Pi.zero_apply] using hcm
  have hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀)) := fun i j ↦ by
    rw [hc0]
    simp only [add_zero]
    have hbase : Integrable (fun z ↦ z i * z j * ellipsoidIndicator M₀ z) := by
      simpa [centerOfMass_ellipsoidIndicator] using
        integrable_coord_mul_coord_mul_ellipsoidIndicator hM₀ i j
    exact hbase.congr (hae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  have hVε : ((example4Potential n).regularize ε).V.PosSemidef := by
    rw [CenteredQuadraticPotential.regularize_V]
    exact (posDef_add_smul_one_of_posSemidef (posSemidef_example4Potential_V n) hε).posSemidef
  have hnn : ∀ z, 0 ≤ f₀ z := fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  change linearGromovEnergy ((example4Potential n).regularize ε).eval f₀ =
    R ^ (2 * n + 2) / (2 * n * (2 * n + 2)) * sphereSurfaceArea n * 2 * (1 + n * ε)
  rw [linearGromovEnergy_eq_of_posSemidef ((example4Potential n).regularize ε) hVε
    hnn hN hf_int hzm hint,
    CenteredQuadraticPotential.regularize_V₀, example4Potential_V₀, mul_zero, zero_add,
    show covarianceMatrix f₀ = covarianceMatrix (Set.indicator (phaseSpaceOpenBall n R) 1) from rfl,
    covarianceMatrix_openBallIndicator hR]
  let c : ℝ := R ^ (2 * n + 2) / (2 * n * (2 * n + 2)) * sphereSurfaceArea n
  have hc_pos : 0 < c := by
    have _ : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    dsimp [c]; rw [sphereSurfaceArea_def]; positivity
  have htr_eq : ∀ X : Matrix.symplecticGroup (Fin n) ℝ,
      (X.1 * ((example4Potential n).regularize ε).V * X.1ᵀ * (c • 1)).trace =
        c * ((X.1 * (example4Potential n).V * X.1ᵀ).trace +
          ε * (X.1 * (1 : Matrix _ _ ℝ) * X.1ᵀ).trace) := fun X ↦ by
    rw [CenteredQuadraticPotential.regularize_V, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htr_V : ∀ X : Matrix.symplecticGroup (Fin n) ℝ,
      (X.1 * (example4Potential n).V * X.1ᵀ).trace =
        (∑ k, X.1 k (Sum.inl 0) ^ 2) + ∑ k, X.1 k (Sum.inr 0) ^ 2 := fun X ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, example4Potential_V,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.mem_univ, ite_true,
      transpose_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.single_apply,
      ite_mul, mul_one, zero_mul, Finset.sum_ite_eq', Finset.sum_add_distrib, sq]
  have htr_1 : ∀ X : Matrix.symplecticGroup (Fin n) ℝ,
      (X.1 * (1 : Matrix _ _ ℝ) * X.1ᵀ).trace =
        ∑ j : Fin n, ((∑ k, X.1 k (Sum.inl j) ^ 2) + ∑ k, X.1 k (Sum.inr j) ^ 2) := fun X ↦ by
    rw [Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, ← sq]
    rw [Finset.sum_comm, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hge : ∀ X : Matrix.symplecticGroup (Fin n) ℝ,
      c * 2 * (1 + n * ε) ≤
        (X.1 * ((example4Potential n).regularize ε).V * X.1ᵀ * (c • 1)).trace := fun X ↦ by
    rw [htr_eq X]
    have h1 : 2 ≤ (X.1 * (example4Potential n).V * X.1ᵀ).trace := by
      rw [htr_V X]; exact two_le_col_sq_sum_of_mem_symplecticGroup X 0
    have h2 : (2 * n : ℝ) ≤ (X.1 * (1 : Matrix _ _ ℝ) * X.1ᵀ).trace := by
      rw [htr_1 X]
      calc (2 * n : ℝ) = ∑ _j : Fin n, (2 : ℝ) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ two_le_col_sq_sum_of_mem_symplecticGroup X j
    have hmid : 2 * (1 + (n : ℝ) * ε) ≤
        (X.1 * (example4Potential n).V * X.1ᵀ).trace +
          ε * (X.1 * (1 : Matrix _ _ ℝ) * X.1ᵀ).trace := by
      nlinarith [hε.le]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmid hc_pos.le
  have hat : ((1 : Matrix.symplecticGroup (Fin n) ℝ).1 *
      ((example4Potential n).regularize ε).V *
      (1 : Matrix.symplecticGroup (Fin n) ℝ).1ᵀ * (c • 1)).trace = c * 2 * (1 + n * ε) := by
    rw [htr_eq 1, htr_V 1, htr_1 1]
    simp [OneMemClass.coe_one, Matrix.one_apply, sq]
    ring
  exact le_antisymm ((ciInf_le ⟨c * 2 * (1 + n * ε), by rintro _ ⟨X, rfl⟩; exact hge X⟩ 1).trans_eq
    hat) (le_ciInf hge)

/-- Exact linear Gromov energy and static energy for Example 4. -/
theorem linearGromovEnergy_example4Potential_eq {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    let f₀ := Set.indicator (phaseSpaceOpenBall n R) (1 : PhaseSpace n → ℝ)
    linearGromovEnergy (example4Potential n).eval f₀ =
        R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n ∧
      R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n =
        distributionEnergy (example4Potential n).eval f₀ := by
  intro f₀
  let M₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (R ^ 2)⁻¹ • 1
  have hM₀ : M₀.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_pos hR))
  have hae : f₀ =ᵐ[volume] ellipsoidIndicator M₀ := openBallIndicator_ae_eq_ellipsoidIndicator n hR
  have hf_int : Integrable f₀ := (integrable_ellipsoidIndicator hM₀).congr hae.symm
  have hN : 0 < particleNumber f₀ := by
    rw [particleNumber_def, integral_congr_ae hae, ← particleNumber_def]
    exact particleNumber_ellipsoidIndicator_pos hM₀
  have hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z) := fun i ↦
    (integrable_coord_mul_ellipsoidIndicator hM₀ i).congr
      (hae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  have hc0 : centerOfMass f₀ = 0 := by
    ext i
    have hint_eq : (∫ z, z i * f₀ z) = ∫ z, z i * ellipsoidIndicator M₀ z :=
      integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    have hN_eq : particleNumber f₀ = particleNumber (ellipsoidIndicator M₀) := by
      rw [particleNumber_def, particleNumber_def]; exact integral_congr_ae hae
    have hcm := congrFun (centerOfMass_ellipsoidIndicator M₀) i
    simpa only [centerOfMass_apply, hN_eq, hint_eq, Pi.zero_apply] using hcm
  have hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀)) := fun i j ↦ by
    rw [hc0]
    simp only [add_zero]
    have hbase : Integrable (fun z ↦ z i * z j * ellipsoidIndicator M₀ z) := by
      simpa [centerOfMass_ellipsoidIndicator] using
        integrable_coord_mul_coord_mul_ellipsoidIndicator hM₀ i j
    exact hbase.congr (hae.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  have htend1 := tendsto_linearGromovEnergy_regularize (example4Potential n)
    (posSemidef_example4Potential_V n) (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    hN hf_int hzm hint
  let c : ℝ := R ^ (2 * n + 2) / (2 * n * (2 * n + 2)) * sphereSurfaceArea n
  have htend2 :
      Tendsto (fun ε : ℝ ↦ c * 2 * (1 + n * ε)) (𝓝[>] 0) (𝓝 (c * 2 * (1 + n * 0))) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)).const_mul _).mono_left
      nhdsWithin_le_nhds
  have htend3 :
      Tendsto (fun ε : ℝ ↦ linearGromovEnergy ((example4Potential n).regularize ε).eval f₀)
        (𝓝[>] 0) (𝓝 (c * 2 * (1 + n * 0))) :=
    htend2.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦
      (linearGromovEnergy_example4Potential_regularize hR hε).symm)
  have hval : c * 2 * (1 + n * 0) =
      R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n := by
    dsimp [c]; have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); field_simp; ring
  have hE : linearGromovEnergy (example4Potential n).eval f₀ =
      R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n :=
    (tendsto_nhds_unique htend1 htend3).trans hval
  have hdist : distributionEnergy (example4Potential n).eval f₀ =
      R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n := by
    have htr := integral_quadForm_comp_eq_trace (example4Potential n).V
      (1 : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) hint
    simp only [Matrix.SpecialLinearGroup.coe_one, inv_one, one_mulVec, hc0, add_zero,
      Matrix.mul_one, transpose_one] at htr
    let ind : PhaseSpace n → ℝ := Set.indicator (phaseSpaceOpenBall n R) 1
    change (∫ z : PhaseSpace n, z ⬝ᵥ (example4Potential n).V *ᵥ z * f₀ z) =
      ((example4Potential n).V * covarianceMatrix ind).trace at htr
    rw [covarianceMatrix_openBallIndicator hR, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul] at htr
    rw [distributionEnergy_def]
    have hpot : (fun z : PhaseSpace n ↦ (example4Potential n).eval z * f₀ z) =
        fun z ↦ dotProduct z ((example4Potential n).V *ᵥ z) * f₀ z := by
      ext z; simp [CenteredQuadraticPotential.eval_apply]
    have hVtr : (example4Potential n).V.trace = 2 := by
      simp [example4Potential_V, Matrix.trace, Fintype.sum_sum_type, Pi.single_apply]
      norm_num
    rw [hpot, htr, hVtr, ← hval]
    ring
  exact ⟨hE, hdist.symm⟩

/-- Centering a translated ellipsoid `z₀ +ᵥ El(M⁻¹) ⊆ Z(r)` preserves containment in `Z(r)` and
does not increase the Example 4 energy. -/
theorem ellipsoid_subset_closedCylinder_of_vadd {n : ℕ} [NeZero n]
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef)
    {z₀ : PhaseSpace n} {r : ℝ} (hsub : z₀ +ᵥ ellipsoid M⁻¹ ⊆ phaseSpaceClosedCylinder n r) :
    ellipsoid M⁻¹ ⊆ phaseSpaceClosedCylinder n r ∧
      (∫ z in ellipsoid M⁻¹, (example4Potential n).eval z) ≤
        ∫ z in z₀ +ᵥ ellipsoid M⁻¹, (example4Potential n).eval z := by
  have hsymm : ∀ w : PhaseSpace n, -w ∈ ellipsoid M⁻¹ ↔ w ∈ ellipsoid M⁻¹ := fun w ↦ by
    simp [mem_ellipsoid_iff, mulVec_neg, dotProduct_neg, neg_dotProduct]
  have hr : 0 ≤ r := by
    have hmem : z₀ ∈ z₀ +ᵥ ellipsoid M⁻¹ := ⟨0, by simp [mem_ellipsoid_iff], add_zero z₀⟩
    exact (Real.sqrt_nonneg _).trans (mem_phaseSpaceClosedCylinder_iff.mp (hsub hmem))
  have hsub0 : ellipsoid M⁻¹ ⊆ phaseSpaceClosedCylinder n r := fun w hw ↦ by
    have hp := (mem_phaseSpaceClosedCylinder_iff_sq hr).mp (hsub ⟨w, hw, rfl⟩)
    have hm := (mem_phaseSpaceClosedCylinder_iff_sq hr).mp (hsub ⟨-w, (hsymm w).mpr hw, rfl⟩)
    rw [mem_phaseSpaceClosedCylinder_iff_sq hr]
    change (z₀ + w) (Sum.inl 0) ^ 2 + (z₀ + w) (Sum.inr 0) ^ 2 ≤ r ^ 2 at hp
    change (z₀ + -w) (Sum.inl 0) ^ 2 + (z₀ + -w) (Sum.inr 0) ^ 2 ≤ r ^ 2 at hm
    simp only [Pi.add_apply, Pi.neg_apply] at hp hm
    nlinarith [sq_nonneg (z₀ (Sum.inl 0)), sq_nonneg (z₀ (Sum.inr 0))]
  refine ⟨hsub0, ?_⟩
  let E := ellipsoid M⁻¹
  let g := (example4Potential n).eval
  have hg_cont : Continuous g := by
    rw [show g = fun z ↦ z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 from example4Potential_eval_def n]
    fun_prop
  have hint_pos : IntegrableOn (fun w ↦ g (z₀ + w)) E volume :=
    (hg_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_ellipsoid hM.inv)
  have hint_neg : IntegrableOn (fun w ↦ g (z₀ - w)) E volume :=
    (hg_cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (isCompact_ellipsoid hM.inv)
  have hint_g : IntegrableOn g E volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_ellipsoid hM.inv)
  have hvadd_meas : MeasurableSet (z₀ +ᵥ E) :=
    ((isCompact_ellipsoid hM.inv).image
      (continuous_const.add continuous_id :
        Continuous (fun w : PhaseSpace n ↦ z₀ +ᵥ w))).isClosed.measurableSet
  have hvadd_eq : (∫ z in z₀ +ᵥ E, g z) = ∫ w in E, g (z₀ + w) := by
    rw [← MeasureTheory.integral_indicator hvadd_meas,
      ← MeasureTheory.integral_indicator (measurableSet_ellipsoid M⁻¹)]
    conv_lhs => rw [← MeasureTheory.integral_add_left_eq_self (μ := volume) _ z₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    classical
    by_cases hw : w ∈ E
    · have hzw : z₀ + w ∈ z₀ +ᵥ E := ⟨w, hw, rfl⟩
      rw [Set.indicator_of_mem hzw, Set.indicator_of_mem hw]
    · have hzw : z₀ + w ∉ z₀ +ᵥ E := fun ⟨u, hu, huw⟩ ↦
        hw (by rwa [← add_left_cancel (show z₀ + u = z₀ + w from huw)])
      rw [Set.indicator_of_notMem hzw, Set.indicator_of_notMem hw]
  have hneg_eq : (∫ w in E, g (z₀ - w)) = ∫ w in E, g (z₀ + w) := by
    rw [← MeasureTheory.integral_indicator (measurableSet_ellipsoid M⁻¹),
      ← MeasureTheory.integral_indicator (measurableSet_ellipsoid M⁻¹)]
    conv_lhs => rw [← MeasureTheory.integral_neg_eq_self _ (volume : Measure (PhaseSpace n))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    classical
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem ((hsymm w).mpr hw), Set.indicator_of_mem hw, sub_neg_eq_add]
    · rw [Set.indicator_of_notMem (mt (hsymm w).mp hw), Set.indicator_of_notMem hw]
  have hle2 : (∫ w in E, 2 * g w) ≤ ∫ w in E, (g (z₀ + w) + g (z₀ - w)) :=
    setIntegral_mono_on (hint_g.const_mul 2) (hint_pos.add hint_neg) (measurableSet_ellipsoid M⁻¹)
      fun w _ ↦ by
        simp only [g, example4Potential_eval_apply, Pi.add_apply, Pi.sub_apply]
        linarith [sq_nonneg (z₀ (Sum.inl 0)), sq_nonneg (z₀ (Sum.inr 0))]
  rw [integral_const_mul, integral_add hint_pos hint_neg, hneg_eq, ← two_mul, ← hvadd_eq] at hle2
  linarith

/-- Explicit Example 4 integral over `El(M⁻¹)`. -/
theorem integral_example4_ellipsoid_inv {n : ℕ} [NeZero n]
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    (∫ z in ellipsoid M⁻¹, z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2) =
      Real.sqrt M.det * (sphereSurfaceArea n / (2 * n * (2 * n + 2))) *
        (M (Sum.inl 0) (Sum.inl 0) + M (Sum.inr 0) (Sum.inr 0)) := by
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hcoord : ∀ i : Fin n ⊕ Fin n,
      (∫ z in ellipsoid M⁻¹, z i ^ 2) =
        (volume.real (ellipsoid M⁻¹) / (2 * n + 2 : ℝ)) * M i i := fun i ↦ by
    have hcov := congrFun (congrFun (covarianceMatrix_ellipsoidIndicator hM.inv) i) i
    simp only [Matrix.smul_apply, smul_eq_mul, covarianceMatrix_apply,
      centerOfMass_ellipsoidIndicator, add_zero, Matrix.nonsing_inv_nonsing_inv _ huM] at hcov
    have hind : Set.indicator (ellipsoid M⁻¹) (fun z : PhaseSpace n ↦ z i ^ 2) =
        fun z ↦ z i * z i * ellipsoidIndicator M⁻¹ z := by
      classical
      ext z; by_cases hz : z ∈ ellipsoid M⁻¹
      · rw [Set.indicator_of_mem hz, ellipsoidIndicator_apply_of_mem hz, mul_one, sq]
      · rw [Set.indicator_of_notMem hz, ellipsoidIndicator_apply_of_notMem hz, mul_zero]
    rw [← MeasureTheory.integral_indicator (measurableSet_ellipsoid M⁻¹), hind, hcov]
  have hint_sq : ∀ i : Fin n ⊕ Fin n,
      IntegrableOn (fun z : PhaseSpace n ↦ z i ^ 2) (ellipsoid M⁻¹) volume := fun i ↦
    ((continuous_apply i).pow 2).continuousOn.integrableOn_compact (isCompact_ellipsoid hM.inv)
  have hvol : volume.real (ellipsoid M⁻¹) = Real.sqrt M.det * (sphereSurfaceArea n / (2 * n)) := by
    rw [volume_real_ellipsoid hM.inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.sqrt_inv,
      inv_inv, sphereSurfaceArea_def]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
  rw [integral_add (hint_sq (Sum.inl 0)) (hint_sq (Sum.inr 0)), hcoord (Sum.inl 0),
    hcoord (Sum.inr 0), hvol]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

/-- Diagonal coordinate bounds `M_{1,1}, M_{n+1,n+1} ≤ r²` when `El(M⁻¹) ⊆ Z(r)`. -/
theorem diag_le_sq_of_ellipsoid_inv_subset_closedCylinder {n : ℕ} [NeZero n]
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef)
    {r : ℝ} (hr : 0 ≤ r) (hsub : ellipsoid M⁻¹ ⊆ phaseSpaceClosedCylinder n r) :
    M (Sum.inl 0) (Sum.inl 0) ≤ r ^ 2 ∧ M (Sum.inr 0) (Sum.inr 0) ≤ r ^ 2 := by
  let S := CFC.sqrt M
  have hS_symm : S.IsSymm := isSymm_cfcSqrt hM
  have hdiag : ∀ i : Fin n ⊕ Fin n, (i = Sum.inl 0 ∨ i = Sum.inr 0) → M i i ≤ r ^ 2 := by
    intro i hi
    let e : PhaseSpace n := Pi.single i 1
    have he_ne : e ≠ 0 := fun h ↦ by simpa [e] using congrFun h i
    have hMii_pos : 0 < M i i := by
      simpa [e, mulVec_single, single_dotProduct, col_apply] using hM.re_dotProduct_pos he_ne
    let v : PhaseSpace n := (Real.sqrt (M i i))⁻¹ • (S *ᵥ e)
    let z : PhaseSpace n := S *ᵥ v
    have hz_mem : z ∈ ellipsoid M⁻¹ := by
      rw [mem_ellipsoid_iff]
      have hquad : dotProduct z (M⁻¹ *ᵥ z) = dotProduct v v := by
        dsimp [z]
        rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hS_symm.eq,
          cfcSqrt_mul_M_inv_mul_cfcSqrt hM, one_mulVec]
      have hv_norm : dotProduct v v = 1 := by
        dsimp [v]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hMii_pos.le, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec,
          hS_symm.eq, cfcSqrt_mul_cfcSqrt hM]
        have heMe : dotProduct e (M *ᵥ e) = M i i := by
          simp [e, mulVec_single, single_dotProduct, col_apply]
        rw [heMe, inv_mul_cancel₀ hMii_pos.ne']
      rw [hquad, hv_norm]
    have hcyl := (mem_phaseSpaceClosedCylinder_iff_sq hr).mp (hsub hz_mem)
    have hz_eq : z = (Real.sqrt (M i i))⁻¹ • (M *ᵥ e) := by
      dsimp [z, v]; rw [mulVec_smul, mulVec_mulVec, cfcSqrt_mul_cfcSqrt hM]
    have hzi_sq : z i ^ 2 = M i i := by
      rw [hz_eq, Pi.smul_apply, smul_eq_mul]
      have hMe : (M *ᵥ e) i = M i i := by simp [e, mulVec_single, col_apply]
      rw [hMe, mul_pow, inv_pow, Real.sq_sqrt hMii_pos.le, sq, ← mul_assoc,
        inv_mul_cancel₀ hMii_pos.ne', one_mul]
    rcases hi with rfl | rfl
    · exact hzi_sq ▸ le_add_of_le_of_nonneg hcyl (sq_nonneg _) |>.trans' le_rfl |>
        fun _ ↦ by linarith [sq_nonneg (z (Sum.inr 0))]
    · linarith [sq_nonneg (z (Sum.inl 0))]
  exact ⟨hdiag (Sum.inl 0) (Or.inl rfl), hdiag (Sum.inr 0) (Or.inr rfl)⟩

/-! ### 3. Affine Gromov Non-Squeezing and Section 2.6 Errata -/

/-- Closed-ball/closed-cylinder affine Gromov non-squeezing theorem. -/
theorem affine_gromov_nonSqueezing_closed {n : ℕ} [NeZero n] {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ¬ ∃ (S : Matrix.symplecticGroup (Fin n) ℝ) (z₀ : PhaseSpace n),
      (fun z ↦ S.1 *ᵥ z + z₀) '' phaseSpaceClosedBall n R ⊆ phaseSpaceClosedCylinder n r := by
  rintro ⟨S, z₀, hsub⟩
  have hR : 0 < R := hr.trans hrR
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := R ^ 2 • (S.1 * S.1ᵀ)
  have hSS_pd : (S.1 * S.1ᵀ).PosDef := by
    simpa only [Matrix.mul_one] using Matrix.PosDef.one.mul_mul_transpose_of_mem_symplecticGroup S.2
  have hM : M.PosDef := hSS_pd.smul (sq_pos_of_pos hR)
  have hM_det : M.det = R ^ (4 * n) := by
    dsimp [M]
    rw [det_smul, card_phaseSpace_eq, det_mul, det_transpose, SymplecticGroup.det_eq_one S.2,
      mul_one, mul_one, ← pow_mul, show 2 * (2 * n) = 4 * n by ring]
  have huS : IsUnit S.1.det := SymplecticGroup.symplectic_det S.2
  have hMinv : M⁻¹ = (R ^ 2)⁻¹ • (S.1ᵀ⁻¹ * S.1⁻¹) := by
    refine inv_eq_right_inv ?_
    have huST : IsUnit S.1ᵀ.det := by rw [det_transpose]; exact huS
    calc M * ((R ^ 2)⁻¹ • (S.1ᵀ⁻¹ * S.1⁻¹))
        = (R ^ 2 * (R ^ 2)⁻¹) • ((S.1 * S.1ᵀ) * (S.1ᵀ⁻¹ * S.1⁻¹)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (R ^ 2)⁻¹]
      _ = 1 := by
          rw [mul_inv_cancel₀ (sq_pos_of_pos hR).ne', one_smul, Matrix.mul_assoc,
            ← Matrix.mul_assoc S.1ᵀ, Matrix.mul_nonsing_inv _ huST, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ huS]
  have himg_lin :
      (fun z : PhaseSpace n ↦ S.1 *ᵥ z) '' phaseSpaceClosedBall n R = ellipsoid M⁻¹ := by
    let P₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (R ^ 2)⁻¹ • 1
    have hP₀ : P₀.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_pos hR))
    have huST : IsUnit S.1ᵀ.det := by rw [det_transpose]; exact huS
    rw [phaseSpaceClosedBall_eq_ellipsoid hR, image_mulVec_ellipsoid_eq_iff hM.inv hP₀ huS, hMinv,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc S.1ᵀ * (S.1ᵀ⁻¹ * S.1⁻¹) * S.1
        = (S.1ᵀ * S.1ᵀ⁻¹) * (S.1⁻¹ * S.1) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ huST, Matrix.nonsing_inv_mul _ huS, Matrix.mul_one]
  have himg_aff :
      (fun z ↦ S.1 *ᵥ z + z₀) '' phaseSpaceClosedBall n R = z₀ +ᵥ ellipsoid M⁻¹ := by
    have hcomp : (fun z : PhaseSpace n ↦ S.1 *ᵥ z + z₀) =
        (fun w : PhaseSpace n ↦ z₀ +ᵥ w) ∘ (fun z ↦ S.1 *ᵥ z) := by
      ext z; simp [add_comm]
    rw [hcomp, Set.image_comp, himg_lin]; rfl
  rw [himg_aff] at hsub
  have hsub0 := (ellipsoid_subset_closedCylinder_of_vadd hM hsub).1
  obtain ⟨hM11, hMnn⟩ := diag_le_sq_of_ellipsoid_inv_subset_closedCylinder hM hr.le hsub0
  have hint_le : (∫ z in ellipsoid M⁻¹, (example4Potential n).eval z) ≤
      R ^ (2 * n) * r ^ 2 / (2 * n * (n + 1)) * sphereSurfaceArea n := by
    have heq : (∫ z in ellipsoid M⁻¹, (example4Potential n).eval z) =
        ∫ z in ellipsoid M⁻¹, z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 :=
      setIntegral_congr_fun (measurableSet_ellipsoid M⁻¹) fun z _ ↦
        example4Potential_eval_apply n z
    rw [heq, integral_example4_ellipsoid_inv hM, hM_det,
      show R ^ (4 * n) = (R ^ (2 * n)) ^ 2 by rw [← pow_mul]; ring_nf,
      Real.sqrt_sq (by positivity)]
    have hsum : M (Sum.inl 0) (Sum.inl 0) + M (Sum.inr 0) (Sum.inr 0) ≤ 2 * r ^ 2 := by linarith
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hcoeff_nonneg : 0 ≤ R ^ (2 * n) * (sphereSurfaceArea n / (2 * n * (2 * n + 2))) := by
      rw [sphereSurfaceArea_def]; positivity
    calc R ^ (2 * n) * (sphereSurfaceArea n / (2 * n * (2 * n + 2))) *
          (M (Sum.inl 0) (Sum.inl 0) + M (Sum.inr 0) (Sum.inr 0))
        ≤ R ^ (2 * n) * (sphereSurfaceArea n / (2 * n * (2 * n + 2))) * (2 * r ^ 2) :=
            mul_le_mul_of_nonneg_left hsum hcoeff_nonneg
      _ = R ^ (2 * n) * r ^ 2 / (2 * n * (n + 1)) * sphereSurfaceArea n := by field_simp
  let f₀ := Set.indicator (phaseSpaceOpenBall n R) (1 : PhaseSpace n → ℝ)
  let g := linearTransformDist S.1 0 f₀
  have hE_le : linearGromovEnergy (example4Potential n).eval f₀ ≤
      distributionEnergy (example4Potential n).eval g := by
    have hdist_nn : ∀ (A : Matrix.symplecticGroup (Fin n) ℝ) (b : PhaseSpace n),
        0 ≤ distributionEnergy (example4Potential n).eval
          (linearTransformDist (A : Matrix _ _ ℝ) b f₀) := fun A b ↦ by
      rw [distributionEnergy_def]
      exact integral_nonneg fun z ↦ mul_nonneg
        (by rw [example4Potential_eval_apply]; positivity)
        (by rw [linearTransformDist_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hbdd_sp : BddBelow (Set.range fun A : Matrix.symplecticGroup (Fin n) ℝ ↦
        ⨅ b : PhaseSpace n, distributionEnergy (example4Potential n).eval
          (linearTransformDist (A : Matrix _ _ ℝ) b f₀)) :=
      ⟨0, by rintro _ ⟨A, rfl⟩; exact le_ciInf fun b ↦ hdist_nn A b⟩
    have hbdd_b : BddBelow (Set.range fun b : PhaseSpace n ↦
        distributionEnergy (example4Potential n).eval
          (linearTransformDist (S : Matrix _ _ ℝ) b f₀)) :=
      ⟨0, by rintro _ ⟨b, rfl⟩; exact hdist_nn S b⟩
    calc linearGromovEnergy (example4Potential n).eval f₀
        ≤ ⨅ b : PhaseSpace n, distributionEnergy (example4Potential n).eval
            (linearTransformDist (S : Matrix _ _ ℝ) b f₀) := by
          rw [linearGromovEnergy_def]; exact ciInf_le hbdd_sp S
      _ ≤ distributionEnergy (example4Potential n).eval g := ciInf_le hbdd_b 0
  have hpt : ∀ z : PhaseSpace n, (example4Potential n).eval z * g z ≤
      Set.indicator (ellipsoid M⁻¹) (example4Potential n).eval z := fun z ↦ by
    have hsub_ind : g z ≤ Set.indicator (ellipsoid M⁻¹) (1 : PhaseSpace n → ℝ) z := by
      have hg_eq : g z = f₀ (S.1⁻¹ *ᵥ z) := by
        dsimp only [g]; rw [linearTransformDist_apply, add_zero]
      rw [hg_eq]
      classical
      simp only [f₀, Set.indicator_apply]
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2
        rw [← himg_lin]
        exact ⟨S.1⁻¹ *ᵥ z, phaseSpaceOpenBall_subset_phaseSpaceClosedBall n R h1,
          by dsimp only; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ huS, one_mulVec]⟩
      · exact zero_le_one
      · rfl
    have hev_nn : 0 ≤ (example4Potential n).eval z := by
      rw [example4Potential_eval_apply]; positivity
    classical
    by_cases hz : z ∈ ellipsoid M⁻¹
    · rw [Set.indicator_of_mem hz]
      simpa only [Set.indicator_of_mem hz, Pi.one_apply, mul_one] using
        mul_le_mul_of_nonneg_left hsub_ind hev_nn
    · rw [Set.indicator_of_notMem hz]
      simpa only [Set.indicator_of_notMem hz, mul_zero] using
        mul_le_mul_of_nonneg_left hsub_ind hev_nn
  have hev_cont : Continuous (example4Potential n).eval := by
    rw [example4Potential_eval_def]
    fun_prop
  have hdom : Integrable (Set.indicator (ellipsoid M⁻¹) (example4Potential n).eval) :=
    (hev_cont.continuousOn.integrableOn_compact (isCompact_ellipsoid hM.inv)).integrable_indicator
      (measurableSet_ellipsoid M⁻¹)
  have hint_g : Integrable (fun z ↦ (example4Potential n).eval z * g z) := by
    refine hdom.mono ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hm2 : Measurable g := by
        change Measurable (linearTransformDist S.1 0 f₀)
        rw [linearTransformDist_def]
        exact (measurable_const.indicator (isOpen_phaseSpaceOpenBall n R).measurableSet).comp
          ((LinearMap.continuous_of_finiteDimensional (Matrix.toLin' S.1⁻¹)).measurable.add_const
            0)
      exact (hev_cont.measurable.mul hm2).aestronglyMeasurable
    · have hnn : 0 ≤ (example4Potential n).eval z * g z := mul_nonneg
        (by rw [example4Potential_eval_apply]; positivity)
        (by dsimp only [g]; rw [linearTransformDist_apply]
            exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have hnn2 : 0 ≤ Set.indicator (ellipsoid M⁻¹) (example4Potential n).eval z :=
        Set.indicator_nonneg (fun _ _ ↦ by rw [example4Potential_eval_apply]; positivity) _
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hnn2]
      exact hpt z
  have hdist_le : distributionEnergy (example4Potential n).eval g ≤
      ∫ z in ellipsoid M⁻¹, (example4Potential n).eval z := by
    rw [distributionEnergy_def, ← MeasureTheory.integral_indicator (measurableSet_ellipsoid M⁻¹)]
    exact integral_mono hint_g hdom hpt
  have hE_val : linearGromovEnergy (example4Potential n).eval f₀ =
      R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n :=
    (linearGromovEnergy_example4Potential_eq (n := n) hR).1
  have hchain : R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n ≤
      R ^ (2 * n) * r ^ 2 / (2 * n * (n + 1)) * sphereSurfaceArea n :=
    hE_val.symm.trans_le (hE_le.trans (hdist_le.trans hint_le))
  have hpos_fac : 0 < R ^ (2 * n) / (2 * n * (n + 1)) * sphereSurfaceArea n := by
    have _ := sphereSurfaceArea_pos n
    have _ : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    positivity
  have hR2_le : R ^ 2 ≤ r ^ 2 := by
    have heq1 : R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n =
        R ^ 2 * (R ^ (2 * n) / (2 * n * (n + 1)) * sphereSurfaceArea n) := by rw [pow_add]; ring
    have heq2 : R ^ (2 * n) * r ^ 2 / (2 * n * (n + 1)) * sphereSurfaceArea n =
        r ^ 2 * (R ^ (2 * n) / (2 * n * (n + 1)) * sphereSurfaceArea n) := by ring
    rw [heq1, heq2] at hchain
    exact le_of_mul_le_mul_right hchain hpos_fac
  exact not_lt.mpr hR2_le ((sq_lt_sq₀ hr.le hR.le).mpr hrR)

/-- Affine Gromov's Non-Squeezing Theorem: for `0 < r < R`, no affine symplectic transformation maps
the open ball `B(R)` into the open cylinder `Z(r)`. -/
theorem affine_gromov_nonSqueezing {n : ℕ} [NeZero n] {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ¬ ∃ (S : Matrix.symplecticGroup (Fin n) ℝ) (z₀ : PhaseSpace n),
      (fun z ↦ S.1 *ᵥ z + z₀) '' phaseSpaceOpenBall n R ⊆ phaseSpaceOpenCylinder n r := by
  rintro ⟨S, z₀, hsub⟩
  have hR : 0 < R := hr.trans hrR
  let ϕ : PhaseSpace n ≃ₜ PhaseSpace n :=
    { toFun := fun z ↦ S.1 *ᵥ z + z₀
      invFun := fun z ↦ S.1⁻¹ *ᵥ (z - z₀)
      left_inv := fun z ↦ (affineSymplectomorphism_inv_and_linearTransformDist S.2 z₀ 0 z).2.1
      right_inv := fun z ↦ (affineSymplectomorphism_inv_and_linearTransformDist S.2 z₀ 0 z).1
      continuous_toFun := ((LinearMap.continuous_of_finiteDimensional (Matrix.toLin' S.1)).comp
        continuous_id |>.add continuous_const).congr fun _ ↦ rfl
      continuous_invFun := ((LinearMap.continuous_of_finiteDimensional (Matrix.toLin' S.1⁻¹)).comp
        (continuous_id.sub continuous_const)).congr fun _ ↦ rfl }
  have hcl : (fun z ↦ S.1 *ᵥ z + z₀) '' phaseSpaceClosedBall n R ⊆
      phaseSpaceClosedCylinder n r := by
    change ϕ '' phaseSpaceClosedBall n R ⊆ phaseSpaceClosedCylinder n r
    rw [← closure_phaseSpaceOpenBall hR, ϕ.image_closure]
    exact (isClosed_phaseSpaceClosedCylinder n r).closure_subset_iff.mpr
      (hsub.trans (phaseSpaceOpenCylinder_subset_phaseSpaceClosedCylinder n r))
  exact affine_gromov_nonSqueezing_closed hr hrR ⟨S, z₀, hcl⟩

/-- Affine Gromov's Non-Squeezing Theorem phrased via `IsAffineSymplectomorphism`. -/
theorem affine_gromov_nonSqueezing_isAffineSymplectomorphism {n : ℕ} [NeZero n] {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ¬ ∃ f : PhaseSpace n → PhaseSpace n,
      IsAffineSymplectomorphism f ∧ f '' phaseSpaceOpenBall n R ⊆ phaseSpaceOpenCylinder n r := by
  rintro ⟨f, hf_aff, hsub⟩
  rw [isAffineSymplectomorphism_iff] at hf_aff
  obtain ⟨S, hS, z₀, hf⟩ := hf_aff
  refine affine_gromov_nonSqueezing hr hrR ⟨⟨S, hS⟩, z₀, ?_⟩
  simpa only [funext hf] using hsub

/-- Erratum disproof for the Example 4 energy expression: omitting parentheses around `(2n + 2)` and
`(n + 1)` in `2n + 2(2n)` and `n + 1(2n)` changes both coefficients for every `n ≥ 1` and
`R > 0`. -/
theorem example4_erratum_unparenthesized_coeff_ne {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    R ^ (2 * n + 2) / (2 * n * (2 * n + 2)) * sphereSurfaceArea n ≠
        R ^ (2 * n + 2) / (2 * n + 2 * (2 * n)) * sphereSurfaceArea n ∧
      R ^ (2 * n + 2) / (2 * n * (n + 1)) * sphereSurfaceArea n ≠
        R ^ (2 * n + 2) / (n + 1 * (2 * n)) * sphereSurfaceArea n := by
  have hS : 0 < sphereSurfaceArea n := sphereSurfaceArea_pos n
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hpow : (0 : ℝ) < R ^ (2 * n + 2) := by positivity
  constructor
  · intro heq
    have hinv := mul_right_cancel₀ hS.ne' heq |> mul_left_cancel₀ hpow.ne' |> inv_inj.mp
    nlinarith
  · intro heq
    have hinv := mul_right_cancel₀ hS.ne' heq |> mul_left_cancel₀ hpow.ne' |> inv_inj.mp
    nlinarith

/-- Erratum disproof for the Example 4 image ellipsoid: for `R ≠ 1` and `det M = R^{4n}`, `El(M)`
does not have the volume of `B(R)`, whereas `El(M⁻¹)` does. -/
theorem example4_erratum_volume_ellipsoid_ne {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R)
    (hR_ne : R ≠ 1) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef)
    (hdet : M.det = R ^ (4 * n)) :
    volume (ellipsoid M) ≠ volume (phaseSpaceOpenBall n R) ∧
      volume (ellipsoid M⁻¹) = volume (phaseSpaceOpenBall n R) := by
  have hsqrt : Real.sqrt M.det = R ^ (2 * n) := by
    rw [hdet, show R ^ (4 * n) = (R ^ (2 * n)) ^ 2 by rw [← pow_mul]; ring_nf,
      Real.sqrt_sq (by positivity)]
  have hvol_B : volume (phaseSpaceOpenBall n R) =
      ENNReal.ofReal (R ^ (2 * n) * (Real.pi ^ n / (n : ℕ)!)) := by
    rw [volume_phaseSpaceOpenBall, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity)]
  have hvol_Minv : volume (ellipsoid M⁻¹) = volume (phaseSpaceOpenBall n R) := by
    rw [volume_ellipsoid hM.inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.sqrt_inv,
      inv_inv, hsqrt, hvol_B]
  refine ⟨fun heq ↦ ?_, hvol_Minv⟩
  rw [volume_ellipsoid hM, hsqrt, hvol_B,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at heq
  have hpi : (0 : ℝ) < Real.pi ^ n / (n : ℕ)! := by positivity
  have heq' := mul_right_cancel₀ hpi.ne' heq
  have hpow2 : (R ^ (2 * n)) ^ 2 = 1 := by
    calc (R ^ (2 * n)) ^ 2 = R ^ (2 * n) * R ^ (2 * n) := sq _
      _ = R ^ (2 * n) * (R ^ (2 * n))⁻¹ := congrArg (R ^ (2 * n) * ·) heq'.symm
      _ = 1 := mul_inv_cancel₀ (pow_pos hR _).ne'
  have hR2n : R ^ (2 * n) = 1 :=
    (pow_eq_one_iff_of_nonneg (pow_pos hR _).le (by norm_num)).mp hpow2
  exact hR_ne ((pow_eq_one_iff_of_nonneg hR.le (Nat.mul_pos two_pos (NeZero.pos n)).ne').mp hR2n)

end Papers.arxiv_2503_07965
