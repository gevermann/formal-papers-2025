module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grebík, Christian Ikenmeyer,
   and Oleg Pikhurko, "Fractional divisibility of spheres with partially generic sets of
   rotations", arXiv:2501.13522v2, https://arxiv.org/abs/2501.13522v2 (also published in
   Fundamenta Mathematicae, 2026, https://doi.org/10.4064/fm250401-28-4). Original paper
   copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13522.Harmonics

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Harmonic-Space Characterization of Fractional Divisibility and Shift Gram Matrix

This module formalizes Section 3 (Lemma 3.1, Remark 3.2) and the matrix-determinant
reduction (equation (3.2), $L_{ij}$) of Grebík, Ikenmeyer, and Pikhurko (`arXiv:2501.13522v2`),
together with Borel measurability and section monotonicity for fractional divisibility of
$\mathbb{S}^{d-1}$.

## Main declarations

- `Papers.arxiv_2501_13522.harmonicShiftOp`,
  `Papers.arxiv_2501_13522.harmonicShiftOpAdjoint`: the averaging shift operator
  $\mathbf{L}_n(g) = \sum_{s=1}^r \gamma_s \cdot g$ and its $L^2(\mu)$-adjoint
  $\mathbf{L}_n^*(g) = \sum_{s=1}^r \gamma_s^{-1} \cdot g$ on $\mathcal{H}_n$.
- `Papers.arxiv_2501_13522.gvHarmonic`: the zonal image
  $G_{n,\gamma}^{\mathbf{v}} = \mathbf{L}_n^*(P_n^{\mathbf{v}})
  = \sum_s P_n^{\gamma_s^{-1} \cdot \mathbf{v}}$.
- `Papers.arxiv_2501_13522.isFractionallyDivisible_iff_exists_not_bijective_harmonicShiftOp`:
  Lemma 3.1, characterizing fractional $\gamma$-divisibility by non-invertibility
  of $\mathbf{L}_n$ on $\mathcal{H}_n$ for some $n \ge 1$.
- `Papers.arxiv_2501_13522.isFractionallyDivisible_iff_exists_harmonic_poly_unit`: Remark 3.2,
  equivalence with an everywhere-valid polynomial witness $0 < f < 1$.
- `Papers.arxiv_2501_13522.shiftGramMatrix`,
  `Papers.arxiv_2501_13522.det_shiftGramMatrix_eq_zero_iff`: the $N_n \times N_n$ shift Gram
  matrix $L_{ij} = \sigma_d^{-1} \langle G_{n,\gamma}^{\mathbf{v}_i}, P_n^{\mathbf{v}_j} \rangle
  = N_n^{-1} \sum_s P_n(\langle \mathbf{v}_i, \gamma_s \cdot \mathbf{v}_j \rangle)$ and its
  determinant characterization of non-bijectivity of $\mathbf{L}_n$.
- `Papers.arxiv_2501_13522.measurableSet_isFractionallyDivisible`,
  `Papers.arxiv_2501_13522.isMeagre_divisibilitySection_mono`,
  `Papers.arxiv_2501_13522.measure_divisibilitySection_zero_mono`: $F_\sigma$/Borel measurability
  of $\mathcal{D}_{d,r}$ and Kuratowski–Ulam / Fubini–Tonelli section monotonicity.

## Source correspondence

- Section 1 (section monotonicity): `isMeagre_divisibilitySection_mono`,
  `measure_divisibilitySection_zero_mono`.
- Section 3 (equations (3.1)–(3.2) and Lemma 3.1): `harmonicShiftOp`, `harmonicShiftOpAdjoint`,
  `gvHarmonic`, `isFractionallyDivisible_iff_exists_not_bijective_harmonicShiftOp`.
- Section 3 (Remark 3.2): `isFractionallyDivisible_iff_exists_harmonic_poly_unit`.
- Section 3 (Proof of Theorem 1.2): `shiftGramMatrix`, `shiftGramMatrix_apply`,
  `det_shiftGramMatrix_eq_zero_iff`, `isClosed_not_bijective_harmonicShiftOp`,
  `measurableSet_isFractionallyDivisible`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal Topology Matrix
open MeasureTheory Metric Set

namespace Papers.arxiv_2501_13522

open Matrix.SpecialOrthogonalGroup

/-! ### 1. Harmonic Shift Operator $\mathbf{L}_n$, Adjoint $\mathbf{L}_n^*$, and $G^{\mathbf{v}}$ -/

section ShiftOperators

/-- Linear shift operator $\mathbf{L}_n(g) = \sum_{s=1}^r \gamma_s \cdot g$ on the
degree-$n$ spherical harmonic subspace `sphericalHarmonicLp d n`. -/
def harmonicShiftOp (d r : ℕ) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    sphericalHarmonicLp d n →ₗ[ℝ] sphericalHarmonicLp d n where
  toFun g := ⟨∑ s : Fin r, rotActLp (γ s) (g : MeasureTheory.Lp ℝ 2 (sphereMeasure d)),
    Submodule.sum_mem _ fun s _ ↦ rotActLp_mem_sphericalHarmonicLp (γ s) g.2⟩
  map_add' g₁ g₂ := Subtype.ext <| by
    simp only [Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' c g := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, map_smul, Finset.smul_sum]

/-- Underlying $L^2(\mathbb{S}^{d-1}, \mu)$ vector of `harmonicShiftOp d r γ n g`. -/
@[simp, grind =]
theorem coe_harmonicShiftOp (d r : ℕ) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (n : ℕ) (g : sphericalHarmonicLp d n) :
    (harmonicShiftOp d r γ n g : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) =
      ∑ s : Fin r, rotActLp (γ s) (g : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) := rfl

/-- Adjoint shift operator $\mathbf{L}_n^*(g) = \sum_{s=1}^r \gamma_s^{-1} \cdot g$ on
`sphericalHarmonicLp d n`. -/
def harmonicShiftOpAdjoint (d r : ℕ) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (n : ℕ) : sphericalHarmonicLp d n →ₗ[ℝ] sphericalHarmonicLp d n :=
  harmonicShiftOp d r (fun s ↦ (γ s)⁻¹) n

/-- Definitional characterization of `harmonicShiftOpAdjoint`. -/
theorem harmonicShiftOpAdjoint_def (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    harmonicShiftOpAdjoint d r γ n = harmonicShiftOp d r (fun s ↦ (γ s)⁻¹) n := rfl

/-- Underlying $L^2(\mathbb{S}^{d-1}, \mu)$ vector of `harmonicShiftOpAdjoint d r γ n g`. -/
@[simp, grind =]
theorem coe_harmonicShiftOpAdjoint (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (g : sphericalHarmonicLp d n) :
    (harmonicShiftOpAdjoint d r γ n g : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) =
      ∑ s : Fin r, rotActLp (γ s)⁻¹ (g : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) := rfl

/-- Adjoint inner-product identity $\langle \mathbf{L}_n g_1, g_2 \rangle =
\langle g_1, \mathbf{L}_n^* g_2 \rangle$ on `sphericalHarmonicLp d n`. -/
theorem inner_harmonicShiftOp_left (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (g₁ g₂ : sphericalHarmonicLp d n) :
    ⟪harmonicShiftOp d r γ n g₁, g₂⟫_ℝ = ⟪g₁, harmonicShiftOpAdjoint d r γ n g₂⟫_ℝ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_harmonicShiftOp,
    coe_harmonicShiftOpAdjoint, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun s _ ↦ adjoint_rotActLp (γ s) g₁ g₂

/-- Symmetric adjoint inner-product identity $\langle \mathbf{L}_n^* g_1, g_2 \rangle =
\langle g_1, \mathbf{L}_n g_2 \rangle$ on `sphericalHarmonicLp d n`. -/
theorem inner_harmonicShiftOpAdjoint_left (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (g₁ g₂ : sphericalHarmonicLp d n) :
    ⟪harmonicShiftOpAdjoint d r γ n g₁, g₂⟫_ℝ = ⟪g₁, harmonicShiftOp d r γ n g₂⟫_ℝ := by
  rw [real_inner_comm, ← inner_harmonicShiftOp_left, real_inner_comm]

/-- In finite dimensions, `harmonicShiftOp d r γ n` is bijective if and only if
`harmonicShiftOpAdjoint d r γ n` is bijective. -/
theorem bijective_harmonicShiftOp_iff_adjoint (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    Function.Bijective (harmonicShiftOp d r γ n) ↔
      Function.Bijective (harmonicShiftOpAdjoint d r γ n) := by
  have hinj : ∀ (T S : sphericalHarmonicLp d n →ₗ[ℝ] sphericalHarmonicLp d n),
      (∀ x y, ⟪T x, y⟫_ℝ = ⟪x, S y⟫_ℝ) →
      Function.Bijective S → Function.Bijective T := by
    intro T S hadj hS
    have hTinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨y, hy⟩ := hS.2 x
      have hxx : ⟪x, x⟫_ℝ = 0 := by
        calc ⟪x, x⟫_ℝ = ⟪x, S y⟫_ℝ := by rw [hy]
          _ = ⟪T x, y⟫_ℝ := (hadj x y).symm
          _ = 0 := by rw [LinearMap.mem_ker.mp hx, inner_zero_left]
      exact inner_self_eq_zero.mp hxx
    exact ⟨hTinj, LinearMap.injective_iff_surjective.mp hTinj⟩
  exact ⟨hinj _ _ (inner_harmonicShiftOpAdjoint_left d r γ n),
    hinj _ _ (inner_harmonicShiftOp_left d r γ n)⟩

/-- Zonal shift image $G_{n,\gamma}^{\mathbf{v}} = \mathbf{L}_n^*(P_n^{\mathbf{v}}) =
\sum_{s=1}^r P_n^{\gamma_s^{-1} \cdot \mathbf{v}}$ as a continuous function on
$\mathbb{S}^{d-1}$. -/
def gvHarmonic (d r : ℕ) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
  ∑ s : Fin r, gegenbauerHarmonic n (actSphere (γ s)⁻¹ v)

/-- Definitional formula for `gvHarmonic`. -/
theorem gvHarmonic_def (d r : ℕ) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gvHarmonic d r γ n v = ∑ s : Fin r, gegenbauerHarmonic n (actSphere (γ s)⁻¹ v) := rfl

/-- Pointwise evaluation of `gvHarmonic`. -/
@[simp, grind =]
theorem gvHarmonic_apply (d r : ℕ) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (n : ℕ) (v x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gvHarmonic d r γ n v x =
      ∑ s : Fin r, gegenbauerHarmonic n (actSphere (γ s)⁻¹ v) x := by
  simp [gvHarmonic_def]

/-- For `2 ≤ d`, `gvHarmonic d r γ n v` belongs to `MvPolynomial.sphericalHarmonicSubmodule`. -/
theorem gvHarmonic_mem_sphericalHarmonicSubmodule {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gvHarmonic d r γ n v ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) n := by
  rw [gvHarmonic_def]
  exact Submodule.sum_mem _ fun s _ ↦
    gegenbauerHarmonic_mem_sphericalHarmonicSubmodule hd n (actSphere (γ s)⁻¹ v)

/-- For `2 ≤ d`, the $L^2(\mu)$ image of `gvHarmonic d r γ n v` belongs to
`sphericalHarmonicLp d n`. -/
theorem toLp_gvHarmonic_mem_sphericalHarmonicLp {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (gvHarmonic d r γ n v) ∈
      sphericalHarmonicLp d n :=
  mem_sphericalHarmonicLp_iff.mpr
    ⟨gvHarmonic d r γ n v, gvHarmonic_mem_sphericalHarmonicSubmodule hd r γ n v, rfl⟩

/-- Identification of `toLp (gvHarmonic d r γ n v)` with
`harmonicShiftOpAdjoint d r γ n (toLp (gegenbauerHarmonic n v))`. -/
theorem toLp_gvHarmonic_eq_harmonicShiftOpAdjoint {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (gvHarmonic d r γ n v) =
      (harmonicShiftOpAdjoint d r γ n
        ⟨ContinuousMap.toLp 2 (sphereMeasure d) ℝ (gegenbauerHarmonic n v),
          toLp_gegenbauerHarmonic_mem_sphericalHarmonicLp hd n v⟩ :
        MeasureTheory.Lp ℝ 2 (sphereMeasure d)) := by
  rw [gvHarmonic_def, map_sum, coe_harmonicShiftOpAdjoint]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [rotActLp_continuousMapToLp]
  congr 1
  ext x
  exact (congrFun (rotActFun_gegenbauerHarmonic (γ s)⁻¹ n v) x).symm

end ShiftOperators

/-! ### 2. Lemma 3.1 and Remark 3.2: Harmonic-Space and Smooth Polynomial Characterizations -/

section Lemma3_1AndRemark3_2

private lemma rotActLp_starProjection_sphericalHarmonicLp {d n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
    rotActLp g ((sphericalHarmonicLp d n).starProjection f) =
      (sphericalHarmonicLp d n).starProjection (rotActLp g f) := by
  have horth : ∀ y ∈ sphericalHarmonicLp d n,
      ⟪y, rotActLp g f - rotActLp g ((sphericalHarmonicLp d n).starProjection f)⟫_ℝ = 0 := by
    intro y hy
    have h1 := (Submodule.sub_starProjection_mem_orthogonal (K := sphericalHarmonicLp d n) f)
      (rotActLp g⁻¹ y) (rotActLp_mem_sphericalHarmonicLp g⁻¹ hy)
    rw [← map_sub, ← inner_rotActLp g⁻¹, ← rotActLp_mul_apply, inv_mul_cancel, rotActLp_one]
    exact h1
  exact (Submodule.eq_starProjection_of_mem_orthogonal
    (K := sphericalHarmonicLp d n)
    (rotActLp_mem_sphericalHarmonicLp g (Submodule.starProjection_apply_mem _ _))
    ((Submodule.mem_orthogonal _ _).mpr horth)).symm

private lemma starProjection_sphericalHarmonicLp_one {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (sphericalHarmonicLp d n).starProjection
      (ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1) = 0 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := sphericalHarmonicLp d n)
    (u := ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1) (zero_mem _) ?_
  rw [sub_zero, Submodule.mem_orthogonal]
  intro y hy
  have hone : ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1 ∈ sphericalHarmonicLp d 0 := by
    rw [sphericalHarmonicLp_zero_eq_span_one (Nat.le_of_succ_le hd)]
    exact Submodule.subset_span (Set.mem_singleton _)
  have horth := orthogonalFamily_sphericalHarmonicLp d (by omega : (0 : ℕ) ≠ n) ⟨_, hone⟩ ⟨y, hy⟩
  change ⟪ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1, y⟫_ℝ = 0 at horth
  rwa [real_inner_comm]

private lemma isFractionallyDivisible_of_not_bijective_harmonicShiftOp {d r : ℕ}
    (hr : 2 ≤ r) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {n : ℕ} (hnb : ¬ Function.Bijective (harmonicShiftOp d r γ n)) :
    ∃ p : MvPolynomial (Fin d) ℝ,
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        0 < MvPolynomial.sphereEval p x ∧ MvPolynomial.sphereEval p x < 1) ∧
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∑ s : Fin r, rotActFun (γ s) (MvPolynomial.sphereEval p) x) = 1) ∧
      (∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        MvPolynomial.sphereEval p x ≠ 1 / (r : ℝ)) := by
  have hninj : ¬ Function.Injective (harmonicShiftOp d r γ n) := fun hinj ↦
    hnb ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hninj
  push Not at hninj
  obtain ⟨gLp, hg_ker, hg_ne⟩ := hninj
  have hg_sum0 : harmonicShiftOp d r γ n gLp = 0 := LinearMap.mem_ker.mp hg_ker
  let Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
    ((sphericalHarmonicLpEquiv d n).symm gLp : C(_, ℝ))
  have hY_mem : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) n :=
    ((sphericalHarmonicLpEquiv d n).symm gLp).2
  have hY_toLp : ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y =
      (gLp : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) := by
    rw [← coe_sphericalHarmonicLpEquiv, LinearEquiv.apply_symm_apply]
  have hY_ne : Y ≠ 0 := by
    intro h0
    apply hg_ne
    apply Subtype.ext
    rw [← hY_toLp, h0, map_zero, Submodule.coe_zero]
  have hY_norm_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY_ne
  let c : ℝ := 1 / (2 * (r : ℝ) * ‖Y‖)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  obtain ⟨q, -, hq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY_mem
  have hfx (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      MvPolynomial.sphereEval (MvPolynomial.C (1 / (r : ℝ)) + MvPolynomial.C c * q) y =
        1 / (r : ℝ) + c * Y y := by
    have hqy : MvPolynomial.sphereEval q y = Y y := congrArg (fun f ↦ f y) hq
    rw [MvPolynomial.sphereEval_apply, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_C, ← MvPolynomial.sphereEval_apply, hqy]
  refine ⟨MvPolynomial.C (1 / (r : ℝ)) + MvPolynomial.C c * q, ?_, ?_, ?_⟩
  · intro x
    have hYx : ‖Y x‖ ≤ ‖Y‖ := ContinuousMap.norm_coe_le_norm Y x
    rw [Real.norm_eq_abs] at hYx
    have hcYx : |c * Y x| ≤ 1 / (2 * (r : ℝ)) := by
      rw [abs_mul, abs_of_pos hc_pos]
      calc c * |Y x| ≤ c * ‖Y‖ := mul_le_mul_of_nonneg_left hYx hc_pos.le
        _ = 1 / (2 * (r : ℝ)) := by dsimp only [c]; field_simp [hr_pos.ne', hY_norm_pos.ne']
    rw [hfx x]
    have hb := abs_le.mp hcYx
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hhigh : 1 / (r : ℝ) + 1 / (2 * (r : ℝ)) < 1 := by
      have h34 : 1 / (r : ℝ) + 1 / (2 * (r : ℝ)) = 3 / (2 * (r : ℝ)) := by ring
      rw [h34, div_lt_one (by positivity)]
      linarith
    have hinv_gt : 1 / (2 * (r : ℝ)) < 1 / (r : ℝ) := by
      have : (0 : ℝ) < (r : ℝ) := hr_pos
      field_simp
      norm_num
    exact ⟨by linarith [hb.1, hinv_gt], by linarith [hb.2, hhigh]⟩
  · intro x
    have hsum_cont : (∑ s : Fin r,
        ⟨rotActFun (γ s) Y, continuous_rotActFun (γ s) Y.continuous⟩ :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) = 0 := by
      apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
      rw [map_sum, map_zero]
      have hl : (∑ s : Fin r, ContinuousMap.toLp 2 (sphereMeasure d) ℝ
          ⟨rotActFun (γ s) Y, continuous_rotActFun (γ s) Y.continuous⟩) =
          (harmonicShiftOp d r γ n gLp : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) := by
        rw [coe_harmonicShiftOp]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← hY_toLp, rotActLp_continuousMapToLp]
      rw [hl, hg_sum0, Submodule.coe_zero]
    have hsum_x : (∑ s : Fin r, rotActFun (γ s) Y x) = 0 := by
      have h0 := congrArg (fun f : C(_, ℝ) ↦ f x) hsum_cont
      simpa using h0
    simp_rw [rotActFun_apply, hfx, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hrne : (r : ℝ) ≠ 0 := hr_pos.ne'
    calc (r : ℝ) * (1 / (r : ℝ)) + c * ∑ s : Fin r, Y (actSphere (γ s)⁻¹ x)
        = 1 + c * ∑ s : Fin r, rotActFun (γ s) Y x := by rw [mul_one_div_cancel hrne]; rfl
      _ = 1 := by rw [hsum_x, mul_zero, add_zero]
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, Y x₀ ≠ 0 := by
      by_contra! h0
      exact hY_ne (ContinuousMap.ext h0)
    refine ⟨x₀, ?_⟩
    rw [hfx x₀]
    simp [hc_pos.ne', hx₀]

private lemma isFractionallyDivisible_of_sphereEval_witness {d r : ℕ}
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (p : MvPolynomial (Fin d) ℝ)
    (hsum_ev : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∑ s : Fin r, rotActFun (γ s) (MvPolynomial.sphereEval p) x) = 1)
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx₀ : MvPolynomial.sphereEval p x₀ ≠ 1 / (r : ℝ)) :
    IsFractionallyDivisible d r γ := by
  let fC : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) := MvPolynomial.sphereEval p
  refine (isFractionallyDivisible_iff_exists_ae_sum_eq_one_lp γ).mpr
    ⟨ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC, ?_, ?_⟩
  · have hl : (∑ i : Fin r, rotActLp (γ i) (ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC)) =
        ContinuousMap.toLp 2 (sphereMeasure d) ℝ
          (∑ i : Fin r, ⟨rotActFun (γ i) fC, continuous_rotActFun (γ i) fC.continuous⟩) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ rotActLp_continuousMapToLp (γ i) fC
    rw [hl]
    congr 1
    ext x
    simpa [fC] using hsum_ev x
  · have hcoe := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d) fC
    let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := {x | fC x ≠ 1 / (r : ℝ)}
    have hUo : IsOpen U := isOpen_ne.preimage fC.continuous
    have hUpos : 0 < sphereMeasure d U := hUo.measure_pos (sphereMeasure d) ⟨x₀, hx₀⟩
    have hcongr : sphereMeasure d U =
        sphereMeasure d
          {x | (ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x ≠ 1 / (r : ℝ)} := by
      refine measure_congr ?_
      filter_upwards [hcoe] with x hx
      change (fC x ≠ 1 / (r : ℝ)) ↔
        ((ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x ≠ 1 / (r : ℝ))
      rw [hx]
    rwa [← hcongr]

/-- Harmonic-space characterization: for `2 ≤ d` and `2 ≤ r`, an $r$-tuple
$\gamma \in \mathrm{SO}(d)^r$ fractionally divides $\mathbb{S}^{d-1}$ if and only if there exists
$n \ge 1$ such that the linear shift operator `harmonicShiftOp d r γ n` on $\mathcal{H}_n$ is
not invertible. -/
theorem isFractionallyDivisible_iff_exists_not_bijective_harmonicShiftOp {d r : ℕ}
    (hd : 2 ≤ d) (hr : 2 ≤ r) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsFractionallyDivisible d r γ ↔
      ∃ n : ℕ, 1 ≤ n ∧ ¬ Function.Bijective (harmonicShiftOp d r γ n) := by
  constructor
  · intro hdiv
    rw [isFractionallyDivisible_iff_exists_ae_sum_eq_one_lp] at hdiv
    obtain ⟨f, hsum, hpos⟩ := hdiv
    by_contra! hbij
    have hF_orth : ∀ n : ℕ, 1 ≤ n → f ∈ (sphericalHarmonicLp d n)ᗮ := fun n hn ↦ by
      let Fn : sphericalHarmonicLp d n :=
        ⟨(sphericalHarmonicLp d n).starProjection f, Submodule.starProjection_apply_mem _ _⟩
      have hLFn : harmonicShiftOp d r γ n Fn = 0 := by
        apply Subtype.ext
        rw [coe_harmonicShiftOp, Submodule.coe_zero]
        have hcomm : (∑ s : Fin r, rotActLp (γ s) ((sphericalHarmonicLp d n).starProjection f)) =
            (sphericalHarmonicLp d n).starProjection (∑ s : Fin r, rotActLp (γ s) f) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun s _ ↦
            rotActLp_starProjection_sphericalHarmonicLp (γ s) f
        rw [hcomm, hsum, starProjection_sphericalHarmonicLp_one hd hn]
      have hFn0 : Fn = 0 := (hbij n hn).1 (hLFn.trans (map_zero _).symm)
      have hproj0 : (sphericalHarmonicLp d n).starProjection f = 0 := congrArg Subtype.val hFn0
      have hs := Submodule.sub_starProjection_mem_orthogonal (K := sphericalHarmonicLp d n) f
      rwa [hproj0, sub_zero] at hs
    let g : MeasureTheory.Lp ℝ 2 (sphereMeasure d) := f - (sphericalHarmonicLp d 0).starProjection f
    have hg_orth : ∀ n : ℕ, g ∈ (sphericalHarmonicLp d n)ᗮ := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Submodule.sub_starProjection_mem_orthogonal f
      · have h0_orth : (sphericalHarmonicLp d 0).starProjection f ∈ (sphericalHarmonicLp d n)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          exact orthogonalFamily_sphericalHarmonicLp d hn.ne' ⟨y, hy⟩
            ⟨_, Submodule.starProjection_apply_mem _ _⟩
        exact Submodule.sub_mem _ (hF_orth n hn) h0_orth
    have hg_bot : g ∈ (⊥ : Submodule ℝ (MeasureTheory.Lp ℝ 2 (sphereMeasure d))) := by
      rw [← orthogonal_iSup_sphericalHarmonicLp_eq_bot (by omega : 1 ≤ d),
        ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      exact hg_orth
    have hf_mem0 : f ∈ sphericalHarmonicLp d 0 := by
      have hg0 : g = 0 := (Submodule.mem_bot ℝ).mp hg_bot
      rw [sub_eq_zero.mp hg0]
      exact Submodule.starProjection_apply_mem _ _
    rw [sphericalHarmonicLp_zero_eq_span_one (by omega : 1 ≤ d),
      Submodule.mem_span_singleton] at hf_mem0
    obtain ⟨c, hc⟩ := hf_mem0
    have hfc : (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
        fun _ ↦ c := by
      let v1 : MeasureTheory.Lp ℝ 2 (sphereMeasure d) :=
        ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1
      have h1 : (v1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
          fun _ ↦ (1 : ℝ) :=
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d) 1
      have hsm : ((c • v1 : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
          fun x ↦ c * (v1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x :=
        Lp.coeFn_smul c v1
      rw [← hc]
      refine hsm.trans ?_
      filter_upwards [h1] with x hx
      rw [hx, mul_one]
    have hsum_ae : ∀ᵐ x ∂sphereMeasure d, (∑ i : Fin r,
        (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x) = 1 := by
      have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d)
        (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
      have hcoe := Lp.coeFn_finsetSum Finset.univ (fun i ↦ rotActLp (γ i) f)
      rw [hsum] at hcoe
      filter_upwards [hcoe, h1] with x hx1 hx2
      simp only [Finset.sum_apply] at hx1
      rw [← hx1, hx2]; rfl
    have hrot_c : ∀ i : Fin r,
        (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
          =ᵐ[sphereMeasure d] fun _ ↦ c := fun i ↦
      (rotActLp_ae_eq (γ i) f).trans <|
        (measurePreserving_actSphere_sphereMeasure (γ i)⁻¹).quasiMeasurePreserving.ae_eq_comp
          hfc
    have hsum_c : ∀ᵐ x ∂sphereMeasure d, (∑ i : Fin r,
        (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x) =
        (r : ℝ) * c := by
      filter_upwards [ae_all_iff.mpr hrot_c] with x hx; simp [hx]
    have : NeZero (sphereMeasure d) := ⟨by
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
        Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
      rw [sphereMeasure_def]; exact Measure.toSphere_ne_zero _⟩
    have hae_eq : ∀ᵐ x ∂sphereMeasure d, (r : ℝ) * c = 1 := by
      filter_upwards [hsum_ae, hsum_c] with x hx1 hx2; linarith
    obtain ⟨_, hrc⟩ := hae_eq.exists
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hce : c = 1 / (r : ℝ) := by field_simp; linarith
    subst hce
    exact hpos.ne' (ae_iff.mp hfc)
  · rintro ⟨n, -, hnb⟩
    obtain ⟨p, _, hsum_ev, x₀, hx₀⟩ :=
      isFractionallyDivisible_of_not_bijective_harmonicShiftOp hr γ hnb
    exact isFractionallyDivisible_of_sphereEval_witness γ p hsum_ev hx₀

/-- Smooth polynomial characterization: for `2 ≤ d` and `2 ≤ r`, fractional $\gamma$-divisibility
is equivalent to the existence of a polynomial $p \in \mathbb{R}[\mathbf{x}]$ whose restriction
$f = p|_{\mathbb{S}^{d-1}}$ satisfies $0 < f < 1$ everywhere, $\sum_{s=1}^r \gamma_s \cdot f = 1$
everywhere on $\mathbb{S}^{d-1}$, and $f \ne 1/r$ at some point. -/
theorem isFractionallyDivisible_iff_exists_harmonic_poly_unit {d r : ℕ}
    (hd : 2 ≤ d) (hr : 2 ≤ r) (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsFractionallyDivisible d r γ ↔
      ∃ p : MvPolynomial (Fin d) ℝ,
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          0 < MvPolynomial.sphereEval p x ∧ MvPolynomial.sphereEval p x < 1) ∧
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∑ s : Fin r, rotActFun (γ s) (MvPolynomial.sphereEval p) x) = 1) ∧
        (∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.sphereEval p x ≠ 1 / (r : ℝ)) := by
  constructor
  · intro hdiv
    obtain ⟨n, -, hnb⟩ :=
      (isFractionallyDivisible_iff_exists_not_bijective_harmonicShiftOp hd hr γ).mp hdiv
    exact isFractionallyDivisible_of_not_bijective_harmonicShiftOp hr γ hnb
  · rintro ⟨p, _, hsum_ev, x₀, hx₀⟩
    exact isFractionallyDivisible_of_sphereEval_witness γ p hsum_ev hx₀

end Lemma3_1AndRemark3_2

/-! ### 3. Shift Gram Matrix $L_{ij}$, Borel Measurability, and Section Monotonicity -/

section ShiftGramMatrixAndMeasurability

/-- The $N_n \times N_n$ shift Gram matrix
$$L_{ij} = \frac{1}{\sigma_d} \langle G_{n,\gamma}^{\mathbf{v}_i}, P_n^{\mathbf{v}_j} \rangle
  = \frac{1}{N_n} \sum_{s=1}^r P_n(\langle \mathbf{v}_i, \gamma_s \cdot \mathbf{v}_j \rangle)$$
relative to the zonal basis `gegenbauerBasisVecs hd n`. -/
def shiftGramMatrix {d r : ℕ} (hd : 2 ≤ d)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    Matrix (Fin (sphericalHarmonicDim d n)) (Fin (sphericalHarmonicDim d n)) ℝ :=
  Matrix.of fun i j ↦
    (sphericalHarmonicDim d n : ℝ)⁻¹ *
      ∑ s : Fin r, (gegenbauerNormPoly d n).eval
        ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
          (actSphere (γ s) (gegenbauerBasisVecs hd n j) : EuclideanSpace ℝ (Fin d))⟫_ℝ

/-- Entrywise evaluation of `shiftGramMatrix`. -/
@[simp, grind =]
theorem shiftGramMatrix_apply {d r : ℕ} (hd : 2 ≤ d)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (i j : Fin (sphericalHarmonicDim d n)) :
    shiftGramMatrix hd γ n i j =
      (sphericalHarmonicDim d n : ℝ)⁻¹ *
        ∑ s : Fin r, (gegenbauerNormPoly d n).eval
          ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
            (actSphere (γ s) (gegenbauerBasisVecs hd n j) : EuclideanSpace ℝ (Fin d))⟫_ℝ := rfl

private lemma shiftGramMatrix_entry_eq_inner {d r : ℕ} (hd : 2 ≤ d)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (i j : Fin (sphericalHarmonicDim d n)) :
    shiftGramMatrix hd γ n i j =
      (sphereSurfaceArea d)⁻¹ *
        ⟪(gegenbauerLpBasis hd n i : MeasureTheory.Lp ℝ 2 (sphereMeasure d)),
          (harmonicShiftOp d r γ n (gegenbauerLpBasis hd n j) :
            MeasureTheory.Lp ℝ 2 (sphereMeasure d))⟫_ℝ := by
  have hσ : sphereSurfaceArea d ≠ 0 := (sphereSurfaceArea_pos d).ne'
  have hadj := inner_harmonicShiftOp_left d r γ n (gegenbauerLpBasis hd n j)
    (gegenbauerLpBasis hd n i)
  rw [Submodule.coe_inner, Submodule.coe_inner] at hadj
  have hi_eq : (harmonicShiftOpAdjoint d r γ n (gegenbauerLpBasis hd n i) :
      MeasureTheory.Lp ℝ 2 (sphereMeasure d)) =
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (gvHarmonic d r γ n (gegenbauerBasisVecs hd n i)) := by
    have hsub : gegenbauerLpBasis hd n i =
        ⟨ContinuousMap.toLp 2 (sphereMeasure d) ℝ
            (gegenbauerHarmonic n (gegenbauerBasisVecs hd n i)),
          toLp_gegenbauerHarmonic_mem_sphericalHarmonicLp hd n
            (gegenbauerBasisVecs hd n i)⟩ :=
      Subtype.ext (coe_gegenbauerLpBasis hd n i)
    rw [hsub, toLp_gvHarmonic_eq_harmonicShiftOpAdjoint hd]
  rw [hi_eq, coe_gegenbauerLpBasis hd n j, real_inner_comm] at hadj
  rw [hadj]
  have hgv : ContinuousMap.toLp 2 (sphereMeasure d) ℝ
      (gvHarmonic d r γ n (gegenbauerBasisVecs hd n i)) =
      ∑ s : Fin r, ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (gegenbauerHarmonic n (actSphere (γ s)⁻¹ (gegenbauerBasisVecs hd n i))) := by
    rw [gvHarmonic_def, map_sum]
  rw [hgv, inner_sum, Finset.mul_sum, shiftGramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_toLp_gegenbauerHarmonic hd n]
  have hinn : ⟪(gegenbauerBasisVecs hd n j : EuclideanSpace ℝ (Fin d)),
      (actSphere (γ s)⁻¹ (gegenbauerBasisVecs hd n i) : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
        (actSphere (γ s) (gegenbauerBasisVecs hd n j) : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    calc ⟪(gegenbauerBasisVecs hd n j : EuclideanSpace ℝ (Fin d)),
          (actSphere (γ s)⁻¹ (gegenbauerBasisVecs hd n i) : EuclideanSpace ℝ (Fin d))⟫_ℝ
        = ⟪(actSphere (γ s) (gegenbauerBasisVecs hd n j) : EuclideanSpace ℝ (Fin d)),
            (actSphere (γ s) (actSphere (γ s)⁻¹ (gegenbauerBasisVecs hd n i)) :
              EuclideanSpace ℝ (Fin d))⟫_ℝ := (inner_actSphere (γ s) _ _).symm
      _ = ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
            (actSphere (γ s) (gegenbauerBasisVecs hd n j) : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
          rw [actSphere_actSphere_inv, real_inner_comm]
  rw [hinn]
  field_simp [hσ]

/-- Matrix-vector product of `shiftGramMatrix hd γ n` against a coefficient vector `c` expressed
as an $L^2(\mu)$ inner product with $\mathbf{L}_n(\sum_j c_j P_n^{\mathbf{v}_j})$. -/
theorem shiftGramMatrix_mulVec_apply {d r : ℕ} (hd : 2 ≤ d)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ)
    (c : Fin (sphericalHarmonicDim d n) → ℝ) (i : Fin (sphericalHarmonicDim d n)) :
    (shiftGramMatrix hd γ n *ᵥ c) i =
      (sphereSurfaceArea d)⁻¹ *
        ⟪(gegenbauerLpBasis hd n i : MeasureTheory.Lp ℝ 2 (sphereMeasure d)),
          (harmonicShiftOp d r γ n (∑ j, c j • gegenbauerLpBasis hd n j) :
            MeasureTheory.Lp ℝ 2 (sphereMeasure d))⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, shiftGramMatrix_entry_eq_inner]
  rw [map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower, inner_sum, inner_smul_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Determinant characterization: `(shiftGramMatrix hd γ n).det = 0` if and only if
`harmonicShiftOp d r γ n` is not bijective. -/
theorem det_shiftGramMatrix_eq_zero_iff {d r : ℕ} (hd : 2 ≤ d)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) (n : ℕ) :
    (shiftGramMatrix hd γ n).det = 0 ↔ ¬ Function.Bijective (harmonicShiftOp d r γ n) := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have hσ_ne : (sphereSurfaceArea d)⁻¹ ≠ 0 := inv_ne_zero (sphereSurfaceArea_pos d).ne'
  let b := gegenbauerLpBasis hd n
  constructor
  · rintro ⟨c, hc0, hmc⟩ hbij
    let w : sphericalHarmonicLp d n := ∑ j, c j • b j
    have hw_ker : harmonicShiftOp d r γ n w = 0 := by
      have horth : ∀ i, ⟪(b i : MeasureTheory.Lp ℝ 2 (sphereMeasure d)),
          (harmonicShiftOp d r γ n w : MeasureTheory.Lp ℝ 2 (sphereMeasure d))⟫_ℝ = 0 := fun i ↦ by
        have hi := congrFun hmc i
        rw [shiftGramMatrix_mulVec_apply, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left hσ_ne
      have hw_zero_inner : ⟪(harmonicShiftOp d r γ n w : MeasureTheory.Lp ℝ 2 (sphereMeasure d)),
          (harmonicShiftOp d r γ n w : MeasureTheory.Lp ℝ 2 (sphereMeasure d))⟫_ℝ = 0 := by
        have hmem : harmonicShiftOp d r γ n w ∈ Submodule.span ℝ (Set.range b) := by
          rw [b.span_eq]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨a, ha⟩ := hmem
        have hha : (∑ i, a i • (b i : MeasureTheory.Lp ℝ 2 (sphereMeasure d))) =
            (harmonicShiftOp d r γ n w : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) := by
          simp_rw [← Submodule.coe_smul_of_tower]
          rw [← Submodule.coe_sum, ha]
        calc ⟪(harmonicShiftOp d r γ n w : MeasureTheory.Lp ℝ 2 (sphereMeasure d)),
              (harmonicShiftOp d r γ n w : MeasureTheory.Lp ℝ 2 (sphereMeasure d))⟫_ℝ
            = ⟪∑ i, a i • (b i : MeasureTheory.Lp ℝ 2 (sphereMeasure d)),
                (harmonicShiftOp d r γ n w : MeasureTheory.Lp ℝ 2 (sphereMeasure d))⟫_ℝ := by
              rw [hha]
          _ = ∑ i, a i * ⟪(b i : MeasureTheory.Lp ℝ 2 (sphereMeasure d)),
                (harmonicShiftOp d r γ n w : MeasureTheory.Lp ℝ 2 (sphereMeasure d))⟫_ℝ := by
              rw [sum_inner]
              exact Finset.sum_congr rfl fun i _ ↦ inner_smul_left _ _ _
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [horth i, mul_zero]
      exact Subtype.ext (inner_self_eq_zero.mp hw_zero_inner)
    have hw0 : w = 0 := hbij.1 (hw_ker.trans (map_zero _).symm)
    apply hc0
    funext j
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent c hw0 j
    exact hlin
  · intro hnb
    have hninj : ¬ Function.Injective (harmonicShiftOp d r γ n) := fun hinj ↦
      hnb ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hninj
    push Not at hninj
    obtain ⟨w, hw_ker, hw_ne⟩ := hninj
    let c : Fin (sphericalHarmonicDim d n) → ℝ := fun j ↦ b.repr w j
    have hc_sum : ∑ j, c j • b j = w := b.sum_repr w
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hw_ne
      rw [← hc_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [congrFun h0 j]
    refine ⟨c, hc_ne, funext fun i ↦ ?_⟩
    rw [shiftGramMatrix_mulVec_apply, hc_sum, LinearMap.mem_ker.mp hw_ker, Submodule.coe_zero,
      inner_zero_right, mul_zero, Pi.zero_apply]

/-- Continuity of `γ ↦ (shiftGramMatrix hd γ n).det` on $\mathrm{SO}(d)^r$. -/
@[continuity, fun_prop]
theorem continuous_det_shiftGramMatrix {d r : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Continuous fun γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ ↦
      (shiftGramMatrix hd γ n).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j ↦
    continuous_const.mul (continuous_finsetSum _ fun s _ ↦ ?_))
  have hcont_inn : Continuous fun γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ ↦
      ⟪(gegenbauerBasisVecs hd n i : EuclideanSpace ℝ (Fin d)),
        (actSphere (γ s) (gegenbauerBasisVecs hd n j) : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    have hact : Continuous fun γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ ↦
        (actSphere (γ s) (gegenbauerBasisVecs hd n j) : EuclideanSpace ℝ (Fin d)) :=
      continuous_subtype_val.comp
        ((continuous_actSphere_left _).comp (continuous_apply s))
    exact continuous_const.inner hact
  exact (gegenbauerNormPoly d n).continuous.comp hcont_inn

/-- For each `n : ℕ`, the non-invertibility locus `{γ | ¬ Bijective (harmonicShiftOp d r γ n)}`
is closed in $\mathrm{SO}(d)^r$. -/
theorem isClosed_not_bijective_harmonicShiftOp {d r : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsClosed {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
      ¬ Function.Bijective (harmonicShiftOp d r γ n)} := by
  have heq : {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        ¬ Function.Bijective (harmonicShiftOp d r γ n)} =
      {γ | (shiftGramMatrix hd γ n).det = 0} := by
    ext γ; exact (det_shiftGramMatrix_eq_zero_iff hd γ n).symm
  rw [heq]
  exact isClosed_singleton.preimage (continuous_det_shiftGramMatrix hd n)

/-- **Borel measurability of $\mathcal{D}_{d,r}$**: for `2 ≤ d` and `2 ≤ r`, the set of
fractionally dividing $r$-tuples is an $F_\sigma$ (countable union of closed sets) and hence Borel
measurable in $\mathrm{SO}(d)^r$. -/
theorem measurableSet_isFractionallyDivisible {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    MeasurableSet {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
      IsFractionallyDivisible d r γ} := by
  have heq : {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        IsFractionallyDivisible d r γ} =
      ⋃ m : ℕ, {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        ¬ Function.Bijective (harmonicShiftOp d r γ (m + 1))} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
      isFractionallyDivisible_iff_exists_not_bijective_harmonicShiftOp hd hr]
    exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩,
      fun ⟨m, h⟩ ↦ ⟨m + 1, Nat.succ_pos m, h⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    (isClosed_not_bijective_harmonicShiftOp hd (m + 1)).measurableSet

/-- **Kuratowski–Ulam section monotonicity** for $\mathcal{D}_{d,r}$: if every $\ell$-section
of $\mathcal{D}_{d,r}$ is meagre and $\ell \le \ell' \le r$, then every $\ell'$-section is also
meagre. -/
theorem isMeagre_divisibilitySection_mono {d r ℓ ℓ' : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r)
    (hℓ : ℓ ≤ ℓ') (hℓ' : ℓ' ≤ r)
    (h : ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      IsMeagre (divisibilitySection d r (hℓ.trans hℓ') γ'))
    (γ₃ : Fin (r - ℓ') → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsMeagre (divisibilitySection d r hℓ' γ₃) :=
  isMeagre_section_mono_of_measurableSet hℓ hℓ' (measurableSet_isFractionallyDivisible hd hr) h γ₃

/-- **Fubini–Tonelli section monotonicity** for $\mathcal{D}_{d,r}$: if every $\ell$-section
of $\mathcal{D}_{d,r}$ has product Haar measure zero and $\ell \le \ell' \le r$, then every
$\ell'$-section also has product Haar measure zero. -/
theorem measure_divisibilitySection_zero_mono {d r ℓ ℓ' : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r)
    (hℓ : ℓ ≤ ℓ') (hℓ' : ℓ' ≤ r)
    (h : ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      productHaarProbMeasure d ℓ (divisibilitySection d r (hℓ.trans hℓ') γ') = 0)
    (γ₃ : Fin (r - ℓ') → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    productHaarProbMeasure d ℓ' (divisibilitySection d r hℓ' γ₃) = 0 :=
  measure_section_zero_mono_of_measurableSet hℓ hℓ'
    (measurableSet_isFractionallyDivisible hd hr) h γ₃

end ShiftGramMatrixAndMeasurability

end Papers.arxiv_2501_13522

end
