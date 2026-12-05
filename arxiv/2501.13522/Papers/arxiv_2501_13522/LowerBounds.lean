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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2501_13522.MainTheorem

/-!
# Lower Bounds, Exact Threshold Values, and Polar-Sector Analysis

This module formalizes Proposition 1.3 and the exact genericity-threshold equalities of Grebík,
Ikenmeyer, and Pikhurko (`arXiv:2501.13522v2`), together with a formal comparison against the
naive $\arctan$ indicator formula from an earlier draft (`arXiv:2501.13522v1` / `main.tex`):

1. **General lower bound (`1 ≤ ftop d r`, `1 ≤ fmeas d r`)**: for `2 ≤ d` and `2 ≤ r`, the cyclic
   planar rotation family `sourceLowerBoundRotations d r hd m` of angles $2\pi m / r$ fractionally
   divides $\mathbb{S}^{d-1}$ via the Borel polar-angle sector `repairedLowerBoundSet d r hd`
   matching the polar-coordinate witness $(x_1, x_2) = (\rho \cos\theta, \rho \sin\theta)$ with
   $\theta \in [0, 2\pi / r)$ in `IMPAN_paper.tex` (and even measurably divides $\mathbb{S}^1$
   for $d = 2$).
2. **Earlier-draft $\arctan$ comparison**: an earlier draft (`arXiv:2501.13522v1`) wrote
   $f(\mathbf{x}) = 1$ on $\{x_1 \ne 0 \wedge \arctan(x_2/x_1) \in [0, 1/r)\}$, which vanishes
   under all $r$ rotations on the nonempty positive-measure open sector where $x_1, x_2 > 0$ and
   $\arctan(x_2/x_1) \in (1/r, \pi/r)$ (`not_ae_sum_rotActFun_sourceLowerBoundFun_eq_one`,
   `not_sum_rotActLp_sourceLowerBoundFun_eq_one`), confirming why the polar-angle sector
   $\arg(x_1 + i x_2) \in [0, 2\pi/r)$ used in `arXiv:2501.13522v2` is needed.
3. **Odd-dimension $r = 4$ lower bound (`2 ≤ ftop d 4`, `2 ≤ fmeas d 4`)**: every rotation in
   $\mathrm{SO}(d)$ for odd $d$ fixes a unit vector (`exists_actSphere_eq_self_of_odd`), and the
   explicit triple `oddFourTupleTail` satisfies $\gamma_2 + \gamma_3 + \gamma_4 = -I_d$, making
   the entire $1$-section $\mathcal{D}_{d,4}(\gamma_2, \gamma_3, \gamma_4) = \mathrm{SO}(d)$.
4. **Exact threshold equalities**: combining `ftop_le`/`fmeas_le` with Proposition 1.3 determines
   `ftop 2 r = fmeas 2 r = 1` ($r \ge 2$), `ftop d 3 = fmeas d 3 = 1` ($d \ge 2$), and
   `ftop d 4 = fmeas d 4 = 2` (odd $d \ge 3$).

## Main declarations

- `Papers.arxiv_2501_13522.sourceLowerBoundRotations`,
  `Papers.arxiv_2501_13522.repairedLowerBoundSet`,
  `Papers.arxiv_2501_13522.isFractionallyDivisible_sourceLowerBoundRotations`: cyclic planar
  rotation tuple and its Borel polar-angle sector witness.
- `Papers.arxiv_2501_13522.sourceLowerBoundFun`,
  `Papers.arxiv_2501_13522.not_ae_sum_rotActFun_sourceLowerBoundFun_eq_one`,
  `Papers.arxiv_2501_13522.not_sum_rotActLp_sourceLowerBoundFun_eq_one`: formal analysis of the
  earlier-draft `arctan(x_2/x_1) ∈ [0, 1/r)` indicator expression.
- `Papers.arxiv_2501_13522.one_le_ftop`, `Papers.arxiv_2501_13522.one_le_fmeas`,
  `Papers.arxiv_2501_13522.two_le_ftop_four`,
  `Papers.arxiv_2501_13522.two_le_fmeas_four`: Proposition 1.3.
- `Papers.arxiv_2501_13522.ftop_fin_two_eq_one`,
  `Papers.arxiv_2501_13522.fmeas_fin_two_eq_one`,
  `Papers.arxiv_2501_13522.ftop_fin_three_eq_one`,
  `Papers.arxiv_2501_13522.fmeas_fin_three_eq_one`,
  `Papers.arxiv_2501_13522.ftop_four_eq_two_of_odd`,
  `Papers.arxiv_2501_13522.fmeas_four_eq_two_of_odd`: exact values of $f^{\mathrm{top}}$ and
  $f^{\mathrm{Haar}}$ following Proposition 1.3 in Section 1.

## Source correspondence

- Section 1 (Proposition 1.3) & Section 3 (Proof of Proposition 1.3):
  `sourceLowerBoundRotations`, `repairedLowerBoundSet`, `one_le_ftop`, `one_le_fmeas`,
  `exists_actSphere_eq_self_of_odd`, `oddFourTupleTail`, `divisibilitySection_odd_four_eq_univ`,
  `two_le_ftop_four`, `two_le_fmeas_four`.
- Section 1 (exact threshold equalities): `ftop_fin_two_eq_one`, `fmeas_fin_two_eq_one`,
  `ftop_fin_three_eq_one`, `fmeas_fin_three_eq_one`, `ftop_four_eq_two_of_odd`,
  `fmeas_four_eq_two_of_odd`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal Topology Matrix
open MeasureTheory Metric Set

namespace Papers.arxiv_2501_13522

open Matrix.SpecialOrthogonalGroup

/-! ### 1. Cyclic Planar Rotations, Repaired Polar-Angle Sector, and `1 ≤ ftop, fmeas` -/

section GeneralLowerBound

/-- Cyclic planar rotation $r$-tuple in $\mathrm{SO}(d)$ rotating the first two coordinates by
angles $2\pi m / r$ for $m \in \{0, \dots, r - 1\}$ and fixing the remaining coordinates. -/
def sourceLowerBoundRotations (d r : ℕ) (hd : 2 ≤ d) (m : Fin r) :
    Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  stabilizerEmb hd (so2Rotation (2 * Real.pi * (m : ℝ) / (r : ℝ)))

/-- Definitional characterization of `sourceLowerBoundRotations`. -/
theorem sourceLowerBoundRotations_def (d r : ℕ) (hd : 2 ≤ d) (m : Fin r) :
    sourceLowerBoundRotations d r hd m =
      stabilizerEmb hd (so2Rotation (2 * Real.pi * (m : ℝ) / (r : ℝ))) := rfl

private def planeComplex {d : ℕ} (hd : 2 ≤ d)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℂ :=
  ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ : ℂ) +
    ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ : ℂ) * Complex.I

private lemma planeComplex_re {d : ℕ} (hd : 2 ≤ d)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (planeComplex hd x).re = (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ := by
  simp [planeComplex]

private lemma planeComplex_im {d : ℕ} (hd : 2 ≤ d)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (planeComplex hd x).im = (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ := by
  simp [planeComplex]

private lemma continuous_sphereCoord {d : ℕ} (k : Fin d) :
    Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (x : EuclideanSpace ℝ (Fin d)).ofLp k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val

private lemma continuous_planeComplex {d : ℕ} (hd : 2 ≤ d) :
    Continuous (planeComplex hd) :=
  (Complex.continuous_ofReal.comp (continuous_sphereCoord ⟨0, by omega⟩)).add
    ((Complex.continuous_ofReal.comp (continuous_sphereCoord ⟨1, by omega⟩)).mul continuous_const)

private lemma actSphere_stabilizerEmb_coord {d : ℕ} (hd : 2 ≤ d)
    (h : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin 2) :
    (actSphere (stabilizerEmb hd h) x : EuclideanSpace ℝ (Fin d)).ofLp (Fin.castLE hd k) =
      (h : Matrix (Fin 2) (Fin 2) ℝ) k 0 *
          (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ +
        (h : Matrix (Fin 2) (Fin 2) ℝ) k 1 *
          (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ := by
  rw [coe_actSphere, toLinearIsometryEquiv_apply_ofLp]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsub : ∀ j ∈ Finset.univ, j ∉ ({i0, i1} : Finset (Fin d)) →
      (stabilizerEmb hd h : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hd k) j *
        (x : EuclideanSpace ℝ (Fin d)).ofLp j = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj2 : 2 ≤ j.val := by
      have hj0 : j.val ≠ 0 := fun h0 ↦ hj.1 (Fin.ext h0)
      have hj1 : j.val ≠ 1 := fun h1 ↦ hj.2 (Fin.ext h1)
      omega
    have hne : Fin.castLE hd k ≠ j := fun heq ↦ by
      have hk2 : k.val < 2 := k.isLt
      have hkv : (Fin.castLE hd k).val = j.val := congrArg Fin.val heq
      rw [Fin.val_castLE] at hkv
      omega
    rw [stabilizerEmb_apply_of_le_right hd h (Fin.castLE hd k) hj2, ite_eq_right hne, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) hsub, Finset.sum_pair h01]
  have h0 : i0 = Fin.castLE hd (0 : Fin 2) := Fin.ext rfl
  have h1 : i1 = Fin.castLE hd (1 : Fin 2) := Fin.ext rfl
  rw [h0, h1, stabilizerEmb_castLE hd h k 0, stabilizerEmb_castLE hd h k 1]
  rfl

private lemma planeComplex_actSphere_stabilizerEmb_so2Rotation_inv {d : ℕ} (hd : 2 ≤ d)
    (θ : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    planeComplex hd (actSphere (stabilizerEmb hd (so2Rotation θ))⁻¹ x) =
      Complex.exp ((-θ : ℂ) * Complex.I) * planeComplex hd x := by
  have hinv : (stabilizerEmb hd (so2Rotation θ))⁻¹ = stabilizerEmb hd (so2Rotation (-θ)) := by
    rw [← map_inv, so2Rotation_neg]
  rw [hinv]
  have hy0 := actSphere_stabilizerEmb_coord hd (so2Rotation (-θ)) x 0
  have hy1 := actSphere_stabilizerEmb_coord hd (so2Rotation (-θ)) x 1
  simp only [so2Rotation_apply_zero_zero, so2Rotation_apply_zero_one, so2Rotation_apply_one_zero,
    so2Rotation_apply_one_one, Real.cos_neg, Real.sin_neg, neg_neg] at hy0 hy1
  have hcast0 : (⟨0, by omega⟩ : Fin d) = Fin.castLE hd (0 : Fin 2) := Fin.ext rfl
  have hcast1 : (⟨1, by omega⟩ : Fin d) = Fin.castLE hd (1 : Fin 2) := Fin.ext rfl
  apply Complex.ext
  · rw [planeComplex_re, hcast0, hy0, ← Complex.ofReal_neg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, planeComplex_re, planeComplex_im]
    ring
  · rw [planeComplex_im, hcast1, hy1, ← Complex.ofReal_neg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, planeComplex_re, planeComplex_im]
    ring

/-- Repaired measurable polar-angle sector on $\mathbb{S}^{d-1}$ for $d, r \ge 2$:
$\{\mathbf{x} \in \mathbb{S}^{d-1} \mid (x_0, x_1) \ne (0, 0) \wedge \arg(x_0 + i x_1) \in
[0, 2\pi / r)\}$. -/
def repairedLowerBoundSet (d r : ℕ) (hd : 2 ≤ d) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {x | ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ : ℂ) +
        ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ : ℂ) * Complex.I ∈
      Complex.slitPlane ∧
    Complex.arg (((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ : ℂ) +
        ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ : ℂ) * Complex.I) ∈
      Set.Ico 0 (2 * Real.pi / (r : ℝ))}

/-- Definitional characterization of `repairedLowerBoundSet`. -/
theorem repairedLowerBoundSet_def (d r : ℕ) (hd : 2 ≤ d) :
    repairedLowerBoundSet d r hd =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ : ℂ) +
            ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ : ℂ) * Complex.I ∈
          Complex.slitPlane ∧
        Complex.arg (((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ : ℂ) +
            ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ : ℂ) * Complex.I) ∈
          Set.Ico 0 (2 * Real.pi / (r : ℝ))} := rfl

@[simp]
theorem mem_repairedLowerBoundSet_iff (d r : ℕ) (hd : 2 ≤ d)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    x ∈ repairedLowerBoundSet d r hd ↔
      ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ : ℂ) +
          ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ : ℂ) * Complex.I ∈
        Complex.slitPlane ∧
      Complex.arg (((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ : ℂ) +
          ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ : ℂ) * Complex.I) ∈
        Set.Ico 0 (2 * Real.pi / (r : ℝ)) :=
  Iff.rfl

private lemma mem_repairedLowerBoundSet_planeComplex_iff {d r : ℕ} (hd : 2 ≤ d)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    x ∈ repairedLowerBoundSet d r hd ↔
      planeComplex hd x ∈ Complex.slitPlane ∧
        Complex.arg (planeComplex hd x) ∈ Set.Ico 0 (2 * Real.pi / (r : ℝ)) :=
  Iff.rfl

/-- `repairedLowerBoundSet d r hd` is Borel measurable in $\mathbb{S}^{d-1}$. -/
theorem measurableSet_repairedLowerBoundSet (d r : ℕ) (hd : 2 ≤ d) :
    MeasurableSet (repairedLowerBoundSet d r hd) := by
  classical
  let g : ℂ → ℝ := Complex.slitPlane.piecewise Complex.arg (fun _ ↦ (-1 : ℝ))
  have hg_meas : Measurable g :=
    Complex.continuousOn_arg.measurable_piecewise continuousOn_const
      Complex.isOpen_slitPlane.measurableSet
  have hpre : {z : ℂ | z ∈ Complex.slitPlane ∧ z.arg ∈ Set.Ico 0 (2 * Real.pi / (r : ℝ))} =
      g ⁻¹' Set.Ico 0 (2 * Real.pi / (r : ℝ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, g]
    by_cases hz : z ∈ Complex.slitPlane
    · simp [hz]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hz, Set.mem_Ico, hz, false_and, false_iff,
        not_and]
      intro h0
      linarith
  have hset : repairedLowerBoundSet d r hd =
      (planeComplex hd) ⁻¹' (g ⁻¹' Set.Ico 0 (2 * Real.pi / (r : ℝ))) := by
    ext x
    rw [mem_repairedLowerBoundSet_planeComplex_iff, Set.mem_preimage, ← hpre]
    rfl
  rw [hset]
  exact (hg_meas measurableSet_Ico).preimage (continuous_planeComplex hd).measurable

private lemma sphereMeasure_planeComplex_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    sphereMeasure d {x | planeComplex hd x = 0} = 0 := by
  have hsub : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | planeComplex hd x = 0} ⊆
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (x : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩) ⁻¹' {(0 : ℝ)} := fun x hx ↦ by
    have hre := congrArg Complex.re hx
    simpa [planeComplex_re] using hre
  refine measure_mono_null hsub ?_
  have hcoord : Measurable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (x : EuclideanSpace ℝ (Fin d)) ⟨0, by omega⟩) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d)).continuous.comp
      continuous_subtype_val).measurable
  rw [← Measure.map_apply hcoord (MeasurableSet.singleton (0 : ℝ)),
    map_coordProj_sphereMeasure hd ⟨0, by omega⟩]
  exact withDensity_absolutelyContinuous volume _ Real.volume_singleton

private lemma existsUnique_actSphere_inv_mem_repairedLowerBoundSet {d r : ℕ}
    (hd : 2 ≤ d) (hr : 2 ≤ r) {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : planeComplex hd x ≠ 0) :
    ∃! m : Fin r,
      actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x ∈ repairedLowerBoundSet d r hd := by
  let z : ℂ := planeComplex hd x
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hx
  let α : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hα_nonneg : 0 ≤ α := by
    by_cases h0 : 0 ≤ z.arg
    · simp [α, h0]
    · simp only [α, h0, ↓reduceIte]
      linarith [Complex.neg_pi_lt_arg z]
  have hα_lt : α < 2 * Real.pi := by
    by_cases h0 : 0 ≤ z.arg
    · simp only [α, h0, ↓reduceIte]
      linarith [Complex.arg_le_pi z, Real.pi_pos]
    · simp only [α, h0, ↓reduceIte]
      linarith [not_le.mp h0]
  have hexp_α : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
    by_cases h0 : 0 ≤ z.arg
    · simp [α, h0]
    · simp only [α, h0, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hz_eq : (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z := by
    rw [hexp_α, Complex.norm_mul_exp_arg_mul_I z]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let m₀ : ℕ := Nat.floor ((r : ℝ) * α / (2 * Real.pi))
  have hm₀_lt : m₀ < r := by
    rw [Nat.floor_lt (by positivity)]
    have hmul : (r : ℝ) * α < (r : ℝ) * (2 * Real.pi) := mul_lt_mul_of_pos_left hα_lt hr_pos
    exact (div_lt_iff₀ Real.two_pi_pos).mpr hmul
  let m₀Fin : Fin r := ⟨m₀, hm₀_lt⟩
  let θ : Fin r → ℝ := fun m ↦ 2 * Real.pi * (m : ℝ) / (r : ℝ)
  have hz_rot (m : Fin r) :
      planeComplex hd (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x) =
        (‖z‖ : ℂ) * Complex.exp (((α - θ m : ℝ) : ℂ) * Complex.I) := by
    rw [sourceLowerBoundRotations_def, planeComplex_actSphere_stabilizerEmb_so2Rotation_inv]
    rw [show planeComplex hd x = (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) from hz_eq.symm]
    change Complex.exp ((-(θ m : ℂ)) * Complex.I) *
        ((‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) = _
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hβ_Ico : α - θ m₀Fin ∈ Set.Ico 0 (2 * Real.pi / (r : ℝ)) := by
    have hfl : (m₀ : ℝ) ≤ (r : ℝ) * α / (2 * Real.pi) := Nat.floor_le (by positivity)
    have hfu : (r : ℝ) * α / (2 * Real.pi) < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : 2 * Real.pi * (m₀ : ℝ) / (r : ℝ) ≤ α := by
      rw [div_le_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_right hfl Real.two_pi_pos.le
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
      linarith
    have h2 : α < 2 * Real.pi * (m₀ : ℝ) / (r : ℝ) + 2 * Real.pi / (r : ℝ) := by
      have := mul_lt_mul_of_pos_right hfu Real.two_pi_pos
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
      have hlt : α < ((m₀ : ℝ) + 1) * (2 * Real.pi) / (r : ℝ) :=
        (lt_div_iff₀ hr_pos).mpr (by linarith)
      linarith [show ((m₀ : ℝ) + 1) * (2 * Real.pi) / (r : ℝ) =
        2 * Real.pi * (m₀ : ℝ) / (r : ℝ) + 2 * Real.pi / (r : ℝ) by ring]
    exact ⟨by dsimp [θ, m₀Fin]; linarith, by dsimp [θ, m₀Fin]; linarith⟩
  have hpi_le : 2 * Real.pi / (r : ℝ) ≤ Real.pi := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [div_le_iff₀ hr_pos]
    nlinarith [Real.pi_pos]
  have hm₀_mem :
      actSphere (sourceLowerBoundRotations d r hd m₀Fin)⁻¹ x ∈ repairedLowerBoundSet d r hd := by
    rw [mem_repairedLowerBoundSet_planeComplex_iff, hz_rot m₀Fin, Complex.exp_mul_I]
    have hIoc : α - θ m₀Fin ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [hβ_Ico.1, Real.pi_pos], by linarith [hβ_Ico.2, hpi_le]⟩
    have harg := Complex.arg_mul_cos_add_sin_mul_I hz_pos hIoc
    rw [harg]
    refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨?_, ?_⟩, hβ_Ico⟩
    · rw [harg]; linarith [hβ_Ico.2, hpi_le]
    · apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hz_pos.ne')
      rw [← Complex.exp_mul_I]
      exact Complex.exp_ne_zero _
  refine ⟨m₀Fin, hm₀_mem, fun m hm ↦ ?_⟩
  dsimp only at hm
  rw [mem_repairedLowerBoundSet_planeComplex_iff] at hm
  have hcoe_ang :
      (Complex.arg (planeComplex hd (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x)) :
        Real.Angle) = ((α - θ m : ℝ) : Real.Angle) := by
    rw [hz_rot m, Complex.exp_mul_I]
    have h := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hz_pos ((α - θ m : ℝ) : Real.Angle)
    rwa [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe_ang
  have hdiff :
      Complex.arg (planeComplex hd (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x)) -
        (α - θ m₀Fin) =
        (2 * Real.pi / (r : ℝ)) *
          (((k : ℤ) * (r : ℤ) + (m₀ : ℤ) - (m.val : ℤ) : ℤ) : ℝ) := by
    have hsub : Complex.arg (planeComplex hd (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x)) -
        (α - θ m₀Fin) =
        2 * Real.pi * (k : ℝ) + 2 * Real.pi * ((m₀ : ℝ) - (m.val : ℝ)) / (r : ℝ) := by
      dsimp [θ, m₀Fin] at hk ⊢
      have harg_eq : Complex.arg (planeComplex hd
          (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x)) =
          (α - 2 * Real.pi * (m.val : ℝ) / (r : ℝ)) + 2 * Real.pi * (k : ℝ) := by
        linarith
      rw [harg_eq]
      field_simp [hr_pos.ne']
      ring
    rw [hsub]
    push_cast
    field_simp [hr_pos.ne']
    ring
  have habs_lt : |Complex.arg (planeComplex hd
      (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x)) - (α - θ m₀Fin)| <
      2 * Real.pi / (r : ℝ) := by
    rw [abs_lt]
    exact ⟨by linarith [hm.2.1, hβ_Ico.2], by linarith [hm.2.2, hβ_Ico.1]⟩
  rw [hdiff, abs_mul, abs_of_pos (div_pos Real.two_pi_pos hr_pos)] at habs_lt
  have hcast_lt :
      |(((k : ℤ) * (r : ℤ) + (m₀ : ℤ) - (m.val : ℤ) : ℤ) : ℝ)| < 1 := by
    rwa [← lt_div_iff₀' (div_pos Real.two_pi_pos hr_pos),
      div_self (div_pos Real.two_pi_pos hr_pos).ne'] at habs_lt
  have hint_lt : |(k : ℤ) * (r : ℤ) + (m₀ : ℤ) - (m.val : ℤ)| < 1 := by
    exact_mod_cast hcast_lt
  rw [abs_lt] at hint_lt
  have hint0 : (k : ℤ) * (r : ℤ) + (m₀ : ℤ) - (m.val : ℤ) = 0 := by omega
  have hkr : (m.val : ℤ) - (m₀ : ℤ) = (k : ℤ) * (r : ℤ) := by omega
  have hm_lt : m.val < r := m.isLt
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hkn | rfl | hkp
    · have : (k : ℤ) ≤ -1 := by omega
      nlinarith
    · rfl
    · have : (1 : ℤ) ≤ k := by omega
      nlinarith
  subst hk0
  exact Fin.ext (by dsimp [m₀Fin]; omega)

/-- For `2 ≤ d` and `2 ≤ r`, the cyclic planar rotation tuple `sourceLowerBoundRotations d r hd`
fractionally divides $\mathbb{S}^{d-1}$, witnessed by the indicator of `repairedLowerBoundSet`. -/
theorem isFractionallyDivisible_sourceLowerBoundRotations {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    IsFractionallyDivisible d r (sourceLowerBoundRotations d r hd) := by
  let A := repairedLowerBoundSet d r hd
  let fInd : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hA_meas : NullMeasurableSet A (sphereMeasure d) :=
    (measurableSet_repairedLowerBoundSet d r hd).nullMeasurableSet
  have hf_mem : MemLp fInd 2 (sphereMeasure d) :=
    memLp_indicator_const 2 hA_meas (1 : ℝ) (.inr (measure_ne_top (sphereMeasure d) A))
  let f : MeasureTheory.Lp ℝ 2 (sphereMeasure d) := hf_mem.toLp fInd
  have hf_ae : (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d] fInd :=
    MemLp.coeFn_toLp hf_mem
  have hrot_ae : ∀ m : Fin r,
      (rotActLp (sourceLowerBoundRotations d r hd m) f :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
        fun x ↦ fInd (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x) := fun m ↦
    (rotActLp_ae_eq (sourceLowerBoundRotations d r hd m) f).trans
      ((measurePreserving_actSphere_sphereMeasure
        (sourceLowerBoundRotations d r hd m)⁻¹).quasiMeasurePreserving.ae_eq_comp hf_ae)
  have hplane_ne : ∀ᵐ x ∂sphereMeasure d, planeComplex hd x ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact sphereMeasure_planeComplex_eq_zero hd
  refine ⟨f, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hrot_ae, hplane_ne] with x hx_rot hx_ne
    obtain ⟨m₀, hm₀, hm₀_uniq⟩ := existsUnique_actSphere_inv_mem_repairedLowerBoundSet hd hr hx_ne
    have hsum : (∑ m : Fin r,
        (rotActLp (sourceLowerBoundRotations d r hd m) f :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x) =
        ∑ m : Fin r, fInd (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x) :=
      Finset.sum_congr rfl fun m _ ↦ hx_rot m
    rw [hsum, Finset.sum_eq_single m₀
      (fun m _ hm_ne ↦ by
        dsimp only [fInd]
        exact Set.indicator_of_notMem (fun hmem ↦ hm_ne (hm₀_uniq m hmem)) _)
      (fun hm₀_u ↦ absurd (Finset.mem_univ m₀) hm₀_u)]
    dsimp only [fInd]
    exact Set.indicator_of_mem hm₀ _
  · have huniv : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | fInd x ≠ 1 / (r : ℝ)} =
        Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, fInd]
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        have hlt : 1 / (r : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact hlt.ne'
      · rw [Set.indicator_of_notMem hxA]
        have hpos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
        exact hpos.ne
    have hcongr : sphereMeasure d {x | fInd x ≠ 1 / (r : ℝ)} =
        sphereMeasure d
          {x | (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x ≠ 1 / (r : ℝ)} := by
      refine measure_congr ?_
      filter_upwards [hf_ae] with x hx
      rw [hx]
    rw [← hcongr, huniv, sphereMeasure_univ (by omega : 1 ≤ d), ENNReal.ofReal_pos]
    exact sphereSurfaceArea_pos d

/-- In dimension $d = 2$, `repairedLowerBoundSet 2 r le_rfl` partitions $\mathbb{S}^1$ everywhere
under `sourceLowerBoundRotations 2 r le_rfl`, so the tuple even measurably divides $\mathbb{S}^1$.
-/
theorem isMeasurablyDivisible_sourceLowerBoundRotations_fin_two {r : ℕ} (hr : 2 ≤ r) :
    IsMeasurablyDivisible 2 r (sourceLowerBoundRotations 2 r le_rfl) := by
  let A := repairedLowerBoundSet 2 r le_rfl
  have hplane_ne : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      planeComplex le_rfl x ≠ 0 := by
    intro x h0
    have hx0 : (x : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := by
      simpa [planeComplex_re] using congrArg Complex.re h0
    have hx1 : (x : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := by
      simpa [planeComplex_im] using congrArg Complex.im h0
    have hnorm : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hx0, hx1] at hnorm
    norm_num at hnorm
  refine ⟨A, (measurableSet_repairedLowerBoundSet 2 r le_rfl).nullMeasurableSet, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    have h1 : actSphere (sourceLowerBoundRotations 2 r le_rfl i)⁻¹
        (actSphere (sourceLowerBoundRotations 2 r le_rfl i) y₁) ∈ A := by
      simpa using hy₁
    have h2 : actSphere (sourceLowerBoundRotations 2 r le_rfl j)⁻¹
        (actSphere (sourceLowerBoundRotations 2 r le_rfl i) y₁) ∈ A := by
      rw [← heq, actSphere_inv_actSphere]; exact hy₂
    obtain ⟨m, -, hm_uniq⟩ := existsUnique_actSphere_inv_mem_repairedLowerBoundSet le_rfl hr
      (hplane_ne (actSphere (sourceLowerBoundRotations 2 r le_rfl i) y₁))
    exact hij ((hm_uniq i h1).trans (hm_uniq j h2).symm)
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨m, hm, -⟩ :=
      existsUnique_actSphere_inv_mem_repairedLowerBoundSet le_rfl hr (hplane_ne x)
    exact Set.mem_iUnion.mpr ⟨m, actSphere (sourceLowerBoundRotations 2 r le_rfl m)⁻¹ x, hm,
      actSphere_actSphere_inv _ x⟩

private lemma exists_meagre_section_tuple {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ∃ ℓ, ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        IsMeagre (divisibilitySection d r hℓ γ') := by
  refine ⟨r, le_rfl, fun γ' ↦ ?_⟩
  have heq : divisibilitySection d r le_rfl γ' =
      {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        IsFractionallyDivisible d r γ} := by
    ext γ
    have hj : joinTuple (le_refl r) (γ, γ') = γ :=
      funext fun i ↦ joinTuple_apply_of_lt le_rfl γ γ' i.isLt
    simp [hj]
  rw [heq]
  exact isMeagre_isFractionallyDivisible hd hr

private lemma exists_null_section_tuple {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ∃ ℓ, ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0 := by
  refine ⟨r, le_rfl, fun γ' ↦ ?_⟩
  have heq : divisibilitySection d r le_rfl γ' =
      {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        IsFractionallyDivisible d r γ} := by
    ext γ
    have hj : joinTuple (le_refl r) (γ, γ') = γ :=
      funext fun i ↦ joinTuple_apply_of_lt le_rfl γ γ' i.isLt
    simp [hj]
  rw [heq]
  exact measure_isFractionallyDivisible_eq_zero hd hr

/-- Topological general lower bound: for all `2 ≤ d` and `2 ≤ r`, $1 \le f^{\mathrm{top}}(d, r)$.
-/
theorem one_le_ftop {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) : 1 ≤ ftop d r :=
  zero_lt_ftop_of_exists (exists_meagre_section_tuple hd hr)
    ⟨sourceLowerBoundRotations d r hd, isFractionallyDivisible_sourceLowerBoundRotations hd hr⟩

/-- Haar-measure general lower bound: for all `2 ≤ d` and `2 ≤ r`,
$1 \le f^{\mathrm{Haar}}(d, r)$. -/
theorem one_le_fmeas {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) : 1 ≤ fmeas d r :=
  zero_lt_fmeas_of_exists (exists_null_section_tuple hd hr)
    ⟨sourceLowerBoundRotations d r hd, isFractionallyDivisible_sourceLowerBoundRotations hd hr⟩

end GeneralLowerBound

/-! ### 2. Analysis of Earlier-Draft `arctan(x_2/x_1) ∈ [0, 1/r)` Formula -/

section EarlierDraftArctanCounterexample

/-- Naive $\arctan(x_1 / x_0)$ sector indicator on $\mathbb{S}^{d-1}$: $f(\mathbf{x}) = 1$ if
$x_0 \ne 0$ and $\arctan(x_1 / x_0) \in [0, 1/r)$, and $0$ otherwise. -/
def sourceLowerBoundFun (d r : ℕ) (hd : 2 ≤ d)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  if (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ ≠ 0 ∧
      Real.arctan ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ /
        (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩) ∈ Set.Ico 0 (1 / (r : ℝ))
  then 1 else 0

/-- Definitional characterization of `sourceLowerBoundFun`. -/
theorem sourceLowerBoundFun_def (d r : ℕ) (hd : 2 ≤ d)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sourceLowerBoundFun d r hd x =
      if (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ ≠ 0 ∧
          Real.arctan ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ /
            (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩) ∈ Set.Ico 0 (1 / (r : ℝ))
      then 1 else 0 := rfl

private def sourceLowerBoundSector (d r : ℕ) (hd : 2 ≤ d) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {x | 0 < (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ ∧
    0 < (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ ∧
    Real.arctan ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ /
      (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩) ∈
      Set.Ioo (1 / (r : ℝ)) (Real.pi / (r : ℝ))}

private lemma isOpen_sourceLowerBoundSector {d r : ℕ} (hd : 2 ≤ d) :
    IsOpen (sourceLowerBoundSector d r hd) := by
  have hx0 := continuous_sphereCoord (d := d) ⟨0, by omega⟩
  have hx1 := continuous_sphereCoord (d := d) ⟨1, by omega⟩
  let S0 : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {x | 0 < (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩}
  let S1 : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {x | 0 < (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩}
  have hS0 : IsOpen S0 := isOpen_lt continuous_const hx0
  have hS1 : IsOpen S1 := isOpen_lt continuous_const hx1
  have hcont : ContinuousOn (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.arctan ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ /
        (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩)) S0 :=
    Real.continuous_arctan.comp_continuousOn
      (hx1.continuousOn.div hx0.continuousOn fun _ hx ↦ ne_of_gt hx)
  have hS2 : IsOpen (S0 ∩ {x | Real.arctan ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ /
      (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩) ∈
      Set.Ioo (1 / (r : ℝ)) (Real.pi / (r : ℝ))}) :=
    hcont.isOpen_inter_preimage hS0 isOpen_Ioo
  have heq : sourceLowerBoundSector d r hd =
      S1 ∩ (S0 ∩ {x | Real.arctan ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ /
        (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩) ∈
        Set.Ioo (1 / (r : ℝ)) (Real.pi / (r : ℝ))}) := by
    ext x
    simp only [sourceLowerBoundSector, Set.mem_ofPred_eq, Set.mem_inter_iff, S0, S1]
    tauto
  rw [heq]
  exact hS1.inter hS2

private lemma nonempty_sourceLowerBoundSector {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    (sourceLowerBoundSector d r hd).Nonempty := by
  let θ₀ : ℝ := (1 + Real.pi) / (2 * (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hθ_gt : 1 / (r : ℝ) < θ₀ := by
    dsimp only [θ₀]
    rw [div_lt_div_iff₀ hr_pos (by positivity)]
    nlinarith
  have hθ_lt : θ₀ < Real.pi / (r : ℝ) := by
    dsimp only [θ₀]
    rw [div_lt_div_iff₀ (by positivity) hr_pos]
    nlinarith
  have hθ_pos : 0 < θ₀ := lt_trans (by positivity) hθ_gt
  have hθ_half : θ₀ < Real.pi / 2 := by
    have hle : Real.pi / (r : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hr2
    linarith
  let x₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦
      if i.val = 0 then Real.cos θ₀ else if i.val = 1 then Real.sin θ₀ else 0
  have hx0_mem : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      PiLp.norm_sq_eq_of_L2]
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsub : ∀ j ∈ Finset.univ, j ∉ ({i0, i1} : Finset (Fin d)) →
        ‖x₀.ofLp j‖ ^ 2 = 0 := fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
      simp [x₀, hj0, hj1]
    rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) hsub, Finset.sum_pair h01]
    have hx0_0 : x₀.ofLp i0 = Real.cos θ₀ := by simp [x₀, i0]
    have hx0_1 : x₀.ofLp i1 = Real.sin θ₀ := by simp [x₀, i1]
    rw [hx0_0, hx0_1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ₀
  refine ⟨⟨x₀, hx0_mem⟩, ?_, ?_, ?_⟩
  · have hval : (⟨x₀, hx0_mem⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).1.ofLp
        ⟨0, by omega⟩ = Real.cos θ₀ := by simp [x₀]
    rw [hval]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_half⟩
  · have hval : (⟨x₀, hx0_mem⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).1.ofLp
        ⟨1, by omega⟩ = Real.sin θ₀ := by simp [x₀]
    rw [hval]
    exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  · have hval0 : (⟨x₀, hx0_mem⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).1.ofLp
        ⟨0, by omega⟩ = Real.cos θ₀ := by simp [x₀]
    have hval1 : (⟨x₀, hx0_mem⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).1.ofLp
        ⟨1, by omega⟩ = Real.sin θ₀ := by simp [x₀]
    rw [hval0, hval1, ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan (by linarith [Real.pi_pos]) hθ_half]
    exact ⟨hθ_gt, hθ_lt⟩

private lemma re_ofReal_mul_exp_mul_I (r φ : ℝ) :
    ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re = r * Real.cos φ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma im_ofReal_mul_exp_mul_I (r φ : ℝ) :
    ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).im = r * Real.sin φ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma rotActFun_sourceLowerBoundFun_eq_zero_of_mem_sector {d r : ℕ}
    (hd : 2 ≤ d) (hr : 2 ≤ r) {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : x ∈ sourceLowerBoundSector d r hd) (m : Fin r) :
    rotActFun (sourceLowerBoundRotations d r hd m) (sourceLowerBoundFun d r hd) x = 0 := by
  rcases hx with ⟨hx0_pos, hx1_pos, hθ_mem⟩
  let x₀ : ℝ := (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩
  let x₁ : ℝ := (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩
  let θ : ℝ := Real.arctan (x₁ / x₀)
  let R : ℝ := Real.sqrt (x₀ ^ 2 + x₁ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsq_eq : Real.sqrt (1 + (x₁ / x₀) ^ 2) = R / x₀ := by
    have hquot : 1 + (x₁ / x₀) ^ 2 = (x₀ ^ 2 + x₁ ^ 2) / x₀ ^ 2 := by
      rw [div_pow, add_div, div_self (pow_ne_zero 2 hx0_pos.ne')]
    rw [hquot, Real.sqrt_div (by positivity), Real.sqrt_sq hx0_pos.le]
  have hx₀_eq : x₀ = R * Real.cos θ := by
    rw [Real.cos_arctan, hsq_eq, one_div_div, mul_div_cancel₀ _ hR_pos.ne']
  have hx₁_eq : x₁ = R * Real.sin θ := by
    rw [Real.sin_arctan, hsq_eq, div_div_div_cancel_right₀ hx0_pos.ne',
      mul_div_cancel₀ _ hR_pos.ne']
  have hcomp_x : planeComplex hd x =
      (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [planeComplex_re, re_ofReal_mul_exp_mul_I]
      exact hx₀_eq
    · rw [planeComplex_im, im_ofReal_mul_exp_mul_I]
      exact hx₁_eq
  let ψ : ℝ := θ - 2 * Real.pi * (m : ℝ) / (r : ℝ)
  have hcomp_y :
      planeComplex hd (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x) =
        (R : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [sourceLowerBoundRotations_def, planeComplex_actSphere_stabilizerEmb_so2Rotation_inv,
      hcomp_x, mul_left_comm, ← Complex.exp_add]
    congr 2
    dsimp only [ψ]
    push_cast
    ring
  have hy₀_eq : (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x :
      EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ = R * Real.cos ψ := by
    have hre := congrArg Complex.re hcomp_y
    rwa [planeComplex_re, re_ofReal_mul_exp_mul_I] at hre
  have hy₁_eq : (actSphere (sourceLowerBoundRotations d r hd m)⁻¹ x :
      EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ = R * Real.sin ψ := by
    have him := congrArg Complex.im hcomp_y
    rwa [planeComplex_im, im_ofReal_mul_exp_mul_I] at him
  rw [rotActFun_apply, sourceLowerBoundFun_def]
  rw [ite_eq_right]
  rintro ⟨hy0_ne, hα_mem⟩
  rw [hy₀_eq] at hy0_ne
  have hcos_ne : Real.cos ψ ≠ 0 := fun hc ↦ hy0_ne (by rw [hc, mul_zero])
  let α : ℝ := Real.arctan (R * Real.sin ψ / (R * Real.cos ψ))
  have hα_Ico : α ∈ Set.Ico 0 (1 / (r : ℝ)) := by
    dsimp only [α]
    rw [← hy₀_eq, ← hy₁_eq]
    exact hα_mem
  have htan : Real.tan α = Real.sin ψ / Real.cos ψ := by
    dsimp only [α]
    rw [Real.tan_arctan, mul_div_mul_left _ _ hR_pos.ne']
  have hcos_α : Real.cos α ≠ 0 := (Real.cos_arctan_pos _).ne'
  have hsin_sub : Real.sin (ψ - α) = 0 := by
    rw [Real.sin_sub]
    have hsin_α : Real.sin α = Real.tan α * Real.cos α := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_α]
    rw [hsin_α, htan]
    field_simp [hcos_ne]
    ring
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hdiff_eq :
      (Real.pi / (r : ℝ)) * (((k : ℤ) * (r : ℤ) + 2 * (m : ℤ) : ℤ) : ℝ) = θ - α := by
    have hk' : θ - α = (k : ℝ) * Real.pi + 2 * Real.pi * (m : ℝ) / (r : ℝ) := by
      dsimp only [ψ] at hk
      linarith
    rw [hk']
    push_cast
    field_simp [hr_pos.ne']
  have hpos_diff : 0 < θ - α := by
    have : θ ∈ Set.Ioo (1 / (r : ℝ)) (Real.pi / (r : ℝ)) := hθ_mem
    linarith [this.1, hα_Ico.2]
  have hlt_diff : θ - α < Real.pi / (r : ℝ) := by
    have : θ ∈ Set.Ioo (1 / (r : ℝ)) (Real.pi / (r : ℝ)) := hθ_mem
    linarith [this.2, hα_Ico.1]
  rw [← hdiff_eq] at hpos_diff hlt_diff
  have hpi_r_pos : 0 < Real.pi / (r : ℝ) := div_pos Real.pi_pos hr_pos
  have hint_pos : 0 < (((k : ℤ) * (r : ℤ) + 2 * (m : ℤ) : ℤ) : ℝ) :=
    pos_of_mul_pos_right hpos_diff hpi_r_pos.le
  have hint_lt : (((k : ℤ) * (r : ℤ) + 2 * (m : ℤ) : ℤ) : ℝ) < 1 := by
    rwa [← lt_div_iff₀' hpi_r_pos, div_self hpi_r_pos.ne'] at hlt_diff
  have hz1 : 0 < (k : ℤ) * (r : ℤ) + 2 * (m : ℤ) := by exact_mod_cast hint_pos
  have hz2 : (k : ℤ) * (r : ℤ) + 2 * (m : ℤ) < 1 := by exact_mod_cast hint_lt
  omega

/-- Pointwise a.e. counterexample to `sourceLowerBoundFun`: for every `2 ≤ d` and `2 ≤ r`, the
sum of the rotated copies of `sourceLowerBoundFun` vanishes on a nonempty open sector of positive
spherical measure, so it is not equal to `1` $\mu$-almost everywhere. -/
theorem not_ae_sum_rotActFun_sourceLowerBoundFun_eq_one {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ¬ ∀ᵐ x ∂sphereMeasure d,
      (∑ m : Fin r,
        rotActFun (sourceLowerBoundRotations d r hd m) (sourceLowerBoundFun d r hd) x) = 1 := by
  intro hae
  have hU_pos : 0 < sphereMeasure d (sourceLowerBoundSector d r hd) :=
    (isOpen_sourceLowerBoundSector hd).measure_pos (sphereMeasure d)
      (nonempty_sourceLowerBoundSector hd hr)
  have hnot : (sphereMeasure d) {x | ¬ (∑ m : Fin r,
      rotActFun (sourceLowerBoundRotations d r hd m) (sourceLowerBoundFun d r hd) x) = 1} = 0 :=
    ae_iff.mp hae
  have hsub : sourceLowerBoundSector d r hd ⊆
      {x | ¬ (∑ m : Fin r,
        rotActFun (sourceLowerBoundRotations d r hd m) (sourceLowerBoundFun d r hd) x) = 1} :=
    fun x hx ↦ by
      have h0 : (∑ m : Fin r, rotActFun (sourceLowerBoundRotations d r hd m)
          (sourceLowerBoundFun d r hd) x) = 0 :=
        Finset.sum_eq_zero fun m _ ↦
          rotActFun_sourceLowerBoundFun_eq_zero_of_mem_sector hd hr hx m
      simp only [Set.mem_ofPred_eq, h0]
      exact zero_ne_one
  exact hU_pos.ne' (measure_mono_null hsub hnot)

/-- `sourceLowerBoundFun d r hd` belongs to $L^2(\mathbb{S}^{d-1}, \mu)$. -/
theorem memLp_sourceLowerBoundFun (d r : ℕ) (hd : 2 ≤ d) :
    MemLp (sourceLowerBoundFun d r hd) 2 (sphereMeasure d) := by
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {x | (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ ≠ 0 ∧
      Real.arctan ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ /
        (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩) ∈ Set.Ico 0 (1 / (r : ℝ))}
  have hx0 := continuous_sphereCoord (d := d) ⟨0, by omega⟩
  have hx1 := continuous_sphereCoord (d := d) ⟨1, by omega⟩
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩ ≠ 0} :=
      (isOpen_ne.preimage hx0).measurableSet
    have h2 : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.arctan ((x : EuclideanSpace ℝ (Fin d)).ofLp ⟨1, by omega⟩ /
          (x : EuclideanSpace ℝ (Fin d)).ofLp ⟨0, by omega⟩) :=
      Real.continuous_arctan.measurable.comp (hx1.measurable.div hx0.measurable)
    exact h1.inter (h2 measurableSet_Ico)
  have heq : sourceLowerBoundFun d r hd = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    rw [sourceLowerBoundFun_def]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      split_ifs with h
      · rfl
      · exact False.elim (h hx)
    · rw [Set.indicator_of_notMem hx]
      split_ifs with h
      · exact False.elim (hx h)
      · rfl
  rw [heq]
  exact memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ)
    (.inr (measure_ne_top (sphereMeasure d) S))

/-- $L^2(\mu)$ counterexample to `sourceLowerBoundFun`: for every `2 ≤ d` and `2 ≤ r`, the
$L^2(\mu)$ image of `sourceLowerBoundFun` does not have shifts summing to $1$. -/
theorem not_sum_rotActLp_sourceLowerBoundFun_eq_one {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    (∑ m : Fin r,
        rotActLp (sourceLowerBoundRotations d r hd m)
          ((memLp_sourceLowerBoundFun d r hd).toLp (sourceLowerBoundFun d r hd))) ≠
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1 := by
  intro hsum
  apply not_ae_sum_rotActFun_sourceLowerBoundFun_eq_one hd hr
  let hf := memLp_sourceLowerBoundFun d r hd
  have hf_ae : (hf.toLp (sourceLowerBoundFun d r hd) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
      sourceLowerBoundFun d r hd :=
    MemLp.coeFn_toLp hf
  have hrot_ae : ∀ m : Fin r,
      (rotActLp (sourceLowerBoundRotations d r hd m) (hf.toLp (sourceLowerBoundFun d r hd)) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
        rotActFun (sourceLowerBoundRotations d r hd m) (sourceLowerBoundFun d r hd) := fun m ↦
    (rotActLp_ae_eq (sourceLowerBoundRotations d r hd m) _).trans
      ((measurePreserving_actSphere_sphereMeasure
        (sourceLowerBoundRotations d r hd m)⁻¹).quasiMeasurePreserving.ae_eq_comp hf_ae)
  have hsum_coe := Lp.coeFn_finsetSum Finset.univ
    (fun m : Fin r ↦ rotActLp (sourceLowerBoundRotations d r hd m)
      (hf.toLp (sourceLowerBoundFun d r hd)))
  rw [hsum] at hsum_coe
  have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d)
    (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
  filter_upwards [hsum_coe, h1, ae_all_iff.mpr hrot_ae] with x hx_sum hx1 hx_rot
  have hLHS : (∑ m : Fin r,
      rotActFun (sourceLowerBoundRotations d r hd m) (sourceLowerBoundFun d r hd) x) =
      ∑ m : Fin r,
        (rotActLp (sourceLowerBoundRotations d r hd m) (hf.toLp (sourceLowerBoundFun d r hd)) :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x :=
    Finset.sum_congr rfl fun m _ ↦ (hx_rot m).symm
  rw [hLHS]
  have hx_sum' : (∑ m : Fin r,
      (rotActLp (sourceLowerBoundRotations d r hd m) (hf.toLp (sourceLowerBoundFun d r hd)) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x) =
      (ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x := by
    simpa [Finset.sum_apply] using hx_sum.symm
  rw [hx_sum', hx1]
  rfl

end EarlierDraftArctanCounterexample

/-! ### 3. Odd-Dimension `r = 4` Lower Bound (`2 ≤ ftop d 4`, `2 ≤ fmeas d 4`) -/

section OddFourLowerBound

/-- Every rotation in $\mathrm{SO}(d)$ for odd $d$ fixes at least one unit vector on
$\mathbb{S}^{d-1}$. -/
theorem exists_actSphere_eq_self_of_odd {d : ℕ} (hd : Odd d)
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, actSphere g u = u := by
  let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℝ)
  have hMMT : M * Mᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp g.2.1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hMdet : M.det = 1 := g.2.2
  have hrel : M * (1 - M)ᵀ = -(1 - M) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.mul_one, hMMT]
    abel
  have hdet_eq : (1 - M).det = -(1 - M).det := by
    have hd_mul := congrArg Matrix.det hrel
    rw [Matrix.det_mul, hMdet, one_mul, Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin,
      hd.neg_one_pow, neg_one_mul] at hd_mul
    exact hd_mul
  have hdet0 : (1 - M).det = 0 := by linarith
  obtain ⟨v, hv0, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 - M)).mpr hdet0
  have hMv : M *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw0 : w ≠ 0 := fun hw ↦ hv0 (congrArg WithLp.ofLp hw)
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnorm_pos.ne']⟩
  refine ⟨u, Subtype.ext ?_⟩
  rw [coe_actSphere, toLinearIsometryEquiv_apply]
  change WithLp.toLp 2 (M *ᵥ (‖w‖⁻¹ • v)) = ‖w‖⁻¹ • w
  rw [Matrix.mulVec_smul, hMv]
  rfl

private lemma prod_fin_split_last_two {d : ℕ} (hd3 : 3 ≤ d) (f : Fin d → ℝ) :
    ∏ i : Fin d, f i =
      (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < d - 2), f i) *
        f ⟨d - 2, by omega⟩ * f ⟨d - 1, by omega⟩ := by
  let a : Fin d := ⟨d - 2, by omega⟩
  let b : Fin d := ⟨d - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  have hpart : (Finset.univ : Finset (Fin d)) =
      insert a (insert b (Finset.univ.filter (fun i : Fin d ↦ i.val < d - 2))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hi : i.val < d - 2
    · exact Or.inr (Or.inr hi)
    · have : i.val = d - 2 ∨ i.val = d - 1 := by omega
      rcases this with h2 | h1
      · exact Or.inl (Fin.ext h2)
      · exact Or.inr (Or.inl (Fin.ext h1))
  have ha_not : a ∉ insert b (Finset.univ.filter (fun i : Fin d ↦ i.val < d - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨hab, by dsimp [a]; omega⟩
  have hb_not : b ∉ Finset.univ.filter (fun i : Fin d ↦ i.val < d - 2) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [b]; omega
  conv_lhs => rw [hpart, Finset.prod_insert ha_not, Finset.prod_insert hb_not]
  ring

private lemma card_fin_lt_sub_two {d : ℕ} (hd3 : 3 ≤ d) :
    (Finset.univ.filter (fun i : Fin d ↦ i.val < d - 2)).card = d - 2 := by
  let f : Fin (d - 2) → Fin d := fun k ↦ ⟨k.val, by omega⟩
  have h := Finset.card_bij (fun k _ ↦ f k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f]⟩)
    (fun a _ b _ heq ↦ Fin.ext (by simpa [f] using congrArg Fin.val heq))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simpa only [Finset.card_univ, Fintype.card_fin] using h.symm

/-- Explicit $(4 - 1)$-tuple $(\gamma_2, \gamma_3, \gamma_4) \in \mathrm{SO}(d)^3$ for odd $d \ge 3$
given by the diagonal involutions $D((-1)^{d-2}, -1, 1)$, $D((-1)^{d-2}, 1, -1)$, and
$D(1^{d-2}, -1, -1)$ summing to $-I_d$. -/
def oddFourTupleTail {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) :
    Fin (4 - 1) → Matrix.specialOrthogonalGroup (Fin d) ℝ := fun k ↦
  let hdiag : ∀ (s : Fin d → ℝ), (∀ i, s i = 1 ∨ s i = -1) → (∏ i : Fin d, s i = 1) →
      Matrix.diagonal s ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := fun s hs hprod ↦ by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · have hstar : star (Matrix.diagonal s) = Matrix.diagonal s := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j
        by_cases hij : i = j
        · subst hij; rfl
        · simp [hij, Ne.symm hij]
      rw [hstar, Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij
        rcases hs i with hi | hi <;> simp [hi]
      · rfl
    · rw [Matrix.det_diagonal, hprod]
  let heven : Even (d - 2 + 1) := by
    obtain ⟨m, rfl⟩ := hd_odd
    refine ⟨m, ?_⟩
    omega
  match k with
  | 0 => ⟨Matrix.diagonal (fun i ↦ if i.val = d - 1 then 1 else -1),
      hdiag _
        (fun i ↦ by split_ifs <;> simp)
        (by
          rw [prod_fin_split_last_two hd3]
          have hlt : ∀ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < d - 2),
              (if i.val = d - 1 then (1 : ℝ) else -1) = -1 := fun i hi ↦ by
            have : i.val < d - 2 := (Finset.mem_filter.mp hi).2
            rw [ite_eq_right (by omega)]
          rw [Finset.prod_congr rfl hlt, Finset.prod_const, card_fin_lt_sub_two hd3]
          have ha : (if (⟨d - 2, by omega⟩ : Fin d).val = d - 1 then (1 : ℝ) else -1) = -1 :=
            ite_eq_right (by dsimp; omega)
          have hb : (if (⟨d - 1, by omega⟩ : Fin d).val = d - 1 then (1 : ℝ) else -1) = 1 :=
            ite_eq_left rfl
          rw [ha, hb, mul_one, ← pow_succ, heven.neg_one_pow])⟩
  | 1 => ⟨Matrix.diagonal (fun i ↦ if i.val = d - 2 then 1 else -1),
      hdiag _
        (fun i ↦ by split_ifs <;> simp)
        (by
          rw [prod_fin_split_last_two hd3]
          have hlt : ∀ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < d - 2),
              (if i.val = d - 2 then (1 : ℝ) else -1) = -1 := fun i hi ↦ by
            have : i.val < d - 2 := (Finset.mem_filter.mp hi).2
            rw [ite_eq_right (by omega)]
          rw [Finset.prod_congr rfl hlt, Finset.prod_const, card_fin_lt_sub_two hd3]
          have ha : (if (⟨d - 2, by omega⟩ : Fin d).val = d - 2 then (1 : ℝ) else -1) = 1 :=
            ite_eq_left rfl
          have hb : (if (⟨d - 1, by omega⟩ : Fin d).val = d - 2 then (1 : ℝ) else -1) = -1 :=
            ite_eq_right (by dsimp; omega)
          rw [ha, hb, mul_one, ← pow_succ, heven.neg_one_pow])⟩
  | 2 => ⟨Matrix.diagonal (fun i ↦ if i.val < d - 2 then 1 else -1),
      hdiag _
        (fun i ↦ by split_ifs <;> simp)
        (by
          rw [prod_fin_split_last_two hd3]
          have hlt : ∀ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < d - 2),
              (if i.val < d - 2 then (1 : ℝ) else -1) = 1 := fun i hi ↦
            ite_eq_left (Finset.mem_filter.mp hi).2
          rw [Finset.prod_congr rfl hlt, Finset.prod_const, one_pow, one_mul]
          have ha : (if (⟨d - 2, by omega⟩ : Fin d).val < d - 2 then (1 : ℝ) else -1) = -1 :=
            ite_eq_right (by dsimp; omega)
          have hb : (if (⟨d - 1, by omega⟩ : Fin d).val < d - 2 then (1 : ℝ) else -1) = -1 :=
            ite_eq_right (by dsimp; omega)
          rw [ha, hb]; norm_num)⟩

/-- Underlying matrix of `oddFourTupleTail hd_odd hd3 0`. -/
@[simp, grind =]
theorem coe_oddFourTupleTail_zero {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) :
    (oddFourTupleTail hd_odd hd3 0 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun i ↦ if i.val = d - 1 then 1 else -1) := rfl

/-- Underlying matrix of `oddFourTupleTail hd_odd hd3 1`. -/
@[simp, grind =]
theorem coe_oddFourTupleTail_one {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) :
    (oddFourTupleTail hd_odd hd3 1 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun i ↦ if i.val = d - 2 then 1 else -1) := rfl

/-- Underlying matrix of `oddFourTupleTail hd_odd hd3 2`. -/
@[simp, grind =]
theorem coe_oddFourTupleTail_two {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) :
    (oddFourTupleTail hd_odd hd3 2 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun i ↦ if i.val < d - 2 then 1 else -1) := rfl

/-- Matrix sum of the three tail rotations in `oddFourTupleTail hd_odd hd3` equals `-1`. -/
theorem oddFourTupleTail_sum_eq_neg_one {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) :
    (oddFourTupleTail hd_odd hd3 0 : Matrix (Fin d) (Fin d) ℝ) +
      (oddFourTupleTail hd_odd hd3 1 : Matrix (Fin d) (Fin d) ℝ) +
      (oddFourTupleTail hd_odd hd3 2 : Matrix (Fin d) (Fin d) ℝ) = -1 := by
  rw [coe_oddFourTupleTail_zero, coe_oddFourTupleTail_one, coe_oddFourTupleTail_two]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    have hi_lt : i.val < d := i.isLt
    by_cases hi2 : i.val < d - 2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi2]
      norm_num
    · by_cases hi2eq : i.val = d - 2
      · rw [ite_eq_right (by omega), ite_eq_left hi2eq, ite_eq_right hi2]
        norm_num
      · have hi1eq : i.val = d - 1 := by omega
        rw [ite_eq_left hi1eq, ite_eq_right hi2eq, ite_eq_right hi2]
        norm_num
  · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij, ite_eq_right hij]
    norm_num

/-- For odd $d \ge 3$, the entire $1$-section $\mathcal{D}_{d,4}(\gamma_2, \gamma_3, \gamma_4)$
determined by `oddFourTupleTail hd_odd hd3` is all of $\mathrm{SO}(d)^1$. -/
theorem divisibilitySection_odd_four_eq_univ {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) :
    divisibilitySection d 4 (by omega : 1 ≤ 4) (oddFourTupleTail hd_odd hd3) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro γ₁
  rw [mem_divisibilitySection_iff]
  let h1 : 1 ≤ 4 := by omega
  let Γ : Fin 4 → Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    joinTuple h1 (γ₁, oddFourTupleTail hd_odd hd3)
  obtain ⟨u, hu⟩ := exists_actSphere_eq_self_of_odd hd_odd (γ₁ 0)
  let gC : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
    ⟨fun x ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫_ℝ, by fun_prop⟩
  let fC : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
    (1 / 4 : ℝ) • 1 + (1 / 4 : ℝ) • gC
  have hg_rot (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      rotActFun g gC x =
        ⟪(actSphere g u : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    rw [rotActFun_apply]
    change ⟪(u : EuclideanSpace ℝ (Fin d)), (actSphere g⁻¹ x : EuclideanSpace ℝ (Fin d))⟫_ℝ = _
    rw [← inner_actSphere g u (actSphere g⁻¹ x), actSphere_actSphere_inv]
  have hsum_g (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (∑ s : Fin 4, rotActFun (Γ s) gC x) = 0 := by
    rw [Fin.sum_univ_four]
    have h0 : Γ 0 = γ₁ 0 := joinTuple_apply_of_lt h1 _ _ (by decide)
    have h1' : Γ 1 = oddFourTupleTail hd_odd hd3 0 := joinTuple_apply_of_le h1 _ _ (by decide)
    have h2 : Γ 2 = oddFourTupleTail hd_odd hd3 1 := joinTuple_apply_of_le h1 _ _ (by decide)
    have h3 : Γ 3 = oddFourTupleTail hd_odd hd3 2 := joinTuple_apply_of_le h1 _ _ (by decide)
    rw [h0, h1', h2, h3, hg_rot, hg_rot, hg_rot, hg_rot, hu]
    have hsum_tail :
        ⟪(actSphere (oddFourTupleTail hd_odd hd3 0) u : EuclideanSpace ℝ (Fin d)),
            (x : EuclideanSpace ℝ (Fin d))⟫_ℝ +
          ⟪(actSphere (oddFourTupleTail hd_odd hd3 1) u : EuclideanSpace ℝ (Fin d)),
            (x : EuclideanSpace ℝ (Fin d))⟫_ℝ +
          ⟪(actSphere (oddFourTupleTail hd_odd hd3 2) u : EuclideanSpace ℝ (Fin d)),
            (x : EuclideanSpace ℝ (Fin d))⟫_ℝ =
          -⟪(u : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      rw [← inner_add_left, ← inner_add_left]
      have hvec :
          (actSphere (oddFourTupleTail hd_odd hd3 0) u : EuclideanSpace ℝ (Fin d)) +
            (actSphere (oddFourTupleTail hd_odd hd3 1) u : EuclideanSpace ℝ (Fin d)) +
            (actSphere (oddFourTupleTail hd_odd hd3 2) u : EuclideanSpace ℝ (Fin d)) =
            -(u : EuclideanSpace ℝ (Fin d)) := by
        apply WithLp.ofLp_injective 2
        simp only [coe_actSphere, toLinearIsometryEquiv_apply, WithLp.ofLp_add, WithLp.ofLp_neg]
        rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, oddFourTupleTail_sum_eq_neg_one hd_odd hd3,
          Matrix.neg_mulVec, Matrix.one_mulVec]
      rw [hvec, inner_neg_left]
    linarith [hsum_tail]
  have hsum_f (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (∑ s : Fin 4, rotActFun (Γ s) fC x) = 1 := by
    have hterm (s : Fin 4) :
        rotActFun (Γ s) fC x = (1 / 4 : ℝ) + (1 / 4 : ℝ) * rotActFun (Γ s) gC x := by
      simp [fC, rotActFun_apply]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_g x, mul_zero, add_zero]
    norm_num
  refine (isFractionallyDivisible_iff_exists_ae_sum_eq_one_lp Γ).mpr
    ⟨ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC, ?_, ?_⟩
  · have hl : (∑ s : Fin 4, rotActLp (Γ s) (ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC)) =
        ContinuousMap.toLp 2 (sphereMeasure d) ℝ
          (∑ s : Fin 4, ⟨rotActFun (Γ s) fC, continuous_rotActFun (Γ s) fC.continuous⟩) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ rotActLp_continuousMapToLp (Γ s) fC
    rw [hl]
    congr 1
    ext x
    simpa using hsum_f x
  · let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      {x | fC x ≠ 1 / ((4 : ℕ) : ℝ)}
    have hUo : IsOpen U := isOpen_ne.preimage fC.continuous
    have hu_mem : u ∈ U := by
      have hgu : gC u = 1 := by
        change ⟪(u : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]
      have hfu : fC u = (1 / 4 : ℝ) + (1 / 4 : ℝ) * gC u := by simp [fC]
      simp only [U, Set.mem_ofPred_eq, hfu, hgu]
      norm_num
    have hUpos : 0 < sphereMeasure d U := hUo.measure_pos (sphereMeasure d) ⟨u, hu_mem⟩
    have hcongr : sphereMeasure d U =
        sphereMeasure d
          {x | (ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x ≠ 1 / ((4 : ℕ) : ℝ)} := by
      refine measure_congr ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d) fC] with x hx
      change (fC x ≠ 1 / ((4 : ℕ) : ℝ)) ↔
        ((ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x ≠ 1 / ((4 : ℕ) : ℝ))
      rw [hx]
    rwa [← hcongr]

/-- Topological odd-dimension $r = 4$ lower bound: for every odd `d` with `3 ≤ d`,
$2 \le f^{\mathrm{top}}(d, 4)$. -/
theorem two_le_ftop_four {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) : 2 ≤ ftop d 4 := by
  have hd2 : 2 ≤ d := by omega
  rw [le_ftop_iff (exists_meagre_section_tuple hd2 (by decide : 2 ≤ 4))]
  intro ℓ hℓ hsec
  by_contra! hlt
  have h01 : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases h01 with rfl | rfl
  · have hm := hsec (joinTuple (by omega : 1 ≤ 4) (fun _ ↦ 1, oddFourTupleTail hd_odd hd3))
    have hfrac : IsFractionallyDivisible d 4
        (joinTuple (by omega : 1 ≤ 4) (fun _ ↦ 1, oddFourTupleTail hd_odd hd3)) := by
      rw [← mem_divisibilitySection_iff (by omega : 1 ≤ 4) (oddFourTupleTail hd_odd hd3)
        (fun _ ↦ 1), divisibilitySection_odd_four_eq_univ hd_odd hd3]
      exact Set.mem_univ _
    have huniv : divisibilitySection d 4 hℓ
        (joinTuple (by omega : 1 ≤ 4) (fun _ ↦ 1, oddFourTupleTail hd_odd hd3)) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        have hj : joinTuple hℓ (x, joinTuple (by omega : 1 ≤ 4)
            (fun _ ↦ 1, oddFourTupleTail hd_odd hd3)) =
            joinTuple (by omega : 1 ≤ 4) (fun _ ↦ 1, oddFourTupleTail hd_odd hd3) :=
          funext fun i ↦ joinTuple_apply_of_le hℓ x _ i.1.zero_le
        rwa [mem_divisibilitySection_iff, hj]
    exact not_isMeagre_univ_soProd d 0 (huniv ▸ hm)
  · have hm := hsec (oddFourTupleTail hd_odd hd3)
    rw [divisibilitySection_odd_four_eq_univ hd_odd hd3] at hm
    exact not_isMeagre_univ_soProd d 1 hm

/-- Haar-measure odd-dimension $r = 4$ lower bound: for every odd `d` with `3 ≤ d`,
$2 \le f^{\mathrm{Haar}}(d, 4)$. -/
theorem two_le_fmeas_four {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) : 2 ≤ fmeas d 4 := by
  have hd2 : 2 ≤ d := by omega
  rw [le_fmeas_iff (exists_null_section_tuple hd2 (by decide : 2 ≤ 4))]
  intro ℓ hℓ hsec
  by_contra! hlt
  have h01 : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases h01 with rfl | rfl
  · have hn := hsec (joinTuple (by omega : 1 ≤ 4) (fun _ ↦ 1, oddFourTupleTail hd_odd hd3))
    have hfrac : IsFractionallyDivisible d 4
        (joinTuple (by omega : 1 ≤ 4) (fun _ ↦ 1, oddFourTupleTail hd_odd hd3)) := by
      rw [← mem_divisibilitySection_iff (by omega : 1 ≤ 4) (oddFourTupleTail hd_odd hd3)
        (fun _ ↦ 1), divisibilitySection_odd_four_eq_univ hd_odd hd3]
      exact Set.mem_univ _
    have huniv : divisibilitySection d 4 hℓ
        (joinTuple (by omega : 1 ≤ 4) (fun _ ↦ 1, oddFourTupleTail hd_odd hd3)) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        have hj : joinTuple hℓ (x, joinTuple (by omega : 1 ≤ 4)
            (fun _ ↦ 1, oddFourTupleTail hd_odd hd3)) =
            joinTuple (by omega : 1 ≤ 4) (fun _ ↦ 1, oddFourTupleTail hd_odd hd3) :=
          funext fun i ↦ joinTuple_apply_of_le hℓ x _ i.1.zero_le
        rwa [mem_divisibilitySection_iff, hj]
    rw [huniv, measure_univ] at hn
    exact one_ne_zero hn
  · have hn := hsec (oddFourTupleTail hd_odd hd3)
    rw [divisibilitySection_odd_four_eq_univ hd_odd hd3, measure_univ] at hn
    exact one_ne_zero hn

end OddFourLowerBound

/-! ### 4. Exact Threshold Values (Section 1) -/

section ExactThresholdValues

/-- Exact topological threshold in dimension $d = 2$: $f^{\mathrm{top}}(2, r) = 1$ for every
`2 ≤ r`. -/
theorem ftop_fin_two_eq_one {r : ℕ} (hr : 2 ≤ r) : ftop 2 r = 1 :=
  le_antisymm (by simpa using ftop_le (d := 2) le_rfl hr) (one_le_ftop le_rfl hr)

/-- Exact Haar-measure threshold in dimension $d = 2$: $f^{\mathrm{Haar}}(2, r) = 1$ for every
`2 ≤ r`. -/
theorem fmeas_fin_two_eq_one {r : ℕ} (hr : 2 ≤ r) : fmeas 2 r = 1 :=
  le_antisymm (by simpa using fmeas_le (d := 2) le_rfl hr) (one_le_fmeas le_rfl hr)

/-- Exact topological threshold for $r = 3$: $f^{\mathrm{top}}(d, 3) = 1$ for every `2 ≤ d`. -/
theorem ftop_fin_three_eq_one {d : ℕ} (hd : 2 ≤ d) : ftop d 3 = 1 := by
  have hle : ftop d 3 ≤ 1 := by
    have h := ftop_le hd (r := 3) (by decide : 2 ≤ 3)
    split_ifs at h with h2 <;> simpa using h
  exact le_antisymm hle (one_le_ftop hd (by decide : 2 ≤ 3))

/-- Exact Haar-measure threshold for $r = 3$: $f^{\mathrm{Haar}}(d, 3) = 1$ for every `2 ≤ d`. -/
theorem fmeas_fin_three_eq_one {d : ℕ} (hd : 2 ≤ d) : fmeas d 3 = 1 := by
  have hle : fmeas d 3 ≤ 1 := by
    have h := fmeas_le hd (r := 3) (by decide : 2 ≤ 3)
    split_ifs at h with h2 <;> simpa using h
  exact le_antisymm hle (one_le_fmeas hd (by decide : 2 ≤ 3))

/-- Exact topological threshold for $r = 4$ in odd dimensions: $f^{\mathrm{top}}(d, 4) = 2$ for
every odd `d` with `3 ≤ d`. -/
theorem ftop_four_eq_two_of_odd {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) : ftop d 4 = 2 := by
  have hle : ftop d 4 ≤ 2 := by
    have h := ftop_le (by omega : 2 ≤ d) (by decide : 2 ≤ 4)
    have hne : d ≠ 2 := by omega
    simpa [hne] using h
  exact le_antisymm hle (two_le_ftop_four hd_odd hd3)

/-- Exact Haar-measure threshold for $r = 4$ in odd dimensions: $f^{\mathrm{Haar}}(d, 4) = 2$ for
every odd `d` with `3 ≤ d`. -/
theorem fmeas_four_eq_two_of_odd {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) : fmeas d 4 = 2 := by
  have hle : fmeas d 4 ≤ 2 := by
    have h := fmeas_le (by omega : 2 ≤ d) (by decide : 2 ≤ 4)
    have hne : d ≠ 2 := by omega
    simpa [hne] using h
  exact le_antisymm hle (two_le_fmeas_four hd_odd hd3)

end ExactThresholdValues

end Papers.arxiv_2501_13522

end
