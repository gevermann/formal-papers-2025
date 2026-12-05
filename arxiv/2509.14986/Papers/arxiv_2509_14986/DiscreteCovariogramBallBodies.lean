module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Eduardo Lucas,
   Javier Martín Goñi, "A discrete approach to Zhang's projection inequality",
   arXiv:2509.14986 (v1), https://arxiv.org/abs/2509.14986v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.LatticeBrunnMinkowski.Basic
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.IsotropicConvex.BallBody
public import PaperLib.Geometry.IsotropicConvex.Berwald.Basic

import PaperLib.Geometry.Convex.LatticeBrunnMinkowski.DiscreteBerwald
import PaperLib.Geometry.IsotropicConvex.Berwald.HarmonicMean
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Ball Bodies of the Discrete Covariogram

Formalization of the first half of Section 6 (`sec:BallBodies`, L1410–1590) of Alonso-Gutiérrez,
Lucas, and Martín Goñi, *A discrete approach to Zhang's projection inequality* (`arXiv:2509.14986`,
v1), studying $\tilde{g}_K(x) = G_n(K \cap (x + K))$ and its Keith Ball bodies $K_p(\tilde{g}_K)$
and $K_p(\tilde{g}_{K + C_n})$ on `EuclideanSpace ℝ (Fin n)`. Continued in
`Papers.arxiv_2509_14986.DiscreteCovariogramInclusion`.

## Source correspondence (`arXiv:2509.14986`, v1)

- `\eqref{eq:tilegAndCharacteristicFunctions}`: `discreteCovariogram_eq_sum_indicator`
- `\eqref{eq:BallBodiesCharacteristicFunctions}`: `ballBody_indicator_convex_compact`
- `\label{rmk:OnePoint}`: `discreteCovariogram_eq_indicator_neg_of_inter_int_eq_zero`,
  `ballBody_discreteCovariogram_eq_neg_of_inter_int_eq_zero`
- `\eqref{eq:inclusionBallBodiesDiscreteCovariogram}`:
  `ballBody_discreteCovariogram_subset_add_cube`
- `\label{prop:ConvexityBallBodies}` & Remark (L1561–1572):
  `convexHull_ballBody_discreteCovariogram_subset`,
  `not_ballBody_add_cube_subset_smul_convexHull_remarkTriangle`,
  `remark_reverse_inclusion_e2_counterexample`
- `\label{lem:Volume K_n(gK)}`: `lintegral_ballBody_discreteCovariogram_of_homogeneous`,
  `integral_ballBody_discreteCovariogram_of_homogeneous`, `volume_real_ballBody_discreteCovariogram`

## Formalization Notes

In the remark after `prop:ConvexityBallBodies` (`arXiv:2509.14986` v1, L1561–1572), the text tests
$K = \mathrm{conv}\{(0,0), (1/2, 1), (1/2, -1)\}$ along $e_2$ instead of $e_1$, writing
$-K \subseteq \{x : \langle x, e_2 \rangle \le 0\}$. Actually $(-1/2, 1) \in -K$ satisfies
$\langle (-1/2, 1), e_2 \rangle = 1 > 0$ (`remark_reverse_inclusion_e2_counterexample`), while
testing along $e_1$ proves the intended non-inclusion
(`not_ballBody_add_cube_subset_smul_convexHull_remarkTriangle`).
-/

public section

namespace Papers.arxiv_2509_14986

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise Topology

/-! ### Private shared analytic and lattice helpers -/

private lemma integrableOn_Ioc_mul_rpow_sub_one {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ ↦ p * t ^ (p - 1)) (Ioc 0 R) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
    (intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith))).const_mul p

private lemma integral_Ioc_mul_rpow_sub_one {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    ∫ t in Ioc (0 : ℝ) R, p * t ^ (p - 1) = R ^ p := by
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero,
    mul_div_cancel₀ _ hp.ne']

private lemma lintegral_Ioc_mul_rpow_sub_one' {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (p * t ^ (p - 1)) = ENNReal.ofReal (R ^ p) := by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioc_mul_rpow_sub_one hp hR)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
      mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)), integral_Ioc_mul_rpow_sub_one hp hR]

private lemma nontrivial_euclideanSpace_of_neZero (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦
      v ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) h; simp at this⟩⟩

private lemma rpow_one_div_pow_nat {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / (n : ℝ))) ^ n = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)), Real.rpow_one]

private lemma isBounded_add_cube {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAb : Bornology.IsBounded A) : Bornology.IsBounded (A + Convex.openSymmUnitCube n) :=
  hAb.add (Convex.isBounded_openSymmUnitCube n)
private lemma zero_mem_add_cube {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (h0A : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ A + Convex.openSymmUnitCube n :=
  ⟨0, h0A, 0, Convex.zero_mem_openSymmUnitCube n, add_zero 0⟩
private lemma cast_latticePointCount_pos {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAb : Bornology.IsBounded A) (h0A : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) :
    (0 : ℝ) < Convex.latticePointCount n A :=
  Nat.cast_pos.mpr ((Convex.latticePointCount_pos_iff hAb).mpr ⟨0, by simpa using h0A⟩)
private lemma mul_rpow_sub_one_nonneg {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    0 ≤ p * r ^ (p - 1) := mul_nonneg hp.le (Real.rpow_nonneg hr _)

/-! ### 1. Discrete Covariogram and Basic Properties -/

section DiscreteCovariogramBasic

/-- The discrete covariogram $\tilde{g}_A(x) = G_n(A \cap (x + A))$ of $A \subseteq \mathbb{R}^n$,
defined via `Convex.latticePointCount`. -/
noncomputable def discreteCovariogram (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (Convex.latticePointCount n (A ∩ (x +ᵥ A)) : ℝ)

/-- Definitional unfolding of `discreteCovariogram`. -/
theorem discreteCovariogram_def (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    discreteCovariogram n A x = (Convex.latticePointCount n (A ∩ (x +ᵥ A)) : ℝ) := by rfl

/-- The discrete covariogram is everywhere nonnegative. -/
theorem discreteCovariogram_nonneg (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ discreteCovariogram n A x := Nat.cast_nonneg _

/-- Evaluation at the origin: $\tilde{g}_A(0) = G_n(A)$. -/
@[simp] theorem discreteCovariogram_zero (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    discreteCovariogram n A 0 = (Convex.latticePointCount n A : ℝ) := by
  simp [discreteCovariogram_def]

variable {n : ℕ} {A K : Set (EuclideanSpace ℝ (Fin n))}

private lemma one_le_discreteCovariogram_iff {x : EuclideanSpace ℝ (Fin n)} :
    1 ≤ discreteCovariogram n A x ↔ 0 < Convex.latticePointCount n (A ∩ (x +ᵥ A)) := by
  rw [discreteCovariogram_def, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Nat.cast_le,
    Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- For a bounded set $A$ containing $0$, $G_n(A) > 0$. -/
theorem latticePointCount_pos_of_zero_mem (hAb : Bornology.IsBounded A)
    (h0A : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) : 0 < Convex.latticePointCount n A :=
  (Convex.latticePointCount_pos_iff hAb).mpr ⟨0, by simpa using h0A⟩

/-- For a bounded set $A$ containing $0$, $\tilde{g}_A(0) > 0$. -/
theorem discreteCovariogram_zero_pos (hAb : Bornology.IsBounded A)
    (h0A : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) : 0 < discreteCovariogram n A 0 := by
  rw [discreteCovariogram_zero]; exact cast_latticePointCount_pos hAb h0A

/-- Pointwise upper bound $\tilde{g}_A(x) \le \tilde{g}_A(0)$ for any bounded set $A$. -/
theorem discreteCovariogram_le_zero (hAb : Bornology.IsBounded A) (x : EuclideanSpace ℝ (Fin n)) :
    discreteCovariogram n A x ≤ discreteCovariogram n A 0 := by
  rw [discreteCovariogram_def, discreteCovariogram_zero]
  exact Nat.cast_le.mpr (Convex.latticePointCount_mono inter_subset_left hAb)

/-- Indicator-sum identity $\tilde{g}_A(x) = \sum_{z \in \mathbb{Z}^n \cap A} \mathbf{1}_{z - A}(x)$
(`\eqref{eq:tilegAndCharacteristicFunctions}`). -/
theorem discreteCovariogram_eq_sum_indicator
    (hfin : (Convex.intVecToEuclidean n ⁻¹' A).Finite) (x : EuclideanSpace ℝ (Fin n)) :
    discreteCovariogram n A x =
      ∑ z ∈ hfin.toFinset,
        (Convex.intVecToEuclidean n z +ᵥ (-A)).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  have hfin_i := hfin.subset (preimage_mono (inter_subset_left (t := x +ᵥ A)))
  have hfilter : hfin_i.toFinset =
      hfin.toFinset.filter fun z ↦ x ∈ Convex.intVecToEuclidean n z +ᵥ (-A) := by
    ext z; simp only [Set.Finite.mem_toFinset, mem_preimage, mem_inter_iff, Finset.mem_filter,
      mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg]
    exact and_congr_right fun _ ↦ by
      rw [show -(-Convex.intVecToEuclidean n z + x) = -x + Convex.intVecToEuclidean n z by abel]
  rw [discreteCovariogram_def, Convex.latticePointCount_def,
    Set.ncard_eq_toFinset_card _ hfin_i, hfilter, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    by_cases hx : x ∈ Convex.intVecToEuclidean n z +ᵥ (-A) <;> simp [hx]

/-- For a bounded measurable set $A \subseteq \mathbb{R}^n$, $\tilde{g}_A$ is Borel measurable. -/
theorem measurable_discreteCovariogram (hAb : Bornology.IsBounded A) (hAm : MeasurableSet A) :
    Measurable (discreteCovariogram n A) := by
  rw [funext (discreteCovariogram_eq_sum_indicator
    (Convex.finite_preimage_intVecToEuclidean_of_isBounded hAb))]
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator (hAm.neg.const_vadd _)

/-- For bounded measurable $A \subseteq \mathbb{R}^n$, $\tilde{g}_A$ is Lebesgue integrable. -/
theorem integrable_discreteCovariogram (hAb : Bornology.IsBounded A) (hAm : MeasurableSet A) :
    Integrable (discreteCovariogram n A) volume := by
  rw [funext (discreteCovariogram_eq_sum_indicator
    (Convex.finite_preimage_intVecToEuclidean_of_isBounded hAb))]
  exact integrable_finsetSum _ fun _ _ ↦
    (integrableOn_const (hAb.neg.vadd _).measure_lt_top.ne).integrable_indicator
      (hAm.neg.const_vadd _)

/-- Total integral identity $\int_{\mathbb{R}^n} \tilde{g}_A(x)\,dx = G_n(A)\,\mathrm{vol}_n(A)$. -/
theorem integral_discreteCovariogram (hAb : Bornology.IsBounded A) (hAm : MeasurableSet A) :
    ∫ x, discreteCovariogram n A x = (Convex.latticePointCount n A : ℝ) * volume.real A := by
  have hfin := Convex.finite_preimage_intVecToEuclidean_of_isBounded hAb
  rw [funext (discreteCovariogram_eq_sum_indicator hfin), integral_finsetSum _ fun _ _ ↦
    (integrableOn_const (hAb.neg.vadd _).measure_lt_top.ne).integrable_indicator
      (hAm.neg.const_vadd _)]
  calc ∑ z ∈ hfin.toFinset,
        ∫ x, (Convex.intVecToEuclidean n z +ᵥ (-A)).indicator (fun _ ↦ (1 : ℝ)) x
      = ∑ _z ∈ hfin.toFinset, volume.real A := Finset.sum_congr rfl fun _ _ ↦ by
        rw [integral_indicator (hAm.neg.const_vadd _), setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, measure_vadd, ← measureReal_def, Convex.volumeReal_neg]
    _ = (Convex.latticePointCount n A : ℝ) * volume.real A := by
        simp [Convex.latticePointCount_def, Set.ncard_eq_toFinset_card _ hfin]

/-- Pointwise monotonicity $\tilde{g}_A(x) \le \tilde{g}_{A + C_n}(x)$ for any bounded set $A$. -/
theorem discreteCovariogram_le_add_openSymmUnitCube (hAb : Bornology.IsBounded A)
    (x : EuclideanSpace ℝ (Fin n)) :
    discreteCovariogram n A x ≤ discreteCovariogram n (A + Convex.openSymmUnitCube n) x := by
  have hA_sub : A ⊆ A + Convex.openSymmUnitCube n := fun a ha ↦
    ⟨a, ha, 0, Convex.zero_mem_openSymmUnitCube n, add_zero a⟩
  exact Nat.cast_le.mpr (Convex.latticePointCount_mono
    (inter_subset_inter hA_sub (vadd_set_mono hA_sub))
    ((isBounded_add_cube hAb).subset inter_subset_left))

private lemma inter_vadd_smul_subset_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hSc : Convex ℝ S) (x : E) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    S ∩ (r₂ • x +ᵥ S) ⊆ S ∩ (r₁ • x +ᵥ S) := by
  rintro y ⟨hyS, hy2⟩; refine ⟨hyS, h12.eq_or_lt.elim (fun h ↦ h ▸ hy2) fun hlt ↦ ?_⟩
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hy2 ⊢
  have hcomb := hSc hyS hy2 (sub_nonneg.mpr ((div_le_one hr₂).mpr h12))
    (div_nonneg hr₁ hr₂.le) (sub_add_cancel 1 (r₁ / r₂))
  rwa [show (1 - r₁ / r₂) • y + (r₁ / r₂) • (-(r₂ • x) + y) = -(r₁ • x) + y by
    rw [smul_add, smul_neg, smul_smul, div_mul_cancel₀ r₁ hr₂.ne']; module] at hcomb

/-- For bounded convex $A \subseteq \mathbb{R}^n$, $r \mapsto \tilde{g}_A(r x)$ is antitone on
$[0, \infty)$. -/
theorem antitoneOn_discreteCovariogram_ray (hAc : Convex ℝ A) (hAb : Bornology.IsBounded A)
    (x : EuclideanSpace ℝ (Fin n)) :
    AntitoneOn (fun r : ℝ ↦ discreteCovariogram n A (r • x)) (Ici 0) := fun _ hr₁ _ _ h12 ↦
  Nat.cast_le.mpr (Convex.latticePointCount_mono
    (inter_vadd_smul_subset_of_convex hAc x hr₁ h12) (hAb.subset inter_subset_left))

/-- For a bounded set $A$, the support of $\tilde{g}_A$ is bounded. -/
theorem isBounded_support_discreteCovariogram (hAb : Bornology.IsBounded A) :
    Bornology.IsBounded (Function.support (discreteCovariogram n A)) := by
  obtain ⟨R, hR⟩ := hAb.exists_norm_le
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 2 * R)).subset
    fun x hx ↦ ?_
  rw [Function.mem_support, ne_eq, discreteCovariogram_def, Nat.cast_eq_zero] at hx
  obtain ⟨z, hzA, a, haA, hza⟩ :=
    (Convex.latticePointCount_pos_iff (hAb.subset inter_subset_left)).mp (Nat.pos_of_ne_zero hx)
  rw [mem_closedBall_zero_iff, eq_sub_of_add_eq hza]
  exact (norm_sub_le _ _).trans (by linarith [hR _ hzA, hR _ haA])

/-- On every nonzero ray $x \ne 0$, $I_p(\tilde{g}_A, x) < \infty$ for bounded $A$ and $p > 0$. -/
theorem ballBodyIntegral_discreteCovariogram_lt_top (hAb : Bornology.IsBounded A)
    {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Convex.ballBodyIntegral p (discreteCovariogram n A) x < ⊤ := by
  set g := discreteCovariogram n A
  obtain ⟨D, hD_pos, hD⟩ := (isBounded_support_discreteCovariogram hAb).exists_pos_norm_le
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx; set R : ℝ := D / ‖x‖
  have hcut : Convex.ballBodyIntegral p g x ≤
      ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal (g 0) * ENNReal.ofReal (p * r ^ (p - 1)) := by
    rw [Convex.ballBodyIntegral_def, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun r ↦ ?_
    by_cases hr : 0 < r
    · by_cases hle : r ≤ R
      · rw [indicator_of_mem (mem_Ioi.mpr hr), indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr, hle⟩),
          ← ENNReal.ofReal_mul (discreteCovariogram_nonneg n A 0), mul_comm (g 0)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (discreteCovariogram_le_zero hAb (r • x)) (mul_rpow_sub_one_nonneg hp hr.le))
      · have hzero : g (r • x) = 0 := by
          by_contra hne; have hnorm := hD (r • x) hne
          rw [norm_smul, Real.norm_of_nonneg hr.le] at hnorm
          linarith [(div_lt_iff₀ hxn).mp (not_le.mp hle)]
        rw [indicator_of_mem (mem_Ioi.mpr hr),
          indicator_of_notMem (show r ∉ Ioc 0 R from fun h ↦ hle h.2), hzero, mul_zero,
          ENNReal.ofReal_zero]
    · simp [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 R from fun h ↦ hr h.1)]
  refine hcut.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioc_mul_rpow_sub_one' hp (div_nonneg hD_pos.le hxn.le)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Integrability of $r \mapsto p r^{p-1} \tilde{g}_A(r x)$ on $(0, \infty)$ for bounded measurable
$A$, $p > 0$, and $x \ne 0$. -/
theorem integrableOn_rpow_mul_discreteCovariogram (hAb : Bornology.IsBounded A)
    (hAm : MeasurableSet A) {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ p * r ^ (p - 1) * discreteCovariogram n A (r • x)) (Ioi 0) := by
  refine ⟨((measurable_const.mul (measurable_id.pow_const _)).mul
    ((measurable_discreteCovariogram hAb hAm).comp
      (continuous_id.smul continuous_const).measurable)).aestronglyMeasurable,
    (lintegral_congr_ae ?_).trans_lt (ballBodyIntegral_discreteCovariogram_lt_top hAb hp hx)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact Real.eNorm_eq_ofReal
    (mul_nonneg (mul_rpow_sub_one_nonneg hp (mem_Ioi.mp hr).le) (discreteCovariogram_nonneg n A _))

/-- Radial function formula for $K_p(\tilde{g}_A)$:
$\rho_{K_p(\tilde{g}_A)}(u)^p = G_n(A)^{-1} \int_0^\infty p r^{p-1} \tilde{g}_A(r u)\,dr$. -/
theorem radialFun_ballBody_discreteCovariogram_rpow (hAb : Bornology.IsBounded A)
    (hAm : MeasurableSet A) (h0A : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) {p : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    Convex.radialFun (Convex.ballBody p (discreteCovariogram n A)) u ^ p =
      (∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * discreteCovariogram n A (r • u)) /
        (Convex.latticePointCount n A : ℝ) := by
  simpa only [discreteCovariogram_zero] using Convex.radialFun_ballBody_rpow hp
    (discreteCovariogram_zero_pos hAb h0A) (fun _ _ ↦ discreteCovariogram_nonneg n A _)
    (integrableOn_rpow_mul_discreteCovariogram hAb hAm hp hu)

private theorem mem_smul_ballBody_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p c : ℝ} (hc : 0 < c) {g : E → ℝ} {x : E} :
    x ∈ c • Convex.ballBody p g ↔
      ENNReal.ofReal (g 0 / c ^ p) ≤ Convex.ballBodyIntegral p g x := by
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', Convex.mem_ballBody_iff,
    Convex.ballBodyIntegral_smul (inv_pos.mpr hc) g x,
    show (c⁻¹) ^ (-p) = c ^ p by
      rw [Real.rpow_neg (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le, inv_inv]]
  have hcancel : ENNReal.ofReal ((c ^ p)⁻¹) * ENNReal.ofReal (c ^ p) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hcp.le), inv_mul_cancel₀ hcp.ne', ENNReal.ofReal_one]
  exact ⟨fun h ↦ by
      have hm := mul_le_mul_right h (ENNReal.ofReal (c ^ p)⁻¹)
      rwa [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcp.le),
        inv_mul_eq_div] at hm,
    fun h ↦ by
      have hm := mul_le_mul_right h (ENNReal.ofReal (c ^ p))
      rwa [← ENNReal.ofReal_mul hcp.le, mul_div_cancel₀ _ hcp.ne'] at hm⟩

/-- Membership characterization for $(G_n(K + C_n) / G_n(K))^{1/p} K_p(\tilde{g}_{K + C_n})$. -/
theorem mem_smul_ballBody_discreteCovariogram_add_cube_iff (hKb : Bornology.IsBounded K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p : ℝ} (hp : 0 < p)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
      (Convex.latticePointCount n K : ℝ)) ^ (1 / p)) •
        Convex.ballBody p (discreteCovariogram n (K + Convex.openSymmUnitCube n)) ↔
      ENNReal.ofReal (Convex.latticePointCount n K : ℝ) ≤
        Convex.ballBodyIntegral p (discreteCovariogram n (K + Convex.openSymmUnitCube n)) x := by
  have hGKC := cast_latticePointCount_pos (isBounded_add_cube hKb) (zero_mem_add_cube h0K)
  have hratio := div_pos hGKC (cast_latticePointCount_pos hKb h0K)
  rw [mem_smul_ballBody_iff (Real.rpow_pos_of_pos hratio _), discreteCovariogram_zero, one_div,
    Real.rpow_inv_rpow hratio.le hp.ne', div_div_cancel₀ hGKC.ne']

/-- Basic inclusion `\eqref{eq:inclusionBallBodiesDiscreteCovariogram}`:
$K_p(\tilde{g}_K) \subseteq (G_n(K + C_n) / G_n(K))^{1/p} K_p(\tilde{g}_{K + C_n})$. -/
theorem ballBody_discreteCovariogram_subset_add_cube (hKb : Bornology.IsBounded K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p : ℝ} (hp : 0 < p) :
    Convex.ballBody p (discreteCovariogram n K) ⊆
      (((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
        (Convex.latticePointCount n K : ℝ)) ^ (1 / p)) •
        Convex.ballBody p (discreteCovariogram n (K + Convex.openSymmUnitCube n)) := fun x hx ↦ by
  rw [mem_smul_ballBody_discreteCovariogram_add_cube_iff hKb h0K hp]
  rw [Convex.mem_ballBody_iff, discreteCovariogram_zero] at hx
  exact hx.trans (Convex.ballBodyIntegral_mono_fun hp.le
    (discreteCovariogram_le_add_openSymmUnitCube hKb) x)

end DiscreteCovariogramBasic

/-! ### 2. Characteristic Functions and Single-Lattice-Point Remark (`rmk:OnePoint`) -/

/-- For any compact convex set $L \ni 0$ in a real normed space and $p > 0$,
$K_p(\mathbf{1}_L) = L$ (`\eqref{eq:BallBodiesCharacteristicFunctions}`). -/
theorem ballBody_indicator_convex_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Set E} (hLc : Convex ℝ L) (hLcp : IsCompact L) (h0L : (0 : E) ∈ L) {p : ℝ} (hp : 0 < p) :
    Convex.ballBody p (L.indicator (fun _ ↦ (1 : ℝ))) = L := by
  set g : E → ℝ := L.indicator (fun _ ↦ (1 : ℝ))
  have hstar : StarConvex ℝ (0 : E) L := hLc.starConvex h0L
  ext x; by_cases hx : x = 0
  · subst hx; exact ⟨fun _ ↦ h0L, fun _ ↦ Convex.zero_mem_ballBody hp g⟩
  · set R : ℝ := Convex.radialFun L x; have hR_nn : 0 ≤ R := Convex.radialFun_nonneg L x
    have hI : Convex.ballBodyIntegral p g x = ENNReal.ofReal (R ^ p) := by
      rw [← lintegral_Ioc_mul_rpow_sub_one' hp hR_nn, Convex.ballBodyIntegral_def,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : 0 < t
      · have hmem : t • x ∈ L ↔ t ≤ R := Convex.smul_mem_iff_le_radialFun hLcp hstar h0L hx ht.le
        by_cases hle : t ≤ R
        · rw [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (show t ∈ Ioc 0 R from ⟨ht, hle⟩),
            show g (t • x) = 1 from indicator_of_mem (hmem.mpr hle) _, mul_one]
        · rw [indicator_of_mem (mem_Ioi.mpr ht),
            indicator_of_notMem (show t ∉ Ioc 0 R from fun h ↦ hle h.2),
            show g (t • x) = 0 from indicator_of_notMem (fun h ↦ hle (hmem.mp h)) _, mul_zero,
            ENNReal.ofReal_zero]
      · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          indicator_of_notMem (show t ∉ Ioc 0 R from fun h ↦ ht h.1)]
    rw [Convex.mem_ballBody_iff, show g 0 = 1 from indicator_of_mem h0L _, hI,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hR_nn p), show ((1 : ℝ) ≤ R ^ p ↔ 1 ≤ R) by
        conv_lhs => rw [← Real.one_rpow p]
        exact Real.rpow_le_rpow_iff zero_le_one hR_nn hp]
    simpa only [one_smul] using
      (Convex.smul_mem_iff_le_radialFun hLcp hstar h0L hx zero_le_one).symm

/-- If $K \subseteq \mathbb{R}^n$ is bounded with $K \cap \mathbb{Z}^n = \{0\}$, then
$\tilde{g}_K = \mathbf{1}_{-K}$. -/
theorem discreteCovariogram_eq_indicator_neg_of_inter_int_eq_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKb : Bornology.IsBounded K)
    (h0 : K ∩ Convex.euclideanIntPoints n = {0}) :
    discreteCovariogram n K = (-K).indicator (fun _ ↦ (1 : ℝ)) := by
  have hfin := Convex.finite_preimage_intVecToEuclidean_of_isBounded hKb
  have hto : hfin.toFinset = {0} := by
    ext z; simp only [Set.Finite.mem_toFinset, mem_preimage, Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by
      rw [hz, map_zero]; exact (h0 ▸ mem_singleton (0 : EuclideanSpace ℝ (Fin n))).1⟩
    have hm : Convex.intVecToEuclidean n z ∈ K ∩ Convex.euclideanIntPoints n := ⟨hz, z, rfl⟩
    rw [h0, mem_singleton_iff] at hm
    exact Convex.intVecToEuclidean_injective n (hm.trans (map_zero _).symm)
  ext x
  rw [discreteCovariogram_eq_sum_indicator hfin, hto, Finset.sum_singleton, map_zero, zero_vadd]

/-- If $K \subseteq \mathbb{R}^n$ is compact convex with $K \cap \mathbb{Z}^n = \{0\}$, then
$K_p(\tilde{g}_K) = -K$ for all $p > 0$ (`rmk:OnePoint`). -/
theorem ballBody_discreteCovariogram_eq_neg_of_inter_int_eq_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    (h0 : K ∩ Convex.euclideanIntPoints n = {0}) {p : ℝ} (hp : 0 < p) :
    Convex.ballBody p (discreteCovariogram n K) = -K := by
  rw [discreteCovariogram_eq_indicator_neg_of_inter_int_eq_zero hKcp.isBounded h0]
  exact ballBody_indicator_convex_compact hKc.neg hKcp.neg
    (by simpa using (h0 ▸ mem_singleton (0 : EuclideanSpace ℝ (Fin n))).1) hp

/-! ### 3. Convex Hull Inclusion (`prop:ConvexityBallBodies`) and Reverse-Inclusion Remark -/

private lemma discrete_covariogram_finset_mixing {ι : Type*} {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsConvexBody K)
    {s : Finset ι} (hs : s.Nonempty) {w' r : ι → ℝ} {x : ι → EuclideanSpace ℝ (Fin n)}
    (hw'_pos : ∀ i ∈ s, 0 < w' i) (hr : ∀ i ∈ s, 0 < r i)
    (hg_pos : ∀ i ∈ s, 0 < discreteCovariogram n K (r i • x i)) :
    let M := (∑ i ∈ s, w' i * (r i)⁻¹)⁻¹
    ∏ i ∈ s, discreteCovariogram n K (r i • x i) ^ (w' i * (M / r i)) ≤
      discreteCovariogram n (K + Convex.openSymmUnitCube n) (M • ∑ i ∈ s, w' i • x i) := by
  classical
  intro M
  have hM_pos : 0 < M := inv_pos.mpr
    (Finset.sum_pos (fun i hi ↦ mul_pos (hw'_pos i hi) (inv_pos.mpr (hr i hi))) hs)
  set θ : ι → ℝ := fun i ↦ w' i * (M / r i)
  have hθ_pos : ∀ i ∈ s, 0 < θ i := fun i hi ↦ mul_pos (hw'_pos i hi) (div_pos hM_pos (hr i hi))
  have hθ_sum : ∑ i ∈ s, θ i = 1 := by
    rw [show ∑ i ∈ s, θ i = M * ∑ i ∈ s, w' i * (r i)⁻¹ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [θ]; ring,
      ← inv_inv (∑ i ∈ s, w' i * (r i)⁻¹)]; exact mul_inv_cancel₀ hM_pos.ne'
  set A : ι → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ K ∩ (r i • x i +ᵥ K)
  have hAb : ∀ i ∈ s, Bornology.IsBounded (A i) := fun _ _ ↦ hK.isBounded.subset inter_subset_left
  have hAne : ∀ i ∈ s, (A i).Nonempty := fun i hi ↦
    let ⟨m, hm⟩ := (Convex.latticePointCount_pos_iff (hAb i hi)).mp (Nat.cast_pos.mp (hg_pos i hi))
    ⟨Convex.intVecToEuclidean n m, hm⟩
  have hsum_vec : ∑ i ∈ s, θ i • (r i • x i) = M • ∑ i ∈ s, w' i • x i := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [smul_smul, smul_smul]; congr 1; dsimp [θ]; field_simp [(hr i hi).ne']
  have hset_sub : (∑ i ∈ s, θ i • A i) + Convex.openSymmUnitCube n ⊆
      (K + Convex.openSymmUnitCube n) ∩
        ((M • ∑ i ∈ s, w' i • x i) +ᵥ (K + Convex.openSymmUnitCube n)) := by
    rintro u ⟨v, hv, c, hc, rfl⟩
    obtain ⟨f, hf, hfv⟩ := (Set.mem_finsetSum s (fun i ↦ θ i • A i) v).mp hv
    have hex : ∀ i : ι, ∃ a : EuclideanSpace ℝ (Fin n),
        i ∈ s → a ∈ A i ∧ θ i • a = f i := fun i ↦
      if hi : i ∈ s then
        let ⟨a, ha, hfa⟩ := Set.mem_smul_set.mp (hf hi)
        ⟨a, fun _ ↦ ⟨ha, hfa⟩⟩
      else ⟨0, fun h ↦ absurd h hi⟩
    choose a ha using hex
    have hv_eq : v = ∑ i ∈ s, θ i • a i :=
      hfv.symm.trans (Finset.sum_congr rfl fun i hi ↦ (ha i hi).2.symm)
    refine ⟨⟨v, hv_eq ▸ hK.convex.sum_mem (fun i hi ↦ (hθ_pos i hi).le) hθ_sum
        (fun i hi ↦ (ha i hi).1.1), c, hc, rfl⟩, (∑ i ∈ s, θ i • (a i - r i • x i)) + c,
      ⟨_, hK.convex.sum_mem (fun i hi ↦ (hθ_pos i hi).le) hθ_sum fun i hi ↦ by
        have hm := (ha i hi).1.2
        rwa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hm, c, hc, rfl⟩, ?_⟩
    change M • (∑ i ∈ s, w' i • x i) + ((∑ i ∈ s, θ i • (a i - r i • x i)) + c) = v + c
    rw [← hsum_vec, ← add_assoc, ← Finset.sum_add_distrib, hv_eq]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_sub, add_sub_cancel]
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦
    Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
    ((Real.geom_mean_le_arith_mean_weighted s θ
      (fun i ↦ (Convex.latticePointCount n (A i) : ℝ) ^ (1 / (n : ℝ)))
      (fun i hi ↦ (hθ_pos i hi).le) hθ_sum
      (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      ((Convex.discrete_brunn_minkowski_finset (Nat.pos_of_ne_zero (NeZero.ne n)) hs hθ_pos hθ_sum
        hAne hAb).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Convex.latticePointCount_mono hset_sub
            ((isBounded_add_cube hK.isBounded).subset inter_subset_left))) (by positivity)))) n
  rw [← Finset.prod_pow, rpow_one_div_pow_nat (Nat.cast_nonneg _)] at hpow
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).symm.trans_le hpow
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
    show 1 / (n : ℝ) * θ i * (n : ℝ) = θ i by field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]]; rfl

/-- Convex-hull inclusion (`prop:ConvexityBallBodies`):
$\mathrm{conv}(K_p(\tilde{g}_K)) \subseteq (G_n(K + C_n) / G_n(K))^{1/p}
K_p(\tilde{g}_{K + C_n})$. -/
theorem convexHull_ballBody_discreteCovariogram_subset {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsConvexBody K)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) {p : ℝ} (hp : 0 < p) :
    convexHull ℝ (Convex.ballBody p (discreteCovariogram n K)) ⊆
      (((Convex.latticePointCount n (K + Convex.openSymmUnitCube n) : ℝ) /
        (Convex.latticePointCount n K : ℝ)) ^ (1 / p)) •
        Convex.ballBody p (discreteCovariogram n (K + Convex.openSymmUnitCube n)) := by
  classical
  set gK := discreteCovariogram n K; set I := Convex.ballBodyIntegral p gK
  have hGK_pos := cast_latticePointCount_pos hK.isBounded h0K
  intro z hz; rw [convexHull_eq] at hz
  obtain ⟨ι, t, w, x, hw_nn, hw_sum, hx_mem, hcm⟩ := hz
  have hz_eq : ∑ i ∈ t, w i • x i = z := by
    rwa [Finset.centerMass, hw_sum, inv_one, one_smul] at hcm
  set s : Finset ι := t.filter fun i ↦ 0 < w i ∧ x i ≠ 0
  have hs_sub : s ⊆ t := Finset.filter_subset _ t
  have hz_s : ∑ i ∈ s, w i • x i = z := by
    rw [← hz_eq]; refine Finset.sum_subset hs_sub fun i hit his ↦ ?_
    simp only [s, Finset.mem_filter, hit, true_and, not_and, not_not] at his
    exact (hw_nn i hit).eq_or_lt.elim (fun h ↦ by rw [← h, zero_smul])
      fun h ↦ by rw [his h, smul_zero]
  rcases s.eq_empty_or_nonempty with hs_empty | hs_ne
  · rw [show z = 0 by rw [← hz_s, hs_empty, Finset.sum_empty]]
    exact ⟨0, Convex.zero_mem_ballBody hp _, smul_zero _⟩
  · set W : ℝ := ∑ i ∈ s, w i
    have hW_pos : 0 < W := Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hs_ne
    have hW_le : W ≤ 1 :=
      hw_sum ▸ Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun i hi _ ↦ hw_nn i hi
    set w' : ι → ℝ := fun i ↦ w i / W
    have hw'_pos : ∀ i ∈ s, 0 < w' i := fun i hi ↦ div_pos (Finset.mem_filter.mp hi).2.1 hW_pos
    have hw'_sum : ∑ i ∈ s, w' i = 1 := by rw [← Finset.sum_div, div_self hW_pos.ne']
    have hz_smul : z = W • ∑ i ∈ s, w' i • x i := by
      rw [← hz_s, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hW_pos.ne']
    have hI_fin : ∀ i ∈ s, I (x i) < ⊤ := fun i hi ↦
      ballBodyIntegral_discreteCovariogram_lt_top hK.isBounded hp (Finset.mem_filter.mp hi).2.2
    have hhm := Convex.ballBodyIntegral_negPowerMean_finset_le_of_antitone
      (g := fun _ ↦ gK) (g₃ := discreteCovariogram n (K + Convex.openSymmUnitCube n))
      (x := x) hp hs_ne hw'_pos (fun _ _ _ _ ↦ discreteCovariogram_nonneg n K _)
      (fun i _ ↦ (antitoneOn_discreteCovariogram_ray hK.convex hK.isBounded (x i)).mono
        Ioi_subset_Ici_self)
      (fun i hi ↦ lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hGK_pos)
        (by simpa only [Convex.mem_ballBody_iff, gK, discreteCovariogram_zero] using
          hx_mem i (hs_sub hi)))
      hI_fin (fun r hr hg_pos ↦ discrete_covariogram_finset_mixing hK hs_ne hw'_pos hr hg_pos)
    have hGK_le : (Convex.latticePointCount n K : ℝ) ≤
        (∑ i ∈ s, w' i * (I (x i)).toReal ^ (-p⁻¹)) ^ (-p) := by
      have hI_ge : ∀ i ∈ s, (Convex.latticePointCount n K : ℝ) ≤ (I (x i)).toReal := fun i hi ↦ by
        have hm : ENNReal.ofReal (Convex.latticePointCount n K : ℝ) ≤ I (x i) := by
          simpa only [Convex.mem_ballBody_iff, gK, discreteCovariogram_zero] using
            hx_mem i (hs_sub hi)
        rwa [← ENNReal.ofReal_toReal (hI_fin i hi).ne,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hm
      have hsum_pos : 0 < ∑ i ∈ s, w' i * (I (x i)).toReal ^ (-p⁻¹) := Finset.sum_pos
        (fun i hi ↦ mul_pos (hw'_pos i hi) (Real.rpow_pos_of_pos (hGK_pos.trans_le (hI_ge i hi)) _))
        hs_ne
      have hpow := Real.rpow_le_rpow_of_nonpos hsum_pos
        ((Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hGK_pos (hI_ge i hi)
            (neg_nonpos.mpr (inv_nonneg.mpr hp.le))) (hw'_pos i hi).le).trans_eq
          (by rw [← Finset.sum_mul, hw'_sum, one_mul])) (neg_nonpos.mpr hp.le)
      rwa [← Real.rpow_mul hGK_pos.le, neg_mul_neg, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hpow
    rw [mem_smul_ballBody_discreteCovariogram_add_cube_iff hK.isBounded h0K hp, hz_smul,
      Convex.ballBodyIntegral_smul hW_pos]
    have hWp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (W ^ (-p)) := by
      rw [← ENNReal.ofReal_one, Real.rpow_neg hW_pos.le]
      exact ENNReal.ofReal_le_ofReal
        ((one_le_inv₀ (Real.rpow_pos_of_pos hW_pos p)).mpr (Real.rpow_le_one hW_pos.le hW_le hp.le))
    simpa only [one_mul] using mul_le_mul' hWp ((ENNReal.ofReal_le_ofReal hGK_le).trans hhm)

/-- Planar triangle $K = \mathrm{conv}\{(0, 0), (1/2, 1), (1/2, -1)\} \subseteq \mathbb{R}^2$
from the remark after `prop:ConvexityBallBodies`. -/
noncomputable def remarkTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {(0 : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![(1 / 2 : ℝ), 1],
    WithLp.toLp 2 ![(1 / 2 : ℝ), -1]}

/-- Coordinate characterization of `remarkTriangle`:
$x \in K \iff 0 \le x_0 \le 1/2 \text{ and } |x_1| \le 2 x_0$. -/
theorem mem_remarkTriangle_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ remarkTriangle ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧ |x 1| ≤ 2 * x 0 := by
  let v0 : EuclideanSpace ℝ (Fin 2) := 0
  let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1]
  let v2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), -1]
  have hT_conv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) |
      0 ≤ y 0 ∧ y 0 ≤ 1 / 2 ∧ |y 1| ≤ 2 * y 0} := fun y hy z hz a b ha hb hab ↦
    ⟨by change 0 ≤ a * y 0 + b * z 0; nlinarith [hy.1, hz.1],
      by change a * y 0 + b * z 0 ≤ 1 / 2; nlinarith [hy.2.1, hz.2.1],
      by change |a * y 1 + b * z 1| ≤ 2 * (a * y 0 + b * z 0)
         exact (show |a * y 1 + b * z 1| ≤ a * |y 1| + b * |z 1| by
           simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
             abs_add_le (a * y 1) (b * z 1)).trans (by nlinarith [hy.2.2, hz.2.2])⟩
  refine ⟨fun hx ↦ convexHull_min (by
    rintro y (rfl | rfl | rfl) <;> refine ⟨by norm_num, by norm_num, by norm_num⟩) hT_conv hx, ?_⟩
  rintro ⟨hx0, hx0_le, hx1⟩; rw [abs_le] at hx1
  set a : ℝ := 1 - 2 * x 0; set b : ℝ := x 0 + x 1 / 2; set c : ℝ := x 0 - x 1 / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith [hx1.1]
  have hc : 0 ≤ c := by dsimp [c]; linarith [hx1.2]
  have hv0 : v0 ∈ remarkTriangle := subset_convexHull ℝ _ (by simp [v0])
  have hv1 : v1 ∈ remarkTriangle := subset_convexHull ℝ _ (by simp [v1])
  have hv2 : v2 ∈ remarkTriangle := subset_convexHull ℝ _ (by simp [v2])
  rw [show x = a • v0 + b • v1 + c • v2 by
    ext i; fin_cases i <;> (simp [v0, v1, v2, a, b, c]; ring)]
  rcases eq_or_lt_of_le (add_nonneg hb hc) with hbc0 | hbc_pos
  · simpa [show b = 0 by linarith, show c = 0 by linarith,
      show a = 1 by dsimp [a, b, c] at *; linarith] using hv0
  · have hcomb := convex_convexHull ℝ _ hv0
      (convex_convexHull ℝ _ hv1 hv2 (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le)
        (by field_simp [hbc_pos.ne'])) ha hbc_pos.le (by dsimp [a, b, c]; ring)
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_pos.ne',
      mul_div_cancel₀ _ hbc_pos.ne', ← add_assoc] at hcomb

/-- The origin belongs to `remarkTriangle`. -/
theorem zero_mem_remarkTriangle : (0 : EuclideanSpace ℝ (Fin 2)) ∈ remarkTriangle :=
  subset_convexHull ℝ _ (by simp)

/-- `remarkTriangle` is a full-dimensional convex body in $\mathbb{R}^2$. -/
theorem isConvexBody_remarkTriangle : Convex.IsConvexBody remarkTriangle :=
  ⟨convex_convexHull ℝ _,
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) (((Set.finite_singleton _).insert _).insert _),
    WithLp.toLp 2 ![(1 / 4 : ℝ), 0], mem_interior.mpr ⟨{y | 0 < y 0 ∧ y 0 < 1 / 2 ∧
      |y 1| < 2 * y 0}, fun _ hy ↦ mem_remarkTriangle_iff.mpr ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩,
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).inter
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 1).continuous)
            (continuous_const.mul (EuclideanSpace.proj 0).continuous))), by simp; norm_num⟩⟩

/-- The only integer lattice point in `remarkTriangle` is the origin. -/
theorem remarkTriangle_inter_int_eq_zero :
    remarkTriangle ∩ Convex.euclideanIntPoints 2 = {0} := by
  ext x; simp only [mem_inter_iff, Convex.mem_euclideanIntPoints_iff, mem_singleton_iff]
  refine ⟨?_, fun hx ↦ hx ▸ ⟨zero_mem_remarkTriangle, 0, map_zero _⟩⟩
  rintro ⟨hx, z, rfl⟩; obtain ⟨h0, hhalf, h1⟩ := mem_remarkTriangle_iff.mp hx
  simp only [Convex.intVecToEuclidean_apply] at h0 hhalf h1
  have hz0 : z 0 = 0 := by
    have : (0 : ℤ) ≤ z 0 := by exact_mod_cast h0
    have : z 0 < 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    omega
  rw [hz0, Int.cast_zero, mul_zero, abs_nonpos_iff, Int.cast_eq_zero] at h1
  ext i; fin_cases i <;> simp [hz0, h1]

private lemma e1_fin2_ne_zero : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := fun h ↦ by
  have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this

/-- Along $e_1 = (1, 0)$, $\rho_{K_p(\tilde{g}_{K_{\mathrm{tri}} + C_2})}(e_1) > 0$. -/
theorem radialFun_ballBody_remarkTriangle_add_cube_pos {p : ℝ} (hp : 0 < p) :
    0 < Convex.radialFun
      (Convex.ballBody p (discreteCovariogram 2 (remarkTriangle + Convex.openSymmUnitCube 2)))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  set U := remarkTriangle + Convex.openSymmUnitCube 2
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hUb := isBounded_add_cube isConvexBody_remarkTriangle.isBounded
  have h0U := zero_mem_add_cube zero_mem_remarkTriangle
  have hI_ge1 : (1 : ℝ≥0∞) ≤ Convex.ballBodyIntegral p (discreteCovariogram 2 U) e₁ := by
    rw [← show ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (p * r ^ (p - 1)) = 1 by
        rw [setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_Ioc_mul_rpow_sub_one' hp zero_le_one,
          Real.one_rpow, ENNReal.ofReal_one], Convex.ballBodyIntegral_def]
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_).trans
      (lintegral_mono_set Ioo_subset_Ioi_self)
    have hge1 : 1 ≤ discreteCovariogram 2 U (r • e₁) := one_le_discreteCovariogram_iff.mpr
      ((Convex.latticePointCount_pos_iff (hUb.subset inter_subset_left)).mpr ⟨0, by
        simpa using (⟨h0U, -r • e₁, ⟨0, zero_mem_remarkTriangle, -r • e₁,
          fun i ↦ by fin_cases i <;> simp [e₁, abs_of_pos hr.1, hr.2], zero_add _⟩,
          by simp [neg_smul]⟩ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U ∩ (r • e₁ +ᵥ U))⟩)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 (mul_rpow_sub_one_nonneg hp hr.1.le)
  have hfin := ballBodyIntegral_discreteCovariogram_lt_top hUb hp e1_fin2_ne_zero
  rw [Convex.radialFun_ballBody_eq_toReal hp (discreteCovariogram_zero_pos hUb h0U) hfin]
  exact Real.rpow_pos_of_pos (div_pos
    (ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hI_ge1).ne' hfin.ne)
    (discreteCovariogram_zero_pos hUb h0U)) _

/-- No reverse inclusion in `prop:ConvexityBallBodies`: for `remarkTriangle`,
$K_p(\tilde{g}_{K + C_2}) \not\subseteq c \cdot \mathrm{conv}(K_p(\tilde{g}_K))$ for all $c > 0$. -/
theorem not_ballBody_add_cube_subset_smul_convexHull_remarkTriangle {p : ℝ} (hp : 0 < p)
    {c : ℝ} (hc : 0 < c) :
    ¬ (Convex.ballBody p (discreteCovariogram 2 (remarkTriangle + Convex.openSymmUnitCube 2)) ⊆
        c • convexHull ℝ (Convex.ballBody p (discreteCovariogram 2 remarkTriangle))) := by
  intro hsub
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hUb := isBounded_add_cube isConvexBody_remarkTriangle.isBounded
  have hrad := radialFun_ballBody_remarkTriangle_add_cube_pos hp
  have ht_mem := (Convex.smul_mem_ballBody_iff_le_radialFun hp
    (discreteCovariogram_zero_pos hUb (zero_mem_add_cube zero_mem_remarkTriangle))
    (ballBodyIntegral_discreteCovariogram_lt_top hUb hp e1_fin2_ne_zero) hrad.le).mpr le_rfl
  rw [ballBody_discreteCovariogram_eq_neg_of_inter_int_eq_zero isConvexBody_remarkTriangle.convex
    isConvexBody_remarkTriangle.isCompact remarkTriangle_inter_int_eq_zero hp,
    isConvexBody_remarkTriangle.convex.neg.convexHull_eq] at hsub
  obtain ⟨y, hy_neg, hy_eq⟩ := mem_smul_set.mp (hsub ht_mem)
  have hy0 : y 0 ≤ 0 := by
    have hny := (mem_remarkTriangle_iff.mp hy_neg).1; change 0 ≤ -y 0 at hny; linarith
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy_eq
  simp at hcoord; nlinarith

/-- Witness for the $e_2$ vs. $e_1$ slip in the remark after `prop:ConvexityBallBodies`
(`arXiv:2509.14986` v1, line 1565): $(-1/2, 1) \in \mathrm{conv}(K_p(\tilde{g}_K))$ has
$\langle (-1/2, 1), e_2 \rangle = 1 > 0$. -/
theorem remark_reverse_inclusion_e2_counterexample {p : ℝ} (hp : 0 < p) :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), (1 : ℝ)]
    let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    x ∈ convexHull ℝ (Convex.ballBody p (discreteCovariogram 2 remarkTriangle)) ∧
      ⟪x, e₂⟫_ℝ = 1 ∧ 0 < ⟪x, e₂⟫_ℝ := by
  intro x e₂
  rw [ballBody_discreteCovariogram_eq_neg_of_inter_int_eq_zero isConvexBody_remarkTriangle.convex
    isConvexBody_remarkTriangle.isCompact remarkTriangle_inter_int_eq_zero hp,
    isConvexBody_remarkTriangle.convex.neg.convexHull_eq]
  have hinner : ⟪x, e₂⟫_ℝ = 1 := by simp [x, e₂, EuclideanSpace.inner_single_right]
  exact ⟨by rw [Set.mem_neg, mem_remarkTriangle_iff]; simp [x], hinner, by linarith⟩

/-! ### 4. Homogeneous Moments and Volume of $K_n(\tilde{g}_K)$ (`lem:Volume K_n(gK)`) -/

section VolumeAndMoments

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}
  (hK : Convex.IsConvexBody K) (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
include hK h0K

/-- Extended Lebesgue homogeneous moment identity on $K_{n + p}(\tilde{g}_K)$. -/
theorem lintegral_ballBody_discreteCovariogram_of_homogeneous {p : ℝ} (hp : 0 ≤ p)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ p * h x) :
    ∫⁻ x in Convex.ballBody ((n : ℝ) + p) (discreteCovariogram n K), ENNReal.ofReal (h x) =
      (ENNReal.ofReal (Convex.latticePointCount n K : ℝ))⁻¹ *
        ∫⁻ x, ENNReal.ofReal (h x * discreteCovariogram n K x) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  have h1 := Convex.lintegral_ballBody_of_homogeneous
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    hp (measurable_discreteCovariogram hK.isBounded hK.measurableSet)
    (discreteCovariogram_zero_pos hK.isBounded h0K)
    (φ := fun x ↦ ENNReal.ofReal (h x)) hh_meas.ennreal_ofReal
    (fun t ht x ↦ by rw [hh_hom t ht x, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le p)])
  simp only [finrank_euclideanSpace_fin, discreteCovariogram_zero] at h1
  exact h1.trans (congrArg _ (lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hh_nn x)).symm))

/-- Integrability equivalence between $h$ on $K_{n + p}(\tilde{g}_K)$ and $h \cdot \tilde{g}_K$. -/
theorem integrableOn_ballBody_discreteCovariogram_iff {p : ℝ} (hp : 0 ≤ p)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ p * h x) :
    IntegrableOn h (Convex.ballBody ((n : ℝ) + p) (discreteCovariogram n K)) ↔
      Integrable (fun x ↦ h x * discreteCovariogram n K x) := by
  have hlhs : ∫⁻ x in Convex.ballBody ((n : ℝ) + p) (discreteCovariogram n K), ‖h x‖ₑ =
      (ENNReal.ofReal (Convex.latticePointCount n K : ℝ))⁻¹ *
        ∫⁻ x, ‖h x * discreteCovariogram n K x‖ₑ := by
    simp_rw [fun x ↦ Real.eNorm_eq_ofReal (hh_nn x),
      fun x ↦ Real.eNorm_eq_ofReal (mul_nonneg (hh_nn x) (discreteCovariogram_nonneg n K x))]
    exact lintegral_ballBody_discreteCovariogram_of_homogeneous hK h0K hp hh_meas hh_nn hh_hom
  have hfin : HasFiniteIntegral h
      (volume.restrict (Convex.ballBody ((n : ℝ) + p) (discreteCovariogram n K))) ↔
      HasFiniteIntegral (fun x ↦ h x * discreteCovariogram n K x) volume := by
    rw [HasFiniteIntegral, HasFiniteIntegral, hlhs, ENNReal.mul_lt_top_iff]
    simp only [ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top, lt_top_iff_ne_top.mpr
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
        (cast_latticePointCount_pos hK.isBounded h0K)).ne'), true_and, false_or]
    exact ⟨fun h ↦ h.elim id (fun h0 ↦ h0 ▸ ENNReal.zero_lt_top), Or.inl⟩
  exact ⟨fun hi ↦ ⟨(hh_meas.mul
      (measurable_discreteCovariogram hK.isBounded hK.measurableSet)).aestronglyMeasurable,
      hfin.mp hi.2⟩, fun hi ↦ ⟨hh_meas.aestronglyMeasurable, hfin.mpr hi.2⟩⟩

/-- Bochner homogeneous moment identity (`lem:Volume K_n(gK)`):
$\int_{K_{n + p}(\tilde{g}_K)} h(x)\,dx = G_n(K)^{-1} \int_{\mathbb{R}^n} h(x)\,\tilde{g}_K(x)\,dx$.
-/
theorem integral_ballBody_discreteCovariogram_of_homogeneous {p : ℝ} (hp : 0 ≤ p)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ p * h x) :
    ∫ x in Convex.ballBody ((n : ℝ) + p) (discreteCovariogram n K), h x =
      (Convex.latticePointCount n K : ℝ)⁻¹ * ∫ x, h x * discreteCovariogram n K x := by
  by_cases hint : Integrable (fun x ↦ h x * discreteCovariogram n K x)
  · have hGK_pos := cast_latticePointCount_pos hK.isBounded h0K
    have h1 := lintegral_ballBody_discreteCovariogram_of_homogeneous hK h0K hp hh_meas hh_nn hh_hom
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_ballBody_discreteCovariogram_iff hK h0K hp hh_meas hh_nn hh_hom).mpr hint)
          (Eventually.of_forall hh_nn),
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x ↦ mul_nonneg (hh_nn x) (discreteCovariogram_nonneg n K x)),
      ← ENNReal.ofReal_inv_of_pos hGK_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hGK_pos.le)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hh_nn)
      (mul_nonneg (inv_nonneg.mpr hGK_pos.le)
        (integral_nonneg fun x ↦ mul_nonneg (hh_nn x) (discreteCovariogram_nonneg n K x)))).mp h1
  · rw [integral_undef fun h' ↦ hint ((integrableOn_ballBody_discreteCovariogram_iff hK h0K hp
      hh_meas hh_nn hh_hom).mp h'), integral_undef hint, mul_zero]

/-- Volume identity (`lem:Volume K_n(gK)`): $\mathrm{vol}_n(K_n(\tilde{g}_K)) = \mathrm{vol}_n(K)$.
-/
theorem volume_real_ballBody_discreteCovariogram :
    volume.real (Convex.ballBody (n : ℝ) (discreteCovariogram n K)) = volume.real K := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  have hvol := Convex.volume_real_ballBody_finrank (g := discreteCovariogram n K)
    (measurable_discreteCovariogram hK.isBounded hK.measurableSet)
    (discreteCovariogram_nonneg n K) (discreteCovariogram_zero_pos hK.isBounded h0K)
    (integrable_discreteCovariogram hK.isBounded hK.measurableSet)
  simp only [finrank_euclideanSpace_fin, discreteCovariogram_zero] at hvol
  rw [hvol, integral_discreteCovariogram hK.isBounded hK.measurableSet,
    inv_mul_cancel_left₀ (cast_latticePointCount_pos hK.isBounded h0K).ne']

end VolumeAndMoments

end Papers.arxiv_2509_14986
