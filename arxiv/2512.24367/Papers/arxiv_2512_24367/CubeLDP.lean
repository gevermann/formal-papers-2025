module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2512_24367.CubeCLT
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Large Deviation Principle for the $n$-Dimensional Cube and Its Boundary

Formalization of Section 5.2 (`LDP for the cube`, lines 1280–1305) and Theorem
`ThmLDPBoundaryCube` (Section 1.2, lines 289–304) of `arXiv:2512.24367v2`:

1. Exact cumulant generating function `cubeSqDistCgf_eq` of $|u_1 - u_1'|^2$ for independent
   $u_1, u_1' \sim \mathrm{Unif}([-1, 1])$, computed via Fubini's theorem on $[-1, 1]^2$ and
   reflection symmetry $x \mapsto -x$ of the triangular density $\frac{1}{2}(1 - |x|/2)$ on
   $[-2, 2]$.
2. Everywhere exponential integrability `integrableExpSet_cubeSqDist` and
   `zero_mem_interior_integrableExpSet_cubeSqDist`, yielding the empirical-mean LDP
   `hasLDP_cube_sampleMean` for $S_{n+1} = \frac{1}{n+1} \sum_{k=0}^n |u_k - u_k'|^2$ via
   Cramér's theorem (`cramer_ldp_1d`).
3. Distributional identification $n^{-1/2} \|X^{(n+1)} - Y^{(n+1)}\|_2 \overset{d}{=}
   \sqrt{S_{n+1}}$ for independent $X^{(n+1)}, Y^{(n+1)} \sim \mathrm{Unif}(B_\infty^{n+1})$
   and application of the contraction principle (`ldp_contraction_principle`) along $x \mapsto
   \sqrt{x}$, establishing `isGoodRateFunction_cubeRate` and `hasLDP_cube_dist`.
4. Boundary cube case `hasLDP_cubeSphere_dist` via the cube-to-boundary coupling
   `lem_cube_coupling`, the inequality $|\sqrt{a} - \sqrt{b}| \le \sqrt{|a - b|}$, and
   exponential equivalence transfer (`ldp_of_exponentially_equivalent`).

## Main declarations

- `Papers.arxiv_2512_24367.cubeSqDistCgf_eq`,
  `Papers.arxiv_2512_24367.cubeSqDistCgf_zero`: closed-form CGF of $|u_1 - u_1'|^2$ and its
  value at $t = 0$.
- `Papers.arxiv_2512_24367.integrableExpSet_cubeSqDist`,
  `Papers.arxiv_2512_24367.zero_mem_interior_integrableExpSet_cubeSqDist`,
  `Papers.arxiv_2512_24367.hasLDP_cube_sampleMean`: exponential integrability and sample-mean
  LDP.
- `Papers.arxiv_2512_24367.isGoodRateFunction_cubeRate`,
  `Papers.arxiv_2512_24367.hasLDP_cube_dist`,
  `Papers.arxiv_2512_24367.hasLDP_cubeSphere_dist`: Theorem `ThmLDPBoundaryCube` on the solid
  cube $B_\infty^{n+1}$ and its boundary $\partial B_\infty^{n+1}$.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 1.2, Theorem `ThmLDPBoundaryCube` (lines 289–304): `isGoodRateFunction_cubeRate`,
    `hasLDP_cube_dist`, `hasLDP_cubeSphere_dist`.
  - Section 5.2, `LDP for the cube` (lines 1280–1305): `cubeSqDistCgf_eq`,
    `zero_mem_interior_integrableExpSet_cubeSqDist`, `hasLDP_cube_sampleMean`,
    `hasLDP_cube_dist`, `hasLDP_cubeSphere_dist`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_24367

private abbrev unif1 : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1

private instance instIsProbabilityMeasure_unif1 : IsProbabilityMeasure unif1 :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-! ### 1. Exact Cumulant Generating Function of $|u_1 - u_1'|^2$ -/

private lemma integrable_exp_mul_sq_sub_unif1 (t : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ Real.exp (t * |q.1 - q.2| ^ 2)) (unif1.prod unif1) := by
  refine Integrable.of_bound ?_ (Real.exp (|t| * 4)) ?_
  · exact (Real.continuous_exp.comp
      (((continuous_fst.sub continuous_snd).abs.pow 2).const_mul t)).aestronglyMeasurable
  · have hae1 : ∀ᵐ x ∂unif1, x ∈ Set.Ioc (-1 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hae : ∀ᵐ q : ℝ × ℝ ∂(unif1.prod unif1), q ∈ Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (hae1.mono fun x hx ↦ hae1.mono fun y hy ↦ ⟨hx, hy⟩)
    filter_upwards [hae] with q hq
    have hx : |q.1| ≤ 1 := abs_le.mpr ⟨hq.1.1.le, hq.1.2⟩
    have hy : |q.2| ≤ 1 := abs_le.mpr ⟨hq.2.1.le, hq.2.2⟩
    have hxy : |q.1 - q.2| ≤ 2 := (abs_sub q.1 q.2).trans (by linarith)
    have hsq : |q.1 - q.2| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (q.1 - q.2)]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg t))

private lemma integral_unif1_eq_half_Ioo (g : ℝ → ℝ) :
    ∫ x, g x ∂unif1 = (2 : ℝ)⁻¹ * ∫ x in Set.Ioo (-1 : ℝ) 1, g x := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1) g,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, smul_eq_mul]
  norm_num

private lemma inner_integral_exp_sq_sub {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ) :
    ∫ v in Set.Ioo (-1 : ℝ) 1, Real.exp (t * |u - v| ^ 2) =
      ∫ x in Set.Ioo (-2 : ℝ) 2,
        (Set.Ioo (u - 1) (u + 1)).indicator (fun x ↦ Real.exp (t * |x| ^ 2)) x := by
  rw [← integral_indicator measurableSet_Ioo,
    ← (Measure.measurePreserving_sub_left volume u).integral_comp
      (Homeomorph.subLeft u).measurableEmbedding]
  have hfn :
      (fun x : ℝ ↦ (Set.Ioo (-1 : ℝ) 1).indicator (fun w ↦ Real.exp (t * |u - w| ^ 2)) (u - x)) =
        (Set.Ioo (u - 1) (u + 1)).indicator (fun x ↦ Real.exp (t * |x| ^ 2)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (u - 1) (u + 1)
    · have hux : u - x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp [hx, hux]
    · have hux : u - x ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hx, hux]
  have hsub : Set.Ioo (u - 1) (u + 1) ⊆ Set.Ioo (-2 : ℝ) 2 :=
    Set.Ioo_subset_Ioo (by linarith [hu.1]) (by linarith [hu.2])
  rw [hfn, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
    ← integral_indicator measurableSet_Ioo]

private lemma integrable_Fubini_cube_kernel (t : ℝ) :
    Integrable
      (fun p : ℝ × ℝ ↦
        (Set.Ioo (p.1 - 1) (p.1 + 1)).indicator (fun x ↦ Real.exp (t * |x| ^ 2)) p.2)
      ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioo (-2 : ℝ) 2))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound ?_ (Real.exp (|t| * 4)) ?_
  · have hopen : IsOpen {p : ℝ × ℝ | p.2 ∈ Set.Ioo (p.1 - 1) (p.1 + 1)} :=
      (isOpen_lt (continuous_fst.sub continuous_const) continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_fst.add continuous_const))
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (t * |p.2| ^ 2)) :=
      Real.continuous_exp.comp (((continuous_snd.abs.pow 2).const_mul t))
    have hind :
        (fun p : ℝ × ℝ ↦
          (Set.Ioo (p.1 - 1) (p.1 + 1)).indicator (fun x ↦ Real.exp (t * |x| ^ 2)) p.2) =
        {p : ℝ × ℝ | p.2 ∈ Set.Ioo (p.1 - 1) (p.1 + 1)}.indicator
          (fun p ↦ Real.exp (t * |p.2| ^ 2)) := by
      ext p; simp [Set.indicator]
    rw [hind]
    exact (hcont.measurable.indicator hopen.measurableSet).aestronglyMeasurable
  · have hae1 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), x ∈ Set.Ioo (-1 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    have hae2 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-2 : ℝ) 2)), x ∈ Set.Ioo (-2 : ℝ) 2 :=
      ae_restrict_mem measurableSet_Ioo
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (-2 : ℝ) 2))), p.2 ∈ Set.Ioo (-2 : ℝ) 2 :=
      ((Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
        (hae1.mono fun _ _ ↦ hae2.mono fun _ hy ↦ ⟨‹_›, hy⟩)).mono fun _ h ↦ h.2
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs]
    by_cases hmem : p.2 ∈ Set.Ioo (p.1 - 1) (p.1 + 1)
    · rw [Set.indicator_of_mem hmem, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hx : |p.2| ≤ 2 := abs_le.mpr ⟨hp.1.le, hp.2.le⟩
      have hsq : |p.2| ^ 2 ≤ 4 := by nlinarith [abs_nonneg p.2]
      exact (mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq (abs_nonneg t))
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      exact (Real.exp_pos _).le

private lemma inner_integral_indicator_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) (t : ℝ) :
    ∫ u in Set.Ioo (-1 : ℝ) 1,
        (Set.Ioo (u - 1) (u + 1)).indicator (fun y ↦ Real.exp (t * |y| ^ 2)) x =
      (2 - |x|) * Real.exp (t * |x| ^ 2) := by
  have hfn :
      (fun u : ℝ ↦ (Set.Ioo (u - 1) (u + 1)).indicator (fun y ↦ Real.exp (t * |y| ^ 2)) x) =
        (Set.Ioo (x - 1) (x + 1)).indicator (fun _ ↦ Real.exp (t * |x| ^ 2)) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (x - 1) (x + 1)
    · have hxu : x ∈ Set.Ioo (u - 1) (u + 1) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [hu, hxu]
    · have hxu : x ∉ Set.Ioo (u - 1) (u + 1) := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hu, hxu]
  rw [hfn, setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    Set.Ioo_inter_Ioo, Measure.real, Real.volume_Ioo]
  congr 1
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [max_eq_right (by linarith [hx.1]), min_eq_left (by linarith [hx.2]),
      abs_of_nonneg hx0, ENNReal.toReal_ofReal (by linarith [hx.2])]
    ring
  · rw [max_eq_left (by linarith [hx0]), min_eq_right (by linarith [hx0]),
      abs_of_neg hx0, ENNReal.toReal_ofReal (by linarith [hx.1])]
    ring

private lemma integral_Ioo_neg2_2_fold (t : ℝ) :
    (∫ x in Set.Ioo (-2 : ℝ) 2, (2 - |x|) * Real.exp (t * |x| ^ 2)) =
      2 * ∫ x in Set.Ioc (0 : ℝ) 2, (2 - x) * Real.exp (t * x ^ 2) := by
  let g : ℝ → ℝ := fun x ↦ (2 - |x|) * Real.exp (t * |x| ^ 2)
  have hg_cont : Continuous g :=
    (continuous_const.sub continuous_abs).mul
      (Real.continuous_exp.comp ((continuous_abs.pow 2).const_mul t))
  have hg_int {s : Set ℝ} (hms : MeasurableSet s) (hs : s ⊆ Set.Icc (-2 : ℝ) 2) :
      IntegrableOn g s := by
    have : IsFiniteMeasure (volume.restrict s) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hs)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
    refine Integrable.of_bound hg_cont.aestronglyMeasurable (4 * Real.exp (|t| * 4)) ?_
    filter_upwards [ae_restrict_mem hms] with x hx
    have hmem : x ∈ Set.Icc (-2 : ℝ) 2 := hs hx
    have hxabs : |x| ≤ 2 := abs_le.mpr hmem
    have hsq : |x| ^ 2 ≤ 4 := by nlinarith [abs_nonneg x]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (by linarith [abs_nonneg x]) ?_ (Real.exp_pos _).le (by norm_num)
    rw [Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq (abs_nonneg t))
  have hunion : Set.Ioo (-2 : ℝ) 2 = Set.Ioo (-2 : ℝ) 0 ∪ Set.Ico (0 : ℝ) 2 :=
    (Set.Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Set.Ioo (-2 : ℝ) 0) (Set.Ico (0 : ℝ) 2) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2.1
  have hsplit :
      ∫ x in Set.Ioo (-2 : ℝ) 2, g x =
        (∫ x in Set.Ioo (-2 : ℝ) 0, g x) + (∫ x in Set.Ico (0 : ℝ) 2, g x) := by
    rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ico
      (hg_int measurableSet_Ioo
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num))))
      (hg_int measurableSet_Ico
        (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num))))
  have hneg : ∫ x in Set.Ioo (-2 : ℝ) 0, g x = ∫ x in Set.Ioo (0 : ℝ) 2, g x := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding]
    congr 1; ext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 2
    · have hnx : -x ∈ Set.Ioo (-2 : ℝ) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp [g, hx, hnx]
    · have hnx : -x ∉ Set.Ioo (-2 : ℝ) 0 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [g, hx, hnx]
  rw [hsplit, hneg, MeasureTheory.integral_Ico_eq_integral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← two_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  dsimp only [g]
  rw [abs_of_pos hx.1]

private lemma integral_exp_mul_sq_sub_unif1 (t : ℝ) :
    ∫ q : ℝ × ℝ, Real.exp (t * |q.1 - q.2| ^ 2) ∂(unif1.prod unif1) =
      ∫ x in Set.Ioc (0 : ℝ) 2, Real.exp (t * x ^ 2) * (1 - x / 2) := by
  rw [integral_prod _ (integrable_exp_mul_sq_sub_unif1 t)]
  simp_rw [integral_unif1_eq_half_Ioo, integral_const_mul]
  have hcongr :
      (∫ u in Set.Ioo (-1 : ℝ) 1, ∫ v in Set.Ioo (-1 : ℝ) 1, Real.exp (t * |u - v| ^ 2)) =
      ∫ u in Set.Ioo (-1 : ℝ) 1, ∫ x in Set.Ioo (-2 : ℝ) 2,
        (Set.Ioo (u - 1) (u + 1)).indicator (fun x ↦ Real.exp (t * |x| ^ 2)) x :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ inner_integral_exp_sq_sub hu t
  rw [hcongr, integral_integral_swap (integrable_Fubini_cube_kernel t)]
  have hcongr2 :
      (∫ x in Set.Ioo (-2 : ℝ) 2, ∫ u in Set.Ioo (-1 : ℝ) 1,
        (Set.Ioo (u - 1) (u + 1)).indicator (fun y ↦ Real.exp (t * |y| ^ 2)) x) =
      ∫ x in Set.Ioo (-2 : ℝ) 2, (2 - |x|) * Real.exp (t * |x| ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ inner_integral_indicator_Ioo hx t
  rw [hcongr2, integral_Ioo_neg2_2_fold t, ← mul_assoc, ← mul_assoc,
    ← integral_const_mul ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ * 2)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  ring

/-- **Exact cumulant generating function of $|u_1 - u_1'|^2$** (Section 5.2, Proof of Theorem
`ThmLDPBoundaryCube`): for independent $u_1, u_1' \sim \mathrm{Unif}([-1, 1])$,
$$\Lambda(t) = \log \mathbb{E}\!\left[e^{t |u_1 - u_1'|^2}\right]
  = \log \int_0^2 e^{t x^2}\!\left(1 - \frac{x}{2}\right) dx.$$ -/
theorem cubeSqDistCgf_eq (t : ℝ) :
    cubeSqDistCgf t =
      Real.log (∫ x in Set.Ioc (0 : ℝ) 2, Real.exp (t * x ^ 2) * (1 - x / 2)) := by
  rw [cubeSqDistCgf_def, ProbabilityTheory.cgf, ProbabilityTheory.mgf,
    integral_exp_mul_sq_sub_unif1]

/-- Value of `cubeSqDistCgf` at $t = 0$: $\Lambda(0) = 0$. -/
@[simp]
theorem cubeSqDistCgf_zero : cubeSqDistCgf 0 = 0 := by
  rw [cubeSqDistCgf_def, cgf_zero]

/-! ### 2. Exponential Integrability and Sample-Mean LDP -/

/-- The exponential integrability domain $\mathcal{D}_\Lambda$ of $|u_1 - u_1'|^2$ under
$\mathrm{Unif}([-1, 1]) \otimes \mathrm{Unif}([-1, 1])$ is all of $\mathbb{R}$. -/
theorem integrableExpSet_cubeSqDist :
    ProbabilityTheory.integrableExpSet (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2)
      ((TauCeti.Probability.uniformMeasure (-1) 1).prod
        (TauCeti.Probability.uniformMeasure (-1) 1)) = Set.univ := by
  ext t
  simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact integrable_exp_mul_sq_sub_unif1 t

/-- The origin $0$ lies in the interior of the exponential integrability domain of
$|u_1 - u_1'|^2$ (Section 5.2). -/
theorem zero_mem_interior_integrableExpSet_cubeSqDist :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2)
      ((TauCeti.Probability.uniformMeasure (-1) 1).prod
        (TauCeti.Probability.uniformMeasure (-1) 1))) := by
  rw [integrableExpSet_cubeSqDist, interior_univ]
  exact Set.mem_univ 0

private abbrev infCubeMeasure : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unif1.prod unif1)

private instance instIsProbabilityMeasure_infCubeMeasure :
    IsProbabilityMeasure infCubeMeasure :=
  inferInstance

/-- **Empirical-mean LDP for cube coordinate squared differences** (Section 5.2, Proof of Theorem
`ThmLDPBoundaryCube`): for i.i.d. pairs $(u_k, u_k') \sim \mathrm{Unif}([-1, 1]) \otimes
\mathrm{Unif}([-1, 1])$, the sample averages $S_{n+1} = \frac{1}{n+1} \sum_{k=0}^n |u_k - u_k'|^2$
satisfy an LDP on $\mathbb{R}$ with speed $n + 1$ and good rate function `cramerRate`. -/
theorem hasLDP_cube_sampleMean :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n : ℕ ↦
          (Measure.infinitePi (fun _ : ℕ ↦
            (TauCeti.Probability.uniformMeasure (-1) 1).prod
              (TauCeti.Probability.uniformMeasure (-1) 1))).map
            (fun ω : ℕ → ℝ × ℝ ↦
              ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).1 - (ω k).2| ^ 2))
        (ProbabilityTheory.cramerRate (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2)
          ((TauCeti.Probability.uniformMeasure (-1) 1).prod
            (TauCeti.Probability.uniformMeasure (-1) 1))) ∧
      IsGoodRateFunction
        (ProbabilityTheory.cramerRate (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2)
          ((TauCeti.Probability.uniformMeasure (-1) 1).prod
            (TauCeti.Probability.uniformMeasure (-1) 1))) := by
  let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ |(ω k).1 - (ω k).2| ^ 2
  let ξ₀ : ℝ × ℝ → ℝ := fun q ↦ |q.1 - q.2| ^ 2
  have hξ₀_meas : Measurable ξ₀ := ((continuous_fst.sub continuous_snd).abs.pow 2).measurable
  have hindep : iIndepFun ξ infCubeMeasure := iIndepFun_infinitePi (fun _ ↦ hξ₀_meas)
  have heval (k : ℕ) : infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ ω k) = unif1.prod unif1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ unif1.prod unif1) k
  have hident0 : IdentDistrib (ξ 0) ξ₀ infCubeMeasure (unif1.prod unif1) := by
    refine ⟨(hξ₀_meas.comp (measurable_pi_apply 0)).aemeasurable, hξ₀_meas.aemeasurable, ?_⟩
    have hmap0 : infCubeMeasure.map (ξ 0) = (unif1.prod unif1).map ξ₀ := by
      change infCubeMeasure.map (ξ₀ ∘ fun ω ↦ ω 0) = _
      rw [← Measure.map_map hξ₀_meas (measurable_pi_apply 0), heval 0]
    exact hmap0
  have hident (k : ℕ) : IdentDistrib (ξ k) (ξ 0) infCubeMeasure infCubeMeasure := by
    refine ⟨(hξ₀_meas.comp (measurable_pi_apply k)).aemeasurable,
      (hξ₀_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have hmapk : infCubeMeasure.map (ξ k) = (unif1.prod unif1).map ξ₀ := by
      change infCubeMeasure.map (ξ₀ ∘ fun ω ↦ ω k) = _
      rw [← Measure.map_map hξ₀_meas (measurable_pi_apply k), heval k]
    rw [hmapk, hident0.map_eq]
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (ξ 0) infCubeMeasure) := by
    have hdom : ProbabilityTheory.integrableExpSet (ξ 0) infCubeMeasure =
        ProbabilityTheory.integrableExpSet ξ₀ (unif1.prod unif1) := by
      ext t
      simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq]
      have hcomp :
          (fun ω : ℕ → ℝ × ℝ ↦ Real.exp (t * ξ 0 ω)) =
            (fun q : ℝ × ℝ ↦ Real.exp (t * ξ₀ q)) ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω 0) := rfl
      rw [hcomp, ← heval 0, integrable_map_measure (g := fun q : ℝ × ℝ ↦ Real.exp (t * ξ₀ q))
        (f := fun ω : ℕ → ℝ × ℝ ↦ ω 0)
        ((Real.measurable_exp.comp (measurable_const_mul t)).comp hξ₀_meas).aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable]
    rw [hdom]
    exact zero_mem_interior_integrableExpSet_cubeSqDist
  have hrate : ProbabilityTheory.cramerRate (ξ 0) infCubeMeasure =
      ProbabilityTheory.cramerRate ξ₀ (unif1.prod unif1) :=
    hident0.cramerRate_eq
  have hldp := cramer_ldp_1d hindep hident h0
  rw [hrate] at hldp
  exact hldp

/-! ### 3. Contraction Principle and Theorem `ThmLDPBoundaryCube` -/

private lemma cramerRate_cubeSqDist_eq_top_of_neg {x : ℝ} (hx : x < 0) :
    ProbabilityTheory.cramerRate (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) (unif1.prod unif1) x = ∞ := by
  let ξ₀ : ℝ × ℝ → ℝ := fun q ↦ |q.1 - q.2| ^ 2
  let μ₀ : Measure (ℝ × ℝ) := unif1.prod unif1
  rw [ProbabilityTheory.cramerRate_def, integrableExpSet_cubeSqDist, Set.image_univ]
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  lift b to ℝ≥0 using hb.ne_top
  let t : ℝ := -(((b : ℝ) + 1) / (-x))
  have ht_nonpos : t ≤ 0 := neg_nonpos.mpr (div_nonneg (by positivity) (neg_pos.mpr hx).le)
  have hmgf_le : ProbabilityTheory.mgf ξ₀ μ₀ t ≤ 1 := by
    rw [ProbabilityTheory.mgf]
    calc
      ∫ q, Real.exp (t * ξ₀ q) ∂μ₀ ≤ ∫ _, (1 : ℝ) ∂μ₀ := by
        refine integral_mono (integrable_exp_mul_sq_sub_unif1 t) (integrable_const 1) fun q ↦ ?_
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg ht_nonpos (sq_nonneg _)
      _ = 1 := by simp
  have hmgf_pos : 0 < ProbabilityTheory.mgf ξ₀ μ₀ t :=
    ProbabilityTheory.mgf_pos' (NeZero.ne μ₀) (integrable_exp_mul_sq_sub_unif1 t)
  have hcgf_le : ProbabilityTheory.cgf ξ₀ μ₀ t ≤ 0 :=
    (Real.log_le_log hmgf_pos hmgf_le).trans_eq Real.log_one
  have htx : t * x = (b : ℝ) + 1 := by
    dsimp only [t]
    field_simp [hx.ne]
  have hval : (b : ℝ) < t * x - ProbabilityTheory.cgf ξ₀ μ₀ t := by linarith
  have hpos_val : 0 < t * x - ProbabilityTheory.cgf ξ₀ μ₀ t :=
    lt_of_le_of_lt (by positivity) hval
  refine lt_sSup_iff.mpr ⟨ENNReal.ofReal (t * x - ProbabilityTheory.cgf ξ₀ μ₀ t), ⟨t, rfl⟩, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos_val).mpr hval

private lemma contractedRate_sqrt_cramerRate_eq_cubeRate :
    contractedRate Real.sqrt
        (ProbabilityTheory.cramerRate (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) (unif1.prod unif1)) =
      cubeRate := by
  ext z
  rw [contractedRate_apply, cubeRate_def]
  split_ifs with hz
  · refine le_antisymm ?_ ?_
    · refine le_iInf fun x ↦ le_iInf fun _ ↦ le_iInf fun hxz ↦ ?_
      exact biInf_le _ (show x ∈ Real.sqrt ⁻¹' {z} from hxz)
    · refine le_iInf fun x ↦ le_iInf fun hxz ↦ ?_
      rcases le_or_gt 0 x with hx0 | hxneg
      · exact iInf₂_le_of_le x hx0 (iInf_le _ hxz)
      · rw [cramerRate_cubeSqDist_eq_top_of_neg hxneg]
        exact le_top
  · refine eq_top_iff.mpr (le_iInf fun x ↦ le_iInf fun hxz ↦ ?_)
    exfalso
    exact hz (hxz ▸ Real.sqrt_nonneg x)

private def projCubePair (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω i.1).1),
   WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω i.1).2))

private lemma measurable_projCubePair (n : ℕ) : Measurable (projCubePair n) := by
  unfold projCubePair
  refine Measurable.prodMk ?_ ?_
  · exact (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1))
  · exact (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))

private lemma map_pi_unif1_prod_split (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ unif1.prod unif1)).map
        (fun w : Fin m → ℝ × ℝ ↦ ((fun i ↦ (w i).1), (fun i ↦ (w i).2))) =
      (Measure.pi (fun _ : Fin m ↦ unif1)).prod (Measure.pi (fun _ : Fin m ↦ unif1)) := by
  let φ : (Fin m → ℝ × ℝ) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun w ↦ ((fun i ↦ (w i).1), (fun i ↦ (w i).2))
  have hφ : Measurable φ :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  let π₁ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ unif1)
  let μφ : Measure ((Fin m → ℝ) × (Fin m → ℝ)) :=
    (Measure.pi (fun _ : Fin m ↦ unif1.prod unif1)).map φ
  have huniv_pi : Set.univ.pi (fun _ : Fin m ↦ (Set.univ : Set ℝ)) = Set.univ := by ext; simp
  have hrect (A B : Fin m → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
      (hB : ∀ i, MeasurableSet (B i)) :
      μφ (Set.univ.pi A ×ˢ Set.univ.pi B) = π₁ (Set.univ.pi A) * π₁ (Set.univ.pi B) := by
    dsimp only [μφ, π₁]
    rw [Measure.map_apply hφ ((MeasurableSet.univ_pi hA).prod (MeasurableSet.univ_pi hB))]
    have hpre : φ ⁻¹' (Set.univ.pi A ×ˢ Set.univ.pi B) = Set.univ.pi (fun i ↦ A i ×ˢ B i) := by
      ext w
      simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun ⟨ha, hb⟩ i ↦ ⟨ha i, hb i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    rw [hpre, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod (A i) (B i)
  have hleft (A : Fin m → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) {t : Set (Fin m → ℝ)}
      (ht : MeasurableSet t) :
      μφ (Set.univ.pi A ×ˢ t) = π₁ (Set.univ.pi A) * π₁ t := by
    rcases eq_or_ne (π₁ (Set.univ.pi A)) 0 with h0 | hne
    · have hle : μφ (Set.univ.pi A ×ˢ t) ≤ μφ (Set.univ.pi A ×ˢ Set.univ) :=
        measure_mono (Set.prod_mono_right (Set.subset_univ t))
      have huniv : μφ (Set.univ.pi A ×ˢ Set.univ) = 0 := by
        have h := hrect A (fun _ ↦ Set.univ) hA (fun _ ↦ MeasurableSet.univ)
        simpa [huniv_pi, h0] using h
      rw [le_antisymm (hle.trans_eq huniv) bot_le, h0, zero_mul]
    · have htop : π₁ (Set.univ.pi A) ≠ ⊤ := measure_ne_top π₁ _
      let ν : Measure (Fin m → ℝ) :=
        (π₁ (Set.univ.pi A))⁻¹ • (μφ.restrict (Set.univ.pi A ×ˢ Set.univ)).snd
      have hν_apply {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) :
          ν s = (π₁ (Set.univ.pi A))⁻¹ * μφ (Set.univ.pi A ×ˢ s) := by
        dsimp only [ν]
        rw [smul_apply, smul_eq_mul, Measure.snd_apply hs,
          Measure.restrict_apply (measurable_snd hs)]
        congr 2; ext ⟨a, b⟩; simp [and_comm]
      have hπ : π₁ = ν := Measure.pi_eq fun B hB ↦ by
        rw [hν_apply (MeasurableSet.univ_pi hB), hrect A B hA hB,
          ← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul, Measure.pi_pi]
      calc
        μφ (Set.univ.pi A ×ˢ t) = π₁ (Set.univ.pi A) * ν t := by
          rw [hν_apply ht, ← mul_assoc, ENNReal.mul_inv_cancel hne htop, one_mul]
        _ = π₁ (Set.univ.pi A) * π₁ t := by rw [← hπ]
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  change μφ (s ×ˢ t) = π₁ s * π₁ t
  rcases eq_or_ne (π₁ t) 0 with h0 | hne
  · have hle : μφ (s ×ˢ t) ≤ μφ (Set.univ ×ˢ t) :=
      measure_mono (Set.prod_mono_left (Set.subset_univ s))
    have huniv : μφ (Set.univ ×ˢ t) = 0 := by
      have h := hleft (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ) ht
      simpa [huniv_pi, h0] using h
    rw [le_antisymm (hle.trans_eq huniv) bot_le, h0, mul_zero]
  · have htop : π₁ t ≠ ⊤ := measure_ne_top π₁ _
    let ν : Measure (Fin m → ℝ) := (π₁ t)⁻¹ • (μφ.restrict (Set.univ ×ˢ t)).fst
    have hν_apply {u : Set (Fin m → ℝ)} (hu : MeasurableSet u) :
        ν u = (π₁ t)⁻¹ * μφ (u ×ˢ t) := by
      dsimp only [ν]
      rw [smul_apply, smul_eq_mul, Measure.fst_apply hu,
        Measure.restrict_apply (measurable_fst hu)]
      congr 2; ext ⟨a, b⟩; simp
    have hπ : π₁ = ν := Measure.pi_eq fun A hA ↦ by
      rw [hν_apply (MeasurableSet.univ_pi hA), hleft A hA ht, mul_comm (π₁ (Set.univ.pi A)),
        ← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul, Measure.pi_pi]
    calc
      μφ (s ×ˢ t) = ν s * π₁ t := by
        rw [hν_apply hs, mul_comm ((π₁ t)⁻¹), mul_assoc, ENNReal.inv_mul_cancel hne htop, mul_one]
      _ = π₁ s * π₁ t := by rw [← hπ]

private lemma infCubeMeasure_map_projCubePair (n : ℕ) :
    infCubeMeasure.map (projCubePair n) =
      (linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1)) := by
  let ψ : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
    fun w ↦ ((fun i ↦ (w i).1), (fun i ↦ (w i).2))
  have hψ : Measurable ψ :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  let χ : (ℕ → ℝ × ℝ) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
    fun ω ↦ ((fun i : Fin (n + 1) ↦ (ω i.1).1), (fun i : Fin (n + 1) ↦ (ω i.1).2))
  have hχ : Measurable χ :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))
  have hsub : infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ fun i : Fin (n + 1) ↦ ω i.1) =
      Measure.pi (fun _ : Fin (n + 1) ↦ unif1.prod unif1) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hcoord :
      infCubeMeasure.map χ =
        (Measure.pi (fun _ : Fin (n + 1) ↦ unif1)).prod
          (Measure.pi (fun _ : Fin (n + 1) ↦ unif1)) := by
    have hcomp : χ = ψ ∘ (fun ω : ℕ → ℝ × ℝ ↦ fun i : Fin (n + 1) ↦ ω i.1) := rfl
    rw [hcomp, ← Measure.map_map hψ (Measurable.of_eval fun i ↦ measurable_pi_apply i.1),
      hsub, map_pi_unif1_prod_split]
  let e := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
  have he : Measurable e := WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)
  have hprod_map :
      ((Measure.pi (fun _ : Fin (n + 1) ↦ unif1)).prod
        (Measure.pi (fun _ : Fin (n + 1) ↦ unif1))).map (Prod.map e e) =
      (linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1)) := by
    rw [← Measure.map_prod_map _ _ he he, linfBallUniformMeasure_def]
  have hcomp : projCubePair n = Prod.map e e ∘ χ := rfl
  rw [hcomp, ← Measure.map_map (he.prodMap he) hχ, hcoord, hprod_map]

private lemma linfNormDist_projCubePair_eq_sqrt (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    linfNormDist (n + 1) (projCubePair n ω).1 (projCubePair n ω).2 =
      Real.sqrt (((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).1 - (ω k).2| ^ 2) := by
  rw [linfNormDist_def, EuclideanSpace.norm_eq]
  have hsum :
      ∑ i : Fin (n + 1), ‖((projCubePair n ω).1 - (projCubePair n ω).2) i‖ ^ 2 =
        ∑ k ∈ Finset.range (n + 1), |(ω k).1 - (ω k).2| ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [projCubePair, Real.norm_eq_abs]
  rw [hsum, Nat.cast_add, Nat.cast_one,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]

private lemma map_linfNormDist_eq_map_sqrt_sampleMean (n : ℕ) :
    ((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))).map
        (fun p ↦ linfNormDist (n + 1) p.1 p.2) =
      (infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦
        ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).1 - (ω k).2| ^ 2)).map Real.sqrt := by
  have hdist_meas :
      Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        linfNormDist (n + 1) p.1 p.2) := by
    simp_rw [linfNormDist_def]
    exact measurable_const.mul (continuous_fst.sub continuous_snd).norm.measurable
  have hmean_meas :
      Measurable (fun ω : ℕ → ℝ × ℝ ↦
        ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).1 - (ω k).2| ^ 2) :=
    measurable_const.mul (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
      (((continuous_fst.sub continuous_snd).abs.pow 2).measurable.comp (measurable_pi_apply k)))
  rw [← infCubeMeasure_map_projCubePair n,
    Measure.map_map hdist_meas (measurable_projCubePair n),
    Measure.map_map Real.continuous_sqrt.measurable hmean_meas]
  congr 1; ext ω
  exact linfNormDist_projCubePair_eq_sqrt n ω

private theorem ldp_cube_dist_and_goodRate :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n ↦ ((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))).map
          (fun p ↦ linfNormDist (n + 1) p.1 p.2))
        cubeRate ∧
      IsGoodRateFunction cubeRate := by
  obtain ⟨hldp_mean, hgood_mean⟩ := hasLDP_cube_sampleMean
  have hcontr := ldp_contraction_principle hldp_mean hgood_mean Real.continuous_sqrt
  rw [contractedRate_sqrt_cramerRate_eq_cubeRate] at hcontr
  simp_rw [map_linfNormDist_eq_map_sqrt_sampleMean]
  exact hcontr

/-- **Goodness of the cube large-deviation rate function** (Theorem `ThmLDPBoundaryCube`,
lines 289–304): `cubeRate` is lower semicontinuous with compact sublevel sets. -/
theorem isGoodRateFunction_cubeRate : IsGoodRateFunction cubeRate :=
  ldp_cube_dist_and_goodRate.2

/-- **Large deviation principle for the distance between two random points in the cube**
(Theorem `ThmLDPBoundaryCube`, lines 289–304; Section 5.2, lines 1280–1305): for independent
$X^{(n+1)}, Y^{(n+1)} \sim \mathrm{Unif}(B_\infty^{n+1})$, the normalized Euclidean distances
$(n + 1)^{-1/2} \|X^{(n+1)} - Y^{(n+1)}\|_2$ satisfy an LDP on $\mathbb{R}$ with speed $n + 1$
and good rate function `cubeRate`. -/
theorem hasLDP_cube_dist :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ ((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))).map
        (fun p ↦ linfNormDist (n + 1) p.1 p.2))
      cubeRate :=
  ldp_cube_dist_and_goodRate.1

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  rcases le_total a b with hab | hba
  · have hsqrt : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a]
  · have hsqrt : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg b]

private lemma measurable_cubeCouplingBallPair (n : ℕ) :
    Measurable (cubeCouplingBallPair n) := by
  have hfun : cubeCouplingBallPair n = fun ω : cubeCouplingSpace n ↦
      (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).1),
       WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).2)) :=
    funext (cubeCouplingBallPair_def n)
  rw [hfun]
  refine Measurable.prodMk ?_ ?_
  · exact (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      (Measurable.of_eval fun i ↦
        measurable_fst.comp ((measurable_pi_apply i.1).comp measurable_fst))
  · exact (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      (Measurable.of_eval fun i ↦
        measurable_snd.comp ((measurable_pi_apply i.1).comp measurable_fst))

private lemma measurable_cubeCouplingSpherePair (n : ℕ) :
    Measurable (cubeCouplingSpherePair n) := by
  have hfun : cubeCouplingSpherePair n = fun ω : cubeCouplingSpace n ↦
      (WithLp.toLp 2 (fun i : Fin (n + 1) ↦
        if i = ω.2.1.1 then (if ω.2.1.2 then (1 : ℝ) else (-1 : ℝ)) else (ω.1 i.1).1),
       WithLp.toLp 2 (fun i : Fin (n + 1) ↦
        if i = ω.2.2.1 then (if ω.2.2.2 then (1 : ℝ) else (-1 : ℝ)) else (ω.1 i.1).2)) := by
    funext ω
    rw [cubeCouplingSpherePair_def, cubeBoundaryFacet_def, cubeBoundaryFacet_def]
  rw [hfun]
  refine Measurable.prodMk ?_ ?_
  · refine (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
    have h1 : MeasurableSet {ω : cubeCouplingSpace n | i = ω.2.1.1} := by
      have h1' : MeasurableSet {ω : cubeCouplingSpace n | ω.2.1.1 = i} :=
        (measurable_fst.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton i)
      convert h1' using 1
      ext ω; exact eq_comm
    have h2 : MeasurableSet {ω : cubeCouplingSpace n | ω.2.1.2 = true} :=
      (measurable_snd.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton true)
    exact Measurable.ite h1 (Measurable.ite h2 measurable_const measurable_const)
      (measurable_fst.comp ((measurable_pi_apply i.1).comp measurable_fst))
  · refine (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
    have h1 : MeasurableSet {ω : cubeCouplingSpace n | i = ω.2.2.1} := by
      have h1' : MeasurableSet {ω : cubeCouplingSpace n | ω.2.2.1 = i} :=
        (measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton i)
      convert h1' using 1
      ext ω; exact eq_comm
    have h2 : MeasurableSet {ω : cubeCouplingSpace n | ω.2.2.2 = true} :=
      (measurable_snd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true)
    exact Measurable.ite h1 (Measurable.ite h2 measurable_const measurable_const)
      (measurable_snd.comp ((measurable_pi_apply i.1).comp measurable_fst))

/-- **Large deviation principle for the distance between two random points on the cube
boundary** (Theorem `ThmLDPBoundaryCube`, lines 289–304; Section 5.2, lines 1299–1305): for
independent $\tilde{X}^{(n+1)}, \tilde{Y}^{(n+1)} \sim \mathrm{Unif}(\partial B_\infty^{n+1})$,
the normalized Euclidean distances $(n + 1)^{-1/2} \|\tilde{X}^{(n+1)} - \tilde{Y}^{(n+1)}\|_2$
satisfy an LDP on $\mathbb{R}$ with speed $n + 1$ and good rate function `cubeRate`. -/
theorem hasLDP_cubeSphere_dist :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ ((linfSphereUniformMeasure (n + 1)).prod
        (linfSphereUniformMeasure (n + 1))).map
        (fun p ↦ linfNormDist (n + 1) p.1 p.2))
      cubeRate := by
  let distFn (n : ℕ)
      (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
    linfNormDist (n + 1) p.1 p.2
  have hdist_meas (n : ℕ) : Measurable (distFn n) := by
    simp_rw [distFn, linfNormDist_def]
    exact measurable_const.mul (continuous_fst.sub continuous_snd).norm.measurable
  let Y (n : ℕ) (ω : cubeCouplingSpace n) : ℝ := distFn n (cubeCouplingBallPair n ω)
  let Z (n : ℕ) (ω : cubeCouplingSpace n) : ℝ := distFn n (cubeCouplingSpherePair n ω)
  have hY_meas (n : ℕ) : Measurable (Y n) :=
    (hdist_meas n).comp (measurable_cubeCouplingBallPair n)
  have hZ_meas (n : ℕ) : Measurable (Z n) :=
    (hdist_meas n).comp (measurable_cubeCouplingSpherePair n)
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    push_cast
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbound_tendsto :
      Tendsto (fun n : ℕ ↦ Real.sqrt (8 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 8 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt
  have heq : AreExponentiallyEquivalent atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      cubeCouplingMeasure Y Z := by
    rw [areExponentiallyEquivalent_def]
    intro δ hδ
    have hzero : ∀ᶠ n : ℕ in atTop,
        (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (cubeCouplingMeasure n {ω | δ < dist (Y n ω) (Z n ω)}) = ⊥ := by
      filter_upwards [hbound_tendsto.eventually (gt_mem_nhds hδ)] with n hn
      have hcoup := (lem_cube_coupling n).2.2.2
      have hae : ∀ᵐ ω ∂cubeCouplingMeasure n, dist (Y n ω) (Z n ω) ≤ δ := by
        filter_upwards [hcoup] with ω hω
        have hS1 : 0 ≤ cubeSampleMean (n + 1)
            (cubeCouplingBallPair n ω).1 (cubeCouplingBallPair n ω).2 := by
          rw [cubeSampleMean_def]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hS2 : 0 ≤ cubeSampleMean (n + 1)
            (cubeCouplingSpherePair n ω).1 (cubeCouplingSpherePair n ω).2 := by
          rw [cubeSampleMean_def]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hdist_le : dist (Y n ω) (Z n ω) ≤ Real.sqrt (8 / ((n + 1 : ℕ) : ℝ)) := by
          dsimp only [Y, Z, distFn]
          rw [Real.dist_eq, linfNormDist_eq_sqrt_cubeSampleMean,
            linfNormDist_eq_sqrt_cubeSampleMean]
          exact (abs_sqrt_sub_sqrt_le hS1 hS2).trans (Real.sqrt_le_sqrt hω)
        exact hdist_le.trans hn.le
      rw [ae_iff] at hae
      have hnull : cubeCouplingMeasure n {ω | δ < dist (Y n ω) (Z n ω)} = 0 :=
        measure_mono_null (fun ω hω ↦ not_le.mpr hω) hae
      have hpos : (0 : ℝ) < ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) := by positivity
      rw [hnull, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos)]
    rw [limsup_congr hzero, limsup_const_bot]
  have hY_map (n : ℕ) :
      (cubeCouplingMeasure n).map (Y n) =
        ((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))).map
          (distFn n) := by
    have hcomp : Y n = distFn n ∘ cubeCouplingBallPair n := rfl
    rw [hcomp, ← Measure.map_map (hdist_meas n) (measurable_cubeCouplingBallPair n),
      (lem_cube_coupling n).2.1.map_eq]
  have hZ_map (n : ℕ) :
      (cubeCouplingMeasure n).map (Z n) =
        ((linfSphereUniformMeasure (n + 1)).prod (linfSphereUniformMeasure (n + 1))).map
          (distFn n) := by
    have hcomp : Z n = distFn n ∘ cubeCouplingSpherePair n := rfl
    rw [hcomp, ← Measure.map_map (hdist_meas n) (measurable_cubeCouplingSpherePair n),
      (lem_cube_coupling n).2.2.1.map_eq]
  have hY_ldp : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (cubeCouplingMeasure n).map (Y n)) cubeRate := by
    simp_rw [hY_map]
    exact hasLDP_cube_dist
  have hZ_ldp := ldp_of_exponentially_equivalent hε hY_meas hZ_meas heq
    isGoodRateFunction_cubeRate hY_ldp
  simp_rw [hZ_map] at hZ_ldp
  exact hZ_ldp

end Papers.arxiv_2512_24367
