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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2512_24367.Defs

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Central Limit Theorem for the $n$-Dimensional Cube and Its Boundary

Formalization of Section 4.2 (`Subsection:CLTCube`) and Theorem `Thm:CLTforCube` of
`arXiv:2512.24367v2`:

1. Exact second and fourth moments and variance of $|u - u'|^2$ for independent
   $u, u' \sim \mathrm{Unif}([-1, 1])$, establishing $\mathbb{E}[|u - u'|^2] = 2/3$,
   $\mathbb{E}[|u - u'|^4] = 16/15$, and $\mathrm{Var}[|u - u'|^2] = 28/45$.
2. Central limit theorem `clt_linfBall` for the normalized Euclidean distance
   $n^{-1/2} \|X^{(n)} - Y^{(n)}\|_2$ between two independent random points uniformly distributed
   on the unit cube $B_\infty^n = [-1, 1]^n$, via the classical CLT for
   $S_n = \frac{1}{n} \sum_{i=1}^n |u_i - u_i'|^2$ and the delta method applied to $f(x) = \sqrt{x}$
   at $\mu = 2/3$.
3. Explicit coupling between $(X^{(n)}, Y^{(n)}) \sim \mathrm{Unif}(B_\infty^n)$ and
   $(\tilde{X}^{(n)}, \tilde{Y}^{(n)}) \sim \mathrm{Unif}(\partial B_\infty^n)$, the deterministic
   bound $|S_n - \tilde{S}_n| \le 8 / n$, asymptotic equivalence in distribution via the strong
   law of large numbers, and the boundary central limit theorem `clt_linfSphere`.

## Main declarations

- `Papers.arxiv_2512_24367.isProbabilityMeasure_linfBallUniformMeasure`,
  `Papers.arxiv_2512_24367.isProbabilityMeasure_linfSphereUniformMeasure`: probability measure
  instances proved as theorems for `linfBallUniformMeasure` and `linfSphereUniformMeasure`.
- `Papers.arxiv_2512_24367.integral_sq_sub_uniform`,
  `Papers.arxiv_2512_24367.integral_four_sub_uniform`,
  `Papers.arxiv_2512_24367.variance_sq_sub_uniform`: moments and variance of $|u - u'|^2$ for
  independent uniform coordinates on $[-1, 1]$.
- `Papers.arxiv_2512_24367.cubeSampleMean`, `Papers.arxiv_2512_24367.clt_linfBall`: sample
  mean representation and CLT on the solid cube $B_\infty^{n+1}$.
- `Papers.arxiv_2512_24367.cubeCouplingSpace`, `Papers.arxiv_2512_24367.cubeCouplingMeasure`,
  `Papers.arxiv_2512_24367.isProbabilityMeasure_cubeCouplingMeasure`,
  `Papers.arxiv_2512_24367.cubeCouplingBallPair`,
  `Papers.arxiv_2512_24367.cubeCouplingSpherePair`,
  `Papers.arxiv_2512_24367.hasLaw_cubeCouplingBallPair`,
  `Papers.arxiv_2512_24367.hasLaw_cubeCouplingSpherePair`,
  `Papers.arxiv_2512_24367.abs_cube_sample_mean_sub_le`,
  `Papers.arxiv_2512_24367.lem_cube_coupling`,
  `Papers.arxiv_2512_24367.asympEquivInDist_linfBall_linfSphere`,
  `Papers.arxiv_2512_24367.clt_linfSphere`: cube-to-boundary coupling (Lemma
  `LemCubeCoupling`), sample-mean perturbation bound, asymptotic equivalence in distribution, and
  CLT on $\partial B_\infty^{n+1}$.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 1.1, Theorem `Thm:CLTforCube` (lines 209–216): `clt_linfBall`, `clt_linfSphere`.
  - Section 4.2, `Subsection:CLTCube` (lines 942–1048): `integral_sq_sub_uniform`,
    `integral_four_sub_uniform`, `variance_sq_sub_uniform`, `cubeSampleMean`, `clt_linfBall`,
    `cubeCouplingSpace`, `cubeCouplingMeasure`, `isProbabilityMeasure_cubeCouplingMeasure`,
    `cubeCouplingBallPair`, `cubeCouplingSpherePair`, `hasLaw_cubeCouplingBallPair`,
    `hasLaw_cubeCouplingSpherePair`, `abs_cube_sample_mean_sub_le`, `lem_cube_coupling`,
    `asympEquivInDist_linfBall_linfSphere`, `clt_linfSphere`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_24367

private abbrev unif1 : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1

private instance instIsProbabilityMeasure_unif1 : IsProbabilityMeasure unif1 :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

private lemma isProbabilityMeasure_linfBallUniformMeasure_aux (n : ℕ) :
    IsProbabilityMeasure (linfBallUniformMeasure n) := by
  rw [linfBallUniformMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable).mpr inferInstance

/-- The uniform probability measure on $B_\infty^n$ is a probability measure. -/
theorem isProbabilityMeasure_linfBallUniformMeasure (n : ℕ) :
    IsProbabilityMeasure (linfBallUniformMeasure n) :=
  isProbabilityMeasure_linfBallUniformMeasure_aux n

/-! ### 1. Moments and Variance of $|u - u'|^2$ for $u, u' \sim \mathrm{Unif}([-1, 1])$ -/

private lemma integral_pow_unif1 (k : ℕ) :
    ∫ x, x ^ k ∂unif1 = ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (2 * ((k : ℝ) + 1)) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
    _root_.integral_pow, smul_eq_mul]
  field_simp
  ring

private lemma integrable_pow_unif1 (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) unif1 :=
  TauCeti.Probability.integrable_uniformMeasure ((continuous_pow k).integrableOn_Ioc)

private lemma memLp_sq_sub_unif1_prod :
    MemLp (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) 2 (unif1.prod unif1) := by
  refine MemLp.of_bound ?_ 4 ?_
  · exact (((continuous_fst.sub continuous_snd).abs.pow 2).measurable).aestronglyMeasurable
  · have hae1 : ∀ᵐ x ∂unif1, x ∈ Set.Ioc (-1 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hae := Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc) |>.mpr
      (hae1.mono fun x hx ↦ hae1.mono fun y hy ↦ ⟨hx, hy⟩)
    filter_upwards [hae] with q hq
    have hx : |q.1| ≤ 1 := abs_le.mpr ⟨hq.1.1.le, hq.1.2⟩
    have hy : |q.2| ≤ 1 := abs_le.mpr ⟨hq.2.1.le, hq.2.2⟩
    have hxy : |q.1 - q.2| ≤ 2 := (abs_sub q.1 q.2).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (q.1 - q.2)]

private lemma integral_sq_sub_uniform_aux :
    ∫ q : ℝ × ℝ, |q.1 - q.2| ^ 2 ∂(unif1.prod unif1) = 2 / 3 := by
  let f20 : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 * 1
  let f11 : ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2
  let f02 : ℝ × ℝ → ℝ := fun q ↦ 1 * q.2 ^ 2
  have h1 : Integrable f20 (unif1.prod unif1) :=
    (integrable_pow_unif1 2).mul_prod (integrable_const 1)
  have h2 : Integrable f11 (unif1.prod unif1) := by
    simpa [f11] using (integrable_pow_unif1 1).mul_prod (integrable_pow_unif1 1)
  have h3 : Integrable f02 (unif1.prod unif1) :=
    (integrable_const 1).mul_prod (integrable_pow_unif1 2)
  have h12 : Integrable (fun q ↦ f20 q - 2 * f11 q) (unif1.prod unif1) :=
    h1.sub (h2.const_mul 2)
  have heq : (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) =
      fun q ↦ (f20 q - 2 * f11 q) + f02 q := by
    ext q
    dsimp only [f20, f11, f02]
    rw [sq_abs]
    ring
  rw [heq, integral_add h12 h3, integral_sub h1 (h2.const_mul 2), integral_const_mul]
  dsimp only [f20, f11, f02]
  rw [integral_prod_mul (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
    integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y ^ 2)]
  have hm0 : ∫ _x : ℝ, (1 : ℝ) ∂unif1 = 1 := by simp
  have hm1 : ∫ x : ℝ, x ∂unif1 = 0 := by
    simpa using integral_pow_unif1 1
  have hm2 : ∫ x : ℝ, x ^ 2 ∂unif1 = 1 / 3 := by
    rw [integral_pow_unif1 2]; norm_num
  rw [hm0, hm1, hm2]; norm_num

/-- First moment $\mathbb{E}[|u - u'|^2] = 2/3$ for independent
$u, u' \sim \mathrm{Unif}([-1, 1])$. -/
theorem integral_sq_sub_uniform :
    ∫ q : ℝ × ℝ, |q.1 - q.2| ^ 2 ∂((TauCeti.Probability.uniformMeasure (-1) 1).prod
      (TauCeti.Probability.uniformMeasure (-1) 1)) = 2 / 3 :=
  integral_sq_sub_uniform_aux

private lemma integral_four_sub_uniform_aux :
    ∫ q : ℝ × ℝ, |q.1 - q.2| ^ 4 ∂(unif1.prod unif1) = 16 / 15 := by
  let f40 : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 4 * 1
  let f31 : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 3 * q.2
  let f22 : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 * q.2 ^ 2
  let f13 : ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2 ^ 3
  let f04 : ℝ × ℝ → ℝ := fun q ↦ 1 * q.2 ^ 4
  have h40 : Integrable f40 (unif1.prod unif1) :=
    (integrable_pow_unif1 4).mul_prod (integrable_const 1)
  have h31 : Integrable f31 (unif1.prod unif1) := by
    simpa [f31] using (integrable_pow_unif1 3).mul_prod (integrable_pow_unif1 1)
  have h22 : Integrable f22 (unif1.prod unif1) :=
    (integrable_pow_unif1 2).mul_prod (integrable_pow_unif1 2)
  have h13 : Integrable f13 (unif1.prod unif1) := by
    simpa [f13] using (integrable_pow_unif1 1).mul_prod (integrable_pow_unif1 3)
  have h04 : Integrable f04 (unif1.prod unif1) :=
    (integrable_const 1).mul_prod (integrable_pow_unif1 4)
  have h40_31 : Integrable (fun q ↦ f40 q - 4 * f31 q) (unif1.prod unif1) :=
    h40.sub (h31.const_mul 4)
  have h40_22 : Integrable (fun q ↦ (f40 q - 4 * f31 q) + 6 * f22 q) (unif1.prod unif1) :=
    h40_31.add (h22.const_mul 6)
  have h40_13 :
      Integrable (fun q ↦ ((f40 q - 4 * f31 q) + 6 * f22 q) - 4 * f13 q) (unif1.prod unif1) :=
    h40_22.sub (h13.const_mul 4)
  have heq : (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 4) =
      fun q ↦ (((f40 q - 4 * f31 q) + 6 * f22 q) - 4 * f13 q) + f04 q := by
    ext q
    dsimp only [f40, f31, f22, f13, f04]
    have hsq : |q.1 - q.2| ^ 4 = (|q.1 - q.2| ^ 2) ^ 2 := by ring
    rw [hsq, sq_abs]
    ring
  rw [heq, integral_add h40_13 h04, integral_sub h40_22 (h13.const_mul 4),
    integral_add h40_31 (h22.const_mul 6), integral_sub h40 (h31.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul]
  dsimp only [f40, f31, f22, f13, f04]
  rw [integral_prod_mul (fun x : ℝ ↦ x ^ 4) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (fun x : ℝ ↦ x ^ 3) (fun y : ℝ ↦ y),
    integral_prod_mul (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2),
    integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y ^ 3),
    integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y ^ 4)]
  have hm0 : ∫ _x : ℝ, (1 : ℝ) ∂unif1 = 1 := by simp
  have hm1 : ∫ x : ℝ, x ∂unif1 = 0 := by simpa using integral_pow_unif1 1
  have hm2 : ∫ x : ℝ, x ^ 2 ∂unif1 = 1 / 3 := by rw [integral_pow_unif1 2]; norm_num
  have hm3 : ∫ x : ℝ, x ^ 3 ∂unif1 = 0 := by rw [integral_pow_unif1 3]; norm_num
  have hm4 : ∫ x : ℝ, x ^ 4 ∂unif1 = 1 / 5 := by rw [integral_pow_unif1 4]; norm_num
  rw [hm0, hm1, hm2, hm3, hm4]; norm_num

/-- Second moment $\mathbb{E}[|u - u'|^4] = 16/15$ for independent
$u, u' \sim \mathrm{Unif}([-1, 1])$. -/
theorem integral_four_sub_uniform :
    ∫ q : ℝ × ℝ, |q.1 - q.2| ^ 4 ∂((TauCeti.Probability.uniformMeasure (-1) 1).prod
      (TauCeti.Probability.uniformMeasure (-1) 1)) = 16 / 15 :=
  integral_four_sub_uniform_aux

private lemma variance_sq_sub_uniform_aux :
    Var[fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2; unif1.prod unif1] = 28 / 45 := by
  rw [variance_eq_sub memLp_sq_sub_unif1_prod]
  have hsq : (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) ^ 2 = fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 4 := by
    ext q; simp only [Pi.pow_apply]; ring
  rw [hsq, integral_four_sub_uniform_aux, integral_sq_sub_uniform_aux]
  norm_num

/-- Variance $\mathrm{Var}[|u - u'|^2] = 28/45$ for independent
$u, u' \sim \mathrm{Unif}([-1, 1])$. -/
theorem variance_sq_sub_uniform :
    Var[fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2;
      (TauCeti.Probability.uniformMeasure (-1) 1).prod
        (TauCeti.Probability.uniformMeasure (-1) 1)] = 28 / 45 :=
  variance_sq_sub_uniform_aux

/-! ### 2. Sample-Mean Representation and Solid-Cube Central Limit Theorem -/

/-- Coordinatewise mean squared distance $S_n(x, y) = \frac{1}{n} \sum_{i=1}^n |x_i - y_i|^2$
between two points $x, y \in \mathbb{R}^n$. -/
def cubeSampleMean (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, |x i - y i| ^ 2

/-- Definitional expansion of `cubeSampleMean`. -/
theorem cubeSampleMean_def (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    cubeSampleMean n x y = (n : ℝ)⁻¹ * ∑ i : Fin n, |x i - y i| ^ 2 := by
  unfold cubeSampleMean; rfl

private lemma linfNormDist_eq_sqrt_cubeSampleMean_aux (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    linfNormDist n x y = Real.sqrt (cubeSampleMean n x y) := by
  rw [linfNormDist_def, cubeSampleMean_def, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖(x - y) i‖ ^ 2 = ∑ i : Fin n, |x i - y i| ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs]
  rw [hsum, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n))]
  congr 1
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, Real.sqrt_inv]

/-- Normalized Euclidean distance on the cube equals $\sqrt{S_n(x, y)}$. -/
theorem linfNormDist_eq_sqrt_cubeSampleMean (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    linfNormDist n x y = Real.sqrt (cubeSampleMean n x y) :=
  linfNormDist_eq_sqrt_cubeSampleMean_aux n x y

private abbrev infCubeMeasure : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unif1.prod unif1)

private instance instIsProbabilityMeasure_infCubeMeasure :
    IsProbabilityMeasure infCubeMeasure :=
  inferInstance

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
  symm
  refine Measure.prod_eq_generateFrom
    (μ := Measure.pi fun _ : Fin m ↦ unif1) (ν := Measure.pi fun _ : Fin m ↦ unif1)
    generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi
    (Measure.FiniteSpanningSetsIn.pi fun _ ↦ unif1.toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun _ ↦ unif1.toFiniteSpanningSetsIn) ?_
  rintro X ⟨A, hA, rfl⟩ Y ⟨B, hB, rfl⟩
  have hA' : ∀ i, MeasurableSet (A i) := fun i ↦ hA i (Set.mem_univ i)
  have hB' : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
  rw [Measure.map_apply hφ ((MeasurableSet.univ_pi hA').prod (MeasurableSet.univ_pi hB'))]
  have hpre : φ ⁻¹' (Set.univ.pi A ×ˢ Set.univ.pi B) = Set.univ.pi (fun i ↦ A i ×ˢ B i) := by
    ext w
    simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun ⟨ha, hb⟩ i ↦ ⟨ha i, hb i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hpre, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod (A i) (B i)

private lemma infCubeMeasure_map_coordPair (m : ℕ) :
    infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ ((fun i : Fin m ↦ (ω i.1).1),
        (fun i : Fin m ↦ (ω i.1).2))) =
      (Measure.pi (fun _ : Fin m ↦ unif1)).prod (Measure.pi (fun _ : Fin m ↦ unif1)) := by
  let ψ : (Fin m → ℝ × ℝ) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun w ↦ ((fun i ↦ (w i).1), (fun i ↦ (w i).2))
  have hψ : Measurable ψ :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hinj : Function.Injective (fun i : Fin m ↦ (i : ℕ)) := Fin.val_injective
  have hsub : infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ fun i : Fin m ↦ ω i.1) =
      Measure.pi (fun _ : Fin m ↦ unif1.prod unif1) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi]
  have hcomp : (fun ω : ℕ → ℝ × ℝ ↦ ((fun i : Fin m ↦ (ω i.1).1), (fun i : Fin m ↦ (ω i.1).2))) =
      ψ ∘ (fun ω : ℕ → ℝ × ℝ ↦ fun i : Fin m ↦ ω i.1) := rfl
  rw [hcomp, ← Measure.map_map hψ (Measurable.of_eval fun i ↦ measurable_pi_apply i.1),
    hsub, map_pi_unif1_prod_split]

private lemma infCubeMeasure_map_projCubePair (n : ℕ) :
    infCubeMeasure.map (projCubePair n) =
      (linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1)) := by
  let e := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
  have he : Measurable e := WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)
  have hprod_map :
      ((Measure.pi (fun _ : Fin (n + 1) ↦ unif1)).prod
        (Measure.pi (fun _ : Fin (n + 1) ↦ unif1))).map (Prod.map e e) =
      (linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1)) := by
    rw [← Measure.map_prod_map _ _ he he, linfBallUniformMeasure_def]
  have hcoord : Measurable (fun ω : ℕ → ℝ × ℝ ↦
      ((fun i : Fin (n + 1) ↦ (ω i.1).1), (fun i : Fin (n + 1) ↦ (ω i.1).2))) :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))
  have hmap2 := Measure.map_map (μ := infCubeMeasure) (he.prodMap he) hcoord
  change infCubeMeasure.map
      (Prod.map e e ∘ (fun ω : ℕ → ℝ × ℝ ↦ ((fun i : Fin (n + 1) ↦ (ω i.1).1),
        (fun i : Fin (n + 1) ↦ (ω i.1).2)))) =
    (linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))
  rw [← hmap2, infCubeMeasure_map_coordPair, hprod_map]

private lemma cubeSampleMean_projCubePair (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    cubeSampleMean (n + 1) (projCubePair n ω).1 (projCubePair n ω).2 =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).1 - (ω k).2| ^ 2 := by
  rw [cubeSampleMean_def]
  dsimp only [projCubePair, WithLp.ofLp_toLp]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ |(ω k).1 - (ω k).2| ^ 2) (n + 1)]

private lemma clt_infCube_sampleMean :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (cubeSampleMean (n + 1) (projCubePair n ω).1 (projCubePair n ω).2 - 2 / 3))
      atTop (id : ℝ → ℝ) (fun _ ↦ infCubeMeasure) (gaussianReal 0 (28 / 45)) := by
  let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ |(ω k).1 - (ω k).2| ^ 2
  have hξ_meas : Measurable (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) :=
    ((continuous_fst.sub continuous_snd).abs.pow 2).measurable
  have hindep : iIndepFun ξ infCubeMeasure :=
    iIndepFun_infinitePi (fun _ ↦ hξ_meas)
  have heval (k : ℕ) : infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ ω k) = unif1.prod unif1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ unif1.prod unif1) k
  have hident (k : ℕ) : IdentDistrib (ξ k) (ξ 0) infCubeMeasure infCubeMeasure := by
    refine ⟨(hξ_meas.comp (measurable_pi_apply k)).aemeasurable,
      (hξ_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have hk : infCubeMeasure.map (ξ k) =
        (unif1.prod unif1).map (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) := by
      change infCubeMeasure.map ((fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) ∘ fun ω ↦ ω k) = _
      rw [← Measure.map_map hξ_meas (measurable_pi_apply k), heval k]
    have h0 : infCubeMeasure.map (ξ 0) =
        (unif1.prod unif1).map (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) := by
      change infCubeMeasure.map ((fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) ∘ fun ω ↦ ω 0) = _
      rw [← Measure.map_map hξ_meas (measurable_pi_apply 0), heval 0]
    rw [hk, h0]
  have hLp : MemLp (ξ 0) 2 infCubeMeasure := by
    have hcomp : ξ 0 = (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω 0) := rfl
    rw [hcomp]
    refine (memLp_map_measure_iff ?_ (measurable_pi_apply 0).aemeasurable).mp ?_
    · rw [heval 0]; exact memLp_sq_sub_unif1_prod.aestronglyMeasurable
    · rw [heval 0]; exact memLp_sq_sub_unif1_prod
  have hmean : ∫ ω, ξ 0 ω ∂infCubeMeasure = 2 / 3 := by
    have hmap_int :
        ∫ y, |y.1 - y.2| ^ 2 ∂(infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ ω 0)) =
          ∫ ω, |(ω 0).1 - (ω 0).2| ^ 2 ∂infCubeMeasure := by
      refine integral_map (measurable_pi_apply 0).aemeasurable ?_
      rw [heval 0]; exact memLp_sq_sub_unif1_prod.aestronglyMeasurable
    change ∫ ω, |(ω 0).1 - (ω 0).2| ^ 2 ∂infCubeMeasure = 2 / 3
    rw [← hmap_int, heval 0, integral_sq_sub_uniform]
  have hvar : Var[ξ 0; infCubeMeasure].toNNReal = (28 / 45 : ℝ≥0) := by
    have hv : Var[ξ 0; infCubeMeasure] = 28 / 45 := by
      have hmap_var :
          Var[fun y : ℝ × ℝ ↦ |y.1 - y.2| ^ 2; infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ ω 0)] =
            Var[fun ω : ℕ → ℝ × ℝ ↦ |(ω 0).1 - (ω 0).2| ^ 2; infCubeMeasure] := by
        refine variance_map ?_ (measurable_pi_apply 0).aemeasurable
        rw [heval 0]; exact memLp_sq_sub_unif1_prod.aestronglyMeasurable.aemeasurable
      change Var[fun ω : ℕ → ℝ × ℝ ↦ |(ω 0).1 - (ω 0).2| ^ 2; infCubeMeasure] = 28 / 45
      rw [← hmap_var, heval 0, variance_sq_sub_uniform]
    apply NNReal.coe_injective
    rw [hv, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have h1d := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 (28 / 45 : ℝ≥0)) (Y := id)
    (hvar ▸ HasLaw.id) hLp hindep hident
  have hsucc := h1d.comp_tendsto (tendsto_add_atTop_nat 1)
  refine hsucc.congr' (fun n ↦ ?_) (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    EventuallyEq.rfl
  · simp_rw [cubeSampleMean_projCubePair]
    refine (measurable_const.mul ((measurable_const.mul
      (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
        hξ_meas.comp (measurable_pi_apply k))).sub_const _)).aemeasurable
  · dsimp only
    rw [cubeSampleMean_projCubePair, hmean]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hs : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹) =
        (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
      calc
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹)
            = (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
                (((n + 1 : ℕ) : ℝ)⁻¹) * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
              field_simp [hs]
        _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹) * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
              rw [Real.mul_self_sqrt hpos.le]
        _ = (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
              field_simp [hpos.ne', hs]
    have h1 : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ) =
        Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [← hsq]; field_simp [hs, hpos.ne']
    calc
      (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (n + 1), ξ k ω - ((n + 1 : ℕ) : ℝ) * (2 / 3))
          = (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω -
              ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ)) * (2 / 3) := by ring
      _ = Real.sqrt ((n + 1 : ℕ) : ℝ) *
            (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω - 2 / 3) := by
          rw [h1, ← hsq]; ring

private lemma clt_infCube_dist :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) (projCubePair n ω).1 (projCubePair n ω).2 - Real.sqrt (2 / 3)))
      atTop (id : ℝ → ℝ) (fun _ ↦ infCubeMeasure) (gaussianReal 0 (7 / 30 : ℝ≥0)) := by
  let r : ℕ → ℝ := fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hr : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let c : ℝ := 1 / (2 * Real.sqrt (2 / 3))
  have hderiv : HasFDerivAt Real.sqrt (c • ContinuousLinearMap.id ℝ ℝ) (2 / 3) := by
    convert (Real.hasDerivAt_sqrt (by norm_num : (2 / 3 : ℝ) ≠ 0)).hasFDerivAt using 1
    ext
    simp [c]
  have hY_meas (n : ℕ) :
      AEMeasurable (fun ω : ℕ → ℝ × ℝ ↦
        cubeSampleMean (n + 1) (projCubePair n ω).1 (projCubePair n ω).2) infCubeMeasure := by
    simp_rw [cubeSampleMean_projCubePair]
    refine (measurable_const.mul
      (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦ ?_)).aemeasurable
    exact ((continuous_fst.sub continuous_snd).abs.pow 2).measurable.comp (measurable_pi_apply k)
  have hdelta := clt_infCube_sampleMean.smul_sub_of_measurable_of_hasFDerivAt hr hY_meas
    Real.continuous_sqrt.measurable hderiv
  have hlaw : HasLaw (fun x : ℝ ↦ (c • ContinuousLinearMap.id ℝ ℝ) x)
      (gaussianReal 0 (7 / 30 : ℝ≥0)) (gaussianReal 0 (28 / 45 : ℝ≥0)) := by
    have hmul := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 (28 / 45 : ℝ≥0))) c
    have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * (28 / 45 : ℝ≥0) = (7 / 30 : ℝ≥0) := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, c]
      have hsq : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      calc
        (1 / (2 * Real.sqrt (2 / 3))) ^ 2 * (28 / 45)
            = 1 / (4 * Real.sqrt (2 / 3) ^ 2) * (28 / 45) := by ring
        _ = 1 / (4 * (2 / 3)) * (28 / 45) := by rw [hsq]
        _ = 7 / 30 := by norm_num
    have hfn : (fun x : ℝ ↦ (c • ContinuousLinearMap.id ℝ ℝ) x) = fun ω : ℝ ↦ c * id ω := by
      ext x; simp [smul_eq_mul]
    rw [hfn]
    simpa only [mul_zero, hv] using hmul
  have hlim_eq :
      (⟨(gaussianReal 0 (28 / 45 : ℝ≥0)).map
          (fun ω' : ℝ ↦ (c • ContinuousLinearMap.id ℝ ℝ) (id ω')),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (7 / 30 : ℝ≥0)).map id, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.map_id]
    exact hlaw.map_eq
  have hf_meas (n : ℕ) : Measurable (fun ω : ℕ → ℝ × ℝ ↦
      Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (linfNormDist (n + 1) (projCubePair n ω).1 (projCubePair n ω).2 - Real.sqrt (2 / 3))) := by
    simp_rw [linfNormDist_def]
    refine measurable_const.mul ((measurable_const.mul ?_).sub_const _)
    exact (measurable_fst.sub measurable_snd).norm.comp (measurable_projCubePair n)
  have hcongr :
      (fun n ↦ (⟨infCubeMeasure.map (fun ω ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) (projCubePair n ω).1 (projCubePair n ω).2 -
            Real.sqrt (2 / 3))), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨infCubeMeasure.map (fun ω ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) •
          (Real.sqrt (cubeSampleMean (n + 1) (projCubePair n ω).1 (projCubePair n ω).2) -
            Real.sqrt (2 / 3))), inferInstance⟩ := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    refine congrArg (infCubeMeasure.map) (funext fun ω ↦ ?_)
    rw [smul_eq_mul, linfNormDist_eq_sqrt_cubeSampleMean]
  refine ⟨fun n ↦ (hf_meas n).aemeasurable, aemeasurable_id, ?_⟩
  rw [← hlim_eq, hcongr]
  exact hdelta.tendsto

private lemma clt_linfBall_aux :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun n ↦ EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _ _ _
      (fun (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (linfNormDist (n + 1) p.1 p.2 - Real.sqrt (2 / 3)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ (linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1)))
      (fun n ↦
        have : IsProbabilityMeasure (linfBallUniformMeasure (n + 1)) :=
          isProbabilityMeasure_linfBallUniformMeasure (n + 1)
        Measure.prod.instIsProbabilityMeasure _ _)
      (gaussianReal 0 (7 / 30 : ℝ≥0)) _ := by
  have : ∀ n : ℕ, IsProbabilityMeasure (linfBallUniformMeasure (n + 1)) := fun n ↦
    isProbabilityMeasure_linfBallUniformMeasure (n + 1)
  let f (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
    Real.sqrt ((n + 1 : ℕ) : ℝ) * (linfNormDist (n + 1) p.1 p.2 - Real.sqrt (2 / 3))
  have hf_meas (n : ℕ) : Measurable (f n) := by
    simp_rw [f, linfNormDist_def]
    refine measurable_const.mul (((measurable_const.mul ?_).sub_const _))
    exact (continuous_fst.sub continuous_snd).norm.measurable
  have hmap (n : ℕ) :
      ((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))).map (f n) =
        infCubeMeasure.map (fun ω ↦ f n (projCubePair n ω)) := by
    rw [← infCubeMeasure_map_projCubePair n,
      Measure.map_map (hf_meas n) (measurable_projCubePair n)]
    rfl
  have hseq :
      (fun n ↦ (⟨((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))).map
          (f n), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨infCubeMeasure.map (fun ω ↦ f n (projCubePair n ω)), inferInstance⟩ := by
    ext1 n
    exact ProbabilityMeasure.toMeasure_injective (hmap n)
  refine ⟨fun n ↦ (hf_meas n).aemeasurable, aemeasurable_id, ?_⟩
  rw [hseq]
  exact clt_infCube_dist.tendsto

/-- **Central limit theorem for the unit cube $B_\infty^{n+1}$** (`Thm:CLTforCube`, solid cube):
for independent random vectors $X^{(n+1)}, Y^{(n+1)} \sim \mathrm{Unif}(B_\infty^{n+1})$,
$$\sqrt{n+1}\left((n+1)^{-1/2}\|X^{(n+1)} - Y^{(n+1)}\|_2 - \sqrt{\frac{2}{3}}\right)
\xrightarrow{d} \mathcal{N}\!\left(0, \frac{7}{30}\right).$$ -/
theorem clt_linfBall :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun n ↦ EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _ _ _
      (fun (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (linfNormDist (n + 1) p.1 p.2 - Real.sqrt (2 / 3)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ (linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1)))
      (fun n ↦
        have : IsProbabilityMeasure (linfBallUniformMeasure (n + 1)) :=
          isProbabilityMeasure_linfBallUniformMeasure (n + 1)
        Measure.prod.instIsProbabilityMeasure _ _)
      (gaussianReal 0 (7 / 30 : ℝ≥0)) _ :=
  clt_linfBall_aux

/-! ### 3. Cube-to-Boundary Coupling, Perturbation Bound, and Boundary CLT -/

/-- Sample space $(\mathbb{N} \to \mathbb{R} \times \mathbb{R}) \times ((\mathrm{Fin}(n+1) \times
\mathrm{Bool}) \times (\mathrm{Fin}(n+1) \times \mathrm{Bool}))$ coupling uniform points in
$B_\infty^{n+1}$ with uniform points on $\partial B_\infty^{n+1}$. -/
abbrev cubeCouplingSpace (n : ℕ) : Type :=
  (ℕ → ℝ × ℝ) × ((Fin (n + 1) × Bool) × (Fin (n + 1) × Bool))

private abbrev facetPairMeasure (n : ℕ) :
    Measure ((Fin (n + 1) × Bool) × (Fin (n + 1) × Bool)) :=
  (((n + 1 : ℝ≥0∞) * 2) * ((n + 1 : ℝ≥0∞) * 2))⁻¹ • Measure.count

private lemma count_univ_eq_fintype_card {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    (Measure.count : Measure α) Set.univ = (Fintype.card α : ℝ≥0∞) := by
  rw [Measure.count_apply_finite Set.univ Set.finite_univ, Set.Finite.toFinset_univ,
    Finset.card_univ]

private instance instIsProbabilityMeasure_facetPairMeasure (n : ℕ) :
    IsProbabilityMeasure (facetPairMeasure n) := by
  refine ⟨?_⟩
  rw [facetPairMeasure, smul_apply, smul_eq_mul, count_univ_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  have hne0 : (((n : ℝ≥0∞) + 1) * 2) * (((n : ℝ≥0∞) + 1) * 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (by norm_num)) (mul_ne_zero ?_ (by norm_num)) <;>
      exact add_ne_zero.mpr (Or.inr one_ne_zero)
  have hnetop : (((n : ℝ≥0∞) + 1) * 2) * (((n : ℝ≥0∞) + 1) * 2) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ (by norm_num))
      (ENNReal.mul_ne_top ?_ (by norm_num)) <;>
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Joint coupling probability measure on `cubeCouplingSpace n` pairing i.i.d. uniform coordinates
on $[-1, 1]$ with independent uniform boundary facet choices. -/
def cubeCouplingMeasure (n : ℕ) : Measure (cubeCouplingSpace n) :=
  (Measure.infinitePi (fun _ : ℕ ↦
    (TauCeti.Probability.uniformMeasure (-1) 1).prod
      (TauCeti.Probability.uniformMeasure (-1) 1))).prod
    ((((n + 1 : ℝ≥0∞) * 2) * ((n + 1 : ℝ≥0∞) * 2))⁻¹ • Measure.count)

/-- Definitional expansion of `cubeCouplingMeasure`. -/
theorem cubeCouplingMeasure_def (n : ℕ) :
    cubeCouplingMeasure n =
      (Measure.infinitePi (fun _ : ℕ ↦
        (TauCeti.Probability.uniformMeasure (-1) 1).prod
          (TauCeti.Probability.uniformMeasure (-1) 1))).prod
        ((((n + 1 : ℝ≥0∞) * 2) * ((n + 1 : ℝ≥0∞) * 2))⁻¹ • Measure.count) := by
  unfold cubeCouplingMeasure; rfl

private lemma cubeCouplingMeasure_eq_prod (n : ℕ) :
    cubeCouplingMeasure n = infCubeMeasure.prod (facetPairMeasure n) := rfl

/-- The joint cube-to-boundary coupling measure `cubeCouplingMeasure n` is a probability
measure. -/
theorem isProbabilityMeasure_cubeCouplingMeasure (n : ℕ) :
    IsProbabilityMeasure (cubeCouplingMeasure n) := by
  rw [cubeCouplingMeasure_eq_prod]
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Solid-cube random pair $(X^{(n+1)}, Y^{(n+1)}) \in B_\infty^{n+1} \times B_\infty^{n+1}$ on
`cubeCouplingSpace n`. -/
def cubeCouplingBallPair (n : ℕ) (ω : cubeCouplingSpace n) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).1),
   WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).2))

/-- Definitional expansion of `cubeCouplingBallPair`. -/
theorem cubeCouplingBallPair_def (n : ℕ) (ω : cubeCouplingSpace n) :
    cubeCouplingBallPair n ω =
      (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).1),
       WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).2)) := by
  unfold cubeCouplingBallPair; rfl

/-- Boundary-cube random pair $(\tilde{X}^{(n+1)}, \tilde{Y}^{(n+1)}) \in \partial B_\infty^{n+1}
\times \partial B_\infty^{n+1}$ obtained by replacing coordinate $K_X$ with $S_X$ and coordinate
$K_Y$ with $S_Y$. -/
def cubeCouplingSpherePair (n : ℕ) (ω : cubeCouplingSpace n) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  (cubeBoundaryFacet (n + 1) ω.2.1.1 ω.2.1.2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).1),
   cubeBoundaryFacet (n + 1) ω.2.2.1 ω.2.2.2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).2))

/-- Definitional expansion of `cubeCouplingSpherePair`. -/
theorem cubeCouplingSpherePair_def (n : ℕ) (ω : cubeCouplingSpace n) :
    cubeCouplingSpherePair n ω =
      (cubeBoundaryFacet (n + 1) ω.2.1.1 ω.2.1.2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).1),
       cubeBoundaryFacet (n + 1) ω.2.2.1 ω.2.2.2 (fun i : Fin (n + 1) ↦ (ω.1 i.1).2)) := by
  unfold cubeCouplingSpherePair; rfl

private lemma measurable_cubeBoundaryFacet_apply (n : ℕ) (k : Fin (n + 1)) (s : Bool) :
    Measurable (cubeBoundaryFacet (n + 1) k s) := by
  have hfun : cubeBoundaryFacet (n + 1) k s = fun u : Fin (n + 1) → ℝ ↦
      WithLp.toLp 2 (fun i : Fin (n + 1) ↦
        if i = k then (if s then (1 : ℝ) else (-1 : ℝ)) else u i) :=
    funext (cubeBoundaryFacet_def (n + 1) k s)
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  by_cases hik : i = k
  · simp [hik]
  · simp [hik, measurable_pi_apply i]

private lemma measurable_cubeBoundaryFacet (n : ℕ) :
    Measurable (fun p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) ↦
      cubeBoundaryFacet (n + 1) p.1.1 p.1.2 p.2) := by
  have hfun : (fun p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) ↦
        cubeBoundaryFacet (n + 1) p.1.1 p.1.2 p.2) =
      fun p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) ↦
        WithLp.toLp 2 (fun i : Fin (n + 1) ↦
          if i = p.1.1 then (if p.1.2 then (1 : ℝ) else (-1 : ℝ)) else p.2 i) :=
    funext fun p ↦ cubeBoundaryFacet_def (n + 1) p.1.1 p.1.2 p.2
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  have h1 : MeasurableSet {p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) | i = p.1.1} := by
    have h1' : MeasurableSet {p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) | p.1.1 = i} :=
      (measurable_fst.comp measurable_fst) (measurableSet_singleton i)
    convert h1' using 1
    ext p; exact eq_comm
  have h2 : MeasurableSet {p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) | p.1.2 = true} :=
    (measurable_snd.comp measurable_fst) (measurableSet_singleton true)
  refine Measurable.ite h1 (Measurable.ite h2 measurable_const measurable_const)
    ((measurable_pi_apply i).comp measurable_snd)

private lemma unifFB_prod_unifPi_map_facet (n : ℕ) :
    ((((n + 1 : ℝ≥0∞) * 2)⁻¹ • (Measure.count : Measure (Fin (n + 1) × Bool))).prod
      (Measure.pi (fun _ : Fin (n + 1) ↦ unif1))).map
      (fun p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) ↦
        cubeBoundaryFacet (n + 1) p.1.1 p.1.2 p.2) =
    linfSphereUniformMeasure (n + 1) := by
  let facetMap : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p ↦ cubeBoundaryFacet (n + 1) p.1.1 p.1.2 p.2
  have hfacet_meas : Measurable facetMap := measurable_cubeBoundaryFacet n
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hfacet_meas hs, Measure.prod_apply (hfacet_meas hs),
    linfSphereUniformMeasure_def]
  simp only [smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    lintegral_smul_measure, lintegral_count, tsum_fintype, Fintype.sum_prod_type]
  congr 1
  have hsum_eval :
      (∑ k : Fin (n + 1), ∑ b : Bool,
        (Measure.pi (fun _ : Fin (n + 1) ↦ unif1)).map
          (cubeBoundaryFacet (n + 1) k b)) s =
      ∑ k : Fin (n + 1), ∑ b : Bool,
        ((Measure.pi (fun _ : Fin (n + 1) ↦ unif1)).map
          (cubeBoundaryFacet (n + 1) k b)) s := by simp
  rw [hsum_eval]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Measure.map_apply (measurable_cubeBoundaryFacet_apply n k b) hs]
  rfl

private lemma isProbabilityMeasure_linfSphereUniformMeasure_aux (n : ℕ) :
    IsProbabilityMeasure (linfSphereUniformMeasure (n + 1)) := by
  let unifFB : Measure (Fin (n + 1) × Bool) := ((n + 1 : ℝ≥0∞) * 2)⁻¹ • Measure.count
  have hunifFB : IsProbabilityMeasure unifFB := by
    refine ⟨?_⟩
    simp only [unifFB, smul_apply, smul_eq_mul, count_univ_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    have hne0 : ((n : ℝ≥0∞) + 1) * 2 ≠ 0 :=
      mul_ne_zero (add_ne_zero.mpr (Or.inr one_ne_zero)) (by norm_num)
    have hnetop : ((n : ℝ≥0∞) + 1) * 2 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
        (by norm_num)
    exact ENNReal.inv_mul_cancel hne0 hnetop
  rw [← unifFB_prod_unifPi_map_facet n]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_cubeBoundaryFacet n).aemeasurable).mpr inferInstance

/-- The uniform surface measure on $\partial B_\infty^{n+1}$ is a probability measure. -/
theorem isProbabilityMeasure_linfSphereUniformMeasure (n : ℕ) :
    IsProbabilityMeasure (linfSphereUniformMeasure (n + 1)) :=
  isProbabilityMeasure_linfSphereUniformMeasure_aux n

/-- Under `cubeCouplingMeasure n`, the solid-cube pair `cubeCouplingBallPair n` has law
`(linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))`. -/
theorem hasLaw_cubeCouplingBallPair (n : ℕ) :
    HasLaw (cubeCouplingBallPair n)
      ((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1)))
      (cubeCouplingMeasure n) := by
  have hcomp : cubeCouplingBallPair n = projCubePair n ∘ Prod.fst := by funext ω; rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact ((measurable_projCubePair n).comp measurable_fst).aemeasurable
  · rw [cubeCouplingMeasure_eq_prod, hcomp,
      ← Measure.map_map (measurable_projCubePair n) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, infCubeMeasure_map_projCubePair]

/-- Under `cubeCouplingMeasure n`, the boundary-cube pair `cubeCouplingSpherePair n` has law
`(linfSphereUniformMeasure (n + 1)).prod (linfSphereUniformMeasure (n + 1))`. -/
theorem hasLaw_cubeCouplingSpherePair (n : ℕ) :
    HasLaw (cubeCouplingSpherePair n)
      ((linfSphereUniformMeasure (n + 1)).prod (linfSphereUniformMeasure (n + 1)))
      (cubeCouplingMeasure n) := by
  let unifFB : Measure (Fin (n + 1) × Bool) := ((n + 1 : ℝ≥0∞) * 2)⁻¹ • Measure.count
  have hunifFB : IsProbabilityMeasure unifFB := by
    refine ⟨?_⟩
    dsimp only [unifFB]
    simp only [smul_apply, smul_eq_mul, count_univ_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    have hne0 : ((n : ℝ≥0∞) + 1) * 2 ≠ 0 :=
      mul_ne_zero (add_ne_zero.mpr (Or.inr one_ne_zero)) (by norm_num)
    have hnetop : ((n : ℝ≥0∞) + 1) * 2 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
        (by norm_num)
    exact ENNReal.inv_mul_cancel hne0 hnetop
  let unifPi : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ : Fin (n + 1) ↦ unif1)
  have _hunifPi : IsProbabilityMeasure unifPi := Measure.pi.instIsProbabilityMeasure _
  let facetMap : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p ↦ cubeBoundaryFacet (n + 1) p.1.1 p.1.2 p.2
  have hfacet_meas : Measurable facetMap := measurable_cubeBoundaryFacet n
  have hsingle : (unifFB.prod unifPi).map facetMap = linfSphereUniformMeasure (n + 1) :=
    unifFB_prod_unifPi_map_facet n
  let reshuffle : cubeCouplingSpace n →
      ((Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ)) ×
      ((Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ)) :=
    fun ω ↦ ((ω.2.1, fun i : Fin (n + 1) ↦ (ω.1 i.1).1),
             (ω.2.2, fun i : Fin (n + 1) ↦ (ω.1 i.1).2))
  have hreshuffle_meas : Measurable reshuffle := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_fst.comp measurable_snd).prodMk
        (Measurable.of_eval fun i ↦
          measurable_fst.comp ((measurable_pi_apply i.1).comp measurable_fst))
    · exact (measurable_snd.comp measurable_snd).prodMk
        (Measurable.of_eval fun i ↦
          measurable_snd.comp ((measurable_pi_apply i.1).comp measurable_fst))
  have hreshuffle_map :
      (cubeCouplingMeasure n).map reshuffle = (unifFB.prod unifPi).prod (unifFB.prod unifPi) := by
    have hfp : facetPairMeasure n = unifFB.prod unifFB := by
      refine Measure.ext fun S _ ↦ ?_
      have hS : S = ⋃ p ∈ (Set.toFinite S).toFinset,
          ({p} : Set ((Fin (n + 1) × Bool) × (Fin (n + 1) × Bool))) := by
        ext p; simp
      rw [hS, measure_biUnion_finset (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
          (fun p _ ↦ measurableSet_singleton p),
        measure_biUnion_finset (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
          (fun p _ ↦ measurableSet_singleton p)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp : ({p} : Set ((Fin (n + 1) × Bool) × (Fin (n + 1) × Bool))) = {p.1} ×ˢ {p.2} := by
        ext q; simp [Prod.ext_iff]
      rw [hp, Measure.prod_prod, ← hp]
      simp only [facetPairMeasure, unifFB, smul_apply, smul_eq_mul, Measure.count_singleton,
        mul_one]
      have hne0 : (((n + 1 : ℝ≥0∞) * 2)) ≠ 0 :=
        mul_ne_zero (add_ne_zero.mpr (Or.inr one_ne_zero)) (by norm_num)
      have hnetop : (((n + 1 : ℝ≥0∞) * 2)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
          (by norm_num)
      exact ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop)
    let midMap : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
        ((Fin (n + 1) × Bool) × (Fin (n + 1) × Bool)) →
        ((Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ)) ×
        ((Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ)) :=
      fun q ↦ ((q.2.1, q.1.1), (q.2.2, q.1.2))
    have hmid_meas : Measurable midMap :=
      ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    have hcoord_meas :
        Measurable (fun ω : ℕ → ℝ × ℝ ↦ ((fun i : Fin (n + 1) ↦ (ω i.1).1),
          (fun i : Fin (n + 1) ↦ (ω i.1).2))) :=
      (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)).prodMk
        (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))
    have hcomp1 : reshuffle = midMap ∘ Prod.map
        (fun ω : ℕ → ℝ × ℝ ↦ ((fun i : Fin (n + 1) ↦ (ω i.1).1),
          (fun i : Fin (n + 1) ↦ (ω i.1).2))) id := by funext ω; rfl
    have : SigmaFinite (facetPairMeasure n) := inferInstance
    rw [cubeCouplingMeasure_eq_prod, hcomp1,
      ← Measure.map_map hmid_meas (hcoord_meas.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hcoord_meas measurable_id,
      infCubeMeasure_map_coordPair, Measure.map_id, hfp]
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    symm
    rw [Measure.map_apply hmid_meas (hA.prod hB)]
    let S_mid : Set (((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
        ((Fin (n + 1) × Bool) × (Fin (n + 1) × Bool))) :=
      {q | (q.2.1, q.1.1) ∈ A ∧ (q.2.2, q.1.2) ∈ B}
    have hset_meas : MeasurableSet S_mid := hmid_meas (hA.prod hB)
    have hpre : midMap ⁻¹' (A ×ˢ B) = S_mid := rfl
    rw [hpre]
    have h1 : ((unifPi.prod unifPi).prod (unifFB.prod unifFB)) S_mid =
        ∫⁻ f, ∫⁻ x, Set.indicator S_mid 1 (x, f)
          ∂(unifPi.prod unifPi) ∂(unifFB.prod unifFB) := by
      rw [← lintegral_indicator_one hset_meas,
        lintegral_prod_symm (μ := unifPi.prod unifPi) (ν := unifFB.prod unifFB)
          (Set.indicator S_mid 1) (measurable_const.indicator hset_meas).aemeasurable]
    have hg_outer :
        AEMeasurable (fun f ↦ ∫⁻ x, Set.indicator S_mid 1 (x, f) ∂(unifPi.prod unifPi))
          (unifFB.prod unifFB) :=
      (((measurable_const.indicator hset_meas).comp
        measurable_swap).aemeasurable).lintegral_prod_right'
    have hg_inner (f : (Fin (n + 1) × Bool) × (Fin (n + 1) × Bool)) :
        AEMeasurable (fun x ↦ Set.indicator S_mid 1 (x, f)) (unifPi.prod unifPi) :=
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hset_meas).comp
        (measurable_id.prodMk (measurable_const (a := f)))).aemeasurable
    rw [h1, lintegral_prod _ hg_outer]
    simp_rw [lintegral_prod _ (hg_inner _)]
    have hinner (f₁ : Fin (n + 1) × Bool) (f₂ : Fin (n + 1) × Bool) :
        (∫⁻ x₁, ∫⁻ x₂,
          Set.indicator S_mid 1 ((x₁, x₂), (f₁, f₂)) ∂unifPi ∂unifPi) =
        (∫⁻ x₁, Set.indicator A 1 (f₁, x₁) ∂unifPi) *
          ∫⁻ x₂, Set.indicator B 1 (f₂, x₂) ∂unifPi := by
      have hind (x₁ x₂ : Fin (n + 1) → ℝ) :
          (Set.indicator S_mid 1 ((x₁, x₂), (f₁, f₂)) : ℝ≥0∞) =
          Set.indicator A 1 (f₁, x₁) * Set.indicator B 1 (f₂, x₂) := by
        by_cases ha : (f₁, x₁) ∈ A <;> by_cases hb : (f₂, x₂) ∈ B <;>
          simp only [S_mid, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, ha, hb,
            and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero]
      have hmB : Measurable (fun x₂ ↦ Set.indicator B 1 (f₂, x₂)) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hB).comp
          ((measurable_const (a := f₂)).prodMk measurable_id)
      have hmA : Measurable (fun x₁ ↦ Set.indicator A 1 (f₁, x₁)) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).comp
          ((measurable_const (a := f₁)).prodMk measurable_id)
      simp_rw [hind, lintegral_const_mul _ hmB]
      rw [lintegral_mul_const _ hmA]
    simp_rw [hinner]
    have houter (f₁ : Fin (n + 1) × Bool) :
        (∫⁻ f₂, (∫⁻ x₁, Set.indicator A 1 (f₁, x₁) ∂unifPi) *
          (∫⁻ x₂, Set.indicator B 1 (f₂, x₂) ∂unifPi) ∂unifFB) =
        (∫⁻ x₁, Set.indicator A 1 (f₁, x₁) ∂unifPi) *
          ∫⁻ f₂, ∫⁻ x₂, Set.indicator B 1 (f₂, x₂) ∂unifPi ∂unifFB := by
      refine lintegral_const_mul _ ?_
      exact (((measurable_const (a := (1 : ℝ≥0∞))).indicator hB).lintegral_prod_right')
    simp_rw [houter]
    have hmA_outer : Measurable (fun f₁ ↦ ∫⁻ x₁, Set.indicator A 1 (f₁, x₁) ∂unifPi) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).lintegral_prod_right'
    have hA_prod : (∫⁻ a, Set.indicator A 1 a ∂unifFB.prod unifPi) =
        ∫⁻ f₁, ∫⁻ x₁, Set.indicator A 1 (f₁, x₁) ∂unifPi ∂unifFB :=
      lintegral_prod (fun p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) ↦ Set.indicator A 1 p)
        (((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).aemeasurable)
    have hB_prod : (∫⁻ a, Set.indicator B 1 a ∂unifFB.prod unifPi) =
        ∫⁻ f₂, ∫⁻ x₂, Set.indicator B 1 (f₂, x₂) ∂unifPi ∂unifFB :=
      lintegral_prod (fun p : (Fin (n + 1) × Bool) × (Fin (n + 1) → ℝ) ↦ Set.indicator B 1 p)
        (((measurable_const (a := (1 : ℝ≥0∞))).indicator hB).aemeasurable)
    rw [lintegral_mul_const _ hmA_outer, ← lintegral_indicator_one hA,
      ← lintegral_indicator_one hB, hA_prod, hB_prod]
  have hcomp2 : cubeCouplingSpherePair n = Prod.map facetMap facetMap ∘ reshuffle := by
    funext ω; rfl
  have : SigmaFinite (unifFB.prod unifPi) := inferInstance
  refine ⟨((hfacet_meas.prodMap hfacet_meas).comp hreshuffle_meas).aemeasurable, ?_⟩
  rw [hcomp2, ← Measure.map_map (hfacet_meas.prodMap hfacet_meas) hreshuffle_meas,
    hreshuffle_map, ← Measure.map_prod_map _ _ hfacet_meas hfacet_meas, hsingle]

private lemma abs_cube_sample_mean_sub_le_aux {n : ℕ}
    {x y x' y' : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hx' : ∀ i, |x' i| ≤ 1) (hy' : ∀ i, |y' i| ≤ 1)
    (hagree : ∃ kx ky : Fin (n + 1),
      ∀ i : Fin (n + 1), i ≠ kx → i ≠ ky → x' i = x i ∧ y' i = y i) :
    |cubeSampleMean (n + 1) x y - cubeSampleMean (n + 1) x' y'| ≤ 8 / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨kx, ky, hkxky⟩ := hagree
  rw [cubeSampleMean_def, cubeSampleMean_def, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (n + 1))), ← Finset.sum_sub_distrib]
  let S : Finset (Fin (n + 1)) := {kx, ky}
  have hsum_eq : ∑ i : Fin (n + 1), (|x i - y i| ^ 2 - |x' i - y' i| ^ 2) =
      ∑ i ∈ S, (|x i - y i| ^ 2 - |x' i - y' i| ^ 2) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS
    obtain ⟨hxi, hyi⟩ := hkxky i hiS.1 hiS.2
    rw [hxi, hyi, sub_self]
  have hterm (i : Fin (n + 1)) : |(|x i - y i| ^ 2 - |x' i - y' i| ^ 2)| ≤ 4 := by
    have h1 : |x i - y i| ≤ 2 := (abs_sub (x i) (y i)).trans (by linarith [hx i, hy i])
    have h2 : |x' i - y' i| ≤ 2 := (abs_sub (x' i) (y' i)).trans (by linarith [hx' i, hy' i])
    have h1sq : 0 ≤ |x i - y i| ^ 2 ∧ |x i - y i| ^ 2 ≤ 4 :=
      ⟨sq_nonneg _, by nlinarith [abs_nonneg (x i - y i)]⟩
    have h2sq : 0 ≤ |x' i - y' i| ^ 2 ∧ |x' i - y' i| ^ 2 ≤ 4 :=
      ⟨sq_nonneg _, by nlinarith [abs_nonneg (x' i - y' i)]⟩
    rw [abs_le]; constructor <;> linarith
  have hcard : (S.card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_insert_le kx {ky}).trans (by simp)
  rw [hsum_eq, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))
  calc
    |∑ i ∈ S, (|x i - y i| ^ 2 - |x' i - y' i| ^ 2)|
        ≤ ∑ i ∈ S, |(|x i - y i| ^ 2 - |x' i - y' i| ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (S.card : ℝ) * 4 := by simp
    _ ≤ 2 * 4 := mul_le_mul_of_nonneg_right hcard (by norm_num)
    _ = 8 := by norm_num

/-- **Sample-mean perturbation bound** (`LemCubeCoupling`, `EqCubeCoupling`, lines 950–956 and
1005): if $x, y, x', y' \in [-1, 1]^{n+1}$ agree at all coordinates outside $\{k_X, k_Y\}$, then
$|S_{n+1}(x, y) - S_{n+1}(x', y')| \le \frac{8}{n + 1}$. -/
theorem abs_cube_sample_mean_sub_le {n : ℕ}
    {x y x' y' : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hx' : ∀ i, |x' i| ≤ 1) (hy' : ∀ i, |y' i| ≤ 1)
    (hagree : ∃ kx ky : Fin (n + 1),
      ∀ i : Fin (n + 1), i ≠ kx → i ≠ ky → x' i = x i ∧ y' i = y i) :
    |cubeSampleMean (n + 1) x y - cubeSampleMean (n + 1) x' y'| ≤ 8 / ((n + 1 : ℕ) : ℝ) :=
  abs_cube_sample_mean_sub_le_aux hx hy hx' hy' hagree

private lemma ae_box_infCubeMeasure :
    ∀ᵐ ω : ℕ → ℝ × ℝ ∂infCubeMeasure, ∀ k : ℕ, |(ω k).1| ≤ 1 ∧ |(ω k).2| ≤ 1 := by
  rw [ae_all_iff]
  intro k
  have heval : infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ ω k) = unif1.prod unif1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ unif1.prod unif1) k
  have hset : MeasurableSet {q : ℝ × ℝ | |q.1| ≤ 1 ∧ |q.2| ≤ 1} :=
    (measurableSet_le continuous_fst.abs.measurable measurable_const).inter
      (measurableSet_le continuous_snd.abs.measurable measurable_const)
  have hpre : {ω : ℕ → ℝ × ℝ | ¬(|(ω k).1| ≤ 1 ∧ |(ω k).2| ≤ 1)} =
      (fun ω : ℕ → ℝ × ℝ ↦ ω k) ⁻¹' {q : ℝ × ℝ | |q.1| ≤ 1 ∧ |q.2| ≤ 1}ᶜ := rfl
  rw [ae_iff, hpre, ← Measure.map_apply (measurable_pi_apply k) hset.compl, heval,
    Set.compl_def, ← ae_iff]
  have hae1 : ∀ᵐ x ∂unif1, x ∈ Set.Ioc (-1 : ℝ) 1 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hae := Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc) |>.mpr
    (hae1.mono fun x hx ↦ hae1.mono fun y hy ↦ ⟨hx, hy⟩)
  filter_upwards [hae] with q hq
  exact ⟨abs_le.mpr ⟨hq.1.1.le, hq.1.2⟩, abs_le.mpr ⟨hq.2.1.le, hq.2.2⟩⟩

private lemma ae_box_cubeCouplingMeasure (n : ℕ) :
    ∀ᵐ ω : cubeCouplingSpace n ∂cubeCouplingMeasure n,
      ∀ k : ℕ, |(ω.1 k).1| ≤ 1 ∧ |(ω.1 k).2| ≤ 1 := by
  have hq : QuasiMeasurePreserving Prod.fst (cubeCouplingMeasure n) infCubeMeasure :=
    ⟨measurable_fst.aemeasurable, by
      rw [cubeCouplingMeasure_eq_prod, Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact hq.ae ae_box_infCubeMeasure

private lemma abs_cube_sample_mean_coupling_sub_le {n : ℕ} {ω : cubeCouplingSpace n}
    (hbox : ∀ k : ℕ, |(ω.1 k).1| ≤ 1 ∧ |(ω.1 k).2| ≤ 1) :
    |cubeSampleMean (n + 1) (cubeCouplingBallPair n ω).1 (cubeCouplingBallPair n ω).2 -
      cubeSampleMean (n + 1) (cubeCouplingSpherePair n ω).1
        (cubeCouplingSpherePair n ω).2| ≤
      8 / ((n + 1 : ℕ) : ℝ) := by
  have hx : ∀ i : Fin (n + 1), |(cubeCouplingBallPair n ω).1 i| ≤ 1 := fun i ↦ by
    dsimp only [cubeCouplingBallPair, WithLp.ofLp_toLp]
    exact (hbox i.1).1
  have hy : ∀ i : Fin (n + 1), |(cubeCouplingBallPair n ω).2 i| ≤ 1 := fun i ↦ by
    dsimp only [cubeCouplingBallPair, WithLp.ofLp_toLp]
    exact (hbox i.1).2
  have hx' : ∀ i : Fin (n + 1), |(cubeCouplingSpherePair n ω).1 i| ≤ 1 := fun i ↦ by
    dsimp only [cubeCouplingSpherePair]
    rw [cubeBoundaryFacet_def]
    dsimp only [WithLp.ofLp_toLp]
    split_ifs
    · norm_num
    · norm_num
    · exact (hbox i.1).1
  have hy' : ∀ i : Fin (n + 1), |(cubeCouplingSpherePair n ω).2 i| ≤ 1 := fun i ↦ by
    dsimp only [cubeCouplingSpherePair]
    rw [cubeBoundaryFacet_def]
    dsimp only [WithLp.ofLp_toLp]
    split_ifs
    · norm_num
    · norm_num
    · exact (hbox i.1).2
  refine abs_cube_sample_mean_sub_le hx hy hx' hy' ⟨ω.2.1.1, ω.2.2.1, fun i hix hiy ↦ ?_⟩
  dsimp only [cubeCouplingBallPair, cubeCouplingSpherePair]
  rw [cubeBoundaryFacet_def, cubeBoundaryFacet_def]
  simp [hix, hiy]

/-- **Cube-to-boundary coupling** (`LemCubeCoupling`, `EqCubeCoupling`, lines 947–957):
under `cubeCouplingMeasure n`, `cubeCouplingBallPair n` and `cubeCouplingSpherePair n` are pairs
of independent uniform points on $B_\infty^{n+1}$ and $\partial B_\infty^{n+1}$ respectively
satisfying $|S_{n+1}(X^{(n+1)}, Y^{(n+1)}) - S_{n+1}(\tilde{X}^{(n+1)},
\tilde{Y}^{(n+1)})| \le 8 / (n + 1)$ almost surely. -/
theorem lem_cube_coupling (n : ℕ) :
    IsProbabilityMeasure (cubeCouplingMeasure n) ∧
      HasLaw (cubeCouplingBallPair n)
        ((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1)))
        (cubeCouplingMeasure n) ∧
      HasLaw (cubeCouplingSpherePair n)
        ((linfSphereUniformMeasure (n + 1)).prod (linfSphereUniformMeasure (n + 1)))
        (cubeCouplingMeasure n) ∧
      ∀ᵐ ω ∂cubeCouplingMeasure n,
        |cubeSampleMean (n + 1) (cubeCouplingBallPair n ω).1 (cubeCouplingBallPair n ω).2 -
          cubeSampleMean (n + 1) (cubeCouplingSpherePair n ω).1
            (cubeCouplingSpherePair n ω).2| ≤
          8 / ((n + 1 : ℕ) : ℝ) := by
  refine ⟨isProbabilityMeasure_cubeCouplingMeasure n, hasLaw_cubeCouplingBallPair n,
    hasLaw_cubeCouplingSpherePair n, ?_⟩
  filter_upwards [ae_box_cubeCouplingMeasure n] with ω hbox
  exact abs_cube_sample_mean_coupling_sub_le hbox

private lemma ae_tendsto_cubeSampleMean_infCube :
    ∀ᵐ ω : ℕ → ℝ × ℝ ∂infCubeMeasure,
      Tendsto (fun n : ℕ ↦
        cubeSampleMean (n + 1) (projCubePair n ω).1 (projCubePair n ω).2) atTop (𝓝 (2 / 3)) := by
  let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ |(ω k).1 - (ω k).2| ^ 2
  have hξ_meas : Measurable (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) :=
    ((continuous_fst.sub continuous_snd).abs.pow 2).measurable
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[infCubeMeasure] ·) ξ) :=
    fun _ _ hij ↦ (iIndepFun_infinitePi (fun _ ↦ hξ_meas)).indepFun hij
  have heval (k : ℕ) : infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ ω k) = unif1.prod unif1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ unif1.prod unif1) k
  have hint : Integrable (ξ 0) infCubeMeasure := by
    have hcomp : ξ 0 = (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω 0) := rfl
    rw [hcomp]
    refine (integrable_map_measure ?_ (measurable_pi_apply 0).aemeasurable).mp ?_
    · rw [heval 0]; exact memLp_sq_sub_unif1_prod.aestronglyMeasurable
    · rw [heval 0]; exact memLp_sq_sub_unif1_prod.integrable one_le_two
  have hident (k : ℕ) : IdentDistrib (ξ k) (ξ 0) infCubeMeasure infCubeMeasure := by
    refine ⟨(hξ_meas.comp (measurable_pi_apply k)).aemeasurable,
      (hξ_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have hk : infCubeMeasure.map (ξ k) =
        (unif1.prod unif1).map (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) := by
      change infCubeMeasure.map ((fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) ∘ fun ω ↦ ω k) = _
      rw [← Measure.map_map hξ_meas (measurable_pi_apply k), heval k]
    have h0 : infCubeMeasure.map (ξ 0) =
        (unif1.prod unif1).map (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) := by
      change infCubeMeasure.map ((fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) ∘ fun ω ↦ ω 0) = _
      rw [← Measure.map_map hξ_meas (measurable_pi_apply 0), heval 0]
    rw [hk, h0]
  have hmean : infCubeMeasure[ξ 0] = 2 / 3 := by
    have hmap_int :
        ∫ y, |y.1 - y.2| ^ 2 ∂(infCubeMeasure.map (fun ω : ℕ → ℝ × ℝ ↦ ω 0)) =
          ∫ ω, |(ω 0).1 - (ω 0).2| ^ 2 ∂infCubeMeasure := by
      refine integral_map (measurable_pi_apply 0).aemeasurable ?_
      rw [heval 0]; exact memLp_sq_sub_unif1_prod.aestronglyMeasurable
    change ∫ ω, |(ω 0).1 - (ω 0).2| ^ 2 ∂infCubeMeasure = 2 / 3
    rw [← hmap_int, heval 0, integral_sq_sub_uniform]
  have hslln := strong_law_ae_real ξ hint hindep hident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  have hsub := hω.comp (tendsto_add_atTop_nat 1)
  refine hsub.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [cubeSampleMean_projCubePair, div_eq_inv_mul]

private lemma asympEquivInDist_linfBall_linfSphere_aux :
    AsympEquivInDist atTop cubeCouplingMeasure
      (fun n ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (linfNormDist (n + 1) (cubeCouplingBallPair n ω).1 (cubeCouplingBallPair n ω).2 -
          Real.sqrt (2 / 3)))
      (fun n ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (linfNormDist (n + 1) (cubeCouplingSpherePair n ω).1 (cubeCouplingSpherePair n ω).2 -
          Real.sqrt (2 / 3))) := by
  rw [asympEquivInDist_def]
  intro ε hε
  let S (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
    cubeSampleMean (n + 1) (projCubePair n ω).1 (projCubePair n ω).2
  have hS_meas (n : ℕ) : Measurable (S n) := by
    simp_rw [S, cubeSampleMean_projCubePair]
    refine measurable_const.mul (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦ ?_)
    exact ((continuous_fst.sub continuous_snd).abs.pow 2).measurable.comp (measurable_pi_apply k)
  have hsmall : Tendsto (fun n : ℕ ↦ infCubeMeasure.real {ω | S n ω < 1 / 4}) atTop (𝓝 0) := by
    let ind (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
      Set.indicator (S n ⁻¹' Set.Iio (1 / 4)) (fun _ ↦ 1) ω
    have hind_tendsto : ∀ᵐ ω ∂infCubeMeasure, Tendsto (fun n ↦ ind n ω) atTop (𝓝 0) := by
      filter_upwards [ae_tendsto_cubeSampleMean_infCube] with ω hω
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hω.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 2 / 3)))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      simp only [ind, Set.indicator, Set.mem_preimage, Set.mem_Iio, right_eq_ite_iff]
      intro hlt
      exact absurd (hN n hn) (not_lt.mpr hlt.le)
    have hind_int (n : ℕ) : Integrable (ind n) infCubeMeasure :=
      (integrable_const (1 : ℝ)).indicator (hS_meas n measurableSet_Iio)
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hind_int n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        simp only [ind, Set.indicator, Set.mem_preimage, Set.mem_Iio, Real.norm_eq_abs]
        split_ifs <;> norm_num)
      hind_tendsto
    simp only [integral_zero] at hdom
    refine hdom.congr fun n ↦ ?_
    have hset : {ω : ℕ → ℝ × ℝ | S n ω < 1 / 4} = S n ⁻¹' Set.Iio (1 / 4) := rfl
    simp only [ind]
    rw [hset, integral_indicator (hS_meas n measurableSet_Iio), integral_const,
      Measure.real, smul_eq_mul, mul_one, Measure.restrict_apply_univ]
    rfl
  have hbound_tendsto : Tendsto (fun n : ℕ ↦ 16 / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hroot : Tendsto (fun n : ℕ ↦ Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.div_atTop hroot
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [hbound_tendsto.eventually (gt_mem_nhds hε)] with n hn
  have : IsProbabilityMeasure (cubeCouplingMeasure n) := isProbabilityMeasure_cubeCouplingMeasure n
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have hsub_ae :
      {ω : cubeCouplingSpace n |
        ε < |Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) (cubeCouplingBallPair n ω).1 (cubeCouplingBallPair n ω).2 -
            Real.sqrt (2 / 3)) -
          Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) (cubeCouplingSpherePair n ω).1 (cubeCouplingSpherePair n ω).2 -
            Real.sqrt (2 / 3))|} ≤ᵐ[cubeCouplingMeasure n]
      {ω : cubeCouplingSpace n | S n ω.1 < 1 / 4} := by
    change ∀ᵐ ω ∂cubeCouplingMeasure n, _
    filter_upwards [ae_box_cubeCouplingMeasure n] with ω hbox
    intro hgt
    by_contra! hSge
    let x := (cubeCouplingBallPair n ω).1
    let y := (cubeCouplingBallPair n ω).2
    let x' := (cubeCouplingSpherePair n ω).1
    let y' := (cubeCouplingSpherePair n ω).2
    have hsdiff : |cubeSampleMean (n + 1) x y - cubeSampleMean (n + 1) x' y'| ≤
        8 / ((n + 1 : ℕ) : ℝ) :=
      abs_cube_sample_mean_coupling_sub_le hbox
    have hS1_nonneg : 0 ≤ cubeSampleMean (n + 1) x y :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hS2_nonneg : 0 ≤ cubeSampleMean (n + 1) x' y' :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsqrt1 : 1 / 2 ≤ Real.sqrt (cubeSampleMean (n + 1) x y) := by
      have h14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hSxy : cubeSampleMean (n + 1) x y = S n ω.1 := by
        dsimp only [x, y, S, cubeCouplingBallPair, projCubePair]
      rw [hSxy, h14]
      exact Real.sqrt_le_sqrt hSge
    have hdenom_pos : 0 < Real.sqrt (cubeSampleMean (n + 1) x y) +
        Real.sqrt (cubeSampleMean (n + 1) x' y') := by
      linarith [Real.sqrt_nonneg (cubeSampleMean (n + 1) x' y')]
    have hsq_id :
        (Real.sqrt (cubeSampleMean (n + 1) x y) - Real.sqrt (cubeSampleMean (n + 1) x' y')) *
          (Real.sqrt (cubeSampleMean (n + 1) x y) + Real.sqrt (cubeSampleMean (n + 1) x' y')) =
        cubeSampleMean (n + 1) x y - cubeSampleMean (n + 1) x' y' := by
      have ha := Real.sq_sqrt hS1_nonneg
      have hb := Real.sq_sqrt hS2_nonneg
      nlinarith
    have hsqrt_diff :
        |Real.sqrt (cubeSampleMean (n + 1) x y) - Real.sqrt (cubeSampleMean (n + 1) x' y')| ≤
          16 / ((n + 1 : ℕ) : ℝ) := by
      have habs :
          |Real.sqrt (cubeSampleMean (n + 1) x y) - Real.sqrt (cubeSampleMean (n + 1) x' y')| *
            (Real.sqrt (cubeSampleMean (n + 1) x y) + Real.sqrt (cubeSampleMean (n + 1) x' y')) =
          |cubeSampleMean (n + 1) x y - cubeSampleMean (n + 1) x' y'| := by
        rw [← abs_of_pos hdenom_pos, ← abs_mul, hsq_id]
      have h12 : (1 / 2 : ℝ) ≤
          Real.sqrt (cubeSampleMean (n + 1) x y) + Real.sqrt (cubeSampleMean (n + 1) x' y') := by
        linarith [Real.sqrt_nonneg (cubeSampleMean (n + 1) x' y')]
      refine le_of_mul_le_mul_right ?_ hdenom_pos
      calc
        |Real.sqrt (cubeSampleMean (n + 1) x y) - Real.sqrt (cubeSampleMean (n + 1) x' y')| *
            (Real.sqrt (cubeSampleMean (n + 1) x y) + Real.sqrt (cubeSampleMean (n + 1) x' y'))
            = |cubeSampleMean (n + 1) x y - cubeSampleMean (n + 1) x' y'| := habs
        _ ≤ 8 / ((n + 1 : ℕ) : ℝ) := hsdiff
        _ = (16 / ((n + 1 : ℕ) : ℝ)) * (1 / 2) := by ring
        _ ≤ (16 / ((n + 1 : ℕ) : ℝ)) *
              (Real.sqrt (cubeSampleMean (n + 1) x y) + Real.sqrt (cubeSampleMean (n + 1) x' y')) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
    have hdiff_eq :
        |Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) x y - Real.sqrt (2 / 3)) -
          Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) x' y' - Real.sqrt (2 / 3))| =
        Real.sqrt ((n + 1 : ℕ) : ℝ) *
          |Real.sqrt (cubeSampleMean (n + 1) x y) - Real.sqrt (cubeSampleMean (n + 1) x' y')| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        linfNormDist_eq_sqrt_cubeSampleMean, linfNormDist_eq_sqrt_cubeSampleMean]
      ring_nf
    have hle_eps :
        |Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) x y - Real.sqrt (2 / 3)) -
          Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) x' y' - Real.sqrt (2 / 3))| < ε := by
      rw [hdiff_eq]
      have hpos_n : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hs_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos_n
      have hmul16 : Real.sqrt ((n + 1 : ℕ) : ℝ) * (16 / ((n + 1 : ℕ) : ℝ)) =
          16 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        field_simp [hpos_n.ne', hs_pos.ne']
        rw [Real.sq_sqrt hpos_n.le]
      exact (mul_le_mul_of_nonneg_left hsqrt_diff (Real.sqrt_nonneg _)).trans_lt
        (hmul16 ▸ hn)
    exact not_lt_of_gt hgt hle_eps
  have hmeas_le :
      (cubeCouplingMeasure n).real {ω : cubeCouplingSpace n |
        ε < |Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) (cubeCouplingBallPair n ω).1 (cubeCouplingBallPair n ω).2 -
            Real.sqrt (2 / 3)) -
          Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (linfNormDist (n + 1) (cubeCouplingSpherePair n ω).1
            (cubeCouplingSpherePair n ω).2 - Real.sqrt (2 / 3))|} ≤
      (cubeCouplingMeasure n).real {ω : cubeCouplingSpace n | S n ω.1 < 1 / 4} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  have hfst :
      (cubeCouplingMeasure n).real {ω : cubeCouplingSpace n | S n ω.1 < 1 / 4} =
        infCubeMeasure.real {u : ℕ → ℝ × ℝ | S n u < 1 / 4} := by
    have hpre : {ω : cubeCouplingSpace n | S n ω.1 < 1 / 4} =
        Prod.fst ⁻¹' (S n ⁻¹' Set.Iio (1 / 4)) := rfl
    rw [Measure.real, Measure.real, hpre, cubeCouplingMeasure_eq_prod,
      ← Measure.map_apply measurable_fst (hS_meas n measurableSet_Iio),
      Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  exact hfst ▸ hmeas_le

/-- **Asymptotic equivalence in distribution between cube and boundary distances**
(Section 4.2, lines 1037–1047):
$$\sqrt{n+1}\left((n+1)^{-1/2}\|X^{(n+1)} - Y^{(n+1)}\|_2 - \sqrt{\frac{2}{3}}\right)
\overset{d}{\sim}
\sqrt{n+1}\left((n+1)^{-1/2}\|\tilde{X}^{(n+1)} - \tilde{Y}^{(n+1)}\|_2 -
  \sqrt{\frac{2}{3}}\right).$$ -/
theorem asympEquivInDist_linfBall_linfSphere :
    AsympEquivInDist atTop cubeCouplingMeasure
      (fun n ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (linfNormDist (n + 1) (cubeCouplingBallPair n ω).1 (cubeCouplingBallPair n ω).2 -
          Real.sqrt (2 / 3)))
      (fun n ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (linfNormDist (n + 1) (cubeCouplingSpherePair n ω).1 (cubeCouplingSpherePair n ω).2 -
          Real.sqrt (2 / 3))) :=
  asympEquivInDist_linfBall_linfSphere_aux

private lemma clt_linfSphere_aux :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun n ↦ EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _ _ _
      (fun (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (linfNormDist (n + 1) p.1 p.2 - Real.sqrt (2 / 3)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ (linfSphereUniformMeasure (n + 1)).prod (linfSphereUniformMeasure (n + 1)))
      (fun n ↦
        have : IsProbabilityMeasure (linfSphereUniformMeasure (n + 1)) :=
          isProbabilityMeasure_linfSphereUniformMeasure n
        Measure.prod.instIsProbabilityMeasure _ _)
      (gaussianReal 0 (7 / 30 : ℝ≥0)) _ := by
  have : ∀ n : ℕ, IsProbabilityMeasure (cubeCouplingMeasure n) :=
    isProbabilityMeasure_cubeCouplingMeasure
  have : ∀ n : ℕ, IsProbabilityMeasure (linfBallUniformMeasure (n + 1)) := fun n ↦
    isProbabilityMeasure_linfBallUniformMeasure (n + 1)
  have : ∀ n : ℕ, IsProbabilityMeasure (linfSphereUniformMeasure (n + 1)) := fun n ↦
    isProbabilityMeasure_linfSphereUniformMeasure n
  let f (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
    Real.sqrt ((n + 1 : ℕ) : ℝ) * (linfNormDist (n + 1) p.1 p.2 - Real.sqrt (2 / 3))
  have hf_meas (n : ℕ) : Measurable (f n) := by
    simp_rw [f, linfNormDist_def]
    refine measurable_const.mul (((measurable_const.mul ?_).sub_const _))
    exact (continuous_fst.sub continuous_snd).norm.measurable
  have hball_coup :
      TendstoInDistribution (fun n ω ↦ f n (cubeCouplingBallPair n ω)) atTop (id : ℝ → ℝ)
        cubeCouplingMeasure (gaussianReal 0 (7 / 30 : ℝ≥0)) := by
    have hmap (n : ℕ) :
        (cubeCouplingMeasure n).map (fun ω ↦ f n (cubeCouplingBallPair n ω)) =
          ((linfBallUniformMeasure (n + 1)).prod (linfBallUniformMeasure (n + 1))).map (f n) := by
      have hcomp :
          (fun ω ↦ f n (cubeCouplingBallPair n ω)) = f n ∘ cubeCouplingBallPair n := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (hf_meas n).aemeasurable
        (hasLaw_cubeCouplingBallPair n).aemeasurable, (hasLaw_cubeCouplingBallPair n).map_eq]
    have hseq :
        (fun n ↦ (⟨(cubeCouplingMeasure n).map (fun ω ↦ f n (cubeCouplingBallPair n ω)),
          inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun n ↦ ⟨((linfBallUniformMeasure (n + 1)).prod
          (linfBallUniformMeasure (n + 1))).map (f n), inferInstance⟩ := by
      ext1 n
      exact ProbabilityMeasure.toMeasure_injective (hmap n)
    refine ⟨fun n ↦ (hf_meas n).comp_aemeasurable (hasLaw_cubeCouplingBallPair n).aemeasurable,
      aemeasurable_id, ?_⟩
    rw [hseq]
    exact clt_linfBall_aux.tendsto
  have hsphere_coup :
      TendstoInDistribution (fun n ω ↦ f n (cubeCouplingSpherePair n ω)) atTop (id : ℝ → ℝ)
        cubeCouplingMeasure (gaussianReal 0 (7 / 30 : ℝ≥0)) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hball_coup
      (fun n ↦ (hf_meas n).comp_aemeasurable (hasLaw_cubeCouplingSpherePair n).aemeasurable) ?_
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((asympEquivInDist_def _ _ _ _).mp
        asympEquivInDist_linfBall_linfSphere_aux (ε / 2) (half_pos hε))
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm] at hω ⊢
    linarith [half_lt_self hε]
  have hmap (n : ℕ) :
      ((linfSphereUniformMeasure (n + 1)).prod (linfSphereUniformMeasure (n + 1))).map (f n) =
        (cubeCouplingMeasure n).map (fun ω ↦ f n (cubeCouplingSpherePair n ω)) := by
    have hcomp :
        (fun ω ↦ f n (cubeCouplingSpherePair n ω)) = f n ∘ cubeCouplingSpherePair n := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (hf_meas n).aemeasurable
      (hasLaw_cubeCouplingSpherePair n).aemeasurable,
      (hasLaw_cubeCouplingSpherePair n).map_eq]
  have hseq :
      (fun n ↦ (⟨((linfSphereUniformMeasure (n + 1)).prod
          (linfSphereUniformMeasure (n + 1))).map (f n), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨(cubeCouplingMeasure n).map (fun ω ↦ f n (cubeCouplingSpherePair n ω)),
        inferInstance⟩ := by
    ext1 n
    exact ProbabilityMeasure.toMeasure_injective (hmap n)
  refine ⟨fun n ↦ (hf_meas n).aemeasurable, aemeasurable_id, ?_⟩
  rw [hseq]
  exact hsphere_coup.tendsto

/-- **Central limit theorem for the boundary of the unit cube $\partial B_\infty^{n+1}$**
(`Thm:CLTforCube`, cube boundary): for independent random vectors
$\tilde{X}^{(n+1)}, \tilde{Y}^{(n+1)} \sim \mathrm{Unif}(\partial B_\infty^{n+1})$,
$$\sqrt{n+1}\left((n+1)^{-1/2}\|\tilde{X}^{(n+1)} - \tilde{Y}^{(n+1)}\|_2 -
  \sqrt{\frac{2}{3}}\right) \xrightarrow{d} \mathcal{N}\!\left(0, \frac{7}{30}\right).$$ -/
theorem clt_linfSphere :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun n ↦ EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _ _ _
      (fun (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (linfNormDist (n + 1) p.1 p.2 - Real.sqrt (2 / 3)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ (linfSphereUniformMeasure (n + 1)).prod (linfSphereUniformMeasure (n + 1)))
      (fun n ↦
        have : IsProbabilityMeasure (linfSphereUniformMeasure (n + 1)) :=
          isProbabilityMeasure_linfSphereUniformMeasure n
        Measure.prod.instIsProbabilityMeasure _ _)
      (gaussianReal 0 (7 / 30 : ℝ≥0)) _ :=
  clt_linfSphere_aux

end Papers.arxiv_2512_24367
