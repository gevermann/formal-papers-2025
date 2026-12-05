module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20548.SobolevMembership

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Non-Archimedean Integration by Parts and Nonlocal Green Identity

Formalization of Section 4 (`\label{sec4}`, `\eqref{4-1}`, `\eqref{4-2}`, `\eqref{4-3}`) of
Alexandra V. Antoniouk and Anatoly N. Kochubei, *Non-Archimedean Neumann problem: weak and strong
solutions* (`arXiv:2508.20548v1`) under standard Lean axioms.

Over a nonarchimedean local field $K$ with normalized product Haar measure $\mu_{K^n}$ on $K^n$
and closed ultrametric ball $\Omega = B_N(K^n)$, this module establishes:

1. **Symmetric ball cancellation**: coordinate-swap antisymmetry and vanishing of the double and
   iterated Vladimirov--Taibleson difference integrals over $B_N(K^n) \times B_N(K^n)$.
2. **Nonlocal divergence identity**: $\int_{B_N} (D^{\alpha, n} u)(x)\, dx =
   -\int_{B_N^c} (\mathcal{N}_\alpha u)(y)\, dy$ for bounded locally constant $u$ ($\alpha > 0$).
3. **Nonlocal Green / integration-by-parts identity**: for $\alpha > 0$, bounded locally constant
   $u$, and any fractional Sobolev test function $v \in H^\alpha_{B_N(K^n), 0}$ (in particular any
   bounded locally constant $v$), both $v \cdot D^{\alpha, n} u$ on $B_N(K^n)$ and
   $v \cdot \mathcal{N}_\alpha u$ on $B_N(K^n)^c$ are integrable, and
   $$\frac{c_{n, \alpha}}{2} \iint_{(K^n \times K^n) \setminus (B_N^c \times B_N^c)}
       \frac{(u(x) - u(y))(v(x) - v(y))}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\, dx\, dy
     = \int_{B_N} v(x) (D^{\alpha, n} u)(x)\, dx
       + \int_{B_N^c} v(y) (\mathcal{N}_\alpha u)(y)\, dy.$$

## Main declarations

* `Papers.arxiv_2508_20548.section4_ball_double_integral_swap`,
  `Papers.arxiv_2508_20548.section4_ball_double_integral_eq_zero`,
  `Papers.arxiv_2508_20548.section4_iterated_ball_integral_eq_zero`: coordinate-swap symmetry
  and vanishing of the double and iterated difference integrals over $B_N(K^n) \times B_N(K^n)$.
* `Papers.arxiv_2508_20548.section4_divergence_identity`: nonlocal divergence theorem relating
  $\int_{B_N} D^{\alpha, n} u$ and $-\int_{B_N^c} \mathcal{N}_\alpha u$.
* `Papers.arxiv_2508_20548.integrableOn_mul_vladimirovOp_ball`,
  `Papers.arxiv_2508_20548.integrableOn_mul_neumannNormalOp_compl`: $L^1$ integrability of
  $v \cdot D^{\alpha, n} u$ on $B_N(K^n)$ and $v \cdot \mathcal{N}_\alpha u$ on $B_N(K^n)^c$ for
  bounded locally constant $u$ and $v \in H^\alpha_{B_N(K^n), 0}$.
* `Papers.arxiv_2508_20548.section4_green_identity_memFractionalSobolev`,
  `Papers.arxiv_2508_20548.section4_green_identity`,
  `Papers.arxiv_2508_20548.section4_green_identity_of_isStrongNeumannSol`: nonlocal Green /
  integration-by-parts identity with factor $c_{n, \alpha} / 2$ for fractional Sobolev test
  functions, bounded locally constant pairs, and strong Neumann solutions.
* `Papers.arxiv_2508_20548.errata_section4_unhalved_green_counterexample`: indicator witness
  $u = \mathbf{1}_{B_0(K^1)}$ confirming the factor $1 / 2$ on the left-hand side of the nonlocal
  Green identity over every nonarchimedean local field $K$.

## Source correspondence

* `Neumann_AK-10.tex`:
  - `\eqref{4-1}` (L448--452): `section4_ball_double_integral_swap`,
    `section4_ball_double_integral_eq_zero`, `section4_iterated_ball_integral_eq_zero`.
  - `\eqref{4-2}` (L453--457): `section4_divergence_identity`.
  - `\eqref{4-3}` (L458--464): `integrableOn_mul_vladimirovOp_ball`,
    `integrableOn_mul_neumannNormalOp_compl`, `section4_green_identity_memFractionalSobolev`,
    `section4_green_identity`, `section4_green_identity_of_isStrongNeumannSol`.

## Formalization Notes

* In `arXiv:2508.20548v1`, display `\eqref{4-3}` (Section 4, L460) writes the prefactor
  $c_{n, \alpha}$ rather than $c_{n, \alpha} / 2$ on the left-hand side; Section 5 (L470) uses the
  halved prefactor $c_{n, \alpha} / 2$ in the weak formulation (matching Dipierro, Ros-Oton, and
  Valdinoci, *Rev. Mat. Iberoam.* 33 (2017), Lemma 3.3). The theorems
  `section4_green_identity_memFractionalSobolev` and `section4_green_identity` formalize the
  identity with $c_{n, \alpha} / 2$, while `errata_section4_unhalved_green_counterexample` shows
  that $u = v = \mathbf{1}_{B_0(K^1)}$ ($n = 1$, $N = 0$, $\alpha = 1$) refutes the unhalved
  prefactor over every nonarchimedean local field $K$.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2508_20548

/-! ### Antisymmetry Vanishing on $B_N(K^n) \times B_N(K^n)$ -/

section BallDoubleIntegralAntisymmetry

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **Coordinate-swap antisymmetry on $B_N(K^n) \times B_N(K^n)$:** whenever the
Vladimirov--Taibleson difference quotient $(u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$
is integrable on $B_N(K^n) \times B_N(K^n)$, exchanging $(x, y) \leftrightarrow (y, x)$ equates the
double integral of $(u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$ with that of
$(u(y) - u(x)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$. -/
theorem section4_ball_double_integral_swap {n : ℕ} {α : ℝ} {N : ℤ} {u : (Fin n → K) → ℝ}
    (hInt : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (localClosedBall K n N ×ˢ localClosedBall K n N)
      ((localVecAddHaar K n).prod (localVecAddHaar K n))) :
    vladimirovConst K n α *
        ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
          (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
          ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) =
      vladimirovConst K n α *
        ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
          (u p.2 - u p.1) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
          ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  congr 1
  have hInt_prod : Integrable
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      ((μ.restrict B).prod (μ.restrict B)) := by
    rwa [Measure.prod_restrict B B]
  have hInt_rev : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.2 - u p.1) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (B ×ˢ B) (μ.prod μ) :=
    hInt.neg.congr_fun (fun p _ ↦ by dsimp only [Pi.neg_apply]; ring)
      ((measurableSet_localClosedBall n N).prod (measurableSet_localClosedBall n N))
  rw [setIntegral_prod _ hInt, integral_integral_swap hInt_prod]
  have hcomm :
      (∫ y in B, ∫ x in B,
          (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) ∂μ ∂μ) =
        ∫ x in B, ∫ y in B,
          (u y - u x) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) ∂μ ∂μ :=
    setIntegral_congr_fun (measurableSet_localClosedBall n N) fun x _ ↦
      setIntegral_congr_fun (measurableSet_localClosedBall n N) fun y _ ↦ by
        rw [localSupNorm_sub_comm y x]
  rw [hcomm, ← setIntegral_prod _ hInt_rev]

/-- **Vanishing of the double difference integral on $B_N(K^n) \times B_N(K^n)$:** whenever
$(x, y) \mapsto (u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$ is integrable on
$B_N(K^n) \times B_N(K^n)$, its weighted double integral over $B_N(K^n) \times B_N(K^n)$ equals
zero. -/
theorem section4_ball_double_integral_eq_zero {n : ℕ} {α : ℝ} {N : ℤ} {u : (Fin n → K) → ℝ}
    (hInt : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (localClosedBall K n N ×ˢ localClosedBall K n N)
      ((localVecAddHaar K n).prod (localVecAddHaar K n))) :
    vladimirovConst K n α *
        ∫ p in localClosedBall K n N ×ˢ localClosedBall K n N,
          (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
          ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) = 0 := by
  rw [setIntegral_prod _ hInt, setIntegral_prod_localClosedBall_vladimirov_eq_zero hInt, mul_zero]

/-- **Vanishing of the iterated difference integral on $B_N(K^n) \times B_N(K^n)$:** whenever
$(x, y) \mapsto (u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{n + \alpha}$ is product-integrable on
$B_N(K^n) \times B_N(K^n)$,
$$c_{n, \alpha} \int_{B_N(K^n)} \int_{B_N(K^n)}
  \frac{u(x) - u(y)}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\, dy\, dx = 0.$$ -/
theorem section4_iterated_ball_integral_eq_zero {n : ℕ} {α : ℝ} {N : ℤ} {u : (Fin n → K) → ℝ}
    (hInt : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
      (localClosedBall K n N ×ˢ localClosedBall K n N)
      ((localVecAddHaar K n).prod (localVecAddHaar K n))) :
    vladimirovConst K n α *
        ∫ x in localClosedBall K n N,
          (∫ y in localClosedBall K n N,
            (u x - u y) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)
            ∂(localVecAddHaar K n))
          ∂(localVecAddHaar K n) = 0 := by
  rw [← setIntegral_prod _ hInt, section4_ball_double_integral_eq_zero hInt]

end BallDoubleIntegralAntisymmetry

/-! ### Nonlocal Divergence Identity -/

section NonlocalDivergenceIdentity

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **Nonlocal divergence theorem on a closed ultrametric ball:** for $\alpha > 0$,
$N \in \mathbb{Z}$, and any bounded locally constant function $u : K^n \to \mathbb{R}$,
$$\int_{B_N(K^n)} (D^{\alpha, n} u)(x)\, d\mu_{K^n}(x)
  = -\int_{(B_N(K^n))^c} (\mathcal{N}_\alpha u)(y)\, d\mu_{K^n}(y).$$ -/
theorem section4_divergence_identity {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    {u : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C) :
    ∫ x in localClosedBall K n N, vladimirovOp K n α u x ∂(localVecAddHaar K n) =
      -∫ y in (localClosedBall K n N)ᶜ,
          neumannNormalOp K n α (localClosedBall K n N) u y ∂(localVecAddHaar K n) := by
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  have hB_meas : MeasurableSet B := measurableSet_localClosedBall n N
  let Kker : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦
    (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
  have hInt_off := integrableOn_offComplDomain_vladimirov_of_isLocallyConstant_bounded
    hα N hu hu_bdd
  have hInt_Buniv : IntegrableOn Kker (B ×ˢ univ) (μ.prod μ) :=
    hInt_off.mono_set prod_subset_offComplDomain_left
  have hInt_BB : IntegrableOn Kker (B ×ˢ B) (μ.prod μ) :=
    hInt_off.mono_set prod_subset_offComplDomain_left
  have hInt_BBc : IntegrableOn Kker (B ×ˢ Bᶜ) (μ.prod μ) :=
    hInt_off.mono_set prod_subset_offComplDomain_left
  have hInt_BcB : IntegrableOn Kker (Bᶜ ×ˢ B) (μ.prod μ) :=
    hInt_off.mono_set prod_subset_offComplDomain_right
  have hlhs : ∫ x in B, vladimirovOp K n α u x ∂μ =
      vladimirovConst K n α * ∫ p in B ×ˢ univ, Kker p ∂(μ.prod μ) := by
    simp_rw [vladimirovOp_def]
    rw [integral_const_mul, setIntegral_prod Kker hInt_Buniv]
    congr 1
    exact setIntegral_congr_fun hB_meas fun x _ ↦ setIntegral_univ.symm
  have hunion : B ×ˢ (univ : Set (Fin n → K)) = (B ×ˢ B) ∪ (B ×ˢ Bᶜ) := by
    rw [← Set.prod_union, Set.union_compl_self]
  have hdisj : Disjoint (B ×ˢ B) (B ×ˢ Bᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  let sw := MeasurableEquiv.prodComm (α := Fin n → K) (β := Fin n → K)
  have hsw_mp : MeasurePreserving sw (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have hpre : sw ⁻¹' (B ×ˢ Bᶜ) = Bᶜ ×ˢ B := by
    ext ⟨x, y⟩; exact and_comm
  have hcross : ∫ p in B ×ˢ Bᶜ, Kker p ∂(μ.prod μ) =
      -∫ y in Bᶜ, (∫ x in B, Kker (y, x) ∂μ) ∂μ := by
    calc ∫ p in B ×ˢ Bᶜ, Kker p ∂(μ.prod μ)
      _ = ∫ p in sw ⁻¹' (B ×ˢ Bᶜ), Kker (sw p) ∂(μ.prod μ) := by
          rw [← setIntegral_map_equiv sw Kker (B ×ˢ Bᶜ), hsw_mp.map_eq]
      _ = ∫ p in Bᶜ ×ˢ B, (-Kker p) ∂(μ.prod μ) := by
          rw [hpre]
          refine setIntegral_congr_fun (hB_meas.compl.prod hB_meas) fun p _ ↦ ?_
          change (u p.2 - u p.1) / (localSupNorm K n (p.2 - p.1)) ^ ((n : ℝ) + α) = _
          rw [localSupNorm_sub_comm p.2 p.1]; ring
      _ = -∫ y in Bᶜ, (∫ x in B, Kker (y, x) ∂μ) ∂μ := by
          rw [integral_neg, setIntegral_prod Kker hInt_BcB]
  rw [hlhs, hunion, setIntegral_union hdisj (hB_meas.prod hB_meas.compl) hInt_BB hInt_BBc,
    mul_add, section4_ball_double_integral_eq_zero hInt_BB, zero_add, hcross, mul_neg]
  congr 1
  simp_rw [neumannNormalOp_def]
  exact (integral_const_mul _ _).symm

end NonlocalDivergenceIdentity

/-! ### Nonlocal Green / Integration-by-Parts Identity -/

section NonlocalGreenIdentity

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma sq_rpow_half_eq_local {x a : ℝ} (hx : 0 ≤ x) :
    (x ^ (a / 2)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

/-- **Interior pairing integrability:** for $\alpha > 0$, bounded locally constant
$u : K^n \to \mathbb{R}$, and $v \in H^\alpha_{B_N(K^n), 0}$, the product
$x \mapsto v(x) (D^{\alpha, n} u)(x)$ is integrable on $B_N(K^n)$. -/
theorem integrableOn_mul_vladimirovOp_ball {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {u v : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C)
    (hv : MemFractionalSobolev K n α N 0 v) :
    IntegrableOn (fun x ↦ v x * vladimirovOp K n α u x)
      (localClosedBall K n N) (localVecAddHaar K n) :=
  hv.memLp_ball.integrable_mul
    (memLp_vladimirovOp_ball_of_isLocallyConstant_bounded hα N hu hu_bdd)

/-- **Exterior Neumann pairing integrability:** for $\alpha > 0$, bounded locally constant
$u : K^n \to \mathbb{R}$, and $v \in H^\alpha_{B_N(K^n), 0}$, the product
$y \mapsto v(y) (\mathcal{N}_\alpha u)(y)$ is integrable on $(B_N(K^n))^c$. -/
theorem integrableOn_mul_neumannNormalOp_compl {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {u v : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C)
    (hv : MemFractionalSobolev K n α N 0 v) :
    IntegrableOn (fun y ↦ v y * neumannNormalOp K n α (localClosedBall K n N) u y)
      (localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
  obtain ⟨hg_int, hiff⟩ :=
    integrableOn_and_memFractionalSobolev_iff_of_eqOn_neumannNormalOp hα hu hu_bdd
      (fun _ _ ↦ rfl)
  exact (integrableOn_mul_of_memFractionalSobolev hg_int ((hiff v).mpr hv)).congr_fun
    (fun _ _ ↦ mul_comm _ _) (measurableSet_localClosedBall n N).compl

private lemma integrableOn_abs_div_rpow_compl_of_memFractionalSobolev {n : ℕ} {α : ℝ}
    (hα : 0 < α) {N : ℤ} {v : (Fin n → K) → ℝ} (hv : MemFractionalSobolev K n α N 0 v) :
    IntegrableOn (fun y ↦ |v y| / (localSupNorm K n y) ^ ((n : ℝ) + α))
      (localClosedBall K n N)ᶜ (localVecAddHaar K n) := by
  set μc := (localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ
  let f₁ : (Fin n → K) → ℝ := fun y ↦ |v y| / (localSupNorm K n y) ^ (((n : ℝ) + α) / 2)
  let f₂ : (Fin n → K) → ℝ := fun y ↦ ((localSupNorm K n y) ^ (((n : ℝ) + α) / 2))⁻¹
  have hf₂_meas : Measurable f₂ := (((continuous_localSupNorm n).measurable).pow_const _).inv
  have hf₁_meas : AEStronglyMeasurable f₁ μc := by
    rw [show f₁ = fun y ↦ |v y| * f₂ y from funext fun _ ↦ div_eq_mul_inv _ _]
    exact (continuous_abs.comp_aestronglyMeasurable hv.aestronglyMeasurable.restrict).mul
      hf₂_meas.aestronglyMeasurable
  have hf₁_L2 : MemLp f₁ 2 μc :=
    (memLp_two_iff_integrable_sq hf₁_meas).mpr <|
      (integrableOn_sq_div_rpow_compl_of_memFractionalSobolev hα hv).congr
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [f₁]
          rw [div_pow, sq_abs, sq_rpow_half_eq_local (localSupNorm_nonneg y)])
  have hf₂_L2 : MemLp f₂ 2 μc :=
    (memLp_two_iff_integrable_sq hf₂_meas.aestronglyMeasurable).mpr <|
      (integrableOn_inv_rpow_localClosedBall_compl hα N).congr
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [f₂]
          rw [inv_pow, sq_rpow_half_eq_local (localSupNorm_nonneg y)])
  refine (hf₁_L2.integrable_mul hf₂_L2).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.mul_apply, f₁, f₂]
  rw [div_eq_mul_inv, mul_assoc, ← sq, inv_pow,
    sq_rpow_half_eq_local (localSupNorm_nonneg y), ← div_eq_mul_inv]

private lemma integrableOn_prod_ball_univ_mul_vladimirov {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : ℤ} {u v : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C)
    (hv : MemFractionalSobolev K n α N 0 v) :
    IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        v p.1 * ((u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)))
      (localClosedBall K n N ×ˢ univ)
      ((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
  rcases hu_bdd with ⟨C, hC⟩
  let M₀ : ℝ := max C 0
  have hM₀ : ∀ x : Fin n → K, ‖u x‖ ≤ M₀ := fun x ↦
    (Real.norm_eq_abs _ ▸ hC x).trans (le_max_left _ _)
  obtain ⟨M, _, huM⟩ := exists_uniform_ball_of_isLocallyConstant_on_ball N hu
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  let Kker : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦
    (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
  let F : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦ v p.1 * Kker p
  have hK_meas : Measurable Kker :=
    ((hu.continuous.measurable.comp measurable_fst).sub
      (hu.continuous.measurable.comp measurable_snd)).div
      (((continuous_localSupNorm n).comp
        (continuous_fst.sub continuous_snd)).measurable.pow_const _)
  have hprod_eq : (μ.prod μ).restrict (B ×ˢ (univ : Set (Fin n → K))) = (μ.restrict B).prod μ := by
    rw [← Measure.prod_restrict B univ, Measure.restrict_univ]
  have hF_meas : AEStronglyMeasurable F ((μ.restrict B).prod μ) := by
    rw [← hprod_eq]
    exact ((hv.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hK_meas.aestronglyMeasurable).restrict
  rw [IntegrableOn, hprod_eq, integrable_prod_iff hF_meas]
  refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · dsimp only [F, Kker]
    exact (integrable_vladimirovIntegrand_of_isLocallyConstant_bounded hα hu
      ⟨M₀, hM₀⟩ x).const_mul (v x)
  let boundVal : ℝ :=
    (2 * M₀) * ∫ z in (localClosedBall K n M)ᶜ, ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹ ∂μ
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  refine ((hv.memLp_ball.integrable one_le_two).norm.mul_const boundVal).mono'
    (hF_meas.norm.integral_prod_right' (ν := μ)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_localClosedBall n N)] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [F, norm_mul]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (v x))
  set Bx : Set (Fin n → K) := (fun y : Fin n → K ↦ x - y) ⁻¹' localClosedBall K n M
  have hBx_meas : MeasurableSet Bx :=
    (measurableSet_localClosedBall n M).preimage (continuous_const.sub continuous_id).measurable
  have hy_eq {y : Fin n → K} (hy : y ∈ Bx) : u y = u x := by
    have hneg : y - x ∈ localClosedBall K n M := by
      simpa [neg_sub] using neg_mem_localClosedBall (show x - y ∈ localClosedBall K n M from hy)
    simpa [add_sub_cancel] using huM x hx (y - x) hneg
  have hint_x := (integrable_vladimirovIntegrand_of_isLocallyConstant_bounded hα hu
    ⟨M₀, hM₀⟩ x).norm
  have h0 : EqOn (fun y : Fin n → K ↦ ‖Kker (x, y)‖) (fun _ ↦ 0) Bx :=
    fun y hy ↦ by dsimp only [Kker]; simp [hy_eq hy]
  rw [← setIntegral_univ, ← Set.union_compl_self Bx,
    setIntegral_union disjoint_compl_right hBx_meas.compl hint_x.integrableOn hint_x.integrableOn,
    setIntegral_congr_fun hBx_meas h0, integral_zero, zero_add]
  let e : (Fin n → K) ≃ᵐ (Fin n → K) := (Homeomorph.subLeft x).toMeasurableEquiv
  have he_mp : MeasurePreserving e μ μ := measurePreserving_sub_left_localVecAddHaar x
  let fDom : (Fin n → K) → ℝ := fun z ↦ (2 * M₀) * ((localSupNorm K n z) ^ ((n : ℝ) + α))⁻¹
  have hdom_int : IntegrableOn (fDom ∘ e) Bxᶜ μ := by
    change IntegrableOn (fDom ∘ e) (e ⁻¹' (localClosedBall K n M)ᶜ) μ
    rw [he_mp.integrableOn_comp_preimage e.measurableEmbedding]
    exact (integrableOn_inv_rpow_localClosedBall_compl hα M).const_mul _
  have heval : ∫ y in Bxᶜ, (fDom ∘ e) y ∂μ = boundVal := by
    change ∫ y in e ⁻¹' (localClosedBall K n M)ᶜ, fDom (e y) ∂μ = _
    rw [← setIntegral_map_equiv e fDom (localClosedBall K n M)ᶜ, he_mp.map_eq]
    exact integral_const_mul _ _
  rw [← heval]
  refine setIntegral_mono_on hint_x.integrableOn hdom_int hBx_meas.compl fun y _ ↦ ?_
  dsimp only [Kker, fDom, Function.comp_apply, e, Homeomorph.toMeasurableEquiv_coe,
    Homeomorph.subLeft_apply]
  rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (localSupNorm_nonneg _) _), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le (u x) (u y), hM₀ x, hM₀ y])
    (inv_nonneg.mpr (Real.rpow_nonneg (localSupNorm_nonneg _) _))

private lemma integrableOn_prod_compl_ball_mul_vladimirov {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : ℤ} {u v : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C)
    (hv : MemFractionalSobolev K n α N 0 v) :
    IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        v p.1 * ((u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)))
      ((localClosedBall K n N)ᶜ ×ˢ localClosedBall K n N)
      ((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
  rcases hu_bdd with ⟨C, hC⟩
  let M₀ : ℝ := max C 0
  have hM₀ : ∀ x : Fin n → K, |u x| ≤ M₀ := fun x ↦ (hC x).trans (le_max_left _ _)
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  have hB_meas : MeasurableSet B := measurableSet_localClosedBall n N
  let Kker : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦
    (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
  have hK_meas : Measurable Kker :=
    ((hu.continuous.measurable.comp measurable_fst).sub
      (hu.continuous.measurable.comp measurable_snd)).div
      (((continuous_localSupNorm n).comp
        (continuous_fst.sub continuous_snd)).measurable.pow_const _)
  have hF_meas : AEStronglyMeasurable (fun p ↦ v p.1 * Kker p)
      ((μ.prod μ).restrict (Bᶜ ×ˢ B)) :=
    ((hv.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hK_meas.aestronglyMeasurable).restrict
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  have hdom_prod : Integrable
      (fun p : (Fin n → K) × (Fin n → K) ↦
        ((2 * M₀) * (|v p.1| / (localSupNorm K n p.1) ^ ((n : ℝ) + α))) * (1 : ℝ))
      ((μ.restrict Bᶜ).prod (μ.restrict B)) :=
    ((integrableOn_abs_div_rpow_compl_of_memFractionalSobolev hα hv).const_mul (2 * M₀)).mul_prod
      (integrable_const (1 : ℝ))
  have hdom : IntegrableOn
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (2 * M₀) * (|v p.1| / (localSupNorm K n p.1) ^ ((n : ℝ) + α)))
      (Bᶜ ×ˢ B) (μ.prod μ) := by
    rw [IntegrableOn, ← Measure.prod_restrict Bᶜ B]
    simpa only [mul_one] using hdom_prod
  refine hdom.mono' hF_meas ?_
  filter_upwards [ae_restrict_mem (hB_meas.compl.prod hB_meas)] with p hp
  have hlt : localSupNorm K n p.2 < localSupNorm K n p.1 :=
    (mem_localClosedBall_iff.mp hp.2).trans_lt (not_le.mp hp.1)
  have hnorm_eq : localSupNorm K n (p.1 - p.2) = localSupNorm K n p.1 :=
    localSupNorm_sub_eq_left_of_lt hlt
  have hden_nonneg : 0 ≤ (localSupNorm K n p.1) ^ ((n : ℝ) + α) :=
    Real.rpow_nonneg (localSupNorm_nonneg p.1) _
  change ‖v p.1 * ((u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))‖ ≤ _
  rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, hnorm_eq,
    Real.norm_of_nonneg hden_nonneg, mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hden_nonneg
  rw [mul_comm |v p.1|]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (u p.1) (u p.2), hM₀ p.1, hM₀ p.2])
    (abs_nonneg (v p.1))

/-- **Nonlocal Green / integration-by-parts identity for fractional Sobolev test functions:** for
$\alpha > 0$, bounded locally constant $u : K^n \to \mathbb{R}$, and any
$v \in H^\alpha_{B_N(K^n), 0}$,
$$\frac{c_{n, \alpha}}{2}\, \mathcal{E}_{B_N(K^n)}(u, v)
  = \int_{B_N(K^n)} v(x) (D^{\alpha, n} u)(x)\, d\mu_{K^n}(x)
    + \int_{(B_N(K^n))^c} v(y) (\mathcal{N}_\alpha u)(y)\, d\mu_{K^n}(y).$$ -/
theorem section4_green_identity_memFractionalSobolev {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {u v : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C)
    (hv : MemFractionalSobolev K n α N 0 v) :
    (vladimirovConst K n α / 2) * gagliardoEnergy K n α (localClosedBall K n N) u v =
      (∫ x in localClosedBall K n N, v x * vladimirovOp K n α u x ∂(localVecAddHaar K n)) +
        (∫ y in (localClosedBall K n N)ᶜ,
          v y * neumannNormalOp K n α (localClosedBall K n N) u y ∂(localVecAddHaar K n)) := by
  set B := localClosedBall K n N
  set μ := localVecAddHaar K n
  have hB_meas : MeasurableSet B := measurableSet_localClosedBall n N
  let F_left : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦
    v p.1 * ((u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
  let F_right : (Fin n → K) × (Fin n → K) → ℝ := fun p ↦
    v p.2 * ((u p.2 - u p.1) / (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α))
  have hdecomp : offComplDomain n B = (B ×ˢ univ) ∪ (Bᶜ ×ˢ B) := by
    ext ⟨x, y⟩
    simp only [mem_offComplDomain_iff, mem_union, mem_prod, mem_univ, mem_compl_iff, and_true]
    tauto
  have hdisj : Disjoint (B ×ˢ (univ : Set (Fin n → K))) (Bᶜ ×ˢ B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have hInt_Buniv := integrableOn_prod_ball_univ_mul_vladimirov hα hu hu_bdd hv
  have hInt_BcB := integrableOn_prod_compl_ball_mul_vladimirov hα hu hu_bdd hv
  have hInt_left : IntegrableOn F_left (offComplDomain n B) (μ.prod μ) :=
    hdecomp ▸ hInt_Buniv.union hInt_BcB
  let sw := MeasurableEquiv.prodComm (α := Fin n → K) (β := Fin n → K)
  have hsw_mp : MeasurePreserving sw (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have hpre_off : sw ⁻¹' (offComplDomain n B) = offComplDomain n B := by
    ext ⟨x, y⟩
    change (y, x) ∈ offComplDomain n B ↔ (x, y) ∈ offComplDomain n B
    simp only [mem_offComplDomain_iff, or_comm]
  have hF_swap : F_right = F_left ∘ sw := by
    ext ⟨x, y⟩
    change v y * ((u y - u x) / (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) =
      v y * ((u y - u x) / (localSupNorm K n (y - x)) ^ ((n : ℝ) + α))
    rw [localSupNorm_sub_comm y x]
  have hInt_right : IntegrableOn F_right (offComplDomain n B) (μ.prod μ) := by
    rw [hF_swap, ← hpre_off, hsw_mp.integrableOn_comp_preimage sw.measurableEmbedding]
    exact hInt_left
  have hInt_eq : ∫ p in offComplDomain n B, F_right p ∂(μ.prod μ) =
      ∫ p in offComplDomain n B, F_left p ∂(μ.prod μ) := by
    rw [hF_swap]
    calc ∫ p in offComplDomain n B, F_left (sw p) ∂(μ.prod μ)
      _ = ∫ p in sw ⁻¹' (offComplDomain n B), F_left (sw p) ∂(μ.prod μ) := by rw [hpre_off]
      _ = ∫ p in offComplDomain n B, F_left p ∂(μ.prod μ) := by
          rw [← setIntegral_map_equiv sw F_left (offComplDomain n B), hsw_mp.map_eq]
  have hE_split : gagliardoEnergy K n α B u v =
      2 * ∫ p in offComplDomain n B, F_left p ∂(μ.prod μ) := by
    rw [gagliardoEnergy_def]
    have hpt (p : (Fin n → K) × (Fin n → K)) :
        (u p.1 - u p.2) * (v p.1 - v p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α) = F_left p + F_right p := by
      dsimp only [F_left, F_right]; ring
    simp_rw [hpt]
    rw [integral_add hInt_left hInt_right, hInt_eq, two_mul]
  have hpiece1 : vladimirovConst K n α * ∫ p in B ×ˢ univ, F_left p ∂(μ.prod μ) =
      ∫ x in B, v x * vladimirovOp K n α u x ∂μ := by
    rw [setIntegral_prod F_left hInt_Buniv, ← integral_const_mul]
    refine setIntegral_congr_fun hB_meas fun x _ ↦ ?_
    dsimp only [F_left]; rw [setIntegral_univ, integral_const_mul, vladimirovOp_def]; ring
  have hpiece2 : vladimirovConst K n α * ∫ p in Bᶜ ×ˢ B, F_left p ∂(μ.prod μ) =
      ∫ y in Bᶜ, v y * neumannNormalOp K n α B u y ∂μ := by
    rw [setIntegral_prod F_left hInt_BcB, ← integral_const_mul]
    refine setIntegral_congr_fun hB_meas.compl fun y _ ↦ ?_
    dsimp only [F_left]; rw [integral_const_mul, neumannNormalOp_def]; ring
  rw [hE_split]
  have hcancel : (vladimirovConst K n α / 2) *
      (2 * ∫ p in offComplDomain n B, F_left p ∂(μ.prod μ)) =
      vladimirovConst K n α * ∫ p in offComplDomain n B, F_left p ∂(μ.prod μ) := by ring
  rw [hcancel, hdecomp,
    setIntegral_union hdisj (hB_meas.compl.prod hB_meas) hInt_Buniv hInt_BcB,
    mul_add, hpiece1, hpiece2]

/-- **Nonlocal Green / integration-by-parts identity for bounded locally constant functions:** for
$\alpha > 0$, $N \in \mathbb{Z}$, and bounded locally constant $u, v : K^n \to \mathbb{R}$,
$$\frac{c_{n, \alpha}}{2} \iint_{(K^n \times K^n) \setminus (B_N^c \times B_N^c)}
    \frac{(u(x) - u(y))(v(x) - v(y))}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\, dx\, dy
  = \int_{B_N(K^n)} v(x) (D^{\alpha, n} u)(x)\, dx
    + \int_{(B_N(K^n))^c} v(y) (\mathcal{N}_\alpha u)(y)\, dy.$$ -/
theorem section4_green_identity {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    {u v : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C)
    (hv : IsLocallyConstant v) (hv_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |v x| ≤ C) :
    (vladimirovConst K n α / 2) * gagliardoEnergy K n α (localClosedBall K n N) u v =
      (∫ x in localClosedBall K n N, v x * vladimirovOp K n α u x ∂(localVecAddHaar K n)) +
        (∫ y in (localClosedBall K n N)ᶜ,
          v y * neumannNormalOp K n α (localClosedBall K n N) u y ∂(localVecAddHaar K n)) :=
  section4_green_identity_memFractionalSobolev hα hu hu_bdd
    (memFractionalSobolev_zero_of_isLocallyConstant_bounded hα N hv hv_bdd)

/-- **Strong-to-weak Green pairing:** every bounded locally constant strong solution $u$ of
$D^{\alpha, n} u = f$ on $B_N(K^n)$ and $\mathcal{N}_\alpha u = g$ on $(B_N(K^n))^c$ ($\alpha > 0$)
satisfies the weak variational identity against every $v \in H^\alpha_{B_N(K^n), \rho}$. -/
theorem section4_green_identity_of_isStrongNeumannSol {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {ρ f g u v : (Fin n → K) → ℝ} (hu : IsLocallyConstant u)
    (hu_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |u x| ≤ C)
    (hsol : IsStrongNeumannSol K n α (localClosedBall K n N) f g u)
    (hv : MemFractionalSobolev K n α N ρ v) :
    (vladimirovConst K n α / 2) * gagliardoEnergy K n α (localClosedBall K n N) u v =
      (∫ x in localClosedBall K n N, f x * v x ∂(localVecAddHaar K n)) +
        (∫ y in (localClosedBall K n N)ᶜ, g y * v y ∂(localVecAddHaar K n)) := by
  rw [section4_green_identity_memFractionalSobolev hα hu hu_bdd hv.toZero]
  congr 1
  · exact setIntegral_congr_fun (measurableSet_localClosedBall n N) fun x hx ↦ by
      rw [(isStrongNeumannSol_iff.mp hsol).1 x hx, mul_comm]
  · exact setIntegral_congr_fun (measurableSet_localClosedBall n N).compl fun y hy ↦ by
      rw [(isStrongNeumannSol_iff.mp hsol).2 y hy, mul_comm]

end NonlocalGreenIdentity

/-! ### Counterexample to the Unhalved Prefactor $c_{n, \alpha}$ -/

section UnhalvedConstantCounterexample

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **Counterexample to the unhalved constant $c_{n, \alpha}$ in the nonlocal Green identity:**
over every nonarchimedean local field $K$, taking $n = 1$, $N = 0$, $\alpha = 1$, and
$u = \mathbf{1}_{B_0(K^1)}$, the function $u$ is locally constant and bounded by $1$, yet the
unhalved prefactor $c_{1, 1}$ strictly overshoots the interior-plus-exterior operator pairing by a
factor of $2$. -/
theorem errata_section4_unhalved_green_counterexample :
    let u : (Fin 1 → K) → ℝ := (localClosedBall K 1 0).indicator (fun _ ↦ (1 : ℝ))
    IsLocallyConstant u ∧ (∀ x : Fin 1 → K, |u x| ≤ 1) ∧
      vladimirovConst K 1 1 * gagliardoEnergy K 1 1 (localClosedBall K 1 0) u u ≠
        (∫ x in localClosedBall K 1 0, u x * vladimirovOp K 1 1 u x ∂(localVecAddHaar K 1)) +
          (∫ y in (localClosedBall K 1 0)ᶜ,
            u y * neumannNormalOp K 1 1 (localClosedBall K 1 0) u y ∂(localVecAddHaar K 1)) := by
  intro u
  set B := localClosedBall K 1 0
  set μ := localVecAddHaar K 1
  have hu_loc : IsLocallyConstant u := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    by_cases hx : x ∈ B
    · filter_upwards [(isOpen_localClosedBall 1 0).mem_nhds hx] with y hy
      dsimp only [u]; rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · filter_upwards [(isClosed_localClosedBall 1 0).isOpen_compl.mem_nhds hx] with y hy
      dsimp only [u]; rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  have hu_bdd : ∀ x : Fin 1 → K, |u x| ≤ 1 := fun x ↦ by
    dsimp only [u]
    by_cases hx : x ∈ B
    · simp [B, hx]
    · simp [B, hx]
  refine ⟨hu_loc, hu_bdd, ?_⟩
  have hgreen := section4_green_identity (K := K) zero_lt_one 0 hu_loc ⟨1, hu_bdd⟩
    hu_loc ⟨1, hu_bdd⟩
  have hcompl_zero : ∫ y in Bᶜ, u y * neumannNormalOp K 1 1 B u y ∂μ = 0 := by
    have h0 : EqOn (fun y : Fin 1 → K ↦ u y * neumannNormalOp K 1 1 B u y) (fun _ ↦ 0) Bᶜ :=
      fun y hy ↦ by dsimp only [u]; rw [Set.indicator_of_notMem hy, zero_mul]
    rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 0).compl h0, integral_zero]
  let C₀ : ℝ :=
    (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(1 : ℕ) : ℤ)) /
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(1 : ℝ) - ((1 : ℕ) : ℝ))) *
      (Nat.card 𝓀[K] : ℝ) ^ (-((0 : ℤ) : ℝ) * 1)
  have hball_eval : ∫ x in B, u x * vladimirovOp K 1 1 u x ∂μ = C₀ := by
    have hcongr : EqOn (fun x : Fin 1 → K ↦ u x * vladimirovOp K 1 1 u x) (fun _ ↦ C₀) B :=
      fun x hx ↦ by
        dsimp only [u]; rw [Set.indicator_of_mem hx, one_mul]
        exact vladimirovOp_indicator_localClosedBall_of_mem zero_lt_one hx
    rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 0) hcongr, setIntegral_const,
      measureReal_localVecAddHaar_localClosedBall, smul_eq_mul]
    simp
  have hC₀_pos : 0 < C₀ := by
    have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    dsimp only [C₀]
    exact mul_pos
      (div_pos (sub_pos.mpr (zpow_lt_one_of_neg₀ hq1 (by omega)))
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num))))
      (Real.rpow_pos_of_pos (zero_lt_one.trans hq1) _)
  intro hEq
  linarith [hgreen, hcompl_zero, hball_eval, hC₀_pos]

end UnhalvedConstantCounterexample

end Papers.arxiv_2508_20548
