module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.FlatTorus
public import Papers.arxiv_2504_03427.MainTheorem
public import Papers.arxiv_2504_03427.TorusHeatKernel

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Flat Torus Intended-Domain Witnesses (`m = 0` on `𝕋¹` and `m = 1` on `𝕋²`)

This module instantiates the main empirical Hodge Laplacian error bounds of `arXiv:2504.03427v2`
jointly on genuine flat Riemannian tori `UnitAddTorus (Fin d)` equipped with `torusKernel d`
(`TorusHeatKernel.lean`), without any unproved assumptions or toy proxies:

* **General Fourier cosine heat-Taylor bound** (`isHeatTaylorBounded_mFourier_re`): for any
  dimension `d`, any number of functions `ℓ`, and any tuple of integer wave vectors
  `k : Fin ℓ → (Fin d → ℤ)`, the smooth cosine modes `z ↦ (UnitAddTorus.mFourier (k a) z).re`
  satisfy `IsHeatTaylorBounded` for `torusKernel d` with an explicit closed-form constant `C₂`.
* **Witness 1 (`m = 0` on `UnitAddTorus (Fin 1)`, `n = 4`)** (`circleCosMode`,
  `circleCosMode_isHeatTaylorBounded`, `circleEmpiricalHodge_witness`): the first-harmonic cosine
  mode `cos(2π x₀)` has continuous Dirichlet energy `2 * π ^ 2 > 0` and satisfies
  `empiricalHodge_dirichlet_error_bound_zeroForm` jointly with probability `≥ 3 / 4`.
* **Witness 2 (`m = 1` on `UnitAddTorus (Fin 2)`, `n = 6`)** (`torusTwoCosModes`,
  `torusTwoCosModes_isHeatTaylorBounded`, `contUpDirichletEnergy_torusTwoCosModes`,
  `torusTwoEmpiricalHodge_witness`): the empirical `1`-form `cos(2π x₀) d(cos(2π x₁))` on the
  flat `2`-torus has continuous up Dirichlet energy `4 * π ^ 4 > 0` and satisfies
  `empiricalHodge_dirichlet_error_bound (m := 1)` jointly with probability `≥ 5 / 6`.

## Source correspondence

Supports joint intended-domain non-vacuity for Assumptions `\label{Ass:MH}`, `\label{Ass:GHB}`,
`\label{Ass:SP}`, Theorem `\label{thm:main:result}` (both `m = 0` and higher-order `m = 1`), and
Section 5.2 of `arXiv:2504.03427v2` under standard Lean axioms.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff FlatTorus Gradient InnerProductSpace Manifold
  Real Topology

namespace Papers.arxiv_2504_03427

/-! ### 1. General Fourier cosine heat-Taylor bound on `UnitAddTorus (Fin d)` -/

section GeneralFourierTaylor

private lemma abs_exp_neg_sub_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - 1 + u| ≤ u ^ 2 / 2 := by
  let φ₁ : ℝ → ℝ := fun s ↦ Real.exp (-s) - 1 + s
  have hφ₁_deriv : ∀ s : ℝ, HasDerivAt φ₁ (1 - Real.exp (-s)) s := fun s ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    convert (he.sub_const 1).add (hasDerivAt_id' s) using 1; ring
  have hφ₁_mono : MonotoneOn φ₁ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hφ₁_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ₁_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [interior_Ici] at hs
      have hspos : 0 < s := hs
      rw [(hφ₁_deriv s).deriv]
      linarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]
  have hφ₁_nn : ∀ s ≥ 0, 0 ≤ φ₁ s := fun s hs ↦ by
    have h0 : φ₁ 0 = 0 := by simp [φ₁]
    rw [← h0]; exact hφ₁_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  let φ₂ : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - φ₁ s
  have hφ₂_deriv : ∀ s : ℝ, HasDerivAt φ₂ (φ₁ s) s := fun s ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) s s := by
      convert ((hasDerivAt_pow 2 s).div_const 2) using 1; ring
    convert hsq.sub (hφ₁_deriv s) using 1; simp only [φ₁]; ring
  have hφ₂_mono : MonotoneOn φ₂ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hφ₂_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ₂_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [interior_Ici] at hs
      have hspos : 0 < s := hs
      rw [(hφ₂_deriv s).deriv]; exact hφ₁_nn s hspos.le
  have hφ₂_nn : 0 ≤ φ₂ u := by
    have h0 : φ₂ 0 = 0 := by simp [φ₂, φ₁]
    rw [← h0]; exact hφ₂_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  rw [abs_of_nonneg (hφ₁_nn u hu)]
  dsimp only [φ₂] at hφ₂_nn; linarith

private lemma mFourier_re_abs_le_one {d : ℕ} (k : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    |(UnitAddTorus.mFourier k z).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (UnitAddTorus.norm_mFourier_apply k z)

private lemma mFourier_re_mul_mFourier_re {d : ℕ} (u v : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    (UnitAddTorus.mFourier u z).re * (UnitAddTorus.mFourier v z).re =
      (1 / 2 : ℝ) * (UnitAddTorus.mFourier (u + v) z).re +
        (1 / 2 : ℝ) * (UnitAddTorus.mFourier (u - v) z).re := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean d z
  simp only [UnitAddTorus.ofEuclidean_def, TauCeti.UnitAddTorus.mFourier_coe_apply]
  let α : ℝ := 2 * π * ∑ i : Fin d, (u i : ℝ) * x.ofLp i
  let β : ℝ := 2 * π * ∑ i : Fin d, (v i : ℝ) * x.ofLp i
  have harg (w : Fin d → ℤ) :
      (2 * ↑π * Complex.I * ∑ i : Fin d, (w i : ℂ) * (x.ofLp i : ℂ)) =
        ((2 * π * ∑ i : Fin d, (w i : ℝ) * x.ofLp i : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hplus : 2 * π * ∑ i : Fin d, ((u + v) i : ℝ) * x.ofLp i = α + β := by
    simp only [α, β, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]; ring
  have hminus : 2 * π * ∑ i : Fin d, ((u - v) i : ℝ) * x.ofLp i = α - β := by
    simp only [α, β, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]; ring
  have hre (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [harg u, harg v, harg (u + v), harg (u - v), hre, hre, hre, hre, hplus, hminus,
    Real.cos_add, Real.cos_sub]
  ring

private lemma posLaplaceBeltrami_add {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : ContMDiff I 𝓘(ℝ) 2 ψ) (x : M) :
    posLaplaceBeltrami I (fun y ↦ φ y + ψ y) x =
      posLaplaceBeltrami I φ x + posLaplaceBeltrami I ψ x := by
  simp only [posLaplaceBeltrami_def]
  change -TauCeti.Manifold.laplaceBeltrami I (φ + ψ) x =
    -TauCeti.Manifold.laplaceBeltrami I φ x + -TauCeti.Manifold.laplaceBeltrami I ψ x
  rw [TauCeti.Manifold.laplaceBeltrami_add I hφ hψ x]; ring

private lemma posLaplaceBeltrami_const_mul {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (x : M) :
    posLaplaceBeltrami I (fun y ↦ c * φ y) x = c * posLaplaceBeltrami I φ x := by
  simp only [posLaplaceBeltrami_def]
  change -TauCeti.Manifold.laplaceBeltrami I (c • φ) x =
    c * -TauCeti.Manifold.laplaceBeltrami I φ x
  rw [TauCeti.Manifold.laplaceBeltrami_smul I c hφ x]; ring

private lemma heatOp_add {d : ℕ} {t : ℝ} (ht : 0 < t) {φ ψ : UnitAddTorus (Fin d) → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (x : UnitAddTorus (Fin d)) :
    heatOp (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d) t
        (fun y ↦ φ y + ψ y) x =
      heatOp (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d) t φ x +
        heatOp (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d) t ψ x := by
  let I := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  obtain ⟨hk_cont, _, _, _⟩ :=
    ((isHeatKernel_iff I (torusKernel d)).mp (torusKernel_isHeatKernel d)).1 t ht
  have hk_y : Continuous (fun y ↦ torusKernel d t x y) := hk_cont.comp (Continuous.prodMk_right x)
  simp_rw [heatOp_def, mul_add]
  exact integral_add
    ((hk_y.mul hφ).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hk_y.mul hψ).integrable_of_hasCompactSupport (.of_compactSpace _))

private lemma heatOp_const_mul {d : ℕ} (t c : ℝ) (φ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    heatOp (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d) t
        (fun y ↦ c * φ y) x =
      c * heatOp (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d) t φ x := by
  simp only [heatOp_def, mul_left_comm (torusKernel d t x _)]
  exact integral_const_mul c _

private lemma single_mFourier_re_bounds {d : ℕ} (u : Fin d → ℤ) (x : UnitAddTorus (Fin d))
    {t : ℝ} (ht : 0 < t) :
    let lam : ℝ := 4 * π ^ 2 * ∑ i : Fin d, (u i : ℝ) ^ 2
    |posLaplaceBeltrami (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (fun w ↦ (UnitAddTorus.mFourier u w).re) x| ≤ lam ∧
      |(heatOp (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d) t
            (fun w ↦ (UnitAddTorus.mFourier u w).re) x -
          (UnitAddTorus.mFourier u x).re +
          t * posLaplaceBeltrami (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
            (fun w ↦ (UnitAddTorus.mFourier u w).re) x) / t ^ 2| ≤ lam ^ 2 / 2 := by
  intro lam
  rw [posLaplaceBeltrami_mFourier_re, heatOp_torusKernel_mFourier_re ht]
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  have hcos_bd : |(UnitAddTorus.mFourier u x).re| ≤ 1 := mFourier_re_abs_le_one u x
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hlam_nn]
    simpa [lam] using mul_le_mul_of_nonneg_left hcos_bd hlam_nn
  · have hfac :
        (Real.exp (-lam * t) * (UnitAddTorus.mFourier u x).re -
            (UnitAddTorus.mFourier u x).re +
            t * (lam * (UnitAddTorus.mFourier u x).re)) / t ^ 2 =
          ((Real.exp (-(lam * t)) - 1 + lam * t) / t ^ 2) * (UnitAddTorus.mFourier u x).re := by
      ring_nf
    change |((Real.exp (-lam * t) * (UnitAddTorus.mFourier u x).re -
        (UnitAddTorus.mFourier u x).re +
        t * (lam * (UnitAddTorus.mFourier u x).re)) / t ^ 2)| ≤ lam ^ 2 / 2
    rw [hfac, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos ht)]
    have hexp := abs_exp_neg_sub_one_add_le (u := lam * t) (mul_nonneg hlam_nn ht.le)
    have hquot : |Real.exp (-(lam * t)) - 1 + lam * t| / t ^ 2 ≤ lam ^ 2 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos ht)]
      calc |Real.exp (-(lam * t)) - 1 + lam * t| ≤ (lam * t) ^ 2 / 2 := hexp
        _ = (lam ^ 2 / 2) * t ^ 2 := by ring
    calc (|Real.exp (-(lam * t)) - 1 + lam * t| / t ^ 2) * |(UnitAddTorus.mFourier u x).re|
        ≤ (lam ^ 2 / 2) * 1 := mul_le_mul hquot hcos_bd (abs_nonneg _) (by positivity)
      _ = lam ^ 2 / 2 := mul_one _

/-- Explicit closed-form smoothness and heat-Taylor constant for any family of Fourier cosine modes
`k : Fin ℓ → (Fin d → ℤ)` on `UnitAddTorus (Fin d)`. -/
def mFourierTaylorConst {d ℓ : ℕ} (k : Fin ℓ → (Fin d → ℤ)) : ℝ :=
  1 + 8 * π ^ 4 * (1 + ∑ a : Fin ℓ, ∑ b : Fin ℓ,
    ((∑ i : Fin d, (k a i + k b i : ℝ) ^ 2) ^ 2 +
      (∑ i : Fin d, (k a i - k b i : ℝ) ^ 2) ^ 2 +
      (∑ i : Fin d, (k a i : ℝ) ^ 2) ^ 2))

/-- Unfolding lemma for `mFourierTaylorConst`. -/
theorem mFourierTaylorConst_def {d ℓ : ℕ} (k : Fin ℓ → (Fin d → ℤ)) :
    mFourierTaylorConst k =
      1 + 8 * π ^ 4 * (1 + ∑ a : Fin ℓ, ∑ b : Fin ℓ,
        ((∑ i : Fin d, (k a i + k b i : ℝ) ^ 2) ^ 2 +
          (∑ i : Fin d, (k a i - k b i : ℝ) ^ 2) ^ 2 +
          (∑ i : Fin d, (k a i : ℝ) ^ 2) ^ 2)) :=
  (rfl)

/-- For any dimension `d`, any family size `ℓ`, and any tuple of integer wave vectors
`k : Fin ℓ → (Fin d → ℤ)`, the real Fourier cosine modes `z ↦ (UnitAddTorus.mFourier (k a) z).re`
satisfy `IsHeatTaylorBounded` with respect to `torusKernel d` with constant
`mFourierTaylorConst k`. -/
theorem isHeatTaylorBounded_mFourier_re (d ℓ : ℕ) (k : Fin ℓ → (Fin d → ℤ)) :
    IsHeatTaylorBounded (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (torusKernel d)
      (fun a z ↦ (UnitAddTorus.mFourier (k a) z).re) (mFourierTaylorConst k) := by
  let I := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  let f : Fin ℓ → UnitAddTorus (Fin d) → ℝ := fun a z ↦ (UnitAddTorus.mFourier (k a) z).re
  let C₂ : ℝ := mFourierTaylorConst k
  let term : Fin ℓ → Fin ℓ → ℝ := fun a b ↦
    (∑ i : Fin d, (k a i + k b i : ℝ) ^ 2) ^ 2 +
      (∑ i : Fin d, (k a i - k b i : ℝ) ^ 2) ^ 2 +
      (∑ i : Fin d, (k a i : ℝ) ^ 2) ^ 2
  have hterm_nn : ∀ a b : Fin ℓ, 0 ≤ term a b := fun a b ↦ by dsimp only [term]; positivity
  let totalSum : ℝ := ∑ a : Fin ℓ, ∑ b : Fin ℓ, term a b
  have hC₂_eq : C₂ = 1 + 8 * π ^ 4 * (1 + totalSum) := rfl
  have hC₂_pos : 0 < C₂ := by rw [hC₂_eq]; positivity
  have hpi_gt : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hone_le : 1 ≤ C₂ := by
    rw [hC₂_eq]; linarith [(by positivity : 0 ≤ 8 * π ^ 4 * (1 + totalSum))]
  have hterm_le_total : ∀ a b : Fin ℓ, term a b ≤ totalSum := fun a b ↦
    (Finset.single_le_sum (fun b' _ ↦ hterm_nn a b') (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hterm_nn a' b')
        (Finset.mem_univ a))
  have hsingle : ∀ (u : Fin d → ℤ) (x : UnitAddTorus (Fin d)) (t : ℝ),
      0 < t → (∑ i : Fin d, (u i : ℝ) ^ 2) ^ 2 ≤ totalSum →
      |posLaplaceBeltrami I (fun w ↦ (UnitAddTorus.mFourier u w).re) x| ≤ C₂ ∧
      |(heatOp I (torusKernel d) t (fun w ↦ (UnitAddTorus.mFourier u w).re) x -
          (UnitAddTorus.mFourier u x).re +
          t * posLaplaceBeltrami I (fun w ↦ (UnitAddTorus.mFourier u w).re) x) / t ^ 2| ≤ C₂ :=
    fun u x t ht hS_sq ↦ by
      let S : ℝ := ∑ i : Fin d, (u i : ℝ) ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hS_le : S ≤ 1 + totalSum := by linarith [sq_nonneg (S - 1 / 2)]
      have h48 : 4 * π ^ 2 ≤ 8 * π ^ 4 := by nlinarith [sq_nonneg (π ^ 2 - 1), hpi_gt]
      have hbd1 : 4 * π ^ 2 * S ≤ C₂ := by
        rw [hC₂_eq]
        calc 4 * π ^ 2 * S ≤ 8 * π ^ 4 * (1 + totalSum) :=
              mul_le_mul h48 hS_le hS_nn (by positivity)
          _ ≤ 1 + 8 * π ^ 4 * (1 + totalSum) := by linarith
      have hbd2 : 8 * π ^ 4 * S ^ 2 ≤ C₂ := by
        rw [hC₂_eq]
        calc 8 * π ^ 4 * S ^ 2 ≤ 8 * π ^ 4 * (1 + totalSum) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ 1 + 8 * π ^ 4 * (1 + totalSum) := by linarith
      obtain ⟨hb1, hb2⟩ := single_mFourier_re_bounds u x ht
      have hlam_sq : (4 * π ^ 2 * S) ^ 2 / 2 = 8 * π ^ 4 * S ^ 2 := by ring
      exact ⟨hb1.trans (by simpa [S] using hbd1),
        hb2.trans (by rw [← hlam_sq] at hbd2; exact hbd2)⟩
  rw [isHeatTaylorBounded_iff]
  refine ⟨hC₂_pos, fun a b x t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have hk_markov : ∀ z : UnitAddTorus (Fin d),
      ∫ y, torusKernel d t z y ∂riemannianVolume I (UnitAddTorus (Fin d)) = 1 :=
    (((isHeatKernel_iff I (torusKernel d)).mp (torusKernel_isHeatKernel d)).1 t ht_pos).2.2.2
  have hheat_one : heatOp I (torusKernel d) t (fun _ ↦ (1 : ℝ)) x = 1 := by
    rw [heatOp_def]; simp_rw [mul_one]; exact hk_markov x
  have hfa : |extendOne f a x| ≤ C₂ := by
    cases a with
    | none => simpa [extendOne_none] using hone_le
    | some i => rw [extendOne_some]; exact (mFourier_re_abs_le_one (k i) x).trans hone_le
  refine ⟨hfa, ?_⟩
  rcases a with _ | a <;> rcases b with _ | b
  · have hprod : extendOne f none * extendOne f none = fun _ ↦ (1 : ℝ) := by
      funext z; simp [extendOne_none]
    rw [hprod, posLaplaceBeltrami_const, hheat_one]
    simp only [abs_zero, sub_self, mul_zero, add_zero, zero_div, and_self]
    exact hC₂_pos.le
  · have hprod : extendOne f none * extendOne f (some b) =
        fun z ↦ (UnitAddTorus.mFourier (k b) z).re := by
      funext z; simp [extendOne_none, extendOne_some, f]
    rw [hprod]
    exact hsingle (k b) x t ht_pos <|
      (by dsimp only [term]; linarith [sq_nonneg (∑ i : Fin d, (k b i + k b i : ℝ) ^ 2),
          sq_nonneg (∑ i : Fin d, (k b i - k b i : ℝ) ^ 2)] :
        (∑ i : Fin d, (k b i : ℝ) ^ 2) ^ 2 ≤ term b b).trans (hterm_le_total b b)
  · have hprod : extendOne f (some a) * extendOne f none =
        fun z ↦ (UnitAddTorus.mFourier (k a) z).re := by
      funext z; simp [extendOne_none, extendOne_some, f]
    rw [hprod]
    exact hsingle (k a) x t ht_pos <|
      (by dsimp only [term]; linarith [sq_nonneg (∑ i : Fin d, (k a i + k a i : ℝ) ^ 2),
          sq_nonneg (∑ i : Fin d, (k a i - k a i : ℝ) ^ 2)] :
        (∑ i : Fin d, (k a i : ℝ) ^ 2) ^ 2 ≤ term a a).trans (hterm_le_total a a)
  · let g₁ : UnitAddTorus (Fin d) → ℝ := fun z ↦ (UnitAddTorus.mFourier (k a + k b) z).re
    let g₂ : UnitAddTorus (Fin d) → ℝ := fun z ↦ (UnitAddTorus.mFourier (k a - k b) z).re
    have hg₁_sm : ContMDiff I 𝓘(ℝ) ∞ g₁ := contMDiff_mFourier_re d (k a + k b)
    have hg₂_sm : ContMDiff I 𝓘(ℝ) ∞ g₂ := contMDiff_mFourier_re d (k a - k b)
    let h₁ : UnitAddTorus (Fin d) → ℝ := fun z ↦ (1 / 2 : ℝ) * g₁ z
    let h₂ : UnitAddTorus (Fin d) → ℝ := fun z ↦ (1 / 2 : ℝ) * g₂ z
    have h₁_sm : ContMDiff I 𝓘(ℝ) 2 h₁ := (contMDiff_const.mul (hg₁_sm.of_le (by simp)))
    have h₂_sm : ContMDiff I 𝓘(ℝ) 2 h₂ := (contMDiff_const.mul (hg₂_sm.of_le (by simp)))
    have hprod : extendOne f (some a) * extendOne f (some b) = fun z ↦ h₁ z + h₂ z := by
      funext z
      simpa [extendOne_some, f, h₁, h₂, g₁, g₂] using mFourier_re_mul_mFourier_re (k a) (k b) z
    have hlap_eq :
        posLaplaceBeltrami I (fun z ↦ h₁ z + h₂ z) x =
          (1 / 2 : ℝ) * posLaplaceBeltrami I g₁ x + (1 / 2 : ℝ) * posLaplaceBeltrami I g₂ x := by
      rw [posLaplaceBeltrami_add h₁_sm h₂_sm,
        posLaplaceBeltrami_const_mul (1 / 2) (hg₁_sm.of_le (by simp)),
        posLaplaceBeltrami_const_mul (1 / 2) (hg₂_sm.of_le (by simp))]
    have hheat_eq :
        heatOp I (torusKernel d) t (fun z ↦ h₁ z + h₂ z) x =
          (1 / 2 : ℝ) * heatOp I (torusKernel d) t g₁ x +
            (1 / 2 : ℝ) * heatOp I (torusKernel d) t g₂ x := by
      rw [heatOp_add ht_pos h₁_sm.continuous h₂_sm.continuous, heatOp_const_mul, heatOp_const_mul]
    rw [hprod, hlap_eq, hheat_eq]
    have hS1 : (∑ i : Fin d, ((k a + k b) i : ℝ) ^ 2) ^ 2 ≤ totalSum := by
      have h1 : (∑ i : Fin d, ((k a + k b) i : ℝ) ^ 2) ^ 2 ≤ term a b := by
        dsimp only [term]
        have : 0 ≤ (∑ i : Fin d, (k a i - k b i : ℝ) ^ 2) ^ 2 +
            (∑ i : Fin d, (k a i : ℝ) ^ 2) ^ 2 := by positivity
        simp only [Pi.add_apply, Int.cast_add]; linarith
      exact h1.trans (hterm_le_total a b)
    have hS2 : (∑ i : Fin d, ((k a - k b) i : ℝ) ^ 2) ^ 2 ≤ totalSum := by
      have h1 : (∑ i : Fin d, ((k a - k b) i : ℝ) ^ 2) ^ 2 ≤ term a b := by
        dsimp only [term]
        have : 0 ≤ (∑ i : Fin d, (k a i + k b i : ℝ) ^ 2) ^ 2 +
            (∑ i : Fin d, (k a i : ℝ) ^ 2) ^ 2 := by positivity
        simp only [Pi.sub_apply, Int.cast_sub]; linarith
      exact h1.trans (hterm_le_total a b)
    obtain ⟨hL₁, hR₁⟩ := hsingle (k a + k b) x t ht_pos hS1
    obtain ⟨hL₂, hR₂⟩ := hsingle (k a - k b) x t ht_pos hS2
    refine ⟨?_, ?_⟩
    · calc |(1 / 2 : ℝ) * posLaplaceBeltrami I g₁ x + (1 / 2 : ℝ) * posLaplaceBeltrami I g₂ x|
          ≤ |(1 / 2 : ℝ) * posLaplaceBeltrami I g₁ x| +
              |(1 / 2 : ℝ) * posLaplaceBeltrami I g₂ x| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |posLaplaceBeltrami I g₁ x| +
              (1 / 2 : ℝ) * |posLaplaceBeltrami I g₂ x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * C₂ + (1 / 2 : ℝ) * C₂ := by gcongr
        _ = C₂ := by ring
    · have hlin :
          (((1 / 2 : ℝ) * heatOp I (torusKernel d) t g₁ x +
              (1 / 2 : ℝ) * heatOp I (torusKernel d) t g₂ x) - (h₁ x + h₂ x) +
              t * ((1 / 2 : ℝ) * posLaplaceBeltrami I g₁ x +
                (1 / 2 : ℝ) * posLaplaceBeltrami I g₂ x)) / t ^ 2 =
            (1 / 2 : ℝ) * ((heatOp I (torusKernel d) t g₁ x - g₁ x +
                t * posLaplaceBeltrami I g₁ x) / t ^ 2) +
              (1 / 2 : ℝ) * ((heatOp I (torusKernel d) t g₂ x - g₂ x +
                t * posLaplaceBeltrami I g₂ x) / t ^ 2) := by
        dsimp only [h₁, h₂]; ring
      rw [hlin]
      calc |(1 / 2 : ℝ) * ((heatOp I (torusKernel d) t g₁ x - g₁ x +
              t * posLaplaceBeltrami I g₁ x) / t ^ 2) +
            (1 / 2 : ℝ) * ((heatOp I (torusKernel d) t g₂ x - g₂ x +
              t * posLaplaceBeltrami I g₂ x) / t ^ 2)|
          ≤ |(1 / 2 : ℝ) * ((heatOp I (torusKernel d) t g₁ x - g₁ x +
                t * posLaplaceBeltrami I g₁ x) / t ^ 2)| +
              |(1 / 2 : ℝ) * ((heatOp I (torusKernel d) t g₂ x - g₂ x +
                t * posLaplaceBeltrami I g₂ x) / t ^ 2)| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |(heatOp I (torusKernel d) t g₁ x - g₁ x +
                t * posLaplaceBeltrami I g₁ x) / t ^ 2| +
              (1 / 2 : ℝ) * |(heatOp I (torusKernel d) t g₂ x - g₂ x +
                t * posLaplaceBeltrami I g₂ x) / t ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * C₂ + (1 / 2 : ℝ) * C₂ := by gcongr
        _ = C₂ := by ring

end GeneralFourierTaylor

/-! ### 2. Witness 1 (`m = 0` on `UnitAddTorus (Fin 1)`, `n = 4`) -/

section CircleZeroFormWitness

private lemma mFourier_single_re_ofEuclidean {d : ℕ} (a : Fin d) (r : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (UnitAddTorus.mFourier (Pi.single a r) (UnitAddTorus.ofEuclidean d x)).re =
      Real.cos (2 * π * (r : ℝ) * x.ofLp a) := by
  simp only [UnitAddTorus.ofEuclidean_def, TauCeti.UnitAddTorus.mFourier_coe_apply]
  have hsum : ∑ i : Fin d, ((Pi.single (M := fun _ ↦ ℤ) a r i : ℤ) : ℂ) *
      (x.ofLp i : ℂ) = (r : ℂ) * (x.ofLp a : ℂ) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia; simp [Pi.single_eq_of_ne hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum, show (2 * ↑π * Complex.I * ((r : ℂ) * (x.ofLp a : ℂ))) =
      ((2 * π * (r : ℝ) * x.ofLp a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma mgradient_mFourier_single_re_ofEuclidean {d : ℕ} (a : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Manifold.mgradient (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (fun z ↦ (UnitAddTorus.mFourier (Pi.single a (1 : ℤ)) z).re)
        (UnitAddTorus.ofEuclidean d x) =
      Pi.single a (-2 * π * Real.sin (2 * π * x.ofLp a)) := by
  let I := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) a).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hlift :
      (fun z ↦ (UnitAddTorus.mFourier (Pi.single a (1 : ℤ)) z).re) ∘
          UnitAddTorus.ofEuclidean d =
        fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (2 * π * L y) := funext fun y ↦ by
    simpa [L] using mFourier_single_re_ofEuclidean a 1 y
  have hmd : MDifferentiableAt I 𝓘(ℝ)
      (fun z ↦ (UnitAddTorus.mFourier (Pi.single a (1 : ℤ)) z).re)
      (UnitAddTorus.ofEuclidean d x) :=
    (contMDiff_mFourier_re d (Pi.single a 1)).mdifferentiableAt (by simp)
  rw [UnitAddTorus.mgradient_ofEuclidean hmd, hlift]
  have hderiv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.cos (2 * π * L w))
      ((-Real.sin (2 * π * L x) * (2 * π)) • L) x := by
    have hcos := (Real.hasDerivAt_cos (2 * π * L x)).comp_hasFDerivAt x
      (L.hasFDerivAt.const_mul (2 * π))
    rwa [smul_smul] at hcos
  have hL_vec :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((-Real.sin (2 * π * L x) * (2 * π)) • (EuclideanSpace.single a (1 : ℝ))) =
        (-Real.sin (2 * π * L x) * (2 * π)) • L := by
    ext w
    rw [map_smul, smul_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    simp [L]
  have hgrad : ∇ (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.cos (2 * π * L w)) x =
      (-Real.sin (2 * π * L x) * (2 * π)) • (EuclideanSpace.single a (1 : ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      ((toDual_gradient (f := fun w ↦ Real.cos (2 * π * L w)) (x := x)).trans
        (hderiv.fderiv.trans hL_vec.symm))
  rw [hgrad]
  change (fun i : Fin d ↦
      ((-Real.sin (2 * π * L x) * (2 * π)) • (EuclideanSpace.single a (1 : ℝ))).ofLp i) =
    Pi.single (M := fun _ ↦ ℝ) a (-2 * π * Real.sin (2 * π * x.ofLp a))
  funext i
  change (-Real.sin (2 * π * L x) * (2 * π)) * ((EuclideanSpace.single a (1 : ℝ)).ofLp i) =
    Pi.single (M := fun _ ↦ ℝ) a (-2 * π * Real.sin (2 * π * x.ofLp a)) i
  have hLx : L x = x.ofLp a := rfl
  rw [hLx]
  by_cases hi : i = a
  · subst hi; simp; ring
  · simp [hi]

private lemma four_pi_sq_sin_sq_eq {d : ℕ} (a : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    4 * π ^ 2 * Real.sin (2 * π * x.ofLp a) ^ 2 =
      2 * π ^ 2 - 2 * π ^ 2 *
        (UnitAddTorus.mFourier (Pi.single a (2 : ℤ)) (UnitAddTorus.ofEuclidean d x)).re := by
  have hfour :
      (UnitAddTorus.mFourier (Pi.single a (2 : ℤ)) (UnitAddTorus.ofEuclidean d x)).re =
        Real.cos (4 * π * x.ofLp a) := by
    have h := mFourier_single_re_ofEuclidean a 2 x
    rwa [Int.cast_ofNat, show 2 * π * (2 : ℝ) * x.ofLp a = 4 * π * x.ofLp a by ring] at h
  rw [hfour, show 4 * π * x.ofLp a = 2 * (2 * π * x.ofLp a) by ring, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (2 * π * x.ofLp a)
  nlinarith

private lemma integral_mFourier_single_re_zero {d : ℕ} (a : Fin d) :
    ∫ z : UnitAddTorus (Fin d),
      (UnitAddTorus.mFourier (Pi.single a (2 : ℤ)) z).re = 0 := by
  have hre : ∫ z : UnitAddTorus (Fin d),
      (UnitAddTorus.mFourier (Pi.single a (2 : ℤ)) z).re =
      (∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier (Pi.single a (2 : ℤ)) z).re :=
    (Complex.reCLM.integral_comp_comm
      ((UnitAddTorus.mFourier (Pi.single a (2 : ℤ))).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)) : _)
  have hne : (Pi.single a (2 : ℤ) : Fin d → ℤ) ≠ 0 := fun h ↦ by
    have := congrFun h a
    simp at this
  rw [hre, TauCeti.UnitAddTorus.integral_mFourier, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    Complex.zero_re]

/-- Smooth first-harmonic cosine mode `z ↦ (UnitAddTorus.mFourier (Pi.single 0 1) z).re`
(`cos(2π x₀)`) on the unit flat circle `UnitAddTorus (Fin 1)`. -/
def circleCosMode :
    C^∞⟮ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ), UnitAddTorus (Fin 1); 𝓘(ℝ), ℝ⟯ :=
  ⟨fun z ↦ (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) z).re,
    contMDiff_mFourier_re 1 (Pi.single 0 1)⟩

/-- `circleCosMode` satisfies `IsHeatTaylorBounded` for `torusKernel 1` with explicit constant
`mFourierTaylorConst (fun _ : Fin 1 ↦ Pi.single (0 : Fin 1) (1 : ℤ))`. -/
theorem circleCosMode_isHeatTaylorBounded :
    IsHeatTaylorBounded (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      (torusKernel 1) (fun _ : Fin 1 ↦ (circleCosMode : UnitAddTorus (Fin 1) → ℝ))
      (mFourierTaylorConst (fun _ : Fin 1 ↦ Pi.single (0 : Fin 1) (1 : ℤ))) :=
  isHeatTaylorBounded_mFourier_re 1 1 (fun _ : Fin 1 ↦ Pi.single (0 : Fin 1) (1 : ℤ))

/-- The continuous Dirichlet energy of `circleCosMode` on `UnitAddTorus (Fin 1)` equals
`2 * π ^ 2`. -/
theorem contUpDirichletEnergy_circleCosMode :
    contUpDirichletEnergy (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
        (SmoothForm.ofFunction (I := ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) circleCosMode) =
      2 * π ^ 2 := by
  let I := ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)
  rw [contUpDirichletEnergy_ofFunction]
  have hnorm : ∀ z : UnitAddTorus (Fin 1),
      ‖TauCeti.Manifold.mgradient I circleCosMode z‖ ^ 2 =
        2 * π ^ 2 - 2 * π ^ 2 * (UnitAddTorus.mFourier (Pi.single 0 (2 : ℤ)) z).re := fun z ↦ by
    obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 1 z
    have hgrad : TauCeti.Manifold.mgradient I circleCosMode (UnitAddTorus.ofEuclidean 1 x) =
        Pi.single 0 (-2 * π * Real.sin (2 * π * x.ofLp 0)) :=
      mgradient_mFourier_single_re_ofEuclidean 0 x
    rw [UnitAddTorus.norm_sq_flatTorus, hgrad, Fin.sum_univ_one, Pi.single_eq_same,
      ← four_pi_sq_sin_sq_eq 0 x]
    ring
  have hint_congr :
      ∫ x : UnitAddTorus (Fin 1), ‖TauCeti.Manifold.mgradient I circleCosMode x‖ ^ 2
        ∂riemannianVolume I (UnitAddTorus (Fin 1)) =
      ∫ x : UnitAddTorus (Fin 1),
          (2 * π ^ 2 - 2 * π ^ 2 * (UnitAddTorus.mFourier (Pi.single 0 (2 : ℤ)) x).re)
        ∂riemannianVolume I (UnitAddTorus (Fin 1)) :=
    integral_congr_ae (Filter.Eventually.of_forall hnorm)
  rw [hint_congr, UnitAddTorus.riemannianVolume_flatMetric_eq_volume]
  have hconst : Integrable (fun _ : UnitAddTorus (Fin 1) ↦ 2 * π ^ 2) volume := integrable_const _
  have hm_int : Integrable (fun z : UnitAddTorus (Fin 1) ↦
      2 * π ^ 2 * (UnitAddTorus.mFourier (Pi.single 0 (2 : ℤ)) z).re) volume :=
    (continuous_const.mul (Complex.continuous_re.comp
      (UnitAddTorus.mFourier (Pi.single 0 (2 : ℤ))).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hvol1 : (volume : Measure (UnitAddTorus (Fin 1))) Set.univ = 1 := by
    rw [UnitAddTorus.volume_eq_pi_haarAddCircle]; simp
  rw [integral_sub hconst hm_int, integral_const, Measure.real_def, hvol1, ENNReal.toReal_one,
    one_smul, integral_const_mul, integral_mFourier_single_re_zero (d := 1) 0, mul_zero, sub_zero]

/-- **Joint intended-domain non-vacuity witness (`m = 0`)**: on the unit flat circle
`UnitAddTorus (Fin 1)` with `torusKernel 1`, the smooth eigenmode `circleCosMode` has strictly
positive continuous Dirichlet energy `2 * π ^ 2`, and `n = 4` i.i.d. uniform samples satisfy
`empiricalHodge_dirichlet_error_bound_zeroForm` jointly with probability `≥ 3 / 4`. -/
theorem circleEmpiricalHodge_witness :
    let I := ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)
    let M := UnitAddTorus (Fin 1)
    let ν := riemannianVolume I M
    let P : Measure (Fin 4 → M) := Measure.pi fun _ ↦ ν
    let X : Fin 4 → (Fin 4 → M) → M := fun i s ↦ s i
    let c₁ : ℝ := 1 / 8
    let C₁ : ℝ := torusGaussianConst 1
    let C₂ : ℝ := mFourierTaylorConst (fun _ : Fin 1 ↦ Pi.single (0 : Fin 1) (1 : ℤ))
    let t : ℝ := 1 / 2
    let A : ℝ := 1
    (0 < contUpDirichletEnergy I (SmoothForm.ofFunction (I := I) circleCosMode)) ∧
    (1 - (4 : ℝ) ^ (-A) ≤
      P.real
        {s : Fin 4 → M |
          |discreteInner (empiricalWeights (torusKernel 1) t 4 0 (fun i ↦ X i s))
              (ofZeroForm (fun i ↦ circleCosMode (X i s)))
              (upHodgeLaplacian
                (empiricalWeights (torusKernel 1) t 4 0 (fun i ↦ X i s))
                (empiricalWeights (torusKernel 1) t 4 1 (fun i ↦ X i s))
                (isSymmetricWeight_empiricalWeights (torusKernel 1) t 4 0 (fun i ↦ X i s))
                (isSymmetricWeight_empiricalWeights (torusKernel 1) t 4 1 (fun i ↦ X i s))
                (ofZeroForm (fun i ↦ circleCosMode (X i s)))) -
            contUpDirichletEnergy I (SmoothForm.ofFunction (I := I) circleCosMode)| ≤
          (2 * mainConst 0 A c₁ C₁ C₂) *
            (t + (Real.log 4) ^ (1 / 2 : ℝ) / (4 : ℝ) ^ (1 / 2 : ℝ) +
              Real.log 4 / ((4 : ℝ) * t ^ ((Module.finrank ℝ (Fin 1 → ℝ) : ℝ) / 4)) +
              (Real.log 4) ^ (3 / 2 : ℝ) /
                ((4 : ℝ) ^ (3 / 2 : ℝ) * t ^ ((Module.finrank ℝ (Fin 1 → ℝ) : ℝ) / 2)))}) := by
  intro I M ν P X c₁ C₁ C₂ t A
  have _ : ConnectedSpace UnitAddCircle := PathConnectedSpace.connectedSpace
  have _ : ConnectedSpace M := inferInstance
  have hvol : riemannianTotalVolume I M = 1 := UnitAddTorus.riemannianTotalVolume_flatMetric
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [← ofReal_riemannianTotalVolume, hvol, ENNReal.ofReal_one]⟩
  have hX_meas : ∀ i : Fin 4, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hX_law : ∀ i : Fin 4, P.map (X i) = ν := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ ν) i).map_eq
  refine ⟨?_, ?_⟩
  · rw [contUpDirichletEnergy_circleCosMode]; positivity
  · exact empiricalHodge_dirichlet_error_bound_zeroForm (I := I) (M := M) (P := P) (n := 4)
      (k := torusKernel 1) circleCosMode hvol (torusKernel_isHeatKernel 1)
      (torusKernel_isGaussianHeatKernelBounded 1) circleCosMode_isHeatTaylorBounded
      ⟨by norm_num, by norm_num⟩ zero_lt_one le_rfl hX_meas hX_indep hX_law

end CircleZeroFormWitness

/-! ### 3. Witness 2 (`m = 1` empirical `1`-form on `UnitAddTorus (Fin 2)`, `n = 6`) -/

section TorusTwoOneFormWitness

/-- Pair of orthogonal first-harmonic coordinate cosine modes
`(cos(2π x₀), cos(2π x₁))` generating the smooth empirical `1`-form `cos(2π x₀) d(cos(2π x₁))`
on the flat `2`-torus `UnitAddTorus (Fin 2)`. -/
def torusTwoCosModes : Fin 2 → UnitAddTorus (Fin 2) → ℝ :=
  ![fun z ↦ (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) z).re,
    fun z ↦ (UnitAddTorus.mFourier (Pi.single 1 (1 : ℤ)) z).re]

/-- Unfolding lemma for `torusTwoCosModes`. -/
theorem torusTwoCosModes_def :
    torusTwoCosModes =
      ![fun z ↦ (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) z).re,
        fun z ↦ (UnitAddTorus.mFourier (Pi.single 1 (1 : ℤ)) z).re] :=
  (rfl)

/-- Every component of `torusTwoCosModes` is smooth (`C^∞`) on `UnitAddTorus (Fin 2)`. -/
theorem contMDiff_torusTwoCosModes :
    ∀ a : Fin 2,
      ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ (torusTwoCosModes a) := by
  intro a
  fin_cases a
  · exact contMDiff_mFourier_re 2 (Pi.single 0 1)
  · exact contMDiff_mFourier_re 2 (Pi.single 1 1)

/-- `torusTwoCosModes` satisfies `IsHeatTaylorBounded` for `torusKernel 2` with explicit constant
`mFourierTaylorConst ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)]`. -/
theorem torusTwoCosModes_isHeatTaylorBounded :
    IsHeatTaylorBounded (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (torusKernel 2) torusTwoCosModes
      (mFourierTaylorConst ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)]) := by
  have heq : torusTwoCosModes =
      fun a z ↦ (UnitAddTorus.mFourier
        (![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)] a) z).re := by
    ext a z
    fin_cases a <;> rfl
  rw [heq]
  exact isHeatTaylorBounded_mFourier_re 2 2
    ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)]

private lemma torusTwo_integrand (z : UnitAddTorus (Fin 2)) :
    (Matrix.of fun a b : Fin 2 ↦
        inner ℝ
          (TauCeti.Manifold.mgradient (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (torusTwoCosModes a) z)
          (TauCeti.Manifold.mgradient (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (torusTwoCosModes b) z)).det =
      (2 * π ^ 2 - 2 * π ^ 2 * (UnitAddTorus.mFourier (Pi.single 0 (2 : ℤ)) z).re) *
        (2 * π ^ 2 - 2 * π ^ 2 * (UnitAddTorus.mFourier (Pi.single 1 (2 : ℤ)) z).re) := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 z
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  have hg0 :
      TauCeti.Manifold.mgradient I₂ (torusTwoCosModes 0) (UnitAddTorus.ofEuclidean 2 x) =
        Pi.single 0 (-2 * π * Real.sin (2 * π * x.ofLp 0)) :=
    mgradient_mFourier_single_re_ofEuclidean 0 x
  have hg1 :
      TauCeti.Manifold.mgradient I₂ (torusTwoCosModes 1) (UnitAddTorus.ofEuclidean 2 x) =
        Pi.single 1 (-2 * π * Real.sin (2 * π * x.ofLp 1)) :=
    mgradient_mFourier_single_re_ofEuclidean 1 x
  have h01 : inner ℝ
      (TauCeti.Manifold.mgradient I₂ (torusTwoCosModes 0) (UnitAddTorus.ofEuclidean 2 x))
      (TauCeti.Manifold.mgradient I₂ (torusTwoCosModes 1) (UnitAddTorus.ofEuclidean 2 x)) = 0 := by
    rw [UnitAddTorus.inner_flatTorus, hg0, hg1, Fin.sum_univ_two]; simp
  have h00 : inner ℝ
      (TauCeti.Manifold.mgradient I₂ (torusTwoCosModes 0) (UnitAddTorus.ofEuclidean 2 x))
      (TauCeti.Manifold.mgradient I₂ (torusTwoCosModes 0) (UnitAddTorus.ofEuclidean 2 x)) =
      4 * π ^ 2 * Real.sin (2 * π * x.ofLp 0) ^ 2 := by
    rw [UnitAddTorus.inner_flatTorus, hg0, Fin.sum_univ_two]; simp; ring
  have h11 : inner ℝ
      (TauCeti.Manifold.mgradient I₂ (torusTwoCosModes 1) (UnitAddTorus.ofEuclidean 2 x))
      (TauCeti.Manifold.mgradient I₂ (torusTwoCosModes 1) (UnitAddTorus.ofEuclidean 2 x)) =
      4 * π ^ 2 * Real.sin (2 * π * x.ofLp 1) ^ 2 := by
    rw [UnitAddTorus.inner_flatTorus, hg1, Fin.sum_univ_two]; simp; ring
  rw [Matrix.det_fin_two, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
    h00, h11, h01, real_inner_comm, h01, four_pi_sq_sin_sq_eq 0 x, four_pi_sq_sin_sq_eq 1 x]
  ring

private lemma mFourier_single_re_eq_fourier {d : ℕ} (a : Fin d) (r : ℤ)
    (z : UnitAddTorus (Fin d)) :
    (UnitAddTorus.mFourier (Pi.single a r) z).re = (fourier r (z a) : ℂ).re := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean d z
  simp only [UnitAddTorus.ofEuclidean_def, TauCeti.UnitAddTorus.mFourier_coe_apply,
    fourier_coe_apply]
  have hsum : ∑ i : Fin d, ((Pi.single (M := fun _ ↦ ℤ) a r i : ℤ) : ℂ) * (x.ofLp i : ℂ) =
      (r : ℂ) * (x.ofLp a : ℂ) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia; simp [Pi.single_eq_of_ne hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum]
  congr 2
  push_cast
  ring

/-- The continuous up Dirichlet energy of the empirical `1`-form `cos(2π x₀) d(cos(2π x₁))`
(`contEmpiricalForm torusTwoCosModes`) on the flat `2`-torus `UnitAddTorus (Fin 2)` equals
`4 * π ^ 4`. -/
theorem contUpDirichletEnergy_torusTwoCosModes :
    contUpDirichletEnergy (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (contEmpiricalForm (I := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          torusTwoCosModes contMDiff_torusTwoCosModes) =
      4 * π ^ 4 := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [contUpDirichletEnergy_contEmpiricalForm]
  have hint_congr :
      ∫ x : UnitAddTorus (Fin 2),
          (Matrix.of fun a b : Fin 2 ↦
            inner ℝ (TauCeti.Manifold.mgradient I₂ (torusTwoCosModes a) x)
              (TauCeti.Manifold.mgradient I₂ (torusTwoCosModes b) x)).det
        ∂riemannianVolume I₂ (UnitAddTorus (Fin 2)) =
      ∫ x : UnitAddTorus (Fin 2),
          ∏ a : Fin 2, (2 * π ^ 2 - 2 * π ^ 2 * (fourier (2 : ℤ) (x a) : ℂ).re)
        ∂riemannianVolume I₂ (UnitAddTorus (Fin 2)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [torusTwo_integrand, Fin.prod_univ_two,
      mFourier_single_re_eq_fourier 0 2 z, mFourier_single_re_eq_fourier 1 2 z]
  rw [hint_congr, UnitAddTorus.riemannianVolume_flatMetric_eq_volume,
    MeasureTheory.integral_fintype_prod_volume_eq_pow
      (fun w : UnitAddCircle ↦ 2 * π ^ 2 - 2 * π ^ 2 * (fourier (2 : ℤ) w : ℂ).re)]
  have hconst : Integrable (fun _ : UnitAddCircle ↦ 2 * π ^ 2) volume := integrable_const _
  have hf_int : Integrable (fun w : UnitAddCircle ↦ 2 * π ^ 2 * (fourier (2 : ℤ) w : ℂ).re)
      volume :=
    (continuous_const.mul (Complex.continuous_re.comp
      (fourier (2 : ℤ)).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hzero : ∫ w : UnitAddCircle, (fourier (2 : ℤ) w : ℂ).re = 0 := by
    have hre : ∫ w : UnitAddCircle, (fourier (2 : ℤ) w : ℂ).re =
        (∫ w : UnitAddCircle, fourier (2 : ℤ) w).re :=
      (Complex.reCLM.integral_comp_comm
        ((fourier (2 : ℤ)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) : _)
    have h1 : ∫ w : UnitAddCircle, fourier (2 : ℤ) w = 0 := by
      have hm := TauCeti.UnitAddTorus.integral_mFourier (d := Fin 1) (Pi.single 0 (2 : ℤ))
      have hne : (Pi.single 0 (2 : ℤ) : Fin 1 → ℤ) ≠ 0 := fun h ↦ by
        have := congrFun h 0
        simp at this
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hm
      have hsingle : (fun z : UnitAddTorus (Fin 1) ↦
          UnitAddTorus.mFourier (Pi.single 0 (2 : ℤ)) z) =
          fun z ↦ ∏ i : Fin 1, fourier (2 : ℤ) (z i) := by
        ext z
        simp [UnitAddTorus.mFourier, Pi.single_eq_same]
      have hpow : (∫ z : Fin 1 → UnitAddCircle, ∏ i : Fin 1, fourier (2 : ℤ) (z i)) =
          (∫ w : UnitAddCircle, fourier (2 : ℤ) w) ^ 1 := by
        simpa using MeasureTheory.integral_fintype_prod_volume_eq_pow
          (ι := Fin 1) (fun w : UnitAddCircle ↦ (fourier (2 : ℤ) w : ℂ))
      rw [hsingle, hpow, pow_one] at hm
      exact hm
    rw [hre, h1, Complex.zero_re]
  rw [integral_sub hconst hf_int, integral_const, probReal_univ, one_smul, integral_const_mul,
    hzero, mul_zero, sub_zero, Fintype.card_fin]
  ring

/-- **Joint intended-domain non-vacuity witness (`m = 1` empirical `1`-form)**: on the unit flat
`2`-torus `UnitAddTorus (Fin 2)` with `torusKernel 2`, the smooth empirical `1`-form
`cos(2π x₀) d(cos(2π x₁))` has strictly positive continuous up Dirichlet energy `4 * π ^ 4`, and
`n = 6` i.i.d. uniform samples satisfy `empiricalHodge_dirichlet_error_bound (m := 1)` jointly
with probability `≥ 5 / 6`. -/
theorem torusTwoEmpiricalHodge_witness :
    let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := UnitAddTorus (Fin 2)
    let ν := riemannianVolume I₂ M
    let P : Measure (Fin 6 → M) := Measure.pi fun _ ↦ ν
    let X : Fin 6 → (Fin 6 → M) → M := fun i s ↦ s i
    let c₁ : ℝ := 1 / 8
    let C₁ : ℝ := torusGaussianConst 2
    let C₂ : ℝ := mFourierTaylorConst
      ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)]
    let t : ℝ := 1 / 2
    let A : ℝ := 1
    (0 < contUpDirichletEnergy I₂ (contEmpiricalForm (I := I₂) torusTwoCosModes
      contMDiff_torusTwoCosModes)) ∧
    (1 - (6 : ℝ) ^ (-A) ≤
      P.real
        {s : Fin 6 → M |
          |discreteInner (empiricalWeights (torusKernel 2) t 6 1 (fun i ↦ X i s))
              (empiricalForm (fun a i ↦ torusTwoCosModes a (X i s)))
              (upHodgeLaplacian
                (empiricalWeights (torusKernel 2) t 6 1 (fun i ↦ X i s))
                (empiricalWeights (torusKernel 2) t 6 2 (fun i ↦ X i s))
                (isSymmetricWeight_empiricalWeights (torusKernel 2) t 6 1 (fun i ↦ X i s))
                (isSymmetricWeight_empiricalWeights (torusKernel 2) t 6 2 (fun i ↦ X i s))
                (empiricalForm (fun a i ↦ torusTwoCosModes a (X i s)))) -
            contUpDirichletEnergy I₂ (contEmpiricalForm (I := I₂) torusTwoCosModes
              contMDiff_torusTwoCosModes)| ≤
          mainConst 1 A c₁ C₁ C₂ *
            (t + ∑ j : Fin 3,
              ((Real.log 6) ^ (((j.1 + 1 : ℕ) : ℝ) / 2) /
                  (t ^ ((Module.finrank ℝ (Fin 2 → ℝ) * j.1 : ℝ) / 4) *
                    (6 : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / 2)) +
                (Real.log 6) ^ (((j.1 + 2 : ℕ) : ℝ) / 2) /
                  (t ^ ((Module.finrank ℝ (Fin 2 → ℝ) * j.1 : ℝ) / 2) *
                    (6 : ℝ) ^ (((j.1 + 2 : ℕ) : ℝ) / 2))))}) := by
  intro I₂ M ν P X c₁ C₁ C₂ t A
  have _ : ConnectedSpace UnitAddCircle := PathConnectedSpace.connectedSpace
  have _ : ConnectedSpace M := inferInstance
  have hvol : riemannianTotalVolume I₂ M = 1 := UnitAddTorus.riemannianTotalVolume_flatMetric
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [← ofReal_riemannianTotalVolume, hvol, ENNReal.ofReal_one]⟩
  have hX_meas : ∀ i : Fin 6, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hX_law : ∀ i : Fin 6, P.map (X i) = ν := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 6 ↦ ν) i).map_eq
  refine ⟨?_, ?_⟩
  · rw [contUpDirichletEnergy_torusTwoCosModes]; positivity
  · exact empiricalHodge_dirichlet_error_bound (I := I₂) (M := M) (P := P) (m := 1) (n := 6)
      (k := torusKernel 2) (f := torusTwoCosModes) hvol (torusKernel_isHeatKernel 2)
      (torusKernel_isGaussianHeatKernelBounded 2) torusTwoCosModes_isHeatTaylorBounded
      contMDiff_torusTwoCosModes ⟨by norm_num, by norm_num⟩ zero_lt_one le_rfl
      hX_meas hX_indep hX_law

end TorusTwoOneFormWitness

end Papers.arxiv_2504_03427
