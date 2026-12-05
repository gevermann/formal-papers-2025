module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11206.DistributionRKHS
public import Papers.arxiv_2501_11206.KernelDuality

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# One-Dimensional Power-Series and Szegő Distributional Feature Realizations

Formalization of `\label{exa:d2}` and `\label{cor:d3}` (including the negative-binomial power
kernel case `K_n(x, y) = (1 - x y)^{-n}`) from Section 4 of `arXiv:2501.11206`,
proved under standard Lean axioms:

1. One-dimensional symmetric open intervals `openInterval1D r` in `EuclideanSpace ℝ (Fin 1)` and
   Schwartz Dirac-derivative functionals `smoothDiracDeriv` on `SmoothMap (openInterval1D r) ℂ`
   (`δ_0^{(n)}` sending `φ` to `(-1)^n φ^{(n)}(0)`).
2. Proof of `\label{cor:d3}`: for `a_n > 0` with `∑ a_n x^n y^n` converging on `(-r, r)^2`,
   `D_n = ((-1)^n / (n! \sqrt{a_n})) • δ_0^{(n)}` forms an orthonormal basis of
   `DistKernelHilbert K hK hKsmooth`, `(K D_n)(y) = \sqrt{a_n} y^n`, every element of
   `DistKernelHilbert` expands as `∑ c_n D_n` with `c ∈ ℓ²`, and `φ(x) = ∑_{n=0}^∞ \sqrt{a_n} x^n
   D_n` realizes `K`.
3. Proof of `\label{exa:d2}`: specialization to `K(x, y) = (1 - x y)^{-1}` and
   `K_n(x, y) = (1 - x y)^{-n}` (`1 ≤ n`) on `(-1, 1)`, together with the explicit non-intersection
   theorem showing that no nonzero finite combination of Dirac derivatives agrees with integration
   against a locally integrable function (or function in the Szegő RKHS) on `(-1, 1)`.

## Main declarations

* `Papers.arxiv_2501_11206.openInterval1D`, `Papers.arxiv_2501_11206.smoothDiracDeriv`,
  `Papers.arxiv_2501_11206.PowerSeriesKernelData`, `Papers.arxiv_2501_11206.powerSeriesKernel`,
  `Papers.arxiv_2501_11206.powerSeriesDistBasisElem`,
  `Papers.arxiv_2501_11206.powerSeriesDistBasis`,
  `Papers.arxiv_2501_11206.powerSeriesDistFeatureMap`,
  `Papers.arxiv_2501_11206.isFeatureMap_powerSeriesDistFeatureMap`.
* `Papers.arxiv_2501_11206.szego1DKernel`, `Papers.arxiv_2501_11206.szego1DDistBasisElem`,
  `Papers.arxiv_2501_11206.szego1DDistBasis`,
  `Papers.arxiv_2501_11206.distActionRight_szego1DDistBasisElem`,
  `Papers.arxiv_2501_11206.eq_zero_of_span_szego1DDistBasisElem_eq_integral`,
  `Papers.arxiv_2501_11206.negBinom1DKernel`, `Papers.arxiv_2501_11206.negBinom1DDistBasis`.

## Source correspondence

* `\label{sec:4}`:
  * `\label{cor:d3}`: `PowerSeriesKernelData`, `powerSeriesKernel`,
    `powerSeriesDistBasisElem`, `powerSeriesDistBasis`, `powerSeriesDistFeatureMap`,
    `isFeatureMap_powerSeriesDistFeatureMap`.
  * `\label{exa:d2}`: `szego1DKernel`, `szego1DDistBasisElem`, `szego1DDistBasis`,
    `distActionRight_szego1DDistBasisElem`, `eq_zero_of_span_szego1DDistBasisElem_eq_integral`,
    `negBinom1DKernel`, `negBinom1DDistBasis`, `isFeatureMap_negBinom1DDistFeatureMap`.

## Formalization Notes

* In `\label{exa:d2}`, `\mathscr{H}_K^{\mathrm{dist}} \cap \mathscr{H}_K = \emptyset` expresses
  informally that nonzero finite combinations of Dirac derivatives at `0` are purely singular
  point-supported distributions and cannot coincide with integration against any function on
  `(-1, 1)` (the zero distribution lies in both vector spaces, and `(-1)^n` arises from
  integration by parts in `δ_0^{(n)}(φ) = (-1)^n φ^{(n)}(0)`). Formalized in
  `eq_zero_of_span_szego1DDistBasisElem_eq_integral` and
  `eq_zero_of_span_szego1DDistBasisElem_eq_rkhs_integral`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder ContDiff Distributions ENNReal InnerProductSpace
  NNReal Topology lp

namespace Papers.arxiv_2501_11206

/-! ### 1. Open intervals in `EuclideanSpace ℝ (Fin 1)` and Dirac derivatives -/

section OneDimIntervalAndDiracDeriv

/-- Open symmetric interval `(-r, r)` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def openInterval1D (r : ℝ) : Opens (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x : EuclideanSpace ℝ (Fin 1) | -r < x 0 ∧ x 0 < r}
  is_open' := isOpen_Ioo.preimage EuclideanSpace.finOneEquivReal.continuous

/-- Definitional unfolding of `openInterval1D`. -/
theorem openInterval1D_def (r : ℝ) :
    (openInterval1D r : Set (EuclideanSpace ℝ (Fin 1))) =
      {x : EuclideanSpace ℝ (Fin 1) | -r < x 0 ∧ x 0 < r} := rfl

/-- Membership characterization for `openInterval1D r`. -/
@[simp, grind =]
theorem mem_openInterval1D_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ openInterval1D r ↔ -r < x 0 ∧ x 0 < r := Iff.rfl

/-- Canonical bijection between `Set.Ioo (-r) r` and `openInterval1D r`. -/
@[expose]
def openInterval1DEquiv (r : ℝ) : Set.Ioo (-r) r ≃ openInterval1D r where
  toFun t := ⟨EuclideanSpace.single (0 : Fin 1) t.1, by simp [t.2.1, t.2.2]⟩
  invFun x := ⟨x.1 0, x.2⟩
  left_inv t := by ext; simp
  right_inv x := by ext i; fin_cases i; simp

@[simp, grind =]
theorem openInterval1DEquiv_apply_val (r : ℝ) (t : Set.Ioo (-r) r) :
    (openInterval1DEquiv r t : EuclideanSpace ℝ (Fin 1)) 0 = t.1 := by
  simp [openInterval1DEquiv]

@[simp, grind =]
theorem openInterval1DEquiv_symm_apply (r : ℝ) (x : openInterval1D r) :
    ((openInterval1DEquiv r).symm x : ℝ) = x.1 0 := rfl

private lemma zero_mem_openInterval1D {r : ℝ} (hr : 0 < r) :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ openInterval1D r := by
  simp [hr]

private lemma smoothMap_line_contDiffAt {r : ℝ} (hr : 0 < r)
    (φ : SmoothMap (openInterval1D r) ℂ) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ φ.extend (EuclideanSpace.single (0 : Fin 1) t)) 0 := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    EuclideanSpace.finOneEquivReal.symm.toContinuousLinearMap
  have hL : L (0 : ℝ) = 0 := map_zero L
  have hfd : ContDiffAt ℝ ∞ φ.extend (L 0) := by
    rw [hL]; exact φ.contDiffAt_extend (zero_mem_openInterval1D hr)
  exact hfd.comp_continuousLinearMap L

private lemma norm_iteratedDeriv_line_le_seminorm {r : ℝ} (hr : 0 < r)
    (φ : SmoothMap (openInterval1D r) ℂ) (n : ℕ) :
    ‖iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single (0 : Fin 1) t)) 0‖ ≤
      SmoothMap.seminorm ℂ {⟨0, zero_mem_openInterval1D hr⟩} n φ := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    EuclideanSpace.finOneEquivReal.symm.toContinuousLinearMap
  have heq : (fun t : ℝ ↦ φ.extend (EuclideanSpace.single (0 : Fin 1) t)) = φ.extend ∘ L := rfl
  have hL0 : L 0 = 0 := map_zero L
  have hfderiv_step : ∀ k : ℕ, ∀ t ∈ Set.Ioo (-r) r,
      iteratedFDeriv ℝ k (φ.extend ∘ L) t =
        (iteratedFDeriv ℝ k φ.extend (L t)).compContinuousLinearMap (fun _ : Fin k ↦ L) := by
    intro k
    induction k with
    | zero => intro t _; ext; simp
    | succ k ih =>
      intro t ht
      have hmem : L t ∈ (openInterval1D r : Set _) := by simp [L, ht.1, ht.2]
      refine ContinuousMultilinearMap.ext fun m ↦ ?_
      rw [iteratedFDeriv_succ_apply_left]
      have hev : (iteratedFDeriv ℝ k (φ.extend ∘ L)) =ᶠ[𝓝 t]
          fun s ↦ (iteratedFDeriv ℝ k φ.extend (L s)).compContinuousLinearMap
            (fun _ : Fin k ↦ L) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact ih s hs
      rw [hev.fderiv_eq]
      let compLM : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 1)) ℂ →ₗ[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℂ :=
        { toFun := fun M ↦ M.compContinuousLinearMap (fun _ ↦ L)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let compL : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 1)) ℂ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℂ :=
        compLM.mkContinuous (‖L‖ ^ k) fun M ↦ by
          refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
          change ‖M (fun i ↦ L (v i))‖ ≤ ‖L‖ ^ k * ‖M‖ * ∏ i, ‖v i‖
          refine (M.le_opNorm _).trans ?_
          rw [mul_comm (‖L‖ ^ k) ‖M‖, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg M)
          calc ∏ i : Fin k, ‖L (v i)‖ ≤ ∏ i : Fin k, ‖L‖ * ‖v i‖ := by
                gcongr with i
                exact L.le_opNorm (v i)
            _ = ‖L‖ ^ k * ∏ i : Fin k, ‖v i‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k φ.extend) (L t) := by
        have hcd := (φ.contDiffAt_extend hmem).of_le (mod_cast le_top : (k + 1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        exact hcd.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_self k))
      have hfderiv_comp : fderiv ℝ (⇑compL ∘ iteratedFDeriv ℝ k φ.extend ∘ ⇑L) t =
          compL.comp ((fderiv ℝ (iteratedFDeriv ℝ k φ.extend) (L t)).comp L) := by
        have h1 : HasFDerivAt (iteratedFDeriv ℝ k φ.extend ∘ ⇑L)
            ((fderiv ℝ (iteratedFDeriv ℝ k φ.extend) (L t)).comp L) t :=
          hdiff_k.hasFDerivAt.comp t L.hasFDerivAt
        exact (compL.hasFDerivAt.comp t h1).fderiv
      change ((fderiv ℝ (⇑compL ∘ iteratedFDeriv ℝ k φ.extend ∘ ⇑L) t) (m 0)) (Fin.tail m) = _
      rw [hfderiv_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      simp [compL, compLM, iteratedFDeriv_succ_apply_left]; rfl
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := by constructor <;> linarith
  rw [iteratedDeriv, heq, hfderiv_step n 0 h0]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL0]
  have hle : ‖iteratedFDeriv ℝ n φ.extend 0 (fun _ : Fin n ↦ L 1)‖ ≤
      ‖iteratedFDeriv ℝ n φ.extend 0‖ * ∏ _i : Fin n, ‖L 1‖ :=
    ContinuousMultilinearMap.le_opNorm _ _
  have hL1 : ‖L 1‖ = 1 := by
    change ‖EuclideanSpace.finOneEquivReal.symm (1 : ℝ)‖ = 1
    rw [EuclideanSpace.finOneEquivReal.symm.norm_map, norm_one]
  simp only [hL1, Finset.prod_const_one, mul_one] at hle
  let x₀ : openInterval1D r := ⟨0, zero_mem_openInterval1D hr⟩
  have hle' : ‖iteratedFDeriv ℝ n φ.extend 0‖ ≤ SmoothMap.seminorm ℂ {x₀} n φ := by
    rw [← φ.iteratedFDerivWithin_extend_eq_iteratedFDeriv n x₀.2]
    exact SmoothMap.le_seminorm ℂ {x₀} n φ (by simp)
  exact hle.trans hle'

/-- Distributional `n`-th derivative `\delta_0^{(n)}` on `SmoothMap (openInterval1D r) ℂ`,
acting on `φ` by `(-1)^n (d/dt)^n (t ↦ φ (single 0 t))|_{t=0}`. -/
@[expose]
def smoothDiracDeriv {r : ℝ} (hr : 0 < r) (n : ℕ) :
    CompactlySupportedDist (openInterval1D r) :=
  let L : SmoothMap (openInterval1D r) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦
        (-1 : ℂ) ^ n * iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) 0
      map_add' := fun φ ψ ↦ by
        have hfun : (fun t : ℝ ↦ (φ + ψ).extend (EuclideanSpace.single (0 : Fin 1) t)) =
            (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) +
              (fun t : ℝ ↦ ψ.extend (EuclideanSpace.single 0 t)) := by
          ext t; simp [SmoothMap.extend_add]
        rw [hfun, iteratedDeriv_add
          ((smoothMap_line_contDiffAt hr φ).of_le (mod_cast le_top))
          ((smoothMap_line_contDiffAt hr ψ).of_le (mod_cast le_top)), mul_add]
      map_smul' := fun c φ ↦ by
        have hfun : (fun t : ℝ ↦ (c • φ).extend (EuclideanSpace.single (0 : Fin 1) t)) =
            c • (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) := by
          ext t; simp [SmoothMap.extend_smul]
        rw [hfun, iteratedDeriv_const_smul
          ((smoothMap_line_contDiffAt hr φ).of_le (mod_cast le_top)) c]
        simp only [RingHom.id_apply, smul_eq_mul]; ring }
  { toLinearMap := L
    cont := by
      refine (SmoothMap.withSeminorms_seminormFamily
        (Ω := openInterval1D r) (F := ℂ) ℂ).continuous_normedSpace_rng ℂ L
        ⟨{({⟨0, zero_mem_openInterval1D hr⟩}, n)}, 1, Seminorm.le_def.mpr fun φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm, one_smul, Finset.sup_singleton,
        SmoothMap.seminormFamily_apply]
      change ‖(-1 : ℂ) ^ n *
          iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) 0‖ ≤ _
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_iteratedDeriv_line_le_seminorm hr φ n }

/-- Definitional unfolding of `smoothDiracDeriv`. -/
theorem smoothDiracDeriv_def {r : ℝ} (hr : 0 < r) (n : ℕ) (φ : SmoothMap (openInterval1D r) ℂ) :
    smoothDiracDeriv hr n φ =
      (-1 : ℂ) ^ n * iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) 0 := rfl

@[simp, grind =]
theorem smoothDiracDeriv_apply {r : ℝ} (hr : 0 < r) (n : ℕ) (φ : SmoothMap (openInterval1D r) ℂ) :
    smoothDiracDeriv hr n φ =
      (-1 : ℂ) ^ n * iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) 0 := rfl

private lemma iteratedDeriv_conj_comp {g : ℝ → ℂ} (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ conj (g t)) x = conj (iteratedDeriv k g x) := by
  have heq : (fun t : ℝ ↦ conj (g t)) = (Complex.conjCLE.toContinuousLinearEquiv : ℂ ≃L[ℝ] ℂ) ∘ g :=
    rfl
  rw [iteratedDeriv, iteratedDeriv, heq,
    ContinuousLinearEquiv.iteratedFDeriv_comp_left Complex.conjCLE.toContinuousLinearEquiv]
  rfl

/-- Every Dirac derivative `smoothDiracDeriv hr n` is invariant under `conjCompactDist`. -/
@[simp]
theorem conjCompactDist_smoothDiracDeriv {r : ℝ} (hr : 0 < r) (n : ℕ) :
    conjCompactDist (smoothDiracDeriv hr n) = smoothDiracDeriv hr n := by
  ext φ
  rw [conjCompactDist_apply, smoothDiracDeriv_apply, smoothDiracDeriv_apply, map_mul, map_pow,
    map_neg, map_one]
  congr 1
  have hline : (fun t : ℝ ↦ (conjSmoothMap φ).extend (EuclideanSpace.single (0 : Fin 1) t)) =
      fun t : ℝ ↦ conj (φ.extend (EuclideanSpace.single (0 : Fin 1) t)) := by
    ext t; rw [extend_conjSmoothMap]; rfl
  rw [hline, iteratedDeriv_conj_comp, Complex.conj_conj]

/-- When `g : ℝ → ℂ` agrees with `φ` along `t ↦ single 0 t` on `(-r, r)`, `smoothDiracDeriv hr n φ`
equals `(-1)^n * iteratedDeriv n g 0`. -/
theorem smoothDiracDeriv_apply_of_eqOn {r : ℝ} (hr : 0 < r) (n : ℕ)
    (φ : SmoothMap (openInterval1D r) ℂ) {g : ℝ → ℂ}
    (hg : ∀ t ∈ Set.Ioo (-r) r, φ.extend (EuclideanSpace.single (0 : Fin 1) t) = g t) :
    smoothDiracDeriv hr n φ = (-1 : ℂ) ^ n * iteratedDeriv n g 0 := by
  have hev : (fun t : ℝ ↦ φ.extend (EuclideanSpace.single (0 : Fin 1) t)) =ᶠ[𝓝 0] g := by
    filter_upwards [isOpen_Ioo.mem_nhds (by constructor <;> linarith : (0 : ℝ) ∈ Set.Ioo (-r) r)]
      with t ht
    exact hg t ht
  rw [smoothDiracDeriv_apply, hev.iteratedDeriv_eq n]

end OneDimIntervalAndDiracDeriv

/-! ### 2. General power-series kernels on `(-r, r)` -/

section PowerSeriesKernel

/-- Input data for Corollary 4.3: positive Taylor coefficients `a : ℕ → ℝ`
whose power series `∑ a_n t^n` converges on `[0, r^2)` (`r > 0`). -/
structure PowerSeriesKernelData where
  /-- Half-width `r > 0` of the symmetric interval `(-r, r)`. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Positive power-series coefficients `a_n > 0`. -/
  coeff : ℕ → ℝ
  coeff_pos : ∀ n : ℕ, 0 < coeff n
  /-- Convergence of `∑ a_n z^n` whenever `‖z‖ < radius ^ 2`. -/
  summable_of_norm_lt :
    ∀ {z : ℂ}, ‖z‖ < radius ^ 2 → Summable fun n : ℕ ↦ (coeff n : ℂ) * z ^ n

/-- Power-series kernel `K(x, y) = ∑' n : ℕ, a_n x^n y^n` on `openInterval1D data.radius`. -/
@[expose]
def powerSeriesKernel (data : PowerSeriesKernelData) (x y : openInterval1D data.radius) : ℂ :=
  ∑' n : ℕ, (data.coeff n : ℂ) * (x.1 0 : ℂ) ^ n * (y.1 0 : ℂ) ^ n

/-- Definitional unfolding of `powerSeriesKernel`. -/
theorem powerSeriesKernel_def (data : PowerSeriesKernelData) (x y : openInterval1D data.radius) :
    powerSeriesKernel data x y =
      ∑' n : ℕ, (data.coeff n : ℂ) * (x.1 0 : ℂ) ^ n * (y.1 0 : ℂ) ^ n := rfl

private lemma norm_mul_lt_radius_sq (data : PowerSeriesKernelData)
    {t s : ℝ} (ht : t ∈ Set.Ioo (-data.radius) data.radius)
    (hs : s ∈ Set.Ioo (-data.radius) data.radius) :
    ‖(t : ℂ) * (s : ℂ)‖ < data.radius ^ 2 := by
  have ht_abs : |t| < data.radius := abs_lt.mpr ht
  have hs_abs : |s| < data.radius := abs_lt.mpr hs
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq]
  nlinarith [abs_nonneg t, abs_nonneg s]

private lemma summable_powerSeriesKernel_terms (data : PowerSeriesKernelData)
    (x y : openInterval1D data.radius) :
    Summable fun n : ℕ ↦ (data.coeff n : ℂ) * (x.1 0 : ℂ) ^ n * (y.1 0 : ℂ) ^ n := by
  have h := data.summable_of_norm_lt (norm_mul_lt_radius_sq data x.2 y.2)
  exact h.congr fun n ↦ by rw [mul_pow]; ring

/-- Power-series expansion of `powerSeriesKernel data`. -/
theorem hasSum_powerSeriesKernel (data : PowerSeriesKernelData) (x y : openInterval1D data.radius) :
    HasSum (fun n : ℕ ↦ (data.coeff n : ℂ) * (x.1 0 : ℂ) ^ n * (y.1 0 : ℂ) ^ n)
      (powerSeriesKernel data x y) :=
  (summable_powerSeriesKernel_terms data x y).hasSum

/-- Scaled monomial feature family `\sqrt{a_n} x^n` for `powerSeriesKernel data`. -/
@[expose]
def powerSeriesFeature (data : PowerSeriesKernelData) (n : ℕ)
    (x : openInterval1D data.radius) : ℂ :=
  (Real.sqrt (data.coeff n) : ℂ) * (x.1 0 : ℂ) ^ n

/-- Definitional unfolding of `powerSeriesFeature`. -/
theorem powerSeriesFeature_def (data : PowerSeriesKernelData) (n : ℕ)
    (x : openInterval1D data.radius) :
    powerSeriesFeature data n x = (Real.sqrt (data.coeff n) : ℂ) * (x.1 0 : ℂ) ^ n := rfl

@[simp, grind =]
theorem powerSeriesFeature_apply (data : PowerSeriesKernelData) (n : ℕ)
    (x : openInterval1D data.radius) :
    powerSeriesFeature data n x = (Real.sqrt (data.coeff n) : ℂ) * (x.1 0 : ℂ) ^ n := rfl

theorem hasSum_powerSeriesFeature (data : PowerSeriesKernelData)
    (x y : openInterval1D data.radius) :
    HasSum (fun n : ℕ ↦ powerSeriesFeature data n x * conj (powerSeriesFeature data n y))
      (powerSeriesKernel data x y) :=
  (hasSum_powerSeriesKernel data x y).congr_fun fun n ↦ by
    simp only [powerSeriesFeature, map_mul, map_pow, Complex.conj_ofReal]
    have hsq : (Real.sqrt (data.coeff n) : ℂ) * (Real.sqrt (data.coeff n) : ℂ) =
        (data.coeff n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (data.coeff_pos n).le]
    calc (Real.sqrt (data.coeff n) : ℂ) * (x.1 0 : ℂ) ^ n *
          ((Real.sqrt (data.coeff n) : ℂ) * (y.1 0 : ℂ) ^ n)
        = ((Real.sqrt (data.coeff n) : ℂ) * (Real.sqrt (data.coeff n) : ℂ)) *
            (x.1 0 : ℂ) ^ n * (y.1 0 : ℂ) ^ n := by ring
      _ = (data.coeff n : ℂ) * (x.1 0 : ℂ) ^ n * (y.1 0 : ℂ) ^ n := by rw [hsq]

/-- Every `powerSeriesKernel data` is positive definite on `openInterval1D data.radius`. -/
theorem isPosDefKernel_powerSeriesKernel (data : PowerSeriesKernelData) :
    IsPosDefKernel (powerSeriesKernel data) :=
  isPosDefKernel_of_hasSum_mul_conj (hasSum_powerSeriesFeature data)

/-- Every `powerSeriesKernel data` is real-valued (`im = 0`). -/
theorem im_powerSeriesKernel (data : PowerSeriesKernelData) (x y : openInterval1D data.radius) :
    (powerSeriesKernel data x y).im = 0 := by
  have hreal : powerSeriesKernel data x y =
      ((∑' n : ℕ, data.coeff n * (x.1 0) ^ n * (y.1 0) ^ n : ℝ) : ℂ) := by
    rw [powerSeriesKernel_def, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hreal, Complex.ofReal_im]

private def realPowMultilinear (c : ℕ → ℂ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun n ↦ (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).smulRight (c n)

private lemma realPowMultilinear_apply (c : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    realPowMultilinear c n (fun _ ↦ t) = c n * (t : ℂ) ^ n := by
  simp [realPowMultilinear, Algebra.smul_def, mul_comm]

private lemma norm_realPowMultilinear_le (c : ℕ → ℂ) (n : ℕ) :
    ‖realPowMultilinear c n‖ ≤ ‖c n‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ by
    change ‖(List.ofFn m).prod • c n‖ ≤ ‖c n‖ * ∏ i, ‖m i‖
    rw [norm_smul, List.prod_ofFn, Real.norm_eq_abs, Finset.abs_prod]
    simp_rw [← Real.norm_eq_abs]; rw [mul_comm]

private lemma summable_powerSeries_norm_of_lt (data : PowerSeriesKernelData)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < data.radius ^ 2) :
    Summable fun n : ℕ ↦ data.coeff n * s ^ n := by
  have hlt : ‖((s : ℝ) : ℂ)‖ < data.radius ^ 2 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hsum := data.summable_of_norm_lt hlt
  have hre : Summable fun n : ℕ ↦ ((data.coeff n : ℂ) * (s : ℂ) ^ n).re :=
    Complex.reCLM.summable hsum
  exact hre.congr fun n ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma summable_weighted_powerSeries_of_memℓp (data : PowerSeriesKernelData)
    {u : ℕ → ℂ} (hu : Memℓp u 2) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < data.radius) :
    Summable fun n : ℕ ↦ ‖u n * (Real.sqrt (data.coeff n) : ℂ)‖ * s ^ n := by
  have hu2 : Summable fun n : ℕ ↦ ‖u n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hu
  have hs2 : s ^ 2 < data.radius ^ 2 := by nlinarith
  have hw2 : Summable fun n : ℕ ↦ (Real.sqrt (data.coeff n) * s ^ n) ^ 2 :=
    (summable_powerSeries_norm_of_lt data (sq_nonneg s) hs2).congr fun n ↦ by
      rw [mul_pow, Real.sq_sqrt (data.coeff_pos n).le, ← pow_mul, mul_comm 2 n, pow_mul]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_assoc]
      nlinarith [sq_nonneg (‖u n‖ - Real.sqrt (data.coeff n) * s ^ n)])
    ((hu2.add hw2).mul_left (1 / 2))

private lemma hasFPowerSeriesOnBall_powerSeries_memℓp (data : PowerSeriesKernelData)
    {u : ℕ → ℂ} (hu : Memℓp u 2) :
    HasFPowerSeriesOnBall
      (fun t : ℝ ↦ ∑' n : ℕ, (u n * (Real.sqrt (data.coeff n) : ℂ)) * (t : ℂ) ^ n)
      (realPowMultilinear (fun n ↦ u n * (Real.sqrt (data.coeff n) : ℂ)))
      0 (ENNReal.ofReal data.radius) := by
  let c : ℕ → ℂ := fun n ↦ u n * (Real.sqrt (data.coeff n) : ℂ)
  let p := realPowMultilinear c
  have hrad : ENNReal.ofReal data.radius ≤ p.radius :=
    ENNReal.le_of_forall_nnreal_lt fun s hs ↦ by
      have hs_lt : (s : ℝ) < data.radius := by
        have h' : ((s : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal data.radius := hs
        rw [← ENNReal.ofReal_coe_nnreal] at h'
        exact (ENNReal.ofReal_lt_ofReal_iff data.radius_pos).mp h'
      have hsum := summable_weighted_powerSeries_of_memℓp data hu s.coe_nonneg hs_lt
      exact p.le_radius_of_bound (∑' n, ‖c n‖ * (s : ℝ) ^ n) fun n ↦
        (mul_le_mul_of_nonneg_right (norm_realPowMultilinear_le c n) (by positivity)).trans
          (hsum.le_tsum n fun _ _ ↦ by positivity)
  refine {
    r_le := hrad
    r_pos := ENNReal.ofReal_pos.mpr data.radius_pos
    hasSum := fun {t} ht ↦ ?_ }
  rw [zero_add]
  have hp := p.hasSum (Metric.eball_subset_eball hrad ht)
  have hp' : HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ n) (FormalMultilinearSeries.sum p t) :=
    hp.congr_fun fun n ↦ (realPowMultilinear_apply c n t).symm
  change HasSum (fun n : ℕ ↦ p n fun _ ↦ t) (∑' n : ℕ, c n * (t : ℂ) ^ n)
  rw [hp'.tsum_eq]; exact hp

private lemma iteratedDeriv_zero_powerSeries_memℓp (data : PowerSeriesKernelData)
    {u : ℕ → ℂ} (hu : Memℓp u 2) (k : ℕ) :
    iteratedDeriv k
        (fun t : ℝ ↦ ∑' n : ℕ, (u n * (Real.sqrt (data.coeff n) : ℂ)) * (t : ℂ) ^ n) 0 =
      (k.factorial : ℂ) * (u k * (Real.sqrt (data.coeff k) : ℂ)) := by
  have hfact := (hasFPowerSeriesOnBall_powerSeries_memℓp data hu).factorial_smul (1 : ℝ) k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [← hfact, realPowMultilinear_apply, Complex.ofReal_one, one_pow, mul_one, nsmul_eq_mul]

/-- Smoothness (`IsSmoothKernel`) of `powerSeriesKernel data` on `openInterval1D data.radius`. -/
theorem isSmoothKernel_powerSeriesKernel (data : PowerSeriesKernelData) :
    IsSmoothKernel (powerSeriesKernel data) := by
  let U : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (openInterval1D data.radius : Set _) ×ˢ (openInterval1D data.radius : Set _)
  let L₁ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.finOneEquivReal.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)
  let L₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.finOneEquivReal.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)
  let g : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (data.coeff n : ℂ) * z ^ n
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (data.coeff n : ℂ)
  have hp_norm : ∀ n : ℕ, ‖p n‖ = data.coeff n := fun n ↦ by
    rw [ContinuousMultilinearMap.norm_mkPiRing, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (data.coeff_pos n)]
  have hp_rad : ENNReal.ofReal (data.radius ^ 2) ≤ p.radius :=
    ENNReal.le_of_forall_nnreal_lt fun s hs ↦ by
      have hs_lt : (s : ℝ) < data.radius ^ 2 := by
        have h' : ((s : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal (data.radius ^ 2) := hs
        rw [← ENNReal.ofReal_coe_nnreal] at h'
        exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos data.radius_pos)).mp h'
      have hsum := summable_powerSeries_norm_of_lt data s.coe_nonneg hs_lt
      exact p.le_radius_of_bound (∑' n, data.coeff n * (s : ℝ) ^ n) fun n ↦ by
        rw [hp_norm]
        exact hsum.le_tsum n fun _ _ ↦ mul_nonneg (data.coeff_pos _).le (by positivity)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (data.radius ^ 2)) := by
    have hfps : HasFPowerSeriesOnBall g p 0 (ENNReal.ofReal (data.radius ^ 2)) :=
      { r_le := hp_rad
        r_pos := ENNReal.ofReal_pos.mpr (sq_pos_of_pos data.radius_pos)
        hasSum := fun {z} hz ↦ by
          rw [zero_add]
          have hpz := p.hasSum (Metric.eball_subset_eball hp_rad hz)
          have hpz' : HasSum (fun n : ℕ ↦ (data.coeff n : ℂ) * z ^ n)
              (FormalMultilinearSeries.sum p z) :=
            hpz.congr_fun fun n ↦ by
              simp [p, ContinuousMultilinearMap.mkPiRing_apply, mul_comm]
          change HasSum (fun n : ℕ ↦ p n fun _ ↦ z) (∑' n : ℕ, (data.coeff n : ℂ) * z ^ n)
          rw [hpz'.tsum_eq]; exact hpz }
    have heball : Metric.ball (0 : ℂ) (data.radius ^ 2) =
        Metric.eball (0 : ℂ) (ENNReal.ofReal (data.radius ^ 2)) := by
      ext z
      rw [Metric.mem_ball, Metric.mem_eball, edist_dist,
        ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos data.radius_pos)]
    rw [heball]; exact hfps.analyticOnNhd
  have hg_smooth : ContDiffOn ℝ ∞ g (Metric.ball (0 : ℂ) (data.radius ^ 2)) :=
    (hg_an.contDiffOn (Metric.isOpen_ball.uniqueDiffOn)).restrict_scalars ℝ
  have hL_smooth : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (((L₁ q : ℝ) * (L₂ q : ℝ) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (L₁.contDiff.mul L₂.contDiff)
  have hmaps : MapsTo (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (((L₁ q : ℝ) * (L₂ q : ℝ) : ℝ) : ℂ)) U (Metric.ball (0 : ℂ) (data.radius ^ 2)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_ball, dist_zero_right]
    change ‖((x 0 * y 0 : ℝ) : ℂ)‖ < data.radius ^ 2
    rw [Complex.ofReal_mul]
    exact norm_mul_lt_radius_sq data hx hy
  refine isSmoothKernel_of_contDiffOn (hg_smooth.comp hL_smooth.contDiffOn hmaps) fun x y ↦ ?_
  rw [powerSeriesKernel_def]
  change (∑' n : ℕ, (data.coeff n : ℂ) * (x.1 0 : ℂ) ^ n * (y.1 0 : ℂ) ^ n) =
    ∑' n : ℕ, (data.coeff n : ℂ) * ((((x.1 0) * (y.1 0) : ℝ) : ℂ)) ^ n
  exact tsum_congr fun n ↦ by push_cast; ring

/-- Injectivity of `l2SynthesisMap (powerSeriesFeature data)` via analytic uniqueness at `0`. -/
theorem injective_l2SynthesisMap_powerSeriesFeature (data : PowerSeriesKernelData) :
    Function.Injective (l2SynthesisMap (powerSeriesFeature data)) := by
  intro u₁ u₂ hu
  let d := u₁ - u₂
  let g : ℝ → ℂ := fun t ↦ ∑' n : ℕ, (d n * (Real.sqrt (data.coeff n) : ℂ)) * (t : ℂ) ^ n
  have hg_zero : g =ᶠ[𝓝 0] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (by constructor <;> linarith [data.radius_pos] :
        (0 : ℝ) ∈ Set.Ioo (-data.radius) data.radius)] with t ht
    let x : openInterval1D data.radius :=
      ⟨EuclideanSpace.single (0 : Fin 1) t, by simp [ht.1, ht.2]⟩
    have hx_abs : |t| < data.radius := abs_lt.mpr ht
    have hs : ∀ u : lp (fun _ : ℕ ↦ ℂ) 2,
        Summable fun n : ℕ ↦ u n * powerSeriesFeature data n x :=
      fun u ↦ Summable.of_norm ((summable_weighted_powerSeries_of_memℓp data u.2 (abs_nonneg t)
        hx_abs).congr fun n ↦ by
          change ‖(u : ℕ → ℂ) n * (Real.sqrt (data.coeff n) : ℂ)‖ * |t| ^ n =
            ‖(u : ℕ → ℂ) n * ((Real.sqrt (data.coeff n) : ℂ) * (x.1 0 : ℂ) ^ n)‖
          have hx0 : x.1 0 = t := by simp [x]
          rw [hx0, ← mul_assoc, norm_mul]; simp [Real.norm_eq_abs])
    have hx0 : x.1 0 = t := by simp [x]
    change ∑' n : ℕ, (d n * (Real.sqrt (data.coeff n) : ℂ)) * (t : ℂ) ^ n = 0
    have hterm : (fun n : ℕ ↦ (d n * (Real.sqrt (data.coeff n) : ℂ)) * (t : ℂ) ^ n) =
        fun n : ℕ ↦ u₁ n * powerSeriesFeature data n x - u₂ n * powerSeriesFeature data n x :=
      funext fun n ↦ by
        simp only [d, lp.coeFn_sub, Pi.sub_apply, powerSeriesFeature, hx0]; ring
    rw [hterm, (hs u₁).tsum_sub (hs u₂), ← l2SynthesisMap_apply, ← l2SynthesisMap_apply,
      congrFun hu x, sub_self]
  refine sub_eq_zero.mp (lp.ext (funext fun k ↦ ?_))
  have hderiv := Filter.EventuallyEq.iteratedDeriv_eq k hg_zero
  rw [iteratedDeriv_const_zero] at hderiv
  have hval := (iteratedDeriv_zero_powerSeries_memℓp data d.2 k).symm.trans hderiv
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsqrt_ne : (Real.sqrt (data.coeff k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (data.coeff_pos k)).ne'
  rcases mul_eq_zero.mp hval with hf | hprod
  · exact absurd hf hfact_ne
  · rcases mul_eq_zero.mp hprod with hdk | hs
    · exact hdk
    · exact absurd hs hsqrt_ne

/-- Scaled monomial orthonormal basis `{\sqrt{a_n} x^n}_{n ∈ ℕ}` of
`KernelRKHS (powerSeriesKernel data) _`. -/
def powerSeriesRKHSBasis (data : PowerSeriesKernelData) :
    HilbertBasis ℕ ℂ
      (KernelRKHS (powerSeriesKernel data) (isPosDefKernel_powerSeriesKernel data)) :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum (hasSum_powerSeriesFeature data)
    (isPosDefKernel_powerSeriesKernel data)).2.mpr
      (injective_l2SynthesisMap_powerSeriesFeature data)).choose

@[simp, grind =]
theorem powerSeriesRKHSBasis_apply (data : PowerSeriesKernelData) (n : ℕ)
    (x : openInterval1D data.radius) :
    powerSeriesRKHSBasis data n x = (Real.sqrt (data.coeff n) : ℂ) * (x.1 0 : ℂ) ^ n :=
  ((exists_hilbertBasis_nat_kernelRKHS_iff_of_hasSum (hasSum_powerSeriesFeature data)
    (isPosDefKernel_powerSeriesKernel data)).2.mpr
      (injective_l2SynthesisMap_powerSeriesFeature data)).choose_spec n x

/-- Normalized distributional basis vector `D_n = ((-1)^n / (n! \sqrt{a_n})) • δ_0^{(n)}` in
`CompactlySupportedDist (openInterval1D data.radius)`. The sign `(-1)^n` matches
integration by parts `δ_0^{(n)}(φ) = (-1)^n φ^{(n)}(0)` so that `D_n (K(·, y)) = \sqrt{a_n} y^n`.
-/
@[expose]
def powerSeriesDistBasisElem (data : PowerSeriesKernelData) (n : ℕ) :
    CompactlySupportedDist (openInterval1D data.radius) :=
  ((-1 : ℂ) ^ n * ((n.factorial : ℂ) * (Real.sqrt (data.coeff n) : ℂ))⁻¹) •
    smoothDiracDeriv data.radius_pos n

/-- Definitional unfolding of `powerSeriesDistBasisElem`. -/
theorem powerSeriesDistBasisElem_def (data : PowerSeriesKernelData) (n : ℕ) :
    powerSeriesDistBasisElem data n =
      ((-1 : ℂ) ^ n * ((n.factorial : ℂ) * (Real.sqrt (data.coeff n) : ℂ))⁻¹) •
        smoothDiracDeriv data.radius_pos n := rfl

@[simp]
theorem conjCompactDist_powerSeriesDistBasisElem (data : PowerSeriesKernelData) (n : ℕ) :
    conjCompactDist (powerSeriesDistBasisElem data n) = powerSeriesDistBasisElem data n := by
  rw [powerSeriesDistBasisElem_def, conjCompactDist_smul, conjCompactDist_smoothDiracDeriv]
  congr 1
  simp only [map_mul, map_inv₀, map_pow, map_neg, map_one, map_natCast, Complex.conj_ofReal]

@[simp, grind =]
theorem powerSeriesDistBasisElem_apply (data : PowerSeriesKernelData) (n : ℕ)
    (φ : SmoothMap (openInterval1D data.radius) ℂ) :
    powerSeriesDistBasisElem data n φ =
      ((n.factorial : ℂ) * (Real.sqrt (data.coeff n) : ℂ))⁻¹ *
        iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) 0 := by
  rw [powerSeriesDistBasisElem_def, smul_apply, smul_eq_mul, smoothDiracDeriv_apply]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ n * ((n.factorial : ℂ) * (Real.sqrt (data.coeff n) : ℂ))⁻¹ *
        ((-1 : ℂ) ^ n * iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) 0)
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((n.factorial : ℂ) * (Real.sqrt (data.coeff n) : ℂ))⁻¹ *
          iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) 0 := by ring
    _ = ((n.factorial : ℂ) * (Real.sqrt (data.coeff n) : ℂ))⁻¹ *
          iteratedDeriv n (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) 0 := by
        rw [hsign, one_mul]

/-- Action of `powerSeriesDistBasisElem data n` on the smooth kernel slice `K(y, ·)` equals
`\sqrt{a_n} y^n`. -/
@[grind =]
theorem distToRKHS_powerSeriesDistBasisElem_eval (data : PowerSeriesKernelData) (n : ℕ)
    (y : openInterval1D data.radius) :
    distToRKHS (isPosDefKernel_powerSeriesKernel data) (isSmoothKernel_powerSeriesKernel data)
        (powerSeriesDistBasisElem data n) y =
      (Real.sqrt (data.coeff n) : ℂ) * (y.1 0 : ℂ) ^ n := by
  rw [distToRKHS_apply_eval, powerSeriesDistBasisElem_apply]
  let φ := smoothKernelSlice (isSmoothKernel_powerSeriesKernel data) y
  let g : ℝ → ℂ := fun t ↦ ∑' k : ℕ, (data.coeff k : ℂ) * (y.1 0 : ℂ) ^ k * (t : ℂ) ^ k
  have hev : (fun t : ℝ ↦ φ.extend (EuclideanSpace.single 0 t)) =ᶠ[𝓝 0] g := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (by constructor <;> linarith [data.radius_pos] :
        (0 : ℝ) ∈ Set.Ioo (-data.radius) data.radius)] with t ht
    let x : openInterval1D data.radius :=
      ⟨EuclideanSpace.single (0 : Fin 1) t, by simp [ht.1, ht.2]⟩
    change φ.extend x.1 = g t
    rw [φ.extend_coe, smoothKernelSlice_apply, powerSeriesKernel_def]
    exact tsum_congr fun k ↦ by
      have hx0 : x.1 0 = t := by simp [x]
      rw [hx0]
  rw [hev.iteratedDeriv_eq n]
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ powerSeriesFeature data k y, by
    refine memℓp_gen ?_
    have hdiag := (hasSum_powerSeriesFeature data y y).summable
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Complex.reCLM.summable hdiag).congr fun k ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.reCLM_apply, Complex.ofReal_re]⟩
  have hge : g = fun t : ℝ ↦ ∑' k : ℕ, (u k * (Real.sqrt (data.coeff k) : ℂ)) * (t : ℂ) ^ k :=
    funext fun t ↦ tsum_congr fun k ↦ by
      have hsq : (Real.sqrt (data.coeff k) : ℂ) * (Real.sqrt (data.coeff k) : ℂ) =
          (data.coeff k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (data.coeff_pos k).le]
      change (data.coeff k : ℂ) * (y.1 0 : ℂ) ^ k * (t : ℂ) ^ k =
        (Real.sqrt (data.coeff k) : ℂ) * (y.1 0 : ℂ) ^ k *
          (Real.sqrt (data.coeff k) : ℂ) * (t : ℂ) ^ k
      rw [mul_right_comm _ _ (Real.sqrt (data.coeff k) : ℂ), hsq]
  rw [hge, iteratedDeriv_zero_powerSeries_memℓp data u.2 n]
  have hsq : (Real.sqrt (data.coeff n) : ℂ) * (Real.sqrt (data.coeff n) : ℂ) =
      (data.coeff n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (data.coeff_pos n).le]
  have hfact_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsqrt_ne : (Real.sqrt (data.coeff n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (data.coeff_pos n)).ne'
  change ((n.factorial : ℂ) * (Real.sqrt (data.coeff n) : ℂ))⁻¹ *
      ((n.factorial : ℂ) * (((Real.sqrt (data.coeff n) : ℂ) * (y.1 0 : ℂ) ^ n) *
        (Real.sqrt (data.coeff n) : ℂ))) =
    (Real.sqrt (data.coeff n) : ℂ) * (y.1 0 : ℂ) ^ n
  rw [mul_inv, mul_comm ((n.factorial : ℂ)⁻¹)]
  calc (Real.sqrt (data.coeff n) : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
        ((n.factorial : ℂ) * ((Real.sqrt (data.coeff n) : ℂ) * (y.1 0 : ℂ) ^ n *
          (Real.sqrt (data.coeff n) : ℂ)))
      = ((n.factorial : ℂ)⁻¹ * (n.factorial : ℂ)) *
          ((Real.sqrt (data.coeff n) : ℂ)⁻¹ * (Real.sqrt (data.coeff n) : ℂ)) *
          ((Real.sqrt (data.coeff n) : ℂ) * (y.1 0 : ℂ) ^ n) := by ring
    _ = (Real.sqrt (data.coeff n) : ℂ) * (y.1 0 : ℂ) ^ n := by
        rw [inv_mul_cancel₀ hfact_ne, inv_mul_cancel₀ hsqrt_ne, one_mul, one_mul]

/-- Smooth right action `(K D_n)(y) = \sqrt{a_n} y^n` on `openInterval1D data.radius`. -/
@[grind =]
theorem distActionRight_powerSeriesDistBasisElem (data : PowerSeriesKernelData) (n : ℕ)
    (y : openInterval1D data.radius) :
    distActionRight (isPosDefKernel_powerSeriesKernel data)
        (isSmoothKernel_powerSeriesKernel data) (powerSeriesDistBasisElem data n) y =
      (Real.sqrt (data.coeff n) : ℂ) * (y.1 0 : ℂ) ^ n := by
  rw [distActionRight_def, kernelRKHSToSmoothMapCLM_apply,
    distToRKHS_powerSeriesDistBasisElem_eval]

/-- `distToRKHS` identifies `powerSeriesDistBasisElem data n` with `powerSeriesRKHSBasis data n`. -/
@[simp]
theorem distToRKHS_powerSeriesDistBasisElem (data : PowerSeriesKernelData) (n : ℕ) :
    distToRKHS (isPosDefKernel_powerSeriesKernel data) (isSmoothKernel_powerSeriesKernel data)
        (powerSeriesDistBasisElem data n) = powerSeriesRKHSBasis data n :=
  RKHS.ext fun y ↦ by
    rw [distToRKHS_powerSeriesDistBasisElem_eval, powerSeriesRKHSBasis_apply]

/-- Orthogonality relation `D_n K D_m = δ_{n, m}` in `distKernelPairing`. -/
@[simp, grind =]
theorem distKernelPairing_powerSeriesDistBasisElem (data : PowerSeriesKernelData) (n m : ℕ) :
    distKernelPairing (isPosDefKernel_powerSeriesKernel data)
        (isSmoothKernel_powerSeriesKernel data)
        (powerSeriesDistBasisElem data n) (powerSeriesDistBasisElem data m) =
      if n = m then 1 else 0 := by
  rw [distKernelPairing_eq_inner_distToRKHS, distToRKHS_powerSeriesDistBasisElem,
    distToRKHS_powerSeriesDistBasisElem]
  by_cases hnm : n = m
  · subst hnm; simp [(powerSeriesRKHSBasis data).orthonormal.1 n]
  · simp [(powerSeriesRKHSBasis data).orthonormal.2 hnm, hnm]

/-- Orthonormal basis `{D_n}_{n ∈ ℕ}` of `DistKernelHilbert (powerSeriesKernel data) _ _`,
where `D_n` is the image of `powerSeriesDistBasisElem data n` under `toDistKernelHilbert`. -/
def powerSeriesDistBasis (data : PowerSeriesKernelData) :
    HilbertBasis ℕ ℂ
      (DistKernelHilbert (powerSeriesKernel data) (isPosDefKernel_powerSeriesKernel data)
        (isSmoothKernel_powerSeriesKernel data)) :=
  HilbertBasis.ofRepr
    ((distKernelHilbertEquivKernelRKHS (powerSeriesKernel data)
      (isPosDefKernel_powerSeriesKernel data) (isSmoothKernel_powerSeriesKernel data)).trans
        (powerSeriesRKHSBasis data).repr)

@[simp]
theorem powerSeriesDistBasis_apply (data : PowerSeriesKernelData) (n : ℕ) :
    powerSeriesDistBasis data n =
      toDistKernelHilbert (isPosDefKernel_powerSeriesKernel data)
        (isSmoothKernel_powerSeriesKernel data) (powerSeriesDistBasisElem data n) := by
  apply (distKernelHilbertEquivKernelRKHS (powerSeriesKernel data)
    (isPosDefKernel_powerSeriesKernel data) (isSmoothKernel_powerSeriesKernel data)).injective
  rw [distKernelHilbertEquivKernelRKHS_toDistKernelHilbert,
    distToRKHS_powerSeriesDistBasisElem]
  have hb : powerSeriesDistBasis data n =
      ((distKernelHilbertEquivKernelRKHS (powerSeriesKernel data)
        (isPosDefKernel_powerSeriesKernel data) (isSmoothKernel_powerSeriesKernel data)).trans
        (powerSeriesRKHSBasis data).repr).symm (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) :=
    (HilbertBasis.repr_symm_single (powerSeriesDistBasis data) n).symm
  rw [hb]
  change (distKernelHilbertEquivKernelRKHS _ _ _)
    ((distKernelHilbertEquivKernelRKHS _ _ _).symm
      ((powerSeriesRKHSBasis data).repr.symm (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, (powerSeriesRKHSBasis data).repr_symm_single]

/-- Every element `ξ` of `DistKernelHilbert (powerSeriesKernel data) _ _` expands unconditionally
as `∑' n, c n • D_n` with `(c : ℓ²)` and `‖ξ‖^2 = ∑' n, ‖c n‖^2`. -/
theorem exists_memℓp_hasSum_powerSeriesDistBasis (data : PowerSeriesKernelData)
    (ξ : DistKernelHilbert (powerSeriesKernel data) (isPosDefKernel_powerSeriesKernel data)
      (isSmoothKernel_powerSeriesKernel data)) :
    ∃ c : ℕ → ℂ, Memℓp c 2 ∧
      HasSum (fun n : ℕ ↦ c n • toDistKernelHilbert (isPosDefKernel_powerSeriesKernel data)
        (isSmoothKernel_powerSeriesKernel data) (powerSeriesDistBasisElem data n)) ξ ∧
      ‖ξ‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
  refine ⟨fun n ↦ (powerSeriesDistBasis data).repr ξ n,
    ((powerSeriesDistBasis data).repr ξ).2, ?_, ?_⟩
  · exact ((powerSeriesDistBasis data).hasSum_repr ξ).congr_fun fun n ↦ by
      rw [powerSeriesDistBasis_apply]
  · have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((powerSeriesDistBasis data).repr ξ)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using hlp

/-- Conversely, every `c ∈ ℓ²(ℕ, ℂ)` defines a unique vector `ξ = ∑' n, c n • D_n` in
`DistKernelHilbert (powerSeriesKernel data) _ _` with `‖ξ‖^2 = ∑' n, ‖c n‖^2`. -/
theorem hasSum_and_norm_sq_powerSeriesDistBasis_of_memℓp (data : PowerSeriesKernelData)
    {c : ℕ → ℂ} (hc : Memℓp c 2) :
    let ξ : DistKernelHilbert (powerSeriesKernel data) (isPosDefKernel_powerSeriesKernel data)
      (isSmoothKernel_powerSeriesKernel data) :=
        ∑' n : ℕ, c n • toDistKernelHilbert (isPosDefKernel_powerSeriesKernel data)
          (isSmoothKernel_powerSeriesKernel data) (powerSeriesDistBasisElem data n)
    HasSum (fun n : ℕ ↦ c n • toDistKernelHilbert (isPosDefKernel_powerSeriesKernel data)
      (isSmoothKernel_powerSeriesKernel data) (powerSeriesDistBasisElem data n)) ξ ∧
      ‖ξ‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
  intro ξ
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨c, hc⟩
  let v := (powerSeriesDistBasis data).repr.symm u
  have hv_sum :
      HasSum (fun n : ℕ ↦ c n • toDistKernelHilbert (isPosDefKernel_powerSeriesKernel data)
        (isSmoothKernel_powerSeriesKernel data) (powerSeriesDistBasisElem data n)) v :=
    ((powerSeriesDistBasis data).hasSum_repr_symm u).congr_fun fun n ↦ by
      rw [powerSeriesDistBasis_apply]
  have hξ_eq : ξ = v := hv_sum.tsum_eq
  refine ⟨hξ_eq ▸ hv_sum, ?_⟩
  rw [hξ_eq]
  have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  simpa only [v, u, ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using hlp

/-- Power-series distributional feature map `φ(x) = ∑' n, \sqrt{a_n} x^n • D_n` from
`openInterval1D data.radius` into `DistKernelHilbert (powerSeriesKernel data) _ _`. -/
@[expose]
def powerSeriesDistFeatureMap (data : PowerSeriesKernelData) (x : openInterval1D data.radius) :
    DistKernelHilbert (powerSeriesKernel data) (isPosDefKernel_powerSeriesKernel data)
      (isSmoothKernel_powerSeriesKernel data) :=
  rawDistFeatureMap (powerSeriesRKHSBasis data) (powerSeriesDistBasis data) x

/-- Definitional unfolding of `powerSeriesDistFeatureMap`. -/
theorem powerSeriesDistFeatureMap_def (data : PowerSeriesKernelData)
    (x : openInterval1D data.radius) :
    powerSeriesDistFeatureMap data x =
      rawDistFeatureMap (powerSeriesRKHSBasis data) (powerSeriesDistBasis data) x := rfl

/-- Explicit series formula `φ(x) = ∑' n, (\sqrt{a_n} x^n) • D_n`. -/
theorem powerSeriesDistFeatureMap_eq_tsum (data : PowerSeriesKernelData)
    (x : openInterval1D data.radius) :
    powerSeriesDistFeatureMap data x =
      ∑' n : ℕ, ((Real.sqrt (data.coeff n) : ℂ) * (x.1 0 : ℂ) ^ n) •
        toDistKernelHilbert (isPosDefKernel_powerSeriesKernel data)
          (isSmoothKernel_powerSeriesKernel data) (powerSeriesDistBasisElem data n) := by
  rw [powerSeriesDistFeatureMap_def, rawDistFeatureMap_def]
  exact tsum_congr fun n ↦ by
    rw [powerSeriesRKHSBasis_apply, powerSeriesDistBasis_apply]

/-- Unconditional Hilbert-space convergence `HasSum (fun n ↦ (\sqrt{a_n} x^n) • D_n) (φ x)`. -/
theorem hasSum_powerSeriesDistFeatureMap (data : PowerSeriesKernelData)
    (x : openInterval1D data.radius) :
    HasSum (fun n : ℕ ↦ ((Real.sqrt (data.coeff n) : ℂ) * (x.1 0 : ℂ) ^ n) •
        toDistKernelHilbert (isPosDefKernel_powerSeriesKernel data)
          (isSmoothKernel_powerSeriesKernel data) (powerSeriesDistBasisElem data n))
      (powerSeriesDistFeatureMap data x) :=
  (hasSum_rawDistFeatureMap (powerSeriesRKHSBasis data) (powerSeriesDistBasis data) x).congr_fun
    fun n ↦ by rw [powerSeriesRKHSBasis_apply, powerSeriesDistBasis_apply]

/-- **Corollary 4.3**: the distributional feature map
`φ(x) = ∑' n, (\sqrt{a_n} x^n) • D_n` into `DistKernelHilbert (powerSeriesKernel data) _ _`
realizes `powerSeriesKernel data`. -/
theorem isFeatureMap_powerSeriesDistFeatureMap (data : PowerSeriesKernelData) :
    IsFeatureMap (powerSeriesKernel data) (powerSeriesDistFeatureMap data) :=
  isFeatureMap_rawDistFeatureMap_of_im_eq_zero
    (funext fun x ↦ funext fun y ↦ scalarKernel_kernelRKHS _ _ x y)
    (powerSeriesRKHSBasis data) (powerSeriesDistBasis data)
    (im_powerSeriesKernel data)

end PowerSeriesKernel

/-! ### 3. Szegő and negative-binomial power kernels on `(-1, 1)` -/

section SzegoAndNegBinom1D

private lemma sum_antidiagonal_negBinomCoeff_1d {n : ℕ} (k : ℕ) :
    (∑ ij ∈ Finset.antidiagonal k, negBinomCoeff n ij.1) = negBinomCoeff (n + 1) k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ negBinomCoeff n i)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, negBinomCoeff_def, negBinomCoeff_def, negBinomCoeff_def,
      show n + (k + 1) - 1 = n + k by omega, show n + 1 + (k + 1) - 1 = (n + k) + 1 by omega,
      show n + 1 + k - 1 = n + k by omega, Nat.choose_succ_succ]

private lemma summable_and_hasSum_negBinomCoeff_pow_1d {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(negBinomCoeff n k : ℂ) * z ^ k‖) ∧
      HasSum (fun k : ℕ ↦ (negBinomCoeff n k : ℂ) * z ^ k) ((1 - z)⁻¹ ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [zero_add, negBinomCoeff_one, Nat.cast_one, one_mul, pow_one]
    exact ⟨by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz,
      hasSum_geometric_of_norm_lt_one hz⟩
  | succ m ih =>
    obtain ⟨hsum_m, hhas_m⟩ := ih (by omega)
    have hsum_1 : Summable fun k : ℕ ↦ ‖z ^ k‖ := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
    have hconv : ∀ k : ℕ, (∑ ij ∈ Finset.antidiagonal k,
        ((negBinomCoeff (m + 1) ij.1 : ℂ) * z ^ ij.1) * z ^ ij.2) =
        (negBinomCoeff (m + 1 + 1) k : ℂ) * z ^ k := fun k ↦ by
      rw [Finset.sum_congr rfl fun ij hij ↦ by
          rw [mul_assoc, ← pow_add, Finset.mem_antidiagonal.mp hij],
        ← Finset.sum_mul, ← Nat.cast_sum, sum_antidiagonal_negBinomCoeff_1d]
    have hsum_next : Summable fun k : ℕ ↦ ‖(negBinomCoeff (m + 1 + 1) k : ℂ) * z ^ k‖ :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_m hsum_1).congr
        fun k ↦ congrArg norm (hconv k)
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_m hsum_1
    rw [hhas_m.tsum_eq, (hasSum_geometric_of_norm_lt_one hz).tsum_eq, ← pow_succ] at htsum
    have hhas_next := hsum_next.of_norm.hasSum
    rw [← tsum_congr hconv, ← htsum] at hhas_next
    exact ⟨hsum_next, hhas_next⟩

/-- `PowerSeriesKernelData` for the negative-binomial power kernel `(1 - x y)^{-n}` (`1 ≤ n`)
on `(-1, 1)`. -/
@[expose]
def negBinomPowerData (n : ℕ) (hn : 1 ≤ n) : PowerSeriesKernelData where
  radius := 1
  radius_pos := zero_lt_one
  coeff k := (negBinomCoeff n k : ℝ)
  coeff_pos k := Nat.cast_pos.mpr (negBinomCoeff_pos hn k)
  summable_of_norm_lt {z} hz := by
    rw [one_pow] at hz
    exact ((summable_and_hasSum_negBinomCoeff_pow_1d hn hz).1.of_norm).congr fun k ↦ by
      simp only [Complex.ofReal_natCast]

/-- Negative-binomial power kernel `K_n(x, y) = (1 - x y)^{-n}` on `openInterval1D 1`. -/
@[expose]
def negBinom1DKernel (n : ℕ) (hn : 1 ≤ n) (x y : openInterval1D 1) : ℂ :=
  powerSeriesKernel (negBinomPowerData n hn) x y

/-- Closed-form evaluation `negBinom1DKernel n hn x y = ((1 - x y)⁻¹)^n` on `(-1, 1)`. -/
@[simp, grind =]
theorem negBinom1DKernel_apply {n : ℕ} (hn : 1 ≤ n) (x y : openInterval1D 1) :
    negBinom1DKernel n hn x y = ((1 - (x.1 0 : ℂ) * (y.1 0 : ℂ))⁻¹) ^ n := by
  have hz : ‖(x.1 0 : ℂ) * (y.1 0 : ℂ)‖ < 1 := by
    have hx : |x.1 0| < 1 := abs_lt.mpr x.2
    have hy : |y.1 0| < 1 := abs_lt.mpr y.2
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x.1 0), abs_nonneg (y.1 0)]
  have hsum := (summable_and_hasSum_negBinomCoeff_pow_1d hn hz).2.congr_fun fun k ↦ by
    rw [mul_pow, ← mul_assoc]
  have hsum' : HasSum (fun k : ℕ ↦ ((negBinomPowerData n hn).coeff k : ℂ) *
      (x.1 0 : ℂ) ^ k * (y.1 0 : ℂ) ^ k) (((1 - (x.1 0 : ℂ) * (y.1 0 : ℂ))⁻¹) ^ n) :=
    hsum.congr_fun fun k ↦ by simp [negBinomPowerData]
  exact (hasSum_powerSeriesKernel (negBinomPowerData n hn) x y).unique hsum'

/-- Positive definiteness of `negBinom1DKernel n hn`. -/
theorem isPosDefKernel_negBinom1DKernel {n : ℕ} (hn : 1 ≤ n) :
    IsPosDefKernel (negBinom1DKernel n hn) :=
  isPosDefKernel_powerSeriesKernel (negBinomPowerData n hn)

/-- Smoothness (`IsSmoothKernel`) of `negBinom1DKernel n hn`. -/
theorem isSmoothKernel_negBinom1DKernel {n : ℕ} (hn : 1 ≤ n) :
    IsSmoothKernel (negBinom1DKernel n hn) :=
  isSmoothKernel_powerSeriesKernel (negBinomPowerData n hn)

/-- Normalized Dirac-derivative basis elements for `negBinom1DKernel n hn`. -/
@[expose]
def negBinom1DDistBasisElem {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    CompactlySupportedDist (openInterval1D 1) :=
  powerSeriesDistBasisElem (negBinomPowerData n hn) k

/-- Orthonormal basis of `DistKernelHilbert (negBinom1DKernel n hn) _ _` from
`\label{exa:d2}` / `\label{cor:d3}`. -/
def negBinom1DDistBasis {n : ℕ} (hn : 1 ≤ n) :
    HilbertBasis ℕ ℂ
      (DistKernelHilbert (negBinom1DKernel n hn) (isPosDefKernel_negBinom1DKernel hn)
        (isSmoothKernel_negBinom1DKernel hn)) :=
  powerSeriesDistBasis (negBinomPowerData n hn)

/-- Distributional feature map for `negBinom1DKernel n hn`:
`x ↦ ∑' k, \sqrt{a_k(n)} x^k D_k`. -/
@[expose]
def negBinom1DDistFeatureMap {n : ℕ} (hn : 1 ≤ n) (x : openInterval1D 1) :
    DistKernelHilbert (negBinom1DKernel n hn) (isPosDefKernel_negBinom1DKernel hn)
      (isSmoothKernel_negBinom1DKernel hn) :=
  powerSeriesDistFeatureMap (negBinomPowerData n hn) x

/-- Realization theorem for `negBinom1DDistFeatureMap`. -/
theorem isFeatureMap_negBinom1DDistFeatureMap {n : ℕ} (hn : 1 ≤ n) :
    IsFeatureMap (negBinom1DKernel n hn) (negBinom1DDistFeatureMap hn) :=
  isFeatureMap_powerSeriesDistFeatureMap (negBinomPowerData n hn)

/-- Real Szegő kernel `K(x, y) = (1 - x y)^{-1}` on `openInterval1D 1`. -/
@[expose]
def szego1DKernel (x y : openInterval1D 1) : ℂ := negBinom1DKernel 1 le_rfl x y

@[simp, grind =]
theorem szego1DKernel_apply (x y : openInterval1D 1) :
    szego1DKernel x y = (1 - (x.1 0 : ℂ) * (y.1 0 : ℂ))⁻¹ := by
  rw [szego1DKernel, negBinom1DKernel_apply, pow_one]

/-- Positive definiteness of `szego1DKernel`. -/
theorem isPosDefKernel_szego1DKernel : IsPosDefKernel szego1DKernel :=
  isPosDefKernel_negBinom1DKernel le_rfl

/-- Smoothness (`IsSmoothKernel`) of `szego1DKernel`. -/
theorem isSmoothKernel_szego1DKernel : IsSmoothKernel szego1DKernel :=
  isSmoothKernel_negBinom1DKernel le_rfl

/-- `n`-th Dirac-derivative basis distribution `D_n = ((-1)^n / n!) δ_0^{(n)}` for
`szego1DKernel`. -/
@[expose]
def szego1DDistBasisElem (n : ℕ) : CompactlySupportedDist (openInterval1D 1) :=
  negBinom1DDistBasisElem le_rfl n

/-- Smooth right action `(K D_n)(y) = y^n` for `szego1DKernel`. -/
@[grind =]
theorem distActionRight_szego1DDistBasisElem (n : ℕ) (y : openInterval1D 1) :
    distActionRight isPosDefKernel_szego1DKernel isSmoothKernel_szego1DKernel
        (szego1DDistBasisElem n) y = (y.1 0 : ℂ) ^ n := by
  rw [distActionRight_apply]
  let data := negBinomPowerData 1 le_rfl
  let y' : openInterval1D data.radius := ⟨y.1, y.2⟩
  have h := distActionRight_powerSeriesDistBasisElem data n y'
  rw [distActionRight_apply] at h
  have h1 : (szego1DDistBasisElem n) (smoothKernelSlice isSmoothKernel_szego1DKernel y) =
      (powerSeriesDistBasisElem data n)
        (smoothKernelSlice (isSmoothKernel_powerSeriesKernel data) y') := by
    rw [show szego1DDistBasisElem n = powerSeriesDistBasisElem data n from rfl]
    congr 1
  rw [h1, h]
  simp [data, negBinomPowerData, y']

/-- Orthogonality `D_n K D_m = δ_{n, m}` for `szego1DKernel`. -/
@[simp, grind =]
theorem distKernelPairing_szego1DDistBasisElem (n m : ℕ) :
    distKernelPairing isPosDefKernel_szego1DKernel isSmoothKernel_szego1DKernel
        (szego1DDistBasisElem n) (szego1DDistBasisElem m) = if n = m then 1 else 0 :=
  distKernelPairing_powerSeriesDistBasisElem (negBinomPowerData 1 le_rfl) n m

/-- Orthonormal basis `{D_n}_{n ∈ ℕ}` of `DistKernelHilbert szego1DKernel _ _`. -/
def szego1DDistBasis :
    HilbertBasis ℕ ℂ
      (DistKernelHilbert szego1DKernel isPosDefKernel_szego1DKernel
        isSmoothKernel_szego1DKernel) :=
  negBinom1DDistBasis le_rfl

/-- Szegő distributional feature map `φ(x) = ∑' n, x^n • D_n`. -/
@[expose]
def szego1DDistFeatureMap (x : openInterval1D 1) :
    DistKernelHilbert szego1DKernel isPosDefKernel_szego1DKernel
      isSmoothKernel_szego1DKernel :=
  negBinom1DDistFeatureMap le_rfl x

/-- **Example 4.2**: `szego1DDistFeatureMap` realizes `szego1DKernel`. -/
theorem isFeatureMap_szego1DDistFeatureMap :
    IsFeatureMap szego1DKernel szego1DDistFeatureMap :=
  isFeatureMap_negBinom1DDistFeatureMap le_rfl

/-- Linear independence of the Dirac-derivative basis elements `szego1DDistBasisElem` inside
`CompactlySupportedDist (openInterval1D 1)`. -/
theorem linearIndependent_szego1DDistBasisElem :
    LinearIndependent ℂ szego1DDistBasisElem := by
  rw [linearIndependent_iff']
  intro s c hsum n hn
  let data := negBinomPowerData 1 le_rfl
  let T := distToRKHS (isPosDefKernel_powerSeriesKernel data)
    (isSmoothKernel_powerSeriesKernel data)
  have hmap : ∑ m ∈ s, c m • T (powerSeriesDistBasisElem data m) = 0 := by
    have h0 := congrArg T hsum
    change T (∑ m ∈ s, c m • powerSeriesDistBasisElem data m) = T 0 at h0
    rw [map_sum, map_zero] at h0
    simpa only [map_smul] using h0
  let b := powerSeriesRKHSBasis data
  have hinner : ⟪b n, ∑ m ∈ s, c m • T (powerSeriesDistBasisElem data m)⟫_ℂ = 0 := by
    rw [hmap, inner_zero_right]
  rw [inner_sum] at hinner
  have hbasis : ∀ m : ℕ, T (powerSeriesDistBasisElem data m) = b m := fun m ↦
    distToRKHS_powerSeriesDistBasisElem data m
  simp_rw [inner_smul_right, hbasis] at hinner
  rw [Finset.sum_eq_single n] at hinner
  · simpa [b.orthonormal.1 n] using hinner
  · intro m _ hmn
    have horth := b.orthonormal.2 hmn.symm
    simp [horth]
  · intro hn'; exact (hn' hn).elim

/-- **Non-intersection of point-supported Dirac-derivative distributions with functions on
`(-1, 1)`**: any finite linear combination `ξ = ∑ c_n D_n` agreeing with
integration against a locally integrable function `g : ℝ → ℂ` on smooth test functions on
`(-1, 1)` vanishes identically (`ξ = 0`). -/
theorem eq_zero_of_span_szego1DDistBasisElem_eq_integral
    (s : Finset ℕ) (c : ℕ → ℂ) {g : ℝ → ℂ}
    (hg_int : IntegrableOn g (Set.Ioo (-1) 1))
    (heq : ∀ φ : SmoothMap (openInterval1D 1) ℂ,
      (∑ n ∈ s, c n • szego1DDistBasisElem n) φ =
        ∫ t in Set.Ioo (-1 : ℝ) 1, g t * φ.extend (EuclideanSpace.single 0 t)) :
    ∑ n ∈ s, c n • szego1DDistBasisElem n = 0 := by
  have hc_zero : ∀ n ∈ s, c n = 0 := by
    intro n hn
    let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let φ_data : ℕ → SmoothMap (openInterval1D (negBinomPowerData 1 le_rfl).radius) ℂ := fun k ↦
      SmoothMap.ofContDiff
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          (ρ (((k + 2 : ℕ) : ℝ) * x 0) : ℂ) * (x 0 : ℂ) ^ n)
        ((Complex.ofRealCLM.contDiff.comp (ρ.contDiff.comp
          (contDiff_const.mul EuclideanSpace.finOneEquivReal.contDiff))).mul
          ((Complex.ofRealCLM.contDiff.comp EuclideanSpace.finOneEquivReal.contDiff).pow n))
    let φ : ℕ → SmoothMap (openInterval1D 1) ℂ := fun k ↦ φ_data k
    have hφ_eval : ∀ k : ℕ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        (φ k).extend (EuclideanSpace.single (0 : Fin 1) t) =
          (ρ (((k + 2 : ℕ) : ℝ) * t) : ℂ) * (t : ℂ) ^ n := by
      intro k t ht
      have hmem : EuclideanSpace.single (0 : Fin 1) t ∈ openInterval1D 1 := by
        simp [ht.1, ht.2]
      rw [(φ k).extend_apply_of_mem hmem]
      change (ρ (((k + 2 : ℕ) : ℝ) * (EuclideanSpace.single (0 : Fin 1) t) 0) : ℂ) *
          ((EuclideanSpace.single (0 : Fin 1) t) 0 : ℂ) ^ n = _
      simp
    have hφ_dist : ∀ k : ℕ, (∑ m ∈ s, c m • szego1DDistBasisElem m) (φ k) = c n := by
      intro k
      have hev : (fun t : ℝ ↦ (φ_data k).extend (EuclideanSpace.single (0 : Fin 1) t)) =ᶠ[𝓝 0]
          fun t : ℝ ↦ (t : ℂ) ^ n := by
        have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        let δ : ℝ := (1 / 4) / ((k + 2 : ℕ) : ℝ)
        have hδ : 0 < δ := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (by norm_num : (0 : ℝ) < 1))]
          with t ht
        rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at ht
        change (φ k).extend (EuclideanSpace.single (0 : Fin 1) t) = _
        rw [hφ_eval k t (abs_lt.mp ht.2)]
        have hball : (((k + 2 : ℕ) : ℝ) * t) ∈ Metric.closedBall (0 : ℝ) (1 / 4) := by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
            abs_of_pos hk_pos]
          calc ((k + 2 : ℕ) : ℝ) * |t| ≤ ((k + 2 : ℕ) : ℝ) * δ :=
                mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Real.norm_eq_abs] using ht.1))
                  hk_pos.le
            _ = 1 / 4 := by dsimp [δ]; field_simp
        rw [ρ.one_of_mem_closedBall hball, Complex.ofReal_one, one_mul]
      have hterm : ∀ m : ℕ, szego1DDistBasisElem m (φ k) = if m = n then 1 else 0 := by
        intro m
        change powerSeriesDistBasisElem (negBinomPowerData 1 le_rfl) m (φ_data k) = _
        rw [powerSeriesDistBasisElem_apply, hev.iteratedDeriv_eq m]
        have hderiv_pow : ∀ j p : ℕ,
            iteratedDeriv j (fun t : ℝ ↦ (t : ℂ) ^ p) 0 =
              if j = p then (p.factorial : ℂ) else 0 := by
          intro j
          induction j with
          | zero =>
            intro p
            cases p with
            | zero => simp
            | succ p => simp
          | succ j ih =>
            intro p
            cases p with
            | zero => simp [iteratedDeriv_succ']
            | succ p =>
              rw [iteratedDeriv_succ']
              have hder : deriv (fun s : ℝ ↦ (s : ℂ) ^ (p + 1)) =
                  fun t : ℝ ↦ ((p + 1 : ℕ) : ℂ) * (t : ℂ) ^ p := by
                ext t
                have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (p + 1))
                    (((p + 1 : ℕ) : ℂ) * (t : ℂ) ^ p) (t : ℂ) := by
                  simpa using hasDerivAt_pow (p + 1) (t : ℂ)
                have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
                  Complex.ofRealCLM.hasDerivAt
                have h3 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (p + 1))
                    ((((p + 1 : ℕ) : ℂ) * (t : ℂ) ^ p) * 1) t := h1.comp t h2
                simpa using h3.deriv
              rw [hder]
              have hsmul : (fun t : ℝ ↦ ((p + 1 : ℕ) : ℂ) * (t : ℂ) ^ p) =
                  ((p + 1 : ℕ) : ℂ) • fun t : ℝ ↦ (t : ℂ) ^ p := rfl
              rw [hsmul, iteratedDeriv_const_smul_field, ih p, smul_eq_mul]
              by_cases hjp : j = p
              · subst hjp; simp [Nat.factorial_succ]
              · simp [hjp]
        rw [hderiv_pow m n]
        split_ifs with hmn
        · subst hmn
          have hfact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          simp only [negBinomPowerData, negBinomCoeff_one, Nat.cast_one, Real.sqrt_one,
            Complex.ofReal_one, mul_one]
          exact inv_mul_cancel₀ hfact_ne
        · simp only [mul_zero]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hterm]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [hmn]
      · intro hn'; exact (hn' hn).elim
    have hconst : Tendsto (fun k : ℕ ↦
        ∫ t in Set.Ioo (-1 : ℝ) 1, g t * (φ k).extend (EuclideanSpace.single 0 t))
        atTop (𝓝 (c n)) :=
      tendsto_const_nhds.congr fun k ↦ by rw [← heq (φ k), hφ_dist k]
    have hzero : Tendsto (fun k : ℕ ↦
        ∫ t in Set.Ioo (-1 : ℝ) 1, g t * (φ k).extend (EuclideanSpace.single 0 t))
        atTop (𝓝 0) := by
      have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
          Tendsto (fun k : ℕ ↦ g t * (φ k).extend (EuclideanSpace.single 0 t)) atTop (𝓝 0) := by
        have hne0 : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), t ≠ (0 : ℝ) := by
          rw [ae_iff, Measure.restrict_apply₀ (by simp)]
          have hsub : {t : ℝ | ¬ t ≠ (0 : ℝ)} ∩ Set.Ioo (-1 : ℝ) 1 ⊆ {(0 : ℝ)} := fun t ht ↦ by
            simpa using ht.1
          exact measure_mono_null hsub (measure_singleton (0 : ℝ))
        have hmem_ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), t ∈ Set.Ioo (-1 : ℝ) 1 :=
          ae_restrict_mem measurableSet_Ioo
        filter_upwards [hne0, hmem_ioo] with t ht0 ht
        have hρ0 : ∀ᶠ k : ℕ in atTop, ρ (((k + 2 : ℕ) : ℝ) * t) = 0 := by
          obtain ⟨K, hK⟩ := exists_nat_gt ((1 / 2 : ℝ) / |t|)
          filter_upwards [Filter.eventually_ge_atTop K] with k hk
          apply ρ.zero_of_le_dist
          rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
          have hK_le : (1 / 2 : ℝ) / |t| < ((k + 2 : ℕ) : ℝ) :=
            lt_of_lt_of_le hK (by exact_mod_cast le_trans hk (Nat.le_add_right k 2))
          exact ((div_lt_iff₀ (abs_pos.mpr ht0)).mp hK_le).le
        have hterm0 : ∀ᶠ k : ℕ in atTop,
            g t * (φ k).extend (EuclideanSpace.single 0 t) = 0 := by
          filter_upwards [hρ0] with k hk
          rw [hφ_eval k t ht, hk, Complex.ofReal_zero, zero_mul, mul_zero]
        exact tendsto_const_nhds.congr' (hterm0.mono fun _ h ↦ h.symm)
      have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Set.Ioo (-1 : ℝ) 1))
        (f := fun _ ↦ (0 : ℂ)) (fun t ↦ ‖g t‖)
        (fun k ↦ (hg_int.aestronglyMeasurable.mul
          (((φ k).contDiffOn_extend.comp
            EuclideanSpace.finOneEquivReal.symm.contDiff.contDiffOn
            (fun t ht ↦ by simp [ht.1, ht.2])).continuousOn.aestronglyMeasurable
            measurableSet_Ioo)))
        hg_int.norm
        (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
          change ‖g t * (φ k).extend (EuclideanSpace.single 0 t)‖ ≤ ‖g t‖
          rw [hφ_eval k t ht, norm_mul]
          have hbound : ‖(ρ (((k + 2 : ℕ) : ℝ) * t) : ℂ) * (t : ℂ) ^ n‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ρ.nonneg,
              norm_pow, Complex.norm_real, Real.norm_eq_abs]
            have hρ1 : ρ (((k + 2 : ℕ) : ℝ) * t) ≤ 1 := ρ.le_one
            have ht1 : |t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg t) (abs_lt.mpr ht).le
            calc ρ (((k + 2 : ℕ) : ℝ) * t) * |t| ^ n ≤ 1 * 1 := by gcongr
              _ = 1 := by norm_num
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hbound (norm_nonneg (g t)))
        hae
      simpa using hdom
    exact tendsto_nhds_unique hconst hzero
  exact Finset.sum_eq_zero fun n hn ↦ by rw [hc_zero n hn, zero_smul]

/-- Specialization of `eq_zero_of_span_szego1DDistBasisElem_eq_integral` to functions in the
Szegő RKHS `KernelRKHS szego1DKernel _` that are integrable on `(-1, 1)`. -/
theorem eq_zero_of_span_szego1DDistBasisElem_eq_rkhs_integral
    (s : Finset ℕ) (c : ℕ → ℂ)
    (f : KernelRKHS szego1DKernel isPosDefKernel_szego1DKernel)
    (hf_int : IntegrableOn (fun t : ℝ ↦
      if ht : -1 < t ∧ t < 1 then f ⟨EuclideanSpace.single 0 t, ht⟩ else 0) (Set.Ioo (-1) 1))
    (heq : ∀ φ : SmoothMap (openInterval1D 1) ℂ,
      (∑ n ∈ s, c n • szego1DDistBasisElem n) φ =
        ∫ t in Set.Ioo (-1 : ℝ) 1,
          (if ht : -1 < t ∧ t < 1 then f ⟨EuclideanSpace.single 0 t, ht⟩ else 0) *
            φ.extend (EuclideanSpace.single 0 t)) :
    ∑ n ∈ s, c n • szego1DDistBasisElem n = 0 :=
  eq_zero_of_span_szego1DDistBasisElem_eq_integral s c hf_int heq

end SzegoAndNegBinom1D

end Papers.arxiv_2501_11206

end
