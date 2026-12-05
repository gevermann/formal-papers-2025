module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27615.FractionalSobolevBase

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Fractional Sobolev Embeddings, Measure Duals, and Truncation Bounds

This module builds on `Papers.«arxiv-2510.27615».FractionalSobolevBase` to establish:
1. $L^2(\mathbb{T}^d)$ embeddings (`l2ToFracSobolev`, `l2ToFracSobolev_of_nonpos`,
   `l2ToFracSobolev_neg`, and `fracSobolevToL2`) and $C^m(\mathbb{T}^d)$ embeddings
   (`smoothToFracSobolev`) together with the even-order `(I - Δ)^q` norm identity.
2. Spectral Jackson $K^{-2m}$ truncation bounds (`norm_sq_sub_cubeProjFun_le`,
   `norm_sq_sub_cubeProjFun_fracSobolev_le`, `norm_sq_sub_cubeProjFun_smooth_le`).
3. Finite-measure, Dirac, and gradient-Dirac dual embeddings into $H^{-s}(\mathbb{T}^d)$
   (`measureToFracSobolev`, `diracFracSobolev`, `partialDerivDiracFracSobolev`) with exact
   phase-averaged norm identities (`norm_diracFracSobolev_sq`,
   `sum_norm_partialDerivDiracFracSobolev_sq`).
4. Cube Fourier projection on $H^{-s}(\mathbb{T}^d)$ (`cubeProjFrac`) and the spectral
   Bernstein inequality (`integral_cubeProjFrac_sq_le`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.27615».l2ToFracSobolev`, `Papers.«arxiv-2510.27615».fracSobolevToL2`, and
  `Papers.«arxiv-2510.27615».smoothToFracSobolev`: embeddings between $L^2$, $C^m$, and
  $H^\sigma(\mathbb{T}^d)$.
* `Papers.«arxiv-2510.27615».norm_sq_sub_cubeProjFun_le` and
  `Papers.«arxiv-2510.27615».integral_cubeProjFrac_sq_le`: spectral Jackson $K^{-2m}$ and
  Bernstein truncation bounds.
* `Papers.«arxiv-2510.27615».measureToFracSobolev`, `Papers.«arxiv-2510.27615».diracFracSobolev`,
  and `Papers.«arxiv-2510.27615».partialDerivDiracFracSobolev`: measure and distributional point
  evaluation functionals in $H^{-s}(\mathbb{T}^d)$.

## Source correspondence

* Section 3 (`prop:u_K_mu`, `prop:u_u_K`, and surrounding energy estimates in `arXiv:2510.27615v3`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 4. $L^2$, Smooth, and Finite-Measure Embeddings; Jackson and Bernstein Bounds -/

section EmbeddingsAndTruncation

/-- Embed `f ∈ L^2(torusMeasure d)` into `TorusFracSobolev d 0`. -/
def l2ToFracSobolev {d : ℕ} {f : Torus2Pi d → ℝ} (hf : MemLp f 2 (torusMeasure d)) :
    TorusFracSobolev d 0 where
  coeff := cubeTrigCoeff f
  summable_sq := (hasSum_cubeTrigCoeff_sq hf).summable.congr fun k ↦ by simp

/-- Fourier coefficients of `l2ToFracSobolev hf` equal `cubeTrigCoeff f`. -/
@[simp, grind =] theorem l2ToFracSobolev_coeff {d : ℕ} {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) (k : Fin d → ℤ) :
    (l2ToFracSobolev hf).coeff k = cubeTrigCoeff f k := by rfl

/-- Squared $H^0$ norm of `l2ToFracSobolev hf` equals `∫ f^2 ∂torusMeasure d`. -/
theorem norm_l2ToFracSobolev_sq {d : ℕ} {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    ‖l2ToFracSobolev hf‖ ^ 2 = ∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d :=
  (TorusFracSobolev.hasSum_norm_sq (l2ToFracSobolev hf)).unique
    ((hasSum_cubeTrigCoeff_sq hf).congr_fun fun k ↦ by simp)

/-- Embed `f ∈ L^2(torusMeasure d)` into `TorusFracSobolev d σ` for any `σ ≤ 0`. -/
def l2ToFracSobolev_of_nonpos {d : ℕ} {σ : ℝ} (hσ : σ ≤ 0) {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) : TorusFracSobolev d σ :=
  TorusFracSobolev.toLower hσ (l2ToFracSobolev hf)

/-- Fourier coefficients of `l2ToFracSobolev_of_nonpos hσ hf`. -/
@[simp, grind =] theorem l2ToFracSobolev_of_nonpos_coeff {d : ℕ} {σ : ℝ} (hσ : σ ≤ 0)
    {f : Torus2Pi d → ℝ} (hf : MemLp f 2 (torusMeasure d)) (k : Fin d → ℤ) :
    (l2ToFracSobolev_of_nonpos hσ hf).coeff k = cubeTrigCoeff f k := by
  simp [l2ToFracSobolev_of_nonpos]

/-- Contraction bound `‖l2ToFracSobolev_of_nonpos hσ hf‖ ≤ ‖l2ToFracSobolev hf‖`. -/
theorem norm_l2ToFracSobolev_of_nonpos_le {d : ℕ} {σ : ℝ} (hσ : σ ≤ 0) {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    ‖l2ToFracSobolev_of_nonpos hσ hf‖ ≤ ‖l2ToFracSobolev hf‖ :=
  TorusFracSobolev.norm_toLower_le hσ (l2ToFracSobolev hf)

/-- Embed `f ∈ L^2(torusMeasure d)` into `TorusFracSobolev d (-s)` for `s > d / 2`. -/
def l2ToFracSobolev_neg {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) : TorusFracSobolev d (-s) :=
  l2ToFracSobolev_of_nonpos (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]) hf

/-- Fourier coefficients of `l2ToFracSobolev_neg hs hf`. -/
@[simp, grind =] theorem l2ToFracSobolev_neg_coeff {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {f : Torus2Pi d → ℝ} (hf : MemLp f 2 (torusMeasure d)) (k : Fin d → ℤ) :
    (l2ToFracSobolev_neg hs hf).coeff k = cubeTrigCoeff f k := by
  simp [l2ToFracSobolev_neg]

private noncomputable def toSeqZero (d : ℕ) :
    TorusFracSobolev d 0 →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) 2 where
  toFun u := ⟨u.coeff, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <|
    u.summable_sq.congr fun k ↦ by
      simp only [Real.rpow_zero, one_mul, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
        sq_abs]⟩
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

private theorem norm_toSeqZero {d : ℕ} (u : TorusFracSobolev d 0) : ‖toSeqZero d u‖ = ‖u‖ := by
  have h1 : HasSum (fun k : Fin d → ℤ ↦ (u.coeff k) ^ 2) (‖toSeqZero d u‖ ^ 2) := by
    have h := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (toSeqZero d u))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    exact h.congr_fun fun k ↦ rfl
  have h2 : HasSum (fun k : Fin d → ℤ ↦ (u.coeff k) ^ 2) (‖u‖ ^ 2) :=
    (TorusFracSobolev.hasSum_norm_sq u).congr_fun fun k ↦ by simp only [Real.rpow_zero, one_mul]
  have hsq : ‖toSeqZero d u‖ ^ 2 = ‖u‖ ^ 2 := h1.unique h2
  nlinarith [norm_nonneg (toSeqZero d u), norm_nonneg u]

private noncomputable def toSeqZeroCLM (d : ℕ) :
    TorusFracSobolev d 0 →L[ℝ] lp (fun _ : Fin d → ℤ ↦ ℝ) 2 :=
  LinearMap.mkContinuous (toSeqZero d) 1 fun u ↦ by rw [one_mul, norm_toSeqZero]

/-- Realization of `w ∈ H^σ(𝕋ᵈ)` (`0 ≤ σ`) as an `L^2(torusMeasure d)` function. -/
def fracSobolevToL2 {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    TorusFracSobolev d σ →L[ℝ] Lp ℝ 2 (torusMeasure d) :=
  ((realTrigHilbertBasis d).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((toSeqZeroCLM d).comp (TorusFracSobolev.toLower hσ))

/-- Fourier coefficients of `fracSobolevToL2 hσ w` equal `w.coeff`. -/
@[simp, grind =] theorem cubeTrigCoeff_fracSobolevToL2 {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (w : TorusFracSobolev d σ) (k : Fin d → ℤ) :
    cubeTrigCoeff (fracSobolevToL2 hσ w : Torus2Pi d → ℝ) k = w.coeff k := by
  rw [← realTrigHilbertBasis_repr_apply]
  change (realTrigHilbertBasis d).repr
    ((realTrigHilbertBasis d).repr.symm (toSeqZero d (TorusFracSobolev.toLower hσ w)))
    k = w.coeff k
  rw [(realTrigHilbertBasis d).repr.apply_symm_apply]
  exact TorusFracSobolev.toLower_coeff hσ w k

/-- Exact $L^2$ norm identity: `‖fracSobolevToL2 hσ w‖ = ‖TorusFracSobolev.toLower hσ w‖`. -/
theorem norm_fracSobolevToL2 {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (w : TorusFracSobolev d σ) :
    ‖fracSobolevToL2 hσ w‖ = ‖TorusFracSobolev.toLower hσ w‖ := by
  change ‖(realTrigHilbertBasis d).repr.symm (toSeqZero d (TorusFracSobolev.toLower hσ w))‖ = _
  rw [LinearIsometryEquiv.norm_map, norm_toSeqZero]

/-- Contractive embedding bound: `‖fracSobolevToL2 hσ w‖ ≤ ‖w‖`. -/
theorem norm_fracSobolevToL2_le {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (w : TorusFracSobolev d σ) :
    ‖fracSobolevToL2 hσ w‖ ≤ ‖w‖ := by
  rw [norm_fracSobolevToL2]; exact TorusFracSobolev.norm_toLower_le hσ w

/-- Integral squared-norm formula for `fracSobolevToL2 hσ w`. -/
theorem integral_fracSobolevToL2_sq {d : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (w : TorusFracSobolev d σ) :
    ∫ x : Torus2Pi d, (fracSobolevToL2 hσ w x) ^ 2 ∂torusMeasure d =
      ‖TorusFracSobolev.toLower hσ w‖ ^ 2 := by
  refine (hasSum_cubeTrigCoeff_sq (Lp.memLp (fracSobolevToL2 hσ w))).unique ?_
  refine (TorusFracSobolev.hasSum_norm_sq (TorusFracSobolev.toLower hσ w)).congr_fun fun k ↦ ?_
  rw [cubeTrigCoeff_fracSobolevToL2, TorusFracSobolev.toLower_coeff, Real.rpow_zero, one_mul]

/-- Left inverse relation between `fracSobolevToL2 le_rfl` and `l2ToFracSobolev`. -/
theorem fracSobolevToL2_l2ToFracSobolev {d : ℕ} {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    fracSobolevToL2 le_rfl (l2ToFracSobolev hf) = hf.toLp f := by
  rw [← sub_eq_zero]
  refine eq_zero_of_cubeTrigCoeff_eq_zero fun k ↦ ?_
  rw [cubeTrigCoeff_congr_ae (Lp.coeFn_sub _ _), cubeTrigCoeff_def]
  simp_rw [Pi.sub_apply]
  have hsub : ∫ x : Torus2Pi d, ((fracSobolevToL2 le_rfl (l2ToFracSobolev hf) : Torus2Pi d → ℝ) x -
      (hf.toLp f : Torus2Pi d → ℝ) x) * realTrigProd k x ∂torusMeasure d =
      cubeTrigCoeff (fracSobolevToL2 le_rfl (l2ToFracSobolev hf) : Torus2Pi d → ℝ) k -
        cubeTrigCoeff (hf.toLp f : Torus2Pi d → ℝ) k := by
    have h1 := integrable_mul_realTrigProd
      ((Lp.memLp (fracSobolevToL2 le_rfl (l2ToFracSobolev hf))).integrable one_le_two) k
    have h2 := integrable_mul_realTrigProd ((Lp.memLp (hf.toLp f)).integrable one_le_two) k
    rw [show (fun x : Torus2Pi d ↦ ((fracSobolevToL2 le_rfl (l2ToFracSobolev hf) :
          Torus2Pi d → ℝ) x - (hf.toLp f : Torus2Pi d → ℝ) x) * realTrigProd k x) =
        fun x ↦ (fracSobolevToL2 le_rfl (l2ToFracSobolev hf) : Torus2Pi d → ℝ) x *
          realTrigProd k x - (hf.toLp f : Torus2Pi d → ℝ) x * realTrigProd k x from
        funext fun _ ↦ sub_mul _ _ _, integral_sub h1 h2, cubeTrigCoeff_def, cubeTrigCoeff_def]
  rw [hsub, cubeTrigCoeff_fracSobolevToL2, l2ToFracSobolev_coeff,
    cubeTrigCoeff_congr_ae hf.coeFn_toLp, sub_self]

private theorem torusContDiff_of_le {d : ℕ} {m n : ℕ∞} (h : n ≤ m) {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff m u) : TorusContDiff n u := by
  rw [torusContDiff_def] at hu ⊢
  exact hu.of_le (by exact_mod_cast h)

/-- Differentiation preserves `TorusContDiff`: `TorusContDiff (m + 1) u →
TorusContDiff m (torusPartialDeriv j u)`. -/
theorem torusContDiff_torusPartialDeriv {d m : ℕ} (j : Fin d) {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff (m + 1) u) : TorusContDiff m (torusPartialDeriv j u) := by
  rw [torusContDiff_def] at hu ⊢
  have hlift : torusLift (torusPartialDeriv j u) =
      fun x ↦ fderiv ℝ (torusLift u) x (Pi.single j 1) := by
    ext x; rw [torusLift_def, torusPartialDeriv_coe]
  rw [hlift]
  have hu' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) (torusLift u) := by exact_mod_cast hu
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp
    (ContDiff.fderiv_right hu' le_rfl)).of_le (by exact_mod_cast le_rfl)

/-- Laplacian preserves `TorusContDiff`: `TorusContDiff (m + 2) u →
TorusContDiff m (torusLaplacian u)`. -/
theorem torusContDiff_torusLaplacian {d m : ℕ} {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff (m + 2) u) : TorusContDiff m (torusLaplacian u) := by
  rw [show torusLaplacian u = fun z ↦ ∑ j : Fin d, torusPartialDeriv j (torusPartialDeriv j u) z
    from funext (torusLaplacian_def u)]
  have hu' : TorusContDiff ((((m + 1 : ℕ) : ℕ∞) + 1)) u := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hu
  exact torusContDiff_finset_sum Finset.univ fun j _ ↦
    torusContDiff_torusPartialDeriv j (torusContDiff_torusPartialDeriv j hu')

/-- Exact Fourier coefficient formula for `torusPartialDeriv j u` on `C¹` functions. -/
theorem cubeTrigCoeff_torusPartialDeriv {d : ℕ} (j : Fin d) {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff 1 u) (k : Fin d → ℤ) :
    cubeTrigCoeff (torusPartialDeriv j u) k =
      -(k j : ℝ) * cubeTrigCoeff u (Function.update k j (-k j)) := by
  rw [cubeTrigCoeff_def,
    integral_torusPartialDeriv_mul j u (realTrigProd k) hu (torusContDiff_realTrigProd 1 k)]
  have hpt : (fun z : Torus2Pi d ↦ u z * torusPartialDeriv j (realTrigProd k) z) =
      fun z ↦ (k j : ℝ) * (u z * realTrigProd (Function.update k j (-k j)) z) := by
    ext z; rw [torusPartialDeriv_realTrigProd]; ring
  rw [hpt, integral_const_mul, ← cubeTrigCoeff_def]; ring

/-- Exact Fourier coefficient formula for `torusLaplacian u` on `C²` functions. -/
theorem cubeTrigCoeff_torusLaplacian {d : ℕ} {u : Torus2Pi d → ℝ} (hu : TorusContDiff 2 u)
    (k : Fin d → ℤ) :
    cubeTrigCoeff (torusLaplacian u) k =
      -(∑ j : Fin d, (k j : ℝ) ^ 2) * cubeTrigCoeff u k := by
  rw [show torusLaplacian u = fun z ↦ ∑ j : Fin d, torusPartialDeriv j (torusPartialDeriv j u) z
    from funext (torusLaplacian_def u), cubeTrigCoeff_def]
  have hu1 : TorusContDiff 1 u := torusContDiff_of_le (by norm_num) hu
  have hpd1 : ∀ j : Fin d, TorusContDiff 1 (torusPartialDeriv j u) := fun j ↦
    torusContDiff_torusPartialDeriv j (by simpa only [Nat.cast_one, one_add_one_eq_two] using hu)
  have hint : ∀ j ∈ Finset.univ, Integrable
      (fun z : Torus2Pi d ↦ torusPartialDeriv j (torusPartialDeriv j u) z * realTrigProd k z)
      (torusMeasure d) := fun j _ ↦
    ((continuous_torusPartialDeriv j (hpd1 j)).mul
      (continuous_realTrigProd k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show (fun x : Torus2Pi d ↦
      (∑ j : Fin d, torusPartialDeriv j (torusPartialDeriv j u) x) * realTrigProd k x) =
      fun x ↦ ∑ j : Fin d, torusPartialDeriv j (torusPartialDeriv j u) x * realTrigProd k x from
      funext fun _ ↦ Finset.sum_mul _ _ _, integral_finsetSum Finset.univ hint]
  have hterm (j : Fin d) :
      ∫ z : Torus2Pi d, torusPartialDeriv j (torusPartialDeriv j u) z * realTrigProd k z
          ∂torusMeasure d = -(k j : ℝ) ^ 2 * cubeTrigCoeff u k := by
    rw [← cubeTrigCoeff_def, cubeTrigCoeff_torusPartialDeriv j (hpd1 j) k,
      cubeTrigCoeff_torusPartialDeriv j hu1 (Function.update k j (-k j))]
    have hupd : Function.update (Function.update k j (-k j)) j (-(-k j)) = k := by
      ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
    simp only [Function.update_self, Int.cast_neg, hupd]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]

/-- One application of `(I - Δ)` on smooth periodic functions: `u - Δ u`. -/
def shiftedLaplacianStep {d : ℕ} (u : Torus2Pi d → ℝ) (x : Torus2Pi d) : ℝ :=
  u x - torusLaplacian u x

/-- Definitional unfolding of `shiftedLaplacianStep`. -/
theorem shiftedLaplacianStep_def {d : ℕ} (u : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    shiftedLaplacianStep u x = u x - torusLaplacian u x := by rfl

/-- Iterated operator `(I - Δ)^q` on periodic functions. -/
def shiftedLaplacianPow {d : ℕ} : ℕ → (Torus2Pi d → ℝ) → (Torus2Pi d → ℝ)
  | 0, u => u
  | q + 1, u => shiftedLaplacianPow q (shiftedLaplacianStep u)

/-- Base step `shiftedLaplacianPow 0 u = u`. -/
@[simp, grind =] theorem shiftedLaplacianPow_zero {d : ℕ} (u : Torus2Pi d → ℝ) :
    shiftedLaplacianPow 0 u = u := by rfl

/-- Recursive step:
`shiftedLaplacianPow (q + 1) u = shiftedLaplacianPow q (shiftedLaplacianStep u)`. -/
@[simp, grind =] theorem shiftedLaplacianPow_succ {d : ℕ} (q : ℕ) (u : Torus2Pi d → ℝ) :
    shiftedLaplacianPow (q + 1) u = shiftedLaplacianPow q (shiftedLaplacianStep u) := by rfl

/-- `(I - Δ)` preserves `TorusContDiff`: `TorusContDiff (m + 2) u →
TorusContDiff m (shiftedLaplacianStep u)`. -/
theorem torusContDiff_shiftedLaplacianStep {d m : ℕ} {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff (m + 2) u) : TorusContDiff m (shiftedLaplacianStep u) := by
  have hu_m : TorusContDiff m u := torusContDiff_of_le (by norm_cast; omega) hu
  have hlap := torusContDiff_torusLaplacian hu
  rw [torusContDiff_def] at hu_m hlap ⊢
  have hlift : torusLift (shiftedLaplacianStep u) =
      fun x ↦ torusLift u x - torusLift (torusLaplacian u) x := by
    ext x; simp only [torusLift_def, shiftedLaplacianStep_def]
  rw [hlift]
  exact hu_m.sub hlap

/-- `(I - Δ)^q` preserves `TorusContDiff`: `TorusContDiff (m + 2 * q) u →
TorusContDiff m (shiftedLaplacianPow q u)`. -/
theorem torusContDiff_shiftedLaplacianPow {d m : ℕ} :
    ∀ (q : ℕ) {u : Torus2Pi d → ℝ}, TorusContDiff (m + 2 * q) u →
      TorusContDiff m (shiftedLaplacianPow q u)
  | 0, _, hu => by simpa only [Nat.cast_zero, mul_zero, add_zero, shiftedLaplacianPow] using hu
  | q + 1, u, hu => by
    have hu' : TorusContDiff (((m + 2 * q : ℕ) : ℕ∞) + 2) u := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one,
        add_assoc] using hu
    exact torusContDiff_shiftedLaplacianPow q (torusContDiff_shiftedLaplacianStep hu')

/-- Fourier coefficients of `shiftedLaplacianStep u` satisfy
`cubeTrigCoeff ((I - Δ) u) k = torusModeWeight k * cubeTrigCoeff u k`. -/
theorem cubeTrigCoeff_shiftedLaplacianStep {d : ℕ} {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff 2 u) (k : Fin d → ℤ) :
    cubeTrigCoeff (shiftedLaplacianStep u) k = torusModeWeight k * cubeTrigCoeff u k := by
  rw [cubeTrigCoeff_def]
  have hu0 : TorusContDiff ((0 : ℕ) + 2) u := by simpa using hu
  have hint1 : Integrable (fun x : Torus2Pi d ↦ u x * realTrigProd k x) (torusMeasure d) :=
    (hu.continuous.mul (continuous_realTrigProd k)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 : Integrable (fun x : Torus2Pi d ↦ torusLaplacian u x * realTrigProd k x)
      (torusMeasure d) :=
    ((torusContDiff_torusLaplacian hu0).continuous.mul
      (continuous_realTrigProd k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show (fun x : Torus2Pi d ↦ shiftedLaplacianStep u x * realTrigProd k x) =
      fun x ↦ u x * realTrigProd k x - torusLaplacian u x * realTrigProd k x from
      funext fun x ↦ by rw [shiftedLaplacianStep_def]; ring,
    integral_sub hint1 hint2, ← cubeTrigCoeff_def,
    ← cubeTrigCoeff_def, cubeTrigCoeff_torusLaplacian hu k, torusModeWeight_def]
  ring

/-- Fourier coefficients of `(I - Δ)^q u` satisfy
`cubeTrigCoeff ((I - Δ)^q u) k = torusModeWeight k ^ q * cubeTrigCoeff u k`. -/
theorem cubeTrigCoeff_shiftedLaplacianPow {d : ℕ} :
    ∀ (q : ℕ) {u : Torus2Pi d → ℝ}, TorusContDiff (2 * q) u →
      ∀ k : Fin d → ℤ,
        cubeTrigCoeff (shiftedLaplacianPow q u) k = torusModeWeight k ^ q * cubeTrigCoeff u k
  | 0, _, _, k => by simp [shiftedLaplacianPow]
  | q + 1, u, hu, k => by
    have hu2 : TorusContDiff 2 u := torusContDiff_of_le (by norm_cast; omega) hu
    have hstep : TorusContDiff (2 * q) (shiftedLaplacianStep u) :=
      torusContDiff_shiftedLaplacianStep (by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one,
          add_comm (2 : ℕ∞)] using hu)
    rw [shiftedLaplacianPow, cubeTrigCoeff_shiftedLaplacianPow q hstep k,
      cubeTrigCoeff_shiftedLaplacianStep hu2 k, pow_succ]
    ring

private theorem summable_weighted_sq_succ {d m : ℕ} {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff (m + 1) u)
    (ih : ∀ {v : Torus2Pi d → ℝ}, TorusContDiff m v →
      Summable fun k : Fin d → ℤ ↦ torusModeWeight k ^ (m : ℝ) * (cubeTrigCoeff v k) ^ 2) :
    Summable fun k : Fin d → ℤ ↦
      torusModeWeight k ^ ((m + 1 : ℕ) : ℝ) * (cubeTrigCoeff u k) ^ 2 := by
  have hu_m : TorusContDiff m u := torusContDiff_of_le (by norm_cast; omega) hu
  have hu1 : TorusContDiff 1 u := torusContDiff_of_le (by norm_cast; omega) hu
  have hsum_u := ih hu_m
  have hsum_d (j : Fin d) : Summable fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (m : ℝ) * (k j : ℝ) ^ 2 * (cubeTrigCoeff u k) ^ 2 := by
    have hpd := ih (torusContDiff_torusPartialDeriv j hu)
    have hreidx : Summable fun k : Fin d → ℤ ↦
        torusModeWeight (Function.update k j (-k j)) ^ (m : ℝ) *
          (cubeTrigCoeff (torusPartialDeriv j u) (Function.update k j (-k j))) ^ 2 :=
      ((Equiv.ofBijective (fun k : Fin d → ℤ ↦ Function.update k j (-k j))
        ⟨fun a b hab ↦ by
          have := congrArg (fun f ↦ Function.update f j (-f j)) hab
          simpa [Function.update_idem] using this, fun b ↦ ⟨Function.update b j (-b j), by
            ext i; by_cases hi : i = j <;> [subst hi; skip] <;> simp [*]⟩⟩).summable_iff).2 hpd
    refine hreidx.congr fun k ↦ ?_
    rw [torusModeWeight_update_neg, cubeTrigCoeff_torusPartialDeriv j hu1]
    have hupd : Function.update (Function.update k j (-k j)) j (-(-k j)) = k := by
      ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
    simp only [Function.update_self, Int.cast_neg, hupd]
    ring
  have hsum_fin : Summable fun k : Fin d → ℤ ↦
      ∑ j ∈ Finset.univ,
        torusModeWeight k ^ (m : ℝ) * (k j : ℝ) ^ 2 * (cubeTrigCoeff u k) ^ 2 :=
    summable_sum (s := Finset.univ) fun j _ ↦ hsum_d j
  have htot := hsum_u.add hsum_fin
  refine htot.congr fun k ↦ ?_
  have hw : torusModeWeight k ^ ((m + 1 : ℕ) : ℝ) =
      torusModeWeight k ^ (m : ℝ) * (1 + ∑ j : Fin d, (k j : ℝ) ^ 2) := by
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add (torusModeWeight_pos k), Real.rpow_one,
      ← torusModeWeight_def]
  rw [hw, mul_add, mul_one, add_mul]
  refine congrArg (fun z : ℝ ↦ torusModeWeight k ^ (m : ℝ) * cubeTrigCoeff u k ^ 2 + z) ?_
  calc ∑ j : Fin d, torusModeWeight k ^ (m : ℝ) * (k j : ℝ) ^ 2 * cubeTrigCoeff u k ^ 2
      = (torusModeWeight k ^ (m : ℝ) * ∑ j : Fin d, (k j : ℝ) ^ 2) * cubeTrigCoeff u k ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_mul]

/-- Every `TorusContDiff m u` function has summable Sobolev-weighted coefficients
`∑ k, torusModeWeight k ^ (m : ℝ) * (cubeTrigCoeff u k)^2 < ∞`. -/
theorem summable_torusModeWeight_pow_mul_cubeTrigCoeff_sq {d : ℕ} :
    ∀ (m : ℕ) {u : Torus2Pi d → ℝ}, TorusContDiff m u →
      Summable fun k : Fin d → ℤ ↦ torusModeWeight k ^ (m : ℝ) * (cubeTrigCoeff u k) ^ 2
  | 0, u, hu => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
    have hmem : MemLp u 2 (torusMeasure d) :=
      MemLp.of_bound hu.continuous.aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
    simpa only [Nat.cast_zero, Real.rpow_zero, one_mul] using
      (hasSum_cubeTrigCoeff_sq hmem).summable
  | m + 1, _, hu =>
    summable_weighted_sq_succ hu fun hv ↦ summable_torusModeWeight_pow_mul_cubeTrigCoeff_sq m hv

/-- Embed a `TorusContDiff m` function into `TorusFracSobolev d (m : ℝ)`. -/
def smoothToFracSobolev {d m : ℕ} {u : Torus2Pi d → ℝ} (hu : TorusContDiff m u) :
    TorusFracSobolev d (m : ℝ) where
  coeff := cubeTrigCoeff u
  summable_sq := summable_torusModeWeight_pow_mul_cubeTrigCoeff_sq m hu

/-- Fourier coefficients of `smoothToFracSobolev hu` equal `cubeTrigCoeff u`. -/
@[simp, grind =] theorem smoothToFracSobolev_coeff {d m : ℕ} {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff m u) (k : Fin d → ℤ) :
    (smoothToFracSobolev hu).coeff k = cubeTrigCoeff u k := by rfl

/-- Exact even-order norm identity:
`‖smoothToFracSobolev hu‖^2 = ∫ ((I - Δ)^q u)^2 ∂torusMeasure d` for `u ∈ C^{2q}`. -/
theorem norm_smoothToFracSobolev_sq_even {d q : ℕ} {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff (2 * q : ℕ) u) :
    ‖smoothToFracSobolev hu‖ ^ 2 =
      ∫ x : Torus2Pi d, (shiftedLaplacianPow q u x) ^ 2 ∂torusMeasure d := by
  have hu' : TorusContDiff (2 * q) u := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hu
  have hpow : TorusContDiff 0 (shiftedLaplacianPow q u) :=
    torusContDiff_shiftedLaplacianPow q (by simpa only [Nat.cast_zero, zero_add] using hu')
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hpow.continuous.continuousOn
  have hmem : MemLp (shiftedLaplacianPow q u) 2 (torusMeasure d) :=
    MemLp.of_bound hpow.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
  refine (TorusFracSobolev.hasSum_norm_sq _).unique
    ((hasSum_cubeTrigCoeff_sq hmem).congr_fun fun k ↦ ?_)
  rw [cubeTrigCoeff_shiftedLaplacianPow q hu' k, smoothToFracSobolev_coeff, mul_pow]
  congr 1
  rw [← Real.rpow_natCast (torusModeWeight k ^ q) 2,
    ← Real.rpow_natCast (torusModeWeight k) q,
    ← Real.rpow_mul (torusModeWeight_pos k).le]
  congr 1; push_cast; ring

/-- Compatibility of `fracPartialDeriv` with `torusPartialDeriv` on `C^{m+1}` functions. -/
theorem fracPartialDeriv_smoothToFracSobolev_coeff {d m : ℕ} (j : Fin d) {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff (m + 1 : ℕ) u) (k : Fin d → ℤ) :
    (fracPartialDeriv j (smoothToFracSobolev hu)).coeff k =
      cubeTrigCoeff (torusPartialDeriv j u) k := by
  rw [fracPartialDeriv_coeff, smoothToFracSobolev_coeff,
    cubeTrigCoeff_torusPartialDeriv j (torusContDiff_of_le (by norm_cast; omega) hu) k]

/-- Compatibility of `fracLaplacian` with `torusLaplacian` on `C^{m+2}` functions. -/
theorem fracLaplacian_smoothToFracSobolev_coeff {d m : ℕ} {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff (m + 2 : ℕ) u) (k : Fin d → ℤ) :
    (fracLaplacian (smoothToFracSobolev hu)).coeff k = cubeTrigCoeff (torusLaplacian u) k := by
  rw [fracLaplacian_coeff, smoothToFracSobolev_coeff,
    cubeTrigCoeff_torusLaplacian (torusContDiff_of_le (by norm_cast; omega) hu) k]

/-- **Spectral Jackson truncation bound**: for `0 ≤ m`, `1 ≤ K`, and `u ∈ L^2` with finite
$H^m$-energy, `∫ (u - P_K u)^2 ≤ K^{-2m} ∑ k, torusModeWeight k ^ m * (cubeTrigCoeff u k)^2`. -/
theorem norm_sq_sub_cubeProjFun_le {d : ℕ} {m : ℝ} (hm : 0 ≤ m) {K : ℕ} (hK : 1 ≤ K)
    {u : Torus2Pi d → ℝ} (hu : MemLp u 2 (torusMeasure d))
    (hw : Summable fun k : Fin d → ℤ ↦ torusModeWeight k ^ m * (cubeTrigCoeff u k) ^ 2) :
    ∫ x : Torus2Pi d, (u x - cubeProjFun K u x) ^ 2 ∂torusMeasure d ≤
      (K : ℝ) ^ (-2 * m) * ∑' k : Fin d → ℤ, torusModeWeight k ^ m * (cubeTrigCoeff u k) ^ 2 := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hK_inv : (K : ℝ) ^ (-2 * m) * ((K : ℝ) ^ 2) ^ m = 1 := by
    rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hK_pos.le, ← Real.rpow_add hK_pos]
    simp
  have hle : ∀ k : Fin d → ℤ,
      (if k ∈ cubeModes d K then 0 else (cubeTrigCoeff u k) ^ 2) ≤
        (K : ℝ) ^ (-2 * m) * (torusModeWeight k ^ m * (cubeTrigCoeff u k) ^ 2) := fun k ↦ by
    by_cases hk : k ∈ cubeModes d K
    · simp only [hk, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg hK_pos.le _)
        (mul_nonneg (torusModeWeight_rpow_pos m k).le (sq_nonneg _))
    · simp only [hk, ↓reduceIte]
      rw [mem_cubeModes_iff] at hk; push Not at hk
      obtain ⟨j, hj⟩ := hk
      have hj_le : (K : ℝ) + 1 ≤ |(k j : ℝ)| := by exact_mod_cast Int.add_one_le_iff.2 hj
      have hk_sq : (K : ℝ) ^ 2 ≤ torusModeWeight k := by
        have h1 : (K : ℝ) ^ 2 ≤ (k j : ℝ) ^ 2 := by
          rw [← sq_abs (k j : ℝ)]
          exact pow_le_pow_left₀ hK_pos.le (by linarith) 2
        have h2 : (k j : ℝ) ^ 2 ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin d ↦ (k i : ℝ) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        rw [torusModeWeight_def]; linarith
      have hm_le : ((K : ℝ) ^ 2) ^ m ≤ torusModeWeight k ^ m :=
        Real.rpow_le_rpow (sq_nonneg _) hk_sq hm
      calc (cubeTrigCoeff u k) ^ 2
          = ((K : ℝ) ^ (-2 * m) * ((K : ℝ) ^ 2) ^ m) * (cubeTrigCoeff u k) ^ 2 := by
            rw [hK_inv, one_mul]
        _ ≤ ((K : ℝ) ^ (-2 * m) * torusModeWeight k ^ m) * (cubeTrigCoeff u k) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg hK_pos.le _)) (sq_nonneg _)
        _ = (K : ℝ) ^ (-2 * m) * (torusModeWeight k ^ m * (cubeTrigCoeff u k) ^ 2) := by ring
  exact hasSum_le hle (hasSum_sub_cubeProjFun_sq K hu)
    ((hw.hasSum).mul_left ((K : ℝ) ^ (-2 * m)))

/-- Spectral Jackson bound for `v : TorusFracSobolev d m` (`0 ≤ m`, `1 ≤ K`). -/
theorem norm_sq_sub_cubeProjFun_fracSobolev_le {d : ℕ} {m : ℝ} (hm : 0 ≤ m) {K : ℕ}
    (hK : 1 ≤ K) (v : TorusFracSobolev d m) :
    ∫ x : Torus2Pi d, (fracSobolevToL2 hm v x - cubeProjFun K (fracSobolevToL2 hm v) x) ^ 2
        ∂torusMeasure d ≤ (K : ℝ) ^ (-2 * m) * ‖v‖ ^ 2 := by
  have hw : Summable fun k : Fin d → ℤ ↦
      torusModeWeight k ^ m * (cubeTrigCoeff (fracSobolevToL2 hm v : Torus2Pi d → ℝ) k) ^ 2 :=
    v.summable_sq.congr fun k ↦ by rw [cubeTrigCoeff_fracSobolevToL2]
  have h := norm_sq_sub_cubeProjFun_le hm hK (Lp.memLp (fracSobolevToL2 hm v)) hw
  rwa [show (∑' k : Fin d → ℤ,
      torusModeWeight k ^ m * (cubeTrigCoeff (fracSobolevToL2 hm v : Torus2Pi d → ℝ) k) ^ 2) =
      ‖v‖ ^ 2 from by
    rw [TorusFracSobolev.norm_sq_eq_tsum]
    exact tsum_congr fun k ↦ by rw [cubeTrigCoeff_fracSobolevToL2]] at h

/-- Spectral Jackson bound for smooth periodic functions `u ∈ C^m` (`1 ≤ K`). -/
theorem norm_sq_sub_cubeProjFun_smooth_le {d m : ℕ} {K : ℕ} (hK : 1 ≤ K) {u : Torus2Pi d → ℝ}
    (hu : TorusContDiff m u) :
    ∫ x : Torus2Pi d, (u x - cubeProjFun K u x) ^ 2 ∂torusMeasure d ≤
      (K : ℝ) ^ (-2 * (m : ℝ)) * ‖smoothToFracSobolev hu‖ ^ 2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hmem : MemLp u 2 (torusMeasure d) :=
    MemLp.of_bound hu.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
  have h := norm_sq_sub_cubeProjFun_le (Nat.cast_nonneg m) hK hmem
    (summable_torusModeWeight_pow_mul_cubeTrigCoeff_sq m hu)
  rwa [TorusFracSobolev.norm_sq_eq_tsum]

/-- Unit bound on `cubeMeasureCoeff`: `|cubeMeasureCoeff μ k| ≤ μ.real Set.univ`. -/
theorem abs_cubeMeasureCoeff_le_one_mul {d : ℕ} (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ]
    (k : Fin d → ℤ) :
    |cubeMeasureCoeff μ k| ≤ μ.real Set.univ := by
  rw [cubeMeasureCoeff_def]
  calc |∫ x : Torus2Pi d, realTrigProd k x ∂μ|
      ≤ ∫ x : Torus2Pi d, ‖realTrigProd k x‖ ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Torus2Pi d, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const 1) (Eventually.of_forall fun x ↦ abs_realTrigProd_le_one k x)
    _ = μ.real Set.univ := by simp

/-- Sharp bound on `cubeMeasureCoeff`: `|cubeMeasureCoeff μ k| ≤ ((√π)⁻¹)^d * μ.real Set.univ`. -/
theorem abs_cubeMeasureCoeff_le {d : ℕ} (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ]
    (k : Fin d → ℤ) :
    |cubeMeasureCoeff μ k| ≤ ((Real.sqrt Real.pi)⁻¹) ^ d * μ.real Set.univ := by
  rw [cubeMeasureCoeff_def]
  calc |∫ x : Torus2Pi d, realTrigProd k x ∂μ|
      ≤ ∫ x : Torus2Pi d, ‖realTrigProd k x‖ ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Torus2Pi d, ((Real.sqrt Real.pi)⁻¹) ^ d ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x ↦ abs_realTrigProd_le k x)
    _ = ((Real.sqrt Real.pi)⁻¹) ^ d * μ.real Set.univ := by simp [mul_comm]

/-- Embed any finite Borel measure `μ` on `Torus2Pi d` into `TorusFracSobolev d (-s)` for
`s > d / 2`. -/
def measureToFracSobolev {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (μ : Measure (Torus2Pi d))
    [IsFiniteMeasure μ] : TorusFracSobolev d (-s) where
  coeff := cubeMeasureCoeff μ
  summable_sq := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos (-s) k).le
      (sq_nonneg _)) (fun k ↦ ?_) ((summable_torusModeWeight_neg_rpow hs).mul_left
        ((((Real.sqrt Real.pi)⁻¹) ^ d * μ.real Set.univ) ^ 2))
    have hc : (cubeMeasureCoeff μ k) ^ 2 ≤
        (((Real.sqrt Real.pi)⁻¹) ^ d * μ.real Set.univ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cubeMeasureCoeff_le μ k) 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hc (torusModeWeight_rpow_pos (-s) k).le

/-- Fourier coefficients of `measureToFracSobolev hs μ` equal `cubeMeasureCoeff μ`. -/
@[simp, grind =] theorem measureToFracSobolev_coeff {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (k : Fin d → ℤ) :
    (measureToFracSobolev hs μ).coeff k = cubeMeasureCoeff μ k := by rfl

/-- Squared $H^{-s}$ norm bound for finite measures:
`‖measureToFracSobolev hs μ‖^2 ≤ ((√π)⁻¹)^(2d) * (μ.real Set.univ)^2 * ∑' k,
torusModeWeight k ^ (-s)`. -/
theorem norm_measureToFracSobolev_sq_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] :
    ‖measureToFracSobolev hs μ‖ ^ 2 ≤
      (((Real.sqrt Real.pi)⁻¹) ^ d * μ.real Set.univ) ^ 2 *
        ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) := by
  refine hasSum_le (fun k ↦ ?_) (TorusFracSobolev.hasSum_norm_sq (measureToFracSobolev hs μ))
    ((summable_torusModeWeight_neg_rpow hs).hasSum.mul_left _)
  rw [measureToFracSobolev_coeff, mul_comm ((((Real.sqrt Real.pi)⁻¹) ^ d * μ.real Set.univ) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (torusModeWeight_rpow_pos (-s) k).le
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cubeMeasureCoeff_le μ k) 2

/-- Dirac functional `δ_x` embedded into `TorusFracSobolev d (-s)` for `s > d / 2`. -/
def diracFracSobolev {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : Torus2Pi d) :
    TorusFracSobolev d (-s) :=
  measureToFracSobolev hs (Measure.dirac x)

/-- Coefficients of `diracFracSobolev hs x` equal `realTrigProd k x`. -/
@[simp, grind =] theorem diracFracSobolev_coeff {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (x : Torus2Pi d) (k : Fin d → ℤ) :
    (diracFracSobolev hs x).coeff k = realTrigProd k x := by
  simp [diracFracSobolev, cubeMeasureCoeff_def]

private theorem realTrig1D_sq_add_neg_eq (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    (realTrig1D k x) ^ 2 + (realTrig1D (-k) x) ^ 2 = (Real.pi)⁻¹ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  by_cases hk0 : k = 0
  · subst hk0; simp only [realTrig1D_coe, neg_zero, ↓reduceIte]
    rw [inv_pow, Real.sq_sqrt (by positivity)]; ring
  · have hnne : -k ≠ 0 := neg_ne_zero.2 hk0
    rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
    · have hnpos : 0 < -k := neg_pos.2 hk_neg
      have hnot : ¬ 0 < k := not_lt.2 hk_neg.le
      simp only [realTrig1D_coe, hk0, hnot, hnne, hnpos, ↓reduceIte, Int.cast_neg, neg_mul,
        Real.cos_neg]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, ← mul_add,
        Real.sin_sq_add_cos_sq, mul_one]
    · have hnnot : ¬ 0 < -k := not_lt.2 (neg_nonpos.2 hk_pos.le)
      simp only [realTrig1D_coe, hk0, hk_pos, hnne, hnnot, ↓reduceIte, Int.cast_neg, neg_mul,
        Real.sin_neg]
      rw [mul_pow, mul_neg, neg_sq, mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, ← mul_add,
        Real.cos_sq_add_sin_sq, mul_one]

private def flipCoordEquiv {d : ℕ} (a : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun k := Function.update k a (-k a)
  invFun k := Function.update k a (-k a)
  left_inv k := by ext i; by_cases hi : i = a <;> [subst hi; skip] <;> simp [*]
  right_inv k := by ext i; by_cases hi : i = a <;> [subst hi; skip] <;> simp [*]

private theorem prod_sq_realTrig1D_le_one {d : ℕ} (k : Fin d → ℤ) (x : Torus2Pi d)
    (t : Finset (Fin d)) : ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2 ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : (realTrig1D (k a) (x a)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_realTrig1D_le_one _ _)
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) ha).trans ih

private theorem tsum_coordFlip_invariant_mul_prod_sq {d : ℕ} (w : (Fin d → ℤ) → ℝ)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : Summable w)
    (hw_inv : ∀ (a : Fin d) (k : Fin d → ℤ), w (Function.update k a (-k a)) = w k)
    (x : Torus2Pi d) (s : Finset (Fin d)) :
    (∑' k : Fin d → ℤ, w k * ∏ i ∈ s, (realTrig1D (k i) (x i)) ^ 2) =
      ((2 * Real.pi)⁻¹) ^ s.card * ∑' k : Fin d → ℤ, w k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hsum_at : Summable fun k : Fin d → ℤ ↦
        w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) := by
      have hsqa (k : Fin d → ℤ) : (realTrig1D (k a) (x a)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_realTrig1D_le_one _ _)
      exact Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (hw_nonneg k)
          (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)))
        (fun k ↦ mul_le_of_le_one_right (hw_nonneg k)
          ((mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (hsqa k)).trans
            (prod_sq_realTrig1D_le_one k x t)))
        hw_sum
    have hsum_neg : Summable fun k : Fin d → ℤ ↦
        w k * ((realTrig1D (-k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) := by
      have hreidx := (flipCoordEquiv a).summable_iff.2 hsum_at
      refine hreidx.congr fun k ↦ ?_
      dsimp only [Function.comp_def, flipCoordEquiv, Equiv.coe_fn_mk]
      rw [hw_inv a k, Function.update_self]
      have hprod : (∏ i ∈ t, (realTrig1D (Function.update k a (-k a) i) (x i)) ^ 2) =
          ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2 := Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hat)]
      rw [hprod]
    have hflip : (∑' k : Fin d → ℤ,
        w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2)) =
        ∑' k : Fin d → ℤ,
          w k * ((realTrig1D (-k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) := by
      rw [← (flipCoordEquiv a).tsum_eq
        (fun k ↦ w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2))]
      refine tsum_congr fun k ↦ ?_
      dsimp only [flipCoordEquiv, Equiv.coe_fn_mk]
      rw [hw_inv a k, Function.update_self]
      have hprod : (∏ i ∈ t, (realTrig1D (Function.update k a (-k a) i) (x i)) ^ 2) =
          ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2 := Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hat)]
      rw [hprod]
    have hdouble : 2 * (∑' k : Fin d → ℤ,
        w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2)) =
        (Real.pi)⁻¹ * ∑' k : Fin d → ℤ, w k * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2 := by
      calc 2 * (∑' k, w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2))
          = (∑' k, w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2)) +
              (∑' k, w k * ((realTrig1D (-k a) (x a)) ^ 2 *
                ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2)) := by
            conv_lhs => rw [two_mul]
            exact congrArg (_ + ·) hflip
        _ = ∑' k, (w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) +
              w k * ((realTrig1D (-k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2)) :=
            (hsum_at.hasSum.add hsum_neg.hasSum).tsum_eq.symm
        _ = ∑' k, Real.pi⁻¹ * (w k * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) := by
            refine tsum_congr fun k ↦ ?_
            have h1d := realTrig1D_sq_add_neg_eq (k a) (x a)
            calc w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) +
                  w k * ((realTrig1D (-k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2)
                = ((realTrig1D (k a) (x a)) ^ 2 + (realTrig1D (-k a) (x a)) ^ 2) *
                    (w k * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) := by ring
              _ = Real.pi⁻¹ * (w k * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) := by rw [h1d]
        _ = Real.pi⁻¹ * ∑' k, w k * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2 := by
            rw [tsum_mul_left]
    have hstep : (∑' k : Fin d → ℤ,
        w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2)) =
        (2 * Real.pi)⁻¹ * ∑' k : Fin d → ℤ, w k * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2 := by
      calc (∑' k, w k * ((realTrig1D (k a) (x a)) ^ 2 * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2))
          = 2⁻¹ * (2 * ∑' k, w k * ((realTrig1D (k a) (x a)) ^ 2 *
              ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2)) := by ring
        _ = 2⁻¹ * (Real.pi⁻¹ * ∑' k, w k * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2) := by
            rw [hdouble]
        _ = (2 * Real.pi)⁻¹ * ∑' k, w k * ∏ i ∈ t, (realTrig1D (k i) (x i)) ^ 2 := by
            rw [mul_inv]; ring
    simp_rw [Finset.prod_insert hat]
    rw [hstep, ih, Finset.card_insert_of_notMem hat, pow_succ']
    ring

/-- Phase-averaged exact identity for `∑' k, torusModeWeight k ^ (-s) * (realTrigProd k x) ^ 2`. -/
theorem hasSum_torusModeWeight_neg_rpow_mul_realTrigProd_sq {d : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (x : Torus2Pi d) :
    HasSum (fun k : Fin d → ℤ ↦ torusModeWeight k ^ (-s) * (realTrigProd k x) ^ 2)
      ((2 * Real.pi) ^ (-(d : ℝ)) * ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s)) := by
  have hsum : Summable fun k : Fin d → ℤ ↦ torusModeWeight k ^ (-s) * (realTrigProd k x) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos (-s) k).le (sq_nonneg _))
      (fun k ↦ mul_le_of_le_one_right (torusModeWeight_rpow_pos (-s) k).le
        (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one k x)))
      (summable_torusModeWeight_neg_rpow hs)
  convert hsum.hasSum using 1
  have h := tsum_coordFlip_invariant_mul_prod_sq (fun k : Fin d → ℤ ↦ torusModeWeight k ^ (-s))
    (fun k ↦ (torusModeWeight_rpow_pos (-s) k).le) (summable_torusModeWeight_neg_rpow hs)
    (fun a k ↦ by rw [torusModeWeight_update_neg]) x Finset.univ
  have hprod_eq : ∀ k : Fin d → ℤ,
      (realTrigProd k x) ^ 2 = ∏ i ∈ Finset.univ, (realTrig1D (k i) (x i)) ^ 2 := fun k ↦ by
    rw [realTrigProd_def, Finset.prod_pow]
  simp_rw [hprod_eq]
  rw [h, Finset.card_univ, Fintype.card_fin, Real.rpow_neg (by positivity), Real.rpow_natCast,
    inv_pow]

/-- Exact $H^{-s}$ norm-squared of the Dirac functional `diracFracSobolev hs x`:
`‖diracFracSobolev hs x‖^2 = (2π)^{-d} * ∑' k, torusModeWeight k ^ (-s)`. -/
theorem norm_diracFracSobolev_sq {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : Torus2Pi d) :
    ‖diracFracSobolev hs x‖ ^ 2 =
      (2 * Real.pi) ^ (-(d : ℝ)) * ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) := by
  refine (TorusFracSobolev.hasSum_norm_sq (diracFracSobolev hs x)).unique ?_
  refine (hasSum_torusModeWeight_neg_rpow_mul_realTrigProd_sq hs x).congr_fun fun k ↦ ?_
  rw [diracFracSobolev_coeff]

/-- Gradient-Dirac functional `-∂_j δ_x` in `TorusFracSobolev d (-s)` for `s > d / 2 + 1`,
representing evaluation of `∂_j φ(x)` for `φ ∈ H^s`. -/
def partialDerivDiracFracSobolev {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (j : Fin d)
    (x : Torus2Pi d) : TorusFracSobolev d (-s) where
  coeff k := (k j : ℝ) * realTrigProd (Function.update k j (-k j)) x
  summable_sq := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos (-s) k).le
      (sq_nonneg _)) (fun k ↦ ?_) (summable_freqSq_mul_torusModeWeight_neg_rpow hs)
    have hkj : (k j : ℝ) ^ 2 ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin d ↦ (k i : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have htr : (realTrigProd (Function.update k j (-k j)) x) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one _ _)
    calc torusModeWeight k ^ (-s) * ((k j : ℝ) * realTrigProd (Function.update k j (-k j)) x) ^ 2
        = torusModeWeight k ^ (-s) * ((k j : ℝ) ^ 2 *
            (realTrigProd (Function.update k j (-k j)) x) ^ 2) := by ring
      _ ≤ torusModeWeight k ^ (-s) * ((k j : ℝ) ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr (sq_nonneg _))
            (torusModeWeight_rpow_pos (-s) k).le
      _ ≤ (∑ i : Fin d, (k i : ℝ) ^ 2) * torusModeWeight k ^ (-s) := by
          rw [mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right hkj (torusModeWeight_rpow_pos (-s) k).le

/-- Modewise formula for `partialDerivDiracFracSobolev hs j x`. -/
@[simp, grind =] theorem partialDerivDiracFracSobolev_coeff {d : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (j : Fin d) (x : Torus2Pi d) (k : Fin d → ℤ) :
    (partialDerivDiracFracSobolev hs j x).coeff k =
      (k j : ℝ) * realTrigProd (Function.update k j (-k j)) x := by rfl

/-- Exact gradient-Dirac $H^{-s}$ squared norm sum:
`∑ j, ‖partialDerivDiracFracSobolev hs j x‖^2` equals
`((2π)^d)⁻¹ * ∑' k, (∑ j, (k j)^2) * torusModeWeight k ^ (-s)`. -/
theorem sum_norm_partialDerivDiracFracSobolev_sq {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (x : Torus2Pi d) :
    ∑ j : Fin d, ‖partialDerivDiracFracSobolev hs j x‖ ^ 2 =
      ((2 * Real.pi) ^ d)⁻¹ *
        ∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s) := by
  have hj_eq (j : Fin d) :
      ‖partialDerivDiracFracSobolev hs j x‖ ^ 2 =
        ((2 * Real.pi) ^ d)⁻¹ * ∑' k : Fin d → ℤ, (k j : ℝ) ^ 2 * torusModeWeight k ^ (-s) := by
    have hnorm : ‖partialDerivDiracFracSobolev hs j x‖ ^ 2 =
        ∑' k : Fin d → ℤ, ((k j : ℝ) ^ 2 * torusModeWeight k ^ (-s)) * (realTrigProd k x) ^ 2 := by
      rw [TorusFracSobolev.norm_sq_eq_tsum]
      rw [← (flipCoordEquiv j).tsum_eq (fun k : Fin d → ℤ ↦
        torusModeWeight k ^ (-s) * ((partialDerivDiracFracSobolev hs j x).coeff k) ^ 2)]
      refine tsum_congr fun k ↦ ?_
      dsimp only [flipCoordEquiv, Equiv.coe_fn_mk]
      rw [partialDerivDiracFracSobolev_coeff, torusModeWeight_update_neg]
      have hupd : Function.update (Function.update k j (-k j)) j (-(-k j)) = k := by
        ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
      simp only [Function.update_self, Int.cast_neg, hupd]
      ring
    have hw_sum : Summable fun k : Fin d → ℤ ↦ (k j : ℝ) ^ 2 * torusModeWeight k ^ (-s) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (sq_nonneg _) (torusModeWeight_rpow_pos (-s) k).le)
        (fun k ↦ mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i : Fin d ↦ (k i : ℝ) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
          (torusModeWeight_rpow_pos (-s) k).le)
        (summable_freqSq_mul_torusModeWeight_neg_rpow hs)
    have hprod := tsum_coordFlip_invariant_mul_prod_sq
      (fun k : Fin d → ℤ ↦ (k j : ℝ) ^ 2 * torusModeWeight k ^ (-s))
      (fun k ↦ mul_nonneg (sq_nonneg _) (torusModeWeight_rpow_pos (-s) k).le) hw_sum
      (fun a k ↦ by
        rw [torusModeWeight_update_neg]
        congr 1; by_cases hja : j = a
        · subst hja; simp
        · simp [hja]) x Finset.univ
    have hprod_eq : ∀ k : Fin d → ℤ,
        (realTrigProd k x) ^ 2 = ∏ i ∈ Finset.univ, (realTrig1D (k i) (x i)) ^ 2 := fun k ↦ by
      rw [realTrigProd_def, Finset.prod_pow]
    rw [hnorm]
    simp_rw [hprod_eq]
    rw [hprod, Finset.card_univ, Fintype.card_fin, inv_pow]
  simp_rw [hj_eq, ← Finset.mul_sum]
  congr 1
  have hwj (j : Fin d) : Summable fun k : Fin d → ℤ ↦ (k j : ℝ) ^ 2 * torusModeWeight k ^ (-s) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (torusModeWeight_rpow_pos (-s) k).le)
      (fun k ↦ mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i : Fin d ↦ (k i : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        (torusModeWeight_rpow_pos (-s) k).le)
      (summable_freqSq_mul_torusModeWeight_neg_rpow hs)
  rw [← (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ (hwj j).hasSum).tsum_eq]
  refine tsum_congr fun k ↦ ?_; rw [Finset.sum_mul]

/-- Cube Fourier projection operator `P_K` acting directly on `e : TorusFracSobolev d (-s)`. -/
def cubeProjFrac {d : ℕ} {s : ℝ} (K : ℕ) (e : TorusFracSobolev d (-s)) (x : Torus2Pi d) : ℝ :=
  ∑ k ∈ cubeModes d K, e.coeff k * realTrigProd k x

/-- Definitional unfolding of `cubeProjFrac`. -/
theorem cubeProjFrac_def {d : ℕ} {s : ℝ} (K : ℕ) (e : TorusFracSobolev d (-s)) (x : Torus2Pi d) :
    cubeProjFrac K e x = ∑ k ∈ cubeModes d K, e.coeff k * realTrigProd k x := by rfl

/-- Linearity of `cubeProjFrac K` under subtraction. -/
theorem cubeProjFrac_sub {d : ℕ} {s : ℝ} (K : ℕ) (e₁ e₂ : TorusFracSobolev d (-s))
    (x : Torus2Pi d) :
    cubeProjFrac K (e₁ - e₂) x = cubeProjFrac K e₁ x - cubeProjFrac K e₂ x := by
  simp only [cubeProjFrac_def, TorusFracSobolev.sub_coeff, sub_mul, Finset.sum_sub_distrib]

/-- Compatibility of `cubeProjFrac` with `l2ToFracSobolev_neg - measureToFracSobolev`:
`cubeProjFrac K (l2ToFracSobolev_neg hs u - measureToFracSobolev hs μ) x` equals
`cubeProjFun K u x - cubeProjMeasure K μ x`. -/
theorem cubeProjFrac_l2_sub_measure {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (K : ℕ)
    {u : Torus2Pi d → ℝ} (hu : MemLp u 2 (torusMeasure d))
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (x : Torus2Pi d) :
    cubeProjFrac K (l2ToFracSobolev_neg hs hu - measureToFracSobolev hs μ) x =
      cubeProjFun K u x - cubeProjMeasure K μ x := by
  rw [cubeProjFrac_sub, cubeProjFrac_def, cubeProjFrac_def, cubeProjFun_def, cubeProjMeasure_def]
  simp only [l2ToFracSobolev_neg_coeff, measureToFracSobolev_coeff]

/-- **Spectral Bernstein bound** on `cubeProjFrac`:
`∫ (cubeProjFrac K e)^2 ≤ (1 + d * K^2)^s * ‖e‖^2` for `0 ≤ s` (`-s ≤ 0`). -/
theorem integral_cubeProjFrac_sq_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (K : ℕ)
    (e : TorusFracSobolev d (-s)) :
    ∫ x : Torus2Pi d, (cubeProjFrac K e x) ^ 2 ∂torusMeasure d ≤
      (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * ‖e‖ ^ 2 := by
  have hint_sq : ∫ x : Torus2Pi d, (cubeProjFrac K e x) ^ 2 ∂torusMeasure d =
      ∑ k ∈ cubeModes d K, (e.coeff k) ^ 2 := by
    have hpt : (fun x : Torus2Pi d ↦ (cubeProjFrac K e x) ^ 2) =
        fun x ↦ ∑ k ∈ cubeModes d K, ∑ l ∈ cubeModes d K,
          (e.coeff k * e.coeff l) * (realTrigProd k x * realTrigProd l x) := by
      ext x; rw [cubeProjFrac_def, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hint : ∀ k ∈ cubeModes d K, Integrable (fun x : Torus2Pi d ↦
        ∑ l ∈ cubeModes d K, (e.coeff k * e.coeff l) * (realTrigProd k x * realTrigProd l x))
        (torusMeasure d) := fun k _ ↦ by
      have hcont : Continuous fun x : Torus2Pi d ↦
          ∑ l ∈ cubeModes d K, (e.coeff k * e.coeff l) * (realTrigProd k x * realTrigProd l x) := by
        induction cubeModes d K using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert l t hlt ih =>
          simp_rw [Finset.sum_insert hlt]
          exact (continuous_const.mul ((continuous_realTrigProd k).mul
            (continuous_realTrigProd l))).add ih
      exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hpt, integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hint_l : ∀ l ∈ cubeModes d K, Integrable
        (fun x : Torus2Pi d ↦ (e.coeff k * e.coeff l) * (realTrigProd k x * realTrigProd l x))
        (torusMeasure d) := fun l _ ↦
      (continuous_const.mul ((continuous_realTrigProd k).mul
        (continuous_realTrigProd l))).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_finsetSum _ hint_l]
    have hterm : ∀ l ∈ cubeModes d K,
        ∫ x : Torus2Pi d, (e.coeff k * e.coeff l) * (realTrigProd k x * realTrigProd l x)
            ∂torusMeasure d = if l = k then (e.coeff k) ^ 2 else 0 := fun l _ ↦ by
      rw [integral_const_mul, integral_realTrigProd_mul]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, mul_one, sq]
      · simp only [hkl, Ne.symm hkl, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [hk, ↓reduceIte]
  rw [hint_sq]
  have hterm_le : ∀ k ∈ cubeModes d K,
      (e.coeff k) ^ 2 ≤
        (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * (torusModeWeight k ^ (-s) * (e.coeff k) ^ 2) := by
    intro k hk
    rw [mem_cubeModes_iff] at hk
    have hw_le : torusModeWeight k ≤ 1 + (d : ℝ) * (K : ℝ) ^ 2 := by
      rw [torusModeWeight_def]
      refine add_le_add_right ?_ 1
      calc ∑ j : Fin d, (k j : ℝ) ^ 2
          ≤ ∑ _j : Fin d, (K : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← sq_abs (k j : ℝ)]
            exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hk j) 2
        _ = (d : ℝ) * (K : ℝ) ^ 2 := by simp
    have hs_le : torusModeWeight k ^ s ≤ (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s :=
      Real.rpow_le_rpow (torusModeWeight_pos k).le hw_le hs
    calc (e.coeff k) ^ 2
        = (torusModeWeight k ^ s * torusModeWeight k ^ (-s)) * (e.coeff k) ^ 2 := by
          rw [← Real.rpow_add (torusModeWeight_pos k), add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * torusModeWeight k ^ (-s)) * (e.coeff k) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hs_le (torusModeWeight_rpow_pos (-s) k).le) (sq_nonneg _)
      _ = (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * (torusModeWeight k ^ (-s) * (e.coeff k) ^ 2) := by ring
  calc ∑ k ∈ cubeModes d K, (e.coeff k) ^ 2
      ≤ ∑ k ∈ cubeModes d K,
          (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * (torusModeWeight k ^ (-s) * (e.coeff k) ^ 2) :=
        Finset.sum_le_sum hterm_le
    _ = (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s *
          ∑ k ∈ cubeModes d K, torusModeWeight k ^ (-s) * (e.coeff k) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * ‖e‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
        rw [TorusFracSobolev.norm_sq_eq_tsum]
        exact e.summable_sq.sum_le_tsum (cubeModes d K) fun k _ ↦
          mul_nonneg (torusModeWeight_rpow_pos (-s) k).le (sq_nonneg _)

end EmbeddingsAndTruncation

end Papers.arxiv_2510_27615
