module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.SimilarityRobinParametric
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# Section 3 (Part 2c): Remark 3.4 Local PDE `(13a)` and `(13c)` (`arXiv:2501.08746`)

Formalizes the local inverse-function PDE verification for `(13a)` and boundary condition `(13c)`
in Remark 3.4 (`main.tex:785-789`) under standard Lean axioms on top of
`SimilarityRobinParametric`:
1. `remark_3_4_parametric_P4Star_pde_local_with_zero` and
   `remark_3_4_parametric_P4Star_pde_local`: local triangular inverse construction and `(13a)` PDE
   verification for `(parametricThetaFromW, parametricYFromW)`.
2. `remark_3_4_parametric_P4Star_bc1`: boundary condition `(13c)` at `Y₁(t)`.
-/

public section

noncomputable section

open Filter Set Real TauCeti.Real
open scoped Topology

namespace Papers.arxiv_2501_08746

private theorem neg_sq_similarityEta (z : ℝ) {t : ℝ} (ht : 0 < t) :
    -(z / (2 * Real.sqrt t)) ^ 2 = -z ^ 2 / (4 * t) := by
  rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; ring

private theorem robinNeumann_denom_pos {γ h₀ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀) :
    0 < Real.sqrt Real.pi * erf γ + 2 * h₀ * ε := by
  have := erf_pos hγ; have := Real.sqrt_pos.mpr Real.pi_pos; positivity

private theorem robinNeumann_denom_ne_zero {γ h₀ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀) :
    Real.sqrt Real.pi * erf γ + 2 * h₀ * ε ≠ 0 :=
  (robinNeumann_denom_pos hγ hε hh₀).ne'

private theorem robinNeumannSimilarityW_boundary_vals
    {L₀ h₀ v₀ w_m₀ ε γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    robinNeumannSimilarityW v₀ h₀ L₀ ε γ (robinNeumannSimilarityS γ t) t = 2 * w_m₀ * Real.sqrt t ∧
      partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) (robinNeumannSimilarityS γ t) t =
        -L₀ * γ ∧
      partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) (robinNeumannSimilarityS γ t) t =
        (L₀ * γ ^ 2 + w_m₀) / Real.sqrt t := by
  have hden := robinNeumann_denom_ne_zero hγ hε hh₀
  obtain ⟨_, _, hT'γ, hTγ, _⟩ := isRobinNeumannSimilarityODESolution_iff.mp
    ((theorem_3_3_robinNeumann_ode_iff hγ hden).mpr ⟨rfl, rfl, htrans⟩)
  have harg : robinNeumannSimilarityS γ t / (2 * Real.sqrt t) = γ := by
    simpa [similarityEta_apply] using similarityEta_at_robinNeumann_boundary γ ht
  refine ⟨by rw [robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ _ ht,
      similarityEta_at_robinNeumann_boundary γ ht, hTγ]; ring,
    by rw [robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ _ ht, harg]
       rw [deriv_similarityFuncT] at hT'γ; exact hT'γ, ?_⟩
  rw [robinNeumannSimilarityW_partialSpace2 v₀ h₀ L₀ ε γ _ ht,
    show -(robinNeumannSimilarityS γ t) ^ 2 / (4 * t) = -γ ^ 2 by
      rw [robinNeumannSimilarityS_apply, mul_pow, mul_pow, Real.sq_sqrt ht.le]
      field_simp [ht.ne']; ring,
    div_mul_eq_mul_div, robinNeumannCoeffC_apply, div_mul_eq_mul_div]
  rw [robinNeumannGammaG_apply, robinNeumannGammaF_apply] at htrans
  congr 1; rw [div_eq_iff hden]; linarith

private theorem robinNeumann_parametricY1_val {σ m L₀ v₀ h₀ w_m₀ ε γ t : ℝ}
    (hσ : σ ≠ 0) (hm : m ≠ 0) (hwm₀ : 0 < w_m₀) (ht : 0 < t)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    parametricY1FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) (robinNeumannSimilarityS γ) t =
      (1 / m) * Real.log (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) := by
  obtain ⟨hws, hwzs, _⟩ := robinNeumannSimilarityW_boundary_vals ht hγ hε hh₀ htrans
  apply mul_left_cancel₀ hm
  rw [parametricY1FromW_apply, parametricYFromW_apply, hws, hwzs]
  simp only [one_div, mul_inv_cancel_left₀ hm]
  congr 1; field_simp [hσ, hwm₀.ne', (Real.sqrt_pos.mpr ht).ne']; ring

/-! #### Local `(13a)` and `(13c)` Verification -/

private def rnW1 (C D z t : ℝ) : ℝ := C * Real.sqrt Real.pi * erf (similarityEta z t) + D
private def rnW2 (C z t : ℝ) : ℝ := (C / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t))
private def rnW3 (C z t : ℝ) : ℝ :=
  -(C * z / (2 * t * Real.sqrt t)) * Real.exp (-z ^ 2 / (4 * t))
private def rnW4 (C z t : ℝ) : ℝ :=
  C * (z ^ 2 / (4 * t ^ 2 * Real.sqrt t) - 1 / (2 * t * Real.sqrt t)) * Real.exp (-z ^ 2 / (4 * t))
private def rnD (w : ℝ → ℝ → ℝ) (C D z t : ℝ) : ℝ := rnW2 C z t * w z t - (rnW1 C D z t) ^ 2
private def rnN (σ m C D : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  m * rnW1 C D z t * w z t - (σ / 2) * (w z t) ^ 2
private def rnDz (w : ℝ → ℝ → ℝ) (C D z t : ℝ) : ℝ :=
  rnW3 C z t * w z t - rnW1 C D z t * rnW2 C z t
private def rnDzz (w : ℝ → ℝ → ℝ) (C z t : ℝ) : ℝ := rnW4 C z t * w z t - (rnW2 C z t) ^ 2
private def rnDt (w : ℝ → ℝ → ℝ) (C D z t : ℝ) : ℝ :=
  rnW4 C z t * w z t + (rnW2 C z t) ^ 2 - 2 * rnW1 C D z t * rnW3 C z t
private def rnNz (σ m C D : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  m * (rnW2 C z t * w z t + (rnW1 C D z t) ^ 2) - σ * w z t * rnW1 C D z t
private def rnNzz (σ m C D : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  m * (rnW3 C z t * w z t + 3 * rnW1 C D z t * rnW2 C z t) -
    σ * (rnW2 C z t * w z t + (rnW1 C D z t) ^ 2)
private def rnNt (σ m C D : ℝ) (w : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  m * (rnW3 C z t * w z t + rnW1 C D z t * rnW2 C z t) - σ * w z t * rnW2 C z t

private theorem rnW1_eq (v₀ h₀ L₀ ε γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    rnW1 (robinNeumannCoeffC v₀ h₀ L₀ ε γ) (robinNeumannCoeffD v₀ h₀ L₀ ε γ) z t =
      partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t := by
  rw [robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ z ht, rnW1, similarityEta_apply]

private theorem rnW2_eq (v₀ h₀ L₀ ε γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    rnW2 (robinNeumannCoeffC v₀ h₀ L₀ ε γ) z t =
      partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t := by
  rw [robinNeumannSimilarityW_partialSpace2 v₀ h₀ L₀ ε γ z ht, rnW2]

private theorem hasStrictFDerivAt_div_comp {f g : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ →L[ℝ] ℝ}
    {p : ℝ × ℝ} (hf : HasStrictFDerivAt f f' p) (hg : HasStrictFDerivAt g g' p) (hp : g p ≠ 0) :
    HasStrictFDerivAt (fun q ↦ f q / g q) ((g p)⁻¹ • f' - (f p / g p ^ 2) • g') p := by
  convert hf.mul ((hasStrictDerivAt_inv hp).comp_hasStrictFDerivAt p hg) using 1
  · ext q; exact div_eq_mul_inv (f q) (g q)
  · apply ContinuousLinearMap.ext; intro v; simp [sub_apply, add_apply, smul_apply,
    smul_eq_mul]; ring

private theorem hasStrictFDerivAt_rnEta {z t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (fun p : ℝ × ℝ ↦ similarityEta p.1 p.2) L (z, t) ∧
      L (1, 0) = 1 / (2 * Real.sqrt t) ∧ L (0, 1) = -z / (4 * t * Real.sqrt t) := by
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2s := ((Real.hasStrictDerivAt_sqrt ht.ne').const_mul 2).comp_hasStrictFDerivAt (z, t)
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hdiv := (hasStrictFDerivAt_div_comp (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    h2s (mul_ne_zero two_ne_zero hsqrt_ne)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ (similarityEta_apply p.1 p.2).symm)
  refine ⟨_, hdiv, by simp [smul_eq_mul], ?_⟩
  simp [smul_eq_mul]; field_simp [hsqrt_ne]; rw [Real.sq_sqrt ht.le]; ring

private theorem hasStrictFDerivAt_rnW (v₀ h₀ L₀ ε γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasStrictFDerivAt (Function.uncurry (robinNeumannSimilarityW v₀ h₀ L₀ ε γ)) L (z, t) ∧
      L (1, 0) = rnW1 C D z t ∧ L (0, 1) = rnW2 C z t := by
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  obtain ⟨Lη, hη, hηz, hηt⟩ := hasStrictFDerivAt_rnEta (z := z) ht
  have hT_d := hasStrictDerivAt_similarityFuncT C D (similarityEta z t)
  have h2s := ((Real.hasStrictDerivAt_sqrt ht.ne').const_mul 2).comp_hasStrictFDerivAt (z, t)
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hev : (fun p : ℝ × ℝ ↦ 2 * Real.sqrt p.2 * similarityFuncT C D (similarityEta p.1 p.2))
      =ᶠ[𝓝 (z, t)] Function.uncurry (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with p hp
    exact (robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ p.1 hp).symm
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ⟨_, (h2s.mul (hT_d.comp_hasStrictFDerivAt (z, t) hη)).congr_of_eventuallyEq hev, ?_, ?_⟩
  · simp [add_apply, smul_apply, smul_eq_mul, hηz, rnW1, C, D]; field_simp [hsqrt_ne]
  · simp [add_apply, smul_apply, smul_eq_mul, hηt, rnW2, similarityEta_apply,
      similarityFuncT_apply, similarityBasisPhi_apply, neg_sq_similarityEta z ht]
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt ht.le]; ring

private theorem hasStrictFDerivAt_rnW1 (C D z : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (Function.uncurry (rnW1 C D)) L (z, t) ∧
      L (1, 0) = rnW2 C z t ∧ L (0, 1) = rnW3 C z t := by
  obtain ⟨Lη, hη, hηz, hηt⟩ := hasStrictFDerivAt_rnEta (z := z) ht
  have hmain := (((hasStrictDerivAt_erf (similarityEta z t)).comp_hasStrictFDerivAt (z, t)
    hη).const_mul (C * Real.sqrt Real.pi)).add (hasStrictFDerivAt_const D (z, t))
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ⟨_, hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl), ?_, ?_⟩
  · simp [smul_apply, smul_eq_mul, hηz, rnW2, similarityEta_apply, neg_sq_similarityEta z ht]
    field_simp [hpi, hrt]
  · simp [smul_apply, smul_eq_mul, hηt, rnW3, similarityEta_apply, neg_sq_similarityEta z ht]
    field_simp [hpi, hrt]; ring

private theorem hasStrictFDerivAt_rnW2 (C z : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (Function.uncurry (rnW2 C)) L (z, t) ∧
      L (1, 0) = rnW3 C z t ∧ L (0, 1) = rnW4 C z t := by
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hcoeff := hasStrictFDerivAt_div_comp (hasStrictFDerivAt_const C (z, t))
    ((Real.hasStrictDerivAt_sqrt ht.ne').comp_hasStrictFDerivAt (z, t)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))) hrt
  have hnum : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ -p.1 ^ 2)
      ((-(2 * z)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (z, t) := by
    convert ((hasStrictDerivAt_pow 2 z).comp_hasStrictFDerivAt (z, t)
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).neg using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro v; simp [smul_apply, smul_eq_mul]
  have hexp := (Real.hasStrictDerivAt_exp (-z ^ 2 / (4 * t))).comp_hasStrictFDerivAt (z, t)
    (hasStrictFDerivAt_div_comp hnum
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 4) (by linarith))
  refine ⟨_, hcoeff.mul hexp, ?_, ?_⟩
  · simp [sub_apply, add_apply, smul_apply, smul_eq_mul, rnW3]; field_simp [hrt, ht.ne']; ring
  · simp [sub_apply, add_apply, smul_apply, smul_eq_mul, rnW4]
    field_simp [hrt, ht.ne']; rw [Real.sq_sqrt ht.le]; ring

private theorem hasDerivAt_rnW3_space (C z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ rnW3 C ξ t) (rnW4 C z t) z := by
  have h1 : HasDerivAt (fun ξ ↦ -(C * ξ / (2 * t * Real.sqrt t)))
      (-(C / (2 * t * Real.sqrt t))) z := by
    convert (((hasDerivAt_id' z).const_mul C).div_const (2 * t * Real.sqrt t)).neg using 1; ring
  have harg : HasDerivAt (fun ξ ↦ -ξ ^ 2 / (4 * t)) (-2 * z / (4 * t)) z := by
    convert ((hasDerivAt_pow 2 z).neg).div_const (4 * t) using 1; ring
  convert h1.mul harg.exp using 1
  · ext ξ; simp only [Pi.mul_apply, rnW3]
  · dsimp only [rnW4]; field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']; ring

private theorem hasStrictFDerivAt_parametricY_of_rnW
    {σ m v₀ h₀ L₀ ε γ z t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (ht : 0 < t)
    (hw_ne : robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t ≠ 0)
    (hdom : 0 < 1 - 2 * m * rnW1 (robinNeumannCoeffC v₀ h₀ L₀ ε γ)
        (robinNeumannCoeffD v₀ h₀ L₀ ε γ) z t /
      (σ * robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t)) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasStrictFDerivAt (Function.uncurry (parametricYFromW σ m w)) L (z, t) ∧
      L (1, 0) = rnD w C D z t / rnN σ m C D w z t ∧
      L (0, 1) = rnDz w C D z t / rnN σ m C D w z t := by
  let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  obtain ⟨Lw, hw_fd, hw_z, hw_t⟩ := hasStrictFDerivAt_rnW v₀ h₀ L₀ ε γ z ht
  obtain ⟨Lw1, hw1_fd, hw1_z, hw1_t⟩ := hasStrictFDerivAt_rnW1 C D z ht
  have hw1_fd' : HasStrictFDerivAt (Function.uncurry (partialSpace w)) Lw1 (z, t) :=
    hw1_fd.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨{p | 0 < p.2},
      (isOpen_lt continuous_const continuous_snd).mem_nhds ht,
        fun p hp ↦ rnW1_eq v₀ h₀ L₀ ε γ p.1 hp⟩)
  have harg := (hasStrictFDerivAt_const (1 : ℝ) (z, t)).sub (hasStrictFDerivAt_div_comp
    (hw1_fd'.const_mul (2 * m)) (hw_fd.const_mul σ) (mul_ne_zero hσ hw_ne))
  have hdom' : 1 - 2 * m * partialSpace w z t / (σ * w z t) =
      -2 * rnN σ m C D w z t / (σ * (w z t) ^ 2) := by
    rw [← rnW1_eq v₀ h₀ L₀ ε γ z ht]; dsimp only [rnN, C, D, w]; field_simp [hσ, hw_ne]; ring
  have hN_ne : rnN σ m C D w z t ≠ 0 := by
    rw [show rnN σ m C D w z t = -(σ / 2) * (w z t) ^ 2 * (1 - 2 * m * rnW1 C D z t /
        (σ * w z t)) by dsimp only [rnN, w]; field_simp [hσ, hw_ne]; ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hσ two_ne_zero))
      (pow_ne_zero 2 hw_ne)) hdom.ne'
  have hlog_pos : 0 < ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - fun q ↦
      2 * m * Function.uncurry (partialSpace w) q / (σ * Function.uncurry w q)) (z, t) := by
    change 0 < 1 - 2 * m * partialSpace w z t / (σ * w z t); rwa [← rnW1_eq v₀ h₀ L₀ ε γ z ht]
  have hY_eq : Function.uncurry (parametricYFromW σ m w) = fun p ↦ (1 / m) * (Real.log ∘
      ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - fun q ↦
        2 * m * Function.uncurry (partialSpace w) q / (σ * Function.uncurry w q))) p := by
    ext ⟨ξ, τ⟩; exact parametricYFromW_apply σ m w ξ τ
  refine ⟨_, by
    rw [hY_eq]
    exact ((Real.hasStrictDerivAt_log_of_pos hlog_pos).comp_hasStrictFDerivAt
      (z, t) harg).const_mul (1 / m), ?_, ?_⟩
  · simp only [one_div, Pi.sub_apply, Function.uncurry_apply_pair, hdom', neg_mul, inv_div,
      mul_inv_rev, zero_sub, neg_sub, smul_apply, sub_apply, hw_z, smul_eq_mul, hw1_z]
    dsimp only [rnD, rnN, C, D, w]; rw [rnW1_eq v₀ h₀ L₀ ε γ z ht]
    field_simp [hσ, hm, hw_ne, hN_ne]; ring
  · simp only [one_div, Pi.sub_apply, Function.uncurry_apply_pair, hdom', neg_mul, inv_div,
      mul_inv_rev, zero_sub, neg_sub, smul_apply, sub_apply, hw_t, smul_eq_mul, hw1_t]
    dsimp only [rnDz, rnN, C, D, w]; rw [rnW1_eq v₀ h₀ L₀ ε γ z ht]
    field_simp [hσ, hm, hw_ne, hN_ne]; ring

private def rnTriEquiv (a b : ℝ) (ha : a ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (((1 / a) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-b / a) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun ⟨_, _⟩ ↦ by ext <;> simp [smul_eq_mul]; field_simp [ha]; ring)
    (fun ⟨_, _⟩ ↦ by ext <;> simp [smul_eq_mul]; field_simp [ha]; ring)

private theorem rnTriEquiv_eq {L : ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ} (ha : a ≠ 0)
    (h1 : L (1, 0) = a) (h2 : L (0, 1) = b) :
    (rnTriEquiv a b ha : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  apply ContinuousLinearMap.ext; rintro ⟨dz, dt⟩
  have hLeval : L (dz, dt) = a * dz + b * dt := by
    rw [show (dz, dt) = dz • ((1 : ℝ), (0 : ℝ)) + dt • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      L.map_add, L.map_smul, L.map_smul, h1, h2, smul_eq_mul, smul_eq_mul]; ring
  ext <;> simp [rnTriEquiv, hLeval, smul_eq_mul]

private theorem hasStrictFDerivAt_rnDN (σ m v₀ h₀ L₀ ε γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    ∃ (LD LN : ℝ × ℝ →L[ℝ] ℝ),
      HasStrictFDerivAt (Function.uncurry (rnD w C D)) LD (z, t) ∧
      LD (1, 0) = rnDz w C D z t ∧ LD (0, 1) = rnDt w C D z t ∧
      HasStrictFDerivAt (Function.uncurry (rnN σ m C D w)) LN (z, t) ∧
      LN (1, 0) = rnNz σ m C D w z t ∧ LN (0, 1) = rnNt σ m C D w z t := by
  let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  obtain ⟨_, hw_fd, hw_z, hw_t⟩ := hasStrictFDerivAt_rnW v₀ h₀ L₀ ε γ z ht
  obtain ⟨_, hw1_fd, hw1_z, hw1_t⟩ := hasStrictFDerivAt_rnW1 C D z ht
  obtain ⟨_, hw2_fd, hw2_z, hw2_t⟩ := hasStrictFDerivAt_rnW2 C z ht
  refine ⟨_, _,
    ((hw2_fd.mul hw_fd).sub ((hasStrictDerivAt_pow 2 (rnW1 C D z t)).comp_hasStrictFDerivAt
      (z, t) hw1_fd)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl),
    by simp [sub_apply, add_apply, smul_apply, smul_eq_mul, hw_z, hw1_z, hw2_z, rnDz]; ring,
    by simp [sub_apply, add_apply, smul_apply, smul_eq_mul, hw_t, hw1_t, hw2_t, rnDt]; ring,
    (((hw1_fd.const_mul m).mul hw_fd).sub (((hasStrictDerivAt_pow 2 (w z t)).comp_hasStrictFDerivAt
      (z, t) hw_fd).const_mul (σ / 2))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
        by simp only [C, D, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Function.uncurry,
          rnN]),
    by simp [sub_apply, add_apply, smul_apply, smul_eq_mul, hw_z, hw1_z, rnNz]; ring,
    by simp [sub_apply, add_apply, smul_apply, smul_eq_mul, hw_t, hw1_t, rnNt]; ring⟩

private theorem hasDerivAt_rnDN_space (σ m v₀ h₀ L₀ ε γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    HasDerivAt (fun ξ ↦ rnD w C D ξ t) (rnDz w C D z t) z ∧
      HasDerivAt (fun ξ ↦ rnDz w C D ξ t) (rnDzz w C z t) z ∧
      HasDerivAt (fun ξ ↦ rnN σ m C D w ξ t) (rnNz σ m C D w z t) z ∧
      HasDerivAt (fun ξ ↦ rnNz σ m C D w ξ t) (rnNzz σ m C D w z t) z := by
  let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  obtain ⟨_, _, hD_fd, hDz1, _, hN_fd, hNz1, _⟩ := hasStrictFDerivAt_rnDN σ m v₀ h₀ L₀ ε γ z ht
  obtain ⟨_, hw_fd, hw_z, _⟩ := hasStrictFDerivAt_rnW v₀ h₀ L₀ ε γ z ht
  obtain ⟨_, hw1_fd, hw1_z, _⟩ := hasStrictFDerivAt_rnW1 C D z ht
  obtain ⟨_, hw2_fd, hw2_z, _⟩ := hasStrictFDerivAt_rnW2 C z ht
  have hd {f : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {a : ℝ}
      (hf : HasStrictFDerivAt (Function.uncurry f) L (z, t)) (ha : L (1, 0) = a) :
      HasDerivAt (fun ξ ↦ f ξ t) a z := by
    have hc := hf.hasFDerivAt.comp_hasDerivAt z
      (HasDerivAt.prodMk (hasDerivAt_id' z) (hasDerivAt_const z t))
    exact hc.congr_deriv (by simpa [Function.comp_def, Function.uncurry] using ha)
  have hw_d := hd hw_fd hw_z; have hw1_d := hd hw1_fd hw1_z; have hw2_d := hd hw2_fd hw2_z
  refine ⟨hd hD_fd hDz1, ?_, hd hN_fd hNz1, ?_⟩
  · convert ((hasDerivAt_rnW3_space C z ht).mul hw_d).sub (hw1_d.mul hw2_d) using 1
    · ext ξ; simp only [C, D, Pi.sub_apply, Pi.mul_apply, rnDz]
    · dsimp only [rnDzz]; ring
  · convert (((hw2_d.mul hw_d).add (hw1_d.pow 2)).const_mul m).sub
      ((hw_d.mul hw1_d).const_mul σ) using 1
    · ext ξ; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, rnNz]; ring
    · dsimp only [rnNzz]; ring

private theorem rn_pde13a_algebra {σ m w w1 w2 w3 w4 : ℝ} (hσ : σ ≠ 0) (hw : w ≠ 0)
    (hD : w2 * w - w1 ^ 2 ≠ 0) (hN : m * w1 * w - (σ / 2) * w ^ 2 ≠ 0) :
    let D := w2 * w - w1 ^ 2; let N := m * w1 * w - (σ / 2) * w ^ 2
    let Dz := w3 * w - w1 * w2; let Dzz := w4 * w - w2 ^ 2
    let Dt := w4 * w + w2 ^ 2 - 2 * w1 * w3; let Nz := m * (w2 * w + w1 ^ 2) - σ * w * w1
    let Nzz := m * (w3 * w + 3 * w1 * w2) - σ * (w2 * w + w1 ^ 2)
    let Nt := m * (w3 * w + w1 * w2) - σ * w * w2
    ((Nz * (-Dz / D) + Nt) * D - N * (Dz * (-Dz / D) + Dt)) / D ^ 2 =
      -(((Dzz * D - Dz ^ 2) / D ^ 2 - (Nzz * N - Nz ^ 2) / N ^ 2) * (N / D)) -
        m * (Dz / D - Nz / N) + σ * (-2 * N / (σ * w ^ 2)) := by
  intro D N Dz Dzz Dt Nz Nzz Nt
  have hD' : D ≠ 0 := hD; have hN' : N ≠ 0 := hN
  field_simp [hσ, hw, hD', hN']; dsimp only [D, N, Dz, Dzz, Dt, Nz, Nzz, Nt]; ring

private def rnPdeDomain (σ m v₀ h₀ L₀ ε γ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ robinNeumannSimilarityW v₀ h₀ L₀ ε γ p.1 p.2 ≠ 0 ∧
    0 < 1 - 2 * m * rnW1 (robinNeumannCoeffC v₀ h₀ L₀ ε γ)
        (robinNeumannCoeffD v₀ h₀ L₀ ε γ) p.1 p.2 /
      (σ * robinNeumannSimilarityW v₀ h₀ L₀ ε γ p.1 p.2) ∧
    rnD (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) (robinNeumannCoeffC v₀ h₀ L₀ ε γ)
      (robinNeumannCoeffD v₀ h₀ L₀ ε γ) p.1 p.2 ≠ 0}

private theorem isOpen_rn_pde_domain (σ m v₀ h₀ L₀ ε γ : ℝ) (hσ : σ ≠ 0) :
    IsOpen (rnPdeDomain σ m v₀ h₀ L₀ ε γ) := by
  let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  let S := {p : ℝ × ℝ | (0 : ℝ) < p.2}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_snd
  have hw_c : ContinuousOn (Function.uncurry w) S := hS.continuousOn_iff.mpr fun ⟨z, t⟩ ht ↦
    (hasStrictFDerivAt_rnW v₀ h₀ L₀ ε γ z ht).choose_spec.1.continuousAt
  have hw1_c : ContinuousOn (Function.uncurry (rnW1 C D)) S := hS.continuousOn_iff.mpr
    fun ⟨z, t⟩ ht ↦ (hasStrictFDerivAt_rnW1 C D z ht).choose_spec.1.continuousAt
  have hw2_c : ContinuousOn (Function.uncurry (rnW2 C)) S := hS.continuousOn_iff.mpr
    fun ⟨z, t⟩ ht ↦ (hasStrictFDerivAt_rnW2 C z ht).choose_spec.1.continuousAt
  let U₁ := S ∩ (Function.uncurry w) ⁻¹' {x | x ≠ 0}
  let f : ℝ × ℝ → ℝ := fun p ↦ 1 - 2 * m * rnW1 C D p.1 p.2 / (σ * w p.1 p.2)
  have hf_c : ContinuousOn f U₁ := (continuousOn_const (c := (1 : ℝ))).sub
    (((hw1_c.mono inter_subset_left).const_mul (2 * m)).div
      ((hw_c.mono inter_subset_left).const_mul σ) fun _ hp ↦ mul_ne_zero hσ hp.2)
  have hD_c : ContinuousOn (Function.uncurry (rnD w C D)) (U₁ ∩ f ⁻¹' Ioi 0) :=
    ((hw2_c.mono (inter_subset_left.trans inter_subset_left)).mul
      (hw_c.mono (inter_subset_left.trans inter_subset_left))).sub
      ((hw1_c.mono (inter_subset_left.trans inter_subset_left)).pow 2)
  rw [show rnPdeDomain σ m v₀ h₀ L₀ ε γ =
      (U₁ ∩ f ⁻¹' Ioi 0) ∩ (Function.uncurry (rnD w C D)) ⁻¹' {x | x ≠ 0} by
    ext p; simp only [rnPdeDomain, S, U₁, f, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi,
      Function.uncurry, w, C, D]; tauto]
  exact hD_c.isOpen_inter_preimage
    (hf_c.isOpen_inter_preimage (hw_c.isOpen_inter_preimage hS isOpen_ne) isOpen_Ioi) isOpen_ne

private theorem rn_pde_U_props {σ m v₀ h₀ L₀ ε γ z t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0)
    (hU_mem : (z, t) ∈ rnPdeDomain σ m v₀ h₀ L₀ ε γ) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    let Dm := rnD w C D; let Nm := rnN σ m C D w
    Nm z t ≠ 0 ∧ parametricThetaFromW σ m w z t = Nm z t / Dm z t ∧
      parametricThetaFromW σ m w z t ≠ 0 ∧
      Real.exp (m * parametricYFromW σ m w z t) = -2 * Nm z t / (σ * (w z t) ^ 2) := by
  intro w C D Dm Nm
  have ht : 0 < t := hU_mem.1; have hDn : Dm z t ≠ 0 := hU_mem.2.2.2
  have hwn : w z t ≠ 0 := hU_mem.2.1
  have hdm : 0 < 1 - 2 * m * rnW1 C D z t / (σ * w z t) := hU_mem.2.2.1
  have hN_ne : Nm z t ≠ 0 := by
    rw [show Nm z t = -(σ / 2) * (w z t) ^ 2 * (1 - 2 * m * rnW1 C D z t / (σ * w z t)) by
      dsimp only [Nm, rnN]; field_simp [hσ, hwn]; ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hσ two_ne_zero))
      (pow_ne_zero 2 hwn)) hdm.ne'
  have hθ_eq : parametricThetaFromW σ m w z t = Nm z t / Dm z t := by
    rw [parametricThetaFromW_apply]; dsimp only [Nm, Dm, rnN, rnD]
    rw [rnW1_eq v₀ h₀ L₀ ε γ z ht, rnW2_eq v₀ h₀ L₀ ε γ z ht]
  refine ⟨hN_ne, hθ_eq, by rw [hθ_eq]; exact div_ne_zero hN_ne hDn, ?_⟩
  rw [parametricYFromW_apply, ← mul_assoc, mul_one_div_cancel hm, one_mul,
    ← rnW1_eq v₀ h₀ L₀ ε γ z ht, Real.exp_log hdm]
  dsimp only [Nm, rnN]; field_simp [hσ, hwn]; ring

private theorem rn_pde_inv_derivs {σ m v₀ h₀ L₀ ε γ η τ : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hF_coe : (e : ℝ × ℝ → ℝ × ℝ) = fun p ↦
      (parametricYFromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) p.1 p.2, p.2))
    (he_snd : ∀ q ∈ e.target, e.symm q = ((e.symm (q.1, q.2)).1, q.2))
    (hq_t : (η, τ) ∈ e.target) (hq_U : e.symm (η, τ) ∈ rnPdeDomain σ m v₀ h₀ L₀ ε γ) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
    let Dm := rnD w C D; let Nm := rnN σ m C D w; let Dz := rnDz w C D
    let ψ : ℝ → ℝ → ℝ := fun a b ↦ (e.symm (a, b)).1
    HasDerivAt (fun ξ ↦ ψ ξ τ) (Nm (ψ η τ) τ / Dm (ψ η τ) τ) η ∧
      HasDerivAt (fun τ' ↦ ψ η τ') (-Dz (ψ η τ) τ / Dm (ψ η τ) τ) τ := by
  intro w C D Dm Nm Dz ψ
  set z := ψ η τ
  have hz_U : (z, τ) ∈ rnPdeDomain σ m v₀ h₀ L₀ ε γ := by
    rw [← he_snd (η, τ) hq_t]; exact hq_U
  have hτ_pos : 0 < τ := hz_U.1; have hz_w : w z τ ≠ 0 := hz_U.2.1
  have hz_dm : 0 < 1 - 2 * m * rnW1 C D z τ / (σ * w z τ) := hz_U.2.2.1
  have hN_ne := (rn_pde_U_props hσ hm hz_U).1; have hD_ne : Dm z τ ≠ 0 := hz_U.2.2.2
  obtain ⟨_, hy_fd, hy_z, hy_t⟩ := hasStrictFDerivAt_parametricY_of_rnW hσ hm hτ_pos hz_w hz_dm
  have hr := e.right_inv hq_t; rw [hF_coe, he_snd (η, τ) hq_t] at hr
  have hy_at : parametricYFromW σ m w z τ = η := congrArg Prod.fst hr
  have hψ_c : ContinuousAt (Function.uncurry ψ) (η, τ) := continuousAt_fst.comp
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hq_t))
  have hev_inv : ∀ᶠ q : ℝ × ℝ in 𝓝 (η, τ), parametricYFromW σ m w (ψ q.1 q.2) q.2 = q.1 := by
    filter_upwards [e.open_target.mem_nhds hq_t] with q hq
    have hrq := e.right_inv hq; rw [hF_coe, he_snd q hq] at hrq; exact congrArg Prod.fst hrq
  rw [← hy_at] at hψ_c hev_inv
  have hinv₀ : ψ (parametricYFromW σ m w z τ) τ = z := by rw [hy_at]
  have hz_ne : Dm z τ / Nm z τ ≠ 0 := div_ne_zero hD_ne hN_ne
  have hd_x := hasDerivAt_triangular_inv_space hy_fd hy_z hy_t hz_ne hinv₀ hψ_c hev_inv
  have hd_t := hasDerivAt_triangular_inv_time hy_fd hy_z hy_t hz_ne hinv₀ hψ_c hev_inv
  rw [hy_at] at hd_x hd_t
  exact ⟨hd_x.congr_deriv (by
      change 1 / (Dm z τ / Nm z τ) = Nm z τ / Dm z τ; exact one_div_div _ _),
    hd_t.congr_deriv (by
      change -(Dz z τ / Nm z τ) / (Dm z τ / Nm z τ) = -Dz z τ / Dm z τ
      rw [← neg_div, div_div_div_cancel_right₀ hN_ne])⟩

private theorem rn_pde_point_eq {σ m v₀ h₀ L₀ ε γ y' t' : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hF_coe : (e : ℝ × ℝ → ℝ × ℝ) = fun p ↦
      (parametricYFromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) p.1 p.2, p.2))
    (he_snd : ∀ q ∈ e.target, e.symm q = ((e.symm (q.1, q.2)).1, q.2))
    (V : Set (ℝ × ℝ)) (hV_open : IsOpen V)
    (hV_sub : ∀ q ∈ V, q ∈ e.target ∧ e.symm q ∈ rnPdeDomain σ m v₀ h₀ L₀ ε γ)
    (hV' : (y', t') ∈ V) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
    let θ : ℝ → ℝ → ℝ := fun η τ ↦ parametricThetaFromW σ m w (e.symm (η, τ)).1 τ
    partialTime θ y' t' =
      -partialSpace2 (fun η τ ↦ (θ η τ)⁻¹) y' t' -
        m * partialSpace (fun η τ ↦ (θ η τ)⁻¹) y' t' + σ * Real.exp (m * y') := by
  intro w θ
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  let Dm := rnD w C D; let Nm := rnN σ m C D w
  let Dz := rnDz w C D; let Nz := rnNz σ m C D w
  let ψ : ℝ → ℝ → ℝ := fun a b ↦ (e.symm (a, b)).1
  have hU_open : IsOpen (rnPdeDomain σ m v₀ h₀ L₀ ε γ) :=
    isOpen_rn_pde_domain σ m v₀ h₀ L₀ ε γ hσ
  have h_inv_y_eq : ∀ η, (η, t') ∈ V →
      partialSpace (fun ξ τ ↦ (θ ξ τ)⁻¹) η t' =
        Dz (ψ η t') t' / Dm (ψ η t') t' - Nz (ψ η t') t' / Nm (ψ η t') t' := fun η hηV ↦ by
    set z := ψ η t'
    have hz_U : (z, t') ∈ rnPdeDomain σ m v₀ h₀ L₀ ε γ := by
      rw [← he_snd (η, t') (hV_sub _ hηV).1]; exact (hV_sub _ hηV).2
    obtain ⟨hD_d, _, hN_d, _⟩ := hasDerivAt_rnDN_space σ m v₀ h₀ L₀ ε γ z hz_U.1
    have hN_ne := (rn_pde_U_props hσ hm hz_U).1; have hD_ne : Dm z t' ≠ 0 := hz_U.2.2.2
    have hU_z : (fun ξ ↦ Dm ξ t' / Nm ξ t') =ᶠ[𝓝 z]
        fun ξ ↦ (parametricThetaFromW σ m w ξ t')⁻¹ := by
      filter_upwards [(hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hz_U]
        with ξ hξ
      have hξ' : (ξ, t') ∈ rnPdeDomain σ m v₀ h₀ L₀ ε γ := hξ
      rw [(rn_pde_U_props hσ hm hξ').2.1, inv_div]
    have hdx := (rn_pde_inv_derivs hσ hm e hF_coe he_snd (hV_sub _ hηV).1 (hV_sub _ hηV).2).1
    have hcomp := (((hD_d.fun_div hN_d hN_ne).congr_of_eventuallyEq hU_z.symm).comp η hdx).deriv
    change deriv (fun ξ ↦ (parametricThetaFromW σ m w (ψ ξ t') t')⁻¹) η = _ at hcomp
    rw [partialSpace_apply]; change deriv (fun ξ ↦ (parametricThetaFromW σ m w (ψ ξ t') t')⁻¹)
      η = _; rw [hcomp]; dsimp only [Dm, Nm, Dz, Nz, z, ψ, w, C, D] at hN_ne hD_ne ⊢
    field_simp [hN_ne, hD_ne]
  set z := ψ y' t'
  have hz_U : (z, t') ∈ rnPdeDomain σ m v₀ h₀ L₀ ε γ := by
    rw [← he_snd (y', t') (hV_sub _ hV').1]; exact (hV_sub _ hV').2
  have ht' : 0 < t' := hz_U.1; have hD_ne : Dm z t' ≠ 0 := hz_U.2.2.2
  obtain ⟨hN_ne, _, _, hexp_eq⟩ := rn_pde_U_props hσ hm hz_U
  obtain ⟨hψ_dx, hψ_dt⟩ := rn_pde_inv_derivs hσ hm e hF_coe he_snd (hV_sub _ hV').1 (hV_sub _ hV').2
  obtain ⟨_, _, hD_fd, hDz_1, hDt_1, hN_fd, hNz_1, hNt_1⟩ :=
    hasStrictFDerivAt_rnDN σ m v₀ h₀ L₀ ε γ z ht'
  have hθ_t_deriv : HasDerivAt (fun τ ↦ θ y' τ)
      (((Nz z t' * (-Dz z t' / Dm z t') + rnNt σ m C D w z t') * Dm z t' -
        Nm z t' * (Dz z t' * (-Dz z t' / Dm z t') + rnDt w C D z t')) / (Dm z t') ^ 2) t' := by
    have hev_θ : (fun τ ↦ θ y' τ) =ᶠ[𝓝 t'] fun τ ↦ Nm (ψ y' τ) τ / Dm (ψ y' τ) τ := by
      filter_upwards [(hV_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hV']
        with τ hτ
      have hτ_sub := hV_sub (y', τ) hτ
      have hU_τ : (ψ y' τ, τ) ∈ rnPdeDomain σ m v₀ h₀ L₀ ε γ := by
        rw [← he_snd (y', τ) hτ_sub.1]; exact hτ_sub.2
      exact (rn_pde_U_props hσ hm hU_τ).2.1
    have hcomp := (hasStrictFDerivAt_div_comp hN_fd hD_fd hD_ne).hasFDerivAt.comp_hasDerivAt
      (f := fun τ ↦ (ψ y' τ, τ)) t' (HasDerivAt.prodMk hψ_dt (hasDerivAt_id' t'))
    refine (hcomp.congr_of_eventuallyEq hev_θ).congr_deriv ?_
    rw [show (-Dz (ψ y' t') t' / Dm (ψ y' t') t', (1 : ℝ)) = (-Dz z t' / Dm z t') •
        ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by
      change (-Dz z t' / Dm z t', (1 : ℝ)) = _; ext <;> simp]
    simp only [sub_apply, smul_apply, smul_eq_mul, Function.uncurry, map_add, map_smul,
      hNz_1, hNt_1, hDz_1, hDt_1]; dsimp only [Dm, Nm, Dz, Nz]; field_simp [hD_ne]; ring
  have h_inv_yy_deriv : HasDerivAt (fun η ↦ partialSpace (fun ξ τ ↦ (θ ξ τ)⁻¹) η t')
      (((rnDzz w C z t' * Dm z t' - (Dz z t') ^ 2) / (Dm z t') ^ 2 -
        (rnNzz σ m C D w z t' * Nm z t' - (Nz z t') ^ 2) / (Nm z t') ^ 2) *
        (Nm z t' / Dm z t')) y' := by
    obtain ⟨hD_d, hDz_d, hN_d, hNz_d⟩ := hasDerivAt_rnDN_space σ m v₀ h₀ L₀ ε γ z ht'
    have hq_z : HasDerivAt (fun ξ ↦ Dz ξ t' / Dm ξ t' - Nz ξ t' / Nm ξ t')
        ((rnDzz w C z t' * Dm z t' - (Dz z t') ^ 2) / (Dm z t') ^ 2 -
          (rnNzz σ m C D w z t' * Nm z t' - (Nz z t') ^ 2) / (Nm z t') ^ 2) z := by
      convert (hDz_d.fun_div hD_d hD_ne).sub (hNz_d.fun_div hN_d hN_ne) using 1; ring
    have hc := hq_z.comp y' hψ_dx
    exact hc.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,
      (hV_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hV',
      fun η hηV ↦ h_inv_y_eq η hηV⟩)
  have hr := e.right_inv (hV_sub _ hV').1; rw [hF_coe, he_snd (y', t') (hV_sub _ hV').1] at hr
  rw [partialTime_apply, hθ_t_deriv.deriv, partialSpace2_apply,
    show deriv (fun η ↦ (θ η t')⁻¹) = fun η ↦ partialSpace (fun ξ τ ↦ (θ ξ τ)⁻¹) η t' from
      funext fun η ↦ (partialSpace_apply (fun ξ τ ↦ (θ ξ τ)⁻¹) η t').symm,
    h_inv_yy_deriv.deriv, h_inv_y_eq y' hV', show ψ y' t' = z from rfl,
    (show parametricYFromW σ m w (ψ y' t') t' = y' from congrArg Prod.fst hr).symm, hexp_eq]
  dsimp only [Dm, Nm, Dz, Nz]
  exact rn_pde13a_algebra (w := w z t') (w1 := rnW1 C D z t') (w2 := rnW2 C z t')
    (w3 := rnW3 C z t') (w4 := rnW4 C z t') hσ hz_U.2.1 hD_ne hN_ne

/-- Local verification of PDE `(13a)` (`main.tex:427`) for `(parametricThetaFromW,
parametricYFromW)` of `robinNeumannSimilarityW`, additionally recording that the local inverse
`ψ` maps `(parametricYFromW σ m w z₀ τ, τ) ∈ V` back to `z₀`. -/
theorem remark_3_4_parametric_P4Star_pde_local_with_zero
    {σ m ε L₀ v₀ h₀ γ z₀ t₀ : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (ht₀ : 0 < t₀)
    (hw₀ : robinNeumannSimilarityW v₀ h₀ L₀ ε γ z₀ t₀ ≠ 0)
    (hdom₀ : 0 < 1 - 2 * m * partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z₀ t₀ /
      (σ * robinNeumannSimilarityW v₀ h₀ L₀ ε γ z₀ t₀))
    (hden₀ : partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z₀ t₀ *
        robinNeumannSimilarityW v₀ h₀ L₀ ε γ z₀ t₀ -
      (partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z₀ t₀) ^ 2 ≠ 0) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ; let y₀ := parametricYFromW σ m w z₀ t₀
    ∃ (V : Set (ℝ × ℝ)) (ψ θ : ℝ → ℝ → ℝ),
      IsOpen V ∧ (y₀, t₀) ∈ V ∧ ψ y₀ t₀ = z₀ ∧
      (∀ τ, (parametricYFromW σ m w z₀ τ, τ) ∈ V → ψ (parametricYFromW σ m w z₀ τ) τ = z₀) ∧
      (∀ q ∈ V, parametricYFromW σ m w (ψ q.1 q.2) q.2 = q.1 ∧
        θ q.1 q.2 = parametricThetaFromW σ m w (ψ q.1 q.2) q.2 ∧ θ q.1 q.2 ≠ 0) ∧
      (∀ y t, (y, t) ∈ V → partialTime θ y t =
        -partialSpace2 (fun η τ ↦ (θ η τ)⁻¹) y t -
          m * partialSpace (fun η τ ↦ (θ η τ)⁻¹) y t + σ * Real.exp (m * y)) := by
  let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ; let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  let y := parametricYFromW σ m w; let y₀ := y z₀ t₀
  let U := rnPdeDomain σ m v₀ h₀ L₀ ε γ
  have hU_open : IsOpen U := isOpen_rn_pde_domain σ m v₀ h₀ L₀ ε γ hσ
  have hp₀_U : (z₀, t₀) ∈ U := ⟨ht₀, hw₀, by rwa [rnW1_eq v₀ h₀ L₀ ε γ z₀ ht₀],
    by dsimp only [rnD]; rwa [rnW1_eq v₀ h₀ L₀ ε γ z₀ ht₀, rnW2_eq v₀ h₀ L₀ ε γ z₀ ht₀]⟩
  obtain ⟨Ly₀, hy₀_fd, hy₀_z, hy₀_t⟩ :=
    hasStrictFDerivAt_parametricY_of_rnW hσ hm ht₀ hw₀ (by rwa [rnW1_eq v₀ h₀ L₀ ε γ z₀ ht₀])
  have h_U_props₀ := rn_pde_U_props hσ hm hp₀_U
  have hy₀_z_ne : rnD w C D z₀ t₀ / rnN σ m C D w z₀ t₀ ≠ 0 :=
    div_ne_zero hp₀_U.2.2.2 h_U_props₀.1
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (y p.1 p.2, p.2)
  let E₀ := rnTriEquiv (rnD w C D z₀ t₀ / rnN σ m C D w z₀ t₀)
    (rnDz w C D z₀ t₀ / rnN σ m C D w z₀ t₀) hy₀_z_ne
  have hF_fd : HasStrictFDerivAt F (E₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z₀, t₀) := by
    rw [rnTriEquiv_eq hy₀_z_ne hy₀_z hy₀_t]
    exact hy₀_fd.prodMk (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z₀, t₀)))
  let e := hF_fd.toOpenPartialHomeomorph F
  have hF_coe : (e : ℝ × ℝ → ℝ × ℝ) = F := hF_fd.toOpenPartialHomeomorph_coe
  let ψ : ℝ → ℝ → ℝ := fun η τ ↦ (e.symm (η, τ)).1
  let θ : ℝ → ℝ → ℝ := fun η τ ↦ parametricThetaFromW σ m w (ψ η τ) τ
  let V : Set (ℝ × ℝ) := (e.target ∩ e.symm ⁻¹' U) ∩ {q : ℝ × ℝ | (z₀, q.2) ∈ e.source}
  have hV_open : IsOpen V := (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open).inter
    (e.open_source.preimage (continuous_const.prodMk continuous_snd))
  have he_snd : ∀ q ∈ e.target, e.symm q = (ψ q.1 q.2, q.2) := fun q hq ↦ by
    have hr := e.right_inv hq; rw [hF_coe] at hr
    exact Prod.ext rfl (by simpa [F] using congrArg Prod.snd hr)
  have hleft : e.symm (F (z₀, t₀)) = (z₀, t₀) := by
    rw [← hF_coe, e.left_inv hF_fd.mem_toOpenPartialHomeomorph_source]
  refine ⟨V, ψ, θ, hV_open, ⟨⟨by simpa [e, F, y₀, y] using
    hF_fd.image_mem_toOpenPartialHomeomorph_target,
    by change e.symm (F (z₀, t₀)) ∈ U; rw [hleft]; exact hp₀_U⟩,
    hF_fd.mem_toOpenPartialHomeomorph_source⟩,
    by change (e.symm (F (z₀, t₀))).1 = z₀; rw [hleft],
    fun τ hτV ↦ by have hinv := e.left_inv hτV.2; rw [hF_coe] at hinv; exact congrArg Prod.fst hinv,
    fun q hq ↦ ?_, fun y' t' hV' ↦
      rn_pde_point_eq hσ hm e hF_coe he_snd V hV_open (fun q hq ↦ hq.1) hV'⟩
  have hr := e.right_inv hq.1.1; rw [hF_coe, he_snd q hq.1.1] at hr
  exact ⟨congrArg Prod.fst hr, rfl,
    (rn_pde_U_props hσ hm (by rw [← he_snd q hq.1.1]; exact hq.1.2)).2.2.1⟩

/-- Local verification of PDE `(13a)` (`main.tex:427`) for `(parametricThetaFromW,
parametricYFromW)` of `robinNeumannSimilarityW`. -/
theorem remark_3_4_parametric_P4Star_pde_local
    {σ m ε L₀ v₀ h₀ γ z₀ t₀ : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (ht₀ : 0 < t₀)
    (hw₀ : robinNeumannSimilarityW v₀ h₀ L₀ ε γ z₀ t₀ ≠ 0)
    (hdom₀ : 0 < 1 - 2 * m * partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z₀ t₀ /
      (σ * robinNeumannSimilarityW v₀ h₀ L₀ ε γ z₀ t₀))
    (hden₀ : partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z₀ t₀ *
        robinNeumannSimilarityW v₀ h₀ L₀ ε γ z₀ t₀ -
      (partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z₀ t₀) ^ 2 ≠ 0) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ; let y₀ := parametricYFromW σ m w z₀ t₀
    ∃ (V : Set (ℝ × ℝ)) (ψ θ : ℝ → ℝ → ℝ),
      IsOpen V ∧ (y₀, t₀) ∈ V ∧ ψ y₀ t₀ = z₀ ∧
      (∀ q ∈ V, parametricYFromW σ m w (ψ q.1 q.2) q.2 = q.1 ∧
        θ q.1 q.2 = parametricThetaFromW σ m w (ψ q.1 q.2) q.2 ∧ θ q.1 q.2 ≠ 0) ∧
      (∀ y t, (y, t) ∈ V → partialTime θ y t =
        -partialSpace2 (fun η τ ↦ (θ η τ)⁻¹) y t -
          m * partialSpace (fun η τ ↦ (θ η τ)⁻¹) y t + σ * Real.exp (m * y)) := by
  obtain ⟨V, ψ, θ, hV, hy₀, hψ0, _, hq, hpde⟩ :=
    remark_3_4_parametric_P4Star_pde_local_with_zero hσ hm ht₀ hw₀ hdom₀ hden₀
  exact ⟨V, ψ, θ, hV, hy₀, hψ0, hq, hpde⟩

/-- Boundary condition `(13c)` (`\label{P4-3}`, `main.tex:429`) at `Y₁(t)` for `(P_4^*)`. -/
theorem remark_3_4_parametric_P4Star_bc1
    {σ m ε L₀ v₀ h₀ w_m₀ γ t : ℝ} (hσ : σ ≠ 0) (hm : m ≠ 0) (hL₀ : L₀ ≠ 0)
    (hwm₀ : 0 < w_m₀) (ht : 0 < t) (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ)
    (hdom : 0 < 1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) :
    let w := robinNeumannSimilarityW v₀ h₀ L₀ ε γ; let s := robinNeumannSimilarityS γ
    let Y₁ := parametricY1FromW σ m w s; let L := specialLatentHeat L₀
    let w_m := specialMeltingTemp w_m₀
    parametricThetaFromW σ m w (s t) t = Real.exp (m * Y₁ t) *
      (-(2 / σ) * (deriv w_m t / w_m t) +
        (σ * (Real.exp (m * Y₁ t) - 1) ^ 2 / (2 * m ^ 2)) * (1 - w_m t / L t))⁻¹ := by
  dsimp only
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hexpY1 : Real.exp (m * parametricY1FromW σ m (robinNeumannSimilarityW v₀ h₀ L₀ ε γ)
      (robinNeumannSimilarityS γ) t) = 1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t) := by
    rw [robinNeumann_parametricY1_val hσ hm hwm₀ ht hγ hε hh₀ htrans, ← mul_assoc,
      mul_one_div_cancel hm, one_mul, Real.exp_log hdom]
  have hdwm : deriv (specialMeltingTemp w_m₀) t = w_m₀ / Real.sqrt t := by
    rw [specialMeltingTemp_def, ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * w_m₀)).deriv]
    field_simp [hsqrt_ne]
  obtain ⟨hws, hwzs, hwzzs⟩ := robinNeumannSimilarityW_boundary_vals ht hγ hε hh₀ htrans
  rw [parametricThetaFromW_apply, hws, hwzs, hwzzs, hexpY1, hdwm, specialMeltingTemp_apply,
    specialLatentHeat_apply]
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  set Dγ := 2 * w_m₀ ^ 2 + 2 * L₀ * w_m₀ * γ ^ 2 - L₀ ^ 2 * γ ^ 2
  have h_lhs : (m * (-L₀ * γ) * (2 * w_m₀ * Real.sqrt t) -
      σ / 2 * (2 * w_m₀ * Real.sqrt t) ^ 2) /
      ((L₀ * γ ^ 2 + w_m₀) / Real.sqrt t * (2 * w_m₀ * Real.sqrt t) - (-L₀ * γ) ^ 2) =
      (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t)) * (-(2 * σ * w_m₀ ^ 2 * t) / Dγ) := by
    by_cases hD : Dγ = 0
    · rw [show (L₀ * γ ^ 2 + w_m₀) / Real.sqrt t * (2 * w_m₀ * Real.sqrt t) - (-L₀ * γ) ^ 2 = Dγ
        by dsimp only [Dγ]; field_simp [hsqrt_ne]; ring, hD, div_zero, div_zero, mul_zero]
    · dsimp only [Dγ] at hD ⊢; field_simp [hσ, hwm₀.ne', hsqrt_ne, hD]; rw [hsq]; ring
  have h_rhs_inv : (-(2 / σ) * (w_m₀ / Real.sqrt t / (2 * w_m₀ * Real.sqrt t)) +
      σ * (1 + m * L₀ * γ / (σ * w_m₀ * Real.sqrt t) - 1) ^ 2 / (2 * m ^ 2) *
        (1 - 2 * w_m₀ * Real.sqrt t / (L₀ * Real.sqrt t))) = -(Dγ / (2 * σ * w_m₀ ^ 2 * t)) := by
    field_simp [hσ, hm, hL₀, hwm₀.ne', hsqrt_ne]; rw [hsq]; dsimp only [Dγ]; ring
  rw [h_lhs, h_rhs_inv, inv_neg, inv_div, ← neg_div]

end Papers.arxiv_2501_08746

end
